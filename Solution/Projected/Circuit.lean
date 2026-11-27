import Solution.Projected.Types
import Solution.Projected.Gadgets
import Solution.Projected.Constants
import Solution.Projected.Proof.FixedBase
import Solution.Projected.Proof.Ladder
import Clean.Circuit.Loops
import Clean.Circuit.Subcircuit
import Challenge.Instances.ECDSA_P256_Projected.Interface

set_option maxRecDepth 10000

namespace Solution.Projected

open Solution.Projected.Gadgets

/-- The input type for the projected ECDSA circuit. -/
abbrev Input := Challenge.Instances.ECDSA_P256_Projected.Interface.Input

/-- P-256 curve parameters. -/
abbrev n_val := Challenge.Specs.ECDSAP256.n

/-- Bit accumulation state. -/
structure BitSum (F : Type) where
  e : F
  r : F
  t : F
  deriving ProvableStruct

/-- The refactored main circuit, semantically and cost-identical to `Offset.main`. -/
def main (input : Var Input Fp) : Circuit Fp (Var unit Fp) := do
  -- ===== Hints and basic setup =====
  let ry ← Circuit.witnessField (Gadgets.hintExpr 0)
  let hx ← Circuit.witnessField (Gadgets.hintExpr 1)
  let hy ← Circuit.witnessField (Gadgets.hintExpr 2)
  
  let q : Var Point Fp := { x := input.pkX, y := input.pkY }
  let r_point : Var Point Fp := { x := input.r, y := ry }
  let h_point : Var Point Fp := { x := hx, y := hy }
  
  -- Curve membership
  Gadgets.isOnCurve q
  Gadgets.isOnCurve r_point
  Gadgets.isOnCurve h_point
  
  -- Nonzero
  let _ ← Gadgets.nonzero input.pkX
  let _ ← Gadgets.nonzero input.r
  let negS : Expression Fp := .const (n_val : Fp) - input.s
  let _ ← Gadgets.nonzero negS
  
  -- Pre hints (8 values at positions 3..10)
  let pre0 ← Circuit.witnessField (Gadgets.hintExpr 3)
  let pre1 ← Circuit.witnessField (Gadgets.hintExpr 4)
  let pre2 ← Circuit.witnessField (Gadgets.hintExpr 5)
  let pre3 ← Circuit.witnessField (Gadgets.hintExpr 6)
  let pre4 ← Circuit.witnessField (Gadgets.hintExpr 7)
  let pre5 ← Circuit.witnessField (Gadgets.hintExpr 8)
  let pre6 ← Circuit.witnessField (Gadgets.hintExpr 9)
  let pre7 ← Circuit.witnessField (Gadgets.hintExpr 10)
  
  -- Build OriginalTableInput
  let preVec : Vector (Expression Fp) 8 := #v[pre0, pre1, pre2, pre3, pre4, pre5, pre6, pre7]
  let preTable : Var OriginalTableInput Fp := { Q := q, R := r_point, pre := preVec }
  
  -- originalTable
  let _ ← Gadgets.originalTable preTable
  let qr : Var Point Fp := { x := pre4, y := pre5 }
  
  -- ===== Bit allocation via mapFinRange =====
  let bits : Vector (Var Bit3 Fp) 256 ← Circuit.mapFinRange 256 fun i =>
    Gadgets.bit3 i.val ()
  
  -- ===== Bit recomposition via foldlRange =====
  let bitSum0 : Var BitSum Fp := { e := 0, r := 0, t := 0 }
  -- pure fold (no operations; same expressions as the former `foldlRange` with a `return` body)
  let bitSum : Var BitSum Fp := Fin.foldl 256 (fun acc i =>
    let pow2i : Expression Fp := .const ((2 : Fp) ^ i.val)
    { e := acc.e + pow2i * bits[i].e,
      r := acc.r + pow2i * bits[i].r,
      t := acc.t + pow2i * bits[i].t }) bitSum0
  
  -- Recomposition constraints
  Circuit.assertZero (bitSum.e - input.digest)
  Circuit.assertZero (bitSum.r - input.r)
  Circuit.assertZero (bitSum.t - negS)
  
  -- ===== ltOrder =====
  let rBits : Vector (Expression Fp) 256 := Vector.map (fun b => b.r) bits
  let tBits : Vector (Expression Fp) 256 := Vector.map (fun b => b.t) bits
  
  let rLtInput : Var LtOrderInput Fp := { bits := rBits }
  let tLtInput : Var LtOrderInput Fp := { bits := tBits }
  
  Gadgets.ltOrder rLtInput
  Gadgets.ltOrder tLtInput
  
  -- ===== Fixed base via foldlRange =====
  -- bundled (Proof/FixedBase.lean): affAdd with −shift, then 128 windowed affAdds; same operations
  let ep ← fixedBase { h := h_point, e := Vector.map (fun b => b.e) bits }

  -- ===== Offsets (bundled, Proof/Ladder.lean): plus = ±3H + X tables; same operations =====
  let tables ← offsets { h := h_point, q := q, r := r_point, qr := qr }

  -- ===== Ladder (bundled, Proof/Ladder.lean): 256 elm steps onto −ep; same operations =====
  let negEp : Var Point Fp := { x := ep.x, y := .const 0 - ep.y }
  ladder { h := h_point, plus := tables.plus, minus := tables.minus,
           r := Vector.map (fun b => b.r) bits, t := Vector.map (fun b => b.t) bits, target := negEp }
  
  return ()

@[reducible] instance elaborated : ElaboratedCircuit Fp Input unit main := by
  elaborate_circuit_with { localLength _ := 4631 }

end Solution.Projected
