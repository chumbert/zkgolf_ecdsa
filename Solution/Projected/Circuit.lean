import Solution.Projected.Types
import Solution.Projected.Gadgets
import Solution.Projected.Constants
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
  let bitSum ← Circuit.foldlRange 256 bitSum0 fun acc i => do
    let pow2i : Expression Fp := .const ((2 : Fp) ^ i.val)
    return {
      e := acc.e + pow2i * bits[i].e,
      r := acc.r + pow2i * bits[i].r,
      t := acc.t + pow2i * bits[i].t }
  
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
  let negShift : Var Point Fp := { x := .const shiftX, y := .const 0 - .const shiftY }
  let ep0 ← Gadgets.affAdd { P := h_point, Q := negShift }
  
  let ep ← Circuit.foldlRange 128 ep0 fun ep i => do
    let muxInput : Var MuxConst4Input Fp := { 
      b0 := bits[2 * i.val].e,
      b1 := bits[2 * i.val + 1].e }
    let t ← Gadgets.muxConst4 i muxInput
    Gadgets.affAdd { P := ep, Q := t }
  
  -- ===== Offsets =====
  let hh ← Gadgets.affDouble h_point
  let hhh ← Gadgets.affAdd { P := hh, Q := h_point }
  
  let plus_p1 ← Gadgets.affAdd { P := hhh, Q := q }
  let plus_p2 ← Gadgets.affAdd { P := hhh, Q := r_point }
  let plus_p3 ← Gadgets.affAdd { P := hhh, Q := qr }
  let plus : Table4 (Expression Fp) := {
    p0 := { x := hhh.x, y := hhh.y },
    p1 := { x := plus_p1.x, y := plus_p1.y },
    p2 := { x := plus_p2.x, y := plus_p2.y },
    p3 := { x := plus_p3.x, y := plus_p3.y } }
  
  let nhhh : Var Point Fp := { x := hhh.x, y := .const 0 - hhh.y }
  let minus_p0 ← Gadgets.affAdd { P := nhhh, Q := q }
  let minus_p1 ← Gadgets.affAdd { P := nhhh, Q := r_point }
  let minus_p2 ← Gadgets.affAdd { P := nhhh, Q := qr }
  let minus : Table4 (Expression Fp) := {
    p0 := { x := nhhh.x, y := nhhh.y },
    p1 := { x := minus_p0.x, y := minus_p0.y },
    p2 := { x := minus_p1.x, y := minus_p1.y },
    p3 := { x := minus_p2.x, y := minus_p2.y } }
  
  -- ===== Ladder via foldlRange 127 (double step) =====
  let acc0 : Var Point Fp := { x := hx, y := .const 0 - hy }
  
  let acc254 ← Circuit.foldlRange 127 acc0 fun acc k => do
    -- Double step: j = 2k (even) then j = 2k+1 (odd)
    -- i1 = 255 - 2k, i2 = 254 - 2k
    let i1 := 255 - 2 * k.val
    let i2 := 254 - 2 * k.val
    let muxInput1 : Var Mux4Input Fp := { 
      b0 := bits[i1].r,
      b1 := bits[i1].t,
      table := plus }
    let t1 ← Gadgets.mux4 muxInput1
    let acc1 ← Gadgets.elm { A := acc, T := t1 }
    let muxInput2 : Var Mux4Input Fp := { 
      b0 := bits[i2].r,
      b1 := bits[i2].t,
      table := minus }
    let t2 ← Gadgets.mux4 muxInput2
    Gadgets.elm { A := acc1, T := t2 }
  
  -- Peel step 254 (j=254, even, i=1, plus table)
  let muxInput_254 : Var Mux4Input Fp := { 
    b0 := bits[1].r,
    b1 := bits[1].t,
    table := plus }
  let t_254 ← Gadgets.mux4 muxInput_254
  let acc255 ← Gadgets.elm { A := acc254, T := t_254 }
  
  -- Peel step 255 (j=255, odd, i=0, minus table)
  let muxInput_255 : Var Mux4Input Fp := { 
    b0 := bits[0].r,
    b1 := bits[0].t,
    table := minus }
  let t_255 ← Gadgets.mux4 muxInput_255
  
  let negEp : Var Point Fp := { x := ep.x, y := .const 0 - ep.y }
  Gadgets.elmTo { A := acc255, T := t_255, target := negEp }
  
  return ()

@[reducible] instance elaborated : ElaboratedCircuit Fp Input unit main := by
  elaborate_circuit_with { localLength _ := 4631 }

end Solution.Projected
