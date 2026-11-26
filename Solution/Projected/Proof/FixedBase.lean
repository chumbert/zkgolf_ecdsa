import Solution.Projected.Gadgets
import Solution.Projected.Math.ConstantCerts
import Solution.Projected.Math.Ladder
import Solution.Projected.Math.OffsetGood
import Clean.Circuit.Loops

/-!
# C1: the fixed-base chain as a bundled circuit

`ep = H + E•G` with `E = Σ_k e_k 2^k`, computed as `ep_0 = H + (−shift)` followed by 128
windowed additions `ep_{i+1} = ep_i + T_{i, d_i}`, `d_i = e_{2i} + 2 e_{2i+1}`
(`T_{i,d} = (4 + d)·4^i • G`, the constant table `constTable i`).

Bundled as a `GeneralFormalCircuit` (Clean's proof boundary) and called by `Circuit.main`;
the operations are exactly those of the former inline fragment.
-/

set_option maxRecDepth 10000

namespace Solution.Projected

open Solution.Projected.Gadgets

/-- Input of the fixed-base chain: the offset point `H` and the 256 `e` bits. -/
structure FixedBaseInput (F : Type) where
  h : Point F
  e : Vector F 256
  deriving ProvableStruct

/-- The constant `−shift` addend. -/
def negShiftVar : Var Point Fp := { x := .const shiftX, y := .const 0 - .const shiftY }

/-- Its value. -/
def negShiftVal : Point Fp := { x := shiftX, y := 0 - shiftY }

def fixedBase_main (input : Var FixedBaseInput Fp) : Circuit Fp (Var Point Fp) := do
  let ep0 ← Gadgets.affAdd { P := input.h, Q := negShiftVar }
  Circuit.foldlRange 128 ep0 fun ep i => do
    let muxInput : Var MuxConst4Input Fp := { b0 := input.e[2 * i.val], b1 := input.e[2 * i.val + 1] }
    let t ← Gadgets.muxConst4 i muxInput
    Gadgets.affAdd { P := ep, Q := t }

@[reducible] instance fixedBase_elaborated :
    ElaboratedCircuit Fp FixedBaseInput Point fixedBase_main := by elaborate_circuit

/-- The scalar `E = Σ_k e_k 2^k` (as a natural number). -/
def fixedBaseScalar (e : Vector Fp 256) : ℕ := ∑ k : Fin 256, (e[k]).val * 2 ^ k.val

/-- Window digit `d_i = e_{2i} + 2 e_{2i+1}`. -/
def fixedBaseDigit (e : Vector Fp 256) (i : ℕ) : ℕ :=
  if h : 2 * i + 1 < 256 then (e[2 * i]).val + 2 * (e[2 * i + 1]).val else 0

/-- Window point `T_i = (4 + d_i)·4^i • G`. -/
noncomputable def fixedBaseWindow (e : Vector Fp 256) (i : ℕ) : W.Point :=
  ((4 + fixedBaseDigit e i) * 4 ^ i) • G

/-- `S = Σ_{i<128} 4·4^i • G` (the subtracted shift). -/
noncomputable def fixedBaseShift : W.Point := (∑ i ∈ Finset.range 128, 4 * 4 ^ i) • G

def fixedBase_Assumptions (input : FixedBaseInput Fp) (_ : ProverData Fp) : Prop :=
  Gadgets.OnCurve input.h ∧ ∀ k : Fin 256, IsBool input.e[k]

/-- Completeness preconditions: the catalogue conditions of this group (plan M3, `Offset.ep`). -/
def fixedBase_ProverAssumptions (input : FixedBaseInput Fp) (d : ProverData Fp) (_ : ProverHint Fp) :
    Prop :=
  fixedBase_Assumptions input d ∧
  toPt input.h ≠ toPt negShiftVal ∧ toPt input.h ≠ -toPt negShiftVal ∧
  ∀ i < 128, Offset.ep fixedBaseShift (fixedBaseWindow input.e) (toPt input.h) i ≠ fixedBaseWindow input.e i ∧
    Offset.ep fixedBaseShift (fixedBaseWindow input.e) (toPt input.h) i ≠ -fixedBaseWindow input.e i

def fixedBase_Spec (input : FixedBaseInput Fp) (out : Point Fp) (_ : ProverData Fp) : Prop :=
  Gadgets.OnCurve out ∧ toPt out = toPt input.h + fixedBaseScalar input.e • G

theorem fixedBase_soundness :
    GeneralFormalCircuit.Soundness Fp fixedBase_main fixedBase_Assumptions fixedBase_Spec := by
  -- SCAFFOLD-SORRY: proved in C1a (S38)
  sorry

theorem fixedBase_completeness :
    GeneralFormalCircuit.Completeness Fp fixedBase_main fixedBase_ProverAssumptions
      (fun _ _ _ => True) := by
  -- SCAFFOLD-SORRY: proved in C1b (S39)
  sorry

def fixedBase : GeneralFormalCircuit Fp FixedBaseInput Point where
  main := fixedBase_main
  elaborated := fixedBase_elaborated
  Assumptions := fixedBase_Assumptions
  ProverAssumptions := fixedBase_ProverAssumptions
  Spec := fixedBase_Spec
  soundness := fixedBase_soundness
  completeness := fixedBase_completeness

end Solution.Projected
