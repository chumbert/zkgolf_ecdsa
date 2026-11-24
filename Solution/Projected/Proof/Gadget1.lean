import Solution.Projected.Gadgets
import Solution.Projected.Proof.Util
import Challenge.Utils.CostR1CS
import Challenge.Utils.WitgenIR

/-!
# G1: Cost, R1CS, and witness-IR lemmas for `nonzero` and `mulWire`
-/

namespace Solution.Projected.Proof

open Challenge.CostR1CS
open Challenge.CostR1CS.Lemmas
open Challenge.WitgenIR
open Solution.Projected.Gadgets

variable {F : Type} [FiniteField F]

/-! ## mulWire cost, R1CS, witness-IR -/

/-- `mulWire` allocates 1 witness and asserts 1 constraint. -/
theorem mulWire_cost (input : Var MulWireInput Fp) :
    CostIs (Gadgets.mulWire input) ⟨1, 1⟩ := by
  apply CostIs.subcircuit
  intro n
  show operationCount ((mulWire.main input).operations n) = ⟨1, 1⟩
  have : mulWire.main = mulWire_main := rfl
  rw [this]
  rfl

/-- `mulWire` is single-row R1CS when inputs are affine. -/
theorem mulWire_r1cs (input : Var MulWireInput Fp) (ha : Affine input.a) (hb : Affine input.b) :
    IsR1CSCirc (Gadgets.mulWire input) := by
  apply IsR1CSCirc.subcircuit
  intro n
  have : mulWire.main = mulWire_main := rfl
  rw [this]
  simp only [circuit_norm]
  apply IsR1CSCirc.bind_out
  · apply IsR1CSCirc.witnessField
  · intro n
    apply IsR1CSCirc.bind
    · apply IsR1CSCirc.assertZero
      -- The assert is: input.a * input.b - w where w = (witnessField _).output n
      -- w is affine (it's a witness variable)
      have hw : Affine ((Circuit.witnessField (Witgen.FExpr.expr input.a * Witgen.FExpr.expr input.b)).output n) :=
        affine_witnessField_output _ _
      unfold isR1CSRow
      rw [show input.a * input.b - (Circuit.witnessField (Witgen.FExpr.expr input.a * Witgen.FExpr.expr input.b)).output n =
          input.a * input.b + -((Circuit.witnessField (Witgen.FExpr.expr input.a * Witgen.FExpr.expr input.b)).output n) from rfl]
      rw [r1csProducts_add, r1csProducts_neg]
      have h1 : r1csProducts (input.a * input.b) = some 0 ∨ r1csProducts (input.a * input.b) = some 1 :=
        r1csProducts_mul_affine ha hb
      have h2 : r1csProducts ((Circuit.witnessField (Witgen.FExpr.expr input.a * Witgen.FExpr.expr input.b)).output n) = some 0 :=
        r1csProducts_of_affine hw
      rcases h1 with h1 | h1 <;> simp [h1, h2]
    · intro _
      apply IsR1CSCirc.pure

/-- `mulWire` uses only witness-IR. -/
theorem mulWire_ir (input : Var MulWireInput Fp) :
    UsesIRCirc (Gadgets.mulWire input) := by
  apply UsesIRCirc.subcircuit
  intro n
  have : mulWire.main = mulWire_main := rfl
  rw [this]
  simp only [circuit_norm]
  apply UsesIRCirc.bind
  · apply UsesIRCirc.witnessField
  · intro _
    apply UsesIRCirc.bind
    · apply UsesIRCirc.assertZero
    · intro _
      apply UsesIRCirc.pure

/-! ## nonzero cost, R1CS, witness-IR -/

/-- `nonzero` allocates 1 witness and asserts 1 constraint. -/
theorem nonzero_cost (x : Var field Fp) :
    CostIs (Gadgets.nonzero x) ⟨1, 1⟩ := by
  apply CostIs.subcircuitWithAssertion
  intro n
  show operationCount ((nonzero.main x).operations n) = ⟨1, 1⟩
  have : nonzero.main = nonzero_main := rfl
  rw [this]
  rfl

/-- `nonzero` is single-row R1CS when input is affine. -/
theorem nonzero_r1cs (x : Var field Fp) (hx : Affine (x : Expression Fp)) :
    IsR1CSCirc (Gadgets.nonzero x) := by
  apply IsR1CSCirc.subcircuitWithAssertion
  intro n
  have : nonzero.main = nonzero_main := rfl
  rw [this]
  simp only [circuit_norm]
  apply IsR1CSCirc.bind_out
  · apply IsR1CSCirc.witnessField
  · intro n
    apply IsR1CSCirc.bind
    · apply IsR1CSCirc.assertZero
      -- In nonzero_main: let x : Expression Fp := x; witnessField (Witgen.FExpr.expr x)⁻¹
      -- So the witness is for (Witgen.FExpr.expr x)⁻¹
      -- The assert is: x * inv - 1 where inv is the witness output
      have hinv : Affine ((Circuit.witnessField (Witgen.FExpr.expr (x : Expression Fp))⁻¹).output n) :=
        affine_witnessField_output _ _
      have h1 : Affine (1 : Expression Fp) := Affine.const _
      unfold isR1CSRow
      rw [show (x : Expression Fp) * (Circuit.witnessField (Witgen.FExpr.expr (x : Expression Fp))⁻¹).output n - 1 =
          (x : Expression Fp) * (Circuit.witnessField (Witgen.FExpr.expr (x : Expression Fp))⁻¹).output n + (- (1 : Expression Fp)) from rfl]
      rw [r1csProducts_add, r1csProducts_neg]
      have h2 : r1csProducts ((x : Expression Fp) * (Circuit.witnessField (Witgen.FExpr.expr (x : Expression Fp))⁻¹).output n) = some 0 ∨
          r1csProducts ((x : Expression Fp) * (Circuit.witnessField (Witgen.FExpr.expr (x : Expression Fp))⁻¹).output n) = some 1 :=
        r1csProducts_mul_affine hx hinv
      have h3 : r1csProducts (1 : Expression Fp) = some 0 := r1csProducts_of_affine h1
      rcases h2 with h2 | h2 <;> simp [h2, h3]
    · intro _
      apply IsR1CSCirc.pure

/-- `nonzero` uses only witness-IR. -/
theorem nonzero_ir (x : Var field Fp) :
    UsesIRCirc (Gadgets.nonzero x) := by
  apply UsesIRCirc.subcircuitWithAssertion
  intro n
  have : nonzero.main = nonzero_main := rfl
  rw [this]
  simp only [circuit_norm]
  apply UsesIRCirc.bind
  · apply UsesIRCirc.witnessField
  · intro _
    apply UsesIRCirc.bind
    · apply UsesIRCirc.assertZero
    · intro _
      apply UsesIRCirc.pure

end Solution.Projected.Proof
