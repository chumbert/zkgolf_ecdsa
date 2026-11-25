import Solution.Projected.Gadgets
import Solution.Projected.Proof.Util
import Solution.Projected.Proof.Gadget1
import Solution.Projected.Proof.Gadget3
import Challenge.Utils.CostR1CS
import Challenge.Utils.WitgenIR

/-!
# G4: Cost, R1CS, and witness-IR lemmas for `affAdd`
-/

namespace Solution.Projected.Proof

open Challenge.CostR1CS
open Challenge.CostR1CS.Lemmas
open Challenge.WitgenIR
open Solution.Projected.Gadgets

variable {F : Type} [FiniteField F]

/-! ## affAdd cost, R1CS, witness-IR -/

/-- `affAdd` allocates 4 witnesses and asserts 4 constraints (1 nonzero + 3 asserts in main). -/
theorem affAdd_cost (input : Var AffAddInput Fp) :
    CostIs (Gadgets.affAdd input) ⟨4, 4⟩ := by
  apply CostIs.subcircuitWithAssertion
  intro n
  show operationCount ((affAdd.main input).operations n) = ⟨4, 4⟩
  have : affAdd.main = affAdd_main := rfl
  rw [this]
  rfl

/-- A product of two affine forms is an R1CS row. -/
theorem row_prod {a b : Expression Fp} (ha : Affine a) (hb : Affine b) : isR1CSRow (a * b) := by
  unfold isR1CSRow
  rcases r1csProducts_mul_affine ha hb with h | h <;> simp [h]

/-- Subtracting an affine form keeps an R1CS row. -/
theorem row_sub {e c : Expression Fp} (he : isR1CSRow e) (hc : Affine c) : isR1CSRow (e - c) := by
  unfold isR1CSRow at he ⊢
  rw [show e - c = e + -c from rfl, r1csProducts_add, r1csProducts_neg, r1csProducts_of_affine hc]
  cases h : r1csProducts e with
  | none => rw [h] at he; exact he.elim
  | some k => rw [h] at he; simpa using he

/-- `affAdd` is R1CS when its input coordinates are affine. -/
theorem affAdd_r1cs (input : Var AffAddInput Fp)
    (hPx : Affine input.P.x) (hPy : Affine input.P.y) (hQx : Affine input.Q.x) (hQy : Affine input.Q.y) :
    IsR1CSCirc (Gadgets.affAdd input) := by
  apply IsR1CSCirc.subcircuitWithAssertion
  intro n
  have : affAdd.main = affAdd_main := rfl
  rw [this]
  simp only [affAdd_main]
  apply IsR1CSCirc.bind_out
  · exact nonzero_r1cs _ (Affine.sub hQx hPx)
  · intro n1
    apply IsR1CSCirc.bind_out
    · apply IsR1CSCirc.witnessField
    · intro n2
      have hl := affine_witnessField_output
        (Witgen.FExpr.mul (Witgen.FExpr.expr (input.Q.y - input.P.y))
          (Witgen.FExpr.expr ((Gadgets.nonzero (input.Q.x - input.P.x)).output n1))) n2
      apply IsR1CSCirc.bind
      · exact IsR1CSCirc.assertZero (row_sub (row_prod (Affine.sub hQx hPx) hl) (Affine.sub hQy hPy))
      · intro _
        apply IsR1CSCirc.bind_out
        · apply IsR1CSCirc.witnessField
        · intro n3
          apply IsR1CSCirc.bind
          · exact IsR1CSCirc.assertZero
              (row_sub (row_sub (row_sub (row_prod hl hl) hPx) hQx) (affine_witnessField_output _ n3))
          · intro _
            apply IsR1CSCirc.bind_out
            · apply IsR1CSCirc.witnessField
            · intro n4
              apply IsR1CSCirc.bind
              · exact IsR1CSCirc.assertZero
                  (row_sub (row_sub (row_prod hl (Affine.sub hPx (affine_witnessField_output _ n3))) hPy)
                    (affine_witnessField_output _ n4))
              · intro _
                apply IsR1CSCirc.pure

/-- `affAdd` uses only witness-IR. -/
theorem affAdd_ir (input : Var AffAddInput Fp) :
    UsesIRCirc (Gadgets.affAdd input) := by
  apply UsesIRCirc.subcircuitWithAssertion
  intro n
  have : affAdd.main = affAdd_main := rfl
  rw [this]
  simp only [circuit_norm]
  apply UsesIRCirc.bind
  · apply UsesIRCirc.subcircuitWithAssertion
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
  · intro _
    apply UsesIRCirc.bind
    · apply UsesIRCirc.witnessField
    · intro _
      apply UsesIRCirc.bind
      · apply UsesIRCirc.assertZero
      · intro _
        apply UsesIRCirc.bind
        · apply UsesIRCirc.witnessField
        · intro _
          apply UsesIRCirc.bind
          · apply UsesIRCirc.assertZero
          · intro _
            apply UsesIRCirc.bind
            · apply UsesIRCirc.witnessField
            · intro _
              apply UsesIRCirc.bind
              · apply UsesIRCirc.assertZero
              · intro _
                apply UsesIRCirc.pure

/-! ## affDouble cost, R1CS, witness-IR -/

/-- `affDouble` allocates 4 witnesses and asserts 4 constraints (1 mulWire + 3 asserts in main). -/
theorem affDouble_cost (input : Var Point Fp) :
    CostIs (Gadgets.affDouble input) ⟨4, 4⟩ := by
  apply CostIs.subcircuitWithAssertion
  intro n
  show operationCount ((affDouble.main input).operations n) = ⟨4, 4⟩
  have : affDouble.main = affDouble_main := rfl
  rw [this]
  rfl

/-- `affDouble` is R1CS when its input coordinates are affine. -/
theorem affDouble_r1cs (input : Var Point Fp)
    (hPx : Affine input.x) (hPy : Affine input.y) :
    IsR1CSCirc (Gadgets.affDouble input) := by
  apply IsR1CSCirc.subcircuitWithAssertion
  intro n
  have : affDouble.main = affDouble_main := rfl
  rw [this]
  simp only [affDouble_main]
  apply IsR1CSCirc.bind_out
  · exact mulWire_r1cs _ hPx hPx
  · intro n1
    have hxx := mulWire_output_affine { a := input.x, b := input.x } n1
    apply IsR1CSCirc.bind_out
    · apply IsR1CSCirc.witnessField
    · intro n2
      apply IsR1CSCirc.bind
      · exact IsR1CSCirc.assertZero (row_sub (row_prod (Affine.fconst_mul 2 hPy)
          (affine_witnessField_output _ n2)) (Affine.add (Affine.fconst_mul 3 hxx) (Affine.const _)))
      · intro _
        apply IsR1CSCirc.bind_out
        · apply IsR1CSCirc.witnessField
        · intro n3
          apply IsR1CSCirc.bind
          · exact IsR1CSCirc.assertZero (row_sub (row_sub (row_prod (affine_witnessField_output _ n2)
              (affine_witnessField_output _ n2)) (Affine.fconst_mul 2 hPx)) (affine_witnessField_output _ n3))
          · intro _
            apply IsR1CSCirc.bind_out
            · apply IsR1CSCirc.witnessField
            · intro n4
              apply IsR1CSCirc.bind
              · exact IsR1CSCirc.assertZero (row_sub (row_sub (row_prod (affine_witnessField_output _ n2)
                  (Affine.sub hPx (affine_witnessField_output _ n3))) hPy) (affine_witnessField_output _ n4))
              · intro _
                apply IsR1CSCirc.pure

/-- `affDouble` uses only witness-IR. -/
theorem affDouble_ir (input : Var Point Fp) :
    UsesIRCirc (Gadgets.affDouble input) := by
  apply UsesIRCirc.subcircuitWithAssertion
  intro n
  have : affDouble.main = affDouble_main := rfl
  rw [this]
  simp only [affDouble_main]
  apply UsesIRCirc.bind
  · exact mulWire_ir _
  · intro _
    apply UsesIRCirc.bind
    · apply UsesIRCirc.witnessField
    · intro _
      apply UsesIRCirc.bind
      · apply UsesIRCirc.assertZero
      · intro _
        apply UsesIRCirc.bind
        · apply UsesIRCirc.witnessField
        · intro _
          apply UsesIRCirc.bind
          · apply UsesIRCirc.assertZero
          · intro _
            apply UsesIRCirc.bind
            · apply UsesIRCirc.witnessField
            · intro _
              apply UsesIRCirc.bind
              · apply UsesIRCirc.assertZero
              · intro _
                apply UsesIRCirc.pure

end Solution.Projected.Proof
