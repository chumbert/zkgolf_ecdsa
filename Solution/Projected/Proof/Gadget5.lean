import Solution.Projected.Gadgets
import Solution.Projected.Proof.Util
import Solution.Projected.Proof.Gadget1
import Solution.Projected.Proof.Gadget4
import Challenge.Utils.CostR1CS
import Challenge.Utils.WitgenIR

/-!
# G5 (part a): Cost, R1CS, and witness-IR lemmas for `elm`
-/

namespace Solution.Projected.Proof

open Challenge.CostR1CS
open Challenge.CostR1CS.Lemmas
open Challenge.WitgenIR
open Solution.Projected.Gadgets

/-- `elm` allocates 6 witnesses and asserts 6 constraints (1 nonzero + 5 rows). -/
theorem elm_cost (input : Var ElmInput Fp) :
    CostIs (Gadgets.elm input) ⟨6, 6⟩ := by
  apply CostIs.subcircuitWithAssertion
  intro n
  show operationCount ((elm.main input).operations n) = ⟨6, 6⟩
  have : elm.main = elm_main := rfl
  rw [this]
  rfl

/-- `elm` is R1CS when its input coordinates are affine. -/
theorem elm_r1cs (input : Var ElmInput Fp)
    (hAx : Affine input.A.x) (hAy : Affine input.A.y) (hTx : Affine input.T.x) (hTy : Affine input.T.y) :
    IsR1CSCirc (Gadgets.elm input) := by
  apply IsR1CSCirc.subcircuitWithAssertion
  intro n
  have : elm.main = elm_main := rfl
  rw [this]
  simp only [elm_main]
  apply IsR1CSCirc.bind_out
  · exact nonzero_r1cs _ (Affine.sub hTx hAx)
  · intro n1
    apply IsR1CSCirc.bind_out
    · apply IsR1CSCirc.witnessField
    · intro n2
      apply IsR1CSCirc.bind
      · exact IsR1CSCirc.assertZero (row_sub (row_prod (Affine.sub hTx hAx)
          (affine_witnessField_output _ n2)) (Affine.sub hTy hAy))
      · intro _
        apply IsR1CSCirc.bind_out
        · apply IsR1CSCirc.witnessField
        · intro n3
          apply IsR1CSCirc.bind
          · exact IsR1CSCirc.assertZero (row_sub (row_sub (row_sub (row_prod
              (affine_witnessField_output _ n2) (affine_witnessField_output _ n2)) hAx) hTx)
              (affine_witnessField_output _ n3))
          · intro _
            apply IsR1CSCirc.bind_out
            · apply IsR1CSCirc.witnessField
            · intro n4
              apply IsR1CSCirc.bind
              · exact IsR1CSCirc.assertZero (row_sub (row_prod
                  (Affine.add (affine_witnessField_output _ n2) (affine_witnessField_output _ n4))
                  (Affine.sub hAx (affine_witnessField_output _ n3))) (Affine.fconst_mul 2 hAy))
              · intro _
                apply IsR1CSCirc.bind_out
                · apply IsR1CSCirc.witnessField
                · intro n5
                  apply IsR1CSCirc.bind
                  · exact IsR1CSCirc.assertZero (row_sub (row_sub (row_sub (row_prod
                      (affine_witnessField_output _ n4) (affine_witnessField_output _ n4)) hAx)
                      (affine_witnessField_output _ n3)) (affine_witnessField_output _ n5))
                  · intro _
                    apply IsR1CSCirc.bind_out
                    · apply IsR1CSCirc.witnessField
                    · intro n6
                      apply IsR1CSCirc.bind
                      · exact IsR1CSCirc.assertZero (row_sub (row_sub (row_prod
                          (affine_witnessField_output _ n4) (Affine.sub hAx (affine_witnessField_output _ n5)))
                          hAy) (affine_witnessField_output _ n6))
                      · intro _
                        apply IsR1CSCirc.pure

/-- `elm` uses only witness-IR. -/
theorem elm_ir (input : Var ElmInput Fp) :
    UsesIRCirc (Gadgets.elm input) := by
  apply UsesIRCirc.subcircuitWithAssertion
  intro n
  have : elm.main = elm_main := rfl
  rw [this]
  simp only [elm_main]
  apply UsesIRCirc.bind
  · exact nonzero_ir _
  · intro _
    repeat (first | apply UsesIRCirc.pure | apply UsesIRCirc.bind | apply UsesIRCirc.witnessField |
      apply UsesIRCirc.assertZero | intro _)

end Solution.Projected.Proof
