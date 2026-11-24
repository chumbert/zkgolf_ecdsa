import Solution.Projected.Gadgets
import Solution.Projected.Proof.Util
import Challenge.Utils.CostR1CS
import Challenge.Utils.WitgenIR

/-!
# G2: Cost, R1CS, and witness-IR lemmas for `bit3` and `assertBool`
-/

namespace Solution.Projected.Proof

open Challenge.CostR1CS
open Challenge.CostR1CS.Lemmas
open Challenge.WitgenIR
open Solution.Projected.Gadgets

variable {F : Type} [FiniteField F]

/-! ## assertBool cost, R1CS, witness-IR -/

/-- `assertBool` asserts 1 constraint, no allocations. -/
theorem assertBool_cost (b : Var field Fp) :
    CostIs (Gadgets.assertBool b) ⟨0, 1⟩ := by
  apply CostIs.assertion
  intro n
  show operationCount ((Gadgets.assertBool.main b).operations n) = ⟨0, 1⟩
  have : Gadgets.assertBool.main = assertBool_main := rfl
  rw [this]
  rfl

/-- `assertBool` is single-row R1CS (the assert `b*b - b` has one product when b is affine). -/
theorem assertBool_r1cs (b : Var field Fp) (hb : Affine (b : Expression Fp)) :
    IsR1CSCirc (Gadgets.assertBool b) := by
  apply IsR1CSCirc.assertion
  intro n
  have : Gadgets.assertBool.main = assertBool_main := rfl
  rw [this]
  unfold assertBool_main
  refine ⟨?_, trivial⟩
  unfold isR1CSRow
  rw [show (b : Expression Fp) * b - b = (b : Expression Fp) * b + -b from rfl]
  rw [r1csProducts_add, r1csProducts_neg]
  have h1 : r1csProducts ((b : Expression Fp) * b) = some 0 ∨
        r1csProducts ((b : Expression Fp) * b) = some 1 :=
    r1csProducts_mul_affine hb hb
  have h2 : r1csProducts (b : Expression Fp) = some 0 := r1csProducts_of_affine hb
  rcases h1 with h1 | h1 <;> simp [h1, h2]

/-- `assertBool` uses only witness-IR (no witness operations, only assert). -/
theorem assertBool_ir (b : Var field Fp) :
    UsesIRCirc (Gadgets.assertBool b) := by
  apply UsesIRCirc.assertion
  intro n
  have : Gadgets.assertBool.main = assertBool_main := rfl
  rw [this]
  unfold assertBool_main
  trivial

/-! ## bit3 cost, R1CS, witness-IR -/

/-- `bit3 i` allocates 3 witnesses and asserts 3 constraints (via 3 `assertBool` calls). -/
theorem bit3_cost (i : ℕ) (input : Var unit Fp) :
    CostIs (Gadgets.bit3 i input) ⟨3, 3⟩ := by
  apply CostIs.subcircuitWithAssertion
  intro n
  show operationCount (((Gadgets.bit3 i).main input).operations n) = ⟨3, 3⟩
  have : (Gadgets.bit3 i).main = bit3_main i := rfl
  rw [this]
  rfl

/-- Helper: Any witnessField output expression is affine. -/
theorem wf_output_is_affine {e : Witgen.FExpr Fp} {n : ℕ} :
    Affine ((Circuit.witnessField e).output n) :=
  affine_witnessField_output e n

/-- `bit3 i` is single-row R1CS. -/
theorem bit3_r1cs (i : ℕ) (input : Var unit Fp) :
    IsR1CSCirc (Gadgets.bit3 i input) := by
  apply IsR1CSCirc.subcircuitWithAssertion
  intro n0
  have : (Gadgets.bit3 i).main = bit3_main i := rfl
  rw [this]
  unfold bit3_main
  -- Use bind_out to get specific output values at each step
  apply IsR1CSCirc.bind_out
  · apply IsR1CSCirc.witnessField
  · intro n1
    apply IsR1CSCirc.bind_out
    · apply IsR1CSCirc.witnessField
    · intro n2
      apply IsR1CSCirc.bind_out
      · apply IsR1CSCirc.witnessField
      · intro n3
        -- Now we need to prove the continuation is R1CS
        -- The continuation uses the witnessField outputs at offsets n1, n2, n3
        -- But the continuation is: assertion Gadgets.assertBool e >> ...
        -- where e is the output of the first witnessField
        -- However, with bind_out, we have e = (witnessField ...).output n1
        -- which is affine by wf_output_is_affine
        apply IsR1CSCirc.bind
        · -- assertion Gadgets.assertBool ((witnessField ...).output n1)
          apply IsR1CSCirc.assertion
          intro n
          have : Gadgets.assertBool.main = assertBool_main := rfl
          rw [this]
          unfold assertBool_main
          refine ⟨?_, trivial⟩
          unfold isR1CSRow
          -- The input to assertBool is (witnessField (hintExpr (11 + 3 * i))).output n1
          -- which is affine
          have he : Affine ((Circuit.witnessField (hintExpr (11 + 3 * i))).output n1) :=
            wf_output_is_affine
          rw [show (Circuit.witnessField (hintExpr (11 + 3 * i))).output n1 *
              (Circuit.witnessField (hintExpr (11 + 3 * i))).output n1 -
              (Circuit.witnessField (hintExpr (11 + 3 * i))).output n1 =
              (Circuit.witnessField (hintExpr (11 + 3 * i))).output n1 *
              (Circuit.witnessField (hintExpr (11 + 3 * i))).output n1 + -
              (Circuit.witnessField (hintExpr (11 + 3 * i))).output n1 from rfl]
          rw [r1csProducts_add, r1csProducts_neg]
          have h1 : r1csProducts ((Circuit.witnessField (hintExpr (11 + 3 * i))).output n1 *
              (Circuit.witnessField (hintExpr (11 + 3 * i))).output n1) = some 0 ∨
              r1csProducts ((Circuit.witnessField (hintExpr (11 + 3 * i))).output n1 *
              (Circuit.witnessField (hintExpr (11 + 3 * i))).output n1) = some 1 :=
            r1csProducts_mul_affine he he
          have h2 : r1csProducts ((Circuit.witnessField (hintExpr (11 + 3 * i))).output n1) = some 0 :=
            r1csProducts_of_affine he
          rcases h1 with h1 | h1 <;> simp [h1, h2]
        · intro _
          apply IsR1CSCirc.bind
          · -- assertion Gadgets.assertBool ((witnessField ...).output n2)
            apply IsR1CSCirc.assertion
            intro n
            have : Gadgets.assertBool.main = assertBool_main := rfl
            rw [this]
            unfold assertBool_main
            refine ⟨?_, trivial⟩
            unfold isR1CSRow
            have hr : Affine ((Circuit.witnessField (hintExpr (12 + 3 * i))).output n2) :=
              wf_output_is_affine
            rw [show (Circuit.witnessField (hintExpr (12 + 3 * i))).output n2 *
                (Circuit.witnessField (hintExpr (12 + 3 * i))).output n2 -
                (Circuit.witnessField (hintExpr (12 + 3 * i))).output n2 =
                (Circuit.witnessField (hintExpr (12 + 3 * i))).output n2 *
                (Circuit.witnessField (hintExpr (12 + 3 * i))).output n2 + -
                (Circuit.witnessField (hintExpr (12 + 3 * i))).output n2 from rfl]
            rw [r1csProducts_add, r1csProducts_neg]
            have h1 : r1csProducts ((Circuit.witnessField (hintExpr (12 + 3 * i))).output n2 *
                (Circuit.witnessField (hintExpr (12 + 3 * i))).output n2) = some 0 ∨
                r1csProducts ((Circuit.witnessField (hintExpr (12 + 3 * i))).output n2 *
                (Circuit.witnessField (hintExpr (12 + 3 * i))).output n2) = some 1 :=
              r1csProducts_mul_affine hr hr
            have h2 : r1csProducts ((Circuit.witnessField (hintExpr (12 + 3 * i))).output n2) = some 0 :=
              r1csProducts_of_affine hr
            rcases h1 with h1 | h1 <;> simp [h1, h2]
          · intro _
            apply IsR1CSCirc.bind
            · -- assertion Gadgets.assertBool ((witnessField ...).output n3)
              apply IsR1CSCirc.assertion
              intro n
              have : Gadgets.assertBool.main = assertBool_main := rfl
              rw [this]
              unfold assertBool_main
              refine ⟨?_, trivial⟩
              unfold isR1CSRow
              have ht : Affine ((Circuit.witnessField (hintExpr (13 + 3 * i))).output n3) :=
                wf_output_is_affine
              rw [show (Circuit.witnessField (hintExpr (13 + 3 * i))).output n3 *
                  (Circuit.witnessField (hintExpr (13 + 3 * i))).output n3 -
                  (Circuit.witnessField (hintExpr (13 + 3 * i))).output n3 =
                  (Circuit.witnessField (hintExpr (13 + 3 * i))).output n3 *
                  (Circuit.witnessField (hintExpr (13 + 3 * i))).output n3 + -
                  (Circuit.witnessField (hintExpr (13 + 3 * i))).output n3 from rfl]
              rw [r1csProducts_add, r1csProducts_neg]
              have h1 : r1csProducts ((Circuit.witnessField (hintExpr (13 + 3 * i))).output n3 *
                  (Circuit.witnessField (hintExpr (13 + 3 * i))).output n3) = some 0 ∨
                  r1csProducts ((Circuit.witnessField (hintExpr (13 + 3 * i))).output n3 *
                  (Circuit.witnessField (hintExpr (13 + 3 * i))).output n3) = some 1 :=
                r1csProducts_mul_affine ht ht
              have h2 : r1csProducts ((Circuit.witnessField (hintExpr (13 + 3 * i))).output n3) = some 0 :=
                r1csProducts_of_affine ht
              rcases h1 with h1 | h1 <;> simp [h1, h2]
            · intro _
              apply IsR1CSCirc.pure

/-- `bit3 i` uses only witness-IR. -/
theorem bit3_ir (i : ℕ) (input : Var unit Fp) :
    UsesIRCirc (Gadgets.bit3 i input) := by
  apply UsesIRCirc.subcircuitWithAssertion
  intro n0
  have : (Gadgets.bit3 i).main = bit3_main i := rfl
  rw [this]
  unfold bit3_main
  apply UsesIRCirc.bind
  · apply UsesIRCirc.witnessField
  · intro e
    apply UsesIRCirc.bind
    · apply UsesIRCirc.witnessField
    · intro r
      apply UsesIRCirc.bind
      · apply UsesIRCirc.witnessField
      · intro t
        apply UsesIRCirc.bind
        · exact assertBool_ir e
        · intro _
          apply UsesIRCirc.bind
          · exact assertBool_ir r
          · intro _
            apply UsesIRCirc.bind
            · exact assertBool_ir t
            · intro _
              apply UsesIRCirc.pure

end Solution.Projected.Proof
