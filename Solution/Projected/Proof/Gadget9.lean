import Solution.Projected.Gadgets
import Solution.Projected.Proof.Util
import Solution.Projected.Proof.Gadget4
import Challenge.Utils.CostR1CS
import Challenge.Utils.WitgenIR

/-!
# G9: Cost, R1CS, and witness-IR lemmas for `quotRow` and `ltOrder`
-/

set_option autoImplicit false

namespace Solution.Projected.Proof

open Challenge.CostR1CS
open Challenge.CostR1CS.Lemmas
open Challenge.WitgenIR
open Solution.Projected.Gadgets

/-! ## quotRow -/

/-- `quotRow` allocates 1 witness and asserts 1 constraint. -/
theorem quotRow_cost (input : Var QuotRowInput Fp) :
    CostIs (Gadgets.quotRow input) ⟨1, 1⟩ := by
  apply CostIs.subcircuitWithAssertion
  intro n
  show operationCount ((quotRow.main input).operations n) = ⟨1, 1⟩
  have : quotRow.main = quotRow_main := rfl
  rw [this]
  rfl

/-- `quotRow` is one R1CS row `missing * q - sum` when `missing` and `sum` are affine. -/
theorem quotRow_r1cs (input : Var QuotRowInput Fp)
    (hm : Affine input.missing) (hs : Affine input.sum) :
    IsR1CSCirc (Gadgets.quotRow input) := by
  apply IsR1CSCirc.subcircuitWithAssertion
  intro n
  have : quotRow.main = quotRow_main := rfl
  rw [this]
  simp only [quotRow_main]
  apply IsR1CSCirc.bind_out
  · apply IsR1CSCirc.witnessField
  · intro n1
    exact IsR1CSCirc.assertZero (row_sub (row_prod hm (affine_witnessField_output _ n1)) hs)

/-- `quotRow` uses only witness-IR. -/
theorem quotRow_ir (input : Var QuotRowInput Fp) :
    UsesIRCirc (Gadgets.quotRow input) := by
  apply UsesIRCirc.subcircuitWithAssertion
  intro n
  have : quotRow.main = quotRow_main := rfl
  rw [this]
  simp only [quotRow_main]
  apply UsesIRCirc.bind
  · apply UsesIRCirc.witnessField
  · intro _
    exact UsesIRCirc.assertZero _

/-! ## ltOrder -/

/-- A left fold adding affine terms to an affine accumulator is affine. -/
theorem affine_foldl_add (l : List ℕ) (g : ℕ → Expression Fp) (hg : ∀ k ∈ l, Affine (g k)) :
    ∀ a : Expression Fp, Affine a → Affine (l.foldl (fun s k => s + g k) a) := by
  induction l with
  | nil => intro a ha; exact ha
  | cons x xs ih =>
    intro a ha
    rw [List.foldl_cons]
    exact ih (fun k hk => hg k (List.mem_cons_of_mem _ hk)) _ (Affine.add ha (hg x List.mem_cons_self))

/-- The two inputs of every `ltOrder` row are affine when the bits are. -/
theorem ltRow_affine (bits : Vector (Expression Fp) 256) (hbits : ∀ k : Fin 256, Affine bits[k])
    (r : ℕ × ℕ) : Affine (ltRow bits r).missing ∧ Affine (ltRow bits r).sum := by
  have hb : ∀ k : ℕ, Affine (bits[k]! : Expression Fp) := by
    intro k
    by_cases hk : k < 256
    · rw [getElem!_pos bits k hk]; exact hbits ⟨k, hk⟩
    · rw [getElem!_neg bits k hk]
      show degree (default : Expression Fp) ≤ 1
      decide
  constructor
  · exact affine_foldl_add _ _ (fun k _ => Affine.sub (Affine.const _) (hb k)) _ Affine.zero
  · exact affine_foldl_add _ _ (fun k _ => hb k) _ Affine.zero

/-- `ltOrder` allocates 34 witnesses and asserts 34 constraints (34 `quotRow`). -/
theorem ltOrder_cost (input : Var LtOrderInput Fp) :
    CostIs (Gadgets.ltOrder input) ⟨34, 34⟩ := by
  apply CostIs.assertion
  intro n
  show operationCount ((ltOrder.main input).operations n) = ⟨34, 34⟩
  have : ltOrder.main = ltOrder_main := rfl
  rw [this]
  exact CostIs.forEach (fun a n => quotRow_cost a n) n

/-- `ltOrder` is R1CS when the bits are affine. -/
theorem ltOrder_r1cs (input : Var LtOrderInput Fp) (hbits : ∀ k : Fin 256, Affine input.bits[k]) :
    IsR1CSCirc (Gadgets.ltOrder input) := by
  apply IsR1CSCirc.assertion
  intro n
  have : ltOrder.main = ltOrder_main := rfl
  rw [this]
  simp only [ltOrder_main]
  rw [Circuit.forEach.operations_eq]
  apply operationsIsR1CS_flatten_ofFn
  intro i
  rw [Vector.getElem_map]
  obtain ⟨hm, hs⟩ := ltRow_affine input.bits hbits zeroRunBounds[i.val]
  exact quotRow_r1cs _ hm hs _

/-- `ltOrder` uses only witness-IR. -/
theorem ltOrder_ir (input : Var LtOrderInput Fp) :
    UsesIRCirc (Gadgets.ltOrder input) := by
  apply UsesIRCirc.assertion
  intro n
  have : ltOrder.main = ltOrder_main := rfl
  rw [this]
  exact UsesIRCirc.forEach (fun a => quotRow_ir a) n

end Solution.Projected.Proof
