import Challenge.Utils.CostR1CS
import Clean.Circuit.Subcircuit

namespace Solution.Projected

open Challenge.CostR1CS
open Challenge.CostR1CS.Lemmas

variable {F : Type} [FiniteField F]

/-! ### Cost utilities for `subcircuitWithAssertion` -/

/-- Invoking a `GeneralFormalCircuit` as a subcircuit with assertion costs exactly
its `main`'s count. This is the `subcircuitWithAssertion` variant of `CostIs.subcircuit`. -/
theorem CostIs.subcircuitWithAssertion {β α : TypeMap} [ProvableType β] [ProvableType α]
    {circuit : GeneralFormalCircuit F β α} {b : Var β F} {K : Count}
    (h : ∀ n, operationCount ((circuit.main b).operations n) = K) :
    CostIs (subcircuitWithAssertion circuit b) K := by
  intro n
  show operationCount [Operation.subcircuit (circuit.toSubcircuit n b)] = K
  have hz : operationCount [Operation.subcircuit (circuit.toSubcircuit n b)]
      = nestedCount (circuit.toSubcircuit n b).ops := by
    show nestedCount _ + operationCount ([] : Operations F) = nestedCount _
    rw [show operationCount ([] : Operations F) = Count.zero from rfl, Count.add_zero]
  rw [hz]
  show nestedCount (NestedOperations.nested ⟨circuit.name, ((circuit.main b).operations n).toNested⟩) = K
  rw [show nestedCount (NestedOperations.nested ⟨circuit.name, ((circuit.main b).operations n).toNested⟩)
        = nestedListCount ((circuit.main b).operations n).toNested from rfl,
      operationCount_toNested]
  exact h n

/-! ### R1CS utilities for `subcircuitWithAssertion` -/

/-- Invoking a `GeneralFormalCircuit` as a subcircuit with assertion is single-row
R1CS when its `main` is. This is the `subcircuitWithAssertion` variant of
`IsR1CSCirc.subcircuit`. -/
theorem IsR1CSCirc.subcircuitWithAssertion {β α : TypeMap} [ProvableType β] [ProvableType α]
    {circuit : GeneralFormalCircuit F β α} {b : Var β F}
    (h : ∀ n, operationsIsR1CS ((circuit.main b).operations n)) :
    IsR1CSCirc (subcircuitWithAssertion circuit b) := by
  intro n
  show operationsIsR1CS [Operation.subcircuit (circuit.toSubcircuit n b)]
  refine ⟨?_, trivial⟩
  show flatOperationsIsR1CS (circuit.toSubcircuit n b).ops.toFlat
  have hofl : (circuit.toSubcircuit n b).ops.toFlat = ((circuit.main b).operations n).toFlat := by
    show (NestedOperations.nested ⟨circuit.name, ((circuit.main b).operations n).toNested⟩).toFlat = _
    rw [Operations.toNested_toFlat]
  rw [hofl]
  exact (operationsIsR1CS_iff_toFlat _).mp (h n)

end Solution.Projected
