import Solution.Projected.Circuit
import Solution.Projected.Proof.FixedBase
import Solution.Projected.Proof.Ladder

/-!
# O5: `requirementsChannelsLawful`

Since `main` uses no channels or lookups, `elaborated.channelsWithGuarantees = []`,
and all channel lists in the operations are empty. The proof follows by `simp`.
-/

namespace Solution.Projected

set_option maxRecDepth 50000

/-- All gadgets have empty channelsWithRequirements. -/
lemma gadget_channelsWithRequirements_empty :
    Gadgets.isOnCurve.channelsWithRequirements = [] ∧
    Gadgets.nonzero.channelsWithRequirements = [] ∧
    Gadgets.originalTable.channelsWithRequirements = [] ∧
    Gadgets.ltOrder.channelsWithRequirements = [] ∧
    fixedBase.channelsWithRequirements = [] ∧
    offsets.channelsWithRequirements = [] ∧
    ladder.channelsWithRequirements = [] := by
  constructor; rfl
  constructor; rfl
  constructor; rfl
  constructor; rfl
  constructor; rfl
  constructor; rfl
  rfl

lemma bit3_channelsWithRequirements_empty (i : ℕ) : (Gadgets.bit3 i).channelsWithRequirements = [] := by rfl

/-- Plan O5: the circuit uses no channels, so all lists are empty. -/
theorem requirementsChannelsLawful :
    ∀ input offset,
      ((main input).operations offset).RequirementsChannelsLawful
        elaborated.channelsWithGuarantees [] := by
  intro input offset
  change ((main input).operations offset).RequirementsChannelsLawful [] []
  preserve_tactic_target
  try dsimp only [main]
  simp only [Operations.RequirementsChannelsLawful, circuit_norm]
  simp_rw [gadget_channelsWithRequirements_empty.1, gadget_channelsWithRequirements_empty.2.1,
    gadget_channelsWithRequirements_empty.2.2.1, gadget_channelsWithRequirements_empty.2.2.2.1,
    gadget_channelsWithRequirements_empty.2.2.2.2.1, gadget_channelsWithRequirements_empty.2.2.2.2.2.1,
    gadget_channelsWithRequirements_empty.2.2.2.2.2.2, bit3_channelsWithRequirements_empty]
  simp [List.append_nil]
