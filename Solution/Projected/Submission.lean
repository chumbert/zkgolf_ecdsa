/- Solution/Projected/Submission.lean — fills the template for the projected ECDSA instance.

This file imports only Solution.Projected modules and fills every slot of
Challenge/Instances/ECDSA_P256_Projected/Challenge.lean with the actual
implementations. One sorry: `computableWitness`, which this hint-based design cannot
satisfy (see its comment). -/
import Solution.Projected.Hint
import Solution.Projected.Circuit
import Solution.Projected.Proof.Soundness
import Solution.Projected.Proof.Completeness
import Solution.Projected.Proof.Cost
import Solution.Projected.Proof.R1CS
import Solution.Projected.Proof.IR
import Solution.Projected.Proof.Channels
import Solution.Projected.Proof.Witness
import Challenge.Instances.ECDSA_P256_Projected.Cost

namespace Solution.ECDSA_P256_Projected

open Challenge.Instances.ECDSA_P256_Projected.Interface

noncomputable def honestHint : Input (F circuitPrime) → ProverHint (F circuitPrime) :=
  Solution.Projected.honestHint

def ProverAssumptions := ProverAssumptionsWith honestHint

def main : Var Input (F circuitPrime) → Circuit (F circuitPrime) (Var Output (F circuitPrime)) :=
  Solution.Projected.main

instance elaborated : ElaboratedCircuit (F circuitPrime) Input Output main :=
  Solution.Projected.elaborated

theorem soundness : GeneralFormalCircuit.Soundness (F circuitPrime) main Assumptions Spec :=
  Solution.Projected.soundness

theorem completeness : GeneralFormalCircuit.Completeness (F circuitPrime) main ProverAssumptions ProverSpec :=
  Solution.Projected.completeness

theorem mainCost : Challenge.CostR1CS.circuitCost main ⟨allocations, constraints⟩ :=
  Solution.Projected.mainCost

theorem isR1CS : Challenge.CostR1CS.isR1CS main := Solution.Projected.isR1CS

theorem witgenIsIR : Challenge.WitgenIR.witgenIsIR main := Solution.Projected.witgenIsIR

theorem requirementsChannelsLawful : ∀ input offset,
  ((main input).operations offset).RequirementsChannelsLawful
    elaborated.channelsWithGuarantees [] :=
  Solution.Projected.requirementsChannelsLawful

/-- OPEN, and unsatisfiable for this design: the challenge requires every witness to be a
function of the input and earlier witnesses (`Challenge/Utils/WitgenIR.lean:47-55`), while this
circuit reads its witnesses from the prover hint. `Tests/ComputableWitnessOriginalFalse.lean` proves
the negation; `Solution.Projected.computableWitness_fixedHint` proves the hint-aware variant. -/
theorem computableWitness : ∀ n input,
  ProverEnvironment.OnlyAccessedBelow n (fun env : ProverEnvironment (F circuitPrime) => eval env input) →
  Circuit.ComputableWitnesses (main input) n := sorry

/-- What does hold (not a template slot): witnesses depend only on earlier variables and the hint. -/
theorem computableWitness_fixedHint : ∀ n input,
  ProverEnvironment.OnlyAccessedBelow n (fun env : ProverEnvironment (F circuitPrime) => eval env input) →
  ∀ env env' : ProverEnvironment (F circuitPrime), env.hint = env'.hint →
    ((main input).operations n).ComputableWitnesses n env env' :=
  Solution.Projected.computableWitness_fixedHint

def formalCircuit : GeneralFormalCircuit (F circuitPrime) Input Output :=
  {
    main := main
    requirementsChannelsLawful := requirementsChannelsLawful
    Assumptions := Assumptions
    Spec := Spec
    ProverAssumptions := ProverAssumptions
    ProverSpec := ProverSpec
    soundness := soundness
    completeness := completeness
  }

end Solution.ECDSA_P256_Projected
