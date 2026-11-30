/- Tests/AxiomsProjected.lean — axiom audit for the projected ECDSA submission.

Imports Solution.Projected.Submission and prints axioms for all required theorems
(soundness, completeness, mainCost, isR1CS, witgenIsIR, requirementsChannelsLawful,
formalCircuit) and computableWitness (hint-aware statement since 2026-11-30, see
docs/lean-agent-mistral-medium-35/S51-computableWitness.md). All use only the standard axioms.
-/
import Solution.Projected.Submission

namespace Solution.ECDSA_P256_Projected

#print axioms soundness
#print axioms completeness
#print axioms mainCost
#print axioms isR1CS
#print axioms witgenIsIR
#print axioms requirementsChannelsLawful
#print axioms formalCircuit
#print axioms computableWitness

end Solution.ECDSA_P256_Projected
