/- Tests/AxiomsProjected.lean — axiom audit for the projected ECDSA submission.

Imports Solution.Projected.Submission and prints axioms for all required theorems
(soundness, completeness, mainCost, isR1CS, witgenIsIR, requirementsChannelsLawful,
formalCircuit) and also computableWitness (which has a KNOWN_OPEN sorry).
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
