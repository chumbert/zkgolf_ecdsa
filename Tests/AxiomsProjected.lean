/- Tests/AxiomsProjected.lean — axiom audit for the projected ECDSA submission.

Imports Solution.Projected.Submission and prints axioms for all required theorems
(soundness, completeness, mainCost, isR1CS, witgenIsIR, requirementsChannelsLawful,
formalCircuit), plus computableWitness (KNOWN OPEN: sorry, unsatisfiable for this hint-based
design) and computableWitness_fixedHint (the variant that holds). See
docs/lean-agent-mistral-medium-35/S51-computableWitness.md.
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
#print axioms computableWitness_fixedHint

end Solution.ECDSA_P256_Projected
