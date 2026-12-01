/- Why `computableWitness` stays open for the projected design: the challenge's obligation,
whose hint-blind `AgreesBelow` deliberately forbids hint-read witnesses
(`Challenge/Utils/WitgenIR.lean:47-55`), is false for `Solution.Projected.main`.
See docs/lean-agent-mistral-medium-35/S51-computableWitness.md. -/
import Solution.Projected.Circuit

namespace Solution.Projected
open Solution.Projected.Gadgets

/-- Two prover environments with the same variables but different hints. -/
def envH (v : Fp) : ProverEnvironment Fp :=
  { get := fun _ => 0, data := fun _ _ => #[], hint := fun _ n => #[Vector.replicate n v] }

/-- The trusted `computableWitness` statement is FALSE for `main`: its first witness reads the
prover hint, and `ProverEnvironment.AgreesBelow` constrains only `get`, not `hint`. -/
theorem computableWitness_false : ¬ (∀ n (input : Var Input Fp),
    ProverEnvironment.OnlyAccessedBelow n (fun env : ProverEnvironment Fp => eval env input) →
    Circuit.ComputableWitnesses (main input) n) := by
  intro h
  let input : Var Input Fp :=
    { pkX := .const 0, pkY := .const 0, digest := .const 0, r := .const 0, s := .const 0 }
  have hin : ProverEnvironment.OnlyAccessedBelow 0
      (fun env : ProverEnvironment Fp => eval env input) := by
    intro env env' _
    simp [input, circuit_norm, explicit_provable_type]
  have := h 0 input hin (envH 0) (envH 1)
  unfold Operations.ComputableWitnesses at this
  simp only [main] at this
  rw [Circuit.bind_operations_eq] at this
  have e1 : (Circuit.witnessField (hintExpr 0)).operations 0 =
      [Operation.witness 1 (.ofFExpr (hintExpr 0))] := rfl
  rw [e1, List.cons_append] at this
  have h1 := this.1 (fun i hi => absurd hi (Nat.not_lt_zero i))
  simp only [circuit_norm] at h1
  simp [hintExpr, envH, Witgen.FExpr.eval, Witgen.U64Expr.eval] at h1
