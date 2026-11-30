# S51 — why the original `computableWitness` statement was wrong

Short report on the S51 step (plan obligation **O4**, `computableWitness`) of the
projected ECDSA P-256 submission. Branch `mistral-medium-35-claude`, commit `7c497a9`.

## 1. The original statement

The trusted template `Challenge/Instances/ECDSA_P256_Projected/Challenge.lean` asked for:

```lean
theorem computableWitness : ∀ n input,
  ProverEnvironment.OnlyAccessedBelow n (fun env : ProverEnvironment (F circuitPrime) => eval env input) →
  Circuit.ComputableWitnesses (main input) n
```

The intent: each witness generator in `main` may only depend on data the prover already
has when it runs. That means the inputs and the variables allocated earlier, below the
current offset. This is what lets a concrete witness array be filled left to right.

## 2. What Clean's definitions actually say

From Clean (`Clean/Circuit/Basic.lean`, commit `93c9d1ef`):

```lean
def ProverEnvironment.AgreesBelow (n : ℕ) (env env' : ProverEnvironment F) :=
  ∀ i < n, env.get i = env'.get i

def Operations.ComputableWitnesses (ops : Operations F) (n : ℕ) (env env' : ProverEnvironment F) : Prop :=
  ops.forAllFlat n { witness n _ compute := env.AgreesBelow n env' → compute.eval env = compute.eval env' }

def Circuit.ComputableWitnesses (circuit : Circuit F α) (n : ℕ) :=
  ∀ env env', (circuit.operations n).ComputableWitnesses n env env'
```

A `ProverEnvironment` has three parts: the variable assignment `get`, the committed
`data`, and the uncommitted prover **`hint`**. `AgreesBelow` compares **only `get`**. So
`ComputableWitnesses` requires every witness to have the same value in any two
environments that agree on the earlier variables, **whatever their hints are**.

## 3. Why that fails for this circuit

The projected design is hint-driven. ECDSA needs values that the circuit can't compute
itself: `R.y`, the point `H`, the precomputed table, and the 3 × 256 scalar bits. The
prover supplies them as hints, read by witness expressions of the form

```lean
def hintExpr (k : ℕ) : Witgen.FExpr Fp := .hintGet "offset" 1 (.const k.toUInt64) ⟨0, by decide⟩
```

whose value is `env.hint "offset" 1 [k] [0]`. The very first operation of `main` is
`witnessField (hintExpr 0)`. Its value depends only on the hint, so two environments with
the same variables but different hints produce different witnesses. The obligation can
therefore never hold.

**Counterexample (proved in Lean).** `Tests/ComputableWitnessOriginalFalse.lean` proves

```lean
theorem computableWitness_false : ¬ (∀ n (input : Var Input Fp),
    ProverEnvironment.OnlyAccessedBelow n (fun env : ProverEnvironment Fp => eval env input) →
    Circuit.ComputableWitnesses (main input) n)
```

with `n = 0`, constant inputs (so `OnlyAccessedBelow` holds trivially), and two
environments that agree everywhere except that hint row 0 holds `0` in one and `1` in the
other. `AgreesBelow 0` is vacuous, and the first witness evaluates to `0` and `1`
respectively: contradiction. The proof uses only the standard axioms.

The flaw is in the specification, not in the circuit. **Any** circuit whose witnesses
read `hintGet` fails it, whatever its design. The Digest template
(`Challenge/Instances/ECDSA_P256_Digest/Challenge.lean`) has the same statement and the
same problem for hint-reading circuits.

## 4. The fix (user-approved, 2026-11-30)

Witness generation always runs with **one fixed hint**, so the right property quantifies
only over environments that share the hint:

```lean
theorem computableWitness : ∀ n input,
  ProverEnvironment.OnlyAccessedBelow n (fun env : ProverEnvironment (F circuitPrime) => eval env input) →
  ∀ env env' : ProverEnvironment (F circuitPrime), env.hint = env'.hint →
    ((main input).operations n).ComputableWitnesses n env env'
```

This is exactly the original definition plus the premise `env.hint = env'.hint`. It still
forbids a witness from reading variables at or above its own offset, which is the property
that matters for filling the witness array.

A cleaner upstream fix would be in Clean itself. Either `AgreesBelow` should also require
equal hints, or `Circuit.ComputableWitnesses` should quantify only over environments with
the same hint. The trusted template could then keep its original shape.

## 5. The proof

`Solution/Projected/Proof/Witness.lean`, about 600 lines. It builds in about 5 minutes
with about 7.5 GB of memory.

- **Framework.**
  - `OAB m x`: `x` only reads variables below `m`.
  - `CWo ops n`: the hint-aware computable-witnesses property.
  - `GW main`: the call-site form of the property for a gadget.
- **Gadgets (16).** Each gadget's `main` is small. It is unfolded, and each witness
  conjunct is closed by rewriting every read below the current offset, plus `env.hint`
  through the hint premise. Nested subcircuits are handled by the lemmas
  `flat_gfc`/`flat_fc`/`flat_fa`.
- **Bundles (`offsets`, `fixedBase`, `ladder`).** The loops are handled with Clean's
  `foldlRange.forAll`. The loop accumulators are bounded by `foldlAcc_oab`: at step `j`,
  the accumulator reads only variables below `n + j·L`.
- **`main`.** One `simp`, then an explicit 24-way split: hint witnesses, gadget calls, the
  `bit3` loop and the three bundles.

`Solution/Projected/Submission.lean` fills the slot. All 8 template slots now depend only
on `propext`, `Classical.choice` and `Quot.sound`
(`Baseline/Projected/proof-validation-projected.txt`).

## 6. Process note

S51 was **not given to Mistral**. Before writing its prompt, the orchestrator checked
whether the statement was provable and found the counterexample. A model asked to prove a
false statement either fails or "succeeds" by weakening the statement, and Mistral had done
the latter in earlier steps. Changing a trusted statement is the owner's decision, so the
step waited for user approval before the hint-aware version was adopted and proved.
