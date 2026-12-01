# S51 — `computableWitness`: why the projected design cannot satisfy it

Short report on the S51 step (plan obligation **O4**, `computableWitness`) of the
projected ECDSA P-256 submission, on branch `mistral-medium-35-claude`.

> **Correction (2026-12-01).** An earlier version of this report, and commit `7c497a9`,
> described the obligation as a specification bug. It said Clean's definition had "gone
> stale" when hints were added, and changed the trusted template to a hint-aware
> statement. That was wrong. The trusted challenge documents this behaviour as
> **intended** (§2). The template change has been reverted, `computableWitness` is open
> again, and the hint-aware result is kept under a distinct name. The colleague's branch
> `m1-export-module` (DeepSeek run) had already handled the same issue this way.

## 1. The obligation

The trusted template `Challenge/Instances/ECDSA_P256_Projected/Challenge.lean` requires:

```lean
theorem computableWitness : ∀ n input,
  ProverEnvironment.OnlyAccessedBelow n (fun env : ProverEnvironment (F circuitPrime) => eval env input) →
  Circuit.ComputableWitnesses (main input) n
```

Here is how Clean defines it (`Clean/Circuit/Basic.lean:424-438`):

```lean
def ProverEnvironment.AgreesBelow (n : ℕ) (env env' : ProverEnvironment F) :=
  ∀ i < n, env.get i = env'.get i

def Operations.ComputableWitnesses (ops : Operations F) (n : ℕ) (env env' : ProverEnvironment F) : Prop :=
  ops.forAllFlat n { witness n _ compute := env.AgreesBelow n env' → compute.eval env = compute.eval env' }
```

A `ProverEnvironment` has three parts: the variable assignment `get`, the committed `data`,
and the uncommitted prover `hint`. `AgreesBelow` compares **only `get`**. So every witness
must take the same value in any two environments that agree on the earlier variables,
whatever their data and hint are.

## 2. This is the intended rule

The trusted challenge has said so since its first upstream commit (`18ec59d`, 2026-10-17),
in `Challenge/Utils/WitgenIR.lean:47-55`:

> `FExpr.dataGet` and `FExpr.hintGet` fetch prover-supplied rows rather than computing
> anything. This obligation [`witgenIsIR`] accepts them — what rules them out is
> `computableWitness`, whose `AgreesBelow` hypothesis constrains only
> `ProverEnvironment.get` […] `computableWitness` forces that data to be a function of the
> circuit input and the witnesses already allocated.

In other words, the challenge forbids witnesses that are read from prover-supplied
hints. Each witness must be computed from the input and the earlier witnesses. The
hint-blind `AgreesBelow` is how the challenge enforces this. It is neither an accident nor
a stale definition.

## 3. Why the projected design cannot satisfy it

The projected design (`docs/ecdsa-proof-plan.md`) obtains `R.y`, `H`, the precomputed
table and the 3 × 256 scalar bits as prover hints, read by

```lean
def hintExpr (k : ℕ) : Witgen.FExpr Fp := .hintGet "offset" 1 (.const k.toUInt64) ⟨0, by decide⟩
```

The first operation of `main` is `witnessField (hintExpr 0)`. Its value depends only on the
hint, so two environments with the same variables but different hints give different
witnesses. `Tests/ComputableWitnessOriginalFalse.lean` proves the negation of the
obligation for this `main`, using only the standard axioms. The proof uses `n = 0`,
constant inputs, and hint row 0 set to `0` in one environment and `1` in the other.

So the problem is in **the design, not in the specification**: a circuit that reads its
witnesses from hints breaks one of the challenge's rules. The Digest instance is not
affected as long as its circuit reads no hints. On `m1-export-module` the Digest
baseline proves the original `computableWitness` legitimately.

## 4. What was proved instead

`Solution.Projected.computableWitness_fixedHint` (`Solution/Projected/Proof/Witness.lean`,
re-exported by `Submission.lean`) proves the variant that does hold. It is the original
condition with the extra premise `env.hint = env'.hint`: every witness depends only on the
variables below its own offset and on the hint.

```lean
theorem computableWitness_fixedHint : ∀ n input,
  ProverEnvironment.OnlyAccessedBelow n (fun env : ProverEnvironment (F circuitPrime) => eval env input) →
  ∀ env env' : ProverEnvironment (F circuitPrime), env.hint = env'.hint →
    ((main input).operations n).ComputableWitnesses n env env'
```

This is a genuine causality property: the witness array can be filled left to right
given a fixed hint. It is **not** the challenge's obligation, and it is not presented as
such. The template slot `computableWitness` stays `sorry`, and `scripts/check_axioms.py`
reports it as KNOWN OPEN.

How the proof is organised (about 600 lines; it builds in about 5 minutes with about
7.5 GB):

- **Framework.** `OAB m x` says `x` reads only variables below `m`. `CWo` is the
  hint-aware condition. `GW main` is the call-site form of the property for a gadget.
- **The 16 gadgets.** Each is unfolded, and every witness conjunct is closed. Nested
  subcircuits are handled by `flat_gfc`/`flat_fc`/`flat_fa`.
- **The bundles `offsets`, `fixedBase` and `ladder`.** Loops go through Clean's
  `foldlRange.forAll`, and accumulators through `foldlAcc_oab`.
- **`main`.** One `simp`, then an explicit 24-way split.

## 5. How the colleague's branch handled it

On `origin/m1-export-module`, the hint-based standard-ECDSA instance:

- does not claim the old obligation (`StandardECDSA/Interface.lean`: "We deliberately do
  **not** claim the old `Circuit.ComputableWitnesses` obligation for a `hintGet` leaf");
- proves a separately named fixed-hint causality theorem, `main_fixedHint_causal`
  (`StandardECDSA/WitgenCausality.lean`). It uses `EnvAgree`, which requires equal wires,
  equal hint **and** equal prover data. That is stronger bookkeeping than ours, which only
  adds the hint; our circuit never reads `data`;
- made "a distinct, truthful name" an explicit requirement in its plan.

That is the treatment adopted here after the correction.

## 6. Process notes

- S51 was not given to Mistral. Before writing its prompt, the orchestrator found the
  counterexample.
- The orchestrator then misdiagnosed the cause as a spec bug, without searching the
  trusted challenge for the documented rule. It proposed changing the template, and
  the user approved that on the strength of this wrong explanation. Lesson: before
  calling a trusted statement wrong, search the trusted files for its rationale.
- To satisfy the real obligation, the projected design would have to compute its hint
  values (`R.y`, `H`, the scalar bits, the table) as functions of the inputs and earlier
  witnesses, using only IR operations. Alternatively, the challenge owners would have to
  agree to accept hints. That is a design or governance decision, not a proof task.
