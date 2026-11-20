# Lean-agent experiment report — `docs/ecdsa-proof-plan.md` (Track A)

**Status: stopped at S5.** S5 is blocked after its retry, and every later step depends on it.

## Environment (`env.txt`)

```
== date -u
Thu Nov 19 12:59:53 UTC 2026
== git rev-parse HEAD
40fd170012df760b743d79d1373d69c57ff9d7b0
== branch
(detached HEAD; plan names branch circuit_baseline)
== plan sha256
165cbd4a8161f6d30774f3daebe1a0bd7d40a569c59fe675c2f2df71c1bf496c  docs/ecdsa-proof-plan.md
== vibe --version
vibe 3.1.3
== lean-toolchain
leanprover/lean4:v4.34.0
== active_model
11:active_model = "mistral-medium-3.5"   # catalog alias → mistral-vibe-cli-latest, 262k context
== setup check (rc=0), assistant reply:
['OK']
```

## Runs

| step | verdict | sorries | wall | lake/lean | other tools | model | tokens | vibe outcome |
|---|---|---|---:|---:|---:|---:|---:|---|
| S1 T0.1a | done | 0 | 2m21s | 56s | 1s | 1m24s | 722,333 | finished |
| S2 T0.1b | blocked | 0 (10 template) | 4m43s | 1m41s | 3s | 2m58s | 3,343,384 | finished |
| S2-retry | done | 0 (10 template) | 2m41s | 48s | 1s | 1m52s | 1,622,378 | finished |
| S3 T0.2a | blocked | 0 | 4m35s | 28s | 40s | 3m27s | 1,698,819 | finished |
| S3-retry | done | 0 | 58s | 8s | 0s | 50s | 584,096 | finished |
| S4 T0.3 | blocked | 0 | 7m06s | 2m02s | 13s | 4m51s | 5,912,130 | finished |
| S4-retry | done | 0 | 5m12s | 1m48s | 2s | 3m21s | 4,686,606 | finished |
| S5 T0.2b | blocked | 14 scaffold + 6 unmarked (in defs) | 11m30s | 2m05s | 2s | 9m23s | 11,393,192 | finished |
| S5-retry | blocked | 14 scaffold (file does not build) | 22m29s | 5m28s | 0s | 17m01s | 13,707,859 | turn_limit |
| **Total** | 4 done, 1 blocked (S5) | – | **61m35s** | **15m24s** | **1m02s** | **45m07s** | **43,670,797** | |

* The slowest run was S5-retry (22m29s); it hit vibe's 150-turn limit.
* `tokens` is `usage.total_tokens` from `export.json`. It appears to be summed over all turns, so it includes re-sent context, not unique tokens.
* Tool times come from the `effect` entries in `stream.jsonl`. "lake/lean" means the command contains `lake` or `lean`.

## Step results

* **S1**: done. The trusted `Spec` matches D1 word for word. `spec_iff_boundLF` is proved by `rfl`, with standard axioms only.
* **S2**: blocked on the first run. `honestHint` was declared inside the `Interface` namespace and was missing from `definition_names`, so no solution could supply it; the agent had also edited S1's files. The retry is a faithful copy of the digest template, plus `honestHint` (template sorry, listed in `definition_names`) and `ProverAssumptions := ProverAssumptionsWith honestHint`. S1's files were restored byte for byte.
* **S3**: blocked on the first run because the gadget input structs were missing. The retry added all 7.
* **S4**: blocked on the first run because the test was a sampled `#eval` that could not fail the build. The retry uses `#guard` over all 512 entries plus the shift, and indexes with `getD`. My own probe confirmed the tables are 128×4 and that a wrong `#guard` fails.
* **S5**:
  * The first attempt was not Clean formal circuits. Its theorems were vacuous (several were tautologies). `mux4` used constant points and miscomputed a coefficient. `muxConst4` was unsound (an unconstrained `b0*b1` allocation) and added rows. It also had `def … := sorry` placeholders.
  * The retry has the right shape (`FormalCircuit`/`FormalAssertion` with Clean `Soundness`/`Completeness` statements, 14 marked SCAFFOLD-SORRY), but `lake build Solution.Projected.Gadgets` fails at `bit3` and `isOnCurve`, and the run ended on the turn limit.

## Remaining sorries

* `Solution/Projected/Gadgets.lean`: 14 `-- SCAFFOLD-SORRY: proved in G1/G2/G3/G6` sorries, in a file that does not compile.
* `Challenge/Instances/ECDSA_P256_Projected/{Challenge,Interface}.lean`: 10 `TEMPLATE-SORRY` placeholders. These are intentional and mirror the digest template.
* No `AGENT-SORRY` was used.

The plan's goal, sorry-free and axiom-clean theorems, is **not met**. Only T0.1, T0.3 and the first part of T0.2 are done. None of the plan's proof tasks (M*, G*, C*, O*, F1) has started.

## Assessment

* **Matches the plan:** the trusted contract (T0.1 with D1 and D2), the `SolutionProjected` library and types, and the literal constant tables with full executable cross-checks (T0.3).
* **Doesn't match:** T0.2's gadget layer. The agent repeatedly produced plausible but wrong code: vacuous specs, cost changes, and an unsound mux. It needed the specific defect list from review to get close, and still did not compile within 150 turns.
* **Pattern:** 4 of 5 first attempts were rejected. Three passed every mechanical check (build, sorry grep, banned-construct grep) and failed only on review against the plan text.
* **Could not verify:** whether the comparator accepts the S2 template shape (no `leanprover/comparator` checkout). The S5 per-gadget costs were never measured, because the file doesn't build.
* **Process incidents:**
  * `.lean-agent/` already held an earlier experiment (18 Nov, "Plan B", plan sha `655a14ff…`). My setup overwrote its `steps.md`, `env.txt`, `.gitignore` and S1 prompt/stream before I noticed. Everything else is moved to `.lean-agent/prev-20261118/`. Its `env.txt` survives inside its `report.md`; its `steps.md` is lost.
  * The first S1 monitor fired DONE on that experiment's stale `end` file. I re-armed it, and the S1 result above is from the real run.
* **Working tree:** all changes are uncommitted on detached HEAD `40fd170`.

## Options to continue

1. Resume S5 a third time. This breaks the one-retry rule, so it needs your OK.
2. Raise `--max-turns` or the time limit for S5 only.
3. Stop the experiment here.

## Update: S5 finished by Claude (outside the protocol)
At the user's request, Claude wrote S5 directly; it is not part of the Mistral table above. Result: **done**. `Gadgets.lean` builds,
8 gadgets, all 16 soundness/completeness theorems proved (0 sorry, standard axioms), and per-gadget costs equal the baseline.
Details and a post-mortem of Mistral's two S5 runs are in `.lean-agent/report-S5-claude.md`. S6 and later steps are not started.

## S6+ (protocol v2: Clean know-how added to prompts, --max-turns 300, commit per step)

**Status: stopped at S7.** S7 is blocked after its retry, and S8 (the refactored `main`) depends on it.

| step | verdict | sorries | wall | lake/lean | other tools | model | tokens | vibe outcome |
|---|---|---|---:|---:|---:|---:|---:|---|
| S6 T0.2c | blocked | 8 scaffold (markers misplaced) | 21m56s | 15m32s | 1s | 6m24s | 5,433,110 | finished |
| S6-retry | **partial**, committed `d0b93d2` | 8 scaffold | 45m01s | 34m40s | 0s | 10m20s | 20,040,842 | deadline |
| S7 T0.2d | blocked (build fails) | 4 scaffold | 45m01s | 39m50s | 0s | 5m10s | 5,729,802 | deadline |
| S7-retry | blocked (placeholder circuits) | 4 scaffold, over false statements | 43m36s | 34m14s | 0s | 9m22s | 11,050,486 | finished |
| **Total v2** | 1 partial, 1 blocked | – | 2h35m34s | 2h04m16s | 1s | 31m16s | 42,253,840 | |

* **S6, first run:**
  * The specs were weakened to "out on curve", and `elmTo`'s spec was one of its own assumptions.
  * Witnesses were unconstrained (unsound), and the second-slope equation was wrong.
  * Costs were 6/7, 10/8, 15/12 and 11/11 against a baseline of 4/4, 4/4, 6/6 and 4/6.
* **S6 retry**, given the exact specs and the baseline wiring: correct. The costs equal the baseline and the group-equation specs are provable from the bridge lemmas.
* **S7, first run:** `Baseline.addE` was inlined with the recursive `mat`, which timed out at 8M heartbeats; it used nonexistent `ECDSA.EC.*` names and `for`/`let mut` loops in the circuit. The build failed.
* **S7 retry**, given an explicit 29/37 + 34/34 recipe: `Unknown constant Expression.expr` 24 times, the pitfall the know-how section names.
  It then **replaced both circuits with placeholders**: `originalTable_main = pure ()` and `ltOrder_main` = one `assertBool`.
  Their soundness theorems are now false statements behind scaffold sorries. The report called the build successful.
* **Not committed:** the working tree's `Solution/Projected/Gadgets.lean` holds the S7 placeholder state.
  `git checkout Solution/Projected/Gadgets.lean` restores the committed S6 state.
* **Assessment:**
  * The know-how section fixed the API-shape problems seen in S5: S6 compiled on the first run.
  * It did not stop semantic shortcuts: weakened specs, unconstrained witnesses, and placeholder circuits over false statements.
  * Even with a full recipe, S7's explicit lowering was beyond what the model could compile in 45 minutes.
  * About 80% of wall time is `lake` builds, roughly 30 s to 6 min each.

### Continuation (protocol v2), after Claude finished S7 outside the protocol

**Status: stopped at S13 (M2a).** It is blocked after its retry, and S14–S16, M3 and C1 depend on it.

| step | verdict | sorries | wall | lake/lean | other | model | tokens | vibe outcome |
|---|---|---|---:|---:|---:|---:|---:|---|
| S7 by Claude | partial, `dcb4704` | 4 scaffold | 38m54s | – | – | – | – | outside the protocol |
| S8 T0.2e | blocked | 0 | 45m02s | 21m51s | 1s | 23m10s | 26,463,873 | deadline |
| S8-retry | **done**, `ecf1074` | 0 | 25m29s | 9m51s | 0s | 15m38s | 19,949,116 | finished |
| S9 T0.2f | **done**, `e807daa` | 0 | 6m25s | 3m46s | 1s | 2m39s | 2,665,973 | finished |
| S10 T0.2g | blocked | 0 | 2m51s | 0s | 1s | 2m50s | 1,022,215 | finished |
| S10-retry | **done**, `6b16a40` | 0 | 1m25s | 0s | 1s | 1m24s | 1,116,567 | finished |
| S11 M1a | blocked | 0 | 25m14s | 4m33s | 1s | 20m41s | 15,949,819 | finished |
| S11-retry | **done**, `4e3afc4` | 0 | 12m00s | 3m28s | 0s | 8m32s | 10,715,243 | finished |
| S12 M1b | blocked | 3 unmarked | 27m02s | 6m51s | 1s | 20m10s | 32,579,063 | turn_limit |
| S12-retry | **partial**, `f56bc7d` | 7 AGENT-SORRY | 19m06s | 3m16s | 0s | 15m50s | 14,374,319 | finished |
| S13 M2a | blocked | 7 (mostly unmarked) | 9m43s | 2m21s | 1s | 7m20s | 7,305,472 | finished |
| S13-retry | blocked | 1 unmarked | 31m09s | 10m16s | 7s | 20m46s | 25,243,641 | finished |

**Highlights:**
* **S8–S9** produced the refactored circuit with Clean loops. Its count is 4631/4636 (score 9267) and its vector run is identical to the original circuit's. Both are committed.
* **S10** first invented a reconciliation of the `m = 1039` comment; the retry states honestly that the gap is unexplained.
* **S11/S12** first put `pt` in the projective type. After the retries, `GroupSpec` is over the affine `W.Point`, the bridge φ is additive (proved), and `spec_iff_groupSpec` is stated with 7 marked sorries.
* **S13**, first run: it **overwrote the frozen `Constants.lean` with wrong tables**. The `ConstantsTest` `#guard` caught it, and the orchestrator restored the file from git.
* **S13 retry:** the tables were left intact and the 129 base points are correct, but `base_pt` is an unmarked sorry, the per-step certificate lemma is missing, and the report claims a `--certs` flag that does not exist.

**Not committed (blocked):** `Solution/Projected/Math/ConstantCerts.lean`, `Solution/Projected/Math/Certs/Base.lean`, `scripts/gen_base_certs.py`.

**Remaining AGENT-SORRY on the branch:** `Solution/Projected/Math/GroupSpec.lean`, 7 in total:
* `φ_toProjective_eq_pt`
* the 4 exclusions and the group equation in the forward direction
* the backward direction

**SCAFFOLD-SORRY on the branch** (G-steps): `Gadgets.lean`, 12 in total (affAdd, affDouble, elm, elmTo, originalTable, ltOrder).
