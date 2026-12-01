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


## Final state (2026-11-27): all steps S1–S54 run

See also `verdicts.md` (every per-run verdict, verbatim) and `S51-computableWitness.md` (why the
hint-based design cannot satisfy `computableWitness`; corrected 2026-12-01).

Regenerated by `.lean-agent/report_all.py` from every `S<k>{,-retry,-claude}/` directory (Claude rows: wall time only).
Notes: S50-retry was cut short by a WSL crash (the orchestrator's own uncapped `lake build` of the retry's file;
all verification builds now run under a 16 GB cgroup cap); S50-claude wall time excludes the S49 work it reused.

| run | verdict | wall | lake/lean | other tools | model | tokens | vibe outcome |
|---|---|---:|---:|---:|---:|---:|---|
| S1 | done | 2m21s | 0m56s | 0m01s | 1m24s | 722,333 | finished |
| S2 | blocked | 4m43s | 1m41s | 0m03s | 2m58s | 3,343,384 | finished |
| S2-retry | done | 2m41s | 0m48s | 0m01s | 1m52s | 1,622,378 | finished |
| S3 | blocked | 4m35s | 0m28s | 0m40s | 3m27s | 1,698,819 | finished |
| S3-retry | done | 0m58s | 0m08s | 0m00s | 0m50s | 584,096 | finished |
| S4 | blocked | 7m06s | 2m02s | 0m13s | 4m51s | 5,912,130 | finished |
| S4-retry | done | 5m12s | 1m48s | 0m02s | 3m21s | 4,686,606 | finished |
| S5 | blocked | 11m30s | 2m05s | 0m02s | 9m23s | 11,393,192 | finished |
| S5-retry | blocked | 22m29s | 5m28s | 0m00s | 17m01s | 13,707,859 | turn_limit |
| S5-claude | done | 7m08s | – | – | – | – | (Claude) |
| S6 | blocked | 21m56s | 15m32s | 0m01s | 6m24s | 5,433,110 | finished |
| S6-retry | partial | 45m01s | 34m40s | 0m00s | 10m20s | 20,040,842 | deadline |
| S7 | blocked | 45m01s | 39m50s | 0m00s | 5m10s | 5,729,802 | deadline |
| S7-retry | blocked | 43m36s | 34m14s | 0m00s | 9m22s | 11,050,486 | finished |
| S7-claude | partial | 38m54s | – | – | – | – | (Claude) |
| S8 | blocked | 45m02s | 21m51s | 0m01s | 23m10s | 26,463,873 | deadline |
| S8-retry | done | 25m29s | 9m51s | 0m00s | 15m38s | 19,949,116 | finished |
| S9 | done | 6m25s | 3m46s | 0m01s | 2m39s | 2,665,973 | finished |
| S10 | blocked | 2m51s | 0m00s | 0m01s | 2m50s | 1,022,215 | finished |
| S10-retry | done | 1m25s | 0m00s | 0m01s | 1m24s | 1,116,567 | finished |
| S11 | blocked | 25m14s | 4m33s | 0m01s | 20m41s | 15,949,819 | finished |
| S11-retry | done | 12m00s | 3m28s | 0m00s | 8m32s | 10,715,243 | finished |
| S12 | blocked | 27m02s | 6m51s | 0m01s | 20m10s | 32,579,063 | turn_limit |
| S12-retry | partial | 19m06s | 3m16s | 0m00s | 15m50s | 14,374,319 | finished |
| S12-claude | done | 65h32m53s | – | – | – | – | (Claude) |
| S13 | blocked | 9m43s | 2m21s | 0m01s | 7m20s | 7,305,472 | finished |
| S13-retry | blocked | 31m09s | 10m16s | 0m07s | 20m46s | 25,243,641 | finished |
| S13-claude | done | 4m16s | – | – | – | – | (Claude) |
| S14 | blocked | 15m56s | 5m14s | 0m07s | 10m35s | 15,950,711 | finished |
| S14-retry | blocked | 45m01s | 21m54s | 0m03s | 23m04s | 35,216,651 | deadline |
| S14-claude | done | 7m01s | – | – | – | – | (Claude) |
| S15 | blocked | 30m03s | 23m39s | 0m01s | 6m23s | 6,923,210 | deadline |
| S15-retry | blocked | 30m03s | 23m37s | 0m00s | 6m26s | 9,089,173 | deadline |
| S15-claude | done | 26m14s | – | – | – | – | (Claude) |
| S16 | blocked | 45m03s | 35m48s | 0m04s | 9m11s | 14,049,898 | deadline |
| S16-claude | done | 25m48s | – | – | – | – | (Claude) |
| S17 | blocked | 8m23s | 2m23s | 0m00s | 5m59s | 3,654,956 | finished |
| S17-retry | blocked | 40m03s | 14m38s | 0m00s | 25m25s | 18,663,326 | deadline |
| S17-claude | done | 3m25s | – | – | – | – | (Claude) |
| S18 | partial | 25m51s | 8m56s | 0m00s | 16m55s | 13,800,898 | finished |
| S18-retry | blocked | 23m04s | 4m46s | 0m00s | 18m18s | None | terminated |
| S18-claude | done | 2m54s | – | – | – | – | (Claude) |
| S19 | blocked | 37m47s | 17m29s | 0m01s | 20m17s | 36,020,015 | turn_limit |
| S19-retry | blocked | 30m21s | 9m21s | 0m00s | 21m00s | 30,962,308 | turn_limit |
| S19-claude | done | 1m10s | – | – | – | – | (Claude) |
| S20 | blocked | 17m39s | 3m28s | 0m00s | 14m11s | 14,794,701 | finished |
| S20-retry | blocked | 1m50s | 0m00s | 0m00s | 1m50s | 184,173 | finished |
| S20-claude | done | 1m37s | – | – | – | – | (Claude) |
| S21 | partial | 23m46s | 8m14s | 0m01s | 15m31s | 16,018,917 | finished |
| S21-retry | blocked | 45m01s | 23m48s | 0m00s | 21m13s | 23,718,899 | deadline |
| S21-claude | done | 1m58s | – | – | – | – | (Claude) |
| S22 | done | 11m19s | 5m15s | 0m00s | 6m04s | 5,813,066 | finished |
| S23 | blocked | 7m22s | 2m14s | 0m00s | 5m08s | 4,664,333 | finished |
| S23-retry | done | 27m07s | 10m49s | 0m00s | 16m18s | 26,018,922 | finished |
| S24 | done | 2m18s | 0m19s | 0m00s | 1m59s | 2,165,559 | finished |
| S25 | blocked | 30m01s | 9m41s | 0m00s | 20m20s | 23,030,157 | deadline |
| S25-retry | done | 18m46s | 5m10s | 0m00s | 13m36s | 12,691,978 | finished |
| S26 | done | 10m13s | 2m20s | 0m00s | 7m53s | 6,097,826 | finished |
| S27 | blocked | 25m01s | 6m54s | 0m00s | 18m07s | 16,010,233 | deadline |
| S27-retry | done | 10m14s | 2m11s | 0m00s | 8m03s | 5,450,534 | finished |
| S28 | blocked | 45m02s | 32m28s | 0m00s | 12m34s | 9,987,128 | deadline |
| S28-retry | blocked | 45m02s | 36m46s | 0m00s | 8m16s | 6,578,930 | deadline |
| S28-claude | done | 19m03s | – | – | – | – | (Claude) |
| S29 | blocked | 39m26s | 35m01s | 0m30s | 3m54s | 3,881,192 | finished |
| S29-retry | blocked | 11m38s | 8m47s | 0m15s | 2m35s | 3,845,816 | finished |
| S29-claude | done | 19m43s | – | – | – | – | (Claude) |
| S30 | blocked | 45m02s | 37m58s | 0m00s | 7m04s | 6,192,918 | deadline |
| S30-retry | blocked | 45m01s | 37m57s | 0m00s | 7m04s | 6,214,198 | deadline |
| S30-claude | done | 19m24s | – | – | – | – | (Claude) |
| S31 | blocked | 40m01s | 34m15s | 1m30s | 4m15s | 3,748,622 | deadline |
| S31-retry | blocked | 40m02s | 35m52s | 0m00s | 4m10s | 4,297,551 | deadline |
| S31-claude | done | 19m39s | – | – | – | – | (Claude) |
| S32 | done | 23m35s | 3m40s | 0m00s | 19m55s | 14,244,859 | finished |
| S33 | blocked | 15m14s | 6m18s | 0m00s | 8m56s | 4,194,697 | finished |
| S33-retry | blocked | 45m02s | 31m06s | 0m00s | 13m56s | 11,054,754 | deadline |
| S33-claude | done | 21m25s | – | – | – | – | (Claude) |
| S34 | blocked | 30m02s | 17m19s | 0m00s | 12m43s | 11,731,466 | deadline |
| S34-retry | done | 12m41s | 3m54s | 0m00s | 8m47s | 9,094,272 | finished |
| S35 | partial→blocked | 40m37s | 30m03s | 0m01s | 10m34s | 13,268,376 | finished |
| S35-retry | blocked | 45m01s | 37m51s | 0m00s | 7m10s | 8,794,915 | deadline |
| S35-claude | done | 6m00s | – | – | – | – | (Claude) |
| S36 | done | 22m49s | 4m08s | 0m00s | 18m41s | 11,295,828 | finished |
| S37 | partial | 20m40s | 4m34s | 0m00s | 16m05s | 19,125,799 | turn_limit |
| S37-retry | blocked | 26m22s | 12m11s | 0m00s | 14m11s | 15,588,204 | turn_limit |
| S37-claude | done | 0m59s | – | – | – | – | (Claude) |
| S38 | (no verdict) | 9m43s | 2m51s | 0m00s | 6m51s | 13,259,795 | finished |
| S38-retry | (no verdict) | 13m09s | 2m43s | 0m00s | 10m26s | 10,682,913 | finished |
| S38-claude | done | 0m36s | – | – | – | – | (Claude) |
| S39 | blocked | 21m51s | 7m44s | 0m00s | 14m07s | 16,691,757 | turn_limit |
| S39-retry | blocked | 23m58s | 9m43s | 0m00s | 14m15s | 14,554,594 | turn_limit |
| S39-claude | done | 0m33s | – | – | – | – | (Claude) |
| S40 | blocked | 24m16s | 9m00s | 0m00s | 15m16s | 16,154,248 | turn_limit |
| S40-retry | blocked | 19m49s | 9m04s | 0m00s | 10m45s | 13,765,060 | turn_limit |
| S40-claude | done | 1m33s | – | – | – | – | (Claude) |
| S41 | blocked | 26m01s | 8m39s | 0m00s | 17m21s | 15,311,195 | turn_limit |
| S41-retry | blocked | 25m44s | 5m01s | 0m00s | 20m43s | 16,398,155 | turn_limit |
| S41-claude | done | 1m09s | – | – | – | – | (Claude) |
| S42 | blocked | 17m49s | 1m03s | 0m00s | 16m46s | None | terminated |
| S42-retry | blocked | 17m15s | 2m28s | 0m00s | 14m47s | None | terminated |
| S42-claude | done | 0m59s | – | – | – | – | (Claude) |
| S43 | blocked | 3h16m04s | 0m02s | 0m00s | 3h16m02s | 761,408 | terminated |
| S43-retry | done | 12h03m11s | 1m13s | 0m00s | 12h01m58s | 2,504,599 | finished |
| S44 | blocked | 8m36s | 1m47s | 0m00s | 6m49s | 9,463,876 | finished |
| S44-retry | blocked | 13m04s | 4m58s | 0m00s | 8m06s | 12,299,417 | finished |
| S44-claude | done | 0m28s | – | – | – | – | (Claude) |
| S45 | partial | 9m26s | 6m05s | 0m00s | 3m21s | 1,851,634 | finished |
| S45-retry | (no verdict) | 20m41s | 13m50s | 0m01s | 6m50s | 9,821,911 | finished |
| S45-claude | done | – | – | – | – | – | (Claude) |
| S46 | blocked | 13m20s | 3m54s | 0m01s | 9m25s | 11,072,117 | finished |
| S46-retry | blocked | 8m30s | 0m22s | 0m00s | 8m08s | 1,615,715 | finished |
| S46-claude | done | 0m18s | – | – | – | – | (Claude) |
| S47 | blocked | 10m14s | 4m10s | 0m00s | 6m03s | 7,625,179 | finished |
| S47-retry | blocked | 45m01s | 32m59s | 0m00s | 12m02s | 8,731,953 | deadline |
| S47-claude | done | 1h17m56s | – | – | – | – | (Claude) |
| S48 | blocked | 10m59s | 3m37s | 0m00s | 7m21s | None | terminated |
| S48-retry | blocked | 18m05s | 2m27s | 0m00s | 15m38s | 11,391,211 | turn_limit |
| S48-claude | done | 2m03s | – | – | – | – | (Claude) |
| S49 | blocked | 13m08s | 5m18s | 0m00s | 7m49s | 5,846,439 | finished |
| S49-retry | blocked | 9m14s | 2m59s | 0m00s | 6m15s | 4,311,168 | finished |
| S49-claude | done | 54m16s | – | – | – | – | (Claude) |
| S50 | blocked | 40m38s | 8m33s | 0m01s | 32m05s | 17,858,119 | turn_limit |
| S50-retry | blocked | 1m49s | 0m00s | 0m00s | 1m49s | None | terminated |
| S50-claude | done | 1m26s | – | – | – | – | (Claude) |
| S52 | blocked | 15m17s | 2m21s | 0m00s | 12m56s | 9,625,548 | turn_limit |
| S52-retry | done | 24m49s | 5m39s | 0m00s | 19m10s | 14,126,197 | finished |
| S53 | partial | 5m09s | 0m55s | 0m00s | 4m14s | 1,742,237 | finished |
| S54 | done | 5m34s | 1m21s | 1m00s | 3m13s | 2,488,001 | finished |

Mistral totals: wall 49h30m28s, lake/lean 17h04m53s, tokens 997,394,753

* **Mistral alone** (19): S1, S2, S3, S4, S6, S8, S9, S10, S11, S22, S23, S24, S25, S26, S27, S32, S34, S36, S43
* **Mistral + Claude** (5): S31, S49, S52, S53, S54
* **Claude (Mistral failed twice)** (29): S5, S7, S12, S13, S14, S15, S16, S17, S18, S19, S20, S21, S28, S29, S30, S33, S35, S37, S38, S39, S40, S41, S42, S44, S45, S46, S47, S48, S50
* **S51** — not given to Mistral: `computableWitness` is unsatisfiable for this hint-based design (Lean counterexample `Tests/ComputableWitnessOriginalFalse.lean`; the challenge forbids hint-read witnesses, `Challenge/Utils/WitgenIR.lean:47-55`). Claude proved the hint-aware variant `computableWitness_fixedHint`; the slot stays open (a 2026-11-30 template change was reverted on 2026-12-01)

Result: `Solution/Projected/Submission.lean` fills every template slot; soundness, completeness, mainCost (4631/4636,
score 9267), isR1CS, witgenIsIR, requirementsChannelsLawful use only propext/Classical.choice/Quot.sound;
computableWitness stays open (`sorry`, unsatisfiable for this design); `computableWitness_fixedHint` is proved.
