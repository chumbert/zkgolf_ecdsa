# Status report — ECDSA path (Agent B, machine B)

- T0 (startup epoch): 1795787970 (2026-11-27 UTC)
- Last update: 1795787970
- HEAD: 394c5668bacf50c7f233327324b7d78b31cdb67d
- Branch: `ecdsa-sha256-spartan-base` (expected: `agents/ecdsa-path`)
- Wall since T0: 0s (startup checks only)

## Startup checks (§0 of .opencode/agents/ecdsa-orchestrator.md)

| # | Check | Result |
|---|---|---|
| 1 | Branch `agents/ecdsa-path` from `ecdsa-sha256-spartan-base`, `394c566` ancestor of HEAD | **FAIL** — HEAD is `394c566` on `ecdsa-sha256-spartan-base`; branch `agents/ecdsa-path` does not exist. `394c566` is trivially an ancestor. Exporter files `StandardECDSA/Export.lean`, `StandardECDSA/ExportSound.lean` present on this commit. |
| 2 | `lean-toolchain` = `leanprover/lean4:v4.34.0` | PASS (`leanprover/lean4:v4.34.0`). **But** `../ecdsa-sha256-spartan-lean-proof/docs/toolchain-decision.md` is missing, so "port up" cannot be confirmed. |
| 3 | `../ecdsa-sha256-spartan-lean-proof/EcdsaSha256/Contracts.lean` exists with `standardVerifyE`, `standardVerify_iff_E`, `ecdsa_completeness_at` | **FAIL** — file does not exist. Sibling repo currently contains only `docs/proof-plan.md`, `vendor/`, `.opencode/agents/`. |
| 4 | Mathlib cache | `.lake` populated (10G, packages incl. `clean`); `lake exe cache get` not re-run because checks 1–3 already fail. |

## Blocked

The coordinator gate (proof-plan §6, items 1–4) is not done on this machine:

1. Branch `agents/ecdsa-path` has not been created from `ecdsa-sha256-spartan-base` (the launch table in proof-plan §6 expects the session to run on that branch).
2. `ecdsa-sha256-spartan-lean-proof/docs/toolchain-decision.md` is missing (decides "port up" vs "port down"; orchestrator must stop if it says "port down", and per plan §6 it is written by the human coordinator before launch).
3. `ecdsa-sha256-spartan-lean-proof/EcdsaSha256/Contracts.lean` is missing (frozen interface stubs for `standardVerifyE`, `standardVerify_iff_E`, `ecdsa_completeness_at`; also coordinator gate item 4).

Per §0: session ends at startup until the coordinator completes the gate and relaunches on `agents/ecdsa-path`.

## Notes

- The running session's loaded agent config references `./prompts/lean-orchestrator.txt`, which does not exist in this repo; the operative role definition is `.opencode/agents/ecdsa-orchestrator.md` (mode primary, only `ecdsa-prover` spawnable, edits restricted to this file). Flagging the mismatch for the human.
- Baseline invariant suite (§1) not run yet — not meaningful until the branch exists.
