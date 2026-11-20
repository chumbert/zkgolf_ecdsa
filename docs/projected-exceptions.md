# Projected ECDSA Circuit: Exception Catalogue

This document lists **every witness-generation division** in the honest prover of the projected ECDSA circuit (`Solution/Projected/Circuit.lean`), along with the gadget where it occurs, the operands, and the group condition under which the denominator is zero.

## Total Count

**Total H-dependent exceptions: 1032** (witness-generation divisions of the form `a•H ≠ B` with `a ∈ {±1, ±2, ±3, ±4}` and `B` independent of `H`)

The `m = 1039` comment in `Baseline/Projected/OffsetExistence.lean` uses a different count. The difference of 7 to `m = 1039` is not explained by the current circuit; M3 will use N_H = 1050 > 1039, so both counts are covered.

## H-Dependent Exceptions (1032 total)

All conditions are of the form `a•H ≠ B` where `a ∈ {±1, ±2, ±3, ±4}` and `B` is independent of `H`.

### 1. Fixed Base (affAdd) — 258 exceptions

The fixed base computation builds `ep = H + E·G` via 128 steps starting from `ep₀ = H + (-shift)` where `shift = (shiftX, -shiftY)` is a fixed offset from the constant table. In the refactored circuit, `ep_i = H − S + P_i` (M6), so each condition has coefficient 1 on H.

| Call Site | Gadget | Operands | Condition | Count | Coefficient on H |
|-----------|--------|----------|-----------|-------|------------------|
| Initial step (line 52-53) | affAdd | `dx = (-shift).x - H.x` | `H ≠ ±S` where `S = (shiftX, -shiftY)` | 2 | ±1 |
| Window loop, 128 iterations (lines 56-63) | affAdd | `dx = t_i.x - ep_i.x` | `ep_i ≠ ±T_i` for `i ∈ {0..127}` | 256 | 1 |
| **Fixed Base Total** | | | | **258** | |

### 2. Offsets (affDouble + affAdd) — 7 exceptions

The offset precomputation (lines 68-95) builds the tables `plus` (points of form `+3H + X`) and `minus` (points of form `-3H + X`) where `X ∈ {O, Q, R, Q+R}`.

| Call Site | Gadget | Operands | Condition | Count | Coefficient on H |
|-----------|--------|----------|-----------|-------|------------------|
| Line 68 | affDouble | denominator `2 * H.y` | `3H ≠ O` (H ≠ O on P-256) | 1 | 3 |
| Lines 75-77 | affAdd | `dx = Q.x - (3H).x`, `dx = R.x - (3H).x`, `dx = QR.x - (3H).x` | `3H ≠ ±X` for X ∈ {Q, R, Q+R} | 6 | ±3 |
| **Offsets Total** | | | | **7** | |

### 3. Ladder (elm + elmTo) — 767 exceptions

The ladder (lines 97-131) implements the alternating-offset ELM computation with 256 steps, starting from `acc₀ = -H` and ending with `acc₂₅₆ = -ep`. Each step `j` computes `acc_{j+1} = 2•acc_j + T_j` where `T_j` is selected from either the plus table (`+3H + X`) for even `j` or the minus table (`-3H + X`) for odd `j`. The alternating offset invariant ensures that `acc_j` has coefficient `(-1)^j` on `H`.

#### 3a. First denominators: `T_j ≠ ±acc_j` — 512 exceptions

In `elm_main` and `elmTo_main`, the first division uses `dx1 = T.x - A.x` where `A = acc_j` and `T = T_j`. This requires `T_j ≠ acc_j` and `T_j ≠ -acc_j` on the curve.

- **Call sites**: foldlRange 127 (254 elm calls) + peel step 254 (1 elm) + peel step 255 (1 elmTo) = **256 gadget calls**
- **Count**: 256 × 2 conditions = **512**

The coefficient on H in `T_j - acc_j` depends on the parity:
- For even j (plus table, T_j has coefficient +3):
  - When acc_j has coefficient -1: `T_j - acc_j` has coefficient `+3 - (-1) = +4`
  - When acc_j has coefficient +1: `T_j - acc_j` has coefficient `+3 - 1 = +2`
- For odd j (minus table, T_j has coefficient -3):
  - When acc_j has coefficient -1: `T_j - acc_j` has coefficient `-3 - (-1) = -2`
  - When acc_j has coefficient +1: `T_j - acc_j` has coefficient `-3 - 1 = -4`

**Coefficients on H: ±4, ±2** (signs alternate per parity as shown above)

#### 3b. Intermediate results: `acc_{j+1} ≠ O` for j < 255 — 255 exceptions

In `elm_ProverAssumptions` and `elmTo_ProverAssumptions`, the condition `(2 • toPt A + toPt T) ≠ 0` requires that the ELM result is not the point at infinity.

- For j < 255 (255 results), we need `acc_{j+1} ≠ O`
- The alternating offset invariant ensures coefficient ±1 on H in `acc_{j+1}`
- **Count**: **255**
- **Coefficient on H**: **±1**

| Call Site | Exception Type | Count | Coefficient on H |
|-----------|---------------|-------|------------------|
| elm/elmTo first division | `T_j ≠ ±acc_j` | 512 | ±4, ±2 |
| elm/elmTo ProverAssumptions | `acc_{j+1} ≠ O` (j < 255) | 255 | ±1 |
| **Ladder Total** | | **767** | |

## Divisions with No H Condition

The following witness-generation divisions do **not** impose conditions of the form `a•H ≠ B`. They are listed here for completeness.

| Gadget | Call Sites | Division Location | Count | Reason (no H condition needed) |
|--------|------------|-------------------|-------|--------------------------------|
| `nonzero` | `main` lines 30-32 | `inv = x⁻¹` for x ∈ {pkX, r, n−s} | 3 | Nonzero by Spec / GroupSpec, independent of H |
| `affDouble` | Offsets, line 68 | denominator `2·H.y` | 1 | Proved redundant: `Algebra.double_denominator_ne` (no 2-torsion on P-256) |
| `elm` / `elmTo` | Ladder, all 256 calls | Second denominator `A.x − xu` | 256 | Proved redundant: `Algebra.elm_second_denominator_ne` |
| `quotRow` | `ltOrder`, two calls | `q = sum · missing⁻¹` | 68 | `0⁻¹ = 0` keeps row satisfiable; condition is `missing = 0 → sum = 0`, independent of H |
| **Total divisions with no H condition** | | | **328** | |

## Summary Table (H-Dependent Exceptions Only)

| Section | Gadget | Exception Type | Count | Coefficient on H |
|---------|--------|---------------|-------|------------------|
| **Fixed Base** | affAdd | Initial: H ≠ ±S | 2 | ±1 |
| | affAdd | Window loop: ep_i ≠ ±T_i | 256 | 1 |
| **Offsets** | affDouble | 3H ≠ O | 1 | 3 |
| | affAdd | 3H ≠ ±X for X ∈ {Q, R, Q+R} | 6 | ±3 |
| **Ladder** | elm/elmTo | First denominators: T_j ≠ ±acc_j | 512 | +4, +2, -2, -4 (per parity) |
| | elm/elmTo | Intermediate: acc_{j+1} ≠ O (j < 255) | 255 | ±1 |
| **Total H-dependent exceptions** | | | **1032** | |

## Verification Against Code

Counts have been verified against:
- `Solution/Projected/Circuit.lean` — gadget call sites and loop structure
- `Solution/Projected/Gadgets.lean` — division locations in each gadget
- `Baseline/Projected/Algebra.lean` — redundancy proofs (`elm_second_denominator_ne`, `double_denominator_ne`)
- Plan text (lines 267–276 of `docs/ecdsa-proof-plan.md`) — starting counts and coefficient information
- `Baseline/Projected/OffsetExistence.lean` — `m = 1039` comment (reconciliation stated above)

---

*Generated for task S10 (T0.2 part g) — Exception catalogue for projected ECDSA circuit.*
