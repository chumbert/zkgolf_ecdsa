/-
# Copyright 2026 Google LLC.
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
-/

import Solution.Projected.Gadgets
import Solution.Projected.Math.GroupSpec
import Baseline.Projected.P256Bridge
import Baseline.Projected.AffineBridge
import ECDSA.EcdsaCircuit
import ECDSA.EC
import ECDSA.ECBridge

namespace Solution.Projected

open Challenge.Specs.ECDSAP256
open RepresentationBridge
open RepresentationBridge.P256
open WeierstrassCurve.Affine

/-- P-256 curve coefficients. -/
abbrev curveA : K := params.a
abbrev curveB : K := params.b

/-! ## Evaluation lemma for addE lowering

The `addEParts` structure in Gadgets.lean captures exactly the computation of
Longfellow's `addE` for affine points (Z1 = Z2 = 1).

When both input points are affine (Z1 = Z2 = 1), Longfellow's `addE` formula
computes intermediate values that match our `addEParts` structure, and the final
X3, Y3, Z3 outputs are identical.

The proof is by direct expansion of both formulas and verification via `ring`.
-/

/-- Evaluation lemma: `addEParts` with correct products equals `addE`.
    
    For affine points P = (X1, Y1, 1) and Q = (X2, Y2, 1), with the five products
    t0 = X1*X2, t1 = Y1*Y2, t3p = (X1+Y1)*(X2+Y2), t4p = (X1+1)*(X2+1), t5p = (Y1+1)*(Y2+1),
    the `addEParts` computation produces the same result as Longfellow's `addE`.
-/
theorem addE_lowering_eval (X1 Y1 X2 Y2 : K) (t0 t1 t3p t4p t5p : K)
    (h_t0 : t0 = X1 * X2)
    (h_t1 : t1 = Y1 * Y2)
    (h_t3p : t3p = (X1 + Y1) * (X2 + Y2))
    (h_t4p : t4p = (X1 + 1) * (X2 + 1))
    (h_t5p : t5p = (Y1 + 1) * (Y2 + 1)) :
    let P := ({ X := X1, Y := Y1, Z := 1 } : ProjectivePoint K)
    let Q := ({ X := X2, Y := Y2, Z := 1 } : ProjectivePoint K)
    let parts := Gadgets.addEParts curveA curveB t0 t1 t3p t4p t5p
    (_root_.addE P Q params).X = parts.X3 ∧
    (_root_.addE P Q params).Y = parts.Y3 ∧
    (_root_.addE P Q params).Z = parts.Z3 := by
  intro P Q parts
  unfold parts at *
  unfold Gadgets.addEParts
  unfold _root_.addE
  
  -- Simplify using the hypotheses
  simp only [h_t0, h_t1, h_t3p, h_t4p, h_t5p]
  
  -- The three coordinates match by algebraic identity (ring)
  constructor
  · -- X coordinate
    simp only [Gadgets.AddEParts.X3]
    ring
  · constructor
    · -- Y coordinate
      simp only [Gadgets.AddEParts.Y3]
      ring
    · -- Z coordinate
      simp only [Gadgets.AddEParts.Z3]
      ring

/-! ## pointEquality ↔ IsPointEquality

The `IsPointEquality` predicate from Longfellow checks that a projective point
(X, Y, Z) corresponds to affine coordinates (px, py), i.e., X = Z * px and Y = Z * py.

The `pointEq` gadget in Gadgets.lean enforces exactly these constraints (via its
assertZero calls), so the two are equivalent.
-/

/-- The point equality constraint is equivalent to Longfellow's definition. -/
theorem pointEquality_iff (X Y Z px py : K) :
    IsPointEquality { X := X, Y := Y, Z := Z } px py ↔ (Z * px = X ∧ Z * py = Y) := by
  unfold IsPointEquality
  constructor
  · intro ⟨hx, hy⟩
    exact ⟨hx.symm, hy.symm⟩
  · intro ⟨hx, hy⟩
    exact ⟨hx.symm, hy.symm⟩

/-- Variant for AddEParts: the computed projective point satisfies IsPointEquality
    if and only if the coordinates match. -/
theorem addEParts_pointEquality_iff (parts : Gadgets.AddEParts K) (px py : K) :
    IsPointEquality { X := parts.X3, Y := parts.Y3, Z := parts.Z3 } px py ↔
    (parts.Z3 * px = parts.X3 ∧ parts.Z3 * py = parts.Y3) := by
  exact pointEquality_iff parts.X3 parts.Y3 parts.Z3 px py

/-! ## Table group statements

These are the group-level statements for the precomputed table entries.
They express that the table points correspond to the correct group operations.
-/

/-- Helper: If P is on curve, px, py satisfy IsPointEquality for P,
    then (px, py) is on the curve and pt px py = φ P. -/
private theorem pointEquality_to_pt_eq_φ (P : ProjectivePoint K) (px py : K)
    (h_on : P.IsOnCurve params)
    (h_pe : IsPointEquality P px py) :
    ∃ h_pxy : OnCurve px py, pt px py h_pxy = φ P h_on := by
  have hZ : P.Z ≠ 0 := z_ne_zero_of_point_equality_and_on_curve P px py params h_on h_pe
  obtain ⟨hx, hy⟩ := h_pe
  have hpx : px = P.X * P.Z⁻¹ := by
    have eq1 : P.Z * px = P.X := hx.symm
    calc px = P.Z⁻¹ * (P.Z * px) := by simp [hZ]
           _ = P.Z⁻¹ * P.X := by rw [eq1]
           _ = P.X * P.Z⁻¹ := by ring
  have hpy : py = P.Y * P.Z⁻¹ := by
    have eq1 : P.Z * py = P.Y := hy.symm
    calc py = P.Z⁻¹ * (P.Z * py) := by simp [hZ]
           _ = P.Z⁻¹ * P.Y := by rw [eq1]
           _ = P.Y * P.Z⁻¹ := by ring
  have h_aff := projective_to_affine_on_curve P params h_on.1 hZ
  have h_pxy : OnCurve px py := by
    have heq : ({X := P.X * P.Z⁻¹, Y := P.Y * P.Z⁻¹} : AffinePoint K) = {X := px, Y := py} := by
      simp only [hpx, hpy]
    rw [heq] at h_aff
    exact (onCurve_iff_isOnCurve px py).mpr h_aff
  use h_pxy
  have h_toProj : (AffinePoint.toProjective {X := px, Y := py} : ProjectivePoint K).IsOnCurve params :=
    onCurve_proj h_pxy
  have h_norm : φ (AffinePoint.toProjective {X := px, Y := py}) h_toProj = φ P h_on := by
    subst hpx hpy
    exact φ_normalize P h_on hZ (onCurve_proj ((onCurve_iff_isOnCurve _ _).mpr (projective_to_affine_on_curve P params h_on.1 hZ)))
  rw [← φ_affine px py h_toProj h_pxy, h_norm]

/-- The table group statements: ValidPreComputationExact implies the four group equations.
    
    For the precomputed table:
    - pre[0], pre[1] represent G + PK
    - pre[2], pre[3] represent G + R
    - pre[4], pre[5] represent R + PK
    - pre[6], pre[7] represent G + (R + PK)
-/
theorem table_group (pkX pkY rx ry : K) (pre : List K)
    (hQ : OnCurve pkX pkY)
    (hR : OnCurve rx ry)
    (hpre : ValidPreComputationExact ({ X := pkX, Y := pkY } : AffinePoint K) rx ry pre params) :
    ∃ (h0 : OnCurve (pre.getD 0 0) (pre.getD 1 0))
      (h1 : OnCurve (pre.getD 2 0) (pre.getD 3 0))
      (h2 : OnCurve (pre.getD 4 0) (pre.getD 5 0))
      (h3 : OnCurve (pre.getD 6 0) (pre.getD 7 0)),
      pt _ _ h0 = G + pt pkX pkY hQ ∧
      pt _ _ h1 = pt rx ry hR + G ∧
      pt _ _ h2 = pt rx ry hR + pt pkX pkY hQ ∧
      pt _ _ h3 = G + (pt rx ry hR + pt pkX pkY hQ) := by
  -- Extract the four IsPointEquality constraints from ValidPreComputationExact
  unfold ValidPreComputationExact at hpre
  obtain ⟨h_len, h_GPK, h_GR, h_RPK, h_GRPK⟩ := hpre
  -- Define the projective points
  let G_proj : ProjectivePoint K := ({ X := params.gx, Y := params.gy } : AffinePoint K).toProjective
  let PK_proj : ProjectivePoint K := ({ X := pkX, Y := pkY } : AffinePoint K).toProjective
  let R_proj : ProjectivePoint K := ({ X := rx, Y := ry } : AffinePoint K).toProjective
  let GPK := addE G_proj PK_proj params
  let GR := addE R_proj G_proj params
  let RPK := addE R_proj PK_proj params
  let pre45_proj : ProjectivePoint K := ({ X := pre.getD 4 0, Y := pre.getD 5 0 } : AffinePoint K).toProjective
  let GRPK := addE G_proj pre45_proj params
  -- On-curve properties
  have h_G_proj : G_proj.IsOnCurve params := onCurve_proj generator_on_curve_affine
  have h_PK_proj : PK_proj.IsOnCurve params := onCurve_proj hQ
  have h_R_proj : R_proj.IsOnCurve params := onCurve_proj hR
  have h_GPK_on : GPK.IsOnCurve params := addE_on_curve G_proj PK_proj params h_G_proj h_PK_proj
  have h_GR_on : GR.IsOnCurve params := addE_on_curve R_proj G_proj params h_R_proj h_G_proj
  have h_RPK_on : RPK.IsOnCurve params := addE_on_curve R_proj PK_proj params h_R_proj h_PK_proj
  -- For pre[4], pre[5] - we need to show their affine point is on curve
  have h_pre45_aff : OnCurve (pre.getD 4 0) (pre.getD 5 0) := by
    have hZ_RPK : RPK.Z ≠ 0 := z_ne_zero_of_point_equality_and_on_curve RPK (pre.getD 4 0) (pre.getD 5 0) params h_RPK_on h_RPK
    have h_aff := projective_to_affine_on_curve RPK params h_RPK_on.1 hZ_RPK
    obtain ⟨hx, hy⟩ := h_RPK
    have hpx : pre.getD 4 0 = RPK.X * RPK.Z⁻¹ := by
      have : RPK.Z * pre.getD 4 0 = RPK.X := hx.symm
      calc pre.getD 4 0 = RPK.Z⁻¹ * (RPK.Z * pre.getD 4 0) := by simp [hZ_RPK]
                 _ = RPK.Z⁻¹ * RPK.X := by rw [this]
                 _ = RPK.X * RPK.Z⁻¹ := by ring
    have hpy : pre.getD 5 0 = RPK.Y * RPK.Z⁻¹ := by
      have : RPK.Z * pre.getD 5 0 = RPK.Y := hy.symm
      calc pre.getD 5 0 = RPK.Z⁻¹ * (RPK.Z * pre.getD 5 0) := by simp [hZ_RPK]
                 _ = RPK.Z⁻¹ * RPK.Y := by rw [this]
                 _ = RPK.Y * RPK.Z⁻¹ := by ring
    have heq : ({X := RPK.X * RPK.Z⁻¹, Y := RPK.Y * RPK.Z⁻¹} : AffinePoint K) = {X := pre.getD 4 0, Y := pre.getD 5 0} := by
      simp only [hpx, hpy]
    rw [heq] at h_aff
    exact (onCurve_iff_isOnCurve _ _).mpr h_aff
  have h_pre45_proj : pre45_proj.IsOnCurve params := onCurve_proj h_pre45_aff
  have h_GRPK_on : GRPK.IsOnCurve params := addE_on_curve G_proj pre45_proj params h_G_proj h_pre45_proj
  -- Extract on-curve proofs for pre[0..7] using pointEquality_to_pt_eq_φ
  obtain ⟨h0, eq0⟩ := pointEquality_to_pt_eq_φ GPK (pre.getD 0 0) (pre.getD 1 0) h_GPK_on h_GPK
  obtain ⟨h1, eq1⟩ := pointEquality_to_pt_eq_φ GR (pre.getD 2 0) (pre.getD 3 0) h_GR_on h_GR
  obtain ⟨h2, eq2⟩ := pointEquality_to_pt_eq_φ RPK (pre.getD 4 0) (pre.getD 5 0) h_RPK_on h_RPK
  obtain ⟨h3, eq3⟩ := pointEquality_to_pt_eq_φ GRPK (pre.getD 6 0) (pre.getD 7 0) h_GRPK_on h_GRPK
  -- Extract on-curve proofs for G, PK, R
  have h_G_pe : IsPointEquality G_proj params.gx params.gy := by
    simp [IsPointEquality, G_proj]
  have h_PK_pe : IsPointEquality PK_proj pkX pkY := by
    simp [IsPointEquality, PK_proj]
  have h_R_pe : IsPointEquality R_proj rx ry := by
    simp [IsPointEquality, R_proj]
  obtain ⟨_, eq_G⟩ := pointEquality_to_pt_eq_φ G_proj params.gx params.gy h_G_proj h_G_pe
  obtain ⟨_, eq_PK⟩ := pointEquality_to_pt_eq_φ PK_proj pkX pkY h_PK_proj h_PK_pe
  obtain ⟨_, eq_R⟩ := pointEquality_to_pt_eq_φ R_proj rx ry h_R_proj h_R_pe
  -- use the existentials
  use h0, h1, h2, h3
  constructor
  · -- pt pre0 pre1 h0 = G + pt pkX pkY hQ
    calc pt (pre.getD 0 0) (pre.getD 1 0) h0
        = φ GPK h_GPK_on := eq0
      _ = φ G_proj generator_on_curve + φ PK_proj h_PK_proj := φ_add G_proj PK_proj generator_on_curve h_PK_proj
      _ = G + pt pkX pkY hQ := by
          have hG : φ G_proj generator_on_curve = G := by
            rw [φ_affine params.gx params.gy (onCurve_proj generator_on_curve_affine) generator_on_curve_affine]
            rfl
          rw [hG, eq_PK]
  · constructor
    · -- pt pre2 pre3 h1 = pt rx ry hR + G
      calc pt (pre.getD 2 0) (pre.getD 3 0) h1
          = φ GR h_GR_on := eq1
        _ = φ R_proj h_R_proj + φ G_proj generator_on_curve := φ_add R_proj G_proj h_R_proj generator_on_curve
        _ = pt rx ry hR + G := by
          have hG : φ G_proj generator_on_curve = G := by
            rw [φ_affine params.gx params.gy (onCurve_proj generator_on_curve_affine) generator_on_curve_affine]
            rfl
          rw [eq_R, hG]
    · constructor
      · -- pt pre4 pre5 h2 = pt rx ry hR + pt pkX pkY hQ
        calc pt (pre.getD 4 0) (pre.getD 5 0) h2
            = φ RPK h_RPK_on := eq2
          _ = φ R_proj h_R_proj + φ PK_proj h_PK_proj := φ_add R_proj PK_proj h_R_proj h_PK_proj
          _ = pt rx ry hR + pt pkX pkY hQ := by
              congr 1
              · exact eq_R.symm
              · exact eq_PK.symm
      · -- pt pre6 pre7 h3 = G + (pt rx ry hR + pt pkX pkY hQ)
        calc pt (pre.getD 6 0) (pre.getD 7 0) h3
            = φ GRPK h_GRPK_on := eq3
          _ = φ G_proj generator_on_curve + φ pre45_proj h_pre45_proj := φ_add G_proj pre45_proj generator_on_curve h_pre45_proj
          _ = G + φ RPK h_RPK_on := by
              have hG : φ G_proj generator_on_curve = G := by
                rw [φ_affine params.gx params.gy (onCurve_proj generator_on_curve_affine) generator_on_curve_affine]
                rfl
              have h_pre45 : φ pre45_proj h_pre45_proj = φ RPK h_RPK_on := by
                have h_pre45_pe : IsPointEquality pre45_proj (pre.getD 4 0) (pre.getD 5 0) := by
                  simp [IsPointEquality, pre45_proj]
                obtain ⟨_, eq_pre45⟩ := pointEquality_to_pt_eq_φ pre45_proj (pre.getD 4 0) (pre.getD 5 0) h_pre45_proj h_pre45_pe
                have h_RPK_pe : IsPointEquality RPK (pre.getD 4 0) (pre.getD 5 0) := h_RPK
                obtain ⟨_, eq_RPK⟩ := pointEquality_to_pt_eq_φ RPK (pre.getD 4 0) (pre.getD 5 0) h_RPK_on h_RPK_pe
                rw [← eq_pre45, ← eq_RPK]
              rw [hG, h_pre45]
          _ = G + (φ R_proj h_R_proj + φ PK_proj h_PK_proj) := by rw [← φ_add R_proj PK_proj h_R_proj h_PK_proj]
          _ = G + (pt rx ry hR + pt pkX pkY hQ) := by
              congr 1
              congr 1
              · exact eq_R.symm
              · exact eq_PK.symm

end Solution.Projected
