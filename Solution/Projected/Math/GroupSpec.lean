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

import Baseline.Projected.P256Bridge
import Baseline.Projected.AffineBridge
import Baseline.Projected.ProjectiveBridge
import Challenge.Specs.ECDSAP256Projected
import ECDSA.ECBridge

namespace Solution.Projected

open Challenge.Specs.ECDSAP256
open RepresentationBridge
open RepresentationBridge.P256
open WeierstrassCurve.Affine
open Baseline.Projected.AffineBridge

-- Use the AffineBridge.W as specified in the plan
abbrev W := Baseline.Projected.AffineBridge.W params

/-- Affine curve equation predicate: y^2 = x^3 + a*x + b -/
def OnCurve (x y : K) : Prop := y^2 = x^3 + params.a * x + params.b

/-- Connect OnCurve to the nonsingularity predicate needed for Point.some -/
lemma onCurve_iff_nonsingular (x y : K) (h : OnCurve x y) :
    W.Nonsingular x y :=
  Baseline.Projected.AffineBridge.short_nonsingular params x y h

/-- Create a point in W.Point from affine coordinates with a proof of OnCurve. -/
noncomputable def pt (x y : K) (h : OnCurve x y) : WeierstrassCurve.Affine.Point W :=
  WeierstrassCurve.Affine.Point.some x y (onCurve_iff_nonsingular x y h)

/-- The generator satisfies the curve equation.
    This is true by definition of the P-256 curve parameters. -/
lemma generator_on_curve_affine : OnCurve params.gx params.gy := by
  unfold OnCurve
  -- Use the projective generator on-curve fact
  have h_proj := RepresentationBridge.P256.generator_on_curve
  have h_sat := h_proj.1
  have hZ : ({ X := params.gx, Y := params.gy } : AffinePoint K).toProjective.Z = 1 := rfl
  unfold ProjectivePoint.SatisfiesCurveEquation at h_sat
  rw [hZ] at h_sat
  -- h_sat: gy*gy*1 = gx^3 + a*gx*1 + b*1
  -- Simplify and use ring
  have eq1 : params.gy * params.gy = params.gx * params.gx * params.gx + params.a * params.gx + params.b := by
    calc params.gy * params.gy
      _ = params.gy * params.gy * 1 := by ring
      _ = params.gx * params.gx * params.gx + params.a * params.gx * 1 * 1 + params.b * 1 * 1 * 1 := by rw [h_sat]
      _ = params.gx * params.gx * params.gx + params.a * params.gx + params.b := by ring
  show params.gy ^ 2 = params.gx ^ 3 + params.a * params.gx + params.b
  calc params.gy ^ 2
    _ = params.gy * params.gy := by ring
    _ = params.gx * params.gx * params.gx + params.a * params.gx + params.b := eq1
    _ = params.gx ^ 3 + params.a * params.gx + params.b := by ring

/-- The generator point G as a W.Point -/
noncomputable def G : WeierstrassCurve.Affine.Point W := 
  pt params.gx params.gy generator_on_curve_affine

/-! ## Bit round-trip lemma -/

/-- For any k, bitsToNat (padBits (natToBits k) params.kBits) = k -/
lemma natFromBits_padBits_natToBits (k : Nat) :
    bitsToNat (padBits (natToBits k) params.kBits) = k :=
  bitsToNat_padBits k params.kBits

/-! ## Bridge lemmas: Projective Longfellow → Affine Mathlib -/

/-- The bridge map from Longfellow projective points to Mathlib affine points. -/
noncomputable def φ (p : ProjectivePoint K) (h : p.IsOnCurve params) : WeierstrassCurve.Affine.Point W :=
  WeierstrassCurve.Projective.Point.toAffineAddEquiv params.toMathlib (p.toMathlibPoint params h)

/-- φ is additive: φ (addE p q) = φ p + φ q -/
lemma φ_add (p q : ProjectivePoint K) (hp : p.IsOnCurve params) (hq : q.IsOnCurve params)
    [h_ell : (params.toMathlib).IsElliptic]
    [CurveHasNoPointsOfOrder2 params] [NeZero (2 : K)] [NeZero (3 : K)] :
    φ (addE p q params) (addE_on_curve p q params hp hq) = φ p hp + φ q hq := by
  unfold φ
  have h_on_add := addE_on_curve p q params hp hq
  -- Use toMathlibPoint_add
  have h_eq1 : (addE p q params).toMathlibPoint params h_on_add =
      p.toMathlibPoint params hp + q.toMathlibPoint params hq :=
    toMathlibPoint_add p q params hp hq
  have h_eq2 : WeierstrassCurve.Projective.Point.toAffineAddEquiv params.toMathlib
      ((addE p q params).toMathlibPoint params h_on_add) =
      WeierstrassCurve.Projective.Point.toAffineAddEquiv params.toMathlib
        (p.toMathlibPoint params hp) +
      WeierstrassCurve.Projective.Point.toAffineAddEquiv params.toMathlib
        (q.toMathlibPoint params hq) := by
    rw [h_eq1]
    exact map_add _ _ _
  exact h_eq2

/-- φ respects scalar multiplication by bit lists: φ (bsmul bits p) = (bitsToNat bits) • φ p -/
lemma φ_bsmul (bits : List Bool) (p : ProjectivePoint K) (hp : p.IsOnCurve params)
    [h_ell : (params.toMathlib).IsElliptic]
    [CurveHasNoPointsOfOrder2 params] [NeZero (2 : K)] [NeZero (3 : K)] :
    φ (bsmul bits p params) (bsmul_on_curve bits p params hp) = (bitsToNat bits) • φ p hp := by
  unfold φ
  -- Use toMathlibPoint_bsmul
  have h_eq1 : (bsmul bits p params).toMathlibPoint params (bsmul_on_curve bits p params hp) =
      (bitsToNat bits) • (p.toMathlibPoint params hp) :=
    toMathlibPoint_bsmul bits p params hp
  have h_eq2 : WeierstrassCurve.Projective.Point.toAffineAddEquiv params.toMathlib
      ((bsmul bits p params).toMathlibPoint params (bsmul_on_curve bits p params hp)) =
      (bitsToNat bits) • WeierstrassCurve.Projective.Point.toAffineAddEquiv params.toMathlib
        (p.toMathlibPoint params hp) := by
    rw [h_eq1]
    exact map_nsmul _ _ _
  exact h_eq2

/-- φ maps infinity to 0 -/
lemma φ_infinity [h_ell : (params.toMathlib).IsElliptic] :
    φ infinityPoint (infinity_on_curve params) = 0 := by
  unfold φ
  rw [toMathlibPoint_infinity params (infinity_on_curve params)]
  exact map_zero _

/-- φ on an affine point equals pt -/
lemma φ_toProjective_eq_pt (x y : K) (h : OnCurve x y) :
    φ (AffinePoint.toProjective {X := x, Y := y}) 
      (affine_to_projective_on_curve {X := x, Y := y} params (by
        show ({ X := x, Y := y } : AffinePoint K).IsOnCurve params
        unfold OnCurve at h
        calc y * y
          _ = y ^ 2 := by ring
          _ = x ^ 3 + params.a * x + params.b := h
          _ = x * x * x + params.a * x + params.b := by ring)) = pt x y h := by
  -- AGENT-SORRY: Need to prove this using liftAffine_fromAffine and AddEquiv.right_inv
  sorry

/-- φ p = 0 ↔ p.Z = 0 -/
lemma φ_eq_zero_iff_Z_eq_zero (p : ProjectivePoint K) (h : p.IsOnCurve params)
    [h_ell : (params.toMathlib).IsElliptic] :
    φ p h = 0 ↔ p.Z = 0 := by
  unfold φ
  constructor
  · intro h_zero
    -- φ p h = 0 means toAffineAddEquiv (toMathlibPoint p) = 0
    -- This means toMathlibPoint p is the projective zero (infinity)
    have h_proj_zero : p.toMathlibPoint params h = 0 := by
      have : WeierstrassCurve.Projective.Point.toAffineAddEquiv params.toMathlib (p.toMathlibPoint params h) = 0 := h_zero
      have : WeierstrassCurve.Projective.Point.toAffineAddEquiv params.toMathlib (p.toMathlibPoint params h) =
          WeierstrassCurve.Projective.Point.toAffineAddEquiv params.toMathlib 0 := by rw [this, map_zero]
      exact (WeierstrassCurve.Projective.Point.toAffineAddEquiv params.toMathlib).injective this
    -- toMathlibPoint p = 0 means p is projectively equivalent to infinity
    have h_equiv : ProjectiveEquiv p infinityPoint := by
      rw [← toMathlibPoint_eq_iff_ProjectiveEquiv p infinityPoint params h (infinity_on_curve params)]
      rw [h_proj_zero, toMathlibPoint_infinity params (infinity_on_curve params)]
    -- p is projectively equivalent to infinity, so p.Z = 0
    rcases h_equiv with ⟨c, hc_ne, h_equiv_eq⟩
    have : p.Z = (c • infinityPoint).Z := by rw [h_equiv_eq]
    simp [infinityPoint] at this
    exact this
  · intro hZ
    -- p.Z = 0, so toMathlibPoint p = 0
    -- Then φ p h = toAffineAddEquiv 0 = 0
    have h_proj_zero : p.toMathlibPoint params h = 0 := by
      have h_on := h
      have hZ0 : p.Z = 0 := hZ
      have hX0 : p.X = 0 := ProjectivePoint.X_eq_zero_of_Z_eq_zero p params h hZ0
      -- p = {0, p.Y, 0} which is projectively equivalent to infinity
      have hY_ne : p.Y ≠ 0 := ProjectivePoint.Y_ne_zero_of_Z_eq_zero p params h hZ0
      have h_equiv : ProjectiveEquiv p infinityPoint := ⟨p.Y, hY_ne, by ext <;> simp [infinityPoint, hX0, hZ0]⟩
      have h_eq : p.toMathlibPoint params h = infinityPoint.toMathlibPoint params (infinity_on_curve params) := by
        rw [toMathlibPoint_eq_iff_ProjectiveEquiv p infinityPoint params h (infinity_on_curve params)]
        exact h_equiv
      rw [h_eq, toMathlibPoint_infinity params (infinity_on_curve params)]
    rw [h_proj_zero, map_zero]

/-! ## Additional bridge lemmas for OriginalFiniteSums -/

/-- Connect OnCurve to AffinePoint.IsOnCurve -/
lemma onCurve_iff_isOnCurve (x y : K) : OnCurve x y ↔ ({ X := x, Y := y } : AffinePoint K).IsOnCurve params := by
  simp only [OnCurve, AffinePoint.IsOnCurve]
  constructor <;> intro h <;> ring_nf at h ⊢ <;> exact h

-- OriginalFiniteSums from RepresentationIndependent
abbrev OriginalFiniteSums (pk : AffinePoint K) (rx ry : K) : Prop :=
  RepresentationBridge.OriginalFiniteSums pk rx ry params

-- ScalarCombination from NaturalBoundLF -/
def ScalarCombination (pk : AffinePoint K) (E r t : Nat) (ry : K) : ProjectivePoint K :=
  RepresentationBridge.ScalarCombination pk E r t ry params

/-- For an on-curve projective point, toMathlibPoint p = 0 iff p.Z = 0 -/
lemma toMathlibPoint_eq_zero_iff_Z_eq_zero (p : ProjectivePoint K) (h_on : p.IsOnCurve params) :
    p.toMathlibPoint params h_on = 0 ↔ p.Z = 0 := by
  constructor
  · intro h_zero
    -- toMathlibPoint p = 0, so p is projectively equivalent to infinityPoint
    have h_equiv : ProjectiveEquiv p infinityPoint := by
      rw [← toMathlibPoint_eq_iff_ProjectiveEquiv p infinityPoint params h_on (infinity_on_curve params)]
      rw [h_zero, toMathlibPoint_infinity params (infinity_on_curve params)]
    -- p = c • infinityPoint for some c ≠ 0
    rcases h_equiv with ⟨c, hc_ne, h_equiv_eq⟩
    -- infinityPoint = {0, 1, 0}, so (c • infinityPoint).Z = c * 0 = 0
    have : p.Z = (c • infinityPoint).Z := by rw [h_equiv_eq]
    simp [infinityPoint] at this
    exact this
  · intro hZ
    -- p.Z = 0 and p is on curve implies p.X = 0
    have hX : p.X = 0 := ProjectivePoint.X_eq_zero_of_Z_eq_zero p params h_on hZ
    -- So p = {0, p.Y, 0} which is projectively equivalent to infinityPoint = {0, 1, 0}
    have hY_ne : p.Y ≠ 0 := ProjectivePoint.Y_ne_zero_of_Z_eq_zero p params h_on hZ
    have h_equiv : ProjectiveEquiv p infinityPoint := by
      refine ⟨p.Y, hY_ne, ?_⟩
      ext <;> simp [infinityPoint, hX, hZ]
    -- p.toMathlibPoint = infinityPoint.toMathlibPoint = 0
    have h_eq : p.toMathlibPoint params h_on = infinityPoint.toMathlibPoint params (infinity_on_curve params) := by
      rw [toMathlibPoint_eq_iff_ProjectiveEquiv p infinityPoint params h_on (infinity_on_curve params)]
      exact h_equiv
    rw [h_eq, toMathlibPoint_infinity params (infinity_on_curve params)]

/-- ScalarCombination is on the curve -/
private lemma scalarCombination_on_curve (pk : AffinePoint K) (E r t : Nat) (ry : K)
    (h_pk : pk.IsOnCurve params) (h_R : AffinePoint.IsOnCurve {X := (r : K), Y := ry} params) :
    (ScalarCombination pk E r t ry).IsOnCurve params := by
  unfold ScalarCombination RepresentationBridge.ScalarCombination
  apply addE_on_curve
  apply addE_on_curve
  · exact bsmul_on_curve _ _ _ generator_on_curve
  · exact bsmul_on_curve _ _ _ (affine_to_projective_on_curve _ _ h_pk)
  · exact bsmul_on_curve _ _ _ (affine_to_projective_on_curve _ _ h_R)

/-- For an on-curve ScalarCombination with X=0 and Z=0, the toMathlibPoint is 0 -/
lemma scalarCombination_XZ_zero_iff_group_zero (pk : AffinePoint K) (E r t : Nat) (ry : K)
    (h_pk : pk.IsOnCurve params) (h_R : AffinePoint.IsOnCurve {X := (r : K), Y := ry} params) :
    let h_on := scalarCombination_on_curve pk E r t ry h_pk h_R
    (ScalarCombination pk E r t ry).X = 0 ∧ (ScalarCombination pk E r t ry).Z = 0 ↔
    (ScalarCombination pk E r t ry).toMathlibPoint params h_on = 0 := by
  intro h_on
  constructor
  · intro ⟨hX, hZ⟩
    exact (toMathlibPoint_eq_zero_iff_Z_eq_zero _ h_on).mpr hZ
  · intro h_zero
    have hZ : (ScalarCombination pk E r t ry).Z = 0 := (toMathlibPoint_eq_zero_iff_Z_eq_zero _ h_on).mp h_zero
    have hX : (ScalarCombination pk E r t ry).X = 0 :=
      ProjectivePoint.X_eq_zero_of_Z_eq_zero _ params h_on hZ
    exact ⟨hX, hZ⟩

/-! ## GroupSpec definition -/

/-- GroupSpec definition as quoted in the plan.
Note: r and s are of type K (ZMod p), and r.val, s.val are their natural number representatives.
All operations (+, •, 0) are on WeierstrassCurve.Affine.Point W (the affine Mathlib point type). -/
def GroupSpec (pkX pkY digest r s : K) : Prop :=
  ∃ (E t : ℕ) (ry : K) (hQ : OnCurve pkX pkY) (hR : OnCurve r ry),
    E < 2^256 ∧ (E : K) = digest ∧ r.val < n ∧ t < n ∧ n - t = s.val ∧
    r ≠ 0 ∧ (t : K) ≠ 0 ∧ pkX ≠ 0 ∧
    G + pt pkX pkY hQ ≠ 0 ∧ pt r ry hR + G ≠ 0 ∧ pt r ry hR + pt pkX pkY hQ ≠ 0 ∧
    G + (pt r ry hR + pt pkX pkY hQ) ≠ 0 ∧
    E • G + r.val • pt pkX pkY hQ + t • pt r ry hR = 0

/-- Main theorem: Spec is equivalent to GroupSpec -/
theorem spec_iff_groupSpec (pkX pkY digest r s : K) :
    Challenge.Specs.ECDSAP256Projected.Spec pkX pkY digest r s ↔ GroupSpec pkX pkY digest r s := by
  -- Connect Spec to BoundLF to RepresentationIndependentLF
  have h_spec_boundlf : Challenge.Specs.ECDSAP256Projected.Spec pkX pkY digest r s ↔
      BoundLF {X := pkX, Y := pkY} digest r.val s.val n params := by
    unfold Challenge.Specs.ECDSAP256Projected.Spec BoundLF
    constructor <;> intro ⟨w, h1, h2, h3⟩ <;> exact ⟨w, h1, h2, h3⟩
  have h_boundlf_rep : BoundLF {X := pkX, Y := pkY} digest r.val s.val n params ↔
      RepresentationIndependentLF {X := pkX, Y := pkY} digest r.val s.val n params :=
    p256_boundLF_iff_representation_independent {X := pkX, Y := pkY} digest r.val s.val
  rw [h_spec_boundlf, h_boundlf_rep]
  unfold GroupSpec RepresentationIndependentLF
  constructor
  · -- RepresentationIndependentLF → GroupSpec
    rintro ⟨E, t, ry, hE, he, hr, ht, hs, hpk, hR, hrnz, htnz, hpkz, hfinite, hx, hz⟩
    -- We need to provide: hQ, hR, hrnz', htnz', hpkz', h1, h2, h3, h4, heq
    refine ⟨E, t, ry, ?hQ, ?hR, hE, he, hr, ht, hs, ?hrnz', ?htnz', ?hpkz', ?h1, ?h2, ?h3, ?h4, ?heq⟩
    · -- hQ: OnCurve pkX pkY from hpk
      rw [onCurve_iff_isOnCurve]
      exact hpk
    · -- hR: OnCurve r ry from hR
      rw [onCurve_iff_isOnCurve]
      convert hR using 1
      simp [ZMod.natCast_val, ZMod.cast_id]
    · -- hrnz': r ≠ 0 from hrnz
      convert hrnz using 1
      simp [ZMod.natCast_val, ZMod.cast_id]
    · -- htnz': (t : K) ≠ 0 from htnz
      exact htnz
    · -- hpkz': pkX ≠ 0 from hpkz
      rw [← onCurve_iff_isOnCurve] at hpk
      -- hpkz is {X := pkX, Y := pkY}.X ≠ 0 which is pkX ≠ 0
      exact hpkz
    · -- h1: G + pt pkX pkY hQ ≠ 0 from hfinite.1
      -- AGENT-SORRY: Need to connect OriginalFiniteSums to the 4 non-zero affine conditions using φ and φ_eq_zero_iff_Z_eq_zero
      sorry
    · -- h2: pt r ry hR + G ≠ 0 from hfinite.2.1
      -- AGENT-SORRY: Need to connect OriginalFiniteSums to the 4 non-zero affine conditions using φ and φ_eq_zero_iff_Z_eq_zero
      sorry
    · -- h3: pt r ry hR + pt pkX pkY hQ ≠ 0 from hfinite.2.2.1
      -- AGENT-SORRY: Need to connect OriginalFiniteSums to the 4 non-zero affine conditions using φ and φ_eq_zero_iff_Z_eq_zero
      sorry
    · -- h4: G + (pt r ry hR + pt pkX pkY hQ) ≠ 0 from hfinite.2.2.2
      -- AGENT-SORRY: Need to connect OriginalFiniteSums to the 4 non-zero affine conditions using φ and φ_eq_zero_iff_Z_eq_zero
      sorry
    · -- heq: the group equation from hx, hz
      -- AGENT-SORRY: Need to connect ScalarCombination .X=0 ∧ .Z=0 to the group equation using φ, φ_bsmul, φ_add, and scalarCombination_XZ_zero_iff_group_zero
      sorry
  · -- GroupSpec → RepresentationIndependentLF
    -- AGENT-SORRY: Need to complete the backward direction using φ and φ_eq_zero_iff_Z_eq_zero
    sorry

end Solution.Projected
