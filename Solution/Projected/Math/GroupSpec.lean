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
  unfold φ pt ProjectivePoint.toMathlibPoint
  simp only [WeierstrassCurve.Projective.Point.toAffineAddEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [WeierstrassCurve.Projective.Point.toAffineLift_of_Z_ne_zero
    (by simp [ProjectivePoint.toMathlib, AffinePoint.toProjective])]
  simp [ProjectivePoint.toMathlib, AffinePoint.toProjective]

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

/-! ## Translation lemmas (finite sums, scalar combination) -/

theorem φ_affine (x y : K) (hp : (AffinePoint.toProjective {X := x, Y := y} : ProjectivePoint K).IsOnCurve params)
    (h : OnCurve x y) : φ (AffinePoint.toProjective {X := x, Y := y}) hp = pt x y h := by
  unfold φ pt ProjectivePoint.toMathlibPoint
  simp only [WeierstrassCurve.Projective.Point.toAffineAddEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [WeierstrassCurve.Projective.Point.toAffineLift_of_Z_ne_zero
    (by simp [ProjectivePoint.toMathlib, AffinePoint.toProjective])]
  simp [ProjectivePoint.toMathlib, AffinePoint.toProjective]

theorem φ_normalize (p : ProjectivePoint K) (hp : p.IsOnCurve params) (hz : p.Z ≠ 0)
    (hq : (AffinePoint.toProjective {X := p.X * p.Z⁻¹, Y := p.Y * p.Z⁻¹} : ProjectivePoint K).IsOnCurve params) :
    φ (AffinePoint.toProjective {X := p.X * p.Z⁻¹, Y := p.Y * p.Z⁻¹}) hq = φ p hp := by
  unfold φ
  congr 1
  rw [toMathlibPoint_eq_iff_ProjectiveEquiv _ _ params hq hp]
  refine ⟨p.Z⁻¹, inv_ne_zero hz, ?_⟩
  ext <;> simp [hz] <;> ring

theorem φ_ne_zero_iff (p : ProjectivePoint K) (h : p.IsOnCurve params) : φ p h ≠ 0 ↔ p.Z ≠ 0 :=
  not_congr (φ_eq_zero_iff_Z_eq_zero p h)

theorem onCurve_proj {x y : K} (h : OnCurve x y) :
    (AffinePoint.toProjective {X := x, Y := y} : ProjectivePoint K).IsOnCurve params :=
  affine_to_projective_on_curve _ _ ((onCurve_iff_isOnCurve x y).mp h)

theorem G_eq : G = φ (AffinePoint.toProjective {X := params.gx, Y := params.gy}) generator_on_curve :=
  (φ_affine _ _ _ generator_on_curve_affine).symm

/-- The four finite-sum exclusions, translated. -/
theorem finiteSums_iff (pkX pkY r ry : K) (hQ : OnCurve pkX pkY) (hR : OnCurve r ry) :
    OriginalFiniteSums {X := pkX, Y := pkY} r ry ↔
      (G + pt pkX pkY hQ ≠ 0 ∧ pt r ry hR + G ≠ 0 ∧ pt r ry hR + pt pkX pkY hQ ≠ 0 ∧
       G + (pt r ry hR + pt pkX pkY hQ) ≠ 0) := by
  have hGp := generator_on_curve
  have hQp := onCurve_proj hQ
  have hRp := onCurve_proj hR
  have eQ := φ_affine _ _ hQp hQ
  have eR := φ_affine _ _ hRp hR
  set Gp := (AffinePoint.toProjective {X := params.gx, Y := params.gy} : ProjectivePoint K)
  set Qp := (AffinePoint.toProjective {X := pkX, Y := pkY} : ProjectivePoint K)
  set Rp := (AffinePoint.toProjective {X := r, Y := ry} : ProjectivePoint K)
  have hRQ := addE_on_curve Rp Qp params hRp hQp
  have e1 := φ_add Gp Qp hGp hQp
  have e2 := φ_add Rp Gp hRp hGp
  have e3 := φ_add Rp Qp hRp hQp
  rw [← G_eq, eQ] at e1
  rw [← G_eq, eR] at e2
  rw [eR, eQ] at e3
  unfold OriginalFiniteSums RepresentationBridge.OriginalFiniteSums
  simp only
  have norm (hz : (addE Rp Qp params).Z ≠ 0) :
      ∃ hNp, φ (addE Gp (AffinePoint.toProjective
          {X := (addE Rp Qp params).X * (addE Rp Qp params).Z⁻¹,
           Y := (addE Rp Qp params).Y * (addE Rp Qp params).Z⁻¹}) params)
          (addE_on_curve _ _ params hGp hNp) = G + (pt r ry hR + pt pkX pkY hQ) := by
    have hNp := affine_to_projective_on_curve _ params
      (projective_to_affine_on_curve _ params hRQ.1 hz)
    refine ⟨hNp, ?_⟩
    rw [φ_add Gp _ hGp hNp, φ_normalize _ hRQ hz, e3, ← G_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨hNp, e4⟩ := norm h3
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← e1]; exact (φ_ne_zero_iff _ _).2 h1
    · rw [← e2]; exact (φ_ne_zero_iff _ _).2 h2
    · rw [← e3]; exact (φ_ne_zero_iff _ _).2 h3
    · rw [← e4]; exact (φ_ne_zero_iff _ _).2 h4
  · rintro ⟨h1, h2, h3, h4⟩
    have z3 : (addE Rp Qp params).Z ≠ 0 := by rw [← e3] at h3; exact (φ_ne_zero_iff _ _).1 h3
    obtain ⟨hNp, e4⟩ := norm z3
    refine ⟨?_, ?_, z3, ?_⟩
    · rw [← e1] at h1; exact (φ_ne_zero_iff _ _).1 h1
    · rw [← e2] at h2; exact (φ_ne_zero_iff _ _).1 h2
    · rw [← e4] at h4; exact (φ_ne_zero_iff _ _).1 h4

/-- The scalar combination vanishes iff the group equation holds. -/
theorem scalarComb_iff (pkX pkY r ry : K) (E rn t : ℕ) (hQ : OnCurve pkX pkY) (hR : OnCurve r ry)
    (hr : (rn : K) = r) :
    ((RepresentationBridge.ScalarCombination {X := pkX, Y := pkY} E rn t ry params).X = 0 ∧
     (RepresentationBridge.ScalarCombination {X := pkX, Y := pkY} E rn t ry params).Z = 0) ↔
      E • G + rn • pt pkX pkY hQ + t • pt r ry hR = 0 := by
  subst hr
  have hGp := generator_on_curve
  have hQp := onCurve_proj hQ
  have hRp := onCurve_proj hR
  have h1 := bsmul_on_curve (padBits (natToBits E) params.kBits) _ params hGp
  have h2 := bsmul_on_curve (padBits (natToBits rn) params.kBits) _ params hQp
  have h3 := bsmul_on_curve (padBits (natToBits t) params.kBits) _ params hRp
  have h12 := addE_on_curve _ _ params h1 h2
  have hS := addE_on_curve _ _ params h12 h3
  have eS : φ _ hS = E • G + rn • pt pkX pkY hQ + t • pt (rn : K) ry hR := by
    rw [φ_add _ _ h12 h3, φ_add _ _ h1 h2, φ_bsmul _ _ hGp, φ_bsmul _ _ hQp, φ_bsmul _ _ hRp,
      bitsToNat_padBits, bitsToNat_padBits, bitsToNat_padBits, ← G_eq,
      φ_affine _ _ hQp hQ, φ_affine _ _ hRp hR]
  unfold RepresentationBridge.ScalarCombination
  constructor
  · rintro ⟨_, hz⟩
    rw [← eS]
    exact (φ_eq_zero_iff_Z_eq_zero _ hS).2 hz
  · intro h
    rw [← eS] at h
    have hz := (φ_eq_zero_iff_Z_eq_zero _ hS).1 h
    exact ⟨ProjectivePoint.X_eq_zero_of_Z_eq_zero _ params hS hz, hz⟩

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

/-- Main theorem (plan M1): the trusted projected Spec is equivalent to GroupSpec. -/
theorem spec_iff_groupSpec (pkX pkY digest r s : K) :
    Challenge.Specs.ECDSAP256Projected.Spec pkX pkY digest r s ↔ GroupSpec pkX pkY digest r s := by
  have h_spec_boundlf : Challenge.Specs.ECDSAP256Projected.Spec pkX pkY digest r s ↔
      BoundLF {X := pkX, Y := pkY} digest r.val s.val n params := Iff.rfl
  rw [h_spec_boundlf, p256_boundLF_iff_representation_independent]
  have hrv : ((r.val : ℕ) : K) = r := ZMod.natCast_zmod_val r
  unfold GroupSpec RepresentationIndependentLF
  constructor
  · rintro ⟨E, t, ry, hE, he, hr, ht, hs, hpk, hR, hrnz, htnz, hpkz, hfinite, hx, hz⟩
    have hQ : OnCurve pkX pkY := (onCurve_iff_isOnCurve _ _).2 hpk
    have hR' : OnCurve r ry := by rw [← hrv]; exact (onCurve_iff_isOnCurve _ _).2 hR
    rw [hrv] at hfinite hrnz
    obtain ⟨f1, f2, f3, f4⟩ := (finiteSums_iff pkX pkY r ry hQ hR').1 hfinite
    exact ⟨E, t, ry, hQ, hR', hE, he, hr, ht, hs, hrnz, htnz, hpkz, f1, f2, f3, f4,
      (scalarComb_iff pkX pkY r ry E r.val t hQ hR' hrv).1 ⟨hx, hz⟩⟩
  · rintro ⟨E, t, ry, hQ, hR, hE, he, hr, ht, hs, hrnz, htnz, hpkz, f1, f2, f3, f4, heq⟩
    have hfinite := (finiteSums_iff pkX pkY r ry hQ hR).2 ⟨f1, f2, f3, f4⟩
    obtain ⟨hx, hz⟩ := (scalarComb_iff pkX pkY r ry E r.val t hQ hR hrv).2 heq
    refine ⟨E, t, ry, hE, he, hr, ht, hs, (onCurve_iff_isOnCurve _ _).1 hQ, ?_, ?_, htnz, hpkz,
      ?_, hx, hz⟩
    · rw [hrv]; exact (onCurve_iff_isOnCurve _ _).1 hR
    · rw [hrv]; exact hrnz
    · rw [hrv]; exact hfinite

end Solution.Projected
