import Solution.Projected.Hint
import Solution.Projected.Math.LongfellowTable

/-!
# C4 (part a): the honest hint satisfies every sub-circuit's completeness assumption
-/

set_option maxRecDepth 10000

namespace Solution.Projected
open Solution.Projected.Gadgets Challenge.Specs.ECDSAP256

/-! ## The chosen data -/

theorem hintData_good (input : Challenge.Instances.ECDSA_P256_Projected.Interface.Input Fp)
    (h : GroupSpec input.pkX input.pkY input.digest input.r input.s) :
    HintGood input.pkX input.pkY input.digest input.r input.s (hintData input) := by
  have hex := exists_hintGood h
  unfold hintData
  rw [dif_pos hex]
  exact Classical.choose_spec hex

/-! ## Affine coordinates of a nonzero point -/

theorem aff_spec (P : W.Point) (hP : P ≠ 0) :
    Gadgets.OnCurve ⟨affX P, affY P⟩ ∧ toPt ⟨affX P, affY P⟩ = P := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    have hon : Gadgets.OnCurve ⟨x, y⟩ := by
      have e := h.1
      rw [WeierstrassCurve.Affine.equation_iff] at e
      dsimp [W, Baseline.Projected.AffineBridge.W, CurveParameters.toMathlib] at e
      show y ^ 2 = x ^ 3 + curveA * x + curveB
      linear_combination e
    refine ⟨hon, ?_⟩
    show toPt ⟨x, y⟩ = _
    rw [toPt_eq_pt' hon]
    rfl

/-! ## The honest table satisfies Longfellow's relation -/

/-- If `φ P = (x, y)` then `P` is a projective representative of `(x, y)`. -/
theorem pe_of_φ_eq (P : ProjectivePoint K) (hP : P.IsOnCurve params) (x y : K) (hxy : OnCurve x y)
    (h : φ P hP = pt x y hxy) : IsPointEquality P x y := by
  have hZ : P.Z ≠ 0 := (φ_ne_zero_iff P hP).mp (by rw [h]; exact pt_ne_zero hxy)
  have haff := projective_to_affine_on_curve P params hP.1 hZ
  have hon' : OnCurve (P.X * P.Z⁻¹) (P.Y * P.Z⁻¹) := (onCurve_iff_isOnCurve _ _).mpr haff
  have hq := onCurve_proj hon'
  have e1 := φ_normalize P hP hZ hq
  have e2 := φ_affine (P.X * P.Z⁻¹) (P.Y * P.Z⁻¹) hq hon'
  have e3 : pt (P.X * P.Z⁻¹) (P.Y * P.Z⁻¹) hon' = pt x y hxy := by rw [← e2, e1, h]
  unfold pt at e3
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at e3
  obtain ⟨hx, hy⟩ := e3
  constructor
  · rw [← hx]; field_simp
  · rw [← hy]; field_simp

/-! ## Bits of the honest scalars -/

theorem bitK_bool (N i : ℕ) : bitK N i = 0 ∨ bitK N i = 1 := by
  unfold bitK; split_ifs <;> simp

theorem bitK_val (N i : ℕ) : (bitK N i).val = if N.testBit i then 1 else 0 := by
  unfold bitK; split_ifs <;> simp [ZMod.val_one]

/-- Nat recomposition of the bits of `N < 2^256`. -/
theorem bitK_natSum (N : ℕ) (hN : N < 2 ^ 256) :
    ∑ k : Fin 256, (bitK N k.val).val * 2 ^ k.val = N := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (bitK N k).val * 2 ^ k) 256]
  simp only [bitK_val]
  exact testBit_sum 256 N hN

/-- Field recomposition (the circuit's row form). -/
theorem bitK_fieldSum (N : ℕ) (hN : N < 2 ^ 256) :
    ∑ k : Fin 256, (2 : Fp) ^ k.val * bitK N k.val = (N : Fp) := by
  have h := bits_sum_cast (fun k : Fin 256 => bitK N k.val) (fun k => bitK_bool N k.val)
  rw [bitK_natSum N hN] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast; ring

/-! ## Field facts for `r` and `n − s` -/

theorem r_cast (r : Fp) : ((r.val : ℕ) : Fp) = r := ZMod.natCast_zmod_val r

theorem n_sub_s_cast (s : Fp) (t : ℕ) (ht : t < n) (hts : n - t = s.val) :
    ((n : ℕ) : Fp) - s = (t : Fp) := by
  have hs : s = ((n - t : ℕ) : Fp) := by rw [hts]; exact (ZMod.natCast_zmod_val s).symm
  rw [hs, Nat.cast_sub ht.le]; ring

/-! ## The honest ladder follows the catalogue's closed forms -/

theorem ladder_link (inp : LadderInput Fp) (Q R : W.Point) (X : ℕ → W.Point)
    (hPL : inp.plus.IsOffset (3 • toPt inp.h) Q R (Q + R))
    (hMI : inp.minus.IsOffset (-(3 • toPt inp.h)) Q R (Q + R))
    (hr : ∀ k : Fin 256, IsBool inp.r[k]) (ht : ∀ k : Fin 256, IsBool inp.t[k])
    (hX : ∀ j (hj : j < 256), X j = (inp.r[255 - j]'(by omega)).val • Q + (inp.t[255 - j]'(by omega)).val • R) :
    (∀ j < 256, ladderSel inp j = Offset.Toff X (toPt inp.h) j) ∧
    (∀ j ≤ 256, ladderAcc inp j = Offset.acc (hornerC X) (toPt inp.h) j) := by
  have hsel : ∀ j < 256, ladderSel inp j = Offset.Toff X (toPt inp.h) j := by
    intro j hj
    by_cases he : Even j
    · rw [ladderSel_even inp j hj he, select_isOffset _ _ _ _ hPL (inp.r[255 - j]'(by omega))
        (inp.t[255 - j]'(by omega)) (hr ⟨255 - j, by omega⟩) (ht ⟨255 - j, by omega⟩)]
      simp only [Offset.Toff, hX j hj, if_pos he]
      abel
    · rw [ladderSel_odd inp j hj he, select_isOffset _ _ _ _ hMI (inp.r[255 - j]'(by omega))
        (inp.t[255 - j]'(by omega)) (hr ⟨255 - j, by omega⟩) (ht ⟨255 - j, by omega⟩)]
      simp only [Offset.Toff, hX j hj, if_neg he]
      abel
  refine ⟨hsel, ?_⟩
  intro j
  induction j with
  | zero => intro _; simp [Offset.acc, hornerC, ladderAcc]
  | succ j ih =>
    intro hj
    rw [ladderAcc_succ, ih (by omega), hsel j (by omega)]
    simp only [Offset.acc, Offset.Toff, hornerC]
    by_cases he : Even j
    · have h1 : ((-1 : ℤ) ^ j) = 1 := he.neg_one_pow
      have h2 : ((-1 : ℤ) ^ (j + 1)) = -1 := by rw [pow_succ, h1]; norm_num
      rw [h1, h2, if_pos he]
      simp only [one_zsmul, neg_one_zsmul, smul_sub, sub_neg_eq_add]
      abel
    · have ho : Odd j := Nat.not_even_iff_odd.mp he
      have h1 : ((-1 : ℤ) ^ j) = -1 := ho.neg_one_pow
      have h2 : ((-1 : ℤ) ^ (j + 1)) = 1 := by rw [pow_succ, h1]; norm_num
      rw [h1, h2, if_neg he]
      simp only [one_zsmul, neg_one_zsmul, smul_sub, sub_neg_eq_add, smul_add]
      abel

/-! ## The honest table -/

/-- `IsPointEquality` for a projective point whose image is a nonzero group point, at that point's
affine coordinates. -/
theorem pe_of_φ_eq_point (P : ProjectivePoint K) (hP : P.IsOnCurve params) (A : W.Point) (hA : A ≠ 0)
    (h : φ P hP = A) : IsPointEquality P (affX A) (affY A) := by
  obtain ⟨hon, hpt⟩ := aff_spec A hA
  have hon' : OnCurve (affX A) (affY A) := hon
  apply pe_of_φ_eq P hP _ _ hon'
  rw [h, ← toPt_eq_pt' (x := affX A) (y := affY A) hon, hpt]

theorem honest_table (pkX pkY r ry : Fp) (hQ : OnCurve pkX pkY) (hR : OnCurve r ry)
    (f1 : G + pt pkX pkY hQ ≠ 0) (f2 : pt r ry hR + G ≠ 0) (f3 : pt r ry hR + pt pkX pkY hQ ≠ 0)
    (f4 : G + (pt r ry hR + pt pkX pkY hQ) ≠ 0) :
    ValidPreComputationExact ({ X := pkX, Y := pkY } : AffinePoint K) r ry
      (preRows (pt pkX pkY hQ) (pt r ry hR)).toList params := by
  have hG : (AffinePoint.toProjective ({ X := params.gx, Y := params.gy } : AffinePoint K) : ProjectivePoint K).IsOnCurve
      params := onCurve_proj generator_on_curve_affine
  have hPK := onCurve_proj hQ
  have hRp := onCurve_proj hR
  have eG : φ _ hG = G := by rw [φ_affine _ _ hG generator_on_curve_affine]; rfl
  have eQ : φ _ hPK = pt pkX pkY hQ := φ_affine _ _ hPK hQ
  have eR : φ _ hRp = pt r ry hR := φ_affine _ _ hRp hR
  obtain ⟨on3, pt3⟩ := aff_spec _ f3
  have on3' : OnCurve (affX (pt r ry hR + pt pkX pkY hQ)) (affY (pt r ry hR + pt pkX pkY hQ)) := on3
  have h45 := onCurve_proj on3'
  have e45 : φ _ h45 = pt r ry hR + pt pkX pkY hQ := by
    rw [φ_affine _ _ h45 on3', ← toPt_eq_pt' on3, pt3]
  unfold ValidPreComputationExact
  refine ⟨by simp [preRows], ?_, ?_, ?_, ?_⟩
  · apply pe_of_φ_eq_point _ (addE_on_curve _ _ params hG hPK) _ f1
    rw [φ_add _ _ hG hPK, eG, eQ]
  · apply pe_of_φ_eq_point _ (addE_on_curve _ _ params hRp hG) _ f2
    rw [φ_add _ _ hRp hG, eR, eG]
  · apply pe_of_φ_eq_point _ (addE_on_curve _ _ params hRp hPK) _ f3
    rw [φ_add _ _ hRp hPK, eR, eQ]
  · show IsPointEquality (addE _ (AffinePoint.toProjective
      { X := affX (pt r ry hR + pt pkX pkY hQ), Y := affY (pt r ry hR + pt pkX pkY hQ) }) params) _ _
    apply pe_of_φ_eq_point _ (addE_on_curve _ _ params hG h45) _ f4
    rw [φ_add _ _ hG h45, eG, e45]

end Solution.Projected
