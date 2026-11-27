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

/-! ## C4 (part b): top-level completeness -/

section topLevel
open Challenge.Instances.ECDSA_P256_Projected.Interface

theorem hintExpr_eval (env : ProverEnvironment Fp) (k : ℕ) :
    Witgen.FExpr.eval { env := env } (hintExpr k) = hintVal env.hint k := by
  simp [hintExpr, hintVal, Witgen.FExpr.eval, Witgen.U64Expr.eval]

section decode
variable (input : Challenge.Instances.ECDSA_P256_Projected.Interface.Input Fp)

theorem dec_ry : hintVal (honestHint input) 0 = (hintData input).ry := (honestHint_decode input).1
theorem dec_hx : hintVal (honestHint input) 1 = affX (hPt (hintData input)) := (honestHint_decode input).2.1
theorem dec_hy : hintVal (honestHint input) 2 = affY (hPt (hintData input)) := (honestHint_decode input).2.2.1
theorem dec_pre (k : ℕ) (hk : k < 8) : hintVal (honestHint input) (3 + k) =
    (preRows (ptOf input.pkX input.pkY) (ptOf input.r (hintData input).ry))[k]'(by simp [preRows]; exact hk) :=
  (honestHint_decode input).2.2.2.1 k hk
theorem dec_e (i : ℕ) (hi : i < 256) : hintVal (honestHint input) (11 + 3 * i) = bitK (hintData input).E i :=
  ((honestHint_decode input).2.2.2.2 i hi).1
theorem dec_r (i : ℕ) (hi : i < 256) : hintVal (honestHint input) (12 + 3 * i) = bitK input.r.val i :=
  ((honestHint_decode input).2.2.2.2 i hi).2.1
theorem dec_t (i : ℕ) (hi : i < 256) : hintVal (honestHint input) (13 + 3 * i) = bitK (hintData input).t i :=
  ((honestHint_decode input).2.2.2.2 i hi).2.2
theorem honest_facts (hG : GroupSpec input.pkX input.pkY input.digest input.r input.s) :
    ∃ d, hintData input = d ∧ HintGood input.pkX input.pkY input.digest input.r input.s d :=
  ⟨_, rfl, hintData_good input hG⟩

theorem dec_pre_lit (k m : ℕ) (hk : k < 8) (hm : m = 3 + k) : hintVal (honestHint input) m =
    (preRows (ptOf input.pkX input.pkY) (ptOf input.r (hintData input).ry))[k]'(by simp [preRows]; exact hk) := by
  subst hm; exact dec_pre input k hk
end decode

/-- The honest table goal, from the eight decoded cells. -/
theorem table_ok (pkX pkY r ry0 ry : Fp) (hry : ry0 = ry) (hQ : OnCurve pkX pkY) (hR : OnCurve r ry)
    (f1 : G + pt pkX pkY hQ ≠ 0) (f2 : pt r ry hR + G ≠ 0) (f3 : pt r ry hR + pt pkX pkY hQ ≠ 0)
    (f4 : G + (pt r ry hR + pt pkX pkY hQ) ≠ 0) (x0 x1 x2 x3 x4 x5 x6 x7 : Fp)
    (e0 : x0 = (preRows (ptOf pkX pkY) (ptOf r ry))[0]'(by simp [preRows]))
    (e1 : x1 = (preRows (ptOf pkX pkY) (ptOf r ry))[1]'(by simp [preRows]))
    (e2 : x2 = (preRows (ptOf pkX pkY) (ptOf r ry))[2]'(by simp [preRows]))
    (e3 : x3 = (preRows (ptOf pkX pkY) (ptOf r ry))[3]'(by simp [preRows]))
    (e4 : x4 = (preRows (ptOf pkX pkY) (ptOf r ry))[4]'(by simp [preRows]))
    (e5 : x5 = (preRows (ptOf pkX pkY) (ptOf r ry))[5]'(by simp [preRows]))
    (e6 : x6 = (preRows (ptOf pkX pkY) (ptOf r ry))[6]'(by simp [preRows]))
    (e7 : x7 = (preRows (ptOf pkX pkY) (ptOf r ry))[7]'(by simp [preRows])) :
    ValidPreComputationExact ({ X := pkX, Y := pkY } : AffinePoint Fp) r ry0
      (#v[x0, x1, x2, x3, x4, x5, x6, x7] : Vector Fp 8).toList Challenge.Specs.ECDSAP256.params := by
  subst ry0
  have hq : ptOf pkX pkY = pt pkX pkY hQ := toPt_eq_pt' hQ
  have hr : ptOf r ry = pt r ry hR := toPt_eq_pt' hR
  have hl : (#v[x0, x1, x2, x3, x4, x5, x6, x7] : Vector Fp 8).toList =
      (preRows (pt pkX pkY hQ) (pt r ry hR)).toList := by
    rw [← hq, ← hr]; subst e0 e1 e2 e3 e4 e5 e6 e7; simp [preRows]
  rw [hl]; exact honest_table pkX pkY r ry hQ hR f1 f2 f3 f4

/-- Recomposition of a row of bit cells. -/
theorem sum_cells_gen (g : ℕ → Fp) (N : ℕ) (hN : N < 2 ^ 256) (hb : ∀ k < 256, g k = bitK N k) :
    ∑ k ∈ Finset.range 256, (2 : Fp) ^ k * g k = (N : Fp) := by
  rw [Finset.sum_congr rfl fun k hk => by rw [hb k (Finset.mem_range.mp hk)],
    ← Fin.sum_univ_eq_sum_range (fun k => (2 : Fp) ^ k * bitK N k) 256]
  exact bitK_fieldSum N hN

theorem natSum_cells (env : ProverEnvironment Fp) (f : Fin 256 → ℕ) (N : ℕ) (hN : N < 2 ^ 256)
    (hb : ∀ k : Fin 256, env.get (f k) = bitK N k.val) :
    ∑ k : Fin 256, (env.get (f k)).val * 2 ^ k.val = N := by
  rw [Finset.sum_congr rfl fun k _ => by rw [hb k]]
  exact bitK_natSum N hN

theorem hornerC_congr {A : Type*} [AddCommGroup A] (X Y : ℕ → A) (h : ∀ j < 256, X j = Y j) :
    ∀ j ≤ 256, hornerC X j = hornerC Y j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih => intro hj; simp only [hornerC]; rw [ih (by omega), h j (by omega)]

theorem window_congr (v w : Vector Fp 256) (h : ∀ k : Fin 256, v[k] = w[k]) :
    fixedBaseWindow v = fixedBaseWindow w := by
  funext i
  unfold fixedBaseWindow fixedBaseDigit
  split_ifs with hi
  · have h1 : v[2 * i] = w[2 * i] := h ⟨2 * i, by omega⟩
    have h2 : v[2 * i + 1] = w[2 * i + 1] := h ⟨2 * i + 1, hi⟩
    rw [h1, h2]
  · rfl

section ladderLemmas
variable (inp : LadderInput Fp) (Q R H : W.Point) (rv t : ℕ) (hH : toPt inp.h = H)
    (hPL : inp.plus.IsOffset (3 • toPt inp.h) Q R (Q + R))
    (hMI : inp.minus.IsOffset (-(3 • toPt inp.h)) Q R (Q + R))
    (hr : ∀ k : Fin 256, inp.r[k] = bitK rv k) (ht : ∀ k : Fin 256, inp.t[k] = bitK t k)

include hr in
theorem bools_r : ∀ k : Fin 256, IsBool inp.r[k] := fun k => by rw [hr k]; exact bitK_bool _ _
include ht in
theorem bools_t : ∀ k : Fin 256, IsBool inp.t[k] := fun k => by rw [ht k]; exact bitK_bool _ _

include hr ht in
theorem ladderX_eq : ∀ j (hj : j < 256), ladderX rv t Q R j =
    (inp.r[255 - j]'(by omega)).val • Q + (inp.t[255 - j]'(by omega)).val • R := by
  intro j hj
  have a : inp.r[255 - j]'(by omega) = bitK rv (255 - j) := hr ⟨255 - j, by omega⟩
  have b : inp.t[255 - j]'(by omega) = bitK t (255 - j) := ht ⟨255 - j, by omega⟩
  rw [a, b, bitK_val, bitK_val]; rfl

include hH hPL hMI hr ht in
theorem ladder_sel_ok
    (hTA : ∀ j < 256, Offset.Toff (ladderX rv t Q R) H j ≠ Offset.acc (hornerC (ladderX rv t Q R)) H j ∧
      Offset.Toff (ladderX rv t Q R) H j ≠ -Offset.acc (hornerC (ladderX rv t Q R)) H j) :
    ∀ j < 256, ladderSel inp j ≠ ladderAcc inp j ∧ ladderSel inp j ≠ -ladderAcc inp j := by
  obtain ⟨hsel, hacc⟩ := ladder_link inp Q R (ladderX rv t Q R) hPL hMI (bools_r inp rv hr) (bools_t inp t ht)
    (ladderX_eq inp Q R rv t hr ht)
  intro j hj
  rw [hsel j hj, hacc j hj.le, hH]; exact hTA j hj

include hH hPL hMI hr ht in
theorem ladder_acc_ok (hA0 : ∀ j < 255, Offset.acc (hornerC (ladderX rv t Q R)) H (j + 1) ≠ 0) :
    ∀ j < 255, ladderAcc inp (j + 1) ≠ 0 := by
  obtain ⟨-, hacc⟩ := ladder_link inp Q R (ladderX rv t Q R) hPL hMI (bools_r inp rv hr) (bools_t inp t ht)
    (ladderX_eq inp Q R rv t hr ht)
  intro j hj
  rw [hacc (j + 1) (by omega), hH]; exact hA0 j hj

include hH hPL hMI hr ht in
theorem ladder_target_ok (hrv : rv < 2 ^ 256) (htv : t < 2 ^ 256) :
    ladderAcc inp 256 = rv • Q + t • R - H := by
  have sr : ∑ k : Fin 256, (inp.r[k]).val * 2 ^ k.val = rv := by
    rw [Finset.sum_congr rfl fun k _ => by rw [hr k]]; exact bitK_natSum rv hrv
  have st : ∑ k : Fin 256, (inp.t[k]).val * 2 ^ k.val = t := by
    rw [Finset.sum_congr rfl fun k _ => by rw [ht k]]; exact bitK_natSum t htv
  rw [ladderAcc_closed inp Q R hPL hMI (bools_r inp rv hr) (bools_t inp t ht), sr, st, hH]
end ladderLemmas

theorem eVec_get (E : ℕ) (k : Fin 256) : (eVec E)[k] = bitK E k.val := by
  simp [eVec]

theorem scalar_eVec (v : Vector Fp 256) (E : ℕ) (hv : ∀ k : Fin 256, v[k] = (eVec E)[k]) (hE : E < 2 ^ 256) :
    fixedBaseScalar v = E := by
  unfold fixedBaseScalar
  rw [Finset.sum_congr rfl fun k _ => by rw [hv k, eVec_get]]
  exact bitK_natSum E hE

theorem target_eq (EP H0 : Point Fp) (Q R : W.Point) (E rv t : ℕ) (onEP : Gadgets.OnCurve EP)
    (eqEP : toPt EP = toPt H0 + E • G) (heq : E • G + rv • Q + t • R = 0) :
    Gadgets.OnCurve ⟨EP.x, 0 - EP.y⟩ ∧ toPt ⟨EP.x, 0 - EP.y⟩ = rv • Q + t • R - toPt H0 := by
  obtain ⟨hon, hn⟩ := neg_point_spec (x := EP.x) (y := EP.y) onEP
  refine ⟨hon, ?_⟩
  rw [hn, show (⟨EP.x, EP.y⟩ : Point Fp) = EP from rfl, eqEP]
  have : rv • Q + t • R = -(E • G) := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; rw [← add_assoc]; exact heq
  rw [this]; abel

theorem completeness' : GeneralFormalCircuit.Completeness Fp Solution.Projected.main
    (ProverAssumptionsWith honestHint) ProverSpec := by
  circuit_proof_start [main, isOnCurve, isOnCurve_Spec, nonzero, nonzero_Spec, nonzero_ProverAssumptions,
    originalTable, originalTable_Spec, bit3, bit3_Spec, bit3_ProverAssumptions, bit3_ProverSpec, ltOrder, ltOrder_Spec,
    ltOrder_Assumptions, fixedBase, fixedBase_Spec, fixedBase_Assumptions, fixedBase_ProverAssumptions,
    offsets, offsets_Spec, offsets_Assumptions, offsets_ProverAssumptions, ladder, ladder_Spec,
    ladder_Assumptions, ladder_ProverAssumptions, ProverAssumptionsWith]
  obtain ⟨hspec, hhint⟩ := h_assumptions
  obtain ⟨hry, hhx, hhy, nz1, nz2, nz3, p0, p1, p2, p3, p4, p5, p6, p7, hbits, hrest⟩ := h_env
  obtain ⟨hfb, hoff, hlad⟩ := hrest
  rw [hintExpr_eval, hhint] at hry hhx hhy p0 p1 p2 p3 p4 p5 p6 p7
  have hG : GroupSpec input_pkX input_pkY input_digest input_r input_s :=
    (spec_iff_groupSpec input_pkX input_pkY input_digest input_r input_s).mp hspec
  rw [dec_ry] at hry
  rw [dec_hx] at hhx
  rw [dec_hy] at hhy
  have hgood := hintData_good ⟨input_pkX, input_pkY, input_digest, input_r, input_s⟩ hG
  obtain ⟨hQ, hR, hE, hEeq, hr_lt, ht_lt, hts, hr0, ht0, hpk0, f1, f2, f3, f4, heq, hc1, hc2, hNE⟩ := hgood
  have hcell : ∀ i : Fin 256,
      env.get ((i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 29) + ↑i * 3) = bitK (hintData ⟨input_pkX, input_pkY, input_digest, input_r, input_s⟩).E i ∧
      env.get ((i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 29) + ↑i * 3 + 1) = bitK input_r.val i ∧
      env.get ((i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 29) + ↑i * 3 + 1 + 1) = bitK (hintData ⟨input_pkX, input_pkY, input_digest, input_r, input_s⟩).t i := by
    intro i
    have hpa : IsBool (hintVal env.hint (11 + 3 * ↑i)) ∧ IsBool (hintVal env.hint (12 + 3 * ↑i)) ∧
        IsBool (hintVal env.hint (13 + 3 * ↑i)) := by
      rw [hhint, dec_e _ i i.isLt, dec_r _ i i.isLt, dec_t _ i i.isLt]
      exact ⟨bitK_bool _ _, bitK_bool _ _, bitK_bool _ _⟩
    obtain ⟨-, e1, e2, e3⟩ := hbits i hpa
    rw [hhint, dec_e _ i i.isLt] at e1
    rw [hhint, dec_r _ i i.isLt] at e2
    rw [hhint, dec_t _ i i.isLt] at e3
    exact ⟨e1, e2, e3⟩
  have hnp := n_lt_p
  have hrv : input_r.val < 2 ^ 256 := (ZMod.val_lt input_r).trans (by decide)
  have hr_lt' : input_r.val < Challenge.Specs.ECDSAP256.n := hr_lt
  have ht_lt' : (hintData ⟨input_pkX, input_pkY, input_digest, input_r, input_s⟩).t < Challenge.Specs.ECDSAP256.n :=
    ht_lt
  have htv : (hintData ⟨input_pkX, input_pkY, input_digest, input_r, input_s⟩).t < 2 ^ 256 := by
    have : Challenge.Specs.ECDSAP256.n < 2 ^ 256 := by decide
    omega
  have hHne := offset_ne_zero hc1 hc2
  have hHon : Gadgets.OnCurve ⟨env.get (i₀ + 1), env.get (i₀ + 1 + 1)⟩ := by
    rw [hhx, hhy]; exact (aff_spec _ hHne).1
  have hHpt : toPt ⟨env.get (i₀ + 1), env.get (i₀ + 1 + 1)⟩ =
      hPt (hintData ⟨input_pkX, input_pkY, input_digest, input_r, input_s⟩) := by
    rw [hhx, hhy]; exact (aff_spec _ hHne).2
  have hQpt : toPt ⟨input_pkX, input_pkY⟩ = pt input_pkX input_pkY hQ := toPt_eq_pt' hQ
  have hRpt : toPt ⟨input_r, env.get i₀⟩ = pt input_r _ hR := by rw [hry]; exact toPt_eq_pt' hR
  have hRon : Gadgets.OnCurve ⟨input_r, env.get i₀⟩ := by rw [hry]; exact hR
  have hQRval : env.get (i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = affX (pt input_r _ hR + pt input_pkX input_pkY hQ) ∧
      env.get ((i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1) = affY (pt input_r _ hR + pt input_pkX input_pkY hQ) := by
    rw [p4.trans (dec_pre_lit _ 4 7 (by norm_num) rfl), p5.trans (dec_pre_lit _ 5 8 (by norm_num) rfl)]
    simp [preRows, ptOf, toPt_eq_pt' hQ, toPt_eq_pt' hR]
  have hQRon : Gadgets.OnCurve ⟨env.get (i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1), env.get ((i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1)⟩ := by
    rw [hQRval.1, hQRval.2]; exact (aff_spec _ f3).1
  have hQRpt : toPt ⟨env.get (i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1), env.get ((i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1)⟩ = pt input_pkX input_pkY hQ + pt input_r _ hR := by
    rw [hQRval.1, hQRval.2, (aff_spec _ f3).2, add_comm]
  have hevec : ∀ k : Fin 256, (Vector.map (Expression.eval env.toEnvironment)
      (Vector.map (fun b => b.e) (Vector.mapFinRange 256 fun i =>
        ({ e := var { index := (i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 29) + ↑i * 3 }, r := var { index := (i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 29) + ↑i * 3 + 1 },
           t := var { index := (i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 29) + ↑i * 3 + 1 + 1 } } : Var Bit3 Fp))))[k] =
      (eVec (hintData ⟨input_pkX, input_pkY, input_digest, input_r, input_s⟩).E)[k] := by
    intro k
    simp only [Vector.getElem_map, Vector.getElem_mapFinRange, eVec, Vector.getElem_ofFn, circuit_norm]
    exact (hcell k).1
  refine ⟨?cQ, ?cR, ?cH, ?n1, ?n2, ?n3, ?tab, ?bits, ?recE, ?recR, ?recT, ?ltR, ?ltT, ?fb, ?off, ?lad⟩
  case cQ => exact hQ
  case cR => rw [hry]; exact hR
  case cH => rw [hhx, hhy]; exact (aff_spec _ (offset_ne_zero hc1 hc2)).1
  case n1 => exact hpk0
  case n2 => exact hr0
  case n3 => rw [← natCast_n, n_sub_s_cast _ _ ht_lt hts]; exact ht0
  case tab =>
    exact table_ok _ _ _ _ _ hry hQ hR f1 f2 f3 f4 _ _ _ _ _ _ _ _
      (p0.trans (dec_pre_lit _ 0 3 (by norm_num) rfl)) (p1.trans (dec_pre_lit _ 1 4 (by norm_num) rfl))
      (p2.trans (dec_pre_lit _ 2 5 (by norm_num) rfl)) (p3.trans (dec_pre_lit _ 3 6 (by norm_num) rfl))
      (p4.trans (dec_pre_lit _ 4 7 (by norm_num) rfl)) (p5.trans (dec_pre_lit _ 5 8 (by norm_num) rfl))
      (p6.trans (dec_pre_lit _ 6 9 (by norm_num) rfl)) (p7.trans (dec_pre_lit _ 7 10 (by norm_num) rfl))
  case bits =>
    intro i
    rw [hhint, dec_e _ i i.isLt, dec_r _ i i.isLt, dec_t _ i i.isLt]
    exact ⟨bitK_bool _ _, bitK_bool _ _, bitK_bool _ _⟩
  case recE =>
    erw [bitSum_eval]
    rw [sum_cells_gen (fun k => env.toEnvironment.get ((i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 29) + k * 3)) _ hE (fun k hk => (hcell ⟨k, hk⟩).1)]
    exact sub_eq_zero.mpr hEeq
  case recR =>
    erw [bitSum_eval]
    rw [sum_cells_gen (fun k => env.toEnvironment.get ((i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 29) + k * 3 + 1)) _ hrv (fun k hk => (hcell ⟨k, hk⟩).2.1)]
    exact sub_eq_zero.mpr (r_cast _)
  case recT =>
    erw [bitSum_eval]
    rw [sum_cells_gen (fun k => env.toEnvironment.get ((i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 29) + k * 3 + 1 + 1)) _ htv (fun k hk => (hcell ⟨k, hk⟩).2.2)]
    rw [← natCast_n, n_sub_s_cast _ _ ht_lt hts]
    exact sub_self _
  case ltR =>
    refine ⟨fun k => by rw [(hcell k).2.1]; exact bitK_bool _ _, ?_⟩
    exact (natSum_cells env (fun k : Fin 256 => (i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 29) + k.val * 3 + 1) _ hrv (fun k => (hcell k).2.1)).le.trans
      (by omega)
  case ltT =>
    refine ⟨fun k => by rw [(hcell k).2.2]; exact bitK_bool _ _, ?_⟩
    exact (natSum_cells env (fun k : Fin 256 => (i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 29) + k.val * 3 + 1 + 1) _ htv (fun k => (hcell k).2.2)).le.trans
      (by omega)
  case fb =>
    rw [hHpt, window_congr _ _ hevec]
    exact ⟨⟨hHon, fun k => by rw [(hcell k).1]; exact bitK_bool _ _⟩, hNE.1.1, hNE.1.2, hNE.2.1⟩
  case off =>
    rw [hHpt, hQpt, hRpt, hQRpt]
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hNE.2.2.1
    exact ⟨⟨hHon, hQ, hRon, hQRon⟩, o1, o2, o3, o4, o5, o6, o7⟩
  case lad =>
    obtain ⟨onEP, eqEP⟩ := hfb
      (by rw [hHpt, window_congr _ _ hevec]
          exact ⟨⟨hHon, fun k => by rw [(hcell k).1]; exact bitK_bool _ _⟩, hNE.1.1, hNE.1.2, hNE.2.1⟩)
      ⟨hHon, fun k => by rw [(hcell k).1]; exact bitK_bool _ _⟩
    obtain ⟨plOn, miOn, isPL, isMI⟩ := hoff
      (by rw [hHpt, hQpt, hRpt, hQRpt]
          obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hNE.2.2.1
          exact ⟨⟨hHon, hQ, hRon, hQRon⟩, o1, o2, o3, o4, o5, o6, o7⟩)
      ⟨hHon, hQ, hRon, hQRon⟩
    rw [hQpt, hRpt, hQRpt] at isPL isMI
    have hE' := scalar_eVec _ _ hevec hE
    rw [hE'] at eqEP
    have heq' : (hintData ⟨input_pkX, input_pkY, input_digest, input_r, input_s⟩).E • G +
        input_r.val • pt input_pkX input_pkY hQ +
        (hintData ⟨input_pkX, input_pkY, input_digest, input_r, input_s⟩).t • pt input_r _ hR = 0 := heq
    obtain ⟨tOn, tPt⟩ := target_eq _ ⟨env.get (i₀ + 1), env.get (i₀ + 1 + 1)⟩ (pt input_pkX input_pkY hQ)
      (pt input_r _ hR) _ input_r.val _ onEP eqEP heq'
    rw [hHpt] at tPt
    refine ⟨⟨hHon, plOn, miOn, ?rb, ?tb⟩, ?sel, ?acc, tOn, ?tg⟩
    case rb =>
      intro k
      rw [(hcell k).2.1]; exact bitK_bool _ _
    case tb =>
      intro k
      rw [(hcell k).2.2]; exact bitK_bool _ _
    case sel =>
      apply ladder_sel_ok _ (pt input_pkX input_pkY hQ) (pt input_r _ hR) (hPt (hintData ⟨input_pkX, input_pkY, input_digest, input_r, input_s⟩)) input_r.val (hintData ⟨input_pkX, input_pkY, input_digest, input_r, input_s⟩).t
      · exact hHpt
      · exact isPL
      · exact isMI
      · exact (fun k => by simp only [Vector.getElem_map, Vector.getElem_mapFinRange, circuit_norm]; exact (hcell k).2.1)
      · exact (fun k => by simp only [Vector.getElem_map, Vector.getElem_mapFinRange, circuit_norm]; exact (hcell k).2.2)
      · exact hNE.2.2.2.1
    case acc =>
      apply ladder_acc_ok _ (pt input_pkX input_pkY hQ) (pt input_r _ hR) (hPt (hintData ⟨input_pkX, input_pkY, input_digest, input_r, input_s⟩)) input_r.val (hintData ⟨input_pkX, input_pkY, input_digest, input_r, input_s⟩).t
      · exact hHpt
      · exact isPL
      · exact isMI
      · exact (fun k => by simp only [Vector.getElem_map, Vector.getElem_mapFinRange, circuit_norm]; exact (hcell k).2.1)
      · exact (fun k => by simp only [Vector.getElem_map, Vector.getElem_mapFinRange, circuit_norm]; exact (hcell k).2.2)
      · exact hNE.2.2.2.2
    case tg =>
      rw [tPt]; symm
      apply ladder_target_ok _ (pt input_pkX input_pkY hQ) (pt input_r _ hR) (hPt (hintData ⟨input_pkX, input_pkY, input_digest, input_r, input_s⟩)) input_r.val (hintData ⟨input_pkX, input_pkY, input_digest, input_r, input_s⟩).t
      · exact hHpt
      · exact isPL
      · exact isMI
      · exact (fun k => by simp only [Vector.getElem_map, Vector.getElem_mapFinRange, circuit_norm]; exact (hcell k).2.1)
      · exact (fun k => by simp only [Vector.getElem_map, Vector.getElem_mapFinRange, circuit_norm]; exact (hcell k).2.2)
      · exact hrv
      · exact htv

/-- Plan C4: top-level completeness, with the exact trusted types. -/
theorem completeness : GeneralFormalCircuit.Completeness
    (F Challenge.Instances.ECDSA_P256_Projected.Interface.circuitPrime) Solution.Projected.main
    (ProverAssumptionsWith honestHint) ProverSpec :=
  completeness'


end topLevel

end Solution.Projected
