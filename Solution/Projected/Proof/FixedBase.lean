import Solution.Projected.Gadgets
import Solution.Projected.Math.ConstantCerts
import Solution.Projected.Math.Ladder
import Solution.Projected.Math.OffsetGood
import Clean.Circuit.Loops

/-!
# C1: the fixed-base chain as a bundled circuit

`ep = H + E•G` with `E = Σ_k e_k 2^k`, computed as `ep_0 = H + (−shift)` followed by 128
windowed additions `ep_{i+1} = ep_i + T_{i, d_i}`, `d_i = e_{2i} + 2 e_{2i+1}`
(`T_{i,d} = (4 + d)·4^i • G`, the constant table `constTable i`).

Bundled as a `GeneralFormalCircuit` (Clean's proof boundary) and called by `Circuit.main`;
the operations are exactly those of the former inline fragment.
-/

set_option maxRecDepth 10000

namespace Solution.Projected

open Solution.Projected.Gadgets

/-- Input of the fixed-base chain: the offset point `H` and the 256 `e` bits. -/
structure FixedBaseInput (F : Type) where
  h : Point F
  e : Vector F 256
  deriving ProvableStruct

/-- The constant `−shift` addend. -/
def negShiftVar : Var Point Fp := { x := .const shiftX, y := .const 0 - .const shiftY }

/-- Its value. -/
def negShiftVal : Point Fp := { x := shiftX, y := 0 - shiftY }

def fixedBase_main (input : Var FixedBaseInput Fp) : Circuit Fp (Var Point Fp) := do
  let ep0 ← Gadgets.affAdd { P := input.h, Q := negShiftVar }
  Circuit.foldlRange 128 ep0 fun ep i => do
    let muxInput : Var MuxConst4Input Fp := { b0 := input.e[2 * i.val], b1 := input.e[2 * i.val + 1] }
    let t ← Gadgets.muxConst4 i muxInput
    Gadgets.affAdd { P := ep, Q := t }

@[reducible] instance fixedBase_elaborated :
    ElaboratedCircuit Fp FixedBaseInput Point fixedBase_main := by elaborate_circuit

/-- The scalar `E = Σ_k e_k 2^k` (as a natural number). -/
def fixedBaseScalar (e : Vector Fp 256) : ℕ := ∑ k : Fin 256, (e[k]).val * 2 ^ k.val

/-- Window digit `d_i = e_{2i} + 2 e_{2i+1}`. -/
def fixedBaseDigit (e : Vector Fp 256) (i : ℕ) : ℕ :=
  if h : 2 * i + 1 < 256 then (e[2 * i]).val + 2 * (e[2 * i + 1]).val else 0

/-- Window point `T_i = (4 + d_i)·4^i • G`. -/
noncomputable def fixedBaseWindow (e : Vector Fp 256) (i : ℕ) : W.Point :=
  ((4 + fixedBaseDigit e i) * 4 ^ i) • G

/-- `S = Σ_{i<128} 4·4^i • G` (the subtracted shift). -/
noncomputable def fixedBaseShift : W.Point := (∑ i ∈ Finset.range 128, 4 * 4 ^ i) • G

def fixedBase_Assumptions (input : FixedBaseInput Fp) (_ : ProverData Fp) : Prop :=
  Gadgets.OnCurve input.h ∧ ∀ k : Fin 256, IsBool input.e[k]

/-- Completeness preconditions: the catalogue conditions of this group (plan M3, `Offset.ep`). -/
def fixedBase_ProverAssumptions (input : FixedBaseInput Fp) (d : ProverData Fp) (_ : ProverHint Fp) :
    Prop :=
  fixedBase_Assumptions input d ∧
  toPt input.h ≠ toPt negShiftVal ∧ toPt input.h ≠ -toPt negShiftVal ∧
  ∀ i < 128, Offset.ep fixedBaseShift (fixedBaseWindow input.e) (toPt input.h) i ≠ fixedBaseWindow input.e i ∧
    Offset.ep fixedBaseShift (fixedBaseWindow input.e) (toPt input.h) i ≠ -fixedBaseWindow input.e i

def fixedBase_Spec (input : FixedBaseInput Fp) (out : Point Fp) (_ : ProverData Fp) : Prop :=
  Gadgets.OnCurve out ∧ toPt out = toPt input.h + fixedBaseScalar input.e • G

/-! ### Soundness (C1a) -/

theorem toPt_eq_pt' {x y : Fp} (h : Gadgets.OnCurve ⟨x, y⟩) :
    toPt ⟨x, y⟩ = pt x y h := by
  rw [toPt, dite_eq_left_of_eq_true (eq_true h)]; rfl

/-- Selecting from the constant table with boolean bits gives the window point. -/
theorem select_constTable (i : Fin 128) (b0 b1 : Fp) (h0 : IsBool b0) (h1 : IsBool b1) :
    Gadgets.OnCurve ((constTable i).select b0 b1) ∧
    toPt ((constTable i).select b0 b1) = ((4 + (b0.val + 2 * b1.val)) * 4 ^ i.val) • G := by
  have key : ∀ d : Fin 4, Gadgets.OnCurve ⟨tableX i d, tableY i d⟩ ∧
      toPt ⟨tableX i d, tableY i d⟩ = ((4 + d.val) * 4 ^ i.val) • G := by
    intro d
    obtain ⟨h, e⟩ := table_pt i d
    exact ⟨h, (toPt_eq_pt' (x := tableX i d) (y := tableY i d) h).trans e⟩
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl
  · simpa [Table4.select, constTable, ZMod.val_one] using key 0
  · simpa [Table4.select, constTable, ZMod.val_one] using key 2
  · simpa [Table4.select, constTable, ZMod.val_one] using key 1
  · simpa [Table4.select, constTable, ZMod.val_one] using key 3

theorem sum_four_pow (k : ℕ) : ∑ i ∈ Finset.range k, 4 * 4 ^ i = sumPow4 k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, ih, sumPow4, pow_succ]; ring

/-- The constant `−shift` addend is on the curve and equals `−S`. -/
theorem negShift_spec : Gadgets.OnCurve negShiftVal ∧ toPt negShiftVal = -fixedBaseShift := by
  obtain ⟨h, e⟩ := shift_pt
  have hneg : Gadgets.OnCurve negShiftVal := by
    show (0 - shiftY) ^ 2 = shiftX ^ 3 + curveA * shiftX + curveB
    have h' : shiftY ^ 2 = shiftX ^ 3 + curveA * shiftX + curveB := h
    rw [← h']; ring
  refine ⟨hneg, ?_⟩
  have hS : fixedBaseShift = pt shiftX shiftY h := by
    rw [fixedBaseShift, e, sum_four_pow, sumPow4_128]
  rw [hS, show toPt negShiftVal = pt shiftX (0 - shiftY) hneg from toPt_eq_pt' (x := shiftX) (y := 0 - shiftY) hneg]
  unfold pt
  rw [WeierstrassCurve.Affine.Point.neg_some]
  congr 1

theorem fixedBaseScalar_eq (e : Vector Fp 256) :
    ∑ i ∈ Finset.range 128, fixedBaseDigit e i * 4 ^ i = fixedBaseScalar e := by
  have h1 : ∑ i ∈ Finset.range 128, fixedBaseDigit e i * 4 ^ i =
      ∑ i ∈ Finset.range 128, (ext256 (fun k : Fin 256 => (e[k]).val) (2 * i) +
        2 * ext256 (fun k : Fin 256 => (e[k]).val) (2 * i + 1)) * 4 ^ i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : i < 128 := Finset.mem_range.mp hi
    simp [fixedBaseDigit, ext256, show 2 * i + 1 < 256 by omega, show 2 * i < 256 by omega]
  rw [h1, digits_regroup, fixedBaseScalar, sum_fin_ext]

theorem fixedBaseWindow_eq (e : Vector Fp 256) (k : ℕ) (hk : k < 128) :
    fixedBaseWindow e k = ((4 + ((e[2 * k]'(by omega)).val + 2 * (e[2 * k + 1]'(by omega)).val)) * 4 ^ k) • G := by
  simp only [fixedBaseWindow, fixedBaseDigit, dite_eq_left_of_eq_true (eq_true (show 2 * k + 1 < 256 by omega))]

theorem fixedBase_soundness :
    GeneralFormalCircuit.Soundness Fp fixedBase_main fixedBase_Assumptions fixedBase_Spec := by
  circuit_proof_start [fixedBase_main, fixedBase_Spec, fixedBase_Assumptions, affAdd, affAdd_Spec,
    affAdd_Assumptions, muxConst4, muxConst4_Spec, muxConst4_Assumptions]
  obtain ⟨hH, hbool⟩ := h_assumptions
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h_input
  obtain ⟨h0, hstep⟩ := h_holds
  simp only [Circuit.FoldlM.foldlAcc, Vector.getElem_finRange, circuit_norm] at hstep
  have hF : ∀ k : ℕ, ProvableStruct.eval env (Fin.foldl k (fun (_ : Var Point Fp) (i : Fin k) =>
      ({ x := var { index := i₀ + 4 + ↑i * 5 + 1 + 2 }, y := var { index := i₀ + 4 + ↑i * 5 + 1 + 3 } } :
        Var Point Fp)) { x := var { index := i₀ + 2 }, y := var { index := i₀ + 3 } }) =
      if k = 0 then (⟨env.get (i₀ + 2), env.get (i₀ + 3)⟩ : Point Fp)
      else ⟨env.get (i₀ + 4 + (k - 1) * 5 + 1 + 2), env.get (i₀ + 4 + (k - 1) * 5 + 1 + 3)⟩ := by
    intro k
    cases k with
    | zero => simp [Fin.foldl_zero, circuit_norm]
    | succ k => rw [Fin.foldl_succ_last]; simp [circuit_norm]
  set e := Vector.map (Expression.eval env) input_var_e with he
  set H : Point Fp := ⟨Expression.eval env input_var_h_x, Expression.eval env input_var_h_y⟩ with hHdef
  let st : ℕ → Point Fp := fun k => if k = 0 then (⟨env.get (i₀ + 2), env.get (i₀ + 3)⟩ : Point Fp)
      else ⟨env.get (i₀ + 4 + (k - 1) * 5 + 1 + 2), env.get (i₀ + 4 + (k - 1) * 5 + 1 + 3)⟩
  have hb : ∀ j (hj : j < 256), IsBool (Expression.eval env input_var_e[j]) := by
    intro j hj
    have := hbool ⟨j, hj⟩
    simpa [e] using this
  have he_get : ∀ j (hj : j < 256), e[j] = Expression.eval env input_var_e[j] := by
    intro j hj; simp [e]
  have inv : ∀ k ≤ 128, Gadgets.OnCurve (st k) ∧
      toPt (st k) = Offset.ep fixedBaseShift (fixedBaseWindow e) (toPt H) k := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨hon0, hneg0⟩ := negShift_spec
      have hns : ProvableStruct.eval env negShiftVar = negShiftVal := by
        simp only [negShiftVar, negShiftVal, circuit_norm]
      rw [hns] at h0
      obtain ⟨_, hon, heq⟩ := h0 ⟨hH, hon0⟩
      refine ⟨hon, ?_⟩
      show toPt ⟨env.get (i₀ + 2), env.get (i₀ + 3)⟩ = _
      rw [heq, hneg0]
      simp [Offset.ep, sub_eq_add_neg]
    | succ k ih =>
      intro hk
      obtain ⟨ihon, iheq⟩ := ih (by omega)
      have t := hstep ⟨k, by omega⟩
      erw [hF] at t
      obtain ⟨hmux, haff⟩ := t
      have hM := hmux ⟨hb (2 * k) (by omega), hb (2 * k + 1) (by omega)⟩
      rw [hM] at haff
      obtain ⟨honM, hptM⟩ := select_constTable ⟨k, by omega⟩ _ _ (hb (2 * k) (by omega))
        (hb (2 * k + 1) (by omega))
      obtain ⟨_, hon, heq⟩ := haff ⟨ihon, honM⟩
      have hst : st (k + 1) = ⟨env.get (i₀ + 4 + k * 5 + 1 + 2), env.get (i₀ + 4 + k * 5 + 1 + 3)⟩ := by
        simp [st]
      rw [hst]
      refine ⟨hon, ?_⟩
      rw [heq]
      change toPt (st k) + _ = _
      rw [iheq, hptM]
      simp only [Offset.ep, Finset.sum_range_succ, fixedBaseWindow_eq e k (by omega), he_get]
      abel
  have hfin := inv 128 le_rfl
  have hrec := fixedBase_rec G (toPt H) (fixedBaseDigit e)
    (Offset.ep fixedBaseShift (fixedBaseWindow e) (toPt H))
    (by simp [Offset.ep, fixedBaseShift])
    (fun i hi => by simp only [Offset.ep, Finset.sum_range_succ, fixedBaseWindow, add_assoc])
  erw [hF]
  refine ⟨hfin.1, hfin.2.trans (hrec.trans ?_)⟩
  rw [fixedBaseScalar_eq]

/-! ### Completeness (C1b) -/

theorem x_ne_of_toPt_ne {P Q : Point Fp} (hP : Gadgets.OnCurve P) (hQ : Gadgets.OnCurve Q)
    (h1 : toPt Q ≠ toPt P) (h2 : toPt Q ≠ -toPt P) : Q.x ≠ P.x := by
  obtain ⟨px, py⟩ := P
  obtain ⟨qx, qy⟩ := Q
  intro hx
  simp only at hx
  subst hx
  have hy : qy ^ 2 = py ^ 2 := by
    have a : qy ^ 2 = qx ^ 3 + curveA * qx + curveB := hQ
    have b : py ^ 2 = qx ^ 3 + curveA * qx + curveB := hP
    rw [a, b]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with h | h
  · subst h; exact h1 rfl
  · subst h
    apply h2
    rw [show toPt ⟨qx, -py⟩ = pt qx (-py) hQ from toPt_eq_pt' (x := qx) (y := -py) hQ,
      show toPt ⟨qx, py⟩ = pt qx py hP from toPt_eq_pt' (x := qx) (y := py) hP]
    unfold pt
    rw [WeierstrassCurve.Affine.Point.neg_some]
    congr 1
    dsimp [WeierstrassCurve.Affine.negY, W, Baseline.Projected.AffineBridge.W, CurveParameters.toMathlib]
    ring

theorem fixedBase_completeness :
    GeneralFormalCircuit.Completeness Fp fixedBase_main fixedBase_ProverAssumptions
      (fun _ _ _ => True) := by
  circuit_proof_start [fixedBase_main, fixedBase_ProverAssumptions, fixedBase_Assumptions, affAdd,
    affAdd_ProverAssumptions, affAdd_Assumptions, affAdd_Spec, muxConst4, muxConst4_Spec,
    muxConst4_Assumptions]
  simp only [Circuit.FoldlM.foldlAcc, Vector.getElem_finRange, circuit_norm] at h_env ⊢
  obtain ⟨⟨hH, hbool⟩, hS1, hS2, hT⟩ := h_assumptions
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h_input
  obtain ⟨h0, hstep⟩ := h_env
  have hF : ∀ k : ℕ, ProvableStruct.eval env.toEnvironment (Fin.foldl k (fun (_ : Var Point Fp) (i : Fin k) =>
      ({ x := var { index := i₀ + 4 + ↑i * 5 + 1 + 2 }, y := var { index := i₀ + 4 + ↑i * 5 + 1 + 3 } } :
        Var Point Fp)) { x := var { index := i₀ + 2 }, y := var { index := i₀ + 3 } }) =
      if k = 0 then (⟨env.get (i₀ + 2), env.get (i₀ + 3)⟩ : Point Fp)
      else ⟨env.get (i₀ + 4 + (k - 1) * 5 + 1 + 2), env.get (i₀ + 4 + (k - 1) * 5 + 1 + 3)⟩ := by
    intro k
    cases k with
    | zero => simp [Fin.foldl_zero, circuit_norm]
    | succ k => rw [Fin.foldl_succ_last]; simp [circuit_norm]
  set e := Vector.map (Expression.eval env.toEnvironment) input_var_e with he
  set H : Point Fp := ⟨Expression.eval env.toEnvironment input_var_h_x,
    Expression.eval env.toEnvironment input_var_h_y⟩ with hHdef
  let st : ℕ → Point Fp := fun k => if k = 0 then (⟨env.get (i₀ + 2), env.get (i₀ + 3)⟩ : Point Fp)
      else ⟨env.get (i₀ + 4 + (k - 1) * 5 + 1 + 2), env.get (i₀ + 4 + (k - 1) * 5 + 1 + 3)⟩
  have hb : ∀ j (hj : j < 256), IsBool (Expression.eval env.toEnvironment input_var_e[j]) := by
    intro j hj
    have := hbool ⟨j, hj⟩
    simpa [e] using this
  have he_get : ∀ j (hj : j < 256), e[j] = Expression.eval env.toEnvironment input_var_e[j] := by
    intro j hj; simp [e]
  obtain ⟨hon0, hneg0⟩ := negShift_spec
  have hns : ProvableStruct.eval env.toEnvironment negShiftVar = negShiftVal := by
    simp only [negShiftVar, negShiftVal, circuit_norm]
  have hx0 : negShiftVal.x ≠ H.x :=
    x_ne_of_toPt_ne hH hon0 (fun h => hS1 h.symm) (fun h => hS2 (by rw [h, neg_neg]))
  rw [hns] at h0 ⊢
  -- the mux output of step k is the window point
  have hmux : ∀ k (hk : k < 128), Gadgets.OnCurve ((constTable ⟨k, hk⟩).select
      (Expression.eval env.toEnvironment input_var_e[2 * k]) (Expression.eval env.toEnvironment input_var_e[2 * k + 1])) ∧
      toPt ((constTable ⟨k, hk⟩).select (Expression.eval env.toEnvironment input_var_e[2 * k])
        (Expression.eval env.toEnvironment input_var_e[2 * k + 1])) = fixedBaseWindow e k := by
    intro k hk
    obtain ⟨h1, h2⟩ := select_constTable ⟨k, hk⟩ _ _ (hb (2 * k) (by omega)) (hb (2 * k + 1) (by omega))
    refine ⟨h1, h2.trans ?_⟩
    rw [fixedBaseWindow_eq e k hk, he_get, he_get]
  have inv : ∀ k ≤ 128, Gadgets.OnCurve (st k) ∧
      toPt (st k) = Offset.ep fixedBaseShift (fixedBaseWindow e) (toPt H) k := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨_, hon, heq⟩ := h0 ⟨hH, hon0, hx0⟩ ⟨hH, hon0⟩
      refine ⟨hon, ?_⟩
      show toPt ⟨env.get (i₀ + 2), env.get (i₀ + 3)⟩ = _
      rw [heq, hneg0]
      simp [Offset.ep, sub_eq_add_neg]
    | succ k ih =>
      intro hk
      obtain ⟨ihon, iheq⟩ := ih (by omega)
      have t := hstep ⟨k, by omega⟩
      erw [hF] at t
      obtain ⟨hM, haff⟩ := t
      have hM' := hM ⟨hb (2 * k) (by omega), hb (2 * k + 1) (by omega)⟩
      rw [hM'] at haff
      obtain ⟨honM, hptM⟩ := hmux k (by omega)
      have hxk : ((constTable ⟨k, by omega⟩).select (Expression.eval env.toEnvironment input_var_e[2 * k])
          (Expression.eval env.toEnvironment input_var_e[2 * k + 1])).x ≠ (st k).x := by
        apply x_ne_of_toPt_ne ihon honM
        · rw [hptM, iheq]; exact fun h => (hT k (by omega)).1 h.symm
        · rw [hptM, iheq]; intro h; apply (hT k (by omega)).2; rw [h, neg_neg]
      obtain ⟨_, hon, heq⟩ := haff ⟨ihon, honM, fun h => hxk (by rw [← congrArg Point.x hM']; exact h)⟩ ⟨ihon, honM⟩
      have hst : st (k + 1) = ⟨env.get (i₀ + 4 + k * 5 + 1 + 2), env.get (i₀ + 4 + k * 5 + 1 + 3)⟩ := by
        simp [st]
      rw [hst]
      refine ⟨hon, ?_⟩
      rw [heq]
      change toPt (st k) + _ = _
      rw [iheq, hptM]
      simp only [Offset.ep, Finset.sum_range_succ]
      abel
  refine ⟨⟨hH, hon0, hx0⟩, fun i => ?_⟩
  obtain ⟨ion, ieq⟩ := inv i.val (by omega)
  obtain ⟨honM, hptM⟩ := hmux i.val i.isLt
  have hxi : ((constTable i).select (Expression.eval env.toEnvironment input_var_e[2 * ↑i])
      (Expression.eval env.toEnvironment input_var_e[2 * ↑i + 1])).x ≠ (st i.val).x := by
    apply x_ne_of_toPt_ne ion honM
    · rw [hptM, ieq]; exact fun h => (hT i.val i.isLt).1 h.symm
    · rw [hptM, ieq]; intro h; apply (hT i.val i.isLt).2; rw [h, neg_neg]
  have hM' := (hstep i).1 ⟨hb (2 * i.val) (by omega), hb (2 * i.val + 1) (by omega)⟩
  erw [hF]
  rw [hM']
  exact ⟨⟨hb (2 * i.val) (by omega), hb (2 * i.val + 1) (by omega)⟩, ion, honM,
    fun h => hxi (by rw [← congrArg Point.x hM']; exact h)⟩

def fixedBase : GeneralFormalCircuit Fp FixedBaseInput Point where
  main := fixedBase_main
  elaborated := fixedBase_elaborated
  Assumptions := fixedBase_Assumptions
  ProverAssumptions := fixedBase_ProverAssumptions
  Spec := fixedBase_Spec
  soundness := fixedBase_soundness
  completeness := fixedBase_completeness

end Solution.Projected
