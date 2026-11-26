import Solution.Projected.Gadgets
import Solution.Projected.Math.Ladder
import Solution.Projected.Math.OffsetGood
import Solution.Projected.Proof.FixedBase
import Clean.Circuit.Loops

/-!
# C2: offset tables and the alternating-offset ladder as bundled circuits

* `offsets`: from `H, Q, R, QR` build `plus = (3H, 3H+Q, 3H+R, 3H+QR)` and
  `minus = (−3H, −3H+Q, −3H+R, −3H+QR)` (one `affDouble`, seven `affAdd`).
* `ladder`: `acc₀ = −H`, `acc_{j+1} = 2·acc_j + T_j` for `j < 256`, where `T_j` is selected by
  `(r_{255−j}, t_{255−j})` from `plus` (even `j`) or `minus` (odd `j`); 254 steps in a
  `foldlRange 127` of double steps, two peeled steps, the last one an `elmTo` onto `target`.

Both are `GeneralFormalCircuit`s (Clean's proof boundary) called by `Circuit.main`; the
operations are exactly those of the former inline fragment.
-/

set_option maxRecDepth 10000

namespace Solution.Projected

open Solution.Projected.Gadgets

/-! ## Offset tables -/

structure OffsetsInput (F : Type) where
  h : Point F
  q : Point F
  r : Point F
  qr : Point F
  deriving ProvableStruct

structure OffsetTables (F : Type) where
  plus : Table4 F
  minus : Table4 F
  deriving ProvableStruct

def offsets_main (input : Var OffsetsInput Fp) : Circuit Fp (Var OffsetTables Fp) := do
  let hh ← Gadgets.affDouble input.h
  let hhh ← Gadgets.affAdd { P := hh, Q := input.h }
  let plus_p1 ← Gadgets.affAdd { P := hhh, Q := input.q }
  let plus_p2 ← Gadgets.affAdd { P := hhh, Q := input.r }
  let plus_p3 ← Gadgets.affAdd { P := hhh, Q := input.qr }
  let plus : Table4 (Expression Fp) := {
    p0 := { x := hhh.x, y := hhh.y },
    p1 := { x := plus_p1.x, y := plus_p1.y },
    p2 := { x := plus_p2.x, y := plus_p2.y },
    p3 := { x := plus_p3.x, y := plus_p3.y } }
  let nhhh : Var Point Fp := { x := hhh.x, y := .const 0 - hhh.y }
  let minus_p0 ← Gadgets.affAdd { P := nhhh, Q := input.q }
  let minus_p1 ← Gadgets.affAdd { P := nhhh, Q := input.r }
  let minus_p2 ← Gadgets.affAdd { P := nhhh, Q := input.qr }
  let minus : Table4 (Expression Fp) := {
    p0 := { x := nhhh.x, y := nhhh.y },
    p1 := { x := minus_p0.x, y := minus_p0.y },
    p2 := { x := minus_p1.x, y := minus_p1.y },
    p3 := { x := minus_p2.x, y := minus_p2.y } }
  return { plus, minus }

@[reducible] instance offsets_elaborated :
    ElaboratedCircuit Fp OffsetsInput OffsetTables offsets_main := by elaborate_circuit

/-- All four points of a table are on the curve. -/
def Table4.OnCurve (t : Table4 Fp) : Prop :=
  Gadgets.OnCurve t.p0 ∧ Gadgets.OnCurve t.p1 ∧ Gadgets.OnCurve t.p2 ∧ Gadgets.OnCurve t.p3

/-- The table `(s + O, s + Q, s + R, s + QR)` at group level. -/
def Table4.IsOffset (t : Table4 Fp) (s Q R QR : W.Point) : Prop :=
  toPt t.p0 = s ∧ toPt t.p1 = s + Q ∧ toPt t.p2 = s + R ∧ toPt t.p3 = s + QR

def offsets_Assumptions (input : OffsetsInput Fp) (_ : ProverData Fp) : Prop :=
  Gadgets.OnCurve input.h ∧ Gadgets.OnCurve input.q ∧ Gadgets.OnCurve input.r ∧ Gadgets.OnCurve input.qr

/-- Completeness preconditions: the catalogue conditions of the offset group (plan M3). -/
def offsets_ProverAssumptions (input : OffsetsInput Fp) (d : ProverData Fp) (_ : ProverHint Fp) : Prop :=
  offsets_Assumptions input d ∧ 3 • toPt input.h ≠ 0 ∧
  3 • toPt input.h ≠ toPt input.q ∧ 3 • toPt input.h ≠ -toPt input.q ∧
  3 • toPt input.h ≠ toPt input.r ∧ 3 • toPt input.h ≠ -toPt input.r ∧
  3 • toPt input.h ≠ toPt input.qr ∧ 3 • toPt input.h ≠ -toPt input.qr

def offsets_Spec (input : OffsetsInput Fp) (out : OffsetTables Fp) (_ : ProverData Fp) : Prop :=
  out.plus.OnCurve ∧ out.minus.OnCurve ∧
  out.plus.IsOffset (3 • toPt input.h) (toPt input.q) (toPt input.r) (toPt input.qr) ∧
  out.minus.IsOffset (-(3 • toPt input.h)) (toPt input.q) (toPt input.r) (toPt input.qr)

/-- `(x, 0 − y)` is the negation of an on-curve `(x, y)`. -/
theorem neg_point_spec {x y : Fp} (h : Gadgets.OnCurve ⟨x, y⟩) :
    Gadgets.OnCurve ⟨x, 0 - y⟩ ∧ toPt ⟨x, 0 - y⟩ = -toPt ⟨x, y⟩ := by
  have hneg : Gadgets.OnCurve ⟨x, 0 - y⟩ := by
    show (0 - y) ^ 2 = x ^ 3 + curveA * x + curveB
    have h' : y ^ 2 = x ^ 3 + curveA * x + curveB := h
    rw [← h']; ring
  refine ⟨hneg, ?_⟩
  rw [show toPt ⟨x, 0 - y⟩ = pt x (0 - y) hneg from toPt_eq_pt' (x := x) (y := 0 - y) hneg,
    show toPt ⟨x, y⟩ = pt x y h from toPt_eq_pt' (x := x) (y := y) h]
  unfold pt
  rw [WeierstrassCurve.Affine.Point.neg_some]
  congr 1
  dsimp [WeierstrassCurve.Affine.negY, W, Baseline.Projected.AffineBridge.W, CurveParameters.toMathlib]
  ring

theorem offsets_soundness :
    GeneralFormalCircuit.Soundness Fp offsets_main offsets_Assumptions offsets_Spec := by
  circuit_proof_start [offsets_main, offsets_Spec, offsets_Assumptions, affAdd, affAdd_Spec,
    affAdd_Assumptions, affDouble, affDouble_Spec, affDouble_Assumptions]
  obtain ⟨hH, hQ, hR, hQR⟩ := h_assumptions
  obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩ := h_input
  obtain ⟨d, a1, a2, a3, a4, m1, m2, m3⟩ := h_holds
  obtain ⟨hon2, hpt2⟩ := d hH
  obtain ⟨_, hon3, hpt3⟩ := a1 ⟨hon2, hH⟩
  obtain ⟨_, hp1, ept1⟩ := a2 ⟨hon3, hQ⟩
  obtain ⟨_, hp2, ept2⟩ := a3 ⟨hon3, hR⟩
  obtain ⟨_, hp3, ept3⟩ := a4 ⟨hon3, hQR⟩
  obtain ⟨hn, hnpt⟩ := neg_point_spec hon3
  obtain ⟨_, hm1, emt1⟩ := m1 ⟨hn, hQ⟩
  obtain ⟨_, hm2, emt2⟩ := m2 ⟨hn, hR⟩
  obtain ⟨_, hm3, emt3⟩ := m3 ⟨hn, hQR⟩
  have h3 : toPt { x := env.get (i₀ + 4 + 2), y := env.get (i₀ + 4 + 3) } =
      3 • toPt { x := Expression.eval env input_var_h_x, y := Expression.eval env input_var_h_y } := by
    rw [hpt3, hpt2]; abel
  refine ⟨⟨hon3, hp1, hp2, hp3⟩, ⟨hn, hm1, hm2, hm3⟩, ⟨h3, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [ept1, h3]
  · rw [ept2, h3]
  · rw [ept3, h3]
  · rw [hnpt, h3]
  · rw [emt1, hnpt, h3]
  · rw [emt2, hnpt, h3]
  · rw [emt3, hnpt, h3]


theorem offsets_completeness :
    GeneralFormalCircuit.Completeness Fp offsets_main offsets_ProverAssumptions (fun _ _ _ => True) := by
  -- SCAFFOLD-SORRY: proved in C2b (S41)
  sorry

def offsets : GeneralFormalCircuit Fp OffsetsInput OffsetTables where
  main := offsets_main
  elaborated := offsets_elaborated
  Assumptions := offsets_Assumptions
  ProverAssumptions := offsets_ProverAssumptions
  Spec := offsets_Spec
  soundness := offsets_soundness
  completeness := offsets_completeness

/-! ## Ladder -/

structure LadderInput (F : Type) where
  h : Point F
  plus : Table4 F
  minus : Table4 F
  r : Vector F 256
  t : Vector F 256
  target : Point F
  deriving ProvableStruct

def ladder_main (input : Var LadderInput Fp) : Circuit Fp Unit := do
  let acc0 : Var Point Fp := { x := input.h.x, y := .const 0 - input.h.y }
  let acc254 ← Circuit.foldlRange 127 acc0 fun acc k => do
    let i1 := 255 - 2 * k.val
    let i2 := 254 - 2 * k.val
    let t1 ← Gadgets.mux4 { b0 := input.r[i1], b1 := input.t[i1], table := input.plus }
    let acc1 ← Gadgets.elm { A := acc, T := t1 }
    let t2 ← Gadgets.mux4 { b0 := input.r[i2], b1 := input.t[i2], table := input.minus }
    Gadgets.elm { A := acc1, T := t2 }
  let t_254 ← Gadgets.mux4 { b0 := input.r[1], b1 := input.t[1], table := input.plus }
  let acc255 ← Gadgets.elm { A := acc254, T := t_254 }
  let t_255 ← Gadgets.mux4 { b0 := input.r[0], b1 := input.t[0], table := input.minus }
  Gadgets.elmTo { A := acc255, T := t_255, target := input.target }

@[reducible] instance ladder_elaborated :
    ElaboratedCircuit Fp LadderInput unit ladder_main := by elaborate_circuit

/-- The table used at ladder step `j`: `plus` for even `j`, `minus` for odd `j`. -/
def ladderTable (input : LadderInput Fp) (j : ℕ) : Table4 Fp :=
  if Even j then input.plus else input.minus

/-- The point added at step `j`, selected by bits `r_{255−j}, t_{255−j}`. -/
noncomputable def ladderSel (input : LadderInput Fp) (j : ℕ) : W.Point :=
  toPt ((ladderTable input j).select input.r[255 - j]! input.t[255 - j]!)

/-- The accumulator: `acc₀ = −H`, `acc_{j+1} = 2·acc_j + T_j`. -/
noncomputable def ladderAcc (input : LadderInput Fp) : ℕ → W.Point
  | 0 => -toPt input.h
  | j + 1 => 2 • ladderAcc input j + ladderSel input j

def ladder_Assumptions (input : LadderInput Fp) (_ : ProverData Fp) : Prop :=
  Gadgets.OnCurve input.h ∧ input.plus.OnCurve ∧ input.minus.OnCurve ∧
  (∀ k : Fin 256, IsBool input.r[k]) ∧ (∀ k : Fin 256, IsBool input.t[k])

/-- Completeness preconditions: the ladder catalogue conditions (plan M3) and the target. -/
def ladder_ProverAssumptions (input : LadderInput Fp) (d : ProverData Fp) (_ : ProverHint Fp) : Prop :=
  ladder_Assumptions input d ∧
  (∀ j < 256, ladderSel input j ≠ ladderAcc input j ∧ ladderSel input j ≠ -ladderAcc input j) ∧
  (∀ j < 255, ladderAcc input (j + 1) ≠ 0) ∧
  Gadgets.OnCurve input.target ∧ toPt input.target = ladderAcc input 256

def ladder_Spec (input : LadderInput Fp) (_ : unit Fp) (_ : ProverData Fp) : Prop :=
  Gadgets.OnCurve input.target ∧ toPt input.target = ladderAcc input 256

theorem select_onCurve (T : Table4 Fp) (hT : T.OnCurve) (b0 b1 : Fp) (h0 : IsBool b0) (h1 : IsBool b1) :
    Gadgets.OnCurve (T.select b0 b1) := by
  obtain ⟨t0, t1, t2, t3⟩ := hT
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> simp [Table4.select, t0, t1, t2, t3]

theorem ladderAcc_succ (input : LadderInput Fp) (j : ℕ) :
    ladderAcc input (j + 1) = 2 • ladderAcc input j + ladderSel input j := rfl

theorem ladderSel_even (input : LadderInput Fp) (j : ℕ) (hj : j < 256) (he : Even j) :
    ladderSel input j = toPt (input.plus.select (input.r[255 - j]'(by omega)) (input.t[255 - j]'(by omega))) := by
  simp [ladderSel, ladderTable, he, getElem!_pos input.r (255 - j) (by omega),
    getElem!_pos input.t (255 - j) (by omega)]

theorem ladderSel_odd (input : LadderInput Fp) (j : ℕ) (hj : j < 256) (he : ¬ Even j) :
    ladderSel input j = toPt (input.minus.select (input.r[255 - j]'(by omega)) (input.t[255 - j]'(by omega))) := by
  simp [ladderSel, ladderTable, he, getElem!_pos input.r (255 - j) (by omega),
    getElem!_pos input.t (255 - j) (by omega)]

theorem ladder_soundness :
    GeneralFormalCircuit.Soundness Fp ladder_main ladder_Assumptions ladder_Spec := by
  circuit_proof_start [ladder_main, ladder_Spec, ladder_Assumptions, mux4, mux4_Spec, mux4_Assumptions,
    elm, elm_Spec, elm_Assumptions, elmTo, elmTo_Spec, elmTo_Assumptions]
  simp only [Circuit.FoldlM.foldlAcc, Vector.getElem_finRange, circuit_norm,
    show (0 : ℕ) < 127 from by norm_num, dite_true] at h_holds ⊢
  obtain ⟨hH, hPL, hMI, hbr, hbt⟩ := h_assumptions
  obtain ⟨⟨hhx, hhy⟩, _, _, hr, ht, _, _⟩ := h_input
  obtain ⟨hloop, m254, e254, m255, e255⟩ := h_holds
  set inp : LadderInput Fp := ⟨⟨input_h_x, input_h_y⟩,
    ⟨⟨input_plus_p0_x, input_plus_p0_y⟩, ⟨input_plus_p1_x, input_plus_p1_y⟩,
      ⟨input_plus_p2_x, input_plus_p2_y⟩, ⟨input_plus_p3_x, input_plus_p3_y⟩⟩,
    ⟨⟨input_minus_p0_x, input_minus_p0_y⟩, ⟨input_minus_p1_x, input_minus_p1_y⟩,
      ⟨input_minus_p2_x, input_minus_p2_y⟩, ⟨input_minus_p3_x, input_minus_p3_y⟩⟩,
    input_r, input_t, ⟨input_target_x, input_target_y⟩⟩ with hinp
  have hrb : ∀ j (hj : j < 256), Expression.eval env input_var_r[j] = input_r[j] := by
    intro j hj; rw [← hr]; simp
  have htb : ∀ j (hj : j < 256), Expression.eval env input_var_t[j] = input_t[j] := by
    intro j hj; rw [← ht]; simp
  have br : ∀ j (hj : j < 256), IsBool (Expression.eval env input_var_r[j]) := by
    intro j hj; rw [hrb j hj]; exact hbr ⟨j, hj⟩
  have bt : ∀ j (hj : j < 256), IsBool (Expression.eval env input_var_t[j]) := by
    intro j hj; rw [htb j hj]; exact hbt ⟨j, hj⟩
  have hF : ∀ k : ℕ, ProvableStruct.eval env (Fin.foldl k (fun (_ : Var Point Fp) (i : Fin k) =>
      ({ x := var { index := i₀ + ↑i * 24 + 6 + 6 + 6 + 4 }, y := var { index := i₀ + ↑i * 24 + 6 + 6 + 6 + 5 } } :
        Var Point Fp)) { x := input_var_h_x, y := Expression.const 0 - input_var_h_y }) =
      if k = 0 then (⟨input_h_x, 0 - input_h_y⟩ : Point Fp)
      else ⟨env.get (i₀ + (k - 1) * 24 + 6 + 6 + 6 + 4), env.get (i₀ + (k - 1) * 24 + 6 + 6 + 6 + 5)⟩ := by
    intro k
    cases k with
    | zero => simp [Fin.foldl_zero, circuit_norm, hhx, hhy]
    | succ k => rw [Fin.foldl_succ_last]; simp [circuit_norm]
  let st : ℕ → Point Fp := fun k => if k = 0 then (⟨input_h_x, 0 - input_h_y⟩ : Point Fp)
      else ⟨env.get (i₀ + (k - 1) * 24 + 6 + 6 + 6 + 4), env.get (i₀ + (k - 1) * 24 + 6 + 6 + 6 + 5)⟩
  have inv : ∀ k ≤ 127, Gadgets.OnCurve (st k) ∧ toPt (st k) = ladderAcc inp (2 * k) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact neg_point_spec hH
    | succ k ih =>
      intro hk
      obtain ⟨ihon, iheq⟩ := ih (by omega)
      have t := hloop ⟨k, by omega⟩
      erw [hF] at t
      simp only [Fin.val_mk] at t
      obtain ⟨mx1, el1, mx2, el2⟩ := t
      have hM1 := mx1 ⟨br (255 - 2 * k) (by omega), bt (255 - 2 * k) (by omega)⟩
      have hM2 := mx2 ⟨br (254 - 2 * k) (by omega), bt (254 - 2 * k) (by omega)⟩
      rw [hrb _ (by omega), htb _ (by omega)] at hM1 hM2
      have on1 := select_onCurve _ hPL _ _ (hbr ⟨255 - 2 * k, by omega⟩) (hbt ⟨255 - 2 * k, by omega⟩)
      have on2 := select_onCurve _ hMI _ _ (hbr ⟨254 - 2 * k, by omega⟩) (hbt ⟨254 - 2 * k, by omega⟩)
      rw [← hM1] at on1
      rw [← hM2] at on2
      obtain ⟨onN, eqN⟩ := el1 ⟨ihon, on1⟩
      obtain ⟨onS, eqS⟩ := el2 ⟨onN, on2⟩
      have hsel1 : toPt ⟨env.get (i₀ + k * 24 + 1 + 1), env.get (i₀ + k * 24 + 1 + 1 + 1 + 1 + 1)⟩ =
          ladderSel inp (2 * k) := by
        rw [hM1, ladderSel_even inp (2 * k) (by omega) (even_two_mul k)]
      have hsel2 : toPt ⟨env.get (i₀ + k * 24 + 6 + 6 + 1 + 1), env.get (i₀ + k * 24 + 6 + 6 + 1 + 1 + 1 + 1 + 1)⟩ =
          ladderSel inp (2 * k + 1) := by
        rw [hM2, ladderSel_odd inp (2 * k + 1) (by omega) (by simp [Nat.even_add_one])]
        congr 2 <;> congr 1 <;> omega
      have hst : st (k + 1) = ⟨env.get (i₀ + k * 24 + 6 + 6 + 6 + 4), env.get (i₀ + k * 24 + 6 + 6 + 6 + 5)⟩ := by
        simp [st]
      rw [hst]
      refine ⟨onS, ?_⟩
      rw [eqS, eqN, hsel2, hsel1]
      change 2 • (2 • toPt (st k) + _) + _ = _
      rw [iheq, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, ladderAcc_succ, ladderAcc_succ]
  obtain ⟨on127, eq127⟩ := inv 127 le_rfl
  erw [hF] at e254
  simp only [show (127 : ℕ) ≠ 0 from by norm_num, if_false] at e254
  have hM := m254 ⟨br 1 (by omega), bt 1 (by omega)⟩
  have hM' := m255 ⟨br 0 (by omega), bt 0 (by omega)⟩
  rw [hrb _ (by omega), htb _ (by omega)] at hM hM'
  have onM := select_onCurve _ hPL _ _ (hbr ⟨1, by omega⟩) (hbt ⟨1, by omega⟩)
  have onM' := select_onCurve _ hMI _ _ (hbr ⟨0, by omega⟩) (hbt ⟨0, by omega⟩)
  rw [← hM] at onM
  rw [← hM'] at onM'
  obtain ⟨on255, eq255⟩ := e254 ⟨on127, onM⟩
  obtain ⟨onT, eqT⟩ := e255 ⟨on255, onM'⟩
  refine ⟨onT, ?_⟩
  rw [eqT, eq255, hM, hM']
  change 2 • (2 • toPt (st 127) + _) + _ = _
  rw [eq127, show ladderAcc inp 256 = 2 • ladderAcc inp 255 + ladderSel inp 255 from rfl,
    show ladderAcc inp 255 = 2 • ladderAcc inp 254 + ladderSel inp 254 from rfl,
    ladderSel_even inp 254 (by omega) (by decide), ladderSel_odd inp 255 (by omega) (by decide)]

theorem ladder_completeness :
    GeneralFormalCircuit.Completeness (Output := unit) Fp ladder_main ladder_ProverAssumptions
      (fun _ _ _ => True) := by
  -- SCAFFOLD-SORRY: proved in C2b (S41)
  sorry

def ladder : GeneralFormalCircuit Fp LadderInput unit where
  main := ladder_main
  elaborated := ladder_elaborated
  Assumptions := ladder_Assumptions
  ProverAssumptions := ladder_ProverAssumptions
  Spec := ladder_Spec
  soundness := ladder_soundness
  completeness := ladder_completeness

end Solution.Projected
