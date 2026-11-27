import Solution.Projected.Circuit
import Solution.Projected.Proof.Gadget1
import Solution.Projected.Proof.Gadget2
import Solution.Projected.Proof.Gadget3
import Solution.Projected.Proof.Gadget4
import Solution.Projected.Proof.Gadget5
import Solution.Projected.Proof.Gadget6
import Solution.Projected.Proof.Gadget7
import Solution.Projected.Proof.Gadget8
import Solution.Projected.Proof.Gadget9
import Solution.Projected.Proof.Util
import Challenge.Utils.CostR1CS

set_option maxRecDepth 10000

namespace Solution.Projected

open Challenge.CostR1CS
open Challenge.CostR1CS.Lemmas
open Challenge.WitgenIR
open Solution.Projected.Gadgets
open Solution.Projected.Proof

/-! ## Helper lemmas for output affineness -/

/-- Outputs of affDouble are fresh variables, hence affine. -/
theorem affDouble_output_affine (input : Var Point Fp) (n : ℕ) :
    Affine ((Gadgets.affDouble input).output n).x ∧ Affine ((Gadgets.affDouble input).output n).y := by
  simp [Gadgets.affDouble, Gadgets.affDouble_elaborated, circuit_norm]
  constructor <;> exact Affine.var _

/-- Outputs of affAdd are fresh variables, hence affine. -/
theorem affAdd_output_affine (input : Var AffAddInput Fp) (n : ℕ) :
    Affine ((Gadgets.affAdd input).output n).x ∧ Affine ((Gadgets.affAdd input).output n).y := by
  simp [Gadgets.affAdd, Gadgets.affAdd_elaborated, circuit_norm]
  constructor <;> exact Affine.var _

/-! ## R1CS for bundled circuits -/

/-- `offsets` is R1CS when inputs are affine. -/
theorem offsets_r1cs (input : Var OffsetsInput Fp)
    (h_hx : Affine input.h.x) (h_hy : Affine input.h.y)
    (h_qx : Affine input.q.x) (h_qy : Affine input.q.y)
    (h_rx : Affine input.r.x) (h_ry : Affine input.r.y)
    (h_qrx : Affine input.qr.x) (h_qry : Affine input.qr.y) :
    IsR1CSCirc (offsets input) := by
  apply IsR1CSCirc.subcircuitWithAssertion
  intro n
  have : offsets.main = offsets_main := rfl
  rw [this]
  simp only [offsets_main]
  apply IsR1CSCirc.bind_out
  · exact affDouble_r1cs input.h h_hx h_hy
  · intro n1
    have h_hh := affDouble_output_affine input.h n1
    apply IsR1CSCirc.bind_out
    · exact affAdd_r1cs { P := (Gadgets.affDouble input.h).output n1, Q := input.h } h_hh.1 h_hh.2 h_hx h_hy
    · intro n2
      have h_hhh := affAdd_output_affine { P := (Gadgets.affDouble input.h).output n1, Q := input.h } n2
      apply IsR1CSCirc.bind_out
      · exact affAdd_r1cs { P := (Gadgets.affAdd { P := (Gadgets.affDouble input.h).output n1, Q := input.h }).output n2, Q := input.q }
          h_hhh.1 h_hhh.2 h_qx h_qy
      · intro n3
        have h_plus_p1 := affAdd_output_affine { P := (Gadgets.affAdd { P := (Gadgets.affDouble input.h).output n1, Q := input.h }).output n2, Q := input.q } n3
        apply IsR1CSCirc.bind_out
        · exact affAdd_r1cs { P := (Gadgets.affAdd { P := (Gadgets.affDouble input.h).output n1, Q := input.h }).output n2, Q := input.r }
            h_hhh.1 h_hhh.2 h_rx h_ry
        · intro n4
          have h_plus_p2 := affAdd_output_affine { P := (Gadgets.affAdd { P := (Gadgets.affDouble input.h).output n1, Q := input.h }).output n2, Q := input.r } n4
          apply IsR1CSCirc.bind_out
          · exact affAdd_r1cs { P := (Gadgets.affAdd { P := (Gadgets.affDouble input.h).output n1, Q := input.h }).output n2, Q := input.qr }
              h_hhh.1 h_hhh.2 h_qrx h_qry
          · intro n5
            have h_plus_p3 := affAdd_output_affine { P := (Gadgets.affAdd { P := (Gadgets.affDouble input.h).output n1, Q := input.h }).output n2, Q := input.qr } n5
            let nhhh_x : Expression Fp := ((Gadgets.affAdd { P := (Gadgets.affDouble input.h).output n1, Q := input.h }).output n2).x
            let nhhh_y : Expression Fp := Expression.const 0 - ((Gadgets.affAdd { P := (Gadgets.affDouble input.h).output n1, Q := input.h }).output n2).y
            have h_nhhh_x : Affine nhhh_x := h_hhh.1
            have h_nhhh_y : Affine nhhh_y := Affine.neg h_hhh.2
            apply IsR1CSCirc.bind_out
            · exact affAdd_r1cs { P := { x := nhhh_x, y := nhhh_y }, Q := input.q } h_nhhh_x h_nhhh_y h_qx h_qy
            · intro n6
              have h_minus_p0 := affAdd_output_affine { P := { x := nhhh_x, y := nhhh_y }, Q := input.q } n6
              apply IsR1CSCirc.bind_out
              · exact affAdd_r1cs { P := { x := nhhh_x, y := nhhh_y }, Q := input.r } h_nhhh_x h_nhhh_y h_rx h_ry
              · intro n7
                have h_minus_p1 := affAdd_output_affine { P := { x := nhhh_x, y := nhhh_y }, Q := input.r } n7
                apply IsR1CSCirc.bind_out
                · exact affAdd_r1cs { P := { x := nhhh_x, y := nhhh_y }, Q := input.qr } h_nhhh_x h_nhhh_y h_qrx h_qry
                · intro n8
                  have h_minus_p2 := affAdd_output_affine { P := { x := nhhh_x, y := nhhh_y }, Q := input.qr } n8
                  apply IsR1CSCirc.pure

/-- A `Fin.foldl` whose step always lands in `P` ends in `P`. -/
theorem fin_foldl_last {β : Type} (P : β → Prop) (init : β) (h0 : P init) :
    ∀ (k : ℕ) (f : β → Fin k → β), (∀ a j, P (f a j)) → P (Fin.foldl k f init) := by
  intro k f hf
  cases k with
  | zero => simpa [Fin.foldl_zero] using h0
  | succ k => rw [Fin.foldl_succ_last]; exact hf _ _

theorem muxConst4_output_affine (i : Fin 128) (input : Var MuxConst4Input Fp) (n : ℕ)
    (hb0 : Affine input.b0) (hb1 : Affine input.b1) :
    Affine ((Gadgets.muxConst4 i input).output n).x ∧ Affine ((Gadgets.muxConst4 i input).output n).y := by
  simp only [Gadgets.muxConst4, Gadgets.muxConst4_elaborated, circuit_norm, muxCoord]
  constructor <;>
    exact Affine.add (Affine.add (Affine.add (Affine.const _) (affine_const_mul hb0)) (affine_const_mul hb1))
      (affine_const_mul (Affine.var _))

/-- Every accumulator of a `foldlRange` satisfies `P` when `init` does and every step output does. -/
theorem foldlAcc_inv {β : Type} {m : ℕ} (P : β → Prop) {init : β} {body : β → Fin m → Circuit Fp β}
    (h0 : P init) (hstep : ∀ s i n, P ((body s i).output n)) (n : ℕ) (i : Fin m) :
    P (Circuit.FoldlM.foldlAcc n (Vector.finRange m) body init i) := by
  rw [Circuit.FoldlM.foldlAcc]
  apply finFoldl_invariant P _ _ h0
  intro acc j _
  exact hstep _ _ _

/-- `fixedBase_main` is R1CS when inputs are affine (the loop accumulator stays affine).
Proved by rewriting `operations` down to the loop body: never leave a goal
`operationsIsR1CS (<whole loop>.operations n)` to `exact`/`apply`, which unfolds the loop. -/
theorem fixedBase_main_r1cs (input : Var FixedBaseInput Fp)
    (h_hx : Affine input.h.x) (h_hy : Affine input.h.y)
    (h_e : ∀ k : Fin 256, Affine input.e[k]) :
    IsR1CSCirc (fixedBase_main input) := by
  have hE : ∀ (k : ℕ) (hk : k < 256), Affine input.e[k] := fun k hk => h_e ⟨k, hk⟩
  intro n
  simp only [fixedBase_main]
  rw [Circuit.bind_operations_eq, operationsIsR1CS_append]
  refine ⟨affAdd_r1cs { P := input.h, Q := negShiftVar } h_hx h_hy (Affine.const _)
    (Affine.sub (Affine.const _) (Affine.const _)) n, ?_⟩
  rw [Circuit.foldlRange.operations_eq]
  apply operationsIsR1CS_flatten_ofFn
  intro i
  rw [Circuit.bind_operations_eq, operationsIsR1CS_append]
  have ht := muxConst4_output_affine i { b0 := input.e[2 * i.val], b1 := input.e[2 * i.val + 1] }
  refine ⟨muxConst4_r1cs i _ (hE _ (by omega)) (hE _ (by omega)) _,
    affAdd_r1cs _ ?_ ?_ (ht _ (hE _ (by omega)) (hE _ (by omega))).1
      (ht _ (hE _ (by omega)) (hE _ (by omega))).2 _⟩
  · refine (foldlAcc_inv (fun s : Var Point Fp => Affine s.x ∧ Affine s.y) (affAdd_output_affine _ n)
      ?_ _ _).1
    intro s j m
    rw [Circuit.bind_output_eq]
    exact affAdd_output_affine _ _
  · refine (foldlAcc_inv (fun s : Var Point Fp => Affine s.x ∧ Affine s.y) (affAdd_output_affine _ n)
      ?_ _ _).2
    intro s j m
    rw [Circuit.bind_output_eq]
    exact affAdd_output_affine _ _

attribute [local irreducible] fixedBase_main in
/-- `fixedBase` is R1CS when inputs are affine. -/
theorem fixedBase_r1cs (input : Var FixedBaseInput Fp)
    (h_hx : Affine input.h.x) (h_hy : Affine input.h.y)
    (h_e : ∀ k : Fin 256, Affine input.e[k]) :
    IsR1CSCirc (fixedBase input) :=
  IsR1CSCirc.subcircuitWithAssertion (fixedBase_main_r1cs input h_hx h_hy h_e)

theorem mux4_output_affine (input : Var Mux4Input Fp) (n : ℕ) :
    Affine ((Gadgets.mux4 input).output n).x ∧ Affine ((Gadgets.mux4 input).output n).y := by
  simp [Gadgets.mux4, Gadgets.mux4_elaborated, circuit_norm]
  constructor <;> exact Affine.var _

theorem elm_output_affine (input : Var ElmInput Fp) (n : ℕ) :
    Affine ((Gadgets.elm input).output n).x ∧ Affine ((Gadgets.elm input).output n).y := by
  simp [Gadgets.elm, Gadgets.elm_elaborated, circuit_norm]
  constructor <;> exact Affine.var _

/-- Affine points. -/
def AffPt (P : Var Point Fp) : Prop := Affine P.x ∧ Affine P.y

/-- Affine tables. -/
def AffTab (T : Var Table4 Fp) : Prop :=
  AffPt T.p0 ∧ AffPt T.p1 ∧ AffPt T.p2 ∧ AffPt T.p3

theorem mux4_r1cs' (b0 b1 : Expression Fp) (T : Var Table4 Fp) (hb0 : Affine b0) (hb1 : Affine b1)
    (hT : AffTab T) : IsR1CSCirc (Gadgets.mux4 { b0 := b0, b1 := b1, table := T }) :=
  mux4_r1cs _ hb0 hb1 hT.1.1 hT.1.2 hT.2.1.1 hT.2.1.2 hT.2.2.1.1 hT.2.2.1.2 hT.2.2.2.1 hT.2.2.2.2

/-- `ladder_main` is R1CS when inputs are affine (same rewriting discipline as `fixedBase_main_r1cs`). -/
theorem ladder_main_r1cs (input : Var LadderInput Fp)
    (h_h : AffPt input.h) (h_plus : AffTab input.plus) (h_minus : AffTab input.minus)
    (h_r : ∀ k : Fin 256, Affine input.r[k]) (h_t : ∀ k : Fin 256, Affine input.t[k])
    (h_target : AffPt input.target) :
    IsR1CSCirc (ladder_main input) := by
  have hR : ∀ (k : ℕ) (hk : k < 256), Affine input.r[k] := fun k hk => h_r ⟨k, hk⟩
  have hT : ∀ (k : ℕ) (hk : k < 256), Affine input.t[k] := fun k hk => h_t ⟨k, hk⟩
  intro n
  simp only [ladder_main]
  rw [Circuit.bind_operations_eq, operationsIsR1CS_append]
  constructor
  · rw [Circuit.foldlRange.operations_eq]
    apply operationsIsR1CS_flatten_ofFn
    intro i
    have h0 : AffPt { x := input.h.x, y := Expression.const 0 - input.h.y } :=
      ⟨h_h.1, Affine.sub (Affine.const _) h_h.2⟩
    rw [Circuit.bind_operations_eq, operationsIsR1CS_append, Circuit.bind_operations_eq,
      operationsIsR1CS_append, Circuit.bind_operations_eq, operationsIsR1CS_append]
    refine ⟨mux4_r1cs' _ _ _ (hR _ (by omega)) (hT _ (by omega)) h_plus _,
      elm_r1cs _ ?_ ?_ (mux4_output_affine _ _).1 (mux4_output_affine _ _).2 _,
      mux4_r1cs' _ _ _ (hR _ (by omega)) (hT _ (by omega)) h_minus _,
      elm_r1cs _ (elm_output_affine _ _).1 (elm_output_affine _ _).2
        (mux4_output_affine _ _).1 (mux4_output_affine _ _).2 _⟩
    · refine (foldlAcc_inv AffPt h0 ?_ _ _).1
      intro s j m
      rw [Circuit.bind_output_eq, Circuit.bind_output_eq, Circuit.bind_output_eq]
      exact elm_output_affine _ _
    · refine (foldlAcc_inv AffPt h0 ?_ _ _).2
      intro s j m
      rw [Circuit.bind_output_eq, Circuit.bind_output_eq, Circuit.bind_output_eq]
      exact elm_output_affine _ _
  · rw [Circuit.bind_operations_eq, operationsIsR1CS_append, Circuit.bind_operations_eq,
      operationsIsR1CS_append, Circuit.bind_operations_eq, operationsIsR1CS_append]
    have h0 : AffPt { x := input.h.x, y := Expression.const 0 - input.h.y } :=
      ⟨h_h.1, Affine.sub (Affine.const _) h_h.2⟩
    refine ⟨mux4_r1cs' _ _ _ (hR 1 (by norm_num)) (hT 1 (by norm_num)) h_plus _,
      elm_r1cs _ ?_ ?_ (mux4_output_affine _ _).1 (mux4_output_affine _ _).2 _,
      mux4_r1cs' _ _ _ (hR 0 (by norm_num)) (hT 0 (by norm_num)) h_minus _,
      elmTo_r1cs _ (elm_output_affine _ _).1 (elm_output_affine _ _).2
        (mux4_output_affine _ _).1 (mux4_output_affine _ _).2 h_target.1 h_target.2 _⟩
    · rw [Circuit.foldlRange.output_eq]
      refine (fin_foldl_last AffPt _ h0 _ _ ?_).1
      intro a j
      rw [Circuit.bind_output_eq, Circuit.bind_output_eq, Circuit.bind_output_eq]
      exact elm_output_affine _ _
    · rw [Circuit.foldlRange.output_eq]
      refine (fin_foldl_last AffPt _ h0 _ _ ?_).2
      intro a j
      rw [Circuit.bind_output_eq, Circuit.bind_output_eq, Circuit.bind_output_eq]
      exact elm_output_affine _ _

attribute [local irreducible] ladder_main in
/-- `ladder` is R1CS when inputs are affine. -/
theorem ladder_r1cs (input : Var LadderInput Fp)
    (h_h : AffPt input.h) (h_plus : AffTab input.plus) (h_minus : AffTab input.minus)
    (h_r : ∀ k : Fin 256, Affine input.r[k]) (h_t : ∀ k : Fin 256, Affine input.t[k])
    (h_target : AffPt input.target) :
    IsR1CSCirc (ladder input) :=
  IsR1CSCirc.subcircuitWithAssertion (ladder_main_r1cs input h_h h_plus h_minus h_r h_t h_target)

/-! ## R1CS for the main circuit -/

theorem input_affine {F : Type} [Field F] (input : Var Input F) (h : AffineProvable input) :
    Affine input.pkX ∧ Affine input.pkY ∧ Affine input.digest ∧ Affine input.r ∧ Affine input.s := by
  rcases input with ⟨a, b, c, d, e⟩
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
  have h3 := h 3 (by decide); have h4 := h 4 (by decide)
  simp only [circuit_norm, explicit_provable_type] at h0 h1 h2 h3 h4
  simp only [ProvableStruct.componentsToElements, ProvableStruct.toComponents] at h0 h1 h2 h3 h4
  have hf : ∀ x : Expression F, toElements (M := field) x = #v[x] := fun _ => rfl
  simp only [hf] at h0 h1 h2 h3 h4
  simp at h0 h1 h2 h3 h4
  exact ⟨h0, h1, h2, h3, h4⟩

theorem bit3_output_affine (i : ℕ) (u : Var unit Fp) (n : ℕ) :
    Affine ((Gadgets.bit3 i u).output n).e ∧ Affine ((Gadgets.bit3 i u).output n).r ∧
      Affine ((Gadgets.bit3 i u).output n).t := by
  simp only [subcircuitWithAssertion, Circuit.output]
  rw [show (Gadgets.bit3 i).output = (Gadgets.bit3_elaborated i).output from rfl]
  simp [circuit_norm]
  exact ⟨Affine.var _, Affine.var _, Affine.var _⟩

theorem bits_affine {c : Circuit.ConstantLength fun i : Fin 256 => Gadgets.bit3 i.val ()} (n : ℕ) (k : Fin 256) :
    Affine ((Circuit.mapFinRange 256 (fun i : Fin 256 => Gadgets.bit3 i.val ()) c).output n)[k].e ∧
    Affine ((Circuit.mapFinRange 256 (fun i : Fin 256 => Gadgets.bit3 i.val ()) c).output n)[k].r ∧
    Affine ((Circuit.mapFinRange 256 (fun i : Fin 256 => Gadgets.bit3 i.val ()) c).output n)[k].t := by
  simp only [Circuit.mapFinRange.output_eq, Fin.getElem_fin, Vector.getElem_mapFinRange]
  exact bit3_output_affine _ _ _

theorem fixedBase_output_affine (input : Var FixedBaseInput Fp) (n : ℕ) :
    AffPt ((subcircuitWithAssertion fixedBase input).output n) := by
  simp only [subcircuitWithAssertion, Circuit.output]
  rw [show fixedBase.output = fixedBase_elaborated.output from rfl]
  simp [circuit_norm]
  exact fin_foldl_last AffPt _ ⟨Affine.var _, Affine.var _⟩ _ _ fun _ _ => ⟨Affine.var _, Affine.var _⟩

theorem offsets_output_affine (input : Var OffsetsInput Fp) (n : ℕ) :
    AffTab ((subcircuitWithAssertion offsets input).output n).plus ∧
      AffTab ((subcircuitWithAssertion offsets input).output n).minus := by
  simp only [subcircuitWithAssertion, Circuit.output]
  rw [show offsets.output = offsets_elaborated.output from rfl]
  simp [circuit_norm]
  have V : ∀ a b : Variable Fp, AffPt { x := Expression.var a, y := Expression.var b } :=
    fun _ _ => ⟨Affine.var _, Affine.var _⟩
  exact ⟨⟨V _ _, V _ _, V _ _, V _ _⟩,
    ⟨⟨Affine.var _, Affine.sub (Affine.const _) (Affine.var _)⟩, V _ _, V _ _, V _ _⟩⟩

theorem zero_affine : Affine (0 : Expression Fp) := by
  show degree (Expression.const 0) ≤ 1
  simp

/-- Step `rw` for one `bind` of `main`: split its operations into head and continuation. -/
macro "bstep" : tactic => `(tactic| rw [Circuit.bind_operations_eq, operationsIsR1CS_append])

/-- `main` is R1CS on affine inputs. Same rewriting discipline as `fixedBase_main_r1cs`:
the operations are split bind by bind, never unifying against the whole circuit. -/
theorem main_r1cs (input : Var Input Fp) (hin : AffineProvable input) : IsR1CSCirc (main input) := by
  obtain ⟨hpkX, hpkY, hdig, hr, hs⟩ := input_affine input hin
  -- a `witnessField` output is `var ⟨m⟩` whatever its expression, so one instance serves all
  have W0 : ∀ m : ℕ, Affine ((Circuit.witnessField (hintExpr 0)).output m) :=
    fun m => affine_witnessField_output _ m
  intro n
  simp only [main]
  bstep; refine ⟨IsR1CSCirc.witnessField _ _, ?_⟩
  bstep; refine ⟨IsR1CSCirc.witnessField _ _, ?_⟩
  bstep; refine ⟨IsR1CSCirc.witnessField _ _, ?_⟩
  bstep; refine ⟨isOnCurve_r1cs _ hpkX hpkY _, ?_⟩
  bstep; refine ⟨isOnCurve_r1cs _ hr (W0 _) _, ?_⟩
  bstep; refine ⟨isOnCurve_r1cs _ (W0 _) (W0 _) _, ?_⟩
  bstep; refine ⟨nonzero_r1cs _ hpkX _, ?_⟩
  bstep; refine ⟨nonzero_r1cs _ hr _, ?_⟩
  bstep; refine ⟨nonzero_r1cs _ (Affine.sub (Affine.const _) hs) _, ?_⟩
  bstep; refine ⟨IsR1CSCirc.witnessField _ _, ?_⟩
  bstep; refine ⟨IsR1CSCirc.witnessField _ _, ?_⟩
  bstep; refine ⟨IsR1CSCirc.witnessField _ _, ?_⟩
  bstep; refine ⟨IsR1CSCirc.witnessField _ _, ?_⟩
  bstep; refine ⟨IsR1CSCirc.witnessField _ _, ?_⟩
  bstep; refine ⟨IsR1CSCirc.witnessField _ _, ?_⟩
  bstep; refine ⟨IsR1CSCirc.witnessField _ _, ?_⟩
  bstep; refine ⟨IsR1CSCirc.witnessField _ _, ?_⟩
  bstep; refine ⟨originalTable_r1cs _ hpkX hpkY hr (W0 _) ?_ _, ?_⟩
  · intro i; fin_cases i <;> exact W0 _
  bstep; refine ⟨?_, ?_⟩
  · rw [Circuit.mapFinRange.operations_eq]
    exact operationsIsR1CS_flatten_ofFn _ fun i => bit3_r1cs _ _ _
  -- the bit sums `Σ 2^i·bitsᵢ` stay affine
  have hsum := fun (P : Var BitSum Fp → Prop) => finFoldl_invariant (m := 256) P
  bstep; refine ⟨recompose_r1cs _ _ ?_ hdig _, ?_⟩
  · refine (hsum (fun acc => Affine acc.e ∧ Affine acc.r ∧ Affine acc.t) _ _
      ⟨zero_affine, zero_affine, zero_affine⟩ ?_).1
    intro acc i h
    exact ⟨Affine.add h.1 (affine_const_mul (bits_affine _ i).1),
      Affine.add h.2.1 (affine_const_mul (bits_affine _ i).2.1),
      Affine.add h.2.2 (affine_const_mul (bits_affine _ i).2.2)⟩
  bstep; refine ⟨recompose_r1cs _ _ ?_ hr _, ?_⟩
  · refine (hsum (fun acc => Affine acc.e ∧ Affine acc.r ∧ Affine acc.t) _ _
      ⟨zero_affine, zero_affine, zero_affine⟩ ?_).2.1
    intro acc i h
    exact ⟨Affine.add h.1 (affine_const_mul (bits_affine _ i).1),
      Affine.add h.2.1 (affine_const_mul (bits_affine _ i).2.1),
      Affine.add h.2.2 (affine_const_mul (bits_affine _ i).2.2)⟩
  bstep; refine ⟨recompose_r1cs _ _ ?_ (Affine.sub (Affine.const _) hs) _, ?_⟩
  · refine (hsum (fun acc => Affine acc.e ∧ Affine acc.r ∧ Affine acc.t) _ _
      ⟨zero_affine, zero_affine, zero_affine⟩ ?_).2.2
    intro acc i h
    exact ⟨Affine.add h.1 (affine_const_mul (bits_affine _ i).1),
      Affine.add h.2.1 (affine_const_mul (bits_affine _ i).2.1),
      Affine.add h.2.2 (affine_const_mul (bits_affine _ i).2.2)⟩
  bstep; refine ⟨ltOrder_r1cs _ ?_ _, ?_⟩
  · intro k; dsimp only; rw [Fin.getElem_fin, Vector.getElem_map]; exact (bits_affine _ k).2.1
  bstep; refine ⟨ltOrder_r1cs _ ?_ _, ?_⟩
  · intro k; dsimp only; rw [Fin.getElem_fin, Vector.getElem_map]; exact (bits_affine _ k).2.2
  bstep; refine ⟨fixedBase_r1cs _ (W0 _) (W0 _) ?_ _, ?_⟩
  · intro k; dsimp only; rw [Fin.getElem_fin, Vector.getElem_map]; exact (bits_affine _ k).1
  bstep; refine ⟨offsets_r1cs _ (W0 _) (W0 _) hpkX hpkY hr (W0 _) (W0 _) (W0 _) _, ?_⟩
  bstep
  refine ⟨ladder_r1cs _ ⟨W0 _, W0 _⟩ ?_ ?_ ?_ ?_ ⟨?_, Affine.sub (Affine.const _) ?_⟩ _, IsR1CSCirc.pure _ _⟩
  · dsimp only; exact (offsets_output_affine _ _).1
  · dsimp only; exact (offsets_output_affine _ _).2
  · intro k; dsimp only; rw [Fin.getElem_fin, Vector.getElem_map]; exact (bits_affine _ k).2.1
  · intro k; dsimp only; rw [Fin.getElem_fin, Vector.getElem_map]; exact (bits_affine _ k).2.2
  · dsimp only; exact (fixedBase_output_affine _ _).1
  · exact (fixedBase_output_affine _ _).2

/-- Plan O2: the main circuit is single-row R1CS on affine inputs (its output is `unit`). -/
theorem isR1CS : Challenge.CostR1CS.isR1CS Solution.Projected.main :=
  fun input hin => ⟨main_r1cs input hin, affineOutput_unit _⟩

end Solution.Projected
