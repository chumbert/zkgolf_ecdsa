/-
# Soundness of the R1CS exporter (Step 2 of the Lean → Spartan bridge)

This module proves that the executable decomposition in `StandardECDSA.Export`
is faithful to the circuit's assertions:

* `linForm_sound`: if `linForm e = some f`, then `f.evalEnv env = e.eval env`.
* `r1csOf_sound`: if `r1csOf e = some (A, B, C)`, then
  `A(env) * B(env) - C(env) = e.eval env`.
* `rowOf_sound`: if `rowOf e = some r`, then `r.Holds env ↔ e.eval env = 0`.
* `exportRows_sound`: if `exportRows ops = some rows`, then every row holds in
  `env` iff `FlatOperation.ConstraintsHoldFlat env ops`.

## Residual trusted base

What is proved here: the *exporter* is correct — any assignment satisfying the
exported rows makes every assertion of the flat operation list evaluate to zero
(`exportRows_sound`), and each row is equivalent to its assertion
(`rowOf_sound`).  What remains trusted (not proved in Lean):

* the exporter actually calls `exportRows` on the circuit's operation list
  (by construction in `StandardECDSA.Check.exportMatrices`; the hypothesis
  `exportRows ops = some rows` is a closed computation discharged at runtime,
  never by `decide`/`rfl` in the kernel);
* `renderLF` text printing and the Rust parser/synthesizer reproduce
  `Row.Holds` with `z = witness` (small, covered by the Python checker and the
  Rust tests);
* Vega/Hyrax soundness (the Spartan backend).

The bridge from `ConstraintsHoldFlat` to `standardVerify` on wires 0–5 is
`exported_r1cs_sound` below.
-/

import StandardECDSA.Export
import StandardECDSA.Check

namespace StandardECDSA.Export

open StandardECDSA.Gadgets

variable {env : Environment Fp}

/-! ### Evaluation of sparse affine forms -/

theorem LF.evalEnv_of_terms_nil {f : LF} (h : f.1 = []) : f.evalEnv env = f.2 := by
  simp [LF.evalEnv, h]

theorem LF.evalEnv_scale (c : Fp) (f : LF) : (LF.scale c f).evalEnv env = c * f.evalEnv env := by
  simp only [LF.scale, LF.evalEnv, List.map_map, Function.comp_def, mul_assoc,
    List.sum_map_mul_left]
  ring

/-- The negated copy of a form evaluates to the negation. -/
theorem LF.evalEnv_neg_map {f : LF} :
    LF.evalEnv env (f.1.map fun p => (p.1, -p.2), -f.2) = -f.evalEnv env := by
  have h : (f.1.map fun p => (p.1, -p.2), -f.2) = LF.scale (-1) f := by
    simp [LF.scale, neg_one_mul]
  rw [h, LF.evalEnv_scale, neg_one_mul]

private theorem List.sum_map_neg_mul (l : List (Nat × Fp)) :
    (l.map fun p => (-p.2) * env.get p.1).sum = -(l.map fun p => p.2 * env.get p.1).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

private theorem List.sum_map_mul_comm (l : List (Nat × Fp)) (c : Fp) :
    (l.map fun p => (p.2 * c) * env.get p.1).sum = c * (l.map fun p => p.2 * env.get p.1).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

/-- Appending a negated form subtracts its evaluation. -/
theorem LF.evalEnv_append_neg {f g : LF} :
    LF.evalEnv env (f.1 ++ g.1.map fun p => (p.1, -p.2), f.2 - g.2) =
      f.evalEnv env - g.evalEnv env := by
  simp only [LF.evalEnv, List.map_append, List.sum_append, List.map_map, Function.comp_def]
  rw [List.sum_map_neg_mul]
  ring

/-! ### `linForm` is faithful -/

theorem linForm_sound {e : E} {f : LF} (h : linForm e = some f) :
    f.evalEnv env = e.eval env := by
  induction e generalizing f with
  | var v =>
      simp only [linForm, Option.some.injEq] at h
      subst h
      simp [LF.evalEnv, Expression.eval]
  | const c =>
      simp only [linForm, Option.some.injEq] at h
      subst h
      simp [LF.evalEnv, Expression.eval]
  | add a b iha ihb =>
      cases ha : linForm a
      case none =>
        cases hb : linForm b
        case none => simp [linForm, ha, hb] at h
        case some fb => simp [linForm, ha, hb] at h
      case some fa =>
        cases hb : linForm b
        case none => simp [linForm, ha, hb] at h
        case some fb =>
          simp [linForm, ha, hb] at h
          subst h
          have hfa := iha ha
          have hfb := ihb hb
          simp only [LF.evalEnv, List.map_append, List.sum_append, Expression.eval] at hfa hfb ⊢
          linear_combination hfa + hfb
  | mul a b iha ihb =>
      cases ha : linForm a
      case none => simp [linForm, ha] at h
      case some fa =>
        cases hb : linForm b
        case none => simp [linForm, ha, hb] at h
        case some fb =>
          simp [linForm, ha, hb] at h
          by_cases hfa : fa.1 = []
          · -- fa.1 = []: result is (fb.1.map (fa.2 * ·), fa.2 * fb.2)
            simp [hfa] at h
            obtain ⟨rfl, rfl⟩ := h
            have hfa2 : fa.2 = Expression.eval env a := by
              rw [← LF.evalEnv_of_terms_nil hfa, iha ha]
            have hfbe := ihb hb
            simp only [LF.evalEnv, List.map_map, Function.comp_def, mul_assoc,
              List.sum_map_mul_left, Expression.eval] at hfbe ⊢
            linear_combination fa.2 * hfbe + (Expression.eval env b) * hfa2
          · by_cases hfb : fb.1 = []
            · -- fb.1 = []: result is (fa.1.map (· * fb.2), fa.2 * fb.2)
              simp [hfa, hfb] at h
              obtain ⟨rfl, rfl⟩ := h
              have hfb2 : fb.2 = Expression.eval env b := by
                rw [← LF.evalEnv_of_terms_nil hfb, ihb hb]
              have hfae := iha ha
              simp only [LF.evalEnv, List.map_map, Function.comp_def, Expression.eval] at hfae ⊢
              rw [List.sum_map_mul_comm fa.1 fb.2]
              linear_combination fb.2 * hfae + (Expression.eval env a) * hfb2
            · simp [hfa, hfb] at h

/-! ### `r1csOf` is faithful -/

theorem r1csOf_sound {e : E} {A B C : LF} (h : r1csOf e = some (A, B, C)) :
    A.evalEnv env * B.evalEnv env - C.evalEnv env = e.eval env := by
  induction e generalizing A B C with
  | var v => simp [r1csOf] at h
  | const c => simp [r1csOf] at h
  | add a b iha ihb =>
      cases ha : r1csOf a
      case none =>
        cases hb : r1csOf b
        case none => simp [r1csOf, ha, hb] at h
        case some rb =>
          cases hla : linForm a
          case none => simp [r1csOf, ha, hb, hla] at h
          case some fa =>
            simp [r1csOf, ha, hb, hla] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            rw [LF.evalEnv_append_neg]
            have ihb' := ihb hb
            have hla' := linForm_sound (env := env) hla
            simp only [Expression.eval]
            linear_combination ihb' + hla'
      case some ra =>
        cases hb : r1csOf b
        case none =>
          cases hlb : linForm b
          case none => simp [r1csOf, ha, hb, hlb] at h
          case some fb =>
            simp [r1csOf, ha, hb, hlb] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            rw [LF.evalEnv_append_neg]
            have iha' := iha ha
            have hlb' := linForm_sound (env := env) hlb
            simp only [Expression.eval]
            linear_combination iha' + hlb'
        case some rb => simp [r1csOf, ha, hb] at h
  | mul a b iha ihb =>
      cases ha : linForm a
      case none =>
        cases hb : linForm b
        case none => simp [r1csOf, ha, hb] at h
        case some fb =>
          by_cases hfb : fb.1 = []
          · cases hra : r1csOf a
            case none => simp [r1csOf, ha, hb, hfb, hra] at h
            case some ra =>
              simp [r1csOf, ha, hb, hfb, hra] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              rw [LF.evalEnv_scale, LF.evalEnv_scale]
              have hfb2 : fb.2 = Expression.eval env b := by
                rw [← LF.evalEnv_of_terms_nil hfb, linForm_sound (env := env) hb]
              have iha' := iha hra
              simp only [Expression.eval]
              linear_combination fb.2 * iha' + (Expression.eval env a) * hfb2
          · simp [r1csOf, ha, hb, hfb] at h
      case some fa =>
        cases hb : linForm b
        case none =>
          by_cases hfa : fa.1 = []
          · cases hrb : r1csOf b
            case none => simp [r1csOf, ha, hb, hfa, hrb] at h
            case some rb =>
              simp [r1csOf, ha, hb, hfa, hrb] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              rw [LF.evalEnv_scale, LF.evalEnv_scale]
              have hfa2 : fa.2 = Expression.eval env a := by
                rw [← LF.evalEnv_of_terms_nil hfa, linForm_sound (env := env) ha]
              have ihb' := ihb hrb
              simp only [Expression.eval]
              linear_combination fa.2 * ihb' + (Expression.eval env b) * hfa2
          · simp [r1csOf, ha, hb, hfa] at h
        case some fb =>
          simp [r1csOf, ha, hb] at h
          obtain ⟨⟨_, _⟩, rfl, rfl, rfl⟩ := h
          have hfa' := linForm_sound (env := env) ha
          have hfb' := linForm_sound (env := env) hb
          have h0 : LF.evalEnv env (([], 0) : LF) = 0 := LF.evalEnv_of_terms_nil rfl
          simp only [h0, Expression.eval]
          rw [hfa', hfb']
          ring

/-! ### `rowOf` and `exportRows` -/

theorem rowOf_sound {e : E} {r : Row} (h : rowOf e = some r) :
    r.Holds env ↔ e.eval env = 0 := by
  simp only [rowOf] at h
  cases hr : r1csOf e
  case some r' =>
    simp only [hr, Option.some.injEq] at h
    subst h
    rw [Row.Holds, ← sub_eq_zero, r1csOf_sound hr]
  case none =>
    cases hl : linForm e
    case none => simp [hr, hl] at h
    case some f =>
      simp only [hr, hl, Option.map_some, Option.some.injEq] at h
      subst h
      simp only [Row.Holds]
      have h0 : LF.evalEnv env (([], 0) : LF) = 0 := LF.evalEnv_of_terms_nil rfl
      rw [h0, LF.evalEnv_neg_map, zero_mul]
      have hl' := linForm_sound (env := env) hl
      constructor
      · intro h
        rw [eq_comm, neg_eq_zero] at h
        rw [hl'] at h
        exact h
      · intro h
        rw [hl', h]
        simp

theorem exportRows_sound {ops : List (FlatOperation Fp)} {rows : List Row}
    (h : exportRows ops = some rows) :
    (∀ r ∈ rows, r.Holds env) ↔ FlatOperation.ConstraintsHoldFlat env ops := by
  induction ops generalizing rows with
  | nil =>
      simp only [exportRows, Option.some.injEq] at h
      subst h
      simp [FlatOperation.ConstraintsHoldFlat]
  | cons op ops ih =>
      cases op with
      | witness m w =>
          simp only [exportRows] at h
          simp only [FlatOperation.ConstraintsHoldFlat]
          exact ih h
      | assert e =>
          simp only [exportRows] at h
          cases hr : rowOf e <;> cases hrs : exportRows ops <;>
            simp [hr, hrs] at h
          -- h : r :: rs = rows
          subst h
          simp only [FlatOperation.ConstraintsHoldFlat]
          constructor
          · intro hall
            refine ⟨(rowOf_sound hr).mp (hall _ (by simp)), (ih hrs).mp ?_⟩
            intro r' hr'
            exact hall r' (by simp [hr'])
          · intro ⟨he, hrest⟩ r' hr'
            rw [List.mem_cons] at hr'
            rcases hr' with rfl | hr''
            · exact (rowOf_sound hr).mpr he
            · exact (ih hrs).mpr hrest r' hr''
      | lookup l => simp [exportRows] at h
      | interact i => simp [exportRows] at h

/-! ### Bridge to `standardVerify` (stretch) -/

/-- If `exportRows` succeeds on a flat operation list, the list contains no
interactions (and no lookups). -/
theorem interactions_nil_of_exportRows {l : List (FlatOperation Fp)} {rows : List Row}
    (h : exportRows l = some rows) : FlatOperation.interactions l = [] := by
  induction l generalizing rows with
  | nil =>
      simp only [exportRows, Option.some.injEq] at h
      subst h
      rfl
  | cons op l ih =>
      cases op with
      | witness m w =>
          simp only [exportRows] at h
          simp only [FlatOperation.interactions]
          exact ih h
      | assert e =>
          simp only [exportRows] at h
          cases hr : rowOf e <;> cases hrs : exportRows l <;>
            simp [hr, hrs] at h
          simp only [FlatOperation.interactions]
          exact ih hrs
      | lookup l' => simp [exportRows] at h
      | interact i => simp [exportRows] at h

/-- Satisfying the exported R1CS implies a valid standard ECDSA signature on
the input wires.

The hypothesis `h` is a closed computation (`exportRows` on the circuit's flat
operation list); it is discharged at runtime by the exporter (Step 3 asserts
`exportRows` returned `some`), never by `decide`/`rfl` in the kernel. -/
theorem exported_r1cs_sound (env : Environment Fp) {rows : List Row}
    (h : exportRows StandardECDSA.Check.operations.toFlat = some rows)
    (hsat : ∀ r ∈ rows, r.Holds env) :
    standardVerify (env.get 0) (env.get 1) (env.get 2) (env.get 3) (env.get 4) (env.get 5) := by
  have hflat : FlatOperation.ConstraintsHoldFlat env StandardECDSA.Check.operations.toFlat :=
    (exportRows_sound h).mp hsat
  have hch : StandardECDSA.Check.operations.ConstraintsHold env :=
    Circuit.constraintsHold_toFlat_iff.mp hflat
  have hint : StandardECDSA.Check.operations.interactions = [] := by
    rw [← Operations.interactions_toFlat]
    exact interactions_nil_of_exportRows h
  have hfg : StandardECDSA.Check.operations.FullGuarantees env := by
    intro i hi
    rw [hint] at hi
    simp at hi
  have hsound : ConstraintsHold.Soundness env StandardECDSA.Check.operations :=
    Circuit.can_replace_soundness hch hfg
  have hmain := StandardECDSA.main_soundness StandardECDSA.Check.inputVar env 6 hsound
  have e0 : Expression.eval env StandardECDSA.Check.inputVar.pkX = env.get 0 := by
    show Expression.eval env (Expression.var (F := Fp) ⟨0⟩) = env.get 0
    rw [StandardECDSA.eval_var]
  have e1 : Expression.eval env StandardECDSA.Check.inputVar.pkY = env.get 1 := by
    show Expression.eval env (Expression.var (F := Fp) ⟨1⟩) = env.get 1
    rw [StandardECDSA.eval_var]
  have e2 : Expression.eval env StandardECDSA.Check.inputVar.digestLo = env.get 2 := by
    show Expression.eval env (Expression.var (F := Fp) ⟨2⟩) = env.get 2
    rw [StandardECDSA.eval_var]
  have e3 : Expression.eval env StandardECDSA.Check.inputVar.digestHi = env.get 3 := by
    show Expression.eval env (Expression.var (F := Fp) ⟨3⟩) = env.get 3
    rw [StandardECDSA.eval_var]
  have e4 : Expression.eval env StandardECDSA.Check.inputVar.r = env.get 4 := by
    show Expression.eval env (Expression.var (F := Fp) ⟨4⟩) = env.get 4
    rw [StandardECDSA.eval_var]
  have e5 : Expression.eval env StandardECDSA.Check.inputVar.s = env.get 5 := by
    show Expression.eval env (Expression.var (F := Fp) ⟨5⟩) = env.get 5
    rw [StandardECDSA.eval_var]
  rw [e0, e1, e2, e3, e4, e5] at hmain
  exact hmain

end StandardECDSA.Export
