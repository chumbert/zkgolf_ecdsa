import Solution.Projected.Circuit
import Solution.Projected.Proof.FixedBase
import Solution.Projected.Proof.Ladder

/-!
# Fixed-hint causality of the witness generators (not the challenge's `computableWitness`)

`main`'s witness generators read the prover hint (`hintExpr k = hintGet "offset" …`) and earlier
variables. The challenge's `computableWitness` deliberately rules such generators out
(`Challenge/Utils/WitgenIR.lean:47-55`): its `AgreesBelow` compares only `get`, which forces every
witness to be a function of the input and earlier witnesses. This hint-based design therefore cannot
satisfy it (`Tests/ComputableWitnessOriginalFalse.lean`), and `Submission.lean` leaves it open.

What is proved here, under a distinct name, is the weaker contract that does hold: every witness
depends only on the variables below its own offset and on the hint, i.e. the original condition
with the extra premise `env.hint = env'.hint`.

Structure:
* `OAB m x` — `x` only reads variables below `m`; `CWo ops n` — hint-aware computable witnesses.
* `GW main` — call-site form for a gadget: `OAB n input → CWo ((main input).operations n) n`;
  proved for every gadget by unfolding its (small) `main` and closing each witness conjunct
  (`cwfin`), nested subcircuits via `flat_gfc`/`flat_fc`/`flat_fa`.
* Bundles (`offsets`, `fixedBase`, `ladder`): loops via `foldlRange.forAll`, accumulators by
  `foldlAcc_oab`; `main` by one `simp` and an explicit 24-way split.
-/

namespace Solution.Projected.Witness
open Solution.Projected Solution.Projected.Gadgets

/-- `x` only reads variables below `m`. -/
def OAB {β : TypeMap} [ProvableType β] (m : ℕ) (x : Var β Fp) : Prop :=
  ProverEnvironment.OnlyAccessedBelow m (F := Fp) (eval · x)

/-- Hint-aware computable witnesses of an operation list at offset `n`. -/
def CWo (ops : Operations Fp) (n : ℕ) : Prop :=
  ∀ env env' : ProverEnvironment Fp, env.hint = env'.hint → ops.ComputableWitnesses n env env'

/-- Gadget property in call-site form. -/
def GW {β : TypeMap} [ProvableType β] {α : Type} (main : Var β Fp → Circuit Fp α) : Prop :=
  ∀ (n : ℕ) (input : Var β Fp), OAB n input → CWo ((main input).operations n) n

theorem flat_gfc {β : TypeMap} [ProvableType β] {α : TypeMap} [ProvableType α]
    (circ : GeneralFormalCircuit Fp β α) (h : GW circ.main) (n : ℕ) (b : Var β Fp) (hb : OAB n b)
    (env env' : ProverEnvironment Fp) (hh : env.hint = env'.hint) (k : ℕ) (hk : k = n) :
    FlatOperation.forAll k { witness := fun m _ c => ProverEnvironment.AgreesBelow m env env' → c.eval env = c.eval env' } (circ.toSubcircuit n b).ops.toFlat := by
  subst k
  have hofl : (circ.toSubcircuit n b).ops.toFlat = ((circ.main b).operations n).toFlat := by
    show (NestedOperations.nested ⟨circ.name, ((circ.main b).operations n).toNested⟩).toFlat = _
    rw [Operations.toNested_toFlat]
  rw [hofl, Operations.forAll_toFlat_iff]
  exact h n b hb env env' hh

theorem flat_fc {β : TypeMap} [ProvableType β] {α : TypeMap} [ProvableType α]
    (circ : FormalCircuit Fp β α) (h : GW circ.main) (n : ℕ) (b : Var β Fp) (hb : OAB n b)
    (env env' : ProverEnvironment Fp) (hh : env.hint = env'.hint) (k : ℕ) (hk : k = n) :
    FlatOperation.forAll k { witness := fun m _ c => ProverEnvironment.AgreesBelow m env env' → c.eval env = c.eval env' } (circ.toSubcircuit n b).ops.toFlat := by
  subst k
  have hofl : (circ.toSubcircuit n b).ops.toFlat = ((circ.main b).operations n).toFlat := by
    show (NestedOperations.nested ⟨circ.name, ((circ.main b).operations n).toNested⟩).toFlat = _
    rw [Operations.toNested_toFlat]
  rw [hofl, Operations.forAll_toFlat_iff]
  exact h n b hb env env' hh

theorem flat_fa {β : TypeMap} [ProvableType β] 
    (circ : FormalAssertion Fp β) (h : GW circ.main) (n : ℕ) (b : Var β Fp) (hb : OAB n b)
    (env env' : ProverEnvironment Fp) (hh : env.hint = env'.hint) (k : ℕ) (hk : k = n) :
    FlatOperation.forAll k { witness := fun m _ c => ProverEnvironment.AgreesBelow m env env' → c.eval env = c.eval env' } (circ.toSubcircuit n b).ops.toFlat := by
  subst k
  have hofl : (circ.toSubcircuit n b).ops.toFlat = ((circ.main b).operations n).toFlat := by
    show (NestedOperations.nested ⟨circ.name, ((circ.main b).operations n).toNested⟩).toFlat = _
    rw [Operations.toNested_toFlat]
  rw [hofl, Operations.forAll_toFlat_iff]
  exact h n b hb env env' hh

theorem nonzero_output (b : Var field Fp) (n : ℕ) : nonzero.output b n = Expression.var ⟨n⟩ := rfl
theorem nonzero_localLength (b : Var field Fp) : nonzero.localLength b = 1 := rfl
theorem mulWire_output (b : Var MulWireInput Fp) (n : ℕ) : mulWire.output b n = Expression.var ⟨n⟩ := rfl
theorem mulWire_localLength (b : Var MulWireInput Fp) : mulWire.localLength b = 1 := rfl
theorem sel_output (b : Var SelInput Fp) (n : ℕ) : sel.output b n = Expression.var ⟨n⟩ := rfl
theorem sel_localLength (b : Var SelInput Fp) : sel.localLength b = 1 := rfl
theorem pointEq_localLength (b : Var PointEqInput Fp) : pointEq.localLength b = 6 := rfl
theorem assertBool_localLength (b : Var field Fp) : Gadgets.assertBool.localLength b = 0 := rfl

/-- Close one witness conjunct: every read agrees below the current offset. -/
macro "cwfin" hin:ident hh:ident : tactic => `(tactic| (
  intro hag
  have hI := $hin _ _ (ProverEnvironment.agreesBelow_of_le hag (by omega))
  simp only [circuit_norm, explicit_provable_type, Vector.ext_iff, Vector.getElem_map] at hI
  simp only [ProverEnvironment.AgreesBelow] at hag
  simp (disch := omega) only [hag, hI, $hh:ident]))

/-- Close a witness conjunct that only reads the hint. -/
macro "hintfin" hh:ident : tactic => `(tactic| (
  intro _
  simp only [hintExpr, Witgen.FExpr.eval, Witgen.U64Expr.eval, $hh:ident]))

/-- `OAB m x` for an input built from the gadget input and earlier variables. -/
macro "oab" hin:ident : tactic => `(tactic| (
  intro e₁ e₂ hag
  have hI := $hin e₁ e₂ (ProverEnvironment.agreesBelow_of_le hag (by omega))
  simp only [circuit_norm, explicit_provable_type, Vector.ext_iff, Vector.getElem_map] at hI
  try simp only [circuit_norm, explicit_provable_type] at ⊢
  simp only [ProverEnvironment.AgreesBelow] at hag
  simp (disch := omega) only [hag, hI, and_self]))

/-- The simp set that exposes a gadget's witness conditions. -/
macro "cwopen" main:ident : tactic => `(tactic|
  simp only [Operations.ComputableWitnesses, $main:ident, circuit_norm, Operations.forAllFlat,
    nonzero_output, nonzero_localLength, mulWire_output, mulWire_localLength, sel_output,
    sel_localLength, assertBool_localLength, pointEq_localLength])

theorem mulWire_gw : GW mulWire_main := by
  intro n input hin env env' hh
  cwopen mulWire_main
  cwfin hin hh

theorem nonzero_gw : GW nonzero_main := by
  intro n input hin env env' hh
  cwopen nonzero_main
  cwfin hin hh

theorem sel_gw : GW sel_main := by
  intro n input hin env env' hh
  cwopen sel_main
  cwfin hin hh

theorem quotRow_gw : GW quotRow_main := by
  intro n input hin env env' hh
  cwopen quotRow_main
  cwfin hin hh

theorem assertBool_gw : GW assertBool_main := by
  intro n input hin env env' hh
  cwopen assertBool_main

theorem isOnCurve_gw : GW isOnCurve_main := by
  intro n input hin env env' hh
  rcases input with ⟨px, py⟩
  cwopen isOnCurve_main
  refine ⟨flat_fc mulWire mulWire_gw _ _ ?_ env env' hh _ ?_,
    flat_fc mulWire mulWire_gw _ _ ?_ env env' hh _ ?_⟩
  all_goals first | omega | oab hin

theorem affAdd_gw : GW affAdd_main := by
  intro n input hin env env' hh
  rcases input with ⟨⟨px, py⟩, ⟨qx, qy⟩⟩
  cwopen affAdd_main
  refine ⟨flat_gfc nonzero nonzero_gw _ _ ?_ env env' hh _ ?_, ?_, ?_, ?_⟩
  all_goals first | omega | cwfin hin hh | oab hin

theorem affDouble_gw : GW affDouble_main := by
  intro n input hin env env' hh
  rcases input with ⟨px, py⟩
  cwopen affDouble_main
  refine ⟨flat_fc mulWire mulWire_gw _ _ ?_ env env' hh _ ?_, ?_, ?_, ?_⟩
  all_goals first | omega | cwfin hin hh | oab hin

theorem elm_gw : GW elm_main := by
  intro n input hin env env' hh
  rcases input with ⟨⟨ax, ay⟩, ⟨tx, ty⟩⟩
  cwopen elm_main
  refine ⟨flat_gfc nonzero nonzero_gw _ _ ?_ env env' hh _ ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | omega | cwfin hin hh | oab hin

theorem elmTo_gw : GW elmTo_main := by
  intro n input hin env env' hh
  rcases input with ⟨⟨ax, ay⟩, ⟨tx, ty⟩, ⟨sx, sy⟩⟩
  cwopen elmTo_main
  refine ⟨flat_gfc nonzero nonzero_gw _ _ ?_ env env' hh _ ?_, ?_, ?_, ?_⟩
  all_goals first | omega | cwfin hin hh | oab hin

theorem muxConst4_gw (i : Fin 128) : GW (muxConst4_main i) := by
  intro n input hin env env' hh
  rcases input with ⟨b0, b1⟩
  cwopen muxConst4_main
  refine flat_fc mulWire mulWire_gw _ _ ?_ env env' hh _ ?_
  all_goals first | omega | oab hin

theorem mux4_gw : GW mux4_main := by
  intro n input hin env env' hh
  rcases input with ⟨b0, b1, ⟨⟨p0x, p0y⟩, ⟨p1x, p1y⟩, ⟨p2x, p2y⟩, ⟨p3x, p3y⟩⟩⟩
  cwopen mux4_main
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals refine flat_fc sel sel_gw _ _ ?_ env env' hh _ ?_
  all_goals first | omega | oab hin

theorem pointEq_gw : GW pointEq_main := by
  intro n input hin env env' hh
  rcases input
  cwopen pointEq_main
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals refine flat_fc mulWire mulWire_gw _ _ ?_ env env' hh _ ?_
  all_goals first | omega | oab hin

theorem bit3_gw (i : ℕ) : GW (bit3_main i) := by
  intro n input hin env env' hh
  cwopen bit3_main
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | omega | hintfin hh | (refine flat_fa Gadgets.assertBool assertBool_gw _ _ ?_ env env' hh _ ?_)
  all_goals first | omega | oab hin

theorem originalTable_gw : GW originalTable_main := by
  intro n input hin env env' hh
  rcases input with ⟨⟨qx, qy⟩, ⟨rx, ry⟩, pre⟩
  cwopen originalTable_main
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (refine flat_fa pointEq pointEq_gw _ _ ?_ env env' hh _ ?_)
    | (refine flat_fc mulWire mulWire_gw _ _ ?_ env env' hh _ ?_)
  all_goals first | omega | (
    intro e₁ e₂ hag
    have hI := hin e₁ e₂ (ProverEnvironment.agreesBelow_of_le hag (by omega))
    simp only [circuit_norm, explicit_provable_type, Vector.ext_iff, Vector.getElem_map] at hI
    simp only [circuit_norm, explicit_provable_type, PointEqInput.of, addEPartsLinear, addEParts]
    simp only [ProverEnvironment.AgreesBelow] at hag
    simp (disch := omega) only [hag, hI, and_self])

theorem eval_foldl_add (env : Environment Fp) (l : List ℕ) (g : ℕ → Expression Fp) (a : Expression Fp) :
    Expression.eval env (l.foldl (fun s k => s + g k) a) =
      Expression.eval env a + (l.map fun k => Expression.eval env (g k)).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    simp only [circuit_norm]
    ring

theorem ltRow_oab (bits : Vector (Expression Fp) 256) (r : ℕ × ℕ) (m : ℕ)
    (hb : ∀ e₁ e₂ : ProverEnvironment Fp, ProverEnvironment.AgreesBelow m e₁ e₂ →
      ∀ k (hk : k < 256), Expression.eval e₁.toEnvironment bits[k] = Expression.eval e₂.toEnvironment bits[k]) :
    OAB m (ltRow bits r) := by
  intro e₁ e₂ hag
  have hk : ∀ k : ℕ, Expression.eval e₁.toEnvironment bits[k]! = Expression.eval e₂.toEnvironment bits[k]! := by
    intro k
    by_cases h : k < 256
    · rw [getElem!_pos bits k h]; exact hb e₁ e₂ hag k h
    · rw [getElem!_neg bits k h]; rfl
  simp only [ltRow, circuit_norm, explicit_provable_type, eval_foldl_add, hk]

theorem ltOrder_gw : GW ltOrder_main := by
  intro n input hin env env' hh
  rcases input with ⟨bits⟩
  simp only [Operations.ComputableWitnesses, ltOrder_main, Operations.forAllFlat, Circuit.forEach.forAll]
  intro i
  simp only [Circuit.forAll, circuit_norm, Vector.getElem_map]
  refine flat_gfc quotRow quotRow_gw _ _ ?_ env env' hh _ ?_
  · apply ltRow_oab
    intro e₁ e₂ hag k hk
    have hI := hin e₁ e₂ (ProverEnvironment.agreesBelow_of_le hag (by omega))
    simp only [circuit_norm, explicit_provable_type, Vector.ext_iff, Vector.getElem_map] at hI
    exact hI k hk
  · simp only [add_zero]

/-! ## Output / length lemmas -/

theorem affAdd_output (b : Var AffAddInput Fp) (n : ℕ) :
    affAdd.output b n = { x := .var ⟨n + 1 + 1⟩, y := .var ⟨n + 1 + 1 + 1⟩ } := rfl
theorem affAdd_localLength (b : Var AffAddInput Fp) : affAdd.localLength b = 4 := rfl
theorem affDouble_output (b : Var Point Fp) (n : ℕ) :
    affDouble.output b n = { x := .var ⟨n + 1 + 1⟩, y := .var ⟨n + 1 + 1 + 1⟩ } := rfl
theorem affDouble_localLength (b : Var Point Fp) : affDouble.localLength b = 4 := rfl

set_option maxHeartbeats 1000000 in
theorem offsets_gw : GW offsets_main := by
  intro n input hin env env' hh
  rcases input with ⟨⟨hx, hy⟩, ⟨qx, qy⟩, ⟨rx, ry⟩, ⟨qrx, qry⟩⟩
  simp only [Operations.ComputableWitnesses, offsets_main, circuit_norm, Operations.forAllFlat,
    affAdd_output, affAdd_localLength, affDouble_output, affDouble_localLength]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (refine flat_gfc affDouble affDouble_gw _ _ ?_ env env' hh _ ?_)
    | (refine flat_gfc affAdd affAdd_gw _ _ ?_ env env' hh _ ?_)
  all_goals first | omega | oab hin

theorem muxConst4_localLength (i : Fin 128) (b : Var MuxConst4Input Fp) : (muxConst4 i).localLength b = 1 := rfl

theorem OAB.mono {β : TypeMap} [ProvableType β] {a b : ℕ} {x : Var β Fp} (h : OAB a x) (hab : a ≤ b) :
    OAB b x := fun e₁ e₂ hag => h e₁ e₂ (ProverEnvironment.agreesBelow_of_le hag hab)

/-- A `Fin.foldl` whose every step lands in `P` ends in `P`. -/
theorem fin_foldl_last' {γ : Type} (P : γ → Prop) (init : γ) (h0 : P init) :
    ∀ (k : ℕ) (f : γ → Fin k → γ), (∀ a j, P (f a j)) → P (Fin.foldl k f init) := by
  intro k f hf
  cases k with
  | zero => simpa [Fin.foldl_zero] using h0
  | succ k => rw [Fin.foldl_succ_last]; exact hf _ _

/-- The loop accumulator at step `j` only reads variables below `n + j * L`. -/
theorem foldlAcc_oab {β : TypeMap} [ProvableType β] {m : ℕ} (n L : ℕ) (init : Var β Fp)
    (body : Var β Fp → Fin m → Circuit Fp (Var β Fp))
    (hlen : ∀ s i k, (body s i).localLength k = L) (hinit : OAB n init)
    (hout : ∀ s i k, OAB (k + L) ((body s i).output k)) (j : Fin m) :
    OAB (n + j * L) (Circuit.FoldlM.foldlAcc n (Vector.finRange m) body init j) := by
  unfold Circuit.FoldlM.foldlAcc
  apply fin_foldl_last' (fun x => OAB (n + j * L) x) init (hinit.mono (by omega))
  intro a i
  rw [hlen]
  apply (hout _ _ _).mono
  have : (i : ℕ) + 1 ≤ j := i.isLt
  have := Nat.mul_le_mul_right L this
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

theorem oab_varPt (m a b : ℕ) (ha : a < m) (hb : b < m) :
    OAB (β := Point) m { x := .var ⟨a⟩, y := .var ⟨b⟩ } := by
  intro e₁ e₂ hag
  simp only [circuit_norm, explicit_provable_type]
  exact ⟨hag a ha, hag b hb⟩

theorem oab_affAddInput {m : ℕ} {P Q : Var Point Fp} (hP : OAB m P) (hQ : OAB m Q) :
    OAB (β := AffAddInput) m { P := P, Q := Q } := by
  intro e₁ e₂ hag
  have h1 := hP e₁ e₂ hag
  have h2 := hQ e₁ e₂ hag
  simp only [circuit_norm, explicit_provable_type] at h1 h2 ⊢
  exact ⟨h1, h2⟩

theorem muxConst4_output (i : Fin 128) (b : Var MuxConst4Input Fp) (k : ℕ) :
    (muxConst4 i).output b k =
      { x := muxCoord (constTable i).p0.x (constTable i).p1.x (constTable i).p2.x (constTable i).p3.x b.b0 b.b1 (.var ⟨k⟩),
        y := muxCoord (constTable i).p0.y (constTable i).p1.y (constTable i).p2.y (constTable i).p3.y b.b0 b.b1 (.var ⟨k⟩) } :=
  rfl

theorem fixedBase_gw : GW fixedBase_main := by
  intro n input hin env env' hh
  rcases input with ⟨⟨hx, hy⟩, e⟩
  simp only [Operations.ComputableWitnesses, fixedBase_main, Operations.forAllFlat]
  rw [Circuit.bind_operations_eq, Operations.forAll_append]
  refine ⟨?_, ?_⟩
  · simp only [circuit_norm]
    refine flat_gfc affAdd affAdd_gw _ _ ?_ env env' hh _ rfl
    intro e₁ e₂ hag
    have hI := hin e₁ e₂ hag
    simp only [circuit_norm, explicit_provable_type, Vector.ext_iff, Vector.getElem_map] at hI
    simp only [circuit_norm, explicit_provable_type, negShiftVar]
    simp only [hI, and_self]
  · rw [show ((subcircuitWithAssertion affAdd { P := { x := hx, y := hy }, Q := negShiftVar }).operations n).localLength + n
        = n + (subcircuitWithAssertion affAdd { P := { x := hx, y := hy }, Q := negShiftVar }).localLength n from
        Nat.add_comm _ _]
    rw [Circuit.foldlRange.forAll]
    intro i
    simp only [Circuit.forAll, Circuit.bind_operations_eq, Operations.forAll_append]
    simp only [circuit_norm, affAdd_localLength, muxConst4_localLength]
    have hE : ∀ e₁ e₂ : ProverEnvironment Fp, ProverEnvironment.AgreesBelow n e₁ e₂ →
        ∀ k (hk : k < 256), Expression.eval e₁.toEnvironment e[k] = Expression.eval e₂.toEnvironment e[k] := by
      intro e₁ e₂ hag k hk
      have hI := hin e₁ e₂ hag
      simp only [circuit_norm, explicit_provable_type, Vector.ext_iff, Vector.getElem_map] at hI
      exact hI.2 k hk
    refine ⟨flat_fc (muxConst4 i) (muxConst4_gw i) _ _ ?_ env env' hh _ rfl,
      flat_gfc affAdd affAdd_gw _ _ ?_ env env' hh _ (by omega)⟩
    · intro e₁ e₂ hag
      have h0 := hE e₁ e₂ (ProverEnvironment.agreesBelow_of_le hag (by omega))
      simp only [circuit_norm, explicit_provable_type]
      exact ⟨h0 _ (by omega), h0 _ (by omega)⟩
    · refine oab_affAddInput ((foldlAcc_oab (n + 4) 5 _ _ ?_ ?_ ?_ i).mono (by omega)) ?_
      · intro s j k; rfl
      · rw [affAdd_output]; exact oab_varPt _ _ _ (by omega) (by omega)
      · intro s j k
        show OAB _ (affAdd.output _ (k + 1))
        rw [affAdd_output]; exact oab_varPt _ _ _ (by omega) (by omega)
      · rw [muxConst4_output]
        intro e₁ e₂ hag
        have h0 := hE e₁ e₂ (ProverEnvironment.agreesBelow_of_le hag (by omega))
        simp only [ProverEnvironment.AgreesBelow] at hag
        simp only [circuit_norm, explicit_provable_type, muxCoord]
        simp (disch := omega) only [hag, h0, and_self]

theorem mux4_output (b : Var Mux4Input Fp) (n : ℕ) :
    mux4.output b n = { x := .var ⟨n + 2⟩, y := .var ⟨n + 5⟩ } := rfl
theorem mux4_localLength (b : Var Mux4Input Fp) : mux4.localLength b = 6 := rfl
theorem elm_output (b : Var ElmInput Fp) (n : ℕ) :
    elm.output b n = { x := .var ⟨n + 4⟩, y := .var ⟨n + 5⟩ } := rfl
theorem elm_localLength (b : Var ElmInput Fp) : elm.localLength b = 6 := rfl
theorem elmTo_localLength (b : Var ElmToInput Fp) : elmTo.localLength b = 4 := rfl

theorem ops_localLength {α : Type} (c : Circuit Fp α) (n : ℕ) :
    (c.operations n).localLength = c.localLength n := rfl

theorem oab_elmInput {m : ℕ} {A T : Var Point Fp} (hA : OAB m A) (hT : OAB m T) :
    OAB (β := ElmInput) m { A := A, T := T } := by
  intro e₁ e₂ hag
  have h1 := hA e₁ e₂ hag
  have h2 := hT e₁ e₂ hag
  simp only [circuit_norm, explicit_provable_type] at h1 h2 ⊢
  exact ⟨h1, h2⟩

/-- The four calls after the ladder loop, for any accumulator `A` that reads below `k₂`. -/
theorem ladder_tail_cw (input : Var LadderInput Fp) (n₀ k₁ k₂ : ℕ) (A : Var Point Fp)
    (hin : OAB n₀ input) (hle : n₀ ≤ k₂) (hk : k₁ = k₂) (hA : OAB k₂ A)
    (env env' : ProverEnvironment Fp) (hh : env.hint = env'.hint) :
    Operations.forAll k₁
      { witness := fun n _ compute => ProverEnvironment.AgreesBelow n env env' → compute.eval env = compute.eval env',
        subcircuit := fun n _ s =>
          FlatOperation.forAll n
            { witness := fun n _ compute =>
                ProverEnvironment.AgreesBelow n env env' → compute.eval env = compute.eval env' }
            s.ops.toFlat }
      ((do
          let t_254 ← Gadgets.mux4 { b0 := input.r[1], b1 := input.t[1], table := input.plus }
          let acc255 ← Gadgets.elm { A := A, T := t_254 }
          let t_255 ← Gadgets.mux4 { b0 := input.r[0], b1 := input.t[0], table := input.minus }
          Gadgets.elmTo { A := acc255, T := t_255, target := input.target } : Circuit Fp Unit).operations k₂) := by
  subst hk
  have hin' : OAB k₁ input := hin.mono hle
  rcases input with ⟨⟨hx, hy⟩, ⟨⟨a0x, a0y⟩, ⟨a1x, a1y⟩, ⟨a2x, a2y⟩, ⟨a3x, a3y⟩⟩,
    ⟨⟨b0x, b0y⟩, ⟨b1x, b1y⟩, ⟨b2x, b2y⟩, ⟨b3x, b3y⟩⟩, r, t, ⟨sx, sy⟩⟩
  simp only [circuit_norm, mux4_output, mux4_localLength, elm_output, elm_localLength,
    elmTo_localLength]
  refine ⟨flat_fc mux4 mux4_gw _ _ ?_ env env' hh _ ?_, flat_gfc elm elm_gw _ _ ?_ env env' hh _ ?_,
    flat_fc mux4 mux4_gw _ _ ?_ env env' hh _ ?_, flat_gfc elmTo elmTo_gw _ _ ?_ env env' hh _ ?_⟩
  all_goals first | omega | skip
  · oab hin'
  · exact oab_elmInput (hA.mono (by omega)) (oab_varPt _ _ _ (by omega) (by omega))
  · oab hin'
  · intro e₁ e₂ hag
    have hI := hin' e₁ e₂ (ProverEnvironment.agreesBelow_of_le hag (by omega))
    simp only [circuit_norm, explicit_provable_type, Vector.ext_iff, Vector.getElem_map] at hI
    simp only [circuit_norm, explicit_provable_type]
    simp only [ProverEnvironment.AgreesBelow] at hag
    simp (disch := omega) only [hag, hI, and_self]

theorem ladder_gw : GW ladder_main := by
  intro n input hin env env' hh
  simp only [Operations.ComputableWitnesses, ladder_main, Operations.forAllFlat]
  rw [Circuit.bind_operations_eq, Operations.forAll_append]
  refine ⟨?_, ladder_tail_cw input n _ _ _ hin (by omega) (Nat.add_comm _ _) ?_ env env' hh⟩
  · rw [Circuit.foldlRange.forAll]
    intro i
    simp only [Circuit.forAll, Circuit.bind_operations_eq, Operations.forAll_append]
    have hin0 := hin
    rcases input with ⟨⟨hx, hy⟩, ⟨⟨a0x, a0y⟩, ⟨a1x, a1y⟩, ⟨a2x, a2y⟩, ⟨a3x, a3y⟩⟩,
      ⟨⟨b0x, b0y⟩, ⟨b1x, b1y⟩, ⟨b2x, b2y⟩, ⟨b3x, b3y⟩⟩, r, t, ⟨sx, sy⟩⟩
    simp only [circuit_norm, mux4_output, mux4_localLength, elm_output, elm_localLength]
    refine ⟨flat_fc mux4 mux4_gw _ _ ?_ env env' hh _ ?_, flat_gfc elm elm_gw _ _ ?_ env env' hh _ ?_,
      flat_fc mux4 mux4_gw _ _ ?_ env env' hh _ ?_, flat_gfc elm elm_gw _ _ ?_ env env' hh _ ?_⟩
    all_goals first | omega | skip
    · oab hin
    · refine oab_elmInput ((foldlAcc_oab n 24 _ _ ?_ ?_ ?_ i).mono (by omega))
        (oab_varPt _ _ _ (by omega) (by omega))
      · intro s j k; rfl
      · intro e₁ e₂ hag
        have hI := hin e₁ e₂ hag
        simp only [circuit_norm, explicit_provable_type] at hI ⊢
        exact ⟨hI.1.1, by rw [hI.1.2]⟩
      · intro s j k
        exact oab_varPt _ _ _ (by omega) (by omega)
    · oab hin
    · exact oab_elmInput (oab_varPt _ _ _ (by omega) (by omega)) (oab_varPt _ _ _ (by omega) (by omega))
  · rw [Circuit.foldlRange.output_eq, ops_localLength, Circuit.foldlRange.localLength_eq]
    apply fin_foldl_last'
    · intro e₁ e₂ hag
      have hI := hin e₁ e₂ (ProverEnvironment.agreesBelow_of_le hag (by omega))
      rcases input with ⟨⟨hx, hy⟩, _, _, _, _, _⟩
      simp only [circuit_norm, explicit_provable_type] at hI ⊢
      exact ⟨hI.1.1, by rw [hI.1.2]⟩
    · intro a j
      have hj := j.isLt
      simp only [circuit_norm, mux4_output, mux4_localLength, elm_output, elm_localLength,
        show (0 : ℕ) < 127 from by decide, dite_true]
      exact oab_varPt _ _ _ (by omega) (by omega)

theorem isOnCurve_localLength (b : Var Point Fp) : isOnCurve.localLength b = 2 := rfl
theorem bit3_localLength (i : ℕ) (b : Var unit Fp) : (bit3 i).localLength b = 3 := rfl
theorem bit3_output (i : ℕ) (b : Var unit Fp) (n : ℕ) :
    (bit3 i).output b n = { e := .var ⟨n⟩, r := .var ⟨n + 1⟩, t := .var ⟨n + 2⟩ } := rfl

theorem originalTable_localLength (b : Var OriginalTableInput Fp) : originalTable.localLength b = 29 := rfl
theorem ltOrder_localLength (b : Var LtOrderInput Fp) : ltOrder.localLength b = 34 := rfl
theorem fixedBase_localLength (b : Var FixedBaseInput Fp) : fixedBase.localLength b = 644 := rfl
theorem offsets_localLength (b : Var OffsetsInput Fp) : offsets.localLength b = 32 := rfl

theorem mfr_raw_len {m : ℕ} [NeZero m] {β : Type} {body : Fin m → Circuit Fp β}
    {cst : Circuit.ConstantLength body} (k : ℕ) :
    Operations.localLength (Circuit.mapFinRange m body cst k).2 = m * (body 0).localLength :=
  Circuit.mapFinRange.localLength_eq

theorem mfr_forAll_raw {m : ℕ} [NeZero m] {β : Type} {body : Fin m → Circuit Fp β}
    {cst : Circuit.ConstantLength body} (k k' : ℕ) (hk : k = k') (prop : Condition Fp) :
    Operations.forAll k prop (Circuit.mapFinRange m body cst k').2 ↔
      ∀ i : Fin m, (body i).forAll (k' + i * (body 0).localLength) prop := by
  subst hk; exact Circuit.mapFinRange.forAll

attribute [local irreducible] fixedBase_main in
theorem fixedBase_out_oab (b : Var FixedBaseInput Fp) (k : ℕ) :
    OAB (k + 644) (fixedBase.output b k) := by
  rw [show fixedBase.output = fixedBase_elaborated.output from rfl]
  simp only [circuit_norm]
  apply fin_foldl_last' (fun x => OAB (k + 644) x) _ (oab_varPt _ _ _ (by omega) (by omega))
  intro a i
  have hi := i.isLt
  exact oab_varPt _ _ _ (by omega) (by omega)

attribute [local irreducible] offsets_main in
theorem offsets_out_oab (b : Var OffsetsInput Fp) (k : ℕ) :
    OAB (k + 32) (offsets.output b k) := by
  rw [show offsets.output = offsets_elaborated.output from rfl]
  intro e₁ e₂ hag
  simp only [circuit_norm, explicit_provable_type]
  simp only [ProverEnvironment.AgreesBelow] at hag
  simp (disch := omega) only [hag, and_self]

theorem oab_ladderInput {m : ℕ} (hp : Var Point Fp) (O : Var OffsetTables Fp)
    (rv tv : Vector (Expression Fp) 256) (T : Var Point Fp)
    (hh : OAB m hp) (hO : OAB m O)
    (hr : ∀ e₁ e₂ : ProverEnvironment Fp, ProverEnvironment.AgreesBelow m e₁ e₂ →
      ∀ i (hi : i < 256), Expression.eval e₁.toEnvironment rv[i] = Expression.eval e₂.toEnvironment rv[i])
    (ht : ∀ e₁ e₂ : ProverEnvironment Fp, ProverEnvironment.AgreesBelow m e₁ e₂ →
      ∀ i (hi : i < 256), Expression.eval e₁.toEnvironment tv[i] = Expression.eval e₂.toEnvironment tv[i])
    (hT : OAB m T) :
    OAB (β := LadderInput) m ((⟨hp, O.plus, O.minus, rv, tv, ⟨T.x, Expression.const 0 - T.y⟩⟩ :
      LadderInput (Expression Fp))) := by
  intro e₁ e₂ hag
  have h1 := hh e₁ e₂ hag
  have h2 := hO e₁ e₂ hag
  have h3 := hT e₁ e₂ hag
  have h4 := hr e₁ e₂ hag
  have h5 := ht e₁ e₂ hag
  rcases hp with ⟨hx, hy⟩
  rcases T with ⟨tx, ty⟩
  rcases O with ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩, ⟨a4, a5⟩, ⟨a6, a7⟩⟩, ⟨⟨b0, b1⟩, ⟨b2, b3⟩, ⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  simp only [circuit_norm, explicit_provable_type] at h1 h2 h3 ⊢
  simp only [Vector.ext_iff, Vector.getElem_map]
  simp only [h1, h2, h3, and_self, true_and]
  exact ⟨h4, h5, trivial⟩

set_option maxHeartbeats 10000000 in
attribute [local irreducible] fixedBase_main offsets_main ladder_main in
theorem main_cw (input : Var Input Fp) (n : ℕ) (hin : OAB n input) :
    CWo ((main input).operations n) n := by
  intro env env' hh
  rcases input with ⟨pkX, pkY, digest, r, s⟩
  simp only [Operations.ComputableWitnesses, main, Operations.forAllFlat, circuit_norm,
    nonzero_output, nonzero_localLength, isOnCurve_localLength, bit3_localLength, bit3_output,
    originalTable_localLength, ltOrder_localLength, fixedBase_localLength, offsets_localLength,
    mfr_raw_len]
  refine ⟨(by hintfin hh), (by hintfin hh), (by hintfin hh),
    flat_fa isOnCurve isOnCurve_gw _ _ ?_ env env' hh _ ?_,
    flat_fa isOnCurve isOnCurve_gw _ _ ?_ env env' hh _ ?_,
    flat_fa isOnCurve isOnCurve_gw _ _ ?_ env env' hh _ ?_,
    flat_gfc nonzero nonzero_gw _ _ ?_ env env' hh _ ?_,
    flat_gfc nonzero nonzero_gw _ _ ?_ env env' hh _ ?_,
    flat_gfc nonzero nonzero_gw _ _ ?_ env env' hh _ ?_,
    (by hintfin hh), (by hintfin hh), (by hintfin hh), (by hintfin hh), (by hintfin hh), (by hintfin hh), (by hintfin hh), (by hintfin hh),
    flat_fa originalTable originalTable_gw _ _ ?_ env env' hh _ ?_,
    ?_,
    flat_fa ltOrder ltOrder_gw _ _ ?_ env env' hh _ ?_,
    flat_fa ltOrder ltOrder_gw _ _ ?_ env env' hh _ ?_,
    ?_, ?_, ?_⟩
  all_goals first | omega | skip
  · oab hin
  · oab hin
  · oab hin
  · oab hin
  · oab hin
  · oab hin
  · oab hin
  · rw [mfr_forAll_raw _ _ (by omega)]
    intro i
    simp only [Circuit.forAll, circuit_norm]
    exact flat_gfc (bit3 i) (bit3_gw i) _ _ (fun _ _ _ => rfl) env env' hh _ (by simp [bit3_localLength])
  · intro e₁ e₂ hag
    simp only [ProverEnvironment.AgreesBelow] at hag
    rw [mfr_raw_len] at hag
    simp only [circuit_norm, bit3_localLength] at hag
    simp only [circuit_norm, explicit_provable_type, Vector.ext_iff, Vector.getElem_map,
      Vector.getElem_mapFinRange]
    intro i hi
    exact hag _ (by omega)
  · rw [mfr_raw_len]; simp only [circuit_norm, bit3_localLength]; omega
  · intro e₁ e₂ hag
    simp only [ProverEnvironment.AgreesBelow] at hag
    rw [mfr_raw_len] at hag
    simp only [circuit_norm, bit3_localLength] at hag
    simp only [circuit_norm, explicit_provable_type, Vector.ext_iff, Vector.getElem_map,
      Vector.getElem_mapFinRange]
    intro i hi
    exact hag _ (by omega)
  · rw [mfr_raw_len]; simp only [circuit_norm, bit3_localLength]; omega
  · have hfb : GW fixedBase.main := fixedBase_gw
    refine flat_gfc fixedBase hfb _ _ ?_ env env' hh _ ?_
    · intro e₁ e₂ hag
      simp only [ProverEnvironment.AgreesBelow] at hag
      rw [mfr_raw_len] at hag
      simp only [circuit_norm, bit3_localLength] at hag
      simp only [circuit_norm, explicit_provable_type, Vector.ext_iff, Vector.getElem_map,
        Vector.getElem_mapFinRange]
      refine ⟨⟨hag _ (by omega), hag _ (by omega)⟩, ?_⟩
      intro i hi
      exact hag _ (by omega)
    · rw [mfr_raw_len]; simp only [circuit_norm, bit3_localLength]; omega
  · have hof : GW offsets.main := offsets_gw
    refine flat_gfc offsets hof _ _ ?_ env env' hh _ ?_
    · oab hin
    · rw [mfr_raw_len]; simp only [circuit_norm, bit3_localLength]; omega
  · have hla : GW ladder.main := ladder_gw
    refine flat_gfc ladder hla _ _ ?_ env env' hh _ ?_
    · have hvec : ∀ (f : Var Bit3 Fp → Expression Fp), (∀ b : Var Bit3 Fp, f b = b.r ∨ f b = b.t) → True :=
        fun _ _ => trivial
      refine oab_ladderInput _ _ _ _ _ (oab_varPt _ _ _ (by omega) (by omega))
        ((offsets_out_oab _ _).mono ?_) ?_ ?_ ((fixedBase_out_oab _ _).mono ?_)
      all_goals first
        | (rw [mfr_raw_len]; simp only [circuit_norm, bit3_localLength]; omega)
        | (intro e₁ e₂ hag i hi
           simp only [ProverEnvironment.AgreesBelow] at hag
           rw [mfr_raw_len] at hag
           simp only [circuit_norm, bit3_localLength] at hag
           simp only [Vector.getElem_map, Vector.getElem_mapFinRange, circuit_norm]
           exact hag _ (by omega))
    · rw [mfr_raw_len]; simp only [circuit_norm, bit3_localLength]; omega

end Solution.Projected.Witness

namespace Solution.Projected

/-- Fixed-hint causality: every witness of `main` depends only on earlier variables and the hint.
This is NOT the challenge's `computableWitness`, which also forbids depending on the hint. -/
theorem computableWitness_fixedHint : ∀ n (input : Var Input Fp),
    ProverEnvironment.OnlyAccessedBelow n (fun env : ProverEnvironment Fp => eval env input) →
    ∀ env env' : ProverEnvironment Fp, env.hint = env'.hint →
      ((main input).operations n).ComputableWitnesses n env env' :=
  fun n input hin env env' hh => Witness.main_cw input n hin env env' hh

end Solution.Projected
