import Solution.Projected.Gadgets
import Solution.Projected.Proof.Util
import Solution.Projected.Proof.Gadget1
import Solution.Projected.Proof.Gadget3
import Solution.Projected.Proof.Gadget4
import Challenge.Utils.CostR1CS
import Challenge.Utils.WitgenIR

/-!
# G7: Cost, R1CS, and witness-IR lemmas for `pointEq` and `originalTable`
-/

namespace Solution.Projected.Proof

open Challenge.CostR1CS
open Challenge.CostR1CS.Lemmas
open Challenge.WitgenIR
open Solution.Projected.Gadgets

/-! ## Helpers -/

/-- Adding an affine form keeps an R1CS row. -/
theorem row_add {e c : Expression Fp} (he : isR1CSRow e) (hc : Affine c) : isR1CSRow (e + c) := by
  unfold isR1CSRow at he ⊢
  rw [r1csProducts_add, r1csProducts_of_affine hc]
  cases h : r1csProducts e with
  | none => rw [h] at he; exact he.elim
  | some k => rw [h] at he; simpa using he

theorem affine_const_mul {c : Fp} {a : Expression Fp} (ha : Affine a) :
    Affine (Expression.const c * a) := by
  simp only [Affine, degree_mul, degree_const, Nat.zero_add]; exact ha

theorem affine_mul_const {c : Fp} {a : Expression Fp} (ha : Affine a) :
    Affine (a * Expression.const c) := by
  simp only [Affine, degree_mul, degree_const, Nat.add_zero]; exact ha

theorem degree_one : degree (1 : Expression Fp) = 0 := rfl

theorem affine_one : Affine (1 : Expression Fp) := Affine.const _

/-- The six affine pieces of `addEParts` are affine when the products are. -/
theorem addEParts_affine {a b : Fp} {t0 t1 t3p t4p t5p : Expression Fp}
    (h0 : Affine t0) (h1 : Affine t1) (h3 : Affine t3p) (h4 : Affine t4p) (h5 : Affine t5p) :
    let p := addEParts (Expression.const a) (Expression.const b) t0 t1 t3p t4p t5p
    Affine p.t3 ∧ Affine p.t5 ∧ Affine p.X3b ∧ Affine p.Z3c ∧ Affine p.t1b ∧ Affine p.t4b := by
  intro p
  have ha : Affine (Expression.const a) := Affine.const _
  have hb : Affine (Expression.const b) := Affine.const _
  have ht4 : Affine (t4p - (t0 + 1)) := Affine.sub h4 (Affine.add h0 affine_one)
  have hk : degree (Expression.const b + Expression.const b + Expression.const b) = 0 := rfl
  have hZ3b : Affine ((Expression.const b + Expression.const b + Expression.const b) * 1 +
      Expression.const a * (t4p - (t0 + 1))) :=
    Affine.add (by simp [Affine, degree_mul, degree_add, degree_one])
      (affine_const_mul ht4)
  refine ⟨Affine.sub h3 (Affine.add h0 h1), Affine.sub h5 (Affine.add h1 affine_one),
    Affine.sub h1 hZ3b, Affine.add h1 hZ3b, ?_, ?_⟩
  · exact Affine.add (Affine.add (Affine.add h0 h0) h0)
      (by simp [Affine, degree_mul, degree_one])
  · refine Affine.add ?_ (affine_const_mul (Affine.sub h0 (by simp [Affine, degree_mul, degree_one])))
    simp only [Affine, degree_mul, hk, Nat.zero_add]; exact ht4

/-! ## pointEq cost, R1CS, witness-IR -/

/-- `pointEq` allocates 6 witnesses and asserts 8 constraints (6 mulWire + 2 asserts). -/
theorem pointEq_cost (input : Var PointEqInput Fp) :
    CostIs (Gadgets.pointEq input) ⟨6, 8⟩ := by
  apply CostIs.assertion
  intro n
  show operationCount ((pointEq.main input).operations n) = ⟨6, 8⟩
  have : pointEq.main = pointEq_main := rfl
  rw [this]
  rfl

/-- `pointEq` is R1CS when its inputs are affine. -/
theorem pointEq_r1cs (input : Var PointEqInput Fp)
    (h_t3 : Affine input.t3) (h_t5 : Affine input.t5) (h_X3b : Affine input.X3b)
    (h_Z3c : Affine input.Z3c) (h_t1b : Affine input.t1b) (h_t4b : Affine input.t4b)
    (h_px : Affine input.px) (h_py : Affine input.py) :
    IsR1CSCirc (Gadgets.pointEq input) := by
  apply IsR1CSCirc.assertion
  intro n
  have : pointEq.main = pointEq_main := rfl
  rw [this]
  simp only [pointEq_main]
  apply IsR1CSCirc.bind_out
  · exact mulWire_r1cs _ h_t5 h_Z3c
  · intro n1
    have hz1 := mulWire_output_affine { a := input.t5, b := input.Z3c } n1
    apply IsR1CSCirc.bind_out
    · exact mulWire_r1cs _ h_t3 h_t1b
    · intro n2
      have hz2 := mulWire_output_affine { a := input.t3, b := input.t1b } n2
      have hz := Affine.add hz1 hz2
      apply IsR1CSCirc.bind_out
      · exact mulWire_r1cs _ h_t5 h_t4b
      · intro n3
        apply IsR1CSCirc.bind_out
        · exact mulWire_r1cs _ hz h_px
        · intro n4
          apply IsR1CSCirc.bind
          · exact IsR1CSCirc.assertZero (row_sub (row_sub (row_prod h_t3 h_X3b)
              (mulWire_output_affine _ n3)) (mulWire_output_affine _ n4))
          · intro _
            apply IsR1CSCirc.bind_out
            · exact mulWire_r1cs _ h_t1b h_t4b
            · intro n5
              apply IsR1CSCirc.bind_out
              · exact mulWire_r1cs _ hz h_py
              · intro n6
                exact IsR1CSCirc.assertZero (row_sub (row_add (row_prod h_X3b h_Z3c)
                  (mulWire_output_affine _ n5)) (mulWire_output_affine _ n6))

/-- `pointEq` uses only witness-IR. -/
theorem pointEq_ir (input : Var PointEqInput Fp) :
    UsesIRCirc (Gadgets.pointEq input) := by
  apply UsesIRCirc.assertion
  intro n
  have : pointEq.main = pointEq_main := rfl
  rw [this]
  simp only [pointEq_main]
  apply UsesIRCirc.bind; · exact mulWire_ir _
  intro _; apply UsesIRCirc.bind; · exact mulWire_ir _
  intro _; apply UsesIRCirc.bind; · exact mulWire_ir _
  intro _; apply UsesIRCirc.bind; · exact mulWire_ir _
  intro _; apply UsesIRCirc.bind; · exact UsesIRCirc.assertZero _
  intro _; apply UsesIRCirc.bind; · exact mulWire_ir _
  intro _; apply UsesIRCirc.bind; · exact mulWire_ir _
  intro _; exact UsesIRCirc.assertZero _

/-! ## originalTable cost, R1CS, witness-IR -/

theorem affine_deg0_mul {a b : Expression Fp} (ha : degree a = 0) (hb : Affine b) : Affine (a * b) := by
  simp only [Affine, degree_mul, ha, Nat.zero_add]; exact hb

theorem affine_mul_deg0 {a b : Expression Fp} (ha : Affine a) (hb : degree b = 0) : Affine (a * b) := by
  simp only [Affine, degree_mul, hb, Nat.add_zero]; exact ha

/-- Pieces of `addEPartsLinear` with the first point constant. -/
theorem addEPartsLinear_affine_left (c d : Fp) {X2 Y2 : Expression Fp} (hX : Affine X2) (hY : Affine Y2) :
    let p := addEPartsLinear (Expression.const c) (Expression.const d) X2 Y2
    Affine p.t3 ∧ Affine p.t5 ∧ Affine p.X3b ∧ Affine p.Z3c ∧ Affine p.t1b ∧ Affine p.t4b :=
  addEParts_affine (affine_deg0_mul rfl hX) (affine_deg0_mul rfl hY)
    (affine_deg0_mul rfl (Affine.add hX hY)) (affine_deg0_mul rfl (Affine.add hX affine_one))
    (affine_deg0_mul rfl (Affine.add hY affine_one))

/-- Pieces of `addEPartsLinear` with the second point constant. -/
theorem addEPartsLinear_affine_right {X1 Y1 : Expression Fp} (c d : Fp) (hX : Affine X1) (hY : Affine Y1) :
    let p := addEPartsLinear X1 Y1 (Expression.const c) (Expression.const d)
    Affine p.t3 ∧ Affine p.t5 ∧ Affine p.X3b ∧ Affine p.Z3c ∧ Affine p.t1b ∧ Affine p.t4b :=
  addEParts_affine (affine_mul_deg0 hX rfl) (affine_mul_deg0 hY rfl)
    (affine_mul_deg0 (Affine.add hX hY) rfl) (affine_mul_deg0 (Affine.add hX affine_one) rfl)
    (affine_mul_deg0 (Affine.add hY affine_one) rfl)

/-- `originalTable` allocates 29 witnesses and asserts 37 constraints
    (4 × pointEq (6/8) + 5 × mulWire (1/1)). -/
theorem originalTable_cost (input : Var OriginalTableInput Fp) :
    CostIs (Gadgets.originalTable input) ⟨29, 37⟩ := by
  apply CostIs.assertion
  intro n
  show operationCount ((originalTable.main input).operations n) = ⟨29, 37⟩
  have : originalTable.main = originalTable_main := rfl
  rw [this]
  have h : CostIs (originalTable_main input) (⟨6, 8⟩ + (⟨6, 8⟩ + (⟨1, 1⟩ + (⟨1, 1⟩ + (⟨1, 1⟩ +
      (⟨1, 1⟩ + (⟨1, 1⟩ + (⟨6, 8⟩ + ⟨6, 8⟩)))))))) := by
    simp only [originalTable_main]
    exact CostIs.bind (pointEq_cost _) fun _ => CostIs.bind (pointEq_cost _) fun _ =>
      CostIs.bind (mulWire_cost _) fun _ => CostIs.bind (mulWire_cost _) fun _ =>
      CostIs.bind (mulWire_cost _) fun _ => CostIs.bind (mulWire_cost _) fun _ =>
      CostIs.bind (mulWire_cost _) fun _ => CostIs.bind (pointEq_cost _) fun _ => pointEq_cost _
  rw [h n]
  rfl

/-- `originalTable` is R1CS when the point coordinates and the eight table entries are affine. -/
theorem originalTable_r1cs (input : Var OriginalTableInput Fp)
    (hQx : Affine input.Q.x) (hQy : Affine input.Q.y) (hRx : Affine input.R.x) (hRy : Affine input.R.y)
    (hpre : ∀ i : Fin 8, Affine input.pre[i]) :
    IsR1CSCirc (Gadgets.originalTable input) := by
  apply IsR1CSCirc.assertion
  intro n
  have : originalTable.main = originalTable_main := rfl
  rw [this]
  simp only [originalTable_main]
  apply IsR1CSCirc.bind
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := addEPartsLinear_affine_left genX genY hQx hQy
    exact pointEq_r1cs _ a1 a2 a3 a4 a5 a6 (hpre 0) (hpre 1)
  intro _
  apply IsR1CSCirc.bind
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := addEPartsLinear_affine_right genX genY hRx hRy
    exact pointEq_r1cs _ a1 a2 a3 a4 a5 a6 (hpre 2) (hpre 3)
  intro _
  apply IsR1CSCirc.bind_out; · exact mulWire_r1cs _ hRx hQx
  intro n0
  apply IsR1CSCirc.bind_out; · exact mulWire_r1cs _ hRy hQy
  intro n1
  apply IsR1CSCirc.bind_out; · exact mulWire_r1cs _ (Affine.add hRx hRy) (Affine.add hQx hQy)
  intro n3
  apply IsR1CSCirc.bind_out; · exact mulWire_r1cs _ (Affine.add hRx affine_one) (Affine.add hQx affine_one)
  intro n4
  apply IsR1CSCirc.bind_out; · exact mulWire_r1cs _ (Affine.add hRy affine_one) (Affine.add hQy affine_one)
  intro n5
  apply IsR1CSCirc.bind
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := addEParts_affine (a := curveA) (b := curveB)
      (mulWire_output_affine _ n0) (mulWire_output_affine _ n1) (mulWire_output_affine _ n3)
      (mulWire_output_affine _ n4) (mulWire_output_affine _ n5)
    exact pointEq_r1cs _ a1 a2 a3 a4 a5 a6 (hpre 4) (hpre 5)
  intro _
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := addEPartsLinear_affine_left genX genY (hpre 4) (hpre 5)
  exact pointEq_r1cs _ a1 a2 a3 a4 a5 a6 (hpre 6) (hpre 7)

/-- `originalTable` uses only witness-IR. -/
theorem originalTable_ir (input : Var OriginalTableInput Fp) :
    UsesIRCirc (Gadgets.originalTable input) := by
  apply UsesIRCirc.assertion
  intro n
  have : originalTable.main = originalTable_main := rfl
  rw [this]
  simp only [originalTable_main]
  apply UsesIRCirc.bind; · exact pointEq_ir _
  intro _; apply UsesIRCirc.bind; · exact pointEq_ir _
  intro _; apply UsesIRCirc.bind; · exact mulWire_ir _
  intro _; apply UsesIRCirc.bind; · exact mulWire_ir _
  intro _; apply UsesIRCirc.bind; · exact mulWire_ir _
  intro _; apply UsesIRCirc.bind; · exact mulWire_ir _
  intro _; apply UsesIRCirc.bind; · exact mulWire_ir _
  intro _; apply UsesIRCirc.bind; · exact pointEq_ir _
  intro _; exact pointEq_ir _

end Solution.Projected.Proof
