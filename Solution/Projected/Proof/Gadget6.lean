import Solution.Projected.Gadgets
import Solution.Projected.Proof.Util
import Solution.Projected.Proof.Gadget1
import Solution.Projected.Proof.Gadget4
import Challenge.Utils.CostR1CS
import Challenge.Utils.WitgenIR

/-!
# G6: Cost, R1CS, and witness-IR lemmas for `mux4` and `muxConst4`
-/

namespace Solution.Projected.Proof

open Challenge.CostR1CS
open Challenge.CostR1CS.Lemmas
open Challenge.WitgenIR
open Witgen
open Solution.Projected.Gadgets

/-! ## sel helper lemmas -/

/-- `sel` allocates 1 witness and asserts 1 constraint. -/
theorem sel_cost (input : Var SelInput Fp) :
    CostIs (Gadgets.sel input) ⟨1, 1⟩ := by
  apply CostIs.subcircuit
  intro n
  show operationCount ((sel.main input).operations n) = ⟨1, 1⟩
  have : sel.main = sel_main := rfl
  rw [this]
  rfl

/-- `sel` is R1CS when its inputs are affine. -/
theorem sel_r1cs (input : Var SelInput Fp) (hb : Affine input.b) (hx0 : Affine input.x0) (hx1 : Affine input.x1) :
    IsR1CSCirc (Gadgets.sel input) := by
  apply IsR1CSCirc.subcircuit
  intro n
  have : sel.main = sel_main := rfl
  rw [this]
  simp only [sel_main]
  apply IsR1CSCirc.bind_out
  · apply IsR1CSCirc.witnessField
  · intro n1
    apply IsR1CSCirc.bind
    · have hw : Affine ((Circuit.witnessField (Witgen.FExpr.expr input.x0 + Witgen.FExpr.expr input.b * Witgen.FExpr.expr (input.x1 - input.x0))).output n1) :=
        affine_witnessField_output _ _
      have he : isR1CSRow (input.x0 + input.b * (input.x1 - input.x0) - 
          (Circuit.witnessField (Witgen.FExpr.expr input.x0 + Witgen.FExpr.expr input.b * Witgen.FExpr.expr (input.x1 - input.x0))).output n1) := by
        apply row_sub
        · apply isR1CSRow_add_mul hx0 hb (Affine.sub hx1 hx0)
        · exact hw
      exact IsR1CSCirc.assertZero he
    · intro _
      apply IsR1CSCirc.pure

/-- `sel` uses only witness-IR. -/
theorem sel_ir (input : Var SelInput Fp) :
    UsesIRCirc (Gadgets.sel input) := by
  apply UsesIRCirc.subcircuit
  intro n
  have : sel.main = sel_main := rfl
  rw [this]
  simp only [sel_main]
  apply UsesIRCirc.bind
  · apply UsesIRCirc.witnessField
  · intro _
    apply UsesIRCirc.bind
    · apply UsesIRCirc.assertZero
    · intro _
      apply UsesIRCirc.pure

/-! ## mux4 cost, R1CS, witness-IR -/

/-- `mux4` allocates 6 witnesses and asserts 6 constraints (6 `sel` calls). -/
theorem mux4_cost (input : Var Mux4Input Fp) :
    CostIs (Gadgets.mux4 input) ⟨6, 6⟩ := by
  apply CostIs.subcircuit
  intro n
  show operationCount ((mux4.main input).operations n) = ⟨6, 6⟩
  have : mux4.main = mux4_main := rfl
  rw [this]
  rfl

/-- `mux4` is R1CS when its input coordinates are affine. -/
theorem mux4_r1cs (input : Var Mux4Input Fp)
    (hb0 : Affine input.b0) (hb1 : Affine input.b1)
    (hp0x : Affine input.table.p0.x) (hp0y : Affine input.table.p0.y)
    (hp1x : Affine input.table.p1.x) (hp1y : Affine input.table.p1.y)
    (hp2x : Affine input.table.p2.x) (hp2y : Affine input.table.p2.y)
    (hp3x : Affine input.table.p3.x) (hp3y : Affine input.table.p3.y) :
    IsR1CSCirc (Gadgets.mux4 input) := by
  apply IsR1CSCirc.subcircuit
  intro n
  have : mux4.main = mux4_main := rfl
  rw [this]
  simp only [mux4_main]
  let t := input.table
  -- After simp, we have subcircuit sel calls
  -- Use IsR1CSCirc.bind_out with IsR1CSCirc.subcircuit
  apply IsR1CSCirc.bind_out
  · -- Goal: IsR1CSCirc (subcircuit sel { b := input.b0, x0 := t.p0.x, x1 := t.p1.x })
    have h1 : IsR1CSCirc (Gadgets.sel { b := input.b0, x0 := t.p0.x, x1 := t.p1.x }) :=
      sel_r1cs _ hb0 hp0x hp1x
    exact h1
  · intro n1
    apply IsR1CSCirc.bind_out
    · have h2 : IsR1CSCirc (Gadgets.sel { b := input.b0, x0 := t.p2.x, x1 := t.p3.x }) :=
        sel_r1cs _ hb0 hp2x hp3x
      exact h2
    · intro n2
      apply IsR1CSCirc.bind_out
      · have hax : Affine ((subcircuit sel { b := input.b0, x0 := t.p0.x, x1 := t.p1.x }).output n1) := by
          have : (subcircuit sel { b := input.b0, x0 := t.p0.x, x1 := t.p1.x }).output n1 =
                 (Circuit.witnessField (Witgen.FExpr.expr t.p0.x + Witgen.FExpr.expr input.b0 * Witgen.FExpr.expr (t.p1.x - t.p0.x))).output n1 := by
            rfl
          rw [this]
          exact affine_witnessField_output _ _
        have hbx : Affine ((subcircuit sel { b := input.b0, x0 := t.p2.x, x1 := t.p3.x }).output n2) := by
          have : (subcircuit sel { b := input.b0, x0 := t.p2.x, x1 := t.p3.x }).output n2 =
                 (Circuit.witnessField (Witgen.FExpr.expr t.p2.x + Witgen.FExpr.expr input.b0 * Witgen.FExpr.expr (t.p3.x - t.p2.x))).output n2 := by
            rfl
          rw [this]
          exact affine_witnessField_output _ _
        have h3 : IsR1CSCirc (Gadgets.sel { b := input.b1,
                                              x0 := (subcircuit sel { b := input.b0, x0 := t.p0.x, x1 := t.p1.x }).output n1,
                                              x1 := (subcircuit sel { b := input.b0, x0 := t.p2.x, x1 := t.p3.x }).output n2 }) :=
          sel_r1cs _ hb1 hax hbx
        exact h3
      · intro n3
        apply IsR1CSCirc.bind_out
        · have h4 : IsR1CSCirc (Gadgets.sel { b := input.b0, x0 := t.p0.y, x1 := t.p1.y }) :=
            sel_r1cs _ hb0 hp0y hp1y
          exact h4
        · intro n4
          apply IsR1CSCirc.bind_out
          · have h5 : IsR1CSCirc (Gadgets.sel { b := input.b0, x0 := t.p2.y, x1 := t.p3.y }) :=
              sel_r1cs _ hb0 hp2y hp3y
            exact h5
          · intro n5
            apply IsR1CSCirc.bind_out
            · have hay : Affine ((subcircuit sel { b := input.b0, x0 := t.p0.y, x1 := t.p1.y }).output n4) := by
                have : (subcircuit sel { b := input.b0, x0 := t.p0.y, x1 := t.p1.y }).output n4 =
                       (Circuit.witnessField (Witgen.FExpr.expr t.p0.y + Witgen.FExpr.expr input.b0 * Witgen.FExpr.expr (t.p1.y - t.p0.y))).output n4 := by
                  rfl
                rw [this]
                exact affine_witnessField_output _ _
              have hby : Affine ((subcircuit sel { b := input.b0, x0 := t.p2.y, x1 := t.p3.y }).output n5) := by
                have : (subcircuit sel { b := input.b0, x0 := t.p2.y, x1 := t.p3.y }).output n5 =
                       (Circuit.witnessField (Witgen.FExpr.expr t.p2.y + Witgen.FExpr.expr input.b0 * Witgen.FExpr.expr (t.p3.y - t.p2.y))).output n5 := by
                  rfl
                rw [this]
                exact affine_witnessField_output _ _
              have h6 : IsR1CSCirc (Gadgets.sel { b := input.b1,
                                                  x0 := (subcircuit sel { b := input.b0, x0 := t.p0.y, x1 := t.p1.y }).output n4,
                                                  x1 := (subcircuit sel { b := input.b0, x0 := t.p2.y, x1 := t.p3.y }).output n5 }) :=
                sel_r1cs _ hb1 hay hby
              exact h6
            · intro n6
              apply IsR1CSCirc.pure

/-- `mux4` uses only witness-IR. -/
theorem mux4_ir (input : Var Mux4Input Fp) :
    UsesIRCirc (Gadgets.mux4 input) := by
  apply UsesIRCirc.subcircuit
  intro n
  have : mux4.main = mux4_main := rfl
  rw [this]
  simp only [mux4_main]
  apply UsesIRCirc.bind
  · exact sel_ir _
  · intro _
    apply UsesIRCirc.bind
    · exact sel_ir _
    · intro _
      apply UsesIRCirc.bind
      · exact sel_ir _
      · intro _
        apply UsesIRCirc.bind
        · exact sel_ir _
        · intro _
          apply UsesIRCirc.bind
          · exact sel_ir _
          · intro _
            apply UsesIRCirc.bind
            · exact sel_ir _
            · intro _
              apply UsesIRCirc.pure

/-! ## muxConst4 cost, R1CS, witness-IR -/

/-- `muxConst4` allocates 1 witness and asserts 1 constraint (from `mulWire`). -/
theorem muxConst4_cost (i : Fin 128) (input : Var MuxConst4Input Fp) :
    CostIs (Gadgets.muxConst4 i input) ⟨1, 1⟩ := by
  apply CostIs.subcircuit
  intro n
  show operationCount (((muxConst4 i).main input).operations n) = ⟨1, 1⟩
  have : (muxConst4 i).main = muxConst4_main i := rfl
  rw [this]
  rfl

/-- `muxConst4` is R1CS when its input bits are affine. -/
theorem muxConst4_r1cs (i : Fin 128) (input : Var MuxConst4Input Fp)
    (hb0 : Affine input.b0) (hb1 : Affine input.b1) :
    IsR1CSCirc (Gadgets.muxConst4 i input) := by
  apply IsR1CSCirc.subcircuit
  intro n
  have : (muxConst4 i).main = muxConst4_main i := rfl
  rw [this]
  simp only [muxConst4_main]
  -- b01 ← mulWire { a := input.b0, b := input.b1 }
  apply IsR1CSCirc.bind_out
  · exact mulWire_r1cs _ hb0 hb1
  · intro n1
    -- return { x := muxCoord ..., y := muxCoord ... }
    apply IsR1CSCirc.pure

/-- `muxConst4` uses only witness-IR. -/
theorem muxConst4_ir (i : Fin 128) (input : Var MuxConst4Input Fp) :
    UsesIRCirc (Gadgets.muxConst4 i input) := by
  apply UsesIRCirc.subcircuit
  intro n
  have : (muxConst4 i).main = muxConst4_main i := rfl
  rw [this]
  simp only [muxConst4_main]
  apply UsesIRCirc.bind
  · exact mulWire_ir _
  · intro _
    apply UsesIRCirc.pure

end Solution.Projected.Proof
