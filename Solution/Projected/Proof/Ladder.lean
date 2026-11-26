import Solution.Projected.Gadgets
import Solution.Projected.Math.Ladder
import Solution.Projected.Math.OffsetGood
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

theorem offsets_soundness :
    GeneralFormalCircuit.Soundness Fp offsets_main offsets_Assumptions offsets_Spec := by
  -- SCAFFOLD-SORRY: proved in C2a (S40)
  sorry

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

theorem ladder_soundness :
    GeneralFormalCircuit.Soundness Fp ladder_main ladder_Assumptions ladder_Spec := by
  -- SCAFFOLD-SORRY: proved in C2a (S40)
  sorry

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
