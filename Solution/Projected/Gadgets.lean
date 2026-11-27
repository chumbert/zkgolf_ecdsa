import Solution.Projected.Types
import Solution.Projected.Constants
import Clean.Circuit
import Clean.Gadgets.Boolean
import Clean.Utils.Tactics
import Challenge.Specs.ECDSAP256
import Baseline.Projected.AffineBridge
import Baseline.Projected.P256Bridge
import Baseline.Projected.P256Algebra
import ECDSA.EcdsaCircuit
import Baseline.Optimized
import Solution.Projected.Math.Comparator

/-!
# Gadgets for the proof-friendly projected ECDSA circuit (plan T0.2, part b)

Each gadget is a Clean `FormalCircuit`, `GeneralFormalCircuit` or `FormalAssertion` with a
factored `main`, an explicit `ElaboratedCircuit` instance, a semantic `Spec`, and separate
`<g>_soundness` / `<g>_completeness` theorems. Constraints and costs follow the existing
circuit wire for wire (`Baseline/Circuit.lean`, `Baseline/Optimized.lean`,
`Baseline/Projected/Offset.lean`), with the recursive `mat` replaced by `mulWire`.

Checklist (gadget | Spec | soundness / completeness | alloc/rows | G-task):
* `mulWire`     | out = a*b                                | proved / proved | 1/1 | G1
* `nonzero`     | x ≠ 0 ∧ x*out = 1 (prover assumes x ≠ 0)  | proved / proved | 1/1 | G1
* `assertBool`  | IsBool b                                 | proved / proved | 0/1 | G2
* `bit3 i`      | the hint bits (e_i, r_i, t_i) are boolean | proved / proved | 3/3 | G2
* `isOnCurve`   | y^2 = x^3 + a x + b                      | proved / proved | 2/3 | G3
* `sel`         | out = x0 + b (x1 - x0)                   | proved / proved | 1/1 | G6
* `mux4`        | bits boolean ⇒ out = table.select b0 b1  | proved / proved | 6/6 | G6
* `muxConst4 i` | bits boolean ⇒ out = (constTable i).select b0 b1 | proved / proved | 1/1 | G6
* `affAdd`      | OnCurve P ∧ OnCurve Q ⇒ Q.x ≠ P.x ∧ OnCurve out ∧ toPt out = toPt P + toPt Q | SCAFFOLD-SORRY / SCAFFOLD-SORRY | 4/4 | G4
* `affDouble`   | OnCurve P ⇒ OnCurve out ∧ toPt out = 2 • toPt P | SCAFFOLD-SORRY / SCAFFOLD-SORRY | 4/4 | G5
* `elm`         | OnCurve A ∧ OnCurve T ⇒ OnCurve out ∧ toPt out = 2 • toPt A + toPt T | SCAFFOLD-SORRY / SCAFFOLD-SORRY | 6/6 | G5
* `elmTo`       | OnCurve A ∧ OnCurve T ⇒ OnCurve target ∧ toPt target = 2 • toPt A + toPt T | SCAFFOLD-SORRY / SCAFFOLD-SORRY | 4/6 | G5
* `pointEq`     | IsPointEquality ⟨X3, Y3, Z3⟩ px py (Longfellow addE output) | proved / proved | 6/8 | G7
* `originalTable` | ValidPreComputationExact ⟨Q⟩ R.x R.y pre params | SCAFFOLD-SORRY / SCAFFOLD-SORRY | 29/37 | G7
* `quotRow`     | missing = 0 → sum = 0                   | proved / proved | 1/1 | G9
* `ltOrder`     | bits boolean ⇒ Σ bits·2^k ≤ n − 1 (ℕ)   | SCAFFOLD-SORRY / SCAFFOLD-SORRY | 34/34 | G9
-/

namespace Solution.Projected.Gadgets

open Solution.Projected

/-- P-256 curve coefficients. -/
abbrev curveA : Fp := Challenge.Specs.ECDSAP256.params.a
abbrev curveB : Fp := Challenge.Specs.ECDSAP256.params.b

/-- The Mathlib affine curve type. -/
abbrev W := Baseline.Projected.AffineBridge.W Challenge.Specs.ECDSAP256.params

/-- On-curve predicate for `Point Fp`. -/
def OnCurve (P : Point Fp) : Prop := P.y ^ 2 = P.x ^ 3 + curveA * P.x + curveB

/-- The Mathlib group point of an on-curve `Point` (0 when not on the curve). -/
noncomputable def toPt (P : Point Fp) : W.Point :=
  @dite _ (OnCurve P) (Classical.propDecidable _) (fun h => .some P.x P.y (Baseline.Projected.AffineBridge.short_nonsingular _ P.x P.y h)) (fun _ => 0)

/-- Selection among four points by two bits, index `b0 + 2*b1`
(matches `Offset.mux4` and the `muxConst4` coefficient formula). -/
def _root_.Solution.Projected.Table4.select {F : Type} [Zero F] [DecidableEq F] (t : Table4 F) (b0 b1 : F) : Point F :=
  if b1 = 0 then (if b0 = 0 then t.p0 else t.p1) else (if b0 = 0 then t.p2 else t.p3)

/-- The constant fixed-base table `i` as points. -/
def constTable (i : Fin 128) : Table4 Fp :=
  ⟨⟨tableX i 0, tableY i 0⟩, ⟨tableX i 1, tableY i 1⟩,
   ⟨tableX i 2, tableY i 2⟩, ⟨tableX i 3, tableY i 3⟩⟩

/-! ## mulWire: one product wire (replaces the recursive `mat`) -/

structure MulWireInput (F : Type) where
  a : F
  b : F
  deriving ProvableStruct

def mulWire_main (input : Var MulWireInput Fp) : Circuit Fp (Var field Fp) := do
  let w ← witnessField (input.a * input.b)
  assertZero (input.a * input.b - w)
  return w

@[reducible] instance mulWire_elaborated :
    ElaboratedCircuit Fp MulWireInput field mulWire_main := by elaborate_circuit

def mulWire_Spec (input : MulWireInput Fp) (out : Fp) : Prop := out = input.a * input.b

theorem mulWire_soundness :
    Soundness Fp mulWire_main (fun _ => True) mulWire_Spec := by
  circuit_proof_start [mulWire_main, mulWire_Spec]
  rcases h_input with ⟨rfl, rfl⟩
  rw [sub_eq_zero] at h_holds
  exact h_holds.symm

theorem mulWire_completeness :
    Completeness Fp mulWire_main (fun _ => True) := by
  circuit_proof_start [mulWire_main]
  rcases h_input with ⟨rfl, rfl⟩
  simp_all

def mulWire : FormalCircuit Fp MulWireInput field where
  main := mulWire_main
  elaborated := mulWire_elaborated
  Spec := mulWire_Spec
  soundness := mulWire_soundness
  completeness := mulWire_completeness

/-! ## nonzero: inverse wire, `x * inv = 1` (as `Offset.nonzero`) -/

def nonzero_main (x : Var field Fp) : Circuit Fp (Var field Fp) := do
  let x : Expression Fp := x
  let inv ← witnessField (Witgen.FExpr.expr x)⁻¹
  assertZero (x * inv - 1)
  return inv

@[reducible] instance nonzero_elaborated :
    ElaboratedCircuit Fp field field nonzero_main := by elaborate_circuit

def nonzero_Spec (x : Fp) (inv : Fp) (_ : ProverData Fp) : Prop := x ≠ 0 ∧ x * inv = 1

def nonzero_ProverAssumptions (x : Fp) (_ : ProverData Fp) (_ : ProverHint Fp) : Prop := x ≠ 0

theorem nonzero_soundness :
    GeneralFormalCircuit.Soundness Fp nonzero_main (fun _ _ => True) nonzero_Spec := by
  circuit_proof_start [nonzero_main, nonzero_Spec]
  subst h_input
  rw [sub_eq_zero] at h_holds
  exact ⟨left_ne_zero_of_mul_eq_one h_holds, h_holds⟩

theorem nonzero_completeness :
    GeneralFormalCircuit.Completeness Fp nonzero_main nonzero_ProverAssumptions
      (fun _ _ _ => True) := by
  circuit_proof_start [nonzero_main, nonzero_ProverAssumptions]
  subst h_input
  simp_all [mul_inv_cancel₀]

def nonzero : GeneralFormalCircuit Fp field field where
  main := nonzero_main
  elaborated := nonzero_elaborated
  Spec := nonzero_Spec
  ProverAssumptions := nonzero_ProverAssumptions
  soundness := nonzero_soundness
  completeness := nonzero_completeness

/-! ## assertBool: `b*b - b = 0` (as `Optimized.assertBool`) -/

def assertBool_main (b : Var field Fp) : Circuit Fp Unit := do
  let b : Expression Fp := b
  assertZero (b * b - b)

@[reducible] instance assertBool_elaborated :
    ElaboratedCircuit Fp field unit assertBool_main := by elaborate_circuit

def assertBool_Spec (b : Fp) : Prop := IsBool b

theorem assertBool_soundness :
    FormalAssertion.Soundness Fp assertBool_main (fun _ => True) assertBool_Spec := by
  circuit_proof_start [assertBool_main, assertBool_Spec]
  subst h_input
  rw [IsBool.iff_mul_sub_one, mul_sub, mul_one]
  exact h_holds

theorem assertBool_completeness :
    FormalAssertion.Completeness Fp assertBool_main (fun _ => True) assertBool_Spec := by
  circuit_proof_start [assertBool_main, assertBool_Spec]
  subst h_input
  rw [IsBool.iff_mul_sub_one, mul_sub, mul_one] at h_spec
  exact h_spec

def assertBool : FormalAssertion Fp field where
  main := assertBool_main
  elaborated := assertBool_elaborated
  Spec := assertBool_Spec
  soundness := assertBool_soundness
  completeness := assertBool_completeness

/-! ## bit3: the three hint bits of weight `2^i` (rows `11+3i`, `12+3i`, `13+3i`) -/

/-- Hint wire `k` exactly as `Offset.hint k`. -/
def hintExpr (k : ℕ) : Witgen.FExpr Fp :=
  .hintGet "offset" 1 (.const k.toUInt64) ⟨0, by decide⟩

/-- Value of hint row `k`, as `hintExpr k` evaluates it. -/
def hintVal (h : ProverHint Fp) (k : ℕ) : Fp :=
  ((h "offset" 1)[(k.toUInt64).toNat]?.getD default)[0]

/-- The digest, `r` and `t = n - s` bits of weight `2^i`. -/
structure Bit3 (F : Type) where
  e : F
  r : F
  t : F
  deriving ProvableStruct

def bit3_main (i : ℕ) (_ : Var unit Fp) : Circuit Fp (Var Bit3 Fp) := do
  let e ← witnessField (hintExpr (11 + 3 * i))
  let r ← witnessField (hintExpr (12 + 3 * i))
  let t ← witnessField (hintExpr (13 + 3 * i))
  Solution.Projected.Gadgets.assertBool e
  Solution.Projected.Gadgets.assertBool r
  Solution.Projected.Gadgets.assertBool t
  return { e, r, t }

@[reducible] instance bit3_elaborated (i : ℕ) :
    ElaboratedCircuit Fp unit Bit3 (bit3_main i) := by elaborate_circuit

def bit3_Spec (_ : Unit) (out : Bit3 Fp) (_ : ProverData Fp) : Prop :=
  IsBool out.e ∧ IsBool out.r ∧ IsBool out.t

def bit3_ProverAssumptions (i : ℕ) (_ : Unit) (_ : ProverData Fp) (h : ProverHint Fp) : Prop :=
  IsBool (hintVal h (11 + 3 * i)) ∧ IsBool (hintVal h (12 + 3 * i)) ∧
    IsBool (hintVal h (13 + 3 * i))

theorem bit3_soundness (i : ℕ) :
    GeneralFormalCircuit.Soundness Fp (bit3_main i) (fun _ _ => True) bit3_Spec := by
  circuit_proof_start [bit3_main, bit3_Spec, assertBool, assertBool_Spec]
  simp_all

/-- The honest outputs are the hint rows (needed by the parent's completeness: `IsBool` alone does not
determine the recomposed values). -/
def bit3_ProverSpec (i : ℕ) (_ : Unit) (out : Bit3 Fp) (h : ProverHint Fp) : Prop :=
  out.e = hintVal h (11 + 3 * i) ∧ out.r = hintVal h (12 + 3 * i) ∧ out.t = hintVal h (13 + 3 * i)

theorem bit3_completeness (i : ℕ) :
    GeneralFormalCircuit.Completeness Fp (bit3_main i) (bit3_ProverAssumptions i)
      (bit3_ProverSpec i) := by
  circuit_proof_start [bit3_main, bit3_ProverAssumptions, bit3_ProverSpec, assertBool, assertBool_Spec,
    hintExpr, hintVal]
  simp_all

def bit3 (i : ℕ) : GeneralFormalCircuit Fp unit Bit3 where
  main := bit3_main i
  elaborated := bit3_elaborated i
  Spec := bit3_Spec
  ProverAssumptions := bit3_ProverAssumptions i
  ProverSpec := bit3_ProverSpec i
  soundness := bit3_soundness i
  completeness := bit3_completeness i

/-! ## isOnCurve: `xx = x*x` wire, `x*xx` wire, one curve row (as `Baseline.isOnCurve`) -/

def isOnCurve_main (P : Var Point Fp) : Circuit Fp Unit := do
  let xx ← mulWire { a := P.x, b := P.x }
  let xxx ← mulWire { a := P.x, b := xx }
  assertZero (P.y * P.y - (xxx + curveA * P.x + curveB))

@[reducible] instance isOnCurve_elaborated :
    ElaboratedCircuit Fp Point unit isOnCurve_main := by elaborate_circuit

def isOnCurve_Spec (P : Point Fp) : Prop :=
  P.y ^ 2 = P.x ^ 3 + curveA * P.x + curveB

theorem isOnCurve_soundness :
    FormalAssertion.Soundness Fp isOnCurve_main (fun _ => True) isOnCurve_Spec := by
  circuit_proof_start [isOnCurve_main, isOnCurve_Spec, mulWire, mulWire_Spec]
  rcases h_input with ⟨rfl, rfl⟩
  obtain ⟨h1, h2, h3⟩ := h_holds
  rw [sub_eq_zero, h2, h1] at h3
  rw [pow_two, h3]
  ring

theorem isOnCurve_completeness :
    FormalAssertion.Completeness Fp isOnCurve_main (fun _ => True) isOnCurve_Spec := by
  circuit_proof_start [isOnCurve_main, isOnCurve_Spec, mulWire, mulWire_Spec]
  rcases h_input with ⟨rfl, rfl⟩
  obtain ⟨h1, h2⟩ := h_env
  rw [sub_eq_zero, h2, h1, ← pow_two, h_spec]
  ring

def isOnCurve : FormalAssertion Fp Point where
  main := isOnCurve_main
  elaborated := isOnCurve_elaborated
  Spec := isOnCurve_Spec
  soundness := isOnCurve_soundness
  completeness := isOnCurve_completeness

/-! ## sel: `x0 + b (x1 - x0)` on one wire (as `Optimized.sel` on non-constant operands) -/

structure SelInput (F : Type) where
  b : F
  x0 : F
  x1 : F
  deriving ProvableStruct

def sel_main (input : Var SelInput Fp) : Circuit Fp (Var field Fp) := do
  let w ← witnessField (input.x0 + input.b * (input.x1 - input.x0))
  assertZero (input.x0 + input.b * (input.x1 - input.x0) - w)
  return w

@[reducible] instance sel_elaborated :
    ElaboratedCircuit Fp SelInput field sel_main := by elaborate_circuit

def sel_Spec (input : SelInput Fp) (out : Fp) : Prop :=
  out = input.x0 + input.b * (input.x1 - input.x0)

theorem sel_soundness : Soundness Fp sel_main (fun _ => True) sel_Spec := by
  circuit_proof_start [sel_main, sel_Spec]
  rcases h_input with ⟨rfl, rfl, rfl⟩
  rw [sub_eq_zero] at h_holds
  exact h_holds.symm

theorem sel_completeness : Completeness Fp sel_main (fun _ => True) := by
  circuit_proof_start [sel_main]
  rcases h_input with ⟨rfl, rfl, rfl⟩
  simp_all

def sel : FormalCircuit Fp SelInput field where
  main := sel_main
  elaborated := sel_elaborated
  Spec := sel_Spec
  soundness := sel_soundness
  completeness := sel_completeness

/-! ## mux4: select among four point wires (as `Offset.mux4`: 3 `sel` per coordinate) -/

def mux4_main (input : Var Mux4Input Fp) : Circuit Fp (Var Point Fp) := do
  let t := input.table
  let ax ← sel { b := input.b0, x0 := t.p0.x, x1 := t.p1.x }
  let bx ← sel { b := input.b0, x0 := t.p2.x, x1 := t.p3.x }
  let x ← sel { b := input.b1, x0 := ax, x1 := bx }
  let ay ← sel { b := input.b0, x0 := t.p0.y, x1 := t.p1.y }
  let by_ ← sel { b := input.b0, x0 := t.p2.y, x1 := t.p3.y }
  let y ← sel { b := input.b1, x0 := ay, x1 := by_ }
  return { x, y }

@[reducible] instance mux4_elaborated :
    ElaboratedCircuit Fp Mux4Input Point mux4_main := by elaborate_circuit

def mux4_Assumptions (input : Mux4Input Fp) : Prop := IsBool input.b0 ∧ IsBool input.b1

def mux4_Spec (input : Mux4Input Fp) (out : Point Fp) : Prop :=
  out = input.table.select input.b0 input.b1

theorem mux4_soundness : Soundness Fp mux4_main mux4_Assumptions mux4_Spec := by
  circuit_proof_start [mux4_main, mux4_Assumptions, mux4_Spec, sel, sel_Spec, Table4.select]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h_holds
  obtain ⟨hb0 | hb0, hb1 | hb1⟩ := h_assumptions <;>
    simp only [hb0, hb1, one_ne_zero, ↓reduceIte, Point.mk.injEq] <;>
    simp only [hb0, hb1] at h1 h2 h3 h4 h5 h6 <;>
    rw [h3, h6, h1, h2, h4, h5] <;>
    constructor <;> ring

theorem mux4_completeness : Completeness Fp mux4_main mux4_Assumptions := by
  circuit_proof_start [mux4_main, sel]

def mux4 : FormalCircuit Fp Mux4Input Point where
  main := mux4_main
  elaborated := mux4_elaborated
  Assumptions := mux4_Assumptions
  Spec := mux4_Spec
  soundness := mux4_soundness
  completeness := mux4_completeness

/-! ## muxConst4: constant table, one shared bit product (as `Offset.muxConst4`) -/

/-- `v0 + (v1-v0) b0 + (v2-v0) b1 + (v3-v2-v1+v0) b01`. -/
def muxCoord (v0 v1 v2 v3 : Fp) (b0 b1 b01 : Expression Fp) : Expression Fp :=
  .const v0 + .const (v1 - v0) * b0 + .const (v2 - v0) * b1 + .const (v3 - v2 - v1 + v0) * b01

def muxConst4_main (i : Fin 128) (input : Var MuxConst4Input Fp) : Circuit Fp (Var Point Fp) := do
  let b01 ← mulWire { a := input.b0, b := input.b1 }
  let T := constTable i
  return { x := muxCoord T.p0.x T.p1.x T.p2.x T.p3.x input.b0 input.b1 b01,
           y := muxCoord T.p0.y T.p1.y T.p2.y T.p3.y input.b0 input.b1 b01 }

@[reducible] instance muxConst4_elaborated (i : Fin 128) :
    ElaboratedCircuit Fp MuxConst4Input Point (muxConst4_main i) := by elaborate_circuit

def muxConst4_Assumptions (input : MuxConst4Input Fp) : Prop := IsBool input.b0 ∧ IsBool input.b1

def muxConst4_Spec (i : Fin 128) (input : MuxConst4Input Fp) (out : Point Fp) : Prop :=
  out = (constTable i).select input.b0 input.b1

theorem muxConst4_soundness (i : Fin 128) :
    Soundness Fp (muxConst4_main i) muxConst4_Assumptions (muxConst4_Spec i) := by
  circuit_proof_start [muxConst4_main, muxConst4_Assumptions, muxConst4_Spec, mulWire,
    mulWire_Spec, muxCoord, Table4.select]
  generalize constTable i = T
  obtain ⟨⟨x0, y0⟩, ⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩⟩ := T
  rw [h_holds]
  obtain ⟨hb0 | hb0, hb1 | hb1⟩ := h_assumptions <;>
    simp only [hb0, hb1, one_ne_zero, ↓reduceIte, Point.mk.injEq] <;>
    constructor <;> ring

theorem muxConst4_completeness (i : Fin 128) :
    Completeness Fp (muxConst4_main i) muxConst4_Assumptions := by
  circuit_proof_start [muxConst4_main, mulWire]

def muxConst4 (i : Fin 128) : FormalCircuit Fp MuxConst4Input Point where
  main := muxConst4_main i
  elaborated := muxConst4_elaborated i
  Assumptions := muxConst4_Assumptions
  Spec := muxConst4_Spec i
  soundness := muxConst4_soundness i
  completeness := muxConst4_completeness i

/-! ## affAdd: affine point addition (as `Offset.affAdd`) -/

def affAdd_main (input : Var AffAddInput Fp) : Circuit Fp (Var Point Fp) := do
  let dx : Expression Fp := input.Q.x - input.P.x
  let inv ← nonzero dx
  let l ← witnessField (.mul (.expr (input.Q.y - input.P.y)) (.expr inv))
  assertZero (dx * l - (input.Q.y - input.P.y))
  let x ← witnessField (.sub (.sub (.mul l l) (.expr input.P.x)) (.expr input.Q.x))
  assertZero (l * l - input.P.x - input.Q.x - x)
  let y ← witnessField (.sub (.mul l (.expr (input.P.x - x))) (.expr input.P.y))
  assertZero (l * (input.P.x - x) - input.P.y - y)
  return { x, y }

@[reducible] instance affAdd_elaborated :
    ElaboratedCircuit Fp AffAddInput Point affAdd_main := by elaborate_circuit

def affAdd_Assumptions (input : AffAddInput Fp) (_ : ProverData Fp) : Prop :=
  OnCurve input.P ∧ OnCurve input.Q

def affAdd_ProverAssumptions (input : AffAddInput Fp) (_ : ProverData Fp) (_ : ProverHint Fp) : Prop :=
  OnCurve input.P ∧ OnCurve input.Q ∧ input.Q.x ≠ input.P.x

def affAdd_Spec (input : AffAddInput Fp) (out : Point Fp) (_ : ProverData Fp) : Prop :=
  input.Q.x ≠ input.P.x ∧ OnCurve out ∧ toPt out = toPt input.P + toPt input.Q

theorem affAdd_soundness :
    GeneralFormalCircuit.Soundness Fp affAdd_main affAdd_Assumptions affAdd_Spec := by
  circuit_proof_start [affAdd_main, affAdd_Assumptions, affAdd_Spec, nonzero, nonzero_Spec]
  set x_out := env.get (i₀ + 2)
  set y_out := env.get (i₀ + 3)
  set l_val := env.get (i₀ + 1)
  obtain ⟨⟨h_dx_ne, h_inv⟩, h1, h2, h3⟩ := h_holds
  obtain ⟨hP, hQ⟩ := h_assumptions
  -- From nonzero_Spec: h_dx_ne : (Q.x - P.x) ≠ 0, which implies Q.x ≠ P.x
  have h_qx_ne_px : input_Q_x ≠ input_P_x := fun h => h_dx_ne (by rw [h]; exact sub_self _)
  have h_slope : l_val * (input_Q_x - input_P_x) = input_Q_y - input_P_y := by
    linear_combination h1
  have h_x : l_val * l_val = input_P_x + input_Q_x + x_out := by
    linear_combination h2
  have h_y : l_val * (input_P_x - x_out) = input_P_y + y_out := by
    linear_combination h3
  show input_Q_x ≠ input_P_x ∧ OnCurve { x := x_out, y := y_out } ∧
    toPt { x := x_out, y := y_out } = toPt { x := input_P_x, y := input_P_y } + toPt { x := input_Q_x, y := input_Q_y }
  refine ⟨h_qx_ne_px, ?_, ?_⟩
  · -- OnCurve output
    show y_out ^ 2 = x_out ^ 3 + curveA * x_out + curveB
    apply Baseline.Projected.Algebra.affine_add_onCurve curveA curveB input_P_x input_P_y input_Q_x input_Q_y x_out y_out l_val
    · show input_P_y ^ 2 = input_P_x ^ 3 + curveA * input_P_x + curveB; exact hP
    · show input_Q_y ^ 2 = input_Q_x ^ 3 + curveA * input_Q_x + curveB; exact hQ
    · exact h_dx_ne
    · exact h_slope
    · exact h_x
    · exact h_y
  · -- Group equality
    simp only [toPt]
    have hP_oncurve : OnCurve { x := input_P_x, y := input_P_y } := hP
    have hQ_oncurve : OnCurve { x := input_Q_x, y := input_Q_y } := hQ
    have h_out_oncurve : OnCurve { x := x_out, y := y_out } := by
      show y_out ^ 2 = x_out ^ 3 + curveA * x_out + curveB
      apply Baseline.Projected.Algebra.affine_add_onCurve curveA curveB input_P_x input_P_y input_Q_x input_Q_y x_out y_out l_val
      · show input_P_y ^ 2 = input_P_x ^ 3 + curveA * input_P_x + curveB; exact hP
      · show input_Q_y ^ 2 = input_Q_x ^ 3 + curveA * input_Q_x + curveB; exact hQ
      · exact h_dx_ne
      · exact h_slope
      · exact h_x
      · exact h_y
    simp only [hP_oncurve, hQ_oncurve, h_out_oncurve, dite_true]
    refine Baseline.Projected.AffineBridge.affine_add_eq_group Challenge.Specs.ECDSAP256.params
      input_P_x input_P_y input_Q_x input_Q_y x_out y_out l_val
      (Baseline.Projected.AffineBridge.short_nonsingular Challenge.Specs.ECDSAP256.params input_P_x input_P_y hP)
      (Baseline.Projected.AffineBridge.short_nonsingular Challenge.Specs.ECDSAP256.params input_Q_x input_Q_y hQ)
      (Baseline.Projected.AffineBridge.short_nonsingular Challenge.Specs.ECDSAP256.params x_out y_out h_out_oncurve)
      h_dx_ne h_slope h_x h_y

theorem affAdd_completeness :
    GeneralFormalCircuit.Completeness Fp affAdd_main affAdd_ProverAssumptions (fun _ _ _ => True) := by
  circuit_proof_start [affAdd_main, affAdd_ProverAssumptions, nonzero, nonzero_ProverAssumptions]
  obtain ⟨_, _, hne⟩ := h_assumptions
  obtain ⟨hnz, hl, hx, hy⟩ := h_env
  have hd : input_Q_x - input_P_x ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨_, hinv⟩ : input_Q_x - input_P_x ≠ 0 ∧ (input_Q_x - input_P_x) * env.get i₀ = 1 := hnz hd
  refine ⟨hd, ?_, ?_, ?_⟩
  · rw [hl]; linear_combination (input_Q_y - input_P_y) * hinv
  · rw [hx]; ring
  · rw [hy]; ring

set_option maxHeartbeats 800000 in
def affAdd : GeneralFormalCircuit Fp AffAddInput Point where
  main := affAdd_main
  elaborated := affAdd_elaborated
  Assumptions := affAdd_Assumptions
  ProverAssumptions := affAdd_ProverAssumptions
  Spec := affAdd_Spec
  soundness := affAdd_soundness
  completeness := affAdd_completeness

/-! ## affDouble: affine point doubling (as `Offset.affDouble`) -/

def affDouble_main (input : Var Point Fp) : Circuit Fp (Var Point Fp) := do
  let xx ← mulWire { a := input.x, b := input.x }
  let l ← witnessField (.mul (.expr (3 * xx + curveA)) (.inv (.expr (2 * input.y))))
  assertZero (2 * input.y * l - (3 * xx + curveA))
  let x ← witnessField (.sub (.mul l l) (.expr (2 * input.x)))
  assertZero (l * l - 2 * input.x - x)
  let y ← witnessField (.sub (.mul l (.expr (input.x - x))) (.expr input.y))
  assertZero (l * (input.x - x) - input.y - y)
  return { x, y }

@[reducible] instance affDouble_elaborated :
    ElaboratedCircuit Fp Point Point affDouble_main := by elaborate_circuit

def affDouble_Assumptions (input : Point Fp) (_ : ProverData Fp) : Prop :=
  OnCurve input

def affDouble_ProverAssumptions (input : Point Fp) (_ : ProverData Fp) (_ : ProverHint Fp) : Prop :=
  OnCurve input

def affDouble_Spec (input : Point Fp) (out : Point Fp) (_ : ProverData Fp) : Prop :=
  OnCurve out ∧ toPt out = 2 • toPt input

theorem affDouble_soundness :
    GeneralFormalCircuit.Soundness Fp affDouble_main affDouble_Assumptions affDouble_Spec := by
  circuit_proof_start [affDouble_main, affDouble_Assumptions, affDouble_Spec, mulWire, mulWire_Spec]
  have hP : input_y ^ 2 = input_x ^ 3 + curveA * input_x + curveB := h_assumptions
  obtain ⟨hxx, h1, h2, h3⟩ := h_holds
  simp only [show i₀ + 1 + 1 = i₀ + 2 by omega, show i₀ + 1 + 1 + 1 = i₀ + 3 by omega] at h2 h3
  have e1 : (2 * input_y) * env.get (i₀ + 1) = 3 * input_x ^ 2 + curveA := by
    rw [hxx] at h1; linear_combination h1
  have e2 : env.get (i₀ + 1) * env.get (i₀ + 1) = 2 * input_x + env.get (i₀ + 2) := by
    linear_combination h2
  have e3 : env.get (i₀ + 1) * (input_x - env.get (i₀ + 2)) = input_y + env.get (i₀ + 3) := by
    linear_combination h3
  have hR : env.get (i₀ + 3) ^ 2 = env.get (i₀ + 2) ^ 3 + curveA * env.get (i₀ + 2) + curveB :=
    Baseline.Projected.Algebra.affine_double_onCurve curveA curveB _ _ _ _ _ hP e1 e2 e3
  have hy : 2 * input_y ≠ 0 :=
    Baseline.Projected.Algebra.double_denominator_ne curveA curveB _ _ _
      Baseline.Projected.P256Algebra.two_ne_zero Baseline.Projected.P256Algebra.discriminant_ne_zero hP e1
  have hPc : OnCurve { x := input_x, y := input_y } := hP
  have hRc : OnCurve { x := env.get (i₀ + 2), y := env.get (i₀ + 3) } := hR
  refine ⟨hRc, ?_⟩
  rw [toPt, toPt, dif_pos hRc, dif_pos hPc]
  exact Baseline.Projected.AffineBridge.affine_double_eq_group Challenge.Specs.ECDSAP256.params
    _ _ _ _ _ _ _ hy e1 e2 e3

theorem affDouble_completeness :
    GeneralFormalCircuit.Completeness Fp affDouble_main affDouble_ProverAssumptions (fun _ _ _ => True) := by
  circuit_proof_start [affDouble_main, affDouble_ProverAssumptions, mulWire]
  have hP : input_y ^ 2 = input_x ^ 3 + curveA * input_x + curveB := h_assumptions
  obtain ⟨_, hl, hx, hy⟩ := h_env
  have hy0 : 2 * input_y ≠ 0 := by
    intro h
    have hy0 : input_y = 0 := (mul_eq_zero.mp h).resolve_left Baseline.Projected.P256Algebra.two_ne_zero
    apply (inferInstance : CurveHasNoPointsOfOrder2 Challenge.Specs.ECDSAP256.params).no_roots input_x
    rw [hy0] at hP
    linear_combination -hP
  refine ⟨?_, ?_, ?_⟩
  · rw [hl, show 2 * input_y * ((3 * env.get i₀ + curveA) * (2 * input_y)⁻¹) =
        (3 * env.get i₀ + curveA) * (2 * input_y * (2 * input_y)⁻¹) by ring, mul_inv_cancel₀ hy0,
      mul_one, sub_self]
  · rw [hx]; ring
  · rw [hy]; ring

set_option maxHeartbeats 800000 in
def affDouble : GeneralFormalCircuit Fp Point Point where
  main := affDouble_main
  elaborated := affDouble_elaborated
  Assumptions := affDouble_Assumptions
  ProverAssumptions := affDouble_ProverAssumptions
  Spec := affDouble_Spec
  soundness := affDouble_soundness
  completeness := affDouble_completeness

/-! ## elm: 2A + T (as `Offset.elm`) -/

def elm_main (input : Var ElmInput Fp) : Circuit Fp (Var Point Fp) := do
  let dx1 := input.T.x - input.A.x
  let inv1 ← nonzero dx1
  let l1 ← witnessField (.mul (.expr (input.T.y - input.A.y)) (.expr inv1))
  assertZero (dx1 * l1 - (input.T.y - input.A.y))
  let xu ← witnessField (.sub (.sub (.mul l1 l1) (.expr input.A.x)) (.expr input.T.x))
  assertZero (l1 * l1 - input.A.x - input.T.x - xu)
  let l2 ← witnessField (.sub (.mul (.expr (2 * input.A.y)) (.inv (.expr (input.A.x - xu)))) (.expr l1))
  assertZero ((l1 + l2) * (input.A.x - xu) - 2 * input.A.y)
  let x ← witnessField (.sub (.sub (.mul l2 l2) (.expr input.A.x)) (.expr xu))
  assertZero (l2 * l2 - input.A.x - xu - x)
  let y ← witnessField (.sub (.mul l2 (.expr (input.A.x - x))) (.expr input.A.y))
  assertZero (l2 * (input.A.x - x) - input.A.y - y)
  return { x, y }

@[reducible] instance elm_elaborated :
    ElaboratedCircuit Fp ElmInput Point elm_main := by elaborate_circuit

def elm_Assumptions (input : ElmInput Fp) (_ : ProverData Fp) : Prop :=
  OnCurve input.A ∧ OnCurve input.T

def elm_ProverAssumptions (input : ElmInput Fp) (_ : ProverData Fp) (_ : ProverHint Fp) : Prop :=
  OnCurve input.A ∧ OnCurve input.T ∧ input.T.x ≠ input.A.x ∧ (2 • toPt input.A + toPt input.T) ≠ 0

def elm_Spec (input : ElmInput Fp) (out : Point Fp) (_ : ProverData Fp) : Prop :=
  OnCurve out ∧ toPt out = 2 • toPt input.A + toPt input.T

def elm_ProverSpec (_ : ElmInput Fp) (_ : Point Fp) (_ : ProverHint Fp) : Prop :=
  True

theorem elm_soundness :
    GeneralFormalCircuit.Soundness Fp elm_main elm_Assumptions elm_Spec := by
  circuit_proof_start [elm_main, elm_Assumptions, elm_Spec, nonzero, nonzero_Spec]
  obtain ⟨hA, hT⟩ := h_assumptions
  set l1_val := env.get (i₀ + 1)
  set xu_val := env.get (i₀ + 2)
  set l2_val := env.get (i₀ + 3)
  set x_out := env.get (i₀ + 4)
  set y_out := env.get (i₀ + 5)
  obtain ⟨⟨h_dx1_ne, _⟩, h1, h2, h3, h4, h5⟩ := h_holds
  have h_tx_ne_ax : input_T_x ≠ input_A_x := fun h => h_dx1_ne (by rw [h]; exact sub_self _)
  have h_slope1 : l1_val * (input_T_x - input_A_x) = input_T_y - input_A_y := by
    linear_combination h1
  have h_xu : l1_val * l1_val = input_A_x + input_T_x + xu_val := by
    linear_combination h2
  have h_slope2 : (l1_val + l2_val) * (input_A_x - xu_val) = 2 * input_A_y := by
    linear_combination h3
  have h_x : l2_val * l2_val = input_A_x + xu_val + x_out := by
    linear_combination h4
  have h_y : l2_val * (input_A_x - x_out) = y_out + input_A_y := by
    linear_combination h5
  refine ⟨?_, ?_⟩
  · apply Baseline.Projected.Algebra.elm_output_onCurve curveA curveB _ _ _ _ xu_val x_out y_out l1_val l2_val
      Baseline.Projected.P256Algebra.two_ne_zero Baseline.Projected.P256Algebra.discriminant_ne_zero hA hT
      h_dx1_ne h_slope1 h_xu h_slope2 h_x; exact h_y
  · simp only [toPt]
    have hP_ns : W.Nonsingular input_A_x input_A_y :=
      Baseline.Projected.AffineBridge.short_nonsingular Challenge.Specs.ECDSAP256.params _ _ hA
    have hT_ns : W.Nonsingular input_T_x input_T_y :=
      Baseline.Projected.AffineBridge.short_nonsingular Challenge.Specs.ECDSAP256.params _ _ hT
    have h_out_oncurve : OnCurve { x := x_out, y := y_out } :=
      Baseline.Projected.Algebra.elm_output_onCurve curveA curveB _ _ _ _ xu_val x_out y_out l1_val l2_val
        Baseline.Projected.P256Algebra.two_ne_zero Baseline.Projected.P256Algebra.discriminant_ne_zero hA hT
        h_dx1_ne h_slope1 h_xu h_slope2 h_x h_y
    have h_out_ns : W.Nonsingular x_out y_out :=
      Baseline.Projected.AffineBridge.short_nonsingular Challenge.Specs.ECDSAP256.params _ _ h_out_oncurve
    simp only [hA, hT, h_out_oncurve, dif_pos]
    refine Baseline.Projected.AffineBridge.elm_eq_group Challenge.Specs.ECDSAP256.params
      _ _ _ _ xu_val x_out y_out l1_val l2_val
      Baseline.Projected.P256Algebra.two_ne_zero Baseline.Projected.P256Algebra.discriminant_ne_zero hA hT
      h_dx1_ne h_slope1 h_xu h_slope2 h_x h_y

/-- ELM second denominator: if `2A + T ≠ O` then `A.x ≠ (A + T).x`. -/
theorem elm_second_den_ne (Ax Ay Tx Ty l1 xu : Fp)
    (hA : OnCurve ⟨Ax, Ay⟩) (hT : OnCurve ⟨Tx, Ty⟩) (hd : Tx - Ax ≠ 0)
    (h1 : l1 * (Tx - Ax) = Ty - Ay) (h2 : l1 * l1 = Ax + Tx + xu)
    (hne : ¬ 2 • toPt ⟨Ax, Ay⟩ + toPt ⟨Tx, Ty⟩ = 0) : Ax - xu ≠ 0 := by
  intro hx
  have hA' : Ay ^ 2 = Ax ^ 3 + curveA * Ax + curveB := hA
  have hT' : Ty ^ 2 = Tx ^ 3 + curveA * Tx + curveB := hT
  have h3 : l1 * (Ax - xu) = Ay + (l1 * (Ax - xu) - Ay) := by ring
  have hU : (l1 * (Ax - xu) - Ay) ^ 2 = xu ^ 3 + curveA * xu + curveB :=
    Baseline.Projected.Algebra.affine_add_onCurve curveA curveB Ax Ay Tx Ty xu _ l1 hA' hT' hd h1 h2 h3
  have hgrp := Baseline.Projected.AffineBridge.affine_add_eq_group Challenge.Specs.ECDSAP256.params
    Ax Ay Tx Ty xu (l1 * (Ax - xu) - Ay) l1
    (Baseline.Projected.AffineBridge.short_nonsingular _ _ _ hA')
    (Baseline.Projected.AffineBridge.short_nonsingular _ _ _ hT')
    (Baseline.Projected.AffineBridge.short_nonsingular _ _ _ hU) hd h1 h2 h3
  have hxu : xu = Ax := by linear_combination -hx
  have hsq : ((l1 * (Ax - xu) - Ay) - Ay) * ((l1 * (Ax - xu) - Ay) + Ay) = 0 := by
    linear_combination hU - hA' + (xu ^ 2 + xu * Ax + Ax ^ 2 + curveA) * hxu
  rw [toPt, toPt, dif_pos hA, dif_pos hT] at hne
  rcases mul_eq_zero.mp hsq with h | h
  · -- `A + T = A`, so `T = 0`
    have e : (WeierstrassCurve.Affine.Point.some xu (l1 * (Ax - xu) - Ay)
        (Baseline.Projected.AffineBridge.short_nonsingular _ _ _ hU) : W.Point) =
        WeierstrassCurve.Affine.Point.some Ax Ay (Baseline.Projected.AffineBridge.short_nonsingular _ _ _ hA') :=
      (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mpr ⟨hxu, by linear_combination h⟩
    rw [e] at hgrp
    exact WeierstrassCurve.Affine.Point.some_ne_zero _
      ((add_right_inj _).mp (hgrp.symm.trans (add_zero _).symm))
  · -- `A + T = −A`, so `2A + T = 0`
    have e : (WeierstrassCurve.Affine.Point.some xu (l1 * (Ax - xu) - Ay)
        (Baseline.Projected.AffineBridge.short_nonsingular _ _ _ hU) : W.Point) =
        -WeierstrassCurve.Affine.Point.some Ax Ay (Baseline.Projected.AffineBridge.short_nonsingular _ _ _ hA') := by
      rw [WeierstrassCurve.Affine.Point.neg_some]
      exact (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mpr
        ⟨hxu, by simp [WeierstrassCurve.Affine.negY, Baseline.Projected.AffineBridge.W, CurveParameters.toMathlib, hx]⟩
    apply hne
    rw [two_nsmul]
    rw [e] at hgrp
    rw [add_assoc, ← hgrp, add_neg_cancel]

theorem elm_completeness :
    GeneralFormalCircuit.Completeness Fp elm_main elm_ProverAssumptions elm_ProverSpec := by
  circuit_proof_start [elm_main, elm_ProverAssumptions, elm_ProverSpec, nonzero, nonzero_ProverAssumptions]
  obtain ⟨hA, hT, hne, h2A⟩ := h_assumptions
  obtain ⟨hnz, hl1, hxu, hl2, hx, hy⟩ := h_env
  have hd : input_T_x - input_A_x ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨_, hinv⟩ : input_T_x - input_A_x ≠ 0 ∧ (input_T_x - input_A_x) * env.get i₀ = 1 := hnz hd
  have e1 : env.get (i₀ + 1) * (input_T_x - input_A_x) = input_T_y - input_A_y := by
    rw [hl1]; linear_combination (input_T_y - input_A_y) * hinv
  have e2 : env.get (i₀ + 1) * env.get (i₀ + 1) = input_A_x + input_T_x + env.get (i₀ + 1 + 1) := by
    rw [hxu]; ring
  have hden : input_A_x - env.get (i₀ + 1 + 1) ≠ 0 :=
    elm_second_den_ne _ _ _ _ _ _ hA hT hd e1 e2 h2A
  refine ⟨hd, by linear_combination e1, by linear_combination e2, ?_, ?_, ?_⟩
  · rw [hl2, show (env.get (i₀ + 1) + (2 * input_A_y * (input_A_x - env.get (i₀ + 1 + 1))⁻¹ - env.get (i₀ + 1))) *
        (input_A_x - env.get (i₀ + 1 + 1)) - 2 * input_A_y =
        2 * input_A_y * ((input_A_x - env.get (i₀ + 1 + 1))⁻¹ * (input_A_x - env.get (i₀ + 1 + 1))) - 2 * input_A_y
        by ring, inv_mul_cancel₀ hden]
    ring
  · rw [hx]; ring
  · rw [hy]; ring

set_option maxHeartbeats 800000 in
def elm : GeneralFormalCircuit Fp ElmInput Point where
  main := elm_main
  elaborated := elm_elaborated
  Assumptions := elm_Assumptions
  ProverAssumptions := elm_ProverAssumptions
  Spec := elm_Spec
  ProverSpec := elm_ProverSpec
  soundness := elm_soundness
  completeness := elm_completeness

/-! ## elmTo: assertion that target = 2A + T (as `Offset.elmTo`) -/

def elmTo_main (input : Var ElmToInput Fp) : Circuit Fp Unit := do
  let dx1 := input.T.x - input.A.x
  let inv1 ← nonzero dx1
  let l1 ← witnessField (.mul (.expr (input.T.y - input.A.y)) (.expr inv1))
  assertZero (dx1 * l1 - (input.T.y - input.A.y))
  let xu ← witnessField (.sub (.sub (.mul l1 l1) (.expr input.A.x)) (.expr input.T.x))
  assertZero (l1 * l1 - input.A.x - input.T.x - xu)
  let l2 ← witnessField (.sub (.mul (.expr (2 * input.A.y)) (.inv (.expr (input.A.x - xu)))) (.expr l1))
  assertZero ((l1 + l2) * (input.A.x - xu) - 2 * input.A.y)
  assertZero (l2 * l2 - input.A.x - xu - input.target.x)
  assertZero (l2 * (input.A.x - input.target.x) - input.A.y - input.target.y)

@[reducible] instance elmTo_elaborated :
    ElaboratedCircuit Fp ElmToInput unit elmTo_main := by elaborate_circuit

def elmTo_Assumptions (input : ElmToInput Fp) (_ : ProverData Fp) : Prop :=
  OnCurve input.A ∧ OnCurve input.T

def elmTo_ProverAssumptions (input : ElmToInput Fp) (_ : ProverData Fp) (_ : ProverHint Fp) : Prop :=
  OnCurve input.A ∧ OnCurve input.T ∧ input.T.x ≠ input.A.x ∧ OnCurve input.target ∧ toPt input.target = 2 • toPt input.A + toPt input.T

def elmTo_Spec (input : ElmToInput Fp) (_ : unit Fp) (_ : ProverData Fp) : Prop :=
  OnCurve input.target ∧ toPt input.target = 2 • toPt input.A + toPt input.T

def elmTo_ProverSpec (_ : ElmToInput Fp) (_ : unit Fp) (_ : ProverHint Fp) : Prop :=
  True

theorem elmTo_soundness :
    GeneralFormalCircuit.Soundness Fp elmTo_main elmTo_Assumptions elmTo_Spec := by
  circuit_proof_start [elmTo_main, elmTo_Assumptions, elmTo_Spec, nonzero, nonzero_Spec]
  obtain ⟨hA, hT⟩ := h_assumptions
  set l1_val := env.get (i₀ + 1)
  set xu_val := env.get (i₀ + 2)
  set l2_val := env.get (i₀ + 3)
  obtain ⟨⟨h_dx1_ne, _⟩, h1, h2, h3, h4, h5⟩ := h_holds
  have h_tx_ne_ax : input_T_x ≠ input_A_x := fun h => h_dx1_ne (by rw [h]; exact sub_self _)
  have h_slope1 : l1_val * (input_T_x - input_A_x) = input_T_y - input_A_y := by
    linear_combination h1
  have h_xu : l1_val * l1_val = input_A_x + input_T_x + xu_val := by
    linear_combination h2
  have h_slope2 : (l1_val + l2_val) * (input_A_x - xu_val) = 2 * input_A_y := by
    linear_combination h3
  have h_tx_eq : l2_val * l2_val = input_A_x + xu_val + input_target_x := by
    linear_combination h4
  have h_ty_eq : l2_val * (input_A_x - input_target_x) = input_A_y + input_target_y := by
    linear_combination h5
  refine ⟨?_, ?_⟩
  · show OnCurve { x := input_target_x, y := input_target_y }
    apply Baseline.Projected.Algebra.elm_output_onCurve curveA curveB input_A_x input_A_y input_T_x input_T_y
      xu_val input_target_x input_target_y l1_val l2_val
      Baseline.Projected.P256Algebra.two_ne_zero Baseline.Projected.P256Algebra.discriminant_ne_zero hA hT
      h_dx1_ne h_slope1 h_xu h_slope2 h_tx_eq (by linear_combination h_ty_eq)
  · simp only [toPt]
    have hA_ns : W.Nonsingular input_A_x input_A_y :=
      Baseline.Projected.AffineBridge.short_nonsingular Challenge.Specs.ECDSAP256.params _ _ hA
    have hT_ns : W.Nonsingular input_T_x input_T_y :=
      Baseline.Projected.AffineBridge.short_nonsingular Challenge.Specs.ECDSAP256.params _ _ hT
    have h_out_oncurve : OnCurve { x := input_target_x, y := input_target_y } :=
      Baseline.Projected.Algebra.elm_output_onCurve curveA curveB input_A_x input_A_y input_T_x input_T_y
        xu_val input_target_x input_target_y l1_val l2_val
        Baseline.Projected.P256Algebra.two_ne_zero Baseline.Projected.P256Algebra.discriminant_ne_zero hA hT
        h_dx1_ne h_slope1 h_xu h_slope2 h_tx_eq (by linear_combination h_ty_eq)
    have h_out_ns : W.Nonsingular input_target_x input_target_y :=
      Baseline.Projected.AffineBridge.short_nonsingular Challenge.Specs.ECDSAP256.params _ _ h_out_oncurve
    simp only [hA, hT, h_out_oncurve, dif_pos]
    exact Baseline.Projected.AffineBridge.elm_eq_group Challenge.Specs.ECDSAP256.params
      input_A_x input_A_y input_T_x input_T_y xu_val input_target_x input_target_y l1_val l2_val
      Baseline.Projected.P256Algebra.two_ne_zero Baseline.Projected.P256Algebra.discriminant_ne_zero hA hT
      h_dx1_ne h_slope1 h_xu h_slope2 h_tx_eq (by linear_combination h_ty_eq)

theorem elmTo_completeness :
    GeneralFormalCircuit.Completeness Fp elmTo_main elmTo_ProverAssumptions elmTo_ProverSpec := by
  circuit_proof_start [elmTo_main, elmTo_ProverAssumptions, elmTo_ProverSpec, nonzero, nonzero_ProverAssumptions]
  obtain ⟨hA, hT, hne, hS, htgt⟩ := h_assumptions
  obtain ⟨hnz, hl1, hxu, hl2⟩ := h_env
  have hd : input_T_x - input_A_x ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨_, hinv⟩ : input_T_x - input_A_x ≠ 0 ∧ (input_T_x - input_A_x) * env.get i₀ = 1 := hnz hd
  have e1 : env.get (i₀ + 1) * (input_T_x - input_A_x) = input_T_y - input_A_y := by
    rw [hl1]; linear_combination (input_T_y - input_A_y) * hinv
  have e2 : env.get (i₀ + 1) * env.get (i₀ + 1) = input_A_x + input_T_x + env.get (i₀ + 1 + 1) := by
    rw [hxu]; ring
  have h2A : ¬ 2 • toPt ⟨input_A_x, input_A_y⟩ + toPt ⟨input_T_x, input_T_y⟩ = 0 := by
    rw [← htgt, toPt, dif_pos hS]
    exact WeierstrassCurve.Affine.Point.some_ne_zero _
  have hden : input_A_x - env.get (i₀ + 1 + 1) ≠ 0 :=
    elm_second_den_ne _ _ _ _ _ _ hA hT hd e1 e2 h2A
  have e3 : (env.get (i₀ + 1) + env.get (i₀ + 1 + 1 + 1)) * (input_A_x - env.get (i₀ + 1 + 1)) = 2 * input_A_y := by
    rw [hl2, show (env.get (i₀ + 1) + (2 * input_A_y * (input_A_x - env.get (i₀ + 1 + 1))⁻¹ - env.get (i₀ + 1))) *
        (input_A_x - env.get (i₀ + 1 + 1)) =
        2 * input_A_y * ((input_A_x - env.get (i₀ + 1 + 1))⁻¹ * (input_A_x - env.get (i₀ + 1 + 1)))
        by ring, inv_mul_cancel₀ hden]
    ring
  set l1 := env.get (i₀ + 1)
  set xu := env.get (i₀ + 1 + 1)
  set l2 := env.get (i₀ + 1 + 1 + 1)
  have e4 : l2 * l2 = input_A_x + xu + (l2 * l2 - input_A_x - xu) := by ring
  have e5 : l2 * (input_A_x - (l2 * l2 - input_A_x - xu)) =
      (l2 * (input_A_x - (l2 * l2 - input_A_x - xu)) - input_A_y) + input_A_y := by ring
  have hC : OnCurve ⟨l2 * l2 - input_A_x - xu, l2 * (input_A_x - (l2 * l2 - input_A_x - xu)) - input_A_y⟩ :=
    Baseline.Projected.Algebra.elm_output_onCurve curveA curveB _ _ _ _ xu _ _ l1 l2
      Baseline.Projected.P256Algebra.two_ne_zero Baseline.Projected.P256Algebra.discriminant_ne_zero hA hT
      hd e1 e2 e3 e4 e5
  have hg := Baseline.Projected.AffineBridge.elm_eq_group Challenge.Specs.ECDSAP256.params
      _ _ _ _ xu _ _ l1 l2
      Baseline.Projected.P256Algebra.two_ne_zero Baseline.Projected.P256Algebra.discriminant_ne_zero hA hT
      hd e1 e2 e3 e4 e5
  simp only [toPt, hA, hT, hS, dif_pos] at htgt
  have heq := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp (hg.trans htgt.symm)
  obtain ⟨hxe, hye⟩ := heq
  refine ⟨hd, by linear_combination e1, by linear_combination e2, by linear_combination e3,
    by linear_combination hxe, by linear_combination hye + l2 * hxe⟩

set_option maxHeartbeats 2000000 in
def elmTo : GeneralFormalCircuit Fp ElmToInput unit where
  main := elmTo_main
  elaborated := elmTo_elaborated
  Assumptions := elmTo_Assumptions
  ProverAssumptions := elmTo_ProverAssumptions
  Spec := elmTo_Spec
  ProverSpec := elmTo_ProverSpec
  soundness := elmTo_soundness
  completeness := elmTo_completeness

/-! ## originalTable: the Longfellow table checks (`ValidPreComputationExact`), as `Offset.originalTable`

`Baseline.addE` with `Z1 = Z2 = 1` uses five products `t0 = X1 X2`, `t1 = Y1 Y2`,
`t3p = (X1+Y1)(X2+Y2)`, `t4p = (X1+1)(X2+1)`, `t5p = (Y1+1)(Y2+1)`. When one point is the
constant generator these products are linear (no wire); for `R + Q` each is a `mulWire`.
Everything else is affine in the products, and the outputs are
`X3 = t3 X3b − t5 t4b`, `Y3 = X3b Z3c + t1b t4b`, `Z3 = t5 Z3c + t3 t1b`. -/

/-- The affine pieces of Longfellow's `addE` (Z1 = Z2 = 1), from its five products. -/
structure AddEParts (F : Type) where
  t3 : F
  t5 : F
  X3b : F
  Z3c : F
  t1b : F
  t4b : F
  deriving ProvableStruct

def addEParts {R : Type} [Add R] [Sub R] [Mul R] [OfNat R 1] (a b : R) (t0 t1 t3p t4p t5p : R) :
    AddEParts R :=
  let t3 := t3p - (t0 + t1)
  let t4 := t4p - (t0 + 1)
  let t5 := t5p - (t1 + 1)
  let k3b := b + b + b
  let Z3b := k3b * 1 + a * t4
  { t3, t5, X3b := t1 - Z3b, Z3c := t1 + Z3b,
    t1b := t0 + t0 + t0 + a * 1, t4b := k3b * t4 + a * (t0 - a * 1) }

/-- The projective sum encoded by the pieces. -/
def AddEParts.X3 {R : Type} [CommRing R] (p : AddEParts R) : R := p.t3 * p.X3b - p.t5 * p.t4b
def AddEParts.Y3 {R : Type} [CommRing R] (p : AddEParts R) : R := p.X3b * p.Z3c + p.t1b * p.t4b
def AddEParts.Z3 {R : Type} [CommRing R] (p : AddEParts R) : R := p.t5 * p.Z3c + p.t3 * p.t1b

structure PointEqInput (F : Type) where
  t3 : F
  t5 : F
  X3b : F
  Z3c : F
  t1b : F
  t4b : F
  px : F
  py : F
  deriving ProvableStruct

def PointEqInput.parts {F : Type} (i : PointEqInput F) : AddEParts F :=
  ⟨i.t3, i.t5, i.X3b, i.Z3c, i.t1b, i.t4b⟩

def PointEqInput.of {F : Type} (p : AddEParts F) (px py : F) : PointEqInput F :=
  ⟨p.t3, p.t5, p.X3b, p.Z3c, p.t1b, p.t4b, px, py⟩

/-- `Baseline.pointEquality` on an `addE` output: `X3 = Z3 px`, `Y3 = Z3 py` (6 wires, 8 rows). -/
def pointEq_main (input : Var PointEqInput Fp) : Circuit Fp Unit := do
  let p := input
  let z1 ← mulWire { a := p.t5, b := p.Z3c }
  let z2 ← mulWire { a := p.t3, b := p.t1b }
  let z : Expression Fp := z1 + z2
  let w1 ← mulWire { a := p.t5, b := p.t4b }
  let w2 ← mulWire { a := z, b := input.px }
  assertZero (p.t3 * p.X3b - w1 - w2)
  let w3 ← mulWire { a := p.t1b, b := p.t4b }
  let w4 ← mulWire { a := z, b := input.py }
  assertZero (p.X3b * p.Z3c + w3 - w4)

@[reducible] instance pointEq_elaborated :
    ElaboratedCircuit Fp PointEqInput unit pointEq_main := by elaborate_circuit

def pointEq_Spec (input : PointEqInput Fp) : Prop :=
  IsPointEquality ⟨input.parts.X3, input.parts.Y3, input.parts.Z3⟩ input.px input.py

theorem pointEq_soundness :
    FormalAssertion.Soundness Fp pointEq_main (fun _ => True) pointEq_Spec := by
  circuit_proof_start [pointEq_main, pointEq_Spec, mulWire, mulWire_Spec, IsPointEquality,
    PointEqInput.parts, AddEParts.X3, AddEParts.Y3, AddEParts.Z3]
  rcases h_input with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h_holds
  rw [h1, h2] at h4 h7
  rw [h3, h4] at h5
  rw [h6, h7] at h8
  constructor
  · linear_combination h5
  · linear_combination h8

theorem pointEq_completeness :
    FormalAssertion.Completeness Fp pointEq_main (fun _ => True) pointEq_Spec := by
  circuit_proof_start [pointEq_main, pointEq_Spec, mulWire, mulWire_Spec, IsPointEquality,
    PointEqInput.parts, AddEParts.X3, AddEParts.Y3, AddEParts.Z3]
  rcases h_input with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h_env
  obtain ⟨hx, hy⟩ := h_spec
  rw [h1, h2] at h4 h6
  rw [h3, h4, h5, h6]
  constructor
  · linear_combination hx
  · linear_combination hy

def pointEq : FormalAssertion Fp PointEqInput where
  main := pointEq_main
  elaborated := pointEq_elaborated
  Spec := pointEq_Spec
  soundness := pointEq_soundness
  completeness := pointEq_completeness

/-- Generator coordinates as constants. -/
abbrev genX : Fp := Challenge.Specs.ECDSAP256.params.gx
abbrev genY : Fp := Challenge.Specs.ECDSAP256.params.gy

/-- Pieces of `addE (X1,Y1,1) (X2,Y2,1)` when the products cost nothing (one point constant). -/
def addEPartsLinear (X1 Y1 X2 Y2 : Expression Fp) : AddEParts (Expression Fp) :=
  addEParts (.const curveA) (.const curveB)
    (X1 * X2) (Y1 * Y2) ((X1 + Y1) * (X2 + Y2)) ((X1 + 1) * (X2 + 1)) ((Y1 + 1) * (Y2 + 1))

def originalTable_main (input : Var OriginalTableInput Fp) : Circuit Fp Unit := do
  let gx : Expression Fp := .const genX
  let gy : Expression Fp := .const genY
  let pre := input.pre
  -- G + Q → pre0, pre1
  pointEq (.of (addEPartsLinear gx gy input.Q.x input.Q.y) pre[0] pre[1])
  -- R + G → pre2, pre3
  pointEq (.of (addEPartsLinear input.R.x input.R.y gx gy) pre[2] pre[3])
  -- R + Q → pre4, pre5 (five product wires)
  let t0 ← mulWire { a := input.R.x, b := input.Q.x }
  let t1 ← mulWire { a := input.R.y, b := input.Q.y }
  let t3p ← mulWire { a := input.R.x + input.R.y, b := input.Q.x + input.Q.y }
  let t4p ← mulWire { a := input.R.x + 1, b := input.Q.x + 1 }
  let t5p ← mulWire { a := input.R.y + 1, b := input.Q.y + 1 }
  pointEq (.of (addEParts (.const curveA) (.const curveB) t0 t1 t3p t4p t5p) pre[4] pre[5])
  -- G + (pre4, pre5) → pre6, pre7
  pointEq (.of (addEPartsLinear gx gy pre[4] pre[5]) pre[6] pre[7])

@[reducible] instance originalTable_elaborated :
    ElaboratedCircuit Fp OriginalTableInput unit originalTable_main := by elaborate_circuit

/-- Frozen Spec: Longfellow's exact table relation, from the vendored definition. -/
def originalTable_Spec (input : OriginalTableInput Fp) : Prop :=
  ValidPreComputationExact ({ X := input.Q.x, Y := input.Q.y } : AffinePoint Fp) input.R.x input.R.y
    input.pre.toList Challenge.Specs.ECDSAP256.params

theorem originalTable_soundness :
    FormalAssertion.Soundness Fp originalTable_main (fun _ => True) originalTable_Spec := by
  circuit_proof_start [originalTable_main, originalTable_Spec, pointEq, pointEq_Spec,
    mulWire, mulWire_Spec]
  -- `addE` of two affine points is the projective point encoded by `addEParts`
  have hco : ∀ X1 Y1 X2 Y2 : Fp,
      addE ({ X := X1, Y := Y1 } : AffinePoint Fp).toProjective
        ({ X := X2, Y := Y2 } : AffinePoint Fp).toProjective Challenge.Specs.ECDSAP256.params =
      ⟨(addEParts curveA curveB (X1 * X2) (Y1 * Y2) ((X1 + Y1) * (X2 + Y2)) ((X1 + 1) * (X2 + 1))
          ((Y1 + 1) * (Y2 + 1))).X3,
       (addEParts curveA curveB (X1 * X2) (Y1 * Y2) ((X1 + Y1) * (X2 + Y2)) ((X1 + 1) * (X2 + 1))
          ((Y1 + 1) * (Y2 + 1))).Y3,
       (addEParts curveA curveB (X1 * X2) (Y1 * Y2) ((X1 + Y1) * (X2 + Y2)) ((X1 + 1) * (X2 + 1))
          ((Y1 + 1) * (Y2 + 1))).Z3⟩ := by
    intro X1 Y1 X2 Y2
    simp only [addE, addEParts, AddEParts.X3, AddEParts.Y3, AddEParts.Z3, ProjectivePoint.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := h_input
  obtain ⟨h0, h1, ht0, ht1, ht3, ht4, ht5, h2, h3⟩ := h_holds
  have hg : ∀ i (hi : i < 8),
      (Vector.map (Expression.eval env) input_var_pre).toList.getD i 0 =
        Expression.eval env input_var_pre[i] := by
    intro i hi; simp [hi]
  simp only [ValidPreComputationExact]
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · rw [hg 0 (by norm_num), hg 1 (by norm_num), hco]
    obtain ⟨hx, hy⟩ := h0
    simp only [IsPointEquality, PointEqInput.parts, PointEqInput.of, addEPartsLinear, addEParts,
      AddEParts.X3, AddEParts.Y3, AddEParts.Z3, circuit_norm] at hx hy ⊢
    exact ⟨by linear_combination hx, by linear_combination hy⟩
  · rw [hg 2 (by norm_num), hg 3 (by norm_num), hco]
    obtain ⟨hx, hy⟩ := h1
    simp only [IsPointEquality, PointEqInput.parts, PointEqInput.of, addEPartsLinear, addEParts,
      AddEParts.X3, AddEParts.Y3, AddEParts.Z3, circuit_norm] at hx hy ⊢
    exact ⟨by linear_combination hx, by linear_combination hy⟩
  · rw [hg 4 (by norm_num), hg 5 (by norm_num), hco]
    obtain ⟨hx, hy⟩ := h2
    simp only [IsPointEquality, PointEqInput.parts, PointEqInput.of, addEParts,
      AddEParts.X3, AddEParts.Y3, AddEParts.Z3, circuit_norm] at hx hy ht0 ht1 ht3 ht4 ht5 ⊢
    rw [ht0, ht1, ht3, ht4, ht5] at hx hy
    exact ⟨by linear_combination hx, by linear_combination hy⟩
  · rw [hg 4 (by norm_num), hg 5 (by norm_num), hg 6 (by norm_num), hg 7 (by norm_num), hco]
    obtain ⟨hx, hy⟩ := h3
    simp only [IsPointEquality, PointEqInput.parts, PointEqInput.of, addEPartsLinear, addEParts,
      AddEParts.X3, AddEParts.Y3, AddEParts.Z3, circuit_norm] at hx hy ⊢
    exact ⟨by linear_combination hx, by linear_combination hy⟩

theorem originalTable_completeness :
    FormalAssertion.Completeness Fp originalTable_main (fun _ => True) originalTable_Spec := by
  circuit_proof_start [originalTable_main, originalTable_Spec, pointEq, pointEq_Spec,
    mulWire, mulWire_Spec]
  have hco : ∀ X1 Y1 X2 Y2 : Fp,
      addE ({ X := X1, Y := Y1 } : AffinePoint Fp).toProjective
        ({ X := X2, Y := Y2 } : AffinePoint Fp).toProjective Challenge.Specs.ECDSAP256.params =
      ⟨(addEParts curveA curveB (X1 * X2) (Y1 * Y2) ((X1 + Y1) * (X2 + Y2)) ((X1 + 1) * (X2 + 1))
          ((Y1 + 1) * (Y2 + 1))).X3,
       (addEParts curveA curveB (X1 * X2) (Y1 * Y2) ((X1 + Y1) * (X2 + Y2)) ((X1 + 1) * (X2 + 1))
          ((Y1 + 1) * (Y2 + 1))).Y3,
       (addEParts curveA curveB (X1 * X2) (Y1 * Y2) ((X1 + Y1) * (X2 + Y2)) ((X1 + 1) * (X2 + 1))
          ((Y1 + 1) * (Y2 + 1))).Z3⟩ := by
    intro X1 Y1 X2 Y2
    simp only [addE, addEParts, AddEParts.X3, AddEParts.Y3, AddEParts.Z3, ProjectivePoint.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := h_input
  obtain ⟨ht0, ht1, ht3, ht4, ht5⟩ := h_env
  have hg : ∀ i (hi : i < 8),
      (Vector.map (Expression.eval env.toEnvironment) input_var_pre).toList.getD i 0 =
        Expression.eval env.toEnvironment input_var_pre[i] := by
    intro i hi; simp [hi]
  simp only [ValidPreComputationExact] at h_spec
  obtain ⟨-, s0, s1, s2, s3⟩ := h_spec
  rw [hg 0 (by norm_num), hg 1 (by norm_num), hco] at s0
  rw [hg 2 (by norm_num), hg 3 (by norm_num), hco] at s1
  rw [hg 4 (by norm_num), hg 5 (by norm_num), hco] at s2
  rw [hg 4 (by norm_num), hg 5 (by norm_num), hg 6 (by norm_num), hg 7 (by norm_num), hco] at s3
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨hx, hy⟩ := s0
    simp only [IsPointEquality, PointEqInput.parts, PointEqInput.of, addEPartsLinear, addEParts,
      AddEParts.X3, AddEParts.Y3, AddEParts.Z3, circuit_norm] at hx hy ⊢
    exact ⟨by linear_combination hx, by linear_combination hy⟩
  · obtain ⟨hx, hy⟩ := s1
    simp only [IsPointEquality, PointEqInput.parts, PointEqInput.of, addEPartsLinear, addEParts,
      AddEParts.X3, AddEParts.Y3, AddEParts.Z3, circuit_norm] at hx hy ⊢
    exact ⟨by linear_combination hx, by linear_combination hy⟩
  · obtain ⟨hx, hy⟩ := s2
    simp only [IsPointEquality, PointEqInput.parts, PointEqInput.of, addEParts,
      AddEParts.X3, AddEParts.Y3, AddEParts.Z3, circuit_norm] at hx hy ht0 ht1 ht3 ht4 ht5 ⊢
    rw [ht0, ht1, ht3, ht4, ht5]
    exact ⟨by linear_combination hx, by linear_combination hy⟩
  · obtain ⟨hx, hy⟩ := s3
    simp only [IsPointEquality, PointEqInput.parts, PointEqInput.of, addEPartsLinear, addEParts,
      AddEParts.X3, AddEParts.Y3, AddEParts.Z3, circuit_norm] at hx hy ⊢
    exact ⟨by linear_combination hx, by linear_combination hy⟩

def originalTable : FormalAssertion Fp OriginalTableInput where
  main := originalTable_main
  elaborated := originalTable_elaborated
  Spec := originalTable_Spec
  soundness := originalTable_soundness
  completeness := originalTable_completeness

/-! ## ltOrder: `Σ bits·2^k ≤ n − 1`, as `Optimized.assertLtOrder` (34 zero runs, one row each) -/

structure QuotRowInput (F : Type) where
  missing : F
  sum : F
  deriving ProvableStruct

/-- One zero run: `missing * q = sum`, honest `q = sum * missing⁻¹`. -/
def quotRow_main (input : Var QuotRowInput Fp) : Circuit Fp Unit := do
  let missing : Expression Fp := input.missing
  let sum : Expression Fp := input.sum
  let q ← witnessField (Witgen.FExpr.expr sum * (Witgen.FExpr.expr missing)⁻¹)
  assertZero (missing * q - sum)

@[reducible] instance quotRow_elaborated :
    ElaboratedCircuit Fp QuotRowInput unit quotRow_main := by elaborate_circuit

def quotRow_Spec (input : QuotRowInput Fp) (_ : unit Fp) (_ : ProverData Fp) : Prop :=
  input.missing = 0 → input.sum = 0

def quotRow_ProverAssumptions (input : QuotRowInput Fp) (_ : ProverData Fp) (_ : ProverHint Fp) :
    Prop :=
  input.missing = 0 → input.sum = 0

theorem quotRow_soundness :
    GeneralFormalCircuit.Soundness Fp quotRow_main (fun _ _ => True) quotRow_Spec := by
  circuit_proof_start [quotRow_main, quotRow_Spec]
  intro hm
  rw [hm, zero_mul, zero_sub, neg_eq_zero] at h_holds
  exact h_holds

theorem quotRow_completeness :
    GeneralFormalCircuit.Completeness (Output := unit) Fp quotRow_main quotRow_ProverAssumptions
      (fun _ _ _ => True) := by
  circuit_proof_start [quotRow_main, quotRow_ProverAssumptions]
  rcases h_input with ⟨rfl, rfl⟩
  rw [h_env]
  by_cases hm : Expression.eval env.toEnvironment input_var_missing = 0
  · rw [hm, zero_mul, zero_sub, neg_eq_zero]
    exact h_assumptions hm
  · field_simp
    ring

def quotRow : GeneralFormalCircuit Fp QuotRowInput unit where
  main := quotRow_main
  elaborated := quotRow_elaborated
  Spec := quotRow_Spec
  ProverAssumptions := quotRow_ProverAssumptions
  soundness := quotRow_soundness
  completeness := quotRow_completeness

/-- The 34 zero runs `(hi, lo)` of `n − 1`, MSB first (checked against `Optimized.boundRuns`
by the `#guard` below). -/
def zeroRunBounds : Vector (ℕ × ℕ) 34 := #v[(223, 192), (126, 126), (121, 120), (116, 115),
  (112, 112), (106, 106), (104, 104), (102, 102), (100, 100), (97, 97), (94, 94), (92, 91),
  (87, 85), (83, 83), (78, 77), (72, 72), (70, 67), (65, 64), (59, 58), (54, 54), (50, 49),
  (45, 44), (42, 42), (40, 40), (37, 34), (32, 32), (25, 23), (20, 18), (15, 14), (12, 11),
  (9, 9), (7, 7), (5, 5), (3, 0)]

/-- Bit `k` of `n − 1`. -/
def orderBit (k : ℕ) : Bool := (Challenge.Specs.ECDSAP256.n - 1).testBit k

/-- Row of zero run `(hi, lo)`: `missing` counts the absent ONE bits of `n − 1` above `hi`,
`sum` is the bit sum of the run. -/
def ltRow (bits : Vector (Expression Fp) 256) (r : ℕ × ℕ) : Var QuotRowInput Fp :=
  { missing := ((List.range 256).filter (fun k => r.1 < k ∧ orderBit k)).foldl
      (fun s k => s + ((1 : Expression Fp) - bits[k]!)) (0 : Expression Fp),
    sum := ((List.range (r.1 - r.2 + 1)).map (fun j => r.1 - j)).foldl
      (fun s k => s + bits[k]!) (0 : Expression Fp) }

#guard zeroRunBounds.toList ==
  (Optimized.boundRuns.filter (fun r => !r.2.2)).map (fun r => (r.1, r.2.1))

def ltOrder_main (input : Var LtOrderInput Fp) : Circuit Fp Unit :=
  Circuit.forEach (zeroRunBounds.map (ltRow input.bits)) fun r => quotRow r

@[reducible] instance ltOrder_elaborated :
    ElaboratedCircuit Fp LtOrderInput unit ltOrder_main := by elaborate_circuit

def ltOrder_Assumptions (input : LtOrderInput Fp) : Prop := ∀ k : Fin 256, IsBool input.bits[k]

/-- Frozen Spec: the bits encode a number at most `n − 1`. -/
def ltOrder_Spec (input : LtOrderInput Fp) : Prop :=
  (∑ k : Fin 256, input.bits[k].val * 2 ^ k.val) ≤ Challenge.Specs.ECDSAP256.n - 1

theorem ltOrder_soundness :
    FormalAssertion.Soundness Fp ltOrder_main ltOrder_Assumptions ltOrder_Spec := by
  circuit_proof_start [ltOrder_main, ltOrder_Spec, ltOrder_Assumptions, quotRow, quotRow_Spec]
  subst h_input
  have hbridge : ∀ r : ℕ × ℕ, r.1 < 256 →
      (ProvableStruct.eval env (ltRow input_var_bits r)).missing =
        Solution.Projected.missing r (fun k : Fin 256 => Expression.eval env input_var_bits[k]) ∧
      (ProvableStruct.eval env (ltRow input_var_bits r)).sum =
        Solution.Projected.sum r (fun k : Fin 256 => Expression.eval env input_var_bits[k]) := by
    intro r hr
    set b : Fin 256 → Fp := fun k => Expression.eval env input_var_bits[k] with hb_def
    have hfold : ∀ (l : List ℕ) (g : ℕ → Expression Fp) (a : Expression Fp),
        Expression.eval env (l.foldl (fun s k => s + g k) a) =
          Expression.eval env a + (l.map fun k => Expression.eval env (g k)).sum := by
      intro l
      induction l with
      | nil => intro g a; simp
      | cons x xs ih =>
        intro g a
        rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
        simp only [circuit_norm]
        ring
    have hbit : ∀ k < 256, Expression.eval env input_var_bits[k]! = Solution.Projected.bAt b k := by
      intro k hk
      simp [Solution.Projected.bAt, hk, b]
    constructor
    · simp only [ltRow, circuit_norm]
      rw [hfold]
      have hf : List.filter (fun k => decide (r.1 < k ∧ orderBit k = true)) (List.range 256) =
          Solution.Projected.onesAbove r.1 := by
        unfold Solution.Projected.onesAbove
        congr 1; funext k
        simp only [orderBit, Solution.Projected.nm1Bit]
        by_cases h : r.1 < k <;> simp [h]
      rw [hf]
      simp only [Solution.Projected.missing, circuit_norm, zero_add]
      congr 1
      apply List.map_congr_left
      intro k hk
      have hk' := ((Solution.Projected.mem_onesAbove r.1 k).mp hk).1
      rw [← hbit k hk']
    · simp only [ltRow, circuit_norm]
      rw [hfold]
      simp only [Solution.Projected.sum, Solution.Projected.runPositions, circuit_norm, zero_add]
      congr 1
      apply List.map_congr_left
      intro k hk
      simp only [List.mem_map, List.mem_range] at hk
      obtain ⟨j, _, rfl⟩ := hk
      exact hbit _ (by omega)
  set b : Fin 256 → Fp := fun k => Expression.eval env input_var_bits[k] with hb_def
  have hb : ∀ k, b k = 0 ∨ b k = 1 := by
    intro k
    have := h_assumptions k
    simp only [IsBool, Vector.getElem_map] at this
    exact this
  have hruns : zeroRunBounds.toList = Solution.Projected.zeroRuns := by decide +kernel
  have hmem : ∀ i : Fin 34, zeroRunBounds[i] ∈ Solution.Projected.zeroRuns := by
    intro i; rw [← hruns]; simp
  have hlt : ∀ i : Fin 34, zeroRunBounds[i].1 < 256 :=
    fun i => (Solution.Projected.zeroRuns_bounds _ (hmem i)).2
  have rows : ∀ run ∈ Solution.Projected.zeroRuns,
      Solution.Projected.missing run b = 0 → Solution.Projected.sum run b = 0 := by
    intro run hrun
    rw [← hruns] at hrun
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrun
    have hi' : i < 34 := by simpa using hi
    have h := h_holds ⟨i, hi'⟩
    have hlt' : (zeroRunBounds[i]'hi').1 < 256 := hlt ⟨i, hi'⟩
    obtain ⟨hm, hs⟩ := hbridge _ hlt'
    simp only [Vector.getElem_toList]
    rw [hm, hs] at h
    exact h
  have key := (Solution.Projected.ltOrder_iff b hb).mp
    (fun run hr => (Optimized.quotient_gate _ _).mpr (rows run hr))
  simp only [Vector.getElem_map]
  exact key

theorem ltOrder_completeness :
    FormalAssertion.Completeness Fp ltOrder_main ltOrder_Assumptions ltOrder_Spec := by
  circuit_proof_start [ltOrder_main, ltOrder_Spec, ltOrder_Assumptions, quotRow,
    quotRow_ProverAssumptions]
  subst h_input
  generalize env.toEnvironment = E at *
  revert h_spec
  have hbridge : ∀ r : ℕ × ℕ, r.1 < 256 →
      (ProvableStruct.eval E (ltRow input_var_bits r)).missing =
        Solution.Projected.missing r (fun k : Fin 256 => Expression.eval E input_var_bits[k]) ∧
      (ProvableStruct.eval E (ltRow input_var_bits r)).sum =
        Solution.Projected.sum r (fun k : Fin 256 => Expression.eval E input_var_bits[k]) := by
    intro r hr
    set b : Fin 256 → Fp := fun k => Expression.eval E input_var_bits[k] with hb_def
    have hfold : ∀ (l : List ℕ) (g : ℕ → Expression Fp) (a : Expression Fp),
        Expression.eval E (l.foldl (fun s k => s + g k) a) =
          Expression.eval E a + (l.map fun k => Expression.eval E (g k)).sum := by
      intro l
      induction l with
      | nil => intro g a; simp
      | cons x xs ih =>
        intro g a
        rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
        simp only [circuit_norm]
        ring
    have hbit : ∀ k < 256, Expression.eval E input_var_bits[k]! = Solution.Projected.bAt b k := by
      intro k hk
      simp [Solution.Projected.bAt, hk, b]
    constructor
    · simp only [ltRow, circuit_norm]
      rw [hfold]
      have hf : List.filter (fun k => decide (r.1 < k ∧ orderBit k = true)) (List.range 256) =
          Solution.Projected.onesAbove r.1 := by
        unfold Solution.Projected.onesAbove
        congr 1; funext k
        simp only [orderBit, Solution.Projected.nm1Bit]
        by_cases h : r.1 < k <;> simp [h]
      rw [hf]
      simp only [Solution.Projected.missing, circuit_norm, zero_add]
      congr 1
      apply List.map_congr_left
      intro k hk
      have hk' := ((Solution.Projected.mem_onesAbove r.1 k).mp hk).1
      rw [← hbit k hk']
    · simp only [ltRow, circuit_norm]
      rw [hfold]
      simp only [Solution.Projected.sum, Solution.Projected.runPositions, circuit_norm, zero_add]
      congr 1
      apply List.map_congr_left
      intro k hk
      simp only [List.mem_map, List.mem_range] at hk
      obtain ⟨j, _, rfl⟩ := hk
      exact hbit _ (by omega)
  set b : Fin 256 → Fp := fun k => Expression.eval E input_var_bits[k] with hb_def
  have hb : ∀ k, b k = 0 ∨ b k = 1 := by
    intro k
    have := h_assumptions k
    simp only [IsBool, Vector.getElem_map] at this
    exact this
  have hruns : zeroRunBounds.toList = Solution.Projected.zeroRuns := by decide +kernel
  have hmem : ∀ i : Fin 34, zeroRunBounds[i] ∈ Solution.Projected.zeroRuns := by
    intro i; rw [← hruns]; simp
  have hlt : ∀ i : Fin 34, zeroRunBounds[i].1 < 256 :=
    fun i => (Solution.Projected.zeroRuns_bounds _ (hmem i)).2
  intro h_spec
  have hspec : (∑ k : Fin 256, (b k).val * 2 ^ k.val) ≤ Challenge.Specs.ECDSAP256.n - 1 := by
    simp only [Vector.getElem_map] at h_spec
    exact h_spec
  have rows := (Solution.Projected.ltOrder_iff b hb).mpr hspec
  intro i
  have hlt' : (zeroRunBounds[i.val]'i.isLt).1 < 256 := hlt i
  have hmem' : (zeroRunBounds[i.val]'i.isLt) ∈ Solution.Projected.zeroRuns := hmem i
  obtain ⟨hm, hs⟩ := hbridge _ hlt'
  rw [hm, hs]
  exact (Optimized.quotient_gate _ _).mp (rows _ hmem')

def ltOrder : FormalAssertion Fp LtOrderInput where
  main := ltOrder_main
  elaborated := ltOrder_elaborated
  Assumptions := ltOrder_Assumptions
  Spec := ltOrder_Spec
  soundness := ltOrder_soundness
  completeness := ltOrder_completeness

end Solution.Projected.Gadgets
