import Solution.Projected.Hint
import Solution.Projected.Constants
import Solution.Projected.Math.GroupSpec
import ECDSA.Ecdsa

/-! Proof-friendly gadgets for the projected-signature circuit.
Each gadget body is operation-for-operation identical to the experimental
`Baseline.Projected.Offset` circuit. The frozen `Spec` definitions below are
the T0.2/S2 *statement shapes* consumed by the G-milestones; none of them is a
proven claim about a gadget body (see the checklist at the end of this file). -/
namespace Solution.Projected

/-- Explicit product wire: 1 allocation + 1 row. -/
def mulWire (a b : E) : C E := do
  let w ← Circuit.witnessField (.mul a b)
  Circuit.assertZero (pm a b - w)
  pure w

def nonzero (x : E) : C E := do
  let inv ← Circuit.witnessField (.inv (.expr x))
  Circuit.assertZero (pm x inv - cst 1)
  pure inv

def affAdd (p q : Point E) : C (Point E) := do
  let inv ← nonzero (q.x - p.x)
  let l ← Circuit.witnessField (.mul (.expr (q.y-p.y)) (.expr inv))
  Circuit.assertZero (pm (q.x-p.x) l - (q.y-p.y))
  let x ← Circuit.witnessField (.add (.mul (.expr l) (.expr l)) (.expr (-p.x-q.x)))
  Circuit.assertZero (pm l l - p.x - q.x - x)
  let y ← Circuit.witnessField (.add (.mul (.expr l) (.expr (p.x-x))) (.expr (-p.y)))
  Circuit.assertZero (pm l (p.x-x) - p.y - y)
  pure ⟨x,y⟩

def affDouble (p : Point E) : C (Point E) := do
  let xx ← mulWire p.x p.x
  -- The slope row and nonsingularity imply 2*y != 0 (Algebra.double_denominator_ne).
  let l ← Circuit.witnessField (.mul (.expr (sc 3 xx + cst pa)) (.inv (.expr (sc 2 p.y))))
  Circuit.assertZero (pm (sc 2 p.y) l - sc 3 xx - cst pa)
  let x ← Circuit.witnessField (.add (.mul (.expr l) (.expr l)) (.expr (-sc 2 p.x)))
  Circuit.assertZero (pm l l - sc 2 p.x - x)
  let y ← Circuit.witnessField (.add (.mul (.expr l) (.expr (p.x-x))) (.expr (-p.y)))
  Circuit.assertZero (pm l (p.x-x) - p.y - y)
  pure ⟨x,y⟩

/-- ELM prefix. The first denominator is guarded; the second is implied by
the curve equations and the first three rows (Algebra.elm_second_denominator_ne). -/
def elmCore (p q : Point E) : C (E × E) := do
  let inv1 ← nonzero (q.x-p.x)
  let l1 ← Circuit.witnessField (.mul (.expr (q.y-p.y)) (.expr inv1))
  Circuit.assertZero (pm (q.x-p.x) l1 - (q.y-p.y))
  let xu ← Circuit.witnessField (.add (.mul (.expr l1) (.expr l1)) (.expr (-p.x-q.x)))
  Circuit.assertZero (pm l1 l1 - p.x - q.x - xu)
  let l2 ← Circuit.witnessField (.add (.mul (.expr (sc 2 p.y)) (.inv (.expr (p.x-xu)))) (.expr (-l1)))
  Circuit.assertZero (pm (l1+l2) (p.x-xu) - sc 2 p.y)
  pure (xu,l2)

/-- 2P+Q with the intermediate y coordinate omitted. -/
def elm (p q : Point E) : C (Point E) := do
  let (xu,l2) ← elmCore p q
  let x ← Circuit.witnessField (.add (.mul (.expr l2) (.expr l2)) (.expr (-p.x-xu)))
  Circuit.assertZero (pm l2 l2 - p.x - xu - x)
  let y ← Circuit.witnessField (.add (.mul (.expr l2) (.expr (p.x-x))) (.expr (-p.y)))
  Circuit.assertZero (pm l2 (p.x-x) - p.y - y)
  pure ⟨x,y⟩

/-- Final step uses its known target directly: no redundant output wires. -/
def elmTo (p q target : Point E) : C Unit := do
  let (xu,l2) ← elmCore p q
  Circuit.assertZero (pm l2 l2 - p.x - xu - target.x)
  Circuit.assertZero (pm l2 (p.x-target.x) - p.y - target.y)

/-- Constant four-way point mux; one shared bit product for both coordinates. -/
def muxConst4 (b0 b1 : E) (tab : Array (Fp × Fp)) : C (Point E) := do
  let b01 ← mulWire b0 b1
  let coord (get : Fp × Fp → Fp) :=
    let v0 := get (tab.getD 0 (0,0))
    let v1 := get (tab.getD 1 (0,0))
    let v2 := get (tab.getD 2 (0,0))
    let v3 := get (tab.getD 3 (0,0))
    cst v0 + sc (v1-v0) b0 + sc (v2-v0) b1 + sc (v3-v2-v1+v0) b01
  pure ⟨coord Prod.fst, coord Prod.snd⟩

def mux4 (b0 b1 : E) (p0 p1 p2 p3 : Point E) : C (Point E) := do
  let coord (get : Point E → E) : C E := do
    let a ← sel b0 (get p0) (get p1)
    let b ← sel b0 (get p2) (get p3)
    sel b1 a b
  return ⟨← coord (·.x), ← coord (·.y)⟩

/-- The precomputed original Longfellow table remains constrained exactly as before. -/
def originalTable (q r : Point E) : C (Array (Point E)) := do
  let mut pre : Array E := #[]
  for i in [0:8] do pre := pre.push (← hint (3+i))
  let get := fun k => pre.getD k (cst 0)
  let pairs := #[(cst gx,cst gy,q.x,q.y,0),
    (r.x,r.y,cst gx,cst gy,2), (r.x,r.y,q.x,q.y,4),
    (cst gx,cst gy,get 4,get 5,6)]
  for (ax,ay,bx,byy,j) in pairs do
    let (x,y,z) ← addE ax ay (cst 1) bx byy (cst 1)
    pointEquality x y z (get j) (get (j+1))
  return #[(get 0,get 1),(get 2,get 3),(get 4,get 5),(get 6,get 7)].map fun (a,b) => ⟨a,b⟩

/-! ## Frozen gadget specifications (T0.2/S2 contracts)

These are the *statement shapes* frozen by the approved plan; each `G`-milestone
(S3–S8, M5–M7) proves its gadget satisfies its Spec from the constraint rows.
A Spec being *defined* here is not a claim that the gadget is correct: every
gadget contract is still a pending formal-circuit obligation (checklist at the
end of the file). Completeness assumptions are stated separately from soundness
Specs. Group equalities use the mathlib group law exactly as in
`Solution.Projected.Math.GroupSpec` (`pt`), which is the bridge consumed by the
top-level `GroupSpec` of the whole circuit. -/

/-- A field element is Boolean: 0 or 1. -/
def IsBool (u : Fp) : Prop := u = 0 ∨ u = 1

/-! ### isOnCurve -/

/-- Soundness: the asserted coordinates satisfy the P-256 curve equation. -/
def IsOnCurveSpec (x y : Fp) : Prop := y^2 = x^3 + pa * x + pb

/-- Completeness: no input precondition (real curve coordinates are on the curve). -/
def IsOnCurveAssumption (_x _y : Fp) : Prop := True

/-- The mathlib group point of an on-curve circuit pair, grouping equalities
exactly as `GroupSpec`/`pt` (witness carried explicitly). -/
def ptC (p : Point Fp) (h : IsOnCurveSpec p.x p.y) : W.Point := pt p.x p.y h

/-! ### mulWire -/

/-- Completeness: no input precondition (any pair of factors). -/
def MulWireAssumption (_a _b : Fp) : Prop := True

/-- Soundness: the allocated wire equals the product. -/
def MulWireSpec (a b w : Fp) : Prop := w = a * b

/-! ### assertBool -/

/-- Completeness: no input precondition (honest prover materializes Boolean bits). -/
def AssertBoolAssumption (_b : Fp) : Prop := True

/-- Soundness: the asserted wire is Boolean (note `assertBool` lives in
`Types.lean`; this is its frozen contract). -/
def AssertBoolSpec (b : Fp) : Prop := IsBool b

/-! ### bit3 (packed 3-bit table-index hint)

The gadget body is implemented in S3; below are its frozen contracts. -/

/-- Completeness: the only input is a fixed table index, whose binary
decomposition always exists, so no precondition is needed. -/
def Bit3Assumption (_i : Fin 128) : Prop := True

/-- Soundness: the three hint wires are Boolean. -/
def Bit3Spec (t : BoolTriple Fp) : Prop :=
  IsBool t.b0 ∧ IsBool t.b1 ∧ IsBool t.b2

/-! ### nonzero -/

/-- Completeness: the honest prover runs `nonzero` only on invertible values. -/
def NonzeroAssumption (x : Fp) : Prop := x ≠ 0

/-- Soundness: the output inverts `x`, in particular `x ≠ 0` (frozen Spec). -/
def NonzeroSpec (x inv : Fp) : Prop := x * inv = 1

/-- The nonzero gadget constrains `x` to be invertible. -/
theorem NonzeroSpec.ne_zero {x inv : Fp} (h : NonzeroSpec x inv) : x ≠ 0 := by
  unfold NonzeroSpec at h
  intro hx
  rw [hx, zero_mul] at h
  exact zero_ne_one h

/-! ### isOnCurve -/

/-! ### affAdd -/

/-- Completeness inputs: both points on the curve and a distinct first
denominator (`Q.x ≠ P.x`). -/
def AffAddAssumption (p q : Point Fp) : Prop :=
  IsOnCurveSpec p.x p.y ∧ IsOnCurveSpec q.x q.y ∧ q.x ≠ p.x

/-- Soundness: on-curve inputs imply a distinct denominator, an on-curve output
and the exact group sum `pt out = pt P + pt Q` (frozen Spec). -/
def AffAddSpec (p q out : Point Fp) : Prop :=
  ∀ hp : IsOnCurveSpec p.x p.y, ∀ hq : IsOnCurveSpec q.x q.y,
    q.x ≠ p.x ∧
    ∃ ho : IsOnCurveSpec out.x out.y,
      ptC out ho = ptC p hp + ptC q hq

/-! ### affDouble -/

/-- Completeness inputs: the input point is on the curve (the doubling
denominator is proved redundant, `Algebra.double_denominator_ne`). -/
def AffDoubleAssumption (p : Point Fp) : Prop := IsOnCurveSpec p.x p.y

/-- Soundness: the output is exactly `2 • pt P` (and on the curve, via the
witness `ho`). -/
def AffDoubleSpec (p out : Point Fp) : Prop :=
  ∀ hp : IsOnCurveSpec p.x p.y,
    ∃ ho : IsOnCurveSpec out.x out.y, ptC out ho = 2 • ptC p hp

/-! ### elm / elmTo -/

/-- Completeness inputs: `p, q` on the curve, `T.x ≠ A.x`, and the combined
sum `2A + T ≠ O` (the second denominator is proved redundant). -/
def ElmAssumption (p q : Point Fp) : Prop :=
  ∃ hp : IsOnCurveSpec p.x p.y, ∃ hq : IsOnCurveSpec q.x q.y,
    q.x ≠ p.x ∧ (2 • ptC p hp + ptC q hq) ≠ 0

/-- Soundness: the output equals `2 • pt A + pt T` (on the curve). -/
def ElmSpec (p q out : Point Fp) : Prop :=
  ∀ hp : IsOnCurveSpec p.x p.y, ∀ hq : IsOnCurveSpec q.x q.y,
    ∃ ho : IsOnCurveSpec out.x out.y,
      ptC out ho = 2 • ptC p hp + ptC q hq

/-- Completeness inputs for the final assertion: `p, q, target` on the curve,
`T.x ≠ A.x`, `2A + T ≠ O`, and the *true* target equality — the assertion is
run on an honestly computed relation, not its own conclusion. -/
def ElmToAssumption (p q target : Point Fp) : Prop :=
  ∃ hp : IsOnCurveSpec p.x p.y, ∃ hq : IsOnCurveSpec q.x q.y,
    q.x ≠ p.x ∧ (2 • ptC p hp + ptC q hq) ≠ 0 ∧
    ∃ ht : IsOnCurveSpec target.x target.y,
      ptC target ht = 2 • ptC p hp + ptC q hq

/-- Soundness: the rows force the distinct denominator and the exact equality
`pt target = 2 • pt A + pt T`, for every on-curve instantiation of the three
points. The target equality is the *proved* conclusion, never a hypothesis. -/
def ElmToSpec (p q target : Point Fp) : Prop :=
  ∀ hp : IsOnCurveSpec p.x p.y, ∀ hq : IsOnCurveSpec q.x q.y,
    ∀ ht : IsOnCurveSpec target.x target.y,
      q.x ≠ p.x ∧ ptC target ht = 2 • ptC p hp + ptC q hq

/-! ### mux4 / muxConst4

Selection semantics of both muxes (from `sel b0 (p0|p1) (p2|p3)` then
`sel b1`): output = `p_{b0 + 2*b1}`. -/

/-- Completeness inputs: both selector bits are Boolean. -/
def Mux4Assumption (b0 b1 : Fp) : Prop := IsBool b0 ∧ IsBool b1

/-- Soundness: for Boolean bits the output is the actually selected entry, in
each of the four cases. -/
def Mux4Spec (b0 b1 : Fp) (p0 p1 p2 p3 out : Point Fp) : Prop :=
  IsBool b0 → IsBool b1 →
    (b0 = 0 ∧ b1 = 0 → out = p0) ∧
    (b0 = 1 ∧ b1 = 0 → out = p1) ∧
    (b0 = 0 ∧ b1 = 1 → out = p2) ∧
    (b0 = 1 ∧ b1 = 1 → out = p3)

/-- Completeness inputs for the constant-table mux: Boolean selector bits. -/
def MuxConst4Assumption (b0 b1 : Fp) : Prop := IsBool b0 ∧ IsBool b1

/-- Soundness: for Boolean bits the output is the literal table entry of the
actual `Fin 128` index: the fourth entry `d` is selected when `d = b0 + 2*b1`,
and its coordinates are `tableX i d`, `tableY i d` from `Constants.lean`. -/
def MuxConst4Spec (b0 b1 : Fp) (i : Fin 128) (out : Point Fp) : Prop :=
  IsBool b0 → IsBool b1 →
    (b0 = 0 ∧ b1 = 0 → out = ⟨tableX i 0, tableY i 0⟩) ∧
    (b0 = 1 ∧ b1 = 0 → out = ⟨tableX i 1, tableY i 1⟩) ∧
    (b0 = 0 ∧ b1 = 1 → out = ⟨tableX i 2, tableY i 2⟩) ∧
    (b0 = 1 ∧ b1 = 1 → out = ⟨tableX i 3, tableY i 3⟩)

/-! ### originalTable -/

/-- Completeness inputs: the honest protocol applies the precomputation to
curve points (`pk`, `R`); the exact completeness envelope is fixed by M7. -/
def OriginalTableAssumption (q r : Point Fp) : Prop :=
  IsOnCurveSpec q.x q.y ∧ IsOnCurveSpec r.x r.y

/-- Soundness: the pre-table is bound to the *unchanged vendored* Longfellow
relation `ValidPreComputationExact` (M7 fixes the exact lowering proof), with
the original layout: `pk := Q` (the public key), `(rx, ry) := R`, and
`pre := [GPK.x, GPK.y, GR.x, GR.y, RPK.x, RPK.y, GRPK.x, GRPK.y]` — i.e. the
four asserted sums are `addE G PK`, `addE R G`, `addE R PK`, `addE G RPK` over
the generator and curve parameters of `Challenge.Specs.ECDSAP256`. -/
def OriginalTableSpec (q r : Point Fp) (pre : Table4 Fp) : Prop :=
  ValidPreComputationExact ⟨q.x, q.y⟩ r.x r.y
    [pre.p0.x, pre.p0.y, pre.p1.x, pre.p1.y,
     pre.p2.x, pre.p2.y, pre.p3.x, pre.p3.y]
    Challenge.Specs.ECDSAP256.params

/-! ### ltOrder (comparator assertion)

`assertLtOrder` consumes 256 affine bits (least significant first) of the
claimed value. M4 (comparator semantics) is a *pending* proof input; its
deferred claim is precisely the natural-number inequality below. -/

/-- Completeness inputs: all 256 bits are Boolean. -/
def LtOrderAssumption (a : Nat → Fp) : Prop :=
  ∀ k ∈ Finset.range 256, IsBool (a k)

/-- Soundness: the natural number represented by the 256 Boolean bits,
`Σ bits·2^k` (least significant `k = 0`), is at most `n − 1`. -/
def LtOrderSpec (a : Nat → Fp) : Prop :=
  ∑ k ∈ Finset.range 256, ((a k : Fp).val) * 2^k ≤ Challenge.Specs.ECDSAP256.n - 1

/-! ## T0.2/S2 checklist of pending formal-circuit obligations

Replacements for the removed vacuous `theorem … : True := sorry` scaffolding.
Each entry is a frozen statement above plus a pending proof obligation; none is
proved by this specification step.

| Removed placeholder | Replaced contract | Pending proof root (consumer) |
|---|---|---|
| `nonzero_spec : True` | `NonzeroSpec` (⇒ `x ≠ 0` via `NonzeroSpec.ne_zero`, already proved) + `NonzeroAssumption` | S3/G1: `nonzero` as FormalCircuit; consumes `nonzero` constraints |
| `isOnCurveSpec` theorem | `IsOnCurveSpec` + `IsOnCurveAssumption` | S3/G2: `isOnCurve` FormalAssertion |
| `affAdd_spec : True` | `AffAddSpec` + `AffAddAssumption` | S4/G3 (`affAdd` group sum; needs the affine bridge algebra) |
| `affDouble_spec : True` | `AffDoubleSpec` + `AffDoubleAssumption` | S4/G4 (needs `double_denominator_ne` redundancy) |
| `elm_spec : True` | `ElmSpec` + `ElmAssumption` | S5/G5 (needs ELM algebra; 2nd denominator redundant) |
| `elmTo_spec : True` | `ElmToSpec` + `ElmToAssumption` (true target equality, on-curve) | S5/G5 |
| `mux4_spec : True` | `Mux4Spec` + `Mux4Assumption` (all four cases) | S6/G6 variable mux |
| `muxConst4_spec : True` | `MuxConst4Spec` (index `i : Fin 128`, literal `tableX`/`tableY`) | S6/G6 constant mux ( bindings against `Constants.lean`) |
| `originalTable_spec : True` | `OriginalTableSpec` (vendored `ValidPreComputationExact`) | S7 lowering + M7: prove the 4 `addE`/`pointEquality` rows imply `OriginalTableSpec`; M7 also supplies the exact completeness envelope (on-curve `Q`,`R`) and the target-equality inputs |
| `ltOrder_spec : True` | `LtOrderSpec` (`Σ bits·2^k ≤ n−1` in `Nat`) + `LtOrderAssumption` | S8 + M4 (M4 states/uses `boundRuns`; it is an input, not an existing theorem) |
| (no placeholder) | `MulWireSpec`/`AssertBoolSpec`/`Bit3Spec` + assumptions | S3: `mulWire`, `assertBool`, new `bit3` gadget |

Proofs of these obligations must refer to the actual circuit bodies (constraint
set) and may not assume the conclusions. This file defines only statements;
`grep sorry` below must stay empty. -/

end Solution.Projected
end Solution.Projected
