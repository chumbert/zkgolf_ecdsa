import Solution.Projected.Circuit
import Solution.Projected.Constants
import Baseline.Projected.Offset
import Baseline.Check
import Lean

/-! Executable diagnostics for the proof-friendly projected-interface circuit.
These are generated-witness tests, not end-to-end equivalence proofs. -/
namespace Solution.Projected.Circuit.Check
open Lean Baseline Challenge.CostR1CS

abbrev OldInput := Challenge.Instances.ECDSA_P256_Digest.Interface.Input Fp

def inputVar : Var Solution.Projected.Input Fp := varFromOffset Solution.Projected.Input 0

def project (w : OldInput) : Solution.Projected.Input Fp := {
  pkX := w.pkX, pkY := w.pkY, digest := w.digest, r := w.rx,
  s := (Challenge.Specs.ECDSAP256.n - natS (w.bi.toList.map (·.val)) : Nat) }

def hintValues (w : OldInput) (h : Fp × Fp) : Array Fp := Id.run do
  let mut a := #[w.ry,h.1,h.2] ++ w.pre.toArray
  for i in [0:256] do
    let v := (w.bi.toArray.getD (255-i) 0).val
    a := a ++ #[((v%2 : Nat) : Fp),((v/2%2 : Nat) : Fp),((v/4%2 : Nat) : Fp)]
  return a

def hintProvider (a : Array Fp) : ProverHint Fp :=
  fun _ n => a.map fun v => Vector.ofFn fun (_ : Fin n) => v

def firstFailure (ops : List (FlatOperation Fp)) (w : OldInput) (h : Fp × Fp) : Option Nat := Id.run do
  let init := (toElements (project w)).toArray
  let wires := FlatOperation.witgen (hintProvider (hintValues w h)) ops init
  let env : Environment Fp := Environment.fromArray wires (fun _ _ => #[])
  let mut row := 0
  for op in ops do
    match op with
    | .assert e =>
      if e.eval env != 0 then return some row
      row := row + 1
    | _ => pure ()
  return none

/-- Search finite H=kG representatives. For rejected source cases one representative
is tested; that is a negative diagnostic, not exhaustive unsatisfiability. -/
def searchH (ops : List (FlatOperation Fp)) (w : OldInput) (maxH : Nat) : Option Nat := Id.run do
  let mut h := Baseline.Projected.Offset.gPoint
  for i in [1:maxH+1] do
    if (firstFailure ops w (Baseline.Projected.Offset.affine h)).isNone then return some i
    h := _root_.addE h Baseline.Projected.Offset.gPoint Challenge.Specs.ECDSAP256.params
  return none

/-! ### Computable twin of the honest hint's offset choice (plan C5)

`Hint.honestHint` picks the first `c ∈ [1, N_H]` such that `H = c • G` avoids every catalogue condition
(`Offset.NonExceptional`, Math/OffsetGood.lean). This is the same rule with executable projective arithmetic
(complete `addE`, so the point at infinity needs no special case); the test below checks that it agrees with
the first satisfying `H` found by running the constraints (`searchH`). -/

abbrev KP := Baseline.Projected.Offset.KP

def kpAdd (a b : KP) : KP := _root_.addE a b Challenge.Specs.ECDSAP256.params
def kpNeg (a : KP) : KP := { a with Y := 0 - a.Y }
def kpZero : KP := { X := 0, Y := 1, Z := 0 }
def kpOf (x y : Fp) : KP := { X := x, Y := y, Z := 1 }
/-- Projective equality by cross-multiplication. -/
def kpEq (a b : KP) : Bool := a.X * b.Z == b.X * a.Z && a.Y * b.Z == b.Y * a.Z

/-- Bit `i` (LSB first) of `E`, `r`, `t` from the old witness selector `bi[255-i] = e + 2r + 4t`. -/
def eBit (w : OldInput) (i : Nat) : Nat := (w.bi.toArray.getD (255 - i) 0).val % 2
def rBit (w : OldInput) (i : Nat) : Nat := (w.bi.toArray.getD (255 - i) 0).val / 2 % 2
def tBit (w : OldInput) (i : Nat) : Nat := (w.bi.toArray.getD (255 - i) 0).val / 4 % 2

/-- `Offset.NonExceptional` for `H = c • G`, executable. -/
def catalogueOK (w : OldInput) (c : Nat) : Bool := Id.run do
  let H := Baseline.Projected.Offset.mulG c
  let Q := kpOf w.pkX w.pkY
  let R := kpOf w.rx w.ry
  let QR := kpAdd Q R
  let Sh := kpOf Solution.Projected.shiftX (0 - Solution.Projected.shiftY)
  -- H ≠ ±Sh
  if kpEq H Sh || kpEq H (kpNeg Sh) then return false
  -- fixed base: ep_i ≠ ±T_i, ep_0 = H + Sh = H − S, ep_{i+1} = ep_i + T_i
  let mut ep := kpAdd H Sh
  for i in [0:128] do
    let d := eBit w (2 * i) + 2 * eBit w (2 * i + 1)
    let T := Baseline.Projected.Offset.mulG ((4 + d) * 4 ^ i)
    if kpEq ep T || kpEq ep (kpNeg T) then return false
    ep := kpAdd ep T
  -- offsets: 3H ≠ O, ±Q, ±R, ±(Q+R)
  let H3 := kpAdd (kpAdd H H) H
  if kpEq H3 kpZero then return false
  for X in [Q, R, QR] do
    if kpEq H3 X || kpEq H3 (kpNeg X) then return false
  -- ladder: C_0 = O, X_j = r_{255-j} Q + t_{255-j} R, acc_j = C_j − (−1)^j H, Toff_j = X_j ± 3H
  let mut C := kpZero
  for j in [0:256] do
    let Xj := match rBit w (255 - j), tBit w (255 - j) with
      | 0, 0 => kpZero | 1, 0 => Q | 0, _ => R | _, _ => QR
    let even := j % 2 == 0
    let acc := if even then kpAdd C (kpNeg H) else kpAdd C H
    let Toff := if even then kpAdd Xj H3 else kpAdd Xj (kpNeg H3)
    if kpEq Toff acc || kpEq Toff (kpNeg acc) then return false
    C := kpAdd (kpAdd C C) Xj
    -- acc_{j+1} ≠ O for j < 255
    if j < 255 then
      let acc' := if even then kpAdd C H else kpAdd C (kpNeg H)
      if kpEq acc' kpZero then return false
  return true

/-- The honest hint's offset multiplier: first `c ∈ [1, N_H]` passing the catalogue. -/
def twinC (w : OldInput) : Option Nat := Id.run do
  for c in [1:1051] do
    if catalogueOK w c then return some c
  return none

def unhex (s : String) : Except String ByteArray := do
  let chars := s.toList.toArray
  if chars.size % 2 != 0 then throw "odd hex length"
  let data ← (List.range (chars.size/2)).toArray.mapM fun i => do
    let digit (c : Char) : Except String Nat :=
      if c ≥ '0' && c ≤ '9' then pure (c.toNat-'0'.toNat)
      else if c ≥ 'a' && c ≤ 'f' then pure (c.toNat-'a'.toNat+10)
      else if c ≥ 'A' && c ≤ 'F' then pure (c.toNat-'A'.toNat+10)
      else throw "bad hex"
    return ((← digit chars[2*i]!) * 16 + (← digit chars[2*i+1]!)).toUInt8
  return ⟨data⟩

def bytes32 (v : Nat) : ByteArray :=
  ⟨(List.range 32).toArray.map fun i => ((v / 256^(31-i)) % 256).toUInt8⟩

/-- A valid digest represented by p+1 in the original selector bits, whose
field input is1. Preserve Longfellow's permitted noncanonical digest lift. -/
def liftedDigestWitness : Option OldInput := do
  let e := Challenge.Specs.ECDSAP256.p + 1
  let (rx, _) := Baseline.Projected.Offset.affine (Baseline.Projected.Offset.mulG 2)
  let n := Challenge.Specs.ECDSAP256.n
  let sigS := ((e+rx.val) * ((n+1)/2)) % n
  Baseline.Check.buildWitness (bytes32 gx.val ++ bytes32 gy.val)
    (bytes32 e) (bytes32 rx.val ++ bytes32 sigS)

def log (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def retryWitness : Option OldInput := do
  let (qx,qy) := Baseline.Projected.Offset.affine (Baseline.Projected.Offset.mulG 3)
  let (rx,_) := Baseline.Projected.Offset.affine (Baseline.Projected.Offset.mulG 2)
  let n := Challenge.Specs.ECDSAP256.n
  let s := ((1+3*rx.val) * ((n+1)/2)) % n
  Baseline.Check.buildWitness (bytes32 qx.val ++ bytes32 qy.val)
    (bytes32 1) (bytes32 rx.val ++ bytes32 s)

end Solution.Projected.Circuit.Check

open Solution.Projected.Circuit.Check Baseline Challenge.CostR1CS

def Solution.Projected.Circuit.Check.run (args : List String) : IO UInt32 := do
  log "Building projected2 circuit operations and fixed tables..."
  let operations := Circuit.operations (Solution.Projected.main inputVar) 5
  let k := operationCount operations
  let ops := operations.toFlat
  let bad := Baseline.Check.r1csViolations ops
  log s!"Projected-signature proof-friendly circuit (5 fixed inputs)"
  log s!"allocations={k.allocations} rows={k.constraints} score={k.allocations+k.constraints} R1CS violations={bad}"
  if args.contains "--count-only" then return if bad == 0 then 0 else 1
  let text ← IO.FS.readFile "vectors/cases.json"
  let tests ← IO.ofExcept do (← Lean.Json.parse text).getArr?
  let mut agree := 0
  let mut disagree := 0
  let mut accepted := 0
  let mut skipped := 0
  let mut maximumH := 0
  let mut sumH := 0
  let mut checked := 0
  let mut twinAgree := 0
  let mut twinDisagree := 0
  for test in tests do
    if args.contains "--quick" && checked ≥ 12 then break
    let id ← IO.ofExcept do (← test.getObjVal? "id").getStr?
    let field (name : String) : IO ByteArray := IO.ofExcept do
      unhex (← (← test.getObjVal? name).getStr?)
    let some w := Baseline.Check.buildWitness (← field "pk") (← field "digest") (← field "signature")
      | skipped := skipped + 1; continue
    let spec := Baseline.Check.specCheck w
    let found := searchH ops w (if spec then 1040 else 1)
    let circ := found.isSome
    checked := checked + 1
    if spec == circ then agree := agree + 1
    else
      disagree := disagree + 1
      let fail := firstFailure ops w (Baseline.Projected.Offset.affine Baseline.Projected.Offset.gPoint)
      log s!"DISAGREE {id}: original={spec} offset={circ} H=1 first failure={fail}"
    if spec then
      accepted := accepted + 1
      if let some h := found then
        maximumH := max maximumH h
        sumH := sumH + h
        if h > 1 then log s!"H search {id}: H={h}G"
      -- Twin agreement test
      let twinC_val := twinC w
      if let some tc := twinC_val then
        if let some sc := found then
          if tc == sc then twinAgree := twinAgree + 1
          else twinDisagree := twinDisagree + 1; log s!"TWIN DISAGREE {id}: twinC={tc} searchH={sc}"
        else
          twinDisagree := twinDisagree + 1; log s!"TWIN DISAGREE {id}: twinC={tc} searchH=none"
      else
        if found.isSome then
          twinDisagree := twinDisagree + 1; log s!"TWIN DISAGREE {id}: twinC=none searchH={found}"
        else
          twinAgree := twinAgree + 1
    if checked % 16 == 0 then log s!"progress: {checked} native cases, {disagree} disagreements, {twinDisagree} twin disagrees"
  log s!"vectors: {agree} agree, {disagree} disagree ({accepted} source accepted, {skipped} byte-format cases skipped)"
  log s!"offset search: max H={maximumH}, sum H={sumH}; rejected cases tested only H=G"
  log s!"twin agreement: {twinAgree} agree, {twinDisagree} disagree"
  let some lifted := liftedDigestWitness | throw (IO.userError "failed to construct lifted-digest case")
  let liftedSpec := Baseline.Check.specCheck lifted
  let liftedH := searchH ops lifted 1040
  log s!"digest p+1 lift: original={liftedSpec} offset H={liftedH} field digest={lifted.digest.val}"
  let some retry := retryWitness | throw (IO.userError "failed to construct offset-retry case")
  let retrySpec := Baseline.Check.specCheck retry
  let retryFail := firstFailure ops retry (Baseline.Projected.Offset.affine Baseline.Projected.Offset.gPoint)
  let retryH := searchH ops retry 1040
  let retryTwin := twinC retry
  log s!"Q=3G,R=2G,e=1 retry: original={retrySpec}, H=G failure={retryFail}, first satisfying H={retryH}"
  if let some rt := retryTwin then
    if let some rh := retryH then
      if rt == rh then log "TWIN retry: PASS"
      else log s!"TWIN retry: FAIL twinC={rt} searchH={rh}"
    else log s!"TWIN retry: FAIL twinC={rt} searchH=none"
  else
    if retryH.isSome then log s!"TWIN retry: FAIL twinC=none searchH={retryH}"
    else log "TWIN retry: PASS (both none)"
  unless retrySpec && retryFail.isSome && (retryH.getD 0 > 1) do
    throw (IO.userError "offset retry failed")
  return if bad+disagree+twinDisagree == 0 && liftedSpec && liftedH.isSome && twinC retry == retryH then 0 else 1
