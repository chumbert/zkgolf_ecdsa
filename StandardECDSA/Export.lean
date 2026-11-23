/-
# R1CS decomposition of the standard P-256 ECDSA circuit (proof-friendly module)

This module owns the executable R1CS decomposition of the circuit's flat
operation list: sparse affine forms (`LF`), the decomposition of an assertion
into an `A * B - C` row (`r1csOf` / `rowOf`), text rendering (`renderLF`), and
`exportRows`, which maps a flat operation list to its list of rows.

It also carries the proof-side evaluation `LF.evalEnv` and the `Row.Holds`
predicate, so that the soundness proofs (Step 2) can state that every exported
row holds exactly when the corresponding assertion evaluates to zero.

Moved out of `StandardECDSA.Check` unchanged in behavior (Step 1 of the
Lean → Spartan bridge plan).
-/

import StandardECDSA.Gadgets.Field
import Clean.Circuit.Operations

namespace StandardECDSA.Export

open StandardECDSA.Gadgets

/-- A sparse affine form: variable coefficients and a constant term. -/
abbrev LF := List (Nat × Fp) × Fp

/-- Evaluate a sparse affine form on a witness vector. -/
def LF.eval (z : Array Fp) (f : LF) : Fp :=
  f.1.foldl (fun acc p => acc + p.2 * z.getD p.1 0) f.2

/-- Evaluation used by the proofs (sum form, not foldl). -/
def LF.evalEnv (env : Environment Fp) (f : LF) : Fp :=
  f.2 + (f.1.map fun p => p.2 * env.get p.1).sum

/-- Decompose an affine expression into a sparse form. -/
def linForm : E → Option LF
  | .var v => some ([(v.index, 1)], 0)
  | .const c => some ([], c)
  | .add a b => do
      let fa ← linForm a
      let fb ← linForm b
      pure (fa.1 ++ fb.1, fa.2 + fb.2)
  | .mul a b => do
      let fa ← linForm a
      let fb ← linForm b
      if fa.1.isEmpty then pure (fb.1.map fun p => (p.1, fa.2 * p.2), fa.2 * fb.2)
      else if fb.1.isEmpty then pure (fa.1.map fun p => (p.1, p.2 * fb.2), fa.2 * fb.2)
      else failure

/-- Scale a sparse affine form by a constant. -/
def LF.scale (c : Fp) (f : LF) : LF := (f.1.map fun p => (p.1, c * p.2), c * f.2)

/-- Decompose an assertion into `A * B - C`, looking through constant scalars. -/
def r1csOf : E → Option (LF × LF × LF)
  | .add a b =>
      match r1csOf a, r1csOf b with
      | some _, some _ => none
      | some (A, B, C), none =>
          (linForm b).map fun fb =>
            (A, B, (C.1 ++ fb.1.map fun p => (p.1, -p.2)), C.2 - fb.2)
      | none, some (A, B, C) =>
          (linForm a).map fun fa =>
            (A, B, (C.1 ++ fa.1.map fun p => (p.1, -p.2)), C.2 - fa.2)
      | none, none => none
  | .mul a b =>
      match linForm a, linForm b with
      | some fa, some fb =>
          if fa.1.isEmpty ∨ fb.1.isEmpty then none else some (fa, fb, ([], 0))
      | some fa, none =>
          if fa.1.isEmpty then
            (r1csOf b).map fun r => (LF.scale fa.2 r.1, r.2.1, LF.scale fa.2 r.2.2)
          else none
      | none, some fb =>
          if fb.1.isEmpty then
            (r1csOf a).map fun r => (LF.scale fb.2 r.1, r.2.1, LF.scale fb.2 r.2.2)
          else none
      | none, none => none
  | _ => none

/-- The R1CS row of an assertion: `A * B - C = 0`, falling back to `0 * 0 - (-e)`
for a purely affine assertion. -/
def rowOf (e : E) : Option (LF × LF × LF) :=
  match r1csOf e with
  | some r => some r
  | none => (linForm e).map fun f =>
      (([], 0), ([], 0), (f.1.map fun p => (p.1, -p.2), -f.2))

def renderLF (f : LF) : String :=
  let terms := f.1.map fun p => s!"{p.1}:{p.2.val}"
  s!"{String.intercalate "," terms}|{f.2.val}"

/-- An R1CS row: `A * B = C` on the witness. -/
abbrev Row := LF × LF × LF

/-- A row holds in an environment iff `A(env) * B(env) = C(env)`. -/
def Row.Holds (env : Environment Fp) (r : Row) : Prop :=
  r.1.evalEnv env * r.2.1.evalEnv env = r.2.2.evalEnv env

/-- The rows of a flat operation list; fails on anything not R1CS-exportable. -/
def exportRows : List (FlatOperation Fp) → Option (List Row)
  | [] => some []
  | .witness _ _ :: ops => exportRows ops
  | .assert e :: ops => do
      let r ← rowOf e
      let rs ← exportRows ops
      pure (r :: rs)
  | .lookup _ :: _ => none
  | .interact _ :: _ => none

end StandardECDSA.Export
