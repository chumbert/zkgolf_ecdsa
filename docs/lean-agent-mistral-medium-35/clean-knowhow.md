## Clean know-how (read before writing any code)

1. Read `.lake/packages/clean/CLAUDE.md` first: it is Clean's own guide for AI agents (subcircuits, `ElaboratedCircuit`,
   semantic Specs, proof patterns).
2. `Solution/Projected/Gadgets.lean` already compiles and is fully proved. **Copy its patterns exactly**:
   - factored `<g>_main`, then `@[reducible] instance <g>_elaborated : ElaboratedCircuit Fp In Out <g>_main := by elaborate_circuit`,
     then the structure with `elaborated := <g>_elaborated`;
   - Specs state the meaning (e.g. a group equation), not a copy of the constraints;
   - child gadgets are called as subcircuits (`let w ← mulWire { a := x, b := y }`), never by calling `child_main`;
   - proofs: `circuit_proof_start [<g>_main, <g>_Spec, child, child_Spec, …]`, then `simp_all`, `rw`, `ring`, `field_simp`.
     Use `trace_state` right after `circuit_proof_start` to see the exact goal before writing tactics.
3. Work incrementally: get ONE definition/lemma compiling with `lake env lean <file>` (about 30 s) before writing the next.
   Never rewrite many definitions at once.
4. Known pitfalls in this project:
   - The obligations are `Soundness Fp main Assumptions Spec` / `Completeness Fp main Assumptions` (unqualified), and
     `GeneralFormalCircuit.Soundness`, `FormalAssertion.Soundness`, etc. `FormalCircuit.Soundness` does not exist.
   - Keep `main`'s input typed `Var <TypeMap> Fp` (e.g. `Var field Fp`), and inside the body write `let x : Expression Fp := x`.
     An input typed `Expression Fp` makes Lean unable to infer the input TypeMap.
   - `witnessField` takes a witness-IR `Witgen.FExpr`. Expressions coerce, but for an inverse write
     `witnessField (Witgen.FExpr.expr x)⁻¹`. There is no `Expression.expr`.
   - A helper used with dot notation (`t.select`) must be declared in the type's namespace
     (`def _root_.Solution.Projected.Table4.select`).
   - Clean has a root-level `assertBool`. Call ours as `Solution.Projected.Gadgets.assertBool`.
   - If a structure field fails with `could not synthesize default value`, you are probably missing `elaborated := …`.
5. Costs must equal the existing circuit's gadget for gadget (`Baseline/Projected/Offset.lean`, `Baseline/Circuit.lean`,
   `Baseline/Optimized.lean`). Every witness must be constrained.
