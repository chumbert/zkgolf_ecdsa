import Solution.Projected.Circuit
import Solution.Projected.Proof.Gadget1
import Solution.Projected.Proof.Gadget2
import Solution.Projected.Proof.Gadget3
import Solution.Projected.Proof.Gadget4
import Solution.Projected.Proof.Gadget5
import Solution.Projected.Proof.Gadget6
import Solution.Projected.Proof.Gadget7
import Solution.Projected.Proof.Gadget8
import Solution.Projected.Proof.Gadget9
import Solution.Projected.Proof.Util
import Challenge.Utils.WitgenIR

/-!
# O3: `witgenIsIR main`

Same discipline as `Proof/R1CS.lean`: operations are split bind by bind with
`Circuit.bind_operations_eq` + `operationsUseIR_append` (macro `istep`), loops with
`foldlRange.operations_eq`/`mapFinRange.operations_eq` + `operationsUseIR_flatten_ofFn`.
Never `exact`/`apply` against a goal that still contains a whole loop circuit (Lean would
unfold all 128 steps), and connect each bundle to its `main` with `X_main` locally irreducible.
-/

set_option maxRecDepth 10000

namespace Solution.Projected

open Challenge.WitgenIR
open Solution.Projected.Gadgets
open Solution.Projected.Proof

/-- Split one `bind` of a circuit's operations into head and continuation. -/
macro "istep" : tactic => `(tactic| rw [Circuit.bind_operations_eq, operationsUseIR_append])

/-! ## Bundled circuits -/

theorem offsets_main_ir (input : Var OffsetsInput Fp) : UsesIRCirc (offsets_main input) := by
  intro n
  simp only [offsets_main]
  istep; refine ⟨affDouble_ir _ _, ?_⟩
  istep; refine ⟨affAdd_ir _ _, ?_⟩
  istep; refine ⟨affAdd_ir _ _, ?_⟩
  istep; refine ⟨affAdd_ir _ _, ?_⟩
  istep; refine ⟨affAdd_ir _ _, ?_⟩
  istep; refine ⟨affAdd_ir _ _, ?_⟩
  istep; refine ⟨affAdd_ir _ _, ?_⟩
  istep; exact ⟨affAdd_ir _ _, UsesIRCirc.pure _ _⟩

attribute [local irreducible] offsets_main in
theorem offsets_ir (input : Var OffsetsInput Fp) : UsesIRCirc (offsets input) :=
  UsesIRCirc.subcircuitWithAssertion (offsets_main_ir input)

theorem fixedBase_main_ir (input : Var FixedBaseInput Fp) : UsesIRCirc (fixedBase_main input) := by
  intro n
  simp only [fixedBase_main]
  istep; refine ⟨affAdd_ir _ _, ?_⟩
  rw [Circuit.foldlRange.operations_eq]
  apply operationsUseIR_flatten_ofFn
  intro i
  istep; exact ⟨muxConst4_ir _ _ _, affAdd_ir _ _⟩

attribute [local irreducible] fixedBase_main in
theorem fixedBase_ir (input : Var FixedBaseInput Fp) : UsesIRCirc (fixedBase input) :=
  UsesIRCirc.subcircuitWithAssertion (fixedBase_main_ir input)

theorem ladder_main_ir (input : Var LadderInput Fp) : UsesIRCirc (ladder_main input) := by
  intro n
  simp only [ladder_main]
  istep
  constructor
  · rw [Circuit.foldlRange.operations_eq]
    apply operationsUseIR_flatten_ofFn
    intro i
    istep; refine ⟨mux4_ir _ _, ?_⟩
    istep; refine ⟨elm_ir _ _, ?_⟩
    istep; exact ⟨mux4_ir _ _, elm_ir _ _⟩
  · istep; refine ⟨mux4_ir _ _, ?_⟩
    istep; refine ⟨elm_ir _ _, ?_⟩
    istep; exact ⟨mux4_ir _ _, elmTo_ir _ _⟩

attribute [local irreducible] ladder_main in
theorem ladder_ir (input : Var LadderInput Fp) : UsesIRCirc (ladder input) :=
  UsesIRCirc.subcircuitWithAssertion (ladder_main_ir input)

/-! ## Main -/

/-- Plan O3: every witness generator in `main` is IR-backed. -/
theorem witgenIsIR : Challenge.WitgenIR.witgenIsIR Solution.Projected.main := by
  intro input n
  simp only [main]
  istep; refine ⟨UsesIRCirc.witnessField _ _, ?_⟩
  istep; refine ⟨UsesIRCirc.witnessField _ _, ?_⟩
  istep; refine ⟨UsesIRCirc.witnessField _ _, ?_⟩
  istep; refine ⟨isOnCurve_ir _ _, ?_⟩
  istep; refine ⟨isOnCurve_ir _ _, ?_⟩
  istep; refine ⟨isOnCurve_ir _ _, ?_⟩
  istep; refine ⟨nonzero_ir _ _, ?_⟩
  istep; refine ⟨nonzero_ir _ _, ?_⟩
  istep; refine ⟨nonzero_ir _ _, ?_⟩
  istep; refine ⟨UsesIRCirc.witnessField _ _, ?_⟩
  istep; refine ⟨UsesIRCirc.witnessField _ _, ?_⟩
  istep; refine ⟨UsesIRCirc.witnessField _ _, ?_⟩
  istep; refine ⟨UsesIRCirc.witnessField _ _, ?_⟩
  istep; refine ⟨UsesIRCirc.witnessField _ _, ?_⟩
  istep; refine ⟨UsesIRCirc.witnessField _ _, ?_⟩
  istep; refine ⟨UsesIRCirc.witnessField _ _, ?_⟩
  istep; refine ⟨UsesIRCirc.witnessField _ _, ?_⟩
  istep; refine ⟨originalTable_ir _ _, ?_⟩
  istep; refine ⟨?_, ?_⟩
  · rw [Circuit.mapFinRange.operations_eq]
    exact operationsUseIR_flatten_ofFn _ fun i => bit3_ir _ _ _
  istep; refine ⟨recompose_ir _ _ _, ?_⟩
  istep; refine ⟨recompose_ir _ _ _, ?_⟩
  istep; refine ⟨recompose_ir _ _ _, ?_⟩
  istep; refine ⟨ltOrder_ir _ _, ?_⟩
  istep; refine ⟨ltOrder_ir _ _, ?_⟩
  istep; refine ⟨fixedBase_ir _ _, ?_⟩
  istep; refine ⟨offsets_ir _ _, ?_⟩
  istep; exact ⟨ladder_ir _ _, UsesIRCirc.pure _ _⟩

end Solution.Projected
