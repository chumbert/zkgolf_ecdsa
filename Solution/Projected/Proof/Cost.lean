import Solution.Projected.Circuit
import Solution.Projected.Proof.Gadget1
import Solution.Projected.Proof.Gadget2
import Solution.Projected.Proof.Gadget3
import Solution.Projected.Proof.Gadget4
import Solution.Projected.Proof.Gadget5
import Solution.Projected.Proof.Gadget6
import Solution.Projected.Proof.Gadget7
import Solution.Projected.Proof.Gadget9

set_option maxRecDepth 10000

namespace Solution.Projected
open Challenge.CostR1CS Challenge.CostR1CS.Lemmas Solution.Projected.Gadgets Solution.Projected.Proof

theorem fixedBase_cost (input : Var FixedBaseInput Fp) : CostIs (fixedBase input) ⟨644, 644⟩ := by
  apply CostIs.subcircuitWithAssertion
  intro n
  show operationCount ((fixedBase.main input).operations n) = ⟨644, 644⟩
  have : fixedBase.main = fixedBase_main := rfl
  rw [this]
  have h : CostIs (fixedBase_main input) (⟨4, 4⟩ + ⟨128 * 5, 128 * 5⟩) := by
    simp only [fixedBase_main]
    refine CostIs.bind (affAdd_cost _) fun _ => ?_
    exact CostIs.foldlRange (K := ⟨5, 5⟩) fun s i n =>
      CostIs.bind (muxConst4_cost _ _) (fun _ => affAdd_cost _) n
  rw [h n]; rfl

theorem offsets_cost (input : Var OffsetsInput Fp) : CostIs (offsets input) ⟨32, 32⟩ := by
  apply CostIs.subcircuitWithAssertion
  intro n
  show operationCount ((offsets.main input).operations n) = ⟨32, 32⟩
  have : offsets.main = offsets_main := rfl
  rw [this]
  have h : CostIs (offsets_main input) (⟨4, 4⟩ + (⟨4, 4⟩ + (⟨4, 4⟩ + (⟨4, 4⟩ + (⟨4, 4⟩ +
      (⟨4, 4⟩ + (⟨4, 4⟩ + (⟨4, 4⟩ + Count.zero)))))))) := by
    simp only [offsets_main]
    exact CostIs.bind (affDouble_cost _) fun _ => CostIs.bind (affAdd_cost _) fun _ =>
      CostIs.bind (affAdd_cost _) fun _ => CostIs.bind (affAdd_cost _) fun _ =>
      CostIs.bind (affAdd_cost _) fun _ => CostIs.bind (affAdd_cost _) fun _ =>
      CostIs.bind (affAdd_cost _) fun _ => CostIs.bind (affAdd_cost _) fun _ => CostIs.pure _
  rw [h n]; rfl

theorem ladder_cost (input : Var LadderInput Fp) : CostIs (ladder input) ⟨3070, 3072⟩ := by
  apply CostIs.subcircuitWithAssertion
  intro n
  show operationCount ((ladder.main input).operations n) = ⟨3070, 3072⟩
  have : ladder.main = ladder_main := rfl
  rw [this]
  have h : CostIs (ladder_main input)
      (⟨127 * 24, 127 * 24⟩ + (⟨6, 6⟩ + (⟨6, 6⟩ + (⟨6, 6⟩ + ⟨4, 6⟩)))) := by
    simp only [ladder_main]
    refine CostIs.bind (CostIs.foldlRange (K := ⟨24, 24⟩) fun s i n =>
      (CostIs.bind (mux4_cost _) fun _ => CostIs.bind (elm_cost _) fun _ =>
        CostIs.bind (mux4_cost _) fun _ => elm_cost _) n) fun _ => ?_
    exact CostIs.bind (mux4_cost _) fun _ => CostIs.bind (elm_cost _) fun _ =>
      CostIs.bind (mux4_cost _) fun _ => elmTo_cost _
  rw [h n]; rfl

/-- Plan O1: the main circuit allocates 4631 cells and asserts 4636 rows. -/
theorem mainCost : Challenge.CostR1CS.circuitCost Solution.Projected.main ⟨4631, 4636⟩ := by
  intro input
  have h : CostIs (main input)
      (⟨1, 0⟩ + (⟨1, 0⟩ + (⟨1, 0⟩ + (⟨2, 3⟩ + (⟨2, 3⟩ + (⟨2, 3⟩ + (⟨1, 1⟩ + (⟨1, 1⟩ + (⟨1, 1⟩ +
      (⟨1, 0⟩ + (⟨1, 0⟩ + (⟨1, 0⟩ + (⟨1, 0⟩ + (⟨1, 0⟩ + (⟨1, 0⟩ + (⟨1, 0⟩ + (⟨1, 0⟩ +
      (⟨29, 37⟩ + (⟨256 * 3, 256 * 3⟩ + (⟨0, 1⟩ + (⟨0, 1⟩ + (⟨0, 1⟩ + (⟨34, 34⟩ + (⟨34, 34⟩ +
      (⟨644, 644⟩ + (⟨32, 32⟩ + (⟨3070, 3072⟩ + Count.zero))))))))))))))))))))))))))) := by
    simp only [main]
    exact CostIs.bind (CostIs.witnessField _) fun _ => CostIs.bind (CostIs.witnessField _) fun _ =>
      CostIs.bind (CostIs.witnessField _) fun _ =>
      CostIs.bind (isOnCurve_cost _) fun _ => CostIs.bind (isOnCurve_cost _) fun _ =>
      CostIs.bind (isOnCurve_cost _) fun _ =>
      CostIs.bind (nonzero_cost _) fun _ => CostIs.bind (nonzero_cost _) fun _ =>
      CostIs.bind (nonzero_cost _) fun _ =>
      CostIs.bind (CostIs.witnessField _) fun _ => CostIs.bind (CostIs.witnessField _) fun _ =>
      CostIs.bind (CostIs.witnessField _) fun _ => CostIs.bind (CostIs.witnessField _) fun _ =>
      CostIs.bind (CostIs.witnessField _) fun _ => CostIs.bind (CostIs.witnessField _) fun _ =>
      CostIs.bind (CostIs.witnessField _) fun _ => CostIs.bind (CostIs.witnessField _) fun _ =>
      CostIs.bind (originalTable_cost _) fun _ =>
      CostIs.bind (CostIs.mapFinRange (K := ⟨3, 3⟩) fun i n => bit3_cost _ _ n) fun _ =>
      CostIs.bind (CostIs.assertZero _) fun _ => CostIs.bind (CostIs.assertZero _) fun _ =>
      CostIs.bind (CostIs.assertZero _) fun _ =>
      CostIs.bind (ltOrder_cost _) fun _ => CostIs.bind (ltOrder_cost _) fun _ =>
      CostIs.bind (fixedBase_cost _) fun _ => CostIs.bind (offsets_cost _) fun _ =>
      CostIs.bind (ladder_cost _) fun _ => CostIs.pure _
  intro n
  rw [h n]; rfl

end Solution.Projected
