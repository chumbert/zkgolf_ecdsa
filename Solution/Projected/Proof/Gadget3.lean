import Solution.Projected.Gadgets
import Solution.Projected.Proof.Util
import Solution.Projected.Proof.Gadget1
import Challenge.Utils.CostR1CS
import Challenge.Utils.WitgenIR

/-!
# G3: Cost, R1CS, and witness-IR lemmas for `isOnCurve`
-/

namespace Solution.Projected.Proof

open Challenge.CostR1CS
open Challenge.CostR1CS.Lemmas
open Challenge.WitgenIR
open Solution.Projected.Gadgets

variable {F : Type} [FiniteField F]

/-! ## isOnCurve cost, R1CS, witness-IR -/

/-- `isOnCurve` allocates 2 witnesses (xx, xxx) and asserts 3 constraints
(2 from mulWire + 1 from assertZero). -/
theorem isOnCurve_cost (P : Var Point Fp) :
    CostIs (assertion Gadgets.isOnCurve P) ⟨2, 3⟩ := by
  apply CostIs.assertion
  intro n
  show operationCount ((Gadgets.isOnCurve.main P).operations n) = ⟨2, 3⟩
  have : Gadgets.isOnCurve.main = isOnCurve_main := rfl
  rw [this]
  rfl

/-- Helper: The output of mulWire at offset n is the variable `var ⟨n⟩`, which is affine. -/
theorem mulWire_output_affine (input : Var MulWireInput Fp) (n : ℕ) :
    Affine (mulWire.output input n : Expression Fp) := by
  simp [mulWire, mulWire_elaborated, circuit_norm]
  exact Affine.var ⟨n⟩

/-- `isOnCurve` is R1CS when inputs are affine. -/
theorem isOnCurve_r1cs (P : Var Point Fp) (hx : Affine (P.x : Expression Fp)) 
    (hy : Affine (P.y : Expression Fp)) :
    IsR1CSCirc (assertion Gadgets.isOnCurve P) := by
  apply IsR1CSCirc.assertion
  intro n
  have : Gadgets.isOnCurve.main = isOnCurve_main := rfl
  rw [this]
  -- isOnCurve_main: let xx ← mulWire {a:=P.x, b:=P.x}; let xxx ← mulWire {a:=P.x, b:=xx}; assertZero (...)
  apply IsR1CSCirc.bind_out
  · -- First mulWire is R1CS
    exact mulWire_r1cs { a := P.x, b := P.x } hx hx
  · intro n1
    -- n1 is the offset, xx is (mulWire {a:=P.x, b:=P.x}).output n1
    have hxx : Affine ((mulWire { a := P.x, b := P.x }).output n1 : Expression Fp) :=
      mulWire_output_affine { a := P.x, b := P.x } n1
    apply IsR1CSCirc.bind_out
    · -- Second mulWire is R1CS
      exact mulWire_r1cs { a := P.x, b := (mulWire { a := P.x, b := P.x }).output n1 } hx hxx
    · intro n2
      -- n2 is the offset, xxx is (mulWire {a:=P.x, b:=xx}).output n2
      have hxxx : Affine ((mulWire { a := P.x, b := (mulWire { a := P.x, b := P.x }).output n1 }).output n2 : Expression Fp) :=
        mulWire_output_affine { a := P.x, b := (mulWire { a := P.x, b := P.x }).output n1 } n2
      -- assertZero: P.y * P.y - (xxx + curveA * P.x + curveB)
      apply IsR1CSCirc.assertZero
      unfold isR1CSRow
      have h_prod : r1csProducts ((P.y : Expression Fp) * (P.y : Expression Fp)) = some 0 ∨
          r1csProducts ((P.y : Expression Fp) * (P.y : Expression Fp)) = some 1 :=
        r1csProducts_mul_affine hy hy
      have h_affine : Affine (((mulWire { a := P.x, b := (mulWire { a := P.x, b := P.x }).output n1 }).output n2 : Expression Fp) + Expression.const curveA * (P.x : Expression Fp) + Expression.const curveB) := by
        apply Affine.add
        · apply Affine.add
          · exact hxxx
          · apply Affine.fconst_mul
            exact hx
        · exact Affine.const curveB
      have h_sum : r1csProducts (((mulWire { a := P.x, b := (mulWire { a := P.x, b := P.x }).output n1 }).output n2 : Expression Fp) + Expression.const curveA * (P.x : Expression Fp) + Expression.const curveB) = some 0 :=
        r1csProducts_of_affine h_affine
      rw [show (P.y : Expression Fp) * (P.y : Expression Fp) - (((mulWire { a := P.x, b := (mulWire { a := P.x, b := P.x }).output n1 }).output n2 : Expression Fp) + Expression.const curveA * (P.x : Expression Fp) + Expression.const curveB) =
          (P.y : Expression Fp) * (P.y : Expression Fp) + -(((mulWire { a := P.x, b := (mulWire { a := P.x, b := P.x }).output n1 }).output n2 : Expression Fp) + Expression.const curveA * (P.x : Expression Fp) + Expression.const curveB) from rfl]
      rw [r1csProducts_add, r1csProducts_neg]
      rcases h_prod with h_prod | h_prod <;> simp [h_prod, h_sum]

/-- `isOnCurve` uses only witness-IR. -/
theorem isOnCurve_ir (P : Var Point Fp) :
    UsesIRCirc (assertion Gadgets.isOnCurve P) := by
  apply UsesIRCirc.assertion
  intro n
  have : Gadgets.isOnCurve.main = isOnCurve_main := rfl
  rw [this]
  -- isOnCurve_main: let xx ← mulWire {a:=P.x, b:=P.x}; let xxx ← mulWire {a:=P.x, b:=xx}; assertZero (...)
  apply UsesIRCirc.bind
  · -- First mulWire uses IR
    exact mulWire_ir { a := P.x, b := P.x }
  · intro _
    apply UsesIRCirc.bind
    · -- Second mulWire uses IR
      exact mulWire_ir { a := P.x, b := _ }
    · intro _
      apply UsesIRCirc.assertZero

end Solution.Projected.Proof
