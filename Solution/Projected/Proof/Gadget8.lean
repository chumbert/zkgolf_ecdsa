import Solution.Projected.Gadgets
import Solution.Projected.Proof.Util
import Solution.Projected.Math.Bits
import Challenge.Utils.CostR1CS
import Challenge.Utils.WitgenIR

/-!
# G8: Cost, R1CS, and witness-IR lemmas for bit recomposition rows
-/

set_option autoImplicit false

namespace Solution.Projected.Gadgets

open Challenge.Specs.ECDSAP256
open Challenge.CostR1CS

/-! ## Soundness and completeness for recomposition -/

/-- Soundness: if the recomposition constraint holds with boolean bits, then the
    field value equals the natural number sum of bits times powers of 2, and that
    natural number sum is less than 2^256. -/
theorem recompose_soundness (b : Fin 256 → Fp) (hb : ∀ k, b k = 0 ∨ b k = 1) (x : Fp)
    (h : (∑ k : Fin 256, (2 : Fp) ^ k.val * b k) - x = 0) :
    x = ((∑ k : Fin 256, (b k).val * (2 : ℕ)^k.val : ℕ) : Fp) ∧
    (∑ k : Fin 256, (b k).val * (2 : ℕ)^k.val : ℕ) < 2 ^ 256 := by
  have h_eq : (∑ k : Fin 256, (2 : Fp) ^ k.val * b k) = x := sub_eq_zero.mp h
  -- Rewrite to match bits_sum_cast form: b k * ((2 : ℕ)^k.val : Fp)
  have h_rewrite : (∑ k : Fin 256, (2 : Fp) ^ k.val * b k) = 
      (∑ k : Fin 256, b k * (2 : ℕ)^k.val : Fp) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
    rfl
  rw [h_rewrite] at h_eq
  have h_cast := bits_sum_cast b hb
  rw [h_cast] at h_eq
  constructor
  · exact h_eq.symm
  · exact bits_sum_lt b hb

/-- Completeness: for any N < 2^256, there exist boolean bits such that the
    recomposition constraint holds. -/
theorem recompose_completeness (N : ℕ) (hN : N < 2 ^ 256) :
    ∃ b : Fin 256 → Fp, (∀ k, b k = 0 ∨ b k = 1) ∧
      (∑ k : Fin 256, (2 : Fp) ^ k.val * b k) - (N : Fp) = 0 := by
  obtain ⟨b, hb_bool, hb_sum⟩ := exists_bits N hN
  use b
  constructor
  · exact hb_bool
  · have h_cast := bits_sum_cast b hb_bool
    have h_eq2 : (∑ k : Fin 256, (2 : Fp) ^ k.val * b k) = (∑ k : Fin 256, b k * (2 : ℕ)^k.val) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_comm]
      rfl
    calc (∑ k : Fin 256, (2 : Fp) ^ k.val * b k) - (N : Fp)
      _ = (∑ k : Fin 256, b k * (2 : ℕ)^k.val) - (N : Fp) := by rw [h_eq2]
      _ = ((∑ k : Fin 256, (b k).val * (2 : ℕ)^k.val : ℕ) : Fp) - (N : Fp) := by
          rw [h_cast]
      _ = (N : Fp) - (N : Fp) := by rw [hb_sum]
      _ = 0 := by ring

end Solution.Projected.Gadgets

namespace Solution.Projected.Proof

open Challenge.CostR1CS
open Challenge.CostR1CS.Lemmas
open Challenge.WitgenIR
open Solution.Projected.Gadgets

/-! ## Cost lemma for a single recomposition row -/

/-- A single recomposition row (assertZero of a difference) has cost 0/1. -/
theorem recompose_cost (e x : Expression Fp) :
    CostIs (Circuit.assertZero (e - x)) ⟨0, 1⟩ :=
  CostIs.assertZero _

/-! ## R1CS lemma for a single recomposition row -/

/-- A single recomposition row is single-row R1CS when both sides are affine. -/
theorem recompose_r1cs (e x : Expression Fp) (he : Affine e) (hx : Affine x) :
    IsR1CSCirc (Circuit.assertZero (e - x)) := by
  apply IsR1CSCirc.assertZero
  -- e - x is affine, so it has 0 products and is an R1CS row
  have h_diff : Affine (e - x) := Affine.sub he hx
  -- For affine expressions, r1csProducts is some 0
  have : r1csProducts (e - x) = some 0 := r1csProducts_of_affine h_diff
  simp [isR1CSRow, this]

/-! ## Witness-IR lemma for a single recomposition row -/

/-- A single recomposition row uses only witness-IR. -/
theorem recompose_ir (e x : Expression Fp) :
    UsesIRCirc (Circuit.assertZero (e - x)) :=
  UsesIRCirc.assertZero _

/-! ## Affinity of the folded sum -/

/-- One term in the bit sum is affine when the bit is affine. -/
theorem foldlBitSum_affine_term (bits : Fin 256 → Expression Fp) 
    (hbits : ∀ k, Affine (bits k)) (i : Fin 256) :
    Affine ((2 : Fp) ^ i.val * bits i) := by
  have h_bit : Affine (bits i) := hbits i
  show Affine (Expression.const ((2 : Fp) ^ i.val) * bits i)
  apply Affine.fconst_mul
  exact h_bit

/-- The expression built by one fold step for bit recomposition is affine when
    the accumulator and bit are affine. -/
theorem foldlBitSum_affine_step (acc : Expression Fp) (bits_k : Expression Fp)
    (hacc : Affine acc) (hbits : Affine bits_k) (i : Fin 256) :
    Affine (acc + (2 : Fp) ^ i.val * bits_k) := by
  apply Affine.add hacc
  -- Need to show that (2 : Fp) ^ i.val * bits_k is affine
  have : Affine ((2 : Fp) ^ i.val * bits_k) := by
    show Affine (Expression.const ((2 : Fp) ^ i.val) * bits_k)
    apply Affine.fconst_mul
    exact hbits
  exact this

end Solution.Projected.Proof
