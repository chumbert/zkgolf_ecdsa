/-
# Copyright 2026 Google LLC.
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
# CONDITIONS OF ANY KIND, either express or implied. See the License for the
# specific language governing permissions and limitations under the License.
-/

import Challenge.Specs.ECDSAP256
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Bitwise
import Solution.Projected.Math.Comparator

namespace Solution.Projected

open Challenge.Specs.ECDSAP256

/-! ## Bit recomposition lemmas (plan M5)

These lemmas connect boolean bit vectors in the field K with their natural number
interpretation, and establish the completeness of boolean decompositions.
-/

/-- Sum of 256 booleans, each multiplied by a power of 2, equals the cast of the
    corresponding Nat sum. -/
theorem bits_sum_cast (b : Fin 256 → K) (hb : ∀ k, b k = 0 ∨ b k = 1) :
    (∑ k : Fin 256, b k * (2 : ℕ)^k.val : K) = ((∑ k : Fin 256, (b k).val * (2 : ℕ)^k.val : ℕ) : K) := by
  -- For each boolean b k, b k = ↑((b k).val)
  have heq : ∀ k, (b k : K) = ((b k).val : K) := by
    intro k
    cases hb k with
    | inl h => rw [h, ZMod.val_zero, Nat.cast_zero]
    | inr h => rw [h, ZMod.val_one, Nat.cast_one]
  -- Rewrite each term: b k * ↑(2^k.val) = ↑((b k).val) * ↑(2^k.val) = ↑((b k).val * 2^k.val)
  have : ∀ k, (b k * (2 : ℕ)^k.val : K) = ↑((b k).val * (2 : ℕ)^k.val) := by
    intro k
    show (b k * ↑(2 ^ k.val) : K) = ↑((b k).val * (2 ^ k.val))
    cases hb k with
    | inl h => rw [h]; norm_cast
    | inr h => rw [h]; norm_cast
  simp_rw [this, ← Nat.cast_sum]

/-- The natural number sum of boolean values times powers of 2 is bounded by 2^256. -/
theorem bits_sum_lt (b : Fin 256 → K) (hb : ∀ k, b k = 0 ∨ b k = 1) :
    (∑ k : Fin 256, (b k).val * (2 : ℕ)^k.val : ℕ) < 2^256 := by
  -- The sum is at most 2^256 - 1
  have h_bound : ∀ k, (b k).val * (2 : ℕ)^k.val ≤ (2 : ℕ)^k.val := by
    intro k
    cases hb k with
    | inl h => rw [h, ZMod.val_zero, Nat.zero_mul]; exact Nat.zero_le _
    | inr h => rw [h, ZMod.val_one, Nat.one_mul]
  calc (∑ k : Fin 256, (b k).val * (2 : ℕ)^k.val : ℕ)
    _ ≤ ∑ k : Fin 256, (2 : ℕ)^k.val := Finset.sum_le_sum (fun k _ => h_bound k)
    _ = 2^256 - 1 := by
      have : (∑ k : Fin 256, (2 : ℕ)^k.val : ℕ) = ∑ k ∈ Finset.range 256, (2 : ℕ)^k := by
        rw [Finset.sum_fin_eq_sum_range]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_range] at hk
        simp [hk]
      rw [this]
      have geo : ∀ n, ∑ k ∈ Finset.range n, (2 : ℕ)^k = 2^n - 1 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          simp [pow_succ]
          omega
      exact geo 256
    _ < 2^256 := by omega

/-- If the natural number sum is less than the curve order n, then the .val of the
    field sum equals the natural number sum. -/
theorem bits_val_eq (b : Fin 256 → K) (hb : ∀ k, b k = 0 ∨ b k = 1)
    (h : (∑ k : Fin 256, (b k).val * (2 : ℕ)^k.val : ℕ) < n) :
    (∑ k : Fin 256, b k * (2 : ℕ)^k.val : K).val = (∑ k : Fin 256, (b k).val * (2 : ℕ)^k.val : ℕ) := by
  have h_lt_p : (∑ k : Fin 256, (b k).val * (2 : ℕ)^k.val : ℕ) < p := by
    calc (∑ k : Fin 256, (b k).val * (2 : ℕ)^k.val : ℕ)
      _ < n := h
      _ < p := by decide
  rw [bits_sum_cast b hb, ZMod.val_natCast_of_lt h_lt_p]

/-- Binary expansion: `Σ_{k<L} [N.testBit k] · 2^k = N` for `N < 2^L`. -/
theorem testBit_sum (L : ℕ) : ∀ N, N < 2 ^ L →
    (∑ k ∈ Finset.range L, (if N.testBit k then 1 else 0) * 2 ^ k) = N := by
  induction L with
  | zero => intro N h; simp at h; simp [h]
  | succ L ih =>
    intro N hN
    have hpos : 0 < 2 ^ L := Nat.two_pow_pos L
    rw [Finset.sum_range_succ]
    have hlow : (∑ k ∈ Finset.range L, (if N.testBit k then 1 else 0) * 2 ^ k) = N % 2 ^ L := by
      conv_rhs => rw [← ih (N % 2 ^ L) (Nat.mod_lt _ hpos)]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Nat.testBit_mod_two_pow]
      simp [Finset.mem_range.mp hk]
    rw [hlow]
    have ht : N / 2 ^ L < 2 := by
      rw [Nat.div_lt_iff_lt_mul hpos]; rw [pow_succ] at hN; omega
    have tb : N.testBit L = decide (N / 2 ^ L % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    have hdec := Nat.mod_add_div N (2 ^ L)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp ht) with h0 | h1
    · rw [tb, h0]; simp; rw [h0] at hdec; omega
    · rw [tb, h1]; simp; rw [h1] at hdec; omega

/-- Plan M5: every `N < 2^256` has a boolean decomposition. -/
theorem exists_bits (N : ℕ) (hN : N < 2^256) :
    ∃ b : Fin 256 → K, (∀ k, b k = 0 ∨ b k = 1) ∧
      (∑ k : Fin 256, (b k).val * (2 : ℕ)^k.val : ℕ) = N := by
  refine ⟨fun k => if N.testBit k.val then 1 else 0, fun k => by dsimp only; split_ifs <;> simp, ?_⟩
  have hval : ∀ k : Fin 256, ((if N.testBit k.val then (1 : K) else 0)).val =
      if N.testBit k.val then 1 else 0 := by
    intro k; split_ifs <;> simp [ZMod.val_one]
  simp only [hval]
  rw [Fin.sum_univ_eq_sum_range (fun k => (if N.testBit k then 1 else 0) * 2 ^ k) 256]
  exact testBit_sum 256 N hN

theorem digest_lift (digest : K) (E : ℕ) (hE_lt : E < 2^256) (hE_cast : (E : K) = digest) :
    ∃ b : Fin 256 → K, (∀ k, b k = 0 ∨ b k = 1) ∧
      (∑ k : Fin 256, b k * (2 : ℕ)^k.val : K) = digest := by
  obtain ⟨b, hb_bool, hb_sum⟩ := exists_bits E hE_lt
  use b
  constructor
  · exact hb_bool
  · rw [bits_sum_cast b hb_bool]
    have : (∑ k : Fin 256, (b k).val * (2 : ℕ)^k.val : ℕ) = E := hb_sum
    rw [this, hE_cast]

end Solution.Projected
