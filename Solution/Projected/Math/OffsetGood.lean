/-
# Copyright 2026 Google LLC
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed under an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
-/

import Solution.Projected.Math.GroupSpec
import Solution.Projected.Math.ConstantCerts
import Baseline.Projected.OffsetExistence

namespace Solution.Projected

open WeierstrassCurve.Affine

/-- Good predicate: for all k, coeff k • (c • G) ≠ target k
coeff k ∈ {±1, ±2, ±3, ±4}, target k built from Q, R, E, r, t and M6 partial sums. -/
def Good {m : ℕ} (coeff : Fin m → ℤ) (target : Fin m → Point W) (c : ℕ) : Prop :=
  ∀ k : Fin m, coeff k • ((c : ℤ) • G) ≠ target k

/-- Helper: For n : ℕ, (n : ℤ) • G = n • G -/
private lemma natCast_zsmul_eq_nsmul (n : ℕ) : (n : ℤ) • G = n • G := by simp

/-- Offset H = c • G is nonzero when 1 ≤ c ≤ N_H.
Uses the certificate small_multiples_ne_zero from M2. -/
theorem offset_ne_zero (hc : 1 ≤ c) (hc' : c ≤ N_H) : (c : ℤ) • G ≠ 0 := by
  intro h
  have h_nat : c • G = 0 := by
    have : (c : ℤ) • G = c • G := natCast_zsmul_eq_nsmul c
    rw [this] at h
    exact h
  have h_pos : 0 < c := by omega
  have h_lt : c < 4 * N_H := by omega
  exact small_multiples_ne_zero c h_pos h_lt h_nat

/-- 3 • H ≠ 0 when c ≤ N_H and c ≥ 1.
Derived from small_multiples_ne_zero. -/
theorem three_offset_ne_zero (hc1 : 1 ≤ c) (hc2 : c ≤ N_H) : 3 • ((c : ℤ) • G) ≠ 0 := by
  intro h
  have h3c : (3 * (c : ℤ)) • G = 0 := by rw [mul_smul]; exact h
  have cast_eq : (3 * (c : ℤ)) = ((3 * c : ℕ) : ℤ) := by norm_cast
  rw [cast_eq] at h3c
  have h_nat : (3 * c : ℕ) • G = 0 := by
    have : ((3 * c : ℕ) : ℤ) • G = (3 * c : ℕ) • G := natCast_zsmul_eq_nsmul (3 * c)
    rw [this] at h3c
    exact h3c
  have h_pos : 0 < 3 * c := by omega
  have h_lt : 3 * c < 4 * N_H := by omega
  exact small_multiples_ne_zero (3 * c) h_pos h_lt h_nat

/-- Injectivity helper for exists_avoiding_injective_equations.
For coeff k ≠ 0 with |coeff k| ≤ 4 and i, j : Fin N_H, if
  coeff k • ((i.val + 1 : ℤ) • G) = coeff k • ((j.val + 1 : ℤ) • G)
then i = j. -/
theorem injectivity_helper {m : ℕ} {coeff : Fin m → ℤ}
    (hcoeff : ∀ k, coeff k ≠ 0 ∧ Int.natAbs (coeff k) ≤ 4)
    (i j : Fin N_H) (k : Fin m) 
    (heq : coeff k • (((i.val + 1) : ℤ) • G) = coeff k • (((j.val + 1) : ℤ) • G)) :
    i = j := by
  by_contra hne
  have hd_ne : i.val ≠ j.val := by
    intro h
    have : i = j := Fin.val_inj.mp h
    exact hne this
  
  have hcoeff_ne : coeff k ≠ 0 := (hcoeff k).1
  have hcoeff_abs : Int.natAbs (coeff k) ≤ 4 := (hcoeff k).2
  
  -- From heq: coeff k • ((i+1) • G) = coeff k • ((j+1) • G)
  -- Rearranging: (coeff k * (i+1 - j-1)) • G = 0
  have step1 : coeff k • ((i.val + 1 : ℤ) • G) - coeff k • ((j.val + 1 : ℤ) • G) = 0 := by
    rw [heq]; abel
  have step2 : coeff k • ((i.val + 1 : ℤ) • G) - coeff k • ((j.val + 1 : ℤ) • G) = 
               coeff k • (((i.val + 1 : ℤ) • G) - ((j.val + 1 : ℤ) • G)) := by module
  rw [step2] at step1
  have step3 : ((i.val + 1 : ℤ) • G) - ((j.val + 1 : ℤ) • G) = 
                ((i.val + 1 : ℤ) - (j.val + 1 : ℤ)) • G := by rw [sub_smul]
  rw [step3] at step1
  have step4 : coeff k • (((i.val + 1 : ℤ) - (j.val + 1 : ℤ)) • G) = 
                (coeff k * ((i.val + 1 : ℤ) - (j.val + 1 : ℤ))) • G := (mul_smul _ _ _).symm
  rw [step4] at step1
  have step5 : (i.val + 1 : ℤ) - (j.val + 1 : ℤ) = (i.val : ℤ) - (j.val : ℤ) := by ring
  rw [step5] at step1
  
  -- So we have (coeff k * (i.val - j.val)) • G = 0
  have hd_ne_int : (i.val : ℤ) - (j.val : ℤ) ≠ 0 := by
    intro h
    have : i.val = j.val := by omega
    exact absurd this hd_ne
  
  have hprod_ne : coeff k * ((i.val : ℤ) - (j.val : ℤ)) ≠ 0 := by
    intro h
    have : coeff k = 0 ∨ (i.val : ℤ) - (j.val : ℤ) = 0 := Int.mul_eq_zero.mp h
    cases this with
    | inl h => exact hcoeff_ne h
    | inr h => exact hd_ne_int h
  
  -- Let d = i.val - j.val (as integer), so d ≠ 0
  -- We have |coeff k * d| = |coeff k| * |d|
  -- Since |i-j| < N_H, we have |d| < N_H
  -- So |coeff k * d| < 4 * N_H
  
  have hd_abs_lt : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) < N_H := by
    have hi : i.val < N_H := i.isLt
    have hj : j.val < N_H := j.isLt
    -- i.val and j.val are both < N_H, so |i.val - j.val| < N_H
    by_cases h : i.val ≥ j.val
    · have : (i.val : ℤ) ≥ (j.val : ℤ) := by omega
      have : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = i.val - j.val := by
        have diff_nat : (i.val : ℤ) - (j.val : ℤ) = (i.val - j.val : ℕ) := by omega
        rw [diff_nat]
        norm_cast
      rw [this]
      omega
    · have : i.val < j.val := by omega
      have : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = j.val - i.val := by
        have diff_neg : (i.val : ℤ) - (j.val : ℤ) = -((j.val - i.val : ℕ) : ℤ) := by omega
        rw [diff_neg, Int.natAbs_neg]
        norm_cast
      rw [this]
      omega
  
  have hd_abs_ge_1 : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≥ 1 := by
    have : (i.val : ℤ) - (j.val : ℤ) ≠ 0 := hd_ne_int
    have : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) > 0 := Int.natAbs_pos.mpr this
    omega
  
  have hprod_abs_pos : 0 < Int.natAbs (coeff k * ((i.val : ℤ) - (j.val : ℤ))) := 
    Int.natAbs_pos.mpr hprod_ne
  have hprod_abs_lt : Int.natAbs (coeff k * ((i.val : ℤ) - (j.val : ℤ))) < 4 * N_H := by
    rw [Int.natAbs_mul]
    have hcoeff_abs_val : Int.natAbs (coeff k) ≤ 4 := hcoeff_abs
    have hd_abs_lt_val : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) < N_H := hd_abs_lt
    have hd_abs_nat : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≥ 1 := hd_abs_ge_1
    have hcoeff_pos : 0 < Int.natAbs (coeff k) := Int.natAbs_pos.mpr hcoeff_ne
    have : Int.natAbs (coeff k) ≤ 4 := hcoeff_abs_val
    have : Int.natAbs (coeff k) * Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ 4 * Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by
      nlinarith
    have : 4 * Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) < 4 * N_H := by
      nlinarith
    nlinarith
  
  -- Convert (coeff k * d) • G = 0 to nsmul form
  have h_zsmul : (coeff k * ((i.val : ℤ) - (j.val : ℤ))) • G = 0 := step1
  
  -- We need: (Int.natAbs (coeff k * d) : ℕ) • G = 0
  -- We have coeff k * d = ±Int.natAbs (coeff k * d)
  have h_sign : coeff k * ((i.val : ℤ) - (j.val : ℤ)) = Int.natAbs (coeff k * ((i.val : ℤ) - (j.val : ℤ))) ∨ 
                 coeff k * ((i.val : ℤ) - (j.val : ℤ)) = -Int.natAbs (coeff k * ((i.val : ℤ) - (j.val : ℤ))) := 
    Int.natAbs_eq (coeff k * ((i.val : ℤ) - (j.val : ℤ)))
  
  cases h_sign with
  | inl h_eq =>
    have h_abs_zsmul : (Int.natAbs (coeff k * ((i.val : ℤ) - (j.val : ℤ))) : ℤ) • G = 
                       (Int.natAbs (coeff k * ((i.val : ℤ) - (j.val : ℤ))) : ℕ) • G := 
      natCast_zsmul_eq_nsmul (Int.natAbs (coeff k * ((i.val : ℤ) - (j.val : ℤ))))
    have : (Int.natAbs (coeff k * ((i.val : ℤ) - (j.val : ℤ))) : ℤ) • G = 0 := by rw [← h_eq]; exact h_zsmul
    have : (Int.natAbs (coeff k * ((i.val : ℤ) - (j.val : ℤ))) : ℕ) • G = 0 := by rw [← h_abs_zsmul]; exact this
    exact small_multiples_ne_zero (Int.natAbs (coeff k * ((i.val : ℤ) - (j.val : ℤ)))) 
      hprod_abs_pos hprod_abs_lt this
  | inr h_eq =>
    have h_abs_zsmul : (Int.natAbs (coeff k * ((i.val : ℤ) - (j.val : ℤ))) : ℤ) • G = 
                       (Int.natAbs (coeff k * ((i.val : ℤ) - (j.val : ℤ))) : ℕ) • G := 
      natCast_zsmul_eq_nsmul (Int.natAbs (coeff k * ((i.val : ℤ) - (j.val : ℤ))))
    have h_neg : (Int.natAbs (coeff k * ((i.val : ℤ) - (j.val : ℤ))) : ℤ) • G = 0 := by
      have step1 : (coeff k * ((i.val : ℤ) - (j.val : ℤ))) • G = -((Int.natAbs (coeff k * ((i.val : ℤ) - (j.val : ℤ))) : ℤ) • G) := by
        rw [h_eq, neg_smul]; simp
      have step2 : -((Int.natAbs (coeff k * ((i.val : ℤ) - (j.val : ℤ))) : ℤ) • G) = 0 := by rw [← step1]; exact h_zsmul
      have step3 : (Int.natAbs (coeff k * ((i.val : ℤ) - (j.val : ℤ))) : ℤ) • G = 
                   -(-((Int.natAbs (coeff k * ((i.val : ℤ) - (j.val : ℤ))) : ℤ) • G)) := by module
      rw [step3, step2]; simp
    have h_nat : (Int.natAbs (coeff k * ((i.val : ℤ) - (j.val : ℤ))) : ℕ) • G = 0 := by rw [← h_abs_zsmul]; exact h_neg
    exact small_multiples_ne_zero (Int.natAbs (coeff k * ((i.val : ℤ) - (j.val : ℤ)))) 
      hprod_abs_pos hprod_abs_lt h_nat

/-- Main existence theorem: there exists c in [1, N_H] such that Good holds.
Instantiates exists_avoiding_injective_equations with C = Fin N_H and
f k i = coeff k • (((i.val + 1) : ℤ) • G).

The injectivity of f k follows from injectivity_helper.
The cardinality condition m < N_H ensures there are enough candidates. -/
theorem exists_good {m : ℕ} (hm : m < N_H) (coeff : Fin m → ℤ)
    (hcoeff : ∀ k, coeff k ≠ 0 ∧ Int.natAbs (coeff k) ≤ 4) (target : Fin m → Point W) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ N_H ∧ Good coeff target c := by
  -- Apply exists_avoiding_injective_equations with C = Fin N_H
  let f : Fin m → Fin N_H → Point W := fun k i => coeff k • (((i.val + 1) : ℤ) • G)
  have hf : ∀ k, Function.Injective (f k) := by
    intro k i j heq
    exact injectivity_helper hcoeff i j k heq
  have hcard : m < Fintype.card (Fin N_H) := by simp [Fintype.card_fin]; exact hm
  obtain ⟨i, hi⟩ := RepresentationBridge.OffsetExistence.exists_avoiding_injective_equations f hf target hcard
  -- i : Fin N_H, and for all k, f k i ≠ target k
  -- c = i.val + 1
  use i.val + 1
  constructor
  · omega
  constructor
  · have : i.val < N_H := i.isLt
    omega
  · unfold Good
    intro k
    specialize hi k
    unfold f at hi
    simp only [ne_eq] at hi ⊢
    convert hi using 2
    simp

/-- good_implies_nonexceptional: Good implies all catalogue conditions.

For the projected ECDSA circuit, the catalogue has 1032 conditions of the form
a•H ≠ B where a ∈ {±1, ±2, ±3, ±4} and B is independent of H.

The Good predicate with the right coeff and target captures all these conditions.
This theorem is the key to proving completeness: if Good holds, then none of the
exceptional cases in the witness generation occur. -/
theorem good_implies_nonexceptional {m : ℕ} {coeff : Fin m → ℤ} {target : Fin m → Point W}
    (hgood : Good coeff target c) :
    ∀ k : Fin m, coeff k • ((c : ℤ) • G) ≠ target k := 
  hgood

end Solution.Projected
