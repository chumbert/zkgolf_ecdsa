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

/-! ## The exception catalogue (plan M3, `docs/projected-exceptions.md`)

Group-level closed forms (M6, `Math/Ladder.lean`) with `H` the offset:
`ep i = H − S + Σ_{l<i} Tfb l` (fixed base), `acc j = C j − (−1)^j • H` (ladder),
`Toff j = X j ± 3H` (alternating offset table). `NonExceptional` lists the 1032 conditions of the
catalogue; each is `a • H ≠ B` with `a ∈ {±1, ±2, ±3, ±4}` and `B` independent of `H`. -/

namespace Offset

variable (Q R Sh S : Point W) (Tfb X C : ℕ → Point W)

def ep (H : Point W) (i : ℕ) : Point W := H - S + ∑ l ∈ Finset.range i, Tfb l
def acc (H : Point W) (j : ℕ) : Point W := C j - ((-1 : ℤ) ^ j) • H
def Toff (H : Point W) (j : ℕ) : Point W := X j + (if Even j then 3 • H else -(3 • H))

def NonExceptional (H : Point W) : Prop :=
  (H ≠ Sh ∧ H ≠ -Sh) ∧
  (∀ i < 128, ep S Tfb H i ≠ Tfb i ∧ ep S Tfb H i ≠ -Tfb i) ∧
  (3 • H ≠ 0 ∧ 3 • H ≠ Q ∧ 3 • H ≠ -Q ∧ 3 • H ≠ R ∧ 3 • H ≠ -R ∧ 3 • H ≠ Q + R ∧ 3 • H ≠ -(Q + R)) ∧
  (∀ j < 256, Toff X H j ≠ acc C H j ∧ Toff X H j ≠ -acc C H j) ∧
  (∀ j < 255, acc C H (j + 1) ≠ 0)

/-- Sum of the fixed-base windows before `i`. -/
def P (i : ℕ) : Point W := ∑ l ∈ Finset.range i, Tfb l

def sgn (j : ℕ) : ℤ := if Even j then 1 else -1

def catalogue : List (ℤ × Point W) :=
  [(1, Sh), (-1, Sh)] ++
  (List.range 128).flatMap (fun i => [(1, S - P Tfb i + Tfb i), (1, S - P Tfb i - Tfb i)]) ++
  [(3, 0), (3, Q), (-3, Q), (3, R), (-3, R), (3, Q + R), (-3, Q + R)] ++
  (List.range 256).flatMap (fun j => [(4 * sgn j, C j - X j), (2 * sgn j, -(C j) - X j)]) ++
  (List.range 255).map (fun j => (-sgn j, C (j + 1)))

theorem catalogue_length : (catalogue Q R Sh S Tfb X C).length = 1032 := by
  simp [catalogue, List.length_flatMap]

theorem catalogue_coeff : ∀ p ∈ catalogue Q R Sh S Tfb X C, p.1 ≠ 0 ∧ p.1.natAbs ≤ 4 := by
  intro p hp
  simp only [catalogue, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map,
    List.mem_range, List.not_mem_nil, or_false] at hp
  rcases hp with ((((h | h) | ⟨i, _, h | h⟩) | h) | ⟨j, _, h | h⟩) | ⟨j, _, rfl⟩ <;>
    (try subst h) <;> (try (rcases h with h | h | h | h | h | h | h <;> subst h)) <;>
    simp [sgn] <;> split_ifs <;> simp

theorem zsmul_three (H : Point W) : (3 : ℤ) • H = 3 • H := by
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, natCast_zsmul]

theorem nonexceptional_of_catalogue (H : Point W)
    (hall : ∀ p ∈ catalogue Q R Sh S Tfb X C, p.1 • H ≠ p.2) :
    NonExceptional Q R Sh S Tfb X C H := by
  have mem1 : ∀ p ∈ [((1 : ℤ), Sh), (-1, Sh)], p ∈ catalogue Q R Sh S Tfb X C := by
    intro p hp; simp only [catalogue, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl hp)))
  have mem2 : ∀ i < 128, ∀ p ∈ [((1 : ℤ), S - P Tfb i + Tfb i), (1, S - P Tfb i - Tfb i)],
      p ∈ catalogue Q R Sh S Tfb X C := by
    intro i hi p hp; simp only [catalogue, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hp⟩))))
  have mem3 : ∀ p ∈ [((3 : ℤ), (0 : Point W)), (3, Q), (-3, Q), (3, R), (-3, R), (3, Q + R), (-3, Q + R)],
      p ∈ catalogue Q R Sh S Tfb X C := by
    intro p hp; simp only [catalogue, List.mem_append]; exact Or.inl (Or.inl (Or.inr hp))
  have mem4 : ∀ j < 256, ∀ p ∈ [(4 * sgn j, C j - X j), (2 * sgn j, -(C j) - X j)],
      p ∈ catalogue Q R Sh S Tfb X C := by
    intro j hj p hp; simp only [catalogue, List.mem_append]
    exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hp⟩))
  have mem5 : ∀ j < 255, (-sgn j, C (j + 1)) ∈ catalogue Q R Sh S Tfb X C := by
    intro j hj; simp only [catalogue, List.mem_append]
    exact Or.inr (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h; apply hall ((1 : ℤ), Sh) (mem1 _ (by simp)); simp [h]
  · intro h; apply hall ((-1 : ℤ), Sh) (mem1 _ (by simp)); simp [h]
  · intro i hi
    constructor
    · intro h; apply hall ((1 : ℤ), S - P Tfb i + Tfb i) (mem2 i hi _ (by simp)); simp only [one_smul]
      rw [← h]; simp only [ep, P]; abel
    · intro h; apply hall ((1 : ℤ), S - P Tfb i - Tfb i) (mem2 i hi _ (by simp)); simp only [one_smul]
      rw [show S - P Tfb i - Tfb i = S - P Tfb i + -Tfb i by abel, ← h]; simp only [ep, P]; abel
  · intro h; apply hall ((3 : ℤ), (0 : Point W)) (mem3 _ (by simp)); simp only [zsmul_three]; exact h
  · intro h; apply hall ((3 : ℤ), Q) (mem3 _ (by simp)); simp only [zsmul_three]; exact h
  · intro h; apply hall ((-3 : ℤ), Q) (mem3 _ (by simp)); simp only [neg_zsmul, zsmul_three, h, neg_neg]
  · intro h; apply hall ((3 : ℤ), R) (mem3 _ (by simp)); simp only [zsmul_three]; exact h
  · intro h; apply hall ((-3 : ℤ), R) (mem3 _ (by simp)); simp only [neg_zsmul, zsmul_three, h, neg_neg]
  · intro h; apply hall ((3 : ℤ), Q + R) (mem3 _ (by simp)); simp only [zsmul_three]; exact h
  · intro h; apply hall ((-3 : ℤ), Q + R) (mem3 _ (by simp)); simp only [neg_zsmul, zsmul_three, h, neg_neg]
  · intro j hj
    have h4 := hall (4 * sgn j, C j - X j) (mem4 j hj _ (by simp))
    have h2 := hall (2 * sgn j, -(C j) - X j) (mem4 j hj _ (by simp))
    simp only at h4 h2
    by_cases he : Even j
    · have hp : ((-1 : ℤ) ^ j) = 1 := he.neg_one_pow
      have hs : sgn j = 1 := by simp [sgn, he]
      simp only [Toff, acc, hp, hs, he, ite_true, one_zsmul, mul_one] at h4 h2 ⊢
      constructor
      · intro h; apply h4
        rw [show C j = X j + 3 • H + H by rw [h]; abel]; module
      · intro h; apply h2
        rw [show C j = -(X j + 3 • H) + H by rw [neg_eq_iff_eq_neg.mpr h]; abel]; module
    · have ho : Odd j := Nat.not_even_iff_odd.mp he
      have hp : ((-1 : ℤ) ^ j) = -1 := ho.neg_one_pow
      have hs : sgn j = -1 := by simp [sgn, he]
      simp only [Toff, acc, hp, hs, he, ite_false, neg_one_zsmul, sub_neg_eq_add] at h4 h2 ⊢
      constructor
      · intro h; apply h4
        rw [show C j = X j + -(3 • H) - H by rw [h]; abel]; module
      · intro h; apply h2
        rw [show C j = -(X j + -(3 • H)) - H by rw [neg_eq_iff_eq_neg.mpr h]; abel]; module
  · intro j hj h
    apply hall _ (mem5 j hj)
    simp only [acc] at h
    have hC : C (j + 1) = ((-1 : ℤ) ^ (j + 1)) • H := sub_eq_zero.mp h
    rw [hC]
    by_cases he : Even j
    · have : ¬ Even (j + 1) := Nat.not_even_iff_odd.mpr (Even.add_one he)
      simp [sgn, he, (Nat.not_even_iff_odd.mp this).neg_one_pow]
    · have : Even (j + 1) := (Nat.not_even_iff_odd.mp he).add_one
      simp [sgn, he, this.neg_one_pow]

end Offset

open Offset in
/-- Plan M3: `Good` for the catalogue implies every non-exceptionality condition with `H = c • G`. -/
theorem good_implies_nonexceptional (Q R Sh S : Point W) (Tfb X C : ℕ → Point W) (c : ℕ) :
    Good (fun k => ((catalogue Q R Sh S Tfb X C).get k).1)
      (fun k => ((catalogue Q R Sh S Tfb X C).get k).2) c →
    NonExceptional Q R Sh S Tfb X C ((c : ℤ) • G) := by
  intro hg
  apply nonexceptional_of_catalogue
  intro p hp
  obtain ⟨k, rfl⟩ := List.get_of_mem hp
  exact hg k

open Offset in
/-- Plan M3: some offset `c ∈ [1, N_H]` avoids every exceptional case. -/
theorem exists_nonexceptional (Q R Sh S : Point W) (Tfb X C : ℕ → Point W) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ N_H ∧ NonExceptional Q R Sh S Tfb X C ((c : ℤ) • G) := by
  have hm : (catalogue Q R Sh S Tfb X C).length < N_H := by
    rw [catalogue_length]; unfold N_H; omega
  obtain ⟨c, hc1, hc2, hg⟩ := exists_good hm _
    (fun k => catalogue_coeff Q R Sh S Tfb X C _ (List.get_mem _ k)) _
  exact ⟨c, hc1, hc2, good_implies_nonexceptional Q R Sh S Tfb X C c hg⟩

end Solution.Projected
