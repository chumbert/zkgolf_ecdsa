/-
# Copyright 2026 Google LLC.
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
# CONDITIONS OF ANY KIND, either express or implied. See the License for the
# specific language governing permissions and limitations under the License.
-/

import Solution.Projected.Math.ConstantCerts
import Solution.Projected.Math.GroupSpec
import Baseline.Projected.OffsetExistence

namespace Solution.Projected

open Challenge.Specs.ECDSAP256

/-! ## Fixed-base telescope (plan M6, part a)

Pure AddCommGroup lemmas: `T_i = (4 + d_i)·4^i • G`, `S = Σ_{i<128} 4·4^i • G`,
`ep_0 = H − S`, `ep_{i+1} = ep_i + T_i` ⇒ `ep_128 = H + (Σ d_i 4^i) • G`,
and `Σ d_i 4^i = Σ e_k 2^k` when `d_i = e_{2i} + 2 e_{2i+1}`.

Partial-sum closed forms `ep_i = H − S + P_i` exported for M3.
-/

/-- Fixed-base telescoping sum: ep_128 = H + (Σ d_i 4^i) • G.

    With `S = Σ_{i<128} 4·4^i • G`, `ep_0 = H − S`,
    `ep_{i+1} = ep_i + (4 + d_i)·4^i • G` for all i < 128,
    we obtain `ep_128 = H + (Σ_{i<128} d_i·4^i) • G`. -/
theorem fixedBase_telescope :
    ∀ (H : WeierstrassCurve.Affine.Point W) (d : Fin 128 → ℕ),
      (H + (- ((∑ i : Fin 128, 4 * (4 : ℕ) ^ i.val) • G))) +
        ∑ j : Fin 128, ((4 + d j) * (4 : ℕ) ^ j.val) • G =
      H + (∑ i : Fin 128, d i * (4 : ℕ) ^ i.val) • G := by
  intro H d
  -- Rearrange: (H - S) + Σ (4 + d_j) * 4^j • G = H + Σ d_j * 4^j • G
  -- First, expand (4 + d_j) * 4^j = 4 * 4^j + d_j * 4^j
  have h_dist : ∀ j, ((4 + d j) * (4 : ℕ) ^ j.val) • G =
                     (4 * (4 : ℕ) ^ j.val) • G + (d j * (4 : ℕ) ^ j.val) • G := by
    intro j
    have : (4 + d j) * (4 : ℕ) ^ j.val = 4 * (4 : ℕ) ^ j.val + d j * (4 : ℕ) ^ j.val := by ring
    rw [this, add_nsmul]
  -- Apply to the sum
  have h_sum : ∑ j : Fin 128, ((4 + d j) * (4 : ℕ) ^ j.val) • G =
                ∑ j : Fin 128, (4 * (4 : ℕ) ^ j.val) • G + ∑ j : Fin 128, (d j * (4 : ℕ) ^ j.val) • G := by
    have h1 : ∑ j : Fin 128, ((4 + d j) * (4 : ℕ) ^ j.val) • G =
               ∑ j : Fin 128, ((4 * (4 : ℕ) ^ j.val) • G + (d j * (4 : ℕ) ^ j.val) • G) := by
      apply Finset.sum_congr rfl
      intro j _
      exact h_dist j
    rw [h1, Finset.sum_add_distrib]
  rw [h_sum]
  -- Now we have: (H - S) + Σ 4*4^j • G + Σ d_j*4^j • G
  -- And S = Σ 4*4^j • G
  have h_S : (∑ i : Fin 128, 4 * (4 : ℕ) ^ i.val : ℕ) • G = ∑ i : Fin 128, (4 * (4 : ℕ) ^ i.val) • G := by
    -- (∑ n_i) • a = ∑ (n_i • a) by induction on the sum
    have h_ind (s : Finset (Fin 128)) : (∑ i ∈ s, 4 * (4 : ℕ) ^ i.val) • G = ∑ i ∈ s, (4 * (4 : ℕ) ^ i.val) • G := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        rw [add_nsmul]
        rw [ih]
    exact h_ind Finset.univ
  rw [h_S]
  -- Now: (H - Σ 4*4^j • G) + Σ 4*4^j • G + Σ d_j*4^j • G = H + Σ d_j*4^j • G
  -- Use group algebra manually
  have h_cancel : (H + (- ∑ i : Fin 128, (4 * (4 : ℕ) ^ i.val) • G)) +
                   ∑ j : Fin 128, (4 * (4 : ℕ) ^ j.val) • G = H := by
    have : (H + (- ∑ i : Fin 128, (4 * (4 : ℕ) ^ i.val) • G)) +
            ∑ j : Fin 128, (4 * (4 : ℕ) ^ j.val) • G =
           (H + (- ∑ i : Fin 128, (4 * (4 : ℕ) ^ i.val) • G + ∑ j : Fin 128, (4 * (4 : ℕ) ^ j.val) • G)) := by
      rw [add_assoc]
    rw [this]
    have : - ∑ i : Fin 128, (4 * (4 : ℕ) ^ i.val) • G + ∑ j : Fin 128, (4 * (4 : ℕ) ^ j.val) • G = 0 := by
      have h_neg : - ∑ i : Fin 128, (4 * (4 : ℕ) ^ i.val) • G = ∑ i : Fin 128, - ((4 * (4 : ℕ) ^ i.val) • G) := by
        rw [Finset.sum_neg_distrib]
      rw [h_neg]
      have h_add : ∑ i : Fin 128, - ((4 * (4 : ℕ) ^ i.val) • G) + ∑ j : Fin 128, (4 * (4 : ℕ) ^ j.val) • G = 0 := by
        rw [← Finset.sum_add_distrib]
        have h_zero : ∑ i : Fin 128, (- ((4 * (4 : ℕ) ^ i.val) • G) + (4 * (4 : ℕ) ^ i.val) • G) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          simp
        rw [h_zero]
      exact h_add
    rw [this, add_zero]
  rw [← add_assoc, h_cancel]
  -- Convert the result: H + ∑ (d_j * 4^j • G) = H + (∑ d_j * 4^j) • G
  have h_nsmul : (∑ i : Fin 128, d i * (4 : ℕ) ^ i.val) • G = ∑ i : Fin 128, (d i * (4 : ℕ) ^ i.val) • G := by
    have h_ind (s : Finset (Fin 128)) : (∑ i ∈ s, d i * (4 : ℕ) ^ i.val) • G = ∑ i ∈ s, (d i * (4 : ℕ) ^ i.val) • G := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        rw [add_nsmul]
        rw [ih]
    exact h_ind Finset.univ
  -- Apply h_nsmul symmetrically to the goal
  conv_lhs => arg 2; rw [← h_nsmul]


/-! ### Recurrence form and digit regrouping (plan M6 bullet 1) -/

/-- Partial sums of the fixed-base chain: `ep m = H − S + (Σ_{i<m} (4 + d_i)·4^i) • G`. -/
theorem fixedBase_partial {A : Type*} [AddCommGroup A] (G H : A) (d : ℕ → ℕ) (ep : ℕ → A)
    (h0 : ep 0 = H - (∑ i ∈ Finset.range 128, 4 * 4 ^ i) • G)
    (hs : ∀ i < 128, ep (i + 1) = ep i + ((4 + d i) * 4 ^ i) • G) :
    ∀ m ≤ 128, ep m = H - (∑ i ∈ Finset.range 128, 4 * 4 ^ i) • G +
      (∑ i ∈ Finset.range m, (4 + d i) * 4 ^ i) • G := by
  intro m
  induction m with
  | zero => intro _; simp [h0]
  | succ m ih =>
    intro hm
    rw [hs m (by omega), ih (by omega), Finset.sum_range_succ (fun i => (4 + d i) * 4 ^ i) m, add_nsmul]
    abel

/-- The fixed-base recurrence ends at `H + (Σ_{i<128} d_i·4^i) • G`. -/
theorem fixedBase_rec {A : Type*} [AddCommGroup A] (G H : A) (d : ℕ → ℕ) (ep : ℕ → A)
    (h0 : ep 0 = H - (∑ i ∈ Finset.range 128, 4 * 4 ^ i) • G)
    (hs : ∀ i < 128, ep (i + 1) = ep i + ((4 + d i) * 4 ^ i) • G) :
    ep 128 = H + (∑ i ∈ Finset.range 128, d i * 4 ^ i) • G := by
  rw [fixedBase_partial G H d ep h0 hs 128 le_rfl]
  have : (∑ i ∈ Finset.range 128, (4 + d i) * 4 ^ i) =
      (∑ i ∈ Finset.range 128, 4 * 4 ^ i) + ∑ i ∈ Finset.range 128, d i * 4 ^ i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, add_nsmul]
  abel

/-- Regrouping 256 bits into 128 base-4 digits. -/
theorem digits_regroup_gen (e : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ Finset.range m, (e (2 * i) + 2 * e (2 * i + 1)) * 4 ^ i =
      ∑ k ∈ Finset.range (2 * m), e k * 2 ^ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, show (4 : ℕ) ^ m = 2 ^ (2 * m) by
        rw [pow_mul]; norm_num]
    ring

theorem digits_regroup (e : ℕ → ℕ) :
    ∑ i ∈ Finset.range 128, (e (2 * i) + 2 * e (2 * i + 1)) * 4 ^ i =
      ∑ k ∈ Finset.range 256, e k * 2 ^ k :=
  digits_regroup_gen e 128

/-! ## Alternating ladder, Horner, final equivalence (plan M6, part b)

The alternating ladder, Horner's method, and final equivalence for the ladder.
-/

/-- Partial-sum closed form for the alternating ladder: acc j = C j ± H. -/
theorem ladder_invariant_partial {A : Type*} [AddCommGroup A] (H : A) (X : ℕ → A) (acc C : ℕ → A)
    (h0_acc : acc 0 = -H)
    (h0_C : C 0 = 0)
    (hacc : ∀ j < 256, acc (j + 1) = 2 • acc j + X j + if Even j then 3 • H else -3 • H)
    (hC : ∀ j < 256, C (j + 1) = 2 • C j + X j) :
    ∀ j ≤ 256, (if Even j then acc j = C j - H else acc j = C j + H) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [h0_acc, h0_C]
  | succ j ih =>
    intro hj
    by_cases he : Even j
    · -- j is even, so j+1 is odd
      have hne : ¬ Even (j + 1) := by
        rw [Nat.even_iff] at he ⊢
        omega
      rw [if_neg hne]
      have hij : j ≤ 256 := by omega
      have h_acc_j : acc j = C j - H := by
        have := ih hij
        rw [if_pos he] at this
        exact this
      -- Compute acc (j+1)
      have h_j_lt : j < 256 := by omega
      have hacc_j1 : acc (j + 1) = 2 • acc j + X j + if Even j then 3 • H else -3 • H := hacc j h_j_lt
      have hC_j1 : C (j + 1) = 2 • C j + X j := hC j h_j_lt
      rw [hacc_j1, h_acc_j, if_pos he, hC_j1]
      abel
    · -- j is odd, so j+1 is even
      have he1 : Even (j + 1) := by
        rw [Nat.even_iff] at he ⊢
        omega
      rw [if_pos he1]
      have hij : j ≤ 256 := by omega
      have h_acc_j : acc j = C j + H := by
        have := ih hij
        rw [if_neg he] at this
        exact this
      -- Compute acc (j+1)
      have h_j_lt : j < 256 := by omega
      have hacc_j1 : acc (j + 1) = 2 • acc j + X j + if Even j then 3 • H else -3 • H := hacc j h_j_lt
      have hC_j1 : C (j + 1) = 2 • C j + X j := hC j h_j_lt
      rw [hacc_j1, h_acc_j, if_neg he, hC_j1]
      abel

/-- Alternating ladder: acc_256 = C_256 - H when the recurrence holds.
    The key insight: for even j, acc_j = C_j - H; for odd j, acc_j = C_j + H. -/
theorem ladder_invariant :
    ∀ {A : Type*} [AddCommGroup A] (H : A) (X : ℕ → A) (acc C : ℕ → A),
      acc 0 = -H →
      C 0 = 0 →
      (∀ j < 256, acc (j + 1) = 2 • acc j + X j + if Even j then 3 • H else -3 • H) →
      (∀ j < 256, C (j + 1) = 2 • C j + X j) →
      acc 256 = C 256 - H := by
  intro A _ H X acc C h0_acc h0_C hacc hC
  have h := ladder_invariant_partial H X acc C h0_acc h0_C hacc hC 256 le_rfl
  have he : Even 256 := by decide
  rw [if_pos he] at h
  exact h

/-- Horner value of the top `m` digits: `hval r (m+1) = 2 · hval r m + r (255 − m)`. -/
def hval (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 * hval r m + r (255 - m)

theorem hval_spec (r : ℕ → ℕ) : ∀ m ≤ 256,
    hval r m * 2 ^ (256 - m) + ∑ k ∈ Finset.range (256 - m), r k * 2 ^ k =
      ∑ k ∈ Finset.range 256, r k * 2 ^ k := by
  intro m
  induction m with
  | zero => simp [hval]
  | succ m ih =>
    intro hm
    rw [← ih (by omega)]
    have ha : 256 - m = (256 - (m + 1)) + 1 := by omega
    have hb : 255 - m = 256 - (m + 1) := by omega
    rw [ha, Finset.sum_range_succ, pow_succ, hval, hb]
    ring

/-- Extend a `Fin 256` digit vector by zero. -/
def ext256 (r : Fin 256 → ℕ) (k : ℕ) : ℕ := if h : k < 256 then r ⟨k, h⟩ else 0

theorem sum_fin_ext (r : Fin 256 → ℕ) :
    (∑ k : Fin 256, r k * 2 ^ k.val) = ∑ k ∈ Finset.range 256, ext256 r k * 2 ^ k := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => ext256 r k * 2 ^ k) 256]
  exact Finset.sum_congr rfl fun k _ => by simp [ext256, k.isLt]

/-- Horner: `X_j = r_{255−j}•Q + t_{255−j}•R` implies `C_256 = r•Q + t•R`. -/
theorem ladder_horner :
    ∀ {A : Type*} [AddCommGroup A] (Q R : A) (r t : Fin 256 → ℕ) (X : ℕ → A) (C : ℕ → A),
      (∀ j < 256, X j = r ⟨255 - j, by omega⟩ • Q + t ⟨255 - j, by omega⟩ • R) →
      C 0 = 0 →
      (∀ j < 256, C (j + 1) = 2 • C j + X j) →
      C 256 = (∑ k : Fin 256, (r k * 2 ^ k.val)) • Q + (∑ k : Fin 256, (t k * 2 ^ k.val)) • R := by
  intro A _ Q R r t X C hX h0 hC
  have key : ∀ m ≤ 256, C m = hval (ext256 r) m • Q + hval (ext256 t) m • R := by
    intro m
    induction m with
    | zero => intro _; simp [h0, hval]
    | succ m ih =>
      intro hm
      rw [hC m (by omega), ih (by omega), hX m (by omega), hval, hval]
      have er : ext256 r (255 - m) = r ⟨255 - m, by omega⟩ := by simp [ext256, show 255 - m < 256 by omega]
      have et : ext256 t (255 - m) = t ⟨255 - m, by omega⟩ := by simp [ext256, show 255 - m < 256 by omega]
      rw [er, et, add_nsmul, add_nsmul, mul_nsmul', mul_nsmul', smul_add]
      abel
  rw [key 256 le_rfl, sum_fin_ext, sum_fin_ext, ← hval_spec (ext256 r) 256 le_rfl,
    ← hval_spec (ext256 t) 256 le_rfl]
  simp

/-- Final equivalence: `−ep_128 = acc_256` iff `E•G + r•Q + t•R = 0`. -/
theorem ladder_final_iff {A : Type*} [AddCommGroup A] {G H : A} {E : ℕ}
      {ep : ℕ → A} {Q R : A} {r t : Fin 256 → ℕ} {acc C : ℕ → A}
      (h_ep : ep 128 = H + E • G)
      (h_acc : acc 256 = C 256 - H)
      (h_C : C 256 = (∑ k : Fin 256, (r k * 2 ^ k.val)) • Q + (∑ k : Fin 256, (t k * 2 ^ k.val)) • R) :
      (-ep 128 = acc 256) ↔
      E • G + (∑ k : Fin 256, (r k * 2 ^ k.val)) • Q + (∑ k : Fin 256, (t k * 2 ^ k.val)) • R = 0 := by
  rw [h_ep, h_acc, h_C, ← sub_eq_zero]
  have e : -(H + E • G) - ((∑ k : Fin 256, r k * 2 ^ k.val) • Q + (∑ k : Fin 256, t k * 2 ^ k.val) • R - H)
      = -(E • G + (∑ k : Fin 256, r k * 2 ^ k.val) • Q + (∑ k : Fin 256, t k * 2 ^ k.val) • R) := by
    abel
  rw [e, neg_eq_zero]

end Solution.Projected
