import Baseline.Optimized
import Baseline.OptimizationLemmas
import Mathlib.Algebra.BigOperators.Fin
import Challenge.Specs.ECDSAP256
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Comparator semantics, part a (plan M4, steps 1 and 2)

* `boundRuns_eq`: `Optimized.boundRuns` evaluates to a concrete list of 68 runs.
* `zeroRuns`: its 34 zero runs `(hi, lo)` (MSB first), with `zeroRuns_eq` tying them to `boundRuns`.
* `sum_eq_zero_iff_of_bool`: a field sum of at most 256 booleans is `0` iff all summands are `0`
  (the Nat sum is at most 256 < p, so the cast does not wrap).
* `missing`/`sum`: the two expressions of one comparator row, and their zero criteria.
-/

namespace Solution.Projected

open Challenge.Specs.ECDSAP256

/-! ## Step 1: the concrete runs -/

/-- The 68 runs `(hi, lo, bit)` of `n − 1`, MSB first. -/
def boundRunsList : List (ℕ × ℕ × Bool) :=
  [(255, 224, true), (223, 192, false), (191, 127, true), (126, 126, false), (125, 122, true),
   (121, 120, false), (119, 117, true), (116, 115, false), (114, 113, true), (112, 112, false),
   (111, 107, true), (106, 106, false), (105, 105, true), (104, 104, false), (103, 103, true),
   (102, 102, false), (101, 101, true), (100, 100, false), (99, 98, true), (97, 97, false),
   (96, 95, true), (94, 94, false), (93, 93, true), (92, 91, false), (90, 88, true),
   (87, 85, false), (84, 84, true), (83, 83, false), (82, 79, true), (78, 77, false),
   (76, 73, true), (72, 72, false), (71, 71, true), (70, 67, false), (66, 66, true),
   (65, 64, false), (63, 60, true), (59, 58, false), (57, 55, true), (54, 54, false),
   (53, 51, true), (50, 49, false), (48, 46, true), (45, 44, false), (43, 43, true),
   (42, 42, false), (41, 41, true), (40, 40, false), (39, 38, true), (37, 34, false),
   (33, 33, true), (32, 32, false), (31, 26, true), (25, 23, false), (22, 21, true),
   (20, 18, false), (17, 16, true), (15, 14, false), (13, 13, true), (12, 11, false),
   (10, 10, true), (9, 9, false), (8, 8, true), (7, 7, false), (6, 6, true),
   (5, 5, false), (4, 4, true), (3, 0, false)]

theorem boundRuns_eq : Optimized.boundRuns = boundRunsList := by decide +kernel

/-- The 34 zero runs `(hi, lo)` of `n − 1`, MSB first. -/
def zeroRuns : List (ℕ × ℕ) :=
  [(223, 192), (126, 126), (121, 120), (116, 115), (112, 112), (106, 106), (104, 104),
   (102, 102), (100, 100), (97, 97), (94, 94), (92, 91), (87, 85), (83, 83), (78, 77),
   (72, 72), (70, 67), (65, 64), (59, 58), (54, 54), (50, 49), (45, 44), (42, 42),
   (40, 40), (37, 34), (32, 32), (25, 23), (20, 18), (15, 14), (12, 11), (9, 9),
   (7, 7), (5, 5), (3, 0)]

theorem zeroRuns_eq :
    zeroRuns = (Optimized.boundRuns.filter (fun r => !r.2.2)).map (fun r => (r.1, r.2.1)) := by
  rw [boundRuns_eq]; decide +kernel

theorem zeroRuns_length : zeroRuns.length = 34 := by decide +kernel

/-! ## Step 2: field sums of booleans -/

theorem natCast_eq_zero_iff_of_lt {N : ℕ} (h : N < p) : (N : K) = 0 ↔ N = 0 := by
  rw [CharP.cast_eq_zero_iff K p]
  exact ⟨fun hd => Nat.eq_zero_of_dvd_of_lt hd h, fun h0 => h0 ▸ dvd_zero p⟩

/-- A field sum is the cast of the Nat sum of the canonical representatives. -/
theorem sum_eq_cast_val_sum (l : List K) : l.sum = ((l.map ZMod.val).sum : K) := by
  induction l with
  | nil => simp
  | cons x xs ih => rw [List.map_cons, List.sum_cons, List.sum_cons, Nat.cast_add, ih, ZMod.natCast_zmod_val]

theorem val_le_one_of_bool {x : K} (hx : x = 0 ∨ x = 1) : x.val ≤ 1 := by
  rcases hx with rfl | rfl <;> simp [ZMod.val_one]

theorem natSum_le_length (l : List ℕ) (h : ∀ x ∈ l, x ≤ 1) : l.sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.sum_cons, List.length_cons]
    have hy := h y (by simp)
    have := ih (fun z hz => h z (by simp [hz]))
    omega

/-- Plan M4 step (2): a field sum of at most 256 booleans is `0` iff all summands are `0`. -/
theorem sum_eq_zero_iff_of_bool (l : List K) (hl : l.length ≤ 256) (hb : ∀ x ∈ l, x = 0 ∨ x = 1) :
    l.sum = 0 ↔ ∀ x ∈ l, x = 0 := by
  have hle : (l.map ZMod.val).sum ≤ 256 := by
    have := natSum_le_length (l.map ZMod.val) (by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      exact val_le_one_of_bool (hb x hx))
    simp only [List.length_map] at this
    omega
  have hlt : (l.map ZMod.val).sum < p := lt_of_le_of_lt hle (by decide)
  rw [sum_eq_cast_val_sum, natCast_eq_zero_iff_of_lt hlt, List.sum_eq_zero_iff]
  constructor
  · intro h x hx
    exact (ZMod.val_eq_zero x).mp (h _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
  · intro h v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    rw [h x hx, ZMod.val_zero]

/-! ## The two expressions of a comparator row -/

/-- Bit `k` of `n − 1`. -/
def nm1Bit (k : ℕ) : Bool := (n - 1).testBit k

/-- Positions of the ONE bits of `n − 1` above `hi`. -/
def onesAbove (hi : ℕ) : List ℕ := (List.range 256).filter fun k => hi < k && nm1Bit k

/-- Positions `lo..hi` of a run. -/
def runPositions (run : ℕ × ℕ) : List ℕ := (List.range (run.1 - run.2 + 1)).map fun j => run.1 - j

/-- Bit `k` of a 256-bit vector (`0` outside the range). -/
def bAt (b : Fin 256 → K) (k : ℕ) : K := if h : k < 256 then b ⟨k, h⟩ else 0

theorem bAt_bool {b : Fin 256 → K} (hb : ∀ k, b k = 0 ∨ b k = 1) (k : ℕ) : bAt b k = 0 ∨ bAt b k = 1 := by
  unfold bAt; split_ifs <;> simp [hb]

/-- `missing run b = Σ_{k ∈ onesAbove hi} (1 − b k)`: the missing ONE bits of `n − 1` above the run. -/
def missing (run : ℕ × ℕ) (b : Fin 256 → K) : K := ((onesAbove run.1).map fun k => 1 - bAt b k).sum

/-- `sum run b = Σ_{k = lo..hi} b k`. -/
def sum (run : ℕ × ℕ) (b : Fin 256 → K) : K := ((runPositions run).map (bAt b)).sum

theorem onesAbove_length (hi : ℕ) : (onesAbove hi).length ≤ 256 := by
  unfold onesAbove
  exact (List.length_filter_le _ _).trans (by simp)

theorem runPositions_length {run : ℕ × ℕ} (h : run ∈ zeroRuns) : (runPositions run).length ≤ 256 := by
  have hb : ∀ r ∈ zeroRuns, r.1 - r.2 + 1 ≤ 256 := by decide +kernel
  simpa [runPositions] using hb run h

/-- A row's `missing` is zero iff every ONE bit of `n − 1` above the run is set. -/
theorem missing_eq_zero_iff (run : ℕ × ℕ) (b : Fin 256 → K) (hb : ∀ k, b k = 0 ∨ b k = 1) :
    missing run b = 0 ↔ ∀ k ∈ onesAbove run.1, bAt b k = 1 := by
  unfold missing
  rw [sum_eq_zero_iff_of_bool _ (by simpa using onesAbove_length run.1)]
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, sub_eq_zero]
    exact ⟨fun h k hk => (h k hk).symm, fun h k hk => (h k hk).symm⟩
  · intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    rcases bAt_bool hb k with h | h <;> simp [h]

/-- A row's `runSum` is zero iff every bit of the run is clear. -/
theorem sum_eq_zero_iff {run : ℕ × ℕ} (hr : run ∈ zeroRuns) (b : Fin 256 → K)
    (hb : ∀ k, b k = 0 ∨ b k = 1) :
    sum run b = 0 ↔ ∀ k ∈ runPositions run, bAt b k = 0 := by
  unfold sum
  rw [sum_eq_zero_iff_of_bool _ (by simpa using runPositions_length hr)]
  · simp
  · intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact bAt_bool hb k

/-! ## Step 3: the comparator rows are exactly the bound `Σ bₖ 2^k ≤ n − 1` (plan M4) -/

theorem digits_lt (L : ℕ) (a : ℕ → ℕ) (ha : ∀ k, a k ≤ 1) :
    (∑ k ∈ Finset.range L, a k * 2 ^ k) < 2 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have := ha L
    have : a L * 2 ^ L ≤ 2 ^ L := by nlinarith [Nat.one_le_two_pow (n := L)]
    omega

/-- Lexicographic characterisation of `Σ aₖ 2^k ≤ N` for 0/1 digits and `N < 2^L`. -/
theorem digit_le (L : ℕ) (a : ℕ → ℕ) (ha : ∀ k, a k ≤ 1) : ∀ N, N < 2 ^ L →
    ((∑ k ∈ Finset.range L, a k * 2 ^ k) ≤ N ↔
      ∀ k < L, a k = 1 → N.testBit k = false →
        ∃ j, k < j ∧ j < L ∧ a j = 0 ∧ N.testBit j = true) := by
  induction L with
  | zero => intro N _; simp
  | succ L ih =>
    intro N hN
    set N' := N % 2 ^ L with hN'def
    set t := N / 2 ^ L with htdef
    have hpos : 0 < 2 ^ L := Nat.two_pow_pos L
    have hN' : N' < 2 ^ L := Nat.mod_lt _ hpos
    have ht : t ≤ 1 := by
      have : N / 2 ^ L < 2 := by
        rw [Nat.div_lt_iff_lt_mul hpos]; rw [pow_succ] at hN; omega
      omega
    have hdec : N = N' + 2 ^ L * t := (Nat.mod_add_div N (2 ^ L)).symm
    have tbL : N.testBit L = decide (t = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, ← htdef, Nat.mod_eq_of_lt (by omega : t < 2)]
    have tblow : ∀ k < L, N.testBit k = N'.testBit k := by
      intro k hk; rw [hN'def, Nat.testBit_mod_two_pow]; simp [hk]
    have hA := digits_lt L a ha
    have ihN := ih N' hN'
    have haL := ha L
    rw [Finset.sum_range_succ]
    -- RHS for L, stated with N's bits
    have rhsL : (∀ k < L, a k = 1 → N'.testBit k = false →
        ∃ j, k < j ∧ j < L ∧ a j = 0 ∧ N'.testBit j = true) ↔
        (∀ k < L, a k = 1 → N.testBit k = false →
        ∃ j, k < j ∧ j < L ∧ a j = 0 ∧ N.testBit j = true) := by
      constructor
      · intro h k hk h1 h2
        obtain ⟨j, hj1, hj2, hj3, hj4⟩ := h k hk h1 (by rw [← tblow k hk]; exact h2)
        exact ⟨j, hj1, hj2, hj3, by rw [tblow j hj2]; exact hj4⟩
      · intro h k hk h1 h2
        obtain ⟨j, hj1, hj2, hj3, hj4⟩ := h k hk h1 (by rw [tblow k hk]; exact h2)
        exact ⟨j, hj1, hj2, hj3, by rw [← tblow j hj2]; exact hj4⟩
    rw [rhsL] at ihN
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp haL with ha0 | ha1 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with ht0 | ht1
    · -- a_L = 0, t = 0
      rw [ha0, zero_mul, add_zero]
      rw [ht0, mul_zero, add_zero] at hdec
      rw [ht0] at tbL
      constructor
      · intro hle k hk h1 h2
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
        · obtain ⟨j, hj⟩ := (ihN.mp (hdec ▸ hle)) k hk' h1 h2
          exact ⟨j, hj.1, by omega, hj.2.2⟩
        · omega
      · intro h
        rw [hdec]
        refine ihN.mpr fun k hk h1 h2 => ?_
        obtain ⟨j, hj1, hj2, hj3, hj4⟩ := h k (by omega) h1 h2
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with hj2' | rfl
        · exact ⟨j, hj1, hj2', hj3, hj4⟩
        · simp [tbL] at hj4
    · -- a_L = 0, t = 1
      rw [ha0, zero_mul, add_zero]
      rw [ht1] at tbL
      constructor
      · intro _ k hk h1 _
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
        · exact ⟨L, hk', by omega, ha0, by simp [tbL]⟩
        · omega
      · intro _
        rw [ht1] at hdec; omega
    · -- a_L = 1, t = 0
      rw [ha1, one_mul]
      rw [ht0, mul_zero, add_zero] at hdec
      rw [ht0] at tbL
      constructor
      · intro hle; omega
      · intro h
        obtain ⟨j, hj1, hj2, _, _⟩ := h L (by omega) ha1 (by simp [tbL])
        omega
    · -- a_L = 1, t = 1
      rw [ha1, one_mul]
      rw [ht1, mul_one] at hdec
      rw [ht1] at tbL
      constructor
      · intro hle k hk h1 h2
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
        · obtain ⟨j, hj⟩ := (ihN.mp (by omega)) k hk' h1 h2
          exact ⟨j, hj.1, by omega, hj.2.2⟩
        · simp [tbL] at h2
      · intro h
        have : (∑ k ∈ Finset.range L, a k * 2 ^ k) ≤ N' := ihN.mpr fun k hk h1 h2 => by
          obtain ⟨j, hj1, hj2, hj3, hj4⟩ := h k (by omega) h1 h2
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with hj2' | rfl
          · exact ⟨j, hj1, hj2', hj3, hj4⟩
          · rw [ha1] at hj3; exact absurd hj3 (by norm_num)
        omega


theorem nm1_lt : n - 1 < 2 ^ 256 := by decide +kernel

theorem zeroRuns_bounds : ∀ r ∈ zeroRuns, r.2 ≤ r.1 ∧ r.1 < 256 := by decide +kernel

theorem runPositions_zero : ∀ r ∈ zeroRuns, ∀ k ∈ runPositions r, nm1Bit k = false := by
  decide +kernel

theorem zero_in_run : ∀ k < 256, nm1Bit k = false → ∃ r ∈ zeroRuns, k ∈ runPositions r := by
  decide +kernel

theorem mem_runPositions {r : ℕ × ℕ} (h : r.2 ≤ r.1) (k : ℕ) :
    k ∈ runPositions r ↔ r.2 ≤ k ∧ k ≤ r.1 := by
  simp only [runPositions, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨r.1 - k, by omega, by omega⟩

theorem mem_onesAbove (hi j : ℕ) : j ∈ onesAbove hi ↔ j < 256 ∧ hi < j ∧ nm1Bit j = true := by
  simp [onesAbove, List.mem_filter, and_assoc]

theorem bAt_val_eq_one {b : Fin 256 → K} (hb : ∀ k, b k = 0 ∨ b k = 1) (k : ℕ) :
    (bAt b k).val = 1 ↔ bAt b k = 1 := by
  rcases bAt_bool hb k with h | h <;> simp [h, ZMod.val_one]

theorem bAt_val_eq_zero (b : Fin 256 → K) (k : ℕ) : (bAt b k).val = 0 ↔ bAt b k = 0 :=
  ZMod.val_eq_zero _

/-- The statement's sum over `Fin 256` as a sum over `range 256`. -/
theorem sum_fin_eq_range (b : Fin 256 → K) :
    (∑ k : Fin 256, (b k).val * 2 ^ k.val) = ∑ k ∈ Finset.range 256, (bAt b k).val * 2 ^ k := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => (bAt b k).val * 2 ^ k) 256]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [bAt, k.isLt]

/-- The rows hold iff the lexicographic condition of `digit_le` holds for the bits of `b` and `n − 1`. -/
theorem rows_iff_lex (b : Fin 256 → K) (hb : ∀ k, b k = 0 ∨ b k = 1) :
    (∀ run ∈ zeroRuns, missing run b = 0 → sum run b = 0) ↔
      ∀ k < 256, (bAt b k).val = 1 → (n - 1).testBit k = false →
        ∃ j, k < j ∧ j < 256 ∧ (bAt b j).val = 0 ∧ (n - 1).testBit j = true := by
  constructor
  · intro h k hk hv htb
    obtain ⟨r, hr, hkr⟩ := zero_in_run k hk htb
    have hsum : sum r b ≠ 0 := by
      rw [Ne, sum_eq_zero_iff hr b hb]
      intro hall
      have := hall k hkr
      rw [(bAt_val_eq_one hb k).mp hv] at this
      exact one_ne_zero this
    have hmiss : missing r b ≠ 0 := fun hm => hsum (h r hr hm)
    rw [Ne, missing_eq_zero_iff r b hb] at hmiss
    push_neg at hmiss
    obtain ⟨j, hj, hj1⟩ := hmiss
    obtain ⟨hj256, hrj, hjbit⟩ := (mem_onesAbove _ _).mp hj
    have hkle := ((mem_runPositions (zeroRuns_bounds r hr).1 k).mp hkr).2
    refine ⟨j, by omega, hj256, ?_, hjbit⟩
    rcases bAt_bool hb j with h0 | h1
    · rw [h0, ZMod.val_zero]
    · exact absurd h1 hj1
  · intro h r hr hm
    rw [sum_eq_zero_iff hr b hb]
    intro k hkr
    rcases bAt_bool hb k with h0 | h1
    · exact h0
    · exfalso
      have hbounds := zeroRuns_bounds r hr
      have hkr' := (mem_runPositions hbounds.1 k).mp hkr
      obtain ⟨j, hkj, hj256, hj0, hjbit⟩ :=
        h k (by omega) ((bAt_val_eq_one hb k).mpr h1) (runPositions_zero r hr k hkr)
      have hjr : r.1 < j := by
        by_contra hle
        have hjin : j ∈ runPositions r := (mem_runPositions hbounds.1 j).mpr ⟨by omega, by omega⟩
        have hz : (n - 1).testBit j = false := runPositions_zero r hr j hjin
        rw [hz] at hjbit
        exact absurd hjbit (by decide)
      have hjones : j ∈ onesAbove r.1 := (mem_onesAbove _ _).mpr ⟨hj256, hjr, hjbit⟩
      have := (missing_eq_zero_iff r b hb).mp hm j hjones
      rw [(bAt_val_eq_zero b j).mp hj0] at this
      exact zero_ne_one this

/-- Plan M4: the comparator constraints are equivalent to the numeric bound. -/
theorem ltOrder_iff (b : Fin 256 → K) (hb : ∀ k, b k = 0 ∨ b k = 1) :
    (∀ run ∈ zeroRuns, ∃ q, missing run b * q = sum run b) ↔
    (∑ k : Fin 256, (b k).val * 2 ^ k.val) ≤ n - 1 := by
  have rows : (∀ run ∈ zeroRuns, ∃ q, missing run b * q = sum run b) ↔
      ∀ run ∈ zeroRuns, missing run b = 0 → sum run b = 0 :=
    forall₂_congr fun run _ => Optimized.quotient_gate (missing run b) (sum run b)
  rw [rows, rows_iff_lex b hb, sum_fin_eq_range,
    digit_le 256 (fun k => (bAt b k).val) (fun k => val_le_one_of_bool (bAt_bool hb k)) (n - 1) nm1_lt]

/-- Plan M4 (completeness form): under the bound, the honest quotient `sum · missing⁻¹` satisfies every row. -/
theorem ltOrder_complete (b : Fin 256 → K) (hb : ∀ k, b k = 0 ∨ b k = 1)
    (hbound : (∑ k : Fin 256, (b k).val * 2 ^ k.val) ≤ n - 1) :
    ∀ run ∈ zeroRuns, missing run b * (sum run b * (missing run b)⁻¹) = sum run b := by
  have rows := (rows_iff_lex b hb).mpr
    ((digit_le 256 (fun k => (bAt b k).val) (fun k => val_le_one_of_bool (bAt_bool hb k)) (n - 1)
      nm1_lt).mp (by rw [← sum_fin_eq_range]; exact hbound))
  intro run hr
  by_cases hm : missing run b = 0
  · rw [hm, rows run hr hm]; simp
  · field_simp

end Solution.Projected
