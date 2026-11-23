import Baseline.Optimized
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

end Solution.Projected
