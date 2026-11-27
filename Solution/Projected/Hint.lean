import Solution.Projected.Circuit
import Solution.Projected.Math.GroupSpec
import Solution.Projected.Math.OffsetGood
import Solution.Projected.Proof.Soundness

/-!
# C5: the honest prover hint

Rows (plan §1.1, read by `Gadgets.hintExpr k`): `0 = ry`, `1,2 = H = (hx, hy)`, `3..10 = pre[0..7]`,
`11+3i, 12+3i, 13+3i = (e_i, r_i, t_i)` (bit `i` of `E`, `r.val`, `t`).
When `Spec` holds, the data `(E, t, ry, c)` is chosen classically so that `GroupSpec` holds with it and
`H = c • G` avoids every exceptional case of the catalogue (`Offset.NonExceptional`).
-/

set_option maxRecDepth 10000

namespace Solution.Projected
open Solution.Projected.Gadgets Challenge.Specs.ECDSAP256

/-- Bit `i` of `N` as a field element. -/
def bitK (N i : ℕ) : Fp := if N.testBit i then 1 else 0

/-- Affine coordinates of a curve point (`(0, 0)` for the point at infinity). -/
noncomputable def affX : W.Point → Fp
  | .some (x := x) .. => x
  | .zero => 0
noncomputable def affY : W.Point → Fp
  | .some (y := y) .. => y
  | .zero => 0

/-- The group point of an affine pair (0 off the curve). -/
noncomputable def ptOf (x y : Fp) : W.Point := toPt ⟨x, y⟩

/-- The `e` bit vector of `E`. -/
def eVec (E : ℕ) : Vector Fp 256 := Vector.ofFn fun i => bitK E i.val

/-- Ladder selection `X_j = r_{255−j} Q + t_{255−j} R` (as in the ladder spec). -/
noncomputable def ladderX (rn t : ℕ) (Q R : W.Point) (j : ℕ) : W.Point :=
  (if rn.testBit (255 - j) then 1 else 0 : ℕ) • Q + (if t.testBit (255 - j) then 1 else 0 : ℕ) • R

structure HintData where
  E : ℕ
  t : ℕ
  ry : Fp
  c : ℕ

instance : Inhabited HintData := ⟨⟨0, 0, 0, 1⟩⟩

/-- The offset point `H = c • G`. -/
noncomputable def hPt (d : HintData) : W.Point := (d.c : ℤ) • G

/-- Everything the honest data must satisfy. -/
def HintGood (pkX pkY digest r s : Fp) (d : HintData) : Prop :=
  ∃ (hQ : OnCurve pkX pkY) (hR : OnCurve r d.ry),
    d.E < 2 ^ 256 ∧ (d.E : Fp) = digest ∧ r.val < n ∧ d.t < n ∧ n - d.t = s.val ∧
    r ≠ 0 ∧ (d.t : Fp) ≠ 0 ∧ pkX ≠ 0 ∧
    G + pt pkX pkY hQ ≠ 0 ∧ pt r d.ry hR + G ≠ 0 ∧ pt r d.ry hR + pt pkX pkY hQ ≠ 0 ∧
    G + (pt r d.ry hR + pt pkX pkY hQ) ≠ 0 ∧
    d.E • G + r.val • pt pkX pkY hQ + d.t • pt r d.ry hR = 0 ∧
    1 ≤ d.c ∧ d.c ≤ N_H ∧
    Offset.NonExceptional (pt pkX pkY hQ) (pt r d.ry hR) (toPt negShiftVal) fixedBaseShift
      (fixedBaseWindow (eVec d.E)) (ladderX r.val d.t (pt pkX pkY hQ) (pt r d.ry hR))
      (hornerC (ladderX r.val d.t (pt pkX pkY hQ) (pt r d.ry hR))) (hPt d)

theorem exists_hintGood {pkX pkY digest r s : Fp} (h : GroupSpec pkX pkY digest r s) :
    ∃ d, HintGood pkX pkY digest r s d := by
  obtain ⟨E, t, ry, hQ, hR, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  obtain ⟨c, hc1, hc2, hc⟩ := exists_nonexceptional (pt pkX pkY hQ) (pt r ry hR) (toPt negShiftVal)
    fixedBaseShift (fixedBaseWindow (eVec E)) (ladderX r.val t (pt pkX pkY hQ) (pt r ry hR))
    (hornerC (ladderX r.val t (pt pkX pkY hQ) (pt r ry hR)))
  exact ⟨⟨E, t, ry, c⟩, hQ, hR, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hc1, hc2, hc⟩

open Classical in
noncomputable def hintData (input : Challenge.Instances.ECDSA_P256_Projected.Interface.Input Fp) : HintData :=
  if h : ∃ d, HintGood input.pkX input.pkY input.digest input.r input.s d then Classical.choose h else default

/-- The eight table hints: affine coordinates of `G+Q, R+G, R+Q, G+(R+Q)`. -/
noncomputable def preRows (Q R : W.Point) : Array Fp :=
  #[affX (G + Q), affY (G + Q), affX (R + G), affY (R + G), affX (R + Q), affY (R + Q),
    affX (G + (R + Q)), affY (G + (R + Q))]

noncomputable def hintRows (input : Challenge.Instances.ECDSA_P256_Projected.Interface.Input Fp) : Array Fp :=
  let d := hintData input
  let Q := ptOf input.pkX input.pkY
  let R := ptOf input.r d.ry
  #[d.ry, affX (hPt d), affY (hPt d)] ++ preRows Q R ++
    Array.ofFn (fun j : Fin 768 =>
      let i := j.val / 3
      match j.val % 3 with
      | 0 => bitK d.E i
      | 1 => bitK input.r.val i
      | _ => bitK d.t i)

noncomputable def honestHint (input : Challenge.Instances.ECDSA_P256_Projected.Interface.Input Fp) : ProverHint Fp :=
  fun name n => if name = "offset" then (hintRows input).map (fun v => Vector.replicate n v) else #[]

theorem hintRows_size (input : Challenge.Instances.ECDSA_P256_Projected.Interface.Input Fp) :
    (hintRows input).size = 779 := by
  simp [hintRows, preRows]

theorem hintVal_of (A : Array Fp) (k : ℕ) (hk : k < A.size) (hk64 : k < 2 ^ 64) :
    hintVal (fun name n => if name = "offset" then A.map (fun v => Vector.replicate n v) else #[]) k = A[k] := by
  have hk' : (k.toUInt64).toNat = k := by simp [Nat.toUInt64] <;> omega
  simp [hintVal, hk', Array.getElem?_eq_getElem hk]

theorem hintVal_honest (input : Challenge.Instances.ECDSA_P256_Projected.Interface.Input Fp) (k : ℕ)
    (hk : k < 779) : hintVal (honestHint input) k = (hintRows input)[k]'(by rw [hintRows_size]; exact hk) :=
  hintVal_of (hintRows input) k (by rw [hintRows_size]; exact hk) (by omega)

/-- The honest hint rows decode to the intended values (plan C5). -/
theorem honestHint_decode (input : Challenge.Instances.ECDSA_P256_Projected.Interface.Input Fp) :
    let d := hintData input
    let Q := ptOf input.pkX input.pkY
    let R := ptOf input.r d.ry
    hintVal (honestHint input) 0 = d.ry ∧
    hintVal (honestHint input) 1 = affX (hPt d) ∧
    hintVal (honestHint input) 2 = affY (hPt d) ∧
    (∀ k (hk : k < 8), hintVal (honestHint input) (3 + k) = (preRows Q R)[k]'(by simp [preRows]; exact hk)) ∧
    (∀ i < 256, hintVal (honestHint input) (11 + 3 * i) = bitK d.E i ∧
      hintVal (honestHint input) (12 + 3 * i) = bitK input.r.val i ∧
      hintVal (honestHint input) (13 + 3 * i) = bitK d.t i) := by
  intro d Q R
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hintVal_honest _ 0 (by norm_num)]; simp [hintRows, d]
  · rw [hintVal_honest _ 1 (by norm_num)]; simp [hintRows, d]
  · rw [hintVal_honest _ 2 (by norm_num)]; simp [hintRows, d]
  · intro k hk
    rw [hintVal_honest _ (3 + k) (by omega)]
    simp only [hintRows]
    rw [Array.getElem_append_left (by simp [preRows]; omega), Array.getElem_append_right (by simp)]
    simp [Q, R, d]
  · intro i hi
    refine ⟨?_, ?_, ?_⟩
    · rw [hintVal_honest _ _ (by omega)]
      simp only [hintRows]
      rw [Array.getElem_append_right (by simp [preRows] <;> omega)]
      simp [preRows, d]
    · rw [hintVal_honest _ _ (by omega)]
      simp only [hintRows]
      rw [Array.getElem_append_right (by simp [preRows] <;> omega)]
      simp [preRows]
      rw [show (12 + 3 * i - 11) % 3 = 1 by omega, show (12 + 3 * i - 11) / 3 = i by omega]
      rfl
    · rw [hintVal_honest _ _ (by omega)]
      simp only [hintRows]
      rw [Array.getElem_append_right (by simp [preRows] <;> omega)]
      simp [preRows]
      rw [show (13 + 3 * i - 11) % 3 = 2 by omega, show (13 + 3 * i - 11) / 3 = i by omega]
      rfl

end Solution.Projected
