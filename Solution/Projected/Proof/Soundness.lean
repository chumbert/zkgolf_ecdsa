import Solution.Projected.Circuit
import Solution.Projected.Proof.Ladder
import Solution.Projected.Proof.Gadget8
import Solution.Projected.Math.GroupSpec
import Solution.Projected.Math.LongfellowTable

set_option maxRecDepth 10000

/-!
# C3 (part a): the constraints of `main` imply `GroupSpec`

Chain (plan C3): curve membership, nonzero witnesses, the original table (finite sums and `Q + R`), boolean bits,
the three inline recomposition rows (`E`, `r`, `n − s`), the two comparators (`< n`), the bundled fixed-base chain
(`ep = H + E•G`), offset tables and ladder (`−ep = r•Q + t•R − H`).
-/

namespace Solution.Projected
open Solution.Projected.Gadgets
open Challenge.Specs.ECDSAP256

theorem n_lt_p : n < p := by decide

theorem scalars_of_bits (r s : Fp) (Rn Tn : ℕ) (hRc : r = (Rn : Fp)) (hRle : Rn ≤ n - 1)
    (hTc : ((n : ℕ) : Fp) - s = (Tn : Fp)) (hTle : Tn ≤ n - 1) (hnz : ((n : ℕ) : Fp) - s ≠ 0) :
    r.val = Rn ∧ r.val < n ∧ Tn < n ∧ n - Tn = s.val ∧ (Tn : Fp) ≠ 0 := by
  have hnp := n_lt_p
  have hn0 : 0 < n := by decide
  have hRv : r.val = Rn := by
    rw [hRc]; exact ZMod.val_natCast_of_lt (by omega)
  refine ⟨hRv, by omega, by omega, ?_, hTc ▸ hnz⟩
  have hs : s = ((n - Tn : ℕ) : Fp) := by
    rw [Nat.cast_sub (by omega), ← hTc]; ring
  rw [hs, ZMod.val_natCast_of_lt (by omega)]

theorem natCast_n :
    ((n : ℕ) : Fp) = (115792089210356248762697446949407573529996955224135760342422259061068512044369 : Fp) :=
  Nat.cast_ofNat

/-- The inline bit recomposition fold evaluates to the three weighted bit sums. -/
theorem bitSum_eval (env : Environment Fp) (b m : ℕ) :
    ProvableStruct.eval env (Fin.foldl m (fun (acc : Var BitSum Fp) (i : Fin m) =>
      ({ e := acc.e + Expression.const (2 ^ (i : ℕ)) * var { index := b + ↑i * 3 },
         r := acc.r + Expression.const (2 ^ (i : ℕ)) * var { index := b + ↑i * 3 + 1 },
         t := acc.t + Expression.const (2 ^ (i : ℕ)) * var { index := b + ↑i * 3 + 1 + 1 } } : Var BitSum Fp))
      { e := 0, r := 0, t := 0 }) =
      ⟨∑ k ∈ Finset.range m, (2 : Fp) ^ k * env.get (b + k * 3),
       ∑ k ∈ Finset.range m, (2 : Fp) ^ k * env.get (b + k * 3 + 1),
       ∑ k ∈ Finset.range m, (2 : Fp) ^ k * env.get (b + k * 3 + 1 + 1)⟩ := by
  induction m with
  | zero => simp [Fin.foldl_zero, circuit_norm]
  | succ m ih =>
    rw [Fin.foldl_succ_last]
    simp only [circuit_norm, Finset.sum_range_succ, Fin.val_castSucc, Fin.val_last]
    erw [ih]
    exact ⟨rfl, rfl, rfl⟩

/-- Selection from an offset table with boolean bits. -/
theorem select_isOffset (T : Table4 Fp) (s Q R : W.Point) (hT : T.IsOffset s Q R (Q + R))
    (b0 b1 : Fp) (h0 : IsBool b0) (h1 : IsBool b1) :
    toPt (T.select b0 b1) = s + (b0.val • Q + b1.val • R) := by
  obtain ⟨e0, e1, e2, e3⟩ := hT
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
    simp [Table4.select, e0, e1, e2, e3, ZMod.val_one]

/-- Horner partial sums. -/
def hornerC {A : Type*} [AddCommGroup A] (X : ℕ → A) : ℕ → A
  | 0 => 0
  | j + 1 => 2 • hornerC X j + X j

theorem ladderAcc_closed (inp : LadderInput Fp) (Q R : W.Point)
    (hPL : inp.plus.IsOffset (3 • toPt inp.h) Q R (Q + R))
    (hMI : inp.minus.IsOffset (-(3 • toPt inp.h)) Q R (Q + R))
    (hr : ∀ k : Fin 256, IsBool inp.r[k]) (ht : ∀ k : Fin 256, IsBool inp.t[k]) :
    ladderAcc inp 256 = (∑ k : Fin 256, (inp.r[k]).val * 2 ^ k.val) • Q +
      (∑ k : Fin 256, (inp.t[k]).val * 2 ^ k.val) • R - toPt inp.h := by
  let X : ℕ → W.Point := fun j => if h : j < 256 then
    (inp.r[255 - j]'(by omega)).val • Q + (inp.t[255 - j]'(by omega)).val • R else 0
  have hsel : ∀ j < 256, ladderSel inp j = X j + (if Even j then 3 • toPt inp.h else -3 • toPt inp.h) := by
    intro j hj
    by_cases he : Even j
    · rw [ladderSel_even inp j hj he, select_isOffset _ _ _ _ hPL (inp.r[255 - j]'(by omega))
        (inp.t[255 - j]'(by omega)) (hr ⟨255 - j, by omega⟩) (ht ⟨255 - j, by omega⟩)]
      simp only [X, dif_pos hj, if_pos he]
      abel
    · rw [ladderSel_odd inp j hj he, select_isOffset _ _ _ _ hMI (inp.r[255 - j]'(by omega))
        (inp.t[255 - j]'(by omega)) (hr ⟨255 - j, by omega⟩) (ht ⟨255 - j, by omega⟩)]
      simp only [X, dif_pos hj, if_neg he, neg_smul]
      rw [show ((3 : ℤ) • toPt inp.h) = 3 • toPt inp.h from natCast_zsmul _ 3]
      abel
  have hinv := ladder_invariant (toPt inp.h) X (ladderAcc inp) (hornerC X) rfl rfl
    (fun j hj => by rw [ladderAcc_succ, hsel j hj]; abel) (fun j _ => rfl)
  have hhor := ladder_horner Q R (fun k => (inp.r[k]).val) (fun k => (inp.t[k]).val) X (hornerC X)
    (fun j hj => by simp only [X, dif_pos hj]; rfl) rfl (fun j _ => rfl)
  rw [hinv, hhor]

/-- The final group equation from the fixed-base and ladder specs. -/
theorem final_combine (EP H Q R : Point Fp) (E Rn Tn : ℕ) (onEP : Gadgets.OnCurve EP)
    (eqEP : toPt EP = toPt H + E • G)
    (eqT : toPt ⟨EP.x, 0 - EP.y⟩ = Rn • toPt Q + Tn • toPt R - toPt H) :
    E • G + Rn • toPt Q + Tn • toPt R = 0 := by
  have hn := (neg_point_spec (x := EP.x) (y := EP.y) onEP).2
  rw [hn, show (⟨EP.x, EP.y⟩ : Point Fp) = EP from rfl, eqEP] at eqT
  have : E • G + Rn • toPt Q + Tn • toPt R = (Rn • toPt Q + Tn • toPt R - toPt H) - -(toPt H + E • G) := by
    abel
  rw [this, ← eqT, sub_self]

theorem constraints_groupSpec :
    GeneralFormalCircuit.Soundness Fp Solution.Projected.main (fun _ _ => True)
      (fun input _ _ => GroupSpec input.pkX input.pkY input.digest input.r input.s) := by
  circuit_proof_start [main, isOnCurve, isOnCurve_Spec, nonzero, nonzero_Spec, originalTable,
    originalTable_Spec, bit3, bit3_Spec, ltOrder, ltOrder_Spec, ltOrder_Assumptions, fixedBase,
    fixedBase_Spec, fixedBase_Assumptions, offsets, offsets_Spec, offsets_Assumptions, ladder, ladder_Spec,
    ladder_Assumptions]
  obtain ⟨hQ, hR, hH, ⟨nzpk, _⟩, ⟨nzr, _⟩, ⟨nzs, _⟩, htab, hbits, recE, recR, recT, ltR, ltT, hfb, hoff, hlad⟩ :=
    h_holds
  erw [bitSum_eval] at recE recR recT
  have be : ∀ k : Fin 256, IsBool (env.get ((i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 29) + k.val * 3)) := fun k => (hbits k).1
  have br : ∀ k : Fin 256, IsBool (env.get ((i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 29) + k.val * 3 + 1)) := fun k => (hbits k).2.1
  have bt : ∀ k : Fin 256, IsBool (env.get ((i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 29) + k.val * 3 + 1 + 1)) := fun k => (hbits k).2.2
  have toFin : ∀ (f : ℕ → Fp), ∑ k ∈ Finset.range 256, f k = ∑ k : Fin 256, f k.val :=
    fun f => (Fin.sum_univ_eq_sum_range f 256).symm
  obtain ⟨hEc, hElt⟩ := recompose_soundness (fun k : Fin 256 => env.get ((i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 29) + k.val * 3)) be input_digest
    (by rw [← toFin (fun k => (2 : Fp) ^ k * env.get ((i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 29) + k * 3))]; exact recE)
  obtain ⟨hRc, hRlt⟩ := recompose_soundness (fun k : Fin 256 => env.get ((i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 29) + k.val * 3 + 1)) br input_r
    (by rw [← toFin (fun k => (2 : Fp) ^ k * env.get ((i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 29) + k * 3 + 1))]; exact recR)
  obtain ⟨hTc, hTlt⟩ := recompose_soundness (fun k : Fin 256 => env.get ((i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 29) + k.val * 3 + 1 + 1)) bt _
    (by rw [← toFin (fun k => (2 : Fp) ^ k * env.get ((i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 29) + k * 3 + 1 + 1))]; exact recT)
  obtain ⟨hRv, hRn, hTn, hTs, hT0⟩ := scalars_of_bits input_r input_s _ _ hRc (ltR br)
    (by rw [natCast_n]; exact hTc) (ltT bt) (by rw [natCast_n]; exact nzs)
  -- the original table: finite sums and Q + R
  obtain ⟨h0, h1, h2, h3, e0, e1, e2, e3⟩ := table_group input_pkX input_pkY input_r (env.get i₀) _ hQ hR htab
  have hQRon : Gadgets.OnCurve ⟨env.get (i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1), env.get ((i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1)⟩ := h2
  have hQR : toPt ⟨env.get (i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1), env.get ((i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1)⟩ =
      toPt ⟨input_pkX, input_pkY⟩ + toPt ⟨input_r, env.get i₀⟩ := by
    calc toPt ⟨env.get (i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1), env.get ((i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1)⟩
        = pt (env.get (i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) (env.get ((i₀ + 1 + 1 + 1 + 2 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1)) hQRon := toPt_eq_pt' hQRon
      _ = pt input_r (env.get i₀) hR + pt input_pkX input_pkY hQ := e2
      _ = toPt ⟨input_pkX, input_pkY⟩ + toPt ⟨input_r, env.get i₀⟩ := by
        rw [← toPt_eq_pt' (x := input_pkX) (y := input_pkY) hQ,
          ← toPt_eq_pt' (x := input_r) (y := env.get i₀) hR, add_comm]
  -- fixed base, offsets, ladder
  obtain ⟨onEP, eqEP⟩ := hfb ⟨hH, be⟩
  obtain ⟨onPL, onMI, isPL, isMI⟩ := hoff ⟨hH, hQ, hR, hQRon⟩
  rw [hQR] at isPL isMI
  obtain ⟨onT, eqT⟩ := hlad ⟨hH, onPL, onMI, br, bt⟩
  rw [ladderAcc_closed _ _ _ isPL isMI] at eqT
  rotate_left
  · intro k; convert br k using 2; simp [circuit_norm]
  · intro k; convert bt k using 2; simp [circuit_norm]
  have fin := final_combine _ _ _ _ _ _ _ onEP eqEP eqT
  simp only [fixedBaseScalar, Vector.getElem_map, Vector.getElem_mapFinRange, circuit_norm] at fin
  refine ⟨_, _, env.get i₀, hQ, hR, hElt, hEc.symm, hRn, hTn, hTs, nzr, hT0, nzpk,
    by rw [← e0]; exact pt_ne_zero h0, by rw [← e1]; exact pt_ne_zero h1,
    by rw [← e2]; exact pt_ne_zero h2, by rw [← e3]; exact pt_ne_zero h3, ?_⟩
  rw [hRv, ← toPt_eq_pt' (x := input_pkX) (y := input_pkY) hQ, ← toPt_eq_pt' (x := input_r) (y := env.get i₀) hR]
  exact fin

theorem soundness : GeneralFormalCircuit.Soundness (F Challenge.Instances.ECDSA_P256_Projected.Interface.circuitPrime)
    Solution.Projected.main Challenge.Instances.ECDSA_P256_Projected.Interface.Assumptions
    Challenge.Instances.ECDSA_P256_Projected.Interface.Spec := by
  show GeneralFormalCircuit.Soundness Fp Solution.Projected.main
    Challenge.Instances.ECDSA_P256_Projected.Interface.Assumptions
    Challenge.Instances.ECDSA_P256_Projected.Interface.Spec
  intro offset env input_var input h_eval h_assum h_constraints
  have ⟨h_group, h_req⟩ := constraints_groupSpec offset env input_var input h_eval h_assum h_constraints
  simp only [Challenge.Instances.ECDSA_P256_Projected.Interface.Assumptions,
    Challenge.Instances.ECDSA_P256_Projected.Interface.Spec,
    Challenge.Specs.ECDSAP256Projected.Spec] at *
  exact ⟨(spec_iff_groupSpec _ _ _ _ _).mpr h_group, h_req⟩

end Solution.Projected
