/-
# Offset-generic versions of the reference/honest data layer

`Witness/MainCompletenessStandard.lean` bundles the completeness pipeline data
(`HonestWitnessData`, `ReferenceData`) with the phase offset fixed at `6`.  This
file reproves the same layer with the offset `n` kept as a parameter, so that
`main_complete_with_seed`-style consumers can be stated at a general offset.

Everything mirrors `MainCompletenessStandard.lean` literally; no new axioms,
no runtime shortcuts, no proof placeholders.
-/
import StandardECDSA.Witness.MainCompletenessStandard

namespace StandardECDSA

open Circuit
open StandardECDSA.Gadgets
open StandardECDSA.Phases
open StandardECDSA.Math
open StandardECDSA.Witness
open StandardECDSA.Math.FixedTables
open WeierstrassCurve

/-! ## The offset-generic data layer -/

/-- Offset-generic version of `HonestWitnessData`. -/
structure HonestWitnessDataAt (n : ℕ) (pkX pkY digestLo digestHi r s : K) where
  env : ProverEnvironment Fp
  fam : BadFamily Grp
  hm : fam.m < 1294
  hhint : env.hint = seedHint (generateSeed pkX pkY digestLo digestHi r s fam hm)
  hw : env.UsesLocalWitnessesCompleteness n ((main inputVar).operations n)
  hIn : InputEmbedding inputVar env pkX pkY digestLo digestHi r s
  H : AffinePoint K
  hH : H.IsOnCurve params
  hHX : H.X = Expression.eval env.toEnvironment (seedPhase inputVar n).1.hx
  hHY : H.Y = Expression.eval env.toEnvironment (seedPhase inputVar n).1.hy
  hQnsE : NS (Expression.eval env.toEnvironment inputVar.pkX)
    (Expression.eval env.toEnvironment inputVar.pkY)
  hRnsE : NS (Expression.eval env.toEnvironment (shR inputVar n).1)
    (Expression.eval env.toEnvironment (shR inputVar n).2)
  hgood : GoodOffset H hH (famOf env.toEnvironment (fbEb inputVar n) (fbRb inputVar n)
    (fbSb inputVar n)
    (Affine.Point.some (Expression.eval env.toEnvironment inputVar.pkX)
      (Expression.eval env.toEnvironment inputVar.pkY) hQnsE)
    (Affine.Point.some (Expression.eval env.toEnvironment (shR inputVar n).1)
      (Expression.eval env.toEnvironment (shR inputVar n).2) hRnsE))

/-- Offset-generic version of `ReferenceData`. -/
structure ReferenceDataAt (n : ℕ) (pkX pkY digestLo digestHi r s : K) where
  env0 : ProverEnvironment Fp
  g0 : Witness.Seed
  hg0 : g0 = generateSeed pkX pkY digestLo digestHi r s vacuousFamily vacuousFamily_m
  hhint0 : env0.hint = seedHint g0
  hhint0' : env0.hint
    = seedHint (generateSeed pkX pkY digestLo digestHi r s vacuousFamily vacuousFamily_m)
  hw0 : env0.UsesLocalWitnessesCompleteness n ((main inputVar).operations n)
  hIn0 : InputEmbedding inputVar env0 pkX pkY digestLo digestHi r s
  hQnsE0 : NS (Expression.eval env0.toEnvironment inputVar.pkX)
    (Expression.eval env0.toEnvironment inputVar.pkY)
  hRnsE0 : NS (Expression.eval env0.toEnvironment (shR inputVar n).1)
    (Expression.eval env0.toEnvironment (shR inputVar n).2)
  Qpt0 : Affine.Point Wp
  hQpt0 : Qpt0 = Affine.Point.some (Expression.eval env0.toEnvironment inputVar.pkX)
    (Expression.eval env0.toEnvironment inputVar.pkY) hQnsE0
  Rpt0 : Affine.Point Wp
  hRpt0 : Rpt0 = Affine.Point.some (Expression.eval env0.toEnvironment (shR inputVar n).1)
    (Expression.eval env0.toEnvironment (shR inputVar n).2) hRnsE0
  fam : BadFamily Grp
  hm : fam.m < 1294
  hfamdef : fam = famOf env0.toEnvironment (fbEb inputVar n) (fbRb inputVar n)
    (fbSb inputVar n) Qpt0 Rpt0

/-- `main_ulwc_exists` with the circuit offset given as an explicit parameter
`n` tied to the initial-prover-data list by `init.length = n`.

`main_ulwc_exists` states the witness condition at offset `init.length`; at a
general offset `n` the offset `init.length` must be transported to `n` *before*
elaboration so that the unifier never has to compare `(main inp).operations k`
at two syntactically different offsets (that comparison unfolds the whole
circuit and overflows the whnf budget). -/
private theorem main_ulwc_exists_length (inp : Var Input Fp) (hint : ProverHint Fp)
    (init : List Fp) (n : ℕ) (hlen : init.length = n)
    (hpx : Below n inp.pkX) (hpy : Below n inp.pkY)
    (hlo : Below n inp.digestLo) (hhi : Below n inp.digestHi)
    (hr : Below n inp.r) (hs : Below n inp.s) :
    ((main inp).proverEnvironment hint init).UsesLocalWitnesses n
      ((main inp).operations n) := by
  subst hlen
  exact main_ulwc_exists inp hint init hpx hpy hlo hhi hr hs

set_option linter.constructorNameAsVariable false in
/-- **The reference environment of a standard-valid input** (offset-generic). -/
noncomputable def main_referenceData_at (n : ℕ) (hn : 6 ≤ n)
    (pkX pkY digestLo digestHi r s : K)
    (hstd : standardVerify pkX pkY digestLo digestHi r s)
    (hlo : digestLo.val < 2 ^ 128) (hhi : digestHi.val < 2 ^ 128) :
    ReferenceDataAt n pkX pkY digestLo digestHi r s := by
  classical
  have hb0 : Below n inputVar.pkX := by simp [Below, inputVar]; omega
  have hb1 : Below n inputVar.pkY := by simp [Below, inputVar]; omega
  have hb2 : Below n inputVar.digestLo := by simp [Below, inputVar]; omega
  have hb3 : Below n inputVar.digestHi := by simp [Below, inputVar]; omega
  have hb4 : Below n inputVar.r := by simp [Below, inputVar]; omega
  have hb5 : Below n inputVar.s := by simp [Below, inputVar]; omega
  have hsc : ((main inputVar).operations n).SubcircuitsConsistent n :=
    subcircuitsConsistent_of_subcircuits_nil (main_subcircuits_nil inputVar n)
  set g0 := generateSeed pkX pkY digestLo digestHi r s vacuousFamily vacuousFamily_m with hg0
  -- The prover environment's initial data must have length exactly `n`: the
  -- witness cells of `(main inputVar).operations n` start at offset `n`, and
  -- the completeness condition is stated at offset `init.length`.  The extra
  -- cells (indices 6 .. n-1) are never read by the circuit's witness
  -- generators, so they are padded with `0`.
  have hlen0 : ([pkX, pkY, digestLo, digestHi, r, s] ++ List.replicate (n - 6) 0).length = n := by
    simp; omega
  set init0 : List Fp := [pkX, pkY, digestLo, digestHi, r, s] ++ List.replicate (n - 6) 0 with hinit0
  rw [hinit0] at hlen0
  set env0 := (main inputVar).proverEnvironment (seedHint g0) init0 with henv0
  have hhint0 : env0.hint = seedHint (generateSeed pkX pkY digestLo digestHi r s
      vacuousFamily vacuousFamily_m) := by rw [henv0, hg0]; rfl
  have hhint0s : env0.hint = seedHint g0 := by rw [henv0, hg0]; rfl
  have hw0 : env0.UsesLocalWitnessesCompleteness n
      ((main inputVar).operations n) :=
    ProverEnvironment.can_replace_usesLocalWitnessesCompleteness hsc
      (main_ulwc_exists_length inputVar (seedHint g0) init0 n hlen0 hb0 hb1 hb2 hb3 hb4 hb5)
  have hIn0 : InputEmbedding inputVar env0 pkX pkY digestLo digestHi r s :=
    inputEmbedding_inputVar (seedHint g0) init0 (by rw [hlen0]; omega) (by rw [hlen0]; omega)
      (by rw [hlen0]; omega) (by rw [hlen0]; omega) (by rw [hlen0]; omega) (by rw [hlen0]; omega)
  have hQnsE0 : NS (Expression.eval env0.toEnvironment inputVar.pkX)
      (Expression.eval env0.toEnvironment inputVar.pkY) :=
    main_QnsE inputVar env0 pkX pkY digestLo digestHi r s hIn0 hstd
  have hRnsE0 : NS (Expression.eval env0.toEnvironment (shR inputVar n).1)
      (Expression.eval env0.toEnvironment (shR inputVar n).2) :=
    main_RnsE inputVar env0 n pkX pkY digestLo digestHi r s vacuousFamily
      vacuousFamily_m hhint0 hw0 hIn0 hstd
  let Qpt0 : Affine.Point Wp := Affine.Point.some
    (Expression.eval env0.toEnvironment inputVar.pkX)
    (Expression.eval env0.toEnvironment inputVar.pkY) hQnsE0
  let Rpt0 : Affine.Point Wp := Affine.Point.some
    (Expression.eval env0.toEnvironment (shR inputVar n).1)
    (Expression.eval env0.toEnvironment (shR inputVar n).2) hRnsE0
  let fam : BadFamily Grp := famOf env0.toEnvironment (fbEb inputVar n)
    (fbRb inputVar n) (fbSb inputVar n) Qpt0 Rpt0
  have hm : fam.m < 1294 := famOf_m_lt_candidates _ _ _ _ _ _
  exact ⟨env0, g0, hg0, hhint0s, hhint0, hw0, hIn0, hQnsE0, hRnsE0, Qpt0, rfl, Rpt0, rfl,
    fam, hm, rfl⟩

set_option linter.constructorNameAsVariable false in
/-- **The honest witness data of a standard-valid input** (offset-generic). -/
noncomputable def main_honestData_at (n : ℕ) (hn : 6 ≤ n)
    (pkX pkY digestLo digestHi r s : K)
    (hstd : standardVerify pkX pkY digestLo digestHi r s)
    (hlo : digestLo.val < 2 ^ 128) (hhi : digestHi.val < 2 ^ 128) :
    HonestWitnessDataAt n pkX pkY digestLo digestHi r s := by
  classical
  obtain ⟨env0, g0, hg0, hhint0, hhint0', hw0, hIn0, hQnsE0, hRnsE0, Qpt0, hQpt0,
    Rpt0, hRpt0, fam, hm, hfamdef⟩ := main_referenceData_at n hn pkX pkY digestLo digestHi r s hstd hlo hhi
  have hb0 : Below n inputVar.pkX := by simp [Below, inputVar]; omega
  have hb1 : Below n inputVar.pkY := by simp [Below, inputVar]; omega
  have hb2 : Below n inputVar.digestLo := by simp [Below, inputVar]; omega
  have hb3 : Below n inputVar.digestHi := by simp [Below, inputVar]; omega
  have hb4 : Below n inputVar.r := by simp [Below, inputVar]; omega
  have hb5 : Below n inputVar.s := by simp [Below, inputVar]; omega
  have hsc : ((main inputVar).operations n).SubcircuitsConsistent n :=
    subcircuitsConsistent_of_subcircuits_nil (main_subcircuits_nil inputVar n)
  set g := generateSeed pkX pkY digestLo digestHi r s fam hm with hg
  have hlen : ([pkX, pkY, digestLo, digestHi, r, s] ++ List.replicate (n - 6) 0).length = n := by
    simp; omega
  set init1 : List Fp := [pkX, pkY, digestLo, digestHi, r, s] ++ List.replicate (n - 6) 0 with hinit1
  rw [hinit1] at hlen
  set env := (main inputVar).proverEnvironment (seedHint g) init1 with henv
  have hhint : env.hint = seedHint (generateSeed pkX pkY digestLo digestHi r s fam hm) := by
    rw [henv, hg]; rfl
  have hw : env.UsesLocalWitnessesCompleteness n
      ((main inputVar).operations n) :=
    ProverEnvironment.can_replace_usesLocalWitnessesCompleteness hsc
      (main_ulwc_exists_length inputVar (seedHint g) init1 n hlen hb0 hb1 hb2 hb3 hb4 hb5)
  have hIn : InputEmbedding inputVar env pkX pkY digestLo digestHi r s :=
    inputEmbedding_inputVar (seedHint g) init1 (by rw [hlen]; omega) (by rw [hlen]; omega)
      (by rw [hlen]; omega) (by rw [hlen]; omega) (by rw [hlen]; omega) (by rw [hlen]; omega)
  have hQnsE : NS (Expression.eval env.toEnvironment inputVar.pkX)
      (Expression.eval env.toEnvironment inputVar.pkY) :=
    main_QnsE inputVar env pkX pkY digestLo digestHi r s hIn hstd
  have hRnsE : NS (Expression.eval env.toEnvironment (shR inputVar n).1)
      (Expression.eval env.toEnvironment (shR inputVar n).2) :=
    main_RnsE inputVar env n pkX pkY digestLo digestHi r s fam hm hhint hw hIn hstd
  have hQpt : Affine.Point.some (Expression.eval env.toEnvironment inputVar.pkX)
        (Expression.eval env.toEnvironment inputVar.pkY) hQnsE = Qpt0 := by
    rw [hQpt0]
    exact some_congr (hIn.1.trans hIn0.1.symm) (hIn.2.1.trans hIn0.2.1.symm) hQnsE hQnsE0
  have hxR : Expression.eval env.toEnvironment (shR inputVar n).1
      = Expression.eval env0.toEnvironment (shR inputVar n).1 :=
    (eval_shR_x inputVar env n pkX pkY digestLo digestHi r s fam hm hhint hw hIn hstd).trans
      (eval_shR_x inputVar env0 n pkX pkY digestLo digestHi r s vacuousFamily
        vacuousFamily_m hhint0' hw0 hIn0 hstd).symm
  have hyR : Expression.eval env.toEnvironment (shR inputVar n).2
      = Expression.eval env0.toEnvironment (shR inputVar n).2 := by
    rw [eval_shR_y inputVar env n pkX pkY digestLo digestHi r s fam hm hhint hw,
      eval_shR_y inputVar env0 n pkX pkY digestLo digestHi r s vacuousFamily
        vacuousFamily_m hhint0' hw0]
    rfl
  have hRpt : Affine.Point.some (Expression.eval env.toEnvironment (shR inputVar n).1)
        (Expression.eval env.toEnvironment (shR inputVar n).2) hRnsE = Rpt0 := by
    rw [hRpt0]
    exact some_congr hxR hyR hRnsE hRnsE0
  have hdb : g.digestBits = g0.digestBits := by
    rw [hg, hg0, generateSeed_digestBits pkX pkY digestLo digestHi r s fam hm,
      generateSeed_digestBits pkX pkY digestLo digestHi r s vacuousFamily vacuousFamily_m]
  have hrb' : g.rBits = g0.rBits := by
    rw [hg, hg0, generateSeed_rBits pkX pkY digestLo digestHi r s fam hm,
      generateSeed_rBits pkX pkY digestLo digestHi r s vacuousFamily vacuousFamily_m]
  have hsb' : g.tBits = g0.tBits := by
    rw [hg, hg0, generateSeed_tBits pkX pkY digestLo digestHi r s fam hm,
      generateSeed_tBits pkX pkY digestLo digestHi r s vacuousFamily vacuousFamily_m]
  have hfam1 : famOf env.toEnvironment (fbEb inputVar n) (fbRb inputVar n)
        (fbSb inputVar n)
        (Affine.Point.some (Expression.eval env.toEnvironment inputVar.pkX)
          (Expression.eval env.toEnvironment inputVar.pkY) hQnsE)
        (Affine.Point.some (Expression.eval env.toEnvironment (shR inputVar n).1)
          (Expression.eval env.toEnvironment (shR inputVar n).2) hRnsE)
      = famOf env.toEnvironment (fbEb inputVar n) (fbRb inputVar n)
        (fbSb inputVar n) Qpt0 Rpt0 :=
    famOf_congr_pts env.toEnvironment _ _ _ hQpt hRpt
  have hfam2 : famOf env.toEnvironment (fbEb inputVar n) (fbRb inputVar n)
        (fbSb inputVar n) Qpt0 Rpt0 = fam := by
    rw [hfamdef]
    exact main_famOf_eq inputVar n env0 env g0 g hhint0 hhint hw0 hw hdb hrb' hsb'
      Qpt0 Rpt0 Qpt0 Rpt0 rfl rfl
  have hfam := hfam1.trans hfam2
  have hH : (Seed.H g).IsOnCurve params :=
    generateSeed_H_onCurve pkX pkY digestLo digestHi r s fam hm
  have hgood : GoodOffset (Seed.H g) hH
      (famOf env.toEnvironment (fbEb inputVar n) (fbRb inputVar n)
        (fbSb inputVar n)
        (Affine.Point.some (Expression.eval env.toEnvironment inputVar.pkX)
          (Expression.eval env.toEnvironment inputVar.pkY) hQnsE)
        (Affine.Point.some (Expression.eval env.toEnvironment (shR inputVar n).1)
          (Expression.eval env.toEnvironment (shR inputVar n).2) hRnsE)) := by
    rw [hfam]
    exact generateSeed_goodOffset pkX pkY digestLo digestHi r s fam hm hH
  have hHX : (Seed.H g).X
      = Expression.eval env.toEnvironment (seedPhase inputVar n).1.hx :=
    (eval_seedPhase_hx inputVar g env n hhint hw).symm
  have hHY : (Seed.H g).Y
      = Expression.eval env.toEnvironment (seedPhase inputVar n).1.hy :=
    (eval_seedPhase_hy inputVar g env n hhint hw).symm
  exact ⟨env, fam, hm, hhint, hw, hIn, Seed.H g, hH, hHX, hHY, hQnsE, hRnsE, hgood⟩

end StandardECDSA
