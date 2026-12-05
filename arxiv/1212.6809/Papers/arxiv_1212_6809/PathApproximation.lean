module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingfei Pan, Kun Wang, "About the bound of
   the C* exponential length", arXiv:1212.6809, https://arxiv.org/abs/1212.6809. Public domain
   dedication under CC-PDDC (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.ExponentialLength
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_1212_6809.Defs

import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.MetricSpace.Thickening
import Papers.arxiv_1212_6809.AvoidRepeatedEigenvalues
import Papers.arxiv_1212_6809.EigenvalueLifting
import Papers.arxiv_1212_6809.SmoothMatrixPath
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Smooth Simple-Spectrum Path Approximation Preserving Arc Length (Corollary `leng`)

Formalizes both parts of Corollary `\label{leng}` of Qingfei Pan and Kun Wang,
*About the bound of the $C^*$ exponential length* (`arXiv:1212.6809`): any rectifiable path
$\widetilde{F}_s$ in $U(M_k(C([0,1], \mathbb{C})))$ admits an arbitrarily close rectifiable
unitary path $F_s$ whose pointwise evaluations $F_s(t)$ have no repeated eigenvalues on
$[0,1]^2$ and whose arc length is arbitrarily close to $\mathrm{length}(\widetilde{F})$;
moreover, if $\widetilde{F}_1(t)$ already has no repeated eigenvalues for all $t \in [0,1]$,
then $F$ can be chosen to satisfy $F_1 = \widetilde{F}_1$.

## Main declarations

- `exists_contDiffOn_approx_leng`: $C^\infty$-smooth `(s, t)`-matrix realization of
  Corollary `\label{leng}`.
- `corollary_leng`: general arc-length-preserving simple-spectrum approximation
  (Corollary `\label{leng}`, parts (1)--(3)).
- `corollary_leng_of_noRepeated_one`: endpoint-preserving refinement (`Moreover` clause of
  Corollary `\label{leng}`) when $\widetilde{F}_1(t)$ has simple spectrum for all $t \in [0,1]$.

## Source correspondence

`main.tex` (`arXiv:1212.6809`, lines 193--319):
- Section 3, Corollary 3.3 (lines 193--199, proof lines 201--319):
  `exists_contDiffOn_approx_leng`, `corollary_leng`, `corollary_leng_of_noRepeated_one`.
-/

public section
noncomputable section

open scoped CStarAlgebra ComplexOrder ContDiff ENNReal Topology unitInterval

namespace Papers.arxiv_1212_6809

/-! ### Section 1: Smooth 2D Unitary Interpolation and Proof of Corollary `\label{leng}` -/

section CorollaryLeng

private def smooth2DInterp {k n : ℕ}
    (G : Fin (n + 1) → ℝ → CStarMatrix (Fin k) (Fin k) ℂ)
    (s_grid : Fin (n + 1) → ℝ)
    (S_mat : Fin n → ℝ → CStarMatrix (Fin k) (Fin k) ℂ) (x : ℝ × ℝ) :
    CStarMatrix (Fin k) (Fin k) ℂ :=
  G 0 x.2 * (List.ofFn fun j : Fin n ↦
    NormedSpace.exp
      (Real.smoothTransition ((x.1 - s_grid j.castSucc) / (s_grid j.succ - s_grid j.castSucc)) •
        S_mat j x.2)).prod

private lemma smooth2DInterp_contDiffOn {k n : ℕ}
    {G : Fin (n + 1) → ℝ → CStarMatrix (Fin k) (Fin k) ℂ} (hG0 : ContDiff ℝ ∞ (G 0))
    (s_grid : Fin (n + 1) → ℝ) {S_mat : Fin n → ℝ → CStarMatrix (Fin k) (Fin k) ℂ}
    (hS_cd : ∀ j : Fin n, ContDiffOn ℝ ∞ (S_mat j) (Set.Icc 0 1)) :
    ContDiffOn ℝ ∞ (smooth2DInterp G s_grid S_mat) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  let Q : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
  change ContDiffOn ℝ ∞ (fun x : ℝ × ℝ ↦ G 0 x.2 * (List.ofFn fun j : Fin n ↦
    NormedSpace.exp
      (Real.smoothTransition ((x.1 - s_grid j.castSucc) / (s_grid j.succ - s_grid j.castSucc)) •
        S_mat j x.2)).prod) Q
  refine (hG0.comp_contDiffOn contDiffOn_snd).mul (contDiffOn_list_prod_ofFn fun j ↦ ?_)
  have hξ_cd : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ ↦
      Real.smoothTransition ((x.1 - s_grid j.castSucc) / (s_grid j.succ - s_grid j.castSucc))) Q :=
    ((Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_id.sub contDiff_const).div_const _)).comp_contDiffOn contDiffOn_fst
  exact (NormedSpace.contDiff_exp (𝕂 := ℝ)).comp_contDiffOn
    (contDiffOn_real_smul_cstar hξ_cd ((hS_cd j).comp contDiffOn_snd fun _ hx ↦ hx.2))

private lemma smooth2DInterp_mem_unitary {k n : ℕ}
    {G : Fin (n + 1) → ℝ → CStarMatrix (Fin k) (Fin k) ℂ}
    (hG0_u : ∀ t : ℝ, G 0 t ∈ unitary (CStarMatrix (Fin k) (Fin k) ℂ))
    (s_grid : Fin (n + 1) → ℝ) {S_mat : Fin n → ℝ → CStarMatrix (Fin k) (Fin k) ℂ}
    (hS_skew : ∀ (j : Fin n) (t : unitInterval), star (S_mat j (t : ℝ)) = -(S_mat j (t : ℝ))) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      smooth2DInterp G s_grid S_mat x ∈ unitary (CStarMatrix (Fin k) (Fin k) ℂ) := fun x hx ↦ by
  refine Submonoid.mul_mem _ (hG0_u x.2) (list_prod_ofFn_mem_unitary fun j ↦
    exp_skewHerm_mem_unitary ?_)
  rw [star_smul, star_trivial, hS_skew j ⟨x.2, hx.2⟩, smul_neg]

private lemma smooth2DInterp_piece {k n : ℕ}
    {G : Fin (n + 1) → ℝ → CStarMatrix (Fin k) (Fin k) ℂ}
    (hG_u : ∀ (j : Fin (n + 1)) (t : ℝ), G j t ∈ unitary (CStarMatrix (Fin k) (Fin k) ℂ))
    {s_grid : Fin (n + 1) → ℝ} (hs_strict : StrictMono s_grid)
    {S_mat : Fin n → ℝ → CStarMatrix (Fin k) (Fin k) ℂ}
    (hS_exp : ∀ (j : Fin n) (t : unitInterval),
      NormedSpace.exp (S_mat j (t : ℝ)) = star (G j.castSucc (t : ℝ)) * G j.succ (t : ℝ))
    (j : Fin n) {p : ℝ} (hp : p ∈ Set.Icc (s_grid j.castSucc) (s_grid j.succ))
    (t : unitInterval) :
    smooth2DInterp G s_grid S_mat (p, (t : ℝ)) =
      G j.castSucc (t : ℝ) * NormedSpace.exp
        (Real.smoothTransition ((p - s_grid j.castSucc) / (s_grid j.succ - s_grid j.castSucc)) •
          S_mat j (t : ℝ)) := by
  let B := CStarMatrix (Fin k) (Fin k) ℂ
  let ξ : Fin n → ℝ → ℝ := fun r q ↦
    Real.smoothTransition ((q - s_grid r.castSucc) / (s_grid r.succ - s_grid r.castSucc))
  let fac : Fin n → B := fun r ↦ NormedSpace.exp (ξ r p • S_mat r (t : ℝ))
  have hgt : ∀ r : Fin n, j < r → fac r = 1 := fun r hr ↦ by
    have hple : p ≤ s_grid r.castSucc :=
      hp.2.trans (hs_strict.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hr)))
    have hden : 0 < s_grid r.succ - s_grid r.castSucc :=
      sub_pos.mpr (hs_strict r.castSucc_lt_succ)
    have hnonpos : (p - s_grid r.castSucc) / (s_grid r.succ - s_grid r.castSucc) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hple) hden.le
    simp [fac, ξ, Real.smoothTransition.zero_of_nonpos hnonpos]
  have hpref : ∀ r : Fin j.1, fac ⟨r.1, by omega⟩ =
      star (G ⟨r.1, by omega⟩ (t : ℝ)) * G ⟨r.1 + 1, by omega⟩ (t : ℝ) := fun r ↦ by
    let r' : Fin n := ⟨r.1, r.2.trans j.2⟩
    have hge' : s_grid r'.succ ≤ p :=
      (hs_strict.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt r.2))).trans hp.1
    have hden : 0 < s_grid r'.succ - s_grid r'.castSucc :=
      sub_pos.mpr (hs_strict r'.castSucc_lt_succ)
    have hge1 : 1 ≤ (p - s_grid r'.castSucc) / (s_grid r'.succ - s_grid r'.castSucc) :=
      (one_le_div hden).mpr (by linarith)
    have hst : ξ r' p = 1 := Real.smoothTransition.one_of_one_le hge1
    change NormedSpace.exp (ξ r' p • S_mat r' (t : ℝ)) = _
    rw [hst, one_smul, hS_exp r' t]; rfl
  change G 0 (t : ℝ) * (List.ofFn fac).prod = _
  rw [list_prod_ofFn_eq_prefix_mul_of_gt_eq_one (f := fac) j hgt, ← mul_assoc]
  have hpref_prod : (List.ofFn fun r : Fin j.1 ↦ fac ⟨r.1, by omega⟩).prod =
      (List.ofFn fun r : Fin j.1 ↦
        star (G ⟨r.1, by omega⟩ (t : ℝ)) * G ⟨r.1 + 1, by omega⟩ (t : ℝ)).prod := by
    congr 1; exact List.ofFn_inj.mpr (funext hpref)
  rw [hpref_prod, list_prod_ofFn_telescope (fun q ↦ hG_u q (t : ℝ)) j.1 j.2.le]; rfl

private lemma smooth2DInterp_length_bounds {k n : ℕ} (hn_pos : 1 ≤ n)
    {G : Fin (n + 1) → ℝ → CStarMatrix (Fin k) (Fin k) ℂ}
    (hG_u : ∀ (j : Fin (n + 1)) (t : ℝ), G j t ∈ unitary (CStarMatrix (Fin k) (Fin k) ℂ))
    {s_grid : Fin (n + 1) → ℝ} (hs_strict : StrictMono s_grid)
    (hs0 : s_grid 0 = 0) (hs_last : s_grid ⟨n, Nat.lt_succ_self n⟩ = 1)
    (hs_mem : ∀ j : Fin (n + 1), s_grid j ∈ Set.Icc (0 : ℝ) 1)
    {S_mat : Fin n → ℝ → CStarMatrix (Fin k) (Fin k) ℂ}
    (hS_exp : ∀ (j : Fin n) (t : unitInterval),
      NormedSpace.exp (S_mat j (t : ℝ)) = star (G j.castSucc (t : ℝ)) * G j.succ (t : ℝ))
    (hS_skew : ∀ (j : Fin n) (t : unitInterval), star (S_mat j (t : ℝ)) = -(S_mat j (t : ℝ)))
    {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hS_norm : ∀ (j : Fin n) (t : unitInterval),
      ‖S_mat j (t : ℝ)‖ ≤ (1 + ε₁) * ‖star (G j.castSucc (t : ℝ)) * G j.succ (t : ℝ) - 1‖)
    {G_alg : Fin (n + 1) → CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)}
    (hG_alg_eval : ∀ (j : Fin (n + 1)) (t : unitInterval),
      CStarMatrix.ofMatrix (evalMatrix (G_alg j) t) = G j (t : ℝ))
    (hG'_cd : ContDiffOn ℝ ∞ (smooth2DInterp G s_grid S_mat) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hG'_u : ∀ x ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      smooth2DInterp G s_grid S_mat x ∈ unitary (CStarMatrix (Fin k) (Fin k) ℂ)) :
    ENNReal.ofReal (∑ j : Fin n, ‖G_alg j.succ - G_alg j.castSucc‖) ≤
        CStarAlgebra.unitaryPathLength
          (matrixFamilyToUnitaryPath (smooth2DInterp G s_grid S_mat) hG'_cd.continuousOn hG'_u) ∧
      CStarAlgebra.unitaryPathLength
          (matrixFamilyToUnitaryPath (smooth2DInterp G s_grid S_mat) hG'_cd.continuousOn hG'_u) ≤
        ENNReal.ofReal ((1 + ε₁) * ∑ j : Fin n, ‖G_alg j.succ - G_alg j.castSucc‖) := by
  let A := CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)
  let G'_tilde := smooth2DInterp G s_grid S_mat
  let G'_alg := matrixFamilyToUnitaryPath G'_tilde hG'_cd.continuousOn hG'_u
  let d_G : ℝ := ∑ j : Fin n, ‖G_alg j.succ - G_alg j.castSucc‖
  let ξ : Fin n → ℝ → ℝ := fun j p ↦
    Real.smoothTransition ((p - s_grid j.castSucc) / (s_grid j.succ - s_grid j.castSucc))
  have hG'_piece : ∀ (j : Fin n) {p : ℝ}, p ∈ Set.Icc (s_grid j.castSucc) (s_grid j.succ) →
      ∀ t : unitInterval, G'_tilde (p, (t : ℝ)) =
        G j.castSucc (t : ℝ) * NormedSpace.exp (ξ j p • S_mat j (t : ℝ)) :=
    fun j {_} hp t ↦ smooth2DInterp_piece hG_u hs_strict hS_exp j hp t
  have hG_alg_end : ∀ j : Fin (n + 1), (G'_alg ⟨s_grid j, hs_mem j⟩ : A) = G_alg j := fun j ↦ by
    apply (matrixContinuousEquiv unitInterval k).injective
    refine ContinuousMap.ext fun t ↦ ?_
    change matrixContinuousEquiv unitInterval k (G'_alg ⟨s_grid j, hs_mem j⟩ : A) t =
      matrixContinuousEquiv unitInterval k (G_alg j) t
    rw [← ofMatrix_evalMatrix, ← ofMatrix_evalMatrix,
      ofMatrix_evalMatrix_matrixFamilyToUnitaryPath, hG_alg_eval j t]
    change G'_tilde (s_grid j, (t : ℝ)) = G j (t : ℝ)
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = 0 := Fin.ext hj0; subst hj_eq
      let z₀ : Fin n := ⟨0, hn_pos⟩
      have hz₀ : z₀.castSucc = 0 := Fin.ext rfl
      rw [hG'_piece z₀ ⟨by rw [hz₀],
        by rw [← hz₀]; exact (hs_strict z₀.castSucc_lt_succ).le⟩ t]
      have hξ0 : ξ z₀ (s_grid 0) = 0 := by
        dsimp only [ξ]
        rw [show s_grid z₀.castSucc = s_grid 0 from rfl, sub_self, zero_div,
          Real.smoothTransition.zero_of_nonpos le_rfl]
      rw [hξ0, zero_smul, NormedSpace.exp_zero, mul_one]; rfl
    · let j' : Fin n := ⟨j.1 - 1, by omega⟩
      have hj_succ : j = j'.succ := Fin.ext (by dsimp [j']; omega)
      rw [hj_succ, hG'_piece j' ⟨(hs_strict j'.castSucc_lt_succ).le, le_rfl⟩ t]
      have hξ1 : ξ j' (s_grid j'.succ) = 1 := by
        dsimp only [ξ]
        rw [div_self (sub_pos.mpr (hs_strict j'.castSucc_lt_succ)).ne',
          Real.smoothTransition.one_of_one_le le_rfl]
      rw [hξ1, one_smul, hS_exp j' t]
      change G j'.castSucc (t : ℝ) * (star (G j'.castSucc (t : ℝ)) * G j'.succ (t : ℝ)) = _
      rw [← mul_assoc, (Unitary.mem_iff.mp (hG_u j'.castSucc (t : ℝ))).2, one_mul]
  let G'_fun : ℝ → A := fun p ↦ (G'_alg (Set.projIcc 0 1 zero_le_one p) : A)
  let s_nat : ℕ → ℝ := fun j ↦ if h : j ≤ n then s_grid ⟨j, Nat.lt_succ_of_le h⟩ else 1
  have hs_nat_mono : Monotone s_nat := fun a b hab ↦ by
    by_cases hb : b ≤ n
    · simp only [s_nat, hab.trans hb, hb, ↓reduceDIte]
      exact hs_strict.monotone (by exact_mod_cast hab)
    · by_cases ha : a ≤ n
      · simp only [s_nat, ha, hb, ↓reduceDIte]; exact (hs_mem _).2
      · simp [s_nat, ha, hb]
  have hpiece_len : ∀ j : Fin n,
      ENNReal.ofReal ‖G_alg j.succ - G_alg j.castSucc‖ ≤
        eVariationOn G'_fun (Set.Icc (s_grid j.castSucc) (s_grid j.succ)) ∧
      eVariationOn G'_fun (Set.Icc (s_grid j.castSucc) (s_grid j.succ)) ≤
        ENNReal.ofReal ((1 + ε₁) * ‖G_alg j.succ - G_alg j.castSucc‖) := fun j ↦ by
    refine ⟨?_, ?_⟩
    · have he := eVariationOn.edist_le G'_fun
        (Set.left_mem_Icc.mpr (hs_strict j.castSucc_lt_succ).le)
        (Set.right_mem_Icc.mpr (hs_strict j.castSucc_lt_succ).le)
      dsimp only [G'_fun] at he
      rw [Set.projIcc_of_mem zero_le_one (hs_mem j.castSucc),
        Set.projIcc_of_mem zero_le_one (hs_mem j.succ),
        hG_alg_end, hG_alg_end, edist_dist, dist_comm, dist_eq_norm] at he
      exact he
    · have hev := eVariationOn_Icc_le_of_dist_le (lo := (0 : ℝ)) (hi := (1 : ℝ))
        (f := G'_fun) (a := s_grid j.castSucc) (b := s_grid j.succ)
        (C := (1 + ε₁) * ‖G_alg j.succ - G_alg j.castSucc‖) (φ := ξ j)
        (mul_nonneg (by linarith) (norm_nonneg _))
        (fun x _ ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
        (fun p₁ hp₁ p₂ hp₂ hp₁₂ ↦ by
          have hp₁_01 : p₁ ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨(hs_mem j.castSucc).1.trans hp₁.1, hp₁.2.trans (hs_mem j.succ).2⟩
          have hp₂_01 : p₂ ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨(hs_mem j.castSucc).1.trans hp₂.1, hp₂.2.trans (hs_mem j.succ).2⟩
          rw [dist_eq_norm]; dsimp only [G'_fun]
          rw [Set.projIcc_of_mem zero_le_one hp₁_01, Set.projIcc_of_mem zero_le_one hp₂_01,
            norm_le_iff_forall_evalMatrix _ (mul_nonneg (mul_nonneg (by linarith) (norm_nonneg _))
              (sub_nonneg.mpr (Real.smoothTransition.monotone
                (div_le_div_of_nonneg_right (sub_le_sub_right hp₁₂ _)
                  (sub_pos.mpr (hs_strict j.castSucc_lt_succ)).le))))]
          intro t
          rw [evalMatrix_sub, ← CStarMatrix.of_sub_of,
            ofMatrix_evalMatrix_matrixFamilyToUnitaryPath,
            ofMatrix_evalMatrix_matrixFamilyToUnitaryPath,
            hG'_piece j hp₂ t, hG'_piece j hp₁ t,
            norm_unitary_mul_sub_mul (hG_u j.castSucc (t : ℝ))]
          have hexp_le := norm_exp_smul_sub_exp_smul_le (hS_skew j t) (ξ j p₂) (ξ j p₁)
          have hξ_le : ξ j p₁ ≤ ξ j p₂ := Real.smoothTransition.monotone
            (div_le_div_of_nonneg_right (sub_le_sub_right hp₁₂ _)
              (sub_pos.mpr (hs_strict j.castSucc_lt_succ)).le)
          rw [abs_of_nonneg (sub_nonneg.mpr hξ_le), mul_comm] at hexp_le
          have hstep_le :
              ‖star (G j.castSucc (t : ℝ)) * G j.succ (t : ℝ) - 1‖ ≤
                ‖G_alg j.succ - G_alg j.castSucc‖ := by
            rw [norm_unitary_star_mul_sub_one (hG_u j.castSucc (t : ℝ)),
              ← hG_alg_eval j.succ t, ← hG_alg_eval j.castSucc t,
              CStarMatrix.of_sub_of, ← evalMatrix_sub]
            exact norm_ofMatrix_evalMatrix_le _ t
          exact hexp_le.trans (mul_le_mul_of_nonneg_right
            ((hS_norm j t).trans (mul_le_mul_of_nonneg_left hstep_le (by linarith)))
            (sub_nonneg.mpr hξ_le)))
      simpa only [sub_zero, mul_one] using hev
  have hsplit := eVariationOn.sum' G'_fun hs_nat_mono (n := n)
  rw [show s_nat 0 = 0 by simp [s_nat, hs0],
    show s_nat n = 1 by simp [s_nat, hs_last], ← CStarAlgebra.unitaryPathLength_def] at hsplit
  change ENNReal.ofReal d_G ≤ CStarAlgebra.unitaryPathLength G'_alg ∧
    CStarAlgebra.unitaryPathLength G'_alg ≤ ENNReal.ofReal ((1 + ε₁) * d_G)
  rw [← hsplit]
  refine ⟨?_, ?_⟩
  · dsimp only [d_G]
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hj0 : j ≤ n := hj.le; have hj1 : j + 1 ≤ n := hj
    simp only [hj, hj0, hj1, ↓reduceDIte, s_nat]; exact (hpiece_len ⟨j, hj⟩).1
  · dsimp only [d_G]
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
      mul_nonneg (by linarith) (norm_nonneg _), Finset.sum_fin_eq_sum_range]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hj0 : j ≤ n := hj.le; have hj1 : j + 1 ≤ n := hj
    simp only [hj, hj0, hj1, ↓reduceDIte, s_nat]; exact (hpiece_len ⟨j, hj⟩).2

private lemma smooth2DInterp_arith_gap {L_tilde d_F d_G L_G' δ_step ε₁ ε : ℝ}
    (hε : 0 < ε) (hL_nn : 0 ≤ L_tilde) (hε₁ : ε₁ = (ε / 16) / (L_tilde + ε / 8 + 1))
    (hδ_le : δ_step / 2 ≤ ε / 16) (hd_diff : |d_G - d_F| ≤ δ_step / 2)
    (hs_le_var : d_F ≤ L_tilde) (hvar_le_sum : L_tilde ≤ d_F + ε / 16)
    (hdG_le_LG' : d_G ≤ L_G') (hLG'_le_mul : L_G' ≤ (1 + ε₁) * d_G) :
    |L_G' - L_tilde| < ε / 4 := by
  have hε₁_pos : 0 < ε₁ := by rw [hε₁]; positivity
  have h1_diff := abs_le.mp hd_diff
  have hdG_upper : d_G ≤ L_tilde + ε / 16 := by linarith
  have hdG_lower : L_tilde ≤ d_G + ε / 8 := by linarith
  have hε₁_dG : ε₁ * d_G < ε / 16 := by
    have hnum : ε₁ * (L_tilde + ε / 8 + 1) = ε / 16 := by
      rw [hε₁]; exact div_mul_cancel₀ _ (by linarith)
    calc
      ε₁ * d_G < ε₁ * (L_tilde + ε / 8 + 1) := mul_lt_mul_of_pos_left (by linarith) hε₁_pos
      _ = ε / 16 := hnum
  exact abs_lt.mpr ⟨by linarith, by linarith⟩


private lemma exists_smooth_2d_unitary_interp {k : ℕ}
    (F_tilde : C(unitInterval, unitary (CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ))))
    (hrect : CStarAlgebra.unitaryPathLength F_tilde < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G'_tilde : ℝ × ℝ → CStarMatrix (Fin k) (Fin k) ℂ)
      (hG'_cd : ContDiffOn ℝ ∞ G'_tilde (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
      (hG'_u : ∀ x ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1,
        G'_tilde x ∈ unitary (CStarMatrix (Fin k) (Fin k) ℂ)),
      let G'_alg := matrixFamilyToUnitaryPath G'_tilde hG'_cd.continuousOn hG'_u
      (∀ s : unitInterval,
        ‖(G'_alg s : CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)) - (F_tilde s : _)‖ <
          ε / 2) ∧
      CStarAlgebra.unitaryPathLength G'_alg < ⊤ ∧
      |(CStarAlgebra.unitaryPathLength G'_alg).toReal -
        (CStarAlgebra.unitaryPathLength F_tilde).toReal| < ε / 4 := by
  let B := CStarMatrix (Fin k) (Fin k) ℂ
  let A := CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)
  let L_tilde : ℝ := (CStarAlgebra.unitaryPathLength F_tilde).toReal
  have hL_nn : 0 ≤ L_tilde := ENNReal.toReal_nonneg
  let ε₁ : ℝ := (ε / 16) / (L_tilde + ε / 8 + 1)
  have hε₁ : 0 < ε₁ := div_pos (by linarith) (by linarith)
  obtain ⟨δ₀, hδ₀_mem, hδ₀_arccos⟩ := arccos_one_sub_sq_div_two_le_one_add_mul hε₁
  obtain ⟨r₀, hr₀, r₁, hr₁, logU, hlog_cd, _, hlog_spec⟩ := exists_local_unitary_log k
  let δ_step : ℝ := min (min r₀ δ₀) (min (ε / 8) (1 / 2))
  have hδ_step : 0 < δ_step :=
    lt_min (lt_min hr₀.1 hδ₀_mem.1) (lt_min (by linarith) (by norm_num))
  obtain ⟨n, hn_pos, s_grid, hs_strict, hs0, hs_last, hs_mem, hs_step_close, hs_le_var,
      hvar_le_sum⟩ :=
    exists_strictMono_partition_of_unitaryPathLength F_tilde hrect
      (by linarith : 0 < ε / 16) hδ_step
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let sliceU : Fin (n + 1) → C(unitInterval, unitary B) := fun j ↦
    evalUnitaryPath (F_tilde ⟨s_grid j, hs_mem j⟩)
  have hG_ex : ∀ j : Fin (n + 1), ∃ G_j : ℝ → B,
      ContDiff ℝ ∞ G_j ∧ (∀ t : ℝ, G_j t ∈ unitary B) ∧
      (∀ t : unitInterval, ‖G_j (t : ℝ) - (sliceU j t : B)‖ < δ_step / (4 * n)) := fun j ↦
    approx_unitary_cont_by_contDiff (sliceU j) (div_pos hδ_step (by positivity))
  choose G hG_cd hG_u hG_close using hG_ex
  let stepG : Fin n → ℝ → B := fun j t ↦ star (G j.castSucc t) * G j.succ t
  have hstepG_u : ∀ (j : Fin n) (t : ℝ), stepG j t ∈ unitary B := fun j t ↦
    Submonoid.mul_mem _ (Unitary.star_mem (hG_u j.castSucc t)) (hG_u j.succ t)
  have hstepG_close : ∀ (j : Fin n) (t : unitInterval), ‖stepG j (t : ℝ) - 1‖ < δ_step :=
    fun j t ↦ by
      rw [show stepG j (t : ℝ) = star (G j.castSucc (t : ℝ)) * G j.succ (t : ℝ) from rfl,
        norm_unitary_star_mul_sub_one (hG_u j.castSucc (t : ℝ))]
      have hF_step := hs_step_close j ⟨s_grid j.succ, hs_mem j.succ⟩
        ⟨(hs_strict j.castSucc_lt_succ).le, le_rfl⟩
      rw [Set.projIcc_of_mem zero_le_one (hs_mem j.castSucc)] at hF_step
      have hF_pt : ‖(sliceU j.succ t : B) - (sliceU j.castSucc t : B)‖ < δ_step / 2 := by
        have heq : (sliceU j.succ t : B) - (sliceU j.castSucc t : B) =
            CStarMatrix.ofMatrix (evalMatrix
              ((F_tilde ⟨s_grid j.succ, hs_mem j.succ⟩ : A) -
                (F_tilde ⟨s_grid j.castSucc, hs_mem j.castSucc⟩ : A)) t) := by
          dsimp only [sliceU]
          rw [coe_evalUnitaryPath_apply, coe_evalUnitaryPath_apply, evalMatrix_sub,
            ← CStarMatrix.of_sub_of]
        rw [heq]; exact (norm_ofMatrix_evalMatrix_le _ t).trans_lt hF_step
      have h1 := hG_close j.succ t; have h2 := hG_close j.castSucc t
      rw [norm_sub_rev] at h2
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (G j.succ (t : ℝ)) (sliceU j.succ t : B) (G j.castSucc (t : ℝ))
      have htri2 := norm_sub_le_norm_sub_add_norm_sub
        (sliceU j.succ t : B) (sliceU j.castSucc t : B) (G j.castSucc (t : ℝ))
      have hdiv : δ_step / (4 * n) ≤ δ_step / 4 :=
        div_le_div_of_nonneg_left hδ_step.le (by positivity)
          (by linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn_pos])
      linarith
  let S_mat : Fin n → ℝ → B := fun j t ↦ logU (stepG j t)
  have hS_spec : ∀ (j : Fin n) (t : unitInterval),
      ‖S_mat j (t : ℝ)‖ < r₁ ∧ NormedSpace.exp (S_mat j (t : ℝ)) = stepG j (t : ℝ) ∧
      star (S_mat j (t : ℝ)) = -(S_mat j (t : ℝ)) ∧
      ‖S_mat j (t : ℝ)‖ = Real.arccos (1 - ‖stepG j (t : ℝ) - 1‖ ^ 2 / 2) := fun j t ↦
    hlog_spec (stepG j (t : ℝ)) (hstepG_u j (t : ℝ))
      ((hstepG_close j t).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hS_cd : ∀ j : Fin n, ContDiffOn ℝ ∞ (S_mat j) (Set.Icc 0 1) := fun j ↦ by
    let starL : B →L[ℝ] B :=
      { toFun := star, map_add' := star_add,
        map_smul' := fun r M ↦ by ext a b; simp, cont := continuous_star }
    have hstep_cd : ContDiff ℝ ∞ (stepG j) :=
      (starL.contDiff.comp (hG_cd j.castSucc)).mul (hG_cd j.succ)
    refine (hlog_cd.of_le le_top).comp hstep_cd.contDiffOn fun t ht ↦ ?_
    simpa [Metric.mem_ball, dist_eq_norm] using
      (hstepG_close j ⟨t, ht⟩).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  let G'_tilde : ℝ × ℝ → B := smooth2DInterp G s_grid S_mat
  have hG'_cd : ContDiffOn ℝ ∞ G'_tilde (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    smooth2DInterp_contDiffOn (hG_cd 0) s_grid hS_cd
  have hG'_u : ∀ x ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, G'_tilde x ∈ unitary B :=
    smooth2DInterp_mem_unitary (hG_u 0) s_grid fun j t ↦ (hS_spec j t).2.2.1
  let G'_alg := matrixFamilyToUnitaryPath G'_tilde hG'_cd.continuousOn hG'_u
  have hG'_close_F : ∀ s : unitInterval, ‖(G'_alg s : A) - (F_tilde s : A)‖ < ε / 2 := fun s ↦ by
    obtain ⟨j, hj_mem⟩ := exists_fin_mem_Icc_of_partition hn_pos hs0 hs_last s.2
    rw [← norm_matrixContinuousEquiv, ContinuousMap.norm_lt_iff _ (half_pos hε)]
    intro t
    rw [map_sub, ContinuousMap.sub_apply, ← ofMatrix_evalMatrix, ← ofMatrix_evalMatrix,
      ofMatrix_evalMatrix_matrixFamilyToUnitaryPath]
    change ‖G'_tilde ((s : ℝ), (t : ℝ)) -
      CStarMatrix.ofMatrix (evalMatrix (F_tilde s : A) t)‖ < ε / 2
    have h1 : ‖G'_tilde ((s : ℝ), (t : ℝ)) - G j.castSucc (t : ℝ)‖ < δ_step := by
      dsimp only [G'_tilde]
      rw [smooth2DInterp_piece hG_u hs_strict (fun j t ↦ (hS_spec j t).2.1) j hj_mem t,
        norm_unitary_mul_sub_self (hG_u j.castSucc (t : ℝ))]
      have hα : Real.smoothTransition (((s : ℝ) - s_grid j.castSucc) /
          (s_grid j.succ - s_grid j.castSucc)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      have hle := norm_exp_smul_sub_one_le (hS_spec j t).2.2.1 ((hS_spec j t).1.trans hr₁.2) hα
      rw [(hS_spec j t).2.1] at hle; exact hle.trans_lt (hstepG_close j t)
    have h2 : ‖G j.castSucc (t : ℝ) - (sliceU j.castSucc t : B)‖ < δ_step / 4 :=
      (hG_close j.castSucc t).trans_le (div_le_div_of_nonneg_left hδ_step.le (by positivity)
        (by linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn_pos]))
    have h3 : ‖(sliceU j.castSucc t : B) -
        CStarMatrix.ofMatrix (evalMatrix (F_tilde s : A) t)‖ < δ_step / 2 := by
      have hF := hs_step_close j s hj_mem
      rw [Set.projIcc_of_mem zero_le_one (hs_mem j.castSucc)] at hF
      have heq : (sliceU j.castSucc t : B) - CStarMatrix.ofMatrix (evalMatrix (F_tilde s : A) t) =
          -CStarMatrix.ofMatrix (evalMatrix
            ((F_tilde s : A) - (F_tilde ⟨s_grid j.castSucc, hs_mem j.castSucc⟩ : A)) t) := by
        dsimp only [sliceU]
        rw [coe_evalUnitaryPath_apply, evalMatrix_sub, ← CStarMatrix.of_sub_of, neg_sub]
      rw [heq, norm_neg]; exact (norm_ofMatrix_evalMatrix_le _ t).trans_lt hF
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (G'_tilde ((s : ℝ), (t : ℝ))) (G j.castSucc (t : ℝ))
      (CStarMatrix.ofMatrix (evalMatrix (F_tilde s : A) t))
    have htri2 := norm_sub_le_norm_sub_add_norm_sub
      (G j.castSucc (t : ℝ)) (sliceU j.castSucc t : B)
      (CStarMatrix.ofMatrix (evalMatrix (F_tilde s : A) t))
    have hδ_ε : δ_step ≤ ε / 8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  let G_alg : Fin (n + 1) → A := fun j ↦
    (matrixContinuousEquiv unitInterval k).symm
      ⟨fun t ↦ G j (t : ℝ), ((hG_cd j).continuous).comp continuous_subtype_val⟩
  have hG_alg_eval : ∀ (j : Fin (n + 1)) (t : unitInterval),
      CStarMatrix.ofMatrix (evalMatrix (G_alg j) t) = G j (t : ℝ) := fun j t ↦ by
    rw [ofMatrix_evalMatrix, (matrixContinuousEquiv unitInterval k).apply_symm_apply]; rfl
  have hG_alg_close : ∀ j : Fin (n + 1),
      ‖G_alg j - (F_tilde ⟨s_grid j, hs_mem j⟩ : A)‖ ≤ δ_step / (4 * n) := fun j ↦ by
    rw [norm_le_iff_forall_evalMatrix _ (div_nonneg hδ_step.le (by positivity))]
    intro t
    have heq : CStarMatrix.ofMatrix (evalMatrix (G_alg j - (F_tilde ⟨s_grid j, hs_mem j⟩ : A)) t) =
        G j (t : ℝ) - (sliceU j t : B) := by
      rw [evalMatrix_sub, ← CStarMatrix.of_sub_of, hG_alg_eval j t, coe_evalUnitaryPath_apply]
    rw [heq]; exact (hG_close j t).le
  let d_G : ℝ := ∑ j : Fin n, ‖G_alg j.succ - G_alg j.castSucc‖
  let d_F : ℝ := ∑ j : Fin n,
    ‖(F_tilde (Set.projIcc 0 1 zero_le_one (s_grid j.succ)) : A) -
      (F_tilde (Set.projIcc 0 1 zero_le_one (s_grid j.castSucc)) : A)‖
  have hd_diff : |d_G - d_F| ≤ δ_step / 2 := by
    have hterm : ∀ j : Fin n, |‖G_alg j.succ - G_alg j.castSucc‖ -
        ‖(F_tilde (Set.projIcc 0 1 zero_le_one (s_grid j.succ)) : A) -
          (F_tilde (Set.projIcc 0 1 zero_le_one (s_grid j.castSucc)) : A)‖| ≤
        δ_step / (2 * n) := fun j ↦ by
      rw [Set.projIcc_of_mem zero_le_one (hs_mem j.succ),
        Set.projIcc_of_mem zero_le_one (hs_mem j.castSucc)]
      have heq_sub : (G_alg j.succ - G_alg j.castSucc) -
          ((F_tilde ⟨s_grid j.succ, hs_mem j.succ⟩ : A) -
            (F_tilde ⟨s_grid j.castSucc, hs_mem j.castSucc⟩ : A)) =
          (G_alg j.succ - (F_tilde ⟨s_grid j.succ, hs_mem j.succ⟩ : A)) -
            (G_alg j.castSucc - (F_tilde ⟨s_grid j.castSucc, hs_mem j.castSucc⟩ : A)) := by abel
      have hbound : ‖(G_alg j.succ - G_alg j.castSucc) -
          ((F_tilde ⟨s_grid j.succ, hs_mem j.succ⟩ : A) -
            (F_tilde ⟨s_grid j.castSucc, hs_mem j.castSucc⟩ : A))‖ ≤ δ_step / (2 * n) := by
        rw [heq_sub]
        have h1 := hG_alg_close j.succ; have h2 := hG_alg_close j.castSucc
        have hle := norm_sub_le (G_alg j.succ - (F_tilde ⟨s_grid j.succ, hs_mem j.succ⟩ : A))
          (G_alg j.castSucc - (F_tilde ⟨s_grid j.castSucc, hs_mem j.castSucc⟩ : A))
        have hsum : δ_step / (4 * n) + δ_step / (4 * n) = δ_step / (2 * n) := by
          field_simp; ring
        linarith
      exact (abs_norm_sub_norm_le _ _).trans hbound
    calc
      |d_G - d_F| ≤ ∑ j : Fin n, |‖G_alg j.succ - G_alg j.castSucc‖ -
          ‖(F_tilde (Set.projIcc 0 1 zero_le_one (s_grid j.succ)) : A) -
            (F_tilde (Set.projIcc 0 1 zero_le_one (s_grid j.castSucc)) : A)‖| := by
        dsimp only [d_G, d_F]; rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, δ_step / (2 * n) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = δ_step / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_real_pos.ne']
  have hS_norm : ∀ (j : Fin n) (t : unitInterval),
      ‖S_mat j (t : ℝ)‖ ≤ (1 + ε₁) * ‖star (G j.castSucc (t : ℝ)) * G j.succ (t : ℝ) - 1‖ :=
    fun j t ↦ by
      rw [(hS_spec j t).2.2.2]
      exact hδ₀_arccos _ ⟨norm_nonneg _,
        (hstepG_close j t).le.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hG'_len_bounds := smooth2DInterp_length_bounds hn_pos hG_u hs_strict hs0 hs_last hs_mem
    (fun j t ↦ (hS_spec j t).2.1) (fun j t ↦ (hS_spec j t).2.2.1) hε₁ hS_norm hG_alg_eval
    hG'_cd hG'_u
  have hG'_fin : CStarAlgebra.unitaryPathLength G'_alg < ⊤ :=
    lt_of_le_of_lt hG'_len_bounds.2 ENNReal.ofReal_lt_top
  let L_G' : ℝ := (CStarAlgebra.unitaryPathLength G'_alg).toReal
  have hLG'_eq : ENNReal.ofReal L_G' = CStarAlgebra.unitaryPathLength G'_alg :=
    ENNReal.ofReal_toReal hG'_fin.ne
  have hdG_nn : 0 ≤ d_G := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hdG_le_LG' : d_G ≤ L_G' := by
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, hLG'_eq]; exact hG'_len_bounds.1
  have hLG'_le_mul : L_G' ≤ (1 + ε₁) * d_G := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) hdG_nn), hLG'_eq]
    exact hG'_len_bounds.2
  have hδ_le : δ_step / 2 ≤ ε / 16 := by
    have hδ_ε : δ_step ≤ ε / 8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [hδ_ε]
  exact ⟨G'_tilde, hG'_cd, hG'_u, hG'_close_F, hG'_fin,
    smooth2DInterp_arith_gap hε hL_nn rfl hδ_le hd_diff hs_le_var hvar_le_sum
      hdG_le_LG' hLG'_le_mul⟩

/-- $C^\infty$ matrix-family realization of **Corollary `\label{leng}`**: any rectifiable path
$\widetilde{F}_s \in U(M_k(C([0,1], \mathbb{C})))$ admits a $C^\infty$-smooth unitary family
$F_{\mathrm{smooth}} : [0,1]^2 \to U(M_k(\mathbb{C}))$ whose associated unitary path $F$ is
$\varepsilon$-close to $\widetilde{F}$, has simple spectrum everywhere on $[0,1]^2$, and has arc
length $\varepsilon$-close to $\mathrm{length}(\widetilde{F})$. -/
theorem exists_contDiffOn_approx_leng {k : ℕ}
    (F_tilde : C(unitInterval, unitary (CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ))))
    (hrect : CStarAlgebra.unitaryPathLength F_tilde < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : C(unitInterval, unitary (CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ))))
      (F_smooth : ℝ × ℝ → CStarMatrix (Fin k) (Fin k) ℂ),
      ContDiffOn ℝ ∞ F_smooth (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      (∀ s t : unitInterval,
        CStarMatrix.ofMatrix
            (evalMatrix (F s : CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)) t) =
          F_smooth ((s : ℝ), (t : ℝ))) ∧
      (∀ s : unitInterval,
        ‖(F s : CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)) - (F_tilde s : _)‖ < ε) ∧
      dist F F_tilde < ε ∧
      (∀ s t : unitInterval,
        HasNoRepeatedEigenvalues
          (evalMatrix (F s : CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)) t)) ∧
      CStarAlgebra.unitaryPathLength F < ⊤ ∧
      |(CStarAlgebra.unitaryPathLength F).toReal -
        (CStarAlgebra.unitaryPathLength F_tilde).toReal| < ε := by
  let A := CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)
  obtain ⟨G'_tilde, hG'_cd, hG'_u, hG'_close_F, hG'_fin, hLG'_close⟩ :=
    exists_smooth_2d_unitary_interp F_tilde hrect hε
  let G'_alg := matrixFamilyToUnitaryPath G'_tilde hG'_cd.continuousOn hG'_u
  have hδ_deri : 0 < ε / 4 := by linarith
  obtain ⟨F_smooth, hF_cd, hF_spec⟩ := lemma_deri_infty hG'_cd hG'_u hδ_deri
  let F := matrixFamilyToUnitaryPath F_smooth hF_cd.continuousOn fun x hx ↦ (hF_spec x hx).1
  have hF_close : ∀ s : unitInterval, ‖(F s : A) - (F_tilde s : A)‖ < ε := fun s ↦ by
    have hFG' : ‖(F s : A) - (G'_alg s : A)‖ < ε / 4 :=
      norm_matrixFamily_sub_lt hδ_deri fun t ↦
        (hF_spec ((s : ℝ), (t : ℝ)) (Set.mk_mem_prod s.2 t.2)).2.2.1
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (by linarith [hG'_close_F s])
  have hF_len_pair := abs_unitaryPathLength_sub_le_of_derivWithin_sub_le hF_cd
    (fun x hx ↦ (hF_spec x hx).1) hG'_cd hG'_u hδ_deri.le
    (fun x hx ↦ (hF_spec x hx).2.2.2.1.le) hG'_fin
  refine ⟨F, F_smooth, hF_cd, fun s t ↦ ofMatrix_evalMatrix_matrixFamilyToUnitaryPath s t,
    hF_close, dist_lt_of_forall_coe_sub_lt hε hF_close, fun s t ↦ ?_, hF_len_pair.1, ?_⟩
  · have hev :
        evalMatrix (F s : A) t = CStarMatrix.ofMatrix.symm (F_smooth ((s : ℝ), (t : ℝ))) := by
      rw [← ofMatrix_evalMatrix_matrixFamilyToUnitaryPath (f := F_smooth)
        (hf := hF_cd.continuousOn) (hfu := fun x hx ↦ (hF_spec x hx).1) s t,
        Equiv.symm_apply_apply]
    rw [hev]; exact (hF_spec ((s : ℝ), (t : ℝ)) (Set.mk_mem_prod s.2 t.2)).2.1
  · have htri := abs_sub_le (CStarAlgebra.unitaryPathLength F).toReal
      (CStarAlgebra.unitaryPathLength G'_alg).toReal
      (CStarAlgebra.unitaryPathLength F_tilde).toReal
    have hlen' : |(CStarAlgebra.unitaryPathLength F).toReal -
        (CStarAlgebra.unitaryPathLength G'_alg).toReal| ≤ ε / 4 := hF_len_pair.2
    linarith

/-- **Corollary `\label{leng}`** (general simple-spectrum path approximation): for any rectifiable
unitary path $\widetilde{F}_s \in U(M_k(C([0,1], \mathbb{C})))$ and $\varepsilon > 0$, there
exists a rectifiable unitary path $F_s$ such that $\|F - \widetilde{F}\| < \varepsilon$,
$F_s(t)$ has no repeated eigenvalues for all $(s, t) \in [0, 1]^2$, and
$|\mathrm{length}(F) - \mathrm{length}(\widetilde{F})| < \varepsilon$. -/
theorem corollary_leng {k : ℕ}
    (F_tilde : C(unitInterval, unitary (CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ))))
    (hrect : CStarAlgebra.unitaryPathLength F_tilde < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : C(unitInterval, unitary (CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ))),
      (∀ s : unitInterval,
        ‖(F s : CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)) - (F_tilde s : _)‖ < ε) ∧
      dist F F_tilde < ε ∧
      (∀ s t : unitInterval,
        HasNoRepeatedEigenvalues
          (evalMatrix (F s : CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)) t)) ∧
      CStarAlgebra.unitaryPathLength F < ⊤ ∧
      |(CStarAlgebra.unitaryPathLength F).toReal -
        (CStarAlgebra.unitaryPathLength F_tilde).toReal| < ε := by
  obtain ⟨F, _, _, _, h1, h1d, h2, h3a, h3b⟩ := exists_contDiffOn_approx_leng F_tilde hrect hε
  exact ⟨F, h1, h1d, h2, h3a, h3b⟩

private lemma isOpen_hasNoRepeatedEigenvalues_cstar (k : ℕ) :
    IsOpen {U : unitary (CStarMatrix (Fin k) (Fin k) ℂ) |
      HasNoRepeatedEigenvalues
        (CStarMatrix.ofMatrix.symm (U : CStarMatrix (Fin k) (Fin k) ℂ))} := by
  let toMat : unitary (CStarMatrix (Fin k) (Fin k) ℂ) → Matrix.unitaryGroup (Fin k) ℂ :=
    fun U ↦ ⟨CStarMatrix.ofMatrix.symm (U : CStarMatrix (Fin k) (Fin k) ℂ), by
      rw [Matrix.mem_unitaryGroup_iff']
      ext a b
      simpa [Matrix.mul_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply, Matrix.one_apply,
        CStarMatrix.one_apply] using congrFun (congrFun (Unitary.mem_iff.mp U.2).1 a) b⟩
  have htoMat_cont : Continuous toMat := Continuous.subtype_mk
    ((CStarMatrix.ofMatrixL (m := Fin k) (n := Fin k) (A := ℂ)).symm.continuous.comp
      continuous_subtype_val) _
  have heq : {U : unitary (CStarMatrix (Fin k) (Fin k) ℂ) |
      HasNoRepeatedEigenvalues
        (CStarMatrix.ofMatrix.symm (U : CStarMatrix (Fin k) (Fin k) ℂ))} =
      (unitarySpectrumSym k ∘ toMat) ⁻¹' distinctSymSet Circle k := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply,
      unitarySpectrumSym_mem_distinctSymSet_iff, hasNoRepeatedEigenvalues_iff]
    rfl
  rw [heq]
  exact (isOpen_distinctSymSet (Y := Circle) k).preimage
    ((continuous_unitarySpectrumSym k).comp htoMat_cont)

private lemma tailGlue_spec {A : Type*} [CStarAlgebra A]
    (F₀ : C(unitInterval, unitary A)) (u₁ : unitary A)
    {s₀ : ℝ} (hs₀_gt0 : 0 < s₀) (hs₀_lt1 : s₀ < 1)
    {ε η : ℝ} (hε : 0 < ε)
    (hdiff_s₀ : ‖(u₁ : A) - (F₀ ⟨s₀, hs₀_gt0.le, hs₀_lt1.le⟩ : A)‖ <
      min (ε / (2 * Real.pi)) (η / 4))
    (hdiff_s₀_lt2 : ‖(u₁ : A) - (F₀ ⟨s₀, hs₀_gt0.le, hs₀_lt1.le⟩ : A)‖ < 2)
    (hF₀_fin : CStarAlgebra.unitaryPathLength F₀ < ⊤)
    (htail_F₀_le : eVariationOn (fun s ↦ (F₀ (Set.projIcc 0 1 zero_le_one s) : A))
      (Set.Icc s₀ 1) ≤ ENNReal.ofReal (ε / 4)) :
    ∃ F : C(unitInterval, unitary A),
      (∀ s : unitInterval, (s : ℝ) ≤ s₀ → F s = F₀ s) ∧
      (∀ s : unitInterval, s₀ ≤ (s : ℝ) → ‖(F s : A) - (u₁ : A)‖ < min (ε / 2) (η / 2)) ∧
      F 1 = u₁ ∧
      CStarAlgebra.unitaryPathLength F < ⊤ ∧
      |(CStarAlgebra.unitaryPathLength F).toReal -
        (CStarAlgebra.unitaryPathLength F₀).toReal| ≤ ε / 4 := by
  have hs₀_mem : s₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hs₀_gt0.le, hs₀_lt1.le⟩
  let s₀I : unitInterval := ⟨s₀, hs₀_mem⟩
  let u₀ : unitary A := F₀ s₀I
  let h_tail : selfAdjoint A := Unitary.argSelfAdjoint (star u₀ * u₁)
  have hnorm_tail_unit : ‖((star u₀ * u₁ : unitary A) : A) - 1‖ = ‖(u₁ : A) - (u₀ : A)‖ :=
    norm_unitary_star_mul_sub_one u₀.2
  have hnorm_tail_lt2 : ‖((star u₀ * u₁ : unitary A) : A) - 1‖ < 2 := by
    rw [hnorm_tail_unit]; exact hdiff_s₀_lt2
  have hexp_tail : selfAdjoint.expUnitary h_tail = star u₀ * u₁ :=
    expUnitary_argSelfAdjoint hnorm_tail_lt2
  have hh_tail_le : ‖(h_tail : A)‖ ≤ (Real.pi / 2) * ‖(u₁ : A) - (u₀ : A)‖ := by
    change ‖h_tail‖ ≤ _
    rw [Unitary.norm_argSelfAdjoint hnorm_tail_lt2, hnorm_tail_unit]
    exact arccos_one_sub_sq_div_two_le_pi_div_two_mul (norm_nonneg _) hdiff_s₀_lt2.le
  let tailPath : C(unitInterval, selfAdjoint A) :=
    { toFun := fun s ↦
        (Set.projIcc 0 1 zero_le_one (((s : ℝ) - s₀) / (1 - s₀)) : ℝ) • h_tail
      continuous_toFun := Continuous.subtype_mk
        ((continuous_subtype_val.comp (continuous_projIcc.comp
          ((continuous_subtype_val.sub continuous_const).div_const _))).smul
          continuous_const) _ }
  let F : C(unitInterval, unitary A) :=
    { toFun := fun s ↦ F₀ (Set.projIcc 0 1 zero_le_one (min (s : ℝ) s₀)) *
        selfAdjoint.expUnitary (tailPath s)
      continuous_toFun := (F₀.continuous.comp (continuous_projIcc.comp
          (continuous_subtype_val.min continuous_const))).mul
        (selfAdjoint.continuous_expUnitary.comp tailPath.continuous) }
  have hF_left : ∀ s : unitInterval, (s : ℝ) ≤ s₀ → F s = F₀ s := fun s hs ↦ by
    have hproj1 : Set.projIcc 0 1 zero_le_one (s : ℝ) = s := Set.projIcc_of_mem zero_le_one s.2
    have hproj2 : (Set.projIcc 0 1 zero_le_one (((s : ℝ) - s₀) / (1 - s₀)) : ℝ) = 0 := by
      simp [Set.projIcc_of_le_left zero_le_one
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_pos.mpr hs₀_lt1).le)]
    change F₀ (Set.projIcc 0 1 zero_le_one (min (s : ℝ) s₀)) *
      selfAdjoint.expUnitary (tailPath s) = F₀ s
    have htail_eq : tailPath s = 0 := Subtype.ext (by simp [tailPath, hproj2])
    rw [min_eq_left hs, hproj1, htail_eq, selfAdjoint.expUnitary_zero, mul_one]
  have hF_right : ∀ s : unitInterval, s₀ ≤ (s : ℝ) →
      F s = u₀ * selfAdjoint.expUnitary ((((s : ℝ) - s₀) / (1 - s₀)) • h_tail) := fun s hs ↦ by
    have hproj1 : Set.projIcc 0 1 zero_le_one s₀ = s₀I := Set.projIcc_of_mem zero_le_one hs₀_mem
    have hmem : ((s : ℝ) - s₀) / (1 - s₀) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hs) (sub_pos.mpr hs₀_lt1).le,
        (div_le_one (sub_pos.mpr hs₀_lt1)).mpr (by linarith [s.2.2])⟩
    change F₀ (Set.projIcc 0 1 zero_le_one (min (s : ℝ) s₀)) *
      selfAdjoint.expUnitary (tailPath s) = _
    have htail_eq : tailPath s = (((s : ℝ) - s₀) / (1 - s₀)) • h_tail := Subtype.ext (by
      change (Set.projIcc 0 1 zero_le_one (((s : ℝ) - s₀) / (1 - s₀)) : ℝ) • (h_tail : A) = _
      rw [Set.projIcc_of_mem zero_le_one hmem]; rfl)
    rw [min_eq_right hs, hproj1, htail_eq]
  have hF_1 : F 1 = u₁ := by
    rw [hF_right 1 hs₀_lt1.le]
    change u₀ * selfAdjoint.expUnitary ((((1 : ℝ) - s₀) / (1 - s₀)) • h_tail) = u₁
    rw [div_self (sub_pos.mpr hs₀_lt1).ne', one_smul, hexp_tail]
    exact Subtype.ext (by
      change (u₀ : A) * (star (u₀ : A) * (u₁ : A)) = (u₁ : A)
      rw [← mul_assoc, Unitary.mul_star_self_of_mem u₀.2, one_mul])
  have hF_right_close_u1 : ∀ s : unitInterval, s₀ ≤ (s : ℝ) →
      ‖(F s : A) - (u₁ : A)‖ < min (ε / 2) (η / 2) := fun s hs ↦ by
    rw [hF_right s hs]
    let α : ℝ := ((s : ℝ) - s₀) / (1 - s₀)
    have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hs) (sub_pos.mpr hs₀_lt1).le,
        (div_le_one (sub_pos.mpr hs₀_lt1)).mpr (by linarith [s.2.2])⟩
    have hdist_u0 : ‖((u₀ * selfAdjoint.expUnitary (α • h_tail) : unitary A) : A) - (u₀ : A)‖ ≤
        ‖(u₁ : A) - (u₀ : A)‖ := by
      rw [show ((u₀ * selfAdjoint.expUnitary (α • h_tail) : unitary A) : A) =
          (u₀ : A) * (selfAdjoint.expUnitary (α • h_tail) : A) from rfl,
        norm_unitary_mul_sub_self u₀.2]
      exact (Unitary.norm_expUnitary_smul_argSelfAdjoint_sub_one_le (star u₀ * u₁) hα_mem
        hnorm_tail_lt2).trans_eq hnorm_tail_unit
    have htri := norm_sub_le_norm_sub_add_norm_sub
      ((u₀ * selfAdjoint.expUnitary (α • h_tail) : unitary A) : A) (u₀ : A) (u₁ : A)
    rw [norm_sub_rev (u₀ : A) (u₁ : A)] at htri
    have h2 : 2 * ‖(u₁ : A) - (u₀ : A)‖ < min (ε / 2) (η / 2) := by
      refine lt_min ?_ (by linarith [hdiff_s₀.trans_le (min_le_right _ _)])
      have hpi := hdiff_s₀.trans_le (min_le_left _ _)
      have : 2 * (ε / (2 * Real.pi)) ≤ ε / 2 := by
        rw [show 2 * (ε / (2 * Real.pi)) = ε / Real.pi by ring]
        exact div_le_div_of_nonneg_left hε.le (by norm_num) Real.two_le_pi
      linarith
    linarith
  let F_fun : ℝ → A := fun s ↦ (F (Set.projIcc 0 1 zero_le_one s) : A)
  let F₀_fun : ℝ → A := fun s ↦ (F₀ (Set.projIcc 0 1 zero_le_one s) : A)
  have hsplit_F : CStarAlgebra.unitaryPathLength F =
      eVariationOn F_fun (Set.Icc 0 s₀) + eVariationOn F_fun (Set.Icc s₀ 1) := by
    rw [CStarAlgebra.unitaryPathLength_def]
    simpa only [Set.univ_inter] using
      (eVariationOn.Icc_add_Icc F_fun hs₀_mem.1 hs₀_mem.2 (Set.mem_univ _)).symm
  have hsplit_F₀ : CStarAlgebra.unitaryPathLength F₀ =
      eVariationOn F₀_fun (Set.Icc 0 s₀) + eVariationOn F₀_fun (Set.Icc s₀ 1) := by
    rw [CStarAlgebra.unitaryPathLength_def]
    simpa only [Set.univ_inter] using
      (eVariationOn.Icc_add_Icc F₀_fun hs₀_mem.1 hs₀_mem.2 (Set.mem_univ _)).symm
  have hleft_eq : eVariationOn F_fun (Set.Icc 0 s₀) = eVariationOn F₀_fun (Set.Icc 0 s₀) := by
    refine eVariationOn.eq_of_eqOn fun s hs ↦ ?_
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hs₀_lt1.le⟩
    dsimp only [F_fun, F₀_fun]
    rw [Set.projIcc_of_mem zero_le_one hs01, hF_left ⟨s, hs01⟩ hs.2]
  have htail_F_le : eVariationOn F_fun (Set.Icc s₀ 1) ≤ ENNReal.ofReal (ε / 4) := by
    let ψ : ℝ → ℝ := fun s ↦ (s - s₀) / (1 - s₀)
    have hψ_mono : MonotoneOn ψ (Set.Icc s₀ 1) := fun a _ b _ hab ↦
      div_le_div_of_nonneg_right (sub_le_sub_right hab s₀) (sub_pos.mpr hs₀_lt1).le
    have hψ_img : ψ '' Set.Icc s₀ 1 = Set.Icc 0 1 := by
      ext y; simp only [Set.mem_image, Set.mem_Icc, ψ]
      constructor
      · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
        exact ⟨div_nonneg (sub_nonneg.mpr hs1) (sub_pos.mpr hs₀_lt1).le,
          (div_le_one (sub_pos.mpr hs₀_lt1)).mpr (by linarith)⟩
      · rintro ⟨hy0, hy1⟩
        refine ⟨s₀ + (1 - s₀) * y, ⟨by nlinarith [sub_pos.mpr hs₀_lt1],
          by nlinarith [sub_pos.mpr hs₀_lt1]⟩, ?_⟩
        field_simp [(sub_pos.mpr hs₀_lt1).ne']; ring
    let expP : C(unitInterval, unitary A) :=
      (selfAdjoint.expUnitaryPathToOne h_tail).toContinuousMap
    let expFun : ℝ → A := fun y ↦ (expP (Set.projIcc 0 1 zero_le_one y) : A)
    have hEqOn : Set.EqOn F_fun (fun s ↦ (u₀ : A) * expFun (ψ s)) (Set.Icc s₀ 1) := by
      intro s hs
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs₀_gt0.le.trans hs.1, hs.2⟩
      have hψ01 : ψ s ∈ Set.Icc (0 : ℝ) 1 := hψ_img ▸ Set.mem_image_of_mem ψ hs
      dsimp only [F_fun, expFun, expP]
      rw [Set.projIcc_of_mem zero_le_one hs01, hF_right ⟨s, hs01⟩ hs.1,
        Set.projIcc_of_mem zero_le_one hψ01]; rfl
    have hcomp_eq : eVariationOn (fun s ↦ (u₀ : A) * expFun (ψ s)) (Set.Icc s₀ 1) =
        eVariationOn (fun s ↦ expFun (ψ s)) (Set.Icc s₀ 1) := by
      simp only [eVariationOn, edist_dist, dist_eq_norm]
      congr 1; ext ⟨m, u, hu_mono, hu_mem⟩; congr 1; ext i
      exact congrArg ENNReal.ofReal (norm_unitary_mul_sub_mul u₀.2 _ _)
    rw [eVariationOn.eq_of_eqOn hEqOn, hcomp_eq]
    change eVariationOn (expFun ∘ ψ) (Set.Icc s₀ 1) ≤ ENNReal.ofReal (ε / 4)
    rw [eVariationOn.comp_eq_of_monotoneOn expFun ψ hψ_mono, hψ_img,
      ← CStarAlgebra.unitaryPathLength_def]
    refine (CStarAlgebra.unitaryPathLength_expUnitaryPathToOne_le h_tail).trans
      (ENNReal.ofReal_le_ofReal (hh_tail_le.trans ?_))
    calc
      (Real.pi / 2) * ‖(u₁ : A) - (u₀ : A)‖
        ≤ (Real.pi / 2) * (ε / (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left (hdiff_s₀.le.trans (min_le_left _ _)) (half_pos Real.pi_pos).le
      _ = ε / 4 := by field_simp [Real.pi_pos.ne']; norm_num
  have hleft_fin : eVariationOn F₀_fun (Set.Icc 0 s₀) < ⊤ :=
    lt_of_le_of_lt (hsplit_F₀ ▸ le_self_add) hF₀_fin
  have hF_fin : CStarAlgebra.unitaryPathLength F < ⊤ := by
    rw [hsplit_F, hleft_eq]
    exact ENNReal.add_lt_top.mpr ⟨hleft_fin, lt_of_le_of_lt htail_F_le ENNReal.ofReal_lt_top⟩
  have hlen_diff : |(CStarAlgebra.unitaryPathLength F).toReal -
      (CStarAlgebra.unitaryPathLength F₀).toReal| ≤ ε / 4 := by
    have h1 : (CStarAlgebra.unitaryPathLength F).toReal =
        (eVariationOn F₀_fun (Set.Icc 0 s₀)).toReal + (eVariationOn F_fun (Set.Icc s₀ 1)).toReal :=
      by rw [hsplit_F, hleft_eq, ENNReal.toReal_add hleft_fin.ne
        (lt_of_le_of_lt htail_F_le ENNReal.ofReal_lt_top).ne]
    have h2 : (CStarAlgebra.unitaryPathLength F₀).toReal =
        (eVariationOn F₀_fun (Set.Icc 0 s₀)).toReal +
          (eVariationOn F₀_fun (Set.Icc s₀ 1)).toReal :=
      by rw [hsplit_F₀, ENNReal.toReal_add hleft_fin.ne
        (lt_of_le_of_lt htail_F₀_le ENNReal.ofReal_lt_top).ne]
    have ht1 : (eVariationOn F_fun (Set.Icc s₀ 1)).toReal ≤ ε / 4 :=
      ENNReal.toReal_le_of_le_ofReal (by linarith) htail_F_le
    have ht2 : (eVariationOn F₀_fun (Set.Icc s₀ 1)).toReal ≤ ε / 4 :=
      ENNReal.toReal_le_of_le_ofReal (by linarith) htail_F₀_le
    rw [h1, h2, abs_le]
    constructor <;> linarith [ENNReal.toReal_nonneg (a := eVariationOn F_fun (Set.Icc s₀ 1)),
      ENNReal.toReal_nonneg (a := eVariationOn F₀_fun (Set.Icc s₀ 1))]
  exact ⟨F, hF_left, hF_right_close_u1, hF_1, hF_fin, hlen_diff⟩

/-- **Corollary `\label{leng}` (`Moreover` clause, endpoint-preserving refinement)**: if
$\widetilde{F}_s$ is rectifiable and $\widetilde{F}_1(t)$ already has no repeated eigenvalues
for every $t \in [0, 1]$, then the approximating simple-spectrum path $F$ may additionally be
chosen to satisfy $F_1 = \widetilde{F}_1$. -/
theorem corollary_leng_of_noRepeated_one {k : ℕ}
    (F_tilde : C(unitInterval, unitary (CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ))))
    (hrect : CStarAlgebra.unitaryPathLength F_tilde < ⊤)
    (h1 : ∀ t : unitInterval,
      HasNoRepeatedEigenvalues
        (evalMatrix (F_tilde 1 : CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)) t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : C(unitInterval, unitary (CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ))),
      (∀ s : unitInterval,
        ‖(F s : CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)) - (F_tilde s : _)‖ < ε) ∧
      dist F F_tilde < ε ∧
      (∀ s t : unitInterval,
        HasNoRepeatedEigenvalues
          (evalMatrix (F s : CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)) t)) ∧
      CStarAlgebra.unitaryPathLength F < ⊤ ∧
      |(CStarAlgebra.unitaryPathLength F).toReal -
        (CStarAlgebra.unitaryPathLength F_tilde).toReal| < ε ∧
      F 1 = F_tilde 1 := by
  let B := CStarMatrix (Fin k) (Fin k) ℂ
  let A := CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)
  let W_fn : C(unitInterval, unitary B) := evalUnitaryPath (F_tilde 1)
  obtain ⟨η', hη'_pos, hη'_sub⟩ := (isCompact_range W_fn.continuous).exists_thickening_subset_open
    (isOpen_hasNoRepeatedEigenvalues_cstar k)
    (by
      rintro _ ⟨t, rfl⟩
      change HasNoRepeatedEigenvalues (CStarMatrix.ofMatrix.symm (W_fn t : B))
      dsimp only [W_fn]
      rw [coe_evalUnitaryPath_apply, Equiv.symm_apply_apply]
      exact h1 t)
  let η : ℝ := min η' 2
  have hη_pos : 0 < η := lt_min hη'_pos two_pos
  let ε' : ℝ := min (min (ε / (4 * Real.pi)) (η / 8)) (ε / 4)
  have hε' : 0 < ε' := lt_min (lt_min (div_pos hε (by positivity)) (by linarith)) (by linarith)
  obtain ⟨F₀, F_smooth, hF₀_cd, hF₀_eval, hF₀_close, _, hF₀_noRep, hF₀_fin, hF₀_len⟩ :=
    exists_contDiffOn_approx_leng F_tilde hrect hε'
  let Q : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
  have hfd_cont : ContinuousOn (fderivWithin ℝ F_smooth Q) Q :=
    contDiffOn_zero.mp (hF₀_cd.fderivWithin
      (UniqueDiffOn.prod uniqueDiffOn_Icc_zero_one uniqueDiffOn_Icc_zero_one) (by simp))
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hfd_cont.clm_apply continuousOn_const :
      ContinuousOn (fun x : ℝ × ℝ ↦ fderivWithin ℝ F_smooth Q x (1, 0)) Q)
  let M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by linarith [le_max_right M₀ 0]
  have hM_ge : ∀ x ∈ Q, ‖fderivWithin ℝ F_smooth Q x (1, 0)‖ ≤ M := fun x hx ↦
    (hM₀ x hx).trans (by linarith [le_max_left M₀ 0])
  have hF₀_lip : ∀ s₁ s₂ : unitInterval,
      ‖(F₀ s₁ : A) - (F₀ s₂ : A)‖ ≤ M * |(s₁ : ℝ) - (s₂ : ℝ)| := fun s₁ s₂ ↦ by
    rw [norm_le_iff_forall_evalMatrix _ (mul_nonneg hM_pos.le (abs_nonneg _))]
    intro t
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun x ↦ F_smooth (x, (t : ℝ)))
        (fderivWithin ℝ F_smooth Q (s, (t : ℝ)) (1, 0)) (Set.Icc 0 1) s := fun s hs ↦
      ((hF₀_cd.contDiffWithinAt (Set.mk_mem_prod hs t.2)).differentiableWithinAt
        (by simp)).hasFDerivWithinAt.comp_hasDerivWithinAt s
        ((hasDerivWithinAt_id s (Set.Icc 0 1)).prodMk
          (hasDerivWithinAt_const s (Set.Icc 0 1) (t : ℝ)))
        fun x hx ↦ Set.mk_mem_prod hx t.2
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
      (fun s hs ↦ hM_ge (s, (t : ℝ)) (Set.mk_mem_prod hs t.2)) s₂.2 s₁.2
    rw [evalMatrix_sub, ← CStarMatrix.of_sub_of, hF₀_eval s₁ t, hF₀_eval s₂ t]
    simpa [Real.norm_eq_abs] using hmv
  obtain ⟨δ_tilde, hδ_tilde_pos, hδ_tilde⟩ := Metric.continuousAt_iff.mp
    (continuous_subtype_val.comp F_tilde.continuous).continuousAt (ε / 2) (half_pos hε)
  let δ_s : ℝ := min (min (1 / 2) δ_tilde) (min (ε / (4 * Real.pi * M)) (η / (8 * M)))
  have hδ_s_pos : 0 < δ_s := lt_min (lt_min (by norm_num) hδ_tilde_pos)
    (lt_min (div_pos hε (by positivity)) (div_pos hη_pos (by positivity)))
  let s₀ : ℝ := 1 - δ_s
  have hs₀_gt0 : 0 < s₀ := by
    have : δ_s ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have hs₀_lt1 : s₀ < 1 := by linarith
  have hs₀_mem : s₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hs₀_gt0.le, hs₀_lt1.le⟩
  let s₀I : unitInterval := ⟨s₀, hs₀_mem⟩
  have hM_tail : M * (1 - s₀) ≤ min (ε / (4 * Real.pi)) (η / 8) := by
    rw [show 1 - s₀ = δ_s by dsimp only [s₀]; ring]
    refine le_min ?_ ?_
    · calc
        M * δ_s ≤ M * (ε / (4 * Real.pi * M)) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hM_pos.le
        _ = ε / (4 * Real.pi) := by field_simp [hM_pos.ne']
    · calc
        M * δ_s ≤ M * (η / (8 * M)) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hM_pos.le
        _ = η / 8 := by field_simp [hM_pos.ne']
  have hdiff_s₀ : ‖(F_tilde 1 : A) - (F₀ s₀I : A)‖ < min (ε / (2 * Real.pi)) (η / 4) := by
    have h1 : ‖(F_tilde 1 : A) - (F₀ 1 : A)‖ < ε' := by rw [norm_sub_rev]; exact hF₀_close 1
    have h2 : ‖(F₀ 1 : A) - (F₀ s₀I : A)‖ ≤ M * (1 - s₀) := by
      simpa [s₀I, abs_of_nonneg (sub_nonneg.mpr hs₀_lt1.le)] using hF₀_lip 1 s₀I
    have htri := norm_sub_le_norm_sub_add_norm_sub (F_tilde 1 : A) (F₀ 1 : A) (F₀ s₀I : A)
    have hε'_1 : ε' ≤ ε / (4 * Real.pi) := (min_le_left _ _).trans (min_le_left _ _)
    have hε'_2 : ε' ≤ η / 8 := (min_le_left _ _).trans (min_le_right _ _)
    have hm1 := hM_tail.trans (min_le_left _ _); have hm2 := hM_tail.trans (min_le_right _ _)
    refine lt_min ?_ (by linarith)
    have : ε / (4 * Real.pi) + ε / (4 * Real.pi) = ε / (2 * Real.pi) := by ring
    linarith
  have hdiff_s₀_lt2 : ‖(F_tilde 1 : A) - (F₀ s₀I : A)‖ < 2 :=
    hdiff_s₀.trans_le ((min_le_right _ _).trans (by linarith [min_le_right η' 2]))
  have htail_F₀_le : eVariationOn (fun s ↦ (F₀ (Set.projIcc 0 1 zero_le_one s) : A))
      (Set.Icc s₀ 1) ≤ ENNReal.ofReal (ε / 4) := by
    refine (eVariationOn_Icc_le_of_dist_le hM_pos.le (fun _ hx ↦ hx)
      fun p₁ hp₁ p₂ hp₂ hp₁₂ ↦ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · have h01_a : p₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hs₀_gt0.le.trans hp₁.1, hp₁.2⟩
      have h01_b : p₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hs₀_gt0.le.trans hp₂.1, hp₂.2⟩
      rw [dist_eq_norm, Set.projIcc_of_mem zero_le_one h01_a,
        Set.projIcc_of_mem zero_le_one h01_b]
      simpa [abs_of_nonneg (sub_nonneg.mpr hp₁₂)] using hF₀_lip ⟨p₂, h01_b⟩ ⟨p₁, h01_a⟩
    · exact (hM_tail.trans (min_le_left _ _)).trans
        (div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith [Real.two_le_pi]))
  obtain ⟨F, hF_left, hF_right_close_u1, hF_1, hF_fin, hlen_diff⟩ :=
    tailGlue_spec F₀ (F_tilde 1) hs₀_gt0 hs₀_lt1 hε hdiff_s₀ hdiff_s₀_lt2 hF₀_fin htail_F₀_le
  have hF_close_all : ∀ s : unitInterval, ‖(F s : A) - (F_tilde s : A)‖ < ε := fun s ↦ by
    rcases le_or_gt (s : ℝ) s₀ with hs | hs
    · rw [hF_left s hs]; exact (hF₀_close s).trans_le ((min_le_right _ _).trans (by linarith))
    · have h1 := (hF_right_close_u1 s hs.le).trans_le (min_le_left _ _)
      have hdist_s1 : dist s (1 : unitInterval) < δ_tilde := by
        rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_one,
          abs_of_nonpos (sub_nonpos.mpr s.2.2)]
        have : δ_s ≤ δ_tilde := (min_le_left _ _).trans (min_le_right _ _)
        linarith
      have h2 : ‖(F_tilde s : A) - (F_tilde 1 : A)‖ < ε / 2 := by
        simpa only [Function.comp_apply, dist_eq_norm] using hδ_tilde hdist_s1
      have htri := norm_sub_le_norm_sub_add_norm_sub (F s : A) (F_tilde 1 : A) (F_tilde s : A)
      rw [norm_sub_rev (F_tilde 1 : A) (F_tilde s : A)] at htri
      linarith
  have hF_noRep_all : ∀ s t : unitInterval,
      HasNoRepeatedEigenvalues (evalMatrix (F s : A) t) := fun s t ↦ by
    rcases le_or_gt (s : ℝ) s₀ with hs | hs
    · rw [hF_left s hs]; exact hF₀_noRep s t
    · let Ut : unitary B :=
        ⟨CStarMatrix.ofMatrix (evalMatrix (F s : A) t), evalMatrix_cstar_mem_unitary (F s) t⟩
      have hdist : dist Ut (W_fn t) < η' := by
        rw [Subtype.dist_eq, dist_eq_norm]
        have heq : (Ut : B) - (W_fn t : B) =
            CStarMatrix.ofMatrix (evalMatrix ((F s : A) - (F_tilde 1 : A)) t) := by
          dsimp only [Ut, W_fn]
          rw [coe_evalUnitaryPath_apply, evalMatrix_sub, ← CStarMatrix.of_sub_of]
        rw [heq]
        exact ((norm_ofMatrix_evalMatrix_le _ t).trans_lt
          ((hF_right_close_u1 s hs.le).trans_le (min_le_right _ _))).trans_le
          (by linarith [min_le_left η' 2])
      exact hη'_sub (Metric.mem_thickening_iff.mpr ⟨W_fn t, Set.mem_range_self t, hdist⟩)
  have htri := abs_sub_le (CStarAlgebra.unitaryPathLength F).toReal
    (CStarAlgebra.unitaryPathLength F₀).toReal (CStarAlgebra.unitaryPathLength F_tilde).toReal
  have hε'_ε : ε' ≤ ε / 4 := min_le_right _ _
  exact ⟨F, hF_close_all, dist_lt_of_forall_coe_sub_lt hε hF_close_all, hF_noRep_all, hF_fin,
    by linarith, hF_1⟩

end CorollaryLeng

end Papers.arxiv_1212_6809

end
