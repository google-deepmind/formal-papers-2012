module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Fagnani, Sophie M. Fosson, Chiara
   Ravazzi, "A distributed classification/estimation algorithm for sensor networks",
   arXiv:1206.3793 (v1), https://arxiv.org/abs/1206.3793. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1206_3793.Consensus

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Alternating-Input Lemma for Linear Consensus Dynamics

Formalizes the technical alternating-input consensus lemma (Lemma A.11) from
Appendix A of Fagnani, Fosson, and Ravazzi (`arXiv:1206.3793v1`), proved under standard Lean
axioms.

## Main declarations

* `scaleRatio`, `tendsto_scaleRatio_succ_div`: normalization factor
  `F^{(t)} = (∏_{k=0}^t (1 - γ^{(k)})) / γ^{(t)}` and ratio limit `F^{(s+1)} / F^{(s)} → 1`.
* `alternatingWeight`, `alternatingWeight_bounds`: nonnegative uniformly bounded spectral weight
  `a_η^{(t)}` pairing adjacent switching jumps.
* `quellodellenote_of_cutoff`, `quellodellenote`: representation of
  `(Ω (x^{(t+1)} - x^{(t)}))_{i₀}` for alternating inputs on `[τ_{2k}, τ_{2k+1})`.

## Formalization notes

* Lemma A.11 writes `b_δ^{(t)} ≤ δ γ^{(t)}` without absolute values, whereas
  the proof bounds `‖b_δ^{(t)}‖_2`, yielding the stronger two-sided bound `|b_η^{(t)}| ≤ η γ^{(t)}`
  needed in Proposition A.12.
* The proof of Lemma A.11 writes `λ_j^{t - τ_{2k} - 1}` instead of `λ_j^{t - τ_{2k}}` and omits
  `j ≥ 2` (`λ_j ≠ 1`), and Eqs. (29)–(30) write `P^t` / `F^{(t-1)}` for `P^{t - t₀}` / `F^{(t)}`.
  All formulas here use the exact algebraic indices from Eq. (21).
-/

public section

namespace Papers.arxiv_1206_3793

open Asymptotics Filter Finset Real
open scoped Matrix InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. Normalization ratio `F^{(t)}` and spectral bounds -/

/-- Normalization factor `F^{(t)} = (∏_{k=0}^t (1 - γ^{(k)})) / γ^{(t)}` from Lemma
`quellodellenote`. -/
noncomputable def scaleRatio (γ : ℕ → ℝ) (t : ℕ) : ℝ :=
  (∏ k ∈ Finset.range (t + 1), (1 - γ k)) / γ t

theorem scaleRatio_def (γ : ℕ → ℝ) (t : ℕ) :
    scaleRatio γ t = (∏ k ∈ Finset.range (t + 1), (1 - γ k)) / γ t := by rfl

theorem scaleRatio_pos {γ : ℕ → ℝ} (hγ : ∀ k, γ k ∈ Set.Ioo 0 1) (t : ℕ) :
    0 < scaleRatio γ t :=
  div_pos (Finset.prod_pos fun k _ ↦ sub_pos.mpr (hγ k).2) (hγ t).1

theorem scaleRatio_succ_div {γ : ℕ → ℝ} (hγ_ne0 : ∀ k, γ k ≠ 0) (hγ_ne1 : ∀ k, γ k ≠ 1)
    (s : ℕ) :
    scaleRatio γ (s + 1) / scaleRatio γ s = (1 - γ (s + 1)) * (γ s / γ (s + 1)) := by
  simp only [scaleRatio_def]
  rw [Finset.prod_range_succ (fun k ↦ 1 - γ k) (s + 1)]
  have hp : ∏ k ∈ Finset.range (s + 1), (1 - γ k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (hγ_ne1 k).symm
  field_simp [hγ_ne0 s, hγ_ne0 (s + 1), hp]

theorem tendsto_scaleRatio_succ_div {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) :
    Tendsto (fun s : ℕ ↦ scaleRatio γ (s + 1) / scaleRatio γ s) atTop (𝓝 1) := by
  have h1 : Tendsto (fun s : ℕ ↦ 1 - γ (s + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (hγ.tendsto_zero.comp (tendsto_add_atTop_nat 1))
  have h2 : Tendsto (fun s : ℕ ↦ γ s / γ (s + 1)) atTop (𝓝 1) := by
    simpa [inv_div] using hγ.tendsto_ratio.inv₀ one_ne_zero
  exact (by simpa using h1.mul h2 :
    Tendsto (fun s ↦ (1 - γ (s + 1)) * (γ s / γ (s + 1))) atTop (𝓝 1)).congr
    fun s ↦ (scaleRatio_succ_div (fun k ↦ (hγ.pos k).ne') (fun k ↦ (hγ.lt_one k).ne) s).symm

private lemma scaleRatio_div_mul_step {γ : ℕ → ℝ} (hγ : ∀ k, γ k ∈ Set.Ioo 0 1) {s m : ℕ}
    (hsm : s ≤ m) :
    (∏ k ∈ Finset.Ico (s + 1) (m + 1), (1 - γ k)) * γ s =
      γ m * (scaleRatio γ m / scaleRatio γ s) := by
  have hp : ∏ k ∈ Finset.range (m + 1), (1 - γ k) =
      (∏ k ∈ Finset.range (s + 1), (1 - γ k)) * ∏ k ∈ Finset.Ico (s + 1) (m + 1), (1 - γ k) := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    exact (Finset.prod_Ico_consecutive (fun k ↦ 1 - γ k) (Nat.zero_le _) (by omega)).symm
  have hprod_ne : ∏ k ∈ Finset.range (s + 1), (1 - γ k) ≠ 0 :=
    (Finset.prod_pos fun k _ ↦ sub_pos.mpr (hγ k).2).ne'
  simp only [scaleRatio_def, hp]
  field_simp [(hγ s).1.ne', (hγ m).1.ne', hprod_ne]

private lemma scaleRatio_div_le_pow {γ : ℕ → ℝ} (hγ : ∀ k, γ k ∈ Set.Ioo 0 1) {B : ℝ}
    (hB : 0 ≤ B) {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ r ∈ Finset.Ico a b, scaleRatio γ (r + 1) / scaleRatio γ r ≤ B) :
    scaleRatio γ b / scaleRatio γ a ≤ B ^ (b - a) := by
  induction b, hab using Nat.le_induction with
  | base => simp [(scaleRatio_pos hγ a).ne']
  | succ b hle ih =>
    have hprev := ih fun r hr ↦ hstep r (Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hr).1, (Finset.mem_Ico.mp hr).2.trans (Nat.lt_succ_self b)⟩)
    have hcur := hstep b (Finset.mem_Ico.mpr ⟨hle, Nat.lt_succ_self b⟩)
    have hpos : 0 < scaleRatio γ b / scaleRatio γ a :=
      div_pos (scaleRatio_pos hγ b) (scaleRatio_pos hγ a)
    have hmul := mul_le_mul hcur hprev hpos.le hB
    rw [div_mul_div_cancel₀ (scaleRatio_pos hγ b).ne'] at hmul
    rw [show b + 1 - a = (b - a) + 1 by omega, pow_succ']
    exact hmul

private lemma eigenvalues_le_secondEigenvalueAbs_of_ne_one {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPsym : P.IsSymm) {j : V}
    (hj : (Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvalues j ≠ 1) :
    |(Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvalues j| ≤ P.secondEigenvalueAbs := by
  set hH := Matrix.isHermitian_iff_isSymm.mpr hPsym
  have hmem : (hH.eigenvalues j : ℂ) ∈ spectrum ℂ (P.map Complex.ofReal) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
      show (P.map Complex.ofReal).charpoly = P.charpoly.map Complex.ofRealHom from
        Matrix.charpoly_map P Complex.ofRealHom, hH.charpoly_eq]
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.IsRoot.def, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
    exact ⟨j, by simp⟩
  simpa [Complex.norm_real, Real.norm_eq_abs] using
    Matrix.norm_le_secondEigenvalueAbs_of_mem_spectrum hmem (by exact_mod_cast hj)

private lemma sum_sq_eigenvectorBasis_filter_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPsym : P.IsSymm) (i₀ : V) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hPsym
    ∑ j ∈ Finset.univ.filter (fun j : V ↦ hH.eigenvalues j ≠ 1),
      (hH.eigenvectorBasis j i₀) ^ 2 ≤ 1 := by
  intro hH
  have hsum_all : ∑ j : V, (hH.eigenvectorBasis j i₀) ^ 2 = 1 := by
    have hparseval := hH.eigenvectorBasis.sum_sq_inner_right
      (WithLp.toLp 2 (Pi.single i₀ (1 : ℝ) : V → ℝ))
    have hnorm : ‖WithLp.toLp 2 (Pi.single i₀ (1 : ℝ) : V → ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [Pi.single_apply]
    have hinj (j : V) :
        ⟪hH.eigenvectorBasis j, WithLp.toLp 2 (Pi.single i₀ (1 : ℝ) : V → ℝ)⟫_ℝ =
          hH.eigenvectorBasis j i₀ := by
      rw [PiLp.inner_apply]; simp [Pi.single_apply]
    simp_rw [hinj] at hparseval
    exact hparseval.trans hnorm
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ ↦ sq_nonneg _).trans_eq hsum_all

/-! ### 2. Alternating-jump telescoping weight `alternatingWeight` -/

/-- Spectral alternating-jump weight `a_{k₀}^{(t)}` appearing in Lemma `quellodellenote`,
independent of `(u, v', v'', x₀)`. -/
noncomputable def alternatingWeight {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPsym : P.IsSymm) (γ : ℕ → ℝ) (τ : ℕ → ℕ) (i₀ : V)
    (k₀ t : ℕ) : ℝ :=
  let hH := Matrix.isHermitian_iff_isSymm.mpr hPsym
  ∑ j ∈ Finset.univ.filter (fun j : V ↦ hH.eigenvalues j ≠ 1),
    (hH.eigenvectorBasis j i₀) ^ 2 *
      ∑ k ∈ (Finset.range (t + 1)).filter (fun k ↦ k₀ + 1 ≤ k ∧ τ (2 * k) ≤ t),
        (hH.eigenvalues j ^ (t - τ (2 * k)) *
            (scaleRatio γ (t - 1) / scaleRatio γ (τ (2 * k) - 1)) -
          hH.eigenvalues j ^ (t - τ (2 * k - 1)) *
            (scaleRatio γ (t - 1) / scaleRatio γ (τ (2 * k - 1) - 1)))

theorem alternatingWeight_def {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (hPsym : P.IsSymm) (γ : ℕ → ℝ) (τ : ℕ → ℕ) (i₀ : V) (k₀ t : ℕ) :
    alternatingWeight hPsym γ τ i₀ k₀ t =
      let hH := Matrix.isHermitian_iff_isSymm.mpr hPsym
      ∑ j ∈ Finset.univ.filter (fun j : V ↦ hH.eigenvalues j ≠ 1),
        (hH.eigenvectorBasis j i₀) ^ 2 *
          ∑ k ∈ (Finset.range (t + 1)).filter (fun k ↦ k₀ + 1 ≤ k ∧ τ (2 * k) ≤ t),
            (hH.eigenvalues j ^ (t - τ (2 * k)) *
                (scaleRatio γ (t - 1) / scaleRatio γ (τ (2 * k) - 1)) -
              hH.eigenvalues j ^ (t - τ (2 * k - 1)) *
                (scaleRatio γ (t - 1) / scaleRatio γ (τ (2 * k - 1) - 1))) := by rfl

private lemma strictMono_le_self {τ : ℕ → ℕ} (hτ : StrictMono τ) (n : ℕ) : n ≤ τ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (hτ (Nat.lt_succ_self n)))

private lemma filter_range_eq_Ico_of_mem {τ : ℕ → ℕ} (hτ : StrictMono τ) {k₀ m t : ℕ}
    (hlo : τ (2 * m) ≤ t) (hhi : t < τ (2 * m + 1)) :
    (Finset.range (t + 1)).filter (fun k ↦ k₀ + 1 ≤ k ∧ τ (2 * k) ≤ t) =
      Finset.Ico (k₀ + 1) (m + 1) := by
  ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  refine ⟨fun ⟨_, hk1, hk2⟩ ↦ ⟨hk1, ?_⟩, fun ⟨hk1, hk2⟩ ↦ ?_⟩
  · have hlt : τ (2 * k) < τ (2 * m + 1) := hk2.trans_lt hhi
    have h2 : 2 * k < 2 * m + 1 := hτ.lt_iff_lt.mp hlt
    omega
  · have hk_le : 2 * k ≤ 2 * m := by omega
    have hτk : τ (2 * k) ≤ t := (hτ.monotone hk_le).trans hlo
    have h2k : k ≤ τ (2 * k) := (by omega : k ≤ 2 * k).trans (strictMono_le_self hτ (2 * k))
    exact ⟨Nat.lt_succ_of_le (h2k.trans hτk), hk1, hτk⟩

theorem alternatingWeight_bounds {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (hPsym : P.IsSymm)
    (hPeigs : ∀ j : V, 0 ≤ (Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvalues j)
    {γ : ℕ → ℝ} (hγ : ∀ k, γ k ∈ Set.Ioo 0 1) {τ : ℕ → ℕ} (hτ : StrictMono τ) (i₀ : V)
    {k₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hρ : P.secondEigenvalueAbs * (1 + ε₀) < 1)
    (hratio : ∀ s, τ (2 * k₀) ≤ s → scaleRatio γ (s + 1) / scaleRatio γ s ≤ 1 + ε₀)
    (t : ℕ) :
    0 ≤ alternatingWeight hPsym γ τ i₀ k₀ t ∧
      alternatingWeight hPsym γ τ i₀ k₀ t ≤ (1 - P.secondEigenvalueAbs * (1 + ε₀))⁻¹ := by
  set hH := Matrix.isHermitian_iff_isSymm.mpr hPsym
  set r : ℝ := P.secondEigenvalueAbs * (1 + ε₀)
  have hr_nn : 0 ≤ r := mul_nonneg (Matrix.secondEigenvalueAbs_nonneg P) (by linarith)
  set S_k := (Finset.range (t + 1)).filter (fun k ↦ k₀ + 1 ≤ k ∧ τ (2 * k) ≤ t)
  have hterm (j : V) (hj : hH.eigenvalues j ≠ 1) (k : ℕ) (hk : k ∈ S_k) :
      0 ≤ hH.eigenvalues j ^ (t - τ (2 * k)) *
          (scaleRatio γ (t - 1) / scaleRatio γ (τ (2 * k) - 1)) -
        hH.eigenvalues j ^ (t - τ (2 * k - 1)) *
          (scaleRatio γ (t - 1) / scaleRatio γ (τ (2 * k - 1) - 1)) ∧
      hH.eigenvalues j ^ (t - τ (2 * k)) *
          (scaleRatio γ (t - 1) / scaleRatio γ (τ (2 * k) - 1)) -
        hH.eigenvalues j ^ (t - τ (2 * k - 1)) *
          (scaleRatio γ (t - 1) / scaleRatio γ (τ (2 * k - 1) - 1)) ≤ r ^ (t - τ (2 * k)) := by
    obtain ⟨_, hk1, hkt⟩ := Finset.mem_filter.mp hk
    have h1_lt : τ (2 * k - 1) < τ (2 * k) := hτ (by omega)
    have h_lt_m1 : τ (2 * k₀) < τ (2 * k - 1) := hτ (by omega)
    have h0_le : τ (2 * k₀) ≤ τ (2 * k - 1) - 1 := by omega
    have hkm1_ge1 : 1 ≤ τ (2 * k - 1) := by omega
    have hk_ge1 : 1 ≤ τ (2 * k) := by omega
    have hlam_nn : 0 ≤ hH.eigenvalues j := hPeigs j
    have hlam_le : hH.eigenvalues j ≤ P.secondEigenvalueAbs :=
      (abs_of_nonneg hlam_nn) ▸ eigenvalues_le_secondEigenvalueAbs_of_ne_one hPsym hj
    have hF_le1 : scaleRatio γ (t - 1) / scaleRatio γ (τ (2 * k) - 1) ≤
        (1 + ε₀) ^ (t - τ (2 * k)) := by
      refine (scaleRatio_div_le_pow hγ (by linarith) (by omega) fun s hs ↦
        hratio s (h0_le.trans (by have := (Finset.mem_Ico.mp hs).1; omega))).trans_eq ?_
      rw [show (t - 1) - (τ (2 * k) - 1) = t - τ (2 * k) by omega]
    have hF_le2 : scaleRatio γ (τ (2 * k) - 1) / scaleRatio γ (τ (2 * k - 1) - 1) ≤
        (1 + ε₀) ^ (τ (2 * k) - τ (2 * k - 1)) := by
      refine (scaleRatio_div_le_pow hγ (by linarith) (by omega) fun s hs ↦
        hratio s (h0_le.trans (Finset.mem_Ico.mp hs).1)).trans_eq ?_
      rw [show (τ (2 * k) - 1) - (τ (2 * k - 1) - 1) = τ (2 * k) - τ (2 * k - 1) by omega]
    have hA_nn : 0 ≤ hH.eigenvalues j ^ (t - τ (2 * k)) *
        (scaleRatio γ (t - 1) / scaleRatio γ (τ (2 * k) - 1)) :=
      mul_nonneg (pow_nonneg hlam_nn _)
        (div_nonneg (scaleRatio_pos hγ _).le (scaleRatio_pos hγ _).le)
    have hB_nn : 0 ≤ hH.eigenvalues j ^ (t - τ (2 * k - 1)) *
        (scaleRatio γ (t - 1) / scaleRatio γ (τ (2 * k - 1) - 1)) :=
      mul_nonneg (pow_nonneg hlam_nn _)
        (div_nonneg (scaleRatio_pos hγ _).le (scaleRatio_pos hγ _).le)
    have hfactor : hH.eigenvalues j ^ (t - τ (2 * k - 1)) *
        (scaleRatio γ (t - 1) / scaleRatio γ (τ (2 * k - 1) - 1)) =
        (hH.eigenvalues j ^ (t - τ (2 * k)) *
          (scaleRatio γ (t - 1) / scaleRatio γ (τ (2 * k) - 1))) *
        (hH.eigenvalues j ^ (τ (2 * k) - τ (2 * k - 1)) *
          (scaleRatio γ (τ (2 * k) - 1) / scaleRatio γ (τ (2 * k - 1) - 1))) := by
      rw [show t - τ (2 * k - 1) = (t - τ (2 * k)) + (τ (2 * k) - τ (2 * k - 1)) by omega,
        pow_add]
      calc hH.eigenvalues j ^ (t - τ (2 * k)) * hH.eigenvalues j ^ (τ (2 * k) - τ (2 * k - 1)) *
            (scaleRatio γ (t - 1) / scaleRatio γ (τ (2 * k - 1) - 1))
        _ = (hH.eigenvalues j ^ (t - τ (2 * k)) *
              hH.eigenvalues j ^ (τ (2 * k) - τ (2 * k - 1))) *
            ((scaleRatio γ (t - 1) / scaleRatio γ (τ (2 * k) - 1)) *
              (scaleRatio γ (τ (2 * k) - 1) / scaleRatio γ (τ (2 * k - 1) - 1))) := by
            rw [div_mul_div_cancel₀ (scaleRatio_pos hγ (τ (2 * k) - 1)).ne']
        _ = _ := by ring
    have hsmall : hH.eigenvalues j ^ (τ (2 * k) - τ (2 * k - 1)) *
        (scaleRatio γ (τ (2 * k) - 1) / scaleRatio γ (τ (2 * k - 1) - 1)) ≤ 1 := by
      refine (mul_le_mul (pow_le_pow_left₀ hlam_nn hlam_le _) hF_le2
        (div_nonneg (scaleRatio_pos hγ _).le (scaleRatio_pos hγ _).le)
        (pow_nonneg (Matrix.secondEigenvalueAbs_nonneg P) _)).trans ?_
      rw [← mul_pow]
      exact pow_le_one₀ hr_nn hρ.le
    have hA_le : hH.eigenvalues j ^ (t - τ (2 * k)) *
        (scaleRatio γ (t - 1) / scaleRatio γ (τ (2 * k) - 1)) ≤ r ^ (t - τ (2 * k)) := by
      refine (mul_le_mul (pow_le_pow_left₀ hlam_nn hlam_le _) hF_le1
        (div_nonneg (scaleRatio_pos hγ _).le (scaleRatio_pos hγ _).le)
        (pow_nonneg (Matrix.secondEigenvalueAbs_nonneg P) _)).trans_eq (by rw [← mul_pow])
    rw [hfactor]
    refine ⟨sub_nonneg.mpr (mul_le_of_le_one_right hA_nn hsmall), ?_⟩
    rw [← hfactor]; linarith
  have hS_le : ∑ k ∈ S_k, r ^ (t - τ (2 * k)) ≤ (1 - r)⁻¹ := by
    let img := S_k.image (fun k ↦ t - τ (2 * k))
    have hinj : ∀ k₁ ∈ S_k, ∀ k₂ ∈ S_k, t - τ (2 * k₁) = t - τ (2 * k₂) → k₁ = k₂ := by
      intro k₁ hk₁ k₂ hk₂ heq
      have h1 := (Finset.mem_filter.mp hk₁).2.2
      have h2 := (Finset.mem_filter.mp hk₂).2.2
      have hτ_eq : τ (2 * k₁) = τ (2 * k₂) := by omega
      have h2eq : 2 * k₁ = 2 * k₂ := hτ.injective hτ_eq
      omega
    have himg_sum : ∑ k ∈ S_k, r ^ (t - τ (2 * k)) = ∑ m ∈ img, r ^ m := by
      symm; exact Finset.sum_image hinj
    have himg_sub : img ⊆ Finset.range (t + 1) := by
      intro m hm; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_range.mpr (by omega)
    have hgeom : ∑ m ∈ Finset.range (t + 1), r ^ m ≤ (1 - r)⁻¹ := by
      rw [← one_div, le_div_iff₀ (sub_pos.mpr hρ), geom_sum_mul_neg]
      exact sub_le_self 1 (pow_nonneg hr_nn _)
    rw [himg_sum]
    exact (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ pow_nonneg hr_nn _).trans
      hgeom
  rw [alternatingWeight_def]
  refine ⟨Finset.sum_nonneg fun j hj ↦ mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun k hk ↦ (hterm j (Finset.mem_filter.mp hj).2 k hk).1), ?_⟩
  have hj_le : ∑ j ∈ Finset.univ.filter (fun j : V ↦ hH.eigenvalues j ≠ 1),
      (hH.eigenvectorBasis j i₀) ^ 2 *
        ∑ k ∈ S_k, (hH.eigenvalues j ^ (t - τ (2 * k)) *
            (scaleRatio γ (t - 1) / scaleRatio γ (τ (2 * k) - 1)) -
          hH.eigenvalues j ^ (t - τ (2 * k - 1)) *
            (scaleRatio γ (t - 1) / scaleRatio γ (τ (2 * k - 1) - 1))) ≤
      ∑ j ∈ Finset.univ.filter (fun j : V ↦ hH.eigenvalues j ≠ 1),
        (hH.eigenvectorBasis j i₀) ^ 2 * (1 - r)⁻¹ := by
    refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact (Finset.sum_le_sum fun k hk ↦
      (hterm j (Finset.mem_filter.mp hj).2 k hk).2).trans hS_le
  refine hj_le.trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (sub_pos.mpr hρ).le)
    (sum_sq_eigenvectorBasis_filter_le_one hPsym i₀)

/-! ### 3. Main alternating-input lemma (Lemma A.11) -/

private lemma find_interval_of_ge {τ : ℕ → ℕ} (hτ : StrictMono τ) {s : ℕ} (hs : τ 0 ≤ s) :
    ∃ r : ℕ, τ r ≤ s ∧ s < τ (r + 1) := by
  classical
  have hex : ∃ n : ℕ, s < τ (n + 1) := ⟨s, by have := strictMono_le_self hτ (s + 1); omega⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases h : Nat.find hex with
  | zero => exact hs
  | succ k => exact Nat.le_of_not_lt (Nat.find_min hex (h ▸ Nat.lt_succ_self k))

private lemma alternating_u_norm_bound {V : Type*} [Fintype V] {τ : ℕ → ℕ}
    (hτ : StrictMono τ) (i₀ : V) (v' v'' : ℝ) {u : ℕ → V → ℝ}
    (hu_other : ∀ s ≥ τ 0, ∀ i ≠ i₀, u (s + 1) i = u s i)
    (hu_v' : ∀ k s, τ (2 * k) ≤ s → s < τ (2 * k + 1) → u s i₀ = v')
    (hu_v'' : ∀ k s, τ (2 * k + 1) ≤ s → s < τ (2 * k + 2) → u s i₀ = v'') :
    ∀ s ≥ τ 0, ‖WithLp.toLp 2 (u s)‖ ≤ max |v'| |v''| + ∑ i : V, |u (τ 0) i| := by
  classical
  intro s hs
  have hother (i : V) (hi : i ≠ i₀) : u s i = u (τ 0) i := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, hu_other (τ 0 + d) (by omega) i hi, ih (by omega)]
  have hi₀ : |u s i₀| ≤ max |v'| |v''| := by
    obtain ⟨r, hr1, hr2⟩ := find_interval_of_ge hτ hs
    rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
    · rw [hu_v' k s hr1 hr2]; exact le_max_left _ _
    · rw [hu_v'' k s hr1 hr2]; exact le_max_right _ _
  have hle_sum : ‖WithLp.toLp 2 (u s)‖ ≤ ∑ i : V, |u s i| := by
    rw [← sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ ↦ abs_nonneg _),
      EuclideanSpace.real_norm_sq_eq]
    simpa [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun i ↦ |u s i|) (fun _ _ ↦ abs_nonneg _)
  refine hle_sum.trans ?_
  calc ∑ i : V, |u s i|
      = |u s i₀| + ∑ i ∈ Finset.univ.erase i₀, |u s i| :=
        (Finset.add_sum_erase _ (fun i ↦ |u s i|) (Finset.mem_univ i₀)).symm
    _ ≤ max |v'| |v''| + ∑ i ∈ Finset.univ.erase i₀, |u (τ 0) i| := by
        refine add_le_add hi₀ (Finset.sum_le_sum fun i hi ↦ ?_)
        rw [hother i (Finset.ne_of_mem_erase hi)]
    _ ≤ max |v'| |v''| + ∑ i : V, |u (τ 0) i| :=
        add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset _ _) fun _ _ _ ↦ abs_nonneg _)

private lemma sum_alternating_jumps {τ : ℕ → ℕ} (hτ : StrictMono τ) (v' v'' : ℝ)
    {u : ℕ → ℝ} (hu_v' : ∀ k s, τ (2 * k) ≤ s → s < τ (2 * k + 1) → u s = v')
    (hu_v'' : ∀ k s, τ (2 * k + 1) ≤ s → s < τ (2 * k + 2) → u s = v'')
    (f : ℕ → ℝ) {k₀ m t : ℕ} (hkm : k₀ ≤ m) (hlo : τ (2 * m) ≤ t)
    (hhi : t < τ (2 * m + 1)) :
    ∑ s ∈ Finset.Ico (τ (2 * k₀)) t, f s * (u (s + 1) - u s) =
      (v' - v'') * ∑ k ∈ Finset.Ico (k₀ + 1) (m + 1),
        (f (τ (2 * k) - 1) - f (τ (2 * k - 1) - 1)) := by
  have hflat1 {k s : ℕ} (hs1 : τ (2 * k) ≤ s) (hs2 : s + 1 < τ (2 * k + 1)) :
      u (s + 1) - u s = 0 := by
    rw [hu_v' k s hs1 (by omega), hu_v' k (s + 1) (by omega) hs2, sub_self]
  have hflat2 {k s : ℕ} (hs1 : τ (2 * k + 1) ≤ s) (hs2 : s + 1 < τ (2 * k + 2)) :
      u (s + 1) - u s = 0 := by
    rw [hu_v'' k s hs1 (by omega), hu_v'' k (s + 1) (by omega) hs2, sub_self]
  induction m, hkm using Nat.le_induction generalizing t with
  | base =>
    rw [Finset.Ico_self, Finset.sum_empty, mul_zero]
    exact Finset.sum_eq_zero fun s hs ↦ by
      have ⟨hs1, hs2⟩ := Finset.mem_Ico.mp hs
      rw [hflat1 hs1 (lt_of_le_of_lt hs2 hhi), mul_zero]
  | succ m hle ih =>
    have hsplit : ∑ s ∈ Finset.Ico (τ (2 * k₀)) t, f s * (u (s + 1) - u s) =
        ∑ s ∈ Finset.Ico (τ (2 * k₀)) (τ (2 * m)), f s * (u (s + 1) - u s) +
        ∑ s ∈ Finset.Ico (τ (2 * m)) (τ (2 * m + 1)), f s * (u (s + 1) - u s) +
        ∑ s ∈ Finset.Ico (τ (2 * m + 1)) (τ (2 * m + 2)), f s * (u (s + 1) - u s) +
        ∑ s ∈ Finset.Ico (τ (2 * m + 2)) t, f s * (u (s + 1) - u s) := by
      have h0 : τ (2 * k₀) ≤ τ (2 * m) := hτ.monotone (by omega)
      have h1 : τ (2 * m) ≤ τ (2 * m + 1) := hτ.monotone (by omega)
      have h2 : τ (2 * m + 1) ≤ τ (2 * m + 2) := hτ.monotone (by omega)
      have h3 : τ (2 * m + 2) ≤ t := by simpa [Nat.mul_add] using hlo
      rw [← Finset.sum_Ico_consecutive _ h0 (h1.trans (h2.trans h3)),
        ← Finset.sum_Ico_consecutive _ h1 (h2.trans h3),
        ← Finset.sum_Ico_consecutive _ h2 h3]
      ring
    have hpart1 : ∑ s ∈ Finset.Ico (τ (2 * k₀)) (τ (2 * m)), f s * (u (s + 1) - u s) =
        (v' - v'') * ∑ k ∈ Finset.Ico (k₀ + 1) (m + 1),
          (f (τ (2 * k) - 1) - f (τ (2 * k - 1) - 1)) :=
      ih le_rfl (hτ (by omega))
    have hpart2 : ∑ s ∈ Finset.Ico (τ (2 * m)) (τ (2 * m + 1)), f s * (u (s + 1) - u s) =
        -(v' - v'') * f (τ (2 * m + 1) - 1) := by
      have hlt : τ (2 * m) < τ (2 * m + 1) := hτ (by omega)
      have hico : Finset.Ico (τ (2 * m + 1) - 1) (τ (2 * m + 1)) = {τ (2 * m + 1) - 1} := by
        conv_lhs => rw [show τ (2 * m + 1) = (τ (2 * m + 1) - 1) + 1 by omega]
        exact Nat.Ico_succ_singleton _
      rw [← Finset.sum_Ico_consecutive _ (by omega : τ (2 * m) ≤ τ (2 * m + 1) - 1)
          (by omega : τ (2 * m + 1) - 1 ≤ τ (2 * m + 1)),
        Finset.sum_eq_zero fun s hs ↦ by
          have ⟨hs1, hs2⟩ := Finset.mem_Ico.mp hs
          rw [hflat1 hs1 (by omega), mul_zero], zero_add, hico, Finset.sum_singleton]
      have hsub : u (τ (2 * m + 1) - 1 + 1) - u (τ (2 * m + 1) - 1) = v'' - v' := by
        rw [Nat.sub_add_cancel (by omega),
          hu_v'' m (τ (2 * m + 1)) le_rfl (hτ (by omega)),
          hu_v' m (τ (2 * m + 1) - 1) (by omega) (by omega)]
      rw [hsub]; ring
    have hpart3 : ∑ s ∈ Finset.Ico (τ (2 * m + 1)) (τ (2 * m + 2)), f s *
        (u (s + 1) - u s) = (v' - v'') * f (τ (2 * m + 2) - 1) := by
      have hlt : τ (2 * m + 1) < τ (2 * m + 2) := hτ (by omega)
      have hico : Finset.Ico (τ (2 * m + 2) - 1) (τ (2 * m + 2)) = {τ (2 * m + 2) - 1} := by
        conv_lhs => rw [show τ (2 * m + 2) = (τ (2 * m + 2) - 1) + 1 by omega]
        exact Nat.Ico_succ_singleton _
      rw [← Finset.sum_Ico_consecutive _ (by omega : τ (2 * m + 1) ≤ τ (2 * m + 2) - 1)
          (by omega : τ (2 * m + 2) - 1 ≤ τ (2 * m + 2)),
        Finset.sum_eq_zero fun s hs ↦ by
          have ⟨hs1, hs2⟩ := Finset.mem_Ico.mp hs
          rw [hflat2 hs1 (by omega), mul_zero], zero_add, hico, Finset.sum_singleton]
      have hsub : u (τ (2 * m + 2) - 1 + 1) - u (τ (2 * m + 2) - 1) = v' - v'' := by
        rw [Nat.sub_add_cancel (by omega),
          hu_v' (m + 1) (τ (2 * m + 2)) le_rfl (by simpa [Nat.mul_add] using hτ (by omega)),
          hu_v'' m (τ (2 * m + 2) - 1) (by omega) (by omega)]
      rw [hsub]; ring
    have hpart4 : ∑ s ∈ Finset.Ico (τ (2 * m + 2)) t, f s * (u (s + 1) - u s) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        have ⟨hs1, hs2⟩ := Finset.mem_Ico.mp hs
        have hlo' : τ (2 * (m + 1)) ≤ s := by simpa [Nat.mul_add] using hs1
        have hhi' : s + 1 < τ (2 * (m + 1) + 1) := lt_of_le_of_lt hs2 hhi
        rw [hflat1 hlo' hhi', mul_zero]
    rw [hsplit, hpart1, hpart2, hpart3, hpart4, add_zero,
      Finset.sum_Ico_succ_top (by omega : k₀ + 1 ≤ m + 1)]
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, show 2 * m + 2 - 1 = 2 * m + 1 by omega]; ring

private lemma linearConsensusSeq_succ_sub_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    {γ : ℕ → ℝ} (hγ : ∀ k, γ k ∈ Set.Ioo 0 1) (u : ℕ → V → ℝ) (x₀ : V → ℝ)
    {t₀ t : ℕ} (ht₀ : 1 ≤ t₀) (ht : t₀ + 1 ≤ t) :
    let x := linearConsensusSeq P γ u x₀
    Matrix.consensusProjMatrix V *ᵥ (x (t + 1) - x t) =
      (∏ s ∈ Finset.Ico t₀ t, (1 - γ s)) •
        ((1 - γ t) • (P ^ (t + 1 - t₀) *ᵥ (Matrix.consensusProjMatrix V *ᵥ x t₀)) -
          P ^ (t - t₀) *ᵥ (Matrix.consensusProjMatrix V *ᵥ x t₀)) +
      (γ t * (scaleRatio γ t / scaleRatio γ t₀)) •
        (P ^ (t - t₀) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u t₀)) +
      (γ t - γ (t - 1)) • ∑ s ∈ Finset.Ico t₀ t,
        (scaleRatio γ (t - 1) / scaleRatio γ s) •
          (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u s)) +
      γ t • ∑ s ∈ Finset.Ico t₀ t,
        (scaleRatio γ t / scaleRatio γ (s + 1) - scaleRatio γ (t - 1) / scaleRatio γ s) •
          (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u (s + 1))) +
      γ t • ∑ s ∈ Finset.Ico t₀ t,
        (scaleRatio γ (t - 1) / scaleRatio γ s) •
          (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ (u (s + 1) - u s))) := by
  intro x
  rw [Matrix.mulVec_sub,
    consensusProjMatrix_linearConsensusSeq_eq hPs hPsym γ u x₀ (by omega : t₀ ≤ t + 1),
    consensusProjMatrix_linearConsensusSeq_eq hPs hPsym γ u x₀ (by omega : t₀ ≤ t)]
  have hT1 : (∏ s ∈ Finset.Ico t₀ (t + 1), (1 - γ s)) •
      (P ^ (t + 1 - t₀) *ᵥ (Matrix.consensusProjMatrix V *ᵥ x t₀)) -
      (∏ s ∈ Finset.Ico t₀ t, (1 - γ s)) •
        (P ^ (t - t₀) *ᵥ (Matrix.consensusProjMatrix V *ᵥ x t₀)) =
      (∏ s ∈ Finset.Ico t₀ t, (1 - γ s)) •
        ((1 - γ t) • (P ^ (t + 1 - t₀) *ᵥ (Matrix.consensusProjMatrix V *ᵥ x t₀)) -
          P ^ (t - t₀) *ᵥ (Matrix.consensusProjMatrix V *ᵥ x t₀)) := by
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.prod_Ico_succ_top (by omega : t₀ ≤ t)]
    ring
  have hSum_next : ∑ s ∈ Finset.Ico t₀ (t + 1),
      ((∏ k ∈ Finset.Ico (s + 1) (t + 1), (1 - γ k)) * γ s) •
        (P ^ (t + 1 - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u s)) =
      (γ t * (scaleRatio γ t / scaleRatio γ t₀)) •
        (P ^ (t - t₀) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u t₀)) +
      γ t • ∑ s ∈ Finset.Ico t₀ t, (scaleRatio γ t / scaleRatio γ (s + 1)) •
        (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u (s + 1))) := by
    rw [← Finset.sum_Ico_consecutive _ (by omega : t₀ ≤ t₀ + 1) (by omega : t₀ + 1 ≤ t + 1),
      Nat.Ico_succ_singleton, Finset.sum_singleton, scaleRatio_div_mul_step hγ (by omega : t₀ ≤ t)]
    have hshift : ∑ s ∈ Finset.Ico (t₀ + 1) (t + 1),
        ((∏ k ∈ Finset.Ico (s + 1) (t + 1), (1 - γ k)) * γ s) •
          (P ^ (t + 1 - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u s)) =
        γ t • ∑ s ∈ Finset.Ico t₀ t, (scaleRatio γ t / scaleRatio γ (s + 1)) •
          (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u (s + 1))) := by
      rw [Finset.smul_sum, ← Finset.sum_Ico_add' (f := fun s ↦ ((∏ k ∈ Finset.Ico (s + 1)
        (t + 1), (1 - γ k)) * γ s) •
          (P ^ (t + 1 - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u s))) t₀ t 1]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_le : s + 1 ≤ t := by have := (Finset.mem_Ico.mp hs).2; omega
      rw [scaleRatio_div_mul_step hγ hs_le, smul_smul,
        show t + 1 - 1 - (s + 1) = t - 1 - s by omega]
    rw [hshift, show t + 1 - 1 - t₀ = t - t₀ by omega]
  have hSum_curr : ∑ s ∈ Finset.Ico t₀ t, ((∏ k ∈ Finset.Ico (s + 1) t, (1 - γ k)) * γ s) •
      (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u s)) =
      γ (t - 1) • ∑ s ∈ Finset.Ico t₀ t, (scaleRatio γ (t - 1) / scaleRatio γ s) •
        (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u s)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_le : s ≤ t - 1 := by have := (Finset.mem_Ico.mp hs).2; omega
    have hm1 : t - 1 + 1 = t := by omega
    rw [← hm1, scaleRatio_div_mul_step hγ hs_le, hm1, smul_smul]
  rw [show (∏ s ∈ Finset.Ico t₀ (t + 1), (1 - γ s)) •
      (P ^ (t + 1 - t₀) *ᵥ (Matrix.consensusProjMatrix V *ᵥ x t₀)) +
      ∑ s ∈ Finset.Ico t₀ (t + 1), ((∏ k ∈ Finset.Ico (s + 1) (t + 1), (1 - γ k)) * γ s) •
        (P ^ (t + 1 - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u s)) -
      ((∏ s ∈ Finset.Ico t₀ t, (1 - γ s)) •
        (P ^ (t - t₀) *ᵥ (Matrix.consensusProjMatrix V *ᵥ x t₀)) +
      ∑ s ∈ Finset.Ico t₀ t, ((∏ k ∈ Finset.Ico (s + 1) t, (1 - γ k)) * γ s) •
        (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u s))) =
      ((∏ s ∈ Finset.Ico t₀ (t + 1), (1 - γ s)) •
        (P ^ (t + 1 - t₀) *ᵥ (Matrix.consensusProjMatrix V *ᵥ x t₀)) -
        (∏ s ∈ Finset.Ico t₀ t, (1 - γ s)) •
          (P ^ (t - t₀) *ᵥ (Matrix.consensusProjMatrix V *ᵥ x t₀))) +
      (∑ s ∈ Finset.Ico t₀ (t + 1), ((∏ k ∈ Finset.Ico (s + 1) (t + 1), (1 - γ k)) * γ s) •
        (P ^ (t + 1 - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u s)) -
      ∑ s ∈ Finset.Ico t₀ t, ((∏ k ∈ Finset.Ico (s + 1) t, (1 - γ k)) * γ s) •
        (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u s))) by abel]
  rw [hT1, hSum_next, hSum_curr]
  have hDiff : γ t • ∑ s ∈ Finset.Ico t₀ t, (scaleRatio γ t / scaleRatio γ (s + 1)) •
        (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u (s + 1))) -
      γ (t - 1) • ∑ s ∈ Finset.Ico t₀ t, (scaleRatio γ (t - 1) / scaleRatio γ s) •
        (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u s)) =
      (γ t - γ (t - 1)) • ∑ s ∈ Finset.Ico t₀ t, (scaleRatio γ (t - 1) / scaleRatio γ s) •
        (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u s)) +
      γ t • ∑ s ∈ Finset.Ico t₀ t,
        (scaleRatio γ t / scaleRatio γ (s + 1) - scaleRatio γ (t - 1) / scaleRatio γ s) •
          (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u (s + 1))) +
      γ t • ∑ s ∈ Finset.Ico t₀ t,
        (scaleRatio γ (t - 1) / scaleRatio γ s) •
          (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ (u (s + 1) - u s))) := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      Matrix.mulVec_sub, ← Finset.sum_add_distrib, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  rw [sub_eq_add_neg, add_sub_assoc, hDiff]; abel

/-- **Cutoff form of Lemma `quellodellenote`**: for fixed cutoff `k₀` (which depends only on `P`,
`γ`, `τ`, an input norm bound `M`, and error tolerance `η`), the weight `alternatingWeight` is
independent of `(u, v', v'', x₀)`. -/
theorem quellodellenote_of_cutoff {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm) (hPrim : P.IsPrimitive)
    (hPeigs : ∀ j : V, 0 ≤ (Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvalues j)
    {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) {τ : ℕ → ℕ} (hτ : StrictMono τ) (i₀ : V)
    {M η : ℝ} (hM : 0 < M) (hη : 0 < η) :
    ∃ (k₀ : ℕ) (C_a : ℝ), (∀ t, 0 ≤ alternatingWeight hPsym γ τ i₀ k₀ t ∧
        alternatingWeight hPsym γ τ i₀ k₀ t ≤ C_a) ∧
      ∀ (v' v'' : ℝ) (u : ℕ → V → ℝ) (x₀ : V → ℝ),
        (∀ s ≥ τ 0, ‖WithLp.toLp 2 (u s)‖ ≤ M) →
        (∀ s ≥ τ 0, ∀ i ≠ i₀, u (s + 1) i = u s i) →
        (∀ k s, τ (2 * k) ≤ s → s < τ (2 * k + 1) → u s i₀ = v') →
        (∀ k s, τ (2 * k + 1) ≤ s → s < τ (2 * k + 2) → u s i₀ = v'') →
        ∃ tBar : ℕ, ∃ b : ℕ → ℝ, (∀ t ≥ tBar, |b t| ≤ η * γ t) ∧
          ∀ t ≥ tBar, (∃ k : ℕ, τ (2 * k) ≤ t ∧ t < τ (2 * k + 1)) →
            (Matrix.consensusProjMatrix V *ᵥ (linearConsensusSeq P γ u x₀ (t + 1) -
              linearConsensusSeq P γ u x₀ t)) i₀ =
              alternatingWeight hPsym γ τ i₀ k₀ t * γ t * (v' - v'') + b t := by
  let ρ := P.secondEigenvalueAbs
  have hρ_nn : 0 ≤ ρ := Matrix.secondEigenvalueAbs_nonneg P
  have hρ_lt : ρ < 1 := secondEigenvalueAbs_lt_one_of_mem_rowStochastic_isPrimitive hPs hPrim
  let ε₀ : ℝ := (1 - ρ) / 2
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
  let r : ℝ := ρ * (1 + ε₀)
  have hr_nn : 0 ≤ r := by dsimp [r]; positivity
  have hr_lt : r < 1 := by
    dsimp [r, ε₀]
    nlinarith [sq_nonneg (1 - ρ)]
  let δ_req : ℝ := min ε₀ (η * (1 - r) / (8 * M + 4))
  have hδ_req : 0 < δ_req := lt_min hε₀ (by positivity)
  have hratio_up := (tendsto_scaleRatio_succ_div hγ).eventually
    (Metric.ball_mem_nhds 1 hδ_req)
  have hratio_dn := ((tendsto_scaleRatio_succ_div hγ).inv₀ one_ne_zero).eventually
    (Metric.ball_mem_nhds (1⁻¹ : ℝ) hδ_req)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hratio_up.and hratio_dn)
  set k₀ : ℕ := N₀ + 1
  have hk₀_ge : max N₀ 1 ≤ τ (2 * k₀) := by
    have := strictMono_le_self hτ (2 * k₀); dsimp [k₀] at this ⊢; omega
  have hratio_bd (s : ℕ) (hs : τ (2 * k₀) ≤ s) :
      scaleRatio γ (s + 1) / scaleRatio γ s ≤ 1 + ε₀ ∧
      |scaleRatio γ (s + 1) / scaleRatio γ s - 1| ≤ δ_req ∧
      |scaleRatio γ s / scaleRatio γ (s + 1) - 1| ≤ δ_req := by
    have ⟨hup, hdn⟩ := hN₀ s ((le_max_left N₀ 1).trans (hk₀_ge.trans hs))
    rw [Real.dist_eq] at hup hdn
    have hup' : |scaleRatio γ (s + 1) / scaleRatio γ s - 1| ≤ δ_req := hup.le
    have hdn' : |scaleRatio γ s / scaleRatio γ (s + 1) - 1| ≤ δ_req := by
      simpa [inv_div] using hdn.le
    exact ⟨by linarith [(abs_le.mp hup').2, min_le_left ε₀ (η * (1 - r) / (8 * M + 4))], hup', hdn'⟩
  refine ⟨k₀, (1 - r)⁻¹, alternatingWeight_bounds hPsym hPeigs hγ.mem_Ioo hτ i₀ hε₀.le
    hr_lt (fun s hs ↦ (hratio_bd s hs).1), fun v' v'' u x₀ hu_bd hu_other hu_v' hu_v'' ↦ ?_⟩
  set t₀ : ℕ := τ (2 * k₀)
  have ht₀_ge1 : 1 ≤ t₀ := (le_max_right N₀ 1).trans hk₀_ge
  have hτ0_le : τ 0 ≤ t₀ := hτ.monotone (Nat.zero_le _)
  let x := linearConsensusSeq P γ u x₀
  let T₁ (t : ℕ) : V → ℝ := (∏ s ∈ Finset.Ico t₀ t, (1 - γ s)) •
    ((1 - γ t) • (P ^ (t + 1 - t₀) *ᵥ (Matrix.consensusProjMatrix V *ᵥ x t₀)) -
      P ^ (t - t₀) *ᵥ (Matrix.consensusProjMatrix V *ᵥ x t₀))
  let T₂a (t : ℕ) : V → ℝ :=
    (γ t * (scaleRatio γ t / scaleRatio γ t₀)) •
      (P ^ (t - t₀) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u t₀))
  let T₂b (t : ℕ) : V → ℝ := (γ t - γ (t - 1)) • ∑ s ∈ Finset.Ico t₀ t,
    (scaleRatio γ (t - 1) / scaleRatio γ s) •
      (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u s))
  let T₃ (t : ℕ) : V → ℝ := γ t • ∑ s ∈ Finset.Ico t₀ t,
    (scaleRatio γ t / scaleRatio γ (s + 1) - scaleRatio γ (t - 1) / scaleRatio γ s) •
      (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u (s + 1)))
  let b (t : ℕ) : ℝ := (T₁ t + T₂a t + T₂b t + T₃ t) i₀
  have hu_le (s : ℕ) (hs : t₀ ≤ s) : ‖WithLp.toLp 2 (Matrix.consensusProjMatrix V *ᵥ u s)‖ ≤ M :=
    (norm_toLp_consensusProjMatrix_mulVec_le (u s)).trans (hu_bd s (hτ0_le.trans hs))
  have hT₁_o : (fun t ↦ ‖WithLp.toLp 2 (T₁ t)‖) =o[atTop] γ := by
    have hdec : (fun t ↦ 2 * ρ ^ (t - t₀) *
        ‖WithLp.toLp 2 (Matrix.consensusProjMatrix V *ᵥ x t₀)‖) =o[atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) := by
      rw [isLittleO_one_iff]
      have hpow : Tendsto (fun t : ℕ ↦ ρ ^ (t - t₀)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).comp (tendsto_sub_atTop_nat t₀)
      simpa using (hpow.const_mul 2).mul_const
        ‖WithLp.toLp 2 (Matrix.consensusProjMatrix V *ᵥ x t₀)‖
    have ho := (prod_one_sub_isBigO hγ t₀).mul_isLittleO hdec
    rw [show (fun t ↦ γ t * (1 : ℝ)) = γ from funext fun t ↦ mul_one _] at ho
    refine (IsBigO.of_bound 1 ?_).trans_isLittleO ho
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have hprod_nn : 0 ≤ ∏ s ∈ Finset.Ico t₀ t, (1 - γ s) :=
      Finset.prod_nonneg fun s _ ↦ sub_nonneg.mpr (hγ.lt_one s).le
    have hp1 : ‖WithLp.toLp 2 (P ^ (t + 1 - t₀) *ᵥ (Matrix.consensusProjMatrix V *ᵥ x t₀))‖ ≤
        ρ ^ (t - t₀) * ‖WithLp.toLp 2 (Matrix.consensusProjMatrix V *ᵥ x t₀)‖ :=
      (norm_toLp_pow_mulVec_le_secondEigenvalueAbs hPs hPsym hPrim (t + 1 - t₀)
        (sum_consensusProjMatrix_mulVec _)).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hρ_nn hρ_lt.le (by omega)) (norm_nonneg _))
    have hp2 : ‖WithLp.toLp 2 (P ^ (t - t₀) *ᵥ (Matrix.consensusProjMatrix V *ᵥ x t₀))‖ ≤
        ρ ^ (t - t₀) * ‖WithLp.toLp 2 (Matrix.consensusProjMatrix V *ᵥ x t₀)‖ :=
      norm_toLp_pow_mulVec_le_secondEigenvalueAbs hPs hPsym hPrim (t - t₀)
        (sum_consensusProjMatrix_mulVec _)
    have hsum : ‖WithLp.toLp 2 ((1 - γ t) •
        (P ^ (t + 1 - t₀) *ᵥ (Matrix.consensusProjMatrix V *ᵥ x t₀)) -
        P ^ (t - t₀) *ᵥ (Matrix.consensusProjMatrix V *ᵥ x t₀))‖ ≤
        2 * ρ ^ (t - t₀) * ‖WithLp.toLp 2 (Matrix.consensusProjMatrix V *ᵥ x t₀)‖ := by
      rw [WithLp.toLp_sub, WithLp.toLp_smul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hγ.lt_one t).le)]
      have h1g : 1 - γ t ≤ 1 := sub_le_self 1 (hγ.pos t).le
      linarith [mul_le_mul_of_nonneg_left hp1 (sub_nonneg.mpr (hγ.lt_one t).le),
        mul_le_of_le_one_left (mul_nonneg (pow_nonneg hρ_nn (t - t₀))
          (norm_nonneg (WithLp.toLp 2 (Matrix.consensusProjMatrix V *ᵥ x t₀)))) h1g]
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (mul_nonneg hprod_nn
      (by positivity)), one_mul]
    dsimp only [T₁]; rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hprod_nn]
    exact mul_le_mul_of_nonneg_left hsum hprod_nn
  have hT₂a_o : (fun t ↦ ‖WithLp.toLp 2 (T₂a t)‖) =o[atTop] γ := by
    have hpow : Tendsto (fun t : ℕ ↦ r ^ (t - t₀) * M) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).comp
        (tendsto_sub_atTop_nat t₀)).mul_const M
    have ho : (fun t : ℕ ↦ γ t * (r ^ (t - t₀) * M)) =o[atTop] γ := by
      simpa using (isBigO_refl γ atTop).mul_isLittleO ((isLittleO_one_iff ℝ).mpr hpow)
    refine (IsBigO.of_bound 1 ?_).trans_isLittleO ho
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have hF_le : scaleRatio γ t / scaleRatio γ t₀ ≤ (1 + ε₀) ^ (t - t₀) :=
      scaleRatio_div_le_pow hγ.mem_Ioo (by linarith) ht fun s hs ↦
        (hratio_bd s (Finset.mem_Ico.mp hs).1).1
    have hp : ‖WithLp.toLp 2 (P ^ (t - t₀) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u t₀))‖ ≤
        ρ ^ (t - t₀) * M :=
      (norm_toLp_pow_mulVec_le_secondEigenvalueAbs hPs hPsym hPrim (t - t₀)
        (sum_consensusProjMatrix_mulVec _)).trans (mul_le_mul_of_nonneg_left (hu_le t₀ le_rfl)
        (pow_nonneg hρ_nn _))
    have hpos1 : 0 ≤ γ t * (scaleRatio γ t / scaleRatio γ t₀) :=
      mul_nonneg (hγ.pos t).le (div_nonneg (scaleRatio_pos hγ.mem_Ioo _).le
        (scaleRatio_pos hγ.mem_Ioo _).le)
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg
      (mul_nonneg (hγ.pos t).le (mul_nonneg (pow_nonneg hr_nn _) hM.le)), one_mul]
    dsimp only [T₂a]; rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hpos1]
    calc γ t * (scaleRatio γ t / scaleRatio γ t₀) *
          ‖WithLp.toLp 2 (P ^ (t - t₀) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u t₀))‖
        ≤ γ t * (1 + ε₀) ^ (t - t₀) * (ρ ^ (t - t₀) * M) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hF_le (hγ.pos t).le) hp (norm_nonneg _)
            (mul_nonneg (hγ.pos t).le (pow_nonneg (by linarith) _))
      _ = γ t * (r ^ (t - t₀) * M) := by
          rw [mul_assoc (γ t), ← mul_assoc ((1 + ε₀) ^ (t - t₀)), ← mul_pow, mul_comm (1 + ε₀) ρ]
  have hT₂b_o : (fun t ↦ ‖WithLp.toLp 2 (T₂b t)‖) =o[atTop] γ := by
    have hγ_sub : (fun t : ℕ ↦ γ t - γ (t - 1)) =o[atTop] γ := by
      have h1 : Tendsto (fun t : ℕ ↦ 1 - γ (t - 1) / γ t) atTop (𝓝 0) := by
        have hinv : Tendsto (fun t : ℕ ↦ γ (t - 1) / γ t) atTop (𝓝 1) := by
          have h1' : Tendsto ((fun x ↦ γ x / γ (x + 1)) ∘ fun a : ℕ ↦ a - 1) atTop (𝓝 1) := by
            simpa [inv_one] using
              (hγ.tendsto_ratio.inv₀ one_ne_zero).comp (tendsto_sub_atTop_nat 1)
          exact h1'.congr' ((eventually_ge_atTop 1).mono fun t ht ↦ by
            dsimp only [Function.comp_apply]
            rw [Nat.sub_add_cancel ht])
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      have hmul := (isBigO_refl γ atTop).mul_isLittleO ((isLittleO_one_iff ℝ).mpr h1)
      rw [show (fun x ↦ γ x * (1 : ℝ)) = γ from funext fun x ↦ mul_one (γ x)] at hmul
      refine hmul.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
      have := (hγ.pos t).ne'; field_simp
    refine (IsBigO.of_bound (M * (1 - r)⁻¹) ?_).trans_isLittleO hγ_sub
    filter_upwards [eventually_ge_atTop (t₀ + 1)] with t ht
    have hsum_le : ‖WithLp.toLp 2 (∑ s ∈ Finset.Ico t₀ t,
        (scaleRatio γ (t - 1) / scaleRatio γ s) •
          (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u s)))‖ ≤
        M * (1 - r)⁻¹ := by
      rw [WithLp.toLp_sum]
      refine (norm_sum_le _ _).trans ?_
      have hterm (s : ℕ) (hs : s ∈ Finset.Ico t₀ t) :
          ‖WithLp.toLp 2 ((scaleRatio γ (t - 1) / scaleRatio γ s) •
            (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u s)))‖ ≤ M * r ^ (t - 1 - s) := by
        have ⟨hs1, hs2⟩ := Finset.mem_Ico.mp hs
        have hF_le : scaleRatio γ (t - 1) / scaleRatio γ s ≤ (1 + ε₀) ^ (t - 1 - s) :=
          scaleRatio_div_le_pow hγ.mem_Ioo (by linarith) (by omega) fun q hq ↦
            (hratio_bd q (hs1.trans (Finset.mem_Ico.mp hq).1)).1
        have hp : ‖WithLp.toLp 2 (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u s))‖ ≤
            ρ ^ (t - 1 - s) * M :=
          (norm_toLp_pow_mulVec_le_secondEigenvalueAbs hPs hPsym hPrim (t - 1 - s)
            (sum_consensusProjMatrix_mulVec _)).trans (mul_le_mul_of_nonneg_left (hu_le s hs1)
            (pow_nonneg hρ_nn _))
        rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg
          (div_nonneg (scaleRatio_pos hγ.mem_Ioo _).le (scaleRatio_pos hγ.mem_Ioo _).le)]
        calc (scaleRatio γ (t - 1) / scaleRatio γ s) *
              ‖WithLp.toLp 2 (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u s))‖
            ≤ (1 + ε₀) ^ (t - 1 - s) * (ρ ^ (t - 1 - s) * M) :=
              mul_le_mul hF_le hp (norm_nonneg _) (pow_nonneg (by linarith) _)
          _ = M * r ^ (t - 1 - s) := by
              rw [← mul_assoc _ _ M, ← mul_pow, mul_comm (1 + ε₀) ρ]; ring
      have hgeom : ∑ s ∈ Finset.Ico t₀ t, r ^ (t - 1 - s) ≤ (1 - r)⁻¹ := by
        have hbij : ∑ s ∈ Finset.Ico t₀ t, r ^ (t - 1 - s) = ∑ j ∈ Finset.range (t - t₀), r ^ j :=
          Finset.sum_bij (fun s _ ↦ t - 1 - s)
            (fun s hs ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hs; omega))
            (fun s₁ hs₁ s₂ hs₂ _ ↦ by
              have := Finset.mem_Ico.mp hs₁; have := Finset.mem_Ico.mp hs₂; omega)
            (fun j hj ↦ ⟨t - 1 - j, Finset.mem_Ico.mpr ⟨by rw [Finset.mem_range] at hj; omega,
              by rw [Finset.mem_range] at hj; omega⟩, by rw [Finset.mem_range] at hj; omega⟩)
            (fun _ _ ↦ rfl)
        rw [hbij, ← one_div, le_div_iff₀ (sub_pos.mpr hr_lt), geom_sum_mul_neg]
        exact sub_le_self 1 (pow_nonneg hr_nn _)
      exact (Finset.sum_le_sum hterm).trans
        (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hgeom hM.le)
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
    dsimp only [T₂b]; rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, mul_comm (M * (1 - r)⁻¹)]
    exact mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
  have hT₃_bd (t : ℕ) (ht : t₀ + 1 ≤ t) : ‖WithLp.toLp 2 (T₃ t)‖ ≤ (η / 2) * γ t := by
    dsimp only [T₃]; rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (hγ.pos t).le,
      WithLp.toLp_sum]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hγ.pos t).le).trans ?_
    have hterm (s : ℕ) (hs : s ∈ Finset.Ico t₀ t) :
        ‖WithLp.toLp 2 ((scaleRatio γ t / scaleRatio γ (s + 1) -
          scaleRatio γ (t - 1) / scaleRatio γ s) •
            (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u (s + 1))))‖ ≤
        (η * (1 - r) / 2) * r ^ (t - 1 - s) := by
      have ⟨hs1, hs2⟩ := Finset.mem_Ico.mp hs
      have hF_le : scaleRatio γ (t - 1) / scaleRatio γ s ≤ (1 + ε₀) ^ (t - 1 - s) :=
        scaleRatio_div_le_pow hγ.mem_Ioo (by linarith) (by omega) fun q hq ↦
          (hratio_bd q (hs1.trans (Finset.mem_Ico.mp hq).1)).1
      have hdiff_F :
          |scaleRatio γ t / scaleRatio γ (s + 1) - scaleRatio γ (t - 1) / scaleRatio γ s| ≤
          (scaleRatio γ (t - 1) / scaleRatio γ s) * (δ_req * (1 + δ_req) + δ_req) := by
        have hEq : scaleRatio γ t / scaleRatio γ (s + 1) - scaleRatio γ (t - 1) / scaleRatio γ s =
            (scaleRatio γ (t - 1) / scaleRatio γ s) *
              ((scaleRatio γ t / scaleRatio γ (t - 1)) *
                (scaleRatio γ s / scaleRatio γ (s + 1)) - 1) := by
          field_simp [(scaleRatio_pos hγ.mem_Ioo s).ne', (scaleRatio_pos hγ.mem_Ioo (s + 1)).ne',
            (scaleRatio_pos hγ.mem_Ioo (t - 1)).ne']
        have ht1 := (hratio_bd (t - 1) (by omega)).2.1
        rw [show t - 1 + 1 = t by omega] at ht1
        have hs1' := (hratio_bd s hs1).2.2
        have hbd1 : |scaleRatio γ s / scaleRatio γ (s + 1)| ≤ 1 + δ_req := by
          have habs : |scaleRatio γ s / scaleRatio γ (s + 1)| - 1 ≤ δ_req := by
            simpa using (abs_sub_abs_le_abs_sub (scaleRatio γ s / scaleRatio γ (s + 1)) 1).trans
              hs1'
          linarith
        have htri : |(scaleRatio γ t / scaleRatio γ (t - 1)) *
            (scaleRatio γ s / scaleRatio γ (s + 1)) - 1| ≤ δ_req * (1 + δ_req) + δ_req := by
          rw [show (scaleRatio γ t / scaleRatio γ (t - 1)) *
                (scaleRatio γ s / scaleRatio γ (s + 1)) - 1 =
              (scaleRatio γ t / scaleRatio γ (t - 1) - 1) *
                (scaleRatio γ s / scaleRatio γ (s + 1)) +
              (scaleRatio γ s / scaleRatio γ (s + 1) - 1) by ring]
          have hm : |(scaleRatio γ t / scaleRatio γ (t - 1) - 1) *
              (scaleRatio γ s / scaleRatio γ (s + 1))| ≤ δ_req * (1 + δ_req) := by
            rw [abs_mul]; exact mul_le_mul ht1 hbd1 (abs_nonneg _) hδ_req.le
          exact (abs_add_le _ _).trans (add_le_add hm hs1')
        rw [hEq, abs_mul, abs_of_nonneg (div_nonneg (scaleRatio_pos hγ.mem_Ioo _).le
          (scaleRatio_pos hγ.mem_Ioo _).le)]
        exact mul_le_mul_of_nonneg_left htri (div_nonneg (scaleRatio_pos hγ.mem_Ioo _).le
          (scaleRatio_pos hγ.mem_Ioo _).le)
      have hδ_bound : δ_req * (1 + δ_req) + δ_req ≤ η * (1 - r) / (2 * M) := by
        have h1 : δ_req ≤ 1 := (min_le_left _ _).trans (by dsimp [ε₀]; linarith)
        have h2 : δ_req ≤ η * (1 - r) / (8 * M + 4) := min_le_right _ _
        have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
        have h3 : δ_req * (1 + δ_req) + δ_req ≤ 3 * δ_req := by nlinarith [hδ_req]
        refine h3.trans ?_
        have h38 : (3 : ℝ) * (8 * M + 4)⁻¹ ≤ (2 * M)⁻¹ := by
          rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
            le_div_iff₀ (by positivity)]
          linarith
        calc 3 * δ_req ≤ 3 * (η * (1 - r) / (8 * M + 4)) := by gcongr
          _ = (η * (1 - r)) * (3 * (8 * M + 4)⁻¹) := by ring
          _ ≤ (η * (1 - r)) * (2 * M)⁻¹ := by gcongr
          _ = η * (1 - r) / (2 * M) := by ring
      have hp : ‖WithLp.toLp 2 (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u (s + 1)))‖ ≤
          ρ ^ (t - 1 - s) * M :=
        (norm_toLp_pow_mulVec_le_secondEigenvalueAbs hPs hPsym hPrim (t - 1 - s)
          (sum_consensusProjMatrix_mulVec _)).trans (mul_le_mul_of_nonneg_left (hu_le (s + 1)
          (by omega)) (pow_nonneg hρ_nn _))
      rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
      calc |scaleRatio γ t / scaleRatio γ (s + 1) - scaleRatio γ (t - 1) / scaleRatio γ s| *
            ‖WithLp.toLp 2 (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u (s + 1)))‖
          ≤ ((1 + ε₀) ^ (t - 1 - s) * (η * (1 - r) / (2 * M))) * (ρ ^ (t - 1 - s) * M) := by
            refine mul_le_mul (hdiff_F.trans (mul_le_mul hF_le hδ_bound (by positivity)
              (pow_nonneg (by linarith) _))) hp (norm_nonneg _) (by positivity)
        _ = (η * (1 - r) / 2) * r ^ (t - 1 - s) := by
            rw [mul_assoc _ (η * (1 - r) / (2 * M)), mul_comm (η * (1 - r) / (2 * M)),
              ← mul_assoc _ _ (η * (1 - r) / (2 * M)), ← mul_assoc ((1 + ε₀) ^ (t - 1 - s)),
              ← mul_pow, mul_comm (1 + ε₀) ρ]
            change r ^ (t - 1 - s) * M * (η * (1 - r) / (2 * M)) =
              (η * (1 - r) / 2) * r ^ (t - 1 - s)
            field_simp [hM.ne']
    have hgeom : ∑ s ∈ Finset.Ico t₀ t, r ^ (t - 1 - s) ≤ (1 - r)⁻¹ := by
      have hbij : ∑ s ∈ Finset.Ico t₀ t, r ^ (t - 1 - s) = ∑ j ∈ Finset.range (t - t₀), r ^ j :=
        Finset.sum_bij (fun s _ ↦ t - 1 - s)
          (fun s hs ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hs; omega))
          (fun s₁ hs₁ s₂ hs₂ _ ↦ by
            have := Finset.mem_Ico.mp hs₁; have := Finset.mem_Ico.mp hs₂; omega)
          (fun j hj ↦ ⟨t - 1 - j, Finset.mem_Ico.mpr ⟨by rw [Finset.mem_range] at hj; omega,
            by rw [Finset.mem_range] at hj; omega⟩, by rw [Finset.mem_range] at hj; omega⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, ← one_div, le_div_iff₀ (sub_pos.mpr hr_lt), geom_sum_mul_neg]
      exact sub_le_self 1 (pow_nonneg hr_nn _)
    have hsum_bd : ∑ s ∈ Finset.Ico t₀ t, ‖WithLp.toLp 2 ((scaleRatio γ t / scaleRatio γ (s + 1) -
        scaleRatio γ (t - 1) / scaleRatio γ s) •
          (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u (s + 1))))‖ ≤
        η / 2 := by
      calc _ ≤ ∑ s ∈ Finset.Ico t₀ t, (η * (1 - r) / 2) * r ^ (t - 1 - s) := Finset.sum_le_sum hterm
        _ = (η * (1 - r) / 2) * ∑ s ∈ Finset.Ico t₀ t, r ^ (t - 1 - s) := (Finset.mul_sum ..).symm
        _ ≤ (η * (1 - r) / 2) * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = η / 2 := by field_simp [(sub_pos.mpr hr_lt).ne']
    calc γ t * _ ≤ γ t * (η / 2) := mul_le_mul_of_nonneg_left hsum_bd (hγ.pos t).le
      _ = (η / 2) * γ t := mul_comm _ _
  have ho_tot : (fun t ↦ ‖WithLp.toLp 2 (T₁ t + T₂a t + T₂b t)‖) =o[atTop] γ := by
    have htri : ∀ t, ‖WithLp.toLp 2 (T₁ t + T₂a t + T₂b t)‖ ≤
        ‖WithLp.toLp 2 (T₁ t)‖ + ‖WithLp.toLp 2 (T₂a t)‖ + ‖WithLp.toLp 2 (T₂b t)‖ := fun t ↦ by
      rw [WithLp.toLp_add, WithLp.toLp_add]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    exact (IsBigO.of_norm_le fun t ↦ (Real.norm_of_nonneg (norm_nonneg _)).trans_le
      (htri t)).trans_isLittleO ((hT₁_o.add hT₂a_o).add hT₂b_o)
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp (ho_tot.bound (half_pos hη))
  refine ⟨max t₁ (t₀ + 1), b, fun t ht ↦ ?_, fun t ht ⟨m, hmlo, hmhi⟩ ↦ ?_⟩
  · have ht1 : ‖WithLp.toLp 2 (T₁ t + T₂a t + T₂b t)‖ ≤ (η / 2) * γ t := by
      have h := ht₁ t ((le_max_left _ _).trans ht)
      rwa [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (hγ.pos t).le] at h
    have ht3 : ‖WithLp.toLp 2 (T₃ t)‖ ≤ (η / 2) * γ t := hT₃_bd t ((le_max_right _ _).trans ht)
    dsimp only [b]; rw [show T₁ t + T₂a t + T₂b t + T₃ t = (T₁ t + T₂a t + T₂b t) + T₃ t by rfl]
    refine (abs_apply_le_norm_toLp _ i₀).trans ?_
    rw [WithLp.toLp_add]; exact (norm_add_le _ _).trans (by linarith)
  · have ht_ge : t₀ + 1 ≤ t := (le_max_right _ _).trans ht
    have hdec := congrFun (linearConsensusSeq_succ_sub_decomp hPs hPsym hγ.mem_Ioo u x₀ ht₀_ge1
      ht_ge) i₀
    have hterm4 : (γ t • ∑ s ∈ Finset.Ico t₀ t, (scaleRatio γ (t - 1) / scaleRatio γ s) •
        (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ (u (s + 1) - u s)))) i₀ =
        alternatingWeight hPsym γ τ i₀ k₀ t * γ t * (v' - v'') := by
      have hkm : k₀ ≤ m := by
        have hlt : τ (2 * k₀) < τ (2 * m + 1) := (by omega : τ (2 * k₀) ≤ t).trans_lt hmhi
        have h2 : 2 * k₀ < 2 * m + 1 := hτ.lt_iff_lt.mp hlt
        omega
      have hu_single (s : ℕ) (hs : s ∈ Finset.Ico t₀ t) :
          u (s + 1) - u s = Pi.single i₀ (u (s + 1) i₀ - u s i₀) := by
        ext i; by_cases hi : i = i₀
        · subst hi; simp
        · have hs0 : τ 0 ≤ s := hτ0_le.trans (Finset.mem_Ico.mp hs).1
          simp [hi, hu_other s hs0 i hi]
      have hspec (s : ℕ) (hs : s ∈ Finset.Ico t₀ t) :
          (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ (u (s + 1) - u s))) i₀ =
            (u (s + 1) i₀ - u s i₀) * ∑ j ∈ Finset.univ.filter (fun j : V ↦
              (Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvalues j ≠ 1),
              (Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvalues j ^ (t - 1 - s) *
                ((Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvectorBasis j i₀) ^ 2 := by
        rw [hu_single s hs, pow_mulVec_consensusProjMatrix_piSingle_apply hPs hPsym hPrim]
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      rw [Finset.sum_congr rfl fun s hs ↦ by rw [hspec s hs]]
      simp_rw [Finset.mul_sum, show ∀ (s : ℕ) (j : V), (scaleRatio γ (t - 1) / scaleRatio γ s) *
        ((u (s + 1) i₀ - u s i₀) * ((Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvalues j ^
          (t - 1 - s) * ((Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvectorBasis j i₀) ^ 2)) =
        ((Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvectorBasis j i₀) ^ 2 *
          (((scaleRatio γ (t - 1) / scaleRatio γ s) *
            (Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvalues j ^ (t - 1 - s)) *
            (u (s + 1) i₀ - u s i₀)) from fun _ _ ↦ by ring]
      rw [Finset.sum_comm]
      have hinner (j : V) : ∑ s ∈ Finset.Ico t₀ t,
          ((Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvectorBasis j i₀) ^ 2 *
            (((scaleRatio γ (t - 1) / scaleRatio γ s) *
              (Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvalues j ^ (t - 1 - s)) *
              (u (s + 1) i₀ - u s i₀)) =
          ((Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvectorBasis j i₀) ^ 2 *
            ((v' - v'') * ∑ k ∈ Finset.Ico (k₀ + 1) (m + 1),
              ((Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvalues j ^ (t - τ (2 * k)) *
                  (scaleRatio γ (t - 1) / scaleRatio γ (τ (2 * k) - 1)) -
                (Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvalues j ^ (t - τ (2 * k - 1)) *
                  (scaleRatio γ (t - 1) / scaleRatio γ (τ (2 * k - 1) - 1)))) := by
        rw [← Finset.mul_sum]
        congr 1
        have hsum := sum_alternating_jumps hτ v' v'' (u := fun s ↦ u s i₀) hu_v' hu_v''
          (fun s ↦ (scaleRatio γ (t - 1) / scaleRatio γ s) *
            (Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvalues j ^ (t - 1 - s))
          hkm hmlo hmhi
        refine hsum.trans (congrArg _ (Finset.sum_congr rfl fun k hk ↦ ?_))
        have ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
        have h1 : 1 ≤ τ (2 * k) :=
          Nat.succ_le_of_lt (by have := strictMono_le_self hτ (2 * k); omega)
        have h2 : 1 ≤ τ (2 * k - 1) := Nat.succ_le_of_lt
          (by have := strictMono_le_self hτ (2 * k - 1); omega)
        have h3 : τ (2 * k) ≤ t := (hτ.monotone (by omega : 2 * k ≤ 2 * m)).trans hmlo
        have h4 : τ (2 * k - 1) ≤ t := (hτ (by omega : 2 * k - 1 < 2 * k)).le.trans h3
        rw [show t - 1 - (τ (2 * k) - 1) = t - τ (2 * k) by omega,
          show t - 1 - (τ (2 * k - 1) - 1) = t - τ (2 * k - 1) by omega]
        ring
      rw [Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum ..).symm, ← Finset.mul_sum,
        Finset.sum_congr rfl fun j _ ↦ hinner j]
      simp_rw [mul_left_comm _ (v' - v''), ← Finset.mul_sum]
      rw [alternatingWeight_def, filter_range_eq_Ico_of_mem hτ hmlo hmhi]; ring
    rw [hdec]; dsimp only [b]
    simp only [Pi.add_apply]
    linarith [hterm4]

/-- **Lemma `quellodellenote`**: alternating input representation along
`I' = ⋃ k, [τ_{2k}, τ_{2k+1})` with `0 ≤ a t` and `|b t| ≤ η * γ t`. -/
theorem quellodellenote {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm) (hPrim : P.IsPrimitive)
    (hPeigs : ∀ j : V, 0 ≤ (Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvalues j)
    {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) {τ : ℕ → ℕ} (hτ : StrictMono τ) (i₀ : V)
    (v' v'' : ℝ) {u : ℕ → V → ℝ}
    (hu_other : ∀ s ≥ τ 0, ∀ i ≠ i₀, u (s + 1) i = u s i)
    (hu_v' : ∀ k s, τ (2 * k) ≤ s → s < τ (2 * k + 1) → u s i₀ = v')
    (hu_v'' : ∀ k s, τ (2 * k + 1) ≤ s → s < τ (2 * k + 2) → u s i₀ = v'')
    (x₀ : V → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (tBar : ℕ) (a b : ℕ → ℝ), (∀ t, 0 ≤ a t) ∧ (∀ t ≥ tBar, |b t| ≤ η * γ t) ∧
      ∀ t ≥ tBar, (∃ k : ℕ, τ (2 * k) ≤ t ∧ t < τ (2 * k + 1)) →
        (Matrix.consensusProjMatrix V *ᵥ
          (linearConsensusSeq P γ u x₀ (t + 1) - linearConsensusSeq P γ u x₀ t)) i₀ =
          a t * γ t * (v' - v'') + b t := by
  let M : ℝ := max |v'| |v''| + ∑ i : V, |u (τ 0) i| + 1
  obtain ⟨k₀, _, ha_bd, hmain⟩ := quellodellenote_of_cutoff hPs hPsym hPrim hPeigs hγ hτ i₀
    (by positivity : 0 < M) hη
  obtain ⟨tBar, b, hb_bd, heq⟩ := hmain v' v'' u x₀
    (fun s hs ↦ (alternating_u_norm_bound hτ i₀ v' v'' hu_other hu_v' hu_v'' s hs).trans
      (by dsimp [M]; linarith)) hu_other hu_v' hu_v''
  exact ⟨tBar, alternatingWeight hPsym γ τ i₀ k₀, b, fun t ↦ (ha_bd t).1, hb_bd, heq⟩

end Papers.arxiv_1206_3793
