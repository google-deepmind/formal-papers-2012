module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingfei Pan, Kun Wang, "About the bound of
   the C* exponential length", arXiv:1212.6809, https://arxiv.org/abs/1212.6809. Public domain
   dedication under CC-PDDC (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.ExponentialLength
public import PaperLib.Analysis.CStarAlgebra.UnitaryComponent
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_1212_6809.Defs

import PaperLib.Topology.Constructions.Sym.Invariants
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_1212_6809.CircleLength
import Papers.arxiv_1212_6809.EigenvalueLifting
import Papers.arxiv_1212_6809.PathApproximation
import Papers.arxiv_1212_6809.SimpleInductiveLimit
import Papers.arxiv_1212_6809.SpectralVariation
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Topology.Sym.Basic

/-!
# Matrix Counterexample to the $\pi$ Bound on Exponential Length (`Example Ex1` and Theorem 3.11)

Formalizes Example `\label{Ex1}` and Theorem 3.11 of Qingfei Pan and Kun Wang,
*About the bound of the $C^*$ exponential length* (`arXiv:1212.6809`), establishing the sharp
exponential-length lower bound $\mathrm{cel}(u) \ge 2\pi \cdot \frac{9}{10} > \pi$ for the
$10 \times 10$ matrix unitary $u \in U(M_{10}(C([0,1], \mathbb{C})))$ having pointwise
determinant $1$ and lying in the identity path component.

## Main declarations

- `theorem_3_11` (and alias `expLength_ex1Unitary_ge`): proves
  $2\pi \cdot \frac{9}{10} \le \mathrm{cel}(u)$ for `u = ex1Unitary`.
- `pi_lt_expLength_ex1Unitary`: deduces $\pi < \mathrm{cel}(u)$, answering Phillips's question
  in the negative.
- `example_ex1_summary`: bundles `detMap_ex1Unitary`, `ex1Unitary_mem_pathComponentOne`,
  `ex1Unitary_mem_unitaryCommutatorClosure`, and `theorem_3_11`.

## Source correspondence

`main.tex` (`arXiv:1212.6809`, lines 66--68, 95--98, 380--405):
- Section 3, Example `\label{Ex1}` (lines 380--391): `example_ex1_summary`.
- Section 3, Theorem 3.11 (lines 393--405): `theorem_3_11`, `expLength_ex1Unitary_ge`.
- Abstract and Introduction (lines 66--68, 95--98): `pi_lt_expLength_ex1Unitary`.
-/

public section
noncomputable section

open Filter Metric
open scoped CStarAlgebra ComplexOrder Topology unitInterval

namespace Papers.arxiv_1212_6809

/-! ### Section 1: Eigenvalues of `ex1Unitary` and Circle-Arc Separation Bounds -/

section Ex1Eigenvalues

private def ex1Eig0 (t : unitInterval) : Circle :=
  Circle.exp (-2 * Real.pi * (9 / 10 : ℝ) * (t : ℝ))

private def ex1Eig1 (t : unitInterval) : Circle :=
  Circle.exp (2 * Real.pi * (1 / 10 : ℝ) * (t : ℝ))

private lemma coe_ex1Eig0 (t : unitInterval) :
    (ex1Eig0 t : ℂ) =
      (expLinearUnitary (-2 * Real.pi * (9 / 10 : ℝ)) : C(unitInterval, ℂ)) t := by
  rw [coe_expLinearUnitary_eq_circleExp]
  rfl

private lemma coe_ex1Eig1 (t : unitInterval) :
    (ex1Eig1 t : ℂ) =
      (expLinearUnitary (2 * Real.pi * (1 / 10 : ℝ)) : C(unitInterval, ℂ)) t := by
  rw [coe_expLinearUnitary_eq_circleExp]
  rfl

private lemma continuous_ex1Eig0 : Continuous ex1Eig0 :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)

private lemma evalMatrix_ex1Unitary_eq (t : unitInterval) :
    evalMatrix (ex1Unitary : CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ)) t =
      1 * Matrix.diagonal (fun i : Fin 10 ↦
        ((if i.val = 0 then ex1Eig0 t else ex1Eig1 t : Circle) : ℂ)) * star 1 := by
  rw [Matrix.one_mul, star_one, Matrix.mul_one]
  ext i j
  rw [evalMatrix_apply, ex1Unitary_def, diagAffineUnitary_apply]
  by_cases hij : i = j
  · subst hij
    by_cases h0 : i.val = 0
    · simp only [Matrix.diagonal_apply_eq, h0, ↓reduceIte, expLinearUnitary_apply,
        ex1Eig0, Circle.coe_exp]
      congr 1
      push_cast
      ring
    · simp only [Matrix.diagonal_apply_eq, h0, ↓reduceIte, expLinearUnitary_apply,
        ex1Eig1, Circle.coe_exp]
      congr 1
      push_cast
      ring
  · simp [hij]

private lemma unitarySpectrumSym_evalMatrix_ex1Unitary (t : unitInterval) :
    unitarySpectrumSym 10
        ⟨evalMatrix (ex1Unitary : CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ)) t,
          evalMatrix_mem_unitaryGroup ex1Unitary t⟩ =
      Sym.ofFn (fun i : Fin 10 ↦ if i.val = 0 then ex1Eig0 t else ex1Eig1 t) :=
  unitarySpectrumSym_eq_of_eq_mul_diagonal_mul_star (Submonoid.one_mem _)
    (evalMatrix_ex1Unitary_eq t)

private lemma circleExp_sub_norm_eq (a b : ℝ) :
    ‖(Circle.exp a : ℂ) - (Circle.exp b : ℂ)‖ = 2 * |Real.sin ((a - b) / 2)| := by
  have hnorm : ‖(Circle.exp a : ℂ) - (Circle.exp b : ℂ)‖ =
      ‖(Circle.exp (a - b) : ℂ) - 1‖ := by
    have hmul : (Circle.exp (a - b) : ℂ) * (Circle.exp b : ℂ) = (Circle.exp a : ℂ) := by
      rw [← Circle.coe_mul, ← Circle.exp_add, sub_add_cancel]
    calc
      ‖(Circle.exp a : ℂ) - (Circle.exp b : ℂ)‖
        = ‖((Circle.exp (a - b) : ℂ) - 1) * (Circle.exp b : ℂ)‖ := by
            rw [sub_mul, one_mul, hmul]
      _ = ‖(Circle.exp (a - b) : ℂ) - 1‖ * ‖(Circle.exp b : ℂ)‖ := norm_mul _ _
      _ = ‖(Circle.exp (a - b) : ℂ) - 1‖ := by rw [Circle.norm_coe, mul_one]
  rw [hnorm]
  set θ : ℝ := a - b
  have hsq : ‖(Circle.exp θ : ℂ) - 1‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    have hre : ((Circle.exp θ : ℂ) - 1).re = Real.cos θ - 1 := by
      rw [Complex.sub_re, Complex.one_re, Circle.coe_exp, Complex.exp_mul_I, Complex.add_re,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.mul_I_re,
        Complex.ofReal_im, neg_zero, add_zero]
    have him : ((Circle.exp θ : ℂ) - 1).im = Real.sin θ := by
      rw [Complex.sub_im, Complex.one_im, sub_zero, Circle.coe_exp, Complex.exp_mul_I,
        Complex.add_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_im,
        Complex.mul_I_im, Complex.ofReal_re, zero_add]
    have hnsq : ‖(Circle.exp θ : ℂ) - 1‖ ^ 2 =
        ((Circle.exp θ : ℂ) - 1).re ^ 2 + ((Circle.exp θ : ℂ) - 1).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    rw [hnsq, hre, him]
    have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h1 := Real.cos_two_mul' (θ / 2)
      have h2 := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h1
      linarith only [h1, h2]
    have htrig : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = 2 * (1 - Real.cos θ) := by
      linarith only [Real.sin_sq_add_cos_sq θ]
    rw [htrig, hcos2, mul_pow, sq_abs]
    ring
  nlinarith only [hsq, norm_nonneg ((Circle.exp θ : ℂ) - 1), abs_nonneg (Real.sin (θ / 2))]

private lemma norm_ex1Eig1_sub_ex1Eig0 (t : unitInterval) :
    ‖(ex1Eig1 t : ℂ) - (ex1Eig0 t : ℂ)‖ = 2 * Real.sin (Real.pi * (t : ℝ)) := by
  rw [ex1Eig1, ex1Eig0, circleExp_sub_norm_eq]
  have harg :
      (2 * Real.pi * (1 / 10 : ℝ) * (t : ℝ) - (-2 * Real.pi * (9 / 10 : ℝ) * (t : ℝ))) / 2 =
        Real.pi * (t : ℝ) := by
    ring
  have hsin_nn : 0 ≤ Real.sin (Real.pi * (t : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1)
      (mul_le_of_le_one_right Real.pi_pos.le t.2.2)
  rw [harg, abs_of_nonneg hsin_nn]

private lemma four_mul_lt_norm_ex1Eig1_sub_ex1Eig0 {ε : ℝ} (_hε : 0 < ε) {t : unitInterval}
    (ht_lo : ε < (t : ℝ)) (ht_hi : (t : ℝ) < 1 - ε) :
    4 * ε < ‖(ex1Eig1 t : ℂ) - (ex1Eig0 t : ℂ)‖ := by
  rw [norm_ex1Eig1_sub_ex1Eig0]
  rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
  · have hsin := Real.mul_le_sin (mul_nonneg Real.pi_pos.le t.2.1)
      (by nlinarith only [ht, Real.pi_pos])
    have hmul : (2 / Real.pi) * (Real.pi * (t : ℝ)) = 2 * (t : ℝ) := by
      field_simp [Real.pi_pos.ne']
    linarith only [hsin, hmul, ht_lo]
  · have hsin_eq : Real.sin (Real.pi * (t : ℝ)) = Real.sin (Real.pi * (1 - (t : ℝ))) := by
      rw [← Real.sin_pi_sub]
      congr 1
      ring
    have hsin := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr t.2.2))
      (by nlinarith only [ht, Real.pi_pos])
    have hmul : (2 / Real.pi) * (Real.pi * (1 - (t : ℝ))) = 2 * (1 - (t : ℝ)) := by
      field_simp [Real.pi_pos.ne']
    linarith only [hsin_eq, hsin, hmul, ht_hi]

private lemma norm_ex1Eig1_sub_ex1Eig0_le {ε : ℝ} (_hε : 0 < ε) {t : unitInterval}
    (ht : (t : ℝ) ≤ ε ∨ 1 - ε ≤ (t : ℝ)) :
    ‖(ex1Eig1 t : ℂ) - (ex1Eig0 t : ℂ)‖ ≤ 2 * Real.pi * ε := by
  rw [norm_ex1Eig1_sub_ex1Eig0]
  rcases ht with ht | ht
  · have hsin := Real.sin_le (mul_nonneg Real.pi_pos.le t.2.1)
    have hpi : Real.pi * (t : ℝ) ≤ Real.pi * ε := mul_le_mul_of_nonneg_left ht Real.pi_pos.le
    linarith only [hsin, hpi]
  · have hsin_eq : Real.sin (Real.pi * (t : ℝ)) = Real.sin (Real.pi * (1 - (t : ℝ))) := by
      rw [← Real.sin_pi_sub]
      congr 1
      ring
    have hsin := Real.sin_le (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr t.2.2))
    have hpi : Real.pi * (1 - (t : ℝ)) ≤ Real.pi * ε :=
      mul_le_mul_of_nonneg_left (by linarith only [ht]) Real.pi_pos.le
    linarith only [hsin_eq, hsin, hpi]

end Ex1Eigenvalues

/-! ### Section 2: Endpoint Matching and Path-Length Lower Bound -/

section PathLowerBound

private lemma norm_sub_one_at_zero_le
    (F : C(unitInterval, unitary (CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ))))
    (f : Fin 10 → C(unitInterval × unitInterval, Circle))
    (hf_spec : ∀ s t : unitInterval,
      unitarySpectrumSym 10
          ⟨evalMatrix (F s : CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ)) t,
            evalMatrix_mem_unitaryGroup (F s) t⟩ =
        Sym.ofFn fun j ↦ f j (s, t))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hF0 : ‖(F 0 : CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ)) - 1‖ < δ) :
    ∀ j : Fin 10,
      ‖(circleHomotopyToUnitaryPath (f j) 0 : C(unitInterval, ℂ)) - 1‖ ≤ δ := by
  intro j
  rw [ContinuousMap.norm_le _ hδ]
  intro t
  simp only [ContinuousMap.sub_apply, coe_circleHomotopyToUnitaryPath_apply,
    ContinuousMap.one_apply]
  let U₀ : Matrix.unitaryGroup (Fin 10) ℂ :=
    ⟨evalMatrix (F 0 : CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ)) t,
      evalMatrix_mem_unitaryGroup (F 0) t⟩
  have hone : unitarySpectrumSym 10 (1 : Matrix.unitaryGroup (Fin 10) ℂ) =
      Sym.ofFn fun _ : Fin 10 ↦ (1 : Circle) := by
    refine unitarySpectrumSym_eq_of_eq_mul_diagonal_mul_star (Submonoid.one_mem _) ?_
    ext a b
    by_cases hab : a = b <;> simp [hab]
  have hnorm_eq :
      CStarMatrix.ofMatrix U₀.1 - CStarMatrix.ofMatrix (1 : Matrix.unitaryGroup (Fin 10) ℂ).1 =
        CStarMatrix.ofMatrix
          (evalMatrix ((F 0 : CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ)) - 1) t) := by
    dsimp only [U₀]
    rw [evalMatrix_sub, evalMatrix_one, CStarMatrix.of_sub_of]
    rfl
  have hbd : symBottleneckDist (Sym.ofFn fun k ↦ f k (0, t))
      (Sym.ofFn fun _ : Fin 10 ↦ (1 : Circle)) < δ := by
    rw [← hf_spec 0 t, ← hone]
    exact (prop_we_sym U₀ 1).trans_lt
      (hnorm_eq ▸ (norm_ofMatrix_evalMatrix_le _ t).trans_lt hF0)
  rw [symBottleneckDist_ofFn, Finset.inf'_lt_iff] at hbd
  obtain ⟨perm, -, hperm⟩ := hbd
  have hdist := (dist_le_pi_dist (fun k ↦ f k (0, t)) (fun _ ↦ (1 : Circle)) j).trans_lt hperm
  change dist (f j (0, t) : ℂ) (1 : ℂ) < δ at hdist
  rw [Complex.dist_eq] at hdist
  exact hdist.le

private lemma exists_unique_eig_matching_at_one
    (F : C(unitInterval, unitary (CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ))))
    (f : Fin 10 → C(unitInterval × unitInterval, Circle))
    (hf_spec : ∀ s t : unitInterval,
      unitarySpectrumSym 10
          ⟨evalMatrix (F s : CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ)) t,
            evalMatrix_mem_unitaryGroup (F s) t⟩ =
        Sym.ofFn fun j ↦ f j (s, t))
    {r : ℝ}
    (hF1 : ‖(F 1 : CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ)) -
      (ex1Unitary : CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ))‖ < r)
    (t : unitInterval) :
    ∃ j_t : Fin 10,
      ‖(f j_t (1, t) : ℂ) - (ex1Eig0 t : ℂ)‖ < r ∧
      ∀ k : Fin 10, k ≠ j_t → ‖(f k (1, t) : ℂ) - (ex1Eig1 t : ℂ)‖ < r := by
  let U₁ : Matrix.unitaryGroup (Fin 10) ℂ :=
    ⟨evalMatrix (F 1 : CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ)) t,
      evalMatrix_mem_unitaryGroup (F 1) t⟩
  let V₁ : Matrix.unitaryGroup (Fin 10) ℂ :=
    ⟨evalMatrix (ex1Unitary : CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ)) t,
      evalMatrix_mem_unitaryGroup ex1Unitary t⟩
  have hnorm_eq :
      CStarMatrix.ofMatrix U₁.1 - CStarMatrix.ofMatrix V₁.1 =
        CStarMatrix.ofMatrix (evalMatrix
          ((F 1 : CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ)) -
            (ex1Unitary : CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ))) t) := by
    dsimp only [U₁, V₁]
    rw [evalMatrix_sub, CStarMatrix.of_sub_of]
  have hbd : symBottleneckDist
      (Sym.ofFn fun i : Fin 10 ↦ if i.val = 0 then ex1Eig0 t else ex1Eig1 t)
      (Sym.ofFn fun j ↦ f j (1, t)) < r := by
    rw [← unitarySpectrumSym_evalMatrix_ex1Unitary t, ← hf_spec 1 t, symBottleneckDist_comm]
    exact (prop_we_sym U₁ V₁).trans_lt
      (hnorm_eq ▸ (norm_ofMatrix_evalMatrix_le _ t).trans_lt hF1)
  rw [symBottleneckDist_ofFn, Finset.inf'_lt_iff] at hbd
  obtain ⟨perm, -, hperm⟩ := hbd
  refine ⟨perm 0, ?_, fun k hk ↦ ?_⟩
  · have h0 := (dist_le_pi_dist
      (fun i : Fin 10 ↦ if i.val = 0 then ex1Eig0 t else ex1Eig1 t)
      ((fun j ↦ f j (1, t)) ∘ perm) 0).trans_lt hperm
    change dist (ex1Eig0 t : ℂ) (f (perm 0) (1, t) : ℂ) < r at h0
    rwa [dist_comm, Complex.dist_eq] at h0
  · have hne : (perm.symm k).val ≠ 0 := fun hv ↦ hk (by
      have h0 : perm.symm k = 0 := Fin.ext hv
      rw [← perm.apply_symm_apply k, h0])
    have hk' := (dist_le_pi_dist
      (fun i : Fin 10 ↦ if i.val = 0 then ex1Eig0 t else ex1Eig1 t)
      ((fun j ↦ f j (1, t)) ∘ perm) (perm.symm k)).trans_lt hperm
    simp only [Function.comp_apply, Equiv.apply_symm_apply, hne, ↓reduceIte] at hk'
    change dist (ex1Eig1 t : ℂ) (f k (1, t) : ℂ) < r at hk'
    rwa [dist_comm, Complex.dist_eq] at hk'

private lemma exists_const_idx_near_ex1Eig0
    (f : Fin 10 → C(unitInterval × unitInterval, Circle))
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 10))
    (hmatch : ∀ t : unitInterval, ∃ j_t : Fin 10,
      ‖(f j_t (1, t) : ℂ) - (ex1Eig0 t : ℂ)‖ < ε / 2 ∧
      ∀ k : Fin 10, k ≠ j_t → ‖(f k (1, t) : ℂ) - (ex1Eig1 t : ℂ)‖ < ε / 2) :
    ∃ j₀ : Fin 10, ∀ t : unitInterval,
      ‖(f j₀ (1, t) : ℂ) - (ex1Eig0 t : ℂ)‖ ≤ ε / 2 + 2 * Real.pi * ε := by
  have huniq : ∀ t : unitInterval, ε < (t : ℝ) → (t : ℝ) < 1 - ε →
      ∀ j₁ j₂ : Fin 10,
        ‖(f j₁ (1, t) : ℂ) - (ex1Eig0 t : ℂ)‖ < ε / 2 →
        ‖(f j₂ (1, t) : ℂ) - (ex1Eig0 t : ℂ)‖ < ε / 2 → j₁ = j₂ := by
    intro t ht_lo ht_hi j₁ j₂ hj₁ hj₂
    obtain ⟨j_t, _, hother⟩ := hmatch t
    have hsep := four_mul_lt_norm_ex1Eig1_sub_ex1Eig0 hε.1 ht_lo ht_hi
    have h_eq : ∀ k : Fin 10, ‖(f k (1, t) : ℂ) - (ex1Eig0 t : ℂ)‖ < ε / 2 → k = j_t := by
      intro k hk
      by_contra hkne
      have h1 := hother k hkne
      have htri := norm_sub_le_norm_sub_add_norm_sub (ex1Eig1 t : ℂ)
        (f k (1, t) : ℂ) (ex1Eig0 t : ℂ)
      rw [norm_sub_rev (ex1Eig1 t : ℂ) (f k (1, t) : ℂ)] at htri
      linarith only [hsep, h1, hk, htri, hε.1]
    exact (h_eq j₁ hj₁).trans (h_eq j₂ hj₂).symm
  let t_mid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨j₀, hj₀, _⟩ := hmatch t_mid
  let pI : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
  let g : Fin 10 → ℝ → ℝ := fun k r ↦
    ‖(f k (1, pI r) : ℂ) - (ex1Eig0 (pI r) : ℂ)‖
  have hg_cont : ∀ k : Fin 10, Continuous (g k) := fun k ↦
    ((continuous_subtype_val.comp
        ((f k).continuous.comp (continuous_const.prodMk continuous_projIcc))).sub
      (continuous_subtype_val.comp (continuous_ex1Eig0.comp continuous_projIcc))).norm
  let U : Set ℝ := Set.Ioo ε (1 - ε) ∩ g j₀ ⁻¹' Set.Iio (ε / 2)
  let V : Set ℝ := Set.Ioo ε (1 - ε) ∩ ⋃ (k : Fin 10) (_ : k ≠ j₀), g k ⁻¹' Set.Iio (ε / 2)
  have hU_open : IsOpen U := isOpen_Ioo.inter (isOpen_Iio.preimage (hg_cont j₀))
  have hV_open : IsOpen V :=
    isOpen_Ioo.inter (isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ isOpen_Iio.preimage (hg_cont k))
  have hsub : Set.Ioo ε (1 - ε) ⊆ U ∪ V := fun r hr ↦ by
    obtain ⟨k, hk, _⟩ := hmatch (pI r)
    by_cases hkj : k = j₀
    · subst hkj
      exact Or.inl ⟨hr, hk⟩
    · exact Or.inr ⟨hr, Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hkj, hk⟩⟩⟩
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    rintro r ⟨hr, hrU⟩ ⟨_, hrV⟩
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_Iio, exists_prop] at hrV
    obtain ⟨k, hkj, hrk⟩ := hrV
    have hpI : (pI r : ℝ) = r := by
      have hr01 : r ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith only [hε.1, hr.1], by linarith only [hε.1, hr.2]⟩
      exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hr01)
    exact hkj (huniq (pI r) (hpI.symm ▸ hr.1) (hpI.symm ▸ hr.2) k j₀ hrk hrU)
  have hne : (Set.Ioo ε (1 - ε) ∩ U).Nonempty := by
    refine ⟨1 / 2, ⟨⟨by linarith only [hε.2], by linarith only [hε.2]⟩,
      ⟨by linarith only [hε.2], by linarith only [hε.2]⟩, ?_⟩⟩
    have hpI : pI (1 / 2) = t_mid :=
      Subtype.ext (congrArg Subtype.val (Set.projIcc_of_mem zero_le_one t_mid.2))
    simpa only [Set.mem_preimage, Set.mem_Iio, g, hpI] using hj₀
  have hIoo_sub : Set.Ioo ε (1 - ε) ⊆ U :=
    isPreconnected_Ioo.subset_left_of_subset_union hU_open hV_open hdisj hsub hne
  have hpiε : 0 ≤ 2 * Real.pi * ε := mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hε.1.le
  refine ⟨j₀, fun t ↦ ?_⟩
  rcases le_or_gt (t : ℝ) ε with ht_le | ht_gt
  · obtain ⟨j_t, hj_t, hother⟩ := hmatch t
    by_cases hj : j₀ = j_t
    · subst hj
      linarith only [hj_t, hpiε]
    · have h1 := hother j₀ hj
      have h2 := norm_ex1Eig1_sub_ex1Eig0_le hε.1 (Or.inl ht_le)
      have htri := norm_sub_le_norm_sub_add_norm_sub (f j₀ (1, t) : ℂ)
        (ex1Eig1 t : ℂ) (ex1Eig0 t : ℂ)
      linarith only [h1, h2, htri]
  · rcases lt_or_ge (t : ℝ) (1 - ε) with ht_lt | ht_ge
    · have hpI : pI (t : ℝ) = t :=
        Subtype.ext (congrArg Subtype.val (Set.projIcc_of_mem zero_le_one t.2))
      have hg_lt : ‖(f j₀ (1, t) : ℂ) - (ex1Eig0 t : ℂ)‖ < ε / 2 := by
        simpa only [Set.mem_preimage, Set.mem_Iio, g, hpI] using (hIoo_sub ⟨ht_gt, ht_lt⟩).2
      linarith only [hg_lt, hpiε]
    · obtain ⟨j_t, hj_t, hother⟩ := hmatch t
      by_cases hj : j₀ = j_t
      · subst hj
        linarith only [hj_t, hpiε]
      · have h1 := hother j₀ hj
        have h2 := norm_ex1Eig1_sub_ex1Eig0_le hε.1 (Or.inr ht_ge)
        have htri := norm_sub_le_norm_sub_add_norm_sub (f j₀ (1, t) : ℂ)
          (ex1Eig1 t : ℂ) (ex1Eig0 t : ℂ)
        linarith only [h1, h2, htri]

private lemma unitaryPathLength_ex1_lower_bound {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 10))
    (F_tilde : Path (1 : unitary (CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ))) ex1Unitary)
    (hrect : CStarAlgebra.unitaryPathLength F_tilde.toContinuousMap < ⊤) :
    2 * Real.pi * (9 / 10 : ℝ) - ((Real.pi / 2) * (1 + 2 * Real.pi) + 1 / 2) * ε ≤
      (CStarAlgebra.unitaryPathLength F_tilde.toContinuousMap).toReal := by
  obtain ⟨F, hF_close, _, hF_noRep, hF_fin, hF_len⟩ :=
    corollary_leng F_tilde.toContinuousMap hrect (half_pos hε.1)
  obtain ⟨f, hf_inj, hf_diag, hf_spec⟩ := remark_simple_unitary_diag F hF_noRep
  have hca := lemma_ca_circle F f hf_diag hf_inj
  have hF0 : ‖(F 0 : CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ)) - 1‖ < ε / 2 := by
    simpa only [Path.coe_toContinuousMap, F_tilde.source, OneMemClass.coe_one] using hF_close 0
  have hF1 : ‖(F 1 : CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ)) -
      (ex1Unitary : CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ))‖ < ε / 2 := by
    simpa only [Path.coe_toContinuousMap, F_tilde.target] using hF_close 1
  have h0_bound := norm_sub_one_at_zero_le F f hf_spec (half_pos hε.1).le hF0
  have hmatch := exists_unique_eig_matching_at_one F f hf_spec hF1
  obtain ⟨j₀, hj₀⟩ := exists_const_idx_near_ex1Eig0 f hε hmatch
  have h1_bound :
      ‖(circleHomotopyToUnitaryPath (f j₀) 1 : C(unitInterval, ℂ)) -
        (expLinearUnitary (-2 * Real.pi * (9 / 10 : ℝ)) : C(unitInterval, ℂ))‖ ≤
        ε / 2 + 2 * Real.pi * ε := by
    have hnn : 0 ≤ ε / 2 + 2 * Real.pi * ε :=
      add_nonneg (half_pos hε.1).le (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hε.1.le)
    rw [ContinuousMap.norm_le _ hnn]
    intro t
    simp only [ContinuousMap.sub_apply, coe_circleHomotopyToUnitaryPath_apply, ← coe_ex1Eig0]
    exact hj₀ t
  have hα_abs : |-2 * Real.pi * (9 / 10 : ℝ)| = 2 * Real.pi * (9 / 10 : ℝ) := by
    rw [show -2 * Real.pi * (9 / 10 : ℝ) = -(2 * Real.pi * (9 / 10 : ℝ)) by ring, abs_neg,
      abs_of_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos) (by norm_num))]
  have hα : |-2 * Real.pi * (9 / 10 : ℝ)| ≤ 2 * Real.pi := by
    rw [hα_abs]
    nlinarith only [Real.pi_pos]
  have hδ₀ : ε / 2 < 2 := by linarith only [hε.2]
  have hδ₁ : ε / 2 + 2 * Real.pi * ε < 2 := by
    have hpi4 := Real.pi_lt_four
    nlinarith only [hε.1, hε.2, hpi4]
  have hγ_len := le_unitaryPathLength_of_endpoints_le_expLinearUnitary
    (circleHomotopyToUnitaryPath (f j₀)) hα (h0_bound j₀) hδ₀ h1_bound hδ₁
  have hlen_le :
      ENNReal.ofReal
          (|-2 * Real.pi * (9 / 10 : ℝ)| - (Real.pi / 2) * (ε / 2 + (ε / 2 + 2 * Real.pi * ε))) ≤
        CStarAlgebra.unitaryPathLength F :=
    hγ_len.trans (hca j₀)
  rw [hα_abs, ENNReal.ofReal_le_iff_le_toReal hF_fin.ne] at hlen_le
  have hF_tilde_ge : (CStarAlgebra.unitaryPathLength F).toReal - ε / 2 <
      (CStarAlgebra.unitaryPathLength F_tilde.toContinuousMap).toReal := by
    linarith only [(abs_lt.mp hF_len).2]
  have hcoeff :
      (Real.pi / 2) * (ε / 2 + (ε / 2 + 2 * Real.pi * ε)) + ε / 2 =
        ((Real.pi / 2) * (1 + 2 * Real.pi) + 1 / 2) * ε := by
    ring
  linarith only [hlen_le, hF_tilde_ge, hcoeff]

end PathLowerBound

/-! ### Section 3: Theorem 3.11 and Example `\label{Ex1}` Summary -/

section MainTheorems

/-- **Theorem 3.11 (`arXiv:1212.6809`)**: for the $10 \times 10$ matrix unitary `ex1Unitary`
of Example `\label{Ex1}`, $\mathrm{cel}(u) \ge 2\pi \cdot \frac{9}{10}$. -/
theorem theorem_3_11 :
    2 * Real.pi * (9 / 10 : ℝ) ≤
      CStarAlgebra.expLength ⟨ex1Unitary, ex1Unitary_mem_pathComponentOne⟩ := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let C : ℝ := (Real.pi / 2) * (1 + 2 * Real.pi) + 1 / 2 + 1
  have hC_pos : 0 < C := by
    have hpi := Real.pi_pos
    positivity
  let ε : ℝ := min (1 / 20 : ℝ) (δ / C)
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ hC_pos)
  have hε_mem : ε ∈ Set.Ioo (0 : ℝ) (1 / 10) :=
    ⟨hε_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
  obtain ⟨F_tilde, hF_tilde⟩ := CStarAlgebra.exists_path_unitaryPathLength_lt
    (u := ⟨ex1Unitary, ex1Unitary_mem_pathComponentOne⟩) hε_pos
  have hrect : CStarAlgebra.unitaryPathLength F_tilde.toContinuousMap < ⊤ :=
    hF_tilde.trans ENNReal.ofReal_lt_top
  have hlen_lt : (CStarAlgebra.unitaryPathLength F_tilde.toContinuousMap).toReal <
      CStarAlgebra.expLength ⟨ex1Unitary, ex1Unitary_mem_pathComponentOne⟩ + ε := by
    have hpos : 0 < CStarAlgebra.expLength ⟨ex1Unitary, ex1Unitary_mem_pathComponentOne⟩ + ε :=
      add_pos_of_nonneg_of_pos (CStarAlgebra.expLength_nonneg _) hε_pos
    rw [← ENNReal.ofReal_toReal hrect.ne, ENNReal.ofReal_lt_ofReal_iff hpos] at hF_tilde
    exact hF_tilde
  have hlb := unitaryPathLength_ex1_lower_bound hε_mem F_tilde hrect
  have hCε : C * ε ≤ δ := by
    have hle : ε ≤ δ / C := min_le_right _ _
    exact (mul_le_mul_of_nonneg_left hle hC_pos.le).trans_eq (mul_div_cancel₀ δ hC_pos.ne')
  have hC_mul : C * ε = ((Real.pi / 2) * (1 + 2 * Real.pi) + 1 / 2) * ε + ε := by
    dsimp only [C]
    ring
  linarith only [hlb, hlen_lt, hCε, hC_mul]

/-- Alias for `theorem_3_11`: $\mathrm{cel}(\mathrm{ex1Unitary}) \ge 2\pi \cdot \frac{9}{10}$. -/
theorem expLength_ex1Unitary_ge :
    2 * Real.pi * (9 / 10 : ℝ) ≤
      CStarAlgebra.expLength ⟨ex1Unitary, ex1Unitary_mem_pathComponentOne⟩ :=
  theorem_3_11

/-- Abstract/Introduction consequence of Theorem 3.11: $\mathrm{cel}(\mathrm{ex1Unitary}) > \pi$,
providing a negative answer to Phillips's question for $M_{10}(C([0,1], \mathbb{C}))$. -/
theorem pi_lt_expLength_ex1Unitary :
    Real.pi < CStarAlgebra.expLength ⟨ex1Unitary, ex1Unitary_mem_pathComponentOne⟩ := by
  linarith only [theorem_3_11, Real.pi_pos]

/-- Combined summary of Example `\label{Ex1}` and Theorem 3.11: `ex1Unitary` has pointwise
determinant `1`, lies in the identity path component and the norm-closed unitary commutator
subgroup of $M_{10}(C([0,1], \mathbb{C}))$, and has exponential length at least
$2\pi \cdot \frac{9}{10}$. -/
theorem example_ex1_summary :
    (∀ t : unitInterval, detMap ex1Unitary t = 1) ∧
    ex1Unitary ∈
      Subgroup.pathComponentOne (unitary (CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ))) ∧
    ex1Unitary ∈
      CStarAlgebra.unitaryCommutatorClosure (CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ)) ∧
    2 * Real.pi * (9 / 10 : ℝ) ≤
      CStarAlgebra.expLength ⟨ex1Unitary, ex1Unitary_mem_pathComponentOne⟩ :=
  ⟨detMap_ex1Unitary, ex1Unitary_mem_pathComponentOne,
    ex1Unitary_mem_unitaryCommutatorClosure, theorem_3_11⟩

end MainTheorems

end Papers.arxiv_1212_6809

end
