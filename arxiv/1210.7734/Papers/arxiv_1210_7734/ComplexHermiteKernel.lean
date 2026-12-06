module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Askour, "Phase deformed magnetic Berezin
   transforms on $\mathbb{C}^{n}$: A formula representing phase deformed magnetic Berezin
   transforms as functions of the magnetic Laplacian on $\mathbb{C}^{n}$", arXiv:1210.7734 (v1),
   https://arxiv.org/abs/1210.7734. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1210_7734.ComplexHermiteBasis

import PaperLib.Analysis.OrthogonalPolynomials.LaguerreLaplace
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# Magnetic Laplacian Action on Complex Hermite Modes and Bargmann Kernel Expansion

Proves $\widetilde{\Delta} h_{\alpha,\beta} = (\sum_j \beta_j) h_{\alpha,\beta}$ and the
reproducing-kernel series expansion $K_m(z, w) = \sum_{|\beta|=m,\alpha} h_{\alpha,\beta}(z)
\overline{h_{\alpha,\beta}(w)}$ (`arXiv:1210.7734v1`, eq. (1.5)) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1210_7734

open MeasureTheory Polynomial InnerProductSpace Filter
open Complex (I)
open scoped ENNReal NNReal ContDiff Topology

/-! #### Exact Magnetic Laplacian Eigenvalue via Direct Polynomial Telescoping -/

private lemma conjWirtingerDeriv_monomial1D (a b : ℕ) (w : ℂ) :
    TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ z ^ a * (starRingEnd ℂ z) ^ b) w 1 =
      (b : ℂ) * w ^ a * (starRingEnd ℂ w) ^ (b - 1) := by
  let f₁ : ℂ → ℂ := fun z ↦ z ^ a
  let f₂ : ℂ → ℂ := fun z ↦ starRingEnd ℂ z
  have hd₁ : DifferentiableAt ℂ f₁ w := (differentiableAt_id (𝕜 := ℂ)).pow a
  have hd₂ : DifferentiableAt ℝ f₂ w := Complex.conjCLE.differentiableAt
  have hmul := TauCeti.conjWirtingerDeriv_fun_mul (f := f₁) (g := fun z ↦ f₂ z ^ b)
    (hd₁.restrictScalars ℝ) (hd₂.pow b)
  have hpow := TauCeti.conjWirtingerDeriv_fun_pow hd₂ b (x := w)
  have hconj1 : TauCeti.conjWirtingerDeriv f₂ w 1 = 1 := by
    rw [TauCeti.conjWirtingerDeriv_apply, show f₂ = ⇑Complex.conjCLE from rfl,
      Complex.conjCLE.fderiv]; simp [Complex.conj_I]; ring
  change TauCeti.conjWirtingerDeriv (fun z ↦ f₁ z * f₂ z ^ b) w 1 = _
  rw [hmul, add_apply, smul_apply, smul_apply, hd₁.conjWirtingerDeriv_eq_zero, zero_apply,
    smul_zero, add_zero, smul_eq_mul, hpow, smul_apply, smul_eq_mul, hconj1]
  dsimp [f₁, f₂]; ring

private lemma wirtingerDeriv_monomial1D (a b : ℕ) (w : ℂ) :
    TauCeti.wirtingerDeriv (fun z : ℂ ↦ z ^ a * (starRingEnd ℂ z) ^ b) w 1 =
      (a : ℂ) * w ^ (a - 1) * (starRingEnd ℂ w) ^ b := by
  let f₁ : ℂ → ℂ := fun z ↦ z ^ a
  let f₂ : ℂ → ℂ := fun z ↦ starRingEnd ℂ z
  have hd₁ : DifferentiableAt ℂ f₁ w := (differentiableAt_id (𝕜 := ℂ)).pow a
  have hd₂ : DifferentiableAt ℝ f₂ w := Complex.conjCLE.differentiableAt
  have hw_f₂ : TauCeti.wirtingerDeriv f₂ w 1 = 0 := by
    rw [TauCeti.wirtingerDeriv_apply, show f₂ = ⇑Complex.conjCLE from rfl, Complex.conjCLE.fderiv]
    simp [Complex.conj_I]
  have hsmul := TauCeti.wirtingerDeriv_smul_apply (c := f₁) (g := fun z ↦ f₂ z ^ b)
    (hd₁.restrictScalars ℝ) (hd₂.pow b) 1
  change TauCeti.wirtingerDeriv (fun z ↦ f₁ z • (f₂ z ^ b)) w 1 = _
  have hdf1 : TauCeti.wirtingerDeriv f₁ w 1 = (a : ℂ) * w ^ (a - 1) := by
    rw [hd₁.wirtingerDeriv_eq_fderiv]
    change (fderiv ℂ (fun z : ℂ ↦ z ^ a) w) 1 = _
    rw [(hasDerivAt_pow a w).hasFDerivAt.fderiv]; simp
  have hpow : TauCeti.wirtingerDeriv (fun z ↦ f₂ z ^ b) w 1 = 0 := by
    have hw0 : fderiv ℝ f₂ w 1 - I * fderiv ℝ f₂ w I = 0 := by
      have h := hw_f₂
      rw [TauCeti.wirtingerDeriv_apply, smul_eq_mul, smul_eq_mul,
        show (I • (1 : ℂ)) = I by simp] at h
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    rw [TauCeti.wirtingerDeriv_apply, fderiv_fun_pow b hd₂]
    simp only [nsmul_eq_mul, smul_apply, smul_eq_mul, mul_one]
    linear_combination (2 : ℂ)⁻¹ * (b : ℂ) * f₂ w ^ (b - 1) * hw0
  rw [hsmul, hpow, smul_zero, zero_add, smul_eq_mul, hdf1]

private lemma magneticLaplacian1D_complexHermite1D (a b : ℕ) (w : ℂ) :
    -TauCeti.wirtingerDeriv
        (fun z : ℂ ↦ TauCeti.conjWirtingerDeriv (complexHermite1D a b) z 1) w 1 +
      starRingEnd ℂ w * TauCeti.conjWirtingerDeriv (complexHermite1D a b) w 1 =
      (b : ℂ) * complexHermite1D a b w := by
  let c : ℕ → ℂ := fun r ↦ (-1 : ℂ) ^ r * (r.factorial : ℂ) * (a.choose r : ℂ) * (b.choose r : ℂ)
  let g : ℕ → ℂ → ℂ := fun r z ↦ c r * (z ^ (a - r) * (starRingEnd ℂ z) ^ (b - r))
  have hg_cw : ∀ r : ℕ, (fun z : ℂ ↦ TauCeti.conjWirtingerDeriv (g r) z 1) =
      fun z : ℂ ↦ c r * (b - r : ℕ) * (z ^ (a - r) * (starRingEnd ℂ z) ^ (b - r - 1)) := by
    intro r; ext z; dsimp only [g]
    rw [show (fun y : ℂ ↦ c r * (y ^ (a - r) * (starRingEnd ℂ y) ^ (b - r))) =
        c r • (fun y : ℂ ↦ y ^ (a - r) * (starRingEnd ℂ y) ^ (b - r)) from rfl,
      TauCeti.conjWirtingerDeriv_const_smul, smul_apply, smul_eq_mul, conjWirtingerDeriv_monomial1D]
    ring
  have hd_g : ∀ r : ℕ, ∀ z : ℂ, DifferentiableAt ℝ (g r) z := fun r z ↦ by
    dsimp only [g]; fun_prop
  have hcw : (fun z : ℂ ↦ TauCeti.conjWirtingerDeriv (complexHermite1D a b) z 1) =
      fun z : ℂ ↦ ∑ r ∈ Finset.range (min a b + 1),
        c r * (b - r : ℕ) * (z ^ (a - r) * (starRingEnd ℂ z) ^ (b - r - 1)) := by
    ext z
    rw [show complexHermite1D a b = fun y ↦ ∑ r ∈ Finset.range (min a b + 1), g r y from by
      ext y; simp [complexHermite1D_apply, g, c, mul_assoc],
      TauCeti.conjWirtingerDeriv_fun_sum (fun r _ ↦ hd_g r z), FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun r _ ↦ congr_fun (hg_cw r) z
  have hwcw : TauCeti.wirtingerDeriv
      (fun z : ℂ ↦ TauCeti.conjWirtingerDeriv (complexHermite1D a b) z 1) w 1 =
      ∑ r ∈ Finset.range (min a b + 1), c r * (a - r : ℕ) * (b - r : ℕ) *
        (w ^ (a - r - 1) * (starRingEnd ℂ w) ^ (b - r - 1)) := by
    rw [hcw]
    let h : ℕ → ℂ → ℂ := fun r z ↦
      (c r * (b - r : ℕ)) • (z ^ (a - r) * (starRingEnd ℂ z) ^ (b - r - 1))
    have hdh : ∀ r ∈ Finset.range (min a b + 1), DifferentiableAt ℝ (h r) w := fun r _ ↦ by
      dsimp only [h]; fun_prop
    have hfsum : fderiv ℝ (fun z : ℂ ↦ ∑ r ∈ Finset.range (min a b + 1), h r z) w =
        ∑ r ∈ Finset.range (min a b + 1), fderiv ℝ (h r) w := fderiv_fun_sum hdh
    have hws : TauCeti.wirtingerDeriv (fun z ↦ ∑ r ∈ Finset.range (min a b + 1), h r z) w 1 =
        ∑ r ∈ Finset.range (min a b + 1), TauCeti.wirtingerDeriv (h r) w 1 := by
      simp only [TauCeti.wirtingerDeriv_apply, hfsum, sum_apply, smul_eq_mul,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
    change TauCeti.wirtingerDeriv (fun z ↦ ∑ r ∈ Finset.range (min a b + 1), h r z) w 1 = _
    rw [hws]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [h]
    rw [TauCeti.wirtingerDeriv_smul_apply (differentiableAt_const _) (by fun_prop),
      show TauCeti.wirtingerDeriv (fun _ : ℂ ↦ c r * (b - r : ℕ)) w 1 = 0 by
        rw [TauCeti.wirtingerDeriv_apply]; simp,
      zero_smul, add_zero, smul_eq_mul, wirtingerDeriv_monomial1D]; ring
  rw [hwcw, congrFun hcw w, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  have hshift : ∀ r ∈ Finset.range (min a b),
      -(c r * (a - r : ℕ) * (b - r : ℕ) * (w ^ (a - r - 1) * (starRingEnd ℂ w) ^ (b - r - 1))) =
      ((r + 1 : ℕ) : ℂ) * c (r + 1) *
        (w ^ (a - (r + 1)) * (starRingEnd ℂ w) ^ (b - (r + 1))) := by
    intro r _
    have ha1 : ((r + 1 : ℕ) : ℂ) * (a.choose (r + 1) : ℂ) =
        ((a - r : ℕ) : ℂ) * (a.choose r : ℂ) := by
      exact_mod_cast (by rw [mul_comm, Nat.choose_succ_right_eq, mul_comm] :
        (r + 1) * a.choose (r + 1) = (a - r) * a.choose r)
    have hb1 : ((r + 1 : ℕ) : ℂ) * (b.choose (r + 1) : ℂ) =
        ((b - r : ℕ) : ℂ) * (b.choose r : ℂ) := by
      exact_mod_cast (by rw [mul_comm, Nat.choose_succ_right_eq, mul_comm] :
        (r + 1) * b.choose (r + 1) = (b - r) * b.choose r)
    have hcoeff : -(c r * ((a - r : ℕ) : ℂ) * ((b - r : ℕ) : ℂ)) =
        ((r + 1 : ℕ) : ℂ) * c (r + 1) := by
      dsimp only [c]; rw [pow_succ, Nat.factorial_succ]
      have h1 : (((r + 1 : ℕ) : ℂ) * (a.choose (r + 1) : ℂ)) *
          (((r + 1 : ℕ) : ℂ) * (b.choose (r + 1) : ℂ)) =
          (((a - r : ℕ) : ℂ) * (a.choose r : ℂ)) * (((b - r : ℕ) : ℂ) * (b.choose r : ℂ)) := by
        rw [ha1, hb1]
      push_cast at h1 ⊢
      calc -((-1 : ℂ) ^ r * (r.factorial : ℂ) * (a.choose r : ℂ) * (b.choose r : ℂ) *
              ((a - r : ℕ) : ℂ) * ((b - r : ℕ) : ℂ))
          = -((-1 : ℂ) ^ r * (r.factorial : ℂ) *
              ((((a - r : ℕ) : ℂ) * (a.choose r : ℂ)) *
                (((b - r : ℕ) : ℂ) * (b.choose r : ℂ)))) := by ring
        _ = -((-1 : ℂ) ^ r * (r.factorial : ℂ) *
              ((((r : ℂ) + 1) * (a.choose (r + 1) : ℂ)) *
                (((r : ℂ) + 1) * (b.choose (r + 1) : ℂ)))) := by rw [← h1]
        _ = ((r : ℂ) + 1) * ((-1 : ℂ) ^ r * (-1 : ℂ) * (((r : ℂ) + 1) * (r.factorial : ℂ)) *
              (a.choose (r + 1) : ℂ) * (b.choose (r + 1) : ℂ)) := by ring
    rw [show a - r - 1 = a - (r + 1) by omega, show b - r - 1 = b - (r + 1) by omega]
    linear_combination (w ^ (a - (r + 1)) * (starRingEnd ℂ w) ^ (b - (r + 1))) * hcoeff
  have hterm1 : (∑ r ∈ Finset.range (min a b + 1),
      -(c r * (a - r : ℕ) * (b - r : ℕ) * (w ^ (a - r - 1) * (starRingEnd ℂ w) ^ (b - r - 1)))) =
      ∑ r ∈ Finset.range (min a b),
        ((r + 1 : ℕ) : ℂ) * c (r + 1) *
          (w ^ (a - (r + 1)) * (starRingEnd ℂ w) ^ (b - (r + 1))) := by
    rw [Finset.sum_range_succ, Finset.sum_congr rfl hshift]
    have hmin_end : ((a - min a b : ℕ) : ℂ) * ((b - min a b : ℕ) : ℂ) = 0 := by
      rcases le_total a b with hle | hge <;> simp [*]
    linear_combination -c (min a b) *
      (w ^ (a - min a b - 1) * (starRingEnd ℂ w) ^ (b - min a b - 1)) * hmin_end
  have hterm2 : (∑ r ∈ Finset.range (min a b + 1),
      starRingEnd ℂ w * (c r * (b - r : ℕ) * (w ^ (a - r) * (starRingEnd ℂ w) ^ (b - r - 1)))) =
      ∑ r ∈ Finset.range (min a b + 1),
        ((b - r : ℕ) : ℂ) * c r * (w ^ (a - r) * (starRingEnd ℂ w) ^ (b - r)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hrb : r < b
    · have hpow : starRingEnd ℂ w * (starRingEnd ℂ w) ^ (b - r - 1) =
          (starRingEnd ℂ w) ^ (b - r) := by
        rw [← pow_succ', show b - r - 1 + 1 = b - r by omega]
      linear_combination (b - r : ℕ) * c r * w ^ (a - r) * hpow
    · simp [show b - r = 0 by omega]
  rw [Finset.sum_add_distrib, hterm1, hterm2, Finset.sum_range_succ' (fun r ↦
    ((b - r : ℕ) : ℂ) * c r * (w ^ (a - r) * (starRingEnd ℂ w) ^ (b - r))) (min a b),
    ← add_assoc, ← Finset.sum_add_distrib, complexHermite1D_apply, Finset.mul_sum,
    Finset.sum_range_succ']
  congr 1
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrb : r + 1 ≤ b := (Finset.mem_range.mp hr).trans_le (min_le_right a b)
    have hbr : ((r + 1 : ℕ) : ℂ) + ((b - (r + 1) : ℕ) : ℂ) = (b : ℂ) := by
      exact_mod_cast (by omega : r + 1 + (b - (r + 1)) = b)
    linear_combination c (r + 1) * (w ^ (a - (r + 1)) * (starRingEnd ℂ w) ^ (b - (r + 1))) * hbr
  · simp [c]

private lemma fderiv_coord_indep {n : ℕ} {R : EuclideanSpace ℂ (Fin n) → ℂ} {j : Fin n}
    (hR : ∀ (z : EuclideanSpace ℂ (Fin n)) (u : ℂ),
      R (z + u • EuclideanSpace.single j 1) = R z)
    (z : EuclideanSpace ℂ (Fin n)) (u : ℂ) :
    fderiv ℝ R z (u • EuclideanSpace.single j 1) = 0 := by
  by_cases hd : DifferentiableAt ℝ R z
  · let γ : ℝ → EuclideanSpace ℂ (Fin n) := fun t ↦ z + t • (u • EuclideanSpace.single j 1)
    have hγ : HasDerivAt γ (u • EuclideanSpace.single j 1) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const
        (u • EuclideanSpace.single j 1)).const_add z
    have hline : HasDerivAt (R ∘ γ) (fderiv ℝ R z (u • EuclideanSpace.single j 1)) 0 :=
      (show HasFDerivAt R (fderiv ℝ R z) (γ 0) by simpa [γ] using hd.hasFDerivAt).comp_hasDerivAt
        0 hγ
    have hconst : R ∘ γ = fun _ : ℝ ↦ R z := by
      ext t; dsimp only [Function.comp_apply, γ]; rw [← Complex.coe_smul, smul_smul, hR]
    rw [hconst] at hline; exact hline.unique (hasDerivAt_const 0 (R z))
  · rw [fderiv_zero_of_not_differentiableAt hd, zero_apply]

private lemma wirtingerPartial_coord_prod {n : ℕ} (j : Fin n) (g : ℂ → ℂ)
    {R : EuclideanSpace ℂ (Fin n) → ℂ} (hg : Differentiable ℝ g) (hR : Differentiable ℝ R)
    (hR_indep : ∀ (z : EuclideanSpace ℂ (Fin n)) (u : ℂ),
      R (z + u • EuclideanSpace.single j 1) = R z)
    (z : EuclideanSpace ℂ (Fin n)) :
    wirtingerPartial j (fun y ↦ g (y j) * R y) z =
      TauCeti.wirtingerDeriv g (z j) 1 * R z ∧
    conjWirtingerPartial j (fun y ↦ g (y j) * R y) z =
      TauCeti.conjWirtingerDeriv g (z j) 1 * R z := by
  let π : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ := (EuclideanSpace.proj j).restrictScalars ℝ
  have hgj : Differentiable ℝ (fun y : EuclideanSpace ℂ (Fin n) ↦ g (y j)) :=
    hg.comp π.differentiable
  have hfderiv_gj : ∀ u : ℂ,
      fderiv ℝ (fun y : EuclideanSpace ℂ (Fin n) ↦ g (y j)) z (u • EuclideanSpace.single j 1) =
        fderiv ℝ g (z j) u := fun u ↦ by
    change fderiv ℝ (g ∘ ⇑π) z (u • EuclideanSpace.single j 1) = _
    rw [fderiv_comp z (hg (z j)) (π.differentiable z), ContinuousLinearMap.comp_apply, π.fderiv]
    have hπ : π (u • EuclideanSpace.single j 1) = u := by
      change (u • EuclideanSpace.single j (1 : ℂ)) j = u; simp
    rw [hπ]; rfl
  have hfderiv_prod : ∀ u : ℂ,
      fderiv ℝ (fun y : EuclideanSpace ℂ (Fin n) ↦ g (y j) * R y) z
        (u • EuclideanSpace.single j 1) = fderiv ℝ g (z j) u * R z := fun u ↦ by
    rw [fderiv_fun_mul (hgj z) (hR z)]
    simp [hfderiv_gj u, fderiv_coord_indep hR_indep z u, mul_comm]
  constructor
  · rw [wirtingerPartial_apply, TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply]
    have h1 := hfderiv_prod 1; rw [one_smul] at h1; rw [h1, hfderiv_prod I]
    simp [smul_eq_mul]; ring
  · rw [conjWirtingerPartial_apply, TauCeti.conjWirtingerDeriv_apply,
      TauCeti.conjWirtingerDeriv_apply]
    have h1 := hfderiv_prod 1; rw [one_smul] at h1; rw [h1, hfderiv_prod I]
    simp [smul_eq_mul]; ring

/-- Every complex Hermite function $h_{\alpha,\beta}$ is a smooth eigenfunction of
$\widetilde{\Delta}$ with eigenvalue $\sum_{j=1}^n \beta_j$:
$\widetilde{\Delta} h_{\alpha,\beta} = \left(\sum_{j=1}^n \beta_j\right) h_{\alpha,\beta}$. -/
theorem magneticLaplacianDiff_complexHermiteFun {n : ℕ} (α β : Fin n → ℕ) :
    magneticLaplacianDiff (complexHermiteFun α β) =
      ((∑ j : Fin n, β j : ℕ) : ℂ) • complexHermiteFun α β := by
  ext z
  rw [magneticLaplacianDiff_apply, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ j : Fin n,
      -wirtingerPartial j (conjWirtingerPartial j (complexHermiteFun α β)) z +
        starRingEnd ℂ (z j) * conjWirtingerPartial j (complexHermiteFun α β) z =
        (β j : ℂ) * complexHermiteFun α β z := fun j ↦ by
    let R : EuclideanSpace ℂ (Fin n) → ℂ :=
      fun y ↦ ∏ i ∈ Finset.univ.erase j, complexHermiteFun1D (α i) (β i) (y i)
    have hF_eq : complexHermiteFun α β =
        fun y ↦ complexHermiteFun1D (α j) (β j) (y j) * R y := by
      ext y; rw [complexHermiteFun_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hR_diff : Differentiable ℝ R :=
      (contDiff_prod fun i _ ↦ by
        let π : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ := (EuclideanSpace.proj i).restrictScalars ℝ
        change ContDiff ℝ ∞ fun y ↦ complexHermiteFun1D (α i) (β i) (π y)
        exact (contDiff_complexHermiteFun1D (α i) (β i)).comp π.contDiff).differentiable (by simp)
    have hR_indep : ∀ (y : EuclideanSpace ℂ (Fin n)) (u : ℂ),
        R (y + u • EuclideanSpace.single j 1) = R y := fun y u ↦
      Finset.prod_congr rfl fun i hi ↦ by
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        have hcoord : (y + u • EuclideanSpace.single j (1 : ℂ)) i = y i := by simp [hij]
        rw [hcoord]
    have hcw_eq : conjWirtingerPartial j (complexHermiteFun α β) =
        fun y ↦ TauCeti.conjWirtingerDeriv (complexHermiteFun1D (α j) (β j)) (y j) 1 * R y := by
      ext y; rw [hF_eq]
      exact (wirtingerPartial_coord_prod j _ ((contDiff_complexHermiteFun1D _ _).differentiable
        (by simp)) hR_diff hR_indep y).2
    have hcw_1D_diff : Differentiable ℝ
        (fun w : ℂ ↦ TauCeti.conjWirtingerDeriv (complexHermiteFun1D (α j) (β j)) w 1) :=
      fun _ ↦ ((contDiff_complexHermiteFun1D (α j) (β j)).contDiffAt.conjWirtingerDeriv_apply
        (m := (1 : ℕ)) (by simp) 1).differentiableAt one_ne_zero
    have hwcw_z : wirtingerPartial j (conjWirtingerPartial j (complexHermiteFun α β)) z =
        TauCeti.wirtingerDeriv
          (fun w : ℂ ↦ TauCeti.conjWirtingerDeriv (complexHermiteFun1D (α j) (β j)) w 1)
          (z j) 1 * R z := by
      rw [hcw_eq]; exact (wirtingerPartial_coord_prod j _ hcw_1D_diff hR_diff hR_indep z).1
    rw [hwcw_z, congr_fun hcw_eq z]
    set s : ℂ := ((Real.sqrt (Real.pi * ((α j).factorial : ℝ) * ((β j).factorial : ℝ)) : ℝ) : ℂ)
    have hf1 : complexHermiteFun1D (α j) (β j) = s⁻¹ • complexHermite1D (α j) (β j) := by
      ext w; simp [complexHermiteFun1D_apply, div_eq_inv_mul, s]
    have hcw_smul : (fun w : ℂ ↦
        TauCeti.conjWirtingerDeriv (complexHermiteFun1D (α j) (β j)) w 1) =
        fun w : ℂ ↦ s⁻¹ * TauCeti.conjWirtingerDeriv (complexHermite1D (α j) (β j)) w 1 := by
      ext w; rw [hf1, TauCeti.conjWirtingerDeriv_const_smul]; simp
    have hs_const : TauCeti.wirtingerDeriv (fun _ : ℂ ↦ s⁻¹) (z j) 1 = 0 := by
      rw [TauCeti.wirtingerDeriv_apply]; simp
    have hw_smul : TauCeti.wirtingerDeriv
        (fun w : ℂ ↦ TauCeti.conjWirtingerDeriv (complexHermiteFun1D (α j) (β j)) w 1)
        (z j) 1 =
        s⁻¹ * TauCeti.wirtingerDeriv
          (fun w : ℂ ↦ TauCeti.conjWirtingerDeriv (complexHermite1D (α j) (β j)) w 1)
          (z j) 1 := by
      rw [hcw_smul, show (fun w : ℂ ↦ s⁻¹ *
          TauCeti.conjWirtingerDeriv (complexHermite1D (α j) (β j)) w 1) =
          fun w : ℂ ↦ s⁻¹ • TauCeti.conjWirtingerDeriv (complexHermite1D (α j) (β j)) w 1 from rfl,
        TauCeti.wirtingerDeriv_smul_apply (differentiableAt_const _)
          (((contDiff_complexHermite1D (α j) (β j)).contDiffAt.conjWirtingerDeriv_apply
            (m := (1 : ℕ)) (by simp) 1).differentiableAt one_ne_zero),
        hs_const, zero_smul, add_zero, smul_eq_mul]
    rw [hw_smul, congr_fun hcw_smul (z j), congr_fun hF_eq z, congr_fun hf1 (z j), Pi.smul_apply,
      smul_eq_mul]
    linear_combination s⁻¹ * R z * magneticLaplacian1D_complexHermite1D (α j) (β j) (z j)
  simp_rw [hterm, ← Finset.sum_mul, Nat.cast_sum]

/-! ### 2. Reproducing Kernel Sum Expansion of $K_m(z, w)$ -/

private lemma descFactorial_mul_descFactorial_linearization (a r₁ r₂ : ℕ) :
    a.descFactorial r₁ * a.descFactorial r₂ =
      ∑ q ∈ Finset.range (min r₁ r₂ + 1),
        (r₁.choose q * r₂.choose q * q.factorial) * a.descFactorial (r₁ + r₂ - q) := by
  induction r₂ generalizing r₁ with
  | zero => simp
  | succ s ih =>
    rcases le_or_gt (s + 1) a with hsa | hlt
    · have hsa0 : s ≤ a := Nat.le_of_succ_le hsa
      rw [Nat.descFactorial_succ, show a.descFactorial r₁ * ((a - s) * a.descFactorial s) =
        (a.descFactorial r₁ * a.descFactorial s) * (a - s) by ring, ih r₁, Finset.sum_mul]
      let f : ℕ → ℕ := fun q ↦
        (r₁.choose q * s.choose q * q.factorial) * ((r₁ - q) * a.descFactorial (r₁ + s - q))
      let g : ℕ → ℕ := fun q ↦
        (r₁.choose q * s.choose q * q.factorial) * a.descFactorial (r₁ + (s + 1) - q)
      have hsplit : ∀ q ∈ Finset.range (min r₁ s + 1),
          (r₁.choose q * s.choose q * q.factorial) * a.descFactorial (r₁ + s - q) * (a - s) =
            f q + g q := fun q hq ↦ by
        have hqm : q ≤ min r₁ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        have hqr : q ≤ r₁ := hqm.trans (min_le_left _ _)
        dsimp only [f, g]
        rcases le_or_gt (r₁ + s - q) a with hle | hgt
        · have hsub : a - s = (a - (r₁ + s - q)) + (r₁ - q) := by omega
          have hsucc : a.descFactorial (r₁ + (s + 1) - q) =
              (a - (r₁ + s - q)) * a.descFactorial (r₁ + s - q) := by
            rw [show r₁ + (s + 1) - q = (r₁ + s - q) + 1 by omega, Nat.descFactorial_succ]
          rw [hsucc, hsub]; ring
        · rw [Nat.descFactorial_of_lt hgt,
            Nat.descFactorial_of_lt (by omega : a < r₁ + (s + 1) - q)]; simp
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      have hf_ext : ∑ q ∈ Finset.range (min r₁ s + 1), f q =
          ∑ q ∈ Finset.range (min r₁ (s + 1)), f q := by
        rcases le_or_gt r₁ s with hrs | hrs
        · rw [min_eq_left hrs, min_eq_left (hrs.trans (Nat.le_succ s)), Finset.sum_range_succ,
            show f r₁ = 0 by simp [f], add_zero]
        · rw [min_eq_right hrs.le, min_eq_right (Nat.succ_le_of_lt hrs)]
      have hg_ext : ∑ q ∈ Finset.range (min r₁ s + 1), g q =
          ∑ q ∈ Finset.range (min r₁ (s + 1) + 1), g q := by
        rcases le_or_gt r₁ s with hrs | hrs
        · rw [min_eq_left hrs, min_eq_left (hrs.trans (Nat.le_succ s))]
        · symm
          rw [min_eq_right (Nat.succ_le_of_lt hrs), Finset.sum_range_succ, min_eq_right hrs.le,
            show g (s + 1) = 0 by simp [g], add_zero]
      rw [hf_ext, hg_ext,
        Finset.sum_range_succ' (fun q ↦ (r₁.choose q * (s + 1).choose q * q.factorial) *
          a.descFactorial (r₁ + (s + 1) - q)) (min r₁ (s + 1)),
        Finset.sum_range_succ' g (min r₁ (s + 1)), ← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun q _ ↦ ?_
        dsimp only [f, g]
        have hch : r₁.choose q * (r₁ - q) = r₁.choose (q + 1) * (q + 1) :=
          (Nat.choose_succ_right_eq r₁ q).symm
        rw [show r₁ + s - q = r₁ + (s + 1) - (q + 1) by omega, Nat.choose_succ_succ s q,
          Nat.factorial_succ]
        linear_combination (q.factorial * a.descFactorial (r₁ + (s + 1) - (q + 1)) * s.choose q) *
          hch
      · simp [g]
    · rw [Nat.descFactorial_of_lt hlt, mul_zero, eq_comm]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hqm : q ≤ min r₁ (s + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have hqr : q ≤ r₁ := hqm.trans (min_le_left _ _)
      rw [Nat.descFactorial_of_lt (by omega : a < r₁ + (s + 1) - q), mul_zero]

private lemma complexHermite1D_eq_sum_range_right (a b : ℕ) (z : ℂ) :
    complexHermite1D a b z = ∑ r ∈ Finset.range (b + 1),
      ((-1 : ℂ) ^ r * (b.choose r : ℂ) * (a.descFactorial r : ℂ)) *
        z ^ (a - r) * (starRingEnd ℂ z) ^ (b - r) := by
  have hterm : ∀ r : ℕ, (r.factorial : ℂ) * (a.choose r : ℂ) = (a.descFactorial r : ℂ) := fun r ↦ by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose a r).symm
  rw [complexHermite1D_apply]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right a b))) ?_).trans
    (Finset.sum_congr rfl fun r _ ↦ by
      linear_combination (-1 : ℂ) ^ r * (b.choose r : ℂ) * z ^ (a - r) *
        (starRingEnd ℂ z) ^ (b - r) * hterm r)
  intro r hr hnot
  have hgt : a < r := by
    have := Finset.mem_range.mp hr; have := mt Finset.mem_range.mpr hnot; omega
  simp [Nat.choose_eq_zero_of_lt hgt]

private lemma hasSum_descFactorial_div_factorial_pow (M r₁ r₂ : ℕ) (h₁ : r₁ ≤ M) (h₂ : r₂ ≤ M)
    (u v : ℂ) :
    HasSum (fun a : ℕ ↦ ((a.descFactorial M : ℂ) / (a.factorial : ℂ)) *
        u ^ (a - r₁) * v ^ (a - r₂))
      (Complex.exp (u * v) * u ^ (M - r₁) * v ^ (M - r₂)) := by
  have hexp : HasSum (fun k : ℕ ↦ (u * v) ^ k / (k.factorial : ℂ)) (Complex.exp (u * v)) := by
    simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (u * v)
  have hmul := (hexp.mul_right (u ^ (M - r₁))).mul_right (v ^ (M - r₂))
  rw [← hasSum_nat_add_iff' M, Finset.sum_eq_zero fun a ha ↦ by
    rw [Nat.descFactorial_of_lt (Finset.mem_range.mp ha)]; simp, sub_zero]
  refine hmul.congr_fun fun k ↦ ?_
  have hfac : ((k + M).descFactorial M : ℂ) / ((k + M).factorial : ℂ) =
      ((k.factorial : ℂ))⁻¹ := by
    have h1 := Nat.factorial_mul_descFactorial (Nat.le_add_left M k)
    rw [Nat.add_sub_cancel] at h1
    have h1c : (k.factorial : ℂ) * ((k + M).descFactorial M : ℂ) = ((k + M).factorial : ℂ) := by
      exact_mod_cast h1
    have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hkm_ne : ((k + M).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (k + M).factorial_ne_zero
    rw [div_eq_iff hkm_ne, ← h1c, inv_mul_cancel_left₀ hk_ne]
  rw [hfac, show k + M - r₁ = k + (M - r₁) by omega, show k + M - r₂ = k + (M - r₂) by omega,
    pow_add u k (M - r₁), pow_add v k (M - r₂), mul_pow, div_eq_mul_inv]
  ring

private lemma sum_hermite_coeff_eq_eval_genLaguerre_zero (b : ℕ) (z w : ℂ) :
    ((b.factorial : ℂ))⁻¹ * ∑ r₁ ∈ Finset.range (b + 1), ∑ r₂ ∈ Finset.range (b + 1),
      ((-1 : ℂ) ^ r₁ * (b.choose r₁ : ℂ) * (starRingEnd ℂ z) ^ (b - r₁)) *
        ((-1 : ℂ) ^ r₂ * (b.choose r₂ : ℂ) * w ^ (b - r₂)) *
        ∑ q ∈ Finset.range (min r₁ r₂ + 1),
          ((r₁.choose q * r₂.choose q * q.factorial : ℕ) : ℂ) *
            z ^ (r₂ - q) * (starRingEnd ℂ w) ^ (r₁ - q) =
      (((Polynomial.genLaguerre ℝ 0 b).eval (‖z - w‖ ^ 2) : ℝ) : ℂ) := by
  let T : ℕ → ℕ → ℕ → ℂ := fun q r₁ r₂ ↦
    ((b.factorial : ℂ))⁻¹ * (((-1 : ℂ) ^ r₁ * (b.choose r₁ : ℂ) * (starRingEnd ℂ z) ^ (b - r₁)) *
      ((-1 : ℂ) ^ r₂ * (b.choose r₂ : ℂ) * w ^ (b - r₂)) *
      (((r₁.choose q * r₂.choose q * q.factorial : ℕ) : ℂ) *
        z ^ (r₂ - q) * (starRingEnd ℂ w) ^ (r₁ - q)))
  have hexp_inner : ((b.factorial : ℂ))⁻¹ * ∑ r₁ ∈ Finset.range (b + 1),
      ∑ r₂ ∈ Finset.range (b + 1),
        ((-1 : ℂ) ^ r₁ * (b.choose r₁ : ℂ) * (starRingEnd ℂ z) ^ (b - r₁)) *
          ((-1 : ℂ) ^ r₂ * (b.choose r₂ : ℂ) * w ^ (b - r₂)) *
          ∑ q ∈ Finset.range (min r₁ r₂ + 1),
            ((r₁.choose q * r₂.choose q * q.factorial : ℕ) : ℂ) *
              z ^ (r₂ - q) * (starRingEnd ℂ w) ^ (r₁ - q) =
      ∑ q ∈ Finset.range (b + 1), ∑ r₁ ∈ Finset.range (b + 1),
        ∑ r₂ ∈ Finset.range (b + 1), T q r₁ r₂ := by
    rw [Finset.mul_sum]
    have h1 : ∀ r₁ ∈ Finset.range (b + 1),
        ((b.factorial : ℂ))⁻¹ * ∑ r₂ ∈ Finset.range (b + 1),
          ((-1 : ℂ) ^ r₁ * (b.choose r₁ : ℂ) * (starRingEnd ℂ z) ^ (b - r₁)) *
            ((-1 : ℂ) ^ r₂ * (b.choose r₂ : ℂ) * w ^ (b - r₂)) *
            ∑ q ∈ Finset.range (min r₁ r₂ + 1),
              ((r₁.choose q * r₂.choose q * q.factorial : ℕ) : ℂ) *
                z ^ (r₂ - q) * (starRingEnd ℂ w) ^ (r₁ - q) =
        ∑ q ∈ Finset.range (b + 1), ∑ r₂ ∈ Finset.range (b + 1), T q r₁ r₂ := fun r₁ hr₁ ↦ by
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      have hmin_le : min r₁ r₂ + 1 ≤ b + 1 :=
        Nat.succ_le_succ ((min_le_left r₁ r₂).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)))
      refine (Finset.sum_subset (Finset.range_mono hmin_le) fun q _ hnot ↦ ?_).trans
        (Finset.sum_congr rfl fun _ _ ↦ rfl)
      have hgt : min r₁ r₂ < q := by have := mt Finset.mem_range.mpr hnot; omega
      rcases min_cases r₁ r₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [Nat.choose_eq_zero_of_lt (h ▸ hgt)]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rw [hexp_inner]
  have hq_eval : ∀ q ∈ Finset.range (b + 1),
      (∑ r₁ ∈ Finset.range (b + 1), ∑ r₂ ∈ Finset.range (b + 1), T q r₁ r₂) =
        (-1 : ℂ) ^ (b - q) * (b.choose (b - q) : ℂ) / ((b - q).factorial : ℂ) *
          (((‖z - w‖ ^ 2) ^ (b - q) : ℝ) : ℂ) := fun q hq ↦ by
    have hqb : q ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    let u₁ : ℕ → ℂ := fun r₁ ↦ (-1 : ℂ) ^ (r₁ - q) * ((b - q).choose (b - r₁) : ℂ) *
      (starRingEnd ℂ z) ^ (b - r₁) * (starRingEnd ℂ w) ^ (r₁ - q)
    let u₂ : ℕ → ℂ := fun r₂ ↦ (-1 : ℂ) ^ (r₂ - q) * ((b - q).choose (b - r₂) : ℂ) *
      w ^ (b - r₂) * z ^ (r₂ - q)
    let Cq : ℂ := (b.choose q : ℂ) * ((b - q).factorial : ℂ)⁻¹
    have hT_eq : ∀ r₁ ∈ Finset.range (b + 1), ∀ r₂ ∈ Finset.range (b + 1),
        T q r₁ r₂ = if q ≤ r₁ ∧ q ≤ r₂ then Cq * (u₁ r₁ * u₂ r₂) else 0 :=
      fun r₁ hr₁ r₂ hr₂ ↦ by
        have hr₁b : r₁ ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)
        have hr₂b : r₂ ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₂)
        by_cases h12 : q ≤ r₁ ∧ q ≤ r₂
        · rw [ite_eq_left h12]; dsimp only [T, u₁, u₂, Cq]
          have hc1 : (b.choose r₁ : ℂ) * (r₁.choose q : ℂ) =
              (b.choose q : ℂ) * ((b - q).choose (b - r₁) : ℂ) := by
            have h := Nat.choose_mul (n := b) (k := r₁) (s := q) h12.1
            rw [show r₁ - q = b - q - (b - r₁) by omega,
              Nat.choose_symm (Nat.sub_le_sub_left h12.1 b)] at h
            exact_mod_cast h
          have hc2 : (b.choose r₂ : ℂ) * (r₂.choose q : ℂ) =
              (b.choose q : ℂ) * ((b - q).choose (b - r₂) : ℂ) := by
            have h := Nat.choose_mul (n := b) (k := r₂) (s := q) h12.2
            rw [show r₂ - q = b - q - (b - r₂) by omega,
              Nat.choose_symm (Nat.sub_le_sub_left h12.2 b)] at h
            exact_mod_cast h
          have h2c : (b.choose q : ℂ) * (q.factorial : ℂ) * ((b - q).factorial : ℂ) =
              (b.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hqb
          have hbf : (b.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr b.factorial_ne_zero
          have hbqf : ((b - q).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (b - q).factorial_ne_zero
          have hcoeff : ((b.factorial : ℂ))⁻¹ * (b.choose r₁ : ℂ) * (b.choose r₂ : ℂ) *
              ((r₁.choose q * r₂.choose q * q.factorial : ℕ) : ℂ) =
              (b.choose q : ℂ) * ((b - q).factorial : ℂ)⁻¹ *
                ((b - q).choose (b - r₁) : ℂ) * ((b - q).choose (b - r₂) : ℂ) := by
            push_cast
            have hprod : ((b.choose r₁ : ℂ) * (r₁.choose q : ℂ)) *
                ((b.choose r₂ : ℂ) * (r₂.choose q : ℂ)) =
                ((b.choose q : ℂ) * ((b - q).choose (b - r₁) : ℂ)) *
                  ((b.choose q : ℂ) * ((b - q).choose (b - r₂) : ℂ)) := by rw [hc1, hc2]
            have hfac_eq : (b.choose q : ℂ) * ((b - q).choose (b - r₁) : ℂ) *
                  ((b - q).choose (b - r₂) : ℂ) * (b.factorial : ℂ) =
                (b.choose r₁ : ℂ) * (b.choose r₂ : ℂ) *
                  ((r₁.choose q : ℂ) * (r₂.choose q : ℂ) * (q.factorial : ℂ)) *
                  ((b - q).factorial : ℂ) := by
              calc (b.choose q : ℂ) * ((b - q).choose (b - r₁) : ℂ) *
                    ((b - q).choose (b - r₂) : ℂ) * (b.factorial : ℂ)
                  = (b.choose q : ℂ) * ((b - q).choose (b - r₁) : ℂ) *
                      ((b - q).choose (b - r₂) : ℂ) *
                      ((b.choose q : ℂ) * (q.factorial : ℂ) * ((b - q).factorial : ℂ)) := by
                        rw [h2c]
                _ = (((b.choose q : ℂ) * ((b - q).choose (b - r₁) : ℂ)) *
                      ((b.choose q : ℂ) * ((b - q).choose (b - r₂) : ℂ))) *
                      (q.factorial : ℂ) * ((b - q).factorial : ℂ) := by ring
                _ = (((b.choose r₁ : ℂ) * (r₁.choose q : ℂ)) *
                      ((b.choose r₂ : ℂ) * (r₂.choose q : ℂ))) *
                      (q.factorial : ℂ) * ((b - q).factorial : ℂ) := by rw [← hprod]
                _ = (b.choose r₁ : ℂ) * (b.choose r₂ : ℂ) *
                      ((r₁.choose q : ℂ) * (r₂.choose q : ℂ) * (q.factorial : ℂ)) *
                      ((b - q).factorial : ℂ) := by ring
            rw [eq_comm]; field_simp [hbf, hbqf]; linear_combination hfac_eq
          have hsign : (-1 : ℂ) ^ r₁ * (-1 : ℂ) ^ r₂ =
              (-1 : ℂ) ^ (r₁ - q) * (-1 : ℂ) ^ (r₂ - q) := by
            conv_lhs => rw [(Nat.sub_add_cancel h12.1).symm, (Nat.sub_add_cancel h12.2).symm]
            rw [pow_add, pow_add]
            have hqq : (-1 : ℂ) ^ q * (-1 : ℂ) ^ q = 1 := by
              rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
            linear_combination (-1 : ℂ) ^ (r₁ - q) * (-1 : ℂ) ^ (r₂ - q) * hqq
          calc ((b.factorial : ℂ))⁻¹ *
                (((-1 : ℂ) ^ r₁ * (b.choose r₁ : ℂ) * (starRingEnd ℂ z) ^ (b - r₁)) *
                  ((-1 : ℂ) ^ r₂ * (b.choose r₂ : ℂ) * w ^ (b - r₂)) *
                  (((r₁.choose q * r₂.choose q * q.factorial : ℕ) : ℂ) *
                    z ^ (r₂ - q) * (starRingEnd ℂ w) ^ (r₁ - q)))
              = ((-1 : ℂ) ^ r₁ * (-1 : ℂ) ^ r₂) *
                  (((b.factorial : ℂ))⁻¹ * (b.choose r₁ : ℂ) * (b.choose r₂ : ℂ) *
                    ((r₁.choose q * r₂.choose q * q.factorial : ℕ) : ℂ)) *
                  ((starRingEnd ℂ z) ^ (b - r₁) * (starRingEnd ℂ w) ^ (r₁ - q) *
                    w ^ (b - r₂) * z ^ (r₂ - q)) := by ring
            _ = (b.choose q : ℂ) * ((b - q).factorial : ℂ)⁻¹ *
                  (((-1 : ℂ) ^ (r₁ - q) * ((b - q).choose (b - r₁) : ℂ) *
                      (starRingEnd ℂ z) ^ (b - r₁) * (starRingEnd ℂ w) ^ (r₁ - q)) *
                    ((-1 : ℂ) ^ (r₂ - q) * ((b - q).choose (b - r₂) : ℂ) *
                      w ^ (b - r₂) * z ^ (r₂ - q))) := by rw [hsign, hcoeff]; ring
        · rw [ite_eq_right h12]; dsimp only [T]
          by_cases h1 : q ≤ r₁
          · simp [Nat.choose_eq_zero_of_lt (not_le.mp fun h2 ↦ h12 ⟨h1, h2⟩)]
          · simp [Nat.choose_eq_zero_of_lt (not_le.mp h1)]
    rw [Finset.sum_congr rfl fun r₁ hr₁ ↦ Finset.sum_congr rfl fun r₂ hr₂ ↦ hT_eq r₁ hr₁ r₂ hr₂]
    have hsum1 : ∑ r₁ ∈ Finset.Ico q (b + 1), u₁ r₁ =
        (starRingEnd ℂ z - starRingEnd ℂ w) ^ (b - q) := by
      rw [Finset.sum_Ico_eq_sum_range, sub_eq_neg_add, add_pow,
        show b + 1 - q = b - q + 1 by omega]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      dsimp only [u₁]
      rw [Nat.add_sub_cancel_left, show b - (q + k) = b - q - k by omega,
        Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
        neg_eq_neg_one_mul (starRingEnd ℂ w), mul_pow]; ring
    have hsum2 : ∑ r₂ ∈ Finset.Ico q (b + 1), u₂ r₂ = (-1 : ℂ) ^ (b - q) * (z - w) ^ (b - q) := by
      rw [Finset.sum_Ico_eq_sum_range,
        show (-1 : ℂ) ^ (b - q) * (z - w) ^ (b - q) = (-z + w) ^ (b - q) by
          rw [← mul_pow, show (-1 : ℂ) * (z - w) = -z + w by ring],
        add_pow, show b + 1 - q = b - q + 1 by omega]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      dsimp only [u₂]
      rw [Nat.add_sub_cancel_left, show b - (q + k) = b - q - k by omega,
        Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
        neg_eq_neg_one_mul z, mul_pow]; ring
    have hfactor : (∑ r₁ ∈ Finset.range (b + 1), ∑ r₂ ∈ Finset.range (b + 1),
        if q ≤ r₁ ∧ q ≤ r₂ then Cq * (u₁ r₁ * u₂ r₂) else 0) =
        Cq * ((∑ r₁ ∈ Finset.Ico q (b + 1), u₁ r₁) * (∑ r₂ ∈ Finset.Ico q (b + 1), u₂ r₂)) := by
      have hico_sub : Finset.Ico q (b + 1) ⊆ Finset.range (b + 1) :=
        fun r hr ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2
      have hsub1 : ∀ r₁ ∈ Finset.range (b + 1),
          (∑ r₂ ∈ Finset.range (b + 1),
            if q ≤ r₁ ∧ q ≤ r₂ then Cq * (u₁ r₁ * u₂ r₂) else 0) =
          if q ≤ r₁ then Cq * (u₁ r₁ * ∑ r₂ ∈ Finset.Ico q (b + 1), u₂ r₂) else 0 := fun r₁ _ ↦ by
        by_cases h1 : q ≤ r₁
        · rw [ite_eq_left h1, Finset.mul_sum, Finset.mul_sum]
          symm
          refine Finset.sum_subset_zero_on_sdiff hico_sub (fun r₂ hr₂ ↦ ?_)
            (fun r₂ hr₂ ↦ by rw [ite_eq_left ⟨h1, (Finset.mem_Ico.mp hr₂).1⟩])
          have hr₂' := Finset.mem_sdiff.mp hr₂
          have hnr₂ : ¬ q ≤ r₂ := fun hq2 ↦
            hr₂'.2 (Finset.mem_Ico.mpr ⟨hq2, Finset.mem_range.mp hr₂'.1⟩)
          simp [h1, hnr₂]
        · rw [ite_eq_right h1]; exact Finset.sum_eq_zero fun _ _ ↦ by simp [h1]
      rw [Finset.sum_congr rfl hsub1, Finset.sum_mul, Finset.mul_sum]
      symm
      refine Finset.sum_subset_zero_on_sdiff hico_sub (fun r₁ hr₁ ↦ ?_) (fun r₁ hr₁ ↦ by
        rw [ite_eq_left (Finset.mem_Ico.mp hr₁).1])
      have hr₁' := Finset.mem_sdiff.mp hr₁
      have hnr₁ : ¬ q ≤ r₁ := fun hq1 ↦
        hr₁'.2 (Finset.mem_Ico.mpr ⟨hq1, Finset.mem_range.mp hr₁'.1⟩)
      simp [hnr₁]
    rw [hfactor, hsum1, hsum2, ← map_sub,
      show ((starRingEnd ℂ (z - w)) ^ (b - q) * ((-1 : ℂ) ^ (b - q) * (z - w) ^ (b - q))) =
        (-1 : ℂ) ^ (b - q) * ((z - w) * starRingEnd ℂ (z - w)) ^ (b - q) by
        rw [mul_pow]; ring,
      Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow]
    dsimp only [Cq]
    rw [Nat.choose_symm hqb, div_eq_mul_inv]; ring
  rw [Finset.sum_congr rfl hq_eval, ← Finset.sum_range_reflect _ (b + 1),
    Polynomial.genLaguerre_def, Polynomial.eval_finsetSum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkb : k ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show b + 1 - 1 - k = b - k by omega, show b - (b - k) = k by omega, eval_mul, eval_C,
    eval_pow, eval_X, zero_add, Ring.choose_natCast, Nat.choose_symm hkb]
  push_cast; ring

/-- One-dimensional reproducing-kernel summation identity:
$\sum_{a=0}^\infty h_{a,b}(z) \overline{h_{a,b}(w)} =
\pi^{-1} e^{z\overline{w}} L_b^{(0)}(|z - w|^2)$. -/
theorem hasSum_complexHermiteFun1D_mul_conj (b : ℕ) (z w : ℂ) :
    HasSum (fun a : ℕ ↦ complexHermiteFun1D a b z * starRingEnd ℂ (complexHermiteFun1D a b w))
      ((Real.pi : ℂ)⁻¹ * Complex.exp (z * starRingEnd ℂ w) *
        (((Polynomial.genLaguerre ℝ 0 b).eval (‖z - w‖ ^ 2) : ℝ) : ℂ)) := by
  have hpair : ∀ r₁ r₂ : ℕ,
      HasSum (fun a : ℕ ↦ (((a.descFactorial r₁ : ℂ) * (a.descFactorial r₂ : ℂ)) /
          (a.factorial : ℂ)) * z ^ (a - r₁) * (starRingEnd ℂ w) ^ (a - r₂))
        (Complex.exp (z * starRingEnd ℂ w) * ∑ q ∈ Finset.range (min r₁ r₂ + 1),
          ((r₁.choose q * r₂.choose q * q.factorial : ℕ) : ℂ) *
            z ^ (r₂ - q) * (starRingEnd ℂ w) ^ (r₁ - q)) := fun r₁ r₂ ↦ by
    have hq : ∀ q ∈ Finset.range (min r₁ r₂ + 1),
        HasSum (fun a : ℕ ↦ ((r₁.choose q * r₂.choose q * q.factorial : ℕ) : ℂ) *
            (((a.descFactorial (r₁ + r₂ - q) : ℂ) / (a.factorial : ℂ)) *
              z ^ (a - r₁) * (starRingEnd ℂ w) ^ (a - r₂)))
          (Complex.exp (z * starRingEnd ℂ w) *
            (((r₁.choose q * r₂.choose q * q.factorial : ℕ) : ℂ) *
              z ^ (r₂ - q) * (starRingEnd ℂ w) ^ (r₁ - q))) := fun q hq ↦ by
      have hqm : q ≤ min r₁ r₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have hqr₁ : q ≤ r₁ := hqm.trans (min_le_left _ _)
      have hqr₂ : q ≤ r₂ := hqm.trans (min_le_right _ _)
      have hs := (hasSum_descFactorial_div_factorial_pow (r₁ + r₂ - q) r₁ r₂
        (by omega) (by omega) z (starRingEnd ℂ w)).mul_left
        ((r₁.choose q * r₂.choose q * q.factorial : ℕ) : ℂ)
      rw [show r₁ + r₂ - q - r₁ = r₂ - q by omega,
        show r₁ + r₂ - q - r₂ = r₁ - q by omega] at hs
      simpa only [mul_assoc, mul_left_comm] using hs
    rw [Finset.mul_sum]
    refine (hasSum_sum hq).congr_fun fun a ↦ ?_
    have hlin : (a.descFactorial r₁ : ℂ) * (a.descFactorial r₂ : ℂ) =
        ∑ q ∈ Finset.range (min r₁ r₂ + 1),
          ((r₁.choose q * r₂.choose q * q.factorial : ℕ) : ℂ) *
            (a.descFactorial (r₁ + r₂ - q) : ℂ) := by
      exact_mod_cast descFactorial_mul_descFactorial_linearization a r₁ r₂
    rw [hlin, Finset.sum_div, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_r1 : ∀ r₁ ∈ Finset.range (b + 1),
      HasSum (fun a : ℕ ↦ ∑ r₂ ∈ Finset.range (b + 1),
          ((Real.pi : ℂ)⁻¹ * ((b.factorial : ℂ))⁻¹ *
            ((-1 : ℂ) ^ r₁ * (b.choose r₁ : ℂ) * (starRingEnd ℂ z) ^ (b - r₁)) *
            ((-1 : ℂ) ^ r₂ * (b.choose r₂ : ℂ) * w ^ (b - r₂))) *
          ((((a.descFactorial r₁ : ℂ) * (a.descFactorial r₂ : ℂ)) / (a.factorial : ℂ)) *
            z ^ (a - r₁) * (starRingEnd ℂ w) ^ (a - r₂)))
        (∑ r₂ ∈ Finset.range (b + 1),
          ((Real.pi : ℂ)⁻¹ * ((b.factorial : ℂ))⁻¹ *
            ((-1 : ℂ) ^ r₁ * (b.choose r₁ : ℂ) * (starRingEnd ℂ z) ^ (b - r₁)) *
            ((-1 : ℂ) ^ r₂ * (b.choose r₂ : ℂ) * w ^ (b - r₂))) *
          (Complex.exp (z * starRingEnd ℂ w) * ∑ q ∈ Finset.range (min r₁ r₂ + 1),
            ((r₁.choose q * r₂.choose q * q.factorial : ℕ) : ℂ) *
              z ^ (r₂ - q) * (starRingEnd ℂ w) ^ (r₁ - q))) :=
    fun r₁ _ ↦ hasSum_sum fun r₂ _ ↦ (hpair r₁ r₂).mul_left _
  have htot := hasSum_sum hsum_r1
  have hrhs : (∑ r₁ ∈ Finset.range (b + 1), ∑ r₂ ∈ Finset.range (b + 1),
      ((Real.pi : ℂ)⁻¹ * ((b.factorial : ℂ))⁻¹ *
        ((-1 : ℂ) ^ r₁ * (b.choose r₁ : ℂ) * (starRingEnd ℂ z) ^ (b - r₁)) *
        ((-1 : ℂ) ^ r₂ * (b.choose r₂ : ℂ) * w ^ (b - r₂))) *
      (Complex.exp (z * starRingEnd ℂ w) * ∑ q ∈ Finset.range (min r₁ r₂ + 1),
        ((r₁.choose q * r₂.choose q * q.factorial : ℕ) : ℂ) *
          z ^ (r₂ - q) * (starRingEnd ℂ w) ^ (r₁ - q))) =
      (Real.pi : ℂ)⁻¹ * Complex.exp (z * starRingEnd ℂ w) *
        (((Polynomial.genLaguerre ℝ 0 b).eval (‖z - w‖ ^ 2) : ℝ) : ℂ) := by
    rw [← sum_hermite_coeff_eq_eval_genLaguerre_zero b z w, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r₁ _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r₂ _ ↦ by ring
  rw [hrhs] at htot
  refine htot.congr_fun fun a ↦ ?_
  have hpos : 0 < Real.pi * (a.factorial : ℝ) * (b.factorial : ℝ) :=
    mul_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr a.factorial_pos))
      (Nat.cast_pos.mpr b.factorial_pos)
  rw [complexHermiteFun1D_apply, complexHermiteFun1D_apply, map_div₀, Complex.conj_ofReal,
    div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le,
    complexHermite1D_eq_sum_range_right a b z, complexHermite1D_eq_sum_range_right a b w,
    map_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, RingHomCompTriple.comp_apply,
    RingHom.id_apply, Complex.ofReal_mul, Complex.ofReal_natCast, div_eq_mul_inv, mul_inv]
  ring

private lemma summable_norm_complexHermiteFun1D_mul_conj (b : ℕ) (z w : ℂ) :
    Summable fun a : ℕ ↦
      ‖complexHermiteFun1D a b z * starRingEnd ℂ (complexHermiteFun1D a b w)‖ := by
  have hsq : ∀ u : ℂ, Summable fun a : ℕ ↦ ‖complexHermiteFun1D a b u‖ ^ 2 := fun u ↦ by
    have hre := Complex.reCLM.summable (hasSum_complexHermiteFun1D_mul_conj b u u).summable
    refine hre.congr fun a ↦ ?_
    change (complexHermiteFun1D a b u * starRingEnd ℂ (complexHermiteFun1D a b u)).re = _
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ ?_)
    (((hsq z).add (hsq w)).mul_left (1 / 2 : ℝ))
  rw [norm_mul, RingHomIsometric.norm_map]
  have hnn := sq_nonneg (‖complexHermiteFun1D a b z‖ - ‖complexHermiteFun1D a b w‖)
  linarith

/-- Multivariate summation over $\alpha \in \mathbb{N}^n$ for fixed $\beta \in \mathbb{N}^n$. -/
theorem hasSum_complexHermiteFun_mul_conj_alpha {n : ℕ} (β : Fin n → ℕ)
    (z w : EuclideanSpace ℂ (Fin n)) :
    HasSum (fun α : Fin n → ℕ ↦
        complexHermiteFun α β z * starRingEnd ℂ (complexHermiteFun α β w))
      (((Real.pi : ℂ) ^ n)⁻¹ * Complex.exp (askourInner z w) *
        ∏ j : Fin n, (((Polynomial.genLaguerre ℝ 0 (β j)).eval (‖z j - w j‖ ^ 2) : ℝ) : ℂ)) := by
  have hprod := TauCeti.hasSum_prod_of_summable_norm
    (f := fun (j : Fin n) (a : ℕ) ↦
      complexHermiteFun1D a (β j) (z j) * starRingEnd ℂ (complexHermiteFun1D a (β j) (w j)))
    (fun j ↦ hasSum_complexHermiteFun1D_mul_conj (β j) (z j) (w j))
    (fun j ↦ summable_norm_complexHermiteFun1D_mul_conj (β j) (z j) (w j))
  have hrhs : (∏ j : Fin n, ((Real.pi : ℂ)⁻¹ * Complex.exp (z j * starRingEnd ℂ (w j)) *
        (((Polynomial.genLaguerre ℝ 0 (β j)).eval (‖z j - w j‖ ^ 2) : ℝ) : ℂ))) =
      ((Real.pi : ℂ) ^ n)⁻¹ * Complex.exp (askourInner z w) *
        ∏ j : Fin n, (((Polynomial.genLaguerre ℝ 0 (β j)).eval (‖z j - w j‖ ^ 2) : ℝ) : ℂ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, inv_pow, ← Complex.exp_sum, askourInner_apply]
  rw [hrhs] at hprod
  exact hprod.congr_fun fun α ↦ by
    rw [complexHermiteFun_apply, complexHermiteFun_apply, map_prod, Finset.prod_mul_distrib]

/-- Reproducing-kernel expansion of $K_m(z, w)$ in the multivariate complex Hermite basis for
$n \ge 1$:
$\sum_{|\beta|=m} \sum_{\alpha \in \mathbb{N}^n} h_{\alpha,\beta}(z) \overline{h_{\alpha,\beta}(w)}
  = K_m(z, w)$. -/
theorem hasSum_complexHermiteFun_generalizedBargmannKernel {n : ℕ} [NeZero n] (m : ℕ)
    (z w : EuclideanSpace ℂ (Fin n)) :
    HasSum (fun p : {β : Fin n → ℕ // ∑ j : Fin n, β j = m} × (Fin n → ℕ) ↦
        complexHermiteFun p.2 p.1.1 z * starRingEnd ℂ (complexHermiteFun p.2 p.1.1 w))
      (generalizedBargmannKernel n m z w) := by
  let S : Finset (Fin n → ℕ) :=
    (Fintype.piFinset fun _ : Fin n ↦ Finset.range (m + 1)).filter
      (fun β : Fin n → ℕ ↦ ∑ j : Fin n, β j = m)
  have hmem_S : ∀ β : Fin n → ℕ, β ∈ S ↔ ∑ j : Fin n, β j = m := fun β ↦ by
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun h ↦ h.2, fun hsum ↦ ⟨fun j ↦ Finset.mem_range.mpr ?_, hsum⟩⟩
    have hj := Finset.single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    omega
  let eS : {β : Fin n → ℕ // ∑ j : Fin n, β j = m} ≃ ↥S :=
    Equiv.subtypeEquiv (Equiv.refl _) fun β ↦ (hmem_S β).symm
  have hnorm_sum : ∑ j : Fin n, ‖z j - w j‖ ^ 2 = ‖z - w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  have hlag := Polynomial.eval_genLaguerre_sum_zero_param (K := ℝ) (n := n) m
    (fun j : Fin n ↦ ‖z j - w j‖ ^ 2)
  rw [hnorm_sum] at hlag
  have hsub_sum : (∑ b : ↥S,
      (((Real.pi : ℂ) ^ n)⁻¹ * Complex.exp (askourInner z w) *
        ∏ j : Fin n,
          (((Polynomial.genLaguerre ℝ 0 (b.1 j)).eval (‖z j - w j‖ ^ 2) : ℝ) : ℂ))) =
      generalizedBargmannKernel n m z w := by
    rw [← Finset.mul_sum, generalizedBargmannKernel_apply_natSub, hlag, Complex.ofReal_sum,
      ← Finset.sum_coe_sort (s := S) (f := fun β : Fin n → ℕ ↦
        ((∏ j : Fin n, (Polynomial.genLaguerre ℝ 0 (β j)).eval (‖z j - w j‖ ^ 2) : ℝ) : ℂ))]
    congr 1
    exact Finset.sum_congr rfl fun b _ ↦ (Complex.ofReal_prod _ _).symm
  have hrow_norm : ∀ b : ↥S,
      Summable fun α : Fin n → ℕ ↦
        ‖complexHermiteFun α b.1 z * starRingEnd ℂ (complexHermiteFun α b.1 w)‖ := fun b ↦ by
    have h := TauCeti.summable_norm_prod_of_summable_norm (R := ℂ) (ι := Fin n) (β := ℕ)
      (f := fun j a ↦
        complexHermiteFun1D a (b.1 j) (z j) * starRingEnd ℂ (complexHermiteFun1D a (b.1 j) (w j)))
      (fun j ↦ summable_norm_complexHermiteFun1D_mul_conj (b.1 j) (z j) (w j))
    refine h.congr fun α ↦ ?_
    rw [complexHermiteFun_apply, complexHermiteFun_apply, map_prod, Finset.prod_mul_distrib]
  have hprod_sum : Summable fun p : ↥S × (Fin n → ℕ) ↦
      complexHermiteFun p.2 p.1.1 z * starRingEnd ℂ (complexHermiteFun p.2 p.1.1 w) := by
    refine Summable.of_norm ?_
    rw [← (Equiv.sigmaEquivProd _ _).summable_iff]
    exact (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mpr
      ⟨hrow_norm, (hasSum_fintype _).summable⟩
  have hS : HasSum (fun p : ↥S × (Fin n → ℕ) ↦
      complexHermiteFun p.2 p.1.1 z * starRingEnd ℂ (complexHermiteFun p.2 p.1.1 w))
      (generalizedBargmannKernel n m z w) := by
    rw [← hsub_sum]
    exact hprod_sum.hasSum_iff.mpr <| by
      rw [hprod_sum.tsum_prod' fun b ↦ (hasSum_complexHermiteFun_mul_conj_alpha b.1 z w).summable,
        tsum_fintype]
      exact Finset.sum_congr rfl fun b _ ↦ (hasSum_complexHermiteFun_mul_conj_alpha b.1 z w).tsum_eq
  exact (eS.prodCongr (Equiv.refl (Fin n → ℕ))).hasSum_iff.mpr hS


end Papers.arxiv_1210_7734
