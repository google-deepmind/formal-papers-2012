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

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_1210_7734.MagneticBerezin

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.InnerProductSpace.L2.Pi
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Complex Hermite Polynomials and Complete Orthonormal Basis

Constructs the complete orthonormal complex Hermite Hilbert basis `complexHermiteHilbertBasis n`
of $L^2(\mathbb{C}^n, e^{-\|z\|^2} d\nu(z))$ (`arXiv:1210.7734v1`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1210_7734

open MeasureTheory Polynomial InnerProductSpace Filter
open Complex (I)
open scoped ENNReal NNReal ContDiff Topology

/-! ### 1. Complex Hermite Polynomials and Complete Orthonormal Basis -/

/-- One-dimensional complex Hermite polynomial
$H_{a,b}(z) = \sum_{r=0}^{\min(a,b)} (-1)^r r! \binom{a}{r} \binom{b}{r} z^{a-r} \overline{z}^{b-r}$
on $\mathbb{C}$. -/
noncomputable def complexHermite1D (a b : ℕ) (z : ℂ) : ℂ :=
  ∑ r ∈ Finset.range (min a b + 1),
    ((-1 : ℂ) ^ r * (r.factorial : ℂ) * (a.choose r : ℂ) * (b.choose r : ℂ)) *
      z ^ (a - r) * (starRingEnd ℂ z) ^ (b - r)

theorem complexHermite1D_def (a b : ℕ) :
    complexHermite1D a b = fun z ↦ ∑ r ∈ Finset.range (min a b + 1),
      ((-1 : ℂ) ^ r * (r.factorial : ℂ) * (a.choose r : ℂ) * (b.choose r : ℂ)) *
        z ^ (a - r) * (starRingEnd ℂ z) ^ (b - r) := by rfl

@[grind =]
theorem complexHermite1D_apply (a b : ℕ) (z : ℂ) :
    complexHermite1D a b z = ∑ r ∈ Finset.range (min a b + 1),
      ((-1 : ℂ) ^ r * (r.factorial : ℂ) * (a.choose r : ℂ) * (b.choose r : ℂ)) *
        z ^ (a - r) * (starRingEnd ℂ z) ^ (b - r) := by rfl

@[simp, grind =]
theorem complexHermite1D_zero_zero (z : ℂ) : complexHermite1D 0 0 z = 1 := by
  simp [complexHermite1D_apply]

/-- Conjugate symmetry $\overline{H_{a,b}(z)} = H_{b,a}(z)$. -/
theorem conj_complexHermite1D (a b : ℕ) (z : ℂ) :
    starRingEnd ℂ (complexHermite1D a b z) = complexHermite1D b a z := by
  rw [complexHermite1D_apply, complexHermite1D_apply, min_comm a b, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, RingHomCompTriple.comp_apply,
    RingHom.id_apply]; ring

/-- Normalized one-dimensional complex Hermite basis function
$h_{a,b}(z) = H_{a,b}(z) / \sqrt{\pi \, a! \, b!}$ in $L^2(\mathbb{C}, e^{-|z|^2} d\nu)$. -/
noncomputable def complexHermiteFun1D (a b : ℕ) (z : ℂ) : ℂ :=
  complexHermite1D a b z / ((Real.sqrt (Real.pi * (a.factorial : ℝ) * (b.factorial : ℝ)) : ℝ) : ℂ)

theorem complexHermiteFun1D_def (a b : ℕ) :
    complexHermiteFun1D a b = fun z ↦ complexHermite1D a b z /
      ((Real.sqrt (Real.pi * (a.factorial : ℝ) * (b.factorial : ℝ)) : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem complexHermiteFun1D_apply (a b : ℕ) (z : ℂ) :
    complexHermiteFun1D a b z = complexHermite1D a b z /
      ((Real.sqrt (Real.pi * (a.factorial : ℝ) * (b.factorial : ℝ)) : ℝ) : ℂ) := by rfl

/-- Normalized multivariate complex Hermite basis function
$h_{\alpha,\beta}(z) = \prod_{j=1}^n h_{\alpha_j, \beta_j}(z_j)$ on $\mathbb{C}^n$. -/
noncomputable def complexHermiteFun {n : ℕ} (α β : Fin n → ℕ)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∏ j : Fin n, complexHermiteFun1D (α j) (β j) (z j)

theorem complexHermiteFun_def {n : ℕ} (α β : Fin n → ℕ) :
    complexHermiteFun α β = fun z ↦ ∏ j : Fin n, complexHermiteFun1D (α j) (β j) (z j) := by rfl

@[simp, grind =]
theorem complexHermiteFun_apply {n : ℕ} (α β : Fin n → ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    complexHermiteFun α β z = ∏ j : Fin n, complexHermiteFun1D (α j) (β j) (z j) := by rfl

/-- Generalized Laguerre representation $H_{a,b}(z) = (-1)^b b! z^{a-b} L_b^{(a-b)}(|z|^2)$ for
$b \le a$. -/
theorem complexHermite1D_eq_genLaguerre_of_le {a b : ℕ} (hba : b ≤ a) (z : ℂ) :
    complexHermite1D a b z = (-1 : ℂ) ^ b * (b.factorial : ℂ) * z ^ (a - b) *
      (((Polynomial.genLaguerre ℝ ((a - b : ℕ) : ℝ) b).eval (‖z‖ ^ 2) : ℝ) : ℂ) := by
  rw [complexHermite1D_apply, min_eq_right hba, ← Finset.sum_range_reflect _ (b + 1),
    Polynomial.genLaguerre_def, Polynomial.eval_finsetSum, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkb : k ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show b + 1 - 1 - k = b - k by omega, eval_mul, eval_C, eval_pow, eval_X,
    show Ring.choose (((a - b : ℕ) : ℝ) + (b : ℝ)) (b - k) = (a.choose (b - k) : ℝ) by
      rw [← Nat.cast_add, Nat.sub_add_cancel hba, Ring.choose_natCast]]
  have hfac : ((b - k).factorial : ℂ) * (b.choose (b - k) : ℂ) =
      (b.factorial : ℂ) / (k.factorial : ℂ) := by
    rw [eq_div_iff (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le b k)
    rw [Nat.sub_sub_self hkb] at h
    exact_mod_cast (by linarith [h] : (b - k).factorial * b.choose (b - k) * k.factorial =
      b.factorial)
  have hsign : (-1 : ℂ) ^ (b - k) = (-1 : ℂ) ^ b * (-1 : ℂ) ^ k := by
    have h1 : (-1 : ℂ) ^ b = (-1 : ℂ) ^ (b - k) * (-1 : ℂ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkb]
    have h2 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc (-1 : ℂ) ^ (b - k) = (-1 : ℂ) ^ (b - k) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) := by rw [h2]; ring
      _ = (-1 : ℂ) ^ b * (-1 : ℂ) ^ k := by rw [← mul_assoc, ← h1]
  have hpow : z ^ (a - (b - k)) * (starRingEnd ℂ z) ^ (b - (b - k)) =
      z ^ (a - b) * (((‖z‖ ^ 2) ^ k : ℝ) : ℂ) := by
    rw [show a - (b - k) = a - b + k by omega, show b - (b - k) = k by omega, pow_add, mul_assoc,
      ← mul_pow, Complex.mul_conj', Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_pow]
  rw [hsign, mul_assoc _ (z ^ _) _, hpow]; push_cast
  linear_combination (-1 : ℂ) ^ b * (-1 : ℂ) ^ k * (a.choose (b - k) : ℂ) * z ^ (a - b) *
    ((‖z‖ : ℂ) ^ 2) ^ k * hfac

/-- Generalized Laguerre representation
$H_{a,b}(z) = (-1)^a a! \overline{z}^{b-a} L_a^{(b-a)}(|z|^2)$ for $a \le b$. -/
theorem complexHermite1D_eq_genLaguerre_of_ge {a b : ℕ} (hab : a ≤ b) (z : ℂ) :
    complexHermite1D a b z = (-1 : ℂ) ^ a * (a.factorial : ℂ) * (starRingEnd ℂ z) ^ (b - a) *
      (((Polynomial.genLaguerre ℝ ((b - a : ℕ) : ℝ) a).eval (‖z‖ ^ 2) : ℝ) : ℂ) := by
  rw [← conj_complexHermite1D b a z, complexHermite1D_eq_genLaguerre_of_le hab z]; simp

private noncomputable def complexHermiteRadial (a b : ℕ) (r : ℝ) : ℝ :=
  (-1 : ℝ) ^ min a b * ((min a b).factorial : ℝ) * r ^ (max a b - min a b) *
    (Polynomial.genLaguerre ℝ ((max a b - min a b : ℕ) : ℝ) (min a b)).eval (r ^ 2)

private lemma complexHermite1D_polar (a b : ℕ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    complexHermite1D a b ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) =
      (complexHermiteRadial a b r : ℂ) *
        Complex.exp ((((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * ((θ : ℂ) * I)) := by
  have hr_eq : complexHermite1D a b (r : ℂ) = (complexHermiteRadial a b r : ℂ) := by
    have hnorm : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by rw [Complex.norm_real, Real.norm_of_nonneg hr]
    rcases le_total b a with hba | hab
    · rw [complexHermite1D_eq_genLaguerre_of_le hba, hnorm]
      simp [complexHermiteRadial, min_eq_right hba, max_eq_left hba]
    · rw [complexHermite1D_eq_genLaguerre_of_ge hab, hnorm]
      simp [complexHermiteRadial, min_eq_left hab, max_eq_right hab]
  rw [← hr_eq, complexHermite1D_apply, complexHermite1D_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s ≤ min a b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hconj : starRingEnd ℂ ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) =
      (r : ℂ) * Complex.exp (-((θ : ℂ) * I)) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; simp
  rw [hconj, Complex.conj_ofReal, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hexp : Complex.exp (((a - s : ℕ) : ℂ) * ((θ : ℂ) * I)) *
      Complex.exp (((b - s : ℕ) : ℂ) * -((θ : ℂ) * I)) =
      Complex.exp ((((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * ((θ : ℂ) * I)) := by
    rw [← Complex.exp_add]; congr 1
    have hz : ((a - s : ℕ) : ℤ) - ((b - s : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := by
      have := hs_le.trans (min_le_left a b); have := hs_le.trans (min_le_right a b); omega
    have hdiff : ((a - s : ℕ) : ℂ) - ((b - s : ℕ) : ℂ) = (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) := by
      exact_mod_cast hz
    linear_combination ((θ : ℂ) * I) * hdiff
  linear_combination ((-1 : ℂ) ^ s * (s.factorial : ℂ) * (a.choose s : ℂ) * (b.choose s : ℂ)) *
    (r : ℂ) ^ (a - s) * (r : ℂ) ^ (b - s) * hexp

private lemma integral_exp_int_mul_Ioo_pi (k : ℤ) :
    (∫ θ in Set.Ioo (-Real.pi) Real.pi, Complex.exp ((k : ℂ) * ((θ : ℂ) * I))) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases hk : k = 0
  · subst hk; simp [sub_neg_eq_add, two_mul]
  · rw [ite_eq_right hk]
    have hkI : (k : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    let F : ℝ → ℂ := fun θ ↦ Complex.exp ((k : ℂ) * ((θ : ℂ) * I)) / ((k : ℂ) * I)
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp ((k : ℂ) * ((θ : ℂ) * I))) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (k : ℂ) * ((t : ℂ) * I)) ((k : ℂ) * I) θ := by
        simpa [mul_assoc] using ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const I).const_mul
          (k : ℂ)
      exact (h1.cexp.div_const ((k : ℂ) * I)).congr_deriv (mul_div_cancel_right₀ _ hkI)
    have hcont : Continuous fun θ : ℝ ↦ Complex.exp ((k : ℂ) * ((θ : ℂ) * I)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have h2 : Complex.exp ((k : ℂ) * (2 * (Real.pi : ℂ) * I)) = 1 := by
      rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    have hper : Complex.exp ((k : ℂ) * ((Real.pi : ℂ) * I)) =
        Complex.exp ((k : ℂ) * ((-Real.pi : ℝ) * I)) := by
      rw [show (k : ℂ) * ((Real.pi : ℂ) * I) =
          (k : ℂ) * ((-Real.pi : ℝ) * I) + (k : ℂ) * (2 * (Real.pi : ℂ) * I) by push_cast; ring,
        Complex.exp_add, h2, mul_one]
    simp [F, hper]

private lemma integral_radial_complexHermite {a₁ b₁ a₂ b₂ : ℕ}
    (hdiff : (a₁ : ℤ) - (b₁ : ℤ) = (a₂ : ℤ) - (b₂ : ℤ)) :
    (∫ r in Set.Ioi (0 : ℝ),
      r * complexHermiteRadial a₁ b₁ r * complexHermiteRadial a₂ b₂ r * Real.exp (-r ^ 2)) =
      if a₁ = a₂ ∧ b₁ = b₂ then ((a₁.factorial : ℝ) * (b₁.factorial : ℝ)) / 2 else 0 := by
  have hsq_sub : ∀ g : ℝ → ℝ,
      (∫ r in Set.Ioi (0 : ℝ), r * g (r ^ 2)) = (1 / 2 : ℝ) * ∫ x in Set.Ioi (0 : ℝ), g x := by
    intro g
    have himg : (fun r : ℝ ↦ r ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext x; simp only [Set.mem_image, Set.mem_Ioi]
      exact ⟨fun ⟨r, hr, hrx⟩ ↦ hrx ▸ sq_pos_of_pos hr,
        fun hx ↦ ⟨Real.sqrt x, Real.sqrt_pos.mpr hx, Real.sq_sqrt hx.le⟩⟩
    have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun r _ ↦ by simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt)
      (fun r₁ hr₁ r₂ hr₂ h ↦ (sq_eq_sq₀ (Set.mem_Ioi.mp hr₁).le (Set.mem_Ioi.mp hr₂).le).mp h) g
    rw [himg] at hjac
    have hcongr : (∫ r in Set.Ioi (0 : ℝ), |2 * r| • g (r ^ 2)) =
        2 * ∫ r in Set.Ioi (0 : ℝ), r * g (r ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      rw [abs_of_pos (mul_pos two_pos (Set.mem_Ioi.mp hr)), smul_eq_mul, mul_assoc]
    linarith [hjac, hcongr]
  set d := max a₁ b₁ - min a₁ b₁
  have hd₂ : max a₂ b₂ - min a₂ b₂ = d := by omega
  set m₁ := min a₁ b₁; set m₂ := min a₂ b₂
  have hm_iff : (a₁ = a₂ ∧ b₁ = b₂) ↔ m₁ = m₂ := by omega
  have hd_gt : (-1 : ℝ) < (d : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
  let gLag : ℝ → ℝ := fun x ↦ (Polynomial.genLaguerre ℝ (d : ℝ) m₁).eval x *
    (Polynomial.genLaguerre ℝ (d : ℝ) m₂).eval x * (x ^ (d : ℝ) * Real.exp (-x))
  have hrew : (∫ r in Set.Ioi (0 : ℝ),
      r * complexHermiteRadial a₁ b₁ r * complexHermiteRadial a₂ b₂ r * Real.exp (-r ^ 2)) =
      ((-1 : ℝ) ^ m₁ * (m₁.factorial : ℝ) * (-1 : ℝ) ^ m₂ * (m₂.factorial : ℝ)) *
        ∫ r in Set.Ioi (0 : ℝ), r * gLag (r ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    dsimp only [complexHermiteRadial, gLag]
    rw [hd₂, Real.rpow_natCast, ← pow_mul, mul_comm 2 d, pow_mul]; ring
  rw [hrew, hsq_sub gLag]
  dsimp only [gLag]
  rw [Polynomial.integral_genLaguerre_mul hd_gt m₁ m₂]
  by_cases hm : m₁ = m₂
  · rw [ite_eq_left (hm_iff.mpr hm), ite_eq_left hm, ← hm]
    have hsign : (-1 : ℝ) ^ m₁ * (-1 : ℝ) ^ m₁ = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hmax : d + m₁ = max a₁ b₁ := Nat.sub_add_cancel min_le_max
    have hgamma : Real.Gamma ((d : ℝ) + (m₁ : ℝ) + 1) = ((max a₁ b₁).factorial : ℝ) := by
      have hcast : (d : ℝ) + (m₁ : ℝ) + 1 = ((max a₁ b₁ : ℕ) : ℝ) + 1 := by
        exact_mod_cast congrArg (· + 1) hmax
      rw [hcast, Real.Gamma_nat_eq_factorial]
    have hmin_max : (m₁.factorial : ℝ) * ((max a₁ b₁).factorial : ℝ) =
        (a₁.factorial : ℝ) * (b₁.factorial : ℝ) := by
      rcases le_total a₁ b₁ with hle | hge
      · simp [m₁, hle]
      · simp [m₁, hge, mul_comm]
    have hmf : (m₁.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m₁.factorial_ne_zero
    rw [hgamma]
    calc ((-1 : ℝ) ^ m₁ * (m₁.factorial : ℝ) * (-1 : ℝ) ^ m₁ * (m₁.factorial : ℝ)) *
          (1 / 2 * (((max a₁ b₁).factorial : ℝ) / (m₁.factorial : ℝ)))
        = ((-1 : ℝ) ^ m₁ * (-1 : ℝ) ^ m₁) *
            ((m₁.factorial : ℝ) * ((max a₁ b₁).factorial : ℝ)) / 2 := by field_simp [hmf]
      _ = ((a₁.factorial : ℝ) * (b₁.factorial : ℝ)) / 2 := by rw [hsign, one_mul, hmin_max]
  · rw [ite_eq_right (mt hm_iff.mp hm), ite_eq_right hm, mul_zero, mul_zero]

/-- Exact $L^2(\mathbb{C}, e^{-|z|^2} d\nu)$ orthogonality and squared norm of `complexHermite1D`:
$\int_{\mathbb{C}} \overline{H_{a_1,b_1}(z)} H_{a_2,b_2}(z) e^{-|z|^2} d\nu(z) =
\delta_{a_1,a_2} \delta_{b_1,b_2} \pi \, a_1! \, b_1!$. -/
theorem integral_conj_complexHermite1D_mul (a₁ b₁ a₂ b₂ : ℕ) :
    (∫ z : ℂ, starRingEnd ℂ (complexHermite1D a₁ b₁ z) * complexHermite1D a₂ b₂ z *
      (Real.exp (-‖z‖ ^ 2) : ℂ)) =
      if a₁ = a₂ ∧ b₁ = b₂ then
        ((Real.pi * (a₁.factorial : ℝ) * (b₁.factorial : ℝ) : ℝ) : ℂ)
      else 0 := by
  rw [← Complex.integral_comp_polarCoord_symm]
  have hcongr : (∫ p in polarCoord.target,
      p.1 • (starRingEnd ℂ (complexHermite1D a₁ b₁ (Complex.polarCoord.symm p)) *
        complexHermite1D a₂ b₂ (Complex.polarCoord.symm p) *
        (Real.exp (-‖Complex.polarCoord.symm p‖ ^ 2) : ℂ))) =
      ∫ p : ℝ × ℝ in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ((p.1 * complexHermiteRadial a₁ b₁ p.1 * complexHermiteRadial a₂ b₂ p.1 *
          Real.exp (-p.1 ^ 2) : ℝ) : ℂ) *
          Complex.exp ((((a₂ : ℤ) - b₂ - ((a₁ : ℤ) - b₁) : ℤ) : ℂ) * ((p.2 : ℂ) * I)) := by
    rw [polarCoord_target]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun ⟨r, θ⟩ hp ↦ ?_
    have hr : 0 < r := hp.1
    have hsymm : Complex.polarCoord.symm (r, θ) = (r : ℂ) * Complex.exp ((θ : ℂ) * I) := by
      rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]; simp
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
    dsimp only
    rw [hnorm, hsymm, complexHermite1D_polar a₁ b₁ hr.le θ, complexHermite1D_polar a₂ b₂ hr.le θ,
      map_mul, Complex.conj_ofReal, Complex.real_smul]
    have hexp : starRingEnd ℂ (Complex.exp ((((a₁ : ℤ) - (b₁ : ℤ) : ℤ) : ℂ) * ((θ : ℂ) * I))) *
        Complex.exp ((((a₂ : ℤ) - (b₂ : ℤ) : ℤ) : ℂ) * ((θ : ℂ) * I)) =
        Complex.exp ((((a₂ : ℤ) - b₂ - ((a₁ : ℤ) - b₁) : ℤ) : ℂ) * ((θ : ℂ) * I)) := by
      rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1; simp; ring
    simp only [Complex.ofReal_mul]
    linear_combination (r : ℂ) * (complexHermiteRadial a₁ b₁ r : ℂ) *
      (complexHermiteRadial a₂ b₂ r : ℂ) * (Real.exp (-r ^ 2) : ℂ) * hexp
  have hprod : (∫ p : ℝ × ℝ in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ((p.1 * complexHermiteRadial a₁ b₁ p.1 * complexHermiteRadial a₂ b₂ p.1 *
        Real.exp (-p.1 ^ 2) : ℝ) : ℂ) *
        Complex.exp ((((a₂ : ℤ) - b₂ - ((a₁ : ℤ) - b₁) : ℤ) : ℂ) * ((p.2 : ℂ) * I))) =
      (∫ r in Set.Ioi (0 : ℝ), ((r * complexHermiteRadial a₁ b₁ r * complexHermiteRadial a₂ b₂ r *
        Real.exp (-r ^ 2) : ℝ) : ℂ)) *
      (∫ θ in Set.Ioo (-Real.pi) Real.pi,
        Complex.exp ((((a₂ : ℤ) - b₂ - ((a₁ : ℤ) - b₁) : ℤ) : ℂ) * ((θ : ℂ) * I))) := by
    let f₁ : ℝ → ℂ := fun r ↦
      ((r * complexHermiteRadial a₁ b₁ r * complexHermiteRadial a₂ b₂ r *
        Real.exp (-r ^ 2) : ℝ) : ℂ)
    let f₂ : ℝ → ℂ := fun θ ↦
      Complex.exp ((((a₂ : ℤ) - b₂ - ((a₁ : ℤ) - b₁) : ℤ) : ℂ) * ((θ : ℂ) * I))
    change ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, f₁ p.1 * f₂ p.2 = _
    rw [Measure.volume_eq_prod,
      MeasureTheory.setIntegral_prod_mul f₁ f₂ (Set.Ioi (0 : ℝ)) (Set.Ioo (-Real.pi) Real.pi)]
  rw [hcongr, hprod, integral_exp_int_mul_Ioo_pi]
  have hr_int : (∫ r in Set.Ioi (0 : ℝ), ((r * complexHermiteRadial a₁ b₁ r *
      complexHermiteRadial a₂ b₂ r * Real.exp (-r ^ 2) : ℝ) : ℂ)) =
      (((∫ r in Set.Ioi (0 : ℝ), r * complexHermiteRadial a₁ b₁ r *
        complexHermiteRadial a₂ b₂ r * Real.exp (-r ^ 2)) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hr_int]
  by_cases hdiff : (a₂ : ℤ) - b₂ - ((a₁ : ℤ) - b₁) = 0
  · rw [ite_eq_left hdiff, integral_radial_complexHermite (by omega)]
    by_cases heq : a₁ = a₂ ∧ b₁ = b₂
    · rw [ite_eq_left heq, ite_eq_left heq]; push_cast; ring
    · rw [ite_eq_right heq, ite_eq_right heq, Complex.ofReal_zero, zero_mul]
  · rw [ite_eq_right hdiff, ite_eq_right (by rintro ⟨rfl, rfl⟩; exact hdiff (sub_self _)), mul_zero]

/-! #### 1D & Multivariate Hilbert Basis Construction -/

private noncomputable abbrev gaussianMeasure1D : Measure ℂ :=
  volume.withDensity fun z : ℂ ↦ ENNReal.ofReal (Real.exp (-‖z‖ ^ 2))

private noncomputable def complexToFin1Equiv : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 1) where
  toFun c := WithLp.toLp 2 fun _ : Fin 1 ↦ c
  invFun z := z 0
  left_inv _ := rfl
  right_inv z := by ext i; rw [Subsingleton.elim i 0]
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' _ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    rfl

private instance instIsFiniteMeasureGaussianMeasure1D : IsFiniteMeasure gaussianMeasure1D := ⟨by
  have hint : Integrable (fun z : ℂ ↦ Real.exp (-‖z‖ ^ 2)) volume := by
    have hmp := (MeasurePreserving.integrable_comp_emb complexToFin1Equiv.measurePreserving
      complexToFin1Equiv.toHomeomorph.measurableEmbedding
      (g := fun w : EuclideanSpace ℂ (Fin 1) ↦ Real.exp (-‖w‖ ^ 2))).mpr
      (integrable_exp_neg_norm_sq 1)
    refine hmp.congr (Eventually.of_forall fun z ↦ ?_)
    simp [complexToFin1Equiv.norm_map]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact ENNReal.ofReal_lt_top⟩

private lemma pow_mul_exp_neg_le (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    s ^ k * Real.exp (-s) ≤ (2 * ((k : ℝ) + 1)) ^ k * Real.exp (-(1 / 2) * s) := by
  have hc : 0 < 2 * ((k : ℝ) + 1) := by positivity
  have h1 : (s / (2 * ((k : ℝ) + 1))) ^ k ≤ Real.exp (s / 2) := by
    calc (s / (2 * ((k : ℝ) + 1))) ^ k
        ≤ (Real.exp (s / (2 * ((k : ℝ) + 1)))) ^ k := pow_le_pow_left₀ (div_nonneg hs hc.le)
            ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) k
      _ = Real.exp ((k : ℝ) * (s / (2 * ((k : ℝ) + 1)))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (s / 2) := Real.exp_le_exp.mpr <| by
          rw [mul_div_assoc', div_le_div_iff₀ hc two_pos]; nlinarith
  rw [div_pow, div_le_iff₀ (pow_pos hc k)] at h1
  calc s ^ k * Real.exp (-s) ≤ (Real.exp (s / 2) * (2 * ((k : ℝ) + 1)) ^ k) * Real.exp (-s) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (2 * ((k : ℝ) + 1)) ^ k * Real.exp (-(1 / 2) * s) := by
        rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma integrable_norm_pow_complexGaussianMeasure (n k : ℕ) :
    Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦ (‖z‖ ^ 2) ^ k) (complexGaussianMeasure n) := by
  rw [integrable_complexGaussianMeasure_iff]
  refine ((integrable_exp_neg_mul_norm_sq (n := n) (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    ((2 * ((k : ℝ) + 1)) ^ k)).mono'
    (((Real.continuous_exp.comp (continuous_norm.pow 2).neg).mul
      ((continuous_norm.pow 2).pow k)).aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ ?_)
  have hnn : 0 ≤ Real.exp (-‖z‖ ^ 2) * (‖z‖ ^ 2) ^ k :=
    mul_nonneg (Real.exp_pos _).le (pow_nonneg (sq_nonneg _) k)
  rw [smul_eq_mul, Real.norm_of_nonneg hnn, mul_comm]
  exact pow_mul_exp_neg_le k (sq_nonneg ‖z‖)

private lemma memLp_monomial1D (a b : ℕ) :
    MemLp (fun z : ℂ ↦ z ^ a * (starRingEnd ℂ z) ^ b) 2 gaussianMeasure1D := by
  have hcont : Continuous (fun z : ℂ ↦ z ^ a * (starRingEnd ℂ z) ^ b) := by fun_prop
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  let w : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Real.exp (-‖z‖ ^ 2))
  have hw : Measurable w :=
    (Real.continuous_exp.comp (continuous_norm.pow 2).neg).measurable.ennreal_ofReal
  change Integrable (fun x : ℂ ↦ ‖x ^ a * (starRingEnd ℂ x) ^ b‖ ^ 2) (volume.withDensity w)
  rw [integrable_withDensity_iff_integrable_smul' hw
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hmp := (MeasurePreserving.integrable_comp_emb complexToFin1Equiv.measurePreserving
    complexToFin1Equiv.toHomeomorph.measurableEmbedding
    (g := fun y : EuclideanSpace ℂ (Fin 1) ↦ Real.exp (-‖y‖ ^ 2) • (‖y‖ ^ 2) ^ (a + b))).mpr
    (integrable_complexGaussianMeasure_iff.mp
      (integrable_norm_pow_complexGaussianMeasure 1 (a + b)))
  refine hmp.congr (Eventually.of_forall fun z ↦ ?_)
  dsimp only [Function.comp_apply, w]
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, complexToFin1Equiv.norm_map, smul_eq_mul,
    smul_eq_mul, norm_mul, norm_pow, norm_pow, RingHomIsometric.norm_map, ← pow_add, ← pow_mul,
    ← pow_mul, mul_comm 2 (a + b)]

private lemma memLp_complexHermiteFun1D (a b : ℕ) :
    MemLp (complexHermiteFun1D a b) 2 gaussianMeasure1D := by
  have hsum : MemLp (complexHermite1D a b) 2 gaussianMeasure1D := by
    rw [complexHermite1D_def]
    refine memLp_finsetSum _ fun r _ ↦ ?_
    refine ((memLp_monomial1D (a - r) (b - r)).const_mul
      ((-1 : ℂ) ^ r * (r.factorial : ℂ) * (a.choose r : ℂ) * (b.choose r : ℂ))).ae_eq
      (Eventually.of_forall fun z ↦ by ring)
  have hdiv : complexHermiteFun1D a b =
      ((Real.sqrt (Real.pi * (a.factorial : ℝ) * (b.factorial : ℝ)) : ℝ) : ℂ)⁻¹ •
        complexHermite1D a b := by
    ext z; simp [complexHermiteFun1D_apply, div_eq_inv_mul]
  rw [hdiv]; exact hsum.const_smul _

private noncomputable abbrev hermiteLp1D (p : ℕ × ℕ) : Lp ℂ 2 gaussianMeasure1D :=
  (memLp_complexHermiteFun1D p.1 p.2).toLp (complexHermiteFun1D p.1 p.2)

private lemma orthonormal_hermiteLp1D : Orthonormal ℂ hermiteLp1D := by
  rw [orthonormal_iff_ite]; intro p q; rw [L2.inner_def]
  have hae : ∀ᵐ z ∂gaussianMeasure1D,
      ⟪(hermiteLp1D p : ℂ → ℂ) z, (hermiteLp1D q : ℂ → ℂ) z⟫_ℂ =
        starRingEnd ℂ (complexHermiteFun1D p.1 p.2 z) * complexHermiteFun1D q.1 q.2 z := by
    filter_upwards [MemLp.coeFn_toLp (memLp_complexHermiteFun1D p.1 p.2),
      MemLp.coeFn_toLp (memLp_complexHermiteFun1D q.1 q.2)] with z hpz hqz
    rw [hpz, hqz, RCLike.inner_apply]; ring
  rw [integral_congr_ae hae,
    integral_withDensity_eq_integral_toReal_smul (μ := volume)
      (f := fun z : ℂ ↦ ENNReal.ofReal (Real.exp (-‖z‖ ^ 2)))
      (Real.continuous_exp.comp (continuous_norm.pow 2).neg).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  set cp : ℝ := Real.sqrt (Real.pi * (p.1.factorial : ℝ) * (p.2.factorial : ℝ))
  set cq : ℝ := Real.sqrt (Real.pi * (q.1.factorial : ℝ) * (q.2.factorial : ℝ))
  have hrew : (∫ z : ℂ, (ENNReal.ofReal (Real.exp (-‖z‖ ^ 2))).toReal •
      (starRingEnd ℂ (complexHermiteFun1D p.1 p.2 z) * complexHermiteFun1D q.1 q.2 z)) =
      ((cp * cq : ℝ) : ℂ)⁻¹ * ∫ z : ℂ, starRingEnd ℂ (complexHermite1D p.1 p.2 z) *
        complexHermite1D q.1 q.2 z * (Real.exp (-‖z‖ ^ 2) : ℂ) := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul,
      complexHermiteFun1D_apply, complexHermiteFun1D_apply, map_div₀, Complex.conj_ofReal,
      Complex.ofReal_mul]; ring
  rw [hrew, integral_conj_complexHermite1D_mul]
  by_cases hpq : p = q
  · subst hpq; rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl]
    have hpos : 0 < Real.pi * (p.1.factorial : ℝ) * (p.2.factorial : ℝ) :=
      mul_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr p.1.factorial_pos))
        (Nat.cast_pos.mpr p.2.factorial_pos)
    rw [Real.mul_self_sqrt hpos.le]; exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')
  · rw [ite_eq_right (fun ⟨h1, h2⟩ ↦ hpq (Prod.ext h1 h2)), ite_eq_right hpq, mul_zero]

private noncomputable abbrev realGaussianMeasure : Measure ℝ :=
  volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x ^ 2))

private instance instIsFiniteMeasureRealGaussianMeasure : IsFiniteMeasure realGaussianMeasure := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (by simpa using integrable_exp_neg_mul_sq (b := (1 : ℝ)) one_pos)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact ENNReal.ofReal_lt_top⟩

private noncomputable def realGaussianHermiteBasis :
    HilbertBasis ℕ ℂ (Lp ℂ 2 realGaussianMeasure) :=
  (TauCeti.hermiteHilbertBasis ℂ).mapₗᵢ
    (TauCeti.weightL2Isometry ℂ volume (fun x : ℝ ↦ Real.exp (-x ^ 2))
      (Eventually.of_forall fun _ ↦ Real.exp_pos _)
      (Real.continuous_exp.comp (continuous_pow 2).neg).measurable.aemeasurable).symm

private lemma coeFn_realGaussianHermiteBasis (k : ℕ) :
    (realGaussianHermiteBasis k : ℝ → ℂ) =ᵐ[realGaussianMeasure] fun x : ℝ ↦
      (((TauCeti.hermiteDilated k).eval x /
        Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi) : ℝ) : ℂ) := by
  have hae_vol : (realGaussianHermiteBasis k : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦
      (((TauCeti.hermiteDilated k).eval x /
        Real.sqrt ((k.factorial : ℝ) * Real.sqrt Real.pi) : ℝ) : ℂ) := by
    rw [realGaussianHermiteBasis, HilbertBasis.mapₗᵢ_apply]
    have h1 := TauCeti.coeFn_weightL2Isometry_symm ℂ volume (fun x : ℝ ↦ Real.exp (-x ^ 2))
      (Eventually.of_forall fun _ ↦ Real.exp_pos _)
      (Real.continuous_exp.comp (continuous_pow 2).neg).measurable.aemeasurable
      (TauCeti.hermiteHilbertBasis ℂ k)
    have h2 : (TauCeti.hermiteHilbertBasis ℂ k : ℝ → ℂ) =ᵐ[volume]
        fun x : ℝ ↦ (TauCeti.hermiteFunction k x : ℂ) := by
      rw [TauCeti.coe_hermiteHilbertBasis]; exact TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) k
    filter_upwards [h1, h2] with x hx1 hx2
    have hsqrt : Real.sqrt (Real.exp (-x ^ 2)) = Real.exp (-(x ^ 2 / 2)) := by
      rw [show (-x ^ 2 : ℝ) = -(x ^ 2 / 2) + -(x ^ 2 / 2) by ring, Real.exp_add]
      exact Real.sqrt_mul_self (Real.exp_pos _).le
    have hexp_ne : Real.exp (-(x ^ 2 / 2)) ≠ 0 := (Real.exp_pos _).ne'
    rw [hx1, hx2, hsqrt, TauCeti.hermiteFunction_def, ← TauCeti.eval_hermiteDilated,
      Complex.real_smul, ← Complex.ofReal_mul]
    congr 1; field_simp [hexp_ne]
  exact (withDensity_absolutelyContinuous _ _).ae_eq hae_vol

private lemma orthogonal_hermiteLp1D_eq_bot :
    (Submodule.span ℂ (Set.range hermiteLp1D))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro h hh
  let W : Submodule ℂ (ℂ → ℂ) := Submodule.span ℂ {g | ∃ a b : ℕ, g = complexHermite1D a b}
  have hW_orth : ∀ g ∈ W, ∃ hg : MemLp g 2 gaussianMeasure1D, ⟪hg.toLp g, h⟫_ℂ = 0 := by
    intro g hg; refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨a, b, rfl⟩
      set s : ℂ := ((Real.sqrt (Real.pi * (a.factorial : ℝ) * (b.factorial : ℝ)) : ℝ) : ℂ)
      have hpos : 0 < Real.sqrt (Real.pi * (a.factorial : ℝ) * (b.factorial : ℝ)) :=
        Real.sqrt_pos.mpr (mul_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr a.factorial_pos))
          (Nat.cast_pos.mpr b.factorial_pos))
      have heq : complexHermite1D a b = s • complexHermiteFun1D a b := by
        ext z; rw [Pi.smul_apply, smul_eq_mul, complexHermiteFun1D_apply]; dsimp only [s]
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
      have hmem : MemLp (complexHermite1D a b) 2 gaussianMeasure1D :=
        heq ▸ (memLp_complexHermiteFun1D a b).const_smul s
      refine ⟨hmem, ?_⟩
      have hto : hmem.toLp (complexHermite1D a b) = s • hermiteLp1D (a, b) := by
        apply Lp.ext
        filter_upwards [hmem.coeFn_toLp, Lp.coeFn_smul s (hermiteLp1D (a, b)),
          (memLp_complexHermiteFun1D a b).coeFn_toLp] with z hz1 hz2 hz3
        rw [hz1, hz2, Pi.smul_apply, hz3, congr_fun heq z]; rfl
      rw [hto, inner_smul_left,
        (Submodule.mem_orthogonal _ _).mp hh _ (Submodule.subset_span ⟨(a, b), rfl⟩), mul_zero]
    · exact ⟨MemLp.zero, by simp⟩
    · rintro f₁ f₂ _ _ ⟨hf₁, h₁⟩ ⟨hf₂, h₂⟩
      exact ⟨hf₁.add hf₂, by rw [MemLp.toLp_add hf₁ hf₂, inner_add_left, h₁, h₂, add_zero]⟩
    · rintro c f _ ⟨hf, h₀⟩
      exact ⟨hf.const_smul c, by rw [MemLp.toLp_const_smul c hf, inner_smul_left, h₀, mul_zero]⟩
  let M : Submodule ℂ (ℂ → ℂ) :=
    Submodule.span ℂ {g | ∃ a b : ℕ, g = fun z : ℂ ↦ z ^ a * (starRingEnd ℂ z) ^ b}
  have hmon_W : ∀ N a b : ℕ, a + b = N → (fun z : ℂ ↦ z ^ a * (starRingEnd ℂ z) ^ b) ∈ W := by
    intro N; induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro a b hab
      have hsub : (fun z : ℂ ↦ z ^ a * (starRingEnd ℂ z) ^ b) = complexHermite1D a b -
          ∑ r ∈ Finset.range (min a b),
            ((-1 : ℂ) ^ (r + 1) * ((r + 1).factorial : ℂ) * (a.choose (r + 1) : ℂ) *
              (b.choose (r + 1) : ℂ)) •
              fun z : ℂ ↦ z ^ (a - (r + 1)) * (starRingEnd ℂ z) ^ (b - (r + 1)) := by
        ext z; rw [Pi.sub_apply, complexHermite1D_apply, Finset.sum_range_succ', Finset.sum_apply]
        simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [hsub]
      exact W.sub_mem (Submodule.subset_span ⟨a, b, rfl⟩) (W.sum_mem fun r hr ↦ W.smul_mem _
        (ih _ (by have := Finset.mem_range.mp hr; omega) _ _ rfl))
  have hMW : M ≤ W := Submodule.span_le.mpr fun _ ⟨a, b, hEq⟩ ↦ hEq ▸ hmon_W (a + b) a b rfl
  have hmul_M : ∀ {f₁ f₂ : ℂ → ℂ}, f₁ ∈ M → f₂ ∈ M → f₁ * f₂ ∈ M := by
    intro f₁ f₂ hf₁ hf₂
    refine Submodule.span_induction ?_ (by simp)
      (fun u₁ u₂ _ _ hu₁ hu₂ ↦ by rw [add_mul]; exact M.add_mem hu₁ hu₂)
      (fun c u _ hu ↦ by rw [smul_mul_assoc]; exact M.smul_mem c hu) hf₁
    rintro _ ⟨a₁, b₁, rfl⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun v₁ v₂ _ _ hv₁ hv₂ ↦ by rw [mul_add]; exact M.add_mem hv₁ hv₂)
      (fun c v _ hv ↦ by rw [mul_smul_comm]; exact M.smul_mem c hv) hf₂
    rintro _ ⟨a₂, b₂, rfl⟩
    exact Submodule.subset_span ⟨a₁ + a₂, b₁ + b₂, by ext z; simp [pow_add]; ring⟩
  have hpow_M : ∀ {f : ℂ → ℂ}, f ∈ M → ∀ p : ℕ, f ^ p ∈ M := fun {f} hf p ↦ by
    induction p with
    | zero => simpa using (Submodule.subset_span ⟨0, 0, by ext z; simp⟩ : (1 : ℂ → ℂ) ∈ M)
    | succ p ih => rw [pow_succ]; exact hmul_M ih hf
  have hre_M : (fun z : ℂ ↦ (z.re : ℂ)) ∈ M := by
    have heq : (fun z : ℂ ↦ (z.re : ℂ)) =
        (2⁻¹ : ℂ) • ((fun z : ℂ ↦ z) + fun z : ℂ ↦ starRingEnd ℂ z) := by
      ext z; rw [Complex.re_eq_add_conj]; simp [div_eq_inv_mul]
    exact heq ▸ M.smul_mem _ (M.add_mem (Submodule.subset_span ⟨1, 0, by ext z; simp⟩)
      (Submodule.subset_span ⟨0, 1, by ext z; simp⟩))
  have him_M : (fun z : ℂ ↦ (z.im : ℂ)) ∈ M := by
    have heq : (fun z : ℂ ↦ (z.im : ℂ)) =
        (-(I / 2)) • ((fun z : ℂ ↦ z) - fun z : ℂ ↦ starRingEnd ℂ z) := by
      ext z; rw [Complex.im_eq_sub_conj]; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [Complex.I_ne_zero]; linear_combination (z - starRingEnd ℂ z) * Complex.I_mul_I
    exact heq ▸ M.smul_mem _ (M.sub_mem (Submodule.subset_span ⟨1, 0, by ext z; simp⟩)
      (Submodule.subset_span ⟨0, 1, by ext z; simp⟩))
  have hpoly_M : ∀ (P : ℝ[X]) {φ : ℂ → ℂ}, φ ∈ M →
      (fun z : ℂ ↦ P.aeval (φ z)) ∈ M := fun P φ hφ ↦ by
    have heq : (fun z : ℂ ↦ P.aeval (φ z)) =
        ∑ p ∈ Finset.range (P.natDegree + 1), (P.coeff p : ℂ) • (φ ^ p) := by
      ext z; rw [Polynomial.aeval_eq_sum_range, Finset.sum_apply]; simp
    exact heq ▸ M.sum_mem fun p _ ↦ M.smul_mem _ (hpow_M hφ p)
  have horth_PQ : ∀ P Q : ℝ[X],
      (∫ z : ℂ, ((P.eval z.re * Q.eval z.im : ℝ) : ℂ) * (h : ℂ → ℂ) z ∂gaussianMeasure1D) = 0 := by
    intro P Q
    have heq : (fun z : ℂ ↦ ((P.eval z.re * Q.eval z.im : ℝ) : ℂ)) =
        (fun z : ℂ ↦ P.aeval (z.re : ℂ)) * (fun z : ℂ ↦ Q.aeval (z.im : ℂ)) := by
      ext z
      simp [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
    obtain ⟨hmp, h0⟩ := hW_orth _ (hMW (heq ▸ hmul_M (hpoly_M P hre_M) (hpoly_M Q him_M)))
    rw [L2.inner_def] at h0; rw [← h0]; refine integral_congr_ae ?_
    filter_upwards [hmp.coeFn_toLp] with z hz
    rw [RCLike.inner_apply, hz, Complex.conj_ofReal, mul_comm]
  let eC : ℂ ≃ᵐ (Fin 2 → ℝ) :=
    Complex.orthonormalBasisOneI.measurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have hmp_gauss : MeasurePreserving eC gaussianMeasure1D
      (Measure.pi fun _ : Fin 2 ↦ realGaussianMeasure) := by
    refine ⟨eC.measurable, ?_⟩
    rw [eC.map_withDensity, (Complex.orthonormalBasisOneI.measurePreserving_measurableEquiv.trans
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))).map_eq,
      TauCeti.pi_withDensity (fun _ : Fin 2 ↦ (volume : Measure ℝ))
        (f := fun (_ : Fin 2) (t : ℝ) ↦ ENNReal.ofReal (Real.exp (-t ^ 2)))
        (fun _ ↦ (Real.continuous_exp.comp (continuous_pow 2).neg).measurable.ennreal_ofReal),
      MeasureTheory.volume_pi]
    congr 1; ext x
    have hsymm : eC.symm x = (x 0 : ℂ) + (x 1 : ℂ) * I := by
      change Complex.orthonormalBasisOneI.repr.symm (WithLp.toLp 2 x) = _
      rw [Complex.orthonormalBasisOneI_repr_symm_apply]
    have hnorm : ‖(x 0 : ℂ) + (x 1 : ℂ) * I‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    rw [hsymm, Fin.prod_univ_two, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      hnorm, neg_add]
  let B2 : HilbertBasis (Fin 2 → ℕ) ℂ (Lp ℂ 2 gaussianMeasure1D) :=
    (TauCeti.piHilbertBasis fun _ : Fin 2 ↦ realGaussianHermiteBasis).mapₗᵢ
      (MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℂ hmp_gauss hmp_gauss.symm
        (Eventually.of_forall fun x ↦ eC.apply_symm_apply x))
  refine B2.repr.injective ?_
  ext k; rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply]
  have hcoe_k : (B2 k : ℂ → ℂ) =ᵐ[gaussianMeasure1D] fun z : ℂ ↦
      ((((TauCeti.hermiteDilated (k 0)).eval z.re /
          Real.sqrt (((k 0).factorial : ℝ) * Real.sqrt Real.pi)) *
        ((TauCeti.hermiteDilated (k 1)).eval z.im /
          Real.sqrt (((k 1).factorial : ℝ) * Real.sqrt Real.pi)) : ℝ) : ℂ) := by
    have h1 := MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv (𝕜 := ℂ)
      hmp_gauss hmp_gauss.symm (Eventually.of_forall fun x ↦ eC.apply_symm_apply x)
      (TauCeti.piHilbertBasis (fun _ : Fin 2 ↦ realGaussianHermiteBasis) k)
    have h2 : ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 ↦ realGaussianMeasure),
        (TauCeti.piHilbertBasis (fun _ : Fin 2 ↦ realGaussianHermiteBasis) k :
          (Fin 2 → ℝ) → ℂ) x =
          ((((TauCeti.hermiteDilated (k 0)).eval (x 0) /
              Real.sqrt (((k 0).factorial : ℝ) * Real.sqrt Real.pi)) *
            ((TauCeti.hermiteDilated (k 1)).eval (x 1) /
              Real.sqrt (((k 1).factorial : ℝ) * Real.sqrt Real.pi)) : ℝ) : ℂ) := by
      filter_upwards [TauCeti.coeFn_piHilbertBasis (fun _ : Fin 2 ↦ realGaussianHermiteBasis) k,
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 ↦ realGaussianMeasure) 0).ae
          (coeFn_realGaussianHermiteBasis (k 0)),
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 ↦ realGaussianMeasure) 1).ae
          (coeFn_realGaussianHermiteBasis (k 1))] with x hx hx0 hx1
      rw [hx, Fin.prod_univ_two, hx0, hx1, Complex.ofReal_mul]
    filter_upwards [h1, hmp_gauss.quasiMeasurePreserving.ae h2] with z hz1 hz2
    have heC0 : eC z 0 = z.re := by change (Complex.orthonormalBasisOneI.repr z) 0 = z.re; simp
    have heC1 : eC z 1 = z.im := by change (Complex.orthonormalBasisOneI.repr z) 1 = z.im; simp
    simpa [B2, HilbertBasis.mapₗᵢ_apply, Function.comp_apply, heC0, heC1] using hz1.trans hz2
  rw [L2.inner_def, ← horth_PQ
    (C (Real.sqrt (((k 0).factorial : ℝ) * Real.sqrt Real.pi))⁻¹ * TauCeti.hermiteDilated (k 0))
    (C (Real.sqrt (((k 1).factorial : ℝ) * Real.sqrt Real.pi))⁻¹ * TauCeti.hermiteDilated (k 1))]
  refine integral_congr_ae ?_
  filter_upwards [hcoe_k] with z hz
  rw [RCLike.inner_apply, hz, Complex.conj_ofReal, mul_comm]
  simp [div_eq_inv_mul, mul_comm]

private noncomputable def complexHermiteHilbertBasis1D :
    HilbertBasis (ℕ × ℕ) ℂ (Lp ℂ 2 gaussianMeasure1D) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_hermiteLp1D orthogonal_hermiteLp1D_eq_bot

private lemma coeFn_complexHermiteHilbertBasis1D (p : ℕ × ℕ) :
    (complexHermiteHilbertBasis1D p : ℂ → ℂ) =ᵐ[gaussianMeasure1D]
      complexHermiteFun1D p.1 p.2 := by
  rw [complexHermiteHilbertBasis1D, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact MemLp.coeFn_toLp (memLp_complexHermiteFun1D p.1 p.2)

private lemma measurePreserving_ofLp_gaussian (n : ℕ) :
    MeasurePreserving (@WithLp.ofLp 2 (Fin n → ℂ)) (complexGaussianMeasure n)
      (Measure.pi fun _ : Fin n ↦ gaussianMeasure1D) := by
  let e : EuclideanSpace ℂ (Fin n) ≃ᵐ (Fin n → ℂ) := (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm
  refine ⟨e.measurable, ?_⟩
  change Measure.map e (complexGaussianMeasure n) = _
  rw [complexGaussianMeasure_def, e.map_withDensity,
    (show Measure.map ⇑e volume = (volume : Measure (Fin n → ℂ)) from
      (measurePreserving_ofLp_complex n).map_eq),
    TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure ℂ))
      (f := fun (_ : Fin n) (w : ℂ) ↦ ENNReal.ofReal (Real.exp (-‖w‖ ^ 2)))
      (fun _ ↦ (Real.continuous_exp.comp (continuous_norm.pow 2).neg).measurable.ennreal_ofReal),
    MeasureTheory.volume_pi]
  congr 1; ext z
  have hexp : Real.exp (-‖e.symm z‖ ^ 2) = ∏ j : Fin n, Real.exp (-‖z j‖ ^ 2) := by
    rw [← Real.exp_sum]; congr 1
    change -‖WithLp.toLp 2 z‖ ^ 2 = ∑ j : Fin n, -‖z j‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_neg_distrib]
  rw [hexp, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]

private lemma measurePreserving_toLp_gaussian (n : ℕ) :
    MeasurePreserving (@WithLp.toLp 2 (Fin n → ℂ))
      (Measure.pi fun _ : Fin n ↦ gaussianMeasure1D) (complexGaussianMeasure n) :=
  (show MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm (complexGaussianMeasure n)
    (Measure.pi fun _ : Fin n ↦ gaussianMeasure1D) from measurePreserving_ofLp_gaussian n).symm

private noncomputable def piHermiteHilbertBasisReindexed (n : ℕ) :
    HilbertBasis ((Fin n → ℕ) × (Fin n → ℕ)) ℂ
      (Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ gaussianMeasure1D)) :=
  let b := TauCeti.piHilbertBasis fun _ : Fin n ↦ complexHermiteHilbertBasis1D
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ ℕ) (fun _ ↦ ℕ)
  HilbertBasis.mk (b.orthonormal.comp _ e.symm.injective)
    (by rw [e.symm.surjective.range_comp]; exact b.dense_span.ge)

/-- Complete orthonormal Hilbert basis $\{h_{\alpha, \beta}\}_{\alpha, \beta \in \mathbb{N}^n}$ of
$L^2(\mathbb{C}^n, e^{-\|z\|^2} d\nu(z))$. -/
noncomputable def complexHermiteHilbertBasis (n : ℕ) :
    HilbertBasis ((Fin n → ℕ) × (Fin n → ℕ)) ℂ (Lp ℂ 2 (complexGaussianMeasure n)) :=
  (piHermiteHilbertBasisReindexed n).mapₗᵢ
    (MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℂ
      (measurePreserving_ofLp_gaussian n) (measurePreserving_toLp_gaussian n)
      (Eventually.of_forall fun _ ↦ rfl))

/-- Almost-everywhere evaluation of `complexHermiteHilbertBasis n (α, β)` as
`complexHermiteFun α β`. -/
theorem coeFn_complexHermiteHilbertBasis {n : ℕ} (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    (complexHermiteHilbertBasis n p : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[complexGaussianMeasure n]
      complexHermiteFun p.1 p.2 := by
  let k : Fin n → ℕ × ℕ :=
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ ℕ) (fun _ ↦ ℕ)).symm p
  have hreidx : piHermiteHilbertBasisReindexed n p =
      TauCeti.piHilbertBasis (fun _ : Fin n ↦ complexHermiteHilbertBasis1D) k := by
    simp [piHermiteHilbertBasisReindexed, HilbertBasis.coe_mk, k]
  have hcomp := MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv (𝕜 := ℂ)
    (measurePreserving_ofLp_gaussian n) (measurePreserving_toLp_gaussian n)
    (Eventually.of_forall fun _ ↦ rfl) (piHermiteHilbertBasisReindexed n p)
  have hpi : (TauCeti.piHilbertBasis (fun _ : Fin n ↦ complexHermiteHilbertBasis1D) k :
      (Fin n → ℂ) → ℂ) =ᵐ[Measure.pi fun _ : Fin n ↦ gaussianMeasure1D]
      fun z : Fin n → ℂ ↦ ∏ j : Fin n, complexHermiteFun1D (p.1 j) (p.2 j) (z j) := by
    have hall : ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦ gaussianMeasure1D),
        ∀ j : Fin n, (complexHermiteHilbertBasis1D (k j) : ℂ → ℂ) (z j) =
          complexHermiteFun1D (p.1 j) (p.2 j) (z j) :=
      ae_all_iff.mpr fun j ↦
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ gaussianMeasure1D) j).ae
          (coeFn_complexHermiteHilbertBasis1D (k j))
    filter_upwards [TauCeti.coeFn_piHilbertBasis (fun _ : Fin n ↦ complexHermiteHilbertBasis1D) k,
      hall] with z hz hzj
    rw [hz]; exact Finset.prod_congr rfl fun j _ ↦ hzj j
  rw [hreidx] at hcomp
  filter_upwards [hcomp, (measurePreserving_ofLp_gaussian n).quasiMeasurePreserving.ae hpi]
    with z hz1 hz2
  simpa [complexHermiteHilbertBasis, HilbertBasis.mapₗᵢ_apply, hreidx, complexHermiteFun_apply]
    using hz1.trans hz2

/-- Smoothness (`ContDiff ℝ ∞`) of `complexHermite1D a b`. -/
theorem contDiff_complexHermite1D (a b : ℕ) : ContDiff ℝ ∞ (complexHermite1D a b) := by
  rw [complexHermite1D_def]
  exact ContDiff.sum fun r _ ↦
    (contDiff_const.mul (contDiff_id.pow _)).mul (Complex.conjCLE.contDiff.pow _)

/-- Smoothness (`ContDiff ℝ ∞`) of `complexHermiteFun1D a b`. -/
theorem contDiff_complexHermiteFun1D (a b : ℕ) : ContDiff ℝ ∞ (complexHermiteFun1D a b) :=
  (contDiff_complexHermite1D a b).div_const _

/-- Smoothness (`ContDiff ℝ ∞`) of `complexHermiteFun α β` on $\mathbb{C}^n$. -/
theorem contDiff_complexHermiteFun {n : ℕ} (α β : Fin n → ℕ) :
    ContDiff ℝ ∞ (complexHermiteFun α β) := by
  rw [complexHermiteFun_def]
  refine contDiff_prod fun j _ ↦ ?_
  let π : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ := (EuclideanSpace.proj j).restrictScalars ℝ
  change ContDiff ℝ ∞ fun y ↦ complexHermiteFun1D (α j) (β j) (π y)
  exact (contDiff_complexHermiteFun1D (α j) (β j)).comp π.contDiff

/-- Square-integrability of `complexHermiteFun α β` against `complexGaussianMeasure n`. -/
theorem memLp_complexHermiteFun {n : ℕ} (α β : Fin n → ℕ) :
    MemLp (complexHermiteFun α β) 2 (complexGaussianMeasure n) :=
  (Lp.memLp (complexHermiteHilbertBasis n (α, β))).ae_eq
    (coeFn_complexHermiteHilbertBasis (α, β))

/-- Representation of `complexHermiteHilbertBasis n (α, β)` as `toLp` of `complexHermiteFun α β`. -/
theorem complexHermiteHilbertBasis_eq_toLp {n : ℕ} (α β : Fin n → ℕ) :
    complexHermiteHilbertBasis n (α, β) =
      (memLp_complexHermiteFun α β).toLp (complexHermiteFun α β) :=
  Lp.ext <| (coeFn_complexHermiteHilbertBasis (α, β)).trans
    (MemLp.coeFn_toLp (memLp_complexHermiteFun α β)).symm


end Papers.arxiv_1210_7734
