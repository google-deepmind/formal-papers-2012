module

/- Source paper attribution (adapted work):
Mehmet Acikgoz and Serkan Araci, "A new approach to modified q-Bernstein polynomials
for functions of two variables with their generating and interpolation functions",
arXiv:1205.4192 (2012-05-18), https://arxiv.org/abs/1205.4192v1 (also published in
Turkish Journal of Analysis and Number Theory, 2013, Vol. 1, No. 1, 36-42,
DOI: 10.12691/tjant-1-1-8). Original paper copyright (c) 2012 the authors, licensed
under Creative Commons Attribution 3.0 Unported (CC BY 3.0):
https://creativecommons.org/licenses/by/3.0/ (legalcode:
https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties
(see CC BY 3.0 Sections 5-6). Modifications: AI-generated Lean 4 formalization adapted
from the source preprint; no endorsement by the authors or licensor is implied. -/

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_1205_4192.Defs

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Contour Integral Representation and Mixed Partial Derivatives

This module formalizes Theorems 4 and 5 from Section 2 of Acikgoz and Araci
(`arXiv:1205.4192v1`):

1. **Complex double contour integral representation (Theorem 4, Eqs. (152)–(155))**:
   univariate Cauchy integral evaluation `circleIntegral_modQBernstein1D`, double circle integral
   evaluation `circleIntegral_modQBernstein2D_eq` (Eqs. (152) and (154)), and the contour
   integral representation `modQBernstein2D_eq_circleIntegral` (Eqs. (153) and (155)):
   $$B_{k, j; n, m}(x, y; q) = -\frac{n! m!}{4\pi^2} \oint_{C_1} \oint_{C_2}
     \frac{([x]_q \xi)^k ([y]_q \rho)^j}{k! j!} e^{[1 - x]_q \xi + [1 - y]_q \rho}
     \frac{d\xi}{\xi^{n + 1}} \frac{d\rho}{\rho^{m + 1}}.$$
2. **Mixed partial derivative formula (Theorem 5)**:
   explicit derivatives `hasDerivAt_qBracket` and `hasDerivAt_qBracket_one_sub` of $[x]_q$ and
   $[1 - x]_q$ for $q > 0$, $q \neq 1$, univariate derivative `hasDerivAt_modQBernstein` of
   $B_{k, n}(x; q)$, and mixed second partial derivatives `deriv_deriv_modQBernstein2D` and
   `deriv_deriv_modQBernstein2D_comm` of $B_{k, j; n, m}(x, y; q)$ with respect to $x$ and $y$.

## Main declarations

- `circleIntegral_modQBernstein1D`, `circleIntegral_modQBernstein2D_eq`,
  `modQBernstein2D_eq_circleIntegral`
- `hasDerivAt_qBracket`, `hasDerivAt_qBracket_one_sub`, `hasDerivAt_modQBernstein`,
  `deriv_deriv_modQBernstein2D`, `deriv_deriv_modQBernstein2D_comm`

## Source correspondence

- `main.tex` (`arXiv:1205.4192v1`), Section 2:
  - Lines 423–495: Theorem 4 and Eqs. (152)–(155) (complex double contour integral representation)
  - Lines 497–526: Theorem 5 (mixed second partial derivative $\frac{\partial^2}{\partial x
    \partial y} B_{k, j; n, m}(x, y; q)$)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1205_4192

private lemma choose_succ_mul_succ' (n k : ℕ) :
    (n + 1).choose (k + 1) * (k + 1) = (n + 1) * n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 1 + 1)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hpas1 : (n + 1 + 1).choose (k + 1 + 1) =
          (n + 1).choose (k + 1) + (n + 1).choose (k + 1 + 1) := by
        simpa only [Nat.succ_eq_add_one] using Nat.choose_succ_succ (n + 1) (k + 1)
      have hpas2 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := by
        simpa only [Nat.succ_eq_add_one] using Nat.choose_succ_succ n k
      have h1 := ih k
      have h2 := ih (k + 1)
      calc
        (n + 1 + 1).choose (k + 1 + 1) * (k + 1 + 1)
          = ((n + 1).choose (k + 1) + (n + 1).choose (k + 1 + 1)) * (k + 1 + 1) := by rw [hpas1]
        _ = (n + 1).choose (k + 1) * (k + 1) + (n + 1).choose (k + 1) +
              (n + 1).choose (k + 1 + 1) * (k + 1 + 1) := by ring
        _ = (n + 1) * n.choose k + (n + 1).choose (k + 1) + (n + 1) * n.choose (k + 1) := by
              rw [h1, h2]
        _ = (n + 1) * (n.choose k + n.choose (k + 1)) + (n + 1).choose (k + 1) := by ring
        _ = (n + 1) * (n + 1).choose (k + 1) + (n + 1).choose (k + 1) := by rw [← hpas2]
        _ = (n + 1 + 1) * (n + 1).choose (k + 1) := by ring

/-! ### 1. Complex double contour integral representation (Theorem 4) -/

section ContourIntegral

private lemma iteratedDeriv_pow_mul_zero {g : ℂ → ℂ} (hg : ContDiff ℂ ⊤ g) (k n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ z ^ k * g z) 0 =
      if k ≤ n then (n.choose k : ℂ) * (k.factorial : ℂ) * iteratedDeriv (n - k) g 0 else 0 := by
  induction k generalizing n with
  | zero =>
    simp
  | succ k ih =>
    have hfun : (fun z : ℂ ↦ z ^ (k + 1) * g z) =
        ((fun z : ℂ ↦ z) * fun z : ℂ ↦ z ^ k * g z) := by
      ext z
      simp only [Pi.mul_apply]
      ring
    have hdiff : ContDiff ℂ ⊤ (fun z : ℂ ↦ z ^ k * g z) :=
      (contDiff_id.pow k).mul hg
    rw [hfun]
    cases n with
    | zero =>
      simp
    | succ n =>
      have hmul := iteratedDeriv_mul (n := n + 1) (f := fun z : ℂ ↦ z)
        (g := fun z : ℂ ↦ z ^ k * g z) (x := 0)
        (contDiff_id.contDiffAt.of_le le_top) (hdiff.contDiffAt.of_le le_top)
      rw [hmul, Finset.sum_range_succ']
      simp only [Nat.sub_zero, iteratedDeriv_zero, zero_mul, Nat.choose_zero_right, Nat.cast_one,
        one_mul, add_zero]
      have hrest :
          (∑ i ∈ Finset.range (n + 1),
            ((n + 1).choose (i + 1) : ℂ) * iteratedDeriv (i + 1) (fun z : ℂ ↦ z) 0 *
              iteratedDeriv (n + 1 - (i + 1)) (fun z : ℂ ↦ z ^ k * g z) 0) =
            ((n + 1 : ℕ) : ℂ) * iteratedDeriv n (fun z : ℂ ↦ z ^ k * g z) 0 := by
        rw [Finset.sum_eq_single 0]
        · simp [iteratedDeriv_succ]
        · intro i _ hi0
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
          have hid : iteratedDeriv (j + 2) (fun z : ℂ ↦ z) 0 = 0 := by
            rw [iteratedDeriv_succ']
            have hderiv : deriv (fun z : ℂ ↦ z) = fun _ : ℂ ↦ (1 : ℂ) := deriv_id'
            rw [hderiv]
            simp [iteratedDeriv_succ']
          rw [hid, mul_zero, zero_mul]
        · intro h0
          exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
      rw [hrest, ih n]
      by_cases hkn : k ≤ n
      · have hkn' : k + 1 ≤ n + 1 := Nat.succ_le_succ hkn
        simp only [hkn, hkn', ↓reduceIte, Nat.succ_sub_succ_eq_sub, Nat.factorial_succ]
        have hch : (((n + 1).choose (k + 1) : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) =
            ((n + 1 : ℕ) : ℂ) * ((n.choose k : ℕ) : ℂ) := by
          exact_mod_cast choose_succ_mul_succ' n k
        push_cast
        calc
          (n + 1 : ℂ) * ((n.choose k : ℂ) * (k.factorial : ℂ) * iteratedDeriv (n - k) g 0)
            = ((n + 1 : ℂ) * (n.choose k : ℂ)) * (k.factorial : ℂ) *
                iteratedDeriv (n - k) g 0 := by ring
          _ = (((n + 1).choose (k + 1) : ℂ) * (k + 1 : ℂ)) * (k.factorial : ℂ) *
                iteratedDeriv (n - k) g 0 := by
              rw [show (n + 1 : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; rfl,
                show (k + 1 : ℂ) = ((k + 1 : ℕ) : ℂ) by push_cast; rfl, hch]
          _ = ((n + 1).choose (k + 1) : ℂ) * ((k + 1 : ℂ) * (k.factorial : ℂ)) *
                iteratedDeriv (n - k) g 0 := by ring
      · have hkn' : ¬ k + 1 ≤ n + 1 := by omega
        simp [hkn, hkn']

private lemma iteratedDeriv_monomial_mul_cexp_zero (a b : ℂ) (k n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ ((a * z) ^ k / (k.factorial : ℂ)) * Complex.exp (b * z)) 0 =
      (n.choose k : ℂ) * a ^ k * b ^ (n - k) := by
  let g : ℂ → ℂ := fun z ↦ Complex.exp (b * z)
  have hg_diff : Differentiable ℂ g := (differentiable_id.const_mul b).cexp
  have hg_iter : ∀ m : ℕ, iteratedDeriv m g 0 = b ^ m := by
    intro m
    rw [congr_fun (iteratedDeriv_cexp_const_mul m b) 0]
    simp
  have hfun :
      (fun z : ℂ ↦ ((a * z) ^ k / (k.factorial : ℂ)) * Complex.exp (b * z)) =
        fun z : ℂ ↦ (a ^ k / (k.factorial : ℂ)) * (z ^ k * g z) := by
    ext z
    dsimp only [g]
    rw [mul_pow]
    ring
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_pow_mul_zero hg_diff.contDiff k n,
    hg_iter (n - k)]
  split_ifs with hkn
  · have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp hkn)]

/-- Univariate Cauchy circle integral evaluation around $0$ of radius $R > 0$:
$\oint_{|\xi| = R} \frac{([x]_q \xi)^k}{k!} e^{[1 - x]_q \xi} \frac{d\xi}{\xi^{n + 1}} =
\frac{2\pi i}{n!} B_{k, n}(x; q)$. -/
theorem circleIntegral_modQBernstein1D {R : ℝ} (hR : 0 < R) (k n : ℕ) (q x : ℝ) :
    (∮ ξ in C(0, R),
      ((((Real.qBracket q x : ℂ) * ξ) ^ k / (k.factorial : ℂ)) *
        Complex.exp ((Real.qBracket q (1 - x) : ℂ) * ξ)) / ξ ^ (n + 1)) =
      (2 * Real.pi * Complex.I / (n.factorial : ℂ)) * (modQBernstein k n q x : ℂ) := by
  let f : ℂ → ℂ := fun ξ ↦
    (((Real.qBracket q x : ℂ) * ξ) ^ k / (k.factorial : ℂ)) *
      Complex.exp ((Real.qBracket q (1 - x) : ℂ) * ξ)
  have hf_diff : Differentiable ℂ f := by
    dsimp only [f]
    exact (((differentiable_id.const_mul _).pow k).div_const _).mul
      ((differentiable_id.const_mul _).cexp)
  have hdon : DifferentiableOn ℂ f (Metric.closedBall 0 R) := hf_diff.differentiableOn
  have hcauchy := hdon.circleIntegral_one_div_sub_center_pow_smul hR n
  have hint_eq :
      (∮ ξ in C(0, R), f ξ / ξ ^ (n + 1)) =
        ∮ ξ in C(0, R), (1 / (ξ - 0) ^ (n + 1)) • f ξ := by
    refine circleIntegral.integral_congr hR.le fun ξ _ ↦ ?_
    rw [sub_zero, smul_eq_mul, one_div_mul_eq_div]
  rw [hint_eq, hcauchy, smul_eq_mul,
    iteratedDeriv_monomial_mul_cexp_zero (Real.qBracket q x : ℂ) (Real.qBracket q (1 - x) : ℂ) k n,
    modQBernstein_eq_prod]
  push_cast
  ring

/-- Double circle integral evaluation around $0$ of radii $R_1, R_2 > 0$:
$\oint_{|\xi| = R_1} \oint_{|\rho| = R_2}
\frac{([x]_q \xi)^k ([y]_q \rho)^j}{k! j!} e^{[1 - x]_q \xi + [1 - y]_q \rho}
\frac{d\xi}{\xi^{n + 1}} \frac{d\rho}{\rho^{m + 1}} =
(2\pi i)^2 \frac{B_{k, j; n, m}(x, y; q)}{n! m!}$. -/
theorem circleIntegral_modQBernstein2D_eq {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (k j n m : ℕ) (q x y : ℝ) :
    (∮ ξ in C(0, R₁), ∮ ρ in C(0, R₂),
      ((((Real.qBracket q x : ℂ) * ξ) ^ k * ((Real.qBracket q y : ℂ) * ρ) ^ j) /
        ((k.factorial : ℂ) * (j.factorial : ℂ))) *
        Complex.exp ((Real.qBracket q (1 - x) : ℂ) * ξ + (Real.qBracket q (1 - y) : ℂ) * ρ) /
        (ξ ^ (n + 1) * ρ ^ (m + 1))) =
      (2 * Real.pi * Complex.I) ^ 2 *
        ((modQBernstein2D k j n m q x y : ℂ) / ((n.factorial : ℂ) * (m.factorial : ℂ))) := by
  let c₁ : ℂ → ℂ := fun ξ ↦
    ((((Real.qBracket q x : ℂ) * ξ) ^ k / (k.factorial : ℂ)) *
      Complex.exp ((Real.qBracket q (1 - x) : ℂ) * ξ)) / ξ ^ (n + 1)
  let g₂ : ℂ → ℂ := fun ρ ↦
    ((((Real.qBracket q y : ℂ) * ρ) ^ j / (j.factorial : ℂ)) *
      Complex.exp ((Real.qBracket q (1 - y) : ℂ) * ρ)) / ρ ^ (m + 1)
  have hinner : ∀ ξ : ℂ,
      (∮ ρ in C(0, R₂),
        ((((Real.qBracket q x : ℂ) * ξ) ^ k * ((Real.qBracket q y : ℂ) * ρ) ^ j) /
          ((k.factorial : ℂ) * (j.factorial : ℂ))) *
          Complex.exp ((Real.qBracket q (1 - x) : ℂ) * ξ + (Real.qBracket q (1 - y) : ℂ) * ρ) /
          (ξ ^ (n + 1) * ρ ^ (m + 1))) =
        c₁ ξ * (∮ ρ in C(0, R₂), g₂ ρ) := fun ξ ↦ by
    have hsplit :
        (fun ρ : ℂ ↦
          ((((Real.qBracket q x : ℂ) * ξ) ^ k * ((Real.qBracket q y : ℂ) * ρ) ^ j) /
            ((k.factorial : ℂ) * (j.factorial : ℂ))) *
            Complex.exp ((Real.qBracket q (1 - x) : ℂ) * ξ + (Real.qBracket q (1 - y) : ℂ) * ρ) /
            (ξ ^ (n + 1) * ρ ^ (m + 1))) =
          fun ρ : ℂ ↦ c₁ ξ * g₂ ρ := by
      ext ρ
      dsimp only [c₁, g₂]
      rw [Complex.exp_add]
      ring
    rw [hsplit]
    exact circleIntegral.integral_const_mul (c₁ ξ) g₂ 0 R₂
  simp_rw [hinner]
  dsimp only [g₂]
  rw [circleIntegral_modQBernstein1D hR₂ j m q y]
  let k₂ : ℂ := (2 * Real.pi * Complex.I / (m.factorial : ℂ)) * (modQBernstein j m q y : ℂ)
  have houter :
      (∮ ξ in C(0, R₁), c₁ ξ * k₂) = (∮ ξ in C(0, R₁), c₁ ξ) * k₂ := by
    have hcomm : (fun ξ : ℂ ↦ c₁ ξ * k₂) = fun ξ : ℂ ↦ k₂ * c₁ ξ := by
      ext ξ; ring
    rw [hcomm, circleIntegral.integral_const_mul]
    ring
  change (∮ ξ in C(0, R₁), c₁ ξ * k₂) = _
  rw [houter, circleIntegral_modQBernstein1D hR₁ k n q x, modQBernstein2D_eq_mul]
  dsimp only [k₂]
  push_cast
  ring

/-- Complex double contour integral representation of $B_{k, j; n, m}(x, y; q)$ over circles of
radii $R_1, R_2 > 0$ centered at the origin:
$B_{k, j; n, m}(x, y; q) = -\frac{n! m!}{4\pi^2} \oint_{C_1} \oint_{C_2}
\frac{([x]_q \xi)^k ([y]_q \rho)^j}{k! j!} e^{[1 - x]_q \xi + [1 - y]_q \rho}
\frac{d\xi}{\xi^{n + 1}} \frac{d\rho}{\rho^{m + 1}}$. -/
theorem modQBernstein2D_eq_circleIntegral {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (k j n m : ℕ) (q x y : ℝ) :
    (modQBernstein2D k j n m q x y : ℂ) =
      -(((n.factorial : ℂ) * (m.factorial : ℂ)) / (4 * (Real.pi : ℂ) ^ 2)) *
        (∮ ξ in C(0, R₁), ∮ ρ in C(0, R₂),
          ((((Real.qBracket q x : ℂ) * ξ) ^ k * ((Real.qBracket q y : ℂ) * ρ) ^ j) /
            ((k.factorial : ℂ) * (j.factorial : ℂ))) *
            Complex.exp ((Real.qBracket q (1 - x) : ℂ) * ξ + (Real.qBracket q (1 - y) : ℂ) * ρ) /
            (ξ ^ (n + 1) * ρ ^ (m + 1))) := by
  rw [circleIntegral_modQBernstein2D_eq hR₁ hR₂ k j n m q x y]
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hi2 : (2 * Real.pi * Complex.I) ^ 2 = -(4 * (Real.pi : ℂ) ^ 2) := by
    calc
      (2 * Real.pi * Complex.I) ^ 2 = 4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = 4 * (Real.pi : ℂ) ^ 2 * (-1) := by rw [Complex.I_sq]
      _ = -(4 * (Real.pi : ℂ) ^ 2) := by ring
  rw [hi2]
  field_simp

end ContourIntegral

/-! ### 2. Mixed partial derivative formula (Theorem 5) -/

section MixedDerivative

/-- Derivative of $x \mapsto [x]_q$ for $q > 0$ and $q \neq 1$:
$\frac{d}{dx} [x]_q = \frac{q^x \ln q}{q - 1}$. -/
theorem hasDerivAt_qBracket {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.qBracket q u) (q ^ x * Real.log q / (q - 1)) x := by
  have hfun : (fun u : ℝ ↦ Real.qBracket q u) =
      fun u : ℝ ↦ (1 - Real.exp (Real.log q * u)) / (1 - q) := by
    ext u
    rw [qBracket_eq_one_sub_pow_div hq1 u, Real.rpow_def_of_pos hq0]
  rw [hfun]
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (Real.log q * u))
      (Real.exp (Real.log q * x) * Real.log q) x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (Real.log q)).exp
  have hnum : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (Real.log q * u))
      (-(q ^ x * Real.log q)) x := by
    have hd := HasDerivAt.sub (hasDerivAt_const x (1 : ℝ)) hexp
    refine hd.congr_deriv ?_
    rw [← Real.rpow_def_of_pos hq0]
    ring
  have h1q : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  refine (hnum.div_const (1 - q)).congr_deriv ?_
  field_simp
  ring

/-- Derivative of $x \mapsto [1 - x]_q$ for $q > 0$ and $q \neq 1$:
$\frac{d}{dx} [1 - x]_q = -\frac{q^{1 - x} \ln q}{q - 1}$. -/
theorem hasDerivAt_qBracket_one_sub {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.qBracket q (1 - u))
      (-(q ^ (1 - x) * Real.log q / (q - 1))) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x := by
    have h1' : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) + (-u)) (-1) x :=
      ((hasDerivAt_id' x).neg.const_add (1 : ℝ)).congr_deriv (by ring)
    simpa only [← sub_eq_add_neg] using h1'
  refine ((hasDerivAt_qBracket hq0 hq1 (1 - x)).comp x h1).congr_deriv ?_
  ring

/-- First derivative of $x \mapsto B_{k, n}(x; q)$ for $1 \le k$, $1 \le n$, $q > 0$,
and $q \neq 1$:
$\frac{d}{dx} B_{k, n}(x; q) = n \frac{\ln q}{q - 1} \left(q^x B_{k - 1, n - 1}(x; q) -
q^{1 - x} B_{k, n - 1}(x; q)\right)$. -/
theorem hasDerivAt_modQBernstein {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q ≠ 1) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ modQBernstein k n q u)
      ((n : ℝ) * (Real.log q / (q - 1)) *
        (q ^ x * modQBernstein (k - 1) (n - 1) q x -
          q ^ (1 - x) * modQBernstein k (n - 1) q x)) x := by
  have hfun :
      (fun u : ℝ ↦ modQBernstein k n q u) =
        fun u : ℝ ↦ (n.choose k : ℝ) * ((Real.qBracket q u) ^ k *
          (Real.qBracket q (1 - u)) ^ (n - k)) := by
    ext u
    rw [modQBernstein_eq_prod]
    ring
  rw [hfun]
  have hd1 :
      HasDerivAt (fun u : ℝ ↦ (Real.qBracket q u) ^ k)
        ((k : ℝ) * (Real.qBracket q x) ^ (k - 1) * (q ^ x * Real.log q / (q - 1))) x :=
    HasDerivAt.pow (hasDerivAt_qBracket hq0 hq1 x) k
  have hd2 :
      HasDerivAt (fun u : ℝ ↦ (Real.qBracket q (1 - u)) ^ (n - k))
        (((n - k : ℕ) : ℝ) * (Real.qBracket q (1 - x)) ^ (n - k - 1) *
          (-(q ^ (1 - x) * Real.log q / (q - 1)))) x :=
    HasDerivAt.pow (hasDerivAt_qBracket_one_sub hq0 hq1 x) (n - k)
  refine ((hd1.mul hd2).const_mul (n.choose k : ℝ)).congr_deriv ?_
  by_cases hkn : k ≤ n
  · have hch1 : ((n.choose k : ℕ) : ℝ) * (k : ℝ) =
        (n : ℝ) * (((n - 1).choose (k - 1) : ℕ) : ℝ) := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
      exact_mod_cast choose_succ_mul_succ' m r
    have hch2 : ((n.choose k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) =
        (n : ℝ) * (((n - 1).choose k : ℕ) : ℝ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
      have h0 := Nat.choose_succ_right_eq (m + 1) k
      have h1 := choose_succ_mul_succ' m k
      have hnat : (m + 1).choose k * (m + 1 - k) = (m + 1) * m.choose k := h0.symm.trans h1
      exact_mod_cast hnat
    have hsub1 : n - 1 - (k - 1) = n - k := by omega
    rw [modQBernstein_eq_prod, modQBernstein_eq_prod, hsub1]
    by_cases hkn1 : k ≤ n - 1
    · have hpow : (Real.qBracket q (1 - x)) ^ (n - k) =
          (Real.qBracket q (1 - x)) ^ (n - 1 - k) * Real.qBracket q (1 - x) := by
        rw [show n - k = (n - 1 - k) + 1 by omega, pow_succ]
      have hsub2 : n - k - 1 = n - 1 - k := by omega
      rw [hsub2]
      calc
        (n.choose k : ℝ) *
            ((k : ℝ) * Real.qBracket q x ^ (k - 1) * (q ^ x * Real.log q / (q - 1)) *
                Real.qBracket q (1 - x) ^ (n - k) +
              Real.qBracket q x ^ k *
                (((n - k : ℕ) : ℝ) * Real.qBracket q (1 - x) ^ (n - 1 - k) *
                  (-(q ^ (1 - x) * Real.log q / (q - 1)))))
          = (((n.choose k : ℝ) * (k : ℝ)) * Real.qBracket q x ^ (k - 1) *
                Real.qBracket q (1 - x) ^ (n - k) * q ^ x -
              ((n.choose k : ℝ) * ((n - k : ℕ) : ℝ)) * Real.qBracket q x ^ k *
                Real.qBracket q (1 - x) ^ (n - 1 - k) * q ^ (1 - x)) *
              (Real.log q / (q - 1)) := by ring
        _ = (((n : ℝ) * ((n - 1).choose (k - 1) : ℝ)) * Real.qBracket q x ^ (k - 1) *
                Real.qBracket q (1 - x) ^ (n - k) * q ^ x -
              ((n : ℝ) * ((n - 1).choose k : ℝ)) * Real.qBracket q x ^ k *
                Real.qBracket q (1 - x) ^ (n - 1 - k) * q ^ (1 - x)) *
              (Real.log q / (q - 1)) := by rw [hch1, hch2]
        _ = (n : ℝ) * (Real.log q / (q - 1)) *
              (q ^ x * (((n - 1).choose (k - 1) : ℝ) * Real.qBracket q x ^ (k - 1) *
                  Real.qBracket q (1 - x) ^ (n - k)) -
                q ^ (1 - x) * (((n - 1).choose k : ℝ) * Real.qBracket q x ^ k *
                  Real.qBracket q (1 - x) ^ (n - 1 - k))) := by
            rw [hpow]
            ring
    · have hkeq : k = n := by omega
      subst hkeq
      have hlt : k - 1 < k := Nat.sub_lt hk Nat.zero_lt_one
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
      ring
  · have hlt1 : n < k := Nat.lt_of_not_ge hkn
    have hlt2 : n - 1 < k - 1 := by omega
    have hlt3 : n - 1 < k := by omega
    rw [modQBernstein_of_lt hlt2, modQBernstein_of_lt hlt3]
    simp [Nat.choose_eq_zero_of_lt hlt1]

/-- Mixed second partial derivative $\frac{\partial^2}{\partial x \partial y}
B_{k, j; n, m}(x, y; q)$ for $1 \le k, j, n, m$, $q > 0$, and $q \neq 1$:
$$\frac{\partial^2}{\partial x \partial y} B_{k, j; n, m}(x, y; q) =
n m \Big( q^{x + y} B_{k - 1, j - 1; n - 1, m - 1}(x, y; q) -
q^{x - y + 1} B_{k - 1, j; n - 1, m - 1}(x, y; q) -
q^{1 - x + y} B_{k, j - 1; n - 1, m - 1}(x, y; q) +
q^{2 - (x + y)} B_{k, j; n - 1, m - 1}(x, y; q) \Big) \frac{\ln^2 q}{(q - 1)^2}.$$ -/
theorem deriv_deriv_modQBernstein2D {k j n m : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (hn : 1 ≤ n)
    (hm : 1 ≤ m) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (x y : ℝ) :
    deriv (fun u : ℝ ↦ deriv (fun v : ℝ ↦ modQBernstein2D k j n m q u v) y) x =
      (n : ℝ) * (m : ℝ) *
        (q ^ (x + y) * modQBernstein2D (k - 1) (j - 1) (n - 1) (m - 1) q x y -
          q ^ (x - y + 1) * modQBernstein2D (k - 1) j (n - 1) (m - 1) q x y -
          q ^ (1 - x + y) * modQBernstein2D k (j - 1) (n - 1) (m - 1) q x y +
          q ^ (2 - (x + y)) * modQBernstein2D k j (n - 1) (m - 1) q x y) *
        ((Real.log q) ^ 2 / (q - 1) ^ 2) := by
  have hinner :
      (fun u : ℝ ↦ deriv (fun v : ℝ ↦ modQBernstein2D k j n m q u v) y) =
        fun u : ℝ ↦
          modQBernstein k n q u *
            ((m : ℝ) * (Real.log q / (q - 1)) *
              (q ^ y * modQBernstein (j - 1) (m - 1) q y -
                q ^ (1 - y) * modQBernstein j (m - 1) q y)) := by
    ext u
    have hfun : (fun v : ℝ ↦ modQBernstein2D k j n m q u v) =
        fun v : ℝ ↦ modQBernstein k n q u * modQBernstein j m q v := by
      ext v
      exact modQBernstein2D_eq_mul k j n m q u v
    rw [hfun, deriv_const_mul_field, (hasDerivAt_modQBernstein hj hm hq0 hq1 y).deriv]
  rw [hinner, deriv_mul_const_field, (hasDerivAt_modQBernstein hk hn hq0 hq1 x).deriv]
  simp_rw [modQBernstein2D_eq_mul]
  have hp1 : q ^ (x + y) = q ^ x * q ^ y := Real.rpow_add hq0 x y
  have hp2 : q ^ (x - y + 1) = q ^ x * q ^ (1 - y) := by
    rw [← Real.rpow_add hq0]; congr 1; ring
  have hp3 : q ^ (1 - x + y) = q ^ (1 - x) * q ^ y :=
    Real.rpow_add hq0 (1 - x) y
  have hp4 : q ^ (2 - (x + y)) = q ^ (1 - x) * q ^ (1 - y) := by
    rw [← Real.rpow_add hq0]; congr 1; ring
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  rw [hp1, hp2, hp3, hp4]
  field_simp
  ring

/-- Symmetry of mixed second partial derivatives of `modQBernstein2D` with respect to $x$ and
$y$ for $1 \le k, j, n, m$, $q > 0$, and $q \neq 1$. -/
theorem deriv_deriv_modQBernstein2D_comm {k j n m : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (hn : 1 ≤ n)
    (hm : 1 ≤ m) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (x y : ℝ) :
    deriv (fun u : ℝ ↦ deriv (fun v : ℝ ↦ modQBernstein2D k j n m q u v) y) x =
      deriv (fun v : ℝ ↦ deriv (fun u : ℝ ↦ modQBernstein2D k j n m q u v) x) y := by
  have hinner :
      (fun v : ℝ ↦ deriv (fun u : ℝ ↦ modQBernstein2D k j n m q u v) x) =
        fun v : ℝ ↦
          ((n : ℝ) * (Real.log q / (q - 1)) *
            (q ^ x * modQBernstein (k - 1) (n - 1) q x -
              q ^ (1 - x) * modQBernstein k (n - 1) q x)) *
            modQBernstein j m q v := by
    ext v
    have hfun : (fun u : ℝ ↦ modQBernstein2D k j n m q u v) =
        fun u : ℝ ↦ modQBernstein k n q u * modQBernstein j m q v := by
      ext u
      exact modQBernstein2D_eq_mul k j n m q u v
    rw [hfun, deriv_mul_const_field, (hasDerivAt_modQBernstein hk hn hq0 hq1 x).deriv]
  rw [hinner, deriv_const_mul_field, (hasDerivAt_modQBernstein hj hm hq0 hq1 y).deriv,
    deriv_deriv_modQBernstein2D hk hj hn hm hq0 hq1 x y]
  simp_rw [modQBernstein2D_eq_mul]
  have hp1 : q ^ (x + y) = q ^ x * q ^ y := Real.rpow_add hq0 x y
  have hp2 : q ^ (x - y + 1) = q ^ x * q ^ (1 - y) := by
    rw [← Real.rpow_add hq0]; congr 1; ring
  have hp3 : q ^ (1 - x + y) = q ^ (1 - x) * q ^ y :=
    Real.rpow_add hq0 (1 - x) y
  have hp4 : q ^ (2 - (x + y)) = q ^ (1 - x) * q ^ (1 - y) := by
    rw [← Real.rpow_add hq0]; congr 1; ring
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  rw [hp1, hp2, hp3, hp4]
  field_simp
  ring

end MixedDerivative

end Papers.arxiv_1205_4192
