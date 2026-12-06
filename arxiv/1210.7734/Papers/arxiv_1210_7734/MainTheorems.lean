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

public import Papers.arxiv_1210_7734.BargmannCharacterization
public import Papers.arxiv_1210_7734.EuclideanBerezin
public import Papers.arxiv_1210_7734.FourierLaguerre
public import Papers.arxiv_1210_7734.SpectralAnalysis

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Main Theorems 3.1–3.2, Remark 3.2 Diamagnetic Inequality, and Joint Non-Vacuity

Proves the main Hilbert-space operator identities of N. Askour, *A formula representing phase
deformed magnetic Berezin transforms as functions of the magnetic Laplacian on $\mathbb{C}^n$*
(`arXiv:1210.7734v1`), under standard Lean axioms:

1. **Theorem 3.1 (`deformedBerezin_eq_magneticBorelCalculus_3F2`)**: Identification of
   $\mathfrak{B}_m$ on $L^2(\mathbb{C}^n, d\gamma_n)$ with the magnetic Borel functional calculus
   `magneticBorelCalculus n (deformedBerezinSymbol3F2 n m)`, together with the Schwartz-kernel
   expansion (`magneticSchwartzKernel_deformedBerezinSymbol3F2`) and smooth compactly supported
   integral representation (`deformedBerezin_eq_integral_magneticSchwartzKernel`).
2. **Literal eqs. (1.10) and (3.9) operator counterexamples**: Strict operator inequalities showing
   the literal un-repaired Theorem 3.1 formulas diverge from `deformedBerezinCLM` at $m = 0$ and
   $(n, m) = (1, 1)$.
3. **Theorem 3.2 (`deformedBerezin_eq_magneticBorelCalculus_2F1`)**: Identification of
   $\mathfrak{B}_m$ with the ${}_2F_1$ magnetic Borel functional calculus
   `magneticBorelCalculus n (deformedBerezinSymbol2F1 n m)`, plus an operator-level counterexample
   for literal eq. (1.11) (`F(\widetilde{\Delta}, ...)` without negation).
4. **Remark 3.2 (eq. (3.53) Diamagnetic Inequality)**: Almost-everywhere pointwise domination of
   $|e^{-\|z\|^2/2} g_m(\widetilde{\Delta})\varphi(z)|$ by
   $\frac{\pi^n m!}{(n)_m} f_m(\Delta_{\mathbb{C}^n})[e^{-\|\cdot\|^2/2}|\varphi|](z)$ for both
   ${}_3\tilde{F}_2$ and ${}_2F_1$ symbols.
5. **Joint non-vacuity (`nonvacuity_askour_arxiv1210_7734`)**: Simultaneous witness on
   $\mathbb{C}^2$ at $m = 1$ satisfying all standing hypotheses and main theorems non-trivially.

## Source correspondence

* `arXiv:1210.7734v1`, Section 3, Theorem 3.1 (`main.tex` lines 318–592, eqs. (3.9)–(3.40)) and
  Section 1, eq. (1.10) (`main.tex` lines 96–108): `summable_deformedBerezinSymbol3F2_mul_choose`,
  `deformedBerezin_eq_magneticBorelCalculus_3F2`,
  `magneticSchwartzKernel_deformedBerezinSymbol3F2`,
  `deformedBerezin_eq_integral_magneticSchwartzKernel`.
* `arXiv:1210.7734v1`, Section 3, Theorem 3.2 (`main.tex` lines 607–668, eqs. (3.41)–(3.52)) and
  Section 1, eq. (1.11) (`main.tex` line 112): `deformedBerezin_eq_magneticBorelCalculus_2F1`,
  `deformedBerezinSymbol3F2_calculus_eq_2F1`, `deformedBerezinSymbol2F1IntroLiteral`.
* `arXiv:1210.7734v1`, Section 3, Remark 3.2 (`main.tex` lines 669–676, eq. (3.53)):
  `absGaussianGaugeInv`, `diamagnetic_inequality_3F2_borel`, `diamagnetic_inequality_3F2`,
  `diamagnetic_inequality_2F1_borel`, `diamagnetic_inequality_2F1`.

## Formalization notes

* Literal Theorem 3.1 (`main.tex` eqs. (1.10) and (3.9)) differs as an operator on
  $L^2(\mathbb{C}^n, d\gamma_n)$ from `deformedBerezinCLM` at every $m = 0$ and at $(n, m) = (1, 1)$
  (`deformedBerezinSymbol3F2Literal_zero_ne_deformedBerezin`,
  `deformedBerezinSymbol3F2Literal_one_one_ne_deformedBerezin`, and `_IntroLiteral_` versions).
* Literal eq. (1.11) (`main.tex` line 112) omits the minus sign on $\widetilde{\Delta}$ in
  ${}_2F_1(-\widetilde{\Delta}, n+l; n; 1/2)$, producing a strictly different operator from
  `deformedBerezinCLM 1 0` on $L^2(\mathbb{C}^1, d\gamma_1)$
  (`deformedBerezinSymbol2F1IntroLiteral_one_zero_ne_deformedBerezin`).
-/

public section

namespace Papers.arxiv_1210_7734

open MeasureTheory Complex Polynomial InnerProductSpace Filter
open scoped ENNReal NNReal ContDiff Topology LinearPMap

/-! ### 1. Summability, Theorem 3.1, and Schwartz Kernel Representation -/

section Theorem31Operator

private lemma choose_add_sub_one_le_local (n : ℕ) [NeZero n] (k : ℕ) :
    ((k + (n - 1)).choose k : ℝ) ≤ (n : ℝ) ^ (n - 1) * ((k : ℝ) + 1) ^ (n - 1) := by
  rw [← Nat.choose_symm (Nat.le_add_right k (n - 1)), Nat.add_sub_cancel_left]
  have hkn : ((k + (n - 1) : ℕ) : ℝ) ≤ ((k : ℝ) + 1) * n := by
    exact_mod_cast (by
      nlinarith [NeZero.one_le (n := n), Nat.sub_add_cancel (NeZero.one_le (n := n))] :
      k + (n - 1) ≤ (k + 1) * n)
  exact ((by exact_mod_cast Nat.choose_le_pow (k + (n - 1)) (n - 1) :
      ((k + (n - 1)).choose (n - 1) : ℝ) ≤ ((k + (n - 1) : ℕ) : ℝ) ^ (n - 1)).trans <|
    (pow_le_pow_left₀ (by positivity) hkn (n - 1)).trans_eq (by rw [mul_pow, mul_comm]))

private lemma summable_abs_poly_mul_half_pow (Q : Polynomial ℝ) :
    Summable fun k : ℕ ↦ |Q.eval (k : ℝ)| * (1 / 2 : ℝ) ^ k := by
  have hsum : Summable fun k : ℕ ↦
      (∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i| * (k : ℝ) ^ i) * (1 / 2 : ℝ) ^ k := by
    have hs : Summable fun k : ℕ ↦
        ∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i| * ((k : ℝ) ^ i * (1 / 2 : ℝ) ^ k) :=
      summable_sum fun i _ ↦
        (summable_pow_mul_geometric_of_norm_lt_one i
          (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left |Q.coeff i|
    refine hs.congr fun k ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine hsum.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [Polynomial.eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg k) i : 0 ≤ (k : ℝ) ^ i)]

/-- Rapid Bargmann-dimension summability of `deformedBerezinSymbol3F2 n m`:
$\sum_{k=0}^\infty \|g(k)\| \binom{k + n - 1}{k} < \infty$. -/
theorem summable_deformedBerezinSymbol3F2_mul_choose {n : ℕ} [NeZero n] (m : ℕ) :
    Summable fun k : ℕ ↦
      ‖deformedBerezinSymbol3F2 n m (k : ℝ)‖ * ((k + (n - 1)).choose k : ℝ) := by
  obtain ⟨τ, P, hτ, -, hbd⟩ := deformedBerezinSymbol3F2_decay_eq326 (n := n) m
  let Q : Polynomial ℝ := P * (Polynomial.X + 1) ^ (n - 1)
  refine ((summable_abs_poly_mul_half_pow Q).mul_left (τ * (n : ℝ) ^ (n - 1))).of_nonneg_of_le
    (fun k ↦ mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) fun k ↦ ?_
  have hexp : Real.exp (-Real.log 2 * (k : ℝ)) = (1 / 2 : ℝ) ^ k := by
    rw [neg_mul, Real.exp_neg, Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast,
      ← inv_pow, ← one_div]
  have h1 : ‖deformedBerezinSymbol3F2 n m (k : ℝ)‖ ≤
      τ * |P.eval (k : ℝ)| * (1 / 2 : ℝ) ^ k := by
    calc ‖deformedBerezinSymbol3F2 n m (k : ℝ)‖
        ≤ τ * P.eval (k : ℝ) * Real.exp (-Real.log 2 * (k : ℝ)) := hbd k
      _ = τ * P.eval (k : ℝ) * (1 / 2 : ℝ) ^ k := by rw [hexp]
      _ ≤ τ * |P.eval (k : ℝ)| * (1 / 2 : ℝ) ^ k := by
          gcongr; exact le_abs_self _
  have h2 := choose_add_sub_one_le_local n k
  have hQ : |Q.eval (k : ℝ)| = |P.eval (k : ℝ)| * ((k : ℝ) + 1) ^ (n - 1) := by
    dsimp only [Q]
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((k : ℝ) + 1) ^ (n - 1))]
  calc ‖deformedBerezinSymbol3F2 n m (k : ℝ)‖ * ((k + (n - 1)).choose k : ℝ)
      ≤ (τ * |P.eval (k : ℝ)| * (1 / 2 : ℝ) ^ k) *
          ((n : ℝ) ^ (n - 1) * ((k : ℝ) + 1) ^ (n - 1)) :=
        mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
    _ = (τ * (n : ℝ) ^ (n - 1)) * (|Q.eval (k : ℝ)| * (1 / 2 : ℝ) ^ k) := by
        rw [hQ]; ring

/-- **Theorem 3.1 (`main.tex` lines 318–592, eq. (3.9) repaired)**: on
$L^2(\mathbb{C}^n, d\gamma_n)$ ($n \ge 1$), the phase-deformed magnetic Berezin transform
$\mathfrak{B}_m$ coincides with the magnetic Borel functional calculus $g_m(\widetilde{\Delta})$
where $g_m = \mathrm{deformedBerezinSymbol3F2}\,n\,m$. -/
theorem deformedBerezin_eq_magneticBorelCalculus_3F2 {n : ℕ} [NeZero n] (m : ℕ) :
    magneticBorelCalculus n (deformedBerezinSymbol3F2 n m)
        (measurable_deformedBerezinSymbol3F2 n m) =
      (deformedBerezinCLM n m : Lp ℂ 2 (complexGaussianMeasure n) →ₗ[ℂ]
        Lp ℂ 2 (complexGaussianMeasure n)).toPMap ⊤ := by
  refine magneticBorelCalculus_eq_toPMap_of_eqOn_smoothCompactDomain n
    (measurable_deformedBerezinSymbol3F2 n m) (exists_bound_deformedBerezinSymbol3F2_nat m)
    (deformedBerezinCLM n m) fun φ ↦ ?_
  obtain ⟨ψ, hψ_cd, hψ_cpt, hψ_ae⟩ := (mem_smoothCompactDomain_iff (n := n) φ.1).mp φ.2
  have hmem := hψ_cd.continuous.memLp_of_hasCompactSupport hψ_cpt (p := 2)
    (μ := complexGaussianMeasure n)
  have hφ_eq : (φ : Lp ℂ 2 (complexGaussianMeasure n)) = hmem.toLp ψ :=
    Lp.ext (hψ_ae.trans hmem.coeFn_toLp.symm)
  have hdom : hmem.toLp ψ ∈ (magneticBorelCalculus n (deformedBerezinSymbol3F2 n m)
      (measurable_deformedBerezinSymbol3F2 n m)).domain := by
    rw [magneticBorelCalculus_domain_eq_top_of_bdd n _
      (exists_bound_deformedBerezinSymbol3F2_nat m)]
    trivial
  have hcal_ae := coeFn_magneticBorelCalculus_toLp_eq_tsum_integral
    (measurable_deformedBerezinSymbol3F2 n m)
    (summable_deformedBerezinSymbol3F2_mul_choose m) hψ_cd hψ_cpt
  apply Lp.ext
  have harg_eq : magneticBorelCalculus n (deformedBerezinSymbol3F2 n m)
      (measurable_deformedBerezinSymbol3F2 n m)
      ⟨(φ : Lp ℂ 2 (complexGaussianMeasure n)), by
        rw [magneticBorelCalculus_domain_eq_top_of_bdd n _
          (exists_bound_deformedBerezinSymbol3F2_nat m)]
        trivial⟩ =
      magneticBorelCalculus n (deformedBerezinSymbol3F2 n m)
        (measurable_deformedBerezinSymbol3F2 n m) ⟨hmem.toLp ψ, hdom⟩ := by
    congr 1; exact Subtype.ext hφ_eq
  rw [harg_eq]
  filter_upwards [coeFn_deformedBerezinCLM m (φ : Lp ℂ 2 (complexGaussianMeasure n)),
    hcal_ae] with z hz1 hz2
  have hB_eq : deformedBerezinTransform n m (φ : Lp ℂ 2 (complexGaussianMeasure n)) z =
      deformedBerezinTransform n m ψ z := by
    rw [deformedBerezinTransform_apply, deformedBerezinTransform_apply]
    congr 1
    exact integral_congr_ae (hψ_ae.mono fun w hw ↦ by
      have hw' : (φ : EuclideanSpace ℂ (Fin n) → ℂ) w = ψ w := hw
      dsimp only; rw [hw'])
  have hhas := hasSum_deformedBerezinSymbol3F2_mul_integral_bargmannKernel m
    hψ_cd.continuous hψ_cpt z
  rw [hz1, hB_eq, hz2, hhas.tsum_eq]

/-- Everywhere-definedness of `magneticBorelCalculus n (deformedBerezinSymbol3F2 n m)`. -/
@[simp]
theorem deformedBerezinSymbol3F2_domain_eq_top {n : ℕ} [NeZero n] (m : ℕ) :
    (magneticBorelCalculus n (deformedBerezinSymbol3F2 n m)
      (measurable_deformedBerezinSymbol3F2 n m)).domain = ⊤ :=
  magneticBorelCalculus_domain_eq_top_of_bdd n (measurable_deformedBerezinSymbol3F2 n m)
    (exists_bound_deformedBerezinSymbol3F2_nat m)

/-- Domain-evaluation form of Theorem 3.1 for every $\varphi \in L^2(\mathbb{C}^n, d\gamma_n)$. -/
theorem magneticBorelCalculus_deformedBerezinSymbol3F2_apply {n : ℕ} [NeZero n] (m : ℕ)
    (φ : Lp ℂ 2 (complexGaussianMeasure n))
    (hφ : φ ∈ (magneticBorelCalculus n (deformedBerezinSymbol3F2 n m)
      (measurable_deformedBerezinSymbol3F2 n m)).domain := by
      rw [deformedBerezinSymbol3F2_domain_eq_top]; trivial) :
    magneticBorelCalculus n (deformedBerezinSymbol3F2 n m)
        (measurable_deformedBerezinSymbol3F2 n m) ⟨φ, hφ⟩ =
      deformedBerezinCLM n m φ := by
  simpa using (LinearPMap.ext_iff.mp (deformedBerezin_eq_magneticBorelCalculus_3F2 (n := n) m)).2
    (hf := hφ) (hg := trivial)

/-- Exact Schwartz kernel identity for `deformedBerezinSymbol3F2 n m` (`main.tex` eq. (3.11)):
$\Psi_{g_m}(z, w) = \left(\frac{m!}{(n)_m}\right)^2 e^{\langle z, w \rangle - \|z - w\|^2}
(L_m^{n-1}(\|z - w\|^2))^2$. -/
theorem magneticSchwartzKernel_deformedBerezinSymbol3F2 {n : ℕ} [NeZero n] (m : ℕ)
    (z w : EuclideanSpace ℂ (Fin n)) :
    magneticSchwartzKernel n (deformedBerezinSymbol3F2 n m) z w =
      ((((m.factorial : ℝ) / pochhammerNat n m) ^ 2 : ℝ) : ℂ) *
        Complex.exp (askourInner z w - ((‖z - w‖ ^ 2 : ℝ) : ℂ)) *
        ((((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2)) ^ 2 : ℝ) : ℂ) := by
  rw [magneticSchwartzKernel_eq_tsum_generalizedBargmannKernel
    (summable_deformedBerezinSymbol3F2_mul_choose m) z w]
  exact ((hasSum_generalizedBargmannKernel_mul_deformedBerezinSymbol3F2 m z w).congr_fun
    fun k ↦ mul_comm _ _).tsum_eq

/-- Schwartz-kernel integral representation (`main.tex` eq. (2.10) & line 591) of
$\mathfrak{B}_m \varphi$ on $C_c^\infty(\mathbb{C}^n)$. -/
theorem deformedBerezin_eq_integral_magneticSchwartzKernel {n : ℕ} [NeZero n] (m : ℕ)
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ) (hcpt : HasCompactSupport φ) :
    let hmem := hφ.continuous.memLp_of_hasCompactSupport hcpt (p := 2)
      (μ := complexGaussianMeasure n)
    ((deformedBerezinCLM n m (hmem.toLp φ) :
        Lp ℂ 2 (complexGaussianMeasure n)) : EuclideanSpace ℂ (Fin n) → ℂ)
      =ᵐ[complexGaussianMeasure n]
        fun z ↦ ∫ w, magneticSchwartzKernel n (deformedBerezinSymbol3F2 n m) z w * φ w
          ∂complexGaussianMeasure n := by
  dsimp only
  let hmem := hφ.continuous.memLp_of_hasCompactSupport hcpt (p := 2)
    (μ := complexGaussianMeasure n)
  let hdom := mem_magneticBorelCalculus_domain_of_summable_choose
    (measurable_deformedBerezinSymbol3F2 n m) (summable_deformedBerezinSymbol3F2_mul_choose m)
    (hmem.toLp φ)
  have hcal := coeFn_magneticBorelCalculus_toLp_eq_integral_magneticSchwartzKernel
    (measurable_deformedBerezinSymbol3F2 n m) (summable_deformedBerezinSymbol3F2_mul_choose m)
    hφ hcpt
  have hop := magneticBorelCalculus_deformedBerezinSymbol3F2_apply m (hmem.toLp φ) hdom
  exact (hop ▸ hcal)

end Theorem31Operator

/-! ### 2. Operator-Level Counterexamples for Literal Eqs. (1.10) and (3.9) -/

section Theorem31Counterexamples

private lemma inner_complexHermiteHilbertBasis_self {n : ℕ}
    (p : (Fin n → ℕ) × (Fin n → ℕ)) :
    ⟪complexHermiteHilbertBasis n p, complexHermiteHilbertBasis n p⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, (complexHermiteHilbertBasis n).orthonormal.1 p]; simp

private lemma deformedBerezinSymbol3F2_zero_zero {n : ℕ} [NeZero n] :
    deformedBerezinSymbol3F2 n 0 0 = ((Real.pi / 2 : ℝ) ^ n : ℂ) := by
  let e : Lp ℂ 2 (complexGaussianMeasure n) := complexHermiteHilbertBasis n (0, 0)
  have hmem : MemLp (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ)) 2 (complexGaussianMeasure n) :=
    memLp_const (1 : ℂ)
  have hsqrt : ∀ m : ℕ, (Real.sqrt Real.pi) ^ m = Real.sqrt (Real.pi ^ m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, ih, Real.sqrt_mul (pow_nonneg Real.pi_pos.le k)]
  have hc_one : e = ((Real.sqrt (Real.pi ^ n) : ℝ) : ℂ)⁻¹ • hmem.toLp (fun _ ↦ (1 : ℂ)) := by
    rw [show e = complexHermiteHilbertBasis n (0, 0) from rfl, complexHermiteHilbertBasis_eq_toLp]
    apply Lp.ext
    filter_upwards [(memLp_complexHermiteFun (n := n) 0 0).coeFn_toLp,
      Lp.coeFn_smul (((Real.sqrt (Real.pi ^ n) : ℝ) : ℂ)⁻¹) (hmem.toLp _),
      hmem.coeFn_toLp] with z hz1 hz2 hz3
    rw [hz1, hz2, Pi.smul_apply, smul_eq_mul, hz3, mul_one, complexHermiteFun_apply]
    simp only [Pi.zero_apply, complexHermiteFun1D_apply, complexHermite1D_zero_zero,
      Nat.factorial_zero, Nat.cast_one, mul_one, Finset.prod_const, Finset.card_fin,
      one_div]
    rw [inv_pow, ← Complex.ofReal_pow, hsqrt n]
  have hclm_e : deformedBerezinCLM n 0 e = ((Real.pi / 2 : ℝ) ^ n : ℂ) • e := by
    rw [hc_one, map_smul, smul_comm]
    congr 1
    apply Lp.ext
    filter_upwards [coeFn_deformedBerezinCLM 0 (hmem.toLp (fun _ ↦ (1 : ℂ))),
      Lp.coeFn_smul (((Real.pi / 2 : ℝ) ^ n : ℂ)) (hmem.toLp (fun _ ↦ (1 : ℂ))),
      hmem.coeFn_toLp] with z hz1 hz2 hz3
    have htr : deformedBerezinTransform n 0 (hmem.toLp (fun _ ↦ (1 : ℂ))) z =
        deformedBerezinTransform n 0 (fun _ ↦ (1 : ℂ)) z := by
      rw [deformedBerezinTransform_apply, deformedBerezinTransform_apply]
      congr 1
      exact integral_congr_ae (hmem.coeFn_toLp.mono fun w hw ↦ by
        have hw' : (hmem.toLp (fun _ ↦ (1 : ℂ)) : _ → ℂ) w = 1 := hw
        dsimp only; rw [hw'])
    rw [hz1, htr, deformedBerezinTransform_zero_const_one, hz2, Pi.smul_apply, smul_eq_mul, hz3,
      mul_one]
    push_cast; rfl
  have hcal_e : magneticBorelCalculus n (deformedBerezinSymbol3F2 n 0)
      (measurable_deformedBerezinSymbol3F2 n 0)
      ⟨e, complexHermiteHilbertBasis_mem_magneticBorelCalculus_domain n _ (0, 0)⟩ =
      deformedBerezinSymbol3F2 n 0 0 • e := by
    simpa using magneticBorelCalculus_complexHermiteHilbertBasis n
      (measurable_deformedBerezinSymbol3F2 n 0) (0, 0)
  have hboth : deformedBerezinSymbol3F2 n 0 0 • e = ((Real.pi / 2 : ℝ) ^ n : ℂ) • e := by
    rw [← hcal_e, ← hclm_e, ← magneticBorelCalculus_deformedBerezinSymbol3F2_apply 0 e
      (complexHermiteHilbertBasis_mem_magneticBorelCalculus_domain n _ (0, 0))]
  have hinn := congrArg (fun x ↦ ⟪e, x⟫_ℂ) hboth
  have he_self : ⟪e, e⟫_ℂ = 1 := inner_complexHermiteHilbertBasis_self _
  simp only [inner_smul_right, he_self, mul_one] at hinn
  exact hinn

/-- **Operator counterexample to literal eq. (3.9) at $m = 0$**: because
`deformedBerezinSymbol3F2Literal n 0 = 0`, its magnetic Borel calculus is the zero operator, whereas
`deformedBerezinCLM n 0 ≠ 0`. -/
theorem deformedBerezinSymbol3F2Literal_zero_ne_deformedBerezin {n : ℕ} [NeZero n] :
    magneticBorelCalculus n (deformedBerezinSymbol3F2Literal n 0)
        (measurable_deformedBerezinSymbol3F2Literal n 0) ≠
      (deformedBerezinCLM n 0 : Lp ℂ 2 (complexGaussianMeasure n) →ₗ[ℂ]
        Lp ℂ 2 (complexGaussianMeasure n)).toPMap ⊤ := by
  intro heq
  let e : Lp ℂ 2 (complexGaussianMeasure n) := complexHermiteHilbertBasis n (0, 0)
  have he_dom := complexHermiteHilbertBasis_mem_magneticBorelCalculus_domain n
    (measurable_deformedBerezinSymbol3F2Literal n 0) (0, 0)
  have h1 := (LinearPMap.ext_iff.mp heq).2 (x := e) (hf := he_dom) (hg := trivial)
  have hL : magneticBorelCalculus n (deformedBerezinSymbol3F2Literal n 0)
      (measurable_deformedBerezinSymbol3F2Literal n 0) ⟨e, he_dom⟩ = 0 := by
    simpa [deformedBerezinSymbol3F2Literal_zero] using
      magneticBorelCalculus_complexHermiteHilbertBasis n
        (measurable_deformedBerezinSymbol3F2Literal n 0) (0, 0)
  have hR : ((deformedBerezinCLM n 0 : Lp ℂ 2 (complexGaussianMeasure n) →ₗ[ℂ]
      Lp ℂ 2 (complexGaussianMeasure n)).toPMap ⊤) ⟨e, trivial⟩ =
      ((Real.pi / 2 : ℝ) ^ n : ℂ) • e := by
    change deformedBerezinCLM n 0 e = _
    rw [← magneticBorelCalculus_deformedBerezinSymbol3F2_apply 0 e
      (complexHermiteHilbertBasis_mem_magneticBorelCalculus_domain n _ (0, 0))]
    simpa [deformedBerezinSymbol3F2_zero_zero] using
      magneticBorelCalculus_complexHermiteHilbertBasis n
        (measurable_deformedBerezinSymbol3F2 n 0) (0, 0)
  rw [hL, hR] at h1
  have hinn := congrArg (fun x ↦ ⟪e, x⟫_ℂ) h1
  have he_self : ⟪e, e⟫_ℂ = 1 := inner_complexHermiteHilbertBasis_self _
  simp only [inner_zero_right, inner_smul_right, he_self, mul_one] at hinn
  have hpos : (0 : ℝ) < (Real.pi / 2) ^ n := by positivity
  exact hpos.ne' (Complex.ofReal_eq_zero.mp (by simpa using hinn.symm))

/-- **Operator counterexample to literal eq. (1.10) at $m = 0$**:
`deformedBerezinSymbol3F2IntroLiteral n 0 = 0`, so its Borel calculus differs from
`deformedBerezinCLM n 0`. -/
theorem deformedBerezinSymbol3F2IntroLiteral_zero_ne_deformedBerezin {n : ℕ} [NeZero n] :
    magneticBorelCalculus n (deformedBerezinSymbol3F2IntroLiteral n 0)
        (measurable_deformedBerezinSymbol3F2IntroLiteral n 0) ≠
      (deformedBerezinCLM n 0 : Lp ℂ 2 (complexGaussianMeasure n) →ₗ[ℂ]
        Lp ℂ 2 (complexGaussianMeasure n)).toPMap ⊤ := by
  intro heq
  let e : Lp ℂ 2 (complexGaussianMeasure n) := complexHermiteHilbertBasis n (0, 0)
  have he_dom := complexHermiteHilbertBasis_mem_magneticBorelCalculus_domain n
    (measurable_deformedBerezinSymbol3F2IntroLiteral n 0) (0, 0)
  have h1 := (LinearPMap.ext_iff.mp heq).2 (x := e) (hf := he_dom) (hg := trivial)
  have hL : magneticBorelCalculus n (deformedBerezinSymbol3F2IntroLiteral n 0)
      (measurable_deformedBerezinSymbol3F2IntroLiteral n 0) ⟨e, he_dom⟩ = 0 := by
    simpa [deformedBerezinSymbol3F2IntroLiteral_zero] using
      magneticBorelCalculus_complexHermiteHilbertBasis n
        (measurable_deformedBerezinSymbol3F2IntroLiteral n 0) (0, 0)
  have hR : ((deformedBerezinCLM n 0 : Lp ℂ 2 (complexGaussianMeasure n) →ₗ[ℂ]
      Lp ℂ 2 (complexGaussianMeasure n)).toPMap ⊤) ⟨e, trivial⟩ =
      ((Real.pi / 2 : ℝ) ^ n : ℂ) • e := by
    change deformedBerezinCLM n 0 e = _
    rw [← magneticBorelCalculus_deformedBerezinSymbol3F2_apply 0 e
      (complexHermiteHilbertBasis_mem_magneticBorelCalculus_domain n _ (0, 0))]
    simpa [deformedBerezinSymbol3F2_zero_zero] using
      magneticBorelCalculus_complexHermiteHilbertBasis n
        (measurable_deformedBerezinSymbol3F2 n 0) (0, 0)
  rw [hL, hR] at h1
  have hinn := congrArg (fun x ↦ ⟪e, x⟫_ℂ) h1
  have he_self : ⟪e, e⟫_ℂ = 1 := inner_complexHermiteHilbertBasis_self _
  simp only [inner_zero_right, inner_smul_right, he_self, mul_one] at hinn
  have hpos : (0 : ℝ) < (Real.pi / 2) ^ n := by positivity
  exact hpos.ne' (Complex.ofReal_eq_zero.mp (by simpa using hinn.symm))

/-- **Operator counterexample to literal eq. (3.9) at $(n, m) = (1, 1)$**
(`main.tex` lines 323–335). -/
theorem deformedBerezinSymbol3F2Literal_one_one_ne_deformedBerezin :
    magneticBorelCalculus 1 (deformedBerezinSymbol3F2Literal 1 1)
        (measurable_deformedBerezinSymbol3F2Literal 1 1) ≠
      (deformedBerezinCLM 1 1 : Lp ℂ 2 (complexGaussianMeasure 1) →ₗ[ℂ]
        Lp ℂ 2 (complexGaussianMeasure 1)).toPMap ⊤ := by
  intro heq
  let e : Lp ℂ 2 (complexGaussianMeasure 1) := complexHermiteHilbertBasis 1 (0, 0)
  have he_dom := complexHermiteHilbertBasis_mem_magneticBorelCalculus_domain 1
    (measurable_deformedBerezinSymbol3F2Literal 1 1) (0, 0)
  have h1 := (LinearPMap.ext_iff.mp heq).2 (x := e) (hf := he_dom) (hg := trivial)
  have hL : magneticBorelCalculus 1 (deformedBerezinSymbol3F2Literal 1 1)
      (measurable_deformedBerezinSymbol3F2Literal 1 1) ⟨e, he_dom⟩ =
      deformedBerezinSymbol3F2Literal 1 1 0 • e := by
    simpa using magneticBorelCalculus_complexHermiteHilbertBasis 1
      (measurable_deformedBerezinSymbol3F2Literal 1 1) (0, 0)
  have hR : ((deformedBerezinCLM 1 1 : Lp ℂ 2 (complexGaussianMeasure 1) →ₗ[ℂ]
      Lp ℂ 2 (complexGaussianMeasure 1)).toPMap ⊤) ⟨e, trivial⟩ =
      deformedBerezinSymbol3F2 1 1 0 • e := by
    change deformedBerezinCLM 1 1 e = _
    rw [← magneticBorelCalculus_deformedBerezinSymbol3F2_apply 1 e
      (complexHermiteHilbertBasis_mem_magneticBorelCalculus_domain 1 _ (0, 0))]
    simpa using magneticBorelCalculus_complexHermiteHilbertBasis 1
      (measurable_deformedBerezinSymbol3F2 1 1) (0, 0)
  rw [hL, hR] at h1
  have hinn := congrArg (fun x ↦ ⟪e, x⟫_ℂ) h1
  have he_self : ⟪e, e⟫_ℂ = 1 := inner_complexHermiteHilbertBasis_self _
  simp only [inner_smul_right, he_self, mul_one] at hinn
  exact deformedBerezinSymbol3F2Literal_one_one_zero_ne hinn

/-- **Operator counterexample to literal eq. (1.10) at $(n, m) = (1, 1)$**
(`main.tex` lines 96–108). -/
theorem deformedBerezinSymbol3F2IntroLiteral_one_one_ne_deformedBerezin :
    magneticBorelCalculus 1 (deformedBerezinSymbol3F2IntroLiteral 1 1)
        (measurable_deformedBerezinSymbol3F2IntroLiteral 1 1) ≠
      (deformedBerezinCLM 1 1 : Lp ℂ 2 (complexGaussianMeasure 1) →ₗ[ℂ]
        Lp ℂ 2 (complexGaussianMeasure 1)).toPMap ⊤ := by
  intro heq
  let e : Lp ℂ 2 (complexGaussianMeasure 1) := complexHermiteHilbertBasis 1 (0, 0)
  have he_dom := complexHermiteHilbertBasis_mem_magneticBorelCalculus_domain 1
    (measurable_deformedBerezinSymbol3F2IntroLiteral 1 1) (0, 0)
  have h1 := (LinearPMap.ext_iff.mp heq).2 (x := e) (hf := he_dom) (hg := trivial)
  have hL : magneticBorelCalculus 1 (deformedBerezinSymbol3F2IntroLiteral 1 1)
      (measurable_deformedBerezinSymbol3F2IntroLiteral 1 1) ⟨e, he_dom⟩ =
      deformedBerezinSymbol3F2IntroLiteral 1 1 0 • e := by
    simpa using magneticBorelCalculus_complexHermiteHilbertBasis 1
      (measurable_deformedBerezinSymbol3F2IntroLiteral 1 1) (0, 0)
  have hR : ((deformedBerezinCLM 1 1 : Lp ℂ 2 (complexGaussianMeasure 1) →ₗ[ℂ]
      Lp ℂ 2 (complexGaussianMeasure 1)).toPMap ⊤) ⟨e, trivial⟩ =
      deformedBerezinSymbol3F2 1 1 0 • e := by
    change deformedBerezinCLM 1 1 e = _
    rw [← magneticBorelCalculus_deformedBerezinSymbol3F2_apply 1 e
      (complexHermiteHilbertBasis_mem_magneticBorelCalculus_domain 1 _ (0, 0))]
    simpa using magneticBorelCalculus_complexHermiteHilbertBasis 1
      (measurable_deformedBerezinSymbol3F2 1 1) (0, 0)
  rw [hL, hR] at h1
  have hinn := congrArg (fun x ↦ ⟪e, x⟫_ℂ) h1
  have he_self : ⟪e, e⟫_ℂ = 1 := inner_complexHermiteHilbertBasis_self _
  simp only [inner_smul_right, he_self, mul_one] at hinn
  exact deformedBerezinSymbol3F2IntroLiteral_one_one_zero_ne hinn

end Theorem31Counterexamples

/-! ### 3. Theorem 3.2 (${}_2F_1$ Functional Calculus) and Literal Eq. (1.11) Counterexample -/

section Theorem32Operator

/-- **Theorem 3.2 (`main.tex` lines 607–668, eq. (3.41))**: on $L^2(\mathbb{C}^n, d\gamma_n)$
($n \ge 1$), the phase-deformed magnetic Berezin transform $\mathfrak{B}_m$ coincides with the
magnetic Borel functional calculus $g_m(\widetilde{\Delta})$ where $g_m =
\mathrm{deformedBerezinSymbol2F1}\,n\,m$. -/
theorem deformedBerezin_eq_magneticBorelCalculus_2F1 {n : ℕ} [NeZero n] (m : ℕ) :
    magneticBorelCalculus n (deformedBerezinSymbol2F1 n m)
        (measurable_deformedBerezinSymbol2F1 n m) =
      (deformedBerezinCLM n m : Lp ℂ 2 (complexGaussianMeasure n) →ₗ[ℂ]
        Lp ℂ 2 (complexGaussianMeasure n)).toPMap ⊤ := by
  obtain ⟨M, hM⟩ := exists_bound_deformedBerezinSymbol3F2_nat (n := n) m
  have hbdd : ∃ M : ℝ, ∀ k : ℕ, ‖deformedBerezinSymbol2F1 n m (k : ℝ)‖ ≤ M :=
    ⟨M, fun k ↦ by rw [deformedBerezinSymbol2F1_natCast_eq]; exact hM k⟩
  refine magneticBorelCalculus_eq_toPMap_of_eigenbasis n (measurable_deformedBerezinSymbol2F1 n m)
    hbdd (deformedBerezinCLM n m) fun p ↦ ?_
  rw [← magneticBorelCalculus_deformedBerezinSymbol3F2_apply m (complexHermiteHilbertBasis n p)
      (complexHermiteHilbertBasis_mem_magneticBorelCalculus_domain n _ p),
    magneticBorelCalculus_complexHermiteHilbertBasis, deformedBerezinSymbol2F1_natCast_eq]

/-- Direct equality between the Theorem 3.1 (${}_3\tilde{F}_2$) and Theorem 3.2 (${}_2F_1$)
magnetic Borel functional calculi. -/
theorem deformedBerezinSymbol3F2_calculus_eq_2F1 {n : ℕ} [NeZero n] (m : ℕ) :
    magneticBorelCalculus n (deformedBerezinSymbol3F2 n m)
        (measurable_deformedBerezinSymbol3F2 n m) =
      magneticBorelCalculus n (deformedBerezinSymbol2F1 n m)
        (measurable_deformedBerezinSymbol2F1 n m) :=
  (deformedBerezin_eq_magneticBorelCalculus_3F2 m).trans
    (deformedBerezin_eq_magneticBorelCalculus_2F1 m).symm

/-- Everywhere-definedness of `magneticBorelCalculus n (deformedBerezinSymbol2F1 n m)`. -/
@[simp]
theorem deformedBerezinSymbol2F1_domain_eq_top {n : ℕ} [NeZero n] (m : ℕ) :
    (magneticBorelCalculus n (deformedBerezinSymbol2F1 n m)
      (measurable_deformedBerezinSymbol2F1 n m)).domain = ⊤ := by
  rw [deformedBerezin_eq_magneticBorelCalculus_2F1]; rfl

/-- Domain-evaluation form of Theorem 3.2 for every $\varphi \in L^2(\mathbb{C}^n, d\gamma_n)$. -/
theorem magneticBorelCalculus_deformedBerezinSymbol2F1_apply {n : ℕ} [NeZero n] (m : ℕ)
    (φ : Lp ℂ 2 (complexGaussianMeasure n))
    (hφ : φ ∈ (magneticBorelCalculus n (deformedBerezinSymbol2F1 n m)
      (measurable_deformedBerezinSymbol2F1 n m)).domain := by
      rw [deformedBerezinSymbol2F1_domain_eq_top]; trivial) :
    magneticBorelCalculus n (deformedBerezinSymbol2F1 n m)
        (measurable_deformedBerezinSymbol2F1 n m) ⟨φ, hφ⟩ =
      deformedBerezinCLM n m φ := by
  simpa using (LinearPMap.ext_iff.mp (deformedBerezin_eq_magneticBorelCalculus_2F1 (n := n) m)).2
    (hf := hφ) (hg := trivial)

/-- Literal eq. (1.11) Borel symbol (`main.tex` line 112), writing `F(\widetilde{\Delta}, n+l,
n; 1/2)` with unnegated `+\lambda` instead of `-\lambda`. -/
noncomputable def deformedBerezinSymbol2F1IntroLiteral (n m : ℕ) (lam : ℝ) : ℂ :=
  if 0 ≤ lam then
    ((((2 : ℝ) ^ (-(n : ℤ)) * Real.pi ^ n / Real.Gamma n) *
      ((m.factorial : ℝ) / pochhammerNat n m) ^ 2 *
      ∑ l ∈ Finset.range (2 * m + 1),
        (2 : ℝ) ^ (-(l : ℤ)) * askourSigmaCoeff n m l *
          (Real.Gamma (n + l) / (l.factorial : ℝ)) *
          ordinaryHypergeometric lam (n + l) n (1 / 2) : ℝ) : ℂ)
  else 0

theorem deformedBerezinSymbol2F1IntroLiteral_def (n m : ℕ) :
    deformedBerezinSymbol2F1IntroLiteral n m = fun lam : ℝ ↦ if 0 ≤ lam then
      ((((2 : ℝ) ^ (-(n : ℤ)) * Real.pi ^ n / Real.Gamma n) *
        ((m.factorial : ℝ) / pochhammerNat n m) ^ 2 *
        ∑ l ∈ Finset.range (2 * m + 1),
          (2 : ℝ) ^ (-(l : ℤ)) * askourSigmaCoeff n m l *
            (Real.Gamma (n + l) / (l.factorial : ℝ)) *
            ordinaryHypergeometric lam (n + l) n (1 / 2) : ℝ) : ℂ) else 0 := by rfl

/-- Measurability of `deformedBerezinSymbol2F1IntroLiteral n m`. -/
theorem measurable_deformedBerezinSymbol2F1IntroLiteral (n m : ℕ) :
    Measurable (deformedBerezinSymbol2F1IntroLiteral n m) := by
  have hmeas : ∀ l : ℕ, Measurable fun lam : ℝ ↦
      ordinaryHypergeometric lam ((n : ℝ) + l) n (1 / 2 : ℝ) := fun l ↦ by
    have hx : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
    rw [show (fun lam : ℝ ↦ ordinaryHypergeometric lam ((n : ℝ) + l) n (1 / 2 : ℝ)) = fun lam ↦
        ∑' k : ℕ, ordinaryHypergeometricCoefficient lam ((n : ℝ) + l) n k * (1 / 2 : ℝ) ^ k
      from funext fun lam ↦ (hasSum_ordinaryHypergeometric lam _ n hx).tsum_eq.symm]
    exact measurable_of_tendsto_metrizable (f := fun N lam ↦ ∑ k ∈ Finset.range N,
        ordinaryHypergeometricCoefficient lam ((n : ℝ) + l) n k * (1 / 2 : ℝ) ^ k)
      (fun N ↦ Finset.measurable_sum _ fun k _ ↦ Measurable.mul
        ((by dsimp only [ordinaryHypergeometricCoefficient]; fun_prop : Continuous fun lam : ℝ ↦
          ordinaryHypergeometricCoefficient lam ((n : ℝ) + l) n k).measurable)
        measurable_const) (tendsto_pi_nhds.mpr fun lam ↦ by
          rw [(hasSum_ordinaryHypergeometric lam ((n : ℝ) + l) n hx).tsum_eq]
          exact (hasSum_ordinaryHypergeometric lam ((n : ℝ) + l) n hx).tendsto_sum_nat)
  exact Measurable.ite measurableSet_Ici (Complex.measurable_ofReal.comp <| measurable_const.mul <|
    Finset.measurable_sum _ fun l _ ↦ measurable_const.mul (hmeas l)) measurable_const

private lemma ordinaryHypergeometric_one_one_one_half :
    ordinaryHypergeometric (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 / 2 : ℝ) = (2 : ℝ) := by
  have hx : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  rw [← (hasSum_ordinaryHypergeometric (1 : ℝ) 1 1 hx).tsum_eq]
  have hterm : (fun k : ℕ ↦ ordinaryHypergeometricCoefficient (1 : ℝ) 1 1 k * (1 / 2 : ℝ) ^ k) =
      fun k : ℕ ↦ (1 / 2 : ℝ) ^ k := funext fun k ↦ by
    dsimp only [ordinaryHypergeometricCoefficient]
    have hpoch : (ascPochhammer ℝ k).eval (1 : ℝ) = (k.factorial : ℝ) := by
      rw [ascPochhammer_eval_one]
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [hpoch]; field_simp [hkf]
  rw [hterm, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma ordinaryHypergeometric_neg_one_one_one_half :
    ordinaryHypergeometric (-1 : ℝ) (1 : ℝ) (1 : ℝ) (1 / 2 : ℝ) = (1 / 2 : ℝ) := by
  have hx : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  rw [← (hasSum_ordinaryHypergeometric (-1 : ℝ) 1 1 hx).tsum_eq]
  rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
    have hk2 : 2 ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hzero : (ascPochhammer ℝ (m + 2)).eval (-1 : ℝ) = 0 :=
      (ascPochhammer_eval_eq_zero_iff (m + 2) (-1 : ℝ)).2 ⟨1, by omega, by norm_num⟩
    simp [ordinaryHypergeometricCoefficient, hzero]]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_zero, ascPochhammer_one,
    Polynomial.eval_one, Polynomial.eval_X, Nat.factorial_zero, Nat.factorial_one]
  norm_num

/-- **Operator counterexample to literal eq. (1.11) (`main.tex` line 112)**: omitting the minus
sign on $\widetilde{\Delta}$ gives eigenvalue $\pi$ instead of $\pi / 4$ on the $\lambda = 1$ mode
$h_{0,1}$ of $L^2(\mathbb{C}^1, d\gamma_1)$. -/
theorem deformedBerezinSymbol2F1IntroLiteral_one_zero_ne_deformedBerezin :
    magneticBorelCalculus 1 (deformedBerezinSymbol2F1IntroLiteral 1 0)
        (measurable_deformedBerezinSymbol2F1IntroLiteral 1 0) ≠
      (deformedBerezinCLM 1 0 : Lp ℂ 2 (complexGaussianMeasure 1) →ₗ[ℂ]
        Lp ℂ 2 (complexGaussianMeasure 1)).toPMap ⊤ := by
  intro heq
  let p : (Fin 1 → ℕ) × (Fin 1 → ℕ) := (0, fun _ ↦ 1)
  let e : Lp ℂ 2 (complexGaussianMeasure 1) := complexHermiteHilbertBasis 1 p
  have hp_eig : ∑ j : Fin 1, p.2 j = 1 := by simp [p]
  have he_dom := complexHermiteHilbertBasis_mem_magneticBorelCalculus_domain 1
    (measurable_deformedBerezinSymbol2F1IntroLiteral 1 0) p
  have h1 := (LinearPMap.ext_iff.mp heq).2 (x := e) (hf := he_dom) (hg := trivial)
  have hL : magneticBorelCalculus 1 (deformedBerezinSymbol2F1IntroLiteral 1 0)
      (measurable_deformedBerezinSymbol2F1IntroLiteral 1 0) ⟨e, he_dom⟩ =
      deformedBerezinSymbol2F1IntroLiteral 1 0 1 • e := by
    simpa [p] using magneticBorelCalculus_complexHermiteHilbertBasis 1
      (measurable_deformedBerezinSymbol2F1IntroLiteral 1 0) p
  have hR : ((deformedBerezinCLM 1 0 : Lp ℂ 2 (complexGaussianMeasure 1) →ₗ[ℂ]
      Lp ℂ 2 (complexGaussianMeasure 1)).toPMap ⊤) ⟨e, trivial⟩ =
      deformedBerezinSymbol2F1 1 0 1 • e := by
    change deformedBerezinCLM 1 0 e = _
    rw [← magneticBorelCalculus_deformedBerezinSymbol2F1_apply 0 e
      (complexHermiteHilbertBasis_mem_magneticBorelCalculus_domain 1 _ p)]
    simpa [p] using magneticBorelCalculus_complexHermiteHilbertBasis 1
      (measurable_deformedBerezinSymbol2F1 1 0) p
  rw [hL, hR] at h1
  have hinn := congrArg (fun x ↦ ⟪e, x⟫_ℂ) h1
  have he_self : ⟪e, e⟫_ℂ = 1 := inner_complexHermiteHilbertBasis_self _
  simp only [inner_smul_right, he_self, mul_one] at hinn
  have hval_lit : deformedBerezinSymbol2F1IntroLiteral 1 0 1 = (Real.pi : ℂ) := by
    rw [deformedBerezinSymbol2F1IntroLiteral_def]
    dsimp only
    rw [ite_eq_left zero_le_one, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.cast_zero, Nat.cast_one, add_zero, neg_zero, zpow_zero, one_mul, mul_one,
      pow_one, zpow_neg, zpow_one, Nat.factorial_zero, pochhammerNat_zero_right, Real.Gamma_one,
      div_one]
    rw [ordinaryHypergeometric_one_one_one_half]
    simp [askourSigmaCoeff_def]
    ring
  have hval_true : deformedBerezinSymbol2F1 1 0 1 = ((Real.pi / 4 : ℝ) : ℂ) := by
    rw [deformedBerezinSymbol2F1_def]
    dsimp only
    rw [ite_eq_left zero_le_one, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.cast_zero, Nat.cast_one, add_zero, neg_zero, zpow_zero, one_mul, mul_one,
      pow_one, zpow_neg, zpow_one, Nat.factorial_zero, pochhammerNat_zero_right, Real.Gamma_one,
      div_one]
    rw [ordinaryHypergeometric_neg_one_one_one_half]
    simp [askourSigmaCoeff_def]
    ring
  rw [hval_lit, hval_true] at hinn
  have hre := congrArg Complex.re hinn
  simp only [Complex.ofReal_re] at hre
  linarith [Real.pi_pos]

end Theorem32Operator

/-! ### 4. Remark 3.2: Diamagnetic-Type Inequality (Eq. (3.53)) -/

section Remark32Diamagnetic

/-- The $L^2(\mathbb{C}^n, d\nu)$ vector $z \mapsto e^{-\|z\|^2 / 2} |\varphi(z)|$ obtained by
applying the inverse Gaussian gauge $Q^{-1}$ (`gaussianGaugeUnitary`) to $|\varphi| \in
L^2(\mathbb{C}^n, d\gamma_n)$. -/
noncomputable def absGaussianGaugeInv {n : ℕ}
    (φ : Lp ℂ 2 (complexGaussianMeasure n)) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n))) :=
  (gaussianGaugeUnitary n).symm ((Complex.ofRealCLM.comp_memLp' (Lp.memLp φ).norm).toLp _)

/-- Almost-everywhere evaluation of `absGaussianGaugeInv φ` as
$w \mapsto e^{-\|w\|^2 / 2} |\varphi(w)|$. -/
theorem coeFn_absGaussianGaugeInv {n : ℕ} (φ : Lp ℂ 2 (complexGaussianMeasure n)) :
    (absGaussianGaugeInv φ : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[volume]
      fun w ↦ ((Real.exp (-‖w‖ ^ 2 / 2) * ‖(φ : EuclideanSpace ℂ (Fin n) → ℂ) w‖ : ℝ) : ℂ) := by
  let φAbs : Lp ℂ 2 (complexGaussianMeasure n) :=
    (Complex.ofRealCLM.comp_memLp' (Lp.memLp φ).norm).toLp _
  have h1 : (absGaussianGaugeInv φ : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[volume]
      gaussianGaugeInvTransform n (φAbs : EuclideanSpace ℂ (Fin n) → ℂ) :=
    coeFn_gaussianGaugeUnitary_symm φAbs
  have h2 : (φAbs : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[volume]
      fun w ↦ ((‖(φ : EuclideanSpace ℂ (Fin n) → ℂ) w‖ : ℝ) : ℂ) :=
    ae_eq_complexGaussianMeasure_iff.mp (MemLp.coeFn_toLp _)
  filter_upwards [h1, h2] with w hw1 hw2
  rw [hw1, gaussianGaugeInvTransform_apply, hw2, ← Complex.ofReal_mul]

private lemma ae_euclidean_apply_absGaussianGaugeInv {n : ℕ} [NeZero n] (m : ℕ)
    (φ : Lp ℂ 2 (complexGaussianMeasure n)) :
    ((magneticBerezinCLM n m (absGaussianGaugeInv φ) :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n)))) : EuclideanSpace ℂ (Fin n) → ℂ)
      =ᵐ[volume]
        magneticBerezinTransform n m
          (fun w ↦ ((Real.exp (-‖w‖ ^ 2 / 2) *
            ‖(φ : EuclideanSpace ℂ (Fin n) → ℂ) w‖ : ℝ) : ℂ)) := by
  refine (coeFn_magneticBerezinCLM m (absGaussianGaugeInv φ)).trans ?_
  refine Eventually.of_forall fun z ↦ ?_
  change magneticBerezinTransform n m (absGaussianGaugeInv φ : _ → ℂ) z = _
  rw [magneticBerezinTransform_eq_convolution, magneticBerezinTransform_eq_convolution]
  exact congrFun (convolution_congr (L := ContinuousLinearMap.mul ℂ ℂ) .rfl
    (coeFn_absGaussianGaugeInv φ)) z

/-- **Remark 3.2 (`main.tex` eq. (3.53), ${}_3\tilde{F}_2$ and Borel cutoff form)**:
for almost every $z \in \mathbb{C}^n$,
$e^{-\|z\|^2 / 2} |g_m(\widetilde{\Delta}) \varphi(z)| \le \frac{\pi^n m!}{(n)_m}
\mathrm{Re}\bigl(f_m(\Delta_{\mathbb{C}^n})[e^{-\|\cdot\|^2 / 2} |\varphi|](z)\bigr)$. -/
theorem diamagnetic_inequality_3F2_borel {n : ℕ} [NeZero n] (m : ℕ)
    (φ : Lp ℂ 2 (complexGaussianMeasure n)) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℂ (Fin n))),
      Real.exp (-‖z‖ ^ 2 / 2) *
          ‖(magneticBorelCalculus n (deformedBerezinSymbol3F2 n m)
              (measurable_deformedBerezinSymbol3F2 n m)
              ⟨φ, by rw [deformedBerezinSymbol3F2_domain_eq_top]; trivial⟩ :
            EuclideanSpace ℂ (Fin n) → ℂ) z‖ ≤
        (Real.pi ^ n * (m.factorial : ℝ) / pochhammerNat n m) *
          ((euclideanBorelCalculus n (euclideanBerezinBorelSymbol n m)
              (measurable_euclideanBerezinBorelSymbol n m)
              ⟨absGaussianGaugeInv φ, by
                rw [euclideanBorelCalculus_euclideanBerezinBorelSymbol_eq]; trivial⟩ :
            EuclideanSpace ℂ (Fin n) → ℂ) z).re := by
  rw [magneticBorelCalculus_deformedBerezinSymbol3F2_apply,
    euclideanBorelCalculus_euclideanBerezinBorelSymbol_apply]
  have h1 : (deformedBerezinCLM n m φ : EuclideanSpace ℂ (Fin n) → ℂ) =ᵐ[volume]
      deformedBerezinTransform n m φ :=
    ae_eq_complexGaussianMeasure_iff.mp (coeFn_deformedBerezinCLM m φ)
  have h2 := ae_euclidean_apply_absGaussianGaugeInv m φ
  filter_upwards [h1, h2] with z hz1 hz2
  rw [hz1, hz2]
  exact deformedBerezin_pointwise_le_magneticBerezin m (Lp.memLp φ) z

/-- **Remark 3.2 (`main.tex` eq. (3.53), ${}_3\tilde{F}_2$ and smooth Euclidean symbol form)**. -/
theorem diamagnetic_inequality_3F2 {n : ℕ} [NeZero n] (m : ℕ)
    (φ : Lp ℂ 2 (complexGaussianMeasure n)) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℂ (Fin n))),
      Real.exp (-‖z‖ ^ 2 / 2) *
          ‖(magneticBorelCalculus n (deformedBerezinSymbol3F2 n m)
              (measurable_deformedBerezinSymbol3F2 n m)
              ⟨φ, by rw [deformedBerezinSymbol3F2_domain_eq_top]; trivial⟩ :
            EuclideanSpace ℂ (Fin n) → ℂ) z‖ ≤
        (Real.pi ^ n * (m.factorial : ℝ) / pochhammerNat n m) *
          ((euclideanBorelCalculus n (fun lam : ℝ ↦ (euclideanBerezinSymbol n m lam : ℂ))
              (measurable_ofReal_euclideanBerezinSymbol n m)
              ⟨absGaussianGaugeInv φ, by
                rw [euclideanBorelCalculus_euclideanBerezinSymbol_domain]; trivial⟩ :
            EuclideanSpace ℂ (Fin n) → ℂ) z).re := by
  have heq : euclideanBorelCalculus n (fun lam : ℝ ↦ (euclideanBerezinSymbol n m lam : ℂ))
      (measurable_ofReal_euclideanBerezinSymbol n m) =
      euclideanBorelCalculus n (euclideanBerezinBorelSymbol n m)
        (measurable_euclideanBerezinBorelSymbol n m) :=
    (euclideanBorelCalculus_euclideanBerezinSymbol_eq m).trans
      (euclideanBorelCalculus_euclideanBerezinBorelSymbol_eq m).symm
  have hdom_eq : euclideanBorelCalculus n (fun lam : ℝ ↦ (euclideanBerezinSymbol n m lam : ℂ))
      (measurable_ofReal_euclideanBerezinSymbol n m)
      ⟨absGaussianGaugeInv φ, by
        rw [euclideanBorelCalculus_euclideanBerezinSymbol_domain]; trivial⟩ =
      euclideanBorelCalculus n (euclideanBerezinBorelSymbol n m)
        (measurable_euclideanBerezinBorelSymbol n m)
        ⟨absGaussianGaugeInv φ, by
          rw [euclideanBorelCalculus_euclideanBerezinBorelSymbol_eq]; trivial⟩ := by
    exact (LinearPMap.ext_iff.mp heq).2 (x := absGaussianGaugeInv φ)
      (hf := by rw [euclideanBorelCalculus_euclideanBerezinSymbol_domain]; trivial)
      (hg := by rw [euclideanBorelCalculus_euclideanBerezinBorelSymbol_eq]; trivial)
  simpa only [hdom_eq] using diamagnetic_inequality_3F2_borel m φ

/-- **Remark 3.2 (`main.tex` eq. (3.53), ${}_2F_1$ and Borel cutoff form)**. -/
theorem diamagnetic_inequality_2F1_borel {n : ℕ} [NeZero n] (m : ℕ)
    (φ : Lp ℂ 2 (complexGaussianMeasure n)) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℂ (Fin n))),
      Real.exp (-‖z‖ ^ 2 / 2) *
          ‖(magneticBorelCalculus n (deformedBerezinSymbol2F1 n m)
              (measurable_deformedBerezinSymbol2F1 n m)
              ⟨φ, by rw [deformedBerezinSymbol2F1_domain_eq_top]; trivial⟩ :
            EuclideanSpace ℂ (Fin n) → ℂ) z‖ ≤
        (Real.pi ^ n * (m.factorial : ℝ) / pochhammerNat n m) *
          ((euclideanBorelCalculus n (euclideanBerezinBorelSymbol n m)
              (measurable_euclideanBerezinBorelSymbol n m)
              ⟨absGaussianGaugeInv φ, by
                rw [euclideanBorelCalculus_euclideanBerezinBorelSymbol_eq]; trivial⟩ :
            EuclideanSpace ℂ (Fin n) → ℂ) z).re := by
  have heq : magneticBorelCalculus n (deformedBerezinSymbol2F1 n m)
      (measurable_deformedBerezinSymbol2F1 n m)
      ⟨φ, by rw [deformedBerezinSymbol2F1_domain_eq_top]; trivial⟩ =
      magneticBorelCalculus n (deformedBerezinSymbol3F2 n m)
        (measurable_deformedBerezinSymbol3F2 n m)
        ⟨φ, by rw [deformedBerezinSymbol3F2_domain_eq_top]; trivial⟩ :=
    (LinearPMap.ext_iff.mp (deformedBerezinSymbol3F2_calculus_eq_2F1 m).symm).2
      (hf := by rw [deformedBerezinSymbol2F1_domain_eq_top]; trivial)
      (hg := by rw [deformedBerezinSymbol3F2_domain_eq_top]; trivial)
  simpa only [heq] using diamagnetic_inequality_3F2_borel m φ

/-- **Remark 3.2 (`main.tex` eq. (3.53), ${}_2F_1$ and smooth Euclidean symbol form)**. -/
theorem diamagnetic_inequality_2F1 {n : ℕ} [NeZero n] (m : ℕ)
    (φ : Lp ℂ 2 (complexGaussianMeasure n)) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℂ (Fin n))),
      Real.exp (-‖z‖ ^ 2 / 2) *
          ‖(magneticBorelCalculus n (deformedBerezinSymbol2F1 n m)
              (measurable_deformedBerezinSymbol2F1 n m)
              ⟨φ, by rw [deformedBerezinSymbol2F1_domain_eq_top]; trivial⟩ :
            EuclideanSpace ℂ (Fin n) → ℂ) z‖ ≤
        (Real.pi ^ n * (m.factorial : ℝ) / pochhammerNat n m) *
          ((euclideanBorelCalculus n (fun lam : ℝ ↦ (euclideanBerezinSymbol n m lam : ℂ))
              (measurable_ofReal_euclideanBerezinSymbol n m)
              ⟨absGaussianGaugeInv φ, by
                rw [euclideanBorelCalculus_euclideanBerezinSymbol_domain]; trivial⟩ :
            EuclideanSpace ℂ (Fin n) → ℂ) z).re := by
  have heq : magneticBorelCalculus n (deformedBerezinSymbol2F1 n m)
      (measurable_deformedBerezinSymbol2F1 n m)
      ⟨φ, by rw [deformedBerezinSymbol2F1_domain_eq_top]; trivial⟩ =
      magneticBorelCalculus n (deformedBerezinSymbol3F2 n m)
        (measurable_deformedBerezinSymbol3F2 n m)
        ⟨φ, by rw [deformedBerezinSymbol3F2_domain_eq_top]; trivial⟩ :=
    (LinearPMap.ext_iff.mp (deformedBerezinSymbol3F2_calculus_eq_2F1 m).symm).2
      (hf := by rw [deformedBerezinSymbol2F1_domain_eq_top]; trivial)
      (hg := by rw [deformedBerezinSymbol3F2_domain_eq_top]; trivial)
  simpa only [heq] using diamagnetic_inequality_3F2 m φ

/-- Norm-right-hand-side version of Remark 3.2 (`main.tex` eq. (3.53)). -/
theorem diamagnetic_inequality_3F2_norm {n : ℕ} [NeZero n] (m : ℕ)
    (φ : Lp ℂ 2 (complexGaussianMeasure n)) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℂ (Fin n))),
      Real.exp (-‖z‖ ^ 2 / 2) *
          ‖(magneticBorelCalculus n (deformedBerezinSymbol3F2 n m)
              (measurable_deformedBerezinSymbol3F2 n m)
              ⟨φ, by rw [deformedBerezinSymbol3F2_domain_eq_top]; trivial⟩ :
            EuclideanSpace ℂ (Fin n) → ℂ) z‖ ≤
        (Real.pi ^ n * (m.factorial : ℝ) / pochhammerNat n m) *
          ‖(euclideanBorelCalculus n (euclideanBerezinBorelSymbol n m)
              (measurable_euclideanBerezinBorelSymbol n m)
              ⟨absGaussianGaugeInv φ, by
                rw [euclideanBorelCalculus_euclideanBerezinBorelSymbol_eq]; trivial⟩ :
            EuclideanSpace ℂ (Fin n) → ℂ) z‖ := by
  filter_upwards [diamagnetic_inequality_3F2_borel m φ] with z hz
  exact hz.trans <| mul_le_mul_of_nonneg_left (Complex.re_le_norm _)
    (div_nonneg (mul_nonneg (pow_nonneg Real.pi_pos.le n) (Nat.cast_nonneg _))
      (pochhammerNat_pos m).le)

end Remark32Diamagnetic

/-! ### 5. Joint Intended-Domain Non-Vacuity Theorem -/

section NonVacuity

private lemma deformedBerezinSymbol3F2_two_one_one :
    deformedBerezinSymbol3F2 2 1 1 = ((Real.pi ^ 2 / 16 : ℝ) : ℂ) := by
  rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) from Nat.cast_one.symm,
    deformedBerezinSymbol3F2_natCast (n := 2) 1 1, fourierLaguerreCoeff_def,
    laguerreDampedProductCoeff_def]
  have hn1 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [hn1]
  have hint_fn : ∀ (l : ℕ), (∫ x in Set.Ioi (0 : ℝ), Real.exp (-2 * x) * x ^ l) =
      (l.factorial : ℝ) / (2 : ℝ) ^ (l + 1) := fun l ↦ by
    have h := Polynomial.integral_exp_neg_mul_rpow_mul_genLaguerre_of_gt_neg_one
      (α := 0) (by norm_num) (β := (l : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) l])
      two_pos 0
    simp only [Polynomial.genLaguerre_zero, Polynomial.eval_one, mul_one,
      Real.rpow_natCast] at h
    have h0F : ordinaryHypergeometric (-(0 : ℕ) : ℝ) ((l : ℝ) + 1) (0 + 1 : ℝ) (2 : ℝ)⁻¹ =
        1 := by
      have hx : ‖(2 : ℝ)⁻¹‖ < 1 := by norm_num
      rw [← (hasSum_ordinaryHypergeometric (-(0 : ℕ) : ℝ) ((l : ℝ) + 1) (0 + 1 : ℝ)
          hx).tsum_eq, tsum_eq_single 0]
      · dsimp only [ordinaryHypergeometricCoefficient]
        simp
      · intro k hk
        have hz : (ascPochhammer ℝ k).eval (-(0 : ℕ) : ℝ) = 0 :=
          (ascPochhammer_eval_eq_zero_iff k _).2 ⟨0, Nat.pos_of_ne_zero hk, by simp⟩
        dsimp only [ordinaryHypergeometricCoefficient]
        rw [hz, mul_zero, zero_mul, zero_mul, zero_mul]
    rw [h, h0F]
    simp only [Nat.cast_zero, zero_add, Real.Gamma_one, div_one, Nat.factorial_zero, Nat.cast_one,
      mul_one]
    rw [Real.Gamma_nat_eq_factorial, ← Real.rpow_natCast, div_eq_mul_inv,
      ← Real.rpow_neg two_pos.le]
    push_cast; rfl
  have hpoly : (fun x : ℝ ↦ x ^ (1 : ℝ) * Real.exp (-2 * x) *
      (Polynomial.genLaguerre ℝ 1 1).eval x * (Polynomial.genLaguerre ℝ 1 1).eval x *
      (Polynomial.genLaguerre ℝ 1 1).eval x) =
      fun x : ℝ ↦ 8 * (Real.exp (-2 * x) * x ^ 1) - 12 * (Real.exp (-2 * x) * x ^ 2) +
        6 * (Real.exp (-2 * x) * x ^ 3) - (Real.exp (-2 * x) * x ^ 4) := by
    ext x
    simp only [Real.rpow_one, Polynomial.genLaguerre_one, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hi : ∀ l : ℕ, IntegrableOn (fun x : ℝ ↦ Real.exp (-2 * x) * x ^ l) (Set.Ioi 0) :=
    fun l ↦ by
      simpa only [Polynomial.genLaguerre_zero, Polynomial.eval_one, mul_one,
        Real.rpow_natCast] using
        Polynomial.integrableOn_exp_neg_mul_rpow_mul_genLaguerre 0 (β := (l : ℝ))
          (by linarith [Nat.cast_nonneg (α := ℝ) l]) two_pos 0
  have h12 : IntegrableOn (fun x : ℝ ↦
      8 * (Real.exp (-2 * x) * x ^ 1) - 12 * (Real.exp (-2 * x) * x ^ 2)) (Set.Ioi 0) :=
    ((hi 1).const_mul 8).sub ((hi 2).const_mul 12)
  have h123 : IntegrableOn (fun x : ℝ ↦
      8 * (Real.exp (-2 * x) * x ^ 1) - 12 * (Real.exp (-2 * x) * x ^ 2) +
        6 * (Real.exp (-2 * x) * x ^ 3)) (Set.Ioi 0) :=
    h12.add ((hi 3).const_mul 6)
  rw [hpoly, integral_sub h123 (hi 4), integral_add h12 ((hi 3).const_mul 6),
    integral_sub ((hi 1).const_mul 8) ((hi 2).const_mul 12),
    integral_const_mul, integral_const_mul, integral_const_mul,
    hint_fn 1, hint_fn 2, hint_fn 3, hint_fn 4]
  simp only [Nat.factorial_one, Nat.cast_one, show (2 : ℕ).factorial = 2 by decide,
    show (3 : ℕ).factorial = 6 by decide, show (4 : ℕ).factorial = 24 by decide,
    pochhammerNat_one_right]
  rw [show (1 : ℝ) + 1 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num; ring

/-- **Joint intended-domain non-vacuity theorem**: on $\mathbb{C}^2$ ($n = 2 \ge 2$) at Landau
level $m = 1 > 0$, there exists an explicit non-zero eigenmode
$\varphi \in A_1^2(\mathbb{C}^2)$ jointly realizing:
1. the `[AIZ:00]` radial-harmonic Parseval expansion (`aiz_generalizedBargmann_characterization`),
2. the RKHS Berezin–Toeplitz bridge (`rkhsBerezinSymbol_rkhsToeplitz_generalizedBargmann`),
3. both Borel functional calculi (Theorems 3.1 and 3.2) with strictly non-zero output
   `0 < ‖deformedBerezinCLM 2 1 φ‖`,
4. Proposition 3.1's $L^2(d\gamma_2)$ operator bound, and
5. Remark 3.2's a.e. diamagnetic inequality. -/
theorem nonvacuity_askour_arxiv1210_7734 :
    ∃ (φ : Lp ℂ 2 (complexGaussianMeasure 2)) (ψ : Lp ℂ ∞ (complexGaussianMeasure 2)),
      φ ≠ 0 ∧
      φ ∈ generalizedBargmannSubmodule 2 ((1 : ℕ) : ℂ) ∧
      (∃ a : BargmannBidegreeIndex 2 1 → ℂ,
        (Summable fun idx ↦ bargmannRadialWeight 2 1 idx.1 idx.2.1 * ‖a idx‖ ^ 2) ∧
        HasSum (fun idx ↦ a idx •
          bargmannRadialHarmonicLp 2 1 idx.1 idx.2.1 (Nat.lt_succ_iff.mp idx.2.1.2)
            (biharmonicSphereBasisFun 2 idx.1 idx.2.1 idx.2.2)) φ ∧
        ‖φ‖ ^ 2 = ∑' idx : BargmannBidegreeIndex 2 1,
          bargmannRadialWeight 2 1 idx.1 idx.2.1 * ‖a idx‖ ^ 2) ∧
      (let : RKHS ℂ (generalizedBargmannSubmodule 2 ((1 : ℕ) : ℂ)) (EuclideanSpace ℂ (Fin 2)) ℂ :=
        generalizedBargmannRKHS 2 1
      rkhsBerezinSymbol
          (rkhsToeplitz (generalizedBargmannSubmodule 2 ((1 : ℕ) : ℂ)).subtypeₗᵢ ψ) 0 =
        magneticBerezinTransform 2 1 (ψ : EuclideanSpace ℂ (Fin 2) → ℂ) 0) ∧
      magneticBorelCalculus 2 (deformedBerezinSymbol3F2 2 1)
          (measurable_deformedBerezinSymbol3F2 2 1)
          ⟨φ, deformedBerezinSymbol3F2_domain_eq_top (n := 2) 1 ▸ trivial⟩ =
        deformedBerezinCLM 2 1 φ ∧
      magneticBorelCalculus 2 (deformedBerezinSymbol2F1 2 1)
          (measurable_deformedBerezinSymbol2F1 2 1)
          ⟨φ, deformedBerezinSymbol2F1_domain_eq_top (n := 2) 1 ▸ trivial⟩ =
        deformedBerezinCLM 2 1 φ ∧
      0 < ‖deformedBerezinCLM 2 1 φ‖ ∧
      ‖deformedBerezinCLM 2 1 φ‖ ≤
        (Real.pi ^ 2 * ((1 : ℕ).factorial : ℝ) / pochhammerNat 2 1) * ‖φ‖ ∧
      (∀ᵐ z ∂(volume : Measure (EuclideanSpace ℂ (Fin 2))),
        Real.exp (-‖z‖ ^ 2 / 2) *
            ‖(magneticBorelCalculus 2 (deformedBerezinSymbol3F2 2 1)
                (measurable_deformedBerezinSymbol3F2 2 1)
                ⟨φ, deformedBerezinSymbol3F2_domain_eq_top (n := 2) 1 ▸ trivial⟩ :
              EuclideanSpace ℂ (Fin 2) → ℂ) z‖ ≤
          (Real.pi ^ 2 * ((1 : ℕ).factorial : ℝ) / pochhammerNat 2 1) *
            ((euclideanBorelCalculus 2 (euclideanBerezinBorelSymbol 2 1)
                (measurable_euclideanBerezinBorelSymbol 2 1)
                ⟨absGaussianGaugeInv φ, by
                  rw [euclideanBorelCalculus_euclideanBerezinBorelSymbol_eq (n := 2) 1]
                  trivial⟩ :
              EuclideanSpace ℂ (Fin 2) → ℂ) z).re) := by
  let p : (Fin 2 → ℕ) × (Fin 2 → ℕ) := (0, fun j ↦ if j = 0 then 1 else 0)
  let φ : Lp ℂ 2 (complexGaussianMeasure 2) := complexHermiteHilbertBasis 2 p
  let ψ : Lp ℂ ∞ (complexGaussianMeasure 2) :=
    Lp.const ∞ (complexGaussianMeasure 2) (1 : ℂ)
  have hp_eig : ∑ j : Fin 2, p.2 j = 1 := by simp [p]
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hn : ‖φ‖ = 1 := (complexHermiteHilbertBasis 2).orthonormal.1 p
    rw [h0, norm_zero] at hn
    norm_num at hn
  have hφ_mem : φ ∈ generalizedBargmannSubmodule 2 ((1 : ℕ) : ℂ) := by
    simpa [hp_eig] using complexHermiteHilbertBasis_mem_generalizedBargmannSubmodule (n := 2) p
  have haiz := (aiz_generalizedBargmann_characterization (n := 2)).2 1 φ |>.mp hφ_mem
  have hrkhs := rkhsBerezinSymbol_rkhsToeplitz_generalizedBargmann (n := 2) 1 ψ 0
  have hcal3 : magneticBorelCalculus 2 (deformedBerezinSymbol3F2 2 1)
      (measurable_deformedBerezinSymbol3F2 2 1)
      ⟨φ, deformedBerezinSymbol3F2_domain_eq_top (n := 2) 1 ▸ trivial⟩ =
      deformedBerezinCLM 2 1 φ :=
    magneticBorelCalculus_deformedBerezinSymbol3F2_apply 1 φ _
  have hcal2 : magneticBorelCalculus 2 (deformedBerezinSymbol2F1 2 1)
      (measurable_deformedBerezinSymbol2F1 2 1)
      ⟨φ, deformedBerezinSymbol2F1_domain_eq_top (n := 2) 1 ▸ trivial⟩ =
      deformedBerezinCLM 2 1 φ :=
    magneticBorelCalculus_deformedBerezinSymbol2F1_apply 1 φ _
  have hB_eq : deformedBerezinCLM 2 1 φ = ((Real.pi ^ 2 / 16 : ℝ) : ℂ) • φ := by
    rw [← hcal3]
    simpa [p, deformedBerezinSymbol3F2_two_one_one] using
      magneticBorelCalculus_complexHermiteHilbertBasis 2
        (measurable_deformedBerezinSymbol3F2 2 1) p
  have hB_pos : 0 < ‖deformedBerezinCLM 2 1 φ‖ := by
    rw [hB_eq, norm_smul, (complexHermiteHilbertBasis 2).orthonormal.1 p, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    positivity
  have hnorm := norm_deformedBerezinCLM_apply_le (n := 2) 1 φ
  have hdiam := diamagnetic_inequality_3F2_borel (n := 2) 1 φ
  refine ⟨φ, ψ, hφ_ne, hφ_mem, haiz, hrkhs, hcal3, hcal2, hB_pos, hnorm, hdiam⟩

end NonVacuity

end Papers.arxiv_1210_7734
