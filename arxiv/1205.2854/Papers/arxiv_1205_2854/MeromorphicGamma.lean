module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Serkan Araci, Mehmet Acikgoz, and Jong Jin Seo, "A new family of q-analogue of Genocchi numbers
and polynomials of higher order", arXiv:1205.2854 (v1), https://arxiv.org/abs/1205.2854.
Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.QCalculus.QGamma
public import PaperLib.Analysis.QCalculus.QGauss
public import TauCeti.Analysis.Contour.Residue.Quotient

import PaperLib.Analysis.QCalculus.ClassicalLimit

/-!
# Meromorphic $q$-Partial-Fraction Lemma and Residues of $\Gamma_q$

Formalization of the $q$-analogue of D. Miličić's meromorphic partial-fraction lemma and the
meromorphic continuation, simple-pole residues, $q \to 1^-$ residue limit, and unit Jackson
$q$-integral expansion of Jackson's $q$-Gamma function $\Gamma_q$ for `arXiv:1205.2854v1`.

## Main declarations

* `Papers.arxiv_1205_2854.qPoleLattice`, `Papers.arxiv_1205_2854.qPoleLattice_def`,
  `Papers.arxiv_1205_2854.mem_qPoleLattice`: the exact pole lattice
  $\Lambda(q, a) = \{-n + 2\pi i k / \log q \mid n \in \mathbb{N},\ a_n \ne 0,\ k \in \mathbb{Z}\}$
  of the $q$-partial-fraction series.
* `Papers.arxiv_1205_2854.qMilicicSeries`, `Papers.arxiv_1205_2854.qMilicicSeries_def`:
  the $q$-Miličić series $g_q(z) = \sum_{n = 0}^\infty a_n / [z + n]_q$.
* `Papers.arxiv_1205_2854.qNumber_add_nat_eq_zero_iff`,
  `Papers.arxiv_1205_2854.pole_lattice_injective`:
  exact zero locus of $z \mapsto [z + n]_q$ and injectivity of the lattice parametrization
  $(n, k) \mapsto -n + 2\pi i k / \log q$ for $0 < \lVert q \rVert < 1$.
* `Papers.arxiv_1205_2854.summable_norm_qMilicicSeries_term`,
  `Papers.arxiv_1205_2854.tendstoUniformlyOn_qMilicicSeries`,
  `Papers.arxiv_1205_2854.analyticAt_qMilicicSeries`,
  `Papers.arxiv_1205_2854.meromorphicOn_qMilicicSeries`,
  `Papers.arxiv_1205_2854.meromorphicOrderAt_qMilicicSeries_pole`,
  `Papers.arxiv_1205_2854.residue_qMilicicSeries_pole`,
  `Papers.arxiv_1205_2854.residue_qMilicicSeries_neg_nat`:
  absolute convergence off $\Lambda(q, a)$, uniform convergence on compact subsets of
  $\mathbb{C} \setminus \Lambda(q, a)$, holomorphy off $\Lambda(q, a)$, global meromorphy on
  $\mathbb{C}$, simple-pole order $-1$, and exact residue $\frac{q - 1}{\log q} a_n$ at every pole
  $-n + 2\pi i k / \log q$ (in particular at $-n$).
* `Papers.arxiv_1205_2854.erratum_milicic_extra_pole`,
  `Papers.arxiv_1205_2854.erratum_milicic_residue_ne`:
  concrete counterexamples at $q = 1/2$ and $a = \delta_0$ demonstrating the extra vertical pole
  lattice and the missing $\frac{q - 1}{\log q}$ residue factor in the source statement.
* `Papers.arxiv_1205_2854.analyticOnNhd_qPochhammerInf_cpow`,
  `Papers.arxiv_1205_2854.meromorphicOn_qGamma`,
  `Papers.arxiv_1205_2854.meromorphicOrderAt_qGamma_neg_nat`,
  `Papers.arxiv_1205_2854.residue_qGamma_neg_nat`,
  `Papers.arxiv_1205_2854.erratum_qGamma_residue_ne`,
  `Papers.arxiv_1205_2854.tendsto_residue_qGamma_neg_nat`:
  entirety of $z \mapsto (q^z; q)_\infty$, global meromorphy of `QCalculus.qGamma q` on
  $\mathbb{C}$, simple poles at $-j$ ($j \in \mathbb{N}$) with exact residue
  $\frac{q - 1}{\log q} \cdot \frac{(-1)^j q^{\binom{j + 1}{2}}}{[j]_q!}$, counterexample to the
  unscaled residue formula at $q = 1/2, j = 0$, and the classical limit
  $\lim_{q \to 1^-} \mathrm{Res}(\Gamma_q, -j) = (-1)^j / j!$.
* `Papers.arxiv_1205_2854.summable_norm_qGamma_milicicCoeff`,
  `Papers.arxiv_1205_2854.jacksonIntegral_unit_qGamma_eq_qMilicicSeries`:
  norm-summability of the $q$-Gamma Miličić coefficients and the Jackson $q$-integral partial
  fraction expansion $\int_0^1 t^{z - 1} E_q(-q t)\,d_q t = \sum_{j = 0}^\infty
  \frac{(-1)^j q^{\binom{j + 1}{2}}}{[j]_q!} \frac{1}{[z + j]_q}$ on $\{\mathrm{Re}(z) > 0\}$.

## Source correspondence

* `main.tex` (`arXiv:1205.2854v1`):
  - Lemma 2.9 ($q$-analogue of D. Miličić's lemma, lines 528--616): `qPoleLattice`,
    `qMilicicSeries`, `qNumber_add_nat_eq_zero_iff`, `pole_lattice_injective`,
    `summable_norm_qMilicicSeries_term`, `tendstoUniformlyOn_qMilicicSeries`,
    `analyticAt_qMilicicSeries`, `meromorphicOn_qMilicicSeries`,
    `meromorphicOrderAt_qMilicicSeries_pole`, `residue_qMilicicSeries_pole`,
    `residue_qMilicicSeries_neg_nat`, `erratum_milicic_extra_pole`, `erratum_milicic_residue_ne`.
  - Unit Jackson $q$-integral expansion of $\int_0^1 t^{z - 1} E_q(-q t)\,d_q t$ (lines 629--637):
    `summable_norm_qGamma_milicicCoeff`, `jacksonIntegral_unit_qGamma_eq_qMilicicSeries`.
  - Theorem 2.10, Eq. (22) (meromorphic continuation and residues of $\Gamma_q$, lines 618--671),
    and the $q \to 1^-$ residue limit (lines 673--679):
    `analyticOnNhd_qPochhammerInf_cpow`, `meromorphicOn_qGamma`,
    `meromorphicOrderAt_qGamma_neg_nat`, `residue_qGamma_neg_nat`,
    `erratum_qGamma_residue_ne`, `tendsto_residue_qGamma_neg_nat`.

## Implementation notes

* In `arXiv:1205.2854v1` (Lemma 2.9, lines 531--616), the $q$-analogue of Miličić's lemma lists
  only the nonpositive integers $\{-n : n \in \mathbb{N}, a_n \ne 0\}$ as poles of
  $g_q(z) = \sum_{n = 0}^\infty a_n / [z + n]_q$ and states $\mathrm{Res}(g_q, -n) = a_n$. Because
  $[z + n]_q = (1 - q^{z + n}) / (1 - q)$ is $(2\pi i / \log q)$-periodic with derivative
  $\log q / (q - 1)$ at its zeros, $g_q$ has simple poles on the full lattice
  $\{-n + 2\pi i k / \log q : n \in \mathbb{N}, a_n \ne 0, k \in \mathbb{Z}\}$ and residue
  $\frac{q - 1}{\log q} a_n$ at each pole. Witnessed by `erratum_milicic_extra_pole` and
  `erratum_milicic_residue_ne` at $q = 1/2$, $a = \delta_0$.
* In `arXiv:1205.2854v1` (Theorem 2.10, Eq. (22), lines 660--671), the residue of $\Gamma_q$ at
  $-j$ is stated as $(-1)^j q^{\binom{j + 1}{2}} / [j]_q!$, omitting the factor
  $\frac{q - 1}{\log q}$. Witnessed by `erratum_qGamma_residue_ne` at $q = 1/2$, $j = 0$, where
  the actual residue is $(2 \log 2)^{-1} \ne 1$. The $q \to 1^-$ limit $(-1)^j / j!$ still holds
  because $\lim_{q \to 1^-} (q - 1) / \log q = 1$ (`tendsto_residue_qGamma_neg_nat`).
-/

public section

namespace Papers.arxiv_1205_2854

open Filter Finset
open scoped Real Topology

/-! ### Pole lattice and $q$-Miličić series definitions -/

section Definitions

/-- The exact pole lattice of the $q$-Miličić partial-fraction series
$g_q(z) = \sum_{n = 0}^\infty a_n / [z + n]_q$, consisting of all
$z = -n + 2\pi i k / \log q$ with $n \in \mathbb{N}$, $a_n \ne 0$, and $k \in \mathbb{Z}$. -/
@[expose] noncomputable def qPoleLattice (q : ℂ) (a : ℕ → ℂ) : Set ℂ :=
  {z : ℂ | ∃ (n : ℕ) (k : ℤ), a n ≠ 0 ∧ z = -(n : ℂ) + (k : ℂ) * (2 * π * Complex.I) /
    Complex.log q}

/-- Defining set-comprehension formula for `Papers.arxiv_1205_2854.qPoleLattice`. -/
theorem qPoleLattice_def (q : ℂ) (a : ℕ → ℂ) :
    qPoleLattice q a =
      {z : ℂ | ∃ (n : ℕ) (k : ℤ), a n ≠ 0 ∧ z = -(n : ℂ) + (k : ℂ) * (2 * π * Complex.I) /
        Complex.log q} := rfl

/-- Membership characterization for `Papers.arxiv_1205_2854.qPoleLattice`. -/
@[simp, grind =]
theorem mem_qPoleLattice {q : ℂ} {a : ℕ → ℂ} {z : ℂ} :
    z ∈ qPoleLattice q a ↔
      ∃ (n : ℕ) (k : ℤ), a n ≠ 0 ∧ z = -(n : ℂ) + (k : ℂ) * (2 * π * Complex.I) /
        Complex.log q := Iff.rfl

/-- The $q$-Miličić partial-fraction series $g_q(z) = \sum_{n = 0}^\infty a_n / [z + n]_q$. -/
@[expose] noncomputable def qMilicicSeries (q : ℂ) (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, a n / QCalculus.qNumber q (z + (n : ℂ))

/-- Defining `tsum` formula for `Papers.arxiv_1205_2854.qMilicicSeries`. -/
theorem qMilicicSeries_def (q : ℂ) (a : ℕ → ℂ) (z : ℂ) :
    qMilicicSeries q a z = ∑' n : ℕ, a n / QCalculus.qNumber q (z + (n : ℂ)) := rfl

end Definitions

/-! ### Zeros, derivatives, and lattice geometry of $[z + n]_q$ -/

section LatticeGeometry

private lemma log_re_neg {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) : (Complex.log q).re < 0 := by
  rw [Complex.log_re]
  exact Real.log_neg (norm_pos_iff.mpr hq0) hq1

private lemma log_ne_zero {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) : Complex.log q ≠ 0 := by
  intro h
  have hre := log_re_neg hq0 hq1
  rw [h, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

private lemma one_sub_ne_zero_of_norm_lt_one {q : ℂ} (hq1 : ‖q‖ < 1) : (1 : ℂ) - q ≠ 0 := by
  refine sub_ne_zero.mpr fun h ↦ ?_
  rw [← h, norm_one] at hq1
  exact lt_irrefl 1 hq1

private lemma q_sub_one_ne_zero_of_norm_lt_one {q : ℂ} (hq1 : ‖q‖ < 1) : q - 1 ≠ 0 := by
  simpa [neg_sub] using neg_ne_zero.mpr (one_sub_ne_zero_of_norm_lt_one hq1)

private lemma im_two_pi_I_div_log_ne_zero {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    ((2 * π * Complex.I) / Complex.log q).im ≠ 0 := by
  have hlog : Complex.log q ≠ 0 := log_ne_zero hq0 hq1
  have hre : (Complex.log q).re < 0 := log_re_neg hq0 hq1
  have hnormSq : 0 < Complex.normSq (Complex.log q) := Complex.normSq_pos.mpr hlog
  rw [Complex.div_im]
  have hre0 : ((2 * (π : ℂ) * Complex.I)).re = 0 := by simp
  have him0 : ((2 * (π : ℂ) * Complex.I)).im = 2 * π := by simp
  rw [hre0, him0, zero_mul, zero_div, sub_zero]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hre.ne) hnormSq.ne'

/-- Exact zero locus of $z \mapsto [z + n]_q$ for $q \ne 0$ and $\lVert q \rVert < 1$:
$[z + n]_q = 0$ if and only if $z = -n + 2\pi i k / \log q$ for some $k \in \mathbb{Z}$. -/
theorem qNumber_add_nat_eq_zero_iff {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (n : ℕ) (z : ℂ) :
    QCalculus.qNumber q (z + (n : ℂ)) = 0 ↔
      ∃ k : ℤ, z = -(n : ℂ) + (k : ℂ) * (2 * π * Complex.I) / Complex.log q := by
  have h1q : (1 : ℂ) - q ≠ 0 := one_sub_ne_zero_of_norm_lt_one hq1
  have hlog : Complex.log q ≠ 0 := log_ne_zero hq0 hq1
  rw [QCalculus.qNumber_def, div_eq_zero_iff, or_iff_left h1q, sub_eq_zero, eq_comm,
    Complex.cpow_def_of_ne_zero hq0, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hzn : z + (n : ℂ) = (k : ℂ) * (2 * π * Complex.I) / Complex.log q := by
      rw [eq_div_iff hlog, mul_comm]; exact hk
    linear_combination hzn
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    have hzn : -(n : ℂ) + (k : ℂ) * (2 * π * Complex.I) / Complex.log q + (n : ℂ) =
        (k : ℂ) * (2 * π * Complex.I) / Complex.log q := by ring
    rw [hzn, mul_div_cancel₀ _ hlog]

/-- Injectivity of the pole-lattice parametrization $(n, k) \mapsto -n + 2\pi i k / \log q$ for
$q \ne 0$ and $\lVert q \rVert < 1$. -/
theorem pole_lattice_injective {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    Function.Injective (fun p : ℕ × ℤ ↦
      -(p.1 : ℂ) + (p.2 : ℂ) * (2 * π * Complex.I) / Complex.log q) := by
  rintro ⟨n₁, k₁⟩ ⟨n₂, k₂⟩ h
  dsimp only at h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.neg_im, Complex.natCast_im, neg_zero, zero_add] at him
  have hmul : ∀ k : ℤ, ((k : ℂ) * (2 * π * Complex.I) / Complex.log q).im =
      (k : ℝ) * ((2 * π * Complex.I) / Complex.log q).im := fun k ↦ by
    rw [mul_div_assoc, ← Complex.ofReal_intCast, Complex.im_ofReal_mul]
  rw [hmul k₁, hmul k₂] at him
  have hk_real : (k₁ : ℝ) = (k₂ : ℝ) :=
    mul_right_cancel₀ (im_two_pi_I_div_log_ne_zero hq0 hq1) him
  have hk : k₁ = k₂ := Int.cast_injective hk_real
  subst hk
  have hn_eq : (n₁ : ℂ) = (n₂ : ℂ) := by linear_combination -h
  have hn : n₁ = n₂ := Nat.cast_injective hn_eq
  subst hn
  rfl

private lemma qNumber_add_nat_ne_zero_of_not_mem {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a : ℕ → ℂ} {z : ℂ} (hz : z ∉ qPoleLattice q a) {n : ℕ} (han : a n ≠ 0) :
    QCalculus.qNumber q (z + (n : ℂ)) ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := (qNumber_add_nat_eq_zero_iff hq0 hq1 n z).mp h0
  exact hz ⟨n, k, han, hk⟩

private lemma hasDerivAt_qNumber_add_nat {q : ℂ} (hq0 : q ≠ 0) (n : ℕ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ QCalculus.qNumber q (w + (n : ℂ)))
      (-(q ^ (z + (n : ℂ)) * Complex.log q) / (1 - q)) z := by
  have hadd : HasDerivAt (fun w : ℂ ↦ w + (n : ℂ)) 1 z := (hasDerivAt_id z).add_const (n : ℂ)
  have hcpow : HasDerivAt (fun w : ℂ ↦ q ^ (w + (n : ℂ)))
      (q ^ (z + (n : ℂ)) * Complex.log q * 1) z :=
    hadd.const_cpow (Or.inl hq0)
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - q ^ (w + (n : ℂ)))
      (-(q ^ (z + (n : ℂ)) * Complex.log q)) z := by
    simpa only [mul_one] using hcpow.const_sub 1
  simpa only [QCalculus.qNumber_def] using hsub.div_const (1 - q)

private lemma analyticAt_qNumber_add_nat {q : ℂ} (hq0 : q ≠ 0) (n : ℕ) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ QCalculus.qNumber q (w + (n : ℂ))) z := by
  have hdiff : Differentiable ℂ (fun w : ℂ ↦ QCalculus.qNumber q (w + (n : ℂ))) :=
    fun w ↦ (hasDerivAt_qNumber_add_nat hq0 n w).differentiableAt
  exact hdiff.analyticAt z

private lemma deriv_qNumber_add_nat_at_pole {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (n : ℕ) (k : ℤ) :
    deriv (fun w : ℂ ↦ QCalculus.qNumber q (w + (n : ℂ)))
      (-(n : ℂ) + (k : ℂ) * (2 * π * Complex.I) / Complex.log q) =
      Complex.log q / (q - 1) := by
  set z₀ : ℂ := -(n : ℂ) + (k : ℂ) * (2 * π * Complex.I) / Complex.log q
  have hlog : Complex.log q ≠ 0 := log_ne_zero hq0 hq1
  have hqpow : q ^ (z₀ + (n : ℂ)) = 1 := by
    have hzn : z₀ + (n : ℂ) = (k : ℂ) * (2 * π * Complex.I) / Complex.log q := by
      simp only [z₀]; ring
    rw [Complex.cpow_def_of_ne_zero hq0, hzn, mul_div_cancel₀ _ hlog]
    exact Complex.exp_eq_one_iff.mpr ⟨k, rfl⟩
  rw [(hasDerivAt_qNumber_add_nat hq0 n z₀).deriv, hqpow, one_mul]
  have h1q : (1 : ℂ) - q ≠ 0 := one_sub_ne_zero_of_norm_lt_one hq1
  have hq1' : q - 1 ≠ 0 := q_sub_one_ne_zero_of_norm_lt_one hq1
  field_simp [h1q, hq1']
  ring

private lemma norm_cpow_add_nat_bound {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {R : ℝ} :
    ∃ N : ℕ, ∀ n ≥ N, ∀ z : ℂ, ‖z‖ ≤ R → ‖q ^ (z + (n : ℂ))‖ ≤ 1 / 2 := by
  have hcont : ContinuousOn (fun z : ℂ ↦ ‖q ^ z‖) (Metric.closedBall 0 (max R 0)) := by
    have hdiff : Differentiable ℂ (fun z : ℂ ↦ q ^ z) :=
      fun z ↦ ((hasDerivAt_id z).const_cpow (Or.inl hq0)).differentiableAt
    exact hdiff.continuous.norm.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (max R 0)).exists_bound_of_continuousOn hcont
  have hq_norm_lt : ‖‖q‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
  have hlim : Tendsto (fun n : ℕ ↦ (max M 1) * ‖q‖ ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := max M 1)).mul
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq_norm_lt)
  have hev : ∀ᶠ n : ℕ in atTop, max M 1 * ‖q‖ ^ n < 1 / 2 :=
    (tendsto_order.mp hlim).2 (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun n hn z hz ↦ ?_⟩
  have hzmem : z ∈ Metric.closedBall (0 : ℂ) (max R 0) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hz.trans (le_max_left R 0)
  have hqz : ‖q ^ z‖ ≤ max M 1 := by
    have h1 := hM z hzmem
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left M 1)
  rw [Complex.cpow_add _ _ hq0, Complex.cpow_natCast, norm_mul, norm_pow]
  have hstep : ‖q ^ z‖ * ‖q‖ ^ n ≤ max M 1 * ‖q‖ ^ n :=
    mul_le_mul_of_nonneg_right hqz (pow_nonneg (norm_nonneg q) n)
  exact hstep.trans (hN n hn).le

private lemma norm_inv_qNumber_add_nat_tail_le {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (R : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ z : ℂ, ‖z‖ ≤ R →
      ‖(QCalculus.qNumber q (z + (n : ℂ)))⁻¹‖ ≤ 2 * ‖1 - q‖ := by
  obtain ⟨N, hN⟩ := norm_cpow_add_nat_bound hq0 hq1 (R := R)
  refine ⟨N, fun n hn z hz ↦ ?_⟩
  have hle : ‖q ^ (z + (n : ℂ))‖ ≤ 1 / 2 := hN n hn z hz
  have hsub : (1 / 2 : ℝ) ≤ ‖1 - q ^ (z + (n : ℂ))‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (q ^ (z + (n : ℂ)))
    rw [norm_one] at htri
    linarith
  have hnum_pos : 0 < ‖1 - q ^ (z + (n : ℂ))‖ := by linarith
  rw [QCalculus.qNumber_def, inv_div, norm_div]
  rw [div_le_iff₀ hnum_pos]
  nlinarith [norm_nonneg ((1 : ℂ) - q)]

private lemma norm_term_tail_le {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (a : ℕ → ℂ) (R : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ z : ℂ, ‖z‖ ≤ R →
      ‖a n / QCalculus.qNumber q (z + (n : ℂ))‖ ≤ (2 * ‖1 - q‖) * ‖a n‖ := by
  obtain ⟨N, hN⟩ := norm_inv_qNumber_add_nat_tail_le hq0 hq1 R
  refine ⟨N, fun n hn z hz ↦ ?_⟩
  rw [div_eq_mul_inv, norm_mul, mul_comm (2 * ‖1 - q‖)]
  exact mul_le_mul_of_nonneg_left (hN n hn z hz) (norm_nonneg (a n))

end LatticeGeometry

/-! ### Convergence, holomorphy, meromorphy, and residues of the $q$-Miličić series -/

section MilicicLemma

/-- Absolute convergence of the $q$-Miličić series at every point $z \in \mathbb{C}$ when
$\sum_{n = 0}^\infty \lVert a_n \rVert < \infty$, $q \ne 0$, and $\lVert q \rVert < 1$. -/
theorem summable_norm_qMilicicSeries_term {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a : ℕ → ℂ} (ha : Summable fun n : ℕ ↦ ‖a n‖) (z : ℂ) :
    Summable fun n : ℕ ↦ ‖a n / QCalculus.qNumber q (z + (n : ℂ))‖ := by
  obtain ⟨N, hN⟩ := norm_term_tail_le hq0 hq1 a ‖z‖
  rw [← summable_nat_add_iff N]
  exact ((ha.mul_left (2 * ‖1 - q‖)).comp_injective (add_left_injective N)).of_nonneg_of_le
    (fun n ↦ norm_nonneg _) (fun n ↦ hN (n + N) (Nat.le_add_left N n) z le_rfl)

/-- Uniform convergence of the partial sums of `qMilicicSeries q a` on every compact
subset $K \subseteq \mathbb{C} \setminus \Lambda(q, a)$ when
$\sum_{n = 0}^\infty \lVert a_n \rVert < \infty$, $q \ne 0$, and $\lVert q \rVert < 1$. -/
theorem tendstoUniformlyOn_qMilicicSeries {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a : ℕ → ℂ} (ha : Summable fun n : ℕ ↦ ‖a n‖) {K : Set ℂ} (hK : IsCompact K)
    (hdisj : Disjoint K (qPoleLattice q a)) :
    TendstoUniformlyOn
      (fun N z ↦ ∑ n ∈ range N, a n / QCalculus.qNumber q (z + (n : ℂ)))
      (qMilicicSeries q a) atTop K := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨N, hN⟩ := norm_term_tail_le hq0 hq1 a R
  have hprefix : ∀ n < N, ∃ C : ℝ, ∀ z ∈ K,
      ‖a n / QCalculus.qNumber q (z + (n : ℂ))‖ ≤ C := fun n _ ↦ by
    by_cases han : a n = 0
    · refine ⟨0, fun z _ ↦ ?_⟩
      simp [han]
    · have hcont : ContinuousOn
          (fun z : ℂ ↦ a n / QCalculus.qNumber q (z + (n : ℂ))) K :=
        continuousOn_const.div (analyticAt_qNumber_add_nat hq0 n |> fun h ↦
          (Differentiable.continuous fun w ↦ (h w).differentiableAt).continuousOn)
          fun z hzK ↦ qNumber_add_nat_ne_zero_of_not_mem hq0 hq1
            (Set.disjoint_left.mp hdisj hzK) han
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
      exact ⟨C, hC⟩
  choose C hC using hprefix
  let u : ℕ → ℝ := fun n ↦
    if hn : n < N then max (C n hn) 0 else (2 * ‖1 - q‖) * ‖a n‖
  have hu : Summable u := by
    rw [← summable_nat_add_iff N]
    refine ((ha.mul_left (2 * ‖1 - q‖)).comp_injective (add_left_injective N)).congr fun n ↦ ?_
    have hnot : ¬ (n + N < N) := by omega
    simp [u, hnot]
  refine tendstoUniformlyOn_tsum_nat hu fun n z hzK ↦ ?_
  dsimp only [u]
  split_ifs with hn
  · exact (hC n hn z hzK).trans (le_max_left _ _)
  · have hle : ‖z‖ ≤ R := by
      have hmem := hKR hzK
      rwa [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hN n (Nat.le_of_not_lt hn) z hle

private lemma qMilicicSeries_split_analyticOnNhd_ge {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a : ℕ → ℂ} (ha : Summable fun n : ℕ ↦ ‖a n‖) (R : ℝ) (M : ℕ) :
    ∃ N : ℕ, M ≤ N ∧
      (∀ z : ℂ, qMilicicSeries q a z =
        (∑ n ∈ range N, a n / QCalculus.qNumber q (z + (n : ℂ))) +
        (∑' n : ℕ, a (n + N) / QCalculus.qNumber q (z + ((n + N : ℕ) : ℂ)))) ∧
      AnalyticOnNhd ℂ
        (fun z : ℂ ↦ ∑' n : ℕ, a (n + N) / QCalculus.qNumber q (z + ((n + N : ℕ) : ℂ)))
        (Metric.ball 0 R) := by
  obtain ⟨N₀, hN₀⟩ := norm_cpow_add_nat_bound hq0 hq1 (R := R)
  let N : ℕ := max N₀ M
  have hMN : M ≤ N := le_max_right N₀ M
  have hN0N : N₀ ≤ N := le_max_left N₀ M
  refine ⟨N, hMN, fun z ↦ ?_, ?_⟩
  · rw [qMilicicSeries_def]
    exact (((summable_norm_qMilicicSeries_term hq0 hq1 ha z).of_norm).sum_add_tsum_nat_add N).symm
  · have hu : Summable fun n : ℕ ↦ (2 * ‖1 - q‖) * ‖a (n + N)‖ :=
      ((ha.comp_injective (add_left_injective N)).mul_left (2 * ‖1 - q‖))
    have hdiff : DifferentiableOn ℂ
        (fun z : ℂ ↦ ∑' n : ℕ, a (n + N) / QCalculus.qNumber q (z + ((n + N : ℕ) : ℂ)))
        (Metric.ball 0 R) := by
      refine Complex.differentiableOn_tsum_of_summable_norm hu (fun n ↦ ?_) Metric.isOpen_ball
        (fun n w hw ↦ ?_)
      · intro z hz
        have hle : ‖z‖ ≤ R := (by simpa [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < R).le
        have hpow : ‖q ^ (z + ((n + N : ℕ) : ℂ))‖ ≤ 1 / 2 :=
          hN₀ (n + N) (hN0N.trans (Nat.le_add_left N n)) z hle
        have hzne : QCalculus.qNumber q (z + ((n + N : ℕ) : ℂ)) ≠ 0 := by
          rw [QCalculus.qNumber_def]
          refine div_ne_zero (sub_ne_zero.mpr fun h ↦ ?_) (one_sub_ne_zero_of_norm_lt_one hq1)
          rw [← h, norm_one] at hpow; linarith
        exact ((differentiableAt_const (a (n + N))).div
          (hasDerivAt_qNumber_add_nat hq0 (n + N) z).differentiableAt hzne).differentiableWithinAt
      · have hle : ‖w‖ ≤ R := (by simpa [Metric.mem_ball, dist_zero_right] using hw : ‖w‖ < R).le
        have hpow : ‖q ^ (w + ((n + N : ℕ) : ℂ))‖ ≤ 1 / 2 :=
          hN₀ (n + N) (hN0N.trans (Nat.le_add_left N n)) w hle
        have hsub : (1 / 2 : ℝ) ≤ ‖1 - q ^ (w + ((n + N : ℕ) : ℂ))‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) (q ^ (w + ((n + N : ℕ) : ℂ)))
          rw [norm_one] at htri; linarith
        have hinv : ‖(QCalculus.qNumber q (w + ((n + N : ℕ) : ℂ)))⁻¹‖ ≤ 2 * ‖1 - q‖ := by
          rw [QCalculus.qNumber_def, inv_div, norm_div, div_le_iff₀ (by linarith)]
          nlinarith [norm_nonneg ((1 : ℂ) - q)]
        rw [div_eq_mul_inv, norm_mul, mul_comm (2 * ‖1 - q‖)]
        exact mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
    exact hdiff.analyticOnNhd Metric.isOpen_ball

private lemma analyticAt_qMilicicSeries_term_of_ne_zero {q : ℂ} (hq0 : q ≠ 0) {a : ℕ → ℂ}
    {n : ℕ} {z : ℂ} (h : a n = 0 ∨ QCalculus.qNumber q (z + (n : ℂ)) ≠ 0) :
    AnalyticAt ℂ (fun w : ℂ ↦ a n / QCalculus.qNumber q (w + (n : ℂ))) z := by
  rcases h with h0 | hne
  · simp only [h0, zero_div]
    exact analyticAt_const
  · exact analyticAt_const.div (analyticAt_qNumber_add_nat hq0 n z) hne

/-- Analyticity of `qMilicicSeries q a` at every point $z \notin \Lambda(q, a)$ when
$\sum_{n = 0}^\infty \lVert a_n \rVert < \infty$, $q \ne 0$, and $\lVert q \rVert < 1$. -/
theorem analyticAt_qMilicicSeries {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a : ℕ → ℂ} (ha : Summable fun n : ℕ ↦ ‖a n‖) {z : ℂ} (hz : z ∉ qPoleLattice q a) :
    AnalyticAt ℂ (qMilicicSeries q a) z := by
  obtain ⟨N, -, hsplit, htail⟩ := qMilicicSeries_split_analyticOnNhd_ge hq0 hq1 ha (‖z‖ + 1) 0
  have hzmem : z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hfin : AnalyticAt ℂ
      (fun w : ℂ ↦ ∑ n ∈ range N, a n / QCalculus.qNumber q (w + (n : ℂ))) z :=
    Finset.analyticAt_fun_sum (range N) fun n _ ↦ by
      by_cases han : a n = 0
      · exact analyticAt_qMilicicSeries_term_of_ne_zero hq0 (Or.inl han)
      · exact analyticAt_qMilicicSeries_term_of_ne_zero hq0
          (Or.inr (qNumber_add_nat_ne_zero_of_not_mem hq0 hq1 hz han))
  rw [show qMilicicSeries q a = _ from funext hsplit]
  exact hfin.add (htail z hzmem)

/-- Global meromorphy of `Papers.arxiv_1205_2854.qMilicicSeries q a` on all of $\mathbb{C}$ when
$\sum_{n = 0}^\infty \lVert a_n \rVert < \infty$, $q \ne 0$, and $\lVert q \rVert < 1$. -/
theorem meromorphicOn_qMilicicSeries {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a : ℕ → ℂ} (ha : Summable fun n : ℕ ↦ ‖a n‖) :
    MeromorphicOn (qMilicicSeries q a) Set.univ := by
  intro z _
  obtain ⟨N, -, hsplit, htail⟩ := qMilicicSeries_split_analyticOnNhd_ge hq0 hq1 ha (‖z‖ + 1) 0
  have hzmem : z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hfin : MeromorphicAt
      (fun w : ℂ ↦ ∑ n ∈ range N, a n / QCalculus.qNumber q (w + (n : ℂ))) z :=
    MeromorphicAt.fun_sum fun n _ ↦
      analyticAt_const.meromorphicAt.fun_div (analyticAt_qNumber_add_nat hq0 n z).meromorphicAt
  rw [show qMilicicSeries q a = _ from funext hsplit]
  exact hfin.fun_add (htail z hzmem).meromorphicAt

private lemma qMilicicSeries_eq_single_add_analyticAt {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a : ℕ → ℂ} (ha : Summable fun m : ℕ ↦ ‖a m‖) (n : ℕ) (k : ℤ) :
    let z₀ : ℂ := -(n : ℂ) + (k : ℂ) * (2 * π * Complex.I) / Complex.log q
    ∃ ϑ : ℂ → ℂ, AnalyticAt ℂ ϑ z₀ ∧
      ∀ w : ℂ, qMilicicSeries q a w = a n / QCalculus.qNumber q (w + (n : ℂ)) + ϑ w := by
  intro z₀
  obtain ⟨N, hnN, hsplit, htail⟩ :=
    qMilicicSeries_split_analyticOnNhd_ge hq0 hq1 ha (‖z₀‖ + 1) (n + 1)
  have hne_other : ∀ m : ℕ, m ≠ n → QCalculus.qNumber q (z₀ + (m : ℂ)) ≠ 0 := by
    intro m hm h0
    obtain ⟨k', hk'⟩ := (qNumber_add_nat_eq_zero_iff hq0 hq1 m z₀).mp h0
    have hinj := @pole_lattice_injective q hq0 hq1 (n, k) (m, k') hk'
    exact hm (congrArg Prod.fst hinj).symm
  refine ⟨fun w ↦ (∑ m ∈ (range N).erase n, a m / QCalculus.qNumber q (w + (m : ℂ))) +
      (∑' m : ℕ, a (m + N) / QCalculus.qNumber q (w + ((m + N : ℕ) : ℂ))), ?_, fun w ↦ ?_⟩
  · have herase : AnalyticAt ℂ
        (fun w : ℂ ↦ ∑ m ∈ (range N).erase n, a m / QCalculus.qNumber q (w + (m : ℂ))) z₀ :=
      Finset.analyticAt_fun_sum ((range N).erase n) fun m hm ↦
        analyticAt_qMilicicSeries_term_of_ne_zero hq0
          (Or.inr (hne_other m (Finset.ne_of_mem_erase hm)))
    exact herase.add (htail z₀ (by rw [Metric.mem_ball, dist_zero_right]; linarith))
  · rw [hsplit w, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_of_succ_le hnN)),
      add_assoc]

/-- Simple-pole meromorphic order $-1$ of `Papers.arxiv_1205_2854.qMilicicSeries q a` at every pole
$z_0 = -n + 2\pi i k / \log q$ with $a_n \ne 0$, for $q \ne 0$, $\lVert q \rVert < 1$, and
$\sum_{m = 0}^\infty \lVert a_m \rVert < \infty$. -/
theorem meromorphicOrderAt_qMilicicSeries_pole {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a : ℕ → ℂ} (ha : Summable fun m : ℕ ↦ ‖a m‖) {n : ℕ} (han : a n ≠ 0) (k : ℤ) :
    meromorphicOrderAt (qMilicicSeries q a)
      (-(n : ℂ) + (k : ℂ) * (2 * π * Complex.I) / Complex.log q) = -1 := by
  set z₀ : ℂ := -(n : ℂ) + (k : ℂ) * (2 * π * Complex.I) / Complex.log q
  obtain ⟨ϑ, hϑ_an, hsplit⟩ := qMilicicSeries_eq_single_add_analyticAt hq0 hq1 ha n k
  have hh0 : QCalculus.qNumber q (z₀ + (n : ℂ)) = 0 :=
    (qNumber_add_nat_eq_zero_iff hq0 hq1 n z₀).mpr ⟨k, rfl⟩
  have hh' : deriv (fun w : ℂ ↦ QCalculus.qNumber q (w + (n : ℂ))) z₀ ≠ 0 := by
    rw [deriv_qNumber_add_nat_at_pole hq0 hq1 n k]
    exact div_ne_zero (log_ne_zero hq0 hq1) (q_sub_one_ne_zero_of_norm_lt_one hq1)
  have hsingle_ord :
      meromorphicOrderAt (fun w : ℂ ↦ a n / QCalculus.qNumber q (w + (n : ℂ))) z₀ = -1 :=
    TauCeti.Contour.meromorphicOrderAt_div_eq_neg_one analyticAt_const han
      (analyticAt_qNumber_add_nat hq0 n z₀) hh0 hh'
  have hlt : meromorphicOrderAt (fun w : ℂ ↦ a n / QCalculus.qNumber q (w + (n : ℂ))) z₀ <
      meromorphicOrderAt ϑ z₀ := by
    rw [hsingle_ord]
    exact lt_of_lt_of_le (by decide : (-1 : WithTop ℤ) < 0) hϑ_an.meromorphicOrderAt_nonneg
  rw [show qMilicicSeries q a =
      (fun w : ℂ ↦ a n / QCalculus.qNumber q (w + (n : ℂ))) + ϑ from funext hsplit]
  rw [meromorphicOrderAt_add_eq_left_of_lt hϑ_an.meromorphicAt hlt, hsingle_ord]

/-- Exact residue of `Papers.arxiv_1205_2854.qMilicicSeries q a` at every lattice point
$z_0 = -n + 2\pi i k / \log q$:
$\mathrm{Res}(g_q, -n + 2\pi i k / \log q) = \frac{q - 1}{\log q} a_n$ for $q \ne 0$,
$\lVert q \rVert < 1$, and $\sum_{m = 0}^\infty \lVert a_m \rVert < \infty$. -/
theorem residue_qMilicicSeries_pole {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a : ℕ → ℂ} (ha : Summable fun m : ℕ ↦ ‖a m‖) (n : ℕ) (k : ℤ) :
    TauCeti.Contour.residue (qMilicicSeries q a)
      (-(n : ℂ) + (k : ℂ) * (2 * π * Complex.I) / Complex.log q) =
      ((q - 1) / Complex.log q) * a n := by
  set z₀ : ℂ := -(n : ℂ) + (k : ℂ) * (2 * π * Complex.I) / Complex.log q
  obtain ⟨ϑ, hϑ_an, hsplit⟩ := qMilicicSeries_eq_single_add_analyticAt hq0 hq1 ha n k
  have hh0 : QCalculus.qNumber q (z₀ + (n : ℂ)) = 0 :=
    (qNumber_add_nat_eq_zero_iff hq0 hq1 n z₀).mpr ⟨k, rfl⟩
  have hh' : deriv (fun w : ℂ ↦ QCalculus.qNumber q (w + (n : ℂ))) z₀ ≠ 0 := by
    rw [deriv_qNumber_add_nat_at_pole hq0 hq1 n k]
    exact div_ne_zero (log_ne_zero hq0 hq1) (q_sub_one_ne_zero_of_norm_lt_one hq1)
  have hsingle_mero :
      MeromorphicAt (fun w : ℂ ↦ a n / QCalculus.qNumber q (w + (n : ℂ))) z₀ :=
    analyticAt_const.meromorphicAt.fun_div (analyticAt_qNumber_add_nat hq0 n z₀).meromorphicAt
  rw [show qMilicicSeries q a =
      (fun w : ℂ ↦ a n / QCalculus.qNumber q (w + (n : ℂ))) + ϑ from funext hsplit,
    TauCeti.Contour.residue_add hsingle_mero hϑ_an.meromorphicAt,
    TauCeti.Contour.residue_eq_zero_of_analyticAt hϑ_an, add_zero,
    TauCeti.Contour.residue_div_of_zero_deriv_ne_zero analyticAt_const
      (analyticAt_qNumber_add_nat hq0 n z₀) hh0 hh',
    deriv_qNumber_add_nat_at_pole hq0 hq1 n k, div_div_eq_mul_div, mul_div_assoc, mul_comm (a n)]

/-- Exact residue of `Papers.arxiv_1205_2854.qMilicicSeries q a` at each nonpositive integer $-n$:
$\mathrm{Res}(g_q, -n) = \frac{q - 1}{\log q} a_n$ for $q \ne 0$, $\lVert q \rVert < 1$, and
$\sum_{m = 0}^\infty \lVert a_m \rVert < \infty$. -/
theorem residue_qMilicicSeries_neg_nat {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {a : ℕ → ℂ} (ha : Summable fun m : ℕ ↦ ‖a m‖) (n : ℕ) :
    TauCeti.Contour.residue (qMilicicSeries q a) (-(n : ℂ)) =
      ((q - 1) / Complex.log q) * a n := by
  simpa only [Int.cast_zero, zero_mul, zero_div, add_zero] using
    residue_qMilicicSeries_pole hq0 hq1 ha n 0

end MilicicLemma

/-! ### Counterexamples for the $q$-Miličić errata -/

section MilicicErrata

private lemma summable_norm_deltaZero :
    Summable fun n : ℕ ↦ ‖(if n = 0 then (1 : ℂ) else 0)‖ := by
  refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
  have hne : n ≠ 0 := by simpa using hn
  simp [hne]

private lemma norm_one_half_complex_lt_one : ‖((1 / 2 : ℝ) : ℂ)‖ < 1 := by
  rw [Complex.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

private lemma one_half_complex_ne_zero : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by
  norm_num

private lemma log_two_ne_half : Real.log 2 ≠ 1 / 2 := by
  have hgt : (1 / 2 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
    have hinv := Real.add_one_lt_exp (x := (-1 / 2 : ℝ)) (by norm_num)
    have hexp_neg : Real.exp (-1 / 2 : ℝ) = (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg]
    rw [hexp_neg] at hinv
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hm := mul_lt_mul_of_pos_right hinv hpos
    rw [inv_mul_cancel₀ hpos.ne'] at hm
    linarith
  exact hgt.ne'

private lemma one_half_sub_one_div_log_ne_one :
    (((1 / 2 : ℝ) : ℂ) - 1) / Complex.log ((1 / 2 : ℝ) : ℂ) ≠ 1 := by
  intro heq
  have hlog : Complex.log ((1 / 2 : ℝ) : ℂ) = (-Real.log 2 : ℝ) := by
    rw [← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 1 / 2), one_div, Real.log_inv]
  have hqsub : ((1 / 2 : ℝ) : ℂ) - 1 = (-(1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have hlog2_ne : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne'
  have hdiv : (-(1 / 2 : ℝ) : ℂ) / ((-Real.log 2 : ℝ) : ℂ) =
      (((1 / 2 : ℝ) / Real.log 2 : ℝ) : ℂ) := by push_cast; field_simp [hlog2_ne]
  rw [hlog, hqsub, hdiv] at heq
  have hreal : (1 / 2 : ℝ) / Real.log 2 = 1 := by exact_mod_cast heq
  exact log_two_ne_half ((div_eq_one_iff_eq (Real.log_pos one_lt_two).ne').mp hreal).symm

/-- Counterexample showing that for $q = 1/2$ and $a = \delta_0$ (which satisfies
$0 < \lVert q \rVert < 1$ and $\sum_{n = 0}^\infty \lVert a_n \rVert < \infty$), the $q$-Miličić
series has a genuine simple pole at $z_0 = 2\pi i / \log(1/2) \notin -\mathbb{N}$. -/
theorem erratum_milicic_extra_pole :
    let q : ℂ := ((1 / 2 : ℝ) : ℂ)
    let a : ℕ → ℂ := fun n ↦ if n = 0 then 1 else 0
    let z₀ : ℂ := (2 * π * Complex.I) / Complex.log q
    (∀ n : ℕ, z₀ ≠ -(n : ℂ)) ∧ meromorphicOrderAt (qMilicicSeries q a) z₀ = -1 := by
  dsimp only
  refine ⟨fun n h ↦ ?_, ?_⟩
  · have him := congrArg Complex.im h
    simp only [Complex.neg_im, Complex.natCast_im, neg_zero] at him
    exact im_two_pi_I_div_log_ne_zero one_half_complex_ne_zero norm_one_half_complex_lt_one him
  · have hpole := meromorphicOrderAt_qMilicicSeries_pole one_half_complex_ne_zero
      norm_one_half_complex_lt_one summable_norm_deltaZero (n := 0) (by simp) 1
    simpa only [Nat.cast_zero, neg_zero, Int.cast_one, one_mul, zero_add] using hpole

/-- Counterexample showing that for $q = 1/2$ and $a = \delta_0$, the residue of
`Papers.arxiv_1205_2854.qMilicicSeries q a` at $z = 0$ is $(2 \log 2)^{-1} \ne 1 = a_0$. -/
theorem erratum_milicic_residue_ne :
    let q : ℂ := ((1 / 2 : ℝ) : ℂ)
    let a : ℕ → ℂ := fun n ↦ if n = 0 then 1 else 0
    TauCeti.Contour.residue (qMilicicSeries q a) 0 ≠ a 0 := by
  dsimp only
  have hres := residue_qMilicicSeries_neg_nat one_half_complex_ne_zero
    norm_one_half_complex_lt_one summable_norm_deltaZero 0
  simp only [Nat.cast_zero, neg_zero, ↓reduceIte, mul_one] at hres ⊢
  rw [hres]
  exact one_half_sub_one_div_log_ne_one

end MilicicErrata

/-! ### Meromorphic continuation, simple-pole residues, and $q \to 1^-$ limit of $\Gamma_q$ -/

section MeromorphicQGamma

private lemma norm_ofReal_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  rw [Complex.norm_of_nonneg hq0.le]; exact hq1

private lemma ofReal_ne_zero {q : ℝ} (hq0 : 0 < q) : (q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hq0.ne'

/-- For $0 < q < 1$, the map $z \mapsto (q^z; q)_\infty$ is entire on $\mathbb{C}$. -/
theorem analyticOnNhd_qPochhammerInf_cpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ TauCeti.qPochhammerInf ((q : ℂ) ^ z) (q : ℂ)) Set.univ := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one hq0 hq1
  have hq_ne : (q : ℂ) ≠ 0 := ofReal_ne_zero hq0
  have hcpow : Differentiable ℂ (fun z : ℂ ↦ (q : ℂ) ^ z) :=
    fun z ↦ ((hasDerivAt_id z).const_cpow (Or.inl hq_ne)).differentiableAt
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ TauCeti.qPochhammerInf ((q : ℂ) ^ z) (q : ℂ)) :=
    (TauCeti.differentiable_qPochhammerInf_left hq_norm).comp hcpow
  exact hdiff.differentiableOn.analyticOnNhd isOpen_univ

private lemma analyticOnNhd_qGamma_num {q : ℝ} (hq1 : q < 1) :
    AnalyticOnNhd ℂ
      (fun z : ℂ ↦ ((1 - q : ℝ) : ℂ) ^ (1 - z) * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ))
      Set.univ := by
  have h1q_ne : ((1 - q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq1).ne'
  have hdiff : Differentiable ℂ
      (fun z : ℂ ↦ ((1 - q : ℝ) : ℂ) ^ (1 - z) * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)) :=
    fun z ↦ ((((hasDerivAt_id z).const_sub 1).const_cpow
      (Or.inl h1q_ne)).mul_const _).differentiableAt
  exact hdiff.differentiableOn.analyticOnNhd isOpen_univ

/-- Global meromorphy of Jackson's $q$-Gamma function `QCalculus.qGamma q` on all of $\mathbb{C}$
for $0 < q < 1$. -/
theorem meromorphicOn_qGamma {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    MeromorphicOn (QCalculus.qGamma q) Set.univ := by
  intro z _
  have hnum := (analyticOnNhd_qGamma_num hq1 z (Set.mem_univ z)).meromorphicAt
  have hden := (analyticOnNhd_qPochhammerInf_cpow hq0 hq1 z (Set.mem_univ z)).meromorphicAt
  rw [show QCalculus.qGamma q = fun w ↦
    ((1 - q : ℝ) : ℂ) ^ (1 - w) * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) /
      TauCeti.qPochhammerInf ((q : ℂ) ^ w) (q : ℂ) from funext (QCalculus.qGamma_def q)]
  exact hnum.fun_div hden

private lemma qPochhammer_neg_pow_eq {q : ℂ} (hq0 : q ≠ 0) (j : ℕ) :
    TauCeti.qPochhammer ((q ^ j)⁻¹) q j =
      (-1 : ℂ) ^ j * (q ^ ((j + 1).choose 2))⁻¹ * TauCeti.qPochhammer q q j := by
  have hsum : ∑ k ∈ range j, (j - k) = (j + 1).choose 2 := by
    have hnat : 2 * ∑ k ∈ range j, (j - k) = (j + 1) * j := by
      induction j with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
        have hstep : 2 * ((∑ k ∈ range m, (m - k)) + (m + 1)) =
            2 * (∑ k ∈ range m, (m - k)) + 2 * (m + 1) := by ring
        rw [hstep, ih]
        ring
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    omega
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
  have hfactor : ∀ k ∈ range j,
      (1 - (q ^ j)⁻¹ * q ^ k) = (-1 : ℂ) * (q ^ (j - k))⁻¹ * (1 - q ^ (j - k)) := by
    intro k hk
    have hkj : k < j := Finset.mem_range.mp hk
    have hpow : (q ^ j)⁻¹ * q ^ k = (q ^ (j - k))⁻¹ := by
      have hj_eq : q ^ j = q ^ (j - k) * q ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkj.le]
      rw [hj_eq, mul_inv]
      field_simp [pow_ne_zero (j - k) hq0, pow_ne_zero k hq0]
    rw [hpow]
    field_simp [pow_ne_zero (j - k) hq0]
    ring
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum,
    hsum]
  congr 1
  rw [← Finset.prod_range_reflect (fun k ↦ 1 - q * q ^ k) j]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hkj : k < j := Finset.mem_range.mp hk
  rw [← pow_succ', show j - 1 - k + 1 = j - k by omega]

private lemma hasDerivAt_qPochhammerInf_cpow_neg_nat {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (j : ℕ) :
    HasDerivAt (fun z : ℂ ↦ TauCeti.qPochhammerInf ((q : ℂ) ^ z) (q : ℂ))
      (-(Complex.log (q : ℂ)) * TauCeti.qPochhammer (((q : ℂ) ^ j)⁻¹) (q : ℂ) j *
        TauCeti.qPochhammerInf (q : ℂ) (q : ℂ)) (-(j : ℂ)) := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one hq0 hq1
  have hq_ne : (q : ℂ) ≠ 0 := ofReal_ne_zero hq0
  have hfact : ∀ z : ℂ, TauCeti.qPochhammerInf ((q : ℂ) ^ z) (q : ℂ) =
      (1 - (q : ℂ) ^ (z + (j : ℂ))) *
        (TauCeti.qPochhammer ((q : ℂ) ^ z) (q : ℂ) j *
          TauCeti.qPochhammerInf ((q : ℂ) ^ (z + (j : ℂ) + 1)) (q : ℂ)) := fun z ↦ by
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq_norm ((q : ℂ) ^ z) j,
      TauCeti.qPochhammerInf_eq_mul_shift hq_norm ((q : ℂ) ^ z * (q : ℂ) ^ j)]
    have h1 : (q : ℂ) ^ z * (q : ℂ) ^ j = (q : ℂ) ^ (z + (j : ℂ)) := by
      rw [Complex.cpow_add _ _ hq_ne, Complex.cpow_natCast]
    have h2 : (q : ℂ) ^ (z + (j : ℂ)) * (q : ℂ) = (q : ℂ) ^ (z + (j : ℂ) + 1) := by
      rw [Complex.cpow_add (z + (j : ℂ)) 1 hq_ne, Complex.cpow_one]
    rw [h1, h2]
    ring
  have hdiff_poch : DifferentiableAt ℂ
      (fun z : ℂ ↦ TauCeti.qPochhammer ((q : ℂ) ^ z) (q : ℂ) j) (-(j : ℂ)) := by
    have hfun : (fun z : ℂ ↦ TauCeti.qPochhammer ((q : ℂ) ^ z) (q : ℂ) j) =
        fun z : ℂ ↦ ∏ k ∈ range j, (1 - (q : ℂ) ^ z * (q : ℂ) ^ k) :=
      funext fun z ↦ TauCeti.qPochhammer_def _ _ _
    rw [hfun]
    exact (HasDerivAt.fun_finsetProd fun k _ ↦
      (((hasDerivAt_id (-(j : ℂ))).const_cpow (Or.inl hq_ne)).mul_const
        ((q : ℂ) ^ k)).const_sub 1).differentiableAt
  have hdiff_tail : DifferentiableAt ℂ
      (fun z : ℂ ↦ TauCeti.qPochhammerInf ((q : ℂ) ^ (z + (j : ℂ) + 1)) (q : ℂ)) (-(j : ℂ)) := by
    have hshift : Differentiable ℂ (fun z : ℂ ↦ z + (j : ℂ) + 1) := by fun_prop
    have hcomp : Differentiable ℂ
        (fun z : ℂ ↦ TauCeti.qPochhammerInf ((q : ℂ) ^ (z + (j : ℂ) + 1)) (q : ℂ)) :=
      (differentiableOn_univ.mp
        (analyticOnNhd_qPochhammerInf_cpow hq0 hq1).differentiableOn).comp hshift
    exact hcomp (-(j : ℂ))
  have hmid : HasDerivAt (fun z : ℂ ↦ 1 - (q : ℂ) ^ (z + (j : ℂ)))
      (-(Complex.log (q : ℂ))) (-(j : ℂ)) := by
    have hadd : HasDerivAt (fun z : ℂ ↦ z + (j : ℂ)) 1 (-(j : ℂ)) :=
      (hasDerivAt_id (-(j : ℂ))).add_const (j : ℂ)
    have hcpow : HasDerivAt (fun z : ℂ ↦ (q : ℂ) ^ (z + (j : ℂ)))
        ((q : ℂ) ^ (-(j : ℂ) + (j : ℂ)) * Complex.log (q : ℂ) * 1) (-(j : ℂ)) :=
      hadd.const_cpow (Or.inl hq_ne)
    simpa only [neg_add_cancel, Complex.cpow_zero, one_mul, mul_one] using hcpow.const_sub 1
  let G : ℂ → ℂ := fun z ↦
    TauCeti.qPochhammer ((q : ℂ) ^ z) (q : ℂ) j *
      TauCeti.qPochhammerInf ((q : ℂ) ^ (z + (j : ℂ) + 1)) (q : ℂ)
  have hG_diff : DifferentiableAt ℂ G (-(j : ℂ)) := hdiff_poch.mul hdiff_tail
  have hprod := hmid.mul hG_diff.hasDerivAt
  have hval_mid : (1 : ℂ) - (q : ℂ) ^ (-(j : ℂ) + (j : ℂ)) = 0 := by
    rw [neg_add_cancel, Complex.cpow_zero, sub_self]
  have hG_val : G (-(j : ℂ)) =
      TauCeti.qPochhammer (((q : ℂ) ^ j)⁻¹) (q : ℂ) j *
        TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) := by
    dsimp only [G]
    rw [Complex.cpow_neg, Complex.cpow_natCast, neg_add_cancel, zero_add, Complex.cpow_one]
  rw [show (fun z : ℂ ↦ TauCeti.qPochhammerInf ((q : ℂ) ^ z) (q : ℂ)) =
      fun z ↦ (1 - (q : ℂ) ^ (z + (j : ℂ))) * G z from funext hfact]
  convert hprod using 1
  rw [hval_mid, zero_mul, add_zero, hG_val]
  ring

private lemma qPochhammerInf_cpow_neg_nat_eq_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (j : ℕ) :
    TauCeti.qPochhammerInf ((q : ℂ) ^ (-(j : ℂ))) (q : ℂ) = 0 := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one hq0 hq1
  have hq_ne : (q : ℂ) ≠ 0 := ofReal_ne_zero hq0
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq_norm _ j,
    TauCeti.qPochhammerInf_eq_mul_shift hq_norm _]
  have h1 : (q : ℂ) ^ (-(j : ℂ)) * (q : ℂ) ^ j = 1 := by
    rw [Complex.cpow_neg, Complex.cpow_natCast, inv_mul_cancel₀ (pow_ne_zero j hq_ne)]
  rw [h1, sub_self, zero_mul, mul_zero]

private lemma deriv_qPochhammerInf_cpow_neg_nat_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (j : ℕ) :
    deriv (fun z : ℂ ↦ TauCeti.qPochhammerInf ((q : ℂ) ^ z) (q : ℂ)) (-(j : ℂ)) ≠ 0 := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one hq0 hq1
  have hq_ne : (q : ℂ) ≠ 0 := ofReal_ne_zero hq0
  rw [(hasDerivAt_qPochhammerInf_cpow_neg_nat hq0 hq1 j).deriv, qPochhammer_neg_pow_eq hq_ne j]
  refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (log_ne_zero hq_ne hq_norm)) ?_)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm hq_norm)
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero j (by norm_num))
    (inv_ne_zero (pow_ne_zero _ hq_ne)))
    (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq_norm j)

/-- Simple-pole meromorphic order $-1$ of `QCalculus.qGamma q` at every nonpositive integer $-j$
($j \in \mathbb{N}$) for $0 < q < 1$. -/
theorem meromorphicOrderAt_qGamma_neg_nat {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (j : ℕ) :
    meromorphicOrderAt (QCalculus.qGamma q) (-(j : ℂ)) = -1 := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one hq0 hq1
  have h1q_ne : ((1 - q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq1).ne'
  have hnum_an := analyticOnNhd_qGamma_num hq1 (-(j : ℂ)) (Set.mem_univ _)
  have hden_an := analyticOnNhd_qPochhammerInf_cpow hq0 hq1 (-(j : ℂ)) (Set.mem_univ _)
  have hnum_ne : ((1 - q : ℝ) : ℂ) ^ (1 - -(j : ℂ)) * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ≠ 0 :=
    mul_ne_zero (by rw [Complex.cpow_def_of_ne_zero h1q_ne]; exact Complex.exp_ne_zero _)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm hq_norm)
  rw [show QCalculus.qGamma q = fun z ↦
    ((1 - q : ℝ) : ℂ) ^ (1 - z) * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) /
      TauCeti.qPochhammerInf ((q : ℂ) ^ z) (q : ℂ) from funext (QCalculus.qGamma_def q)]
  exact TauCeti.Contour.meromorphicOrderAt_div_eq_neg_one hnum_an hnum_ne hden_an
    (qPochhammerInf_cpow_neg_nat_eq_zero hq0 hq1 j)
    (deriv_qPochhammerInf_cpow_neg_nat_ne_zero hq0 hq1 j)

/-- Exact simple-pole residue of Jackson's $q$-Gamma function `QCalculus.qGamma q` at every
nonpositive integer $-j$ ($j \in \mathbb{N}$) for $0 < q < 1$:
$$\mathrm{Res}(\Gamma_q, -j) = \frac{q - 1}{\log q} \cdot
\frac{(-1)^j q^{\binom{j + 1}{2}}}{[j]_q!}.$$ -/
theorem residue_qGamma_neg_nat {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (j : ℕ) :
    TauCeti.Contour.residue (QCalculus.qGamma q) (-(j : ℂ)) =
      (((q : ℂ) - 1) / Complex.log (q : ℂ)) *
        ((-1 : ℂ) ^ j * (q : ℂ) ^ ((j + 1).choose 2) / QAnalogue.qFactorial (q : ℂ) j) := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one hq0 hq1
  have hq_ne : (q : ℂ) ≠ 0 := ofReal_ne_zero hq0
  have hlog_ne : Complex.log (q : ℂ) ≠ 0 := log_ne_zero hq_ne hq_norm
  have h1q_ne : (1 : ℂ) - (q : ℂ) ≠ 0 := one_sub_ne_zero_of_norm_lt_one hq_norm
  have hpoch_q_inf : TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm hq_norm
  have hfac_ne : QAnalogue.qFactorial (q : ℂ) j ≠ 0 :=
    QCalculus.qFactorial_ne_zero_of_norm_lt_one hq_norm j
  have hnum_an := analyticOnNhd_qGamma_num hq1 (-(j : ℂ)) (Set.mem_univ _)
  have hden_an := analyticOnNhd_qPochhammerInf_cpow hq0 hq1 (-(j : ℂ)) (Set.mem_univ _)
  have hres := TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hnum_an hden_an
    (qPochhammerInf_cpow_neg_nat_eq_zero hq0 hq1 j)
    (deriv_qPochhammerInf_cpow_neg_nat_ne_zero hq0 hq1 j)
  have hpow : ((1 - q : ℝ) : ℂ) ^ (1 - -(j : ℂ)) = (1 - (q : ℂ)) ^ (j + 1) := by
    rw [show (1 : ℂ) - -(j : ℂ) = ((j + 1 : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
    push_cast; rfl
  have hneg_sq : ((-1 : ℂ) ^ j) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
  rw [show QCalculus.qGamma q = fun z ↦
      ((1 - q : ℝ) : ℂ) ^ (1 - z) * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) /
        TauCeti.qPochhammerInf ((q : ℂ) ^ z) (q : ℂ) from funext (QCalculus.qGamma_def q),
    hres, (hasDerivAt_qPochhammerInf_cpow_neg_nat hq0 hq1 j).deriv, hpow,
    qPochhammer_neg_pow_eq hq_ne j, QCalculus.qPochhammer_self_eq_one_sub_pow_mul_qFactorial]
  have hpow_ne : (q : ℂ) ^ ((j + 1).choose 2) ≠ 0 := pow_ne_zero _ hq_ne
  have hneg1_ne : (-1 : ℂ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  have h1qj_ne : (1 - (q : ℂ)) ^ j ≠ 0 := pow_ne_zero j h1q_ne
  rw [pow_succ (1 - (q : ℂ)) j]
  field_simp [hlog_ne, h1q_ne, h1qj_ne, hpoch_q_inf, hfac_ne, hpow_ne, hneg1_ne]
  rw [hneg_sq, one_mul]
  ring

/-- Counterexample showing that at $q = 1/2$ and $j = 0$, the residue of $\Gamma_q$ at $0$ is
$(2 \log 2)^{-1} \ne 1 = (-1)^0 q^{\binom{1}{2}} / [0]_q!$. -/
theorem erratum_qGamma_residue_ne :
    TauCeti.Contour.residue (QCalculus.qGamma (1 / 2 : ℝ)) 0 ≠
      (-1 : ℂ) ^ 0 * ((1 / 2 : ℝ) : ℂ) ^ ((0 + 1).choose 2) /
        QAnalogue.qFactorial ((1 / 2 : ℝ) : ℂ) 0 := by
  have hres := residue_qGamma_neg_nat (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 0
  have hchoose12 : Nat.choose (0 + 1) 2 = 0 := by decide
  rw [hchoose12] at hres ⊢
  simp only [Nat.cast_zero, neg_zero, pow_zero, QAnalogue.qFactorial_zero, mul_one, div_one]
    at hres ⊢
  rw [hres]
  exact one_half_sub_one_div_log_ne_one

private lemma tendsto_sub_one_div_log_nhdsLT_one :
    Tendsto (fun q : ℝ ↦ ((q : ℂ) - 1) / Complex.log (q : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) := by
  have hlog_deriv : HasDerivAt Real.log 1 (1 : ℝ) := by
    simpa only [inv_one] using Real.hasDerivAt_log one_ne_zero
  have hslope : Tendsto (fun q : ℝ ↦ (Real.log q - Real.log 1) / (q - 1)) (𝓝[≠] 1) (𝓝 (1 : ℝ)) :=
    (hasDerivAt_iff_tendsto_slope.mp hlog_deriv).congr fun _ ↦ by simp [slope_def_field]
  have hslope_lt : Tendsto (fun q : ℝ ↦ Real.log q / (q - 1)) (𝓝[<] 1) (𝓝 (1 : ℝ)) := by
    simpa only [Real.log_one, sub_zero] using
      hslope.mono_left (nhdsWithin_mono 1 fun x hx ↦ ne_of_lt hx)
  have hinv : Tendsto (fun q : ℝ ↦ (q - 1) / Real.log q) (𝓝[<] 1) (𝓝 (1 : ℝ)) := by
    simpa only [inv_one, inv_div] using hslope_lt.inv₀ one_ne_zero
  have hcoe : Tendsto (fun q : ℝ ↦ (((q - 1) / Real.log q : ℝ) : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto 1).comp hinv
  refine hcoe.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_log hq.1.le]

/-- Classical $q \to 1^-$ limit of the simple-pole residue of `QCalculus.qGamma q` at $-j$:
$$\lim_{q \to 1^-} \mathrm{Res}(\Gamma_q, -j) = \frac{(-1)^j}{j!}.$$ -/
theorem tendsto_residue_qGamma_neg_nat (j : ℕ) :
    Tendsto (fun q : ℝ ↦ TauCeti.Contour.residue (QCalculus.qGamma q) (-(j : ℂ)))
      (𝓝[<] 1) (𝓝 ((-1 : ℂ) ^ j / (j.factorial : ℂ))) := by
  have hofReal : Tendsto (fun q : ℝ ↦ (q : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun q : ℝ ↦ (-1 : ℂ) ^ j * (q : ℂ) ^ ((j + 1).choose 2))
      (𝓝[<] 1) (𝓝 ((-1 : ℂ) ^ j)) := by
    simpa only [one_pow, mul_one] using
      tendsto_const_nhds.mul (hofReal.pow ((j + 1).choose 2))
  have hfrac : Tendsto
      (fun q : ℝ ↦ (-1 : ℂ) ^ j * (q : ℂ) ^ ((j + 1).choose 2) / QAnalogue.qFactorial (q : ℂ) j)
      (𝓝[<] 1) (𝓝 ((-1 : ℂ) ^ j / (j.factorial : ℂ))) :=
    hnum.div (QCalculus.tendsto_qFactorial_nhdsLT_one j) (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
  have hprod : Tendsto
      (fun q : ℝ ↦ (((q : ℂ) - 1) / Complex.log (q : ℂ)) *
        ((-1 : ℂ) ^ j * (q : ℂ) ^ ((j + 1).choose 2) / QAnalogue.qFactorial (q : ℂ) j))
      (𝓝[<] 1) (𝓝 ((-1 : ℂ) ^ j / (j.factorial : ℂ))) := by
    simpa only [one_mul] using tendsto_sub_one_div_log_nhdsLT_one.mul hfrac
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  exact (residue_qGamma_neg_nat hq.1 hq.2 j).symm

end MeromorphicQGamma

/-! ### Unit Jackson $q$-integral expansion of $\int_0^1 t^{z - 1} E_q(-q t)\,d_q t$ -/

section JacksonIntegralExpansion

private lemma choose_two_succ (j : ℕ) : (j + 1).choose 2 = j.choose 2 + j := by
  rw [Nat.choose_succ_succ' j 1, Nat.choose_one_right, add_comm]

/-- Absolute summability of the $q$-Gamma Miličić coefficient sequence
$j \mapsto (-1)^j q^{\binom{j + 1}{2}} / [j]_q!$ for $0 < q < 1$. -/
theorem summable_norm_qGamma_milicicCoeff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable fun j : ℕ ↦
      ‖(-1 : ℂ) ^ j * (q : ℂ) ^ ((j + 1).choose 2) / QAnalogue.qFactorial (q : ℂ) j‖ := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one hq0 hq1
  have h1q_ne : (1 : ℂ) - (q : ℂ) ≠ 0 := one_sub_ne_zero_of_norm_lt_one hq_norm
  refine (QCalculus.summable_norm_euler_qPochhammerInf hq_norm
    ((1 - (q : ℂ)) * (q : ℂ))).congr fun j ↦ congrArg norm ?_
  rw [QCalculus.qPochhammer_self_eq_one_sub_pow_mul_qFactorial, mul_pow, choose_two_succ, pow_add]
  field_simp [pow_ne_zero j h1q_ne, QCalculus.qFactorial_ne_zero_of_norm_lt_one hq_norm j]

private lemma norm_cpow_ofReal_pow_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : 0 < z.re) : ‖(q : ℂ) ^ z‖ < 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]; exact Real.rpow_lt_one hq0.le hq1 hz

private lemma ofReal_pow_cpow_eq {q : ℝ} (hq0 : 0 < q) (n : ℕ) (w : ℂ) :
    ((q : ℂ) ^ n) ^ w = ((q : ℂ) ^ w) ^ n := by
  have hq_ne : (q : ℂ) ≠ 0 := ofReal_ne_zero hq0
  rw [Complex.cpow_def_of_ne_zero (pow_ne_zero n hq_ne), Complex.cpow_def_of_ne_zero hq_ne,
    ← Complex.exp_nat_mul, show (q : ℂ) ^ n = ((q ^ n : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log (pow_pos hq0 n).le, Real.log_pow, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_log hq0.le]
  congr 1; ring

/-- Unit Jackson $q$-integral partial-fraction expansion for $0 < q < 1$ and $\mathrm{Re}(z) > 0$:
$$\int_0^1 t^{z - 1} E_q(-q t)\,d_q t =
\sum_{j = 0}^\infty \frac{(-1)^j q^{\binom{j + 1}{2}}}{[j]_q!} \frac{1}{[z + j]_q},$$
where $E_q(-q t) = ((1 - q) q t; q)_\infty$. -/
theorem jacksonIntegral_unit_qGamma_eq_qMilicicSeries {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z : ℂ} (hz : 0 < z.re) :
    QCalculus.jacksonIntegral (q : ℂ)
      (fun t ↦ t ^ (z - 1) * TauCeti.qPochhammerInf ((1 - (q : ℂ)) * (q : ℂ) * t) (q : ℂ)) 1 =
    qMilicicSeries (q : ℂ)
      (fun j ↦ (-1 : ℂ) ^ j * (q : ℂ) ^ ((j + 1).choose 2) / QAnalogue.qFactorial (q : ℂ) j) z := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := norm_ofReal_lt_one hq0 hq1
  have hq_ne : (q : ℂ) ≠ 0 := ofReal_ne_zero hq0
  have h1q_ne : (1 : ℂ) - (q : ℂ) ≠ 0 := one_sub_ne_zero_of_norm_lt_one hq_norm
  have hqz_lt : ‖(q : ℂ) ^ z‖ < 1 := norm_cpow_ofReal_pow_lt_one hq0 hq1 hz
  let c : ℕ → ℂ := fun j ↦
    (-1 : ℂ) ^ j * (q : ℂ) ^ ((j + 1).choose 2) / QAnalogue.qFactorial (q : ℂ) j
  let F : ℕ → ℕ → ℂ := fun n j ↦ c j * ((q : ℂ) ^ (z + (j : ℂ))) ^ n
  have hchoose : ∀ j : ℕ, (j + 1).choose 2 = j.choose 2 + j := fun j ↦ by
    rw [Nat.choose_succ_succ' j 1, Nat.choose_one_right, add_comm]
  have hF_norm_le : ∀ p : ℕ × ℕ, ‖F p.1 p.2‖ ≤ ‖(q : ℂ) ^ z‖ ^ p.1 * ‖c p.2‖ := fun ⟨n, j⟩ ↦ by
    dsimp only [F]
    rw [norm_mul, norm_pow, Complex.cpow_add _ _ hq_ne, Complex.cpow_natCast, norm_mul, norm_pow,
      mul_comm (‖(q : ℂ) ^ z‖ ^ n)]
    have hqj_le : ‖(q : ℂ)‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) hq_norm.le
    have hprod_le : ‖(q : ℂ) ^ z‖ * ‖(q : ℂ)‖ ^ j ≤ ‖(q : ℂ) ^ z‖ :=
      mul_le_of_le_one_right (norm_nonneg _) hqj_le
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hprod_le n) (norm_nonneg _)
  have hdouble : Summable (Function.uncurry F) := by
    have hdom : Summable (fun p : ℕ × ℕ ↦ ‖(q : ℂ) ^ z‖ ^ p.1 * ‖c p.2‖) :=
      (summable_geometric_of_lt_one (norm_nonneg _) hqz_lt).mul_of_nonneg
        (summable_norm_qGamma_milicicCoeff hq0 hq1)
        (fun _ ↦ pow_nonneg (norm_nonneg _) _) (fun _ ↦ norm_nonneg _)
    exact hdom.of_norm_bounded hF_norm_le
  have hterm_n : ∀ n : ℕ,
      (q : ℂ) ^ n * (((1 : ℂ) * (q : ℂ) ^ n) ^ (z - 1) *
        TauCeti.qPochhammerInf ((1 - (q : ℂ)) * (q : ℂ) * ((1 : ℂ) * (q : ℂ) ^ n)) (q : ℂ)) =
      ∑' j : ℕ, F n j := fun n ↦ by
    have heuler := (QCalculus.hasSum_euler_qPochhammerInf hq_norm
      ((1 - (q : ℂ)) * (q : ℂ) * ((1 : ℂ) * (q : ℂ) ^ n))).tsum_eq
    rw [← heuler, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have hpow_z : ((q : ℂ) ^ n) ^ (z - 1) * (q : ℂ) ^ n = ((q : ℂ) ^ z) ^ n := by
      rw [ofReal_pow_cpow_eq hq0 n (z - 1), Complex.cpow_sub _ _ hq_ne, Complex.cpow_one,
        div_pow, div_mul_cancel₀ _ (pow_ne_zero n hq_ne)]
    have hfac_ne : QAnalogue.qFactorial (q : ℂ) j ≠ 0 :=
      QCalculus.qFactorial_ne_zero_of_norm_lt_one hq_norm j
    dsimp only [F, c]
    rw [one_mul, QCalculus.qPochhammer_self_eq_one_sub_pow_mul_qFactorial, mul_pow, mul_pow,
      hchoose j, pow_add (q : ℂ), Complex.cpow_add _ _ hq_ne, Complex.cpow_natCast, mul_pow,
      ← mul_assoc ((q : ℂ) ^ n), mul_comm ((q : ℂ) ^ n) (((q : ℂ) ^ n) ^ (z - 1)), hpow_z,
      ← pow_mul, ← pow_mul, mul_comm n j]
    field_simp [pow_ne_zero j h1q_ne, hfac_ne]
  have hterm_j : ∀ j : ℕ,
      (1 - (q : ℂ)) * ∑' n : ℕ, F n j = c j / QCalculus.qNumber (q : ℂ) (z + (j : ℂ)) := fun j ↦ by
    have hlt : ‖(q : ℂ) ^ (z + (j : ℂ))‖ < 1 := by
      rw [Complex.cpow_add _ _ hq_ne, Complex.cpow_natCast, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hq_norm.le)).trans_lt hqz_lt
    have hgeom : ∑' n : ℕ, ((q : ℂ) ^ (z + (j : ℂ))) ^ n = (1 - (q : ℂ) ^ (z + (j : ℂ)))⁻¹ :=
      tsum_geometric_of_norm_lt_one hlt
    dsimp only [F]
    rw [tsum_mul_left, hgeom, QCalculus.qNumber_def, div_div_eq_mul_div, div_eq_mul_inv]
    ring
  rw [QCalculus.jacksonIntegral_def, mul_one, tsum_congr hterm_n,
    ← hdouble.tsum_comm, ← tsum_mul_left, qMilicicSeries_def]
  exact tsum_congr hterm_j

end JacksonIntegralExpansion

end Papers.arxiv_1205_2854
