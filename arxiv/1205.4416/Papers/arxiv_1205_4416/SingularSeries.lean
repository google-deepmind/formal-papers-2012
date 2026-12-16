/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.FourierCircleMethod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6: Singular Series Local Factors, Major-Arc Lower Bound (`thm:cMNis`),
and Exceptional Set (`thm:cMNtoMNU`)

Formalizes the Section 6 singular series and major-arc lower bound machinery from
Bourgain–Kontorovich (`arXiv:1205.4416v2`, `Apoll19.tex:3456-3575`):
- `localModularDensity`: coset-averaged Ramanujan sum at modulus $q$.
- `localModularDensity_prime_factor`: exact identity
  $1 + \frac{1}{|G_0(p)|} \sum_{g_0 \in G_0(p)} c_p(\mathrm{phase}(g_0)) =
  p \cdot \frac{\#\{g_0 \in G_0(p) \mid p \mid \mathrm{phase}(g_0)\}}{|G_0(p)|} \ge 0$.
- `localModularDensity_prime_pow_telescope`: telescoping of partial Euler factors
  $1 + \sum_{j=1}^k \frac{1}{|G_0(p^j)|} \sum_{g_0 \in G_0(p^j)} c_{p^j}(\mathrm{phase}(g_0))$
  under regular projection to
  $p^k \cdot \frac{\#\{g_0 \in G_0(p^k) \mid p^k \mid \mathrm{phase}(p^k, g_0)\}}
    {|G_0(p^k)|} \ge 0$.
- `thm_6_1_major_arc_lower` (**Theorem 6.1**, `thm:cMNis`): combining
  `majorArc_singularSeries_approx` and `archimedeanWeight_ge` to obtain
  $\operatorname{Re}(\mathfrak{M}) \ge
  \frac{1}{5} c_{\mathfrak{S}} \frac{K_0}{N} c_{\mathrm{arch}}$.
- `thm_6_2_exceptional_set` (**Theorem 6.2**, `thm:cMNtoMNU`): $\ell^1$ Markov
  exceptional-set transfer from $\mathcal{M}_N$ to $\mathcal{M}_N^U$.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset

/-- Coset-averaged Ramanujan sum $\frac{1}{|G_0(q)|} \sum_{g_0 \in G_0(q)} c_q(\mathrm{phase}(g_0))$
at modulus $q$. -/
@[expose] noncomputable def localModularDensity {Γ₀ : Type*}
    (G₀ : ℕ → Finset Γ₀) (phase : ℕ → Γ₀ → ℤ) (q : ℕ) : ℂ :=
  (1 / ((G₀ q).card : ℂ)) * ∑ g₀ ∈ G₀ q, ramanujanSum q (phase q g₀)

/-- At a prime $p$, the local Euler factor $1 + \mathrm{localModularDensity}(p)$ equals
$p \cdot \frac{\#\{g_0 \in G_0(p) \mid p \mid \mathrm{phase}(p, g_0)\}}{|G_0(p)|}$. -/
theorem localModularDensity_prime_factor {Γ₀ : Type*}
    (G₀ : ℕ → Finset Γ₀) (phase : ℕ → Γ₀ → ℤ) {p : ℕ} (hp : Nat.Prime p)
    (hcard : (G₀ p).Nonempty) :
    1 + localModularDensity G₀ phase p =
      (p : ℂ) * (((G₀ p).filter (fun g₀ ↦ (p : ℤ) ∣ phase p g₀)).card : ℂ) /
        ((G₀ p).card : ℂ) := by
  have hcard_ne : ((G₀ p).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hcard).ne'
  unfold localModularDensity
  have hsum : ∑ g₀ ∈ G₀ p, ramanujanSum p (phase p g₀) =
      (p : ℂ) * (((G₀ p).filter (fun g₀ ↦ (p : ℤ) ∣ phase p g₀)).card : ℂ) -
        ((G₀ p).card : ℂ) := by
    simp_rw [ramanujanSum_prime hp]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := G₀ p) (p := fun g₀ ↦ (p : ℤ) ∣ phase p g₀)
    have hpartC : (((G₀ p).filter (fun g₀ ↦ (p : ℤ) ∣ phase p g₀)).card : ℂ) +
        (((G₀ p).filter (fun g₀ ↦ ¬(p : ℤ) ∣ phase p g₀)).card : ℂ) = ((G₀ p).card : ℂ) := by
      exact_mod_cast hpart
    linear_combination -hpartC
  rw [hsum]
  field_simp [hcard_ne]
  ring

/-- Local prime-power Euler factor telescoping: if for each $1 \le j \le k$ the proportion of
cosets satisfying $p^{j-1} \mid \mathrm{phase}(p^j, g_0)$ equals the proportion at level $p^{j-1}$,
then the partial sum $1 + \sum_{j=1}^k \mathrm{localModularDensity}(p^j)$ telescopes to
$p^k \cdot \frac{\#\{g_0 \in G_0(p^k) \mid p^k \mid \mathrm{phase}(p^k, g_0)\}}{|G_0(p^k)|}$. -/
theorem localModularDensity_prime_pow_telescope {Γ₀ : Type*}
    (G₀ : ℕ → Finset Γ₀) (phase : ℕ → Γ₀ → ℤ) {p : ℕ} (hp : Nat.Prime p)
    (hcard : ∀ j : ℕ, (G₀ (p ^ j)).Nonempty)
    (hproj : ∀ j : ℕ, 1 ≤ j →
      (((G₀ (p ^ j)).filter (fun g₀ ↦ ((p ^ (j - 1) : ℕ) : ℤ) ∣ phase (p ^ j) g₀)).card : ℂ) /
          ((G₀ (p ^ j)).card : ℂ) =
        (((G₀ (p ^ (j - 1))).filter (fun g₀ ↦
            ((p ^ (j - 1) : ℕ) : ℤ) ∣ phase (p ^ (j - 1)) g₀)).card : ℂ) /
          ((G₀ (p ^ (j - 1))).card : ℂ))
    (k : ℕ) :
    1 + ∑ j ∈ Finset.Icc 1 k, localModularDensity G₀ phase (p ^ j) =
      ((p ^ k : ℕ) : ℂ) *
        (((G₀ (p ^ k)).filter (fun g₀ ↦ ((p ^ k : ℕ) : ℤ) ∣ phase (p ^ k) g₀)).card : ℂ) /
          ((G₀ (p ^ k)).card : ℂ) := by
  induction k with
  | zero =>
    have h0 : Finset.Icc 1 0 = ∅ := by ext x; simp
    have hcard0 : ((G₀ 1).card : ℂ) ≠ 0 := by
      simpa using Nat.cast_ne_zero (R := ℂ).mpr (Finset.card_pos.mpr (hcard 0)).ne'
    simp only [h0, Finset.sum_empty, add_zero, pow_zero, Nat.cast_one, one_mul,
      one_dvd, Finset.filter_true]
    field_simp [hcard0]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnotmem, add_comm (localModularDensity G₀ phase _),
      ← add_assoc, ih]
    have hk1 : 1 ≤ k + 1 := by omega
    have hcard_ne : ((G₀ (p ^ (k + 1))).card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (hcard (k + 1))).ne'
    have hterm : localModularDensity G₀ phase (p ^ (k + 1)) =
        ((p ^ (k + 1) : ℕ) : ℂ) *
            (((G₀ (p ^ (k + 1))).filter
              (fun g₀ ↦ ((p ^ (k + 1) : ℕ) : ℤ) ∣ phase (p ^ (k + 1)) g₀)).card : ℂ) /
              ((G₀ (p ^ (k + 1))).card : ℂ) -
          ((p ^ k : ℕ) : ℂ) *
            (((G₀ (p ^ k)).filter
              (fun g₀ ↦ ((p ^ k : ℕ) : ℤ) ∣ phase (p ^ k) g₀)).card : ℂ) /
              ((G₀ (p ^ k)).card : ℂ) := by
      unfold localModularDensity
      have hsum : ∑ g₀ ∈ G₀ (p ^ (k + 1)), ramanujanSum (p ^ (k + 1)) (phase (p ^ (k + 1)) g₀) =
          ((p ^ (k + 1) : ℕ) : ℂ) *
              (((G₀ (p ^ (k + 1))).filter
                (fun g₀ ↦ ((p ^ (k + 1) : ℕ) : ℤ) ∣ phase (p ^ (k + 1)) g₀)).card : ℂ) -
            ((p ^ k : ℕ) : ℂ) *
              (((G₀ (p ^ (k + 1))).filter
                (fun g₀ ↦ ((p ^ k : ℕ) : ℤ) ∣ phase (p ^ (k + 1)) g₀)).card : ℂ) := by
        simp_rw [ramanujanSum_prime_pow hp hk1, Finset.sum_sub_distrib, Finset.sum_ite,
          Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero, Nat.add_sub_cancel]
        ring
      rw [hsum, mul_sub]
      have hpj := hproj (k + 1) hk1
      simp only [Nat.add_sub_cancel] at hpj
      let c_next : ℂ := (((G₀ (p ^ (k + 1))).filter
        (fun g₀ ↦ ((p ^ (k + 1) : ℕ) : ℤ) ∣ phase (p ^ (k + 1)) g₀)).card : ℂ)
      let c_cur : ℂ := (((G₀ (p ^ (k + 1))).filter
        (fun g₀ ↦ ((p ^ k : ℕ) : ℤ) ∣ phase (p ^ (k + 1)) g₀)).card : ℂ)
      change (1 / ((G₀ (p ^ (k + 1))).card : ℂ)) * (((p ^ (k + 1) : ℕ) : ℂ) * c_next) -
          (1 / ((G₀ (p ^ (k + 1))).card : ℂ)) * (((p ^ k : ℕ) : ℂ) * c_cur) = _
      have h1_term : (1 / ((G₀ (p ^ (k + 1))).card : ℂ)) * (((p ^ (k + 1) : ℕ) : ℂ) * c_next) =
          ((p ^ (k + 1) : ℕ) : ℂ) * c_next / ((G₀ (p ^ (k + 1))).card : ℂ) := by ring
      have h2_term : (1 / ((G₀ (p ^ (k + 1))).card : ℂ)) * (((p ^ k : ℕ) : ℂ) * c_cur) =
          ((p ^ k : ℕ) : ℂ) * (c_cur / ((G₀ (p ^ (k + 1))).card : ℂ)) := by ring
      rw [h1_term, h2_term]
      have hpj' : c_cur / ((G₀ (p ^ (k + 1))).card : ℂ) =
          (((G₀ (p ^ k)).filter (fun g₀ ↦ ((p ^ k : ℕ) : ℤ) ∣ phase (p ^ k) g₀)).card : ℂ) /
            ((G₀ (p ^ k)).card : ℂ) := hpj
      rw [hpj']
      ring
    rw [hterm]
    ring

/-- **Theorem 6.1 (`thm:cMNis`, `Apoll19.tex:3456`)**:
Combining `majorArc_singularSeries_approx` and `archimedeanWeight_ge` from
`FourierCircleMethod.lean`, if the truncated singular series satisfies
$\operatorname{Re}(\mathfrak{S}_{Q_0}) \ge c_{\mathfrak{S}} > 0$ and the coset approximation
error satisfies $(Q_0)^4 \frac{K_0}{N} E_{\mathrm{coset}} \le \frac{1}{2} c_{\mathfrak{S}} W$,
then the major-arc contribution satisfies
$$
\operatorname{Re}(\mathfrak{M}) \ge
  \frac{1}{5} c_{\mathfrak{S}} \frac{K_0}{N}
  \cdot \#\{\gamma \in F \mid |\mathrm{val}(\gamma)| < \tfrac{N}{2 K_0}\}.
$$ -/
theorem thm_6_1_major_arc_lower {G : Type*} (F : Finset G)
    (Q₀ : ℕ) (hQ₀ : 1 ≤ Q₀)
    (G₀ : ℕ → Type*) [∀ q, Fintype (G₀ q)] [∀ q, DecidableEq (G₀ q)]
    (coset : ∀ q, G → G₀ q) (phase : ∀ q, G₀ q → ℤ) (idx : ℕ → ℕ)
    (hG₀_card : ∀ q, 1 ≤ q → q < Q₀ → Fintype.card (G₀ q) ≤ q ^ 2)
    (val : G → ℝ) (N K₀ E_coset c_S : ℝ)
    (hN : 0 < N) (hK₀ : 0 < K₀) (hE : 0 ≤ E_coset) (hc_S : 0 ≤ c_S)
    (hcoset : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q,
      ‖∑ γ ∈ F.filter (fun γ ↦ coset q γ = γ₀),
          ((hatFuncFT (K₀ / N * val γ) : ℝ) : ℂ) -
        (1 / (idx q : ℂ)) * ∑ γ ∈ F, ((hatFuncFT (K₀ / N * val γ) : ℝ) : ℂ)‖ ≤ E_coset)
    (hS_re : c_S ≤ (singularSeriesTrunc Q₀ G₀ phase idx).re)
    (herr : (Q₀ : ℝ) ^ 4 * (K₀ / N * E_coset) ≤
      (1 / 2 : ℝ) * c_S * archimedeanWeight F val N K₀) :
    let eMod : ℕ → ℤ → ℂ := fun q a ↦
      Complex.exp (2 * Real.pi * Complex.I * (a : ℝ) / (q : ℝ))
    let fM : ℂ := ∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∑ γ ∈ F, eMod q ((r : ℤ) * phase q (coset q γ)) *
        ∫ β in (-K₀ / N)..(K₀ / N), (hatFunc (N / K₀ * β) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * β * val γ)
    (1 / 5 : ℝ) * c_S * (K₀ / N) *
        ((F.filter (fun γ ↦ |val γ| < N / (2 * K₀))).card : ℝ) ≤ fM.re := by
  intro eMod fM
  have happrox := majorArc_singularSeries_approx F Q₀ hQ₀ G₀ coset phase idx hG₀_card
    val N K₀ hN hK₀ E_coset hE hcoset
  have hre_diff :
      (singularSeriesTrunc Q₀ G₀ phase idx * (archimedeanWeight F val N K₀ : ℂ)).re - fM.re ≤
        ‖fM - singularSeriesTrunc Q₀ G₀ phase idx * (archimedeanWeight F val N K₀ : ℂ)‖ := by
    have h1 : (singularSeriesTrunc Q₀ G₀ phase idx * (archimedeanWeight F val N K₀ : ℂ)).re -
        fM.re =
        -(fM - singularSeriesTrunc Q₀ G₀ phase idx * (archimedeanWeight F val N K₀ : ℂ)).re := by
      simp [Complex.sub_re]
    rw [h1]
    exact (Complex.re_le_norm (-(fM -
      singularSeriesTrunc Q₀ G₀ phase idx * (archimedeanWeight F val N K₀ : ℂ)))).trans
        (by rw [norm_neg])
  have hre_prod :
      (singularSeriesTrunc Q₀ G₀ phase idx * (archimedeanWeight F val N K₀ : ℂ)).re =
        (singularSeriesTrunc Q₀ G₀ phase idx).re * archimedeanWeight F val N K₀ := by
    simp [Complex.mul_re]
  have hW_nonneg : 0 ≤ archimedeanWeight F val N K₀ :=
    archimedeanWeight_nonneg F val hN hK₀
  have hW_ge := archimedeanWeight_ge F val hN hK₀
  have h_half : (1 / 2 : ℝ) * c_S * archimedeanWeight F val N K₀ ≤ fM.re := by
    have hprod_ge : c_S * archimedeanWeight F val N K₀ ≤
        (singularSeriesTrunc Q₀ G₀ phase idx * (archimedeanWeight F val N K₀ : ℂ)).re := by
      rw [hre_prod]
      exact mul_le_mul_of_nonneg_right hS_re hW_nonneg
    linarith [happrox, hre_diff, herr, hprod_ge]
  have h_arch_scaled : (1 / 5 : ℝ) * c_S * (K₀ / N) *
      ((F.filter (fun γ ↦ |val γ| < N / (2 * K₀))).card : ℝ) ≤
      (1 / 2 : ℝ) * c_S * archimedeanWeight F val N K₀ := by
    calc (1 / 5 : ℝ) * c_S * (K₀ / N) *
          ((F.filter (fun γ ↦ |val γ| < N / (2 * K₀))).card : ℝ)
        = (1 / 2 : ℝ) * c_S * ((2 / 5 : ℝ) * (K₀ / N) *
            ((F.filter (fun γ ↦ |val γ| < N / (2 * K₀))).card : ℝ)) := by ring
      _ ≤ (1 / 2 : ℝ) * c_S * archimedeanWeight F val N K₀ := by
          gcongr
  exact h_arch_scaled.trans h_half

/-- **Theorem 6.2 (`thm:cMNtoMNU`, `Apoll19.tex:3539`)**:
Given a finite set $S$ of curvatures on which the major-arc contribution satisfies
$\mathcal{M}_N(n) \ge L > 0$ and the $\ell^1$ discrepancy satisfies
$\sum_{n \in S} |\mathcal{M}_N(n) - \mathcal{M}_N^U(n)| \le E$, the exceptional subset of
$n \in S$ where $\mathcal{M}_N^U(n) < \frac{1}{2} L$ has cardinality at most $2 E / L$. -/
theorem thm_6_2_exceptional_set (S : Finset ℕ) (M MNU : ℕ → ℝ) (L E : ℝ)
    (hL : 0 < L)
    (hM : ∀ n ∈ S, L ≤ M n)
    (hl1 : ∑ n ∈ S, |M n - MNU n| ≤ E) :
    ((S.filter (fun n ↦ MNU n < (1 / 2 : ℝ) * L)).card : ℝ) ≤ 2 * E / L := by
  let Sbad := S.filter (fun n ↦ MNU n < (1 / 2 : ℝ) * L)
  have hbad_ge : ∀ n ∈ Sbad, (1 / 2 : ℝ) * L ≤ |M n - MNU n| := by
    intro n hn
    have hmem := Finset.mem_filter.mp hn
    have hMn : L ≤ M n := hM n hmem.1
    have hMNUn : MNU n < (1 / 2 : ℝ) * L := hmem.2
    have hdiff : (1 / 2 : ℝ) * L ≤ M n - MNU n := by linarith
    exact hdiff.trans (le_abs_self _)
  have hsum_bad : (Sbad.card : ℝ) * ((1 / 2 : ℝ) * L) ≤ ∑ n ∈ Sbad, |M n - MNU n| := by
    calc (Sbad.card : ℝ) * ((1 / 2 : ℝ) * L)
        = ∑ _n ∈ Sbad, ((1 / 2 : ℝ) * L) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Sbad, |M n - MNU n| := Finset.sum_le_sum hbad_ge
  have hsum_sub : ∑ n ∈ Sbad, |M n - MNU n| ≤ ∑ n ∈ S, |M n - MNU n| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ ↦ abs_nonneg _)
  have hmain : (Sbad.card : ℝ) * ((1 / 2 : ℝ) * L) ≤ E :=
    hsum_bad.trans (hsum_sub.trans hl1)
  rw [le_div_iff₀ hL]
  linarith

private lemma sum_inv_sq_Icc_le (U X : ℕ) (hU : 1 ≤ U) :
    ∑ u ∈ Finset.Icc U X, ((1 : ℝ) / ((u : ℝ) ^ 2)) ≤ 2 / (U : ℝ) := by
  by_cases hUX : X < U
  · have h0 : Finset.Icc U X = ∅ := Finset.Icc_eq_empty (by omega)
    rw [h0, Finset.sum_empty]
    positivity
  · have hle : ∀ u ∈ Finset.Icc U X,
        (1 : ℝ) / ((u : ℝ) ^ 2) ≤ 2 * (1 / (u : ℝ) - 1 / ((u + 1 : ℕ) : ℝ)) := by
      intro u hu
      have hu1 : 1 ≤ u := le_trans hU (Finset.mem_Icc.mp hu).1
      have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu1
      have hu1_pos : (0 : ℝ) < ((u + 1 : ℕ) : ℝ) := by positivity
      have hcast : ((u + 1 : ℕ) : ℝ) = (u : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      rw [div_sub_div _ _ hu_pos.ne' (by linarith), one_mul, mul_one]
      have hnum : (u : ℝ) + 1 - (u : ℝ) = 1 := by ring
      rw [hnum, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have hu1R : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
      nlinarith
    have hsum1 := Finset.sum_le_sum hle
    rw [← Finset.mul_sum] at hsum1
    have htel : ∑ u ∈ Finset.Icc U X, (1 / (u : ℝ) - 1 / ((u + 1 : ℕ) : ℝ)) =
        1 / (U : ℝ) - 1 / ((X + 1 : ℕ) : ℝ) := by
      have hUX' : U ≤ X := Nat.le_of_not_lt hUX
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hUX'
      clear hUX hUX' hle hsum1
      induction k with
      | zero => simp
      | succ k ih =>
        have hIcc : Finset.Icc U (U + (k + 1)) =
            insert (U + (k + 1)) (Finset.Icc U (U + k)) := by
          ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : U + (k + 1) ∉ Finset.Icc U (U + k) := by
          simp only [Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert hnotmem, ih]
        push_cast
        ring
    rw [htel] at hsum1
    have hX1_pos : (0 : ℝ) < ((X + 1 : ℕ) : ℝ) := by positivity
    have hle2 : 2 * (1 / (U : ℝ) - 1 / ((X + 1 : ℕ) : ℝ)) ≤ 2 / (U : ℝ) := by
      have hpos : 0 < 1 / ((X + 1 : ℕ) : ℝ) := by positivity
      linarith [show (2 : ℝ) * (1 / (U : ℝ)) = 2 / (U : ℝ) by ring]
    exact hsum1.trans hle2

/-- **Section 6.2 Möbius Tail Divisor Count (`thm:cMNtoMNU`, `Apoll19.tex:3560`)**:
For $1 \le U$ and $X \ge 1$, the number of pairs $(x, y) \in [1, X]^2$ together with a
common divisor $u \ge U$ of $2x$ and $y$ satisfies
$$
\sum_{y=1}^X \sum_{\substack{u \mid y \\ u \ge U}} \sum_{\substack{x=1 \\ u \mid 2x}}^X 1 \le
  \frac{4 X^2}{U}.
$$ -/
theorem mobiusTail_divisor_count (U X : ℕ) (hU : 1 ≤ U) :
    ∑ y ∈ Finset.Icc 1 X,
      ∑ u ∈ (Finset.Icc U X).filter (fun u ↦ u ∣ y),
        (((Finset.Icc 1 X).filter (fun x ↦ u ∣ 2 * x)).card : ℝ) ≤
      4 * (X : ℝ) ^ 2 / (U : ℝ) := by
  have hswap :
      ∑ y ∈ Finset.Icc 1 X,
        ∑ u ∈ (Finset.Icc U X).filter (fun u ↦ u ∣ y),
          (((Finset.Icc 1 X).filter (fun x ↦ u ∣ 2 * x)).card : ℝ) =
      ∑ u ∈ Finset.Icc U X,
        (((Finset.Icc 1 X).filter (fun y ↦ u ∣ y)).card : ℝ) *
          (((Finset.Icc 1 X).filter (fun x ↦ u ∣ 2 * x)).card : ℝ) := by
    have h1 : ∀ y ∈ Finset.Icc 1 X,
        ∑ u ∈ (Finset.Icc U X).filter (fun u ↦ u ∣ y),
          (((Finset.Icc 1 X).filter (fun x ↦ u ∣ 2 * x)).card : ℝ) =
        ∑ u ∈ Finset.Icc U X,
          (if u ∣ y then (((Finset.Icc 1 X).filter (fun x ↦ u ∣ 2 * x)).card : ℝ) else 0) := by
      intro y _
      rw [Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  have hy_bnd : ∀ u ∈ Finset.Icc U X,
      (((Finset.Icc 1 X).filter (fun y ↦ u ∣ y)).card : ℝ) ≤ (X : ℝ) / (u : ℝ) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le (by omega) (Finset.mem_Icc.mp hu).1
    have hsub : (Finset.Icc 1 X).filter (fun y ↦ u ∣ y) ⊆
        (Finset.Icc 1 (X / u)).image (fun k ↦ u * k) := by
      intro y hy
      rw [Finset.mem_filter, Finset.mem_Icc] at hy
      rcases hy.2 with ⟨k, rfl⟩
      rw [Finset.mem_image]
      refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra hk0
        have : k = 0 := by omega
        subst this; simp at hy
      · exact (Nat.le_div_iff_mul_le hu_pos).mpr (by linarith [hy.1.2])
    have hcard : ((Finset.Icc 1 X).filter (fun y ↦ u ∣ y)).card ≤ X / u := by
      calc ((Finset.Icc 1 X).filter (fun y ↦ u ∣ y)).card
          ≤ ((Finset.Icc 1 (X / u)).image (fun k ↦ u * k)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (X / u)).card := Finset.card_image_le
        _ = X / u := by simp
    have hu_posR : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu_pos
    calc (((Finset.Icc 1 X).filter (fun y ↦ u ∣ y)).card : ℝ)
        ≤ ((X / u : ℕ) : ℝ) := Nat.cast_le.mpr hcard
      _ ≤ (X : ℝ) / (u : ℝ) := by
          rw [le_div_iff₀ hu_posR]
          exact_mod_cast Nat.div_mul_le_self X u
  have hx_bnd : ∀ u ∈ Finset.Icc U X,
      (((Finset.Icc 1 X).filter (fun x ↦ u ∣ 2 * x)).card : ℝ) ≤ 2 * (X : ℝ) / (u : ℝ) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le (by omega) (Finset.mem_Icc.mp hu).1
    let u' := u / Nat.gcd u 2
    have hgcd_pos : 0 < Nat.gcd u 2 := Nat.gcd_pos_of_pos_right u (by decide)
    have hu'_pos : 0 < u' := Nat.div_pos (Nat.gcd_le_left 2 hu_pos) hgcd_pos
    have hcop_u : Nat.Coprime u' (2 / Nat.gcd u 2) := Nat.coprime_div_gcd_div_gcd hgcd_pos
    have hsub : (Finset.Icc 1 X).filter (fun x ↦ u ∣ 2 * x) ⊆
        (Finset.Icc 1 (X / u')).image (fun k ↦ u' * k) := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_Icc] at hx
      have hdvd_u' : u' ∣ x := by
        have hmul : Nat.gcd u 2 * u' ∣ Nat.gcd u 2 * ((2 / Nat.gcd u 2) * x) := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left u 2),
            ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right u 2)]
          exact hx.2
        have h1 : u' ∣ (2 / Nat.gcd u 2) * x :=
          Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_left _ hu_pos) hmul
        exact hcop_u.dvd_of_dvd_mul_left h1
      rcases hdvd_u' with ⟨k, rfl⟩
      rw [Finset.mem_image]
      refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra hk0
        have : k = 0 := by omega
        subst this; simp at hx
      · exact (Nat.le_div_iff_mul_le hu'_pos).mpr (by linarith [hx.1.2])
    have hcard : ((Finset.Icc 1 X).filter (fun x ↦ u ∣ 2 * x)).card ≤ X / u' := by
      calc ((Finset.Icc 1 X).filter (fun x ↦ u ∣ 2 * x)).card
          ≤ ((Finset.Icc 1 (X / u')).image (fun k ↦ u' * k)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (X / u')).card := Finset.card_image_le
        _ = X / u' := by simp
    have hu'_posR : (0 : ℝ) < (u' : ℝ) := Nat.cast_pos.mpr hu'_pos
    have hu_le_2u' : (u : ℝ) ≤ 2 * (u' : ℝ) := by
      have hg_le : Nat.gcd u 2 ≤ 2 := Nat.gcd_le_right u (by decide)
      have hmul : u = Nat.gcd u 2 * u' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left u 2)).symm
      have hmulR : (u : ℝ) = (Nat.gcd u 2 : ℝ) * (u' : ℝ) := by exact_mod_cast hmul
      rw [hmulR]
      have hg_leR : (Nat.gcd u 2 : ℝ) ≤ 2 := by exact_mod_cast hg_le
      nlinarith
    have hu_posR : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu_pos
    calc (((Finset.Icc 1 X).filter (fun x ↦ u ∣ 2 * x)).card : ℝ)
        ≤ ((X / u' : ℕ) : ℝ) := Nat.cast_le.mpr hcard
      _ ≤ (X : ℝ) / (u' : ℝ) := by
          rw [le_div_iff₀ hu'_posR]
          exact_mod_cast Nat.div_mul_le_self X u'
      _ ≤ 2 * (X : ℝ) / (u : ℝ) := by
          rw [div_le_div_iff₀ hu'_posR hu_posR]
          nlinarith
  have hterm : ∀ u ∈ Finset.Icc U X,
      (((Finset.Icc 1 X).filter (fun y ↦ u ∣ y)).card : ℝ) *
        (((Finset.Icc 1 X).filter (fun x ↦ u ∣ 2 * x)).card : ℝ) ≤
      2 * (X : ℝ) ^ 2 * (1 / ((u : ℝ) ^ 2)) := by
    intro u hu
    have h1 := hy_bnd u hu
    have h2 := hx_bnd u hu
    have hmul := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
    linarith [show ((X : ℝ) / (u : ℝ)) * (2 * (X : ℝ) / (u : ℝ)) =
      2 * (X : ℝ) ^ 2 * (1 / ((u : ℝ) ^ 2)) by ring]
  calc ∑ u ∈ Finset.Icc U X,
        (((Finset.Icc 1 X).filter (fun y ↦ u ∣ y)).card : ℝ) *
          (((Finset.Icc 1 X).filter (fun x ↦ u ∣ 2 * x)).card : ℝ)
      ≤ ∑ u ∈ Finset.Icc U X, 2 * (X : ℝ) ^ 2 * (1 / ((u : ℝ) ^ 2)) :=
        Finset.sum_le_sum hterm
    _ = 2 * (X : ℝ) ^ 2 * ∑ u ∈ Finset.Icc U X, (1 / ((u : ℝ) ^ 2)) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * (X : ℝ) ^ 2 * (2 / (U : ℝ)) := by
        gcongr
        exact sum_inv_sq_Icc_le U X hU
    _ = 4 * (X : ℝ) ^ 2 / (U : ℝ) := by ring

/-- **Section 6.2 & 3.2 Möbius Tail $\ell^1$ Bound (`thm:cMNtoMNU`, `eq:cRfuIs`)**:
Summing `mobiusTail_divisor_count` over $n \in S$ whenever each $(y, u, x)$ triple
with $u \ge U$, $u \mid y$, $u \mid 2x$ contributes $\ell^1$-mass at most $B$ yields
$$
\sum_{n \in S} |\mathrm{diff}(n)| \le \frac{4 B X^2}{U}.
$$ -/
theorem mobiusTail_l1_bound (S : Finset ℕ) (U X : ℕ) (hU : 1 ≤ U)
    (diff : ℕ → ℝ) (contrib : ℕ → ℕ → ℕ → ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hdecomp : ∀ n ∈ S, |diff n| ≤
      ∑ y ∈ Finset.Icc 1 X,
        ∑ u ∈ (Finset.Icc U X).filter (fun u ↦ u ∣ y),
          ∑ x ∈ (Finset.Icc 1 X).filter (fun x ↦ u ∣ 2 * x), |contrib y u x n|)
    (hper : ∀ y ∈ Finset.Icc 1 X, ∀ u ∈ (Finset.Icc U X).filter (fun u ↦ u ∣ y),
      ∀ x ∈ (Finset.Icc 1 X).filter (fun x ↦ u ∣ 2 * x),
        ∑ n ∈ S, |contrib y u x n| ≤ B) :
    ∑ n ∈ S, |diff n| ≤ 4 * B * (X : ℝ) ^ 2 / (U : ℝ) := by
  have hswap :
      ∑ n ∈ S, ∑ y ∈ Finset.Icc 1 X,
        ∑ u ∈ (Finset.Icc U X).filter (fun u ↦ u ∣ y),
          ∑ x ∈ (Finset.Icc 1 X).filter (fun x ↦ u ∣ 2 * x), |contrib y u x n| =
      ∑ y ∈ Finset.Icc 1 X,
        ∑ u ∈ (Finset.Icc U X).filter (fun u ↦ u ∣ y),
          ∑ x ∈ (Finset.Icc 1 X).filter (fun x ↦ u ∣ 2 * x),
            ∑ n ∈ S, |contrib y u x n| := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
  have h1 : ∑ n ∈ S, |diff n| ≤
      ∑ y ∈ Finset.Icc 1 X,
        ∑ u ∈ (Finset.Icc U X).filter (fun u ↦ u ∣ y),
          ∑ x ∈ (Finset.Icc 1 X).filter (fun x ↦ u ∣ 2 * x),
            ∑ n ∈ S, |contrib y u x n| :=
    (Finset.sum_le_sum hdecomp).trans_eq hswap
  have h2 :
      ∑ y ∈ Finset.Icc 1 X,
        ∑ u ∈ (Finset.Icc U X).filter (fun u ↦ u ∣ y),
          ∑ x ∈ (Finset.Icc 1 X).filter (fun x ↦ u ∣ 2 * x),
            ∑ n ∈ S, |contrib y u x n| ≤
      ∑ y ∈ Finset.Icc 1 X,
        ∑ u ∈ (Finset.Icc U X).filter (fun u ↦ u ∣ y),
          ∑ _x ∈ (Finset.Icc 1 X).filter (fun x ↦ u ∣ 2 * x), B := by
    refine Finset.sum_le_sum fun y hy ↦ ?_
    refine Finset.sum_le_sum fun u hu ↦ ?_
    exact Finset.sum_le_sum fun x hx ↦ hper y hy u hu x hx
  have h3 :
      ∑ y ∈ Finset.Icc 1 X,
        ∑ u ∈ (Finset.Icc U X).filter (fun u ↦ u ∣ y),
          ∑ _x ∈ (Finset.Icc 1 X).filter (fun x ↦ u ∣ 2 * x), B =
      B * ∑ y ∈ Finset.Icc 1 X,
        ∑ u ∈ (Finset.Icc U X).filter (fun u ↦ u ∣ y),
          (((Finset.Icc 1 X).filter (fun x ↦ u ∣ 2 * x)).card : ℝ) := by
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
    ring
  have hcnt := mobiusTail_divisor_count U X hU
  calc ∑ n ∈ S, |diff n|
      ≤ B * ∑ y ∈ Finset.Icc 1 X,
          ∑ u ∈ (Finset.Icc U X).filter (fun u ↦ u ∣ y),
            (((Finset.Icc 1 X).filter (fun x ↦ u ∣ 2 * x)).card : ℝ) :=
        h1.trans (h2.trans_eq h3)
    _ ≤ B * (4 * (X : ℝ) ^ 2 / (U : ℝ)) := by gcongr
    _ = 4 * B * (X : ℝ) ^ 2 / (U : ℝ) := by ring

/-- Congruence invariance of the Ramanujan sum: if $a \equiv b \pmod q$ ($q \ge 1$), then
$c_q(a) = c_q(b)$. -/
theorem ramanujanSum_modEq {q : ℕ} (hq : 1 ≤ q) {a b : ℤ} (h : a ≡ b [ZMOD q]) :
    ramanujanSum q a = ramanujanSum q b := by
  unfold ramanujanSum
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hdvd : (q : ℤ) ∣ a - b := Int.modEq_iff_dvd.mp h.symm
  rcases hdvd with ⟨k, hk⟩
  have ha : a = b + (q : ℤ) * k := by linarith
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : 2 * ↑Real.pi * Complex.I * (((r : ℤ) * a : ℤ) : ℝ) / (q : ℝ) =
      2 * ↑Real.pi * Complex.I * (((r : ℤ) * b : ℤ) : ℝ) / (q : ℝ) +
        (((r : ℤ) * k : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    rw [ha]
    push_cast
    field_simp [hqC]
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **CRT Multiplicativity of Local Modular Densities**:
If $\gcd(q_1, q_2) = 1$ and $G_0(q_1 q_2) \simeq G_0(q_1) \times G_0(q_2)$ via a bijection $e$
preserving the phase modulo $q_1$ and $q_2$, then
$$
\delta_{G_0}(q_1 q_2) = \delta_{G_0}(q_1) \cdot \delta_{G_0}(q_2).
$$ -/
theorem localModularDensity_mul_coprime {Γ₀ : ℕ → Type*}
    (G₀ : ∀ q, Finset (Γ₀ q)) (phase : ∀ q, Γ₀ q → ℤ)
    {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hcop : Nat.Coprime q₁ q₂)
    (e : Γ₀ (q₁ * q₂) ≃ Γ₀ q₁ × Γ₀ q₂)
    (he_mem : ∀ g, g ∈ G₀ (q₁ * q₂) ↔ (e g).1 ∈ G₀ q₁ ∧ (e g).2 ∈ G₀ q₂)
    (hphase₁ : ∀ g ∈ G₀ (q₁ * q₂), phase (q₁ * q₂) g ≡ phase q₁ (e g).1 [ZMOD q₁])
    (hphase₂ : ∀ g ∈ G₀ (q₁ * q₂), phase (q₁ * q₂) g ≡ phase q₂ (e g).2 [ZMOD q₂]) :
    ((1 / ((G₀ (q₁ * q₂)).card : ℂ)) *
        ∑ g ∈ G₀ (q₁ * q₂), ramanujanSum (q₁ * q₂) (phase (q₁ * q₂) g)) =
      ((1 / ((G₀ q₁).card : ℂ)) * ∑ g₁ ∈ G₀ q₁, ramanujanSum q₁ (phase q₁ g₁)) *
        ((1 / ((G₀ q₂).card : ℂ)) * ∑ g₂ ∈ G₀ q₂, ramanujanSum q₂ (phase q₂ g₂)) := by
  have hcard : (G₀ (q₁ * q₂)).card = (G₀ q₁).card * (G₀ q₂).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun g _ ↦ e g) ?_ ?_ ?_
    · intro g hg
      exact Finset.mem_product.mpr ((he_mem g).mp hg)
    · intro g₁ _ g₂ _ h
      exact e.injective h
    · intro p hp
      refine ⟨e.symm p, (he_mem (e.symm p)).mpr ?_, e.apply_symm_apply p⟩
      simpa using Finset.mem_product.mp hp
  have hsum :
      ∑ g ∈ G₀ (q₁ * q₂), ramanujanSum (q₁ * q₂) (phase (q₁ * q₂) g) =
        (∑ g₁ ∈ G₀ q₁, ramanujanSum q₁ (phase q₁ g₁)) *
          (∑ g₂ ∈ G₀ q₂, ramanujanSum q₂ (phase q₂ g₂)) := by
    calc ∑ g ∈ G₀ (q₁ * q₂), ramanujanSum (q₁ * q₂) (phase (q₁ * q₂) g)
        = ∑ g ∈ G₀ (q₁ * q₂),
            ramanujanSum q₁ (phase q₁ (e g).1) * ramanujanSum q₂ (phase q₂ (e g).2) := by
          refine Finset.sum_congr rfl fun g hg ↦ ?_
          rw [ramanujanSum_mul_coprime hq₁ hq₂ hcop,
            ramanujanSum_modEq hq₁ (hphase₁ g hg), ramanujanSum_modEq hq₂ (hphase₂ g hg)]
      _ = ∑ p ∈ G₀ q₁ ×ˢ G₀ q₂,
            ramanujanSum q₁ (phase q₁ p.1) * ramanujanSum q₂ (phase q₂ p.2) := by
          refine Finset.sum_bij (fun g _ ↦ e g) ?_ ?_ ?_ ?_
          · intro g hg; exact Finset.mem_product.mpr ((he_mem g).mp hg)
          · intro g₁ _ g₂ _ h; exact e.injective h
          · intro p hp
            refine ⟨e.symm p, (he_mem (e.symm p)).mpr ?_, e.apply_symm_apply p⟩
            simpa using Finset.mem_product.mp hp
          · intro _ _; rfl
      _ = (∑ g₁ ∈ G₀ q₁, ramanujanSum q₁ (phase q₁ g₁)) *
            (∑ g₂ ∈ G₀ q₂, ramanujanSum q₂ (phase q₂ g₂)) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
          dsimp only
          exact (Finset.mul_sum _ _ _).symm
  rw [hcard, hsum]
  push_cast
  ring

/-- **Squarefree Euler Product Identity for Multiplicative Densities**:
For any multiplicative function $\delta$ ($\delta(1) = 1$,
$\delta(q_1 q_2) = \delta(q_1)\delta(q_2)$ for $\gcd(q_1, q_2) = 1$)
and any finite set $P$ of primes,
$$
\prod_{p \in P} (1 + \delta(p)) = \sum_{S \subseteq P} \delta\!\left(\prod_{p \in S} p\right).
$$ -/
theorem squarefree_euler_product (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (dens : ℕ → ℂ) (h1 : dens 1 = 1)
    (hmul : ∀ q₁ q₂ : ℕ, Nat.Coprime q₁ q₂ → dens (q₁ * q₂) = dens q₁ * dens q₂) :
    ∏ p ∈ P, (1 + dens p) = ∑ S ∈ P.powerset, dens (∏ p ∈ S, p) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [h1]
  | @insert a P ha ih =>
    have ha_prime : Nat.Prime a := hP a (Finset.mem_insert_self a P)
    have hP' : ∀ p ∈ P, Nat.Prime p := fun p hp ↦ hP p (Finset.mem_insert_of_mem hp)
    have ih' := ih hP'
    rw [Finset.prod_insert ha, ih', Finset.powerset_insert, Finset.sum_union]
    · have himg :
          ∑ S ∈ P.powerset.image (insert a), dens (∏ p ∈ S, p) =
            dens a * ∑ S ∈ P.powerset, dens (∏ p ∈ S, p) := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
          rw [Finset.prod_insert haS]
          have hcop : Nat.Coprime a (∏ p ∈ S, p) := by
            refine Nat.Coprime.prod_right fun p hp ↦ ?_
            have hp_mem : p ∈ P := Finset.mem_powerset.mp hS hp
            have hne : a ≠ p := fun heq ↦ ha (heq ▸ hp_mem)
            exact (ha_prime.coprime_iff_not_dvd).2 fun hdvd ↦
              hne ((Nat.prime_dvd_prime_iff_eq ha_prime (hP' p hp_mem)).mp hdvd)
          exact hmul a (∏ p ∈ S, p) hcop
        · intro S₁ hS₁ S₂ hS₂ heq
          have ha1 : a ∉ S₁ := fun h ↦ ha (Finset.mem_powerset.mp hS₁ h)
          have ha2 : a ∉ S₂ := fun h ↦ ha (Finset.mem_powerset.mp hS₂ h)
          have := congrArg (fun T ↦ T.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [himg]
      ring
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      rw [Finset.mem_image] at hS2
      rcases hS2 with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma prod_le_one_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  calc ∏ i ∈ s, f i ≤ ∏ _i ∈ s, (1 : ℝ) := prod_le_prod_real s f (fun _ ↦ 1) h0 h1
    _ = 1 := Finset.prod_const_one

/-- Exact telescoping product $\prod_{n=2}^{M} (1 - 1/n^2) = (M + 1) / (2 M)$ for $M \ge 2$. -/
theorem prod_one_sub_inv_sq_Ico (M : ℕ) (hM : 2 ≤ M) :
    ∏ n ∈ Finset.Ico 2 (M + 1), (1 - 1 / ((n : ℝ) ^ 2)) =
      ((M : ℝ) + 1) / (2 * (M : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  clear hM
  induction k with
  | zero =>
    have hIco : Finset.Ico 2 (2 + 1) = {2} := by decide
    rw [hIco, Finset.prod_singleton]
    norm_num
  | succ k ih =>
    have hIco : Finset.Ico 2 (2 + (k + 1) + 1) =
        insert (2 + (k + 1)) (Finset.Ico 2 (2 + k + 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : 2 + (k + 1) ∉ Finset.Ico 2 (2 + k + 1) := by
      simp only [Finset.mem_Ico]; omega
    rw [hIco, Finset.prod_insert hnotmem, ih]
    have hk_pos : (0 : ℝ) < (2 + k : ℕ) := by positivity
    have hk1_pos : (0 : ℝ) < (2 + (k + 1) : ℕ) := by positivity
    push_cast
    field_simp [hk_pos.ne', hk1_pos.ne']
    ring

/-- For any finite set $P$ of integers $\ge 2$, $\frac{1}{2} < \prod_{p \in P} (1 - 1/p^2)$. -/
theorem prod_one_sub_inv_sq_ge_half (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    (1 / 2 : ℝ) < ∏ p ∈ P, (1 - 1 / ((p : ℝ) ^ 2)) := by
  let M : ℕ := max 2 (P.sup id)
  have hM2 : 2 ≤ M := le_max_left 2 _
  have hsub : P ⊆ Finset.Ico 2 (M + 1) := by
    intro p hp
    rw [Finset.mem_Ico]
    refine ⟨hP p hp, ?_⟩
    have hle : p ≤ P.sup id := Finset.le_sup (f := id) hp
    omega
  have hle_prod : ∏ n ∈ Finset.Ico 2 (M + 1), (1 - 1 / ((n : ℝ) ^ 2)) ≤
      ∏ p ∈ P, (1 - 1 / ((p : ℝ) ^ 2)) := by
    rw [← Finset.prod_sdiff hsub]
    have hrest_le1 : ∏ x ∈ Finset.Ico 2 (M + 1) \ P, (1 - 1 / ((x : ℝ) ^ 2)) ≤ 1 := by
      refine prod_le_one_real _ _ (fun x hx ↦ ?_) (fun x _ ↦ ?_)
      · have hx2 : 2 ≤ x := (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hx).1).1
        have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
        have hsq : (4 : ℝ) ≤ (x : ℝ) ^ 2 := by nlinarith
        have : 1 / (x : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
      · have : 0 ≤ 1 / (x : ℝ) ^ 2 := by positivity
        linarith
    have hP_nonneg : 0 ≤ ∏ p ∈ P, (1 - 1 / ((p : ℝ) ^ 2)) := by
      refine Finset.prod_nonneg fun p hp ↦ ?_
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hP p hp
      have hsq : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      have hinv : 1 / (p : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    calc (∏ x ∈ Finset.Ico 2 (M + 1) \ P, (1 - 1 / ((x : ℝ) ^ 2))) *
            ∏ p ∈ P, (1 - 1 / ((p : ℝ) ^ 2))
        ≤ 1 * ∏ p ∈ P, (1 - 1 / ((p : ℝ) ^ 2)) := by gcongr
      _ = ∏ p ∈ P, (1 - 1 / ((p : ℝ) ^ 2)) := one_mul _
  have hM_gt : (1 / 2 : ℝ) < ((M : ℝ) + 1) / (2 * (M : ℝ)) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  rw [← prod_one_sub_inv_sq_Ico M hM2] at hM_gt
  exact hM_gt.trans_le hle_prod

/-- **Section 6.1 Euler Product Lower Bound (`thm:cMNis`, `Apoll19.tex:3465-3495`)**:
Given a finite set $P$ of primes ($p \ge 2$), a finite exceptional set $P_0$ of small primes
with local factors $f(p) \ge c_0$ ($0 < c_0 \le 1$), and a finite set $D$ of primes where
$f(p) \ge 1 - 1/p$ for $p \in D$ and $f(p) \ge 1 - 1/p^2$ for $p \notin D \cup P_0$,
$$
\frac{1}{2} c_0^{|P_0|} \prod_{p \in D} \left(1 - \frac{1}{p}\right) \le
  \prod_{p \in P} f(p).
$$ -/
theorem singularSeries_euler_lower (P P₀ D : Finset ℕ) (f : ℕ → ℝ) (c₀ : ℝ)
    (hP : ∀ p ∈ P, 2 ≤ p) (hD : ∀ p ∈ D, 2 ≤ p)
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (hsmall : ∀ p ∈ P ∩ P₀, c₀ ≤ f p)
    (hdiv : ∀ p ∈ P \ P₀, p ∈ D → 1 - 1 / (p : ℝ) ≤ f p)
    (hgood : ∀ p ∈ P \ P₀, p ∉ D → 1 - 1 / ((p : ℝ) ^ 2) ≤ f p) :
    (1 / 2 : ℝ) * c₀ ^ P₀.card * ∏ p ∈ D, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ P, f p := by
  classical
  have hsplit : P = (P ∩ P₀) ∪ (P \ P₀) := by
    ext p; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint (P ∩ P₀) (P \ P₀) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    exact (Finset.mem_sdiff.mp hp2).2 (Finset.mem_inter.mp hp1).2
  have hsmall_prod : c₀ ^ P₀.card ≤ ∏ p ∈ P ∩ P₀, f p := by
    have h1 : c₀ ^ (P ∩ P₀).card ≤ ∏ p ∈ P ∩ P₀, f p := by
      calc c₀ ^ (P ∩ P₀).card
          = ∏ _p ∈ P ∩ P₀, c₀ := (Finset.prod_const _).symm
        _ ≤ ∏ p ∈ P ∩ P₀, f p := prod_le_prod_real _ _ _ (fun _ _ ↦ hc₀_pos.le) hsmall
    have h2 : c₀ ^ P₀.card ≤ c₀ ^ (P ∩ P₀).card :=
      pow_le_pow_of_le_one hc₀_pos.le hc₀_le (Finset.card_le_card Finset.inter_subset_right)
    exact h2.trans h1
  let Q₁ := (P \ P₀).filter (· ∈ D)
  let Q₂ := (P \ P₀).filter (· ∉ D)
  have hQ_split : P \ P₀ = Q₁ ∪ Q₂ := (Finset.filter_union_filter_not_eq (· ∈ D) (P \ P₀)).symm
  have hQ_disj : Disjoint Q₁ Q₂ := Finset.disjoint_filter_filter_not _ _ _
  have hD_nn_elt : ∀ p ∈ D, 0 ≤ 1 - 1 / (p : ℝ) := by
    intro p hp
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hD p hp
    have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hQ₁_prod : ∏ p ∈ D, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ Q₁, f p := by
    have hsub : Q₁ ⊆ D := fun p hp ↦ (Finset.mem_filter.mp hp).2
    have hprod_sub : ∏ p ∈ D, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ Q₁, (1 - 1 / (p : ℝ)) := by
      rw [← Finset.prod_sdiff hsub]
      have hrest : ∏ p ∈ D \ Q₁, (1 - 1 / (p : ℝ)) ≤ 1 := by
        refine prod_le_one_real _ _ (fun p hp ↦ hD_nn_elt p (Finset.mem_sdiff.mp hp).1)
          (fun p _ ↦ ?_)
        have : 0 ≤ 1 / (p : ℝ) := by positivity
        linarith
      have hQ₁_nn : 0 ≤ ∏ p ∈ Q₁, (1 - 1 / (p : ℝ)) :=
        Finset.prod_nonneg fun p hp ↦ hD_nn_elt p (hsub hp)
      calc (∏ p ∈ D \ Q₁, (1 - 1 / (p : ℝ))) * ∏ p ∈ Q₁, (1 - 1 / (p : ℝ))
          ≤ 1 * ∏ p ∈ Q₁, (1 - 1 / (p : ℝ)) := by gcongr
        _ = ∏ p ∈ Q₁, (1 - 1 / (p : ℝ)) := one_mul _
    have hQ₁_le : ∏ p ∈ Q₁, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ Q₁, f p :=
      prod_le_prod_real _ _ _ (fun p hp ↦ hD_nn_elt p (hsub hp))
        (fun p hp ↦ hdiv p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
    exact hprod_sub.trans hQ₁_le
  have hQ₂_prod : (1 / 2 : ℝ) ≤ ∏ p ∈ Q₂, f p := by
    have hQ₂_P : ∀ p ∈ Q₂, 2 ≤ p := fun p hp ↦
      hP p (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
    have hhalf := (prod_one_sub_inv_sq_ge_half Q₂ hQ₂_P).le
    have hle : ∏ p ∈ Q₂, (1 - 1 / ((p : ℝ) ^ 2)) ≤ ∏ p ∈ Q₂, f p := by
      refine prod_le_prod_real _ _ _ (fun p hp ↦ ?_)
        (fun p hp ↦ hgood p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hQ₂_P p hp
      have hsq : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      have : 1 / (p : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    exact hhalf.trans hle
  have hD_nn : 0 ≤ ∏ p ∈ D, (1 - 1 / (p : ℝ)) :=
    Finset.prod_nonneg fun p hp ↦ hD_nn_elt p hp
  have hsmall_nn : 0 ≤ ∏ p ∈ P ∩ P₀, f p :=
    (by positivity : 0 ≤ c₀ ^ P₀.card).trans hsmall_prod
  have hQ₁_nn : 0 ≤ ∏ p ∈ Q₁, f p := hD_nn.trans hQ₁_prod
  have hP_eq : ∏ p ∈ P, f p = (∏ p ∈ P ∩ P₀, f p) * ((∏ p ∈ Q₁, f p) * ∏ p ∈ Q₂, f p) := by
    conv_lhs => rw [hsplit]
    rw [Finset.prod_union hdisj, hQ_split, Finset.prod_union hQ_disj]
  rw [hP_eq]
  have h12 : c₀ ^ P₀.card * (1 / 2 : ℝ) ≤ (∏ p ∈ P ∩ P₀, f p) * ∏ p ∈ Q₂, f p :=
    mul_le_mul hsmall_prod hQ₂_prod (by norm_num) hsmall_nn
  have h123 : (c₀ ^ P₀.card * (1 / 2 : ℝ)) * ∏ p ∈ D, (1 - 1 / (p : ℝ)) ≤
      ((∏ p ∈ P ∩ P₀, f p) * ∏ p ∈ Q₂, f p) * ∏ p ∈ Q₁, f p :=
    mul_le_mul h12 hQ₁_prod hD_nn (mul_nonneg hsmall_nn (le_trans (by norm_num) hQ₂_prod))
  linarith [h123, show (1 / 2 : ℝ) * c₀ ^ P₀.card * ∏ p ∈ D, (1 - 1 / (p : ℝ)) =
      (c₀ ^ P₀.card * (1 / 2 : ℝ)) * ∏ p ∈ D, (1 - 1 / (p : ℝ)) by ring,
    show (∏ p ∈ P ∩ P₀, f p) * ((∏ p ∈ Q₁, f p) * ∏ p ∈ Q₂, f p) =
      ((∏ p ∈ P ∩ P₀, f p) * ∏ p ∈ Q₂, f p) * ∏ p ∈ Q₁, f p by ring]

/-- **Divisor-Prime Euler Factor Lower Bound (`thm:cMNis`)**:
For any $\varepsilon > 0$, there exists $c(\varepsilon) > 0$ such that for every $n \ge 1$,
$$
c(\varepsilon) \cdot n^{-\varepsilon} \le
  \prod_{p \in n.\mathrm{primeFactors}} \left(1 - \frac{1}{p}\right).
$$ -/
theorem prod_one_sub_inv_ge_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-ε) ≤ ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
  let M : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / ε))
  refine ⟨(1 / 2 : ℝ) ^ M, by positivity, fun n hn ↦ ?_⟩
  let S₁ := n.primeFactors.filter (fun p ↦ p < M)
  let S₂ := n.primeFactors.filter (fun p ↦ ¬ p < M)
  have hsplit : n.primeFactors = S₁ ∪ S₂ :=
    (Finset.filter_union_filter_not_eq (fun p ↦ p < M) n.primeFactors).symm
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter_filter_not _ _ _
  have hS₁_sub : S₁ ⊆ Finset.range M := fun p hp ↦
    Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  have hS₁_card : S₁.card ≤ M := by
    calc S₁.card ≤ (Finset.range M).card := Finset.card_le_card hS₁_sub
      _ = M := Finset.card_range M
  have hp_ge2 : ∀ p ∈ n.primeFactors, 2 ≤ p := fun p hp ↦
    (Nat.prime_of_mem_primeFactors hp).two_le
  have hp_half : ∀ p ∈ n.primeFactors, (1 / 2 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge2 p hp
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hS₁_prod : (1 / 2 : ℝ) ^ M ≤ ∏ p ∈ S₁, (1 - 1 / (p : ℝ)) := by
    have h1 : (1 / 2 : ℝ) ^ S₁.card ≤ ∏ p ∈ S₁, (1 - 1 / (p : ℝ)) := by
      calc (1 / 2 : ℝ) ^ S₁.card
          = ∏ _p ∈ S₁, (1 / 2 : ℝ) := (Finset.prod_const _).symm
        _ ≤ ∏ p ∈ S₁, (1 - 1 / (p : ℝ)) := prod_le_prod_real _ _ _ (fun _ _ ↦ by norm_num)
            (fun p hp ↦ hp_half p (Finset.mem_filter.mp hp).1)
    have h2 : (1 / 2 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ S₁.card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hS₁_card
    exact h2.trans h1
  have hS₂_prod : (∏ p ∈ S₂, (p : ℝ)) ^ (-ε) ≤ ∏ p ∈ S₂, (1 - 1 / (p : ℝ)) := by
    have hpow_prod : (∏ p ∈ S₂, (p : ℝ)) ^ (-ε) = ∏ p ∈ S₂, (p : ℝ) ^ (-ε) := by
      clear hsplit hdisj hS₁_sub hS₁_card hS₁_prod
      induction S₂ using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _), ih]
    rw [hpow_prod]
    refine prod_le_prod_real _ _ _ (fun p _ ↦ by positivity) fun p hp ↦ ?_
    have hp_mem := Finset.mem_filter.mp hp
    have hp_geM : (M : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.le_of_not_lt hp_mem.2
    have h2_le_pε : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) := (Nat.le_ceil _).trans hp_geM
    have h2_le_peps : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) h2_le_pε hε.le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp_mem.1).pos
    have hpeps_inv : (p : ℝ) ^ (-ε) ≤ 1 / 2 := by
      rw [Real.rpow_neg hp_pos.le, one_div]
      exact inv_anti₀ (by norm_num) h2_le_peps
    exact hpeps_inv.trans (hp_half p hp_mem.1)
  have hprod_S₂_le_n : (∏ p ∈ S₂, (p : ℝ)) ≤ (n : ℝ) := by
    have hsub_pf : S₂ ⊆ n.primeFactors := Finset.filter_subset _ _
    have hnat_dvd : (∏ p ∈ S₂, p) ∣ n :=
      Finset.prod_primes_dvd _ (fun p hp ↦ (Nat.prime_of_mem_primeFactors (hsub_pf hp)).prime)
        (fun p hp ↦ Nat.dvd_of_mem_primeFactors (hsub_pf hp))
    have hnat_le : ∏ p ∈ S₂, p ≤ n := Nat.le_of_dvd hn hnat_dvd
    simpa using (Nat.cast_le (α := ℝ).mpr hnat_le)
  have hprod_S₂_pos : 0 < ∏ p ∈ S₂, (p : ℝ) := by
    refine Finset.prod_pos fun p hp ↦ ?_
    exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hn_rpow : (n : ℝ) ^ (-ε) ≤ (∏ p ∈ S₂, (p : ℝ)) ^ (-ε) := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg hprod_S₂_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hprod_S₂_pos _)
      (Real.rpow_le_rpow hprod_S₂_pos.le hprod_S₂_le_n hε.le)
  have h_eq : ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) =
      (∏ p ∈ S₁, (1 - 1 / (p : ℝ))) * ∏ p ∈ S₂, (1 - 1 / (p : ℝ)) := by
    conv_lhs => rw [hsplit]
    exact Finset.prod_union hdisj
  rw [h_eq]
  have h2 : (1 / 2 : ℝ) ^ M * (n : ℝ) ^ (-ε) ≤ (1 / 2 : ℝ) ^ M * (∏ p ∈ S₂, (p : ℝ)) ^ (-ε) :=
    mul_le_mul_of_nonneg_left hn_rpow (by positivity)
  have h3 : (1 / 2 : ℝ) ^ M * (∏ p ∈ S₂, (p : ℝ)) ^ (-ε) ≤
      (∏ p ∈ S₁, (1 - 1 / (p : ℝ))) * ∏ p ∈ S₂, (1 - 1 / (p : ℝ)) :=
    (mul_le_mul hS₁_prod hS₂_prod (by positivity)
      ((by positivity : 0 ≤ (1 / 2 : ℝ) ^ M).trans hS₁_prod))
  exact h2.trans h3

/-- **Section 6.1 Explicit $n^{-\varepsilon}$ Singular-Series Lower Bound (`thm:cMNis`)**:
Composes `singularSeries_euler_lower` with `prod_one_sub_inv_ge_rpow` to obtain a uniform
constant $c_2 > 0$ (depending only on $c_0, |P_0|, \varepsilon$) such that for all $n \ge 1$
and any Euler product $\prod_{p \in P} f(p)$ whose local factors satisfy $f(p) \ge c_0$ on
$P \cap P_0$, $f(p) \ge 1 - 1/p$ for $p \mid n$ ($p \notin P_0$), and $f(p) \ge 1 - 1/p^2$
for $p \nmid n$ ($p \notin P_0$),
$$c_2 \, n^{-\varepsilon} \le \prod_{p \in P} f(p).$$ -/
theorem singularSeries_euler_rpow_lower (P₀ : Finset ℕ) (c₀ ε : ℝ)
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1) (hε : 0 < ε) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ (n : ℕ) (P : Finset ℕ) (f : ℕ → ℝ),
      1 ≤ n → (∀ p ∈ P, 2 ≤ p) →
      (∀ p ∈ P ∩ P₀, c₀ ≤ f p) →
      (∀ p ∈ P \ P₀, p ∈ n.primeFactors → 1 - 1 / (p : ℝ) ≤ f p) →
      (∀ p ∈ P \ P₀, p ∉ n.primeFactors → 1 - 1 / ((p : ℝ) ^ 2) ≤ f p) →
      c₂ * (n : ℝ) ^ (-ε) ≤ ∏ p ∈ P, f p := by
  obtain ⟨c, hc_pos, hprod⟩ := prod_one_sub_inv_ge_rpow ε hε
  refine ⟨(1 / 2 : ℝ) * c₀ ^ P₀.card * c, by positivity,
    fun n P f hn hP hsmall hdiv hgood ↦ ?_⟩
  have hD : ∀ p ∈ n.primeFactors, 2 ≤ p := fun p hp ↦
    (Nat.prime_of_mem_primeFactors hp).two_le
  have heuler := singularSeries_euler_lower P P₀ n.primeFactors f c₀ hP hD
    hc₀_pos hc₀_le hsmall hdiv hgood
  have h1 := hprod n hn
  have hcoeff_nn : 0 ≤ (1 / 2 : ℝ) * c₀ ^ P₀.card := by positivity
  calc (1 / 2 : ℝ) * c₀ ^ P₀.card * c * (n : ℝ) ^ (-ε)
      = ((1 / 2 : ℝ) * c₀ ^ P₀.card) * (c * (n : ℝ) ^ (-ε)) := by ring
    _ ≤ ((1 / 2 : ℝ) * c₀ ^ P₀.card) * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 hcoeff_nn
    _ ≤ ∏ p ∈ P, f p := heuler

/-- **Truncated Singular-Series $n^{-\varepsilon}$ Lower Bound**:
combines `singularSeries_euler_rpow_lower` and `localModularDensity_prime_factor` with a
tail approximation bound between `∑ q ∈ Finset.Ico 1 Q₀, localModularDensity G₀ phase q`
and the Euler product `∏ p ∈ P, (1 + localModularDensity G₀ phase p)` to obtain a uniform
lower bound `c_S * n ^ (-ε) ≤ (∑ q ∈ Finset.Ico 1 Q₀, localModularDensity G₀ phase q).re`. -/
theorem singularSeriesTrunc_rpow_lower {Γ₀ : Type*} (P₀ : Finset ℕ) (c₀ ε : ℝ)
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1) (hε : 0 < ε) :
    ∃ c_S : ℝ, 0 < c_S ∧
      ∀ (n Q₀ : ℕ) (P : Finset ℕ) (G₀ : ℕ → Finset Γ₀) (phase : ℕ → Γ₀ → ℤ),
        1 ≤ n → (∀ p ∈ P, Nat.Prime p) → (∀ p ∈ P, (G₀ p).Nonempty) →
        (∀ p ∈ P ∩ P₀, c₀ ≤ 1 + (localModularDensity G₀ phase p).re) →
        (∀ p ∈ P \ P₀, p ∈ n.primeFactors →
          1 - 1 / (p : ℝ) ≤ 1 + (localModularDensity G₀ phase p).re) →
        (∀ p ∈ P \ P₀, p ∉ n.primeFactors →
          1 - 1 / ((p : ℝ) ^ 2) ≤ 1 + (localModularDensity G₀ phase p).re) →
        ‖(∑ q ∈ Finset.Ico 1 Q₀, localModularDensity G₀ phase q) -
          ∏ p ∈ P, (1 + localModularDensity G₀ phase p)‖ ≤ c_S * (n : ℝ) ^ (-ε) →
        c_S * (n : ℝ) ^ (-ε) ≤ (∑ q ∈ Finset.Ico 1 Q₀, localModularDensity G₀ phase q).re := by
  obtain ⟨c₂, hc₂_pos, heuler⟩ := singularSeries_euler_rpow_lower P₀ c₀ ε hc₀_pos hc₀_le hε
  refine ⟨(1 / 2 : ℝ) * c₂, by positivity, ?_⟩
  intro n Q₀ P G₀ phase hn hP hne hsmall hdiv hgood htail
  have h2 : ∀ p ∈ P, 2 ≤ p := fun p hp ↦ (hP p hp).two_le
  have hprod_lb := heuler n P (fun p ↦ 1 + (localModularDensity G₀ phase p).re)
    hn h2 hsmall hdiv hgood
  have hreal : ∀ p ∈ P, (1 + localModularDensity G₀ phase p).im = 0 := by
    intro p hp
    rw [localModularDensity_prime_factor G₀ phase (hP p hp) (hne p hp)]
    have hcoe : (p : ℂ) * (((G₀ p).filter (fun g₀ ↦ (p : ℤ) ∣ phase p g₀)).card : ℂ) /
        ((G₀ p).card : ℂ) =
        (((p : ℝ) * (((G₀ p).filter (fun g₀ ↦ (p : ℤ) ∣ phase p g₀)).card : ℝ) /
          ((G₀ p).card : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcoe, Complex.ofReal_im]
  have hprod_eq : (∏ p ∈ P, (1 + localModularDensity G₀ phase p)) =
      ((∏ p ∈ P, (1 + (localModularDensity G₀ phase p).re) : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    apply Complex.ext
    · simp
    · simpa using hreal p hp
  have hre_eq : (∏ p ∈ P, (1 + localModularDensity G₀ phase p)).re =
      ∏ p ∈ P, (1 + (localModularDensity G₀ phase p).re) := by
    rw [hprod_eq, Complex.ofReal_re]
  have hre_diff : (∏ p ∈ P, (1 + localModularDensity G₀ phase p)).re -
      (∑ q ∈ Finset.Ico 1 Q₀, localModularDensity G₀ phase q).re ≤
      ‖(∑ q ∈ Finset.Ico 1 Q₀, localModularDensity G₀ phase q) -
        ∏ p ∈ P, (1 + localModularDensity G₀ phase p)‖ := by
    have h1 : (∏ p ∈ P, (1 + localModularDensity G₀ phase p)).re -
        (∑ q ∈ Finset.Ico 1 Q₀, localModularDensity G₀ phase q).re =
        -((∑ q ∈ Finset.Ico 1 Q₀, localModularDensity G₀ phase q) -
          ∏ p ∈ P, (1 + localModularDensity G₀ phase p)).re := by
      simp [Complex.sub_re]
    rw [h1]
    exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  linarith

end Papers.arxiv_1205_4416
