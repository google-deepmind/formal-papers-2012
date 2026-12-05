/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_1211_0308.MatrixElements

import PaperLib.Analysis.QCalculus.ContinuousHermite
import Papers.arxiv_1211_0308.FockHamiltonian

/-!
# Fock Transition Operators, $q$-Exponential Normal Ordering, and Section 3 Witness

Formalization of the rank-one Fock transition operators $|m, q\rangle\langle n, q|$ and their
normal-ordered $q$-exponential representation in Section 3 ("Matrix elements",
`main.tex`, lines 584–588) of M. N. Hounkonnou, D. Ousmane Samary,
E. Baloïtcha, and S. Arjika, *$\theta(\hat{x}, \hat{p})$-deformation of the harmonic oscillator in
a $2D$-phase space* (`arXiv:1211.0308v1`), together with the joint Section 3 intended-domain
witness at $\alpha = \beta = \frac{1}{2}$ ($q = 3$).

Building on `Papers.arxiv_1211_0308.MatrixElements`, this module establishes:
1. **Fock transition operators $|m, q\rangle\langle n, q|$**:
   core extensionality `fockCore_hom_ext`, rank-one transition operators `fockTransitionCore` and
   `fockTransitionCLM`, basis action, matrix elements, and finite annihilation cutoff
   `exists_annihilCore_pow_eq_zero` on `fockCore`.
2. **Normal-ordered $q$-exponential representation (`qNormalExpTransitionCore`)**:
   locally finite `finsum` normal-ordered series `normalSeriesTransition`, classical $q = 1$
   agreement, the repaired $q$-Louisell identity
   `qNormalExpTransitionCore_eq_fockTransitionCore` for every $q \ge 0$ using Euler's
   $q$-exponential coefficients $(-1)^k q^{\binom{k}{2}} / [k]_q!$, and a disproof showing that
   the ordinary exponential fails on $|2, q\rangle$ whenever $q \ge 0$ and $q \ne 1$.
3. **Joint witness at $\alpha = \beta = \frac{1}{2}$ ($q = 3$)**:
   `section3_intended_domain_witness_half_half` simultaneously verifying `\label{sol1}`,
   `normalOrderXP`, and `qNormalExpTransitionCore = fockTransitionCore`.

## Main declarations

* `Papers.arxiv_1211_0308.fockCore_hom_ext`,
  `Papers.arxiv_1211_0308.fockTransitionCore`,
  `Papers.arxiv_1211_0308.fockTransitionCore_def`,
  `Papers.arxiv_1211_0308.fockTransitionCore_apply`,
  `Papers.arxiv_1211_0308.fockTransitionCLM`,
  `Papers.arxiv_1211_0308.fockTransitionCLM_def`,
  `Papers.arxiv_1211_0308.fockTransitionCLM_apply`,
  `Papers.arxiv_1211_0308.coe_fockTransitionCore`,
  `Papers.arxiv_1211_0308.fockTransitionCore_fockBasis`,
  `Papers.arxiv_1211_0308.fockTransitionCLM_fockBasis`,
  `Papers.arxiv_1211_0308.fockTransitionCore_matrixElement`,
  `Papers.arxiv_1211_0308.exists_annihilCore_pow_eq_zero`.
* `Papers.arxiv_1211_0308.normalSeriesTransition`,
  `Papers.arxiv_1211_0308.normalSeriesTransition_def`,
  `Papers.arxiv_1211_0308.normalSeriesTransition_fockBasis_of_lt`,
  `Papers.arxiv_1211_0308.normalSeriesTransition_fockBasis_add`,
  `Papers.arxiv_1211_0308.qNormalExpTransitionCore`,
  `Papers.arxiv_1211_0308.qNormalExpTransitionCore_def`,
  `Papers.arxiv_1211_0308.ordinaryNormalExpTransitionCore`,
  `Papers.arxiv_1211_0308.ordinaryNormalExpTransitionCore_def`,
  `Papers.arxiv_1211_0308.qNormalExpTransitionCore_one`,
  `Papers.arxiv_1211_0308.qNormalExpTransitionCore_eq_fockTransitionCore`,
  `Papers.arxiv_1211_0308.qNormalExpTransitionCore_qParam_eq_fockTransitionCore`,
  `Papers.arxiv_1211_0308.ordinaryNormalExpTransitionCore_zero_zero_fockBasis_two`,
  `Papers.arxiv_1211_0308.ordinaryNormalExpTransitionCore_ne_fockTransitionCore`,
  `Papers.arxiv_1211_0308.erratum5_witness_half_half`,
  `Papers.arxiv_1211_0308.section3_intended_domain_witness_half_half`.

## Source correspondence

Corresponds to `main.tex` (Section 3, lines 584–588, and Section 3
intended-domain verification across lines 564–588):
* Lines 584–587 ($|m, q\rangle\langle n, q|$ normal-ordered representation):
  `fockTransitionCore`, `fockTransitionCLM`, `qNormalExpTransitionCore`,
  `qNormalExpTransitionCore_eq_fockTransitionCore`, `ordinaryNormalExpTransitionCore`,
  `ordinaryNormalExpTransitionCore_ne_fockTransitionCore`.

## Formalization Notes

5. **Ordinary exponential vs. Euler $q$-exponential in $|m, q\rangle\langle n, q|$ (Section 3,
   line 586)**:
   On `\label{Harmonic2b}`, expanding $:e^{-\hat{b}^\dagger \hat{b}}:$ with ordinary factorial
   denominators $1 / k!$ yields $:e^{-\hat{b}^\dagger \hat{b}}: |2, q\rangle = \frac{1 - q}{2}
   |2, q\rangle \ne 0$ whenever $q \ge 0$ and $q \ne 1$
   (`ordinaryNormalExpTransitionCore_zero_zero_fockBasis_two`,
   `ordinaryNormalExpTransitionCore_ne_fockTransitionCore`, `erratum5_witness_half_half`).
   Replacing $e^{-\hat{b}^\dagger \hat{b}}$ by Euler's $q$-exponential
   $E_q(-\hat{b}^\dagger \hat{b}) = \sum_{k=0}^\infty \frac{(-1)^k q^{\binom{k}{2}}}{[k]_q!}
   (\hat{b}^\dagger)^k \hat{b}^k$ restores the exact transition identity for every $q \ge 0$ and
   all $m, n \in \mathbb{N}$ (`qNormalExpTransitionCore_eq_fockTransitionCore`).
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_1211_0308

/-! ### Section 3.3: Fock transition operators $|m, q\rangle\langle n, q|$ and $q$-exponential
normal ordering -/

section TransitionOperators

private lemma ofReal_qFactorial_eq (q : ℝ) (k : ℕ) :
    ((QAnalogue.qFactorial q k : ℝ) : ℂ) = QAnalogue.qFactorial (q : ℂ) k := by
  simpa using QAnalogue.map_qFactorial Complex.ofRealHom q k

/-- Two $\mathbb{C}$-linear endomorphisms of `fockCore` coincide whenever they agree on every
basis vector `fockBasisCore j`. -/
theorem fockCore_hom_ext {S T : fockCore →ₗ[ℂ] fockCore}
    (h : ∀ j : ℕ, S (fockBasisCore j) = T (fockBasisCore j)) : S = T := by
  apply LinearMap.ext
  rintro ⟨x, hx⟩
  have hmem : ∀ y, y ∈ Submodule.span ℂ (Set.range fun j : ℕ ↦ lp.single 2 j (1 : ℂ)) →
      y ∈ fockCore := fun y hy ↦ by rwa [fockCore_def, JacobiOperator.finiteSupportSubmodule_def]
  have hxs : x ∈ Submodule.span ℂ (Set.range fun j : ℕ ↦ lp.single 2 j (1 : ℂ)) := by
    rwa [fockCore_def, JacobiOperator.finiteSupportSubmodule_def] at hx
  refine Submodule.span_induction
    (p := fun y hy ↦ S ⟨y, hmem y hy⟩ = T ⟨y, hmem y hy⟩) ?_ ?_ ?_ ?_ hxs
  · rintro _ ⟨j, rfl⟩
    have hj : (⟨lp.single 2 j (1 : ℂ), hmem _ (Submodule.subset_span ⟨j, rfl⟩)⟩ : fockCore) =
        fockBasisCore j := by
      apply Subtype.ext; change lp.single 2 j (1 : ℂ) = (fockBasisCore j : FockSpace)
      rw [coe_fockBasisCore, fockBasis_def]
    rw [hj]; exact h j
  · change S 0 = T 0; simp
  · intro y₁ y₂ hy₁ hy₂ ih₁ ih₂
    change S (⟨y₁, hmem _ hy₁⟩ + ⟨y₂, hmem _ hy₂⟩) = T (⟨y₁, hmem _ hy₁⟩ + ⟨y₂, hmem _ hy₂⟩)
    rw [map_add, map_add, ih₁, ih₂]
  · intro c y₁ hy₁ ih₁
    change S (c • ⟨y₁, hmem _ hy₁⟩) = T (c • ⟨y₁, hmem _ hy₁⟩)
    rw [map_smul, map_smul, ih₁]

/-- The rank-one Fock transition operator $|m, q\rangle\langle n, q|$ on `fockCore`, mapping
$u \mapsto \langle n, q | u \rangle\, |m, q\rangle$. -/
def fockTransitionCore (m n : ℕ) : fockCore →ₗ[ℂ] fockCore where
  toFun u := ⟪fockBasisCore n, u⟫_ℂ • fockBasisCore m
  map_add' u v := by rw [inner_add_right, add_smul]
  map_smul' c u := by rw [inner_smul_right, mul_smul, RingHom.id_apply]

/-- Pointwise defining formula for `fockTransitionCore`. -/
lemma fockTransitionCore_def (m n : ℕ) (u : fockCore) :
    fockTransitionCore m n u = ⟪fockBasisCore n, u⟫_ℂ • fockBasisCore m := by rfl

@[simp, grind =]
lemma fockTransitionCore_apply (m n : ℕ) (u : fockCore) :
    fockTransitionCore m n u = ⟪fockBasisCore n, u⟫_ℂ • fockBasisCore m := by rfl

/-- The bounded rank-one Fock transition operator $|m, q\rangle\langle n, q|$ on `FockSpace`. -/
def fockTransitionCLM (m n : ℕ) : FockSpace →L[ℂ] FockSpace :=
  (innerSL ℂ (fockBasis n)).smulRight (fockBasis m)

/-- Defining formula for `fockTransitionCLM`. -/
lemma fockTransitionCLM_def (m n : ℕ) :
    fockTransitionCLM m n = (innerSL ℂ (fockBasis n)).smulRight (fockBasis m) := by rfl

@[simp, grind =]
lemma fockTransitionCLM_apply (m n : ℕ) (f : FockSpace) :
    fockTransitionCLM m n f = ⟪fockBasis n, f⟫_ℂ • fockBasis m := by rfl

/-- Coercion of `fockTransitionCore m n u` to `FockSpace` agrees with
`fockTransitionCLM m n u`. -/
@[grind =]
lemma coe_fockTransitionCore (m n : ℕ) (u : fockCore) :
    (fockTransitionCore m n u : FockSpace) = fockTransitionCLM m n u := by
  simp [fockTransitionCore_apply, fockTransitionCLM_apply]

/-- Action of `fockTransitionCore m n` on Fock basis vectors:
$|m, q\rangle\langle n, q| \, |j, q\rangle = \delta_{n, j}\, |m, q\rangle$. -/
@[grind =]
theorem fockTransitionCore_fockBasis (m n j : ℕ) :
    fockTransitionCore m n (fockBasisCore j) = if n = j then fockBasisCore m else 0 := by
  rw [fockTransitionCore_apply, inner_fockBasisCore]; split_ifs <;> simp

/-- Action of `fockTransitionCLM m n` on `fockBasis j`. -/
@[grind =]
theorem fockTransitionCLM_fockBasis (m n j : ℕ) :
    fockTransitionCLM m n (fockBasis j) = if n = j then fockBasis m else 0 := by
  rw [fockTransitionCLM_apply, inner_fockBasis]; split_ifs <;> simp

/-- Matrix elements of `fockTransitionCore m n`:
$\langle a, q | (|m, q\rangle\langle n, q|) | b, q \rangle = \delta_{a, m}\,\delta_{b, n}$. -/
@[grind =]
theorem fockTransitionCore_matrixElement (m n a b : ℕ) :
    ⟪fockBasisCore a, fockTransitionCore m n (fockBasisCore b)⟫_ℂ =
      if a = m ∧ b = n then (1 : ℂ) else 0 := by
  rw [fockTransitionCore_fockBasis]
  by_cases hnb : n = b
  · subst hnb
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, inner_fockBasisCore]
    by_cases ham : a = m <;> simp [ham]
  · have hnot : ¬ (a = m ∧ b = n) := fun h ↦ hnb h.2.symm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnb, inner_zero_right,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

private lemma annihilCore_pow_apply_coord_eq_zero_of_ge (q : ℝ) {u : fockCore} {M : ℕ}
    (hu : ∀ i ≥ M, (u : FockSpace) i = 0) :
    ∀ k j : ℕ, M ≤ j + k → ((((annihilCore q) ^ k) u) : FockSpace) j = 0 := by
  intro k
  induction k with
  | zero => intro j hj; simpa using hu j hj
  | succ k ih =>
    intro j hj
    rw [pow_succ', mul_apply_eq_comp, annihilCore_apply_coord, annihilFormal_apply,
      ih (j + 1) (by omega), mul_zero]

/-- Finite annihilation cutoff on `fockCore`: for every $q \in \mathbb{R}$ and $u \in
\mathrm{fockCore}$, there exists $M \in \mathbb{N}$ such that $\hat{b}^k u = 0$ for all
$k \ge M$. -/
theorem exists_annihilCore_pow_eq_zero (q : ℝ) (u : fockCore) :
    ∃ M : ℕ, ∀ k ≥ M, ((annihilCore q) ^ k) u = 0 := by
  let hfin := (mem_fockCore_iff u.1).mp u.2
  refine ⟨hfin.toFinset.sup id + 1, fun k hk ↦ ?_⟩
  have hu : ∀ i ≥ hfin.toFinset.sup id + 1, (u : FockSpace) i = 0 := fun i hi ↦ by
    by_contra hne
    have hle : i ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hne)
    omega
  apply Subtype.ext; ext j
  exact annihilCore_pow_apply_coord_eq_zero_of_ge q hu k j (by omega)

private lemma support_normalSeriesTerm_subset_range (q : ℝ) (c : ℕ → ℂ) (m n : ℕ)
    {u : fockCore} {M : ℕ} (hM : ∀ k ≥ M, ((annihilCore q) ^ k) u = 0) :
    Function.support
        (fun k : ℕ ↦
          c k • ((((createCore q) ^ (m + k)) * ((annihilCore q) ^ (n + k))) u)) ⊆
      (Finset.range M : Set ℕ) := by
  intro k hk
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  apply hk; dsimp only
  rw [mul_apply_eq_comp, hM (n + k) (by omega), map_zero, smul_zero]

/-- Normal-ordered power-series transition operator on `fockCore` with coefficient sequence `c`:
$\frac{1}{\sqrt{[m]_q!\,[n]_q!}} \sum_{k=0}^\infty c_k (\hat{b}^\dagger)^{m+k} \hat{b}^{n+k}$.
On `fockCore`, all terms past the support cutoff of `u` vanish identically, so the `finsum` is
exact for every sequence `c : ℕ → ℂ`. -/
def normalSeriesTransition (q : ℝ) (c : ℕ → ℂ) (m n : ℕ) : fockCore →ₗ[ℂ] fockCore where
  toFun u :=
    (Real.sqrt (QAnalogue.qFactorial q m * QAnalogue.qFactorial q n) : ℂ)⁻¹ •
      ∑ᶠ k : ℕ, c k • ((((createCore q) ^ (m + k)) * ((annihilCore q) ^ (n + k))) u)
  map_add' u v := by
    obtain ⟨M₁, hM₁⟩ := exists_annihilCore_pow_eq_zero q u
    obtain ⟨M₂, hM₂⟩ := exists_annihilCore_pow_eq_zero q v
    let M := max M₁ M₂
    have hu : ∀ k ≥ M, ((annihilCore q) ^ k) u = 0 := fun k hk ↦ hM₁ k (le_of_max_le_left hk)
    have hv : ∀ k ≥ M, ((annihilCore q) ^ k) v = 0 := fun k hk ↦ hM₂ k (le_of_max_le_right hk)
    have huv : ∀ k ≥ M, ((annihilCore q) ^ k) (u + v) = 0 := fun k hk ↦ by
      rw [map_add, hu k hk, hv k hk, add_zero]
    rw [finsum_eq_sum_of_support_subset _ (support_normalSeriesTerm_subset_range q c m n huv),
      finsum_eq_sum_of_support_subset _ (support_normalSeriesTerm_subset_range q c m n hu),
      finsum_eq_sum_of_support_subset _ (support_normalSeriesTerm_subset_range q c m n hv),
      ← smul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [map_add, smul_add]
  map_smul' a u := by
    obtain ⟨M, hM⟩ := exists_annihilCore_pow_eq_zero q u
    have hau : ∀ k ≥ M, ((annihilCore q) ^ k) (a • u) = 0 := fun k hk ↦ by
      rw [map_smul, hM k hk, smul_zero]
    rw [finsum_eq_sum_of_support_subset _ (support_normalSeriesTerm_subset_range q c m n hau),
      finsum_eq_sum_of_support_subset _ (support_normalSeriesTerm_subset_range q c m n hM),
      RingHom.id_apply, smul_comm a, Finset.smul_sum (r := a)]
    apply congrArg; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [LinearMap.map_smul, smul_comm]

/-- Pointwise defining formula for `normalSeriesTransition`. -/
lemma normalSeriesTransition_def (q : ℝ) (c : ℕ → ℂ) (m n : ℕ) (u : fockCore) :
    normalSeriesTransition q c m n u =
      (Real.sqrt (QAnalogue.qFactorial q m * QAnalogue.qFactorial q n) : ℂ)⁻¹ •
        ∑ᶠ k : ℕ, c k • ((((createCore q) ^ (m + k)) * ((annihilCore q) ^ (n + k))) u) := by rfl

/-- Vanishing of `normalSeriesTransition q c m n` on `fockBasisCore j` whenever $j < n$. -/
theorem normalSeriesTransition_fockBasis_of_lt (q : ℝ) (c : ℕ → ℂ) (m : ℕ) {n j : ℕ}
    (hjn : j < n) : normalSeriesTransition q c m n (fockBasisCore j) = 0 := by
  rw [normalSeriesTransition_def]
  have hzero :
      (∑ᶠ k : ℕ, c k • ((((createCore q) ^ (m + k)) * ((annihilCore q) ^ (n + k)))
        (fockBasisCore j))) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun k ↦ by
      rw [mul_apply_eq_comp, annihilCore_pow_fockBasis_of_lt q (by omega), map_zero, smul_zero]
  rw [hzero, smul_zero]

/-- Exact finite-sum action of `normalSeriesTransition q c m n` on `fockBasisCore (n + d)` for
$q \ge 0$. -/
theorem normalSeriesTransition_fockBasis_add {q : ℝ} (hq : 0 ≤ q) (c : ℕ → ℂ) (m n d : ℕ) :
    normalSeriesTransition q c m n (fockBasisCore (n + d)) =
      (((Real.sqrt ((QAnalogue.qFactorial q (m + d) * QAnalogue.qFactorial q (n + d)) /
            (QAnalogue.qFactorial q m * QAnalogue.qFactorial q n)) /
          QAnalogue.qFactorial q d : ℝ) : ℂ) *
        ∑ k ∈ Finset.range (d + 1),
          c k * ((QAnalogue.qFactorial q d / QAnalogue.qFactorial q (d - k) : ℝ) : ℂ)) •
        fockBasisCore (m + d) := by
  rw [normalSeriesTransition_def]
  have hsupp :
      Function.support
        (fun k : ℕ ↦ c k •
          ((((createCore q) ^ (m + k)) * ((annihilCore q) ^ (n + k)))
            (fockBasisCore (n + d)))) ⊆
        (Finset.range (d + 1) : Set ℕ) := fun k hk ↦ by
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge; apply hk; dsimp only
    rw [mul_apply_eq_comp, annihilCore_pow_fockBasis_of_lt q (by omega), map_zero, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.smul_sum]
  have hterm :
      ∀ k ∈ Finset.range (d + 1),
        (Real.sqrt (QAnalogue.qFactorial q m * QAnalogue.qFactorial q n) : ℂ)⁻¹ •
          (c k • ((((createCore q) ^ (m + k)) * ((annihilCore q) ^ (n + k)))
            (fockBasisCore (n + d)))) =
        ((((Real.sqrt ((QAnalogue.qFactorial q (m + d) * QAnalogue.qFactorial q (n + d)) /
              (QAnalogue.qFactorial q m * QAnalogue.qFactorial q n)) /
            QAnalogue.qFactorial q d : ℝ) : ℂ) *
          (c k * ((QAnalogue.qFactorial q d / QAnalogue.qFactorial q (d - k) : ℝ) : ℂ)))) •
          fockBasisCore (m + d) := by
    intro k hk
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hnk : n + k ≤ n + d := Nat.add_le_add_left hkd n
    rw [mul_apply_eq_comp, annihilCore_pow_fockBasis_of_le hq hnk,
      show n + d - (n + k) = d - k by omega, map_smul, createCore_pow_fockBasis hq,
      show d - k + (m + k) = m + d by omega, smul_smul, smul_smul, smul_smul]
    congr 1
    have hfm := QCalculus.qFactorial_pos hq m
    have hfn := QCalculus.qFactorial_pos hq n
    have hfd := QCalculus.qFactorial_pos hq d
    have hfdk := QCalculus.qFactorial_pos hq (d - k)
    have hfmd := QCalculus.qFactorial_pos hq (m + d)
    have hfnd := QCalculus.qFactorial_pos hq (n + d)
    have hreal :
        (Real.sqrt (QAnalogue.qFactorial q m * QAnalogue.qFactorial q n))⁻¹ *
          (Real.sqrt (QAnalogue.qFactorial q (m + d) / QAnalogue.qFactorial q (d - k)) *
            Real.sqrt (QAnalogue.qFactorial q (n + d) / QAnalogue.qFactorial q (d - k))) =
        (Real.sqrt ((QAnalogue.qFactorial q (m + d) * QAnalogue.qFactorial q (n + d)) /
            (QAnalogue.qFactorial q m * QAnalogue.qFactorial q n)) /
          QAnalogue.qFactorial q d) *
          (QAnalogue.qFactorial q d / QAnalogue.qFactorial q (d - k)) := by
      rw [← Real.sqrt_mul (div_nonneg hfmd.le hfdk.le), div_mul_div_comm,
        Real.sqrt_div (mul_pos hfmd hfnd).le, Real.sqrt_mul_self hfdk.le,
        Real.sqrt_div (mul_pos hfmd hfnd).le]
      have hs_mn := (Real.sqrt_pos.mpr (mul_pos hfm hfn)).ne'
      field_simp [hs_mn, hfd.ne', hfdk.ne']
    have hrealC := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
    push_cast at hrealC ⊢; linear_combination c k * hrealC
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, ← Finset.mul_sum]

/-- Repaired $q$-exponential normal-ordered transition operator
$:\frac{(\hat{b}^\dagger)^m}{\sqrt{[m]_q!}} E_q(-\hat{b}^\dagger \hat{b})
\frac{\hat{b}^n}{\sqrt{[n]_q!}}:$ on `fockCore`, with Euler $q$-exponential coefficients
$c_k = (-1)^k q^{\binom{k}{2}} / [k]_q!$. -/
def qNormalExpTransitionCore (q : ℝ) (m n : ℕ) : fockCore →ₗ[ℂ] fockCore :=
  normalSeriesTransition q
    (fun k ↦ (-1 : ℂ) ^ k * (q : ℂ) ^ (k.choose 2) / ((QAnalogue.qFactorial q k : ℝ) : ℂ))
    m n

/-- Defining formula for `qNormalExpTransitionCore`. -/
lemma qNormalExpTransitionCore_def (q : ℝ) (m n : ℕ) :
    qNormalExpTransitionCore q m n =
      normalSeriesTransition q
        (fun k ↦ (-1 : ℂ) ^ k * (q : ℂ) ^ (k.choose 2) /
          ((QAnalogue.qFactorial q k : ℝ) : ℂ)) m n := by rfl

/-- Literal ordinary-exponential normal-ordered operator
$:\frac{(\hat{b}^\dagger)^m}{\sqrt{[m]_q!}} e^{-\hat{b}^\dagger \hat{b}}
\frac{\hat{b}^n}{\sqrt{[n]_q!}}:$ from line 586 on `fockCore`, with ordinary factorial
coefficients $c_k = (-1)^k / k!$. -/
def ordinaryNormalExpTransitionCore (q : ℝ) (m n : ℕ) : fockCore →ₗ[ℂ] fockCore :=
  normalSeriesTransition q (fun k ↦ (-1 : ℂ) ^ k / (k.factorial : ℂ)) m n

/-- Defining formula for `ordinaryNormalExpTransitionCore`. -/
lemma ordinaryNormalExpTransitionCore_def (q : ℝ) (m n : ℕ) :
    ordinaryNormalExpTransitionCore q m n =
      normalSeriesTransition q (fun k ↦ (-1 : ℂ) ^ k / (k.factorial : ℂ)) m n := by rfl

/-- Classical $q = 1$ agreement: at $q = 1$, Euler's $q$-exponential coincides termwise with the
ordinary exponential, so `qNormalExpTransitionCore 1 m n = ordinaryNormalExpTransitionCore 1 m
n`. -/
@[simp, grind =]
theorem qNormalExpTransitionCore_one (m n : ℕ) :
    qNormalExpTransitionCore 1 m n = ordinaryNormalExpTransitionCore 1 m n := by
  rw [qNormalExpTransitionCore_def, ordinaryNormalExpTransitionCore_def]; congr 1; ext k; simp

/-- **Repaired $q$-Louisell Transition Theorem**: for every $q \ge 0$ and all $m, n \in
\mathbb{N}$, the normal-ordered Euler $q$-exponential series equals the rank-one Fock transition
operator $|m, q\rangle\langle n, q|$ on `fockCore`. -/
theorem qNormalExpTransitionCore_eq_fockTransitionCore {q : ℝ} (hq : 0 ≤ q) (m n : ℕ) :
    qNormalExpTransitionCore q m n = fockTransitionCore m n := by
  apply fockCore_hom_ext
  intro j
  rw [qNormalExpTransitionCore_def, fockTransitionCore_fockBasis]
  rcases lt_or_ge j n with hjn | hnj
  · have hne : ¬ (n = j) := by omega
    rw [normalSeriesTransition_fockBasis_of_lt q _ m hjn,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnj
    rw [normalSeriesTransition_fockBasis_add hq]
    have hqfd_ne : QAnalogue.qFactorial (q : ℂ) d ≠ 0 := by
      rw [← ofReal_qFactorial_eq]
      exact Complex.ofReal_ne_zero.mpr (QCalculus.qFactorial_pos hq d).ne'
    have hsum :
        (∑ k ∈ Finset.range (d + 1),
          (-1 : ℂ) ^ k * (q : ℂ) ^ (k.choose 2) / ((QAnalogue.qFactorial q k : ℝ) : ℂ) *
            ((QAnalogue.qFactorial q d / QAnalogue.qFactorial q (d - k) : ℝ) : ℂ)) =
          if d = 0 then 1 else 0 := by
      rw [show (∑ k ∈ Finset.range (d + 1),
          (-1 : ℂ) ^ k * (q : ℂ) ^ (k.choose 2) / ((QAnalogue.qFactorial q k : ℝ) : ℂ) *
            ((QAnalogue.qFactorial q d / QAnalogue.qFactorial q (d - k) : ℝ) : ℂ)) =
        ∑ k ∈ Finset.range (d + 1),
          (-1 : ℂ) ^ k * (q : ℂ) ^ (k.choose 2) / QAnalogue.qFactorial (q : ℂ) k *
            (QAnalogue.qFactorial (q : ℂ) d / QAnalogue.qFactorial (q : ℂ) (d - k)) from
        Finset.sum_congr rfl fun k _ ↦ by
          rw [Complex.ofReal_div, ofReal_qFactorial_eq q k, ofReal_qFactorial_eq q d,
            ofReal_qFactorial_eq q (d - k)]]
      exact QCalculus.sum_neg_one_pow_qPow_choose_two_div_qFactorial hqfd_ne
    rw [hsum]
    rcases eq_or_ne d 0 with rfl | hd
    · simp only [Nat.add_zero, ↓reduceIte, mul_one, QAnalogue.qFactorial_zero]
      have hmn_ne := (mul_pos (QCalculus.qFactorial_pos hq m) (QCalculus.qFactorial_pos hq n)).ne'
      rw [div_self hmn_ne, Real.sqrt_one, div_one, Complex.ofReal_one, one_smul]
    · have hne : ¬ (n = n + d) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        mul_zero, zero_smul]

/-- Specialization of `qNormalExpTransitionCore_eq_fockTransitionCore` to $q = q(\alpha, \beta)$
on the admissible domain $\alpha > 0, \beta > 0, \alpha\beta < 1$. -/
theorem qNormalExpTransitionCore_qParam_eq_fockTransitionCore {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) (m n : ℕ) :
    qNormalExpTransitionCore (qParam α β) m n = fockTransitionCore m n :=
  qNormalExpTransitionCore_eq_fockTransitionCore (qParam_pos hα hβ hαβ).le m n

/-- **Explicit failure of the ordinary-exponential vacuum projector on $|2, q\rangle$**: for
every $q \ge 0$, $:e^{-\hat{b}^\dagger \hat{b}}: |2, q\rangle = \frac{1 - q}{2}\, |2, q\rangle$.
-/
theorem ordinaryNormalExpTransitionCore_zero_zero_fockBasis_two {q : ℝ} (hq : 0 ≤ q) :
    ordinaryNormalExpTransitionCore q 0 0 (fockBasisCore 2) =
      (((1 - q) / 2 : ℝ) : ℂ) • fockBasisCore 2 := by
  rw [ordinaryNormalExpTransitionCore_def, show (2 : ℕ) = 0 + 2 by rfl,
    normalSeriesTransition_fockBasis_add hq]
  simp only [Nat.zero_add]; congr 1
  have hqf2 : QAnalogue.qFactorial q 2 = 1 + q := by
    rw [QAnalogue.qFactorial_succ, QAnalogue.qFactorial_one_right, one_mul, QAnalogue.qInt_succ,
      QAnalogue.qInt_one_right, pow_one]
  have hqf2_pos := QCalculus.qFactorial_pos hq 2
  have hpre :
      Real.sqrt ((QAnalogue.qFactorial q 2 * QAnalogue.qFactorial q 2) /
          (QAnalogue.qFactorial q 0 * QAnalogue.qFactorial q 0)) /
        QAnalogue.qFactorial q 2 = 1 := by
    rw [QAnalogue.qFactorial_zero, mul_one, div_one, Real.sqrt_mul_self hqf2_pos.le,
      div_self hqf2_pos.ne']
  have hsumR :
      (∑ k ∈ Finset.range (2 + 1),
        (-1 : ℝ) ^ k / (k.factorial : ℝ) *
          (QAnalogue.qFactorial q 2 / QAnalogue.qFactorial q (2 - k))) = (1 - q) / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.reduceSub, Nat.sub_self, pow_zero, pow_one, Nat.factorial_zero,
      Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      QAnalogue.qFactorial_zero, QAnalogue.qFactorial_one_right, div_one, hqf2]
    have h1q : 1 + q ≠ 0 := by linarith
    field_simp [h1q]; ring
  have hsumC := congrArg (fun r : ℝ ↦ (r : ℂ)) hsumR
  rw [hpre, Complex.ofReal_one, one_mul]
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast] using hsumC

/-- **Disproof of line 586 for $q \ne 1$**: for every $q \ge 0$ with $q \ne 1$, the
ordinary-exponential normal-ordered vacuum series does not equal $|0, q\rangle\langle 0, q|$. -/
theorem ordinaryNormalExpTransitionCore_ne_fockTransitionCore {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≠ 1) :
    ordinaryNormalExpTransitionCore q 0 0 ≠ fockTransitionCore 0 0 := by
  intro heq
  have h2 := LinearMap.congr_fun heq (fockBasisCore 2)
  rw [ordinaryNormalExpTransitionCore_zero_zero_fockBasis_two hq,
    fockTransitionCore_fockBasis, ite_eq_right_iff.mpr (fun h ↦ by cases h)] at h2
  rcases smul_eq_zero.mp h2 with hcoeff | hvec
  · exact hq1 (by linarith [Complex.ofReal_eq_zero.mp hcoeff])
  · exact fockBasisCore_ne_zero 2 hvec

/-- Concrete witness at $\alpha = \beta = \frac{1}{2}$ ($q = 3$): the ordinary exponential maps
$|2, 3\rangle \mapsto -|2, 3\rangle \ne 0$, whereas the repaired Euler $q$-exponential equals
$|m, 3\rangle\langle n, 3|$ for all $m, n \in \mathbb{N}$. -/
theorem erratum5_witness_half_half :
    ordinaryNormalExpTransitionCore (qParam (1 / 2) (1 / 2)) 0 0 (fockBasisCore 2) =
        -fockBasisCore 2 ∧
      ordinaryNormalExpTransitionCore (qParam (1 / 2) (1 / 2)) 0 0 (fockBasisCore 2) ≠ 0 ∧
      ordinaryNormalExpTransitionCore (qParam (1 / 2) (1 / 2)) 0 0 ≠ fockTransitionCore 0 0 ∧
      ∀ m n : ℕ,
        qNormalExpTransitionCore (qParam (1 / 2) (1 / 2)) m n = fockTransitionCore m n := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : (0 : ℝ) < 1 / 2 := by norm_num
  have hαβ : (1 / 2 : ℝ) * (1 / 2) < 1 := by norm_num
  have hq : 0 ≤ qParam (1 / 2) (1 / 2) := (qParam_pos hα hβ hαβ).le
  have hval :
      ordinaryNormalExpTransitionCore (qParam (1 / 2) (1 / 2)) 0 0 (fockBasisCore 2) =
        -fockBasisCore 2 := by
    rw [ordinaryNormalExpTransitionCore_zero_zero_fockBasis_two hq, qParam_half_half]
    have hc : (((1 - (3 : ℝ)) / 2 : ℝ) : ℂ) = (-1 : ℂ) := by norm_num
    rw [hc]; module
  exact ⟨hval, by rw [hval]; exact neg_ne_zero.mpr (fockBasisCore_ne_zero 2),
    ordinaryNormalExpTransitionCore_ne_fockTransitionCore hq (qParam_ne_one hα hβ hαβ),
    qNormalExpTransitionCore_qParam_eq_fockTransitionCore hα hβ hαβ⟩

end TransitionOperators

/-! ### Section 3.4: Joint intended-domain witness at $\alpha = \beta = 1/2$ ($q = 3$) -/

section Witness

/-- **Section 3 intended-domain joint witness** at $\alpha = \beta = \frac{1}{2}$ ($q = 3$,
$m_\alpha = m_\beta = 1$): simultaneously verifies on concrete excited Fock states
1. `\label{sol1}`: $\langle 2, 3 | (\hat{b}^\dagger)^2 \hat{b} | 1, 3 \rangle = 2$ and
   $\langle 2, 3 | \hat{b}^\dagger \hat{b} | 2, 3 \rangle = 4$;
2. `\label{sol2}`: $\langle 0, 3 | \hat{b}^2 \hat{b}^\dagger | 1, 3 \rangle = 4$ and
   $\langle 1, 3 | \hat{b} \hat{b}^\dagger | 1, 3 \rangle = 4$;
3. `normalOrderXP`: $\langle 2, 3 | :\hat{x} \hat{p}: | 0, 3 \rangle = 2 i$ and
   $\langle 0, 3 | :\hat{x} \hat{p}: | 2, 3 \rangle = -2 i$;
4. `qNormalExpTransitionCore`: $q$-exponential transition operators act as
   $|1, 3\rangle\langle 2, 3|\, |2, 3\rangle = |1, 3\rangle$ and annihilate orthogonal excited
   states ($|0, 3\rangle\langle 0, 3|\, |2, 3\rangle = 0$). -/
theorem section3_intended_domain_witness_half_half :
    let α : ℝ := 1 / 2
    let β : ℝ := 1 / 2
    let q : ℝ := qParam α β
    (0 < α ∧ 0 < β ∧ α * β < 1 ∧ q = 3) ∧
    (⟪fockBasisCore 2, (((createCore q) ^ 2) * ((annihilCore q) ^ 1)) (fockBasisCore 1)⟫_ℂ = 2 ∧
      ⟪fockBasisCore 2,
        (((createCore q) ^ 1) * ((annihilCore q) ^ 1)) (fockBasisCore 2)⟫_ℂ = 4) ∧
    (⟪fockBasisCore 0, (((annihilCore q) ^ 2) * ((createCore q) ^ 1)) (fockBasisCore 1)⟫_ℂ = 4 ∧
      ⟪fockBasisCore 1,
        (((annihilCore q) ^ 1) * ((createCore q) ^ 1)) (fockBasisCore 1)⟫_ℂ = 4) ∧
    (⟪fockBasisCore 2, normalOrderXP α β 1 1 (fockBasisCore 0)⟫_ℂ = 2 * Complex.I ∧
      ⟪fockBasisCore 0, normalOrderXP α β 1 1 (fockBasisCore 2)⟫_ℂ = -2 * Complex.I) ∧
    (qNormalExpTransitionCore q 1 2 (fockBasisCore 2) = fockBasisCore 1 ∧
      qNormalExpTransitionCore q 0 0 (fockBasisCore 2) = 0) := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : (0 : ℝ) < 1 / 2 := by norm_num
  have hαβ : (1 / 2 : ℝ) * (1 / 2) < 1 := by norm_num
  have hq : 0 ≤ qParam (1 / 2) (1 / 2) := (qParam_pos hα hβ hαβ).le
  have hqf2 : QAnalogue.qFactorial (qParam (1 / 2) (1 / 2)) 2 = 4 := by
    rw [qParam_half_half, QAnalogue.qFactorial_succ, QAnalogue.qFactorial_one_right,
      QAnalogue.qInt_succ, QAnalogue.qInt_one_right]; norm_num
  have hγ3 : QCalculus.qGammaNat (qParam (1 / 2) (1 / 2)) 3 = 4 := hqf2
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨⟨hα, hβ, hαβ, qParam_half_half⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [normalOrderedLadder_matrixElement_of_le hq (by decide)]
    simp only [Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, mul_one, QCalculus.qGammaNat_one, hγ3]
    rw [QCalculus.qGammaNat_succ, QAnalogue.qFactorial_one_right]; norm_num [hs4]
  · rw [normalOrderedLadder_matrixElement_of_le hq (by decide)]
    simp only [Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, mul_one, hγ3]
    rw [QCalculus.qGammaNat_succ, QAnalogue.qFactorial_one_right]; norm_num [hs16]
  · rw [antiNormalOrderedLadder_matrixElement hq]
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hγ3,
      QCalculus.qGammaNat_one]
    rw [QCalculus.qGammaNat_succ, QAnalogue.qFactorial_one_right]; norm_num [hs16]
  · rw [antiNormalOrderedLadder_matrixElement hq]
    simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_one, sub_add_cancel, ↓reduceIte, mul_one,
      hγ3]
    rw [QCalculus.qGammaNat_succ, QAnalogue.qFactorial_one_right]; norm_num [hs16]
  · rw [normalOrderXP_one_one, mAlpha_half_half, mBeta_half_half, LinearMap.smul_apply,
      LinearMap.sub_apply, createCore_pow_fockBasis hq, annihilCore_pow_fockBasis_of_lt _
      (by decide), sub_zero, inner_smul_right, inner_smul_right (E := fockCore),
      inner_fockBasisCore]
    simp only [Nat.zero_add, ↓reduceIte, QAnalogue.qFactorial_zero, div_one, hqf2, hs4]
    norm_num; ring
  · rw [normalOrderXP_one_one, mAlpha_half_half, mBeta_half_half, LinearMap.smul_apply,
      LinearMap.sub_apply, createCore_pow_fockBasis hq,
      annihilCore_pow_fockBasis_of_le hq (by decide), inner_smul_right, inner_sub_right,
      inner_smul_right (E := fockCore), inner_smul_right (E := fockCore), inner_fockBasisCore,
      inner_fockBasisCore]
    simp only [Nat.reduceAdd, Nat.sub_self, Nat.reduceEqDiff, ↓reduceIte, mul_zero, zero_sub,
      QAnalogue.qFactorial_zero, div_one, hqf2, hs4]
    norm_num; ring
  · rw [qNormalExpTransitionCore_qParam_eq_fockTransitionCore hα hβ hαβ,
      fockTransitionCore_fockBasis, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [qNormalExpTransitionCore_qParam_eq_fockTransitionCore hα hβ hαβ,
      fockTransitionCore_fockBasis, ite_eq_right_iff.mpr (fun h ↦ by cases h)]

end Witness

end Papers.arxiv_1211_0308

end

end
