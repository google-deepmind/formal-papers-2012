module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyun Dai, Bican Xia, "Non-Termination Sets
   of Simple Linear Loops", arXiv:1206.0232, https://arxiv.org/abs/1206.0232. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1206_0232.Defs
import Papers.arxiv_1206_0232.Prelims
import Papers.arxiv_1206_0232.TwoVarGeometry
import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Two-Variable Algorithm and Correctness (Lemmas 4–10, Algorithm 1, Example 1)

Formalization of Lemmas 4–10 (`le:4`–`le:10`, `main.tex:300-397`), Algorithm 1 (`\NTAlg`,
`alg:1`, `main.tex:161-184`), its correctness theorem (`main.tex:405-414`), and Example 1
(`main.tex:417-468`) of Liyun Dai and Bican Xia, *Non-Termination Sets of Simple Linear Loops*
(`arXiv:1206.0232`).

## Main definitions

* `Papers.arxiv_1206_0232.disc2`, `Papers.arxiv_1206_0232.eig1`,
  `Papers.arxiv_1206_0232.eig2`: discriminant and ordered eigenvalues of a `2 × 2` real matrix.
* `Papers.arxiv_1206_0232.kerVec`, `Papers.arxiv_1206_0232.eigVecFor`: explicit oriented
  guard-kernel vector `α₀` and oriented eigenvector `β` for Algorithm 1.
* `Papers.arxiv_1206_0232.nonTerminationAlg`: Algorithm 1 (`\NTAlg`, `alg:1`,
  `main.tex:161-184`).
* `Papers.arxiv_1206_0232.example1A`, `Papers.arxiv_1206_0232.example1B`,
  `Papers.arxiv_1206_0232.example1Beta`: Example 1 (`main.tex:417-468`).

## Main results

* `Papers.arxiv_1206_0232.lemma4_eigenvector_in_ker_pos` (Lemma 4, `le:4`, `main.tex:300-309`).
* `Papers.arxiv_1206_0232.lemma5_eigenvector_in_ker_nonpos` (Lemma 5, `le:5`,
  `main.tex:312-318`).
* `Papers.arxiv_1206_0232.lemma6_pos_and_zero_eigenvalues` (Lemma 6, `le:6`, `main.tex:320-328`).
* `Papers.arxiv_1206_0232.lemma7_two_distinct_pos_eigenvalues` (Lemma 7, `le:7`,
  `main.tex:330-337`).
* `Papers.arxiv_1206_0232.lemma8_repeated_pos_eigenvalue` (Lemma 8, `le:8`, `main.tex:339-359`).
* `Papers.arxiv_1206_0232.lemma9_pos_neg_eigenvalues_dom_pos` (Lemma 9, `le:9`,
  `main.tex:362-377`).
* `Papers.arxiv_1206_0232.lemma10_pos_neg_eigenvalues_dom_neg` (Lemma 10, `le:10`,
  `main.tex:379-397`).
* `Papers.arxiv_1206_0232.nonTerminationAlg_correct` (Theorem, `main.tex:405-414`).
* `Papers.arxiv_1206_0232.example1_nt` (Example 1, `main.tex:417-468`).
-/

public section

namespace Papers.arxiv_1206_0232

open Matrix Filter Topology

/-! ### Helper lemmas for eigenvectors in `ℝ²` -/

private lemma pow_mulVec_of_eigenvector {A : Matrix (Fin 2) (Fin 2) ℝ} {v : Fin 2 → ℝ} {lam : ℝ}
    (hv : A *ᵥ v = lam • v) (n : ℕ) : (A ^ n) *ᵥ v = lam ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mulVec_mulVec, hv, mulVec_smul, ih, smul_smul, ← pow_succ']

private lemma linearIndependent_eigenvectors {A : Matrix (Fin 2) (Fin 2) ℝ} {v₁ v₂ : Fin 2 → ℝ}
    {lam₁ lam₂ : ℝ} (hne : lam₁ ≠ lam₂) (hv₁_ne : v₁ ≠ 0) (hv₂_ne : v₂ ≠ 0)
    (hv₁ : A *ᵥ v₁ = lam₁ • v₁) (hv₂ : A *ᵥ v₂ = lam₂ • v₂) :
    LinearIndependent ℝ ![v₁, v₂] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hA := congrArg (A *ᵥ ·) hg
  rw [mulVec_add, mulVec_smul, mulVec_smul, hv₁, hv₂, mulVec_zero, smul_smul, smul_smul] at hA
  have hsub₁ : (g 0 * (lam₁ - lam₂)) • v₁ = 0 := by
    have h2 := congrArg (lam₂ • ·) hg
    rw [smul_add, smul_smul, smul_smul, smul_zero] at h2
    have hdiff : (g 0 * lam₁) • v₁ + (g 1 * lam₂) • v₂ -
        ((lam₂ * g 0) • v₁ + (lam₂ * g 1) • v₂) = 0 := by
      rw [hA, h2, sub_self]
    have hsimp : (g 0 * lam₁) • v₁ + (g 1 * lam₂) • v₂ -
        ((lam₂ * g 0) • v₁ + (lam₂ * g 1) • v₂) = (g 0 * (lam₁ - lam₂)) • v₁ := by
      rw [mul_sub, sub_smul, mul_comm lam₂ (g 0), mul_comm lam₂ (g 1)]
      abel
    rwa [hsimp] at hdiff
  have hg0 : g 0 = 0 := by
    have h := (smul_eq_zero.mp hsub₁).resolve_right hv₁_ne
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
  have hg1 : g 1 = 0 := by
    rw [hg0, zero_smul, zero_add] at hg
    exact (smul_eq_zero.mp hg).resolve_right hv₂_ne
  fin_cases i
  · exact hg0
  · exact hg1

private lemma ne_zero_of_dotProduct_pos {B v : Fin 2 → ℝ} (h : 0 < B ⬝ᵥ v) : v ≠ 0 := by
  intro h0
  rw [h0, dotProduct_zero] at h
  exact lt_irrefl 0 h

private lemma ne_zero_of_dotProduct_mulVec_pos {A : Matrix (Fin 2) (Fin 2) ℝ} {B v : Fin 2 → ℝ}
    (h : 0 < B ⬝ᵥ (A *ᵥ v)) : v ≠ 0 := by
  intro h0
  rw [h0, mulVec_zero, dotProduct_zero] at h
  exact lt_irrefl 0 h

/-! ### Lemmas 4–10 (`le:4`–`le:10`, `main.tex:300-397`) -/

/-- Lemma 4 (`le:4`, `main.tex:300-309`): if `A` has an eigenvector `α` with `B ⬝ᵥ α = 0`, and
there is `ξ` with `B ⬝ᵥ ξ > 0` and `B ⬝ᵥ (A *ᵥ ξ) > 0`, then `NT = {x | 0 < B ⬝ᵥ x}`. -/
theorem lemma4_eigenvector_in_ker_pos {A : Matrix (Fin 2) (Fin 2) ℝ} {B α ξ : Fin 2 → ℝ}
    {mu : ℝ} (hα_ne : α ≠ 0) (hα_eig : A *ᵥ α = mu • α) (hBα : B ⬝ᵥ α = 0)
    (hBξ : 0 < B ⬝ᵥ ξ) (hBAξ : 0 < B ⬝ᵥ (A *ᵥ ξ)) :
    homogNT A B = {x : Fin 2 → ℝ | 0 < B ⬝ᵥ x} := by
  have hli : LinearIndependent ℝ ![α, ξ] :=
    linearIndependent_of_dotProduct_zero_ne hα_ne hBα hBξ.ne'
  have hinv : ∀ y : Fin 2 → ℝ, 0 < B ⬝ᵥ y → 0 < B ⬝ᵥ (A *ᵥ y) := by
    intro y hBy
    obtain ⟨⟨k₂, k₁⟩, hy_eq, _⟩ := fin2_basis_decomp hli y
    dsimp only at hy_eq
    subst hy_eq
    have hk₁ : 0 < k₁ := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hBα, smul_eq_mul, smul_eq_mul,
        mul_zero, zero_add] at hBy
      exact pos_of_mul_pos_left hBy hBξ.le
    rw [mulVec_add, mulVec_smul, mulVec_smul, hα_eig, smul_smul, dotProduct_add, dotProduct_smul,
      dotProduct_smul, hBα, smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
    exact mul_pos hk₁ hBAξ
  ext x
  constructor
  · exact dotProduct_pos_of_mem_homogNT
  · intro hBx
    rw [mem_homogNT_iff]
    intro n
    induction n generalizing x with
    | zero => simpa using hBx
    | succ n ih =>
      rw [pow_succ, ← mulVec_mulVec]
      exact ih (A *ᵥ x) (hinv x hBx)

/-- Lemma 5 (`le:5`, `main.tex:312-318`): if `A` has an eigenvector `α` with `B ⬝ᵥ α = 0`, and
there is `ξ` with `B ⬝ᵥ ξ > 0` and `B ⬝ᵥ (A *ᵥ ξ) ≤ 0`, then `NT = ∅`. -/
theorem lemma5_eigenvector_in_ker_nonpos {A : Matrix (Fin 2) (Fin 2) ℝ} {B α ξ : Fin 2 → ℝ}
    {mu : ℝ} (hα_ne : α ≠ 0) (hα_eig : A *ᵥ α = mu • α) (hBα : B ⬝ᵥ α = 0)
    (hBξ : 0 < B ⬝ᵥ ξ) (hBAξ : B ⬝ᵥ (A *ᵥ ξ) ≤ 0) :
    homogNT A B = ∅ := by
  have hli : LinearIndependent ℝ ![α, ξ] :=
    linearIndependent_of_dotProduct_zero_ne hα_ne hBα hBξ.ne'
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  have hBy : 0 < B ⬝ᵥ y := dotProduct_pos_of_mem_homogNT hy
  have hBAy : 0 < B ⬝ᵥ (A *ᵥ y) := by simpa using (mem_homogNT_iff.mp hy) 1
  obtain ⟨⟨k₁, k₂⟩, hy_eq, _⟩ := fin2_basis_decomp hli y
  dsimp only at hy_eq
  have hk₂ : 0 < k₂ := by
    rw [hy_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, hBα, smul_eq_mul, smul_eq_mul,
      mul_zero, zero_add] at hBy
    exact pos_of_mul_pos_left hBy hBξ.le
  rw [hy_eq, mulVec_add, mulVec_smul, mulVec_smul, hα_eig, smul_smul, dotProduct_add,
    dotProduct_smul, dotProduct_smul, hBα, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hBAy
  exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hk₂.le hBAξ) hBAy

/-- Lemma 6 (`le:6`, `main.tex:320-328`): if `A` has a positive eigenvalue `lam` with eigenvector
`γ` satisfying `0 < B ⬝ᵥ γ`, and a zero eigenvalue with eigenvector `β ≠ 0`, then
`NT = {x | 0 < B ⬝ᵥ x ∧ 0 < B ⬝ᵥ (A *ᵥ x)}`. -/
theorem lemma6_pos_and_zero_eigenvalues {A : Matrix (Fin 2) (Fin 2) ℝ} {B β γ : Fin 2 → ℝ}
    {lam : ℝ} (hlam : 0 < lam) (hβ_ne : β ≠ 0) (hβ_eig : A *ᵥ β = 0)
    (hγ_eig : A *ᵥ γ = lam • γ) (hBγ : 0 < B ⬝ᵥ γ) :
    homogNT A B = {x : Fin 2 → ℝ | 0 < B ⬝ᵥ x ∧ 0 < B ⬝ᵥ (A *ᵥ x)} := by
  have hγ_ne : γ ≠ 0 := ne_zero_of_dotProduct_pos hBγ
  have hli : LinearIndependent ℝ ![β, γ] :=
    linearIndependent_eigenvectors hlam.ne hβ_ne hγ_ne (by simpa using hβ_eig) hγ_eig
  ext x
  constructor
  · intro hx
    exact ⟨dotProduct_pos_of_mem_homogNT hx, by simpa using (mem_homogNT_iff.mp hx) 1⟩
  · rintro ⟨hBx, hBAx⟩
    obtain ⟨⟨k₁, k₂⟩, hx_eq, _⟩ := fin2_basis_decomp hli x
    dsimp only at hx_eq
    have hk₂ : 0 < k₂ := by
      rw [hx_eq, mulVec_add, mulVec_smul, mulVec_smul, hβ_eig, hγ_eig, smul_zero, zero_add,
        smul_smul, dotProduct_smul, smul_eq_mul] at hBAx
      exact pos_of_mul_pos_left (by rwa [mul_assoc] at hBAx) (mul_pos hlam hBγ).le
    rw [mem_homogNT_iff]
    intro n
    cases n with
    | zero => simpa using hBx
    | succ n =>
      rw [hx_eq, mulVec_add, mulVec_smul, mulVec_smul, pow_mulVec_of_eigenvector hγ_eig,
        pow_succ, ← mulVec_mulVec, hβ_eig, mulVec_zero, smul_zero, zero_add, smul_smul,
        dotProduct_smul, smul_eq_mul]
      exact mul_pos (mul_pos hk₂ (pow_pos hlam (n + 1))) hBγ

/-- Lemma 7 (`le:7`, `main.tex:330-337`): if `A` has two distinct positive eigenvalues
`lam₁ > lam₂ > 0` with eigenvectors `β₁, β₂` satisfying `B ⬝ᵥ β₁ > 0` and `B ⬝ᵥ β₂ > 0`, and
`α` satisfies `B ⬝ᵥ α = 0` and `B ⬝ᵥ (A *ᵥ α) > 0`, then
`NT = {k₁ • α + k₂ • β₂ | k₁ ≥ 0, k₂ > 0}`. -/
theorem lemma7_two_distinct_pos_eigenvalues {A : Matrix (Fin 2) (Fin 2) ℝ}
    {B α β₁ β₂ : Fin 2 → ℝ} {lam₁ lam₂ : ℝ} (hlam₂ : 0 < lam₂) (hlam : lam₂ < lam₁)
    (hβ₁_eig : A *ᵥ β₁ = lam₁ • β₁) (hβ₂_eig : A *ᵥ β₂ = lam₂ • β₂)
    (hBβ₁ : 0 < B ⬝ᵥ β₁) (hBβ₂ : 0 < B ⬝ᵥ β₂)
    (hBα : B ⬝ᵥ α = 0) (hBAα : 0 < B ⬝ᵥ (A *ᵥ α)) :
    homogNT A B = halfClosedSector α β₂ := by
  have hlam₁ : 0 < lam₁ := lt_trans hlam₂ hlam
  have hβ₁_ne : β₁ ≠ 0 := ne_zero_of_dotProduct_pos hBβ₁
  have hβ₂_ne : β₂ ≠ 0 := ne_zero_of_dotProduct_pos hBβ₂
  have hα_ne : α ≠ 0 := ne_zero_of_dotProduct_mulVec_pos hBAα
  have hli_β : LinearIndependent ℝ ![β₁, β₂] :=
    linearIndependent_eigenvectors hlam.ne' hβ₁_ne hβ₂_ne hβ₁_eig hβ₂_eig
  have hli_α : LinearIndependent ℝ ![α, β₂] :=
    linearIndependent_of_dotProduct_zero_ne hα_ne hBα hBβ₂.ne'
  obtain ⟨⟨c₁, c₂⟩, hα_eq, _⟩ := fin2_basis_decomp hli_β α
  dsimp only at hα_eq
  have hsum0 : c₁ * (B ⬝ᵥ β₁) + c₂ * (B ⬝ᵥ β₂) = 0 := by
    have h := hBα
    rw [hα_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
    exact h
  have hP_pos : 0 < c₁ * (B ⬝ᵥ β₁) := by
    have hAα : B ⬝ᵥ (A *ᵥ α) = c₁ * (B ⬝ᵥ β₁) * (lam₁ - lam₂) := by
      rw [hα_eq, mulVec_add, mulVec_smul, mulVec_smul, hβ₁_eig, hβ₂_eig, smul_smul, smul_smul,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      linear_combination lam₂ * hsum0
    have hprod : 0 < c₁ * (B ⬝ᵥ β₁) * (lam₁ - lam₂) := hAα ▸ hBAα
    exact pos_of_mul_pos_left hprod (sub_pos.mpr hlam).le
  have hformula : ∀ (k₁ k₂ : ℝ) (n : ℕ),
      B ⬝ᵥ ((A ^ n) *ᵥ (k₁ • α + k₂ • β₂)) =
        k₁ * (c₁ * (B ⬝ᵥ β₁)) * (lam₁ ^ n - lam₂ ^ n) + k₂ * (B ⬝ᵥ β₂) * lam₂ ^ n := by
    intro k₁ k₂ n
    rw [hα_eq, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul, mulVec_add, mulVec_smul,
      mulVec_smul, pow_mulVec_of_eigenvector hβ₁_eig, pow_mulVec_of_eigenvector hβ₂_eig,
      smul_smul, smul_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    linear_combination (k₁ * lam₂ ^ n) * hsum0
  ext x
  obtain ⟨⟨k₁, k₂⟩, hx_eq, _⟩ := fin2_basis_decomp hli_α x
  dsimp only at hx_eq
  subst hx_eq
  rw [mem_homogNT_iff, mem_halfClosedSector_iff]
  constructor
  · intro hx
    have h0 := hx 0
    rw [hformula k₁ k₂ 0, pow_zero, pow_zero, sub_self, mul_zero, zero_add, mul_one] at h0
    have hk₂ : 0 < k₂ := pos_of_mul_pos_left h0 hBβ₂.le
    have hk₁ : 0 ≤ k₁ := by
      by_contra hlt
      push Not at hlt
      have hratio_nonneg : 0 ≤ lam₂ / lam₁ := div_nonneg hlam₂.le hlam₁.le
      have hratio_lt : lam₂ / lam₁ < 1 := (div_lt_one hlam₁).mpr hlam
      have hlim : Tendsto (fun n : ℕ ↦
          k₁ * (c₁ * (B ⬝ᵥ β₁)) * (1 - (lam₂ / lam₁) ^ n) +
            k₂ * (B ⬝ᵥ β₂) * (lam₂ / lam₁) ^ n) atTop (𝓝 (k₁ * (c₁ * (B ⬝ᵥ β₁)))) := by
        have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt
        simpa using
          ((tendsto_const_nhds (x := (1 : ℝ)).sub hpow).const_mul (k₁ * (c₁ * (B ⬝ᵥ β₁)))).add
            (hpow.const_mul (k₂ * (B ⬝ᵥ β₂)))
      have hneg : k₁ * (c₁ * (B ⬝ᵥ β₁)) < 0 := mul_neg_of_neg_of_pos hlt hP_pos
      obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hneg)).exists
      have hpos_div : 0 < B ⬝ᵥ ((A ^ n) *ᵥ (k₁ • α + k₂ • β₂)) / lam₁ ^ n :=
        div_pos (hx n) (pow_pos hlam₁ n)
      rw [hformula k₁ k₂ n, add_div] at hpos_div
      have hrew : k₁ * (c₁ * (B ⬝ᵥ β₁)) * (lam₁ ^ n - lam₂ ^ n) / lam₁ ^ n +
          k₂ * (B ⬝ᵥ β₂) * lam₂ ^ n / lam₁ ^ n =
          k₁ * (c₁ * (B ⬝ᵥ β₁)) * (1 - (lam₂ / lam₁) ^ n) +
            k₂ * (B ⬝ᵥ β₂) * (lam₂ / lam₁) ^ n := by
        have hln0 : lam₁ ^ n ≠ 0 := pow_ne_zero n hlam₁.ne'
        rw [div_pow]
        field_simp [hln0]
      linarith
    exact ⟨k₁, k₂, hk₁, hk₂, rfl⟩
  · rintro ⟨a₁, a₂, ha₁, ha₂, heq⟩
    have huniq := (fin2_basis_decomp hli_α (k₁ • α + k₂ • β₂)).unique
      (y₁ := (k₁, k₂)) (y₂ := (a₁, a₂)) rfl heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj huniq
    intro n
    rw [hformula k₁ k₂ n]
    have hpow_le : lam₂ ^ n ≤ lam₁ ^ n := pow_le_pow_left₀ hlam₂.le hlam.le n
    have hterm1 : 0 ≤ k₁ * (c₁ * (B ⬝ᵥ β₁)) * (lam₁ ^ n - lam₂ ^ n) :=
      mul_nonneg (mul_nonneg ha₁ hP_pos.le) (sub_nonneg.mpr hpow_le)
    have hterm2 : 0 < k₂ * (B ⬝ᵥ β₂) * lam₂ ^ n :=
      mul_pos (mul_pos ha₂ hBβ₂) (pow_pos hlam₂ n)
    linarith

/-- Lemma 8 (`le:8`, `main.tex:339-359`): if `A` has a single positive eigenvalue `lam` of
algebraic multiplicity 2 (`A.charpoly = (X - C lam) ^ 2`), eigenvector `β` with `0 < B ⬝ᵥ β`,
and `α` with `B ⬝ᵥ α = 0` and `0 < B ⬝ᵥ (A *ᵥ α)`, then
`NT = {k₁ • α + k₂ • β | k₁ ≥ 0, k₂ > 0}`. -/
theorem lemma8_repeated_pos_eigenvalue {A : Matrix (Fin 2) (Fin 2) ℝ} {B α β : Fin 2 → ℝ}
    {lam : ℝ} (hlam : 0 < lam) (hchar : A.charpoly = (Polynomial.X - Polynomial.C lam) ^ 2)
    (hβ_eig : A *ᵥ β = lam • β) (hBβ : 0 < B ⬝ᵥ β)
    (hBα : B ⬝ᵥ α = 0) (hBAα : 0 < B ⬝ᵥ (A *ᵥ α)) :
    homogNT A B = halfClosedSector α β := by
  have hα_ne : α ≠ 0 := ne_zero_of_dotProduct_mulVec_pos hBAα
  have hli : LinearIndependent ℝ ![α, β] :=
    linearIndependent_of_dotProduct_zero_ne hα_ne hBα hBβ.ne'
  have hnilp : (A - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2 = 0 := by
    have hch := Matrix.aeval_self_charpoly A
    rw [hchar, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] at hch
    exact hch
  let w : Fin 2 → ℝ := A *ᵥ α - lam • α
  have hw_eig : A *ᵥ w = lam • w := by
    have h1 : (A - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ α = w := by
      simp [w, sub_mulVec, smul_mulVec]
    have h2 : (A - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ w = 0 := by
      rw [← h1, mulVec_mulVec, ← sq, hnilp, zero_mulVec]
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h2
    exact h2
  have hBw : B ⬝ᵥ w = B ⬝ᵥ (A *ᵥ α) := by
    simp [w, dotProduct_sub, dotProduct_smul, hBα]
  have hw_ne : w ≠ 0 := ne_zero_of_dotProduct_pos (hBw ▸ hBAα)
  obtain ⟨⟨c₁, c₂⟩, hw_eq, _⟩ := fin2_basis_decomp hli w
  dsimp only at hw_eq
  have hc₁ : c₁ = 0 := by
    have hstep := congrArg (fun u ↦ A *ᵥ u - lam • u) hw_eq
    rw [hw_eig, sub_self, mulVec_add, mulVec_smul, mulVec_smul, hβ_eig, smul_add, smul_smul,
      smul_smul, smul_smul] at hstep
    have hrew : c₁ • (A *ᵥ α) + (c₂ * lam) • β - ((lam * c₁) • α + (lam * c₂) • β) = c₁ • w := by
      simp only [w, smul_sub, smul_smul, mul_comm lam c₁, mul_comm lam c₂]
      abel
    rw [hrew] at hstep
    exact (smul_eq_zero.mp hstep.symm).resolve_right hw_ne
  rw [hc₁, zero_smul, zero_add] at hw_eq
  have hAα : A *ᵥ α = lam • α + c₂ • β := by
    have : A *ᵥ α - lam • α = c₂ • β := hw_eq
    exact eq_add_of_sub_eq' this
  have hc₂_pos : 0 < c₂ := by
    have h := hBw
    rw [hw_eq, dotProduct_smul, smul_eq_mul] at h
    exact pos_of_mul_pos_left (h.symm ▸ hBAα) hBβ.le
  have hpow_α : ∀ n : ℕ,
      (A ^ n) *ᵥ α = lam ^ n • α + ((n : ℝ) * c₂ * lam ^ n / lam) • β := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_add, mulVec_smul, mulVec_smul, hAα, hβ_eig,
        smul_add, smul_smul, smul_smul, smul_smul, add_assoc, ← add_smul, ← pow_succ]
      congr 2
      have hlam0 : lam ≠ 0 := hlam.ne'
      push_cast
      rw [pow_succ]
      field_simp [hlam0]
      ring
  have hformula : ∀ (k₁ k₂ : ℝ) (n : ℕ),
      B ⬝ᵥ ((A ^ n) *ᵥ (k₁ • α + k₂ • β)) =
        lam ^ n * (B ⬝ᵥ β) * (k₂ + k₁ * (c₂ / lam) * (n : ℝ)) := by
    intro k₁ k₂ n
    rw [mulVec_add, mulVec_smul, mulVec_smul, hpow_α n, pow_mulVec_of_eigenvector hβ_eig,
      smul_add, smul_smul, smul_smul, smul_smul, dotProduct_add, dotProduct_add, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, hBα, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero,
      zero_add]
    ring
  ext x
  obtain ⟨⟨k₁, k₂⟩, hx_eq, _⟩ := fin2_basis_decomp hli x
  dsimp only at hx_eq
  subst hx_eq
  rw [mem_homogNT_iff, mem_halfClosedSector_iff]
  constructor
  · intro hx
    have h0 := hx 0
    rw [hformula k₁ k₂ 0, pow_zero, one_mul, Nat.cast_zero, mul_zero, add_zero] at h0
    have hk₂ : 0 < k₂ := pos_of_mul_pos_right h0 hBβ.le
    have hk₁ : 0 ≤ k₁ := by
      by_contra hlt
      push Not at hlt
      have hslope_pos : 0 < (-k₁) * (c₂ / lam) := mul_pos (neg_pos.mpr hlt) (div_pos hc₂_pos hlam)
      obtain ⟨n, hn⟩ := exists_nat_gt (k₂ / ((-k₁) * (c₂ / lam)))
      have hneg_lin : k₂ + k₁ * (c₂ / lam) * (n : ℝ) < 0 := by
        have hmul : k₂ < (-k₁) * (c₂ / lam) * (n : ℝ) := by
          have := (div_lt_iff₀ hslope_pos).mp hn
          linarith
        linarith
      have hpos := hx n
      rw [hformula k₁ k₂ n] at hpos
      have hneg_all : lam ^ n * (B ⬝ᵥ β) * (k₂ + k₁ * (c₂ / lam) * (n : ℝ)) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (pow_pos hlam n) hBβ) hneg_lin
      linarith
    exact ⟨k₁, k₂, hk₁, hk₂, rfl⟩
  · rintro ⟨a₁, a₂, ha₁, ha₂, heq⟩
    have huniq := (fin2_basis_decomp hli (k₁ • α + k₂ • β)).unique
      (y₁ := (k₁, k₂)) (y₂ := (a₁, a₂)) rfl heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj huniq
    intro n
    rw [hformula k₁ k₂ n]
    have hterm : 0 ≤ k₁ * (c₂ / lam) * (n : ℝ) :=
      mul_nonneg (mul_nonneg ha₁ (div_nonneg hc₂_pos.le hlam.le)) (Nat.cast_nonneg n)
    exact mul_pos (mul_pos (pow_pos hlam n) hBβ) (by linarith)

/-- Lemma 9 (`le:9`, `main.tex:362-377`): if `A` has eigenvalues `lam₁ > 0 > lam₂` with
`|lam₂| ≤ lam₁`, eigenvectors `β₁, β₂` with `B ⬝ᵥ β₁ > 0` and `B ⬝ᵥ β₂ > 0`, and `α` satisfies
`B ⬝ᵥ α = 0` and `B ⬝ᵥ (A *ᵥ α) > 0`, then `NT = openSector α (A⁻¹ *ᵥ α)`. -/
theorem lemma9_pos_neg_eigenvalues_dom_pos {A : Matrix (Fin 2) (Fin 2) ℝ}
    {B α β₁ β₂ : Fin 2 → ℝ} {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : lam₂ < 0)
    (hdom : |lam₂| ≤ lam₁)
    (hβ₁_eig : A *ᵥ β₁ = lam₁ • β₁) (hβ₂_eig : A *ᵥ β₂ = lam₂ • β₂)
    (hBβ₁ : 0 < B ⬝ᵥ β₁) (hBβ₂ : 0 < B ⬝ᵥ β₂)
    (hBα : B ⬝ᵥ α = 0) (hBAα : 0 < B ⬝ᵥ (A *ᵥ α)) :
    homogNT A B = openSector α (A⁻¹ *ᵥ α) := by
  have hβ₁_ne : β₁ ≠ 0 := ne_zero_of_dotProduct_pos hBβ₁
  have hβ₂_ne : β₂ ≠ 0 := ne_zero_of_dotProduct_pos hBβ₂
  have hα_ne : α ≠ 0 := ne_zero_of_dotProduct_mulVec_pos hBAα
  have hli_β : LinearIndependent ℝ ![β₁, β₂] :=
    linearIndependent_eigenvectors (ne_of_gt (lt_trans hlam₂ hlam₁)) hβ₁_ne hβ₂_ne
      hβ₁_eig hβ₂_eig
  have hdet_ne : A.det ≠ 0 := by
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.transpose (Matrix.of ![β₁, β₂])
    have hP_det : P.det = det2 β₁ β₂ := by
      rw [Matrix.det_transpose, det2_eq, Matrix.det_fin_two]
      simp
    have hP_ne : P.det ≠ 0 := by
      rw [hP_det]
      exact (linearIndependent_fin2_iff β₁ β₂).mp hli_β
    have hAP : A * P = P * Matrix.diagonal ![lam₁, lam₂] := by
      ext i j
      rw [Matrix.mul_diagonal]
      revert j
      rw [Fin.forall_fin_two]
      constructor
      · have h := congrFun hβ₁_eig i
        simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h ⊢
        linarith
      · have h := congrFun hβ₂_eig i
        simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h ⊢
        linarith
    have hdet_eq : A.det * P.det = P.det * (lam₁ * lam₂) := by
      have := congrArg Matrix.det hAP
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two] at this
      simpa using this
    intro h0
    rw [h0, zero_mul] at hdet_eq
    exact mul_ne_zero hP_ne (mul_ne_zero hlam₁.ne' hlam₂.ne) hdet_eq.symm
  let αm1 : Fin 2 → ℝ := A⁻¹ *ᵥ α
  have hA_αm1 : A *ᵥ αm1 = α := by
    simp only [αm1, mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet_ne),
      one_mulVec]
  obtain ⟨⟨h₁, h₂⟩, hαm1_eq, _⟩ := fin2_basis_decomp hli_β αm1
  dsimp only at hαm1_eq
  have hα_eq : α = (h₁ * lam₁) • β₁ + (h₂ * lam₂) • β₂ := by
    rw [← hA_αm1, hαm1_eq, mulVec_add, mulVec_smul, mulVec_smul, hβ₁_eig, hβ₂_eig, smul_smul,
      smul_smul]
  have hAα_eq : A *ᵥ α = (h₁ * lam₁ ^ 2) • β₁ + (h₂ * lam₂ ^ 2) • β₂ := by
    rw [hα_eq, mulVec_add, mulVec_smul, mulVec_smul, hβ₁_eig, hβ₂_eig, smul_smul, smul_smul, sq,
      sq, mul_assoc, mul_assoc]
  have hsum0 : h₁ * lam₁ * (B ⬝ᵥ β₁) + h₂ * lam₂ * (B ⬝ᵥ β₂) = 0 := by
    have h := hBα
    rw [hα_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
    exact h
  have hh₁_pos : 0 < h₁ := by
    have hBAα_eq : B ⬝ᵥ (A *ᵥ α) = h₁ * (lam₁ * (lam₁ - lam₂) * (B ⬝ᵥ β₁)) := by
      rw [hAα_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      linear_combination lam₂ * hsum0
    have hfac : 0 < lam₁ * (lam₁ - lam₂) * (B ⬝ᵥ β₁) :=
      mul_pos (mul_pos hlam₁ (sub_pos.mpr (lt_trans hlam₂ hlam₁))) hBβ₁
    exact pos_of_mul_pos_left (hBAα_eq ▸ hBAα) hfac.le
  have hh₂_pos : 0 < h₂ := by
    have hprod_neg : h₂ * (lam₂ * (B ⬝ᵥ β₂)) < 0 := by
      have : h₂ * (lam₂ * (B ⬝ᵥ β₂)) = -(h₁ * lam₁ * (B ⬝ᵥ β₁)) := by linarith
      rw [this]
      exact neg_lt_zero.mpr (mul_pos (mul_pos hh₁_pos hlam₁) hBβ₁)
    have hneg_fac : lam₂ * (B ⬝ᵥ β₂) < 0 := mul_neg_of_neg_of_pos hlam₂ hBβ₂
    exact pos_of_mul_neg_left hprod_neg hneg_fac.le
  have hBαm1_pos : 0 < B ⬝ᵥ αm1 := by
    rw [hαm1_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact add_pos (mul_pos hh₁_pos hBβ₁) (mul_pos hh₂_pos hBβ₂)
  have hli_α : LinearIndependent ℝ ![α, αm1] :=
    linearIndependent_of_dotProduct_zero_ne hα_ne hBα hBαm1_pos.ne'
  have hAα_comb : A *ᵥ α = (lam₁ + lam₂) • α + (-(lam₁ * lam₂)) • αm1 := by
    rw [hAα_eq, hα_eq, hαm1_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsum_nonneg : 0 ≤ lam₁ + lam₂ := by
    rw [abs_of_neg hlam₂] at hdom
    linarith
  have hneg_prod_pos : 0 < -(lam₁ * lam₂) := neg_pos.mpr (mul_neg_of_pos_of_neg hlam₁ hlam₂)
  have hS_inv : ∀ y ∈ openSector α αm1, A *ᵥ y ∈ openSector α αm1 := by
    intro y hy
    obtain ⟨k₁, k₂, hk₁, hk₂, rfl⟩ := mem_openSector_iff.mp hy
    rw [mem_openSector_iff]
    refine ⟨k₂ + k₁ * (lam₁ + lam₂), k₁ * (-(lam₁ * lam₂)), by nlinarith,
      mul_pos hk₁ hneg_prod_pos, ?_⟩
    rw [mulVec_add, mulVec_smul, mulVec_smul, hAα_comb, hA_αm1, smul_add, smul_smul, smul_smul,
      add_smul]
    abel
  have hS_pos : ∀ y ∈ openSector α αm1, 0 < B ⬝ᵥ y := by
    intro y hy
    obtain ⟨k₁, k₂, _, hk₂, rfl⟩ := mem_openSector_iff.mp hy
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hBα, smul_eq_mul, smul_eq_mul,
      mul_zero, zero_add]
    exact mul_pos hk₂ hBαm1_pos
  ext y
  obtain ⟨⟨k₁, k₂⟩, hy_eq, _⟩ := fin2_basis_decomp hli_α y
  dsimp only at hy_eq
  subst hy_eq
  constructor
  · intro hy
    have h0 : 0 < B ⬝ᵥ (k₁ • α + k₂ • αm1) := dotProduct_pos_of_mem_homogNT hy
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hBα, smul_eq_mul, smul_eq_mul,
      mul_zero, zero_add] at h0
    have hk₂ : 0 < k₂ := pos_of_mul_pos_left h0 hBαm1_pos.le
    have h1 : 0 < B ⬝ᵥ (A *ᵥ (k₁ • α + k₂ • αm1)) := by
      simpa using (mem_homogNT_iff.mp hy) 1
    rw [mulVec_add, mulVec_smul, mulVec_smul, hA_αm1, dotProduct_add, dotProduct_smul,
      dotProduct_smul, hBα, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at h1
    have hk₁ : 0 < k₁ := pos_of_mul_pos_left h1 hBAα.le
    exact mem_openSector_iff.mpr ⟨k₁, k₂, hk₁, hk₂, rfl⟩
  · intro hy
    rw [mem_homogNT_iff]
    intro n
    have hpow : ∀ (m : ℕ) (z : Fin 2 → ℝ),
        z ∈ openSector α αm1 → (A ^ m) *ᵥ z ∈ openSector α αm1 := by
      intro m
      induction m with
      | zero => intro z hz; simpa using hz
      | succ m ih =>
        intro z hz
        rw [pow_succ, ← mulVec_mulVec]
        exact ih (A *ᵥ z) (hS_inv z hz)
    exact hS_pos _ (hpow n _ hy)

/-- Lemma 10 (`le:10`, `main.tex:379-397`): if `A` has eigenvalues `lam₁ > 0 > lam₂` with
`lam₁ < |lam₂|` and eigenvectors `β₁, β₂` satisfying `B ⬝ᵥ β₁ > 0` and `B ⬝ᵥ β₂ > 0`, then
`NT = openRay β₁`. -/
theorem lemma10_pos_neg_eigenvalues_dom_neg {A : Matrix (Fin 2) (Fin 2) ℝ}
    {B β₁ β₂ : Fin 2 → ℝ} {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : lam₂ < 0)
    (hdom : lam₁ < |lam₂|)
    (hβ₁_eig : A *ᵥ β₁ = lam₁ • β₁) (hβ₂_eig : A *ᵥ β₂ = lam₂ • β₂)
    (hBβ₁ : 0 < B ⬝ᵥ β₁) (hBβ₂ : 0 < B ⬝ᵥ β₂) :
    homogNT A B = openRay β₁ := by
  have hβ₁_ne : β₁ ≠ 0 := ne_zero_of_dotProduct_pos hBβ₁
  have hβ₂_ne : β₂ ≠ 0 := ne_zero_of_dotProduct_pos hBβ₂
  have hli : LinearIndependent ℝ ![β₁, β₂] :=
    linearIndependent_eigenvectors (ne_of_gt (lt_trans hlam₂ hlam₁)) hβ₁_ne hβ₂_ne
      hβ₁_eig hβ₂_eig
  let r : ℝ := -lam₂
  have hr_pos : 0 < r := neg_pos.mpr hlam₂
  have hlam₁_lt_r : lam₁ < r := by rwa [abs_of_neg hlam₂] at hdom
  ext x
  obtain ⟨⟨k₁, k₂⟩, hx_eq, _⟩ := fin2_basis_decomp hli x
  dsimp only at hx_eq
  subst hx_eq
  rw [mem_homogNT_iff, mem_openRay_iff]
  constructor
  · intro hx
    have hk₂ : k₂ = 0 := by
      by_contra hk₂_ne
      have hratio_nonneg : 0 ≤ lam₁ / r := div_nonneg hlam₁.le hr_pos.le
      have hratio_lt : lam₁ / r < 1 := (div_lt_one hr_pos).mpr hlam₁_lt_r
      have hlim : Tendsto (fun n : ℕ ↦ |k₁ * (B ⬝ᵥ β₁)| * (lam₁ / r) ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt).const_mul
          |k₁ * (B ⬝ᵥ β₁)|
      have hpos_c₂ : 0 < |k₂ * (B ⬝ᵥ β₂)| := abs_pos.mpr (mul_ne_zero hk₂_ne hBβ₂.ne')
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hpos_c₂))
      have hkill : ∀ n : ℕ, N ≤ n → k₂ * lam₂ ^ n * (B ⬝ᵥ β₂) = -(|k₂ * (B ⬝ᵥ β₂)| * r ^ n) →
          False := by
        intro n hn hneg_term
        have hpos_n := hx n
        rw [mulVec_add, mulVec_smul, mulVec_smul, pow_mulVec_of_eigenvector hβ₁_eig,
          pow_mulVec_of_eigenvector hβ₂_eig, smul_smul, smul_smul, dotProduct_add,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hpos_n
        have h1 : k₁ * lam₁ ^ n * (B ⬝ᵥ β₁) ≤ |k₁ * (B ⬝ᵥ β₁)| * lam₁ ^ n := by
          have := le_abs_self (k₁ * (B ⬝ᵥ β₁))
          have hpow_nonneg : 0 ≤ lam₁ ^ n := pow_nonneg hlam₁.le n
          nlinarith
        have h2 : |k₁ * (B ⬝ᵥ β₁)| * lam₁ ^ n < |k₂ * (B ⬝ᵥ β₂)| * r ^ n := by
          have hrn_pos : 0 < r ^ n := pow_pos hr_pos n
          have hlt := hN n hn
          rw [div_pow] at hlt
          have := (mul_lt_mul_iff_left₀ hrn_pos).mpr hlt
          have hcancel : |k₁ * (B ⬝ᵥ β₁)| * (lam₁ ^ n / r ^ n) * r ^ n =
              |k₁ * (B ⬝ᵥ β₁)| * lam₁ ^ n := by
            field_simp [hrn_pos.ne']
          linarith
        linarith
      rcases lt_or_gt_of_ne hk₂_ne with hk₂_neg | hk₂_pos
      · refine hkill (2 * N) (by omega) ?_
        have hlam₂_even : lam₂ ^ (2 * N) = r ^ (2 * N) := by
          rw [show lam₂ = -r by simp [r], neg_pow, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num,
            one_pow, one_mul]
        rw [hlam₂_even, abs_of_neg (mul_neg_of_neg_of_pos hk₂_neg hBβ₂)]
        ring
      · refine hkill (2 * N + 1) (by omega) ?_
        have hlam₂_odd : lam₂ ^ (2 * N + 1) = -(r ^ (2 * N + 1)) := by
          rw [show lam₂ = -r by simp [r], pow_succ, pow_succ, neg_pow, pow_mul,
            show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]
          ring
        rw [hlam₂_odd, abs_of_pos (mul_pos hk₂_pos hBβ₂)]
        ring
    rw [hk₂, zero_smul, add_zero] at hx ⊢
    have h0 := hx 0
    rw [pow_zero, one_mulVec, dotProduct_smul, smul_eq_mul] at h0
    exact ⟨k₁, pos_of_mul_pos_left h0 hBβ₁.le, rfl⟩
  · rintro ⟨k, hk, heq⟩
    have huniq := (fin2_basis_decomp hli (k₁ • β₁ + k₂ • β₂)).unique
      (y₁ := (k₁, k₂)) (y₂ := (k, 0)) rfl
      (show k₁ • β₁ + k₂ • β₂ = k • β₁ + 0 • β₂ by simpa using heq)
    have hk₁ : k₁ = k := congrArg Prod.fst huniq
    have hk₂ : k₂ = 0 := congrArg Prod.snd huniq
    rw [hk₁, hk₂, zero_smul, add_zero]
    intro n
    rw [mulVec_smul, pow_mulVec_of_eigenvector hβ₁_eig, smul_smul, dotProduct_smul, smul_eq_mul]
    exact mul_pos (mul_pos hk (pow_pos hlam₁ n)) hBβ₁

/-! ### Algorithm 1 (`\NTAlg`, `alg:1`, `main.tex:161-184`) and Correctness Theorem -/

/-- Discriminant `tr(A)² - 4 det(A)` of the characteristic polynomial of a `2 × 2` real matrix. -/
def disc2 (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  A.trace ^ 2 - 4 * A.det

/-- Larger real eigenvalue `(tr(A) + √disc2(A)) / 2` (when `0 ≤ disc2 A`). -/
noncomputable def eig1 (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (A.trace + Real.sqrt (disc2 A)) / 2

/-- Smaller real eigenvalue `(tr(A) - √disc2(A)) / 2` (when `0 ≤ disc2 A`). -/
noncomputable def eig2 (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (A.trace - Real.sqrt (disc2 A)) / 2

/-- Explicit oriented vector `α₀ ∈ ℝ² \ {0}` satisfying `B ⬝ᵥ α₀ = 0` and `0 ≤ B ⬝ᵥ (A *ᵥ α₀)`
(Algorithm 1, line 170). -/
noncomputable def kerVec (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 2 → ℝ) : Fin 2 → ℝ := by
  classical
  let v : Fin 2 → ℝ := ![-B 1, B 0]
  exact if 0 ≤ B ⬝ᵥ (A *ᵥ v) then v else -v

/-- Explicit oriented eigenvector `β` for a `2 × 2` matrix `A` and real eigenvalue `lam` with
`0 ≤ B ⬝ᵥ β` (Algorithm 1, lines 177 and 182). -/
noncomputable def eigVecFor (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 2 → ℝ) (lam : ℝ) :
    Fin 2 → ℝ := by
  classical
  let v₁ : Fin 2 → ℝ := ![A 1 1 - lam, -A 1 0]
  let v₂ : Fin 2 → ℝ := ![-A 0 1, A 0 0 - lam]
  let v : Fin 2 → ℝ := if v₁ ≠ 0 then v₁ else v₂
  exact if 0 ≤ B ⬝ᵥ v then v else -v

/-- Algorithm 1 (`\NTAlg`, `alg:1`, `main.tex:161-184`): computes the exact non-termination set
`homogNT A B` of any two-variable single-guard homogeneous linear loop. -/
noncomputable def nonTerminationAlg (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 2 → ℝ) :
    Set (Fin 2 → ℝ) := by
  classical
  exact
    if A = 0 ∨ B = 0 then ∅
    else if disc2 A < 0 ∨ (eig1 A ≤ 0 ∧ eig2 A ≤ 0) then ∅
    else
      let α₀ := kerVec A B
      if B ⬝ᵥ (A *ᵥ α₀) = 0 then
        if 0 < B ⬝ᵥ (A *ᵥ B) then {x : Fin 2 → ℝ | 0 < B ⬝ᵥ x}
        else ∅
      else if eig1 A = 0 ∨ eig2 A = 0 then
        {x : Fin 2 → ℝ | 0 < B ⬝ᵥ x ∧ 0 < B ⬝ᵥ (A *ᵥ x)}
      else if 0 < eig2 A then
        halfClosedSector α₀ (eigVecFor A B (eig2 A))
      else if |eig2 A| ≤ eig1 A then
        openSector α₀ (A⁻¹ *ᵥ α₀)
      else
        openRay (eigVecFor A B (eig1 A))

private lemma eig_quad_zero_of_hasEigenvalue {A : Matrix (Fin 2) (Fin 2) ℝ} {lam : ℝ}
    (h : Module.End.HasEigenvalue (Matrix.toLin' A) lam) :
    lam ^ 2 - A.trace * lam + A.det = 0 := by
  obtain ⟨v, hv_ne, hv_eq⟩ := (hasEigenvalue_toLin'_iff A lam).mp h
  have hch := Matrix.aeval_self_charpoly A
  simp only [Matrix.charpoly_fin_two, map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X,
    Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at hch
  have hv0 : ((A ^ 2 - A.trace • A + A.det • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v) = 0 := by
    have : A ^ 2 - (A.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * A +
        A.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := hch
    rw [smul_mul_assoc, one_mul] at this
    rw [this, zero_mulVec]
  rw [add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
    pow_mulVec_of_eigenvector hv_eq 2, hv_eq, smul_smul] at hv0
  have hcomb : (lam ^ 2 - A.trace * lam + A.det) • v = 0 := by
    rw [add_smul, sub_smul]
    exact hv0
  exact (smul_eq_zero.mp hcomb).resolve_right hv_ne

private lemma eig1_quad {A : Matrix (Fin 2) (Fin 2) ℝ} (hdisc : 0 ≤ disc2 A) :
    eig1 A ^ 2 - A.trace * eig1 A + A.det = 0 := by
  unfold eig1 disc2 at *
  have hsq : Real.sqrt (A.trace ^ 2 - 4 * A.det) ^ 2 = A.trace ^ 2 - 4 * A.det :=
    Real.sq_sqrt hdisc
  nlinarith

private lemma eig2_quad {A : Matrix (Fin 2) (Fin 2) ℝ} (hdisc : 0 ≤ disc2 A) :
    eig2 A ^ 2 - A.trace * eig2 A + A.det = 0 := by
  unfold eig2 disc2 at *
  have hsq : Real.sqrt (A.trace ^ 2 - 4 * A.det) ^ 2 = A.trace ^ 2 - 4 * A.det :=
    Real.sq_sqrt hdisc
  nlinarith

private lemma eig2_le_eig1 (A : Matrix (Fin 2) (Fin 2) ℝ) : eig2 A ≤ eig1 A := by
  unfold eig1 eig2
  have h := Real.sqrt_nonneg (disc2 A)
  linarith

private lemma kerVec_spec {A : Matrix (Fin 2) (Fin 2) ℝ} {B : Fin 2 → ℝ} (hB : B ≠ 0) :
    kerVec A B ≠ 0 ∧ B ⬝ᵥ kerVec A B = 0 ∧ 0 ≤ B ⬝ᵥ (A *ᵥ kerVec A B) := by
  classical
  let v : Fin 2 → ℝ := ![-B 1, B 0]
  have hv_ne : v ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    have h01 := congrFun h0 1
    simp only [v, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply] at h00 h01
    apply hB
    ext i
    fin_cases i <;> simp [neg_eq_zero.mp h00, h01]
  have hBv : B ⬝ᵥ v = 0 := by
    simp only [v, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  unfold kerVec
  dsimp only
  split_ifs with h
  · exact ⟨hv_ne, hBv, h⟩
  · refine ⟨neg_ne_zero.mpr hv_ne, by rw [dotProduct_neg, hBv, neg_zero], ?_⟩
    rw [mulVec_neg, dotProduct_neg]
    linarith

private lemma eigVecFor_eig {A : Matrix (Fin 2) (Fin 2) ℝ} {B : Fin 2 → ℝ} {lam : ℝ}
    (hquad : lam ^ 2 - A.trace * lam + A.det = 0) :
    A *ᵥ eigVecFor A B lam = lam • eigVecFor A B lam := by
  classical
  have htr : A.trace = A 0 0 + A 1 1 := by simp [Matrix.trace, Fin.sum_univ_two]
  have hdet : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  rw [htr, hdet] at hquad
  let v₁ : Fin 2 → ℝ := ![A 1 1 - lam, -A 1 0]
  let v₂ : Fin 2 → ℝ := ![-A 0 1, A 0 0 - lam]
  have hv₁ : A *ᵥ v₁ = lam • v₁ := by
    ext i
    revert i
    rw [Fin.forall_fin_two]
    constructor
    · simp only [v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      linarith
    · simp only [v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      ring
  have hv₂ : A *ᵥ v₂ = lam • v₂ := by
    ext i
    revert i
    rw [Fin.forall_fin_two]
    constructor
    · simp only [v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      linarith
  unfold eigVecFor
  dsimp only
  set v : Fin 2 → ℝ := if v₁ ≠ 0 then v₁ else v₂
  have hv : A *ᵥ v = lam • v := by
    dsimp only [v]
    split_ifs <;> assumption
  split_ifs
  · exact hv
  · rw [mulVec_neg, hv, smul_neg]

private lemma eigVecFor_ne_zero {A : Matrix (Fin 2) (Fin 2) ℝ} {B : Fin 2 → ℝ} {lam : ℝ}
    (hne : A ≠ lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    eigVecFor A B lam ≠ 0 := by
  classical
  let v₁ : Fin 2 → ℝ := ![A 1 1 - lam, -A 1 0]
  let v₂ : Fin 2 → ℝ := ![-A 0 1, A 0 0 - lam]
  unfold eigVecFor
  dsimp only
  set v : Fin 2 → ℝ := if v₁ ≠ 0 then v₁ else v₂
  have hv_ne : v ≠ 0 := by
    dsimp only [v]
    split_ifs with h1
    · exact h1
    · push Not at h1
      intro h2
      apply hne
      have h10 := congrFun h1 0
      have h11 := congrFun h1 1
      have h20 := congrFun h2 0
      have h21 := congrFun h2 1
      simp only [v₁, v₂, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply, sub_eq_zero, neg_eq_zero] at h10 h11 h20 h21
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h10, h11, h20, h21]
  split_ifs
  · exact hv_ne
  · exact neg_ne_zero.mpr hv_ne

private lemma eigVecFor_dotProduct_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 2 → ℝ)
    (lam : ℝ) : 0 ≤ B ⬝ᵥ eigVecFor A B lam := by
  classical
  unfold eigVecFor
  dsimp only
  set v : Fin 2 → ℝ :=
    if (![A 1 1 - lam, -A 1 0] : Fin 2 → ℝ) ≠ 0 then ![A 1 1 - lam, -A 1 0]
    else ![-A 0 1, A 0 0 - lam]
  split_ifs with h
  · exact h
  · rw [dotProduct_neg]
    linarith

private lemma eigVecFor_dotProduct_pos_of_kerVec_pos {A : Matrix (Fin 2) (Fin 2) ℝ} {B : Fin 2 → ℝ}
    {lam : ℝ} (hB : B ≠ 0) (hquad : lam ^ 2 - A.trace * lam + A.det = 0)
    (hBAα : B ⬝ᵥ (A *ᵥ kerVec A B) ≠ 0) :
    0 < B ⬝ᵥ eigVecFor A B lam := by
  have ⟨hα_ne, hBα, _⟩ := kerVec_spec (A := A) hB
  have hne_scalar : A ≠ lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro hsc
    apply hBAα
    have hmul : A *ᵥ kerVec A B = lam • kerVec A B := by
      rw [hsc, smul_mulVec, one_mulVec]
    rw [hmul, dotProduct_smul, hBα, smul_eq_mul, mul_zero]
  have hβ_ne : eigVecFor A B lam ≠ 0 := eigVecFor_ne_zero hne_scalar
  have hβ_eig : A *ᵥ eigVecFor A B lam = lam • eigVecFor A B lam := eigVecFor_eig hquad
  have hnonneg : 0 ≤ B ⬝ᵥ eigVecFor A B lam := eigVecFor_dotProduct_nonneg A B lam
  refine lt_of_le_of_ne hnonneg fun h0 ↦ hBAα ?_
  have hBB : 0 < B ⬝ᵥ B := by
    simp only [dotProduct, Fin.sum_univ_two]
    by_contra h
    push Not at h
    have h0' : B 0 = 0 := by nlinarith [sq_nonneg (B 0), sq_nonneg (B 1)]
    have h1' : B 1 = 0 := by nlinarith [sq_nonneg (B 0), sq_nonneg (B 1)]
    apply hB
    ext i
    fin_cases i <;> simp [h0', h1']
  have hli : LinearIndependent ℝ ![eigVecFor A B lam, B] :=
    linearIndependent_of_dotProduct_zero_ne hβ_ne h0.symm hBB.ne'
  obtain ⟨⟨c₁, c₂⟩, hα_eq, _⟩ := fin2_basis_decomp hli (kerVec A B)
  dsimp only at hα_eq
  have hc₂ : c₂ = 0 := by
    have h := hBα
    rw [hα_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, ← h0, smul_eq_mul, smul_eq_mul,
      mul_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right hBB.ne'
  rw [hα_eq, hc₂, zero_smul, add_zero, mulVec_smul, hβ_eig, smul_smul, dotProduct_smul, ← h0,
    smul_eq_mul, mul_zero]

/-- Theorem (`main.tex:405-414`): Algorithm 1 (`nonTerminationAlg`) computes the exact
non-termination set `homogNT A B` for every `2 × 2` real matrix `A` and guard vector `B`. -/
theorem nonTerminationAlg_correct (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 2 → ℝ) :
    nonTerminationAlg A B = homogNT A B := by
  classical
  unfold nonTerminationAlg
  -- Line 167: A = 0 or B = 0.
  by_cases hAB : A = 0 ∨ B = 0
  · simp only [hAB, ↓reduceIte]
    symm
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    rcases hAB with rfl | rfl
    · have h1 := (mem_homogNT_iff.mp hx) 1
      simp at h1
    · have h0 := dotProduct_pos_of_mem_homogNT hx
      simp at h0
  simp only [hAB, ↓reduceIte]
  -- Line 169: no positive real eigenvalue (Proposition 1, Item 2).
  by_cases hno_pos : disc2 A < 0 ∨ (eig1 A ≤ 0 ∧ eig2 A ≤ 0)
  · simp only [hno_pos, ↓reduceIte]
    symm
    refine homogNT_eq_empty_of_no_pos_eigenvalue A B ?_
    intro hpos
    rw [hasPosRealEigenvalue_iff] at hpos
    obtain ⟨lam, hlam_pos, v, hv_ne, hv_eq⟩ := hpos
    have hlam_eig : Module.End.HasEigenvalue (Matrix.toLin' A) lam :=
      (hasEigenvalue_toLin'_iff A lam).mpr ⟨v, hv_ne, hv_eq⟩
    have hquad := eig_quad_zero_of_hasEigenvalue hlam_eig
    have hdisc_nonneg : 0 ≤ disc2 A := by
      unfold disc2
      nlinarith [sq_nonneg (2 * lam - A.trace)]
    rcases hno_pos with hdisc_neg | ⟨he1, he2⟩
    · linarith
    · have hsq : (2 * lam - A.trace) ^ 2 = Real.sqrt (disc2 A) ^ 2 := by
        rw [Real.sq_sqrt hdisc_nonneg]
        unfold disc2
        nlinarith
      have habs : 2 * lam - A.trace ≤ Real.sqrt (disc2 A) := by
        nlinarith [Real.sqrt_nonneg (disc2 A)]
      unfold eig1 at he1
      linarith
  simp only [hno_pos, ↓reduceIte]
  push Not at hAB hno_pos
  obtain ⟨_, hB_ne⟩ := hAB
  obtain ⟨hdisc_nonneg, hpos_eig⟩ := hno_pos
  obtain ⟨hα_ne, hBα, hBAα_nonneg⟩ := kerVec_spec (A := A) hB_ne
  -- Line 171-173: B A α₀ = 0 (Lemmas 4 and 5).
  by_cases hker_zero : B ⬝ᵥ (A *ᵥ kerVec A B) = 0
  · simp only [hker_zero, ↓reduceIte]
    have hBB : 0 < B ⬝ᵥ B := by
      simp only [dotProduct, Fin.sum_univ_two]
      by_contra h
      push Not at h
      have h0' : B 0 = 0 := by nlinarith [sq_nonneg (B 0), sq_nonneg (B 1)]
      have h1' : B 1 = 0 := by nlinarith [sq_nonneg (B 0), sq_nonneg (B 1)]
      apply hB_ne
      ext i
      fin_cases i <;> simp [h0', h1']
    have hli : LinearIndependent ℝ ![kerVec A B, B] :=
      linearIndependent_of_dotProduct_zero_ne hα_ne hBα hBB.ne'
    obtain ⟨⟨mu, c⟩, hAα_eq, _⟩ := fin2_basis_decomp hli (A *ᵥ kerVec A B)
    dsimp only at hAα_eq
    have hc0 : c = 0 := by
      have h := hker_zero
      rw [hAα_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, hBα, smul_eq_mul, smul_eq_mul,
        mul_zero, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right hBB.ne'
    rw [hc0, zero_smul, add_zero] at hAα_eq
    by_cases hB_pos : 0 < B ⬝ᵥ (A *ᵥ B)
    · simp only [hB_pos, ↓reduceIte]
      exact (lemma4_eigenvector_in_ker_pos hα_ne hAα_eq hBα hBB hB_pos).symm
    · simp only [hB_pos, ↓reduceIte]
      push Not at hB_pos
      exact (lemma5_eigenvector_in_ker_nonpos hα_ne hAα_eq hBα hBB hB_pos).symm
  simp only [hker_zero, ↓reduceIte]
  have hBAα_pos : 0 < B ⬝ᵥ (A *ᵥ kerVec A B) :=
    lt_of_le_of_ne hBAα_nonneg (Ne.symm hker_zero)
  have hquad1 := eig1_quad hdisc_nonneg
  have hquad2 := eig2_quad hdisc_nonneg
  have hβ₁_eig := eigVecFor_eig (B := B) hquad1
  have hβ₂_eig := eigVecFor_eig (B := B) hquad2
  have hBβ₁ := eigVecFor_dotProduct_pos_of_kerVec_pos hB_ne hquad1 hker_zero
  have hBβ₂ := eigVecFor_dotProduct_pos_of_kerVec_pos hB_ne hquad2 hker_zero
  -- Line 175: eig1 A = 0 ∨ eig2 A = 0 (Lemma 6).
  by_cases hzero_eig : eig1 A = 0 ∨ eig2 A = 0
  · simp only [hzero_eig, ↓reduceIte]
    have he1_pos : 0 < eig1 A := by
      have hle := eig2_le_eig1 A
      by_contra hle0
      push Not at hle0
      exact not_lt_of_ge (le_trans hle hle0) (hpos_eig hle0)
    have he2_zero : eig2 A = 0 := by
      rcases hzero_eig with h1 | h2
      · linarith
      · exact h2
    have hquad2' := hquad2
    rw [he2_zero] at hquad2'
    have hA_ne0 : A ≠ (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro hsc
      apply hker_zero
      have hmul : A *ᵥ kerVec A B = 0 := by rw [hsc, zero_smul, zero_mulVec]
      rw [hmul, dotProduct_zero]
    have hβ_ne : eigVecFor A B 0 ≠ 0 := eigVecFor_ne_zero hA_ne0
    have hβ_eig : A *ᵥ eigVecFor A B 0 = 0 := by
      simpa using eigVecFor_eig (B := B) hquad2'
    exact (lemma6_pos_and_zero_eigenvalues he1_pos hβ_ne hβ_eig hβ₁_eig hBβ₁).symm
  simp only [hzero_eig, ↓reduceIte]
  push Not at hzero_eig
  -- Line 178: eig1 A ≥ eig2 A > 0 (Lemmas 7 and 8).
  by_cases hboth_pos : 0 < eig2 A
  · simp only [hboth_pos, ↓reduceIte]
    rcases eq_or_lt_of_le (eig2_le_eig1 A) with heq | hlt
    · -- Repeated eigenvalue: Lemma 8.
      have hsqrt0 : Real.sqrt (disc2 A) = 0 := by
        unfold eig1 eig2 at heq
        linarith
      have hdisc0 : disc2 A = 0 := by
        have := congrArg (· ^ 2) hsqrt0
        rw [Real.sq_sqrt hdisc_nonneg] at this
        simpa using this
      have htr : A.trace = 2 * eig2 A := by
        unfold eig2
        rw [hsqrt0]
        ring
      have hdet : A.det = eig2 A ^ 2 := by
        unfold disc2 at hdisc0
        rw [htr] at hdisc0
        nlinarith
      have hchar : A.charpoly = (Polynomial.X - Polynomial.C (eig2 A)) ^ 2 := by
        rw [Matrix.charpoly_fin_two, htr, hdet]
        simp only [map_mul, map_ofNat, map_pow]
        ring
      exact (lemma8_repeated_pos_eigenvalue hboth_pos hchar hβ₂_eig hBβ₂ hBα hBAα_pos).symm
    · -- Distinct positive eigenvalues: Lemma 7.
      exact (lemma7_two_distinct_pos_eigenvalues hboth_pos hlt hβ₁_eig hβ₂_eig hBβ₁ hBβ₂ hBα
        hBAα_pos).symm
  simp only [hboth_pos, ↓reduceIte]
  push Not at hboth_pos
  have he2_neg : eig2 A < 0 := lt_of_le_of_ne hboth_pos hzero_eig.2
  have he1_pos : 0 < eig1 A := by
    by_contra hle0
    push Not at hle0
    exact not_lt_of_ge hboth_pos (hpos_eig hle0)
  -- Line 181-182: eig1 A > 0 > eig2 A (Lemmas 9 and 10).
  by_cases hdom_pos : |eig2 A| ≤ eig1 A
  · simp only [hdom_pos, ↓reduceIte]
    exact (lemma9_pos_neg_eigenvalues_dom_pos he1_pos he2_neg hdom_pos hβ₁_eig hβ₂_eig hBβ₁ hBβ₂
      hBα hBAα_pos).symm
  · simp only [hdom_pos, ↓reduceIte]
    push Not at hdom_pos
    exact (lemma10_pos_neg_eigenvalues_dom_neg he1_pos he2_neg hdom_pos hβ₁_eig hβ₂_eig hBβ₁
      hBβ₂).symm

/-! ### Example 1 (`main.tex:417-468`) and Non-Vacuity Witnesses -/

/-- Update matrix `A = [[-2, 4], [4, 0]]` of Example 1 (`main.tex:125-136, 428-446`). -/
def example1A : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -2
    | 0, 1 => 4
    | 1, 0 => 4
    | 1, 1 => 0

/-- Guard vector `B = (4, 1)` of Example 1 (`main.tex:132, 441`). -/
def example1B : Fin 2 → ℝ :=
  ![4, 1]

/-- Positive-eigenvalue eigenvector `β = (1, (√17 + 1) / 4)` of Example 1 (`main.tex:466`). -/
noncomputable def example1Beta : Fin 2 → ℝ :=
  ![1, (Real.sqrt 17 + 1) / 4]

/-- Example 1 (`main.tex:417-468`): for `B = (4, 1)` and `A = [[-2, 4], [4, 0]]`, the
non-termination set is the open ray `{k • (1, (√17 + 1) / 4) | k > 0}`. -/
theorem example1_nt : homogNT example1A example1B = openRay example1Beta := by
  let lam₁ : ℝ := -1 + Real.sqrt 17
  let lam₂ : ℝ := -1 - Real.sqrt 17
  let β₂ : Fin 2 → ℝ := ![1, (1 - Real.sqrt 17) / 4]
  have hsq17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hgt4 : (4 : ℝ) < Real.sqrt 17 := by
    have : (4 : ℝ) ^ 2 < Real.sqrt 17 ^ 2 := by rw [hsq17]; norm_num
    nlinarith [Real.sqrt_nonneg 17]
  have hlt5 : Real.sqrt 17 < 5 := by
    have : Real.sqrt 17 ^ 2 < (5 : ℝ) ^ 2 := by rw [hsq17]; norm_num
    nlinarith [Real.sqrt_nonneg 17]
  have hlam₁ : 0 < lam₁ := by simp only [lam₁]; linarith
  have hlam₂ : lam₂ < 0 := by simp only [lam₂]; linarith
  have hdom : lam₁ < |lam₂| := by
    rw [abs_of_neg hlam₂]
    simp only [lam₁, lam₂]
    linarith
  have hβ₁_eig : example1A *ᵥ example1Beta = lam₁ • example1Beta := by
    ext i
    revert i
    rw [Fin.forall_fin_two]
    constructor
    · simp only [example1A, example1Beta, lam₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [example1A, example1Beta, lam₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul]
      nlinarith
  have hβ₂_eig : example1A *ᵥ β₂ = lam₂ • β₂ := by
    ext i
    revert i
    rw [Fin.forall_fin_two]
    constructor
    · simp only [example1A, β₂, lam₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [example1A, β₂, lam₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul]
      nlinarith
  have hBβ₁ : 0 < example1B ⬝ᵥ example1Beta := by
    simp only [example1B, example1Beta, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hBβ₂ : 0 < example1B ⬝ᵥ β₂ := by
    simp only [example1B, β₂, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith
  exact lemma10_pos_neg_eigenvalues_dom_neg hlam₁ hlam₂ hdom hβ₁_eig hβ₂_eig hBβ₁ hBβ₂

/-- Non-vacuity witness showing that `IsSectorBetween`, `HasPosRealEigenvalue`, and
`nonTerminationAlg` are simultaneously inhabited on a concrete non-degenerate two-variable
loop with distinct positive eigenvalues (`A = diag(2, 1)`, `B = (1, 1)`). -/
theorem nonvacuity_two_var_sector_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let B : Fin 2 → ℝ := ![1, 1]
    HasPosRealEigenvalue A ∧
      IsSectorBetween (homogNT A B) ![1, -1] ![0, 1] ∧
      nonTerminationAlg A B = halfClosedSector ![1, -1] ![0, 1] := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let B : Fin 2 → ℝ := ![1, 1]
  have hA_mul : ∀ x : Fin 2 → ℝ, A *ᵥ x = ![2 * x 0, x 1] := by
    intro x
    ext i
    fin_cases i <;> simp [A, Matrix.mulVec_diagonal]
  have hβ₁ : A *ᵥ ![1, 0] = (2 : ℝ) • ![1, 0] := by
    rw [hA_mul]
    ext i
    fin_cases i <;> simp
  have hβ₂ : A *ᵥ ![0, 1] = (1 : ℝ) • ![0, 1] := by
    rw [hA_mul]
    ext i
    fin_cases i <;> simp
  have hBβ₁ : 0 < B ⬝ᵥ ![1, 0] := by simp [B, dotProduct, Fin.sum_univ_two]
  have hBβ₂ : 0 < B ⬝ᵥ ![0, 1] := by simp [B, dotProduct, Fin.sum_univ_two]
  have hBα : B ⬝ᵥ ![1, -1] = 0 := by simp [B, dotProduct, Fin.sum_univ_two]
  have hBAα : 0 < B ⬝ᵥ (A *ᵥ ![1, -1]) := by
    rw [hA_mul]
    simp [B, dotProduct, Fin.sum_univ_two]
  have hNT : homogNT A B = halfClosedSector ![1, -1] ![0, 1] :=
    lemma7_two_distinct_pos_eigenvalues (by norm_num) (by norm_num) hβ₁ hβ₂ hBβ₁ hBβ₂ hBα hBAα
  refine ⟨?_, ?_, ?_⟩
  · rw [hasPosRealEigenvalue_iff]
    exact ⟨2, by norm_num, ![1, 0], by
      intro h0
      have := congrFun h0 0
      simp at this, hβ₁⟩
  · have hu : (![1, -1] : Fin 2 → ℝ) ≠ 0 := by
      intro h0; have := congrFun h0 0; simp at this
    have hv : (![0, 1] : Fin 2 → ℝ) ≠ 0 := by
      intro h0; have := congrFun h0 1; simp at this
    have hli : LinearIndependent ℝ ![(![1, -1] : Fin 2 → ℝ), ![0, 1]] := by
      rw [linearIndependent_fin2_iff, det2_eq]
      norm_num
    rw [isSectorBetween_iff]
    refine ⟨hu, hv, ?_, fun x hx k hk ↦ smul_mem_homogNT hx hk, Or.inl ⟨hli, ?_, ?_⟩⟩
    · intro k hk hk_eq
      have h0 := congrFun hk_eq 0
      simp only [Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero] at h0
      linarith
    · rw [hNT]
      intro x hx
      obtain ⟨k₁, k₂, hk₁, hk₂, rfl⟩ := mem_openSector_iff.mp hx
      exact mem_halfClosedSector_iff.mpr ⟨k₁, k₂, hk₁.le, hk₂, rfl⟩
    · rw [hNT]
      intro x hx
      obtain ⟨k₁, k₂, hk₁, hk₂, rfl⟩ := mem_halfClosedSector_iff.mp hx
      rcases eq_or_lt_of_le hk₁ with rfl | hk₁_pos
      · exact Or.inr (mem_openRay_iff.mpr ⟨k₂, hk₂, by simp⟩)
      · exact Or.inl (Or.inl (mem_openSector_iff.mpr ⟨k₁, k₂, hk₁_pos, hk₂, rfl⟩))
  · rw [nonTerminationAlg_correct, hNT]

end Papers.arxiv_1206_0232
