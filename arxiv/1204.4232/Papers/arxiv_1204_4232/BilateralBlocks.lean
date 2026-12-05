module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Cao, Geng Tian, Bingzhe Hou, "Schauder
   Bases and Operator Theory III: Schauder Spectrums", arXiv:1204.4232v1,
   https://arxiv.org/abs/1204.4232. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_1204_4232.Basic
public import Papers.arxiv_1204_4232.SpectralHelpers

/-!
# Claim 1 Product Bounds and Bilateral Block-Shift Eigenvalue Exclusion

This module formalizes the uniform asymptotic product estimates and the bilateral block-shift
eigenvalue-exclusion criterion used in Section 3.4 of Cao, Tian, and Hou (*Schauder Bases and
Operator Theory III: Schauder Spectrums*, `arXiv:1204.4232v1`):

- Uniform finite-product bounds (`claim1_prod_bounds`, `claim1_prod_bounds_of_ge`) for positive
  sequences converging exponentially fast to a limit `α > 0`.
- Hilbert-space orthogonal block helpers: finite Pythagorean identities, Bessel's inequality for
  orthogonal projections, density vanishing, projection intertwining, basis preservation under
  bounded maps, and gluing of `ι`-indexed orthonormal bases into a global `permOp e σ`.
- Eigenvalue exclusion for bilateral block shifts across `ℤ`-indexed orthogonal invariant blocks
  (`bilateral_recurrence_contradiction`, `exists_permOp_of_bilateral_blocks_empty_pointSpectrum`).

## Main declarations

- `Papers.arxiv_1204_4232.claim1_prod_bounds`,
  `Papers.arxiv_1204_4232.claim1_prod_bounds_of_ge`: uniform asymptotic finite-product bounds.
- `Papers.arxiv_1204_4232.norm_sum_sq_of_pairwise_inner_zero`,
  `Papers.arxiv_1204_4232.bessel_sum_orthogonalProjectionOnto_le`,
  `Papers.arxiv_1204_4232.eq_zero_of_forall_orthogonalProjectionOnto_eq_zero`,
  `Papers.arxiv_1204_4232.orthogonalProjectionOnto_apply_eq_of_map_sub_orthogonal`,
  `Papers.arxiv_1204_4232.exists_permOp_of_indexed_blocks`,
  `Papers.arxiv_1204_4232.map_mem_of_hilbertBasis_mem`: orthogonal block projection and basis
  gluing helpers.
- `Papers.arxiv_1204_4232.bilateral_recurrence_contradiction`,
  `Papers.arxiv_1204_4232.exists_permOp_of_bilateral_blocks_empty_pointSpectrum`: bilateral
  block-shift eigenvalue exclusion.

## Source correspondence

- `main.tex` (Section 3.4, Claim 3.27 at lines 910--916 and bilateral
  block-shift argument at lines 930--1037).

-/

namespace Papers.arxiv_1204_4232

open Filter Function Set Topology
open scoped ENNReal InnerProduct InnerProductSpace

public section

section Claim1AndBilateralBlocks

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 := ha0 x (Finset.mem_insert_self x s)
    have hx1 := ha1 x (Finset.mem_insert_self x s)
    have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, a i ≤ 1 := fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi)
    have hprod : 0 ≤ ∏ i ∈ s, (1 - a i) :=
      Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hs1 i hi)
    have hsum : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs0
    have hih := ih hs0 hs1
    nlinarith

private lemma sum_Ico_half_pow_le (N M : ℕ) (hNM : N ≤ M) :
    ∑ n ∈ Finset.Ico N M, (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNM
  have hstep : ∀ m : ℕ, ∑ n ∈ Finset.Ico N (N + m), (1 / 2 : ℝ) ^ (n + 1) =
      (1 / 2 : ℝ) ^ N - (1 / 2 : ℝ) ^ (N + m) := by
    intro m; induction m with
    | zero => simp
    | succ m ihm =>
      have hs' : Finset.Ico N (N + (m + 1)) = insert (N + m) (Finset.Ico N (N + m)) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hs', Finset.sum_insert (by simp), ihm, ← Nat.add_assoc, pow_succ]
      linarith
  rw [hstep k]; linarith [show 0 ≤ (1 / 2 : ℝ) ^ (N + k) by positivity]

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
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
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- If `α > 0` and `α_seq : ℕ → ℝ` satisfies `α * (1 - 1 / 2 ^ (n + 1)) ≤ α_seq n ≤ α`, then
for every `ε > 0` there is `N : ℕ` such that all finite products `∏ n ∈ Δ, α_seq n` over
indices `n ≥ N` lie in `[(1 - ε) * α ^ Δ.card, (1 + ε) * α ^ Δ.card]`. -/
theorem claim1_prod_bounds {α : ℝ} (hα : 0 < α) {α_seq : ℕ → ℝ}
    (hbound : ∀ n : ℕ, α * (1 - 1 / 2 ^ (n + 1)) ≤ α_seq n ∧ α_seq n ≤ α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ Δ : Finset ℕ, (∀ n ∈ Δ, N ≤ n) →
      (1 - ε) * α ^ Δ.card ≤ ∏ n ∈ Δ, α_seq n ∧
        ∏ n ∈ Δ, α_seq n ≤ (1 + ε) * α ^ Δ.card := by
  have htend : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend).2 ε hε)
  have h1_le : ∀ n : ℕ, (1 : ℝ) / 2 ^ (n + 1) ≤ 1 := fun n ↦ by
    rw [div_le_one (pow_pos (by norm_num) _)]; exact one_le_pow₀ (by norm_num)
  have hpos_seq : ∀ n : ℕ, 0 ≤ α_seq n := fun n ↦
    le_trans (mul_nonneg hα.le (sub_nonneg.mpr (h1_le n))) (hbound n).1
  refine ⟨N, fun Δ hΔ ↦ ⟨?_, ?_⟩⟩
  · have hprod_ge : ∏ n ∈ Δ, (α * (1 - 1 / 2 ^ (n + 1))) ≤ ∏ n ∈ Δ, α_seq n :=
      prod_le_prod_nonneg Δ (fun n _ ↦ mul_nonneg hα.le (sub_nonneg.mpr (h1_le n)))
        (fun n _ ↦ (hbound n).1)
    have hfactor : ∏ n ∈ Δ, (α * (1 - 1 / 2 ^ (n + 1))) =
        α ^ Δ.card * ∏ n ∈ Δ, (1 - (1 / 2 : ℝ) ^ (n + 1)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      exact congrArg _ (Finset.prod_congr rfl fun n _ ↦ by rw [one_div_pow])
    have hsum_le : ∑ n ∈ Δ, (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ N := by
      let M := max N (Δ.sup id + 1)
      have hsub : Δ ⊆ Finset.Ico N M := fun n hn ↦
        Finset.mem_Ico.mpr ⟨hΔ n hn, lt_of_le_of_lt (Finset.le_sup (f := id) hn)
          (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
        (sum_Ico_half_pow_le N M (le_max_left _ _))
    have hbern := one_sub_sum_le_prod_one_sub Δ (a := fun n ↦ (1 / 2 : ℝ) ^ (n + 1))
      (fun _ _ ↦ by positivity) (fun _ _ ↦ pow_le_one₀ (by norm_num) (by norm_num))
    have h1_eps : 1 - ε ≤ ∏ n ∈ Δ, (1 - (1 / 2 : ℝ) ^ (n + 1)) := by linarith [hN N le_rfl]
    calc (1 - ε) * α ^ Δ.card = α ^ Δ.card * (1 - ε) := mul_comm _ _
      _ ≤ α ^ Δ.card * ∏ n ∈ Δ, (1 - (1 / 2 : ℝ) ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left h1_eps (pow_nonneg hα.le _)
      _ = ∏ n ∈ Δ, (α * (1 - 1 / 2 ^ (n + 1))) := hfactor.symm
      _ ≤ ∏ n ∈ Δ, α_seq n := hprod_ge
  · have hprod_le : ∏ n ∈ Δ, α_seq n ≤ α ^ Δ.card :=
      (prod_le_prod_nonneg Δ (fun n _ ↦ hpos_seq n) (fun n _ ↦ (hbound n).2)).trans_eq
        (Finset.prod_const α)
    calc ∏ n ∈ Δ, α_seq n ≤ 1 * α ^ Δ.card := by simpa using hprod_le
      _ ≤ (1 + ε) * α ^ Δ.card := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hα.le _)

/-- Symmetric upper-approximating version of `claim1_prod_bounds` for sequences approaching `α`
from above with `α ≤ α_seq n ≤ α * (1 + 1 / 2 ^ (n + 1))`. -/
theorem claim1_prod_bounds_of_ge {α : ℝ} (hα : 0 < α) {α_seq : ℕ → ℝ}
    (hbound : ∀ n : ℕ, α ≤ α_seq n ∧ α_seq n ≤ α * (1 + 1 / 2 ^ (n + 1)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ Δ : Finset ℕ, (∀ n ∈ Δ, N ≤ n) →
      (1 - ε) * α ^ Δ.card ≤ ∏ n ∈ Δ, α_seq n ∧
        ∏ n ∈ Δ, α_seq n ≤ (1 + ε) * α ^ Δ.card := by
  let δ := ε / (1 + ε)
  have hinv_bound :
      ∀ n : ℕ, α⁻¹ * (1 - 1 / 2 ^ (n + 1)) ≤ (α_seq n)⁻¹ ∧ (α_seq n)⁻¹ ≤ α⁻¹ := by
    intro n
    have hαn_pos : 0 < α_seq n := lt_of_lt_of_le hα (hbound n).1
    refine ⟨?_, inv_anti₀ hα (hbound n).1⟩
    have h1 : (1 - 1 / (2 : ℝ) ^ (n + 1)) * (1 + 1 / (2 : ℝ) ^ (n + 1)) ≤ 1 := by
      nlinarith [sq_nonneg ((1 : ℝ) / 2 ^ (n + 1))]
    have hnn : 0 ≤ α⁻¹ * (1 - 1 / (2 : ℝ) ^ (n + 1)) := by
      have : (1 : ℝ) / 2 ^ (n + 1) ≤ 1 := by
        rw [div_le_one (pow_pos (by norm_num) _)]; exact one_le_pow₀ (by norm_num)
      exact mul_nonneg (inv_nonneg.mpr hα.le) (sub_nonneg.mpr this)
    have h2 : α⁻¹ * (1 - 1 / (2 : ℝ) ^ (n + 1)) * (α * (1 + 1 / (2 : ℝ) ^ (n + 1))) ≤ 1 := by
      calc α⁻¹ * (1 - 1 / (2 : ℝ) ^ (n + 1)) * (α * (1 + 1 / (2 : ℝ) ^ (n + 1)))
          = (α⁻¹ * α) * ((1 - 1 / (2 : ℝ) ^ (n + 1)) * (1 + 1 / (2 : ℝ) ^ (n + 1))) := by ring
        _ ≤ 1 := by rw [inv_mul_cancel₀ hα.ne', one_mul]; exact h1
    rw [inv_eq_one_div (α_seq n), le_div_iff₀ hαn_pos]
    exact (mul_le_mul_of_nonneg_left (hbound n).2 hnn).trans h2
  obtain ⟨N, hN⟩ := claim1_prod_bounds (inv_pos.mpr hα) hinv_bound (by positivity : 0 < δ)
  refine ⟨N, fun Δ hΔ ↦ ⟨?_, ?_⟩⟩
  · have hge : α ^ Δ.card ≤ ∏ n ∈ Δ, α_seq n :=
      (Finset.prod_const α).symm.trans_le
        (prod_le_prod_nonneg Δ (fun _ _ ↦ hα.le) (fun n _ ↦ (hbound n).1))
    calc (1 - ε) * α ^ Δ.card ≤ 1 * α ^ Δ.card :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hα.le _)
      _ ≤ ∏ n ∈ Δ, α_seq n := by simpa using hge
  · have hlow := (hN Δ hΔ).1
    rw [Finset.prod_inv_distrib, inv_pow] at hlow
    have hprod_pos : 0 < ∏ n ∈ Δ, α_seq n :=
      Finset.prod_pos fun n _ ↦ lt_of_lt_of_le hα (hbound n).1
    have h1_sub_δ : 1 - δ = 1 / (1 + ε) := by
      dsimp only [δ]; field_simp [show 1 + ε ≠ 0 by linarith]; ring
    rw [h1_sub_δ, inv_eq_one_div, one_div_mul_one_div,
      inv_eq_one_div (∏ x ∈ Δ, α_seq x)] at hlow
    exact (one_div_le_one_div (show 0 < (1 + ε) * α ^ Δ.card by positivity) hprod_pos).mp hlow

section BilateralShiftExclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pythagorean identity for the squared norm of a finite sum of pairwise orthogonal vectors. -/
lemma norm_sum_sq_of_pairwise_inner_zero {ι : Type*}
    (s : Finset ι) (f : ι → H) (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, f j⟫_ℂ = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_orth : ⟪f a, ∑ i ∈ s, f i⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i hi ↦ horth a (Finset.mem_insert_self a s)
        i (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    simp only [sq]
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (f a) (∑ i ∈ s, f i) ha_orth]
    simp only [← sq]; congr 1
    exact ih (fun i hi j hj hij ↦ horth i (Finset.mem_insert_of_mem hi)
      j (Finset.mem_insert_of_mem hj) hij)

/-- Bessel's inequality for orthogonal projections onto finitely many pairwise orthogonal
complete subspaces `W i` of an inner product space. -/
lemma bessel_sum_orthogonalProjectionOnto_le
    {ι : Type*} (W : ι → Submodule ℂ H) [∀ i, CompleteSpace (W i)]
    (hW_orth : ∀ i j, i ≠ j → ∀ u ∈ W i, ∀ v ∈ W j, ⟪u, v⟫_ℂ = 0)
    (F : Finset ι) (x : H) :
    ∑ i ∈ F, ‖((W i).orthogonalProjectionOnto x : H)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  let p : ι → H := fun i ↦ ((W i).orthogonalProjectionOnto x : H)
  have hortho : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ⟪p i, p j⟫_ℂ = 0 := fun i _ j _ hij ↦
    hW_orth i j hij _ ((W i).orthogonalProjectionOnto x).2 _ ((W j).orthogonalProjectionOnto x).2
  have hnorm_sum := norm_sum_sq_of_pairwise_inner_zero F p hortho
  have horth_rem : ⟪∑ i ∈ F, p i, x - ∑ i ∈ F, p i⟫_ℂ = 0 := by
    rw [sum_inner]; refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hself : ⟪p i, x⟫_ℂ = ⟪p i, p i⟫_ℂ := by
      have hs := Submodule.inner_starProjection_left_eq_right
        (W i) x ((W i).orthogonalProjectionOnto x)
      have hid : (W i).starProjection (p i) = p i :=
        Subtype.ext_iff.mp (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
          ((W i).orthogonalProjectionOnto x))
      rw [hid] at hs; rw [← inner_conj_symm, ← hs, inner_conj_symm]; rfl
    rw [inner_sub_right, hself, inner_sum,
      Finset.sum_eq_single i (fun j hj hji ↦ hortho i hi j hj hji.symm)
        (fun hnot ↦ absurd hi hnot), sub_self]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (∑ i ∈ F, p i) (x - ∑ i ∈ F, p i) horth_rem
  rw [add_sub_cancel] at hpyth; change ∑ i ∈ F, ‖p i‖ ^ 2 ≤ ‖x‖ ^ 2
  nlinarith [sq_nonneg ‖∑ i ∈ F, p i‖, sq_nonneg ‖x - ∑ i ∈ F, p i‖]

/-- If the span of complete subspaces `W i` is dense in `H` and every orthogonal projection of
`x` onto `W i` vanishes, then `x = 0`. -/
lemma eq_zero_of_forall_orthogonalProjectionOnto_eq_zero
    {ι : Type*} (W : ι → Submodule ℂ H) [∀ i, CompleteSpace (W i)]
    (hW_dense : (⨆ i, W i).topologicalClosure = ⊤) {x : H}
    (hproj : ∀ i : ι, ((W i).orthogonalProjectionOnto x : H) = 0) :
    x = 0 := by
  have hker_closed : IsClosed {y : H | ⟪x, y⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hsub_sup : ((⨆ i, W i : Submodule ℂ H) : Set H) ⊆ {y : H | ⟪x, y⟫_ℂ = 0} := by
    intro y hy; rw [SetLike.mem_coe] at hy
    refine Submodule.iSup_induction W (motive := fun z ↦ ⟪x, z⟫_ℂ = 0) hy
      (fun i z hz ↦ ?_) (inner_zero_right x)
      (fun u v hu hv ↦ by rw [inner_add_right, hu, hv, add_zero])
    have hsub := Submodule.sub_starProjection_mem_orthogonal (K := W i) x
    change x - ((W i).orthogonalProjectionOnto x : H) ∈ (W i)ᗮ at hsub
    rw [hproj i, sub_zero] at hsub
    exact (Submodule.mem_orthogonal' (W i) x).mp hsub z hz
  have hx_mem : x ∈ closure ((⨆ i, W i : Submodule ℂ H) : Set H) := by
    rw [← Submodule.topologicalClosure_coe, hW_dense]; trivial
  exact inner_self_eq_zero.mp ((hker_closed.closure_subset_iff.mpr hsub_sup) hx_mem)

/-- Bilateral recurrence contradiction: no nonzero vector `z` can satisfy
`‖A (Pₙ z)‖ = ‖μ‖ * ‖Pₙ₊₁ z‖` for the projections `Pₙ` onto a `ℤ`-indexed dense orthogonal
decomposition into complete subspaces `W n` with a positive lower bound on `W 0` and uniform
asymptotic finite-product bounds `lo`, `hi` around `α > 0` on `W (k + 1)` and `W (-(k + 1))`. -/
lemma bilateral_recurrence_contradiction
    (A : H →L[ℂ] H)
    (W : ℤ → Submodule ℂ H) [∀ n : ℤ, CompleteSpace (W n)]
    (hW_orth : ∀ m n : ℤ, m ≠ n → ∀ u ∈ W m, ∀ v ∈ W n, ⟪u, v⟫_ℂ = 0)
    (hW_dense : (⨆ n : ℤ, W n).topologicalClosure = ⊤)
    {α m₀ : ℝ} (hα : 0 < α) (hm₀ : 0 < m₀)
    (lo hi : ℕ → ℝ) (hlo_pos : ∀ j : ℕ, 0 < lo j) (hlo_hi : ∀ j : ℕ, lo j ≤ hi j)
    (hlo_claim1 : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ Δ : Finset ℕ, (∀ n ∈ Δ, N ≤ n) →
      (1 - ε) * α ^ Δ.card ≤ ∏ n ∈ Δ, lo n ∧ ∏ n ∈ Δ, lo n ≤ (1 + ε) * α ^ Δ.card)
    (hhi_claim1 : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ Δ : Finset ℕ, (∀ n ∈ Δ, N ≤ n) →
      (1 - ε) * α ^ Δ.card ≤ ∏ n ∈ Δ, hi n ∧ ∏ n ∈ Δ, hi n ≤ (1 + ε) * α ^ Δ.card)
    (hW0_bounds : ∀ x ∈ W 0, m₀ * ‖x‖ ≤ ‖A x‖)
    (hWpos_bounds : ∀ (k : ℕ) (x : H), x ∈ W (Int.ofNat (k + 1)) →
      lo k * ‖x‖ ≤ ‖A x‖ ∧ ‖A x‖ ≤ hi k * ‖x‖)
    (hWneg_bounds : ∀ (k : ℕ) (x : H), x ∈ W (Int.negSucc k) →
      lo k * ‖x‖ ≤ ‖A x‖ ∧ ‖A x‖ ≤ hi k * ‖x‖)
    {z : H} (hz0 : z ≠ 0) {μ : ℂ}
    (hstep : ∀ n : ℤ, ‖A ((W n).orthogonalProjectionOnto z : H)‖ =
      ‖μ‖ * ‖((W (n + 1)).orthogonalProjectionOnto z : H)‖) :
    False := by
  let P : ℤ → H → H := fun n x ↦ ((W n).orthogonalProjectionOnto x : H)
  change ∀ n : ℤ, ‖A (P n z)‖ = ‖μ‖ * ‖P (n + 1) z‖ at hstep
  have hhi_pos : ∀ j : ℕ, 0 < hi j := fun j ↦ lt_of_lt_of_le (hlo_pos j) (hlo_hi j)
  have hA_inj_block : ∀ (n : ℤ) (y : H), y ∈ W n → A y = 0 → y = 0 := fun n y hy hAy ↦ by
    cases n with
    | ofNat m => cases m with
      | zero => have h1 := hW0_bounds y hy; rw [hAy, norm_zero] at h1
                exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h1 hm₀)
      | succ k => have h1 := (hWpos_bounds k y hy).1; rw [hAy, norm_zero] at h1
                  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h1 (hlo_pos k))
    | negSucc k => have h1 := (hWneg_bounds k y hy).1; rw [hAy, norm_zero] at h1
                   exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h1 (hlo_pos k))
  have hμ_ne : μ ≠ 0 := by
    rintro rfl; apply hz0
    exact eq_zero_of_forall_orthogonalProjectionOnto_eq_zero W hW_dense fun n ↦
      hA_inj_block n (P n z) ((W n).orthogonalProjectionOnto z).2
        (by rw [← norm_eq_zero, hstep n]; simp)
  have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ_ne
  have hP0_ne : P 0 z ≠ 0 := by
    intro hP0; apply hz0
    refine eq_zero_of_forall_orthogonalProjectionOnto_eq_zero W hW_dense fun n ↦ ?_
    change P n z = 0
    cases n with
    | ofNat m =>
      induction m with
      | zero => exact hP0
      | succ k ih =>
        have h1 := hstep (Int.ofNat k)
        rw [show (Int.ofNat k : ℤ) + 1 = Int.ofNat (k + 1) from rfl, ih, map_zero,
          norm_zero, eq_comm, mul_eq_zero] at h1
        exact norm_eq_zero.mp (h1.resolve_left hμ_pos.ne')
    | negSucc k =>
      induction k with
      | zero =>
        have h1 := hstep (Int.negSucc 0)
        rw [show Int.negSucc 0 + 1 = (0 : ℤ) from rfl, hP0, norm_zero, mul_zero,
          norm_eq_zero] at h1
        exact hA_inj_block _ _ ((W (Int.negSucc 0)).orthogonalProjectionOnto z).2 h1
      | succ k ih =>
        have h1 := hstep (Int.negSucc (k + 1))
        rw [show Int.negSucc (k + 1) + 1 = Int.negSucc k from rfl, ih, norm_zero, mul_zero,
          norm_eq_zero] at h1
        exact hA_inj_block _ _ ((W (Int.negSucc (k + 1))).orthogonalProjectionOnto z).2 h1
  have hgrow₁ : ∀ k : ℕ, (∏ j ∈ Finset.range k, lo j) * (m₀ * ‖P 0 z‖) ≤
      ‖μ‖ ^ (k + 1) * ‖P (Int.ofNat (k + 1)) z‖ := by
    intro k; induction k with
    | zero => simpa [hstep 0] using hW0_bounds (P 0 z) ((W 0).orthogonalProjectionOnto z).2
    | succ k ih =>
      have hstep_k := (hWpos_bounds k (P (Int.ofNat (k + 1)) z)
        ((W (Int.ofNat (k + 1))).orthogonalProjectionOnto z).2).1
      rw [hstep (Int.ofNat (k + 1)),
        show (Int.ofNat (k + 1) : ℤ) + 1 = Int.ofNat (k + 2) from rfl] at hstep_k
      rw [Finset.prod_range_succ]
      calc (∏ j ∈ Finset.range k, lo j) * lo k * (m₀ * ‖P 0 z‖)
          = lo k * ((∏ j ∈ Finset.range k, lo j) * (m₀ * ‖P 0 z‖)) := by ring
        _ ≤ lo k * (‖μ‖ ^ (k + 1) * ‖P (Int.ofNat (k + 1)) z‖) :=
            mul_le_mul_of_nonneg_left ih (hlo_pos k).le
        _ ≤ ‖μ‖ ^ (k + 1) * (‖μ‖ * ‖P (Int.ofNat (k + 2)) z‖) := by
            linarith [mul_le_mul_of_nonneg_left hstep_k (pow_nonneg hμ_pos.le (k + 1))]
        _ = ‖μ‖ ^ (k + 1 + 1) * ‖P (Int.ofNat (k + 2)) z‖ := by rw [pow_succ]; ring
  have hgrow₂ : ∀ k : ℕ, ‖μ‖ ^ (k + 1) * ‖P 0 z‖ ≤
      (∏ j ∈ Finset.range (k + 1), hi j) * ‖P (Int.negSucc k) z‖ := by
    intro k; induction k with
    | zero =>
      have h0 := (hWneg_bounds 0 (P (Int.negSucc 0) z)
        ((W (Int.negSucc 0)).orthogonalProjectionOnto z).2).2
      rw [hstep (Int.negSucc 0), show Int.negSucc 0 + 1 = (0 : ℤ) from rfl] at h0; simpa using h0
    | succ k ih =>
      have hstep_k := (hWneg_bounds (k + 1) (P (Int.negSucc (k + 1)) z)
        ((W (Int.negSucc (k + 1))).orthogonalProjectionOnto z).2).2
      rw [hstep (Int.negSucc (k + 1)),
        show Int.negSucc (k + 1) + 1 = Int.negSucc k from rfl] at hstep_k
      rw [Finset.prod_range_succ]
      calc ‖μ‖ ^ (k + 1 + 1) * ‖P 0 z‖
          = ‖μ‖ * (‖μ‖ ^ (k + 1) * ‖P 0 z‖) := by rw [pow_succ]; ring
        _ ≤ ‖μ‖ * ((∏ j ∈ Finset.range (k + 1), hi j) * ‖P (Int.negSucc k) z‖) :=
            mul_le_mul_of_nonneg_left ih hμ_pos.le
        _ = (∏ j ∈ Finset.range (k + 1), hi j) * (‖μ‖ * ‖P (Int.negSucc k) z‖) := by ring
        _ ≤ (∏ j ∈ Finset.range (k + 1), hi j) * (hi (k + 1) * ‖P (Int.negSucc (k + 1)) z‖) :=
            mul_le_mul_of_nonneg_left hstep_k (Finset.prod_nonneg fun j _ ↦ (hhi_pos j).le)
        _ = (∏ j ∈ Finset.range (k + 1), hi j) * hi (k + 1) * ‖P (Int.negSucc (k + 1)) z‖ := by
            ring
  have hp0 : 0 < ‖P 0 z‖ := norm_pos_iff.mpr hP0_ne
  suffices hseq : ∃ (idx : ℕ → ℤ) (c₀ : ℝ), Function.Injective idx ∧ 0 < c₀ ∧
      ∀ m : ℕ, c₀ ≤ ‖P (idx m) z‖ by
    obtain ⟨idx, c₀, hidx_inj, hc₀, hbound⟩ := hseq
    obtain ⟨M, hM⟩ := exists_nat_gt (‖z‖ ^ 2 / c₀ ^ 2)
    let F : Finset ℤ := (Finset.range M).image idx
    have hlow_sum : (M : ℝ) * c₀ ^ 2 ≤ ∑ n ∈ F, ‖P n z‖ ^ 2 := by
      rw [Finset.sum_image fun a _ b _ hab ↦ hidx_inj hab]
      calc (M : ℝ) * c₀ ^ 2 = ∑ _m ∈ Finset.range M, c₀ ^ 2 := by simp
        _ ≤ ∑ m ∈ Finset.range M, ‖P (idx m) z‖ ^ 2 := Finset.sum_le_sum fun m _ ↦
            sq_le_sq.mpr (by
              rw [abs_of_pos hc₀, abs_of_nonneg (norm_nonneg _)]; exact hbound m)
    have hle_z := bessel_sum_orthogonalProjectionOnto_le W hW_orth F z
    have hlt : ‖z‖ ^ 2 < (M : ℝ) * c₀ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hc₀)).mp hM
    linarith
  by_cases hle_α : ‖μ‖ ≤ α
  · obtain ⟨N, hN⟩ := hlo_claim1 (1 / 2) (by norm_num)
    let PN : ℝ := ∏ j ∈ Finset.range N, lo j
    have hPN : 0 < PN := Finset.prod_pos fun j _ ↦ hlo_pos j
    refine ⟨fun m ↦ Int.ofNat (N + m + 1), (PN * m₀ * ‖P 0 z‖) / (2 * ‖μ‖ ^ (N + 1)),
      fun a b hab ↦ by injection hab with h; omega, by positivity, fun m ↦ ?_⟩
    have hΔ : (1 / 2 : ℝ) * α ^ m ≤ ∏ j ∈ Finset.Ico N (N + m), lo j := by
      have h1 := (hN (Finset.Ico N (N + m)) (fun n hn ↦ (Finset.mem_Ico.mp hn).1)).1
      have hcard : (Finset.Ico N (N + m)).card = m := by simp
      rw [hcard] at h1; linarith
    have hpow_le : ‖μ‖ ^ m ≤ α ^ m := pow_le_pow_left₀ hμ_pos.le hle_α m
    have hstep' := hgrow₁ (N + m)
    rw [← Finset.prod_range_mul_prod_Ico lo (Nat.le_add_right N m)] at hstep'
    have h1 : PN * ((1 / 2 : ℝ) * ‖μ‖ ^ m) * (m₀ * ‖P 0 z‖) ≤
        ‖μ‖ ^ (N + m + 1) * ‖P (Int.ofNat (N + m + 1)) z‖ :=
      le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by nlinarith) hPN.le) (by positivity)) hstep'
    have hexp : ‖μ‖ ^ (N + m + 1) = ‖μ‖ ^ m * ‖μ‖ ^ (N + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hexp] at h1
    have hcancel : (1 / 2 : ℝ) * (PN * m₀ * ‖P 0 z‖) ≤
        ‖μ‖ ^ (N + 1) * ‖P (Int.ofNat (N + m + 1)) z‖ :=
      le_of_mul_le_mul_left (by linarith) (pow_pos hμ_pos m)
    rw [div_le_iff₀ (mul_pos (by norm_num) (pow_pos hμ_pos (N + 1)))]; linarith
  · push Not at hle_α
    obtain ⟨N, hN⟩ := hhi_claim1 (1 / 2) (by norm_num)
    let QN : ℝ := ∏ j ∈ Finset.range N, hi j
    have hQN : 0 < QN := Finset.prod_pos fun j _ ↦ hhi_pos j
    refine ⟨fun m ↦ Int.negSucc (N + m), (2 * ‖μ‖ ^ N * ‖P 0 z‖) / (3 * QN),
      fun a b hab ↦ by injection hab with h; omega, by positivity, fun m ↦ ?_⟩
    have hΔ : ∏ j ∈ Finset.Ico N (N + m + 1), hi j ≤ (3 / 2 : ℝ) * α ^ (m + 1) := by
      have h1 := (hN (Finset.Ico N (N + m + 1)) (fun n hn ↦ (Finset.mem_Ico.mp hn).1)).2
      have hcard : (Finset.Ico N (N + m + 1)).card = m + 1 := by simp; omega
      rw [hcard] at h1; linarith
    have hpow_le : α ^ (m + 1) ≤ ‖μ‖ ^ (m + 1) := pow_le_pow_left₀ hα.le hle_α.le (m + 1)
    have hstep' := hgrow₂ (N + m)
    rw [← Finset.prod_range_mul_prod_Ico hi (m := N) (n := N + m + 1) (by omega)] at hstep'
    have h1 : ‖μ‖ ^ (N + m + 1) * ‖P 0 z‖ ≤
        (QN * ((3 / 2 : ℝ) * ‖μ‖ ^ (m + 1))) * ‖P (Int.negSucc (N + m)) z‖ :=
      le_trans hstep' (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by nlinarith) hQN.le) (norm_nonneg _))
    have hexp : ‖μ‖ ^ (N + m + 1) = ‖μ‖ ^ (m + 1) * ‖μ‖ ^ N := by
      rw [← pow_add]; congr 1; omega
    rw [hexp] at h1
    have hcancel : ‖μ‖ ^ N * ‖P 0 z‖ ≤ QN * (3 / 2 : ℝ) * ‖P (Int.negSucc (N + m)) z‖ :=
      le_of_mul_le_mul_left (by linarith) (pow_pos hμ_pos (m + 1))
    rw [div_le_iff₀ (mul_pos (by norm_num) hQN)]; linarith

/-- If `S : H →L[ℂ] H` sends every vector of an orthonormal basis `b` of `M₁` into a closed
subspace `M₂`, then `S` maps `M₁` into `M₂`. -/
lemma map_mem_of_hilbertBasis_mem
    {M₁ M₂ : Submodule ℂ H} (hM₂ : IsClosed (M₂ : Set H))
    (b : HilbertBasis ℕ ℂ M₁) (S : H →L[ℂ] H) (hb : ∀ k : ℕ, S (b k : H) ∈ M₂)
    {x : H} (hx : x ∈ M₁) : S x ∈ M₂ := by
  have hx' : (⟨x, hx⟩ : M₁) ∈ (Submodule.span ℂ (Set.range b)).topologicalClosure := by
    rw [b.dense_span]; trivial
  have hclo := image_closure_subset_closure_image (S.comp M₁.subtypeL).continuous
    (s := (Submodule.span ℂ (Set.range b) : Set M₁))
  have hx_in : S x ∈
      ((Submodule.span ℂ (Set.range b)).map
        (S.toLinearMap.comp M₁.subtype)).topologicalClosure :=
    closure_mono (Set.image_subset_iff.mpr fun y hy ↦ Submodule.mem_map_of_mem hy)
      (hclo (Set.mem_image_of_mem _ hx'))
  have hmap : (Submodule.span ℂ (Set.range b)).map (S.toLinearMap.comp M₁.subtype) ≤ M₂ := by
    rw [Submodule.map_span_le]; rintro _ ⟨k, rfl⟩; exact hb k
  have hfin := Submodule.topologicalClosure_mono hmap hx_in
  rwa [hM₂.submodule_topologicalClosure_eq] at hfin

section CompleteSpaceH

variable [CompleteSpace H]

/-- Intertwining property of orthogonal projections onto complete subspaces `M₁` and `M₂` when
`S` maps `M₁` into `M₂` and `S†` maps `M₂` into `M₁`. -/
lemma orthogonalProjectionOnto_apply_eq_of_map_sub_orthogonal
    {M₁ M₂ : Submodule ℂ H} [CompleteSpace M₁] [CompleteSpace M₂]
    (S : H →L[ℂ] H) (hS₁ : ∀ x ∈ M₁, S x ∈ M₂) (hS₂ : ∀ y ∈ M₂, (S†) y ∈ M₁) (x : H) :
    (M₂.orthogonalProjectionOnto (S x) : H) = S (M₁.orthogonalProjectionOnto x : H) := by
  let px : H := (M₁.orthogonalProjectionOnto x : H)
  have hSrem : S (x - px) ∈ M₂ᗮ := by
    rw [Submodule.mem_orthogonal']; intro u hu; rw [← ContinuousLinearMap.adjoint_inner_right]
    exact (Submodule.mem_orthogonal' M₁ _).mp (Submodule.sub_starProjection_mem_orthogonal x)
      _ (hS₂ u hu)
  have hsub : (M₂.orthogonalProjectionOnto (S x) : H) - S px ∈ M₂ ⊓ M₂ᗮ := by
    refine ⟨Submodule.sub_mem _ (M₂.orthogonalProjectionOnto (S x)).2
      (hS₁ px (M₁.orthogonalProjectionOnto x).2), ?_⟩
    rw [show (M₂.orthogonalProjectionOnto (S x) : H) - S px =
      -(S x - (M₂.orthogonalProjectionOnto (S x) : H)) + S (x - px) by rw [map_sub]; abel]
    exact Submodule.add_mem _
      (Submodule.neg_mem _ (Submodule.sub_starProjection_mem_orthogonal (S x))) hSrem
  rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hsub

/-- Given a countable nonempty family of pairwise orthogonal subspaces `M i` with dense span in a
complete inner product space `H`, `ℕ`-indexed orthonormal bases `b i` of `M i`, and a bijection
`σ_raw : (ι × ℕ) ≃ (ι × ℕ)`, there exist a global orthonormal basis `e : HilbertBasis ℕ ℂ H` and
bijection `σ : ℕ ≃ ℕ` such that `permOp e σ` induces `σ_raw` on the block basis vectors. -/
lemma exists_permOp_of_indexed_blocks
    {ι : Type*} [Countable ι] [Nonempty ι]
    (M : ι → Submodule ℂ H)
    (hM_orth : ∀ i j, i ≠ j → ∀ u ∈ M i, ∀ v ∈ M j, ⟪u, v⟫_ℂ = 0)
    (hM_dense : (⨆ i, M i).topologicalClosure = ⊤)
    (b : ∀ i, HilbertBasis ℕ ℂ (M i)) (σ_raw : (ι × ℕ) ≃ (ι × ℕ)) :
    ∃ (e : HilbertBasis ℕ ℂ H) (σ : ℕ ≃ ℕ),
      ∀ (i : ι) (k : ℕ),
        permOp e σ ((b i k : M i) : H) =
          ((b (σ_raw (i, k)).1 (σ_raw (i, k)).2 : M _) : H) := by
  let e_fam : (ι × ℕ) → H := fun p ↦ ((b p.1 p.2 : M p.1) : H)
  have hortho : Orthonormal ℂ e_fam := ⟨fun p ↦ (b p.1).orthonormal.1 p.2, fun p q hpq ↦ by
    by_cases hi : p.1 = q.1
    · rcases p with ⟨i, k⟩; rcases q with ⟨i', l⟩; dsimp at hi; subst hi
      simpa [e_fam] using (b i).orthonormal.2 (fun h ↦ hpq (by subst h; rfl))
    · exact hM_orth p.1 q.1 hi _ (b p.1 p.2).2 _ (b q.1 q.2).2⟩
  have hdense_fam : (Submodule.span ℂ (Set.range e_fam)).topologicalClosure = ⊤ := by
    rw [← hM_dense]
    refine le_antisymm
      (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (by
        rintro _ ⟨⟨i, k⟩, rfl⟩; exact subset_closure (Submodule.mem_iSup_of_mem i (b i k).2)))
        (Submodule.isClosed_topologicalClosure _))
      (Submodule.topologicalClosure_minimal _ (iSup_le fun i x hx ↦ ?_)
        (Submodule.isClosed_topologicalClosure _))
    have hx' : (⟨x, hx⟩ : M i) ∈ (Submodule.span ℂ (Set.range (b i))).topologicalClosure := by
      rw [(b i).dense_span]; trivial
    have hmap : (Submodule.span ℂ (Set.range (b i))).map (M i).subtype ≤
        Submodule.span ℂ (Set.range e_fam) := by
      rw [Submodule.map_span_le]; rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨⟨i, k⟩, rfl⟩
    have hclo := image_closure_subset_closure_image (M i).subtypeL.continuous
      (s := (Submodule.span ℂ (Set.range (b i)) : Set (M i)))
    exact Submodule.topologicalClosure_mono hmap
      (closure_mono (Set.image_subset_iff.mpr fun y hy ↦ Submodule.mem_map_of_mem hy)
        (hclo (Set.mem_image_of_mem _ hx')))
  let e_raw : HilbertBasis (ι × ℕ) ℂ H := HilbertBasis.mk hortho hdense_fam.ge
  let τ : ℕ ≃ (ι × ℕ) := Classical.choice (nonempty_equiv_of_countable (α := ℕ) (β := ι × ℕ))
  let e : HilbertBasis ℕ ℂ H := HilbertBasis.mk (e_raw.orthonormal.comp τ τ.injective)
    (by rw [Set.range_comp, τ.surjective.range_eq, Set.image_univ]; exact e_raw.dense_span.ge)
  refine ⟨e, τ.trans (σ_raw.trans τ.symm), fun i k ↦ ?_⟩
  have he1 : ((b i k : M i) : H) = e (τ.symm (i, k)) := by
    dsimp only [e, e_raw, e_fam]; rw [HilbertBasis.coe_mk, HilbertBasis.coe_mk]
    dsimp only [Function.comp_apply]; rw [Equiv.apply_symm_apply]
  rw [he1, permOp_apply_basis]; dsimp only [e, e_raw, e_fam]
  rw [HilbertBasis.coe_mk, HilbertBasis.coe_mk]; dsimp only [Function.comp_apply]
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Given a `ℤ`-indexed orthogonal decomposition `W n` of `H` into closed `A`-invariant
subspaces with `ℕ`-indexed orthonormal bases `b n`, a positive lower bound on `W 0`, and uniform
asymptotic product bounds `lo k ≤ ‖A x‖ / ‖x‖ ≤ hi k` on `W (k + 1)` and `W (-(k + 1))`, the
bilateral block-shift permutation unitary `U = permOp e σ` satisfies `σ_p(U A) = σ_p(A U^*) = ∅`.
-/
theorem exists_permOp_of_bilateral_blocks_empty_pointSpectrum
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (W : ℤ → Submodule ℂ H) (hW_closed : ∀ n : ℤ, IsClosed (W n : Set H))
    (hW_orth : ∀ m n : ℤ, m ≠ n → ∀ u ∈ W m, ∀ v ∈ W n, ⟪u, v⟫_ℂ = 0)
    (hW_dense : (⨆ n : ℤ, W n).topologicalClosure = ⊤)
    (hW_inv : ∀ (n : ℤ) (x : H), x ∈ W n → A x ∈ W n)
    (b : ∀ n : ℤ, HilbertBasis ℕ ℂ (W n))
    {α m₀ : ℝ} (hα : 0 < α) (hm₀ : 0 < m₀)
    (lo hi : ℕ → ℝ) (hlo_pos : ∀ j : ℕ, 0 < lo j) (hlo_hi : ∀ j : ℕ, lo j ≤ hi j)
    (hlo_claim1 : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ Δ : Finset ℕ, (∀ n ∈ Δ, N ≤ n) →
      (1 - ε) * α ^ Δ.card ≤ ∏ n ∈ Δ, lo n ∧ ∏ n ∈ Δ, lo n ≤ (1 + ε) * α ^ Δ.card)
    (hhi_claim1 : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ Δ : Finset ℕ, (∀ n ∈ Δ, N ≤ n) →
      (1 - ε) * α ^ Δ.card ≤ ∏ n ∈ Δ, hi n ∧ ∏ n ∈ Δ, hi n ≤ (1 + ε) * α ^ Δ.card)
    (hW0_bounds : ∀ x ∈ W 0, m₀ * ‖x‖ ≤ ‖A x‖)
    (hWpos_bounds : ∀ (k : ℕ) (x : H), x ∈ W (Int.ofNat (k + 1)) →
      lo k * ‖x‖ ≤ ‖A x‖ ∧ ‖A x‖ ≤ hi k * ‖x‖)
    (hWneg_bounds : ∀ (k : ℕ) (x : H), x ∈ W (Int.negSucc k) →
      lo k * ‖x‖ ≤ ‖A x‖ ∧ ‖A x‖ ≤ hi k * ‖x‖) :
    ∃ (e : HilbertBasis ℕ ℂ H) (σ : ℕ ≃ ℕ),
      (permOp e σ ∘L A).pointSpectrum ℂ = ∅ ∧
      (A ∘L (permOp e σ)†).pointSpectrum ℂ = ∅ := by
  have : ∀ n : ℤ, CompleteSpace (W n) := fun n ↦ (hW_closed n).completeSpace_coe
  let σ_raw : (ℤ × ℕ) ≃ (ℤ × ℕ) := (Equiv.addRight (1 : ℤ)).prodCongr (Equiv.refl ℕ)
  obtain ⟨e, σ, hU_basis⟩ :=
    exists_permOp_of_indexed_blocks W hW_orth hW_dense b σ_raw
  let U : H →L[ℂ] H := permOp e σ
  have hU_unit : U ∈ unitary (H →L[ℂ] H) := permOp_mem_unitary e σ
  have hU_block : ∀ (n : ℤ) (x : H), x ∈ W n → U x ∈ W (n + 1) := fun n _ hx ↦
    map_mem_of_hilbertBasis_mem (hW_closed (n + 1)) (b n) U (fun k ↦ by
      change permOp e σ ((b n k : W n) : H) ∈ W (n + 1); rw [hU_basis]; exact (b (n + 1) k).2) hx
  have hUadj_block : ∀ (n : ℤ) (y : H), y ∈ W (n + 1) → (U†) y ∈ W n := fun n _ hy ↦
    map_mem_of_hilbertBasis_mem (hW_closed n) (b (n + 1)) (U†) (fun k ↦ by
      have hb_step : ((b (n + 1) k : W (n + 1)) : H) = U ((b n k : W n) : H) :=
        (hU_basis n k).symm
      have hadj_b : (U†) (U ((b n k : W n) : H)) = ((b n k : W n) : H) := by
        simpa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using
          DFunLike.congr_fun (Unitary.mem_iff.mp hU_unit).1 ((b n k : W n) : H)
      rw [hb_step, hadj_b]; exact (b n k).2) hy
  let P : ℤ → H → H := fun n x ↦ ((W n).orthogonalProjectionOnto x : H)
  have hP_comm_A : ∀ (n : ℤ) (x : H), P n (A x) = A (P n x) := fun n x ↦
    orthogonalProjectionOnto_apply_eq_of_map_sub_orthogonal A (hW_inv n)
      (fun y hy ↦ by rw [hA.adjoint_eq]; exact hW_inv n y hy) x
  have hP_comm_U : ∀ (n : ℤ) (x : H), P (n + 1) (U x) = U (P n x) := fun n x ↦
    orthogonalProjectionOnto_apply_eq_of_map_sub_orthogonal U (hU_block n) (hUadj_block n) x
  have hnorm_U : ∀ y : H, ‖U y‖ = ‖y‖ := fun y ↦ by
    have hℂ : ⟪U y, U y⟫_ℂ = ⟪y, y⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      have hadj_y : (U†) (U y) = y := by
        simpa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using
          DFunLike.congr_fun (Unitary.mem_iff.mp hU_unit).1 y
      rw [hadj_y]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hℂ
    have hsq : ‖U y‖ ^ 2 = ‖y‖ ^ 2 := Complex.ofReal_inj.mp (by simpa using hℂ)
    nlinarith [norm_nonneg (U y), norm_nonneg y]
  refine ⟨e, σ, ?_, ?_⟩
  · ext μ; simp only [mem_pointSpectrum_iff_exists_ne_zero, mem_empty_iff_false, iff_false,
      not_exists, not_and]
    intro x hx0 hμx
    refine bilateral_recurrence_contradiction A W hW_orth hW_dense hα hm₀ lo hi
      hlo_pos hlo_hi hlo_claim1 hhi_claim1 hW0_bounds hWpos_bounds hWneg_bounds hx0 (μ := μ)
      fun n ↦ ?_
    have h1 : P (n + 1) ((U ∘L A) x) = P (n + 1) (μ • x) := by rw [hμx]
    have hP_smul : P (n + 1) (μ • x) = μ • P (n + 1) x := by
      change ((W (n + 1)).orthogonalProjectionOnto (μ • x) : H) =
        μ • ((W (n + 1)).orthogonalProjectionOnto x : H); rw [map_smul, Submodule.coe_smul]
    rw [ContinuousLinearMap.comp_apply, hP_comm_U, hP_comm_A, hP_smul] at h1
    calc ‖A (P n x)‖ = ‖U (A (P n x))‖ := (hnorm_U _).symm
      _ = ‖μ • P (n + 1) x‖ := by rw [h1]
      _ = ‖μ‖ * ‖P (n + 1) x‖ := norm_smul μ _
  · ext μ; simp only [mem_pointSpectrum_iff_exists_ne_zero, mem_empty_iff_false, iff_false,
      not_exists, not_and]
    intro y hy0 hμy
    let z : H := (U†) y
    have hUz : U z = y := by
      simpa [z, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using
        DFunLike.congr_fun (Unitary.mem_iff.mp hU_unit).2 y
    have hz0 : z ≠ 0 := fun hz ↦ hy0 (by rw [← hUz, hz, map_zero])
    have hAz : A z = μ • U z := by rw [hUz]; exact hμy
    let W' : ℤ → Submodule ℂ H := fun n ↦ W (-n)
    have : ∀ n : ℤ, CompleteSpace (W' n) := fun n ↦ (hW_closed (-n)).completeSpace_coe
    have hW'_dense : (⨆ n : ℤ, W' n).topologicalClosure = ⊤ := by
      have heq : (⨆ n : ℤ, W' n) = ⨆ n : ℤ, W n := (Equiv.neg ℤ).iSup_comp; rw [heq, hW_dense]
    refine bilateral_recurrence_contradiction A W'
      (fun m n hmn ↦ hW_orth (-m) (-n) (fun h ↦ hmn (neg_injective h))) hW'_dense hα hm₀ lo hi
      hlo_pos hlo_hi hlo_claim1 hhi_claim1 hW0_bounds
      (fun k x hx ↦ hWneg_bounds k x hx) (fun k x hx ↦ hWpos_bounds k x hx) hz0 (μ := μ)
      fun n ↦ ?_
    have h1 : P (-n) (A z) = P (-n) (μ • U z) := by rw [hAz]
    have hP_smul : P (-n) (μ • U z) = μ • P (-n) (U z) := by
      change ((W (-n)).orthogonalProjectionOnto (μ • U z) : H) =
        μ • ((W (-n)).orthogonalProjectionOnto (U z) : H); rw [map_smul, Submodule.coe_smul]
    have hstep_n : P (-n) (U z) = U (P (-(n + 1)) z) := by
      have h := hP_comm_U (-(n + 1)) z; rwa [show -(n + 1) + 1 = -n by ring] at h
    rw [hP_comm_A, hP_smul, hstep_n] at h1
    change ‖A (P (-n) z)‖ = ‖μ‖ * ‖P (-(n + 1)) z‖
    calc ‖A (P (-n) z)‖ = ‖μ • U (P (-(n + 1)) z)‖ := congrArg norm h1
      _ = ‖μ‖ * ‖U (P (-(n + 1)) z)‖ := norm_smul μ _
      _ = ‖μ‖ * ‖P (-(n + 1)) z‖ := by rw [hnorm_U]

end CompleteSpaceH

end BilateralShiftExclusion

end Claim1AndBilateralBlocks

end

end Papers.arxiv_1204_4232
