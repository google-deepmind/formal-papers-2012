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

public import Papers.arxiv_1204_4232.Basic
public import Papers.arxiv_1204_4232.UnitarySpreads

/-!
# Permutation Unitary Spreads and Orthogonal Direct-Sum Block Gluing

This module formalizes Lemma 3.15 of Cao, Tian, and Hou (*Schauder Bases and Operator Theory III:
Schauder Spectrums*, `arXiv:1204.4232v1`), showing that every permutation of `ℕ` induces a unitary
spread, together with an orthogonal direct-sum gluing construction used across Sections 3.3 and 3.4:

- Greedy strictly monotone partition of `ℕ` decomposing any bijection `σ : ℕ ≃ ℕ` into countably
  many infinite subsets `A n` on each of which `σ` is strictly increasing.
- Every basis permutation unitary operator `permOp e σ` is a unitary spread
  (`isUnitarySpread_permOp`, Lemma 3.15), and hence so is the
  bilateral shift (`isUnitarySpread_bilateralShiftOp`).
- Countable orthogonal direct sums of basis-permuting unitary spreads glue into a single global
  permutation unitary spread (`exists_permOp_of_orthogonal_blocks`,
  `isUnitarySpread_of_orthogonal_blocks`).

## Main declarations

- `Papers.arxiv_1204_4232.isUnitarySpread_permOp`: Lemma 3.15 (every bijection on `ℕ` induces a
  unitary spread).
- `Papers.arxiv_1204_4232.isUnitarySpread_bilateralShiftOp`: the bilateral shift is a unitary
  spread.
- `Papers.arxiv_1204_4232.exists_permOp_of_orthogonal_blocks`,
  `Papers.arxiv_1204_4232.isUnitarySpread_of_orthogonal_blocks`: orthogonal direct-sum gluing
  of block permutation unitary spreads.

## Source correspondence

- `main.tex` (Section 3.2, Lemma 3.15, lines 418--421; Section 3.3,
  lines 647--667, 811--815; Section 3.4, lines 937--942, 1085--1089).

-/

namespace Papers.arxiv_1204_4232

open Filter Function Set Topology
open scoped ENNReal InnerProduct InnerProductSpace

public section

section BijectionUnitarySpreadAndOrthogonalGlue

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private noncomputable def greedySkip (R : Set ℕ) (prev : ℕ) : ℕ :=
  sInf {m ∈ R | prev < m}

private lemma greedySkip_mem_and_gt {R : Set ℕ} (hR : R.Infinite) (prev : ℕ) :
    greedySkip R prev ∈ R ∧ prev < greedySkip R prev := by
  have hne : {m ∈ R | prev < m}.Nonempty := by
    have hdiff : (R \ {m : ℕ | m ≤ prev}).Infinite := hR.sdiff (Set.finite_le_nat prev)
    obtain ⟨m, hmR, hmnot⟩ := hdiff.nonempty
    exact ⟨m, hmR, not_le.mp hmnot⟩
  exact Nat.sInf_mem hne

private noncomputable def greedyNext (σ : ℕ ≃ ℕ) (R : Set ℕ) (prev : ℕ) : ℕ :=
  sInf {m ∈ R | greedySkip R prev < m ∧ σ prev < σ m}

private lemma greedyNext_spec (σ : ℕ ≃ ℕ) {R : Set ℕ} (hR : R.Infinite) (prev : ℕ) :
    greedyNext σ R prev ∈ R ∧
      greedySkip R prev < greedyNext σ R prev ∧
      σ prev < σ (greedyNext σ R prev) := by
  have hne : {m ∈ R | greedySkip R prev < m ∧ σ prev < σ m}.Nonempty := by
    let F₁ : Set ℕ := {m : ℕ | m ≤ greedySkip R prev}
    let F₂ : Set ℕ := σ ⁻¹' {y : ℕ | y ≤ σ prev}
    have hfin : (F₁ ∪ F₂).Finite :=
      (Set.finite_le_nat _).union ((Set.finite_le_nat _).preimage σ.injective.injOn)
    obtain ⟨m, hmR, hmnot⟩ := (hR.sdiff hfin).nonempty
    simp only [F₁, F₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or, not_le] at hmnot
    exact ⟨m, hmR, hmnot.1, hmnot.2⟩
  exact Nat.sInf_mem hne

private noncomputable def greedySeq (σ : ℕ ≃ ℕ) (R : Set ℕ) : ℕ → ℕ
  | 0 => sInf R
  | k + 1 => greedyNext σ R (greedySeq σ R k)

private lemma greedySeq_mem (σ : ℕ ≃ ℕ) {R : Set ℕ} (hR : R.Infinite) (k : ℕ) :
    greedySeq σ R k ∈ R := by
  cases k with
  | zero => exact Nat.sInf_mem hR.nonempty
  | succ k => exact (greedyNext_spec σ hR (greedySeq σ R k)).1

private lemma greedySeq_strictMono (σ : ℕ ≃ ℕ) {R : Set ℕ} (hR : R.Infinite) :
    StrictMono (greedySeq σ R) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have h1 := (greedySkip_mem_and_gt hR (greedySeq σ R k)).2
  have h2 := (greedyNext_spec σ hR (greedySeq σ R k)).2.1
  exact lt_trans h1 h2

private lemma comp_greedySeq_strictMono (σ : ℕ ≃ ℕ) {R : Set ℕ} (hR : R.Infinite) :
    StrictMono (σ ∘ greedySeq σ R) :=
  strictMono_nat_of_lt_succ fun k ↦ (greedyNext_spec σ hR (greedySeq σ R k)).2.2

private lemma diff_range_greedySeq_infinite (σ : ℕ ≃ ℕ) {R : Set ℕ} (hR : R.Infinite) :
    (R \ Set.range (greedySeq σ R)).Infinite := by
  let g : ℕ → ℕ := fun k ↦ greedySkip R (greedySeq σ R k)
  have hg_mono : StrictMono g := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have h1 := (greedyNext_spec σ hR (greedySeq σ R k)).2.1
    have h2 := (greedySkip_mem_and_gt hR (greedySeq σ R (k + 1))).2
    exact lt_trans h1 h2
  have hg_sub : Set.range g ⊆ R \ Set.range (greedySeq σ R) := by
    rintro _ ⟨k, rfl⟩
    refine ⟨(greedySkip_mem_and_gt hR (greedySeq σ R k)).1, ?_⟩
    rintro ⟨j, hj⟩
    have h1 : greedySeq σ R k < g k := (greedySkip_mem_and_gt hR (greedySeq σ R k)).2
    have h2 : g k < greedySeq σ R (k + 1) := (greedyNext_spec σ hR (greedySeq σ R k)).2.1
    rcases le_or_gt j k with hle | hgt
    · have hle' : greedySeq σ R j ≤ greedySeq σ R k :=
        (greedySeq_strictMono σ hR).monotone hle
      omega
    · have hle' : greedySeq σ R (k + 1) ≤ greedySeq σ R j :=
        (greedySeq_strictMono σ hR).monotone (Nat.succ_le_of_lt hgt)
      omega
  exact (Set.infinite_range_of_injective hg_mono.injective).mono hg_sub

private noncomputable def greedyRem (σ : ℕ ≃ ℕ) : ℕ → Set ℕ
  | 0 => Set.univ
  | n + 1 => greedyRem σ n \ Set.range (greedySeq σ (greedyRem σ n))

private noncomputable def greedyPart (σ : ℕ ≃ ℕ) (n : ℕ) : Set ℕ :=
  Set.range (greedySeq σ (greedyRem σ n))

private lemma greedyRem_infinite (σ : ℕ ≃ ℕ) (n : ℕ) : (greedyRem σ n).Infinite := by
  induction n with
  | zero => exact Set.infinite_univ
  | succ n ih => exact diff_range_greedySeq_infinite σ ih

private lemma greedyPart_infinite (σ : ℕ ≃ ℕ) (n : ℕ) : (greedyPart σ n).Infinite :=
  Set.infinite_range_of_injective (greedySeq_strictMono σ (greedyRem_infinite σ n)).injective

private lemma greedyPart_subset_greedyRem (σ : ℕ ≃ ℕ) (n : ℕ) :
    greedyPart σ n ⊆ greedyRem σ n := by
  rintro _ ⟨k, rfl⟩
  exact greedySeq_mem σ (greedyRem_infinite σ n) k

private lemma greedyRem_antitone (σ : ℕ ≃ ℕ) : Antitone (greedyRem σ) :=
  antitone_nat_of_succ_le fun _ ↦ Set.sdiff_subset

private lemma greedyPart_pairwise_disjoint (σ : ℕ ≃ ℕ) :
    Pairwise (Disjoint on greedyPart σ) := by
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · rw [Function.onFun, Set.disjoint_left]
    intro x hxm hxn
    have hsub : greedyPart σ n ⊆ greedyRem σ (m + 1) :=
      (greedyPart_subset_greedyRem σ n).trans (greedyRem_antitone σ (Nat.succ_le_of_lt hlt))
    exact (hsub hxn).2 hxm
  · rw [Function.onFun, Set.disjoint_left]
    intro x hxm hxn
    have hsub : greedyPart σ m ⊆ greedyRem σ (n + 1) :=
      (greedyPart_subset_greedyRem σ m).trans (greedyRem_antitone σ (Nat.succ_le_of_lt hgt))
    exact (hsub hxm).2 hxn

private lemma greedyPart_strictMonoOn (σ : ℕ ≃ ℕ) (n : ℕ) :
    StrictMonoOn σ (greedyPart σ n) := by
  rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hlt
  have hjk : j < k := (greedySeq_strictMono σ (greedyRem_infinite σ n)).lt_iff_lt.mp hlt
  exact comp_greedySeq_strictMono σ (greedyRem_infinite σ n) hjk

private lemma le_sInf_greedyRem (σ : ℕ ≃ ℕ) (n : ℕ) : n ≤ sInf (greedyRem σ n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hmem0 : sInf (greedyRem σ n) ∈ greedyPart σ n := ⟨0, rfl⟩
    have hnot : sInf (greedyRem σ n) ∉ greedyRem σ (n + 1) := fun h ↦ h.2 hmem0
    have hmem1 : sInf (greedyRem σ (n + 1)) ∈ greedyRem σ (n + 1) :=
      Nat.sInf_mem (greedyRem_infinite σ (n + 1)).nonempty
    have hle : sInf (greedyRem σ n) ≤ sInf (greedyRem σ (n + 1)) :=
      Nat.sInf_le (greedyRem_antitone σ (Nat.le_succ n) hmem1)
    have hne : sInf (greedyRem σ n) ≠ sInf (greedyRem σ (n + 1)) := fun h ↦ hnot (h ▸ hmem1)
    omega

private lemma iUnion_greedyPart_eq_univ (σ : ℕ ≃ ℕ) : (⋃ n : ℕ, greedyPart σ n) = Set.univ := by
  ext m
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  have hnot_rem : m ∉ greedyRem σ (m + 1) := by
    intro hmem
    have h1 := le_sInf_greedyRem σ (m + 1)
    have h2 := Nat.sInf_le hmem
    omega
  suffices h : ∀ k : ℕ, m ∉ greedyRem σ k → ∃ n < k, m ∈ greedyPart σ n from
    let ⟨n, _, hn⟩ := h (m + 1) hnot_rem
    ⟨n, hn⟩
  intro k
  induction k with
  | zero => intro h0; exact absurd trivial h0
  | succ k ih =>
    intro hk
    by_cases hpart : m ∈ greedyPart σ k
    · exact ⟨k, Nat.lt_succ_self k, hpart⟩
    · have hnotk : m ∉ greedyRem σ k := fun hrem ↦ hk ⟨hrem, hpart⟩
      obtain ⟨n, hnk, hn⟩ := ih hnotk
      exact ⟨n, Nat.lt_succ_of_lt hnk, hn⟩

private lemma nth_image_of_strictMonoOn {A : Set ℕ} (hA : A.Infinite) {f : ℕ → ℕ}
    (hf : StrictMonoOn f A) (k : ℕ) :
    Nat.nth (· ∈ f '' A) k = f (Nat.nth (· ∈ A) k) := by
  classical
  let g : ℕ → ℕ := fun j ↦ f (Nat.nth (· ∈ A) j)
  have hg : StrictMono g := fun i j hij ↦
    hf (Nat.nth_mem_of_infinite hA i) (Nat.nth_mem_of_infinite hA j) (Nat.nth_strictMono hA hij)
  have hrange : Set.range g = f '' A := by
    ext y
    simp only [g, Set.mem_range, Set.mem_image]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨Nat.nth (· ∈ A) j, Nat.nth_mem_of_infinite hA j, hj⟩,
      fun ⟨x, hx, hy⟩ ↦ ⟨Nat.count (· ∈ A) x, by rw [Nat.nth_count hx, hy]⟩⟩
  exact nth_eq_of_strictMono hg hrange k

section CompleteBijectionSpread

variable [CompleteSpace H]

/-- **Lemma 3.15**: Every bijection `σ : ℕ ≃ ℕ`
induces a unitary spread `permOp e σ` relative to any `ℕ`-indexed Hilbert basis `e`. -/
theorem isUnitarySpread_permOp (e : HilbertBasis ℕ ℂ H) (σ : ℕ ≃ ℕ) :
    IsUnitarySpread (permOp e σ) := by
  classical
  let A : ℕ → Set ℕ := greedyPart σ
  let B : ℕ → Set ℕ := fun n ↦ σ '' (A n)
  have hA : ∀ n : ℕ, (A n).Infinite := greedyPart_infinite σ
  have hB : ∀ n : ℕ, (B n).Infinite := fun n ↦ (hA n).image σ.injective.injOn
  rw [isUnitarySpread_iff]
  refine ⟨permOp_mem_unitary e σ, e, A, B, fun n ↦ ⟨hA n, hB n⟩, fun x ↦ ?_⟩
  let S : ℕ → H →L[ℂ] H := fun N ↦ ∑ n ∈ Finset.range N, spreadCLM e (A n) (B n)
  have hS_basis : ∀ (N m : ℕ),
      S N (e m) = if m ∈ ⋃ n ∈ Finset.range N, A n then e (σ m) else 0 := by
    intro N m
    simp only [S, sum_apply, Set.mem_iUnion, Finset.mem_range]
    by_cases hex : ∃ n, ∃ (_ : n < N), m ∈ A n
    · obtain ⟨n₀, hn₀N, hm₀⟩ := hex
      rw [ite_eq_left ⟨n₀, hn₀N, hm₀⟩, Finset.sum_eq_single n₀]
      · have hnth : Nat.nth (· ∈ A n₀) (Nat.count (· ∈ A n₀) m) = m := Nat.nth_count hm₀
        calc spreadCLM e (A n₀) (B n₀) (e m)
            = spreadCLM e (A n₀) (B n₀)
                (e (Nat.nth (· ∈ A n₀) (Nat.count (· ∈ A n₀) m))) := by rw [hnth]
          _ = e (Nat.nth (· ∈ B n₀) (Nat.count (· ∈ A n₀) m)) :=
              spreadCLM_apply_nth e (hA n₀) (hB n₀) _
          _ = e (σ (Nat.nth (· ∈ A n₀) (Nat.count (· ∈ A n₀) m))) := by
              rw [nth_image_of_strictMonoOn (hA n₀) (greedyPart_strictMonoOn σ n₀)]
          _ = e (σ m) := by rw [hnth]
      · intro n _ hnn₀
        have hnot : m ∉ A n := fun hm ↦
          Set.disjoint_left.mp (greedyPart_pairwise_disjoint σ hnn₀) hm hm₀
        exact spreadCLM_apply_notMem e (hA n) (hB n) hnot
      · intro hnot
        exact absurd (Finset.mem_range.mpr hn₀N) hnot
    · rw [ite_eq_right hex]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hnot : m ∉ A n := fun hm ↦ hex ⟨n, Finset.mem_range.mp hn, hm⟩
      exact spreadCLM_apply_notMem e (hA n) (hB n) hnot
  have hS_norm : ∀ N : ℕ, ‖S N‖ ≤ 1 := by
    intro N
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [one_mul]
    have hsum : Tendsto (fun M ↦ ∑ m ∈ Finset.range M, e.repr z m • S N (e m))
        atTop (𝓝 (S N z)) := by
      have h1 := (S N).hasSum (e.hasSum_repr z)
      simpa only [map_smul] using h1.tendsto_sum_nat
    have hnorm_lim : Tendsto (fun M ↦ ‖∑ m ∈ Finset.range M, e.repr z m • S N (e m)‖ ^ 2)
        atTop (𝓝 (‖S N z‖ ^ 2)) :=
      (continuous_norm.pow 2).continuousAt.tendsto.comp hsum
    have hparseval : Tendsto (fun M ↦ ∑ m ∈ Finset.range M, ‖e.repr z m‖ ^ 2)
        atTop (𝓝 (‖z‖ ^ 2)) := by
      have hp := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (e.repr z)
      simpa [Real.rpow_two, e.repr.norm_map z] using hp.tendsto_sum_nat
    have hle_M : ∀ M : ℕ, ‖∑ m ∈ Finset.range M, e.repr z m • S N (e m)‖ ^ 2 ≤
        ∑ m ∈ Finset.range M, ‖e.repr z m‖ ^ 2 := by
      intro M
      let U : Set ℕ := ⋃ n ∈ Finset.range N, A n
      have hpyth : ‖∑ m ∈ Finset.range M, e.repr z m • S N (e m)‖ ^ 2 =
          ∑ m ∈ Finset.range M, ‖e.repr z m • S N (e m)‖ ^ 2 := by
        induction Finset.range M using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have ha_orth : ⟪e.repr z a • S N (e a), ∑ m ∈ s, e.repr z m • S N (e m)⟫_ℂ = 0 := by
            rw [inner_sum]
            refine Finset.sum_eq_zero fun m hm ↦ ?_
            by_cases ha' : a ∈ U <;> by_cases hm' : m ∈ U
            · have ham : a ≠ m := fun h ↦ ha (h ▸ hm)
              rw [hS_basis N a, hS_basis N m, ite_eq_left ha', ite_eq_left hm',
                inner_smul_left, inner_smul_right, e.orthonormal.2 (σ.injective.ne ham),
                mul_zero, mul_zero]
            · rw [hS_basis N a, hS_basis N m, ite_eq_left ha', ite_eq_right hm',
                smul_zero, inner_zero_right]
            · rw [hS_basis N a, hS_basis N m, ite_eq_right ha', ite_eq_left hm',
                smul_zero, inner_zero_left]
            · rw [hS_basis N a, hS_basis N m, ite_eq_right ha', ite_eq_right hm',
                smul_zero, inner_zero_left]
          simp only [sq]
          rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ha_orth]
          simp only [← sq]
          congr 1
      rw [hpyth]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [hS_basis N m, norm_smul]
      by_cases hm : m ∈ U
      · rw [ite_eq_left hm, e.orthonormal.1 (σ m), mul_one]
      · rw [ite_eq_right hm, norm_zero, mul_zero, sq, zero_mul]
        exact sq_nonneg _
    have hsq : ‖S N z‖ ^ 2 ≤ ‖z‖ ^ 2 := le_of_tendsto_of_tendsto hnorm_lim hparseval
      (Filter.Eventually.of_forall hle_M)
    nlinarith [norm_nonneg (S N z), norm_nonneg z]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdense : x ∈ (Submodule.span ℂ (Set.range e)).topologicalClosure := by
    rw [e.dense_span]
    trivial
  obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hdense (ε / 3) (by linarith)
  change y ∈ Submodule.span ℂ (Set.range e) at hy_mem
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy_mem
  obtain ⟨c, rfl⟩ := hy_mem
  have hN_exists : ∀ m ∈ c.support, ∃ n : ℕ, m ∈ A n := by
    intro m _
    have hm : m ∈ ⋃ n : ℕ, A n := by
      change m ∈ ⋃ n : ℕ, greedyPart σ n
      rw [iUnion_greedyPart_eq_univ]
      trivial
    exact Set.mem_iUnion.mp hm
  choose n_of hn_of using hN_exists
  let N₀ : ℕ := c.support.attach.sup (fun m ↦ n_of m.1 m.2) + 1
  refine ⟨N₀, fun N hN ↦ ?_⟩
  let y : H := c.sum fun m a ↦ a • e m
  have hSN_y : S N y = permOp e σ y := by
    simp only [y, Finsupp.sum, map_sum, map_smul, permOp_apply_basis]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    congr 1
    rw [hS_basis N m]
    have hex : m ∈ ⋃ n ∈ Finset.range N, A n := by
      refine Set.mem_iUnion.mpr ⟨n_of m hm, Set.mem_iUnion.mpr ⟨?_, hn_of m hm⟩⟩
      have hle : n_of m hm ≤ c.support.attach.sup (fun m' ↦ n_of m'.1 m'.2) :=
        Finset.le_sup (f := fun m' : {m // m ∈ c.support} ↦ n_of m'.1 m'.2)
          (Finset.mem_attach _ ⟨m, hm⟩)
      simp only [Finset.mem_range]
      omega
    rw [ite_eq_left hex]
  have h1 : ‖S N (x - y)‖ ≤ ‖x - y‖ := by
    calc ‖S N (x - y)‖
        ≤ ‖S N‖ * ‖x - y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right (hS_norm N) (norm_nonneg _)
      _ = ‖x - y‖ := one_mul _
  have h2 : ‖permOp e σ (y - x)‖ = ‖x - y‖ := by
    have hnormU : ‖permOp e σ (y - x)‖ = ‖y - x‖ := by
      rw [permOp_def]
      exact (permEquiv e σ).norm_map _
    rw [hnormU, norm_sub_rev]
  have hdecomp : (∑ n ∈ Finset.range N, spreadCLM e (A n) (B n) x) - permOp e σ x =
      S N (x - y) + (S N y - permOp e σ y) + permOp e σ (y - x) := by
    have hsum_eq : (∑ n ∈ Finset.range N, spreadCLM e (A n) (B n) x) = S N x := by
      simp [S, sum_apply]
    rw [hsum_eq, map_sub, map_sub]
    abel
  rw [dist_eq_norm, hdecomp, hSN_y, sub_self, add_zero]
  have hxy_lt : ‖x - y‖ < ε / 3 := by
    simpa only [y, dist_eq_norm, norm_sub_rev] using hy_dist
  calc ‖S N (x - y) + permOp e σ (y - x)‖
      ≤ ‖S N (x - y)‖ + ‖permOp e σ (y - x)‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add h1 h2.le
    _ < ε / 3 + ε / 3 := add_lt_add hxy_lt hxy_lt
    _ < ε := by linarith

/-- The bilateral shift operator is a unitary spread. -/
theorem isUnitarySpread_bilateralShiftOp (e : HilbertBasis ℕ ℂ H) :
    IsUnitarySpread (bilateralShiftOp e) := by
  rw [bilateralShiftOp_def]
  exact isUnitarySpread_permOp e bilateralShiftPerm

private lemma countable_of_orthonormal_subspace {E κ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [TopologicalSpace.SeparableSpace E] {v : κ → E}
    (hv : Orthonormal ℂ v) : Countable κ := by
  by_cases hemp : IsEmpty κ
  · exact inferInstance
  · rw [not_isEmpty_iff] at hemp
    obtain ⟨i₀⟩ := hemp
    have : Nonempty E := ⟨v i₀⟩
    have hds := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq E)
    have hex : ∀ i : κ, ∃ n : ℕ, dist (v i) (TopologicalSpace.denseSeq E n) < 1 / 2 :=
      fun i ↦ hds (v i) (1 / 2) (by norm_num)
    classical
    let f : κ → ℕ := fun i ↦ Nat.find (hex i)
    have hfinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hi : dist (v i) (TopologicalSpace.denseSeq E (f i)) < 1 / 2 := Nat.find_spec (hex i)
      have hj : dist (v j) (TopologicalSpace.denseSeq E (f i)) < 1 / 2 :=
        hij ▸ Nat.find_spec (hex j)
      have hdist_lt : dist (v i) (v j) < 1 := by
        calc dist (v i) (v j)
            ≤ dist (v i) (TopologicalSpace.denseSeq E (f i)) +
                dist (TopologicalSpace.denseSeq E (f i)) (v j) := dist_triangle _ _ _
          _ = dist (v i) (TopologicalSpace.denseSeq E (f i)) +
                dist (v j) (TopologicalSpace.denseSeq E (f i)) := by
                rw [dist_comm (TopologicalSpace.denseSeq E (f i))]
          _ < 1 / 2 + 1 / 2 := add_lt_add hi hj
          _ = 1 := by norm_num
      have hsq : ‖v i - v j‖ ^ 2 = 2 := by
        have hℂ : RCLike.ofReal (K := ℂ) (‖v i - v j‖ ^ 2) = 2 := by
          push_cast
          rw [← inner_self_eq_norm_sq_to_K, inner_sub_left,
            inner_sub_right, inner_sub_right, inner_self_eq_norm_sq_to_K,
            inner_self_eq_norm_sq_to_K, hv.1 i, hv.1 j, hv.2 hne, hv.2 (Ne.symm hne)]
          norm_num
        exact RCLike.ofReal_inj.mp hℂ
      rw [dist_eq_norm] at hdist_lt
      nlinarith [norm_nonneg (v i - v j)]
    exact hfinj.countable

/-- **Orthogonal Direct-Sum Block Glue (Existence)**: Given a countable pairwise orthogonal family
of closed subspaces `W i` whose span is dense in a separable complete Hilbert space `H`, together
with orthonormal bases `b i` of `W i` and block permutations `σ_blk i` such that `Sigma s` is
infinite, there exist a global `ℕ`-indexed Hilbert basis `e` and bijection `σ : ℕ ≃ ℕ` such that
`permOp e σ` agrees with `permOp (b i) (σ_blk i)` on every block `W i`. -/
theorem exists_permOp_of_orthogonal_blocks [TopologicalSpace.SeparableSpace H]
    {ι : Type*} [Countable ι] (W : ι → Submodule ℂ H) [∀ i, CompleteSpace (W i)]
    (horth : ∀ i j, i ≠ j → ∀ u ∈ W i, ∀ v ∈ W j, ⟪u, v⟫_ℂ = 0)
    (hdense : (⨆ i, W i).topologicalClosure = ⊤)
    (s : ι → Type*) (b : ∀ i, HilbertBasis (s i) ℂ (W i))
    (σ_blk : ∀ i, s i ≃ s i) (hinf : Infinite (Sigma s)) :
    ∃ (e : HilbertBasis ℕ ℂ H) (σ : ℕ ≃ ℕ),
      (∀ (i : ι) (v : W i), permOp e σ v.1 = (permOp (b i) (σ_blk i) v).1) ∧
      IsUnitarySpread (permOp e σ) := by
  have : ∀ i : ι, TopologicalSpace.SeparableSpace (W i) := fun _ ↦ inferInstance
  have : ∀ i : ι, Countable (s i) :=
    fun i ↦ countable_of_orthonormal_subspace (b i).orthonormal
  let Idx := Sigma s
  let e_fam : Idx → H := fun p ↦ ((b p.1 p.2 : W p.1) : H)
  have hortho : Orthonormal ℂ e_fam := by
    refine ⟨fun p ↦ ?_, fun p q hpq ↦ ?_⟩
    · simp only [e_fam]
      exact (b p.1).orthonormal.1 p.2
    · by_cases hi : p.1 = q.1
      · rcases p with ⟨i, k⟩
        rcases q with ⟨i', l⟩
        dsimp at hi
        subst hi
        have hkl : k ≠ l := fun h ↦ hpq (by subst h; rfl)
        simpa [e_fam] using (b i).orthonormal.2 hkl
      · exact horth p.1 q.1 hi _ (b p.1 p.2).2 _ (b q.1 q.2).2
  have hdense_fam : (Submodule.span ℂ (Set.range e_fam)).topologicalClosure = ⊤ := by
    rw [← hdense]
    refine le_antisymm ?_ ?_
    · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (Submodule.isClosed_topologicalClosure _)
      rintro _ ⟨⟨i, k⟩, rfl⟩
      exact subset_closure (Submodule.mem_iSup_of_mem i (b i k).2)
    · refine Submodule.topologicalClosure_minimal _ (iSup_le fun i ↦ ?_)
        (Submodule.isClosed_topologicalClosure _)
      intro x hx
      have hx' : (⟨x, hx⟩ : W i) ∈ (Submodule.span ℂ (Set.range (b i))).topologicalClosure := by
        rw [(b i).dense_span]
        trivial
      have hmap : (Submodule.span ℂ (Set.range (b i))).map (W i).subtype ≤
          Submodule.span ℂ (Set.range e_fam) := by
        rw [Submodule.map_span_le]
        rintro _ ⟨k, rfl⟩
        exact Submodule.subset_span ⟨⟨i, k⟩, rfl⟩
      have hclo := image_closure_subset_closure_image (W i).subtypeL.continuous
        (s := (Submodule.span ℂ (Set.range (b i)) : Set (W i)))
      have hx_in :
          x ∈ ((Submodule.span ℂ (Set.range (b i))).map (W i).subtype).topologicalClosure :=
        closure_mono (Set.image_subset_iff.mpr fun y hy ↦ Submodule.mem_map_of_mem hy)
          (hclo (Set.mem_image_of_mem _ hx'))
      exact Submodule.topologicalClosure_mono hmap hx_in
  let e_raw : HilbertBasis Idx ℂ H := HilbertBasis.mk hortho hdense_fam.ge
  let τ : ℕ ≃ Idx := Classical.choice (nonempty_equiv_of_countable (α := ℕ) (β := Idx))
  let e : HilbertBasis ℕ ℂ H :=
    HilbertBasis.mk (e_raw.orthonormal.comp τ τ.injective)
      (by rw [Set.range_comp, τ.surjective.range_eq, Set.image_univ]; exact e_raw.dense_span.ge)
  let σ_raw : Idx ≃ Idx := Equiv.sigmaCongrRight σ_blk
  let σ : ℕ ≃ ℕ := τ.trans (σ_raw.trans τ.symm)
  refine ⟨e, σ, fun i v ↦ ?_, isUnitarySpread_permOp e σ⟩
  let φ₁ : W i →L[ℂ] H := (permOp e σ).comp (W i).subtypeL
  let φ₂ : W i →L[ℂ] H := (W i).subtypeL.comp (permOp (b i) (σ_blk i))
  have hagree_basis : ∀ k : s i, φ₁ (b i k) = φ₂ (b i k) := by
    intro k
    have he_eq : ((b i k : W i) : H) = e (τ.symm ⟨i, k⟩) := by
      dsimp only [e, e_raw, e_fam]
      rw [HilbertBasis.coe_mk, HilbertBasis.coe_mk]
      simp only [Function.comp_apply]
      rw [Equiv.apply_symm_apply]
    change permOp e σ ((b i k : W i) : H) = ((permOp (b i) (σ_blk i) (b i k) : W i) : H)
    rw [he_eq, permOp_apply_basis, permOp_apply_basis]
    dsimp only [e, e_raw, e_fam, σ]
    rw [HilbertBasis.coe_mk, HilbertBasis.coe_mk]
    simp only [Function.comp_apply, Equiv.trans_apply]
    rw [τ.apply_symm_apply, τ.apply_symm_apply]
    rfl
  have hsum₁ : HasSum (fun k : s i ↦ (b i).repr v k • φ₁ (b i k)) (φ₁ v) := by
    simpa only [map_smul] using φ₁.hasSum ((b i).hasSum_repr v)
  have hsum₂ : HasSum (fun k : s i ↦ (b i).repr v k • φ₂ (b i k)) (φ₂ v) := by
    simpa only [map_smul] using φ₂.hasSum ((b i).hasSum_repr v)
  have hsum₂' : HasSum (fun k : s i ↦ (b i).repr v k • φ₁ (b i k)) (φ₂ v) := by
    simpa only [hagree_basis] using hsum₂
  exact hsum₁.unique hsum₂'

/-- **Orthogonal Direct-Sum Block Glue (Unitary Spread)**: Any operator `U : H →L[ℂ] H` that
restricts on a countable closed orthogonal decomposition `W i` to basis permutations
`permOp (b i) (σ_blk i)` is a unitary spread. -/
theorem isUnitarySpread_of_orthogonal_blocks [TopologicalSpace.SeparableSpace H]
    {ι : Type*} [Countable ι] (W : ι → Submodule ℂ H) [∀ i, CompleteSpace (W i)]
    (horth : ∀ i j, i ≠ j → ∀ u ∈ W i, ∀ v ∈ W j, ⟪u, v⟫_ℂ = 0)
    (hdense : (⨆ i, W i).topologicalClosure = ⊤)
    (s : ι → Type*) (b : ∀ i, HilbertBasis (s i) ℂ (W i))
    (σ_blk : ∀ i, s i ≃ s i) (hinf : Infinite (Sigma s))
    {U : H →L[ℂ] H}
    (hU : ∀ (i : ι) (v : W i), U v.1 = (permOp (b i) (σ_blk i) v).1) :
    IsUnitarySpread U := by
  obtain ⟨e, σ, hperm, hspread⟩ :=
    exists_permOp_of_orthogonal_blocks W horth hdense s b σ_blk hinf
  have heq : U = permOp e σ := by
    let K : Submodule ℂ H := LinearMap.ker ((U - permOp e σ : H →L[ℂ] H) : H →ₗ[ℂ] H)
    have hKclosed : IsClosed (K : Set H) :=
      isClosed_eq (U - permOp e σ).continuous continuous_const
    have hle : (⨆ i, W i) ≤ K := iSup_le fun i z hz ↦ by
      rw [LinearMap.mem_ker]
      change U z - permOp e σ z = 0
      rw [hU i ⟨z, hz⟩, hperm i ⟨z, hz⟩, sub_self]
    have htop : ⊤ ≤ K := hdense ▸ Submodule.topologicalClosure_minimal _ hle hKclosed
    ext x
    have hx : x ∈ K := htop trivial
    rw [LinearMap.mem_ker] at hx
    exact sub_eq_zero.mp hx
  rwa [heq]

end CompleteBijectionSpread

end BijectionUnitarySpreadAndOrthogonalGlue

end

end Papers.arxiv_1204_4232
