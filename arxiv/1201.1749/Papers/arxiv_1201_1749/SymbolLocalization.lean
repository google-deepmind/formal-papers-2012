module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Operator Covariant
   Transform and Local Principle", arXiv:1201.1749 (v1), https://arxiv.org/abs/1201.1749, DOI:
   https://doi.org/10.1088/1751-8113/45/24/244022. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1201_1749.SymbolEquivalence

/-!
# Presymbol Decomposition and Symbol Uniqueness Modulo Compact Operators

Formalization of lines 532–625 of Section 3 (`\label{sec:affine-group-local}`) of
Vladimir V. Kisil, *Operator Covariant Transform and Local Principle* (`arXiv:1201.1749v1`):
the `r`-self-covering inclusion-exclusion decomposition of `Ŝ_A` modulo compact operators,
determination of the Calkin class of `Ŝ_A` from the diagonal symbol `S_A(t', ·)`, and the
compact localization consequences of Corollary `\label{co:hardy-behaviour}`.

## Main declarations

* `Papers.«arxiv-1201.1749».HomogeneousLocalization.simonenkoPresymbol_sub_finite_sum_isCompact`:
  modulo-compact repair of Proposition `\label{eq:decompos-less}` (lines 534–547) using
  `IsSelfCovering`, finite open interior coverings, and `indicatorProjLp_eq_sum_powerset_of_subset`.
* `Papers.«arxiv-1201.1749».HomogeneousLocalization.calkinMk_simonenkoPresymbol_eq_sum`,
  `calkinMk_simonenkoPresymbol_eq_of_calkinMk_symbol_eq`,
  `isCompactOperator_simonenkoPresymbol_sub_of_symbol_eq`:
  Calkin-algebra determination of `Ŝ_A(h₁, h₂)` from `S_A(t', ·)` (lines 609–615).
* `Papers.«arxiv-1201.1749».HomogeneousLocalization.locallyEquivAt_of_forall_simonenkoSymbol_eq`,
  `isCompactOperator_sub_of_compactSupport_of_forall_simonenkoSymbol_eq`:
  repaired localization and compact-support theorems for `\label{co:hardy-behaviour}`
  (lines 616–621).

## Source correspondence

* `localisation-covariant.tex` (`\label{sec:affine-group-local}`):
  Proposition `\label{eq:decompos-less}` and proof (lines 534–588), first symbol corollary
  (lines 609–615), and Corollary `\label{co:hardy-behaviour}` (lines 616–621).

## Formalization notes

See `Papers/arxiv-1201.1749/SymbolErrata.lean` for counterexamples showing that equality in lines
534–621 holds modulo compact operators rather than literally in `B(L²(ℝ))`, and that the
covering center `h_k` need not belong to `F_{(t₁, g₁)} ∪ F_{(t₂, g₂)}`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_1201_1749.HomogeneousLocalization

open CovariantTransform SimonenkoLocal

/-! ### Modulo-compact presymbol decomposition and symbol uniqueness (lines 534–621) -/

section PresymbolDecomposition

variable {G 𝕜 E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]
  [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μG" => HomogeneousGroup.haarMeasure G
local notation "LpG" => Lp E p (HomogeneousGroup.haarMeasure G)

private lemma zsmul_clm_comp (k : ℤ) (S T : LpG →L[𝕜] LpG) :
    (k • S).comp T = k • (S.comp T) := by
  ext1 f; simp

private lemma comp_zsmul_clm (T : LpG →L[𝕜] LpG) (k : ℤ) (S : LpG →L[𝕜] LpG) :
    T.comp (k • S) = k • (T.comp S) := by
  ext1 f; simp

private lemma isCompactOperator_zero_clm : IsCompactOperator (0 : LpG →L[𝕜] LpG) := by
  change IsCompactOperator (0 : LpG → LpG); convert isCompactOperator_zero

private lemma isCompactOperator_add_clm {A B : LpG →L[𝕜] LpG}
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) : IsCompactOperator (A + B) := by
  convert hA.add hB

private lemma isCompactOperator_comp_left_clm {A B : LpG →L[𝕜] LpG}
    (hA : IsCompactOperator A) : IsCompactOperator (B.comp A) := by
  convert hA.clm_comp B; rfl

private lemma isCompactOperator_comp_right_clm {A B : LpG →L[𝕜] LpG}
    (hA : IsCompactOperator A) : IsCompactOperator (A.comp B) := by
  convert hA.comp_clm B; rfl

private lemma isCompactOperator_sum_clm {ι : Type*} {s : Finset ι}
    (T : ι → LpG →L[𝕜] LpG) (hT : ∀ i ∈ s, IsCompactOperator (T i)) :
    IsCompactOperator ((∑ i ∈ s, T i : LpG →L[𝕜] LpG)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero_clm
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isCompactOperator_add_clm (hT a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))

private theorem exists_finite_smul_cover {F_e : Set G} (hF_nhds : F_e ∈ 𝓝 (1 : G))
    (K : Set G) (hK : IsCompact K) (t'' : PosReal) :
    ∃ (m : ℕ) (pts : Fin m → G),
      K ⊆ ⋃ i : Fin m, (⟨t'', pts i⟩ : HomogeneousSemidirect G) • F_e := by
  let U : G → Set G := fun x ↦ interior ((⟨t'', x⟩ : HomogeneousSemidirect G) • F_e)
  have hU_open : ∀ x : G, IsOpen (U x) := fun _ ↦ isOpen_interior
  have hU_mem : ∀ x : G, x ∈ U x := fun x ↦ mem_interior_iff_mem_nhds.mpr
    (smul_mem_nhds_of_mem_nhds_one hF_nhds x t'')
  obtain ⟨s, hs_sub⟩ := hK.elim_finite_subcover U hU_open
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hU_mem x⟩
  classical
  let e : Fin s.card ≃ s := (Finset.equivFin s).symm
  refine ⟨s.card, fun i ↦ (e i : G), fun x hx ↦ ?_⟩
  obtain ⟨y, hy_mem, hyx⟩ := Set.mem_iUnion₂.mp (hs_sub hx)
  refine Set.mem_iUnion.mpr ⟨e.symm ⟨y, hy_mem⟩, interior_subset (by simpa using hyx)⟩

private lemma heq_altPresymbol_factor {F_e : Set G} (hFe : MeasurableSet F_e)
    (A L R : LpG →L[𝕜] LpG) {U₁ U₂ : Set G} (hU₁ : MeasurableSet U₁) (hU₂ : MeasurableSet U₂)
    {t' : PosReal} {c : G}
    (hsub₁ : U₁ ⊆ (⟨t', c⟩ : HomogeneousSemidirect G) • F_e)
    (hsub₂ : U₂ ⊆ (⟨t', c⟩ : HomogeneousSemidirect G) • F_e) :
    (L.comp (indicatorProjLp μG p 𝕜 U₁ hU₁)).comp
        ((altSimonenkoPresymbol F_e hFe A ⟨t', c⟩ ⟨t', c⟩).comp
          ((indicatorProjLp μG p 𝕜 U₂ hU₂).comp R)) =
      L.comp (((indicatorProjLp μG p 𝕜 U₁ hU₁).comp
        (A.comp (indicatorProjLp μG p 𝕜 U₂ hU₂))).comp R) := by
  rw [altSimonenkoPresymbol_def]
  have hcM := HomogeneousSemidirect.measurableSet_smul_set (⟨t', c⟩ : HomogeneousSemidirect G) hFe
  have hleft :
      (indicatorProjLp (E := E) μG p 𝕜 U₁ hU₁).comp
          (indicatorProjLp μG p 𝕜 ((⟨t', c⟩ : HomogeneousSemidirect G) • F_e) hcM) =
        indicatorProjLp μG p 𝕜 U₁ hU₁ :=
    indicatorProjLp_comp_of_subset hsub₁ hU₁ hcM
  have hright :
      (indicatorProjLp (E := E) μG p 𝕜 ((⟨t', c⟩ : HomogeneousSemidirect G) • F_e) hcM).comp
          (indicatorProjLp μG p 𝕜 U₂ hU₂) =
        indicatorProjLp μG p 𝕜 U₂ hU₂ :=
    indicatorProjLp_comp_of_subset_right hsub₂ hU₂ hcM
  have hcore :
      (indicatorProjLp (E := E) μG p 𝕜 U₁ hU₁).comp
          (((indicatorProjLp μG p 𝕜 ((⟨t', c⟩ : HomogeneousSemidirect G) • F_e) hcM).comp
            (A.comp (indicatorProjLp μG p 𝕜
              ((⟨t', c⟩ : HomogeneousSemidirect G) • F_e) hcM))).comp
            (indicatorProjLp μG p 𝕜 U₂ hU₂)) =
        (indicatorProjLp μG p 𝕜 U₁ hU₁).comp (A.comp (indicatorProjLp μG p 𝕜 U₂ hU₂)) := by
    calc (indicatorProjLp (E := E) μG p 𝕜 U₁ hU₁).comp
          (((indicatorProjLp μG p 𝕜 ((⟨t', c⟩ : HomogeneousSemidirect G) • F_e) hcM).comp
            (A.comp (indicatorProjLp μG p 𝕜
              ((⟨t', c⟩ : HomogeneousSemidirect G) • F_e) hcM))).comp
            (indicatorProjLp μG p 𝕜 U₂ hU₂))
      _ = ((indicatorProjLp μG p 𝕜 U₁ hU₁).comp
            (indicatorProjLp μG p 𝕜 ((⟨t', c⟩ : HomogeneousSemidirect G) • F_e) hcM)).comp
            (A.comp ((indicatorProjLp μG p 𝕜
              ((⟨t', c⟩ : HomogeneousSemidirect G) • F_e) hcM).comp
              (indicatorProjLp μG p 𝕜 U₂ hU₂))) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = (indicatorProjLp μG p 𝕜 U₁ hU₁).comp (A.comp (indicatorProjLp μG p 𝕜 U₂ hU₂)) := by
          rw [hleft, hright]
  calc (L.comp (indicatorProjLp μG p 𝕜 U₁ hU₁)).comp
        (((indicatorProjLp μG p 𝕜 ((⟨t', c⟩ : HomogeneousSemidirect G) • F_e) hcM).comp
          (A.comp (indicatorProjLp μG p 𝕜
            ((⟨t', c⟩ : HomogeneousSemidirect G) • F_e) hcM))).comp
          ((indicatorProjLp μG p 𝕜 U₂ hU₂).comp R))
    _ = L.comp (((indicatorProjLp μG p 𝕜 U₁ hU₁).comp
          (((indicatorProjLp μG p 𝕜 ((⟨t', c⟩ : HomogeneousSemidirect G) • F_e) hcM).comp
            (A.comp (indicatorProjLp μG p 𝕜
              ((⟨t', c⟩ : HomogeneousSemidirect G) • F_e) hcM))).comp
            (indicatorProjLp μG p 𝕜 U₂ hU₂))).comp R) := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = L.comp (((indicatorProjLp μG p 𝕜 U₁ hU₁).comp
          (A.comp (indicatorProjLp μG p 𝕜 U₂ hU₂))).comp R) := by
        rw [hcore]

private theorem altSimonenkoPresymbol_compact_sum_exists {F_e : Set G} (hFc : IsCompact F_e)
    (hF_nhds : F_e ∈ 𝓝 (1 : G)) (hFe : MeasurableSet F_e)
    {r : ℝ} (hr : IsSelfCovering F_e r)
    (h₁ h₂ : HomogeneousSemidirect G) (t' : PosReal) :
    ∃ (n : ℕ) (c : Fin n → G) (B C : Fin n → (LpG →L[𝕜] LpG)),
      ∀ A : LpG →L[𝕜] LpG, IsLocalType A →
        IsCompactOperator (altSimonenkoPresymbol F_e hFe A h₁ h₂ -
          ∑ k : Fin n, (B k).comp
            ((altSimonenkoPresymbol F_e hFe A ⟨t', c k⟩ ⟨t', c k⟩).comp (C k))) := by
  classical
  have hr_pos : 0 < r := hr.1
  let t'' : PosReal := ⟨t'.val / r, div_pos t'.pos hr_pos⟩
  let S₁ : Set G := h₁ • F_e
  let S₂ : Set G := h₂ • F_e
  have hS₁c : IsCompact S₁ := HomogeneousSemidirect.isCompact_smul_set h₁ hFc
  have hS₂c : IsCompact S₂ := HomogeneousSemidirect.isCompact_smul_set h₂ hFc
  have hS₁m : MeasurableSet S₁ := HomogeneousSemidirect.measurableSet_smul_set h₁ hFe
  have hS₂m : MeasurableSet S₂ := HomogeneousSemidirect.measurableSet_smul_set h₂ hFe
  obtain ⟨m, pts, hcov⟩ := exists_finite_smul_cover hF_nhds (S₁ ∪ S₂) (hS₁c.union hS₂c) t''
  by_cases hm : m = 0
  · subst hm
    have hS₁_empty : S₁ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have h := hcov (Or.inl hx); simp at h
    have hP₁0 : indicatorProjLp (E := E) μG p 𝕜 S₁ hS₁m = 0 :=
      (indicatorProjLp_congr hS₁_empty hS₁m MeasurableSet.empty).trans indicatorProjLp_empty
    refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun A _ ↦ ?_⟩
    rw [altSimonenkoPresymbol_def, hP₁0, ContinuousLinearMap.zero_comp, Finset.univ_eq_empty,
      Finset.sum_empty, sub_zero]
    exact isCompactOperator_zero_clm
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let U : Fin m → Set G := fun i ↦ (⟨t'', pts i⟩ : HomogeneousSemidirect G) • F_e
    have hUm : ∀ i, MeasurableSet (U i) := fun i ↦
      HomogeneousSemidirect.measurableSet_smul_set ⟨t'', pts i⟩ hFe
    have hUc : ∀ i, IsClosed (U i) := fun i ↦ isClosed_smul_of_isCompact hFc ⟨t'', pts i⟩
    have hcov₁ : S₁ ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin m)), U i := fun x hx ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Or.inl hx))
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hi⟩
    have hcov₂ : S₂ ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin m)), U i := fun x hx ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Or.inr hx))
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hi⟩
    let sP := (Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty
    let I : Finset (Fin m) → Set G := fun J ↦ ⋂ i ∈ J, U i
    have hIm : ∀ J, MeasurableSet (I J) := fun J ↦
      MeasurableSet.biInter J.countable_toSet fun i _ ↦ hUm i
    let P₁ : LpG →L[𝕜] LpG := indicatorProjLp μG p 𝕜 S₁ hS₁m
    let P₂ : LpG →L[𝕜] LpG := indicatorProjLp μG p 𝕜 S₂ hS₂m
    let Q : Finset (Fin m) → LpG →L[𝕜] LpG := fun J ↦ indicatorProjLp μG p 𝕜 (I J) (hIm J)
    let rep : Finset (Fin m) → Fin m := fun J ↦
      if hJ : J.Nonempty then hJ.choose else ⟨0, hm_pos⟩
    have hrep_mem : ∀ {J}, J ∈ sP → rep J ∈ J := fun {J} hJ ↦ by
      have hne : J.Nonempty := (Finset.mem_filter.mp hJ).2
      dsimp only [rep]; simp only [hne, ↓reduceDIte]; exact hne.choose_spec
    let L : Finset (Fin m) → LpG →L[𝕜] LpG := fun J ↦
      ((-1 : ℤ) ^ (J.card - 1)) • (P₁.comp (Q (J.erase (rep J))))
    let R : Finset (Fin m) → LpG →L[𝕜] LpG := fun M ↦
      ((-1 : ℤ) ^ (M.card - 1)) • ((Q (M.erase (rep M))).comp P₂)
    have hP₁_eq :
        P₁ = ∑ J ∈ sP, (L J).comp (indicatorProjLp μG p 𝕜 (U (rep J)) (hUm (rep J))) := by
      rw [show P₁ = indicatorProjLp μG p 𝕜 S₁ hS₁m from rfl,
        indicatorProjLp_eq_sum_powerset_of_subset hS₁m Finset.univ U hUm hcov₁]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      change ((-1 : ℤ) ^ (J.card - 1)) • (P₁.comp (Q J)) =
        (((-1 : ℤ) ^ (J.card - 1)) • (P₁.comp (Q (J.erase (rep J))))).comp
          (indicatorProjLp μG p 𝕜 (U (rep J)) (hUm (rep J)))
      rw [zsmul_clm_comp]
      congr 1
      have hQ : Q J = (Q (J.erase (rep J))).comp
          (indicatorProjLp μG p 𝕜 (U (rep J)) (hUm (rep J))) := by
        dsimp only [Q, I]
        rw [indicatorProjLp_biInter_eq_comp_erase J (hrep_mem hJ) U hUm, indicatorProjLp_comm]
      rw [hQ, ContinuousLinearMap.comp_assoc]
    have hP₂_eq :
        P₂ = ∑ M ∈ sP, (indicatorProjLp μG p 𝕜 (U (rep M)) (hUm (rep M))).comp (R M) := by
      rw [show P₂ = indicatorProjLp μG p 𝕜 S₂ hS₂m from rfl,
        indicatorProjLp_eq_sum_powerset_of_subset_right hS₂m Finset.univ U hUm hcov₂]
      refine Finset.sum_congr rfl fun M hM ↦ ?_
      change ((-1 : ℤ) ^ (M.card - 1)) • ((Q M).comp P₂) =
        (indicatorProjLp μG p 𝕜 (U (rep M)) (hUm (rep M))).comp
          (((-1 : ℤ) ^ (M.card - 1)) • ((Q (M.erase (rep M))).comp P₂))
      rw [comp_zsmul_clm]
      congr 1
      have hQ : Q M = (indicatorProjLp μG p 𝕜 (U (rep M)) (hUm (rep M))).comp
          (Q (M.erase (rep M))) := by
        dsimp only [Q, I]
        exact indicatorProjLp_biInter_eq_comp_erase M (hrep_mem hM) U hUm
      rw [hQ, ContinuousLinearMap.comp_assoc]
    let pairs := (sP ×ˢ sP).filter (fun q ↦ (U (rep q.1) ∩ U (rep q.2)).Nonempty)
    have hcenter : ∀ q : Finset (Fin m) × Finset (Fin m),
        q ∈ pairs → ∃ c : G, U (rep q.1) ∪ U (rep q.2) ⊆
          (⟨t', c⟩ : HomogeneousSemidirect G) • F_e := fun q hq ↦ by
      have hne : (U (rep q.1) ∩ U (rep q.2)).Nonempty := (Finset.mem_filter.mp hq).2
      obtain ⟨_, c, hc_sub⟩ := isSelfCovering_dilate hr t''.pos (pts (rep q.1)) (pts (rep q.2)) hne
      have ht_eq : r * t''.val = t'.val := by
        dsimp only [t'']; exact mul_div_cancel₀ t'.val hr_pos.ne'
      have hsub_eq : (⟨⟨r * t''.val, mul_pos hr_pos t''.pos⟩, c⟩ : HomogeneousSemidirect G) • F_e =
          (⟨t', c⟩ : HomogeneousSemidirect G) • F_e := by
        congr 1; exact HomogeneousSemidirect.ext (PosReal.ext ht_eq) rfl
      rw [hsub_eq] at hc_sub
      exact ⟨c, hc_sub⟩
    let center : Finset (Fin m) × Finset (Fin m) → G := fun q ↦
      if hq : q ∈ pairs then (hcenter q hq).choose else 1
    have hcenter_sub : ∀ q, q ∈ pairs → U (rep q.1) ∪ U (rep q.2) ⊆
        (⟨t', center q⟩ : HomogeneousSemidirect G) • F_e := fun q hq ↦ by
      dsimp only [center]; simp only [hq, ↓reduceDIte]
      exact (hcenter q hq).choose_spec
    let e : Fin pairs.card ≃ pairs := (Finset.equivFin pairs).symm
    let c : Fin pairs.card → G := fun k ↦ center (e k).1
    let B : Fin pairs.card → (LpG →L[𝕜] LpG) := fun k ↦
      (L (e k).1.1).comp (indicatorProjLp μG p 𝕜 (U (rep (e k).1.1)) (hUm (rep (e k).1.1)))
    let C : Fin pairs.card → (LpG →L[𝕜] LpG) := fun k ↦
      (indicatorProjLp μG p 𝕜 (U (rep (e k).1.2)) (hUm (rep (e k).1.2))).comp (R (e k).1.2)
    refine ⟨pairs.card, c, B, C, fun A hA ↦ ?_⟩
    let term : Finset (Fin m) × Finset (Fin m) → LpG →L[𝕜] LpG := fun q ↦
      (L q.1).comp (((indicatorProjLp μG p 𝕜 (U (rep q.1)) (hUm (rep q.1))).comp
        (A.comp (indicatorProjLp μG p 𝕜 (U (rep q.2)) (hUm (rep q.2))))).comp (R q.2))
    have halt_eq : altSimonenkoPresymbol F_e hFe A h₁ h₂ = ∑ q ∈ sP ×ˢ sP, term q := by
      rw [altSimonenkoPresymbol_def]
      change P₁.comp (A.comp P₂) = _
      conv_lhs => rw [hP₁_eq, hP₂_eq]
      rw [ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.finsetSum_comp]
      rw [Finset.sum_congr rfl fun J _ ↦ ContinuousLinearMap.comp_finsetSum _ _]
      rw [← Finset.sum_product']
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [term]
      simp only [ContinuousLinearMap.comp_assoc]
    have hsum_eq : (∑ k : Fin pairs.card, (B k).comp
          ((altSimonenkoPresymbol F_e hFe A ⟨t', c k⟩ ⟨t', c k⟩).comp (C k))) =
        ∑ q ∈ pairs, term q := by
      let f_pair : pairs → LpG →L[𝕜] LpG := fun q ↦
        ((L q.1.1).comp (indicatorProjLp μG p 𝕜 (U (rep q.1.1)) (hUm (rep q.1.1)))).comp
          ((altSimonenkoPresymbol F_e hFe A ⟨t', center q.1⟩ ⟨t', center q.1⟩).comp
            ((indicatorProjLp μG p 𝕜 (U (rep q.1.2)) (hUm (rep q.1.2))).comp (R q.1.2)))
      let g_pair : (Finset (Fin m) × Finset (Fin m)) → LpG →L[𝕜] LpG := fun q ↦
        ((L q.1).comp (indicatorProjLp μG p 𝕜 (U (rep q.1)) (hUm (rep q.1)))).comp
          ((altSimonenkoPresymbol F_e hFe A ⟨t', center q⟩ ⟨t', center q⟩).comp
            ((indicatorProjLp μG p 𝕜 (U (rep q.2)) (hUm (rep q.2))).comp (R q.2)))
      have he1 : (∑ k : Fin pairs.card, (B k).comp
            ((altSimonenkoPresymbol F_e hFe A ⟨t', c k⟩ ⟨t', c k⟩).comp (C k))) =
          ∑ q : pairs, f_pair q :=
        Equiv.sum_comp e f_pair
      have he2 : (∑ q : pairs, f_pair q) = ∑ q ∈ pairs, g_pair q :=
        Finset.sum_coe_sort pairs g_pair
      rw [he1, he2]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hsub := hcenter_sub q hq
      exact heq_altPresymbol_factor hFe A (L q.1) (R q.2) (hUm (rep q.1)) (hUm (rep q.2))
        (Set.subset_union_left.trans hsub) (Set.subset_union_right.trans hsub)
    have hdiff : altSimonenkoPresymbol F_e hFe A h₁ h₂ -
        ∑ k : Fin pairs.card, (B k).comp
          ((altSimonenkoPresymbol F_e hFe A ⟨t', c k⟩ ⟨t', c k⟩).comp (C k)) =
        ∑ q ∈ (sP ×ˢ sP) \ pairs, term q := by
      rw [halt_eq, hsum_eq]
      have hadd := Finset.sum_sdiff (s₁ := pairs) (s₂ := sP ×ˢ sP)
        (Finset.filter_subset _ (sP ×ˢ sP)) (f := term)
      exact sub_eq_of_eq_add hadd.symm
    rw [hdiff]
    refine isCompactOperator_sum_clm term fun q hq ↦ ?_
    have hq_mem : q ∈ sP ×ˢ sP := (Finset.mem_sdiff.mp hq).1
    have hq_not : q ∉ pairs := (Finset.mem_sdiff.mp hq).2
    have hdisj : Disjoint (U (rep q.1)) (U (rep q.2)) := by
      rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
      intro hne; exact hq_not (Finset.mem_filter.mpr ⟨hq_mem, hne⟩)
    exact isCompactOperator_comp_left_clm (isCompactOperator_comp_right_clm
      (hA (U (rep q.1)) (U (rep q.2)) (hUc (rep q.1)) (hUc (rep q.2)) hdisj
        (hUm (rep q.1)) (hUm (rep q.2))))

private lemma doubleOpRep_comp_three (h₁ h₂ k : HomogeneousSemidirect G)
    (B S C : LpG →L[𝕜] LpG) :
    doubleOpRep h₁ h₂ (B.comp (S.comp C)) =
      (doubleOpRep h₁ k B).comp ((doubleOpRep k k S).comp (doubleOpRep k h₂ C)) := by
  ext1 f
  simp only [ContinuousLinearMap.comp_apply, doubleOpRep_apply,
    ← semidirectLpRep_mul_apply, inv_mul_cancel, semidirectLpRep_one]; rfl

/-- **Repaired Proposition `\label{eq:decompos-less}` (lines 534–547)**:
If `F_e` is compact, contains a neighborhood of `1`, and is `r`-self-covering, then for any
`h₁, h₂` in `HomogeneousSemidirect G` and `t' : PosReal`, there exist finitely many points
`c k : G` and constant operators `B k, C k` independent of `A` such that for every operator `A`
of local type, `Ŝ_A(h₁, h₂) - ∑ k, B k ∘L S_A(t', c k) ∘L C k` is compact. -/
theorem simonenkoPresymbol_sub_finite_sum_isCompact {F_e : Set G} (hFc : IsCompact F_e)
    (hF_nhds : F_e ∈ 𝓝 (1 : G)) (hFe : MeasurableSet F_e)
    {r : ℝ} (hr : IsSelfCovering F_e r) (h₁ h₂ : HomogeneousSemidirect G) (t' : PosReal) :
    ∃ (n : ℕ) (c : Fin n → G) (B C : Fin n → (LpG →L[𝕜] LpG)),
      ∀ A : LpG →L[𝕜] LpG, IsLocalType A →
        IsCompactOperator (simonenkoPresymbol F_e hFe A h₁ h₂ -
          ∑ k : Fin n, (B k).comp ((simonenkoSymbol F_e hFe A ⟨t', c k⟩).comp (C k))) := by
  obtain ⟨n, c, B₀, C₀, hcomp⟩ :=
    altSimonenkoPresymbol_compact_sum_exists (𝕜 := 𝕜) (E := E) (p := p) hFc hF_nhds hFe hr h₁ h₂ t'
  let B : Fin n → (LpG →L[𝕜] LpG) := fun k ↦ doubleOpRep h₁⁻¹ ⟨t', c k⟩⁻¹ (B₀ k)
  let C : Fin n → (LpG →L[𝕜] LpG) := fun k ↦ doubleOpRep ⟨t', c k⟩⁻¹ h₂⁻¹ (C₀ k)
  refine ⟨n, c, B, C, fun A hA ↦ ?_⟩
  have hK := (isCompactOperator_doubleOpRep_iff h₁⁻¹ h₂⁻¹ _).mpr (hcomp A hA)
  have hsub : doubleOpRep h₁⁻¹ h₂⁻¹ (altSimonenkoPresymbol F_e hFe A h₁ h₂ -
        ∑ k : Fin n, (B₀ k).comp ((altSimonenkoPresymbol F_e hFe A ⟨t', c k⟩ ⟨t', c k⟩).comp
          (C₀ k))) =
      simonenkoPresymbol F_e hFe A h₁ h₂ -
        ∑ k : Fin n, (B k).comp ((simonenkoSymbol F_e hFe A ⟨t', c k⟩).comp (C k)) := by
    have hlin_sub : ∀ X Y : LpG →L[𝕜] LpG,
        doubleOpRep h₁⁻¹ h₂⁻¹ (X - Y) = doubleOpRep h₁⁻¹ h₂⁻¹ X - doubleOpRep h₁⁻¹ h₂⁻¹ Y := by
      intro X Y; ext1 f; simp [doubleOpRep_apply]
    have hlin_sum : ∀ (s : Finset (Fin n)) (T : Fin n → LpG →L[𝕜] LpG),
        doubleOpRep h₁⁻¹ h₂⁻¹ (∑ k ∈ s, T k) = ∑ k ∈ s, doubleOpRep h₁⁻¹ h₂⁻¹ (T k) := by
      intro s T; ext1 f; simp only [doubleOpRep_apply, FunLike.coe_sum, Finset.sum_apply, map_sum]
    rw [hlin_sub, ← simonenkoPresymbol_eq_doubleOpRep_alt, hlin_sum]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [doubleOpRep_comp_three h₁⁻¹ h₂⁻¹ ⟨t', c k⟩⁻¹ (B₀ k) _ (C₀ k),
      ← simonenkoSymbol_eq_doubleOpRep_alt]
  rwa [← hsub]

/-- Calkin-algebra form of `simonenkoPresymbol_sub_finite_sum_isCompact`: in
`ContinuousLinearMap.CalkinAlgebra`, `Ŝ_A(h₁, h₂)` is a finite linear combination of two-sided
multiples of `S_A(t', c_k)` with coefficients independent of `A`. -/
theorem calkinMk_simonenkoPresymbol_eq_sum {F_e : Set G} (hFc : IsCompact F_e)
    (hF_nhds : F_e ∈ 𝓝 (1 : G)) (hFe : MeasurableSet F_e)
    {r : ℝ} (hr : IsSelfCovering F_e r) (h₁ h₂ : HomogeneousSemidirect G) (t' : PosReal) :
    ∃ (n : ℕ) (c : Fin n → G) (B C : Fin n → (LpG →L[𝕜] LpG)),
      ∀ A : LpG →L[𝕜] LpG, IsLocalType A →
        ContinuousLinearMap.calkinMk 𝕜 LpG (simonenkoPresymbol F_e hFe A h₁ h₂) =
          ∑ k : Fin n, ContinuousLinearMap.calkinMk 𝕜 LpG (B k) *
            ContinuousLinearMap.calkinMk 𝕜 LpG (simonenkoSymbol F_e hFe A ⟨t', c k⟩) *
            ContinuousLinearMap.calkinMk 𝕜 LpG (C k) := by
  obtain ⟨n, c, B, C, hcomp⟩ :=
    simonenkoPresymbol_sub_finite_sum_isCompact (𝕜 := 𝕜) (E := E) (p := p)
      hFc hF_nhds hFe hr h₁ h₂ t'
  refine ⟨n, c, B, C, fun A hA ↦ ?_⟩
  have hcalk := ContinuousLinearMap.calkinMk_eq_iff.mpr (by convert hcomp A hA)
  simpa only [map_sum, map_mul, mul_assoc, ← ContinuousLinearMap.mul_def] using hcalk

/-- Repaired presymbol determination (lines 609–615): for operators `A, B` of local type, if
`S_A(t', g)` and `S_B(t', g)` agree in the Calkin algebra for all `g : G` at a fixed scale
`t' : PosReal`, then `Ŝ_A(h₁, h₂)` and `Ŝ_B(h₁, h₂)` agree in the Calkin algebra (i.e., their
difference is compact). -/
theorem calkinMk_simonenkoPresymbol_eq_of_calkinMk_symbol_eq {F_e : Set G} (hFc : IsCompact F_e)
    (hF_nhds : F_e ∈ 𝓝 (1 : G)) (hFe : MeasurableSet F_e)
    {r : ℝ} (hr : IsSelfCovering F_e r)
    {A B : LpG →L[𝕜] LpG} (hA : IsLocalType A) (hB : IsLocalType B)
    (t' : PosReal) (h₁ h₂ : HomogeneousSemidirect G)
    (hsym : ∀ g : G, ContinuousLinearMap.calkinMk 𝕜 LpG (simonenkoSymbol F_e hFe A ⟨t', g⟩) =
      ContinuousLinearMap.calkinMk 𝕜 LpG (simonenkoSymbol F_e hFe B ⟨t', g⟩)) :
    ContinuousLinearMap.calkinMk 𝕜 LpG (simonenkoPresymbol F_e hFe A h₁ h₂) =
      ContinuousLinearMap.calkinMk 𝕜 LpG (simonenkoPresymbol F_e hFe B h₁ h₂) := by
  obtain ⟨n, c, Bop, Cop, heq⟩ :=
    calkinMk_simonenkoPresymbol_eq_sum (𝕜 := 𝕜) (E := E) (p := p) hFc hF_nhds hFe hr h₁ h₂ t'
  rw [heq A hA, heq B hB]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hsym (c k)]

/-- Specialization of `calkinMk_simonenkoPresymbol_eq_of_calkinMk_symbol_eq` when
`S_A(t', g) = S_B(t', g)` for all `g : G`: `Ŝ_A(h₁, h₂) - Ŝ_B(h₁, h₂)` is compact. -/
theorem isCompactOperator_simonenkoPresymbol_sub_of_symbol_eq {F_e : Set G} (hFc : IsCompact F_e)
    (hF_nhds : F_e ∈ 𝓝 (1 : G)) (hFe : MeasurableSet F_e) {r : ℝ} (hr : IsSelfCovering F_e r)
    {A B : LpG →L[𝕜] LpG} (hA : IsLocalType A) (hB : IsLocalType B)
    (t' : PosReal) (h₁ h₂ : HomogeneousSemidirect G)
    (hsym : ∀ g : G, simonenkoSymbol F_e hFe A ⟨t', g⟩ = simonenkoSymbol F_e hFe B ⟨t', g⟩) :
    IsCompactOperator (simonenkoPresymbol F_e hFe A h₁ h₂ -
      simonenkoPresymbol F_e hFe B h₁ h₂) :=
  ContinuousLinearMap.calkinMk_eq_iff.mp <| calkinMk_simonenkoPresymbol_eq_of_calkinMk_symbol_eq
    hFc hF_nhds hFe hr hA hB t' h₁ h₂ fun g ↦ congrArg _ (hsym g)

private lemma zsmul_clm_compact {k : ℤ} {T : LpG →L[𝕜] LpG} (hT : IsCompactOperator T) :
    IsCompactOperator (k • T) := by
  rw [(Int.cast_smul_eq_zsmul 𝕜 k T).symm]; exact hT.smul (k : 𝕜)

/-- **Repaired Corollary `\label{co:hardy-behaviour}` (lines 616–621)**:
If `A, B` are of local type and for every `ε > 0` there exists `0 < t < ε` such that
`S_A(t, g) - S_B(t, g)` is compact for all `g : G`, then `A` and `B` are locally equivalent at
every point `g : G` (in both `LocallyEquivAt` and `LocallyEquivAtSymbol`), and for every compact
measurable set `K : Set G`, `P_K ∘L (A - B)` and `(A - B) ∘L P_K` are compact operators. -/
theorem locallyEquivAt_of_forall_simonenkoSymbol_sub_compact {F_e : Set G} (hFc : IsCompact F_e)
    (hF_nhds : F_e ∈ 𝓝 (1 : G)) (hFe : MeasurableSet F_e)
    {A B : LpG →L[𝕜] LpG} (hA : IsLocalType A) (hB : IsLocalType B)
    (hsmall : ∀ ε > 0, ∃ t : PosReal, t.val < ε ∧
      ∀ g : G, IsCompactOperator (simonenkoSymbol F_e hFe A ⟨t, g⟩ -
        simonenkoSymbol F_e hFe B ⟨t, g⟩)) :
    (∀ g : G, LocallyEquivAtSymbol F_e hFe A B g) ∧ (∀ g : G, LocallyEquivAt A B g) ∧
      (∀ K : Set G, IsCompact K → ∀ hK : MeasurableSet K,
        IsCompactOperator ((indicatorProjLp μG p 𝕜 K hK).comp (A - B)) ∧
        IsCompactOperator ((A - B).comp (indicatorProjLp μG p 𝕜 K hK))) := by
  classical
  have : T2Space G := HomogeneousGroup.t2Space G
  have : LocallyCompactSpace G := HomogeneousGroup.locallyCompactSpace G
  have : OpensMeasurableSpace G := BorelSpace.opensMeasurable
  have hAB : IsLocalType (A - B) := isLocalType_sub hA hB
  have hcomp_pt : ∀ g : G, ∃ t : PosReal,
      IsCompactOperator ((indicatorProjLp μG p 𝕜
          ((⟨t, g⟩ : HomogeneousSemidirect G) • F_e)
          (HomogeneousSemidirect.measurableSet_smul_set
            (⟨t, g⟩ : HomogeneousSemidirect G) hFe)).comp
        ((A - B).comp (indicatorProjLp μG p 𝕜
          ((⟨t, g⟩ : HomogeneousSemidirect G) • F_e)
          (HomogeneousSemidirect.measurableSet_smul_set
            (⟨t, g⟩ : HomogeneousSemidirect G) hFe)))) := fun g ↦ by
    obtain ⟨t, _, ht⟩ := hsmall 1 zero_lt_one; refine ⟨t, ?_⟩
    rw [← altSimonenkoPresymbol_def F_e hFe,
      ← isCompactOperator_simonenkoPresymbol_iff_alt F_e hFe,
      ← simonenkoSymbol_def F_e hFe, simonenkoSymbol_sub F_e hFe]; exact ht g
  have hK_both : ∀ K : Set G, IsCompact K → ∀ hK : MeasurableSet K,
      IsCompactOperator ((indicatorProjLp μG p 𝕜 K hK).comp (A - B)) ∧
      IsCompactOperator ((A - B).comp (indicatorProjLp μG p 𝕜 K hK)) := fun K hKc hK ↦ by
    let V : G → Set G := fun g ↦
      interior ((⟨(hcomp_pt g).choose, g⟩ : HomogeneousSemidirect G) • F_e)
    have hW_ex : ∀ g : G, ∃ W : Set G, W ∈ 𝓝 g ∧ IsClosed W ∧ W ⊆ V g := fun g ↦
      exists_mem_nhds_isClosed_subset
        (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr
          (smul_mem_nhds_of_mem_nhds_one hF_nhds g (hcomp_pt g).choose)))
    let W : G → Set G := fun g ↦ (hW_ex g).choose
    have hW_nhds : ∀ g, W g ∈ 𝓝 g := fun g ↦ (hW_ex g).choose_spec.1
    have hW_closed : ∀ g, IsClosed (W g) := fun g ↦ (hW_ex g).choose_spec.2.1
    have hW_sub : ∀ g, W g ⊆ V g := fun g ↦ (hW_ex g).choose_spec.2.2
    have hW_meas : ∀ g, MeasurableSet (W g) := fun g ↦ (hW_closed g).measurableSet
    let U : G → Set G := fun g ↦ interior (W g)
    have hU_open : ∀ g, IsOpen (U g) := fun _ ↦ isOpen_interior
    have hU_cov : K ⊆ ⋃ g : G, U g := fun g _ ↦
      Set.mem_iUnion.mpr ⟨g, mem_interior_iff_mem_nhds.mpr (hW_nhds g)⟩
    obtain ⟨s, hs⟩ := hKc.elim_finite_subcover U hU_open hU_cov
    have hK_cov : K ⊆ ⋃ g ∈ s, W g := fun x hx ↦ by
      obtain ⟨g, hgs, hxg⟩ := Set.mem_iUnion₂.mp (hs hx)
      exact Set.mem_iUnion₂.mpr ⟨g, hgs, interior_subset hxg⟩
    have heach : ∀ g : G,
        IsCompactOperator ((indicatorProjLp μG p 𝕜 (W g) (hW_meas g)).comp (A - B)) ∧
        IsCompactOperator ((A - B).comp (indicatorProjLp μG p 𝕜 (W g) (hW_meas g))) := fun g ↦
      ⟨hAB.isCompactOperator_indicatorProjLp_comp (hW_closed g) (hW_meas g) (hW_sub g)
          (hcomp_pt g).choose_spec,
       hAB.isCompactOperator_comp_indicatorProjLp (hW_closed g) (hW_meas g) (hW_sub g)
          (hcomp_pt g).choose_spec⟩
    by_cases hs_empty : s = ∅
    · subst hs_empty
      have hKe : K = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        have := hK_cov hx; simp at this
      have hPK0 : indicatorProjLp (E := E) μG p 𝕜 K hK = 0 :=
        (indicatorProjLp_congr hKe hK MeasurableSet.empty).trans indicatorProjLp_empty
      rw [hPK0, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
      exact ⟨isCompactOperator_zero_clm, isCompactOperator_zero_clm⟩
    · obtain ⟨g₀, hg₀⟩ := Finset.nonempty_iff_ne_empty.mpr hs_empty
      let sP := s.powerset.filter Finset.Nonempty
      let I : Finset G → Set G := fun J ↦ ⋂ g ∈ J, W g
      have hIm : ∀ J, MeasurableSet (I J) := fun J ↦
        MeasurableSet.biInter J.countable_toSet fun g _ ↦ hW_meas g
      let PK : LpG →L[𝕜] LpG := indicatorProjLp μG p 𝕜 K hK
      let Q : Finset G → LpG →L[𝕜] LpG := fun J ↦ indicatorProjLp μG p 𝕜 (I J) (hIm J)
      let rep : Finset G → G := fun J ↦ if hJ : J.Nonempty then hJ.choose else g₀
      have hrep_mem : ∀ {J}, J ∈ sP → rep J ∈ J := fun {J} hJ ↦ by
        have hne : J.Nonempty := (Finset.mem_filter.mp hJ).2
        dsimp only [rep]; simp only [hne, ↓reduceDIte]; exact hne.choose_spec
      refine ⟨?_, ?_⟩
      · have hPK_eq : PK = ∑ J ∈ sP, ((-1 : ℤ) ^ (J.card - 1)) •
            ((PK.comp (Q (J.erase (rep J)))).comp
              (indicatorProjLp μG p 𝕜 (W (rep J)) (hW_meas (rep J)))) := by
          conv_lhs =>
            rw [show PK = indicatorProjLp μG p 𝕜 K hK from rfl,
              indicatorProjLp_eq_sum_powerset_of_subset hK s W hW_meas hK_cov]
          refine Finset.sum_congr rfl fun J hJ ↦ ?_
          congr 1; rw [ContinuousLinearMap.comp_assoc]; congr 1
          change indicatorProjLp μG p 𝕜 (I J) (hIm J) =
            (indicatorProjLp μG p 𝕜 (I (J.erase (rep J))) (hIm (J.erase (rep J)))).comp
              (indicatorProjLp μG p 𝕜 (W (rep J)) (hW_meas (rep J)))
          dsimp only [I]
          rw [indicatorProjLp_biInter_eq_comp_erase J (hrep_mem hJ) W hW_meas,
            indicatorProjLp_comm]
        have hcomp_eq : PK.comp (A - B) = ∑ J ∈ sP, ((-1 : ℤ) ^ (J.card - 1)) •
            ((PK.comp (Q (J.erase (rep J)))).comp
              ((indicatorProjLp μG p 𝕜 (W (rep J)) (hW_meas (rep J))).comp (A - B))) := by
          conv_lhs => rw [hPK_eq, ContinuousLinearMap.finsetSum_comp]
          refine Finset.sum_congr rfl fun J _ ↦ ?_
          rw [zsmul_clm_comp, ContinuousLinearMap.comp_assoc]
        rw [hcomp_eq]
        exact isCompactOperator_sum_clm _ fun J _ ↦
          zsmul_clm_compact (isCompactOperator_comp_left_clm (heach (rep J)).1)
      · have hPK_eq : PK = ∑ J ∈ sP, ((-1 : ℤ) ^ (J.card - 1)) •
            ((indicatorProjLp μG p 𝕜 (W (rep J)) (hW_meas (rep J))).comp
              ((Q (J.erase (rep J))).comp PK)) := by
          conv_lhs =>
            rw [show PK = indicatorProjLp μG p 𝕜 K hK from rfl,
              indicatorProjLp_eq_sum_powerset_of_subset_right hK s W hW_meas hK_cov]
          refine Finset.sum_congr rfl fun J hJ ↦ ?_
          congr 1; rw [← ContinuousLinearMap.comp_assoc]; congr 1
          change indicatorProjLp μG p 𝕜 (I J) (hIm J) =
            (indicatorProjLp μG p 𝕜 (W (rep J)) (hW_meas (rep J))).comp
              (indicatorProjLp μG p 𝕜 (I (J.erase (rep J))) (hIm (J.erase (rep J))))
          exact indicatorProjLp_biInter_eq_comp_erase J (hrep_mem hJ) W hW_meas
        have hcomp_eq : (A - B).comp PK = ∑ J ∈ sP, ((-1 : ℤ) ^ (J.card - 1)) •
            (((A - B).comp (indicatorProjLp μG p 𝕜 (W (rep J)) (hW_meas (rep J)))).comp
              ((Q (J.erase (rep J))).comp PK)) := by
          conv_lhs => rw [hPK_eq, ContinuousLinearMap.comp_finsetSum]
          refine Finset.sum_congr rfl fun J _ ↦ ?_
          rw [comp_zsmul_clm, ContinuousLinearMap.comp_assoc]
        rw [hcomp_eq]
        exact isCompactOperator_sum_clm _ fun J _ ↦
          zsmul_clm_compact (isCompactOperator_comp_right_clm (heach (rep J)).2)
  have hloc_all : ∀ g : G, LocallyEquivAt A B g := fun g ε hε ↦ by
    obtain ⟨K, hK_cpt, hK_nhds⟩ := exists_compact_mem_nhds g
    have hK_meas : MeasurableSet K := hK_cpt.isClosed.measurableSet
    obtain ⟨hKL, hKR⟩ := hK_both K hK_cpt hK_meas
    refine ⟨K, hK_nhds, hK_meas, ?_, ?_⟩
    · rwa [ContinuousLinearMap.essentialNorm_eq_zero_of_isCompactOperator (by convert hKR)]
    · rwa [ContinuousLinearMap.essentialNorm_eq_zero_of_isCompactOperator (by convert hKL)]
  exact ⟨fun g ↦ (locallyEquivAtSymbol_iff_locallyEquivAt hFc hF_nhds hFe hA hB g).mpr (hloc_all g),
    hloc_all, hK_both⟩

/-- Corollary `\label{co:hardy-behaviour}` (lines 616–621) specialized to exact symbol equality
on arbitrarily small scales: `A` and `B` are locally equivalent everywhere on `G`, and
`P_K ∘L (A - B)` and `(A - B) ∘L P_K` are compact for every compact measurable `K ⊆ G`. -/
theorem locallyEquivAt_of_forall_simonenkoSymbol_eq {F_e : Set G} (hFc : IsCompact F_e)
    (hF_nhds : F_e ∈ 𝓝 (1 : G)) (hFe : MeasurableSet F_e)
    {A B : LpG →L[𝕜] LpG} (hA : IsLocalType A) (hB : IsLocalType B)
    (heq : ∀ ε > 0, ∃ t : PosReal, t.val < ε ∧
      ∀ g : G, simonenkoSymbol F_e hFe A ⟨t, g⟩ = simonenkoSymbol F_e hFe B ⟨t, g⟩) :
    (∀ g : G, LocallyEquivAtSymbol F_e hFe A B g) ∧ (∀ g : G, LocallyEquivAt A B g) ∧
      (∀ K : Set G, IsCompact K → ∀ hK : MeasurableSet K,
        IsCompactOperator ((indicatorProjLp μG p 𝕜 K hK).comp (A - B)) ∧
        IsCompactOperator ((A - B).comp (indicatorProjLp μG p 𝕜 K hK))) :=
  locallyEquivAt_of_forall_simonenkoSymbol_sub_compact hFc hF_nhds hFe hA hB fun ε hε ↦ by
    obtain ⟨t, ht_lt, ht_eq⟩ := heq ε hε
    refine ⟨t, ht_lt, fun g ↦ ?_⟩; rw [ht_eq g, sub_self]; exact isCompactOperator_zero_clm

/-- If two local-type operators agree on `simonenkoSymbol` at arbitrarily small scales and their
difference is supported on a compact measurable set `K` (in the sense that
`P_K ∘L (A - B) = A - B` or `(A - B) ∘L P_K = A - B`), then `A - B` is compact. -/
theorem isCompactOperator_sub_of_compactSupport_of_forall_simonenkoSymbol_eq
    {F_e : Set G} (hFc : IsCompact F_e) (hF_nhds : F_e ∈ 𝓝 (1 : G)) (hFe : MeasurableSet F_e)
    {A B : LpG →L[𝕜] LpG} (hA : IsLocalType A) (hB : IsLocalType B)
    {K : Set G} (hKc : IsCompact K) (hK : MeasurableSet K)
    (hsupp : (indicatorProjLp μG p 𝕜 K hK).comp (A - B) = A - B ∨
      (A - B).comp (indicatorProjLp μG p 𝕜 K hK) = A - B)
    (heq : ∀ ε > 0, ∃ t : PosReal, t.val < ε ∧
      ∀ g : G, simonenkoSymbol F_e hFe A ⟨t, g⟩ = simonenkoSymbol F_e hFe B ⟨t, g⟩) :
    IsCompactOperator (A - B) := by
  obtain ⟨hKL, hKR⟩ :=
    (locallyEquivAt_of_forall_simonenkoSymbol_eq hFc hF_nhds hFe hA hB heq).2.2 K hKc hK
  rcases hsupp with hL | hR <;> [rwa [← hL]; rwa [← hR]]

end PresymbolDecomposition

end Papers.arxiv_1201_1749.HomogeneousLocalization
