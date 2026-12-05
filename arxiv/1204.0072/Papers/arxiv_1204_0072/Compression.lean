module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangming Lang, Qingguo Li, Lankun Guo,
   "Generalized fuzzy rough sets based on fuzzy coverings", arXiv:1204.0072 (v1),
   https://arxiv.org/abs/1204.0072. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Setoid.Partition
public import Papers.arxiv_1204_0072.Basic
public import Papers.arxiv_1204_0072.ConsistentMaps
public import Papers.arxiv_1204_0072.CoveringOperations

import Mathlib.Tactic.FinCases

/-!
# Data Compression of Fuzzy Covering Information Systems

Formalizes the core theory of Section 5.1 (`main.tex`, lines
2180–2367 and Table 2 at lines 2828–2844) of `arXiv:1204.0072v1` (*Generalized fuzzy rough sets
based on fuzzy coverings*, by Guangming Lang, Qingguo Li, and Lankun Guo). Example 5.8 (Table 3)
and dynamic compression (Section 5.2, Tables 4–5) live in
`Papers/arxiv_1204_0072/CompressionExamples.lean` and
`Papers/arxiv_1204_0072/DynamicCompression.lean`.

1. **Induced systems, homomorphisms, and reduct preservation (Definitions 5.1–5.3, Theorem 5.4,
   Corollary 5.5)**: finiteness and induced-covering pushforward identities for
   `systemPushforward`, `IsHomomorphism.subset`, injectivity of `coveringPushforward`, `IsReduct`
   equivalence under a homomorphism, and preservation of `IsIndispensable`, `IsSuperfluous`, and
   `systemCore`.
2. **Partitions, Table 2, Algorithm 5.7 discrepancy, and repairs (Definition 5.6, Algorithm 5.7)**:
   `Setoid.IsPartition` for `coveringSetoid` and `systemSetoid`, Table 2 block intersections, the
   `Fin 2` counterexample `alg5_7_counterexample`, conditional repair
   `alg5_7_repaired_of_fiber_consistent`, and unconditional universal repair
   `alg5_7_repaired_universal` via `consistentCoveringSetoid` and `consistentSystemSetoid`.

## Source correspondence and formalization notes

Section 5.1 (`main.tex:2180–2367`) and Table 2 (`main.tex:2828–2844`) of
`main.tex` (`arXiv:1204.0072v1`).

- **Algorithm 5.7 (`main.tex:2331–2358`)**: Quotienting by `U₁ / Δ₁` (`systemSetoid`, equality of
  coverings' point neighborhoods) does not guarantee `IsHomomorphism q Δ₁` and can break reduct
  equivalence (`alg5_7_counterexample`). Repaired unconditionally by quotienting by
  `consistentSystemSetoid`, and conditionally under fiber consistency of `systemSetoid`-classes.
-/

public section

namespace Papers.arxiv_1204_0072

open FuzzySet

section PrivateHelpers

private def fn2 {α : Type*} (a0 a1 : α) : Fin 2 → α
  | 0 => a0
  | 1 => a1

@[simp] private lemma fn2_0 {α : Type*} (a0 a1 : α) : fn2 a0 a1 0 = a0 := rfl
@[simp] private lemma fn2_1 {α : Type*} (a0 a1 : α) : fn2 a0 a1 1 = a1 := rfl

private lemma fin2_eq (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma fin2_le {A B : Fin 2 → unitInterval}
    (h0 : (A 0 : ℝ) ≤ B 0) (h1 : (A 1 : ℝ) ≤ B 1) : A ≤ B := fun i ↦ by
  rcases fin2_eq i with rfl | rfl <;> assumption

private lemma familyInducedCovering_congr {U : Type*} {Δ₁ Δ₂ : Set (FuzzyCovering U)}
    (hEq : Δ₁ = Δ₂) (h₁ : Δ₁.Finite) (hfin₁ : ∀ 𝒞 ∈ Δ₁, 𝒞.carrier.Finite)
    (h₂ : Δ₂.Finite) (hfin₂ : ∀ 𝒞 ∈ Δ₂, 𝒞.carrier.Finite) :
    familyInducedCovering Δ₁ h₁ hfin₁ = familyInducedCovering Δ₂ h₂ hfin₂ := by
  subst hEq; rfl

private lemma image_sdiff_singleton_of_injOn {α β : Type*} {g : α → β} {P : Set α} {a : α}
    (hInj : Set.InjOn g P) (ha : a ∈ P) : g '' (P \ {a}) = (g '' P) \ {g a} := by
  ext y
  constructor
  · rintro ⟨x, ⟨hxP, hne⟩, rfl⟩
    exact ⟨⟨x, hxP, rfl⟩, fun hy ↦ hne (hInj hxP ha hy)⟩
  · rintro ⟨⟨x, hxP, rfl⟩, hne⟩
    exact ⟨x, ⟨hxP, fun hxa ↦ hne (congrArg g hxa)⟩, rfl⟩

end PrivateHelpers

/-!
### Induced Systems, Homomorphisms, and Reduct Preservation (`main.tex:2189–2302`)

Formalizes Definitions 5.1–5.3, Theorem 5.4, and Corollary 5.5.
-/

section ReductPreservation

variable {U₁ U₂ : Type*}

/-- The pushforward family `systemPushforward f hf Δ` is finite whenever `Δ` is finite. -/
theorem systemPushforward_finite (f : U₁ → U₂) (hf : Function.Surjective f)
    {Δ : Set (FuzzyCovering U₁)} (hΔ : Δ.Finite) : (systemPushforward f hf Δ).Finite :=
  hΔ.image _

/-- Every member of `systemPushforward f hf Δ` has a finite carrier when every member of `Δ`
does. -/
theorem systemPushforward_members_finite (f : U₁ → U₂) (hf : Function.Surjective f)
    {Δ : Set (FuzzyCovering U₁)} (hfin : ∀ 𝒞 ∈ Δ, 𝒞.carrier.Finite) :
    ∀ 𝒟 ∈ systemPushforward f hf Δ, 𝒟.carrier.Finite := by
  rintro _ ⟨𝒞, h𝒞, rfl⟩
  exact coveringPushforward_finite f hf (hfin 𝒞 h𝒞)

/-- The carrier of the covering induced by `systemPushforward f hhom.1 Δ` equals the
pointwise Zadeh pushforward image of `(familyInducedCovering Δ hΔ hfin).carrier`. -/
theorem systemPushforward_carrier_eq {f : U₁ → U₂} {Δ : Set (FuzzyCovering U₁)}
    (hhom : IsHomomorphism f Δ) (hΔ : Δ.Finite) (hfin : ∀ 𝒞 ∈ Δ, 𝒞.carrier.Finite) :
    (familyInducedCovering (systemPushforward f hhom.1 Δ)
      (systemPushforward_finite f hhom.1 hΔ)
      (systemPushforward_members_finite f hhom.1 hfin)).carrier =
      fuzzyPushforward f '' (familyInducedCovering Δ hΔ hfin).carrier := by
  rw [← coveringPushforward_familyInducedCovering_of_isConsistent hhom.1 hΔ hfin hhom.2,
    coveringPushforward_carrier]

/-- Any subset of a family preserving a homomorphism inherits the homomorphism property. -/
theorem IsHomomorphism.subset {f : U₁ → U₂} {Δ P : Set (FuzzyCovering U₁)}
    (hhom : IsHomomorphism f Δ) (hP : P ⊆ Δ) : IsHomomorphism f P :=
  ⟨hhom.1, fun 𝒞 h𝒞 ↦ hhom.2 𝒞 (hP h𝒞)⟩

/-- On any family of fuzzy coverings with respect to which `f` is consistent,
`coveringPushforward f hf` is injective. -/
theorem coveringPushforward_injOn_of_consistent {f : U₁ → U₂} (hf : Function.Surjective f)
    {Δ : Set (FuzzyCovering U₁)} (hcons : ∀ 𝒞 ∈ Δ, IsConsistent f 𝒞) :
    Set.InjOn (coveringPushforward f hf) Δ := by
  intro 𝒞₁ h₁ 𝒞₂ h₂ hEq
  have hpb := congrArg (coveringPullback f hf) hEq
  rwa [coveringPullback_coveringPushforward_of_isConsistent hf (hcons 𝒞₁ h₁),
    coveringPullback_coveringPushforward_of_isConsistent hf (hcons 𝒞₂ h₂)] at hpb

/-- Any homomorphism `f` from `(U₁, Δ)` to `(U₂, f(Δ))` induces an injective map on `Δ` via
`coveringPushforward`. -/
theorem coveringPushforward_injOn_of_homomorphism {f : U₁ → U₂} {Δ : Set (FuzzyCovering U₁)}
    (hhom : IsHomomorphism f Δ) : Set.InjOn (coveringPushforward f hhom.1) Δ :=
  coveringPushforward_injOn_of_consistent hhom.1 hhom.2

private lemma familyInducedCovering_pushforward_eq_iff {f : U₁ → U₂}
    {Δ P₁ P₂ : Set (FuzzyCovering U₁)} (hhom : IsHomomorphism f Δ) (hΔ : Δ.Finite)
    (hfin : ∀ 𝒞 ∈ Δ, 𝒞.carrier.Finite) (hP₁ : P₁ ⊆ Δ) (hP₂ : P₂ ⊆ Δ) :
    familyInducedCovering P₁ (hΔ.subset hP₁) (fun 𝒞 h𝒞 ↦ hfin 𝒞 (hP₁ h𝒞)) =
        familyInducedCovering P₂ (hΔ.subset hP₂) (fun 𝒞 h𝒞 ↦ hfin 𝒞 (hP₂ h𝒞)) ↔
      familyInducedCovering (systemPushforward f hhom.1 P₁)
          (systemPushforward_finite f hhom.1 (hΔ.subset hP₁))
          (systemPushforward_members_finite f hhom.1 fun 𝒞 h𝒞 ↦ hfin 𝒞 (hP₁ h𝒞)) =
        familyInducedCovering (systemPushforward f hhom.1 P₂)
          (systemPushforward_finite f hhom.1 (hΔ.subset hP₂))
          (systemPushforward_members_finite f hhom.1 fun 𝒞 h𝒞 ↦ hfin 𝒞 (hP₂ h𝒞)) := by
  constructor
  · intro hEq
    rw [← coveringPushforward_familyInducedCovering_of_isConsistent hhom.1 (hΔ.subset hP₁)
        (fun 𝒞 h𝒞 ↦ hfin 𝒞 (hP₁ h𝒞)) (hhom.subset hP₁).2,
      ← coveringPushforward_familyInducedCovering_of_isConsistent hhom.1 (hΔ.subset hP₂)
        (fun 𝒞 h𝒞 ↦ hfin 𝒞 (hP₂ h𝒞)) (hhom.subset hP₂).2, hEq]
  · intro hEq
    have hpush : coveringPushforward f hhom.1
          (familyInducedCovering P₁ (hΔ.subset hP₁) (fun 𝒞 h𝒞 ↦ hfin 𝒞 (hP₁ h𝒞))) =
        coveringPushforward f hhom.1
          (familyInducedCovering P₂ (hΔ.subset hP₂) (fun 𝒞 h𝒞 ↦ hfin 𝒞 (hP₂ h𝒞))) := by
      rw [coveringPushforward_familyInducedCovering_of_isConsistent hhom.1 (hΔ.subset hP₁)
          (fun 𝒞 h𝒞 ↦ hfin 𝒞 (hP₁ h𝒞)) (hhom.subset hP₁).2,
        coveringPushforward_familyInducedCovering_of_isConsistent hhom.1 (hΔ.subset hP₂)
          (fun 𝒞 h𝒞 ↦ hfin 𝒞 (hP₂ h𝒞)) (hhom.subset hP₂).2]
      exact hEq
    have hpb := congrArg (coveringPullback f hhom.1) hpush
    rwa [coveringPullback_coveringPushforward_of_isConsistent hhom.1
        (IsConsistent.familyInducedCovering (hΔ.subset hP₁)
          (fun 𝒞 h𝒞 ↦ hfin 𝒞 (hP₁ h𝒞)) (hhom.subset hP₁).2),
      coveringPullback_coveringPushforward_of_isConsistent hhom.1
        (IsConsistent.familyInducedCovering (hΔ.subset hP₂)
          (fun 𝒞 h𝒞 ↦ hfin 𝒞 (hP₂ h𝒞)) (hhom.subset hP₂).2)] at hpb

private lemma familyInducedCovering_sdiff_pushforward {f : U₁ → U₂}
    {Δ P : Set (FuzzyCovering U₁)} {𝒞 : FuzzyCovering U₁} (hhom : IsHomomorphism f Δ)
    (hΔ : Δ.Finite) (hfin : ∀ 𝒟 ∈ Δ, 𝒟.carrier.Finite) (hP : P ⊆ Δ) (h𝒞 : 𝒞 ∈ P)
    (h₁ : (systemPushforward f hhom.1 P \ {coveringPushforward f hhom.1 𝒞}).Finite)
    (hfin₁ : ∀ 𝒟 ∈ systemPushforward f hhom.1 P \ {coveringPushforward f hhom.1 𝒞},
      𝒟.carrier.Finite) :
    familyInducedCovering (systemPushforward f hhom.1 P \ {coveringPushforward f hhom.1 𝒞})
        h₁ hfin₁ =
      familyInducedCovering (systemPushforward f hhom.1 (P \ {𝒞}))
        (systemPushforward_finite f hhom.1 (hΔ.subset hP).sdiff)
        (systemPushforward_members_finite f hhom.1 fun 𝒟 h𝒟 ↦ hfin 𝒟 (hP h𝒟.1)) :=
  familyInducedCovering_congr
    (image_sdiff_singleton_of_injOn
      ((coveringPushforward_injOn_of_homomorphism hhom).mono hP) h𝒞).symm
    h₁ hfin₁ _ _

/-- Reduct preservation under homomorphisms: `P ⊆ Δ` is a reduct of `Δ` if and only if
`systemPushforward f hhom.1 P` is a reduct of `systemPushforward f hhom.1 Δ`. -/
theorem isReduct_systemPushforward_iff {f : U₁ → U₂} {Δ P : Set (FuzzyCovering U₁)}
    (hhom : IsHomomorphism f Δ) (hΔ : Δ.Finite) (hfin : ∀ 𝒞 ∈ Δ, 𝒞.carrier.Finite)
    (hP : P ⊆ Δ) :
    IsReduct Δ hΔ hfin P ↔
      IsReduct (systemPushforward f hhom.1 Δ) (systemPushforward_finite f hhom.1 hΔ)
        (systemPushforward_members_finite f hhom.1 hfin) (systemPushforward f hhom.1 P) := by
  have heqv := familyInducedCovering_pushforward_eq_iff hhom hΔ hfin hP Set.Subset.rfl
  constructor
  · rintro ⟨_, hCov, hMin⟩
    refine ⟨Set.image_mono hP, heqv.mp hCov, ?_⟩
    rintro _ ⟨𝒞, h𝒞P, rfl⟩ hBad
    apply hMin 𝒞 h𝒞P
    refine (familyInducedCovering_pushforward_eq_iff hhom hΔ hfin
      (Set.sdiff_subset.trans hP) Set.Subset.rfl).mpr ?_
    exact (familyInducedCovering_sdiff_pushforward hhom hΔ hfin hP h𝒞P _ _).symm.trans hBad
  · rintro ⟨_, hCov, hMin⟩
    refine ⟨hP, heqv.mpr hCov, ?_⟩
    intro 𝒞 h𝒞P hBad
    apply hMin (coveringPushforward f hhom.1 𝒞) ⟨𝒞, h𝒞P, rfl⟩
    refine (familyInducedCovering_sdiff_pushforward hhom hΔ hfin hP h𝒞P _ _).trans ?_
    exact (familyInducedCovering_pushforward_eq_iff hhom hΔ hfin
      (Set.sdiff_subset.trans hP) Set.Subset.rfl).mp hBad

/-- Converse reduct lifting: every reduct `Q` of the pushforward system
`systemPushforward f hhom.1 Δ` arises as `systemPushforward f hhom.1 P` for a reduct
`P ⊆ Δ` of `Δ`. -/
theorem isReduct_of_systemPushforward_reduct {f : U₁ → U₂} {Δ : Set (FuzzyCovering U₁)}
    {Q : Set (FuzzyCovering U₂)} (hhom : IsHomomorphism f Δ) (hΔ : Δ.Finite)
    (hfin : ∀ 𝒞 ∈ Δ, 𝒞.carrier.Finite)
    (hQ : IsReduct (systemPushforward f hhom.1 Δ) (systemPushforward_finite f hhom.1 hΔ)
      (systemPushforward_members_finite f hhom.1 hfin) Q) :
    ∃ P ⊆ Δ, systemPushforward f hhom.1 P = Q ∧ IsReduct Δ hΔ hfin P := by
  let P : Set (FuzzyCovering U₁) := Δ ∩ coveringPushforward f hhom.1 ⁻¹' Q
  have himg : systemPushforward f hhom.1 P = Q := by
    ext 𝒟; constructor
    · rintro ⟨𝒞, ⟨_, hmem⟩, rfl⟩; exact hmem
    · intro h𝒟; obtain ⟨𝒞, h𝒞Δ, rfl⟩ := hQ.1 h𝒟; exact ⟨𝒞, ⟨h𝒞Δ, h𝒟⟩, rfl⟩
  refine ⟨P, Set.inter_subset_left, himg,
    (isReduct_systemPushforward_iff hhom hΔ hfin Set.inter_subset_left).mpr ?_⟩
  rwa [himg]

/-- Superfluity equivalence under a homomorphism for any covering `𝒞 ∈ Δ`. -/
theorem isSuperfluous_systemPushforward_iff {f : U₁ → U₂} {Δ : Set (FuzzyCovering U₁)}
    {𝒞 : FuzzyCovering U₁} (hhom : IsHomomorphism f Δ) (hΔ : Δ.Finite)
    (hfin : ∀ 𝒟 ∈ Δ, 𝒟.carrier.Finite) (h𝒞 : 𝒞 ∈ Δ) :
    IsSuperfluous Δ hΔ hfin 𝒞 ↔
      IsSuperfluous (systemPushforward f hhom.1 Δ) (systemPushforward_finite f hhom.1 hΔ)
        (systemPushforward_members_finite f hhom.1 hfin) (coveringPushforward f hhom.1 𝒞) := by
  have hmem : coveringPushforward f hhom.1 𝒞 ∈ systemPushforward f hhom.1 Δ := ⟨𝒞, h𝒞, rfl⟩
  have heqv := familyInducedCovering_pushforward_eq_iff (P₁ := Δ \ {𝒞}) hhom hΔ hfin
    Set.sdiff_subset Set.Subset.rfl
  simp only [isSuperfluous_iff, h𝒞, hmem, true_and]
  constructor
  · intro hEq
    exact (familyInducedCovering_sdiff_pushforward hhom hΔ hfin Set.Subset.rfl h𝒞 _ _).trans
      (heqv.mp hEq)
  · intro hEq
    exact heqv.mpr
      ((familyInducedCovering_sdiff_pushforward hhom hΔ hfin Set.Subset.rfl h𝒞 _ _).symm.trans
        hEq)

/-- Indispensability equivalence under a homomorphism for any covering `𝒞 ∈ Δ`. -/
theorem isIndispensable_systemPushforward_iff {f : U₁ → U₂} {Δ : Set (FuzzyCovering U₁)}
    {𝒞 : FuzzyCovering U₁} (hhom : IsHomomorphism f Δ) (hΔ : Δ.Finite)
    (hfin : ∀ 𝒟 ∈ Δ, 𝒟.carrier.Finite) (h𝒞 : 𝒞 ∈ Δ) :
    IsIndispensable Δ hΔ hfin 𝒞 ↔
      IsIndispensable (systemPushforward f hhom.1 Δ) (systemPushforward_finite f hhom.1 hΔ)
        (systemPushforward_members_finite f hhom.1 hfin) (coveringPushforward f hhom.1 𝒞) := by
  have hmem : coveringPushforward f hhom.1 𝒞 ∈ systemPushforward f hhom.1 Δ := ⟨𝒞, h𝒞, rfl⟩
  simp only [isIndispensable_iff, h𝒞, hmem, true_and, not_iff_not]
  exact isSuperfluous_systemPushforward_iff hhom hΔ hfin h𝒞

/-- Core preservation under a homomorphism: `f(Core(Δ)) = Core(f(Δ))`, together with both the
restricted pushforward preimage identity and the elementwise pullback-image identity. -/
theorem systemCore_systemPushforward {f : U₁ → U₂} {Δ : Set (FuzzyCovering U₁)}
    (hhom : IsHomomorphism f Δ) (hΔ : Δ.Finite) (hfin : ∀ 𝒟 ∈ Δ, 𝒟.carrier.Finite) :
    systemPushforward f hhom.1 (systemCore Δ hΔ hfin) =
        systemCore (systemPushforward f hhom.1 Δ) (systemPushforward_finite f hhom.1 hΔ)
          (systemPushforward_members_finite f hhom.1 hfin) ∧
      Δ ∩ (coveringPushforward f hhom.1 ⁻¹'
        systemCore (systemPushforward f hhom.1 Δ) (systemPushforward_finite f hhom.1 hΔ)
          (systemPushforward_members_finite f hhom.1 hfin)) =
        systemCore Δ hΔ hfin ∧
      coveringPullback f hhom.1 ''
        systemCore (systemPushforward f hhom.1 Δ) (systemPushforward_finite f hhom.1 hΔ)
          (systemPushforward_members_finite f hhom.1 hfin) =
        systemCore Δ hΔ hfin := by
  refine ⟨?_, ?_, ?_⟩
  · ext 𝒟
    simp only [mem_systemPushforward_iff, mem_systemCore_iff]
    constructor
    · rintro ⟨𝒞, hInd, rfl⟩
      exact (isIndispensable_systemPushforward_iff hhom hΔ hfin hInd.1).mp hInd
    · intro hInd
      obtain ⟨𝒞, h𝒞Δ, rfl⟩ := hInd.1
      exact ⟨𝒞, (isIndispensable_systemPushforward_iff hhom hΔ hfin h𝒞Δ).mpr hInd, rfl⟩
  · ext 𝒞
    simp only [Set.mem_inter_iff, Set.mem_preimage, mem_systemCore_iff]
    constructor
    · rintro ⟨h𝒞Δ, hInd⟩; exact (isIndispensable_systemPushforward_iff hhom hΔ hfin h𝒞Δ).mpr hInd
    · intro hInd
      exact ⟨hInd.1, (isIndispensable_systemPushforward_iff hhom hΔ hfin hInd.1).mp hInd⟩
  · ext 𝒞
    simp only [Set.mem_image, mem_systemCore_iff]
    constructor
    · rintro ⟨𝒟, hInd, rfl⟩
      obtain ⟨𝒞₀, h𝒞₀Δ, rfl⟩ := hInd.1
      rw [coveringPullback_coveringPushforward_of_isConsistent hhom.1 (hhom.2 𝒞₀ h𝒞₀Δ)]
      exact (isIndispensable_systemPushforward_iff hhom hΔ hfin h𝒞₀Δ).mpr hInd
    · intro hInd
      refine ⟨coveringPushforward f hhom.1 𝒞,
        (isIndispensable_systemPushforward_iff hhom hΔ hfin hInd.1).mp hInd,
        coveringPullback_coveringPushforward_of_isConsistent hhom.1 (hhom.2 𝒞 hInd.1)⟩

end ReductPreservation

/-!
### Partitions, Table 2, Algorithm 5.7 Discrepancy, and Repairs (`main.tex:2304–2367`, `2828–2844`)

Formalizes Definition 5.6, the Table 2 class-intersection identity, the `Fin 2` counterexample
to Algorithm 5.7 as stated, and both conditional and unconditional repairs.
-/

section PartitionsAndAlgorithm5_7

variable {U U₁ U₂ : Type*}

/-- The equivalence classes of `coveringSetoid 𝒞` form a partition of `U`. -/
theorem coveringPartition_isPartition (𝒞 : FuzzyCovering U) :
    Setoid.IsPartition (coveringSetoid 𝒞).classes :=
  Setoid.isPartition_classes (coveringSetoid 𝒞)

/-- The equivalence classes of `systemSetoid Δ` form a partition of `U`. -/
theorem systemPartition_isPartition (Δ : Set (FuzzyCovering U)) :
    Setoid.IsPartition (systemSetoid Δ).classes :=
  Setoid.isPartition_classes (systemSetoid Δ)

/-- Block-intersection identity: the `systemSetoid Δ`-class of `x` is the intersection of the
`coveringSetoid 𝒞`-classes of `x` across `𝒞 ∈ Δ`. -/
theorem systemSetoid_class_eq_iInter (Δ : Set (FuzzyCovering U)) (x : U) :
    {y : U | (systemSetoid Δ).r x y} = ⋂ 𝒞 ∈ Δ, {y : U | (coveringSetoid 𝒞).r x y} := by
  ext y
  simp only [Set.mem_ofPred_eq, systemSetoid_rel_iff, Set.mem_iInter, coveringSetoid_rel_iff]

private noncomputable def alg5_7_C1_set : Fin 2 → unitInterval :=
  fn2 (mkUnit 0.5) (mkUnit 0.5)

private noncomputable def alg5_7_C2_setA : Fin 2 → unitInterval :=
  fn2 1 (mkUnit 0.2)

private noncomputable def alg5_7_C2_setB : Fin 2 → unitInterval :=
  fn2 (mkUnit 0.2) 1

/-- First covering on `Fin 2` in the counterexample to the unguarded quotient algorithm. -/
noncomputable def alg5_7_C1 : FuzzyCovering (Fin 2) where
  carrier := {alg5_7_C1_set}
  nonNull_mem := by rintro _ rfl; exact ⟨0, by change (0 : ℝ) < 0.5; norm_num⟩
  cover_pos x := lt_sSup_iff.mpr ⟨alg5_7_C1_set x, ⟨alg5_7_C1_set, rfl, rfl⟩, by
    rcases fin2_eq x with rfl | rfl <;> change (0 : ℝ) < 0.5 <;> norm_num⟩

/-- Second covering on `Fin 2` in the counterexample to the unguarded quotient algorithm. -/
noncomputable def alg5_7_C2 : FuzzyCovering (Fin 2) where
  carrier := {alg5_7_C2_setA, alg5_7_C2_setB}
  nonNull_mem := by rintro _ (rfl | rfl) <;> [exact ⟨0, zero_lt_one⟩; exact ⟨1, zero_lt_one⟩]
  cover_pos x := by
    rcases fin2_eq x with rfl | rfl
    · exact lt_sSup_iff.mpr ⟨alg5_7_C2_setA 0, ⟨alg5_7_C2_setA, Or.inl rfl, rfl⟩, zero_lt_one⟩
    · exact lt_sSup_iff.mpr ⟨alg5_7_C2_setB 1, ⟨alg5_7_C2_setB, Or.inr rfl, rfl⟩, zero_lt_one⟩

/-- Two-covering system on `Fin 2` witnessing failure of unguarded quotient compression. -/
noncomputable def alg5_7_Delta : Set (FuzzyCovering (Fin 2)) :=
  {alg5_7_C1, alg5_7_C2}

/-- Finiteness of `alg5_7_Delta`. -/
lemma alg5_7_Delta_finite : alg5_7_Delta.Finite :=
  (Set.finite_singleton alg5_7_C2).insert alg5_7_C1

/-- Every covering in `alg5_7_Delta` has a finite carrier. -/
lemma alg5_7_Delta_members_finite : ∀ 𝒞 ∈ alg5_7_Delta, 𝒞.carrier.Finite := by
  rintro _ (rfl | rfl)
  · exact Set.finite_singleton _
  · exact (Set.finite_singleton _).insert _

private lemma alg5_7_C1_nbhd (x : Fin 2) : alg5_7_C1.neighborhood x = alg5_7_C1_set := by
  refine le_antisymm ?_ (FuzzyCovering.le_neighborhood_iff.mpr fun _ h _ ↦ by
    obtain rfl : _ = alg5_7_C1_set := h; exact le_rfl)
  refine alg5_7_C1.neighborhood_le_of_mem_of_pos (FuzzyCovering.mem_carrier_iff.mp rfl) ?_
  rcases fin2_eq x with rfl | rfl <;> change (0 : ℝ) < 0.5 <;> norm_num

private lemma alg5_7_C2_nbhd (x : Fin 2) :
    alg5_7_C2.neighborhood x = fn2 (mkUnit 0.2) (mkUnit 0.2) := by
  refine le_antisymm ?_ ?_
  · have hA : alg5_7_C2.neighborhood x ≤ alg5_7_C2_setA :=
      alg5_7_C2.neighborhood_le_of_mem_of_pos (FuzzyCovering.mem_carrier_iff.mp (Or.inl rfl))
        (by rcases fin2_eq x with rfl | rfl <;> change (0 : ℝ) < _ <;>
          norm_num [alg5_7_C2_setA, coe_mkUnit])
    have hB : alg5_7_C2.neighborhood x ≤ alg5_7_C2_setB :=
      alg5_7_C2.neighborhood_le_of_mem_of_pos (FuzzyCovering.mem_carrier_iff.mp (Or.inr rfl))
        (by rcases fin2_eq x with rfl | rfl <;> change (0 : ℝ) < _ <;>
          norm_num [alg5_7_C2_setB, coe_mkUnit])
    exact fin2_le (hB 0) (hA 1)
  · refine FuzzyCovering.le_neighborhood_iff.mpr fun C hC _ i ↦ ?_
    rcases hC with rfl | rfl <;> fin_cases i <;>
      exact Subtype.coe_le_coe.mp (by
        norm_num [alg5_7_C2_setA, alg5_7_C2_setB, coe_mkUnit])

private lemma alg5_7_systemSetoid_rel (x y : Fin 2) : (systemSetoid alg5_7_Delta).r x y := by
  rintro _ (rfl | rfl)
  · rw [alg5_7_C1_nbhd x, alg5_7_C1_nbhd y]
  · rw [alg5_7_C2_nbhd x, alg5_7_C2_nbhd y]

/-- Counterexample on `Fin 2` refuting unguarded quotient compression: the quotient map
`q = Quotient.mk (systemSetoid alg5_7_Delta)` fails to be a homomorphism, while `{q(alg5_7_C1)}`
is a reduct of `q(alg5_7_Delta)` even though `{alg5_7_C1}` is not a reduct of `alg5_7_Delta`. -/
theorem alg5_7_counterexample :
    let q := Quotient.mk (systemSetoid alg5_7_Delta)
    ¬ IsHomomorphism q alg5_7_Delta ∧
      IsReduct (systemPushforward q Quotient.mk_surjective alg5_7_Delta)
        (systemPushforward_finite q Quotient.mk_surjective alg5_7_Delta_finite)
        (systemPushforward_members_finite q Quotient.mk_surjective alg5_7_Delta_members_finite)
        (systemPushforward q Quotient.mk_surjective {alg5_7_C1}) ∧
      ¬ IsReduct alg5_7_Delta alg5_7_Delta_finite alg5_7_Delta_members_finite {alg5_7_C1} := by
  dsimp only
  let q := Quotient.mk (systemSetoid alg5_7_Delta)
  have hsub : ∀ a b : Quotient (systemSetoid alg5_7_Delta), a = b := fun a b ↦ by
    induction a using Quotient.ind with | _ x
    induction b using Quotient.ind with | _ y
    exact Quotient.sound (alg5_7_systemSetoid_rel x y)
  have hpf1 : fuzzyPushforward q alg5_7_C1_set = fun _ ↦ mkUnit 0.5 := by
    funext z; rw [fuzzyPushforward_apply]
    obtain ⟨x, hx⟩ := Quotient.mk_surjective z
    refine le_antisymm (sSup_le ?_)
      (le_sSup (⟨x, hx, by rcases fin2_eq x with rfl | rfl <;> rfl⟩ :
        (mkUnit 0.5 : unitInterval) ∈ _ '' _))
    rintro _ ⟨x', _, rfl⟩; rcases fin2_eq x' with rfl | rfl <;> exact le_rfl
  have hpush1 : ∀ y, (coveringPushforward q Quotient.mk_surjective alg5_7_C1).neighborhood y =
      fun _ ↦ mkUnit 0.5 := fun y ↦ by
    refine le_antisymm ?_ (FuzzyCovering.le_neighborhood_iff.mpr fun _ hC _ ↦ by
      obtain ⟨C, hCmem, rfl⟩ := (mem_coveringPushforward_iff Quotient.mk_surjective).mp hC
      obtain rfl : C = alg5_7_C1_set := hCmem
      rw [hpf1])
    have hm := (coveringPushforward q Quotient.mk_surjective
      alg5_7_C1).neighborhood_le_of_mem_of_pos (x := y)
      ((mem_coveringPushforward_iff Quotient.mk_surjective).mpr ⟨alg5_7_C1_set, rfl, rfl⟩)
      (by rw [hpf1]; change (0 : ℝ) < 0.5; norm_num)
    rwa [hpf1] at hm
  refine ⟨?_, ?_, ?_⟩
  · intro hhom
    have hcons : IsConsistent q alg5_7_C2 := hhom.2 alg5_7_C2 (Or.inr rfl)
    have heq := hcons 0 1 (hsub (q 0) (q 1)) alg5_7_C2_setA
      (FuzzyCovering.mem_carrier_iff.mp (Or.inl rfl))
    have hval : (1 : ℝ) = 0.2 := congrArg Subtype.val heq
    norm_num at hval
  · have hsp1 : systemPushforward q Quotient.mk_surjective {alg5_7_C1} =
        {coveringPushforward q Quotient.mk_surjective alg5_7_C1} := by
      ext 𝒟; simp [eq_comm]
    have hspDelta : systemPushforward q Quotient.mk_surjective alg5_7_Delta =
        {coveringPushforward q Quotient.mk_surjective alg5_7_C1,
          coveringPushforward q Quotient.mk_surjective alg5_7_C2} := by
      ext 𝒟
      simp only [mem_systemPushforward_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨𝒞, (rfl | rfl), rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
      · rintro (rfl | rfl) <;>
          [exact ⟨alg5_7_C1, Or.inl rfl, rfl⟩; exact ⟨alg5_7_C2, Or.inr rfl, rfl⟩]
    refine ⟨Set.image_mono (Set.singleton_subset_iff.mpr (Or.inl rfl)), ?_, ?_⟩
    · have hpush2 : ∀ y, (coveringPushforward q Quotient.mk_surjective alg5_7_C2).neighborhood y =
          fun _ ↦ 1 := fun y ↦ by
        refine le_antisymm (fun _ ↦ unitInterval.le_one _)
          (FuzzyCovering.le_neighborhood_iff.mpr fun _ hT _ z ↦ ?_)
        obtain ⟨C, hC, rfl⟩ := (mem_coveringPushforward_iff Quotient.mk_surjective).mp hT
        rw [fuzzyPushforward_apply]
        obtain rfl | rfl := hC
        · exact le_sSup (⟨0, hsub (q 0) z, rfl⟩ : (1 : unitInterval) ∈ _ '' _)
        · exact le_sSup (⟨1, hsub (q 1) z, rfl⟩ : (1 : unitInterval) ∈ _ '' _)
      ext A
      simp only [FuzzyCovering.mem_carrier_iff, mem_familyInducedCovering_iff]
      refine exists_congr fun y ↦ ?_
      have hs1 : familyNeighborhood (systemPushforward q Quotient.mk_surjective {alg5_7_C1}) y =
          fun _ ↦ mkUnit 0.5 := by
        funext z; rw [familyNeighborhood_apply, hsp1, Set.image_singleton, sInf_singleton]
        exact congrFun (hpush1 y) z
      have hsAll : familyNeighborhood (systemPushforward q Quotient.mk_surjective alg5_7_Delta) y =
          fun _ ↦ mkUnit 0.5 := by
        funext z
        rw [familyNeighborhood_apply, hspDelta, Set.image_insert_eq, Set.image_singleton,
          sInf_pair, congrFun (hpush1 y) z, congrFun (hpush2 y) z]
        exact min_eq_left (unitInterval.le_one _)
      rw [hs1, hsAll]
    · rintro _ ⟨_, rfl, rfl⟩ hBad
      have hfinS : ∀ 𝒟 ∈ systemPushforward q Quotient.mk_surjective {alg5_7_C1} \
            {coveringPushforward q Quotient.mk_surjective alg5_7_C1}, 𝒟.carrier.Finite :=
        fun 𝒟 h𝒟 ↦ systemPushforward_members_finite q Quotient.mk_surjective
          (by rintro _ rfl; exact Set.finite_singleton _) 𝒟 h𝒟.1
      have hsdiff : systemPushforward q Quotient.mk_surjective {alg5_7_C1} \
          {coveringPushforward q Quotient.mk_surjective alg5_7_C1} = ∅ := by
        rw [hsp1]; exact Set.sdiff_self
      have hmem : (fun _ : Quotient (systemSetoid alg5_7_Delta) ↦ (1 : unitInterval)) ∈
          familyInducedCovering (systemPushforward q Quotient.mk_surjective {alg5_7_C1} \
            {coveringPushforward q Quotient.mk_surjective alg5_7_C1})
            ((systemPushforward_finite q Quotient.mk_surjective
              (Set.finite_singleton alg5_7_C1)).sdiff) hfinS := by
        refine ⟨q 0, ?_⟩
        funext z
        rw [familyNeighborhood_apply, hsdiff, Set.image_empty, sInf_empty]
        rfl
      rw [hBad] at hmem
      obtain ⟨y, hy⟩ := hmem
      have hle : familyNeighborhood (systemPushforward q Quotient.mk_surjective alg5_7_Delta) y ≤
          (coveringPushforward q Quotient.mk_surjective alg5_7_C1).neighborhood y :=
        familyNeighborhood_le_of_mem
          ((mem_systemPushforward_iff Quotient.mk_surjective).mpr ⟨alg5_7_C1, Or.inl rfl, rfl⟩) y
      have hval : (1 : unitInterval) ≤
          (coveringPushforward q Quotient.mk_surjective alg5_7_C1).neighborhood y (q 0) :=
        (hy ▸ hle) (q 0)
      rw [hpush1 y] at hval
      have hbad : (1 : ℝ) ≤ 0.5 := hval
      norm_num at hbad
  · rintro ⟨_, hCov, _⟩
    have hmem : alg5_7_C1_set ∈ familyInducedCovering ({alg5_7_C1} : Set (FuzzyCovering (Fin 2)))
        (Set.finite_singleton alg5_7_C1) (by rintro _ rfl; exact Set.finite_singleton _) := by
      refine ⟨0, ?_⟩
      ext z; rw [familyNeighborhood_apply, Set.image_singleton, sInf_singleton, alg5_7_C1_nbhd 0]
    rw [hCov] at hmem
    obtain ⟨x, hx⟩ := hmem
    have hle : alg5_7_C1_set ≤ alg5_7_C2.neighborhood x :=
      hx ▸ familyNeighborhood_le_of_mem (Or.inr rfl) x
    rw [alg5_7_C2_nbhd x] at hle
    have hbad : (0.5 : ℝ) ≤ 0.2 := hle 0
    norm_num at hbad

/-- Conditional repair of quotient compression: if every covering member in `Δ` is constant on the
equivalence classes of `systemSetoid Δ`, then `Quotient.mk (systemSetoid Δ)` is a homomorphism
and preserves reducts in both directions. -/
theorem alg5_7_repaired_of_fiber_consistent {Δ : Set (FuzzyCovering U₁)} (hΔ : Δ.Finite)
    (hfin : ∀ 𝒞 ∈ Δ, 𝒞.carrier.Finite)
    (hfc : ∀ 𝒞 ∈ Δ, ∀ C ∈ 𝒞, ∀ x y : U₁, (systemSetoid Δ).r x y → C x = C y) :
    let q := Quotient.mk (systemSetoid Δ)
    IsHomomorphism q Δ ∧
      (∀ P ⊆ Δ, IsReduct Δ hΔ hfin P ↔
        IsReduct (systemPushforward q Quotient.mk_surjective Δ)
          (systemPushforward_finite q Quotient.mk_surjective hΔ)
          (systemPushforward_members_finite q Quotient.mk_surjective hfin)
          (systemPushforward q Quotient.mk_surjective P)) ∧
      (∀ Q, IsReduct (systemPushforward q Quotient.mk_surjective Δ)
          (systemPushforward_finite q Quotient.mk_surjective hΔ)
          (systemPushforward_members_finite q Quotient.mk_surjective hfin) Q →
        ∃ P ⊆ Δ, systemPushforward q Quotient.mk_surjective P = Q ∧ IsReduct Δ hΔ hfin P) := by
  dsimp only
  have hhom : IsHomomorphism (Quotient.mk (systemSetoid Δ)) Δ :=
    ⟨Quotient.mk_surjective, fun 𝒞 h𝒞 x y hxy C hC ↦
      hfc 𝒞 h𝒞 C hC x y (Quotient.exact hxy)⟩
  exact ⟨hhom, fun _ hP ↦ isReduct_systemPushforward_iff hhom hΔ hfin hP,
    fun _ hQ ↦ isReduct_of_systemPushforward_reduct hhom hΔ hfin hQ⟩

/-- Canonical consistent equivalence relation on `U₁` induced by a single fuzzy covering `𝒞`,
relating `x` and `y` iff every `C ∈ 𝒞` assigns the same membership degree to `x` and `y`. -/
def consistentCoveringSetoid (𝒞 : FuzzyCovering U₁) : Setoid U₁ where
  r x y := ∀ C ∈ 𝒞, C x = C y
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h C hC ↦ (h C hC).symm,
    fun h₁ h₂ C hC ↦ (h₁ C hC).trans (h₂ C hC)⟩

/-- Equivalence characterization for `consistentCoveringSetoid`. -/
@[simp] lemma consistentCoveringSetoid_rel_iff {𝒞 : FuzzyCovering U₁} {x y : U₁} :
    (consistentCoveringSetoid 𝒞).r x y ↔ ∀ C ∈ 𝒞, C x = C y := Iff.rfl

/-- Canonical consistent equivalence relation on `U₁` induced by a family `Δ` of fuzzy coverings,
relating `x` and `y` iff `C x = C y` for every `𝒞 ∈ Δ` and every `C ∈ 𝒞`. -/
def consistentSystemSetoid (Δ : Set (FuzzyCovering U₁)) : Setoid U₁ where
  r x y := ∀ 𝒞 ∈ Δ, ∀ C ∈ 𝒞, C x = C y
  iseqv := ⟨fun _ _ _ _ _ ↦ rfl, fun h 𝒞 h𝒞 C hC ↦ (h 𝒞 h𝒞 C hC).symm,
    fun h₁ h₂ 𝒞 h𝒞 C hC ↦ (h₁ 𝒞 h𝒞 C hC).trans (h₂ 𝒞 h𝒞 C hC)⟩

/-- Equivalence characterization for `consistentSystemSetoid`. -/
@[simp] lemma consistentSystemSetoid_rel_iff {Δ : Set (FuzzyCovering U₁)} {x y : U₁} :
    (consistentSystemSetoid Δ).r x y ↔ ∀ 𝒞 ∈ Δ, ∀ C ∈ 𝒞, C x = C y := Iff.rfl

/-- `consistentCoveringSetoid 𝒞` refines `coveringSetoid 𝒞`. -/
theorem consistentCoveringSetoid_le_coveringSetoid (𝒞 : FuzzyCovering U₁) :
    consistentCoveringSetoid 𝒞 ≤ coveringSetoid 𝒞 := by
  intro x y hxy
  rw [coveringSetoid_rel_iff, FuzzyCovering.neighborhood_def, FuzzyCovering.neighborhood_def]
  have hset : {C : U₁ → unitInterval | C ∈ 𝒞.carrier ∧ 0 < C x} =
      {C : U₁ → unitInterval | C ∈ 𝒞.carrier ∧ 0 < C y} := by
    ext C
    simp only [Set.mem_ofPred_eq, FuzzyCovering.mem_carrier_iff]
    exact ⟨fun ⟨hC, hx⟩ ↦ ⟨hC, hxy C hC ▸ hx⟩, fun ⟨hC, hy⟩ ↦ ⟨hC, (hxy C hC).symm ▸ hy⟩⟩
  rw [hset]

/-- `consistentSystemSetoid Δ` refines `systemSetoid Δ`. -/
theorem consistentSystemSetoid_le_systemSetoid (Δ : Set (FuzzyCovering U₁)) :
    consistentSystemSetoid Δ ≤ systemSetoid Δ := fun _ _ hxy 𝒞 h𝒞 ↦
  consistentCoveringSetoid_le_coveringSetoid 𝒞 (hxy 𝒞 h𝒞)

/-- The `consistentSystemSetoid Δ`-class of `x` equals the intersection of the
`consistentCoveringSetoid 𝒞`-classes of `x` across `𝒞 ∈ Δ`. -/
theorem consistentSystemSetoid_class_eq_iInter (Δ : Set (FuzzyCovering U₁)) (x : U₁) :
    {y : U₁ | (consistentSystemSetoid Δ).r x y} =
      ⋂ 𝒞 ∈ Δ, {y : U₁ | (consistentCoveringSetoid 𝒞).r x y} := by
  ext y
  simp only [Set.mem_ofPred_eq, consistentSystemSetoid_rel_iff, Set.mem_iInter,
    consistentCoveringSetoid_rel_iff]

/-- Quotienting `U₁` by `consistentSystemSetoid Δ` always yields a homomorphism from
`(U₁, Δ)` to its induced quotient system. -/
theorem isHomomorphism_quotient_consistentSystemSetoid (Δ : Set (FuzzyCovering U₁)) :
    IsHomomorphism (Quotient.mk (consistentSystemSetoid Δ)) Δ :=
  ⟨Quotient.mk_surjective, fun _ h𝒞 _ _ hxy _ hC ↦ Quotient.exact hxy _ h𝒞 _ hC⟩

/-- Unconditional repair of quotient compression: quotienting by `consistentSystemSetoid Δ`
always produces a homomorphism and preserves reducts in both directions. -/
theorem alg5_7_repaired_universal {Δ : Set (FuzzyCovering U₁)} (hΔ : Δ.Finite)
    (hfin : ∀ 𝒞 ∈ Δ, 𝒞.carrier.Finite) :
    let q := Quotient.mk (consistentSystemSetoid Δ)
    IsHomomorphism q Δ ∧
      (∀ P ⊆ Δ, IsReduct Δ hΔ hfin P ↔
        IsReduct (systemPushforward q Quotient.mk_surjective Δ)
          (systemPushforward_finite q Quotient.mk_surjective hΔ)
          (systemPushforward_members_finite q Quotient.mk_surjective hfin)
          (systemPushforward q Quotient.mk_surjective P)) ∧
      (∀ Q, IsReduct (systemPushforward q Quotient.mk_surjective Δ)
          (systemPushforward_finite q Quotient.mk_surjective hΔ)
          (systemPushforward_members_finite q Quotient.mk_surjective hfin) Q →
        ∃ P ⊆ Δ, systemPushforward q Quotient.mk_surjective P = Q ∧ IsReduct Δ hΔ hfin P) := by
  dsimp only
  have hhom := isHomomorphism_quotient_consistentSystemSetoid Δ
  exact ⟨hhom, fun _ hP ↦ isReduct_systemPushforward_iff hhom hΔ hfin hP,
    fun _ hQ ↦ isReduct_of_systemPushforward_reduct hhom hΔ hfin hQ⟩

/-- Characterization of homomorphisms in terms of `consistentSystemSetoid`: a map `f : U₁ → U₂`
is a homomorphism from `(U₁, Δ)` iff it is surjective and its kernel refines
`consistentSystemSetoid Δ`. -/
theorem isHomomorphism_iff_ker_le_consistentSystemSetoid {f : U₁ → U₂}
    {Δ : Set (FuzzyCovering U₁)} :
    IsHomomorphism f Δ ↔ Function.Surjective f ∧ Setoid.ker f ≤ consistentSystemSetoid Δ :=
  ⟨fun ⟨hsurj, hcons⟩ ↦ ⟨hsurj, fun _ _ hxy 𝒞 h𝒞 C hC ↦ hcons 𝒞 h𝒞 _ _ hxy C hC⟩,
    fun ⟨hsurj, hle⟩ ↦ ⟨hsurj, fun 𝒞 h𝒞 _ _ hxy C hC ↦ hle hxy 𝒞 h𝒞 C hC⟩⟩

/-- Universal factorization of the consistent quotient: for every homomorphism `f : U₁ → U₂` out
of `(U₁, Δ)`, the canonical quotient map `Quotient.mk (consistentSystemSetoid Δ)` factors
uniquely through `f`, and the resulting factor map is a homomorphism on `f(Δ)`. -/
theorem consistentSystemSetoid_universal_factorization {f : U₁ → U₂}
    {Δ : Set (FuzzyCovering U₁)} (hhom : IsHomomorphism f Δ) :
    ∃! g : U₂ → Quotient (consistentSystemSetoid Δ),
      g ∘ f = Quotient.mk (consistentSystemSetoid Δ) ∧
        IsHomomorphism g (systemPushforward f hhom.1 Δ) := by
  classical
  let q := Quotient.mk (consistentSystemSetoid Δ)
  let g : U₂ → Quotient (consistentSystemSetoid Δ) := fun y ↦ q (Classical.choose (hhom.1 y))
  have hgf : g ∘ f = q := by
    ext x; change q (Classical.choose (hhom.1 (f x))) = q x
    exact Quotient.sound fun 𝒞 h𝒞 C hC ↦
      hhom.2 𝒞 h𝒞 _ _ (Classical.choose_spec (hhom.1 (f x))) C hC
  have hghom : IsHomomorphism g (systemPushforward f hhom.1 Δ) := by
    refine ⟨fun z ↦ ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
      exact ⟨f x, congrFun hgf x⟩
    · rintro _ ⟨𝒞, h𝒞, rfl⟩ y₁ y₂ hy₁₂ _ ⟨C, hC, rfl⟩
      obtain ⟨x₁, rfl⟩ := hhom.1 y₁
      obtain ⟨x₂, rfl⟩ := hhom.1 y₂
      have hq₁₂ : q x₁ = q x₂ := by rwa [← congrFun hgf x₁, ← congrFun hgf x₂]
      have hC₁₂ : C x₁ = C x₂ := Quotient.exact hq₁₂ 𝒞 h𝒞 C hC
      have h1 := congrFun (fuzzyPullback_fuzzyPushforward_of_isConsistent (hhom.2 𝒞 h𝒞) hC) x₁
      have h2 := congrFun (fuzzyPullback_fuzzyPushforward_of_isConsistent (hhom.2 𝒞 h𝒞) hC) x₂
      exact h1.trans (hC₁₂.trans h2.symm)
  refine ⟨g, ⟨hgf, hghom⟩, ?_⟩
  rintro g' ⟨hg'f, _⟩; ext y; obtain ⟨x, rfl⟩ := hhom.1 y
  exact (congrFun hg'f x).trans (congrFun hgf x).symm

end PartitionsAndAlgorithm5_7

end Papers.arxiv_1204_0072
