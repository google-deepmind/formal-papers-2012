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

public import Papers.arxiv_1204_0072.Basic
public import Papers.arxiv_1204_0072.Compression
public import Papers.arxiv_1204_0072.ConsistentMaps

/-!
# Data Compression of Dynamic Fuzzy Covering Information Systems

Formalizes Section 5.2 and Tables 4–5 (`main.tex`, lines 2499–2548
and 2869–2903) of `arXiv:1204.0072v1` (*Generalized fuzzy rough sets based on fuzzy coverings*, by
Guangming Lang, Qingguo Li, and Lankun Guo):

1. **Type 1 dynamic insertion (Table 4)**: setoid conjunction laws (`systemSetoid_insert`,
   `systemSetoid_union`, `consistentSystemSetoid_insert`, `consistentSystemSetoid_union`),
   block-intersection identities, canonical quotient projection `dynamicAddProj`, homomorphism
   preservation `isHomomorphism_dynamicAddProj`, and dynamic compression theorems
   (`dynamic_add_compression`, `dynamic_insert_compression`).
2. **Type 2 dynamic deletion (Table 5)**: setoid coarsening laws (`systemSetoid_sdiff_le`,
   `consistentSystemSetoid_sdiff_le`), block-coarsening inclusions, Table 5 class intersection
   (`systemSetoid_sdiff_class_eq_iInter`), canonical quotient projection `dynamicDeleteProj`,
   homomorphism preservation `isHomomorphism_dynamicDeleteProj`, and dynamic deletion compression
   (`dynamic_delete_compression`).

## Source correspondence and formalization notes

Section 5.2 (`main.tex:2499–2548`) and Tables 4–5 (`main.tex:2869–2903`) of
`main.tex` (`arXiv:1204.0072v1`). Relies on the universal consistent
quotient repair of Algorithm 5.7 from `Papers/arxiv_1204_0072/Compression.lean`.
-/

public section

namespace Papers.arxiv_1204_0072

open FuzzySet

section DynamicCompression

variable {U₁ U₂ : Type*}

/-- Equivalence relation induced by inserting a new fuzzy covering `𝒞` into `Δ₁`. -/
theorem systemSetoid_insert (𝒞 : FuzzyCovering U₁) (Δ₁ : Set (FuzzyCovering U₁)) (x y : U₁) :
    (systemSetoid (insert 𝒞 Δ₁)).r x y ↔ (systemSetoid Δ₁).r x y ∧ (coveringSetoid 𝒞).r x y := by
  simp only [systemSetoid_rel_iff, coveringSetoid_rel_iff, Set.mem_insert_iff, forall_eq_or_imp,
    and_comm]

/-- Equivalence relation induced by a union `Δ₁ ∪ Δ_add` of fuzzy covering families. -/
theorem systemSetoid_union (Δ₁ Δ_add : Set (FuzzyCovering U₁)) (x y : U₁) :
    (systemSetoid (Δ₁ ∪ Δ_add)).r x y ↔
      (systemSetoid Δ₁).r x y ∧ (systemSetoid Δ_add).r x y := by
  simp only [systemSetoid_rel_iff, Set.mem_union]
  exact ⟨fun h ↦ ⟨fun 𝒞 h𝒞 ↦ h 𝒞 (Or.inl h𝒞), fun 𝒞 h𝒞 ↦ h 𝒞 (Or.inr h𝒞)⟩,
    fun ⟨h₁, h₂⟩ 𝒞 h𝒞 ↦ h𝒞.elim (h₁ 𝒞) (h₂ 𝒞)⟩

/-- Consistent equivalence relation induced by inserting a new fuzzy covering `𝒞` into `Δ₁`. -/
theorem consistentSystemSetoid_insert (𝒞 : FuzzyCovering U₁) (Δ₁ : Set (FuzzyCovering U₁))
    (x y : U₁) :
    (consistentSystemSetoid (insert 𝒞 Δ₁)).r x y ↔
      (consistentSystemSetoid Δ₁).r x y ∧ (consistentCoveringSetoid 𝒞).r x y := by
  simp only [consistentSystemSetoid_rel_iff, consistentCoveringSetoid_rel_iff,
    Set.mem_insert_iff, forall_eq_or_imp, and_comm]

/-- Consistent equivalence relation induced by a union `Δ₁ ∪ Δ_add` of fuzzy covering
families. -/
theorem consistentSystemSetoid_union (Δ₁ Δ_add : Set (FuzzyCovering U₁)) (x y : U₁) :
    (consistentSystemSetoid (Δ₁ ∪ Δ_add)).r x y ↔
      (consistentSystemSetoid Δ₁).r x y ∧ (consistentSystemSetoid Δ_add).r x y := by
  simp only [consistentSystemSetoid_rel_iff, Set.mem_union]
  exact ⟨fun h ↦ ⟨fun 𝒞 h𝒞 ↦ h 𝒞 (Or.inl h𝒞), fun 𝒞 h𝒞 ↦ h 𝒞 (Or.inr h𝒞)⟩,
    fun ⟨h₁, h₂⟩ 𝒞 h𝒞 ↦ h𝒞.elim (h₁ 𝒞) (h₂ 𝒞)⟩

/-- Dynamic block-intersection identity upon inserting a covering `𝒞` into `Δ₁`. -/
theorem systemSetoid_insert_class_eq_inter (𝒞 : FuzzyCovering U₁) (Δ₁ : Set (FuzzyCovering U₁))
    (x : U₁) :
    {y : U₁ | (systemSetoid (insert 𝒞 Δ₁)).r x y} =
      {y : U₁ | (systemSetoid Δ₁).r x y} ∩ {y : U₁ | (coveringSetoid 𝒞).r x y} := by
  ext y; exact systemSetoid_insert 𝒞 Δ₁ x y

/-- Dynamic block-intersection identity upon adding a family `Δ_add` to `Δ₁`. -/
theorem systemSetoid_union_class_eq_inter (Δ₁ Δ_add : Set (FuzzyCovering U₁)) (x : U₁) :
    {y : U₁ | (systemSetoid (Δ₁ ∪ Δ_add)).r x y} =
      {y : U₁ | (systemSetoid Δ₁).r x y} ∩ {y : U₁ | (systemSetoid Δ_add).r x y} := by
  ext y; exact systemSetoid_union Δ₁ Δ_add x y

/-- Dynamic consistent block-intersection identity upon inserting a covering `𝒞` into `Δ₁`. -/
theorem consistentSystemSetoid_insert_class_eq_inter (𝒞 : FuzzyCovering U₁)
    (Δ₁ : Set (FuzzyCovering U₁)) (x : U₁) :
    {y : U₁ | (consistentSystemSetoid (insert 𝒞 Δ₁)).r x y} =
      {y : U₁ | (consistentSystemSetoid Δ₁).r x y} ∩
        {y : U₁ | (consistentCoveringSetoid 𝒞).r x y} := by
  ext y; exact consistentSystemSetoid_insert 𝒞 Δ₁ x y

/-- Dynamic consistent block-intersection identity upon adding a family `Δ_add` to `Δ₁`. -/
theorem consistentSystemSetoid_union_class_eq_inter (Δ₁ Δ_add : Set (FuzzyCovering U₁))
    (x : U₁) :
    {y : U₁ | (consistentSystemSetoid (Δ₁ ∪ Δ_add)).r x y} =
      {y : U₁ | (consistentSystemSetoid Δ₁).r x y} ∩
        {y : U₁ | (consistentSystemSetoid Δ_add).r x y} := by
  ext y; exact consistentSystemSetoid_union Δ₁ Δ_add x y

/-- Canonical quotient projection from the insertion-expanded consistent quotient
`Quotient (consistentSystemSetoid (Δ₁ ∪ Δ_add))` to `Quotient (consistentSystemSetoid Δ₁)`. -/
def dynamicAddProj (Δ₁ Δ_add : Set (FuzzyCovering U₁)) :
    Quotient (consistentSystemSetoid (Δ₁ ∪ Δ_add)) → Quotient (consistentSystemSetoid Δ₁) :=
  Quotient.lift (Quotient.mk (consistentSystemSetoid Δ₁)) fun _ _ hxy ↦
    Quotient.sound ((consistentSystemSetoid_union Δ₁ Δ_add _ _).mp hxy).1

/-- Application of `dynamicAddProj` on quotient representatives. -/
@[simp] lemma dynamicAddProj_mk (Δ₁ Δ_add : Set (FuzzyCovering U₁)) (x : U₁) :
    dynamicAddProj Δ₁ Δ_add (Quotient.mk (consistentSystemSetoid (Δ₁ ∪ Δ_add)) x) =
      Quotient.mk (consistentSystemSetoid Δ₁) x := by
  rw [dynamicAddProj]; rfl

/-- `dynamicAddProj` is surjective. -/
lemma dynamicAddProj_surjective (Δ₁ Δ_add : Set (FuzzyCovering U₁)) :
    Function.Surjective (dynamicAddProj Δ₁ Δ_add) := by
  intro z; obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
  exact ⟨Quotient.mk (consistentSystemSetoid (Δ₁ ∪ Δ_add)) x, dynamicAddProj_mk Δ₁ Δ_add x⟩

/-- `dynamicAddProj` is a homomorphism from the expanded quotient system restricted to `Δ₁` to
the original quotient system. -/
theorem isHomomorphism_dynamicAddProj (Δ₁ Δ_add : Set (FuzzyCovering U₁)) :
    IsHomomorphism (dynamicAddProj Δ₁ Δ_add)
      (systemPushforward (Quotient.mk (consistentSystemSetoid (Δ₁ ∪ Δ_add)))
        Quotient.mk_surjective Δ₁) := by
  refine ⟨dynamicAddProj_surjective Δ₁ Δ_add, ?_⟩
  rintro _ ⟨𝒞, h𝒞, rfl⟩ q₁ q₂ hq₁₂ _ ⟨C, hC, rfl⟩
  obtain ⟨x₁, rfl⟩ := Quotient.mk_surjective q₁
  obtain ⟨x₂, rfl⟩ := Quotient.mk_surjective q₂
  simp only [dynamicAddProj_mk] at hq₁₂
  have hC₁₂ : C x₁ = C x₂ :=
    consistentSystemSetoid_rel_iff.mp (Quotient.exact hq₁₂) 𝒞 h𝒞 C hC
  have hcons : IsConsistent (Quotient.mk (consistentSystemSetoid (Δ₁ ∪ Δ_add))) 𝒞 :=
    (isHomomorphism_quotient_consistentSystemSetoid (Δ₁ ∪ Δ_add)).2 𝒞 (Or.inl h𝒞)
  have h1 := congrFun (fuzzyPullback_fuzzyPushforward_of_isConsistent hcons hC) x₁
  have h2 := congrFun (fuzzyPullback_fuzzyPushforward_of_isConsistent hcons hC) x₂
  exact h1.trans (hC₁₂.trans h2.symm)

/-- Dynamic compression theorem for adding a family `Δ_add`: the consistent quotient of
`Δ₁ ∪ Δ_add` yields a homomorphism, preserves reducts in both directions, and canonically
projects onto the original consistent quotient of `Δ₁`. -/
theorem dynamic_add_compression {Δ₁ Δ_add : Set (FuzzyCovering U₁)}
    (hΔ : (Δ₁ ∪ Δ_add).Finite) (hfin : ∀ 𝒞 ∈ Δ₁ ∪ Δ_add, 𝒞.carrier.Finite) :
    let q := Quotient.mk (consistentSystemSetoid (Δ₁ ∪ Δ_add))
    IsHomomorphism q (Δ₁ ∪ Δ_add) ∧
      (∀ P ⊆ Δ₁ ∪ Δ_add, IsReduct (Δ₁ ∪ Δ_add) hΔ hfin P ↔
        IsReduct (systemPushforward q Quotient.mk_surjective (Δ₁ ∪ Δ_add))
          (systemPushforward_finite q Quotient.mk_surjective hΔ)
          (systemPushforward_members_finite q Quotient.mk_surjective hfin)
          (systemPushforward q Quotient.mk_surjective P)) ∧
      (∀ Q, IsReduct (systemPushforward q Quotient.mk_surjective (Δ₁ ∪ Δ_add))
          (systemPushforward_finite q Quotient.mk_surjective hΔ)
          (systemPushforward_members_finite q Quotient.mk_surjective hfin) Q →
        ∃ P ⊆ Δ₁ ∪ Δ_add,
          systemPushforward q Quotient.mk_surjective P = Q ∧ IsReduct (Δ₁ ∪ Δ_add) hΔ hfin P) ∧
      (dynamicAddProj Δ₁ Δ_add ∘ q = Quotient.mk (consistentSystemSetoid Δ₁) ∧
        Function.Surjective (dynamicAddProj Δ₁ Δ_add) ∧
        IsHomomorphism (dynamicAddProj Δ₁ Δ_add)
          (systemPushforward q Quotient.mk_surjective Δ₁)) := by
  dsimp only
  have hu := alg5_7_repaired_universal hΔ hfin
  exact ⟨hu.1, hu.2.1, hu.2.2,
    funext (dynamicAddProj_mk Δ₁ Δ_add), dynamicAddProj_surjective Δ₁ Δ_add,
    isHomomorphism_dynamicAddProj Δ₁ Δ_add⟩

/-- Dynamic compression theorem upon inserting a single fuzzy covering `𝒞`. -/
theorem dynamic_insert_compression {𝒞 : FuzzyCovering U₁} {Δ₁ : Set (FuzzyCovering U₁)}
    (hΔ : (insert 𝒞 Δ₁).Finite) (hfin : ∀ 𝒟 ∈ insert 𝒞 Δ₁, 𝒟.carrier.Finite) :
    let q := Quotient.mk (consistentSystemSetoid (insert 𝒞 Δ₁))
    IsHomomorphism q (insert 𝒞 Δ₁) ∧
      (∀ P ⊆ insert 𝒞 Δ₁, IsReduct (insert 𝒞 Δ₁) hΔ hfin P ↔
        IsReduct (systemPushforward q Quotient.mk_surjective (insert 𝒞 Δ₁))
          (systemPushforward_finite q Quotient.mk_surjective hΔ)
          (systemPushforward_members_finite q Quotient.mk_surjective hfin)
          (systemPushforward q Quotient.mk_surjective P)) ∧
      (∀ Q, IsReduct (systemPushforward q Quotient.mk_surjective (insert 𝒞 Δ₁))
          (systemPushforward_finite q Quotient.mk_surjective hΔ)
          (systemPushforward_members_finite q Quotient.mk_surjective hfin) Q →
        ∃ P ⊆ insert 𝒞 Δ₁,
          systemPushforward q Quotient.mk_surjective P = Q ∧ IsReduct (insert 𝒞 Δ₁) hΔ hfin P) := by
  dsimp only
  exact alg5_7_repaired_universal hΔ hfin

/-- Deleting coverings coarsens `systemSetoid`: `systemSetoid Δ₁ ≤ systemSetoid (Δ₁ \ Δ_del)`. -/
theorem systemSetoid_sdiff_le (Δ₁ Δ_del : Set (FuzzyCovering U₁)) :
    systemSetoid Δ₁ ≤ systemSetoid (Δ₁ \ Δ_del) :=
  fun _ _ hxy 𝒞 h𝒞 ↦ hxy 𝒞 h𝒞.1

/-- Deleting coverings coarsens `consistentSystemSetoid`:
`consistentSystemSetoid Δ₁ ≤ consistentSystemSetoid (Δ₁ \ Δ_del)`. -/
theorem consistentSystemSetoid_sdiff_le (Δ₁ Δ_del : Set (FuzzyCovering U₁)) :
    consistentSystemSetoid Δ₁ ≤ consistentSystemSetoid (Δ₁ \ Δ_del) :=
  fun _ _ hxy ↦ consistentSystemSetoid_rel_iff.mpr fun 𝒞 h𝒞 C hC ↦
    consistentSystemSetoid_rel_iff.mp hxy 𝒞 h𝒞.1 C hC

/-- Block coarsening under deletion: every `systemSetoid Δ₁`-block is contained in the
corresponding `systemSetoid (Δ₁ \ Δ_del)`-block. -/
theorem systemSetoid_class_subset_sdiff (Δ₁ Δ_del : Set (FuzzyCovering U₁)) (x : U₁) :
    {y : U₁ | (systemSetoid Δ₁).r x y} ⊆ {y : U₁ | (systemSetoid (Δ₁ \ Δ_del)).r x y} :=
  fun _ hy ↦ systemSetoid_sdiff_le Δ₁ Δ_del hy

/-- Consistent block coarsening under deletion. -/
theorem consistentSystemSetoid_class_subset_sdiff (Δ₁ Δ_del : Set (FuzzyCovering U₁)) (x : U₁) :
    {y : U₁ | (consistentSystemSetoid Δ₁).r x y} ⊆
      {y : U₁ | (consistentSystemSetoid (Δ₁ \ Δ_del)).r x y} :=
  fun _ hy ↦ consistentSystemSetoid_sdiff_le Δ₁ Δ_del hy

/-- Block-intersection formula after deleting `Δ_del` from `Δ₁`. -/
theorem systemSetoid_sdiff_class_eq_iInter (Δ₁ Δ_del : Set (FuzzyCovering U₁)) (x : U₁) :
    {y : U₁ | (systemSetoid (Δ₁ \ Δ_del)).r x y} =
      ⋂ 𝒞 ∈ Δ₁ \ Δ_del, {y : U₁ | (coveringSetoid 𝒞).r x y} :=
  systemSetoid_class_eq_iInter (Δ₁ \ Δ_del) x

/-- Deleting coverings preserves the homomorphism property. -/
theorem isHomomorphism_sdiff {f : U₁ → U₂} {Δ₁ Δ_del : Set (FuzzyCovering U₁)}
    (hhom : IsHomomorphism f Δ₁) : IsHomomorphism f (Δ₁ \ Δ_del) :=
  hhom.subset Set.sdiff_subset

/-- Canonical quotient projection from the original consistent quotient
`Quotient (consistentSystemSetoid Δ₁)` to the reduced consistent quotient
`Quotient (consistentSystemSetoid (Δ₁ \ Δ_del))`. -/
def dynamicDeleteProj (Δ₁ Δ_del : Set (FuzzyCovering U₁)) :
    Quotient (consistentSystemSetoid Δ₁) → Quotient (consistentSystemSetoid (Δ₁ \ Δ_del)) :=
  Quotient.lift (Quotient.mk (consistentSystemSetoid (Δ₁ \ Δ_del))) fun _ _ hxy ↦
    Quotient.sound (consistentSystemSetoid_sdiff_le Δ₁ Δ_del hxy)

/-- Application of `dynamicDeleteProj` on quotient representatives. -/
@[simp] lemma dynamicDeleteProj_mk (Δ₁ Δ_del : Set (FuzzyCovering U₁)) (x : U₁) :
    dynamicDeleteProj Δ₁ Δ_del (Quotient.mk (consistentSystemSetoid Δ₁) x) =
      Quotient.mk (consistentSystemSetoid (Δ₁ \ Δ_del)) x := by
  rw [dynamicDeleteProj]; rfl

/-- `dynamicDeleteProj` is surjective. -/
lemma dynamicDeleteProj_surjective (Δ₁ Δ_del : Set (FuzzyCovering U₁)) :
    Function.Surjective (dynamicDeleteProj Δ₁ Δ_del) := by
  intro z; obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
  exact ⟨Quotient.mk (consistentSystemSetoid Δ₁) x, dynamicDeleteProj_mk Δ₁ Δ_del x⟩

/-- `dynamicDeleteProj` is a homomorphism from the original quotient system restricted to
`Δ₁ \ Δ_del` to the deleted quotient system. -/
theorem isHomomorphism_dynamicDeleteProj (Δ₁ Δ_del : Set (FuzzyCovering U₁)) :
    IsHomomorphism (dynamicDeleteProj Δ₁ Δ_del)
      (systemPushforward (Quotient.mk (consistentSystemSetoid Δ₁))
        Quotient.mk_surjective (Δ₁ \ Δ_del)) := by
  refine ⟨dynamicDeleteProj_surjective Δ₁ Δ_del, ?_⟩
  rintro _ ⟨𝒞, h𝒞, rfl⟩ q₁ q₂ hq₁₂ _ ⟨C, hC, rfl⟩
  obtain ⟨x₁, rfl⟩ := Quotient.mk_surjective q₁
  obtain ⟨x₂, rfl⟩ := Quotient.mk_surjective q₂
  simp only [dynamicDeleteProj_mk] at hq₁₂
  have hC₁₂ : C x₁ = C x₂ :=
    consistentSystemSetoid_rel_iff.mp (Quotient.exact hq₁₂) 𝒞 h𝒞 C hC
  have hcons : IsConsistent (Quotient.mk (consistentSystemSetoid Δ₁)) 𝒞 :=
    (isHomomorphism_quotient_consistentSystemSetoid Δ₁).2 𝒞 h𝒞.1
  have h1 := congrFun (fuzzyPullback_fuzzyPushforward_of_isConsistent hcons hC) x₁
  have h2 := congrFun (fuzzyPullback_fuzzyPushforward_of_isConsistent hcons hC) x₂
  exact h1.trans (hC₁₂.trans h2.symm)

/-- Dynamic compression theorem for deleting a family `Δ_del`: the consistent quotient of
`Δ₁ \ Δ_del` yields a homomorphism, preserves reducts in both directions, and receives a canonical
homomorphic projection from the original consistent quotient of `Δ₁`. -/
theorem dynamic_delete_compression {Δ₁ Δ_del : Set (FuzzyCovering U₁)}
    (hΔ : (Δ₁ \ Δ_del).Finite) (hfin : ∀ 𝒞 ∈ Δ₁ \ Δ_del, 𝒞.carrier.Finite) :
    let q := Quotient.mk (consistentSystemSetoid (Δ₁ \ Δ_del))
    IsHomomorphism q (Δ₁ \ Δ_del) ∧
      (∀ P ⊆ Δ₁ \ Δ_del, IsReduct (Δ₁ \ Δ_del) hΔ hfin P ↔
        IsReduct (systemPushforward q Quotient.mk_surjective (Δ₁ \ Δ_del))
          (systemPushforward_finite q Quotient.mk_surjective hΔ)
          (systemPushforward_members_finite q Quotient.mk_surjective hfin)
          (systemPushforward q Quotient.mk_surjective P)) ∧
      (∀ Q, IsReduct (systemPushforward q Quotient.mk_surjective (Δ₁ \ Δ_del))
          (systemPushforward_finite q Quotient.mk_surjective hΔ)
          (systemPushforward_members_finite q Quotient.mk_surjective hfin) Q →
        ∃ P ⊆ Δ₁ \ Δ_del,
          systemPushforward q Quotient.mk_surjective P = Q ∧ IsReduct (Δ₁ \ Δ_del) hΔ hfin P) ∧
      (dynamicDeleteProj Δ₁ Δ_del ∘ Quotient.mk (consistentSystemSetoid Δ₁) = q ∧
        Function.Surjective (dynamicDeleteProj Δ₁ Δ_del) ∧
        IsHomomorphism (dynamicDeleteProj Δ₁ Δ_del)
          (systemPushforward (Quotient.mk (consistentSystemSetoid Δ₁))
            Quotient.mk_surjective (Δ₁ \ Δ_del))) := by
  dsimp only
  have hu := alg5_7_repaired_universal hΔ hfin
  exact ⟨hu.1, hu.2.1, hu.2.2,
    funext (dynamicDeleteProj_mk Δ₁ Δ_del), dynamicDeleteProj_surjective Δ₁ Δ_del,
    isHomomorphism_dynamicDeleteProj Δ₁ Δ_del⟩

end DynamicCompression

end Papers.arxiv_1204_0072
