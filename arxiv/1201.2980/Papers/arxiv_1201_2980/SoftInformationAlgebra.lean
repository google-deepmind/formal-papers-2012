module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuechong Guan, Yongming Li, "Information
   algebra system of soft sets", arXiv:1201.2980 (v1), https://arxiv.org/abs/1201.2980v1. Original
   paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Set.SoftSet
public import PaperLib.Order.Lattice.InformationAlgebra

/-!
# Information Algebra System of Soft Sets (`arXiv:1201.2980`, Sections 2–3 & Proposition 4.1)

Formalizes the Section 2–3 constructions and Theorem 3.1 of Xuechong Guan
and Yongming Li, *"Information algebra system of soft sets"* (`arXiv:1201.2980v1`), together with
the Section 2 lattice example and the Section 4 order-relation characterization.

## Main declarations

- `Papers.arxiv_1201_2980.softSetSystemInfoAlgebra`: Theorem 3.1, proving
  that the soft set system `(Set.SoftSet U E, Set E)` forms an `Order.InformationAlgebra` under
  domain labeling, extended intersection `Set.SoftSet.extInter`, and domain restriction
  `Set.SoftSet.restrict`.
- `Papers.arxiv_1201_2980.softSet_restrict_extInter_of_subset`: the general intermediate-domain
  combination identity `((F, A) \sqcap_\varepsilon (G, B))^{\downarrow S} = (F, A)
  \sqcap_\varepsilon (G, B)^{\downarrow (S ∩ B)}` for `A ⊆ S ⊆ A ∪ B` established in the proof of
  Theorem 3.1 (`L308–325`).
- `Papers.arxiv_1201_2980.lattice_informationAlgebra`: the Section 2 example showing any
  lattice `L` forms an `Order.InformationAlgebra (Order.LatticeInfo L) L` (with `y ≤ x` for
  projection `x^{\downarrow y} = x ⊓ y`).
- `Papers.arxiv_1201_2980.lattice_example_reversed_ineq_counterexample`: counterexample on
  `Bool` showing that reversing the projection condition in the Section 2 lattice example (`L222`)
  to `x ≤ y` violates Axiom 3 (`d(x^{\downarrow y}) = y`).
- `Papers.arxiv_1201_2980.softSet_infoLe_iff`: Proposition 4.1,
  characterizing the combination-induced order `(F, A) ≤ (G, B)` on `Set.SoftSet U E` by
  `A ⊆ B` and `∀ (e : E) (heA : e ∈ A), G.approx ⟨e, hdom heA⟩ ⊆ F.approx ⟨e, heA⟩`.
- `Papers.arxiv_1201_2980.softSetSystem_nontrivial_witness`: non-vacuity check on `ℕ` verifying
  that `Set.SoftSet ℕ ℕ` supports a nontrivial information algebra with distinct elements in the
  same domain fiber.

## Source correspondence

From `Information_algebra_system_of_soft_sets.tex`
(`arXiv:1201.2980v1`):
- Definition 2.1: `Set.SoftSet`
- Definition 2.2: `Set.SoftSet.null`, `Set.SoftSet.IsNull`,
  `Set.SoftSet.absolute`, `Set.SoftSet.IsAbsolute`
- Definition 2.3: `Set.SoftSet.extInter`
- Definition 2.4: `Order.InformationAlgebra`,
  `Order.InformationAlgebra.infoLe`
- Section 2 lattice example (`L214–222`): `lattice_informationAlgebra`,
  `lattice_example_reversed_ineq_counterexample`
- Theorem 3.1 (`\label{theorem:8}`, `L264–328`): `softSetSystemInfoAlgebra`,
  `softSet_restrict_extInter_of_subset`
- Proposition 4.1 (`\label{proposition:1}`, `L368–389`): `softSet_infoLe_iff`

## Formalization Notes

- Section 2 lattice example (`L222`): the text writes `If x ≤ y, x^{\downarrow y} = x ∧ y`,
  reversing the projection condition `y ≤ d(x) = x` of Definition 2.4; see
  `lattice_example_reversed_ineq_counterexample` and `README.md#formalization-notes`.
-/

public section

universe u v

namespace Papers.arxiv_1201_2980

open Order Set PaperLib PaperLib.Order

section SoftSetInfoAlgebra

variable {U : Type u} {E : Type v}

/-- **Theorem 3.1**: For any universe `U` and parameter set `E`, the soft
set system `(Set.SoftSet U E, Set E)` equipped with `label S = S.domain`, combination
`Set.SoftSet.extInter`, restriction `Set.SoftSet.restrict`, and neutral elements
`Set.SoftSet.absolute U` forms an `Order.InformationAlgebra`. -/
noncomputable scoped instance softSetSystemInfoAlgebra :
    Order.InformationAlgebra (Set.SoftSet U E) (Set E) where
  label S := S.domain
  combine S T := S.extInter T
  marginalize S B hBA := S.restrict B hBA
  neutral A := Set.SoftSet.absolute U A
  combine_assoc := Set.SoftSet.extInter_assoc
  combine_comm := Set.SoftSet.extInter_comm
  label_neutral := Set.SoftSet.domain_absolute
  neutral_combine h := Set.SoftSet.absolute_extInter h
  label_combine := Set.SoftSet.domain_extInter
  label_marginalize := Set.SoftSet.domain_restrict
  marginalize_trans S _ _ hCB hBA := Set.SoftSet.restrict_restrict S hCB hBA
  marginalize_combine S T := Set.SoftSet.restrict_extInter_left S T
  marginalize_neutral hBA := Set.SoftSet.restrict_absolute hBA
  combine_marginalize S B hBA := Set.SoftSet.extInter_restrict S B hBA

/-- Domain labeling on `Set.SoftSet U E` is `S.domain`. -/
@[scoped simp]
theorem softSet_label_eq (S : Set.SoftSet U E) :
    InformationAlgebra.label S = S.domain := by rfl

/-- Combination on `Set.SoftSet U E` is `Set.SoftSet.extInter`. -/
@[scoped simp]
theorem softSet_combine_eq (S T : Set.SoftSet U E) :
    InformationAlgebra.combine S T = S.extInter T := by rfl

/-- Neutral element on `Set.SoftSet U E` for domain `A : Set E` is `Set.SoftSet.absolute U A`. -/
@[scoped simp]
theorem softSet_neutral_eq (A : Set E) :
    InformationAlgebra.neutral (Φ := Set.SoftSet U E) A = Set.SoftSet.absolute U A := by rfl

/-- Marginalization on `Set.SoftSet U E` onto `B ⊆ S.domain` is `Set.SoftSet.restrict`. -/
@[scoped simp]
theorem softSet_marginalize_eq (S : Set.SoftSet U E) (B : Set E) (hBA : B ⊆ S.domain) :
    InformationAlgebra.marginalize S B hBA = S.restrict B hBA := by rfl

/-- **Intermediate-domain combination step in Theorem 3.1 (`L308–325`)**: For any soft sets
`(F, A)` and `(G, B)` and intermediate domain `A ⊆ S ⊆ A ∪ B`,
`((F, A) \sqcap_\varepsilon (G, B))^{\downarrow S} =
(F, A) \sqcap_\varepsilon (G, B)^{\downarrow (S ∩ B)}`. -/
theorem softSet_restrict_extInter_of_subset (S T : Set.SoftSet U E) (C : Set E)
    (hSC : S.domain ⊆ C) (hCST : C ⊆ S.domain ∪ T.domain) :
    InformationAlgebra.marginalize (InformationAlgebra.combine S T) C
        (by rw [softSet_label_eq, softSet_combine_eq, Set.SoftSet.domain_extInter]; exact hCST) =
      InformationAlgebra.combine S
        (InformationAlgebra.marginalize T (C ∩ T.domain) Set.inter_subset_right) := by
  change (S.extInter T).restrict C _ = S.extInter (T.restrict (C ∩ T.domain) _)
  exact Set.SoftSet.restrict_extInter S T C hSC hCST

/-- **Section 2 lattice example (`L214–222`)**: Every lattice `L` induces an information algebra
`(Order.LatticeInfo L, L)` over itself (with projection `x^{\downarrow y} = x ⊓ y` for
`y ≤ x`). -/
@[instance_reducible]
def lattice_informationAlgebra (L : Type u) [Lattice L] :
    Order.InformationAlgebra (Order.LatticeInfo L) L :=
  inferInstance

/-- **Erratum counterexample for Section 2 lattice example (`L222`)**: Under the reversed condition
`x ≤ y` with `x^{\downarrow y} = x ⊓ y`, `Bool` provides `false ≤ true` with `false ⊓ true ≠ true`,
violating Axiom 3 (`d(x^{\downarrow y}) = y`). -/
theorem lattice_example_reversed_ineq_counterexample :
    ∃ x y : Bool, x ≤ y ∧ x ⊓ y ≠ y :=
  ⟨false, true, by decide, by decide⟩

/-- **Proposition 4.1**: In the soft set information algebra
`(Set.SoftSet U E, Set E)`, `(F, A) ≤ (G, B)` in the combination-induced order `infoLe` if and
only if `A ⊆ B` and `G(e) ⊆ F(e)` for every `e ∈ A`. -/
theorem softSet_infoLe_iff (S T : Set.SoftSet U E) :
    InformationAlgebra.infoLe S T ↔
      ∃ hdom : S.domain ⊆ T.domain,
        ∀ (e : E) (heS : e ∈ S.domain), T.approx ⟨e, hdom heS⟩ ⊆ S.approx ⟨e, heS⟩ := by
  classical
  rw [InformationAlgebra.infoLe_iff, softSet_combine_eq, Set.SoftSet.eq_iff]
  constructor
  · rintro ⟨hdom, hmap⟩
    have hsub : S.domain ⊆ T.domain := by
      rw [Set.SoftSet.domain_extInter] at hdom
      intro e heS
      rw [← hdom]
      exact Or.inl heS
    refine ⟨hsub, fun e heS ↦ ?_⟩
    have heU : e ∈ (S.extInter T).domain := by
      rw [Set.SoftSet.domain_extInter]
      exact Or.inl heS
    have heq := hmap e heU (hsub heS)
    rw [Set.SoftSet.approx_extInter_of_mem_both heS (hsub heS) heU] at heq
    intro x hx
    have hmem : x ∈ S.approx ⟨e, heS⟩ ∩ T.approx ⟨e, hsub heS⟩ := heq.symm ▸ hx
    exact hmem.1
  · rintro ⟨hsub, hval⟩
    refine ⟨?_, fun e he1 he2 ↦ ?_⟩
    · rw [Set.SoftSet.domain_extInter]
      exact Set.union_eq_right.mpr hsub
    · by_cases heS : e ∈ S.domain
      · rw [Set.SoftSet.approx_extInter_of_mem_both heS he2 he1]
        exact Set.inter_eq_right.mpr (hval e heS)
      · rw [Set.SoftSet.approx_extInter_of_mem_right heS he2 he1]

/-- **Non-vacuity witness**: `Set.SoftSet ℕ ℕ` is a nontrivial information algebra with distinct
comparable elements over the nonempty parameter subset `{0}`. -/
theorem softSetSystem_nontrivial_witness :
    let A : Set ℕ := {0}
    let S : Set.SoftSet ℕ ℕ := Set.SoftSet.absolute ℕ A
    let T : Set.SoftSet ℕ ℕ := Set.SoftSet.null ℕ A
    S ≠ T ∧ InformationAlgebra.infoLe S T ∧ ¬ InformationAlgebra.infoLe T S := by
  intro A S T
  have h0S_dom : (0 : ℕ) ∈ S.domain := by
    change (0 : ℕ) ∈ (Set.SoftSet.absolute ℕ A).domain
    rw [Set.SoftSet.domain_absolute]
    rfl
  have h0T_dom : (0 : ℕ) ∈ T.domain := by
    change (0 : ℕ) ∈ (Set.SoftSet.null ℕ A).domain
    rw [Set.SoftSet.domain_null]
    rfl
  have hST : S ≠ T := by
    intro h
    have heq : S.approx ⟨0, h0S_dom⟩ = T.approx ⟨0, h0T_dom⟩ := by
      rw [Set.SoftSet.eq_iff] at h
      exact h.2 0 h0S_dom h0T_dom
    have h0S : (0 : ℕ) ∈ S.approx ⟨0, h0S_dom⟩ := by
      have h' : S.approx ⟨0, h0S_dom⟩ = Set.univ := Set.SoftSet.approx_absolute A 0 h0S_dom
      rw [h']
      trivial
    have h0T : (0 : ℕ) ∈ T.approx ⟨0, h0T_dom⟩ := heq ▸ h0S
    have h'' : T.approx ⟨0, h0T_dom⟩ = ∅ := Set.SoftSet.approx_null A 0 h0T_dom
    rw [h''] at h0T
    exact h0T
  have hle : InformationAlgebra.infoLe S T := by
    rw [softSet_infoLe_iff]
    have hdom : S.domain ⊆ T.domain := by
      change (Set.SoftSet.absolute ℕ A).domain ⊆ (Set.SoftSet.null ℕ A).domain
      rw [Set.SoftSet.domain_absolute, Set.SoftSet.domain_null]
    refine ⟨hdom, fun e heS ↦ ?_⟩
    have hS : S.approx ⟨e, heS⟩ = Set.univ := Set.SoftSet.approx_absolute A e heS
    have hT : T.approx ⟨e, hdom heS⟩ = ∅ := Set.SoftSet.approx_null A e (hdom heS)
    rw [hS, hT]
    exact Set.empty_subset _
  have hnle : ¬ InformationAlgebra.infoLe T S := by
    intro h
    exact hST (InformationAlgebra.infoLe_antisymm hle h)
  exact ⟨hST, hle, hnle⟩

end SoftSetInfoAlgebra

end Papers.arxiv_1201_2980
