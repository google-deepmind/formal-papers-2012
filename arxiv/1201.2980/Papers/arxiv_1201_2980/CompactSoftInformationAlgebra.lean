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

public import PaperLib.Order.Lattice.InformationAlgebra
public import Papers.arxiv_1201_2980.Defs
public import Papers.arxiv_1201_2980.SoftInformationAlgebra
public import Papers.arxiv_1201_2980.SoftSetLattice

import Mathlib.Data.Set.Finite.Lattice

/-!
# Compact Information Algebra of Finite-Parameter Soft Sets (`arXiv:1201.2980`, Theorem 4.1)

Formalizes Theorem 4.1 of Xuechong Guan and Yongming Li, *"Information
algebra system of soft sets"* (`arXiv:1201.2980v1`), together with its bounded refinement when
`[Fintype E]`, the erratum counterexample `finiteSet_nat_no_top`, and intended-domain witnesses.

## Main declarations

- `Papers.arxiv_1201_2980.finiteSoftSetInfoAlgebra`: `Order.InformationAlgebra` structure on
  `(FiniteSoftSet U E, FiniteSet E)`.
- `Papers.arxiv_1201_2980.finiteSoftSet_infoLe_iff`: characterization of `infoLe` on
  `FiniteSoftSet U E`.
- `Papers.arxiv_1201_2980.finiteSoftSetCompactInfoAlgebra`: **Theorem 4.1**,
  showing `(FiniteSoftSet U E, FiniteSoftSet.finitePart, FiniteSet E)` is an
  `Order.CompactInformationAlgebra` for any `U` and `E`.
- `Papers.arxiv_1201_2980.finiteSoftSetBoundedCompactInfoAlgebra`: bounded refinement
  (`Order.BoundedCompactInformationAlgebra`) when `[Fintype E]` provides `OrderTop (FiniteSet E)`.
- `Papers.arxiv_1201_2980.finiteSet_nat_no_top`: counterexample proving `FiniteSet ℕ` has no top
  element.
- `Papers.arxiv_1201_2980.finiteSoftSet_nat_compact_witness`,
  `Papers.arxiv_1201_2980.finiteSoftSet_fin2_bounded_witness`: intended-domain non-vacuity
  witnesses.

## Source correspondence

From `Information_algebra_system_of_soft_sets.tex`
(`arXiv:1201.2980v1`):
- Theorem 4.1 (`\label{theorem:7}`, `L488–548`): `finiteSoftSetInfoAlgebra`,
  `finiteSoftSetCompactInfoAlgebra`, `finiteSoftSetBoundedCompactInfoAlgebra`

## Formalization Notes

- Definition 4.1 (`\label{definition:15}`, `L338–357`) and Theorem 4.1 (`\label{theorem:7}`,
  `L488–491`): Definition 4.1 requires the domain lattice $D$ to possess a top element, whereas
  Theorem 4.1 takes $D = \mathcal{P}_f(E)$ for an arbitrary parameter set $E$, which lacks a top
  element whenever $E$ is infinite (`finiteSet_nat_no_top`). See
  `README.md#formalization-notes`.
-/

public section

universe u v

namespace Papers.arxiv_1201_2980

open Order Set PaperLib PaperLib.Order
open scoped Papers.arxiv_1201_2980

section FiniteSoftSetSystem

variable {U : Type u} {E : Type v}

private lemma domain_le_iff_toSoftSet {S T : FiniteSoftSet U E} :
    S.domain ≤ T.domain ↔ S.toSoftSet.domain ⊆ T.toSoftSet.domain := by
  rw [FiniteSet.le_iff, FiniteSoftSet.carrier_domain, FiniteSoftSet.carrier_domain]

private lemma finiteSet_le_domain_iff {B : FiniteSet E} {S : FiniteSoftSet U E} :
    B ≤ S.domain ↔ B.carrier ⊆ S.toSoftSet.domain := by
  rw [FiniteSet.le_iff, FiniteSoftSet.carrier_domain]

private lemma domain_eq_iff_toSoftSet {S : FiniteSoftSet U E} {A : FiniteSet E} :
    S.domain = A ↔ S.toSoftSet.domain = A.carrier := by
  constructor
  · intro h
    rw [← FiniteSoftSet.carrier_domain, h]
  · intro h
    exact FiniteSet.ext (by rw [FiniteSoftSet.carrier_domain, h])

/-- The finite-parameter soft set system `(S_F, P_f(E))` forms an `Order.InformationAlgebra`
(first step of Theorem 4.1 / `\label{theorem:7}`, `L493–495`). -/
noncomputable instance finiteSoftSetInfoAlgebra :
    InformationAlgebra (FiniteSoftSet U E) (FiniteSet E) where
  label S := S.domain
  combine := FiniteSoftSet.extInter
  marginalize := FiniteSoftSet.restrict
  neutral := FiniteSoftSet.absolute U
  combine_assoc S T R := FiniteSoftSet.toSoftSet_injective (by
    simp only [FiniteSoftSet.toSoftSet_extInter]
    exact Set.SoftSet.extInter_assoc S.toSoftSet T.toSoftSet R.toSoftSet)
  combine_comm S T := FiniteSoftSet.toSoftSet_injective (by
    simp only [FiniteSoftSet.toSoftSet_extInter]
    exact Set.SoftSet.extInter_comm S.toSoftSet T.toSoftSet)
  label_neutral A := FiniteSoftSet.domain_absolute A
  neutral_combine {S A} h := FiniteSoftSet.toSoftSet_injective (by
    rw [FiniteSoftSet.toSoftSet_extInter, FiniteSoftSet.toSoftSet_absolute]
    exact Set.SoftSet.absolute_extInter (domain_eq_iff_toSoftSet.mp h))
  label_combine S T := FiniteSoftSet.domain_extInter S T
  label_marginalize S B hBA := FiniteSoftSet.domain_restrict S B hBA
  marginalize_trans S C B hCB hBA := FiniteSoftSet.toSoftSet_injective (by
    simp only [FiniteSoftSet.toSoftSet_restrict]
    exact Set.SoftSet.restrict_restrict S.toSoftSet
      (FiniteSet.le_iff.mp hCB) (finiteSet_le_domain_iff.mp hBA))
  marginalize_combine S T := FiniteSoftSet.toSoftSet_injective (by
    simp only [FiniteSoftSet.toSoftSet_restrict, FiniteSoftSet.toSoftSet_extInter]
    have h1 : (S.toSoftSet.extInter T.toSoftSet).restrict S.domain.carrier
        (by rw [FiniteSoftSet.carrier_domain, Set.SoftSet.domain_extInter];
            exact Set.subset_union_left) =
        (S.toSoftSet.extInter T.toSoftSet).restrict S.toSoftSet.domain
          ((Set.SoftSet.domain_extInter S.toSoftSet T.toSoftSet).symm ▸
            Set.subset_union_left) :=
      Set.SoftSet.ext (by simp [FiniteSoftSet.carrier_domain]) fun _ _ _ ↦ by
        simp only [Set.SoftSet.approx_restrict]
    have h2 : T.toSoftSet.restrict (S.domain ⊓ T.domain).carrier
        (by rw [FiniteSet.carrier_inf, FiniteSoftSet.carrier_domain, FiniteSoftSet.carrier_domain];
            exact Set.inter_subset_right) =
        T.toSoftSet.restrict (S.toSoftSet.domain ∩ T.toSoftSet.domain) Set.inter_subset_right :=
      Set.SoftSet.ext (by simp [FiniteSoftSet.carrier_domain]) fun _ _ _ ↦ by
        simp only [Set.SoftSet.approx_restrict]
    rw [h1, h2]
    exact Set.SoftSet.restrict_extInter_left S.toSoftSet T.toSoftSet)
  marginalize_neutral {x y} hxy := FiniteSoftSet.toSoftSet_injective (by
    simp only [FiniteSoftSet.toSoftSet_restrict, FiniteSoftSet.toSoftSet_absolute]
    exact Set.SoftSet.restrict_absolute (FiniteSet.le_iff.mp hxy))
  combine_marginalize S B hBA := FiniteSoftSet.toSoftSet_injective (by
    simp only [FiniteSoftSet.toSoftSet_extInter, FiniteSoftSet.toSoftSet_restrict]
    exact Set.SoftSet.extInter_restrict S.toSoftSet B.carrier (finiteSet_le_domain_iff.mp hBA))

@[simp]
theorem finiteSoftSet_label_eq (S : FiniteSoftSet U E) :
    InformationAlgebra.label S = S.domain := by rfl

@[simp]
theorem finiteSoftSet_combine_eq (S T : FiniteSoftSet U E) :
    InformationAlgebra.combine S T = S.extInter T := by rfl

@[simp]
theorem finiteSoftSet_neutral_eq (A : FiniteSet E) :
    InformationAlgebra.neutral (Φ := FiniteSoftSet U E) A = FiniteSoftSet.absolute U A := by rfl

/-- Order characterization of `infoLe` on `FiniteSoftSet U E`, inherited from `Set.SoftSet U E`. -/
theorem finiteSoftSet_infoLe_iff (S T : FiniteSoftSet U E) :
    InformationAlgebra.infoLe S T ↔
      ∃ hdom : S.domain ≤ T.domain,
        ∀ (e : E) (heS : e ∈ S.domain.carrier),
          T.approx ⟨e, hdom heS⟩ ⊆ S.approx ⟨e, heS⟩ := by
  have h : InformationAlgebra.infoLe S T ↔ InformationAlgebra.infoLe S.toSoftSet T.toSoftSet := by
    rw [InformationAlgebra.infoLe_iff, InformationAlgebra.infoLe_iff,
      ← FiniteSoftSet.toSoftSet_injective.eq_iff, finiteSoftSet_combine_eq,
      FiniteSoftSet.toSoftSet_extInter, softSet_combine_eq]
  rw [h, softSet_infoLe_iff]
  constructor
  · rintro ⟨hdom, hval⟩
    refine ⟨domain_le_iff_toSoftSet.mpr hdom, fun e heS ↦ ?_⟩
    rw [FiniteSoftSet.approx_def, FiniteSoftSet.approx_def]
    exact hval e (FiniteSoftSet.carrier_domain S ▸ heS)
  · rintro ⟨hdom, hval⟩
    refine ⟨domain_le_iff_toSoftSet.mp hdom, fun e heS ↦ ?_⟩
    have h1 := hval e ((FiniteSoftSet.carrier_domain S).symm ▸ heS)
    rw [FiniteSoftSet.approx_def, FiniteSoftSet.approx_def] at h1
    exact h1

/-- **Theorem 4.1**: The family `(S_F, S_f, P_f(E))` of finite-parameter
soft sets over `U` and `E` forms a compact information algebra
(`Order.CompactInformationAlgebra`). -/
noncomputable instance finiteSoftSetCompactInfoAlgebra :
    CompactInformationAlgebra (FiniteSoftSet U E) (FiniteSet E) where
  finitePart := FiniteSoftSet.finitePart
  label_eq_of_mem_finitePart h := (FiniteSoftSet.mem_finitePart_iff.mp h).1
  neutral_mem_finitePart A := by
    rw [FiniteSoftSet.mem_finitePart_iff]
    refine ⟨FiniteSoftSet.domain_absolute A, fun e ↦ ?_⟩
    change ((FiniteSoftSet.absolute U A).approx e)ᶜ.Finite
    rw [FiniteSoftSet.approx_absolute]
    simp
  combine_mem_finitePart {A S T} hS hT := by
    rw [FiniteSoftSet.mem_finitePart_iff] at hS hT ⊢
    refine ⟨?_, fun e ↦ ?_⟩
    · rw [finiteSoftSet_combine_eq, FiniteSoftSet.domain_extInter, hS.1, hT.1, sup_idem]
    · have he := e.2
      have hdom : (InformationAlgebra.combine S T).domain = A := by
        rw [finiteSoftSet_combine_eq, FiniteSoftSet.domain_extInter, hS.1, hT.1, sup_idem]
      have h1 : e.1 ∈ A.carrier := hdom ▸ he
      have heS : e.1 ∈ S.domain.carrier := hS.1.symm ▸ h1
      have heT : e.1 ∈ T.domain.carrier := hT.1.symm ▸ h1
      have heS' : e.1 ∈ S.toSoftSet.domain := FiniteSoftSet.carrier_domain S ▸ heS
      have heT' : e.1 ∈ T.toSoftSet.domain := FiniteSoftSet.carrier_domain T ▸ heT
      have hval : (InformationAlgebra.combine S T).approx e =
          S.approx ⟨e.1, heS⟩ ∩ T.approx ⟨e.1, heT⟩ := by
        rw [FiniteSoftSet.approx_def, FiniteSoftSet.approx_def, FiniteSoftSet.approx_def]
        have hcomb : (InformationAlgebra.combine S T).toSoftSet =
            S.toSoftSet.extInter T.toSoftSet := FiniteSoftSet.toSoftSet_extInter S T
        have heU : e.1 ∈ (S.toSoftSet.extInter T.toSoftSet).domain := by
          rw [Set.SoftSet.domain_extInter]
          exact Or.inl heS'
        have heq : (InformationAlgebra.combine S T).toSoftSet.approx
            ⟨e.1, by rw [← FiniteSoftSet.carrier_domain]; exact e.2⟩ =
            (S.toSoftSet.extInter T.toSoftSet).approx ⟨e.1, heU⟩ := by
          rw [Set.SoftSet.eq_iff] at hcomb
          exact hcomb.2 e.1 _ heU
        rw [heq]
        exact Set.SoftSet.approx_extInter_of_mem_both heS' heT' heU
      rw [hval, Set.compl_inter]
      exact (hS.2 ⟨e.1, heS⟩).union (hT.2 ⟨e.1, heT⟩)
  directed_finitePart_has_lub {A X} hXne hXsub _ := by
    let F : X → Set.SoftSet U E := fun x ↦ x.1.toSoftSet
    let u0 := softSet_familySup F
    have hdom_u0 : u0.domain = A.carrier := by
      rw [domain_softSet_familySup]
      ext e
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨⟨x, hx⟩, hxe⟩
        have hdomx : x.toSoftSet.domain = A.carrier :=
          domain_eq_iff_toSoftSet.mp (FiniteSoftSet.mem_finitePart_iff.mp (hXsub hx)).1
        exact hdomx ▸ hxe
      · intro heA
        obtain ⟨x₀, hx₀⟩ := hXne
        have hdomx₀ : x₀.toSoftSet.domain = A.carrier :=
          domain_eq_iff_toSoftSet.mp (FiniteSoftSet.mem_finitePart_iff.mp (hXsub hx₀)).1
        exact ⟨⟨x₀, hx₀⟩, hdomx₀.symm ▸ heA⟩
    let u : FiniteSoftSet U E := ⟨u0, hdom_u0 ▸ A.finite⟩
    have hu_dom : u.domain = A := domain_eq_iff_toSoftSet.mpr hdom_u0
    refine ⟨u, hu_dom, ?_, fun y hy ↦ ?_⟩
    · intro x hx
      have hxA : x.domain = A := (FiniteSoftSet.mem_finitePart_iff.mp (hXsub hx)).1
      have hlub := isLUB_softSet_family F
      have hle0 : InformationAlgebra.infoLe x.toSoftSet u0 := hlub.1 ⟨⟨x, hx⟩, rfl⟩
      change InformationAlgebra.infoLe x u
      rw [finiteSoftSet_infoLe_iff]
      rw [softSet_infoLe_iff] at hle0
      refine ⟨by rw [hxA, hu_dom], fun e he ↦ ?_⟩
      rw [FiniteSoftSet.approx_def, FiniteSoftSet.approx_def]
      exact hle0.2 e (FiniteSoftSet.carrier_domain x ▸ he)
    · have hdom_y : u.domain ≤ y.domain := by
        obtain ⟨x₀, hx₀⟩ := hXne
        have hx₀y : InformationAlgebra.infoLe x₀ y := hy hx₀
        rw [finiteSoftSet_infoLe_iff] at hx₀y
        rw [hu_dom, ← (FiniteSoftSet.mem_finitePart_iff.mp (hXsub hx₀)).1]
        exact hx₀y.1
      have hlub := isLUB_softSet_family F
      have hy_ub : ∀ z ∈ Set.range F,
          (InformationAlgebra.partialOrder (Set.SoftSet U E) (Set E)).le z y.toSoftSet := by
        rintro _ ⟨⟨x, hx⟩, rfl⟩
        have hxy : InformationAlgebra.infoLe x y := hy hx
        rw [finiteSoftSet_infoLe_iff] at hxy
        change InformationAlgebra.infoLe x.toSoftSet y.toSoftSet
        rw [softSet_infoLe_iff]
        refine ⟨domain_le_iff_toSoftSet.mp hxy.1, fun e he ↦ ?_⟩
        have h1 := hxy.2 e ((FiniteSoftSet.carrier_domain x).symm ▸ he)
        rw [FiniteSoftSet.approx_def, FiniteSoftSet.approx_def] at h1
        exact h1
      have hle0 := hlub.2 hy_ub
      change InformationAlgebra.infoLe u0 y.toSoftSet at hle0
      change InformationAlgebra.infoLe u y
      rw [finiteSoftSet_infoLe_iff]
      rw [softSet_infoLe_iff] at hle0
      refine ⟨hdom_y, fun e he ↦ ?_⟩
      rw [FiniteSoftSet.approx_def, FiniteSoftSet.approx_def]
      exact hle0.2 e (FiniteSoftSet.carrier_domain u ▸ he)
  isLUB_finitePart_below {A S} hS := by
    classical
    let _ : PartialOrder (FiniteSoftSet U E) :=
      InformationAlgebra.partialOrder (FiniteSoftSet U E) (FiniteSet E)
    refine ⟨fun _ hψ ↦ hψ.2, fun T hT ↦ ?_⟩
    have hAT : A ≤ T.domain := by
      have hneut_fin : FiniteSoftSet.absolute U A ∈ FiniteSoftSet.finitePart A := by
        rw [FiniteSoftSet.mem_finitePart_iff]
        exact ⟨FiniteSoftSet.domain_absolute A, fun e ↦ by
          rw [FiniteSoftSet.approx_absolute]
          simp⟩
      have hneut_in : FiniteSoftSet.absolute U A ∈
          {ψ : FiniteSoftSet U E |
            ψ ∈ FiniteSoftSet.finitePart A ∧ InformationAlgebra.infoLe ψ S} :=
        ⟨hneut_fin, by
          rw [← finiteSoftSet_neutral_eq]
          exact InformationAlgebra.neutral_infoLe_of_label_eq hS⟩
      have hle : FiniteSoftSet.absolute U A ≤ T := hT hneut_in
      change InformationAlgebra.infoLe (FiniteSoftSet.absolute U A) T at hle
      rw [finiteSoftSet_infoLe_iff] at hle
      exact FiniteSoftSet.domain_absolute (U := U) A ▸ hle.1
    change InformationAlgebra.infoLe S T
    rw [finiteSoftSet_infoLe_iff]
    have hSdom : S.domain = A := hS
    refine ⟨hSdom.trans_le hAT, fun e heS x hxT ↦ ?_⟩
    by_contra hxnot
    let ψ : FiniteSoftSet U E :=
      ⟨⟨A.carrier, fun ε ↦ if ε.1 = e then ({x} : Set U)ᶜ else Set.univ⟩, A.finite⟩
    have hψ_dom : ψ.domain = A := domain_eq_iff_toSoftSet.mpr rfl
    have hψ_fin : ψ ∈ FiniteSoftSet.finitePart A := by
      rw [FiniteSoftSet.mem_finitePart_iff]
      refine ⟨hψ_dom, fun ε ↦ ?_⟩
      by_cases hεe : ε.1 = e
      · have hval : ψ.approx ε = ({x} : Set U)ᶜ := by simp [ψ, FiniteSoftSet.approx_def, hεe]
        rw [hval, compl_compl]
        exact Set.finite_singleton x
      · have hval : ψ.approx ε = Set.univ := by simp [ψ, FiniteSoftSet.approx_def, hεe]
        rw [hval, compl_univ]
        exact Set.finite_empty
    have hψ_le_S : InformationAlgebra.infoLe ψ S := by
      rw [finiteSoftSet_infoLe_iff]
      refine ⟨by rw [hψ_dom, hSdom], fun ε hε y hyS ↦ ?_⟩
      by_cases hεe : ε = e
      · subst hεe
        have hyne : y ≠ x := fun h ↦ hxnot (h ▸ hyS)
        simpa [ψ, FiniteSoftSet.approx_def] using hyne
      · simp [ψ, FiniteSoftSet.approx_def, hεe]
    have hψT : ψ ≤ T := hT ⟨hψ_fin, hψ_le_S⟩
    change InformationAlgebra.infoLe ψ T at hψT
    rw [finiteSoftSet_infoLe_iff] at hψT
    have heψ : e ∈ ψ.domain.carrier := hψ_dom.symm ▸ (hSdom ▸ heS)
    have hxψ := hψT.2 e heψ hxT
    simp [ψ, FiniteSoftSet.approx_def] at hxψ
  compact_finitePart {A X u S} hXne hXsub hXdir hXlub hS hSu := by
    let _ : PartialOrder (FiniteSoftSet U E) :=
      InformationAlgebra.partialOrder (FiniteSoftSet U E) (FiniteSet E)
    let 𝒢 : Set (InformationAlgebra.Fiber (Set.SoftSet U E) A.carrier) :=
      {g | ∃ x ∈ X, g.val = x.toSoftSet}
    have h𝒢ne : 𝒢.Nonempty := by
      obtain ⟨x, hx⟩ := hXne
      have hdomx : x.toSoftSet.domain = A.carrier :=
        domain_eq_iff_toSoftSet.mp (FiniteSoftSet.mem_finitePart_iff.mp (hXsub hx)).1
      exact ⟨⟨x.toSoftSet, hdomx⟩, x, hx, rfl⟩
    have h𝒢dir : DirectedOn (· ≤ ·) 𝒢 := by
      rintro g₁ ⟨x₁, hx₁, hg₁⟩ g₂ ⟨x₂, hx₂, hg₂⟩
      obtain ⟨x, hxX, hx₁x, hx₂x⟩ := hXdir x₁ hx₁ x₂ hx₂
      have hdomx : x.toSoftSet.domain = A.carrier :=
        domain_eq_iff_toSoftSet.mp (FiniteSoftSet.mem_finitePart_iff.mp (hXsub hxX)).1
      refine ⟨⟨x.toSoftSet, hdomx⟩, ⟨x, hxX, rfl⟩, ?_, ?_⟩
      · change InformationAlgebra.infoLe g₁.val x.toSoftSet
        rw [hg₁, InformationAlgebra.infoLe_iff, softSet_combine_eq,
          ← FiniteSoftSet.toSoftSet_extInter]
        have hx₁x' : InformationAlgebra.infoLe x₁ x := hx₁x
        rw [InformationAlgebra.infoLe_iff, finiteSoftSet_combine_eq] at hx₁x'
        exact congrArg FiniteSoftSet.toSoftSet hx₁x'
      · change InformationAlgebra.infoLe g₂.val x.toSoftSet
        rw [hg₂, InformationAlgebra.infoLe_iff, softSet_combine_eq,
          ← FiniteSoftSet.toSoftSet_extInter]
        have hx₂x' : InformationAlgebra.infoLe x₂ x := hx₂x
        rw [InformationAlgebra.infoLe_iff, finiteSoftSet_combine_eq] at hx₂x'
        exact congrArg FiniteSoftSet.toSoftSet hx₂x'
    have hS' := FiniteSoftSet.mem_finitePart_iff.mp hS
    have hSu_lbl : u.domain = A := by
      have hSA : S.domain = A := hS'.1
      have hS_le_u : A ≤ u.domain := hSA ▸ (finiteSoftSet_infoLe_iff S u |>.mp hSu).1
      let uA : FiniteSoftSet U E := u.restrict A hS_le_u
      have h_ub : uA ∈ upperBounds X := by
        intro x hxX
        have hxy : x ≤ u := hXlub.1 hxX
        change InformationAlgebra.infoLe x u at hxy
        rw [finiteSoftSet_infoLe_iff] at hxy
        change InformationAlgebra.infoLe x uA
        rw [finiteSoftSet_infoLe_iff]
        have hxdom : x.domain = A := (FiniteSoftSet.mem_finitePart_iff.mp (hXsub hxX)).1
        refine ⟨by rw [FiniteSoftSet.domain_restrict, hxdom], fun e he z hz ↦ ?_⟩
        rw [FiniteSoftSet.approx_def] at hz
        have hreq : uA.toSoftSet = u.toSoftSet.restrict A.carrier
            (finiteSet_le_domain_iff.mp hS_le_u) := FiniteSoftSet.toSoftSet_restrict u A hS_le_u
        have heR : e ∈ (u.toSoftSet.restrict A.carrier
            (finiteSet_le_domain_iff.mp hS_le_u)).domain := by
          rw [Set.SoftSet.domain_restrict]
          exact hxdom ▸ he
        have hz1 : z ∈ (u.toSoftSet.restrict A.carrier
            (finiteSet_le_domain_iff.mp hS_le_u)).approx ⟨e, heR⟩ := by
          rw [Set.SoftSet.eq_iff] at hreq
          exact (hreq.2 e _ heR) ▸ hz
        rw [Set.SoftSet.approx_restrict] at hz1
        have hz2 : z ∈ u.approx ⟨e, hxy.1 he⟩ := by
          rw [FiniteSoftSet.approx_def]
          exact hz1
        exact hxy.2 e he hz2
      have hu_le : u ≤ uA := hXlub.2 h_ub
      change InformationAlgebra.infoLe u uA at hu_le
      have h1 := (finiteSoftSet_infoLe_iff u uA |>.mp hu_le).1
      rw [FiniteSoftSet.domain_restrict] at h1
      exact le_antisymm h1 hS_le_u
    have hdom_u : u.toSoftSet.domain = A.carrier := domain_eq_iff_toSoftSet.mp hSu_lbl
    let uf : InformationAlgebra.Fiber (Set.SoftSet U E) A.carrier := ⟨u.toSoftSet, hdom_u⟩
    have h𝒢lub : IsLUB 𝒢 uf := by
      constructor
      · rintro g ⟨x, hx, hg⟩
        change InformationAlgebra.infoLe g.val u.toSoftSet
        rw [hg]
        have hxu : x ≤ u := hXlub.1 hx
        change InformationAlgebra.infoLe x u at hxu
        rw [finiteSoftSet_infoLe_iff] at hxu
        rw [softSet_infoLe_iff]
        refine ⟨domain_le_iff_toSoftSet.mp hxu.1, fun e he ↦ ?_⟩
        have h1 := hxu.2 e ((FiniteSoftSet.carrier_domain x).symm ▸ he)
        rw [FiniteSoftSet.approx_def, FiniteSoftSet.approx_def] at h1
        exact h1
      · intro ψ hψ
        change InformationAlgebra.infoLe u.toSoftSet ψ.val
        have hψ_fin : ψ.val.domain = A.carrier := ψ.label_val
        let ψF : FiniteSoftSet U E := ⟨ψ.val, by rw [hψ_fin]; exact A.finite⟩
        have hψF_ub : ψF ∈ upperBounds X := by
          intro x hxX
          have hdomx : x.toSoftSet.domain = A.carrier :=
            domain_eq_iff_toSoftSet.mp (FiniteSoftSet.mem_finitePart_iff.mp (hXsub hxX)).1
          have hgψ := hψ (show (⟨x.toSoftSet, hdomx⟩ :
            InformationAlgebra.Fiber (Set.SoftSet U E) A.carrier) ∈ 𝒢 from ⟨x, hxX, rfl⟩)
          change InformationAlgebra.infoLe x.toSoftSet ψ.val at hgψ
          rw [softSet_infoLe_iff] at hgψ
          change InformationAlgebra.infoLe x ψF
          rw [finiteSoftSet_infoLe_iff]
          refine ⟨domain_le_iff_toSoftSet.mpr hgψ.1, fun e he ↦ ?_⟩
          rw [FiniteSoftSet.approx_def, FiniteSoftSet.approx_def]
          exact hgψ.2 e (FiniteSoftSet.carrier_domain x ▸ he)
        have huψ : u ≤ ψF := hXlub.2 hψF_ub
        change InformationAlgebra.infoLe u ψF at huψ
        rw [finiteSoftSet_infoLe_iff] at huψ
        rw [softSet_infoLe_iff]
        refine ⟨domain_le_iff_toSoftSet.mp huψ.1, fun e he ↦ ?_⟩
        have h1 := huψ.2 e ((FiniteSoftSet.carrier_domain u).symm ▸ he)
        rw [FiniteSoftSet.approx_def, FiniteSoftSet.approx_def] at h1
        exact h1
    have hdom_S : S.toSoftSet.domain = A.carrier := domain_eq_iff_toSoftSet.mp hS'.1
    let Sf : InformationAlgebra.Fiber (Set.SoftSet U E) A.carrier := ⟨S.toSoftSet, hdom_S⟩
    have hwb : Order.WayBelow Sf Sf := by
      rw [wayBelow_self_fiber_iff_forall_compl_finite A.finite Sf]
      intro e he
      have h1 := hS'.2 ⟨e, (FiniteSoftSet.carrier_domain S).symm ▸ he⟩
      rw [FiniteSoftSet.approx_def] at h1
      exact h1
    have hSf_uf : Sf ≤ uf := by
      change InformationAlgebra.infoLe S.toSoftSet u.toSoftSet
      rw [finiteSoftSet_infoLe_iff] at hSu
      rw [softSet_infoLe_iff]
      refine ⟨domain_le_iff_toSoftSet.mp hSu.1, fun e he ↦ ?_⟩
      have h1 := hSu.2 e ((FiniteSoftSet.carrier_domain S).symm ▸ he)
      rw [FiniteSoftSet.approx_def, FiniteSoftSet.approx_def] at h1
      exact h1
    obtain ⟨g, ⟨x, hxX, hxg⟩, hSfg⟩ := hwb uf h𝒢ne h𝒢dir h𝒢lub hSf_uf
    refine ⟨x, hxX, ?_⟩
    change InformationAlgebra.infoLe S.toSoftSet g.val at hSfg
    rw [hxg] at hSfg
    rw [softSet_infoLe_iff] at hSfg
    rw [finiteSoftSet_infoLe_iff]
    refine ⟨domain_le_iff_toSoftSet.mpr hSfg.1, fun e he ↦ ?_⟩
    rw [FiniteSoftSet.approx_def, FiniteSoftSet.approx_def]
    exact hSfg.2 e (FiniteSoftSet.carrier_domain S ▸ he)

/-- When the parameter universe `E` is finite (`[Fintype E]`), `FiniteSet E` has a top element
`⟨Set.univ, Set.finite_univ⟩`, so `(FiniteSoftSet U E, FiniteSet E)` satisfies the bounded compact
information algebra axioms of Definition 4.1 as well. -/
noncomputable instance finiteSoftSetBoundedCompactInfoAlgebra [Fintype E] :
    BoundedCompactInformationAlgebra (FiniteSoftSet U E) (FiniteSet E) where
  toCompactInformationAlgebra := finiteSoftSetCompactInfoAlgebra (U := U) (E := E)

/-- The total finite part `S_f` agrees with `CompactInformationAlgebra.totalFinitePart`. -/
theorem finiteSoftSet_totalFinitePart_eq :
    CompactInformationAlgebra.totalFinitePart (FiniteSoftSet U E) =
      FiniteSoftSet.totalFinitePart U E := by
  rw [CompactInformationAlgebra.totalFinitePart_def, FiniteSoftSet.totalFinitePart_def]
  rfl

/-- `S_f` is closed under cross-domain combination (`extInter`). -/
theorem combine_mem_totalFinitePart {S T : FiniteSoftSet U E}
    (hS : S ∈ FiniteSoftSet.totalFinitePart U E) (hT : T ∈ FiniteSoftSet.totalFinitePart U E) :
    InformationAlgebra.combine S T ∈ FiniteSoftSet.totalFinitePart U E := by
  classical
  rw [FiniteSoftSet.mem_totalFinitePart_iff] at hS hT ⊢
  intro e
  have hcomb : (InformationAlgebra.combine S T).toSoftSet = S.toSoftSet.extInter T.toSoftSet :=
    FiniteSoftSet.toSoftSet_extInter S T
  have heU : e.1 ∈ (S.toSoftSet.extInter T.toSoftSet).domain := by
    rw [← hcomb, ← FiniteSoftSet.carrier_domain]
    exact e.2
  have heq : (InformationAlgebra.combine S T).approx e =
      (S.toSoftSet.extInter T.toSoftSet).approx ⟨e.1, heU⟩ := by
    rw [FiniteSoftSet.approx_def]
    rw [Set.SoftSet.eq_iff] at hcomb
    exact hcomb.2 e.1 _ heU
  rw [heq]
  by_cases heS : e.1 ∈ S.toSoftSet.domain <;> by_cases heT : e.1 ∈ T.toSoftSet.domain
  · rw [Set.SoftSet.approx_extInter_of_mem_both heS heT heU, Set.compl_inter]
    have h1 := hS ⟨e.1, (FiniteSoftSet.carrier_domain S).symm ▸ heS⟩
    have h2 := hT ⟨e.1, (FiniteSoftSet.carrier_domain T).symm ▸ heT⟩
    rw [FiniteSoftSet.approx_def] at h1 h2
    exact h1.union h2
  · rw [Set.SoftSet.approx_extInter_of_mem_left heS heT heU]
    have h1 := hS ⟨e.1, (FiniteSoftSet.carrier_domain S).symm ▸ heS⟩
    rw [FiniteSoftSet.approx_def] at h1
    exact h1
  · rw [Set.SoftSet.approx_extInter_of_mem_right heS heT heU]
    have h2 := hT ⟨e.1, (FiniteSoftSet.carrier_domain T).symm ▸ heT⟩
    rw [FiniteSoftSet.approx_def] at h2
    exact h2
  · exfalso
    rw [Set.SoftSet.domain_extInter] at heU
    exact heU.elim heS heT

/-- `S_f` is closed under marginalization (`restrict`). -/
theorem marginalize_mem_totalFinitePart {S : FiniteSoftSet U E} (B : FiniteSet E)
    (hBA : B ≤ InformationAlgebra.label S) (hS : S ∈ FiniteSoftSet.totalFinitePart U E) :
    InformationAlgebra.marginalize S B hBA ∈ FiniteSoftSet.totalFinitePart U E := by
  rw [FiniteSoftSet.mem_totalFinitePart_iff] at hS ⊢
  intro e
  have hBA' : B.carrier ⊆ S.toSoftSet.domain := finiteSet_le_domain_iff.mp hBA
  have hres : (InformationAlgebra.marginalize S B hBA).toSoftSet =
      S.toSoftSet.restrict B.carrier hBA' :=
    FiniteSoftSet.toSoftSet_restrict S B hBA
  have heR : e.1 ∈ (S.toSoftSet.restrict B.carrier hBA').domain := by
    rw [← hres, ← FiniteSoftSet.carrier_domain]
    exact e.2
  have heq : (InformationAlgebra.marginalize S B hBA).approx e =
      (S.toSoftSet.restrict B.carrier hBA').approx ⟨e.1, heR⟩ := by
    rw [FiniteSoftSet.approx_def]
    rw [Set.SoftSet.eq_iff] at hres
    exact hres.2 e.1 _ heR
  rw [heq, Set.SoftSet.approx_restrict]
  have heS : e.1 ∈ S.domain.carrier := by
    rw [FiniteSoftSet.carrier_domain]
    exact hBA' (Set.SoftSet.domain_restrict S.toSoftSet B.carrier hBA' ▸ heR)
  have h1 := hS ⟨e.1, heS⟩
  rw [FiniteSoftSet.approx_def] at h1
  exact h1

end FiniteSoftSetSystem

section IntendedDomainWitnesses

/-- **Intended-domain sharpness check (ERRATA counterexample)**: `FiniteSet ℕ` has no top element,
demonstrating why Theorem 4.1 on `E = ℕ` yields `CompactInformationAlgebra`
rather than `BoundedCompactInformationAlgebra` unless `E` is finite. -/
theorem finiteSet_nat_no_top : ¬ ∃ t : FiniteSet ℕ, ∀ A : FiniteSet ℕ, A ≤ t := by
  rintro ⟨t, ht⟩
  have hfin : (Set.univ : Set ℕ).Finite := by
    refine t.finite.subset fun n _ ↦ ?_
    exact ht ⟨{n}, Set.finite_singleton n⟩ rfl
  exact Set.infinite_univ hfin

/-- **Intended-domain witness**: `FiniteSoftSet ℕ ℕ` forms a nontrivial compact information algebra
over infinite `U = ℕ` and infinite `E = ℕ`, with both a finite (cofinite-valued) element and an
infinite (non-cofinite-valued) element over `{0}`. -/
theorem finiteSoftSet_nat_compact_witness :
    let A : FiniteSet ℕ := ⟨{0}, Set.finite_singleton 0⟩
    let finEl : FiniteSoftSet ℕ ℕ := ⟨⟨{0}, fun _ ↦ ({0, 1} : Set ℕ)ᶜ⟩, Set.finite_singleton 0⟩
    let nonFinEl : FiniteSoftSet ℕ ℕ :=
      ⟨⟨{0}, fun _ ↦ {n : ℕ | ∃ k, n = 2 * k}⟩, Set.finite_singleton 0⟩
    finEl ∈ FiniteSoftSet.finitePart A ∧ nonFinEl ∉ FiniteSoftSet.finitePart A ∧
      Order.WayBelow (⟨finEl.toSoftSet, rfl⟩ : InformationAlgebra.Fiber (Set.SoftSet ℕ ℕ) A.carrier)
        ⟨finEl.toSoftSet, rfl⟩ ∧
      ¬ Order.WayBelow
        (⟨nonFinEl.toSoftSet, rfl⟩ : InformationAlgebra.Fiber (Set.SoftSet ℕ ℕ) A.carrier)
        ⟨nonFinEl.toSoftSet, rfl⟩ := by
  intro A finEl nonFinEl
  have hfin : finEl ∈ FiniteSoftSet.finitePart A := by
    rw [FiniteSoftSet.mem_finitePart_iff]
    refine ⟨domain_eq_iff_toSoftSet.mpr rfl, fun _ ↦ ?_⟩
    rw [FiniteSoftSet.approx_def]
    change (({0, 1} : Set ℕ)ᶜ)ᶜ.Finite
    rw [compl_compl]
    exact Set.toFinite _
  have hnonfin : nonFinEl ∉ FiniteSoftSet.finitePart A := by
    intro h
    rw [FiniteSoftSet.mem_finitePart_iff] at h
    have hcomp : ({n : ℕ | ∃ k, n = 2 * k} : Set ℕ)ᶜ.Finite := by
      have h2 := h.2 ⟨0, (FiniteSoftSet.carrier_domain nonFinEl).symm ▸ rfl⟩
      rw [FiniteSoftSet.approx_def] at h2
      exact h2
    have hinf : ({n : ℕ | ∃ k, n = 2 * k} : Set ℕ)ᶜ.Infinite := by
      have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := by
        intro a b hab
        dsimp at hab
        omega
      refine (Set.infinite_range_of_injective hinj).mono ?_
      rintro _ ⟨k, rfl⟩
      rintro ⟨m, hm⟩
      dsimp at hm
      omega
    exact hinf hcomp
  have hwb_pos : Order.WayBelow
      (⟨finEl.toSoftSet, rfl⟩ : InformationAlgebra.Fiber (Set.SoftSet ℕ ℕ) A.carrier)
      ⟨finEl.toSoftSet, rfl⟩ := by
    rw [wayBelow_self_fiber_iff_forall_compl_finite A.finite]
    intro e he
    have h1 := (FiniteSoftSet.mem_finitePart_iff.mp hfin).2
      ⟨e, (FiniteSoftSet.carrier_domain finEl).symm ▸ he⟩
    rw [FiniteSoftSet.approx_def] at h1
    exact h1
  have hwb_neg : ¬ Order.WayBelow
      (⟨nonFinEl.toSoftSet, rfl⟩ : InformationAlgebra.Fiber (Set.SoftSet ℕ ℕ) A.carrier)
      ⟨nonFinEl.toSoftSet, rfl⟩ := by
    rw [wayBelow_self_fiber_iff_forall_compl_finite A.finite]
    intro h
    apply hnonfin
    rw [FiniteSoftSet.mem_finitePart_iff]
    refine ⟨domain_eq_iff_toSoftSet.mpr rfl, fun ⟨e, he⟩ ↦ ?_⟩
    rw [FiniteSoftSet.approx_def]
    exact h e (FiniteSoftSet.carrier_domain nonFinEl ▸ he)
  exact ⟨hfin, hnonfin, hwb_pos, hwb_neg⟩

/-- **Intended-domain witness (bounded case)**: over `U = ℕ` and finite `E = Fin 2`,
`FiniteSoftSet ℕ (Fin 2)` instantiates `BoundedCompactInformationAlgebra`. -/
theorem finiteSoftSet_fin2_bounded_witness :
    let topDom : FiniteSet (Fin 2) := ⊤
    topDom.carrier = Set.univ ∧
      FiniteSoftSet.absolute ℕ topDom ∈ FiniteSoftSet.finitePart topDom := by
  refine ⟨FiniteSet.carrier_top, ?_⟩
  rw [FiniteSoftSet.mem_finitePart_iff]
  exact ⟨FiniteSoftSet.domain_absolute _, fun e ↦ by
    rw [FiniteSoftSet.approx_absolute]
    simp⟩

end IntendedDomainWitnesses

end Papers.arxiv_1201_2980
