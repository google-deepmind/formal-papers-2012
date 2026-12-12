/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.BraidingDot
public import Papers.arxiv_1210_6437.MainEquivalence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Braided Structure on $\mathcal{S}p(\mathrm{SL}_n)$ and Corollary 6.2.3

Transfers the Jimbo $R$-matrix braiding on $\mathcal{R}ep(\mathrm{SL}_n)$ across the
equivalence $\Gamma_n : \mathcal{S}p(\mathrm{SL}_n) \xrightarrow{\sim} \mathcal{R}ep(\mathrm{SL}_n)$
(Theorem 3.3.1 `thm:main`) to endow $\mathcal{S}p(\mathrm{SL}_n)$ with a braided monoidal
structure (`spiderBraidedCategory`) making $\Gamma_n$ a braided strong monoidal equivalence
(`gammaFunctorBraided`), and proves **Corollary 6.2.3** (`spider_braiding_eq_ladder_sum`)
expressing the crossing $\beta_{k^+, l^+}$ of upward strands as a single explicit sum of
$E^{(b)} F^{(a)}$-ladders in $\mathcal{S}p(\mathrm{SL}_n)$.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section SpiderBraiding

variable {K : Type u} [Field K]

/-! ### 1. Braided Monoidal Structure on $\mathcal{S}p(\mathrm{SL}_n)$ -/

/-- The braiding isomorphism $\beta_{X, Y} : X \otimes Y \xrightarrow{\sim} Y \otimes X$ on
$\mathcal{S}p(\mathrm{SL}_n)$ induced by transporting the Jimbo $R$-matrix braiding on
$\mathcal{R}ep(\mathrm{SL}_n)$ across the fully faithful strong monoidal functor $\Gamma_n$. -/
def spiderBraiding [CharZero K] {u : Kˣ} (hq : Transcendental ℚ (u : K))
    {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = (u : K))
    (X Y : Spider K (u : K) n) : X ⊗ Y ≅ Y ⊗ X :=
  let hqg := isGenericQuantumParameter_of_transcendental hq
  letI := repSLnBraidedCategory hq hv
  letI := gammaFunctor_faithful hq n
  letI := gammaFunctor_full hq n
  let F := gammaFunctor hqg n
  (Functor.FullyFaithful.ofFullyFaithful F).preimageIso
    ((μIso F X Y).symm ≪≫ β_ (F.obj X) (F.obj Y) ≪≫ μIso F Y X)

/-- `gammaFunctor` transports `spiderBraiding` to the $R$-matrix braiding on
$\mathcal{R}ep(\mathrm{SL}_n)$. -/
theorem gammaFunctor_map_spiderBraiding [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = (u : K))
    (X Y : Spider K (u : K) n) :
    let hqg := isGenericQuantumParameter_of_transcendental hq
    letI := repSLnBraidedCategory hq hv
    Functor.LaxMonoidal.μ (gammaFunctor hqg n) X Y ≫
      (gammaFunctor hqg n).map (spiderBraiding hq hv X Y).hom =
    (β_ ((gammaFunctor hqg n).obj X) ((gammaFunctor hqg n).obj Y)).hom ≫
      Functor.LaxMonoidal.μ (gammaFunctor hqg n) Y X := by
  dsimp only
  let hqg := isGenericQuantumParameter_of_transcendental hq
  let _ := repSLnBraidedCategory hq hv
  let _ := gammaFunctor_faithful hq n
  let _ := gammaFunctor_full hq n
  let F := gammaFunctor hqg n
  have hmap : F.map (spiderBraiding hq hv X Y).hom =
      (μIso F X Y).inv ≫ (β_ (F.obj X) (F.obj Y)).hom ≫ (μIso F Y X).hom := by
    dsimp only [spiderBraiding, Functor.FullyFaithful.preimageIso]
    rw [Functor.FullyFaithful.map_preimage]
    simp only [Iso.trans_hom, Iso.symm_hom]; rfl
  rw [hmap]
  -- Unfold `(μIso F _ _).hom` as `Functor.LaxMonoidal.μ F` for `Iso.hom_inv_id_assoc`.
  change (μIso F X Y).hom ≫ (μIso F X Y).inv ≫ (β_ (F.obj X) (F.obj Y)).hom ≫
      (μIso F Y X).hom =
    (β_ (F.obj X) (F.obj Y)).hom ≫ (μIso F Y X).hom
  rw [Iso.hom_inv_id_assoc]

/-- Braided monoidal category structure on $\mathcal{S}p(\mathrm{SL}_n)$ induced by `spiderBraiding`
(`arXiv:1210.6437v4`, §6.2). -/
@[instance_reducible]
def spiderBraidedCategory [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = (u : K)) :
    BraidedCategory (Spider K (u : K) n) :=
  letI := repSLnBraidedCategory hq hv
  letI := gammaFunctor_faithful hq n
  BraidedCategory.ofFaithful (gammaFunctor (isGenericQuantumParameter_of_transcendental hq) n)
    (spiderBraiding hq hv) (gammaFunctor_map_spiderBraiding hq hv)

/-- The braiding isomorphism of `spiderBraidedCategory` is `spiderBraiding`. -/
theorem spiderBraidedCategory_braiding [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = (u : K))
    (X Y : Spider K (u : K) n) :
    letI := spiderBraidedCategory hq hv
    (β_ X Y) = spiderBraiding hq hv X Y := by
  rfl

/-- $\Gamma_n : \mathcal{S}p(\mathrm{SL}_n) \to \mathcal{R}ep(\mathrm{SL}_n)$ is a braided
strong monoidal functor (`arXiv:1210.6437v4`, §6.2). -/
@[instance_reducible]
def gammaFunctorBraided [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = (u : K)) :
    letI := spiderBraidedCategory hq hv
    letI := repSLnBraidedCategory hq hv
    (gammaFunctor (isGenericQuantumParameter_of_transcendental hq) n).Braided :=
  letI := spiderBraidedCategory hq hv
  letI := repSLnBraidedCategory hq hv
  { braided := fun X Y ↦ gammaFunctor_map_spiderBraiding hq hv X Y }

/-! ### 2. Corollary 6.2.3: Explicit Ladder-Web Formula for $\beta_{k^+, l^+}$ -/

private theorem monoidal_strand_braid_coh {C : Type*} [Category* C] [MonoidalCategory C]
    {A B : C} (b : A ⊗ B ⟶ B ⊗ A) :
    ((ρ_ A).inv ⊗ₘ (ρ_ B).inv) ≫
      ((α_ A (𝟙_ C) (B ⊗ 𝟙_ C)).hom ≫
        (A ◁ ((λ_ (B ⊗ 𝟙_ C)).hom ≫ (ρ_ (B ⊗ 𝟙_ C)).inv)) ≫
        (α_ A (B ⊗ 𝟙_ C) (𝟙_ C)).inv ≫
        (((α_ A B (𝟙_ C)).inv ≫
          (b ▷ 𝟙_ C) ≫
          (α_ B A (𝟙_ C)).hom ≫
          (B ◁ ((ρ_ A).hom ≫ (λ_ A).inv)) ≫
          (α_ B (𝟙_ C) A).inv) ▷ 𝟙_ C) ≫
        (α_ (B ⊗ 𝟙_ C) A (𝟙_ C)).hom) ≫
      ((ρ_ B).hom ⊗ₘ (ρ_ A).hom) = b := by
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  have hL : ((ρ_ A).inv ⊗ₘ (ρ_ B).inv) ≫ (α_ A (𝟙_ C) (B ⊗ 𝟙_ C)).hom ≫
      (A ◁ (λ_ (B ⊗ 𝟙_ C)).hom) ≫ (A ◁ (ρ_ (B ⊗ 𝟙_ C)).inv) ≫
      (α_ A (B ⊗ 𝟙_ C) (𝟙_ C)).inv ≫ ((α_ A B (𝟙_ C)).inv ▷ 𝟙_ C) =
      (ρ_ (A ⊗ B)).inv ≫ (ρ_ ((A ⊗ B) ⊗ 𝟙_ C)).inv := by
    monoidal_coherence
  have hR : ((α_ B A (𝟙_ C)).hom ▷ 𝟙_ C) ≫ ((B ◁ (ρ_ A).hom) ▷ 𝟙_ C) ≫
      ((B ◁ (λ_ A).inv) ▷ 𝟙_ C) ≫ ((α_ B (𝟙_ C) A).inv ▷ 𝟙_ C) ≫
      (α_ (B ⊗ 𝟙_ C) A (𝟙_ C)).hom ≫ ((ρ_ B).hom ⊗ₘ (ρ_ A).hom) =
      (ρ_ ((B ⊗ A) ⊗ 𝟙_ C)).hom ≫ (ρ_ (B ⊗ A)).hom := by
    monoidal_coherence
  calc _ = ((ρ_ (A ⊗ B)).inv ≫ (ρ_ ((A ⊗ B) ⊗ 𝟙_ C)).inv) ≫
        ((b ▷ 𝟙_ C) ▷ 𝟙_ C) ≫ ((ρ_ ((B ⊗ A) ⊗ 𝟙_ C)).hom ≫ (ρ_ (B ⊗ A)).hom) := by
          rw [← hL, ← hR]; simp only [Category.assoc]
    _ = b := by
          simp only [Category.assoc, rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
          rw [rightUnitor_naturality, Iso.inv_hom_id_assoc]

private theorem repSLnBraiding_gammaStrand [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = (u : K))
    {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
    let hqg := isGenericQuantumParameter_of_transcendental hq
    let F := gammaFunctor hqg n
    (repSLnBraiding hqg v n
        (F.obj (Spider.strandObj K (u : K) n k .up))
        (F.obj (Spider.strandObj K (u : K) n l .up))).hom.hom =
      ((gammaStrandIso hqg n k hk).hom ⊗ₘ (gammaStrandIso hqg n l hl).hom) ≫
      (fundBraid hqg v n k l).hom ≫
      ((gammaStrandIso hqg n l hl).inv ⊗ₘ (gammaStrandIso hqg n k hk).inv) := by
  dsimp only
  let hqg := isGenericQuantumParameter_of_transcendental hq
  let hq' := hqg.sub_inv_ne_zero
  let eK : ((gammaFunctor hqg n).obj (Spider.strandObj K (u : K) n k .up)).obj ≅
      fundTensorObj hq' n ![k] :=
    gammaStrandIso hqg n k hk ≪≫ (ρ_ (fundObj hq' n k)).symm
  let eL : ((gammaFunctor hqg n).obj (Spider.strandObj K (u : K) n l .up)).obj ≅
      fundTensorObj hq' n ![l] :=
    gammaStrandIso hqg n l hl ≪≫ (ρ_ (fundObj hq' n l)).symm
  have hk1 : ∀ i : Fin 1, (![k] : Fin 1 → ℕ) i ≤ n := fun i ↦ by fin_cases i; exact hk
  have hl1 : ∀ j : Fin 1, (![l] : Fin 1 → ℕ) j ≤ n := fun j ↦ by fin_cases j; exact hl
  have h := repSLnBraiding_eq_of_iso hq hv hk1 hl1 eK eL
  rw [h, fundTensorBraid_succ_hom, fundTensorBraid_zero_hom, fundTensorBraidOne_succ_hom,
    fundTensorBraidOne_zero_hom]
  have hmid := monoidal_strand_braid_coh (fundBraid hqg v n k l).hom
  have he : (((gammaStrandIso hqg n k hk).hom ≫ (ρ_ (fundObj hq' n k)).inv) ⊗ₘ
        ((gammaStrandIso hqg n l hl).hom ≫ (ρ_ (fundObj hq' n l)).inv)) ≫
      ((α_ (fundObj hq' n k) (𝟙_ _) (fundObj hq' n l ⊗ 𝟙_ _)).hom ≫
        (fundObj hq' n k ◁ ((λ_ (fundObj hq' n l ⊗ 𝟙_ _)).hom ≫
          (ρ_ (fundObj hq' n l ⊗ 𝟙_ _)).inv)) ≫
        (α_ (fundObj hq' n k) (fundObj hq' n l ⊗ 𝟙_ _) (𝟙_ _)).inv ≫
        (((α_ (fundObj hq' n k) (fundObj hq' n l) (𝟙_ _)).inv ≫
          ((fundBraid hqg v n k l).hom ▷ 𝟙_ _) ≫
          (α_ (fundObj hq' n l) (fundObj hq' n k) (𝟙_ _)).hom ≫
          (fundObj hq' n l ◁ ((ρ_ (fundObj hq' n k)).hom ≫ (λ_ (fundObj hq' n k)).inv)) ≫
          (α_ (fundObj hq' n l) (𝟙_ _) (fundObj hq' n k)).inv) ▷ 𝟙_ _) ≫
        (α_ (fundObj hq' n l ⊗ 𝟙_ _) (fundObj hq' n k) (𝟙_ _)).hom) ≫
      (((ρ_ (fundObj hq' n l)).hom ≫ (gammaStrandIso hqg n l hl).inv) ⊗ₘ
        ((ρ_ (fundObj hq' n k)).hom ≫ (gammaStrandIso hqg n k hk).inv)) =
      ((gammaStrandIso hqg n k hk).hom ⊗ₘ (gammaStrandIso hqg n l hl).hom) ≫
        (fundBraid hqg v n k l).hom ≫
        ((gammaStrandIso hqg n l hl).inv ⊗ₘ (gammaStrandIso hqg n k hk).inv) := by
    rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
    simp only [Category.assoc]
    rw [reassoc_of% hmid]
  exact he

private theorem gammaFunctor_map_eqToIso_tensor {q : K}
    (hq : IsGenericQuantumParameter q) {n k₁ k₂ l₁ l₂ : ℕ}
    (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n) (hl₁ : l₁ ≤ n) (hl₂ : l₂ ≤ n)
    (h1 : k₁ = l₁) (h2 : k₂ = l₂) :
    let hq' := hq.sub_inv_ne_zero
    let F := gammaFunctor hq n
    ((gammaStrandIso hq n k₁ hk₁).inv ⊗ₘ (gammaStrandIso hq n k₂ hk₂).inv) ≫
      (μ F (Spider.strandObj K q n k₁ .up) (Spider.strandObj K q n k₂ .up)).hom ≫
      (F.map ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) h1)).hom ⊗ₘ
        (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) h2)).hom)).hom ≫
      (δ F (Spider.strandObj K q n l₁ .up) (Spider.strandObj K q n l₂ .up)).hom ≫
      ((gammaStrandIso hq n l₁ hl₁).hom ⊗ₘ (gammaStrandIso hq n l₂ hl₂).hom) =
    (eqToIso (congrArg (fundObj hq' n) h1)).hom ⊗ₘ
      (eqToIso (congrArg (fundObj hq' n) h2)).hom := by
  subst h1; subst h2
  dsimp only
  let F := gammaFunctor hq n
  have hμδ : (μ F (Spider.strandObj K q n k₁ .up) (Spider.strandObj K q n k₂ .up)).hom ≫
      (δ F (Spider.strandObj K q n k₁ .up) (Spider.strandObj K q n k₂ .up)).hom = 𝟙 _ :=
    congrArg (fun u ↦ u.hom)
      (Functor.Monoidal.μ_δ F (Spider.strandObj K q n k₁ .up) (Spider.strandObj K q n k₂ .up))
  simp only [eqToIso_refl, Iso.refl_hom, tensorHom_id, id_whiskerRight,
    CategoryTheory.Functor.map_id]
  have hid : (𝟙 (F.obj (Spider.strandObj K q n k₁ .up ⊗ Spider.strandObj K q n k₂ .up)) :
      F.obj (Spider.strandObj K q n k₁ .up ⊗ Spider.strandObj K q n k₂ .up) ⟶
      F.obj (Spider.strandObj K q n k₁ .up ⊗ Spider.strandObj K q n k₂ .up)).hom =
      𝟙 _ := rfl
  rw [hid, Category.id_comp, reassoc_of% hμδ, tensorHom_comp_tensorHom,
    Iso.inv_hom_id, Iso.inv_hom_id, tensorHom_id, id_whiskerRight]

private theorem gammaFunctor_map_spiderLadderE_comp_F {q : K}
    (hq : IsGenericQuantumParameter q) {n k l a b : ℕ}
    (hk : k ≤ n) (hl : l ≤ n) (hb : b ≤ k)
    (h1 : k - b + a = l) (h2 : l + b - a = k) :
    let hq' := hq.sub_inv_ne_zero
    let F := gammaFunctor hq n
    ((gammaStrandIso hq n k hk).inv ⊗ₘ (gammaStrandIso hq n l hl).inv) ≫
      (μ F (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)).hom ≫
      (F.map (Spider.ladderE K q n k l b ≫
        Spider.ladderF K q n (k - b) (l + b) a ≫
        ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) h1)).hom ⊗ₘ
          (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) h2)).hom))).hom ≫
      (δ F (Spider.strandObj K q n l .up) (Spider.strandObj K q n k .up)).hom ≫
      ((gammaStrandIso hq n l hl).hom ⊗ₘ (gammaStrandIso hq n k hk).hom) =
    repLadderE hq' n k l b ≫
      repLadderF hq' n (k - b) (l + b) a ≫
      ((eqToIso (congrArg (fundObj hq' n) h1)).hom ⊗ₘ
        (eqToIso (congrArg (fundObj hq' n) h2)).hom) := by
  dsimp only
  let hq' := hq.sub_inv_ne_zero
  let F := gammaFunctor hq n
  by_cases hlb : l + b ≤ n
  · have hE : ((gammaStrandIso hq n k hk).inv ⊗ₘ (gammaStrandIso hq n l hl).inv) ≫
        (μ F (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)).hom ≫
        (F.map (Spider.ladderE K q n k l b)).hom ≫
        (δ F (Spider.strandObj K q n (k - b) .up) (Spider.strandObj K q n (l + b) .up)).hom ≫
        ((gammaStrandIso hq n (k - b) (by omega)).hom ⊗ₘ
          (gammaStrandIso hq n (l + b) hlb).hom) =
        repLadderE hq' n k l b := by
      have hgm : (F.map (Spider.ladderE K q n k l b)).hom =
          ((gammaFree hq' n).map (FreeSpider.ladderE K n k l b)).hom :=
        congrArg (fun g ↦ g.hom) (gammaFunctor_map_toSpider hq n (FreeSpider.ladderE K n k l b))
      exact (congrArg (fun x ↦
        ((gammaStrandIso hq n k hk).inv ⊗ₘ (gammaStrandIso hq n l hl).inv) ≫
          (μ F _ _).hom ≫ x ≫ (δ F _ _).hom ≫
          ((gammaStrandIso hq n (k - b) (by omega)).hom ⊗ₘ
            (gammaStrandIso hq n (l + b) hlb).hom)) hgm).trans
        (gammaFree_map_ladderE hq' hk hl hb hlb)
    have ha_le : a ≤ l + b := by omega
    have hkr_le : k - b + a ≤ n := by omega
    have hF : ((gammaStrandIso hq n (k - b) (by omega)).inv ⊗ₘ
          (gammaStrandIso hq n (l + b) hlb).inv) ≫
        (μ F (Spider.strandObj K q n (k - b) .up) (Spider.strandObj K q n (l + b) .up)).hom ≫
        (F.map (Spider.ladderF K q n (k - b) (l + b) a)).hom ≫
        (δ F (Spider.strandObj K q n (k - b + a) .up)
          (Spider.strandObj K q n (l + b - a) .up)).hom ≫
        ((gammaStrandIso hq n (k - b + a) hkr_le).hom ⊗ₘ
          (gammaStrandIso hq n (l + b - a) (by omega)).hom) =
        repLadderF hq' n (k - b) (l + b) a := by
      have hgm : (F.map (Spider.ladderF K q n (k - b) (l + b) a)).hom =
          ((gammaFree hq' n).map (FreeSpider.ladderF K n (k - b) (l + b) a)).hom :=
        congrArg (fun g ↦ g.hom)
          (gammaFunctor_map_toSpider hq n (FreeSpider.ladderF K n (k - b) (l + b) a))
      exact (congrArg (fun x ↦
        ((gammaStrandIso hq n (k - b) (by omega)).inv ⊗ₘ
            (gammaStrandIso hq n (l + b) hlb).inv) ≫
          (μ F _ _).hom ≫ x ≫ (δ F _ _).hom ≫
          ((gammaStrandIso hq n (k - b + a) hkr_le).hom ⊗ₘ
            (gammaStrandIso hq n (l + b - a) (by omega)).hom)) hgm).trans
        (gammaFree_map_ladderF hq' (by omega : k - b ≤ n) hlb ha_le hkr_le)
    have hEq := gammaFunctor_map_eqToIso_tensor hq hkr_le (by omega : l + b - a ≤ n) hl hk h1 h2
    have hδμ1 : (δ F (Spider.strandObj K q n (k - b) .up)
          (Spider.strandObj K q n (l + b) .up)).hom ≫
        ((gammaStrandIso hq n (k - b) (by omega)).hom ⊗ₘ
          (gammaStrandIso hq n (l + b) hlb).hom) ≫
        ((gammaStrandIso hq n (k - b) (by omega)).inv ⊗ₘ
          (gammaStrandIso hq n (l + b) hlb).inv) ≫
        (μ F (Spider.strandObj K q n (k - b) .up)
          (Spider.strandObj K q n (l + b) .up)).hom = 𝟙 _ := by
      rw [← Category.assoc ((gammaStrandIso hq n (k - b) _).hom ⊗ₘ _),
        tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id, tensorHom_id,
        id_whiskerRight, Category.id_comp]
      exact congrArg (fun u ↦ u.hom)
        (Functor.Monoidal.δ_μ F (Spider.strandObj K q n (k - b) .up)
          (Spider.strandObj K q n (l + b) .up))
    have hδμ2 : (δ F (Spider.strandObj K q n (k - b + a) .up)
          (Spider.strandObj K q n (l + b - a) .up)).hom ≫
        ((gammaStrandIso hq n (k - b + a) hkr_le).hom ⊗ₘ
          (gammaStrandIso hq n (l + b - a) (by omega)).hom) ≫
        ((gammaStrandIso hq n (k - b + a) hkr_le).inv ⊗ₘ
          (gammaStrandIso hq n (l + b - a) (by omega)).inv) ≫
        (μ F (Spider.strandObj K q n (k - b + a) .up)
          (Spider.strandObj K q n (l + b - a) .up)).hom = 𝟙 _ := by
      rw [← Category.assoc ((gammaStrandIso hq n (k - b + a) _).hom ⊗ₘ _),
        tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id, tensorHom_id,
        id_whiskerRight, Category.id_comp]
      exact congrArg (fun u ↦ u.hom)
        (Functor.Monoidal.δ_μ F (Spider.strandObj K q n (k - b + a) .up)
          (Spider.strandObj K q n (l + b - a) .up))
    have hcomp : ∀ {X Y Z : RepSLn hq' n} (u1 : X ⟶ Y) (u2 : Y ⟶ Z),
        (u1 ≫ u2).hom = u1.hom ≫ u2.hom := fun _ _ ↦ rfl
    rw [← hE, ← hF, ← hEq]
    simp only [Functor.map_comp, hcomp, Category.assoc]
    rw [reassoc_of% hδμ1, reassoc_of% hδμ2]
  · have hE0 : Spider.ladderE K q n k l b = 0 := by
      -- Unfold `Spider.ladderE` and align `(Spider.strandObj _).as` with `FreeSpider.strandObj`.
      change (toSpider K q n).map (FreeSpider.ladderE K n k l b) = 0
      have : FreeSpider.ladderE K n k l b = 0 := by
        unfold FreeSpider.ladderE; simp [hlb]
      rw [this, Functor.map_zero]
    have hrep0 : repLadderE hq' n k l b = 0 := repLadderE_eq_zero_of_gt hq' (by omega)
    rw [hE0, hrep0, Limits.zero_comp, Limits.zero_comp, Functor.map_zero]
    have hz : (0 : F.obj (Spider.strandObj K q n k .up ⊗ Spider.strandObj K q n l .up) ⟶
        F.obj (Spider.strandObj K q n l .up ⊗ Spider.strandObj K q n k .up)).hom = 0 := rfl
    rw [hz]
    simp

/-- **Corollary 6.2.3** of Cautis–Kamnitzer–Morrison (`arXiv:1210.6437v4`, §6.2):
under the braided monoidal structure `spiderBraidedCategory` on $\mathcal{S}p(\mathrm{SL}_n)$
(with chosen $n$-th root $v^n = u$), the braiding on two upward strands $k^+$ and $l^+$
($0 \le k, l \le n$) is given by the explicit single sum of ladder webs:
$$\beta_{k^+, l^+} = (-1)^{k + kl} u^k v^{-kl} \sum_{\substack{a, b \ge 0 \\ b - a = k - l}}
  (-u)^{-b} E^{(b)} F^{(a)}.$$ -/
theorem spider_braiding_eq_ladder_sum [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = (u : K))
    {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
    letI := spiderBraidedCategory hq hv
    (β_ (Spider.strandObj K (u : K) n k .up) (Spider.strandObj K (u : K) n l .up)).hom =
      ((-1 : K) ^ ((k : ℤ) + (k : ℤ) * (l : ℤ)) *
        (u : K) ^ (k : ℤ) * (v : K) ^ (-((k : ℤ) * (l : ℤ)))) •
        ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          if h : (b : ℤ) - (a : ℤ) = (k : ℤ) - (l : ℤ) ∧ b ≤ k then
            (-(u : K)) ^ (-(b : ℤ)) •
              (Spider.ladderE K (u : K) n k l b ≫
                Spider.ladderF K (u : K) n (k - b) (l + b) a ≫
                ((eqToIso (congrArg (fun x ↦ Spider.strandObj K (u : K) n x .up)
                    (show k - b + a = l by omega))).hom ⊗ₘ
                  (eqToIso (congrArg (fun x ↦ Spider.strandObj K (u : K) n x .up)
                    (show l + b - a = k by omega))).hom))
          else 0 := by
  let hqg := isGenericQuantumParameter_of_transcendental hq
  let hq' := hqg.sub_inv_ne_zero
  let _ := spiderBraidedCategory hq hv
  let _ := repSLnBraidedCategory hq hv
  let F := gammaFunctor hqg n
  let Sk := Spider.strandObj K (u : K) n k .up
  let Sl := Spider.strandObj K (u : K) n l .up
  apply (gammaFunctor_faithful hq n).map_injective
  apply ObjectProperty.hom_ext
  let eL : fundObj hq' n k ⊗ fundObj hq' n l ≅ (F.obj (Sk ⊗ Sl)).obj :=
    ((gammaStrandIso hqg n k hk).symm ⊗ᵢ (gammaStrandIso hqg n l hl).symm) ≪≫
      ((repSLnProp hq' n).ι.mapIso (μIso F Sk Sl))
  let eR : (F.obj (Sl ⊗ Sk)).obj ≅ fundObj hq' n l ⊗ fundObj hq' n k :=
    ((repSLnProp hq' n).ι.mapIso (μIso F Sl Sk).symm) ≪≫
      (gammaStrandIso hqg n l hl ⊗ᵢ gammaStrandIso hqg n k hk)
  apply (cancel_epi eL.hom).mp
  apply (cancel_mono eR.hom).mp
  have hLHS : eL.hom ≫ (F.map (β_ Sk Sl).hom).hom ≫ eR.hom = (fundBraid hqg v n k l).hom := by
    have hbr : (F.map (β_ Sk Sl).hom).hom =
        (δ F Sk Sl).hom ≫ (repSLnBraiding hqg v n (F.obj Sk) (F.obj Sl)).hom.hom ≫
          (μ F Sl Sk).hom := by
      have h1 := gammaFunctor_map_spiderBraiding hq hv Sk Sl
      have h2 := congrArg (fun g ↦ ((δ (gammaFunctor hqg n) Sk Sl) ≫ g).hom) h1
      rw [← Category.assoc, Functor.Monoidal.δ_μ, Category.id_comp,
        repSLnBraidedCategory_braiding] at h2
      rw [spiderBraidedCategory_braiding]
      exact h2
    dsimp only [eL, eR, Iso.trans_hom, Iso.symm_hom, tensorIso_hom]
    -- Unfold `ι.mapIso` on `μIso` and `(μIso F Sl Sk).symm` as `μ` / `δ`, and reassociate.
    change ((gammaStrandIso hqg n k hk).inv ⊗ₘ (gammaStrandIso hqg n l hl).inv) ≫
        (μ F Sk Sl).hom ≫ (F.map (β_ Sk Sl).hom).hom ≫ (δ F Sl Sk).hom ≫
        ((gammaStrandIso hqg n l hl).hom ⊗ₘ (gammaStrandIso hqg n k hk).hom) = _
    rw [hbr, repSLnBraiding_gammaStrand hq hv hk hl]
    have hμδ1 : (μ F Sk Sl).hom ≫ (δ F Sk Sl).hom = 𝟙 _ :=
      congrArg (fun g ↦ g.hom) (Functor.Monoidal.μ_δ F Sk Sl)
    have hμδ2 : (μ F Sl Sk).hom ≫ (δ F Sl Sk).hom = 𝟙 _ :=
      congrArg (fun g ↦ g.hom) (Functor.Monoidal.μ_δ F Sl Sk)
    simp only [Category.assoc]
    rw [reassoc_of% hμδ1, reassoc_of% hμδ2]
    rw [← Category.assoc ((gammaStrandIso hqg n k hk).inv ⊗ₘ _),
      tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id, tensorHom_id,
      id_whiskerRight, Category.id_comp]
    rw [tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id,
      tensorHom_id, id_whiskerRight, Category.comp_id]
  have hRHS : eL.hom ≫ (F.map (
      ((-1 : K) ^ ((k : ℤ) + (k : ℤ) * (l : ℤ)) *
        (u : K) ^ (k : ℤ) * (v : K) ^ (-((k : ℤ) * (l : ℤ)))) •
        ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          if h : (b : ℤ) - (a : ℤ) = (k : ℤ) - (l : ℤ) ∧ b ≤ k then
            (-(u : K)) ^ (-(b : ℤ)) •
              (Spider.ladderE K (u : K) n k l b ≫
                Spider.ladderF K (u : K) n (k - b) (l + b) a ≫
                ((eqToIso (congrArg (fun x ↦ Spider.strandObj K (u : K) n x .up)
                    (show k - b + a = l by omega))).hom ⊗ₘ
                  (eqToIso (congrArg (fun x ↦ Spider.strandObj K (u : K) n x .up)
                    (show l + b - a = k by omega))).hom))
          else 0)).hom ≫ eR.hom =
      fundBraidSum hqg v n k l := by
    have hhom_smul : ∀ {X Y : RepSLn hq' n} (c : K) (g : X ⟶ Y), (c • g).hom = c • g.hom :=
      fun _ _ ↦ rfl
    have hhom_sum : ∀ {X Y : RepSLn hq' n} (s : Finset ℕ) (g : ℕ → (X ⟶ Y)),
        (∑ i ∈ s, g i).hom = ∑ i ∈ s, (g i).hom := by
      intro X Y s g
      classical
      induction s using Finset.induction with
      | empty => rfl
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        exact congrArg ((g x).hom + ·) ih
    have hhom_zero : ∀ {X Y : RepSLn hq' n}, (0 : X ⟶ Y).hom = 0 := rfl
    rw [Functor.map_smul, Functor.map_sum, hhom_smul, hhom_sum]
    simp only [Functor.map_sum, hhom_sum, Linear.smul_comp, Linear.comp_smul,
      Preadditive.comp_sum, Preadditive.sum_comp]
    rw [fundBraidSum_def]
    congr 1
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    by_cases hcond : (b : ℤ) - (a : ℤ) = (k : ℤ) - (l : ℤ) ∧ b ≤ k
    · have hcond' : -(a : ℤ) + (b : ℤ) = (k : ℤ) - (l : ℤ) ∧ b ≤ k :=
        ⟨by linarith [hcond.left], hcond.right⟩
      simp only [hcond, hcond', and_self, ↓reduceDIte]
      rw [Functor.map_smul, hhom_smul]
      simp only [Linear.smul_comp, Linear.comp_smul]
      congr 1
      dsimp only [eL, eR, Iso.trans_hom, Iso.symm_hom, tensorIso_hom]
      simp only [Category.assoc]
      exact gammaFunctor_map_spiderLadderE_comp_F hqg hk hl hcond.right
        (show k - b + a = l by omega) (show l + b - a = k by omega)
    · have hcond' : ¬ (-(a : ℤ) + (b : ℤ) = (k : ℤ) - (l : ℤ) ∧ b ≤ k) :=
        fun ⟨h1, h2⟩ ↦ hcond ⟨by linarith, h2⟩
      simp only [hcond, hcond', ↓reduceDIte, Functor.map_zero, hhom_zero,
        Limits.zero_comp, Limits.comp_zero]
  simp only [Category.assoc]
  exact hLHS.trans ((fundBraidSum_eq_fundBraid hqg v hk hl).symm.trans hRHS.symm)

end SpiderBraiding

end Papers.arxiv_1210_6437
