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

This is the last step of §6.2: Theorem 6.2.1 (`BraidingDot`) and the single-sum formula for
$\Phi_m^n(T_i)$ (`BraidingDotSingleSum`) give the formula of Corollary 6.2.3 in
$\mathcal{R}ep(\mathrm{SL}_n)$, which is transported to the spider along $\Gamma_n$.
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

/-! ### Braided Monoidal Structure on $\mathcal{S}p(\mathrm{SL}_n)$ -/

/-- The braiding isomorphism $\beta_{X, Y} : X \otimes Y \xrightarrow{\sim} Y \otimes X$ on
$\mathcal{S}p(\mathrm{SL}_n)$ induced by transporting the Jimbo $R$-matrix braiding on
$\mathcal{R}ep(\mathrm{SL}_n)$ across the fully faithful strong monoidal functor $\Gamma_n$. -/
def spiderBraiding [CharZero K] {q : K} (hq : Transcendental ℚ q)
    {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q)
    (X Y : Spider K q n) : X ⊗ Y ≅ Y ⊗ X :=
  let hqg := isGenericQuantumParameter_of_transcendental hq
  letI := repSLnBraidedCategory hq hv
  letI := gammaFunctor_faithful hq n
  letI := gammaFunctor_full hq n
  let F := gammaFunctor hqg n
  (Functor.FullyFaithful.ofFullyFaithful F).preimageIso
    ((μIso F X Y).symm ≪≫ β_ (F.obj X) (F.obj Y) ≪≫ μIso F Y X)

/-- `gammaFunctor` transports `spiderBraiding` to the $R$-matrix braiding on
$\mathcal{R}ep(\mathrm{SL}_n)$. -/
theorem gammaFunctor_map_spiderBraiding [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q)
    (X Y : Spider K q n) :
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
def spiderBraidedCategory [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q) :
    BraidedCategory (Spider K q n) :=
  letI := repSLnBraidedCategory hq hv
  letI := gammaFunctor_faithful hq n
  BraidedCategory.ofFaithful (gammaFunctor (isGenericQuantumParameter_of_transcendental hq) n)
    (spiderBraiding hq hv) (gammaFunctor_map_spiderBraiding hq hv)

/-- The braiding isomorphism of `spiderBraidedCategory` is `spiderBraiding`. -/
theorem spiderBraidedCategory_braiding [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q)
    (X Y : Spider K q n) :
    letI := spiderBraidedCategory hq hv
    (β_ X Y) = spiderBraiding hq hv X Y := by
  rfl

/-- $\Gamma_n : \mathcal{S}p(\mathrm{SL}_n) \to \mathcal{R}ep(\mathrm{SL}_n)$ is a braided
strong monoidal functor (`arXiv:1210.6437v4`, §6.2). -/
@[instance_reducible]
def gammaFunctorBraided [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q) :
    letI := spiderBraidedCategory hq hv
    letI := repSLnBraidedCategory hq hv
    (gammaFunctor (isGenericQuantumParameter_of_transcendental hq) n).Braided :=
  letI := spiderBraidedCategory hq hv
  letI := repSLnBraidedCategory hq hv
  { braided := fun X Y ↦ gammaFunctor_map_spiderBraiding hq hv X Y }

/-! ### Corollary 6.2.3: Explicit Ladder-Web Formula for $\beta_{k^+, l^+}$ -/

/-- Conjugating by composite isomorphisms is conjugating twice. -/
private theorem conj_trans_tensorHom {C : Type*} [Category* C] [MonoidalCategory C]
    {A A' A'' B B' B'' : C} (a : A ≅ A') (b : B ≅ B') (a' : A' ≅ A'') (b' : B' ≅ B'')
    {f : A'' ⊗ B'' ⟶ B'' ⊗ A''} {g : A' ⊗ B' ⟶ B' ⊗ A'}
    (h : (a'.hom ⊗ₘ b'.hom) ≫ f ≫ (b'.inv ⊗ₘ a'.inv) = g) :
    ((a ≪≫ a').hom ⊗ₘ (b ≪≫ b').hom) ≫ f ≫ ((b ≪≫ b').inv ⊗ₘ (a ≪≫ a').inv) =
      (a.hom ⊗ₘ b.hom) ≫ g ≫ (b.inv ⊗ₘ a.inv) := by
  rw [← h]
  simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom_assoc]

private theorem repSLnBraiding_gammaStrand [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q)
    {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
    let hqg := isGenericQuantumParameter_of_transcendental hq
    let F := gammaFunctor hqg n
    (repSLnBraiding hqg v n
        (F.obj (Spider.strandObj K q n k))
        (F.obj (Spider.strandObj K q n l))).hom.hom =
      ((gammaStrandIso hqg n k hk).hom ⊗ₘ (gammaStrandIso hqg n l hl).hom) ≫
      (fundBraid hqg v n k l).hom ≫
      ((gammaStrandIso hqg n l hl).inv ⊗ₘ (gammaStrandIso hqg n k hk).inv) := by
  dsimp only
  let hqg := isGenericQuantumParameter_of_transcendental hq
  let hq' := hqg.sub_inv_ne_zero
  let eK : ((gammaFunctor hqg n).obj (Spider.strandObj K q n k)).obj ≅
      fundTensorObj K q n ![k] :=
    gammaStrandIso hqg n k hk ≪≫ (ρ_ (fundObj K q n k)).symm
  let eL : ((gammaFunctor hqg n).obj (Spider.strandObj K q n l)).obj ≅
      fundTensorObj K q n ![l] :=
    gammaStrandIso hqg n l hl ≪≫ (ρ_ (fundObj K q n l)).symm
  have hk1 : ∀ i : Fin 1, (![k] : Fin 1 → ℕ) i ≤ n := fun i ↦ by fin_cases i; exact hk
  have hl1 : ∀ j : Fin 1, (![l] : Fin 1 → ℕ) j ≤ n := fun j ↦ by fin_cases j; exact hl
  have h := repSLnBraiding_eq_of_iso hq hv hk1 hl1 eK eL
  rw [h]
  exact conj_trans_tensorHom _ _ _ _ (fundTensorBraid_single_hom hqg v n k l)

/-- $\Gamma_n$ sends a rung $E^{(s)}$ followed by a rung $F^{(r)}$ ending on the strands
$l^+ \otimes k^+$ to the corresponding composite of rungs of the quantum exterior algebra, for
any labels of the middle strands. -/
private theorem gammaFunctor_map_rungE_comp_rungF {q : K}
    (hq : IsGenericQuantumParameter q) {n k l a b r s : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
    let F := gammaFunctor hq n
    ((gammaStrandIso hq n k hk).inv ⊗ₘ (gammaStrandIso hq n l hl).inv) ≫
      (μ F (Spider.strandObj K q n k) (Spider.strandObj K q n l)).hom ≫
      (F.map (Spider.rungE K q n s k l a b ≫ Spider.rungF K q n r a b l k)).hom ≫
      (δ F (Spider.strandObj K q n l) (Spider.strandObj K q n k)).hom ≫
      ((gammaStrandIso hq n l hl).hom ⊗ₘ (gammaStrandIso hq n k hk).hom) =
    qExtRungE q n s k l a b ≫ qExtRungF q n r a b l k := by
  dsimp only
  let hq' := hq.sub_inv_ne_zero
  let F := gammaFunctor hq n
  have hgm : (F.map (Spider.rungE K q n s k l a b ≫ Spider.rungF K q n r a b l k)).hom =
      ((gammaFree K q n).map
        (FreeSpider.rungE K n s k l a b ≫ FreeSpider.rungF K n r a b l k)).hom := by
    rw [← gammaFunctor_map_toSpider hq n, (toSpider K q n).map_comp]
    rfl
  have h' : (strandTensorIso q n k l hk hl).inv ≫
      ((gammaFree K q n).map
        (FreeSpider.rungE K n s k l a b ≫ FreeSpider.rungF K n r a b l k)).hom ≫
      (strandTensorIso q n l k hl hk).hom =
      qExtRungE q n s k l a b ≫ qExtRungF q n r a b l k := by
    rw [gammaFree_map_rungE_comp_rungF_hom hq' hk hl hl hk]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  have h'' : ((strandIso q n k hk).inv ⊗ₘ (strandIso q n l hl).inv) ≫
      (μ (gammaFree K q n) (FreeSpider.strandObj K n k)
        (FreeSpider.strandObj K n l)).hom ≫
      ((gammaFree K q n).map
        (FreeSpider.rungE K n s k l a b ≫ FreeSpider.rungF K n r a b l k)).hom ≫
      (δ (gammaFree K q n) (FreeSpider.strandObj K n l)
        (FreeSpider.strandObj K n k)).hom ≫
      ((strandIso q n l hl).hom ⊗ₘ (strandIso q n k hk).hom) =
      qExtRungE q n s k l a b ≫ qExtRungF q n r a b l k := by
    simpa only [strandTensorIso, Category.assoc] using h'
  exact (congrArg (fun x ↦
    ((gammaStrandIso hq n k hk).inv ⊗ₘ (gammaStrandIso hq n l hl).inv) ≫
      (μ F _ _).hom ≫ x ≫ (δ F _ _).hom ≫
      ((gammaStrandIso hq n l hl).hom ⊗ₘ (gammaStrandIso hq n k hk).hom)) hgm).trans h''

/-- **Corollary 6.2.3** of Cautis–Kamnitzer–Morrison (`arXiv:1210.6437v4`, §6.2): for the
braiding `spiderBraidedCategory` on $\mathcal{S}p(\mathrm{SL}_n)$ (with chosen $n$-th root
$v^n = q$ of the quantum parameter), the crossing of two upward strands $k^+$ and $l^+$
($0 \le k, l \le n$) is the sum of ladder webs
$$\beta_{k^+, l^+} = (-1)^{k + kl} q^k v^{-kl} \sum_{\substack{a, b \ge 0 \\ b - a = k - l}}
  (-q)^{-b} F^{(a)} E^{(b)},$$
where $E^{(b)} : k^+ \otimes l^+ \to (k - b)^+ \otimes (l + b)^+$ and
$F^{(a)} : (k - b)^+ \otimes (l + b)^+ \to l^+ \otimes k^+$ are the rungs `Spider.rungE` and
`Spider.rungF`.

The sum is indexed by $b \in \{0, \ldots, k\}$ with $a = l + b - k$. When $l + b < k$ the
truncated subtraction gives $a = 0$ and the summand vanishes, because `Spider.rungF` is zero
unless $(k - b) + a = l$. -/
theorem spider_braiding_eq_ladder_sum [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q)
    {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
    letI := spiderBraidedCategory hq hv
    (β_ (Spider.strandObj K q n k) (Spider.strandObj K q n l)).hom =
      ((-1 : K) ^ (k + k * l) * q ^ k * ((v : K) ^ (k * l))⁻¹) •
        ∑ b ∈ Finset.range (k + 1), ((-q) ^ b)⁻¹ •
          (Spider.rungE K q n b k l (k - b) (l + b) ≫
            Spider.rungF K q n (l + b - k) (k - b) (l + b) l k) := by
  let hqg := isGenericQuantumParameter_of_transcendental hq
  let hq' := hqg.sub_inv_ne_zero
  let _ := spiderBraidedCategory hq hv
  let _ := repSLnBraidedCategory hq hv
  let F := gammaFunctor hqg n
  let Sk := Spider.strandObj K q n k
  let Sl := Spider.strandObj K q n l
  apply (gammaFunctor_faithful hq n).map_injective
  apply ObjectProperty.hom_ext
  let eL : fundObj K q n k ⊗ fundObj K q n l ≅ (F.obj (Sk ⊗ Sl)).obj :=
    ((gammaStrandIso hqg n k hk).symm ⊗ᵢ (gammaStrandIso hqg n l hl).symm) ≪≫
      ((repSLnProp K q n).ι.mapIso (μIso F Sk Sl))
  let eR : (F.obj (Sl ⊗ Sk)).obj ≅ fundObj K q n l ⊗ fundObj K q n k :=
    ((repSLnProp K q n).ι.mapIso (μIso F Sl Sk).symm) ≪≫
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
      ((-1 : K) ^ (k + k * l) * q ^ k * ((v : K) ^ (k * l))⁻¹) •
        ∑ b ∈ Finset.range (k + 1), ((-q) ^ b)⁻¹ •
          (Spider.rungE K q n b k l (k - b) (l + b) ≫
            Spider.rungF K q n (l + b - k) (k - b) (l + b) l k))).hom ≫ eR.hom =
      fundBraidSum q v n k l := by
    have hhom_smul : ∀ {X Y : RepSLn K q n} (c : K) (g : X ⟶ Y), (c • g).hom = c • g.hom :=
      fun _ _ ↦ rfl
    have hhom_sum : ∀ {X Y : RepSLn K q n} (s : Finset ℕ) (g : ℕ → (X ⟶ Y)),
        (∑ i ∈ s, g i).hom = ∑ i ∈ s, (g i).hom := by
      intro X Y s g
      classical
      induction s using Finset.induction with
      | empty => rfl
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        exact congrArg ((g x).hom + ·) ih
    rw [Functor.map_smul, Functor.map_sum, hhom_smul, hhom_sum,
      fundBraidSum_eq_sum_qExtRung v]
    simp only [Linear.smul_comp, Linear.comp_smul, Preadditive.comp_sum, Preadditive.sum_comp]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Functor.map_smul, hhom_smul]
    simp only [Linear.smul_comp, Linear.comp_smul]
    congr 1
    dsimp only [eL, eR, Iso.trans_hom, Iso.symm_hom, tensorIso_hom]
    simp only [Category.assoc]
    exact gammaFunctor_map_rungE_comp_rungF hqg hk hl
  simp only [Category.assoc]
  exact hLHS.trans ((fundBraidSum_eq_fundBraid hqg v n k l).symm.trans hRHS.symm)

end SpiderBraiding

end Papers.arxiv_1210_6437
