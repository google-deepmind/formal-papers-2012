/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.Braiding
public import Papers.arxiv_1210_6437.DotAlgIrredSimple
public import Papers.arxiv_1210_6437.QuantumSkewHoweGrading
public import Papers.arxiv_1210_6437.RepLadders
public import Papers.arxiv_1210_6437.SpiderArrowReversal
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Basic.Complex.Basic

/-!
# Webs and quantum skew Howe duality (`arXiv:1210.6437v4`)

A guided tour of the formalization of Sabin Cautis, Joel Kamnitzer, and Scott Morrison,
*Webs and quantum skew Howe duality*, `arXiv:1210.6437v4` (*Math. Ann.* 360 (2014), 351–390,
DOI `10.1007/s00208-013-0984-4`). Each entry gives the numbered result of the paper, the Lean
declaration, and what that declaration says. Nothing is proved in this file apart from the
non-vacuity witnesses at the end.

Throughout, `K` is a field and `q : K` is the quantum parameter. Every hypothesis on it is called
`hq` and is one of `q ≠ 0`, `q - q⁻¹ ≠ 0`, `IsGenericQuantumParameter q` (`q` is nonzero and not a
root of unity) and `Transcendental ℚ q`, each implying the one before
(`ne_zero_of_sub_inv_ne_zero`, `IsGenericQuantumParameter.sub_inv_ne_zero`,
`isGenericQuantumParameter_of_transcendental`). Results marked (generic) assume the third and
results marked (transcendental) the fourth, together with `[CharZero K]`, which provides the
`ℚ`-algebra structure on `K` that `Transcendental ℚ q` refers to. Results of §6 assume in addition
a chosen `n`-th root of `q`, a unit `v : Kˣ` with `v ^ n = q`, playing the role of $q^{1/n}$; it
is a unit because its inverse enters the braiding.

The modules, objects and morphisms on the representation side (`QExtMod K q n k`,
`fundObj K q n k`, `RepSLn K q n`, `qExtMerge`, `qExtSplit`, the tags, the rungs, `heckeR`,
`jimboR`) take `q : K` and no proof. For $q - q^{-1} = 0$, that is $q \in \{0, 1, -1\}$, where the
formulas of §3.1 do not define an action, $U_q(\mathfrak{sl}_n)$ acts on $\bigwedge_q^k K^n$
through its counit (`QExtMod.smul_eq_counit_smul`); this is a totalisation with no mathematical
content, and every result about these modules assumes at least $q - q^{-1} \ne 0$, or is a formula
for a linear map valid for every $q$, or is an identity between the linear maps of the $R$-matrix
family proved for $q \ne 0$. The monoidal, rigid and pivotal structures of `RepSLn K q n`
are instances. The functors `gammaFunctor hq n`, `phiTruncFunctor hq m n`, `phiBullet hq n` and
the isomorphisms `fundBraid hq v n k l` exist only for generic `q` and take the hypothesis
`hq : IsGenericQuantumParameter q` as an explicit argument, which their types do not mention.

The presented algebra `DotAlgRing R u S` of §4.4 is defined over a commutative ring `R`, where the
parameter has to be given as a unit `u : Rˣ`. Statements about it over a field keep `u : Kˣ`, with
hypotheses on `(u : K)`. The actions `qExtNMDegUqSlAlgHom` and `qExtNMDegDotAlgTruncRep` and the
theorems about them are stated for `q : K`; they are defined at the unit with value `q`.

## §2. The spider category

* **§2.1, §2.2**: `FreeSpider K n` and `Spider K q n` are the free spider category and its
  quotient $\mathcal{S}p(\mathrm{SL}_n)$ by the relations (2.3) to (2.10); `toSpider` is the
  quotient functor and `Spider.lift` its universal property.
* **Relations**: `SpiderRel` is the list of relations (2.3) to (2.10). The tag migrations (2.7)
  and (2.8) follow from the others, which form `SpiderCoreRel`:
  `spiderIdeal_eq_spiderCoreIdeal` says the two lists generate the same tensor ideal, for
  every $q$.
* **Free endpoints**: `Spider.merge`, `Spider.split`, `Spider.rungE`, `Spider.rungF` are the
  trivalent vertices and ladder rungs for arbitrary labels, zero unless the labels add up. The
  letters $E$ and $F$ are those of the paper's ladder pictures: `Spider.rungE` moves labels from
  the left strand to the right strand and is the image under $\Psi_m^n$ of the generator
  $F_i^{(s)}$ of $\dot{U}(\mathfrak{gl}_m)$, and `Spider.rungF` is the image of $E_i^{(r)}$.
* **Lemma 2.2.1**: `Spider.clockwiseLoop_eq_qBinom` (the clockwise loop labelled $k$ of (2.11)
  is $\begin{bmatrix} n \\ k \end{bmatrix}_q$; its mirror image is
  `Spider.counterclockwiseLoop_eq_qBinom`),
  `Spider.tagUpL_comp_tagDownR` (two tags cancel),
  `Spider.serre_web` and `Spider.serre_web_zero` (for $q - q^{-1} \ne 0$; the quantum Serre
  relation for webs, and its form when the middle strand is labelled $0$). The
  divided-power Serre relations `Spider.rungE_serre_010`, `Spider.rungE_serre_101`,
  `Spider.rungF_serre_010`, `Spider.rungF_serre_101` hold for every $q$.
* **Arrow reversals**: reversing all arrows of a web is the half-turn rotation `halfTurn`. The
  rungs on downward strands are `Spider.rungEDown` and `Spider.rungFDown`, and the arrow
  reversals of (2.4), (2.5), (2.9) and (2.10) are `Spider.splitDown_comp_mergeDown`,
  `Spider.partialTraceLeft_mergeDown_comp_splitDown`, `Spider.rungEDown_comp_rungEDown` and
  `Spider.rungEDown_comp_rungFDown`, with their mirror images.

## §3. The functor to representations and the main theorem

* **§3.1**: `QExt K q n` is $\bigwedge_q^\bullet K^n$, the algebra with basis the subsets of
  $\{1, \ldots, n\}$ and the product given by a formula on this basis
  (`QExt.basisVec_mul_basisVec`); the quotient of the tensor algebra by which the paper defines it
  is not constructed. It is a $U_q(\mathfrak{sl}_n)$-module, and `QExt.deg K q n k` is its
  submodule $\bigwedge_q^k K^n$ of degree $k$. `QExtMod` is this submodule as a module, `fundObj`
  the corresponding object, and
  `RepSLn` the full subcategory of finite-dimensional $U_q(\mathfrak{sl}_n)$-modules on tensor
  products of fundamental representations and their duals, with pivotal structure
  `RepSLn.instPivotalCategory`. Its objects are those built from the unit object and the `fundObj`
  by tensor products and duals (`IsRepSLnObj`); it is not closed under isomorphism.
* **Lemma 3.1.1**: the product and coproduct of $\bigwedge_q^\bullet K^n$ are maps of
  $U_q(\mathfrak{sl}_n)$-modules (`QExt.mulHom`, `QExt.comulHom`). `qExtMerge`, `qExtSplit` are
  their graded components (`qExtMerge_hom_hom`, `qExtSplit_hom_hom`; on basis vectors they are the
  paper's formulas, `qExtMerge_tmul_basis`, `qExtSplit_basis`), defined for arbitrary labels
  and zero unless the labels add up; `qExtTagUp`, `qExtTagIso` are the duality maps.
* **Lemma 3.1.2**: `QExt K q n` carries a Mathlib `Coalgebra` instance, for every $q$
  (`QExt.comul_basisVec`, `QExt.counit_basisVec`; at $q = 0$ by the convention $0^{-1} = 0$),
  with coassociativity as module maps
  `QExt.comulHom_coassoc`; `qExtSplit_coassoc` is coassociativity of the equivariant maps
  $M'_{k,l}$ for all labels, with the associator of $\mathcal{R}ep(\mathrm{SL}_n)$, and
  `qExtMerge_assoc` is associativity of the $M_{k,l}$. Both are derived from the algebra and
  coalgebra structure of `QExt K q n`.
* **Theorem 3.2.1** (generic): `gammaFunctor` is the functor
  $\Gamma_n : \mathcal{S}p(\mathrm{SL}_n) \to \mathcal{R}ep(\mathrm{SL}_n)$; it is $K$-linear
  (`gammaFunctor_linear`), strong monoidal (`gammaFunctorMonoidal`) and pivotal
  (`gammaFunctor_isPivotal`).
* **Lemma 3.2.2**: `qBinom_eq_sum_invCount` writes a quantum binomial coefficient as a sum over
  subsets weighted by inversion counts.
* **Theorem 3.3.1** (transcendental): `gammaFunctor_isEquivalence` says that $\Gamma_n$ is an
  equivalence of categories. The parts are `gammaFunctor_faithful`, `gammaFunctor_full` and
  `gammaFunctor_essSurj`, and `spiderEquivRepSLn hq n : Spider K q n ≌ RepSLn K q n` is the
  resulting equivalence.

## §4. Quantum skew Howe duality

* **§4.1**: `DotUqGl` is Lusztig's idempotent form $\dot{U}(\mathfrak{gl}_m)$, `DotUqGlTrunc`
  its quotient $\dot{U}^n(\mathfrak{gl}_m)$ by the weights that are not $n$-bounded, and
  `DotUqGlNBounded` the full subcategory of that quotient on the $n$-bounded weights. The
  relations `DotRel` are Eqs. (4.1) to (4.5) and the normalisations
  $E_i^{(0)} \mathbf{1}_{\underline{k}} = \mathbf{1}_{\underline{k}} =
  F_i^{(0)} \mathbf{1}_{\underline{k}}$.
* **Theorem 4.2.1** (classical skew Howe duality) is recalled in the paper and not formalized.
* **Theorem 4.2.2(1)**: `finrank_bzExtAlgDeg` computes
  $\dim \bigwedge_q^K(K^n \otimes K^m) = \binom{mn}{K}$ for $q \ne 0$. Here
  `BZExtAlgDeg q n m K` is the span of the ordered monomials of degree $K$ in the presented
  algebra `BZExtAlg`; `bzExtAlgDeg_eq_bzGenSpan_pow` identifies it with the span of all products
  of $K$ generators, and `bzExtAlgGradedAlgebra` says these subspaces grade the algebra.
* **Theorem 4.2.2(2)** (transcendental): `quantumSkewHoweDoubleCentralizerUqSl` identifies the
  degree $K$ block of the truncated idempotent algebra of $\mathfrak{gl}_m$ with the commutant
  of $U_q(\mathfrak{sl}_n)$; `quantumSkewHoweDoubleCentralizerA` identifies it with the
  commutant of the truncated idempotent algebra of $\mathfrak{gl}_n$.
* **Theorem 4.2.2(3)** (transcendental): `exists_quantumSkewHowe_bimodule_equiv` gives an
  isomorphism of $\bigwedge_q^K(K^n \otimes K^m)$ with $\bigoplus_\mu V(\mu) \otimes V(\mu^t)$,
  equivariant for both truncated idempotent algebras, with `dotAlgIrred` as the simple modules.
* **Theorem 4.2.2(4)**: `qExtTensorWeightEquiv` identifies
  $\bigwedge_q^{k_1} K^n \otimes \cdots \otimes \bigwedge_q^{k_m} K^n$ with the
  $\underline{k}$-weight space, as $U_q(\mathfrak{sl}_n)$-modules.
* **Lemma 4.2.3**: `bzActE_bzTuple` and `bzActF_bzTuple` compute the action of $E_p$ and $F_p$
  on the monomial basis; `phiTruncFunctor_map_divE` and `phiTruncFunctor_map_divF` (generic)
  identify the images of $E_p$ and $F_p$ under $\Phi_m^n$ with ladder maps.
* **§4.4** (generic): `phiTruncFunctor` is the functor $\Phi_m^n$ from `DotUqGlTrunc` to
  `FiniteHopfModuleCat K (UqSl K q n)`, the category of finite-dimensional
  $U_q(\mathfrak{sl}_n)$-modules. Its values on $n$-bounded weights are tensor products of
  fundamental representations, and its values on other weights are zero.
* **Theorem 4.4.1** (transcendental): `phiTruncFunctor_faithful` says $\Phi_m^n$ is faithful;
  `phiTruncFunctor_map_bijective_of_weightSum_eq` says it is bijective on morphisms between
  weights with equal sum; `phiTruncFunctor_not_full_of_sum_ne` shows it is not full in general.
* **Lemma 4.4.2** (transcendental): `dotAlgQuotEquivPiEnd` and `dotAlgTruncEquivPiEnd` say
  the action maps `dotAlgQuotPiRep`, `dotAlgTruncPiRep` of the truncated idempotent algebras on
  their simple modules `dotAlgIrred` are isomorphisms onto products of matrix algebras.
  `isSimpleModule_dotAlgIrred` says `dotAlgIrred K u μ` is a simple module for dominant `μ`
  (in particular nonzero, `nontrivial_dotAlgIrred`), and `dotAlgIrred_intertwiner_eq_zero` says
  the modules of distinct dominant weights are not isomorphic.

## §5. Ladders

* **Proposition 5.1.2**: `ladderQuotEquivDotNBounded` is the equivalence between the ladder
  category modulo its relations and `DotUqGlNBounded`. The relations `LadderRel` include, besides
  those printed, that a rung labelled $0$ is absent and that rungs between distant pairs of
  uprights commute. The Serre relation (5.5) is imposed in divided-power form;
  `toLadderQuot_map_serre_E` and `toLadderQuot_map_serre_F` are the form printed, with $[2]_q$.
* **Proposition 5.2.1** (every $q$): `psiFunctor` is the functor $\Psi_m^n$ from
  `DotUqGlNBounded`, the full subcategory of $\dot{U}^n(\mathfrak{gl}_m)$ on the $n$-bounded
  weights, to $\mathcal{S}p(\mathrm{SL}_n)$. It is defined through the inverse of the equivalence
  of Proposition 5.1.2; `psiFunctor_map_divE` and `psiFunctor_map_divF` compute it on the
  generators $E_i^{(r)}$ and $F_i^{(r)}$.
* **Proposition 5.2.2** (generic): `psiCompGammaIsoPhi` is the natural isomorphism
  $\Gamma_n \circ \Psi_m^n \cong \Phi_m^n$ of functors on `DotUqGlNBounded`. Its components
  (`psiCompGammaIsoPhi_hom_app`) are the canonical identifications `psiGammaObjIsoPhiObj` of
  $\Gamma_n(\Psi_m^n(\underline{k}))$ with the tensor product of fundamental representations.
* **Relations (2.10), (5.1), (5.2), (5.5) and distant commutation (4.4) in
  $\mathcal{R}ep(\mathrm{SL}_n)$** (generic):
  `repTensorRung_switch`, `repTensorRung_comm_EF`, `repTensorRungE_comm_far`,
  `repTensorRungF_comm_far`, `repTensorRungE_serre`, `repTensorRungF_serre` are the relations
  between the rungs `repTensorRungE`, `repTensorRungF` on tensor products of fundamental
  representations, the images under $\Gamma_n$ of the relations between rungs in the spider.
* **Theorem 5.3.1** (every $q$): `laddering_theorem` says every morphism between upward objects
  is a ladder (`IsLadder`): after padding with `0`- and `n`-strands it is the image of a morphism
  of the ladder category (`IsLadderImage`); `laddering_theorem_psi` says that the conjugate of
  every morphism of the spider by the explicit isomorphisms `spiderUpPadIso` (tags and padding)
  is $\Psi_M^n(g)$ for some $M$ and some morphism $g$ of $\dot{U}^n(\mathfrak{gl}_M)$
  (`IsPsiImage`), and `exists_iso_psiFunctor_map_conj` is the corollary with unspecified
  isomorphisms used in the proof of Theorem 3.3.1;
  `isLadderable_hom` is the form used in the induction: after padding, the web is a linear
  combination of composites of rungs (`IsLadderWeb`).

## §6. Braidings

* **Lemma 6.1.1** (for $q \ne 0$): `lusztigT''_eq_sum_divF_comp_divE` and
  `lusztigT''_eq_sum_divE_comp_divF`
  rewrite Lusztig's $T''_{i,-1} \mathbf{1}_{\underline{k}}$ as a single sum.
* **Lemma 6.1.2** (transcendental): `isIso_braidGenT`, `braidGenT_braid_rel`,
  `braidGenT_comm`
  say the $T_i$ are invertible and satisfy the braid relations.
* **Lemma 6.1.3**: `dotBulletBraiding_naturality_left` and
  `dotBulletBraiding_naturality_right` say the braiding on $\dot{U}^n(\mathfrak{gl}_\bullet)$ is
  natural.
* **Theorem 6.1.4**: `dotUqGlBulletBraidedCategory` is the braided monoidal structure on
  $\dot{U}^n(\mathfrak{gl}_\bullet)$. Its braiding `dotBulletBraiding` is defined by recursion
  through the hexagon identities, and `dotBulletBraiding_hom_eq_braidTWord` says it is the
  paper's $T_w \mathbf{1}_{\underline{k}\,\underline{l}}$: the product
  `DotUqGlBullet.braidTWord` of the generators $T_i$ along the reduced word
  `DotUqGlBullet.blockWord` of the block permutation `DotUqGlBullet.blockPerm`;
  `dotBulletBraiding_hom_eq_braidTWord_of_isReduced` is the same statement along every reduced
  word of that permutation.
* **Theorem 6.2.1**: `phiBulletBraided` says $\Phi^n$ is a braided functor to `RepSLn` with the
  braiding `repSLnBraidedCategory` built from the Jimbo $R$-matrix; the underlying identity is
  `phiBullet_map_dotBulletBraiding`.
* **Lemma 6.2.2** (generic): `fundBraidSum_one_one` says the ladder sum for $k = l = 1$ is the
  $R$-matrix on $K^n \otimes K^n$. The $R$-matrix is `jimboR`, a scalar multiple of `heckeR`,
  which is defined for every $q$ by Jimbo's matrix (`heckeR_tmul_basis`). The ladder formula
  $\tilde{R} = q - F E$ is the theorem `heckeR_eq_smul_id_sub_rungE_comp_rungF`, for $q \ne 0$;
  the Hecke and braid relations `heckeR_sub_comp_heckeR_add`, `heckeR_braid` also hold for
  $q \ne 0$.
* **Corollary 6.2.3**: `spiderBraidedCategory` is the braiding on the spider and
  `gammaFunctorBraided` says $\Gamma_n$ is braided; `spider_braiding_eq_ladder_sum` is the
  formula for the crossing of $k^+$ and $l^+$ as a sum of ladders, each a rung `Spider.rungE`
  followed by a rung `Spider.rungF`, the images under $\Psi$ of $F_i^{(b)}$ and $E_i^{(a)}$.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

namespace Papers.arxiv_1210_6437

/-! ### Non-vacuity witnesses over $\mathbb{C}(X)$ -/

section NonVacuity

/-- For every $n \ge 1$, the rational function $X^n \in \mathbb{C}(X)$ is transcendental
over $\mathbb{Q}$. -/
theorem transcendental_ratFunc_X_pow {n : ℕ} (hn : 1 ≤ n) :
    Transcendental ℚ ((RatFunc.X : RatFunc ℂ) ^ n) := by
  intro ⟨p, hp0, hpeval⟩
  have hmap0 : p.map (algebraMap ℚ ℂ) ≠ 0 := by
    intro h
    apply hp0
    exact Polynomial.map_injective (algebraMap ℚ ℂ) (RingHom.injective _)
      (by simpa only [Polynomial.map_zero] using h)
  have hcomp_eval :
      algebraMap (Polynomial ℂ) (RatFunc ℂ)
        ((p.map (algebraMap ℚ ℂ)).comp (Polynomial.X ^ n)) = 0 := by
    have hX : (RatFunc.X : RatFunc ℂ) = algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X := rfl
    rw [hX, ← map_pow] at hpeval
    have haev : Polynomial.aeval (algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ n)) p =
        algebraMap (Polynomial ℂ) (RatFunc ℂ)
          ((p.map (algebraMap ℚ ℂ)).comp (Polynomial.X ^ n)) := by
      let φ : Polynomial ℂ →ₐ[ℂ] RatFunc ℂ := IsScalarTower.toAlgHom ℂ (Polynomial ℂ) (RatFunc ℂ)
      -- Express `algebraMap` as `φ` (`IsScalarTower.toAlgHom`) so `aeval_algHom_apply` matches.
      change Polynomial.aeval (φ (Polynomial.X ^ n)) p =
        φ ((p.map (algebraMap ℚ ℂ)).comp (Polynomial.X ^ n))
      rw [← Polynomial.aeval_map_algebraMap ℂ, Polynomial.aeval_algHom_apply]
      rfl
    exact haev.symm.trans hpeval
  have hcomp0 : (p.map (algebraMap ℚ ℂ)).comp (Polynomial.X ^ n) = 0 :=
    (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))
      (by simpa only [map_zero] using hcomp_eval)
  have hdeg : (Polynomial.X ^ n : Polynomial ℂ).natDegree ≠ 0 := by
    rw [Polynomial.natDegree_X_pow]; omega
  rcases Polynomial.comp_eq_zero_iff.mp hcomp0 with h1 | ⟨_, h2⟩
  · exact hmap0 h1
  · exact hdeg (by rw [h2, Polynomial.natDegree_C])

/-- The rational function $X \in \mathbb{C}(X)$ is transcendental over $\mathbb{Q}$. -/
theorem transcendental_ratFunc_X : Transcendental ℚ (RatFunc.X : RatFunc ℂ) := by
  simpa using transcendental_ratFunc_X_pow (n := 1) le_rfl

/-- The unit $X \in \mathbb{C}(X)^\times$. -/
private def ratFuncXUnit : (RatFunc ℂ)ˣ :=
  Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero

/-- The hypotheses of **Theorem 3.3.1** (`gammaFunctor_isEquivalence`) are satisfied by
$K = \mathbb{C}(X)$ and $q = X$, giving an equivalence
$\mathcal{S}p(\mathrm{SL}_n) \simeq \mathcal{R}ep(\mathrm{SL}_n)$ for every $n$. -/
example (n : ℕ) :
    Spider (RatFunc ℂ) RatFunc.X n ≌
      RepSLn (RatFunc ℂ) RatFunc.X n :=
  spiderEquivRepSLn transcendental_ratFunc_X n

/-- The hypotheses of §6 are satisfied by $K = \mathbb{C}(X)$, $v = X$ and $q = X^n$ for every
$n \ge 1$: with these, $\Gamma_n$ is a braided functor, and `spider_braiding_eq_ladder_sum hq hv`
gives **Corollary 6.2.3** for all $k, l \le n$. -/
example (n : ℕ) (hn : 1 ≤ n) :
    ∃ (q : RatFunc ℂ) (v : (RatFunc ℂ)ˣ) (hq : Transcendental ℚ q) (hv : (v : RatFunc ℂ) ^ n = q),
      letI := spiderBraidedCategory hq hv
      letI := repSLnBraidedCategory hq hv
      Nonempty ((gammaFunctor (isGenericQuantumParameter_of_transcendental hq) n).Braided) :=
  ⟨RatFunc.X ^ n, ratFuncXUnit, transcendental_ratFunc_X_pow hn, rfl, ⟨gammaFunctorBraided _ _⟩⟩

end NonVacuity

end Papers.arxiv_1210_6437
