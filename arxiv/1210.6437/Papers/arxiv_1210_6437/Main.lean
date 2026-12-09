/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.Braiding

import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Basic.Complex.Basic

/-!
# Webs and Quantum Skew Howe Duality (`arXiv:1210.6437v4`)

Entry point collecting the headline results of Sabin Cautis, Joel Kamnitzer, and Scott Morrison,
*Webs and quantum skew Howe duality*, `arXiv:1210.6437v4` (*Math. Ann.* 360 (2014), 351–390,
DOI `10.1007/s00208-013-0984-4`), together with unconditional non-vacuity witnesses over
$\mathbb{C}(q) = \mathrm{RatFunc}\,\mathbb{C}$.

## Headline Results

* **Theorem 3.2.1 (`thm:gamma`)**: `gammaFunctor` — the $K$-linear strong monoidal pivotal
  functor $\Gamma_n : \mathcal{S}p(\mathrm{SL}_n) \to \mathcal{R}ep(\mathrm{SL}_n)$.
* **Theorem 3.3.1 (`thm:main`)**: `gammaFunctor_isEquivalence` and `spiderEquivRepSLn` —
  for transcendental $u \in K^\times$ in characteristic $0$, $\Gamma_n$ is an equivalence of
  $K$-linear pivotal monoidal categories
  $\mathcal{S}p(\mathrm{SL}_n) \simeq \mathcal{R}ep(\mathrm{SL}_n)$.
* **Theorem 4.2.2 (`th:qSkewHowe`)**: quantum skew Howe duality — flatness
  (`finrank_bzExtAlgDeg`), double centralizer (`quantumSkewHoweDoubleCentralizerA`,
  `quantumSkewHoweDoubleCentralizerUqSl`), bimodule decomposition
  (`exists_quantumSkewHowe_bimodule_equiv`), and tensor-product weight-space isomorphism
  (`qExtTensorWeightEquiv`).
* **Theorem 4.4.1 (`th:functorfullyfaithful`)**: `phiTruncFunctor_faithful`,
  `phiTruncFunctor_map_bijective_of_weightSum_eq`, and sharpness counterexample
  `phiTruncFunctor_not_full_of_sum_ne`.
* **Proposition 5.1.2 (`prop:LaddertoU`)**: `ladderQuotEquivDotNBounded`.
* **Proposition 5.2.1**: `psiFunctor`.
* **Proposition 5.2.2**: `psiCompGammaIsoPhi`.
* **Theorem 5.3.1**: `laddering_theorem` and `laddering_theorem_psi`.
* **Lemma 6.1.1 (`le:singlesum`)**: `lusztigT''_eq_single_sum` and `lusztigT''_eq_single_sum_FE`.
* **Lemma 6.1.2 (`le:braid`)**: `isIso_braidGenT`, `braidGenT_braid_rel`, `braidGenT_comm`.
* **Lemma 6.1.3 (`le:natural`)**: `dotBulletBraiding_naturality_left`,
  `dotBulletBraiding_naturality_right`.
* **Theorem 6.1.4**: `dotUqGlBulletBraidedCategory`.
* **Theorem 6.2.1 (`th:braiding`)**: `phiBulletBraided`, `phiBullet_map_dotBulletBraiding`.
* **Lemma 6.2.2 (`le:standardbraid`)**: `fundBraidSum_one_one`.
* **Corollary 6.2.3**: `spiderBraidedCategory`, `gammaFunctorBraided`, and
  `spider_braiding_eq_ladder_sum`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

namespace Papers.arxiv_1210_6437

universe u

/-! ### 1. Main Theorem 3.3.1 (`thm:main`) -/

/-- **Theorem 3.3.1 (`thm:main`)**: for any field $K$ of characteristic $0$, transcendental
$u \in K^\times$, and $n \in \mathbb{N}$, the $K$-linear strong monoidal pivotal functor
$\Gamma_n : \mathcal{S}p(\mathrm{SL}_n) \to \mathcal{R}ep(\mathrm{SL}_n)$ is an equivalence
of categories. -/
theorem main_theorem_equivalence {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (n : ℕ) :
    (gammaFunctor (isGenericQuantumParameter_of_transcendental hq) n).IsEquivalence :=
  gammaFunctor_isEquivalence hq n

/-! ### 2. Unconditional Non-Vacuity Witnesses over $\mathbb{C}(q)$ -/

section NonVacuity

/-- For every $n \ge 1$, the rational function $X^n \in \mathbb{C}(X)$ is transcendental
over $\mathbb{Q}$. -/
private theorem transcendental_ratFunc_X_pow {n : ℕ} (hn : 1 ≤ n) :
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

/-- The transcendental parameter $v = X \in \mathbb{C}(X)^\times$. -/
private def ratFuncXUnit : (RatFunc ℂ)ˣ :=
  Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero

/-- Non-vacuity witness for **Theorem 3.3.1 (`thm:main`)** over $\mathbb{C}(q)$ with $q = X$. -/
example (n : ℕ) :
    let hq : Transcendental ℚ (ratFuncXUnit : RatFunc ℂ) := by
      simpa [ratFuncXUnit] using transcendental_ratFunc_X_pow (n := 1) le_rfl
    Spider (RatFunc ℂ) (ratFuncXUnit : RatFunc ℂ) n ≌
      RepSLn (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n :=
  let hq : Transcendental ℚ (ratFuncXUnit : RatFunc ℂ) := by
    simpa [ratFuncXUnit] using transcendental_ratFunc_X_pow (n := 1) le_rfl
  spiderEquivRepSLn hq n

/-- Non-vacuity witness for **Theorem 6.2.1 (`th:braiding`)** and **Corollary 6.2.3** over
$\mathbb{C}(v)$ with $v = X$ and $u = v^n = X^n$ for any $n \ge 1$. -/
example (n : ℕ) (hn : 1 ≤ n) (k l : ℕ) (hk : k ≤ n) (hl : l ≤ n) :
    let v : (RatFunc ℂ)ˣ := ratFuncXUnit
    let u : (RatFunc ℂ)ˣ := v ^ n
    let hq : Transcendental ℚ (u : RatFunc ℂ) := by
      simpa [u, v, ratFuncXUnit] using transcendental_ratFunc_X_pow hn
    let hv : (v : RatFunc ℂ) ^ n = (u : RatFunc ℂ) := by simp [u]
    letI := spiderBraidedCategory hq hv
    letI := repSLnBraidedCategory hq hv
    Nonempty ((gammaFunctor (isGenericQuantumParameter_of_transcendental hq) n).Braided) ∧
      (β_ (Spider.strandObj (RatFunc ℂ) (u : RatFunc ℂ) n k .up)
          (Spider.strandObj (RatFunc ℂ) (u : RatFunc ℂ) n l .up)).hom =
        ((-1 : RatFunc ℂ) ^ ((k : ℤ) + (k : ℤ) * (l : ℤ)) *
          (u : RatFunc ℂ) ^ (k : ℤ) * (v : RatFunc ℂ) ^ (-((k : ℤ) * (l : ℤ)))) •
          ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
            if h : (b : ℤ) - (a : ℤ) = (k : ℤ) - (l : ℤ) ∧ b ≤ k then
              (-(u : RatFunc ℂ)) ^ (-(b : ℤ)) •
                (Spider.ladderE (RatFunc ℂ) (u : RatFunc ℂ) n k l b ≫
                  Spider.ladderF (RatFunc ℂ) (u : RatFunc ℂ) n (k - b) (l + b) a ≫
                  ((eqToIso (congrArg
                      (fun x ↦ Spider.strandObj (RatFunc ℂ) (u : RatFunc ℂ) n x .up)
                      (show k - b + a = l by omega))).hom ⊗ₘ
                    (eqToIso (congrArg
                      (fun x ↦ Spider.strandObj (RatFunc ℂ) (u : RatFunc ℂ) n x .up)
                      (show l + b - a = k by omega))).hom))
            else 0 := by
  let v : (RatFunc ℂ)ˣ := ratFuncXUnit
  let u : (RatFunc ℂ)ˣ := v ^ n
  let hq : Transcendental ℚ (u : RatFunc ℂ) := by
    simpa [u, v, ratFuncXUnit] using transcendental_ratFunc_X_pow hn
  let hv : (v : RatFunc ℂ) ^ n = (u : RatFunc ℂ) := by simp [u]
  exact ⟨⟨gammaFunctorBraided hq hv⟩, spider_braiding_eq_ladder_sum hq hv hk hl⟩

end NonVacuity

end Papers.arxiv_1210_6437
