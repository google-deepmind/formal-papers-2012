module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mostafa Hassanlou, Hamid Vaezi, "Weighted composition operators on weak vector-valued weighted
Bergman spaces and Hardy spaces", arXiv:1211.6399 (v1, 2012-11-27), https://arxiv.org/abs/1211.6399.
Original paper copyright (c) 2012 Mostafa Hassanlou and Hamid Vaezi, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 at
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.BanachLocalTheory.ComplexDvoretzky
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Complex Dvoretzky Embeddings for $\ell_n^2$

This module establishes the unit-norm normalized form of Dvoretzky's theorem for complex
infinite-dimensional normed spaces, along with its dual square-summability consequence and a
concrete witness of infinite dimensionality (`lp (fun _ : ℕ ↦ ℂ) 2`).

## Main declarations

* `Papers.arxiv_1211_6399.exists_almost_euclidean_embedding_norm_le_one`: every
  infinite-dimensional complex normed space `X` admits, for every `ε > 0` and `n : ℕ`, a continuous
  linear map `T : EuclideanSpace ℂ (Fin n) →L[ℂ] X` and an orthonormal basis `e` of
  `EuclideanSpace ℂ (Fin n)` such that for all `a : Fin n → ℂ`,
  `(1 + ε)⁻¹ * √(∑ j, ‖a j‖ ^ 2) ≤ ‖∑ j, a j • T (e j)‖ ≤ √(∑ j, ‖a j‖ ^ 2)`.
* `Papers.arxiv_1211_6399.sum_norm_dual_apply_sq_le_one`: for any such embedding `T` and any
  continuous linear functional `xstar : StrongDual ℂ X` with `‖xstar‖ ≤ 1`, one has
  `∑ j : Fin n, ‖xstar (T (e j))‖ ^ 2 ≤ 1`.
* `Papers.arxiv_1211_6399.not_finiteDimensional_lp_two_complex`: the complex sequence space
  `lp (fun _ : ℕ ↦ ℂ) 2` is not finite-dimensional over `ℂ`.

## Source correspondence

* `\label{g2}`, `\eqref{r3}`:
  `Papers.arxiv_1211_6399.exists_almost_euclidean_embedding_norm_le_one`
  (and its dual consequence `Papers.arxiv_1211_6399.sum_norm_dual_apply_sq_le_one` used in the
  lower-bound estimates).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1211_6399

open Complex

/-- **Normalized complex Dvoretzky embedding.** For every infinite-dimensional complex normed space
`X`, every `ε > 0`, and every `n : ℕ`, there exist a continuous `ℂ`-linear map
`T : EuclideanSpace ℂ (Fin n) →L[ℂ] X` and an orthonormal basis `e` of `EuclideanSpace ℂ (Fin n)`
satisfying
`(1 + ε)⁻¹ * √(∑ j : Fin n, ‖a j‖ ^ 2) ≤ ‖∑ j : Fin n, a j • T (e j)‖ ≤ √(∑ j : Fin n, ‖a j‖ ^ 2)`
for all scalar tuples `a : Fin n → ℂ`. -/
theorem exists_almost_euclidean_embedding_norm_le_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hX : ¬FiniteDimensional ℂ X) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ (T : EuclideanSpace ℂ (Fin n) →L[ℂ] X)
      (e : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))),
      ∀ a : Fin n → ℂ,
        (1 + ε)⁻¹ * √(∑ j : Fin n, ‖a j‖ ^ 2) ≤ ‖∑ j : Fin n, a j • T (e j)‖ ∧
        ‖∑ j : Fin n, a j • T (e j)‖ ≤ √(∑ j : Fin n, ‖a j‖ ^ 2) := by
  set δ : ℝ := ε / (2 + ε)
  have h2ε : 0 < 2 + ε := by linarith
  have h1ε : 0 < 1 + ε := by linarith
  have hδ : 0 < δ := div_pos hε h2ε
  have h1δ : 0 < 1 + δ := by linarith
  obtain ⟨S, hS⟩ := TauCeti.exists_almost_euclidean_embedding_rclike (𝕜 := ℂ) hX n hδ
  refine ⟨(((1 + δ)⁻¹ : ℝ) : ℂ) • S, EuclideanSpace.basisFun (Fin n) ℂ, fun a ↦ ?_⟩
  set x : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 a
  have hsum_eq : ∑ j : Fin n, a j • ((((1 + δ)⁻¹ : ℝ) : ℂ) • S)
      (EuclideanSpace.basisFun (Fin n) ℂ j) = (((1 + δ)⁻¹ : ℝ) : ℂ) • S x := by
    have hx : ∑ j : Fin n, a j • EuclideanSpace.basisFun (Fin n) ℂ j = x := by
      ext i
      simp [x, EuclideanSpace.basisFun_apply, Pi.single_apply]
    rw [← hx, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [FunLike.coe_smul, Pi.smul_apply, map_smul, smul_comm]
  have hnorm_x : ‖x‖ = √(∑ j : Fin n, ‖a j‖ ^ 2) := EuclideanSpace.norm_eq x
  have hnorm_scale : ‖(((1 + δ)⁻¹ : ℝ) : ℂ) • S x‖ = (1 + δ)⁻¹ * ‖S x‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h1δ.le)]
  rw [hsum_eq, hnorm_scale, ← hnorm_x]
  have hSx := hS x
  have hcoeff : (1 + ε)⁻¹ = (1 + δ)⁻¹ * (1 - δ) := by
    dsimp only [δ]
    field_simp [h2ε.ne', h1ε.ne']
    ring
  constructor
  · rw [hcoeff, mul_assoc]
    exact mul_le_mul_of_nonneg_left hSx.1 (inv_nonneg.mpr h1δ.le)
  · calc
      (1 + δ)⁻¹ * ‖S x‖ ≤ (1 + δ)⁻¹ * ((1 + δ) * ‖x‖) :=
        mul_le_mul_of_nonneg_left hSx.2 (inv_nonneg.mpr h1δ.le)
      _ = ‖x‖ := by rw [← mul_assoc, inv_mul_cancel₀ h1δ.ne', one_mul]

/-- **Dual square-summability bound for contractive Euclidean embeddings.** If
`T : EuclideanSpace ℂ (Fin n) →L[ℂ] X` and an orthonormal basis `e` of `EuclideanSpace ℂ (Fin n)`
satisfy `‖∑ j, a j • T (e j)‖ ≤ √(∑ j, ‖a j‖ ^ 2)` for all `a : Fin n → ℂ`, then every continuous
linear functional `xstar : StrongDual ℂ X` with `‖xstar‖ ≤ 1` satisfies
`∑ j : Fin n, ‖xstar (T (e j))‖ ^ 2 ≤ 1`. -/
theorem sum_norm_dual_apply_sq_le_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {n : ℕ}
    {T : EuclideanSpace ℂ (Fin n) →L[ℂ] X}
    {e : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))}
    (hT : ∀ a : Fin n → ℂ, ‖∑ j : Fin n, a j • T (e j)‖ ≤ √(∑ j : Fin n, ‖a j‖ ^ 2))
    {xstar : StrongDual ℂ X} (hxstar : ‖xstar‖ ≤ 1) :
    ∑ j : Fin n, ‖xstar (T (e j))‖ ^ 2 ≤ 1 := by
  let a : Fin n → ℂ := fun j ↦ star (xstar (T (e j)))
  set S : ℝ := ∑ j : Fin n, ‖xstar (T (e j))‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hsum_norm : ∑ j : Fin n, ‖a j‖ ^ 2 = S := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [a]
  have hval : xstar (∑ j : Fin n, a j • T (e j)) = (S : ℂ) := by
    rw [map_sum]
    push_cast [S]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    simpa [a] using Complex.mul_conj' (xstar (T (e j)))
  have hle_sqrt : S ≤ √S := by
    have hnorm_val : ‖xstar (∑ j : Fin n, a j • T (e j))‖ = S := by
      rw [hval, Complex.norm_real, Real.norm_of_nonneg hS_nn]
    calc
      S = ‖xstar (∑ j : Fin n, a j • T (e j))‖ := hnorm_val.symm
      _ ≤ ‖xstar‖ * ‖∑ j : Fin n, a j • T (e j)‖ := xstar.le_opNorm _
      _ ≤ 1 * √(∑ j : Fin n, ‖a j‖ ^ 2) :=
        mul_le_mul hxstar (hT a) (norm_nonneg _) zero_le_one
      _ = √S := by rw [one_mul, hsum_norm]
  have hsq : S ^ 2 ≤ S := by
    have h1 := mul_self_le_mul_self hS_nn hle_sqrt
    simpa [sq, Real.mul_self_sqrt hS_nn] using h1
  nlinarith

/-- The complex Hilbert sequence space `lp (fun _ : ℕ ↦ ℂ) 2` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_lp_two_complex :
    ¬FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  intro hfin
  let u : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun k ↦ lp.single 2 k (1 : ℂ)
  have hli : LinearIndependent ℂ u := by
    rw [linearIndependent_iff']
    intro s g hg k hk
    have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f k) hg
    simp only [lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_zero, Finset.sum_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, u, lp.single_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, hk, ↓reduceIte] at h0
    exact h0
  have hcard : Cardinal.mk ℕ ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := hli.cardinal_le_rank
  have hlt : Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) < Cardinal.aleph0 :=
    Module.rank_lt_aleph0 ℂ (lp (fun _ : ℕ ↦ ℂ) 2)
  rw [Cardinal.mk_nat] at hcard
  exact not_le_of_gt hlt hcard

end Papers.arxiv_1211_6399

end
