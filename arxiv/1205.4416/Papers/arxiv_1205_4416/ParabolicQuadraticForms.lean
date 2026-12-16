/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.DescartesAndApollonian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parabolic Subgroup & Shifted Binary Quadratic Forms in Apollonian Gaskets (Section 3.2)

Formalizes the parabolic binary quadratic form construction of Bourgain–Kontorovich
(`arXiv:1205.4416v2`, Section 3.2): for any integral Descartes quadruple $v_0 = (a, b, c, d)$
($Q(v_0) = 0$), the parabolic subgroup $\mathcal{P} = \langle S_2, S_3, S_4 \rangle \le \mathcal{A}$
stabilizing the first circle $a = v_0(0)$ realizes every primitive value of the shifted binary
quadratic form
$$f_{v_0}(x, y) - a = A x^2 + 2 B x y + C y^2 - a,$$
where $A = a + b$, $B = (a + b + c - d)/2 \in \mathbb{Z}$, $C = a + c$, and $A C - B^2 = a^2$.

Main unconditional results:
- `descartes_two_dvd_sum_sub`: $2 \mid (v_0(0) + v_0(1) + v_0(2) - v_0(3))$ whenever
  `descartesForm v₀ = 0`.
- `parabolicQuad_disc`: $A C - B^2 = a^2$ (matching the exact discriminant hypothesis of
  `LocalAnalysis.lean`).
- `parabolicQuad_mem_gasketCurvatures`: for every coprime pair $(x, y) \in \mathbb{Z}^2$,
  `parabolicQuad v₀ x y - v₀ 0 ∈ gasketCurvatures v₀`.
- `orbit_parabolicQuad_mem_gasketCurvatures`: bilinear ensemble — for every $g \in \mathcal{A}$
  and every coprime $(x, y) \in \mathbb{Z}^2$,
  `parabolicQuad (g *ᵥ v₀) x y - (g *ᵥ v₀) 0 ∈ gasketCurvatures v₀`.
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix

/-- First coefficient $A = a + b$ of the parabolic binary quadratic form at $v = (a, b, c, d)$. -/
@[expose] def parabolicA (v : Fin 4 → ℤ) : ℤ := v 0 + v 1

/-- Middle coefficient $B = (a + b + c - d)/2$ of the parabolic binary quadratic form. -/
@[expose] def parabolicB (v : Fin 4 → ℤ) : ℤ := (v 0 + v 1 + v 2 - v 3) / 2

/-- Third coefficient $C = a + c$ of the parabolic binary quadratic form at $v = (a, b, c, d)$. -/
@[expose] def parabolicC (v : Fin 4 → ℤ) : ℤ := v 0 + v 2

/-- The binary quadratic form $f_v(x, y) = A x^2 + 2 B x y + C y^2$ associated to the
parabolic subgroup $\langle S_2, S_3, S_4 \rangle$ at a Descartes quadruple $v$. -/
@[expose] def parabolicQuad (v : Fin 4 → ℤ) (x y : ℤ) : ℤ :=
  parabolicA v * x ^ 2 + 2 * parabolicB v * x * y + parabolicC v * y ^ 2

/-- For every integral Descartes quadruple `v` (`descartesForm v = 0`),
`v 0 + v 1 + v 2 - v 3` is even, so `2 * parabolicB v = v 0 + v 1 + v 2 - v 3`. -/
theorem two_mul_parabolicB {v : Fin 4 → ℤ} (hv : descartesForm v = 0) :
    2 * parabolicB v = v 0 + v 1 + v 2 - v 3 := by
  have hQ : 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) - (v 0 + v 1 + v 2 + v 3) ^ 2 = 0 := by
    simpa [descartesForm, Fin.sum_univ_four] using hv
  have heven_sq : 2 ∣ (v 0 + v 1 + v 2 + v 3) ^ 2 :=
    ⟨v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2, by linarith⟩
  have heven : 2 ∣ (v 0 + v 1 + v 2 + v 3) := by
    by_contra hodd
    have hmod : (v 0 + v 1 + v 2 + v 3) % 2 = 1 := by omega
    have hsq_mod : ((v 0 + v 1 + v 2 + v 3) ^ 2) % 2 = 1 := by
      rw [sq, Int.mul_emod, hmod]; norm_num
    have hsq_mod0 : ((v 0 + v 1 + v 2 + v 3) ^ 2) % 2 = 0 := Int.emod_eq_zero_of_dvd heven_sq
    omega
  have hdvd : 2 ∣ (v 0 + v 1 + v 2 - v 3) := by
    rcases heven with ⟨k, hk⟩
    exact ⟨k - v 3, by linarith⟩
  dsimp only [parabolicB]
  exact Int.mul_ediv_cancel' hdvd

/-- **Parabolic Quadratic Form Discriminant Identity (Section 3.2)**:
for every integral Descartes quadruple `v`, $A C - B^2 = a^2$. -/
theorem parabolicQuad_disc {v : Fin 4 → ℤ} (hv : descartesForm v = 0) :
    parabolicA v * parabolicC v - parabolicB v ^ 2 = v 0 ^ 2 := by
  have hQ : 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) - (v 0 + v 1 + v 2 + v 3) ^ 2 = 0 := by
    simpa [descartesForm, Fin.sum_univ_four] using hv
  have h2B := two_mul_parabolicB hv
  dsimp only [parabolicA, parabolicC]
  have h4 : 4 * ((v 0 + v 1) * (v 0 + v 2) - parabolicB v ^ 2 - v 0 ^ 2) = 0 := by
    linear_combination -hQ - (2 * parabolicB v + (v 0 + v 1 + v 2 - v 3)) * h2B
  linarith

private lemma parabolicQuad_neg (v : Fin 4 → ℤ) (x y : ℤ) :
    parabolicQuad v (-x) (-y) = parabolicQuad v x y := by
  dsimp only [parabolicQuad]; ring

private lemma parabolicQuad_parallelogram (v : Fin 4 → ℤ) (x₁ y₁ x₂ y₂ : ℤ) :
    parabolicQuad v (x₁ + x₂) (y₁ + y₂) + parabolicQuad v (x₁ - x₂) (y₁ - y₂) =
      2 * parabolicQuad v x₁ y₁ + 2 * parabolicQuad v x₂ y₂ := by
  dsimp only [parabolicQuad]; ring

/-- Predicate asserting that three vectors `u₁, u₂, u₃ ∈ ℤ × ℤ` with `u₁ + u₂ + u₃ = 0`
realize an orbit quadruple `g *ᵥ v` (`g ∈ apollonianMonoid`) with curvatures
`(v 0, f(u₁) - v 0, f(u₂) - v 0, f(u₃) - v 0)`. -/
private def IsRealizedTriple (v : Fin 4 → ℤ) (u₁ u₂ u₃ : ℤ × ℤ) : Prop :=
  u₁.1 + u₂.1 + u₃.1 = 0 ∧ u₁.2 + u₂.2 + u₃.2 = 0 ∧
    ∃ g ∈ apollonianMonoid,
      (g *ᵥ v) 0 = v 0 ∧
      (g *ᵥ v) 1 = parabolicQuad v u₁.1 u₁.2 - v 0 ∧
      (g *ᵥ v) 2 = parabolicQuad v u₂.1 u₂.2 - v 0 ∧
      (g *ᵥ v) 3 = parabolicQuad v u₃.1 u₃.2 - v 0

private lemma isRealizedTriple_init {v : Fin 4 → ℤ} (hv : descartesForm v = 0) :
    IsRealizedTriple v (1, 0) (0, -1) (-1, 1) := by
  have h2B := two_mul_parabolicB hv
  refine ⟨by norm_num, by norm_num, 1, apollonianMonoid.one_mem, ?_, ?_, ?_, ?_⟩
  · simp
  · simp [parabolicQuad, parabolicA]
  · simp [parabolicQuad, parabolicC]
  · simp only [Matrix.one_mulVec, parabolicQuad, parabolicA, parabolicC]
    linear_combination h2B

private lemma isRealizedTriple_S2 {v : Fin 4 → ℤ} {u₁ u₂ u₃ : ℤ × ℤ}
    (h : IsRealizedTriple v u₁ u₂ u₃) :
    IsRealizedTriple v (u₂.1 - u₃.1, u₂.2 - u₃.2) (-u₂.1, -u₂.2) (u₃.1, u₃.2) := by
  rcases h with ⟨hs1, hs2, g, hg, h0, h1, h2, h3⟩
  refine ⟨by ring, by ring, S2 * g,
    apollonianMonoid.mul_mem (Submonoid.subset_closure (by simp)) hg, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mulVec_mulVec]
    have hS : (S2 *ᵥ (g *ᵥ v)) 0 = (g *ᵥ v) 0 := by
      simp [S2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [hS, h0]
  · rw [← Matrix.mulVec_mulVec]
    have hS2 : (S2 *ᵥ (g *ᵥ v)) 1 = 2 * ((g *ᵥ v) 0 + (g *ᵥ v) 2 + (g *ᵥ v) 3) - (g *ᵥ v) 1 := by
      simp [S2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    rw [hS2, h0, h1, h2, h3]
    have hu1 : u₁.1 = -(u₂.1 + u₃.1) ∧ u₁.2 = -(u₂.2 + u₃.2) := ⟨by linarith, by linarith⟩
    rw [hu1.1, hu1.2, parabolicQuad_neg]
    linarith [parabolicQuad_parallelogram v u₂.1 u₂.2 u₃.1 u₃.2]
  · rw [← Matrix.mulVec_mulVec]
    have hS : (S2 *ᵥ (g *ᵥ v)) 2 = (g *ᵥ v) 2 := by
      simp [S2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [hS, h2, parabolicQuad_neg]
  · rw [← Matrix.mulVec_mulVec]
    have hS : (S2 *ᵥ (g *ᵥ v)) 3 = (g *ᵥ v) 3 := by
      simp [S2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [hS, h3]

private lemma isRealizedTriple_S3 {v : Fin 4 → ℤ} {u₁ u₂ u₃ : ℤ × ℤ}
    (h : IsRealizedTriple v u₁ u₂ u₃) :
    IsRealizedTriple v (u₁.1, u₁.2) (u₃.1 - u₁.1, u₃.2 - u₁.2) (-u₃.1, -u₃.2) := by
  rcases h with ⟨hs1, hs2, g, hg, h0, h1, h2, h3⟩
  refine ⟨by ring, by ring, S3 * g,
    apollonianMonoid.mul_mem (Submonoid.subset_closure (by simp)) hg, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mulVec_mulVec]
    have hS : (S3 *ᵥ (g *ᵥ v)) 0 = (g *ᵥ v) 0 := by
      simp [S3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [hS, h0]
  · rw [← Matrix.mulVec_mulVec]
    have hS : (S3 *ᵥ (g *ᵥ v)) 1 = (g *ᵥ v) 1 := by
      simp [S3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [hS, h1]
  · rw [← Matrix.mulVec_mulVec]
    have hS3 : (S3 *ᵥ (g *ᵥ v)) 2 = 2 * ((g *ᵥ v) 0 + (g *ᵥ v) 1 + (g *ᵥ v) 3) - (g *ᵥ v) 2 := by
      simp [S3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    rw [hS3, h0, h1, h2, h3]
    have hu2 : u₂.1 = -(u₃.1 + u₁.1) ∧ u₂.2 = -(u₃.2 + u₁.2) := ⟨by linarith, by linarith⟩
    rw [hu2.1, hu2.2, parabolicQuad_neg]
    linarith [parabolicQuad_parallelogram v u₃.1 u₃.2 u₁.1 u₁.2]
  · rw [← Matrix.mulVec_mulVec]
    have hS : (S3 *ᵥ (g *ᵥ v)) 3 = (g *ᵥ v) 3 := by
      simp [S3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [hS, h3, parabolicQuad_neg]

private lemma isRealizedTriple_S4 {v : Fin 4 → ℤ} {u₁ u₂ u₃ : ℤ × ℤ}
    (h : IsRealizedTriple v u₁ u₂ u₃) :
    IsRealizedTriple v (-u₁.1, -u₁.2) (u₂.1, u₂.2) (u₁.1 - u₂.1, u₁.2 - u₂.2) := by
  rcases h with ⟨hs1, hs2, g, hg, h0, h1, h2, h3⟩
  refine ⟨by ring, by ring, S4 * g,
    apollonianMonoid.mul_mem (Submonoid.subset_closure (by simp)) hg, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mulVec_mulVec]
    have hS : (S4 *ᵥ (g *ᵥ v)) 0 = (g *ᵥ v) 0 := by
      simp [S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [hS, h0]
  · rw [← Matrix.mulVec_mulVec]
    have hS : (S4 *ᵥ (g *ᵥ v)) 1 = (g *ᵥ v) 1 := by
      simp [S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [hS, h1, parabolicQuad_neg]
  · rw [← Matrix.mulVec_mulVec]
    have hS : (S4 *ᵥ (g *ᵥ v)) 2 = (g *ᵥ v) 2 := by
      simp [S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [hS, h2]
  · rw [← Matrix.mulVec_mulVec]
    have hS4 : (S4 *ᵥ (g *ᵥ v)) 3 = 2 * ((g *ᵥ v) 0 + (g *ᵥ v) 1 + (g *ᵥ v) 2) - (g *ᵥ v) 3 := by
      simp [S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    rw [hS4, h0, h1, h2, h3]
    have hu3 : u₃.1 = -(u₁.1 + u₂.1) ∧ u₃.2 = -(u₁.2 + u₂.2) := ⟨by linarith, by linarith⟩
    rw [hu3.1, hu3.2, parabolicQuad_neg]
    linarith [parabolicQuad_parallelogram v u₁.1 u₁.2 u₂.1 u₂.2]

/-- `(u, w)` is realized if some realized triple contains `±u` and `±w` in two distinct slots. -/
private def PairInTriple (v : Fin 4 → ℤ) (u w : ℤ × ℤ) : Prop :=
  ∃ u₁ u₂ u₃ : ℤ × ℤ, IsRealizedTriple v u₁ u₂ u₃ ∧
    ( ( (u₁ = u ∨ u₁ = (-u.1, -u.2)) ∧ (u₂ = w ∨ u₂ = (-w.1, -w.2)) ) ∨
      ( (u₁ = u ∨ u₁ = (-u.1, -u.2)) ∧ (u₃ = w ∨ u₃ = (-w.1, -w.2)) ) ∨
      ( (u₂ = u ∨ u₂ = (-u.1, -u.2)) ∧ (u₁ = w ∨ u₁ = (-w.1, -w.2)) ) ∨
      ( (u₂ = u ∨ u₂ = (-u.1, -u.2)) ∧ (u₃ = w ∨ u₃ = (-w.1, -w.2)) ) ∨
      ( (u₃ = u ∨ u₃ = (-u.1, -u.2)) ∧ (u₁ = w ∨ u₁ = (-w.1, -w.2)) ) ∨
      ( (u₃ = u ∨ u₃ = (-u.1, -u.2)) ∧ (u₂ = w ∨ u₂ = (-w.1, -w.2)) ) )

private lemma pairInTriple_symm {v : Fin 4 → ℤ} {u w : ℤ × ℤ} (h : PairInTriple v u w) :
    PairInTriple v w u := by
  rcases h with ⟨u₁, u₂, u₃, ht, hcase⟩
  refine ⟨u₁, u₂, u₃, ht, ?_⟩
  rcases hcase with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inr (Or.inr (Or.inl ⟨b, a⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, a⟩))))
  · exact Or.inl ⟨b, a⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, a⟩))))
  · exact Or.inr (Or.inl ⟨b, a⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, a⟩)))

private lemma pairInTriple_neg_left {v : Fin 4 → ℤ} {u w : ℤ × ℤ} (h : PairInTriple v u w) :
    PairInTriple v (-u.1, -u.2) w := by
  have hneg : ∀ x : ℤ × ℤ, (x = u ∨ x = (-u.1, -u.2)) →
      (x = (-u.1, -u.2) ∨ x = (-(-u.1), -(-u.2))) := by
    rintro x (rfl | rfl)
    · right; ext <;> simp
    · left; rfl
  rcases h with ⟨u₁, u₂, u₃, ht, hcase⟩
  refine ⟨u₁, u₂, u₃, ht, ?_⟩
  rcases hcase with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨hneg _ a, b⟩
  · exact Or.inr (Or.inl ⟨hneg _ a, b⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hneg _ a, b⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hneg _ a, b⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hneg _ a, b⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hneg _ a, b⟩))))

/-- From any realized triple containing `±u` and `±w` in two distinct slots, we obtain BOTH
`PairInTriple v u (u.1 + w.1, u.2 + w.2)` and `PairInTriple v u (u.1 - w.1, u.2 - w.2)`. -/
private lemma pairInTriple_add_and_sub {v : Fin 4 → ℤ} {u w : ℤ × ℤ} (h : PairInTriple v u w) :
    PairInTriple v u (u.1 + w.1, u.2 + w.2) ∧ PairInTriple v u (u.1 - w.1, u.2 - w.2) := by
  rcases h with ⟨u₁, u₂, u₃, ht, hcase⟩
  have hs1 : u₁.1 + u₂.1 + u₃.1 = 0 := ht.1
  have hs2 : u₁.2 + u₂.2 + u₃.2 = 0 := ht.2.1
  have hS2 := isRealizedTriple_S2 ht
  have hS3 := isRealizedTriple_S3 ht
  have hS4 := isRealizedTriple_S4 ht
  rcases hcase with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · -- (u₁ = ±u, u₂ = ±w) => u₃ = -(u₁ + u₂), S4 gives (-u₁, u₂, u₁ - u₂)
    rcases a with rfl | rfl <;> rcases b with rfl | rfl
    · constructor
      · refine ⟨u₁, u₂, u₃, ht, Or.inr (Or.inl ⟨Or.inl rfl, Or.inr ?_⟩)⟩
        ext <;> dsimp only <;> linarith
      · refine ⟨(-u₁.1, -u₁.2), u₂, (u₁.1 - u₂.1, u₁.2 - u₂.2), hS4,
          Or.inr (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩)⟩
    · constructor
      · refine ⟨(-u₁.1, -u₁.2), (-w.1, -w.2), (u₁.1 - (-w.1), u₁.2 - (-w.2)), hS4,
          Or.inr (Or.inl ⟨Or.inr rfl, Or.inl (by ext <;> dsimp only <;> ring)⟩)⟩
      · refine ⟨u₁, (-w.1, -w.2), u₃, ht, Or.inr (Or.inl ⟨Or.inl rfl, Or.inr ?_⟩)⟩
        ext <;> dsimp only <;> linarith
    · constructor
      · refine ⟨(-(-u.1), -(-u.2)), u₂, (-u.1 - u₂.1, -u.2 - u₂.2), hS4,
          Or.inr (Or.inl ⟨Or.inl (by ext <;> simp), Or.inr (by ext <;> dsimp only <;> ring)⟩)⟩
      · refine ⟨(-u.1, -u.2), u₂, u₃, ht, Or.inr (Or.inl ⟨Or.inr rfl, Or.inl ?_⟩)⟩
        ext <;> dsimp only <;> linarith
    · constructor
      · refine ⟨(-u.1, -u.2), (-w.1, -w.2), u₃, ht, Or.inr (Or.inl ⟨Or.inr rfl, Or.inl ?_⟩)⟩
        ext <;> dsimp only <;> linarith
      · refine ⟨(-(-u.1), -(-u.2)), (-w.1, -w.2), (-u.1 - (-w.1), -u.2 - (-w.2)), hS4,
          Or.inr (Or.inl ⟨Or.inl (by ext <;> simp), Or.inr (by ext <;> dsimp only <;> ring)⟩)⟩
  · -- (u₁ = ±u, u₃ = ±w) => u₂ = -(u₁ + u₃), S3 gives (u₁, u₃ - u₁, -u₃)
    rcases a with rfl | rfl <;> rcases b with rfl | rfl
    · constructor
      · refine ⟨u₁, u₂, u₃, ht, Or.inl ⟨Or.inl rfl, Or.inr ?_⟩⟩
        ext <;> dsimp only <;> linarith
      · refine ⟨u₁, (u₃.1 - u₁.1, u₃.2 - u₁.2), (-u₃.1, -u₃.2), hS3,
          Or.inl ⟨Or.inl rfl, Or.inr (by ext <;> dsimp only <;> ring)⟩⟩
    · constructor
      · refine ⟨u₁, (-w.1 - u₁.1, -w.2 - u₁.2), (-(-w.1), -(-w.2)), hS3,
          Or.inl ⟨Or.inl rfl, Or.inr (by ext <;> dsimp only <;> ring)⟩⟩
      · refine ⟨u₁, u₂, (-w.1, -w.2), ht, Or.inl ⟨Or.inl rfl, Or.inr ?_⟩⟩
        ext <;> dsimp only <;> linarith
    · constructor
      · refine ⟨(-u.1, -u.2), (u₃.1 - (-u.1), u₃.2 - (-u.2)), (-u₃.1, -u₃.2), hS3,
          Or.inl ⟨Or.inr rfl, Or.inl (by ext <;> dsimp only <;> ring)⟩⟩
      · refine ⟨(-u.1, -u.2), u₂, u₃, ht, Or.inl ⟨Or.inr rfl, Or.inl ?_⟩⟩
        ext <;> dsimp only <;> linarith
    · constructor
      · refine ⟨(-u.1, -u.2), u₂, (-w.1, -w.2), ht, Or.inl ⟨Or.inr rfl, Or.inl ?_⟩⟩
        ext <;> dsimp only <;> linarith
      · refine ⟨(-u.1, -u.2), (-w.1 - (-u.1), -w.2 - (-u.2)), (-(-w.1), -(-w.2)), hS3,
          Or.inl ⟨Or.inr rfl, Or.inl (by ext <;> dsimp only <;> ring)⟩⟩
  · -- (u₂ = ±u, u₁ = ±w) => u₃ = -(u₁ + u₂), S4 gives (-u₁, u₂, u₁ - u₂)
    rcases a with rfl | rfl <;> rcases b with rfl | rfl
    · constructor
      · refine ⟨u₁, u₂, u₃, ht, Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr ?_⟩)))⟩
        ext <;> dsimp only <;> linarith
      · refine ⟨(-u₁.1, -u₁.2), u₂, (u₁.1 - u₂.1, u₁.2 - u₂.2), hS4,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (by ext <;> dsimp only <;> ring)⟩)))⟩
    · constructor
      · refine ⟨(-(-w.1), -(-w.2)), u₂, (-w.1 - u₂.1, -w.2 - u₂.2), hS4,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (by ext <;> dsimp only <;> ring)⟩)))⟩
      · refine ⟨(-w.1, -w.2), u₂, u₃, ht, Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr ?_⟩)))⟩
        ext <;> dsimp only <;> linarith
    · constructor
      · refine ⟨(-u₁.1, -u₁.2), (-u.1, -u.2), (u₁.1 - (-u.1), u₁.2 - (-u.2)), hS4,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl (by ext <;> dsimp only <;> ring)⟩)))⟩
      · refine ⟨u₁, (-u.1, -u.2), u₃, ht, Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl ?_⟩)))⟩
        ext <;> dsimp only <;> linarith
    · constructor
      · refine ⟨(-w.1, -w.2), (-u.1, -u.2), u₃, ht,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl ?_⟩)))⟩
        ext <;> dsimp only <;> linarith
      · refine ⟨(-(-w.1), -(-w.2)), (-u.1, -u.2), (-w.1 - (-u.1), -w.2 - (-u.2)), hS4,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl (by ext <;> dsimp only <;> ring)⟩)))⟩
  · -- (u₂ = ±u, u₃ = ±w) => u₁ = -(u₂ + u₃), S2 gives (u₂ - u₃, -u₂, u₃)
    rcases a with rfl | rfl <;> rcases b with rfl | rfl
    · constructor
      · refine ⟨u₁, u₂, u₃, ht, Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr ?_⟩))⟩
        ext <;> dsimp only <;> linarith
      · refine ⟨(u₂.1 - u₃.1, u₂.2 - u₃.2), (-u₂.1, -u₂.2), u₃, hS2,
          Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩))⟩
    · constructor
      · refine ⟨(u₂.1 - (-w.1), u₂.2 - (-w.2)), (-u₂.1, -u₂.2), (-w.1, -w.2), hS2,
          Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl (by ext <;> dsimp only <;> ring)⟩))⟩
      · refine ⟨u₁, u₂, (-w.1, -w.2), ht, Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr ?_⟩))⟩
        ext <;> dsimp only <;> linarith
    · constructor
      · refine ⟨(-u.1 - u₃.1, -u.2 - u₃.2), (-(-u.1), -(-u.2)), u₃, hS2,
          Or.inr (Or.inr (Or.inl ⟨Or.inl (by ext <;> simp),
            Or.inr (by ext <;> dsimp only <;> ring)⟩))⟩
      · refine ⟨u₁, (-u.1, -u.2), u₃, ht, Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl ?_⟩))⟩
        ext <;> dsimp only <;> linarith
    · constructor
      · refine ⟨u₁, (-u.1, -u.2), (-w.1, -w.2), ht,
          Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl ?_⟩))⟩
        ext <;> dsimp only <;> linarith
      · refine ⟨(-u.1 - (-w.1), -u.2 - (-w.2)), (-(-u.1), -(-u.2)), (-w.1, -w.2), hS2,
          Or.inr (Or.inr (Or.inl ⟨Or.inl (by ext <;> simp),
            Or.inr (by ext <;> dsimp only <;> ring)⟩))⟩
  · -- (u₃ = ±u, u₁ = ±w) => u₂ = -(u₁ + u₃), S3 gives (u₁, u₃ - u₁, -u₃)
    rcases a with rfl | rfl <;> rcases b with rfl | rfl
    · constructor
      · refine ⟨u₁, u₂, u₃, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inr ?_⟩))))⟩
        ext <;> dsimp only <;> linarith
      · refine ⟨u₁, (u₃.1 - u₁.1, u₃.2 - u₁.2), (-u₃.1, -u₃.2), hS3,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩))))⟩
    · constructor
      · refine ⟨(-w.1, -w.2), (u₃.1 - (-w.1), u₃.2 - (-w.2)), (-u₃.1, -u₃.2), hS3,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨Or.inr rfl, Or.inl (by ext <;> dsimp only <;> ring)⟩))))⟩
      · refine ⟨(-w.1, -w.2), u₂, u₃, ht,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inr ?_⟩))))⟩
        ext <;> dsimp only <;> linarith
    · constructor
      · refine ⟨u₁, (-u.1 - u₁.1, -u.2 - u₁.2), (-(-u.1), -(-u.2)), hS3,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨Or.inl (by ext <;> simp), Or.inr (by ext <;> dsimp only <;> ring)⟩))))⟩
      · refine ⟨u₁, u₂, (-u.1, -u.2), ht,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, Or.inl ?_⟩))))⟩
        ext <;> dsimp only <;> linarith
    · constructor
      · refine ⟨(-w.1, -w.2), u₂, (-u.1, -u.2), ht,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, Or.inl ?_⟩))))⟩
        ext <;> dsimp only <;> linarith
      · refine ⟨(-w.1, -w.2), (-u.1 - (-w.1), -u.2 - (-w.2)), (-(-u.1), -(-u.2)), hS3,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨Or.inl (by ext <;> simp), Or.inr (by ext <;> dsimp only <;> ring)⟩))))⟩
  · -- (u₃ = ±u, u₂ = ±w) => u₁ = -(u₂ + u₃), S2 gives (u₂ - u₃, -u₂, u₃)
    rcases a with rfl | rfl <;> rcases b with rfl | rfl
    · constructor
      · refine ⟨u₁, u₂, u₃, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr ?_⟩))))⟩
        ext <;> dsimp only <;> linarith
      · refine ⟨(u₂.1 - u₃.1, u₂.2 - u₃.2), (-u₂.1, -u₂.2), u₃, hS2,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨Or.inl rfl, Or.inr (by ext <;> dsimp only <;> ring)⟩))))⟩
    · constructor
      · refine ⟨(-w.1 - u₃.1, -w.2 - u₃.2), (-(-w.1), -(-w.2)), u₃, hS2,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨Or.inl rfl, Or.inr (by ext <;> dsimp only <;> ring)⟩))))⟩
      · refine ⟨u₁, (-w.1, -w.2), u₃, ht,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr ?_⟩))))⟩
        ext <;> dsimp only <;> linarith
    · constructor
      · refine ⟨(u₂.1 - (-u.1), u₂.2 - (-u.2)), (-u₂.1, -u₂.2), (-u.1, -u.2), hS2,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨Or.inr rfl, Or.inl (by ext <;> dsimp only <;> ring)⟩))))⟩
      · refine ⟨u₁, u₂, (-u.1, -u.2), ht,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl ?_⟩))))⟩
        ext <;> dsimp only <;> linarith
    · constructor
      · refine ⟨u₁, (-w.1, -w.2), (-u.1, -u.2), ht,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl ?_⟩))))⟩
        ext <;> dsimp only <;> linarith
      · refine ⟨(-w.1 - (-u.1), -w.2 - (-u.2)), (-(-w.1), -(-w.2)), (-u.1, -u.2), hS2,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨Or.inr rfl, Or.inl (by ext <;> dsimp only <;> ring)⟩))))⟩

/-- Stern–Brocot induction in the first quadrant: every nonnegative unimodular pair
`(a, b), (c, d)` (`a, b, c, d ≥ 0`, `|a*d - b*c| = 1`) satisfies `PairInTriple v (a, b) (c, d)`. -/
private lemma pairInTriple_nonneg_unimodular {v : Fin 4 → ℤ}
    (hinit : PairInTriple v (1, 0) (0, 1)) :
    ∀ (N : ℕ) (a b c d : ℕ), a + b + c + d = N →
      ((a : ℤ) * d - b * c = 1 ∨ (b : ℤ) * c - a * d = 1) →
      PairInTriple v (a, b) (c, d) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro a b c d hN hdet
    by_cases hbase : (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 0)
    · rcases hbase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact hinit
      · exact pairInTriple_symm hinit
    · have hcmp : (c ≤ a ∧ d ≤ b ∧ 0 < c + d) ∨ (a ≤ c ∧ b ≤ d ∧ 0 < a + b) := by
        by_cases hac : c ≤ a
        · by_cases hbd : d ≤ b
          · left
            refine ⟨hac, hbd, ?_⟩
            by_contra h0
            have hc0 : c = 0 := by omega
            have hd0 : d = 0 := by omega
            subst hc0; subst hd0; simp at hdet
          · -- c ≤ a and b < d => a*d ≥ (c+1)*(b+1) if c < a, or a = c
            have hlt : b < d := by omega
            by_cases heq : c = a
            · right; refine ⟨by omega, by omega, ?_⟩
              by_contra h0
              have ha0 : a = 0 := by omega
              have hb0 : b = 0 := by omega
              subst ha0; subst hb0; simp at hdet
            · have ha_gt : c + 1 ≤ a := by omega
              have hd_gt : b + 1 ≤ d := by omega
              have hprod : (c + 1) * (b + 1) ≤ a * d := Nat.mul_le_mul ha_gt hd_gt
              have hcb : (b : ℤ) * c + b + c + 1 ≤ (a : ℤ) * d := by
                have : ((c + 1) * (b + 1) : ℤ) ≤ (a * d : ℤ) := by exact_mod_cast hprod
                linarith
              have hbc0 : b = 0 ∧ c = 0 := by omega
              have had1 : a * d = 1 := by
                rcases hbc0 with ⟨rfl, rfl⟩
                simp at hdet; omega
              have ha1 : a = 1 := Nat.eq_one_of_mul_eq_one_right had1
              have hd1 : d = 1 := Nat.eq_one_of_mul_eq_one_left had1
              exact (hbase (Or.inl ⟨ha1, hbc0.1, hbc0.2, hd1⟩)).elim
        · have hlt : a < c := by omega
          by_cases hbd : b ≤ d
          · right
            refine ⟨by omega, hbd, ?_⟩
            by_contra h0
            have ha0 : a = 0 := by omega
            have hb0 : b = 0 := by omega
            subst ha0; subst hb0; simp at hdet
          · have hc_gt : a + 1 ≤ c := by omega
            have hb_gt : d + 1 ≤ b := by omega
            have hprod : (a + 1) * (d + 1) ≤ c * b := Nat.mul_le_mul hc_gt hb_gt
            have had : (a : ℤ) * d + a + d + 1 ≤ (b : ℤ) * c := by
              have : ((a + 1) * (d + 1) : ℤ) ≤ (c * b : ℤ) := by exact_mod_cast hprod
              linarith
            have had0 : a = 0 ∧ d = 0 := by omega
            have hbc1 : b * c = 1 := by
              rcases had0 with ⟨rfl, rfl⟩
              simp at hdet; omega
            have hb1 : b = 1 := Nat.eq_one_of_mul_eq_one_right hbc1
            have hc1 : c = 1 := Nat.eq_one_of_mul_eq_one_left hbc1
            exact (hbase (Or.inr ⟨had0.1, hb1, hc1, had0.2⟩)).elim
      rcases hcmp with ⟨hac, hbd, hcd_pos⟩ | ⟨hac, hbd, hab_pos⟩
      · have hprev := ih ((a - c) + (b - d) + c + d) (by omega) (a - c) (b - d) c d rfl (by
          zify [hac, hbd]
          rcases hdet with h | h
          · left; linarith
          · right; linarith)
        have hstep := (pairInTriple_add_and_sub (pairInTriple_symm hprev)).1
        have hpair : ((c : ℤ) + ((a - c : ℕ) : ℤ), (d : ℤ) + ((b - d : ℕ) : ℤ)) =
            ((a : ℤ), (b : ℤ)) := by
          zify [hac, hbd]; ext <;> dsimp only <;> ring
        rw [hpair] at hstep
        exact pairInTriple_symm hstep
      · have hprev := ih (a + b + (c - a) + (d - b)) (by omega) a b (c - a) (d - b) rfl (by
          zify [hac, hbd]
          rcases hdet with h | h
          · left; linarith
          · right; linarith)
        have hstep := (pairInTriple_add_and_sub hprev).1
        have hpair : ((a : ℤ) + ((c - a : ℕ) : ℤ), (b : ℤ) + ((d - b : ℕ) : ℤ)) =
            ((c : ℤ), (d : ℤ)) := by
          zify [hac, hbd]; ext <;> dsimp only <;> ring
        rw [hpair] at hstep
        exact hstep

/-- Mirror Stern–Brocot induction in the fourth quadrant
(`(a, -b), (c, -d)` with `a, b, c, d ≥ 0`). -/
private lemma pairInTriple_fourth_quad {v : Fin 4 → ℤ} (hinit : PairInTriple v (1, 0) (0, -1)) :
    ∀ (N : ℕ) (a b c d : ℕ), a + b + c + d = N →
      ((a : ℤ) * d - b * c = 1 ∨ (b : ℤ) * c - a * d = 1) →
      PairInTriple v (a, -(b : ℤ)) (c, -(d : ℤ)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro a b c d hN hdet
    by_cases hbase : (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 0)
    · rcases hbase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · simpa using hinit
      · simpa using pairInTriple_symm hinit
    · have hcmp : (c ≤ a ∧ d ≤ b ∧ 0 < c + d) ∨ (a ≤ c ∧ b ≤ d ∧ 0 < a + b) := by
        by_cases hac : c ≤ a
        · by_cases hbd : d ≤ b
          · left
            refine ⟨hac, hbd, ?_⟩
            by_contra h0
            have hc0 : c = 0 := by omega
            have hd0 : d = 0 := by omega
            subst hc0; subst hd0; simp at hdet
          · by_cases heq : c = a
            · right; refine ⟨by omega, by omega, ?_⟩
              by_contra h0
              have ha0 : a = 0 := by omega
              have hb0 : b = 0 := by omega
              subst ha0; subst hb0; simp at hdet
            · have hprod : (c + 1) * (b + 1) ≤ a * d := Nat.mul_le_mul (by omega) (by omega)
              have hcb : (b : ℤ) * c + b + c + 1 ≤ (a : ℤ) * d := by
                have : ((c + 1) * (b + 1) : ℤ) ≤ (a * d : ℤ) := by exact_mod_cast hprod
                linarith
              have hbc0 : b = 0 ∧ c = 0 := by omega
              have had1 : a * d = 1 := by rcases hbc0 with ⟨rfl, rfl⟩; simp at hdet; omega
              exact (hbase (Or.inl ⟨Nat.eq_one_of_mul_eq_one_right had1, hbc0.1, hbc0.2,
                Nat.eq_one_of_mul_eq_one_left had1⟩)).elim
        · by_cases hbd : b ≤ d
          · right
            refine ⟨by omega, hbd, ?_⟩
            by_contra h0
            have ha0 : a = 0 := by omega
            have hb0 : b = 0 := by omega
            subst ha0; subst hb0; simp at hdet
          · have hprod : (a + 1) * (d + 1) ≤ c * b := Nat.mul_le_mul (by omega) (by omega)
            have had : (a : ℤ) * d + a + d + 1 ≤ (b : ℤ) * c := by
              have : ((a + 1) * (d + 1) : ℤ) ≤ (c * b : ℤ) := by exact_mod_cast hprod
              linarith
            have had0 : a = 0 ∧ d = 0 := by omega
            have hbc1 : b * c = 1 := by rcases had0 with ⟨rfl, rfl⟩; simp at hdet; omega
            exact (hbase (Or.inr ⟨had0.1, Nat.eq_one_of_mul_eq_one_right hbc1,
              Nat.eq_one_of_mul_eq_one_left hbc1, had0.2⟩)).elim
      rcases hcmp with ⟨hac, hbd, hcd_pos⟩ | ⟨hac, hbd, hab_pos⟩
      · have hprev := ih ((a - c) + (b - d) + c + d) (by omega) (a - c) (b - d) c d rfl (by
          zify [hac, hbd]
          rcases hdet with h | h
          · left; linarith
          · right; linarith)
        have hstep := (pairInTriple_add_and_sub (pairInTriple_symm hprev)).1
        have hpair : ((c : ℤ) + ((a - c : ℕ) : ℤ), -(d : ℤ) + -((b - d : ℕ) : ℤ)) =
            ((a : ℤ), -(b : ℤ)) := by
          zify [hac, hbd]; ext <;> dsimp only <;> ring
        rw [hpair] at hstep
        exact pairInTriple_symm hstep
      · have hprev := ih (a + b + (c - a) + (d - b)) (by omega) a b (c - a) (d - b) rfl (by
          zify [hac, hbd]
          rcases hdet with h | h
          · left; linarith
          · right; linarith)
        have hstep := (pairInTriple_add_and_sub hprev).1
        have hpair : ((a : ℤ) + ((c - a : ℕ) : ℤ), -(b : ℤ) + -((d - b : ℕ) : ℤ)) =
            ((c : ℤ), -(d : ℤ)) := by
          zify [hac, hbd]; ext <;> dsimp only <;> ring
        rw [hpair] at hstep
        exact hstep

/-- Every coprime pair of nonnegative naturals `(a, b)` extends to a nonnegative unimodular pair. -/
private lemma exists_nonneg_unimodular (a b : ℕ) (hcop : Nat.Coprime a b) :
    ∃ c d : ℕ, (a : ℤ) * d - b * c = 1 ∨ (b : ℤ) * c - a * d = 1 := by
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by simpa using hcop
    subst hb1; exact ⟨1, 0, Or.inr (by norm_num)⟩
  · by_cases hb0 : b = 0
    · subst hb0
      have ha1 : a = 1 := by simpa using hcop
      subst ha1; exact ⟨0, 1, Or.inl (by norm_num)⟩
    · by_cases hb1 : b = 1
      · subst hb1; exact ⟨1, 0, Or.inr (by norm_num)⟩
      · have hbez : (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = 1 := by
          have := Nat.gcd_eq_gcd_ab a b
          rw [hcop.gcd_eq_one] at this
          push_cast at this
          linarith
        let dZ : ℤ := Nat.gcdA a b % (b : ℤ)
        have hdZ_nn : 0 ≤ dZ := Int.emod_nonneg _ (by omega)
        have hdZ_lt : dZ < (b : ℤ) := Int.emod_lt_of_pos _ (by omega)
        have hmod : (a : ℤ) * dZ ≡ 1 [ZMOD (b : ℤ)] := by
          have h1 : dZ ≡ Nat.gcdA a b [ZMOD (b : ℤ)] := Int.mod_modEq _ _
          have h2 : (a : ℤ) * dZ ≡ (a : ℤ) * Nat.gcdA a b [ZMOD (b : ℤ)] := h1.mul_left _
          have h3 : (a : ℤ) * Nat.gcdA a b ≡ 1 [ZMOD (b : ℤ)] := by
            rw [Int.modEq_iff_dvd]
            exact ⟨Nat.gcdB a b, by linarith⟩
          exact h2.trans h3
        have hdZ_pos : 1 ≤ dZ := by
          by_contra h0
          have hd0 : dZ = 0 := by omega
          rw [hd0, mul_zero] at hmod
          have hdvd : (b : ℤ) ∣ (1 : ℤ) := by
            have := Int.modEq_iff_dvd.mp hmod
            simpa using this
          have hle : b ≤ 1 := Int.ofNat_le.mp (Int.le_of_dvd (by norm_num) hdvd)
          omega
        have hdvd_b : (b : ℤ) ∣ ((a : ℤ) * dZ - 1) := Int.modEq_iff_dvd.mp hmod.symm
        let cZ : ℤ := ((a : ℤ) * dZ - 1) / (b : ℤ)
        have hcZ_eq : (b : ℤ) * cZ = (a : ℤ) * dZ - 1 := Int.mul_ediv_cancel' hdvd_b
        have hcZ_nn : 0 ≤ cZ := by
          have ha_pos : (1 : ℤ) ≤ (a : ℤ) := by omega
          have : 0 ≤ (a : ℤ) * dZ - 1 := by nlinarith
          exact Int.ediv_nonneg this (by omega)
        refine ⟨cZ.toNat, dZ.toNat, Or.inl ?_⟩
        rw [Int.toNat_of_nonneg hcZ_nn, Int.toNat_of_nonneg hdZ_nn]
        linarith

/-- Every coprime pair `(x, y) ∈ ℤ × ℤ` appears in a realized pair `PairInTriple v (x, y) w`. -/
private lemma exists_pairInTriple_of_coprime {v : Fin 4 → ℤ} (hv : descartesForm v = 0) :
    ∀ (x y : ℤ), IsCoprime x y → ∃ w : ℤ × ℤ, PairInTriple v (x, y) w := by
  have hinit1 : PairInTriple v (1, 0) (0, 1) :=
    ⟨(1, 0), (0, -1), (-1, 1), isRealizedTriple_init hv, Or.inl ⟨Or.inl rfl, Or.inr rfl⟩⟩
  have hinit4 : PairInTriple v (1, 0) (0, -1) :=
    ⟨(1, 0), (0, -1), (-1, 1), isRealizedTriple_init hv, Or.inl ⟨Or.inl rfl, Or.inl rfl⟩⟩
  intro x y hcop
  have hnat : Nat.Coprime x.natAbs y.natAbs := Int.isCoprime_iff_gcd_eq_one.mp hcop
  obtain ⟨c, d, hdet⟩ := exists_nonneg_unimodular x.natAbs y.natAbs hnat
  by_cases hx : 0 ≤ x
  · have hx_eq : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg hx
    by_cases hy : 0 ≤ y
    · have hy_eq : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg hy
      have h := pairInTriple_nonneg_unimodular hinit1 _ x.natAbs y.natAbs c d rfl hdet
      rw [hx_eq, hy_eq] at h
      exact ⟨(c, d), h⟩
    · have hy_eq : -(y.natAbs : ℤ) = y := by
        have := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hy); linarith
      have h := pairInTriple_fourth_quad hinit4 _ x.natAbs y.natAbs c d rfl hdet
      rw [hx_eq, hy_eq] at h
      exact ⟨(c, -(d : ℤ)), h⟩
  · have hx_eq : (x.natAbs : ℤ) = -x := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hx)
    by_cases hy : 0 ≤ y
    · have hy_eq : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg hy
      have h := pairInTriple_fourth_quad hinit4 _ x.natAbs y.natAbs c d rfl hdet
      have hneg := pairInTriple_neg_left h
      have hpair : (-(x.natAbs : ℤ), -(-(y.natAbs : ℤ))) = (x, y) := by
        rw [hx_eq, hy_eq]; ext <;> simp
      rw [hpair] at hneg
      exact ⟨(c, -(d : ℤ)), hneg⟩
    · have hy_eq : (y.natAbs : ℤ) = -y := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hy)
      have h := pairInTriple_nonneg_unimodular hinit1 _ x.natAbs y.natAbs c d rfl hdet
      have hneg := pairInTriple_neg_left h
      have hpair : (-(x.natAbs : ℤ), -(y.natAbs : ℤ)) = (x, y) := by
        rw [hx_eq, hy_eq]; ext <;> simp
      rw [hpair] at hneg
      exact ⟨(c, d), hneg⟩

/-- **Unconditional Parabolic Quadratic Form Membership (Section 3.2)**:
for every integral Descartes quadruple `v` and every coprime pair `(x, y) ∈ ℤ × ℤ`,
`parabolicQuad v x y - v 0 ∈ gasketCurvatures v`. -/
theorem parabolicQuad_mem_gasketCurvatures {v : Fin 4 → ℤ} (hv : descartesForm v = 0)
    (x y : ℤ) (hcop : IsCoprime x y) :
    parabolicQuad v x y - v 0 ∈ gasketCurvatures v := by
  obtain ⟨w, ⟨u₁, u₂, u₃, ⟨_, _, g, hg, _, h1, h2, h3⟩, hcase⟩⟩ :=
    exists_pairInTriple_of_coprime hv x y hcop
  have hmem_of : ∀ (u : ℤ × ℤ) (i : Fin 4),
      (g *ᵥ v) i = parabolicQuad v u.1 u.2 - v 0 →
      (u = (x, y) ∨ u = (-x, -y)) →
      parabolicQuad v x y - v 0 ∈ gasketCurvatures v := by
    intro u i hi hu
    refine ⟨g, hg, i, ?_⟩
    rcases hu with rfl | rfl
    · exact hi
    · rw [hi, parabolicQuad_neg]
  rcases hcase with ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩
  · exact hmem_of u₁ 1 h1 a
  · exact hmem_of u₁ 1 h1 a
  · exact hmem_of u₂ 2 h2 a
  · exact hmem_of u₂ 2 h2 a
  · exact hmem_of u₃ 3 h3 a
  · exact hmem_of u₃ 3 h3 a

private lemma apollonianMonoid_preserves_descartes {g : Matrix (Fin 4) (Fin 4) ℤ}
    (hg : g ∈ apollonianMonoid) : ∀ v : Fin 4 → ℤ, descartesForm (g *ᵥ v) = descartesForm v := by
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    intro v
    rcases hx with rfl | rfl | rfl | rfl
    · exact S1_preserves_descartesForm v
    · exact S2_preserves_descartesForm v
    · exact S3_preserves_descartesForm v
    · exact S4_preserves_descartesForm v
  | one => intro v; simp
  | mul x y _ _ ihx ihy =>
    intro v
    rw [← Matrix.mulVec_mulVec, ihx, ihy]

/-- **Bilinear Ensemble Membership (Section 3.2)**:
for every integral Descartes quadruple `v₀`, every orbit element `g ∈ apollonianMonoid`,
and every coprime pair `(x, y) ∈ ℤ × ℤ`, the shifted binary quadratic form value
`parabolicQuad (g *ᵥ v₀) x y - (g *ᵥ v₀) 0` belongs to `gasketCurvatures v₀`. -/
theorem orbit_parabolicQuad_mem_gasketCurvatures {v₀ : Fin 4 → ℤ} (hv₀ : descartesForm v₀ = 0)
    {g : Matrix (Fin 4) (Fin 4) ℤ} (hg : g ∈ apollonianMonoid)
    (x y : ℤ) (hcop : IsCoprime x y) :
    parabolicQuad (g *ᵥ v₀) x y - (g *ᵥ v₀) 0 ∈ gasketCurvatures v₀ := by
  have hgv₀ : descartesForm (g *ᵥ v₀) = 0 := by
    rw [apollonianMonoid_preserves_descartes hg v₀, hv₀]
  obtain ⟨h, hh, i, hi⟩ := parabolicQuad_mem_gasketCurvatures hgv₀ x y hcop
  refine ⟨h * g, apollonianMonoid.mul_mem hh hg, i, ?_⟩
  rw [← Matrix.mulVec_mulVec, hi]

end Papers.arxiv_1205_4416
