/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ApollonianSingularSeriesEven
public import Papers.arxiv_1205_4416.ParabolicQuadraticForms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6 Parity-Class Spin-Orbit Identity and Local Modular Density

Connects the coprime binary quadratic form `parabolicQuad v x y - v 0` to the three even-parity
Apollonian spin-group coordinate orbits (`i ∈ {1, 2, 3}`):
- `parityCoord x y`: maps coprime `(x, y)` to `1` (odd/even), `2` (even/odd), or `3` (odd/odd),
- `exists_apollonianSOMonoid_of_coprime`: universal (`v`-independent) even-parity matrix
  `h ∈ apollonianSOMonoid` satisfying `parabolicQuad v x y - v 0 = (h *ᵥ v) (parityCoord x y)`
  for every Descartes quadruple `v`, and
- `apollonianLocalDensityFull_parabolic_eq`: averaging
  `ramanujanSum q (f_{γ₀ v₀}(x, y) - a_{γ₀} - n)` over `γ₀ ∈ varjuGammaBar (4 * q)` equals
  `apollonianLocalDensityFull0 v₀ (parityCoord x y) n q`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix

/-! ### 1. Universal Parity-Class Orbit Identity in `apollonianSOMonoid` -/

/-- Parity coordinate `parityCoord x y : Fin 4` of a lattice vector `(x, y) ∈ ℤ × ℤ`:
`(odd, even) ↦ 1`, `(even, odd) ↦ 2`, `(odd, odd) ↦ 3`, `(even, even) ↦ 0`. -/
@[expose] def parityCoord (x y : ℤ) : Fin 4 :=
  if x % 2 ≠ 0 then
    if y % 2 = 0 then 1 else 3
  else
    if y % 2 ≠ 0 then 2 else 0

lemma parityCoord_neg (x y : ℤ) : parityCoord (-x) (-y) = parityCoord x y := by
  unfold parityCoord
  have hx : (-x) % 2 = 0 ↔ x % 2 = 0 := by omega
  have hy : (-y) % 2 = 0 ↔ y % 2 = 0 := by omega
  simp only [ne_eq, hx, hy]

lemma parityCoord_of_coprime_ne_zero {x y : ℤ} (hcop : Int.gcd x y = 1) :
    parityCoord x y = 1 ∨ parityCoord x y = 2 ∨ parityCoord x y = 3 := by
  unfold parityCoord
  by_cases hx : x % 2 = 0
  · by_cases hy : y % 2 = 0
    · exfalso
      have h2x : (2 : ℤ) ∣ x := Int.dvd_of_emod_eq_zero hx
      have h2y : (2 : ℤ) ∣ y := Int.dvd_of_emod_eq_zero hy
      have h2g : 2 ∣ Int.gcd x y :=
        Nat.dvd_gcd (Int.ofNat_dvd_left.mp h2x) (Int.ofNat_dvd_left.mp h2y)
      rw [hcop] at h2g; omega
    · right; left; simp [hx, hy]
  · by_cases hy : y % 2 = 0
    · left; simp [hx, hy]
    · right; right; simp [hx, hy]

private lemma S1_mul_S1 : S1 * S1 = 1 := by decide
private lemma S2_mul_S2 : S2 * S2 = 1 := by decide
private lemma S3_mul_S3 : S3 * S3 = 1 := by decide

private lemma S1_S2_mem_SO : S1 * S2 ∈ apollonianSOMonoid :=
  Submonoid.subset_closure (by simp)

private lemma S2_S1_mem_SO : S2 * S1 ∈ apollonianSOMonoid :=
  Submonoid.subset_closure (by simp)

private lemma S1_S3_mem_SO : S1 * S3 ∈ apollonianSOMonoid := by
  have heq : S1 * S3 = (S1 * S2) * (S2 * S3) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S2 S2 S3, S2_mul_S2, Matrix.one_mul]
  rw [heq]
  exact apollonianSOMonoid.mul_mem (Submonoid.subset_closure (by simp))
    (Submonoid.subset_closure (by simp))

private lemma S3_S1_mem_SO : S3 * S1 ∈ apollonianSOMonoid := by
  have heq : S3 * S1 = (S3 * S2) * (S2 * S1) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S2 S2 S1, S2_mul_S2, Matrix.one_mul]
  rw [heq]
  exact apollonianSOMonoid.mul_mem (Submonoid.subset_closure (by simp))
    (Submonoid.subset_closure (by simp))

private lemma S1_S4_mem_SO : S1 * S4 ∈ apollonianSOMonoid := by
  have heq : S1 * S4 = (S1 * S3) * (S3 * S4) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S3 S3 S4, S3_mul_S3, Matrix.one_mul]
  rw [heq]
  exact apollonianSOMonoid.mul_mem S1_S3_mem_SO (Submonoid.subset_closure (by simp))

private lemma S4_S1_mem_SO : S4 * S1 ∈ apollonianSOMonoid := by
  have heq : S4 * S1 = (S4 * S3) * (S3 * S1) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S3 S3 S1, S3_mul_S3, Matrix.one_mul]
  rw [heq]
  exact apollonianSOMonoid.mul_mem (Submonoid.subset_closure (by simp)) S3_S1_mem_SO

private lemma S1_fix_123 (v : Fin 4 → ℤ) (i : Fin 4) (hi : i = 1 ∨ i = 2 ∨ i = 3) :
    (S1 *ᵥ v) i = v i := by
  rcases hi with rfl | rfl | rfl <;>
    simp [S1, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma so_step_parity {g S : Matrix (Fin 4) (Fin 4) ℤ} {b : Bool}
    (hS1S : S1 * S ∈ apollonianSOMonoid) (hSS1 : S * S1 ∈ apollonianSOMonoid)
    (hb : (if b then S1 * g else g) ∈ apollonianSOMonoid) :
    (if !b then S1 * (S * g) else S * g) ∈ apollonianSOMonoid := by
  cases b
  · simp only [Bool.not_false, ↓reduceIte] at hb ⊢
    rw [← Matrix.mul_assoc]
    exact apollonianSOMonoid.mul_mem hS1S hb
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb ⊢
    have heq : S * g = (S * S1) * (S1 * g) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc S1 S1 g, S1_mul_S1, Matrix.one_mul]
    rw [heq]
    exact apollonianSOMonoid.mul_mem hSS1 hb

private lemma parabolicQuad_neg_loc (v : Fin 4 → ℤ) (x y : ℤ) :
    parabolicQuad v (-x) (-y) = parabolicQuad v x y := by
  dsimp only [parabolicQuad]; ring

private lemma parabolicQuad_para_loc (v : Fin 4 → ℤ) (x₁ y₁ x₂ y₂ : ℤ) :
    parabolicQuad v (x₁ + x₂) (y₁ + y₂) + parabolicQuad v (x₁ - x₂) (y₁ - y₂) =
      2 * parabolicQuad v x₁ y₁ + 2 * parabolicQuad v x₂ y₂ := by
  dsimp only [parabolicQuad]; ring

private def IsUnivTriple (u₁ u₂ u₃ : ℤ × ℤ) : Prop :=
  u₁.1 + u₂.1 + u₃.1 = 0 ∧ u₁.2 + u₂.2 + u₃.2 = 0 ∧
  parityCoord u₁.1 u₁.2 = 1 ∧ parityCoord u₂.1 u₂.2 = 2 ∧ parityCoord u₃.1 u₃.2 = 3 ∧
  ∃ (g : Matrix (Fin 4) (Fin 4) ℤ) (b : Bool),
    (if b then S1 * g else g) ∈ apollonianSOMonoid ∧
    ∀ v : Fin 4 → ℤ, descartesForm v = 0 →
      (g *ᵥ v) 0 = v 0 ∧
      (g *ᵥ v) 1 = parabolicQuad v u₁.1 u₁.2 - v 0 ∧
      (g *ᵥ v) 2 = parabolicQuad v u₂.1 u₂.2 - v 0 ∧
      (g *ᵥ v) 3 = parabolicQuad v u₃.1 u₃.2 - v 0

private lemma isUnivTriple_init : IsUnivTriple (1, 0) (0, -1) (-1, 1) := by
  refine ⟨by norm_num, by norm_num, by decide, by decide, by decide,
    1, false, apollonianSOMonoid.one_mem, fun v hv ↦ ?_⟩
  have h2B := two_mul_parabolicB hv
  refine ⟨by simp, by simp [parabolicQuad, parabolicA], by simp [parabolicQuad, parabolicC], ?_⟩
  simp only [Matrix.one_mulVec, parabolicQuad, parabolicA, parabolicC]
  linear_combination h2B

private lemma parityCoord_eq_of_mod2 {x₁ y₁ x₂ y₂ : ℤ}
    (hx : x₁ % 2 = x₂ % 2) (hy : y₁ % 2 = y₂ % 2) :
    parityCoord x₁ y₁ = parityCoord x₂ y₂ := by
  unfold parityCoord; rw [hx, hy]

private lemma isUnivTriple_S2 {u₁ u₂ u₃ : ℤ × ℤ} (h : IsUnivTriple u₁ u₂ u₃) :
    IsUnivTriple (u₂.1 - u₃.1, u₂.2 - u₃.2) (-u₂.1, -u₂.2) (u₃.1, u₃.2) := by
  rcases h with ⟨hs1, hs2, hp1, hp2, hp3, g, b, hb, hv⟩
  refine ⟨by ring, by ring, ?_, ?_, hp3, S2 * g, !b,
    so_step_parity S1_S2_mem_SO S2_S1_mem_SO hb, fun v hdesc ↦ ?_⟩
  · rw [← hp1]; exact parityCoord_eq_of_mod2 (by omega) (by omega)
  · rw [parityCoord_neg]; exact hp2
  · obtain ⟨h0, h1, h2, h3⟩ := hv v hdesc
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← Matrix.mulVec_mulVec]
      have hS : (S2 *ᵥ (g *ᵥ v)) 0 = (g *ᵥ v) 0 := by
        simp [S2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [hS, h0]
    · rw [← Matrix.mulVec_mulVec]
      have hS2 : (S2 *ᵥ (g *ᵥ v)) 1 =
          2 * ((g *ᵥ v) 0 + (g *ᵥ v) 2 + (g *ᵥ v) 3) - (g *ᵥ v) 1 := by
        simp [S2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
      rw [hS2, h0, h1, h2, h3]
      have hu1 : u₁.1 = -(u₂.1 + u₃.1) ∧ u₁.2 = -(u₂.2 + u₃.2) := ⟨by linarith, by linarith⟩
      rw [hu1.1, hu1.2, parabolicQuad_neg_loc]
      linarith [parabolicQuad_para_loc v u₂.1 u₂.2 u₃.1 u₃.2]
    · rw [← Matrix.mulVec_mulVec]
      have hS : (S2 *ᵥ (g *ᵥ v)) 2 = (g *ᵥ v) 2 := by
        simp [S2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [hS, h2, parabolicQuad_neg_loc]
    · rw [← Matrix.mulVec_mulVec]
      have hS : (S2 *ᵥ (g *ᵥ v)) 3 = (g *ᵥ v) 3 := by
        simp [S2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [hS, h3]

private lemma isUnivTriple_S3 {u₁ u₂ u₃ : ℤ × ℤ} (h : IsUnivTriple u₁ u₂ u₃) :
    IsUnivTriple (-u₁.1, -u₁.2) (u₁.1 - u₃.1, u₁.2 - u₃.2) (u₃.1, u₃.2) := by
  rcases h with ⟨hs1, hs2, hp1, hp2, hp3, g, b, hb, hv⟩
  refine ⟨by ring, by ring, ?_, ?_, hp3, S3 * g, !b,
    so_step_parity S1_S3_mem_SO S3_S1_mem_SO hb, fun v hdesc ↦ ?_⟩
  · rw [parityCoord_neg]; exact hp1
  · rw [← hp2]; exact parityCoord_eq_of_mod2 (by omega) (by omega)
  · obtain ⟨h0, h1, h2, h3⟩ := hv v hdesc
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← Matrix.mulVec_mulVec]
      have hS : (S3 *ᵥ (g *ᵥ v)) 0 = (g *ᵥ v) 0 := by
        simp [S3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [hS, h0]
    · rw [← Matrix.mulVec_mulVec]
      have hS : (S3 *ᵥ (g *ᵥ v)) 1 = (g *ᵥ v) 1 := by
        simp [S3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [hS, h1, parabolicQuad_neg_loc]
    · rw [← Matrix.mulVec_mulVec]
      have hS3 : (S3 *ᵥ (g *ᵥ v)) 2 =
          2 * ((g *ᵥ v) 0 + (g *ᵥ v) 1 + (g *ᵥ v) 3) - (g *ᵥ v) 2 := by
        simp [S3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
      rw [hS3, h0, h1, h2, h3]
      have hu2 : u₂.1 = -(u₁.1 + u₃.1) ∧ u₂.2 = -(u₁.2 + u₃.2) := ⟨by linarith, by linarith⟩
      rw [hu2.1, hu2.2, parabolicQuad_neg_loc]
      linarith [parabolicQuad_para_loc v u₁.1 u₁.2 u₃.1 u₃.2]
    · rw [← Matrix.mulVec_mulVec]
      have hS : (S3 *ᵥ (g *ᵥ v)) 3 = (g *ᵥ v) 3 := by
        simp [S3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [hS, h3]

private lemma isUnivTriple_S4 {u₁ u₂ u₃ : ℤ × ℤ} (h : IsUnivTriple u₁ u₂ u₃) :
    IsUnivTriple (-u₁.1, -u₁.2) (u₂.1, u₂.2) (u₁.1 - u₂.1, u₁.2 - u₂.2) := by
  rcases h with ⟨hs1, hs2, hp1, hp2, hp3, g, b, hb, hv⟩
  refine ⟨by ring, by ring, ?_, hp2, ?_, S4 * g, !b,
    so_step_parity S1_S4_mem_SO S4_S1_mem_SO hb, fun v hdesc ↦ ?_⟩
  · rw [parityCoord_neg]; exact hp1
  · rw [← hp3]; exact parityCoord_eq_of_mod2 (by omega) (by omega)
  · obtain ⟨h0, h1, h2, h3⟩ := hv v hdesc
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← Matrix.mulVec_mulVec]
      have hS : (S4 *ᵥ (g *ᵥ v)) 0 = (g *ᵥ v) 0 := by
        simp [S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [hS, h0]
    · rw [← Matrix.mulVec_mulVec]
      have hS : (S4 *ᵥ (g *ᵥ v)) 1 = (g *ᵥ v) 1 := by
        simp [S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [hS, h1, parabolicQuad_neg_loc]
    · rw [← Matrix.mulVec_mulVec]
      have hS : (S4 *ᵥ (g *ᵥ v)) 2 = (g *ᵥ v) 2 := by
        simp [S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [hS, h2]
    · rw [← Matrix.mulVec_mulVec]
      have hS4 : (S4 *ᵥ (g *ᵥ v)) 3 =
          2 * ((g *ᵥ v) 0 + (g *ᵥ v) 1 + (g *ᵥ v) 2) - (g *ᵥ v) 3 := by
        simp [S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
      rw [hS4, h0, h1, h2, h3]
      have hu3 : u₃.1 = -(u₁.1 + u₂.1) ∧ u₃.2 = -(u₁.2 + u₂.2) := ⟨by linarith, by linarith⟩
      rw [hu3.1, hu3.2, parabolicQuad_neg_loc]
      linarith [parabolicQuad_para_loc v u₁.1 u₁.2 u₂.1 u₂.2]

private def UnivPairInTriple (u w : ℤ × ℤ) : Prop :=
  ∃ u₁ u₂ u₃ : ℤ × ℤ, IsUnivTriple u₁ u₂ u₃ ∧
    ( ( (u₁ = u ∨ u₁ = (-u.1, -u.2)) ∧ (u₂ = w ∨ u₂ = (-w.1, -w.2)) ) ∨
      ( (u₁ = u ∨ u₁ = (-u.1, -u.2)) ∧ (u₃ = w ∨ u₃ = (-w.1, -w.2)) ) ∨
      ( (u₂ = u ∨ u₂ = (-u.1, -u.2)) ∧ (u₁ = w ∨ u₁ = (-w.1, -w.2)) ) ∨
      ( (u₂ = u ∨ u₂ = (-u.1, -u.2)) ∧ (u₃ = w ∨ u₃ = (-w.1, -w.2)) ) ∨
      ( (u₃ = u ∨ u₃ = (-u.1, -u.2)) ∧ (u₁ = w ∨ u₁ = (-w.1, -w.2)) ) ∨
      ( (u₃ = u ∨ u₃ = (-u.1, -u.2)) ∧ (u₂ = w ∨ u₂ = (-w.1, -w.2)) ) )

private lemma univPair_symm {u w : ℤ × ℤ} (h : UnivPairInTriple u w) : UnivPairInTriple w u := by
  rcases h with ⟨u₁, u₂, u₃, ht, hcase⟩
  refine ⟨u₁, u₂, u₃, ht, ?_⟩
  rcases hcase with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inr (Or.inr (Or.inl ⟨b, a⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, a⟩))))
  · exact Or.inl ⟨b, a⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, a⟩))))
  · exact Or.inr (Or.inl ⟨b, a⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, a⟩)))

private lemma univPair_neg_left {u w : ℤ × ℤ} (h : UnivPairInTriple u w) :
    UnivPairInTriple (-u.1, -u.2) w := by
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

private lemma univPair_add_and_sub {u w : ℤ × ℤ} (h : UnivPairInTriple u w) :
    UnivPairInTriple u (u.1 + w.1, u.2 + w.2) ∧ UnivPairInTriple u (u.1 - w.1, u.2 - w.2) := by
  rcases h with ⟨u₁, u₂, u₃, ht, hcase⟩
  have hs1 : u₁.1 + u₂.1 + u₃.1 = 0 := ht.1
  have hs2 : u₁.2 + u₂.2 + u₃.2 = 0 := ht.2.1
  have hS2 := isUnivTriple_S2 ht
  have hS3 := isUnivTriple_S3 ht
  have hS4 := isUnivTriple_S4 ht
  rcases hcase with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · rcases a with ha | ha <;> rcases b with hb | hb <;> subst ha hb
    · exact ⟨⟨_, _, _, ht, Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (by ext <;> dsimp <;> linarith)⟩)⟩,
        ⟨_, _, _, hS4, Or.inr (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩)⟩⟩
    · exact ⟨⟨_, _, _, hS4, Or.inr (Or.inl ⟨Or.inr rfl, Or.inl (by ext <;> dsimp <;> ring)⟩)⟩,
        ⟨_, _, _, ht, Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (by ext <;> dsimp <;> linarith)⟩)⟩⟩
    · exact ⟨⟨_, _, _, hS4, Or.inr (Or.inl ⟨Or.inl (by ext <;> dsimp <;> ring),
          Or.inr (by ext <;> dsimp <;> ring)⟩)⟩,
        ⟨_, _, _, ht, Or.inr (Or.inl ⟨Or.inr rfl, Or.inl (by ext <;> dsimp <;> linarith)⟩)⟩⟩
    · exact ⟨⟨_, _, _, ht, Or.inr (Or.inl ⟨Or.inr rfl, Or.inl (by ext <;> dsimp <;> linarith)⟩)⟩,
        ⟨_, _, _, hS4, Or.inr (Or.inl ⟨Or.inl (by ext <;> dsimp <;> ring),
          Or.inr (by ext <;> dsimp <;> ring)⟩)⟩⟩
  · rcases a with ha | ha <;> rcases b with hb | hb <;> subst ha hb
    · exact ⟨⟨_, _, _, ht, Or.inl ⟨Or.inl rfl, Or.inr (by ext <;> dsimp <;> linarith)⟩⟩,
        ⟨_, _, _, hS3, Or.inl ⟨Or.inr rfl, Or.inl rfl⟩⟩⟩
    · exact ⟨⟨_, _, _, hS3, Or.inl ⟨Or.inr rfl, Or.inl (by ext <;> dsimp <;> ring)⟩⟩,
        ⟨_, _, _, ht, Or.inl ⟨Or.inl rfl, Or.inr (by ext <;> dsimp <;> linarith)⟩⟩⟩
    · exact ⟨⟨_, _, _, hS3, Or.inl ⟨Or.inl (by ext <;> dsimp <;> ring),
          Or.inr (by ext <;> dsimp <;> ring)⟩⟩,
        ⟨_, _, _, ht, Or.inl ⟨Or.inr rfl, Or.inl (by ext <;> dsimp <;> linarith)⟩⟩⟩
    · exact ⟨⟨_, _, _, ht, Or.inl ⟨Or.inr rfl, Or.inl (by ext <;> dsimp <;> linarith)⟩⟩,
        ⟨_, _, _, hS3, Or.inl ⟨Or.inl (by ext <;> dsimp <;> ring),
          Or.inr (by ext <;> dsimp <;> ring)⟩⟩⟩
  · rcases a with ha | ha <;> rcases b with hb | hb <;> subst ha hb
    · exact ⟨⟨_, _, _, ht,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (by ext <;> dsimp <;> linarith)⟩)))⟩,
        ⟨_, _, _, hS4,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (by ext <;> dsimp <;> ring)⟩)))⟩⟩
    · exact ⟨⟨_, _, _, hS4,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (by ext <;> dsimp <;> ring)⟩)))⟩,
        ⟨_, _, _, ht,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (by ext <;> dsimp <;> linarith)⟩)))⟩⟩
    · exact ⟨⟨_, _, _, hS4,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl (by ext <;> dsimp <;> ring)⟩)))⟩,
        ⟨_, _, _, ht,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl (by ext <;> dsimp <;> linarith)⟩)))⟩⟩
    · exact ⟨⟨_, _, _, ht,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl (by ext <;> dsimp <;> linarith)⟩)))⟩,
        ⟨_, _, _, hS4,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl (by ext <;> dsimp <;> ring)⟩)))⟩⟩
  · rcases a with ha | ha <;> rcases b with hb | hb <;> subst ha hb
    · exact ⟨⟨_, _, _, ht,
          Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (by ext <;> dsimp <;> linarith)⟩))⟩,
        ⟨_, _, _, hS2, Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩))⟩⟩
    · exact ⟨⟨_, _, _, hS2,
          Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl (by ext <;> dsimp <;> ring)⟩))⟩,
        ⟨_, _, _, ht,
          Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (by ext <;> dsimp <;> linarith)⟩))⟩⟩
    · exact ⟨⟨_, _, _, hS2,
          Or.inr (Or.inr (Or.inl ⟨Or.inl (by ext <;> dsimp <;> ring),
            Or.inr (by ext <;> dsimp <;> ring)⟩))⟩,
        ⟨_, _, _, ht,
          Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl (by ext <;> dsimp <;> linarith)⟩))⟩⟩
    · exact ⟨⟨_, _, _, ht,
          Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl (by ext <;> dsimp <;> linarith)⟩))⟩,
        ⟨_, _, _, hS2,
          Or.inr (Or.inr (Or.inl ⟨Or.inl (by ext <;> dsimp <;> ring),
            Or.inr (by ext <;> dsimp <;> ring)⟩))⟩⟩
  · rcases a with ha | ha <;> rcases b with hb | hb <;> subst ha hb
    · exact ⟨⟨_, _, _, ht,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl,
            Or.inr (by ext <;> dsimp <;> linarith)⟩))))⟩,
        ⟨_, _, _, hS3,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl,
            Or.inr (by ext <;> dsimp <;> ring)⟩))))⟩⟩
    · exact ⟨⟨_, _, _, hS3,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl,
            Or.inr (by ext <;> dsimp <;> ring)⟩))))⟩,
        ⟨_, _, _, ht,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl,
            Or.inr (by ext <;> dsimp <;> linarith)⟩))))⟩⟩
    · exact ⟨⟨_, _, _, hS3,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl,
            Or.inl (by ext <;> dsimp <;> ring)⟩))))⟩,
        ⟨_, _, _, ht,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl,
            Or.inl (by ext <;> dsimp <;> linarith)⟩))))⟩⟩
    · exact ⟨⟨_, _, _, ht,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl,
            Or.inl (by ext <;> dsimp <;> linarith)⟩))))⟩,
        ⟨_, _, _, hS3,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl,
            Or.inl (by ext <;> dsimp <;> ring)⟩))))⟩⟩
  · rcases a with ha | ha <;> rcases b with hb | hb <;> subst ha hb
    · exact ⟨⟨_, _, _, ht,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl,
            Or.inr (by ext <;> dsimp <;> linarith)⟩))))⟩,
        ⟨_, _, _, hS2,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl,
            Or.inr (by ext <;> dsimp <;> ring)⟩))))⟩⟩
    · exact ⟨⟨_, _, _, hS2,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl,
            Or.inr (by ext <;> dsimp <;> ring)⟩))))⟩,
        ⟨_, _, _, ht,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl,
            Or.inr (by ext <;> dsimp <;> linarith)⟩))))⟩⟩
    · exact ⟨⟨_, _, _, hS2,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl,
            Or.inl (by ext <;> dsimp <;> ring)⟩))))⟩,
        ⟨_, _, _, ht,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl,
            Or.inl (by ext <;> dsimp <;> linarith)⟩))))⟩⟩
    · exact ⟨⟨_, _, _, ht,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl,
            Or.inl (by ext <;> dsimp <;> linarith)⟩))))⟩,
        ⟨_, _, _, hS2,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl,
            Or.inl (by ext <;> dsimp <;> ring)⟩))))⟩⟩

private lemma univPair_nonneg_unimodular (hinit : UnivPairInTriple (1, 0) (0, 1)) :
    ∀ s : ℕ, ∀ a b c d : ℕ, a + b + c + d = s →
      ((a : ℤ) * d - b * c = 1 ∨ (b : ℤ) * c - a * d = 1) →
      UnivPairInTriple ((a : ℤ), (b : ℤ)) ((c : ℤ), (d : ℤ)) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b c d hs hdet
    by_cases ha : a = 0
    · subst ha
      have hbc : b = 1 ∧ c = 1 := by
        have h1 : b * c = 1 := by
          have : (b : ℤ) * (c : ℤ) = 1 := by rcases hdet with h | h <;> simp at h <;> nlinarith
          exact_mod_cast this
        exact ⟨Nat.eq_one_of_mul_eq_one_right h1, Nat.eq_one_of_mul_eq_one_left h1⟩
      rcases hbc with ⟨rfl, rfl⟩
      clear hs hdet
      induction d with
      | zero => exact univPair_symm hinit
      | succ d ihd =>
        have hstep := (univPair_add_and_sub ihd).1
        dsimp only at hstep
        have hp : ((0 : ℤ) + 1, 1 + (d : ℤ)) = (1, ((d + 1 : ℕ) : ℤ)) := by
          ext <;> push_cast; ring
        simpa [hp, add_comm] using hstep
    · by_cases hb : b = 0
      · subst hb
        have had : a = 1 ∧ d = 1 := by
          have h1 : a * d = 1 := by
            have : (a : ℤ) * (d : ℤ) = 1 := by rcases hdet with h | h <;> simp at h <;> nlinarith
            exact_mod_cast this
          exact ⟨Nat.eq_one_of_mul_eq_one_right h1, Nat.eq_one_of_mul_eq_one_left h1⟩
        rcases had with ⟨rfl, rfl⟩
        clear ha hs hdet
        induction c with
        | zero => exact hinit
        | succ c ihc =>
          have hstep := (univPair_add_and_sub ihc).1
          dsimp only at hstep
          have hp : ((1 : ℤ) + (c : ℤ), 0 + 1) = (((c + 1 : ℕ) : ℤ), 1) := by
            ext <;> push_cast; ring
          simpa [hp, add_comm] using hstep
      · by_cases hc : c = 0
        · subst hc
          have had : a = 1 ∧ d = 1 := by
            have h1 : a * d = 1 := by
              have : (a : ℤ) * (d : ℤ) = 1 := by rcases hdet with h | h <;> simp at h <;> nlinarith
              exact_mod_cast this
            exact ⟨Nat.eq_one_of_mul_eq_one_right h1, Nat.eq_one_of_mul_eq_one_left h1⟩
          rcases had with ⟨rfl, rfl⟩
          clear ha hb hs hdet
          induction b with
          | zero => exact hinit
          | succ b ihb =>
            have hstep := univPair_symm (univPair_add_and_sub (univPair_symm ihb)).1
            dsimp only at hstep
            have hp : ((0 : ℤ) + 1, 1 + (b : ℤ)) = (1, ((b + 1 : ℕ) : ℤ)) := by
              ext <;> push_cast; ring
            simpa [hp, add_comm] using hstep
        · by_cases hd : d = 0
          · subst hd
            have hbc : b = 1 ∧ c = 1 := by
              have h1 : b * c = 1 := by
                have : (b : ℤ) * (c : ℤ) = 1 := by
                  rcases hdet with h | h <;> simp at h <;> nlinarith
                exact_mod_cast this
              exact ⟨Nat.eq_one_of_mul_eq_one_right h1, Nat.eq_one_of_mul_eq_one_left h1⟩
            rcases hbc with ⟨rfl, rfl⟩
            clear ha hb hc hs hdet
            induction a with
            | zero => exact univPair_symm hinit
            | succ a iha =>
              have hstep := univPair_symm (univPair_add_and_sub (univPair_symm iha)).1
              dsimp only at hstep
              have hp : ((1 : ℤ) + (a : ℤ), 0 + 1) = (((a + 1 : ℕ) : ℤ), 1) := by
                ext <;> push_cast; ring
              simpa [hp, add_comm] using hstep
          · have hpos : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d :=
              ⟨Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb,
               Nat.pos_of_ne_zero hc, Nat.pos_of_ne_zero hd⟩
            by_cases hca : c ≤ a ∧ d ≤ b
            · have hprev := ih ((a - c) + (b - d) + c + d) (by omega)
                (a - c) (b - d) c d rfl (by
                  zify [hca.1, hca.2]; rcases hdet with h | h <;> [left; right] <;> linarith)
              have hstep := univPair_symm (univPair_add_and_sub (univPair_symm hprev)).1
              dsimp only at hstep
              have hpair : ((c : ℤ) + ((a - c : ℕ) : ℤ), (d : ℤ) + ((b - d : ℕ) : ℤ)) =
                  ((a : ℤ), (b : ℤ)) := by zify [hca.1, hca.2]; ext <;> dsimp only <;> ring
              rw [hpair] at hstep; exact hstep
            · have hac_bd : a ≤ c ∧ b ≤ d := by
                by_contra hnot
                rcases le_total c a with h1 | h1
                · have hdb : b < d := by omega
                  have hca_lt : c < a := by omega
                  have h1' : (b : ℤ) + 1 ≤ (d : ℤ) := by omega
                  have h2' : (c : ℤ) + 1 ≤ (a : ℤ) := by omega
                  have : (a : ℤ) * d - b * c ≥ (b + 1) * (c + 1) - b * c := by nlinarith
                  rcases hdet with h | h <;> linarith
                · have hbd : d < b := by omega
                  have hac_lt : a < c := by omega
                  have h1' : (d : ℤ) + 1 ≤ (b : ℤ) := by omega
                  have h2' : (a : ℤ) + 1 ≤ (c : ℤ) := by omega
                  have : (b : ℤ) * c - a * d ≥ (d + 1) * (a + 1) - a * d := by nlinarith
                  rcases hdet with h | h <;> linarith
              have hprev := ih (a + b + (c - a) + (d - b)) (by omega)
                a b (c - a) (d - b) rfl (by
                  zify [hac_bd.1, hac_bd.2]; rcases hdet with h | h <;> [left; right] <;> linarith)
              have hstep := (univPair_add_and_sub hprev).1
              dsimp only at hstep
              have hpair : ((a : ℤ) + ((c - a : ℕ) : ℤ), (b : ℤ) + ((d - b : ℕ) : ℤ)) =
                  ((c : ℤ), (d : ℤ)) := by zify [hac_bd.1, hac_bd.2]; ext <;> dsimp only <;> ring
              rw [hpair] at hstep; exact hstep

private lemma univPair_fourth_quad (hinit : UnivPairInTriple (1, 0) (0, -1)) :
    ∀ s : ℕ, ∀ a b c d : ℕ, a + b + c + d = s →
      ((a : ℤ) * d - b * c = 1 ∨ (b : ℤ) * c - a * d = 1) →
      UnivPairInTriple ((a : ℤ), -(b : ℤ)) ((c : ℤ), -(d : ℤ)) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b c d hs hdet
    by_cases ha : a = 0
    · subst ha
      have hbc : b = 1 ∧ c = 1 := by
        have h1 : b * c = 1 := by
          have : (b : ℤ) * (c : ℤ) = 1 := by rcases hdet with h | h <;> simp at h <;> nlinarith
          exact_mod_cast this
        exact ⟨Nat.eq_one_of_mul_eq_one_right h1, Nat.eq_one_of_mul_eq_one_left h1⟩
      rcases hbc with ⟨rfl, rfl⟩
      clear hs hdet
      induction d with
      | zero => simpa using univPair_symm hinit
      | succ d ihd =>
        have hstep := (univPair_add_and_sub ihd).1
        dsimp only at hstep
        have hp : ((0 : ℤ) + 1, -(1 : ℤ) + -(d : ℤ)) = (1, -((d + 1 : ℕ) : ℤ)) := by
          ext <;> push_cast; ring
        simpa [hp] using hstep
    · by_cases hb : b = 0
      · subst hb
        have had : a = 1 ∧ d = 1 := by
          have h1 : a * d = 1 := by
            have : (a : ℤ) * (d : ℤ) = 1 := by rcases hdet with h | h <;> simp at h <;> nlinarith
            exact_mod_cast this
          exact ⟨Nat.eq_one_of_mul_eq_one_right h1, Nat.eq_one_of_mul_eq_one_left h1⟩
        rcases had with ⟨rfl, rfl⟩
        clear ha hs hdet
        induction c with
        | zero => simpa using hinit
        | succ c ihc =>
          have hstep := (univPair_add_and_sub ihc).1
          dsimp only at hstep
          have hp : ((1 : ℤ) + (c : ℤ), -(0 : ℤ) + -(1 : ℤ)) = (((c + 1 : ℕ) : ℤ), -(1 : ℤ)) := by
            ext <;> push_cast; ring
          simpa [hp, add_comm] using hstep
      · by_cases hc : c = 0
        · subst hc
          have had : a = 1 ∧ d = 1 := by
            have h1 : a * d = 1 := by
              have : (a : ℤ) * (d : ℤ) = 1 := by rcases hdet with h | h <;> simp at h <;> nlinarith
              exact_mod_cast this
            exact ⟨Nat.eq_one_of_mul_eq_one_right h1, Nat.eq_one_of_mul_eq_one_left h1⟩
          rcases had with ⟨rfl, rfl⟩
          clear ha hb hs hdet
          induction b with
          | zero => simpa using hinit
          | succ b ihb =>
            have hstep := univPair_symm (univPair_add_and_sub (univPair_symm ihb)).1
            dsimp only at hstep
            have hp : ((0 : ℤ) + 1, -(1 : ℤ) + -(b : ℤ)) = (1, -((b + 1 : ℕ) : ℤ)) := by
              ext <;> push_cast; ring
            simpa [hp] using hstep
        · by_cases hd : d = 0
          · subst hd
            have hbc : b = 1 ∧ c = 1 := by
              have h1 : b * c = 1 := by
                have : (b : ℤ) * (c : ℤ) = 1 := by
                  rcases hdet with h | h <;> simp at h <;> nlinarith
                exact_mod_cast this
              exact ⟨Nat.eq_one_of_mul_eq_one_right h1, Nat.eq_one_of_mul_eq_one_left h1⟩
            rcases hbc with ⟨rfl, rfl⟩
            clear ha hb hc hs hdet
            induction a with
            | zero => simpa using univPair_symm hinit
            | succ a iha =>
              have hstep := univPair_symm (univPair_add_and_sub (univPair_symm iha)).1
              dsimp only at hstep
              have hp : ((1 : ℤ) + (a : ℤ), -(0 : ℤ) + -(1 : ℤ)) =
                  (((a + 1 : ℕ) : ℤ), -(1 : ℤ)) := by ext <;> push_cast; ring
              simpa [hp, add_comm] using hstep
          · have hpos : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d :=
              ⟨Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb,
               Nat.pos_of_ne_zero hc, Nat.pos_of_ne_zero hd⟩
            by_cases hca : c ≤ a ∧ d ≤ b
            · have hprev := ih ((a - c) + (b - d) + c + d) (by omega)
                (a - c) (b - d) c d rfl (by
                  zify [hca.1, hca.2]; rcases hdet with h | h <;> [left; right] <;> linarith)
              have hstep := univPair_symm (univPair_add_and_sub (univPair_symm hprev)).1
              dsimp only at hstep
              have hpair : ((c : ℤ) + ((a - c : ℕ) : ℤ), -(d : ℤ) + -((b - d : ℕ) : ℤ)) =
                  ((a : ℤ), -(b : ℤ)) := by zify [hca.1, hca.2]; ext <;> dsimp only <;> ring
              rw [hpair] at hstep; exact hstep
            · have hac_bd : a ≤ c ∧ b ≤ d := by
                by_contra hnot
                rcases le_total c a with h1 | h1
                · have hdb : b < d := by omega
                  have hca_lt : c < a := by omega
                  have h1' : (b : ℤ) + 1 ≤ (d : ℤ) := by omega
                  have h2' : (c : ℤ) + 1 ≤ (a : ℤ) := by omega
                  have : (a : ℤ) * d - b * c ≥ (b + 1) * (c + 1) - b * c := by nlinarith
                  rcases hdet with h | h <;> linarith
                · have hbd : d < b := by omega
                  have hac_lt : a < c := by omega
                  have h1' : (d : ℤ) + 1 ≤ (b : ℤ) := by omega
                  have h2' : (a : ℤ) + 1 ≤ (c : ℤ) := by omega
                  have : (b : ℤ) * c - a * d ≥ (d + 1) * (a + 1) - a * d := by nlinarith
                  rcases hdet with h | h <;> linarith
              have hprev := ih (a + b + (c - a) + (d - b)) (by omega)
                a b (c - a) (d - b) rfl (by
                  zify [hac_bd.1, hac_bd.2]; rcases hdet with h | h <;> [left; right] <;> linarith)
              have hstep := (univPair_add_and_sub hprev).1
              dsimp only at hstep
              have hpair : ((a : ℤ) + ((c - a : ℕ) : ℤ), -(b : ℤ) + -((d - b : ℕ) : ℤ)) =
                  ((c : ℤ), -(d : ℤ)) := by zify [hac_bd.1, hac_bd.2]; ext <;> dsimp only <;> ring
              rw [hpair] at hstep; exact hstep

private lemma exists_nonneg_unimodular_loc (a b : ℕ) (hcop : Nat.Coprime a b) :
    ∃ c d : ℕ, (a : ℤ) * d - b * c = 1 ∨ (b : ℤ) * c - a * d = 1 := by
  by_cases ha0 : a = 0
  · subst ha0; have hb1 : b = 1 := by simpa using hcop
    subst hb1; exact ⟨1, 0, Or.inr (by norm_num)⟩
  · by_cases hb0 : b = 0
    · subst hb0; have ha1 : a = 1 := by simpa using hcop
      subst ha1; exact ⟨0, 1, Or.inl (by norm_num)⟩
    · by_cases hb1 : b = 1
      · subst hb1; exact ⟨1, 0, Or.inr (by norm_num)⟩
      · have hbez : (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = 1 := by
          have := Nat.gcd_eq_gcd_ab a b
          rw [hcop.gcd_eq_one] at this; push_cast at this; linarith
        let dZ : ℤ := Nat.gcdA a b % (b : ℤ)
        have hdZ_nn : 0 ≤ dZ := Int.emod_nonneg _ (by omega)
        have hmod : (a : ℤ) * dZ ≡ 1 [ZMOD (b : ℤ)] := by
          have h1 : dZ ≡ Nat.gcdA a b [ZMOD (b : ℤ)] := Int.mod_modEq _ _
          have h2 : (a : ℤ) * dZ ≡ (a : ℤ) * Nat.gcdA a b [ZMOD (b : ℤ)] := h1.mul_left _
          have h3 : (a : ℤ) * Nat.gcdA a b ≡ 1 [ZMOD (b : ℤ)] := by
            rw [Int.modEq_iff_dvd]; exact ⟨Nat.gcdB a b, by linarith⟩
          exact h2.trans h3
        have hdZ_pos : 1 ≤ dZ := by
          by_contra h0
          have hd0 : dZ = 0 := by omega
          rw [hd0, mul_zero] at hmod
          have hdvd : (b : ℤ) ∣ (1 : ℤ) := by simpa using Int.modEq_iff_dvd.mp hmod
          have hle : b ≤ 1 := Int.ofNat_le.mp (Int.le_of_dvd (by norm_num) hdvd)
          omega
        have hdvd_b : (b : ℤ) ∣ ((a : ℤ) * dZ - 1) := Int.modEq_iff_dvd.mp hmod.symm
        let cZ : ℤ := ((a : ℤ) * dZ - 1) / (b : ℤ)
        have hcZ_eq : (b : ℤ) * cZ = (a : ℤ) * dZ - 1 := Int.mul_ediv_cancel' hdvd_b
        have hcZ_nn : 0 ≤ cZ := by
          have ha_pos : (1 : ℤ) ≤ (a : ℤ) := by omega
          exact Int.ediv_nonneg (by nlinarith) (by omega)
        refine ⟨cZ.toNat, dZ.toNat, Or.inl ?_⟩
        rw [Int.toNat_of_nonneg hcZ_nn, Int.toNat_of_nonneg hdZ_nn]; linarith

/-- **Universal Parity-Class Spin-Orbit Identity**: for every coprime pair `(x, y) ∈ ℤ × ℤ`,
there exists an even-parity Apollonian matrix `h ∈ apollonianSOMonoid` (independent of `v`) such
that for every Descartes quadruple `v` (`descartesForm v = 0`):
$$\mathrm{parabolicQuad}\ v\ x\ y - v\ 0 = (h *ᵥ v)\ (\mathrm{parityCoord}\ x\ y).$$ -/
theorem exists_apollonianSOMonoid_of_coprime (x y : ℤ) (hcop : Int.gcd x y = 1) :
    ∃ h : Matrix (Fin 4) (Fin 4) ℤ, h ∈ apollonianSOMonoid ∧
      ∀ v : Fin 4 → ℤ, descartesForm v = 0 →
        parabolicQuad v x y - v 0 = (h *ᵥ v) (parityCoord x y) := by
  have hinit1 : UnivPairInTriple (1, 0) (0, 1) :=
    ⟨(1, 0), (0, -1), (-1, 1), isUnivTriple_init, Or.inl ⟨Or.inl rfl, Or.inr rfl⟩⟩
  have hinit4 : UnivPairInTriple (1, 0) (0, -1) :=
    ⟨(1, 0), (0, -1), (-1, 1), isUnivTriple_init, Or.inl ⟨Or.inl rfl, Or.inl rfl⟩⟩
  have hpair : ∃ w : ℤ × ℤ, UnivPairInTriple (x, y) w := by
    obtain ⟨c, d, hdet⟩ := exists_nonneg_unimodular_loc x.natAbs y.natAbs hcop
    by_cases hx : 0 ≤ x
    · have hx_eq : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg hx
      by_cases hy : 0 ≤ y
      · have hy_eq : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg hy
        have h := univPair_nonneg_unimodular hinit1 _ x.natAbs y.natAbs c d rfl hdet
        rw [hx_eq, hy_eq] at h; exact ⟨(c, d), h⟩
      · have hy_eq : -(y.natAbs : ℤ) = y := by
          have := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hy); linarith
        have h := univPair_fourth_quad hinit4 _ x.natAbs y.natAbs c d rfl hdet
        rw [hx_eq, hy_eq] at h; exact ⟨(c, -(d : ℤ)), h⟩
    · have hx_eq : (x.natAbs : ℤ) = -x := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hx)
      by_cases hy : 0 ≤ y
      · have hy_eq : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg hy
        have h := univPair_fourth_quad hinit4 _ x.natAbs y.natAbs c d rfl hdet
        have hneg := univPair_neg_left h
        have hp : (-(x.natAbs : ℤ), -(-(y.natAbs : ℤ))) = (x, y) := by
          rw [hx_eq, hy_eq]; ext <;> simp
        rw [hp] at hneg; exact ⟨(c, -(d : ℤ)), hneg⟩
      · have hy_eq : (y.natAbs : ℤ) = -y := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hy)
        have h := univPair_nonneg_unimodular hinit1 _ x.natAbs y.natAbs c d rfl hdet
        have hneg := univPair_neg_left h
        have hp : (-(x.natAbs : ℤ), -(y.natAbs : ℤ)) = (x, y) := by
          rw [hx_eq, hy_eq]; ext <;> simp
        rw [hp] at hneg; exact ⟨(c, d), hneg⟩
  obtain ⟨w, u₁, u₂, u₃, ⟨_, _, hp1, hp2, hp3, g, b, hb, hv⟩, hcase⟩ := hpair
  have hbuild : ∀ (u : ℤ × ℤ) (i : Fin 4),
      (i = 1 ∨ i = 2 ∨ i = 3) →
      parityCoord u.1 u.2 = i →
      (∀ v : Fin 4 → ℤ, descartesForm v = 0 → (g *ᵥ v) i = parabolicQuad v u.1 u.2 - v 0) →
      (u = (x, y) ∨ u = (-x, -y)) →
      ∃ h : Matrix (Fin 4) (Fin 4) ℤ, h ∈ apollonianSOMonoid ∧
        ∀ v : Fin 4 → ℤ, descartesForm v = 0 →
          parabolicQuad v x y - v 0 = (h *ᵥ v) (parityCoord x y) := by
    intro u i hi hpu hgu hu
    have hpxy : parityCoord x y = i := by
      rcases hu with rfl | rfl
      · exact hpu
      · rw [← parityCoord_neg, hpu]
    refine ⟨if b then S1 * g else g, hb, fun v hdesc ↦ ?_⟩
    rw [hpxy]
    have hval : parabolicQuad v x y - v 0 = (g *ᵥ v) i := by
      rcases hu with rfl | rfl
      · exact (hgu v hdesc).symm
      · rw [← parabolicQuad_neg_loc, ← hgu v hdesc]
    rw [hval]
    cases b
    · simp
    · simp only [↓reduceIte, ← Matrix.mulVec_mulVec]
      exact (S1_fix_123 (g *ᵥ v) i hi).symm
  rcases hcase with ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩
  · exact hbuild u₁ 1 (Or.inl rfl) hp1 (fun v hd ↦ (hv v hd).2.1) a
  · exact hbuild u₁ 1 (Or.inl rfl) hp1 (fun v hd ↦ (hv v hd).2.1) a
  · exact hbuild u₂ 2 (Or.inr (Or.inl rfl)) hp2 (fun v hd ↦ (hv v hd).2.2.1) a
  · exact hbuild u₂ 2 (Or.inr (Or.inl rfl)) hp2 (fun v hd ↦ (hv v hd).2.2.1) a
  · exact hbuild u₃ 3 (Or.inr (Or.inr rfl)) hp3 (fun v hd ↦ (hv v hd).2.2.2) a
  · exact hbuild u₃ 3 (Or.inr (Or.inr rfl)) hp3 (fun v hd ↦ (hv v hd).2.2.2) a

/-! ### 2. Group-Invariance Identity for Parabolic Local Modular Density -/

/-- **Parabolic Local Modular Density Identity**: for every Descartes quadruple `v₀`, modulus
`q ≥ 1`, integer `n`, and coprime pair `(x, y) ∈ ℤ × ℤ`, averaging the Ramanujan sum of
`parabolicQuad (apollonianSpinToSO γ *ᵥ v₀) x y - (apollonianSpinToSO γ *ᵥ v₀) 0 - n` over
`varjuGammaBar (4 * q)` equals `apollonianLocalDensityFull0 v₀ (parityCoord x y) n q`. -/
theorem apollonianLocalDensityFull_parabolic_eq {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    {q : ℕ} (hq : 1 ≤ q) [Fintype (varjuGammaBar (4 * q))] (n : ℤ) (x y : ℤ)
    (hcop : Int.gcd x y = 1)
    (rep : varjuGammaBar (4 * q) → apollonianSpinGroup)
    (hrep : ∀ γ : varjuGammaBar (4 * q), apollonianSpinMod (4 * q) (rep γ) = γ) :
    ((1 / (Fintype.card (varjuGammaBar (4 * q)) : ℝ) : ℝ) : ℂ) *
      ∑ γ : varjuGammaBar (4 * q),
        ramanujanSum q
          (parabolicQuad (apollonianSpinToSO (rep γ) *ᵥ v₀) x y -
            (apollonianSpinToSO (rep γ) *ᵥ v₀) 0 - n) =
      apollonianLocalDensityFull0 v₀ (parityCoord x y) n q := by
  have hq0 : q ≠ 0 := by omega
  rw [apollonianLocalDensityFull0_eq v₀ (parityCoord x y) n hq0]
  unfold apollonianLocalDensityFull localModularDensity
  obtain ⟨h, hh_so, hh_eq⟩ := exists_apollonianSOMonoid_of_coprime x y hcop
  obtain ⟨γ_h, hγ_h⟩ := apollonianSpinToSO_surjective_apollonianSOMonoid hh_so
  have : NeZero (4 * q) := ⟨by omega⟩
  set c_h : varjuGammaBar (4 * q) := apollonianSpinMod (4 * q) γ_h
  have hterm : ∀ γ : varjuGammaBar (4 * q),
      ramanujanSum q
        (parabolicQuad (apollonianSpinToSO (rep γ) *ᵥ v₀) x y -
          (apollonianSpinToSO (rep γ) *ᵥ v₀) 0 - n) =
      ramanujanSum q (apollonianSpinPhaseFull v₀ (parityCoord x y) q (c_h * γ) - n) := by
    intro γ
    have hdesc_γ : descartesForm (apollonianSpinToSO (rep γ) *ᵥ v₀) = 0 := by
      have hpres := apollonianMonoid_preserves
        (apollonianSOMonoid_le_apollonianMonoid (apollonianSpinToSO_mem_apollonianSOMonoid (rep γ)))
      rw [hpres.2 v₀, hdesc]
    rw [hh_eq _ hdesc_γ, ← hγ_h, Matrix.mulVec_mulVec, ← apollonianSpinToSO_mul γ_h (rep γ)]
    have hmod_eq : apollonianSpinMod (4 * q) (γ_h * rep γ) = c_h * γ := by
      rw [map_mul, hrep γ]
    have hphase := apollonianSpinToSO_curv_modEq_phaseFull v₀ (parityCoord x y) q (γ_h * rep γ)
    rw [hmod_eq] at hphase
    exact ramanujanSum_modEq hq (hphase.sub_right n)
  simp_rw [hterm]
  have hsum_eq :
      ∑ γ : varjuGammaBar (4 * q),
        ramanujanSum q (apollonianSpinPhaseFull v₀ (parityCoord x y) q (c_h * γ) - n) =
      ∑ γ : varjuGammaBar (4 * q),
        ramanujanSum q (apollonianSpinPhaseFull v₀ (parityCoord x y) q γ - n) :=
    Fintype.sum_equiv (Equiv.mulLeft c_h) _ _ (fun _ ↦ rfl)
  rw [hsum_eq]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, Finset.card_univ]

end Papers.arxiv_1205_4416
