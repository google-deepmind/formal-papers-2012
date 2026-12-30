/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.DescartesAndApollonian
public import Mathlib.Data.ZMod.Basic

/-!
# Congruence Subgroups, Spin Cover, and Local Obstructions

Formalizes Section 2.3 and Remark 2.4 of Bourgain–Kontorovich (`arXiv:1205.4416v2`):
- Principal $q$-congruence submonoid `apollonianCong q` ($\Gamma(q)$) and CRT intersection,
- The spin cover $\iota_0 : \mathrm{SL}_2(\mathbb{C}) \to \mathrm{SO}_{\tilde F}(\mathbb{R})$
  for $\tilde F(x, y, z, w) = x w + y^2 + z^2$,
- Admissible curvatures $\mathcal{A}_{\mathcal{G}}$ and the exact mod-24 characterization
  $\{0, 4, 12, 13, 16, 21\} \pmod{24}$ for the Figure 1 gasket $v_0 = (-11, 21, 24, 28)^t$.
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix

/-- Principal $q$-congruence submonoid
$\Gamma(q) = \{ \gamma \in \Gamma \mid \gamma \equiv I \pmod q \}$. -/
@[expose] def apollonianCong (q : ℕ) : Submonoid (Matrix (Fin 4) (Fin 4) ℤ) where
  carrier := { M ∈ apollonianSOMonoid |
    ∀ i j : Fin 4, (q : ℤ) ∣ M i j - (1 : Matrix (Fin 4) (Fin 4) ℤ) i j }
  mul_mem' {A B} hA hB := by
    refine ⟨apollonianSOMonoid.mul_mem hA.left hB.left, fun i j ↦ ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hA' : ∀ r s : Fin 4, (A r s : ZMod q) = if r = s then 1 else 0 := by
      intro r s
      have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (hA.right r s)
      simp only [Int.cast_sub, Matrix.one_apply] at hcast
      by_cases hrs : r = s
      · simp only [hrs, ↓reduceIte, Int.cast_one] at hcast ⊢; exact sub_eq_zero.mp hcast
      · simp only [hrs, ↓reduceIte, Int.cast_zero, sub_zero] at hcast ⊢
        exact hcast
    have hB' : ∀ r s : Fin 4, (B r s : ZMod q) = if r = s then 1 else 0 := by
      intro r s
      have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (hB.right r s)
      simp only [Int.cast_sub, Matrix.one_apply] at hcast
      by_cases hrs : r = s
      · simp only [hrs, ↓reduceIte, Int.cast_one] at hcast ⊢; exact sub_eq_zero.mp hcast
      · simp only [hrs, ↓reduceIte, Int.cast_zero, sub_zero] at hcast ⊢
        exact hcast
    simp only [Int.cast_sub, Matrix.mul_apply, Matrix.one_apply, Int.cast_sum, Int.cast_mul,
      hA', hB']
    fin_cases i <;> fin_cases j <;> simp
  one_mem' := ⟨apollonianSOMonoid.one_mem, fun i j ↦ by simp⟩

/-- CRT intersection property: if $\gcd(q_1, q_2) = 1$, then
$\Gamma(q_1 q_2) = \Gamma(q_1) \cap \Gamma(q_2)$. -/
theorem apollonianCong_mul_coprime {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) :
    apollonianCong (q₁ * q₂) = apollonianCong q₁ ⊓ apollonianCong q₂ := by
  ext M
  simp only [Submonoid.mem_inf, apollonianCong, Submonoid.mem_mk]
  constructor
  · rintro ⟨hM, hmod⟩
    refine ⟨⟨hM, fun i j ↦ ?_⟩, ⟨hM, fun i j ↦ ?_⟩⟩
    · exact dvd_trans (Int.ofNat_dvd.mpr (dvd_mul_right q₁ q₂)) (hmod i j)
    · exact dvd_trans (Int.ofNat_dvd.mpr (dvd_mul_left q₂ q₁)) (hmod i j)
  · rintro ⟨⟨hM, h1⟩, ⟨_, h2⟩⟩
    refine ⟨hM, fun i j ↦ ?_⟩
    rcases h1 i j with ⟨k₁, hk₁⟩
    rcases h2 i j with ⟨k₂, hk₂⟩
    have hbez : (Nat.gcd q₁ q₂ : ℤ) = (q₁ : ℤ) * Nat.gcdA q₁ q₂ + (q₂ : ℤ) * Nat.gcdB q₁ q₂ :=
      Nat.gcd_eq_gcd_ab q₁ q₂
    rw [hcop] at hbez
    refine ⟨k₂ * Nat.gcdA q₁ q₂ + k₁ * Nat.gcdB q₁ q₂, ?_⟩
    push_cast
    calc M i j - (1 : Matrix (Fin 4) (Fin 4) ℤ) i j
        = (M i j - (1 : Matrix (Fin 4) (Fin 4) ℤ) i j) *
            ((q₁ : ℤ) * Nat.gcdA q₁ q₂ + (q₂ : ℤ) * Nat.gcdB q₁ q₂) := by
          rw [← hbez]; simp
      _ = (q₁ : ℤ) * (q₂ : ℤ) * (k₂ * Nat.gcdA q₁ q₂ + k₁ * Nat.gcdB q₁ q₂) := by
          calc (M i j - (1 : Matrix (Fin 4) (Fin 4) ℤ) i j) *
                ((q₁ : ℤ) * Nat.gcdA q₁ q₂ + (q₂ : ℤ) * Nat.gcdB q₁ q₂)
              = (M i j - (1 : Matrix (Fin 4) (Fin 4) ℤ) i j) * ((q₁ : ℤ) * Nat.gcdA q₁ q₂) +
                (M i j - (1 : Matrix (Fin 4) (Fin 4) ℤ) i j) * ((q₂ : ℤ) * Nat.gcdB q₁ q₂) := by
                  ring
            _ = ((q₂ : ℤ) * k₂) * ((q₁ : ℤ) * Nat.gcdA q₁ q₂) +
                ((q₁ : ℤ) * k₁) * ((q₂ : ℤ) * Nat.gcdB q₁ q₂) := by
                  nth_rw 1 [hk₂]
                  rw [hk₁]
            _ = (q₁ : ℤ) * (q₂ : ℤ) * (k₂ * Nat.gcdA q₁ q₂ + k₁ * Nat.gcdB q₁ q₂) := by ring

/-- Modified quadratic form $\tilde F(x, y, z, w) = x w + y^2 + z^2$ from Section 2.3. -/
@[expose] def tildeF (v : Fin 4 → ℝ) : ℝ :=
  v 0 * v 3 + v 1 ^ 2 + v 2 ^ 2

/-- The explicit covering map
$\iota_0 : \mathrm{SL}_2(\mathbb{C}) \to \mathrm{SO}_{\tilde F}(\mathbb{R})$
for $g = \begin{pmatrix} a+\alpha i & b+\beta i \\ c+\gamma i & d+\delta i \end{pmatrix}$
from (2.17) of Bourgain–Kontorovich. -/
@[expose] def iota0 (a α b β c γ d δ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a^2 + α^2, 2*(a*c + α*γ), 2*(c*α - a*γ), -c^2 - γ^2;
     a*b + α*β, b*c + a*d + β*γ + α*δ, d*α + c*β - b*γ - a*δ, -c*d - γ*δ;
     a*β - b*α, -d*α + c*β - b*γ + a*δ, -b*c + a*d - β*γ + α*δ, d*γ - c*δ;
     -b^2 - β^2, -2*(b*d + β*δ), 2*(b*δ - d*β), d^2 + δ^2]

theorem iota0_preserves_tildeF (a α b β c γ d δ : ℝ)
    (hre : a * d - α * δ - (b * c - β * γ) = 1)
    (him : a * δ + α * d - (b * γ + β * c) = 0)
    (v : Fin 4 → ℝ) :
    tildeF (iota0 a α b β c γ d δ *ᵥ v) = tildeF v := by
  simp only [tildeF, iota0, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.of_apply]
  have hnorm : (a * d - α * δ - (b * c - β * γ)) ^ 2 +
      (a * δ + α * d - (b * γ + β * c)) ^ 2 = 1 := by
    rw [hre, him]; norm_num
  calc ((a^2 + α^2) * v 0 + 2*(a*c + α*γ) * v 1 + 2*(c*α - a*γ) * v 2 + (-c^2 - γ^2) * v 3) *
        ((-b^2 - β^2) * v 0 + -2*(b*d + β*δ) * v 1 + 2*(b*δ - d*β) * v 2 + (d^2 + δ^2) * v 3) +
        ((a*b + α*β) * v 0 + (b*c + a*d + β*γ + α*δ) * v 1 +
          (d*α + c*β - b*γ - a*δ) * v 2 + (-c*d - γ*δ) * v 3) ^ 2 +
        ((a*β - b*α) * v 0 + (-d*α + c*β - b*γ + a*δ) * v 1 +
          (-b*c + a*d - β*γ + α*δ) * v 2 + (d*γ - c*δ) * v 3) ^ 2
      = ((a * d - α * δ - (b * c - β * γ)) ^ 2 +
          (a * δ + α * d - (b * γ + β * c)) ^ 2) *
          (v 0 * v 3 + v 1 ^ 2 + v 2 ^ 2) := by ring
    _ = v 0 * v 3 + v 1 ^ 2 + v 2 ^ 2 := by rw [hnorm, one_mul]

/-- The set of admissible integers $\mathcal{A}_{\mathcal{G}}$ for a root quadruple $v_0$:
all $n \in \mathbb{Z}$ that appear modulo $q$ in the $\mathcal{A}$-orbit of $v_0$ for all
$q \ge 1$. -/
@[expose] def admissibleCurvatures (v₀ : Fin 4 → ℤ) : Set ℤ :=
  { n : ℤ | ∀ q : ℕ, 1 ≤ q →
    ∃ g ∈ apollonianMonoid, ∃ i : Fin 4, (g *ᵥ v₀) i ≡ n [ZMOD q] }

theorem gasketCurvatures_subset_admissible (v₀ : Fin 4 → ℤ) :
    gasketCurvatures v₀ ⊆ admissibleCurvatures v₀ := by
  rintro n ⟨g, hg, i, rfl⟩ q _
  exact ⟨g, hg, i, Int.ModEq.refl _⟩

private def fig1Mod3 (a b c d : ZMod 3) : Bool :=
  (a == 0 || a == 1) && (b == 0 || b == 1) && (c == 0 || c == 1) && (d == 0 || d == 1) &&
    (a + b + c + d == 0 || a + b + c + d == 2)

private def fig1Mod8 (a b c d : ZMod 8) : Bool :=
  (a == 0 || a == 4 || a == 5) && (b == 0 || b == 4 || b == 5) &&
  (c == 0 || c == 4 || c == 5) && (d == 0 || d == 4 || d == 5) &&
  (a + b + c + d == 2 || a + b + c + d == 6)

private def fig1Invariant (v : Fin 4 → ℤ) : Prop :=
  fig1Mod3 (v 0 : ZMod 3) (v 1 : ZMod 3) (v 2 : ZMod 3) (v 3 : ZMod 3) = true ∧
  fig1Mod8 (v 0 : ZMod 8) (v 1 : ZMod 8) (v 2 : ZMod 8) (v 3 : ZMod 8) = true

private lemma fig1Invariant_root : fig1Invariant rootQuadrupleFig1 := by
  refine ⟨by decide, by decide⟩

private lemma fig1Mod3_S1 : ∀ a b c d : ZMod 3,
    fig1Mod3 a b c d = true → fig1Mod3 (-a + 2 * (b + c + d)) b c d = true := by decide

private lemma fig1Mod3_S2 : ∀ a b c d : ZMod 3,
    fig1Mod3 a b c d = true → fig1Mod3 a (-b + 2 * (a + c + d)) c d = true := by decide

private lemma fig1Mod3_S3 : ∀ a b c d : ZMod 3,
    fig1Mod3 a b c d = true → fig1Mod3 a b (-c + 2 * (a + b + d)) d = true := by decide

private lemma fig1Mod3_S4 : ∀ a b c d : ZMod 3,
    fig1Mod3 a b c d = true → fig1Mod3 a b c (-d + 2 * (a + b + c)) = true := by decide

private lemma fig1Mod8_step (a s : ZMod 8) (ha : (a = 0 ∨ a = 4) ∨ a = 5)
    (hs : s = 2 ∨ s = 6) :
    let a' := -a + 2 * (s - a)
    ((a' = 0 ∨ a' = 4) ∨ a' = 5) ∧ (a' + (s - a) = 2 ∨ a' + (s - a) = 6) := by
  rcases ha with (rfl | rfl) | rfl <;> rcases hs with rfl | rfl <;> decide

private lemma fig1Mod8_S1 (a b c d : ZMod 8) (h : fig1Mod8 a b c d = true) :
    fig1Mod8 (-a + 2 * (b + c + d)) b c d = true := by
  simp only [fig1Mod8, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h ⊢
  rcases h with ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, hs⟩
  have hst := fig1Mod8_step a (a + b + c + d) ha hs
  have h1 : -a + 2 * (b + c + d) = -a + 2 * ((a + b + c + d) - a) := by ring
  have h2 : (-a + 2 * (a + b + c + d - a)) + b + c + d =
      (-a + 2 * (a + b + c + d - a)) + (a + b + c + d - a) := by ring
  rw [h1, h2]
  exact ⟨⟨⟨⟨hst.left, hb⟩, hc⟩, hd⟩, hst.right⟩

private lemma fig1Mod8_S2 (a b c d : ZMod 8) (h : fig1Mod8 a b c d = true) :
    fig1Mod8 a (-b + 2 * (a + c + d)) c d = true := by
  simp only [fig1Mod8, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h ⊢
  rcases h with ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, hs⟩
  have hst := fig1Mod8_step b (a + b + c + d) hb hs
  have h1 : -b + 2 * (a + c + d) = -b + 2 * ((a + b + c + d) - b) := by ring
  have h2 : a + (-b + 2 * (a + b + c + d - b)) + c + d =
      (-b + 2 * (a + b + c + d - b)) + (a + b + c + d - b) := by ring
  rw [h1, h2]
  exact ⟨⟨⟨⟨ha, hst.left⟩, hc⟩, hd⟩, hst.right⟩

private lemma fig1Mod8_S3 (a b c d : ZMod 8) (h : fig1Mod8 a b c d = true) :
    fig1Mod8 a b (-c + 2 * (a + b + d)) d = true := by
  simp only [fig1Mod8, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h ⊢
  rcases h with ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, hs⟩
  have hst := fig1Mod8_step c (a + b + c + d) hc hs
  have h1 : -c + 2 * (a + b + d) = -c + 2 * ((a + b + c + d) - c) := by ring
  have h2 : a + b + (-c + 2 * (a + b + c + d - c)) + d =
      (-c + 2 * (a + b + c + d - c)) + (a + b + c + d - c) := by ring
  rw [h1, h2]
  exact ⟨⟨⟨⟨ha, hb⟩, hst.left⟩, hd⟩, hst.right⟩

private lemma fig1Mod8_S4 (a b c d : ZMod 8) (h : fig1Mod8 a b c d = true) :
    fig1Mod8 a b c (-d + 2 * (a + b + c)) = true := by
  simp only [fig1Mod8, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h ⊢
  rcases h with ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, hs⟩
  have hst := fig1Mod8_step d (a + b + c + d) hd hs
  have h1 : -d + 2 * (a + b + c) = -d + 2 * ((a + b + c + d) - d) := by ring
  have h2 : a + b + c + (-d + 2 * (a + b + c + d - d)) =
      (-d + 2 * (a + b + c + d - d)) + (a + b + c + d - d) := by ring
  rw [h1, h2]
  exact ⟨⟨⟨⟨ha, hb⟩, hc⟩, hst.left⟩, hst.right⟩

private lemma fig1Invariant_S1 {v : Fin 4 → ℤ} (hv : fig1Invariant v) :
    fig1Invariant (S1 *ᵥ v) := by
  have h0 : (S1 *ᵥ v) 0 = -v 0 + 2 * (v 1 + v 2 + v 3) := by
    simp [S1, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have h1 : (S1 *ᵥ v) 1 = v 1 := by simp [S1, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h2 : (S1 *ᵥ v) 2 = v 2 := by simp [S1, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h3 : (S1 *ᵥ v) 3 = v 3 := by simp [S1, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [fig1Invariant, h0, h1, h2, h3]
  push_cast
  exact ⟨fig1Mod3_S1 _ _ _ _ hv.left, fig1Mod8_S1 _ _ _ _ hv.right⟩

private lemma fig1Invariant_S2 {v : Fin 4 → ℤ} (hv : fig1Invariant v) :
    fig1Invariant (S2 *ᵥ v) := by
  have h0 : (S2 *ᵥ v) 0 = v 0 := by simp [S2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h1 : (S2 *ᵥ v) 1 = -v 1 + 2 * (v 0 + v 2 + v 3) := by
    simp [S2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have h2 : (S2 *ᵥ v) 2 = v 2 := by simp [S2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h3 : (S2 *ᵥ v) 3 = v 3 := by simp [S2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [fig1Invariant, h0, h1, h2, h3]
  push_cast
  exact ⟨fig1Mod3_S2 _ _ _ _ hv.left, fig1Mod8_S2 _ _ _ _ hv.right⟩

private lemma fig1Invariant_S3 {v : Fin 4 → ℤ} (hv : fig1Invariant v) :
    fig1Invariant (S3 *ᵥ v) := by
  have h0 : (S3 *ᵥ v) 0 = v 0 := by simp [S3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h1 : (S3 *ᵥ v) 1 = v 1 := by simp [S3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h2 : (S3 *ᵥ v) 2 = -v 2 + 2 * (v 0 + v 1 + v 3) := by
    simp [S3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have h3 : (S3 *ᵥ v) 3 = v 3 := by simp [S3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [fig1Invariant, h0, h1, h2, h3]
  push_cast
  exact ⟨fig1Mod3_S3 _ _ _ _ hv.left, fig1Mod8_S3 _ _ _ _ hv.right⟩

private lemma fig1Invariant_S4 {v : Fin 4 → ℤ} (hv : fig1Invariant v) :
    fig1Invariant (S4 *ᵥ v) := by
  have h0 : (S4 *ᵥ v) 0 = v 0 := by simp [S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h1 : (S4 *ᵥ v) 1 = v 1 := by simp [S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h2 : (S4 *ᵥ v) 2 = v 2 := by simp [S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h3 : (S4 *ᵥ v) 3 = -v 3 + 2 * (v 0 + v 1 + v 2) := by
    simp [S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  rw [fig1Invariant, h0, h1, h2, h3]
  push_cast
  exact ⟨fig1Mod3_S4 _ _ _ _ hv.left, fig1Mod8_S4 _ _ _ _ hv.right⟩

private lemma apollonianMonoid_preserves_fig1Invariant {g : Matrix (Fin 4) (Fin 4) ℤ}
    (hg : g ∈ apollonianMonoid) : ∀ v : Fin 4 → ℤ, fig1Invariant v → fig1Invariant (g *ᵥ v) := by
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    intro v hv
    rcases hx with rfl | rfl | rfl | rfl
    · exact fig1Invariant_S1 hv
    · exact fig1Invariant_S2 hv
    · exact fig1Invariant_S3 hv
    · exact fig1Invariant_S4 hv
  | one => intro v hv; simpa using hv
  | mul x y _ _ ihx ihy =>
    intro v hv
    rw [← Matrix.mulVec_mulVec]
    exact ihx _ (ihy _ hv)

/-- **Remark 2.4 (Local Obstructions for Figure 1)**: Every curvature in the gasket generated by
$v_0 = (-11, 21, 24, 28)^t$ is congruent modulo $24$ to one of `0, 4, 12, 13, 16, 21`, and
conversely all six residue classes are realized in the gasket. -/
theorem fig1_admissible_mod_24_only {n : ℤ} (hn : n ∈ admissibleCurvatures rootQuadrupleFig1) :
    n % 24 = 0 ∨ n % 24 = 4 ∨ n % 24 = 12 ∨ n % 24 = 13 ∨ n % 24 = 16 ∨ n % 24 = 21 := by
  rcases hn 24 (by norm_num) with ⟨g, hg, i, hmod⟩
  have hinv := apollonianMonoid_preserves_fig1Invariant hg rootQuadrupleFig1 fig1Invariant_root
  have hz3 : ((g *ᵥ rootQuadrupleFig1) i : ZMod 3) = 0 ∨
      ((g *ᵥ rootQuadrupleFig1) i : ZMod 3) = 1 := by
    have hm3 := hinv.left
    simp only [fig1Mod3, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hm3
    rcases hm3 with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, _⟩
    fin_cases i <;> assumption
  have hz8 : ((g *ᵥ rootQuadrupleFig1) i : ZMod 8) = 0 ∨
      ((g *ᵥ rootQuadrupleFig1) i : ZMod 8) = 4 ∨
      ((g *ᵥ rootQuadrupleFig1) i : ZMod 8) = 5 := by
    have hm8 := hinv.right
    simp only [fig1Mod8, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hm8
    rcases hm8 with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, _⟩
    rw [or_assoc] at h0 h1 h2 h3
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hm3 : (g *ᵥ rootQuadrupleFig1) i % 3 = 0 ∨ (g *ᵥ rootQuadrupleFig1) i % 3 = 1 := by
    rcases hz3 with h0 | h1
    · left; exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0)
    · right
      have hsub : (((g *ᵥ rootQuadrupleFig1) i - 1 : ℤ) : ZMod 3) = 0 := by
        push_cast; simp [h1]
      have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hsub
      omega
  have hm8 : (g *ᵥ rootQuadrupleFig1) i % 8 = 0 ∨
      (g *ᵥ rootQuadrupleFig1) i % 8 = 4 ∨
      (g *ᵥ rootQuadrupleFig1) i % 8 = 5 := by
    rcases hz8 with h0 | h4 | h5
    · left; exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp h0)
    · right; left
      have hsub : (((g *ᵥ rootQuadrupleFig1) i - 4 : ℤ) : ZMod 8) = 0 := by
        push_cast; simp [h4]
      have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp hsub
      omega
    · right; right
      have hsub : (((g *ᵥ rootQuadrupleFig1) i - 5 : ℤ) : ZMod 8) = 0 := by
        push_cast; simp [h5]
      have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp hsub
      omega
  have hmod24 : (g *ᵥ rootQuadrupleFig1) i % 24 = n % 24 := hmod
  omega

theorem fig1_admissible_mod_24_realized :
    (∃ g ∈ apollonianMonoid, ∃ i : Fin 4, (g *ᵥ rootQuadrupleFig1) i % 24 = 0) ∧
    (∃ g ∈ apollonianMonoid, ∃ i : Fin 4, (g *ᵥ rootQuadrupleFig1) i % 24 = 4) ∧
    (∃ g ∈ apollonianMonoid, ∃ i : Fin 4, (g *ᵥ rootQuadrupleFig1) i % 24 = 12) ∧
    (∃ g ∈ apollonianMonoid, ∃ i : Fin 4, (g *ᵥ rootQuadrupleFig1) i % 24 = 13) ∧
    (∃ g ∈ apollonianMonoid, ∃ i : Fin 4, (g *ᵥ rootQuadrupleFig1) i % 24 = 16) ∧
    (∃ g ∈ apollonianMonoid, ∃ i : Fin 4, (g *ᵥ rootQuadrupleFig1) i % 24 = 21) := by
  refine ⟨⟨1, apollonianMonoid.one_mem, 2, by decide⟩,
    ⟨1, apollonianMonoid.one_mem, 3, by decide⟩,
    ⟨S4 * S3 * S4, apollonianMonoid.mul_mem
      (apollonianMonoid.mul_mem (Submonoid.subset_closure (by simp))
        (Submonoid.subset_closure (by simp)))
      (Submonoid.subset_closure (by simp)), 3, by decide⟩,
    ⟨1, apollonianMonoid.one_mem, 0, by decide⟩,
    ⟨S4, Submonoid.subset_closure (by simp), 3, by decide⟩,
    ⟨1, apollonianMonoid.one_mem, 1, by decide⟩⟩

end Papers.arxiv_1205_4416
