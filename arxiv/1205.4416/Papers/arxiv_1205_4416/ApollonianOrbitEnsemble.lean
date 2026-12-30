/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.BilinearFourierCompletion
public import Papers.arxiv_1205_4416.CriticalExponent
public import Papers.arxiv_1205_4416.InfiniteVolumeCounting
public import Papers.arxiv_1205_4416.SpinHomomorphism
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Apollonian Spin-Ball Bilinear Ensemble & Discharged Dispersion Bounds

Constructs the concrete finite orbit ensemble `apollonianOrbitFinset R` as the image of the
hyperbolic ball `apollonianSpinBall R ⊆ apollonianSpinGroup` under the spin map
`apollonianSpinToSO`, and proves unconditionally:
- `apollonianOrbitFinset_subset_apollonianMonoid`: every matrix in `apollonianOrbitFinset R`
  lies in `apollonianMonoid`,
- `apollonianOrbitFinset_card_le_of_gt_crit`: for every `s > apollonianCriticalExponent`,
  `#(apollonianOrbitFinset R) ≤ C * exp(s * R)` for all `R ≥ 0`,
- `apollonianOrbitFinset_curv_abs_le`, `apollonianOrbitFinset_curv_diff_le`,
  `apollonianOrbitFinset_entry_abs_le`: explicit archimedean curvature, spread `L(R)`, and matrix
  entry bounds `T₁(R)` on `apollonianOrbitFinset R`,
- `apollonianOrbitFinset_repCount_mem_gasket`: positivity of `bilinearRepCount` on
  `apollonianOrbitFinset R` implies membership in `gasketCurvatures v₀`,
- `apollonianOrbitFinset_high_regime_dispersion` and `apollonianOrbitFinset_mode_dispersion`:
  concrete Section 9 and Section 8 dispersion bounds for `apollonianOrbitFinset R` with the
  curvature spread hypothesis `hdiff` unconditionally discharged (and `M_a` wired to
  `matrix_curv_fiber_card_le`).
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix MeasureTheory

/-! ### 1. The Concrete Apollonian Orbit Finset `apollonianOrbitFinset R` -/

/-- The concrete finite Apollonian orbit ensemble of hyperbolic radius `R`:
the image of `apollonianSpinBall R` under `apollonianSpinToSO`. -/
@[expose] noncomputable def apollonianOrbitFinset (R : ℝ) : Finset (Matrix (Fin 4) (Fin 4) ℤ) :=
  open scoped Classical in
  (apollonianSpinBall R).attach.image fun γ ↦
    apollonianSpinToSO ⟨γ.val, ((mem_apollonianSpinBall R γ.val).mp γ.property).2⟩

/-- Every matrix in `apollonianOrbitFinset R` is `apollonianSpinToSO γ` for some
`γ ∈ apollonianSpinBall R`. -/
lemma mem_apollonianOrbitFinset {R : ℝ} {g : Matrix (Fin 4) (Fin 4) ℤ}
    (hg : g ∈ apollonianOrbitFinset R) :
    ∃ γ : apollonianSpinGroup,
      h3Dist (h3Act (sl2GaussianToComplex γ.val) h3Basepoint) h3Basepoint ≤ R ∧
      apollonianSpinToSO γ = g := by
  classical
  dsimp only [apollonianOrbitFinset] at hg
  obtain ⟨⟨γ, hγ⟩, _, rfl⟩ := Finset.mem_image.mp hg
  have hmem := (mem_apollonianSpinBall R γ).mp hγ
  exact ⟨⟨γ, hmem.2⟩, hmem.1, rfl⟩

/-- Every matrix in `apollonianOrbitFinset R` lies in `apollonianMonoid`. -/
theorem apollonianOrbitFinset_subset_apollonianMonoid (R : ℝ) :
    ∀ g ∈ apollonianOrbitFinset R, g ∈ apollonianMonoid := by
  intro g hg
  obtain ⟨γ, _, rfl⟩ := mem_apollonianOrbitFinset hg
  exact apollonianSOMonoid_le_apollonianMonoid (apollonianSpinToSO_mem_apollonianSOMonoid γ)

/-- Cardinality of `apollonianOrbitFinset R` is at most `(apollonianSpinBall R).card`. -/
theorem apollonianOrbitFinset_card_le_spinBall (R : ℝ) :
    (apollonianOrbitFinset R).card ≤ (apollonianSpinBall R).card := by
  classical
  dsimp only [apollonianOrbitFinset]
  exact Finset.card_image_le.trans (by simp)

/-- For every `s > apollonianCriticalExponent`, there exists `C ≥ 0` such that
`((apollonianOrbitFinset R).card : ℝ) ≤ C * Real.exp (s * R)` for all `R ≥ 0`. -/
theorem apollonianOrbitFinset_card_le_of_gt_crit {s : ℝ}
    (hs : apollonianCriticalExponent < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R →
      ((apollonianOrbitFinset R).card : ℝ) ≤ C * Real.exp (s * R) := by
  obtain ⟨C, hC_nn, hC⟩ := apollonianSpinBall_card_le_of_gt_crit hs
  refine ⟨C, hC_nn, fun R hR ↦ ?_⟩
  exact (Nat.cast_le.mpr (apollonianOrbitFinset_card_le_spinBall R)).trans (hC R hR)

/-- **Unconditional Gasket Representation from `apollonianOrbitFinset R`**:
if `descartesForm v₀ = 0` and `0 < bilinearRepCount v₀ (apollonianOrbitFinset R) X n`,
then `n ∈ gasketCurvatures v₀`. -/
theorem apollonianOrbitFinset_repCount_mem_gasket {v₀ : Fin 4 → ℤ}
    (hv₀ : descartesForm v₀ = 0) {R : ℝ} {X : ℕ} {n : ℤ}
    (hpos : 0 < bilinearRepCount v₀ (apollonianOrbitFinset R) X n) :
    n ∈ gasketCurvatures v₀ :=
  bilinearRepCount_pos_mem_gasketCurvatures hv₀
    (apollonianOrbitFinset_subset_apollonianMonoid R) hpos

/-! ### 2. Archimedean Curvature, Spread `L(R)`, and Entry Bounds on `apollonianOrbitFinset R` -/

/-- Explicit archimedean curvature bound on `apollonianOrbitFinset R`:
`|((g *ᵥ v₀) i : ℝ)| ≤ (4096 * ∑ j, |v₀ j|) * Real.exp R`. -/
theorem apollonianOrbitFinset_curv_abs_le (v₀ : Fin 4 → ℤ) {R : ℝ}
    {g : Matrix (Fin 4) (Fin 4) ℤ} (hg : g ∈ apollonianOrbitFinset R) (i : Fin 4) :
    |((g *ᵥ v₀) i : ℝ)| ≤ (4096 * ∑ j : Fin 4, |(v₀ j : ℝ)|) * Real.exp R := by
  obtain ⟨γ, hdist, rfl⟩ := mem_apollonianOrbitFinset hg
  have hcurv := apollonianSpinToSO_curv_abs_le v₀ γ i
  have hnorm : sl2NormSq (sl2GaussianToComplex γ.val) ≤ 2 * Real.exp R :=
    sl2NormSq_le_of_h3Dist_basepoint_le (sl2GaussianToComplex γ.val) hdist
  have hsum_nn : 0 ≤ ∑ j : Fin 4, |(v₀ j : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  calc |((apollonianSpinToSO γ *ᵥ v₀) i : ℝ)|
      ≤ (2048 * ∑ j : Fin 4, |(v₀ j : ℝ)|) * sl2NormSq (sl2GaussianToComplex γ.val) := hcurv
    _ ≤ (2048 * ∑ j : Fin 4, |(v₀ j : ℝ)|) * (2 * Real.exp R) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = (4096 * ∑ j : Fin 4, |(v₀ j : ℝ)|) * Real.exp R := by ring

/-- Explicit curvature spread bound `L(R)` on `apollonianOrbitFinset R`:
`((g' *ᵥ v₀) 0 - (g *ᵥ v₀) 0).natAbs ≤ Nat.ceil ((8192 * ∑ j, |v₀ j|) * Real.exp R)`. -/
theorem apollonianOrbitFinset_curv_diff_le (v₀ : Fin 4 → ℤ) (R : ℝ)
    {g g' : Matrix (Fin 4) (Fin 4) ℤ}
    (hg : g ∈ apollonianOrbitFinset R) (hg' : g' ∈ apollonianOrbitFinset R) :
    ((g' *ᵥ v₀) 0 - (g *ᵥ v₀) 0).natAbs ≤
      Nat.ceil ((8192 * ∑ j : Fin 4, |(v₀ j : ℝ)|) * Real.exp R) := by
  have h1 := apollonianOrbitFinset_curv_abs_le v₀ hg 0
  have h2 := apollonianOrbitFinset_curv_abs_le v₀ hg' 0
  have hdiffR : (((((g' *ᵥ v₀) 0 - (g *ᵥ v₀) 0).natAbs : ℕ) : ℝ)) ≤
      (8192 * ∑ j : Fin 4, |(v₀ j : ℝ)|) * Real.exp R := by
    have habs : (((((g' *ᵥ v₀) 0 - (g *ᵥ v₀) 0).natAbs : ℕ) : ℝ)) =
        |((g' *ᵥ v₀) 0 : ℝ) - ((g *ᵥ v₀) 0 : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
    rw [habs]
    calc |((g' *ᵥ v₀) 0 : ℝ) - ((g *ᵥ v₀) 0 : ℝ)|
        ≤ |((g' *ᵥ v₀) 0 : ℝ)| + |((g *ᵥ v₀) 0 : ℝ)| := abs_sub _ _
      _ ≤ (4096 * ∑ j : Fin 4, |(v₀ j : ℝ)|) * Real.exp R +
          (4096 * ∑ j : Fin 4, |(v₀ j : ℝ)|) * Real.exp R := add_le_add h2 h1
      _ = (8192 * ∑ j : Fin 4, |(v₀ j : ℝ)|) * Real.exp R := by ring
  exact_mod_cast hdiffR.trans (Nat.le_ceil _)

/-- Explicit matrix entry bound `T₁(R)` on `apollonianOrbitFinset R`:
`(g i j).natAbs ≤ Nat.ceil (4096 * Real.exp R)`. -/
theorem apollonianOrbitFinset_entry_abs_le (R : ℝ)
    {g : Matrix (Fin 4) (Fin 4) ℤ} (hg : g ∈ apollonianOrbitFinset R) (i j : Fin 4) :
    (g i j).natAbs ≤ Nat.ceil (4096 * Real.exp R) := by
  obtain ⟨γ, hdist, rfl⟩ := mem_apollonianOrbitFinset hg
  have hent := apollonianSpinToSO_entry_abs_le γ i j
  have hnorm : sl2NormSq (sl2GaussianToComplex γ.val) ≤ 2 * Real.exp R :=
    sl2NormSq_le_of_h3Dist_basepoint_le (sl2GaussianToComplex γ.val) hdist
  have hleR : (((apollonianSpinToSO γ i j).natAbs : ℕ) : ℝ) ≤ 4096 * Real.exp R := by
    have habs : (((apollonianSpinToSO γ i j).natAbs : ℕ) : ℝ) =
        |(apollonianSpinToSO γ i j : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [habs]
    calc |(apollonianSpinToSO γ i j : ℝ)|
        ≤ 2048 * sl2NormSq (sl2GaussianToComplex γ.val) := hent
      _ ≤ 2048 * (2 * Real.exp R) := by linarith
      _ = 4096 * Real.exp R := by ring
  exact_mod_cast hleR.trans (Nat.le_ceil _)

/-! ### 3. Discharged Section 9 & Section 8 Concrete Dispersion Bounds -/

/-- **Concrete Section 9 High-Regime Dispersion Bound for `apollonianOrbitFinset R`**:
discharges both the curvature-spread bound `L(R)` (`apollonianOrbitFinset_curv_diff_le`) and the
curvature-fiber multiplicity bound `M_a(R)` (`matrix_curv_fiber_card_le` from
`InfiniteVolumeCounting.lean`). -/
theorem apollonianOrbitFinset_high_regime_dispersion
    (v₀ : Fin 4 → ℤ) (R : ℝ) (X d q_aux M_row : ℕ)
    (Q_pairs : Finset (ℕ × ℕ)) (B Λ_max : ℕ → ℕ → ℝ)
    (hq_aux : 120 * (Nat.ceil (4096 * Real.exp R)) ^ 4 < q_aux)
    (hcop_v0 : IsCoprime (v₀ 0) (q_aux : ℤ))
    (hrow : ∀ w : Fin 4 → ℤ, ((apollonianOrbitFinset R).filter (fun g ↦ g 0 = w)).card ≤ M_row)
    (hQ : ∀ p ∈ Q_pairs, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Nat.Coprime p.1 p.2 ∧ p.2 ∣ d ^ 2)
    (hB : ∀ p ∈ Q_pairs, 0 ≤ B p.1 p.2)
    (hΛ_nn : ∀ p ∈ Q_pairs, 0 ≤ Λ_max p.1 p.2)
    (hΛ : ∀ p ∈ Q_pairs, ∀ β ∈ Set.Icc (-B p.1 p.2) (B p.1 p.2),
      ∀ g ∈ apollonianOrbitFinset R, ∀ n m : ℕ, n < p.1 → m < p.1 →
        ‖∑ uv ∈ nonzeroBox (X / d),
          Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
            (((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 : ℤ) : ℂ)) *
          addCharMod p.1 (-((n : ℤ) * uv.1) - (m : ℤ) * uv.2)‖ ≤ Λ_max p.1 p.2) :
    let L : ℕ := Nat.ceil ((8192 * ∑ j : Fin 4, |(v₀ j : ℝ)|) * Real.exp R)
    let M_a : ℕ := M_row * (2 * Nat.ceil (4096 * Real.exp R) + 1) ^ 3
    ∑ p ∈ Q_pairs,
      ∫ β in (-B p.1 p.2)..(B p.1 p.2),
        ∑ r ∈ (Finset.range (p.1 * p.2)).filter (fun r ↦ Nat.Coprime r (p.1 * p.2)),
          ‖bilinearExpSumSlice v₀ (apollonianOrbitFinset R) X d
            ((r : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) + β)‖ ^ 2 ≤
      ∑ p ∈ Q_pairs,
        2 * B p.1 p.2 * Λ_max p.1 p.2 ^ 2 * ((apollonianOrbitFinset R).card : ℝ) *
          (M_a : ℝ) * (p.1 : ℝ) ^ 5 *
          ((p.2 : ℝ) + 2 * (p.2.divisors.card : ℝ) * (L : ℝ)) := by
  intro L M_a
  have hT₁_pos : 1 ≤ Nat.ceil (4096 * Real.exp R) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  refine bilinearExpSumSlice_high_regime_dispersion v₀ (apollonianOrbitFinset R) X d
    Q_pairs B Λ_max L M_a hQ hB hΛ_nn hΛ
    (fun g hg g' hg' ↦ apollonianOrbitFinset_curv_diff_le v₀ R hg hg')
    (fun a₀ ↦ matrix_curv_fiber_card_le (apollonianOrbitFinset R) v₀ q_aux
      (Nat.ceil (4096 * Real.exp R)) M_row hT₁_pos hq_aux hcop_v0
      (fun g hg j ↦ apollonianOrbitFinset_entry_abs_le R hg 0 j) hrow a₀)

/-- **Concrete Section 8 Medium-Regime Dispersion Bound for `apollonianOrbitFinset R`**:
discharges both `L(R)` and `M_a(R)` via `apollonianOrbitFinset_curv_diff_le` and
`matrix_curv_fiber_card_le`. -/
theorem apollonianOrbitFinset_mode_dispersion
    (v₀ : Fin 4 → ℤ) (R : ℝ) (X d q_aux M_row : ℕ)
    (Q_pairs : Finset (ℕ × ℕ))
    (n_f m_f : Matrix (Fin 4) (Fin 4) ℤ → ℤ)
    (B W_max : ℕ → ℕ → ℝ) (c_scale : ℕ → ℕ → ℤ)
    (hq_aux : 120 * (Nat.ceil (4096 * Real.exp R)) ^ 4 < q_aux)
    (hcop_v0 : IsCoprime (v₀ 0) (q_aux : ℤ))
    (hrow : ∀ w : Fin 4 → ℤ, ((apollonianOrbitFinset R).filter (fun g ↦ g 0 = w)).card ≤ M_row)
    (hQ : ∀ p ∈ Q_pairs, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Nat.Coprime p.1 p.2 ∧ p.2 ∣ d ^ 2)
    (hB : ∀ p ∈ Q_pairs, 0 ≤ B p.1 p.2)
    (hW_nn : ∀ p ∈ Q_pairs, 0 ≤ W_max p.1 p.2)
    (hW : ∀ p ∈ Q_pairs, ∀ β ∈ Set.Icc (-B p.1 p.2) (B p.1 p.2),
      ∀ g ∈ apollonianOrbitFinset R,
        ‖∑ uv ∈ nonzeroBox (X / d),
          Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
            (((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 : ℤ) : ℂ)) *
          addCharMod p.1 (-(n_f g * uv.1) - m_f g * uv.2)‖ ≤ W_max p.1 p.2) :
    let L : ℕ := Nat.ceil ((8192 * ∑ j : Fin 4, |(v₀ j : ℝ)|) * Real.exp R)
    let M_a : ℕ := M_row * (2 * Nat.ceil (4096 * Real.exp R) + 1) ^ 3
    ∑ p ∈ Q_pairs,
      ∫ β in (-B p.1 p.2)..(B p.1 p.2),
        ∑ r ∈ (Finset.range (p.1 * p.2)).filter (fun r ↦ Nat.Coprime r (p.1 * p.2)),
          ‖∑ g ∈ apollonianOrbitFinset R,
            (Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (-((g *ᵥ v₀) 0 : ℤ) : ℂ)) *
              ∑ uv ∈ nonzeroBox (X / d),
                Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
                  (((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 : ℤ) : ℂ)) *
                addCharMod p.1 (-(n_f g * uv.1) - m_f g * uv.2)) *
            expSumQuad (c_scale p.1 p.2 * parabolicA (g *ᵥ v₀))
              (c_scale p.1 p.2 * parabolicB (g *ᵥ v₀))
              (c_scale p.1 p.2 * parabolicC (g *ᵥ v₀))
              p.1 ((r : ℤ) * (p.2 : ℤ)) (n_f g) (m_f g) *
            addCharMod (p.1 * p.2) (-(r : ℤ) * (g *ᵥ v₀) 0)‖ ^ 2 ≤
      ∑ p ∈ Q_pairs,
        2 * B p.1 p.2 * W_max p.1 p.2 ^ 2 * ((apollonianOrbitFinset R).card : ℝ) *
          (M_a : ℝ) * (p.1 : ℝ) *
          ((p.2 : ℝ) + 2 * (p.2.divisors.card : ℝ) * (L : ℝ)) := by
  intro L M_a
  have hT₁_pos : 1 ≤ Nat.ceil (4096 * Real.exp R) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  refine bilinearExpSumSlice_mode_dispersion v₀ (apollonianOrbitFinset R) X d
    Q_pairs n_f m_f B W_max L M_a hQ hB hW_nn hW
    (fun g hg g' hg' ↦ apollonianOrbitFinset_curv_diff_le v₀ R hg hg')
    (fun a₀ ↦ matrix_curv_fiber_card_le (apollonianOrbitFinset R) v₀ q_aux
      (Nat.ceil (4096 * Real.exp R)) M_row hT₁_pos hq_aux hcop_v0
      (fun g hg j ↦ apollonianOrbitFinset_entry_abs_le R hg 0 j) hrow a₀)
    c_scale

end Papers.arxiv_1205_4416
