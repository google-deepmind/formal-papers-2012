/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ConcreteCircleMethod
public import Papers.arxiv_1205_4416.Section6Assembly
public import Papers.arxiv_1205_4416.Section8CongruenceCount
import Papers.arxiv_1205_4416.CriticalExponentStrict
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scale Parameters, Symmetry, and Markov Helpers for the Gaussian Circle Method

Provides the parameter-scaling infrastructure, `(0, 1)`-coordinate swap symmetry, and Markov
inequality used by `GaussianCircleMethodMain.lean` to assemble Sections 6–9 into
`MainTheoremStatement v₀`:
- Elementary asymptotic bounds (`log_le_inv_mul_rpow`, `sum_inv_Icc_two_le_log`,
  `exists_nat_le_rpow`, `half_le_natFloor`),
- Five-error Markov inequality (`gaussian_markov_card_le`),
- Spin-local representability `spinLocalRep` and `(0, 1)`-swap invariance
  (`gasketCurvatures_swap01`, `admissible_exists_coord_123_or_swap01`),
- Exact-integer Dirichlet scale parameters (`ScaleParams`, `LargeScaleFacts`,
  `exists_scaleParams`, `exists_largeScaleFacts`).
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix MeasureTheory Real ArithmeticFunction

/-! ### 1. Elementary Asymptotic & Harmonic Helpers -/

/-- For every `α > 0` and `x ≥ 1`, `Real.log x ≤ (1 / α) * x ^ α`. -/
theorem log_le_inv_mul_rpow {α x : ℝ} (hα : 0 < α) (hx : 1 ≤ x) :
    Real.log x ≤ (1 / α) * x ^ α := by
  have hx_pos : 0 < x := by linarith
  have h1 : α * Real.log x = Real.log (x ^ α) := (Real.log_rpow hx_pos α).symm
  have h2 : Real.log (x ^ α) ≤ x ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos α)
  have h3 : α * Real.log x ≤ x ^ α := by linarith
  have h4 := (le_div_iff₀ hα).mpr (by linarith : Real.log x * α ≤ x ^ α)
  simpa [div_eq_mul_inv, mul_comm] using h4

/-- Telescoping harmonic bound: `∑ d ∈ Finset.Icc 2 D, 1 / d ≤ Real.log D` for `1 ≤ D`. -/
theorem sum_inv_Icc_two_le_log (D : ℕ) (hD : 1 ≤ D) :
    ∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ) ≤ Real.log (D : ℝ) := by
  induction D with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hsplit : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
          Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hrat_pos : (0 : ℝ) < (k : ℝ) / ((k + 1 : ℕ) : ℝ) := div_pos hk_pos hk1_pos
        have hlog := Real.log_le_sub_one_of_pos hrat_pos
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
        have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith [ih hk1]

/-- For any `A : ℝ` and `γ > 0`, there exists `N₀ : ℕ` such that `A ≤ N ^ γ` for `N ≥ N₀`. -/
theorem exists_nat_le_rpow (A γ : ℝ) (hγ : 0 < γ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → A ≤ (N : ℝ) ^ γ := by
  refine ⟨Nat.ceil ((max A 1) ^ (1 / γ)) + 1, fun N hN ↦ ?_⟩
  have hbase : (max A 1) ^ (1 / γ) ≤ (N : ℝ) := by
    have h1 : (Nat.ceil ((max A 1) ^ (1 / γ)) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (show _ ≤ N by omega)
    exact (Nat.le_ceil _).trans h1
  have hA1_pos : (0 : ℝ) < max A 1 := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
  calc A ≤ max A 1 := le_max_left A 1
    _ = ((max A 1) ^ (1 / γ)) ^ γ := by
        rw [← Real.rpow_mul hA1_pos.le, one_div_mul_cancel hγ.ne', Real.rpow_one]
    _ ≤ (N : ℝ) ^ γ := Real.rpow_le_rpow (by positivity) hbase hγ.le

/-- Helper: `1 / 2 * x ≤ ⌊x⌋₊` whenever `2 ≤ x`. -/
theorem half_le_natFloor {x : ℝ} (hx : 2 ≤ x) : (1 / 2 : ℝ) * x ≤ (Nat.floor x : ℝ) := by
  have h1 : x - 1 < (Nat.floor x : ℝ) := Nat.sub_one_lt_floor x
  linarith

/-! ### 2. Abstract Markov Inequality for the Five Gaussian Circle-Method Errors -/

/-- Combines the pointwise lower bound with four $\ell^1$ error sums and one $\ell^2$ error sum
to bound `#Z`. -/
theorem gaussian_markov_card_le
    {Z : Finset ℕ} {L : ℝ} (hL : 0 < L)
    {e1 e2 e3 e4 e5 : ℕ → ℝ}
    (he5 : ∀ n ∈ Z, 0 ≤ e5 n)
    (hpt : ∀ n ∈ Z, L ≤ e1 n + e2 n + e3 n + e4 n + e5 n)
    {B1 B2 B3 B4 B5 : ℝ} (hB5 : 0 ≤ B5)
    (hS1 : ∑ n ∈ Z, e1 n ≤ B1) (hS2 : ∑ n ∈ Z, e2 n ≤ B2)
    (hS3 : ∑ n ∈ Z, e3 n ≤ B3) (hS4 : ∑ n ∈ Z, e4 n ≤ B4)
    (hS5 : ∑ n ∈ Z, (e5 n) ^ 2 ≤ B5) :
    (Z.card : ℝ) ≤ 2 * (B1 + B2 + B3 + B4) / L + 4 * B5 / L ^ 2 := by
  have hsum_L : (Z.card : ℝ) * L ≤
      (∑ n ∈ Z, e1 n) + (∑ n ∈ Z, e2 n) + (∑ n ∈ Z, e3 n) + (∑ n ∈ Z, e4 n) +
        ∑ n ∈ Z, e5 n := by
    calc (Z.card : ℝ) * L
        = ∑ _n ∈ Z, L := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Z, (e1 n + e2 n + e3 n + e4 n + e5 n) := Finset.sum_le_sum hpt
      _ = (∑ n ∈ Z, e1 n) + (∑ n ∈ Z, e2 n) + (∑ n ∈ Z, e3 n) + (∑ n ∈ Z, e4 n) +
            ∑ n ∈ Z, e5 n := by simp [Finset.sum_add_distrib]
  have hcs : ∑ n ∈ Z, e5 n ≤ Real.sqrt (Z.card : ℝ) * Real.sqrt B5 := by
    have hsq : (∑ n ∈ Z, e5 n) ^ 2 ≤ (Z.card : ℝ) * ∑ n ∈ Z, (e5 n) ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Z (fun _ ↦ (1 : ℝ)) e5
      simpa using h1
    have hsq' : (∑ n ∈ Z, e5 n) ^ 2 ≤ (Z.card : ℝ) * B5 :=
      hsq.trans (mul_le_mul_of_nonneg_left hS5 (Nat.cast_nonneg _))
    have hsum_nn : 0 ≤ ∑ n ∈ Z, e5 n := Finset.sum_nonneg he5
    calc ∑ n ∈ Z, e5 n
        = Real.sqrt ((∑ n ∈ Z, e5 n) ^ 2) := (Real.sqrt_sq hsum_nn).symm
      _ ≤ Real.sqrt ((Z.card : ℝ) * B5) := Real.sqrt_le_sqrt hsq'
      _ = Real.sqrt (Z.card : ℝ) * Real.sqrt B5 := Real.sqrt_mul (Nat.cast_nonneg _) B5
  have hamgm : Real.sqrt (Z.card : ℝ) * Real.sqrt B5 ≤
      (L / 2) * (Z.card : ℝ) + B5 / (2 * L) := by
    have h6 : 0 ≤ (Real.sqrt (Z.card : ℝ) * L - Real.sqrt B5) ^ 2 := sq_nonneg _
    have h7 : (Real.sqrt (Z.card : ℝ) * L - Real.sqrt B5) ^ 2 =
        (Z.card : ℝ) * L ^ 2 - 2 * L * (Real.sqrt (Z.card : ℝ) * Real.sqrt B5) + B5 := by
      ring_nf; rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hB5]; ring
    have h8 : 2 * L * (Real.sqrt (Z.card : ℝ) * Real.sqrt B5) ≤ (Z.card : ℝ) * L ^ 2 + B5 := by
      linarith
    have h9 : 2 * L * ((L / 2) * (Z.card : ℝ) + B5 / (2 * L)) = (Z.card : ℝ) * L ^ 2 + B5 := by
      field_simp
    have h10 : 2 * L * (Real.sqrt (Z.card : ℝ) * Real.sqrt B5) ≤
        2 * L * ((L / 2) * (Z.card : ℝ) + B5 / (2 * L)) := h9 ▸ h8
    exact le_of_mul_le_mul_left h10 (by positivity)
  have hcomb : (Z.card : ℝ) * L ≤
      (B1 + B2 + B3 + B4) + (L / 2) * (Z.card : ℝ) + B5 / (2 * L) := by
    linarith [hsum_L, hS1, hS2, hS3, hS4, hcs, hamgm]
  have hhalf : (Z.card : ℝ) * (L / 2) ≤ (B1 + B2 + B3 + B4) + B5 / (2 * L) := by linarith
  have hdiv : (Z.card : ℝ) ≤ ((B1 + B2 + B3 + B4) + B5 / (2 * L)) / (L / 2) :=
    (le_div_iff₀ (by positivity : 0 < L / 2)).mpr hhalf
  have hsimp : ((B1 + B2 + B3 + B4) + B5 / (2 * L)) / (L / 2) =
      2 * (B1 + B2 + B3 + B4) / L + B5 / L ^ 2 := by field_simp
  have hB5_le : B5 / L ^ 2 ≤ 4 * B5 / L ^ 2 := by
    have : 0 ≤ B5 / L ^ 2 := by positivity
    rw [mul_div_assoc]; linarith
  linarith

/-! ### 3. Spin-Local Representability Predicate and `(0, 1)`-Swap Symmetry -/

/-- Spin-group local representability of `n : ℤ` at coordinate `i : Fin 4` for `v₀` at the two
ramified moduli `3` and `2 ^ 11`. -/
@[expose] def spinLocalRep (v₀ : Fin 4 → ℤ) (i : Fin 4) (n : ℤ) : Prop :=
  (∃ g : varjuGammaBar 3, apollonianSpinPhase v₀ i 3 g ≡ n [ZMOD 3]) ∧
  (∃ g : varjuGammaBar (4 * 2 ^ 11),
    ((2 ^ 11 : ℕ) : ℤ) ∣ apollonianSpinPhaseFull v₀ i (2 ^ 11) g - n)

/-- The `4 × 4` integer permutation matrix swapping coordinates `0` and `1`. -/
private def swap01Mat : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦ if Equiv.swap (0 : Fin 4) 1 i = j then 1 else 0

private lemma swap01Mat_mul_self : swap01Mat * swap01Mat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma swap01Mat_mulVec (v : Fin 4 → ℤ) :
    swap01Mat *ᵥ v = v ∘ Equiv.swap 0 1 := by
  ext i; fin_cases i <;> simp [swap01Mat, Matrix.mulVec, dotProduct]

private lemma swap01Mat_conj_S1 : swap01Mat * S1 * swap01Mat = S2 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma swap01Mat_conj_S2 : swap01Mat * S2 * swap01Mat = S1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma swap01Mat_conj_S3 : swap01Mat * S3 * swap01Mat = S3 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma swap01Mat_conj_S4 : swap01Mat * S4 * swap01Mat = S4 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma swap01Mat_conj_mem_apollonianMonoid {g : Matrix (Fin 4) (Fin 4) ℤ}
    (hg : g ∈ apollonianMonoid) : swap01Mat * g * swap01Mat ∈ apollonianMonoid := by
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · rw [swap01Mat_conj_S1]; exact Submonoid.subset_closure (by simp)
    · rw [swap01Mat_conj_S2]; exact Submonoid.subset_closure (by simp)
    · rw [swap01Mat_conj_S3]; exact Submonoid.subset_closure (by simp)
    · rw [swap01Mat_conj_S4]; exact Submonoid.subset_closure (by simp)
  | one =>
    rw [Matrix.mul_one, swap01Mat_mul_self]
    exact Submonoid.one_mem _
  | mul x y _ _ ihx ihy =>
    have h : swap01Mat * (x * y) * swap01Mat =
        (swap01Mat * x * swap01Mat) * (swap01Mat * y * swap01Mat) := by
      calc swap01Mat * (x * y) * swap01Mat
          = swap01Mat * x * 1 * y * swap01Mat := by simp [Matrix.mul_assoc]
        _ = swap01Mat * x * (swap01Mat * swap01Mat) * y * swap01Mat := by rw [swap01Mat_mul_self]
        _ = (swap01Mat * x * swap01Mat) * (swap01Mat * y * swap01Mat) := by simp [Matrix.mul_assoc]
    rw [h]
    exact Submonoid.mul_mem _ ihx ihy

/-- Swapping coordinates `0` and `1` of `v₀` preserves `gasketCurvatures`. -/
theorem gasketCurvatures_swap01 (v₀ : Fin 4 → ℤ) :
    gasketCurvatures (v₀ ∘ Equiv.swap 0 1) = gasketCurvatures v₀ := by
  ext n
  constructor
  · rintro ⟨g, hg, i, hi⟩
    refine ⟨swap01Mat * g * swap01Mat, swap01Mat_conj_mem_apollonianMonoid hg,
      Equiv.swap 0 1 i, ?_⟩
    have hmul : (swap01Mat * g * swap01Mat) *ᵥ v₀ =
        swap01Mat *ᵥ (g *ᵥ (v₀ ∘ Equiv.swap 0 1)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      congr 1; exact congrArg (g *ᵥ ·) (swap01Mat_mulVec v₀)
    rw [hmul, swap01Mat_mulVec]
    simpa [Function.comp_apply] using hi
  · rintro ⟨g, hg, i, hi⟩
    refine ⟨swap01Mat * g * swap01Mat, swap01Mat_conj_mem_apollonianMonoid hg,
      Equiv.swap 0 1 i, ?_⟩
    have hmul : (swap01Mat * g * swap01Mat) *ᵥ (v₀ ∘ Equiv.swap 0 1) =
        swap01Mat *ᵥ (g *ᵥ v₀) := by
      rw [← swap01Mat_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        swap01Mat_mul_self, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    rw [hmul, swap01Mat_mulVec]
    simpa [Function.comp_apply] using hi

/-- Swapping coordinates `0` and `1` preserves `descartesForm`. -/
theorem descartesForm_swap01 (v₀ : Fin 4 → ℤ) :
    descartesForm (v₀ ∘ Equiv.swap 0 1) = descartesForm v₀ := by
  simp only [descartesForm, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    show Equiv.swap (0 : Fin 4) 1 2 = 2 by decide,
    show Equiv.swap (0 : Fin 4) 1 3 = 3 by decide]
  ring

/-- Swapping coordinates `0` and `1` preserves primitivity of `v₀`. -/
theorem prim_swap01 {v₀ : Fin 4 → ℤ}
    (hprim : Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) = 1) :
    Int.gcd ((v₀ ∘ Equiv.swap 0 1) 0)
      (Int.gcd ((v₀ ∘ Equiv.swap 0 1) 1)
        (Int.gcd ((v₀ ∘ Equiv.swap 0 1) 2) ((v₀ ∘ Equiv.swap 0 1) 3))) = 1 := by
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    show Equiv.swap (0 : Fin 4) 1 2 = 2 by decide,
    show Equiv.swap (0 : Fin 4) 1 3 = 3 by decide]
  rw [Int.gcd, Int.gcd, Int.gcd] at hprim ⊢
  simp only [Int.natAbs_natCast] at hprim ⊢
  rw [← Nat.gcd_assoc, Nat.gcd_comm (v₀ 1).natAbs (v₀ 0).natAbs, Nat.gcd_assoc]
  exact hprim

private lemma spinLocalRep_of_monoid_mod {w₀ : Fin 4 → ℤ} {h : Matrix (Fin 4) (Fin 4) ℤ}
    (hh : h ∈ apollonianMonoid) (i : Fin 4) {n : ℤ}
    (hmod : (h *ᵥ w₀) i ≡ n [ZMOD ((3 * 2 ^ 11 : ℕ) : ℤ)]) :
    spinLocalRep w₀ i n := by
  obtain ⟨γ, hγ⟩ := apollonianMonoid_exists_spin_coord hh w₀ i
  refine ⟨⟨apollonianSpinMod 3 γ, ?_⟩, ⟨apollonianSpinMod (4 * 2 ^ 11) γ, ?_⟩⟩
  · have hph : (apollonianSpinToSO γ *ᵥ w₀) i ≡
        apollonianSpinPhase w₀ i 3 (apollonianSpinMod 3 γ) [ZMOD 3] :=
      apollonianSpinToSO_curv_modEq_phase w₀ i 3 (by decide : Odd 3) γ
    have hmod3 : (h *ᵥ w₀) i ≡ n [ZMOD 3] :=
      Int.ModEq.of_dvd (by norm_num : (3 : ℤ) ∣ ((3 * 2 ^ 11 : ℕ) : ℤ)) hmod
    rw [← hγ] at hmod3
    exact hph.symm.trans hmod3
  · have hph : (apollonianSpinToSO γ *ᵥ w₀) i ≡
        apollonianSpinPhaseFull w₀ i (2 ^ 11)
          (apollonianSpinMod (4 * 2 ^ 11) γ) [ZMOD (2 ^ 11 : ℕ)] :=
      apollonianSpinToSO_curv_modEq_phaseFull w₀ i (2 ^ 11) γ
    have hmod2 : (h *ᵥ w₀) i ≡ n [ZMOD (2 ^ 11 : ℕ)] :=
      Int.ModEq.of_dvd (by norm_num : ((2 ^ 11 : ℕ) : ℤ) ∣ ((3 * 2 ^ 11 : ℕ) : ℤ)) hmod
    rw [← hγ] at hmod2
    exact Int.modEq_iff_dvd.mp (hph.symm.trans hmod2).symm

/-- Every `n ∈ admissibleCurvatures v₀` satisfies `spinLocalRep` at some `i ∈ {1, 2, 3}` for
either `v₀` or `v₀ ∘ Equiv.swap 0 1`. -/
theorem admissible_exists_coord_123_or_swap01 (v₀ : Fin 4 → ℤ) {n : ℤ}
    (hn : n ∈ admissibleCurvatures v₀) :
    (∃ i ∈ ({1, 2, 3} : Finset (Fin 4)), spinLocalRep v₀ i n) ∨
    (∃ i ∈ ({1, 2, 3} : Finset (Fin 4)), spinLocalRep (v₀ ∘ Equiv.swap 0 1) i n) := by
  obtain ⟨h, hh, i, hmod⟩ := hn (3 * 2 ^ 11) (by norm_num)
  fin_cases i
  · right
    refine ⟨1, by simp, ?_⟩
    have hh' : swap01Mat * h * swap01Mat ∈ apollonianMonoid :=
      swap01Mat_conj_mem_apollonianMonoid hh
    have heq : ((swap01Mat * h * swap01Mat) *ᵥ (v₀ ∘ Equiv.swap 0 1)) 1 = (h *ᵥ v₀) 0 := by
      have hmul : (swap01Mat * h * swap01Mat) *ᵥ (v₀ ∘ Equiv.swap 0 1) =
          swap01Mat *ᵥ (h *ᵥ v₀) := by
        rw [← swap01Mat_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
          swap01Mat_mul_self, Matrix.mul_one, ← Matrix.mulVec_mulVec]
      rw [hmul, swap01Mat_mulVec]
      simp
    exact spinLocalRep_of_monoid_mod hh' 1 (heq ▸ hmod)
  · exact Or.inl ⟨1, by simp, spinLocalRep_of_monoid_mod hh 1 hmod⟩
  · exact Or.inl ⟨2, by simp, spinLocalRep_of_monoid_mod hh 2 hmod⟩
  · exact Or.inl ⟨3, by simp, spinLocalRep_of_monoid_mod hh 3 hmod⟩

/-! ### 4. Scale Parameters and Exact-Integer Large-Scale Facts -/

/-- Uniform constants and exponents fixed for a bounded primitive quadruple `w₀` and `hKO`. -/
structure ScaleParams (w₀ : Fin 4 → ℤ) (hKO : KontorovichOhBisectorCounting) where
  /-- Non-cusp sector-counting lower constant `cSec > 0`. -/
  cSec : ℝ
  /-- Non-cusp curvature-ratio constant `cCurv > 0`. -/
  cCurv : ℝ
  /-- Threshold radius `r0Sec ≥ 0` for `hsector_count`. -/
  r0Sec : ℝ
  /-- Congruence-counting saving exponent `η₀ ∈ (0, 1]`. -/
  η₀ : ℝ
  /-- First-factor split ratio `c₁ ∈ (0, 1/20]` with `(1 - c₁) * δ > 1`. -/
  c₁ : ℝ
  /-- Congruence-counting constant `cSpec > 0`. -/
  cSpec : ℝ
  /-- Threshold radius `rMin ≥ 0` for `lem_spec3_spinProd`. -/
  rMin : ℝ
  /-- Major-arc modulus exponent `κ > 0`. -/
  κ : ℝ
  /-- Section 8 saving exponent `gamma8 = min (η₀ / 100) (1 / 25)`. -/
  gamma8 : ℝ
  /-- Möbius cutoff exponent `etaU = κ * gamma8 / 20`. -/
  etaU : ℝ
  /-- Singular-series / divisor-bound exponent `ε = κ * gamma8 / 10000`. -/
  ε : ℝ
  /-- Singular-series lower-bound constant `cS > 0`. -/
  cS : ℝ
  /-- Singular-series cutoff constant `cQ1 > 0`. -/
  cQ1 : ℝ
  /-- Negative-tail $L^1$ constant `cNeg > 0`. -/
  cNeg : ℝ
  /-- Negative-tail cutoff constant `cQ2 > 0`. -/
  cQ2 : ℝ
  /-- Möbius major-arc difference constant `cSigma > 0`. -/
  cSigma : ℝ
  /-- Uniform curvature envelope `cV = max 1 (12582912 * ∑ |w₀ j|)`. -/
  cV : ℝ
  /-- Positivity of `cSec`. -/
  hcSec : 0 < cSec
  /-- Positivity of `cCurv`. -/
  hcCurv : 0 < cCurv
  /-- Nonnegativity of `r0Sec`. -/
  hR₀_sec : 0 ≤ r0Sec
  /-- Positivity of `η₀`. -/
  hη₀_pos : 0 < η₀
  /-- Upper bound `η₀ ≤ 1`. -/
  hη₀_le1 : η₀ ≤ 1
  /-- Positivity of `c₁`. -/
  hc₁_pos : 0 < c₁
  /-- Upper bound `c₁ ≤ 1 / 20`. -/
  hc₁_le : c₁ ≤ 1 / 20
  /-- Strict exponent bound `1 < (1 - c₁) * δ`. -/
  hc₁_δ : 1 < (1 - c₁) * apollonianCriticalExponent
  /-- Positivity of `cSpec`. -/
  hC_spec : 0 < cSpec
  /-- Nonnegativity of `rMin`. -/
  hR_min : 0 ≤ rMin
  /-- Positivity of `κ`. -/
  hκ_pos : 0 < κ
  /-- Spectral-gap headroom for `κ`. -/
  hκ_gap : κ ≤ (1 - c₁) * (apollonianCriticalExponent - hKO.Θ₀) / 100000
  /-- `|B(R₂)|` headroom for `κ`. -/
  hκ_B2 : κ ≤ ((1 - c₁) * apollonianCriticalExponent - 1) / 100000
  /-- Upper bound `κ ≤ 1 / 10000`. -/
  hκ_small : κ ≤ 1 / 10000
  /-- Definition of `gamma8`. -/
  hγ8_eq : gamma8 = min (η₀ / 100) (1 / 25 : ℝ)
  /-- Definition of `etaU`. -/
  hηU_eq : etaU = κ * gamma8 / 20
  /-- Definition of `ε`. -/
  hε_eq : ε = κ * gamma8 / 10000
  /-- Positivity of `cS`. -/
  hc_S : 0 < cS
  /-- Positivity of `cQ1`. -/
  hC_Q1 : 0 < cQ1
  /-- Positivity of `cNeg`. -/
  hC_neg : 0 < cNeg
  /-- Positivity of `cQ2`. -/
  hC_Q2 : 0 < cQ2
  /-- Positivity of `cSigma`. -/
  hC_σ : 0 < cSigma
  /-- Definition of `cV`. -/
  hC_v_eq : cV = max 1 (12582912 * ∑ j : Fin 4, |(w₀ j : ℝ)|)
  /-- Non-cusp bisector sector counting bound. -/
  hsec_fn : ∀ R₁ R₂ : ℝ, r0Sec ≤ R₁ → r0Sec ≤ R₂ →
    cSec * Real.exp (apollonianCriticalExponent * (R₁ + R₂)) ≤
      (((spinProdEnsemble R₁ R₂).filter (fun p ↦
        cCurv * Real.exp (R₁ + R₂) ≤ ((spinProdMat R₁ R₂ p *ᵥ w₀) 0 : ℝ))).card : ℝ)
  /-- `lem:spec3` congruence-counting bound on `spinProdEnsemble`. -/
  hspec : ∀ (R : ℝ), rMin ≤ R →
    let R₁ := c₁ * R
    let R₂ := (1 - c₁) * R
    ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.exp (200 * R) → ∀ r : ℤ,
      (((spinProdEnsemble R₁ R₂).filter (fun p ↦
          (spinProdMat R₁ R₂ p *ᵥ w₀) 0 ≡ r [ZMOD q])).card : ℝ) ≤
        cSpec * ((spinProdEnsemble R₁ R₂).card : ℝ) * (q : ℝ) ^ (-η₀)
  /-- Singular-series lower bound for spin-locally represented `n` at coordinate `i`. -/
  hsing : ∀ (n Q₀ : ℕ) (i : Fin 4),
    1 ≤ n → 2 ^ 13 ≤ Q₀ → cQ1 * (n : ℝ) ^ (4 * ε) ≤ (Q₀ : ℝ) →
    descartesForm w₀ = 0 →
    (∀ p, Nat.Prime p → p < Q₀ → ∃ j : Fin 4, ¬ (p : ℤ) ∣ w₀ j) →
    spinLocalRep w₀ i (n : ℤ) →
    cS * (n : ℝ) ^ (-ε) ≤
      (∑ q ∈ Finset.Ico 1 Q₀, apollonianLocalDensityFull0 w₀ i (n : ℤ) q).re
  /-- Section 6 negative-tail $L^1$ bound. -/
  hneg_L1 : ∀ {R₁ R₂ X N K₀ : ℝ} (_hX : 1 ≤ X) (_hN : 0 < N) (_hK₀ : 0 < K₀) (_hK₀_le : K₀ ≤ N)
    {Q₀ : ℕ} (_hQ₀ : 2 ^ 13 ≤ Q₀) (_hQ₀_lb : cQ2 * N ^ (4 * ε) ≤ (Q₀ : ℝ))
    (_hprim : ∀ p, Nat.Prime p → p < Q₀ → ∃ j : Fin 4, ¬ (p : ℤ) ∣ w₀ j)
    (S : Finset ℕ) (_hS : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ N),
    ∑ n ∈ S, ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)),
      max 0 (-(∑ q ∈ Finset.Ico 1 Q₀, apollonianLocalDensityFull0 w₀ i (n : ℤ) q).re) *
        gaussProdArchWeight w₀ cCurv R₁ R₂ X N K₀ i (n : ℤ) ≤
      480 * cNeg * (N ^ ε / Real.sqrt (Q₀ : ℝ)) *
        X ^ 2 * ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ)
  /-- Section 6 Möbius-truncation major-arc difference $L^1$ bound. -/
  hcop_L1 : ∀ {R₁ R₂ X N K₀ : ℝ}
    (_hR₂ : 0 ≤ R₂) (_hX : 1 ≤ X) (_hN : 0 < N) (_hK₀ : 1 ≤ K₀) (_hK₀_le : K₀ ≤ N)
    (_hTX : Real.exp (R₁ + R₂) * X ^ 2 = N)
    {Q₀ U : ℕ} (_hQ₀ : 2 ≤ Q₀) (_hU : 1 ≤ U) (_hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N)
    (S : Finset ℕ) (_hS : ∀ n ∈ S, 1 ≤ n ∧ (n : ℝ) ≤ N),
    ∑ n ∈ S,
      ‖majorArcTerm (fareySpike Q₀ N K₀) (gaussProdExpSumMain w₀ cCurv R₁ R₂ X U) (n : ℤ) -
        majorArcTerm (fareySpike Q₀ N K₀) (gaussProdExpSumCop w₀ cCurv R₁ R₂ X) (n : ℤ)‖ ≤
      10 * cSigma * N ^ ε * (512 * (X ^ 2 / (U : ℝ)) + (U : ℝ)) *
        ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) +
      ((S.card : ℝ) / N) *
        (3 * 4 ^ 8 * (1 + (12582912 * ∑ j : Fin 4, |(w₀ j : ℝ)|) * (2 / cCurv + 30))) *
        hKO.cMix * (Q₀ : ℝ) ^ 10 * K₀ ^ 2 * (512 * (X ^ 2 / (U : ℝ)) + (U : ℝ)) *
        ((apollonianSpinBall R₁).card : ℝ) * Real.exp (hKO.Θ₀ * R₂)

/-- Constructs `ScaleParams w₀ hKO` for any primitive positive-cone Descartes quadruple `w₀`. -/
theorem exists_scaleParams (hKO : KontorovichOhBisectorCounting) {w₀ : Fin 4 → ℤ}
    (hdesc : descartesForm w₀ = 0)
    (hprim : Int.gcd (w₀ 0) (Int.gcd (w₀ 1) (Int.gcd (w₀ 2) (w₀ 3))) = 1)
    (hsum : 0 < w₀ 0 + w₀ 1 + w₀ 2 + w₀ 3) :
    Nonempty (ScaleParams w₀ hKO) := by
  obtain ⟨cSec, cCurv, r0Sec, hcSec, hcCurv, hR₀_sec, hsec_fn⟩ :=
    hKO.hsector_count w₀ hdesc hprim hsum
  obtain ⟨η₀_raw, c₁, cSpec, rMin, hη₀_raw, hc₁_pos, hc₁_le, hc₁_δ, hC_spec, hR_min, hspec_raw⟩ :=
    lem_spec3_spinProd hKO hdesc hprim
  set η₀ := min η₀_raw 1
  have hη₀_pos : 0 < η₀ := lt_min hη₀_raw zero_lt_one
  have hη₀_le1 : η₀ ≤ 1 := min_le_right _ _
  have hΔ_pos : 0 < apollonianCriticalExponent - hKO.Θ₀ := sub_pos.mpr hKO.hΘ₀_lt
  have h1mc₁ : 0 < 1 - c₁ := by linarith
  set κ := min (min ((1 - c₁) * (apollonianCriticalExponent - hKO.Θ₀) / 100000)
      (((1 - c₁) * apollonianCriticalExponent - 1) / 100000)) (1 / 10000 : ℝ)
  have hκ_pos : 0 < κ := lt_min (lt_min (by positivity) (div_pos (by linarith) (by norm_num)))
    (by norm_num)
  set gamma8 := min (η₀ / 100) (1 / 25 : ℝ)
  have hγ8_pos : 0 < gamma8 := lt_min (by positivity) (by norm_num)
  set etaU := κ * gamma8 / 20
  set ε := κ * gamma8 / 10000
  have hε_pos : 0 < ε := by positivity
  obtain ⟨cS, cQ1, hc_S, hC_Q1, hsing_raw⟩ := apollonian_singularSeries_full_lower ε hε_pos
  obtain ⟨cNeg, cQ2, hC_neg, hC_Q2, hneg_raw⟩ := section6_majorArc_cop_neg_L1_le ε hε_pos
  obtain ⟨cSigma, hC_σ, hcop_raw⟩ := section6_majorArc_main_sub_cop_L1_le hKO ε hε_pos
  have hprim_p : ∀ p, Nat.Prime p → ∃ j : Fin 4, ¬ (p : ℤ) ∣ w₀ j := by
    intro p hp; by_contra hall; push Not at hall
    have hd : p ∣ Int.gcd (w₀ 0) (Int.gcd (w₀ 1) (Int.gcd (w₀ 2) (w₀ 3))) :=
      Nat.dvd_gcd (Int.natCast_dvd.mp (hall 0))
        (Nat.dvd_gcd (Int.natCast_dvd.mp (hall 1))
          (Nat.dvd_gcd (Int.natCast_dvd.mp (hall 2)) (Int.natCast_dvd.mp (hall 3))))
    rw [hprim] at hd; exact hp.not_dvd_one hd
  refine ⟨⟨cSec, cCurv, r0Sec, η₀, c₁, cSpec, rMin, κ, gamma8, etaU, ε,
    cS, cQ1, cNeg, cQ2, cSigma, max 1 (12582912 * ∑ j : Fin 4, |(w₀ j : ℝ)|),
    hcSec, hcCurv, hR₀_sec, hη₀_pos, hη₀_le1, hc₁_pos, hc₁_le, hc₁_δ, hC_spec, hR_min,
    hκ_pos,
    le_trans (min_le_left _ _) (min_le_left _ _),
    le_trans (min_le_left _ _) (min_le_right _ _),
    min_le_right _ _, rfl, rfl, rfl,
    hc_S, hC_Q1, hC_neg, hC_Q2, hC_σ, rfl,
    fun R₁ R₂ h1 h2 ↦ hsec_fn R₁ R₂ h1 h2,
    fun R hR q hq hq_le r ↦ (hspec_raw R hR q hq hq_le r).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq)
          (by linarith [min_le_left η₀_raw 1])) (by positivity)),
    fun n Q₀ i hn hQ₀ hQ_lb hd hp hloc ↦ hsing_raw n Q₀ w₀ i hn hQ₀ hQ_lb hd hp hloc.1 hloc.2,
    fun {R₁ R₂ X N K₀} hX hN hK₀ hK₀_le {Q₀} hQ₀ hQ_lb hp S hS ↦
      hneg_raw hdesc hX hN hK₀ hK₀_le (Q₀ := Q₀) hQ₀ hQ_lb hp S hS,
    fun {R₁ R₂ X N K₀} hR₂ hX hN hK₀ hK₀_le hTX {Q₀ U} hQ₀ hU hdisj S hS ↦
      hcop_raw hdesc hprim_p hcCurv hR₂ hX hN hK₀ hK₀_le hTX (Q₀ := Q₀) (U := U) hQ₀ hU hdisj S hS⟩⟩

/-- Exact-integer Dirichlet scale parameters and inequalities at a large dyadic scale `N`. -/
structure LargeScaleFacts {w₀ : Fin 4 → ℤ} {hKO : KontorovichOhBisectorCounting}
    (P : ScaleParams w₀ hKO) (N : ℕ) where
  /-- Integer Dirichlet cutoff `mNat = ⌊N^(101/200)⌋₊`. -/
  mNat : ℕ
  /-- Continuous box width `X = N / mNat`. -/
  X : ℝ
  /-- Continuous orbit scale `T = mNat^2 / N` (`T * X^2 = N`, `T * X = mNat`). -/
  T : ℝ
  /-- Hyperbolic radius `R = log T`. -/
  R : ℝ
  /-- First-factor radius `R₁ = c₁ * R`. -/
  R₁ : ℝ
  /-- Second-factor radius `R₂ = (1 - c₁) * R`. -/
  R₂ : ℝ
  /-- Integer intermediate cutoff `xNat = ⌊X⌋₊`. -/
  xNat : ℕ
  /-- Major-arc modulus cutoff `Q₀ = ⌊N^κ⌋₊`. -/
  Q₀ : ℕ
  /-- Major-arc width parameter `K₀ = N^(2 κ)`. -/
  K₀ : ℝ
  /-- Möbius cutoff `U = ⌊N^etaU⌋₊`. -/
  U : ℕ
  /-- `2 ≤ N`. -/
  hN2 : 2 ≤ N
  /-- Definition of `R`. -/
  hR_eq : R = Real.log T
  /-- Definition of `R₁`. -/
  hR₁_eq : R₁ = P.c₁ * R
  /-- Definition of `R₂`. -/
  hR₂_eq : R₂ = (1 - P.c₁) * R
  /-- Definition of `K₀`. -/
  hK₀_eq : K₀ = (N : ℝ) ^ (2 * P.κ)
  /-- `2 ≤ mNat`. -/
  hM_ge2 : 2 ≤ mNat
  /-- Lower bound on `mNat`. -/
  hM_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (101 / 200 : ℝ) ≤ (mNat : ℝ)
  /-- Upper bound on `mNat`. -/
  hM_hi : (mNat : ℝ) ≤ (N : ℝ) ^ (101 / 200 : ℝ)
  /-- Lower bound on `X`. -/
  hX_lo : (N : ℝ) ^ (99 / 200 : ℝ) ≤ X
  /-- Upper bound on `X`. -/
  hX_hi : X ≤ 2 * (N : ℝ) ^ (99 / 200 : ℝ)
  /-- Lower bound on `T`. -/
  hT_lo : (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ) ≤ T
  /-- Upper bound on `T`. -/
  hT_hi : T ≤ (N : ℝ) ^ (1 / 100 : ℝ)
  /-- `2 ≤ T`. -/
  hT_ge2 : 2 ≤ T
  /-- `2 ≤ X`. -/
  hX_ge2 : 2 ≤ X
  /-- `X ≤ N`. -/
  hX_le_N : X ≤ (N : ℝ)
  /-- `T ≤ N`. -/
  hT_le_N : T ≤ (N : ℝ)
  /-- Exact identity `exp(R₁ + R₂) * X^2 = N`. -/
  hTX : Real.exp (R₁ + R₂) * X ^ 2 = (N : ℝ)
  /-- Exact identity `N / X = mNat`. -/
  hN_div_X : (N : ℝ) / X = (mNat : ℝ)
  /-- Exact identity `exp(R₁ + R₂) * X = mNat`. -/
  hTX_eq_M : Real.exp (R₁ + R₂) * X = (mNat : ℝ)
  /-- Exact identity `exp(R₁ + R₂) = T`. -/
  hexp_eq_T : Real.exp (R₁ + R₂) = T
  /-- `1 ≤ xNat`. -/
  hXnat_ge1 : 1 ≤ xNat
  /-- `X / 2 ≤ xNat`. -/
  hXnat_half : X / 2 ≤ (xNat : ℝ)
  /-- `xNat ≤ X`. -/
  hXnat_le : (xNat : ℝ) ≤ X
  /-- `xNat ≤ mNat`. -/
  hXnat_le_M : xNat ≤ mNat
  /-- `2^13 ≤ Q₀`. -/
  hQ₀_ge : 2 ^ 13 ≤ Q₀
  /-- Lower bound on `Q₀`. -/
  hQ₀_lo : (1 / 2 : ℝ) * (N : ℝ) ^ P.κ ≤ (Q₀ : ℝ)
  /-- Upper bound on `Q₀`. -/
  hQ₀_hi : (Q₀ : ℝ) ≤ (N : ℝ) ^ P.κ
  /-- `Q₀ ≤ xNat`. -/
  hQ₀_le_Xnat : Q₀ ≤ xNat
  /-- Singular-series cutoff `cQ1 * N^(4ε) ≤ Q₀`. -/
  hQ₀_C1 : P.cQ1 * (N : ℝ) ^ (4 * P.ε) ≤ (Q₀ : ℝ)
  /-- Negative-tail cutoff `cQ2 * N^(4ε) ≤ Q₀`. -/
  hQ₀_C2 : P.cQ2 * (N : ℝ) ^ (4 * P.ε) ≤ (Q₀ : ℝ)
  /-- `2 ≤ K₀`. -/
  hK₀_ge2 : 2 ≤ K₀
  /-- `K₀ ≤ N`. -/
  hK₀_le_N : K₀ ≤ (N : ℝ)
  /-- `1 ≤ U`. -/
  hU_ge1 : 1 ≤ U
  /-- Lower bound on `U`. -/
  hU_lo : (1 / 2 : ℝ) * (N : ℝ) ^ P.etaU ≤ (U : ℝ)
  /-- Upper bound on `U`. -/
  hU_hi : (U : ℝ) ≤ (N : ℝ) ^ P.etaU
  /-- Major-arc disjointness `2 * K₀ * Q₀^2 ≤ N`. -/
  hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ (N : ℝ)
  /-- Small-$q$ separation `K₀ * Q₀ ≤ X`. -/
  hKM : K₀ * (Q₀ : ℝ) ≤ X
  /-- Farey wraparound separation `1 / mNat + K₀ / N ≤ 1 / Q₀`. -/
  hsep : 1 / (mNat : ℝ) + K₀ / (N : ℝ) ≤ 1 / (Q₀ : ℝ)
  /-- `rMin ≤ R`. -/
  hR_ge_min : P.rMin ≤ R
  /-- `r0Sec ≤ R₁`. -/
  hR₁_ge_sec : P.r0Sec ≤ R₁
  /-- `r0Sec ≤ R₂`. -/
  hR₂_ge_sec : P.r0Sec ≤ R₂
  /-- `0 ≤ R₁`. -/
  hR₁_nn : 0 ≤ R₁
  /-- `0 ≤ R₂`. -/
  hR₂_nn : 0 ≤ R₂
  /-- `16 * cV * T ≤ N`. -/
  hN_16CvT : 16 * P.cV * T ≤ (N : ℝ)
  /-- `xNat ≤ exp(200 * R)`. -/
  hXnat_exp : (xNat : ℝ) ≤ Real.exp (200 * R)
  /-- `cV * T ≤ exp(200 * R)`. -/
  hCv_exp : P.cV * T ≤ Real.exp (200 * R)
  /-- Section 9 smallness `4 * U^2 * (cV * T)^2 ≤ X`. -/
  hsmall_s9 : 4 * (U : ℝ) ^ 2 * (P.cV * T) ^ 2 ≤ X
  /-- Effective lower bound on `|B(R₂)|`. -/
  hB2_lb : (hKO.cMain / 2) * Real.exp (apollonianCriticalExponent * R₂) ≤
    ((apollonianSpinBall R₂).card : ℝ)
  /-- Section 6 Archimedean lattice-error hypothesis `hK₀_small`. -/
  hK₀_small :
    let Dmax : ℕ := Nat.ceil (Real.sqrt (32 * P.cV * (N : ℝ) / (P.cCurv ^ 2 * T))) + 1
    48 * (1 + ∑ d ∈ Finset.Icc 2 Dmax, (1 : ℝ) / (d : ℝ)) *
      (Real.sqrt (8 * P.cV * (N : ℝ) / (P.cCurv ^ 2 * T)) +
        2 * Real.sqrt (4 * P.cV * (N : ℝ) / (P.cCurv ^ 2 * T)) +
        Real.sqrt (8 * P.cV * (N : ℝ) / (P.cCurv ^ 2 * T))) +
      72 * (Dmax : ℝ) ≤
    (semicircleArea / (18 * P.cV * T)) * ((N : ℝ) / (2 * K₀))

/-- Factored proof of the Section 6 Archimedean hypothesis `hK₀_small`. -/
private lemma largeScale_arch_hK0_small {cV cCurv κ X T K₀ : ℝ} {N : ℕ}
    (hCv : 1 ≤ cV) (hcCurv : 0 < cCurv) (hκ_small : κ ≤ 1 / 10000)
    (hN_ge1 : (1 : ℝ) ≤ (N : ℝ)) (hX_pos : 0 < X) (hT_pos : 0 < T) (hK₀_pos : 0 < K₀)
    (hTX : T * X ^ 2 = (N : ℝ)) (hX_hi : X ≤ 2 * (N : ℝ) ^ (99 / 200 : ℝ))
    (hT_hi : T ≤ (N : ℝ) ^ (1 / 100 : ℝ)) (hK₀_eq : K₀ = (N : ℝ) ^ (2 * κ))
    (hN_arch :
      (48 * (1 + 100 * (2 * Real.sqrt (32 * cV / cCurv ^ 2) + 2) ^ (1 / 100 : ℝ)) *
        (8 * Real.sqrt (8 * cV / cCurv ^ 2)) +
        72 * (2 * Real.sqrt (32 * cV / cCurv ^ 2) + 2)) *
      (36 * cV / semicircleArea) ≤ (N : ℝ) ^ (1 / 4 : ℝ)) :
    let Dmax : ℕ := Nat.ceil (Real.sqrt (32 * cV * (N : ℝ) / (cCurv ^ 2 * T))) + 1
    48 * (1 + ∑ d ∈ Finset.Icc 2 Dmax, (1 : ℝ) / (d : ℝ)) *
      (Real.sqrt (8 * cV * (N : ℝ) / (cCurv ^ 2 * T)) +
        2 * Real.sqrt (4 * cV * (N : ℝ) / (cCurv ^ 2 * T)) +
        Real.sqrt (8 * cV * (N : ℝ) / (cCurv ^ 2 * T))) +
      72 * (Dmax : ℝ) ≤
    (semicircleArea / (18 * cV * T)) * ((N : ℝ) / (2 * K₀)) := by
  intro Dmax
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hCv_pos : 0 < cV := by linarith
  have hsemi_pos : 0 < semicircleArea := by linarith only [one_half_le_semicircleArea]
  have hN_div_T : (N : ℝ) / T = X ^ 2 := by rw [← hTX]; field_simp
  have hsq32 : Real.sqrt (32 * cV * (N : ℝ) / (cCurv ^ 2 * T)) =
      Real.sqrt (32 * cV / cCurv ^ 2) * X := by
    have h1 : 32 * cV * (N : ℝ) / (cCurv ^ 2 * T) = (32 * cV / cCurv ^ 2) * X ^ 2 := by
      rw [← hN_div_T]; ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq hX_pos.le]
  have hsq8 : Real.sqrt (8 * cV * (N : ℝ) / (cCurv ^ 2 * T)) =
      Real.sqrt (8 * cV / cCurv ^ 2) * X := by
    have h1 : 8 * cV * (N : ℝ) / (cCurv ^ 2 * T) = (8 * cV / cCurv ^ 2) * X ^ 2 := by
      rw [← hN_div_T]; ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq hX_pos.le]
  have hsq4_le : Real.sqrt (4 * cV * (N : ℝ) / (cCurv ^ 2 * T)) ≤
      Real.sqrt (8 * cV / cCurv ^ 2) * X := by
    rw [← hsq8]; apply Real.sqrt_le_sqrt
    gcongr; norm_num
  set B32 : ℝ := 2 * Real.sqrt (32 * cV / cCurv ^ 2) + 2
  have hB32_pos : 0 < B32 := by dsimp only [B32]; positivity
  set B8 : ℝ := 8 * Real.sqrt (8 * cV / cCurv ^ 2)
  have hB8_nn : 0 ≤ B8 := by dsimp only [B8]; positivity
  have hDmax_ge1 : 1 ≤ Dmax := by dsimp only [Dmax]; omega
  have hDmax_le : (Dmax : ℝ) ≤ B32 * (N : ℝ) ^ (99 / 200 : ℝ) := by
    have hceil : (Dmax : ℝ) ≤ Real.sqrt (32 * cV / cCurv ^ 2) * X + 2 := by
      dsimp only [Dmax]; push_cast; rw [hsq32]
      linarith [(Nat.ceil_lt_add_one (by positivity :
        0 ≤ Real.sqrt (32 * cV / cCurv ^ 2) * X)).le]
    have hN99_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (99 / 200 : ℝ) := Real.one_le_rpow hN_ge1 (by norm_num)
    dsimp only [B32]
    have hmul := mul_le_mul_of_nonneg_left hX_hi (Real.sqrt_nonneg (32 * cV / cCurv ^ 2))
    nlinarith
  have hharm : ∑ d ∈ Finset.Icc 2 Dmax, (1 : ℝ) / (d : ℝ) ≤
      100 * B32 ^ (1 / 100 : ℝ) * (N : ℝ) ^ (99 / 20000 : ℝ) := by
    have h1 := (sum_inv_Icc_two_le_log Dmax hDmax_ge1).trans
      (log_le_inv_mul_rpow (α := 1 / 100) (by norm_num) (by exact_mod_cast hDmax_ge1))
    have h2 : (Dmax : ℝ) ^ (1 / 100 : ℝ) ≤ B32 ^ (1 / 100 : ℝ) * (N : ℝ) ^ (99 / 20000 : ℝ) := by
      calc (Dmax : ℝ) ^ (1 / 100 : ℝ)
          ≤ (B32 * (N : ℝ) ^ (99 / 200 : ℝ)) ^ (1 / 100 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hDmax_le (by norm_num)
        _ = B32 ^ (1 / 100 : ℝ) * ((N : ℝ) ^ (99 / 200 : ℝ)) ^ (1 / 100 : ℝ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = _ := by rw [← Real.rpow_mul hN_pos.le]; norm_num
    have h100 : (1 : ℝ) / (1 / 100 : ℝ) = 100 := by norm_num
    rw [h100] at h1
    calc ∑ d ∈ Finset.Icc 2 Dmax, (1 : ℝ) / (d : ℝ)
        ≤ 100 * (Dmax : ℝ) ^ (1 / 100 : ℝ) := h1
      _ ≤ 100 * (B32 ^ (1 / 100 : ℝ) * (N : ℝ) ^ (99 / 20000 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = _ := by ring
  have hNpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (99 / 20000 : ℝ) := Real.one_le_rpow hN_ge1 (by norm_num)
  set A0 : ℝ := 48 * (1 + 100 * B32 ^ (1 / 100 : ℝ)) * B8 + 72 * B32
  have hLHS : 48 * (1 + ∑ d ∈ Finset.Icc 2 Dmax, (1 : ℝ) / (d : ℝ)) *
        (Real.sqrt (8 * cV * (N : ℝ) / (cCurv ^ 2 * T)) +
          2 * Real.sqrt (4 * cV * (N : ℝ) / (cCurv ^ 2 * T)) +
          Real.sqrt (8 * cV * (N : ℝ) / (cCurv ^ 2 * T))) +
        72 * (Dmax : ℝ) ≤ A0 * (N : ℝ) ^ (101 / 200 : ℝ) := by
    have hsum_sq : Real.sqrt (8 * cV * (N : ℝ) / (cCurv ^ 2 * T)) +
          2 * Real.sqrt (4 * cV * (N : ℝ) / (cCurv ^ 2 * T)) +
          Real.sqrt (8 * cV * (N : ℝ) / (cCurv ^ 2 * T)) ≤
        B8 * (N : ℝ) ^ (99 / 200 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hX_hi (Real.sqrt_nonneg (8 * cV / cCurv ^ 2))
      dsimp only [B8]
      linarith [hsq8, hsq4_le]
    have h1plus : 1 + ∑ d ∈ Finset.Icc 2 Dmax, (1 : ℝ) / (d : ℝ) ≤
        (1 + 100 * B32 ^ (1 / 100 : ℝ)) * (N : ℝ) ^ (99 / 20000 : ℝ) := by
      calc 1 + ∑ d ∈ Finset.Icc 2 Dmax, (1 : ℝ) / (d : ℝ)
          ≤ 1 * (N : ℝ) ^ (99 / 20000 : ℝ) +
              100 * B32 ^ (1 / 100 : ℝ) * (N : ℝ) ^ (99 / 20000 : ℝ) := by linarith
        _ = _ := by ring
    have hexp1 : (N : ℝ) ^ (99 / 20000 : ℝ) * (N : ℝ) ^ (99 / 200 : ℝ) ≤
        (N : ℝ) ^ (101 / 200 : ℝ) := by
      rw [← Real.rpow_add hN_pos]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have hprod_le : 48 * (1 + ∑ d ∈ Finset.Icc 2 Dmax, (1 : ℝ) / (d : ℝ)) *
          (Real.sqrt (8 * cV * (N : ℝ) / (cCurv ^ 2 * T)) +
            2 * Real.sqrt (4 * cV * (N : ℝ) / (cCurv ^ 2 * T)) +
            Real.sqrt (8 * cV * (N : ℝ) / (cCurv ^ 2 * T))) ≤
        48 * (1 + 100 * B32 ^ (1 / 100 : ℝ)) * B8 * (N : ℝ) ^ (101 / 200 : ℝ) := by
      have h1 : 48 * (1 + ∑ d ∈ Finset.Icc 2 Dmax, (1 : ℝ) / (d : ℝ)) *
            (Real.sqrt (8 * cV * (N : ℝ) / (cCurv ^ 2 * T)) +
              2 * Real.sqrt (4 * cV * (N : ℝ) / (cCurv ^ 2 * T)) +
              Real.sqrt (8 * cV * (N : ℝ) / (cCurv ^ 2 * T))) ≤
          48 * ((1 + 100 * B32 ^ (1 / 100 : ℝ)) * (N : ℝ) ^ (99 / 20000 : ℝ)) *
            (B8 * (N : ℝ) ^ (99 / 200 : ℝ)) := by gcongr
      calc _ ≤ _ := h1
        _ = 48 * (1 + 100 * B32 ^ (1 / 100 : ℝ)) * B8 *
              ((N : ℝ) ^ (99 / 20000 : ℝ) * (N : ℝ) ^ (99 / 200 : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp1 (by positivity)
    have hD_le : 72 * (Dmax : ℝ) ≤ 72 * B32 * (N : ℝ) ^ (101 / 200 : ℝ) := by
      have hexp2 : (N : ℝ) ^ (99 / 200 : ℝ) ≤ (N : ℝ) ^ (101 / 200 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
      calc 72 * (Dmax : ℝ) ≤ 72 * (B32 * (N : ℝ) ^ (99 / 200 : ℝ)) :=
            mul_le_mul_of_nonneg_left hDmax_le (by norm_num)
        _ ≤ 72 * (B32 * (N : ℝ) ^ (101 / 200 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp2 (by positivity)) (by norm_num)
        _ = _ := by ring
    dsimp only [A0]; linarith
  have hRHS : A0 * (N : ℝ) ^ (101 / 200 : ℝ) ≤
      (semicircleArea / (18 * cV * T)) * ((N : ℝ) / (2 * K₀)) := by
    have hrew : (semicircleArea / (18 * cV * T)) * ((N : ℝ) / (2 * K₀)) =
        (semicircleArea / (36 * cV)) * ((N : ℝ) / (T * K₀)) := by ring
    rw [hrew]
    have hA_rew : A0 = (semicircleArea / (36 * cV)) * (A0 * (36 * cV / semicircleArea)) := by
      field_simp
    rw [hA_rew, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [le_div_iff₀ (by positivity : 0 < T * K₀)]
    calc (A0 * (36 * cV / semicircleArea)) * (N : ℝ) ^ (101 / 200 : ℝ) * (T * K₀)
        ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (101 / 200 : ℝ) *
            ((N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (2 * κ)) := by
          rw [hK₀_eq]; gcongr
      _ = (N : ℝ) ^ (1 / 4 + 101 / 200 + 1 / 100 + 2 * κ : ℝ) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; ring_nf
      _ ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      _ = (N : ℝ) := Real.rpow_one _
  exact hLHS.trans hRHS

/-- Factored proof of the `hB2_lb` lower bound on `|apollonianSpinBall R₂|`. -/
private lemma largeScale_B2_card_lb (hKO : KontorovichOhBisectorCounting) {R₂ : ℝ}
    (hR₂_nn : 0 ≤ R₂)
    (hR₂_log : Real.log (2 * (hKO.cErr + 1) / hKO.cMain) /
      (apollonianCriticalExponent - hKO.Θ₀) ≤ R₂) :
    (hKO.cMain / 2) * Real.exp (apollonianCriticalExponent * R₂) ≤
      ((apollonianSpinBall R₂).card : ℝ) := by
  have hΔ_pos : 0 < apollonianCriticalExponent - hKO.Θ₀ := sub_pos.mpr hKO.hΘ₀_lt
  have hlog_le : Real.log (2 * (hKO.cErr + 1) / hKO.cMain) ≤
      (apollonianCriticalExponent - hKO.Θ₀) * R₂ := by
    linarith [(div_le_iff₀ hΔ_pos).mp hR₂_log]
  have h2e : 2 * (hKO.cErr + 1) / hKO.cMain ≤
      Real.exp ((apollonianCriticalExponent - hKO.Θ₀) * R₂) := by
    have hpos : 0 < 2 * (hKO.cErr + 1) / hKO.cMain := by
      have := hKO.hcErr; have := hKO.hcMain; positivity
    rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr hlog_le
  have hmul : hKO.cErr * Real.exp (hKO.Θ₀ * R₂) ≤
      (hKO.cMain / 2) * Real.exp (apollonianCriticalExponent * R₂) := by
    have h1 : hKO.cErr ≤ (hKO.cMain / 2) *
        Real.exp ((apollonianCriticalExponent - hKO.Θ₀) * R₂) := by
      linarith [(div_le_iff₀ hKO.hcMain).mp h2e]
    calc hKO.cErr * Real.exp (hKO.Θ₀ * R₂)
        ≤ ((hKO.cMain / 2) * Real.exp ((apollonianCriticalExponent - hKO.Θ₀) * R₂)) *
            Real.exp (hKO.Θ₀ * R₂) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (hKO.cMain / 2) * Real.exp (apollonianCriticalExponent * R₂) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  linarith [hKO.apollonianSpinBall_card_ge hR₂_nn]

/-- Factored proof of the `Q₀`, `K₀`, `U`, `hdisj`, `hKM`, `hsep`, `hexp200`, `hsmall_s9`
inequalities once `mNat, X, T, R, R₁, R₂, xNat` are established. -/
private lemma largeScale_QKU_facts {w₀ : Fin 4 → ℤ} {hKO : KontorovichOhBisectorCounting}
    (P : ScaleParams w₀ hKO) {N mNat xNat : ℕ} {X T R R₁ R₂ : ℝ}
    (hN100 : 100 ≤ N)
    (hR_eq : R = Real.log T) (hR₁_eq : R₁ = P.c₁ * R) (hR₂_eq : R₂ = (1 - P.c₁) * R)
    (hM_ge2 : 2 ≤ mNat)
    (hM_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (101 / 200 : ℝ) ≤ (mNat : ℝ))
    (hM_hi : (mNat : ℝ) ≤ (N : ℝ) ^ (101 / 200 : ℝ))
    (hX_lo : (N : ℝ) ^ (99 / 200 : ℝ) ≤ X) (hX_hi : X ≤ 2 * (N : ℝ) ^ (99 / 200 : ℝ))
    (hT_lo : (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ) ≤ T) (hT_hi : T ≤ (N : ℝ) ^ (1 / 100 : ℝ))
    (hT_ge2 : 2 ≤ T) (hX_ge2 : 2 ≤ X) (hX_le_N : X ≤ (N : ℝ)) (hT_le_N : T ≤ (N : ℝ))
    (hTX : Real.exp (R₁ + R₂) * X ^ 2 = (N : ℝ)) (hN_div_X : (N : ℝ) / X = (mNat : ℝ))
    (hTX_eq_M : Real.exp (R₁ + R₂) * X = (mNat : ℝ)) (hexp_eq_T : Real.exp (R₁ + R₂) = T)
    (hXnat_ge1 : 1 ≤ xNat) (hXnat_half : X / 2 ≤ (xNat : ℝ)) (hXnat_le : (xNat : ℝ) ≤ X)
    (hX_le_M : X ≤ (mNat : ℝ)) (hXnat_le_M : xNat ≤ mNat)
    (hR_ge_min : P.rMin ≤ R) (hR₁_ge_sec : P.r0Sec ≤ R₁) (hR₂_ge_sec : P.r0Sec ≤ R₂)
    (hR₁_nn : 0 ≤ R₁) (hR₂_nn : 0 ≤ R₂)
    (hB2_lb : (hKO.cMain / 2) * Real.exp (apollonianCriticalExponent * R₂) ≤
      ((apollonianSpinBall R₂).card : ℝ))
    (hN1 : 2 * (2 ^ 13 : ℝ) ≤ (N : ℝ) ^ P.κ)
    (hN2 : 2 * max P.cQ1 P.cQ2 ≤ (N : ℝ) ^ (P.κ / 2))
    (hN3 : 2 ≤ (N : ℝ) ^ P.etaU) (hN4 : 2 ≤ (N : ℝ) ^ (2 * P.κ))
    (hN6 : 16 * P.cV ≤ (N : ℝ) ^ (99 / 100 : ℝ))
    (hN7 : 4 ^ 200 * (2 + P.cV) ≤ (N : ℝ) ^ (1 / 2 : ℝ))
    (hN8 : 4 * P.cV ^ 2 ≤ (N : ℝ) ^ (4 / 10 : ℝ))
    (hN9 :
      (48 * (1 + 100 * (2 * Real.sqrt (32 * P.cV / P.cCurv ^ 2) + 2) ^ (1 / 100 : ℝ)) *
        (8 * Real.sqrt (8 * P.cV / P.cCurv ^ 2)) +
        72 * (2 * Real.sqrt (32 * P.cV / P.cCurv ^ 2) + 2)) *
      (36 * P.cV / semicircleArea) ≤ (N : ℝ) ^ (1 / 4 : ℝ)) :
    Nonempty (LargeScaleFacts P N) := by
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge1]
  have hM_pos : (0 : ℝ) < (mNat : ℝ) := by exact_mod_cast (show 0 < mNat by omega)
  have hT_pos : 0 < T := by linarith only [hT_ge2]
  have hCv_ge1 : 1 ≤ P.cV := by rw [P.hC_v_eq]; exact le_max_left _ _
  have hCv_pos : 0 < P.cV := by linarith only [hCv_ge1]
  have hγ8_le : P.gamma8 ≤ 1 / 25 := by rw [P.hγ8_eq]; exact min_le_right _ _
  have hγ8_pos : 0 < P.gamma8 := by
    rw [P.hγ8_eq]; exact lt_min (by linarith only [P.hη₀_pos]) (by norm_num)
  have hηU_le : P.etaU ≤ 1 / 100000 := by
    rw [P.hηU_eq]; nlinarith only [P.hκ_pos, P.hκ_small, hγ8_pos, hγ8_le]
  have h4ε_le : 4 * P.ε ≤ P.κ / 2 := by
    rw [P.hε_eq]; nlinarith only [P.hκ_pos, hγ8_pos, hγ8_le]
  set Q₀ : ℕ := Nat.floor ((N : ℝ) ^ P.κ)
  have hQ₀_lo : (1 / 2 : ℝ) * (N : ℝ) ^ P.κ ≤ (Q₀ : ℝ) := half_le_natFloor (by linarith only [hN1])
  have hQ₀_hi : (Q₀ : ℝ) ≤ (N : ℝ) ^ P.κ := Nat.floor_le (by positivity)
  have hQ₀_ge : 2 ^ 13 ≤ Q₀ := Nat.le_floor (by push_cast; linarith only [hN1])
  have hQ₀_le_Xhalf : (Q₀ : ℝ) ≤ X / 2 := by
    have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 16 ≤ N by omega)
    have h2' : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      calc (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by norm_num
        _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
    have h2 : (2 : ℝ) ≤ (N : ℝ) ^ (99 / 200 - P.κ) :=
      h2'.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [P.hκ_small]))
    have h1 : (N : ℝ) ^ P.κ * 2 ≤ (N : ℝ) ^ (99 / 200 : ℝ) := by
      calc (N : ℝ) ^ P.κ * 2
          ≤ (N : ℝ) ^ P.κ * (N : ℝ) ^ (99 / 200 - P.κ) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (N : ℝ) ^ (99 / 200 : ℝ) := by rw [← Real.rpow_add hN_pos]; ring_nf
    linarith only [hQ₀_hi, hX_lo, h1]
  have hQ₀_le_Xnat : Q₀ ≤ xNat := Nat.cast_le (α := ℝ).mp (hQ₀_le_Xhalf.trans hXnat_half)
  have hQ₀_C : max P.cQ1 P.cQ2 * (N : ℝ) ^ (4 * P.ε) ≤ (Q₀ : ℝ) := by
    have h2 : (N : ℝ) ^ (4 * P.ε) ≤ (N : ℝ) ^ (P.κ / 2) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 h4ε_le
    calc max P.cQ1 P.cQ2 * (N : ℝ) ^ (4 * P.ε)
        ≤ ((1 / 2 : ℝ) * (N : ℝ) ^ (P.κ / 2)) * (N : ℝ) ^ (P.κ / 2) :=
          mul_le_mul (by linarith only [hN2]) h2 (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) * (N : ℝ) ^ P.κ := by rw [mul_assoc, ← Real.rpow_add hN_pos]; ring_nf
      _ ≤ (Q₀ : ℝ) := hQ₀_lo
  have hQ₀_C1 : P.cQ1 * (N : ℝ) ^ (4 * P.ε) ≤ (Q₀ : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hQ₀_C
  have hQ₀_C2 : P.cQ2 * (N : ℝ) ^ (4 * P.ε) ≤ (Q₀ : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hQ₀_C
  set K₀ : ℝ := (N : ℝ) ^ (2 * P.κ)
  have hK₀_le_N : K₀ ≤ (N : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [P.hκ_small])).trans
      (Real.rpow_one _).le
  set U : ℕ := Nat.floor ((N : ℝ) ^ P.etaU)
  have hU_ge1 : 1 ≤ U := Nat.le_floor (by push_cast; linarith only [hN3])
  have hU_lo : (1 / 2 : ℝ) * (N : ℝ) ^ P.etaU ≤ (U : ℝ) := half_le_natFloor hN3
  have hU_hi : (U : ℝ) ≤ (N : ℝ) ^ P.etaU := Nat.floor_le (by positivity)
  have hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ (N : ℝ) := by
    calc 2 * K₀ * (Q₀ : ℝ) ^ 2
        ≤ 2 * (N : ℝ) ^ (2 * P.κ) * ((N : ℝ) ^ P.κ) ^ 2 := by gcongr
      _ = 2 * (N : ℝ) ^ (4 * P.κ) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ P.κ) 2, ← Real.rpow_mul hN_pos.le,
            mul_assoc, ← Real.rpow_add hN_pos]; ring_nf
      _ ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
          gcongr; linarith only [P.hκ_small]
      _ ≤ (N : ℝ) := by
          have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 4 ≤ N by omega)
          have h2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
            calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
              _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) h4 (by norm_num)
          calc 2 * (N : ℝ) ^ (1 / 2 : ℝ)
              ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
  have hKM : K₀ * (Q₀ : ℝ) ≤ X := by
    calc K₀ * (Q₀ : ℝ)
        ≤ (N : ℝ) ^ (2 * P.κ) * (N : ℝ) ^ P.κ := by gcongr
      _ = (N : ℝ) ^ (3 * P.κ) := by rw [← Real.rpow_add hN_pos]; ring_nf
      _ ≤ (N : ℝ) ^ (99 / 200 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [P.hκ_small])
      _ ≤ X := hX_lo
  have hsep : 1 / (mNat : ℝ) + K₀ / (N : ℝ) ≤ 1 / (Q₀ : ℝ) := by
    have hQ₀_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast (show 0 < Q₀ by omega)
    have h1 : 1 / (mNat : ℝ) ≤ 1 / (2 * (Q₀ : ℝ)) := by
      rw [div_le_div_iff₀ hM_pos (by positivity)]; linarith only [hQ₀_le_Xhalf, hX_le_M]
    have h2 : K₀ / (N : ℝ) ≤ 1 / (2 * (Q₀ : ℝ)) := by
      rw [div_le_div_iff₀ hN_pos (by positivity)]
      have hQ1 : (1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast (show 1 ≤ Q₀ by omega)
      nlinarith only [hdisj, hQ1, hN4]
    have hsum12 : 1 / (2 * (Q₀ : ℝ)) + 1 / (2 * (Q₀ : ℝ)) = 1 / (Q₀ : ℝ) := by field_simp; ring
    linarith only [h1, h2, hsum12]
  have hN_16CvT : 16 * P.cV * T ≤ (N : ℝ) := by
    calc 16 * P.cV * T
        ≤ (N : ℝ) ^ (99 / 100 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ) :=
          mul_le_mul hN6 hT_hi (by positivity) (by positivity)
      _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
  have hexp200 : (N : ℝ) ^ (3 / 2 : ℝ) * (2 + P.cV) ≤ Real.exp (200 * R) := by
    have h200 : Real.exp (200 * R) = T ^ (200 : ℝ) := by
      rw [hR_eq, mul_comm, Real.exp_mul, Real.exp_log hT_pos]
    rw [h200]
    have hT200 : (1 / 4 : ℝ) ^ (200 : ℝ) * (N : ℝ) ^ (2 : ℝ) ≤ T ^ (200 : ℝ) := by
      calc (1 / 4 : ℝ) ^ (200 : ℝ) * (N : ℝ) ^ (2 : ℝ)
          = ((1 / 4 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ)) ^ (200 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hN_pos.le]; norm_num
        _ ≤ T ^ (200 : ℝ) := Real.rpow_le_rpow (by positivity) hT_lo (by norm_num)
    have h4pow : (4 : ℝ) ^ (200 : ℕ) * (1 / 4 : ℝ) ^ (200 : ℝ) = 1 := by
      rw [show (4 : ℝ) ^ (200 : ℕ) = (4 : ℝ) ^ (200 : ℝ) by norm_cast,
        ← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    calc (N : ℝ) ^ (3 / 2 : ℝ) * (2 + P.cV)
        = (1 / 4 : ℝ) ^ (200 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) * (4 ^ 200 * (2 + P.cV)) := by
          linear_combination -((N : ℝ) ^ (3 / 2 : ℝ) * (2 + P.cV)) * h4pow
      _ ≤ (1 / 4 : ℝ) ^ (200 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hN7 (by positivity)
      _ = (1 / 4 : ℝ) ^ (200 : ℝ) * (N : ℝ) ^ (2 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hN_pos]; norm_num
      _ ≤ T ^ (200 : ℝ) := hT200
  have hXnat_exp : (xNat : ℝ) ≤ Real.exp (200 * R) := by
    have h1 : (N : ℝ) ^ (99 / 200 : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have hnn : 0 ≤ (N : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hN_pos.le _
    exact (hXnat_le.trans (hX_hi.trans (by nlinarith only [h1, hCv_pos, hnn]))).trans hexp200
  have hCv_exp : P.cV * T ≤ Real.exp (200 * R) := by
    have h1 : (N : ℝ) ^ (1 / 100 : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have hnn : 0 ≤ (N : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hN_pos.le _
    exact ((mul_le_mul_of_nonneg_left hT_hi hCv_pos.le).trans
      (by nlinarith only [h1, hCv_pos, hnn])).trans hexp200
  have hsmall_s9 : 4 * (U : ℝ) ^ 2 * (P.cV * T) ^ 2 ≤ X := by
    calc 4 * (U : ℝ) ^ 2 * (P.cV * T) ^ 2
        = (4 * P.cV ^ 2) * (U : ℝ) ^ 2 * T ^ 2 := by ring
      _ ≤ (N : ℝ) ^ (4 / 10 : ℝ) * ((N : ℝ) ^ P.etaU) ^ 2 * ((N : ℝ) ^ (1 / 100 : ℝ)) ^ 2 := by
          gcongr
      _ = (N : ℝ) ^ (4 / 10 + 2 * P.etaU + 2 / 100 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
            ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le,
            ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; ring_nf
      _ ≤ (N : ℝ) ^ (99 / 200 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hηU_le])
      _ ≤ X := hX_lo
  have hK₀_small := largeScale_arch_hK0_small hCv_ge1 P.hcCurv P.hκ_small hN_ge1
    (by linarith only [hX_ge2] : 0 < X) hT_pos (by linarith only [hN4] : 0 < K₀)
    (by rw [← hexp_eq_T]; exact hTX) hX_hi hT_hi rfl hN9
  exact ⟨⟨mNat, X, T, R, R₁, R₂, xNat, Q₀, K₀, U, by omega,
    hR_eq, hR₁_eq, hR₂_eq, rfl,
    hM_ge2, hM_lo, hM_hi, hX_lo, hX_hi, hT_lo, hT_hi, hT_ge2, hX_ge2, hX_le_N, hT_le_N,
    hTX, hN_div_X, hTX_eq_M, hexp_eq_T, hXnat_ge1, hXnat_half, hXnat_le, hXnat_le_M,
    hQ₀_ge, hQ₀_lo, hQ₀_hi, hQ₀_le_Xnat, hQ₀_C1, hQ₀_C2, hN4, hK₀_le_N,
    hU_ge1, hU_lo, hU_hi, hdisj, hKM, hsep, hR_ge_min, hR₁_ge_sec, hR₂_ge_sec, hR₁_nn, hR₂_nn,
    hN_16CvT, hXnat_exp, hCv_exp, hsmall_s9, hB2_lb, hK₀_small⟩⟩

/-- For any `P : ScaleParams w₀ hKO`, there exists `N₀ : ℕ` such that `LargeScaleFacts P N`
holds for every `N ≥ N₀`. -/
theorem exists_largeScaleFacts {w₀ : Fin 4 → ℤ} {hKO : KontorovichOhBisectorCounting}
    (P : ScaleParams w₀ hKO) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Nonempty (LargeScaleFacts P N) := by
  have hγ8_pos : 0 < P.gamma8 := by
    rw [P.hγ8_eq]; exact lt_min (by linarith [P.hη₀_pos]) (by norm_num)
  have hηU_pos : 0 < P.etaU := by rw [P.hηU_eq]; have := P.hκ_pos; positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_le_rpow (2 * (2 ^ 13 : ℝ)) P.κ P.hκ_pos
  obtain ⟨N₂, hN₂⟩ := exists_nat_le_rpow (2 * max P.cQ1 P.cQ2) (P.κ / 2)
    (by linarith [P.hκ_pos])
  obtain ⟨N₃, hN₃⟩ := exists_nat_le_rpow 2 P.etaU hηU_pos
  obtain ⟨N₄, hN₄⟩ := exists_nat_le_rpow 2 (2 * P.κ) (by linarith [P.hκ_pos])
  let R_lb : ℝ := max 0 (Real.log (2 * (hKO.cErr + 1) / hKO.cMain) /
    (apollonianCriticalExponent - hKO.Θ₀))
  let R_req : ℝ := max P.rMin (max (P.r0Sec / P.c₁)
    (max (P.r0Sec / (1 - P.c₁)) (R_lb / (1 - P.c₁))))
  obtain ⟨N₅, hN₅⟩ := exists_nat_le_rpow (4 * Real.exp (max 2 R_req)) (1 / 100 : ℝ) (by norm_num)
  obtain ⟨N₆, hN₆⟩ := exists_nat_le_rpow (16 * P.cV) (99 / 100 : ℝ) (by norm_num)
  obtain ⟨N₇, hN₇⟩ := exists_nat_le_rpow (4 ^ 200 * (2 + P.cV)) (1 / 2 : ℝ) (by norm_num)
  obtain ⟨N₈, hN₈⟩ := exists_nat_le_rpow (4 * P.cV ^ 2) (4 / 10 : ℝ) (by norm_num)
  let A_arch : ℝ :=
    (48 * (1 + 100 * (2 * Real.sqrt (32 * P.cV / P.cCurv ^ 2) + 2) ^ (1 / 100 : ℝ)) *
      (8 * Real.sqrt (8 * P.cV / P.cCurv ^ 2)) +
      72 * (2 * Real.sqrt (32 * P.cV / P.cCurv ^ 2) + 2)) *
    (36 * P.cV / semicircleArea)
  obtain ⟨N₉, hN₉⟩ := exists_nat_le_rpow (max A_arch 1) (1 / 4 : ℝ) (by norm_num)
  let N₀ : ℕ := max 100 (max N₁ (max N₂ (max N₃ (max N₄ (max N₅ (max N₆ (max N₇ (max N₈ N₉))))))))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hN100 : 100 ≤ N := by omega
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge1]
  set mNat : ℕ := Nat.floor ((N : ℝ) ^ (101 / 200 : ℝ))
  have hN101_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ (101 / 200 : ℝ) := by
    have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 4 ≤ N by omega)
    have h1 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
        _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) h4 (by norm_num)
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num))
  have hM_ge2 : 2 ≤ mNat := Nat.le_floor hN101_ge2
  have hM_pos : (0 : ℝ) < (mNat : ℝ) := by exact_mod_cast (show 0 < mNat by omega)
  have hM_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (101 / 200 : ℝ) ≤ (mNat : ℝ) := half_le_natFloor hN101_ge2
  have hM_hi : (mNat : ℝ) ≤ (N : ℝ) ^ (101 / 200 : ℝ) := Nat.floor_le (by positivity)
  set X : ℝ := (N : ℝ) / (mNat : ℝ)
  have hX_lo : (N : ℝ) ^ (99 / 200 : ℝ) ≤ X := by
    dsimp only [X]; rw [le_div_iff₀ hM_pos]
    calc (N : ℝ) ^ (99 / 200 : ℝ) * (mNat : ℝ)
        ≤ (N : ℝ) ^ (99 / 200 : ℝ) * (N : ℝ) ^ (101 / 200 : ℝ) :=
          mul_le_mul_of_nonneg_left hM_hi (by positivity)
      _ = (N : ℝ) ^ ((99 / 200 : ℝ) + 101 / 200) := (Real.rpow_add hN_pos _ _).symm
      _ = (N : ℝ) := by norm_num
  have hX_hi : X ≤ 2 * (N : ℝ) ^ (99 / 200 : ℝ) := by
    dsimp only [X]; rw [div_le_iff₀ hM_pos]
    calc (N : ℝ) = (N : ℝ) ^ ((99 / 200 : ℝ) + 101 / 200) := by norm_num
      _ = (N : ℝ) ^ (99 / 200 : ℝ) * (N : ℝ) ^ (101 / 200 : ℝ) := Real.rpow_add hN_pos _ _
      _ = 2 * (N : ℝ) ^ (99 / 200 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (101 / 200 : ℝ)) := by ring
      _ ≤ 2 * (N : ℝ) ^ (99 / 200 : ℝ) * (mNat : ℝ) :=
          mul_le_mul_of_nonneg_left hM_lo (by positivity)
  have hX_ge2 : 2 ≤ X := by
    have h100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100
    have h2 : (2 : ℝ) ^ (200 : ℝ) ≤ (100 : ℝ) ^ (99 : ℝ) := by norm_num
    have h1 : (2 : ℝ) ≤ (N : ℝ) ^ (99 / 200 : ℝ) := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (200 : ℝ)) ^ (1 / 200 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ ((100 : ℝ) ^ (99 : ℝ)) ^ (1 / 200 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h2 (by norm_num)
        _ = (100 : ℝ) ^ (99 / 200 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (N : ℝ) ^ (99 / 200 : ℝ) := Real.rpow_le_rpow (by norm_num) h100 (by norm_num)
    exact h1.trans hX_lo
  have hX_le_N : X ≤ (N : ℝ) := by
    dsimp only [X]; rw [div_le_iff₀ hM_pos]
    have : (1 : ℝ) ≤ (mNat : ℝ) := by exact_mod_cast (show 1 ≤ mNat by omega)
    nlinarith only [this, hN_pos]
  set T : ℝ := (mNat : ℝ) ^ 2 / (N : ℝ)
  have hT_lo : (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ) ≤ T := by
    dsimp only [T]; rw [le_div_iff₀ hN_pos]
    calc (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ)
        = (1 / 4 : ℝ) * (N : ℝ) ^ (101 / 100 : ℝ) := by
          have : (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) = (N : ℝ) ^ ((1 / 100 : ℝ) + 1) := by
            rw [Real.rpow_add hN_pos, Real.rpow_one]
          rw [mul_assoc, this]; norm_num
      _ = ((1 / 2 : ℝ) * (N : ℝ) ^ (101 / 200 : ℝ)) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (101 / 200 : ℝ)) 2,
            ← Real.rpow_mul hN_pos.le]; norm_num
      _ ≤ (mNat : ℝ) ^ 2 := by gcongr
  have hT_hi : T ≤ (N : ℝ) ^ (1 / 100 : ℝ) := by
    dsimp only [T]; rw [div_le_iff₀ hN_pos]
    calc (mNat : ℝ) ^ 2
        ≤ ((N : ℝ) ^ (101 / 200 : ℝ)) ^ 2 := by gcongr
      _ = (N : ℝ) ^ (101 / 100 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]; norm_num
      _ = (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) := by
          have : (101 / 100 : ℝ) = 1 / 100 + 1 := by norm_num
          rw [this, Real.rpow_add hN_pos, Real.rpow_one]
  have hN5_bd := hN₅ N (by omega)
  have hT_ge_exp : Real.exp (max 2 R_req) ≤ T := by linarith only [hN5_bd, hT_lo]
  have hT_ge2 : 2 ≤ T :=
    (by linarith only [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2).trans
      ((Real.exp_le_exp.mpr (le_max_left 2 R_req)).trans hT_ge_exp)
  have hT_pos : 0 < T := by linarith only [hT_ge2]
  have hT_le_N : T ≤ (N : ℝ) := hT_hi.trans
    ((Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)).trans (Real.rpow_one _).le)
  set R : ℝ := Real.log T
  set R₁ : ℝ := P.c₁ * R
  set R₂ : ℝ := (1 - P.c₁) * R
  have hR_ge_req : R_req ≤ R :=
    (le_max_right 2 R_req).trans (by
      dsimp only [R]; rw [← Real.log_exp (max 2 R_req)]
      exact Real.log_le_log (Real.exp_pos _) hT_ge_exp)
  have hR_ge_min : P.rMin ≤ R := le_trans (le_max_left _ _) hR_ge_req
  have hR₁_ge_sec : P.r0Sec ≤ R₁ := by
    have h1 : P.r0Sec / P.c₁ ≤ R :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR_ge_req)
    dsimp only [R₁]; linarith only [(div_le_iff₀ P.hc₁_pos).mp h1]
  have hR₂_ge_sec : P.r0Sec ≤ R₂ := by
    have h1 : P.r0Sec / (1 - P.c₁) ≤ R :=
      le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR_ge_req))
    dsimp only [R₂]
    linarith only [(div_le_iff₀ (by linarith only [P.hc₁_le] : 0 < 1 - P.c₁)).mp h1]
  have hR₂_ge_lb : R_lb ≤ R₂ := by
    have h1 : R_lb / (1 - P.c₁) ≤ R :=
      le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR_ge_req))
    dsimp only [R₂]
    linarith only [(div_le_iff₀ (by linarith only [P.hc₁_le] : 0 < 1 - P.c₁)).mp h1]
  have hR₁_nn : 0 ≤ R₁ := le_trans P.hR₀_sec hR₁_ge_sec
  have hR₂_nn : 0 ≤ R₂ := le_trans P.hR₀_sec hR₂_ge_sec
  have hexp_eq_T : Real.exp (R₁ + R₂) = T := by
    have hsumR : R₁ + R₂ = Real.log T := by dsimp only [R₁, R₂, R]; ring
    rw [hsumR, Real.exp_log hT_pos]
  have hTX : Real.exp (R₁ + R₂) * X ^ 2 = (N : ℝ) := by
    rw [hexp_eq_T]; dsimp only [T, X]; field_simp
  have hN_div_X : (N : ℝ) / X = (mNat : ℝ) := by dsimp only [X]; field_simp
  have hTX_eq_M : Real.exp (R₁ + R₂) * X = (mNat : ℝ) := by
    rw [hexp_eq_T]; dsimp only [T, X]; field_simp
  set xNat : ℕ := Nat.floor X
  have hXnat_ge1 : 1 ≤ xNat := Nat.le_floor (by push_cast; linarith only [hX_ge2])
  have hXnat_half : X / 2 ≤ (xNat : ℝ) := by linarith only [half_le_natFloor hX_ge2]
  have hXnat_le : (xNat : ℝ) ≤ X := Nat.floor_le (by linarith only [hX_ge2])
  have hX_le_M : X ≤ (mNat : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.exp (max 2 R_req) :=
      Real.one_le_exp (le_trans (by norm_num) (le_max_left 2 R_req))
    have h4 : (4 : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) := by linarith only [hN5_bd, h1]
    have h2 : 4 * (N : ℝ) ^ (99 / 200 : ℝ) ≤ (N : ℝ) ^ (101 / 200 : ℝ) := by
      calc 4 * (N : ℝ) ^ (99 / 200 : ℝ)
          ≤ (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (99 / 200 : ℝ) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = (N : ℝ) ^ (101 / 200 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
    linarith only [hX_hi, hM_lo, h2]
  have hXnat_le_M : xNat ≤ mNat := Nat.floor_le_of_le (by exact_mod_cast hX_le_M)
  have hB2_lb := largeScale_B2_card_lb hKO hR₂_nn (le_trans (le_max_right _ _) hR₂_ge_lb)
  exact largeScale_QKU_facts P hN100 rfl rfl rfl hM_ge2 hM_lo hM_hi hX_lo hX_hi
    hT_lo hT_hi hT_ge2 hX_ge2 hX_le_N hT_le_N hTX hN_div_X hTX_eq_M hexp_eq_T
    hXnat_ge1 hXnat_half hXnat_le hX_le_M hXnat_le_M hR_ge_min hR₁_ge_sec hR₂_ge_sec
    hR₁_nn hR₂_nn hB2_lb (hN₁ N (by omega)) (hN₂ N (by omega)) (hN₃ N (by omega))
    (hN₄ N (by omega)) (hN₆ N (by omega)) (hN₇ N (by omega)) (hN₈ N (by omega))
    ((le_max_left A_arch 1).trans (hN₉ N (by omega)))

/-! ### 5. Shared Envelope & Counting Bounds on `LargeScaleFacts` -/

/-- Uniform curvature bound on `spinProdEnsemble R₁ R₂` in terms of `P.cV`. -/
theorem curv_ub_of_scaleParams {w₀ : Fin 4 → ℤ} {hKO : KontorovichOhBisectorCounting}
    (P : ScaleParams w₀ hKO) (R₁ R₂ : ℝ) :
    ∀ p ∈ spinProdEnsemble R₁ R₂, ∀ j : Fin 4,
      |((spinProdMat R₁ R₂ p *ᵥ w₀) j : ℝ)| ≤ P.cV * Real.exp (R₁ + R₂) := by
  intro p _ j
  refine (spinProdMat_curv_le w₀ R₁ R₂ p j).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have h1 : 8192 * ∑ k : Fin 4, |(w₀ k : ℝ)| ≤ 12582912 * ∑ k : Fin 4, |(w₀ k : ℝ)| := by
    have : 0 ≤ ∑ k : Fin 4, |(w₀ k : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  exact h1.trans (by rw [P.hC_v_eq]; exact le_max_right _ _)

/-- Product hyperbolic-ball upper bound `|B(R₁)| * |B(R₂)| ≤ (cMain + cErr)^2 * T^δ`. -/
theorem ball_prod_le {w₀ : Fin 4 → ℤ} {hKO : KontorovichOhBisectorCounting}
    {P : ScaleParams w₀ hKO} {N : ℕ} (F : LargeScaleFacts P N) :
    ((apollonianSpinBall F.R₁).card : ℝ) * ((apollonianSpinBall F.R₂).card : ℝ) ≤
      (hKO.cMain + hKO.cErr) ^ 2 * F.T ^ apollonianCriticalExponent := by
  set C_B : ℝ := hKO.cMain + hKO.cErr
  have hCB_nn : 0 ≤ C_B := by have := hKO.hcMain; have := hKO.hcErr; positivity
  calc ((apollonianSpinBall F.R₁).card : ℝ) * ((apollonianSpinBall F.R₂).card : ℝ)
      ≤ (C_B * Real.exp (apollonianCriticalExponent * F.R₁)) *
          (C_B * Real.exp (apollonianCriticalExponent * F.R₂)) :=
        mul_le_mul (hKO.apollonianSpinBall_card_le F.hR₁_nn)
          (hKO.apollonianSpinBall_card_le F.hR₂_nn) (Nat.cast_nonneg _) (by positivity)
    _ = C_B ^ 2 * Real.exp (apollonianCriticalExponent * (F.R₁ + F.R₂)) := by
        have hmul : Real.exp (apollonianCriticalExponent * F.R₁) *
            Real.exp (apollonianCriticalExponent * F.R₂) =
            Real.exp (apollonianCriticalExponent * (F.R₁ + F.R₂)) := by
          rw [← Real.exp_add]; congr 1; ring
        linear_combination C_B ^ 2 * hmul
    _ = C_B ^ 2 * F.T ^ apollonianCriticalExponent := by
        rw [mul_comm apollonianCriticalExponent, Real.exp_mul, F.hexp_eq_T]

/-- Scaled product upper bound `X^2 * |B(R₁)| * |B(R₂)| ≤ (cMain + cErr)^2 * N * T^(δ - 1)`. -/
theorem X2_ball_prod_le {w₀ : Fin 4 → ℤ} {hKO : KontorovichOhBisectorCounting}
    {P : ScaleParams w₀ hKO} {N : ℕ} (F : LargeScaleFacts P N) :
    F.X ^ 2 * ((apollonianSpinBall F.R₁).card : ℝ) * ((apollonianSpinBall F.R₂).card : ℝ) ≤
      (hKO.cMain + hKO.cErr) ^ 2 * (N : ℝ) * F.T ^ (apollonianCriticalExponent - 1) := by
  have hT_pos : 0 < F.T := by linarith only [F.hT_ge2]
  have hX2T : F.X ^ 2 * F.T ^ apollonianCriticalExponent =
      (N : ℝ) * F.T ^ (apollonianCriticalExponent - 1) := by
    have h1 : F.T * F.X ^ 2 = (N : ℝ) := by rw [← F.hexp_eq_T]; exact F.hTX
    rw [Real.rpow_sub hT_pos, Real.rpow_one]
    field_simp; nlinarith only [h1]
  calc F.X ^ 2 * ((apollonianSpinBall F.R₁).card : ℝ) * ((apollonianSpinBall F.R₂).card : ℝ)
      = F.X ^ 2 * (((apollonianSpinBall F.R₁).card : ℝ) *
          ((apollonianSpinBall F.R₂).card : ℝ)) := by ring
    _ ≤ F.X ^ 2 * ((hKO.cMain + hKO.cErr) ^ 2 * F.T ^ apollonianCriticalExponent) :=
        mul_le_mul_of_nonneg_left (ball_prod_le F) (sq_nonneg _)
    _ = (hKO.cMain + hKO.cErr) ^ 2 * (N : ℝ) * F.T ^ (apollonianCriticalExponent - 1) := by
        linear_combination (hKO.cMain + hKO.cErr) ^ 2 * hX2T

/-- Spectral-gap error bound `|B(R₁)| * exp(Θ₀ R₂) ≤ C_B * 4^Δ_gap * T^δ * N^(-Δ_gap / 100)`. -/
theorem ball1_expTheta_le {w₀ : Fin 4 → ℤ} {hKO : KontorovichOhBisectorCounting}
    {P : ScaleParams w₀ hKO} {N : ℕ} (F : LargeScaleFacts P N) :
    let Δ_gap : ℝ := (1 - P.c₁) * (apollonianCriticalExponent - hKO.Θ₀)
    ((apollonianSpinBall F.R₁).card : ℝ) * Real.exp (hKO.Θ₀ * F.R₂) ≤
      (hKO.cMain + hKO.cErr) * 4 ^ Δ_gap * F.T ^ apollonianCriticalExponent *
        (N : ℝ) ^ (-(Δ_gap / 100)) := by
  intro Δ_gap
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by have := F.hN2; omega)
  have hT_pos : 0 < F.T := by linarith only [F.hT_ge2]
  have hCB_nn : 0 ≤ hKO.cMain + hKO.cErr := by have := hKO.hcMain; have := hKO.hcErr; positivity
  have hΔgap_pos : 0 < Δ_gap :=
    mul_pos (by linarith only [P.hc₁_le]) (sub_pos.mpr hKO.hΘ₀_lt)
  have h1 : ((apollonianSpinBall F.R₁).card : ℝ) * Real.exp (hKO.Θ₀ * F.R₂) ≤
      (hKO.cMain + hKO.cErr) * Real.exp (apollonianCriticalExponent * (F.R₁ + F.R₂) -
        (apollonianCriticalExponent - hKO.Θ₀) * F.R₂) := by
    calc ((apollonianSpinBall F.R₁).card : ℝ) * Real.exp (hKO.Θ₀ * F.R₂)
        ≤ ((hKO.cMain + hKO.cErr) * Real.exp (apollonianCriticalExponent * F.R₁)) *
            Real.exp (hKO.Θ₀ * F.R₂) :=
          mul_le_mul_of_nonneg_right (hKO.apollonianSpinBall_card_le F.hR₁_nn) (Real.exp_pos _).le
      _ = (hKO.cMain + hKO.cErr) * Real.exp (apollonianCriticalExponent * (F.R₁ + F.R₂) -
            (apollonianCriticalExponent - hKO.Θ₀) * F.R₂) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have h2 : Real.exp (apollonianCriticalExponent * (F.R₁ + F.R₂) -
        (apollonianCriticalExponent - hKO.Θ₀) * F.R₂) =
      F.T ^ apollonianCriticalExponent * F.T ^ (-Δ_gap) := by
    rw [Real.exp_sub, mul_comm apollonianCriticalExponent, Real.exp_mul, F.hexp_eq_T,
      F.hR₂_eq, F.hR_eq,
      show (apollonianCriticalExponent - hKO.Θ₀) * ((1 - P.c₁) * Real.log F.T) =
        Real.log F.T * Δ_gap by dsimp only [Δ_gap]; ring,
      Real.exp_mul, Real.exp_log hT_pos, Real.rpow_neg hT_pos.le, div_eq_mul_inv]
  have h3 : F.T ^ (-Δ_gap) ≤ 4 ^ Δ_gap * (N : ℝ) ^ (-(Δ_gap / 100)) := by
    calc F.T ^ (-Δ_gap)
        ≤ ((1 / 4 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ)) ^ (-Δ_gap) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) F.hT_lo (by linarith only [hΔgap_pos])
      _ = (1 / 4 : ℝ) ^ (-Δ_gap) * ((N : ℝ) ^ (1 / 100 : ℝ)) ^ (-Δ_gap) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = 4 ^ Δ_gap * (N : ℝ) ^ (-(Δ_gap / 100)) := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
            ← Real.rpow_mul hN_pos.le]; ring_nf
  rw [h2] at h1
  calc ((apollonianSpinBall F.R₁).card : ℝ) * Real.exp (hKO.Θ₀ * F.R₂)
      ≤ (hKO.cMain + hKO.cErr) *
          (F.T ^ apollonianCriticalExponent * (4 ^ Δ_gap * (N : ℝ) ^ (-(Δ_gap / 100)))) :=
        h1.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h3 (by positivity)) hCB_nn)
    _ = _ := by ring

end Papers.arxiv_1205_4416
