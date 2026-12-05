module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doowon Koh, "Averaging operators over
   nondegenerate quadratic surfaces in finite fields", arXiv:1209.1220v2,
   https://arxiv.org/abs/1209.1220v2. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Papers.arxiv_1209_1220.Fourier
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-!
# Gauss Sums and Quadric Fourier Decay

This module develops quadratic Gauss sums `quadGaussSum`, proves the 1D quadratic exponential sum
formula, evaluates `surfaceInvFourier χ (diagQuadric a) m` in even dimension, and derives the
cardinality and Fourier decay bounds for nondegenerate diagonal quadratic surfaces, formalized in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1209_1220.quadCharC`, `Papers.arxiv_1209_1220.quadGaussSum`:
  complex quadratic character and quadratic Gauss sum `G_t(η, χ)`.
* `Papers.arxiv_1209_1220.sum_addChar_quadratic_eq`: 1D quadratic exponential sum evaluation.
* `Papers.arxiv_1209_1220.surfaceInvFourier_diagQuadric`: exact evaluation of
  `surfaceInvFourier χ (diagQuadric a) m` in terms of `G₁(η, χ)^d`.
* `Papers.arxiv_1209_1220.card_diagQuadric_eq`,
  `Papers.arxiv_1209_1220.card_diagQuadric_bounds`: exact formula and asymptotic bounds for
  `|(diagQuadric a)|`.
* `Papers.arxiv_1209_1220.norm_surfaceInvFourier_ne_zero_le`,
  `Papers.arxiv_1209_1220.le_norm_surfaceInvFourier_ne_zero`,
  `Papers.arxiv_1209_1220.norm_surfaceInvFourier_ne_zero_bounds`,
  `Papers.arxiv_1209_1220.norm_bochnerRieszKernel_le`,
  `Papers.arxiv_1209_1220.norm_sum_diagQuadric_addChar_le`: two-sided and upper Fourier decay
  bounds on `(dσ)^∨`, `K`, and exponential sums over `diagQuadric a`.

## Source correspondence

* Section 2 (lines 180–230, Lemma 2.1 `\label{Fdecay}`, Corollary 2.2 `\label{decay}`, Remark
  2.3 `\label{ko}`): all declarations in this
  module.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1209_1220

/-! ### 1. Quadratic Character Sums and Quadratic Gauss Sums -/

/-- Complex-valued quadratic character `η : F → ℂ` defined by coercing `quadraticChar F` to `ℂ`.
-/
noncomputable def quadCharC (F : Type*) [Field F] [Fintype F] [DecidableEq F] : MulChar F ℂ :=
  (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

/-- Unfolds `quadCharC`. -/
theorem quadCharC_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    quadCharC F = (quadraticChar F).ringHomComp (Int.castRingHom ℂ) := by rfl

@[simp, grind =]
theorem quadCharC_apply (F : Type*) [Field F] [Fintype F] [DecidableEq F] (a : F) :
    quadCharC F a = (quadraticChar F a : ℂ) := by
  rw [quadCharC_def]
  simp

theorem quadCharC_zero (F : Type*) [Field F] [Fintype F] [DecidableEq F] : quadCharC F 0 = 0 := by
  simp

theorem quadCharC_isQuadratic (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (quadCharC F).IsQuadratic := by
  intro a
  rcases quadraticChar_isQuadratic F a with h0 | h1 | hm1
  · left; simp [h0]
  · right; left; simp [h1]
  · right; right; simp [hm1]

theorem quadCharC_ne_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) : quadCharC F ≠ 1 := by
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hF
  intro h
  have ha1 : quadCharC F (a : F) = 1 := by
    rw [h]
    exact MulChar.one_apply a.isUnit
  have ha_neg : quadCharC F (a : F) = -1 := by simp [ha]
  norm_num [ha1] at ha_neg

theorem quadCharC_norm_of_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a : F} (ha : a ≠ 0) : ‖quadCharC F a‖ = 1 := by
  rcases quadraticChar_dichotomy ha with h | h <;> simp [h]

theorem quadCharC_sq_of_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a : F} (ha : a ≠ 0) : quadCharC F a ^ 2 = 1 := by
  rcases quadraticChar_dichotomy ha with h | h <;> simp [h]

theorem quadCharC_even_pow_of_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : Even d) {a : F} (ha : a ≠ 0) : quadCharC F a ^ d = 1 := by
  obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.1 hd
  rw [pow_mul, quadCharC_sq_of_ne_zero ha, one_pow]

/-- Quadratic Gauss sum `G_t(η, χ) = ∑ s ∈ {0}ᶜ, η(s) χ(t s)`. -/
noncomputable def quadGaussSum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (χ : AddChar F ℂ) (t : F) : ℂ :=
  ∑ s ∈ ({0}ᶜ : Finset F), quadCharC F s * χ (t * s)

/-- Unfolds `quadGaussSum`. -/
theorem quadGaussSum_def {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (χ : AddChar F ℂ) (t : F) :
    quadGaussSum χ t = ∑ s ∈ ({0}ᶜ : Finset F), quadCharC F s * χ (t * s) := by rfl

/-- `quadGaussSum χ t` equals Mathlib's `gaussSum (quadCharC F) (χ.mulShift t)`. -/
theorem quadGaussSum_eq_gaussSum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (χ : AddChar F ℂ) (t : F) :
    quadGaussSum χ t = gaussSum (quadCharC F) (χ.mulShift t) := by
  rw [quadGaussSum_def, gaussSum]
  symm
  rw [← Finset.sum_compl_add_sum (s := ({0} : Finset F))]
  simp [mul_comm t]

theorem quadGaussSum_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (χ : AddChar F ℂ) :
    quadGaussSum χ 0 = 0 := by
  rw [quadGaussSum_eq_gaussSum, AddChar.mulShift_zero]
  exact gaussSum_one_right (quadCharC_ne_one hF)

theorem quadGaussSum_eq_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (χ : AddChar F ℂ) {t : F} (ht : t ≠ 0) :
    quadGaussSum χ t = quadCharC F t * quadGaussSum χ 1 := by
  rw [quadGaussSum_eq_gaussSum, quadGaussSum_eq_gaussSum]
  have hu : IsUnit t := ht.isUnit
  have h := gaussSum_mulShift_eq (quadCharC F) χ hu.unit
  have h1 : χ.mulShift 1 = χ := by
    ext x
    simp
  have hinv : (quadCharC F)⁻¹ t = quadCharC F t := by
    rw [(quadCharC_isQuadratic F).inv]
  simpa [h1, hinv] using h

theorem quadGaussSum_one_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {χ : AddChar F ℂ} (hχ : χ ≠ 1) :
    quadGaussSum χ 1 ^ 2 = quadCharC F (-1) * (Fintype.card F : ℂ) := by
  have h1 : χ.mulShift 1 = χ := by
    ext x
    simp
  rw [quadGaussSum_eq_gaussSum, h1]
  exact gaussSum_sq (quadCharC_ne_one hF) (quadCharC_isQuadratic F) (isPrimitive_of_ne_one hχ)

/-- Modulus of `quadGaussSum χ t`: `|F| ^ (1 / 2)` for `t ≠ 0` and `0` for `t = 0`. -/
theorem norm_quadGaussSum {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (t : F) :
    ‖quadGaussSum χ t‖ = if t = 0 then 0 else Real.sqrt (Fintype.card F : ℝ) := by
  by_cases ht : t = 0
  · subst ht
    simp [quadGaussSum_zero hF χ]
  · simp only [ht, ↓reduceIte]
    have hsq : ‖quadGaussSum χ t‖ ^ 2 = (Fintype.card F : ℝ) := by
      calc ‖quadGaussSum χ t‖ ^ 2
          = ‖quadGaussSum χ t ^ 2‖ := (norm_pow _ 2).symm
        _ = ‖(quadCharC F t * quadGaussSum χ 1) ^ 2‖ := by rw [quadGaussSum_eq_mul χ ht]
        _ = (‖quadCharC F t‖ * ‖quadGaussSum χ 1‖) ^ 2 := by rw [norm_pow, norm_mul]
        _ = ‖quadGaussSum χ 1‖ ^ 2 := by rw [quadCharC_norm_of_ne_zero ht, one_mul]
        _ = ‖quadGaussSum χ 1 ^ 2‖ := (norm_pow _ 2).symm
        _ = ‖quadCharC F (-1) * (Fintype.card F : ℂ)‖ := by rw [quadGaussSum_one_sq hF hχ]
        _ = ‖quadCharC F (-1)‖ * ‖(Fintype.card F : ℂ)‖ := norm_mul _ _
        _ = 1 * (Fintype.card F : ℝ) := by
            rw [quadCharC_norm_of_ne_zero (neg_ne_zero.2 one_ne_zero), Complex.norm_natCast]
        _ = (Fintype.card F : ℝ) := one_mul _
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]

theorem norm_quadGaussSum_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {χ : AddChar F ℂ} (hχ : χ ≠ 1) :
    ‖quadGaussSum χ 1‖ = Real.sqrt (Fintype.card F : ℝ) := by
  simpa using norm_quadGaussSum hF hχ (1 : F)

/-- Evaluation of the 1D quadratic exponential sum `∑ x : F, χ (a * x ^ 2 + b * x)` for `a ≠ 0`
in odd characteristic with nontrivial additive character `χ`. -/
theorem sum_addChar_quadratic_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {χ : AddChar F ℂ} (hχ : χ ≠ 1) {a : F} (ha : a ≠ 0) (b : F) :
    ∑ x : F, χ (a * x ^ 2 + b * x) =
      quadGaussSum χ 1 * quadCharC F a * χ (b ^ 2 / (-4 * a)) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by ring
    rw [this]
    exact mul_ne_zero h2 h2
  have h4a : (-4 * a : F) ≠ 0 := mul_ne_zero (neg_ne_zero.2 h4) ha
  have h2a : (2 * a : F) ≠ 0 := mul_ne_zero h2 ha
  have hsq_comp : ∀ x : F, a * x ^ 2 + b * x = a * (x + b / (2 * a)) ^ 2 + b ^ 2 / (-4 * a) := by
    intro x
    field_simp [h2a, h4a]
    ring
  have hshift : (∑ x : F, χ (a * x ^ 2 + b * x)) =
      χ (b ^ 2 / (-4 * a)) * ∑ u : F, χ (a * u ^ 2) := by
    simp_rw [hsq_comp, AddChar.map_add_eq_mul, mul_comm _ (χ (b ^ 2 / (-4 * a))),
      ← Finset.mul_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.addRight (b / (2 * a))) fun u ↦ χ (a * u ^ 2)
  have hquad_sum : ∑ u : F, χ (a * u ^ 2) = quadGaussSum χ a := by
    have hfib : ∑ u : F, χ (a * u ^ 2) =
        ∑ y : F, (quadraticChar F y + 1 : ℤ) • χ (a * y) := by
      have hcard : ∀ y : F, ({x : F | x ^ 2 = y}.toFinset.card : ℂ) =
          (quadraticChar F y + 1 : ℂ) := fun y ↦ by
        exact_mod_cast quadraticChar_card_sqrts hF y
      calc ∑ u : F, χ (a * u ^ 2)
          = ∑ y : F, ∑ u ∈ Finset.univ.filter (fun u : F ↦ u ^ 2 = y), χ (a * y) := by
            rw [← Finset.sum_fiberwise Finset.univ (fun u : F ↦ u ^ 2) (fun u ↦ χ (a * u ^ 2))]
            refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun u hu ↦ ?_
            rw [(Finset.mem_filter.1 hu).2]
        _ = ∑ y : F, (({x : F | x ^ 2 = y}.toFinset.card : ℕ) : ℂ) * χ (a * y) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            congr 2
            simp [Set.toFinset_ofPred]
        _ = ∑ y : F, (quadraticChar F y + 1 : ℂ) * χ (a * y) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [hcard y]
        _ = ∑ y : F, (quadraticChar F y + 1 : ℤ) • χ (a * y) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            simp [zsmul_eq_mul]
    rw [hfib]
    have hsplit : (∑ y : F, (quadraticChar F y + 1 : ℤ) • χ (a * y)) =
        (∑ y : F, quadCharC F y * χ (a * y)) + ∑ y : F, χ (a * y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, quadCharC_apply, add_mul, one_mul]
    have hvanish : ∑ y : F, χ (a * y) = 0 := by
      have hprim : (χ.mulShift a) ≠ 1 := (isPrimitive_of_ne_one hχ) ha
      simpa [AddChar.mulShift_apply] using AddChar.sum_eq_zero_of_ne_one hprim
    rw [hsplit, hvanish, add_zero, quadGaussSum_eq_gaussSum, gaussSum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [AddChar.mulShift_apply, mul_comm a y]
  rw [hshift, hquad_sum, quadGaussSum_eq_mul χ ha]
  ring

/-! ### 2. Fourier Transform and Cardinality of Nondegenerate Diagonal Quadrics -/

private theorem three_le_card_of_ringChar_ne_two {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) : (3 : ℝ) ≤ Fintype.card F := by
  have hp := FiniteField.odd_card_of_char_ne_two hF
  have hgt1 : 1 < Fintype.card F := Fintype.one_lt_card
  have : 3 ≤ Fintype.card F := by omega
  exact_mod_cast this

private theorem addChar_map_sum {R R' ι : Type*} [AddCommMonoid R] [CommMonoid R']
    (χ : AddChar R R') (s : Finset ι) (f : ι → R) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.prod_insert has, AddChar.map_add_eq_mul, ih]

/-- Exact evaluation of `surfaceInvFourier χ (diagQuadric a) m` in even dimension `2 ≤ d`
(Lemma 2.1 `\label{Fdecay}`). -/
theorem surfaceInvFourier_diagQuadric {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {χ : AddChar F ℂ} (hχ : χ ≠ 1) {d : ℕ} (hd : Even d) (hd2 : 2 ≤ d)
    {a : Fin d → F} (ha : ∀ i, a i ≠ 0) (m : Fin d → F) :
    surfaceInvFourier χ (diagQuadric a) m =
      ((deltaZero m * (Fintype.card F : ℂ) ^ (d - 1) : ℂ) +
        quadGaussSum χ 1 ^ d * quadCharC F (∏ i : Fin d, a i) *
          by
            classical
            exact if m ∈ dualDiagQuadric a then 1 - (Fintype.card F : ℂ)⁻¹
              else -(Fintype.card F : ℂ)⁻¹) / ((diagQuadric a).ncard : ℂ) := by
  classical
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by ring
    rw [this]
    exact mul_ne_zero h2 h2
  have hneg4 : (-4 : F) ≠ 0 := neg_ne_zero.2 h4
  have hq0 : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [surfaceInvFourier_apply, div_eq_inv_mul]
  congr 1
  have hind : (∑ x : Fin d → F, (diagQuadric a).indicator (fun x ↦ χ (m ⬝ᵥ x)) x) =
      (Fintype.card F : ℂ)⁻¹ *
        ∑ x : Fin d → F, ∑ s : F, χ (s * ∑ i : Fin d, a i * x i ^ 2) * χ (m ⬝ᵥ x) := by
    have hpt : ∀ x : Fin d → F,
        (diagQuadric a).indicator (fun x ↦ χ (m ⬝ᵥ x)) x =
          (Fintype.card F : ℂ)⁻¹ *
            ∑ s : F, χ (s * ∑ i : Fin d, a i * x i ^ 2) * χ (m ⬝ᵥ x) := by
      intro x
      by_cases hx : x ∈ diagQuadric a
      · have hx0 : ∑ i : Fin d, a i * x i ^ 2 = 0 := mem_diagQuadric.1 hx
        rw [Set.indicator_of_mem hx, ← Finset.sum_mul]
        simp only [hx0, mul_zero, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
          nsmul_one]
        rw [← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
      · have hx0 : ∑ i : Fin d, a i * x i ^ 2 ≠ 0 := mt mem_diagQuadric.2 hx
        rw [Set.indicator_of_notMem hx]
        have hprim : χ.mulShift (∑ i : Fin d, a i * x i ^ 2) ≠ 1 :=
          (isPrimitive_of_ne_one hχ) hx0
        have hs0 : (∑ s : F, χ (s * ∑ i : Fin d, a i * x i ^ 2)) = 0 := by
          have h := AddChar.sum_eq_zero_of_ne_one hprim
          have hcongr : (∑ s : F, χ (s * ∑ i : Fin d, a i * x i ^ 2)) =
              ∑ s : F, (χ.mulShift (∑ i : Fin d, a i * x i ^ 2)) s := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp [AddChar.mulShift_apply, mul_comm s]
          rw [hcongr, h]
        rw [← Finset.sum_mul, hs0, zero_mul, mul_zero]
    simp_rw [hpt, ← Finset.mul_sum]
  rw [hind, Finset.sum_comm, ← Finset.sum_compl_add_sum (s := ({0} : Finset F))]
  have hs_zero : (∑ x ∈ ({0} : Finset F),
      ∑ x_1 : Fin d → F, χ (x * ∑ i : Fin d, a i * x_1 i ^ 2) * χ (m ⬝ᵥ x_1)) =
      deltaZero m * (Fintype.card F : ℂ) ^ d := by
    simp_rw [Finset.sum_singleton, zero_mul, AddChar.map_zero_eq_one, one_mul]
    exact sum_addChar_dotProduct_eq hχ m
  have hprod_split : ∀ s : F, s ≠ 0 →
      (∑ x : Fin d → F, χ (s * ∑ i : Fin d, a i * x i ^ 2) * χ (m ⬝ᵥ x)) =
        quadGaussSum χ 1 ^ d * quadCharC F (∏ i : Fin d, a i) *
          χ ((∑ i : Fin d, m i ^ 2 / a i) / (-4 * s)) := by
    intro s hs
    have hfactor : ∀ x : Fin d → F,
        χ (s * ∑ i : Fin d, a i * x i ^ 2) * χ (m ⬝ᵥ x) =
          ∏ i : Fin d, χ (s * a i * x i ^ 2 + m i * x i) := by
      intro x
      rw [← AddChar.map_add_eq_mul, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib,
        addChar_map_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 1
      ring
    simp_rw [hfactor, ← Fintype.prod_sum (fun i (xi : F) ↦ χ (s * a i * xi ^ 2 + m i * xi))]
    have h1d : ∀ i : Fin d,
        (∑ xi : F, χ (s * a i * xi ^ 2 + m i * xi)) =
          quadGaussSum χ 1 * quadCharC F s * quadCharC F (a i) *
            χ (m i ^ 2 / (-4 * s * a i)) := fun i ↦ by
      rw [sum_addChar_quadratic_eq hF hχ (mul_ne_zero hs (ha i)) (m i), map_mul]
      have hdiv_eq : m i ^ 2 / (-4 * (s * a i)) = m i ^ 2 / (-4 * s * a i) := by ring
      rw [hdiv_eq]
      ring
    simp_rw [h1d]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      quadCharC_even_pow_of_ne_zero hd hs, mul_one, ← map_prod, ← addChar_map_sum]
    congr 1
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hai : a i ≠ 0 := ha i
    field_simp [hneg4, hs, hai]
  have hs_ne : (∑ s ∈ ({0}ᶜ : Finset F),
      ∑ x : Fin d → F, χ (s * ∑ i : Fin d, a i * x i ^ 2) * χ (m ⬝ᵥ x)) =
      quadGaussSum χ 1 ^ d * quadCharC F (∏ i : Fin d, a i) *
        if m ∈ dualDiagQuadric a then (Fintype.card F : ℂ) - 1 else -1 := by
    have hcong : (∑ s ∈ ({0}ᶜ : Finset F),
        ∑ x : Fin d → F, χ (s * ∑ i : Fin d, a i * x i ^ 2) * χ (m ⬝ᵥ x)) =
        ∑ s ∈ ({0}ᶜ : Finset F),
          quadGaussSum χ 1 ^ d * quadCharC F (∏ i : Fin d, a i) *
            χ ((∑ i : Fin d, m i ^ 2 / a i) / (-4 * s)) :=
      Finset.sum_congr rfl fun s hs ↦ hprod_split s (by simpa using hs)
    rw [hcong, ← Finset.mul_sum]
    congr 1
    by_cases hm : m ∈ dualDiagQuadric a
    · rw [ite_eq_left_iff.2 fun h ↦ absurd hm h]
      have hm0 : ∑ i : Fin d, m i ^ 2 / a i = 0 := mem_dualDiagQuadric.1 hm
      simp_rw [hm0, zero_div, AddChar.map_zero_eq_one, Finset.sum_const,
        Finset.card_compl, Finset.card_singleton, nsmul_one]
      have hcard_pos : 1 ≤ Fintype.card F := Fintype.card_pos
      rw [Nat.cast_sub hcard_pos, Nat.cast_one]
    · rw [ite_eq_right_iff.2 fun h ↦ absurd h hm]
      have hm0 : ∑ i : Fin d, m i ^ 2 / a i ≠ 0 := mt mem_dualDiagQuadric.2 hm
      let α : F := (∑ i : Fin d, m i ^ 2 / a i) / (-4)
      have hα : α ≠ 0 := div_ne_zero hm0 hneg4
      let e : F ≃ F :=
        { toFun := fun s ↦ α * s⁻¹
          invFun := fun t ↦ α * t⁻¹
          left_inv := fun s ↦ by
            by_cases hs : s = 0
            · simp [hs]
            · field_simp [hα, hs]
          right_inv := fun t ↦ by
            by_cases ht : t = 0
            · simp [ht]
            · field_simp [hα, ht] }
      have he0 : e 0 = 0 := by simp [e]
      have he_bij : ∀ s ∈ ({0}ᶜ : Finset F), e s ∈ ({0}ᶜ : Finset F) := by
        intro s hs
        have hs0 : s ≠ 0 := by simpa using hs
        simp only [Finset.mem_compl, Finset.mem_singleton]
        intro h0
        apply hs0
        have he1 : e s = α * s⁻¹ := rfl
        rw [he1] at h0
        exact (mul_eq_zero.1 h0).elim (fun h ↦ absurd h hα) inv_eq_zero.1
      have hreidx : (∑ s ∈ ({0}ᶜ : Finset F), χ ((∑ i : Fin d, m i ^ 2 / a i) / (-4 * s))) =
          ∑ t ∈ ({0}ᶜ : Finset F), χ t := by
        refine Finset.sum_bij (fun s _ ↦ e s) he_bij ?_ ?_ ?_
        · intro s₁ _ s₂ _ h
          exact e.injective h
        · intro t ht
          refine ⟨e.symm t, ?_, e.apply_symm_apply t⟩
          have ht0 : t ≠ 0 := by simpa using ht
          simp only [Finset.mem_compl, Finset.mem_singleton]
          intro h0
          apply ht0
          calc t = e (e.symm t) := (e.apply_symm_apply t).symm
            _ = e 0 := by rw [h0]
            _ = 0 := he0
        · intro s _
          congr 1
          dsimp [e, α]
          rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
          ring
      rw [hreidx]
      have htot := AddChar.sum_eq_zero_of_ne_one hχ
      rw [← Finset.sum_compl_add_sum (s := ({0} : Finset F))] at htot
      simp only [Finset.sum_singleton, AddChar.map_zero_eq_one] at htot
      exact eq_neg_of_add_eq_zero_left htot
  rw [hs_ne, hs_zero]
  have hd_eq : (Fintype.card F : ℂ) ^ d =
      (Fintype.card F : ℂ) * (Fintype.card F : ℂ) ^ (d - 1) := by
    have hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 2) hd2
    rw [← pow_succ', Nat.sub_add_cancel hd1]
  rw [hd_eq]
  by_cases hm : m ∈ dualDiagQuadric a
  · rw [ite_eq_left_iff.2 fun h ↦ absurd hm h]
    have hite2 : (if m ∈ dualDiagQuadric a then (1 : ℂ) - (Fintype.card F : ℂ)⁻¹
        else -(Fintype.card F : ℂ)⁻¹) = 1 - (Fintype.card F : ℂ)⁻¹ :=
      ite_eq_left_iff.2 fun h ↦ absurd hm h
    rw [hite2]
    calc (Fintype.card F : ℂ)⁻¹ *
          (quadGaussSum χ 1 ^ d * quadCharC F (∏ i, a i) * ((Fintype.card F : ℂ) - 1) +
            deltaZero m * ((Fintype.card F : ℂ) * (Fintype.card F : ℂ) ^ (d - 1)))
        = deltaZero m * (Fintype.card F : ℂ) ^ (d - 1) * ((Fintype.card F : ℂ)⁻¹ *
            (Fintype.card F : ℂ)) +
          quadGaussSum χ 1 ^ d * quadCharC F (∏ i, a i) *
            ((Fintype.card F : ℂ)⁻¹ * ((Fintype.card F : ℂ) - 1)) := by ring
      _ = deltaZero m * (Fintype.card F : ℂ) ^ (d - 1) +
          quadGaussSum χ 1 ^ d * quadCharC F (∏ i, a i) * (1 - (Fintype.card F : ℂ)⁻¹) := by
          rw [inv_mul_cancel₀ hq0, mul_one, mul_sub, inv_mul_cancel₀ hq0, mul_one]
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hm]
    have hite2 : (if m ∈ dualDiagQuadric a then (1 : ℂ) - (Fintype.card F : ℂ)⁻¹
        else -(Fintype.card F : ℂ)⁻¹) = -(Fintype.card F : ℂ)⁻¹ :=
      ite_eq_right_iff.2 fun h ↦ absurd h hm
    rw [hite2]
    calc (Fintype.card F : ℂ)⁻¹ *
          (quadGaussSum χ 1 ^ d * quadCharC F (∏ i, a i) * (-1) +
            deltaZero m * ((Fintype.card F : ℂ) * (Fintype.card F : ℂ) ^ (d - 1)))
        = deltaZero m * (Fintype.card F : ℂ) ^ (d - 1) * ((Fintype.card F : ℂ)⁻¹ *
            (Fintype.card F : ℂ)) +
          quadGaussSum χ 1 ^ d * quadCharC F (∏ i, a i) * (-(Fintype.card F : ℂ)⁻¹) := by ring
      _ = deltaZero m * (Fintype.card F : ℂ) ^ (d - 1) +
          quadGaussSum χ 1 ^ d * quadCharC F (∏ i, a i) * (-(Fintype.card F : ℂ)⁻¹) := by
          rw [inv_mul_cancel₀ hq0, mul_one]

/-- Exact cardinality of `diagQuadric a` in even dimension `2 ≤ d` (Corollary 2.2 `\label{sizeS}`).
-/
theorem card_diagQuadric_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {χ : AddChar F ℂ} (hχ : χ ≠ 1) {d : ℕ} (hd : Even d) (hd2 : 2 ≤ d)
    {a : Fin d → F} (ha : ∀ i, a i ≠ 0) :
    ((diagQuadric a).ncard : ℂ) =
      (Fintype.card F : ℂ) ^ (d - 1) +
        quadGaussSum χ 1 ^ d * (1 - (Fintype.card F : ℂ)⁻¹) * quadCharC F (∏ i : Fin d, a i) := by
  classical
  have h1 := surfaceInvFourier_diagQuadric hF hχ hd hd2 ha 0
  rw [surfaceInvFourier_zero χ (diagQuadric_nonempty a)] at h1
  have h0_mem : (0 : Fin d → F) ∈ dualDiagQuadric a := by simp
  have hcard_pos : 0 < (diagQuadric a).ncard := ncard_diagQuadric_pos a
  have hcard_ne : ((diagQuadric a).ncard : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hcard_pos.ne'
  have hite : (if (0 : Fin d → F) ∈ dualDiagQuadric a then (1 : ℂ) - (Fintype.card F : ℂ)⁻¹
      else -(Fintype.card F : ℂ)⁻¹) = 1 - (Fintype.card F : ℂ)⁻¹ :=
    ite_eq_left_iff.2 fun h ↦ absurd h0_mem h
  rw [hite, deltaZero_zero, one_mul] at h1
  have h2 := (eq_div_iff hcard_ne).1 h1
  calc ((diagQuadric a).ncard : ℂ)
      = 1 * ((diagQuadric a).ncard : ℂ) := (one_mul _).symm
    _ = ((Fintype.card F : ℂ) ^ (d - 1) +
        quadGaussSum χ 1 ^ d * quadCharC F (∏ i : Fin d, a i) *
          (1 - (Fintype.card F : ℂ)⁻¹)) := by rw [← h2]
    _ = _ := by ring

/-- Upper and lower cardinality bounds for `diagQuadric a` when `4 ≤ d` is even:
`q^{d-1} / 2 ≤ |S| ≤ 2 q^{d-1}` (Corollary 2.2 `\label{sizeS}`). -/
theorem card_diagQuadric_bounds {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    {d : ℕ} (hd : Even d) (hd4 : 4 ≤ d) {a : Fin d → F} (ha : ∀ i, a i ≠ 0) :
    (Fintype.card F : ℝ) ^ (d - 1) / 2 ≤ ((diagQuadric a).ncard : ℝ) ∧
      ((diagQuadric a).ncard : ℝ) ≤ 2 * (Fintype.card F : ℝ) ^ (d - 1) := by
  classical
  let χ : AddChar F ℂ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hχ : χ ≠ 1 := by
    intro h1
    have hprim := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
    have hm1 := hprim one_ne_zero
    have hm2 : χ.mulShift (1 : F) = 1 := by
      ext x
      simp [h1]
    exact hm1 hm2
  have hd2 : 2 ≤ d := le_trans (by decide : 2 ≤ 4) hd4
  have hcard := card_diagQuadric_eq hF hχ hd hd2 ha
  have hq3 : (3 : ℝ) ≤ Fintype.card F := three_le_card_of_ringChar_ne_two hF
  have hq_pos : (0 : ℝ) < Fintype.card F := by linarith
  have hprod_ne : (∏ i : Fin d, a i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ ha i
  have hGauss : ‖quadGaussSum χ 1 ^ d‖ = (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) := by
    rw [norm_pow, norm_quadGaussSum_one hF hχ, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast _ d, ← Real.rpow_mul hq_pos.le]
    congr 1
    ring
  have herr : ‖quadGaussSum χ 1 ^ d * (1 - (Fintype.card F : ℂ)⁻¹) *
      quadCharC F (∏ i : Fin d, a i)‖ ≤ (Fintype.card F : ℝ) ^ (d - 1) / 2 := by
    rw [norm_mul, norm_mul, hGauss, quadCharC_norm_of_ne_zero hprod_ne, mul_one]
    have h1q : ‖(1 : ℂ) - (Fintype.card F : ℂ)⁻¹‖ ≤ 1 := by
      have hreal : (1 : ℂ) - (Fintype.card F : ℂ)⁻¹ =
          (((1 : ℝ) - (Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hreal, Complex.norm_real, Real.norm_of_nonneg]
      · linarith [inv_pos.2 hq_pos]
      · have : (Fintype.card F : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        linarith
    have hpow : (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) ≤ (Fintype.card F : ℝ) ^ (d - 1) / 2 := by
      have hd_sub : (d : ℝ) / 2 + 1 ≤ ((d - 1 : ℕ) : ℝ) := by
        have : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        rw [this]
        have hd_real : (4 : ℝ) ≤ d := by exact_mod_cast hd4
        linarith
      calc (Fintype.card F : ℝ) ^ ((d : ℝ) / 2)
          = (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * 1 := (mul_one _).symm
        _ ≤ (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * ((Fintype.card F : ℝ) / 2) := by
            gcongr
            linarith
        _ = (Fintype.card F : ℝ) ^ ((d : ℝ) / 2 + 1) / 2 := by
            rw [Real.rpow_add hq_pos, Real.rpow_one]
            ring
        _ ≤ (Fintype.card F : ℝ) ^ ((d - 1 : ℕ) : ℝ) / 2 := by
            gcongr
            linarith
        _ = (Fintype.card F : ℝ) ^ (d - 1) / 2 := by rw [Real.rpow_natCast]
    calc (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * ‖(1 : ℂ) - (Fintype.card F : ℂ)⁻¹‖
        ≤ (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * 1 := by gcongr
      _ = (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) := mul_one _
      _ ≤ (Fintype.card F : ℝ) ^ (d - 1) / 2 := hpow
  have hreal_diff : ((diagQuadric a).ncard : ℝ) - (Fintype.card F : ℝ) ^ (d - 1) =
      (((diagQuadric a).ncard : ℂ) - (Fintype.card F : ℂ) ^ (d - 1)).re := by
    norm_cast
  have hdiff_abs : |((diagQuadric a).ncard : ℝ) - (Fintype.card F : ℝ) ^ (d - 1)| ≤
      (Fintype.card F : ℝ) ^ (d - 1) / 2 := by
    rw [hreal_diff]
    refine (Complex.abs_re_le_norm _).trans ?_
    have hsub : ((diagQuadric a).ncard : ℂ) - (Fintype.card F : ℂ) ^ (d - 1) =
        quadGaussSum χ 1 ^ d * (1 - (Fintype.card F : ℂ)⁻¹) * quadCharC F (∏ i : Fin d, a i) := by
      rw [hcard]
      ring
    rw [hsub]
    exact herr
  rw [abs_sub_le_iff] at hdiff_abs
  constructor <;> linarith

/-- Explicit Fourier decay estimates for `surfaceInvFourier χ (diagQuadric a) m` when `4 ≤ d` is
even (Corollary 2.2 `\label{evendecay}` and Remark 2.3 `\label{ko}`). -/
theorem norm_surfaceInvFourier_ne_zero_le {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {d : ℕ} (hd : Even d) (hd4 : 4 ≤ d) {a : Fin d → F}
    (ha : ∀ i, a i ≠ 0) {m : Fin d → F} (hm : m ≠ 0) :
    ‖surfaceInvFourier χ (diagQuadric a) m‖ ≤
      by
        classical
        exact if m ∈ dualDiagQuadric a then
          2 * (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 2) / 2))
        else
          2 * (Fintype.card F : ℝ) ^ (-((d : ℝ) / 2)) := by
  classical
  have hd2 : 2 ≤ d := le_trans (by decide : 2 ≤ 4) hd4
  have hcard_bounds := card_diagQuadric_bounds hF hd hd4 ha
  have hq3 : (3 : ℝ) ≤ Fintype.card F := three_le_card_of_ringChar_ne_two hF
  have hq_pos : (0 : ℝ) < Fintype.card F := by linarith
  have hcard_pos : (0 : ℝ) < ((diagQuadric a).ncard : ℝ) := by
    exact_mod_cast ncard_diagQuadric_pos a
  have hinv_card : ((diagQuadric a).ncard : ℝ)⁻¹ ≤ 2 * (Fintype.card F : ℝ) ^ (-(d - 1 : ℝ)) := by
    have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hlb : (Fintype.card F : ℝ) ^ (d - 1) / 2 ≤ ((diagQuadric a).ncard : ℝ) := hcard_bounds.1
    rw [Real.rpow_neg hq_pos.le, ← hsub, Real.rpow_natCast]
    have hpow_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (d - 1) := by positivity
    rw [inv_le_iff_one_le_mul₀ hcard_pos]
    nlinarith [mul_inv_cancel₀ hpow_pos.ne']
  have hformula := surfaceInvFourier_diagQuadric hF hχ hd hd2 ha m
  rw [deltaZero_of_ne hm, zero_mul, zero_add] at hformula
  have hprod_ne : (∏ i : Fin d, a i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ ha i
  have hGauss : ‖quadGaussSum χ 1 ^ d‖ = (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) := by
    rw [norm_pow, norm_quadGaussSum_one hF hχ, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast _ d, ← Real.rpow_mul hq_pos.le]
    congr 1
    ring
  rw [hformula, norm_div, Complex.norm_natCast, div_eq_mul_inv, norm_mul, norm_mul, hGauss,
    quadCharC_norm_of_ne_zero hprod_ne, mul_one]
  by_cases hdual : m ∈ dualDiagQuadric a
  · simp only [hdual, ↓reduceIte]
    have h1q : ‖(1 : ℂ) - (Fintype.card F : ℂ)⁻¹‖ ≤ 1 := by
      have hreal : (1 : ℂ) - (Fintype.card F : ℂ)⁻¹ =
          (((1 : ℝ) - (Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hreal, Complex.norm_real, Real.norm_of_nonneg]
      · linarith [inv_pos.2 hq_pos]
      · have : (Fintype.card F : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        linarith
    calc (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * ‖(1 : ℂ) - (Fintype.card F : ℂ)⁻¹‖ *
          ((diagQuadric a).ncard : ℝ)⁻¹
        ≤ (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * 1 *
            (2 * (Fintype.card F : ℝ) ^ (-(d - 1 : ℝ))) := by
          gcongr
      _ = 2 * ((Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * (Fintype.card F : ℝ) ^ (-(d - 1 : ℝ))) := by
          ring
      _ = 2 * (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 2) / 2)) := by
          rw [← Real.rpow_add hq_pos]
          congr 2
          ring
  · simp only [hdual, ↓reduceIte]
    have hqinv : ‖(-(Fintype.card F : ℂ)⁻¹)‖ = (Fintype.card F : ℝ) ^ (-1 : ℝ) := by
      rw [norm_neg, norm_inv, Complex.norm_natCast, Real.rpow_neg_one]
    rw [hqinv]
    calc (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * (Fintype.card F : ℝ) ^ (-1 : ℝ) *
          ((diagQuadric a).ncard : ℝ)⁻¹
        ≤ (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * (Fintype.card F : ℝ) ^ (-1 : ℝ) *
            (2 * (Fintype.card F : ℝ) ^ (-(d - 1 : ℝ))) := by
          gcongr
      _ = 2 * ((Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * (Fintype.card F : ℝ) ^ (-1 : ℝ) *
            (Fintype.card F : ℝ) ^ (-(d - 1 : ℝ))) := by ring
      _ = 2 * (Fintype.card F : ℝ) ^ (-((d : ℝ) / 2)) := by
          rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
          congr 2
          ring

/-- Matching lower Fourier decay bound for `surfaceInvFourier χ (diagQuadric a) m` when `4 ≤ d` is
even (Corollary 2.2 `\label{evendecay}`): `(1 / 3) q ^ (-(d - 2) / 2)` on
`dualDiagQuadric a \ {0}` and `(1 / 2) q ^ (-d / 2)` outside `dualDiagQuadric a`. -/
theorem le_norm_surfaceInvFourier_ne_zero {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {χ : AddChar F ℂ} (hχ : χ ≠ 1) {d : ℕ} (hd : Even d) (hd4 : 4 ≤ d)
    {a : Fin d → F} (ha : ∀ i, a i ≠ 0) {m : Fin d → F} (hm : m ≠ 0) :
    (by
        classical
        exact if m ∈ dualDiagQuadric a then
          (1 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 2) / 2))
        else
          (1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (-((d : ℝ) / 2))) ≤
      ‖surfaceInvFourier χ (diagQuadric a) m‖ := by
  classical
  have hd2 : 2 ≤ d := le_trans (by decide : 2 ≤ 4) hd4
  have hcard_bounds := card_diagQuadric_bounds hF hd hd4 ha
  have hq3 : (3 : ℝ) ≤ Fintype.card F := three_le_card_of_ringChar_ne_two hF
  have hq_pos : (0 : ℝ) < Fintype.card F := by linarith
  have hcard_pos : (0 : ℝ) < ((diagQuadric a).ncard : ℝ) := by
    exact_mod_cast ncard_diagQuadric_pos a
  have hinv_card : (1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (-(d - 1 : ℝ)) ≤
      ((diagQuadric a).ncard : ℝ)⁻¹ := by
    have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hub : ((diagQuadric a).ncard : ℝ) ≤ 2 * (Fintype.card F : ℝ) ^ (d - 1) := hcard_bounds.2
    rw [Real.rpow_neg hq_pos.le, ← hsub, Real.rpow_natCast]
    rw [show (1 / 2 : ℝ) * ((Fintype.card F : ℝ) ^ (d - 1))⁻¹ =
        (2 * (Fintype.card F : ℝ) ^ (d - 1))⁻¹ by ring]
    exact inv_anti₀ hcard_pos hub
  have hformula := surfaceInvFourier_diagQuadric hF hχ hd hd2 ha m
  rw [deltaZero_of_ne hm, zero_mul, zero_add] at hformula
  have hprod_ne : (∏ i : Fin d, a i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ ha i
  have hGauss : ‖quadGaussSum χ 1 ^ d‖ = (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) := by
    rw [norm_pow, norm_quadGaussSum_one hF hχ, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast _ d, ← Real.rpow_mul hq_pos.le]
    congr 1
    ring
  rw [hformula, norm_div, Complex.norm_natCast, div_eq_mul_inv, norm_mul, norm_mul, hGauss,
    quadCharC_norm_of_ne_zero hprod_ne, mul_one]
  by_cases hdual : m ∈ dualDiagQuadric a
  · simp only [hdual, ↓reduceIte]
    have h1q : (2 / 3 : ℝ) ≤ ‖(1 : ℂ) - (Fintype.card F : ℂ)⁻¹‖ := by
      have hreal : (1 : ℂ) - (Fintype.card F : ℂ)⁻¹ =
          (((1 : ℝ) - (Fintype.card F : ℝ)⁻¹ : ℝ) : ℂ) := by
        push_cast; rfl
      have hinv3 : (Fintype.card F : ℝ)⁻¹ ≤ 1 / 3 := by
        rw [inv_le_iff_one_le_mul₀ hq_pos]
        linarith
      rw [hreal, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hexp : (d : ℝ) / 2 + -(d - 1 : ℝ) = -(((d : ℝ) - 2) / 2) := by ring
    calc (1 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 2) / 2))
        = (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * (2 / 3) *
            ((1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (-(d - 1 : ℝ))) := by
          rw [← hexp, Real.rpow_add hq_pos]
          ring
      _ ≤ (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * ‖(1 : ℂ) - (Fintype.card F : ℂ)⁻¹‖ *
            ((diagQuadric a).ncard : ℝ)⁻¹ := by
          gcongr
  · simp only [hdual, ↓reduceIte]
    have hqinv : ‖(-(Fintype.card F : ℂ)⁻¹)‖ = (Fintype.card F : ℝ) ^ (-1 : ℝ) := by
      rw [norm_neg, norm_inv, Complex.norm_natCast, Real.rpow_neg_one]
    rw [hqinv]
    have hexp : (d : ℝ) / 2 + (-1 : ℝ) + -(d - 1 : ℝ) = -((d : ℝ) / 2) := by ring
    calc (1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (-((d : ℝ) / 2))
        = (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * (Fintype.card F : ℝ) ^ (-1 : ℝ) *
            ((1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (-(d - 1 : ℝ))) := by
          rw [← hexp, Real.rpow_add hq_pos, Real.rpow_add hq_pos]
          ring
      _ ≤ (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) * (Fintype.card F : ℝ) ^ (-1 : ℝ) *
            ((diagQuadric a).ncard : ℝ)⁻¹ := by
          gcongr

/-- Two-sided Fourier decay bounds for `surfaceInvFourier χ (diagQuadric a) m` when `4 ≤ d` is
even (Corollary 2.2 `\label{evendecay}` and Remark 2.3 `\label{ko}`):
`(1 / 3) q ^ (-(d - 2) / 2) ≤ ‖(dσ)^∨(m)‖ ≤ 2 q ^ (-(d - 2) / 2)` for `m ≠ 0` on
`dualDiagQuadric a`, and `(1 / 2) q ^ (-d / 2) ≤ ‖(dσ)^∨(m)‖ ≤ 2 q ^ (-d / 2)` outside
`dualDiagQuadric a`. -/
theorem norm_surfaceInvFourier_ne_zero_bounds {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {χ : AddChar F ℂ} (hχ : χ ≠ 1) {d : ℕ} (hd : Even d) (hd4 : 4 ≤ d)
    {a : Fin d → F} (ha : ∀ i, a i ≠ 0) {m : Fin d → F} (hm : m ≠ 0) :
    (by
        classical
        exact if m ∈ dualDiagQuadric a then
          (1 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 2) / 2))
        else
          (1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (-((d : ℝ) / 2))) ≤
        ‖surfaceInvFourier χ (diagQuadric a) m‖ ∧
      ‖surfaceInvFourier χ (diagQuadric a) m‖ ≤
        (by
          classical
          exact if m ∈ dualDiagQuadric a then
            2 * (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 2) / 2))
          else
            2 * (Fintype.card F : ℝ) ^ (-((d : ℝ) / 2))) :=
  ⟨le_norm_surfaceInvFourier_ne_zero hF hχ hd hd4 ha hm,
    norm_surfaceInvFourier_ne_zero_le hF hχ hd hd4 ha hm⟩

/-- Uniform Fourier decay bound on `bochnerRieszKernel χ (diagQuadric a) m` for `4 ≤ d` even. -/
theorem norm_bochnerRieszKernel_le {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {d : ℕ} (hd : Even d) (hd4 : 4 ≤ d) {a : Fin d → F}
    (ha : ∀ i, a i ≠ 0) (m : Fin d → F) :
    ‖bochnerRieszKernel χ (diagQuadric a) m‖ ≤
      by
        classical
        exact if m = 0 then 0
        else if m ∈ dualDiagQuadric a then 2 * (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 2) / 2))
        else 2 * (Fintype.card F : ℝ) ^ (-((d : ℝ) / 2)) := by
  classical
  by_cases hm : m = 0
  · subst hm
    simp only [bochnerRieszKernel_zero χ (diagQuadric_nonempty a), norm_zero, ↓reduceIte, le_rfl]
  · simp only [hm, ↓reduceIte]
    rw [bochnerRieszKernel_of_ne_zero χ (diagQuadric a) hm]
    simpa using norm_surfaceInvFourier_ne_zero_le hF hχ hd hd4 ha hm

/-- Uniform decay bound `‖∑ x ∈ diagQuadric a, χ (m ⬝ᵥ x)‖ ≤ 4 |F| ^ (d / 2)` for `m ≠ 0` and
even `4 ≤ d` (Remark 2.3 `\label{ko}`). -/
theorem norm_sum_diagQuadric_addChar_le {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {d : ℕ} (hd : Even d) (hd4 : 4 ≤ d) {a : Fin d → F}
    (ha : ∀ i, a i ≠ 0) {m : Fin d → F} (hm : m ≠ 0) :
    ‖∑ x : Fin d → F, (diagQuadric a).indicator (fun x ↦ χ (m ⬝ᵥ x)) x‖ ≤
      4 * (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) := by
  classical
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  have hq1 : (1 : ℝ) ≤ Fintype.card F := Nat.one_le_cast.2 Fintype.card_pos
  have hcard_ub := (card_diagQuadric_bounds hF hd hd4 ha).2
  have hcard_pos : (0 : ℝ) < ((diagQuadric a).ncard : ℝ) := by
    exact_mod_cast ncard_diagQuadric_pos a
  have hsurf := norm_surfaceInvFourier_ne_zero_le hF hχ hd hd4 ha hm
  have hsum_eq : ‖∑ x : Fin d → F, (diagQuadric a).indicator (fun x ↦ χ (m ⬝ᵥ x)) x‖ =
      ((diagQuadric a).ncard : ℝ) * ‖surfaceInvFourier χ (diagQuadric a) m‖ := by
    rw [surfaceInvFourier_apply, norm_mul, norm_inv, Complex.norm_natCast,
      ← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]
  have hfourier_le : ‖surfaceInvFourier χ (diagQuadric a) m‖ ≤
      2 * (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 2) / 2)) := by
    refine hsurf.trans ?_
    by_cases hdm : m ∈ dualDiagQuadric a
    · simp [hdm]
    · simp only [hdm, ↓reduceIte]
      have hexp : -((d : ℝ) / 2) ≤ -(((d : ℝ) - 2) / 2) := by linarith
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp) zero_le_two
  have hpow_eq : (Fintype.card F : ℝ) ^ (d - 1) * (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 2) / 2)) =
      (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) := by
    have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [← Real.rpow_natCast, hsub, ← Real.rpow_add hq_pos]
    congr 1
    ring
  calc ‖∑ x : Fin d → F, (diagQuadric a).indicator (fun x ↦ χ (m ⬝ᵥ x)) x‖
      = ((diagQuadric a).ncard : ℝ) * ‖surfaceInvFourier χ (diagQuadric a) m‖ := hsum_eq
    _ ≤ (2 * (Fintype.card F : ℝ) ^ (d - 1)) *
          (2 * (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 2) / 2))) := by
        gcongr
    _ = 4 * ((Fintype.card F : ℝ) ^ (d - 1) *
          (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 2) / 2))) := by ring
    _ = 4 * (Fintype.card F : ℝ) ^ ((d : ℝ) / 2) := by rw [hpow_eq]

end Papers.arxiv_1209_1220
