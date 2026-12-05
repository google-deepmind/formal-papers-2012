module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doowon Koh, "Averaging operators over
   nondegenerate quadratic surfaces in finite fields", arXiv:1209.1220v2,
   https://arxiv.org/abs/1209.1220v2. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Papers.arxiv_1209_1220.Defs
import TauCeti.InformationTheory.Coding.CharacterSum

/-!
# Discrete Fourier Transform and Bochner–Riesz Kernel over Finite Vector Spaces

This module defines the discrete Fourier transforms `physFourier`, `freqFourier`, and
`surfaceInvFourier`, the Kronecker delta `deltaZero`, and the finite-field Bochner–Riesz kernel
`bochnerRieszKernel`, together with Plancherel's identity, the Fourier decomposition of
`averagingOp`, and the `L^2` Bochner–Riesz multiplier identity, formalized under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_1209_1220.physFourier`, `Papers.arxiv_1209_1220.freqFourier`,
  `Papers.arxiv_1209_1220.surfaceInvFourier`, `Papers.arxiv_1209_1220.deltaZero`,
  `Papers.arxiv_1209_1220.bochnerRieszKernel`: discrete Fourier transforms and Bochner–Riesz
  kernel on `Fin d → F`.
* `Papers.arxiv_1209_1220.isPrimitive_of_ne_one`,
  `Papers.arxiv_1209_1220.plancherel_physFourier`: character primitivity and Plancherel's
  identity for `physFourier`.
* `Papers.arxiv_1209_1220.surfaceDensity_eq_freqFourier_bochnerRieszKernel_add_one`,
  `Papers.arxiv_1209_1220.averagingOp_eq_normConv_bochnerRiesz_add_one`: Bochner–Riesz
  decomposition of the averaging operator.
* `Papers.arxiv_1209_1220.lpNorm_normConv_bochnerRiesz_sq`: `L^2` Plancherel multiplier
  identity for convolution with the Bochner–Riesz kernel.

## Source correspondence

* Section 2 (lines 163–240): `physFourier`, `freqFourier`, `surfaceInvFourier`, `deltaZero`,
  `bochnerRieszKernel`, `plancherel_physFourier`,
  `surfaceDensity_eq_freqFourier_bochnerRieszKernel_add_one`,
  `averagingOp_eq_normConv_bochnerRiesz_add_one`, `lpNorm_normConv_bochnerRiesz_sq`.
-/

public section

open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_1209_1220

/-- Physical-to-frequency discrete Fourier transform
`f̂(m) = (|F| ^ d)⁻¹ ∑_x f(x) χ(-(x ⬝ᵥ m))`. -/
noncomputable def physFourier {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (χ : AddChar F ℂ) (f : (Fin d → F) → ℂ) (m : Fin d → F) : ℂ :=
  ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, f x * χ (-(x ⬝ᵥ m))

/-- Unfolds `physFourier`. -/
theorem physFourier_def {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (χ : AddChar F ℂ) (f : (Fin d → F) → ℂ) (m : Fin d → F) :
    physFourier χ f m = ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, f x * χ (-(x ⬝ᵥ m)) := by
  rfl

theorem physFourier_apply {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (χ : AddChar F ℂ) (f : (Fin d → F) → ℂ) (m : Fin d → F) :
    physFourier χ f m = ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, f x * χ (-(x ⬝ᵥ m)) := by
  rfl

/-- Frequency-to-physical discrete Fourier transform `Ĝ(x) = ∑_m G(m) χ(-(m ⬝ᵥ x))` with respect
to counting measure `dm`. -/
noncomputable def freqFourier {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (χ : AddChar F ℂ) (G : (Fin d → F) → ℂ) (x : Fin d → F) : ℂ :=
  ∑ m : Fin d → F, G m * χ (-(m ⬝ᵥ x))

/-- Unfolds `freqFourier`. -/
theorem freqFourier_def {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (χ : AddChar F ℂ) (G : (Fin d → F) → ℂ) (x : Fin d → F) :
    freqFourier χ G x = ∑ m : Fin d → F, G m * χ (-(m ⬝ᵥ x)) := by rfl

theorem freqFourier_apply {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (χ : AddChar F ℂ) (G : (Fin d → F) → ℂ) (x : Fin d → F) :
    freqFourier χ G x = ∑ m : Fin d → F, G m * χ (-(m ⬝ᵥ x)) := by rfl

/-- Inverse Fourier transform `(dσ)^∨(m) = (|S|)⁻¹ ∑_{x ∈ S} χ(m ⬝ᵥ x)` of the normalized surface
measure on `S ⊆ Fin d → F`. -/
noncomputable def surfaceInvFourier {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (χ : AddChar F ℂ) (S : Set (Fin d → F)) (m : Fin d → F) : ℂ :=
  (S.ncard : ℂ)⁻¹ * ∑ x : Fin d → F, S.indicator (fun x ↦ χ (m ⬝ᵥ x)) x

/-- Unfolds `surfaceInvFourier`. -/
theorem surfaceInvFourier_def {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (χ : AddChar F ℂ) (S : Set (Fin d → F)) (m : Fin d → F) :
    surfaceInvFourier χ S m =
      (S.ncard : ℂ)⁻¹ * ∑ x : Fin d → F, S.indicator (fun x ↦ χ (m ⬝ᵥ x)) x := by rfl

theorem surfaceInvFourier_apply {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (χ : AddChar F ℂ) (S : Set (Fin d → F)) (m : Fin d → F) :
    surfaceInvFourier χ S m =
      (S.ncard : ℂ)⁻¹ * ∑ x : Fin d → F, S.indicator (fun x ↦ χ (m ⬝ᵥ x)) x := by rfl

/-- Kronecker delta `δ_0` at the origin, taking value `1` at `0` and `0` elsewhere. -/
noncomputable def deltaZero {α : Type*} [Zero α] (m : α) : ℂ := by
  classical exact if m = 0 then 1 else 0

/-- Unfolds `deltaZero` under a decidable equality instance. -/
theorem deltaZero_def {α : Type*} [Zero α] [DecidableEq α] (m : α) :
    deltaZero m = if m = 0 then 1 else 0 := by
  unfold deltaZero
  split_ifs <;> rfl

@[simp, grind =]
theorem deltaZero_zero {α : Type*} [Zero α] : deltaZero (0 : α) = 1 := by
  classical simp [deltaZero_def]

theorem deltaZero_of_ne {α : Type*} [Zero α] {m : α} (hm : m ≠ 0) : deltaZero m = 0 := by
  classical simp [deltaZero_def, hm]

/-- The finite-field Bochner–Riesz kernel `K(m) = (dσ)^∨(m) - δ_0(m)` on `(Fin d → F, dm)`. -/
noncomputable def bochnerRieszKernel {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (χ : AddChar F ℂ) (S : Set (Fin d → F)) (m : Fin d → F) : ℂ :=
  surfaceInvFourier χ S m - deltaZero m

/-- Unfolds `bochnerRieszKernel`. -/
theorem bochnerRieszKernel_def {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (χ : AddChar F ℂ) (S : Set (Fin d → F)) (m : Fin d → F) :
    bochnerRieszKernel χ S m = surfaceInvFourier χ S m - deltaZero m := by rfl

theorem bochnerRieszKernel_apply {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (χ : AddChar F ℂ) (S : Set (Fin d → F)) (m : Fin d → F) :
    bochnerRieszKernel χ S m = surfaceInvFourier χ S m - deltaZero m := by rfl

/-- Over a field, every nontrivial complex-valued additive character is primitive. -/
theorem isPrimitive_of_ne_one {F : Type*} [Field F] {χ : AddChar F ℂ} (hχ : χ ≠ 1) :
    χ.IsPrimitive :=
  AddChar.IsPrimitive.of_ne_one hχ

/-- Character orthogonality on `Fin d → F`: `∑_x χ(m ⬝ᵥ x) = δ_0(m) |F| ^ d` for `χ ≠ 1`. -/
theorem sum_addChar_dotProduct_eq {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (m : Fin d → F) :
    ∑ x : Fin d → F, χ (m ⬝ᵥ x) = deltaZero m * (Fintype.card F : ℂ) ^ d := by
  classical
  rw [AddChar.sum_apply_dotProduct (isPrimitive_of_ne_one hχ) m, Fintype.card_fin, deltaZero_def]
  split_ifs <;> simp

private theorem conj_addChar_apply {F : Type*} [Field F] [Finite F] (χ : AddChar F ℂ) (a : F) :
    conj (χ a) = χ (-a) := by
  have hchar : 0 < ringChar F := (CharP.char_is_prime F (ringChar F)).pos
  have hn : ‖χ a‖ = 1 :=
    Complex.norm_eq_one_of_mem_rootsOfUnity (χ.val_mem_rootsOfUnity a hchar)
  have h1 : χ a * χ (-a) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have h2 : conj (χ a) * χ a = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, one_pow, Complex.ofReal_one]
  calc conj (χ a) = conj (χ a) * (χ a * χ (-a)) := by rw [h1, mul_one]
    _ = (conj (χ a) * χ a) * χ (-a) := by ring
    _ = χ (-a) := by rw [h2, one_mul]

/-- Plancherel's identity for `physFourier` on `Fin d → F`. -/
theorem plancherel_physFourier {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (f : (Fin d → F) → ℂ) :
    ∑ m : Fin d → F, ‖physFourier χ f m‖ ^ 2 =
      ((Fintype.card F : ℝ) ^ d)⁻¹ * ∑ x : Fin d → F, ‖f x‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * conj z := fun z ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  simp_rw [hnorm_sq, physFourier_apply]
  simp only [map_mul, map_inv₀, map_pow, map_natCast, map_sum, conj_addChar_apply]
  have hneg_simp : (∑ m : Fin d → F,
      (((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, f x * χ (-(x ⬝ᵥ m))) *
        (((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ y : Fin d → F, conj (f y) * χ (-(-(y ⬝ᵥ m))))) =
      (∑ m : Fin d → F,
        (((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, f x * χ (-(x ⬝ᵥ m))) *
          (((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ y : Fin d → F, conj (f y) * χ (y ⬝ᵥ m))) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 2
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [neg_neg]
  have hexpand : (∑ m : Fin d → F,
      (((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, f x * χ (-(x ⬝ᵥ m))) *
        (((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ y : Fin d → F, conj (f y) * χ (y ⬝ᵥ m))) =
      ((Fintype.card F : ℂ) ^ d)⁻¹ * ((Fintype.card F : ℂ) ^ d)⁻¹ *
        ∑ x : Fin d → F, ∑ y : Fin d → F, f x * conj (f y) *
          ∑ m : Fin d → F, χ ((y - x) ⬝ᵥ m) := by
    rw [Finset.mul_sum]
    have h1 : ∀ m : Fin d → F,
        (((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, f x * χ (-(x ⬝ᵥ m))) *
          (((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ y : Fin d → F, conj (f y) * χ (y ⬝ᵥ m)) =
        ((Fintype.card F : ℂ) ^ d)⁻¹ * ((Fintype.card F : ℂ) ^ d)⁻¹ *
          ∑ x : Fin d → F, ∑ y : Fin d → F, f x * conj (f y) * χ ((y - x) ⬝ᵥ m) := by
      intro m
      have hfactor : (((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, f x * χ (-(x ⬝ᵥ m))) *
          (((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ y : Fin d → F, conj (f y) * χ (y ⬝ᵥ m)) =
          ((Fintype.card F : ℂ) ^ d)⁻¹ * ((Fintype.card F : ℂ) ^ d)⁻¹ *
            ((∑ x : Fin d → F, f x * χ (-(x ⬝ᵥ m))) *
              ∑ y : Fin d → F, conj (f y) * χ (y ⬝ᵥ m)) := by ring
      rw [hfactor, Finset.sum_mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      have hdot : (y - x) ⬝ᵥ m = -(x ⬝ᵥ m) + y ⬝ᵥ m := by
        rw [sub_dotProduct]
        abel
      rw [hdot, AddChar.map_add_eq_mul]
      ring
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hneg_simp, hexpand]
  simp_rw [sum_addChar_dotProduct_eq hχ, deltaZero_def, sub_eq_zero]
  have hcard : ((Fintype.card F : ℂ) ^ d) ≠ 0 :=
    pow_ne_zero d (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, ← Finset.sum_mul]
  calc ((Fintype.card F : ℂ) ^ d)⁻¹ * ((Fintype.card F : ℂ) ^ d)⁻¹ *
        ((∑ x : Fin d → F, f x * conj (f x)) * (Fintype.card F : ℂ) ^ d)
      = ((Fintype.card F : ℂ) ^ d)⁻¹ *
        (((Fintype.card F : ℂ) ^ d)⁻¹ * (Fintype.card F : ℂ) ^ d) *
        ∑ x : Fin d → F, f x * conj (f x) := by ring
    _ = ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x : Fin d → F, f x * conj (f x) := by
        rw [inv_mul_cancel₀ hcard, mul_one]

/-- Plancherel's identity expressed in terms of `lpNorm f 2 (normCountMeasure F d) ^ 2`. -/
theorem plancherel_physFourier_eq_lpNorm_sq {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (f : (Fin d → F) → ℂ) :
    ∑ m : Fin d → F, ‖physFourier χ f m‖ ^ 2 =
      MeasureTheory.lpNorm f 2 (normCountMeasure F d) ^ 2 := by
  rw [plancherel_physFourier hχ, lpNorm_normCountMeasure_sq]

private theorem sum_indicator_one {α : Type*} [Fintype α] (V : Set α) :
    (∑ y : α, V.indicator (fun _ ↦ (1 : ℝ)) y) = (V.ncard : ℝ) := by
  classical
  have h : (∑ y : α, V.indicator (fun _ ↦ (1 : ℝ)) y) =
      ∑ y : α, if y ∈ V then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ V <;> simp [hy]
  rw [h, ← Finset.sum_filter, Finset.sum_const, nsmul_one,
    ← Set.ncard_coe_finset (Finset.univ.filter (· ∈ V))]
  congr 1
  simp [Finset.coe_filter]

theorem surfaceInvFourier_zero {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (χ : AddChar F ℂ) {S : Set (Fin d → F)} (hS : S.Nonempty) :
    surfaceInvFourier χ S 0 = 1 := by
  classical
  have hpos : 0 < S.ncard := (Set.ncard_pos).2 hS
  rw [surfaceInvFourier_apply]
  have hsum : (∑ x : Fin d → F, S.indicator (fun x ↦ χ (0 ⬝ᵥ x)) x) = (S.ncard : ℂ) := by
    have h1 : (∑ x : Fin d → F, S.indicator (fun x ↦ χ (0 ⬝ᵥ x)) x) =
        (((∑ x : Fin d → F, S.indicator (fun _ ↦ (1 : ℝ)) x) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ S <;> simp [hx]
    rw [h1, sum_indicator_one, Complex.ofReal_natCast]
  rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hpos.ne')]

theorem bochnerRieszKernel_zero {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (χ : AddChar F ℂ) {S : Set (Fin d → F)} (hS : S.Nonempty) :
    bochnerRieszKernel χ S 0 = 0 := by
  rw [bochnerRieszKernel_apply, surfaceInvFourier_zero χ hS, deltaZero_zero, sub_self]

theorem bochnerRieszKernel_of_ne_zero {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (χ : AddChar F ℂ) (S : Set (Fin d → F)) {m : Fin d → F} (hm : m ≠ 0) :
    bochnerRieszKernel χ S m = surfaceInvFourier χ S m := by
  rw [bochnerRieszKernel_apply, deltaZero_of_ne hm, sub_zero]

theorem freqFourier_deltaZero {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (χ : AddChar F ℂ) (x : Fin d → F) :
    freqFourier χ deltaZero x = 1 := by
  classical
  simp [freqFourier_apply, deltaZero_def]

/-- Fourier decomposition `surfaceDensity S x = freqFourier χ (bochnerRieszKernel χ S) x + 1`. -/
theorem surfaceDensity_eq_freqFourier_bochnerRieszKernel_add_one {F : Type*} [Field F] [Fintype F]
    {d : ℕ} {χ : AddChar F ℂ} (hχ : χ ≠ 1) (S : Set (Fin d → F)) (x : Fin d → F) :
    surfaceDensity S x = freqFourier χ (bochnerRieszKernel χ S) x + 1 := by
  classical
  have hlin : freqFourier χ (bochnerRieszKernel χ S) x + 1 =
      freqFourier χ (surfaceInvFourier χ S) x := by
    have hsub : freqFourier χ (bochnerRieszKernel χ S) x =
        freqFourier χ (surfaceInvFourier χ S) x - freqFourier χ deltaZero x := by
      simp [freqFourier_apply, bochnerRieszKernel_apply, sub_mul, Finset.sum_sub_distrib]
    rw [hsub, freqFourier_deltaZero, sub_add_cancel]
  rw [hlin, freqFourier_apply]
  simp_rw [surfaceInvFourier_apply]
  have hexpand : (∑ m : Fin d → F,
      ((S.ncard : ℂ)⁻¹ * ∑ y : Fin d → F, S.indicator (fun y ↦ χ (m ⬝ᵥ y)) y) *
        χ (-(m ⬝ᵥ x))) =
      (S.ncard : ℂ)⁻¹ * ∑ y : Fin d → F,
        S.indicator (fun y ↦ ∑ m : Fin d → F, χ ((y - x) ⬝ᵥ m)) y := by
    have h1 : ∀ m : Fin d → F,
        ((S.ncard : ℂ)⁻¹ * ∑ y : Fin d → F, S.indicator (fun y ↦ χ (m ⬝ᵥ y)) y) *
          χ (-(m ⬝ᵥ x)) =
        (S.ncard : ℂ)⁻¹ * ∑ y : Fin d → F, S.indicator (fun y ↦ χ ((y - x) ⬝ᵥ m)) y := by
      intro m
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y ∈ S
      · simp only [Set.indicator_of_mem hy, ← AddChar.map_add_eq_mul]
        congr 1
        rw [dotProduct_comm m y, dotProduct_comm m x, sub_dotProduct, sub_eq_add_neg]
      · simp [hy]
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ S <;> simp [hy]
  rw [hexpand]
  simp_rw [sum_addChar_dotProduct_eq hχ, deltaZero_def, sub_eq_zero]
  have hsum : (∑ y : Fin d → F,
      S.indicator (fun y ↦ (if y = x then (1 : ℂ) else 0) * (Fintype.card F : ℂ) ^ d) y) =
      S.indicator (fun _ ↦ (Fintype.card F : ℂ) ^ d) x := by
    rw [Finset.sum_eq_single x]
    · by_cases hx : x ∈ S <;> simp [hx]
    · intro y _ hyx
      by_cases hy : y ∈ S <;> simp [hy, hyx]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  rw [hsum, surfaceDensity_def]
  by_cases hx : x ∈ S
  · simp [hx, div_eq_inv_mul]
  · simp [hx]

/-- Operator-level Bochner–Riesz decomposition
`averagingOp S f = normConv f (freqFourier χ (bochnerRieszKernel χ S)) + normConv f 1`. -/
theorem averagingOp_eq_normConv_bochnerRiesz_add_one {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (S : Set (Fin d → F)) (f : (Fin d → F) → ℂ) :
    averagingOp S f = normConv f (freqFourier χ (bochnerRieszKernel χ S)) + normConv f 1 := by
  have hdens : surfaceDensity S = freqFourier χ (bochnerRieszKernel χ S) + 1 := by
    ext x
    exact surfaceDensity_eq_freqFourier_bochnerRieszKernel_add_one hχ S x
  rw [averagingOp_eq_normConv_surfaceDensity, hdens, normConv_add_right]

/-- Convolution theorem for `physFourier`: `physFourier χ (normConv f g) m` is the pointwise
product `physFourier χ f m * physFourier χ g m`. -/
theorem physFourier_normConv {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (χ : AddChar F ℂ) (f g : (Fin d → F) → ℂ) (m : Fin d → F) :
    physFourier χ (normConv f g) m = physFourier χ f m * physFourier χ g m := by
  simp_rw [physFourier_apply, normConv_apply]
  have hsum : (∑ x : Fin d → F,
      (((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ y : Fin d → F, f (x - y) * g y) * χ (-(x ⬝ᵥ m))) =
      ((Fintype.card F : ℂ) ^ d)⁻¹ *
        ((∑ u : Fin d → F, f u * χ (-(u ⬝ᵥ m))) * ∑ y : Fin d → F, g y * χ (-(y ⬝ᵥ m))) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun u y ↦ (f u * χ (-(u ⬝ᵥ m))) * (g y * χ (-(y ⬝ᵥ m))))]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.addRight y) (fun x ↦ f (x - y) * g y * χ (-(x ⬝ᵥ m)))]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hdot : -((u + y) ⬝ᵥ m) = -(u ⬝ᵥ m) + -(y ⬝ᵥ m) := by
      rw [add_dotProduct, neg_add]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [hdot, AddChar.map_add_eq_mul]
    ring
  rw [hsum]
  ring

private theorem physFourier_freqFourier {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (G : (Fin d → F) → ℂ) (m : Fin d → F) :
    physFourier χ (freqFourier χ G) m = G (-m) := by
  classical
  have _ : Nonempty F := ⟨0⟩
  rw [physFourier_apply]
  simp_rw [freqFourier_apply]
  have hexpand : (∑ x : Fin d → F, (∑ n : Fin d → F, G n * χ (-(n ⬝ᵥ x))) * χ (-(x ⬝ᵥ m))) =
      ∑ n : Fin d → F, G n * ∑ x : Fin d → F, χ ((-(n + m)) ⬝ᵥ x) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    rw [dotProduct_comm x m, neg_dotProduct, add_dotProduct, neg_add]
  rw [hexpand]
  simp_rw [sum_addChar_dotProduct_eq hχ, deltaZero_def, neg_eq_zero, add_eq_zero_iff_eq_neg]
  have hcard : ((Fintype.card F : ℂ) ^ d) ≠ 0 :=
    pow_ne_zero d (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  rw [Finset.sum_eq_single (-m)]
  · simp only [↓reduceIte, one_mul]
    rw [mul_comm (G (-m)), ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  · intro n _ hnm
    simp [hnm]
  · intro hm
    exact absurd (Finset.mem_univ (-m)) hm

private theorem bochnerRieszKernel_neg_eq_conj {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (χ : AddChar F ℂ) (S : Set (Fin d → F)) (m : Fin d → F) :
    bochnerRieszKernel χ S (-m) = conj (bochnerRieszKernel χ S m) := by
  classical
  rw [bochnerRieszKernel_apply, bochnerRieszKernel_apply, map_sub]
  congr 1
  · rw [surfaceInvFourier_apply, surfaceInvFourier_apply, map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ S
    · simp [hx, neg_dotProduct, conj_addChar_apply]
    · simp [hx]
  · by_cases hm : m = 0
    · simp [hm]
    · have hnm : -m ≠ 0 := neg_ne_zero.2 hm
      simp [deltaZero_of_ne hm, deltaZero_of_ne hnm]

/-- For symmetric `S` (`-S ⊆ S`), `bochnerRieszKernel χ S` is even. -/
theorem bochnerRieszKernel_neg_of_neg_mem {F : Type*} [CommRing F] [Fintype F] {d : ℕ}
    (χ : AddChar F ℂ) (S : Set (Fin d → F)) (hS : ∀ y ∈ S, -y ∈ S) (m : Fin d → F) :
    bochnerRieszKernel χ S (-m) = bochnerRieszKernel χ S m := by
  classical
  have hneg_iff : ∀ y, -y ∈ S ↔ y ∈ S := fun y ↦
    ⟨fun h ↦ by simpa using hS (-y) h, fun h ↦ hS y h⟩
  rw [bochnerRieszKernel_apply, bochnerRieszKernel_apply]
  congr 1
  · rw [surfaceInvFourier_apply, surfaceInvFourier_apply]
    congr 1
    rw [← Equiv.sum_comp (Equiv.neg (Fin d → F))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ S
    · simp [hx, (hneg_iff x).2 hx]
    · simp [hx, mt (hneg_iff x).1 hx]
  · by_cases hm : m = 0
    · simp [hm]
    · have hnm : -m ≠ 0 := neg_ne_zero.2 hm
      simp [deltaZero_of_ne hm, deltaZero_of_ne hnm]

/-- Plancherel multiplier identity for convolution with the Fourier transform of the Bochner–Riesz
kernel: `‖f * K̂‖_{L^2(dx)} ^ 2 = ∑_m |f̂(m)| ^ 2 |K(m)| ^ 2`. -/
theorem lpNorm_normConv_bochnerRiesz_sq {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (S : Set (Fin d → F)) (f : (Fin d → F) → ℂ) :
    MeasureTheory.lpNorm (normConv f (freqFourier χ (bochnerRieszKernel χ S))) 2
        (normCountMeasure F d) ^ 2 =
      ∑ m : Fin d → F, ‖physFourier χ f m‖ ^ 2 * ‖bochnerRieszKernel χ S m‖ ^ 2 := by
  rw [← plancherel_physFourier_eq_lpNorm_sq hχ]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [physFourier_normConv, physFourier_freqFourier hχ, bochnerRieszKernel_neg_eq_conj,
    norm_mul, Complex.norm_conj, mul_pow]

end Papers.arxiv_1209_1220
