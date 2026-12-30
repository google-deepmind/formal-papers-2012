/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Papers.arxiv_1205_4416.DescartesAndApollonian
public import Papers.arxiv_1205_4416.AppendixASpectralGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral $\mathrm{SL}_2(\mathbb{Z})$ Spin Embedding, Congruence Cosets & Hyperbolic Lattice Balls

Connects the integer special linear group $\mathrm{SL}_2(\mathbb{Z})$ to:
- its canonical monoid embedding `sl2IntToComplex : SL₂(ℤ) →* SL₂(ℂ)` and injectivity,
- the 4th-row gasket curvature map `sl2Curv v g = xiMatRow3Val (g.val 0 1) (g.val 1 1) v`,
  proving `sl2Curv (γ₀ *ᵥ v₀) g ∈ gasketCurvatures v₀` whenever `2 ∣ g.val 0 1`,
- the explicit `sl2NormSq` curvature bound `|sl2Curv v g| ≤ (10 ∑ |v i|) * sl2NormSq g`,
- the `ZMod q × ZMod q` congruence coset map (`card = q^2`) and modular phase identity
  `sl2Curv v g - n ≡ sl2Phase q v n (sl2Coset q g) [ZMOD q]`, and
- discreteness/finiteness of the hyperbolic lattice ball `sl2IntBall R : Finset SL₂(ℤ)`.
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix Finset

/-- Canonical group homomorphism `SL₂(ℤ) →* SL₂(ℂ)` induced by `Int.cast : ℤ →+* ℂ`. -/
@[expose] def sl2IntToComplex :
    Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ)

theorem sl2IntToComplex_injective : Function.Injective sl2IntToComplex := by
  intro g₁ g₂ h
  ext i j
  have hij : ((g₁.val i j : ℤ) : ℂ) = ((g₂.val i j : ℤ) : ℂ) := by
    have := congr_arg (fun x : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦ x.val i j) h
    simpa [sl2IntToComplex, Matrix.SpecialLinearGroup.map] using this
  exact Int.cast_injective hij

/-- Curvature associated to `g ∈ SL₂(ℤ)` acting on a quadruple `v : Fin 4 → ℤ` via the
4th row of `xiMat`: depends only on the second column `(g.val 0 1, g.val 1 1)`. -/
@[expose] def sl2Curv (v : Fin 4 → ℤ) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) : ℤ :=
  xiMatRow3Val (g.val 0 1) (g.val 1 1) v

/-- Congruence coset of `g ∈ SL₂(ℤ)` modulo `q` in `ZMod q × ZMod q` (cardinality `q^2`). -/
@[expose] def sl2Coset (q : ℕ) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) : ZMod q × ZMod q :=
  ((g.val 0 1 : ZMod q), (g.val 1 1 : ZMod q))

/-- Modular phase function on `ZMod q × ZMod q` for `sl2Curv v g - n`. -/
@[expose] def sl2Phase (q : ℕ) (v : Fin 4 → ℤ) (n : ℤ) (p : ZMod q × ZMod q) : ℤ :=
  xiMatRow3Val (p.1.val : ℤ) (p.2.val : ℤ) v - n

theorem sl2Coset_card (q : ℕ) [NeZero q] :
    Fintype.card (ZMod q × ZMod q) = q ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

theorem sl2Curv_sub_modEq (q : ℕ) [NeZero q] (v : Fin 4 → ℤ) (n : ℤ)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    sl2Curv v g - n ≡ sl2Phase q v n (sl2Coset q g) [ZMOD q] := by
  dsimp only [sl2Curv, sl2Phase, sl2Coset]
  have hb : g.val 0 1 ≡ (((g.val 0 1 : ZMod q).val : ℕ) : ℤ) [ZMOD q] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp
  have hd : g.val 1 1 ≡ (((g.val 1 1 : ZMod q).val : ℕ) : ℤ) [ZMOD q] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp
  exact (xiMatRow3Val_modEq q hb hd v).sub_right n

theorem sl2_col2_gcd_one (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Int.gcd (g.val 0 1) (g.val 1 1) = 1 := by
  have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    have h := g.property
    rw [Matrix.det_fin_two] at h
    exact h
  have hcop : IsCoprime (g.val 0 1) (g.val 1 1) :=
    ⟨-g.val 1 0, g.val 0 0, by linarith⟩
  exact Int.isCoprime_iff_gcd_eq_one.mp hcop

/-- For any `g ∈ SL₂(ℤ)` with even upper-right entry `2 ∣ g.val 0 1` and any
`γ₀ ∈ apollonianMonoid`, `sl2Curv (γ₀ *ᵥ v₀) g` belongs to `gasketCurvatures v₀`. -/
theorem sl2Curv_mem_gasketCurvatures (v₀ : Fin 4 → ℤ)
    {γ₀ : Matrix (Fin 4) (Fin 4) ℤ} (hγ₀ : γ₀ ∈ apollonianMonoid)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (heven : 2 ∣ g.val 0 1) :
    sl2Curv (γ₀ *ᵥ v₀) g ∈ gasketCurvatures v₀ := by
  obtain ⟨x, hx⟩ := heven
  have hcop : Int.gcd (2 * x) (g.val 1 1) = 1 := by
    rw [← hx]
    exact sl2_col2_gcd_one g
  obtain ⟨a, c, _, _, hmem, _⟩ := apollonian_spin_orbit_curvature v₀ hγ₀ x (g.val 1 1) hcop
  have heq : ((xiMat a c x (g.val 1 1) * γ₀) *ᵥ v₀) 3 = sl2Curv (γ₀ *ᵥ v₀) g := by
    dsimp only [sl2Curv]
    rw [← Matrix.mulVec_mulVec, xiMat_mulVec_three_eq, ← hx]
  rwa [← heq]

/-- Curvature upper bound `|sl2Curv v g| ≤ (10 * ∑ i, |v i|) * sl2NormSq (sl2IntToComplex g)`
for any `g ∈ SL₂(ℤ)` with `2 ∣ g.val 0 1`. -/
theorem sl2Curv_abs_le_sl2NormSq (v : Fin 4 → ℤ)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (heven : 2 ∣ g.val 0 1) :
    |(sl2Curv v g : ℝ)| ≤ (10 * ∑ i : Fin 4, |(v i : ℝ)|) * sl2NormSq (sl2IntToComplex g) := by
  obtain ⟨x, hx⟩ := heven
  have hdet : g.val 0 0 * g.val 1 1 - 2 * x * g.val 1 0 = 1 := by
    have := g.property
    rw [Matrix.det_fin_two, hx] at this
    exact this
  have hcurv := xiMat_curvature_le_sl2NormSq (g.val 0 0) (g.val 1 0) x (g.val 1 1) hdet v
  have heq_val : (xiMat (g.val 0 0) (g.val 1 0) x (g.val 1 1) *ᵥ v) 3 = sl2Curv v g := by
    rw [xiMat_mulVec_three_eq, ← hx]
    rfl
  have heq_g :
      (⟨!![((g.val 0 0 : ℝ) : ℂ), ((2 * x : ℝ) : ℂ);
          ((g.val 1 0 : ℝ) : ℂ), ((g.val 1 1 : ℝ) : ℂ)], by
        simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
        exact_mod_cast hdet⟩ : Matrix.SpecialLinearGroup (Fin 2) ℂ) = sl2IntToComplex g := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2IntToComplex, Matrix.SpecialLinearGroup.map, hx]
  dsimp only at hcurv
  rwa [heq_val, heq_g] at hcurv

theorem sl2NormSq_sl2IntToComplex (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    sl2NormSq (sl2IntToComplex g) =
      (g.val 0 0 : ℝ) ^ 2 + (g.val 0 1 : ℝ) ^ 2 + (g.val 1 0 : ℝ) ^ 2 + (g.val 1 1 : ℝ) ^ 2 := by
  have hns : ∀ z : ℤ, Complex.normSq ((Int.castRingHom ℂ) z) = (z : ℝ) ^ 2 := by
    intro z
    simp only [eq_intCast]
    rw [← Complex.ofReal_intCast, Complex.normSq_ofReal, sq]
  simp only [sl2NormSq, sl2IntToComplex, Matrix.SpecialLinearGroup.map, MonoidHom.coe_mk,
    OneHom.coe_mk, Matrix.SpecialLinearGroup.coe_mk, RingHom.mapMatrix_apply, Matrix.map_apply, hns]

/-- **Discreteness of `SL₂(ℤ)` in $\mathbb{H}^3$**:
the set of `g ∈ SL₂(ℤ)` with `h3Dist (h3Act (sl2IntToComplex g) h3Basepoint) h3Basepoint ≤ R`
is finite for every `R : ℝ`. -/
theorem sl2IntBall_finite (R : ℝ) :
    {g : Matrix.SpecialLinearGroup (Fin 2) ℤ |
      h3Dist (h3Act (sl2IntToComplex g) h3Basepoint) h3Basepoint ≤ R}.Finite := by
  let B : ℤ := (Nat.ceil (Real.sqrt (2 * Real.exp R)) : ℤ)
  let box : Set (Matrix (Fin 2) (Fin 2) ℤ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-B) B
  have hbox_fin : box.Finite :=
    Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ Set.finite_Icc (-B) B
  refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
  refine hbox_fin.subset ?_
  rintro M ⟨g, hg, rfl⟩
  intro i _ j _
  have hnorm := sl2NormSq_le_of_h3Dist_basepoint_le (sl2IntToComplex g) hg
  rw [sl2NormSq_sl2IntToComplex] at hnorm
  have hsq : (g.val i j : ℝ) ^ 2 ≤ 2 * Real.exp R := by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      nlinarith [sq_nonneg (g.val 0 0 : ℝ), sq_nonneg (g.val 0 1 : ℝ),
        sq_nonneg (g.val 1 0 : ℝ), sq_nonneg (g.val 1 1 : ℝ)]
  have habs : |(g.val i j : ℝ)| ≤ Real.sqrt (2 * Real.exp R) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hB : Real.sqrt (2 * Real.exp R) ≤ (B : ℝ) := by
    exact_mod_cast Nat.le_ceil (Real.sqrt (2 * Real.exp R))
  have hle : |(g.val i j : ℝ)| ≤ (B : ℝ) := habs.trans hB
  have hpair := abs_le.mp hle
  exact ⟨by exact_mod_cast hpair.1, by exact_mod_cast hpair.2⟩

/-- Explicit finite set of all `SL₂(ℤ)` lattice points in the hyperbolic ball of radius `R`. -/
@[expose] noncomputable def sl2IntBall (R : ℝ) : Finset (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  (sl2IntBall_finite R).toFinset

theorem mem_sl2IntBall (R : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    g ∈ sl2IntBall R ↔ h3Dist (h3Act (sl2IntToComplex g) h3Basepoint) h3Basepoint ≤ R := by
  simp [sl2IntBall]

/-- The congruence subgroup $\Gamma^0(2) \le \mathrm{SL}_2(\mathbb{Z})$ consisting of matrices
with even upper-right entry `2 ∣ g.val 0 1`. -/
@[expose] def gamma0Two : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) where
  carrier := {g | 2 ∣ g.val 0 1}
  mul_mem' := by
    intro a b ha hb
    change 2 ∣ (a.val * b.val) 0 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left ha _)
  one_mem' := by
    change 2 ∣ (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1
    simp
  inv_mem' := by
    intro a ha
    change 2 ∣ a⁻¹.val 0 1
    have hinv : a⁻¹.val 0 1 = -(a.val 0 1) := by
      change (a.val).adjugate 0 1 = -(a.val 0 1)
      rw [Matrix.adjugate_fin_two]
      simp
    rw [hinv]
    exact dvd_neg.mpr ha

/-- Finite hyperbolic ball of radius `R` inside $\Gamma^0(2) \le \mathrm{SL}_2(\mathbb{Z})$. -/
@[expose] noncomputable def gamma0TwoBall (R : ℝ) :
    Finset (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  (sl2IntBall R).filter (fun g ↦ 2 ∣ g.val 0 1)

theorem mem_gamma0TwoBall (R : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    g ∈ gamma0TwoBall R ↔
      h3Dist (h3Act (sl2IntToComplex g) h3Basepoint) h3Basepoint ≤ R ∧ 2 ∣ g.val 0 1 := by
  simp [gamma0TwoBall, mem_sl2IntBall]

/-- Canonical ring homomorphism `ℤ[i] →+* ℂ` sending `⟨a, b⟩ ↦ a + b * I`. -/
@[expose] noncomputable def gaussianToComplex : GaussianInt →+* ℂ :=
  Zsqrtd.lift ⟨Complex.I, by simp⟩

theorem gaussianToComplex_apply (z : GaussianInt) :
    gaussianToComplex z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by
  rcases z with ⟨a, b⟩
  simp [gaussianToComplex]

theorem gaussianToComplex_injective : Function.Injective gaussianToComplex := by
  intro z₁ z₂ h
  rw [gaussianToComplex_apply, gaussianToComplex_apply] at h
  have hre := congr_arg Complex.re h
  have him := congr_arg Complex.im h
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.intCast_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add] at hre him
  ext
  · exact Int.cast_injective hre
  · exact Int.cast_injective him

/-- Canonical group homomorphism `SL₂(ℤ[i]) →* SL₂(ℂ)` induced by `gaussianToComplex`. -/
@[expose] noncomputable def sl2GaussianToComplex :
    Matrix.SpecialLinearGroup (Fin 2) GaussianInt →* Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  Matrix.SpecialLinearGroup.map gaussianToComplex

theorem sl2GaussianToComplex_injective : Function.Injective sl2GaussianToComplex := by
  intro g₁ g₂ h
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  have hij : gaussianToComplex (g₁.val i j) = gaussianToComplex (g₂.val i j) := by
    have := congr_arg (fun x : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦ x.val i j) h
    simpa [sl2GaussianToComplex, Matrix.SpecialLinearGroup.map] using this
  exact gaussianToComplex_injective hij

theorem sl2NormSq_sl2GaussianToComplex (g : Matrix.SpecialLinearGroup (Fin 2) GaussianInt) :
    sl2NormSq (sl2GaussianToComplex g) =
      ((g.val 0 0).re : ℝ) ^ 2 + ((g.val 0 0).im : ℝ) ^ 2 +
      ((g.val 0 1).re : ℝ) ^ 2 + ((g.val 0 1).im : ℝ) ^ 2 +
      ((g.val 1 0).re : ℝ) ^ 2 + ((g.val 1 0).im : ℝ) ^ 2 +
      ((g.val 1 1).re : ℝ) ^ 2 + ((g.val 1 1).im : ℝ) ^ 2 := by
  have hns : ∀ z : GaussianInt,
      Complex.normSq (gaussianToComplex z) = (z.re : ℝ) ^ 2 + (z.im : ℝ) ^ 2 := by
    intro z
    rw [gaussianToComplex_apply]
    simp [Complex.normSq_apply, sq]
  simp only [sl2NormSq, sl2GaussianToComplex, Matrix.SpecialLinearGroup.map, MonoidHom.coe_mk,
    OneHom.coe_mk, Matrix.SpecialLinearGroup.coe_mk, RingHom.mapMatrix_apply, Matrix.map_apply, hns]
  ring

/-- **Discreteness of the Bianchi Group `SL₂(ℤ[i])` in $\mathbb{H}^3$**:
the set of `g ∈ SL₂(ℤ[i])` with `h3Dist (h3Act (sl2GaussianToComplex g) h3Basepoint) h3Basepoint`
at most `R` is finite for every `R : ℝ`. -/
theorem sl2GaussianBall_finite (R : ℝ) :
    {g : Matrix.SpecialLinearGroup (Fin 2) GaussianInt |
      h3Dist (h3Act (sl2GaussianToComplex g) h3Basepoint) h3Basepoint ≤ R}.Finite := by
  let B : ℤ := (Nat.ceil (Real.sqrt (2 * Real.exp R)) : ℤ)
  let box : Set (Fin 2 → Fin 2 → ℤ × ℤ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-B) B ×ˢ Set.Icc (-B) B
  have hbox_fin : box.Finite :=
    Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦
      (Set.finite_Icc (-B) B).prod (Set.finite_Icc (-B) B)
  let toCoords : Matrix.SpecialLinearGroup (Fin 2) GaussianInt → Fin 2 → Fin 2 → ℤ × ℤ :=
    fun g i j ↦ ((g.val i j).re, (g.val i j).im)
  have hInj : Function.Injective toCoords := by
    intro g₁ g₂ h
    ext i j
    · exact congr_arg Prod.fst (congr_fun (congr_fun h i) j)
    · exact congr_arg Prod.snd (congr_fun (congr_fun h i) j)
  refine Set.Finite.of_finite_image (f := toCoords) ?_ hInj.injOn
  refine hbox_fin.subset ?_
  rintro c ⟨g, hg, rfl⟩
  intro i _ j _
  have hnorm := sl2NormSq_le_of_h3Dist_basepoint_le (sl2GaussianToComplex g) hg
  rw [sl2NormSq_sl2GaussianToComplex] at hnorm
  have hsq_re : ((g.val i j).re : ℝ) ^ 2 ≤ 2 * Real.exp R := by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      nlinarith [sq_nonneg ((g.val 0 0).re : ℝ), sq_nonneg ((g.val 0 0).im : ℝ),
        sq_nonneg ((g.val 0 1).re : ℝ), sq_nonneg ((g.val 0 1).im : ℝ),
        sq_nonneg ((g.val 1 0).re : ℝ), sq_nonneg ((g.val 1 0).im : ℝ),
        sq_nonneg ((g.val 1 1).re : ℝ), sq_nonneg ((g.val 1 1).im : ℝ)]
  have hsq_im : ((g.val i j).im : ℝ) ^ 2 ≤ 2 * Real.exp R := by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      nlinarith [sq_nonneg ((g.val 0 0).re : ℝ), sq_nonneg ((g.val 0 0).im : ℝ),
        sq_nonneg ((g.val 0 1).re : ℝ), sq_nonneg ((g.val 0 1).im : ℝ),
        sq_nonneg ((g.val 1 0).re : ℝ), sq_nonneg ((g.val 1 0).im : ℝ),
        sq_nonneg ((g.val 1 1).re : ℝ), sq_nonneg ((g.val 1 1).im : ℝ)]
  have hB : Real.sqrt (2 * Real.exp R) ≤ (B : ℝ) := by
    exact_mod_cast Nat.le_ceil (Real.sqrt (2 * Real.exp R))
  have hre_le : |((g.val i j).re : ℝ)| ≤ (B : ℝ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt hsq_re).trans hB
  have him_le : |((g.val i j).im : ℝ)| ≤ (B : ℝ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt hsq_im).trans hB
  have hre_pair := abs_le.mp hre_le
  have him_pair := abs_le.mp him_le
  exact ⟨⟨by exact_mod_cast hre_pair.1, by exact_mod_cast hre_pair.2⟩,
    ⟨by exact_mod_cast him_pair.1, by exact_mod_cast him_pair.2⟩⟩

/-- Explicit finite set of all Bianchi lattice points `SL₂(ℤ[i])` in the hyperbolic ball `B_R`. -/
@[expose] noncomputable def sl2GaussianBall (R : ℝ) :
    Finset (Matrix.SpecialLinearGroup (Fin 2) GaussianInt) :=
  (sl2GaussianBall_finite R).toFinset

theorem mem_sl2GaussianBall (R : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) GaussianInt) :
    g ∈ sl2GaussianBall R ↔
      h3Dist (h3Act (sl2GaussianToComplex g) h3Basepoint) h3Basepoint ≤ R := by
  simp [sl2GaussianBall]

/-- Varjú's first Apollonian spin-cover generator $\gamma_1 \in \mathrm{SL}_2(\mathbb{Z}[i])$. -/
@[expose] def apollonianSpinGen1 : Matrix.SpecialLinearGroup (Fin 2) GaussianInt :=
  ⟨!![1, 4; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- Varjú's second Apollonian spin-cover generator $\gamma_2 \in \mathrm{SL}_2(\mathbb{Z}[i])$. -/
@[expose] def apollonianSpinGen2 : Matrix.SpecialLinearGroup (Fin 2) GaussianInt :=
  ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩

/-- Varjú's third Apollonian spin-cover generator $\gamma_3 \in \mathrm{SL}_2(\mathbb{Z}[i])$. -/
@[expose] def apollonianSpinGen3 : Matrix.SpecialLinearGroup (Fin 2) GaussianInt :=
  ⟨!![⟨1, 2⟩, 4; 1, ⟨1, -2⟩], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val', Matrix.cons_val_fin_one]
    decide⟩

/-- The Apollonian spin subgroup
$\tilde\Gamma = \langle \gamma_1, \gamma_2, \gamma_3 \rangle \le \mathrm{SL}_2(\mathbb{Z}[i])$. -/
@[expose] def apollonianSpinGroup : Subgroup (Matrix.SpecialLinearGroup (Fin 2) GaussianInt) :=
  Subgroup.closure {apollonianSpinGen1, apollonianSpinGen2, apollonianSpinGen3}

/-- Explicit finite hyperbolic ball $\tilde\Gamma \cap B_R$ for the Apollonian spin group. -/
@[expose] noncomputable def apollonianSpinBall (R : ℝ) :
    Finset (Matrix.SpecialLinearGroup (Fin 2) GaussianInt) :=
  open scoped Classical in
  (sl2GaussianBall R).filter (· ∈ apollonianSpinGroup)

theorem mem_apollonianSpinBall (R : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) GaussianInt) :
    g ∈ apollonianSpinBall R ↔
      h3Dist (h3Act (sl2GaussianToComplex g) h3Basepoint) h3Basepoint ≤ R ∧
        g ∈ apollonianSpinGroup := by
  open scoped Classical in
  simp [apollonianSpinBall, mem_sl2GaussianBall]

/-- Canonical ring homomorphism `ℤ[i] →+* ZiMod q` reducing real and imaginary parts mod `q`. -/
@[expose] def gaussianToZiMod (q : ℕ) : GaussianInt →+* ZiMod q where
  toFun z := ⟨(z.re : ZMod q), (z.im : ZMod q)⟩
  map_one' := by
    ext <;> simp
  map_mul' x y := by
    ext <;> simp; ring
  map_zero' := by
    ext <;> simp
  map_add' x y := by
    ext <;> simp

/-- Congruence reduction homomorphism `SL₂(ℤ[i]) →* SL₂(ZiMod q)`. -/
@[expose] def sl2GaussianMod (q : ℕ) :
    Matrix.SpecialLinearGroup (Fin 2) GaussianInt →*
      Matrix.SpecialLinearGroup (Fin 2) (ZiMod q) :=
  Matrix.SpecialLinearGroup.map (gaussianToZiMod q)

theorem sl2GaussianMod_gen1 (q : ℕ) :
    sl2GaussianMod q apollonianSpinGen1 = varjuG1 q := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    (ext <;> simp [sl2GaussianMod, Matrix.SpecialLinearGroup.map, gaussianToZiMod,
      apollonianSpinGen1, varjuG1] <;> rfl)

theorem sl2GaussianMod_gen2 (q : ℕ) :
    sl2GaussianMod q apollonianSpinGen2 = varjuG2 q := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    (ext <;> simp [sl2GaussianMod, Matrix.SpecialLinearGroup.map, gaussianToZiMod,
      apollonianSpinGen2, varjuG2])

theorem sl2GaussianMod_gen3 (q : ℕ) :
    sl2GaussianMod q apollonianSpinGen3 = varjuG3 q := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    (ext <;> simp [sl2GaussianMod, Matrix.SpecialLinearGroup.map, gaussianToZiMod,
      apollonianSpinGen3, varjuG3, ZiMod.I] <;> rfl)

/-- The image of `apollonianSpinGroup` under `sl2GaussianMod q` equals Varjú's finite quotient
`varjuGammaBar q`. -/
theorem apollonianSpinGroup_map_eq_varjuGammaBar (q : ℕ) :
    Subgroup.map (sl2GaussianMod q) apollonianSpinGroup = varjuGammaBar q := by
  rw [apollonianSpinGroup, varjuGammaBar, MonoidHom.map_closure]
  congr 1
  simp only [Set.image_insert_eq, Set.image_singleton,
    sl2GaussianMod_gen1, sl2GaussianMod_gen2, sl2GaussianMod_gen3]

/-- Surjective congruence quotient homomorphism `apollonianSpinGroup →* varjuGammaBar q`. -/
@[expose] def apollonianSpinMod (q : ℕ) : apollonianSpinGroup →* varjuGammaBar q where
  toFun g := ⟨sl2GaussianMod q g.val, by
    rw [← apollonianSpinGroup_map_eq_varjuGammaBar q]
    exact ⟨g.val, g.property, rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' a b := by
    apply Subtype.ext
    simp

theorem apollonianSpinMod_surjective (q : ℕ) :
    Function.Surjective (apollonianSpinMod q) := by
  intro y
  have hy : y.val ∈ Subgroup.map (sl2GaussianMod q) apollonianSpinGroup := by
    rw [apollonianSpinGroup_map_eq_varjuGammaBar q]
    exact y.property
  obtain ⟨g, hg, hgy⟩ := hy
  exact ⟨⟨g, hg⟩, Subtype.ext hgy⟩

/-- The symmetric generating set `S = {γ₁^{±1}, γ₂^{±1}, γ₃^{±1}}` inside `apollonianSpinGroup`. -/
@[expose] def apollonianSpinCayleySet : Finset apollonianSpinGroup :=
  let g1 : apollonianSpinGroup := ⟨apollonianSpinGen1, Subgroup.subset_closure (Or.inl rfl)⟩
  let g2 : apollonianSpinGroup :=
    ⟨apollonianSpinGen2, Subgroup.subset_closure (Or.inr (Or.inl rfl))⟩
  let g3 : apollonianSpinGroup :=
    ⟨apollonianSpinGen3, Subgroup.subset_closure (Or.inr (Or.inr rfl))⟩
  {g1, g2, g3, g1⁻¹, g2⁻¹, g3⁻¹}

theorem apollonianSpinCayleySet_image_eq_varjuCayleySet (q : ℕ) :
    apollonianSpinCayleySet.image (apollonianSpinMod q) = varjuCayleySet q := by
  have h1 : apollonianSpinMod q
      ⟨apollonianSpinGen1, Subgroup.subset_closure (Or.inl rfl)⟩ = varjuG1Bar q :=
    Subtype.ext (sl2GaussianMod_gen1 q)
  have h2 : apollonianSpinMod q
      ⟨apollonianSpinGen2, Subgroup.subset_closure (Or.inr (Or.inl rfl))⟩ = varjuG2Bar q :=
    Subtype.ext (sl2GaussianMod_gen2 q)
  have h3 : apollonianSpinMod q
      ⟨apollonianSpinGen3, Subgroup.subset_closure (Or.inr (Or.inr rfl))⟩ = varjuG3Bar q :=
    Subtype.ext (sl2GaussianMod_gen3 q)
  simp [apollonianSpinCayleySet, varjuCayleySet, h1, h2, h3]

theorem sl2NormSq_apollonianSpinGen1 :
    sl2NormSq (sl2GaussianToComplex apollonianSpinGen1) = 18 := by
  rw [sl2NormSq_sl2GaussianToComplex]
  simp [apollonianSpinGen1]
  norm_num

theorem sl2NormSq_apollonianSpinGen2 :
    sl2NormSq (sl2GaussianToComplex apollonianSpinGen2) = 3 := by
  rw [sl2NormSq_sl2GaussianToComplex]
  simp [apollonianSpinGen2]
  norm_num

theorem sl2NormSq_apollonianSpinGen3 :
    sl2NormSq (sl2GaussianToComplex apollonianSpinGen3) = 27 := by
  rw [sl2NormSq_sl2GaussianToComplex]
  simp [apollonianSpinGen3]
  norm_num

/-- Every generator in `apollonianSpinCayleySet` moves the hyperbolic basepoint `j` by at most
`Real.log 27`. -/
theorem apollonianSpinCayleySet_h3Dist_le :
    ∀ s ∈ apollonianSpinCayleySet,
      h3Dist (h3Act (sl2GaussianToComplex s.val) h3Basepoint) h3Basepoint ≤ Real.log 27 := by
  intro s hs
  have hnorm_le : sl2NormSq (sl2GaussianToComplex s.val) ≤ 27 := by
    simp only [apollonianSpinCayleySet, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [sl2NormSq_apollonianSpinGen1]; norm_num
    · rw [sl2NormSq_apollonianSpinGen2]; norm_num
    · rw [sl2NormSq_apollonianSpinGen3]
    · change sl2NormSq (sl2GaussianToComplex apollonianSpinGen1⁻¹) ≤ 27
      rw [map_inv, sl2NormSq_inv, sl2NormSq_apollonianSpinGen1]; norm_num
    · change sl2NormSq (sl2GaussianToComplex apollonianSpinGen2⁻¹) ≤ 27
      rw [map_inv, sl2NormSq_inv, sl2NormSq_apollonianSpinGen2]; norm_num
    · change sl2NormSq (sl2GaussianToComplex apollonianSpinGen3⁻¹) ≤ 27
      rw [map_inv, sl2NormSq_inv, sl2NormSq_apollonianSpinGen3]
  exact h3Dist_basepoint_le_of_sl2NormSq_le _
    (hnorm_le.trans_eq (Real.exp_log (by norm_num : (0 : ℝ) < 27)).symm)

/-- Positive word product in `{γ₁, γ₂} ⊂ apollonianSpinGroup` indexed by `List Bool`. -/
@[expose] def apollonianWord : List Bool → Matrix.SpecialLinearGroup (Fin 2) GaussianInt
  | [] => 1
  | false :: t => apollonianSpinGen1 * apollonianWord t
  | true :: t => apollonianSpinGen2 * apollonianWord t

theorem apollonianWord_mem_apollonianSpinGroup :
    ∀ l : List Bool, apollonianWord l ∈ apollonianSpinGroup
  | [] => apollonianSpinGroup.one_mem
  | false :: t => apollonianSpinGroup.mul_mem
      (Subgroup.subset_closure (Or.inl rfl)) (apollonianWord_mem_apollonianSpinGroup t)
  | true :: t => apollonianSpinGroup.mul_mem
      (Subgroup.subset_closure (Or.inr (Or.inl rfl))) (apollonianWord_mem_apollonianSpinGroup t)

private lemma apollonianWord_pos_vec :
    ∀ l : List Bool,
      0 < (((apollonianWord l).val *ᵥ ![1, 1]) 0).re ∧
      0 < (((apollonianWord l).val *ᵥ ![1, 1]) 1).re
  | [] => by
    simp [apollonianWord]
  | false :: t => by
    obtain ⟨h0, h1⟩ := apollonianWord_pos_vec t
    have hv0 : (((apollonianWord (false :: t)).val *ᵥ ![1, 1]) 0).re =
        (((apollonianWord t).val *ᵥ ![1, 1]) 0).re +
          4 * (((apollonianWord t).val *ᵥ ![1, 1]) 1).re := by
      simp only [apollonianWord, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
      simp [apollonianSpinGen1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hv1 : (((apollonianWord (false :: t)).val *ᵥ ![1, 1]) 1).re =
        (((apollonianWord t).val *ᵥ ![1, 1]) 1).re := by
      simp only [apollonianWord, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
      simp [apollonianSpinGen1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hv0, hv1]
    exact ⟨by omega, h1⟩
  | true :: t => by
    obtain ⟨h0, h1⟩ := apollonianWord_pos_vec t
    have hv0 : (((apollonianWord (true :: t)).val *ᵥ ![1, 1]) 0).re =
        (((apollonianWord t).val *ᵥ ![1, 1]) 0).re := by
      simp only [apollonianWord, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
      simp [apollonianSpinGen2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hv1 : (((apollonianWord (true :: t)).val *ᵥ ![1, 1]) 1).re =
        (((apollonianWord t).val *ᵥ ![1, 1]) 0).re +
          (((apollonianWord t).val *ᵥ ![1, 1]) 1).re := by
      simp only [apollonianWord, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
      simp [apollonianSpinGen2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hv0, hv1]
    exact ⟨h0, by omega⟩

private lemma apollonianWord_false_gt (t : List Bool) :
    (((apollonianWord (false :: t)).val *ᵥ ![1, 1]) 1).re <
      (((apollonianWord (false :: t)).val *ᵥ ![1, 1]) 0).re := by
  obtain ⟨h0, h1⟩ := apollonianWord_pos_vec t
  have hv0 : (((apollonianWord (false :: t)).val *ᵥ ![1, 1]) 0).re =
      (((apollonianWord t).val *ᵥ ![1, 1]) 0).re +
        4 * (((apollonianWord t).val *ᵥ ![1, 1]) 1).re := by
    simp only [apollonianWord, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
    simp [apollonianSpinGen1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hv1 : (((apollonianWord (false :: t)).val *ᵥ ![1, 1]) 1).re =
      (((apollonianWord t).val *ᵥ ![1, 1]) 1).re := by
    simp only [apollonianWord, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
    simp [apollonianSpinGen1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  omega

private lemma apollonianWord_true_gt (t : List Bool) :
    (((apollonianWord (true :: t)).val *ᵥ ![1, 1]) 0).re <
      (((apollonianWord (true :: t)).val *ᵥ ![1, 1]) 1).re := by
  obtain ⟨h0, h1⟩ := apollonianWord_pos_vec t
  have hv0 : (((apollonianWord (true :: t)).val *ᵥ ![1, 1]) 0).re =
      (((apollonianWord t).val *ᵥ ![1, 1]) 0).re := by
    simp only [apollonianWord, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
    simp [apollonianSpinGen2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hv1 : (((apollonianWord (true :: t)).val *ᵥ ![1, 1]) 1).re =
      (((apollonianWord t).val *ᵥ ![1, 1]) 0).re +
        (((apollonianWord t).val *ᵥ ![1, 1]) 1).re := by
    simp only [apollonianWord, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
    simp [apollonianSpinGen2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  omega

/-- **Positive Ping-Pong Injectivity**: distinct `List Bool` words in `{γ₁, γ₂}` define
distinct matrices in `apollonianSpinGroup`. -/
theorem apollonianWord_injective : Function.Injective apollonianWord := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons b t =>
      cases b with
      | false =>
        have hgt := apollonianWord_false_gt t
        rw [← h] at hgt
        simp [apollonianWord] at hgt
      | true =>
        have hgt := apollonianWord_true_gt t
        rw [← h] at hgt
        simp [apollonianWord] at hgt
  | cons b₁ t₁ ih =>
    intro l₂ h
    cases l₂ with
    | nil =>
      cases b₁ with
      | false =>
        have hgt := apollonianWord_false_gt t₁
        rw [h] at hgt
        simp [apollonianWord] at hgt
      | true =>
        have hgt := apollonianWord_true_gt t₁
        rw [h] at hgt
        simp [apollonianWord] at hgt
    | cons b₂ t₂ =>
      cases b₁ <;> cases b₂
      · simp only [apollonianWord] at h
        exact congr_arg (false :: ·) (ih (mul_left_cancel h))
      · exfalso
        have h1 := apollonianWord_false_gt t₁
        have h2 := apollonianWord_true_gt t₂
        rw [h] at h1
        omega
      · exfalso
        have h1 := apollonianWord_true_gt t₁
        have h2 := apollonianWord_false_gt t₂
        rw [h] at h1
        omega
      · simp only [apollonianWord] at h
        exact congr_arg (true :: ·) (ih (mul_left_cancel h))

theorem apollonianWord_h3Dist_le :
    ∀ l : List Bool,
      h3Dist (h3Act (sl2GaussianToComplex (apollonianWord l)) h3Basepoint) h3Basepoint ≤
        (l.length : ℝ) * Real.log 18
  | [] => by simp [apollonianWord, h3Act_one, h3Dist_self]
  | false :: t => by
    have h1 : h3Dist (h3Act (sl2GaussianToComplex apollonianSpinGen1) h3Basepoint) h3Basepoint ≤
        Real.log 18 :=
      h3Dist_basepoint_le_of_sl2NormSq_le _
        (by rw [sl2NormSq_apollonianSpinGen1, Real.exp_log (by norm_num : (0 : ℝ) < 18)])
    have h2 := apollonianWord_h3Dist_le t
    have htri := h3Dist_basepoint_mul_le (sl2GaussianToComplex apollonianSpinGen1)
      (sl2GaussianToComplex (apollonianWord t))
    simp only [apollonianWord, map_mul, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith
  | true :: t => by
    have h1 : h3Dist (h3Act (sl2GaussianToComplex apollonianSpinGen2) h3Basepoint) h3Basepoint ≤
        Real.log 18 :=
      h3Dist_basepoint_le_of_sl2NormSq_le _
        (by rw [sl2NormSq_apollonianSpinGen2, Real.exp_log (by norm_num : (0 : ℝ) < 18)]; norm_num)
    have h2 := apollonianWord_h3Dist_le t
    have htri := h3Dist_basepoint_mul_le (sl2GaussianToComplex apollonianSpinGen2)
      (sl2GaussianToComplex (apollonianWord t))
    simp only [apollonianWord, map_mul, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- **Unconditional Exponential Growth of `apollonianSpinBall`**:
for every `L : ℕ`, the hyperbolic ball of radius `L * Real.log 18` in `apollonianSpinGroup`
contains at least `2 ^ L` distinct elements (proving critical exponent
`δ ≥ Real.log 2 / Real.log 18 > 0`). -/
theorem apollonianSpinBall_card_ge_two_pow (L : ℕ) :
    2 ^ L ≤ (apollonianSpinBall ((L : ℝ) * Real.log 18)).card := by
  let f : (Fin L → Bool) → Matrix.SpecialLinearGroup (Fin 2) GaussianInt :=
    fun w ↦ apollonianWord (List.ofFn w)
  have hf_inj : Function.Injective f := fun w₁ w₂ h ↦
    List.ofFn_injective (apollonianWord_injective h)
  have hsub : Finset.univ.image f ⊆ apollonianSpinBall ((L : ℝ) * Real.log 18) := by
    intro g hg
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hg
    rw [mem_apollonianSpinBall]
    refine ⟨?_, apollonianWord_mem_apollonianSpinGroup _⟩
    have hdist := apollonianWord_h3Dist_le (List.ofFn w)
    simpa [List.length_ofFn] using hdist
  calc 2 ^ L = (Finset.univ : Finset (Fin L → Bool)).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (apollonianSpinBall ((L : ℝ) * Real.log 18)).card := Finset.card_le_card hsub

end Papers.arxiv_1205_4416
