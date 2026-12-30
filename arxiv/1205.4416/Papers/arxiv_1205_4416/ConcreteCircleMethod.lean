/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ApollonianOrbitEnsemble
public import Papers.arxiv_1205_4416.ApollonianSingularSeriesFull
public import Papers.arxiv_1205_4416.MainTheoremPipeline
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Circle-Method Assembly for `MainTheoremStatement`

Connects all concrete Apollonian objects into the end-to-end circle-method pipeline to
`MainTheoremStatement v₀`:
- `apollonianMonoid_exists_spin_coord`: every coordinate `(h *ᵥ v₀) i` of an element
  `h ∈ apollonianMonoid` is already achieved by `apollonianSpinToSO γ` for some
  `γ ∈ apollonianSpinGroup`,
- `admissibleCurvatures_exists_spin_local`: every `n ∈ admissibleCurvatures v₀` is locally
  represented at some coordinate `i : Fin 4` by `varjuGammaBar 3` mod `3` and by
  `varjuGammaBar (4 * 2^11)` mod `2^11`,
- `apollonian_singularSeries_lower_of_admissible`: unconditional full-modulus truncated
  singular-series lower bound for every admissible curvature `n ≥ 1` of a primitive Descartes
  quadruple `v₀`,
- `bilinearRepCount_sub_main_L1_le`: unconditional $L^1$ Möbius-truncation error bound
  `∑ n < N + 1, |R_N(n) - Re(fourierCoeffUnit (bilinearExpSumMain v₀ Ω X U) n)| ≤ 9 * #Ω * X² / U`,
- `mainTheorem_of_concrete_apollonian_circle_method`: derives `MainTheoremStatement v₀` directly
  from the concrete major-arc lower bound and minor-arc $L^2$ saving on
  `bilinearExpSumMain v₀ (apollonianOrbitFinset R) X U`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix MeasureTheory ArithmeticFunction

/-! ### 1. Lifting `apollonianMonoid` Coordinates to `apollonianSpinGroup` -/

private lemma apollonianSO_mul_S1_mem (h : Matrix (Fin 4) (Fin 4) ℤ)
    (hh : h ∈ apollonianSOMonoid) : S1 * h * S1 ∈ apollonianSOMonoid := by
  have hgen : ∀ M ∈ ({S1 * S2, S2 * S3, S3 * S4, S2 * S1, S3 * S2, S4 * S3} :
      Set (Matrix (Fin 4) (Fin 4) ℤ)), S1 * M * S1 ∈ apollonianSOMonoid := by
    intro M hM
    have h12 : S1 * S2 ∈ apollonianSOMonoid := Submonoid.subset_closure (by simp)
    have h23 : S2 * S3 ∈ apollonianSOMonoid := Submonoid.subset_closure (by simp)
    have h34 : S3 * S4 ∈ apollonianSOMonoid := Submonoid.subset_closure (by simp)
    have h21 : S2 * S1 ∈ apollonianSOMonoid := Submonoid.subset_closure (by simp)
    have h32 : S3 * S2 ∈ apollonianSOMonoid := Submonoid.subset_closure (by simp)
    have h43 : S4 * S3 ∈ apollonianSOMonoid := Submonoid.subset_closure (by simp)
    have h11 : S1 * S1 = 1 := S1_sq
    rcases hM with rfl | rfl | rfl | rfl | rfl | rfl
    · have : S1 * (S1 * S2) * S1 = S2 * S1 := by
        rw [← Matrix.mul_assoc, h11, Matrix.one_mul]
      rw [this]; exact h21
    · have : S1 * (S2 * S3) * S1 = (S1 * S2) * (S3 * S2) * (S2 * S1) := by decide
      rw [this]; exact Submonoid.mul_mem _ (Submonoid.mul_mem _ h12 h32) h21
    · have : S1 * (S3 * S4) * S1 =
          ((S1 * S2) * (S2 * S3)) * ((S4 * S3) * (S3 * S2) * (S2 * S1)) := by decide
      rw [this]
      exact Submonoid.mul_mem _ (Submonoid.mul_mem _ h12 h23)
        (Submonoid.mul_mem _ (Submonoid.mul_mem _ h43 h32) h21)
    · have : S1 * (S2 * S1) * S1 = S1 * S2 := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, h11, Matrix.mul_one]
      rw [this]; exact h12
    · have : S1 * (S3 * S2) * S1 = (S1 * S2) * (S2 * S3) * (S2 * S1) := by decide
      rw [this]; exact Submonoid.mul_mem _ (Submonoid.mul_mem _ h12 h23) h21
    · have : S1 * (S4 * S3) * S1 =
          ((S1 * S2) * (S2 * S3) * (S3 * S4)) * ((S3 * S2) * (S2 * S1)) := by decide
      rw [this]
      exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ h12 h23) h34)
        (Submonoid.mul_mem _ h32 h21)
  refine Submonoid.closure_induction (motive := fun M _ ↦ S1 * M * S1 ∈ apollonianSOMonoid)
    (fun M hM ↦ hgen M hM)
    (by rw [Matrix.mul_one, S1_sq]; exact Submonoid.one_mem _)
    (fun x y _ _ hx hy ↦ by
      have heq : S1 * (x * y) * S1 = (S1 * x * S1) * (S1 * y * S1) := by
        simp only [Matrix.mul_assoc]
        have : S1 * (S1 * (y * S1)) = y * S1 := by rw [← Matrix.mul_assoc, S1_sq, Matrix.one_mul]
        rw [this]
      rw [heq]; exact Submonoid.mul_mem _ hx hy) hh

private lemma apollonianMonoid_mem_so_or_S1_mul {h : Matrix (Fin 4) (Fin 4) ℤ}
    (hh : h ∈ apollonianMonoid) :
    h ∈ apollonianSOMonoid ∨ S1 * h ∈ apollonianSOMonoid := by
  have h12 : S1 * S2 ∈ apollonianSOMonoid := Submonoid.subset_closure (by simp)
  have h23 : S2 * S3 ∈ apollonianSOMonoid := Submonoid.subset_closure (by simp)
  have h34 : S3 * S4 ∈ apollonianSOMonoid := Submonoid.subset_closure (by simp)
  have hS1S3 : S1 * S3 ∈ apollonianSOMonoid := by
    have : S1 * S3 = (S1 * S2) * (S2 * S3) := by decide
    rw [this]; exact Submonoid.mul_mem _ h12 h23
  have hS1S4 : S1 * S4 ∈ apollonianSOMonoid := by
    have : S1 * S4 = (S1 * S2) * (S2 * S3) * (S3 * S4) := by decide
    rw [this]; exact Submonoid.mul_mem _ (Submonoid.mul_mem _ h12 h23) h34
  refine Submonoid.closure_induction
    (motive := fun M _ ↦ M ∈ apollonianSOMonoid ∨ S1 * M ∈ apollonianSOMonoid)
    (fun M hM ↦ by
      rcases hM with rfl | rfl | rfl | rfl
      · right; rw [S1_sq]; exact Submonoid.one_mem _
      · right; exact h12
      · right; exact hS1S3
      · right; exact hS1S4)
    (Or.inl (Submonoid.one_mem _))
    (fun x y _ _ hx hy ↦ by
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact Or.inl (Submonoid.mul_mem _ hx hy)
      · right
        have heq : S1 * (x * y) = (S1 * x * S1) * (S1 * y) := by
          simp only [Matrix.mul_assoc]
          have : S1 * (S1 * y) = y := by rw [← Matrix.mul_assoc, S1_sq, Matrix.one_mul]
          rw [this]
        rw [heq]; exact Submonoid.mul_mem _ (apollonianSO_mul_S1_mem x hx) hy
      · right
        rw [← Matrix.mul_assoc]; exact Submonoid.mul_mem _ hx hy
      · left
        have heq : x * y = (S1 * (S1 * x) * S1) * (S1 * y) := by
          simp only [Matrix.mul_assoc]
          have h1 : S1 * (S1 * y) = y := by rw [← Matrix.mul_assoc, S1_sq, Matrix.one_mul]
          have h2 : S1 * (S1 * (x * y)) = x * y := by rw [← Matrix.mul_assoc, S1_sq, Matrix.one_mul]
          rw [h1, h2]
        rw [heq]; exact Submonoid.mul_mem _ (apollonianSO_mul_S1_mem (S1 * x) hx) hy) hh

/-- **Orientation-Preserving Coordinate Lift**:
for every `h ∈ apollonianMonoid`, `v₀ : Fin 4 → ℤ`, and `i : Fin 4`, there exists
`γ : apollonianSpinGroup` such that `(apollonianSpinToSO γ *ᵥ v₀) i = (h *ᵥ v₀) i`. -/
theorem apollonianMonoid_exists_spin_coord {h : Matrix (Fin 4) (Fin 4) ℤ}
    (hh : h ∈ apollonianMonoid) (v₀ : Fin 4 → ℤ) (i : Fin 4) :
    ∃ γ : apollonianSpinGroup, (apollonianSpinToSO γ *ᵥ v₀) i = (h *ᵥ v₀) i := by
  rcases apollonianMonoid_mem_so_or_S1_mul hh with hso | hS1
  · obtain ⟨γ, hγ⟩ := apollonianSpinToSO_surjective_apollonianSOMonoid hso
    exact ⟨γ, by rw [hγ]⟩
  · fin_cases i
    · have hS2 : S2 * h ∈ apollonianSOMonoid := by
        have h21 : S2 * S1 ∈ apollonianSOMonoid := Submonoid.subset_closure (by simp)
        have heq : S2 * h = (S2 * S1) * (S1 * h) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc S1 S1 h, S1_sq, Matrix.one_mul]
        rw [heq]; exact Submonoid.mul_mem _ h21 hS1
      obtain ⟨γ, hγ⟩ := apollonianSpinToSO_surjective_apollonianSOMonoid hS2
      refine ⟨γ, ?_⟩
      rw [hγ, ← Matrix.mulVec_mulVec]
      simp [S2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · obtain ⟨γ, hγ⟩ := apollonianSpinToSO_surjective_apollonianSOMonoid hS1
      refine ⟨γ, ?_⟩
      rw [hγ, ← Matrix.mulVec_mulVec]
      simp [S1, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · obtain ⟨γ, hγ⟩ := apollonianSpinToSO_surjective_apollonianSOMonoid hS1
      refine ⟨γ, ?_⟩
      rw [hγ, ← Matrix.mulVec_mulVec]
      simp [S1, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · obtain ⟨γ, hγ⟩ := apollonianSpinToSO_surjective_apollonianSOMonoid hS1
      refine ⟨γ, ?_⟩
      rw [hγ, ← Matrix.mulVec_mulVec]
      simp [S1, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- **Admissibility $\implies$ Spin-Group Local Representability at `3` and `2^11`**:
every `n ∈ admissibleCurvatures v₀` has a coordinate `i : Fin 4` at which `n` is locally
represented by `varjuGammaBar 3` mod `3` and by `varjuGammaBar (4 * 2^11)` mod `2^11`. -/
theorem admissibleCurvatures_exists_spin_local (v₀ : Fin 4 → ℤ) {n : ℤ}
    (hn : n ∈ admissibleCurvatures v₀) :
    ∃ i : Fin 4,
      (∃ g : varjuGammaBar 3, apollonianSpinPhase v₀ i 3 g ≡ n [ZMOD 3]) ∧
      (∃ g : varjuGammaBar (4 * 2 ^ 11),
        ((2 ^ 11 : ℕ) : ℤ) ∣ apollonianSpinPhaseFull v₀ i (2 ^ 11) g - n) := by
  obtain ⟨h, hh, i, hmod⟩ := hn (3 * 2 ^ 11) (by norm_num)
  obtain ⟨γ, hγ⟩ := apollonianMonoid_exists_spin_coord hh v₀ i
  refine ⟨i, ?_, ?_⟩
  · refine ⟨apollonianSpinMod 3 γ, ?_⟩
    have hph : (apollonianSpinToSO γ *ᵥ v₀) i ≡
        apollonianSpinPhase v₀ i 3 (apollonianSpinMod 3 γ) [ZMOD 3] :=
      apollonianSpinToSO_curv_modEq_phase v₀ i 3 (by decide : Odd 3) γ
    have hmod3 : (h *ᵥ v₀) i ≡ n [ZMOD 3] :=
      Int.ModEq.of_dvd (by norm_num : (3 : ℤ) ∣ ((3 * 2 ^ 11 : ℕ) : ℤ)) hmod
    rw [← hγ] at hmod3
    exact hph.symm.trans hmod3
  · refine ⟨apollonianSpinMod (4 * 2 ^ 11) γ, ?_⟩
    have hph : (apollonianSpinToSO γ *ᵥ v₀) i ≡
        apollonianSpinPhaseFull v₀ i (2 ^ 11)
          (apollonianSpinMod (4 * 2 ^ 11) γ) [ZMOD (2 ^ 11 : ℕ)] :=
      apollonianSpinToSO_curv_modEq_phaseFull v₀ i (2 ^ 11) γ
    have hmod2 : (h *ᵥ v₀) i ≡ n [ZMOD (2 ^ 11 : ℕ)] :=
      Int.ModEq.of_dvd (by norm_num : ((2 ^ 11 : ℕ) : ℤ) ∣ ((3 * 2 ^ 11 : ℕ) : ℤ)) hmod
    rw [← hγ] at hmod2
    exact Int.modEq_iff_dvd.mp (hph.symm.trans hmod2).symm

/-- **Unconditional Full-Modulus Singular-Series Lower Bound for Admissible Curvatures**:
for every `ε > 0`, there exist `c_S > 0` and `C_Q > 0` such that for every primitive Descartes
quadruple `v₀`, every `n ≥ 1` with `(n : ℤ) ∈ admissibleCurvatures v₀`, and every `Q₀ ≥ 2^13`
with `C_Q * n^(4 * ε) ≤ Q₀`, there exists `i : Fin 4` such that the full-modulus truncated
singular series at coordinate `i` satisfies `c_S * n^(-ε) ≤ Re(∑_{1 ≤ q < Q₀} σ_q(n))`. -/
theorem apollonian_singularSeries_lower_of_admissible (ε : ℝ) (hε : 0 < ε) :
    ∃ c_S C_Q : ℝ, 0 < c_S ∧ 0 < C_Q ∧
      ∀ (n Q₀ : ℕ) (v₀ : Fin 4 → ℤ),
        1 ≤ n → 2 ^ 13 ≤ Q₀ → C_Q * (n : ℝ) ^ (4 * ε) ≤ (Q₀ : ℝ) →
        descartesForm v₀ = 0 →
        Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) = 1 →
        (n : ℤ) ∈ admissibleCurvatures v₀ →
        ∃ i : Fin 4,
          c_S * (n : ℝ) ^ (-ε) ≤
            (∑ q ∈ Finset.Ico 1 Q₀,
              apollonianLocalDensityFull0 v₀ i (n : ℤ) q).re := by
  obtain ⟨c_S, C_Q, hc_S, hC_Q, hlow⟩ := apollonian_singularSeries_full_lower ε hε
  refine ⟨c_S, C_Q, hc_S, hC_Q,
    fun n Q₀ v₀ hn hQ₀ hQ₀_ge hdesc hprim hadm ↦ ?_⟩
  obtain ⟨i, hrep3, hrep2⟩ := admissibleCurvatures_exists_spin_local v₀ hadm
  have hprim_p : ∀ p : ℕ, Nat.Prime p → p < Q₀ → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j := by
    intro p hp _
    by_contra hall
    push Not at hall
    have hdvd : (p : ℤ) ∣ (Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) : ℤ) := by
      refine Int.dvd_coe_gcd (hall 0) (Int.dvd_coe_gcd (hall 1) (Int.dvd_coe_gcd (hall 2) (hall 3)))
    rw [hprim] at hdvd
    have hp1 : p ∣ 1 := Int.ofNat_dvd.mp hdvd
    exact hp.not_dvd_one hp1
  exact ⟨i, hlow n Q₀ v₀ i hn hQ₀ hQ₀_ge hdesc hprim_p hrep3 hrep2⟩

/-! ### 2. Unconditional $L^1$ Möbius-Truncation Bound & Continuity of `bilinearExpSumMain` -/

private lemma continuous_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun θ ↦ ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun θ ↦ ∑ i ∈ s, f i θ) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

private lemma integral_finset_sum_01 {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ θ in (0 : ℝ)..1, (∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in (0 : ℝ)..1, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun θ ↦ ∑ i ∈ s, f i θ) :=
      continuous_finset_sum_complex s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [intervalIntegral.integral_add (h1.intervalIntegrable 0 1) (h2.intervalIntegrable 0 1),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_exp_two_pi_I_int (k : ℤ) :
    ∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hk)
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (c * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 := h1.cexp.div_const c
      have hsimp : Complex.exp (c * (x : ℂ)) * c / c = Complex.exp (c * (x : ℂ)) :=
        mul_div_cancel_right₀ _ hc
      simpa [hsimp] using h2
    have hcont : Continuous (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    have hexp1 : Complex.exp c = 1 := by
      have harg : c = (k : ℂ) * (2 * Real.pi * Complex.I) := by simp only [c]; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hexp1]

private lemma fourierCoeffUnit_bilinearExpSumTail (v₀ : Fin 4 → ℤ)
    (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X U : ℕ) (n : ℤ) :
    fourierCoeffUnit (bilinearExpSumTail v₀ Ω X U) n =
      ∑ d ∈ Finset.Ioc U X, ((moebius d : ℤ) : ℂ) *
        ∑ g ∈ Ω, ∑ uv ∈ nonzeroBox (X / d),
          if (d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 - (g *ᵥ v₀) 0 = n
          then (1 : ℂ) else 0 := by
  dsimp only [fourierCoeffUnit, bilinearExpSumTail, bilinearExpSumSlice]
  have hcont : ∀ d ∈ Finset.Ioc U X, ∀ g ∈ Ω, ∀ uv ∈ nonzeroBox (X / d),
      Continuous (fun θ : ℝ ↦ ((moebius d : ℤ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
          (((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 - (g *ᵥ v₀) 0 : ℤ) : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ))) := by
    intro d _ g _ uv _
    exact (continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [integral_finset_sum_01 _ _ (fun d hd ↦
    continuous_finset_sum_complex _ _ fun g hg ↦
      continuous_finset_sum_complex _ _ fun uv huv ↦ hcont d hd g hg uv huv)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [integral_finset_sum_01 _ _ (fun g hg ↦
    continuous_finset_sum_complex _ _ fun uv huv ↦ hcont d hd g hg uv huv)]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  rw [integral_finset_sum_01 _ _ (fun uv huv ↦ hcont d hd g hg uv huv)]
  refine Finset.sum_congr rfl fun uv huv ↦ ?_
  have hpull' : (fun θ : ℝ ↦ ((moebius d : ℤ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
        (((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 - (g *ᵥ v₀) 0 : ℤ) : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ))) =
      fun θ : ℝ ↦ ((moebius d : ℤ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 - (g *ᵥ v₀) 0 - n : ℤ) : ℂ)) *
          (θ : ℂ)) := by
    ext θ
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hpull', intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int]
  congr 1
  by_cases h : (d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 - (g *ᵥ v₀) 0 = n
  · simp [h]
  · simp [h, sub_ne_zero.mpr h]

/-- **Unconditional $L^1$ Möbius-Truncation Error Bound**:
for any finite ensemble `Ω`, `1 ≤ U ≤ X`, and `N : ℕ`,
$$\sum_{n = 0}^{N} \left|\mathcal{R}_N(n) - \operatorname{Re}\!\left(
  \widehat{\mathcal{R}_N^U}(n)\right)\right| \le \frac{9 \, |\Omega| \, X^2}{U}.$$ -/
theorem bilinearRepCount_sub_main_L1_le (v₀ : Fin 4 → ℤ)
    (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) {X U : ℕ} (hU : 1 ≤ U) (hUX : U ≤ X) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1),
      |(bilinearRepCount v₀ Ω X (n : ℤ) : ℝ) -
        (fourierCoeffUnit (bilinearExpSumMain v₀ Ω X U) (n : ℤ)).re| ≤
      9 * (Ω.card : ℝ) * (X : ℝ) ^ 2 / (U : ℝ) := by
  have hdiff_eq : ∀ n : ℕ,
      (bilinearRepCount v₀ Ω X (n : ℤ) : ℝ) -
        (fourierCoeffUnit (bilinearExpSumMain v₀ Ω X U) (n : ℤ)).re =
      (fourierCoeffUnit (bilinearExpSumTail v₀ Ω X U) (n : ℤ)).re := by
    intro n
    have hrep := bilinearRepCount_eq_fourierCoeff v₀ Ω X (n : ℤ)
    have hsplit : fourierCoeffUnit (bilinearExpSum v₀ Ω X) (n : ℤ) =
        fourierCoeffUnit (bilinearExpSumMain v₀ Ω X U) (n : ℤ) +
          fourierCoeffUnit (bilinearExpSumTail v₀ Ω X U) (n : ℤ) := by
      dsimp only [fourierCoeffUnit]
      have hfun : (fun θ : ℝ ↦ bilinearExpSum v₀ Ω X θ *
            Complex.exp (-2 * Real.pi * Complex.I * (n : ℤ) * θ)) =
          fun θ : ℝ ↦
            bilinearExpSumMain v₀ Ω X U θ *
              Complex.exp (-2 * Real.pi * Complex.I * (n : ℤ) * θ) +
            bilinearExpSumTail v₀ Ω X U θ *
              Complex.exp (-2 * Real.pi * Complex.I * (n : ℤ) * θ) := by
        ext θ; rw [bilinearExpSum_eq_main_add_tail v₀ Ω hUX θ, add_mul]
      rw [hfun, intervalIntegral.integral_add]
      · refine Continuous.intervalIntegrable ?_ 0 1
        refine Continuous.mul ?_ (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))
        unfold bilinearExpSumMain bilinearExpSumSlice
        refine continuous_finset_sum_complex _ _ fun d _ ↦ continuous_const.mul
          (continuous_finset_sum_complex _ _ fun g _ ↦
            continuous_finset_sum_complex _ _ fun uv _ ↦
              Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
                continuous_const))
      · refine Continuous.intervalIntegrable ?_ 0 1
        refine Continuous.mul ?_ (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))
        unfold bilinearExpSumTail bilinearExpSumSlice
        refine continuous_finset_sum_complex _ _ fun d _ ↦ continuous_const.mul
          (continuous_finset_sum_complex _ _ fun g _ ↦
            continuous_finset_sum_complex _ _ fun uv _ ↦
              Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
                continuous_const))
    have hre : (bilinearRepCount v₀ Ω X (n : ℤ) : ℝ) =
        (fourierCoeffUnit (bilinearExpSum v₀ Ω X) (n : ℤ)).re := by
      rw [← hrep]; simp
    rw [hre, hsplit, Complex.add_re]; ring
  simp_rw [hdiff_eq]
  -- Bound each `|Re(fourierCoeffUnit tail n)|` by `‖fourierCoeffUnit tail n‖` and swap sums
  have hpt : ∀ n : ℕ,
      |(fourierCoeffUnit (bilinearExpSumTail v₀ Ω X U) (n : ℤ)).re| ≤
      ∑ d ∈ Finset.Ioc U X, ∑ g ∈ Ω, ∑ uv ∈ nonzeroBox (X / d),
        if (d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 - (g *ᵥ v₀) 0 = (n : ℤ)
        then (1 : ℝ) else 0 := by
    intro n
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [fourierCoeffUnit_bilinearExpSumTail]
    calc ‖∑ d ∈ Finset.Ioc U X, ((moebius d : ℤ) : ℂ) *
            ∑ g ∈ Ω, ∑ uv ∈ nonzeroBox (X / d),
              if (d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 - (g *ᵥ v₀) 0 = (n : ℤ)
              then (1 : ℂ) else 0‖
        ≤ ∑ d ∈ Finset.Ioc U X, ‖((moebius d : ℤ) : ℂ) *
            ∑ g ∈ Ω, ∑ uv ∈ nonzeroBox (X / d),
              if (d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 - (g *ᵥ v₀) 0 = (n : ℤ)
              then (1 : ℂ) else 0‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ Finset.Ioc U X, ∑ g ∈ Ω, ∑ uv ∈ nonzeroBox (X / d),
            if (d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 - (g *ᵥ v₀) 0 = (n : ℤ)
            then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          rw [norm_mul]
          have hmoeb : ‖((moebius d : ℤ) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]
            have : |moebius d| ≤ 1 := by
              by_cases hsq : Squarefree d
              · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
            exact_mod_cast this
          calc ‖((moebius d : ℤ) : ℂ)‖ *
                ‖∑ g ∈ Ω, ∑ uv ∈ nonzeroBox (X / d),
                  if (d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 - (g *ᵥ v₀) 0 = (n : ℤ)
                  then (1 : ℂ) else 0‖
              ≤ 1 * ‖∑ g ∈ Ω, ∑ uv ∈ nonzeroBox (X / d),
                  if (d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 - (g *ᵥ v₀) 0 = (n : ℤ)
                  then (1 : ℂ) else 0‖ := mul_le_mul_of_nonneg_right hmoeb (norm_nonneg _)
            _ = ‖∑ g ∈ Ω, ∑ uv ∈ nonzeroBox (X / d),
                  if (d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 - (g *ᵥ v₀) 0 = (n : ℤ)
                  then (1 : ℂ) else 0‖ := one_mul _
            _ ≤ ∑ g ∈ Ω, ‖∑ uv ∈ nonzeroBox (X / d),
                  if (d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 - (g *ᵥ v₀) 0 = (n : ℤ)
                  then (1 : ℂ) else 0‖ := norm_sum_le _ _
            _ ≤ ∑ g ∈ Ω, ∑ uv ∈ nonzeroBox (X / d),
                  if (d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 - (g *ᵥ v₀) 0 = (n : ℤ)
                  then (1 : ℝ) else 0 := by
                refine Finset.sum_le_sum fun g _ ↦ (norm_sum_le _ _).trans
                  (Finset.sum_le_sum fun uv _ ↦ by split_ifs <;> simp)
  -- Swap sums and use `∑ n ∈ range (N + 1), (if val = n then 1 else 0) ≤ 1`
  have hswap : ∑ n ∈ Finset.range (N + 1),
        ∑ d ∈ Finset.Ioc U X, ∑ g ∈ Ω, ∑ uv ∈ nonzeroBox (X / d),
          (if (d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 - (g *ᵥ v₀) 0 = (n : ℤ)
           then (1 : ℝ) else 0) ≤
      ∑ d ∈ Finset.Ioc U X, (Ω.card : ℝ) * ((nonzeroBox (X / d)).card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    rw [Finset.sum_comm]
    calc ∑ g ∈ Ω, ∑ n ∈ Finset.range (N + 1), ∑ uv ∈ nonzeroBox (X / d),
            (if (d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 - (g *ᵥ v₀) 0 = (n : ℤ)
             then (1 : ℝ) else 0)
        ≤ ∑ _g ∈ Ω, ((nonzeroBox (X / d)).card : ℝ) := by
          refine Finset.sum_le_sum fun g _ ↦ ?_
          rw [Finset.sum_comm]
          calc ∑ uv ∈ nonzeroBox (X / d), ∑ n ∈ Finset.range (N + 1),
                  (if (d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 - (g *ᵥ v₀) 0 = (n : ℤ)
                   then (1 : ℝ) else 0)
              ≤ ∑ _uv ∈ nonzeroBox (X / d), (1 : ℝ) := by
                refine Finset.sum_le_sum fun uv _ ↦ ?_
                set val := (d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 - (g *ᵥ v₀) 0
                by_cases hmem : ∃ n ∈ Finset.range (N + 1), val = (n : ℤ)
                · obtain ⟨n₀, hn₀, hval⟩ := hmem
                  rw [Finset.sum_eq_single n₀]
                  · simp [hval]
                  · intro n _ hne
                    have : val ≠ (n : ℤ) := by rw [hval]; exact_mod_cast hne.symm
                    simp [this]
                  · intro hnot; exact absurd hn₀ hnot
                · push Not at hmem
                  have : ∑ n ∈ Finset.range (N + 1), (if val = (n : ℤ) then (1 : ℝ) else 0) = 0 :=
                    Finset.sum_eq_zero fun n hn ↦ by simp [hmem n hn]
                  linarith
            _ = ((nonzeroBox (X / d)).card : ℝ) := by simp
      _ = (Ω.card : ℝ) * ((nonzeroBox (X / d)).card : ℝ) := by simp
  -- Bound `∑ d ∈ Ioc U X, #Ω * #(nonzeroBox (X / d)) ≤ 9 * #Ω * X² / U`
  have hbox_tail : ∑ d ∈ Finset.Ioc U X, (Ω.card : ℝ) * ((nonzeroBox (X / d)).card : ℝ) ≤
      9 * (Ω.card : ℝ) * (X : ℝ) ^ 2 / (U : ℝ) := by
    have hcard_box : ∀ d ∈ Finset.Ioc U X,
        ((nonzeroBox (X / d)).card : ℝ) ≤ 9 * ((X : ℝ) ^ 2 / (d : ℝ) ^ 2) := by
      intro d hd
      have hd_pos : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
      have hd_leX : d ≤ X := (Finset.mem_Ioc.mp hd).2
      have h1 : (nonzeroBox (X / d)).card ≤ (2 * (X / d) + 1) ^ 2 := by
        dsimp only [nonzeroBox]
        have hicc : (Finset.Icc (-((X / d : ℕ) : ℤ)) ((X / d : ℕ) : ℤ)).card = 2 * (X / d) + 1 := by
          rw [Int.card_Icc]; omega
        calc ((Finset.Icc (-((X / d : ℕ) : ℤ)) ((X / d : ℕ) : ℤ) ×ˢ
                Finset.Icc (-((X / d : ℕ) : ℤ)) ((X / d : ℕ) : ℤ)).erase (0, 0)).card
            ≤ (Finset.Icc (-((X / d : ℕ) : ℤ)) ((X / d : ℕ) : ℤ) ×ˢ
                Finset.Icc (-((X / d : ℕ) : ℤ)) ((X / d : ℕ) : ℤ)).card :=
              Finset.card_erase_le
          _ = (2 * (X / d) + 1) ^ 2 := by
              rw [Finset.card_product, hicc, sq]
      have hxd_ge1 : 1 ≤ X / d := Nat.div_pos hd_leX hd_pos
      have h2 : 2 * (X / d) + 1 ≤ 3 * (X / d) := by omega
      have h3 : ((nonzeroBox (X / d)).card : ℝ) ≤ 9 * ((X / d : ℕ) : ℝ) ^ 2 := by
        have hnat : (nonzeroBox (X / d)).card ≤ 9 * (X / d) ^ 2 := by
          calc (nonzeroBox (X / d)).card ≤ (2 * (X / d) + 1) ^ 2 := h1
            _ ≤ (3 * (X / d)) ^ 2 := Nat.pow_le_pow_left h2 2
            _ = 9 * (X / d) ^ 2 := by ring
        exact_mod_cast hnat
      have h4 : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) :=
        Nat.cast_div_le
      calc ((nonzeroBox (X / d)).card : ℝ)
          ≤ 9 * ((X / d : ℕ) : ℝ) ^ 2 := h3
        _ ≤ 9 * ((X : ℝ) / (d : ℝ)) ^ 2 := by gcongr
        _ = 9 * ((X : ℝ) ^ 2 / (d : ℝ) ^ 2) := by rw [div_pow]
    have htele : ∑ d ∈ Finset.Ioc U X, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / (U : ℝ) := by
      have hterm : ∀ d ∈ Finset.Ioc U X,
          (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / ((d : ℝ) - 1) - 1 / (d : ℝ) := by
        intro d hd
        have hd_gt : U < d := (Finset.mem_Ioc.mp hd).1
        have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
        have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
        have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
        rw [div_sub_div _ _ hdm1_pos.ne' hd_pos.ne', one_mul, mul_one,
          show (d : ℝ) - ((d : ℝ) - 1) = 1 by ring,
          div_le_div_iff₀ (sq_pos_of_pos hd_pos) (mul_pos hdm1_pos hd_pos)]
        nlinarith
      calc ∑ d ∈ Finset.Ioc U X, (1 : ℝ) / (d : ℝ) ^ 2
          ≤ ∑ d ∈ Finset.Ioc U X, (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) := Finset.sum_le_sum hterm
        _ = 1 / (U : ℝ) - 1 / (X : ℝ) := by
            have hsum_eq : ∀ k : ℕ,
                ∑ d ∈ Finset.Ioc U (U + k), (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) =
                  1 / (U : ℝ) - 1 / ((U + k : ℕ) : ℝ) := by
              intro k
              induction k with
              | zero => simp
              | succ k ih =>
                have hsplit : Finset.Ioc U (U + (k + 1)) =
                    insert (U + k + 1) (Finset.Ioc U (U + k)) := by
                  ext d; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
                rw [hsplit, Finset.sum_insert (by simp), ih]
                push_cast; ring
            have hX_eq : X = U + (X - U) := (Nat.add_sub_of_le hUX).symm
            conv_lhs => rw [hX_eq]
            rw [hsum_eq (X - U), ← hX_eq]
        _ ≤ 1 / (U : ℝ) := by linarith [div_nonneg zero_le_one (Nat.cast_nonneg (α := ℝ) X)]
    calc ∑ d ∈ Finset.Ioc U X, (Ω.card : ℝ) * ((nonzeroBox (X / d)).card : ℝ)
        ≤ ∑ d ∈ Finset.Ioc U X, (Ω.card : ℝ) * (9 * ((X : ℝ) ^ 2 / (d : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun d hd ↦
            mul_le_mul_of_nonneg_left (hcard_box d hd) (Nat.cast_nonneg _)
      _ = 9 * (Ω.card : ℝ) * (X : ℝ) ^ 2 * ∑ d ∈ Finset.Ioc U X, (1 : ℝ) / (d : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ by ring
      _ ≤ 9 * (Ω.card : ℝ) * (X : ℝ) ^ 2 * (1 / (U : ℝ)) :=
          mul_le_mul_of_nonneg_left htele (by positivity)
      _ = 9 * (Ω.card : ℝ) * (X : ℝ) ^ 2 / (U : ℝ) := by ring
  exact (Finset.sum_le_sum fun n _ ↦ hpt n).trans (hswap.trans hbox_tail)

/-- Continuity of `bilinearExpSumMain v₀ Ω X U`. -/
theorem continuous_bilinearExpSumMain (v₀ : Fin 4 → ℤ)
    (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X U : ℕ) :
    Continuous (bilinearExpSumMain v₀ Ω X U) := by
  unfold bilinearExpSumMain bilinearExpSumSlice
  refine continuous_finset_sum_complex _ _ fun d _ ↦ continuous_const.mul
    (continuous_finset_sum_complex _ _ fun g _ ↦ continuous_finset_sum_complex _ _ fun uv _ ↦
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const))

/-! ### 3. End-to-End Concrete Circle-Method Theorem for `MainTheoremStatement v₀` -/

/-- **Concrete Apollonian Circle-Method Theorem (`MainTheoremStatement v₀`)**:
Wires all unconditionally proved concrete Apollonian components:
1. `apollonianOrbitFinset R` (`apollonianOrbitFinset_repCount_mem_gasket`),
2. `bilinearExpSumMain v₀ (apollonianOrbitFinset R) X U` (`bilinearRepCount_sub_main_L1_le`,
   `continuous_bilinearExpSumMain`),
3. Full-modulus truncated singular series `apollonian_singularSeries_lower_of_admissible`,
into `fourier_circle_method_to_MainTheorem`, reducing `MainTheoremStatement v₀` directly to the
concrete major-arc lower bound and minor-arc $L^2$ saving on `bilinearExpSumMain`. -/
theorem mainTheorem_of_concrete_apollonian_circle_method (v₀ : Fin 4 → ℤ)
    (α β δ η ε c₁ c₂ C₂ C₃ : ℝ)
    (hη1 : η < 1)
    (hε0 : 0 < ε) (hε1 : ε < η / 4) (hε2 : ε < (β - 2 * α) / 2)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃)
    (hconcrete : descartesForm v₀ = 0 →
      Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) = 1 →
      ∀ N : ℕ, 1 ≤ N →
        ∃ (R : ℝ) (X U : ℕ) (T_arc : ℝ → ℂ) (M_N singSeries : ℕ → ℝ),
          1 ≤ U ∧ U ≤ X ∧
          Continuous T_arc ∧
          9 * ((apollonianOrbitFinset R).card : ℝ) * (X : ℝ) ^ 2 / (U : ℝ) ≤
            C₂ * (N : ℝ) ^ δ * ((N : ℝ) ^ α) ^ 2 / (N : ℝ) ^ β ∧
          (∀ n : ℕ, n ∈ Finset.Ioc (N / 2) N → (n : ℤ) ∈ admissibleCurvatures v₀ →
            c₂ * ((N + 1 : ℕ) : ℝ) ^ (-ε) ≤ singSeries n) ∧
          (∀ n : ℕ, n ∈ Finset.Ioc (N / 2) N → (n : ℤ) ∈ admissibleCurvatures v₀ →
            2 * c₁ * singSeries n * (N : ℝ) ^ (δ - 1) ≤ M_N n) ∧
          (open scoped Classical in
          ∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n : ℕ ↦ (n : ℤ) ∈ admissibleCurvatures v₀),
            |M_N n - (majorArcTerm T_arc
              (bilinearExpSumMain v₀ (apollonianOrbitFinset R) X U) n).re| ≤
              C₂ * (N : ℝ) ^ δ * ((N : ℝ) ^ α) ^ 2 / (N : ℝ) ^ β) ∧
          (∫ θ in (0 : ℝ)..1,
              ‖1 - T_arc θ‖ ^ 2 * ‖bilinearExpSumMain v₀ (apollonianOrbitFinset R) X U θ‖ ^ 2 ≤
            C₃ * ((N + 1 : ℕ) : ℝ) * (N : ℝ) ^ (2 * (δ - 1)) * ((N + 1 : ℕ) : ℝ) ^ (-η))) :
    MainTheoremStatement v₀ := by
  refine fourier_circle_method_to_MainTheorem v₀ α β δ η ε c₁ c₂ C₂ C₃
    hη1 hε0 hε1 hε2 hc₁ hc₂ hC₂ hC₃ fun hdesc hprim N hN ↦ ?_
  obtain ⟨R, X, U, T_arc, M_N, singSeries, hU, hUX, hT_cont, htail_le, hsing, hM_lb,
    hM_l1, hminor_l2⟩ := hconcrete hdesc hprim N hN
  let Ω := apollonianOrbitFinset R
  let Rhat := bilinearExpSumMain v₀ Ω X U
  let R_N : ℕ → ℝ := fun n ↦ (bilinearRepCount v₀ Ω X (n : ℤ) : ℝ)
  have hRhat_cont : Continuous Rhat := continuous_bilinearExpSumMain v₀ Ω X U
  refine ⟨T_arc, Rhat, R_N, M_N, singSeries, ?_, ?_, ?_, ?_, hsing, hM_lb, hM_l1, hminor_l2, ?_⟩
  · intro n hne
    have hpos : 0 < bilinearRepCount v₀ Ω X (n : ℤ) := by
      dsimp only [R_N] at hne
      exact Nat.pos_of_ne_zero (by exact_mod_cast hne)
    exact apollonianOrbitFinset_repCount_mem_gasket hdesc hpos
  · intro n _
    exact ((hT_cont.mul hRhat_cont).mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 1
  · intro n _
    exact (((continuous_const.sub hT_cont).mul hRhat_cont).mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 1
  · exact ((((continuous_const.sub hT_cont).mul hRhat_cont).norm).pow 2).intervalIntegrable 0 1
  · exact (bilinearRepCount_sub_main_L1_le v₀ Ω hU hUX N).trans htail_le

end Papers.arxiv_1205_4416
