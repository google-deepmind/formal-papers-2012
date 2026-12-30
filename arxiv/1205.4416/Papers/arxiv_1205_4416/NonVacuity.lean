/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.AppendixACRT
public import Papers.arxiv_1205_4416.AppendixALocal
public import Papers.arxiv_1205_4416.AppendixALocalP3
public import Papers.arxiv_1205_4416.AppendixALocalSmallPrimes
public import Papers.arxiv_1205_4416.AppendixASpectralGap
public import Papers.arxiv_1205_4416.CircleMethodReduction
public import Papers.arxiv_1205_4416.DispersionAssembly
public import Papers.arxiv_1205_4416.ExponentialSums
public import Papers.arxiv_1205_4416.ExponentialSumsLemma59
public import Papers.arxiv_1205_4416.ExponentialSumsSection5
public import Papers.arxiv_1205_4416.FourierCircleMethod
public import Papers.arxiv_1205_4416.HyperbolicSpace
public import Papers.arxiv_1205_4416.InfiniteVolumeCounting
public import Papers.arxiv_1205_4416.LocalAnalysis
public import Papers.arxiv_1205_4416.MainTheoremPipeline
public import Papers.arxiv_1205_4416.MajorMinorAssembly
public import Papers.arxiv_1205_4416.MinorArcDispersion
public import Papers.arxiv_1205_4416.OscillatoryIntegrals
public import Papers.arxiv_1205_4416.PattersonSullivan
public import Papers.arxiv_1205_4416.Section4Counting
public import Papers.arxiv_1205_4416.SingularSeries
public import Papers.arxiv_1205_4416.SpectralTransference

/-!
# Non-Vacuity Witnesses

Unconditional joint-hypothesis witnesses instantiating the main algebraic, local-analytic,
spectral-transference, and circle-method reduction theorems in `Papers.arxiv_1205_4416`.
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix

-- Witness for Descartes form and Figure 1 root quadruple
example : descartesForm rootQuadrupleFig1 = 0 ∧
    Int.gcd (rootQuadrupleFig1 0) (Int.gcd (rootQuadrupleFig1 1)
      (Int.gcd (rootQuadrupleFig1 2) (rootQuadrupleFig1 3))) = 1 :=
  ⟨rootQuadrupleFig1_descartes, rootQuadrupleFig1_primitive⟩

-- Witness for Lemma 2.1 on Figure 1 root quadruple
example : (xiMat 1 0 1 1 *ᵥ rootQuadrupleFig1) 3 =
    4 * quadFormCoeffA rootQuadrupleFig1 * 1 ^ 2 +
      4 * quadFormCoeffB rootQuadrupleFig1 * 1 * 1 +
      quadFormCoeffC rootQuadrupleFig1 * 1 ^ 2 - rootQuadrupleFig1 0 :=
  (lemma_2_1 1 0 1 1 rootQuadrupleFig1_descartes).left.trans
    (lemma_2_1 1 0 1 1 rootQuadrupleFig1_descartes).right

-- Witness for Lemma 5.11 congruence count (z₁ = 5, k = 2)
example : ((quadCongSet 5 2).card : ℝ) ≤
    (2 : ℝ) ^ (5 : ℕ).primeFactors.card * Real.sqrt (Nat.gcd 5 (2 ^ 2)) :=
  lemma_5_11_cong_count 5 2 (by norm_num)

-- Witness for Lemma 5.12 on (A, B, C, d) = (1, 1, 1, 2)
example : ∃ k ℓ : ℤ, Int.gcd k (Int.gcd ℓ 2) = 1 ∧
    ∀ m n : ℤ, (2 : ℤ) ∣ 1 * m ^ 2 + 2 * 1 * m * n + 1 * n ^ 2 →
      (2 : ℤ) ∣ (m * k + n * ℓ) ^ 2 :=
  lemma_5_12 1 1 1 2 (by norm_num) (by decide) (by norm_num)

-- Witness for Theorem 3.2 -> Theorem 3.1 on concrete parameters
example : (({1, 2} : Finset ℕ).filter (fun _n ↦ (1 : ℝ) < (1 / 2 : ℝ) * 1)).card ≤
    (4 * 1 / (1 * 1) ^ 2) * (4 : ℝ) ^ (1 - (1 / 2 : ℝ) + 2 * (1 / 8 : ℝ)) := by
  simpa using thm_3_1_of_thm_3_2 4 (by norm_num) 1 (3 / 2 : ℝ) (1 / 2 : ℝ) (1 / 8 : ℝ)
    1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)
    (fun _ ↦ by norm_num) {1, 2} (fun n hn ↦ by simp at hn; omega)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by
      rw [one_mul, Real.rpow_neg (by norm_num)]
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
      exact inv_le_one_of_one_le₀ h1)
    (by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
        Nat.cast_ofNat, one_mul, Real.one_rpow, mul_one, one_div, Nat.ofNat_pos,
        mul_nonneg_iff_of_pos_left]
      positivity)

-- Witness for Theorem 3.1 -> Theorem 1.2 on concrete parameters
example : (({1, 2} : Finset ℕ).filter (fun _n ↦ (1 : ℝ) = 0)).card ≤
    (({1, 2} : Finset ℕ) \ {1, 2}).card +
      (1 / (1 * 1)) * ((1 * 1 ^ 2) / 1) * (4 : ℝ) ^ (1 / 8 : ℝ) := by
  simpa using thm_1_2_of_thm_3_1 4 (by norm_num) 1 1 1 (3 / 2 : ℝ) (1 / 8 : ℝ)
    1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ 1) (fun _ ↦ 1) {1, 2} {1, 2} (Finset.Subset.refl _)
    (fun n hn ↦ by simp at hn; omega)
    (fun _ _ ↦ by
      rw [one_mul, one_mul, Real.rpow_neg (by norm_num), Real.one_rpow, mul_one]
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
      exact inv_le_one_of_one_le₀ h1)
    (by norm_num)

-- Witness for Lemma A.2 on G = Equiv.Perm (Fin 2) with k = 2, H = ⊤, gap = 1, and nonzero f
example :
    (Finset.univ.inf' Finset.univ_nonempty fun _i : Fin 2 ↦
        ((Finset.univ : Finset (Equiv.Perm (Fin 2))).card : ℝ) /
          ((Finset.univ : Finset (Equiv.Perm (Fin 2))).card : ℝ) *
          ((1 : ℝ) / (2 * (2 : ℝ) ^ 2))) *
      ∑ g : Equiv.Perm (Fin 2), (if g = 1 then (1 : ℝ) else -1) ^ 2 ≤
      ∑ g : Equiv.Perm (Fin 2), (if g = 1 then (1 : ℝ) else -1) ^ 2 -
        (∑ s ∈ (Finset.univ : Finset (Equiv.Perm (Fin 2))),
          ∑ g : Equiv.Perm (Fin 2),
            (if s * g = 1 then (1 : ℝ) else -1) * (if g = 1 then (1 : ℝ) else -1)) /
          ((Finset.univ : Finset (Equiv.Perm (Fin 2))).card : ℝ) := by
  let G := Equiv.Perm (Fin 2)
  let S : Finset G := Finset.univ
  let H : Fin 2 → Subgroup G := fun _ ↦ ⊤
  let decH : ∀ i, DecidablePred (· ∈ H i) := fun _ _ ↦ isTrue (Subgroup.mem_top _)
  let finH : ∀ i, Fintype (H i) := fun _ ↦ Fintype.ofFinite _
  let f : G → ℝ := fun σ ↦ if σ = 1 then 1 else -1
  have hf0 : ∑ g : G, f g = 0 := by
    have huniv : (Finset.univ : Finset G) = {1, Equiv.swap 0 1} := by decide
    have hne : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    simp [f, hne]
  have hmain := @lemma_A_2_transference G _ _ S Finset.univ_nonempty 2 _ H finH decH
    (fun g ↦ ⟨![g, 1], fun _ ↦ Subgroup.mem_top _, by simp [finProd]⟩)
    (fun _ ↦ 1) (fun _ ↦ zero_le_one) ?_ f hf0
  · simpa [S, H, f] using hmain
  · intro i φ hφ0 _hS
    let _ : DecidablePred (· ∈ H i) := decH i
    let _ : Fintype (H i) := finH i
    have hsum : (∑ s : S.filter (· ∈ H i), ∑ x : H i,
        φ ⟨s.val * x.val, (H i).mul_mem (Finset.mem_filter.mp s.property).right x.property⟩ *
          φ x) = 0 := by
      have hshift : ∀ x : H i, (∑ s : S.filter (· ∈ H i),
          φ ⟨s.val * x.val, (H i).mul_mem (Finset.mem_filter.mp s.property).right x.property⟩) =
          ∑ y : H i, φ y := by
        intro x
        have heq : (∑ s : S.filter (· ∈ H i),
            φ ⟨s.val * x.val,
              (H i).mul_mem (Finset.mem_filter.mp s.property).right x.property⟩) =
            ∑ s : H i, φ (s * x) := by
          refine Fintype.sum_equiv
            (Equiv.ofBijective (fun s : S.filter (· ∈ H i) ↦
              (⟨s.val, (Finset.mem_filter.mp s.property).right⟩ : H i))
              ⟨fun a b h ↦ Subtype.ext (congrArg (Subtype.val : H i → G) h),
               fun y ↦ ⟨⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩⟩, rfl⟩⟩)
            _ _ (fun s ↦ rfl)
        rw [heq]
        exact Fintype.sum_equiv (Equiv.mulRight x) _ _ (fun _ ↦ rfl)
      calc ∑ s : S.filter (· ∈ H i), ∑ x : H i,
              φ ⟨s.val * x.val,
                (H i).mul_mem (Finset.mem_filter.mp s.property).right x.property⟩ * φ x
          = ∑ x : H i, (∑ s : S.filter (· ∈ H i),
              φ ⟨s.val * x.val,
                (H i).mul_mem (Finset.mem_filter.mp s.property).right x.property⟩) * φ x := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ x : H i, (∑ y : H i, φ y) * φ x :=
            Finset.sum_congr rfl fun x _ ↦ by rw [hshift x]
        _ = 0 := by rw [hφ0]; simp_rw [zero_mul, Finset.sum_const_zero]
    rw [hsum, zero_div, sub_zero, one_mul]

-- Witness for Lemma 5.10 on (A, B, C, a) = (1, 0, 1, 1), c₁ = c₂ = T = 1
example : ({(1, 0, 1)} : Finset (ℤ × ℤ × ℤ)).card ≤
    (2 * Nat.floor (1 / 1 : ℝ) + 1) ^ 2 *
      (2 * Nat.floor ((1 / 1 : ℝ) * (1 + 1 / 1)) + 1) ^ 2 :=
  lemma_5_10 (c₁ := 1) (c₂ := 1) (T := 1) one_pos one_pos
    (A := 1) (B := 0) (C := 1) (a := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    {(1, 0, 1)} (fun f' hf' ↦ by
      rw [Finset.mem_singleton] at hf'
      refine ⟨1, 0, 0, 1, ?_, ?_, ?_⟩
      · rw [hf']; simp [quadFormApply]
      · rw [hf']; norm_num
      · rw [hf']; norm_num)

-- Witness for Lemma 5.13 on (A, B, C, d, M) = (1, 1, 1, 2, 2)
example : (((Finset.range 2 ×ˢ Finset.range 2).filter
      (fun p : ℕ × ℕ ↦
        (2 : ℤ) ∣ 1 * (p.1 : ℤ) ^ 2 + 2 * 1 * p.1 * p.2 + 1 * (p.2 : ℤ) ^ 2)).card : ℝ) ≤
    (2 : ℝ) ^ 2 / Real.sqrt 2 + 3 * 2 :=
  lemma_5_13 1 1 1 2 2 (by decide) (by norm_num) (by norm_num) (by norm_num)

-- Witness for SL₂(ℂ)-invariance of hyperbolic distance h3Dist
example : h3Dist (h3Act 1 ⟨0, 1, one_pos⟩) (h3Act 1 ⟨0, 2, two_pos⟩) =
    h3Dist ⟨0, 1, one_pos⟩ ⟨0, 2, two_pos⟩ :=
  h3Dist_h3Act 1 ⟨0, 1, one_pos⟩ ⟨0, 2, two_pos⟩

-- Witness for Lemma 5.5 (odd modulus q₀ = 3)
example : ‖expSumQuad 1 0 1 3 1 0 0‖ ≤ (3 : ℝ) ^ (-(1 / 2 : ℝ)) :=
  lemma_5_5_odd 1 0 1 (by norm_num) (by decide) 1 0 0 (by decide) (by decide)

-- Witness for Section 3.2 Bessel / minor-arc L² bound (T = 0, Rhat = 1, S = {0})
example : ∑ n ∈ ({0} : Finset ℤ), ‖minorArcTerm (fun _ ↦ 0) (fun _ ↦ 1) n‖ ^ 2 ≤
    ∫ _θ in (0 : ℝ)..1, ‖(1 : ℂ) - 0‖ ^ 2 * ‖(1 : ℂ)‖ ^ 2 :=
  minorArc_L2_le (fun _ ↦ 0) (fun _ ↦ 1) {0}
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)

-- Witness for Appendix A Eq. (A.10) unipotent generation at p = 5, m = 1, a = 1
example : inVarjuAk (5 ^ 1) 12
    ⟨!![1, 0; ZiMod.ofZMod (1 : ZMod (5 ^ 1)) * ZiMod.I (5 ^ 1), 1], by
      simp [Matrix.det_fin_two]⟩ :=
  eq_A_5_unip (by decide) (by norm_num) 1 le_rfl 1

-- Witness for Lemma A.4 (p = 5, m = 1, c' = 1 + i ∈ (ℤ[i]/(5))ˣ)
example : inVarjuAk (5 ^ 1) 36
    ⟨!![1, 0; 1 + ZiMod.I (5 ^ 1), 1], by simp [Matrix.det_fin_two]⟩ := by
  have hunit : IsUnit (1 + ZiMod.I (5 ^ 1)) := by
    have h3 : (3 : ZiMod (5 ^ 1)) = 1 + 1 + 1 := by ring
    refine ⟨⟨1 + ZiMod.I (5 ^ 1), 3 * (1 - ZiMod.I (5 ^ 1)), ?_, ?_⟩, rfl⟩ <;>
    · rw [h3]
      ext <;>
        simp only [Nat.reducePow, ZiMod.mul_re, ZiMod.mul_im, ZiMod.add_re, ZiMod.add_im,
          ZiMod.one_re, ZiMod.one_im, ZiMod.sub_re, ZiMod.sub_im, ZiMod.I_re, ZiMod.I_im] <;>
        decide
  exact lemma_A_4_unit_c_in_A36 (by decide) (by norm_num) 1 le_rfl _ hunit

-- Witness for Proposition 5.14 divisor-sum step on (A, B, C, a, M) = (1, 0, 1, 1, 2)
example : ∑ p ∈ Finset.range 2 ×ˢ Finset.range 2,
      Real.sqrt (Nat.gcd (1 * (p.1 : ℤ) ^ 2 - 2 * 0 * (p.1 : ℤ) * (p.2 : ℤ) +
        1 * (p.2 : ℤ) ^ 2).natAbs (4 * 1 ^ 2)) ≤
      (((4 * 1 ^ 2 : ℕ).divisors.card : ℝ)) * (2 * (2 : ℝ) ^ 2 + 6 * (1 : ℝ) * (2 : ℝ)) := by
  simpa using prop_5_14_divisor_sum 1 0 1 1 2 le_rfl (by norm_num) (by decide) (by norm_num)

-- Witness for Lemma A.4 (p = 5, m = 1, full A_72 generation on identity matrix)
example : inVarjuAk (5 ^ 1) 72 (1 : SpecialLinearGroup (Fin 2) (ZiMod (5 ^ 1))) :=
  lemma_A_4 (by decide) (by norm_num) 1 le_rfl 1

-- Witness for Section 5.1 Claim (eq:wStar) with T₁ = 1, q = 121
example : ∃ vStar : Fin 4 → ℤ, vStar ≠ 0 ∧ ∃ zStar : ℤ,
    ∀ γ ∈ ({![1, 0, 0, 0]} : Finset (Fin 4 → ℤ)), ∑ j : Fin 4, γ j * vStar j = zStar :=
  claim_wStar {![1, 0, 0, 0]} ![1, 0, 0, 0] 1 121 1 le_rfl (by norm_num) isCoprime_one_left
    (fun γ hγ j ↦ by
      simp only [Finset.mem_singleton] at hγ
      subst hγ
      fin_cases j <;> decide)
    (fun γ hγ ↦ by
      simp only [Finset.mem_singleton] at hγ
      subst hγ
      simp [Fin.sum_univ_four])

-- Witness for Lemma A.4 (p = 2, m = 8, congruence kernel A_3 generation on identity matrix)
example : inVarjuAk (2 ^ 8) 3 (1 : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ 8))) :=
  lemma_A_4_p2_ker 8 le_rfl 1 (map_one _)

-- Witness for Lemma A.4 (p = 3, m = 1, congruence kernel A_3 generation on identity matrix)
example : inVarjuAk (3 ^ 1) 3 (1 : SpecialLinearGroup (Fin 2) (ZiMod (3 ^ 1))) :=
  lemma_A_4_p3_ker 1 le_rfl 1 (map_one _)

-- Witness for Section 6 Major Arc Decomposition (eq:fMdecomp)
example : ∃ fM fS fW : ℂ, ‖fM - fS * fW‖ ≤ ((2 : ℕ) : ℝ) ^ 4 * (1 / 1 * 0) :=
  ⟨_, _, _, majorArc_decomp ({0} : Finset ℤ) 2 (by omega) (fun _ ↦ Fin 1) (fun _ _ ↦ 0)
    (fun _ _ ↦ 0) (fun _ ↦ 1) (fun q hq _ ↦ by simp; nlinarith) (fun _ ↦ 0) 1 1
    zero_lt_one zero_lt_one 0 le_rfl (fun q _ _ γ₀ ↦ by
      have h0 : γ₀ = 0 := Subsingleton.elim γ₀ 0
      subst h0
      simp)⟩

-- Witness for Section 6.1 Archimedean Lower Bound and Singular Series Approximation
example : (2 / 5 : ℝ) * (1 / 1) *
      ((({0} : Finset ℤ).filter (fun _ ↦ |(0 : ℝ)| < 1 / (2 * 1))).card : ℝ) ≤
    archimedeanWeight ({0} : Finset ℤ) (fun _ ↦ 0) 1 1 :=
  archimedeanWeight_ge ({0} : Finset ℤ) (fun _ ↦ 0) zero_lt_one zero_lt_one

example : ∃ fM : ℂ, ‖fM - singularSeriesTrunc 2 (fun _ ↦ Fin 1) (fun _ _ ↦ 0) (fun _ ↦ 1) *
      (archimedeanWeight ({0} : Finset ℤ) (fun _ ↦ 0) 1 1 : ℂ)‖ ≤
    ((2 : ℕ) : ℝ) ^ 4 * (1 / 1 * 0) :=
  ⟨_, majorArc_singularSeries_approx ({0} : Finset ℤ) 2 (by omega) (fun _ ↦ Fin 1) (fun _ _ ↦ 0)
    (fun _ _ ↦ 0) (fun _ ↦ 1) (fun q hq _ ↦ by simp; nlinarith) (fun _ ↦ 0) 1 1
    zero_lt_one zero_lt_one 0 le_rfl (fun q _ _ γ₀ ↦ by
      have h0 : γ₀ = 0 := Subsingleton.elim γ₀ 0
      subst h0
      simp)⟩

-- Witnesses for Appendix A CRT Assembly (lemma_A_4_coprime_six and lemma_A_4_full_ker / lm_local)
example : inVarjuAk (5 * 7) 72 (1 : SpecialLinearGroup (Fin 2) (ZiMod (5 * 7))) :=
  lemma_A_4_coprime_six (5 * 7) (by decide) (by decide) 1

example : inVarjuAk (2 ^ 8 * 3 * 5) 72
    (1 : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ 8 * 3 * 5))) :=
  lemma_A_4_full_ker (2 ^ 8 * 3 * 5) (by decide) 1 (map_one _)

-- Witness for Section 5.2 Elementary Kloosterman / Salié Fourth-Moment Bound
example : ‖kloostermanSum 5 (fun _ ↦ 1) (1 : ZMod 5) (1 : ZMod 5)‖ ≤
    2 * (5 : ℝ) ^ (3 / 4 : ℝ) :=
  @kloosterman_prime_bound 5 ⟨by decide⟩ (fun _ ↦ 1) (fun _ _ _ _ ↦ by simp)
    (fun _ _ ↦ by simp) (1 : ZMod 5) (1 : ZMod 5) (by decide) (by decide)

-- Witness for Section 6.1 Ramanujan Sum Multiplicativity
example : ramanujanSum (3 * 5) 7 = ramanujanSum 3 7 * ramanujanSum 5 7 :=
  ramanujanSum_mul_coprime (by decide) (by decide) (by decide) 7

-- Witnesses for Section 6.1 Ramanujan Sum Prime-Power Evaluation & GCD Bound
example : ramanujanSum (5 ^ 2) 15 =
    (if ((5 ^ 2 : ℕ) : ℤ) ∣ 15 then ((5 ^ 2 : ℕ) : ℂ) else 0) -
    (if ((5 ^ (2 - 1) : ℕ) : ℤ) ∣ 15 then ((5 ^ (2 - 1) : ℕ) : ℂ) else 0) :=
  ramanujanSum_prime_pow (by decide) (by decide) 15

example : ‖ramanujanSum 12 18‖ ≤ (Nat.gcd 12 (18 : ℤ).natAbs : ℝ) :=
  ramanujanSum_norm_le_gcd 12 (by decide) 18

-- Witness for Appendix A Full Generation (Lemma A.4 / lm_generation)
example : inVarjuAk 24 (72 + 768 ^ 8) (varjuG1 24) :=
  lemma_A_4_generation 24 (by decide) (varjuG1 24)
    (Subgroup.subset_closure (Or.inl rfl))

-- Witness for Appendix A Spectral Gap (th_sg) Cayley set
example : (varjuCayleySet 24).Nonempty ∧ (varjuCayleySet 24).card ≤ 6 :=
  ⟨varjuCayleySet_nonempty 24, varjuCayleySet_card_le 24⟩

-- Witness for Section 5.2 Pair Exponential Sum Bound (Lemma 5.7, prime modulus)
example :
    ‖pairExpSum 5 5 1 0 2 2 1 0 1 1 1 0 1 0 1‖ ≤
      2 * ((Nat.gcd (2 ^ 2 : ℤ).natAbs 5 * Nat.gcd (1 ^ 2 : ℤ).natAbs 5 : ℝ) ^ (1 / 2 : ℝ)) *
        (5 : ℝ) ^ (-(5 / 4 : ℝ)) :=
  lemma_5_7_prime (p := 5) (hp := ⟨by decide⟩) (by decide)
    1 0 2 2 1 0 1 1 1 0 1 0 1
    (by decide) (by decide) (by decide) (by decide)
    (by constructor <;> intro h <;> cases h)
    (by constructor <;> intro h <;> cases h)

-- Witnesses for Section 6 Singular Series & Exceptional Set (thm:cMNis, thm:cMNtoMNU)
example :
    1 + localModularDensity (fun _ ↦ ({0, 1, 2} : Finset ℤ)) (fun _ g ↦ g) 3 =
      (3 : ℂ) * ((({0, 1, 2} : Finset ℤ).filter (fun g ↦ (3 : ℤ) ∣ g)).card : ℂ) /
        (({0, 1, 2} : Finset ℤ).card : ℂ) :=
  localModularDensity_prime_factor _ _ (by decide) ⟨0, by simp⟩

example :
    ((({1, 2, 3} : Finset ℕ).filter
        (fun n ↦ (if n = 1 then (0 : ℝ) else 10) < (1 / 2 : ℝ) * 10)).card : ℝ) ≤
      2 * 10 / 10 :=
  thm_6_2_exceptional_set {1, 2, 3} (fun _ ↦ 10) (fun n ↦ if n = 1 then 0 else 10) 10 10
    (by norm_num) (fun _ _ ↦ le_rfl) (by norm_num)

-- Witnesses for Sections 7-9 Minor-Arc Dispersion (thm:IQ0, thm:IQX, thm:IQM)
example : ∫ β in (2 : ℝ)..5, (β ^ 2)⁻¹ ≤ (2 : ℝ)⁻¹ :=
  integral_inv_sq_le (by norm_num) (by norm_num)

example : (1 : ℝ) + ∑ j ∈ ({1, 2} : Finset ℕ), (j : ℝ) ≤
    2 + ∑ j ∈ ({1, 2} : Finset ℕ), ((j : ℝ) + 1) :=
  minorArc_dyadic_assembly ({1, 2} : Finset ℕ) 1 (fun j ↦ (j : ℝ)) 2 (fun j ↦ (j : ℝ) + 1)
    (by norm_num) (fun _ _ ↦ by linarith)

-- Witness for Lemma 4.3 (small-q) & End-to-End Circle-Method Pipeline
example :
    ∑ _g₁ ∈ ({0} : Finset ℕ), ∑ _g₂ ∈ ({0} : Finset ℕ).filter (fun _ ↦ True), (1 : ℝ) ≤
      1 * 1 * (1 / 2 * (1 ^ (1 : ℝ) * 1 ^ (1 : ℝ)) +
        1 * 2 * (1 ^ (1 : ℝ) * 1 ^ (0 : ℝ))) :=
  lemma_4_3_small_q ({0} : Finset ℕ) ({0} : Finset ℕ) (fun _ _ ↦ True) (fun _ _ ↦ 1)
    2 1 1 1 0 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ ↦ by norm_num) (fun _ _ _ _ ↦ by norm_num)

example :
    ((({1, 2} : Finset ℕ).filter (fun _n ↦ (10 : ℝ) = 0)).card : ℝ) ≤
      2 * (1 * 10 ^ (1 : ℝ) * 1 ^ 2 / 1) /
        (2 * 1 * (1 * (4 : ℝ) ^ (-(0 : ℝ))) * 10 ^ ((1 : ℝ) - 1)) +
      (4 * 1 / (1 * 1) ^ 2) * (4 : ℝ) ^ (1 - (1 : ℝ) + 2 * 0) +
      (1 / ((1 / 2) * 1)) * ((10 * 1 ^ 2) / 1) * (4 : ℝ) ^ (0 : ℝ) :=
  thm_1_2_circle_method_pipeline 4 (by decide) 10 1 1 1 0 1 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ 10) (fun _ ↦ 10) (fun _ ↦ 10) (fun _ ↦ 10) (fun _ ↦ 0) (fun _ ↦ 1)
    {1, 2} (fun n hn ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hn; omega)
    (fun _ ↦ by norm_num) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (by simp only [sub_self, abs_zero, Finset.sum_const_zero, one_mul,
      one_pow, Real.rpow_one, div_one]; norm_num)
    (by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, Nat.cast_ofNat, one_mul, sub_self, mul_zero, Real.rpow_zero,
      mul_one]; positivity)
    (by simp only [sub_self, abs_zero, Finset.sum_const_zero, one_mul, one_pow,
      Real.rpow_one, div_one]; norm_num)

example :
    (((Finset.Icc 1 10).filter (fun _ ↦ False)).card : ℝ) ≤
      (1 / (1 - (1 / 2 : ℝ) ^ (1 - (1 / 2 : ℝ)))) * (10 : ℝ) ^ (1 - (1 / 2 : ℝ)) :=
  dyadic_Icc_bound (fun _ ↦ False) 1 (1 / 2) (by norm_num) (by norm_num)
    (fun M _ ↦ by
      simp only [Finset.filter_false, Finset.card_empty, CharP.cast_eq_zero, one_mul]
      positivity)
    10 (by decide)

example :
    ((({![1, 0, 0, 0]} : Finset (Fin 4 → ℤ))).card : ℝ) ≤
      1 * ((2 : ℕ) : ℝ) *
        (1 * ((1 : ℕ) : ℝ) ^ (1 : ℝ) / ((2 : ℕ) : ℝ) ^ 2 + 1 * ((1 : ℕ) : ℝ) ^ (0 : ℝ)) :=
  lemma_4_3_large_q {![1, 0, 0, 0]} ![1, 0, 0, 0] 1 200 1
    (by decide) (by decide) isCoprime_one_left
    (fun γ hγ j ↦ by
      simp only [Finset.mem_singleton] at hγ
      subst hγ
      fin_cases j <;> decide)
    (fun γ hγ ↦ by
      simp only [Finset.mem_singleton] at hγ
      subst hγ
      simp [Fin.sum_univ_four])
    (fun _ _ _ ↦ {0}) (fun _ _ _ _ ↦ 1) 2 (by decide) 1 0 1 1 1
    (by norm_num) (by norm_num)
    (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by norm_num)
    (fun _ _ _ _ _ ↦ by norm_num)

example :
    ‖pairExpSum 15 15 1 0 1 1 1 0 2 2 1 0 1 0 1‖ ≤
      (2 : ℝ) ^ (15 : ℕ).primeFactors.card *
        ((Nat.gcd (1 ^ 2 : ℤ).natAbs 15 * Nat.gcd (2 ^ 2 : ℤ).natAbs 15 : ℝ) ^ (1 / 2 : ℝ)) *
        (15 : ℝ) ^ (-(5 / 4 : ℝ)) :=
  lemma_5_7_squarefree (q := 15) (by decide) (by decide)
    (show Squarefree (3 * 5) from Nat.squarefree_mul_iff.mpr
      ⟨by decide, (by decide : Nat.Prime 3).squarefree, (by decide : Nat.Prime 5).squarefree⟩)
    1 0 1 1 1 0 2 2 1 0 1 0 1
    (by decide) (by decide) (by decide) (by decide)
    (fun p hp hpdvd ↦ by
      have hp_cases : p = 3 ∨ p = 5 := by
        have hle := Nat.le_of_dvd (by decide) hpdvd
        interval_cases p <;> first
          | exact absurd hpdvd (by decide)
          | exact absurd hp (by decide)
          | simp
      rcases hp_cases with rfl | rfl <;> decide)
    (fun p hp hpdvd ↦ by
      have hp_cases : p = 3 ∨ p = 5 := by
        have hle := Nat.le_of_dvd (by decide) hpdvd
        interval_cases p <;> first
          | exact absurd hpdvd (by decide)
          | exact absurd hp (by decide)
          | simp
      rcases hp_cases with rfl | rfl <;> decide)

example :
    ∑ y ∈ Finset.Icc 1 6,
      ∑ u ∈ (Finset.Icc 2 6).filter (fun u ↦ u ∣ y),
        (((Finset.Icc 1 6).filter (fun x ↦ u ∣ 2 * x)).card : ℝ) ≤
      4 * ((6 : ℕ) : ℝ) ^ 2 / ((2 : ℕ) : ℝ) :=
  mobiusTail_divisor_count 2 6 (by decide)

example :
    ‖pairExpSum 5 5 1 0 1 1 2 0 3 1 1 1 1 1 1‖ ≤ 2 * (5 : ℝ) ^ (-(5 / 4 : ℝ)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact lemma_5_9_prime (p := 5) (by decide) 1 0 1 2 0 3 1 1 1 1 1 1
    (by decide +revert) (by decide +revert) (by decide +revert) (by decide +revert)
    (by decide +revert) (by decide +revert) (by decide +revert)

example :
    ‖pairExpSum 15 15 1 0 1 1 2 0 8 1 1 1 1 1 1‖ ≤
      (2 : ℝ) ^ (15 : ℕ).primeFactors.card * (15 : ℝ) ^ (-(5 / 4 : ℝ)) :=
  lemma_5_9_squarefree (q := 15) (by decide) (by decide)
    (show Squarefree (3 * 5) from Nat.squarefree_mul_iff.mpr
      ⟨by decide, (by decide : Nat.Prime 3).squarefree, (by decide : Nat.Prime 5).squarefree⟩)
    1 0 1 2 0 8 1 1 1 1 1 1
    (by decide) (by decide) (by decide) (by decide)
    (fun p hp hpdvd ↦ by
      have hp_cases : p = 3 ∨ p = 5 := by
        have hle := Nat.le_of_dvd (by decide) hpdvd
        interval_cases p <;> first
          | exact absurd hpdvd (by decide)
          | exact absurd hp (by decide)
          | simp
      rcases hp_cases with rfl | rfl <;> decide)
    (fun p hp hpdvd ↦ by
      have hp_cases : p = 3 ∨ p = 5 := by
        have hle := Nat.le_of_dvd (by decide) hpdvd
        interval_cases p <;> first
          | exact absurd hpdvd (by decide)
          | exact absurd hp (by decide)
          | simp
      rcases hp_cases with rfl | rfl <;> decide)
    (by decide)

example :
    ‖(1 : ℂ) - (1 / ((1 : ℝ) : ℂ)) * (1 : ℂ)‖ ≤
      (4 * (1 : ℝ) + 1) * (1 : ℝ) ^ (1 - (1 : ℝ) / 11) :=
  lemma_4_1_spec0_opt 1 1 1 1 1 1 1 1 1 1
    le_rfl le_rfl one_pos zero_le_one
    (fun η hη _ ↦ by norm_num; positivity)
    (fun η hη _ ↦ by norm_num; positivity)
    (fun η hη _ ↦ by norm_num; positivity)

example :
    ‖∑ g₁ ∈ ({0} : Finset ℕ), (fun _ : ℕ ↦ (1 : ℂ)) g₁ -
        (1 / ((1 : ℝ) : ℂ)) * ∑ g₁ ∈ ({0} : Finset ℕ), (fun _ : ℕ ↦ (1 : ℂ)) g₁‖ ≤
      (1 : ℝ) * (4 * (1 : ℝ) + 1) * (1 : ℝ) ^ (10 / 11 : ℝ) *
        (1 : ℝ) ^ (1 : ℝ) * (1 : ℝ) ^ (1 - (1 : ℝ) / 11) :=
  lemma_4_4_spec1_opt ({0} : Finset ℕ) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
    1 1 1 1 1 1 1 1 1
    le_rfl le_rfl le_rfl one_pos (by norm_num) zero_le_one zero_le_one (by norm_num)
    (fun _ _ η hη _ ↦ by norm_num; positivity)
    (fun _ _ η hη _ ↦ by norm_num; positivity)
    (fun _ _ η hη _ ↦ by norm_num; positivity)

example :
    ∑ n ∈ ({1} : Finset ℕ), |(fun _ : ℕ ↦ (0 : ℝ)) n| ≤
      4 * (1 : ℝ) * ((2 : ℕ) : ℝ) ^ 2 / ((1 : ℕ) : ℝ) :=
  mobiusTail_l1_bound ({1} : Finset ℕ) 1 2 (by decide) (fun _ ↦ 0) (fun _ _ _ _ ↦ 0) 1
    zero_le_one
    (fun _ _ ↦ by simp)
    (fun _ _ _ _ _ _ ↦ by norm_num)

example :
    ∑ r ∈ ({1} : Finset ℕ), ‖∑ f ∈ ({0} : Finset ℕ), (fun _ _ ↦ (1 : ℂ)) f r‖ ^ 2 ≤ 1 + 0 :=
  minorArc_dispersion_norm_bound ({0} : Finset ℕ) ({1} : Finset ℕ) (fun _ ↦ 0)
    (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 0
    (fun _ _ _ _ ↦ by norm_num)
    (by simp)
    (by simp)

example :
    ∏ p ∈ ({2, 3} : Finset ℕ), (1 + (fun _ : ℕ ↦ (1 : ℂ)) p) =
      ∑ S ∈ ({2, 3} : Finset ℕ).powerset, (fun _ : ℕ ↦ (1 : ℂ)) (∏ p ∈ S, p) :=
  squarefree_euler_product ({2, 3} : Finset ℕ)
    (fun p hp ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> decide)
    (fun _ ↦ 1) rfl (fun _ _ _ ↦ by ring)

example :
    (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ ({2} : Finset ℕ).card *
        ∏ p ∈ ({3} : Finset ℕ), (1 - 1 / (p : ℝ)) ≤
      ∏ p ∈ ({2, 3, 5} : Finset ℕ), (1 - 1 / ((p : ℝ) ^ 2)) :=
  singularSeries_euler_lower ({2, 3, 5} : Finset ℕ) ({2} : Finset ℕ) ({3} : Finset ℕ)
    (fun p ↦ 1 - 1 / ((p : ℝ) ^ 2)) (1 / 2)
    (fun p hp ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> decide)
    (fun p hp ↦ by simp only [Finset.mem_singleton] at hp; subst hp; decide)
    (by norm_num) (by norm_num)
    (fun p hp ↦ by
      have hp2 : p = 2 := by
        simp only [Finset.mem_inter, Finset.mem_singleton] at hp
        exact hp.2
      subst hp2; norm_num)
    (fun p _ hpD ↦ by
      have hp3 : p = 3 := by simpa using hpD
      subst hp3; norm_num)
    (fun _ _ _ ↦ le_rfl)

example :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) :=
  prod_one_sub_inv_ge_rpow (1 / 2) (by norm_num)

example :
    ∑ r ∈ (Finset.range 5).filter (fun r ↦ Nat.Coprime r 5),
      ‖∑ _f ∈ ({0} : Finset ℕ), (1 : ℂ) *
        expSumQuad 1 0 1 5 ((r : ℤ) * 1) 0 0 * addCharMod 5 (-(r : ℤ) * 1)‖ ^ 2 ≤ 5 + 0 :=
  minorArc_pairExpSum_dispersion ({0} : Finset ℕ) 5
    (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ 1) 1 (fun _ _ ↦ 5) 5 0
    (fun _ _ _ _ ↦ norm_pairExpSum_le_card 5 (by decide) 1 0 1 1 1 0 1 1 0 0 0 0 1)
    (by simp)
    (by simp)

example :
    ∑ q ∈ Finset.Ico 1 3,
      ∑ _r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ _β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖(0 : ℂ)‖ ^ 2 ≤
      2 * (1 : ℝ) ^ 2 * ((3 : ℕ) : ℝ) * (1 : ℝ) ^ 4 * ((2 : ℝ) / 1) * (1 : ℝ) ^ 2 :=
  thm_7_1_IQ0_inner 3 (fun _ _ _ ↦ 0) 1 1 2 1 1
    (by norm_num) (by norm_num)
    (fun _ _ _ _ ↦ intervalIntegrable_const)
    (fun _ _ _ _ _ _ ↦ by norm_num; positivity)

example : hatFuncFT 1 ≤ 1 ∧ hatFuncFT 1 ≤ 1 / (Real.pi * 1) ^ 2 :=
  ⟨hatFuncFT_le_one 1, hatFuncFT_decay one_ne_zero⟩

example :
    (∑ _q ∈ Finset.Ico 1 3,
      ∑ _r ∈ (Finset.range _q).filter (fun r ↦ Nat.Coprime r _q),
        ∫ _β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖(0 : ℂ)‖ ^ 2) +
    (∑ _q ∈ Finset.Ico 1 3,
      ∑ _r ∈ (Finset.range _q).filter (fun r ↦ Nat.Coprime r _q),
        ∫ _β in (1 / 2 : ℝ)..(1 : ℝ), ‖(0 : ℂ)‖ ^ 2) +
    (∑ _q ∈ Finset.Ico 1 3,
      ∑ _r ∈ (Finset.range _q).filter (fun r ↦ Nat.Coprime r _q),
        ∫ _β in (-1 : ℝ)..(-1 / 2 : ℝ), ‖(0 : ℂ)‖ ^ 2) ≤
      4 * (1 : ℝ) ^ 2 * ((3 : ℕ) : ℝ) * (1 : ℝ) ^ 4 * ((2 : ℝ) / 1) * (1 : ℝ) ^ 2 :=
  thm_7_1_IQ0_full 3 (fun _ _ _ ↦ 0) (fun _ ↦ 1) 1 1 2 1 1
    (by norm_num) (by norm_num)
    (fun _ _ ↦ by norm_num)
    (fun _ _ _ _ ↦ intervalIntegrable_const)
    (fun _ _ _ _ ↦ intervalIntegrable_const)
    (fun _ _ _ _ ↦ intervalIntegrable_const)
    (fun _ _ _ _ _ _ ↦ by norm_num; positivity)
    (fun _ _ _ _ β hβ ↦ by
      have : 0 < β := by linarith [hβ.1]
      simp only [norm_zero, one_mul, mul_one]; positivity)
    (fun _ _ _ _ β hβ ↦ by
      have : 0 < -β := by linarith [hβ.2]
      simp only [norm_zero, one_mul, mul_one]; positivity)

example : h3CoshDist (h3Act 1 h3Basepoint) h3Basepoint = sl2NormSq 1 / 2 ∧
    2 ≤ sl2NormSq (1 : SpecialLinearGroup (Fin 2) ℂ) :=
  ⟨h3CoshDist_basepoint 1, sl2NormSq_ge_two 1⟩

example : sl2NormSq (1 : SpecialLinearGroup (Fin 2) ℂ)⁻¹ = sl2NormSq 1 ∧
    sl2NormSq ((1 : SpecialLinearGroup (Fin 2) ℂ) * 1 * 1) ≤
      sl2NormSq 1 * sl2NormSq 1 * sl2NormSq (1 : SpecialLinearGroup (Fin 2) ℂ) :=
  ⟨sl2NormSq_inv 1, sl2NormSq_sandwich_le 1 1 1⟩

example : h3Dist h3Basepoint h3Basepoint ≤
    h3Dist h3Basepoint h3Basepoint + h3Dist h3Basepoint h3Basepoint :=
  h3Dist_triangle h3Basepoint h3Basepoint h3Basepoint

example : ∑ k ∈ Finset.Icc 1 4, Nat.gcd 3 k ≤ (3 : ℕ).divisors.card * 4 :=
  sum_gcd_Icc_le_divisors_mul (u₀ := 3) (by norm_num) 4

example : ‖pairExpSum (2 * 3) 2 1 0 1 0 1 0 1 1 0 0 0 0 3‖ ≤
    (2 : ℝ) * (Nat.gcd 3 (1 - 0 : ℤ).natAbs : ℝ) :=
  norm_pairExpSum_mul_coprime_le (q₀ := 2) (u₀ := 3) (by norm_num) (by norm_num)
    (by decide) 1 0 1 0 1 0 1 1 0 0 0 0

example : ∑ r ∈ (Finset.range (2 * 3)).filter (fun r ↦ Nat.Coprime r (2 * 3)),
      ‖∑ _f ∈ ({0} : Finset ℕ), (1 : ℂ) * expSumQuad 1 0 1 2 ((r : ℤ) * (3 : ℕ)) 0 0 *
        addCharMod (2 * 3) (-(r : ℤ) * 0)‖ ^ 2 ≤
      (1 : ℝ) ^ 2 * (({0} : Finset ℕ).card : ℝ) * ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) *
        (((3 : ℕ) : ℝ) + 2 * ((3 : ℕ).divisors.card : ℝ) * ((0 : ℕ) : ℝ)) :=
  dispersion_diag_offdiag_bound ({0} : Finset ℕ) (q₀ := 2) (u₀ := 3)
    (by norm_num) (by norm_num) (by decide)
    (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ 1) 1 0 1 (by norm_num) (fun _ _ ↦ by norm_num) (fun _ _ _ _ ↦ by norm_num)
    (fun a₀ ↦ (Finset.card_filter_le _ _).trans (by simp))

example : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ (n : ℕ) (P : Finset ℕ) (f : ℕ → ℝ),
      1 ≤ n → (∀ p ∈ P, 2 ≤ p) →
      (∀ p ∈ P ∩ ({2} : Finset ℕ), (1 / 2 : ℝ) ≤ f p) →
      (∀ p ∈ P \ ({2} : Finset ℕ), p ∈ n.primeFactors → 1 - 1 / (p : ℝ) ≤ f p) →
      (∀ p ∈ P \ ({2} : Finset ℕ), p ∉ n.primeFactors → 1 - 1 / ((p : ℝ) ^ 2) ≤ f p) →
      c₂ * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ∏ p ∈ P, f p :=
  singularSeries_euler_rpow_lower ({2} : Finset ℕ) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)

example : |h3Dist (h3Act ((1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) * 1) h3Basepoint)
      h3Basepoint - h3Dist (h3Act 1 h3Basepoint) h3Basepoint| ≤
    h3Dist (h3Act 1 h3Basepoint) h3Basepoint :=
  abs_h3Dist_basepoint_mul_sub_le 1 1

example : (∑ q ∈ Finset.Ico 1 2,
      ∑ _r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ _β in (-1 / 1 : ℝ)..(1 / 1 : ℝ), ‖(0 : ℂ)‖ ^ 2) +
    (∑ q ∈ Finset.Ico 1 2,
      ∑ _r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ _β in (1 / 1 : ℝ)..(1 : ℝ), ‖(0 : ℂ)‖ ^ 2) +
    (∑ q ∈ Finset.Ico 1 2,
      ∑ _r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ _β in (-1 : ℝ)..(-1 / 1 : ℝ), ‖(0 : ℂ)‖ ^ 2) ≤
    4 * (1 : ℝ) ^ 2 * ((2 : ℕ) : ℝ) * (1 : ℝ) ^ 4 * (1 / 1 : ℝ) * (1 : ℝ) ^ 2 :=
  thm_7_1_IQ0_from_decay 2 (fun _ _ _ ↦ 0) (fun _ ↦ 1) 1 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ ↦ by norm_num)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun q hq _ _ β _ _ ↦ by
      simp only [norm_zero]
      have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
      positivity)
    (fun q hq _ _ ↦ by
      simp only [norm_zero]
      positivity)

example : (1 / 1 : ℝ) * Real.sqrt (hatFuncFT (1 / 1 * 1)) ≤ min (1 / 1 : ℝ) (1 / |(1 : ℝ)|) :=
  hatFuncFT_sqrt_min_bound (N := 1) (K₀ := 1) (β := 1) (by norm_num) (by norm_num) (by norm_num)

example : ‖∑ g ∈ ({1} : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ)),
      (if h3Dist (h3Act (1 * g) h3Basepoint) h3Basepoint ≤ 1 then (1 : ℂ) else 0) -
    ∑ g ∈ ({1} : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ)),
      (if h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ 1 then (1 : ℂ) else 0)‖ ≤
    ((({1} : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ)).filter
      (fun g ↦ 1 - 0 < h3Dist (h3Act g h3Basepoint) h3Basepoint ∧
        h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ 1 + 0)).card : ℝ) * 1 :=
  h3Ball_shift_threeRange_error ({1} : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    1 1 0 1 (by simp [h3Act_one, h3Dist_self]) (fun _ ↦ 1) (fun _ _ ↦ by norm_num) (by norm_num)

example : 4 * ((0 : ℤ) : ℝ) ^ 2 + 2 * ((0 : ℤ) : ℝ) * ((1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) ^ 2 ≤
    3 * Real.exp (h3Dist (h3Act ⟨!![(((1 : ℤ) : ℝ) : ℂ), ((2 * ((0 : ℤ) : ℝ) : ℝ) : ℂ);
      (((0 : ℤ) : ℝ) : ℂ), (((1 : ℤ) : ℝ) : ℂ)], by norm_num⟩ h3Basepoint) h3Basepoint) :=
  xiMat_quadForm_le_exp_h3Dist 1 0 0 1 (by norm_num)

example : ‖(0 : ℂ)‖ ≤ (1 : ℝ) * 1 * 1 * (1 : ℕ) / (Real.sqrt (1 : ℕ) * |(1 : ℝ)| * 1) :=
  prop_7_2_hatRfu_bound (q := 1) (u := 1) (q₀ := 1) (u₀ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ({(0, 0)} : Finset (ℤ × ℤ)) (fun _ ↦ 0) (fun _ ↦ 0) (0 : ℂ) 1 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp) (by norm_num) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

example : (((∅ : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ)).filter
      (fun g ↦ 1 - 1 < h3Dist (h3Act g h3Basepoint) h3Basepoint ∧
        h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ 1 + 1)).card : ℝ) ≤
    0 * (Real.exp 2 + 1) * 1 * (1 * (Real.exp 1) ^ (1 : ℝ)) +
      2 * 0 * Real.exp 2 * (Real.exp 1) ^ (0 : ℝ) :=
  h3Annulus_card_le_of_ballCounting ∅ 1 1 1 0 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ _ ↦ by simp)

example : ‖(0 : ℂ) - (1 / (1 : ℂ)) * 0‖ ≤
    (4 * (0 * (Real.exp 2 + 1) * 1 + 2 * 0 * Real.exp 2) + 0) *
      (Real.exp 1) ^ (1 - (1 - 0 : ℝ) / 11) :=
  lemma_4_1_spec0_from_h3Ball ∅ ∅ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
    1 1 1 0 0 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ h0 _ ↦ by rw [h3Act_one, h3Dist_self]; exact h0.le)
    (fun _ h0 _ ↦ by rw [h3Act_one, h3Dist_self]; exact h0.le)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    0 0 0 0 (by simp) (by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)

example : ∑ x ∈ (∅ : Finset (ℕ × ℕ × ℕ × ℕ × ℕ)), (1 : ℝ) *
      ‖pairExpSum (1 * 1) 1 1 0 1 1 1 0 1 1
        (x.2.1 : ℤ) (x.2.2.1 : ℤ) (x.2.2.2.1 : ℤ) (x.2.2.2.2 : ℤ) ((1 : ℕ) : ℤ)‖ ≤
    (1 : ℝ) * ((1 * 1 : ℕ) : ℝ) *
      (0 * ((4 * 1 ^ 2 : ℕ).divisors.card : ℝ) *
        (2 * ((1 : ℕ) : ℝ) ^ 2 + 6 * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))) :=
  thm_9_1_diag_from_prop_5_14 ∅ (q₀ := 1) (u₀ := 1) (by norm_num) 1 0 1 1 1
    (by norm_num) (by norm_num) (by decide) (by norm_num)
    (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) 1 (fun _ ↦ 1) 1 0
    (by norm_num) (by norm_num) (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ h ↦ absurd h (Finset.notMem_empty _)) (fun _ _ _ _ ↦ by simp)

example : inVarjuGamma12Prod 5 (72 + 768 ^ 8) (varjuG1Bar 5) :=
  inVarjuAk_to_inVarjuGamma12Prod_of_odd (q := 5) (by decide) (72 + 768 ^ 8) (varjuG1Bar 5)
    (lemma_A_4_generation 5 (by decide) (varjuG1 5) (varjuG1Bar 5).prop)

example : ‖∑ _g₁ ∈ (∅ : Finset Unit), (0 : ℂ) -
      (1 / (1 : ℂ)) * ∑ _g₁ ∈ (∅ : Finset Unit), (0 : ℂ)‖ ≤
    0 * (4 * (0 * (Real.exp 2 + 1) * 1 + 2 * 0 * Real.exp 2) + 0) *
      (1 : ℝ) ^ (10 / 11 : ℝ) * (1 : ℝ) ^ (1 : ℝ) *
      (Real.exp 1) ^ (1 - (1 - 0 : ℝ) / 11) :=
  lemma_4_4_spec1_from_h3Ball (∅ : Finset Unit) (fun _ ↦ ∅) (fun _ ↦ ∅)
    (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    1 1 1 1 1 0 0 0 0 0
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp)
    (by norm_num) (by norm_num) (by norm_num) (by simp)
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ h ↦ absurd h (Finset.notMem_empty _))

example : ((∅ : Finset (Fin 4 → ℤ)).card : ℝ) ≤
    0 * (1 : ℕ) *
      (0 * ((3 : ℕ) : ℝ) ^ (1 : ℝ) / (1 : ℕ) ^ 2 +
        (4 * (0 * (Real.exp 2 + 1) * 1 + 2 * 0 * Real.exp 2) + 0) *
          ((3 : ℕ) : ℝ) ^ (1 - (1 - 0 : ℝ) / 11)) :=
  lemma_4_3_large_q_from_h3Ball (Γ₀ := Unit) ∅ (fun _ ↦ 1) 0 9721 3
    (by norm_num) (by norm_num) isCoprime_one_left
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ _ _ ↦ ∅) 1 (by norm_num) (Real.log 3) 1 1 0 0 0 0 0 0
    ((Real.le_log_iff_exp_le (by norm_num)).mpr (by
      have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 4) (by norm_num)
      have hsum : ∑ m ∈ Finset.range 4, (1 : ℝ) ^ m / (m.factorial : ℝ) = 8 / 3 := by
        simp [Finset.sum_range_succ, Nat.factorial]; norm_num
      rw [hsum] at hb
      linarith [(abs_le.mp hb).2]))
    (by rw [Real.exp_log (by norm_num)]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ ↦ ∅) (fun _ _ _ ↦ ∅) (fun _ _ _ _ ↦ 1) (fun _ _ _ _ ↦ 1)
    (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
    (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ _ _ _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ _ _ _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ _ _ _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ _ _ _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ _ _ _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ _ _ _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ _ _ _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ _ _ _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ _ _ _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ _ _ _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ _ _ _ h ↦ absurd h (Finset.notMem_empty _))

example : (∑ q ∈ Finset.Ico 1 1,
      ∑ _r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ _β in (-1 / 1)..(1 / 1), ‖(0 : ℂ)‖ ^ 2) +
    (∑ q ∈ Finset.Ico 1 1,
      ∑ _r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ _β in (1 / 1)..(1 : ℝ), ‖(0 : ℂ)‖ ^ 2) +
    (∑ q ∈ Finset.Ico 1 1,
      ∑ _r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ _β in (-(1 : ℝ))..(-1 / 1), ‖(0 : ℂ)‖ ^ 2) ≤
      4 * (0 * 0 * 0 * 0) ^ 2 * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 4 * (1 / 1) * 0 ^ 2 :=
  thm_7_1_IQ0_from_prop_7_2 (ι := Unit) 1 1 (fun _ _ _ ↦ 0) (fun _ ↦ 1)
    (fun _ ↦ ∅) ∅ (fun _ _ _ _ _ ↦ 0) 0 0 0 0 1 1 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ h ↦ absurd h (by simp))
    (fun _ h ↦ absurd h (by simp))
    (by norm_num)
    (fun _ h ↦ absurd h (by simp))
    (fun _ h ↦ absurd h (by simp))
    (fun _ h ↦ absurd h (by simp))
    (fun _ h ↦ absurd h (by simp))
    (fun _ h ↦ absurd h (by simp))

example : ‖(0 : ℂ) - (1 / (1 : ℂ)) * 0‖ ≤
    (4 * (0 * (Real.exp 2 + 1) * 1 + 2 * 0 * Real.exp 2) + 0) *
      (Real.exp 1) ^ (1 - (1 - 0 : ℝ) / 11) :=
  majorArc_coset_equidist_from_h3Ball ∅ ∅ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0)
    1 1 1 1 1 0 0 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ h0 _ ↦ by rw [h3Act_one, h3Dist_self]; exact h0.le)
    (fun _ h0 _ ↦ by rw [h3Act_one, h3Dist_self]; exact h0.le)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    0 0 0 0 (by simp) (by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)

example : ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
    |((xiMat 1 0 0 1 *ᵥ (fun _ : Fin 4 ↦ (1 : ℤ))) 3 : ℝ)| ≤
      (∑ i : Fin 4, |(((fun _ : Fin 4 ↦ (1 : ℤ)) i) : ℝ)|) *
        (9 * Real.exp (h3Dist (h3Act g h3Basepoint) h3Basepoint) + 1) :=
  ⟨_, xiMat_curvature_le_exp_h3Dist 1 0 0 1 (by norm_num) (fun _ ↦ 1)⟩

example : (1 / 5 : ℝ) * 0 * 0 * (1 : ℝ) ^ (1 - 1 : ℝ) ≤
    (∑ q ∈ Finset.Ico 1 1,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∑ _γ ∈ (∅ : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ)),
        Complex.exp (2 * Real.pi * Complex.I * (((r : ℤ) * 0 : ℤ) : ℝ) / (q : ℝ)) *
          ∫ β in (-1 / 1)..(1 / 1), (hatFunc (1 / 1 * β) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * β * 0)).re :=
  majorArc_lower_from_h3Ball_and_arch
    ∅ 1 (by norm_num) (fun _ ↦ Unit) (fun _ _ ↦ ()) (fun _ _ ↦ 0) (fun _ ↦ 1)
    (fun _ h1 hlt ↦ absurd (lt_of_le_of_lt h1 hlt) (lt_irrefl _))
    (fun _ ↦ 0) 1 1 1 1 0 0 0 0 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun _ _ _ ↦ by norm_num)
    (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    (fun _ _ _ _ _ h0 _ ↦ by rw [h3Act_one, h3Dist_self]; exact h0.le)
    (fun _ _ _ _ _ h0 _ ↦ by rw [h3Act_one, h3Dist_self]; exact h0.le)
    (fun _ _ _ _ _ _ ↦ by simp) (fun _ _ _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ _ _ ↦ by simp) (fun _ _ _ _ _ _ ↦ by simp)
    (fun _ _ _ _ _ _ _ ↦ by simp)
    (by simp [singularSeriesTrunc]) (by simp) (by simp [archimedeanWeight])

example : hatFunc (100 / 1 * (0 - ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))) = 0 :=
  farey_hatFunc_disjoint (Q₀ := 3) (q₁ := 1) (q₂ := 2) (r₁ := 0) (r₂ := 1)
    (N := 100) (K₀ := 1) (θ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by simp [hatFunc])

example : ∑ q ∈ Finset.Ico 1 3,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        hatFunc (100 / 1 * ((0 : ℝ) - (r : ℝ) / (q : ℝ))) ≤ 1 :=
  farey_majorArc_sum_le_one (Q₀ := 3) (N := 100) (K₀ := 1) (θ := 0)
    (by norm_num) (by norm_num) (by norm_num)

example : ∫ θ in (0 : ℝ)..1,
      (hatFunc (10 / 1 * (θ - ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))) : ℂ) * (1 : ℂ) =
    ∫ β in (-1 / 10)..(1 / 10), (hatFunc (10 / 1 * β) : ℂ) * (1 : ℂ) :=
  majorArc_interior_integral_eq (q := 2) (r := 1) (N := 10) (K₀ := 1) (fun _ ↦ 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) continuous_const

example : ∫ θ in (0 : ℝ)..1,
      ((hatFunc (10 / 1 * θ) + hatFunc (10 / 1 * (θ - 1)) : ℝ) : ℂ) * (1 : ℂ) =
    ∫ β in (-1 / 10)..(1 / 10), (hatFunc (10 / 1 * β) : ℂ) * (1 : ℂ) :=
  majorArc_origin_integral_eq (N := 10) (K₀ := 1) (fun _ ↦ 1)
    (by norm_num) (by norm_num) (by norm_num) continuous_const (fun _ ↦ rfl)

example : majorArcTerm (fareySpike 2 10 1)
      (fun θ ↦ ∑ _γ ∈ (∅ : Finset Unit), Complex.exp (2 * Real.pi * Complex.I * θ * ((0 : ℤ) : ℝ)))
      0 =
    ∑ q ∈ Finset.Ico 1 2,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∑ _γ ∈ (∅ : Finset Unit),
          Complex.exp (2 * Real.pi * Complex.I * (((r : ℤ) * (0 - 0) : ℤ) : ℝ) / (q : ℝ)) *
          ∫ β in (-1 / 10)..(1 / 10),
            (hatFunc (10 / 1 * β) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * β * ((0 - 0 : ℤ) : ℝ)) :=
  majorArcTerm_eq_local_sum (∅ : Finset Unit) (fun _ ↦ 0) 0 2 10 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : ∑ n ∈ ({0} : Finset ℤ), ‖minorArcTerm (fareySpike 2 10 1) (fun _ ↦ 1) n‖ ^ 2 ≤
    ∫ _θ in (0 : ℝ)..1, ‖(1 : ℂ)‖ ^ 2 :=
  minorArc_fareySpike_L2_le_unit (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ 1) continuous_const {0}

example : |h3Busemann 0 h3Basepoint h3Basepoint| ≤ h3Dist h3Basepoint h3Basepoint :=
  abs_h3Busemann_le_h3Dist 0 h3Basepoint h3Basepoint

example : h3PoissonKernel (h3Act 1 h3Basepoint) (mobiusAct 1 0) =
    Complex.normSq ((1 : Matrix.SpecialLinearGroup (Fin 2) ℂ).val 1 0 * 0 +
      (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ).val 1 1) * h3PoissonKernel h3Basepoint 0 :=
  h3PoissonKernel_h3Act 1 h3Basepoint (by simp)

example : h3Busemann (mobiusAct 1 0) (h3Act 1 h3Basepoint) (h3Act 1 h3Basepoint) =
    h3Busemann 0 h3Basepoint h3Basepoint :=
  h3Busemann_h3Act 1 h3Basepoint h3Basepoint (by simp)

example : poincarePartial ∅ 2 ≤
    (0 + 1) + 0 * Real.exp 1 / (1 - Real.exp (-(2 - 1))) +
      2 * 1 * Real.exp 0 / (1 - Real.exp (-(2 - 0))) :=
  poincarePartial_upper_of_hcount ∅ 1 (s := 2) (δ := 1) (Θ₀ := 0) (C_main := 0) (C_err := 1)
    le_rfl (by norm_num) (by norm_num) le_rfl (fun _ h ↦ by simp at h)
    (fun r hr ↦ by simp)

example : ((1 : ℕ) : ℝ) * 0 * (1 - Real.exp (-1)) -
      1 * (Real.exp 0 + 1) * Real.exp (-1) / (1 - Real.exp (-(1 - 0))) ≤
    poincarePartial ∅ 1 :=
  poincarePartial_lower_at_delta_of_hcount ∅ 1 (δ := 1) (Θ₀ := 0) (C_main := 0) (C_err := 1)
    le_rfl (by norm_num) le_rfl (fun r hr ↦ by simp)

example : (∀ β : ℝ,
      ‖(1 / (1 : ℂ)) * ∫ y in (0 : ℝ)..1, (1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
          (β : ℂ) * ((0 * y ^ 2 + 1 * y + 0 : ℝ) : ℂ))‖ ≤
        max ((1 - 0) * 1 * (1 / 1))
          ((2 * 1 / 1 + (1 - 0) * (0 / 1 + 1 * (2 * |(0 : ℝ)|) / 1 ^ 2)) / (2 * Real.pi)) *
          (1 / 1) / 1) ∧
    (∀ β : ℝ, β ≠ 0 →
      ‖(1 / (1 : ℂ)) * ∫ y in (0 : ℝ)..1, (1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
          (β : ℂ) * ((0 * y ^ 2 + 1 * y + 0 : ℝ) : ℂ))‖ ≤
        max ((1 - 0) * 1 * (1 / 1))
          ((2 * 1 / 1 + (1 - 0) * (0 / 1 + 1 * (2 * |(0 : ℝ)|) / 1 ^ 2)) / (2 * Real.pi)) /
          (|β| * 1)) :=
  cJ_quadratic_prop_7_2_bound (a := 0) (b := 1) (A := 0) (B := 1) (C := 0)
    (M := 1) (M' := 0) (lam := 1) (N := 1) (K₀ := 1) (T := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (g := fun _ ↦ 1) (g' := fun _ ↦ 0)
    (fun _ _ ↦ hasDerivAt_const _ _) continuousOn_const
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)

example : |(cayleyAvg ({()} : Finset Unit))^[1]
      (fun x ↦ if x = () then (1 : ℝ) else 0) () - 1 / (Fintype.card Unit : ℝ)| ≤
    |(0 : ℝ)| ^ 1 :=
  cayleyAvg_iter_pointwise_equidist ({()} : Finset Unit) ⟨(), by simp⟩
    (ρ := 0) (fun φ hφ ↦ by
      have h0 : φ () = 0 := by simpa using hφ
      simp [cayleyAvg, h0])
    1 () ()

example : |((∅ : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ)).filter
      (fun γ ↦ h3Dist (h3Act (1 * γ * 1) h3Basepoint) h3Basepoint ≤ 1)).card -
      (0 : ℝ) * Real.exp (1 * 1)| ≤
    0 * 1 * Real.exp 1 * 0 * Real.exp (1 * 1) + 0 :=
  smoothed_h3Ball_to_sharp_bound ∅ 1 1 (fun _ ↦ 0) (fun _ ↦ 1)
    le_rfl zero_le_one zero_le_one le_rfl
    (fun r _ ↦ by split_ifs <;> norm_num)
    (fun r _ ↦ by split_ifs <;> norm_num)
    (by simp) (by simp)

example :
    ‖∑ x ∈ Finset.Ico (0 : ℤ) 1, Complex.exp (2 * Real.pi * Complex.I *
        ((0 * (x : ℝ) ^ 2 + 0 * (x : ℝ) + 0 : ℝ) : ℂ))‖ ^ 2 ≤
      (((1 - 0 : ℤ).toNat : ℕ) : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 (1 - 0 : ℤ).toNat,
        if 2 * (0 : ℝ) * (h : ℝ) - (round (2 * (0 : ℝ) * (h : ℝ)) : ℝ) = 0
        then ((((1 - 0 : ℤ).toNat - h : ℕ)) : ℝ)
        else min ((((1 - 0 : ℤ).toNat - h : ℕ)) : ℝ)
          (1 / (2 * |2 * (0 : ℝ) * (h : ℝ) - (round (2 * (0 : ℝ) * (h : ℝ)) : ℝ)|)) :=
  weyl_quadratic_Ico_bound (by norm_num : (0 : ℤ) ≤ 1) 0 0 0

example :
    h3Dist (h3Act (h3Diag 1) h3Basepoint) h3Basepoint = |1| :=
  h3Dist_h3Act_h3Diag 1

example :
    ((1 / 2) * (0 : ℝ) * (5 * 1) ^ (-(1 : ℝ)) * 1 ^ (1 - (1 : ℝ))) * (5 / 1) * 5 ^ ((1 : ℝ) - 1) ≤
      (((∅ : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ)).filter
        (fun _γ ↦ |(0 : ℝ)| < 5 / (2 * 1))).card : ℝ) :=
  archimedean_card_lower_of_h3BallCount ∅ (fun _ ↦ 0) 5 1 1 1 0 0 0
    (by norm_num) (by norm_num) (by norm_num) (fun _ h ↦ by simp at h)
    (by norm_num) (fun r _ ↦ by simp) (by norm_num)

example :
    ∃ c_gap : ℝ,
      |(lazyCayleyAvg ({()} : Finset Unit))^[1]
          (fun x ↦ if x = () then (1 : ℝ) else 0) () - 1 / (Fintype.card Unit : ℝ)| ≤
        (Real.sqrt (1 - c_gap / 2)) ^ 1 := by
  classical
  refine ⟨_, lemma_A_2_pointwise_equidist ({()} : Finset Unit) ⟨(), by simp⟩ 1 (fun _ ↦ ⊤)
    (fun g ↦ ⟨fun _ ↦ g, fun _ ↦ trivial, by simp [finProd]⟩)
    (fun _ ↦ 0) (fun _ ↦ le_rfl)
    (fun _ φ hφ _ ↦ by
      have h0 : φ 1 = 0 := by
        have hsum : ∑ x : ↥(⊤ : Subgroup Unit), φ x = φ 1 := by
          rw [Finset.sum_eq_single 1]
          · intro b _ hb
            exact absurd (Subsingleton.elim b 1) hb
          · intro h1; exact absurd (Finset.mem_univ 1) h1
        linarith
      have hφ0 : ∀ x, φ x = 0 := fun x ↦ Subsingleton.elim x 1 ▸ h0
      simp [hφ0])
    1 () ()⟩

example :
    pattersonMeasure ({1} : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
      (({1} : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ)).filter
        (fun γ ↦ h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ 1)) 2 ≥
      1 - ((1 : ℝ) * Real.exp 1 / (1 * (1 - Real.exp (-(2 - 1))))) *
        Real.exp (-(2 - 1) * 1) :=
  pattersonMeasure_ball_ge_of_hcount ({1} : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    ⟨1, by simp⟩ 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [poincarePartial, h3Act_one, h3Dist_self])
    (fun γ hγ ↦ by
      simp only [Finset.mem_singleton] at hγ
      subst hγ
      simp [h3Act_one, h3Dist_self])
    (fun r hr ↦ by
      have h1 : (({1} : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ)).filter
          (fun γ ↦ h3Dist (h3Act γ h3Basepoint) h3Basepoint ≤ r)).card ≤ 1 := by
        exact (Finset.card_filter_le _ _).trans (by simp)
      have h2 : (1 : ℝ) ≤ 1 * Real.exp (1 * r) := by simpa using Real.one_le_exp hr
      exact (Nat.cast_le.mpr h1).trans (by simpa using h2))

example :
    fourierCoeffUnit
        (fun θ ↦ ∑ γ ∈ ({1} : Finset ℕ),
          Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((γ : ℤ) : ℂ))) 1 =
      ((({1} : Finset ℕ).filter (fun γ : ℕ ↦ (γ : ℤ) = 1)).card : ℂ) :=
  fourierCoeffUnit_expSum_eq_card ({1} : Finset ℕ) (fun γ ↦ (γ : ℤ)) 1

example :
    |((xiMat 1 0 0 1 *ᵥ ![1, 0, 0, 0]) 3 : ℝ)| ≤
      (10 * ∑ i : Fin 4, |((![1, 0, 0, 0] : Fin 4 → ℤ) i : ℝ)|) *
        sl2NormSq ⟨!![((1 : ℝ) : ℂ), ((2 * (0 : ℤ) : ℝ) : ℂ);
          ((0 : ℝ) : ℂ), ((1 : ℝ) : ℂ)], by simp⟩ := by
  simpa using xiMat_curvature_le_sl2NormSq 1 0 0 1 (by norm_num) ![1, 0, 0, 0]

end Papers.arxiv_1205_4416
