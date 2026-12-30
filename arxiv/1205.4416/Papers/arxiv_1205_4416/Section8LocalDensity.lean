/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ApollonianSingularSeriesFull
public import Papers.arxiv_1205_4416.GaussianProductEnsemble
public import Papers.arxiv_1205_4416.InfiniteVolumeCounting
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 8 Local Congruence Density Helpers (for v2 Lemma 5.12 / `lem:spec3`)

Supports the proof of **v2 Lemma 5.12** (`lem:spec3`, `Apoll19.tex:1822`) on
`spinProdEnsemble R₁ R₂` (assembled conditionally on `KontorovichOhBisectorCounting` in
`Section8CongruenceCount.lean`):
1. `apollonianSpinToSO_entry_abs_le` & `spinProdMat_curv_le`: archimedean matrix-entry and
   curvature bounds on `apollonianSpinBall R` and `spinProdEnsemble R₁ R₂`.
2. `exists_coprime_coord_divisor`: 4-bucket prime-power pigeonhole splitting of any modulus
   `q ≥ 1` against a primitive quadruple `v : Fin 4 → ℤ` to obtain `q' ∣ q` with `q ≤ q'^4` and
   `IsCoprime (v j) q'`.
3. `card_sl2ZiMod_spinIota0_eq_le`: elementary quadratic-root bound
   `#{h ∈ SL₂(ZiMod p) : ⟨u, spinIota0Mod p h *ᵥ w⟩ = z} ≤ (6 / p) * |SL₂(ZiMod p)|` for every
   prime `p ≥ 5` and nonzero `u, w : Fin 4 → ZMod p`.
4. `varjuGammaBar_curv_cong_density_le`: all-modulus (`q ≥ 1`) local congruence density bound
   `≤ C_loc / √q` on `varjuGammaBar (4 * q)` via discrete Fourier inversion from
   `apollonianLocalDensityFull`.
5. `lem_spec3_spinProd` (**Lemma 5.1**): uniform power-saving modular restriction bound
   `#{p ∈ spinProdEnsemble R₁ R₂ : (spinProdMat R₁ R₂ p *ᵥ v₀) 0 ≡ r [ZMOD q]} ≤ C * |E| * q^(-η₀)`
   for all `1 ≤ q ≤ exp(200 * R)` and all `r : ℤ`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix Real

/-! ### 3. All-Modulus Local Congruence Density Bound on `varjuGammaBar (4 * q)` -/

/-- For every prime `p ≥ 5`, primitive Descartes quadruple `v₀`, and ANY integer `r : ℤ`
(including `p ∣ r`), `‖apollonianLocalDensity0 v₀ 0 r p‖ ≤ 3`. -/
private lemma apollonianLocalDensity_prime_norm_le_three {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (hprim : Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) = 1) (r : ℤ) :
    ‖apollonianLocalDensity0 v₀ 0 r p‖ ≤ 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Finite (varjuGammaBar p) := finite_varjuGammaBar_of_neZero p
  let : Fintype (varjuGammaBar p) := Fintype.ofFinite _
  rw [apollonianLocalDensity0_eq v₀ 0 r hp.ne_zero]
  have hp_prim : ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j := by
    by_contra hall; push Not at hall
    have hd : p ∣ Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) :=
      Nat.dvd_gcd (Int.natCast_dvd.mp (hall 0))
        (Nat.dvd_gcd (Int.natCast_dvd.mp (hall 1))
          (Nat.dvd_gcd (Int.natCast_dvd.mp (hall 2)) (Int.natCast_dvd.mp (hall 3))))
    rw [hprim] at hd; exact hp.not_dvd_one hd
  have hrat := apollonian_localFactor_eq_cone_ratio hp hp5 v₀ hdesc hp_prim 0 r
  have him : (apollonianLocalDensity v₀ 0 r p).im = 0 := by
    have : Finite (varjuGammaBar (4 * p)) := finite_varjuGammaBar_of_neZero (4 * p)
    let : Fintype (varjuGammaBar (4 * p)) := Fintype.ofFinite _
    have hodd : Odd p := hp.odd_of_ne_two (by omega)
    rw [← apollonianLocalDensityFull_eq_odd v₀ 0 r hp.one_le hodd]
    exact apollonianLocalDensityFull_im_eq_zero v₀ 0 r p
  have hcone_eq := descartesConeMod_card p (by omega)
  have hcone_ge : (p : ℝ) ^ 3 - (p : ℝ) ^ 2 - (p : ℝ) ≤ ((descartesConeMod p).card : ℝ) := by
    rw [hcone_eq]
    split_ifs
    · have h2 : (((p ^ 2 - 1) * (p + 1) : ℕ) : ℝ) = ((p : ℝ) ^ 2 - 1) * ((p : ℝ) + 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by nlinarith : 1 ≤ p ^ 2)]; push_cast; ring
      rw [h2]; nlinarith [show (5 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp5]
    · have h2 : (((p - 1) * (p ^ 2 + 1) : ℕ) : ℝ) = ((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p)]; push_cast; ring
      rw [h2]; nlinarith [show (5 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp5]
  have hslice_le : ((descartesConeMod p).filter (fun v ↦ v 0 = (r : ZMod p))).card ≤ p ^ 2 + p := by
    by_cases hr : (r : ZMod p) = 0
    · rw [hr, descartesConeMod_slice_card_zero p (by omega) 0]; omega
    · have hne := descartesConeMod_slice_card_ne_zero p (by omega) 0 hr
      split_ifs at hne
      · nlinarith
      · have hle : p * (p - 1) ≤ p * p := Nat.mul_le_mul_left p (Nat.sub_le p 1)
        nlinarith
  have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have hcone_pos : (0 : ℝ) < ((descartesConeMod p).card : ℝ) := by
    have : (0 : ℝ) < (p : ℝ) ^ 3 - (p : ℝ) ^ 2 - (p : ℝ) := by nlinarith [sq_nonneg ((p : ℝ) - 5)]
    linarith
  have hsliceR : (((descartesConeMod p).filter (fun v ↦ v 0 = (r : ZMod p))).card : ℝ) ≤
      (p : ℝ) ^ 2 + (p : ℝ) := by exact_mod_cast hslice_le
  have hre_upper : 1 + (apollonianLocalDensity v₀ 0 r p).re ≤ 3 := by
    rw [hrat, div_le_iff₀ hcone_pos]
    nlinarith
  have hre_lower : 0 ≤ 1 + (apollonianLocalDensity v₀ 0 r p).re := by
    rw [hrat]; positivity
  rw [Complex.norm_eq_sqrt_sq_add_sq, him, zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs]
  rw [abs_le]; constructor <;> linarith

/-- Elementary bound `4 ^ ω(n) ≤ 4^6 * √n` for every `n ≥ 1`. -/
private lemma four_pow_omega_le_sqrt (n : ℕ) (hn : 1 ≤ n) :
    (4 : ℝ) ^ n.primeFactors.card ≤ (4096 : ℝ) * Real.sqrt (n : ℝ) := by
  -- Every prime p ≥ 16 has 4 ≤ √p; at most 6 primes < 16 (2, 3, 5, 7, 11, 13)
  let Ssmall := n.primeFactors.filter (· < 16)
  let Sbig := n.primeFactors.filter (fun p ↦ ¬ p < 16)
  have hcard : n.primeFactors.card = Ssmall.card + Sbig.card :=
    (Finset.card_filter_add_card_filter_not (s := n.primeFactors) (p := (· < 16))).symm
  have hsmall_le : Ssmall.card ≤ 6 := by
    have hsub : Ssmall ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
      intro p hp
      have hpr := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
      have hlt : p < 16 := (Finset.mem_filter.mp hp).2
      interval_cases p <;> first | (exfalso; exact absurd hpr (by decide)) | decide
    exact (Finset.card_le_card hsub).trans (by decide)
  have hbig_prod : (4 : ℝ) ^ Sbig.card ≤ Real.sqrt (n : ℝ) := by
    have h1 : (16 : ℕ) ^ Sbig.card ≤ ∏ p ∈ Sbig, p := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun p hp ↦ by have := (Finset.mem_filter.mp hp).2; omega)
    have h2 : (∏ p ∈ Sbig, p) ∣ n := by
      have hsub : Sbig ⊆ n.primeFactors := Finset.filter_subset _ _
      exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans
        (Nat.prod_primeFactors_dvd n)
    have h3 : 16 ^ Sbig.card ≤ n := h1.trans (Nat.le_of_dvd (by omega) h2)
    have h3R : ((4 : ℝ) ^ Sbig.card) ^ 2 ≤ (n : ℝ) := by
      have : ((16 : ℕ) ^ Sbig.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3
      have h16 : ((16 : ℕ) ^ Sbig.card : ℝ) = ((4 : ℝ) ^ Sbig.card) ^ 2 := by
        push_cast; rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
      linarith
    exact (Real.le_sqrt (by positivity) (Nat.cast_nonneg n)).mpr h3R
  rw [hcard, pow_add]
  have h4s : (4 : ℝ) ^ Ssmall.card ≤ 4096 := by
    calc (4 : ℝ) ^ Ssmall.card ≤ (4 : ℝ) ^ 6 := pow_le_pow_right₀ (by norm_num) hsmall_le
      _ = 4096 := by norm_num
  exact mul_le_mul h4s hbig_prod (by positivity) (by norm_num)

/-- **All-Modulus Local Congruence Density Bound on `varjuGammaBar (4 * q)`**:
for any primitive Descartes quadruple `v₀`, any `q ≥ 1`, and any `r : ℤ`,
`#{g ∈ varjuGammaBar (4q) : apollonianSpinPhaseFull v₀ 0 q g ≡ r [ZMOD q]}`
divided by `|varjuGammaBar (4q)|` is at most `(2^30) / √q`. -/
theorem varjuGammaBar_curv_cong_density_le {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (hprim : Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) = 1)
    {q : ℕ} (hq : 1 ≤ q) [Fintype (varjuGammaBar (4 * q))] (r : ℤ) :
    ((((Finset.univ : Finset (varjuGammaBar (4 * q))).filter
        (fun g ↦ apollonianSpinPhaseFull v₀ 0 q g ≡ r [ZMOD q])).card : ℝ) /
      (Fintype.card (varjuGammaBar (4 * q)) : ℝ)) ≤
      (2 ^ 30 : ℝ) / Real.sqrt (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hcard_pos : (0 : ℝ) < (Fintype.card (varjuGammaBar (4 * q)) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : varjuGammaBar (4 * q))⟩
  -- Step 1: Discrete Fourier inversion: 1_{q ∣ m} = (1 / q) * ∑_{d ∣ q} ramanujanSum d m
  have hfourier : ∀ m : ℤ,
      (if (q : ℤ) ∣ m then (q : ℂ) else 0) = ∑ d ∈ q.divisors, ramanujanSum d m := by
    intro m
    -- ∑_{a ∈ range q} exp(2πi a m / q) = if q ∣ m then q else 0, grouped by d = q / gcd(a, q)
    have hgeom : ∑ a ∈ Finset.range q,
        Complex.exp (2 * Real.pi * Complex.I * ((a : ℤ) * m : ℂ) / (q : ℂ)) =
        if (q : ℤ) ∣ m then (q : ℂ) else 0 := by
      set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (q : ℂ))
      have hpow : ∀ a : ℕ,
          Complex.exp (2 * Real.pi * Complex.I * ((a : ℤ) * m : ℂ) / (q : ℂ)) = ζ ^ a := fun a ↦ by
        dsimp only [ζ]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
      simp_rw [hpow]
      split_ifs with hdvd
      · obtain ⟨k, rfl⟩ := hdvd
        have hζ1 : ζ = 1 := by
          dsimp only [ζ]
          have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
          have harg : 2 * (Real.pi : ℂ) * Complex.I * (((q : ℤ) * k : ℤ) : ℂ) / (q : ℂ) =
              (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hqne]
          rw [harg, Complex.exp_int_mul_two_pi_mul_I]
        simp [hζ1]
      · have hζ_ne : ζ ≠ 1 := by
          intro h1
          rw [Complex.exp_eq_one_iff] at h1
          obtain ⟨k, hk⟩ := h1
          have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
          have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
            simp [Real.pi_ne_zero, Complex.I_ne_zero]
          have hmC : (m : ℂ) = (q : ℂ) * (k : ℂ) := by
            have hk' := congrArg (· * (q : ℂ)) hk
            simp only [div_mul_cancel₀ _ hqne] at hk'
            exact mul_left_cancel₀ h2pi (by linear_combination hk')
          have hmZ : m = (q : ℤ) * k := by exact_mod_cast hmC
          exact hdvd ⟨k, hmZ⟩
        rw [geom_sum_eq hζ_ne]
        have hζq : ζ ^ q = 1 := by
          dsimp only [ζ]; rw [← Complex.exp_natCast_mul]
          have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
          have harg : (q : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (q : ℂ)) =
              (m : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hqne]
          rw [harg, Complex.exp_int_mul_two_pi_mul_I]
        rw [hζq, sub_self, zero_div]
    rw [← hgeom]
    -- Partition a ∈ range q by d = q / gcd(a, q) ∈ q.divisors
    have hpart : ∑ d ∈ q.divisors, ramanujanSum d m =
        ∑ d ∈ q.divisors, ∑ a ∈ (Finset.range q).filter (fun a ↦ q / Nat.gcd a q = d),
          Complex.exp (2 * Real.pi * Complex.I * ((a : ℤ) * m : ℂ) / (q : ℂ)) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      set k := q / d
      have hkd : k * d = q := Nat.div_mul_cancel hd_dvd
      have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
      unfold ramanujanSum
      refine Finset.sum_bij (fun r _ ↦ k * r) ?_ ?_ ?_ ?_
      · intro a ha
        have ha_lt : a < d := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have ha_cop : Nat.Coprime a d := (Finset.mem_filter.mp ha).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith), ?_⟩
        rw [← hkd, Nat.gcd_mul_left, ha_cop.gcd_eq_one, mul_one, Nat.mul_div_cancel_left d hk_pos]
      · intro a₁ _ a₂ _ heq; exact Nat.eq_of_mul_eq_mul_left hk_pos heq
      · intro b hb
        have hb_lt : b < q := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        have hb_d : q / Nat.gcd b q = d := (Finset.mem_filter.mp hb).2
        have hgcd_eq : Nat.gcd b q = k := by
          have hg_dvd : Nat.gcd b q ∣ q := Nat.gcd_dvd_right b q
          have h1 : Nat.gcd b q * d = q := by rw [← hb_d]; exact Nat.mul_div_cancel' hg_dvd
          have h2 : k * d = q := hkd
          exact Nat.eq_of_mul_eq_mul_right hd_pos (h1.trans h2.symm)
        have hk_dvd_b : k ∣ b := hgcd_eq ▸ Nat.gcd_dvd_left b q
        refine ⟨b / k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩,
          Nat.mul_div_cancel' hk_dvd_b⟩
        · exact Nat.div_lt_of_lt_mul (by rw [hkd]; exact hb_lt)
        · have hcop := Nat.coprime_div_gcd_div_gcd (hgcd_eq.symm ▸ hk_pos)
          rwa [hgcd_eq, ← hkd, Nat.mul_div_cancel_left d hk_pos] at hcop
      · intro a _
        have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast hk_pos.ne'
        congr 1
        rw [← hkd]; push_cast; field_simp [hk_ne]
    rw [hpart, ← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro ha
        refine ⟨q / Nat.gcd a q, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a q),
          by omega⟩, ha, rfl⟩
      · rintro ⟨_, _, ha, _⟩; exact ha
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro a h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  -- Step 2: Average over g ∈ varjuGammaBar (4 * q)
  have havg : ((((Finset.univ : Finset (varjuGammaBar (4 * q))).filter
        (fun g ↦ apollonianSpinPhaseFull v₀ 0 q g ≡ r [ZMOD q])).card : ℂ) /
      (Fintype.card (varjuGammaBar (4 * q)) : ℂ)) =
      (1 / (q : ℂ)) * ∑ d ∈ q.divisors, apollonianLocalDensityFull0 v₀ 0 r d := by
    have hcard_sum : ((((Finset.univ : Finset (varjuGammaBar (4 * q))).filter
          (fun g ↦ apollonianSpinPhaseFull v₀ 0 q g ≡ r [ZMOD q])).card : ℂ)) =
        (1 / (q : ℂ)) * ∑ g : varjuGammaBar (4 * q),
          ∑ d ∈ q.divisors, ramanujanSum d (apollonianSpinPhaseFull v₀ 0 q g - r) := by
      have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have hterm : ∀ g : varjuGammaBar (4 * q),
          (∑ d ∈ q.divisors, ramanujanSum d (apollonianSpinPhaseFull v₀ 0 q g - r)) =
            if apollonianSpinPhaseFull v₀ 0 q g ≡ r [ZMOD q] then (q : ℂ) else 0 := fun g ↦ by
        rw [← hfourier]
        congr 1
        exact propext ⟨fun h ↦ (Int.modEq_iff_dvd.mpr (by simpa [Int.dvd_neg] using h)).symm,
          fun h ↦ by simpa [Int.dvd_neg] using Int.modEq_iff_dvd.mp h.symm⟩
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      field_simp [hqne]
    rw [hcard_sum, div_eq_mul_inv, mul_comm ((1 / (q : ℂ)) * _), ← mul_assoc,
      mul_comm _ (1 / (q : ℂ)),
      mul_assoc, Finset.sum_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have : NeZero (4 * d) := ⟨by omega⟩
    have : Finite (varjuGammaBar (4 * d)) := finite_varjuGammaBar_of_neZero (4 * d)
    let : Fintype (varjuGammaBar (4 * d)) := Fintype.ofFinite _
    rw [apollonianLocalDensityFull0_eq v₀ 0 r hd_pos.ne']
    -- Push forward along the surjective homomorphism varjuGammaBar (4 * q) →* varjuGammaBar (4 * d)
    have h4dvd : 4 * d ∣ 4 * q := mul_dvd_mul_left 4 hd_dvd
    let φ : varjuGammaBar (4 * q) →* varjuGammaBar (4 * d) :=
      { toFun := fun g ↦ ⟨sl2ZiReduce h4dvd g.val, sl2ZiReduce_mem_varjuGammaBar h4dvd g.property⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
    have hsurj : Function.Surjective φ := by
      intro h
      obtain ⟨g, hg, hred⟩ := exists_lift_varjuGammaBar h4dvd h.property
      exact ⟨⟨g, hg⟩, Subtype.ext hred⟩
    have hphase_eq : ∀ g : varjuGammaBar (4 * q),
        ramanujanSum d (apollonianSpinPhaseFull v₀ 0 q g - r) =
          ramanujanSum d (apollonianSpinPhaseFull v₀ 0 d (φ g) - r) := by
      intro g
      set lift_g := (apollonianSpinMod_surjective (4 * q) g).choose
      have hlift_g : apollonianSpinMod (4 * q) lift_g = g :=
        (apollonianSpinMod_surjective (4 * q) g).choose_spec
      have hmod1 : (apollonianSpinToSO lift_g *ᵥ v₀) 0 ≡
          apollonianSpinPhaseFull v₀ 0 q g [ZMOD q] :=
        hlift_g ▸ apollonianSpinToSO_curv_modEq_phaseFull v₀ 0 q lift_g
      have hmod2 : (apollonianSpinToSO lift_g *ᵥ v₀) 0 ≡
          apollonianSpinPhaseFull v₀ 0 d (apollonianSpinMod (4 * d) lift_g) [ZMOD d] :=
        apollonianSpinToSO_curv_modEq_phaseFull v₀ 0 d lift_g
      have hφ_eq : apollonianSpinMod (4 * d) lift_g = φ g := by
        apply Subtype.ext
        change sl2GaussianMod (4 * d) lift_g.val = sl2ZiReduce h4dvd g.val
        have h1 : g.val = sl2GaussianMod (4 * q) lift_g.val := (congrArg Subtype.val hlift_g).symm
        rw [h1]
        ext i j <;> simp [sl2GaussianMod, sl2ZiReduce, ziModReduce, gaussianToZiMod,
          ZMod.cast_intCast h4dvd]
      rw [hφ_eq] at hmod2
      have hcong : apollonianSpinPhaseFull v₀ 0 q g ≡
          apollonianSpinPhaseFull v₀ 0 d (φ g) [ZMOD d] :=
        (hmod1.of_dvd (Int.natCast_dvd_natCast.mpr hd_dvd)).symm.trans hmod2
      unfold ramanujanSum
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hd_sub : (d : ℤ) ∣ (apollonianSpinPhaseFull v₀ 0 q g - r) -
          (apollonianSpinPhaseFull v₀ 0 d (φ g) - r) := by
        have := Int.modEq_iff_dvd.mp hcong.symm
        simpa [sub_sub_sub_cancel_right] using this
      obtain ⟨k, hk⟩ := hd_sub
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨(a : ℤ) * k, ?_⟩
      have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      have hkC : ((apollonianSpinPhaseFull v₀ 0 q g - r : ℤ) : ℂ) -
          ((apollonianSpinPhaseFull v₀ 0 d (φ g) - r : ℤ) : ℂ) = (d : ℂ) * (k : ℂ) := by
        exact_mod_cast hk
      have hsub : ((apollonianSpinPhaseFull v₀ 0 q g : ℤ) : ℂ) - (r : ℂ) =
          (((apollonianSpinPhaseFull v₀ 0 d (φ g) : ℤ) : ℂ) - (r : ℂ)) + (d : ℂ) * (k : ℂ) := by
        have hkC' : ((apollonianSpinPhaseFull v₀ 0 q g : ℤ) : ℂ) - (r : ℂ) -
            (((apollonianSpinPhaseFull v₀ 0 d (φ g) : ℤ) : ℂ) - (r : ℂ)) = (d : ℂ) * (k : ℂ) := by
          simpa using hkC
        linear_combination hkC'
      push_cast; rw [hsub]; field_simp [hd_ne]
    simp_rw [hphase_eq]
    unfold apollonianLocalDensityFull localModularDensity
    simp only [Finset.card_univ]
    -- Average invariance along surjective group hom φ
    have hfib_card : ∀ y : varjuGammaBar (4 * d),
        ((Finset.univ : Finset (varjuGammaBar (4 * q))).filter (fun x ↦ φ x = y)).card *
          Fintype.card (varjuGammaBar (4 * d)) = Fintype.card (varjuGammaBar (4 * q)) := by
      intro y
      have hsame : ∀ y₁ y₂ : varjuGammaBar (4 * d),
          ((Finset.univ : Finset (varjuGammaBar (4 * q))).filter (fun x ↦ φ x = y₁)).card =
          ((Finset.univ : Finset (varjuGammaBar (4 * q))).filter (fun x ↦ φ x = y₂)).card := by
        intro y₁ y₂
        obtain ⟨g₁, rfl⟩ := hsurj y₁
        obtain ⟨g₂, rfl⟩ := hsurj y₂
        refine Finset.card_bij (fun x _ ↦ g₂ * g₁⁻¹ * x) ?_ ?_ ?_
        · intro x hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [map_mul, map_mul, map_inv, (Finset.mem_filter.mp hx).2, inv_mul_cancel_right]
        · intro x₁ _ x₂ _ hEq; exact mul_left_cancel hEq
        · intro x hx
          refine ⟨g₁ * g₂⁻¹ * x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by group⟩
          rw [map_mul, map_mul, map_inv, (Finset.mem_filter.mp hx).2, inv_mul_cancel_right]
      have htot : ∑ y' : varjuGammaBar (4 * d),
          ((Finset.univ : Finset (varjuGammaBar (4 * q))).filter (fun x ↦ φ x = y')).card =
          Fintype.card (varjuGammaBar (4 * q)) := by
        rw [← Finset.card_biUnion]
        · have : Finset.biUnion Finset.univ (fun y' : varjuGammaBar (4 * d) ↦
              (Finset.univ : Finset (varjuGammaBar (4 * q))).filter (fun x ↦ φ x = y')) =
              Finset.univ := by ext x; simp
          rw [this, Finset.card_univ]
        · intro a _ b _ hab
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro x h1 h2
          exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [← htot]
      have hrew : ∑ y' : varjuGammaBar (4 * d),
          ((Finset.univ : Finset (varjuGammaBar (4 * q))).filter (fun x ↦ φ x = y')).card =
          ∑ _y' : varjuGammaBar (4 * d),
            ((Finset.univ : Finset (varjuGammaBar (4 * q))).filter (fun x ↦ φ x = y)).card :=
        Finset.sum_congr rfl fun y' _ ↦ hsame y' y
      rw [hrew, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    have hsum_push : ∑ x : varjuGammaBar (4 * q),
        ramanujanSum d (apollonianSpinPhaseFull v₀ 0 d (φ x) - r) =
        ∑ y : varjuGammaBar (4 * d),
          (((Finset.univ : Finset (varjuGammaBar (4 * q))).filter (fun x ↦ φ x = y)).card : ℂ) *
            ramanujanSum d (apollonianSpinPhaseFull v₀ 0 d y - r) := by
      have hbi : (Finset.univ : Finset (varjuGammaBar (4 * q))) =
          Finset.biUnion Finset.univ (fun y : varjuGammaBar (4 * d) ↦
            (Finset.univ : Finset (varjuGammaBar (4 * q))).filter (fun x ↦ φ x = y)) := by
        ext x; simp
      conv_lhs => rw [hbi]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hconst : ∑ x ∈ (Finset.univ : Finset (varjuGammaBar (4 * q))).filter (fun x ↦ φ x = y),
            ramanujanSum d (apollonianSpinPhaseFull v₀ 0 d (φ x) - r) =
            ∑ _x ∈ (Finset.univ : Finset (varjuGammaBar (4 * q))).filter (fun x ↦ φ x = y),
              ramanujanSum d (apollonianSpinPhaseFull v₀ 0 d y - r) :=
          Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
        rw [hconst, Finset.sum_const, nsmul_eq_mul]
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro x h1 h2
        exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hsum_push, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hfC : (((Finset.univ : Finset (varjuGammaBar (4 * q))).filter (fun x ↦ φ x = y)).card :
        ℂ) * (Fintype.card (varjuGammaBar (4 * d)) : ℂ) =
        (Fintype.card (varjuGammaBar (4 * q)) : ℂ) := by exact_mod_cast hfib_card y
    have hqC : (Fintype.card (varjuGammaBar (4 * q)) : ℂ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(1 : varjuGammaBar (4 * q))⟩).ne'
    have hdC : (Fintype.card (varjuGammaBar (4 * d)) : ℂ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(1 : varjuGammaBar (4 * d))⟩).ne'
    rw [← mul_assoc]
    congr 1
    rw [one_div, inv_mul_eq_div, div_eq_iff hqC]
    field_simp [hdC]
    linear_combination hfC
  -- Step 3: Bound ‖∑_{d ∣ q} apollonianLocalDensityFull0 v₀ 0 r d‖ ≤ 2^30 * √q
  have hsum_norm : ‖∑ d ∈ q.divisors, apollonianLocalDensityFull0 v₀ 0 r d‖ ≤
      (2 ^ 30 : ℝ) * Real.sqrt (q : ℝ) := by
    -- Every nonzero term d ∣ q has d = 2^a * 3^b * d' with a ≤ 11, b ≤ 1, d' sqf coprime to 6
    have hterm_bnd : ∀ d ∈ q.divisors,
        ‖apollonianLocalDensityFull0 v₀ 0 r d‖ ≤
          if d.factorization 2 ≤ 11 ∧ d.factorization 3 ≤ 1 ∧ Squarefree (d / 2 ^ d.factorization 2)
          then (2048 * 3 : ℝ) *
            (3 : ℝ) ^ (d / (2 ^ d.factorization 2 * 3 ^ d.factorization 3)).primeFactors.card
          else 0 := by
      intro d hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega)
      set a := d.factorization 2
      set d_odd := d / 2 ^ a
      have h2a_dvd : 2 ^ a ∣ d := Nat.ordProj_dvd d 2
      have hd_eq : d = 2 ^ a * d_odd := (Nat.mul_div_cancel' h2a_dvd).symm
      have hd_odd_pos : 1 ≤ d_odd := Nat.div_pos (Nat.le_of_dvd hd_pos h2a_dvd) (by positivity)
      have hcop2 : Nat.Coprime (2 ^ a) d_odd :=
        (Nat.coprime_ordCompl Nat.prime_two hd_pos.ne').pow_left a
      have hd_odd_odd : Odd d_odd := by
        rw [Nat.odd_iff]
        by_contra h
        have h2d : 2 ∣ d_odd := by omega
        have hcop2' : Nat.Coprime 2 d_odd := Nat.coprime_ordCompl Nat.prime_two hd_pos.ne'
        have := Nat.dvd_gcd (dvd_refl 2) h2d
        rw [hcop2'.gcd_eq_one] at this; omega
      have hmul_full : apollonianLocalDensityFull0 v₀ 0 r d =
          apollonianLocalDensityFull0 v₀ 0 r (2 ^ a) * apollonianLocalDensity0 v₀ 0 r d_odd := by
        have : NeZero (4 * (2 ^ a * d_odd)) := ⟨by positivity⟩
        have : NeZero (4 * 2 ^ a) := ⟨by positivity⟩
        have : NeZero d_odd := ⟨by omega⟩
        have : Finite (varjuGammaBar (4 * (2 ^ a * d_odd))) := finite_varjuGammaBar_of_neZero _
        have : Finite (varjuGammaBar (4 * 2 ^ a)) := finite_varjuGammaBar_of_neZero _
        have : Finite (varjuGammaBar d_odd) := finite_varjuGammaBar_of_neZero _
        let : Fintype (varjuGammaBar (4 * (2 ^ a * d_odd))) := Fintype.ofFinite _
        let : Fintype (varjuGammaBar (4 * 2 ^ a)) := Fintype.ofFinite _
        let : Fintype (varjuGammaBar d_odd) := Fintype.ofFinite _
        have hne1 : 2 ^ a * d_odd ≠ 0 := Nat.mul_ne_zero (pow_ne_zero a (by norm_num)) (by omega)
        have hne2 : 2 ^ a ≠ 0 := pow_ne_zero a (by norm_num)
        have hne3 : d_odd ≠ 0 := by omega
        rw [hd_eq, apollonianLocalDensityFull0_eq v₀ 0 r hne1,
          apollonianLocalDensityFull0_eq v₀ 0 r hne2,
          apollonianLocalDensity0_eq v₀ 0 r hne3]
        exact apollonianLocalDensityFull_mul_odd v₀ 0 r (Nat.one_le_pow a 2 (by norm_num))
          hd_odd_pos hd_odd_odd hcop2
      rw [hmul_full, norm_mul]
      split_ifs with hcond
      · obtain ⟨ha11, hb1, hsqf_odd⟩ := hcond
        -- Bound 2^a factor by 2048
        have h2_bnd : ‖apollonianLocalDensityFull0 v₀ 0 r (2 ^ a)‖ ≤ 2048 := by
          have : NeZero (4 * 2 ^ a) := ⟨by positivity⟩
          have : Finite (varjuGammaBar (4 * 2 ^ a)) := finite_varjuGammaBar_of_neZero _
          let : Fintype (varjuGammaBar (4 * 2 ^ a)) := Fintype.ofFinite _
          rw [apollonianLocalDensityFull0_eq v₀ 0 r (by positivity)]
          calc ‖apollonianLocalDensityFull v₀ 0 r (2 ^ a)‖
              ≤ ((2 ^ a : ℕ) : ℝ) := apollonianLocalDensityFull_norm_le v₀ 0 r (2 ^ a)
            _ ≤ ((2 ^ 11 : ℕ) : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) ha11
            _ = 2048 := by norm_num
        -- Split d_odd = 3^b * d' with Nat.Coprime d' 6
        set b := d.factorization 3
        have hb_eq : b = d_odd.factorization 3 := by
          dsimp only [b]
          rw [hd_eq, Nat.factorization_mul (by positivity) (by omega), add_apply]
          have h23 : (2 ^ a).factorization 3 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd fun h ↦ by
              have := (by decide : Nat.Prime 3).dvd_of_dvd_pow h; omega
          rw [h23, zero_add]
        set d' := d / (2 ^ a * 3 ^ b)
        have h3b_dvd : 3 ^ b ∣ d_odd := hb_eq ▸ Nat.ordProj_dvd d_odd 3
        have hd'_eq : d_odd = 3 ^ b * d' := by
          have h1 : d' = d_odd / 3 ^ b := (Nat.div_div_eq_div_mul d (2 ^ a) (3 ^ b)).symm
          rw [h1]; exact (Nat.mul_div_cancel' h3b_dvd).symm
        have hd'_pos : 1 ≤ d' := by
          have h1 : d' = d_odd / 3 ^ b := (Nat.div_div_eq_div_mul d (2 ^ a) (3 ^ b)).symm
          rw [h1]; exact Nat.div_pos (Nat.le_of_dvd (by omega) h3b_dvd) (by positivity)
        have hcop3 : Nat.Coprime (3 ^ b) d' := by
          have h1 : d' = d_odd / 3 ^ b := (Nat.div_div_eq_div_mul d (2 ^ a) (3 ^ b)).symm
          rw [h1, hb_eq]
          exact (Nat.coprime_ordCompl (by decide : Nat.Prime 3)
            (show d_odd ≠ 0 by omega)).pow_left _
        have hd'_odd : Odd d' := hd_odd_odd.of_dvd_nat (hd'_eq ▸ dvd_mul_left d' _)
        have hcop6 : Nat.Coprime d' 6 := by
          have h2c : Nat.Coprime d' 2 := by
            rw [Nat.coprime_two_right]; exact hd'_odd
          have h3c : Nat.Coprime d' 3 := by
            have h1 : d' = d_odd / 3 ^ b := (Nat.div_div_eq_div_mul d (2 ^ a) (3 ^ b)).symm
            rw [h1, hb_eq]
            exact (Nat.coprime_ordCompl (by decide : Nat.Prime 3) (show d_odd ≠ 0 by omega)).symm
          exact h2c.mul_right h3c
        have h3b_odd : Odd (3 ^ b) := Odd.pow (by decide : Odd 3)
        have hmul_odd : apollonianLocalDensity0 v₀ 0 r d_odd =
            apollonianLocalDensity0 v₀ 0 r (3 ^ b) * apollonianLocalDensity0 v₀ 0 r d' := by
          have : NeZero (3 ^ b * d') := ⟨by positivity⟩
          have : NeZero (3 ^ b) := ⟨by positivity⟩
          have : NeZero d' := ⟨by omega⟩
          have : Finite (varjuGammaBar (3 ^ b * d')) := finite_varjuGammaBar_of_neZero _
          have : Finite (varjuGammaBar (3 ^ b)) := finite_varjuGammaBar_of_neZero _
          have : Finite (varjuGammaBar d') := finite_varjuGammaBar_of_neZero _
          let : Fintype (varjuGammaBar (3 ^ b * d')) := Fintype.ofFinite _
          let : Fintype (varjuGammaBar (3 ^ b)) := Fintype.ofFinite _
          let : Fintype (varjuGammaBar d') := Fintype.ofFinite _
          rw [hd'_eq, apollonianLocalDensity0_eq v₀ 0 r (by positivity),
            apollonianLocalDensity0_eq v₀ 0 r (by positivity),
            apollonianLocalDensity0_eq v₀ 0 r (by omega)]
          exact apollonianLocalDensity_mul_odd v₀ 0 r (Nat.one_le_pow _ _ (by norm_num))
            hd'_pos h3b_odd hcop3 hcop6
        have h3_bnd : ‖apollonianLocalDensity0 v₀ 0 r (3 ^ b)‖ ≤ 3 := by
          have : NeZero (4 * 3 ^ b) := ⟨by positivity⟩
          have : NeZero (3 ^ b) := ⟨by positivity⟩
          have : Finite (varjuGammaBar (4 * 3 ^ b)) := finite_varjuGammaBar_of_neZero _
          have : Finite (varjuGammaBar (3 ^ b)) := finite_varjuGammaBar_of_neZero _
          let : Fintype (varjuGammaBar (4 * 3 ^ b)) := Fintype.ofFinite _
          let : Fintype (varjuGammaBar (3 ^ b)) := Fintype.ofFinite _
          rw [apollonianLocalDensity0_eq v₀ 0 r (by positivity),
            ← apollonianLocalDensityFull_eq_odd v₀ 0 r (Nat.one_le_pow _ _ (by norm_num)) h3b_odd]
          calc ‖apollonianLocalDensityFull v₀ 0 r (3 ^ b)‖
              ≤ ((3 ^ b : ℕ) : ℝ) := apollonianLocalDensityFull_norm_le v₀ 0 r (3 ^ b)
            _ ≤ ((3 ^ 1 : ℕ) : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hb1
            _ = 3 := by norm_num
        -- Induction on squarefree d' coprime to 6 using apollonianLocalDensity_prime_norm_le_three
        have hd'_sqf : Squarefree d' := hsqf_odd.squarefree_of_dvd (hd'_eq ▸ dvd_mul_left d' _)
        have hd'_bnd : ∀ m : ℕ, 1 ≤ m → Nat.Coprime m 6 → Squarefree m →
            ‖apollonianLocalDensity0 v₀ 0 r m‖ ≤ (3 : ℝ) ^ m.primeFactors.card := by
          intro m
          induction m using Nat.strong_induction_on with
          | ind m ih =>
            intro hm1 hmc6 hmsqf
            by_cases hm_eq1 : m = 1
            · subst hm_eq1
              simp only [Nat.primeFactors_one, Finset.card_empty, pow_zero]
              have : NeZero (4 * 1) := ⟨by norm_num⟩
              have : NeZero 1 := ⟨by norm_num⟩
              have : Finite (varjuGammaBar (4 * 1)) := finite_varjuGammaBar_of_neZero _
              have : Finite (varjuGammaBar 1) := finite_varjuGammaBar_of_neZero _
              let : Fintype (varjuGammaBar (4 * 1)) := Fintype.ofFinite _
              let : Fintype (varjuGammaBar 1) := Fintype.ofFinite _
              rw [apollonianLocalDensity0_eq v₀ 0 r (by norm_num),
                ← apollonianLocalDensityFull_eq_odd v₀ 0 r le_rfl odd_one]
              simpa using apollonianLocalDensityFull_norm_le v₀ 0 r 1
            · set p := m.minFac
              have hp : p.Prime := Nat.minFac_prime hm_eq1
              have hpm : p ∣ m := Nat.minFac_dvd m
              have hp5 : 5 ≤ p := by
                have h2 : p ≠ 2 := fun h ↦ by
                  have := Nat.dvd_gcd (h ▸ hpm) (show 2 ∣ 6 by norm_num)
                  rw [hmc6.gcd_eq_one] at this; omega
                have h3 : p ≠ 3 := fun h ↦ by
                  have := Nat.dvd_gcd (h ▸ hpm) (show 3 ∣ 6 by norm_num)
                  rw [hmc6.gcd_eq_one] at this; omega
                have h2le := hp.two_le
                have h4 : p ≠ 4 := fun h ↦ by rw [h] at hp; exact absurd hp (by decide)
                omega
              set m₁ := m / p
              have hm_eq : m = p * m₁ := (Nat.mul_div_cancel' hpm).symm
              have hm₁_pos : 1 ≤ m₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hpm) hp.pos
              have hcop_pm : Nat.Coprime p m₁ :=
                hp.coprime_iff_not_dvd.mpr fun h ↦
                  hp.not_isUnit (hmsqf p (hm_eq ▸ mul_dvd_mul_left p h))
              have hm₁_lt : m₁ < m := by
                rw [hm_eq]; exact lt_mul_of_one_lt_left (by omega) hp.one_lt
              have hm₁_c6 : Nat.Coprime m₁ 6 := hmc6.coprime_dvd_left (hm_eq ▸ dvd_mul_left m₁ p)
              have hm₁_sqf : Squarefree m₁ := hmsqf.squarefree_of_dvd (hm_eq ▸ dvd_mul_left m₁ p)
              have : NeZero (p * m₁) := ⟨by positivity⟩
              have : NeZero p := ⟨hp.ne_zero⟩
              have : NeZero m₁ := ⟨by omega⟩
              have : Finite (varjuGammaBar (p * m₁)) := finite_varjuGammaBar_of_neZero _
              have : Finite (varjuGammaBar p) := finite_varjuGammaBar_of_neZero _
              have : Finite (varjuGammaBar m₁) := finite_varjuGammaBar_of_neZero _
              let : Fintype (varjuGammaBar (p * m₁)) := Fintype.ofFinite _
              let : Fintype (varjuGammaBar p) := Fintype.ofFinite _
              let : Fintype (varjuGammaBar m₁) := Fintype.ofFinite _
              rw [hm_eq, apollonianLocalDensity0_eq v₀ 0 r (by positivity),
                apollonianLocalDensity_mul_odd v₀ 0 r hp.one_le hm₁_pos
                  (hp.odd_of_ne_two (by omega))
                  hcop_pm hm₁_c6, norm_mul,
                ← apollonianLocalDensity0_eq v₀ 0 r hp.ne_zero,
                ← apollonianLocalDensity0_eq v₀ 0 r (by omega)]
              have hp_b := apollonianLocalDensity_prime_norm_le_three hp hp5 hdesc hprim r
              have hm₁_b := ih m₁ hm₁_lt hm₁_pos hm₁_c6 hm₁_sqf
              have hpf : (p * m₁).primeFactors.card = 1 + m₁.primeFactors.card := by
                rw [hcop_pm.primeFactors_mul, Finset.card_union_of_disjoint, hp.primeFactors,
                  Finset.card_singleton]
                rw [Finset.disjoint_left]; intro q hq1 hq2
                have hqp : q = p := by simpa [hp.primeFactors] using hq1
                subst hqp
                exact hp.not_dvd_one (hcop_pm.gcd_eq_one ▸
                  Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hq2))
              rw [hpf, pow_add, pow_one]
              exact mul_le_mul hp_b hm₁_b (norm_nonneg _) (by norm_num)
        rw [hmul_odd, norm_mul]
        have hd'_b := hd'_bnd d' hd'_pos hcop6 hd'_sqf
        calc ‖apollonianLocalDensityFull0 v₀ 0 r (2 ^ a)‖ *
              (‖apollonianLocalDensity0 v₀ 0 r (3 ^ b)‖ * ‖apollonianLocalDensity0 v₀ 0 r d'‖)
            ≤ 2048 * (3 * (3 : ℝ) ^ d'.primeFactors.card) :=
              mul_le_mul h2_bnd (mul_le_mul h3_bnd hd'_b (norm_nonneg _) (by norm_num))
                (by positivity) (by norm_num)
          _ = (2048 * 3 : ℝ) * (3 : ℝ) ^ d'.primeFactors.card := by ring
      · -- Otherwise, either a ≥ 12, or b ≥ 2, or ¬ Squarefree d_odd: density is 0!
        have hzero : apollonianLocalDensityFull0 v₀ 0 r (2 ^ a) *
            apollonianLocalDensity0 v₀ 0 r d_odd = 0 := by
          have hprim_p : ∀ r : ℕ, r.Prime → ∃ j : Fin 4, ¬ (r : ℤ) ∣ v₀ j := by
            intro r hr; by_contra hall; push Not at hall
            have hd : r ∣ Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) :=
              Nat.dvd_gcd (Int.natCast_dvd.mp (hall 0))
                (Nat.dvd_gcd (Int.natCast_dvd.mp (hall 1))
                  (Nat.dvd_gcd (Int.natCast_dvd.mp (hall 2)) (Int.natCast_dvd.mp (hall 3))))
            rw [hprim] at hd; exact hr.not_dvd_one hd
          by_cases ha12 : 12 ≤ a
          · have : NeZero (4 * 2 ^ a) := ⟨by positivity⟩
            have : Finite (varjuGammaBar (4 * 2 ^ a)) := finite_varjuGammaBar_of_neZero _
            let : Fintype (varjuGammaBar (4 * 2 ^ a)) := Fintype.ofFinite _
            rw [apollonianLocalDensityFull0_eq v₀ 0 r (by positivity),
              apollonianLocalDensityFull_pow_two_eq_zero ha12 v₀ hdesc
                (hprim_p 2 Nat.prime_two) 0 r,
              zero_mul]
          · have hnsqf : ¬ Squarefree d_odd := by
              intro hsqf
              have hb1 : d.factorization 3 ≤ 1 := by
                by_contra hb2; push Not at hb2
                have h9_d : 3 ^ 2 ∣ d :=
                  (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hd_pos.ne').mpr hb2
                have hcop9 : Nat.Coprime (3 ^ 2) (2 ^ a) :=
                  (show Nat.Coprime 3 2 by decide).pow_left 2 |>.pow_right a
                have h9_odd : 3 ^ 2 ∣ d_odd := hcop9.dvd_of_dvd_mul_left (hd_eq ▸ h9_d)
                exact (by decide : Nat.Prime 3).not_isUnit (hsqf 3 (by simpa [sq] using h9_odd))
              exact hcond ⟨by omega, hb1, hsqf⟩
            have : NeZero d_odd := ⟨by omega⟩
            have : Finite (varjuGammaBar d_odd) := finite_varjuGammaBar_of_neZero _
            let : Fintype (varjuGammaBar d_odd) := Fintype.ofFinite _
            rw [apollonianLocalDensity_eq_zero_of_odd_not_squarefree hd_odd_pos hd_odd_odd hnsqf
                v₀ hdesc (fun p hp _ ↦ hprim_p p hp) 0 r, mul_zero]
        rw [← norm_mul, hzero, norm_zero]
    -- Sum over d ∈ q.divisors: factor out 2^a (≤ 12), 3^b (≤ 2), squarefree d' ∣ q'
    set q' := q / (2 ^ q.factorization 2 * 3 ^ q.factorization 3)
    have hq'_dvd : q' ∣ q :=
      Nat.div_dvd_of_dvd (Nat.Coprime.mul_dvd_of_dvd_of_dvd
        ((show Nat.Coprime 2 3 by decide).pow_left _ |>.pow_right _)
        (Nat.ordProj_dvd q 2) (Nat.ordProj_dvd q 3))
    have hq'_pos : 1 ≤ q' := Nat.pos_of_dvd_of_pos hq'_dvd (by omega)
    have hsum_sqf : ∑ d' ∈ q'.primeFactors.powerset, (3 : ℝ) ^ d'.card =
        (4 : ℝ) ^ q'.primeFactors.card := by
      rw [Finset.sum_powerset_apply_card (f := fun k ↦ (3 : ℝ) ^ k)]
      have := add_pow (3 : ℝ) (1 : ℝ) q'.primeFactors.card
      norm_num at this
      simpa [mul_comm] using this.symm
    -- Map each good d ∣ q injectively to (v_2(d), v_3(d), primeFactors of d / (2^a * 3^b))
    let goodD := q.divisors.filter (fun d ↦
      d.factorization 2 ≤ 11 ∧ d.factorization 3 ≤ 1 ∧ Squarefree (d / 2 ^ d.factorization 2))
    let Φ : ℕ → ℕ × ℕ × Finset ℕ := fun d ↦
      (d.factorization 2, d.factorization 3,
        (d / (2 ^ d.factorization 2 * 3 ^ d.factorization 3)).primeFactors)
    have hΦ_inj : Set.InjOn Φ (goodD : Set ℕ) := by
      intro d₁ hd₁ d₂ hd₂ heq
      have h1_pos : 0 < d₁ :=
        Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1) (by omega)
      have h2_pos : 0 < d₂ :=
        Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1) (by omega)
      have ha : d₁.factorization 2 = d₂.factorization 2 := congrArg Prod.fst heq
      have hb : d₁.factorization 3 = d₂.factorization 3 := congrArg (fun t ↦ t.2.1) heq
      have hpf : (d₁ / (2 ^ d₁.factorization 2 * 3 ^ d₁.factorization 3)).primeFactors =
          (d₂ / (2 ^ d₂.factorization 2 * 3 ^ d₂.factorization 3)).primeFactors :=
        congrArg (fun t ↦ t.2.2) heq
      have hsqf1 : Squarefree (d₁ / (2 ^ d₁.factorization 2 * 3 ^ d₁.factorization 3)) := by
        rw [← Nat.div_div_eq_div_mul]
        exact (Finset.mem_filter.mp hd₁).2.2.2.squarefree_of_dvd (Nat.div_dvd_of_dvd (by
          have : d₁ / 2 ^ d₁.factorization 2 =
              (d₁ / 2 ^ d₁.factorization 2) / 3 ^ d₁.factorization 3 * 3 ^ d₁.factorization 3 := by
            have h3d : 3 ^ d₁.factorization 3 ∣ d₁ / 2 ^ d₁.factorization 2 := by
              have hcop : Nat.Coprime (3 ^ d₁.factorization 3) (2 ^ d₁.factorization 2) :=
                (show Nat.Coprime 3 2 by decide).pow_left _ |>.pow_right _
              exact hcop.dvd_of_dvd_mul_left
                ((Nat.mul_div_cancel' (Nat.ordProj_dvd d₁ 2)).symm ▸ Nat.ordProj_dvd d₁ 3)
            exact (Nat.div_mul_cancel h3d).symm
          have h3d : 3 ^ d₁.factorization 3 ∣ d₁ / 2 ^ d₁.factorization 2 := by
            have hcop : Nat.Coprime (3 ^ d₁.factorization 3) (2 ^ d₁.factorization 2) :=
              (show Nat.Coprime 3 2 by decide).pow_left _ |>.pow_right _
            exact hcop.dvd_of_dvd_mul_left
              ((Nat.mul_div_cancel' (Nat.ordProj_dvd d₁ 2)).symm ▸ Nat.ordProj_dvd d₁ 3)
          exact h3d))
      have hsqf2 : Squarefree (d₂ / (2 ^ d₂.factorization 2 * 3 ^ d₂.factorization 3)) := by
        rw [← Nat.div_div_eq_div_mul]
        exact (Finset.mem_filter.mp hd₂).2.2.2.squarefree_of_dvd (Nat.div_dvd_of_dvd (by
          have hcop : Nat.Coprime (3 ^ d₂.factorization 3) (2 ^ d₂.factorization 2) :=
            (show Nat.Coprime 3 2 by decide).pow_left _ |>.pow_right _
          exact hcop.dvd_of_dvd_mul_left
            ((Nat.mul_div_cancel' (Nat.ordProj_dvd d₂ 2)).symm ▸ Nat.ordProj_dvd d₂ 3)))
      have hd1_dvd : 2 ^ d₁.factorization 2 * 3 ^ d₁.factorization 3 ∣ d₁ :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd
          ((show Nat.Coprime 2 3 by decide).pow_left _ |>.pow_right _)
          (Nat.ordProj_dvd d₁ 2) (Nat.ordProj_dvd d₁ 3)
      have hd2_dvd : 2 ^ d₂.factorization 2 * 3 ^ d₂.factorization 3 ∣ d₂ :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd
          ((show Nat.Coprime 2 3 by decide).pow_left _ |>.pow_right _)
          (Nat.ordProj_dvd d₂ 2) (Nat.ordProj_dvd d₂ 3)
      have hrem_eq : d₁ / (2 ^ d₁.factorization 2 * 3 ^ d₁.factorization 3) =
          d₂ / (2 ^ d₂.factorization 2 * 3 ^ d₂.factorization 3) := by
        have hprod : ∀ m : ℕ, Squarefree m → ∏ p ∈ m.primeFactors, p = m := fun m hm ↦ by
          have hm0 : m ≠ 0 := hm.ne_zero
          have hself : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
            have := Nat.prod_factorization_pow_eq_self hm0
            simpa [Finsupp.prod, Nat.support_factorization] using this
          conv_rhs => rw [← hself]
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          have hpr := (Nat.mem_primeFactors.mp hp).1
          have h1 : 1 ≤ m.factorization p := Nat.pos_of_ne_zero (by
            rwa [← Nat.support_factorization, Finsupp.mem_support_iff] at hp)
          have h2 : m.factorization p ≤ 1 := by
            by_contra hgt; push Not at hgt
            have hp2 : p ^ 2 ∣ m := (Nat.Prime.pow_dvd_iff_le_factorization hpr hm0).mpr hgt
            exact hpr.not_isUnit (hm p (by simpa [sq] using hp2))
          have : m.factorization p = 1 := by omega
          rw [this, pow_one]
        rw [← hprod _ hsqf1, ← hprod _ hsqf2, hpf]
      rw [← Nat.mul_div_cancel' hd1_dvd, ← Nat.mul_div_cancel' hd2_dvd, hrem_eq, ha, hb]
    have hΦ_sub : goodD.image Φ ⊆
        Finset.range 12 ×ˢ (Finset.range 2 ×ˢ q'.primeFactors.powerset) := by
      intro t ht
      rw [Finset.mem_image] at ht
      obtain ⟨d, hd, rfl⟩ := ht
      have hcond := (Finset.mem_filter.mp hd).2
      have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
      dsimp only [Φ]
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
          Finset.mem_powerset.mpr ?_⟩⟩
      intro p hp
      obtain ⟨hpr, hpd, _⟩ := Nat.mem_primeFactors.mp hp
      have hpd_d : p ∣ d := hpd.trans (Nat.div_dvd_of_dvd (Nat.Coprime.mul_dvd_of_dvd_of_dvd
        ((show Nat.Coprime 2 3 by decide).pow_left _ |>.pow_right _)
        (Nat.ordProj_dvd d 2) (Nat.ordProj_dvd d 3)))
      have hp_ne2 : p ≠ 2 := by
        intro h2; subst h2
        have h1 : 2 ∣ d / 2 ^ d.factorization 2 := by
          have : d / (2 ^ d.factorization 2 * 3 ^ d.factorization 3) ∣
              d / 2 ^ d.factorization 2 := by
            rw [← Nat.div_div_eq_div_mul]
            exact Nat.div_dvd_of_dvd (by
              have hcop : Nat.Coprime (3 ^ d.factorization 3) (2 ^ d.factorization 2) :=
                (show Nat.Coprime 3 2 by decide).pow_left _ |>.pow_right _
              exact hcop.dvd_of_dvd_mul_left
                ((Nat.mul_div_cancel' (Nat.ordProj_dvd d 2)).symm ▸ Nat.ordProj_dvd d 3))
          exact hpd.trans this
        have hcop := Nat.coprime_ordCompl Nat.prime_two
          (Nat.pos_of_dvd_of_pos hd_dvd (by omega)).ne'
        have := Nat.dvd_gcd dvd_rfl h1
        rw [hcop.gcd_eq_one] at this; omega
      have hp_ne3 : p ≠ 3 := by
        intro h3; subst h3
        have h1 : 3 ∣ d / 3 ^ d.factorization 3 := by
          have : d / (2 ^ d.factorization 2 * 3 ^ d.factorization 3) ∣
              d / 3 ^ d.factorization 3 := by
            rw [mul_comm, ← Nat.div_div_eq_div_mul]
            exact Nat.div_dvd_of_dvd (by
              have hcop : Nat.Coprime (2 ^ d.factorization 2) (3 ^ d.factorization 3) :=
                (show Nat.Coprime 2 3 by decide).pow_left _ |>.pow_right _
              exact hcop.dvd_of_dvd_mul_left
                ((Nat.mul_div_cancel' (Nat.ordProj_dvd d 3)).symm ▸ Nat.ordProj_dvd d 2))
          exact hpd.trans this
        have hcop := Nat.coprime_ordCompl (by decide : Nat.Prime 3)
          (Nat.pos_of_dvd_of_pos hd_dvd (by omega)).ne'
        have := Nat.dvd_gcd dvd_rfl h1
        rw [hcop.gcd_eq_one] at this; omega
      have hp_q' : p ∣ q' := by
        have hp_q : p ∣ q := hpd_d.trans hd_dvd
        have hcop23 : Nat.Coprime p (2 ^ q.factorization 2 * 3 ^ q.factorization 3) := by
          refine Nat.Coprime.mul_right ?_ ?_
          · exact (hpr.coprime_iff_not_dvd.mpr fun h ↦
              hp_ne2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp h)).pow_right _
          · exact (hpr.coprime_iff_not_dvd.mpr fun h ↦
              hp_ne3 ((Nat.prime_dvd_prime_iff_eq hpr (by decide)).mp h)).pow_right _
        have hmul_q : 2 ^ q.factorization 2 * 3 ^ q.factorization 3 * q' = q :=
          Nat.mul_div_cancel' (Nat.Coprime.mul_dvd_of_dvd_of_dvd
            ((show Nat.Coprime 2 3 by decide).pow_left _ |>.pow_right _)
            (Nat.ordProj_dvd q 2) (Nat.ordProj_dvd q 3))
        exact hcop23.dvd_of_dvd_mul_left (hmul_q.symm ▸ hp_q)
      exact Nat.mem_primeFactors.mpr ⟨hpr, hp_q', by omega⟩
    calc ‖∑ d ∈ q.divisors, apollonianLocalDensityFull0 v₀ 0 r d‖
        ≤ ∑ d ∈ q.divisors, ‖apollonianLocalDensityFull0 v₀ 0 r d‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ q.divisors,
            if d.factorization 2 ≤ 11 ∧ d.factorization 3 ≤ 1 ∧
                Squarefree (d / 2 ^ d.factorization 2)
            then (2048 * 3 : ℝ) *
              (3 : ℝ) ^ (d / (2 ^ d.factorization 2 * 3 ^ d.factorization 3)).primeFactors.card
            else 0 := Finset.sum_le_sum hterm_bnd
      _ = ∑ d ∈ goodD, (2048 * 3 : ℝ) * (3 : ℝ) ^ (Φ d).2.2.card := by
            rw [← Finset.sum_filter]
      _ = ∑ t ∈ goodD.image Φ, (2048 * 3 : ℝ) * (3 : ℝ) ^ t.2.2.card :=
            (Finset.sum_image (f := fun t : ℕ × ℕ × Finset ℕ ↦
              (2048 * 3 : ℝ) * (3 : ℝ) ^ t.2.2.card) (fun x hx y hy h ↦ hΦ_inj hx hy h)).symm
      _ ≤ ∑ t ∈ Finset.range 12 ×ˢ (Finset.range 2 ×ˢ q'.primeFactors.powerset),
            (2048 * 3 : ℝ) * (3 : ℝ) ^ t.2.2.card :=
            Finset.sum_le_sum_of_subset_of_nonneg hΦ_sub fun _ _ _ ↦ by positivity
      _ = 12 * 2 * (2048 * 3 : ℝ) * (4 : ℝ) ^ q'.primeFactors.card := by
            rw [Finset.sum_product]
            simp_rw [Finset.sum_product, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← Finset.mul_sum, hsum_sqf]
            ring
      _ ≤ 12 * 2 * (2048 * 3 : ℝ) * (4096 * Real.sqrt (q' : ℝ)) :=
            mul_le_mul_of_nonneg_left (four_pow_omega_le_sqrt q' hq'_pos) (by norm_num)
      _ ≤ (2 ^ 30 : ℝ) * Real.sqrt (q : ℝ) := by
            have hq'_le : Real.sqrt (q' : ℝ) ≤ Real.sqrt (q : ℝ) :=
              Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_of_dvd (by omega) hq'_dvd)
            nlinarith [Real.sqrt_nonneg (q : ℝ)]
  -- Step 4: Take norms of havg
  have hnorm_lhs : ‖((((Finset.univ : Finset (varjuGammaBar (4 * q))).filter
        (fun g ↦ apollonianSpinPhaseFull v₀ 0 q g ≡ r [ZMOD q])).card : ℂ) /
      (Fintype.card (varjuGammaBar (4 * q)) : ℂ))‖ =
      ((((Finset.univ : Finset (varjuGammaBar (4 * q))).filter
        (fun g ↦ apollonianSpinPhaseFull v₀ 0 q g ≡ r [ZMOD q])).card : ℝ) /
      (Fintype.card (varjuGammaBar (4 * q)) : ℝ)) := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
  rw [← hnorm_lhs, havg, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc (1 / (q : ℝ)) * ‖∑ d ∈ q.divisors, apollonianLocalDensityFull0 v₀ 0 r d‖
      ≤ (1 / (q : ℝ)) * ((2 ^ 30 : ℝ) * Real.sqrt (q : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_norm (by positivity)
    _ = (2 ^ 30 : ℝ) / Real.sqrt (q : ℝ) := by
        have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hq_pos.le
        have hne : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
        field_simp [hq_pos.ne', hne]
        linarith


end Papers.arxiv_1205_4416
