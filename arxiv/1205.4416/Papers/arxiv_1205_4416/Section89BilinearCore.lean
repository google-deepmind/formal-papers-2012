/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.Section7MinorArcs
public import Papers.arxiv_1205_4416.Section8PairSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Bilinear Core for Sections 8 & 9 (`Q₀ ≤ q ≤ M`)

Provides the common analytic and arithmetic machinery used by both Section 8 (`Q₀ ≤ q < X`) and
Section 9 (`X ≤ q ≤ M`):
1. `exists_q0_qtilde_split`: canonical 3-way coprime splitting `q₀ = q_sf * (q_sq * q_d)` where
   `q_sf` is odd squarefree coprime to `q_sq * q_d * qtilde`, `q_sq` is odd-squarefull, and
   `q_d ∣ qtilde`.
2. `norm_one_sub_fareySpike_le_one`: on disjoint Farey major arcs (`2 * K₀ * Q₀^2 ≤ N`),
   `‖1 - fareySpike Q₀ N K₀ θ‖ ≤ 1` for all `θ : ℝ`.
3. `norm_gaussProdExpSumMain_sq_le_cauchy`: Cauchy–Schwarz in the Möbius variable `d ∈ [1, U]`.
4. `sum_coprime_norm_gaussProdExpSumSlice_sq_le`: opens the square in `p, p' ∈ spinProdEnsemble`,
   substitutes `gaussQuadSum_poisson`, interchanges the finite `r`-sum with the 4-fold Gaussian
   `tsum`, and isolates `pairExpSum q q₀`.
5. `section8_arc_integral_le`: integrates over `|β| ≤ 1 / (q * (N / X))` for `q ≤ X` with a
   uniform-in-`(n, m, n', m')` pair-sum bound `B p p'`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix MeasureTheory Real ArithmeticFunction

/-! ### 1. Canonical 3-Way Splitting of `q₀` Relative to `qtilde` -/

/-- A prime dividing a finite product divides one of its factors. -/
private lemma prime_dvd_finset_prod {ι : Type*} {p : ℕ} (hp : Nat.Prime p) (s : Finset ι)
    (f : ι → ℕ) (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty] at h; exact (hp.not_dvd_one h).elim
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hid⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩

/-- Canonical 3-way factorization of `q₀ ≥ 1` relative to `qtilde ≥ 1`:
`q₀ = q_sf * (q_sq * q_d)` with `q_sf` odd squarefree coprime to `q_sq * q_d * qtilde`,
`q_sq` odd-squarefull (`∀ p ∈ q_sq.primeFactors, p ≠ 2 → p^2 ∣ q_sq`), `q_d ∣ qtilde`, and
`Nat.Coprime q_sq q_d`. -/
theorem exists_q0_qtilde_split {q₀ qtilde : ℕ} (hq₀ : 1 ≤ q₀) :
    ∃ (q_sf q_sq q_d : ℕ),
      1 ≤ q_sf ∧ 1 ≤ q_sq ∧ 1 ≤ q_d ∧
      q₀ = q_sf * (q_sq * q_d) ∧
      Odd q_sf ∧ Squarefree q_sf ∧
      Nat.Coprime q_sf (q_sq * q_d * qtilde) ∧
      (∀ p ∈ q_sq.primeFactors, p ≠ 2 → p ^ 2 ∣ q_sq) ∧
      q_d ∣ qtilde ∧ Nat.Coprime q_sq q_d := by
  have hq₀_ne : q₀ ≠ 0 := by omega
  let S_sf := q₀.primeFactors.filter (fun p ↦ p ≠ 2 ∧ ¬ (p ^ 2 ∣ q₀) ∧ ¬ (p ∣ qtilde))
  let S_d := q₀.primeFactors.filter (fun p ↦ p ≠ 2 ∧ ¬ (p ^ 2 ∣ q₀) ∧ (p ∣ qtilde))
  let S_sq := q₀.primeFactors.filter (fun p ↦ p = 2 ∨ p ^ 2 ∣ q₀)
  let q_sf := ∏ p ∈ S_sf, p ^ q₀.factorization p
  let q_d := ∏ p ∈ S_d, p ^ q₀.factorization p
  let q_sq := ∏ p ∈ S_sq, p ^ q₀.factorization p
  have hpos_of : ∀ S : Finset ℕ, S ⊆ q₀.primeFactors →
      1 ≤ ∏ p ∈ S, p ^ q₀.factorization p := fun S hS ↦
    Finset.one_le_prod fun p hp ↦
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (hS hp)).pos
  have hsf_pos : 1 ≤ q_sf := hpos_of S_sf (Finset.filter_subset _ _)
  have hsq_pos : 1 ≤ q_sq := hpos_of S_sq (Finset.filter_subset _ _)
  have hd_pos : 1 ≤ q_d := hpos_of S_d (Finset.filter_subset _ _)
  have hdisj_sd : Disjoint S_sq S_d := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    rcases h1' with rfl | hsq
    · exact h2'.1 rfl
    · exact h2'.2.1 hsq
  have hdisj_sf : Disjoint S_sf (S_sq ∪ S_d) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with hsq | hd
    · rcases (Finset.mem_filter.mp hsq).2 with rfl | hp2
      · exact h1'.1 rfl
      · exact h1'.2.1 hp2
    · exact h1'.2.2 (Finset.mem_filter.mp hd).2.2.2
  have hunion : S_sf ∪ (S_sq ∪ S_d) = q₀.primeFactors := by
    ext p
    simp only [Finset.mem_union, S_sf, S_sq, S_d, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | (⟨h, _⟩ | ⟨h, _⟩)) <;> exact h
    · intro hp
      by_cases h2 : p = 2
      · exact Or.inr (Or.inl ⟨hp, Or.inl h2⟩)
      · by_cases hp2 : p ^ 2 ∣ q₀
        · exact Or.inr (Or.inl ⟨hp, Or.inr hp2⟩)
        · by_cases hqt' : p ∣ qtilde
          · exact Or.inr (Or.inr ⟨hp, h2, hp2, hqt'⟩)
          · exact Or.inl ⟨hp, h2, hp2, hqt'⟩
  have hmul : q₀ = q_sf * (q_sq * q_d) := by
    have hself := (Nat.prod_factorization_pow_eq_self hq₀_ne).symm
    change q₀ = ∏ p ∈ q₀.primeFactors, p ^ q₀.factorization p at hself
    rw [← hunion, Finset.prod_union hdisj_sf, Finset.prod_union hdisj_sd] at hself
    exact hself
  have hexp_eq_one : ∀ p ∈ q₀.primeFactors, ¬ (p ^ 2 ∣ q₀) → q₀.factorization p = 1 := by
    intro p hp hnd
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ q₀ := Nat.dvd_of_mem_primeFactors hp
    have hpos : 1 ≤ q₀.factorization p :=
      (hpr.pow_dvd_iff_le_factorization hq₀_ne).mp (by simpa using hdvd)
    by_contra hne
    have hge2 : 2 ≤ q₀.factorization p := by omega
    exact hnd ((hpr.pow_dvd_iff_le_factorization hq₀_ne).mpr hge2)
  have hsf_eq : q_sf = ∏ p ∈ S_sf, p := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have h1 := Finset.mem_filter.mp hp
    rw [hexp_eq_one p h1.1 h1.2.2.1, pow_one]
  have hd_eq : q_d = ∏ p ∈ S_d, p := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have h1 := Finset.mem_filter.mp hp
    rw [hexp_eq_one p h1.1 h1.2.2.1, pow_one]
  have hsf_odd : Odd q_sf := by
    rw [hsf_eq, Nat.odd_iff]
    have : ¬ (2 ∣ ∏ p ∈ S_sf, p) := by
      intro h2
      obtain ⟨p, hp, h2p⟩ := prime_dvd_finset_prod Nat.prime_two S_sf id h2
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have heq : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h2p
      exact (Finset.mem_filter.mp hp).2.1 heq.symm
    omega
  have hsf_sqf : Squarefree q_sf := by
    rw [hsf_eq, Nat.squarefree_iff_prime_squarefree]
    intro p hpr hpp
    have hp_mem : p ∈ S_sf := by
      have hp_dvd : p ∣ ∏ r ∈ S_sf, r := (dvd_mul_left p p).trans (by simpa [sq] using hpp)
      have hpr' : Nat.Prime p := Nat.prime_iff.mpr (Nat.irreducible_iff_prime.mp hpr)
      obtain ⟨r, hr, hpr_dvd⟩ := prime_dvd_finset_prod hpr' S_sf id hp_dvd
      have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
      rwa [(Nat.prime_dvd_prime_iff_eq hpr' hr_pr).mp hpr_dvd]
    have hpp_q0 : p ^ 2 ∣ q₀ := by
      rw [hmul, sq]; exact hpp.trans (by rw [← hsf_eq]; exact dvd_mul_right _ _)
    exact (Finset.mem_filter.mp hp_mem).2.2.1 hpp_q0
  have hcop_prod : ∀ A B : Finset ℕ, A ⊆ q₀.primeFactors → B ⊆ q₀.primeFactors → Disjoint A B →
      Nat.Coprime (∏ p ∈ A, p ^ q₀.factorization p) (∏ p ∈ B, p ^ q₀.factorization p) := by
    intro A B hA hB hdisj
    refine Nat.coprime_prod_left_iff.mpr fun p hp ↦ Nat.coprime_prod_right_iff.mpr fun r hr ↦ ?_
    have hpr_p := Nat.prime_of_mem_primeFactors (hA hp)
    have hpr_r := Nat.prime_of_mem_primeFactors (hB hr)
    have hne : p ≠ r := fun h ↦ Finset.disjoint_left.mp hdisj hp (h ▸ hr)
    exact ((Nat.coprime_primes hpr_p hpr_r).mpr hne).pow _ _
  have hcop_sf_rest : Nat.Coprime q_sf (q_sq * q_d * qtilde) := by
    have h1 : Nat.Coprime q_sf q_sq :=
      hcop_prod S_sf S_sq (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (Disjoint.mono_right Finset.subset_union_left hdisj_sf)
    have h2 : Nat.Coprime q_sf q_d :=
      hcop_prod S_sf S_d (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (Disjoint.mono_right Finset.subset_union_right hdisj_sf)
    have h3 : Nat.Coprime q_sf qtilde := by
      rw [hsf_eq]
      refine Nat.coprime_prod_left_iff.mpr fun p hp ↦ ?_
      have h1' := Finset.mem_filter.mp hp
      exact (Nat.prime_of_mem_primeFactors h1'.1).coprime_iff_not_dvd.mpr h1'.2.2.2
    exact (h1.mul_right h2).mul_right h3
  have hcop_sq_d : Nat.Coprime q_sq q_d :=
    hcop_prod S_sq S_d (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_sd
  have hsq_full : ∀ p ∈ q_sq.primeFactors, p ≠ 2 → p ^ 2 ∣ q_sq := by
    intro p hp hp2
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ q_sq := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨r, hr, hpr_dvd⟩ :=
      prime_dvd_finset_prod hpr S_sq (fun r ↦ r ^ q₀.factorization r) hp_dvd
    have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
    have hpr_eq : p = r := (Nat.prime_dvd_prime_iff_eq hpr hr_pr).mp (hpr.dvd_of_dvd_pow hpr_dvd)
    subst hpr_eq
    have hp_sq0 : p ^ 2 ∣ q₀ := ((Finset.mem_filter.mp hr).2).resolve_left hp2
    have hge2 : 2 ≤ q₀.factorization p :=
      (hpr.pow_dvd_iff_le_factorization hq₀_ne).mp hp_sq0
    exact (Nat.pow_dvd_pow p hge2).trans (Finset.dvd_prod_of_mem _ hr)
  have hd_dvd_qt : q_d ∣ qtilde := by
    rw [hd_eq]
    have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ p ∣ qtilde) → (∏ p ∈ S, p) ∣ qtilde := by
      intro S
      induction S using Finset.induction with
      | empty => intro _; simp
      | @insert a S ha ih =>
        intro hS
        rw [Finset.prod_insert ha]
        have ha_pr : Nat.Prime a := (hS a (Finset.mem_insert_self a S)).1
        have ha_dvd : a ∣ qtilde := (hS a (Finset.mem_insert_self a S)).2
        have hS_dvd : (∏ p ∈ S, p) ∣ qtilde := ih fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime a (∏ p ∈ S, p) :=
          Nat.coprime_prod_right_iff.mpr fun p hp ↦
            (Nat.coprime_primes ha_pr (hS p (Finset.mem_insert_of_mem hp)).1).mpr
              (fun h ↦ ha (h ▸ hp))
        exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hS_dvd
    exact hgen S_d fun p hp ↦
      ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.2.2⟩
  exact ⟨q_sf, q_sq, q_d, hsf_pos, hsq_pos, hd_pos, hmul, hsf_odd, hsf_sqf,
    hcop_sf_rest, hsq_full, hd_dvd_qt, hcop_sq_d⟩

/-! ### 2. Disjoint Farey Spike Bound `‖1 - fareySpike‖ ≤ 1` -/

/-- When the Farey major arcs are pairwise disjoint (`2 * K₀ * Q₀^2 ≤ N`), at most one tent
summand of `fareySpike Q₀ N K₀ θ` is nonzero at any `θ : ℝ`, so `‖1 - fareySpike Q₀ N K₀ θ‖ ≤ 1`. -/
theorem norm_one_sub_fareySpike_le_one {Q₀ : ℕ} {N K₀ θ : ℝ}
    (hQ₀ : 2 ≤ Q₀) (hN : 0 < N) (hK₀ : 0 < K₀) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N) :
    ‖1 - fareySpike Q₀ N K₀ θ‖ ≤ 1 := by
  have hQ₀_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast (show 0 < Q₀ by omega)
  have hKN : 2 * K₀ / N ≤ 1 / (Q₀ : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ hN (sq_pos_of_pos hQ₀_pos)]; linarith
  have hKN_lt1 : 2 * K₀ / N < 1 := by
    have : 1 / (Q₀ : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (sq_pos_of_pos hQ₀_pos)]
      have : (2 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hQ₀
      nlinarith
    linarith
  have hhat_nz : ∀ c : ℝ, hatFunc (N / K₀ * (θ - c)) ≠ 0 → |θ - c| < K₀ / N := by
    intro c hc
    by_contra hle; push Not at hle
    have h1 : 1 ≤ |N / K₀ * (θ - c)| := by
      rw [abs_mul, abs_of_pos (div_pos hN hK₀)]
      have := mul_le_mul_of_nonneg_left hle (div_pos hN hK₀).le
      rwa [show N / K₀ * (K₀ / N) = 1 by field_simp] at this
    have hmin_le : min (1 + N / K₀ * (θ - c)) (1 - N / K₀ * (θ - c)) ≤ 0 := by
      rcases le_abs.mp h1 with hpos | hneg
      · exact (min_le_right _ _).trans (by linarith)
      · exact (min_le_left _ _).trans (by linarith)
    exact hc (by unfold hatFunc; exact max_eq_left hmin_le)
  -- Sum of real tent functions lies in [0, 1]
  set s : ℝ := ∑ q ∈ Finset.Ico 1 Q₀,
    ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      if q = 1 ∧ r = 0 then hatFunc (N / K₀ * θ) + hatFunc (N / K₀ * (θ - 1))
      else hatFunc (N / K₀ * (θ - (r : ℝ) / (q : ℝ)))
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun r _ ↦ by
    split_ifs
    · exact add_nonneg (hatFunc_nonneg _) (hatFunc_nonneg _)
    · exact hatFunc_nonneg _
  have hs_le1 : s ≤ 1 := by
    -- Any two distinct centers in {r/q : 1 ≤ q < Q₀, 0 ≤ r < q, (r,q)=1} ∪ {1} are ≥ 2 K₀ / N apart
    let f : ℕ → ℕ → ℝ := fun q r ↦
      if q = 1 ∧ r = 0 then hatFunc (N / K₀ * θ) + hatFunc (N / K₀ * (θ - 1))
      else hatFunc (N / K₀ * (θ - (r : ℝ) / (q : ℝ)))
    have hf_le1 : ∀ q r, f q r ≤ 1 := fun q r ↦ by
      dsimp only [f]; split_ifs
      · by_cases h0 : hatFunc (N / K₀ * θ) = 0
        · rw [h0, zero_add]; exact hatFunc_le_one _
        · by_cases h1 : hatFunc (N / K₀ * (θ - 1)) = 0
          · rw [h1, add_zero]; exact hatFunc_le_one _
          · exfalso
            have ha := hhat_nz 0 (by simpa using h0)
            have hb := hhat_nz 1 h1
            have : (1 : ℝ) ≤ |θ - 0| + |θ - 1| := by
              have hsub := abs_sub_le (0 : ℝ) θ 1
              rw [abs_sub_comm 0 θ] at hsub
              have h01 : |(0 : ℝ) - 1| = 1 := by norm_num
              linarith
            have h2k : K₀ / N + K₀ / N = 2 * K₀ / N := by ring
            linarith [hKN_lt1]
      · exact hatFunc_le_one _
    have hpair : ∀ q₁ ∈ Finset.Ico 1 Q₀, ∀ r₁ ∈ (Finset.range q₁).filter (fun r ↦ Nat.Coprime r q₁),
        ∀ q₂ ∈ Finset.Ico 1 Q₀, ∀ r₂ ∈ (Finset.range q₂).filter (fun r ↦ Nat.Coprime r q₂),
        (q₁, r₁) ≠ (q₂, r₂) → f q₁ r₁ ≠ 0 → f q₂ r₂ = 0 := by
      intro q₁ hq₁ r₁ hr₁ q₂ hq₂ r₂ hr₂ hne hnz1
      by_contra hnz2
      have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hq₁).1
      have hq2_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hq₂).1
      have hq1_lt : (q₁ : ℝ) < (Q₀ : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hq₁).2
      have hq2_lt : (q₂ : ℝ) < (Q₀ : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hq₂).2
      have hdist_gt : ∀ (a₁ b₁ a₂ b₂ : ℕ), 1 ≤ b₁ → b₁ < Q₀ → 1 ≤ b₂ → b₂ < Q₀ →
          (a₁ : ℝ) / (b₁ : ℝ) ≠ (a₂ : ℝ) / (b₂ : ℝ) →
          2 * K₀ / N ≤ |(a₁ : ℝ) / (b₁ : ℝ) - (a₂ : ℝ) / (b₂ : ℝ)| := by
        intro a₁ b₁ a₂ b₂ hb1 hb1Q hb2 hb2Q hneq
        have hb1p : (0 : ℝ) < (b₁ : ℝ) := by exact_mod_cast hb1
        have hb2p : (0 : ℝ) < (b₂ : ℝ) := by exact_mod_cast hb2
        have hnum_ne : (a₁ : ℤ) * (b₂ : ℤ) - (a₂ : ℤ) * (b₁ : ℤ) ≠ 0 := by
          intro h0; apply hneq; rw [div_eq_div_iff hb1p.ne' hb2p.ne']
          have h1 : (a₁ : ℤ) * (b₂ : ℤ) = (a₂ : ℤ) * (b₁ : ℤ) := sub_eq_zero.mp h0
          exact_mod_cast h1
        have h1le : (1 : ℝ) ≤ |(a₁ : ℝ) * (b₂ : ℝ) - (a₂ : ℝ) * (b₁ : ℝ)| := by
          have h1 : (1 : ℤ) ≤ |(a₁ : ℤ) * (b₂ : ℤ) - (a₂ : ℤ) * (b₁ : ℤ)| :=
            Int.one_le_abs hnum_ne
          exact_mod_cast h1
        have hdiff : |(a₁ : ℝ) / (b₁ : ℝ) - (a₂ : ℝ) / (b₂ : ℝ)| =
            |(a₁ : ℝ) * (b₂ : ℝ) - (a₂ : ℝ) * (b₁ : ℝ)| / ((b₁ : ℝ) * (b₂ : ℝ)) := by
          rw [div_sub_div _ _ hb1p.ne' hb2p.ne', mul_comm (b₁ : ℝ) (a₂ : ℝ),
            abs_div, abs_of_pos (mul_pos hb1p hb2p)]
        rw [hdiff]
        have hprod_le : (b₁ : ℝ) * (b₂ : ℝ) ≤ (Q₀ : ℝ) ^ 2 := by
          have hb1' : (b₁ : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hb1Q.le
          have hb2' : (b₂ : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hb2Q.le
          nlinarith
        calc 2 * K₀ / N ≤ 1 / (Q₀ : ℝ) ^ 2 := hKN
          _ ≤ 1 / ((b₁ : ℝ) * (b₂ : ℝ)) :=
              one_div_le_one_div_of_le (mul_pos hb1p hb2p) hprod_le
          _ ≤ |(a₁ : ℝ) * (b₂ : ℝ) - (a₂ : ℝ) * (b₁ : ℝ)| / ((b₁ : ℝ) * (b₂ : ℝ)) :=
              div_le_div_of_nonneg_right h1le (mul_pos hb1p hb2p).le
      have hcenter : ∀ q ∈ Finset.Ico 1 Q₀,
          ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          f q r ≠ 0 →
            ∃ a : ℕ, (a = r ∨ (q = 1 ∧ r = 0 ∧ a = 1)) ∧ |θ - (a : ℝ) / (q : ℝ)| < K₀ / N := by
        intro q _ r _ hnz
        dsimp only [f] at hnz
        split_ifs at hnz with h10
        · by_cases h0 : hatFunc (N / K₀ * θ) ≠ 0
          · exact ⟨0, Or.inl h10.2.symm, by simpa using hhat_nz 0 (by simpa using h0)⟩
          · push Not at h0; rw [h0, zero_add] at hnz
            exact ⟨1, Or.inr ⟨h10.1, h10.2, rfl⟩, by simpa [h10.1] using hhat_nz 1 hnz⟩
        · exact ⟨r, Or.inl rfl, hhat_nz ((r : ℝ) / (q : ℝ)) hnz⟩
      obtain ⟨a₁, ha₁, hθ1⟩ := hcenter q₁ hq₁ r₁ hr₁ hnz1
      obtain ⟨a₂, ha₂, hθ2⟩ := hcenter q₂ hq₂ r₂ hr₂ hnz2
      have hfrac_ne : (a₁ : ℝ) / (q₁ : ℝ) ≠ (a₂ : ℝ) / (q₂ : ℝ) := by
        intro heq
        have hcop1 := (Finset.mem_filter.mp hr₁).2
        have hcop2 := (Finset.mem_filter.mp hr₂).2
        have hr1_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
        have hr2_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
        rcases ha₁ with ha1 | ⟨hq1', hr1', ha1⟩ <;> rcases ha₂ with ha2 | ⟨hq2', hr2', ha2⟩
        · rw [ha1, ha2] at heq
          have h1 : r₁ * q₂ = r₂ * q₁ := by
            have : (r₁ : ℝ) * (q₂ : ℝ) = (r₂ : ℝ) * (q₁ : ℝ) :=
              (div_eq_div_iff hq1_pos.ne' hq2_pos.ne').mp heq
            exact_mod_cast this
          have hq1_dvd : q₁ ∣ q₂ := hcop1.symm.dvd_of_dvd_mul_left ⟨r₂, by linarith⟩
          have hq2_dvd : q₂ ∣ q₁ := hcop2.symm.dvd_of_dvd_mul_left ⟨r₁, by linarith⟩
          have hqeq : q₁ = q₂ := Nat.dvd_antisymm hq1_dvd hq2_dvd
          subst hqeq
          have hq1_ne : q₁ ≠ 0 := by have := (Finset.mem_Ico.mp hq₁).1; omega
          have hreq : r₁ = r₂ := mul_right_cancel₀ hq1_ne h1
          exact hne (Prod.ext rfl hreq)
        · rw [ha1, hq2', ha2] at heq
          have : (r₁ : ℝ) / (q₁ : ℝ) < 1 := (div_lt_one hq1_pos).mpr (by exact_mod_cast hr1_lt)
          rw [Nat.cast_one, div_one] at heq; linarith
        · rw [ha1, hq1', ha2] at heq
          have : (r₂ : ℝ) / (q₂ : ℝ) < 1 := (div_lt_one hq2_pos).mpr (by exact_mod_cast hr2_lt)
          rw [Nat.cast_one, div_one] at heq; linarith
        · subst hq1' hr1' hq2' hr2'; exact hne rfl
      have hlb := hdist_gt a₁ q₁ a₂ q₂ (Finset.mem_Ico.mp hq₁).1 (Finset.mem_Ico.mp hq₁).2
        (Finset.mem_Ico.mp hq₂).1 (Finset.mem_Ico.mp hq₂).2 hfrac_ne
      have htri : |(a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ)| ≤
          |θ - (a₁ : ℝ) / (q₁ : ℝ)| + |θ - (a₂ : ℝ) / (q₂ : ℝ)| := by
        have hsub := abs_sub_le ((a₁ : ℝ) / (q₁ : ℝ)) θ ((a₂ : ℝ) / (q₂ : ℝ))
        rwa [abs_sub_comm ((a₁ : ℝ) / (q₁ : ℝ)) θ] at hsub
      have h2k : K₀ / N + K₀ / N = 2 * K₀ / N := by ring
      linarith
    -- At most one pair (q, r) has f q r ≠ 0
    by_cases hex : ∃ q ∈ Finset.Ico 1 Q₀,
        ∃ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q), f q r ≠ 0
    · obtain ⟨q₀, hq₀, r₀, hr₀, hnz₀⟩ := hex
      have hsum_eq : s = f q₀ r₀ := by
        dsimp only [s]
        rw [Finset.sum_eq_single q₀]
        · rw [Finset.sum_eq_single r₀]
          · intro r hr hne
            exact hpair q₀ hq₀ r₀ hr₀ q₀ hq₀ r hr (fun h ↦ hne (Prod.mk.inj h).2.symm) hnz₀
          · intro h; exact (h hr₀).elim
        · intro q hq hne
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          exact hpair q₀ hq₀ r₀ hr₀ q hq r hr (fun h ↦ hne (Prod.mk.inj h).1.symm) hnz₀
        · intro h; exact (h hq₀).elim
      rw [hsum_eq]; exact hf_le1 q₀ r₀
    · push Not at hex
      have h0 : s = 0 := Finset.sum_eq_zero fun q hq ↦ Finset.sum_eq_zero fun r hr ↦ hex q hq r hr
      linarith
  have hfeq : 1 - fareySpike Q₀ N K₀ θ = ((1 - s : ℝ) : ℂ) := by
    change (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ)
    push_cast; rfl
  rw [hfeq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

/-! ### 3. Cauchy–Schwarz in `d` and Poisson Pair-Sum Expansion -/

/-- Cauchy–Schwarz over the Möbius variable `d ∈ [1, U]` on `gaussProdExpSumMain`. -/
theorem norm_gaussProdExpSumMain_sq_le_cauchy (v₀ : Fin 4 → ℤ) (cCurv R₁ R₂ X : ℝ)
    (U : ℕ) (θ : ℝ) :
    ‖gaussProdExpSumMain v₀ cCurv R₁ R₂ X U θ‖ ^ 2 ≤
      (U : ℝ) * ∑ d ∈ Finset.Icc 1 U, ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d θ‖ ^ 2 := by
  unfold gaussProdExpSumMain
  have h1 : ‖∑ d ∈ Finset.Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d θ‖ ≤
      ∑ d ∈ Finset.Icc 1 U, ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d θ‖ := by
    calc ‖∑ d ∈ Finset.Icc 1 U, _‖
        ≤ ∑ d ∈ Finset.Icc 1 U, ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) *
            gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d θ‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 U, ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d θ‖ := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          rw [norm_mul]
          have hμ : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          exact (mul_le_mul_of_nonneg_right hμ (norm_nonneg _)).trans (by rw [one_mul])
  have hcs : (∑ d ∈ Finset.Icc 1 U, ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d θ‖) ^ 2 ≤
      ((Finset.Icc 1 U).card : ℝ) *
        ∑ d ∈ Finset.Icc 1 U, ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d θ‖ ^ 2 := by
    have hnn : 0 ≤ ∑ d ∈ Finset.Icc 1 U, ∑ d' ∈ Finset.Icc 1 U,
        (‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d θ‖ -
          ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d' θ‖) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ d ∈ Finset.Icc 1 U, ∑ d' ∈ Finset.Icc 1 U,
        (‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d θ‖ -
          ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d' θ‖) ^ 2 =
        2 * (((Finset.Icc 1 U).card : ℝ) *
          ∑ d ∈ Finset.Icc 1 U, ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d θ‖ ^ 2 -
          (∑ d ∈ Finset.Icc 1 U, ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d θ‖) ^ 2) := by
      set g : ℕ → ℝ := fun d ↦ ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d θ‖
      change ∑ d ∈ Finset.Icc 1 U, ∑ d' ∈ Finset.Icc 1 U, (g d - g d') ^ 2 =
        2 * (((Finset.Icc 1 U).card : ℝ) * ∑ d ∈ Finset.Icc 1 U, g d ^ 2 -
          (∑ d ∈ Finset.Icc 1 U, g d) ^ 2)
      have hsub : ∀ d d' : ℕ, (g d - g d') ^ 2 = g d ^ 2 - 2 * g d * g d' + g d' ^ 2 :=
        fun _ _ ↦ by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have hcard : ((Finset.Icc 1 U).card : ℝ) = (U : ℝ) := by
    have : (Finset.Icc 1 U).card = U := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact_mod_cast this
  rw [hcard] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs

/-- Local helper: `apollonianMonoid` preserves `descartesForm v = 0`. -/
private lemma apollonianMonoid_preserves_descartesForm' {g : Matrix (Fin 4) (Fin 4) ℤ}
    (hg : g ∈ apollonianMonoid) {v : Fin 4 → ℤ} (hdesc : descartesForm v = 0) :
    descartesForm (g *ᵥ v) = 0 := by
  induction hg using Submonoid.closure_induction generalizing v with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl <;>
      (unfold descartesForm at hdesc ⊢; simp [S1, S2, S3, S4, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four]; linarith)
  | one => simpa using hdesc
  | mul x y _ _ ihx ihy =>
    rw [← Matrix.mulVec_mulVec]
    exact ihx (ihy hdesc)

/-- Summability of `‖gaussQuadIntegral A B C X β (n / s) (m / s)‖` over `ℤ × ℤ` for positive-
definite `(A, B, C)` with `A * C - B^2 = a^2`, `a ≠ 0`, `X > 0`, `s > 0`. -/
private lemma summable_norm_gaussQuadIntegral_prod {A B C a X β s : ℝ}
    (hX : 0 < X) (hA : 0 < A) (hC : 0 < C) (hdisc : A * C - B ^ 2 = a ^ 2) (ha : a ≠ 0)
    (hs : 0 < s) :
    Summable (fun nm : ℤ × ℤ ↦
      ‖gaussQuadIntegral A B C X β ((nm.1 : ℝ) / s) ((nm.2 : ℝ) / s)‖) := by
  let α : ℝ := Real.pi * (a ^ 4 / (A + C) ^ 4) *
    (X ^ 2 / ((1 + 4 * β ^ 2 * (A + C) ^ 2 * X ^ 4) * s ^ 2))
  have hα : 0 < α := by
    have ha4 : 0 < a ^ 4 := by positivity
    have hAC : 0 < A + C := by linarith
    positivity
  have h1d : Summable (fun n : ℤ ↦ Real.exp (-α * (n : ℝ) ^ 2)) :=
    summable_exp_neg_sq hα
  have h2d : Summable (fun nm : ℤ × ℤ ↦
      (1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * a ^ 2)) *
        (Real.exp (-α * (nm.1 : ℝ) ^ 2) * Real.exp (-α * (nm.2 : ℝ) ^ 2))) :=
    (h1d.mul_of_nonneg h1d (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun nm ↦ ?_) h2d
  refine (norm_gaussQuadIntegral_le hX hA hC hdisc _ _).trans_eq ?_
  rw [← Real.exp_add]
  congr 2; dsimp only [α]; field_simp; ring

/-- **Bilinear Poisson Pair-Sum Expansion**: for fixed `d ≥ 1`, `q ≥ 1`, `β ∈ ℝ`, and positive-cone
Descartes quadruple `v₀`, summing `‖gaussProdExpSumSlice ... (r/q + β)‖^2` over `r < q, (r,q) = 1`
gives the 4-fold Gaussian-weighted `pairExpSum q q₀` bound over active pairs `(p, p')`. -/
theorem sum_coprime_norm_gaussProdExpSumSlice_sq_le
    {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (hsum : 0 < v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3)
    {cCurv R₁ R₂ X : ℝ} (hcCurv : 0 < cCurv) (hX : 0 < X)
    {d q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (β : ℝ) :
    let qtilde := Nat.gcd (d ^ 2) q
    let q₀ := q / qtilde
    let u₀ := d ^ 2 / qtilde
    let Eact := (spinProdEnsemble R₁ R₂).filter (fun p ↦ 0 < gaussProdWeight v₀ cCurv R₁ R₂ p)
    ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
      (1 / (d : ℝ) ^ 4) *
        ∑ p ∈ Eact, ∑ p' ∈ Eact,
          let v := spinProdMat R₁ R₂ p *ᵥ v₀
          let v' := spinProdMat R₁ R₂ p' *ᵥ v₀
          ∑' nm : ℤ × ℤ, ∑' nm' : ℤ × ℤ,
            ‖gaussQuadIntegral (parabolicA v : ℝ) (parabolicB v : ℝ) (parabolicC v : ℝ) X β
              ((nm.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((nm.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ *
            ‖gaussQuadIntegral (parabolicA v' : ℝ) (parabolicB v' : ℝ) (parabolicC v' : ℝ) X β
              ((nm'.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((nm'.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ *
            ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
              (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
              nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖ := by
  intro qtilde q₀ u₀ Eact
  have hT_pos : 0 < Real.exp (R₁ + R₂) := Real.exp_pos _
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hqtilde_pos : 1 ≤ qtilde := Nat.pos_of_ne_zero (by
    intro h0; have := (Nat.gcd_eq_zero_iff.mp h0).2; omega)
  have hq₀_pos : 1 ≤ q₀ :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right (d ^ 2) q)) hqtilde_pos
  have hq₀_posR : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pos
  have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  set Rcop := (Finset.range q).filter (fun r ↦ Nat.Coprime r q)
  -- Helper: active elements have positive A, C, a and summable J
  have hact_props : ∀ p ∈ Eact,
      let v := spinProdMat R₁ R₂ p *ᵥ v₀
      0 < parabolicA v ∧ 0 < parabolicC v ∧
      parabolicA v * parabolicC v - parabolicB v ^ 2 = v 0 ^ 2 ∧
      0 < v 0 ∧ gaussProdWeight v₀ cCurv R₁ R₂ p ≤ 1 := by
    intro p hp v
    have hw_pos : 0 < gaussProdWeight v₀ cCurv R₁ R₂ p := (Finset.mem_filter.mp hp).2
    have ha_lb := sectorRamp_pos_imp hcCurv hT_pos hw_pos
    have ha_pos : 0 < v 0 := by
      have : (0 : ℝ) < (v 0 : ℝ) := by
        linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hcCurv) hT_pos]
      exact_mod_cast this
    have hmon := spinProdMat_mem_apollonianMonoid R₁ R₂ p
    have hv_desc : descartesForm v = 0 := apollonianMonoid_preserves_descartesForm' hmon hdesc
    have hv_sum : 0 < v 0 + v 1 + v 2 + v 3 :=
      apollonianMonoid_preserves_sum_pos hmon hdesc hsum
    obtain ⟨hA, hC⟩ := parabolicAC_pos_of_pos_cone hv_desc hv_sum ha_pos
    exact ⟨hA, hC, parabolicQuad_disc hv_desc, ha_pos, sectorRamp_le_one _ _ _⟩
  -- Rewrite LHS as real part of complex sum over p, p' ∈ Eact
  have hlhs_eq : ∑ r ∈ Rcop,
        ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 =
      (∑ p ∈ Eact, ∑ p' ∈ Eact,
        (((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
          ((gaussProdWeight v₀ cCurv R₁ R₂ p' : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) *
            (((spinProdMat R₁ R₂ p *ᵥ v₀) 0 - (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 : ℤ) : ℂ))) *
        ∑ r ∈ Rcop,
          gaussQuadSum (parabolicA (spinProdMat R₁ R₂ p *ᵥ v₀))
            (parabolicB (spinProdMat R₁ R₂ p *ᵥ v₀))
            (parabolicC (spinProdMat R₁ R₂ p *ᵥ v₀)) X d ((r : ℝ) / (q : ℝ) + β) *
          starRingEnd ℂ (gaussQuadSum (parabolicA (spinProdMat R₁ R₂ p' *ᵥ v₀))
            (parabolicB (spinProdMat R₁ R₂ p' *ᵥ v₀))
            (parabolicC (spinProdMat R₁ R₂ p' *ᵥ v₀)) X d ((r : ℝ) / (q : ℝ) + β)) *
          addCharMod q ((r : ℤ) * ((spinProdMat R₁ R₂ p' *ᵥ v₀) 0 -
            (spinProdMat R₁ R₂ p *ᵥ v₀) 0))).re := by
    have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := fun z ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp_rw [hnorm_sq]
    rw [← Complex.re_sum]
    congr 1
    -- Restrict slice sum to Eact
    have hslice_eq : ∀ r : ℕ,
        gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d ((r : ℝ) / (q : ℝ) + β) =
        ∑ p ∈ Eact, ((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (((r : ℝ) / (q : ℝ) + β : ℝ) : ℂ) *
            (((spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℂ)) *
          gaussQuadSum (parabolicA (spinProdMat R₁ R₂ p *ᵥ v₀))
            (parabolicB (spinProdMat R₁ R₂ p *ᵥ v₀))
            (parabolicC (spinProdMat R₁ R₂ p *ᵥ v₀)) X d ((r : ℝ) / (q : ℝ) + β) := by
      intro r
      unfold gaussProdExpSumSlice
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
      have hle : gaussProdWeight v₀ cCurv R₁ R₂ p ≤ 0 := by
        simpa [Eact, hp] using hnot
      have h0 : gaussProdWeight v₀ cCurv R₁ R₂ p = 0 :=
        le_antisymm hle (sectorRamp_nonneg _ _ _)
      simp [h0]
    simp_rw [hslice_eq, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p' _ ↦ ?_
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    set a := (spinProdMat R₁ R₂ p *ᵥ v₀) 0
    set a' := (spinProdMat R₁ R₂ p' *ᵥ v₀) 0
    have hconj_exp : starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I *
          (((r : ℝ) / (q : ℝ) + β : ℝ) : ℂ) * (a' : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (((r : ℝ) / (q : ℝ) + β : ℝ) : ℂ) * (a' : ℂ)) := by
      rw [← Complex.exp_conj]; congr 1
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
      ring
    have hexp_prod : Complex.exp (-2 * Real.pi * Complex.I *
            (((r : ℝ) / (q : ℝ) + β : ℝ) : ℂ) * (a : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (((r : ℝ) / (q : ℝ) + β : ℝ) : ℂ) * (a' : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (((a - a' : ℤ) : ℂ))) *
          addCharMod q ((r : ℤ) * (a' - a)) := by
      unfold addCharMod
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    simp only [map_mul, Complex.conj_ofReal, hconj_exp]
    linear_combination
      ((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
      ((gaussProdWeight v₀ cCurv R₁ R₂ p' : ℝ) : ℂ) *
      gaussQuadSum (parabolicA (spinProdMat R₁ R₂ p *ᵥ v₀))
        (parabolicB (spinProdMat R₁ R₂ p *ᵥ v₀))
        (parabolicC (spinProdMat R₁ R₂ p *ᵥ v₀)) X d ((r : ℝ) / (q : ℝ) + β) *
      starRingEnd ℂ (gaussQuadSum (parabolicA (spinProdMat R₁ R₂ p' *ᵥ v₀))
        (parabolicB (spinProdMat R₁ R₂ p' *ᵥ v₀))
        (parabolicC (spinProdMat R₁ R₂ p' *ᵥ v₀)) X d ((r : ℝ) / (q : ℝ) + β)) * hexp_prod
  rw [hlhs_eq, Finset.mul_sum]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_))
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p' hp' ↦ ?_)
  set v := spinProdMat R₁ R₂ p *ᵥ v₀
  set v' := spinProdMat R₁ R₂ p' *ᵥ v₀
  obtain ⟨hA, hC, hdisc, ha_pos, hw_le⟩ := hact_props p hp
  obtain ⟨hA', hC', hdisc', ha'_pos, hw'_le⟩ := hact_props p' hp'
  -- Prefactor has norm ≤ 1
  have hpref : ‖((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
      ((gaussProdWeight v₀ cCurv R₁ R₂ p' : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (((v 0 - v' 0 : ℤ) : ℂ)))‖ ≤ 1 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Finset.mem_filter.mp hp).2.le,
      Real.norm_of_nonneg (Finset.mem_filter.mp hp').2.le]
    have harg : -2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (((v 0 - v' 0 : ℤ) : ℂ)) =
        (((-2 * Real.pi * β * ((v 0 - v' 0 : ℤ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hp_nn : 0 ≤ gaussProdWeight v₀ cCurv R₁ R₂ p := (Finset.mem_filter.mp hp).2.le
    have hp'_nn : 0 ≤ gaussProdWeight v₀ cCurv R₁ R₂ p' := (Finset.mem_filter.mp hp').2.le
    nlinarith
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right hpref (norm_nonneg _)).trans ?_
  rw [one_mul]
  -- Apply Poisson summation to both gaussQuadSum factors and interchange with finite r-sum
  let J : ℤ × ℤ → ℂ := fun nm ↦
    gaussQuadIntegral (parabolicA v : ℝ) (parabolicB v : ℝ) (parabolicC v : ℝ) X β
      ((nm.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((nm.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))
  let J' : ℤ × ℤ → ℂ := fun nm' ↦
    gaussQuadIntegral (parabolicA v' : ℝ) (parabolicB v' : ℝ) (parabolicC v' : ℝ) X β
      ((nm'.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((nm'.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))
  have hdiscR : (parabolicA v : ℝ) * (parabolicC v : ℝ) - (parabolicB v : ℝ) ^ 2 =
      (v 0 : ℝ) ^ 2 := by exact_mod_cast hdisc
  have hdiscR' : (parabolicA v' : ℝ) * (parabolicC v' : ℝ) - (parabolicB v' : ℝ) ^ 2 =
      (v' 0 : ℝ) ^ 2 := by exact_mod_cast hdisc'
  have hsumJ : Summable (fun nm : ℤ × ℤ ↦ ‖J nm‖) :=
    summable_norm_gaussQuadIntegral_prod hX (by exact_mod_cast hA) (by exact_mod_cast hC)
      hdiscR (by exact_mod_cast ha_pos.ne') (mul_pos hd_pos hq₀_posR)
  have hsumJ' : Summable (fun nm' : ℤ × ℤ ↦ ‖J' nm'‖) :=
    summable_norm_gaussQuadIntegral_prod hX (by exact_mod_cast hA') (by exact_mod_cast hC')
      hdiscR' (by exact_mod_cast ha'_pos.ne') (mul_pos hd_pos hq₀_posR)
  have hpois : ∀ r : ℕ,
      gaussQuadSum (parabolicA v) (parabolicB v) (parabolicC v) X d ((r : ℝ) / (q : ℝ) + β) =
      (1 / (d : ℂ) ^ 2) * ∑' nm : ℤ × ℤ,
        J nm * expSumQuad (parabolicA v) (parabolicB v) (parabolicC v) q₀ ((r : ℤ) * (u₀ : ℤ))
          nm.1 nm.2 := by
    intro r
    rw [← Int.cast_natCast r, gaussQuadSum_poisson _ _ _ hX hd hq (r : ℤ) β]
    congr 1
    have hsb : Summable (fun nm : ℤ × ℤ ↦
        J nm * expSumQuad (parabolicA v) (parabolicB v) (parabolicC v) q₀ ((r : ℤ) * (u₀ : ℤ))
          nm.1 nm.2) :=
      Summable.of_norm_bounded (g := fun nm ↦ ‖J nm‖) hsumJ fun nm ↦ by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left
          (norm_expSumQuad_le_one (parabolicA v) (parabolicB v) (parabolicC v) hq₀_pos _ _ _)
          (norm_nonneg _)).trans (by rw [mul_one])
    exact (hsb.tsum_prod).symm
  have hpois' : ∀ r : ℕ,
      starRingEnd ℂ (gaussQuadSum (parabolicA v') (parabolicB v') (parabolicC v') X d
        ((r : ℝ) / (q : ℝ) + β)) =
      (1 / (d : ℂ) ^ 2) * ∑' nm' : ℤ × ℤ,
        starRingEnd ℂ (J' nm') *
          starRingEnd ℂ (expSumQuad (parabolicA v') (parabolicB v') (parabolicC v') q₀
            ((r : ℤ) * (u₀ : ℤ)) nm'.1 nm'.2) := by
    intro r
    rw [← Int.cast_natCast r, gaussQuadSum_poisson _ _ _ hX hd hq (r : ℤ) β]
    have hsb : Summable (fun nm' : ℤ × ℤ ↦
        J' nm' * expSumQuad (parabolicA v') (parabolicB v') (parabolicC v') q₀
          ((r : ℤ) * (u₀ : ℤ)) nm'.1 nm'.2) :=
      Summable.of_norm_bounded (g := fun nm' ↦ ‖J' nm'‖) hsumJ' fun nm' ↦ by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left
          (norm_expSumQuad_le_one (parabolicA v') (parabolicB v') (parabolicC v') hq₀_pos _ _ _)
          (norm_nonneg _)).trans (by rw [mul_one])
    rw [← hsb.tsum_prod, map_mul, map_div₀, map_one, map_pow, map_natCast,
      Complex.conj_tsum]
    congr 2; ext nm'; rw [map_mul]
  -- Rewrite the r-sum as (1 / d^4) * ∑' nm, ∑' nm', J nm * conj(J' nm') * pairExpSum ...
  have hrsum_eq : ∑ r ∈ Rcop,
        gaussQuadSum (parabolicA v) (parabolicB v) (parabolicC v) X d ((r : ℝ) / (q : ℝ) + β) *
        starRingEnd ℂ (gaussQuadSum (parabolicA v') (parabolicB v') (parabolicC v') X d
          ((r : ℝ) / (q : ℝ) + β)) *
        addCharMod q ((r : ℤ) * (v' 0 - v 0)) =
      (1 / (d : ℂ) ^ 4) *
        ∑' nm : ℤ × ℤ, ∑' nm' : ℤ × ℤ,
          J nm * starRingEnd ℂ (J' nm') *
            pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
              (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
              nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ) := by
    simp_rw [hpois, hpois']
    have hfactor : ∀ r : ℕ,
        ((1 / (d : ℂ) ^ 2) * ∑' nm : ℤ × ℤ,
          J nm * expSumQuad (parabolicA v) (parabolicB v) (parabolicC v) q₀ ((r : ℤ) * (u₀ : ℤ))
            nm.1 nm.2) *
        ((1 / (d : ℂ) ^ 2) * ∑' nm' : ℤ × ℤ,
          starRingEnd ℂ (J' nm') *
            starRingEnd ℂ (expSumQuad (parabolicA v') (parabolicB v') (parabolicC v') q₀
              ((r : ℤ) * (u₀ : ℤ)) nm'.1 nm'.2)) *
        addCharMod q ((r : ℤ) * (v' 0 - v 0)) =
        (1 / (d : ℂ) ^ 4) *
          ∑' nm : ℤ × ℤ, ∑' nm' : ℤ × ℤ,
            J nm * starRingEnd ℂ (J' nm') *
              (expSumQuad (parabolicA v) (parabolicB v) (parabolicC v) q₀ ((r : ℤ) * (u₀ : ℤ))
                nm.1 nm.2 *
              starRingEnd ℂ (expSumQuad (parabolicA v') (parabolicB v') (parabolicC v') q₀
                ((r : ℤ) * (u₀ : ℤ)) nm'.1 nm'.2) *
              addCharMod q ((r : ℤ) * (v' 0 - v 0))) := by
      intro r
      rw [show ∀ a b e : ℂ, (1 / (d : ℂ) ^ 2 * a) * (1 / (d : ℂ) ^ 2 * b) * e =
        (1 / (d : ℂ) ^ 4) * ((a * b) * e) by intros; ring]
      congr 1
      rw [← tsum_mul_right, ← tsum_mul_right]
      congr 1; ext nm
      rw [← tsum_mul_left, ← tsum_mul_right]
      congr 1; ext nm'; ring
    simp_rw [hfactor, ← Finset.mul_sum]
    congr 1
    -- Interchange finite sum over r ∈ Rcop with double tsum over nm, nm'
    have hsb_outer : ∀ r ∈ Rcop, Summable (fun nm : ℤ × ℤ ↦ ∑' nm' : ℤ × ℤ,
        J nm * starRingEnd ℂ (J' nm') *
          (expSumQuad (parabolicA v) (parabolicB v) (parabolicC v) q₀ ((r : ℤ) * (u₀ : ℤ))
            nm.1 nm.2 *
          starRingEnd ℂ (expSumQuad (parabolicA v') (parabolicB v') (parabolicC v') q₀
            ((r : ℤ) * (u₀ : ℤ)) nm'.1 nm'.2) *
          addCharMod q ((r : ℤ) * (v' 0 - v 0)))) := by
      intro r _
      have hsb_in : ∀ nm : ℤ × ℤ, Summable (fun nm' : ℤ × ℤ ↦
          J nm * starRingEnd ℂ (J' nm') *
            (expSumQuad (parabolicA v) (parabolicB v) (parabolicC v) q₀ ((r : ℤ) * (u₀ : ℤ))
              nm.1 nm.2 *
            starRingEnd ℂ (expSumQuad (parabolicA v') (parabolicB v') (parabolicC v') q₀
              ((r : ℤ) * (u₀ : ℤ)) nm'.1 nm'.2) *
            addCharMod q ((r : ℤ) * (v' 0 - v 0)))) := fun nm ↦
        Summable.of_norm_bounded (g := fun nm' ↦ ‖J nm‖ * ‖J' nm'‖) (hsumJ'.mul_left _) fun nm' ↦ by
          rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
          have h1 := norm_expSumQuad_le_one (parabolicA v) (parabolicB v) (parabolicC v) hq₀_pos
            ((r : ℤ) * (u₀ : ℤ)) nm.1 nm.2
          have h2 := norm_expSumQuad_le_one (parabolicA v') (parabolicB v') (parabolicC v') hq₀_pos
            ((r : ℤ) * (u₀ : ℤ)) nm'.1 nm'.2
          have h3 : ‖addCharMod q ((r : ℤ) * (v' 0 - v 0))‖ = 1 := by
            unfold addCharMod
            have harg : 2 * (Real.pi : ℂ) * Complex.I * (((r : ℤ) * (v' 0 - v 0) : ℤ) : ℂ) /
                (q : ℂ) = (((2 * Real.pi * (((r : ℤ) * (v' 0 - v 0) : ℤ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) *
                Complex.I := by push_cast; ring
            rw [harg, Complex.norm_exp_ofReal_mul_I]
          rw [h3, mul_one]
          have h12 : ‖expSumQuad (parabolicA v) (parabolicB v) (parabolicC v) q₀
                ((r : ℤ) * (u₀ : ℤ)) nm.1 nm.2‖ *
              ‖expSumQuad (parabolicA v') (parabolicB v') (parabolicC v') q₀
                ((r : ℤ) * (u₀ : ℤ)) nm'.1 nm'.2‖ ≤ 1 := by
            nlinarith [norm_nonneg (expSumQuad (parabolicA v) (parabolicB v) (parabolicC v) q₀
              ((r : ℤ) * (u₀ : ℤ)) nm.1 nm.2)]
          exact (mul_le_mul_of_nonneg_left h12 (by positivity)).trans (by rw [mul_one])
      refine Summable.of_norm_bounded (g := fun nm ↦ ‖J nm‖ * ∑' nm' : ℤ × ℤ, ‖J' nm'‖)
        (hsumJ.mul_right _) fun nm ↦ ?_
      refine (norm_tsum_le_tsum_norm (hsb_in nm).norm).trans ?_
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun nm' ↦ ?_) (hsb_in nm).norm (hsumJ'.mul_left _)
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
      have h1 := norm_expSumQuad_le_one (parabolicA v) (parabolicB v) (parabolicC v) hq₀_pos
        ((r : ℤ) * (u₀ : ℤ)) nm.1 nm.2
      have h2 := norm_expSumQuad_le_one (parabolicA v') (parabolicB v') (parabolicC v') hq₀_pos
        ((r : ℤ) * (u₀ : ℤ)) nm'.1 nm'.2
      have h3 : ‖addCharMod q ((r : ℤ) * (v' 0 - v 0))‖ = 1 := by
        unfold addCharMod
        have harg : 2 * (Real.pi : ℂ) * Complex.I * (((r : ℤ) * (v' 0 - v 0) : ℤ) : ℂ) /
            (q : ℂ) = (((2 * Real.pi * (((r : ℤ) * (v' 0 - v 0) : ℤ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) *
            Complex.I := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [h3, mul_one]
      have h12 : ‖expSumQuad (parabolicA v) (parabolicB v) (parabolicC v) q₀
            ((r : ℤ) * (u₀ : ℤ)) nm.1 nm.2‖ *
          ‖expSumQuad (parabolicA v') (parabolicB v') (parabolicC v') q₀
            ((r : ℤ) * (u₀ : ℤ)) nm'.1 nm'.2‖ ≤ 1 := by
        nlinarith [norm_nonneg (expSumQuad (parabolicA v) (parabolicB v) (parabolicC v) q₀
          ((r : ℤ) * (u₀ : ℤ)) nm.1 nm.2)]
      exact (mul_le_mul_of_nonneg_left h12 (by positivity)).trans (by rw [mul_one])
    rw [← Summable.tsum_finsetSum hsb_outer]
    congr 1; ext nm
    have hsb_in : ∀ r ∈ Rcop, Summable (fun nm' : ℤ × ℤ ↦
        J nm * starRingEnd ℂ (J' nm') *
          (expSumQuad (parabolicA v) (parabolicB v) (parabolicC v) q₀ ((r : ℤ) * (u₀ : ℤ))
            nm.1 nm.2 *
          starRingEnd ℂ (expSumQuad (parabolicA v') (parabolicB v') (parabolicC v') q₀
            ((r : ℤ) * (u₀ : ℤ)) nm'.1 nm'.2) *
          addCharMod q ((r : ℤ) * (v' 0 - v 0)))) := fun r _ ↦
      Summable.of_norm_bounded (g := fun nm' ↦ ‖J nm‖ * ‖J' nm'‖) (hsumJ'.mul_left _) fun nm' ↦ by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
        have h1 := norm_expSumQuad_le_one (parabolicA v) (parabolicB v) (parabolicC v) hq₀_pos
          ((r : ℤ) * (u₀ : ℤ)) nm.1 nm.2
        have h2 := norm_expSumQuad_le_one (parabolicA v') (parabolicB v') (parabolicC v') hq₀_pos
          ((r : ℤ) * (u₀ : ℤ)) nm'.1 nm'.2
        have h3 : ‖addCharMod q ((r : ℤ) * (v' 0 - v 0))‖ = 1 := by
          unfold addCharMod
          have harg : 2 * (Real.pi : ℂ) * Complex.I * (((r : ℤ) * (v' 0 - v 0) : ℤ) : ℂ) /
              (q : ℂ) = (((2 * Real.pi * (((r : ℤ) * (v' 0 - v 0) : ℤ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) *
              Complex.I := by push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        rw [h3, mul_one]
        have h12 : ‖expSumQuad (parabolicA v) (parabolicB v) (parabolicC v) q₀
              ((r : ℤ) * (u₀ : ℤ)) nm.1 nm.2‖ *
            ‖expSumQuad (parabolicA v') (parabolicB v') (parabolicC v') q₀
              ((r : ℤ) * (u₀ : ℤ)) nm'.1 nm'.2‖ ≤ 1 := by
          nlinarith [norm_nonneg (expSumQuad (parabolicA v) (parabolicB v) (parabolicC v) q₀
            ((r : ℤ) * (u₀ : ℤ)) nm.1 nm.2)]
        exact (mul_le_mul_of_nonneg_left h12 (by positivity)).trans (by rw [mul_one])
    rw [← Summable.tsum_finsetSum hsb_in]
    congr 1; ext nm'
    rw [← Finset.mul_sum]; rfl
  rw [hrsum_eq, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hpair_le : ∀ nm nm' : ℤ × ℤ,
      ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
        (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
        nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖ ≤ (q : ℝ) := fun nm nm' ↦ by
    unfold pairExpSum
    calc ‖∑ r ∈ Rcop, _‖
        ≤ ∑ r ∈ Rcop, ‖expSumQuad (parabolicA v) (parabolicB v) (parabolicC v) q₀
            ((r : ℤ) * (u₀ : ℤ)) nm.1 nm.2 *
          starRingEnd ℂ (expSumQuad (parabolicA v') (parabolicB v') (parabolicC v') q₀
            ((r : ℤ) * (u₀ : ℤ)) nm'.1 nm'.2) *
          addCharMod q ((r : ℤ) * (v' 0 - v 0))‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Rcop, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ by
          rw [norm_mul, norm_mul, Complex.norm_conj]
          have h1 := norm_expSumQuad_le_one (parabolicA v) (parabolicB v) (parabolicC v) hq₀_pos
            ((r : ℤ) * (u₀ : ℤ)) nm.1 nm.2
          have h2 := norm_expSumQuad_le_one (parabolicA v') (parabolicB v') (parabolicC v') hq₀_pos
            ((r : ℤ) * (u₀ : ℤ)) nm'.1 nm'.2
          have h3 : ‖addCharMod q ((r : ℤ) * (v' 0 - v 0))‖ = 1 := by
            unfold addCharMod
            have harg : 2 * (Real.pi : ℂ) * Complex.I * (((r : ℤ) * (v' 0 - v 0) : ℤ) : ℂ) /
                (q : ℂ) = (((2 * Real.pi * (((r : ℤ) * (v' 0 - v 0) : ℤ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) *
                Complex.I := by push_cast; ring
            rw [harg, Complex.norm_exp_ofReal_mul_I]
          rw [h3, mul_one]
          nlinarith [norm_nonneg (expSumQuad (parabolicA v) (parabolicB v) (parabolicC v) q₀
            ((r : ℤ) * (u₀ : ℤ)) nm.1 nm.2)]
      _ = (Rcop.card : ℝ) := by simp
      _ ≤ (q : ℝ) := by
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hsb_in_n : ∀ nm : ℤ × ℤ, Summable (fun nm' : ℤ × ℤ ↦
      ‖J nm‖ * ‖J' nm'‖ *
        ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
          (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
          nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖) := fun nm ↦
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun nm' ↦
      mul_le_mul_of_nonneg_left (hpair_le nm nm') (by positivity))
      ((hsumJ'.mul_left ‖J nm‖).mul_right (q : ℝ))
  have hsb_out_n : Summable (fun nm : ℤ × ℤ ↦ ∑' nm' : ℤ × ℤ,
      ‖J nm‖ * ‖J' nm'‖ *
        ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
          (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
          nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) (fun nm ↦ by
      calc ∑' nm' : ℤ × ℤ, _ ≤ ∑' nm' : ℤ × ℤ, ‖J nm‖ * ‖J' nm'‖ * (q : ℝ) :=
            Summable.tsum_le_tsum (fun nm' ↦
              mul_le_mul_of_nonneg_left (hpair_le nm nm') (by positivity))
              (hsb_in_n nm) ((hsumJ'.mul_left ‖J nm‖).mul_right (q : ℝ))
        _ = ‖J nm‖ * ((∑' nm' : ℤ × ℤ, ‖J' nm'‖) * (q : ℝ)) := by
            rw [tsum_mul_right, tsum_mul_left, mul_assoc])
      (hsumJ.mul_right _)
  have hsb_out_c : Summable (fun nm : ℤ × ℤ ↦ ∑' nm' : ℤ × ℤ,
      J nm * starRingEnd ℂ (J' nm') *
        pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
          (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
          nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)) :=
    Summable.of_norm_bounded hsb_out_n fun nm ↦ by
      have hsb_c : Summable (fun nm' : ℤ × ℤ ↦
          J nm * starRingEnd ℂ (J' nm') *
            pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
              (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
              nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)) :=
        Summable.of_norm_bounded (hsb_in_n nm) fun nm' ↦ by
          rw [norm_mul, norm_mul, Complex.norm_conj]
      refine (norm_tsum_le_tsum_norm hsb_c.norm).trans_eq ?_
      congr 1; ext nm'; rw [norm_mul, norm_mul, Complex.norm_conj]
  refine (norm_tsum_le_tsum_norm hsb_out_c.norm).trans ?_
  refine Summable.tsum_le_tsum (fun nm ↦ ?_) hsb_out_c.norm hsb_out_n
  have hsb_c : Summable (fun nm' : ℤ × ℤ ↦
      J nm * starRingEnd ℂ (J' nm') *
        pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
          (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
          nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)) :=
    Summable.of_norm_bounded (hsb_in_n nm) fun nm' ↦ by
      rw [norm_mul, norm_mul, Complex.norm_conj]
  refine (norm_tsum_le_tsum_norm hsb_c.norm).trans_eq ?_
  congr 1; ext nm'; rw [norm_mul, norm_mul, Complex.norm_conj]

/-! ### 4. Section 8 Arc Integral Bound (`q ≤ X`, Uniform-in-`(n, m, n', m')`) -/

/-- Elementary 1D Gaussian lattice sum bound: `∑' n : ℤ, exp (-π * c * n^2) ≤ 1 + 1 / √c`
for all `c > 0`. -/
private lemma tsum_exp_neg_pi_mul_sq_le {c : ℝ} (hc : 0 < c) :
    ∑' n : ℤ, Real.exp (-(Real.pi * c * (n : ℝ) ^ 2)) ≤ 1 + 1 / Real.sqrt c := by
  have hrew : (fun n : ℤ ↦ Real.exp (-(Real.pi * c * (n : ℝ) ^ 2))) =
      fun n : ℤ ↦ Real.exp (-(Real.pi * c) * (n : ℝ) ^ 2) := by
    ext n; congr 1; ring
  rw [hrew]
  refine (tsum_exp_neg_sq_le (mul_pos Real.pi_pos hc)).trans_eq ?_
  rw [show Real.pi / (Real.pi * c) = 1 / c by field_simp, Real.sqrt_div zero_le_one,
    Real.sqrt_one]

/-- Elementary Cauchy–Lorentz integral bound: for `a_min > 0`, `X > 0`, `L : ℝ`,
`∫ β in (-L)..L, 1 / (1 / X^4 + 4 * β^2 * a_min^2) ≤ 2 * X^2 / a_min`. -/
private lemma integral_inv_gaussDet_sq_le {X a_min L : ℝ}
    (hX : 0 < X) (ha : 0 < a_min) :
    ∫ β in (-L)..L, 1 / (1 / X ^ 4 + 4 * β ^ 2 * a_min ^ 2) ≤ 2 * X ^ 2 / a_min := by
  -- Use exact arctan antiderivative: d/dβ [ (X^2 / (2 a_min)) * arctan (2 a_min X^2 β) ]
  let F : ℝ → ℝ := fun β ↦ (X ^ 2 / (2 * a_min)) * Real.arctan (2 * a_min * X ^ 2 * β)
  have hderiv : ∀ β ∈ Set.uIcc (-L) L,
      HasDerivAt F (1 / (1 / X ^ 4 + 4 * β ^ 2 * a_min ^ 2)) β := by
    intro β _
    have h1 : HasDerivAt (fun t ↦ 2 * a_min * X ^ 2 * t) (2 * a_min * X ^ 2) β := by
      simpa using (hasDerivAt_id β).const_mul (2 * a_min * X ^ 2)
    have h2 := (Real.hasDerivAt_arctan (2 * a_min * X ^ 2 * β)).comp β h1
    have h3 := h2.const_mul (X ^ 2 / (2 * a_min))
    have hval : (X ^ 2 / (2 * a_min)) * ((1 + (2 * a_min * X ^ 2 * β) ^ 2)⁻¹ *
        (2 * a_min * X ^ 2)) = 1 / (1 / X ^ 4 + 4 * β ^ 2 * a_min ^ 2) := by
      have hden1 : 1 / X ^ 4 + 4 * β ^ 2 * a_min ^ 2 ≠ 0 := by positivity
      have hden2 : 1 + (2 * a_min * X ^ 2 * β) ^ 2 ≠ 0 := by positivity
      field_simp; ring
    simpa [F, hval] using h3
  have hcont : Continuous (fun β : ℝ ↦ 1 / (1 / X ^ 4 + 4 * β ^ 2 * a_min ^ 2)) :=
    continuous_const.div (by fun_prop) (fun β ↦ by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  dsimp only [F]
  rw [show 2 * a_min * X ^ 2 * (-L) = -(2 * a_min * X ^ 2 * L) by ring, Real.arctan_neg]
  have harc : Real.arctan (2 * a_min * X ^ 2 * L) ≤ Real.pi / 2 :=
    (Real.arctan_lt_pi_div_two _).le
  have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
  have hfac : 0 ≤ X ^ 2 / (2 * a_min) := by positivity
  calc (X ^ 2 / (2 * a_min)) * Real.arctan (2 * a_min * X ^ 2 * L) -
        (X ^ 2 / (2 * a_min)) * (-Real.arctan (2 * a_min * X ^ 2 * L))
      = (X ^ 2 / a_min) * Real.arctan (2 * a_min * X ^ 2 * L) := by ring
    _ ≤ (X ^ 2 / a_min) * 2 := mul_le_mul_of_nonneg_left (harc.trans hpi) (by positivity)
    _ = 2 * X ^ 2 / a_min := by ring

/-- Per-quadruple 2D Gaussian lattice sum bound on `|β| ≤ 1 / (q * (N / X))` for `q ≤ X`. -/
private lemma tsum_norm_gaussQuadIntegral_sector_le
    {v : Fin 4 → ℤ} (hv_desc : descartesForm v = 0) (hv_sum : 0 < v 0 + v 1 + v 2 + v 3)
    {cCurv T X N C_v : ℝ} (hcCurv : 0 < cCurv) (hT_pos : 0 < T) (hX : 1 ≤ X) (hN : 0 < N)
    (hC_v_pos : 0 < C_v) (hTX : T * X ^ 2 = N)
    (ha_lb : (1 / 2 : ℝ) * cCurv * T < (v 0 : ℝ))
    (hcurv_ub : ∀ j : Fin 4, |(v j : ℝ)| ≤ C_v * T)
    {d q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hqX : (q : ℝ) ≤ X)
    {β : ℝ} (hβ_le : |β| ≤ 1 / ((q : ℝ) * (N / X))) :
    let q₀ := q / Nat.gcd (d ^ 2) q
    let a_min : ℝ := (1 / 2 : ℝ) * cCurv * T
    let C_J : ℝ := 1 + (8 * C_v / cCurv) ^ 2 * (1 + 8 * C_v)
    ∑' nm : ℤ × ℤ,
      ‖gaussQuadIntegral (parabolicA v : ℝ) (parabolicB v : ℝ) (parabolicC v : ℝ) X β
        ((nm.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((nm.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ ≤
    (1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * a_min ^ 2)) * (C_J * (d : ℝ)) ^ 2 := by
  intro q₀ a_min C_J
  have hX_pos : 0 < X := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hqtilde_pos : 1 ≤ Nat.gcd (d ^ 2) q := Nat.pos_of_ne_zero (by
    intro h0; have := (Nat.gcd_eq_zero_iff.mp h0).2; omega)
  have hq₀_pos : 1 ≤ q₀ :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right (d ^ 2) q)) hqtilde_pos
  have hq₀_posR : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pos
  have hq₀_le_q : (q₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.div_le_self q _
  have ha_min_pos : 0 < a_min := by positivity
  have ha_pos : 0 < v 0 := by exact_mod_cast (ha_min_pos.trans ha_lb)
  obtain ⟨hA, hC⟩ := parabolicAC_pos_of_pos_cone hv_desc hv_sum ha_pos
  have hdisc_v : (parabolicA v : ℝ) * (parabolicC v : ℝ) - (parabolicB v : ℝ) ^ 2 =
      (v 0 : ℝ) ^ 2 := by exact_mod_cast parabolicQuad_disc hv_desc
  have hAC_pos : 0 < (parabolicA v : ℝ) + (parabolicC v : ℝ) := by
    have h1 : (0 : ℝ) < (parabolicA v : ℝ) := by exact_mod_cast hA
    have h2 : (0 : ℝ) < (parabolicC v : ℝ) := by exact_mod_cast hC
    linarith
  have hAC_ub : (parabolicA v : ℝ) + (parabolicC v : ℝ) ≤ 4 * C_v * T := by
    have h0 := (abs_le.mp (hcurv_ub 0)).2
    have h1 := (abs_le.mp (hcurv_ub 1)).2
    have h2 := (abs_le.mp (hcurv_ub 2)).2
    have hAeq : (parabolicA v : ℝ) = (v 0 : ℝ) + (v 1 : ℝ) := by unfold parabolicA; push_cast; rfl
    have hCeq : (parabolicC v : ℝ) = (v 0 : ℝ) + (v 2 : ℝ) := by unfold parabolicC; push_cast; rfl
    rw [hAeq, hCeq]; linarith
  set c_g : ℝ := ((v 0 : ℝ) ^ 4 / ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 4) *
    (X ^ 2 / ((1 + 4 * β ^ 2 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 * X ^ 4) *
      ((d : ℝ) * (q₀ : ℝ)) ^ 2))
  have hc_g_pos : 0 < c_g := by
    have haR : 0 < (v 0 : ℝ) := by exact_mod_cast ha_pos
    positivity
  have h1d := tsum_exp_neg_pi_mul_sq_le hc_g_pos
  have hsb1 : Summable (fun n : ℤ ↦ Real.exp (-(Real.pi * c_g * (n : ℝ) ^ 2))) := by
    have := summable_exp_neg_sq (mul_pos Real.pi_pos hc_g_pos)
    convert this using 1; ext n; congr 1; ring
  have hmul_sb : Summable (fun nm : ℤ × ℤ ↦
      Real.exp (-(Real.pi * c_g * (nm.1 : ℝ) ^ 2)) *
        Real.exp (-(Real.pi * c_g * (nm.2 : ℝ) ^ 2))) :=
    hsb1.mul_of_nonneg hsb1 (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  have h2d_eq : ∑' nm : ℤ × ℤ,
        (1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * (v 0 : ℝ) ^ 2)) *
          (Real.exp (-(Real.pi * c_g * (nm.1 : ℝ) ^ 2)) *
          Real.exp (-(Real.pi * c_g * (nm.2 : ℝ) ^ 2))) =
      (1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * (v 0 : ℝ) ^ 2)) *
        (∑' n : ℤ, Real.exp (-(Real.pi * c_g * (n : ℝ) ^ 2))) ^ 2 := by
    rw [tsum_mul_left, hmul_sb.tsum_prod]
    simp_rw [tsum_mul_left, tsum_mul_right, sq]
  have hsbJ := summable_norm_gaussQuadIntegral_prod (β := β) hX_pos (by exact_mod_cast hA)
    (by exact_mod_cast hC) hdisc_v (by exact_mod_cast ha_pos.ne') (mul_pos hd_pos hq₀_posR)
  have hle1 : ∑' nm : ℤ × ℤ,
        ‖gaussQuadIntegral (parabolicA v : ℝ) (parabolicB v : ℝ) (parabolicC v : ℝ) X β
          ((nm.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((nm.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ ≤
      (1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * (v 0 : ℝ) ^ 2)) *
        (1 + 1 / Real.sqrt c_g) ^ 2 := by
    calc ∑' nm : ℤ × ℤ, _
        ≤ ∑' nm : ℤ × ℤ, (1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * (v 0 : ℝ) ^ 2)) *
            (Real.exp (-(Real.pi * c_g * (nm.1 : ℝ) ^ 2)) *
            Real.exp (-(Real.pi * c_g * (nm.2 : ℝ) ^ 2))) :=
          Summable.tsum_le_tsum (fun nm ↦ by
            refine (norm_gaussQuadIntegral_le hX_pos (by exact_mod_cast hA)
              (by exact_mod_cast hC) hdisc_v _ _).trans_eq ?_
            rw [← Real.exp_add]; congr 2; dsimp only [c_g]; field_simp; ring)
            hsbJ (hmul_sb.mul_left _)
      _ = (1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * (v 0 : ℝ) ^ 2)) *
            (∑' n : ℤ, Real.exp (-(Real.pi * c_g * (n : ℝ) ^ 2))) ^ 2 := h2d_eq
      _ ≤ (1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * (v 0 : ℝ) ^ 2)) *
            (1 + 1 / Real.sqrt c_g) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ (Real.exp_pos _).le) h1d 2) (by positivity)
  have hdet_le : 1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * (v 0 : ℝ) ^ 2) ≤
      1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * a_min ^ 2) := by
    have hsq_le : a_min ^ 2 ≤ (v 0 : ℝ) ^ 2 := pow_le_pow_left₀ ha_min_pos.le ha_lb.le 2
    have hmul : 4 * β ^ 2 * a_min ^ 2 ≤ 4 * β ^ 2 * (v 0 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_le (by positivity)
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by linarith))
  have hinv_cg : 1 + 1 / Real.sqrt c_g ≤ C_J * (d : ℝ) := by
    have hsqrt_cg : 1 / Real.sqrt c_g =
        (d : ℝ) * (q₀ : ℝ) * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 *
          Real.sqrt (1 + 4 * β ^ 2 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 * X ^ 4) /
          ((v 0 : ℝ) ^ 2 * X) := by
      have haR : 0 < (v 0 : ℝ) := by exact_mod_cast ha_pos
      have hsq1 : Real.sqrt c_g =
          ((v 0 : ℝ) ^ 2 * X) / (((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 *
            (Real.sqrt (1 + 4 * β ^ 2 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 *
              X ^ 4) * ((d : ℝ) * (q₀ : ℝ)))) := by
        dsimp only [c_g]
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
          Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
          show (v 0 : ℝ) ^ 4 = ((v 0 : ℝ) ^ 2) ^ 2 by ring,
          show ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 4 =
            (((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2) ^ 2 by ring,
          Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity),
          Real.sqrt_sq hX_pos.le, Real.sqrt_sq (by positivity)]
        have hden : Real.sqrt (1 + 4 * β ^ 2 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 *
            X ^ 4) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp
      rw [hsq1, one_div_div]; ring
    rw [hsqrt_cg]
    have hAC_div_a : ((parabolicA v : ℝ) + (parabolicC v : ℝ)) / (v 0 : ℝ) ≤
        8 * C_v / cCurv := by
      rw [div_le_iff₀ (by exact_mod_cast ha_pos)]
      have h1 : (8 * C_v / cCurv) * a_min = 4 * C_v * T := by
        dsimp only [a_min]; field_simp; ring
      have h2 : (8 * C_v / cCurv) * a_min ≤ (8 * C_v / cCurv) * (v 0 : ℝ) :=
        mul_le_mul_of_nonneg_left ha_lb.le (by positivity)
      linarith
    have hβN : |β| * N ≤ X / (q : ℝ) := by
      have h1 : |β| * ((q : ℝ) * (N / X)) ≤ 1 := by
        rwa [le_div_iff₀ (by positivity)] at hβ_le
      have h2 : |β| * N = (|β| * ((q : ℝ) * (N / X))) * (X / (q : ℝ)) := by field_simp
      rw [h2]
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (by rw [one_mul])
    have hβAC : 2 * |β| * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) * X ^ 2 ≤
        8 * C_v * (X / (q : ℝ)) := by
      calc 2 * |β| * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) * X ^ 2
          ≤ 2 * |β| * (4 * C_v * T) * X ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hAC_ub (by positivity)) (sq_nonneg X)
        _ = 8 * C_v * (|β| * (T * X ^ 2)) := by ring
        _ = 8 * C_v * (|β| * N) := by rw [hTX]
        _ ≤ 8 * C_v * (X / (q : ℝ)) := mul_le_mul_of_nonneg_left hβN (by positivity)
    have hsqrt_β : Real.sqrt (1 + 4 * β ^ 2 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 *
          X ^ 4) ≤ 1 + 8 * C_v * (X / (q : ℝ)) := by
      rw [Real.sqrt_le_left (by positivity)]
      have hsq : 4 * β ^ 2 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 * X ^ 4 =
          (2 * |β| * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) * X ^ 2) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
      rw [hsq]
      have hsq2 : (2 * |β| * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) * X ^ 2) ^ 2 ≤
          (8 * C_v * (X / (q : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hβAC 2
      have hnn : 0 ≤ 8 * C_v * (X / (q : ℝ)) := by positivity
      rw [add_sq]; linarith
    have hq0_X : (q₀ : ℝ) / X * (1 + 8 * C_v * (X / (q : ℝ))) ≤ 1 + 8 * C_v := by
      have h1 : (q₀ : ℝ) / X ≤ 1 := (div_le_one hX_pos).mpr (hq₀_le_q.trans hqX)
      have h2 : (q₀ : ℝ) / X * (8 * C_v * (X / (q : ℝ))) = 8 * C_v * ((q₀ : ℝ) / (q : ℝ)) := by
        field_simp
      have h3 : (q₀ : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr hq₀_le_q
      have h4 : 8 * C_v * ((q₀ : ℝ) / (q : ℝ)) ≤ 8 * C_v := by
        have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 8 * C_v)
        simpa using this
      rw [mul_add, mul_one, h2]; linarith
    have hterm_le : (d : ℝ) * (q₀ : ℝ) * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 *
          Real.sqrt (1 + 4 * β ^ 2 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 * X ^ 4) /
          ((v 0 : ℝ) ^ 2 * X) ≤
        (8 * C_v / cCurv) ^ 2 * (1 + 8 * C_v) * (d : ℝ) := by
      have hrew : (d : ℝ) * (q₀ : ℝ) * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 *
          Real.sqrt (1 + 4 * β ^ 2 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 * X ^ 4) /
          ((v 0 : ℝ) ^ 2 * X) =
          (((parabolicA v : ℝ) + (parabolicC v : ℝ)) / (v 0 : ℝ)) ^ 2 *
          ((q₀ : ℝ) / X * Real.sqrt (1 + 4 * β ^ 2 *
            ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 * X ^ 4)) * (d : ℝ) := by
        field_simp
      rw [hrew]
      have ha_sq : (((parabolicA v : ℝ) + (parabolicC v : ℝ)) / (v 0 : ℝ)) ^ 2 ≤
          (8 * C_v / cCurv) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hAC_pos.le (by exact_mod_cast ha_pos.le)) hAC_div_a 2
      have hb_le : (q₀ : ℝ) / X * Real.sqrt (1 + 4 * β ^ 2 *
            ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 * X ^ 4) ≤ 1 + 8 * C_v :=
        (mul_le_mul_of_nonneg_left hsqrt_β (by positivity)).trans hq0_X
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul ha_sq hb_le (by positivity) (by positivity)) hd_pos.le
    have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp only [C_J]; linarith
  calc ∑' nm : ℤ × ℤ, _
      ≤ (1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * (v 0 : ℝ) ^ 2)) *
          (1 + 1 / Real.sqrt c_g) ^ 2 := hle1
    _ ≤ (1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * a_min ^ 2)) * (C_J * (d : ℝ)) ^ 2 :=
        mul_le_mul hdet_le (pow_le_pow_left₀ (by positivity) hinv_cg 2)
          (by positivity) (by positivity)

/-- **Section 8 Local Arc Integral Bound (`q ≤ X`, Uniform-in-`(n, m, n', m')`)**:
for any `d ≥ 1`, `1 ≤ q ≤ X`, and any nonnegative pair-sum bound `B p p'` valid for all active
`p, p'` and all `n, m, n', m' : ℤ`:
$$\sum_{\substack{0 \le r < q \\ (r, q) = 1}}
    \int_{-1/(q M)}^{1/(q M)} \|\mathrm{gaussProdExpSumSlice}\ (r/q + \beta)\|^2\, d\beta
  \le \frac{4}{c_{\mathrm{curv}}} \cdot C_J^4 \cdot \frac{N}{T^2}
      \sum_{p, p' \in E_{\mathrm{act}}} B(p, p'),$$
where $M = N / X$, $T = e^{R_1 + R_2}$, and $C_J = 1 + (8 C_v / c_{\mathrm{curv}})^2 (1 + 8 C_v)$.
Notice the factor `1 / d^4` cancels `d^4` from the 4D lattice sum, leaving zero `d` or `q` loss! -/
theorem section8_arc_integral_le
    {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (hsum : 0 < v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3)
    {cCurv R₁ R₂ X N C_v : ℝ} (hcCurv : 0 < cCurv) (hX : 1 ≤ X) (hN : 0 < N)
    (hC_v_pos : 0 < C_v) (hTX : Real.exp (R₁ + R₂) * X ^ 2 = N)
    (hcurv_ub : ∀ p ∈ spinProdEnsemble R₁ R₂, ∀ j : Fin 4,
      |((spinProdMat R₁ R₂ p *ᵥ v₀) j : ℝ)| ≤ C_v * Real.exp (R₁ + R₂))
    {d q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hqX : (q : ℝ) ≤ X)
    (B : {x // x ∈ apollonianSpinBall R₁} × {x // x ∈ apollonianSpinBall R₂} →
      {x // x ∈ apollonianSpinBall R₁} × {x // x ∈ apollonianSpinBall R₂} → ℝ)
    (hB_nn : ∀ p p', 0 ≤ B p p')
    (hB : ∀ p ∈ spinProdEnsemble R₁ R₂, 0 < gaussProdWeight v₀ cCurv R₁ R₂ p →
      ∀ p' ∈ spinProdEnsemble R₁ R₂, 0 < gaussProdWeight v₀ cCurv R₁ R₂ p' →
      ∀ n m n' m' : ℤ,
        let v := spinProdMat R₁ R₂ p *ᵥ v₀
        let v' := spinProdMat R₁ R₂ p' *ᵥ v₀
        let qtilde := Nat.gcd (d ^ 2) q
        ‖pairExpSum q (q / qtilde) (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
          (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
          n m n' m' ((d ^ 2 / qtilde : ℕ) : ℤ)‖ ≤ B p p') :
    let C_J : ℝ := 1 + (8 * C_v / cCurv) ^ 2 * (1 + 8 * C_v)
    let Eact := (spinProdEnsemble R₁ R₂).filter (fun p ↦ 0 < gaussProdWeight v₀ cCurv R₁ R₂ p)
    ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∫ β in (-(1 / ((q : ℝ) * (N / X))))..(1 / ((q : ℝ) * (N / X))),
        ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
      (4 / cCurv) * C_J ^ 4 * (N / Real.exp (R₁ + R₂) ^ 2) *
        ∑ p ∈ Eact, ∑ p' ∈ Eact, B p p' := by
  intro C_J Eact
  set T := Real.exp (R₁ + R₂)
  have hT_pos : 0 < T := Real.exp_pos _
  have hX_pos : 0 < X := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  set qtilde := Nat.gcd (d ^ 2) q
  set q₀ := q / qtilde
  set u₀ := d ^ 2 / qtilde
  have hqtilde_pos : 1 ≤ qtilde := Nat.pos_of_ne_zero (by
    intro h0; have := (Nat.gcd_eq_zero_iff.mp h0).2; omega)
  have hq₀_pos : 1 ≤ q₀ :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right (d ^ 2) q)) hqtilde_pos
  have hq₀_posR : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pos
  have hq₀_le_q : (q₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.div_le_self q qtilde
  set L : ℝ := 1 / ((q : ℝ) * (N / X))
  have hL_nn : 0 ≤ L := by positivity
  set Rcop := (Finset.range q).filter (fun r ↦ Nat.Coprime r q)
  set a_min : ℝ := (1 / 2 : ℝ) * cCurv * T
  have ha_min_pos : 0 < a_min := by positivity
  -- Pointwise bound on the r-sum for each β ∈ [-L, L]
  have hpt : ∀ β ∈ Set.Icc (-L) L,
      ∑ r ∈ Rcop, ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
        (1 / (1 / X ^ 4 + 4 * β ^ 2 * a_min ^ 2)) * C_J ^ 4 *
          ∑ p ∈ Eact, ∑ p' ∈ Eact, B p p' := by
    intro β hβ
    have hβ_le : |β| ≤ L := abs_le.mpr hβ
    refine (sum_coprime_norm_gaussProdExpSumSlice_sq_le hdesc hsum hcCurv hX_pos hd hq β).trans ?_
    -- Bound each active pair (p, p')
    have hJ_sum : ∀ p ∈ Eact,
        let v := spinProdMat R₁ R₂ p *ᵥ v₀
        ∑' nm : ℤ × ℤ,
          ‖gaussQuadIntegral (parabolicA v : ℝ) (parabolicB v : ℝ) (parabolicC v : ℝ) X β
            ((nm.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((nm.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ ≤
        (1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * a_min ^ 2)) * (C_J * (d : ℝ)) ^ 2 := by
      intro p hp v
      have hp_mem : p ∈ spinProdEnsemble R₁ R₂ := (Finset.mem_filter.mp hp).1
      have hw_pos : 0 < gaussProdWeight v₀ cCurv R₁ R₂ p := (Finset.mem_filter.mp hp).2
      have hmon := spinProdMat_mem_apollonianMonoid R₁ R₂ p
      exact tsum_norm_gaussQuadIntegral_sector_le
        (apollonianMonoid_preserves_descartesForm' hmon hdesc)
        (apollonianMonoid_preserves_sum_pos hmon hdesc hsum)
        hcCurv hT_pos hX hN hC_v_pos hTX (sectorRamp_pos_imp hcCurv hT_pos hw_pos)
        (hcurv_ub p hp_mem) hd hq hqX hβ_le
    -- Assemble over p, p' ∈ Eact
    calc (1 / (d : ℝ) ^ 4) * ∑ p ∈ Eact, ∑ p' ∈ Eact, _
        ≤ (1 / (d : ℝ) ^ 4) * ∑ p ∈ Eact, ∑ p' ∈ Eact,
            ((1 / (1 / X ^ 4 + 4 * β ^ 2 * a_min ^ 2)) * (C_J * (d : ℝ)) ^ 4 * B p p') := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦
            Finset.sum_le_sum fun p' hp' ↦ ?_) (by positivity)
          set v := spinProdMat R₁ R₂ p *ᵥ v₀
          set v' := spinProdMat R₁ R₂ p' *ᵥ v₀
          have hBpp : ∀ nm nm' : ℤ × ℤ,
              ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
                (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
                nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖ ≤ B p p' := fun nm nm' ↦
            hB p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
              p' (Finset.mem_filter.mp hp').1 (Finset.mem_filter.mp hp').2 nm.1 nm.2 nm'.1 nm'.2
          have hsbJ : Summable (fun nm : ℤ × ℤ ↦
              ‖gaussQuadIntegral (parabolicA v : ℝ) (parabolicB v : ℝ) (parabolicC v : ℝ) X β
                ((nm.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((nm.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖) := by
            have ha_lb := sectorRamp_pos_imp hcCurv hT_pos (Finset.mem_filter.mp hp).2
            have ha_pos : 0 < v 0 := by exact_mod_cast (ha_min_pos.trans ha_lb)
            have hmon := spinProdMat_mem_apollonianMonoid R₁ R₂ p
            have hv_desc : descartesForm v = 0 :=
              apollonianMonoid_preserves_descartesForm' hmon hdesc
            obtain ⟨hA, hC⟩ := parabolicAC_pos_of_pos_cone hv_desc
              (apollonianMonoid_preserves_sum_pos hmon hdesc hsum) ha_pos
            have hdiscR : (parabolicA v : ℝ) * (parabolicC v : ℝ) - (parabolicB v : ℝ) ^ 2 =
                (v 0 : ℝ) ^ 2 := by exact_mod_cast parabolicQuad_disc hv_desc
            exact summable_norm_gaussQuadIntegral_prod hX_pos (by exact_mod_cast hA)
              (by exact_mod_cast hC) hdiscR (by exact_mod_cast ha_pos.ne') (mul_pos hd_pos hq₀_posR)
          have hsbJ' : Summable (fun nm' : ℤ × ℤ ↦
              ‖gaussQuadIntegral (parabolicA v' : ℝ) (parabolicB v' : ℝ) (parabolicC v' : ℝ) X β
                ((nm'.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((nm'.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖) := by
            have ha_lb := sectorRamp_pos_imp hcCurv hT_pos (Finset.mem_filter.mp hp').2
            have ha_pos : 0 < v' 0 := by exact_mod_cast (ha_min_pos.trans ha_lb)
            have hmon := spinProdMat_mem_apollonianMonoid R₁ R₂ p'
            have hv_desc : descartesForm v' = 0 :=
              apollonianMonoid_preserves_descartesForm' hmon hdesc
            obtain ⟨hA, hC⟩ := parabolicAC_pos_of_pos_cone hv_desc
              (apollonianMonoid_preserves_sum_pos hmon hdesc hsum) ha_pos
            have hdiscR : (parabolicA v' : ℝ) * (parabolicC v' : ℝ) - (parabolicB v' : ℝ) ^ 2 =
                (v' 0 : ℝ) ^ 2 := by exact_mod_cast parabolicQuad_disc hv_desc
            exact summable_norm_gaussQuadIntegral_prod hX_pos (by exact_mod_cast hA)
              (by exact_mod_cast hC) hdiscR (by exact_mod_cast ha_pos.ne') (mul_pos hd_pos hq₀_posR)
          have hsb_in : ∀ nm : ℤ × ℤ, Summable (fun nm' : ℤ × ℤ ↦
              ‖gaussQuadIntegral (parabolicA v : ℝ) (parabolicB v : ℝ) (parabolicC v : ℝ) X β
                ((nm.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((nm.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ *
              ‖gaussQuadIntegral (parabolicA v' : ℝ) (parabolicB v' : ℝ) (parabolicC v' : ℝ) X β
                ((nm'.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((nm'.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ *
              ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
                (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
                nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖) := fun nm ↦
            Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun nm' ↦
              mul_le_mul_of_nonneg_left (hBpp nm nm') (by positivity))
              ((hsbJ'.mul_left _).mul_right (B p p'))
          have hsb_out : Summable (fun nm : ℤ × ℤ ↦ ∑' nm' : ℤ × ℤ,
              ‖gaussQuadIntegral (parabolicA v : ℝ) (parabolicB v : ℝ) (parabolicC v : ℝ) X β
                ((nm.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((nm.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ *
              ‖gaussQuadIntegral (parabolicA v' : ℝ) (parabolicB v' : ℝ) (parabolicC v' : ℝ) X β
                ((nm'.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((nm'.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ *
              ‖pairExpSum q q₀ (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
                (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
                nm.1 nm.2 nm'.1 nm'.2 (u₀ : ℤ)‖) :=
            Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) (fun nm ↦ by
              calc ∑' nm' : ℤ × ℤ, _ ≤ ∑' nm' : ℤ × ℤ,
                    ‖gaussQuadIntegral (parabolicA v : ℝ) (parabolicB v : ℝ) (parabolicC v : ℝ) X β
                      ((nm.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((nm.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ *
                    ‖gaussQuadIntegral (parabolicA v' : ℝ) (parabolicB v' : ℝ) (parabolicC v' : ℝ)
                      X β ((nm'.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))
                      ((nm'.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ * B p p' :=
                    Summable.tsum_le_tsum (fun nm' ↦
                      mul_le_mul_of_nonneg_left (hBpp nm nm') (by positivity))
                      (hsb_in nm) ((hsbJ'.mul_left _).mul_right _)
                _ = ‖gaussQuadIntegral (parabolicA v : ℝ) (parabolicB v : ℝ) (parabolicC v : ℝ)
                      X β ((nm.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))
                      ((nm.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ *
                    ((∑' nm' : ℤ × ℤ, ‖gaussQuadIntegral (parabolicA v' : ℝ) (parabolicB v' : ℝ)
                      (parabolicC v' : ℝ) X β ((nm'.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))
                      ((nm'.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖) * B p p') := by
                    rw [tsum_mul_right, tsum_mul_left, mul_assoc])
              (hsbJ.mul_right _)
          have h1 := hJ_sum p hp
          have h2 := hJ_sum p' hp'
          have hdet_sq : (1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * a_min ^ 2)) *
              (1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * a_min ^ 2)) =
              1 / (1 / X ^ 4 + 4 * β ^ 2 * a_min ^ 2) := by
            rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
          calc ∑' nm : ℤ × ℤ, ∑' nm' : ℤ × ℤ, _
              ≤ ∑' nm : ℤ × ℤ,
                  ‖gaussQuadIntegral (parabolicA v : ℝ) (parabolicB v : ℝ) (parabolicC v : ℝ) X β
                    ((nm.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ))) ((nm.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ *
                  ((∑' nm' : ℤ × ℤ, ‖gaussQuadIntegral (parabolicA v' : ℝ) (parabolicB v' : ℝ)
                    (parabolicC v' : ℝ) X β ((nm'.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))
                    ((nm'.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖) * B p p') :=
                Summable.tsum_le_tsum (fun nm ↦ by
                  calc ∑' nm' : ℤ × ℤ, _
                      ≤ ∑' nm' : ℤ × ℤ,
                          ‖gaussQuadIntegral (parabolicA v : ℝ) (parabolicB v : ℝ)
                            (parabolicC v : ℝ) X β ((nm.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))
                            ((nm.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ *
                          ‖gaussQuadIntegral (parabolicA v' : ℝ) (parabolicB v' : ℝ)
                            (parabolicC v' : ℝ) X β ((nm'.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))
                            ((nm'.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖ * B p p' :=
                        Summable.tsum_le_tsum (fun nm' ↦
                          mul_le_mul_of_nonneg_left (hBpp nm nm') (by positivity))
                          (hsb_in nm) ((hsbJ'.mul_left _).mul_right _)
                    _ = _ := by rw [tsum_mul_right, tsum_mul_left, mul_assoc])
                  hsb_out (hsbJ.mul_right _)
            _ = (∑' nm : ℤ × ℤ, ‖gaussQuadIntegral (parabolicA v : ℝ) (parabolicB v : ℝ)
                    (parabolicC v : ℝ) X β ((nm.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))
                    ((nm.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖) *
                  (∑' nm' : ℤ × ℤ, ‖gaussQuadIntegral (parabolicA v' : ℝ) (parabolicB v' : ℝ)
                    (parabolicC v' : ℝ) X β ((nm'.1 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))
                    ((nm'.2 : ℝ) / ((d : ℝ) * (q₀ : ℝ)))‖) * B p p' := by
                rw [tsum_mul_right, mul_assoc]
            _ ≤ ((1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * a_min ^ 2)) * (C_J * (d : ℝ)) ^ 2) *
                  ((1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * a_min ^ 2)) * (C_J * (d : ℝ)) ^ 2) *
                  B p p' :=
                mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (tsum_nonneg fun _ ↦ norm_nonneg _)
                  (by positivity)) (hB_nn p p')
            _ = (1 / (1 / X ^ 4 + 4 * β ^ 2 * a_min ^ 2)) * (C_J * (d : ℝ)) ^ 4 * B p p' := by
                have : (1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * a_min ^ 2)) *
                    (C_J * (d : ℝ)) ^ 2 *
                    ((1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * a_min ^ 2)) *
                      (C_J * (d : ℝ)) ^ 2) =
                    ((1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * a_min ^ 2)) *
                      (1 / Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * a_min ^ 2))) *
                    (C_J * (d : ℝ)) ^ 4 := by ring
                rw [this, hdet_sq]
      _ = (1 / (1 / X ^ 4 + 4 * β ^ 2 * a_min ^ 2)) * C_J ^ 4 *
            ∑ p ∈ Eact, ∑ p' ∈ Eact, B p p' := by
          simp_rw [← Finset.mul_sum]
          have hd4 : (d : ℝ) ^ 4 ≠ 0 := by positivity
          field_simp
  -- Integrate hpt over β ∈ [-L, L]
  have hcont_sum : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
    intro s f hf
    classical
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hint_sum : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℝ),
      (∀ i ∈ s, Continuous (f i)) →
      ∫ β in (-L)..L, ∑ i ∈ s, f i β = ∑ i ∈ s, ∫ β in (-L)..L, f i β := by
    intro s f hf
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      have heq : (fun β ↦ ∑ i ∈ insert a s, f i β) = fun β ↦ f a β + ∑ i ∈ s, f i β := by
        ext β; exact Finset.sum_insert ha
      rw [heq, Finset.sum_insert ha, intervalIntegral.integral_add
        ((hf a (Finset.mem_insert_self a s)).intervalIntegrable _ _)
        ((hcont_sum s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).intervalIntegrable _ _),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
  have hcont_r : ∀ r ∈ Rcop,
      Continuous (fun β : ℝ ↦
        ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2) := fun r _ ↦
    (((gaussProdExpSumSlice_continuous v₀ cCurv R₁ R₂ hX_pos hd).comp
      (continuous_const.add continuous_id)).norm).pow 2
  rw [← hint_sum Rcop _ hcont_r]
  have hcont_rhs : Continuous (fun β : ℝ ↦
      (1 / (1 / X ^ 4 + 4 * β ^ 2 * a_min ^ 2)) * C_J ^ 4 *
        ∑ p ∈ Eact, ∑ p' ∈ Eact, B p p') :=
    ((continuous_const.div (by fun_prop) (fun _ ↦ by positivity)).mul continuous_const).mul
      continuous_const
  calc ∫ β in (-L)..L, ∑ r ∈ Rcop,
          ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2
      ≤ ∫ β in (-L)..L, (1 / (1 / X ^ 4 + 4 * β ^ 2 * a_min ^ 2)) * C_J ^ 4 *
          ∑ p ∈ Eact, ∑ p' ∈ Eact, B p p' :=
        intervalIntegral.integral_mono_on (by linarith)
          ((hcont_sum Rcop _ hcont_r).intervalIntegrable _ _)
          (hcont_rhs.intervalIntegrable _ _) hpt
    _ = (∫ β in (-L)..L, 1 / (1 / X ^ 4 + 4 * β ^ 2 * a_min ^ 2)) *
          (C_J ^ 4 * ∑ p ∈ Eact, ∑ p' ∈ Eact, B p p') := by
        simp_rw [mul_assoc]; exact intervalIntegral.integral_mul_const _ _
    _ ≤ (2 * X ^ 2 / a_min) * (C_J ^ 4 * ∑ p ∈ Eact, ∑ p' ∈ Eact, B p p') := by
        have hBsum_nn : 0 ≤ ∑ p ∈ Eact, ∑ p' ∈ Eact, B p p' :=
          Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun p' _ ↦ hB_nn p p'
        exact mul_le_mul_of_nonneg_right (integral_inv_gaussDet_sq_le hX_pos ha_min_pos)
          (by positivity)
    _ = (4 / cCurv) * C_J ^ 4 * (N / T ^ 2) * ∑ p ∈ Eact, ∑ p' ∈ Eact, B p p' := by
        have h2X : 2 * X ^ 2 / a_min = (4 / cCurv) * (N / T ^ 2) := by
          dsimp only [a_min]
          rw [← hTX]; field_simp; ring
        rw [h2X]; ring

end Papers.arxiv_1205_4416
