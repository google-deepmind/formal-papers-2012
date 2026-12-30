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
# Section 8 Subvariety & Archimedean Helpers (for v2 Lemma 5.12 / `lem:spec3`)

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

/-! ### 1. Archimedean Bounds and 4-Bucket Coprime Splitting -/

/-- Entrywise bound on `apollonianSpinToSO γ` for `γ ∈ apollonianSpinBall R`. -/
theorem apollonianSpinToSO_ball_entry_abs_le {R : ℝ} (γ : {x // x ∈ apollonianSpinBall R})
    (i j : Fin 4) :
    |((apollonianSpinToSO
        ⟨γ.val, ((mem_apollonianSpinBall R γ.val).mp γ.property).2⟩ i j : ℤ) : ℝ)| ≤
      4096 * Real.exp R := by
  let g : apollonianSpinGroup := ⟨γ.val, ((mem_apollonianSpinBall R γ.val).mp γ.property).2⟩
  have hent := apollonianSpinToSO_entry_abs_le g i j
  have hnorm : sl2NormSq (sl2GaussianToComplex g.val) ≤ 2 * Real.exp R :=
    sl2NormSq_le_of_h3Dist_basepoint_le _ ((mem_apollonianSpinBall R γ.val).mp γ.property).1
  nlinarith

/-- Curvature bound on `spinProdEnsemble R₁ R₂`:
`|((spinProdMat R₁ R₂ p *ᵥ v₀) i : ℝ)| ≤ (8192 * ∑ j, |(v₀ j : ℝ)|) * exp (R₁ + R₂)`. -/
theorem spinProdMat_curv_le (v₀ : Fin 4 → ℤ) (R₁ R₂ : ℝ)
    (p : {x // x ∈ apollonianSpinBall R₁} × {x // x ∈ apollonianSpinBall R₂}) (i : Fin 4) :
    |(((spinProdMat R₁ R₂ p *ᵥ v₀) i : ℤ) : ℝ)| ≤
      (8192 * ∑ j : Fin 4, |(v₀ j : ℝ)|) * Real.exp (R₁ + R₂) := by
  have hcurv := apollonianSpinToSO_curv_abs_le v₀ (spinProdElem R₁ R₂ p) i
  have h1 : sl2NormSq (sl2GaussianToComplex p.1.val) ≤ 2 * Real.exp R₁ :=
    sl2NormSq_le_of_h3Dist_basepoint_le _ ((mem_apollonianSpinBall R₁ p.1.val).mp p.1.property).1
  have h2 : sl2NormSq (sl2GaussianToComplex p.2.val) ≤ 2 * Real.exp R₂ :=
    sl2NormSq_le_of_h3Dist_basepoint_le _ ((mem_apollonianSpinBall R₂ p.2.val).mp p.2.property).1
  have hmul : sl2NormSq (sl2GaussianToComplex (spinProdElem R₁ R₂ p).val) ≤
      4 * Real.exp (R₁ + R₂) := by
    have hmap : sl2GaussianToComplex (spinProdElem R₁ R₂ p).val =
        sl2GaussianToComplex p.1.val * sl2GaussianToComplex p.2.val := by
      dsimp only [spinProdElem]
      exact map_mul sl2GaussianToComplex p.1.val p.2.val
    rw [hmap, Real.exp_add]
    have hnn2 : 0 ≤ sl2NormSq (sl2GaussianToComplex p.2.val) := by
      unfold sl2NormSq
      refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;> exact Complex.normSq_nonneg _
    calc sl2NormSq (sl2GaussianToComplex p.1.val * sl2GaussianToComplex p.2.val)
        ≤ sl2NormSq (sl2GaussianToComplex p.1.val) * sl2NormSq (sl2GaussianToComplex p.2.val) :=
          sl2NormSq_mul_le _ _
      _ ≤ (2 * Real.exp R₁) * (2 * Real.exp R₂) :=
          mul_le_mul h1 h2 hnn2 (by positivity)
      _ = 4 * (Real.exp R₁ * Real.exp R₂) := by ring
  have hsum_nn : 0 ≤ ∑ j : Fin 4, |(v₀ j : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  calc |(((spinProdMat R₁ R₂ p *ᵥ v₀) i : ℤ) : ℝ)|
      ≤ (2048 * ∑ j : Fin 4, |(v₀ j : ℝ)|) *
          sl2NormSq (sl2GaussianToComplex (spinProdElem R₁ R₂ p).val) := hcurv
    _ ≤ (2048 * ∑ j : Fin 4, |(v₀ j : ℝ)|) * (4 * Real.exp (R₁ + R₂)) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = (8192 * ∑ j : Fin 4, |(v₀ j : ℝ)|) * Real.exp (R₁ + R₂) := by ring

/-- **4-Bucket Coprime Splitting**: for any primitive quadruple `v : Fin 4 → ℤ` and any `q ≥ 1`,
there exist a coordinate `j : Fin 4` and a divisor `q' ∣ q` with `1 ≤ q'`, `q ≤ q' ^ 4`, and
`IsCoprime (v j) (q' : ℤ)`. -/
theorem exists_coprime_coord_divisor (v : Fin 4 → ℤ)
    (hprim : Int.gcd (v 0) (Int.gcd (v 1) (Int.gcd (v 2) (v 3))) = 1)
    {q : ℕ} (hq : 1 ≤ q) :
    ∃ (j : Fin 4) (q' : ℕ), q' ∣ q ∧ 1 ≤ q' ∧ q ≤ q' ^ 4 ∧ IsCoprime (v j) (q' : ℤ) := by
  -- Partition primeFactors q into 4 buckets by the first coordinate j where p ∤ v j
  have hpick : ∀ p ∈ q.primeFactors, ∃ j : Fin 4, ¬ (p : ℤ) ∣ v j := by
    intro p hp
    obtain ⟨hpr, _, _⟩ := Nat.mem_primeFactors.mp hp
    by_contra hall
    push Not at hall
    have hd : p ∣ Int.gcd (v 0) (Int.gcd (v 1) (Int.gcd (v 2) (v 3))) := by
      refine Nat.dvd_gcd (Int.natCast_dvd.mp (hall 0)) ?_
      refine Nat.dvd_gcd (Int.natCast_dvd.mp (hall 1)) ?_
      exact Nat.dvd_gcd (Int.natCast_dvd.mp (hall 2)) (Int.natCast_dvd.mp (hall 3))
    rw [hprim] at hd
    exact hpr.not_dvd_one hd
  let bucket : Fin 4 → Finset ℕ := fun j ↦
    q.primeFactors.filter (fun p ↦ ¬ (p : ℤ) ∣ v j)
  let qj : Fin 4 → ℕ := fun j ↦ ∏ p ∈ bucket j, p ^ q.factorization p
  have hqj_pos : ∀ j : Fin 4, 1 ≤ qj j := fun j ↦
    Finset.one_le_prod fun p hp ↦
      Nat.one_le_pow _ _ (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos
  have hqj_dvd : ∀ j : Fin 4, qj j ∣ q := by
    intro j
    have hsub : bucket j ⊆ q.primeFactors := Finset.filter_subset _ _
    have hprod_q : ∏ p ∈ q.primeFactors, p ^ q.factorization p = q := by
      have := Nat.prod_factorization_pow_eq_self (show q ≠ 0 by omega)
      simpa [Finsupp.prod, Nat.support_factorization] using this
    rw [← hprod_q]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hqj_cop : ∀ j : Fin 4, IsCoprime (v j) (qj j : ℤ) := by
    intro j
    rw [Int.isCoprime_iff_gcd_eq_one]
    change Nat.Coprime (v j).natAbs (qj j : ℤ).natAbs
    rw [Int.natAbs_natCast]
    refine Nat.Coprime.prod_right fun p hp ↦ ?_
    have hmem := Finset.mem_filter.mp hp
    have hpr : p.Prime := (Nat.mem_primeFactors.mp hmem.1).1
    have hndvd : ¬ p ∣ (v j).natAbs := fun hd ↦ hmem.2 (Int.natCast_dvd.mpr hd)
    exact ((hpr.coprime_iff_not_dvd.mpr hndvd).symm).pow_right _
  have hq_le_prod : q ≤ qj 0 * qj 1 * qj 2 * qj 3 := by
    have hcov : q.primeFactors ⊆ bucket 0 ∪ bucket 1 ∪ bucket 2 ∪ bucket 3 := by
      intro p hp
      obtain ⟨j, hj⟩ := hpick p hp
      fin_cases j
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hp, hj⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hp, hj⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hp, hj⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hj⟩)
    have hprod_q : q = ∏ p ∈ q.primeFactors, p ^ q.factorization p := by
      have := Nat.prod_factorization_pow_eq_self (show q ≠ 0 by omega)
      symm; simpa [Finsupp.prod, Nat.support_factorization] using this
    have hpos_f : ∀ p : ℕ, 1 ≤ p ^ q.factorization p := fun p ↦ by
      by_cases hp0 : p = 0
      · subst hp0; simp [Nat.factorization_zero_right]
      · exact Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hp0)
    have hle_u : ∀ (A B : Finset ℕ),
        ∏ p ∈ A ∪ B, p ^ q.factorization p ≤
          (∏ p ∈ A, p ^ q.factorization p) * (∏ p ∈ B, p ^ q.factorization p) := by
      intro A B
      have h1 : ∏ p ∈ (A ∪ B) \ (A ∩ B), p ^ q.factorization p ≤
          (∏ p ∈ A \ (A ∩ B), p ^ q.factorization p) *
            (∏ p ∈ B \ (A ∩ B), p ^ q.factorization p) := by
        rw [← Finset.prod_union]
        · refine le_of_eq (Finset.prod_congr ?_ fun _ _ ↦ rfl)
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]; tauto
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_sdiff, Finset.mem_inter] at hx1 hx2; tauto
      have hA : ∏ p ∈ A, p ^ q.factorization p =
          (∏ p ∈ A ∩ B, p ^ q.factorization p) * (∏ p ∈ A \ (A ∩ B), p ^ q.factorization p) := by
        rw [← Finset.prod_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset Finset.inter_subset_left]
      have hB : ∏ p ∈ B, p ^ q.factorization p =
          (∏ p ∈ A ∩ B, p ^ q.factorization p) * (∏ p ∈ B \ (A ∩ B), p ^ q.factorization p) := by
        rw [← Finset.prod_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset Finset.inter_subset_right]
      have hI_ge1 : 1 ≤ ∏ p ∈ A ∩ B, p ^ q.factorization p :=
        Finset.one_le_prod fun p _ ↦ hpos_f p
      calc ∏ p ∈ A ∪ B, p ^ q.factorization p
          = (∏ p ∈ A ∩ B, p ^ q.factorization p) *
              (∏ p ∈ (A ∪ B) \ (A ∩ B), p ^ q.factorization p) := by
            rw [← Finset.prod_union Finset.disjoint_sdiff,
              Finset.union_sdiff_of_subset
                (Finset.inter_subset_left.trans Finset.subset_union_left)]
        _ ≤ (∏ p ∈ A ∩ B, p ^ q.factorization p) *
              ((∏ p ∈ A \ (A ∩ B), p ^ q.factorization p) *
                (∏ p ∈ B \ (A ∩ B), p ^ q.factorization p)) := Nat.mul_le_mul_left _ h1
        _ ≤ (∏ p ∈ A ∩ B, p ^ q.factorization p) * (∏ p ∈ A ∩ B, p ^ q.factorization p) *
              ((∏ p ∈ A \ (A ∩ B), p ^ q.factorization p) *
                (∏ p ∈ B \ (A ∩ B), p ^ q.factorization p)) :=
            Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hI_ge1)
        _ = (∏ p ∈ A, p ^ q.factorization p) * (∏ p ∈ B, p ^ q.factorization p) := by
            rw [hA, hB]; ring
    have hsub_le : ∏ p ∈ q.primeFactors, p ^ q.factorization p ≤
        ∏ p ∈ bucket 0 ∪ bucket 1 ∪ bucket 2 ∪ bucket 3, p ^ q.factorization p :=
      Finset.prod_le_prod_of_subset_of_one_le hcov (fun p _ _ ↦ hpos_f p)
    calc q = ∏ p ∈ q.primeFactors, p ^ q.factorization p := hprod_q
      _ ≤ ∏ p ∈ bucket 0 ∪ bucket 1 ∪ bucket 2 ∪ bucket 3, p ^ q.factorization p := hsub_le
      _ ≤ (∏ p ∈ bucket 0 ∪ bucket 1 ∪ bucket 2, p ^ q.factorization p) * qj 3 := hle_u _ _
      _ ≤ ((∏ p ∈ bucket 0 ∪ bucket 1, p ^ q.factorization p) * qj 2) * qj 3 :=
          Nat.mul_le_mul_right _ (hle_u _ _)
      _ ≤ ((qj 0 * qj 1) * qj 2) * qj 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hle_u _ _))
  -- Pick j maximizing qj j
  obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4)) qj
    ⟨0, Finset.mem_univ 0⟩
  refine ⟨j, qj j, hqj_dvd j, hqj_pos j, ?_, hqj_cop j⟩
  have h0 : qj 0 ≤ qj j := hj_max 0 (Finset.mem_univ 0)
  have h1 : qj 1 ≤ qj j := hj_max 1 (Finset.mem_univ 1)
  have h2 : qj 2 ≤ qj j := hj_max 2 (Finset.mem_univ 2)
  have h3 : qj 3 ≤ qj j := hj_max 3 (Finset.mem_univ 3)
  calc q ≤ qj 0 * qj 1 * qj 2 * qj 3 := hq_le_prod
    _ ≤ qj j * qj j * qj j * qj j :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2) h3
    _ = qj j ^ 4 := by ring

/-! ### 2. Prime-Modulus Algebraic Subvariety Bound on `SL₂(ZiMod p)` (`p ≥ 5`) -/

/-- A quadratic equation `A * x^2 + B * x + C = 0` over `ZMod p` (`p` prime) with `A ≠ 0` or `B ≠ 0`
has at most `2` solutions. -/
private lemma card_zmod_quad_eq_zero_le {p : ℕ} [hp : Fact p.Prime] (A B C : ZMod p)
    (hne : A ≠ 0 ∨ B ≠ 0) :
    ((Finset.univ : Finset (ZMod p)).filter (fun x ↦ A * x ^ 2 + B * x + C = 0)).card ≤ 2 := by
  by_cases hA : A = 0
  · subst hA
    have hB : B ≠ 0 := hne.resolve_left (fun h ↦ h rfl)
    have hsub : (Finset.univ : Finset (ZMod p)).filter (fun x ↦ 0 * x ^ 2 + B * x + C = 0) ⊆
        {-C * B⁻¹} := by
      intro x hx
      rw [Finset.mem_singleton]
      have hx' : B * x + C = 0 := by simpa using (Finset.mem_filter.mp hx).2
      have : B * x = -C := eq_neg_of_add_eq_zero_left hx'
      calc x = B⁻¹ * (B * x) := by rw [inv_mul_cancel_left₀ hB]
        _ = B⁻¹ * (-C) := by rw [this]
        _ = -C * B⁻¹ := by ring
    exact (Finset.card_le_card hsub).trans (by simp)
  · -- A ≠ 0: if x₁, x₂, x₃ are solutions, two must be equal
    by_contra hgt
    push Not at hgt
    have h3 : 2 < ((Finset.univ : Finset (ZMod p)).filter
        (fun x ↦ A * x ^ 2 + B * x + C = 0)).card := hgt
    obtain ⟨x₁, hx₁, x₂, hx₂, hne12⟩ :=
      Finset.one_lt_card.mp (lt_trans (by norm_num : 1 < 2) h3)
    have hsub12 : (((Finset.univ : Finset (ZMod p)).filter
        (fun x ↦ A * x ^ 2 + B * x + C = 0)).erase x₁).erase x₂ |>.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp
      have hcard := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne12.symm, hx₂⟩)
      rw [hemp, Finset.card_empty, Finset.card_erase_of_mem hx₁] at hcard
      omega
    obtain ⟨x₃, hx₃⟩ := hsub12
    have hne32 : x₃ ≠ x₂ := (Finset.mem_erase.mp hx₃).1
    have hne31 : x₃ ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃).2).1
    have h1 : A * x₁ ^ 2 + B * x₁ + C = 0 := (Finset.mem_filter.mp hx₁).2
    have h2 : A * x₂ ^ 2 + B * x₂ + C = 0 := (Finset.mem_filter.mp hx₂).2
    have h3' : A * x₃ ^ 2 + B * x₃ + C = 0 :=
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃).2).2).2
    have h12 : (x₁ - x₂) * (A * (x₁ + x₂) + B) = 0 := by linear_combination h1 - h2
    have h13 : (x₁ - x₃) * (A * (x₁ + x₃) + B) = 0 := by linear_combination h1 - h3'
    have hs12 : A * (x₁ + x₂) + B = 0 :=
      (mul_eq_zero.mp h12).resolve_left (sub_ne_zero.mpr hne12)
    have hs13 : A * (x₁ + x₃) + B = 0 :=
      (mul_eq_zero.mp h13).resolve_left (sub_ne_zero.mpr hne31.symm)
    have h23 : A * (x₂ - x₃) = 0 := by linear_combination hs12 - hs13
    exact sub_ne_zero.mpr hne32.symm ((mul_eq_zero.mp h23).resolve_left hA)

/-- Lower bound `|SL₂(ZiMod p)| ≥ (1/2) * p^6` for every prime `p ≥ 5`. -/
private lemma card_sl2ZiMod_ge {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    [Fintype (SpecialLinearGroup (Fin 2) (ZiMod p))] :
    (1 / 2 : ℝ) * (p : ℝ) ^ 6 ≤ (Fintype.card (SpecialLinearGroup (Fin 2) (ZiMod p)) : ℝ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let eZi : ZiMod p ≃ ZMod p × ZMod p :=
    { toFun := fun z ↦ (z.re, z.im)
      invFun := fun z ↦ ⟨z.1, z.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let : Fintype (ZiMod p) := Fintype.ofEquiv (ZMod p × ZMod p) eZi.symm
  -- Every triple (z₁, z₂, w₁) with z₁ ∈ (ZiMod p)ˣ gives a unique SL₂ matrix !![z₁, w₁; z₂, w₂]
  let unitsZ : Finset (ZMod p × ZMod p) :=
    (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun z ↦ z.1 ^ 2 + z.2 ^ 2 ≠ 0)
  have hunits_card : p ^ 2 - 2 * p ≤ unitsZ.card := by
    have hbad : ((Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun z ↦ z.1 ^ 2 + z.2 ^ 2 = 0)).card ≤ 2 * p := by
      have hfib : ((Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun z ↦ z.1 ^ 2 + z.2 ^ 2 = 0)).card =
          ∑ a : ZMod p, ((Finset.univ : Finset (ZMod p)).filter
            (fun b ↦ 1 * b ^ 2 + 0 * b + a ^ 2 = 0)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun z _ ↦ ⟨z.1, z.2⟩) ?_ ?_ ?_
        · intro z hz
          have h0 : z.1 ^ 2 + z.2 ^ 2 = 0 := (Finset.mem_filter.mp hz).2
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by linear_combination h0⟩⟩
        · intro x _ y _ h
          exact Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        · rintro ⟨a, b⟩ hab
          have h0 : 1 * b ^ 2 + 0 * b + a ^ 2 = 0 :=
            (Finset.mem_filter.mp (Finset.mem_sigma.mp hab).2).2
          exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linear_combination h0⟩, rfl⟩
      rw [hfib]
      calc ∑ a : ZMod p, ((Finset.univ : Finset (ZMod p)).filter
              (fun b ↦ 1 * b ^ 2 + 0 * b + a ^ 2 = 0)).card
          ≤ ∑ _a : ZMod p, 2 :=
            Finset.sum_le_sum fun a _ ↦ card_zmod_quad_eq_zero_le 1 0 (a ^ 2) (Or.inl one_ne_zero)
        _ = 2 * p := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_comm]
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (ZMod p × ZMod p)))
      (p := fun z ↦ z.1 ^ 2 + z.2 ^ 2 = 0)
    have huniv : (Finset.univ : Finset (ZMod p × ZMod p)).card = p ^ 2 := by
      simp [ZMod.card, sq]
    rw [huniv] at hcomp
    have : unitsZ = (Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun z ↦ ¬ (z.1 ^ 2 + z.2 ^ 2 = 0)) := rfl
    rw [← this] at hcomp
    omega
  -- Map (z₁, z₂, w₁) ∈ unitsZ ×ˢ univ ×ˢ univ into SL₂(ZiMod p) injectively
  let mkSL : (ZMod p × ZMod p) × ZiMod p × ZiMod p → Matrix (Fin 2) (Fin 2) (ZiMod p) :=
    fun t ↦
      let z₁ : ZiMod p := ⟨t.1.1, t.1.2⟩
      let n₁ : ZMod p := (t.1.1 ^ 2 + t.1.2 ^ 2)⁻¹
      let z₁Inv : ZiMod p := ⟨t.1.1 * n₁, -t.1.2 * n₁⟩
      let w₂ : ZiMod p := z₁Inv * (1 + t.2.1 * t.2.2)
      !![z₁, t.2.2; t.2.1, w₂]
  have hdet : ∀ t ∈ unitsZ ×ˢ ((Finset.univ : Finset (ZiMod p)) ×ˢ
      (Finset.univ : Finset (ZiMod p))), (mkSL t).det = 1 := by
    intro t ht
    have hnz : t.1.1 ^ 2 + t.1.2 ^ 2 ≠ 0 :=
      (Finset.mem_filter.mp (Finset.mem_product.mp ht).1).2
    have hinv : (⟨t.1.1, t.1.2⟩ : ZiMod p) * ⟨t.1.1 * (t.1.1 ^ 2 + t.1.2 ^ 2)⁻¹,
        -t.1.2 * (t.1.1 ^ 2 + t.1.2 ^ 2)⁻¹⟩ = 1 := by
      ext
      · change t.1.1 * (t.1.1 * (t.1.1 ^ 2 + t.1.2 ^ 2)⁻¹) -
            t.1.2 * (-t.1.2 * (t.1.1 ^ 2 + t.1.2 ^ 2)⁻¹) = 1
        have : t.1.1 * (t.1.1 * (t.1.1 ^ 2 + t.1.2 ^ 2)⁻¹) -
            t.1.2 * (-t.1.2 * (t.1.1 ^ 2 + t.1.2 ^ 2)⁻¹) =
            (t.1.1 ^ 2 + t.1.2 ^ 2) * (t.1.1 ^ 2 + t.1.2 ^ 2)⁻¹ := by ring
        rw [this, mul_inv_cancel₀ hnz]
      · change t.1.1 * (-t.1.2 * (t.1.1 ^ 2 + t.1.2 ^ 2)⁻¹) +
            t.1.2 * (t.1.1 * (t.1.1 ^ 2 + t.1.2 ^ 2)⁻¹) = 0
        ring
    simp only [mkSL, Matrix.det_fin_two_of]
    calc (⟨t.1.1, t.1.2⟩ : ZiMod p) *
          (⟨t.1.1 * (t.1.1 ^ 2 + t.1.2 ^ 2)⁻¹, -t.1.2 * (t.1.1 ^ 2 + t.1.2 ^ 2)⁻¹⟩ *
            (1 + t.2.1 * t.2.2)) - t.2.2 * t.2.1
        = ((⟨t.1.1, t.1.2⟩ : ZiMod p) *
            ⟨t.1.1 * (t.1.1 ^ 2 + t.1.2 ^ 2)⁻¹, -t.1.2 * (t.1.1 ^ 2 + t.1.2 ^ 2)⁻¹⟩) *
            (1 + t.2.1 * t.2.2) - t.2.2 * t.2.1 := by rw [mul_assoc]
      _ = 1 * (1 + t.2.1 * t.2.2) - t.2.2 * t.2.1 := by rw [hinv]
      _ = 1 := by ring
  have hinj : Set.InjOn mkSL
      ((unitsZ ×ˢ ((Finset.univ : Finset (ZiMod p)) ×ˢ (Finset.univ : Finset (ZiMod p))) :
        Finset _)) := by
    intro t₁ _ t₂ _ heq
    have h00 := congrFun (congrFun heq 0) 0
    have h10 := congrFun (congrFun heq 1) 0
    have h01 := congrFun (congrFun heq 0) 1
    simp only [mkSL, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h10 h01
    have hz1 : t₁.1 = t₂.1 := Prod.ext (congrArg ZiMod.re h00) (congrArg ZiMod.im h00)
    exact Prod.ext hz1 (Prod.ext h10 h01)
  have hcard_le : (unitsZ ×ˢ ((Finset.univ : Finset (ZiMod p)) ×ˢ
      (Finset.univ : Finset (ZiMod p)))).card ≤
      Fintype.card (SpecialLinearGroup (Fin 2) (ZiMod p)) := by
    let S := (unitsZ ×ˢ ((Finset.univ : Finset (ZiMod p)) ×ˢ
      (Finset.univ : Finset (ZiMod p)))).attach
    have hcardS : S.card = (unitsZ ×ˢ ((Finset.univ : Finset (ZiMod p)) ×ˢ
        (Finset.univ : Finset (ZiMod p)))).card := Finset.card_attach
    rw [← hcardS]
    let emb : {t // t ∈ unitsZ ×ˢ ((Finset.univ : Finset (ZiMod p)) ×ˢ
        (Finset.univ : Finset (ZiMod p)))} → SpecialLinearGroup (Fin 2) (ZiMod p) :=
      fun t ↦ ⟨mkSL t.val, hdet t.val t.property⟩
    have hemb_inj : Function.Injective emb := fun a b hab ↦
      Subtype.ext (hinj a.property b.property (congrArg Subtype.val hab))
    exact (Finset.card_image_of_injective S hemb_inj).symm ▸ Finset.card_le_univ _
  have hzi_card : (Finset.univ : Finset (ZiMod p)).card = p ^ 2 := by
    have heq : Fintype.card (ZiMod p) = p ^ 2 := by
      have e : ZiMod p ≃ ZMod p × ZMod p :=
        { toFun := fun z ↦ (z.re, z.im)
          invFun := fun z ↦ ⟨z.1, z.2⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Fintype.card_congr e, Fintype.card_prod, ZMod.card, sq]
    simpa [Finset.card_univ] using heq
  have hprod_card : (unitsZ ×ˢ ((Finset.univ : Finset (ZiMod p)) ×ˢ
      (Finset.univ : Finset (ZiMod p)))).card = unitsZ.card * p ^ 4 := by
    rw [Finset.card_product, Finset.card_product, hzi_card]; ring
  have hcard_nat : (p ^ 2 - 2 * p) * p ^ 4 ≤ Fintype.card (SpecialLinearGroup (Fin 2) (ZiMod p)) :=
    (Nat.mul_le_mul_right (p ^ 4) hunits_card).trans (hprod_card ▸ hcard_le)
  have hcard_real : (((p ^ 2 - 2 * p : ℕ) : ℝ) * (p : ℝ) ^ 4) ≤
      (Fintype.card (SpecialLinearGroup (Fin 2) (ZiMod p)) : ℝ) := by exact_mod_cast hcard_nat
  have h2p_le : 2 * p ≤ p ^ 2 := by nlinarith
  have hsub_real : ((p ^ 2 - 2 * p : ℕ) : ℝ) = (p : ℝ) ^ 2 - 2 * (p : ℝ) := by
    rw [Nat.cast_sub h2p_le]; push_cast; rfl
  rw [hsub_real] at hcard_real
  have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have hp4_nn : (0 : ℝ) ≤ (p : ℝ) ^ 4 := by positivity
  nlinarith

/-- **Prime-Modulus Algebraic Subvariety Bound on `SL₂(ZiMod p)` (`p ≥ 5`)**:
for any nonzero `u, w : Fin 4 → ZMod p` and any `z : ZMod p`,
`#{h ∈ SL₂(ZiMod p) : ⟨u, spinIota0Mod p h *ᵥ w⟩ = z} ≤ (6 / p) * |SL₂(ZiMod p)|`. -/
theorem card_sl2ZiMod_spinIota0_eq_le {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    [Fintype (SpecialLinearGroup (Fin 2) (ZiMod p))]
    (u w : Fin 4 → ZMod p) (hu : u ≠ 0) (hw : w ≠ 0) (z : ZMod p) :
    (((Finset.univ : Finset (SpecialLinearGroup (Fin 2) (ZiMod p))).filter
        (fun h ↦ ∑ i : Fin 4, ∑ j : Fin 4, u i * spinIota0Mod p h.val i j * w j = z)).card : ℝ) ≤
      (6 / (p : ℝ)) * (Fintype.card (SpecialLinearGroup (Fin 2) (ZiMod p)) : ℝ) := by
  have hp2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  -- Step 1: Without loss of generality, w 3 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 (else right-multiply by S)
  suffices hmain : ∀ w' : Fin 4 → ZMod p, (w' 3 ≠ 0 ∨ w' 1 ≠ 0 ∨ w' 2 ≠ 0) →
      (((Finset.univ : Finset (SpecialLinearGroup (Fin 2) (ZiMod p))).filter
          (fun h ↦ ∑ i : Fin 4, ∑ j : Fin 4, u i * spinIota0Mod p h.val i j * w' j = z)).card :
          ℝ) ≤
        (6 / (p : ℝ)) * (Fintype.card (SpecialLinearGroup (Fin 2) (ZiMod p)) : ℝ) by
    by_cases hw' : w 3 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0
    · exact hmain w hw'
    · push Not at hw'
      have hw0 : w 0 ≠ 0 := by
        intro h0; apply hw; ext k; fin_cases k <;> simp [h0, hw'.1, hw'.2.1, hw'.2.2]
      let S : SpecialLinearGroup (Fin 2) (ZiMod p) :=
        ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩
      let w' : Fin 4 → ZMod p := spinIota0Mod p S.val *ᵥ w
      have hw'3 : w' 3 ≠ 0 := by
        have h3 : w' 3 = -w 0 := by
          simp [w', S, spinIota0Mod, dotProduct, Fin.sum_univ_four,
            hw'.1, hw'.2.1, hw'.2.2]
        rw [h3]; exact neg_ne_zero.mpr hw0
      have hcard_eq : ((Finset.univ : Finset (SpecialLinearGroup (Fin 2) (ZiMod p))).filter
            (fun h ↦ ∑ i : Fin 4, ∑ j : Fin 4, u i * spinIota0Mod p h.val i j * w j = z)).card =
          ((Finset.univ : Finset (SpecialLinearGroup (Fin 2) (ZiMod p))).filter
            (fun h ↦ ∑ i : Fin 4, ∑ j : Fin 4,
              u i * spinIota0Mod p h.val i j * w' j = z)).card := by
        refine Finset.card_bij (fun h _ ↦ h * S⁻¹) ?_ ?_ ?_
        · intro h hh
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have heq := (Finset.mem_filter.mp hh).2
          have hmul : spinIota0Mod p (h * S⁻¹).val *ᵥ w' = spinIota0Mod p h.val *ᵥ w := by
            dsimp only [w']
            rw [Matrix.mulVec_mulVec, ← spinIota0Mod_mul, ← Matrix.SpecialLinearGroup.coe_mul,
              inv_mul_cancel_right]
          have hrew : ∀ M : Matrix (Fin 4) (Fin 4) (ZMod p), ∀ v : Fin 4 → ZMod p,
              ∑ i : Fin 4, ∑ j : Fin 4, u i * M i j * v j = ∑ i : Fin 4, u i * (M *ᵥ v) i := by
            intro M v
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
          rw [hrew, hmul, ← hrew]
          exact heq
        · intro h₁ _ h₂ _ hEq; exact mul_right_cancel hEq
        · intro h hh
          refine ⟨h * S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mul_inv_cancel_right h S⟩
          have heq := (Finset.mem_filter.mp hh).2
          have hmul : spinIota0Mod p (h * S).val *ᵥ w = spinIota0Mod p h.val *ᵥ w' := by
            dsimp only [w']
            rw [Matrix.mulVec_mulVec, ← spinIota0Mod_mul, ← Matrix.SpecialLinearGroup.coe_mul]
          have hrew : ∀ M : Matrix (Fin 4) (Fin 4) (ZMod p), ∀ v : Fin 4 → ZMod p,
              ∑ i : Fin 4, ∑ j : Fin 4, u i * M i j * v j = ∑ i : Fin 4, u i * (M *ᵥ v) i := by
            intro M v
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
          rw [hrew, hmul, ← hrew]
          exact heq
      rw [hcard_eq]
      exact hmain w' (Or.inl hw'3)
  intro w' hw'
  -- Step 2: Average over unipotent right-translations U(x, y) = !![1, x + i y; 0, 1]
  let U : ZMod p × ZMod p → SpecialLinearGroup (Fin 2) (ZiMod p) := fun t ↦
    ⟨!![1, ⟨t.1, t.2⟩; 0, 1], by simp [Matrix.det_fin_two_of]⟩
  let P : SpecialLinearGroup (Fin 2) (ZiMod p) → Prop :=
    fun h ↦ ∑ i : Fin 4, ∑ j : Fin 4, u i * spinIota0Mod p h.val i j * w' j = z
  let bad : SpecialLinearGroup (Fin 2) (ZiMod p) → Prop :=
    fun h ↦ ∑ i : Fin 4, u i * spinIota0Mod p h.val i 0 = 0
  -- Double count: p^2 * #{h : P h} = ∑ h, #{t : P (h * U t)}
  have hdouble : p ^ 2 *
      ((Finset.univ : Finset (SpecialLinearGroup (Fin 2) (ZiMod p))).filter P).card =
      ∑ h : SpecialLinearGroup (Fin 2) (ZiMod p),
        ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun t ↦ P (h * U t))).card := by
    have hswap : (∑ h : SpecialLinearGroup (Fin 2) (ZiMod p),
        ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun t ↦ P (h * U t))).card) =
        ∑ t : ZMod p × ZMod p,
          ((Finset.univ : Finset (SpecialLinearGroup (Fin 2) (ZiMod p))).filter
            (fun h ↦ P (h * U t))).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hconst : ∀ t : ZMod p × ZMod p,
        ((Finset.univ : Finset (SpecialLinearGroup (Fin 2) (ZiMod p))).filter
          (fun h ↦ P (h * U t))).card =
        ((Finset.univ : Finset (SpecialLinearGroup (Fin 2) (ZiMod p))).filter P).card := by
      intro t
      refine Finset.card_bij (fun h _ ↦ h * U t) ?_ ?_ ?_
      · intro h hh; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh).2⟩
      · intro h₁ _ h₂ _ hEq; exact mul_right_cancel hEq
      · intro h hh
        exact ⟨h * (U t)⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [mul_assoc] using (Finset.mem_filter.mp hh).2⟩, inv_mul_cancel_right h (U t)⟩
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
      smul_eq_mul, sq]
  -- Step 3: For every good h (¬ bad h), #{t : P (h * U t)} ≤ 2 * p
  have hgood : ∀ h : SpecialLinearGroup (Fin 2) (ZiMod p), ¬ bad h →
      ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun t ↦ P (h * U t))).card ≤ 2 * p := by
    intro h hnbad
    let u' : Fin 4 → ZMod p := fun k ↦ ∑ i : Fin 4, u i * spinIota0Mod p h.val i k
    have hu'0 : u' 0 ≠ 0 := hnbad
    have hpoly : ∀ t : ZMod p × ZMod p,
        P (h * U t) ↔
          (-(u' 0 * w' 3)) * (t.1 ^ 2 + t.2 ^ 2) +
          (u' 0 * w' 1 - 2 * u' 1 * w' 3) * t.1 +
          (u' 0 * w' 2 - 2 * u' 2 * w' 3) * t.2 +
          (u' 0 * w' 0 + u' 1 * w' 1 + u' 2 * w' 2 + u' 3 * w' 3 - z) = 0 := by
      intro t
      dsimp only [P]
      have hmul : spinIota0Mod p (h * U t).val =
          spinIota0Mod p h.val * spinIota0Mod p (U t).val := by
        rw [Matrix.SpecialLinearGroup.coe_mul, spinIota0Mod_mul]
      rw [hmul]
      have hsum_eq : (∑ i : Fin 4, ∑ j : Fin 4,
            u i * (spinIota0Mod p h.val * spinIota0Mod p (U t).val) i j * w' j) =
          ∑ k : Fin 4, ∑ j : Fin 4, u' k * spinIota0Mod p (U t).val k j * w' j := by
        simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [u']
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum_eq]
      have hUt : ∑ k : Fin 4, ∑ j : Fin 4, u' k * spinIota0Mod p (U t).val k j * w' j =
          (-(u' 0 * w' 3)) * (t.1 ^ 2 + t.2 ^ 2) +
          (u' 0 * w' 1 - 2 * u' 1 * w' 3) * t.1 +
          (u' 0 * w' 2 - 2 * u' 2 * w' 3) * t.2 +
          (u' 0 * w' 0 + u' 1 * w' 1 + u' 2 * w' 2 + u' 3 * w' 3) := by
        simp only [U, spinIota0Mod, Fin.sum_univ_four, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        change u' 0 * (1 * 1 + 0 * 0) * w' 0 + u' 0 * (1 * t.1 + 0 * t.2) * w' 1 +
            u' 0 * (1 * t.2 - t.1 * 0) * w' 2 + u' 0 * -(t.1 * t.1 + t.2 * t.2) * w' 3 +
            (u' 1 * (2 * (1 * 0 + 0 * 0)) * w' 0 +
              u' 1 * (t.1 * 0 + 1 * 1 + t.2 * 0 + 0 * 0) * w' 1 +
              u' 1 * (-1 * 0 + 0 * t.2 - t.1 * 0 + 1 * 0) * w' 2 +
              u' 1 * (-2 * (t.1 * 1 + t.2 * 0)) * w' 3) +
            (u' 2 * (2 * (0 * 0 - 1 * 0)) * w' 0 +
              u' 2 * (1 * 0 + 0 * t.2 - t.1 * 0 - 1 * 0) * w' 1 +
              u' 2 * (-t.1 * 0 + 1 * 1 - t.2 * 0 + 0 * 0) * w' 2 +
              u' 2 * (2 * (t.1 * 0 - 1 * t.2)) * w' 3) +
            (u' 3 * -(0 * 0 + 0 * 0) * w' 0 + u' 3 * -(0 * 1 + 0 * 0) * w' 1 +
              u' 3 * (1 * 0 - 0 * 0) * w' 2 + u' 3 * (1 * 1 + 0 * 0) * w' 3) = _
        ring
      rw [hUt]
      exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    set A := -(u' 0 * w' 3)
    set B := u' 0 * w' 1 - 2 * u' 1 * w' 3
    set C := u' 0 * w' 2 - 2 * u' 2 * w' 3
    set D := u' 0 * w' 0 + u' 1 * w' 1 + u' 2 * w' 2 + u' 3 * w' 3 - z
    have hcoeff : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 := by
      rcases hw' with hw3 | hw1 | hw2
      · left; exact neg_ne_zero.mpr (mul_ne_zero hu'0 hw3)
      · by_cases hw3 : w' 3 = 0
        · right; left; dsimp only [B]; rw [hw3, mul_zero, sub_zero]; exact mul_ne_zero hu'0 hw1
        · left; exact neg_ne_zero.mpr (mul_ne_zero hu'0 hw3)
      · by_cases hw3 : w' 3 = 0
        · right; right; dsimp only [C]; rw [hw3, mul_zero, sub_zero]; exact mul_ne_zero hu'0 hw2
        · left; exact neg_ne_zero.mpr (mul_ne_zero hu'0 hw3)
    by_cases hAB : A ≠ 0 ∨ B ≠ 0
    · -- Fiber over t.2: quadratic in t.1
      have hfib : ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun t ↦ P (h * U t))).card =
          ∑ y : ZMod p, ((Finset.univ : Finset (ZMod p)).filter
            (fun x ↦ A * x ^ 2 + B * x + (A * y ^ 2 + C * y + D) = 0)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun t _ ↦ ⟨t.2, t.1⟩) ?_ ?_ ?_
        · intro t ht
          have h0 := (hpoly t).mp (Finset.mem_filter.mp ht).2
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by linear_combination h0⟩⟩
        · intro t₁ _ t₂ _ heq
          exact Prod.ext (eq_of_heq (Sigma.mk.inj_iff.mp heq).2) (congrArg Sigma.fst heq)
        · rintro ⟨y, x⟩ hyx
          have h0 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hyx).2).2
          exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hpoly (x, y)).mpr (by linear_combination h0)⟩, rfl⟩
      rw [hfib]
      calc _ ≤ ∑ _y : ZMod p, 2 :=
            Finset.sum_le_sum fun y _ ↦ card_zmod_quad_eq_zero_le A B _ hAB
        _ = 2 * p := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_comm]
    · -- A = 0, B = 0, C ≠ 0: fiber over t.1, linear in t.2
      have hC : C ≠ 0 := by tauto
      have hfib : ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun t ↦ P (h * U t))).card =
          ∑ x : ZMod p, ((Finset.univ : Finset (ZMod p)).filter
            (fun y ↦ A * y ^ 2 + C * y + (A * x ^ 2 + B * x + D) = 0)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun t _ ↦ ⟨t.1, t.2⟩) ?_ ?_ ?_
        · intro t ht
          have h0 := (hpoly t).mp (Finset.mem_filter.mp ht).2
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by linear_combination h0⟩⟩
        · intro t₁ _ t₂ _ heq
          exact Prod.ext (congrArg Sigma.fst heq) (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
        · rintro ⟨x, y⟩ hxy
          have h0 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hxy).2).2
          exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hpoly (x, y)).mpr (by linear_combination h0)⟩, rfl⟩
      rw [hfib]
      calc _ ≤ ∑ _x : ZMod p, 2 :=
            Finset.sum_le_sum fun x _ ↦ card_zmod_quad_eq_zero_le A C _ (Or.inr hC)
        _ = 2 * p := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_comm]
  -- Step 4: Bound #{h : bad h} ≤ 2 * p^5
  have hbad_card : ((Finset.univ : Finset (SpecialLinearGroup (Fin 2) (ZiMod p))).filter bad).card ≤
      2 * p ^ 5 := by
    -- bad h depends only on first column (a, al, c, ga), which has ≤ p^2 completions
    let col0 : SpecialLinearGroup (Fin 2) (ZiMod p) → (ZMod p × ZMod p) × (ZMod p × ZMod p) :=
      fun h ↦ (((h.val 0 0).re, (h.val 0 0).im), ((h.val 1 0).re, (h.val 1 0).im))
    let Qcol : (ZMod p × ZMod p) × (ZMod p × ZMod p) → Prop := fun v ↦
      u 0 * (v.1.1 ^ 2 + v.1.2 ^ 2) + 2 * u 1 * (v.1.1 * v.2.1 + v.1.2 * v.2.2) +
      2 * u 2 * (v.2.1 * v.1.2 - v.1.1 * v.2.2) - u 3 * (v.2.1 ^ 2 + v.2.2 ^ 2) = 0
    have hbad_eq : ∀ h : SpecialLinearGroup (Fin 2) (ZiMod p), bad h ↔ Qcol (col0 h) := by
      intro h; dsimp only [bad, Qcol, col0, spinIota0Mod]
      simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      change u 0 * ((h.val 0 0).re * (h.val 0 0).re + (h.val 0 0).im * (h.val 0 0).im) +
          u 1 * (2 * ((h.val 0 0).re * (h.val 1 0).re + (h.val 0 0).im * (h.val 1 0).im)) +
          u 2 * (2 * ((h.val 1 0).re * (h.val 0 0).im - (h.val 0 0).re * (h.val 1 0).im)) +
          u 3 * -((h.val 1 0).re * (h.val 1 0).re + (h.val 1 0).im * (h.val 1 0).im) = 0 ↔ _
      constructor <;> intro h0 <;> linear_combination h0
    -- Each fiber of col0 has size ≤ p^2 (two elements with same col0 differ by right-mult by U t)
    have hfiber_le : ∀ v : (ZMod p × ZMod p) × (ZMod p × ZMod p),
        ((Finset.univ : Finset (SpecialLinearGroup (Fin 2) (ZiMod p))).filter
          (fun h ↦ col0 h = v)).card ≤ p ^ 2 := by
      intro v
      by_cases hne : ((Finset.univ : Finset (SpecialLinearGroup (Fin 2) (ZiMod p))).filter
          (fun h ↦ col0 h = v)).Nonempty
      · obtain ⟨h₀, hh₀⟩ := hne
        have hv₀ : col0 h₀ = v := (Finset.mem_filter.mp hh₀).2
        have hsub : (Finset.univ : Finset (SpecialLinearGroup (Fin 2) (ZiMod p))).filter
            (fun h ↦ col0 h = v) ⊆ (Finset.univ : Finset (ZMod p × ZMod p)).image
              (fun t ↦ h₀ * U t) := by
          intro h hh
          have hv : col0 h = col0 h₀ := (Finset.mem_filter.mp hh).2.trans hv₀.symm
          let k := h₀⁻¹ * h
          have hk00 : k.val 0 0 = 1 := by
            have hcol0 : h.val 0 0 = h₀.val 0 0 := by
              ext
              · exact congrArg (fun x ↦ x.1.1) hv
              · exact congrArg (fun x ↦ x.1.2) hv
            have hcol1 : h.val 1 0 = h₀.val 1 0 := by
              ext
              · exact congrArg (fun x ↦ x.2.1) hv
              · exact congrArg (fun x ↦ x.2.2) hv
            have hinv0 := congrFun (congrFun (Matrix.SpecialLinearGroup.coe_mul h₀⁻¹ h₀ ▸
              congrArg Subtype.val (inv_mul_cancel h₀)) 0) 0
            simp only [k, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
              Fin.sum_univ_two] at hinv0 ⊢
            rw [hcol0, hcol1]; exact hinv0
          have hk10 : k.val 1 0 = 0 := by
            have hcol0 : h.val 0 0 = h₀.val 0 0 := by
              ext
              · exact congrArg (fun x ↦ x.1.1) hv
              · exact congrArg (fun x ↦ x.1.2) hv
            have hcol1 : h.val 1 0 = h₀.val 1 0 := by
              ext
              · exact congrArg (fun x ↦ x.2.1) hv
              · exact congrArg (fun x ↦ x.2.2) hv
            have hinv0 := congrFun (congrFun (Matrix.SpecialLinearGroup.coe_mul h₀⁻¹ h₀ ▸
              congrArg Subtype.val (inv_mul_cancel h₀)) 1) 0
            simp only [k, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
              Fin.sum_univ_two] at hinv0 ⊢
            rw [hcol0, hcol1]; exact hinv0
          have hk11 : k.val 1 1 = 1 := by
            have hdetk := k.property
            rw [Matrix.det_fin_two, hk00, hk10] at hdetk
            simpa using hdetk
          rw [Finset.mem_image]
          refine ⟨((k.val 0 1).re, (k.val 0 1).im), Finset.mem_univ _, ?_⟩
          have hkU : U ((k.val 0 1).re, (k.val 0 1).im) = k := by
            apply Subtype.ext; apply Matrix.ext; intro i j
            fin_cases i <;> fin_cases j <;> apply ZiMod.ext <;> simp [U, hk00, hk10, hk11]
          rw [hkU]; simp [k]
        calc _ ≤ ((Finset.univ : Finset (ZMod p × ZMod p)).image (fun t ↦ h₀ * U t)).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset (ZMod p × ZMod p)).card := Finset.card_image_le
          _ = p ^ 2 := by simp [ZMod.card, sq]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    -- Bound #{v ∈ (ZMod p)^4 : Qcol v} ≤ 2 * p^3
    have hQcol_card : ((Finset.univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
        Qcol).card ≤ 2 * p ^ 3 := by
      have hu_ex : u 0 ≠ 0 ∨ u 3 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
        by_contra hall; push Not at hall
        apply hu; ext k; fin_cases k <;> simp [hall.1, hall.2.1, hall.2.2.1, hall.2.2.2]
      by_cases hu0 : u 0 ≠ 0
      · -- Fix (al, c, ga), quadratic in a with leading coeff u 0 ≠ 0
        have hfib : ((Finset.univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
            Qcol).card =
            ∑ w : ZMod p × ZMod p × ZMod p,
              ((Finset.univ : Finset (ZMod p)).filter (fun a ↦
                u 0 * a ^ 2 + (2 * u 1 * w.2.1 - 2 * u 2 * w.2.2) * a +
                (u 0 * w.1 ^ 2 + 2 * u 1 * w.1 * w.2.2 + 2 * u 2 * w.2.1 * w.1 -
                  u 3 * (w.2.1 ^ 2 + w.2.2 ^ 2)) = 0)).card := by
          rw [← Finset.card_sigma]
          refine Finset.card_bij (fun v _ ↦ ⟨(v.1.2, v.2.1, v.2.2), v.1.1⟩) ?_ ?_ ?_
          · intro v hv
            have h0 : Qcol v := (Finset.mem_filter.mp hv).2
            exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by dsimp only [Qcol] at h0; linear_combination h0⟩⟩
          · intro v₁ _ v₂ _ heq
            have h1 := congrArg Sigma.fst heq
            have h2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
            exact Prod.ext (Prod.ext h2 (congrArg Prod.fst h1))
              (Prod.ext (congrArg (fun t ↦ t.2.1) h1) (congrArg (fun t ↦ t.2.2) h1))
          · rintro ⟨⟨al, c, ga⟩, a⟩ hmem
            have h0 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2
            exact ⟨((a, al), (c, ga)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              dsimp only [Qcol]; linear_combination h0⟩, rfl⟩
        rw [hfib]
        calc _ ≤ ∑ _w : ZMod p × ZMod p × ZMod p, 2 :=
              Finset.sum_le_sum fun w _ ↦ card_zmod_quad_eq_zero_le (u 0) _ _ (Or.inl hu0)
          _ = 2 * p ^ 3 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
                ZMod.card, smul_eq_mul]; ring
      · by_cases hu3 : u 3 ≠ 0
        · -- Fix (a, al, ga), quadratic in c with leading coeff -u 3 ≠ 0
          have hfib : ((Finset.univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
              Qcol).card =
              ∑ w : ZMod p × ZMod p × ZMod p,
                ((Finset.univ : Finset (ZMod p)).filter (fun c ↦
                  (-u 3) * c ^ 2 + (2 * u 1 * w.1 + 2 * u 2 * w.2.1) * c +
                  (u 0 * (w.1 ^ 2 + w.2.1 ^ 2) + 2 * u 1 * w.2.1 * w.2.2 -
                    2 * u 2 * w.1 * w.2.2 - u 3 * w.2.2 ^ 2) = 0)).card := by
            rw [← Finset.card_sigma]
            refine Finset.card_bij (fun v _ ↦ ⟨(v.1.1, v.1.2, v.2.2), v.2.1⟩) ?_ ?_ ?_
            · intro v hv
              have h0 : Qcol v := (Finset.mem_filter.mp hv).2
              exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by dsimp only [Qcol] at h0; linear_combination h0⟩⟩
            · intro v₁ _ v₂ _ heq
              have h1 : (v₁.1.1, v₁.1.2, v₁.2.2) = (v₂.1.1, v₂.1.2, v₂.2.2) :=
                congrArg Sigma.fst heq
              have h2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
              exact Prod.ext
                (Prod.ext (congrArg (fun t : ZMod p × ZMod p × ZMod p ↦ t.1) h1)
                  (congrArg (fun t : ZMod p × ZMod p × ZMod p ↦ t.2.1) h1))
                (Prod.ext h2 (congrArg (fun t : ZMod p × ZMod p × ZMod p ↦ t.2.2) h1))
            · rintro ⟨⟨a, al, ga⟩, c⟩ hmem
              have h0 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2
              exact ⟨((a, al), (c, ga)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                dsimp only [Qcol]; linear_combination h0⟩, rfl⟩
          rw [hfib]
          calc _ ≤ ∑ _w : ZMod p × ZMod p × ZMod p, 2 :=
                Finset.sum_le_sum fun w _ ↦
                  card_zmod_quad_eq_zero_le (-u 3) _ _ (Or.inl (neg_ne_zero.mpr hu3))
            _ = 2 * p ^ 3 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
                  ZMod.card, smul_eq_mul]; ring
        · -- u 0 = 0, u 3 = 0, so u 1 ≠ 0 ∨ u 2 ≠ 0: bilinear in (a, al) and (c, ga)!
          push Not at hu0 hu3
          have hu12 : u 1 ≠ 0 ∨ u 2 ≠ 0 := by tauto
          -- Fix (c, ga) and al: linear in a except when coeff = 0 (≤ p pairs (c, ga))
          have hfib : ((Finset.univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
              Qcol).card =
              ∑ cg : ZMod p × ZMod p,
                ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun aa ↦
                  2 * (u 1 * cg.1 - u 2 * cg.2) * aa.1 +
                  2 * (u 1 * cg.2 + u 2 * cg.1) * aa.2 = 0)).card := by
            rw [← Finset.card_sigma]
            refine Finset.card_bij (fun v _ ↦ ⟨v.2, v.1⟩) ?_ ?_ ?_
            · intro v hv
              have h0 : Qcol v := (Finset.mem_filter.mp hv).2
              exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by
                  dsimp only [Qcol] at h0; rw [hu0, hu3] at h0; linear_combination h0⟩⟩
            · intro v₁ _ v₂ _ heq
              exact Prod.ext (eq_of_heq (Sigma.mk.inj_iff.mp heq).2) (congrArg Sigma.fst heq)
            · rintro ⟨cg, aa⟩ hmem
              have h0 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2
              exact ⟨(aa, cg), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                dsimp only [Qcol]; rw [hu0, hu3]; linear_combination h0⟩, rfl⟩
          rw [hfib]
          -- Split on whether 2*(u1*c - u2*ga) = 0
          have hsplit := Finset.sum_filter_add_sum_filter_not
            (s := (Finset.univ : Finset (ZMod p × ZMod p)))
            (p := fun cg ↦ 2 * (u 1 * cg.1 - u 2 * cg.2) = 0)
            (f := fun cg ↦ ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun aa ↦
              2 * (u 1 * cg.1 - u 2 * cg.2) * aa.1 +
              2 * (u 1 * cg.2 + u 2 * cg.1) * aa.2 = 0)).card)
          rw [← hsplit]
          have hbad_cg : ((Finset.univ : Finset (ZMod p × ZMod p)).filter
              (fun cg ↦ 2 * (u 1 * cg.1 - u 2 * cg.2) = 0)).card ≤ p := by
            rcases hu12 with hu1 | hu2
            · have hle : ((Finset.univ : Finset (ZMod p × ZMod p)).filter
                  (fun cg ↦ 2 * (u 1 * cg.1 - u 2 * cg.2) = 0)).card ≤
                  ∑ _g : ZMod p, 1 := by
                have hf : ((Finset.univ : Finset (ZMod p × ZMod p)).filter
                    (fun cg ↦ 2 * (u 1 * cg.1 - u 2 * cg.2) = 0)).card =
                    ∑ g : ZMod p, ((Finset.univ : Finset (ZMod p)).filter
                      (fun c ↦ c = u 2 * g * (u 1)⁻¹)).card := by
                  rw [← Finset.card_sigma]
                  refine Finset.card_bij (fun cg _ ↦ ⟨cg.2, cg.1⟩) ?_ ?_ ?_
                  · intro cg hcg
                    have h0 := (mul_eq_zero.mp (Finset.mem_filter.mp hcg).2).resolve_left hp2
                    have hc : cg.1 = u 2 * cg.2 * (u 1)⁻¹ := by
                      have : u 1 * cg.1 = u 2 * cg.2 := sub_eq_zero.mp h0
                      calc cg.1 = (u 1)⁻¹ * (u 1 * cg.1) := by rw [inv_mul_cancel_left₀ hu1]
                        _ = (u 1)⁻¹ * (u 2 * cg.2) := by rw [this]
                        _ = u 2 * cg.2 * (u 1)⁻¹ := by ring
                    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
                  · intro a _ b _ heq
                    exact Prod.ext (eq_of_heq (Sigma.mk.inj_iff.mp heq).2) (congrArg Sigma.fst heq)
                  · rintro ⟨g, c⟩ hmem
                    have hc : c = u 2 * g * (u 1)⁻¹ :=
                      (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2
                    refine ⟨(c, g), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
                    rw [hc]; field_simp [hu1]; ring
                rw [hf]
                refine Finset.sum_le_sum fun g _ ↦ ?_
                have : (Finset.univ : Finset (ZMod p)).filter (fun c ↦ c = u 2 * g * (u 1)⁻¹) =
                    {u 2 * g * (u 1)⁻¹} := by ext c; simp
                rw [this, Finset.card_singleton]
              simpa [Finset.sum_const, ZMod.card] using hle
            · have hf : ((Finset.univ : Finset (ZMod p × ZMod p)).filter
                  (fun cg ↦ 2 * (u 1 * cg.1 - u 2 * cg.2) = 0)).card =
                  ∑ c : ZMod p, ((Finset.univ : Finset (ZMod p)).filter
                    (fun g ↦ g = u 1 * c * (u 2)⁻¹)).card := by
                rw [← Finset.card_sigma]
                refine Finset.card_bij (fun cg _ ↦ ⟨cg.1, cg.2⟩) ?_ ?_ ?_
                · intro cg hcg
                  have h0 := (mul_eq_zero.mp (Finset.mem_filter.mp hcg).2).resolve_left hp2
                  have hg : cg.2 = u 1 * cg.1 * (u 2)⁻¹ := by
                    have : u 2 * cg.2 = u 1 * cg.1 := (sub_eq_zero.mp h0).symm
                    calc cg.2 = (u 2)⁻¹ * (u 2 * cg.2) := by rw [inv_mul_cancel_left₀ hu2]
                      _ = (u 2)⁻¹ * (u 1 * cg.1) := by rw [this]
                      _ = u 1 * cg.1 * (u 2)⁻¹ := by ring
                  exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩
                · intro a _ b _ heq
                  exact Prod.ext (congrArg Sigma.fst heq) (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
                · rintro ⟨c, g⟩ hmem
                  have hg : g = u 1 * c * (u 2)⁻¹ :=
                    (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2
                  refine ⟨(c, g), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
                  rw [hg]; field_simp [hu2]; ring
              rw [hf]
              calc _ ≤ ∑ _c : ZMod p, 1 := Finset.sum_le_sum fun c _ ↦ by
                    have : (Finset.univ : Finset (ZMod p)).filter (fun g ↦ g = u 1 * c * (u 2)⁻¹) =
                        {u 1 * c * (u 2)⁻¹} := by ext g; simp
                    rw [this, Finset.card_singleton]
                _ = p := by simp [Finset.sum_const, ZMod.card]
          have hpart1 : ∑ cg ∈ (Finset.univ : Finset (ZMod p × ZMod p)).filter
              (fun cg ↦ 2 * (u 1 * cg.1 - u 2 * cg.2) = 0),
              ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun aa ↦
                2 * (u 1 * cg.1 - u 2 * cg.2) * aa.1 +
                2 * (u 1 * cg.2 + u 2 * cg.1) * aa.2 = 0)).card ≤ p ^ 3 := by
            calc _ ≤ ∑ _cg ∈ (Finset.univ : Finset (ZMod p × ZMod p)).filter
                  (fun cg ↦ 2 * (u 1 * cg.1 - u 2 * cg.2) = 0), p ^ 2 :=
                Finset.sum_le_sum fun _ _ ↦
                  (Finset.card_filter_le _ _).trans (by simp [ZMod.card, sq])
              _ ≤ p * p ^ 2 := by
                rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hbad_cg
              _ = p ^ 3 := by ring
          have hpart2 : ∑ cg ∈ (Finset.univ : Finset (ZMod p × ZMod p)).filter
              (fun cg ↦ ¬ (2 * (u 1 * cg.1 - u 2 * cg.2) = 0)),
              ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun aa ↦
                2 * (u 1 * cg.1 - u 2 * cg.2) * aa.1 +
                2 * (u 1 * cg.2 + u 2 * cg.1) * aa.2 = 0)).card ≤ p ^ 3 := by
            have hgood_cg : ∀ cg : ZMod p × ZMod p, 2 * (u 1 * cg.1 - u 2 * cg.2) ≠ 0 →
                ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun aa ↦
                  2 * (u 1 * cg.1 - u 2 * cg.2) * aa.1 +
                  2 * (u 1 * cg.2 + u 2 * cg.1) * aa.2 = 0)).card ≤ p := by
              intro cg hne
              set c₁ := 2 * (u 1 * cg.1 - u 2 * cg.2)
              set c₂ := 2 * (u 1 * cg.2 + u 2 * cg.1)
              have hf : ((Finset.univ : Finset (ZMod p × ZMod p)).filter
                  (fun aa ↦ c₁ * aa.1 + c₂ * aa.2 = 0)).card =
                  ∑ a₂ : ZMod p, ((Finset.univ : Finset (ZMod p)).filter
                    (fun a₁ ↦ a₁ = -(c₂ * a₂) * c₁⁻¹)).card := by
                rw [← Finset.card_sigma]
                refine Finset.card_bij (fun aa _ ↦ ⟨aa.2, aa.1⟩) ?_ ?_ ?_
                · intro aa haa
                  have h0 : c₁ * aa.1 + c₂ * aa.2 = 0 := (Finset.mem_filter.mp haa).2
                  have ha1 : aa.1 = -(c₂ * aa.2) * c₁⁻¹ := by
                    have : c₁ * aa.1 = -(c₂ * aa.2) := eq_neg_of_add_eq_zero_left h0
                    calc aa.1 = c₁⁻¹ * (c₁ * aa.1) := by rw [inv_mul_cancel_left₀ hne]
                      _ = c₁⁻¹ * -(c₂ * aa.2) := by rw [this]
                      _ = -(c₂ * aa.2) * c₁⁻¹ := by ring
                  exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1⟩⟩
                · intro a _ b _ heq
                  exact Prod.ext (eq_of_heq (Sigma.mk.inj_iff.mp heq).2) (congrArg Sigma.fst heq)
                · rintro ⟨a₂, a₁⟩ hmem
                  have ha1 : a₁ = -(c₂ * a₂) * c₁⁻¹ :=
                    (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2
                  refine ⟨(a₁, a₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
                  rw [ha1]; field_simp [hne]; ring
              rw [hf]
              calc _ ≤ ∑ _a₂ : ZMod p, 1 := Finset.sum_le_sum fun a₂ _ ↦ by
                    have : (Finset.univ : Finset (ZMod p)).filter
                        (fun a₁ ↦ a₁ = -(c₂ * a₂) * c₁⁻¹) = {-(c₂ * a₂) * c₁⁻¹} := by ext; simp
                    rw [this, Finset.card_singleton]
                _ = p := by simp [Finset.sum_const, ZMod.card]
            calc _ ≤ ∑ _cg ∈ (Finset.univ : Finset (ZMod p × ZMod p)).filter
                  (fun cg ↦ ¬ (2 * (u 1 * cg.1 - u 2 * cg.2) = 0)), p :=
                Finset.sum_le_sum fun cg hcg ↦ hgood_cg cg (Finset.mem_filter.mp hcg).2
              _ ≤ p ^ 2 * p := by
                rw [Finset.sum_const, smul_eq_mul]
                exact Nat.mul_le_mul_right _
                  ((Finset.card_filter_le _ _).trans (by simp [ZMod.card, sq]))
              _ = p ^ 3 := by ring
          omega
    -- Sum fiber sizes over Qcol
    have hsum_bad : ((Finset.univ : Finset (SpecialLinearGroup (Fin 2) (ZiMod p))).filter
        bad).card =
        ∑ v ∈ (Finset.univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter Qcol,
          ((Finset.univ : Finset (SpecialLinearGroup (Fin 2) (ZiMod p))).filter
            (fun h ↦ col0 h = v)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun h _ ↦ ⟨col0 h, h⟩) ?_ ?_ ?_
      · intro h hh
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hbad_eq h).mp (Finset.mem_filter.mp hh).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      · intro h₁ _ h₂ _ heq; exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      · rintro ⟨v, h⟩ hmem
        have hv := (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).1).2
        have hcol : col0 h = v := (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2
        refine ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbad_eq h).mpr (hcol.symm ▸ hv)⟩, ?_⟩
        ext <;> simp [hcol]
    rw [hsum_bad]
    calc _ ≤ ∑ _v ∈ (Finset.univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter Qcol,
          p ^ 2 := Finset.sum_le_sum fun v _ ↦ hfiber_le v
      _ ≤ (2 * p ^ 3) * p ^ 2 := by
          rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hQcol_card
      _ = 2 * p ^ 5 := by ring
  -- Step 5: Combine double-count bound with |SL₂(ZiMod p)| ≥ (1/2) p^6
  have hsum_bound : p ^ 2 *
      ((Finset.univ : Finset (SpecialLinearGroup (Fin 2) (ZiMod p))).filter P).card ≤
      2 * p ^ 5 * p ^ 2 +
      Fintype.card (SpecialLinearGroup (Fin 2) (ZiMod p)) * (2 * p) := by
    rw [hdouble, ← Finset.sum_filter_add_sum_filter_not (p := bad)]
    have h1 : ∑ h ∈ (Finset.univ : Finset (SpecialLinearGroup (Fin 2) (ZiMod p))).filter bad,
        ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun t ↦ P (h * U t))).card ≤
        2 * p ^ 5 * p ^ 2 := by
      calc _ ≤ ∑ _h ∈ (Finset.univ : Finset (SpecialLinearGroup (Fin 2) (ZiMod p))).filter bad,
            p ^ 2 := Finset.sum_le_sum fun _ _ ↦
              (Finset.card_filter_le _ _).trans (by simp [ZMod.card, sq])
        _ ≤ 2 * p ^ 5 * p ^ 2 := by
            rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hbad_card
    have h2 : ∑ h ∈ (Finset.univ : Finset (SpecialLinearGroup (Fin 2) (ZiMod p))).filter
        (fun h ↦ ¬ bad h),
        ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun t ↦ P (h * U t))).card ≤
        Fintype.card (SpecialLinearGroup (Fin 2) (ZiMod p)) * (2 * p) := by
      calc _ ≤ ∑ _h ∈ (Finset.univ : Finset (SpecialLinearGroup (Fin 2) (ZiMod p))).filter
            (fun h ↦ ¬ bad h), 2 * p :=
            Finset.sum_le_sum fun h hh ↦ hgood h (Finset.mem_filter.mp hh).2
        _ ≤ Fintype.card (SpecialLinearGroup (Fin 2) (ZiMod p)) * (2 * p) := by
            rw [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    exact Nat.add_le_add h1 h2
  have hboundR : (p : ℝ) ^ 2 *
      (((Finset.univ : Finset (SpecialLinearGroup (Fin 2) (ZiMod p))).filter P).card : ℝ) ≤
      2 * (p : ℝ) ^ 7 +
      (Fintype.card (SpecialLinearGroup (Fin 2) (ZiMod p)) : ℝ) * (2 * (p : ℝ)) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hsum_bound
    push_cast at h; linarith
  have hcard_ge := card_sl2ZiMod_ge hp5
  have h2p7 : 2 * (p : ℝ) ^ 7 ≤
      4 * (p : ℝ) * (Fintype.card (SpecialLinearGroup (Fin 2) (ZiMod p)) : ℝ) := by
    nlinarith [hp_pos]
  have hcomb : (p : ℝ) ^ 2 *
      (((Finset.univ : Finset (SpecialLinearGroup (Fin 2) (ZiMod p))).filter P).card : ℝ) ≤
      6 * (p : ℝ) * (Fintype.card (SpecialLinearGroup (Fin 2) (ZiMod p)) : ℝ) := by linarith
  have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  rw [show (6 / (p : ℝ)) * (Fintype.card (SpecialLinearGroup (Fin 2) (ZiMod p)) : ℝ) =
      (6 * (p : ℝ) * (Fintype.card (SpecialLinearGroup (Fin 2) (ZiMod p)) : ℝ)) / (p : ℝ) ^ 2 by
      field_simp]
  exact (le_div_iff₀ hp2_pos).mpr (by linarith)


end Papers.arxiv_1205_4416
