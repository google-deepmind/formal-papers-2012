module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Askour, "Phase deformed magnetic Berezin
   transforms on $\mathbb{C}^{n}$: A formula representing phase deformed magnetic Berezin
   transforms as functions of the magnetic Laplacian on $\mathbb{C}^{n}$", arXiv:1210.7734 (v1),
   https://arxiv.org/abs/1210.7734. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1210_7734.Boundedness

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import PaperLib.Analysis.OrthogonalPolynomials.LaguerreLaplace

/-!
# Laguerre Polynomial Symbol Identity for the Euclidean Berezin Transform (Eq. (1.7))

Proves the pure Laguerre polynomial identity bridging the Fourier transform of the normalized
magnetic Berezin convolution kernel $k_{n,m}$ and the Askour Euclidean Laplacian symbol (eq. (1.7)
of `arXiv:1210.7734v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1210_7734

open Polynomial Finset

private def chooseInt (n : ℕ) (k : ℤ) : ℝ :=
  if 0 ≤ k then (n.choose k.toNat : ℝ) else 0

private lemma chooseInt_zero (n : ℕ) : chooseInt n 0 = 1 := by
  simp [chooseInt]

private lemma chooseInt_of_neg (n : ℕ) {k : ℤ} (hk : k < 0) : chooseInt n k = 0 := by
  simp [chooseInt, not_le.mpr hk]

private lemma chooseInt_succ (n : ℕ) (k : ℤ) :
    chooseInt (n + 1) k = chooseInt n k + chooseInt n (k - 1) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [chooseInt_of_neg _ hk, chooseInt_of_neg _ hk, chooseInt_of_neg _ (by omega)]; ring
  · rw [chooseInt_zero, chooseInt_zero, chooseInt_of_neg _ (by omega)]; ring
  · have hkn : 0 ≤ k - 1 := by omega
    have hto : k.toNat = (k - 1).toNat + 1 := by omega
    simp only [chooseInt, hk.le, hkn, ↓reduceIte, hto, Nat.choose_succ_succ]
    push_cast; ring

private noncomputable def sigmaNat (d m l : ℕ) : ℝ :=
  (-1 : ℝ) ^ l * ∑ i ∈ Finset.range (l + 1),
    (l.choose i : ℝ) * chooseInt (d + m) (m + i - l) * chooseInt (d + m) (m - i)

private lemma sigmaNat_zero (d : ℕ) : sigmaNat d 0 0 = 1 := by
  simp [sigmaNat, chooseInt]

private lemma sigmaNat_eq_zero_of_gt {d m l : ℕ} (hl : 2 * m < l) : sigmaNat d m l = 0 := by
  rw [sigmaNat, Finset.sum_eq_zero]
  · simp
  · intro i _; rcases le_or_gt i m with him | him
    · have hlt : (m : ℤ) + i - l < 0 := by omega
      rw [chooseInt_of_neg _ hlt]; simp
    · have hlt : (m : ℤ) - i < 0 := by omega
      rw [chooseInt_of_neg _ hlt]; simp

private lemma sigmaNat_eq_double_sum (d m : ℕ) (f : ℕ → ℝ) :
    (∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ (a + b) * ((d + m).choose (m - a) : ℝ) *
        ((d + m).choose (m - b) : ℝ) * ((a + b).choose a : ℝ) * f (a + b)) =
      ∑ l ∈ Finset.range (2 * m + 1), sigmaNat d m l * f l := by
  have hterm : ∀ l : ℕ, sigmaNat d m l * f l = ∑ i ∈ Finset.range (l + 1),
      if i ≤ m ∧ l ≤ m + i then (-1 : ℝ) ^ (i + (l - i)) *
        ((d + m).choose (m - i) : ℝ) * ((d + m).choose (m - (l - i)) : ℝ) *
        ((i + (l - i)).choose i : ℝ) * f (i + (l - i)) else 0 := fun l ↦ by
    rw [sigmaNat, mul_right_comm, mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    split_ifs with h
    · have h1 : 0 ≤ (m : ℤ) + i - l := by omega
      have h2 : 0 ≤ (m : ℤ) - i := by omega
      have ht1 : ((m : ℤ) + i - l).toNat = m - (l - i) := by omega
      have ht2 : ((m : ℤ) - i).toNat = m - i := by omega
      simp only [chooseInt, h1, h2, ↓reduceIte, ht1, ht2, Nat.add_sub_of_le hil]; ring
    · rcases not_and_or.mp h with hnot | hnot
      · have hlt : (m : ℤ) - i < 0 := by omega
        rw [chooseInt_of_neg _ hlt]; ring
      · have hlt : (m : ℤ) + i - l < 0 := by omega
        rw [chooseInt_of_neg _ hlt]; ring
  simp_rw [hterm]
  let g : ℕ → ℕ → ℝ := fun a b ↦
    (-1 : ℝ) ^ (a + b) * ((d + m).choose (m - a) : ℝ) *
      ((d + m).choose (m - b) : ℝ) * ((a + b).choose a : ℝ) * f (a + b)
  change ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), g a b =
    ∑ l ∈ Finset.range (2 * m + 1), ∑ i ∈ Finset.range (l + 1),
      if i ≤ m ∧ l ≤ m + i then g i (l - i) else 0
  have hL : ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), g a b =
      ∑ p ∈ (Finset.range (m + 1)).sigma (fun _ ↦ Finset.range (m + 1)), g p.1 p.2 :=
    (Finset.sum_sigma (Finset.range (m + 1)) (fun _ ↦ Finset.range (m + 1))
      fun p ↦ g p.1 p.2).symm
  have hR : (∑ l ∈ Finset.range (2 * m + 1), ∑ i ∈ Finset.range (l + 1),
      if i ≤ m ∧ l ≤ m + i then g i (l - i) else 0) =
      ∑ q ∈ (Finset.range (2 * m + 1)).sigma (fun l ↦
        (Finset.range (l + 1)).filter (fun i ↦ i ≤ m ∧ l ≤ m + i)), g q.2 (q.1 - q.2) := by
    simp_rw [← Finset.sum_filter]
    exact (Finset.sum_sigma (Finset.range (2 * m + 1))
      (fun l ↦ (Finset.range (l + 1)).filter (fun i ↦ i ≤ m ∧ l ≤ m + i))
      fun q ↦ g q.2 (q.1 - q.2)).symm
  rw [hL, hR]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro ⟨a, b⟩ hab
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hab ⊢
    exact ⟨by omega, ⟨by omega, by omega, by omega⟩⟩
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    have hfst : a₁ + b₁ = a₂ + b₂ := congrArg Sigma.fst heq
    have hsnd : a₁ = a₂ := by
      have := congrArg Sigma.snd heq; simpa using this
    exact Sigma.ext hsnd (by simp [show b₁ = b₂ by omega])
  · rintro ⟨l, i⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hq
    refine ⟨⟨i, l - i⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le hq.2.2.1, by omega⟩
    · exact Sigma.ext (Nat.add_sub_of_le (Nat.lt_succ_iff.mp hq.2.1)) (by simp)
  · intro ⟨a, b⟩ _; simp

private lemma choose_add_sub_cancel_binom (A B r : ℕ) :
    (B.choose r : ℤ) = ∑ c ∈ Finset.range (A + 1),
      if c ≤ r then (-1 : ℤ) ^ c * (A.choose c : ℤ) * ((A + B - c).choose (r - c) : ℤ)
      else 0 := by
  let P : Polynomial ℤ := 1 + Polynomial.X
  have hpoly : (P - Polynomial.X) ^ A * P ^ B = P ^ B := by
    have : P - Polynomial.X = 1 := by simp [P]
    rw [this, one_pow, one_mul]
  rw [sub_eq_neg_add, add_pow] at hpoly
  have hcoeff := congrArg (fun q : Polynomial ℤ ↦ q.coeff r) hpoly
  rw [Finset.sum_mul, Polynomial.finsetSum_coeff] at hcoeff
  have hpr : (P ^ B).coeff r = (B.choose r : ℤ) := by
    simpa [P, add_comm 1 Polynomial.X] using (Polynomial.coeff_X_add_one_pow ℤ B r)
  rw [hpr] at hcoeff
  refine hcoeff.symm.trans (Finset.sum_congr rfl fun c hc ↦ ?_)
  have hcA : c ≤ A := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  have hmul : ((-Polynomial.X) ^ c * P ^ (A - c) * (A.choose c : Polynomial ℤ)) * P ^ B =
      Polynomial.C ((-1 : ℤ) ^ c * (A.choose c : ℤ)) * (Polynomial.X ^ c * P ^ (A + B - c)) := by
    rw [neg_pow, show A + B - c = A - c + B by omega, pow_add]
    simp only [map_mul, map_pow, map_neg, map_one, Polynomial.C_eq_natCast]
    ring
  rw [hmul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  split_ifs with hcr
  · have hc_pow := Polynomial.coeff_X_add_one_pow ℤ (A + B - c) (r - c)
    rw [add_comm Polynomial.X 1] at hc_pow; change ((P ^ (A + B - c)).coeff (r - c)) = _ at hc_pow
    rw [hc_pow]
  · simp

private lemma sum_neg_one_pow_choose_mul_add_choose (M b : ℕ) :
    ∑ a ∈ Finset.range (M + 1), (-1 : ℤ) ^ a * (M.choose a : ℤ) * ((a + b).choose b : ℤ) =
      (-1 : ℤ) ^ M * (b.choose M : ℤ) := by
  have hvan : ∀ a : ℕ, ((a + b).choose b : ℤ) =
      ∑ k ∈ Finset.range (b + 1), (a.choose k : ℤ) * (b.choose (b - k) : ℤ) := fun a ↦ by
    rw [Nat.add_choose_eq]; push_cast
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ (a.choose x : ℤ) * (b.choose y : ℤ)) b
  simp_rw [hvan, Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.range (b + 1),
      ∑ a ∈ Finset.range (M + 1),
        (-1 : ℤ) ^ a * (M.choose a : ℤ) * ((a.choose k : ℤ) * (b.choose (b - k) : ℤ)) =
      if k = M then (-1 : ℤ) ^ M * (b.choose (b - M) : ℤ) else 0 := fun k _ ↦ by
    by_cases hkM : k ≤ M
    · have hswap : ∑ a ∈ Finset.range (M + 1),
          (-1 : ℤ) ^ a * (M.choose a : ℤ) * ((a.choose k : ℤ) * (b.choose (b - k) : ℤ)) =
          ((-1 : ℤ) ^ k * (M.choose k : ℤ) * (b.choose (b - k) : ℤ)) *
            ∑ j ∈ Finset.range (M - k + 1), (-1 : ℤ) ^ j * ((M - k).choose j : ℤ) := by
        rw [Finset.mul_sum]
        have hsplit : ∑ a ∈ Finset.range (M + 1),
            (-1 : ℤ) ^ a * (M.choose a : ℤ) * ((a.choose k : ℤ) * (b.choose (b - k) : ℤ)) =
            ∑ a ∈ Finset.Ico k (M + 1),
              (-1 : ℤ) ^ a * (M.choose a : ℤ) * ((a.choose k : ℤ) * (b.choose (b - k) : ℤ)) := by
          symm; refine Finset.sum_subset
            (fun _ hx ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2) fun a ha hnot ↦ ?_
          simp only [Finset.mem_range] at ha; simp only [Finset.mem_Ico, not_and] at hnot
          have hak : a < k := lt_of_not_ge fun hka ↦ (hnot hka) ha
          rw [Nat.choose_eq_zero_of_lt hak]; simp
        rw [hsplit, Finset.sum_Ico_eq_sum_range, show M + 1 - k = M - k + 1 by omega]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjM : j ≤ M - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hmul := Nat.choose_mul (n := M) (k := j + k) (s := k) (by omega)
        rw [show j + k - k = j by omega, add_comm j k] at hmul
        have hz := congrArg (Nat.cast (R := ℤ)) hmul; push_cast at hz
        rw [show (-1 : ℤ) ^ (k + j) = (-1 : ℤ) ^ k * (-1 : ℤ) ^ j by rw [pow_add]]
        linear_combination (b.choose (b - k) : ℤ) * (-1 : ℤ) ^ k * (-1 : ℤ) ^ j * hz
      rw [hswap]
      by_cases heq : k = M
      · subst heq; simp
      · have hne : M - k ≠ 0 := by omega
        have h0 : ∑ j ∈ Finset.range (M - k + 1), (-1 : ℤ) ^ j * ((M - k).choose j : ℤ) = 0 := by
          simpa [hne] using Int.alternating_sum_range_choose (n := M - k)
        rw [h0, mul_zero, ite_eq_right heq]
    · have hkgt : M < k := lt_of_not_ge hkM
      rw [ite_eq_right hkgt.ne', Finset.sum_eq_zero]
      intro a ha
      have haM : a < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) hkgt
      rw [Nat.choose_eq_zero_of_lt haM]; simp
  rw [Finset.sum_congr rfl hinner]
  by_cases hMb : M ≤ b
  · rw [Finset.sum_ite_eq']
    simp [Nat.lt_succ_of_le hMb, Nat.choose_symm hMb]
  · rw [Finset.sum_eq_zero fun k hk ↦ ite_eq_right (by simp only [Finset.mem_range] at hk; omega),
      Nat.choose_eq_zero_of_lt (lt_of_not_ge hMb)]; simp

private lemma choose_sq_mul_choose_sum_eq (m r : ℕ) :
    ∑ c ∈ Finset.range (m + 1),
      (m.choose c : ℤ) ^ 2 * (if 2 * c ≤ r then ((2 * m - 2 * c).choose (r - 2 * c) : ℤ) else 0) =
      ∑ p ∈ Finset.range (r + 1),
        (r.choose p : ℤ) * (m.choose p : ℤ) * (m.choose (r - p) : ℤ) := by
  let R := Polynomial ℤ
  let X_R : Polynomial R := Polynomial.C Polynomial.X
  let L1 : Polynomial R := Polynomial.C (1 + Polynomial.X) + Polynomial.X * X_R
  let L2 : Polynomial R := Polynomial.X * Polynomial.C (1 + Polynomial.X) + X_R
  let R1 : Polynomial R := 1 + (1 + Polynomial.X) * X_R
  let R2 : Polynomial R := Polynomial.X + (1 + Polynomial.X) * X_R
  have hid : L1 ^ m * L2 ^ m = R1 ^ m * R2 ^ m := by
    have h1 : L1 = R1 := by dsimp [L1, R1, X_R]; simp only [map_add, map_one]; ring
    have h2 : L2 = R2 := by dsimp [L2, R2, X_R]; simp only [map_add, map_one]; ring
    rw [h1, h2]
  have hLHS : (L1 ^ m * L2 ^ m).coeff m = ∑ c ∈ Finset.range (m + 1),
      (m.choose c : R) ^ 2 * (Polynomial.X ^ (2 * c) * (1 + Polynomial.X) ^ (2 * m - 2 * c)) := by
    rw [show L1 = Polynomial.C Polynomial.X * Polynomial.X + Polynomial.C (1 + Polynomial.X) by
        dsimp [L1, X_R]; ring,
      show L2 = Polynomial.C (1 + Polynomial.X) * Polynomial.X + Polynomial.C Polynomial.X from by
        dsimp [L2, X_R]; ring,
      add_pow, add_pow, Finset.sum_mul]
    simp_rw [Finset.mul_sum]; rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.finsetSum_coeff]
    have hterm : ∀ c ∈ Finset.range (m + 1), ∑ d ∈ Finset.range (m + 1),
        (((Polynomial.C Polynomial.X * Polynomial.X) ^ c *
            Polynomial.C (1 + Polynomial.X) ^ (m - c) * (m.choose c : Polynomial R)) *
          ((Polynomial.C (1 + Polynomial.X) * Polynomial.X) ^ d *
            Polynomial.C Polynomial.X ^ (m - d) * (m.choose d : Polynomial R))).coeff m =
        (m.choose c : R) ^ 2 * (Polynomial.X ^ (2 * c) * (1 + Polynomial.X) ^ (2 * m - 2 * c)) := by
      intro c hc; have hcm : c ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
      have hsub : ∀ d ∈ Finset.range (m + 1),
          (((Polynomial.C Polynomial.X * Polynomial.X) ^ c *
              Polynomial.C (1 + Polynomial.X) ^ (m - c) * (m.choose c : Polynomial R)) *
            ((Polynomial.C (1 + Polynomial.X) * Polynomial.X) ^ d *
              Polynomial.C Polynomial.X ^ (m - d) * (m.choose d : Polynomial R))).coeff m =
          if d = m - c then (m.choose c : R) ^ 2 *
            (Polynomial.X ^ (2 * c) * (1 + Polynomial.X) ^ (2 * m - 2 * c)) else 0 := by
        intro d hd; have hdm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        have hprod : ((Polynomial.C Polynomial.X * Polynomial.X) ^ c *
              Polynomial.C (1 + Polynomial.X) ^ (m - c) * (m.choose c : Polynomial R)) *
            ((Polynomial.C (1 + Polynomial.X) * Polynomial.X) ^ d *
              Polynomial.C Polynomial.X ^ (m - d) * (m.choose d : Polynomial R)) =
            Polynomial.C ((m.choose c : R) * (m.choose d : R) *
              (Polynomial.X ^ (c + (m - d)) * (1 + Polynomial.X) ^ ((m - c) + d))) *
              Polynomial.X ^ (c + d) := by
          simp only [map_mul, map_pow, Polynomial.C_eq_natCast, mul_pow, pow_add]
          ring
        rw [hprod, Polynomial.coeff_C_mul_X_pow]
        split_ifs with heq heq2
        · have hdc : d = m - c := by omega
          subst hdc; rw [Nat.choose_symm hcm, show c + (m - (m - c)) = 2 * c by omega,
            show (m - c) + (m - c) = 2 * m - 2 * c by omega]; ring
        · omega
        · omega
        · rfl
      rw [Finset.sum_congr rfl hsub, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_range.mpr (by omega))]
    exact Finset.sum_congr rfl hterm
  have hRHS : (R1 ^ m * R2 ^ m).coeff m = ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m + 1),
      (m.choose p : R) * (m.choose q : R) * ((p + q).choose q : R) * Polynomial.X ^ (p + q) := by
    rw [show R1 = Polynomial.C Polynomial.X * (1 + Polynomial.X) + 1 from by dsimp [R1, X_R]; ring,
      show R2 = Polynomial.C Polynomial.X * (1 + Polynomial.X) + Polynomial.X from by
        dsimp [R2, X_R]; ring,
      add_pow, add_pow, Finset.sum_mul]
    simp_rw [Finset.mul_sum]; rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have hprod : ((Polynomial.C Polynomial.X * (1 + Polynomial.X)) ^ p * 1 ^ (m - p) *
          (m.choose p : Polynomial R)) *
        ((Polynomial.C Polynomial.X * (1 + Polynomial.X)) ^ q * Polynomial.X ^ (m - q) *
          (m.choose q : Polynomial R)) =
        Polynomial.C ((m.choose p : R) * (m.choose q : R) * Polynomial.X ^ (p + q)) *
          (Polynomial.X ^ (m - q) * (1 + Polynomial.X) ^ (p + q)) := by
      simp only [one_pow, mul_one, map_mul, map_pow, Polynomial.C_eq_natCast, mul_pow, pow_add]
      ring
    rw [hprod, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with hle
    · have hc := Polynomial.coeff_X_add_one_pow R (p + q) q; rw [add_comm Polynomial.X 1] at hc
      rw [show m - (m - q) = q by omega, hc]; ring
    · exfalso; exact hle (by omega)
  have hpoly_eq : ∑ c ∈ Finset.range (m + 1),
      (m.choose c : R) ^ 2 * (Polynomial.X ^ (2 * c) * (1 + Polynomial.X) ^ (2 * m - 2 * c)) =
      ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m + 1),
        (m.choose p : R) * (m.choose q : R) * ((p + q).choose q : R) * Polynomial.X ^ (p + q) := by
    rw [← hLHS, ← hRHS, hid]
  have hcr := congrArg (fun g : Polynomial ℤ ↦ g.coeff r) hpoly_eq
  rw [Polynomial.finsetSum_coeff] at hcr
  have hlhs_r : ∑ c ∈ Finset.range (m + 1),
      (((m.choose c : R) ^ 2 *
        (Polynomial.X ^ (2 * c) * (1 + Polynomial.X) ^ (2 * m - 2 * c)) : Polynomial ℤ)).coeff r =
      ∑ c ∈ Finset.range (m + 1),
        (m.choose c : ℤ) ^ 2 *
          (if 2 * c ≤ r then ((2 * m - 2 * c).choose (r - 2 * c) : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [show (m.choose c : R) ^ 2 = Polynomial.C ((m.choose c : ℤ) ^ 2) by simp,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with hcr'
    · have := Polynomial.coeff_X_add_one_pow ℤ (2 * m - 2 * c) (r - 2 * c)
      rw [add_comm Polynomial.X 1] at this; rw [this]
    · simp
  have hrhs_c : (∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m + 1),
      ((m.choose p : R) * (m.choose q : R) * ((p + q).choose q : R) * Polynomial.X ^ (p + q) :
        Polynomial ℤ)).coeff r =
      ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m + 1),
        (((m.choose p : R) * (m.choose q : R) * ((p + q).choose q : R) *
          Polynomial.X ^ (p + q) : Polynomial ℤ)).coeff r := by
    rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun _ _ ↦ Polynomial.finsetSum_coeff _ _ _
  rw [hlhs_r, hrhs_c] at hcr
  rw [hcr]; symm
  have hrhs_r : ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m + 1),
      (((m.choose p : R) * (m.choose q : R) *
          ((p + q).choose q : R) * Polynomial.X ^ (p + q) : Polynomial ℤ)).coeff r =
      ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m + 1),
        if p + q = r then (m.choose p : ℤ) * (m.choose q : ℤ) * ((p + q).choose q : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [show (m.choose p : R) * (m.choose q : R) * ((p + q).choose q : R) =
        Polynomial.C ((m.choose p : ℤ) * (m.choose q : ℤ) * ((p + q).choose q : ℤ)) by
      simp, Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> first | rfl | (exfalso; omega)
  rw [hrhs_r]
  have hcond : ∑ p ∈ Finset.range (r + 1),
      (r.choose p : ℤ) * (m.choose p : ℤ) * (m.choose (r - p) : ℤ) =
      ∑ p ∈ Finset.range (m + 1),
        if p ≤ r then (r.choose p : ℤ) * (m.choose p : ℤ) * (m.choose (r - p) : ℤ) else 0 := by
    have hr1 : ∑ p ∈ Finset.range (r + 1),
        (r.choose p : ℤ) * (m.choose p : ℤ) * (m.choose (r - p) : ℤ) =
        ∑ p ∈ Finset.range (max r m + 1),
          if p ≤ r then (r.choose p : ℤ) * (m.choose p : ℤ) * (m.choose (r - p) : ℤ) else 0 := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext x; simp only [Finset.mem_range, Finset.mem_filter]; omega
    have hm1 : ∑ p ∈ Finset.range (m + 1),
        (if p ≤ r then (r.choose p : ℤ) * (m.choose p : ℤ) * (m.choose (r - p) : ℤ) else 0) =
        ∑ p ∈ Finset.range (max r m + 1),
          if p ≤ r then (r.choose p : ℤ) * (m.choose p : ℤ) * (m.choose (r - p) : ℤ) else 0 := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun p _ hnot ↦ ?_
      simp only [Finset.mem_range, not_lt] at hnot; split_ifs with hpr
      · rw [Nat.choose_eq_zero_of_lt (by omega : m < p)]; simp
      · rfl
    rw [hr1, hm1]
  rw [hcond]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h1 : ∀ q ∈ Finset.range (m + 1),
      (if p + q = r then (m.choose p : ℤ) * (m.choose q : ℤ) * ((p + q).choose q : ℤ) else 0) =
      if q = r - p ∧ p ≤ r then (m.choose p : ℤ) * (m.choose q : ℤ) * ((p + q).choose q : ℤ)
      else 0 := fun q _ ↦ by split_ifs <;> omega
  rw [Finset.sum_congr rfl h1]
  by_cases hpr : p ≤ r
  · by_cases hrpm : r - p ≤ m
    · rw [Finset.sum_eq_single (r - p)]
      · simp only [hpr, ↓reduceIte, and_self, Nat.add_sub_of_le hpr]
        rw [Nat.choose_symm hpr]; ring
      · intro q _ hne; simp [hne]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
    · simp only [hpr, ↓reduceIte, Nat.choose_eq_zero_of_lt (by omega : m < r - p), Nat.cast_zero,
        mul_zero]
      symm; rw [Finset.sum_eq_zero]; intro q hq
      have hq' : q ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      simp only [and_true, ite_eq_right_iff]; intro h; exact absurd (h ▸ hq') hrpm
  · simp only [hpr, and_false, ↓reduceIte, Finset.sum_const_zero]

private lemma sigmaNat_zero_eval_eq (m : ℕ) (x : ℝ) :
    ∑ l ∈ Finset.range (2 * m + 1), sigmaNat 0 m l * (Polynomial.genLaguerre ℝ 0 l).eval x =
      ((Polynomial.genLaguerre ℝ 0 m).eval x) ^ 2 := by
  rw [← sigmaNat_eq_double_sum]
  have hL : ∀ k : ℕ, (Polynomial.genLaguerre ℝ 0 k).eval x =
      ∑ r ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ r * (k.choose r : ℝ)) * (x ^ r / (r.factorial : ℝ)) := by
    intro k; rw [Polynomial.genLaguerre_def, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      zero_add, Ring.choose_natCast, Nat.choose_symm hrk]; ring
  simp_rw [hL]
  have hLHS : ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ (a + b) * ((0 + m).choose (m - a) : ℝ) * ((0 + m).choose (m - b) : ℝ) *
        ((a + b).choose a : ℝ) *
        ∑ r ∈ Finset.range (a + b + 1), ((-1 : ℝ) ^ r * ((a + b).choose r : ℝ)) *
          (x ^ r / (r.factorial : ℝ)) =
      ∑ r ∈ Finset.range (2 * m + 1),
        (((-1 : ℝ) ^ r *
          ((∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
            (-1 : ℤ) ^ (a + b) * (m.choose a : ℤ) * (m.choose b : ℤ) *
              ((a + b).choose a : ℤ) * ((a + b).choose r : ℤ) : ℤ) : ℝ)) *
          (x ^ r / (r.factorial : ℝ))) := by
    have hexpand : ∀ a b : ℕ, a ≤ m → b ≤ m →
        ∑ r ∈ Finset.range (a + b + 1), ((-1 : ℝ) ^ r * ((a + b).choose r : ℝ)) *
          (x ^ r / (r.factorial : ℝ)) =
        ∑ r ∈ Finset.range (2 * m + 1), ((-1 : ℝ) ^ r * ((a + b).choose r : ℝ)) *
          (x ^ r / (r.factorial : ℝ)) := fun a b ha hb ↦ by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hnot ↦ ?_
      simp only [Finset.mem_range, not_lt] at hnot
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    calc ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (a + b) * ((0 + m).choose (m - a) : ℝ) * ((0 + m).choose (m - b) : ℝ) *
            ((a + b).choose a : ℝ) *
            ∑ r ∈ Finset.range (a + b + 1), ((-1 : ℝ) ^ r * ((a + b).choose r : ℝ)) *
              (x ^ r / (r.factorial : ℝ))
        = ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (2 * m + 1),
            (-1 : ℝ) ^ (a + b) * (m.choose a : ℝ) * (m.choose b : ℝ) *
              ((a + b).choose a : ℝ) * (((-1 : ℝ) ^ r * ((a + b).choose r : ℝ)) *
                (x ^ r / (r.factorial : ℝ))) := by
          refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
          have ham := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have hbm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
          rw [zero_add, Nat.choose_symm ham, Nat.choose_symm hbm, hexpand a b ham hbm,
            Finset.mul_sum]
      _ = _ := by
          simp_rw [Finset.sum_comm (s := Finset.range (m + 1)) (t := Finset.range (2 * m + 1))]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          push_cast; simp_rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hRHS : ((Polynomial.genLaguerre ℝ 0 m).eval x) ^ 2 =
      ∑ r ∈ Finset.range (2 * m + 1),
        (((-1 : ℝ) ^ r *
          ((∑ p ∈ Finset.range (r + 1),
            (r.choose p : ℤ) * (m.choose p : ℤ) * (m.choose (r - p) : ℤ) : ℤ) : ℝ)) *
          (x ^ r / (r.factorial : ℝ))) := by
    rw [hL m, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hcoeff : ∀ r ∈ Finset.range (2 * m + 1),
        (((-1 : ℝ) ^ r *
          ((∑ p ∈ Finset.range (r + 1),
            (r.choose p : ℤ) * (m.choose p : ℤ) * (m.choose (r - p) : ℤ) : ℤ) : ℝ)) *
          (x ^ r / (r.factorial : ℝ))) =
        ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m + 1),
          if p + q = r then (((-1 : ℝ) ^ p * (m.choose p : ℝ)) * (x ^ p / (p.factorial : ℝ))) *
            (((-1 : ℝ) ^ q * (m.choose q : ℝ)) * (x ^ q / (q.factorial : ℝ))) else 0 := by
      intro r _
      have hterm : ∀ p q : ℕ, p + q = r →
          (((-1 : ℝ) ^ p * (m.choose p : ℝ)) * (x ^ p / (p.factorial : ℝ))) *
            (((-1 : ℝ) ^ q * (m.choose q : ℝ)) * (x ^ q / (q.factorial : ℝ))) =
          (-1 : ℝ) ^ r * ((r.choose p : ℝ) * (m.choose p : ℝ) * (m.choose (r - p) : ℝ)) *
            (x ^ r / (r.factorial : ℝ)) := fun p q hpq ↦ by
        subst hpq
        have hch : (p + q).factorial = p.factorial * q.factorial * (p + q).choose p := by
          have hcm := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p q)
          rw [Nat.add_sub_cancel_left] at hcm; linarith
        have hrf : ((p + q).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (p + q).factorial_ne_zero
        have hpf : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
        have hqf : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.factorial_ne_zero
        rw [show p + q - p = q by omega, pow_add, pow_add]
        have hchR := congrArg (Nat.cast (R := ℝ)) hch; push_cast at hchR
        field_simp [hrf, hpf, hqf]; rw [hchR]; ring
      have hsplit : ∀ p ∈ Finset.range (m + 1),
          (∑ q ∈ Finset.range (m + 1),
            if p + q = r then (((-1 : ℝ) ^ p * (m.choose p : ℝ)) * (x ^ p / (p.factorial : ℝ))) *
              (((-1 : ℝ) ^ q * (m.choose q : ℝ)) * (x ^ q / (q.factorial : ℝ))) else 0) =
          if p ≤ r then (-1 : ℝ) ^ r * ((r.choose p : ℝ) * (m.choose p : ℝ) *
            (m.choose (r - p) : ℝ)) * (x ^ r / (r.factorial : ℝ)) else 0 := fun p _ ↦ by
        by_cases hpr : p ≤ r
        · by_cases hrpm : r - p ≤ m
          · rw [Finset.sum_eq_single (r - p)]
            · rw [ite_eq_left (Nat.add_sub_of_le hpr), ite_eq_left hpr]
              exact hterm p (r - p) (Nat.add_sub_of_le hpr)
            · intro q _ hne; rw [ite_eq_right (by omega)]
            · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
          · rw [ite_eq_left hpr, Nat.choose_eq_zero_of_lt (lt_of_not_ge hrpm), Finset.sum_eq_zero]
            · simp
            · intro q hq; rw [ite_eq_right (by
                have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq); omega)]
        · rw [ite_eq_right hpr, Finset.sum_eq_zero]; intro q _; rw [ite_eq_right (by omega)]
      rw [Finset.sum_congr rfl hsplit]; push_cast
      have hpull : ∀ p : ℕ, (if p ≤ r then (-1 : ℝ) ^ r * ((r.choose p : ℝ) *
          (m.choose p : ℝ) * (m.choose (r - p) : ℝ)) * (x ^ r / (r.factorial : ℝ)) else 0) =
          ((-1 : ℝ) ^ r * (if p ≤ r then (r.choose p : ℝ) * (m.choose p : ℝ) *
            (m.choose (r - p) : ℝ) else 0)) * (x ^ r / (r.factorial : ℝ)) := fun p ↦ by
        split_ifs <;> ring
      simp_rw [hpull, ← Finset.sum_mul, ← Finset.mul_sum]
      congr 1; congr 1
      have hsub1 : ∑ p ∈ Finset.range (r + 1),
          (r.choose p : ℝ) * (m.choose p : ℝ) * (m.choose (r - p) : ℝ) =
          ∑ p ∈ Finset.range (max r m + 1),
            if p ≤ r then (r.choose p : ℝ) * (m.choose p : ℝ) * (m.choose (r - p) : ℝ) else 0 := by
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext p; simp only [Finset.mem_range, Finset.mem_filter]; omega
      have hsub2 : ∑ p ∈ Finset.range (m + 1),
          (if p ≤ r then (r.choose p : ℝ) * (m.choose p : ℝ) * (m.choose (r - p) : ℝ) else 0) =
          ∑ p ∈ Finset.range (max r m + 1),
            if p ≤ r then (r.choose p : ℝ) * (m.choose p : ℝ) * (m.choose (r - p) : ℝ) else 0 := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun p _ hnot ↦ ?_
        simp only [Finset.mem_range, not_lt] at hnot; split_ifs with hpr
        · have hmp : m < p := hnot; rw [Nat.choose_eq_zero_of_lt hmp]; simp
        · rfl
      rw [hsub1, hsub2]
    rw [Finset.sum_congr rfl hcoeff]
    simp_rw [Finset.sum_comm (s := Finset.range (2 * m + 1)) (t := Finset.range (m + 1))]
    refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
    have hpm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hqm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have hcond : ∀ r' : ℕ,
        (if p + q = r' then (((-1 : ℝ) ^ p * (m.choose p : ℝ)) * (x ^ p / (p.factorial : ℝ))) *
            (((-1 : ℝ) ^ q * (m.choose q : ℝ)) * (x ^ q / (q.factorial : ℝ))) else 0) =
          if r' = p + q then (((-1 : ℝ) ^ p * (m.choose p : ℝ)) * (x ^ p / (p.factorial : ℝ))) *
            (((-1 : ℝ) ^ q * (m.choose q : ℝ)) * (x ^ q / (q.factorial : ℝ))) else 0 :=
      fun r' ↦ by simp_rw [eq_comm]
    rw [Finset.sum_congr rfl fun r' _ ↦ hcond r', Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_range.mpr (by omega : p + q < 2 * m + 1))]
  rw [hLHS, ← hL m, hRHS]; refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 2; congr 1
  have hZ : ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ (a + b) * (m.choose a : ℤ) * (m.choose b : ℤ) *
        ((a + b).choose a : ℤ) * ((a + b).choose r : ℤ) =
      ∑ p ∈ Finset.range (r + 1),
        (r.choose p : ℤ) * (m.choose p : ℤ) * (m.choose (r - p) : ℤ) := by
    have h1 : ∀ a ∈ Finset.range (m + 1), ∀ b ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ (a + b) * (m.choose a : ℤ) * (m.choose b : ℤ) *
          ((a + b).choose a : ℤ) * ((a + b).choose r : ℤ) =
        ∑ c ∈ Finset.range (m + 1),
          if c ≤ r ∧ c ≤ m - a then
            (-1 : ℤ) ^ c * (-1 : ℤ) ^ (a + b) * (m.choose c : ℤ) *
              ((m - c).choose a : ℤ) * (m.choose b : ℤ) * ((a + b).choose b : ℤ) *
              ((m + b - c).choose (r - c) : ℤ) else 0 := fun a ha b _ ↦ by
      have ham := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hvan := choose_add_sub_cancel_binom (m - a) (a + b) r
      rw [show (m - a) + (a + b) = m + b by omega] at hvan
      have hsub : ∑ c ∈ Finset.range (m - a + 1),
          (if c ≤ r then (-1 : ℤ) ^ c * ((m - a).choose c : ℤ) *
            ((m + b - c).choose (r - c) : ℤ) else 0) =
          ∑ c ∈ Finset.range (m + 1),
            if c ≤ r ∧ c ≤ m - a then (-1 : ℤ) ^ c * ((m - a).choose c : ℤ) *
              ((m + b - c).choose (r - c) : ℤ) else 0 := by
        calc ∑ c ∈ Finset.range (m - a + 1),
              (if c ≤ r then (-1 : ℤ) ^ c * ((m - a).choose c : ℤ) *
                ((m + b - c).choose (r - c) : ℤ) else 0)
            = ∑ c ∈ Finset.range (m - a + 1),
                if c ≤ r ∧ c ≤ m - a then (-1 : ℤ) ^ c * ((m - a).choose c : ℤ) *
                  ((m + b - c).choose (r - c) : ℤ) else 0 := by
                refine Finset.sum_congr rfl fun c hc ↦ ?_
                have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
                split_ifs <;> first | rfl | omega
          _ = ∑ c ∈ Finset.range (m + 1),
                if c ≤ r ∧ c ≤ m - a then (-1 : ℤ) ^ c * ((m - a).choose c : ℤ) *
                  ((m + b - c).choose (r - c) : ℤ) else 0 := by
                refine Finset.sum_subset (Finset.range_mono (by omega)) fun c _ hnot ↦ ?_
                simp only [Finset.mem_range, not_lt] at hnot
                exact ite_eq_right (by omega)
      rw [hvan, hsub, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      split_ifs with hc
      · have hmc := congrArg (Nat.cast (R := ℤ))
          (Nat.choose_mul (n := m) (k := m - a) (s := c) hc.2)
        rw [Nat.choose_symm ham, show m - a - c = m - c - a by omega,
          Nat.choose_symm (by omega : a ≤ m - c)] at hmc
        push_cast at hmc
        have hab : (a + b).choose a = (a + b).choose b := by
          simpa [Nat.add_sub_cancel_right] using Nat.choose_symm (Nat.le_add_left b a)
        rw [hab]; linear_combination (-1 : ℤ) ^ c * (-1 : ℤ) ^ (a + b) * (m.choose b : ℤ) *
          ((a + b).choose b : ℤ) * ((m + b - c).choose (r - c) : ℤ) * hmc
      · ring
    calc ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ (a + b) * (m.choose a : ℤ) * (m.choose b : ℤ) *
            ((a + b).choose a : ℤ) * ((a + b).choose r : ℤ)
        = ∑ c ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (m + 1),
            if c ≤ r ∧ c ≤ m - a then
              (-1 : ℤ) ^ c * (-1 : ℤ) ^ (a + b) * (m.choose c : ℤ) *
                ((m - c).choose a : ℤ) * (m.choose b : ℤ) * ((a + b).choose b : ℤ) *
                ((m + b - c).choose (r - c) : ℤ) else 0 := by
          rw [Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ h1 a ha b hb]
          rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
      _ = ∑ c ∈ Finset.range (m + 1),
            (m.choose c : ℤ) ^ 2 *
              (if 2 * c ≤ r then ((2 * m - 2 * c).choose (r - 2 * c) : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          have hcm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
          by_cases hcr : c ≤ r
          · have hinner_b : ∀ b ∈ Finset.range (m + 1),
                (∑ a ∈ Finset.range (m + 1), if c ≤ r ∧ c ≤ m - a then
                  (-1 : ℤ) ^ c * (-1 : ℤ) ^ (a + b) * (m.choose c : ℤ) *
                    ((m - c).choose a : ℤ) * (m.choose b : ℤ) * ((a + b).choose b : ℤ) *
                    ((m + b - c).choose (r - c) : ℤ) else 0) =
                (-1 : ℤ) ^ m * (-1 : ℤ) ^ b * (m.choose c : ℤ) * (m.choose b : ℤ) *
                  (b.choose (m - c) : ℤ) * ((m + b - c).choose (r - c) : ℤ) := fun b _ ↦ by
              have hs1 : ∑ a ∈ Finset.range (m + 1), (if c ≤ r ∧ c ≤ m - a then
                  (-1 : ℤ) ^ c * (-1 : ℤ) ^ (a + b) * (m.choose c : ℤ) *
                    ((m - c).choose a : ℤ) * (m.choose b : ℤ) * ((a + b).choose b : ℤ) *
                    ((m + b - c).choose (r - c) : ℤ) else 0) =
                  ((-1 : ℤ) ^ c * (-1 : ℤ) ^ b * (m.choose c : ℤ) * (m.choose b : ℤ) *
                    ((m + b - c).choose (r - c) : ℤ)) *
                    ∑ a ∈ Finset.range (m - c + 1),
                      (-1 : ℤ) ^ a * ((m - c).choose a : ℤ) * ((a + b).choose b : ℤ) := by
                rw [Finset.mul_sum]
                refine (Finset.sum_subset (Finset.range_mono (by omega)) fun a ha hnot ↦
                  ?_).symm.trans (Finset.sum_congr rfl fun a ha ↦ ?_)
                · simp only [Finset.mem_range, not_lt] at hnot
                  have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha); rw [ite_eq_right (by omega)]
                · have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
                  rw [ite_eq_left ⟨hcr, by omega⟩, pow_add]; ring
              rw [hs1, sum_neg_one_pow_choose_mul_add_choose (m - c) b]
              have hpow : (-1 : ℤ) ^ c * (-1 : ℤ) ^ (m - c) = (-1 : ℤ) ^ m := by
                rw [← pow_add, Nat.add_sub_of_le hcm]
              linear_combination (-1 : ℤ) ^ b * (m.choose c : ℤ) * (m.choose b : ℤ) *
                (b.choose (m - c) : ℤ) * ((m + b - c).choose (r - c) : ℤ) * hpow
            rw [Finset.sum_congr rfl hinner_b]
            have hshift : ∑ b ∈ Finset.range (m + 1),
                (-1 : ℤ) ^ m * (-1 : ℤ) ^ b * (m.choose c : ℤ) * (m.choose b : ℤ) *
                  (b.choose (m - c) : ℤ) * ((m + b - c).choose (r - c) : ℤ) =
                ((m.choose c : ℤ) ^ 2 * (-1 : ℤ) ^ c) *
                  ∑ t ∈ Finset.range (c + 1),
                    (-1 : ℤ) ^ t * (c.choose t : ℤ) * ((2 * m - 2 * c + t).choose (r - c) : ℤ) := by
              have hfilter : ∑ b ∈ Finset.range (m + 1),
                  (-1 : ℤ) ^ m * (-1 : ℤ) ^ b * (m.choose c : ℤ) * (m.choose b : ℤ) *
                    (b.choose (m - c) : ℤ) * ((m + b - c).choose (r - c) : ℤ) =
                  ∑ b ∈ Finset.Ico (m - c) (m + 1),
                    (-1 : ℤ) ^ m * (-1 : ℤ) ^ b * (m.choose c : ℤ) * (m.choose b : ℤ) *
                      (b.choose (m - c) : ℤ) * ((m + b - c).choose (r - c) : ℤ) := by
                symm
                refine Finset.sum_subset (fun _ hx ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)
                  fun b hb hnot ↦ ?_
                simp only [Finset.mem_range] at hb
                simp only [Finset.mem_Ico, not_and] at hnot
                rw [Nat.choose_eq_zero_of_lt (by omega : b < m - c)]; simp
              rw [hfilter, Finset.sum_Ico_eq_sum_range, Finset.mul_sum,
                show m + 1 - (m - c) = c + 1 by omega]
              refine Finset.sum_congr rfl fun t ht ↦ ?_
              have htc := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
              have hmb := congrArg (Nat.cast (R := ℤ))
                (Nat.choose_mul (n := m) (k := m - c + t) (s := m - c) (by omega))
              rw [show m - c + t - (m - c) = t by omega, show m - (m - c) = c by omega,
                Nat.choose_symm hcm] at hmb; push_cast at hmb
              have hpow : (-1 : ℤ) ^ m * (-1 : ℤ) ^ (m - c + t) =
                  (-1 : ℤ) ^ c * (-1 : ℤ) ^ t := by
                have hc2 : (-1 : ℤ) ^ c * (-1 : ℤ) ^ c = 1 := by
                  rw [← pow_add, ← two_mul, pow_mul]; simp
                calc (-1 : ℤ) ^ m * (-1 : ℤ) ^ (m - c + t)
                    = (-1 : ℤ) ^ (2 * m + t - c) := by rw [← pow_add]; congr 1; omega
                  _ = ((-1 : ℤ) ^ (2 * m + t - c) * (-1 : ℤ) ^ c) * (-1 : ℤ) ^ c := by
                      rw [mul_assoc, hc2, mul_one]
                  _ = (-1 : ℤ) ^ (2 * m + t) * (-1 : ℤ) ^ c := by
                      rw [← pow_add, Nat.sub_add_cancel (by omega)]
                  _ = (-1 : ℤ) ^ c * (-1 : ℤ) ^ t := by rw [pow_add, pow_mul]; simp [mul_comm]
              rw [show m + (m - c + t) - c = 2 * m - 2 * c + t by omega]
              linear_combination (m.choose c : ℤ) * ((2 * m - 2 * c + t).choose (r - c) : ℤ) *
                ((-1 : ℤ) ^ c * (-1 : ℤ) ^ t * hmb +
                  (m.choose (m - c + t) : ℤ) * ((m - c + t).choose (m - c) : ℤ) * hpow)
            rw [hshift]
            let Q : Polynomial ℤ := 1 + Polynomial.X
            have hpoly : Q ^ (2 * m - 2 * c) * (1 - Q) ^ c =
                Q ^ (2 * m - 2 * c) * (-Polynomial.X) ^ c := by
              have : 1 - Q = -Polynomial.X := by dsimp [Q]; ring
              rw [this]
            conv_lhs at hpoly => rhs; rw [sub_eq_add_neg, add_comm 1 (-Q), add_pow]
            rw [Finset.mul_sum] at hpoly
            have hqc := congrArg (fun g : Polynomial ℤ ↦ g.coeff (r - c)) hpoly
            rw [Polynomial.finsetSum_coeff] at hqc
            have hlhs_t : ∑ t ∈ Finset.range (c + 1),
                (Q ^ (2 * m - 2 * c) * ((-Q) ^ t * 1 ^ (c - t) * (c.choose t : Polynomial ℤ))).coeff
                  (r - c) =
                ∑ t ∈ Finset.range (c + 1), (-1 : ℤ) ^ t * (c.choose t : ℤ) *
                  ((2 * m - 2 * c + t).choose (r - c) : ℤ) := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              have hpr : Q ^ (2 * m - 2 * c) * ((-Q) ^ t * 1 ^ (c - t) *
                    (c.choose t : Polynomial ℤ)) =
                  Polynomial.C ((-1 : ℤ) ^ t * (c.choose t : ℤ)) * Q ^ (2 * m - 2 * c + t) := by
                rw [one_pow, mul_one, neg_pow, pow_add]
                simp only [map_mul, map_pow, map_neg, map_one, Polynomial.C_eq_natCast]
                ring
              rw [hpr, Polynomial.coeff_C_mul, show Q = Polynomial.X + 1 from by dsimp [Q]; ring,
                Polynomial.coeff_X_add_one_pow]
            have hrhs_t : (Q ^ (2 * m - 2 * c) * (-Polynomial.X) ^ c).coeff (r - c) =
                if 2 * c ≤ r then (-1 : ℤ) ^ c * ((2 * m - 2 * c).choose (r - 2 * c) : ℤ)
                else 0 := by
              rw [neg_pow, show Q ^ (2 * m - 2 * c) * ((-1 : Polynomial ℤ) ^ c * Polynomial.X ^ c) =
                  Polynomial.C ((-1 : ℤ) ^ c) * (Polynomial.X ^ c * Q ^ (2 * m - 2 * c)) by
                simp only [map_pow, map_neg, map_one]; ring,
                Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
              split_ifs with hc2 hle
              · have := Polynomial.coeff_X_add_one_pow ℤ (2 * m - 2 * c) (r - 2 * c)
                rw [add_comm Polynomial.X 1] at this
                rw [show r - c - c = r - 2 * c by omega, this]
              · omega
              · omega
              · simp
            rw [hlhs_t, hrhs_t] at hqc; rw [hqc]; split_ifs with h2c
            · have : (-1 : ℤ) ^ c * (-1 : ℤ) ^ c = 1 := by
                rw [← pow_add, ← two_mul, pow_mul]; simp
              linear_combination (m.choose c : ℤ) ^ 2 * ((2 * m - 2 * c).choose (r - 2 * c) : ℤ) *
                this
            · ring
          · have h2 : ¬ 2 * c ≤ r := by omega
            rw [ite_eq_right h2, mul_zero, Finset.sum_eq_zero]
            intro b _; rw [Finset.sum_eq_zero]; intro a _; rw [ite_eq_right (fun h ↦ hcr h.1)]
      _ = _ := choose_sq_mul_choose_sum_eq m r
  exact_mod_cast hZ

private lemma sigmaNat_pascal (d m l : ℕ) :
    sigmaNat (d + 1) (m + 1) l - sigmaNat (d + 1) m l =
      sigmaNat d (m + 1) l - sigmaNat d (m + 1) (l + 1) := by
  have h1 : sigmaNat (d + 1) (m + 1) l - sigmaNat (d + 1) m l = (-1 : ℝ) ^ l *
      ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
        (chooseInt (d + m + 1) (m + 1 + i - l) * chooseInt (d + m + 1) (m + 1 - i) +
          chooseInt (d + m + 1) (m + 1 + i - l) * chooseInt (d + m + 1) (m - i) +
          chooseInt (d + m + 1) (m + i - l) * chooseInt (d + m + 1) (m + 1 - i)) := by
    rw [sigmaNat, sigmaNat, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1c : chooseInt (d + 1 + (m + 1)) (↑(m + 1) + ↑i - ↑l) =
        chooseInt (d + m + 1) (↑m + 1 + ↑i - ↑l) + chooseInt (d + m + 1) (↑m + ↑i - ↑l) := by
      rw [show (↑(m + 1) + ↑i - ↑l : ℤ) = ↑m + 1 + ↑i - ↑l by push_cast; ring,
        show d + 1 + (m + 1) = d + m + 1 + 1 by omega, chooseInt_succ]
      congr 2; ring
    have h2c : chooseInt (d + 1 + (m + 1)) (↑(m + 1) - ↑i) =
        chooseInt (d + m + 1) (↑m + 1 - ↑i) + chooseInt (d + m + 1) (↑m - ↑i) := by
      rw [show (↑(m + 1) - ↑i : ℤ) = ↑m + 1 - ↑i by push_cast; ring,
        show d + 1 + (m + 1) = d + m + 1 + 1 by omega, chooseInt_succ]
      congr 2; ring
    rw [h1c, h2c, show d + 1 + m = d + m + 1 by omega]; ring
  have h2 : sigmaNat d (m + 1) l - sigmaNat d (m + 1) (l + 1) = (-1 : ℝ) ^ l *
      (∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
        chooseInt (d + m + 1) (m + 1 + i - l) * chooseInt (d + m + 1) (m + 1 - i) +
      ∑ j ∈ Finset.range (l + 2), ((l + 1).choose j : ℝ) *
        chooseInt (d + m + 1) (m + j - l) * chooseInt (d + m + 1) (m + 1 - j)) := by
    rw [sigmaNat, sigmaNat, pow_succ, mul_neg_one, neg_mul, sub_neg_eq_add, ← mul_add]
    congr 1; rw [show d + (m + 1) = d + m + 1 by omega]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (↑(m + 1) + ↑j - ↑(l + 1) : ℤ) = ↑m + ↑j - ↑l by push_cast; ring,
      show (↑(m + 1) - ↑j : ℤ) = ↑m + 1 - ↑j by push_cast; ring]
  have hsplit : ∑ j ∈ Finset.range (l + 2), ((l + 1).choose j : ℝ) *
      chooseInt (d + m + 1) (m + j - l) * chooseInt (d + m + 1) (m + 1 - j) =
      ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ) *
        chooseInt (d + m + 1) (m + j - l) * chooseInt (d + m + 1) (m + 1 - j) +
      ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
        chooseInt (d + m + 1) (m + 1 + i - l) * chooseInt (d + m + 1) (m - i) := by
    let F : ℕ → ℝ := fun j ↦
      chooseInt (d + m + 1) (m + j - l) * chooseInt (d + m + 1) (m + 1 - j)
    have hpas : ∀ j ∈ Finset.range (l + 2), ((l + 1).choose j : ℝ) * F j =
        (if j < l + 1 then (l.choose j : ℝ) * F j else 0) +
          (if 0 < j then (l.choose (j - 1) : ℝ) * F j else 0) := fun j hj ↦ by
      have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rcases j with _ | j
      · simp
      · rcases eq_or_ne j l with rfl | hne
        · simp [Nat.choose_self]
        · rw [ite_eq_left (by omega), ite_eq_left (Nat.succ_pos j), Nat.add_sub_cancel,
            Nat.choose_succ_succ]; push_cast; ring
    have hs1 : ∑ j ∈ Finset.range (l + 2), (if j < l + 1 then (l.choose j : ℝ) * F j else 0) =
        ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ) * F j := by
      rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl _), add_zero]
      exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_range.mp hj)
    have hs2 : ∑ j ∈ Finset.range (l + 2), (if 0 < j then (l.choose (j - 1) : ℝ) * F j else 0) =
        ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
          chooseInt (d + m + 1) (m + 1 + i - l) * chooseInt (d + m + 1) (m - i) := by
      rw [Finset.sum_range_succ', ite_eq_right (lt_irrefl 0), add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ite_eq_left (Nat.succ_pos i), Nat.add_sub_cancel]; dsimp [F]
      rw [show (m : ℤ) + ((i : ℤ) + 1) - l = (m : ℤ) + 1 + i - l by ring,
        show (m : ℤ) + 1 - ((i : ℤ) + 1) = (m : ℤ) - i by ring, mul_assoc]
    have hmain := Finset.sum_congr rfl hpas
    rw [Finset.sum_add_distrib, hs1, hs2] at hmain
    dsimp [F] at hmain; simpa only [mul_assoc] using hmain
  rw [h1, h2, hsplit]; congr 1
  simp_rw [← Finset.sum_add_distrib, mul_add]; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sigmaNat_step_eval_eq (d m : ℕ) (u : ℝ) :
    ∑ l ∈ Finset.range (2 * (m + 1) + 1),
        sigmaNat (d + 1) (m + 1) l * (Polynomial.genLaguerre ℝ ((d + 1 : ℕ) : ℝ) l).eval u -
      ∑ l ∈ Finset.range (2 * m + 1),
        sigmaNat (d + 1) m l * (Polynomial.genLaguerre ℝ ((d + 1 : ℕ) : ℝ) l).eval u =
      ∑ l ∈ Finset.range (2 * (m + 1) + 1),
        sigmaNat d (m + 1) l * (Polynomial.genLaguerre ℝ (d : ℝ) l).eval u := by
  have hpad : ∑ l ∈ Finset.range (2 * m + 1),
      sigmaNat (d + 1) m l * (Polynomial.genLaguerre ℝ ((d + 1 : ℕ) : ℝ) l).eval u =
      ∑ l ∈ Finset.range (2 * (m + 1) + 1),
        sigmaNat (d + 1) m l * (Polynomial.genLaguerre ℝ ((d + 1 : ℕ) : ℝ) l).eval u := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hnot ↦ ?_
    simp only [Finset.mem_range, not_lt] at hnot
    rw [sigmaNat_eq_zero_of_gt hnot, zero_mul]
  rw [hpad, ← Finset.sum_sub_distrib]
  have hpas : ∑ l ∈ Finset.range (2 * (m + 1) + 1),
      (sigmaNat (d + 1) (m + 1) l * (Polynomial.genLaguerre ℝ ((d + 1 : ℕ) : ℝ) l).eval u -
        sigmaNat (d + 1) m l * (Polynomial.genLaguerre ℝ ((d + 1 : ℕ) : ℝ) l).eval u) =
      ∑ l ∈ Finset.range (2 * (m + 1) + 1),
        (sigmaNat d (m + 1) l - sigmaNat d (m + 1) (l + 1)) *
          (Polynomial.genLaguerre ℝ ((d + 1 : ℕ) : ℝ) l).eval u := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← sub_mul, sigmaNat_pascal]
  rw [hpas]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  have hshift : ∑ l ∈ Finset.range (2 * (m + 1) + 1),
      sigmaNat d (m + 1) (l + 1) * (Polynomial.genLaguerre ℝ ((d + 1 : ℕ) : ℝ) l).eval u =
      ∑ k ∈ Finset.range (2 * (m + 1) + 1),
        if 0 < k then
          sigmaNat d (m + 1) k * (Polynomial.genLaguerre ℝ ((d + 1 : ℕ) : ℝ) (k - 1)).eval u
        else 0 := by
    rw [Finset.sum_range_succ' (fun k ↦ if 0 < k then sigmaNat d (m + 1) k *
        (Polynomial.genLaguerre ℝ ((d + 1 : ℕ) : ℝ) (k - 1)).eval u else 0),
      ite_eq_right (lt_irrefl 0), add_zero]
    rw [Finset.sum_range_succ]
    have hgt : sigmaNat d (m + 1) (2 * (m + 1) + 1) = 0 := sigmaNat_eq_zero_of_gt (by omega)
    rw [hgt, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [ite_eq_left (Nat.succ_pos l), Nat.add_sub_cancel]
  rw [hshift, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rcases l with _ | l
  · simp
  · rw [ite_eq_left (Nat.succ_pos l), Nat.add_sub_cancel, ← mul_sub]
    congr 1
    have hsub := congrArg (Polynomial.eval u) (Polynomial.genLaguerre_succ_eq_sub ℝ (d : ℝ) l)
    simp only [Polynomial.eval_sub] at hsub
    rw [Nat.cast_add, Nat.cast_one]
    exact hsub.symm

private lemma sigmaNat_eval_eq_sum_multichoose (d m : ℕ) (u : ℝ) :
    ∑ l ∈ Finset.range (2 * m + 1), sigmaNat d m l * (Polynomial.genLaguerre ℝ (d : ℝ) l).eval u =
      ∑ s ∈ Finset.range (m + 1),
        (d.multichoose s : ℝ) * ((Polynomial.genLaguerre ℝ 0 (m - s)).eval u) ^ 2 := by
  induction d generalizing m with
  | zero =>
    simp only [Nat.cast_zero]
    rw [sigmaNat_zero_eval_eq, Finset.sum_range_succ']
    have h0 : ∑ k ∈ Finset.range m,
        ((0 : ℕ).multichoose (k + 1) : ℝ) *
          ((Polynomial.genLaguerre ℝ 0 (m - (k + 1))).eval u) ^ 2 =
        0 := Finset.sum_eq_zero fun k _ ↦ by simp
    rw [h0]; simp
  | succ d ih_d =>
    induction m with
    | zero =>
      simp [sigmaNat_zero, Nat.multichoose_zero_right]
    | succ m ih_m =>
      have hst := sigmaNat_step_eval_eq d m u
      rw [ih_m, ih_d (m + 1)] at hst
      have hadd := eq_add_of_sub_eq hst
      rw [hadd]
      have hs1 : ∑ s ∈ Finset.range (m + 1),
          ((d + 1).multichoose s : ℝ) * ((Polynomial.genLaguerre ℝ 0 (m - s)).eval u) ^ 2 =
          ∑ s ∈ Finset.range (m + 2),
            if 0 < s then ((d + 1).multichoose (s - 1) : ℝ) *
              ((Polynomial.genLaguerre ℝ 0 (m + 1 - s)).eval u) ^ 2 else 0 := by
        symm; rw [Finset.sum_range_succ', ite_eq_right (lt_irrefl 0), add_zero]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [ite_eq_left (Nat.succ_pos s), Nat.add_sub_cancel, Nat.succ_sub_succ]
      rw [hs1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rcases s with _ | s
      · simp [Nat.multichoose_zero_right]
      · rw [ite_eq_left (Nat.succ_pos s), Nat.add_sub_cancel, ← add_mul, Nat.multichoose_succ_succ]
        push_cast; ring

private lemma genLaguerre_add_one_mul_X (a d : ℕ) (u : ℝ) :
    ((d : ℝ) + 1) * (Polynomial.genLaguerre ℝ (a : ℝ) (d + 1)).eval u +
        u * (Polynomial.genLaguerre ℝ ((a : ℝ) + 1) d).eval u =
      ((d : ℝ) + a + 1) * (Polynomial.genLaguerre ℝ (a : ℝ) d).eval u := by
  have h1 := congrArg (Polynomial.eval u)
    (Polynomial.X_mul_derivative_genLaguerre_succ ℝ (a : ℝ) d)
  have h2 := congrArg (Polynomial.eval u) (Polynomial.derivative_genLaguerre_succ ℝ (a : ℝ) d)
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_neg] at h1 h2
  rw [h2] at h1; linear_combination -h1

private lemma laguerre_pascal_sum (u : ℝ) (r : ℕ) :
    ∀ m : ℕ, r ≤ m →
      ∑ k ∈ Finset.range (r + 1),
        (r.choose k : ℝ) * ((m - k).factorial : ℝ) * u ^ k *
          (Polynomial.genLaguerre ℝ (k : ℝ) (m - k)).eval u =
        (m.factorial : ℝ) * (Polynomial.genLaguerre ℝ 0 (m - r)).eval u := by
  induction r with
  | zero => intro m _; simp
  | succ r ih =>
    intro m hrm
    have hm1 : 1 ≤ m := by omega
    have hpas : ∀ k ∈ Finset.range (r + 2), ((r + 1).choose k : ℝ) *
        ((m - k).factorial : ℝ) * u ^ k * (Polynomial.genLaguerre ℝ (k : ℝ) (m - k)).eval u =
        (if k < r + 1 then (r.choose k : ℝ) * ((m - k).factorial : ℝ) * u ^ k *
          (Polynomial.genLaguerre ℝ (k : ℝ) (m - k)).eval u else 0) +
        (if 0 < k then (r.choose (k - 1) : ℝ) * ((m - k).factorial : ℝ) * u ^ k *
          (Polynomial.genLaguerre ℝ (k : ℝ) (m - k)).eval u else 0) := fun k hk ↦ by
      have hkr := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rcases k with _ | k
      · simp
      · rcases eq_or_ne k r with rfl | hne
        · simp [Nat.choose_self]
        · rw [ite_eq_left (by omega), ite_eq_left (Nat.succ_pos k), Nat.add_sub_cancel,
            Nat.choose_succ_succ]; push_cast; ring
    have hs1 : ∑ k ∈ Finset.range (r + 2),
        (if k < r + 1 then (r.choose k : ℝ) * ((m - k).factorial : ℝ) * u ^ k *
          (Polynomial.genLaguerre ℝ (k : ℝ) (m - k)).eval u else 0) =
        ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * ((m - k).factorial : ℝ) * u ^ k *
          (Polynomial.genLaguerre ℝ (k : ℝ) (m - k)).eval u := by
      rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl _), add_zero]
      exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Finset.mem_range.mp hk)
    have hs2 : ∑ k ∈ Finset.range (r + 2),
        (if 0 < k then (r.choose (k - 1) : ℝ) * ((m - k).factorial : ℝ) * u ^ k *
          (Polynomial.genLaguerre ℝ (k : ℝ) (m - k)).eval u else 0) =
        ∑ j ∈ Finset.range (r + 1),
          ((r.choose j : ℝ) * (m : ℝ) * ((m - 1 - j).factorial : ℝ) * u ^ j *
            (Polynomial.genLaguerre ℝ (j : ℝ) (m - 1 - j)).eval u -
          (r.choose j : ℝ) * ((m - j).factorial : ℝ) * u ^ j *
            (Polynomial.genLaguerre ℝ (j : ℝ) (m - j)).eval u) := by
      rw [Finset.sum_range_succ', ite_eq_right (lt_irrefl 0), add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjm : j + 1 ≤ m := by omega
      rw [ite_eq_left (Nat.succ_pos j), Nat.add_sub_cancel]
      have hrec := genLaguerre_add_one_mul_X j (m - 1 - j) u
      have hm1j : ((m - 1 - j : ℕ) : ℝ) + 1 = ((m - j : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m - 1 - j + 1 = m - j)
      have hmj : ((m - 1 - j : ℕ) : ℝ) + (j : ℝ) + 1 = (m : ℝ) := by
        exact_mod_cast (by omega : m - 1 - j + j + 1 = m)
      rw [show m - 1 - j + 1 = m - j by omega, hm1j, hmj] at hrec
      have hfac : ((m - j : ℕ) : ℝ) * ((m - 1 - j).factorial : ℝ) = ((m - j).factorial : ℝ) := by
        rw [show m - j = (m - 1 - j) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      rw [show u ^ (j + 1) = u ^ j * u by rw [pow_succ],
        show m - (j + 1) = m - 1 - j by omega, Nat.cast_add, Nat.cast_one]
      linear_combination (r.choose j : ℝ) * ((m - 1 - j).factorial : ℝ) * u ^ j * hrec -
        (r.choose j : ℝ) * u ^ j * (Polynomial.genLaguerre ℝ (j : ℝ) (m - j)).eval u * hfac
    rw [Finset.sum_congr rfl hpas, Finset.sum_add_distrib, hs1, hs2, Finset.sum_sub_distrib,
      ← add_sub_assoc, add_sub_cancel_left]
    have hpull : ∑ j ∈ Finset.range (r + 1),
        (r.choose j : ℝ) * (m : ℝ) * ((m - 1 - j).factorial : ℝ) * u ^ j *
          (Polynomial.genLaguerre ℝ (j : ℝ) (m - 1 - j)).eval u =
        (m : ℝ) * ∑ j ∈ Finset.range (r + 1),
          (r.choose j : ℝ) * ((m - 1 - j).factorial : ℝ) * u ^ j *
            (Polynomial.genLaguerre ℝ (j : ℝ) (m - 1 - j)).eval u := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hmf : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.factorial_succ]
      push_cast [hm1]; ring
    rw [hpull, ih (m - 1) (by omega), show m - 1 - r = m - (r + 1) by omega, hmf]; ring

/-- Pure Laguerre polynomial identity equating the Fourier transform coefficient sum of $k_{n,m}$
with Askour's Euclidean Laplacian symbol (eq. (1.7) of `arXiv:1210.7734v1`) for every $n \ge 1$. -/
theorem laguerre_berezin_symbol_identity {n : ℕ} [NeZero n] (m : ℕ) (u : ℝ) :
    ((m.factorial : ℝ) / pochhammerNat n m) *
        ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (a + b) * ((n - 1 + m).choose (m - a) : ℝ) *
            ((n - 1 + m).choose (m - b) : ℝ) * ((a + b).choose a : ℝ) *
            (Polynomial.genLaguerre ℝ ((n : ℝ) - 1) (a + b)).eval u =
      (1 / pochhammerNat n m) * ∑ k ∈ Finset.range (m + 1),
        ((ascPochhammer ℝ k).eval ((n : ℝ) - 1) * ((m - k).factorial : ℝ) / (k.factorial : ℝ)) *
          u ^ k * (Polynomial.genLaguerre ℝ (k : ℝ) (m - k)).eval u *
          (Polynomial.genLaguerre ℝ ((n : ℝ) - 1 + (k : ℝ)) (m - k)).eval u := by
  have hn1 : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub NeZero.one_le, Nat.cast_one]
  set d := n - 1
  have hL : ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ (a + b) * ((d + m).choose (m - a) : ℝ) * ((d + m).choose (m - b) : ℝ) *
        ((a + b).choose a : ℝ) * (Polynomial.genLaguerre ℝ (d : ℝ) (a + b)).eval u =
      ∑ s ∈ Finset.range (m + 1),
        (d.multichoose s : ℝ) * ((Polynomial.genLaguerre ℝ 0 (m - s)).eval u) ^ 2 := by
    rw [sigmaNat_eq_double_sum d m fun l ↦ (Polynomial.genLaguerre ℝ (d : ℝ) l).eval u,
      sigmaNat_eval_eq_sum_multichoose]
  have h_mc : ∀ a b : ℕ, (a.multichoose b : ℝ) = Ring.multichoose (a : ℝ) b := fun a b ↦ by
    rw [Nat.multichoose_eq, Ring.multichoose_eq]
    cases a with
    | zero =>
      cases b with
      | zero => simp
      | succ b' =>
        rw [Nat.cast_zero, zero_add, Nat.add_sub_cancel,
          show (0 : ℝ) + ((b' + 1 : ℕ) : ℝ) - 1 = (b' : ℝ) by push_cast; ring,
          Ring.choose_natCast, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self b'), Nat.cast_zero]
    | succ a' =>
      rw [show a' + 1 + b - 1 = a' + b by omega,
        show ((a' + 1 : ℕ) : ℝ) + (b : ℝ) - 1 = ((a' + b : ℕ) : ℝ) by push_cast; ring,
        Ring.choose_natCast]
  have hR : ∑ k ∈ Finset.range (m + 1),
      ((ascPochhammer ℝ k).eval (d : ℝ) * ((m - k).factorial : ℝ) / (k.factorial : ℝ)) *
        u ^ k * (Polynomial.genLaguerre ℝ (k : ℝ) (m - k)).eval u *
        (Polynomial.genLaguerre ℝ ((d : ℝ) + (k : ℝ)) (m - k)).eval u =
      (m.factorial : ℝ) * ∑ s ∈ Finset.range (m + 1),
        (d.multichoose s : ℝ) * ((Polynomial.genLaguerre ℝ 0 (m - s)).eval u) ^ 2 := by
    have hrew : ∀ k ∈ Finset.range (m + 1),
        ((ascPochhammer ℝ k).eval (d : ℝ) * ((m - k).factorial : ℝ) / (k.factorial : ℝ)) *
          u ^ k * (Polynomial.genLaguerre ℝ (k : ℝ) (m - k)).eval u *
          (Polynomial.genLaguerre ℝ ((d : ℝ) + (k : ℝ)) (m - k)).eval u =
        (d.multichoose k : ℝ) * ((m - k).factorial : ℝ) * u ^ k *
          (Polynomial.genLaguerre ℝ (k : ℝ) (m - k)).eval u *
          (Polynomial.genLaguerre ℝ ((d : ℝ) + (k : ℝ)) (m - k)).eval u := fun k _ ↦ by
      have hmc := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (d : ℝ) k
      rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hmc
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      rw [h_mc d k, ← hmc]; field_simp [hkf]
    rw [Finset.sum_congr rfl hrew]
    have hexp0 : ∀ k ∈ Finset.range (m + 1),
        (Polynomial.genLaguerre ℝ ((d : ℝ) + (k : ℝ)) (m - k)).eval u =
          ∑ j ∈ Finset.range (m - k + 1),
            (((d + k).multichoose j : ℝ)) *
              (Polynomial.genLaguerre ℝ 0 (m - k - j)).eval u := fun k _ ↦ by
      have ha := congrArg (Polynomial.eval u)
        (Polynomial.genLaguerre_add_nat (0 : ℝ) (d + k) (m - k))
      rw [zero_add, Nat.cast_add, Polynomial.eval_finsetSum,
        ← Finset.sum_range_reflect _ (m - k + 1)] at ha
      rw [ha]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjmk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.add_succ_sub_one, add_zero, Nat.sub_sub_self hjmk,
        Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hexp0 k hk, Finset.mul_sum]]
    have hpad : ∀ k ∈ Finset.range (m + 1),
        (∑ j ∈ Finset.range (m - k + 1),
          (d.multichoose k : ℝ) * ((m - k).factorial : ℝ) * u ^ k *
            (Polynomial.genLaguerre ℝ (k : ℝ) (m - k)).eval u *
            (((d + k).multichoose j : ℝ) * (Polynomial.genLaguerre ℝ 0 (m - k - j)).eval u)) =
        ∑ s ∈ Finset.range (m + 1),
          if k ≤ s then (d.multichoose s : ℝ) * (Polynomial.genLaguerre ℝ 0 (m - s)).eval u *
            ((s.choose k : ℝ) * ((m - k).factorial : ℝ) * u ^ k *
              (Polynomial.genLaguerre ℝ (k : ℝ) (m - k)).eval u) else 0 := fun k hk ↦ by
      have hkm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      symm
      calc ∑ s ∈ Finset.range (m + 1),
            (if k ≤ s then (d.multichoose s : ℝ) * (Polynomial.genLaguerre ℝ 0 (m - s)).eval u *
              ((s.choose k : ℝ) * ((m - k).factorial : ℝ) * u ^ k *
                (Polynomial.genLaguerre ℝ (k : ℝ) (m - k)).eval u) else 0)
          = ∑ s ∈ Finset.Ico k (m + 1),
              (d.multichoose s : ℝ) * (Polynomial.genLaguerre ℝ 0 (m - s)).eval u *
                ((s.choose k : ℝ) * ((m - k).factorial : ℝ) * u ^ k *
                  (Polynomial.genLaguerre ℝ (k : ℝ) (m - k)).eval u) := by
            refine (Finset.sum_subset (fun _ hx ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)
              fun s hs hnot ↦ ?_).symm.trans (Finset.sum_congr rfl fun s hs ↦ ?_)
            · simp only [Finset.mem_range] at hs; simp only [Finset.mem_Ico, not_and] at hnot
              exact ite_eq_right (fun hks ↦ hnot hks hs)
            · exact ite_eq_left (Finset.mem_Ico.mp hs).1
        _ = ∑ j ∈ Finset.range (m - k + 1),
              (d.multichoose (k + j) : ℝ) * (Polynomial.genLaguerre ℝ 0 (m - (k + j))).eval u *
                (((k + j).choose k : ℝ) * ((m - k).factorial : ℝ) * u ^ k *
                  (Polynomial.genLaguerre ℝ (k : ℝ) (m - k)).eval u) := by
            rw [Finset.sum_Ico_eq_sum_range, show m + 1 - k = m - k + 1 by omega]
        _ = _ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hid_mc : (d.multichoose k : ℝ) * ((d + k).multichoose j : ℝ) =
                (d.multichoose (k + j) : ℝ) * ((k + j).choose k : ℝ) := by
              have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (d : ℝ) (k + j)
              have h2 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (d : ℝ) k
              have h3 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer ((d : ℝ) + k) j
              have hmul := congrArg (Polynomial.eval (d : ℝ)) (ascPochhammer_mul ℝ k j)
              rw [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
                Polynomial.eval_natCast] at hmul
              simp only [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h1 h2 h3
              rw [← h_mc d (k + j)] at h1; rw [← h_mc d k] at h2
              rw [show (d : ℝ) + (k : ℝ) = ((d + k : ℕ) : ℝ) by push_cast; ring,
                ← h_mc (d + k) j] at h3
              have hfac : ((k + j).choose k * k.factorial * j.factorial : ℝ) =
                  ((k + j).factorial : ℝ) := by
                exact_mod_cast (by simpa [Nat.add_sub_cancel_left] using
                  Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k j))
              have hkj : (k.factorial : ℝ) * (j.factorial : ℝ) ≠ 0 := by positivity
              push_cast at h3
              rw [← hmul, ← h2, ← h3] at h1
              apply mul_right_cancel₀ hkj
              calc ((d.multichoose k : ℝ) * ((d + k).multichoose j : ℝ)) *
                    ((k.factorial : ℝ) * (j.factorial : ℝ))
                  = ((k.factorial : ℝ) * (d.multichoose k : ℝ)) *
                      ((j.factorial : ℝ) * ((d + k).multichoose j : ℝ)) := by ring
                _ = ((k + j).factorial : ℝ) * (d.multichoose (k + j) : ℝ) := h1.symm
                _ = (((k + j).choose k : ℝ) * (k.factorial : ℝ) * (j.factorial : ℝ)) *
                      (d.multichoose (k + j) : ℝ) := by rw [hfac]
                _ = ((d.multichoose (k + j) : ℝ) * ((k + j).choose k : ℝ)) *
                      ((k.factorial : ℝ) * (j.factorial : ℝ)) := by ring
            rw [show m - (k + j) = m - k - j by omega]
            linear_combination -(Polynomial.genLaguerre ℝ 0 (m - k - j)).eval u *
              ((m - k).factorial : ℝ) * u ^ k * (Polynomial.genLaguerre ℝ (k : ℝ) (m - k)).eval u *
              hid_mc
    rw [Finset.sum_congr rfl hpad, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hsplit_s : ∑ k ∈ Finset.range (m + 1), (if k ≤ s then
          (d.multichoose s : ℝ) * (Polynomial.genLaguerre ℝ 0 (m - s)).eval u *
            ((s.choose k : ℝ) * ((m - k).factorial : ℝ) * u ^ k *
              (Polynomial.genLaguerre ℝ (k : ℝ) (m - k)).eval u) else 0) =
        (d.multichoose s : ℝ) * (Polynomial.genLaguerre ℝ 0 (m - s)).eval u *
          ∑ k ∈ Finset.range (s + 1),
            (s.choose k : ℝ) * ((m - k).factorial : ℝ) * u ^ k *
              (Polynomial.genLaguerre ℝ (k : ℝ) (m - k)).eval u := by
      rw [Finset.mul_sum]
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_).symm.trans
        (Finset.sum_congr rfl fun k hk ↦ ?_)
      · simp only [Finset.mem_range, not_lt] at hnot; rw [ite_eq_right (by omega)]
      · rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    rw [hsplit_s, laguerre_pascal_sum u s m hsm]; ring
  rw [hn1, hL, hR]; ring

end Papers.arxiv_1210_7734
