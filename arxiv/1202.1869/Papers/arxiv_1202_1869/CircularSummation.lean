module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun-Ming Zhu, "A note on a generalized
   circular summation formula of theta functions", arXiv:1202.1869 (v1),
   https://arxiv.org/abs/1202.1869. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1202_1869.JacobiTheta

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Generalized Circular Summation and Dual Formulae (`arXiv:1202.1869v1`, Sections 1–2 & Eq. (3.1))

Chan and Liu's generalized circular summation formula for Jacobi's $\theta_3$, its dual circular
summation formula, Zhu's $q$-series correction and proof for the dual sum $F_{m,n}$, the
refutation of Chan and Liu's unproved Eq. (1.10), and Corollary 3.1 giving the imaginary
transformation formula for $G_{m,n}$.

## Main declarations

- `Papers.arxiv_1202_1869.chanLiuG`: Chan and Liu's generalized circular theta sum
  $G_{m,n}(y_1, \dots, y_n \mid \tau)$ (Section 1, fourth display).
- `Papers.arxiv_1202_1869.chan_liu_circular_summation`: **Theorem 1.1**, the generalized
  circular summation formula for $\theta_3$ (Section 1).
- `Papers.arxiv_1202_1869.chanLiuF`, `Papers.arxiv_1202_1869.chanLiuFSeries`:
  modular-inversion and $q$-series representations of the dual factor
  $F_{m,n}(y_1, \dots, y_n \mid \tau)$ (Section 2, Eq. (2.2)–(2.3)).
- `Papers.arxiv_1202_1869.chan_liu_dual_summation`: **Theorem 1.2**, Chan and Liu's dual
  circular summation formula (Section 1).
- `Papers.arxiv_1202_1869.theta3_two_mul_add_theta2_two_mul_ne` and
  `Papers.arxiv_1202_1869.exists_theta3_two_mul_add_theta2_two_mul_ne`: refutation of Chan and
  Liu's conjectured identity Eq. (1.10) via $m = 2, n = 1$ (Section 1, sixth display).
- `Papers.arxiv_1202_1869.dual_circular_summation`: **Theorem 2.1 (Part I)**, the rescaled dual
  circular summation identity (Section 2).
- `Papers.arxiv_1202_1869.chanLiuF_eq_chanLiuFSeries`: **Theorem 2.1 (Part II)**, Zhu's
  corrected series identity $F_{m,n} = F_{m,n}^{\mathrm{ser}}$ (Section 2, Eq. (2.2)–(2.3)).
- `Papers.arxiv_1202_1869.chanLiuG_neg_inv_eq`: **Corollary 3.1**, the imaginary transformation
  formula for $G_{m,n}$ (Section 3, Eq. (3.1)).

## Source correspondence

- `main.tex` (`arXiv:1202.1869v1`):
  - Section 1, Theorem 1.1 (Eqs. (1.1)–(1.2)): `chanLiuG`, `chan_liu_circular_summation`.
  - Section 1, Theorem 1.2 (Eq. (1.3)): `chan_liu_dual_summation`.
  - Section 1, Eq. (1.4) (refuting Chan–Liu Eq. (1.10)):
    `theta3_two_mul_add_theta2_two_mul_ne`, `exists_theta3_two_mul_add_theta2_two_mul_ne`.
  - Section 2, Theorem 2.1 (Eqs. (2.1)–(2.3)): `chanLiuF`, `chanLiuFSeries`,
    `dual_circular_summation`, `chanLiuF_eq_chanLiuFSeries`.
  - Section 3, Corollary 3.1 (Eq. (3.1)): `chanLiuG_neg_inv_eq`.

## Implementation notes

Standing positivity of the positive integers $m, n \ge 1$ is made explicit so $m^2 n \tau$ lies
in the upper half-plane.
-/

@[expose] public section

open Complex Real Filter Topology

namespace Papers.arxiv_1202_1869

section Definitions

/-- Chan and Liu's generalized circular theta sum
\[
  G_{m,n}(y_1, \dots, y_n \mid \tau)
  = m n \sum_{\substack{r_1, \dots, r_n \in \mathbb{Z} \\ r_1 + \cdots + r_n = 0}}
    q^{\frac{1}{2}(r_1^2 + \cdots + r_n^2)} e^{2i(r_1 y_1 + \cdots + r_n y_n)},
\]
where $q = e^{2\pi i \tau}$. -/
noncomputable def chanLiuG (m n : ℕ) (y : Fin n → ℂ) (τ : ℂ) : ℂ :=
  (m : ℂ) * (n : ℂ) *
    ∑' r : {r : Fin n → ℤ // ∑ j, r j = 0},
      cexp (π * I * τ * ∑ j, (r.1 j : ℂ) ^ 2 + 2 * I * ∑ j, (r.1 j : ℂ) * y j)

/-- Definitional unfolding of `chanLiuG`. -/
theorem chanLiuG_def (m n : ℕ) (y : Fin n → ℂ) (τ : ℂ) :
    chanLiuG m n y τ =
      (m : ℂ) * (n : ℂ) *
        ∑' r : {r : Fin n → ℤ // ∑ j, r j = 0},
          cexp (π * I * τ * ∑ j, (r.1 j : ℂ) ^ 2 + 2 * I * ∑ j, (r.1 j : ℂ) * y j) :=
  rfl

/-- Modular-inversion representation of Zhu's dual circular summation factor
\[
  F_{m,n}(y_1, \dots, y_n \mid \tau)
  = \frac{(-i\tau)^{(1-n)/2}}{(m^2 n)^{n/2}}
    \exp\!\left(\frac{y_1^2 + \cdots + y_n^2}{m^2 n \pi \tau i}\right)
    G_{m,n}\!\left(\frac{y_1}{m^2 n \tau}, \dots, \frac{y_n}{m^2 n \tau}
      \Big| -\frac{1}{m^2 n \tau}\right).
\] -/
noncomputable def chanLiuF (m n : ℕ) (y : Fin n → ℂ) (τ : ℂ) : ℂ :=
  (-I * τ) ^ ((1 - (n : ℂ)) / 2) / ((m : ℂ) ^ 2 * (n : ℂ)) ^ ((n : ℂ) / 2) *
    cexp ((∑ j, y j ^ 2) / ((m : ℂ) ^ 2 * (n : ℂ) * π * τ * I)) *
    chanLiuG m n (fun j ↦ y j / ((m : ℂ) ^ 2 * (n : ℂ) * τ))
      (-1 / ((m : ℂ) ^ 2 * (n : ℂ) * τ))

/-- Definitional unfolding of `chanLiuF`. -/
theorem chanLiuF_def (m n : ℕ) (y : Fin n → ℂ) (τ : ℂ) :
    chanLiuF m n y τ =
      (-I * τ) ^ ((1 - (n : ℂ)) / 2) / ((m : ℂ) ^ 2 * (n : ℂ)) ^ ((n : ℂ) / 2) *
        cexp ((∑ j, y j ^ 2) / ((m : ℂ) ^ 2 * (n : ℂ) * π * τ * I)) *
        chanLiuG m n (fun j ↦ y j / ((m : ℂ) ^ 2 * (n : ℂ) * τ))
          (-1 / ((m : ℂ) ^ 2 * (n : ℂ) * τ)) :=
  rfl

/-- Zhu's corrected $q$-series representation of $F_{m,n}(y_1, \dots, y_n \mid \tau)$:
\[
  \sum_{k=0}^{n-1} q^{-m^2 k^2 / 2}
    \sum_{\substack{r_1, \dots, r_n \in \mathbb{Z} \\ r_1 + \cdots + r_n = k}}
      q^{\frac{1}{2} m^2 n (r_1^2 + \cdots + r_n^2)}
      e^{-2i(r_1 y_1 + \cdots + r_n y_n)}.
\] -/
noncomputable def chanLiuFSeries (m n : ℕ) (y : Fin n → ℂ) (τ : ℂ) : ℂ :=
  ∑ k ∈ Finset.range n,
    cexp (-π * I * (m : ℂ) ^ 2 * (k : ℂ) ^ 2 * τ) *
      ∑' r : {r : Fin n → ℤ // ∑ j, r j = (k : ℤ)},
        cexp (π * I * (m : ℂ) ^ 2 * (n : ℂ) * τ * ∑ j, (r.1 j : ℂ) ^ 2 -
          2 * I * ∑ j, (r.1 j : ℂ) * y j)

/-- Definitional unfolding of `chanLiuFSeries`. -/
theorem chanLiuFSeries_def (m n : ℕ) (y : Fin n → ℂ) (τ : ℂ) :
    chanLiuFSeries m n y τ =
      ∑ k ∈ Finset.range n,
        cexp (-π * I * (m : ℂ) ^ 2 * (k : ℂ) ^ 2 * τ) *
          ∑' r : {r : Fin n → ℤ // ∑ j, r j = (k : ℤ)},
            cexp (π * I * (m : ℂ) ^ 2 * (n : ℂ) * τ * ∑ j, (r.1 j : ℂ) ^ 2 -
              2 * I * ∑ j, (r.1 j : ℂ) * y j) :=
  rfl

end Definitions

section Summability

/-- Absolute summability of the series defining `chanLiuG` for $\mathrm{Im}\,\tau > 0$. -/
theorem summable_chanLiuG_term {n : ℕ} (y : Fin n → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun r : {r : Fin n → ℤ // ∑ j, r j = 0} ↦
      cexp (π * I * τ * ∑ j, (r.1 j : ℂ) ^ 2 + 2 * I * ∑ j, (r.1 j : ℂ) * y j)) := by
  have hs := (summable_multi_theta3 y hτ).subtype (fun r : Fin n → ℤ ↦ ∑ j, r j = 0)
  refine hs.congr fun r ↦ ?_
  dsimp only [Function.comp_def]
  congr 1
  rw [Finset.sum_congr rfl fun j _ ↦ mul_comm (y j) (r.1 j : ℂ)]

/-- `HasSum` witness for `chanLiuG`. -/
theorem hasSum_chanLiuG (m n : ℕ) (y : Fin n → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun r : {r : Fin n → ℤ // ∑ j, r j = 0} ↦
      (m : ℂ) * (n : ℂ) *
        cexp (π * I * τ * ∑ j, (r.1 j : ℂ) ^ 2 + 2 * I * ∑ j, (r.1 j : ℂ) * y j))
      (chanLiuG m n y τ) := by
  rw [chanLiuG_def, ← tsum_mul_left]
  exact ((summable_chanLiuG_term y hτ).mul_left ((m : ℂ) * (n : ℂ))).hasSum

/-- Absolute summability of each inner series in `chanLiuFSeries` for $m, n \ge 1$ and
$\mathrm{Im}\,\tau > 0$. -/
theorem summable_chanLiuFSeries_term (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (y : Fin n → ℂ) {τ : ℂ} (hτ : 0 < τ.im) (k : ℤ) :
    Summable (fun r : {r : Fin n → ℤ // ∑ j, r j = k} ↦
      cexp (π * I * (m : ℂ) ^ 2 * (n : ℂ) * τ * ∑ j, (r.1 j : ℂ) ^ 2 -
        2 * I * ∑ j, (r.1 j : ℂ) * y j)) := by
  have hτ' : 0 < (((m : ℂ) ^ 2 * (n : ℂ)) * τ).im := im_nat_sq_mul_nat_mul_pos m n hm hn hτ
  have hs := (summable_multi_theta3 (fun j ↦ -y j) hτ').subtype
    (fun r : Fin n → ℤ ↦ ∑ j, r j = k)
  refine hs.congr fun r ↦ ?_
  dsimp only [Function.comp_def]
  congr 1
  rw [Finset.sum_congr rfl fun j _ ↦ show (-y j) * (r.1 j : ℂ) = -((r.1 j : ℂ) * y j) by ring,
    Finset.sum_neg_distrib]
  ring

end Summability

section Theorem11

private def setOfEquivSubtype {α : Type*} (P : α → Prop) :
    ({x : α | P x} : Set α) ≃ {x : α // P x} where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem geom_sum_rootOfUnity {N : ℕ} (hN : 0 < N) (S : ℤ) :
    (∑ k ∈ Finset.range N,
      cexp (2 * π * I * (S : ℂ) / (N : ℂ)) ^ k) =
      if (N : ℤ) ∣ S then (N : ℂ) else 0 := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set ζ : ℂ := cexp (2 * π * I * (S : ℂ) / (N : ℂ))
  by_cases hdvd : (N : ℤ) ∣ S
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hdvd)]
    obtain ⟨q, rfl⟩ := hdvd
    have hζ : ζ = 1 := by
      rw [show ζ = cexp ((q : ℂ) * (2 * π * I)) by
        dsimp only [ζ]
        congr 1
        push_cast
        field_simp]
      rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    simp [hζ]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hdvd h)]
    have hζ_pow : ζ ^ N = 1 := by
      rw [show ζ ^ N = cexp ((S : ℂ) * (2 * π * I)) by
        dsimp only [ζ]
        rw [← Complex.exp_nat_mul]
        congr 1
        field_simp]
      rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    have hζ_ne : ζ ≠ 1 := by
      intro hζ1
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp hζ1
      have h2pi : (2 * π * I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have hsq : (S : ℂ) = ((N : ℤ) * q : ℤ) := by
        have h1 : (S : ℂ) / (N : ℂ) = (q : ℂ) := by
          apply mul_left_cancel₀ h2pi
          linear_combination hq
        rw [div_eq_iff hNc] at h1
        push_cast
        linear_combination h1
      exact hdvd ⟨q, Int.cast_injective hsq⟩
    have hgeom := geom_sum_mul ζ N
    rw [hζ_pow, sub_self, mul_eq_zero, sub_eq_zero] at hgeom
    exact hgeom.resolve_right hζ_ne

private def divEquivProdZeroSum {n : ℕ} (m : ℕ) (hm : 0 < m) (hn : 0 < n) :
    {r : Fin n → ℤ // ((m * n : ℕ) : ℤ) ∣ ∑ j, r j} ≃
      ℤ × {r' : Fin n → ℤ // ∑ j, r' j = 0} where
  toFun r :=
    ((∑ j, r.1 j) / ((m * n : ℕ) : ℤ),
      ⟨fun j ↦ r.1 j - (m : ℤ) * ((∑ i, r.1 i) / ((m * n : ℕ) : ℤ)), by
        have hdiv : (m : ℤ) * (n : ℤ) * ((∑ i, r.1 i) / ((m * n : ℕ) : ℤ)) = ∑ j, r.1 j := by
          simpa [Nat.cast_mul] using Int.mul_ediv_cancel' r.2
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        linear_combination -hdiv⟩)
  invFun p :=
    ⟨fun j ↦ p.2.1 j + (m : ℤ) * p.1, by
      refine ⟨p.1, ?_⟩
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, p.2.2, zero_add, Nat.cast_mul]
      ring⟩
  left_inv r := by
    ext j
    dsimp only
    ring
  right_inv p := by
    have hm0 : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm.ne'
    have hn0 : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
    have hN0 : (((m * n : ℕ) : ℤ)) ≠ 0 := mul_ne_zero hm0 hn0
    have hq : (∑ j, (p.2.1 j + (m : ℤ) * p.1)) / ((m * n : ℕ) : ℤ) = p.1 := by
      have hsum : ∑ j, (p.2.1 j + (m : ℤ) * p.1) = ((m * n : ℕ) : ℤ) * p.1 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, p.2.2, zero_add, Nat.cast_mul]
        ring
      rw [hsum, Int.mul_ediv_cancel_left _ hN0]
    ext1
    · exact hq
    · ext j
      dsimp only
      rw [hq]
      ring

/-- **Generalized circular summation formula for $\theta_3$.**
For positive integers $m, n$, complex $\tau$ with $\mathrm{Im}\,\tau > 0$, $z \in \mathbb{C}$, and
$y_1, \dots, y_n \in \mathbb{C}$ satisfying $y_1 + \cdots + y_n = 0$,
\[
  \sum_{k=0}^{mn-1} \prod_{j=1}^n \theta_3\left(z + y_j + \frac{k\pi}{mn} \Big| \tau\right)
  = G_{m,n}(y_1, \dots, y_n \mid \tau) \theta_3(mnz \mid m^2 n \tau).
\] -/
theorem chan_liu_circular_summation (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) (y : Fin n → ℂ) (hy : ∑ j, y j = 0) :
    ∑ k ∈ Finset.range (m * n),
      ∏ j : Fin n, theta3 (z + y j + (k : ℂ) * π / ((m : ℂ) * (n : ℂ))) τ =
    chanLiuG m n y τ * theta3 ((m : ℂ) * (n : ℂ) * z) ((m : ℂ) ^ 2 * (n : ℂ) * τ) := by
  let base : (Fin n → ℤ) → ℂ := fun r ↦
    cexp (π * I * τ * ∑ j, (r j : ℂ) ^ 2 + 2 * I * ∑ j, (z + y j) * (r j : ℂ))
  let term : ℕ → (Fin n → ℤ) → ℂ := fun k r ↦
    cexp (π * I * τ * ∑ j, (r j : ℂ) ^ 2 +
      2 * I * ∑ j, (z + y j + (k : ℂ) * π / ((m : ℂ) * (n : ℂ))) * (r j : ℂ))
  have hterm_eq : ∀ (k : ℕ) (r : Fin n → ℤ),
      term k r = base r * cexp (2 * π * I * ((∑ j, r j : ℤ) : ℂ) / ((m : ℂ) * (n : ℂ))) ^ k := by
    intro k r
    dsimp only [term, base]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have hterm_j : ∀ j : Fin n,
        (z + y j + (k : ℂ) * π / ((m : ℂ) * (n : ℂ))) * (r j : ℂ) =
          (z + y j) * (r j : ℂ) + (k : ℂ) * π / ((m : ℂ) * (n : ℂ)) * (r j : ℂ) :=
      fun j ↦ by ring
    simp_rw [hterm_j, Finset.sum_add_distrib, ← Finset.mul_sum]
    push_cast
    ring
  have hsum_term : ∀ k ∈ Finset.range (m * n), Summable (term k) := fun k _ ↦
    summable_multi_theta3 (fun j ↦ z + y j + (k : ℂ) * π / ((m : ℂ) * (n : ℂ))) hτ
  have hstep1 :
      (∑ k ∈ Finset.range (m * n),
        ∏ j : Fin n, theta3 (z + y j + (k : ℂ) * π / ((m : ℂ) * (n : ℂ))) τ) =
      ∑' r : Fin n → ℤ,
        base r * ∑ k ∈ Finset.range (m * n),
          cexp (2 * π * I * ((∑ j, r j : ℤ) : ℂ) / ((m : ℂ) * (n : ℂ))) ^ k := by
    have hprod : ∀ k : ℕ,
        (∏ j : Fin n, theta3 (z + y j + (k : ℂ) * π / ((m : ℂ) * (n : ℂ))) τ) =
          ∑' r : Fin n → ℤ, term k r :=
      fun k ↦ prod_theta3_eq_tsum _ hτ
    simp_rw [hprod]
    rw [← Summable.tsum_finsetSum hsum_term]
    refine tsum_congr fun r ↦ ?_
    simp_rw [hterm_eq, ← Finset.mul_sum]
  have hstep2 :
      (∑' r : Fin n → ℤ,
        base r * ∑ k ∈ Finset.range (m * n),
          cexp (2 * π * I * ((∑ j, r j : ℤ) : ℂ) / ((m : ℂ) * (n : ℂ))) ^ k) =
      ((m : ℂ) * (n : ℂ)) *
        ∑' r : {r : Fin n → ℤ // ((m * n : ℕ) : ℤ) ∣ ∑ j, r j}, base r.1 := by
    have hgeom : ∀ r : Fin n → ℤ,
        base r * (∑ k ∈ Finset.range (m * n),
          cexp (2 * π * I * ((∑ j, r j : ℤ) : ℂ) / ((m : ℂ) * (n : ℂ))) ^ k) =
        ((m : ℂ) * (n : ℂ)) *
          if ((m * n : ℕ) : ℤ) ∣ ∑ j, r j then base r else 0 := by
      intro r
      have hg := geom_sum_rootOfUnity (Nat.mul_pos hm hn) (∑ j, r j)
      rw [Nat.cast_mul] at hg
      rw [hg]
      split_ifs
      · ring
      · simp
    simp_rw [hgeom, tsum_mul_left]
    congr 1
    have hind : (fun r : Fin n → ℤ ↦ if ((m * n : ℕ) : ℤ) ∣ ∑ j, r j then base r else 0) =
        ({r : Fin n → ℤ | ((m * n : ℕ) : ℤ) ∣ ∑ j, r j}).indicator base := by
      ext r
      simp [Set.indicator_apply]
    rw [hind, ← tsum_subtype]
    let e := setOfEquivSubtype (fun r : Fin n → ℤ ↦ ((m * n : ℕ) : ℤ) ∣ ∑ j, r j)
    calc
      (∑' c : {r : Fin n → ℤ | ((m * n : ℕ) : ℤ) ∣ ∑ j, r j}, base c.1)
        = ∑' c : {r : Fin n → ℤ | ((m * n : ℕ) : ℤ) ∣ ∑ j, r j}, base (e c).1 :=
          tsum_congr fun c ↦ rfl
      _ = ∑' r : {r : Fin n → ℤ // ((m * n : ℕ) : ℤ) ∣ ∑ j, r j}, base r.1 :=
          e.tsum_eq (fun r ↦ base r.1)
  rw [hstep1, hstep2]
  have hequiv := (divEquivProdZeroSum m hm hn).symm.tsum_eq
    (f := fun r : {r : Fin n → ℤ // ((m * n : ℕ) : ℤ) ∣ ∑ j, r j} ↦ base r.1)
  have hbase_split : ∀ p : ℤ × {r' : Fin n → ℤ // ∑ j, r' j = 0},
      base ((divEquivProdZeroSum m hm hn).symm p).1 =
        cexp (π * I * (p.1 : ℂ) ^ 2 * ((m : ℂ) ^ 2 * (n : ℂ) * τ) +
          2 * (p.1 : ℂ) * I * ((m : ℂ) * (n : ℂ) * z)) *
        cexp (π * I * τ * ∑ j, (p.2.1 j : ℂ) ^ 2 + 2 * I * ∑ j, (p.2.1 j : ℂ) * y j) := by
    intro ⟨s, r'⟩
    dsimp only [base, divEquivProdZeroSum, Equiv.coe_fn_symm_mk]
    rw [← Complex.exp_add]
    congr 1
    have hr'sum : ∑ j : Fin n, (r'.1 j : ℂ) = 0 := by
      have h0 : ((∑ j : Fin n, r'.1 j : ℤ) : ℂ) = 0 := by rw [r'.2, Int.cast_zero]
      simpa only [Int.cast_sum] using h0
    have hsq : ∑ j : Fin n, ((r'.1 j + (m : ℤ) * s : ℤ) : ℂ) ^ 2 =
        ∑ j : Fin n, (r'.1 j : ℂ) ^ 2 + (m : ℂ) ^ 2 * (n : ℂ) * (s : ℂ) ^ 2 := by
      have hexp : ∀ j : Fin n, ((r'.1 j + (m : ℤ) * s : ℤ) : ℂ) ^ 2 =
          (r'.1 j : ℂ) ^ 2 + 2 * (m : ℂ) * (s : ℂ) * (r'.1 j : ℂ) + (m : ℂ) ^ 2 * (s : ℂ) ^ 2 := by
        intro j
        push_cast
        ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hr'sum, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hlin : ∑ j : Fin n, (z + y j) * ((r'.1 j + (m : ℤ) * s : ℤ) : ℂ) =
        ∑ j : Fin n, (r'.1 j : ℂ) * y j + (m : ℂ) * (n : ℂ) * z * (s : ℂ) := by
      have hexp : ∀ j : Fin n, (z + y j) * ((r'.1 j + (m : ℤ) * s : ℤ) : ℂ) =
          z * (r'.1 j : ℂ) + (r'.1 j : ℂ) * y j + (m : ℂ) * (s : ℂ) * z +
            (m : ℂ) * (s : ℂ) * y j := by
        intro j
        push_cast
        ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hr'sum, hy, mul_zero, zero_add,
        add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsq, hlin]
    ring
  have htsum_split :
      (∑' p : ℤ × {r' : Fin n → ℤ // ∑ j, r' j = 0},
        base ((divEquivProdZeroSum m hm hn).symm p).1) =
      ∑' p : ℤ × {r' : Fin n → ℤ // ∑ j, r' j = 0},
        cexp (π * I * (p.1 : ℂ) ^ 2 * ((m : ℂ) ^ 2 * (n : ℂ) * τ) +
          2 * (p.1 : ℂ) * I * ((m : ℂ) * (n : ℂ) * z)) *
        cexp (π * I * τ * ∑ j, (p.2.1 j : ℂ) ^ 2 + 2 * I * ∑ j, (p.2.1 j : ℂ) * y j) :=
    tsum_congr hbase_split
  rw [← hequiv, htsum_split]
  have hs_sum := summable_theta3_term ((m : ℂ) * (n : ℂ) * z)
    (im_nat_sq_mul_nat_mul_pos m n hm hn hτ)
  have hr_sum := summable_chanLiuG_term y hτ
  rw [← tsum_mul_tsum_of_summable_norm hs_sum.norm hr_sum.norm, chanLiuG_def, theta3_eq_tsum]
  ring

end Theorem11

section Theorem21AndTheorem12

private lemma cpow_half_mul_nat_sq (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (τ : ℂ) :
    (-I * ((m : ℂ) ^ 2 * (n : ℂ) * τ)) ^ (1 / 2 : ℂ) =
      ((m : ℂ) ^ 2 * (n : ℂ)) ^ (1 / 2 : ℂ) * (-I * τ) ^ (1 / 2 : ℂ) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set c : ℝ := (m : ℝ) ^ 2 * (n : ℝ)
  have hc : 0 < c := by positivity
  have hc_eq : (c : ℂ) = (m : ℂ) ^ 2 * (n : ℂ) := by
    dsimp only [c]
    push_cast
    rfl
  rw [← hc_eq, show -I * ((c : ℂ) * τ) = (c : ℂ) * (-I * τ) by ring]
  rcases eq_or_ne (-I * τ) 0 with hw | hw
  · simp [hw]
  · have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hc0 hw),
      Complex.cpow_def_of_ne_zero hc0, Complex.cpow_def_of_ne_zero hw,
      Complex.log_ofReal_mul hc hw, Complex.ofReal_log hc.le, add_mul, Complex.exp_add]

private lemma cpow_half_pow_nat (w : ℂ) (hw : w ≠ 0) :
    ∀ n : ℕ, (w ^ (1 / 2 : ℂ)) ^ n = w ^ ((n : ℂ) / 2)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, cpow_half_pow_nat w hw n, ← Complex.cpow_add _ _ hw]
    congr 1
    push_cast
    ring

private lemma prod_cpow_half_eq {w : ℂ} (hw : w ≠ 0) (n : ℕ) :
    (∏ _j : Fin n, w ^ (1 / 2 : ℂ)) = w ^ ((n : ℂ) / 2) := by
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, cpow_half_pow_nat w hw n]

private lemma cpow_one_sub_div_two (w : ℂ) (hw : w ≠ 0) (n : ℕ) :
    w ^ ((1 - (n : ℂ)) / 2) = w ^ (1 / 2 : ℂ) / w ^ ((n : ℂ) / 2) := by
  rw [sub_div, Complex.cpow_sub _ _ hw]

private lemma theta3_jacobi_imaginary_symm {z τ : ℂ} (hτ : 0 < τ.im) :
    theta3 (z / τ) (-1 / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (I * z ^ 2 / (π * τ)) * theta3 z τ := by
  have hpow : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (neg_I_mul_ne_zero hτ))
  calc
    theta3 (z / τ) (-1 / τ)
      = ((-I * τ) ^ (1 / 2 : ℂ) / (-I * τ) ^ (1 / 2 : ℂ)) *
          (cexp (I * z ^ 2 / (π * τ)) * cexp (-I * z ^ 2 / (π * τ))) *
          theta3 (z / τ) (-1 / τ) := by
        rw [div_self hpow, ← Complex.exp_add,
          show I * z ^ 2 / (π * τ) + -I * z ^ 2 / (π * τ) = 0 by ring,
          Complex.exp_zero, one_mul, one_mul]
    _ = (-I * τ) ^ (1 / 2 : ℂ) * cexp (I * z ^ 2 / (π * τ)) *
          (1 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (-I * z ^ 2 / (π * τ)) *
            theta3 (z / τ) (-1 / τ)) := by
        ring
    _ = (-I * τ) ^ (1 / 2 : ℂ) * cexp (I * z ^ 2 / (π * τ)) * theta3 z τ := by
        rw [← theta3_jacobi_imaginary z τ]

/-- **Rescaled dual circular summation formula for $\theta_3$.**
For positive integers $m, n$, $\tau \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$,
$z \in \mathbb{C}$, and $y_1, \dots, y_n \in \mathbb{C}$ satisfying $y_1 + \cdots + y_n = 0$,
\[
  \sum_{k=0}^{mn-1} q^{k^2/2} e^{2kiz}
    \prod_{j=1}^n \theta_3\left(mz + y_j + km\pi\tau \big| m^2 n \tau\right)
  = F_{m,n}(y_1, \dots, y_n \mid \tau) \theta_3(z \mid \tau).
\] -/
theorem dual_circular_summation (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) (y : Fin n → ℂ) (hy : ∑ j, y j = 0) :
    ∑ k ∈ Finset.range (m * n),
      cexp (π * I * (k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * I * z) *
        ∏ j : Fin n, theta3 ((m : ℂ) * z + y j + (k : ℂ) * (m : ℂ) * π * τ)
          ((m : ℂ) ^ 2 * (n : ℂ) * τ) =
    chanLiuF m n y τ * theta3 z τ := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hσ_pos : 0 < ((m : ℂ) ^ 2 * (n : ℂ) * τ).im := im_nat_sq_mul_nat_mul_pos m n hm hn hτ
  have hσ0 : (m : ℂ) ^ 2 * (n : ℂ) * τ ≠ 0 := fun h ↦ by simp [h] at hσ_pos
  have hτ'_pos : 0 < (-1 / ((m : ℂ) ^ 2 * (n : ℂ) * τ)).im := im_neg_one_div_pos hσ_pos
  have hy' : ∑ j : Fin n, y j / ((m : ℂ) ^ 2 * (n : ℂ) * τ) = 0 := by
    rw [← Finset.sum_div, hy, zero_div]
  have hcl := chan_liu_circular_summation m n hm hn hτ'_pos
    (z / ((m : ℂ) * (n : ℂ) * τ)) (fun j ↦ y j / ((m : ℂ) ^ 2 * (n : ℂ) * τ)) hy'
  have hrhs_arg1 : (m : ℂ) * (n : ℂ) * (z / ((m : ℂ) * (n : ℂ) * τ)) = z / τ := by
    field_simp
  have hrhs_arg2 : (m : ℂ) ^ 2 * (n : ℂ) * (-1 / ((m : ℂ) ^ 2 * (n : ℂ) * τ)) = -1 / τ := by
    field_simp
  rw [hrhs_arg1, hrhs_arg2, theta3_jacobi_imaginary_symm hτ] at hcl
  let wσ : ℂ := -I * ((m : ℂ) ^ 2 * (n : ℂ) * τ)
  have hwσ0 : wσ ≠ 0 := neg_I_mul_ne_zero hσ_pos
  have hlhs_fac : ∀ (k : ℕ) (j : Fin n),
      theta3 (z / ((m : ℂ) * (n : ℂ) * τ) + y j / ((m : ℂ) ^ 2 * (n : ℂ) * τ) +
          (k : ℂ) * π / ((m : ℂ) * (n : ℂ))) (-1 / ((m : ℂ) ^ 2 * (n : ℂ) * τ)) =
        wσ ^ (1 / 2 : ℂ) *
          cexp (I * ((m : ℂ) * z + y j + (k : ℂ) * (m : ℂ) * π * τ) ^ 2 /
            (π * ((m : ℂ) ^ 2 * (n : ℂ) * τ))) *
          theta3 ((m : ℂ) * z + y j + (k : ℂ) * (m : ℂ) * π * τ)
            ((m : ℂ) ^ 2 * (n : ℂ) * τ) := by
    intro k j
    set u : ℂ := -((m : ℂ) * z + y j + (k : ℂ) * (m : ℂ) * π * τ)
    have him := theta3_jacobi_imaginary_symm (z := u) hσ_pos
    have hu_div : u / ((m : ℂ) ^ 2 * (n : ℂ) * τ) =
        -(z / ((m : ℂ) * (n : ℂ) * τ) + y j / ((m : ℂ) ^ 2 * (n : ℂ) * τ) +
          (k : ℂ) * π / ((m : ℂ) * (n : ℂ))) := by
      dsimp only [u]
      field_simp
    have hu_sq : u ^ 2 = ((m : ℂ) * z + y j + (k : ℂ) * (m : ℂ) * π * τ) ^ 2 := by
      dsimp only [u]
      ring
    rw [hu_div, hu_sq, theta3_neg, theta3_neg] at him
    exact him
  have hprod_k : ∀ k : ℕ,
      (∏ j : Fin n, theta3 (z / ((m : ℂ) * (n : ℂ) * τ) + y j / ((m : ℂ) ^ 2 * (n : ℂ) * τ) +
          (k : ℂ) * π / ((m : ℂ) * (n : ℂ))) (-1 / ((m : ℂ) ^ 2 * (n : ℂ) * τ))) =
        wσ ^ ((n : ℂ) / 2) * cexp (I * z ^ 2 / (π * τ)) *
          cexp ((∑ j, y j ^ 2) * I / ((m : ℂ) ^ 2 * (n : ℂ) * π * τ)) *
          (cexp (π * I * (k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * I * z) *
            ∏ j : Fin n, theta3 ((m : ℂ) * z + y j + (k : ℂ) * (m : ℂ) * π * τ)
              ((m : ℂ) ^ 2 * (n : ℂ) * τ)) := by
    intro k
    simp_rw [hlhs_fac k, Finset.prod_mul_distrib, prod_cpow_half_eq hwσ0 n, ← Complex.exp_sum]
    have hexp_sum :
        (∑ j : Fin n, I * ((m : ℂ) * z + y j + (k : ℂ) * (m : ℂ) * π * τ) ^ 2 /
            (π * ((m : ℂ) ^ 2 * (n : ℂ) * τ))) =
          I * z ^ 2 / (π * τ) + (∑ j, y j ^ 2) * I / ((m : ℂ) ^ 2 * (n : ℂ) * π * τ) +
            (π * I * (k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * I * z) := by
      rw [← Finset.sum_div]
      have hsq : ∑ j : Fin n, I * ((m : ℂ) * z + y j + (k : ℂ) * (m : ℂ) * π * τ) ^ 2 =
          I * ((m : ℂ) ^ 2 * (n : ℂ) * z ^ 2 + ∑ j, y j ^ 2 +
            (k : ℂ) ^ 2 * (m : ℂ) ^ 2 * (n : ℂ) * π ^ 2 * τ ^ 2 +
            2 * (k : ℂ) * (m : ℂ) ^ 2 * (n : ℂ) * π * τ * z) := by
        have hterm : ∀ j : Fin n,
            I * ((m : ℂ) * z + y j + (k : ℂ) * (m : ℂ) * π * τ) ^ 2 =
              I * ((m : ℂ) ^ 2 * z ^ 2 + y j ^ 2 +
                (k : ℂ) ^ 2 * (m : ℂ) ^ 2 * π ^ 2 * τ ^ 2 +
                2 * (m : ℂ) * z * y j +
                2 * (k : ℂ) * (m : ℂ) ^ 2 * π * τ * z +
                2 * (k : ℂ) * (m : ℂ) * π * τ * y j) := fun j ↦ by ring
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hy, mul_zero,
          add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hsq]
      field_simp
      ring
    rw [hexp_sum, Complex.exp_add, Complex.exp_add]
    ring
  simp_rw [hprod_k, ← Finset.mul_sum] at hcl
  have hwσ_split : wσ ^ ((n : ℂ) / 2) =
      ((m : ℂ) ^ 2 * (n : ℂ)) ^ ((n : ℂ) / 2) * (-I * τ) ^ ((n : ℂ) / 2) := by
    have hmn0' : ((m : ℂ) ^ 2 * (n : ℂ)) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hm0) hn0
    rw [← prod_cpow_half_eq hwσ0 n]
    simp_rw [wσ, cpow_half_mul_nat_sq m n hm hn τ, Finset.prod_mul_distrib,
      prod_cpow_half_eq hmn0' n, prod_cpow_half_eq (neg_I_mul_ne_zero hτ) n]
  have hmn_pow0 : ((m : ℂ) ^ 2 * (n : ℂ)) ^ ((n : ℂ) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (pow_ne_zero 2 hm0) hn0))
  have hit_pow0 : (-I * τ) ^ ((n : ℂ) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (neg_I_mul_ne_zero hτ))
  set S : ℂ := ∑ k ∈ Finset.range (m * n),
    cexp (π * I * (k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * I * z) *
      ∏ j : Fin n, theta3 ((m : ℂ) * z + y j + (k : ℂ) * (m : ℂ) * π * τ)
        ((m : ℂ) ^ 2 * (n : ℂ) * τ)
  set G : ℂ := chanLiuG m n (fun j ↦ y j / ((m : ℂ) ^ 2 * (n : ℂ) * τ))
    (-1 / ((m : ℂ) ^ 2 * (n : ℂ) * τ))
  have hexp_inv :
      cexp ((∑ j, y j ^ 2) * I / ((m : ℂ) ^ 2 * (n : ℂ) * π * τ)) *
        cexp ((∑ j, y j ^ 2) / ((m : ℂ) ^ 2 * (n : ℂ) * π * τ * I)) = 1 := by
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 2
    field_simp
    simp
  have hwσ_ne : wσ ^ ((n : ℂ) / 2) ≠ 0 :=
    hwσ_split.symm.rec (mul_ne_zero hmn_pow0 hit_pow0)
  have hcancel :
      (wσ ^ ((n : ℂ) / 2) * cexp (I * z ^ 2 / (π * τ)) *
        cexp ((∑ j, y j ^ 2) * I / ((m : ℂ) ^ 2 * (n : ℂ) * π * τ))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hwσ_ne (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  rw [chanLiuF_def, cpow_one_sub_div_two (-I * τ) (neg_I_mul_ne_zero hτ) n]
  apply mul_left_cancel₀ hcancel
  calc
    (wσ ^ ((n : ℂ) / 2) * cexp (I * z ^ 2 / (π * τ)) *
        cexp ((∑ j, y j ^ 2) * I / ((m : ℂ) ^ 2 * (n : ℂ) * π * τ))) * S
      = G * ((-I * τ) ^ (1 / 2 : ℂ) * cexp (I * z ^ 2 / (π * τ)) * theta3 z τ) := hcl
    _ = (wσ ^ ((n : ℂ) / 2) * cexp (I * z ^ 2 / (π * τ)) *
          cexp ((∑ j, y j ^ 2) * I / ((m : ℂ) ^ 2 * (n : ℂ) * π * τ))) *
          ((-I * τ) ^ (1 / 2 : ℂ) / (-I * τ) ^ ((n : ℂ) / 2) /
            ((m : ℂ) ^ 2 * (n : ℂ)) ^ ((n : ℂ) / 2) *
            cexp ((∑ j, y j ^ 2) / ((m : ℂ) ^ 2 * (n : ℂ) * π * τ * I)) * G * theta3 z τ) := by
          rw [hwσ_split]
          calc
            G * ((-I * τ) ^ (1 / 2 : ℂ) * cexp (I * z ^ 2 / (π * τ)) * theta3 z τ)
              = (((m : ℂ) ^ 2 * (n : ℂ)) ^ ((n : ℂ) / 2) /
                    ((m : ℂ) ^ 2 * (n : ℂ)) ^ ((n : ℂ) / 2)) *
                  ((-I * τ) ^ ((n : ℂ) / 2) / (-I * τ) ^ ((n : ℂ) / 2)) *
                  (cexp ((∑ j, y j ^ 2) * I / ((m : ℂ) ^ 2 * (n : ℂ) * π * τ)) *
                    cexp ((∑ j, y j ^ 2) / ((m : ℂ) ^ 2 * (n : ℂ) * π * τ * I))) *
                  (cexp (I * z ^ 2 / (π * τ)) * (-I * τ) ^ (1 / 2 : ℂ) * G * theta3 z τ) := by
                  rw [div_self hmn_pow0, div_self hit_pow0, hexp_inv]
                  ring
            _ = _ := by ring

/-- **Dual circular summation formula for $\theta_3$.**
For positive integers $m, n$, $\tau \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$,
$z \in \mathbb{C}$, and $y_1, \dots, y_n \in \mathbb{C}$ satisfying $y_1 + \cdots + y_n = 0$,
\[
  \sum_{k=0}^{mn-1} q^{k^2/2} e^{2kiz}
    \prod_{j=1}^n \theta_3\left(mz + (y_j + km)\pi\tau \big| m^2 n \tau\right)
  = \frac{(-i\tau)^{(1-n)/2}}{(m^2 n)^{n/2}}
    q^{-\frac{y_1^2 + \cdots + y_n^2}{2 m^2 n}}
    G_{m,n}\!\left(\frac{y_1\pi}{m^2 n}, \dots, \frac{y_n\pi}{m^2 n}
      \Big| -\frac{1}{m^2 n \tau}\right) \theta_3(z \mid \tau).
\] -/
theorem chan_liu_dual_summation (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) (y : Fin n → ℂ) (hy : ∑ j, y j = 0) :
    ∑ k ∈ Finset.range (m * n),
      cexp (π * I * (k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * I * z) *
        ∏ j : Fin n, theta3 ((m : ℂ) * z + (y j + (k : ℂ) * (m : ℂ)) * π * τ)
          ((m : ℂ) ^ 2 * (n : ℂ) * τ) =
    ((-I * τ) ^ ((1 - (n : ℂ)) / 2) / ((m : ℂ) ^ 2 * (n : ℂ)) ^ ((n : ℂ) / 2) *
      cexp (-(π * I * τ * ∑ j, y j ^ 2) / ((m : ℂ) ^ 2 * (n : ℂ))) *
      chanLiuG m n (fun j ↦ y j * π / ((m : ℂ) ^ 2 * (n : ℂ)))
        (-1 / ((m : ℂ) ^ 2 * (n : ℂ) * τ))) * theta3 z τ := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hy' : ∑ j : Fin n, y j * π * τ = 0 := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, hy, zero_mul, zero_mul]
  have hd := dual_circular_summation m n hm hn hτ z (fun j ↦ y j * π * τ) hy'
  have hlhs :
      (∑ k ∈ Finset.range (m * n),
        cexp (π * I * (k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * I * z) *
          ∏ j : Fin n, theta3 ((m : ℂ) * z + (y j + (k : ℂ) * (m : ℂ)) * π * τ)
            ((m : ℂ) ^ 2 * (n : ℂ) * τ)) =
      ∑ k ∈ Finset.range (m * n),
        cexp (π * I * (k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * I * z) *
          ∏ j : Fin n, theta3 ((m : ℂ) * z + y j * π * τ + (k : ℂ) * (m : ℂ) * π * τ)
            ((m : ℂ) ^ 2 * (n : ℂ) * τ) :=
    Finset.sum_congr rfl fun k _ ↦ congrArg _ (Finset.prod_congr rfl fun j _ ↦ by
      congr 1
      ring)
  rw [hlhs, hd, chanLiuF_def]
  congr 1
  congr 1
  · congr 1
    have hsum_sq : ∑ j : Fin n, (y j * π * τ) ^ 2 = (∑ j, y j ^ 2) * π ^ 2 * τ ^ 2 := by
      simp_rw [mul_pow, ← Finset.sum_mul]
    rw [hsum_sq]
    congr 1
    have hden1 : (m : ℂ) ^ 2 * (n : ℂ) * π * τ * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hm0) hn0) hpi) hτ0)
        I_ne_zero
    have hden2 : (m : ℂ) ^ 2 * (n : ℂ) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hm0) hn0
    rw [div_eq_div_iff hden1 hden2]
    have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
    linear_combination
      ((∑ j, y j ^ 2) * (m : ℂ) ^ 2 * (n : ℂ) * π ^ 2 * τ ^ 2) * hI2
  · congr 1
    ext j
    field_simp

/-- Disproof of the conjectured identity
$\theta_3(2z \mid 4\tau) + \theta_2(2z \mid 4\tau) = (1 + q)\theta_3(z \mid \tau)$
for every $\tau$ with $\mathrm{Im}\,\tau > 0$ and every $z$ with $\theta_3(z \mid \tau) \neq 0$. -/
theorem theta3_two_mul_add_theta2_two_mul_ne {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : theta3 z τ ≠ 0) :
    theta3 (2 * z) (4 * τ) + theta2 (2 * z) (4 * τ) ≠
      (1 + cexp (2 * π * I * τ)) * theta3 z τ := by
  intro heq
  rw [← theta3_eq_theta3_add_theta2 z hτ] at heq
  have h1q : 1 + cexp (2 * π * I * τ) = 1 := by
    apply mul_right_cancel₀ hz
    simpa [one_mul] using heq.symm
  have hq0 : cexp (2 * π * I * τ) = 0 := add_eq_left.mp h1q
  exact Complex.exp_ne_zero (2 * π * I * τ) hq0

/-- Concrete counterexample showing that
$\theta_3(2z \mid 4\tau) + \theta_2(2z \mid 4\tau) = (1 + q)\theta_3(z \mid \tau)$ fails at
$\tau = i, z = 0$. -/
theorem exists_theta3_two_mul_add_theta2_two_mul_ne :
    ∃ (τ : ℂ) (_ : 0 < τ.im) (z : ℂ),
      theta3 (2 * z) (4 * τ) + theta2 (2 * z) (4 * τ) ≠
        (1 + cexp (2 * π * I * τ)) * theta3 z τ :=
  ⟨I, by simp, 0, theta3_two_mul_add_theta2_two_mul_ne (by simp) (theta3_zero_ne_zero (by simp))⟩

private def negSubtypeEquiv {n : ℕ} (k : ℕ) :
    {r : Fin n → ℤ // ∑ j, r j = -(k : ℤ)} ≃ {r : Fin n → ℤ // ∑ j, r j = (k : ℤ)} where
  toFun r := ⟨fun j ↦ -r.1 j, by simp [Finset.sum_neg_distrib, r.2]⟩
  invFun r := ⟨fun j ↦ -r.1 j, by simp [Finset.sum_neg_distrib, r.2]⟩
  left_inv r := by ext j; simp
  right_inv r := by ext j; simp

private lemma prod_nat_sum_zero_iff {m : ℕ} (hm : 0 < m) (S : ℤ) (k' l : ℕ) (hl : l < m) :
    (m : ℤ) * S + (((k' * m + l : ℕ) : ℤ)) = 0 ↔ l = 0 ∧ S = -(k' : ℤ) := by
  have hm0 : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm.ne'
  constructor
  · intro h
    have hrearr : ((l : ℤ)) = ((m : ℤ) * S + (((k' * m + l : ℕ) : ℤ))) -
        (m : ℤ) * (S + (k' : ℤ)) := by
      push_cast
      ring
    have hl0 : l = 0 := by
      have hl_nonneg : (0 : ℤ) ≤ l := Int.natCast_nonneg l
      have hl_lt : (l : ℤ) < m := Int.ofNat_lt.mpr hl
      have hmod : (l : ℤ) = (l : ℤ) % (m : ℤ) := (Int.emod_eq_of_lt hl_nonneg hl_lt).symm
      have hzero : (l : ℤ) = 0 := by
        rw [hmod, hrearr, h, zero_sub,
          show -((m : ℤ) * (S + (k' : ℤ))) = (m : ℤ) * -(S + (k' : ℤ)) by ring,
          Int.mul_emod_right]
      omega
    subst hl0
    refine ⟨rfl, ?_⟩
    have hmul0 : (m : ℤ) * (S + (k' : ℤ)) = 0 := by
      push_cast at h
      linear_combination h
    rcases mul_eq_zero.mp hmul0 with hmz | hsk
    · exact False.elim (hm0 hmz)
    · exact eq_neg_of_add_eq_zero_left hsk
  · rintro ⟨rfl, rfl⟩
    push_cast
    ring

private lemma continuous_prod_finset {α : Type*} [TopologicalSpace α] {ι : Type*}
    (s : Finset ι) (g : ι → α → ℂ) (hg : ∀ j ∈ s, Continuous (g j)) :
    Continuous (fun x ↦ ∏ j ∈ s, g j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have h1 : ∀ j ∈ s, Continuous (g j) := fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul (ih h1)

private lemma intervalIntegral_finset_sum_cont {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ k ∈ s, Continuous (f k)) :
    ∫ x in (0 : ℝ)..π, ∑ k ∈ s, f k x = ∑ k ∈ s, ∫ x in (0 : ℝ)..π, f k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : ∀ k ∈ s, Continuous (f k) := fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    have hcont_sum : Continuous (fun x ↦ ∑ k ∈ s, f k x) := by
      have hfn : Continuous (∑ k ∈ s, fun x ↦ f k x) :=
        Finset.sum_induction (fun k x ↦ f k x) (fun g : ℝ → ℂ ↦ Continuous g)
          (fun _ _ ha hb ↦ ha.add hb) continuous_const fun k hk ↦ h1 k hk
      convert hfn using 1
      ext x
      simp
    simp_rw [Finset.sum_insert ha]
    rw [intervalIntegral.integral_add ((hf a (Finset.mem_insert_self a s)).intervalIntegrable 0 π)
      (hcont_sum.intervalIntegrable 0 π), ih h1]

/-- **Series representation of the dual circular summation factor $F_{m,n}$.**
For positive integers $m, n$, $\tau \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$, and
$y_1, \dots, y_n \in \mathbb{C}$ with $\sum_{j=1}^n y_j = 0$, the modular-inversion formula
`chanLiuF` agrees identically with the $q$-series formula `chanLiuFSeries`:
\[
  F_{m,n}(y_1, \dots, y_n \mid \tau)
  = \sum_{k=0}^{n-1} q^{-m^2 k^2 / 2}
    \sum_{\substack{r_1, \dots, r_n \in \mathbb{Z} \\ r_1 + \cdots + r_n = k}}
      q^{\frac{1}{2} m^2 n (r_1^2 + \cdots + r_n^2)}
      e^{-2i(r_1 y_1 + \cdots + r_n y_n)}.
\] -/
theorem chanLiuF_eq_chanLiuFSeries (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    {τ : ℂ} (hτ : 0 < τ.im) (y : Fin n → ℂ) (hy : ∑ j, y j = 0) :
    chanLiuF m n y τ = chanLiuFSeries m n y τ := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let σ : ℂ := (m : ℂ) ^ 2 * (n : ℂ) * τ
  have hσ : 0 < σ.im := im_nat_sq_mul_nat_mul_pos m n hm hn hτ
  let coeff : ℕ → (Fin n → ℤ) → ℂ := fun k r ↦
    cexp (π * I * (k : ℂ) ^ 2 * τ + π * I * σ * ∑ j, (r j : ℂ) ^ 2 +
      2 * I * ∑ j, (y j + (k : ℂ) * (m : ℂ) * π * τ) * (r j : ℂ))
  have hlhs_int :
      (∫ x in (0 : ℝ)..π, chanLiuF m n y τ * theta3 (x : ℂ) τ) = chanLiuF m n y τ * π := by
    rw [intervalIntegral.integral_const_mul, integral_zero_pi_theta3 hτ]
  have hexpand_x : ∀ (k : ℕ) (x : ℝ),
      cexp (π * I * (k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * I * (x : ℂ)) *
          ∏ j : Fin n, theta3 ((m : ℂ) * (x : ℂ) + y j + (k : ℂ) * (m : ℂ) * π * τ) σ =
        ∑' r : Fin n → ℤ,
          coeff k r * cexp (2 * ((m : ℤ) * ∑ j, r j + (k : ℤ) : ℂ) * I * (x : ℂ)) := by
    intro k x
    rw [prod_theta3_eq_tsum _ hσ, ← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    dsimp only [coeff]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hlin : ∑ j : Fin n, ((m : ℂ) * (x : ℂ) + y j + (k : ℂ) * (m : ℂ) * π * τ) * (r j : ℂ) =
        (m : ℂ) * (x : ℂ) * ((∑ j, r j : ℤ) : ℂ) +
          ∑ j, (y j + (k : ℂ) * (m : ℂ) * π * τ) * (r j : ℂ) := by
      have ht : ∀ j : Fin n,
          ((m : ℂ) * (x : ℂ) + y j + (k : ℂ) * (m : ℂ) * π * τ) * (r j : ℂ) =
            (m : ℂ) * (x : ℂ) * (r j : ℂ) +
              (y j + (k : ℂ) * (m : ℂ) * π * τ) * (r j : ℂ) := fun j ↦ by ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
      push_cast
      ring
    rw [hlin]
    push_cast
    ring
  have hint_k : ∀ k : ℕ,
      (∫ x in (0 : ℝ)..π,
        cexp (π * I * (k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * I * (x : ℂ)) *
          ∏ j : Fin n, theta3 ((m : ℂ) * (x : ℂ) + y j + (k : ℂ) * (m : ℂ) * π * τ) σ) =
        ∑' r : Fin n → ℤ,
          if (m : ℤ) * ∑ j, r j + (k : ℤ) = 0 then coeff k r * (π : ℂ) else 0 := by
    intro k
    simp_rw [hexpand_x k]
    let f : (Fin n → ℤ) → ℝ → ℂ := fun r x ↦
      coeff k r * cexp (2 * ((m : ℤ) * ∑ j, r j + (k : ℤ) : ℂ) * I * (x : ℂ))
    let u : (Fin n → ℤ) → ℝ := fun r ↦ ‖coeff k r‖
    have hu : Summable u := by
      have hexp_split : ∀ r : Fin n → ℤ, coeff k r =
          cexp (π * I * (k : ℂ) ^ 2 * τ) *
            cexp (π * I * σ * ∑ j, (r j : ℂ) ^ 2 +
              2 * I * ∑ j, (y j + (k : ℂ) * (m : ℂ) * π * τ) * (r j : ℂ)) := fun r ↦ by
        dsimp only [coeff]
        rw [← Complex.exp_add]
        congr 1
        ring
      have h0 := (summable_multi_theta3
        (fun j ↦ y j + (k : ℂ) * (m : ℂ) * π * τ) hσ).norm.mul_left
        ‖cexp (π * I * (k : ℂ) ^ 2 * τ)‖
      refine h0.congr fun r ↦ ?_
      dsimp only [u]
      rw [hexp_split r, norm_mul]
    have hnorm : ∀ (r : Fin n → ℤ) (x : ℝ), ‖f r x‖ = u r := fun r x ↦ by
      dsimp only [f, u]
      have hre : (2 * ((m : ℤ) * ∑ j, r j + (k : ℤ) : ℂ) * I * (x : ℂ)).re = 0 := by
        simp [Complex.mul_re]
      rw [norm_mul]
      simp_rw [Complex.norm_exp]
      rw [hre, Real.exp_zero, mul_one]
    rw [intervalIntegral_zero_pi_tsum_const_norm f (fun r ↦ by fun_prop) u hu hnorm]
    refine tsum_congr fun r ↦ ?_
    dsimp only [f]
    have hexp_int : ∀ x : ℝ,
        cexp (2 * ((m : ℤ) * ∑ j, r j + (k : ℤ) : ℂ) * I * (x : ℂ)) =
          cexp (2 * (((m : ℤ) * ∑ j, r j + (k : ℤ) : ℤ) : ℂ) * I * (x : ℂ)) := fun x ↦ by
      push_cast
      rfl
    simp_rw [hexp_int]
    rw [intervalIntegral.integral_const_mul, integral_zero_pi_cexp_two_mul_int]
    split_ifs <;> simp
  have hrhs_int :
      (∫ x in (0 : ℝ)..π,
        ∑ k ∈ Finset.range (m * n),
          cexp (π * I * (k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * I * (x : ℂ)) *
            ∏ j : Fin n, theta3 ((m : ℂ) * (x : ℂ) + y j + (k : ℂ) * (m : ℂ) * π * τ) σ) =
      (∑ k ∈ Finset.range (m * n),
        ∑' r : Fin n → ℤ,
          if (m : ℤ) * ∑ j, r j + (k : ℤ) = 0 then coeff k r else 0) * (π : ℂ) := by
    have hcont_f : ∀ k ∈ Finset.range (m * n), Continuous (fun x : ℝ ↦
        cexp (π * I * (k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * I * (x : ℂ)) *
          ∏ j : Fin n, theta3 ((m : ℂ) * (x : ℂ) + y j + (k : ℂ) * (m : ℂ) * π * τ) σ) :=
      fun k _ ↦ by
        have hcont_j : ∀ j ∈ Finset.univ, Continuous (fun x : ℝ ↦
            theta3 ((m : ℂ) * (x : ℂ) + y j + (k : ℂ) * (m : ℂ) * π * τ) σ) := by
          intro j _
          simp_rw [theta3_def]
          rw [continuous_iff_continuousAt]
          intro x
          exact ContinuousAt.comp
            (g := fun p : ℂ × ℂ ↦ jacobiTheta₂ p.1 p.2)
            (f := fun x : ℝ ↦
              (((m : ℂ) * (x : ℂ) + y j + (k : ℂ) * (m : ℂ) * π * τ) / π, σ))
            (continuousAt_jacobiTheta₂ _ hσ)
            (ContinuousAt.prodMk (by fun_prop) continuousAt_const)
        exact Continuous.mul (by fun_prop) (continuous_prod_finset Finset.univ _ hcont_j)
    rw [intervalIntegral_finset_sum_cont (Finset.range (m * n)) _ hcont_f]
    simp_rw [hint_k, ← ite_zero_mul, tsum_mul_right, ← Finset.sum_mul]
  have hpi_eq : chanLiuF m n y τ * π =
      (∑ k ∈ Finset.range (m * n),
        ∑' r : Fin n → ℤ,
          if (m : ℤ) * ∑ j, r j + (k : ℤ) = 0 then coeff k r else 0) * (π : ℂ) := by
    rw [← hlhs_int, ← hrhs_int]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    exact (dual_circular_summation m n hm hn hτ (x : ℂ) y hy).symm
  have hF_eq : chanLiuF m n y τ =
      ∑ k ∈ Finset.range (m * n),
        ∑' r : Fin n → ℤ,
          if (m : ℤ) * ∑ j, r j + (k : ℤ) = 0 then coeff k r else 0 :=
    mul_right_cancel₀ hpi hpi_eq
  rw [hF_eq, chanLiuFSeries_def]
  have hfin : (∑ k ∈ Finset.range (m * n),
      ∑' r : Fin n → ℤ, if (m : ℤ) * ∑ j, r j + (k : ℤ) = 0 then coeff k r else 0) =
      ∑ k' : Fin n, ∑ l : Fin m,
        ∑' r : Fin n → ℤ,
          if (m : ℤ) * ∑ j, r j + (((k' * m + l : ℕ) : ℤ)) = 0 then
            coeff (k' * m + l) r else 0 := by
    let e : Fin n × Fin m ≃ Fin (m * n) :=
      finProdFinEquiv.trans (finCongr (Nat.mul_comm n m))
    rw [← Fin.sum_univ_eq_sum_range, ← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp [e, finProdFinEquiv, add_comm, mul_comm]
  rw [hfin, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  have hl_sum : (∑ l : Fin m,
      ∑' r : Fin n → ℤ,
        if (m : ℤ) * ∑ j, r j + (((k' * m + l : ℕ) : ℤ)) = 0 then
          coeff (k' * m + l) r else 0) =
      ∑' r : Fin n → ℤ,
        if ∑ j, r j = -(k' : ℤ) then coeff (k' * m) r else 0 := by
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp only [add_zero]
      refine tsum_congr fun r ↦ ?_
      have hiff := prod_nat_sum_zero_iff hm (∑ j, r j) k'.1 0 hm
      simp only [add_zero, true_and] at hiff
      simp only [hiff]
    · intro l _ hl0
      have hl_ne : l.1 ≠ 0 := fun h ↦ hl0 (Fin.ext h)
      refine Eq.trans (tsum_congr fun r ↦ ite_eq_right_iff.mpr fun h0 ↦ ?_) tsum_zero
      rw [prod_nat_sum_zero_iff hm _ k'.1 l.1 l.2] at h0
      exact False.elim (hl_ne h0.1)
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hind_k' :
      (fun r : Fin n → ℤ ↦ if ∑ j, r j = -(k' : ℤ) then coeff (k' * m) r else 0) =
      ({r : Fin n → ℤ | ∑ j, r j = -(k' : ℤ)}).indicator (coeff (k' * m)) := by
    ext r
    simp [Set.indicator_apply]
  rw [hl_sum, hind_k', ← tsum_subtype]
  let ek := setOfEquivSubtype (fun r : Fin n → ℤ ↦ ∑ j, r j = -(k' : ℤ))
  have hsub_eq :
      (∑' r : {r : Fin n → ℤ | ∑ j, r j = -(k' : ℤ)}, coeff (k' * m) r.1) =
        ∑' r : {r : Fin n → ℤ // ∑ j, r j = -(k' : ℤ)}, coeff (k' * m) r.1 :=
    calc
      (∑' r : {r : Fin n → ℤ | ∑ j, r j = -(k' : ℤ)}, coeff (k' * m) r.1)
        = ∑' r : {r : Fin n → ℤ | ∑ j, r j = -(k' : ℤ)}, coeff (k' * m) (ek r).1 :=
          tsum_congr fun r ↦ rfl
      _ = ∑' r : {r : Fin n → ℤ // ∑ j, r j = -(k' : ℤ)}, coeff (k' * m) r.1 :=
          ek.tsum_eq (fun r ↦ coeff (k' * m) r.1)
  have heq := (negSubtypeEquiv k'.1).symm.tsum_eq
    (f := fun r : {r : Fin n → ℤ // ∑ j, r j = -(k' : ℤ)} ↦ coeff (k' * m) r.1)
  rw [hsub_eq, ← heq, ← tsum_mul_left]
  refine tsum_congr fun r ↦ ?_
  dsimp only [negSubtypeEquiv, Equiv.coe_fn_symm_mk, coeff, σ]
  rw [← Complex.exp_add]
  congr 1
  have hrsum : ∑ j : Fin n, (r.1 j : ℂ) = (k' : ℂ) := by
    have h0 : ((∑ j : Fin n, r.1 j : ℤ) : ℂ) = (k' : ℂ) := by rw [r.2]; simp
    simpa using h0
  have hsq : ∑ j : Fin n, ((-r.1 j : ℤ) : ℂ) ^ 2 = ∑ j : Fin n, (r.1 j : ℂ) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  have hlin : ∑ j : Fin n, (y j + ((k' * m : ℕ) : ℂ) * (m : ℂ) * π * τ) * ((-r.1 j : ℤ) : ℂ) =
      -(∑ j : Fin n, (r.1 j : ℂ) * y j) - (k' : ℂ) ^ 2 * (m : ℂ) ^ 2 * π * τ := by
    have ht : ∀ j : Fin n,
        (y j + ((k' * m : ℕ) : ℂ) * (m : ℂ) * π * τ) * ((-r.1 j : ℤ) : ℂ) =
          -((r.1 j : ℂ) * y j) - (k' : ℂ) * (m : ℂ) ^ 2 * π * τ * (r.1 j : ℂ) := by
      intro j
      push_cast
      ring
    simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, hrsum]
    ring
  rw [hsq, hlin]
  push_cast
  ring

/-- Rescaled dual circular summation identity with the $q$-series expansion `chanLiuFSeries` on
the right-hand side. -/
theorem dual_circular_summation_series (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) (y : Fin n → ℂ) (hy : ∑ j, y j = 0) :
    ∑ k ∈ Finset.range (m * n),
      cexp (π * I * (k : ℂ) ^ 2 * τ + 2 * (k : ℂ) * I * z) *
        ∏ j : Fin n, theta3 ((m : ℂ) * z + y j + (k : ℂ) * (m : ℂ) * π * τ)
          ((m : ℂ) ^ 2 * (n : ℂ) * τ) =
    chanLiuFSeries m n y τ * theta3 z τ := by
  rw [dual_circular_summation m n hm hn hτ z y hy, chanLiuF_eq_chanLiuFSeries m n hm hn hτ y hy]

/-- **Imaginary transformation formula for $G_{m,n}$.**
For positive integers $m, n$, $\tau \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$, and
$y_1, \dots, y_n \in \mathbb{C}$ with $\sum_{j=1}^n y_j = 0$,
\[
  G_{m,n}\!\left(\frac{y_1}{m^2 n \tau}, \dots, \frac{y_n}{m^2 n \tau}
    \Big| -\frac{1}{m^2 n \tau}\right)
  = \frac{(m^2 n)^{n/2}}{(-i\tau)^{(1-n)/2}}
    \exp\!\left(\frac{(y_1^2 + \cdots + y_n^2)i}{m^2 n \pi \tau}\right)
    \sum_{k=0}^{n-1} q^{-m^2 k^2 / 2}
    \sum_{\substack{r_1, \dots, r_n \in \mathbb{Z} \\ r_1 + \cdots + r_n = k}}
      q^{\frac{1}{2} m^2 n (r_1^2 + \cdots + r_n^2)}
      e^{-2i(r_1 y_1 + \cdots + r_n y_n)}.
\] -/
theorem chanLiuG_neg_inv_eq (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    {τ : ℂ} (hτ : 0 < τ.im) (y : Fin n → ℂ) (hy : ∑ j, y j = 0) :
    chanLiuG m n (fun j ↦ y j / ((m : ℂ) ^ 2 * (n : ℂ) * τ))
      (-1 / ((m : ℂ) ^ 2 * (n : ℂ) * τ)) =
    ((m : ℂ) ^ 2 * (n : ℂ)) ^ ((n : ℂ) / 2) / (-I * τ) ^ ((1 - (n : ℂ)) / 2) *
      cexp ((∑ j, y j ^ 2) * I / ((m : ℂ) ^ 2 * (n : ℂ) * π * τ)) *
      chanLiuFSeries m n y τ := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hF := chanLiuF_eq_chanLiuFSeries m n hm hn hτ y hy
  rw [chanLiuF_def] at hF
  have hnum0 : (-I * τ) ^ ((1 - (n : ℂ)) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (neg_I_mul_ne_zero hτ))
  have hden0 : ((m : ℂ) ^ 2 * (n : ℂ)) ^ ((n : ℂ) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (pow_ne_zero 2 hm0) hn0))
  have hexp0 : cexp ((∑ j, y j ^ 2) / ((m : ℂ) ^ 2 * (n : ℂ) * π * τ * I)) ≠ 0 :=
    Complex.exp_ne_zero _
  have hpref0 : (-I * τ) ^ ((1 - (n : ℂ)) / 2) / ((m : ℂ) ^ 2 * (n : ℂ)) ^ ((n : ℂ) / 2) *
      cexp ((∑ j, y j ^ 2) / ((m : ℂ) ^ 2 * (n : ℂ) * π * τ * I)) ≠ 0 :=
    mul_ne_zero (div_ne_zero hnum0 hden0) hexp0
  have hexp_inv :
      cexp ((∑ j, y j ^ 2) / ((m : ℂ) ^ 2 * (n : ℂ) * π * τ * I)) *
        cexp ((∑ j, y j ^ 2) * I / ((m : ℂ) ^ 2 * (n : ℂ) * π * τ)) = 1 := by
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 2
    field_simp
    simp
  apply mul_left_cancel₀ hpref0
  calc
    ((-I * τ) ^ ((1 - (n : ℂ)) / 2) / ((m : ℂ) ^ 2 * (n : ℂ)) ^ ((n : ℂ) / 2) *
        cexp ((∑ j, y j ^ 2) / ((m : ℂ) ^ 2 * (n : ℂ) * π * τ * I))) *
        chanLiuG m n (fun j ↦ y j / ((m : ℂ) ^ 2 * (n : ℂ) * τ))
          (-1 / ((m : ℂ) ^ 2 * (n : ℂ) * τ))
      = chanLiuFSeries m n y τ := hF
    _ = (((-I * τ) ^ ((1 - (n : ℂ)) / 2) / (-I * τ) ^ ((1 - (n : ℂ)) / 2)) *
          (((m : ℂ) ^ 2 * (n : ℂ)) ^ ((n : ℂ) / 2) / ((m : ℂ) ^ 2 * (n : ℂ)) ^ ((n : ℂ) / 2)) *
          (cexp ((∑ j, y j ^ 2) / ((m : ℂ) ^ 2 * (n : ℂ) * π * τ * I)) *
            cexp ((∑ j, y j ^ 2) * I / ((m : ℂ) ^ 2 * (n : ℂ) * π * τ)))) *
          chanLiuFSeries m n y τ := by
          rw [div_self hnum0, div_self hden0, hexp_inv, one_mul, one_mul, one_mul]
    _ = ((-I * τ) ^ ((1 - (n : ℂ)) / 2) / ((m : ℂ) ^ 2 * (n : ℂ)) ^ ((n : ℂ) / 2) *
          cexp ((∑ j, y j ^ 2) / ((m : ℂ) ^ 2 * (n : ℂ) * π * τ * I))) *
          (((m : ℂ) ^ 2 * (n : ℂ)) ^ ((n : ℂ) / 2) / (-I * τ) ^ ((1 - (n : ℂ)) / 2) *
            cexp ((∑ j, y j ^ 2) * I / ((m : ℂ) ^ 2 * (n : ℂ) * π * τ)) *
            chanLiuFSeries m n y τ) := by
          ring

end Theorem21AndTheorem12

end Papers.arxiv_1202_1869

end
