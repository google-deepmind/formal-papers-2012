module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard S. Cohl, "Fourier expansions for a
   logarithmic fundamental solution of the polyharmonic equation", arXiv:1202.1811v1,
   https://arxiv.org/abs/1202.1811. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import PaperLib.Analysis.SpecialFunctions.LegendreFirstKind.AzimuthalFourier
public import Papers.arxiv_1202_1811.LogarithmicPolynomials

import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Algebraic Approach to Logarithmic Fourier Series (Cohl, arXiv:1202.1811v1, Section 3)

This module formalizes Section 3 (*"Algebraic approach to the logarithmic Fourier series"*) of
Howard S. Cohl's paper *"Fourier expansions for a logarithmic fundamental solution of the
polyharmonic equation"* (`arXiv:1202.1811v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and strictly inside `namespace Papers.arxiv_1202_1811`.

## Main declarations

* Hyperbolic coordinate identities and cosine product-to-sum:
  `sinh_eq_sqrt_cosh_sq_sub_one`, `exp_eq_cosh_add_sqrt`, `exp_neg_eq_cosh_sub_sqrt`,
  `eq_log_cosh_add_sqrt`, `cos_mul_cos_eq_half_add`.
* Index regions and algebraic coefficient carriers on $(1, \infty)$:
  `triangularRegion`, `card_triangularRegion`, `rectangularRegion`,
  `not_mem_strict_rectangular_region`, `shifted_pair_mem_triangular_or_rectangular`, `frakr`,
  `endingFn`, `coeffD`, `coeffE`, `frakP`, `frakQ`, together with `prod_Icc_eq_mul_sq_sub`,
  `prod_Icc_eq_factorial_div`, `endingFn_eq_factorial_mul_frakr`, and hyperbolic `@[simp]` /
  `cosh` specializations (`frakr_cosh`, `endingFn_cosh`, `frakP_cosh_of_gt`, `frakQ_cosh`).
* General algebraic Fourier expansions and absolute coefficient summability:
  `cosh_sub_cos_pow_log_double_sum`, `summable_abs_frakP`, `summable_abs_frakQ`,
  `hasSum_frakP_cosh_sub_cos_pow_log`, `algebraic_log_fourier_frakr`,
  `algebraic_log_fourier_logPoly`, `hasSum_frakQ_cosh_sub_cos_pow_log`.
* Low-degree algebraic expansions ($p = 0, 1, 2$) and companion reciprocal series ($q = 1, 2, 3$):
  `log_cosh_sub_cos_fourier`, `inv_cosh_sub_cos_fourier`, `log_fourier_p1`,
  `inv_cosh_sub_cos_sq_fourier`, `log_fourier_p2`, `inv_cosh_sub_cos_cube_fourier`.
-/

public section

noncomputable section

namespace Papers.arxiv_1202_1811

open Finset Polynomial
open scoped Nat

/-! ### 1. Hyperbolic Coordinate Identities & Cosine Product-to-Sum -/

/-- Hyperbolic coordinate identity $\sinh\eta = \sqrt{\cosh^2\eta - 1}$ for $0 < \eta$. -/
theorem sinh_eq_sqrt_cosh_sq_sub_one {η : ℝ} (hη : 0 < η) :
    Real.sinh η = Real.sqrt ((Real.cosh η) ^ 2 - 1) := by
  have h1 : (Real.cosh η) ^ 2 - 1 = (Real.sinh η) ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq η]
  rw [h1, Real.sqrt_sq (Real.sinh_pos_iff.mpr hη).le]

/-- Exponential identity $e^\eta = \cosh\eta + \sqrt{\cosh^2\eta - 1}$ for $0 < \eta$. -/
theorem exp_eq_cosh_add_sqrt {η : ℝ} (hη : 0 < η) :
    Real.exp η = Real.cosh η + Real.sqrt ((Real.cosh η) ^ 2 - 1) := by
  rw [← sinh_eq_sqrt_cosh_sq_sub_one hη, Real.cosh_add_sinh]

/-- Reciprocal exponential identity $e^{-\eta} = \cosh\eta - \sqrt{\cosh^2\eta - 1}$ for
$0 < \eta$. -/
theorem exp_neg_eq_cosh_sub_sqrt {η : ℝ} (hη : 0 < η) :
    Real.exp (-η) = Real.cosh η - Real.sqrt ((Real.cosh η) ^ 2 - 1) := by
  rw [← sinh_eq_sqrt_cosh_sq_sub_one hη, Real.cosh_sub_sinh]

/-- Logarithmic coordinate identity $\eta = \log(\cosh\eta + \sqrt{\cosh^2\eta - 1})$ for
$0 < \eta$. -/
theorem eq_log_cosh_add_sqrt {η : ℝ} (hη : 0 < η) :
    η = Real.log (Real.cosh η + Real.sqrt ((Real.cosh η) ^ 2 - 1)) := by
  rw [← exp_eq_cosh_add_sqrt hη, Real.log_exp]

/-- Product-to-sum cosine identity
$\cos(n\psi)\cos\psi = \frac{1}{2}(\cos((n + 1)\psi) + \cos((n - 1)\psi))$ for `n : ℤ`. -/
theorem cos_mul_cos_eq_half_add (n : ℤ) (ψ : ℝ) :
    Real.cos ((n : ℝ) * ψ) * Real.cos ψ =
      (1 / 2 : ℝ) * (Real.cos (((n + 1 : ℤ) : ℝ) * ψ) + Real.cos (((n - 1 : ℤ) : ℝ) * ψ)) := by
  have h := Real.two_mul_cos_mul_cos ((n : ℝ) * ψ) ψ
  rw [show (n : ℝ) * ψ + ψ = ((n + 1 : ℤ) : ℝ) * ψ by push_cast; ring,
    show (n : ℝ) * ψ - ψ = ((n - 1 : ℤ) : ℝ) * ψ by push_cast; ring] at h
  linarith

/-! ### 2. Index Regions and Algebraic Coefficient Functions -/

/-- The finite triangular index region
$\mathcal{A} = \{(k, n) \in \mathbb{Z}^2 : -p \le k \le p - 1,\ k + 1 \le n \le p\}$. -/
def triangularRegion (p : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(p : ℤ)) ((p : ℤ) - 1)).biUnion fun k ↦
    (Finset.Icc (k + 1) (p : ℤ)).map ⟨fun n ↦ (k, n), fun _ _ h ↦ (Prod.mk.inj h).2⟩

/-- Membership characterization for `triangularRegion p`. -/
@[simp, grind =]
theorem mem_triangularRegion {p : ℕ} {q : ℤ × ℤ} :
    q ∈ triangularRegion p ↔
      -(p : ℤ) ≤ q.1 ∧ q.1 ≤ (p : ℤ) - 1 ∧ q.1 + 1 ≤ q.2 ∧ q.2 ≤ (p : ℤ) := by
  simp only [triangularRegion, mem_biUnion, mem_Icc, mem_map]
  exact ⟨fun ⟨_, hk, _, hn, h⟩ ↦ h ▸ ⟨hk.1, hk.2, hn.1, hn.2⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨q.1, ⟨h1, h2⟩, q.2, ⟨h3, h4⟩, Prod.eta q⟩⟩

/-- Definitional unfolding of `triangularRegion`. -/
theorem triangularRegion_def (p : ℕ) :
    triangularRegion p =
      (Finset.Icc (-(p : ℤ)) ((p : ℤ) - 1)).biUnion fun k ↦
        (Finset.Icc (k + 1) (p : ℤ)).map ⟨fun n ↦ (k, n), fun _ _ h ↦ (Prod.mk.inj h).2⟩ :=
  (rfl)

/-- The triangular region $\mathcal{A}$ contains $p(2p + 1)$ integer lattice points. -/
theorem card_triangularRegion (p : ℕ) : (triangularRegion p).card = p * (2 * p + 1) := by
  have hgauss : ∀ q : ℕ, ∑ j ∈ Finset.range (2 * q), (j + 1) = q * (2 * q + 1) := fun q ↦ by
    induction q with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, sum_range_succ, sum_range_succ, ih]; ring
  rw [triangularRegion_def, card_biUnion]
  · simp only [card_map, Int.card_Icc]
    have hsum : ∑ x ∈ Finset.Icc (-(p : ℤ)) ((p : ℤ) - 1), ((p : ℤ) + 1 - (x + 1)).toNat =
        ∑ j ∈ Finset.range (2 * p), (j + 1) :=
      Finset.sum_bij (fun x _ ↦ ((p : ℤ) - 1 - x).toNat)
        (fun x hx ↦ by rw [mem_Icc] at hx; rw [mem_range]; omega)
        (fun x₁ hx₁ x₂ hx₂ _ ↦ by rw [mem_Icc] at hx₁ hx₂; omega)
        (fun j hj ↦ by
          rw [mem_range] at hj; exact ⟨(p : ℤ) - 1 - (j : ℤ), by rw [mem_Icc]; omega, by omega⟩)
        (fun x hx ↦ by rw [mem_Icc] at hx; omega)
    rw [hsum, hgauss]
  · intro k₁ _ k₂ _ hne s hs₁ hs₂ q hq
    rcases mem_map.mp (hs₁ hq) with ⟨_, _, rfl⟩
    rcases mem_map.mp (hs₂ hq) with ⟨_, _, h2⟩
    exact False.elim (hne (Prod.mk.inj h2).1.symm)

/-- The infinite rectangular index region
$\mathcal{B} = \{(k, n) \in \mathbb{Z}^2 : -p \le k \le p,\ p + 1 \le n\}$ (with the boundary
inequality $p + 1 \le n$ rather than strict $p + 1 < n$ so that the slice $n = p + 1$ is
included). -/
def rectangularRegion (p : ℕ) : Set (ℤ × ℤ) :=
  {q | -(p : ℤ) ≤ q.1 ∧ q.1 ≤ (p : ℤ) ∧ (p + 1 : ℤ) ≤ q.2}

/-- Definitional unfolding of `rectangularRegion`. -/
theorem rectangularRegion_def (p : ℕ) :
    rectangularRegion p = {q | -(p : ℤ) ≤ q.1 ∧ q.1 ≤ (p : ℤ) ∧ (p + 1 : ℤ) ≤ q.2} := (rfl)

/-- Membership characterization for `rectangularRegion p`. -/
@[simp, grind =]
theorem mem_rectangularRegion {p : ℕ} {q : ℤ × ℤ} :
    q ∈ rectangularRegion p ↔ -(p : ℤ) ≤ q.1 ∧ q.1 ≤ (p : ℤ) ∧ (p + 1 : ℤ) ≤ q.2 := Iff.rfl

/-- Concrete witness that the strict inequality `p + 1 < n` omits the valid shifted lattice point
`(0, p + 1)` (coming from `k = 0` and unshifted mode `m = p + 1 ≥ 1`), whereas `(0, p + 1)` lies
in neither `triangularRegion p` nor `{q | -p ≤ q.1 ∧ q.1 ≤ p ∧ p + 1 < q.2}`. -/
theorem not_mem_strict_rectangular_region (p : ℕ) :
    ((0 : ℤ), ((p + 1 : ℕ) : ℤ)) ∈ rectangularRegion p ∧
      ((0 : ℤ), ((p + 1 : ℕ) : ℤ)) ∉ (triangularRegion p : Set (ℤ × ℤ)) ∧
      ((0 : ℤ), ((p + 1 : ℕ) : ℤ)) ∉
        ({q : ℤ × ℤ | -(p : ℤ) ≤ q.1 ∧ q.1 ≤ (p : ℤ) ∧ ((p + 1 : ℕ) : ℤ) < q.2}) := by
  simp only [mem_rectangularRegion, Finset.mem_coe, mem_triangularRegion, Set.mem_ofPred_eq]
  omega

/-- Disjointness and partition of shifted index pairs `(k, m + k)` (for `-p ≤ k ≤ p`, `1 ≤ m`)
into `triangularRegion p` (`m + k ≤ p`) and `rectangularRegion p` (`p + 1 ≤ m + k`). -/
theorem shifted_pair_mem_triangular_or_rectangular {p m : ℕ} (hm : 1 ≤ m) {k : ℤ}
    (hk1 : -(p : ℤ) ≤ k) (hk2 : k ≤ (p : ℤ)) :
    ((k, (m : ℤ) + k) ∈ triangularRegion p ∧ (k, (m : ℤ) + k) ∉ rectangularRegion p) ∨
      ((k, (m : ℤ) + k) ∉ triangularRegion p ∧ (k, (m : ℤ) + k) ∈ rectangularRegion p) := by
  by_cases h : (m : ℤ) + k ≤ (p : ℤ) <;> [left; right] <;>
    simp only [mem_triangularRegion, mem_rectangularRegion] <;> omega

/-- Auxiliary rational-logarithmic sum $\mathfrak{r}_{n,p}^{k_1, k_2}(x)$ on $(1, \infty)$:
$$\mathfrak{r}_{n,p}^{k_1, k_2}(x) = 2 \sum_{k = k_1}^{k_2}
  \frac{(-1)^{k + 1} (x + \sqrt{x^2 - 1})^k R_p^k(x)}{n - k}.$$ -/
def frakr (n : ℤ) (p : ℕ) (k₁ k₂ : ℤ) (x : ℝ) : ℝ :=
  2 * ∑ k ∈ Finset.Icc k₁ k₂,
    (-1 : ℝ) ^ (k + 1) * (x + Real.sqrt (x ^ 2 - 1)) ^ k * (logPoly p k).eval x /
      ((n : ℝ) - (k : ℝ))

/-- Definitional unfolding of `frakr`. -/
theorem frakr_def (n : ℤ) (p : ℕ) (k₁ k₂ : ℤ) (x : ℝ) :
    frakr n p k₁ k₂ x = 2 * ∑ k ∈ Finset.Icc k₁ k₂,
      (-1 : ℝ) ^ (k + 1) * (x + Real.sqrt (x ^ 2 - 1)) ^ k * (logPoly p k).eval x /
        ((n : ℝ) - (k : ℝ)) := (rfl)

/-- Hyperbolic specialization of `frakr` at $x = \cosh\eta$ for $0 < \eta$. -/
theorem frakr_cosh (n : ℤ) (p : ℕ) (k₁ k₂ : ℤ) {η : ℝ} (hη : 0 < η) :
    frakr n p k₁ k₂ (Real.cosh η) = 2 * ∑ k ∈ Finset.Icc k₁ k₂,
      (-1 : ℝ) ^ (k + 1) * Real.exp ((k : ℝ) * η) * (logPoly p k).eval (Real.cosh η) /
        ((n : ℝ) - (k : ℝ)) := by
  rw [frakr_def, ← exp_eq_cosh_add_sqrt hη]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Real.rpow_intCast (Real.exp η) k, ← Real.exp_mul, mul_comm η]

/-- The polynomial-in-$n$ ending function $\Re_{n,p}(x)$ on $(1, \infty)$:
$$\Re_{n,p}(x) = 2 \sum_{k = -p}^p (-1)^{k + 1} (x + \sqrt{x^2 - 1})^k R_p^k(x)
  \prod_{j \in [-p, p] \setminus \{k\}} (n - j).$$
For $n \ge p + 1$, this equals $\frac{(n + p)!}{(n - p - 1)!} \mathfrak{r}_{n,p}^{-p, p}(x)$,
while remaining well-defined without division by zero for $0 \le n \le p$. -/
def endingFn (n p : ℕ) (x : ℝ) : ℝ :=
  2 * ∑ k ∈ Finset.Icc (-(p : ℤ)) p,
    (-1 : ℝ) ^ (k + 1) * (x + Real.sqrt (x ^ 2 - 1)) ^ k * (logPoly p k).eval x *
      ∏ j ∈ (Finset.Icc (-(p : ℤ)) p).erase k, ((n : ℝ) - (j : ℝ))

/-- Definitional unfolding of `endingFn`. -/
theorem endingFn_def (n p : ℕ) (x : ℝ) :
    endingFn n p x = 2 * ∑ k ∈ Finset.Icc (-(p : ℤ)) p,
      (-1 : ℝ) ^ (k + 1) * (x + Real.sqrt (x ^ 2 - 1)) ^ k * (logPoly p k).eval x *
        ∏ j ∈ (Finset.Icc (-(p : ℤ)) p).erase k, ((n : ℝ) - (j : ℝ)) := (rfl)

/-- Hyperbolic specialization of `endingFn` at $x = \cosh\eta$ for $0 < \eta$. -/
theorem endingFn_cosh (n p : ℕ) {η : ℝ} (hη : 0 < η) :
    endingFn n p (Real.cosh η) = 2 * ∑ k ∈ Finset.Icc (-(p : ℤ)) p,
      (-1 : ℝ) ^ (k + 1) * Real.exp ((k : ℝ) * η) * (logPoly p k).eval (Real.cosh η) *
        ∏ j ∈ (Finset.Icc (-(p : ℤ)) p).erase k, ((n : ℝ) - (j : ℝ)) := by
  rw [endingFn_def, ← exp_eq_cosh_add_sqrt hη]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Real.rpow_intCast (Real.exp η) k, ← Real.exp_mul, mul_comm η]

/-- Auxiliary low-mode function $D_{n,p}(x)$ on $(1, \infty)$. -/
def coeffD (n p : ℕ) (x : ℝ) : ℝ :=
  if 2 ≤ p then (x + Real.sqrt (x ^ 2 - 1)) ^ n * frakr (-(n : ℤ)) p (-(p : ℤ)) (-(n : ℤ) - 1) x
  else 0

/-- Definitional unfolding of `coeffD`. -/
theorem coeffD_def (n p : ℕ) (x : ℝ) :
    coeffD n p x = if 2 ≤ p then
      (x + Real.sqrt (x ^ 2 - 1)) ^ n * frakr (-(n : ℤ)) p (-(p : ℤ)) (-(n : ℤ) - 1) x else 0 :=
  (rfl)

/-- Hyperbolic specialization of `coeffD` at $x = \cosh\eta$ for $0 < \eta$. -/
theorem coeffD_cosh (n p : ℕ) {η : ℝ} (hη : 0 < η) :
    coeffD n p (Real.cosh η) = if 2 ≤ p then
      Real.exp ((n : ℝ) * η) * frakr (-(n : ℤ)) p (-(p : ℤ)) (-(n : ℤ) - 1) (Real.cosh η)
      else 0 := by
  rw [coeffD_def, ← exp_eq_cosh_add_sqrt hη, ← Real.exp_nat_mul]

/-- Auxiliary low-mode function $E_{n,p}(x)$ on $(1, \infty)$. -/
def coeffE (n p : ℕ) (x : ℝ) : ℝ :=
  if 1 ≤ p then (x - Real.sqrt (x ^ 2 - 1)) ^ n * frakr (n : ℤ) p (-(p : ℤ)) ((n : ℤ) - 1) x
  else 0

/-- Definitional unfolding of `coeffE`. -/
theorem coeffE_def (n p : ℕ) (x : ℝ) :
    coeffE n p x = if 1 ≤ p then
      (x - Real.sqrt (x ^ 2 - 1)) ^ n * frakr (n : ℤ) p (-(p : ℤ)) ((n : ℤ) - 1) x else 0 := (rfl)

/-- Hyperbolic specialization of `coeffE` at $x = \cosh\eta$ for $0 < \eta$. -/
theorem coeffE_cosh (n p : ℕ) {η : ℝ} (hη : 0 < η) :
    coeffE n p (Real.cosh η) = if 1 ≤ p then
      Real.exp (-(n : ℝ) * η) * frakr (n : ℤ) p (-(p : ℤ)) ((n : ℤ) - 1) (Real.cosh η)
      else 0 := by
  rw [coeffE_def, ← exp_neg_eq_cosh_sub_sqrt hη, ← Real.exp_nat_mul, mul_neg, neg_mul]

/-- Piecewise residual Fourier cosine coefficient $\mathfrak{P}_{n,p}(x)$ on $(1, \infty)$. -/
def frakP (n p : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then frakr 0 p (-(p : ℤ)) (-1) x
  else if n ≤ p - 1 then coeffD n p x + coeffE n p x
  else if n = p then (x - Real.sqrt (x ^ 2 - 1)) ^ p * frakr (p : ℤ) p (-(p : ℤ)) ((p : ℤ) - 1) x
  else (x - Real.sqrt (x ^ 2 - 1)) ^ n /
    (∏ j ∈ Finset.Icc (-(p : ℤ)) p, ((n : ℝ) - (j : ℝ))) * endingFn n p x

/-- Definitional unfolding of `frakP`. -/
theorem frakP_def (n p : ℕ) (x : ℝ) :
    frakP n p x = if n = 0 then frakr 0 p (-(p : ℤ)) (-1) x
      else if n ≤ p - 1 then coeffD n p x + coeffE n p x
      else if n = p then
        (x - Real.sqrt (x ^ 2 - 1)) ^ p * frakr (p : ℤ) p (-(p : ℤ)) ((p : ℤ) - 1) x
      else (x - Real.sqrt (x ^ 2 - 1)) ^ n /
        (∏ j ∈ Finset.Icc (-(p : ℤ)) p, ((n : ℝ) - (j : ℝ))) * endingFn n p x := (rfl)

/-- Full algebraic Fourier cosine coefficient $\mathfrak{Q}_{n,p}(x)$ on $(1, \infty)$.
Since $P_p^n(z) = 0$ for $n > p$ (`Real.assocLegendreFirst_natCast_eq_zero_of_lt`), guarding
by `if n ≤ p` agrees identically with the unguarded associated Legendre formula on $(1, \infty)$
while making finite support of the correction manifest for all $x \in \mathbb{R}$. -/
def frakQ (n p : ℕ) (x : ℝ) : ℝ :=
  frakP n p x + if n ≤ p then
    Real.neumannFactor n * (ascPochhammer ℝ n).eval (-(p : ℝ)) * ((p - n)! : ℝ) / ((p + n)! : ℝ) *
      (Real.log (x + Real.sqrt (x ^ 2 - 1)) - Real.log 2) * (x ^ 2 - 1) ^ ((p : ℝ) / 2) *
      Real.assocLegendreFirst (p : ℝ) (n : ℝ) (x / Real.sqrt (x ^ 2 - 1))
    else 0

/-- Definitional unfolding of `frakQ`. -/
theorem frakQ_def (n p : ℕ) (x : ℝ) :
    frakQ n p x = frakP n p x + if n ≤ p then
      Real.neumannFactor n * (ascPochhammer ℝ n).eval (-(p : ℝ)) * ((p - n)! : ℝ) /
        ((p + n)! : ℝ) * (Real.log (x + Real.sqrt (x ^ 2 - 1)) - Real.log 2) *
        (x ^ 2 - 1) ^ ((p : ℝ) / 2) *
        Real.assocLegendreFirst (p : ℝ) (n : ℝ) (x / Real.sqrt (x ^ 2 - 1))
      else 0 := (rfl)

/-- Symmetric pairing identity $\prod_{j = -p}^p (n - j) = n \prod_{j = 1}^p (n^2 - j^2)$. -/
theorem prod_Icc_eq_mul_sq_sub (n p : ℕ) :
    ∏ j ∈ Finset.Icc (-(p : ℤ)) p, ((n : ℝ) - (j : ℝ)) =
      (n : ℝ) * ∏ j ∈ Finset.Icc 1 p, ((n : ℝ) ^ 2 - (j : ℝ) ^ 2) := by
  induction p with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert (-((m + 1 : ℕ) : ℤ)) (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) m)) := by
      ext j; simp only [mem_insert, mem_Icc]; omega
    have hm1 : -((m + 1 : ℕ) : ℤ) ∉ insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) m) := by
      simp only [mem_insert, mem_Icc]; omega
    have hm2 : ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(m : ℤ)) m := by simp only [mem_Icc]; omega
    have hnat : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [mem_insert, mem_Icc]; omega
    have hm3 : m + 1 ∉ Finset.Icc 1 m := by simp only [mem_Icc]; omega
    rw [hsplit, prod_insert hm1, prod_insert hm2, ih, hnat, prod_insert hm3]; push_cast; ring

/-- Factorial quotient identity for $p + 1 \le n$:
$\prod_{j = -p}^p (n - j) = \frac{(n + p)!}{(n - p - 1)!}$. -/
theorem prod_Icc_eq_factorial_div {n p : ℕ} (hnp : p + 1 ≤ n) :
    ∏ j ∈ Finset.Icc (-(p : ℤ)) p, ((n : ℝ) - (j : ℝ)) = ((n + p)! : ℝ) / ((n - p - 1)! : ℝ) := by
  have hlen : ∏ j ∈ Finset.Icc (-(p : ℤ)) p, ((n : ℝ) - (j : ℝ)) =
      ∏ i ∈ Finset.range (2 * p + 1), (((n - p - 1 + 1 + i : ℕ) : ℝ)) :=
    Finset.prod_bij (fun j _ ↦ ((p : ℤ) - j).toNat)
      (fun j hj ↦ by rw [mem_Icc] at hj; rw [mem_range]; omega)
      (fun j₁ hj₁ j₂ hj₂ _ ↦ by rw [mem_Icc] at hj₁ hj₂; omega)
      (fun i hi ↦ by
        rw [mem_range] at hi; exact ⟨(p : ℤ) - (i : ℤ), by rw [mem_Icc]; omega, by omega⟩)
      (fun j hj ↦ by
        rw [mem_Icc] at hj
        have h : ((n - p - 1 + 1 + ((p : ℤ) - j).toNat : ℕ) : ℤ) = (n : ℤ) - j := by omega
        exact_mod_cast h.symm)
  have hfac : ∀ a m : ℕ,
      (∏ i ∈ Finset.range m, (((a + 1 + i : ℕ) : ℝ))) * (a ! : ℝ) = ((a + m)! : ℝ) := fun a m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [prod_range_succ, show a + 1 + m = (a + m) + 1 by omega,
        show a + (m + 1) = (a + m) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, ← ih]; ring
  rw [hlen, eq_div_iff (Nat.cast_ne_zero.mpr (n - p - 1).factorial_ne_zero),
    hfac (n - p - 1) (2 * p + 1), show n - p - 1 + (2 * p + 1) = n + p by omega]

/-- Nonvanishing of $\prod_{j = -p}^p (n - j)$ for $p + 1 \le n$. -/
theorem prod_Icc_ne_zero {n p : ℕ} (hnp : p + 1 ≤ n) :
    ∏ j ∈ Finset.Icc (-(p : ℤ)) p, ((n : ℝ) - (j : ℝ)) ≠ 0 := by
  rw [prod_Icc_eq_factorial_div hnp]
  exact div_ne_zero (Nat.cast_ne_zero.mpr (n + p).factorial_ne_zero)
    (Nat.cast_ne_zero.mpr (n - p - 1).factorial_ne_zero)

/-- For $p + 1 \le n$, the polynomial ending function `endingFn n p x` equals Cohl's factorial
formula $\frac{(n + p)!}{(n - p - 1)!} \mathfrak{r}_{n,p}^{-p, p}(x)$. -/
theorem endingFn_eq_factorial_mul_frakr {n p : ℕ} (hnp : p + 1 ≤ n) (x : ℝ) :
    endingFn n p x = ((n + p)! : ℝ) / ((n - p - 1)! : ℝ) * frakr (n : ℤ) p (-(p : ℤ)) p x := by
  rw [endingFn_def, frakr_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hsub_ne : (n : ℝ) - (k : ℝ) ≠ 0 := by
    rw [mem_Icc] at hk
    linarith [show (k : ℝ) < (n : ℝ) by exact_mod_cast (by omega : k < (n : ℤ))]
  have herase : (∏ j ∈ (Finset.Icc (-(p : ℤ)) p).erase k, ((n : ℝ) - (j : ℝ))) =
      ((n + p)! : ℝ) / ((n - p - 1)! : ℝ) / ((n : ℝ) - (k : ℝ)) := by
    rw [← prod_Icc_eq_factorial_div hnp, eq_div_iff hsub_ne, mul_comm,
      mul_prod_erase (Finset.Icc (-(p : ℤ)) p) (fun j : ℤ ↦ (n : ℝ) - (j : ℝ)) hk]
  rw [herase, Int.cast_natCast]; ring

/-- Zero-mode branch of `frakP`: $\mathfrak{P}_{0,p}(x) = \mathfrak{r}_{0,p}^{-p, -1}(x)$. -/
@[simp, grind =]
theorem frakP_zero_left (p : ℕ) (x : ℝ) : frakP 0 p x = frakr 0 p (-(p : ℤ)) (-1) x := by
  simp [frakP_def]

/-- Intermediate-mode branch of `frakP` for $1 \le n \le p - 1$:
$\mathfrak{P}_{n,p}(x) = D_{n,p}(x) + E_{n,p}(x)$. -/
theorem frakP_of_lt {n p : ℕ} (hn : 1 ≤ n) (hnp : n < p) (x : ℝ) :
    frakP n p x = coeffD n p x + coeffE n p x := by
  simp [frakP_def, show n ≠ 0 by omega, show n ≤ p - 1 by omega]

/-- Boundary-mode branch of `frakP` for $1 \le p$:
$\mathfrak{P}_{p,p}(x) = (x - \sqrt{x^2 - 1})^p \mathfrak{r}_{p,p}^{-p, p - 1}(x)$. -/
theorem frakP_self {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    frakP p p x =
      (x - Real.sqrt (x ^ 2 - 1)) ^ p * frakr (p : ℤ) p (-(p : ℤ)) ((p : ℤ) - 1) x := by
  simp [frakP_def, show p ≠ 0 by omega, show ¬ p ≤ p - 1 by omega]

/-- Tail-mode branch of `frakP` for $p + 1 \le n$ in rational `frakr` form:
$\mathfrak{P}_{n,p}(x) = (x - \sqrt{x^2 - 1})^n \mathfrak{r}_{n,p}^{-p, p}(x)$. -/
theorem frakP_of_gt {n p : ℕ} (hnp : p + 1 ≤ n) (x : ℝ) :
    frakP n p x = (x - Real.sqrt (x ^ 2 - 1)) ^ n * frakr (n : ℤ) p (-(p : ℤ)) p x := by
  rw [frakP_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), endingFn_eq_factorial_mul_frakr hnp,
    prod_Icc_eq_factorial_div hnp]
  have hprod_ne : ((n + p)! : ℝ) / ((n - p - 1)! : ℝ) ≠ 0 :=
    prod_Icc_eq_factorial_div hnp ▸ prod_Icc_ne_zero hnp
  field_simp [hprod_ne]

/-- Tail-mode branch of `frakP` at $x = \cosh\eta$ in `endingFn` and product form, matching
Cohl's piecewise definition for $n \ge p + 1$. -/
theorem frakP_cosh_of_gt {n p : ℕ} (hnp : p + 1 ≤ n) {η : ℝ} (hη : 0 < η) :
    frakP n p (Real.cosh η) = Real.exp (-(n : ℝ) * η) /
        ((n : ℝ) * ∏ j ∈ Finset.Icc 1 p, ((n : ℝ) ^ 2 - (j : ℝ) ^ 2)) *
        endingFn n p (Real.cosh η) := by
  rw [frakP_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ← exp_neg_eq_cosh_sub_sqrt hη, ← Real.exp_nat_mul,
    mul_neg, neg_mul, prod_Icc_eq_mul_sq_sub]

/-- Hyperbolic specialization of `frakQ` at $x = \cosh\eta$ for $0 < \eta$: matches Cohl's
unguarded definition $\mathfrak{Q}_{n,p}(\cosh\eta)$ for every $n, p \in \mathbb{N}$ (using
$P_p^n(\coth\eta) = 0$ when $n > p$). -/
theorem frakQ_cosh (n p : ℕ) {η : ℝ} (hη : 0 < η) :
    frakQ n p (Real.cosh η) = frakP n p (Real.cosh η) +
      Real.neumannFactor n * (ascPochhammer ℝ n).eval (-(p : ℝ)) * ((p - n)! : ℝ) /
        ((p + n)! : ℝ) * (η - Real.log 2) * (Real.sinh η) ^ p *
        Real.assocLegendreFirst (p : ℝ) (n : ℝ) (Real.coth η) := by
  rw [frakQ_def]; congr 1
  by_cases hnp : n ≤ p
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hnp h, ← eq_log_cosh_add_sqrt hη]
    have hsh_pos : 0 < Real.sinh η := Real.sinh_pos_iff.mpr hη
    have hpow : ((Real.cosh η) ^ 2 - 1) ^ ((p : ℝ) / 2) = (Real.sinh η) ^ p := by
      rw [show (Real.cosh η) ^ 2 - 1 = (Real.sinh η) ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq η],
        ← Real.rpow_natCast (Real.sinh η) 2, ← Real.rpow_mul hsh_pos.le,
        show ((2 : ℕ) : ℝ) * ((p : ℝ) / 2) = (p : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [hpow, ← sinh_eq_sqrt_cosh_sq_sub_one hη, ← Real.coth_def]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnp,
      Real.assocLegendreFirst_natCast_eq_zero_of_lt (Nat.lt_of_not_le hnp)
        (Real.one_lt_coth_of_pos hη), mul_zero]

/-- For $p + 1 \le n$, $\mathfrak{Q}_{n,p}(x) = \mathfrak{P}_{n,p}(x)$. -/
theorem frakQ_of_gt {n p : ℕ} (hnp : p + 1 ≤ n) (x : ℝ) : frakQ n p x = frakP n p x := by
  simp [frakQ_def, show ¬ n ≤ p by omega]

/-! ### 3. General Algebraic Fourier Expansions -/

private lemma summable_exp_div_mul_cos {η : ℝ} (hη : 0 < η) (ψ : ℝ) (k : ℤ) :
    Summable (fun m : ℕ ↦ Real.exp (-((m + 1 : ℕ) : ℝ) * η) / ((m + 1 : ℕ) : ℝ) *
      Real.cos (((((m + 1 : ℕ) : ℤ) + k : ℤ) : ℝ) * ψ)) := by
  have hmaj : Summable (fun m : ℕ ↦ Real.exp (-((m + 1 : ℕ) : ℝ) * η) / ((m + 1 : ℕ) : ℝ)) :=
    ((Real.summable_log_cosh_sub_cos_majorant hη).mul_left (1 / 2 : ℝ)).congr fun _ ↦ by ring
  refine hmaj.of_norm_bounded fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
    abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

/-- Double-series expansion of $(\cosh\eta - \cos\psi)^p \log(\cosh\eta - \cos\psi)$ in terms of
the logarithmic polynomials $R_p^k(\cosh\eta)$ (Eq. (19)). -/
theorem cosh_sub_cos_pow_log_double_sum (p : ℕ) {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    (Real.cosh η - Real.cos ψ) ^ p * Real.log (Real.cosh η - Real.cos ψ) =
      (η - Real.log 2) * (Real.cosh η - Real.cos ψ) ^ p +
        2 * ∑ k ∈ Finset.Icc (-(p : ℤ)) p,
          (-1 : ℝ) ^ (k + 1) * (logPoly p k).eval (Real.cosh η) *
            ∑' m : ℕ, Real.exp (-((m + 1 : ℕ) : ℝ) * η) / ((m + 1 : ℕ) : ℝ) *
              Real.cos (((((m + 1 : ℕ) : ℤ) + k : ℤ) : ℝ) * ψ) := by
  have hlog := (Real.hasSum_log_cosh_sub_cos hη ψ).mul_left ((Real.cosh η - Real.cos ψ) ^ p)
  have hterm : ∀ m : ℕ, (Real.cosh η - Real.cos ψ) ^ p *
      (-(2 : ℝ) * Real.exp (-((m + 1 : ℕ) : ℝ) * η) / ((m + 1 : ℕ) : ℝ) *
        Real.cos (((m + 1 : ℕ) : ℝ) * ψ)) = ∑ k ∈ Finset.Icc (-(p : ℤ)) p,
      2 * (-1 : ℝ) ^ (k + 1) * (logPoly p k).eval (Real.cosh η) *
        (Real.exp (-((m + 1 : ℕ) : ℝ) * η) / ((m + 1 : ℕ) : ℝ) *
          Real.cos (((((m + 1 : ℕ) : ℤ) + k : ℤ) : ℝ) * ψ)) := fun m ↦ by
    have hb := cosh_sub_cos_pow_mul_cos_eq_sum_logPoly p η ψ ((m + 1 : ℕ) : ℤ)
    rw [Int.cast_natCast] at hb
    calc _ = (2 * Real.exp (-((m + 1 : ℕ) : ℝ) * η) / ((m + 1 : ℕ) : ℝ)) *
            ((Real.cosh η - Real.cos ψ) ^ p * (-Real.cos (((m + 1 : ℕ) : ℝ) * ψ))) := by ring
      _ = _ := by rw [hb, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_fin : HasSum (fun m : ℕ ↦ ∑ k ∈ Finset.Icc (-(p : ℤ)) p,
      2 * (-1 : ℝ) ^ (k + 1) * (logPoly p k).eval (Real.cosh η) *
        (Real.exp (-((m + 1 : ℕ) : ℝ) * η) / ((m + 1 : ℕ) : ℝ) *
          Real.cos (((((m + 1 : ℕ) : ℤ) + k : ℤ) : ℝ) * ψ)))
      (2 * ∑ k ∈ Finset.Icc (-(p : ℤ)) p, (-1 : ℝ) ^ (k + 1) * (logPoly p k).eval (Real.cosh η) *
        ∑' m : ℕ, Real.exp (-((m + 1 : ℕ) : ℝ) * η) / ((m + 1 : ℕ) : ℝ) *
          Real.cos (((((m + 1 : ℕ) : ℤ) + k : ℤ) : ℝ) * ψ)) := by
    rw [Finset.mul_sum]
    refine hasSum_sum fun k _ ↦ ?_
    rw [← mul_assoc]
    simpa only [mul_assoc] using (summable_exp_div_mul_cos hη ψ k).hasSum.mul_left
      (2 * ((-1 : ℝ) ^ (k + 1) * (logPoly p k).eval (Real.cosh η)))
  linarith [(hlog.congr_fun fun m ↦ (hterm m).symm).unique hsum_fin]

/-- Absolute summability of the residual algebraic Fourier cosine coefficients
$\mathfrak{P}_{n,p}(\cosh\eta)$ for $0 < \eta$. -/
theorem summable_abs_frakP (p : ℕ) {η : ℝ} (hη : 0 < η) :
    Summable (fun n : ℕ ↦ |frakP n p (Real.cosh η)|) := by
  let C : ℝ := 2 * ∑ k ∈ Finset.Icc (-(p : ℤ)) p,
    Real.exp ((k : ℝ) * η) * |(logPoly p k).eval (Real.cosh η)|
  have hr : |Real.exp (-η)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη)
  have hgeom : Summable (fun m : ℕ ↦ C * (Real.exp (-η)) ^ (m + p + 1)) :=
    ((summable_nat_add_iff (p + 1)).mpr (summable_geometric_of_abs_lt_one hr)).mul_left C
  refine (summable_nat_add_iff (p + 1)).mp
    (hgeom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun m ↦ ?_)
  rw [frakP_of_gt (by omega), ← exp_neg_eq_cosh_sub_sqrt hη, frakr_cosh _ p _ _ hη,
    abs_mul, abs_of_pos (pow_pos (Real.exp_pos (-η)) _), abs_mul, abs_two]
  have hsum_le : |∑ k ∈ Finset.Icc (-(p : ℤ)) p, (-1 : ℝ) ^ (k + 1) * Real.exp ((k : ℝ) * η) *
        (logPoly p k).eval (Real.cosh η) / ((((m + (p + 1) : ℕ) : ℤ) : ℝ) - (k : ℝ))| ≤
      ∑ k ∈ Finset.Icc (-(p : ℤ)) p,
        Real.exp ((k : ℝ) * η) * |(logPoly p k).eval (Real.cosh η)| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ by
      rw [mem_Icc] at hk
      have hden : (1 : ℝ) ≤ ((((m + (p + 1) : ℕ) : ℤ) : ℝ) - (k : ℝ)) := by
        exact_mod_cast (by omega : (1 : ℤ) ≤ ((m + (p + 1) : ℕ) : ℤ) - k)
      have hden_pos : (0 : ℝ) < ((((m + (p + 1) : ℕ) : ℤ) : ℝ) - (k : ℝ)) := by linarith
      rw [abs_div, abs_mul, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
        abs_of_pos (Real.exp_pos _), abs_of_pos hden_pos]
      exact div_le_self (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) hden)
  calc _ ≤ Real.exp (-η) ^ (m + (p + 1)) * (2 * ∑ k ∈ Finset.Icc (-(p : ℤ)) p,
          Real.exp ((k : ℝ) * η) * |(logPoly p k).eval (Real.cosh η)|) := by gcongr
    _ = C * Real.exp (-η) ^ (m + p + 1) := by
        dsimp [C]; rw [show m + (p + 1) = m + p + 1 by omega]; ring

/-- Absolute summability of the full algebraic Fourier cosine coefficients
$\mathfrak{Q}_{n,p}(\cosh\eta)$ for $0 < \eta$. -/
theorem summable_abs_frakQ (p : ℕ) {η : ℝ} (hη : 0 < η) :
    Summable (fun n : ℕ ↦ |frakQ n p (Real.cosh η)|) :=
  (summable_nat_add_iff (p + 1)).mp
    (((summable_nat_add_iff (p + 1)).mpr (summable_abs_frakP p hη)).congr fun _ ↦ by
      rw [frakQ_of_gt (by omega)])

private lemma single_k_tsum_split {p : ℕ} {k : ℤ} (_hk1 : -(p : ℤ) ≤ k) (hk2 : k ≤ (p : ℤ))
    {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    (∑' m : ℕ, Real.exp (-((m + 1 : ℕ) : ℝ) * η) / ((m + 1 : ℕ) : ℝ) *
        Real.cos (((((m + 1 : ℕ) : ℤ) + k : ℤ) : ℝ) * ψ)) =
      (∑ m ∈ Finset.range ((p : ℤ) - k).toNat, Real.exp (-((m + 1 : ℕ) : ℝ) * η) /
        ((m + 1 : ℕ) : ℝ) * Real.cos (((((m + 1 : ℕ) : ℤ) + k : ℤ) : ℝ) * ψ)) +
      ∑' r : ℕ, Real.exp (-((((r + p + 1 : ℕ) : ℤ) - k : ℤ) : ℝ) * η) /
        ((((r + p + 1 : ℕ) : ℤ) - k : ℤ) : ℝ) * Real.cos (((r + p + 1 : ℕ) : ℝ) * ψ) := by
  let N : ℕ := ((p : ℤ) - k).toNat
  rw [← (summable_exp_div_mul_cos hη ψ k).sum_add_tsum_nat_add N]; congr 1
  refine tsum_congr fun r ↦ ?_
  have h1 : ((r + N + 1 : ℕ) : ℝ) = ((((r + p + 1 : ℕ) : ℤ) - k : ℤ) : ℝ) := by
    exact_mod_cast (by dsimp [N]; omega : ((r + N + 1 : ℕ) : ℤ) = ((r + p + 1 : ℕ) : ℤ) - k)
  have h2 : ((((r + N + 1 : ℕ) : ℤ) + k : ℤ) : ℝ) = ((r + p + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by dsimp [N]; omega : ((r + N + 1 : ℕ) : ℤ) + k = ((r + p + 1 : ℕ) : ℤ))
  rw [h1, h2]

private lemma sum_range_frakP_cosh_eq (p : ℕ) {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    ∑ n ∈ Finset.range (p + 1), Real.cos ((n : ℝ) * ψ) * frakP n p (Real.cosh η) =
      (∑ n ∈ Finset.range (p + 1), Real.cos ((n : ℝ) * ψ) * Real.exp (-(n : ℝ) * η) *
        frakr (n : ℤ) p (-(p : ℤ)) ((n : ℤ) - 1) (Real.cosh η)) +
      ∑ n ∈ Finset.Icc 1 (p - 1), Real.cos ((n : ℝ) * ψ) * Real.exp ((n : ℝ) * η) *
        frakr (-(n : ℤ)) p (-(p : ℤ)) (-(n : ℤ) - 1) (Real.cosh η) := by
  have hIcc_eq : ∑ n ∈ Finset.Icc 1 (p - 1), Real.cos ((n : ℝ) * ψ) * Real.exp ((n : ℝ) * η) *
        frakr (-(n : ℤ)) p (-(p : ℤ)) (-(n : ℤ) - 1) (Real.cosh η) =
      ∑ n ∈ Finset.range (p + 1),
        if 1 ≤ n ∧ n ≤ p - 1 then Real.cos ((n : ℝ) * ψ) * coeffD n p (Real.cosh η) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun n _ ↦ n)
      (fun n hn ↦ by rw [mem_Icc] at hn; rw [mem_filter, mem_range]; omega)
      (fun _ _ _ _ h ↦ h)
      (fun n hn ↦ by rw [mem_filter, mem_range] at hn; exact ⟨n, by rw [mem_Icc]; omega, rfl⟩)
      fun n hn ↦ ?_
    rw [mem_Icc] at hn; rw [coeffD_cosh n p hη, ite_eq_left_iff.mpr (by omega)]; ring
  rw [hIcc_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [mem_range] at hn
  rcases eq_or_ne n 0 with rfl | hne0
  · simp
  · by_cases hlt : n ≤ p - 1
    · have hn1 : 1 ≤ n := by omega
      simp only [hn1, hlt, and_self, ↓reduceIte]
      rw [frakP_of_lt hn1 (by omega), coeffE_cosh n p hη, ite_eq_left_iff.mpr (by omega)]; ring
    · obtain rfl : n = p := by omega
      rw [ite_eq_right_iff.mpr (by omega), add_zero, frakP_self (by omega),
        ← exp_neg_eq_cosh_sub_sqrt hη, ← Real.exp_nat_mul, mul_neg, neg_mul]; ring

private lemma triangular_sum_eq_frakP_sum (p : ℕ) {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    2 * ∑ k ∈ Finset.Icc (-(p : ℤ)) p, (-1 : ℝ) ^ (k + 1) * (logPoly p k).eval (Real.cosh η) *
        (∑ m ∈ Finset.range ((p : ℤ) - k).toNat, Real.exp (-((m + 1 : ℕ) : ℝ) * η) /
          ((m + 1 : ℕ) : ℝ) * Real.cos (((((m + 1 : ℕ) : ℤ) + k : ℤ) : ℝ) * ψ)) =
      ∑ n ∈ Finset.range (p + 1), Real.cos ((n : ℝ) * ψ) * frakP n p (Real.cosh η) := by
  let g : ℤ × ℤ → ℝ := fun q ↦ 2 * (-1 : ℝ) ^ (q.1 + 1) * (logPoly p q.1).eval (Real.cosh η) *
    Real.exp (-((q.2 - q.1 : ℤ) : ℝ) * η) / ((q.2 - q.1 : ℤ) : ℝ) * Real.cos ((q.2 : ℝ) * ψ)
  have htri : 2 * ∑ k ∈ Finset.Icc (-(p : ℤ)) p, (-1 : ℝ) ^ (k + 1) *
        (logPoly p k).eval (Real.cosh η) * (∑ m ∈ Finset.range ((p : ℤ) - k).toNat,
          Real.exp (-((m + 1 : ℕ) : ℝ) * η) / ((m + 1 : ℕ) : ℝ) *
            Real.cos (((((m + 1 : ℕ) : ℤ) + k : ℤ) : ℝ) * ψ)) =
      ∑ q ∈ triangularRegion p, g q := by
    have hdrop : ∑ k ∈ Finset.Icc (-(p : ℤ)) p, (-1 : ℝ) ^ (k + 1) *
          (logPoly p k).eval (Real.cosh η) * (∑ m ∈ Finset.range ((p : ℤ) - k).toNat,
            Real.exp (-((m + 1 : ℕ) : ℝ) * η) / ((m + 1 : ℕ) : ℝ) *
              Real.cos (((((m + 1 : ℕ) : ℤ) + k : ℤ) : ℝ) * ψ)) =
        ∑ k ∈ Finset.Icc (-(p : ℤ)) ((p : ℤ) - 1), (-1 : ℝ) ^ (k + 1) *
          (logPoly p k).eval (Real.cosh η) * (∑ m ∈ Finset.range ((p : ℤ) - k).toNat,
            Real.exp (-((m + 1 : ℕ) : ℝ) * η) / ((m + 1 : ℕ) : ℝ) *
              Real.cos (((((m + 1 : ℕ) : ℤ) + k : ℤ) : ℝ) * ψ)) := by
      refine (Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (by omega)) fun k hk hnk ↦ ?_).symm
      rw [mem_Icc] at hk hnk; rw [show k = (p : ℤ) by omega]; simp
    rw [hdrop, Finset.mul_sum, triangularRegion_def, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_map]
      refine Finset.sum_bij (fun m _ ↦ ((m + 1 : ℕ) : ℤ) + k)
        (fun m hm ↦ by rw [mem_range] at hm; rw [mem_Icc] at hk ⊢; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun n hn ↦ by
          rw [mem_Icc] at hk hn; exact ⟨(n - k - 1).toNat, by rw [mem_range]; omega, by omega⟩)
        fun m _ ↦ by
          change _ = g (k, ((m + 1 : ℕ) : ℤ) + k); dsimp only [g]
          rw [show (((m + 1 : ℕ) : ℤ) + k - k : ℤ) = ((m + 1 : ℕ) : ℤ) by omega, Int.cast_natCast]
          ring
    · intro k₁ _ k₂ _ hne s hs₁ hs₂ q hq
      rcases mem_map.mp (hs₁ hq) with ⟨_, _, rfl⟩; rcases mem_map.mp (hs₂ hq) with ⟨_, _, h2⟩
      exact False.elim (hne (Prod.mk.inj h2).1.symm)
  have hpart : triangularRegion p = (Finset.Icc (-(p : ℤ)) p).biUnion fun j ↦
      (Finset.Icc (-(p : ℤ)) (j - 1)).map ⟨fun k ↦ (k, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
    ext q; simp only [mem_triangularRegion, mem_biUnion, mem_Icc, mem_map]
    exact ⟨fun ⟨h1, _, _, h4⟩ ↦ ⟨q.2, ⟨by omega, h4⟩, q.1, ⟨h1, by omega⟩, Prod.eta q⟩,
      fun ⟨j, hj, k, hk, hq⟩ ↦ by
        change (k, j) = q at hq; subst hq; exact ⟨hk.1, by omega, by omega, hj.2⟩⟩
  have hjsum : ∑ q ∈ triangularRegion p, g q =
      ∑ j ∈ Finset.Icc (-(p : ℤ)) p, Real.cos ((j : ℝ) * ψ) * Real.exp (-(j : ℝ) * η) *
        frakr j p (-(p : ℤ)) (j - 1) (Real.cosh η) := by
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_map, frakr_cosh _ p _ _ hη, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change g (k, j) = _; dsimp only [g]
      have hexp : Real.exp (-((j - k : ℤ) : ℝ) * η) =
          Real.exp (-(j : ℝ) * η) * Real.exp ((k : ℝ) * η) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [hexp, show ((j - k : ℤ) : ℝ) = (j : ℝ) - (k : ℝ) by push_cast; rfl]; ring
    · intro j₁ _ j₂ _ hne s hs₁ hs₂ q hq
      rcases mem_map.mp (hs₁ hq) with ⟨_, _, rfl⟩; rcases mem_map.mp (hs₂ hq) with ⟨_, _, h2⟩
      exact False.elim (hne (Prod.mk.inj h2).2.symm)
  let embNeg : ℕ ↪ ℤ := ⟨fun n ↦ -(n : ℤ), fun a b h ↦ by have : -(a : ℤ) = -(b : ℤ) := h; omega⟩
  let embPos : ℕ ↪ ℤ := ⟨fun n ↦ (n : ℤ), fun _ _ h ↦ Int.ofNat.inj h⟩
  have hunion : Finset.Icc (-(p : ℤ)) p =
      ((Finset.Icc 1 p).map embNeg) ∪ ((Finset.range (p + 1)).map embPos) := by
    ext j; simp only [mem_Icc, mem_union, mem_map, mem_range, embNeg, embPos]
    refine ⟨fun hj ↦ ?_, ?_⟩
    · rcases lt_or_ge j 0 with hlt | hge
      · exact Or.inl ⟨(-j).toNat, ⟨by omega, by omega⟩, by change -(((-j).toNat : ℤ)) = j; omega⟩
      · exact Or.inr ⟨j.toNat, by omega, by change (j.toNat : ℤ) = j; omega⟩
    · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩)
      · change -(p : ℤ) ≤ -(n : ℤ) ∧ -(n : ℤ) ≤ (p : ℤ); omega
      · change -(p : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) ≤ (p : ℤ); omega
  have hdisj : Disjoint ((Finset.Icc 1 p).map embNeg) ((Finset.range (p + 1)).map embPos) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    rcases mem_map.mp hj1 with ⟨n₁, hn₁, rfl⟩; rcases mem_map.mp hj2 with ⟨n₂, _, h2⟩
    change (n₂ : ℤ) = -(n₁ : ℤ) at h2; rw [mem_Icc] at hn₁; omega
  rw [htri, hjsum, hunion, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map,
    sum_range_frakP_cosh_eq p hη ψ, add_comm]
  congr 1
  have hneg_eq : ∑ x ∈ Finset.Icc 1 p, Real.cos ((embNeg x : ℝ) * ψ) *
        Real.exp (-(embNeg x : ℝ) * η) *
        frakr (embNeg x) p (-(p : ℤ)) (embNeg x - 1) (Real.cosh η) =
      ∑ n ∈ Finset.Icc 1 p, Real.cos ((n : ℝ) * ψ) * Real.exp ((n : ℝ) * η) *
        frakr (-(n : ℤ)) p (-(p : ℤ)) (-(n : ℤ) - 1) (Real.cosh η) :=
    Finset.sum_congr rfl fun n _ ↦ by
      have hemb : embNeg n = -(n : ℤ) := rfl
      rw [hemb, Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg, neg_neg]
  rw [hneg_eq]
  refine (Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (by omega)) fun n hn hnn ↦ ?_).symm
  rw [mem_Icc] at hn hnn; rw [show n = p by omega]; simp [frakr_def]

/-- **Residual Algebraic Fourier Cosine Expansion**:
$$\sum_{n = 0}^\infty \cos(n\psi) \mathfrak{P}_{n,p}(\cosh\eta)
  = (\cosh\eta - \cos\psi)^p \log(\cosh\eta - \cos\psi)
    - (\eta - \log 2) (\cosh\eta - \cos\psi)^p$$
for all $p \in \mathbb{N}$, $0 < \eta$, and $\psi \in \mathbb{R}$. -/
theorem hasSum_frakP_cosh_sub_cos_pow_log (p : ℕ) {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    HasSum (fun n : ℕ ↦ Real.cos ((n : ℝ) * ψ) * frakP n p (Real.cosh η))
      ((Real.cosh η - Real.cos ψ) ^ p * Real.log (Real.cosh η - Real.cos ψ) -
        (η - Real.log 2) * (Real.cosh η - Real.cos ψ) ^ p) := by
  have hs_abs : Summable (fun n : ℕ ↦ Real.cos ((n : ℝ) * ψ) * frakP n p (Real.cosh η)) :=
    (summable_abs_frakP p hη).of_norm_bounded fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  suffices htsum : (∑' n : ℕ, Real.cos ((n : ℝ) * ψ) * frakP n p (Real.cosh η)) =
      (Real.cosh η - Real.cos ψ) ^ p * Real.log (Real.cosh η - Real.cos ψ) -
        (η - Real.log 2) * (Real.cosh η - Real.cos ψ) ^ p from htsum ▸ hs_abs.hasSum
  rw [← hs_abs.sum_add_tsum_nat_add (p + 1), ← triangular_sum_eq_frakP_sum p hη ψ]
  let tail : ℤ → ℕ → ℝ := fun k r ↦
    Real.exp (-((((r + p + 1 : ℕ) : ℤ) - k : ℤ) : ℝ) * η) /
      ((((r + p + 1 : ℕ) : ℤ) - k : ℤ) : ℝ) * Real.cos (((r + p + 1 : ℕ) : ℝ) * ψ)
  have hrect_summ : ∀ k ∈ Finset.Icc (-(p : ℤ)) p, Summable (fun r : ℕ ↦
      2 * (-1 : ℝ) ^ (k + 1) * (logPoly p k).eval (Real.cosh η) * tail k r) := by
    intro k hk; rw [mem_Icc] at hk
    let M : ℝ := 2 * |(logPoly p k).eval (Real.cosh η)| * Real.exp ((k : ℝ) * η)
    have hr : |Real.exp (-η)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη)
    refine (((summable_nat_add_iff (p + 1)).mpr (summable_geometric_of_abs_lt_one hr)).mul_left
      M).of_norm_bounded fun r ↦ ?_
    have hden : (1 : ℝ) ≤ ((((r + p + 1 : ℕ) : ℤ) - k : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (1 : ℤ) ≤ ((r + p + 1 : ℕ) : ℤ) - k)
    have hden_pos : (0 : ℝ) < ((((r + p + 1 : ℕ) : ℤ) - k : ℤ) : ℝ) := by linarith
    have hexp : Real.exp (-((((r + p + 1 : ℕ) : ℤ) - k : ℤ) : ℝ) * η) =
        Real.exp ((k : ℝ) * η) * (Real.exp (-η)) ^ (r + p + 1) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [Real.norm_eq_abs]; dsimp only [tail]
    rw [hexp, abs_mul, abs_mul, abs_mul, abs_two, abs_zpow, abs_neg, abs_one,
      one_zpow, mul_one, abs_mul, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (pow_pos (Real.exp_pos _) _), abs_of_pos hden_pos]
    have h1 : Real.exp ((k : ℝ) * η) * Real.exp (-η) ^ (r + p + 1) /
          ((((r + p + 1 : ℕ) : ℤ) - k : ℤ) : ℝ) * |Real.cos (((r + p + 1 : ℕ) : ℝ) * ψ)| ≤
        Real.exp ((k : ℝ) * η) * Real.exp (-η) ^ (r + p + 1) :=
      (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
        (div_le_self (by positivity) hden)
    calc _ ≤ 2 * |(logPoly p k).eval (Real.cosh η)| *
            (Real.exp ((k : ℝ) * η) * Real.exp (-η) ^ (r + p + 1)) := by gcongr
      _ = M * Real.exp (-η) ^ (r + p + 1) := by dsimp only [M]; ring
  have htail_eq : (∑' r : ℕ, Real.cos (((r + (p + 1) : ℕ) : ℝ) * ψ) *
        frakP (r + (p + 1)) p (Real.cosh η)) =
      2 * ∑ k ∈ Finset.Icc (-(p : ℤ)) p, (-1 : ℝ) ^ (k + 1) * (logPoly p k).eval (Real.cosh η) *
        ∑' r : ℕ, tail k r := by
    rw [Finset.mul_sum]
    have hrhs : ∑ k ∈ Finset.Icc (-(p : ℤ)) p, 2 * ((-1 : ℝ) ^ (k + 1) *
          (logPoly p k).eval (Real.cosh η) * (∑' r : ℕ, tail k r)) =
        ∑ k ∈ Finset.Icc (-(p : ℤ)) p, ∑' r : ℕ, 2 * (-1 : ℝ) ^ (k + 1) *
          (logPoly p k).eval (Real.cosh η) * tail k r :=
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [← mul_assoc, ← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
    rw [hrhs, ← Summable.tsum_finsetSum hrect_summ]
    refine tsum_congr fun r ↦ ?_
    rw [frakP_of_gt (by omega), ← exp_neg_eq_cosh_sub_sqrt hη, frakr_cosh _ p _ _ hη,
      show r + (p + 1) = r + p + 1 by omega, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [tail]
    have hexp : Real.exp (-((((r + p + 1 : ℕ) : ℤ) - k : ℤ) : ℝ) * η) =
        Real.exp (-η) ^ (r + p + 1) * Real.exp ((k : ℝ) * η) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have hcast : ((((r + p + 1 : ℕ) : ℤ) - k : ℤ) : ℝ) = (((r + p + 1 : ℕ) : ℤ) : ℝ) - (k : ℝ) :=
      by push_cast; rfl
    rw [hexp, hcast]; ring
  rw [htail_eq, ← mul_add, ← Finset.sum_add_distrib]
  have hcomb : 2 * ∑ k ∈ Finset.Icc (-(p : ℤ)) p,
        ((-1 : ℝ) ^ (k + 1) * (logPoly p k).eval (Real.cosh η) *
            (∑ m ∈ Finset.range ((p : ℤ) - k).toNat, Real.exp (-((m + 1 : ℕ) : ℝ) * η) /
              ((m + 1 : ℕ) : ℝ) * Real.cos (((((m + 1 : ℕ) : ℤ) + k : ℤ) : ℝ) * ψ)) +
          (-1 : ℝ) ^ (k + 1) * (logPoly p k).eval (Real.cosh η) * ∑' r : ℕ, tail k r) =
      2 * ∑ k ∈ Finset.Icc (-(p : ℤ)) p, (-1 : ℝ) ^ (k + 1) * (logPoly p k).eval (Real.cosh η) *
        ∑' m : ℕ, Real.exp (-((m + 1 : ℕ) : ℝ) * η) / ((m + 1 : ℕ) : ℝ) *
          Real.cos (((((m + 1 : ℕ) : ℤ) + k : ℤ) : ℝ) * ψ) :=
    congrArg (2 * ·) (Finset.sum_congr rfl fun k hk ↦ by
      rw [mem_Icc] at hk; rw [← mul_add, ← single_k_tsum_split hk.1 hk.2 hη ψ])
  rw [hcomb, cosh_sub_cos_pow_log_double_sum p hη ψ]; ring

/-- **Section 3 Algebraic Fourier Expansion in `frakr` and `endingFn` Form
(Eq. (20))**: decomposes $(\cosh\eta - \cos\psi)^p \log(\cosh\eta - \cos\psi)$
into the $(\eta - \log 2)(\cosh\eta - \cos\psi)^p$ term, two finite sums over $0 \le n \le p$
and $1 \le n \le p - 1$, and the infinite tail series over $n \ge p + 1$. -/
theorem algebraic_log_fourier_frakr (p : ℕ) {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    (Real.cosh η - Real.cos ψ) ^ p * Real.log (Real.cosh η - Real.cos ψ) =
      (η - Real.log 2) * (Real.cosh η - Real.cos ψ) ^ p +
        (∑ n ∈ Finset.range (p + 1), Real.cos ((n : ℝ) * ψ) * Real.exp (-(n : ℝ) * η) *
          frakr (n : ℤ) p (-(p : ℤ)) ((n : ℤ) - 1) (Real.cosh η)) +
        (∑ n ∈ Finset.Icc 1 (p - 1), Real.cos ((n : ℝ) * ψ) * Real.exp ((n : ℝ) * η) *
          frakr (-(n : ℤ)) p (-(p : ℤ)) (-(n : ℤ) - 1) (Real.cosh η)) +
        ∑' m : ℕ, Real.cos (((m + p + 1 : ℕ) : ℝ) * ψ) * Real.exp (-((m + p + 1 : ℕ) : ℝ) * η) /
          (((m + p + 1 : ℕ) : ℝ) *
            ∏ j ∈ Finset.Icc 1 p, (((m + p + 1 : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2)) *
          endingFn (m + p + 1) p (Real.cosh η) := by
  have hs := hasSum_frakP_cosh_sub_cos_pow_log p hη ψ
  have htsum := hs.tsum_eq.symm
  rw [← hs.summable.sum_add_tsum_nat_add (p + 1), sum_range_frakP_cosh_eq p hη ψ,
    tsum_congr fun m ↦ by
      rw [show m + (p + 1) = m + p + 1 by omega, frakP_cosh_of_gt (by omega) hη,
        ← mul_assoc, ← mul_div_assoc]] at htsum
  linarith

/-- **Section 3 Algebraic Fourier Expansion Directly in Terms of $R_p^k(\cosh\eta)$
(Eq. (21))**: explicit expansion of
$(\cosh\eta - \cos\psi)^p \log(\cosh\eta - \cos\psi)$ using only elementary exponentials and
evaluations of `logPoly p k`. -/
theorem algebraic_log_fourier_logPoly (p : ℕ) {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    (Real.cosh η - Real.cos ψ) ^ p * Real.log (Real.cosh η - Real.cos ψ) =
      (η - Real.log 2) * (Real.cosh η - Real.cos ψ) ^ p +
        2 * (∑ n ∈ Finset.range (p + 1), Real.cos ((n : ℝ) * ψ) * Real.exp (-(n : ℝ) * η) *
          ∑ k ∈ Finset.Icc (-(p : ℤ)) ((n : ℤ) - 1), (-1 : ℝ) ^ (k + 1) * Real.exp ((k : ℝ) * η) *
            (logPoly p k).eval (Real.cosh η) / ((n : ℝ) - (k : ℝ))) -
        2 * (∑ n ∈ Finset.Icc 1 (p - 1), Real.cos ((n : ℝ) * ψ) * Real.exp ((n : ℝ) * η) *
          ∑ k ∈ Finset.Icc (-(p : ℤ)) (-(n : ℤ) - 1), (-1 : ℝ) ^ (k + 1) *
            Real.exp ((k : ℝ) * η) * (logPoly p k).eval (Real.cosh η) / ((n : ℝ) + (k : ℝ))) +
        ∑' m : ℕ, 2 * Real.cos (((m + p + 1 : ℕ) : ℝ) * ψ) *
          Real.exp (-((m + p + 1 : ℕ) : ℝ) * η) * ∑ k ∈ Finset.Icc (-(p : ℤ)) p,
            (-1 : ℝ) ^ (k + 1) * Real.exp ((k : ℝ) * η) * (logPoly p k).eval (Real.cosh η) /
              (((m + p + 1 : ℕ) : ℝ) - (k : ℝ)) := by
  rw [algebraic_log_fourier_frakr p hη ψ, sub_eq_add_neg]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_)
    (tsum_congr fun m ↦ ?_)
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [frakr_cosh _ p _ _ hη, Int.cast_natCast]; ring
  · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [frakr_cosh _ p _ _ hη]; simp only [Int.cast_neg, Int.cast_natCast]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show -(n : ℝ) - (k : ℝ) = -((n : ℝ) + (k : ℝ)) by ring, div_neg]; ring
  · have hgt : p + 1 ≤ m + p + 1 := by omega
    rw [← prod_Icc_eq_mul_sq_sub, prod_Icc_eq_factorial_div hgt,
      endingFn_eq_factorial_mul_frakr hgt, frakr_cosh _ p _ _ hη, Int.cast_natCast]
    have hne : ((m + p + 1 + p)! : ℝ) / ((m + p + 1 - p - 1)! : ℝ) ≠ 0 :=
      prod_Icc_eq_factorial_div hgt ▸ prod_Icc_ne_zero hgt
    field_simp [hne]

/-- **Full Algebraic Fourier Cosine Expansion (Eq. (23))**:
$$\sum_{n = 0}^\infty \cos(n\psi) \mathfrak{Q}_{n,p}(\cosh\eta)
  = (\cosh\eta - \cos\psi)^p \log(\cosh\eta - \cos\psi)$$
for all $p \in \mathbb{N}$, $0 < \eta$, and $\psi \in \mathbb{R}$. -/
theorem hasSum_frakQ_cosh_sub_cos_pow_log (p : ℕ) {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    HasSum (fun n : ℕ ↦ Real.cos ((n : ℝ) * ψ) * frakQ n p (Real.cosh η))
      ((Real.cosh η - Real.cos ψ) ^ p * Real.log (Real.cosh η - Real.cos ψ)) := by
  let corr : ℕ → ℝ := fun n ↦ if n ≤ p then Real.cos ((n : ℝ) * ψ) *
    (Real.neumannFactor n * (ascPochhammer ℝ n).eval (-(p : ℝ)) * ((p - n)! : ℝ) /
      ((p + n)! : ℝ) * (η - Real.log 2) * (Real.sinh η) ^ p *
      Real.assocLegendreFirst (p : ℝ) (n : ℝ) (Real.coth η))
    else 0
  have hcorr : HasSum corr ((η - Real.log 2) * (Real.cosh η - Real.cos ψ) ^ p) := by
    have hfin : (η - Real.log 2) * (Real.cosh η - Real.cos ψ) ^ p =
        ∑ n ∈ Finset.range (p + 1), corr n := by
      rw [Real.cosh_sub_cos_pow p hη ψ, mul_left_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp only [corr, Nat.lt_succ_iff.mp (mem_range.mp hn), ↓reduceIte]; ring
    rw [hfin]
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    rw [mem_range, not_lt] at hn; simp [corr, show ¬ n ≤ p by omega]
  have hsum := (hasSum_frakP_cosh_sub_cos_pow_log p hη ψ).add hcorr
  rw [sub_add_cancel] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  by_cases hnp : n ≤ p
  · simp only [corr, hnp, ↓reduceIte]; rw [frakQ_cosh n p hη]; ring
  · simp only [corr, hnp, ↓reduceIte, add_zero]; rw [frakQ_of_gt (by omega)]

/-! ### 4. Low-Degree Algebraic Expansions ($p = 0, 1, 2$) and Companion Series ($q = 1, 2, 3$) -/

/-- Azimuthal Fourier cosine series of $\log(\cosh\eta - \cos\psi)$ ($p = 0$,
Eq. (11)):
$$\sum_{n = 0}^\infty \frac{-2 e^{-(n + 1)\eta}}{n + 1} \cos((n + 1)\psi)
  = \log(\cosh\eta - \cos\psi) - (\eta - \log 2).$$ -/
theorem log_cosh_sub_cos_fourier {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    HasSum (fun n : ℕ ↦ -(2 : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ) * η) / ((n + 1 : ℕ) : ℝ) *
        Real.cos (((n + 1 : ℕ) : ℝ) * ψ))
      (Real.log (Real.cosh η - Real.cos ψ) - (η - Real.log 2)) :=
  Real.hasSum_log_cosh_sub_cos hη ψ

/-- Azimuthal Fourier cosine series of $(\cosh\eta - \cos\psi)^{-1}$ ($q = 1$,
Eq. (12)):
$$\sum_{n = 0}^\infty \frac{\varepsilon_n \cos(n\psi) e^{-n\eta}}{\sinh\eta}
  = \frac{1}{\cosh\eta - \cos\psi}.$$ -/
theorem inv_cosh_sub_cos_fourier {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    HasSum (fun n : ℕ ↦ Real.neumannFactor n * Real.cos ((n : ℝ) * ψ) * Real.exp (-(n : ℝ) * η) /
        Real.sinh η)
      (1 / (Real.cosh η - Real.cos ψ)) :=
  Real.hasSum_inv_cosh_sub_cos hη ψ

private lemma exp_mul_eta_pows (η : ℝ) :
    Real.exp η * Real.exp (-η) = 1 ∧ Real.exp (-1 * η) = Real.exp (-η) ∧
      Real.exp (1 * η) = Real.exp η ∧ Real.exp (-2 * η) = Real.exp (-η) ^ 2 ∧
      Real.exp (2 * -η) = Real.exp (-η) ^ 2 ∧ Real.exp (-(η * 2)) = Real.exp (-η) ^ 2 ∧
      Real.exp (2 * η) = Real.exp η ^ 2 ∧ Real.exp (-3 * η) = Real.exp (-η) ^ 3 ∧
      Real.exp (-4 * η) = Real.exp (-η) ^ 4 := by
  have hrpow : ∀ (a : ℝ) (k : ℕ), a = -(k : ℝ) * η → Real.exp a = Real.exp (-η) ^ k :=
    fun a k ha ↦ by rw [ha, ← Real.exp_nat_mul]; congr 1; ring
  exact ⟨by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero], by congr 1; ring,
    by congr 1; ring, hrpow _ 2 (by push_cast; ring), hrpow _ 2 (by push_cast; ring),
    hrpow _ 2 (by push_cast; ring),
    by rw [show (2 : ℝ) * η = ((2 : ℕ) : ℝ) * η by push_cast; ring, ← Real.exp_nat_mul],
    hrpow _ 3 (by push_cast; ring), hrpow _ 4 (by push_cast; ring)⟩

/-- Explicit Fourier cosine series for $(\cosh\eta - \cos\psi)\log(\cosh\eta - \cos\psi)$
($p = 1$, Eq. (15)). -/
theorem log_fourier_p1 {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    HasSum (fun m : ℕ ↦
        2 * Real.exp (-((m + 2 : ℕ) : ℝ) * η) * Real.cos (((m + 2 : ℕ) : ℝ) * ψ) /
          (((m + 2 : ℕ) : ℝ) * ((((m + 2 : ℕ) : ℝ) ^ 2) - 1)) *
          (Real.cosh η + ((m + 2 : ℕ) : ℝ) * Real.sinh η))
      ((Real.cosh η - Real.cos ψ) * Real.log (Real.cosh η - Real.cos ψ) -
        ((1 + η - Real.log 2) * Real.cosh η - Real.sinh η +
          Real.cos ψ * (Real.log 2 - 1 - η - (1 / 2 : ℝ) * Real.exp (-2 * η)))) := by
  obtain ⟨hur, hm1, hp1, hm2, _, _, _, _, _⟩ := exp_mul_eta_pows η
  have hshift := (hasSum_nat_add_iff' 2).mpr (hasSum_frakP_cosh_sub_cos_pow_log 1 hη ψ)
  have h0 : frakP 0 1 (Real.cosh η) = Real.exp (-η) := by
    rw [frakP_zero_left, frakr_cosh _ 1 _ _ hη]; simp only [Nat.cast_one, Int.cast_zero]
    rw [show Finset.Icc (-1 : ℤ) (-1) = {-1} by decide, sum_singleton, logPoly_one_neg_one,
      eval_C]
    push_cast; rw [hm1]; norm_num; ring
  have h1 : frakP 1 1 (Real.cosh η) =
      Real.exp (-2 * η) / 2 - 2 * Real.exp (-η) * Real.cosh η := by
    rw [frakP_self le_rfl, ← exp_neg_eq_cosh_sub_sqrt hη, pow_one, frakr_cosh _ 1 _ _ hη]
    simp only [Nat.cast_one, Int.cast_one]
    rw [show Finset.Icc (-1 : ℤ) (1 - 1) = insert (-1) {0} by decide, sum_insert (by decide),
      sum_singleton, logPoly_one_neg_one, logPoly_one_zero, eval_C, eval_X]
    push_cast; simp only [zero_mul, Real.exp_zero, hm1, hm2]; norm_num; ring
  convert hshift using 1
  · ext m
    set N : ℕ := m + 2; have hgt : 1 + 1 ≤ N := by dsimp [N]; omega
    rw [frakP_of_gt hgt, ← exp_neg_eq_cosh_sub_sqrt hη, ← Real.exp_nat_mul, mul_neg, neg_mul,
      frakr_cosh _ 1 _ _ hη]
    simp only [Nat.cast_one, Int.cast_natCast]
    rw [show Finset.Icc (-1 : ℤ) 1 = insert (-1) (insert 0 {1}) by decide, sum_insert (by decide),
      sum_insert (by decide), sum_singleton, logPoly_one_neg_one, logPoly_one_zero,
      logPoly_one_one, eval_C, eval_X]
    push_cast; simp only [zero_mul, Real.exp_zero, sub_zero, hm1, hp1, Real.cosh_eq, Real.sinh_eq]
    have hn_pos : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hgt
    field_simp [show (N : ℝ) ≠ 0 by linarith, show (N : ℝ) - 1 ≠ 0 by linarith,
      show (N : ℝ) + 1 ≠ 0 by linarith, show (N : ℝ) ^ 2 - 1 ≠ 0 by nlinarith]
    ring
  · rw [sum_range_succ, sum_range_succ, sum_range_zero, zero_add, h0, h1, pow_one]
    simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, Real.cos_zero,
      Real.cosh_eq, Real.sinh_eq, hm2]
    linear_combination -(Real.cos ψ) * hur

private lemma assocLegendreFirst_nat_neg_coth (d n : ℕ) {η : ℝ} (hη : 0 < η) :
    Real.assocLegendreFirst (d : ℝ) (-(n : ℝ)) (Real.coth η) =
      Real.exp (-(n : ℝ) * η) * (Real.exp η / (2 * Real.sinh η)) ^ d *
        ∑ k ∈ Finset.range (d + 1),
          (ascPochhammer ℝ k).eval (-(d : ℝ)) * (ascPochhammer ℝ k).eval ((n : ℝ) - (d : ℝ)) /
            ((k ! : ℝ) * ((n + k)! : ℝ)) * Real.exp (-2 * η) ^ k := by
  have hsh_ne : Real.sinh η ≠ 0 := (Real.sinh_pos_iff.mpr hη).ne'
  have hsub : Real.cosh η - Real.sinh η ≠ 0 := by
    rw [Real.cosh_sub_sinh]; exact (Real.exp_pos _).ne'
  have hcoth_div : (Real.coth η + 1) / (Real.coth η - 1) = Real.exp η ^ 2 := by
    rw [Real.coth_def]; field_simp [hsh_ne, hsub]
    rw [Real.cosh_add_sinh, Real.cosh_sub_sinh, sq, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul]
  have hrpow : ((Real.coth η + 1) / (Real.coth η - 1)) ^ (-(n : ℝ) / 2) =
      Real.exp (-(n : ℝ) * η) := by
    rw [hcoth_div, ← Real.rpow_natCast (Real.exp η) 2, ← Real.rpow_mul (Real.exp_pos η).le,
      show ((2 : ℕ) : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) by push_cast; ring, ← Real.exp_mul, mul_comm]
  have hcoth2 : (Real.coth η - 1) / (Real.coth η + 1) = Real.exp (-2 * η) := by
    rw [← inv_div, hcoth_div, ← inv_pow, ← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hcoth_half : (Real.coth η + 1) / 2 = Real.exp η / (2 * Real.sinh η) := by
    rw [Real.coth_def]; field_simp [hsh_ne]; rw [Real.cosh_add_sinh]
  have hp := Real.hasSum_assocLegendreFirst (d : ℝ) (-(n : ℝ)) (Real.one_lt_coth_of_pos hη)
  have htrunc : ∀ k ∉ Finset.range (d + 1),
      ((Real.coth η + 1) / (Real.coth η - 1)) ^ (-(n : ℝ) / 2) *
        ((Real.coth η + 1) / 2) ^ (d : ℝ) *
        (((ascPochhammer ℝ k).eval (-(d : ℝ)) * (ascPochhammer ℝ k).eval (-(d : ℝ) - -(n : ℝ))) /
          (k ! * Real.Gamma (1 - -(n : ℝ) + k)) *
          ((Real.coth η - 1) / (Real.coth η + 1)) ^ k) = 0 := fun k hk ↦ by
    rw [mem_range, not_lt] at hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
    have hp0 : (ascPochhammer ℝ (m + (d + 1))).eval (-(d : ℝ)) = 0 := by
      induction m with
      | zero =>
        rw [zero_add, ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast,
          neg_add_cancel, mul_zero]
      | succ m ih =>
        rw [show m + 1 + (d + 1) = (m + (d + 1)) + 1 by omega, ascPochhammer_succ_right,
          eval_mul, ih, zero_mul]
    simp [hp0]
  rw [← (hasSum_sum_of_ne_finset_zero htrunc).unique hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hrpow, hcoth2, hcoth_half, Real.rpow_natCast,
    show -(d : ℝ) - -(n : ℝ) = (n : ℝ) - (d : ℝ) by ring,
    show (1 : ℝ) - -(n : ℝ) + (k : ℝ) = ((n + k : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial]

/-- Explicit Fourier cosine series for $(\cosh\eta - \cos\psi)^{-2}$ ($q = 2$, Eq. (16)):
$$\sum_{n = 0}^\infty \frac{\varepsilon_n \cos(n\psi) e^{-n\eta} (\cosh\eta + n\sinh\eta)}
  {\sinh^3\eta} = \frac{1}{(\cosh\eta - \cos\psi)^2}.$$ -/
theorem inv_cosh_sub_cos_sq_fourier {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    HasSum (fun n : ℕ ↦
        Real.neumannFactor n * Real.cos ((n : ℝ) * ψ) * Real.exp (-(n : ℝ) * η) *
          (Real.cosh η + (n : ℝ) * Real.sinh η) / (Real.sinh η) ^ 3)
      (1 / (Real.cosh η - Real.cos ψ) ^ 2) := by
  obtain ⟨hur, _, _, _, _, hm2_r, _, _, _⟩ := exp_mul_eta_pows η
  refine (Real.hasSum_inv_cosh_sub_cos_pow (q := 2) (by omega) hη ψ).congr_fun fun n ↦ ?_
  have hsh_pos : 0 < Real.sinh η := Real.sinh_pos_iff.mpr hη
  have hsh_ne : Real.sinh η ≠ 0 := hsh_pos.ne'
  have hP1 : Real.assocLegendreFirst 1 (-(n : ℝ)) (Real.coth η) =
      Real.exp (-(n : ℝ) * η) * (Real.cosh η + (n : ℝ) * Real.sinh η) /
        (((n + 1)! : ℝ) * Real.sinh η) := by
    have hp := assocLegendreFirst_nat_neg_coth 1 n hη
    simp only [Nat.cast_one, pow_one] at hp
    rw [hp, sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_zero, pow_one,
      ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X, add_zero, one_mul]
    rw [show ((n + 1)! : ℝ) = ((n + 1 : ℕ) : ℝ) * (n ! : ℝ) by
      rw [Nat.factorial_succ, Nat.cast_mul]]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero,
      (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0), hsh_ne, (Real.exp_pos _).ne']
    simp only [Real.cosh_eq, Real.sinh_eq, hm2_r]
    linear_combination -((n : ℝ) - 1) * Real.exp (-η) * hur
  simp only [show (2 - 1 : ℕ) = 1 by rfl, Nat.factorial_one, Nat.cast_one, Nat.cast_ofNat,
    div_one, show n + 2 - 1 = n + 1 by omega]
  rw [hP1, Real.rpow_neg hsh_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp [Nat.cast_ne_zero.mpr (n + 1).factorial_ne_zero, hsh_ne]

/-- Explicit Fourier cosine series for $(\cosh\eta - \cos\psi)^2\log(\cosh\eta - \cos\psi)$
($p = 2$, Eq. (17)). -/
theorem log_fourier_p2 {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    HasSum (fun m : ℕ ↦
        -(4 : ℝ) * Real.exp (-((m + 3 : ℕ) : ℝ) * η) * Real.cos (((m + 3 : ℕ) : ℝ) * ψ) /
          (((m + 3 : ℕ) : ℝ) * ((((m + 3 : ℕ) : ℝ) ^ 2) - 1) * ((((m + 3 : ℕ) : ℝ) ^ 2) - 4)) *
          (((((m + 3 : ℕ) : ℝ) ^ 2) - 1) * (Real.sinh η) ^ 2 +
            3 * ((m + 3 : ℕ) : ℝ) * Real.sinh η * Real.cosh η + 3 * (Real.cosh η) ^ 2))
      ((Real.cosh η - Real.cos ψ) ^ 2 * Real.log (Real.cosh η - Real.cos ψ) -
        ((η - Real.log 2) * ((Real.cosh η) ^ 2 + 1 / 2) +
          2 * Real.cosh η * Real.exp (-η) - (1 / 4 : ℝ) * Real.exp (-2 * η) +
          (-2 * (η - Real.log 2) * Real.cosh η -
            (2 * (Real.cosh η) ^ 2 + 3 / 2) * Real.exp (-η) +
            Real.cosh η * Real.exp (-2 * η) - (1 / 6 : ℝ) * Real.exp (-3 * η)) * Real.cos ψ +
          ((1 / 2 : ℝ) * (η - Real.log 2) + 2 * Real.cosh η * Real.exp (-η) -
            (1 / 2 : ℝ) * (2 * (Real.cosh η) ^ 2 + 1) * Real.exp (-2 * η) +
            (2 / 3 : ℝ) * Real.cosh η * Real.exp (-3 * η) -
            (1 / 8 : ℝ) * Real.exp (-4 * η)) * Real.cos (2 * ψ))) := by
  obtain ⟨hur, hm1, hp1, hm2, hm2'', _, hp2, hm3, hm4⟩ := exp_mul_eta_pows η
  have hshift := (hasSum_nat_add_iff' 3).mpr (hasSum_frakP_cosh_sub_cos_pow_log 2 hη ψ)
  have h0 : frakP 0 2 (Real.cosh η) =
      2 * Real.cosh η * Real.exp (-η) - (1 / 4 : ℝ) * Real.exp (-2 * η) := by
    rw [frakP_zero_left, frakr_cosh _ 2 _ _ hη]; simp only [Nat.cast_ofNat, Int.cast_zero]
    rw [show Finset.Icc (-2 : ℤ) (-1) = insert (-2) {-1} by decide, sum_insert (by decide),
      sum_singleton, logPoly_two_neg_two, logPoly_two_neg_one, eval_C, eval_X]
    push_cast; simp only [hm1, hm2]; norm_num; ring
  have h1 : frakP 1 2 (Real.cosh η) = -(2 * (Real.cosh η) ^ 2 + 3 / 2) * Real.exp (-η) +
      Real.cosh η * Real.exp (-2 * η) - (1 / 6 : ℝ) * Real.exp (-3 * η) := by
    rw [frakP_of_lt le_rfl (by omega), coeffD_cosh 1 2 hη, coeffE_cosh 1 2 hη,
      ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
      frakr_cosh _ 2 _ _ hη, frakr_cosh _ 2 _ _ hη]
    simp only [Nat.cast_one, Nat.cast_ofNat, Int.cast_one, Int.cast_neg]
    rw [show Finset.Icc (-2 : ℤ) (-1 - 1) = {-2} by decide,
      show Finset.Icc (-2 : ℤ) (1 - 1) = insert (-2) (insert (-1) {0}) by decide, sum_singleton,
      sum_insert (by decide), sum_insert (by decide), sum_singleton, logPoly_two_neg_two,
      logPoly_two_neg_one, logPoly_two_zero]
    simp only [eval_C, eval_X, eval_add, eval_pow]
    push_cast; simp only [zero_mul, Real.exp_zero, hm1, hp1, hm2, hm3]; norm_num
    linear_combination -(1 / 2 : ℝ) * Real.exp (-η) * hur
  have h2 : frakP 2 2 (Real.cosh η) = 2 * Real.cosh η * Real.exp (-η) -
      (1 / 2 : ℝ) * (2 * (Real.cosh η) ^ 2 + 1) * Real.exp (-2 * η) +
      (2 / 3 : ℝ) * Real.cosh η * Real.exp (-3 * η) - (1 / 8 : ℝ) * Real.exp (-4 * η) := by
    rw [frakP_self (by omega), ← exp_neg_eq_cosh_sub_sqrt hη, ← Real.exp_nat_mul,
      frakr_cosh _ 2 _ _ hη]
    simp only [Nat.cast_ofNat, Int.cast_ofNat]
    rw [show Finset.Icc (-2 : ℤ) (2 - 1) = insert (-2) (insert (-1) (insert 0 {1})) by decide,
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
      logPoly_two_neg_two, logPoly_two_neg_one, logPoly_two_zero, logPoly_two_one]
    simp only [eval_C, eval_X, eval_add, eval_pow]
    push_cast; simp only [zero_mul, Real.exp_zero, hm1, hp1, hm2, hm2'', hm3, hm4]; norm_num
    linear_combination 2 * Real.cosh η * Real.exp (-η) * hur
  convert hshift using 1
  · ext m
    set N : ℕ := m + 3; have hgt : 2 + 1 ≤ N := by dsimp [N]; omega
    rw [frakP_of_gt hgt, ← exp_neg_eq_cosh_sub_sqrt hη, ← Real.exp_nat_mul, mul_neg, neg_mul,
      frakr_cosh _ 2 _ _ hη]
    simp only [Nat.cast_ofNat, Int.cast_natCast]
    rw [show Finset.Icc (-2 : ℤ) 2 = insert (-2) (insert (-1) (insert 0 (insert 1 {2}))) by
        decide, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton, logPoly_two_neg_two, logPoly_two_neg_one,
      logPoly_two_zero, logPoly_two_one, logPoly_two_two]
    simp only [eval_C, eval_X, eval_add, eval_pow]
    push_cast; simp only [zero_mul, Real.exp_zero, sub_zero, hm1, hp1, hm2, hp2]
    have hn_pos : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hgt
    field_simp [show (N : ℝ) ≠ 0 by linarith, show (N : ℝ) - 1 ≠ 0 by linarith,
      show (N : ℝ) + 1 ≠ 0 by linarith, show (N : ℝ) - 2 ≠ 0 by linarith,
      show (N : ℝ) + 2 ≠ 0 by linarith, show (N : ℝ) ^ 2 - 1 ≠ 0 by nlinarith,
      show (N : ℝ) ^ 2 - 4 ≠ 0 by nlinarith]
    simp only [Real.cosh_eq, Real.sinh_eq]
    linear_combination
      Real.cos ((N : ℝ) * ψ) * (-4 * ((N : ℝ) ^ 2 - 1) ^ 2 * ((N : ℝ) ^ 2 - 4) ^ 2) * hur
  · rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, zero_add, h0, h1, h2]
    push_cast; simp only [zero_mul, one_mul, Real.cos_zero]
    linear_combination -(1 / 2 : ℝ) * (η - Real.log 2) * Real.cos_two_mul ψ

/-- Explicit Fourier cosine series for $(\cosh\eta - \cos\psi)^{-3}$ ($q = 3$, Eq. (18)):
$$\sum_{n = 0}^\infty \frac{\varepsilon_n \cos(n\psi) e^{-n\eta}
  \bigl((n^2 - 1)\sinh^2\eta + 3n\sinh\eta\cosh\eta + 3\cosh^2\eta\bigr)}{2\sinh^5\eta}
  = \frac{1}{(\cosh\eta - \cos\psi)^3}.$$ -/
theorem inv_cosh_sub_cos_cube_fourier {η : ℝ} (hη : 0 < η) (ψ : ℝ) :
    HasSum (fun n : ℕ ↦
        Real.neumannFactor n * Real.cos ((n : ℝ) * ψ) * Real.exp (-(n : ℝ) * η) *
          ((((n : ℝ) ^ 2) - 1) * (Real.sinh η) ^ 2 +
            3 * (n : ℝ) * Real.sinh η * Real.cosh η + 3 * (Real.cosh η) ^ 2) /
          (2 * (Real.sinh η) ^ 5))
      (1 / (Real.cosh η - Real.cos ψ) ^ 3) := by
  obtain ⟨hur, _, _, _, _, hm2_r, _, _, _⟩ := exp_mul_eta_pows η
  refine (Real.hasSum_inv_cosh_sub_cos_pow (q := 3) (by omega) hη ψ).congr_fun fun n ↦ ?_
  have hsh_pos : 0 < Real.sinh η := Real.sinh_pos_iff.mpr hη
  have hsh_ne : Real.sinh η ≠ 0 := hsh_pos.ne'
  have hP2 : Real.assocLegendreFirst 2 (-(n : ℝ)) (Real.coth η) =
      Real.exp (-(n : ℝ) * η) * ((((n : ℝ) ^ 2) - 1) * (Real.sinh η) ^ 2 +
        3 * (n : ℝ) * Real.sinh η * Real.cosh η + 3 * (Real.cosh η) ^ 2) /
        (((n + 2)! : ℝ) * (Real.sinh η) ^ 2) := by
    have hp := assocLegendreFirst_nat_neg_coth 2 n hη
    have hp2_eval : ∀ a : ℝ, (ascPochhammer ℝ 2).eval a = a * (a + 1) := fun a ↦ by
      rw [show (2 : ℕ) = 1 + 1 by rfl, ascPochhammer_succ_right, ascPochhammer_one]
      simp [eval_mul, eval_add, eval_X, eval_one]
    simp only [Nat.cast_ofNat] at hp
    rw [hp, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
      Nat.cast_ofNat, pow_zero, pow_one, ascPochhammer_zero, ascPochhammer_one, eval_one,
      eval_X, hp2_eval, add_zero, one_mul]
    rw [show ((n + 1)! : ℝ) = ((n + 1 : ℕ) : ℝ) * (n ! : ℝ) by
        rw [Nat.factorial_succ, Nat.cast_mul],
      show ((n + 2)! : ℝ) = ((n + 2 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * (n ! : ℝ)) by
        rw [show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
          Nat.cast_mul, Nat.cast_mul]]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero, (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0),
      (by positivity : ((n + 2 : ℕ) : ℝ) ≠ 0), hsh_ne, (Real.exp_pos _).ne']
    simp only [Real.cosh_eq, Real.sinh_eq, hm2_r]
    set u := Real.exp η; set r := Real.exp (-η)
    linear_combination
      (-2 * ((n : ℝ) ^ 2 - 4) * (u * r + 1) +
        ((n : ℝ) - 2) * ((n : ℝ) - 1) * r ^ 2 * (u * r + 1) + 2 * ((n : ℝ) ^ 2 - 4)) * hur
  simp only [show (3 - 1 : ℕ) = 2 by rfl, Nat.factorial_two, Nat.cast_ofNat,
    show n + 3 - 1 = n + 2 by omega]
  rw [hP2, Real.rpow_neg hsh_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp [Nat.cast_ne_zero.mpr (n + 2).factorial_ne_zero, hsh_ne]

end Papers.arxiv_1202_1811

end
