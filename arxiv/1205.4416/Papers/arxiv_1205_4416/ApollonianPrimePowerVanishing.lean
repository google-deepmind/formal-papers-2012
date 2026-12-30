/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ApollonianSingularSeriesCRT
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime-Power and Non-Squarefree Vanishing of Apollonian Local Densities

Proves unconditionally that for every prime $p \ge 5$, every $k \ge 2$, every primitive
Descartes quadruple $v_0$, every curvature coordinate $i \in \mathrm{Fin}\ 4$, and every
$n \in \mathbb{Z}$, the local modular density vanishes identically:
$$\mathrm{apollonianLocalDensity}(v_0, i, n, p^k) = 0.$$

The proof averages over the infinitesimal congruence neighborhood
$\varphi(t) = U^{-1}(I + p^{k-1} \sum_{m=0}^5 t_m X_m) U \in \mathrm{SL}_2(\mathrm{ZiMod}(p^k))$
($t \in (\mathbb{Z}/p\mathbb{Z})^6$, using $(p^{k-1})^2 \equiv 0 \pmod{p^k}$), verifies that
for every nonzero isotropic vector $w \in \mathbb{F}_p^4$ at least one of the 6 Lie-algebra
derivatives $(D_m w)_i$ is nonzero modulo $p$, and applies the Ramanujan-sum orthogonality
identity `ramanujanSum_prime_pow_shift_sum_eq_zero`.

Combining with CRT multiplicativity (`ApollonianSingularSeriesCRT.lean`) yields
`apollonianLocalDensity_eq_zero_of_not_squarefree`: for every $q \ge 1$ with $\gcd(q, 6) = 1$,
$\mathrm{apollonianLocalDensity}(v_0, i, n, q) = 0$ whenever $q$ is not squarefree.
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix Finset

/-! ### 1. Ramanujan-Sum Orthogonality for Prime-Power Shifts -/

/-- For a prime `p`, `k ≥ 2`, any integer `m`, and any integer `c` not divisible by `p`,
averaging `ramanujanSum (p ^ k)` over the `p` shifts `m + b * c * p ^ (k - 1)` (`0 ≤ b < p`)
gives `0`. -/
theorem ramanujanSum_prime_pow_shift_sum_eq_zero {p k : ℕ} (hp : Nat.Prime p) (hk : 2 ≤ k)
    (m c : ℤ) (hc : ¬ (p : ℤ) ∣ c) :
    ∑ b ∈ Finset.range p, ramanujanSum (p ^ k) (m + (b : ℤ) * c * (p ^ (k - 1) : ℕ)) = 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hpk_cast : ((p ^ k : ℕ) : ℝ) = (p : ℝ) * ((p ^ (k - 1) : ℕ) : ℝ) := by
    have hpow : p ^ k = p * p ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    exact_mod_cast hpow
  simp only [ramanujanSum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hcop : Nat.Coprime r (p ^ k) := (Finset.mem_filter.mp hr).2
  have hr_ndvd : ¬ p ∣ r := by
    intro hdvd
    have hcop_p : Nat.Coprime r p := hcop.coprime_dvd_right (dvd_pow_self p (by omega))
    have : p ∣ Nat.gcd r p := Nat.dvd_gcd hdvd dvd_rfl
    rw [hcop_p.gcd_eq_one] at this
    exact hp.ne_one (Nat.dvd_one.mp this)
  have hrc_ndvd : ¬ (p : ℤ) ∣ (r : ℤ) * c := by
    intro hdvd
    have hnat : p ∣ r * c.natAbs := by
      have h1 : (p : ℤ) ∣ (((r : ℤ) * c).natAbs : ℤ) := Int.dvd_natAbs.mpr hdvd
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
      exact Int.natCast_dvd_natCast.mp h1
    rcases hp.dvd_mul.mp hnat with h1 | h2
    · exact hr_ndvd h1
    · exact hc (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h2))
  have hp_neC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((r : ℤ) * c : ℤ) : ℝ) / (p : ℝ))
  have hterm : ∀ b ∈ Finset.range p,
      Complex.exp (2 * Real.pi * Complex.I *
          (((r : ℤ) * (m + (b : ℤ) * c * (p ^ (k - 1) : ℕ)) : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ)) =
        Complex.exp (2 * Real.pi * Complex.I * (((r : ℤ) * m : ℤ) : ℝ) / ((p ^ k : ℕ) : ℝ)) *
          ζ ^ b := by
    intro b _
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    have hpk_C : (((p ^ k : ℕ) : ℝ) : ℂ) = (p : ℂ) * ((p : ℂ) ^ (k - 1)) := by
      have hpow : p ^ k = p * p ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      rw [hpow]; push_cast; rfl
    rw [hpk_C]
    push_cast
    field_simp [hp_neC]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : (((r : ℤ) * c : ℤ) : ℂ) = (n : ℂ) * (p : ℂ) := by
      have h2 : (2 * Real.pi * Complex.I) * ((((r : ℤ) * c : ℤ) : ℂ) / (p : ℂ)) =
          (2 * Real.pi * Complex.I) * (n : ℂ) := by
        have hstep : 2 * ↑Real.pi * Complex.I * ↑↑((r : ℤ) * c) / (p : ℂ) =
            (2 * ↑Real.pi * Complex.I) * ((((r : ℤ) * c : ℤ) : ℂ) / (p : ℂ)) := by
          push_cast; ring
        rw [← hstep]
        have hn' : 2 * ↑Real.pi * Complex.I * ↑↑((r : ℤ) * c) / (p : ℂ) =
            (n : ℂ) * (2 * ↑Real.pi * Complex.I) := by
          simpa using hn
        rw [hn']; ring
      have h3 := mul_left_cancel₀ hpi_ne h2
      exact (div_eq_iff hp_neC).mp h3
    have hint : (r : ℤ) * c = (p : ℤ) * n := by
      have : (((r : ℤ) * c : ℤ) : ℂ) = (((p : ℤ) * n : ℤ) : ℂ) := by
        rw [hmul]; push_cast; ring
      exact Int.cast_injective this
    exact hrc_ndvd ⟨n, hint⟩
  have hζ_pow : ζ ^ p = 1 := by
    rw [← Complex.exp_natCast_mul]
    rw [Complex.exp_eq_one_iff]
    refine ⟨(r : ℤ) * c, ?_⟩
    push_cast
    field_simp [hp_neC]
  rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div, mul_zero]

/-! ### 2. Infinitesimal Lie-Algebra Neighborhood in $\mathrm{SL}_2(\mathrm{ZiMod}(p^k))$ -/

/-- General traceless $2 \times 2$ matrix over `ZiMod q` parameterized by `t : Fin 6 → ZMod q`:
`[[t₀ + t₁ i, t₂ + t₃ i], [t₄ + t₅ i, -(t₀ + t₁ i)]]`. -/
@[expose] def sl2LieElem (q : ℕ) (t : Fin 6 → ZMod q) : Matrix (Fin 2) (Fin 2) (ZiMod q) :=
  !![⟨t 0, t 1⟩, ⟨t 2, t 3⟩; ⟨t 4, t 5⟩, ⟨-t 0, -t 1⟩]

/-- Infinitesimal element $I + \varepsilon \cdot Y(t)$ in $M_2(\mathrm{ZiMod}\ q)$. -/
@[expose] def sl2Infinitesimal (q : ℕ) (ε : ZMod q) (t : Fin 6 → ZMod q) :
    Matrix (Fin 2) (Fin 2) (ZiMod q) :=
  !![⟨1 + ε * t 0, ε * t 1⟩, ⟨ε * t 2, ε * t 3⟩;
     ⟨ε * t 4, ε * t 5⟩, ⟨1 - ε * t 0, -(ε * t 1)⟩]

/-- When `ε ^ 2 = 0` in `ZMod q`, `sl2Infinitesimal q ε t` has determinant `1`. -/
theorem sl2Infinitesimal_det (q : ℕ) (ε : ZMod q) (hε2 : ε ^ 2 = 0) (t : Fin 6 → ZMod q) :
    (sl2Infinitesimal q ε t).det = 1 := by
  simp only [Matrix.det_fin_two, sl2Infinitesimal, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ext
  · simp only [ZiMod.sub_re, ZiMod.mul_re, ZiMod.one_re]
    linear_combination (-t 0 ^ 2 + t 1 ^ 2 - t 2 * t 4 + t 3 * t 5) * hε2
  · simp only [ZiMod.sub_im, ZiMod.mul_im, ZiMod.one_im]
    linear_combination (-2 * t 0 * t 1 - t 2 * t 5 - t 3 * t 4) * hε2

/-- Linearized derivative of `spinConjJMod q * spinIota0Mod q (I + ε Y(t))` applied to `w`:
returns the 4-vector of coefficients of `ε` in `J * spinIota0(I + ε Y(t)) * w`. -/
@[expose] def spinDerivJ (q : ℕ) (t : Fin 6 → ZMod q) (w : Fin 4 → ZMod q) : Fin 4 → ZMod q :=
  ![(-2 * w 0 - 2 * w 3) * t 0 + (-2 * w 1 + 2 * w 2) * t 1 + (-w 1 + 2 * w 3) * t 2 +
      (-w 2 + 2 * w 3) * t 3 + (-2 * w 0 - w 1) * t 4 + (2 * w 0 + w 2) * t 5,
    (-2 * w 0 - 2 * w 3) * t 0 + (2 * w 1 + 2 * w 2) * t 1 + (-w 1 + 2 * w 3) * t 2 +
      (-w 2 - 2 * w 3) * t 3 + (-2 * w 0 - w 1) * t 4 + (-2 * w 0 + w 2) * t 5,
    (-8 * w 3) * t 0 + (2 * w 2) * t 1 + (2 * w 3) * t 2 + (-2 * w 0 - 4 * w 1) * t 4 +
      (4 * w 2) * t 5,
    (-2 * w 2) * t 1 + (-2 * w 3) * t 2 + (2 * w 0) * t 4]

/-- Exact first-order Taylor expansion of `spinConjJMod q * spinIota0Mod q (sl2Infinitesimal q ε t)`
when `ε ^ 2 = 0` in `ZMod q`. -/
theorem spinConjJMod_mul_spinIota0Mod_infinitesimal (q : ℕ) (ε : ZMod q) (hε2 : ε ^ 2 = 0)
    (t : Fin 6 → ZMod q) (w : Fin 4 → ZMod q) :
    (spinConjJMod q * spinIota0Mod q (sl2Infinitesimal q ε t)) *ᵥ w =
      spinConjJMod q *ᵥ w + ε • spinDerivJ q t w := by
  rw [← Matrix.mulVec_mulVec]
  ext i
  fin_cases i <;>
  · rw [← sub_eq_zero]
    simp only [spinConjJMod, spinConjJ, spinIota0Mod, sl2Infinitesimal, spinDerivJ,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Fin.reduceFinMk, eq_intCast, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat]
    ring_nf
    simp [hε2]

private lemma spinDerivJ_add (q : ℕ) (t₁ t₂ : Fin 6 → ZMod q) (w : Fin 4 → ZMod q) :
    spinDerivJ q (t₁ + t₂) w = spinDerivJ q t₁ w + spinDerivJ q t₂ w := by
  ext i
  fin_cases i <;> simp [spinDerivJ] <;> ring

private lemma spinDerivJ_smul (q : ℕ) (a : ZMod q) (t : Fin 6 → ZMod q) (w : Fin 4 → ZMod q) :
    spinDerivJ q (a • t) w = a • spinDerivJ q t w := by
  ext i
  fin_cases i <;> simp [spinDerivJ] <;> ring

private lemma spinDerivJ_castHom {d q : ℕ} (hd : d ∣ q) (t : Fin 6 → ZMod q) (w : Fin 4 → ZMod q)
    (i : Fin 4) :
    ZMod.castHom hd (ZMod d) (spinDerivJ q t w i) =
      spinDerivJ d (fun m ↦ ZMod.castHom hd (ZMod d) (t m))
        (fun j ↦ ZMod.castHom hd (ZMod d) (w j)) i := by
  fin_cases i <;>
    simp [spinDerivJ, map_add, map_sub, map_mul, map_neg, map_ofNat]

/-- **Non-Degeneracy of the Lie-Algebra Derivative on the Isotropic Cone**:
for every odd prime `p`, every nonzero isotropic vector `w ∈ (ZMod p)^4` (`quadForm0Mod p w = 0`),
and every coordinate `i : Fin 4`, there exists a basis direction `m₀ : Fin 6` such that
`spinDerivJ p (Pi.single m₀ 1) w i ≠ 0`. -/
theorem exists_spinDerivJ_ne_zero (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (w : Fin 4 → ZMod p) (hw_ne : w ≠ 0) (hw_iso : quadForm0Mod p w = 0) (i : Fin 4) :
    ∃ m₀ : Fin 6, spinDerivJ p (Pi.single m₀ 1) w i ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h4 : (4 : ZMod p) ≠ 0 := by
    intro h4
    have : (2 : ZMod p) * 2 = 0 := by linear_combination h4
    exact h2 ((mul_eq_zero.mp this).elim id id)
  have h8 : (8 : ZMod p) ≠ 0 := by
    intro h8
    have : (2 : ZMod p) * 4 = 0 := by linear_combination h8
    exact (mul_eq_zero.mp this).elim h2 h4
  by_contra hall
  push Not at hall
  have h0 := hall 0
  have h1 := hall 1
  have h2' := hall 2
  have h3 := hall 3
  have h4' := hall 4
  have h5 := hall 5
  dsimp only [quadForm0Mod] at hw_iso
  fin_cases i
  · have ha0 : -2 * w 0 - 2 * w 3 = 0 := by simpa [spinDerivJ] using h0
    have ha2 : -w 1 + 2 * w 3 = 0 := by simpa [spinDerivJ] using h2'
    have ha3 : -w 2 + 2 * w 3 = 0 := by simpa [spinDerivJ] using h3
    have hw3 : w 3 = -w 0 := by
      have : 2 * (w 0 + w 3) = 0 := by linear_combination -ha0
      linear_combination (mul_eq_zero.mp this).resolve_left h2
    have hw1 : w 1 = -2 * w 0 := by linear_combination -ha2 + 2 * hw3
    have hw2 : w 2 = -2 * w 0 := by linear_combination -ha3 + 2 * hw3
    have hw0_sq : 4 * w 0 ^ 2 = 0 := by
      linear_combination hw_iso - (w 1 - 2 * w 0) * hw1 - (w 2 - 2 * w 0) * hw2 - 4 * w 0 * hw3
    have hw0 : w 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hw0_sq).resolve_left h4)
    apply hw_ne; ext k; fin_cases k <;> simp [hw0, hw1, hw2, hw3]
  · have ha0 : -2 * w 0 - 2 * w 3 = 0 := by simpa [spinDerivJ] using h0
    have ha2 : -w 1 + 2 * w 3 = 0 := by simpa [spinDerivJ] using h2'
    have ha3 : -w 2 - 2 * w 3 = 0 := by simpa [spinDerivJ] using h3
    have hw3 : w 3 = -w 0 := by
      have : 2 * (w 0 + w 3) = 0 := by linear_combination -ha0
      linear_combination (mul_eq_zero.mp this).resolve_left h2
    have hw1 : w 1 = -2 * w 0 := by linear_combination -ha2 + 2 * hw3
    have hw2 : w 2 = 2 * w 0 := by linear_combination -ha3 - 2 * hw3
    have hw0_sq : 4 * w 0 ^ 2 = 0 := by
      linear_combination hw_iso - (w 1 - 2 * w 0) * hw1 - (w 2 + 2 * w 0) * hw2 - 4 * w 0 * hw3
    have hw0 : w 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hw0_sq).resolve_left h4)
    apply hw_ne; ext k; fin_cases k <;> simp [hw0, hw1, hw2, hw3]
  · have ha0 : -8 * w 3 = 0 := by simpa [spinDerivJ] using h0
    have ha1 : 2 * w 2 = 0 := by simpa [spinDerivJ] using h1
    have ha4 : -2 * w 0 - 4 * w 1 = 0 := by simpa [spinDerivJ] using h4'
    have hw3 : w 3 = 0 :=
      (mul_eq_zero.mp (by linear_combination -ha0 : 8 * w 3 = 0)).resolve_left h8
    have hw2 : w 2 = 0 := (mul_eq_zero.mp ha1).resolve_left h2
    have hw1_sq : w 1 ^ 2 = 0 := by linear_combination hw_iso - w 2 * hw2 - 4 * w 0 * hw3
    have hw1 : w 1 = 0 := sq_eq_zero_iff.mp hw1_sq
    have hw0 : w 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination -ha4 - 4 * hw1 : 2 * w 0 = 0)).resolve_left h2
    apply hw_ne; ext k; fin_cases k <;> simp [hw0, hw1, hw2, hw3]
  · have ha1 : -2 * w 2 = 0 := by simpa [spinDerivJ] using h1
    have ha2 : -2 * w 3 = 0 := by simpa [spinDerivJ] using h2'
    have ha4 : 2 * w 0 = 0 := by simpa [spinDerivJ] using h4'
    have hw2 : w 2 = 0 :=
      (mul_eq_zero.mp (by linear_combination -ha1 : 2 * w 2 = 0)).resolve_left h2
    have hw3 : w 3 = 0 :=
      (mul_eq_zero.mp (by linear_combination -ha2 : 2 * w 3 = 0)).resolve_left h2
    have hw0 : w 0 = 0 := (mul_eq_zero.mp ha4).resolve_left h2
    have hw1_sq : w 1 ^ 2 = 0 := by linear_combination hw_iso - w 2 * hw2 - 4 * w 3 * hw0
    have hw1 : w 1 = 0 := sq_eq_zero_iff.mp hw1_sq
    apply hw_ne; ext k; fin_cases k <;> simp [hw0, hw1, hw2, hw3]

/-! ### 3. Prime-Power Vanishing (`p ≥ 5`, `k ≥ 2`) and Non-Squarefree Vanishing -/

/-- Exact compatibility between `apollonianSpinToSO` and
`spinConjJMod * spinIota0Mod * spinConjJInv4Mod` modulo any odd `q`. -/
private lemma four_mul_phase_zmod_eq (q : ℕ) (hq_odd : Odd q)
    (v₀ : Fin 4 → ℤ) (i : Fin 4) (γ₀ : varjuGammaBar q) :
    ((4 * apollonianSpinPhase v₀ i q γ₀ : ℤ) : ZMod q) =
      ((spinConjJMod q * spinIota0Mod q (varjuConjUMod q * γ₀.val.val * varjuConjUInvMod q) *
        spinConjJInv4Mod q) *ᵥ (fun j ↦ (v₀ j : ZMod q))) i := by
  let g := (apollonianSpinMod_surjective q γ₀).choose
  have hg : apollonianSpinMod q g = γ₀ := (apollonianSpinMod_surjective q γ₀).choose_spec
  have h4eq : (4 : ℤ) • apollonianSpinToSO g = spinIota4Int g.val.val :=
    four_smul_apollonianSpinToSO g
  have hU : varjuConjU.map (gaussianToZiMod q) = varjuConjUMod q := by
    ext r c
    · fin_cases r <;> fin_cases c <;>
        simp [varjuConjU, varjuConjUMod, gaussianToZiMod, ZiMod.one_re, ZiMod.zero_re]
    · fin_cases r <;> fin_cases c <;>
        simp [varjuConjU, varjuConjUMod, gaussianToZiMod, ZiMod.one_im, ZiMod.zero_im]
  have hUInv : varjuConjUInv.map (gaussianToZiMod q) = varjuConjUInvMod q := by
    ext r c
    · fin_cases r <;> fin_cases c <;>
        simp [varjuConjUInv, varjuConjUInvMod, gaussianToZiMod, ZiMod.one_re, ZiMod.zero_re]
    · fin_cases r <;> fin_cases c <;>
        simp [varjuConjUInv, varjuConjUInvMod, gaussianToZiMod, ZiMod.one_im, ZiMod.zero_im]
  have h0mod : spinIota0Mod q ((varjuConjU * g.val.val * varjuConjUInv).map (gaussianToZiMod q)) =
      (spinIota0Int (varjuConjU * g.val.val * varjuConjUInv)).map (Int.castRingHom (ZMod q)) := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [spinIota0Mod, spinIota0Int, gaussianToZiMod, Matrix.map_apply]
  have hmat : (4 : ZMod q) • ((apollonianSpinToSO g).map (Int.castRingHom (ZMod q))) =
      spinConjJMod q * spinIota0Mod q (varjuConjUMod q * γ₀.val.val * varjuConjUInvMod q) *
        spinConjJInv4Mod q := by
    have hmod_eq : γ₀.val.val = g.val.val.map (gaussianToZiMod q) := by
      rw [← hg]; rfl
    rw [hmod_eq, ← hU, ← hUInv, ← Matrix.map_mul, ← Matrix.map_mul, h0mod]
    ext r c
    have hrc := congr_arg (Int.castRingHom (ZMod q)) (congr_fun (congr_fun h4eq r) c)
    simpa [spinIota4Int, spinConjJMod, spinConjJInv4Mod, Matrix.map_mul, Matrix.mul_apply,
      Fin.sum_univ_four] using hrc
  have _ := hq_odd
  have hvec := congr_fun (congr_arg (· *ᵥ (fun j ↦ (v₀ j : ZMod q))) hmat) i
  rw [Matrix.smul_mulVec] at hvec
  dsimp only [apollonianSpinPhase]
  have hcast : ((4 * (apollonianSpinToSO g *ᵥ v₀) i : ℤ) : ZMod q) =
      (4 : ZMod q) * (((apollonianSpinToSO g).map (Int.castRingHom (ZMod q))) *ᵥ
        (fun j ↦ (v₀ j : ZMod q))) i := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_add]
  exact hcast.trans hvec

private lemma sl2Infinitesimal_conj_mem_varjuGammaBar {p k : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hk : 2 ≤ k) (t : Fin 6 → ZMod (p ^ k)) :
    let ε : ZMod (p ^ k) := ((p ^ (k - 1) : ℕ) : ZMod (p ^ k))
    have hε2 : ε ^ 2 = 0 := by
      dsimp only [ε]
      rw [← Nat.cast_pow (p ^ (k - 1)) 2, ZMod.natCast_eq_zero_iff, ← pow_mul]
      exact Nat.pow_dvd_pow p (by omega)
    let M : Matrix (Fin 2) (Fin 2) (ZiMod (p ^ k)) :=
      varjuConjUInvMod (p ^ k) * sl2Infinitesimal (p ^ k) ε t * varjuConjUMod (p ^ k)
    have hdet : M.det = 1 := by
      have hUdet : (varjuConjUInvMod (p ^ k)).det * (varjuConjUMod (p ^ k)).det = 1 := by
        rw [← Matrix.det_mul, varjuConjUInvMod_mul, Matrix.det_one]
      dsimp only [M]
      rw [Matrix.det_mul, Matrix.det_mul, sl2Infinitesimal_det (p ^ k) ε hε2, mul_one, hUdet]
    (⟨M, hdet⟩ : SpecialLinearGroup (Fin 2) (ZiMod (p ^ k))) ∈ varjuGammaBar (p ^ k) := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hpk_odd : Odd (p ^ k) := (hp.odd_of_ne_two (by omega)).pow
  have hgcd_dvd_p : Nat.gcd (p ^ k) (2 ^ 8 * 3) ∣ p := by
    obtain ⟨j, hj_le, hgcd_eq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ k) (2 ^ 8 * 3))
    rw [hgcd_eq]
    by_cases hj1 : j ≤ 1
    · exact (Nat.pow_dvd_pow p hj1).trans (by simp)
    · exfalso
      have hp2_dvd : p ^ 2 ∣ 2 ^ 8 * 3 :=
        (Nat.pow_dvd_pow p (by omega : 2 ≤ j)).trans
          (hgcd_eq ▸ Nat.gcd_dvd_right (p ^ k) (2 ^ 8 * 3))
      have hp_dvd_768 : p ∣ 2 ^ 8 * 3 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2_dvd
      rcases hp.dvd_mul.mp hp_dvd_768 with h2 | h3
      · have hp_dvd_2 : p ∣ 2 := hp.dvd_of_dvd_pow h2
        have : p ≤ 2 := Nat.le_of_dvd (by decide) hp_dvd_2
        omega
      · have hp3_eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3
        subst hp3_eq
        norm_num at hp2_dvd
  intro ε hε2 M hdet
  refine inVarjuAk_mem_varjuGammaBar_of_odd hpk_odd 72 ⟨M, hdet⟩
    (lemma_A_4_full_ker (p ^ k) hpk_pos ⟨M, hdet⟩ ?_)
  let d := Nat.gcd (p ^ k) (2 ^ 8 * 3)
  have hd_dvd_pk : d ∣ p ^ k := Nat.gcd_dvd_left (p ^ k) (2 ^ 8 * 3)
  let f : ZMod (p ^ k) →+* ZMod d := ZMod.castHom hd_dvd_pk (ZMod d)
  have hε0 : f ε = 0 := by
    dsimp only [f, ε]
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
    exact hgcd_dvd_p.trans (dvd_pow_self p (by omega))
  have hcast_eq : ∀ x : ZMod (p ^ k), (ZMod.cast x : ZMod d) = f x := fun x ↦
    (ZMod.castHom_apply x).symm
  have hinf1 : (sl2Infinitesimal (p ^ k) ε t).map (ziModReduce hd_dvd_pk) = 1 := by
    apply Matrix.ext; intro r c
    fin_cases r <;> fin_cases c <;>
      apply ZiMod.ext <;>
      simp [sl2Infinitesimal, ziModReduce, Matrix.map_apply, hcast_eq, hε0]
  apply Subtype.ext
  change M.map (ziModReduce hd_dvd_pk) = 1
  dsimp only [M]
  rw [Matrix.map_mul, Matrix.map_mul, hinf1, Matrix.mul_one, ← Matrix.map_mul,
    varjuConjUInvMod_mul]
  apply Matrix.ext; intro r c
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.map_apply, map_one, map_zero]

/-- **Unconditional Prime-Power Vanishing of Apollonian Local Densities ($p \ge 3$, $k \ge 2$)**:
for every odd prime $p \ge 3$ (including $p = 3$ and all $p \ge 5$), every $k \ge 2$, every
Descartes quadruple $v_0$ primitive at $p$, every curvature coordinate $i \in \mathrm{Fin}\ 4$,
and every $n \in \mathbb{Z}$,
$$\mathrm{apollonianLocalDensity}(v_0, i, n, p^k) = 0.$$ -/
theorem apollonianLocalDensity_prime_pow_eq_zero {p k : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hk : 2 ≤ k) [Fintype (varjuGammaBar (p ^ k))]
    (v₀ : Fin 4 → ℤ) (hdesc : descartesForm v₀ = 0)
    (hprim : ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j) (i : Fin 4) (n : ℤ) :
    apollonianLocalDensity v₀ i n (p ^ k) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hpk_odd : Odd (p ^ k) := (hp.odd_of_ne_two (by omega)).pow
  have hcop4 : Nat.Coprime 4 (p ^ k) := by
    have h2 : Nat.Coprime 2 (p ^ k) := Nat.coprime_two_left.mpr hpk_odd
    simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2.pow_left 2
  obtain ⟨u4, hu4⟩ := (ZMod.isUnit_iff_coprime 4 (p ^ k)).mpr hcop4
  let inv4 : ZMod (p ^ k) := (u4⁻¹ : (ZMod (p ^ k))ˣ)
  have hinv4 : inv4 * (4 : ZMod (p ^ k)) = 1 := by
    have hu4' : (u4 : ZMod (p ^ k)) = 4 := by simpa using hu4
    dsimp only [inv4]; rw [← hu4']; exact Units.inv_mul u4
  let ε : ZMod (p ^ k) := ((p ^ (k - 1) : ℕ) : ZMod (p ^ k))
  have hε2 : ε ^ 2 = 0 := by
    dsimp only [ε]
    rw [← Nat.cast_pow (p ^ (k - 1)) 2, ZMod.natCast_eq_zero_iff, ← pow_mul]
    exact Nat.pow_dvd_pow p (by omega)
  let liftT : (Fin 6 → ZMod p) → (Fin 6 → ZMod (p ^ k)) := fun t m ↦ ((t m).val : ZMod (p ^ k))
  let φ : (Fin 6 → ZMod p) → varjuGammaBar (p ^ k) := fun t ↦
    let M : Matrix (Fin 2) (Fin 2) (ZiMod (p ^ k)) :=
      varjuConjUInvMod (p ^ k) * sl2Infinitesimal (p ^ k) ε (liftT t) * varjuConjUMod (p ^ k)
    have hdet : M.det = 1 := by
      have hUdet : (varjuConjUInvMod (p ^ k)).det * (varjuConjUMod (p ^ k)).det = 1 := by
        rw [← Matrix.det_mul, varjuConjUInvMod_mul, Matrix.det_one]
      dsimp only [M]
      rw [Matrix.det_mul, Matrix.det_mul, sl2Infinitesimal_det (p ^ k) ε hε2, mul_one, hUdet]
    ⟨⟨M, hdet⟩, sl2Infinitesimal_conj_mem_varjuGammaBar hp hp3 hk (liftT t)⟩
  let F : varjuGammaBar (p ^ k) → ℂ := fun g ↦
    ramanujanSum (p ^ k) (apollonianSpinPhase v₀ i (p ^ k) g - n)
  -- Show ∑ g, F g = 0 by averaging over φ t for t : Fin 6 → ZMod p
  suffices hsum0 : ∑ g : varjuGammaBar (p ^ k), F g = 0 by
    dsimp only [apollonianLocalDensity, localModularDensity]
    rw [hsum0, mul_zero]
  have havg : ((p ^ 6 : ℕ) : ℂ) * (∑ g : varjuGammaBar (p ^ k), F g) =
      ∑ g : varjuGammaBar (p ^ k), ∑ t : Fin 6 → ZMod p, F (φ t * g) := by
    rw [Finset.sum_comm]
    have hcard : (Fintype.card (Fin 6 → ZMod p) : ℂ) = ((p ^ 6 : ℕ) : ℂ) := by
      simp [ZMod.card]
    rw [← hcard, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    symm
    exact Fintype.sum_equiv (Equiv.mulLeft (φ t)) _ _ (fun _ ↦ rfl)
  have hinner : ∀ g : varjuGammaBar (p ^ k), ∑ t : Fin 6 → ZMod p, F (φ t * g) = 0 := by
    intro g
    let vZ : Fin 4 → ZMod (p ^ k) := fun j ↦ (v₀ j : ZMod (p ^ k))
    let wK : Fin 4 → ZMod (p ^ k) :=
      (spinIota0Mod (p ^ k) (varjuConjUMod (p ^ k) * g.val.val * varjuConjUInvMod (p ^ k)) *
        spinConjJInv4Mod (p ^ k)) *ᵥ vZ
    have hred_dvd : p ∣ p ^ k := dvd_pow_self p (by omega)
    let red : ZMod (p ^ k) →+* ZMod p := ZMod.castHom hred_dvd (ZMod p)
    let wP : Fin 4 → ZMod p := fun j ↦ red (wK j)
    -- Verify wP is nonzero and isotropic mod p
    have hvP_ne : (fun j ↦ (v₀ j : ZMod p)) ≠ 0 := by
      obtain ⟨j, hj⟩ := hprim
      intro h0
      exact hj ((ZMod.intCast_zmod_eq_zero_iff_dvd (v₀ j) p).mp (congr_fun h0 j))
    have hvP_iso : descartesFormMod p (fun j ↦ (v₀ j : ZMod p)) = 0 := by
      have h0 : ((descartesForm v₀ : ℤ) : ZMod p) = 0 := by rw [hdesc]; simp
      simpa [descartesForm, descartesFormMod, Fin.sum_univ_four] using h0
    have h4p : (4 : ZMod p) ≠ 0 := by
      intro h4
      have hdvd : p ∣ 2 ^ 2 := by simpa using (ZMod.natCast_eq_zero_iff 4 p).mp h4
      have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hdvd
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
      omega
    have hwP_eq : wP = (spinIota0Mod p (varjuConjUMod p * (sl2ZiReduce hred_dvd g.val).val *
        varjuConjUInvMod p) * spinConjJInv4Mod p) *ᵥ (fun j ↦ (v₀ j : ZMod p)) := by
      have hUred : (varjuConjUMod (p ^ k)).map (ziModReduce hred_dvd) = varjuConjUMod p := by
        apply Matrix.ext; intro r c
        fin_cases r <;> fin_cases c
        · exact map_one (ziModReduce hred_dvd)
        · exact map_one (ziModReduce hred_dvd)
        · exact map_zero (ziModReduce hred_dvd)
        · exact ZiMod.ext (map_zero red) (by change red (-1) = -1; rw [map_neg, map_one])
      have hUInvred :
          (varjuConjUInvMod (p ^ k)).map (ziModReduce hred_dvd) = varjuConjUInvMod p := by
        apply Matrix.ext; intro r c
        fin_cases r <;> fin_cases c
        · exact map_one (ziModReduce hred_dvd)
        · exact ZiMod.ext (map_zero red) (by change red (-1) = -1; rw [map_neg, map_one])
        · exact map_zero (ziModReduce hred_dvd)
        · exact ZiMod.ext (map_zero red) (map_one red)
      have hIotaRed : ∀ A : Matrix (Fin 2) (Fin 2) (ZiMod (p ^ k)),
          (spinIota0Mod (p ^ k) A).map red = spinIota0Mod p (A.map (ziModReduce hred_dvd)) := by
        intro A
        ext r c
        fin_cases r <;> fin_cases c <;>
          simp [spinIota0Mod, ziModReduce, red, Matrix.map_apply, map_add, map_sub, map_mul,
            map_neg, map_ofNat]
      have hJInvRed : (spinConjJInv4Mod (p ^ k)).map red = spinConjJInv4Mod p := by
        ext r c
        fin_cases r <;> fin_cases c <;>
          simp [spinConjJInv4Mod, spinConjJInv4, red, Matrix.map_apply, map_zero, map_one,
            map_neg, map_ofNat]
      ext r
      dsimp only [wP, wK, vZ]
      have h1 : red (((spinIota0Mod (p ^ k) (varjuConjUMod (p ^ k) * g.val.val *
            varjuConjUInvMod (p ^ k)) * spinConjJInv4Mod (p ^ k)) *ᵥ
            (fun j ↦ (v₀ j : ZMod (p ^ k)))) r) =
          (((spinIota0Mod (p ^ k) (varjuConjUMod (p ^ k) * g.val.val *
            varjuConjUInvMod (p ^ k)) * spinConjJInv4Mod (p ^ k)).map red) *ᵥ
            (fun j ↦ red (v₀ j : ZMod (p ^ k)))) r := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      rw [h1, Matrix.map_mul, hIotaRed, hJInvRed, Matrix.map_mul, Matrix.map_mul, hUred, hUInvred]
      congr 2
      ext j; simp [red]
    have hJwP : spinConjJMod p *ᵥ wP =
        (4 : ZMod p) •
          (spinToSOMod p (sl2ZiReduce hred_dvd g.val).val *ᵥ (fun j ↦ (v₀ j : ZMod p))) := by
      rw [hwP_eq]
      dsimp only [spinToSOMod]
      rw [Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ h4p, one_smul]
      simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hwP_ne : wP ≠ 0 := by
      intro h0
      rw [h0, Matrix.mulVec_zero] at hJwP
      have hact0 :
          spinToSOMod p (sl2ZiReduce hred_dvd g.val).val *ᵥ (fun j ↦ (v₀ j : ZMod p)) = 0 :=
        (smul_eq_zero.mp hJwP.symm).resolve_left h4p
      apply hvP_ne
      let gP := sl2ZiReduce hred_dvd g.val
      have hinv : gP⁻¹.val * gP.val = 1 := congr_arg Subtype.val (inv_mul_cancel gP)
      have hback : spinToSOMod p gP⁻¹.val *ᵥ (spinToSOMod p gP.val *ᵥ (fun j ↦ (v₀ j : ZMod p))) =
          (fun j ↦ (v₀ j : ZMod p)) := by
        rw [Matrix.mulVec_mulVec, ← spinToSOMod_mul p hp3, hinv, spinToSOMod_one p hp3,
          Matrix.one_mulVec]
      rw [hact0, Matrix.mulVec_zero] at hback
      exact hback.symm
    have hwP_iso : quadForm0Mod p wP = 0 := by
      have hQ := descartesFormMod_spinConjJMod p wP
      rw [hJwP] at hQ
      have hQsmul : descartesFormMod p ((4 : ZMod p) •
            (spinToSOMod p (sl2ZiReduce hred_dvd g.val).val *ᵥ (fun j ↦ (v₀ j : ZMod p)))) = 0 := by
        have hhom : ∀ (c : ZMod p) (u : Fin 4 → ZMod p),
            descartesFormMod p (c • u) = c ^ 2 * descartesFormMod p u := by
          intro c u; dsimp only [descartesFormMod]; simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [hhom, descartesFormMod_spinToSOMod p hp3, hvP_iso, mul_zero]
      rw [hQsmul] at hQ
      exact (mul_eq_zero.mp hQ.symm).resolve_left h4p
    obtain ⟨m₀, hm₀⟩ := exists_spinDerivJ_ne_zero p hp3 wP hwP_ne hwP_iso i
    -- Compute phase(φ t * g) in ZMod (p^k)
    have hphase_t : ∀ t : Fin 6 → ZMod p,
        ((apollonianSpinPhase v₀ i (p ^ k) (φ t * g) : ℤ) : ZMod (p ^ k)) =
          ((apollonianSpinPhase v₀ i (p ^ k) g : ℤ) : ZMod (p ^ k)) +
            ε * (inv4 * spinDerivJ (p ^ k) (liftT t) wK i) := by
      intro t
      have h4_tg := four_mul_phase_zmod_eq (p ^ k) hpk_odd v₀ i (φ t * g)
      have h4_g := four_mul_phase_zmod_eq (p ^ k) hpk_odd v₀ i g
      have hconj : varjuConjUMod (p ^ k) * (φ t * g).val.val * varjuConjUInvMod (p ^ k) =
          sl2Infinitesimal (p ^ k) ε (liftT t) *
            (varjuConjUMod (p ^ k) * g.val.val * varjuConjUInvMod (p ^ k)) := by
        change varjuConjUMod (p ^ k) *
            ((varjuConjUInvMod (p ^ k) * sl2Infinitesimal (p ^ k) ε (liftT t) *
              varjuConjUMod (p ^ k)) * g.val.val) * varjuConjUInvMod (p ^ k) = _
        calc varjuConjUMod (p ^ k) *
              ((varjuConjUInvMod (p ^ k) * sl2Infinitesimal (p ^ k) ε (liftT t) *
                varjuConjUMod (p ^ k)) * g.val.val) * varjuConjUInvMod (p ^ k)
            = (varjuConjUMod (p ^ k) * varjuConjUInvMod (p ^ k)) *
                sl2Infinitesimal (p ^ k) ε (liftT t) *
                (varjuConjUMod (p ^ k) * g.val.val * varjuConjUInvMod (p ^ k)) := by
              simp [Matrix.mul_assoc]
          _ = sl2Infinitesimal (p ^ k) ε (liftT t) *
                (varjuConjUMod (p ^ k) * g.val.val * varjuConjUInvMod (p ^ k)) := by
              rw [varjuConjUMod_mul_inv, Matrix.one_mul]
      rw [hconj, spinIota0Mod_mul] at h4_tg
      have hstep :
          ((spinConjJMod (p ^ k) * (spinIota0Mod (p ^ k) (sl2Infinitesimal (p ^ k) ε (liftT t)) *
              spinIota0Mod (p ^ k) (varjuConjUMod (p ^ k) * g.val.val * varjuConjUInvMod (p ^ k))) *
            spinConjJInv4Mod (p ^ k)) *ᵥ vZ) i =
          ((spinConjJMod (p ^ k) * spinIota0Mod (p ^ k) (sl2Infinitesimal (p ^ k) ε (liftT t))) *ᵥ
            wK) i := by
        dsimp only [wK, vZ]
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hstep, spinConjJMod_mul_spinIota0Mod_infinitesimal (p ^ k) ε hε2] at h4_tg
      have hJwK : (spinConjJMod (p ^ k) *ᵥ wK) i =
          ((4 * apollonianSpinPhase v₀ i (p ^ k) g : ℤ) : ZMod (p ^ k)) := by
        rw [h4_g]
        dsimp only [wK, vZ]
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hJwK, Int.cast_mul, Int.cast_ofNat]
        at h4_tg
      have hmul4 := congr_arg (inv4 * ·) h4_tg
      simp only [← mul_assoc, hinv4, one_mul, mul_add] at hmul4
      rw [hmul4]
      ring
    -- Factor the sum over t : Fin 6 → ZMod p by isolating coordinate m₀
    let eCoord : (Fin 6 → ZMod p) ≃ ZMod p × ({m : Fin 6 // m ≠ m₀} → ZMod p) :=
      (Equiv.piEquivPiSubtypeProd (fun m : Fin 6 ↦ m = m₀) (fun _ ↦ ZMod p)).trans
        (Equiv.prodCongr (Equiv.funUnique {m : Fin 6 // m = m₀} (ZMod p)) (Equiv.refl _))
    rw [Fintype.sum_equiv eCoord _ (fun p' ↦ F (φ (eCoord.symm p') * g))
        (fun t ↦ by simp), Fintype.sum_prod_type_right]
    refine Finset.sum_eq_zero fun tRest _ ↦ ?_
    -- Show that for fixed tRest, F (φ (eCoord.symm (a, tRest)) * g) shifts linearly in a
    let t0 : Fin 6 → ZMod p := eCoord.symm (0, tRest)
    let cK : ZMod (p ^ k) := inv4 * spinDerivJ (p ^ k) (Pi.single m₀ 1) wK i
    have hcK_ndvd : ¬ (p : ℤ) ∣ (cK.val : ℤ) := by
      intro hdvd
      have hred0 : red cK = 0 := by
        have h1 : ((cK.val : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (cK.val : ℤ) p).mpr hdvd
        simpa [red] using h1
      have hred_inv4 : red inv4 * (4 : ZMod p) = 1 := by
        have := congr_arg red hinv4
        simpa [map_mul, map_ofNat, map_one] using this
      have hred_inv4_ne : red inv4 ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hred_inv4; exact zero_ne_one hred_inv4
      have hred_deriv : red (spinDerivJ (p ^ k) (Pi.single m₀ 1) wK i) =
          spinDerivJ p (Pi.single m₀ 1) wP i := by
        rw [spinDerivJ_castHom hred_dvd]
        congr 1
        ext m
        by_cases hm : m = m₀
        · subst hm; simp [map_one]
        · simp [Pi.single_eq_of_ne hm, map_zero]
      have hcK_red : red cK = red inv4 * spinDerivJ p (Pi.single m₀ 1) wP i := by
        dsimp only [cK]; rw [map_mul, hred_deriv]
      rw [hcK_red] at hred0
      exact hm₀ ((mul_eq_zero.mp hred0).resolve_left hred_inv4_ne)
    -- Rewrite sum over a : ZMod p as sum over b ∈ Finset.range p
    have hsum_range : ∑ a : ZMod p, F (φ (eCoord.symm (a, tRest)) * g) =
        ∑ b ∈ Finset.range p,
          ramanujanSum (p ^ k)
            ((apollonianSpinPhase v₀ i (p ^ k) (φ t0 * g) - n) +
              (b : ℤ) * (cK.val : ℤ) * (p ^ (k - 1) : ℕ)) := by
      refine Finset.sum_bij (fun a _ ↦ a.val) ?_ ?_ ?_ ?_
      · intro a _; exact Finset.mem_range.mpr a.val_lt
      · intro a₁ _ a₂ _ heq; exact ZMod.val_injective p heq
      · intro b hb
        refine ⟨(b : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)⟩
      · intro a _
        dsimp only [F]
        refine ramanujanSum_modEq hpk_pos ?_
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast
        rw [hphase_t (eCoord.symm (a, tRest)), hphase_t t0]
        -- Show spinDerivJ (p^k) (liftT (eCoord.symm (a, tRest))) wK i -
        --   spinDerivJ (p^k) (liftT t0) wK i = a.val * spinDerivJ (p^k) (Pi.single m₀ 1) wK i
        have hlin : ∀ m : Fin 6,
            liftT (eCoord.symm (a, tRest)) m =
              liftT t0 m +
                (a.val : ZMod (p ^ k)) *
                  (Pi.single (M := fun _ : Fin 6 ↦ ZMod (p ^ k)) m₀ 1 m) := by
          intro m
          by_cases hm : m = m₀
          · subst hm
            have h1 : eCoord.symm (a, tRest) m = a := by simp [eCoord]
            have h0 : t0 m = 0 := by simp [t0, eCoord]
            simp [liftT, h1, h0]
          · have h1 : eCoord.symm (a, tRest) m = tRest ⟨m, hm⟩ := by simp [eCoord, hm]
            have h0 : t0 m = tRest ⟨m, hm⟩ := by simp [t0, eCoord, hm]
            simp [liftT, h1, h0, Pi.single_eq_of_ne hm]
        have hderiv_diff :
            spinDerivJ (p ^ k) (liftT (eCoord.symm (a, tRest))) wK i =
              spinDerivJ (p ^ k) (liftT t0) wK i +
                (a.val : ZMod (p ^ k)) * spinDerivJ (p ^ k) (Pi.single m₀ 1) wK i := by
          have hvec : liftT (eCoord.symm (a, tRest)) =
              liftT t0 + (a.val : ZMod (p ^ k)) •
                Pi.single (M := fun _ : Fin 6 ↦ ZMod (p ^ k)) m₀ 1 := by
            ext m; exact hlin m
          rw [hvec, spinDerivJ_add, spinDerivJ_smul]
          rfl
        rw [hderiv_diff]
        have hcK_val : ((cK.val : ℕ) : ZMod (p ^ k)) = cK := ZMod.natCast_zmod_val cK
        rw [hcK_val]
        dsimp only [cK, ε]
        rw [Nat.cast_pow]
        ring
    rw [hsum_range]
    exact ramanujanSum_prime_pow_shift_sum_eq_zero hp hk _ (cK.val : ℤ) hcK_ndvd
  have hzero : ((p ^ 6 : ℕ) : ℂ) * (∑ g : varjuGammaBar (p ^ k), F g) = 0 := by
    rw [havg]
    exact Finset.sum_eq_zero fun g _ ↦ hinner g
  have hp6_ne : ((p ^ 6 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hp.pos 6).ne'
  exact (mul_eq_zero.mp hzero).resolve_left hp6_ne

/-- **Unconditional Non-Squarefree Vanishing of Apollonian Local Densities ($\gcd(q, 6) = 1$)**:
for every $q \ge 1$ coprime to $6$ that is not squarefree, every Descartes quadruple $v_0$
primitive at every prime factor of $q$, every coordinate $i$, and every $n \in \mathbb{Z}$,
$$\mathrm{apollonianLocalDensity}(v_0, i, n, q) = 0.$$ -/
theorem apollonianLocalDensity_eq_zero_of_not_squarefree {q : ℕ} (hq : 1 ≤ q)
    (hcop6 : Nat.Coprime q 6) (hnsq : ¬ Squarefree q)
    (v₀ : Fin 4 → ℤ) (hdesc : descartesForm v₀ = 0)
    (hprim : ∀ p, Nat.Prime p → p ∣ q → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j)
    (i : Fin 4) (n : ℤ) :
    apollonianLocalDensity0 v₀ i n q = 0 := by
  have hq0 : q ≠ 0 := by omega
  rw [Nat.squarefree_iff_prime_squarefree] at hnsq
  push Not at hnsq
  obtain ⟨p, hp, hp2_dvd⟩ := hnsq
  let k : ℕ := q.factorization p
  have hk_ge2 : 2 ≤ k := by
    have hp2' : p ^ 2 ∣ q := by simpa [sq] using hp2_dvd
    exact (hp.pow_dvd_iff_le_factorization hq0).mp hp2'
  have hpk_dvd : p ^ k ∣ q := Nat.ordProj_dvd q p
  let m : ℕ := q / p ^ k
  have hq_eq : q = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
  have hcop_pm : Nat.Coprime (p ^ k) m := by
    refine Nat.Coprime.pow_left k ?_
    refine hp.coprime_iff_not_dvd.mpr fun hp_dvd_m ↦ ?_
    have hpk1_dvd : p ^ (k + 1) ∣ q := by
      rw [hq_eq, pow_succ]
      exact mul_dvd_mul_left (p ^ k) hp_dvd_m
    have hle := (hp.pow_dvd_iff_le_factorization hq0).mp hpk1_dvd
    omega
  have hp_dvd_q : p ∣ q := dvd_trans (dvd_pow_self p (by omega)) hpk_dvd
  have hcop_p6 : Nat.Coprime p 6 := hcop6.coprime_dvd_left hp_dvd_q
  have hp5 : 5 ≤ p := by
    have hp2 : p ≠ 2 := fun h ↦ by subst h; norm_num at hcop_p6
    have hp3 : p ≠ 3 := fun h ↦ by subst h; norm_num at hcop_p6
    have hp_ge2 := hp.two_le
    have hp4 : p ≠ 4 := fun h ↦ by subst h; exact absurd hp (by decide)
    omega
  have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hm_pos : 1 ≤ m := by
    have hm_ne : m ≠ 0 := fun hm0 ↦ by rw [hm0, mul_zero] at hq_eq; exact hq0 hq_eq
    exact Nat.pos_of_ne_zero hm_ne
  have hcop_pk6 : Nat.Coprime (p ^ k) 6 := hcop_p6.pow_left k
  have hcop_m6 : Nat.Coprime m 6 := hcop6.coprime_dvd_left (by rw [hq_eq]; exact dvd_mul_left m _)
  have : NeZero (p ^ k) := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  have : NeZero (p ^ k * m) := ⟨by rw [← hq_eq]; exact hq0⟩
  have : Finite (varjuGammaBar (p ^ k)) := finite_varjuGammaBar_of_neZero (p ^ k)
  have : Finite (varjuGammaBar m) := finite_varjuGammaBar_of_neZero m
  have : Finite (varjuGammaBar (p ^ k * m)) := finite_varjuGammaBar_of_neZero (p ^ k * m)
  let : Fintype (varjuGammaBar (p ^ k)) := Fintype.ofFinite _
  let : Fintype (varjuGammaBar m) := Fintype.ofFinite _
  let : Fintype (varjuGammaBar (p ^ k * m)) := Fintype.ofFinite _
  have hmul : apollonianLocalDensity v₀ i n (p ^ k * m) =
      apollonianLocalDensity v₀ i n (p ^ k) * apollonianLocalDensity v₀ i n m :=
    apollonianLocalDensity_mul_coprime_six v₀ i n hpk_pos hm_pos hcop_pm hcop_pk6 hcop_m6
  have hzero : apollonianLocalDensity v₀ i n (p ^ k) = 0 :=
    apollonianLocalDensity_prime_pow_eq_zero hp (by omega) hk_ge2 v₀ hdesc
      (hprim p hp hp_dvd_q) i n
  rw [hq_eq, apollonianLocalDensity0_eq v₀ i n (by rw [← hq_eq]; exact hq0), hmul, hzero, zero_mul]

end Papers.arxiv_1205_4416
