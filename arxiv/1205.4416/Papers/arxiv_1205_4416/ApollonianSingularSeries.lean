/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ApollonianSpectralEquidist
public import Papers.arxiv_1205_4416.SingularSeries
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Prime-Modulus Local Densities & Euler Product for Apollonian Gaskets

Computes the exact prime-modulus local densities (`p ≥ 5`) of the Apollonian spin orbit
`apollonianSpinPhase` via strong approximation (`varjuGammaBar_eq_top_of_prime_ge_five`),
transitivity of the modular spin representation `spinToSOMod p` on the nonzero Descartes
isotropic cone `descartesConeMod p`, and exact finite-field counting of hyperplane slices of
`descartesConeMod p`.

Main unconditional results:
- `spinIota0Mod_transitive_e0` & `spinToSOMod_transitive_descartesCone`:
  $\mathrm{SL}_2(\mathbb{Z}[i]/p\mathbb{Z}[i])$ acts transitively on the nonzero Descartes
  isotropic cone over $\mathbb{F}_p$ for every odd prime $p$.
- `descartesConeMod_slice_card_zero`, `descartesConeMod_slice_card_ne_zero`,
  `descartesConeMod_card`: exact cardinalities of `descartesConeMod p` and its curvature slices
  $\{v \in C_{\mathrm{Desc}}(p) : v_i = n\}$ (both $p \equiv 1$ and $p \equiv 3 \pmod 4$).
- `apollonian_localFactor_ge_dvd` & `apollonian_localFactor_ge_not_dvd`: for every prime
  $p \ge 5$, every primitive Descartes quadruple $v_0$, and every $n \in \mathbb{Z}$,
  the local Euler factor $1 + \mathrm{Re}(\text{apollonianLocalDensity}(v_0, i, n, p))$ is at
  least $1 - 1/p$ when $p \mid n$ and at least $1 - 1/p^2$ when $p \nmid n$.
- `apollonian_euler_product_rpow_lower`: unconditional $c_2 n^{-\varepsilon}$ lower bound on the
  Apollonian Euler product over all primes $p \ge 5$, via `singularSeries_euler_rpow_lower`.
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix Finset

/-! ### 1. Modular Spin Representation on $(\mathbb{Z}/p\mathbb{Z})^4$ -/

/-- Covariant spin map on $M_2(\mathbb{Z}[i]/p\mathbb{Z}[i])$ into $M_4(\mathbb{Z}/p\mathbb{Z})$. -/
@[expose] def spinIota0Mod (p : ℕ) (g : Matrix (Fin 2) (Fin 2) (ZiMod p)) :
    Matrix (Fin 4) (Fin 4) (ZMod p) :=
  let a := (g 0 0).re; let al := (g 0 0).im
  let b := (g 0 1).re; let be := (g 0 1).im
  let c := (g 1 0).re; let ga := (g 1 0).im
  let d := (g 1 1).re; let de := (g 1 1).im
  !![a * a + al * al, a * b + al * be, a * be - b * al, -(b * b + be * be);
     2 * (a * c + al * ga), b * c + a * d + be * ga + al * de,
       -d * al + c * be - b * ga + a * de, -2 * (b * d + be * de);
     2 * (c * al - a * ga), d * al + c * be - b * ga - a * de,
       -b * c + a * d - be * ga + al * de, 2 * (b * de - d * be);
     -(c * c + ga * ga), -(c * d + ga * de), d * ga - c * de, d * d + de * de]

theorem spinIota0Mod_one (p : ℕ) :
    spinIota0Mod p (1 : Matrix (Fin 2) (Fin 2) (ZiMod p)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinIota0Mod, ZiMod.one_re, ZiMod.one_im, ZiMod.zero_re, ZiMod.zero_im]

theorem spinIota0Mod_mul (p : ℕ) (g₁ g₂ : Matrix (Fin 2) (Fin 2) (ZiMod p)) :
    spinIota0Mod p (g₁ * g₂) = spinIota0Mod p g₁ * spinIota0Mod p g₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinIota0Mod, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four,
      ZiMod.add_re, ZiMod.add_im, ZiMod.mul_re, ZiMod.mul_im] <;>
    ring

/-- The standard $(3,1)$-signature quadratic form $Q_0(w) = w_1^2 + w_2^2 + 4 w_0 w_3$
preserved by `spinIota0Mod p`. -/
@[expose] def quadForm0Mod (p : ℕ) (w : Fin 4 → ZMod p) : ZMod p :=
  w 1 ^ 2 + w 2 ^ 2 + 4 * w 0 * w 3

/-- The Descartes quadratic form $2 \sum v_j^2 - (\sum v_j)^2$ over $\mathbb{Z}/p\mathbb{Z}$. -/
@[expose] def descartesFormMod (p : ℕ) (v : Fin 4 → ZMod p) : ZMod p :=
  2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) - (v 0 + v 1 + v 2 + v 3) ^ 2

theorem quadForm0Mod_spinIota0Mod (p : ℕ) (h : SpecialLinearGroup (Fin 2) (ZiMod p))
    (w : Fin 4 → ZMod p) :
    quadForm0Mod p (spinIota0Mod p h.val *ᵥ w) = quadForm0Mod p w := by
  have hdet : h.val 0 0 * h.val 1 1 - h.val 0 1 * h.val 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact h.property
  have hre : (h.val 0 0).re * (h.val 1 1).re - (h.val 0 0).im * (h.val 1 1).im -
      ((h.val 0 1).re * (h.val 1 0).re - (h.val 0 1).im * (h.val 1 0).im) = 1 := by
    have := congr_arg ZiMod.re hdet
    simpa [ZiMod.sub_re, ZiMod.mul_re, ZiMod.one_re] using this
  have him : (h.val 0 0).re * (h.val 1 1).im + (h.val 0 0).im * (h.val 1 1).re -
      ((h.val 0 1).re * (h.val 1 0).im + (h.val 0 1).im * (h.val 1 0).re) = 0 := by
    have := congr_arg ZiMod.im hdet
    simpa [ZiMod.sub_im, ZiMod.mul_im, ZiMod.one_im] using this
  have hsq : ((h.val 0 0).re * (h.val 1 1).re - (h.val 0 0).im * (h.val 1 1).im -
      ((h.val 0 1).re * (h.val 1 0).re - (h.val 0 1).im * (h.val 1 0).im)) ^ 2 +
      ((h.val 0 0).re * (h.val 1 1).im + (h.val 0 0).im * (h.val 1 1).re -
      ((h.val 0 1).re * (h.val 1 0).im + (h.val 0 1).im * (h.val 1 0).re)) ^ 2 = 1 := by
    rw [hre, him]; ring
  dsimp only [quadForm0Mod, spinIota0Mod]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (w 1 ^ 2 + w 2 ^ 2 + 4 * w 0 * w 3) * hsq

/-- Modular conjugation matrix `U` over `ZiMod p`. -/
@[expose] def varjuConjUMod (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZiMod p) :=
  !![1, 1; 0, ⟨0, -1⟩]

/-- Inverse modular conjugation matrix `U⁻¹` over `ZiMod p`. -/
@[expose] def varjuConjUInvMod (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZiMod p) :=
  !![1, ⟨0, -1⟩; 0, ⟨0, 1⟩]

/-- Modular change-of-basis matrix `J` over `ZMod p`. -/
@[expose] def spinConjJMod (p : ℕ) : Matrix (Fin 4) (Fin 4) (ZMod p) :=
  spinConjJ.map (Int.castRingHom (ZMod p))

/-- Modular rescaled inverse change-of-basis matrix `4 J⁻¹` over `ZMod p`. -/
@[expose] def spinConjJInv4Mod (p : ℕ) : Matrix (Fin 4) (Fin 4) (ZMod p) :=
  spinConjJInv4.map (Int.castRingHom (ZMod p))

theorem varjuConjUMod_mul_inv (p : ℕ) : varjuConjUMod p * varjuConjUInvMod p = 1 := by
  ext i j
  · fin_cases i <;> fin_cases j <;>
      simp [varjuConjUMod, varjuConjUInvMod, Matrix.mul_apply, Fin.sum_univ_two,
        ZiMod.add_re, ZiMod.mul_re, ZiMod.one_re, ZiMod.zero_re]
  · fin_cases i <;> fin_cases j <;>
      simp [varjuConjUMod, varjuConjUInvMod, Matrix.mul_apply, Fin.sum_univ_two,
        ZiMod.add_im, ZiMod.mul_im, ZiMod.one_im, ZiMod.zero_im]

theorem varjuConjUInvMod_mul (p : ℕ) : varjuConjUInvMod p * varjuConjUMod p = 1 := by
  ext i j
  · fin_cases i <;> fin_cases j <;>
      simp [varjuConjUMod, varjuConjUInvMod, Matrix.mul_apply, Fin.sum_univ_two,
        ZiMod.add_re, ZiMod.mul_re, ZiMod.one_re, ZiMod.zero_re]
  · fin_cases i <;> fin_cases j <;>
      simp [varjuConjUMod, varjuConjUInvMod, Matrix.mul_apply, Fin.sum_univ_two,
        ZiMod.add_im, ZiMod.mul_im, ZiMod.one_im, ZiMod.zero_im]

theorem spinConjJMod_mul_inv4 (p : ℕ) :
    spinConjJMod p * spinConjJInv4Mod p = (4 : ZMod p) • (1 : Matrix (Fin 4) (Fin 4) (ZMod p)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinConjJMod, spinConjJInv4Mod, spinConjJ, spinConjJInv4, Matrix.mul_apply,
      Fin.sum_univ_four] <;> ring

theorem spinConjJInv4Mod_mul (p : ℕ) :
    spinConjJInv4Mod p * spinConjJMod p = (4 : ZMod p) • (1 : Matrix (Fin 4) (Fin 4) (ZMod p)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinConjJMod, spinConjJInv4Mod, spinConjJ, spinConjJInv4, Matrix.mul_apply,
      Fin.sum_univ_four] <;> ring

theorem descartesFormMod_spinConjJMod (p : ℕ) (w : Fin 4 → ZMod p) :
    descartesFormMod p (spinConjJMod p *ᵥ w) = 4 * quadForm0Mod p w := by
  simp only [descartesFormMod, quadForm0Mod, spinConjJMod, spinConjJ, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  simp only [eq_intCast, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat]
  ring

/-- The modular spin homomorphism `SL₂(ZiMod p) → SO_Q(ZMod p)` for odd primes `p`. -/
@[expose] def spinToSOMod (p : ℕ) (g : Matrix (Fin 2) (Fin 2) (ZiMod p)) :
    Matrix (Fin 4) (Fin 4) (ZMod p) :=
  (4 : ZMod p)⁻¹ •
    (spinConjJMod p * spinIota0Mod p (varjuConjUMod p * g * varjuConjUInvMod p) *
      spinConjJInv4Mod p)

private lemma four_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) : (4 : ZMod p) ≠ 0 := by
  intro h4
  have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp h4
  have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  have hp_prime : p.Prime := Fact.out
  have : p = 3 ∨ p = 4 := by omega
  rcases this with rfl | rfl
  · norm_num at hdvd
  · exact absurd hp_prime (by decide)

theorem spinToSOMod_one (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    spinToSOMod p (1 : Matrix (Fin 2) (Fin 2) (ZiMod p)) = 1 := by
  have h4 : (4 : ZMod p) ≠ 0 := four_ne_zero_zmod hp
  dsimp only [spinToSOMod]
  rw [Matrix.mul_one, varjuConjUMod_mul_inv, spinIota0Mod_one, Matrix.mul_one,
    spinConjJMod_mul_inv4, smul_smul, inv_mul_cancel₀ h4, one_smul]

theorem spinToSOMod_mul (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (g₁ g₂ : Matrix (Fin 2) (Fin 2) (ZiMod p)) :
    spinToSOMod p (g₁ * g₂) = spinToSOMod p g₁ * spinToSOMod p g₂ := by
  have h4 : (4 : ZMod p) ≠ 0 := four_ne_zero_zmod hp
  have hconj : varjuConjUMod p * (g₁ * g₂) * varjuConjUInvMod p =
      (varjuConjUMod p * g₁ * varjuConjUInvMod p) *
        (varjuConjUMod p * g₂ * varjuConjUInvMod p) := by
    calc varjuConjUMod p * (g₁ * g₂) * varjuConjUInvMod p
        = varjuConjUMod p * g₁ * (1 * (g₂ * varjuConjUInvMod p)) := by simp [Matrix.mul_assoc]
      _ = varjuConjUMod p * g₁ *
            ((varjuConjUInvMod p * varjuConjUMod p) * (g₂ * varjuConjUInvMod p)) := by
          rw [varjuConjUInvMod_mul]
      _ = (varjuConjUMod p * g₁ * varjuConjUInvMod p) *
            (varjuConjUMod p * g₂ * varjuConjUInvMod p) := by
          simp [Matrix.mul_assoc]
  dsimp only [spinToSOMod]
  rw [hconj, spinIota0Mod_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hmid : (spinConjJMod p * spinIota0Mod p (varjuConjUMod p * g₁ * varjuConjUInvMod p) *
        spinConjJInv4Mod p) *
      (spinConjJMod p * spinIota0Mod p (varjuConjUMod p * g₂ * varjuConjUInvMod p) *
        spinConjJInv4Mod p) =
      (4 : ZMod p) • (spinConjJMod p *
        (spinIota0Mod p (varjuConjUMod p * g₁ * varjuConjUInvMod p) *
          spinIota0Mod p (varjuConjUMod p * g₂ * varjuConjUInvMod p)) *
        spinConjJInv4Mod p) := by
    calc (spinConjJMod p * spinIota0Mod p (varjuConjUMod p * g₁ * varjuConjUInvMod p) *
            spinConjJInv4Mod p) *
          (spinConjJMod p * spinIota0Mod p (varjuConjUMod p * g₂ * varjuConjUInvMod p) *
            spinConjJInv4Mod p)
        = spinConjJMod p * spinIota0Mod p (varjuConjUMod p * g₁ * varjuConjUInvMod p) *
            (spinConjJInv4Mod p * spinConjJMod p) *
            spinIota0Mod p (varjuConjUMod p * g₂ * varjuConjUInvMod p) *
            spinConjJInv4Mod p := by simp [Matrix.mul_assoc]
      _ = spinConjJMod p * spinIota0Mod p (varjuConjUMod p * g₁ * varjuConjUInvMod p) *
            ((4 : ZMod p) • (1 : Matrix (Fin 4) (Fin 4) (ZMod p))) *
            spinIota0Mod p (varjuConjUMod p * g₂ * varjuConjUInvMod p) *
            spinConjJInv4Mod p := by rw [spinConjJInv4Mod_mul]
      _ = (4 : ZMod p) • (spinConjJMod p *
            (spinIota0Mod p (varjuConjUMod p * g₁ * varjuConjUInvMod p) *
              spinIota0Mod p (varjuConjUMod p * g₂ * varjuConjUInvMod p)) *
            spinConjJInv4Mod p) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [hmid, smul_smul, show (4 : ZMod p)⁻¹ * (4 : ZMod p)⁻¹ * 4 = (4 : ZMod p)⁻¹ by
    rw [mul_assoc, inv_mul_cancel₀ h4, mul_one]]

private lemma spinIota0Mod_gaussianToZiMod (p : ℕ) (g : Matrix (Fin 2) (Fin 2) GaussianInt) :
    spinIota0Mod p (g.map (gaussianToZiMod p)) =
      (spinIota0Int g).map (Int.castRingHom (ZMod p)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinIota0Mod, spinIota0Int, gaussianToZiMod, Matrix.map_apply]

theorem spinToSOMod_eq_apollonianSpinToSO_cast (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (g : apollonianSpinGroup) :
    spinToSOMod p (apollonianSpinMod p g).val.val =
      (apollonianSpinToSO g).map (Int.castRingHom (ZMod p)) := by
  have h4 : (4 : ZMod p) ≠ 0 := four_ne_zero_zmod hp
  have h4eq : (4 : ℤ) • apollonianSpinToSO g = spinIota4Int g.val.val :=
    four_smul_apollonianSpinToSO g
  have hU : varjuConjU.map (gaussianToZiMod p) = varjuConjUMod p := by
    ext i j
    · fin_cases i <;> fin_cases j <;>
        simp [varjuConjU, varjuConjUMod, gaussianToZiMod, ZiMod.one_re, ZiMod.zero_re]
    · fin_cases i <;> fin_cases j <;>
        simp [varjuConjU, varjuConjUMod, gaussianToZiMod, ZiMod.one_im, ZiMod.zero_im]
  have hUInv : varjuConjUInv.map (gaussianToZiMod p) = varjuConjUInvMod p := by
    ext i j
    · fin_cases i <;> fin_cases j <;>
        simp [varjuConjUInv, varjuConjUInvMod, gaussianToZiMod, ZiMod.one_re, ZiMod.zero_re]
    · fin_cases i <;> fin_cases j <;>
        simp [varjuConjUInv, varjuConjUInvMod, gaussianToZiMod, ZiMod.one_im, ZiMod.zero_im]
  have hmod_eq : (apollonianSpinMod p g).val.val = g.val.val.map (gaussianToZiMod p) := rfl
  have h4cast : (4 : ZMod p) • ((apollonianSpinToSO g).map (Int.castRingHom (ZMod p))) =
      spinConjJMod p * spinIota0Mod p (varjuConjUMod p * (apollonianSpinMod p g).val.val *
        varjuConjUInvMod p) * spinConjJInv4Mod p := by
    rw [hmod_eq, ← hU, ← hUInv, ← Matrix.map_mul, ← Matrix.map_mul,
      spinIota0Mod_gaussianToZiMod]
    ext i j
    have hij := congr_arg (Int.castRingHom (ZMod p)) (congr_fun (congr_fun h4eq i) j)
    simpa [spinIota4Int, spinConjJMod, spinConjJInv4Mod, Matrix.map_mul, Matrix.mul_apply,
      Fin.sum_univ_four] using hij
  dsimp only [spinToSOMod]
  rw [← h4cast, smul_smul, inv_mul_cancel₀ h4, one_smul]

theorem apollonianSpinPhase_dvd_iff (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (v₀ : Fin 4 → ℤ) (i : Fin 4) (n : ℤ) (γ₀ : varjuGammaBar p) :
    (p : ℤ) ∣ (apollonianSpinPhase v₀ i p γ₀ - n) ↔
      (spinToSOMod p γ₀.val.val *ᵥ (fun j ↦ (v₀ j : ZMod p))) i = (n : ZMod p) := by
  let g := (apollonianSpinMod_surjective p γ₀).choose
  have hg : apollonianSpinMod p g = γ₀ := (apollonianSpinMod_surjective p γ₀).choose_spec
  have hcast : ((apollonianSpinPhase v₀ i p γ₀ : ℤ) : ZMod p) =
      (spinToSOMod p γ₀.val.val *ᵥ (fun j ↦ (v₀ j : ZMod p))) i := by
    dsimp only [apollonianSpinPhase]
    have hM := spinToSOMod_eq_apollonianSpinToSO_cast p hp g
    rw [hg] at hM
    rw [hM]
    simp [g, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, hcast]

/-! ### 2. Transitivity of $\mathrm{SL}_2(\mathbb{Z}[i]/p\mathbb{Z}[i])$ on the Isotropic Cone -/

/-- Every element of $\mathbb{Z}/p\mathbb{Z}$ ($p$ odd prime) is a sum of two squares. -/
private lemma exists_sq_add_sq_zmod (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    ∃ x y : ZMod p, x ^ 2 + y ^ 2 = a := by
  obtain ⟨x, y, hxy⟩ := ZMod.sq_add_sq p a
  exact ⟨x, y, hxy⟩

/-- `spinIota0Mod p` acts transitively from `![1, 0, 0, 0]` onto the entire nonzero
isotropic cone $\{w \in \mathbb{F}_p^4 \setminus \{0\} : Q_0(w) = 0\}$. -/
theorem spinIota0Mod_transitive_e0 (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (w : Fin 4 → ZMod p) (hw_ne : w ≠ 0) (hw_iso : quadForm0Mod p w = 0) :
    ∃ h : SpecialLinearGroup (Fin 2) (ZiMod p),
      spinIota0Mod p h.val *ᵥ ![1, 0, 0, 0] = w := by
  have hp_prime : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h4 : (4 : ZMod p) ≠ 0 := four_ne_zero_zmod hp
  by_cases hw0 : w 0 ≠ 0
  · obtain ⟨a, al, ha⟩ := exists_sq_add_sq_zmod p (w 0)
    let c : ZMod p := (w 1 * a + w 2 * al) / (2 * w 0)
    let ga : ZMod p := (w 1 * al - w 2 * a) / (2 * w 0)
    let z₁ : ZiMod p := ⟨a, al⟩
    let z₂ : ZiMod p := ⟨c, ga⟩
    let d : ZiMod p := ⟨a / w 0, -al / w 0⟩
    have hdet : (!![z₁, (0 : ZiMod p); z₂, d]).det = 1 := by
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, sub_zero]
      apply ZiMod.ext
      · simp only [z₁, d, ZiMod.mul_re, ZiMod.one_re]
        field_simp [hw0]
        linear_combination ha
      · simp only [z₁, d, ZiMod.mul_im, ZiMod.one_im]
        field_simp [hw0]
        ring
    refine ⟨⟨!![z₁, 0; z₂, d], hdet⟩, ?_⟩
    ext k
    fin_cases k
    · simp [spinIota0Mod, Matrix.mulVec, dotProduct, Fin.sum_univ_four, z₁]
      linear_combination ha
    · simp [spinIota0Mod, Matrix.mulVec, dotProduct, Fin.sum_univ_four, z₁, z₂, c, ga]
      field_simp [h2, hw0]
      linear_combination w 1 * ha
    · simp [spinIota0Mod, Matrix.mulVec, dotProduct, Fin.sum_univ_four, z₁, z₂, c, ga]
      field_simp [h2, hw0]
      linear_combination w 2 * ha
    · simp [spinIota0Mod, Matrix.mulVec, dotProduct, Fin.sum_univ_four, z₂, c, ga]
      dsimp only [quadForm0Mod] at hw_iso
      field_simp [h2, hw0]
      linear_combination -(w 1 ^ 2 + w 2 ^ 2) * ha - w 0 * hw_iso
  · push Not at hw0
    by_cases hw3 : w 3 ≠ 0
    · obtain ⟨c, ga, hc⟩ := exists_sq_add_sq_zmod p (-w 3)
      let a : ZMod p := (w 1 * c - w 2 * ga) / (-2 * w 3)
      let al : ZMod p := (w 1 * ga + w 2 * c) / (-2 * w 3)
      let z₁ : ZiMod p := ⟨a, al⟩
      let z₂ : ZiMod p := ⟨c, ga⟩
      let b : ZiMod p := ⟨c / w 3, -ga / w 3⟩
      have hdet : (!![z₁, b; z₂, (0 : ZiMod p)]).det = 1 := by
        simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_zero, zero_sub]
        apply ZiMod.ext
        · simp only [b, z₂, ZiMod.neg_re, ZiMod.mul_re, ZiMod.one_re]
          field_simp [hw3]
          linear_combination -hc
        · simp only [b, z₂, ZiMod.neg_im, ZiMod.mul_im, ZiMod.one_im]
          field_simp [hw3]
          ring
      refine ⟨⟨!![z₁, b; z₂, 0], hdet⟩, ?_⟩
      ext k
      fin_cases k
      · dsimp only [quadForm0Mod] at hw_iso
        rw [hw0] at hw_iso
        simp [spinIota0Mod, Matrix.mulVec, dotProduct, Fin.sum_univ_four, z₁, a, al, hw0]
        field_simp [h2, hw3]
        linear_combination (w 1 ^ 2 + w 2 ^ 2) * hc - w 3 * hw_iso
      · simp [spinIota0Mod, Matrix.mulVec, dotProduct, Fin.sum_univ_four, z₁, z₂, a, al]
        field_simp [h2, hw3]
        linear_combination -w 1 * hc
      · simp [spinIota0Mod, Matrix.mulVec, dotProduct, Fin.sum_univ_four, z₁, z₂, a, al]
        field_simp [h2, hw3]
        linear_combination -w 2 * hc
      · simp [spinIota0Mod, Matrix.mulVec, dotProduct, Fin.sum_univ_four, z₂]
        linear_combination -hc
    · push Not at hw3
      have hw12 : w 1 ^ 2 + w 2 ^ 2 = 0 := by
        dsimp only [quadForm0Mod] at hw_iso
        rw [hw0, hw3] at hw_iso
        simpa using hw_iso
      have hw1 : w 1 ≠ 0 := by
        intro h1
        have h2sq : w 2 ^ 2 = 0 := by rw [h1] at hw12; simpa using hw12
        have h2z : w 2 = 0 := sq_eq_zero_iff.mp h2sq
        apply hw_ne
        ext k
        fin_cases k <;> simp [hw0, h1, h2z, hw3]
      let r : ZMod p := w 2 / w 1
      have hr2 : r ^ 2 = -1 := by
        dsimp only [r]
        field_simp [hw1]
        linear_combination hw12
      let c : ZMod p := w 1 / 4
      have hc_ne : c ≠ 0 := div_ne_zero hw1 h4
      let z₁ : ZiMod p := ⟨1, r⟩
      let z₂ : ZiMod p := ⟨c, -r * c⟩
      let b : ZiMod p := ⟨-(2 * c)⁻¹, 0⟩
      let d : ZiMod p := ⟨(2 : ZMod p)⁻¹, 0⟩
      have hdet : (!![z₁, b; z₂, d]).det = 1 := by
        simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        apply ZiMod.ext
        · simp only [z₁, z₂, b, d, ZiMod.sub_re, ZiMod.mul_re, ZiMod.one_re]
          field_simp [h2, hc_ne]
          ring
        · simp only [z₁, z₂, b, d, ZiMod.sub_im, ZiMod.mul_im, ZiMod.one_im]
          field_simp [h2, hc_ne]
          ring
      refine ⟨⟨!![z₁, b; z₂, d], hdet⟩, ?_⟩
      ext k
      fin_cases k
      · simp [spinIota0Mod, Matrix.mulVec, dotProduct, Fin.sum_univ_four, z₁, hw0]
        linear_combination hr2
      · have h4eq : (4 : ZMod p) * (w 1 / 4) = w 1 := mul_div_cancel₀ _ h4
        simp [spinIota0Mod, Matrix.mulVec, dotProduct, Fin.sum_univ_four, z₁, z₂, c]
        linear_combination -2 * (w 1 / 4) * hr2 + h4eq
      · simp [spinIota0Mod, Matrix.mulVec, dotProduct, Fin.sum_univ_four, z₁, z₂, c, r]
        field_simp [hw1, h4]
        ring
      · simp [spinIota0Mod, Matrix.mulVec, dotProduct, Fin.sum_univ_four, z₂, hw3]
        linear_combination -(c ^ 2) * hr2

/-- `spinToSOMod p` preserves the Descartes quadratic form on $\mathrm{SL}_2(\mathrm{ZiMod}\ p)$. -/
theorem descartesFormMod_spinToSOMod (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (g : SpecialLinearGroup (Fin 2) (ZiMod p)) (v : Fin 4 → ZMod p) :
    descartesFormMod p (spinToSOMod p g.val *ᵥ v) = descartesFormMod p v := by
  have h4 : (4 : ZMod p) ≠ 0 := four_ne_zero_zmod hp
  have hdet_conj : (varjuConjUMod p * g.val * varjuConjUInvMod p).det = 1 := by
    have hUdet : (varjuConjUMod p).det * (varjuConjUInvMod p).det = 1 := by
      rw [← Matrix.det_mul, varjuConjUMod_mul_inv, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul, g.property, mul_one, hUdet]
  let h : SpecialLinearGroup (Fin 2) (ZiMod p) := ⟨_, hdet_conj⟩
  let w : Fin 4 → ZMod p := (4 : ZMod p)⁻¹ • (spinConjJInv4Mod p *ᵥ v)
  have hJw : spinConjJMod p *ᵥ w = v := by
    dsimp only [w]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, spinConjJMod_mul_inv4, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ h4, one_smul]
  have hact : spinToSOMod p g.val *ᵥ v = spinConjJMod p *ᵥ (spinIota0Mod p h.val *ᵥ w) := by
    dsimp only [spinToSOMod, h, w]
    simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hact, descartesFormMod_spinConjJMod, quadForm0Mod_spinIota0Mod,
    ← descartesFormMod_spinConjJMod, hJw]

/-- `spinToSOMod p` acts transitively on the nonzero Descartes isotropic cone over `ZMod p`. -/
theorem spinToSOMod_transitive_descartesCone (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (v₁ v₂ : Fin 4 → ZMod p)
    (hv₁_ne : v₁ ≠ 0) (hv₁_iso : descartesFormMod p v₁ = 0)
    (hv₂_ne : v₂ ≠ 0) (hv₂_iso : descartesFormMod p v₂ = 0) :
    ∃ g : SpecialLinearGroup (Fin 2) (ZiMod p), spinToSOMod p g.val *ᵥ v₁ = v₂ := by
  have h4 : (4 : ZMod p) ≠ 0 := four_ne_zero_zmod hp
  let w₁ : Fin 4 → ZMod p := (4 : ZMod p)⁻¹ • (spinConjJInv4Mod p *ᵥ v₁)
  let w₂ : Fin 4 → ZMod p := (4 : ZMod p)⁻¹ • (spinConjJInv4Mod p *ᵥ v₂)
  have hJw₁ : spinConjJMod p *ᵥ w₁ = v₁ := by
    dsimp only [w₁]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, spinConjJMod_mul_inv4, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ h4, one_smul]
  have hJw₂ : spinConjJMod p *ᵥ w₂ = v₂ := by
    dsimp only [w₂]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, spinConjJMod_mul_inv4, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ h4, one_smul]
  have hw₁_ne : w₁ ≠ 0 := fun h0 ↦ hv₁_ne (by rw [← hJw₁, h0, Matrix.mulVec_zero])
  have hw₂_ne : w₂ ≠ 0 := fun h0 ↦ hv₂_ne (by rw [← hJw₂, h0, Matrix.mulVec_zero])
  have hw₁_iso : quadForm0Mod p w₁ = 0 := by
    have := descartesFormMod_spinConjJMod p w₁
    rw [hJw₁, hv₁_iso] at this
    exact (mul_eq_zero.mp this.symm).resolve_left h4
  have hw₂_iso : quadForm0Mod p w₂ = 0 := by
    have := descartesFormMod_spinConjJMod p w₂
    rw [hJw₂, hv₂_iso] at this
    exact (mul_eq_zero.mp this.symm).resolve_left h4
  obtain ⟨h₁, hh₁⟩ := spinIota0Mod_transitive_e0 p hp w₁ hw₁_ne hw₁_iso
  obtain ⟨h₂, hh₂⟩ := spinIota0Mod_transitive_e0 p hp w₂ hw₂_ne hw₂_iso
  let h : SpecialLinearGroup (Fin 2) (ZiMod p) := h₂ * h₁⁻¹
  have hdet_g : (varjuConjUInvMod p * h.val * varjuConjUMod p).det = 1 := by
    have hUdet : (varjuConjUInvMod p).det * (varjuConjUMod p).det = 1 := by
      rw [← Matrix.det_mul, varjuConjUInvMod_mul, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul, h.property, mul_one, hUdet]
  refine ⟨⟨_, hdet_g⟩, ?_⟩
  have hconj : varjuConjUMod p * (varjuConjUInvMod p * h.val * varjuConjUMod p) *
      varjuConjUInvMod p = h.val := by
    calc varjuConjUMod p * (varjuConjUInvMod p * h.val * varjuConjUMod p) * varjuConjUInvMod p
        = (varjuConjUMod p * varjuConjUInvMod p) * h.val *
            (varjuConjUMod p * varjuConjUInvMod p) := by simp [Matrix.mul_assoc]
      _ = h.val := by rw [varjuConjUMod_mul_inv, Matrix.one_mul, Matrix.mul_one]
  dsimp only [spinToSOMod]
  rw [hconj]
  calc ((4 : ZMod p)⁻¹ • (spinConjJMod p * spinIota0Mod p h.val * spinConjJInv4Mod p)) *ᵥ v₁
      = spinConjJMod p *ᵥ (spinIota0Mod p h.val *ᵥ w₁) := by
        dsimp only [w₁]
        simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = spinConjJMod p *ᵥ (spinIota0Mod p h₂.val *ᵥ (spinIota0Mod p h₁⁻¹.val *ᵥ w₁)) := by
        have hmul : h.val = h₂.val * h₁⁻¹.val := rfl
        rw [hmul, spinIota0Mod_mul, ← Matrix.mulVec_mulVec]
    _ = spinConjJMod p *ᵥ (spinIota0Mod p h₂.val *ᵥ ![1, 0, 0, 0]) := by
        have hinv : h₁⁻¹.val * h₁.val = 1 := congr_arg Subtype.val (inv_mul_cancel h₁)
        congr 1
        congr 1
        rw [← hh₁, Matrix.mulVec_mulVec, ← spinIota0Mod_mul, hinv, spinIota0Mod_one,
          Matrix.one_mulVec]
    _ = spinConjJMod p *ᵥ w₂ := by rw [hh₂]
    _ = v₂ := hJw₂

/-- **Orbit-Stabilizer Uniformity**: if a finite group `G` acts transitively on a finite set `X`,
then for any `x₀ ∈ X` and predicate `P`, the pushforward of the uniform measure on `G` along
`g ↦ act g x₀` is the uniform measure on `X`. -/
theorem card_filter_mul_cone_eq {G X : Type*} [Group G] [Fintype G]
    (C : Finset X) (act : G → X → X)
    (hact_one : ∀ x, act 1 x = x)
    (hact_mul : ∀ g₁ g₂ x, act (g₁ * g₂) x = act g₁ (act g₂ x))
    (hact_mem : ∀ g, ∀ x ∈ C, act g x ∈ C)
    (htrans : ∀ x ∈ C, ∀ y ∈ C, ∃ g : G, act g x = y)
    (x₀ : X) (hx₀ : x₀ ∈ C) (P : X → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun g : G ↦ P (act g x₀))).card * C.card =
      Fintype.card G * (C.filter P).card := by
  classical
  let stab : Finset G := Finset.univ.filter (fun g : G ↦ act g x₀ = x₀)
  have hfiber : ∀ x ∈ C, (Finset.univ.filter (fun g : G ↦ act g x₀ = x)).card = stab.card := by
    intro x hx
    obtain ⟨h, hh⟩ := htrans x₀ hx₀ x hx
    refine Finset.card_bij (fun g _ ↦ h⁻¹ * g) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab] at hg ⊢
      rw [hact_mul, hg, ← hh, ← hact_mul, inv_mul_cancel, hact_one]
    · intro g₁ _ g₂ _ heq
      exact mul_left_cancel heq
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab] at hg
      refine ⟨h * g, ?_, inv_mul_cancel_left h g⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hact_mul, hg, hh]
  have hG_eq : Fintype.card G = C.card * stab.card := by
    have h1 : (Finset.univ : Finset G).card =
        ∑ x ∈ C, (Finset.univ.filter (fun g : G ↦ act g x₀ = x)).card :=
      Finset.card_eq_sum_card_fiberwise (fun g _ ↦ hact_mem g x₀ hx₀)
    rw [Finset.card_univ] at h1
    rw [h1, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have hP_eq : (Finset.univ.filter (fun g : G ↦ P (act g x₀))).card =
      (C.filter P).card * stab.card := by
    have h1 : (Finset.univ.filter (fun g : G ↦ P (act g x₀))).card =
        ∑ x ∈ C.filter P,
          ((Finset.univ.filter (fun g : G ↦ P (act g x₀))).filter
            (fun g : G ↦ act g x₀ = x)).card := by
      refine Finset.card_eq_sum_card_fiberwise fun g hg ↦ ?_
      rw [Finset.mem_coe, Finset.mem_filter] at hg ⊢
      exact ⟨hact_mem g x₀ hx₀, hg.2⟩
    rw [h1]
    have hcongr : ∀ x ∈ C.filter P,
        ((Finset.univ.filter (fun g : G ↦ P (act g x₀))).filter
          (fun g : G ↦ act g x₀ = x)).card = stab.card := by
      intro x hx
      have hxC : x ∈ C := (Finset.mem_filter.mp hx).1
      have hxP : P x := (Finset.mem_filter.mp hx).2
      have hfeq : (Finset.univ.filter (fun g : G ↦ P (act g x₀))).filter
            (fun g : G ↦ act g x₀ = x) =
          Finset.univ.filter (fun g : G ↦ act g x₀ = x) := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, heq⟩ ↦ heq, fun heq ↦ ⟨heq ▸ hxP, heq⟩⟩
      rw [hfeq, hfiber x hxC]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  rw [hP_eq, hG_eq]
  ring

/-! ### 3. Exact Cardinality of the Descartes Isotropic Cone and Hyperplane Slices -/

/-- The nonzero Descartes isotropic cone $\{v \in (\mathbb{Z}/p\mathbb{Z})^4 \setminus \{0\} :
Q_{\mathrm{Desc}}(v) = 0\}$. -/
@[expose] def descartesConeMod (p : ℕ) [NeZero p] : Finset (Fin 4 → ZMod p) :=
  Finset.univ.filter (fun v ↦ v ≠ 0 ∧ descartesFormMod p v = 0)

/-- The slice cardinality `#{v ∈ descartesConeMod p | v i = n}` is independent of `i : Fin 4`. -/
theorem descartesConeMod_slice_card_indep (p : ℕ) [NeZero p] (i : Fin 4) (n : ZMod p) :
    ((descartesConeMod p).filter (fun v ↦ v i = n)).card =
      ((descartesConeMod p).filter (fun v ↦ v 0 = n)).card := by
  let σ := Equiv.swap (0 : Fin 4) i
  have hQ_perm : ∀ v : Fin 4 → ZMod p, descartesFormMod p (v ∘ σ) = descartesFormMod p v := by
    intro v
    dsimp only [descartesFormMod]
    fin_cases i <;> simp [σ, Equiv.swap_apply_def] <;> ring
  refine Finset.card_bij (fun v _ ↦ v ∘ σ) ?_ ?_ ?_
  · intro v hv
    simp only [descartesConeMod, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h0
      apply hv.1.1
      ext k
      have := congr_fun h0 (σ k)
      simpa [σ] using this
    · rw [hQ_perm]; exact hv.1.2
    · simpa [σ] using hv.2
  · intro v₁ _ v₂ _ heq
    ext k
    have := congr_fun heq (σ k)
    simpa [σ] using this
  · intro v hv
    simp only [descartesConeMod, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨v ∘ σ, ?_, ?_⟩
    · simp only [descartesConeMod, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro h0
        apply hv.1.1
        ext k
        have := congr_fun h0 (σ k)
        simpa [σ] using this
      · rw [hQ_perm]; exact hv.1.2
      · simpa [σ] using hv.2
    · ext k; simp [σ]

/-- Exact solution count for `4 * u * w = c` over `ZMod p` ($p$ odd prime):
`2 * p - 1` when `c = 0`, and `p - 1` when `c ≠ 0`. -/
private lemma card_four_mul_eq (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (c : ZMod p) :
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun uw ↦ 4 * uw.1 * uw.2 = c)).card =
      if c = 0 then 2 * p - 1 else p - 1 := by
  have h4 : (4 : ZMod p) ≠ 0 := four_ne_zero_zmod hp
  by_cases hc : c = 0
  · subst hc
    simp only [↓reduceIte]
    have hpred : (Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun uw ↦ 4 * uw.1 * uw.2 = 0) =
        (Finset.univ.filter (fun uw : ZMod p × ZMod p ↦ uw.1 = 0)) ∪
          (Finset.univ.filter (fun uw : ZMod p × ZMod p ↦ uw.2 = 0)) := by
      ext ⟨u, w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        mul_eq_zero, h4, false_or]
    rw [hpred, Finset.card_union]
    have h1 : (Finset.univ.filter (fun uw : ZMod p × ZMod p ↦ uw.1 = 0)).card = p := by
      have : (Finset.univ.filter (fun uw : ZMod p × ZMod p ↦ uw.1 = 0)) =
          Finset.univ.image (fun w : ZMod p ↦ ((0 : ZMod p), w)) := by
        ext ⟨u, w⟩; simp [eq_comm]
      rw [this, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        Finset.card_univ, ZMod.card]
    have h2 : (Finset.univ.filter (fun uw : ZMod p × ZMod p ↦ uw.2 = 0)).card = p := by
      have : (Finset.univ.filter (fun uw : ZMod p × ZMod p ↦ uw.2 = 0)) =
          Finset.univ.image (fun u : ZMod p ↦ (u, (0 : ZMod p))) := by
        ext ⟨u, w⟩; simp [eq_comm]
      rw [this, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_univ, ZMod.card]
    have h12 : ((Finset.univ.filter (fun uw : ZMod p × ZMod p ↦ uw.1 = 0)) ∩
        (Finset.univ.filter (fun uw : ZMod p × ZMod p ↦ uw.2 = 0))).card = 1 := by
      have : (Finset.univ.filter (fun uw : ZMod p × ZMod p ↦ uw.1 = 0)) ∩
          (Finset.univ.filter (fun uw : ZMod p × ZMod p ↦ uw.2 = 0)) = {(0, 0)} := by
        ext ⟨u, w⟩; simp [Prod.ext_iff]
      rw [this, Finset.card_singleton]
    rw [h1, h2, h12]
    omega
  · simp only [hc, ↓reduceIte]
    have hbij : (Finset.univ.filter (fun uw : ZMod p × ZMod p ↦ 4 * uw.1 * uw.2 = c)).card =
        (Finset.univ.filter (fun u : ZMod p ↦ u ≠ 0)).card := by
      refine Finset.card_bij (fun uw _ ↦ uw.1) ?_ ?_ ?_
      · intro ⟨u, w⟩ huw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huw ⊢
        intro hu0; rw [hu0, mul_zero, zero_mul] at huw; exact hc huw.symm
      · intro ⟨u₁, w₁⟩ h₁ ⟨u₂, w₂⟩ h₂ heq
        dsimp only at heq
        subst heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        have hu1 : u₁ ≠ 0 := fun h0 ↦ hc (by rw [h0, mul_zero, zero_mul] at h₁; exact h₁.symm)
        have h4u : 4 * u₁ ≠ 0 := mul_ne_zero h4 hu1
        ext
        · rfl
        · exact mul_left_cancel₀ h4u (h₁.trans h₂.symm)
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨(u, c / (4 * u)), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact mul_div_cancel₀ c (mul_ne_zero h4 hu)
    rw [hbij]
    have hcompl : (Finset.univ.filter (fun u : ZMod p ↦ u ≠ 0)).card + 1 = p := by
      have h0 : (Finset.univ.filter (fun u : ZMod p ↦ u = 0)).card = 1 := by
        have : Finset.univ.filter (fun u : ZMod p ↦ u = 0) = {0} := by ext x; simp
        rw [this, Finset.card_singleton]
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)))
        (p := fun u ↦ u = 0)
      rw [h0, Finset.card_univ, ZMod.card] at hsum
      have heq : (Finset.univ.filter (fun u : ZMod p ↦ u ≠ 0)) =
          Finset.univ.filter (fun u : ZMod p ↦ ¬ u = 0) := rfl
      rw [heq]
      omega
    omega

/-- Total solution count (including `(0,0,0)` when `n = 0`) for
`descartesFormMod p ![n, x, y, z] = 0` in `(ZMod p)^3`. -/
private lemma card_descartes_slice_all (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (n : ZMod p) :
    ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
        (fun xyz ↦ descartesFormMod p ![n, xyz.1, xyz.2.1, xyz.2.2] = 0)).card =
      ∑ t : ZMod p, if t ^ 2 + 4 * n ^ 2 = 0 then 2 * p - 1 else p - 1 := by
  have hbij : ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
        (fun xyz ↦ descartesFormMod p ![n, xyz.1, xyz.2.1, xyz.2.2] = 0)).card =
      ((Finset.univ : Finset (ZMod p × (ZMod p × ZMod p))).filter
        (fun tuw ↦ 4 * tuw.2.1 * tuw.2.2 = tuw.1 ^ 2 + 4 * n ^ 2)).card := by
    refine Finset.card_bij
      (fun xyz _ ↦ (xyz.1 - xyz.2.1 - xyz.2.2 - n, (xyz.2.1 + n, xyz.2.2 + n))) ?_ ?_ ?_
    · intro ⟨x, y, z⟩ hxyz
      rw [Finset.mem_filter] at hxyz ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hQ : 2 * (n ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) - (n + x + y + z) ^ 2 = 0 := by
        simpa [descartesFormMod] using hxyz.2
      dsimp only
      linear_combination -hQ
    · intro ⟨x₁, y₁, z₁⟩ _ ⟨x₂, y₂, z₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      have hy : y₁ = y₂ := add_right_cancel heq.2.1
      have hz : z₁ = z₂ := add_right_cancel heq.2.2
      subst hy; subst hz
      have hx : x₁ = x₂ := by linear_combination heq.1
      subst hx; rfl
    · intro ⟨t, u, w⟩ htuw
      rw [Finset.mem_filter] at htuw
      refine ⟨(t + u + w - n, u - n, w - n), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hEq : 4 * u * w = t ^ 2 + 4 * n ^ 2 := htuw.2
        simp only [descartesFormMod, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination -hEq
      · ext <;> dsimp only <;> ring
  rw [hbij]
  have hfib : ((Finset.univ : Finset (ZMod p × (ZMod p × ZMod p))).filter
        (fun tuw ↦ 4 * tuw.2.1 * tuw.2.2 = tuw.1 ^ 2 + 4 * n ^ 2)).card =
      ∑ t : ZMod p,
        ((Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun uw ↦ 4 * uw.1 * uw.2 = t ^ 2 + 4 * n ^ 2)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    refine Finset.card_bij (fun tuw _ ↦ tuw.2) ?_ ?_ ?_
    · intro ⟨t', u, w⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      rcases h with ⟨heq, rfl⟩
      exact heq
    · intro ⟨t₁, u₁, w₁⟩ h₁ ⟨t₂, u₂, w₂⟩ h₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      dsimp only at heq
      rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩
      exact Prod.ext rfl heq
    · intro ⟨u, w⟩ huw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huw
      exact ⟨(t, u, w), by simp [huw], rfl⟩
  rw [hfib]
  refine Finset.sum_congr rfl fun t _ ↦ card_four_mul_eq p hp (t ^ 2 + 4 * n ^ 2)

/-- Exact count of the `v i = 0` slice of `descartesConeMod p`: `p ^ 2 - 1`. -/
theorem descartesConeMod_slice_card_zero (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (i : Fin 4) :
    ((descartesConeMod p).filter (fun v ↦ v i = 0)).card = p ^ 2 - 1 := by
  rw [descartesConeMod_slice_card_indep p i 0]
  have hall := card_descartes_slice_all p hp 0
  have hsum : (∑ t : ZMod p, if t ^ 2 + 4 * (0 : ZMod p) ^ 2 = 0 then 2 * p - 1 else p - 1) =
      p ^ 2 := by
    have hsimp : (∑ t : ZMod p, if t ^ 2 + 4 * (0 : ZMod p) ^ 2 = 0 then 2 * p - 1 else p - 1) =
        ∑ t : ZMod p, if t = 0 then 2 * p - 1 else p - 1 := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [pow_eq_zero_iff]
    rw [hsimp, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have h0 : (Finset.univ.filter (fun t : ZMod p ↦ t = 0)).card = 1 := by
      have : Finset.univ.filter (fun t : ZMod p ↦ t = 0) = {0} := by ext x; simp
      rw [this, Finset.card_singleton]
    have hne : (Finset.univ.filter (fun t : ZMod p ↦ ¬ t = 0)).card = p - 1 := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)))
        (p := fun t ↦ t = 0)
      rw [h0, Finset.card_univ, ZMod.card] at htot
      omega
    rw [h0, hne, one_mul]
    zify [show 1 ≤ p by omega, show 1 ≤ 2 * p by omega, show 1 ≤ p ^ 2 by nlinarith]
    ring
  rw [hsum] at hall
  have hrel : ((descartesConeMod p).filter (fun v ↦ v 0 = 0)).card + 1 =
      ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
        (fun xyz ↦ descartesFormMod p ![0, xyz.1, xyz.2.1, xyz.2.2] = 0)).card := by
    let S := (Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
      (fun xyz ↦ descartesFormMod p ![0, xyz.1, xyz.2.1, xyz.2.2] = 0)
    have h0mem : ((0 : ZMod p), (0 : ZMod p), (0 : ZMod p)) ∈ S := by
      simp [S, descartesFormMod]
    have hbij : ((descartesConeMod p).filter (fun v ↦ v 0 = 0)).card =
        (S.erase (0, 0, 0)).card := by
      refine Finset.card_bij (fun v _ ↦ (v 1, v 2, v 3)) ?_ ?_ ?_
      · intro v hv
        simp only [descartesConeMod, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, S] at hv ⊢
        refine ⟨?_, ?_⟩
        · intro h0
          simp only [Prod.mk.injEq] at h0
          apply hv.1.1
          ext k
          fin_cases k <;> simp [hv.2, h0]
        · have hv_eq : ![0, v 1, v 2, v 3] = v := by
            ext k; fin_cases k <;> simp [hv.2]
          rw [hv_eq]; exact hv.1.2
      · intro v₁ h₁ v₂ h₂ heq
        simp only [descartesConeMod, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        simp only [Prod.mk.injEq] at heq
        ext k
        fin_cases k
        · exact h₁.2.trans h₂.2.symm
        · exact heq.1
        · exact heq.2.1
        · exact heq.2.2
      · intro ⟨x, y, z⟩ hxyz
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S] at hxyz
        refine ⟨![0, x, y, z], ?_, rfl⟩
        simp only [descartesConeMod, Finset.mem_filter, Finset.mem_univ, true_and,
          Matrix.cons_val_zero]
        refine ⟨⟨?_, hxyz.2⟩, trivial⟩
        intro h0
        apply hxyz.1
        have h1 := congr_fun h0 1; have h2 := congr_fun h0 2; have h3 := congr_fun h0 3
        simp only [Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at h1 h2 h3
        exact Prod.ext h1 (Prod.ext h2 h3)
    rw [hbij, Finset.card_erase_add_one h0mem]
  omega

/-- Exact count of a nonzero slice `v i = n` (`n ≠ 0`) of `descartesConeMod p`:
`p * (p + 1)` when `-1` is a square mod `p`, and `p * (p - 1)` otherwise. -/
theorem descartesConeMod_slice_card_ne_zero (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (i : Fin 4) {n : ZMod p} (hn : n ≠ 0) :
    ((descartesConeMod p).filter (fun v ↦ v i = n)).card =
      if ∃ r : ZMod p, r ^ 2 = -1 then p * (p + 1) else p * (p - 1) := by
  rw [descartesConeMod_slice_card_indep p i n]
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hbij : ((descartesConeMod p).filter (fun v ↦ v 0 = n)).card =
      ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter
        (fun xyz ↦ descartesFormMod p ![n, xyz.1, xyz.2.1, xyz.2.2] = 0)).card := by
    refine Finset.card_bij (fun v _ ↦ (v 1, v 2, v 3)) ?_ ?_ ?_
    · intro v hv
      simp only [descartesConeMod, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have hv_eq : ![n, v 1, v 2, v 3] = v := by ext k; fin_cases k <;> simp [hv.2]
      rw [hv_eq]; exact hv.1.2
    · intro v₁ h₁ v₂ h₂ heq
      simp only [descartesConeMod, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      simp only [Prod.mk.injEq] at heq
      ext k
      fin_cases k
      · exact h₁.2.trans h₂.2.symm
      · exact heq.1
      · exact heq.2.1
      · exact heq.2.2
    · intro ⟨x, y, z⟩ hxyz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxyz
      refine ⟨![n, x, y, z], ?_, rfl⟩
      simp only [descartesConeMod, Finset.mem_filter, Finset.mem_univ, true_and,
        Matrix.cons_val_zero]
      refine ⟨⟨?_, hxyz⟩, trivial⟩
      intro h0
      exact hn (by simpa using congr_fun h0 0)
  rw [hbij, card_descartes_slice_all p hp n]
  by_cases hsq : ∃ r : ZMod p, r ^ 2 = -1
  · simp only [hsq, ↓reduceIte]
    obtain ⟨r, hr⟩ := hsq
    have hr_ne : r ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at hr
      exact one_ne_zero (neg_eq_zero.mp hr.symm)
    have h2rn_ne : 2 * r * n ≠ 0 := mul_ne_zero (mul_ne_zero h2 hr_ne) hn
    have h2rn_neg : 2 * r * n ≠ -(2 * r * n) := by
      intro heq
      have : 2 * (2 * r * n) = 0 := by linear_combination heq
      exact (mul_ne_zero h2 h2rn_ne) this
    have hroots : Finset.univ.filter (fun t : ZMod p ↦ t ^ 2 + 4 * n ^ 2 = 0) =
        {2 * r * n, -(2 * r * n)} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      have hfac : t ^ 2 + 4 * n ^ 2 = (t - 2 * r * n) * (t + 2 * r * n) := by
        linear_combination 4 * n ^ 2 * hr
      rw [hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have hcard_r : (Finset.univ.filter (fun t : ZMod p ↦ t ^ 2 + 4 * n ^ 2 = 0)).card = 2 := by
      rw [hroots, Finset.card_pair h2rn_neg]
    have hcard_nr : (Finset.univ.filter (fun t : ZMod p ↦ ¬ t ^ 2 + 4 * n ^ 2 = 0)).card =
        p - 2 := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)))
        (p := fun t ↦ t ^ 2 + 4 * n ^ 2 = 0)
      rw [hcard_r, Finset.card_univ, ZMod.card] at htot
      omega
    rw [hcard_r, hcard_nr]
    zify [show 2 ≤ p by omega, show 1 ≤ p by omega, show 1 ≤ 2 * p by omega]
    ring
  · simp only [hsq, ↓reduceIte]
    have hnone : ∀ t : ZMod p, t ^ 2 + 4 * n ^ 2 ≠ 0 := by
      intro t ht
      apply hsq
      refine ⟨t / (2 * n), ?_⟩
      have h2n : 2 * n ≠ 0 := mul_ne_zero h2 hn
      field_simp [h2n]
      linear_combination ht
    have hsum : (∑ t : ZMod p, if t ^ 2 + 4 * n ^ 2 = 0 then 2 * p - 1 else p - 1) =
        ∑ _t : ZMod p, (p - 1) :=
      Finset.sum_congr rfl fun t _ ↦ by simp [hnone t]
    rw [hsum, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]

/-- Exact cardinality of `descartesConeMod p` for every odd prime `p`:
`(p ^ 2 - 1) * (p + 1)` when `-1` is a square mod `p`, and `(p - 1) * (p ^ 2 + 1)` otherwise. -/
theorem descartesConeMod_card (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    (descartesConeMod p).card =
      if ∃ r : ZMod p, r ^ 2 = -1 then (p ^ 2 - 1) * (p + 1) else (p - 1) * (p ^ 2 + 1) := by
  have hfib : (descartesConeMod p).card =
      ∑ n : ZMod p, ((descartesConeMod p).filter (fun v ↦ v 0 = n)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  rw [hfib, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
    descartesConeMod_slice_card_zero p hp 0]
  have herase_card : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  by_cases hsq : ∃ r : ZMod p, r ^ 2 = -1
  · simp only [hsq, ↓reduceIte]
    have hrest : ∑ n ∈ Finset.univ.erase (0 : ZMod p),
        ((descartesConeMod p).filter (fun v ↦ v 0 = n)).card = (p - 1) * (p * (p + 1)) := by
      have hcongr : ∀ n ∈ Finset.univ.erase (0 : ZMod p),
          ((descartesConeMod p).filter (fun v ↦ v 0 = n)).card = p * (p + 1) := by
        intro n hn
        rw [descartesConeMod_slice_card_ne_zero p hp 0 (Finset.ne_of_mem_erase hn)]
        simp [hsq]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, herase_card, smul_eq_mul]
    rw [hrest]
    zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]
    ring
  · simp only [hsq, ↓reduceIte]
    have hrest : ∑ n ∈ Finset.univ.erase (0 : ZMod p),
        ((descartesConeMod p).filter (fun v ↦ v 0 = n)).card = (p - 1) * (p * (p - 1)) := by
      have hcongr : ∀ n ∈ Finset.univ.erase (0 : ZMod p),
          ((descartesConeMod p).filter (fun v ↦ v 0 = n)).card = p * (p - 1) := by
        intro n hn
        rw [descartesConeMod_slice_card_ne_zero p hp 0 (Finset.ne_of_mem_erase hn)]
        simp [hsq]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, herase_card, smul_eq_mul]
    rw [hrest]
    zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]
    ring

/-! ### 4. Unconditional Apollonian Prime-Modulus Local Densities & Euler Product -/

/-- For every nonzero modulus `q`, the congruence quotient `varjuGammaBar q` is finite. -/
theorem finite_varjuGammaBar_of_neZero (q : ℕ) [NeZero q] : Finite (varjuGammaBar q) := by
  have h1 : Finite (ZiMod q) :=
    Finite.of_equiv (ZMod q × ZMod q)
      { toFun := fun p ↦ ⟨p.1, p.2⟩
        invFun := fun z ↦ (z.re, z.im)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have h2 : Finite (Matrix (Fin 2) (Fin 2) (ZiMod q)) := Pi.finite
  have h3 : Finite (SpecialLinearGroup (Fin 2) (ZiMod q)) :=
    Finite.of_injective (fun g : SpecialLinearGroup (Fin 2) (ZiMod q) ↦ g.val)
      (fun _ _ h ↦ Subtype.ext h)
  exact Subtype.finite

/-- Canonical Apollonian local modular density at modulus `q` for curvature coordinate `i`
and target integer `n`. -/
@[expose] noncomputable def apollonianLocalDensity (v₀ : Fin 4 → ℤ) (i : Fin 4) (n : ℤ)
    (q : ℕ) [Fintype (varjuGammaBar q)] : ℂ :=
  localModularDensity (fun _ ↦ (Finset.univ : Finset (varjuGammaBar q)))
    (fun _ g ↦ apollonianSpinPhase v₀ i q g - n) q

/-- Instance-free Apollonian local modular density at modulus `q` (returning `0` at `q = 0` and
`apollonianLocalDensity` with the canonical `Fintype` instance for `q ≥ 1`). -/
@[expose] noncomputable def apollonianLocalDensity0 (v₀ : Fin 4 → ℤ) (i : Fin 4) (n : ℤ)
    (q : ℕ) : ℂ :=
  if h : q = 0 then 0
  else
    haveI : NeZero q := ⟨h⟩
    haveI : Finite (varjuGammaBar q) := finite_varjuGammaBar_of_neZero q
    @apollonianLocalDensity v₀ i n q (Fintype.ofFinite _)

/-- For any nonzero modulus `q` and any `Fintype (varjuGammaBar q)` instance,
`apollonianLocalDensity0` agrees with `apollonianLocalDensity`. -/
theorem apollonianLocalDensity0_eq (v₀ : Fin 4 → ℤ) (i : Fin 4) (n : ℤ)
    {q : ℕ} (hq : q ≠ 0) [inst : Fintype (varjuGammaBar q)] :
    apollonianLocalDensity0 v₀ i n q = apollonianLocalDensity v₀ i n q := by
  unfold apollonianLocalDensity0
  simp only [hq, ↓reduceDIte]
  congr 1
  exact Subsingleton.elim _ _

/-- Exact real value of `1 + (apollonianLocalDensity v₀ i n p).re` at every prime `p ≥ 5`:
equals `p * #{v ∈ descartesConeMod p | v i = n} / #descartesConeMod p`. -/
theorem apollonian_localFactor_eq_cone_ratio {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    [NeZero p] [Fintype (varjuGammaBar p)]
    (v₀ : Fin 4 → ℤ) (hdesc : descartesForm v₀ = 0)
    (hprim : ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j) (i : Fin 4) (n : ℤ) :
    1 + (apollonianLocalDensity v₀ i n p).re =
      (p : ℝ) * (((descartesConeMod p).filter (fun v ↦ v i = (n : ZMod p))).card : ℝ) /
        ((descartesConeMod p).card : ℝ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by omega
  have htop : varjuGammaBar p = ⊤ := varjuGammaBar_eq_top_of_prime_ge_five hp hp5
  have hne : (Finset.univ : Finset (varjuGammaBar p)).Nonempty := ⟨1, Finset.mem_univ _⟩
  have hfac := localModularDensity_prime_factor
    (fun _ ↦ (Finset.univ : Finset (varjuGammaBar p)))
    (fun _ g ↦ apollonianSpinPhase v₀ i p g - n) hp hne
  have hre : 1 + (apollonianLocalDensity v₀ i n p).re =
      (p : ℝ) * (((Finset.univ : Finset (varjuGammaBar p)).filter
          (fun g ↦ (p : ℤ) ∣ (apollonianSpinPhase v₀ i p g - n))).card : ℝ) /
        ((Fintype.card (varjuGammaBar p) : ℝ)) := by
    have h1 := congr_arg Complex.re hfac
    have hcoe : ((p : ℂ) * (((Finset.univ : Finset (varjuGammaBar p)).filter
          (fun g ↦ (p : ℤ) ∣ (apollonianSpinPhase v₀ i p g - n))).card : ℂ) /
        ((Finset.univ : Finset (varjuGammaBar p)).card : ℂ)) =
        (((p : ℝ) * (((Finset.univ : Finset (varjuGammaBar p)).filter
          (fun g ↦ (p : ℤ) ∣ (apollonianSpinPhase v₀ i p g - n))).card : ℝ) /
        ((Fintype.card (varjuGammaBar p) : ℝ)) : ℝ) : ℂ) := by
      simp [Finset.card_univ]
    rw [hcoe, Complex.ofReal_re] at h1
    simpa [apollonianLocalDensity] using h1
  rw [hre]
  let vMod : Fin 4 → ZMod p := fun j ↦ (v₀ j : ZMod p)
  have hvMod_ne : vMod ≠ 0 := by
    obtain ⟨j, hj⟩ := hprim
    intro h0
    have := congr_fun h0 j
    exact hj ((ZMod.intCast_zmod_eq_zero_iff_dvd (v₀ j) p).mp this)
  have hvMod_iso : descartesFormMod p vMod = 0 := by
    have h0 : ((descartesForm v₀ : ℤ) : ZMod p) = 0 := by rw [hdesc]; simp
    simpa [descartesForm, descartesFormMod, vMod, Fin.sum_univ_four] using h0
  have hvMod_mem : vMod ∈ descartesConeMod p := by
    simp [descartesConeMod, hvMod_ne, hvMod_iso]
  have hcard_unif := card_filter_mul_cone_eq (G := varjuGammaBar p)
    (C := descartesConeMod p)
    (act := fun g v ↦ spinToSOMod p g.val.val *ᵥ v)
    (fun v ↦ by simp [spinToSOMod_one p hp3])
    (fun g₁ g₂ v ↦ by simp [spinToSOMod_mul p hp3, Matrix.mulVec_mulVec])
    (fun g v hv ↦ by
      simp only [descartesConeMod, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine ⟨?_, ?_⟩
      · intro h0
        apply hv.1
        have hinv : spinToSOMod p g⁻¹.val.val *ᵥ (spinToSOMod p g.val.val *ᵥ v) = v := by
          rw [Matrix.mulVec_mulVec, ← spinToSOMod_mul p hp3]
          have hmul : g⁻¹.val.val * g.val.val = 1 := congr_arg (fun x : varjuGammaBar p ↦ x.val.val)
            (inv_mul_cancel g)
          rw [hmul, spinToSOMod_one p hp3, Matrix.one_mulVec]
        rw [h0, Matrix.mulVec_zero] at hinv
        exact hinv.symm
      · rw [descartesFormMod_spinToSOMod p hp3 g.val, hv.2])
    (fun v₁ hv₁ v₂ hv₂ ↦ by
      simp only [descartesConeMod, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      obtain ⟨g, hg⟩ := spinToSOMod_transitive_descartesCone p hp3 v₁ v₂
        hv₁.1 hv₁.2 hv₂.1 hv₂.2
      exact ⟨⟨g, htop.symm ▸ Subgroup.mem_top g⟩, hg⟩)
    vMod hvMod_mem (fun v ↦ v i = (n : ZMod p))
  have hfilter_eq : (Finset.univ.filter
        (fun g : varjuGammaBar p ↦ (p : ℤ) ∣ (apollonianSpinPhase v₀ i p g - n))) =
      Finset.univ.filter
        (fun g : varjuGammaBar p ↦ (spinToSOMod p g.val.val *ᵥ vMod) i = (n : ZMod p)) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact apollonianSpinPhase_dvd_iff p hp3 v₀ i n g
  rw [hfilter_eq]
  have hG_pos : (0 : ℝ) < (Fintype.card (varjuGammaBar p) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
  have hC_pos : (0 : ℝ) < ((descartesConeMod p).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨vMod, hvMod_mem⟩)
  have hcard_R :
      ((Finset.univ.filter (fun g : varjuGammaBar p ↦
          (spinToSOMod p g.val.val *ᵥ vMod) i = (n : ZMod p))).card : ℝ) *
        ((descartesConeMod p).card : ℝ) =
      (Fintype.card (varjuGammaBar p) : ℝ) *
        (((descartesConeMod p).filter (fun v ↦ v i = (n : ZMod p))).card : ℝ) := by
    exact_mod_cast hcard_unif
  rw [div_eq_div_iff hG_pos.ne' hC_pos.ne']
  linear_combination (p : ℝ) * hcard_R

/-- **Unconditional Apollonian Local Factor Lower Bound ($p \mid n$, $p \ge 5$)**:
$1 - 1/p \le 1 + \mathrm{Re}(\text{apollonianLocalDensity}(v_0, i, n, p))$. -/
theorem apollonian_localFactor_ge_dvd {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    [Fintype (varjuGammaBar p)]
    (v₀ : Fin 4 → ℤ) (hdesc : descartesForm v₀ = 0)
    (hprim : ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j) (i : Fin 4) {n : ℤ} (hdvd : (p : ℤ) ∣ n) :
    1 - 1 / (p : ℝ) ≤ 1 + (apollonianLocalDensity v₀ i n p).re := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp3 : 3 ≤ p := by omega
  rw [apollonian_localFactor_eq_cone_ratio hp hp5 v₀ hdesc hprim i n]
  have hn0 : (n : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr hdvd
  rw [hn0, descartesConeMod_slice_card_zero p hp3 i, descartesConeMod_card p hp3]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  by_cases hsq : ∃ r : ZMod p, r ^ 2 = -1
  · simp only [hsq, ↓reduceIte]
    have hcast1 : ((p ^ 2 - 1 : ℕ) : ℝ) = (p : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub (by nlinarith)]; push_cast; rfl
    have hcast2 : (((p ^ 2 - 1) * (p + 1) : ℕ) : ℝ) = ((p : ℝ) ^ 2 - 1) * ((p : ℝ) + 1) := by
      push_cast [hcast1]; rfl
    rw [hcast1, hcast2]
    have hden : 0 < ((p : ℝ) ^ 2 - 1) * ((p : ℝ) + 1) := by nlinarith
    rw [le_div_iff₀ hden]
    have h1 : (1 - 1 / (p : ℝ)) * (((p : ℝ) ^ 2 - 1) * ((p : ℝ) + 1)) ≤
        (p : ℝ) * ((p : ℝ) ^ 2 - 1) := by
      field_simp [hp_pos.ne']
      nlinarith
    exact h1
  · simp only [hsq, ↓reduceIte]
    have hcast1 : ((p ^ 2 - 1 : ℕ) : ℝ) = (p : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub (by nlinarith)]; push_cast; rfl
    have hcast2 : (((p - 1) * (p ^ 2 + 1) : ℕ) : ℝ) = ((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; rfl
    rw [hcast1, hcast2]
    have hden : 0 < ((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1) := by nlinarith
    rw [le_div_iff₀ hden]
    field_simp [hp_pos.ne']
    nlinarith

/-- **Unconditional Apollonian Local Factor Lower Bound ($p \nmid n$, $p \ge 5$)**:
$1 - 1/p^2 \le 1 + \mathrm{Re}(\text{apollonianLocalDensity}(v_0, i, n, p))$. -/
theorem apollonian_localFactor_ge_not_dvd {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    [Fintype (varjuGammaBar p)]
    (v₀ : Fin 4 → ℤ) (hdesc : descartesForm v₀ = 0)
    (hprim : ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j) (i : Fin 4) {n : ℤ} (hndvd : ¬ (p : ℤ) ∣ n) :
    1 - 1 / ((p : ℝ) ^ 2) ≤ 1 + (apollonianLocalDensity v₀ i n p).re := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp3 : 3 ≤ p := by omega
  rw [apollonian_localFactor_eq_cone_ratio hp hp5 v₀ hdesc hprim i n]
  have hn_ne : (n : ZMod p) ≠ 0 := fun h0 ↦
    hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h0)
  rw [descartesConeMod_slice_card_ne_zero p hp3 i hn_ne, descartesConeMod_card p hp3]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  by_cases hsq : ∃ r : ZMod p, r ^ 2 = -1
  · simp only [hsq, ↓reduceIte]
    have hcast1 : ((p * (p + 1) : ℕ) : ℝ) = (p : ℝ) * ((p : ℝ) + 1) := by push_cast; rfl
    have hcast2 : (((p ^ 2 - 1) * (p + 1) : ℕ) : ℝ) = ((p : ℝ) ^ 2 - 1) * ((p : ℝ) + 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by nlinarith)]; push_cast; rfl
    rw [hcast1, hcast2]
    have hden : 0 < ((p : ℝ) ^ 2 - 1) * ((p : ℝ) + 1) := by nlinarith
    rw [le_div_iff₀ hden]
    field_simp [hp_pos.ne']
    nlinarith
  · simp only [hsq, ↓reduceIte]
    have hcast1 : ((p * (p - 1) : ℕ) : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; rfl
    have hcast2 : (((p - 1) * (p ^ 2 + 1) : ℕ) : ℝ) = ((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; rfl
    rw [hcast1, hcast2]
    have hden : 0 < ((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1) := by nlinarith
    rw [le_div_iff₀ hden]
    field_simp [hp_pos.ne']
    nlinarith

/-- **Unconditional Apollonian Euler Product $n^{-\varepsilon}$ Lower Bound (Primes $p \ge 5$)**:
for every $\varepsilon > 0$, there exists an explicit constant $c_2 > 0$ (depending only on
$\varepsilon$) such that for every integer $n \ge 1$, every Descartes quadruple $v_0$ primitive
at every prime $p \in P$ ($p \ge 5$), and every curvature coordinate $i$,
$$c_2 \, n^{-\varepsilon} \le
  \prod_{p \in P} \bigl(1 + \mathrm{Re}(\text{apollonianLocalDensity}(v_0, i, n, p))\bigr).$$ -/
theorem apollonian_euler_product_rpow_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ (n : ℕ) (P : Finset ℕ) (v₀ : Fin 4 → ℤ) (i : Fin 4),
        1 ≤ n →
        descartesForm v₀ = 0 →
        (∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p ∧ ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j) →
        c₂ * (n : ℝ) ^ (-ε) ≤
          ∏ p ∈ P, (1 + (apollonianLocalDensity0 v₀ i (n : ℤ) p).re) := by
  obtain ⟨c₂, hc₂_pos, heuler⟩ :=
    singularSeries_euler_rpow_lower (∅ : Finset ℕ) 1 ε zero_lt_one le_rfl hε
  refine ⟨c₂, hc₂_pos, fun n P v₀ i hn hdesc hP ↦ ?_⟩
  refine heuler n P (fun p ↦ 1 + (apollonianLocalDensity0 v₀ i (n : ℤ) p).re) hn
    (fun p hp ↦ (hP p hp).1.two_le)
    (fun p hp ↦ by simp at hp)
    (fun p hp hdiv ↦ ?_)
    (fun p hp hndiv ↦ ?_)
  · have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
    obtain ⟨hp_prime, hp5, hprim⟩ := hP p hpP
    have : NeZero p := ⟨hp_prime.ne_zero⟩
    have : Finite (varjuGammaBar p) := finite_varjuGammaBar_of_neZero p
    let : Fintype (varjuGammaBar p) := Fintype.ofFinite _
    rw [apollonianLocalDensity0_eq v₀ i (n : ℤ) hp_prime.ne_zero]
    have hdvd_nat : p ∣ n := Nat.dvd_of_mem_primeFactors hdiv
    have hdvd_int : (p : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hdvd_nat
    exact apollonian_localFactor_ge_dvd hp_prime hp5 v₀ hdesc hprim i hdvd_int
  · have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
    obtain ⟨hp_prime, hp5, hprim⟩ := hP p hpP
    have : NeZero p := ⟨hp_prime.ne_zero⟩
    have : Finite (varjuGammaBar p) := finite_varjuGammaBar_of_neZero p
    let : Fintype (varjuGammaBar p) := Fintype.ofFinite _
    rw [apollonianLocalDensity0_eq v₀ i (n : ℤ) hp_prime.ne_zero]
    have hndvd_int : ¬ (p : ℤ) ∣ (n : ℤ) := by
      intro hdvd
      have hdvd_nat : p ∣ n := Int.natCast_dvd_natCast.mp hdvd
      exact hndiv (Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd_nat, by omega⟩)
    exact apollonian_localFactor_ge_not_dvd hp_prime hp5 v₀ hdesc hprim i hndvd_int

end Papers.arxiv_1205_4416
