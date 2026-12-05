/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, Hassan
   Jolany, "p-adic interpolating function associated with modified Dirichlet's type of twisted
   q-euler numbers and polynomials with weight alpha", arXiv:1201.5490 (v1),
   https://arxiv.org/abs/1201.5490, DOI: https://doi.org/10.7153/jca-02-04. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode, Sections 5-6). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1201_5490.ProfiniteSpace

import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Modified Twisted $q$-Euler Polynomials, Closed Form, and Witt's Formula (`arxiv-1201.5490`)

This module defines the modified twisted $q$-Euler polynomials and numbers with weight $\alpha$
and their Dirichlet-character counterparts for Araci, Acikgoz, and Jolany (*On $p$-adic
interpolating Function Associated with Modified Dirichlet's type of twisted $q$-Euler Numbers and
Polynomials with weight $\alpha$*, `arXiv:1201.5490v1`, Sections 1–2):

1. Modified twisted $q$-Euler polynomials and numbers with weight $\alpha$ (`modifiedEulerPoly`,
   `modifiedEulerNumber`, and the rational-argument extension `modifiedEulerPolyRat`).
2. Modified Dirichlet's type of twisted $q$-Euler polynomials and numbers with weight $\alpha$ via
   both the fermionic $p$-adic $q$-integral on $X_d$ (`modifiedDirichletEulerPoly`,
   `modifiedDirichletEulerNumber`) and the rational generating-series closed form
   (`modifiedDirichletEulerClosedForm`).
3. The closed-form twisted character integral identity and Witt's formula equating the $X_d$
   fermionic $q$-integral to `modifiedDirichletEulerClosedForm`
   (`modifiedDirichletEulerPoly_eq_closed_form`, `modifiedDirichletEulerPoly_eq_closedForm`).

## Main declarations

* `Papers.arxiv_1201_5490.modifiedEulerPoly`
* `Papers.arxiv_1201_5490.modifiedEulerNumber`
* `Papers.arxiv_1201_5490.modifiedEulerPolyRat`
* `Papers.arxiv_1201_5490.modifiedDirichletEulerPoly`
* `Papers.arxiv_1201_5490.modifiedDirichletEulerNumber`
* `Papers.arxiv_1201_5490.modifiedDirichletEulerClosedForm`
* `Papers.arxiv_1201_5490.fermionicQIntegralXd_character_twist`
* `Papers.arxiv_1201_5490.modifiedDirichletEulerPoly_eq_closed_form`
* `Papers.arxiv_1201_5490.modifiedDirichletEulerPoly_eq_closedForm`

## Source correspondence

* Section 1, Eq. (1.6) (lines 523–536) and lines 548–550: `modifiedEulerPoly`,
  `modifiedEulerNumber`, `modifiedEulerPolyRat`
* Section 2, Corollary 1 (lines 700–722) and Eqs. (2.4)–(2.6) (lines 726–772):
  `modifiedDirichletEulerClosedForm`, `fermionicQIntegralXd_character_twist`,
  `modifiedDirichletEulerPoly_eq_closed_form`
* Section 2, Theorem 2 / Eq. (2.7) (lines 777–800, Witt's formula):
  `modifiedDirichletEulerPoly`, `modifiedDirichletEulerPoly_eq_closedForm`

## Formalization notes

The non-degeneracy hypothesis `q_α ≠ 1` is added explicitly for the `(1 - q_α) ^ n` denominator
of the rational closed form.
-/

public section

namespace Papers.arxiv_1201_5490

section ModifiedEulerDefs

/-- Modified twisted $q$-Euler polynomial with weight $\alpha$:
$\boldsymbol{E}_{n,q}^{(\alpha,w)}(x) = \int_{\mathbb{Z}_p} q^{-\xi} w^\xi [x + \xi]_{q_\alpha}^n
\, d\mu_{-q}(\xi)$, with `q_α` representing $q^\alpha$. -/
noncomputable def modifiedEulerPoly (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q q_α w : K) (hq : ‖q - 1‖ < 1) (hq_α : ‖q_α - 1‖ < 1) (hw : ‖w - 1‖ < 1)
    (n : ℕ) (x : ℤ_[p]) : K :=
  PadicInt.fermionicQIntegral p hp2 q hq
    ⟨fun ξ ↦ PadicInt.padicQPow p q hq (-ξ) * PadicInt.padicQPow p w hw ξ *
        PadicInt.padicQBracket p q_α hq_α (x + ξ) ^ n,
      by fun_prop⟩

/-- Modified twisted $q$-Euler number $\boldsymbol{E}_{n,q}^{(\alpha,w)} =
\boldsymbol{E}_{n,q}^{(\alpha,w)}(0)$. -/
noncomputable def modifiedEulerNumber (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q q_α w : K) (hq : ‖q - 1‖ < 1) (hq_α : ‖q_α - 1‖ < 1) (hw : ‖w - 1‖ < 1)
    (n : ℕ) : K :=
  modifiedEulerPoly p hp2 q q_α w hq hq_α hw n 0

/-- Modified twisted $q$-Euler polynomial evaluated at a rational point `x : ℚ` inside
`Padic.expRadius p` via `Padic.qBracket`. -/
noncomputable def modifiedEulerPolyRat (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q q_α w : K) (hq : ‖q - 1‖ < 1) (hq_α : ‖1 - q_α‖ < Padic.expRadius p)
    (hw : ‖w - 1‖ < 1) (n : ℕ) (x : ℚ) (hx : ‖(x : K)‖ * ‖1 - q_α‖ < Padic.expRadius p) : K :=
  PadicInt.fermionicQIntegral p hp2 q hq
    ⟨fun ξ ↦ PadicInt.padicQPow p q hq (-ξ) * PadicInt.padicQPow p w hw ξ *
        Padic.qBracket q_α ((x : K) + algebraMap ℚ_[p] K (ξ : ℚ_[p])) ^ n,
      Continuous.mul
        ((PadicInt.padicQPow p q hq).continuous.comp continuous_neg |>.mul
          (PadicInt.padicQPow p w hw).continuous)
        ((show Continuous fun ξ : ℤ_[p] ↦
            Padic.qBracket q_α ((x : K) + algebraMap ℚ_[p] K (ξ : ℚ_[p])) from by
          have hc :=
            (Padic.contDiffOne_qBracket_affine (p := p) (K := K) hq_α hx norm_one.le).continuous
          simpa only [one_mul] using hc).pow n)⟩

/-- Modified Dirichlet's type of twisted $q$-Euler polynomial with weight $\alpha$ via the
fermionic $p$-adic $q$-integral over $X_d$:
$\widetilde{E}_{n,q}^{(\alpha,w)}(x \mid \chi) =
\int_{X_d} q^{-\xi} \chi(\xi) w^\xi [x + \xi]_{q_\alpha}^n \, d\mu_{-q}(\xi)$. -/
noncomputable def modifiedDirichletEulerPoly (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {d : ℕ} (hd : Odd d) (χ : DirichletCharacter K d) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖q_α - 1‖ < 1) (hw : ‖w - 1‖ < 1) (n : ℕ) (x : ℤ_[p]) : K :=
  fermionicQIntegralXd p d hp2 hd q hq
    ⟨fun ξ ↦ PadicInt.padicQPow p q hq (-ξ.toPadicInt) * χ ξ.toZMod *
        PadicInt.padicQPow p w hw ξ.toPadicInt *
        PadicInt.padicQBracket p q_α hq_α (x + ξ.toPadicInt) ^ n,
      by fun_prop⟩

/-- Modified Dirichlet's type of twisted $q$-Euler number with weight $\alpha$:
$\widetilde{E}_{n,q}^{(\alpha,w)}(\chi) = \widetilde{E}_{n,q}^{(\alpha,w)}(0 \mid \chi)$. -/
noncomputable def modifiedDirichletEulerNumber (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {d : ℕ} (hd : Odd d) (χ : DirichletCharacter K d) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖q_α - 1‖ < 1) (hw : ‖w - 1‖ < 1) (n : ℕ) : K :=
  modifiedDirichletEulerPoly p hp2 hd χ q q_α w hq hq_α hw n 0

/-- Rational generating-series closed form for $\widetilde{E}_{n,q}^{(\alpha,w)}(x \mid \chi)$
over a complete `ℚ_[p]`-Banach field `K`:
$\frac{1 + q}{(1 - q_\alpha)^n} \sum_{l=0}^{d-1} (-1)^l w^l \chi(l)
\sum_{k=0}^n \binom{n}{k} (-1)^k \frac{q_\alpha^{k(x+l)}}{q_\alpha^{kd} w^d + 1}$. -/
noncomputable def modifiedDirichletEulerClosedForm (p : ℕ) [Fact p.Prime] {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {d : ℕ}
    (χ : DirichletCharacter K d) (q q_α w : K) (hq_α : ‖q_α - 1‖ < 1) (n : ℕ) (x : ℤ_[p]) : K :=
  ((1 + q) / (1 - q_α) ^ n) * ∑ l ∈ Finset.range d, (-1 : K) ^ l * w ^ l * χ l *
    ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : K) * (-1 : K) ^ k * PadicInt.padicQPow p q_α hq_α (k * x) *
        q_α ^ (k * l)) / (q_α ^ (k * d) * w ^ d + 1)

/-- Definitional unfolding of `modifiedDirichletEulerClosedForm`. -/
theorem modifiedDirichletEulerClosedForm_def (p : ℕ) [Fact p.Prime] {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {d : ℕ}
    (χ : DirichletCharacter K d) (q q_α w : K) (hq_α : ‖q_α - 1‖ < 1) (n : ℕ) (x : ℤ_[p]) :
    modifiedDirichletEulerClosedForm p χ q q_α w hq_α n x =
      ((1 + q) / (1 - q_α) ^ n) * ∑ l ∈ Finset.range d, (-1 : K) ^ l * w ^ l * χ l *
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : K) * (-1 : K) ^ k * PadicInt.padicQPow p q_α hq_α (k * x) *
            q_α ^ (k * l)) / (q_α ^ (k * d) * w ^ d + 1) := by rfl

private lemma padicQPow_mul_base {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {u v : K} (hu : ‖u - 1‖ < 1)
    (hv : ‖v - 1‖ < 1) (huv : ‖u * v - 1‖ < 1) (x : ℤ_[p]) :
    PadicInt.padicQPow p (u * v) huv x =
      PadicInt.padicQPow p u hu x * PadicInt.padicQPow p v hv x :=
  congrFun (PadicInt.denseRange_natCast.equalizer
    (PadicInt.padicQPow p (u * v) huv).continuous
    ((PadicInt.padicQPow p u hu).continuous.mul (PadicInt.padicQPow p v hv).continuous)
    (funext fun n ↦ by dsimp only [Function.comp_apply]; simp [mul_pow])) x

section ModifiedEulerProps

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Definitional unfolding of `modifiedEulerPoly`. -/
theorem modifiedEulerPoly_def (hp2 : p ≠ 2) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖q_α - 1‖ < 1) (hw : ‖w - 1‖ < 1) (n : ℕ) (x : ℤ_[p]) :
    modifiedEulerPoly p hp2 q q_α w hq hq_α hw n x =
      PadicInt.fermionicQIntegral p hp2 q hq
        ⟨fun ξ ↦ PadicInt.padicQPow p q hq (-ξ) * PadicInt.padicQPow p w hw ξ *
            PadicInt.padicQBracket p q_α hq_α (x + ξ) ^ n,
          by fun_prop⟩ := by rfl

/-- Definitional unfolding of `modifiedEulerNumber`. -/
theorem modifiedEulerNumber_def (hp2 : p ≠ 2) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖q_α - 1‖ < 1) (hw : ‖w - 1‖ < 1) (n : ℕ) :
    modifiedEulerNumber p hp2 q q_α w hq hq_α hw n =
      modifiedEulerPoly p hp2 q q_α w hq hq_α hw n 0 := by rfl

/-- Uniform norm bound `‖modifiedEulerPoly ... n x‖ ≤ 1` for `x ∈ ℤ_[p]`. -/
theorem norm_modifiedEulerPoly_le_one (hp2 : p ≠ 2) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖q_α - 1‖ < 1) (hw : ‖w - 1‖ < 1) (n : ℕ) (x : ℤ_[p]) :
    ‖modifiedEulerPoly p hp2 q q_α w hq hq_α hw n x‖ ≤ 1 := by
  rw [modifiedEulerPoly_def]
  refine (PadicInt.norm_fermionicQIntegral_le hp2 hq _).trans ?_
  rw [ContinuousMap.norm_le _ zero_le_one]
  intro ξ
  rw [ContinuousMap.coe_mk, norm_mul, norm_mul, norm_pow, norm_padicQPow_eq_one hq,
    norm_padicQPow_eq_one hw, one_mul, one_mul]
  exact pow_le_one₀ (norm_nonneg _) (norm_padicQBracket_le_one hq_α _)

/-- Uniform norm bound `‖modifiedEulerNumber ... n‖ ≤ 1`. -/
theorem norm_modifiedEulerNumber_le_one (hp2 : p ≠ 2) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖q_α - 1‖ < 1) (hw : ‖w - 1‖ < 1) (n : ℕ) :
    ‖modifiedEulerNumber p hp2 q q_α w hq hq_α hw n‖ ≤ 1 :=
  norm_modifiedEulerPoly_le_one hp2 q q_α w hq hq_α hw n 0

/-- Definitional unfolding of `modifiedEulerPolyRat`. -/
theorem modifiedEulerPolyRat_def (hp2 : p ≠ 2) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖1 - q_α‖ < Padic.expRadius p) (hw : ‖w - 1‖ < 1) (n : ℕ) (x : ℚ)
    (hx : ‖(x : K)‖ * ‖1 - q_α‖ < Padic.expRadius p) :
    modifiedEulerPolyRat p hp2 q q_α w hq hq_α hw n x hx =
      PadicInt.fermionicQIntegral p hp2 q hq
        ⟨fun ξ ↦ PadicInt.padicQPow p q hq (-ξ) * PadicInt.padicQPow p w hw ξ *
            Padic.qBracket q_α ((x : K) + algebraMap ℚ_[p] K (ξ : ℚ_[p])) ^ n,
          Continuous.mul
            ((PadicInt.padicQPow p q hq).continuous.comp continuous_neg |>.mul
              (PadicInt.padicQPow p w hw).continuous)
            ((show Continuous fun ξ : ℤ_[p] ↦
                Padic.qBracket q_α ((x : K) + algebraMap ℚ_[p] K (ξ : ℚ_[p])) from by
              have hc := (Padic.contDiffOne_qBracket_affine
                (p := p) (K := K) hq_α hx norm_one.le).continuous
              simpa only [one_mul] using hc).pow n)⟩ := by rfl

/-- On integers `m : ℤ`, `modifiedEulerPolyRat` agrees with `modifiedEulerPoly`. -/
theorem modifiedEulerPolyRat_intCast (hp2 : p ≠ 2) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖1 - q_α‖ < Padic.expRadius p) (hw : ‖w - 1‖ < 1) (n : ℕ) (m : ℤ) :
    modifiedEulerPolyRat p hp2 q q_α w hq hq_α hw n (m : ℚ)
        (by
          rw [Rat.cast_intCast]
          calc ‖(m : K)‖ * ‖1 - q_α‖ ≤ 1 * ‖1 - q_α‖ :=
                mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_intCast_le_one K m)
                  (norm_nonneg _)
            _ < Padic.expRadius p := by simpa using hq_α) =
      modifiedEulerPoly p hp2 q q_α w hq
        (by rw [norm_sub_rev]; exact hq_α.trans Padic.expRadius_lt_one) hw n (m : ℤ_[p]) := by
  rw [modifiedEulerPolyRat_def, modifiedEulerPoly_def]
  congr 1
  ext ξ
  simp only [ContinuousMap.coe_mk, Rat.cast_intCast]
  congr 2
  have h1 : (m : K) + algebraMap ℚ_[p] K (ξ : ℚ_[p]) =
      algebraMap ℚ_[p] K (((m : ℤ_[p]) + ξ : ℤ_[p]) : ℚ_[p]) := by
    simp [PadicInt.coe_add, PadicInt.coe_intCast]
  rw [h1, Padic.qBracket_eq_padicQBracket hq_α]

/-- Definitional unfolding of `modifiedDirichletEulerPoly`. -/
theorem modifiedDirichletEulerPoly_def (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) (q q_α w : K) (hq : ‖q - 1‖ < 1) (hq_α : ‖q_α - 1‖ < 1)
    (hw : ‖w - 1‖ < 1) (n : ℕ) (x : ℤ_[p]) :
    modifiedDirichletEulerPoly p hp2 hd χ q q_α w hq hq_α hw n x =
      fermionicQIntegralXd p d hp2 hd q hq
        ⟨fun ξ ↦ PadicInt.padicQPow p q hq (-ξ.toPadicInt) * χ ξ.toZMod *
            PadicInt.padicQPow p w hw ξ.toPadicInt *
            PadicInt.padicQBracket p q_α hq_α (x + ξ.toPadicInt) ^ n,
          by fun_prop⟩ := by rfl

/-- Definitional unfolding of `modifiedDirichletEulerNumber`. -/
theorem modifiedDirichletEulerNumber_def (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) (q q_α w : K) (hq : ‖q - 1‖ < 1) (hq_α : ‖q_α - 1‖ < 1)
    (hw : ‖w - 1‖ < 1) (n : ℕ) :
    modifiedDirichletEulerNumber p hp2 hd χ q q_α w hq hq_α hw n =
      modifiedDirichletEulerPoly p hp2 hd χ q q_α w hq hq_α hw n 0 := by rfl

/-- For `d = 1` and `χ = 1`, `modifiedDirichletEulerPoly` reduces to `modifiedEulerPoly`. -/
theorem modifiedDirichletEulerPoly_one_eq (hp2 : p ≠ 2) (q q_α w : K) (hq : ‖q - 1‖ < 1)
    (hq_α : ‖q_α - 1‖ < 1) (hw : ‖w - 1‖ < 1) (n : ℕ) (x : ℤ_[p]) :
    modifiedDirichletEulerPoly p hp2 odd_one (1 : DirichletCharacter K 1) q q_α w hq hq_α hw n x =
      modifiedEulerPoly p hp2 q q_α w hq hq_α hw n x := by
  rw [modifiedDirichletEulerPoly_def, modifiedEulerPoly_def, ← fermionicQIntegralXd_one hp2 hq]
  congr 1
  ext ξ
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, MulChar.one_apply,
    isUnit_of_subsingleton, mul_one]

/-- Closed-form twisted character integral over $X_d$: for `‖q - 1‖ < 1`, `‖q_α - 1‖ < 1`, and
`‖w - 1‖ < 1`,
`∫_{X_d} χ(ξ) q^{-ξ} w^ξ q_α^{k ξ} dμ_{-q}(ξ) =
((1 + q) * ∑ l < d, (-1)^l q_α^{k l} w^l χ(l)) / (q_α^{k d} w^d + 1)`. -/
theorem fermionicQIntegralXd_character_twist (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) {q q_α w : K} (hq : ‖q - 1‖ < 1) (hq_α : ‖q_α - 1‖ < 1)
    (hw : ‖w - 1‖ < 1) (k : ℕ) :
    fermionicQIntegralXd p d hp2 hd q hq
        ⟨fun ξ ↦ χ ξ.toZMod * PadicInt.padicQPow p q hq (-ξ.toPadicInt) *
            PadicInt.padicQPow p w hw ξ.toPadicInt *
            PadicInt.padicQPow p q_α hq_α (k * ξ.toPadicInt),
          by fun_prop⟩ =
      ((1 + q) * ∑ l ∈ Finset.range d, (-1 : K) ^ l * q_α ^ (k * l) * w ^ l * χ l) /
        (q_α ^ (k * d) * w ^ d + 1) := by
  set c : K := q⁻¹ * w * q_α ^ k
  have hq_inv : ‖q⁻¹ - 1‖ < 1 := PadicInt.norm_inv_sub_one_lt_one hq
  have hqw : ‖q⁻¹ * w - 1‖ < 1 := PadicInt.norm_mul_sub_one_lt_one hq_inv hw
  have hq_αk : ‖q_α ^ k - 1‖ < 1 := by
    simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq_α k
  have hc : ‖c - 1‖ < 1 := PadicInt.norm_mul_sub_one_lt_one hqw hq_αk
  have hq0 : q ≠ 0 := PadicInt.ne_zero_of_norm_sub_one_lt_one hq
  have hfn : (⟨fun ξ ↦ χ ξ.toZMod * PadicInt.padicQPow p q hq (-ξ.toPadicInt) *
        PadicInt.padicQPow p w hw ξ.toPadicInt *
        PadicInt.padicQPow p q_α hq_α (k * ξ.toPadicInt), by fun_prop⟩ : C(Xd p d, K)) =
      ⟨fun ξ ↦ χ ξ.toZMod * PadicInt.padicQPow p c hc ξ.toPadicInt, by fun_prop⟩ := by
    ext ξ
    simp only [ContinuousMap.coe_mk]
    have h1 : PadicInt.padicQPow p c hc ξ.toPadicInt =
        PadicInt.padicQPow p q⁻¹ hq_inv ξ.toPadicInt * PadicInt.padicQPow p w hw ξ.toPadicInt *
          PadicInt.padicQPow p (q_α ^ k) hq_αk ξ.toPadicInt := by
      rw [padicQPow_mul_base hqw hq_αk hc, padicQPow_mul_base hq_inv hw hqw]
    have h2 : PadicInt.padicQPow p (q_α ^ k) hq_αk ξ.toPadicInt =
        PadicInt.padicQPow p q_α hq_α (k * ξ.toPadicInt) := by
      simpa only [zpow_natCast, Int.cast_natCast] using
        PadicInt.padicQPow_zpow_left hq_α (k : ℤ) (hm := by simpa using hq_αk) ξ.toPadicInt
    rw [h1, h2, PadicInt.padicQPow_inv hq, ← PadicInt.padicQPow_neg]
    ring
  rw [hfn, fermionicQIntegralXd_padicQPow_mul_char hp2 hd χ hq hc]
  have hcd : q ^ d * c ^ d = q_α ^ (k * d) * w ^ d := by
    simp only [c, mul_pow, inv_pow]
    rw [← pow_mul, mul_comm k d]
    calc q ^ d * ((q ^ d)⁻¹ * w ^ d * q_α ^ (d * k))
        = (q ^ d * (q ^ d)⁻¹) * (q_α ^ (d * k) * w ^ d) := by ring
      _ = q_α ^ (d * k) * w ^ d := by rw [mul_inv_cancel₀ (pow_ne_zero d hq0), one_mul]
  rw [hcd, add_comm 1 (q_α ^ (k * d) * w ^ d), div_mul_eq_mul_div]
  congr 2
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [c, neg_eq_neg_one_mul q, mul_pow, inv_pow, ← pow_mul]
  calc (-1 : K) ^ l * q ^ l * ((q ^ l)⁻¹ * w ^ l * q_α ^ (k * l)) * χ l
      = (q ^ l * (q ^ l)⁻¹) * ((-1 : K) ^ l * q_α ^ (k * l) * w ^ l * χ l) := by
        rw [mul_comm k l]; ring
    _ = (-1 : K) ^ l * q_α ^ (k * l) * w ^ l * χ l := by
        rw [mul_inv_cancel₀ (pow_ne_zero l hq0), one_mul]

/-- Closed-form rational evaluation of `modifiedDirichletEulerPoly` for `q_α ≠ 1`:
$\widetilde{E}_{n,q}^{(\alpha,w)}(x \mid \chi) =
\frac{1 + q}{(1 - q_\alpha)^n} \sum_{l=0}^{d-1} (-1)^l w^l \chi(l)
\sum_{k=0}^n \binom{n}{k} (-1)^k \frac{q_\alpha^{k(x+l)}}{q_\alpha^{kd} w^d + 1}$. -/
theorem modifiedDirichletEulerPoly_eq_closed_form (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) {q q_α w : K} (hq : ‖q - 1‖ < 1) (hq_α : ‖q_α - 1‖ < 1)
    (hq_α1 : q_α ≠ 1) (hw : ‖w - 1‖ < 1) (n : ℕ) (x : ℤ_[p]) :
    modifiedDirichletEulerPoly p hp2 hd χ q q_α w hq hq_α hw n x =
      ((1 + q) / (1 - q_α) ^ n) * ∑ l ∈ Finset.range d, (-1 : K) ^ l * w ^ l * χ l *
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : K) * (-1 : K) ^ k * PadicInt.padicQPow p q_α hq_α (k * x) *
            q_α ^ (k * l)) / (q_α ^ (k * d) * w ^ d + 1) := by
  have h1q : 1 - q_α ≠ 0 := sub_ne_zero.mpr (Ne.symm hq_α1)
  have h1qn : (1 - q_α) ^ n ≠ 0 := pow_ne_zero n h1q
  rw [modifiedDirichletEulerPoly_def]
  apply mul_left_cancel₀ h1qn
  rw [← mul_assoc, mul_div_cancel₀ _ h1qn, ← smul_eq_mul, ← map_smul]
  have hpow : ∀ ξ : ℤ_[p], (1 - q_α) ^ n * PadicInt.padicQBracket p q_α hq_α (x + ξ) ^ n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * (-1 : K) ^ k *
        PadicInt.padicQPow p q_α hq_α (k * x) * PadicInt.padicQPow p q_α hq_α (k * ξ) := by
    intro ξ
    rw [← mul_pow, PadicInt.one_sub_mul_padicQBracket, PadicInt.padicQPow_add, sub_eq_add_neg]
    rw [add_comm 1 (-(PadicInt.padicQPow p q_α hq_α x * PadicInt.padicQPow p q_α hq_α ξ)),
      add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkp : ∀ y : ℤ_[p], PadicInt.padicQPow p q_α hq_α y ^ k =
        PadicInt.padicQPow p q_α hq_α (k * y) := fun y ↦ by
      have hkd : ‖q_α ^ k - 1‖ < 1 := by
        simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq_α k
      rw [← PadicInt.padicQPow_mul_exp hq_α k y (hn := hkd)]
      have hz := PadicInt.padicQPow_zpow_left hq_α (k : ℤ)
        (hm := by simpa only [zpow_natCast] using hkd) y
      simpa only [zpow_natCast, Int.cast_natCast] using hz
    rw [one_pow, mul_one, neg_pow, mul_pow, hkp x, hkp ξ]
    ring
  have hsum_fn : (1 - q_α) ^ n •
      (⟨fun ξ ↦ PadicInt.padicQPow p q hq (-ξ.toPadicInt) * χ ξ.toZMod *
          PadicInt.padicQPow p w hw ξ.toPadicInt *
          PadicInt.padicQBracket p q_α hq_α (x + ξ.toPadicInt) ^ n, by fun_prop⟩ :
        C(Xd p d, K)) =
      ∑ k ∈ Finset.range (n + 1), ((n.choose k : K) * (-1 : K) ^ k *
          PadicInt.padicQPow p q_α hq_α (k * x)) •
        (⟨fun ξ ↦ χ ξ.toZMod * PadicInt.padicQPow p q hq (-ξ.toPadicInt) *
            PadicInt.padicQPow p w hw ξ.toPadicInt *
            PadicInt.padicQPow p q_α hq_α (k * ξ.toPadicInt), by fun_prop⟩ : C(Xd p d, K)) := by
    ext ξ
    simp only [ContinuousMap.smul_apply, ContinuousMap.coe_mk, ContinuousMap.coe_sum,
      Finset.sum_apply, smul_eq_mul]
    rw [show PadicInt.padicQPow p q hq (-ξ.toPadicInt) * χ ξ.toZMod *
          PadicInt.padicQPow p w hw ξ.toPadicInt *
          PadicInt.padicQBracket p q_α hq_α (x + ξ.toPadicInt) ^ n =
        (PadicInt.padicQPow p q hq (-ξ.toPadicInt) * χ ξ.toZMod *
          PadicInt.padicQPow p w hw ξ.toPadicInt) *
          PadicInt.padicQBracket p q_α hq_α (x + ξ.toPadicInt) ^ n from rfl,
      mul_left_comm, hpow ξ.toPadicInt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum_fn, map_sum]
  simp only [map_smul, smul_eq_mul, fermionicQIntegralXd_character_twist hp2 hd χ hq hq_α hw,
    mul_div_assoc', Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (∑ i ∈ Finset.range d,
          (n.choose k : K) * (-1 : K) ^ k * PadicInt.padicQPow p q_α hq_α (k * x) *
            ((1 + q) * ((-1 : K) ^ i * q_α ^ (k * i) * w ^ i * χ i))) /
        (q_α ^ (k * d) * w ^ d + 1) =
      ∑ l ∈ Finset.range d,
        (1 + q) * ((-1 : K) ^ l * w ^ l * χ l *
          (((n.choose k : K) * (-1 : K) ^ k * PadicInt.padicQPow p q_α hq_α (k * x) *
            q_α ^ (k * l)) / (q_α ^ (k * d) * w ^ d + 1))) := fun k _ ↦ by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Witt's $p$-adic integral formula: for `q_α ≠ 1`, the rational generating-series closed form
`modifiedDirichletEulerClosedForm` equals the fermionic $q$-integral `modifiedDirichletEulerPoly`
over $X_d$. -/
theorem modifiedDirichletEulerPoly_eq_closedForm (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) {q q_α w : K} (hq : ‖q - 1‖ < 1) (hq_α : ‖q_α - 1‖ < 1)
    (hq_α1 : q_α ≠ 1) (hw : ‖w - 1‖ < 1) (n : ℕ) (x : ℤ_[p]) :
    modifiedDirichletEulerClosedForm p χ q q_α w hq_α n x =
      modifiedDirichletEulerPoly p hp2 hd χ q q_α w hq hq_α hw n x := by
  rw [modifiedDirichletEulerClosedForm_def,
    modifiedDirichletEulerPoly_eq_closed_form hp2 hd χ hq hq_α hq_α1 hw n x]

/-- Closed-form specialization for `modifiedEulerPoly` (`d = 1`, `χ = 1`, `q_α ≠ 1`). -/
theorem modifiedEulerPoly_eq_closed_form (hp2 : p ≠ 2) {q q_α w : K} (hq : ‖q - 1‖ < 1)
    (hq_α : ‖q_α - 1‖ < 1) (hq_α1 : q_α ≠ 1) (hw : ‖w - 1‖ < 1) (n : ℕ) (x : ℤ_[p]) :
    modifiedEulerPoly p hp2 q q_α w hq hq_α hw n x =
      ((1 + q) / (1 - q_α) ^ n) * ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : K) * (-1 : K) ^ k * PadicInt.padicQPow p q_α hq_α (k * x)) /
          (q_α ^ k * w + 1) := by
  rw [← modifiedDirichletEulerPoly_one_eq,
    modifiedDirichletEulerPoly_eq_closed_form hp2 odd_one 1 hq hq_α hq_α1 hw n x]
  have h10 : (1 : DirichletCharacter K 1) (0 : ZMod 1) = 1 :=
    MulChar.one_apply (isUnit_of_subsingleton (0 : ZMod 1))
  simp [Finset.mul_sum, h10]

end ModifiedEulerProps

end ModifiedEulerDefs

end Papers.arxiv_1201_5490
