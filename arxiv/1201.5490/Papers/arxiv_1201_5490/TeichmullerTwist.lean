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

public import PaperLib.NumberTheory.Padics.MoritaProduct
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_1201_5490.Defs
public import TauCeti.NumberTheory.Padics.RingHoms

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Teichmüller Character, Twisted Characters, and Washington's Disc (`arxiv-1201.5490`, §4)

This module constructs the $p$-adic character and analytic convergence foundations for Section 4
of Araci, Acikgoz, and Jolany (*p-adic interpolating function associated with modified Dirichlet's
type of twisted q-euler numbers and polynomials with weight alpha*, `arXiv:1201.5490v1`):

1. **Kummer / Teichmüller character $\omega$ and diamond projections**: defines `teichmullerChar`,
   `teichmullerCharZPow`, `padicDiamond`, and `padicQDiamond`, proving primitivity (`p ≠ 2`),
   order $p - 1$, unit norms, and the congruence $\langle a \rangle_{q^\alpha} \equiv 1 \pmod p$
   when $\lVert 1 - q_\alpha \rVert \le p^{-1}$ and $p \nmid a$.
2. **Twisted character $\chi_n = \chi \omega^{-n}$**: defines `twistedCharLevel`,
   `twistedConductor`, and `twistedPrimitiveChar`, establishing odd conductor preservation,
   conductor divisibility, evaluation off multiples of $p$, and the criterion for $p$ to divide
   `F / twistedConductor`.
3. **Washington's disc $T$, uniform limit lemma, and binomial bound**: defines `washingtonRadius`
   and `washingtonDisc`, proves $1 < r_W(p)$ and $\mathbb{Z} \subset T$ for odd $p$, establishes
   Washington's power-series limit lemma on $T$ (both the paper's exact single-cutoff form
   including $j = 0$ and the ultrametric termwise corollary), and proves the ultrametric binomial
   bound `norm_ringChoose_le`.

## Main declarations

* `Papers.arxiv_1201_5490.teichmullerChar`
* `Papers.arxiv_1201_5490.teichmullerCharZPow`
* `Papers.arxiv_1201_5490.conductor_teichmullerChar`
* `Papers.arxiv_1201_5490.isPrimitive_teichmullerChar`
* `Papers.arxiv_1201_5490.padicDiamond`
* `Papers.arxiv_1201_5490.padicQDiamond`
* `Papers.arxiv_1201_5490.norm_padicQDiamond_sub_one_le`
* `Papers.arxiv_1201_5490.twistedCharLevel`
* `Papers.arxiv_1201_5490.twistedConductor`
* `Papers.arxiv_1201_5490.twistedPrimitiveChar`
* `Papers.arxiv_1201_5490.isPrimitive_twistedPrimitiveChar`
* `Papers.arxiv_1201_5490.twistedPrimitiveChar_apply_of_not_dvd`
* `Papers.arxiv_1201_5490.coprime_and_dvd_div_of_twistedPrimitiveChar_ne_zero`
* `Papers.arxiv_1201_5490.washingtonRadius`
* `Papers.arxiv_1201_5490.washingtonDisc`
* `Papers.arxiv_1201_5490.tendsto_tsum_washingtonDisc`
* `Papers.arxiv_1201_5490.tendsto_tsum_washingtonDisc_of_norm_lt`
* `Papers.arxiv_1201_5490.norm_ringChoose_le`
* `Papers.arxiv_1201_5490.norm_ringChoose_neg_mul_pow_le`

## Source correspondence

* Section 4, lines 1202–1224 ($\omega$, $\langle a \rangle$, $\langle a \rangle_q$, congruence
  $\langle a \rangle \equiv 1 \pmod{p\mathbb{Z}_p}$): `teichmullerChar`, `teichmullerCharZPow`,
  `padicDiamond`, `padicQDiamond`, `norm_div_teichmullerChar_sub_one_le`,
  `norm_padicQDiamond_sub_one_le`
* Section 4, lines 1203–1209 and lines 1320–1321 ($\chi_n = \chi \omega^{-n}$, $(p, f_{\chi_n})
  = 1$, $f_{\chi_n} \mid F / p$): `twistedCharLevel`, `twistedConductor`, `twistedPrimitiveChar`,
  `isPrimitive_twistedPrimitiveChar`, `odd_twistedConductor`, `twistedConductor_dvd`,
  `twistedPrimitiveChar_apply_of_not_dvd`, `coprime_and_dvd_div_of_twistedPrimitiveChar_ne_zero`
* Section 4, lines 1225–1273 (Washington's disc $T$, uniform limit lemma, and binomial series):
  `washingtonRadius`, `washingtonDisc`, `tendsto_tsum_washingtonDisc`,
  `tendsto_tsum_washingtonDisc_of_norm_lt`, `norm_ringChoose_le`,
  `norm_ringChoose_neg_mul_pow_le`

## Formalization notes

* Standing odd-prime assumption: `p ≠ 2` is passed explicitly where needed for primitivity of
  $\omega$, $1 < r_W(p)$, and $\lVert 1 - q_\alpha \rVert \le p^{-1} < r_p$.
-/

public section

open Filter Topology

namespace Papers.arxiv_1201_5490

/-! ### 1. Kummer / Teichmüller character $\omega$ and diamond projections -/

section TeichmullerCharacter

/-- The $p$-adic Kummer / Teichmüller character $\omega$ of level $p$ valued in `K`. -/
noncomputable def teichmullerChar (p : ℕ) [Fact p.Prime] (K : Type*) [NormedField K]
    [NormedAlgebra ℚ_[p] K] : DirichletCharacter K p :=
  (ZMod.teichmullerChar p).ringHomComp (TauCeti.padicIntAlgebraMap p K)

/-- The integer power $\omega^m$ of the Kummer / Teichmüller character of level $p$ in `K`. -/
noncomputable def teichmullerCharZPow (p : ℕ) [Fact p.Prime] (K : Type*) [NormedField K]
    [NormedAlgebra ℚ_[p] K] (m : ℤ) : DirichletCharacter K p :=
  (teichmullerChar p K) ^ m

/-- Definitional unfolding of `teichmullerChar`. -/
theorem teichmullerChar_def (p : ℕ) [Fact p.Prime] (K : Type*) [NormedField K]
    [NormedAlgebra ℚ_[p] K] :
    teichmullerChar p K =
      (ZMod.teichmullerChar p).ringHomComp (TauCeti.padicIntAlgebraMap p K) := by
  rfl

/-- Definitional unfolding of `teichmullerCharZPow`. -/
theorem teichmullerCharZPow_def (p : ℕ) [Fact p.Prime] (K : Type*) [NormedField K]
    [NormedAlgebra ℚ_[p] K] (m : ℤ) :
    teichmullerCharZPow p K m = (teichmullerChar p K) ^ m := by rfl

/-- At exponent `1`, `teichmullerCharZPow` equals `teichmullerChar`. -/
@[simp] theorem teichmullerCharZPow_one (p : ℕ) [Fact p.Prime] (K : Type*) [NormedField K]
    [NormedAlgebra ℚ_[p] K] :
    teichmullerCharZPow p K 1 = teichmullerChar p K := by
  rw [teichmullerCharZPow_def, zpow_one]

/-- Unit evaluation of `teichmullerChar`. -/
@[simp] theorem teichmullerChar_unit (p : ℕ) [Fact p.Prime] (K : Type*) [NormedField K]
    [NormedAlgebra ℚ_[p] K] (u : (ZMod p)ˣ) :
    teichmullerChar p K (u : ZMod p) =
      TauCeti.padicIntAlgebraMap p K (ZMod.teichmullerChar p (u : ZMod p)) := by
  rw [teichmullerChar_def, MulChar.ringHomComp_apply]

/-- Unit evaluation of `teichmullerCharZPow`. -/
@[simp] theorem teichmullerCharZPow_unit (p : ℕ) [Fact p.Prime] (K : Type*) [NormedField K]
    [NormedAlgebra ℚ_[p] K] (m : ℤ) (u : (ZMod p)ˣ) :
    teichmullerCharZPow p K m (u : ZMod p) = (teichmullerChar p K (u : ZMod p)) ^ m := by
  rw [teichmullerCharZPow_def, MulChar.zpow_apply_coe, ← MulChar.coe_toUnitHom,
    ← MulChar.coe_toUnitHom, map_zpow, Units.val_zpow_eq_zpow_val]

/-- `teichmullerCharZPow p K m` equals `(teichmullerChar p K) ^ m` as Dirichlet characters. -/
theorem teichmullerCharZPow_eq_zpow (p : ℕ) [Fact p.Prime] (K : Type*) [NormedField K]
    [NormedAlgebra ℚ_[p] K] (m : ℤ) :
    teichmullerCharZPow p K m = (teichmullerChar p K) ^ m := by rfl

/-- `teichmullerChar p K` vanishes on multiples of `p`. -/
@[simp] theorem teichmullerChar_apply_eq_zero_of_dvd {p : ℕ} [hp : Fact p.Prime] (K : Type*)
    [NormedField K] [NormedAlgebra ℚ_[p] K] {a : ℕ} (ha : p ∣ a) :
    teichmullerChar p K a = 0 := by
  refine MulChar.map_nonunit _ ?_
  rw [ZMod.isUnit_iff_coprime]
  exact fun h ↦ hp.out.not_dvd_one (h.symm.dvd_of_dvd_mul_left (by simpa using ha))

/-- `teichmullerCharZPow p K m` vanishes on multiples of `p`. -/
@[simp] theorem teichmullerCharZPow_apply_eq_zero_of_dvd {p : ℕ} [hp : Fact p.Prime] (K : Type*)
    [NormedField K] [NormedAlgebra ℚ_[p] K] (m : ℤ) {a : ℕ} (ha : p ∣ a) :
    teichmullerCharZPow p K m a = 0 := by
  refine MulChar.map_nonunit _ ?_
  rw [ZMod.isUnit_iff_coprime]
  exact fun h ↦ hp.out.not_dvd_one (h.symm.dvd_of_dvd_mul_left (by simpa using ha))

/-- For `¬ p ∣ a`, `teichmullerCharZPow p K m a = (teichmullerChar p K a) ^ m`. -/
theorem teichmullerCharZPow_apply_of_not_dvd {p : ℕ} [hp : Fact p.Prime] (K : Type*)
    [NormedField K] [NormedAlgebra ℚ_[p] K] (m : ℤ) {a : ℕ} (ha : ¬ p ∣ a) :
    teichmullerCharZPow p K m a = (teichmullerChar p K a) ^ m := by
  have hu : IsUnit (a : ZMod p) :=
    (ZMod.isUnit_iff_coprime a p).mpr (hp.out.coprime_iff_not_dvd.mpr ha).symm
  rw [← hu.unit_spec, teichmullerCharZPow_unit]

/-- Specialization at `m = -(n : ℤ)` for `¬ p ∣ a`. -/
theorem teichmullerCharZPow_neg_apply_of_not_dvd {p : ℕ} [Fact p.Prime] (K : Type*)
    [NormedField K] [NormedAlgebra ℚ_[p] K] (n : ℕ) {a : ℕ} (ha : ¬ p ∣ a) :
    teichmullerCharZPow p K (-(n : ℤ)) a = (teichmullerChar p K a)⁻¹ ^ n := by
  rw [teichmullerCharZPow_apply_of_not_dvd K (-(n : ℤ)) ha, zpow_neg, zpow_natCast, inv_pow]

/-- Every value of `teichmullerChar` away from multiples of `p` satisfies `ω(a)^(p - 1) = 1`. -/
theorem teichmullerChar_pow_pred_eq_one {p : ℕ} [Fact p.Prime] (K : Type*) [NormedField K]
    [NormedAlgebra ℚ_[p] K] {a : ℕ} (ha : ¬ p ∣ a) :
    (teichmullerChar p K a) ^ (p - 1) = 1 := by
  have ha0 : (a : ZMod p) ≠ 0 := fun h ↦ ha ((ZMod.natCast_eq_zero_iff a p).mp h)
  rw [teichmullerChar_def, MulChar.ringHomComp_apply, ← map_pow,
    ZMod.teichmullerChar_pow_sub_one ha0, map_one]

/-- For `¬ p ∣ a`, `‖teichmullerChar p K a‖ = 1`. -/
theorem norm_teichmullerChar_eq_one {p : ℕ} [hp : Fact p.Prime] (K : Type*) [NormedField K]
    [NormedAlgebra ℚ_[p] K] {a : ℕ} (ha : ¬ p ∣ a) :
    ‖teichmullerChar p K a‖ = 1 := by
  have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
  have hpow : ‖teichmullerChar p K a‖ ^ (p - 1) = 1 ^ (p - 1) := by
    rw [← norm_pow, teichmullerChar_pow_pred_eq_one K ha, norm_one, one_pow]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hp1).mp hpow

/-- For `¬ p ∣ a`, `teichmullerChar p K a ≠ 0`. -/
theorem teichmullerChar_ne_zero {p : ℕ} [Fact p.Prime] (K : Type*) [NormedField K]
    [NormedAlgebra ℚ_[p] K] {a : ℕ} (ha : ¬ p ∣ a) :
    teichmullerChar p K a ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_teichmullerChar_eq_one K ha]; exact one_ne_zero)

/-- For odd `p`, `teichmullerChar p K` is nontrivial. -/
theorem teichmullerChar_ne_one {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (K : Type*)
    [NormedField K] [NormedAlgebra ℚ_[p] K] :
    teichmullerChar p K ≠ 1 := by
  rw [teichmullerChar_def, MulChar.ringHomComp_ne_one_iff
    (TauCeti.padicIntAlgebraMap_injective (p := p) (K := K))]
  intro h1
  have hord := ZMod.orderOf_teichmullerChar p
  rw [h1, orderOf_one] at hord
  have := hp.out.two_le
  omega

/-- For odd `p`, the conductor of `teichmullerChar p K` equals `p`. -/
theorem conductor_teichmullerChar {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (K : Type*)
    [NormedField K] [NormedAlgebra ℚ_[p] K] :
    (teichmullerChar p K).conductor = p := by
  have hdvd : (teichmullerChar p K).conductor ∣ p := (teichmullerChar p K).conductor_dvd_level
  rcases hp.out.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
  · exfalso
    exact teichmullerChar_ne_one hp2 K ((teichmullerChar p K).eq_one_iff_conductor_eq_one.mpr h1)
  · exact hp_eq

/-- For odd `p`, `teichmullerChar p K` is a primitive Dirichlet character modulo `p`. -/
theorem isPrimitive_teichmullerChar {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (K : Type*)
    [NormedField K] [NormedAlgebra ℚ_[p] K] :
    (teichmullerChar p K).IsPrimitive :=
  (DirichletCharacter.isPrimitive_def _).mpr (conductor_teichmullerChar hp2 K)

/-- For `¬ p ∣ a`, `(a : K) / ω(a)` satisfies `‖(a : K) / ω(a) - 1‖ ≤ p⁻¹`
($\langle a \rangle \equiv 1 \pmod{p\mathbb{Z}_p}$). -/
theorem norm_div_teichmullerChar_sub_one_le {p : ℕ} [Fact p.Prime] (K : Type*)
    [NormedField K] [NormedAlgebra ℚ_[p] K] {a : ℕ} (ha : ¬ p ∣ a) :
    ‖(a : K) / teichmullerChar p K a - 1‖ ≤ (p : ℝ)⁻¹ := by
  let ω₀ : ℤ_[p] := ZMod.teichmullerChar p (a : ZMod p)
  have hω : teichmullerChar p K a = TauCeti.padicIntAlgebraMap p K ω₀ := rfl
  have hmod : PadicInt.toZMod ((a : ℤ_[p]) - ω₀) = 0 := by
    rw [map_sub, map_natCast, ZMod.toZMod_teichmullerChar, sub_self]
  obtain ⟨c, hc⟩ := (PadicInt.toZMod_eq_zero_iff_dvd _).mp hmod
  have hdiff : (a : K) - teichmullerChar p K a =
      TauCeti.padicIntAlgebraMap p K (p : ℤ_[p]) * TauCeti.padicIntAlgebraMap p K c := by
    rw [← map_natCast (TauCeti.padicIntAlgebraMap p K) a, hω, ← map_sub, hc, map_mul]
  rw [div_sub_one (teichmullerChar_ne_zero K ha), norm_div, norm_teichmullerChar_eq_one K ha,
    div_one, hdiff, norm_mul, map_natCast, TauCeti.norm_natCast_eq_norm_padic (p := p),
    Padic.norm_p]
  exact mul_le_of_le_one_right (by positivity) (TauCeti.norm_padicIntAlgebraMap_le_one c)

/-- The classical $p$-adic diamond projection $\langle a \rangle = a / \omega(a)$. -/
noncomputable def padicDiamond (p : ℕ) [Fact p.Prime] (K : Type*) [NormedField K]
    [NormedAlgebra ℚ_[p] K] (a : ℕ) : K :=
  (a : K) / teichmullerChar p K a

/-- The $q$-deformed $p$-adic diamond projection $\langle a \rangle_{q^\alpha} = [a]_{q_\alpha} /
\omega(a)$. -/
noncomputable def padicQDiamond (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (q_α : K) (a : ℕ) : K :=
  Padic.qBracket q_α (a : K) / teichmullerChar p K a

/-- Definitional unfolding of `padicDiamond`. -/
theorem padicDiamond_def (p : ℕ) [Fact p.Prime] (K : Type*) [NormedField K]
    [NormedAlgebra ℚ_[p] K] (a : ℕ) :
    padicDiamond p K a = (a : K) / teichmullerChar p K a := by rfl

/-- Definitional unfolding of `padicQDiamond`. -/
theorem padicQDiamond_def (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (q_α : K) (a : ℕ) :
    padicQDiamond p q_α a = Padic.qBracket q_α (a : K) / teichmullerChar p K a := by rfl

/-- For `hp2 : p ≠ 2`, `‖1 - q_α‖ ≤ p⁻¹`, and `¬ p ∣ a`, the $q$-diamond projection satisfies
`‖padicQDiamond p q_α a - 1‖ ≤ p⁻¹`, `‖padicQDiamond p q_α a‖ = 1`, and
`padicQDiamond p q_α a ≠ 0`. -/
theorem norm_padicQDiamond_sub_one_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {q_α : K} (hq_α : ‖1 - q_α‖ ≤ (p : ℝ)⁻¹) {a : ℕ} (ha : ¬ p ∣ a) :
    ‖padicQDiamond p q_α a - 1‖ ≤ (p : ℝ)⁻¹ := by
  have hrad : ‖1 - q_α‖ < Padic.expRadius p := hq_α.trans_lt (Padic.inv_lt_expRadius hp2)
  have hω : teichmullerChar p K a ≠ 0 := teichmullerChar_ne_zero K ha
  have hqbr : Padic.qBracket q_α (a : K) = QAnalogue.qInt q_α a :=
    Padic.qBracket_natCast hrad a
  have hqbr_sub : ‖Padic.qBracket q_α (a : K) - (a : K)‖ ≤ (p : ℝ)⁻¹ := by
    rw [hqbr, QAnalogue.qInt_def]
    have ha_sum : (a : K) = ∑ _i ∈ Finset.range a, (1 : K) := by simp
    rw [ha_sum, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ ↦ ?_
    exact (TauCeti.norm_pow_sub_one_le_norm_sub_one
      (TauCeti.norm_eq_one_of_norm_one_sub_lt_one (hrad.trans Padic.expRadius_lt_one)).le i).trans
      (by simpa only [norm_sub_rev] using hq_α)
  rw [padicQDiamond_def,
    show Padic.qBracket q_α (a : K) / teichmullerChar p K a - 1 =
      (Padic.qBracket q_α (a : K) - (a : K)) / teichmullerChar p K a +
        ((a : K) / teichmullerChar p K a - 1) by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_div, norm_teichmullerChar_eq_one K ha, div_one]
    exact hqbr_sub
  · exact norm_div_teichmullerChar_sub_one_le K ha

/-- Unit norm `‖padicQDiamond p q_α a‖ = 1` under `‖1 - q_α‖ ≤ p⁻¹` and `¬ p ∣ a`. -/
theorem norm_padicQDiamond_eq_one {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {q_α : K} (hq_α : ‖1 - q_α‖ ≤ (p : ℝ)⁻¹) {a : ℕ} (ha : ¬ p ∣ a) :
    ‖padicQDiamond p q_α a‖ = 1 :=
  PadicInt.norm_eq_one_of_norm_sub_one_lt_one
    ((norm_padicQDiamond_sub_one_le hp2 hq_α ha).trans_lt
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)))

/-- Nonvanishing `padicQDiamond p q_α a ≠ 0` under `‖1 - q_α‖ ≤ p⁻¹` and `¬ p ∣ a`. -/
theorem padicQDiamond_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {q_α : K} (hq_α : ‖1 - q_α‖ ≤ (p : ℝ)⁻¹) {a : ℕ} (ha : ¬ p ∣ a) :
    padicQDiamond p q_α a ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_padicQDiamond_eq_one hp2 hq_α ha]; exact one_ne_zero)

end TeichmullerCharacter

/-! ### 2. Twisted character $\chi_n = \chi \omega^{-n}$ -/

section TwistedCharacter

/-- Level-`lcm f p` product character $\chi \omega^{-n}$ for `χ : DirichletCharacter K f`. -/
noncomputable def twistedCharLevel (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] {f : ℕ} (χ : DirichletCharacter K f) (n : ℕ) :
    DirichletCharacter K (Nat.lcm f p) :=
  DirichletCharacter.changeLevel (Nat.dvd_lcm_left f p) χ *
    DirichletCharacter.changeLevel (Nat.dvd_lcm_right f p) (teichmullerCharZPow p K (-(n : ℤ)))

/-- Conductor $f_{\chi_n}$ of the twisted character $\chi_n = \chi \omega^{-n}$. -/
noncomputable def twistedConductor (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] {f : ℕ} (χ : DirichletCharacter K f) (n : ℕ) : ℕ :=
  (twistedCharLevel p χ n).conductor

/-- Primitive character $\chi_n$ modulo `twistedConductor p χ n` associated to
$\chi \omega^{-n}$. -/
noncomputable def twistedPrimitiveChar (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] {f : ℕ} (χ : DirichletCharacter K f) (n : ℕ) :
    DirichletCharacter K (twistedConductor p χ n) :=
  (twistedCharLevel p χ n).primitiveCharacter

/-- Definitional unfolding of `twistedCharLevel`. -/
theorem twistedCharLevel_def (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] {f : ℕ} (χ : DirichletCharacter K f) (n : ℕ) :
    twistedCharLevel p χ n =
      DirichletCharacter.changeLevel (Nat.dvd_lcm_left f p) χ *
        DirichletCharacter.changeLevel (Nat.dvd_lcm_right f p)
          (teichmullerCharZPow p K (-(n : ℤ))) := by rfl

/-- Definitional unfolding of `twistedConductor`. -/
theorem twistedConductor_def (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] {f : ℕ} (χ : DirichletCharacter K f) (n : ℕ) :
    twistedConductor p χ n = (twistedCharLevel p χ n).conductor := by rfl

/-- Definitional unfolding of `twistedPrimitiveChar` on integers. -/
theorem twistedPrimitiveChar_def (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] {f : ℕ} (χ : DirichletCharacter K f) (n : ℕ) (a : ℤ) :
    twistedPrimitiveChar p χ n a = (twistedCharLevel p χ n).primitiveCharacter a := by rfl

/-- `twistedPrimitiveChar p χ n` is a primitive Dirichlet character. -/
theorem isPrimitive_twistedPrimitiveChar (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] {f : ℕ} (χ : DirichletCharacter K f) (n : ℕ) :
    (twistedPrimitiveChar p χ n).IsPrimitive := by
  simpa only [twistedPrimitiveChar, twistedConductor] using
    (twistedCharLevel p χ n).primitiveCharacter_isPrimitive

/-- For odd `p` and odd `f`, `twistedConductor p χ n` is odd. -/
theorem odd_twistedConductor {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] {f : ℕ} (hf : Odd f) (χ : DirichletCharacter K f) (n : ℕ) :
    Odd (twistedConductor p χ n) := by
  have hdvd : twistedConductor p χ n ∣ Nat.lcm f p :=
    (twistedCharLevel p χ n).conductor_dvd_level
  have hodd_lcm : Odd (Nat.lcm f p) := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h2_lcm
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp (h2_lcm.trans (Nat.lcm_dvd_mul f p)) with
      hf2 | hp_div
    · exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hf2)) hf
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp hp_div).symm
  exact hodd_lcm.of_dvd_nat hdvd

/-- If `f ∣ F` and `p ∣ F`, then `twistedConductor p χ n ∣ F`. -/
theorem twistedConductor_dvd {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] {f F : ℕ} (χ : DirichletCharacter K f) (n : ℕ)
    (hf : f ∣ F) (hpF : p ∣ F) :
    twistedConductor p χ n ∣ F :=
  ((twistedCharLevel p χ n).conductor_dvd_level).trans (Nat.lcm_dvd hf hpF)

private lemma mul_teichmullerCharZPow_eq_changeLevel {p : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] {f : ℕ} (χ : DirichletCharacter K f) (n : ℕ) :
    twistedCharLevel p χ n *
        DirichletCharacter.changeLevel (Nat.dvd_lcm_right f p) (teichmullerCharZPow p K (n : ℤ)) =
      DirichletCharacter.changeLevel (Nat.dvd_lcm_left f p) χ := by
  rw [twistedCharLevel_def, mul_assoc, ← map_mul, teichmullerCharZPow_eq_zpow,
    teichmullerCharZPow_eq_zpow, ← zpow_add, neg_add_cancel, zpow_zero, map_one, mul_one]

/-- When `χ` is primitive of level `f ≠ 0`, `twistedPrimitiveChar p χ n a` agrees with
`χ a * (teichmullerChar p K a)⁻¹ ^ n` for every `a : ℕ` with `¬ p ∣ a`. -/
theorem twistedPrimitiveChar_apply_of_not_dvd {p : ℕ} [hp : Fact p.Prime] {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] {f : ℕ} [NeZero f] (χ : DirichletCharacter K f)
    (hχ : χ.IsPrimitive) (n : ℕ) {a : ℕ} (ha : ¬ p ∣ a) :
    twistedPrimitiveChar p χ n a = χ a * (teichmullerChar p K a)⁻¹ ^ n := by
  set d_n := twistedConductor p χ n
  have hNeLcm : NeZero (Nat.lcm f p) :=
    ⟨Nat.lcm_ne_zero (NeZero.ne f) hp.out.ne_zero⟩
  have hdp : d_n ∣ Nat.lcm f p := (twistedCharLevel p χ n).conductor_dvd_level
  by_cases ha_dn : IsCoprime (a : ℤ) d_n
  · by_cases ha_f : IsCoprime (a : ℤ) f
    · have ha_p : IsCoprime (a : ℤ) p := by
        have hcop : Nat.Coprime a p := (hp.out.coprime_iff_not_dvd.mpr ha).symm
        exact_mod_cast hcop
      have ha_lcm : IsCoprime (a : ℤ) (Nat.lcm f p : ℕ) := by
        have h1 : Nat.Coprime a f := by exact_mod_cast ha_f
        have h2 : Nat.Coprime a p := by exact_mod_cast ha_p
        exact_mod_cast (h1.mul_right h2).coprime_dvd_right (Nat.lcm_dvd_mul f p)
      have hprim_a : twistedPrimitiveChar p χ n (a : ℤ) = twistedCharLevel p χ n (a : ℤ) := by
        rw [twistedPrimitiveChar_def]
        exact (twistedCharLevel p χ n).primitiveCharacter_apply_of_isCoprime ha_lcm
      have hL := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ (Nat.dvd_lcm_left f p) ha_lcm
      have hR := DirichletCharacter.changeLevel_eq_cast_of_dvd'
        (teichmullerCharZPow p K (-(n : ℤ))) (Nat.dvd_lcm_right f p) ha_lcm
      simp only [Int.cast_natCast] at hprim_a hL hR
      rw [hprim_a, twistedCharLevel_def, MulChar.mul_apply, hL, hR,
        teichmullerCharZPow_neg_apply_of_not_dvd K n ha]
    · exfalso
      have hnot_unit : ¬ IsUnit (a : ZMod f) := by
        rw [← Int.cast_natCast a, ZMod.isUnit_intCast_iff_isCoprime]
        exact fun hc ↦ ha_f hc.symm
      rw [ZMod.isUnit_iff_coprime] at hnot_unit
      have hgcd_gt : 1 < Nat.gcd a f := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
        ⟨Nat.gcd_ne_zero_right (NeZero.ne f), hnot_unit⟩
      obtain ⟨ℓ, hℓ_prime, hℓ_dvd⟩ := Nat.exists_prime_and_dvd hgcd_gt.ne'
      have hℓ_a : ℓ ∣ a := hℓ_dvd.trans (Nat.gcd_dvd_left a f)
      have hℓ_f : ℓ ∣ f := hℓ_dvd.trans (Nat.gcd_dvd_right a f)
      have hℓ_nep : ℓ ≠ p := by
        rintro rfl
        exact ha hℓ_a
      have hf_dvd_lcm : f ∣ Nat.lcm d_n p := by
        have hcond : (DirichletCharacter.changeLevel (Nat.dvd_lcm_left f p) χ).conductor = f := by
          rw [DirichletCharacter.conductor_changeLevel,
            (DirichletCharacter.isPrimitive_def _).mp hχ]
        rw [← hcond, ← mul_teichmullerCharZPow_eq_changeLevel χ n]
        refine (DirichletCharacter.conductor_mul_dvd_lcm_conductor _ _).trans ?_
        refine Nat.lcm_dvd ?_ ?_
        · exact dvd_trans (dvd_refl d_n) (Nat.dvd_lcm_left d_n p)
        · refine dvd_trans ?_ (Nat.dvd_lcm_right d_n p)
          rw [DirichletCharacter.conductor_changeLevel]
          exact (teichmullerCharZPow p K (n : ℤ)).conductor_dvd_level
      have hℓ_lcm : ℓ ∣ Nat.lcm d_n p := hℓ_f.trans hf_dvd_lcm
      have hℓ_dn : ℓ ∣ d_n := by
        rcases hℓ_prime.dvd_mul.mp (hℓ_lcm.trans (Nat.lcm_dvd_mul d_n p)) with hdn | hpℓ
        · exact hdn
        · exfalso; exact hℓ_nep ((Nat.prime_dvd_prime_iff_eq hℓ_prime hp.out).mp hpℓ)
      have hcop_a_dn : Nat.Coprime a d_n := by exact_mod_cast ha_dn
      rw [Nat.Coprime] at hcop_a_dn
      exact hℓ_prime.not_dvd_one (hcop_a_dn ▸ Nat.dvd_gcd hℓ_a hℓ_dn)
  · have hχ_dn0 : twistedPrimitiveChar p χ n a = 0 := by
      rw [← Int.cast_natCast a, DirichletCharacter.apply_eq_zero_iff]
      exact ha_dn
    have ha_lcm_not : ¬ IsCoprime (a : ℤ) (Nat.lcm f p : ℕ) := by
      intro hc
      exact ha_dn (hc.of_isCoprime_of_dvd_right (Int.ofNat_dvd.mpr hdp))
    have ha_f_not : ¬ IsCoprime (a : ℤ) f := by
      intro haf
      have hap : IsCoprime (a : ℤ) p := by
        exact_mod_cast (hp.out.coprime_iff_not_dvd.mpr ha).symm
      have h1 : Nat.Coprime a f := by exact_mod_cast haf
      have h2 : Nat.Coprime a p := by exact_mod_cast hap
      exact ha_lcm_not
        (by exact_mod_cast (h1.mul_right h2).coprime_dvd_right (Nat.lcm_dvd_mul f p))
    have hχ0 : χ a = 0 := by
      rw [← Int.cast_natCast a, DirichletCharacter.apply_eq_zero_iff]
      exact ha_f_not
    rw [hχ_dn0, hχ0, zero_mul]

/-- If `twistedPrimitiveChar p χ n p ≠ 0`, then `Nat.Coprime p (twistedConductor p χ n)`, and for
any `F` with `f ∣ F` and `p ∣ F`, `twistedConductor p χ n ∣ (F / p)`. -/
theorem coprime_and_dvd_div_of_twistedPrimitiveChar_ne_zero {p : ℕ} [hp : Fact p.Prime]
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] {f : ℕ} (χ : DirichletCharacter K f)
    (n : ℕ) (hne : twistedPrimitiveChar p χ n p ≠ 0) :
    Nat.Coprime p (twistedConductor p χ n) ∧
      ∀ {F : ℕ}, f ∣ F → p ∣ F → twistedConductor p χ n ∣ (F / p) := by
  have hcop_int : IsCoprime (p : ℤ) (twistedConductor p χ n : ℤ) :=
    (DirichletCharacter.apply_ne_zero_iff (twistedPrimitiveChar p χ n) p).mp
      (by simpa only [Int.cast_natCast] using hne)
  have hcop : Nat.Coprime p (twistedConductor p χ n) := by exact_mod_cast hcop_int
  refine ⟨hcop, fun {F} hf hpF ↦ ?_⟩
  rcases hpF with ⟨k, rfl⟩
  rw [Nat.mul_div_cancel_left k hp.out.pos]
  exact hcop.symm.dvd_of_dvd_mul_left (twistedConductor_dvd χ n hf (dvd_mul_right p k))

end TwistedCharacter

/-! ### 3. Washington's disc $T$, uniform limit lemma, and binomial bound -/

section WashingtonDisc

/-- Washington's convergence radius $p^{-(2 - p)/(p - 1)} = p \cdot r_p$. -/
noncomputable def washingtonRadius (p : ℕ) : ℝ :=
  (p : ℝ) ^ (-((2 - (p : ℝ)) / ((p : ℝ) - 1)))

/-- Definitional unfolding of `washingtonRadius`. -/
theorem washingtonRadius_def (p : ℕ) :
    washingtonRadius p = (p : ℝ) ^ (-((2 - (p : ℝ)) / ((p : ℝ) - 1))) := by rfl

/-- Washington's convergence disc
$T = \{s \in K \mid \lVert s \rVert < p^{-(2 - p)/(p - 1)}\}$. -/
def washingtonDisc (p : ℕ) (K : Type*) [NormedField K] : Set K :=
  {s : K | ‖s‖ < washingtonRadius p}

/-- Definitional unfolding of `washingtonDisc`. -/
theorem washingtonDisc_def (p : ℕ) (K : Type*) [NormedField K] :
    washingtonDisc p K = {s : K | ‖s‖ < washingtonRadius p} := by rfl

/-- Membership characterization for `washingtonDisc`. -/
@[simp] theorem mem_washingtonDisc_iff (p : ℕ) (K : Type*) [NormedField K] (s : K) :
    s ∈ washingtonDisc p K ↔ ‖s‖ < washingtonRadius p := Iff.rfl

/-- `washingtonRadius p = (p : ℝ) * Padic.expRadius p` for every prime `p`. -/
theorem washingtonRadius_eq_mul_expRadius (p : ℕ) [hp : Fact p.Prime] :
    washingtonRadius p = (p : ℝ) * Padic.expRadius p := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < p := by positivity
  rw [washingtonRadius_def, Padic.expRadius_def]
  conv_rhs => lhs; rw [← Real.rpow_one (p : ℝ)]
  rw [← Real.rpow_add hp_pos]
  congr 1
  have hne : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
  field_simp [hne]
  ring

/-- `0 < washingtonRadius p` for every prime `p`. -/
theorem washingtonRadius_pos (p : ℕ) [Fact p.Prime] : 0 < washingtonRadius p := by
  rw [washingtonRadius_eq_mul_expRadius]
  exact mul_pos (by exact_mod_cast (Fact.out : p.Prime).pos) Padic.expRadius_pos

/-- For every odd prime `p ≠ 2`, `1 < washingtonRadius p`. -/
theorem one_lt_washingtonRadius {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    1 < washingtonRadius p := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp3 : (3 : ℝ) ≤ p := by have := hp.out.two_le; exact_mod_cast (by omega : 3 ≤ p)
  rw [washingtonRadius_def]
  refine Real.one_lt_rpow hp1 ?_
  rw [neg_pos, div_neg_iff]
  right
  exact ⟨by linarith, by linarith⟩

/-- Every integer `m : ℤ` belongs to `washingtonDisc p K` when `p ≠ 2` and `K` is ultrametric. -/
theorem intCast_mem_washingtonDisc {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (K : Type*)
    [NormedField K] [IsUltrametricDist K] (m : ℤ) :
    (m : K) ∈ washingtonDisc p K :=
  (IsUltrametricDist.norm_intCast_le_one K m).trans_lt (one_lt_washingtonRadius hp2)

/-- Washington's uniform power-series limit lemma on $T$ (`main.tex`, Section 4, lines 1226–1264):
given power series $A_j(s) = \sum_{n=0}^\infty a_{j,n} s^n$ indexed by $j = 0, 1, 2, \dots$
converging on $T$, if (1) $a_{j,n} \to a_{0,n}$ as $j \to \infty$ for every $n$ and (2) for each
$s \in T$ and $\varepsilon > 0$ there exists $n_0$ such that
$\lVert \sum_{n \ge n_0} a_{j,n} s^n \rVert < \varepsilon$ for all $j$ (including $j = 0$), then
$A_j(s) \to A_0(s)$ as $j \to \infty$ for all $s \in T$. -/
theorem tendsto_tsum_washingtonDisc {p : ℕ} {K : Type*} [NormedField K]
    (a : ℕ → ℕ → K)
    (hlim : ∀ n : ℕ, Tendsto (fun j : ℕ ↦ a j n) atTop (𝓝 (a 0 n)))
    (hsum : ∀ (j : ℕ) (s : K), s ∈ washingtonDisc p K → Summable fun n : ℕ ↦ a j n * s ^ n)
    (htail : ∀ s ∈ washingtonDisc p K, ∀ ε > 0, ∃ n₀ : ℕ, ∀ j : ℕ,
      ‖∑' k : ℕ, a j (k + n₀) * s ^ (k + n₀)‖ < ε) :
    ∀ s ∈ washingtonDisc p K,
      Tendsto (fun j : ℕ ↦ ∑' n : ℕ, a j n * s ^ n) atTop (𝓝 (∑' n : ℕ, a 0 n * s ^ n)) := by
  intro s hs
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨n₀, hn₀⟩ := htail s hs (ε / 3) hε3
  have hsum_lim : Tendsto (fun j : ℕ ↦ ∑ n ∈ Finset.range n₀, a j n * s ^ n) atTop
      (𝓝 (∑ n ∈ Finset.range n₀, a 0 n * s ^ n)) :=
    tendsto_finsetSum _ fun n _ ↦ (hlim n).mul tendsto_const_nhds
  rw [Metric.tendsto_nhds] at hsum_lim
  filter_upwards [hsum_lim (ε / 3) hε3] with j hj
  have hsplit_j : ∑' n : ℕ, a j n * s ^ n =
      (∑ n ∈ Finset.range n₀, a j n * s ^ n) + ∑' k : ℕ, a j (k + n₀) * s ^ (k + n₀) :=
    ((hsum j s hs).sum_add_tsum_nat_add n₀).symm
  have hsplit₀ : ∑' n : ℕ, a 0 n * s ^ n =
      (∑ n ∈ Finset.range n₀, a 0 n * s ^ n) + ∑' k : ℕ, a 0 (k + n₀) * s ^ (k + n₀) :=
    ((hsum 0 s hs).sum_add_tsum_nat_add n₀).symm
  have htail_j : ‖∑' k : ℕ, a j (k + n₀) * s ^ (k + n₀)‖ < ε / 3 := hn₀ j
  have htail_0 : ‖∑' k : ℕ, a 0 (k + n₀) * s ^ (k + n₀)‖ < ε / 3 := hn₀ 0
  rw [dist_eq_norm, hsplit_j, hsplit₀]
  have hrew :
      ((∑ n ∈ Finset.range n₀, a j n * s ^ n) + ∑' k : ℕ, a j (k + n₀) * s ^ (k + n₀)) -
        ((∑ n ∈ Finset.range n₀, a 0 n * s ^ n) + ∑' k : ℕ, a 0 (k + n₀) * s ^ (k + n₀)) =
      ((∑ n ∈ Finset.range n₀, a j n * s ^ n) - ∑ n ∈ Finset.range n₀, a 0 n * s ^ n) +
        (∑' k : ℕ, a j (k + n₀) * s ^ (k + n₀)) - (∑' k : ℕ, a 0 (k + n₀) * s ^ (k + n₀)) := by
    ring
  rw [hrew]
  rw [dist_eq_norm] at hj
  calc ‖((∑ n ∈ Finset.range n₀, a j n * s ^ n) - ∑ n ∈ Finset.range n₀, a 0 n * s ^ n) +
          (∑' k : ℕ, a j (k + n₀) * s ^ (k + n₀)) -
          (∑' k : ℕ, a 0 (k + n₀) * s ^ (k + n₀))‖
      ≤ ‖((∑ n ∈ Finset.range n₀, a j n * s ^ n) - ∑ n ∈ Finset.range n₀, a 0 n * s ^ n) +
          (∑' k : ℕ, a j (k + n₀) * s ^ (k + n₀))‖ +
          ‖∑' k : ℕ, a 0 (k + n₀) * s ^ (k + n₀)‖ := norm_sub_le _ _
    _ ≤ (‖(∑ n ∈ Finset.range n₀, a j n * s ^ n) - ∑ n ∈ Finset.range n₀, a 0 n * s ^ n‖ +
          ‖∑' k : ℕ, a j (k + n₀) * s ^ (k + n₀)‖) +
          ‖∑' k : ℕ, a 0 (k + n₀) * s ^ (k + n₀)‖ := add_le_add (norm_add_le _ _) le_rfl
    _ < (ε / 3 + ε / 3) + ε / 3 := add_lt_add (add_lt_add hj htail_j) htail_0
    _ = ε := by ring

/-- Ultrametric termwise form of Washington's uniform power-series limit lemma on $T$: in a
complete ultrametric normed field, pointwise coefficient convergence `a j n → a₀ n` together with
a uniform-in-`j` vanishing bound `‖a j n * s ^ n‖ < ε` for `n ≥ n₀` yields both summability and
`∑' n, a j n * s ^ n → ∑' n, a₀ n * s ^ n` on $T$. -/
theorem tendsto_tsum_washingtonDisc_of_norm_lt {p : ℕ} {K : Type*} [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (a : ℕ → ℕ → K) (a₀ : ℕ → K)
    (hlim : ∀ n : ℕ, Tendsto (fun j : ℕ ↦ a j n) atTop (𝓝 (a₀ n)))
    (hterm : ∀ s ∈ washingtonDisc p K, ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ j : ℕ,
      ‖a j n * s ^ n‖ < ε) :
    ∀ s ∈ washingtonDisc p K,
      Tendsto (fun j : ℕ ↦ ∑' n : ℕ, a j n * s ^ n) atTop (𝓝 (∑' n : ℕ, a₀ n * s ^ n)) := by
  let a' : ℕ → ℕ → K := fun j ↦ match j with
    | 0 => a₀
    | j + 1 => a j
  have hlim' : ∀ n : ℕ, Tendsto (fun j : ℕ ↦ a' j n) atTop (𝓝 (a' 0 n)) := fun n ↦ by
    simpa [a'] using (tendsto_add_atTop_iff_nat 1).mp (by simpa [a'] using hlim n)
  have hsum' : ∀ (j : ℕ) (s : K), s ∈ washingtonDisc p K →
      Summable fun n : ℕ ↦ a' j n * s ^ n := by
    intro j s hs
    rw [summable_iff_vanishing_norm]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := hterm s hs (ε / 2) (half_pos hε)
    refine ⟨Finset.range n₀, fun t ht ↦ ?_⟩
    have hbd : ‖∑ n ∈ t, a' j n * s ^ n‖ ≤ ε / 2 := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun n hn ↦ ?_
      have hn_ge : n₀ ≤ n := by
        by_contra hlt
        exact Finset.disjoint_left.mp ht hn (Finset.mem_range.mpr (not_le.mp hlt))
      cases j with
      | zero =>
        exact le_of_tendsto ((hlim n).mul tendsto_const_nhds).norm
          (Eventually.of_forall fun k ↦ (hn₀ n hn_ge k).le)
      | succ k =>
        exact (hn₀ n hn_ge k).le
    exact hbd.trans_lt (half_lt_self hε)
  have htail' : ∀ s ∈ washingtonDisc p K, ∀ ε > 0, ∃ n₀ : ℕ, ∀ j : ℕ,
      ‖∑' k : ℕ, a' j (k + n₀) * s ^ (k + n₀)‖ < ε := by
    intro s hs ε hε
    obtain ⟨n₀, hn₀⟩ := hterm s hs (ε / 2) (half_pos hε)
    refine ⟨n₀, fun j ↦ ?_⟩
    have hbd : ‖∑' k : ℕ, a' j (k + n₀) * s ^ (k + n₀)‖ ≤ ε / 2 :=
      IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun k ↦ by
        cases j with
        | zero =>
          exact le_of_tendsto ((hlim (k + n₀)).mul tendsto_const_nhds).norm
            (Eventually.of_forall fun m ↦ (hn₀ (k + n₀) (Nat.le_add_left n₀ k) m).le)
        | succ m =>
          exact (hn₀ (k + n₀) (Nat.le_add_left n₀ k) m).le
    exact hbd.trans_lt (half_lt_self hε)
  intro s hs
  have h := (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_tsum_washingtonDisc a' hlim' hsum' htail' s hs)
  simpa [a'] using h

private lemma norm_descPochhammer_smeval_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    (x : K) (l : ℕ) :
    ‖(descPochhammer ℤ l).smeval x‖ ≤ (max ‖x‖ 1) ^ l := by
  have heval : (descPochhammer ℤ l).smeval x =
      ∏ j ∈ Finset.range l, (x - (j : K)) := by
    rw [← Polynomial.eval₂_smulOneHom_eq_smeval,
      show (RingHom.smulOneHom : ℤ →+* K) = Int.castRingHom K by ext; simp]
    have hmap : Polynomial.eval₂ (Int.castRingHom K) x (descPochhammer ℤ l) =
        (descPochhammer K l).eval x := by
      rw [← descPochhammer_map (Int.castRingHom K) l, Polynomial.eval_map]
    rw [hmap, descPochhammer_eval_eq_prod_range]
  rw [heval, norm_prod]
  calc ∏ j ∈ Finset.range l, ‖x - (j : K)‖
      ≤ ∏ _j ∈ Finset.range l, max ‖x‖ 1 :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
          rw [sub_eq_add_neg]
          exact (IsUltrametricDist.norm_add_le_max x (-(j : K))).trans
            (max_le_max le_rfl
              (by rw [norm_neg]; exact IsUltrametricDist.norm_natCast_le_one K j))
    _ = (max ‖x‖ 1) ^ l := by simp

/-- Ultrametric binomial coefficient bound: for any `x : K` and `l : ℕ`,
`‖Ring.choose x l‖ ≤ (max ‖x‖ 1 / Padic.expRadius p) ^ l`. -/
theorem norm_ringChoose_le {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CharZero K] (x : K) (l : ℕ) :
    ‖Ring.choose x l‖ ≤ (max ‖x‖ 1 / Padic.expRadius p) ^ l := by
  have hexp_pos : 0 < Padic.expRadius p := Padic.expRadius_pos
  rw [Ring.choose_eq_smul, smul_eq_mul, norm_mul, div_pow]
  have h1 : ‖((l.factorial : K)⁻¹)‖ ≤ (Padic.expRadius p ^ l)⁻¹ := by
    calc ‖((l.factorial : K)⁻¹)‖
        = (‖((l.factorial : K)⁻¹)‖ * Padic.expRadius p ^ l) * (Padic.expRadius p ^ l)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ (pow_pos hexp_pos l).ne', mul_one]
      _ ≤ 1 * (Padic.expRadius p ^ l)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one l) (by positivity)
      _ = (Padic.expRadius p ^ l)⁻¹ := one_mul _
  calc ‖((l.factorial : K)⁻¹)‖ * ‖(descPochhammer ℤ l).smeval x‖
      ≤ (Padic.expRadius p ^ l)⁻¹ * (max ‖x‖ 1) ^ l :=
        mul_le_mul h1 (norm_descPochhammer_smeval_le x l) (norm_nonneg _) (by positivity)
    _ = (max ‖x‖ 1) ^ l / Padic.expRadius p ^ l := by rw [div_eq_inv_mul]

/-- For `hp2 : p ≠ 2`, `s ∈ washingtonDisc p K`, and `‖z‖ ≤ p⁻¹`, the binomial term
`Ring.choose (-s) l * z ^ l` satisfies
`‖Ring.choose (-s) l * z ^ l‖ ≤ (max ‖s‖ 1 / washingtonRadius p) ^ l` with
`max ‖s‖ 1 / washingtonRadius p < 1`. -/
theorem norm_ringChoose_neg_mul_pow_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CharZero K] {s : K}
    (hs : s ∈ washingtonDisc p K) {z : K} (hz : ‖z‖ ≤ (p : ℝ)⁻¹) (l : ℕ) :
    ‖Ring.choose (-s) l * z ^ l‖ ≤ (max ‖s‖ 1 / washingtonRadius p) ^ l ∧
      max ‖s‖ 1 / washingtonRadius p < 1 := by
  have hw_pos : 0 < washingtonRadius p := washingtonRadius_pos p
  have hexp_pos : 0 < Padic.expRadius p := Padic.expRadius_pos
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨?_, (div_lt_one hw_pos).mpr (max_lt hs (one_lt_washingtonRadius hp2))⟩
  rw [norm_mul, norm_pow]
  have hch : ‖Ring.choose (-s) l‖ ≤ (max ‖s‖ 1 / Padic.expRadius p) ^ l := by
    simpa only [norm_neg] using norm_ringChoose_le (p := p) (-s) l
  calc ‖Ring.choose (-s) l‖ * ‖z‖ ^ l
      ≤ (max ‖s‖ 1 / Padic.expRadius p) ^ l * ((p : ℝ)⁻¹) ^ l :=
        mul_le_mul hch (pow_le_pow_left₀ (norm_nonneg _) hz l) (by positivity) (by positivity)
    _ = ((max ‖s‖ 1 / Padic.expRadius p) * (p : ℝ)⁻¹) ^ l := by rw [← mul_pow]
    _ = (max ‖s‖ 1 / washingtonRadius p) ^ l := by
        congr 1
        rw [washingtonRadius_eq_mul_expRadius, mul_comm (p : ℝ), div_eq_mul_inv, div_eq_mul_inv,
          mul_inv, mul_assoc]

end WashingtonDisc

end Papers.arxiv_1201_5490
