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

public import PaperLib.NumberTheory.Padics.QVolkenborn
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.NumberTheory.Padics.RingHoms

import Mathlib.RingTheory.RootsOfUnity.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Profinite Domain $X_d$, Torsion Group $T_p$, and Fermionic $q$-Integral (`arxiv-1201.5490`)

This module establishes the profinite and $p$-adic integration foundations for the formalization of
Araci, Acikgoz, and Jolany (*On $p$-adic interpolating Function Associated with Modified
Dirichlet's type of twisted $q$-Euler Numbers and Polynomials with weight $\alpha$*,
`arXiv:1201.5490v1`, Section 1):

1. The $p$-power torsion group $T_p = \bigcup_{r \ge 0} C_{p^r}$ (`IsPRootOfUnity`), together with
   proofs that every $w \in T_p$ inside $\mathbb{C}_p$ satisfies $\lVert w - 1 \rVert < 1$ and
   $w^d \ne -1$ when $p$ is odd.
2. The profinite ring $X_d = \varprojlim_N \mathbb{Z}/(d p^N \mathbb{Z})$ realized as the
   compatible fiber product inside $\mathrm{ZMod}\, d \times \mathbb{Z}_p$ (`Xd`), with its coset
   embeddings along $a + d \mathbb{Z}_p$ ($0 \le a < d$) and shift endomorphisms.
3. The fermionic $p$-adic $q$-integral `fermionicQIntegralXd` on $C(X_d, E)$ for odd $p \ne 2$,
   odd $d$, and $\lVert q - 1 \rVert < 1$, satisfying projective limit convergence, coset
   reduction, the one-step and $n$-step $q$-shift identities, and the closed-form geometric
   character integral.
4. Ultrametric norm bounds for Mahler $q$-powers and $q$-brackets on $\mathbb{Z}_p$.

## Main declarations

* `Papers.arxiv_1201_5490.IsPRootOfUnity`
* `Papers.arxiv_1201_5490.IsPRootOfUnity.norm_sub_one_lt_one`
* `Papers.arxiv_1201_5490.Xd`
* `Papers.arxiv_1201_5490.fermionicQSumXd`
* `Papers.arxiv_1201_5490.fermionicQIntegralXd`
* `Papers.arxiv_1201_5490.fermionicQIntegralXd_shift_eq`
* `Papers.arxiv_1201_5490.fermionicQIntegralXd_alternating_shift_eq`
* `Papers.arxiv_1201_5490.fermionicQIntegralXd_padicQPow_mul_char`

## Source correspondence

* Section 1, lines 488–495 ($T_p = \bigcup_{n \ge 0} C_{p^n}$): `IsPRootOfUnity`
* Section 1, Eq. (1.1) (lines 423–434): `tendsto_fermionicQSumXd`
* Section 1, Eq. (1.2) (lines 445–448): `fermionicQIntegralXd_shift_eq`
* Section 1, Eq. (1.3) (lines 451–455): `fermionicQIntegralXd_alternating_shift_eq`
* Section 1, Eq. (1.4) (lines 506–510): `fermionicQIntegralXd_padicQPow_mul_char`
-/

public section

open Filter Topology

namespace Papers.arxiv_1201_5490

/-! ### 1. The $p$-power torsion group $T_p$ -/

section PRootsOfUnity

/-- An element `w` belongs to $T_p = \bigcup_{r \ge 0} C_{p^r}$ if $w^{p^r} = 1$ for some
natural exponent `r`. -/
def IsPRootOfUnity (p : ℕ) {M : Type*} [Monoid M] (w : M) : Prop :=
  ∃ r : ℕ, w ^ (p ^ r) = 1

/-- Definitional unfolding of `IsPRootOfUnity`. -/
theorem isPRootOfUnity_def (p : ℕ) {M : Type*} [Monoid M] (w : M) :
    IsPRootOfUnity p w ↔ ∃ r : ℕ, w ^ (p ^ r) = 1 := by rfl

/-- The identity element `1` belongs to $T_p$. -/
@[simp] theorem isPRootOfUnity_one (p : ℕ) {M : Type*} [Monoid M] :
    IsPRootOfUnity p (1 : M) := ⟨0, by simp⟩

/-- $T_p$ is closed under natural powers. -/
theorem isPRootOfUnity_pow {p : ℕ} {M : Type*} [Monoid M] {w : M}
    (hw : IsPRootOfUnity p w) (k : ℕ) : IsPRootOfUnity p (w ^ k) := by
  rcases hw with ⟨r, hr⟩
  exact ⟨r, by rw [← pow_mul, mul_comm, pow_mul, hr, one_pow]⟩

/-- $T_p$ is closed under multiplication in a commutative monoid. -/
theorem isPRootOfUnity_mul {p : ℕ} {M : Type*} [CommMonoid M] {u v : M}
    (hu : IsPRootOfUnity p u) (hv : IsPRootOfUnity p v) : IsPRootOfUnity p (u * v) := by
  rcases hu with ⟨r, hr⟩
  rcases hv with ⟨s, hs⟩
  refine ⟨r + s, ?_⟩
  rw [mul_pow, pow_add, pow_mul, hr, one_pow, one_mul, mul_comm (p ^ r), pow_mul, hs, one_pow]

/-- For an odd prime `p`, no element `w` of $T_p$ can satisfy `w ^ d = -1` when `(-1 : R) ≠ 1`. -/
theorem pow_ne_neg_one_of_isPRootOfUnity {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {R : Type*} [Monoid R] [HasDistribNeg R] (hne : (-1 : R) ≠ 1) {w : R}
    (hw : IsPRootOfUnity p w) (d : ℕ) : w ^ d ≠ -1 := by
  intro h
  rcases hw with ⟨r, hr⟩
  have hodd : Odd (p ^ r) := (hp.out.odd_of_ne_two hp2).pow
  have h1 : (-1 : R) ^ (p ^ r) = 1 := by
    rw [← h, ← pow_mul, mul_comm, pow_mul, hr, one_pow]
  rw [hodd.neg_one_pow] at h1
  exact hne h1

/-- Every element of $T_p$ in a normed field has norm `1`. -/
theorem IsPRootOfUnity.norm_eq_one {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K]
    {w : K} (hw : IsPRootOfUnity p w) : ‖w‖ = 1 := by
  rcases hw with ⟨r, hr⟩
  have hp0 : p ^ r ≠ 0 := pow_ne_zero r hp.out.ne_zero
  have hpow : ‖w‖ ^ (p ^ r) = 1 ^ (p ^ r) := by
    rw [← norm_pow, hr, norm_one, one_pow]
  exact (pow_left_inj₀ (norm_nonneg w) zero_le_one hp0).mp hpow

private lemma sub_pow_prime_pow_char {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (x y : R) (r : ℕ) : (x - y) ^ (p ^ r) = x ^ (p ^ r) - y ^ (p ^ r) := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, pow_mul, ih, sub_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]

/-- Every element `w` of $T_p$ in `ℂ_[p]` lies in the open unit ball `‖w - 1‖ < 1`. -/
theorem IsPRootOfUnity.norm_sub_one_lt_one {p : ℕ} [hp : Fact p.Prime] {w : ℂ_[p]}
    (hw : IsPRootOfUnity p w) : ‖w - 1‖ < 1 := by
  rcases hw with ⟨r, hr⟩
  have hmem : w ∈ 𝓞_ℂ_[p] := by
    rw [PadicComplexInt, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe,
      PadicComplex.valuation_coe, IsPRootOfUnity.norm_eq_one ⟨r, hr⟩]
    exact le_rfl
  set ζ : 𝓞_ℂ_[p] := ⟨w, hmem⟩
  have hζ : ζ ^ (p ^ r) = 1 := Subtype.ext hr
  have hres : IsLocalRing.residue 𝓞_ℂ_[p] (ζ - 1) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := p ^ r)
    rw [map_sub, map_one, sub_pow_prime_pow_char p _ _ r, ← map_pow, hζ, map_one, one_pow,
      sub_self]
  have hm := (IsLocalRing.residue_eq_zero_iff (ζ - 1)).1 hres
  have hv := (Valuation.mem_maximalIdeal_iff ℂ_[p] (PadicComplex.valued p).v).1 hm
  rw [← PadicComplex.valuation_coe]
  exact_mod_cast hv

end PRootsOfUnity

/-! ### 2. The profinite space $X_d = \varprojlim_N \mathbb{Z}/(d p^N \mathbb{Z})$ -/

section XdSpace

/-- The profinite space $X_d = \varprojlim_N \mathbb{Z}/(d p^N \mathbb{Z})$, modeled as the
compatible fiber product of `ZMod d` and `ℤ_[p]` over `ZMod (p ^ padicValNat p d)`. -/
@[expose] def Xd (p d : ℕ) [Fact p.Prime] : Type :=
  { x : ZMod d × ℤ_[p] // ZMod.cast x.1 = PadicInt.toZModPow (padicValNat p d) x.2 }

namespace Xd

section XdBasic
variable {p d : ℕ} [hp : Fact p.Prime]

omit hp in
private lemma val_pow_dvd : p ^ padicValNat p d ∣ d := by
  rw [Nat.padicValNat_def]
  exact pow_multiplicity_dvd p d

/-- Subspace topology on `Xd p d` induced from `ZMod d × ℤ_[p]`. -/
instance instTopologicalSpace : TopologicalSpace (Xd p d) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

/-- Projection `Xd p d → ZMod d`. -/
def toZMod (x : Xd p d) : ZMod d := x.1.1

/-- Projection `Xd p d → ℤ_[p]`. -/
def toPadicInt (x : Xd p d) : ℤ_[p] := x.1.2

/-- Extensionality for `Xd p d` via its `ZMod d` and `ℤ_[p]` coordinates. -/
@[ext] theorem ext {x y : Xd p d} (h1 : x.toZMod = y.toZMod)
    (h2 : x.toPadicInt = y.toPadicInt) : x = y :=
  Subtype.ext (Prod.ext h1 h2)

/-- `Xd.toZMod` is continuous. -/
@[fun_prop] theorem continuous_toZMod : Continuous (toZMod (p := p) (d := d)) :=
  continuous_fst.comp continuous_subtype_val

/-- `Xd.toPadicInt` is continuous. -/
@[fun_prop] theorem continuous_toPadicInt : Continuous (toPadicInt (p := p) (d := d)) :=
  continuous_snd.comp continuous_subtype_val

/-- For `d ≠ 0`, `Xd p d` is a closed fiber inside the compact space `ZMod d × ℤ_[p]`,
hence compact. -/
instance instCompactSpace [NeZero d] : CompactSpace (Xd p d) :=
  isCompact_iff_compactSpace.mp
    (isClosed_eq (continuous_of_discreteTopology.comp continuous_fst)
      ((PadicInt.continuous_toZModPow (padicValNat p d)).comp continuous_snd)).isCompact

end XdBasic

/-- Canonical embedding of `ℕ` into `Xd p d` for `d ≠ 0`. -/
noncomputable def ofNat (p d : ℕ) [Fact p.Prime] (_hd : d ≠ 0) (n : ℕ) : Xd p d :=
  ⟨((n : ZMod d), (n : ℤ_[p])), by
    rw [ZMod.cast_natCast (val_pow_dvd (p := p)), map_natCast]⟩

/-- Coset embedding `a + d * · : ℤ_[p] → Xd p d` for a residue `a : ℕ` with `d ≠ 0`. -/
noncomputable def coset (p d : ℕ) [Fact p.Prime] (_hd : d ≠ 0) (a : ℕ) (η : ℤ_[p]) : Xd p d :=
  ⟨((a : ZMod d), (a : ℤ_[p]) + (d : ℤ_[p]) * η), by
    have hdvd : p ^ padicValNat p d ∣ d := val_pow_dvd (p := p)
    have hzd : PadicInt.toZModPow (padicValNat p d) (d : ℤ_[p]) = 0 := by
      rw [map_natCast, ZMod.natCast_eq_zero_iff]; exact hdvd
    rw [ZMod.cast_natCast hdvd, map_add, map_mul, hzd, zero_mul, add_zero, map_natCast]⟩

/-- Coset embedding as a continuous map `C(ℤ_[p], Xd p d)`. -/
noncomputable def cosetMap (p d : ℕ) [Fact p.Prime] (hd : d ≠ 0) (a : ℕ) : C(ℤ_[p], Xd p d) where
  toFun := coset p d hd a
  continuous_toFun :=
    (continuous_const.prodMk
      (continuous_const.add (continuous_const.mul continuous_id))).subtype_mk _

/-- Translation by a natural number `n` on `Xd p d`, bundled as a continuous map. -/
noncomputable def shiftMap (p d : ℕ) [hp_p : Fact p.Prime] (hd : d ≠ 0) (n : ℕ) :
    C(Xd p d, Xd p d) where
  toFun x := ⟨(x.toZMod + (n : ZMod d), x.toPadicInt + (n : ℤ_[p])), by
    have hdvd : p ^ padicValNat p d ∣ d := val_pow_dvd (p := p)
    have hc : ZMod.cast (x.toZMod + (n : ZMod d)) =
        ZMod.cast x.toZMod + (n : ZMod (p ^ padicValNat p d)) := by
      have : NeZero d := ⟨hd⟩
      have : NeZero (p ^ padicValNat p d) := ⟨pow_ne_zero _ hp_p.out.ne_zero⟩
      have h := map_add (ZMod.castHom hdvd (ZMod (p ^ padicValNat p d))) x.toZMod (n : ZMod d)
      simpa only [ZMod.castHom_apply, ZMod.cast_natCast hdvd] using h
    change ZMod.cast (x.toZMod + (n : ZMod d)) =
      PadicInt.toZModPow (padicValNat p d) (x.toPadicInt + (n : ℤ_[p]))
    rw [hc, map_add, map_natCast]
    exact congrArg (· + (n : ZMod (p ^ padicValNat p d))) x.2⟩
  continuous_toFun :=
    ((continuous_toZMod.add continuous_const).prodMk
      (continuous_toPadicInt.add continuous_const)).subtype_mk _

section XdSimp
variable {p d : ℕ} [Fact p.Prime]

@[simp] theorem toZMod_ofNat (hd : d ≠ 0) (n : ℕ) : (ofNat p d hd n).toZMod = n := by rfl
@[simp] theorem toPadicInt_ofNat (hd : d ≠ 0) (n : ℕ) : (ofNat p d hd n).toPadicInt = n := by rfl

@[simp] theorem toZMod_coset (hd : d ≠ 0) (a : ℕ) (η : ℤ_[p]) :
    (coset p d hd a η).toZMod = a := by rfl

@[simp] theorem toPadicInt_coset (hd : d ≠ 0) (a : ℕ) (η : ℤ_[p]) :
    (coset p d hd a η).toPadicInt = (a : ℤ_[p]) + (d : ℤ_[p]) * η := by rfl

@[simp] theorem cosetMap_apply (hd : d ≠ 0) (a : ℕ) (η : ℤ_[p]) :
    cosetMap p d hd a η = coset p d hd a η := by rfl

@[simp] theorem toZMod_shiftMap (hd : d ≠ 0) (n : ℕ) (x : Xd p d) :
    (shiftMap p d hd n x).toZMod = x.toZMod + (n : ZMod d) := by rfl

@[simp] theorem toPadicInt_shiftMap (hd : d ≠ 0) (n : ℕ) (x : Xd p d) :
    (shiftMap p d hd n x).toPadicInt = x.toPadicInt + (n : ℤ_[p]) := by rfl

@[simp] theorem shiftMap_ofNat (hd : d ≠ 0) (n m : ℕ) :
    shiftMap p d hd n (ofNat p d hd m) = ofNat p d hd (m + n) := by
  ext <;> simp

end XdSimp

end Xd

end XdSpace

/-! ### 3. Fermionic $p$-adic $q$-integral on $X_d$ -/

section FermionicXd

private lemma sum_range_mul_split_left {G : Type*} [AddCommMonoid G] (g : ℕ → G) (d M : ℕ) :
    ∑ ξ ∈ Finset.range (d * M), g ξ =
      ∑ a ∈ Finset.range d, ∑ η ∈ Finset.range M, g (a + d * η) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_range_succ, add_comm (d * M) a]

private lemma neg_pow_odd_mul {K : Type*} [CommRing K] {d : ℕ} (hd : Odd d) (q : K) :
    (-q) ^ d = -(q ^ d) := by
  rw [neg_eq_neg_one_mul q, mul_pow, hd.neg_one_pow, neg_one_mul]

/-- Normalized `N`-th fermionic $p$-adic $q$-approximation sum on $X_d$ at scale `d * p ^ N`. -/
noncomputable def fermionicQSumXd (p d : ℕ) [Fact p.Prime] (hd : d ≠ 0) {K E : Type*}
    [NormedField K] [NormedAddCommGroup E] [NormedSpace K E] (q : K) (f : C(Xd p d, E))
    (N : ℕ) : E :=
  ((1 + q) / (1 + q ^ (d * p ^ N))) •
    ∑ ξ ∈ Finset.range (d * p ^ N), (-q) ^ ξ • f (Xd.ofNat p d hd ξ)

/-- Definitional unfolding of `fermionicQSumXd`. -/
theorem fermionicQSumXd_def (p d : ℕ) [Fact p.Prime] (hd : d ≠ 0) {K E : Type*}
    [NormedField K] [NormedAddCommGroup E] [NormedSpace K E] (q : K) (f : C(Xd p d, E))
    (N : ℕ) :
    fermionicQSumXd p d hd q f N =
      ((1 + q) / (1 + q ^ (d * p ^ N))) •
        ∑ ξ ∈ Finset.range (d * p ^ N), (-q) ^ ξ • f (Xd.ofNat p d hd ξ) := by rfl

/-- Continuous linear right-composition map `f ↦ f ∘ cosetMap` from `C(Xd p d, E)` to
`C(ℤ_[p], E)`. -/
noncomputable def compCosetCLM (p d : ℕ) [Fact p.Prime] (hd : d ≠ 0) (a : ℕ)
    (K E : Type*) [NormedField K] [NormedAddCommGroup E] [NormedSpace K E] :
    C(Xd p d, E) →L[K] C(ℤ_[p], E) :=
  have : NeZero d := ⟨hd⟩
  let lm : C(Xd p d, E) →ₗ[K] C(ℤ_[p], E) :=
    { toFun := fun f ↦ f.comp (Xd.cosetMap p d hd a)
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl }
  lm.mkContinuous 1 fun f ↦ by
    rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
    intro η
    exact f.norm_coe_le_norm _

@[simp] theorem compCosetCLM_apply {p d : ℕ} [Fact p.Prime] (hd : d ≠ 0) (a : ℕ)
    {K E : Type*} [NormedField K] [NormedAddCommGroup E] [NormedSpace K E] (f : C(Xd p d, E)) :
    compCosetCLM p d hd a K E f = f.comp (Xd.cosetMap p d hd a) := by
  have : NeZero d := ⟨hd⟩
  rfl

/-- Fermionic $p$-adic $q$-integral on $X_d$ for odd `p`, odd `d`, and `‖q - 1‖ < 1`. -/
noncomputable def fermionicQIntegralXd (p d : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hd : Odd d)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] (q : K)
    (hq : ‖q - 1‖ < 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
    [IsUltrametricDist E] [CompleteSpace E] : C(Xd p d, E) →L[K] E :=
  have : NeZero d := ⟨hd.pos.ne'⟩
  let c : K := (1 + q) / (1 + q ^ d)
  let hqd : ‖q ^ d - 1‖ < 1 := by
    simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq d
  c • ∑ a ∈ Finset.range d, (-q) ^ a •
    (PadicInt.fermionicQIntegral p hp2 (q ^ d) hqd).comp
      (compCosetCLM p d hd.pos.ne' a K E)

/-- Definitional unfolding of `fermionicQIntegralXd`. -/
theorem fermionicQIntegralXd_def (p d : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hd : Odd d)
    {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] (q : K)
    (hq : ‖q - 1‖ < 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
    [IsUltrametricDist E] [CompleteSpace E] :
    have : NeZero d := ⟨hd.pos.ne'⟩
    fermionicQIntegralXd p d hp2 hd q hq (E := E) =
      ((1 + q) / (1 + q ^ d)) • ∑ a ∈ Finset.range d, (-q) ^ a •
        (PadicInt.fermionicQIntegral p hp2 (q ^ d)
          (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq d)).comp
          (compCosetCLM p d hd.pos.ne' a K E) := by
  have : NeZero d := ⟨hd.pos.ne'⟩
  rfl

section XdIntegralProps
variable {p d : ℕ} [hp : Fact p.Prime] {K E : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [NormedAddCommGroup E] [NormedSpace K E]

/-- Finite-level coset decomposition of `fermionicQSumXd` for odd `d` in terms of
`PadicInt.fermionicQSum`. -/
theorem fermionicQSumXd_eq_sum_fermionicQSum (hp2 : p ≠ 2) (hd : Odd d) {q : K}
    (hq : ‖q - 1‖ < 1) (f : C(Xd p d, E)) (N : ℕ) :
    fermionicQSumXd p d hd.pos.ne' q f N =
      ((1 + q) / (1 + q ^ d)) • ∑ a ∈ Finset.range d, (-q) ^ a •
        PadicInt.fermionicQSum p (q ^ d) (f.comp (Xd.cosetMap p d hd.pos.ne' a)) N := by
  have hqd_ne : 1 + q ^ d ≠ 0 := by
    simpa only [zpow_natCast] using PadicInt.one_add_zpow_ne_zero hp2 hq d
  have hqdN_ne : 1 + (q ^ d) ^ (p ^ N) ≠ 0 := by
    rw [← pow_mul]
    exact mod_cast PadicInt.one_add_zpow_ne_zero hp2 hq ((d * p ^ N : ℕ) : ℤ)
  rw [fermionicQSumXd_def, sum_range_mul_split_left _ d (p ^ N)]
  have hsplit : ∑ a ∈ Finset.range d, ∑ η ∈ Finset.range (p ^ N),
      (-q) ^ (a + d * η) • f (Xd.ofNat p d hd.pos.ne' (a + d * η)) =
      ∑ a ∈ Finset.range d, (-q) ^ a • ∑ η ∈ Finset.range (p ^ N),
        (-(q ^ d)) ^ η • f (Xd.coset p d hd.pos.ne' a (η : ℤ_[p])) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [pow_add, pow_mul, neg_pow_odd_mul hd q, smul_smul]
    congr 2
    ext <;> simp [Nat.cast_add, Nat.cast_mul]
  rw [hsplit]
  simp only [PadicInt.fermionicQSum_def, ContinuousMap.comp_apply, Xd.cosetMap_apply,
    Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
  refine congrArg (· • f (Xd.coset p d hd.pos.ne' a (η : ℤ_[p]))) ?_
  rw [← pow_mul]
  field_simp [hqd_ne, hqdN_ne]

variable [IsUltrametricDist E] [CompleteSpace E]

/-- Coset reduction formula for `fermionicQIntegralXd` along `a + d ℤ_[p]`. -/
theorem fermionicQIntegralXd_eq_sum_fermionicQIntegral (hp2 : p ≠ 2) (hd : Odd d) {q : K}
    (hq : ‖q - 1‖ < 1) (f : C(Xd p d, E)) :
    fermionicQIntegralXd p d hp2 hd q hq f =
      ((1 + q) / (1 + q ^ d)) • ∑ a ∈ Finset.range d, (-q) ^ a •
        PadicInt.fermionicQIntegral p hp2 (q ^ d)
          (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq d)
          (f.comp (Xd.cosetMap p d hd.pos.ne' a)) := by
  have : NeZero d := ⟨hd.pos.ne'⟩
  rw [fermionicQIntegralXd_def]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, sum_apply, compCosetCLM_apply]

/-- The finite approximation sums `fermionicQSumXd` converge to `fermionicQIntegralXd`. -/
theorem tendsto_fermionicQSumXd (hp2 : p ≠ 2) (hd : Odd d) {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(Xd p d, E)) :
    Tendsto (fun N ↦ fermionicQSumXd p d hd.pos.ne' q f N) atTop
      (𝓝 (fermionicQIntegralXd p d hp2 hd q hq f)) := by
  have hqd : ‖q ^ d - 1‖ < 1 := by
    simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq d
  have ht : Tendsto (fun N ↦ ((1 + q) / (1 + q ^ d)) • ∑ a ∈ Finset.range d, (-q) ^ a •
      PadicInt.fermionicQSum p (q ^ d) (f.comp (Xd.cosetMap p d hd.pos.ne' a)) N) atTop
      (𝓝 (((1 + q) / (1 + q ^ d)) • ∑ a ∈ Finset.range d, (-q) ^ a •
        PadicInt.fermionicQIntegral p hp2 (q ^ d) hqd
          (f.comp (Xd.cosetMap p d hd.pos.ne' a)))) :=
    (tendsto_finsetSum (Finset.range d) fun a _ ↦
      (PadicInt.tendsto_fermionicQSum hp2 hqd _).const_smul _).const_smul _
  rw [← fermionicQIntegralXd_eq_sum_fermionicQIntegral hp2 hd hq f] at ht
  exact ht.congr fun N ↦ (fermionicQSumXd_eq_sum_fermionicQSum hp2 hd hq f N).symm

/-- For every `f : C(Xd p d, E)` with odd `p` and odd `d`, `fermionicQSumXd` is Cauchy. -/
theorem cauchySeq_fermionicQSumXd (hp2 : p ≠ 2) (hd : Odd d) {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(Xd p d, E)) :
    CauchySeq (fermionicQSumXd p d hd.pos.ne' q f) :=
  (tendsto_fermionicQSumXd hp2 hd hq f).cauchySeq

/-- For `d = 1`, `fermionicQIntegralXd` agrees with `PadicInt.fermionicQIntegral`. -/
theorem fermionicQIntegralXd_one (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(ℤ_[p], E)) :
    fermionicQIntegralXd p 1 hp2 odd_one q hq
        (f.comp ⟨Xd.toPadicInt, Xd.continuous_toPadicInt⟩) =
      PadicInt.fermionicQIntegral p hp2 q hq f := by
  refine tendsto_nhds_unique
    (tendsto_fermionicQSumXd hp2 odd_one hq _)
    ((PadicInt.tendsto_fermionicQSum hp2 hq f).congr fun N ↦ ?_)
  simp only [fermionicQSumXd_def, PadicInt.fermionicQSum_def, one_mul,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk, Xd.toPadicInt_ofNat]

/-- One-step $q$-shift relation on $X_d$: `q • I(f(· + 1)) + I(f) = (1 + q) • f(0)`. -/
theorem fermionicQIntegralXd_shift_eq (hp2 : p ≠ 2) (hd : Odd d) {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(Xd p d, E)) :
    q • fermionicQIntegralXd p d hp2 hd q hq (f.comp (Xd.shiftMap p d hd.pos.ne' 1)) +
      fermionicQIntegralXd p d hp2 hd q hq f =
      (1 + q) • f (Xd.ofNat p d hd.pos.ne' 0) := by
  have hp0 : Tendsto (fun N : ℕ ↦ ((d * p ^ N : ℕ) : ℤ_[p])) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℤ_[p]))
        ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).mpr dvd_rfl))
    rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (PadicInt.norm_le_one _)
  have hz0 : Tendsto (fun N : ℕ ↦ Xd.ofNat p d hd.pos.ne' (d * p ^ N)) atTop
      (𝓝 (Xd.ofNat p d hd.pos.ne' 0)) := by
    refine tendsto_subtype_rng.mpr ?_
    have hprod : Tendsto (fun N ↦ ((↑(d * p ^ N) : ZMod d), (↑(d * p ^ N) : ℤ_[p]))) atTop
        (𝓝 ((0 : ZMod d), (0 : ℤ_[p]))) :=
      (tendsto_const_nhds.congr fun N ↦ by simp).prodMk_nhds hp0
    simpa [Xd.ofNat] using hprod
  have hlim_val : Tendsto (fun N ↦ f (Xd.ofNat p d hd.pos.ne' (d * p ^ N)) -
      f (Xd.ofNat p d hd.pos.ne' 0)) atTop (𝓝 0) := by
    have hsub := ((f.continuous.tendsto _).comp hz0).sub
      (tendsto_const_nhds (x := f (Xd.ofNat p d hd.pos.ne' 0)))
    simpa only [Function.comp_apply, sub_self] using hsub
  have htwo : (1 + 1 : K) ≠ 0 := by
    simpa only [one_add_one_eq_two] using norm_ne_zero_iff.mp
      (by rw [PadicInt.norm_two_eq_one_of_ne_two hp2]; exact one_ne_zero)
  have hqp : Tendsto (fun N : ℕ ↦ q ^ (d * p ^ N)) atTop (𝓝 1) := by
    have hqd : ‖q ^ d - 1‖ < 1 := by
      simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq d
    simpa only [pow_mul] using PadicInt.tendsto_pow_pow_prime (p := p) hqd
  have hcoeff : Tendsto (fun N ↦ (1 + q) * q ^ (d * p ^ N) / (1 + q ^ (d * p ^ N))) atTop
      (𝓝 ((1 + q) * 1 / (1 + 1))) :=
    (tendsto_const_nhds.mul hqp).div (tendsto_const_nhds.add hqp) htwo
  have hsum_rel : ∀ N : ℕ,
      q • fermionicQSumXd p d hd.pos.ne' q (f.comp (Xd.shiftMap p d hd.pos.ne' 1)) N +
        fermionicQSumXd p d hd.pos.ne' q f N =
      (1 + q) • f (Xd.ofNat p d hd.pos.ne' 0) +
        ((1 + q) * q ^ (d * p ^ N) / (1 + q ^ (d * p ^ N))) •
          (f (Xd.ofNat p d hd.pos.ne' (d * p ^ N)) - f (Xd.ofNat p d hd.pos.ne' 0)) := by
    intro N
    set M := d * p ^ N
    have hoddM : Odd M := hd.mul (hp.out.odd_of_ne_two hp2).pow
    have hqM : 1 + q ^ M ≠ 0 := by
      simpa only [zpow_natCast] using PadicInt.one_add_zpow_ne_zero hp2 hq M
    have htelescope : ∑ ξ ∈ Finset.range M,
        (q • ((-q) ^ ξ • f (Xd.shiftMap p d hd.pos.ne' 1 (Xd.ofNat p d hd.pos.ne' ξ))) +
          (-q) ^ ξ • f (Xd.ofNat p d hd.pos.ne' ξ)) =
        (1 + q ^ M) • f (Xd.ofNat p d hd.pos.ne' 0) +
          q ^ M • (f (Xd.ofNat p d hd.pos.ne' M) - f (Xd.ofNat p d hd.pos.ne' 0)) := by
      rw [show ∑ ξ ∈ Finset.range M,
          (q • ((-q) ^ ξ • f (Xd.shiftMap p d hd.pos.ne' 1 (Xd.ofNat p d hd.pos.ne' ξ))) +
            (-q) ^ ξ • f (Xd.ofNat p d hd.pos.ne' ξ)) =
          ∑ ξ ∈ Finset.range M, ((-q) ^ ξ • f (Xd.ofNat p d hd.pos.ne' ξ) -
            (-q) ^ (ξ + 1) • f (Xd.ofNat p d hd.pos.ne' (ξ + 1))) from
          Finset.sum_congr rfl fun ξ _ ↦ by
            rw [Xd.shiftMap_ofNat, smul_smul, pow_succ', neg_mul, neg_smul, sub_neg_eq_add,
              add_comm],
        Finset.sum_range_sub' (fun ξ ↦ (-q) ^ ξ • f (Xd.ofNat p d hd.pos.ne' ξ)) M,
        pow_zero, one_smul, hoddM.neg_pow, neg_smul, sub_neg_eq_add, add_smul, one_smul, smul_sub]
      abel
    simp only [fermionicQSumXd_def, ContinuousMap.comp_apply]
    rw [smul_smul, mul_comm q, ← smul_smul, Finset.smul_sum, ← smul_add, ← Finset.sum_add_distrib,
      htelescope, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hqM, div_mul_eq_mul_div]
  have hrhs : Tendsto (fun N ↦ (1 + q) • f (Xd.ofNat p d hd.pos.ne' 0) +
      ((1 + q) * q ^ (d * p ^ N) / (1 + q ^ (d * p ^ N))) •
        (f (Xd.ofNat p d hd.pos.ne' (d * p ^ N)) - f (Xd.ofNat p d hd.pos.ne' 0))) atTop
      (𝓝 ((1 + q) • f (Xd.ofNat p d hd.pos.ne' 0))) := by
    simpa only [smul_zero, add_zero] using tendsto_const_nhds.add (hcoeff.smul hlim_val)
  have hmul : Tendsto (fun N ↦ q • fermionicQSumXd p d hd.pos.ne' q
        (f.comp (Xd.shiftMap p d hd.pos.ne' 1)) N + fermionicQSumXd p d hd.pos.ne' q f N)
      atTop (𝓝 ((1 + q) • f (Xd.ofNat p d hd.pos.ne' 0))) :=
    hrhs.congr fun N ↦ (hsum_rel N).symm
  exact tendsto_nhds_unique
    (((tendsto_fermionicQSumXd hp2 hd hq _).const_smul q).add
      (tendsto_fermionicQSumXd hp2 hd hq f))
    hmul

/-- Iterated `n`-step $q$-shift relation on $X_d$ for arbitrary `n : ℕ`. -/
theorem fermionicQIntegralXd_add_natCast (hp2 : p ≠ 2) (hd : Odd d) {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(Xd p d, E)) (n : ℕ) :
    (-q) ^ n •
        fermionicQIntegralXd p d hp2 hd q hq (f.comp (Xd.shiftMap p d hd.pos.ne' n)) +
      (1 + q) • ∑ l ∈ Finset.range n, (-q) ^ l • f (Xd.ofNat p d hd.pos.ne' l) =
      fermionicQIntegralXd p d hp2 hd q hq f := by
  induction n with
  | zero =>
    rw [pow_zero, one_smul, Finset.range_zero, Finset.sum_empty, smul_zero, add_zero,
      show f.comp (Xd.shiftMap p d hd.pos.ne' 0) = f by
        ext x
        simp only [ContinuousMap.comp_apply]
        congr 1
        ext <;> simp]
  | succ n ih =>
    let gn : C(Xd p d, E) := f.comp (Xd.shiftMap p d hd.pos.ne' n)
    have hstep : (-q) ^ (n + 1) • fermionicQIntegralXd p d hp2 hd q hq
          (f.comp (Xd.shiftMap p d hd.pos.ne' (n + 1))) +
        (-q) ^ n • ((1 + q) • f (Xd.ofNat p d hd.pos.ne' n)) =
        (-q) ^ n • fermionicQIntegralXd p d hp2 hd q hq gn := by
      rw [pow_succ', neg_mul, neg_smul, ← smul_smul q ((-q) ^ n), smul_comm q ((-q) ^ n),
        ← show gn.comp (Xd.shiftMap p d hd.pos.ne' 1) =
            f.comp (Xd.shiftMap p d hd.pos.ne' (n + 1)) by
          ext x
          simp only [gn, ContinuousMap.comp_apply]
          congr 1
          ext <;> simp [Xd.toZMod_shiftMap, Xd.toPadicInt_shiftMap, add_comm, add_assoc],
        show f (Xd.ofNat p d hd.pos.ne' n) = gn (Xd.ofNat p d hd.pos.ne' 0) by
          simp only [gn, ContinuousMap.comp_apply]
          congr 1
          ext <;> simp,
        ← fermionicQIntegralXd_shift_eq hp2 hd hq gn, smul_add]
      abel
    rw [Finset.sum_range_succ, smul_add, smul_comm (1 + q) ((-q) ^ n), ← add_assoc,
      add_right_comm _ ((1 + q) • _), hstep]
    exact ih

/-- Alternating `n`-step $q$-shift equation for `1 ≤ n`:
`(-1)^(n-1) I_{-q}(f) + q^n I_{-q}(f_n) = [2]_q ∑_{l=0}^{n-1} (-1)^(n-1-l) q^l f(l)`. -/
theorem fermionicQIntegralXd_alternating_shift_eq (hp2 : p ≠ 2) (hd : Odd d) {q : K}
    (hq : ‖q - 1‖ < 1) (f : C(Xd p d, E)) {n : ℕ} (hn : 1 ≤ n) :
    (-1 : K) ^ (n - 1) • fermionicQIntegralXd p d hp2 hd q hq f +
      q ^ n • fermionicQIntegralXd p d hp2 hd q hq (f.comp (Xd.shiftMap p d hd.pos.ne' n)) =
      QAnalogue.qInt q 2 •
        ∑ l ∈ Finset.range n, (-1 : K) ^ (n - 1 - l) • q ^ l • f (Xd.ofNat p d hd.pos.ne' l) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hbase := congrArg (fun z : E ↦ (-1 : K) ^ k • z)
    (fermionicQIntegralXd_add_natCast hp2 hd hq f (k + 1)).symm
  have hneg_succ : (-1 : K) ^ k * (-q) ^ (k + 1) = -(q ^ (k + 1)) := by
    rw [neg_eq_neg_one_mul q, mul_pow, ← mul_assoc, pow_succ (-1 : K) k, ← mul_assoc,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, neg_one_mul]
  have hq2 : QAnalogue.qInt q 2 = 1 + q := by
    simp [QAnalogue.qInt_def, Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel, smul_add, smul_smul, Finset.smul_sum] at hbase ⊢
  rw [hneg_succ, neg_smul] at hbase
  rw [hq2]
  have hsum_eq : ∑ x ∈ Finset.range (k + 1),
      ((-1 : K) ^ k * ((1 + q) * (-q) ^ x)) • f (Xd.ofNat p d hd.pos.ne' x) =
      ∑ l ∈ Finset.range (k + 1),
        ((1 + q) * ((-1 : K) ^ (k - l) * q ^ l)) • f (Xd.ofNat p d hd.pos.ne' l) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    congr 1
    have hsign : (-1 : K) ^ k * (-1 : K) ^ l = (-1 : K) ^ (k - l) := by
      have hk_eq : k = (k - l) + l := (Nat.sub_add_cancel hlk).symm
      conv_lhs => rw [hk_eq, pow_add, mul_assoc, ← mul_pow, mul_neg_one, neg_neg, one_pow, mul_one]
    rw [neg_eq_neg_one_mul q, mul_pow]
    calc (-1 : K) ^ k * ((1 + q) * ((-1 : K) ^ l * q ^ l))
        = (1 + q) * (((-1 : K) ^ k * (-1 : K) ^ l) * q ^ l) := by ring
      _ = (1 + q) * ((-1 : K) ^ (k - l) * q ^ l) := by rw [hsign]
  rw [hsum_eq] at hbase
  rw [hbase]
  abel

/-- Closed-form geometric character integral over $X_d$:
`∫_{X_d} χ(ξ) c^ξ dμ_{-q}(ξ) = ((1 + q) / (1 + q^d * c^d)) * ∑ l < d, (-q)^l * c^l * χ l`. -/
theorem fermionicQIntegralXd_padicQPow_mul_char [CompleteSpace K] (hp2 : p ≠ 2) (hd : Odd d)
    (χ : DirichletCharacter K d) {q c : K} (hq : ‖q - 1‖ < 1) (hc : ‖c - 1‖ < 1) :
    fermionicQIntegralXd p d hp2 hd q hq
        ⟨fun ξ ↦ χ ξ.toZMod * PadicInt.padicQPow p c hc ξ.toPadicInt,
          by fun_prop⟩ =
      ((1 + q) / (1 + q ^ d * c ^ d)) *
        ∑ a ∈ Finset.range d, (-q) ^ a * c ^ a * χ a := by
  have hqd : ‖q ^ d - 1‖ < 1 := by
    simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq d
  have hcd : ‖c ^ d - 1‖ < 1 := by
    simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hc d
  have hqcd_ne : 1 + q ^ d * c ^ d ≠ 0 := by
    simpa only [zpow_one] using
      PadicInt.one_add_zpow_ne_zero hp2 (PadicInt.norm_mul_sub_one_lt_one hqd hcd) 1
  have hqd_ne : 1 + q ^ d ≠ 0 := by
    simpa only [zpow_natCast] using PadicInt.one_add_zpow_ne_zero hp2 hq d
  rw [fermionicQIntegralXd_eq_sum_fermionicQIntegral]
  have hcoset : ∀ a ∈ Finset.range d,
      PadicInt.fermionicQIntegral p hp2 (q ^ d) hqd
        ((⟨fun ξ ↦ χ ξ.toZMod * PadicInt.padicQPow p c hc ξ.toPadicInt, by fun_prop⟩ :
          C(Xd p d, K)).comp (Xd.cosetMap p d hd.pos.ne' a)) =
        (χ a * c ^ a) * ((1 + q ^ d) / (1 + q ^ d * c ^ d)) := by
    intro a _
    have heq : (⟨fun ξ ↦ χ ξ.toZMod * PadicInt.padicQPow p c hc ξ.toPadicInt, by fun_prop⟩ :
        C(Xd p d, K)).comp (Xd.cosetMap p d hd.pos.ne' a) =
        (χ a * c ^ a) • PadicInt.padicQPow p (c ^ d) hcd := by
      ext η
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Xd.cosetMap_apply,
        Xd.toZMod_coset, Xd.toPadicInt_coset, ContinuousMap.smul_apply, smul_eq_mul]
      have hd_pow : PadicInt.padicQPow p c hc ((d : ℤ_[p]) * η) =
          PadicInt.padicQPow p (c ^ d) hcd η := by
        rw [← Int.cast_natCast d, ← PadicInt.padicQPow_zpow_left hc (d : ℤ) (hm := by
          simpa only [zpow_natCast] using hcd)]
        congr 1
        simp only [zpow_natCast]
      rw [PadicInt.padicQPow_add, PadicInt.padicQPow_natCast, hd_pow]
      ring
    rw [heq, map_smul, smul_eq_mul, PadicInt.fermionicQIntegral_padicQPow hp2 hqd hcd]
  rw [Finset.sum_congr rfl fun a ha ↦ by rw [hcoset a ha]]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_assoc]
  have hpull : ∑ a ∈ Finset.range d, (-q) ^ a * (χ a * (c ^ a * ((1 + q ^ d) *
      (1 + q ^ d * c ^ d)⁻¹))) =
      ((1 + q ^ d) * (1 + q ^ d * c ^ d)⁻¹) * ∑ a ∈ Finset.range d, (-q) ^ a * (c ^ a * χ a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hpull]
  calc (1 + q) * ((1 + q ^ d)⁻¹ * (((1 + q ^ d) * (1 + q ^ d * c ^ d)⁻¹) *
        ∑ a ∈ Finset.range d, (-q) ^ a * (c ^ a * χ a)))
      = ((1 + q ^ d)⁻¹ * (1 + q ^ d)) *
          ((1 + q) * ((1 + q ^ d * c ^ d)⁻¹ *
            ∑ a ∈ Finset.range d, (-q) ^ a * (c ^ a * χ a))) := by ring
    _ = (1 + q) * ((1 + q ^ d * c ^ d)⁻¹ *
          ∑ a ∈ Finset.range d, (-q) ^ a * (c ^ a * χ a)) := by
        rw [inv_mul_cancel₀ hqd_ne, one_mul]

end XdIntegralProps

end FermionicXd

/-! ### 4. Ultrametric norms of $q$-powers and $q$-brackets -/

section PadicQNorms

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Every Mahler $q$-power `PadicInt.padicQPow p u hu x` has norm `1`. -/
theorem norm_padicQPow_eq_one {u : K} (hu : ‖u - 1‖ < 1) (x : ℤ_[p]) :
    ‖PadicInt.padicQPow p u hu x‖ = 1 := by
  have hs : Summable fun k : ℕ ↦ TauCeti.padicIntAlgebraMap p K (mahler k x) * (u - 1) ^ k :=
    .of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hu) fun k ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (by positivity) (TauCeti.norm_padicIntAlgebraMap_le_one _)
  rw [PadicInt.padicQPow_apply, hs.tsum_eq_zero_add]
  have h0 : TauCeti.padicIntAlgebraMap p K (mahler 0 x) * (u - 1) ^ 0 = 1 := by
    simp [mahler_apply]
  have htail : ‖∑' k : ℕ, TauCeti.padicIntAlgebraMap p K (mahler (k + 1) x) *
      (u - 1) ^ (k + 1)‖ < 1 := by
    refine (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg (u - 1))
      fun k ↦ ?_).trans_lt hu
    rw [norm_mul, norm_pow, pow_succ, ← mul_assoc]
    have hle1 : ‖TauCeti.padicIntAlgebraMap p K (mahler (k + 1) x)‖ * ‖u - 1‖ ^ k ≤ 1 :=
      (mul_le_of_le_one_left (pow_nonneg (norm_nonneg (u - 1)) k)
        (TauCeti.norm_padicIntAlgebraMap_le_one _)).trans
        (pow_le_one₀ (norm_nonneg (u - 1)) hu.le)
    exact mul_le_of_le_one_left (norm_nonneg (u - 1)) hle1
  rw [h0, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [norm_one (α := K)]; exact htail.ne'),
    norm_one (α := K), max_eq_left htail.le]

/-- Every Mahler $q$-bracket `PadicInt.padicQBracket p u hu x` has norm at most `1`. -/
theorem norm_padicQBracket_le_one {u : K} (hu : ‖u - 1‖ < 1) (x : ℤ_[p]) :
    ‖PadicInt.padicQBracket p u hu x‖ ≤ 1 := by
  rw [PadicInt.padicQBracket_apply]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun k ↦ ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
    (TauCeti.norm_padicIntAlgebraMap_le_one _)).trans (pow_le_one₀ (norm_nonneg _) hu.le)

end PadicQNorms

end Papers.arxiv_1201_5490
