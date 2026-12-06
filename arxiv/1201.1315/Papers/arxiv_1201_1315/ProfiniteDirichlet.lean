module

/- Source paper attribution (adapted work):
   Adapted from: Serkan Araci, Mehmet Acikgoz, Kyoung-Ho Park, and Hassan Jolany,
   "A unification of the multiple twisted Euler and Genocchi numbers and polynomials
   associated with p-adic q-integral on Z_p at q=-1", arXiv:1201.1315 (v1),
   https://arxiv.org/abs/1201.1315 (Bull. Malays. Math. Sci. Soc. 37(2) (2014) 543-554).
   Copyright (c) 2012 the authors, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/,
   https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties
   (Sections 5-6, Disclaimer of Warranties and Limitation on Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Topology.Instances.ZMod
public import PaperLib.NumberTheory.Padics.DegenerateExp

import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Papers.arxiv_1201_1315.FermionicCore
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Profinite Rings $X_d$, Unit Locus $X^*$, and Dirichlet-Twisted Fermionic Sums

For any prime $p$ and conductor $d \in \mathbb{N}$, this module develops the profinite ring
$X_d = \varprojlim_N \mathbb{Z} / d p^N \mathbb{Z}$, the $p$-adic unit locus $X^* \subseteq X_d$,
and the Dirichlet-twisted fermionic $p$-adic Riemann sums underlying
`main.tex`:

1. **Profinite ring $X_d = \varprojlim_N \mathbb{Z} / d p^N \mathbb{Z}$ (`lines 353–396`)**:
   compact subring `profiniteDLimit`, canonical projections `toZModD` and
   `toPadicInt`, locally constant Dirichlet character evaluation `evalDirichletChar`, congruence
   cylinders `congrCylinder`, decomposition of `unitLocus` ($X^*$), and ring isomorphisms
   $X_1 \simeq_{\mathrm{ring}} \mathbb{Z}_p$ (`profiniteDLimitOneRingEquiv`) and
   $X_d \simeq_{\mathrm{ring}} (\mathbb{Z}/d\mathbb{Z}) \times \mathbb{Z}_p$ for $\gcd(d, p) = 1$
   (`profiniteDLimitRingEquivProd`).
2. **Dirichlet-twisted fermionic Riemann sums (`Theorem 7` `Eq. (1.8)`, `Eq. (1.9)`,
   `Theorem 8`)**:
   finite sum `dirichletFermionicSum`, odd-conductor convergence
   `tendsto_dirichletFermionicSum_odd` and `tendsto_dirichletFermionicSum_odd_Icc`,
   and explicit $3$-adic counterexamples at even conductor $d = 4$ and at $d = 1$.

## Main declarations

* `profiniteDLimit`, `profiniteDLimitOneRingEquiv`,
  `profiniteDLimitRingEquivProd`, `profiniteDLimit.toZModD`,
  `profiniteDLimit.evalDirichletChar`, `profiniteDLimit.unitLocus`,
  `profiniteDLimit.unitLocus_eq_biUnion_congrCylinder`.
* `dirichletFermionicSum`, `tendsto_dirichletFermionicSum_odd`,
  `tendsto_dirichletFermionicSum_odd_Icc`,
  `dirichletFermionicSum_even_counterexample_padic_three`,
  `dirichletFermionicSum_one_Icc_counterexample_padic_three`.

## Source correspondence

- `lines 353–396` ($X_d$, $X_1 = \mathbb{Z}_p$, $X^*$): `profiniteDLimit`,
  `profiniteDLimitOneRingEquiv`, `profiniteDLimitRingEquivProd`,
  `profiniteDLimit.toZModD`, `profiniteDLimit.congrCylinder`,
  `profiniteDLimit.unitLocus`,
  `profiniteDLimit.unitLocus_eq_biUnion_congrCylinder`.
- `Theorem 7` `Eq. (1.8)`, `Eq. (1.9)`, and `Theorem 8` proof (`main.tex`, lines 723–857):
  `dirichletFermionicSum`, `tendsto_dirichletFermionicSum_odd`,
  `tendsto_dirichletFermionicSum_odd_Icc`,
  `dirichletFermionicSum_even_counterexample_padic_three`,
  `dirichletFermionicSum_one_Icc_counterexample_padic_three`.

## Formalization notes

- **Conductor parity, summation range, and outer exponent in `Eq. (1.8)` (`lines 723–773`)**:
  Splitting the alternating sum over $0 \le y < d p^N$ into $y = j + d q$ uses
  $(-1)^{j + d q} = (-1)^j (-1)^q$, requiring $d$ odd; rewriting $\sum_{j=0}^{d-1}$ as
  $\sum_{j=1}^d$ uses $\chi(0) = \chi(d) = 0$, requiring $d \ge 2$; and canceling $A^d$ from the
  inner integral requires outer exponent $e = -d$ on $A$ (`tendsto_dirichletFermionicSum_odd`).
  Counterexamples on $\mathbb{Q}_3$ at $d = 4$ and $d = 1$ are proved in
  `dirichletFermionicSum_even_counterexample_padic_three` and
  `dirichletFermionicSum_one_Icc_counterexample_padic_three`.
-/

public section

open Filter Finset PadicInt Topology
open scoped Nat

namespace Papers.arxiv_1201_1315

/-! ### 1. Profinite ring $X_d = \varprojlim_N \mathbb{Z} / d p^N \mathbb{Z}$ and unit locus -/

section ProfiniteDLimit

/-- The profinite ring $X_d = \varprojlim_N \mathbb{Z} / d p^N \mathbb{Z}$, realized as the
closed subring of compatible residue sequences in
$\prod_{N : \mathbb{N}} \mathrm{ZMod}(d \cdot p^N)$. -/
@[expose] def profiniteDLimit (p d : ℕ) : Subring (∀ N : ℕ, ZMod (d * p ^ N)) where
  carrier := {x | ∀ ⦃M N : ℕ⦄ (_ : M ≤ N),
    (ZMod.castHom (Nat.mul_dvd_mul_left d (pow_dvd_pow p ‹M ≤ N›)) (ZMod (d * p ^ M))) (x N) = x M}
  zero_mem' _ _ _ := map_zero _
  one_mem' _ _ _ := map_one _
  add_mem' {x y} hx hy M N h := by rw [Pi.add_apply, map_add, hx h, hy h, Pi.add_apply]
  mul_mem' {x y} hx hy M N h := by rw [Pi.mul_apply, map_mul, hx h, hy h, Pi.mul_apply]
  neg_mem' {x} hx M N h := by rw [Pi.neg_apply, map_neg, hx h, Pi.neg_apply]

@[simp, grind =]
theorem mem_profiniteDLimit_iff {p d : ℕ} {x : ∀ N : ℕ, ZMod (d * p ^ N)} :
    x ∈ profiniteDLimit p d ↔
      ∀ ⦃M N : ℕ⦄ (h : M ≤ N),
        (ZMod.castHom (Nat.mul_dvd_mul_left d (pow_dvd_pow p h)) (ZMod (d * p ^ M))) (x N) = x M :=
  Iff.rfl

/-- `profiniteDLimit p d` is a closed subset of the product of discrete quotient rings. -/
theorem isClosed_profiniteDLimit (p d : ℕ) :
    IsClosed (profiniteDLimit p d : Set (∀ N : ℕ, ZMod (d * p ^ N))) := by
  have hcarrier : (profiniteDLimit p d : Set (∀ N : ℕ, ZMod (d * p ^ N))) =
      ⋂ M, ⋂ N, ⋂ h : M ≤ N,
        {x | (ZMod.castHom (Nat.mul_dvd_mul_left d (pow_dvd_pow p h)) (ZMod (d * p ^ M))) (x N) =
          x M} := by
    ext x; simp only [SetLike.mem_coe, mem_profiniteDLimit_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hcarrier]
  exact isClosed_iInter fun M ↦ isClosed_iInter fun N ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply N)) (continuous_apply M)

/-- When $p \ne 0$ and $d \ne 0$, the profinite ring $X_d$ is compact. -/
instance instCompactSpaceProfiniteDLimit (p d : ℕ) [NeZero p] [NeZero d] :
    CompactSpace (profiniteDLimit p d) := by
  have : ∀ N : ℕ, NeZero (d * p ^ N) := fun N ↦
    ⟨mul_ne_zero (NeZero.ne d) (pow_ne_zero N (NeZero.ne p))⟩
  exact isCompact_iff_compactSpace.mp (isClosed_profiniteDLimit p d).isCompact

namespace profiniteDLimit

/-- Canonical level-$N$ projection $X_d \to \mathbb{Z} / d p^N \mathbb{Z}$ as a ring homomorphism.
-/
@[expose] def proj (p d N : ℕ) : profiniteDLimit p d →+* ZMod (d * p ^ N) :=
  (Pi.evalRingHom (fun k : ℕ ↦ ZMod (d * p ^ k)) N).comp (profiniteDLimit p d).subtype

@[simp, grind =]
theorem proj_apply (p d N : ℕ) (x : profiniteDLimit p d) : proj p d N x = x.1 N := rfl

/-- Continuity of the level-$N$ projection `profiniteDLimit.proj`. -/
theorem continuous_proj (p d N : ℕ) : Continuous (proj p d N) :=
  (continuous_apply N).comp continuous_subtype_val

/-- Compatibility of `profiniteDLimit.proj` across levels $M \le N$. -/
theorem castHom_comp_proj (p d : ℕ) {M N : ℕ} (h : M ≤ N) :
    (ZMod.castHom (Nat.mul_dvd_mul_left d (pow_dvd_pow p h)) (ZMod (d * p ^ M))).comp
      (proj p d N) = proj p d M := by
  ext x; exact x.2 h

/-- Canonical projection $X_d \to \mathbb{Z} / d \mathbb{Z}$ as a ring homomorphism. -/
@[expose] def toZModD (p d : ℕ) : profiniteDLimit p d →+* ZMod d :=
  (ZMod.castHom (dvd_mul_right d (p ^ 0)) (ZMod d)).comp (proj p d 0)

@[simp]
theorem toZModD_apply (p d : ℕ) (x : profiniteDLimit p d) :
    toZModD p d x = ZMod.castHom (dvd_mul_right d (p ^ 0)) (ZMod d) (proj p d 0 x) := rfl

/-- Reducing a natural number via `toZModD` agrees with casting to `ZMod d`. -/
theorem toZModD_natCast (p d n : ℕ) :
    toZModD p d (n : profiniteDLimit p d) = (n : ZMod d) :=
  map_natCast (toZModD p d) n

/-- Level-$N$ reduction modulo $d$ agrees with `toZModD`. -/
theorem castHom_d_proj (p d N : ℕ) (x : profiniteDLimit p d) :
    ZMod.castHom (dvd_mul_right d (p ^ N)) (ZMod d) (proj p d N x) = toZModD p d x := by
  have hx0 : ZMod.castHom (Nat.mul_dvd_mul_left d (pow_dvd_pow p (Nat.zero_le N)))
      (ZMod (d * p ^ 0)) (proj p d N x) = proj p d 0 x := x.2 (Nat.zero_le N)
  have hcomp :
      (ZMod.castHom (dvd_mul_right d (p ^ 0)) (ZMod d)).comp
        (ZMod.castHom (Nat.mul_dvd_mul_left d (pow_dvd_pow p (Nat.zero_le N))) (ZMod (d * p ^ 0))) =
      ZMod.castHom (dvd_mul_right d (p ^ N)) (ZMod d) := ZMod.castHom_comp _ _
  have h1 := DFunLike.congr_fun hcomp (proj p d N x)
  rw [RingHom.comp_apply, hx0] at h1
  exact h1.symm

/-- Continuity of `profiniteDLimit.toZModD` into the discrete ring `ZMod d`. -/
theorem continuous_toZModD (p d : ℕ) : Continuous (toZModD p d) :=
  (continuous_of_discreteTopology (f := ZMod.castHom (dvd_mul_right d (p ^ 0)) (ZMod d))).comp
    (continuous_proj p d 0)

/-- Locally constant property of `profiniteDLimit.toZModD`. -/
theorem isLocallyConstant_toZModD (p d : ℕ) : IsLocallyConstant (toZModD p d) :=
  (IsLocallyConstant.iff_continuous _).mpr (continuous_toZModD p d)

/-- Canonical continuous evaluation of any Dirichlet character $\chi$ modulo $d$ on $X_d$. -/
@[expose] def evalDirichletChar (p d : ℕ) {R : Type*} [CommMonoidWithZero R] [TopologicalSpace R]
    (χ : DirichletCharacter R d) : C(profiniteDLimit p d, R) :=
  ⟨fun x ↦ χ (toZModD p d x),
    (continuous_of_discreteTopology (f := χ)).comp (continuous_toZModD p d)⟩

theorem evalDirichletChar_def (p d : ℕ) {R : Type*} [CommMonoidWithZero R] [TopologicalSpace R]
    (χ : DirichletCharacter R d) :
    evalDirichletChar p d χ = ⟨fun x ↦ χ (toZModD p d x),
      (continuous_of_discreteTopology (f := χ)).comp (continuous_toZModD p d)⟩ := rfl

@[simp, grind =]
theorem evalDirichletChar_apply (p d : ℕ) {R : Type*} [CommMonoidWithZero R] [TopologicalSpace R]
    (χ : DirichletCharacter R d) (x : profiniteDLimit p d) :
    evalDirichletChar p d χ x = χ (toZModD p d x) := rfl

/-- Evaluating `evalDirichletChar` on a natural number gives `χ n`. -/
@[grind =]
theorem evalDirichletChar_natCast (p d : ℕ) {R : Type*} [CommMonoidWithZero R] [TopologicalSpace R]
    (χ : DirichletCharacter R d) (n : ℕ) :
    evalDirichletChar p d χ (n : profiniteDLimit p d) = χ n := by
  rw [evalDirichletChar_apply, toZModD_natCast]

/-- Locally constant property of `profiniteDLimit.evalDirichletChar`. -/
theorem isLocallyConstant_evalDirichletChar (p d : ℕ) {R : Type*} [CommMonoidWithZero R]
    [TopologicalSpace R] (χ : DirichletCharacter R d) :
    IsLocallyConstant (evalDirichletChar p d χ) :=
  (isLocallyConstant_toZModD p d).comp χ

/-- Congruence cylinder $a + d p^N \mathbb{Z}_p = \{x \in X_d \mid x \equiv a \pmod{d p^N}\}$. -/
@[expose] def congrCylinder (p d N a : ℕ) : Set (profiniteDLimit p d) :=
  {x | proj p d N x = (a : ZMod (d * p ^ N))}

@[simp, grind =]
theorem mem_congrCylinder_iff {p d N a : ℕ} {x : profiniteDLimit p d} :
    x ∈ congrCylinder p d N a ↔ proj p d N x = (a : ZMod (d * p ^ N)) := Iff.rfl

/-- Every congruence cylinder $a + d p^N \mathbb{Z}_p$ is clopen in $X_d$. -/
theorem isClopen_congrCylinder (p d N a : ℕ) : IsClopen (congrCylinder p d N a) :=
  ⟨isClosed_discrete ({(a : ZMod (d * p ^ N))} : Set _) |>.preimage (continuous_proj p d N),
    isOpen_discrete ({(a : ZMod (d * p ^ N))} : Set _) |>.preimage (continuous_proj p d N)⟩

/-- Canonical projection $X_d \to \mathbb{Z}_p$ reducing level-$N$ coordinates modulo $p^N$. -/
@[expose]
noncomputable def toPadicInt (p : ℕ) [Fact p.Prime] (d : ℕ) : profiniteDLimit p d →+* ℤ_[p] :=
  PadicInt.lift (f := fun N ↦
      (ZMod.castHom (dvd_mul_left (p ^ N) d) (ZMod (p ^ N))).comp (proj p d N))
    fun M N h ↦ by
      rw [← RingHom.comp_assoc, ZMod.castHom_comp,
        ← ZMod.castHom_comp (dvd_mul_left (p ^ M) d) (Nat.mul_dvd_mul_left d (pow_dvd_pow p h)),
        RingHom.comp_assoc, castHom_comp_proj p d h]

@[simp]
theorem toZModPow_toPadicInt (p : ℕ) [Fact p.Prime] (d N : ℕ) (x : profiniteDLimit p d) :
    PadicInt.toZModPow N (toPadicInt p d x) =
      ZMod.castHom (dvd_mul_left (p ^ N) d) (ZMod (p ^ N)) (proj p d N x) :=
  DFunLike.congr_fun (PadicInt.lift_spec _ N) x

/-- Continuity of `profiniteDLimit.toPadicInt`. -/
theorem continuous_toPadicInt (p : ℕ) [Fact p.Prime] (d : ℕ) : Continuous (toPadicInt p d) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt p hε
  have hproj_eq : ∀ᶠ y in 𝓝 x, proj p d N y = proj p d N x :=
    (isOpen_discrete {proj p d N x}).preimage (continuous_proj p d N) |>.mem_nhds rfl
  refine hproj_eq.mono fun y hy ↦ ?_
  rw [dist_eq_norm]
  exact (show ‖toPadicInt p d y - toPadicInt p d x‖ ≤ (p : ℝ) ^ (-(N : ℤ)) by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, toZModPow_toPadicInt, toZModPow_toPadicInt, hy, sub_self]).trans_lt hN

/-- The $p$-adic unit locus $X^* \subseteq X_d$, consisting of elements whose image in
$\mathbb{Z}_p$ is a $p$-adic unit. -/
@[expose] def unitLocus (p : ℕ) [Fact p.Prime] (d : ℕ) : Set (profiniteDLimit p d) :=
  {x | IsUnit (toPadicInt p d x)}

@[simp, grind =]
theorem mem_unitLocus_iff {p : ℕ} [Fact p.Prime] {d : ℕ} {x : profiniteDLimit p d} :
    x ∈ unitLocus p d ↔ IsUnit (toPadicInt p d x) := Iff.rfl

/-- Decomposition of $X^*$ as the union of congruence cylinders: for $d \ge 1$,
$X^* = \bigcup_{0 < a < d p,\; \gcd(a, p) = 1} (a + d p \mathbb{Z}_p)$. -/
theorem unitLocus_eq_biUnion_congrCylinder (p : ℕ) [hp : Fact p.Prime] {d : ℕ} (hd : 0 < d) :
    unitLocus p d =
      ⋃ a ∈ (Finset.Ioo 0 (d * p)).filter (fun a ↦ a.Coprime p), congrCylinder p d 1 a := by
  have hdp_pos : 0 < d * p ^ 1 := by simpa [pow_one] using mul_pos hd hp.out.pos
  have : NeZero (d * p ^ 1) := ⟨hdp_pos.ne'⟩
  have : NeZero p := ⟨hp.out.ne_zero⟩
  ext x
  simp only [mem_unitLocus_iff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_Ioo,
    mem_congrCylinder_iff]
  have hu_iff : IsUnit (toPadicInt p d x) ↔ IsUnit (PadicInt.toZMod (toPadicInt p d x)) := by
    rw [← not_iff_not, ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod,
      RingHom.mem_ker]
    exact ⟨fun h0 hunit ↦ by rw [h0] at hunit; exact not_isUnit_zero hunit,
      fun hnot ↦ by_contra fun h0 ↦ hnot (Ne.isUnit h0)⟩
  have hzmod1 : PadicInt.toZMod (toPadicInt p d x) =
      ZMod.castHom (by simp [pow_one] : p ∣ d * p ^ 1) (ZMod p) (proj p d 1 x) := by
    have hcast1 : ∀ y : ℤ_[p],
        ZMod.castHom (by simp : p ∣ p ^ 1) (ZMod p) (PadicInt.toZModPow 1 y) =
          PadicInt.toZMod y := fun y ↦ by
      have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.out.ne_zero⟩
      set a : ℕ := (PadicInt.toZModPow 1 y).val
      have ha : (a : ZMod (p ^ 1)) = PadicInt.toZModPow 1 y := ZMod.natCast_zmod_val _
      have hker : y - (a : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
        rw [RingHom.mem_ker, map_sub, map_natCast, ha, sub_self]
      rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p,
        ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero] at hker
      rw [← ha, map_natCast, hker]
    rw [← hcast1 (toPadicInt p d x), toZModPow_toPadicInt]
    exact DFunLike.congr_fun (ZMod.castHom_comp (by simp : p ∣ p ^ 1)
      (dvd_mul_left (p ^ 1) d)) (proj p d 1 x)
  rw [hu_iff, hzmod1]
  refine ⟨fun hunit ↦ ?_, fun ⟨a, ⟨_, hcop⟩, hproj⟩ ↦ ?_⟩
  · set r : ZMod (d * p ^ 1) := proj p d 1 x
    have ha_cast : (r.val : ZMod (d * p ^ 1)) = r := ZMod.natCast_zmod_val r
    have hcop : r.val.Coprime p := by
      rw [← ZMod.isUnit_iff_coprime r.val p]; rwa [← ha_cast, map_natCast] at hunit
    refine ⟨r.val, ⟨⟨Nat.pos_of_ne_zero fun ha0 ↦ hp.out.ne_one
      (by rwa [ha0, Nat.coprime_zero_left] at hcop), by simpa [pow_one] using r.val_lt⟩, hcop⟩,
      ha_cast.symm⟩
  · rw [hproj, map_natCast]; exact (ZMod.isUnit_iff_coprime a p).mpr hcop

end profiniteDLimit

/-- Canonical ring homomorphism $\mathbb{Z}_p \to X_1$. -/
@[expose] noncomputable def padicIntToProfiniteDLimitOne (p : ℕ) [Fact p.Prime] :
    ℤ_[p] →+* profiniteDLimit p 1 where
  toFun z := ⟨fun N ↦ (ZMod.ringEquivCongr (one_mul (p ^ N))).symm (PadicInt.toZModPow N z),
    fun M N h ↦ by
      have hc : (ZMod.castHom (Nat.mul_dvd_mul_left 1 (pow_dvd_pow p h))
          (ZMod (1 * p ^ M))).comp
          (ZMod.ringEquivCongr (one_mul (p ^ N))).symm.toRingHom =
          (ZMod.ringEquivCongr (one_mul (p ^ M))).symm.toRingHom.comp
          (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ M))) := RingHom.ext_zmod _ _
      have h1 := DFunLike.congr_fun hc (PadicInt.toZModPow N z)
      rw [RingHom.comp_apply, RingHom.comp_apply] at h1
      dsimp only
      rw [← PadicInt.cast_toZModPow M N h z]
      exact h1⟩
  map_one' := Subtype.ext <| funext fun N ↦ by
    change (ZMod.ringEquivCongr (one_mul (p ^ N))).symm (PadicInt.toZModPow N 1) = 1
    rw [map_one]; exact map_one _
  map_mul' a b := Subtype.ext <| funext fun N ↦ by
    change (ZMod.ringEquivCongr (one_mul (p ^ N))).symm (PadicInt.toZModPow N (a * b)) = _
    rw [map_mul, map_mul]; rfl
  map_zero' := Subtype.ext <| funext fun N ↦ by
    change (ZMod.ringEquivCongr (one_mul (p ^ N))).symm (PadicInt.toZModPow N 0) = 0
    rw [map_zero]; exact map_zero _
  map_add' a b := Subtype.ext <| funext fun N ↦ by
    change (ZMod.ringEquivCongr (one_mul (p ^ N))).symm (PadicInt.toZModPow N (a + b)) = _
    rw [map_add, map_add]; rfl

/-- Canonical ring isomorphism $X_1 \simeq_{\mathrm{ring}} \mathbb{Z}_p$ ($X_1 = \mathbb{Z}_p$). -/
@[expose] noncomputable def profiniteDLimitOneRingEquiv (p : ℕ) [Fact p.Prime] :
    profiniteDLimit p 1 ≃+* ℤ_[p] where
  toFun := profiniteDLimit.toPadicInt p 1
  invFun := padicIntToProfiniteDLimitOne p
  left_inv x := Subtype.ext <| funext fun N ↦ by
    change (ZMod.ringEquivCongr (one_mul (p ^ N))).symm
      (PadicInt.toZModPow N (profiniteDLimit.toPadicInt p 1 x)) = x.1 N
    rw [profiniteDLimit.toZModPow_toPadicInt]
    exact DFunLike.congr_fun (RingHom.ext_zmod
      ((ZMod.ringEquivCongr (one_mul (p ^ N))).symm.toRingHom.comp
        (ZMod.castHom (dvd_mul_left (p ^ N) 1) (ZMod (p ^ N)))) (RingHom.id _)) (x.1 N)
  right_inv z := PadicInt.ext_of_toZModPow.mp fun N ↦ by
    rw [profiniteDLimit.toZModPow_toPadicInt]
    change (ZMod.castHom (dvd_mul_left (p ^ N) 1) (ZMod (p ^ N)))
      ((ZMod.ringEquivCongr (one_mul (p ^ N))).symm (PadicInt.toZModPow N z)) = _
    exact DFunLike.congr_fun (RingHom.ext_zmod
      ((ZMod.castHom (dvd_mul_left (p ^ N) 1) (ZMod (p ^ N))).comp
        (ZMod.ringEquivCongr (one_mul (p ^ N))).symm.toRingHom) (RingHom.id _))
      (PadicInt.toZModPow N z)
  map_mul' := map_mul _
  map_add' := map_add _

private lemma chineseRemainder_fst {m n : ℕ} (h : m.Coprime n) (z : ZMod (m * n)) :
    (ZMod.chineseRemainder h z).1 = ZMod.castHom (dvd_mul_right m n) (ZMod m) z := by
  change (ZMod.castHom (show m.lcm n ∣ m * n by simp [Nat.lcm_dvd_iff]) (ZMod m × ZMod n) z).1
    = _
  exact DFunLike.congr_fun
    (RingHom.ext_zmod
      ((RingHom.fst (ZMod m) (ZMod n)).comp
        (ZMod.castHom (show m.lcm n ∣ m * n by simp [Nat.lcm_dvd_iff]) (ZMod m × ZMod n)))
      (ZMod.castHom (dvd_mul_right m n) (ZMod m))) z

private lemma chineseRemainder_snd {m n : ℕ} (h : m.Coprime n) (z : ZMod (m * n)) :
    (ZMod.chineseRemainder h z).2 = ZMod.castHom (dvd_mul_left n m) (ZMod n) z := by
  change (ZMod.castHom (show m.lcm n ∣ m * n by simp [Nat.lcm_dvd_iff]) (ZMod m × ZMod n) z).2
    = _
  exact DFunLike.congr_fun
    (RingHom.ext_zmod
      ((RingHom.snd (ZMod m) (ZMod n)).comp
        (ZMod.castHom (show m.lcm n ∣ m * n by simp [Nat.lcm_dvd_iff]) (ZMod m × ZMod n)))
      (ZMod.castHom (dvd_mul_left n m) (ZMod n))) z

/-- Canonical CRT ring homomorphism $(\mathbb{Z} / d \mathbb{Z}) \times \mathbb{Z}_p \to X_d$. -/
@[expose] noncomputable def prodToProfiniteDLimit (p : ℕ) [Fact p.Prime] {d : ℕ}
    (hcop : d.Coprime p) : ZMod d × ℤ_[p] →+* profiniteDLimit p d where
  toFun y := ⟨fun N ↦ (ZMod.chineseRemainder (hcop.pow_right N)).symm
    (y.1, PadicInt.toZModPow N y.2), fun M N h ↦ by
      set zN := (ZMod.chineseRemainder (hcop.pow_right N)).symm (y.1, PadicInt.toZModPow N y.2)
      apply (ZMod.chineseRemainder (hcop.pow_right M)).injective
      have hzN := (ZMod.chineseRemainder (hcop.pow_right N)).apply_symm_apply
        (y.1, PadicInt.toZModPow N y.2)
      rw [(ZMod.chineseRemainder (hcop.pow_right M)).apply_symm_apply]; apply Prod.ext
      · rw [chineseRemainder_fst]
        have hcomp : (ZMod.castHom (dvd_mul_right d (p ^ M)) (ZMod d)).comp
            (ZMod.castHom (Nat.mul_dvd_mul_left d (pow_dvd_pow p h)) (ZMod (d * p ^ M))) =
            ZMod.castHom (dvd_mul_right d (p ^ N)) (ZMod d) := ZMod.castHom_comp _ _
        exact (DFunLike.congr_fun hcomp zN).trans
          ((chineseRemainder_fst (hcop.pow_right N) zN).symm.trans (congrArg Prod.fst hzN))
      · rw [chineseRemainder_snd]
        have hcomp : (ZMod.castHom (dvd_mul_left (p ^ M) d) (ZMod (p ^ M))).comp
            (ZMod.castHom (Nat.mul_dvd_mul_left d (pow_dvd_pow p h)) (ZMod (d * p ^ M))) =
            (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ M))).comp
              (ZMod.castHom (dvd_mul_left (p ^ N) d) (ZMod (p ^ N))) := by
          rw [ZMod.castHom_comp, ZMod.castHom_comp]
        have h2 := congrArg Prod.snd hzN; rw [chineseRemainder_snd] at h2
        have h1 := DFunLike.congr_fun hcomp zN
        rw [RingHom.comp_apply, RingHom.comp_apply, h2] at h1
        exact h1.trans (PadicInt.cast_toZModPow M N h y.2)⟩
  map_one' := Subtype.ext <| funext fun N ↦ by
    change (ZMod.chineseRemainder (hcop.pow_right N)).symm (1, PadicInt.toZModPow N 1) = _
    rw [map_one]; exact map_one (ZMod.chineseRemainder (hcop.pow_right N)).symm
  map_mul' a b := Subtype.ext <| funext fun N ↦ by
    change (ZMod.chineseRemainder (hcop.pow_right N)).symm
      (a.1 * b.1, PadicInt.toZModPow N (a.2 * b.2)) = _
    rw [map_mul, ← Prod.mk_mul_mk, map_mul]; rfl
  map_zero' := Subtype.ext <| funext fun N ↦ by
    change (ZMod.chineseRemainder (hcop.pow_right N)).symm (0, PadicInt.toZModPow N 0) = _
    rw [map_zero]; exact map_zero (ZMod.chineseRemainder (hcop.pow_right N)).symm
  map_add' a b := Subtype.ext <| funext fun N ↦ by
    change (ZMod.chineseRemainder (hcop.pow_right N)).symm
      (a.1 + b.1, PadicInt.toZModPow N (a.2 + b.2)) = _
    rw [map_add, ← Prod.mk_add_mk, map_add]; rfl

/-- Chinese Remainder Theorem ring isomorphism
$X_d \simeq_{\mathrm{ring}} (\mathbb{Z} / d \mathbb{Z}) \times \mathbb{Z}_p$ when
$\gcd(d, p) = 1$. -/
@[expose] noncomputable def profiniteDLimitRingEquivProd (p : ℕ) [Fact p.Prime] {d : ℕ}
    (hcop : d.Coprime p) : profiniteDLimit p d ≃+* ZMod d × ℤ_[p] where
  toFun x := (profiniteDLimit.toZModD p d x, profiniteDLimit.toPadicInt p d x)
  invFun := prodToProfiniteDLimit p hcop
  left_inv x := Subtype.ext <| funext fun N ↦ by
    apply (ZMod.chineseRemainder (hcop.pow_right N)).injective
    change ZMod.chineseRemainder (hcop.pow_right N)
      ((ZMod.chineseRemainder (hcop.pow_right N)).symm
        (profiniteDLimit.toZModD p d x, PadicInt.toZModPow N (profiniteDLimit.toPadicInt p d x))) =
      ZMod.chineseRemainder (hcop.pow_right N) (x.1 N)
    rw [(ZMod.chineseRemainder (hcop.pow_right N)).apply_symm_apply]
    exact Prod.ext
      ((profiniteDLimit.castHom_d_proj p d N x).symm.trans
        (chineseRemainder_fst (hcop.pow_right N) (x.1 N)).symm)
      ((profiniteDLimit.toZModPow_toPadicInt p d N x).trans
        (chineseRemainder_snd (hcop.pow_right N) (x.1 N)).symm)
  right_inv y := Prod.ext
    (by
      change ZMod.castHom (dvd_mul_right d (p ^ 0)) (ZMod d)
        ((ZMod.chineseRemainder (hcop.pow_right 0)).symm (y.1, PadicInt.toZModPow 0 y.2)) = y.1
      rw [← chineseRemainder_fst (hcop.pow_right 0),
        (ZMod.chineseRemainder (hcop.pow_right 0)).apply_symm_apply])
    (PadicInt.ext_of_toZModPow.mp fun N ↦ by
      rw [profiniteDLimit.toZModPow_toPadicInt]
      change ZMod.castHom (dvd_mul_left (p ^ N) d) (ZMod (p ^ N))
        ((ZMod.chineseRemainder (hcop.pow_right N)).symm (y.1, PadicInt.toZModPow N y.2)) = _
      rw [← chineseRemainder_snd (hcop.pow_right N),
        (ZMod.chineseRemainder (hcop.pow_right N)).apply_symm_apply])
  map_mul' a b := Prod.ext (map_mul _ a b) (map_mul _ a b)
  map_add' a b := Prod.ext (map_add _ a b) (map_add _ a b)

end ProfiniteDLimit

/-! ### 2. Dirichlet-twisted fermionic Riemann sums, odd-$d$ limit, and counterexamples -/

section DirichletFermionicSums

/-- Finite Dirichlet-twisted fermionic Riemann sum at level $N$:
$S_N(e) = A^e (t / 2)^k \sum_{y=0}^{d p^N - 1} \chi(y) (-1)^{y+1} (B / A)^y \exp((x + y) t)
(-1)^y$, parameterized by the outer exponent $e \in \mathbb{Z}$ on $A$. -/
@[expose]
noncomputable def dirichletFermionicSum (p d : ℕ) {K : Type*} [Field K] [TopologicalSpace K]
    (χ : DirichletCharacter K d) (e : ℤ) (A B x t : K) (k N : ℕ) : K :=
  A ^ e * (t / 2) ^ k *
    ∑ y ∈ Finset.range (d * p ^ N),
      χ y * (-1 : K) ^ (y + 1) * (B / A) ^ y * Padic.exp ((x + (y : K)) * t) * (-1 : K) ^ y

theorem dirichletFermionicSum_def (p d : ℕ) {K : Type*} [Field K] [TopologicalSpace K]
    (χ : DirichletCharacter K d) (e : ℤ) (A B x t : K) (k N : ℕ) :
    dirichletFermionicSum p d χ e A B x t k N =
      A ^ e * (t / 2) ^ k *
        ∑ y ∈ Finset.range (d * p ^ N),
          χ y * (-1 : K) ^ (y + 1) * (B / A) ^ y *
            Padic.exp ((x + (y : K)) * t) * (-1 : K) ^ y := rfl

section OddDLimit

private lemma sum_range_mul_split_right {G : Type*} [AddCommMonoid G] (g : ℕ → G) (d M : ℕ) :
    ∑ y ∈ Finset.range (d * M), g y =
      ∑ j ∈ Finset.range d, ∑ q ∈ Finset.range M, g (j + d * q) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_range_succ, add_comm (d * M) j]

/-- For odd $d$ and $\lVert B / A + 1 \rVert < 1$, $\lVert B^d / A^d + 1 \rVert < 1$. -/
theorem norm_pow_div_pow_add_one_lt_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {d : ℕ} (hd : Odd d) {A B : K} (hBA : ‖B / A + 1‖ < 1) :
    ‖B ^ d / A ^ d + 1‖ < 1 := by
  have hu : ‖-(B / A) - 1‖ < 1 := by rwa [show -(B / A) - 1 = -(B / A + 1) by ring, norm_neg]
  have hud : ‖(-(B / A)) ^ d - 1‖ < 1 := by
    simpa only [zpow_natCast] using norm_zpow_sub_one_lt_one hu d
  rwa [hd.neg_pow, div_pow, show -(B ^ d / A ^ d) - 1 = -(B ^ d / A ^ d + 1) by ring,
    norm_neg] at hud

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- General odd-conductor Dirichlet-twisted fermionic limit (Theorem 7, Eq. (1.8) / equation 32,
`main.tex:723–773`): for odd prime $p \ne 2$, odd $d \in \mathbb{N}$,
$\chi : \mathrm{DirichletCharacter}\; K\; d$, $e \in \mathbb{Z}$, $A \ne 0$,
$\lVert B / A + 1 \rVert < 1$, and $\max(1, \lVert x \rVert) \lVert t \rVert < r_p$,
`dirichletFermionicSum p d χ e A B x t k` converges as $N \to \infty$ to
$2 A^{e + d} (t / 2)^k \sum_{j=0}^{d-1} \frac{\chi(j) (B / A)^j \exp((x + j) t)}{B^d \exp(d t) -
A^d}$. -/
theorem tendsto_dirichletFermionicSum_odd (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (χ : DirichletCharacter K d) (e : ℤ) {A B x t : K} (k : ℕ) (hA : A ≠ 0)
    (hBA : ‖B / A + 1‖ < 1) (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    Tendsto (fun N : ℕ ↦ dirichletFermionicSum p d χ e A B x t k N) atTop
      (𝓝 (2 * A ^ (e + (d : ℤ)) * (t / 2) ^ k * ∑ j ∈ Finset.range d,
        (χ j * (B / A) ^ j * Padic.exp ((x + (j : K)) * t)) /
          (B ^ d * Padic.exp ((d : K) * t) - A ^ d))) := by
  have ht_only : ‖t‖ < Padic.expRadius p :=
    (le_mul_of_one_le_left (norm_nonneg t) (le_max_left 1 ‖x‖)).trans_lt ht
  have hdt : ‖(d : K) * t‖ < Padic.expRadius p := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg t)
      (IsUltrametricDist.norm_natCast_le_one K d)).trans_lt ht_only
  have hdt0 : max 1 ‖(0 : K)‖ * ‖(d : K) * t‖ < Padic.expRadius p := by simpa using hdt
  have hBAd : ‖B ^ d / A ^ d + 1‖ < 1 := norm_pow_div_pow_add_one_lt_one hd hBA
  set g : C(ℤ_[p], K) := twistedFermionicExpCont (IsPPowerRoot.one p) hBAd hdt0
  have hIg : fermionicIntegral p hp2 (K := K) g =
      2 * A ^ d / (B ^ d * Padic.exp ((d : K) * t) - A ^ d) := by
    simpa only [g, one_mul, zero_mul, Padic.exp_zero, mul_one] using
      fermionicIntegral_twistedFermionicExpCont hp2 (IsPPowerRoot.one p) (pow_ne_zero d hA) hBAd
        hdt0
  have hterm_eq : ∀ N : ℕ, dirichletFermionicSum p d χ e A B x t k N =
      A ^ e * (t / 2) ^ k * ∑ j ∈ Finset.range d,
        (χ j * (B / A) ^ j * Padic.exp ((x + (j : K)) * t)) *
          (∑ q ∈ Finset.range (p ^ N), (-1 : K) ^ q • g (q : ℤ_[p])) := fun N ↦ by
    rw [dirichletFermionicSum_def, sum_range_mul_split_right _ d (p ^ N)]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hpar : (-1 : K) ^ (j + d * q + 1) * (-1 : K) ^ (j + d * q) =
        (-1 : K) ^ (q + 1) * (-1 : K) ^ q := by
      rw [← pow_add, ← pow_add,
        show j + d * q + 1 + (j + d * q) = 2 * (j + d * q) + 1 by omega,
        show q + 1 + q = 2 * q + 1 by omega,
        pow_succ, pow_succ, pow_mul, pow_mul, neg_one_sq, one_pow, one_pow]
    have hchi : χ ((j + d * q : ℕ) : ZMod d) = χ (j : ZMod d) := by congr 1; push_cast; simp
    have hxj : ‖(x + (j : K)) * t‖ < Padic.expRadius p := by
      rw [norm_mul]
      have hle : ‖x + (j : K)‖ ≤ max 1 ‖x‖ :=
        (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_max_right 1 ‖x‖)
          ((IsUltrametricDist.norm_natCast_le_one K j).trans (le_max_left 1 ‖x‖)))
      exact (mul_le_mul_of_nonneg_right hle (norm_nonneg t)).trans_lt ht
    have hdqt : ‖(q : K) * ((d : K) * t)‖ < Padic.expRadius p := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (IsUltrametricDist.norm_natCast_le_one K q)).trans_lt hdt
    have hexp_split : Padic.exp ((x + ((j + d * q : ℕ) : K)) * t) =
        Padic.exp ((x + (j : K)) * t) * Padic.exp ((q : K) * ((d : K) * t)) := by
      rw [← Padic.exp_add hxj hdqt]; congr 1; push_cast; ring
    simp only [g, smul_eq_mul, twistedFermionicExpCont_apply, padicTorsionChar_one_left, one_mul,
      fermionicSignedPow_natCast, zero_add, PadicInt.coe_natCast, map_natCast]
    rw [hchi, hexp_split, pow_add (B / A) j (d * q), pow_mul (B / A) d q, div_pow B A d]
    calc χ j * (-1 : K) ^ (j + d * q + 1) * ((B / A) ^ j * (B ^ d / A ^ d) ^ q) *
            (Padic.exp ((x + (j : K)) * t) * Padic.exp ((q : K) * ((d : K) * t))) *
            (-1 : K) ^ (j + d * q)
        = (χ j * (B / A) ^ j * Padic.exp ((x + (j : K)) * t)) *
            (((-1 : K) ^ (j + d * q + 1) * (-1 : K) ^ (j + d * q)) * (B ^ d / A ^ d) ^ q *
              Padic.exp ((q : K) * ((d : K) * t))) := by ring
      _ = (χ j * (B / A) ^ j * Padic.exp ((x + (j : K)) * t)) *
            ((-1 : K) ^ q * ((-1 : K) ^ (q + 1) * (B ^ d / A ^ d) ^ q *
              Padic.exp ((q : K) * ((d : K) * t)))) := by rw [hpar]; ring
  have htend_sum := ((tendsto_finsetSum (Finset.range d) fun j _ ↦
    (tendsto_fermionicSum hp2 (K := K) g).const_mul
      (χ j * (B / A) ^ j * Padic.exp ((x + (j : K)) * t))).const_mul (A ^ e * (t / 2) ^ k))
  have htarget : A ^ e * (t / 2) ^ k * ∑ j ∈ Finset.range d,
        (χ j * (B / A) ^ j * Padic.exp ((x + (j : K)) * t)) *
          fermionicIntegral p hp2 (K := K) g =
      2 * A ^ (e + (d : ℤ)) * (t / 2) ^ k * ∑ j ∈ Finset.range d,
        (χ j * (B / A) ^ j * Padic.exp ((x + (j : K)) * t)) /
          (B ^ d * Padic.exp ((d : K) * t) - A ^ d) := by
    rw [hIg, ← Finset.sum_mul, zpow_add₀ hA, zpow_natCast, ← Finset.sum_div]; ring
  rw [← htarget]
  exact htend_sum.congr fun N ↦ (hterm_eq N).symm

/-- Normalized odd-conductor Dirichlet-twisted fermionic limit at $e = -d$, $x = 0$, and
$d \ge 2$. -/
theorem tendsto_dirichletFermionicSum_odd_Icc (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d) (hd2 : 2 ≤ d)
    (χ : DirichletCharacter K d) {A B t : K} (k : ℕ) (hA : A ≠ 0) (hBA : ‖B / A + 1‖ < 1)
    (ht : ‖t‖ < Padic.expRadius p) :
    Tendsto (fun N : ℕ ↦ dirichletFermionicSum p d χ (-(d : ℤ)) A B 0 t k N) atTop
      (𝓝 (2 * (t / 2) ^ k * ∑ j ∈ Finset.Icc 1 d,
        (χ (j : ZMod d) * (B / A) ^ j * Padic.exp ((j : K) * t)) /
          (B ^ d * Padic.exp ((d : K) * t) - A ^ d))) := by
  have ht0 : max 1 ‖(0 : K)‖ * ‖t‖ < Padic.expRadius p := by simpa using ht
  have hbase := tendsto_dirichletFermionicSum_odd hp2 hd χ (-(d : ℤ)) k hA hBA ht0
  rw [neg_add_cancel, zpow_zero, mul_one] at hbase
  have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
  have hchi0 : χ (0 : ZMod d) = 0 := MulChar.map_nonunit χ not_isUnit_zero
  have hsum_eq : (∑ j ∈ Finset.range d,
        (χ (j : ZMod d) * (B / A) ^ j * Padic.exp ((0 + (j : K)) * t)) /
          (B ^ d * Padic.exp ((d : K) * t) - A ^ d)) =
      ∑ j ∈ Finset.Icc 1 d,
        (χ (j : ZMod d) * (B / A) ^ j * Padic.exp ((j : K) * t)) /
          (B ^ d * Padic.exp ((d : K) * t) - A ^ d) := by
    have hrange : Finset.range d = insert 0 (Finset.Icc 1 (d - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hIcc : Finset.Icc 1 d = insert d (Finset.Icc 1 (d - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h0_mem : (0 : ℕ) ∉ Finset.Icc 1 (d - 1) := by simp
    have hd_mem : d ∉ Finset.Icc 1 (d - 1) := by simp; omega
    rw [hrange, hIcc, Finset.sum_insert h0_mem, Finset.sum_insert hd_mem]
    simp only [Nat.cast_zero, hchi0, zero_mul, zero_div, zero_add, ZMod.natCast_self]
  rwa [hsum_eq] at hbase

end OddDLimit

section Counterexamples

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Primitive Dirichlet character modulo $4$ valued in $\mathbb{Q}_3$ ($\chi_4(1) = 1$,
$\chi_4(3) = -1$). -/
noncomputable def dirichletCharFourPadicThree : DirichletCharacter ℚ_[3] 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℚ_[3])

private lemma norm_three_lt_expRadius_three : ‖(3 : ℚ_[3])‖ < Padic.expRadius 3 := by
  have h3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 3)
  rw [h3]; exact Padic.inv_lt_expRadius (by decide)

private lemma exp_natCast_mul_three (m : ℕ) :
    Padic.exp ((m : ℚ_[3]) * 3) = (Padic.exp (3 : ℚ_[3])) ^ m := by
  have h3_rad := norm_three_lt_expRadius_three
  induction m with
  | zero => simp
  | succ m ih =>
    have hm3 : ‖(m : ℚ_[3]) * 3‖ < Padic.expRadius 3 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (IsUltrametricDist.norm_natCast_le_one ℚ_[3] m)).trans_lt h3_rad
    rw [Nat.cast_succ, add_mul, one_mul, Padic.exp_add hm3 h3_rad, ih, pow_succ]

private lemma exp_six_eq_sq : Padic.exp (6 : ℚ_[3]) = (Padic.exp (3 : ℚ_[3])) ^ 2 := by
  rw [show (6 : ℚ_[3]) = ((2 : ℕ) : ℚ_[3]) * 3 by norm_num]; exact exp_natCast_mul_three 2

private lemma exp_nine_eq_cube : Padic.exp (9 : ℚ_[3]) = (Padic.exp (3 : ℚ_[3])) ^ 3 := by
  rw [show (9 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) * 3 by norm_num]; exact exp_natCast_mul_three 3

private lemma exp_twelve_eq_pow_four : Padic.exp (12 : ℚ_[3]) = (Padic.exp (3 : ℚ_[3])) ^ 4 := by
  rw [show (12 : ℚ_[3]) = ((4 : ℕ) : ℚ_[3]) * 3 by norm_num]; exact exp_natCast_mul_three 4

private lemma chi4_padic_nat (n : ℕ) :
    dirichletCharFourPadicThree (n : ZMod 4) =
      if n % 2 = 0 then (0 : ℚ_[3]) else if n % 4 = 1 then 1 else -1 := by
  change (ZMod.χ₄ (n : ZMod 4) : ℚ_[3]) = _
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> simp

private lemma dirichletFermionicSum_four_closed (e : ℤ) (N : ℕ) :
    dirichletFermionicSum 3 4 dirichletCharFourPadicThree e 1 (-1) 0 3 0 N =
      Padic.exp (3 : ℚ_[3]) * (1 - ((Padic.exp (3 : ℚ_[3])) ^ 2) ^ (2 * 3 ^ N)) /
        (1 + (Padic.exp (3 : ℚ_[3])) ^ 2) := by
  set χ₄ := dirichletCharFourPadicThree
  have h6_rad : ‖(6 : ℚ_[3])‖ < Padic.expRadius 3 := by
    rw [show (6 : ℚ_[3]) = ((2 : ℕ) : ℚ_[3]) * 3 by norm_num, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one ℚ_[3] 2)).trans_lt norm_three_lt_expRadius_three
  have he6_add_one : 1 + (Padic.exp (3 : ℚ_[3])) ^ 2 ≠ 0 := by
    rw [← exp_six_eq_sq]
    have hlt := (Padic.norm_exp_sub_one_eq h6_rad).trans_lt (h6_rad.trans Padic.expRadius_lt_one)
    simpa only [zpow_one] using one_add_zpow_ne_zero (p := 3) (by decide) hlt 1
  rw [dirichletFermionicSum_def]
  simp only [one_zpow, pow_zero, mul_one, one_mul, zero_add, div_one]
  have hpair : ∑ y ∈ Finset.range (4 * 3 ^ N),
        χ₄ (y : ZMod 4) * (-1 : ℚ_[3]) ^ (y + 1) * (-1 : ℚ_[3]) ^ y *
          Padic.exp ((y : ℚ_[3]) * 3) * (-1 : ℚ_[3]) ^ y =
      ∑ q ∈ Finset.range (2 * 3 ^ N),
        Padic.exp (3 : ℚ_[3]) * (-(Padic.exp (3 : ℚ_[3])) ^ 2) ^ q := by
    rw [show 4 * 3 ^ N = 2 * (2 * 3 ^ N) by ring, sum_range_mul_split_right _ 2 (2 * 3 ^ N),
      Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_eq_zero fun q _ ↦ by
        have hc0 : χ₄ ((0 + 2 * q : ℕ) : ZMod 4) = 0 := by
          rw [chi4_padic_nat, zero_add, Nat.mul_mod_right]; simp
        rw [hc0]; ring, zero_add]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hchi_odd : χ₄ ((1 + 2 * q : ℕ) : ZMod 4) = (-1 : ℚ_[3]) ^ q := by
      change (ZMod.χ₄ ((1 + 2 * q : ℕ) : ZMod 4) : ℚ_[3]) = (-1 : ℚ_[3]) ^ q
      rw [ZMod.χ₄_eq_neg_one_pow (by omega), show (1 + 2 * q) / 2 = q by omega]; push_cast; rfl
    have hsign_odd : (-1 : ℚ_[3]) ^ (1 + 2 * q + 1) * (-1 : ℚ_[3]) ^ (1 + 2 * q) *
        (-1 : ℚ_[3]) ^ (1 + 2 * q) = 1 := by
      rw [← pow_add, ← pow_add,
        show 1 + 2 * q + 1 + (1 + 2 * q) + (1 + 2 * q) = 2 * (3 * q + 2) by omega,
        pow_mul, neg_one_sq, one_pow]
    rw [hchi_odd, exp_natCast_mul_three (1 + 2 * q)]
    calc (-1 : ℚ_[3]) ^ q * (-1 : ℚ_[3]) ^ (1 + 2 * q + 1) * (-1 : ℚ_[3]) ^ (1 + 2 * q) *
            (Padic.exp (3 : ℚ_[3])) ^ (1 + 2 * q) * (-1 : ℚ_[3]) ^ (1 + 2 * q)
        = (-1 : ℚ_[3]) ^ q * ((-1 : ℚ_[3]) ^ (1 + 2 * q + 1) * (-1 : ℚ_[3]) ^ (1 + 2 * q) *
            (-1 : ℚ_[3]) ^ (1 + 2 * q)) *
            ((Padic.exp (3 : ℚ_[3])) ^ 1 * (Padic.exp (3 : ℚ_[3])) ^ (2 * q)) := by
          rw [← pow_add]; ring
      _ = Padic.exp (3 : ℚ_[3]) * (-(Padic.exp (3 : ℚ_[3])) ^ 2) ^ q := by
          rw [hsign_odd, mul_one, pow_one, pow_mul, neg_eq_neg_one_mul ((Padic.exp 3) ^ 2),
            mul_pow]; ring
  rw [hpair, ← Finset.mul_sum, eq_div_iff he6_add_one]
  have hg := geom_sum_mul (-(Padic.exp (3 : ℚ_[3])) ^ 2) (2 * 3 ^ N)
  rw [pow_mul (-(Padic.exp (3 : ℚ_[3])) ^ 2) 2 (3 ^ N), neg_sq,
    ← pow_mul ((Padic.exp (3 : ℚ_[3])) ^ 2) 2 (3 ^ N)] at hg
  linear_combination -Padic.exp (3 : ℚ_[3]) * hg

/-- Even-conductor counterexample on $\mathbb{Q}_3$ (`p = 3`, `d = 4`, $\gcd(3, 4) = 1$):
for the primitive character $\chi_4$ of conductor $4$, $A = 1$, $B = -1$, $t = 3 \in \mathbb{Q}_3$
($\lVert 3 \rVert_3 < r_3$), and every $k \in \mathbb{N}$ (in particular $k = 1 \ge 1$), the finite
fermionic sums `dirichletFermionicSum 3 4 χ₄ e 1 (-1) 0 3 k N` converge to $0$ as $N \to \infty$ for
every exponent $e \in \mathbb{Z}$, whereas the closed-form sum over $j \in \{1, 2, 3, 4\}$ equals
$2 (3 / 2)^k (-\exp(3) + \exp(9)) / (\exp(12) - 1) \ne 0$. -/
theorem dirichletFermionicSum_even_counterexample_padic_three (e : ℤ) (k : ℕ) :
    let χ₄ := dirichletCharFourPadicThree
    ‖(3 : ℚ_[3])‖ < Padic.expRadius 3 ∧
      χ₄.conductor = 4 ∧
      Tendsto (fun N : ℕ ↦ dirichletFermionicSum 3 4 χ₄ e 1 (-1) 0 3 k N) atTop (𝓝 0) ∧
      (2 : ℚ_[3]) * ((3 : ℚ_[3]) / 2) ^ k * ∑ j ∈ Finset.Icc (1 : ℕ) 4,
        (χ₄ (j : ZMod 4) * ((-1 : ℚ_[3]) / 1) ^ j * Padic.exp ((j : ℚ_[3]) * 3)) /
          ((-1 : ℚ_[3]) ^ 4 * Padic.exp ((4 : ℚ_[3]) * 3) - (1 : ℚ_[3]) ^ 4) =
        2 * ((3 : ℚ_[3]) / 2) ^ k * (-Padic.exp 3 + Padic.exp 9) / (Padic.exp 12 - 1) ∧
      2 * ((3 : ℚ_[3]) / 2) ^ k * (-Padic.exp (3 : ℚ_[3]) + Padic.exp 9) /
        (Padic.exp 12 - 1) ≠ 0 := by
  intro χ₄
  have h3_rad := norm_three_lt_expRadius_three
  have h6_rad : ‖(6 : ℚ_[3])‖ < Padic.expRadius 3 := by
    rw [show (6 : ℚ_[3]) = ((2 : ℕ) : ℚ_[3]) * 3 by norm_num, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one ℚ_[3] 2)).trans_lt h3_rad
  have h12_rad : ‖(12 : ℚ_[3])‖ < Padic.expRadius 3 := by
    rw [show (12 : ℚ_[3]) = ((4 : ℕ) : ℚ_[3]) * 3 by norm_num, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one ℚ_[3] 4)).trans_lt h3_rad
  have hcond : χ₄.conductor = 4 := by
    refine DirichletCharacter.conductor_eq_four_of_apply_one_ne_apply_three χ₄ ?_
    have h1 : χ₄ (1 : ℤ) = 1 := by simp [χ₄, dirichletCharFourPadicThree]
    have h3 : χ₄ (3 : ℤ) = -1 := by
      change (ZMod.χ₄ (3 : ZMod 4) : ℚ_[3]) = -1
      rw [(by decide : ZMod.χ₄ (3 : ZMod 4) = -1), Int.cast_neg, Int.cast_one]
    rw [h1, h3]; norm_num
  have hscale : ∀ N : ℕ, dirichletFermionicSum 3 4 χ₄ e 1 (-1) 0 3 k N =
      ((3 : ℚ_[3]) / 2) ^ k * dirichletFermionicSum 3 4 χ₄ e 1 (-1) 0 3 0 N := fun N ↦ by
    simp only [dirichletFermionicSum_def, pow_zero, mul_one, one_zpow, one_mul]
  have htend0 : Tendsto (fun N : ℕ ↦ dirichletFermionicSum 3 4 χ₄ e 1 (-1) 0 3 k N) atTop
      (𝓝 0) := by
    have he12_lt : ‖((Padic.exp (3 : ℚ_[3])) ^ 2) ^ 2 - 1‖ < 1 := by
      rw [← pow_mul, show (2 * 2 : ℕ) = 4 by norm_num, ← exp_twelve_eq_pow_four]
      exact (Padic.norm_exp_sub_one_eq h12_rad).trans_lt (h12_rad.trans Padic.expRadius_lt_one)
    have h1 : Tendsto (fun N : ℕ ↦ ((Padic.exp (3 : ℚ_[3])) ^ 2) ^ (2 * 3 ^ N)) atTop (𝓝 1) := by
      simpa only [pow_mul] using tendsto_pow_pow_prime (p := 3) he12_lt
    have hnum_lim : Tendsto (fun N : ℕ ↦
        Padic.exp (3 : ℚ_[3]) * ((1 : ℚ_[3]) - ((Padic.exp (3 : ℚ_[3])) ^ 2) ^ (2 * 3 ^ N)) /
          (1 + (Padic.exp (3 : ℚ_[3])) ^ 2)) atTop
        (𝓝 (Padic.exp (3 : ℚ_[3]) * (1 - 1) / (1 + (Padic.exp (3 : ℚ_[3])) ^ 2))) :=
      ((tendsto_const_nhds.sub h1).const_mul (Padic.exp (3 : ℚ_[3]))).div_const
        (1 + (Padic.exp (3 : ℚ_[3])) ^ 2)
    rw [sub_self, mul_zero, zero_div] at hnum_lim
    have ht0 : Tendsto (fun N : ℕ ↦ dirichletFermionicSum 3 4 χ₄ e 1 (-1) 0 3 0 N) atTop (𝓝 0) :=
      hnum_lim.congr fun N ↦ (dirichletFermionicSum_four_closed e N).symm
    simpa only [mul_zero, ← hscale] using ht0.const_mul (((3 : ℚ_[3]) / 2) ^ k)
  have hrhs_eq : (2 : ℚ_[3]) * ((3 : ℚ_[3]) / 2) ^ k * ∑ j ∈ Finset.Icc (1 : ℕ) 4,
        (χ₄ (j : ZMod 4) * ((-1 : ℚ_[3]) / 1) ^ j * Padic.exp ((j : ℚ_[3]) * 3)) /
          ((-1 : ℚ_[3]) ^ 4 * Padic.exp ((4 : ℚ_[3]) * 3) - (1 : ℚ_[3]) ^ 4) =
      2 * ((3 : ℚ_[3]) / 2) ^ k * (-Padic.exp 3 + Padic.exp 9) / (Padic.exp 12 - 1) := by
    have hc1 : χ₄ ((1 : ℕ) : ZMod 4) = 1 := by rw [chi4_padic_nat]; norm_num
    have hc2 : χ₄ ((2 : ℕ) : ZMod 4) = 0 := by rw [chi4_padic_nat]; norm_num
    have hc3 : χ₄ ((3 : ℕ) : ZMod 4) = -1 := by rw [chi4_padic_nat]; norm_num
    have hc4 : χ₄ ((4 : ℕ) : ZMod 4) = 0 := by rw [chi4_padic_nat]; norm_num
    rw [(by decide : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4})]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
      Finset.sum_singleton, hc1, hc2, hc3, hc4]
    norm_num; ring
  have hrhs_ne : 2 * ((3 : ℚ_[3]) / 2) ^ k * (-Padic.exp (3 : ℚ_[3]) + Padic.exp 9) /
      (Padic.exp 12 - 1) ≠ 0 := by
    have he6_ne : (Padic.exp (3 : ℚ_[3])) ^ 2 ≠ 1 := by
      rw [← exp_six_eq_sq]
      intro heq
      have hn := Padic.norm_exp_sub_one_eq h6_rad
      rw [heq, sub_self, norm_zero] at hn
      exact (by norm_num : (6 : ℚ_[3]) ≠ 0) (norm_eq_zero.mp hn.symm)
    have hnum_ne : -Padic.exp (3 : ℚ_[3]) + Padic.exp 9 ≠ 0 := by
      rw [exp_nine_eq_cube, show -Padic.exp (3 : ℚ_[3]) + (Padic.exp (3 : ℚ_[3])) ^ 3 =
            -Padic.exp (3 : ℚ_[3]) * (1 - (Padic.exp (3 : ℚ_[3])) ^ 2) by ring]
      exact mul_ne_zero (neg_ne_zero.mpr (Padic.exp_ne_zero h3_rad)) (sub_ne_zero.mpr he6_ne.symm)
    have hden_ne : Padic.exp (12 : ℚ_[3]) - 1 ≠ 0 := fun h0 ↦ by
      have hn := Padic.norm_exp_sub_one_eq h12_rad
      rw [h0, norm_zero] at hn
      exact (by norm_num : (12 : ℚ_[3]) ≠ 0) (norm_eq_zero.mp hn.symm)
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero k (by norm_num))) hnum_ne) hden_ne
  exact ⟨h3_rad, hcond, htend0, hrhs_eq, hrhs_ne⟩

/-- Conductor $d = 1$ summation-range counterexample on $\mathbb{Q}_3$ (`p = 3`, `d = 1`,
primitive character $\chi_1 = 1 : \mathrm{DirichletCharacter}\; \mathbb{Q}_3\; 1$ of conductor $1$,
$A = 1$, $B = -1$, $k = 1$, $t = 3$): `dirichletFermionicSum 3 1 χ₁ e 1 (-1) 0 3 1 N` converges to
$-3 / (\exp(3) + 1)$ (matching the $j \in \{0\}$ sum of `tendsto_dirichletFermionicSum_odd`),
whereas the $j \in \{1\}$ formula evaluates to $3 \exp(3) / (\exp(3) + 1) \ne -3 / (\exp(3) + 1)$.
-/
theorem dirichletFermionicSum_one_Icc_counterexample_padic_three (e : ℤ) :
    let χ₁ : DirichletCharacter ℚ_[3] 1 := 1
    χ₁.conductor = 1 ∧ ‖(3 : ℚ_[3])‖ < Padic.expRadius 3 ∧
      Tendsto (fun N : ℕ ↦ dirichletFermionicSum 3 1 χ₁ e 1 (-1) 0 3 1 N) atTop
        (𝓝 (-3 / (Padic.exp (3 : ℚ_[3]) + 1))) ∧
      (2 : ℚ_[3]) * ((3 : ℚ_[3]) / 2) ^ 1 * ∑ j ∈ Finset.Icc (1 : ℕ) 1,
        (χ₁ (j : ZMod 1) * ((-1 : ℚ_[3]) / 1) ^ j * Padic.exp ((j : ℚ_[3]) * 3)) /
          ((-1 : ℚ_[3]) ^ 1 * Padic.exp ((1 : ℚ_[3]) * 3) - (1 : ℚ_[3]) ^ 1) =
        3 * Padic.exp (3 : ℚ_[3]) / (Padic.exp (3 : ℚ_[3]) + 1) ∧
      (-3 / (Padic.exp (3 : ℚ_[3]) + 1) : ℚ_[3]) ≠
        3 * Padic.exp (3 : ℚ_[3]) / (Padic.exp (3 : ℚ_[3]) + 1) := by
  intro χ₁
  have h3_rad := norm_three_lt_expRadius_three
  have hchi1 : ∀ z : ZMod 1, χ₁ z = 1 := fun z ↦ by rw [Subsingleton.elim z 1, map_one]
  have ht0 : max 1 ‖(0 : ℚ_[3])‖ * ‖(3 : ℚ_[3])‖ < Padic.expRadius 3 := by simpa using h3_rad
  have hBA : ‖(-1 : ℚ_[3]) / 1 + 1‖ < 1 := by norm_num
  have htend := tendsto_dirichletFermionicSum_odd (p := 3) (d := 1) (by decide) odd_one χ₁ e
    (A := (1 : ℚ_[3])) (B := (-1 : ℚ_[3])) (x := (0 : ℚ_[3])) (t := (3 : ℚ_[3])) 1
    one_ne_zero hBA ht0
  have hden_ne : Padic.exp (3 : ℚ_[3]) + 1 ≠ 0 := by
    have hlt := (Padic.norm_exp_sub_one_eq h3_rad).trans_lt (h3_rad.trans Padic.expRadius_lt_one)
    simpa only [zpow_one, add_comm (1 : ℚ_[3])] using
      one_add_zpow_ne_zero (p := 3) (by decide) hlt 1
  have hlim_eq : (2 : ℚ_[3]) * (1 : ℚ_[3]) ^ (e + (1 : ℕ)) * ((3 : ℚ_[3]) / 2) ^ 1 *
        ∑ j ∈ Finset.range 1,
          (χ₁ (j : ZMod 1) * ((-1 : ℚ_[3]) / 1) ^ j * Padic.exp (((0 : ℚ_[3]) + (j : ℚ_[3])) * 3)) /
            ((-1 : ℚ_[3]) ^ 1 * Padic.exp (((1 : ℕ) : ℚ_[3]) * 3) - (1 : ℚ_[3]) ^ 1) =
      -3 / (Padic.exp (3 : ℚ_[3]) + 1) := by
    rw [Finset.range_one, Finset.sum_singleton]
    simp only [one_zpow, mul_one, pow_one, Nat.cast_zero, hchi1, pow_zero, zero_add, zero_mul,
      Padic.exp_zero, Nat.cast_one, one_mul]
    field_simp [hden_ne, show -Padic.exp (3 : ℚ_[3]) - 1 ≠ 0 from
      fun h0 ↦ hden_ne (by linear_combination -h0)]; ring
  rw [hlim_eq] at htend
  have hrhs_eq : (2 : ℚ_[3]) * ((3 : ℚ_[3]) / 2) ^ 1 * ∑ j ∈ Finset.Icc (1 : ℕ) 1,
        (χ₁ (j : ZMod 1) * ((-1 : ℚ_[3]) / 1) ^ j * Padic.exp ((j : ℚ_[3]) * 3)) /
          ((-1 : ℚ_[3]) ^ 1 * Padic.exp ((1 : ℚ_[3]) * 3) - (1 : ℚ_[3]) ^ 1) =
      3 * Padic.exp (3 : ℚ_[3]) / (Padic.exp (3 : ℚ_[3]) + 1) := by
    rw [Finset.Icc_self, Finset.sum_singleton]
    simp only [pow_one, Nat.cast_one, hchi1, one_mul, div_one]
    field_simp [hden_ne, show -Padic.exp (3 : ℚ_[3]) - 1 ≠ 0 from
      fun h0 ↦ hden_ne (by linear_combination -h0)]; ring
  refine ⟨DirichletCharacter.conductor_one, h3_rad, htend, hrhs_eq, fun heq ↦ ?_⟩
  have hsub : (3 * Padic.exp (3 : ℚ_[3]) / (Padic.exp (3 : ℚ_[3]) + 1)) -
      (-3 / (Padic.exp (3 : ℚ_[3]) + 1)) = 3 := by field_simp [hden_ne]; ring
  rw [heq, sub_self] at hsub
  exact (by norm_num : (3 : ℚ_[3]) ≠ 0) hsub.symm

end Counterexamples

end DirichletFermionicSums

end Papers.arxiv_1201_1315
