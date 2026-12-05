module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Serkan Araci and Mehmet Acikgoz,
"Dirichlet's type of twisted Eulerian polynomials in connection with twisted Eulerian-L-function",
arXiv:1208.0589v1, https://arxiv.org/abs/1208.0589v1 (Maejo Int. J. Sci. Technol. 2015, 9(02),
246-254, DOI: 10.14456/mijst.2015.18). Original paper copyright (c) 2012 Serkan Araci and Mehmet
Acikgoz, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.Padics.FermionicIntegral
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Topology.Instances.ZMod

import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Profinite Ring $X_d$ and Kim's Fermionic $p$-adic $q$-Integral at Level $d$

For $p, d \in \mathbb{N}$, we construct $X_d = \varprojlim_n \mathbb{Z} / d p^n \mathbb{Z}$
(`PadicInt.ProfiniteLevel p d`), clopen cylinders, projections $\sigma : X_d \to \mathbb{Z}_p$ and
$X_d \to \mathbb{Z} / d\mathbb{Z}$, and (for $\gcd(d, p) = 1$) the Chinese remainder topological
ring isomorphism $X_d \cong (\mathbb{Z} / d\mathbb{Z}) \times \mathbb{Z}_p$ and slices
$y \mapsto a + d y$. For odd prime $p \ne 2$, odd $d$ coprime to $p$, an ultrametric normed field
$K / \mathbb{Q}_p$, a complete ultrametric $K$-space $E$, and $\lVert q - 1 \rVert < 1$, we
construct Kim's fermionic $p$-adic $q$-integral $I_{-q} : C(X_d, E) \to_L E$ and measure
$\mu_{-q} \in \mathscr{D}(X_d, K)$, and prove slice decompositions, $\sigma$-pullback, and shift
identities on $\mathbb{Z}_p$ and $X_d$.

## Main declarations

* `PadicInt.profiniteLevelSubring`, `PadicInt.ProfiniteLevel`, `PadicInt.profiniteCoord`,
  `PadicInt.profiniteCylinder`, `PadicInt.profiniteSigma`, `PadicInt.profiniteModD`,
  `PadicInt.profiniteEquivProd`, `PadicInt.profiniteHomeomorphProd`, `PadicInt.profiniteSlice`.
* `PadicInt.fermionicProfQSum`, `PadicInt.fermionicProfQIntegral`, `PadicInt.fermionicProfQMeasure`,
  `PadicInt.fermionicProfQIntegral_eq_sum_slice`,
  `PadicInt.fermionicProfQIntegral_inv_eq_sum_slice`, `PadicInt.fermionicProfQIntegral_comp_sigma`.
* `PadicInt.fermionicQIntegral_pow_shift_add`, `PadicInt.fermionicQIntegral_shift_qInt_two`,
  `PadicInt.fermionicQIntegral_inv_shift_qInt_two`, `PadicInt.fermionicQIntegral_inv_odd_shift_add`,
  `PadicInt.fermionicProfQIntegral_pow_shift_add`, `PadicInt.fermionicProfQIntegral_shift_qInt_two`,
  `PadicInt.fermionicProfQIntegral_inv_shift_qInt_two`,
  `PadicInt.fermionicProfQIntegral_inv_odd_shift_add`,
  `PadicInt.not_fermionicProfQIntegral_inv_shift_printed_eq`.

## Source correspondence

Serkan Araci and Mehmet Acikgoz (`arXiv:1208.0589v1`): Section 1 lines 158--295
(Equations (3)–(7)) and Section 2 lines 338--342 (Equation (10)) and 509--532.
-/

public section
open Filter Topology
open scoped AbstractMeasure

namespace Papers.arxiv_1208_0589

namespace PadicInt

open _root_.PadicInt

/-! ### 1. The profinite ring `X_d = lim_← ℤ / d p^n ℤ`, cylinders, and projections -/

section ProfiniteRing
/-- Projective-limit subring of `∀ n : ℕ, ZMod (d * p ^ n)` compatible along `m ≤ n`. -/
def profiniteLevelSubring (p d : ℕ) : Subring (∀ n : ℕ, ZMod (d * p ^ n)) where
  carrier := {u | ∀ ⦃m n : ℕ⦄ (h : m ≤ n),
    ZMod.castHom (Nat.mul_dvd_mul_left d (pow_dvd_pow p h)) (ZMod (d * p ^ m)) (u n) = u m}
  mul_mem' {u v} hu hv _ _ h := by rw [Pi.mul_apply, map_mul, hu h, hv h]; rfl
  one_mem' _ _ _ := map_one _
  add_mem' {u v} hu hv _ _ h := by rw [Pi.add_apply, map_add, hu h, hv h]; rfl
  zero_mem' _ _ _ := map_zero _
  neg_mem' {u} hu _ _ h := by rw [Pi.neg_apply, map_neg, hu h]; rfl
/-- The profinite ring `X_d = lim_← ℤ / d p^n ℤ` of `p`-adic integers of level `d`. -/
abbrev ProfiniteLevel (p d : ℕ) : Type := profiniteLevelSubring p d

section CoordAPI
variable {p d : ℕ}
@[simp, grind =] theorem mem_profiniteLevelSubring {u : ∀ n : ℕ, ZMod (d * p ^ n)} :
    u ∈ profiniteLevelSubring p d ↔ ∀ ⦃m n : ℕ⦄ (h : m ≤ n),
      ZMod.castHom (Nat.mul_dvd_mul_left d (pow_dvd_pow p h)) (ZMod (d * p ^ m)) (u n) = u m := by
  rfl
/-- Level-`n` modular coordinate `X_d → ZMod (d * p ^ n)` on `ProfiniteLevel p d`. -/
def profiniteCoord (u : ProfiniteLevel p d) (n : ℕ) : ZMod (d * p ^ n) := u.1 n
/-- Definitional unfolding of `PadicInt.profiniteCoord`. -/
theorem profiniteCoord_def (u : ProfiniteLevel p d) (n : ℕ) : profiniteCoord u n = u.1 n := by rfl
@[simp, grind =] theorem profiniteCoord_mk (u : ∀ n : ℕ, ZMod (d * p ^ n))
    (hu : u ∈ profiniteLevelSubring p d) (n : ℕ) :
    profiniteCoord (⟨u, hu⟩ : ProfiniteLevel p d) n = u n := by rfl
/-- Two elements of `ProfiniteLevel p d` are equal iff all their modular coordinates agree. -/
@[ext] theorem ProfiniteLevel.ext {u v : ProfiniteLevel p d}
    (h : ∀ n : ℕ, profiniteCoord u n = profiniteCoord v n) : u = v := Subtype.ext (funext h)
@[simp, grind =] theorem profiniteCoord_zero (n : ℕ) :
    profiniteCoord (0 : ProfiniteLevel p d) n = 0 := by rfl
@[simp, grind =] theorem profiniteCoord_one (n : ℕ) :
    profiniteCoord (1 : ProfiniteLevel p d) n = 1 := by rfl
@[simp, grind =] theorem profiniteCoord_add (u v : ProfiniteLevel p d) (n : ℕ) :
    profiniteCoord (u + v) n = profiniteCoord u n + profiniteCoord v n := by rfl
@[simp, grind =] theorem profiniteCoord_sub (u v : ProfiniteLevel p d) (n : ℕ) :
    profiniteCoord (u - v) n = profiniteCoord u n - profiniteCoord v n := by rfl
@[simp, grind =] theorem profiniteCoord_neg (u : ProfiniteLevel p d) (n : ℕ) :
    profiniteCoord (-u) n = -profiniteCoord u n := by rfl
@[simp, grind =] theorem profiniteCoord_mul (u v : ProfiniteLevel p d) (n : ℕ) :
    profiniteCoord (u * v) n = profiniteCoord u n * profiniteCoord v n := by rfl
@[simp, grind =] theorem profiniteCoord_pow (u : ProfiniteLevel p d) (k n : ℕ) :
    profiniteCoord (u ^ k) n = profiniteCoord u n ^ k := by rfl
@[simp, grind =] theorem profiniteCoord_natCast (k n : ℕ) :
    profiniteCoord (k : ProfiniteLevel p d) n = (k : ZMod (d * p ^ n)) := by rfl
@[simp, grind =] theorem profiniteCoord_intCast (k : ℤ) (n : ℕ) :
    profiniteCoord (k : ProfiniteLevel p d) n = (k : ZMod (d * p ^ n)) := by rfl
/-- Transition compatibility of `profiniteCoord` along `m ≤ n`. -/
theorem profiniteCoord_cast (u : ProfiniteLevel p d) {m n : ℕ} (h : m ≤ n) :
    ZMod.castHom (Nat.mul_dvd_mul_left d (pow_dvd_pow p h)) (ZMod (d * p ^ m))
      (profiniteCoord u n) = profiniteCoord u m := u.2 h
/-- Every coordinate projection `u ↦ profiniteCoord u n` on `ProfiniteLevel p d` is continuous. -/
theorem continuous_profiniteCoord (n : ℕ) :
    Continuous (fun u : ProfiniteLevel p d ↦ profiniteCoord u n) :=
  (continuous_apply n).comp continuous_subtype_val
end CoordAPI

/-- `ProfiniteLevel p d` is a topological ring under the subspace product topology. -/
instance instIsTopologicalRingProfiniteLevel (p d : ℕ) :
    IsTopologicalRing (ProfiniteLevel p d) := by
  have (N : ℕ) : IsTopologicalRing (ZMod N) :=
    { continuous_add := continuous_of_discreteTopology
      continuous_mul := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  infer_instance
/-- `profiniteLevelSubring p d` is a closed subset of `∀ n : ℕ, ZMod (d * p ^ n)`. -/
theorem isClosed_profiniteLevelSubring (p d : ℕ) :
    IsClosed (profiniteLevelSubring p d : Set (∀ n : ℕ, ZMod (d * p ^ n))) := by
  rw [show (profiniteLevelSubring p d : Set (∀ n : ℕ, ZMod (d * p ^ n))) =
      ⋂ (m : ℕ) (n : ℕ) (h : m ≤ n), {u | ZMod.castHom
        (Nat.mul_dvd_mul_left d (pow_dvd_pow p h)) (ZMod (d * p ^ m)) (u n) = u m} by
    ext u; simp [profiniteLevelSubring]]
  exact isClosed_iInter fun m ↦ isClosed_iInter fun n ↦ isClosed_iInter fun h ↦
    isClosed_eq ((continuous_of_discreteTopology
      (f := ZMod.castHom (Nat.mul_dvd_mul_left d (pow_dvd_pow p h)) (ZMod (d * p ^ m)))).comp
      (continuous_apply n)) (continuous_apply m)
/-- When `p` is prime and `d ≠ 0`, `ProfiniteLevel p d` is compact in the profinite topology. -/
instance instCompactSpaceProfiniteLevel (p d : ℕ) [hp : Fact p.Prime] [NeZero d] :
    CompactSpace (ProfiniteLevel p d) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : ∀ n : ℕ, NeZero (d * p ^ n) := fun _ ↦ inferInstance
  exact isCompact_iff_compactSpace.mp (isClosed_profiniteLevelSubring p d).isCompact
private lemma tendsto_natCast_mul_pow_profiniteLevel (p d : ℕ) :
    Tendsto (fun N : ℕ ↦ ((d * p ^ N : ℕ) : ProfiniteLevel p d)) atTop (𝓝 0) := by
  rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff, tendsto_pi_nhds]
  exact fun m ↦ tendsto_atTop_of_eventually_const (i₀ := m) fun N hN ↦
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.mul_dvd_mul_left d (pow_dvd_pow p hN))
/-- Level-`n` clopen cylinder set `{x ∈ X_d | x ≡ a (mod d p^n)}` in `ProfiniteLevel p d`. -/
def profiniteCylinder (p d n : ℕ) (a : ℤ) : Set (ProfiniteLevel p d) :=
  {x | profiniteCoord x n = (a : ZMod (d * p ^ n))}
/-- Definitional unfolding of `PadicInt.profiniteCylinder`. -/
theorem profiniteCylinder_def (p d n : ℕ) (a : ℤ) :
    profiniteCylinder p d n a = {x | profiniteCoord x n = (a : ZMod (d * p ^ n))} := by rfl
@[simp, grind =] theorem mem_profiniteCylinder {p d n : ℕ} {a : ℤ} {x : ProfiniteLevel p d} :
    x ∈ profiniteCylinder p d n a ↔ profiniteCoord x n = (a : ZMod (d * p ^ n)) := by rfl
/-- Every cylinder set `profiniteCylinder p d n a` is clopen in `ProfiniteLevel p d`. -/
theorem isClopen_profiniteCylinder (p d n : ℕ) (a : ℤ) : IsClopen (profiniteCylinder p d n a) :=
  (isClopen_discrete {(a : ZMod (d * p ^ n))}).preimage (continuous_profiniteCoord n)
/-- Distinct canonical representatives `0 ≤ a < b < d * p ^ n` define disjoint cylinder sets. -/
theorem disjoint_profiniteCylinder {p d n : ℕ} {a b : ℤ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b < (d * p ^ n : ℕ)) :
    Disjoint (profiniteCylinder p d n a) (profiniteCylinder p d n b) := by
  rw [Set.disjoint_left]; intro x hxa hxb
  have : NeZero (d * p ^ n) := ⟨(by omega : 0 < d * p ^ n).ne'⟩
  have ha' : ((a.toNat : ℕ) : ZMod (d * p ^ n)) = a := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg ha]
  have hb' : ((b.toNat : ℕ) : ZMod (d * p ^ n)) = b := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (ha.trans hab.le)]
  have hval := congrArg ZMod.val ((ha'.trans hxa.symm).trans (hxb.trans hb'.symm))
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval; omega
/-- At every level `n`, `ProfiniteLevel p d` is covered by the `d * p ^ n` residue cylinders. -/
theorem iUnion_profiniteCylinder_range (p d n : ℕ) [hp : Fact p.Prime] [NeZero d] :
    (⋃ a ∈ Finset.range (d * p ^ n), profiniteCylinder p d n a) = Set.univ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩; have : NeZero (d * p ^ n) := inferInstance
  ext x; simp only [Set.mem_iUnion, Finset.mem_range, mem_profiniteCylinder, Set.mem_univ, iff_true]
  exact ⟨(profiniteCoord x n).val, ZMod.val_lt _,
    by simpa only [Int.cast_natCast] using (ZMod.natCast_zmod_val (profiniteCoord x n)).symm⟩
/-- Level-`1` cylinder cover `X_d = ⋃_{a = 0}^{d p - 1} (a + d p ℤ_p)`. -/
theorem iUnion_profiniteCylinder_one (p d : ℕ) [Fact p.Prime] [NeZero d] :
    (⋃ a ∈ Finset.range (d * p), profiniteCylinder p d 1 a) = Set.univ := by
  simpa only [pow_one] using iUnion_profiniteCylinder_range p d 1
end ProfiniteRing

/-! ### 2. Canonical projections `σ : X_d → ℤ_p`, `X_d → ZMod d`, and Chinese remainder slices -/

section ProfiniteProjections
private def profiniteProjZModPow (p d n : ℕ) : ProfiniteLevel p d →+* ZMod (p ^ n) :=
  (ZMod.castHom (dvd_mul_left (p ^ n) d) (ZMod (p ^ n))).comp
    ((Pi.evalRingHom (fun k ↦ ZMod (d * p ^ k)) n).comp (profiniteLevelSubring p d).subtype)
private lemma profiniteProjZModPow_compat (p d m n : ℕ) (h : m ≤ n) :
    (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))).comp (profiniteProjZModPow p d n) =
      profiniteProjZModPow p d m := by
  ext x; simpa only [profiniteProjZModPow, RingHom.comp_apply, Pi.evalRingHom_apply,
    Subring.coe_subtype, ← profiniteCoord_def, profiniteCoord_cast x h] using
    DFunLike.congr_fun (RingHom.ext_zmod
      ((ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))).comp
        (ZMod.castHom (dvd_mul_left (p ^ n) d) (ZMod (p ^ n))))
      ((ZMod.castHom (dvd_mul_left (p ^ m) d) (ZMod (p ^ m))).comp
        (ZMod.castHom (Nat.mul_dvd_mul_left d (pow_dvd_pow p h)) (ZMod (d * p ^ m)))))
      (profiniteCoord x n)
/-- Canonical ring homomorphism `σ : X_d →+* ℤ_[p]` induced by `ℤ / d p^n ℤ → ℤ / p^n ℤ`. -/
noncomputable def profiniteSigma (p d : ℕ) [Fact p.Prime] : ProfiniteLevel p d →+* ℤ_[p] :=
  PadicInt.lift (profiniteProjZModPow_compat p d)
@[simp, grind =] theorem toZModPow_profiniteSigma (p d : ℕ) [Fact p.Prime] (n : ℕ)
    (x : ProfiniteLevel p d) : PadicInt.toZModPow n (profiniteSigma p d x) =
      ZMod.castHom (dvd_mul_left (p ^ n) d) (ZMod (p ^ n)) (profiniteCoord x n) := by
  simpa only [profiniteSigma, profiniteProjZModPow, RingHom.comp_apply, Pi.evalRingHom_apply,
    Subring.coe_subtype, ← profiniteCoord_def] using
    DFunLike.congr_fun (PadicInt.lift_spec (profiniteProjZModPow_compat p d) n) x
/-- `profiniteSigma p d` maps natural numbers to natural numbers. -/
@[grind =] theorem profiniteSigma_natCast (p d : ℕ) [Fact p.Prime] (k : ℕ) :
    profiniteSigma p d (k : ProfiniteLevel p d) = (k : ℤ_[p]) := map_natCast _ k
/-- `profiniteSigma p d` maps integers to integers. -/
@[grind =] theorem profiniteSigma_intCast (p d : ℕ) [Fact p.Prime] (k : ℤ) :
    profiniteSigma p d (k : ProfiniteLevel p d) = (k : ℤ_[p]) := map_intCast _ k
/-- The canonical projection `σ : ProfiniteLevel p d → ℤ_[p]` is continuous. -/
theorem continuous_profiniteSigma (p d : ℕ) [Fact p.Prime] : Continuous (profiniteSigma p d) := by
  rw [continuous_iff_continuousAt]; intro x; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
  refine Eventually.mono (((isClopen_discrete {profiniteCoord x n}).isOpen.preimage
    (continuous_profiniteCoord n)).mem_nhds rfl) fun y hy ↦ lt_of_le_of_lt ?_ hn
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, toZModPow_profiniteSigma, toZModPow_profiniteSigma,
    show profiniteCoord y n = profiniteCoord x n from hy, sub_self]
/-- Canonical ring homomorphism `X_d →+* ZMod d` extracting the residue class modulo `d`. -/
def profiniteModD (p d : ℕ) : ProfiniteLevel p d →+* ZMod d :=
  (ZMod.castHom (dvd_mul_right d (p ^ 0)) (ZMod d)).comp
    ((Pi.evalRingHom (fun k ↦ ZMod (d * p ^ k)) 0).comp (profiniteLevelSubring p d).subtype)
/-- Pointwise evaluation of `PadicInt.profiniteModD` at level `0`. -/
theorem profiniteModD_apply (p d : ℕ) (x : ProfiniteLevel p d) :
    profiniteModD p d x = ZMod.castHom (dvd_mul_right d (p ^ 0)) (ZMod d) (profiniteCoord x 0) := by
  rfl
private lemma profiniteModD_eq_castHom (p d n : ℕ) (x : ProfiniteLevel p d) :
    profiniteModD p d x = ZMod.castHom (dvd_mul_right d (p ^ n)) (ZMod d) (profiniteCoord x n) := by
  rw [profiniteModD_apply, ← profiniteCoord_cast x (Nat.zero_le n)]
  exact DFunLike.congr_fun (RingHom.ext_zmod
    ((ZMod.castHom (dvd_mul_right d (p ^ 0)) (ZMod d)).comp _) _) (profiniteCoord x n)
/-- `profiniteModD p d` maps natural numbers to their residue modulo `d`. -/
@[grind =] theorem profiniteModD_natCast (p d k : ℕ) :
    profiniteModD p d (k : ProfiniteLevel p d) = (k : ZMod d) := map_natCast _ k
/-- `profiniteModD p d` maps integers to their residue modulo `d`. -/
@[grind =] theorem profiniteModD_intCast (p d : ℕ) (k : ℤ) :
    profiniteModD p d (k : ProfiniteLevel p d) = (k : ZMod d) := map_intCast _ k
/-- The residue projection `ProfiniteLevel p d → ZMod d` is continuous. -/
theorem continuous_profiniteModD (p d : ℕ) : Continuous (profiniteModD p d) :=
  (continuous_of_discreteTopology
    (f := ZMod.castHom (dvd_mul_right d (p ^ 0)) (ZMod d))).comp (continuous_profiniteCoord 0)

section CRT
variable {p d : ℕ}
private lemma chineseRemainder_fst (hcop : Nat.Coprime d p) (n : ℕ) (w : ZMod (d * p ^ n)) :
    (ZMod.chineseRemainder (hcop.pow_right n) w).1 =
      ZMod.castHom (dvd_mul_right d (p ^ n)) (ZMod d) w :=
  DFunLike.congr_fun (RingHom.ext_zmod ((RingHom.fst (ZMod d) (ZMod (p ^ n))).comp
    (ZMod.chineseRemainder (hcop.pow_right n)).toRingHom) _) w
private lemma chineseRemainder_snd (hcop : Nat.Coprime d p) (n : ℕ) (w : ZMod (d * p ^ n)) :
    (ZMod.chineseRemainder (hcop.pow_right n) w).2 =
      ZMod.castHom (dvd_mul_left (p ^ n) d) (ZMod (p ^ n)) w :=
  DFunLike.congr_fun (RingHom.ext_zmod ((RingHom.snd (ZMod d) (ZMod (p ^ n))).comp
    (ZMod.chineseRemainder (hcop.pow_right n)).toRingHom) _) w

variable [hp : Fact p.Prime]
private lemma crtInv_mem_profiniteLevelSubring (hcop : Nat.Coprime d p) (y : ZMod d × ℤ_[p]) :
    (fun n : ℕ ↦ (ZMod.chineseRemainder (hcop.pow_right n)).symm (y.1, PadicInt.toZModPow n y.2)) ∈
      profiniteLevelSubring p d := fun m n h ↦ by
  apply (ZMod.chineseRemainder (hcop.pow_right m)).injective; rw [RingEquiv.apply_symm_apply]; ext
  · rw [chineseRemainder_fst hcop, show ZMod.castHom (dvd_mul_right d (p ^ m)) (ZMod d) _ =
        ZMod.castHom (dvd_mul_right d (p ^ n)) (ZMod d) _ from DFunLike.congr_fun
          (RingHom.ext_zmod ((ZMod.castHom (dvd_mul_right d (p ^ m)) (ZMod d)).comp _) _) _,
      ← chineseRemainder_fst hcop n, RingEquiv.apply_symm_apply]
  · rw [chineseRemainder_snd hcop, show ZMod.castHom (dvd_mul_left (p ^ m) d) (ZMod (p ^ m)) _ =
        ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))
          (ZMod.castHom (dvd_mul_left (p ^ n) d) (ZMod (p ^ n)) _) from DFunLike.congr_fun
          (RingHom.ext_zmod ((ZMod.castHom (dvd_mul_left (p ^ m) d) (ZMod (p ^ m))).comp _)
            ((ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))).comp _)) _,
      ← chineseRemainder_snd hcop n, RingEquiv.apply_symm_apply, ← RingHom.comp_apply,
      PadicInt.zmod_cast_comp_toZModPow m n h]
/-- Chinese remainder ring isomorphism `X_d ≃+* ZMod d × ℤ_[p]` for `gcd(d, p) = 1`. -/
noncomputable def profiniteEquivProd (hcop : Nat.Coprime d p) :
    ProfiniteLevel p d ≃+* ZMod d × ℤ_[p] where
  toFun x := (profiniteModD p d x, profiniteSigma p d x)
  invFun y := ⟨fun n ↦
    (ZMod.chineseRemainder (hcop.pow_right n)).symm (y.1, PadicInt.toZModPow n y.2),
    crtInv_mem_profiniteLevelSubring hcop y⟩
  left_inv x := by
    ext n; apply (ZMod.chineseRemainder (hcop.pow_right n)).injective
    rw [profiniteCoord_mk, RingEquiv.apply_symm_apply]; ext
    · rw [chineseRemainder_fst hcop, ← profiniteModD_eq_castHom]
    · rw [chineseRemainder_snd hcop, toZModPow_profiniteSigma]
  right_inv y := Prod.ext
    (by dsimp only; rw [profiniteModD_eq_castHom p d 0, profiniteCoord_mk,
      ← chineseRemainder_fst hcop 0, RingEquiv.apply_symm_apply])
    (PadicInt.ext_of_toZModPow.mp fun n ↦ by dsimp only; rw [toZModPow_profiniteSigma,
      profiniteCoord_mk, ← chineseRemainder_snd hcop n, RingEquiv.apply_symm_apply])
  map_mul' _ _ := by simp
  map_add' _ _ := by simp
@[simp, grind =] theorem profiniteEquivProd_apply (hcop : Nat.Coprime d p)
    (x : ProfiniteLevel p d) :
    profiniteEquivProd hcop x = (profiniteModD p d x, profiniteSigma p d x) := by rfl
@[simp, grind =] theorem profiniteCoord_profiniteEquivProd_symm (hcop : Nat.Coprime d p)
    (y : ZMod d × ℤ_[p]) (n : ℕ) : profiniteCoord ((profiniteEquivProd (p := p) hcop).symm y) n =
      (ZMod.chineseRemainder (hcop.pow_right n)).symm (y.1, PadicInt.toZModPow n y.2) := by rfl
@[simp, grind =] theorem profiniteModD_profiniteEquivProd_symm (hcop : Nat.Coprime d p)
    (y : ZMod d × ℤ_[p]) : profiniteModD p d ((profiniteEquivProd (p := p) hcop).symm y) = y.1 :=
  congrArg Prod.fst ((profiniteEquivProd (p := p) hcop).apply_symm_apply y)
@[simp, grind =] theorem profiniteSigma_profiniteEquivProd_symm (hcop : Nat.Coprime d p)
    (y : ZMod d × ℤ_[p]) : profiniteSigma p d ((profiniteEquivProd (p := p) hcop).symm y) = y.2 :=
  congrArg Prod.snd ((profiniteEquivProd (p := p) hcop).apply_symm_apply y)
/-- `(profiniteEquivProd hcop).symm` maps `(a, a + d * k)` to `↑(a + d * k)`. -/
theorem profiniteEquivProd_symm_natCast_add_mul (hcop : Nat.Coprime d p) (a k : ℕ) :
    (profiniteEquivProd (p := p) hcop).symm ((a : ZMod d), (a : ℤ_[p]) + (d : ℤ_[p]) * (k : ℤ_[p]))
      = ((a + d * k : ℕ) : ProfiniteLevel p d) := by
  apply (profiniteEquivProd (p := p) hcop).injective
  rw [RingEquiv.apply_symm_apply, profiniteEquivProd_apply]
  ext <;> simp [Nat.cast_add, Nat.cast_mul]
/-- Chinese remainder homeomorphism `X_d ≃ₜ ZMod d × ℤ_[p]` for `d ≠ 0` and `gcd(d, p) = 1`. -/
noncomputable def profiniteHomeomorphProd [NeZero d] (hcop : Nat.Coprime d p) :
    ProfiniteLevel p d ≃ₜ ZMod d × ℤ_[p] :=
  Continuous.homeoOfEquivCompactToT2 (f := (profiniteEquivProd (p := p) hcop).toEquiv)
    ((continuous_profiniteModD p d).prodMk (continuous_profiniteSigma p d))
@[simp, grind =] theorem profiniteHomeomorphProd_apply [NeZero d] (hcop : Nat.Coprime d p)
    (x : ProfiniteLevel p d) :
    profiniteHomeomorphProd (p := p) hcop x = profiniteEquivProd (p := p) hcop x := by rfl
@[simp, grind =] theorem profiniteHomeomorphProd_symm_apply [NeZero d] (hcop : Nat.Coprime d p)
    (y : ZMod d × ℤ_[p]) :
    (profiniteHomeomorphProd (p := p) hcop).symm y = (profiniteEquivProd (p := p) hcop).symm y := by
  rfl
/-- Continuous residue-slice embedding `y ↦ a + d y` from `ℤ_[p]` into `ProfiniteLevel p d`. -/
noncomputable def profiniteSlice (hcop : Nat.Coprime d p) (a : ℕ) : C(ℤ_[p], ProfiniteLevel p d) :=
  have : NeZero d := ⟨by rintro rfl; exact hp.out.ne_one ((Nat.coprime_zero_left p).mp hcop)⟩
  ⟨fun y ↦ (profiniteEquivProd (p := p) hcop).symm ((a : ZMod d), (a : ℤ_[p]) + (d : ℤ_[p]) * y),
    (profiniteHomeomorphProd (p := p) hcop).symm.continuous.comp
      (continuous_const.prodMk (by fun_prop))⟩
/-- Pointwise formula for `PadicInt.profiniteSlice`. -/
theorem profiniteSlice_apply (hcop : Nat.Coprime d p) (a : ℕ) (y : ℤ_[p]) :
    profiniteSlice (p := p) hcop a y =
      (profiniteEquivProd (p := p) hcop).symm ((a : ZMod d), (a : ℤ_[p]) + (d : ℤ_[p]) * y) := by
  rfl
@[simp, grind =] theorem profiniteModD_profiniteSlice (hcop : Nat.Coprime d p) (a : ℕ) (y : ℤ_[p]) :
    profiniteModD p d (profiniteSlice (p := p) hcop a y) = (a : ZMod d) := by
  rw [profiniteSlice_apply, profiniteModD_profiniteEquivProd_symm]
@[simp, grind =] theorem profiniteSigma_profiniteSlice (hcop : Nat.Coprime d p) (a : ℕ)
    (y : ℤ_[p]) :
    profiniteSigma p d (profiniteSlice (p := p) hcop a y) = (a : ℤ_[p]) + (d : ℤ_[p]) * y := by
  rw [profiniteSlice_apply, profiniteSigma_profiniteEquivProd_symm]
@[simp, grind =] theorem profiniteSlice_natCast (hcop : Nat.Coprime d p) (a k : ℕ) :
    profiniteSlice (p := p) hcop a (k : ℤ_[p]) = ((a + d * k : ℕ) : ProfiniteLevel p d) :=
  profiniteEquivProd_symm_natCast_add_mul hcop a k
end CRT
end ProfiniteProjections

/-! ### 3. Kim's fermionic $p$-adic $q$-integral on `X_d = ProfiniteLevel p d` -/

section FermionicProfSum
private lemma sum_range_mul_split {G : Type*} [AddCommMonoid G] (g : ℕ → G) (m n : ℕ) :
    ∑ v ∈ Finset.range (m * n), g v =
      ∑ r ∈ Finset.range m, ∑ k ∈ Finset.range n, g (r + m * k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_range_succ, add_comm (m * n) r]
private lemma sum_range_neg_pow_odd {A : Type*} [CommRing A] (a : A) {m : ℕ} (hm : Odd m) :
    (1 + a) * ∑ v ∈ Finset.range m, (-a) ^ v = 1 + a ^ m := by
  rw [← show ∑ v ∈ Finset.range m, ((-a) ^ v - (-a) ^ (v + 1)) = 1 + a ^ m by
      rw [Finset.sum_range_sub' (fun v ↦ (-a) ^ v) m, pow_zero, hm.neg_pow, sub_neg_eq_add],
    Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ']; ring
private lemma qInt_neg_odd {K : Type*} [Field K] {q : K} (hq1 : 1 + q ≠ 0) {m : ℕ} (hm : Odd m) :
    QAnalogue.qInt (-q) m = (1 + q ^ m) / (1 + q) := by
  have h := QAnalogue.one_sub_mul_qInt (-q) m
  rw [sub_neg_eq_add, hm.neg_pow, sub_neg_eq_add] at h
  exact (eq_div_iff hq1).mpr (by rw [mul_comm]; exact h)

variable {K E : Type*} [NormedField K] [NormedAddCommGroup E] [NormedSpace K E]
/-- Normalized level-`N` fermionic `p`-adic `q`-sum on `ProfiniteLevel p d` at scale `d * p ^ N`. -/
noncomputable def fermionicProfQSum (p d : ℕ) (q : K) (f : C(ProfiniteLevel p d, E)) (N : ℕ) : E :=
  ((1 + q) / (1 + q ^ (d * p ^ N))) •
    ∑ v ∈ Finset.range (d * p ^ N), (-q) ^ v • f (v : ProfiniteLevel p d)
/-- Definitional unfolding of `PadicInt.fermionicProfQSum`. -/
theorem fermionicProfQSum_def (p d : ℕ) (q : K) (f : C(ProfiniteLevel p d, E)) (N : ℕ) :
    fermionicProfQSum p d q f N = ((1 + q) / (1 + q ^ (d * p ^ N))) •
      ∑ v ∈ Finset.range (d * p ^ N), (-q) ^ v • f (v : ProfiniteLevel p d) := by rfl
@[simp] theorem fermionicProfQSum_add (p d : ℕ) (q : K) (f g : C(ProfiniteLevel p d, E)) (N : ℕ) :
    fermionicProfQSum p d q (f + g) N = fermionicProfQSum p d q f N + fermionicProfQSum p d q g N :=
  by simp [fermionicProfQSum_def, smul_add, Finset.sum_add_distrib]
@[simp] theorem fermionicProfQSum_smul (p d : ℕ) (q c : K) (f : C(ProfiniteLevel p d, E)) (N : ℕ) :
    fermionicProfQSum p d q (c • f) N = c • fermionicProfQSum p d q f N := by
  simp only [fermionicProfQSum_def, ContinuousMap.smul_apply, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun v _ ↦ congrArg (· • f (v : ProfiniteLevel p d)) (by ring)
/-- Normalization of `fermionicProfQSum` via `[d * p ^ N]_{-q}` for odd `p ≠ 2` and odd `d`. -/
theorem fermionicProfQSum_eq_qInt_neg {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {d : ℕ}
    (hd : Odd d) {q : K} (hq1 : 1 + q ≠ 0) (f : C(ProfiniteLevel p d, E)) (N : ℕ) :
    fermionicProfQSum p d q f N = (QAnalogue.qInt (-q) (d * p ^ N))⁻¹ •
      ∑ v ∈ Finset.range (d * p ^ N), (-q) ^ v • f (v : ProfiniteLevel p d) := by
  rw [fermionicProfQSum_def, qInt_neg_odd hq1 (hd.mul (hp.out.odd_of_ne_two hp2).pow), inv_div]
/-- On constant functions, `fermionicProfQSum` equals the constant if `1 + q ^ (d * p ^ N) ≠ 0`. -/
theorem fermionicProfQSum_const {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    {q : K} {N : ℕ} (hqN : 1 + q ^ (d * p ^ N) ≠ 0) (c : E) :
    fermionicProfQSum p d q (ContinuousMap.const (ProfiniteLevel p d) c) N = c := by
  rw [fermionicProfQSum_def]; simp only [ContinuousMap.const_apply, ← Finset.sum_smul, smul_smul,
    div_mul_eq_mul_div, sum_range_neg_pow_odd q (hd.mul (hp.out.odd_of_ne_two hp2).pow),
    div_self hqN, one_smul]
private lemma fermionicProfQSum_shift_relation {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {d : ℕ}
    (hd : Odd d) {q : K} {N : ℕ} (hqN : 1 + q ^ (d * p ^ N) ≠ 0) (f : C(ProfiniteLevel p d, E)) :
    q • fermionicProfQSum p d q (f.comp ⟨fun x ↦ x + 1, by fun_prop⟩) N +
      fermionicProfQSum p d q f N = (1 + q) • f 0 +
        ((1 + q) * q ^ (d * p ^ N) / (1 + q ^ (d * p ^ N))) •
          (f ((d * p ^ N : ℕ) : ProfiniteLevel p d) - f 0) := by
  set M := d * p ^ N; have hodd : Odd M := hd.mul (hp.out.odd_of_ne_two hp2).pow
  have hsum : ∑ v ∈ Finset.range M,
        (q • ((-q) ^ v • f ((v : ProfiniteLevel p d) + 1)) + (-q) ^ v • f v) =
      (1 + q ^ M) • f 0 + q ^ M • (f (M : ProfiniteLevel p d) - f 0) := by
    rw [show ∑ v ∈ Finset.range M,
          (q • ((-q) ^ v • f ((v : ProfiniteLevel p d) + 1)) + (-q) ^ v • f v) =
        ∑ v ∈ Finset.range M,
          ((-q) ^ v • f v - (-q) ^ (v + 1) • f ((v + 1 : ℕ) : ProfiniteLevel p d)) from
        Finset.sum_congr rfl fun v _ ↦ by
          rw [Nat.cast_succ, smul_smul, pow_succ', neg_mul, neg_smul, sub_neg_eq_add, add_comm],
      Finset.sum_range_sub' (fun v ↦ (-q) ^ v • f (v : ProfiniteLevel p d)) M, pow_zero, one_smul,
      Nat.cast_zero, hodd.neg_pow, neg_smul, sub_neg_eq_add, add_smul, one_smul, smul_sub]; abel
  simp only [fermionicProfQSum_def, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [smul_smul, mul_comm q, ← smul_smul, Finset.smul_sum, ← smul_add, ← Finset.sum_add_distrib,
    hsum, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hqN, div_mul_eq_mul_div]

section UltrametricSum
variable {p : ℕ} [hp : Fact p.Prime] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
private lemma one_add_pow_ne_zero' (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1) (n : ℕ) :
    1 + u ^ n ≠ 0 := by simpa only [zpow_natCast] using one_add_zpow_ne_zero hp2 hu n
private lemma norm_div_one_add_pow_eq_one' (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1) (n : ℕ) :
    ‖(1 + u) / (1 + u ^ n)‖ = 1 := by
  rw [norm_div, show ‖1 + u‖ = 1 by simpa only [zpow_one] using norm_one_add_zpow_eq_one hp2 hu 1,
    show ‖1 + u ^ n‖ = 1 by simpa only [zpow_natCast] using norm_one_add_zpow_eq_one hp2 hu n,
    div_one]
/-- Finite-level decomposition of `fermionicProfQSum` into `d` slice `fermionicQSum`s on `ℤ_[p]`. -/
theorem fermionicProfQSum_eq_sum_fermionicQSum (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (hcop : Nat.Coprime d p) {q : K} (hq : ‖q - 1‖ < 1) (f : C(ProfiniteLevel p d, E)) (N : ℕ) :
    fermionicProfQSum p d q f N = ((1 + q) / (1 + q ^ d)) •
      ∑ a ∈ Finset.range d, (-q) ^ a • fermionicQSum p (q ^ d) (f.comp (profiniteSlice hcop a)) N :=
  by
  rw [fermionicProfQSum_def, sum_range_mul_split _ d (p ^ N), Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [fermionicQSum_def, smul_comm ((-q) ^ a), smul_smul,
    div_mul_div_cancel₀ (one_add_pow_ne_zero' hp2 hq d), ← pow_mul, Finset.smul_sum,
    Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [ContinuousMap.comp_apply, profiniteSlice_natCast, smul_smul]
  exact congrArg (· • f ((a + d * k : ℕ) : ProfiniteLevel p d))
    (by rw [pow_add, pow_mul (-q) d k, hd.neg_pow])

variable [IsUltrametricDist E]
/-- Norm bound `‖fermionicProfQSum p d q f N‖ ≤ ‖f‖` at every finite level `N`. -/
theorem norm_fermionicProfQSum_le (hp2 : p ≠ 2) {d : ℕ} [NeZero d] {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(ProfiniteLevel p d, E)) (N : ℕ) : ‖fermionicProfQSum p d q f N‖ ≤ ‖f‖ := by
  rw [fermionicProfQSum_def, norm_smul, norm_div_one_add_pow_eq_one' hp2 hq (d * p ^ N), one_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg f) fun _ _ ↦ ?_
  rw [norm_smul, norm_pow, norm_neg, norm_eq_one_of_norm_sub_one_lt_one hq, one_pow, one_mul]
  exact f.norm_coe_le_norm _
/-- For odd `p ≠ 2`, odd `d` coprime to `p`, and `‖q - 1‖ < 1`, `fermionicProfQSum` is Cauchy. -/
theorem cauchySeq_fermionicProfQSum (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d) (hcop : Nat.Coprime d p)
    {q : K} (hq : ‖q - 1‖ < 1) (f : C(ProfiniteLevel p d, E)) :
    CauchySeq (fermionicProfQSum p d q f) := by
  have hqd : ‖q ^ d - 1‖ < 1 := by simpa only [zpow_natCast] using norm_zpow_sub_one_lt_one hq d
  have hind : ∀ s : Finset ℕ, CauchySeq (fun N ↦ ∑ a ∈ s,
      (-q) ^ a • fermionicQSum p (q ^ d) (f.comp (profiniteSlice hcop a)) N) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using cauchySeq_const (0 : E)
    | insert a s ha ih =>
      have ha_cs : CauchySeq (fun N ↦
          (-q) ^ a • fermionicQSum p (q ^ d) (f.comp (profiniteSlice hcop a)) N) :=
        (uniformContinuous_const_smul ((-q) ^ a)).comp_cauchySeq
          (cauchySeq_fermionicQSum hp2 hqd (f.comp (profiniteSlice hcop a)))
      simpa only [Finset.sum_insert ha, Pi.add_def] using ha_cs.add ih
  rw [funext (fermionicProfQSum_eq_sum_fermionicQSum hp2 hd hcop hq f)]
  exact (uniformContinuous_const_smul ((1 + q) / (1 + q ^ d))).comp_cauchySeq (hind _)
end UltrametricSum
end FermionicProfSum

section FermionicProfIntegralDef
/-- Kim's fermionic `p`-adic `q`-integral on `C(ProfiniteLevel p d, E)` for odd `p ≠ 2`, odd `d`
coprime to `p`, and `‖q - 1‖ < 1`. -/
noncomputable def fermionicProfQIntegral (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {d : ℕ}
    (hd : Odd d) (hcop : Nat.Coprime d p) {K : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] (q : K) (hq : ‖q - 1‖ < 1) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace K E] [IsUltrametricDist E] [CompleteSpace E] : C(ProfiniteLevel p d, E) →L[K] E :=
  have : NeZero d := ⟨hd.pos.ne'⟩
  let cs := cauchySeq_fermionicProfQSum (E := E) hp2 hd hcop hq
  LinearMap.mkContinuous
    { toFun := fun f ↦ limUnder atTop (fermionicProfQSum p d q f)
      map_add' := fun f g ↦ tendsto_nhds_unique (cs _).tendsto_limUnder
        (((cs f).tendsto_limUnder.add (cs g).tendsto_limUnder).congr
          fun N ↦ (fermionicProfQSum_add p d q f g N).symm)
      map_smul' := fun c f ↦ tendsto_nhds_unique (cs _).tendsto_limUnder
        (((cs f).tendsto_limUnder.const_smul c).congr
          fun N ↦ (fermionicProfQSum_smul p d q c f N).symm) }
    1 fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact le_of_tendsto (cs f).tendsto_limUnder.norm
        (Eventually.of_forall fun N ↦ norm_fermionicProfQSum_le hp2 hq f N)
/-- Bundled `AbstractMeasure` representation `D(ProfiniteLevel p d, K)` of
`PadicInt.fermionicProfQIntegral`. -/
noncomputable def fermionicProfQMeasure (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (hcop : Nat.Coprime d p) {K : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (q : K) (hq : ‖q - 1‖ < 1) :
    D(ProfiniteLevel p d, K) :=
  AbstractMeasure.toCLMEquiv.symm (fermionicProfQIntegral p hp2 hd hcop q hq)
end FermionicProfIntegralDef

section FermionicProfIntegralAPI
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [IsUltrametricDist E] [CompleteSpace E]
/-- The finite level-`N` sums converge to `PadicInt.fermionicProfQIntegral`. -/
theorem tendsto_fermionicProfQSum (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d) (hcop : Nat.Coprime d p)
    {q : K} (hq : ‖q - 1‖ < 1) (f : C(ProfiniteLevel p d, E)) :
    Tendsto (fun N ↦ fermionicProfQSum p d q f N) atTop
      (𝓝 (fermionicProfQIntegral p hp2 hd hcop q hq f)) := by
  have : NeZero d := ⟨hd.pos.ne'⟩
  simpa only [fermionicProfQIntegral, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    using (cauchySeq_fermionicProfQSum hp2 hd hcop hq f).tendsto_limUnder
/-- Kim's profinite fermionic `p`-adic `q`-integral maps constants to themselves. -/
@[simp] theorem fermionicProfQIntegral_const (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (hcop : Nat.Coprime d p) {q : K} (hq : ‖q - 1‖ < 1) (c : E) :
    fermionicProfQIntegral p hp2 hd hcop q hq (ContinuousMap.const (ProfiniteLevel p d) c) = c :=
  tendsto_nhds_unique (tendsto_fermionicProfQSum hp2 hd hcop hq _) (tendsto_const_nhds.congr
    fun N ↦ (fermionicProfQSum_const hp2 hd (one_add_pow_ne_zero' hp2 hq (d * p ^ N)) c).symm)
/-- Norm bound `‖fermionicProfQIntegral p hp2 hd hcop q hq f‖ ≤ ‖f‖`. -/
theorem norm_fermionicProfQIntegral_le (hp2 : p ≠ 2) {d : ℕ} [NeZero d] (hd : Odd d)
    (hcop : Nat.Coprime d p) {q : K} (hq : ‖q - 1‖ < 1) (f : C(ProfiniteLevel p d, E)) :
    ‖fermionicProfQIntegral p hp2 hd hcop q hq f‖ ≤ ‖f‖ :=
  le_of_tendsto (tendsto_fermionicProfQSum hp2 hd hcop hq f).norm
    (Eventually.of_forall fun N ↦ norm_fermionicProfQSum_le hp2 hq f N)
/-- Definitional unfolding of `PadicInt.fermionicProfQMeasure`. -/
theorem fermionicProfQMeasure_def (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d) (hcop : Nat.Coprime d p)
    [CompleteSpace K] {q : K} (hq : ‖q - 1‖ < 1) : fermionicProfQMeasure p hp2 hd hcop q hq =
      AbstractMeasure.toCLMEquiv.symm (fermionicProfQIntegral p hp2 hd hcop q hq) := by rfl
@[simp, grind =] theorem fermionicProfQMeasure_apply (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (hcop : Nat.Coprime d p) [CompleteSpace K] {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(ProfiniteLevel p d, K)) :
    fermionicProfQMeasure p hp2 hd hcop q hq f = fermionicProfQIntegral p hp2 hd hcop q hq f :=
  AbstractMeasure.coe_symm_toCLMEquiv _ f
/-- Norm bound `‖fermionicProfQMeasure p hp2 hd hcop q hq f‖ ≤ ‖f‖`. -/
theorem norm_fermionicProfQMeasure_apply_le (hp2 : p ≠ 2) {d : ℕ} [NeZero d] (hd : Odd d)
    (hcop : Nat.Coprime d p) [CompleteSpace K] {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(ProfiniteLevel p d, K)) : ‖fermionicProfQMeasure p hp2 hd hcop q hq f‖ ≤ ‖f‖ := by
  rw [fermionicProfQMeasure_apply]; exact norm_fermionicProfQIntegral_le hp2 hd hcop hq f
/-- Residue-slice decomposition of `fermionicProfQIntegral` into `d` integrals on `ℤ_[p]`. -/
theorem fermionicProfQIntegral_eq_sum_slice (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (hcop : Nat.Coprime d p) {q : K} (hq : ‖q - 1‖ < 1) (f : C(ProfiniteLevel p d, E)) :
    fermionicProfQIntegral p hp2 hd hcop q hq f = ((1 + q) / (1 + q ^ d)) • ∑ a ∈ Finset.range d,
      (-q) ^ a • fermionicQIntegral p hp2 (q ^ d)
        (by simpa only [zpow_natCast] using norm_zpow_sub_one_lt_one hq d)
        (f.comp (profiniteSlice hcop a)) := by
  have hqd : ‖q ^ d - 1‖ < 1 := by simpa only [zpow_natCast] using norm_zpow_sub_one_lt_one hq d
  exact tendsto_nhds_unique (tendsto_fermionicProfQSum hp2 hd hcop hq f)
    (((tendsto_finsetSum (Finset.range d) fun a _ ↦
      (tendsto_fermionicQSum hp2 hqd (f.comp (profiniteSlice hcop a))).const_smul
        ((-q) ^ a)).const_smul ((1 + q) / (1 + q ^ d))).congr fun N ↦
          (fermionicProfQSum_eq_sum_fermionicQSum hp2 hd hcop hq f N).symm)
/-- Residue-slice decomposition of `fermionicProfQIntegral` at `q⁻¹` via `[d]_{-q⁻¹}`. -/
theorem fermionicProfQIntegral_inv_eq_sum_slice (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (hcop : Nat.Coprime d p) {q : K} (hq : ‖q - 1‖ < 1) (f : C(ProfiniteLevel p d, E)) :
    fermionicProfQIntegral p hp2 hd hcop q⁻¹ (norm_inv_sub_one_lt_one hq) f =
      (QAnalogue.qInt (-q⁻¹) d)⁻¹ • ∑ a ∈ Finset.range d, (-q⁻¹) ^ a •
        fermionicQIntegral p hp2 (q ^ d)⁻¹ (norm_inv_sub_one_lt_one
          (by simpa only [zpow_natCast] using norm_zpow_sub_one_lt_one hq d))
          (f.comp (profiniteSlice hcop a)) := by
  have hq' : ‖q⁻¹ - 1‖ < 1 := norm_inv_sub_one_lt_one hq
  have h1 : 1 + q⁻¹ ≠ 0 := by simpa only [pow_one] using one_add_pow_ne_zero' hp2 hq' 1
  rw [fermionicProfQIntegral_eq_sum_slice hp2 hd hcop hq' f, qInt_neg_odd h1 hd, inv_div]
  have hcongr : ∀ (a : ℕ) (u₁ u₂ : K) (hu₁ : ‖u₁ - 1‖ < 1) (hu₂ : ‖u₂ - 1‖ < 1), u₁ = u₂ →
      fermionicQIntegral p hp2 u₁ hu₁ (f.comp (profiniteSlice hcop a)) =
        fermionicQIntegral p hp2 u₂ hu₂ (f.comp (profiniteSlice hcop a)) := by
    rintro _ _ _ _ _ rfl; rfl
  exact congrArg _ (Finset.sum_congr rfl fun a _ ↦ congrArg _ (hcongr a _ _ _ _ (inv_pow q d)))
/-- Pullback compatibility of `fermionicProfQIntegral` along `σ : ProfiniteLevel p d → ℤ_[p]`. -/
theorem fermionicProfQIntegral_comp_sigma (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (hcop : Nat.Coprime d p) {q : K} (hq : ‖q - 1‖ < 1) (g : C(ℤ_[p], E)) :
    fermionicProfQIntegral p hp2 hd hcop q hq
        (g.comp ⟨profiniteSigma p d, continuous_profiniteSigma p d⟩) =
      fermionicQIntegral p hp2 q hq g := by
  let gσ : C(ProfiniteLevel p d, E) := g.comp ⟨profiniteSigma p d, continuous_profiniteSigma p d⟩
  refine sub_eq_zero.mp (tendsto_nhds_unique
    ((tendsto_fermionicProfQSum hp2 hd hcop hq gσ).sub (tendsto_fermionicQSum hp2 hq g)) ?_)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδpos, hδg⟩ := g.uniform_continuity (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := PadicInt.exists_pow_neg_lt p hδpos
  refine ⟨N₀, fun N hN ↦ ?_⟩; set M := p ^ N; have hoddM : Odd M := (hp.out.odd_of_ne_two hp2).pow
  have hbase : fermionicQSum p q g N = ((1 + q) / (1 + q ^ (d * M))) •
      ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range d, (-q) ^ (r + M * j) • g (r : ℤ_[p]) := by
    rw [show ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range d, (-q) ^ (r + M * j) • g (r : ℤ_[p]) =
        (∑ j ∈ Finset.range d, (-(q ^ M)) ^ j) •
          ∑ r ∈ Finset.range M, (-q) ^ r • g (r : ℤ_[p]) by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [pow_add, pow_mul (-q) M j, hoddM.neg_pow, mul_comm ((-q) ^ r), smul_smul],
      smul_smul, show ∑ j ∈ Finset.range d, (-(q ^ M)) ^ j = (1 + q ^ (d * M)) / (1 + q ^ M) from
        (eq_div_iff (one_add_pow_ne_zero' hp2 hq M)).mpr
          (by rw [mul_comm, sum_range_neg_pow_odd (q ^ M) hd, ← pow_mul, mul_comm M d]),
      div_mul_div_cancel₀ (one_add_pow_ne_zero' hp2 hq (d * M)), fermionicQSum_def]
  have hprof : fermionicProfQSum p d q gσ N = ((1 + q) / (1 + q ^ (d * M))) •
      ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range d,
        (-q) ^ (r + M * j) • g ((r + M * j : ℕ) : ℤ_[p]) := by
    rw [fermionicProfQSum_def, show d * p ^ N = M * d from mul_comm d M, sum_range_mul_split _ M d]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp [gσ, ContinuousMap.comp_apply])
  rw [dist_zero_right, hprof, hbase, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    norm_div_one_add_pow_eq_one' hp2 hq (d * M), one_mul]
  refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun r _ ↦ ?_
    ).trans_lt (half_lt_self hε)
  rw [← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun j _ ↦ ?_
  rw [← smul_sub, norm_smul, norm_pow, norm_neg, norm_eq_one_of_norm_sub_one_lt_one hq,
    one_pow, one_mul, ← dist_eq_norm]; refine (hδg ?_).le
  rw [dist_eq_norm, show ((r + M * j : ℕ) : ℤ_[p]) - (r : ℤ_[p]) =
      (p : ℤ_[p]) ^ N * (j : ℤ_[p]) by push_cast [M]; ring, norm_mul, PadicInt.norm_p_pow]
  exact ((mul_le_of_le_one_right (zpow_nonneg (by positivity) _) (PadicInt.norm_le_one _)).trans
    (zpow_le_zpow_right₀ ((mod_cast hp.out.one_lt : (1 : ℝ) < p).le) (by omega))).trans_lt hN₀
end FermionicProfIntegralAPI

/-! ### 4. Shift equations on `ℤ_[p]` and `X_d`, and counterexample to the printed exponent -/

section ShiftEquations
private lemma qInt_two_eq_one_add {R : Type*} [Semiring R] (q : R) :
    QAnalogue.qInt q 2 = 1 + q := by simp [QAnalogue.qInt_def, Finset.sum_range_succ]
private lemma pow_shift_add_of_iter {X K E : Type*} [Ring X] [TopologicalSpace X]
    [IsTopologicalRing X] [Field K] [AddCommGroup E] [TopologicalSpace E] [Module K E]
    (I : C(X, E) → E) (q : K) (f : C(X, E)) {n : ℕ} (hn : 1 ≤ n)
    (hiter : (-q) ^ n • I (f.comp ⟨fun x ↦ x + n, by fun_prop⟩) +
      (1 + q) • ∑ l ∈ Finset.range n, (-q) ^ l • f (l : X) = I f) :
    q ^ n • I (f.comp ⟨fun x ↦ x + n, by fun_prop⟩) + (-1 : K) ^ (n - 1) • I f =
      QAnalogue.qInt q 2 • ∑ l ∈ Finset.range n, (-1 : K) ^ (n - 1 - l) • q ^ l • f (l : X) := by
  have hmul := congrArg (((-1 : K) ^ n) • ·) hiter
  rw [smul_add, smul_smul, show (-1 : K) ^ n * (-q) ^ n = q ^ n by
      rw [← mul_pow, neg_one_mul, neg_neg], smul_comm ((-1 : K) ^ n) (1 + q), Finset.smul_sum,
    show (-1 : K) ^ n • I f = -((-1 : K) ^ (n - 1) • I f) by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm, ← neg_eq_neg_one_mul,
        neg_smul],
    show ∑ l ∈ Finset.range n, (-1 : K) ^ n • ((-q) ^ l • f (l : X)) =
        -(∑ l ∈ Finset.range n, (-1 : K) ^ (n - 1 - l) • q ^ l • f (l : X)) by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlt : l < n := Finset.mem_range.mp hl
      rw [smul_smul, neg_eq_neg_one_mul q, mul_pow, ← mul_assoc, ← pow_add, ← neg_smul, ← smul_smul]
      exact congrArg (· • (q ^ l • f (l : X))) (by
        rw [show n + l = (n - 1 - l) + (2 * l + 1) by omega, pow_add, pow_succ, pow_mul, neg_one_sq,
          one_pow, one_mul, mul_neg_one]),
    smul_neg, ← qInt_two_eq_one_add] at hmul
  exact eq_of_sub_eq_zero (by rw [← add_eq_zero_iff_eq_neg.mpr hmul]; abel)
private lemma inv_odd_shift_add_of_pow_shift {X K E : Type*} [Ring X] [TopologicalSpace X]
    [IsTopologicalRing X] [Field K] [AddCommGroup E] [TopologicalSpace E] [Module K E]
    (I' : C(X, E) → E) {q : K} (hq0 : q ≠ 0) (f : C(X, E)) {d : ℕ} (hd : Odd d)
    (hpow : (q⁻¹) ^ d • I' (f.comp ⟨fun x ↦ x + d, by fun_prop⟩) + (-1 : K) ^ (d - 1) • I' f =
      QAnalogue.qInt q⁻¹ 2 • ∑ l ∈ Finset.range d, (-1 : K) ^ (d - 1 - l) • (q⁻¹) ^ l • f (l : X)) :
    I' (f.comp ⟨fun x ↦ x + d, by fun_prop⟩) + q ^ d • I' f =
      QAnalogue.qInt q 2 • ∑ l ∈ Finset.range d, (-1 : K) ^ l • q ^ (d - 1 - l) • f (l : X) := by
  have heven : Even (d - 1) := by rcases hd with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  have hmul := congrArg ((q ^ d) • ·) hpow
  rw [heven.neg_one_pow, one_smul, smul_add, smul_smul, ← mul_pow, mul_inv_cancel₀ hq0, one_pow,
    one_smul, show QAnalogue.qInt q⁻¹ 2 = QAnalogue.qInt q 2 * q⁻¹ by
      rw [qInt_two_eq_one_add, qInt_two_eq_one_add, add_mul, one_mul, mul_inv_cancel₀ hq0,
        add_comm],
    ← smul_smul (QAnalogue.qInt q 2) q⁻¹, Finset.smul_sum, smul_comm (q ^ d) (QAnalogue.qInt q 2),
    Finset.smul_sum] at hmul
  rw [hmul]
  refine congrArg (fun v : E ↦ QAnalogue.qInt q 2 • v) <| Finset.sum_congr rfl fun l hl ↦ ?_
  have hlt : l < d := Finset.mem_range.mp hl
  have hsign : (-1 : K) ^ (d - 1 - l) = (-1 : K) ^ l :=
    mul_right_cancel₀ (pow_ne_zero l (neg_ne_zero.mpr one_ne_zero)) <| by
      rw [← pow_add, ← pow_add, show d - 1 - l + l = d - 1 by omega, heven.neg_one_pow, ← two_mul,
        pow_mul, neg_one_sq, one_pow]
  have hqpow : q ^ d * q⁻¹ * (q⁻¹) ^ l = q ^ (d - 1 - l) := by
    rw [← zpow_natCast q d, ← zpow_neg_one q, ← zpow_natCast _ l, ← zpow_mul, ← zpow_add₀ hq0,
      ← zpow_add₀ hq0, ← zpow_natCast]; congr 1; omega
  rw [hsign, smul_smul, smul_comm (q ^ d * q⁻¹) ((-1 : K) ^ l), smul_smul (q ^ d * q⁻¹) (q⁻¹ ^ l),
    hqpow]

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [IsUltrametricDist E] [CompleteSpace E]
/-- Iterated `n`-step translation equation on `C(ℤ_[p], E)` with `[2]_q` prefactor. -/
theorem fermionicQIntegral_pow_shift_add (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(ℤ_[p], E)) {n : ℕ} (hn : 1 ≤ n) :
    q ^ n • fermionicQIntegral p hp2 q hq (f.comp ⟨fun x ↦ x + n, by fun_prop⟩) +
      (-1 : K) ^ (n - 1) • fermionicQIntegral p hp2 q hq f =
        QAnalogue.qInt q 2 • ∑ l ∈ Finset.range n, (-1 : K) ^ (n - 1 - l) • q ^ l • f (l : ℤ_[p]) :=
  pow_shift_add_of_iter (fermionicQIntegral p hp2 q hq) q f hn
    (fermionicQIntegral_add_natCast hp2 hq f n)
/-- Single-step `q`-difference equation on `C(ℤ_[p], E)` written with `[2]_q`. -/
theorem fermionicQIntegral_shift_qInt_two (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(ℤ_[p], E)) : q • fermionicQIntegral p hp2 q hq (f.comp ⟨fun x ↦ x + 1, by fun_prop⟩) +
      fermionicQIntegral p hp2 q hq f = QAnalogue.qInt q 2 • f 0 := by
  rw [qInt_two_eq_one_add]; exact fermionicQIntegral_shift_eq hp2 hq f
/-- Single-step `q⁻¹`-difference equation on `C(ℤ_[p], E)` written with `[2]_q`. -/
theorem fermionicQIntegral_inv_shift_qInt_two (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(ℤ_[p], E)) : fermionicQIntegral p hp2 q⁻¹ (norm_inv_sub_one_lt_one hq)
        (f.comp ⟨fun x ↦ x + 1, by fun_prop⟩) +
      q • fermionicQIntegral p hp2 q⁻¹ (norm_inv_sub_one_lt_one hq) f = QAnalogue.qInt q 2 • f 0 :=
  by simpa only [pow_one, Finset.sum_range_one, Nat.sub_self, pow_zero, one_smul, Nat.cast_zero,
      Nat.cast_one] using inv_odd_shift_add_of_pow_shift
        (fermionicQIntegral p hp2 q⁻¹ (norm_inv_sub_one_lt_one hq))
        (ne_zero_of_norm_sub_one_lt_one hq) f odd_one
        (fermionicQIntegral_pow_shift_add hp2 (norm_inv_sub_one_lt_one hq) f le_rfl)
/-- Odd-`d` translation equation at `q⁻¹` on `C(ℤ_[p], E)` with exponent `d - 1 - l`. -/
theorem fermionicQIntegral_inv_odd_shift_add (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (f : C(ℤ_[p], E)) {d : ℕ} (hd : Odd d) :
    fermionicQIntegral p hp2 q⁻¹ (norm_inv_sub_one_lt_one hq)
        (f.comp ⟨fun x ↦ x + d, by fun_prop⟩) +
      q ^ d • fermionicQIntegral p hp2 q⁻¹ (norm_inv_sub_one_lt_one hq) f =
        QAnalogue.qInt q 2 • ∑ l ∈ Finset.range d, (-1 : K) ^ l • q ^ (d - 1 - l) • f (l : ℤ_[p]) :=
  inv_odd_shift_add_of_pow_shift (fermionicQIntegral p hp2 q⁻¹ (norm_inv_sub_one_lt_one hq))
    (ne_zero_of_norm_sub_one_lt_one hq) f hd
    (fermionicQIntegral_pow_shift_add hp2 (norm_inv_sub_one_lt_one hq) f hd.pos)
private lemma fermionicProfQIntegral_shift_eq (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (hcop : Nat.Coprime d p) {q : K} (hq : ‖q - 1‖ < 1) (f : C(ProfiniteLevel p d, E)) :
    q • fermionicProfQIntegral p hp2 hd hcop q hq (f.comp ⟨fun x ↦ x + 1, by fun_prop⟩) +
      fermionicProfQIntegral p hp2 hd hcop q hq f = (1 + q) • f 0 := by
  have hqpow : Tendsto (fun N : ℕ ↦ q ^ (d * p ^ N)) atTop (𝓝 1) := by
    simpa only [pow_mul] using tendsto_pow_pow_prime (p := p)
      (by simpa only [zpow_natCast] using norm_zpow_sub_one_lt_one hq d)
  have htwo : (1 + 1 : K) ≠ 0 := by
    simpa only [one_add_one_eq_two] using
      norm_ne_zero_iff.mp (by rw [norm_two_eq_one_of_ne_two hp2]; exact one_ne_zero)
  have hcoeff := ((tendsto_const_nhds (x := 1 + q)).mul hqpow).div
    ((tendsto_const_nhds (x := (1 : K))).add hqpow) htwo
  have hrhs : Tendsto (fun N ↦ (1 + q) • f 0 +
      ((1 + q) * q ^ (d * p ^ N) / (1 + q ^ (d * p ^ N))) •
        (f ((d * p ^ N : ℕ) : ProfiniteLevel p d) - f 0)) atTop (𝓝 ((1 + q) • f 0)) := by
    simpa only [Pi.div_apply, Function.comp_def, sub_self, smul_zero, add_zero] using
      tendsto_const_nhds.add (hcoeff.smul
        (((f.continuous.tendsto 0).comp (tendsto_natCast_mul_pow_profiniteLevel p d)).sub
          (tendsto_const_nhds (x := f 0))))
  exact tendsto_nhds_unique (((tendsto_fermionicProfQSum hp2 hd hcop hq _).const_smul q).add
    (tendsto_fermionicProfQSum hp2 hd hcop hq f)) (hrhs.congr fun N ↦
      (fermionicProfQSum_shift_relation hp2 hd (one_add_pow_ne_zero' hp2 hq (d * p ^ N)) f).symm)
private lemma fermionicProfQIntegral_add_natCast (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (hcop : Nat.Coprime d p) {q : K} (hq : ‖q - 1‖ < 1) (f : C(ProfiniteLevel p d, E)) (m : ℕ) :
    (-q) ^ m • fermionicProfQIntegral p hp2 hd hcop q hq (f.comp ⟨fun x ↦ x + m, by fun_prop⟩) +
      (1 + q) • ∑ j ∈ Finset.range m, (-q) ^ j • f (j : ProfiniteLevel p d) =
        fermionicProfQIntegral p hp2 hd hcop q hq f := by
  induction m with
  | zero =>
    rw [pow_zero, one_smul, Finset.range_zero, Finset.sum_empty, smul_zero, add_zero,
      show f.comp ⟨fun x ↦ x + ((0 : ℕ) : ProfiniteLevel p d), by fun_prop⟩ = f by ext x; simp]
  | succ m ih =>
    let gm : C(ProfiniteLevel p d, E) := f.comp ⟨fun x ↦ x + m, by fun_prop⟩
    rw [Finset.sum_range_succ, smul_add, smul_comm (1 + q) ((-q) ^ m), ← add_assoc,
      add_right_comm _ ((1 + q) • _), show (-q) ^ (m + 1) • fermionicProfQIntegral p hp2 hd hcop q
          hq (f.comp ⟨fun x ↦ x + ((m + 1 : ℕ) : ProfiniteLevel p d), by fun_prop⟩) +
        (-q) ^ m • ((1 + q) • f (m : ProfiniteLevel p d)) =
        (-q) ^ m • fermionicProfQIntegral p hp2 hd hcop q hq gm by
        rw [pow_succ', neg_mul, neg_smul, ← smul_smul q ((-q) ^ m), smul_comm q ((-q) ^ m),
          ← show gm.comp ⟨fun x ↦ x + 1, by fun_prop⟩ =
              f.comp ⟨fun x ↦ x + ((m + 1 : ℕ) : ProfiniteLevel p d), by fun_prop⟩ by
            ext x; simp [gm, add_assoc, add_comm (1 : ProfiniteLevel p d)],
          show f (m : ProfiniteLevel p d) = gm 0 by simp [gm],
          ← fermionicProfQIntegral_shift_eq hp2 hd hcop hq gm, smul_add]; abel]; exact ih
/-- Iterated `n`-step translation equation on `C(ProfiniteLevel p d, E)` with `[2]_q` prefactor. -/
theorem fermionicProfQIntegral_pow_shift_add (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (hcop : Nat.Coprime d p) {q : K} (hq : ‖q - 1‖ < 1) (f : C(ProfiniteLevel p d, E))
    {n : ℕ} (hn : 1 ≤ n) :
    q ^ n • fermionicProfQIntegral p hp2 hd hcop q hq (f.comp ⟨fun x ↦ x + n, by fun_prop⟩) +
      (-1 : K) ^ (n - 1) • fermionicProfQIntegral p hp2 hd hcop q hq f =
        QAnalogue.qInt q 2 •
          ∑ l ∈ Finset.range n, (-1 : K) ^ (n - 1 - l) • q ^ l • f (l : ProfiniteLevel p d) :=
  pow_shift_add_of_iter (fermionicProfQIntegral p hp2 hd hcop q hq) q f hn
    (fermionicProfQIntegral_add_natCast hp2 hd hcop hq f n)
/-- Single-step `q`-difference equation on `C(ProfiniteLevel p d, E)` written with `[2]_q`. -/
theorem fermionicProfQIntegral_shift_qInt_two (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (hcop : Nat.Coprime d p) {q : K} (hq : ‖q - 1‖ < 1) (f : C(ProfiniteLevel p d, E)) :
    q • fermionicProfQIntegral p hp2 hd hcop q hq (f.comp ⟨fun x ↦ x + 1, by fun_prop⟩) +
      fermionicProfQIntegral p hp2 hd hcop q hq f = QAnalogue.qInt q 2 • f 0 := by
  rw [qInt_two_eq_one_add]; exact fermionicProfQIntegral_shift_eq hp2 hd hcop hq f
/-- Single-step `q⁻¹`-difference equation on `C(ProfiniteLevel p d, E)` written with `[2]_q`. -/
theorem fermionicProfQIntegral_inv_shift_qInt_two (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (hcop : Nat.Coprime d p) {q : K} (hq : ‖q - 1‖ < 1) (f : C(ProfiniteLevel p d, E)) :
    fermionicProfQIntegral p hp2 hd hcop q⁻¹ (norm_inv_sub_one_lt_one hq)
        (f.comp ⟨fun x ↦ x + 1, by fun_prop⟩) +
      q • fermionicProfQIntegral p hp2 hd hcop q⁻¹ (norm_inv_sub_one_lt_one hq) f =
        QAnalogue.qInt q 2 • f 0 := by
  simpa only [pow_one, Finset.sum_range_one, Nat.sub_self, pow_zero, one_smul, Nat.cast_zero,
    Nat.cast_one] using inv_odd_shift_add_of_pow_shift
      (fermionicProfQIntegral p hp2 hd hcop q⁻¹ (norm_inv_sub_one_lt_one hq))
      (ne_zero_of_norm_sub_one_lt_one hq) f odd_one
      (fermionicProfQIntegral_pow_shift_add hp2 hd hcop (norm_inv_sub_one_lt_one hq) f le_rfl)
/-- Repaired odd-`d` translation equation at `q⁻¹` on `C(ProfiniteLevel p d, E)`. -/
theorem fermionicProfQIntegral_inv_odd_shift_add (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (hcop : Nat.Coprime d p) {q : K} (hq : ‖q - 1‖ < 1) (f : C(ProfiniteLevel p d, E)) :
    fermionicProfQIntegral p hp2 hd hcop q⁻¹ (norm_inv_sub_one_lt_one hq)
        (f.comp ⟨fun x ↦ x + d, by fun_prop⟩) +
      q ^ d • fermionicProfQIntegral p hp2 hd hcop q⁻¹ (norm_inv_sub_one_lt_one hq) f =
        QAnalogue.qInt q 2 •
          ∑ l ∈ Finset.range d, (-1 : K) ^ l • q ^ (d - 1 - l) • f (l : ProfiniteLevel p d) :=
  inv_odd_shift_add_of_pow_shift
    (fermionicProfQIntegral p hp2 hd hcop q⁻¹ (norm_inv_sub_one_lt_one hq))
    (ne_zero_of_norm_sub_one_lt_one hq) f hd
    (fermionicProfQIntegral_pow_shift_add hp2 hd hcop (norm_inv_sub_one_lt_one hq) f hd.pos)
end ShiftEquations

section Counterexample
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
/-- Counterexample on `ProfiniteLevel 5 3` over `ℂ_[5]` at `p = 5`, `d = 3`, `q = 6`, and `f = 1`:
`‖q - 1‖ < 1`, the left-hand side equals `217`, whereas `q ^ (d - l + 1)` gives `7812 ≠ 217`. -/
theorem not_fermionicProfQIntegral_inv_shift_printed_eq :
    let q : ℂ_[5] := 6
    let f : C(ProfiniteLevel 5 3, ℂ_[5]) := ContinuousMap.const (ProfiniteLevel 5 3) 1
    ∃ hq : ‖q - 1‖ < 1,
      let lhs := fermionicProfQIntegral 5 (by decide) (d := 3) (by decide) (by decide)
        q⁻¹ (norm_inv_sub_one_lt_one hq) (f.comp ⟨fun x ↦ x + (3 : ℕ), by fun_prop⟩) +
        q ^ (3 : ℕ) • fermionicProfQIntegral 5 (by decide) (d := 3) (by decide) (by decide)
          q⁻¹ (norm_inv_sub_one_lt_one hq) f
      let rhs := QAnalogue.qInt q 2 • ∑ l ∈ Finset.range 3,
        (-1 : ℂ_[5]) ^ l • q ^ (3 - l + 1) • f (l : ProfiniteLevel 5 3)
      lhs = (217 : ℂ_[5]) ∧ rhs = (7812 : ℂ_[5]) ∧ lhs ≠ rhs := by
  intro q f
  have hq : ‖q - 1‖ < 1 := by
    rw [show q - 1 = ((5 : ℕ) : ℂ_[5]) by norm_num [q],
      TauCeti.norm_natCast_eq_norm_padic (p := 5), Padic.norm_p]; norm_num
  refine ⟨hq, ?_⟩; intro lhs rhs
  have hcomp : f.comp ⟨fun x : ProfiniteLevel 5 3 ↦ x + (3 : ℕ), by fun_prop⟩ = f := by ext; rfl
  have hlhs : lhs = 217 := by
    dsimp only [lhs]; rw [hcomp]
    simp only [f, fermionicProfQIntegral_const, smul_eq_mul, mul_one]; norm_num [q]
  have hrhs : rhs = 7812 := by
    dsimp only [rhs]; rw [qInt_two_eq_one_add]
    simp only [f, ContinuousMap.const_apply, Finset.sum_range_succ, Finset.sum_range_zero,
      smul_eq_mul, mul_one]; norm_num [q]
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩
end Counterexample

end PadicInt

end Papers.arxiv_1208_0589
