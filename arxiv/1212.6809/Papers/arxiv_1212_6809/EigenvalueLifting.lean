module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingfei Pan, Kun Wang, "About the bound of
   the C* exponential length", arXiv:1212.6809, https://arxiv.org/abs/1212.6809. Public domain
   dedication under CC-PDDC (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Constructions.Sym.Invariants
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.UnitInterval

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.Topology.Covering.Homeomorph
import TauCeti.Topology.Homotopy.Lifting.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Symmetric-Power Covering, Eigenvalue Lifting, and Spectral Continuity for arXiv:1212.6809

Formalizes the symmetric-power covering space, homotopy lifting of simple circle-valued spectra,
and continuity of the unitary eigenvalue map in Qingfei Pan and Kun Wang,
*About the bound of the $C^*$ exponential length* (`arXiv:1212.6809`).

## Main declarations

- `distinctTupleSet`, `distinctSymSet`: ordered and unordered configuration spaces of pairwise
  distinct `k`-tuples in a space `Y`, with `_def` and `@[simp]` membership API.
- `symBottleneckDist`, `symMetricSpace`, `symBottleneckDist_ofFn_eq_inf'_sup`: bottleneck metric
  on `Sym Y k` compatible with `Sym.instTopologicalSpace`, characterized for `k ≥ 1` as
  `min_{σ} max_i dist (y i) (y' (σ i))`.
- `symOfFnDistinct`, `isCoveringMap_symOfFn_distinct`: restriction of `Sym.ofFn` to the distinct
  locus is a covering map for every metric space `Y`.
- `exists_continuous_path_lift_of_mem_distinctSymSet`,
  `exists_continuous_homotopy_lift_of_mem_distinctSymSet`: continuous 1-parameter and
  2-parameter lifting of simple circle-valued symmetric-power maps.
- `unitarySpectrumSym`, `unitarySpectrumSym_spec`, `continuous_unitarySpectrumSym`,
  `tendsto_bottleneckDist_unitarySpectrumSym`, `unitarySpectrumSym_mem_distinctSymSet_iff`:
  continuous unitary eigenvalue map `U(k) → Sym Circle k` and its simple-spectrum bridge.

## Source correspondence

`main.tex` (`arXiv:1212.6809`, lines 322--352):
- Section 3, Definition (lines 322--324): `distinctTupleSet`, `distinctSymSet`,
  `symBottleneckDist_ofFn_eq_inf'_sup`.
- Section 3, Lemma `\label{cover}` (lines 326--333): `symOfFnDistinct`,
  `isCoveringMap_symOfFn_distinct`.
- Section 3, Lemma `\label{sm}` (lines 336--349):
  `exists_continuous_path_lift_of_mem_distinctSymSet`,
  `exists_continuous_homotopy_lift_of_mem_distinctSymSet`.
- Section 3, Remark 3.7 (lines 350--352): `unitarySpectrumSym`,
  `unitarySpectrumSym_spec`, `continuous_unitarySpectrumSym`,
  `tendsto_bottleneckDist_unitarySpectrumSym`, `unitarySpectrumSym_mem_distinctSymSet_iff`.
-/

public section
noncomputable section

open Filter Metric Polynomial Topology

namespace Papers.arxiv_1212_6809

/-! ### Section 1: Distinct Locus and Bottleneck Metric on Symmetric Powers -/

section DistinctLocus

/-- Ordered configuration space of pairwise distinct `k`-tuples in `Y`. -/
def distinctTupleSet (Y : Type*) (k : ℕ) : Set (Fin k → Y) :=
  {y | Function.Injective y}

/-- Unordered configuration space of `k`-element sets of pairwise distinct points in `Y`,
viewed inside the `k`-th symmetric power `Sym Y k`. -/
def distinctSymSet (Y : Type*) (k : ℕ) : Set (Sym Y k) :=
  Sym.ofFn '' distinctTupleSet Y k

theorem distinctTupleSet_def (Y : Type*) (k : ℕ) :
    distinctTupleSet Y k = {y | Function.Injective y} := by rfl

theorem distinctSymSet_def (Y : Type*) (k : ℕ) :
    distinctSymSet Y k = Sym.ofFn '' distinctTupleSet Y k := by rfl

@[simp]
theorem mem_distinctTupleSet_iff {Y : Type*} {k : ℕ} {y : Fin k → Y} :
    y ∈ distinctTupleSet Y k ↔ Function.Injective y := by rfl

@[simp]
theorem mem_distinctSymSet_iff {Y : Type*} {k : ℕ} {s : Sym Y k} :
    s ∈ distinctSymSet Y k ↔ ∃ y : Fin k → Y, Function.Injective y ∧ Sym.ofFn y = s := by
  rfl

/-- An unordered tuple `Sym.ofFn y` lies in `distinctSymSet Y k` iff `y` is injective. -/
theorem ofFn_mem_distinctSymSet_iff {Y : Type*} {k : ℕ} {y : Fin k → Y} :
    Sym.ofFn y ∈ distinctSymSet Y k ↔ Function.Injective y := by
  constructor
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨σ, rfl⟩ := Sym.ofFn_eq_ofFn_iff.mp hxy
    exact hx.comp σ.injective
  · intro hy
    exact ⟨y, hy, rfl⟩

/-- Preimage of `distinctSymSet Y k` under `Sym.ofFn` is `distinctTupleSet Y k`. -/
theorem preimage_distinctSymSet_ofFn (Y : Type*) (k : ℕ) :
    (Sym.ofFn : (Fin k → Y) → Sym Y k) ⁻¹' distinctSymSet Y k = distinctTupleSet Y k := by
  ext y
  exact ofFn_mem_distinctSymSet_iff

/-- In any Hausdorff space `Y`, `distinctTupleSet Y k` is open in `Fin k → Y`. -/
theorem isOpen_distinctTupleSet {Y : Type*} [TopologicalSpace Y] [T2Space Y] (k : ℕ) :
    IsOpen (distinctTupleSet Y k) := by
  have heq : distinctTupleSet Y k =
      ⋂ p : {p : Fin k × Fin k // p.1 ≠ p.2}, {y : Fin k → Y | y p.1.1 ≠ y p.1.2} := by
    ext y
    simp only [mem_distinctTupleSet_iff, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall,
      Function.Injective]
    constructor
    · intro hy p hp hEq
      exact hp (hy hEq)
    · intro hy i j hij
      by_contra hne
      exact hy (i, j) hne hij
  rw [heq]
  exact isOpen_iInter_of_finite fun p ↦
    isOpen_ne_fun (continuous_apply p.1.1) (continuous_apply p.1.2)

/-- In any Hausdorff space `Y`, `distinctSymSet Y k` is open in `Sym Y k`. -/
theorem isOpen_distinctSymSet {Y : Type*} [TopologicalSpace Y] [T2Space Y] (k : ℕ) :
    IsOpen (distinctSymSet Y k) := by
  rw [distinctSymSet_def]
  exact Sym.isOpenMap_ofFn _ (isOpen_distinctTupleSet k)

/-- On nonempty finite tuples `Fin k → Y` (`k ≥ 1`), the `ℓ^∞` product distance equals the
finite supremum `Finset.univ.sup'` of coordinate distances. -/
theorem dist_pi_eq_sup'_of_pos {Y : Type*} [PseudoMetricSpace Y] {k : ℕ} (hk : 1 ≤ k)
    (y y' : Fin k → Y) :
    dist y y' =
      Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i : Fin k ↦ dist (y i) (y' i) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine le_antisymm ?_ ?_
  · rw [dist_pi_le_iff']
    intro i
    exact Finset.le_sup' (fun j : Fin k ↦ dist (y j) (y' j)) (Finset.mem_univ i)
  · exact Finset.sup'_le _ _ fun i _ ↦ dist_le_pi_dist y y' i

private lemma dist_pi_comp_perm {Y : Type*} [PseudoMetricSpace Y] {k : ℕ}
    (u v : Fin k → Y) (σ : Equiv.Perm (Fin k)) :
    dist (u ∘ σ) (v ∘ σ) = dist u v := by
  refine le_antisymm ?_ ?_
  · rw [dist_pi_le_iff dist_nonneg]
    intro i
    exact dist_le_pi_dist u v (σ i)
  · rw [dist_pi_le_iff dist_nonneg]
    intro i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      dist_le_pi_dist (u ∘ σ) (v ∘ σ) (σ.symm i)

/-- Bottleneck distance on the `k`-th symmetric power `Sym Y k` of a pseudometric space `Y`,
characterized on `Sym.ofFn` by `min_{σ ∈ S_k} dist y (y' ∘ σ)`. -/
def symBottleneckDist {Y : Type*} [PseudoMetricSpace Y] {k : ℕ} (a b : Sym Y k) : ℝ :=
  let y := Function.surjInv Sym.ofFn_surjective a
  let y' := Function.surjInv Sym.ofFn_surjective b
  Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin k) ↦ dist y (y' ∘ σ)

/-- Explicit formula for `symBottleneckDist` on ordered representatives `Sym.ofFn y` and
`Sym.ofFn y'`. -/
theorem symBottleneckDist_ofFn {Y : Type*} [PseudoMetricSpace Y] {k : ℕ} (y y' : Fin k → Y) :
    symBottleneckDist (Sym.ofFn y) (Sym.ofFn y') =
      Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin k) ↦ dist y (y' ∘ σ) := by
  dsimp only [symBottleneckDist]
  set x := Function.surjInv Sym.ofFn_surjective (Sym.ofFn y)
  set x' := Function.surjInv Sym.ofFn_surjective (Sym.ofFn y')
  have hx : Sym.ofFn y = Sym.ofFn x :=
    (Function.surjInv_eq Sym.ofFn_surjective (Sym.ofFn y)).symm
  have hx' : Sym.ofFn y' = Sym.ofFn x' :=
    (Function.surjInv_eq Sym.ofFn_surjective (Sym.ofFn y')).symm
  obtain ⟨τ₁, hτ₁⟩ := Sym.ofFn_eq_ofFn_iff.mp hx
  obtain ⟨τ₂, hτ₂⟩ := Sym.ofFn_eq_ofFn_iff.mp hx'
  have hstep : ∀ σ : Equiv.Perm (Fin k),
      dist x (x' ∘ σ) = dist y (y' ∘ ⇑(τ₂ * σ * τ₁⁻¹)) := fun σ ↦ by
    rw [← hτ₁, ← hτ₂, ← dist_pi_comp_perm (y ∘ ⇑τ₁) ((y' ∘ ⇑τ₂) ∘ ⇑σ) τ₁⁻¹]
    have h1 : (y ∘ ⇑τ₁) ∘ ⇑τ₁⁻¹ = y := by funext i; simp
    have h2 : ((y' ∘ ⇑τ₂) ∘ ⇑σ) ∘ ⇑τ₁⁻¹ = y' ∘ ⇑(τ₂ * σ * τ₁⁻¹) := by funext i; simp
    rw [h1, h2]
  refine le_antisymm (Finset.le_inf' _ _ fun σ _ ↦ ?_) (Finset.le_inf' _ _ fun σ _ ↦ ?_)
  · refine (Finset.inf'_le (f := fun μ : Equiv.Perm (Fin k) ↦ dist x (x' ∘ μ))
      (Finset.mem_univ (τ₂⁻¹ * σ * τ₁))).trans_eq ?_
    rw [hstep]
    have hperm : τ₂ * (τ₂⁻¹ * σ * τ₁) * τ₁⁻¹ = σ := by ext i; simp
    rw [hperm]
  · refine (Finset.inf'_le (f := fun μ : Equiv.Perm (Fin k) ↦ dist y (y' ∘ μ))
      (Finset.mem_univ (τ₂ * σ * τ₁⁻¹))).trans_eq ?_
    exact (hstep σ).symm

/-- The bottleneck distance is bounded above by the `ℓ^∞` distance between representatives. -/
theorem symBottleneckDist_ofFn_le_dist {Y : Type*} [PseudoMetricSpace Y] {k : ℕ}
    (y y' : Fin k → Y) :
    symBottleneckDist (Sym.ofFn y) (Sym.ofFn y') ≤ dist y y' := by
  rw [symBottleneckDist_ofFn]
  refine (Finset.inf'_le (f := fun σ : Equiv.Perm (Fin k) ↦ dist y (y' ∘ σ))
    (Finset.mem_univ (1 : Equiv.Perm (Fin k)))).trans_eq ?_
  have h1 : y' ∘ ⇑(1 : Equiv.Perm (Fin k)) = y' := by funext i; simp
  rw [h1]

theorem symBottleneckDist_nonneg {Y : Type*} [PseudoMetricSpace Y] {k : ℕ} (a b : Sym Y k) :
    0 ≤ symBottleneckDist a b := by
  obtain ⟨y, rfl⟩ := Sym.ofFn_surjective a
  obtain ⟨y', rfl⟩ := Sym.ofFn_surjective b
  rw [symBottleneckDist_ofFn]
  exact Finset.le_inf' _ _ fun _ _ ↦ dist_nonneg

@[simp]
theorem symBottleneckDist_self {Y : Type*} [PseudoMetricSpace Y] {k : ℕ} (a : Sym Y k) :
    symBottleneckDist a a = 0 := by
  obtain ⟨y, rfl⟩ := Sym.ofFn_surjective a
  exact le_antisymm ((symBottleneckDist_ofFn_le_dist y y).trans_eq (dist_self y))
    (symBottleneckDist_nonneg _ _)

theorem symBottleneckDist_comm {Y : Type*} [PseudoMetricSpace Y] {k : ℕ} (a b : Sym Y k) :
    symBottleneckDist a b = symBottleneckDist b a := by
  obtain ⟨y, rfl⟩ := Sym.ofFn_surjective a
  obtain ⟨y', rfl⟩ := Sym.ofFn_surjective b
  rw [symBottleneckDist_ofFn, symBottleneckDist_ofFn]
  refine le_antisymm (Finset.le_inf' _ _ fun σ _ ↦ ?_) (Finset.le_inf' _ _ fun σ _ ↦ ?_)
  · refine (Finset.inf'_le (f := fun μ : Equiv.Perm (Fin k) ↦ dist y (y' ∘ μ))
      (Finset.mem_univ σ⁻¹)).trans_eq ?_
    rw [dist_comm, ← dist_pi_comp_perm (y' ∘ ⇑σ⁻¹) y σ]
    have h : (y' ∘ ⇑σ⁻¹) ∘ ⇑σ = y' := by funext i; simp
    rw [h]
  · refine (Finset.inf'_le (f := fun μ : Equiv.Perm (Fin k) ↦ dist y' (y ∘ μ))
      (Finset.mem_univ σ⁻¹)).trans_eq ?_
    rw [dist_comm, ← dist_pi_comp_perm (y ∘ ⇑σ⁻¹) y' σ]
    have h : (y ∘ ⇑σ⁻¹) ∘ ⇑σ = y := by funext i; simp
    rw [h]

theorem symBottleneckDist_triangle {Y : Type*} [PseudoMetricSpace Y] {k : ℕ} (a b c : Sym Y k) :
    symBottleneckDist a c ≤ symBottleneckDist a b + symBottleneckDist b c := by
  obtain ⟨x, rfl⟩ := Sym.ofFn_surjective a
  obtain ⟨y, rfl⟩ := Sym.ofFn_surjective b
  obtain ⟨z, rfl⟩ := Sym.ofFn_surjective c
  rw [symBottleneckDist_ofFn, symBottleneckDist_ofFn, symBottleneckDist_ofFn]
  obtain ⟨σ₁, -, hσ₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun σ : Equiv.Perm (Fin k) ↦ dist x (y ∘ σ))
  obtain ⟨σ₂, -, hσ₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun σ : Equiv.Perm (Fin k) ↦ dist y (z ∘ σ))
  rw [hσ₁, hσ₂]
  refine (Finset.inf'_le (f := fun μ : Equiv.Perm (Fin k) ↦ dist x (z ∘ μ))
    (Finset.mem_univ (σ₂ * σ₁))).trans ?_
  calc
    dist x (z ∘ ⇑(σ₂ * σ₁)) ≤ dist x (y ∘ ⇑σ₁) + dist (y ∘ ⇑σ₁) (z ∘ ⇑(σ₂ * σ₁)) :=
      dist_triangle _ _ _
    _ = dist x (y ∘ ⇑σ₁) + dist y (z ∘ ⇑σ₂) := by
      congr 1
      have h : z ∘ ⇑(σ₂ * σ₁) = (z ∘ ⇑σ₂) ∘ ⇑σ₁ := by funext i; simp
      rw [h, dist_pi_comp_perm]

theorem eq_of_symBottleneckDist_eq_zero {Y : Type*} [MetricSpace Y] {k : ℕ}
    {a b : Sym Y k} (h : symBottleneckDist a b = 0) : a = b := by
  obtain ⟨x, rfl⟩ := Sym.ofFn_surjective a
  obtain ⟨y, rfl⟩ := Sym.ofFn_surjective b
  rw [symBottleneckDist_ofFn] at h
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun σ : Equiv.Perm (Fin k) ↦ dist x (y ∘ σ))
  have hdist : dist x (y ∘ σ) = 0 := hσ.symm.trans h
  have heq : x = y ∘ σ := dist_eq_zero.mp hdist
  rw [heq, Sym.ofFn_comp_perm]

theorem symOfFn_image_ball {Y : Type*} [PseudoMetricSpace Y] {k : ℕ}
    (z : Fin k → Y) (ε : ℝ) :
    Sym.ofFn '' Metric.ball z ε = {t : Sym Y k | symBottleneckDist (Sym.ofFn z) t < ε} := by
  ext t
  simp only [Set.mem_image, Metric.mem_ball, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [dist_comm] at hy
    exact (symBottleneckDist_ofFn_le_dist z y).trans_lt hy
  · intro ht
    obtain ⟨y, rfl⟩ := Sym.ofFn_surjective t
    rw [symBottleneckDist_ofFn, Finset.inf'_lt_iff] at ht
    obtain ⟨σ, -, hσ⟩ := ht
    refine ⟨y ∘ σ, ?_, by rw [Sym.ofFn_comp_perm]⟩
    rwa [dist_comm]

/-- Raw bottleneck metric space on `Sym Y k` before aligning the topology instance. -/
@[expose, instance_reducible]
def symMetricSpaceRaw (Y : Type*) [MetricSpace Y] (k : ℕ) : MetricSpace (Sym Y k) where
  dist := symBottleneckDist
  dist_self := symBottleneckDist_self
  dist_comm := symBottleneckDist_comm
  dist_triangle := symBottleneckDist_triangle
  eq_of_dist_eq_zero := eq_of_symBottleneckDist_eq_zero

theorem symMetricSpaceRaw_top_eq (Y : Type*) [MetricSpace Y] (k : ℕ) :
    (inferInstance : TopologicalSpace (Sym Y k)) =
      (symMetricSpaceRaw Y k).toUniformSpace.toTopologicalSpace := by
  ext s
  rw [@Metric.isOpen_iff (Sym Y k) (symMetricSpaceRaw Y k).toPseudoMetricSpace]
  constructor
  · intro hs a ha
    obtain ⟨z, rfl⟩ := Sym.ofFn_surjective a
    have hpre : IsOpen ((Sym.ofFn : (Fin k → Y) → Sym Y k) ⁻¹' s) :=
      hs.preimage Sym.continuous_ofFn
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre z ha
    refine ⟨ε, hε, fun b hb ↦ ?_⟩
    have hb' : symBottleneckDist (Sym.ofFn z) b < ε := by
      rw [symBottleneckDist_comm]
      exact hb
    have hb_mem : b ∈ Sym.ofFn '' Metric.ball z ε := by
      rw [symOfFn_image_ball]
      exact hb'
    obtain ⟨y, hy, rfl⟩ := hb_mem
    exact hball hy
  · intro hs
    rw [isOpen_iff_forall_mem_open]
    intro a ha
    obtain ⟨ε, hε, hball⟩ := hs a ha
    obtain ⟨z, rfl⟩ := Sym.ofFn_surjective a
    refine ⟨Sym.ofFn '' Metric.ball z ε, ?_, Sym.isOpenMap_ofFn _ Metric.isOpen_ball,
      ⟨z, Metric.mem_ball_self hε, rfl⟩⟩
    intro b hb
    rw [symOfFn_image_ball] at hb
    refine hball ?_
    change symBottleneckDist b (Sym.ofFn z) < ε
    rwa [symBottleneckDist_comm]

/-- Bottleneck metric space structure on `Sym Y k` compatible with the quotient topology
`Sym.instTopologicalSpace`. -/
@[expose, instance_reducible]
def symMetricSpace (Y : Type*) [MetricSpace Y] (k : ℕ) : MetricSpace (Sym Y k) :=
  (symMetricSpaceRaw Y k).replaceTopology (symMetricSpaceRaw_top_eq Y k)

@[simp]
theorem symMetricSpace_dist (Y : Type*) [MetricSpace Y] (k : ℕ) (a b : Sym Y k) :
    @dist (Sym Y k) (symMetricSpace Y k).toDist a b = symBottleneckDist a b := by
  rfl

/-- Metric characterization of `symBottleneckDist` on `Sym Y k` (`k ≥ 1`): the distance between
`Sym.ofFn y` and `Sym.ofFn y'` equals `min_{σ ∈ S_k} max_i dist (y i) (y' (σ i))`. -/
theorem symBottleneckDist_ofFn_eq_inf'_sup {Y : Type*} [PseudoMetricSpace Y] {k : ℕ}
    (hk : 1 ≤ k) (y y' : Fin k → Y) :
    symBottleneckDist (Sym.ofFn y) (Sym.ofFn y') =
      Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin k) ↦
        Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i : Fin k ↦ dist (y i) (y' (σ i)) := by
  rw [symBottleneckDist_ofFn]
  refine congrArg (Finset.univ.inf' Finset.univ_nonempty) (funext fun σ ↦ ?_)
  exact dist_pi_eq_sup'_of_pos hk y (y' ∘ σ)

end DistinctLocus

/-! ### Section 2: Covering Map on the Distinct Locus -/

section Covering

/-- Restriction of `Sym.ofFn` to the locus of injective ordered `k`-tuples, valued in the
distinct-point locus `distinctSymSet Y k`. -/
def symOfFnDistinct (Y : Type*) (k : ℕ) (y : distinctTupleSet Y k) : distinctSymSet Y k :=
  ⟨Sym.ofFn y.1, ofFn_mem_distinctSymSet_iff.mpr (mem_distinctTupleSet_iff.mp y.2)⟩

theorem symOfFnDistinct_def (Y : Type*) (k : ℕ) :
    symOfFnDistinct Y k = fun y ↦
      ⟨Sym.ofFn y.1, ofFn_mem_distinctSymSet_iff.mpr (mem_distinctTupleSet_iff.mp y.2)⟩ := by
  rfl

@[simp]
theorem coe_symOfFnDistinct {Y : Type*} {k : ℕ} (y : distinctTupleSet Y k) :
    (symOfFnDistinct Y k y : Sym Y k) = Sym.ofFn y.1 := by rfl

/-- The restricted projection `symOfFnDistinct Y k` is continuous. -/
@[continuity, fun_prop]
theorem continuous_symOfFnDistinct (Y : Type*) [TopologicalSpace Y] (k : ℕ) :
    Continuous (symOfFnDistinct Y k) :=
  (Sym.continuous_ofFn.comp continuous_subtype_val).subtype_mk _

/-- Over a Hausdorff space `Y`, the restricted projection `symOfFnDistinct Y k` is an open map. -/
theorem isOpenMap_symOfFnDistinct (Y : Type*) [TopologicalSpace Y] [T2Space Y] (k : ℕ) :
    IsOpenMap (symOfFnDistinct Y k) := by
  intro A hA
  have hA_open : IsOpen (Subtype.val '' A) :=
    (isOpen_distinctTupleSet k).isOpenMap_subtype_val A hA
  have himg_open : IsOpen (Sym.ofFn '' (Subtype.val '' A)) :=
    Sym.isOpenMap_ofFn _ hA_open
  have heq : symOfFnDistinct Y k '' A =
      Subtype.val ⁻¹' (Sym.ofFn '' (Subtype.val '' A)) := by
    ext s
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
    constructor
    · rintro ⟨y, hy, hyA, rfl⟩
      exact ⟨y, ⟨y, hy, hyA, rfl⟩, coe_symOfFnDistinct ⟨y, hy⟩⟩
    · rintro ⟨_, ⟨y, hy, hyA, rfl⟩, hy_eq⟩
      exact ⟨y, hy, hyA, Subtype.ext ((coe_symOfFnDistinct ⟨y, hy⟩).trans hy_eq)⟩
  rw [heq]
  exact himg_open.preimage continuous_subtype_val

/-- Any point of `Sym Y k` strictly closer than `ε` (half the minimum pairwise separation of an
injective tuple `z`) to `Sym.ofFn z` lies in `distinctSymSet Y k`. -/
theorem mem_distinctSymSet_of_bottleneckDist_lt {Y : Type*} [PseudoMetricSpace Y] {k : ℕ}
    {z : Fin k → Y} {ε : ℝ} (hsep : ∀ i j : Fin k, i ≠ j → 2 * ε ≤ dist (z i) (z j))
    {s : Sym Y k} (hs : symBottleneckDist (Sym.ofFn z) s < ε) :
    s ∈ distinctSymSet Y k := by
  obtain ⟨y, rfl⟩ := Sym.ofFn_surjective s
  rw [symBottleneckDist_ofFn, Finset.inf'_lt_iff] at hs
  obtain ⟨σ, -, hσ⟩ := hs
  refine ofFn_mem_distinctSymSet_iff.mpr fun i j hij ↦ ?_
  by_contra hne
  have h1 : dist (z (σ.symm i)) (y i) < ε := by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      (dist_le_pi_dist z (y ∘ σ) (σ.symm i)).trans_lt hσ
  have h2 : dist (z (σ.symm j)) (y j) < ε := by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      (dist_le_pi_dist z (y ∘ σ) (σ.symm j)).trans_lt hσ
  have hsep_ij : 2 * ε ≤ dist (z (σ.symm i)) (z (σ.symm j)) :=
    hsep (σ.symm i) (σ.symm j) (fun h ↦ hne (σ.symm.injective h))
  have htri : dist (z (σ.symm i)) (z (σ.symm j)) ≤
      dist (z (σ.symm i)) (y i) + dist (y j) (z (σ.symm j)) := by
    rw [hij]
    exact dist_triangle _ _ _
  rw [dist_comm (y j)] at htri
  linarith

private lemma isCoveringMap_symOfFn_distinct_of_le_one (Y : Type*) [TopologicalSpace Y]
    {k : ℕ} (hk : k ≤ 1) :
    IsCoveringMap (symOfFnDistinct Y k) := by
  have hsub : Subsingleton (Fin k) := Fin.subsingleton_iff_le_one.mpr hk
  have hinj : Function.Injective (Sym.ofFn : (Fin k → Y) → Sym Y k) := by
    intro f g hfg
    obtain ⟨σ, rfl⟩ := Sym.ofFn_eq_ofFn_iff.mp hfg
    rw [Subsingleton.elim σ 1]
    rfl
  have hdt : distinctTupleSet Y k = Set.univ :=
    Set.eq_univ_of_forall fun y ↦ Function.injective_of_subsingleton y
  have hds : distinctSymSet Y k = Set.univ := by
    rw [distinctSymSet_def, hdt, Set.image_univ, Sym.ofFn_surjective.range_eq]
  let e_eq : (Fin k → Y) ≃ Sym Y k := Equiv.ofBijective Sym.ofFn ⟨hinj, Sym.ofFn_surjective⟩
  let e₀ : (Fin k → Y) ≃ₜ Sym Y k :=
    { toEquiv := e_eq
      continuous_toFun := Sym.continuous_ofFn
      continuous_invFun := continuous_def.mpr fun U hU ↦ by
        change IsOpen (⇑e_eq.symm ⁻¹' U)
        rw [← e_eq.image_eq_preimage_symm]
        exact Sym.isOpenMap_ofFn U hU }
  let e : distinctTupleSet Y k ≃ₜ distinctSymSet Y k :=
    ((Homeomorph.setCongr hdt).trans (Homeomorph.Set.univ (Fin k → Y))).trans
      (e₀.trans ((Homeomorph.Set.univ (Sym Y k)).symm.trans (Homeomorph.setCongr hds.symm)))
  have he : (⇑e : distinctTupleSet Y k → distinctSymSet Y k) = symOfFnDistinct Y k := by
    funext y
    apply Subtype.ext
    exact (coe_symOfFnDistinct y).symm
  rw [← he]
  exact e.isCoveringMap

private lemma isCoveringMap_symOfFn_distinct_of_two_le (Y : Type*) [MetricSpace Y]
    {k : ℕ} (hk : 2 ≤ k) :
    IsCoveringMap (symOfFnDistinct Y k) := by
  intro x
  obtain ⟨z, hz_inj, hz_eq⟩ := mem_distinctSymSet_iff.mp x.2
  let offDiag : Finset (Fin k × Fin k) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hOff_ne : offDiag.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [Fin.ext_iff]
  let δ : ℝ := offDiag.inf' hOff_ne fun p ↦ dist (z p.1) (z p.2)
  have hδ_pos : 0 < δ := by
    refine (Finset.lt_inf'_iff hOff_ne).mpr fun p hp ↦ ?_
    exact dist_pos.mpr fun h ↦ (Finset.mem_filter.mp hp).2 (hz_inj h)
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hsep : ∀ i j : Fin k, i ≠ j → 2 * ε ≤ dist (z i) (z j) := by
    intro i j hij
    have hle : δ ≤ dist (z i) (z j) :=
      Finset.inf'_le (fun p : Fin k × Fin k ↦ dist (z p.1) (z p.2))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
    dsimp only [ε]
    linarith
  let V : Set (distinctSymSet Y k) := {s | symBottleneckDist (Sym.ofFn z) s.1 < ε}
  have hV_open : IsOpen V := by
    have hball_open : IsOpen {t : Sym Y k | symBottleneckDist (Sym.ofFn z) t < ε} := by
      rw [← symOfFn_image_ball z ε]
      exact Sym.isOpenMap_ofFn _ Metric.isOpen_ball
    exact hball_open.preimage continuous_subtype_val
  have hxV : x ∈ V := by
    change symBottleneckDist (Sym.ofFn z) x.1 < ε
    rw [← hz_eq, symBottleneckDist_self]
    exact hε_pos
  let U : Equiv.Perm (Fin k) → Set (distinctTupleSet Y k) :=
    fun σ ↦ {y | dist y.1 (z ∘ σ) < ε}
  have hU_open : ∀ σ, IsOpen (U σ) := fun σ ↦
    Metric.isOpen_ball.preimage continuous_subtype_val
  have hdisj : Pairwise (Function.onFun Disjoint U) := by
    intro σ₁ σ₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have h12 : dist (z ∘ σ₁) (z ∘ σ₂) < 2 * ε := by
      calc
        dist (z ∘ σ₁) (z ∘ σ₂) ≤ dist (z ∘ σ₁) y.1 + dist y.1 (z ∘ σ₂) := dist_triangle _ _ _
        _ = dist y.1 (z ∘ σ₁) + dist y.1 (z ∘ σ₂) := by rw [dist_comm]
        _ < ε + ε := add_lt_add hy₁ hy₂
        _ = 2 * ε := by ring
    obtain ⟨i, hi⟩ : ∃ i : Fin k, σ₁ i ≠ σ₂ i := by
      by_contra h
      push Not at h
      exact hne (Equiv.ext h)
    have hle : 2 * ε ≤ dist (z (σ₁ i)) (z (σ₂ i)) := hsep (σ₁ i) (σ₂ i) hi
    have hlt : dist (z (σ₁ i)) (z (σ₂ i)) < 2 * ε :=
      (dist_le_pi_dist (z ∘ σ₁) (z ∘ σ₂) i).trans_lt h12
    linarith
  have hexh : symOfFnDistinct Y k ⁻¹' V ⊆ ⋃ σ, U σ := by
    intro y hy
    change symBottleneckDist (Sym.ofFn z) (symOfFnDistinct Y k y : Sym Y k) < ε at hy
    rw [coe_symOfFnDistinct, symBottleneckDist_ofFn, Finset.inf'_lt_iff] at hy
    obtain ⟨σ, -, hσ⟩ := hy
    refine Set.mem_iUnion.mpr ⟨σ⁻¹, ?_⟩
    change dist y.1 (z ∘ ⇑(σ⁻¹)) < ε
    have heq : dist y.1 (z ∘ ⇑(σ⁻¹)) = dist z (y.1 ∘ ⇑σ) := by
      calc
        dist y.1 (z ∘ ⇑(σ⁻¹)) = dist (y.1 ∘ ⇑σ) ((z ∘ ⇑(σ⁻¹)) ∘ ⇑σ) :=
          (dist_pi_comp_perm y.1 (z ∘ ⇑(σ⁻¹)) σ).symm
        _ = dist (y.1 ∘ ⇑σ) z := by
          have hcomp : (z ∘ ⇑(σ⁻¹)) ∘ ⇑σ = z := by
            funext i
            simp
          rw [hcomp]
        _ = dist z (y.1 ∘ ⇑σ) := dist_comm _ _
    rwa [heq]
  have hinj : ∀ σ, (U σ).InjOn (symOfFnDistinct Y k) := by
    intro σ y₁ hy₁ y₂ hy₂ heq
    have hsym : Sym.ofFn y₁.1 = Sym.ofFn y₂.1 := by
      simpa only [coe_symOfFnDistinct] using congrArg Subtype.val heq
    obtain ⟨τ, hτ⟩ := Sym.ofFn_eq_ofFn_iff.mp hsym
    have hτ_one : τ = 1 := by
      by_contra hne
      obtain ⟨i, hi⟩ : ∃ i : Fin k, τ i ≠ i := by
        by_contra h
        push Not at h
        exact hne (Equiv.ext h)
      have hsep_i : 2 * ε ≤ dist (z (σ (τ i))) (z (σ i)) :=
        hsep (σ (τ i)) (σ i) fun h ↦ hi (σ.injective h)
      have h1 : dist (y₁.1 (τ i)) (z (σ (τ i))) < ε :=
        (dist_le_pi_dist y₁.1 (z ∘ σ) (τ i)).trans_lt hy₁
      have h2 : dist (y₂.1 i) (z (σ i)) < ε :=
        (dist_le_pi_dist y₂.1 (z ∘ σ) i).trans_lt hy₂
      have hy_eq : y₁.1 (τ i) = y₂.1 i := congrFun hτ i
      have htri : dist (z (σ (τ i))) (z (σ i)) ≤
          dist (z (σ (τ i))) (y₁.1 (τ i)) + dist (y₂.1 i) (z (σ i)) := by
        rw [hy_eq]
        exact dist_triangle _ _ _
      rw [dist_comm (z (σ (τ i))) (y₁.1 (τ i))] at htri
      linarith
    apply Subtype.ext
    rw [← hτ, hτ_one]
    rfl
  have hsurj : ∀ σ, (U σ).SurjOn (symOfFnDistinct Y k) V := by
    intro σ s hs
    change symBottleneckDist (Sym.ofFn z) s.1 < ε at hs
    obtain ⟨w, hw⟩ := Sym.ofFn_surjective s.1
    rw [← hw, symBottleneckDist_ofFn, Finset.inf'_lt_iff] at hs
    obtain ⟨τ, -, hτ⟩ := hs
    let μ : Equiv.Perm (Fin k) := τ * σ
    have hw_inj : Function.Injective (w ∘ ⇑μ) := by
      have hsym : Sym.ofFn (w ∘ ⇑μ) ∈ distinctSymSet Y k := by
        rw [Sym.ofFn_comp_perm, hw]
        exact s.2
      exact ofFn_mem_distinctSymSet_iff.mp hsym
    refine ⟨⟨w ∘ ⇑μ, mem_distinctTupleSet_iff.mpr hw_inj⟩, ?_, ?_⟩
    · change dist (w ∘ ⇑μ) (z ∘ ⇑σ) < ε
      have hcomp : z ∘ ⇑σ = (z ∘ ⇑(τ⁻¹)) ∘ ⇑μ := by
        funext i
        simp [μ]
      have heq : dist (w ∘ ⇑μ) (z ∘ ⇑σ) = dist z (w ∘ ⇑τ) := by
        calc
          dist (w ∘ ⇑μ) (z ∘ ⇑σ) = dist (w ∘ ⇑μ) ((z ∘ ⇑(τ⁻¹)) ∘ ⇑μ) := by rw [hcomp]
          _ = dist w (z ∘ ⇑(τ⁻¹)) := dist_pi_comp_perm w (z ∘ ⇑(τ⁻¹)) μ
          _ = dist (w ∘ ⇑τ) ((z ∘ ⇑(τ⁻¹)) ∘ ⇑τ) := (dist_pi_comp_perm w (z ∘ ⇑(τ⁻¹)) τ).symm
          _ = dist (w ∘ ⇑τ) z := by
            have hinv : (z ∘ ⇑(τ⁻¹)) ∘ ⇑τ = z := by
              funext i
              simp
            rw [hinv]
          _ = dist z (w ∘ ⇑τ) := dist_comm _ _
      rwa [heq]
    · apply Subtype.ext
      rw [coe_symOfFnDistinct, Sym.ofFn_comp_perm, hw]
  have hopen_iff : ∀ σ {W}, W ⊆ V →
      (IsOpen W ↔ IsOpen (symOfFnDistinct Y k ⁻¹' W ∩ U σ)) := by
    intro σ W hWV
    constructor
    · intro hW
      exact (hW.preimage (continuous_symOfFnDistinct Y k)).inter (hU_open σ)
    · intro hpre
      have himg : symOfFnDistinct Y k '' (symOfFnDistinct Y k ⁻¹' W ∩ U σ) = W := by
        refine Set.Subset.antisymm (fun s ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ hy.1) (fun s hsW ↦ ?_)
        obtain ⟨y, hyU, hy_eq⟩ := hsurj σ (hWV hsW)
        exact ⟨y, ⟨by simpa [hy_eq] using hsW, hyU⟩, hy_eq⟩
      rw [← himg]
      exact isOpenMap_symOfFnDistinct Y k _ hpre
  let _ : TopologicalSpace (Equiv.Perm (Fin k)) := ⊥
  have _ : DiscreteTopology (Equiv.Perm (Fin k)) := ⟨rfl⟩
  have _ : Nonempty (distinctSymSet Y k → distinctTupleSet Y k) :=
    ⟨fun _ ↦ ⟨z, mem_distinctTupleSet_iff.mpr hz_inj⟩⟩
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Equiv.Perm (Fin k)) ?_
  exact IsEvenlyCovered.of_trivialization
    (t := hV_open.trivializationDiscrete U V hopen_iff hinj hsurj hdisj hexh) hxV

/-- **Lemma `\label{cover}`**: for any metric space `Y` and `k : ℕ`, the restriction
`symOfFnDistinct Y k : distinctTupleSet Y k → distinctSymSet Y k` is a covering map. -/
theorem isCoveringMap_symOfFn_distinct (Y : Type*) [MetricSpace Y] (k : ℕ) :
    IsCoveringMap (symOfFnDistinct Y k) := by
  rcases le_or_gt k 1 with hk | hk
  · exact isCoveringMap_symOfFn_distinct_of_le_one Y hk
  · exact isCoveringMap_symOfFn_distinct_of_two_le Y hk

end Covering

/-! ### Section 3: Path and Homotopy Lifting for Simple Circle Spectra -/

section HomotopyLifting

private lemma isCoveringMap_restrictPreimage_distinctSymSet (Y : Type*) [MetricSpace Y] (k : ℕ) :
    IsCoveringMap
      ((distinctSymSet Y k).restrictPreimage (Sym.ofFn : (Fin k → Y) → Sym Y k)) := by
  let e : (Sym.ofFn : (Fin k → Y) → Sym Y k) ⁻¹' distinctSymSet Y k ≃ₜ
      distinctTupleSet Y k :=
    Homeomorph.setCongr (preimage_distinctSymSet_ofFn Y k)
  have hcomp :
      symOfFnDistinct Y k ∘ ⇑e =
        (distinctSymSet Y k).restrictPreimage (Sym.ofFn : (Fin k → Y) → Sym Y k) := by
    funext y
    apply Subtype.ext
    exact coe_symOfFnDistinct (e y)
  rw [← hcomp]
  exact (isCoveringMap_symOfFn_distinct Y k).comp_homeomorph e

/-- **1D path lifting**: every continuous path `γ : C(unitInterval, Sym Circle k)` taking values
in `distinctSymSet Circle k` lifts to `k` continuous circle-valued functions `f i` whose
coordinates are everywhere pairwise distinct. -/
theorem exists_continuous_path_lift_of_mem_distinctSymSet {k : ℕ}
    (γ : C(unitInterval, Sym Circle k))
    (hγ : ∀ t : unitInterval, γ t ∈ distinctSymSet Circle k) :
    ∃ f : Fin k → C(unitInterval, Circle),
      (∀ t : unitInterval, γ t = Sym.ofFn fun i ↦ f i t) ∧
      (∀ t : unitInterval, Function.Injective fun i ↦ f i t) := by
  obtain ⟨y₀, hy₀_inj, hy₀_eq⟩ := mem_distinctSymSet_iff.mp (hγ 0)
  have hhlp :=
    (isCoveringMap_restrictPreimage_distinctSymSet Circle k).hasHomotopyLiftingProperty Unit
  let H : C(unitInterval × Unit, Sym Circle k) :=
    ⟨fun p ↦ γ p.1, γ.continuous.comp continuous_fst⟩
  obtain ⟨G, hG_lifts, -⟩ :=
    hhlp.exists_lift_of_mem (ContinuousMap.const Unit y₀) H (fun p ↦ hγ p.1)
      (fun _ ↦ hy₀_eq.symm)
  refine ⟨fun i ↦ ⟨fun t ↦ G (t, ()) i,
    (continuous_apply i).comp (G.continuous.comp (continuous_id.prodMk continuous_const))⟩,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · exact (congrFun hG_lifts (t, ())).symm
  · have hmem : Sym.ofFn (G (t, ())) ∈ distinctSymSet Circle k := by
      have heq : Sym.ofFn (G (t, ())) = γ t := congrFun hG_lifts (t, ())
      rw [heq]
      exact hγ t
    exact ofFn_mem_distinctSymSet_iff.mp hmem

/-- **Lemma `\label{sm}`**: every continuous homotopy `F : C(unitInterval × unitInterval,
Sym Circle k)` taking values in `distinctSymSet Circle k` lifts globally to `k` continuous
functions `f : Fin k → C(unitInterval × unitInterval, Circle)` that are everywhere pairwise
distinct. -/
theorem exists_continuous_homotopy_lift_of_mem_distinctSymSet {k : ℕ}
    (F : C(unitInterval × unitInterval, Sym Circle k))
    (hF : ∀ p : unitInterval × unitInterval, F p ∈ distinctSymSet Circle k) :
    ∃ f : Fin k → C(unitInterval × unitInterval, Circle),
      (∀ p : unitInterval × unitInterval, F p = Sym.ofFn fun i ↦ f i p) ∧
      (∀ p : unitInterval × unitInterval, Function.Injective fun i ↦ f i p) := by
  let γ₀ : C(unitInterval, Sym Circle k) :=
    ⟨fun t ↦ F (0, t), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨f₀, hf₀_eq, -⟩ :=
    exists_continuous_path_lift_of_mem_distinctSymSet γ₀ fun t ↦ hF (0, t)
  let g₀ : C(unitInterval, Fin k → Circle) :=
    ⟨fun t i ↦ f₀ i t, continuous_pi fun i ↦ (f₀ i).continuous⟩
  have hhlp :=
    (isCoveringMap_restrictPreimage_distinctSymSet Circle k).hasHomotopyLiftingProperty
      unitInterval
  obtain ⟨G, hG_lifts, -⟩ := hhlp.exists_lift_of_mem g₀ F hF fun t ↦ hf₀_eq t
  refine ⟨fun i ↦ ⟨fun p ↦ G p i, (continuous_apply i).comp G.continuous⟩,
    fun p ↦ ?_, fun p ↦ ?_⟩
  · exact (congrFun hG_lifts p).symm
  · have hmem : Sym.ofFn (G p) ∈ distinctSymSet Circle k := by
      have heq : Sym.ofFn (G p) = F p := congrFun hG_lifts p
      rw [heq]
      exact hF p
    exact ofFn_mem_distinctSymSet_iff.mp hmem

end HomotopyLifting

/-! ### Section 4: Unitary Eigenvalue Map and Root Continuity -/

section UnitarySpectrum

private lemma exists_unitary_diagonal_circle {k : ℕ} (U : Matrix.unitaryGroup (Fin k) ℂ) :
    ∃ W ∈ Matrix.unitaryGroup (Fin k) ℂ, ∃ d : Fin k → Circle,
      U.1 = W * Matrix.diagonal (fun i ↦ (d i : ℂ)) * star W := by
  have hnorm : IsStarNormal U.1 := ⟨U.2.1.trans U.2.2.symm⟩
  obtain ⟨W, hW, d₀, hU_eq⟩ :=
    (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star U.1).mp hnorm
  have hWstar : star W ∈ Matrix.unitaryGroup (Fin k) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_star]
    exact Matrix.mem_unitaryGroup_iff'.mp hW
  have hdiag_eq : Matrix.diagonal d₀ = star W * U.1 * W := by
    rw [hU_eq]
    symm
    calc
      star W * (W * Matrix.diagonal d₀ * star W) * W
        = (star W * W) * Matrix.diagonal d₀ * (star W * W) := by
            simp only [Matrix.mul_assoc]
      _ = 1 * Matrix.diagonal d₀ * 1 := by rw [Matrix.mem_unitaryGroup_iff'.mp hW]
      _ = Matrix.diagonal d₀ := by rw [Matrix.one_mul, Matrix.mul_one]
  have hdiag_mem : Matrix.diagonal d₀ ∈ Matrix.unitaryGroup (Fin k) ℂ :=
    hdiag_eq ▸ Submonoid.mul_mem _ (Submonoid.mul_mem _ hWstar U.2) hW
  have hd_norm : ∀ i : Fin k, ‖d₀ i‖ = 1 := by
    intro i
    have hii : (star (Matrix.diagonal d₀) * Matrix.diagonal d₀) i i =
        (1 : Matrix (Fin k) (Fin k) ℂ) i i :=
      congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hdiag_mem) i) i
    have hmul : star (d₀ i) * d₀ i = 1 := by
      simpa [Matrix.mul_apply, Matrix.diagonal] using hii
    have hsq : ‖d₀ i‖ ^ 2 = 1 := by
      have hnorm_eq : ‖star (d₀ i) * d₀ i‖ = 1 := by rw [hmul, norm_one]
      simpa [norm_mul, norm_star, sq] using hnorm_eq
    nlinarith [norm_nonneg (d₀ i)]
  refine ⟨W, hW, fun i ↦ ⟨d₀ i, mem_sphere_zero_iff_norm.mpr (hd_norm i)⟩, hU_eq⟩

private lemma roots_charpoly_eq_map_of_eq_mul_diagonal_mul_star {k : ℕ}
    {U W : Matrix (Fin k) (Fin k) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin k) ℂ)
    {d : Fin k → ℂ} (hU : U = W * Matrix.diagonal d * star W) :
    U.charpoly.roots = Finset.univ.val.map d := by
  let u : (Matrix (Fin k) (Fin k) ℂ)ˣ :=
    Matrix.nonsingInvUnit W (Matrix.UnitaryGroup.det_isUnit ⟨W, hW⟩)
  have hstar : star W = (↑u⁻¹ : Matrix (Fin k) (Fin k) ℂ) := by
    have hmul : W * star W = 1 := Matrix.mem_unitaryGroup_iff.mp hW
    have hu : (u : Matrix (Fin k) (Fin k) ℂ) = W := rfl
    calc
      star W = (↑u⁻¹ : Matrix (Fin k) (Fin k) ℂ) * (W * star W) := by
        rw [← Matrix.mul_assoc, ← hu, Units.inv_mul, Matrix.one_mul]
      _ = ↑u⁻¹ := by rw [hmul, Matrix.mul_one]
  have hcp : U.charpoly = (Matrix.diagonal d).charpoly := by
    rw [hU, hstar]
    exact Matrix.charpoly_units_conj u (Matrix.diagonal d)
  rw [hcp, Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod]
  have hmap : (Finset.univ.val.map fun i : Fin k ↦ X - C (d i)) =
      (Finset.univ.val.map d).map fun a : ℂ ↦ X - C a := by
    rw [Multiset.map_map]
    rfl
  rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]

/-- Unordered spectrum `unitarySpectrumSym k U ∈ Sym Circle k` of a `k × k` complex unitary
matrix, consisting of its `k` eigenvalues on the unit circle counted with multiplicity. -/
def unitarySpectrumSym (k : ℕ) (U : Matrix.unitaryGroup (Fin k) ℂ) : Sym Circle k :=
  Sym.ofFn (exists_unitary_diagonal_circle U).choose_spec.2.choose

/-- Defining unitary-diagonalization property of `unitarySpectrumSym k U`. -/
theorem unitarySpectrumSym_spec (k : ℕ) (U : Matrix.unitaryGroup (Fin k) ℂ) :
    ∃ W ∈ Matrix.unitaryGroup (Fin k) ℂ, ∃ d : Fin k → Circle,
      U.1 = W * Matrix.diagonal (fun i ↦ (d i : ℂ)) * star W ∧
      unitarySpectrumSym k U = Sym.ofFn d := by
  exact ⟨(exists_unitary_diagonal_circle U).choose,
    (exists_unitary_diagonal_circle U).choose_spec.1,
    (exists_unitary_diagonal_circle U).choose_spec.2.choose,
    (exists_unitary_diagonal_circle U).choose_spec.2.choose_spec, rfl⟩

/-- Combined spectral and characteristic-root specification of `unitarySpectrumSym k U`. -/
theorem unitarySpectrumSym_spec_roots (k : ℕ) (U : Matrix.unitaryGroup (Fin k) ℂ) :
    ∃ W ∈ Matrix.unitaryGroup (Fin k) ℂ, ∃ d : Fin k → Circle,
      U.1 = W * Matrix.diagonal (fun i ↦ (d i : ℂ)) * star W ∧
      unitarySpectrumSym k U = Sym.ofFn d ∧
      U.1.charpoly.roots = Finset.univ.val.map (fun i ↦ (d i : ℂ)) := by
  obtain ⟨W, hW, d, hU, hs⟩ := unitarySpectrumSym_spec k U
  exact ⟨W, hW, d, hU, hs, roots_charpoly_eq_map_of_eq_mul_diagonal_mul_star hW hU⟩

/-- Embedding `unitarySpectrumSym k U` into `Sym ℂ k` recovers the characteristic root multiset
`U.1.charpoly.roots`. -/
theorem coe_map_unitarySpectrumSym (k : ℕ) (U : Matrix.unitaryGroup (Fin k) ℂ) :
    ((Sym.map (fun z : Circle ↦ (z : ℂ)) (unitarySpectrumSym k U) : Sym ℂ k) : Multiset ℂ) =
      U.1.charpoly.roots := by
  obtain ⟨W, hW, d, hU, hs⟩ := unitarySpectrumSym_spec k U
  rw [hs, Sym.map_ofFn, Sym.coe_ofFn,
    roots_charpoly_eq_map_of_eq_mul_diagonal_mul_star hW hU, ← Fin.univ_val_map]
  rfl

/-- Any unitary diagonalization `U.1 = W * diagonal d * star W` with `d : Fin k → Circle`
presents `unitarySpectrumSym k U` as `Sym.ofFn d`. -/
theorem unitarySpectrumSym_eq_of_eq_mul_diagonal_mul_star {k : ℕ}
    {U : Matrix.unitaryGroup (Fin k) ℂ} {W : Matrix (Fin k) (Fin k) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin k) ℂ) {d : Fin k → Circle}
    (hU : U.1 = W * Matrix.diagonal (fun i ↦ (d i : ℂ)) * star W) :
    unitarySpectrumSym k U = Sym.ofFn d := by
  apply Sym.map_injective (show Function.Injective (fun z : Circle ↦ (z : ℂ)) from
    Circle.coe_injective) k
  apply Sym.coe_injective
  rw [coe_map_unitarySpectrumSym, Sym.map_ofFn, Sym.coe_ofFn,
    roots_charpoly_eq_map_of_eq_mul_diagonal_mul_star hW hU, ← Fin.univ_val_map]
  rfl

/-- Continuity of the unitary eigenvalue map `unitarySpectrumSym k : U(k) → Sym Circle k` via
compactness of `Sym Circle k` and continuity of characteristic polynomial coefficients. -/
@[continuity, fun_prop]
theorem continuous_unitarySpectrumSym (k : ℕ) : Continuous (unitarySpectrumSym k) := by
  let coeSym : Sym Circle k → Sym ℂ k := Sym.map (fun z : Circle ↦ (z : ℂ))
  have hcoe_cont : Continuous coeSym := Sym.continuous_map continuous_subtype_val
  have hcoe_inj : Function.Injective coeSym := Sym.map_injective Circle.coe_injective k
  have hcoe_emb : Topology.IsClosedEmbedding coeSym :=
    hcoe_cont.isClosedEmbedding hcoe_inj
  have hcomp : coeSym ∘ unitarySpectrumSym k = fun U : Matrix.unitaryGroup (Fin k) ℂ ↦
      (Sym.coeffHomeomorph ℂ k).symm (fun i : Fin k ↦ U.1.charpoly.coeff i) := by
    funext U
    apply Sym.coe_injective
    change ((Sym.map (fun z : Circle ↦ (z : ℂ)) (unitarySpectrumSym k U) : Sym ℂ k) :
      Multiset ℂ) = _
    rw [coe_map_unitarySpectrumSym, Sym.coeffHomeomorph_symm_apply,
      Sym.coeffEquiv_symm_coeff_of_monic U.1.charpoly_monic
        (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])]
  rw [hcoe_emb.isInducing.continuous_iff, hcomp]
  refine (Sym.coeffHomeomorph ℂ k).symm.continuous.comp ?_
  refine continuous_pi fun i ↦ ?_
  exact (Matrix.continuous_charpoly_coeff i).comp continuous_subtype_val

/-- Bottleneck-distance continuity of the unitary eigenvalue map at every `U ∈ U(k)`. -/
theorem tendsto_bottleneckDist_unitarySpectrumSym (k : ℕ) (U : Matrix.unitaryGroup (Fin k) ℂ) :
    Tendsto
      (fun M ↦ symBottleneckDist (unitarySpectrumSym k M) (unitarySpectrumSym k U))
      (𝓝 U) (𝓝 0) := by
  let _ : MetricSpace (Sym Circle k) := symMetricSpace Circle k
  have hcont : ContinuousAt (unitarySpectrumSym k) U :=
    (continuous_unitarySpectrumSym k).continuousAt
  simpa only [symMetricSpace_dist] using tendsto_iff_dist_tendsto_zero.mp hcont.tendsto

/-- Injectivity bridge: `unitarySpectrumSym k U` lies in the distinct-point locus
`distinctSymSet Circle k` iff `U.1` has no repeated eigenvalues (`U.1.charpoly.roots.Nodup`). -/
theorem unitarySpectrumSym_mem_distinctSymSet_iff (k : ℕ) (U : Matrix.unitaryGroup (Fin k) ℂ) :
    unitarySpectrumSym k U ∈ distinctSymSet Circle k ↔ U.1.charpoly.roots.Nodup := by
  obtain ⟨W, hW, d, hU, hs, hroots⟩ := unitarySpectrumSym_spec_roots k U
  rw [hs, ofFn_mem_distinctSymSet_iff, hroots]
  have hinj_iff : Function.Injective d ↔ Function.Injective (fun i : Fin k ↦ (d i : ℂ)) :=
    ⟨fun h i j hij ↦ h (Circle.coe_injective hij),
      fun h i j hij ↦ h (congrArg Subtype.val hij)⟩
  rw [hinj_iff, Multiset.nodup_map_iff_inj_on (Finset.univ : Finset (Fin k)).nodup]
  exact ⟨fun h i _ j _ hij ↦ h hij,
    fun h i j hij ↦ h i (Finset.mem_univ i) j (Finset.mem_univ j) hij⟩

end UnitarySpectrum

end Papers.arxiv_1212_6809
