module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Operator Covariant
   Transform and Local Principle", arXiv:1201.1749 (v1), https://arxiv.org/abs/1201.1749, DOI:
   https://doi.org/10.1088/1751-8113/45/24/244022. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.HomogeneousDilation
public import PaperLib.Analysis.HomogeneousGroup.Defs
public import PaperLib.Geometry.ScatteringDiagram.NilpotentBCH
public import PaperLib.Geometry.ScatteringDiagram.TruncatedEnveloping
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
public import TauCeti.RingTheory.Nilpotent.Log

/-!
# Graded Nilpotent Lie Algebras, BCH Dilation Automorphisms, and Homogeneous Groups

Formalization of the Lie-algebraic setup of Section 3 (`\label{sec:affine-group-local}`, lines
341–389, `\label{eq:nilpot-decomp}`) of Vladimir V. Kisil, *Operator Covariant Transform and Local
Principle* (`arXiv:1201.1749v1`): a finite-dimensional real Lie algebra `𝔤 = ⨁_{j=1}^k V_j` with
`[V_i, V_j] ⊆ V_{i+j}` and `V_l = {0}` for `l > k` is nilpotent (`LieRing.IsNilpotent`), admits
one-parameter dilation automorphisms `τ_t(v_j) = t^j v_j` lifting via the
Baker–Campbell–Hausdorff multiplication `TauCeti.bchMul` to group automorphisms of
`TauCeti.NilpotentBCHGroup 𝔤`, has smooth group multiplication and inversion (`ContDiff ℝ ⊤`), and
carries a bi-invariant Haar measure equal to Lebesgue measure in graded basis coordinates,
yielding a `SmoothHomogeneousGroup (GradedBCHGroup 𝔤)` structure with homogeneous dimension
`Q = ∑_{j=1}^k j · dim V_j`.

## Main declarations

* `Papers.«arxiv-1201.1749».HomogeneousLocalization.isGradedLieAlgebra_of_gradedLieAlgebra`:
  converts a Mathlib `GradedLieAlgebra ℒ` (`ℒ 0 = ⊥`, `ℒ l = ⊥` for `l > s`) into
  `LieAlgebra.IsGradedLieAlgebra s (fun i ↦ ℒ (i.1 + 1))`.
* `Papers.«arxiv-1201.1749».HomogeneousLocalization.finiteDimensional_truncatedEnveloping`:
  finite dimensionality of the truncated enveloping algebra `TauCeti.TruncatedEnveloping ℝ L N`
  when `FiniteDimensional ℝ L`.
* `Papers.«arxiv-1201.1749».HomogeneousLocalization.contDiff_bchMul_coord`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.contDiff_bchInv_coord`:
  smoothness (`ContDiff ℝ ⊤`) of `TauCeti.bchMul` and inversion in basis coordinates.
* `Papers.«arxiv-1201.1749».HomogeneousLocalization.bchDilationMulEquiv`:
  one-parameter group of BCH group automorphisms `TauCeti.NilpotentBCHGroup L ≃*
  TauCeti.NilpotentBCHGroup L` lifting `LieAlgebra.lieDilation`.
* `Papers.«arxiv-1201.1749».HomogeneousLocalization.GradedBCHGroup`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.smoothHomogeneousGroupOfIsGraded`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.homDim_smoothHomogeneousGroupOfIsGraded`:
  canonical `SmoothHomogeneousGroup` realization of the BCH group of any finite-dimensional
  graded real Lie algebra `L` with homogeneous dimension `∑ i, (i.1 + 1) * finrank ℝ (𝔤 i)`.
* `Papers.«arxiv-1201.1749».HomogeneousLocalization.heisenbergBCHSmoothHomogeneousGroup`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.smoothHomogeneousGroupOfIsLieAbelian`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.abelianBCHSmoothHomogeneousGroup`:
  concrete witnesses on `TauCeti.heisenberg ℝ` (`Q = 4`, length `2`) and `AbelianLie n` (`ℝⁿ`,
  `Q = n`, length `1`).

## Source correspondence

* `localisation-covariant.tex` (`\label{sec:affine-group-local}`):
  graded nilpotent Lie algebra decomposition `\label{eq:nilpot-decomp}` (lines 341–355),
  Example `\label{ex:nilpotent}` (lines 356–374), and one-parameter dilation automorphisms
  `τ_t` transported via Baker–Campbell–Hausdorff (lines 375–389).

## Formalization notes

None in this module (see `Papers/arxiv-1201.1749/HomogeneousSemidirectErrata.lean` for Section 3
errata).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped DirectSum ENNReal NNReal Topology

namespace Papers.arxiv_1201_1749.HomogeneousLocalization

/-! ### 1. Bridge from Mathlib `GradedLieAlgebra` to `LieAlgebra.IsGradedLieAlgebra` -/

section GradedBridge

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- A Mathlib `GradedLieAlgebra ℒ` over `ℕ` concentrated in degrees `1, …, s` (`ℒ 0 = ⊥` and
`ℒ l = ⊥` for `l > s`) satisfies `LieAlgebra.IsGradedLieAlgebra s (fun i ↦ ℒ (i.1 + 1))`. -/
theorem isGradedLieAlgebra_of_gradedLieAlgebra (s : ℕ) (ℒ : ℕ → Submodule ℝ L)
    [GradedLieAlgebra ℒ] (h0 : ℒ 0 = ⊥) (htop : ∀ l > s, ℒ l = ⊥) :
    LieAlgebra.IsGradedLieAlgebra s (fun i : Fin s ↦ ℒ (i.1 + 1)) := by
  let 𝔤 : Fin s → Submodule ℝ L := fun i ↦ ℒ (i.1 + 1)
  have hdecomp : DirectSum.IsInternal ℒ := DirectSum.Decomposition.isInternal ℒ
  rw [LieAlgebra.isGradedLieAlgebra_iff]
  refine ⟨?_, ?_⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hdecomp ⊢
    refine ⟨?_, ?_⟩
    · intro i
      have hind := hdecomp.1 (i.1 + 1)
      rw [Disjoint] at hind ⊢
      intro M hMi hMsup
      refine hind hMi (le_trans hMsup ?_)
      refine iSup₂_le fun j hj ↦ ?_
      have hne : j.1 + 1 ≠ i.1 + 1 := fun heq ↦ hj (Fin.ext (Nat.succ.inj heq))
      exact le_iSup₂_of_le (j.1 + 1) hne le_rfl
    · rw [eq_top_iff, ← hdecomp.2]
      refine iSup_le fun l ↦ ?_
      rcases eq_or_ne l 0 with rfl | hl0
      · rw [h0]; exact bot_le
      · by_cases hls : l ≤ s
        · have hl1 : l - 1 < s := by omega
          have heq : (⟨l - 1, hl1⟩ : Fin s).1 + 1 = l :=
            Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hl0)
          rw [← heq]
          exact le_iSup 𝔤 ⟨l - 1, hl1⟩
        · rw [htop l (Nat.lt_of_not_ge hls)]; exact bot_le
  · intro i j x hx y hy
    have hbr : ⁅x, y⁆ ∈ ℒ ((i.1 + 1) + (j.1 + 1)) := SetLike.GradedBracket.bracket_mem hx hy
    by_cases hlt : i.1 + j.1 + 1 < s
    · rw [dite_eq_left hlt]
      have hid : (i.1 + 1) + (j.1 + 1) = (i.1 + j.1 + 1) + 1 := by omega
      rwa [hid] at hbr
    · rw [dite_eq_right hlt]
      have hgt : (i.1 + 1) + (j.1 + 1) > s := by omega
      rwa [htop _ hgt] at hbr

end GradedBridge

/-! ### 2. Finite dimensionality of `TruncatedEnveloping` and smoothness of `bchMul` -/

section TruncatedEnvelopingSmooth

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private noncomputable def wordSubmodule {d : ℕ} (b : Module.Basis (Fin d) ℝ L) (N : ℕ) :
    ℕ → Submodule ℝ (TauCeti.TruncatedEnveloping ℝ L N)
  | 0 => Submodule.span ℝ {(1 : TauCeti.TruncatedEnveloping ℝ L N)}
  | k + 1 =>
      wordSubmodule b N k ⊔
        ⨆ i : Fin d, (wordSubmodule b N k).map
          (LinearMap.mulLeft ℝ (TauCeti.truncatedEnvelopingLieHom ℝ L N (b i)))

private lemma wordSubmodule_fg {d : ℕ} (b : Module.Basis (Fin d) ℝ L) (N k : ℕ) :
    (wordSubmodule b N k).FG := by
  induction k with
  | zero => exact Submodule.fg_span_singleton _
  | succ k ih =>
      exact ih.sup (Submodule.fg_iSup (fun i : Fin d ↦ (wordSubmodule b N k).map
        (LinearMap.mulLeft ℝ (TauCeti.truncatedEnvelopingLieHom ℝ L N (b i))))
        fun i ↦ Submodule.FG.map _ ih)

private lemma wordSubmodule_mono {d : ℕ} (b : Module.Basis (Fin d) ℝ L) (N : ℕ) :
    Monotone (wordSubmodule b N) :=
  monotone_nat_of_le_succ fun _ ↦ le_sup_left

private lemma mul_mem_wordSubmodule_add {d : ℕ} (b : Module.Basis (Fin d) ℝ L) (N : ℕ) :
    ∀ (a c : ℕ) {x y : TauCeti.TruncatedEnveloping ℝ L N},
      x ∈ wordSubmodule b N a → y ∈ wordSubmodule b N c → x * y ∈ wordSubmodule b N (a + c)
  | 0, c, x, y, hx, hy => by
      change x ∈ Submodule.span ℝ {(1 : TauCeti.TruncatedEnveloping ℝ L N)} at hx
      rw [Submodule.mem_span_singleton] at hx
      obtain ⟨r, rfl⟩ := hx
      rw [Algebra.smul_mul_assoc, one_mul, zero_add]
      exact (wordSubmodule b N c).smul_mem r hy
  | a + 1, c, x, y, hx, hy => by
      change x ∈ wordSubmodule b N a ⊔
        ⨆ i : Fin d, (wordSubmodule b N a).map
          (LinearMap.mulLeft ℝ (TauCeti.truncatedEnvelopingLieHom ℝ L N (b i))) at hx
      rw [Submodule.mem_sup] at hx
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
      rw [add_mul]
      refine (wordSubmodule b N (a + 1 + c)).add_mem ?_ ?_
      · exact wordSubmodule_mono b N (by omega) (mul_mem_wordSubmodule_add b N a c hx₁ hy)
      · refine Submodule.iSup_induction
          (fun i : Fin d ↦ (wordSubmodule b N a).map
            (LinearMap.mulLeft ℝ (TauCeti.truncatedEnvelopingLieHom ℝ L N (b i))))
          (motive := fun z ↦ z * y ∈ wordSubmodule b N (a + 1 + c))
          hx₂ (fun i z hz ↦ ?_) (by simp) (fun u v hu hv ↦ by
            rw [add_mul]; exact (wordSubmodule b N (a + 1 + c)).add_mem hu hv)
        rw [Submodule.mem_map] at hz
        obtain ⟨u, hu, rfl⟩ := hz
        simp only [LinearMap.mulLeft_apply, mul_assoc]
        have huy : u * y ∈ wordSubmodule b N (a + c) := mul_mem_wordSubmodule_add b N a c hu hy
        have hstep : TauCeti.truncatedEnvelopingLieHom ℝ L N (b i) * (u * y) ∈
            wordSubmodule b N (a + c + 1) :=
          Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i
            (Submodule.mem_map.mpr ⟨u * y, huy, rfl⟩))
        have hidx : a + c + 1 = a + 1 + c := by omega
        rwa [hidx] at hstep

private lemma wordSubmodule_le_augPow_sup_wordSubmodule_zero {d : ℕ}
    (b : Module.Basis (Fin d) ℝ L) (N : ℕ) :
    ∀ k : ℕ, wordSubmodule b N k ≤
      ((TauCeti.truncatedAugIdeal ℝ L N) ^ k).restrictScalars ℝ ⊔ wordSubmodule b N (k - 1)
  | 0 => le_sup_right
  | 1 => by
      change wordSubmodule b N 0 ⊔
        ⨆ i : Fin d, (wordSubmodule b N 0).map
          (LinearMap.mulLeft ℝ (TauCeti.truncatedEnvelopingLieHom ℝ L N (b i))) ≤
        ((TauCeti.truncatedAugIdeal ℝ L N) ^ 1).restrictScalars ℝ ⊔ wordSubmodule b N 0
      refine sup_le le_sup_right (iSup_le fun i ↦ Submodule.map_le_iff_le_comap.mpr ?_)
      rw [wordSubmodule, Submodule.span_singleton_le_iff_mem, Submodule.mem_comap,
        LinearMap.mulLeft_apply, mul_one]
      refine Submodule.mem_sup_left ?_
      change TauCeti.truncatedEnvelopingLieHom ℝ L N (b i) ∈ (TauCeti.truncatedAugIdeal ℝ L N) ^ 1
      rw [Submodule.pow_one]
      exact TauCeti.truncatedEnvelopingLieHom_mem_truncatedAugIdeal ℝ L N (b i)
  | k + 2 => by
      change wordSubmodule b N (k + 1) ⊔
        ⨆ i : Fin d, (wordSubmodule b N (k + 1)).map
          (LinearMap.mulLeft ℝ (TauCeti.truncatedEnvelopingLieHom ℝ L N (b i))) ≤
        ((TauCeti.truncatedAugIdeal ℝ L N) ^ (k + 2)).restrictScalars ℝ ⊔ wordSubmodule b N (k + 1)
      refine sup_le le_sup_right (iSup_le fun i ↦ Submodule.map_le_iff_le_comap.mpr ?_)
      refine le_trans (wordSubmodule_le_augPow_sup_wordSubmodule_zero b N (k + 1)) (sup_le ?_ ?_)
      · intro z hz
        rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
        refine Submodule.mem_sup_left ?_
        have hpow_eq : (TauCeti.truncatedAugIdeal ℝ L N) ^ (k + 2) =
            (TauCeti.truncatedAugIdeal ℝ L N) * (TauCeti.truncatedAugIdeal ℝ L N) ^ (k + 1) :=
          Ideal.IsTwoSided.pow_succ (I := TauCeti.truncatedAugIdeal ℝ L N) (k + 1)
        change TauCeti.truncatedEnvelopingLieHom ℝ L N (b i) * z ∈
          ((TauCeti.truncatedAugIdeal ℝ L N) ^ (k + 2) :
            Ideal (TauCeti.TruncatedEnveloping ℝ L N))
        rw [hpow_eq]
        exact Submodule.mul_mem_mul
          (TauCeti.truncatedEnvelopingLieHom_mem_truncatedAugIdeal ℝ L N (b i)) hz
      · intro z hz
        rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
        refine Submodule.mem_sup_right ?_
        exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i
          (Submodule.mem_map.mpr ⟨z, hz, rfl⟩))

private lemma wordSubmodule_le_wordSubmodule_self {d : ℕ} (b : Module.Basis (Fin d) ℝ L)
    (N : ℕ) : ∀ k : ℕ, wordSubmodule b N k ≤ wordSubmodule b N N
  | 0 => wordSubmodule_mono b N (Nat.zero_le N)
  | k + 1 => by
      by_cases hk : k + 1 ≤ N
      · exact wordSubmodule_mono b N hk
      · have hstep := wordSubmodule_le_augPow_sup_wordSubmodule_zero b N (k + 1)
        have hpow : (TauCeti.truncatedAugIdeal ℝ L N) ^ (k + 1) = ⊥ :=
          eq_bot_iff.mpr (le_trans (Ideal.pow_le_pow_right (by omega))
            (le_of_eq (TauCeti.truncatedAugIdeal_pow_eq_bot ℝ L N)))
        rw [hpow, Submodule.restrictScalars_bot, bot_sup_eq] at hstep
        exact le_trans hstep (wordSubmodule_le_wordSubmodule_self b N k)

/-- The truncated enveloping algebra `TauCeti.TruncatedEnveloping ℝ L N` of any finite-dimensional
real Lie algebra `L` is finite-dimensional over `ℝ` (`N ≥ 1`). -/
theorem finiteDimensional_truncatedEnveloping [FiniteDimensional ℝ L] (N : ℕ) [NeZero N] :
    FiniteDimensional ℝ (TauCeti.TruncatedEnveloping ℝ L N) := by
  let d := Module.finrank ℝ L
  let b : Module.Basis (Fin d) ℝ L := Module.finBasis ℝ L
  have h1N : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have htop : (⊤ : Submodule ℝ (TauCeti.TruncatedEnveloping ℝ L N)) ≤ wordSubmodule b N N := by
    intro x hx_top
    clear hx_top
    obtain ⟨u, rfl⟩ := TauCeti.truncatedEnvelopingMk_surjective ℝ L N x
    induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
    | ι y =>
        rw [← TauCeti.truncatedEnvelopingLieHom_apply, ← b.sum_repr y, map_sum]
        refine (wordSubmodule b N N).sum_mem fun i _ ↦ ?_
        rw [map_smul]
        refine (wordSubmodule b N N).smul_mem _ (wordSubmodule_mono b N h1N ?_)
        refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i ?_)
        refine Submodule.mem_map.mpr ⟨1, Submodule.mem_span_singleton_self 1, ?_⟩
        simp
    | algebraMap r =>
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
        exact wordSubmodule_mono b N (Nat.zero_le N)
          ((wordSubmodule b N 0).smul_mem r (Submodule.mem_span_singleton_self 1))
    | add u v hu hv =>
        rw [map_add]; exact (wordSubmodule b N N).add_mem hu hv
    | mul u v hu hv =>
        rw [map_mul]
        exact wordSubmodule_le_wordSubmodule_self b N (N + N)
          (mul_mem_wordSubmodule_add b N N N hu hv)
  have : Module.Finite ℝ (wordSubmodule b N N) :=
    Module.Finite.iff_fg.mpr (wordSubmodule_fg b N N)
  have hcomap_fg : ((⊤ : Submodule ℝ (TauCeti.TruncatedEnveloping ℝ L N)).comap
      (wordSubmodule b N N).subtype).FG :=
    IsNoetherian.noetherian _
  have htop_eq : ((⊤ : Submodule ℝ (TauCeti.TruncatedEnveloping ℝ L N)).comap
      (wordSubmodule b N N).subtype).map (wordSubmodule b N N).subtype = ⊤ := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right htop]
  exact Module.finite_def.mpr (htop_eq ▸ hcomap_fg.map _)

private noncomputable def basisMulCoord {A : Type*} [Ring A] [Algebra ℝ A] {m : ℕ}
    (bE : Module.Basis (Fin m) ℝ A) (u v : Fin m → ℝ) : Fin m → ℝ :=
  bE.equivFun (bE.equivFun.symm u * bE.equivFun.symm v)

private lemma contDiff_basisMulCoord {A : Type*} [Ring A] [Algebra ℝ A] {m : ℕ}
    (bE : Module.Basis (Fin m) ℝ A) :
    ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ basisMulCoord bE q.1 q.2) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  have heq : (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ basisMulCoord bE q.1 q.2 i) =
      fun q ↦ ∑ a : Fin m, ∑ c : Fin m, (q.1 a * q.2 c) * bE.equivFun (bE a * bE c) i := by
    ext q
    have hmul : bE.equivFun.symm q.1 * bE.equivFun.symm q.2 =
        ∑ a : Fin m, ∑ c : Fin m, (q.1 a * q.2 c) • (bE a * bE c) := by
      simp only [Module.Basis.equivFun_symm_apply, Finset.sum_mul, Finset.mul_sum,
        smul_mul_assoc, mul_smul_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [smul_smul, mul_comm (q.2 a) (q.1 c)]
    change bE.equivFun (bE.equivFun.symm q.1 * bE.equivFun.symm q.2) i = _
    rw [hmul, map_sum]
    have eval_sum : ∀ (s : Finset (Fin m)) (g : Fin m → (Fin m → ℝ)),
        (∑ r ∈ s, g r) i = ∑ r ∈ s, g r i := fun s g ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha _ => simp [Finset.sum_insert ha]
    rw [eval_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [map_sum]
    rw [eval_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp
  rw [heq]
  refine ContDiff.sum fun a _ ↦ ContDiff.sum fun c _ ↦ ?_
  have ha : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ q.1 a) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) a).contDiff.comp contDiff_fst
  have hc : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ q.2 c) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) c).contDiff.comp contDiff_snd
  exact (ha.mul hc).mul contDiff_const

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- In any basis coordinates `b : Module.Basis (Fin d) ℝ L` of a finite-dimensional nilpotent real
Lie algebra, the Baker–Campbell–Hausdorff multiplication `TauCeti.bchMul` is `C^∞` smooth. -/
theorem contDiff_bchMul_coord [Module ℚ L] [LieRing.IsNilpotent L] [FiniteDimensional ℝ L]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ L) :
    ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        b.equivFun (TauCeti.bchMul (b.equivFun.symm p.1) (b.equivFun.symm p.2))) := by
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff ℝ L L).mp inferInstance
  let N := k + 1
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le k)
  have hL : LieModule.lowerCentralSeries ℝ L L (N - 1) = ⊥ := hk
  have : FiniteDimensional ℝ (TauCeti.TruncatedEnveloping ℝ L N) :=
    finiteDimensional_truncatedEnveloping N
  let m := Module.finrank ℝ (TauCeti.TruncatedEnveloping ℝ L N)
  let bE : Module.Basis (Fin m) ℝ (TauCeti.TruncatedEnveloping ℝ L N) :=
    Module.finBasis ℝ (TauCeti.TruncatedEnveloping ℝ L N)
  have hmulE_cont := contDiff_basisMulCoord bE
  have hid_cont : ContDiff ℝ (⊤ : WithTop ℕ∞) (id : (Fin m → ℝ) → (Fin m → ℝ)) := contDiff_id
  have hpowE_cont : ∀ n : ℕ, ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun u : Fin m → ℝ ↦ bE.equivFun ((bE.equivFun.symm u) ^ n)) := by
    intro n
    induction n with
    | zero =>
        simpa using (contDiff_const : ContDiff ℝ (⊤ : WithTop ℕ∞)
          (fun _ : Fin m → ℝ ↦ bE.equivFun 1))
    | succ n ih =>
        have heq : (fun u : Fin m → ℝ ↦ bE.equivFun ((bE.equivFun.symm u) ^ (n + 1))) =
            fun u ↦ basisMulCoord bE u (bE.equivFun ((bE.equivFun.symm u) ^ n)) := by
          ext u; simp [basisMulCoord, pow_succ']
        rw [heq]
        exact ContDiff.comp (g := fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ basisMulCoord bE q.1 q.2)
          (f := fun u : Fin m → ℝ ↦ (u, bE.equivFun ((bE.equivFun.symm u) ^ n)))
          hmulE_cont (hid_cont.prodMk ih)
  let _ : LieRing (TauCeti.TruncatedEnveloping ℝ L N) := LieRing.ofAssociativeRing
  let lieMap : L →ₗ[ℝ] TauCeti.TruncatedEnveloping ℝ L N :=
    (TauCeti.truncatedEnvelopingLieHom ℝ L N).toLinearMap
  let ιLin : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    bE.equivFun.toLinearMap ∘ₗ lieMap ∘ₗ b.equivFun.symm.toLinearMap
  have hι_inj : Function.Injective ιLin := by
    intro u₁ u₂ h
    have h' : bE.equivFun (TauCeti.truncatedEnvelopingLieHom ℝ L N (b.equivFun.symm u₁)) =
        bE.equivFun (TauCeti.truncatedEnvelopingLieHom ℝ L N (b.equivFun.symm u₂)) := h
    exact b.equivFun.symm.injective
      ((TauCeti.truncatedEnvelopingLieHom_injective ℝ L hN1 hL) (bE.equivFun.injective h'))
  obtain ⟨projLin, hproj_left⟩ :=
    LinearMap.exists_leftInverse_of_injective ιLin (LinearMap.ker_eq_bot.mpr hι_inj)
  have hι_cont : ContDiff ℝ (⊤ : WithTop ℕ∞) ιLin :=
    (LinearMap.toContinuousLinearMap ιLin).contDiff
  have hproj_cont : ContDiff ℝ (⊤ : WithTop ℕ∞) projLin :=
    (LinearMap.toContinuousLinearMap projLin).contDiff
  let expCoord : (Fin d → ℝ) → (Fin m → ℝ) := fun x ↦
    ∑ j ∈ Finset.range N,
      ((j.factorial : ℚ)⁻¹ : ℝ) • bE.equivFun ((bE.equivFun.symm (ιLin x)) ^ j)
  have hexp_cont : ContDiff ℝ (⊤ : WithTop ℕ∞) expCoord :=
    ContDiff.sum fun j _ ↦ ((hpowE_cont j).comp hι_cont).const_smul _
  let diffCoord : (Fin d → ℝ) × (Fin d → ℝ) → (Fin m → ℝ) := fun p ↦
    basisMulCoord bE (expCoord p.1) (expCoord p.2) - bE.equivFun 1
  have hdiff_cont : ContDiff ℝ (⊤ : WithTop ℕ∞) diffCoord :=
    (hmulE_cont.comp ((hexp_cont.comp contDiff_fst).prodMk
      (hexp_cont.comp contDiff_snd))).sub contDiff_const
  let logCoord : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) := fun p ↦
    projLin (∑ j ∈ Finset.range N,
      (((-1 : ℚ) ^ (j + 1) / (j : ℚ) : ℚ) : ℝ) •
        bE.equivFun ((bE.equivFun.symm (diffCoord p)) ^ j))
  have hlog_cont : ContDiff ℝ (⊤ : WithTop ℕ∞) logCoord :=
    hproj_cont.comp (ContDiff.sum fun j _ ↦ ((hpowE_cont j).comp hdiff_cont).const_smul _)
  suffices hformula : (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      b.equivFun (TauCeti.bchMul (b.equivFun.symm p.1) (b.equivFun.symm p.2))) = logCoord by
    rw [hformula]; exact hlog_cont
  ext p i
  have hι_eval : ∀ x : Fin d → ℝ,
      bE.equivFun.symm (ιLin x) = TauCeti.truncatedEnvelopingLieHom ℝ L N (b.equivFun.symm x) := by
    intro x
    change bE.equivFun.symm (bE.equivFun (TauCeti.truncatedEnvelopingLieHom ℝ L N
      (b.equivFun.symm x))) = _
    rw [bE.equivFun.symm_apply_apply]
  have hrsmul : ∀ (q : ℚ) (u : TauCeti.TruncatedEnveloping ℝ L N),
      ((q : ℝ) • u) = (q • u) := fun q u ↦ by
    change ((q : ℝ) • u) = algebraMap ℚ (TauCeti.TruncatedEnveloping ℝ L N) q * u
    rw [IsScalarTower.algebraMap_apply ℚ ℝ (TauCeti.TruncatedEnveloping ℝ L N),
      Algebra.smul_def]
    congr 1
  have hexp_eval : ∀ x : Fin d → ℝ,
      bE.equivFun.symm (expCoord x) =
        IsNilpotent.exp (TauCeti.truncatedEnvelopingLieHom ℝ L N (b.equivFun.symm x)) := by
    intro x
    rw [IsNilpotent.exp_eq_sum (TauCeti.pow_truncatedEnvelopingLieHom_eq_zero ℝ L N _)]
    simp only [expCoord, map_sum, map_smul, hι_eval, LinearEquiv.symm_apply_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa [Nat.cast_id] using hrsmul ((j.factorial : ℚ)⁻¹) _
  have hdiff_eval : bE.equivFun.symm (diffCoord p) =
      IsNilpotent.exp (TauCeti.truncatedEnvelopingLieHom ℝ L N (b.equivFun.symm p.1)) *
        IsNilpotent.exp (TauCeti.truncatedEnvelopingLieHom ℝ L N (b.equivFun.symm p.2)) - 1 := by
    simp only [diffCoord, basisMulCoord, map_sub, LinearEquiv.symm_apply_apply, hexp_eval]
  have hlog_eq :
      TauCeti.truncatedEnvelopingLieHom ℝ L N
        (TauCeti.bchMul (b.equivFun.symm p.1) (b.equivFun.symm p.2)) =
      IsNilpotent.log
        (IsNilpotent.exp (TauCeti.truncatedEnvelopingLieHom ℝ L N (b.equivFun.symm p.1)) *
          IsNilpotent.exp (TauCeti.truncatedEnvelopingLieHom ℝ L N (b.equivFun.symm p.2))) := by
    have h := TauCeti.truncatedEnvelopingLieHom_bchMul ℝ N
      (b.equivFun.symm p.1) (b.equivFun.symm p.2)
    have hmod : Module.compHom L (algebraMap ℚ ℝ) = (inferInstance : Module ℚ L) :=
      Subsingleton.elim (α := Module ℚ L) _ _
    dsimp only at h
    rw [hmod] at h
    exact h
  have hlog_sum :
      bE.equivFun (TauCeti.truncatedEnvelopingLieHom ℝ L N
        (TauCeti.bchMul (b.equivFun.symm p.1) (b.equivFun.symm p.2))) =
      ∑ j ∈ Finset.range N,
        (((-1 : ℚ) ^ (j + 1) / (j : ℚ) : ℚ) : ℝ) •
          bE.equivFun ((bE.equivFun.symm (diffCoord p)) ^ j) := by
    rw [hlog_eq]
    have hlog_exp : IsNilpotent.log
        (IsNilpotent.exp (TauCeti.truncatedEnvelopingLieHom ℝ L N (b.equivFun.symm p.1)) *
          IsNilpotent.exp (TauCeti.truncatedEnvelopingLieHom ℝ L N (b.equivFun.symm p.2))) =
        ∑ j ∈ Finset.range N,
          ((-1 : ℚ) ^ (j + 1) / (j : ℚ) : ℚ) • (bE.equivFun.symm (diffCoord p)) ^ j := by
      rw [hdiff_eval]
      exact IsNilpotent.log_eq_sum
        (TauCeti.pow_exp_mul_exp_sub_one_truncatedEnvelopingLieHom ℝ L N _ _)
    rw [hlog_exp, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hrsmul ((-1 : ℚ) ^ (j + 1) / (j : ℚ)) _, map_smul]
  have hι_bch : ιLin (b.equivFun (TauCeti.bchMul (b.equivFun.symm p.1) (b.equivFun.symm p.2))) =
      bE.equivFun (TauCeti.truncatedEnvelopingLieHom ℝ L N
        (TauCeti.bchMul (b.equivFun.symm p.1) (b.equivFun.symm p.2))) := by
    change bE.equivFun (lieMap (b.equivFun.symm (b.equivFun
      (TauCeti.bchMul (b.equivFun.symm p.1) (b.equivFun.symm p.2))))) = _
    rw [b.equivFun.symm_apply_apply]
    rfl
  have hproj_val := LinearMap.congr_fun hproj_left
    (b.equivFun (TauCeti.bchMul (b.equivFun.symm p.1) (b.equivFun.symm p.2)))
  change projLin (ιLin (b.equivFun (TauCeti.bchMul (b.equivFun.symm p.1)
    (b.equivFun.symm p.2)))) =
    b.equivFun (TauCeti.bchMul (b.equivFun.symm p.1) (b.equivFun.symm p.2)) at hproj_val
  rw [← hproj_val, hι_bch, hlog_sum]

/-- In any basis coordinates `b : Module.Basis (Fin d) ℝ L`, group inversion `g ↦ g⁻¹` on
`TauCeti.NilpotentBCHGroup L` is `C^∞` smooth. -/
theorem contDiff_bchInv_coord [Module ℚ L] [LieRing.IsNilpotent L] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ L) :
    ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun x : Fin d → ℝ ↦
        b.equivFun ((TauCeti.NilpotentBCHGroup.exp (b.equivFun.symm x))⁻¹).log) := by
  have heq : (fun x : Fin d → ℝ ↦
      b.equivFun ((TauCeti.NilpotentBCHGroup.exp (b.equivFun.symm x))⁻¹).log) = fun x ↦ -x := by
    ext x
    rw [TauCeti.NilpotentBCHGroup.log_inv, TauCeti.NilpotentBCHGroup.log_exp, map_neg,
      b.equivFun.apply_symm_apply]
  rw [heq]
  exact contDiff_neg

end TruncatedEnvelopingSmooth

/-! ### 3. Graded basis, triangular shear Haar bi-invariance, and BCH dilations -/

section GradedBasis

private def appendDegrees {d₁ d₂ s : ℕ} (deg₁ : Fin d₁ → Fin s) (deg₂ : Fin d₂ → Fin s) :
    Fin (d₁ + d₂) → Fin s :=
  Fin.addCases deg₁ deg₂

private lemma monotone_appendDegrees {d₁ d₂ s : ℕ} {deg₁ : Fin d₁ → Fin s}
    {deg₂ : Fin d₂ → Fin s} (h₁ : Monotone deg₁) (h₂ : Monotone deg₂)
    (hcross : ∀ (i : Fin d₁) (j : Fin d₂), deg₁ i ≤ deg₂ j) :
    Monotone (appendDegrees deg₁ deg₂) := by
  intro a b hab
  dsimp only [appendDegrees]
  cases a using Fin.addCases with
  | left i =>
      cases b using Fin.addCases with
      | left j =>
          rw [Fin.addCases_left, Fin.addCases_left]
          have hij : i ≤ j := Fin.le_def.mpr (Fin.le_def.mp hab)
          exact h₁ hij
      | right j =>
          rw [Fin.addCases_left, Fin.addCases_right]
          exact hcross i j
  | right i =>
      cases b using Fin.addCases with
      | left j =>
          exfalso
          have hi : d₁ ≤ (Fin.natAdd d₁ i).1 := by simp
          have hj : (Fin.castAdd d₂ j).1 < d₁ := j.isLt
          have hab' : (Fin.natAdd d₁ i).1 ≤ (Fin.castAdd d₂ j).1 := Fin.le_def.mp hab
          omega
      | right j =>
          rw [Fin.addCases_right, Fin.addCases_right]
          have hi : (Fin.natAdd d₁ i).1 = d₁ + i.1 := by simp
          have hj : (Fin.natAdd d₁ j).1 = d₁ + j.1 := by simp
          have hab' : (Fin.natAdd d₁ i).1 ≤ (Fin.natAdd d₁ j).1 := Fin.le_def.mp hab
          exact h₂ (Fin.le_def.mpr (by omega))

/-- Existence of a degree-ordered basis adapted to an internal direct sum grading `𝔤`. -/
lemma exists_graded_basis {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    ∀ (s : ℕ) (𝔤 : Fin s → Submodule ℝ V),
      DirectSum.IsInternal 𝔤 →
      ∃ (d : ℕ) (b : Module.Basis (Fin d) ℝ V) (deg : Fin d → Fin s),
        Monotone deg ∧ ∀ i : Fin d, b i ∈ 𝔤 (deg i)
  | 0, 𝔤, h𝔤 => by
      have hsub : Subsingleton V := by
        refine ⟨fun x y ↦ ?_⟩
        rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h𝔤
        have htop : (⊤ : Submodule ℝ V) = ⊥ := by rw [← h𝔤.2]; exact iSup_of_empty 𝔤
        have hx : x ∈ (⊥ : Submodule ℝ V) := htop ▸ Submodule.mem_top
        have hy : y ∈ (⊥ : Submodule ℝ V) := htop ▸ Submodule.mem_top
        rw [Submodule.mem_bot] at hx hy
        rw [hx, hy]
      exact ⟨0, Module.Basis.empty V, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i⟩
  | s + 1, 𝔤, h𝔤 => by
      rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h𝔤
      let tailSub : Submodule ℝ V := ⨆ j : Fin s, 𝔤 j.succ
      let tailPieces : Fin s → Submodule ℝ tailSub := fun j ↦
        (𝔤 j.succ).comap tailSub.subtype
      have htail_int : DirectSum.IsInternal tailPieces := by
        rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
        refine ⟨?_, ?_⟩
        · intro j
          have hind := h𝔤.1 j.succ
          rw [Disjoint] at hind ⊢
          intro M hMj hMsup
          have hmap : M.map tailSub.subtype ≤ ⊥ := by
            refine hind (Submodule.map_le_iff_le_comap.mpr hMj) ?_
            refine le_trans (Submodule.map_mono hMsup) ?_
            rw [Submodule.map_iSup]
            refine iSup_le fun k ↦ ?_
            rw [Submodule.map_iSup]
            refine iSup_le fun hk ↦ ?_
            have hne : k.succ ≠ j.succ := fun heq ↦ hk (Fin.succ_inj.mp heq)
            exact le_iSup₂_of_le k.succ hne (Submodule.map_comap_le tailSub.subtype (𝔤 k.succ))
          intro x hx
          have hx' : tailSub.subtype x ∈ (⊥ : Submodule ℝ V) :=
            hmap (Submodule.mem_map_of_mem hx)
          rw [Submodule.mem_bot] at hx'
          have hx0 : x = 0 := Subtype.ext hx'
          rw [hx0]
          exact Submodule.zero_mem _
        · rw [eq_top_iff]
          intro ⟨x, hx⟩ _
          have hx' : x ∈ ⨆ j : Fin s, 𝔤 j.succ := hx
          exact (Submodule.iSup_induction (fun j : Fin s ↦ 𝔤 j.succ)
            (motive := fun y ↦ ∃ hy : y ∈ tailSub, (⟨y, hy⟩ : tailSub) ∈ ⨆ j : Fin s, tailPieces j)
            hx'
            (fun j y hy ↦ ⟨Submodule.mem_iSup_of_mem j hy, Submodule.mem_iSup_of_mem j hy⟩)
            ⟨tailSub.zero_mem, Submodule.zero_mem _⟩
            (fun u v ⟨hu_mem, hu⟩ ⟨hv_mem, hv⟩ ↦
              ⟨tailSub.add_mem hu_mem hv_mem, (⨆ j : Fin s, tailPieces j).add_mem hu hv⟩)).2
      obtain ⟨d₂, b₂, deg₂, hmono₂, hmem₂⟩ := exists_graded_basis s tailPieces htail_int
      have hcompl : IsCompl (𝔤 0) tailSub := by
        rw [isCompl_iff]
        refine ⟨?_, ?_⟩
        · rw [disjoint_iff]
          have hind0 := h𝔤.1 0
          rw [disjoint_iff] at hind0
          refine le_antisymm ?_ bot_le
          refine le_trans (inf_le_inf_left (𝔤 0) ?_) (le_of_eq hind0)
          refine iSup_le fun j ↦ ?_
          exact le_iSup₂_of_le j.succ (Fin.succ_ne_zero j) le_rfl
        · rw [codisjoint_iff, eq_top_iff, ← h𝔤.2]
          refine iSup_le fun k ↦ ?_
          refine Fin.cases le_sup_left (fun j ↦ ?_) k
          exact le_trans (le_iSup (fun m : Fin s ↦ 𝔤 m.succ) j) le_sup_right
      let d₁ := Module.finrank ℝ (𝔤 0)
      let b₁ : Module.Basis (Fin d₁) ℝ (𝔤 0) := Module.finBasis ℝ (𝔤 0)
      let eProd : (𝔤 0 × tailSub) ≃ₗ[ℝ] V := Submodule.prodEquivOfIsCompl (𝔤 0) tailSub hcompl
      let bProd : Module.Basis (Fin d₁ ⊕ Fin d₂) ℝ (𝔤 0 × tailSub) := b₁.prod b₂
      let bSum : Module.Basis (Fin (d₁ + d₂)) ℝ V :=
        (bProd.reindex finSumFinEquiv).map eProd
      let degSum : Fin (d₁ + d₂) → Fin (s + 1) :=
        appendDegrees (fun _ : Fin d₁ ↦ (0 : Fin (s + 1))) (fun i : Fin d₂ ↦ (deg₂ i).succ)
      refine ⟨d₁ + d₂, bSum, degSum, ?_, ?_⟩
      · refine monotone_appendDegrees monotone_const
          (fun a b hab ↦ Fin.succ_le_succ_iff.mpr (hmono₂ hab)) (fun _ _ ↦ Fin.zero_le _)
      · intro i
        have hi : i = finSumFinEquiv (finSumFinEquiv.symm i) :=
          (finSumFinEquiv.apply_symm_apply i).symm
        rcases hsum : finSumFinEquiv.symm i with i₁ | i₂
        · have hi' : i = Fin.castAdd d₂ i₁ := by rw [hi, hsum]; rfl
          subst hi'
          have hb : bSum (Fin.castAdd d₂ i₁) = (b₁ i₁ : V) := by
            simp only [bSum, bProd, eProd, Submodule.prodEquivOfIsCompl, Module.Basis.map_apply,
              Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_castAdd,
              Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
            change ((𝔤 0).subtype.coprod tailSub.subtype) (b₁ i₁, 0) = ↑(b₁ i₁)
            simp
          simp only [degSum, appendDegrees, Fin.addCases_left, hb]
          exact (b₁ i₁).2
        · have hi' : i = Fin.natAdd d₁ i₂ := by rw [hi, hsum]; rfl
          subst hi'
          have hb : bSum (Fin.natAdd d₁ i₂) = (b₂ i₂ : V) := by
            simp only [bSum, bProd, eProd, Submodule.prodEquivOfIsCompl, Module.Basis.map_apply,
              Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_natAdd,
              Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]
            change ((𝔤 0).subtype.coprod tailSub.subtype) (0, b₂ i₂) = ↑(b₂ i₂)
            simp
          simp only [degSum, appendDegrees, Fin.addCases_right, hb]
          exact hmem₂ i₂

end GradedBasis

section GradedBasisAndHaar

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private def tailIdeal {s : ℕ} (𝔤 : Fin s → Submodule ℝ L)
    (h𝔤 : LieAlgebra.IsGradedLieAlgebra s 𝔤) (m : ℕ) : LieIdeal ℝ L where
  toSubmodule := Submodule.span ℝ {x : L | ∃ i : Fin s, m ≤ i.1 + 1 ∧ x ∈ 𝔤 i}
  lie_mem {x y} hy := by
    have hx : x ∈ (⊤ : Submodule ℝ L) := Submodule.mem_top
    rw [← h𝔤.isInternal.submodule_iSup_eq_top] at hx
    refine Submodule.iSup_induction 𝔤
      (motive := fun u ↦ ⁅u, y⁆ ∈ Submodule.span ℝ {z : L | ∃ i : Fin s, m ≤ i.1 + 1 ∧ z ∈ 𝔤 i})
      hx (fun j u hu ↦ ?_) (by simp) (fun u₁ u₂ h₁ h₂ ↦ by
        rw [add_lie]; exact Submodule.add_mem _ h₁ h₂)
    refine Submodule.span_induction (fun v hv ↦ ?_) (by simp)
      (fun v₁ v₂ _ _ h₁ h₂ ↦ by rw [lie_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun r v _ hv ↦ by rw [lie_smul]; exact Submodule.smul_mem _ r hv) hy
    obtain ⟨i, hmi, hvi⟩ := hv
    by_cases hlt : j.1 + i.1 + 1 < s
    · have hval : (⟨j.1 + i.1 + 1, hlt⟩ : Fin s).1 = j.1 + i.1 + 1 := rfl
      refine Submodule.subset_span ⟨⟨j.1 + i.1 + 1, hlt⟩, ?_, ?_⟩
      · rw [hval]; omega
      · exact h𝔤.lie_mem_of_lt hu hvi hlt
    · rw [h𝔤.lie_eq_zero_of_ge hu hvi (not_lt.mp hlt)]
      exact Submodule.zero_mem _

private lemma mem_tailIdeal_of_mem {s : ℕ} {𝔤 : Fin s → Submodule ℝ L}
    (h𝔤 : LieAlgebra.IsGradedLieAlgebra s 𝔤) {m : ℕ} {i : Fin s} (hmi : m ≤ i.1 + 1)
    {x : L} (hx : x ∈ 𝔤 i) : x ∈ tailIdeal 𝔤 h𝔤 m :=
  Submodule.subset_span ⟨i, hmi, hx⟩

private lemma lie_mem_tailIdeal_succ {s : ℕ} {𝔤 : Fin s → Submodule ℝ L}
    (h𝔤 : LieAlgebra.IsGradedLieAlgebra s 𝔤) {m : ℕ} {z y : L}
    (hz : z ∈ tailIdeal 𝔤 h𝔤 m) : ⁅z, y⁆ ∈ tailIdeal 𝔤 h𝔤 (m + 1) := by
  have hy : y ∈ (⊤ : Submodule ℝ L) := Submodule.mem_top
  rw [← h𝔤.isInternal.submodule_iSup_eq_top] at hy
  refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
    (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [add_lie]; exact (tailIdeal 𝔤 h𝔤 (m + 1)).add_mem h₁ h₂)
    (fun r u _ hu ↦ by rw [smul_lie]; exact (tailIdeal 𝔤 h𝔤 (m + 1)).smul_mem r hu) hz
  obtain ⟨i, hmi, hui⟩ := hu
  refine Submodule.iSup_induction 𝔤 (motive := fun v ↦ ⁅u, v⁆ ∈ tailIdeal 𝔤 h𝔤 (m + 1))
    hy (fun j v hv ↦ ?_) (by simp) (fun v₁ v₂ h₁ h₂ ↦ by
      rw [lie_add]; exact (tailIdeal 𝔤 h𝔤 (m + 1)).add_mem h₁ h₂)
  by_cases hlt : i.1 + j.1 + 1 < s
  · have hval : (⟨i.1 + j.1 + 1, hlt⟩ : Fin s).1 = i.1 + j.1 + 1 := rfl
    refine mem_tailIdeal_of_mem h𝔤 ?_ (h𝔤.lie_mem_of_lt hui hv hlt)
    rw [hval]; omega
  · rw [h𝔤.lie_eq_zero_of_ge hui hv (not_lt.mp hlt)]
    exact (tailIdeal 𝔤 h𝔤 (m + 1)).zero_mem

private def tailQuotLieHom (I : LieIdeal ℝ L) : L →ₗ⁅ℝ⁆ L ⧸ I where
  toLinearMap := (LieSubmodule.Quotient.mk' I).toLinearMap
  map_lie' := fun {x y} ↦ LieSubmodule.Quotient.mk_bracket I x y

private lemma isNilpotent_quotient_lieIdeal [LieRing.IsNilpotent L] (I : LieIdeal ℝ L) :
    LieRing.IsNilpotent (L ⧸ I) := by
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff ℤ L L).mp inferInstance
  have hlift : ∀ (m : ℕ) (w : L ⧸ I),
      w ∈ LieModule.lowerCentralSeries ℤ (L ⧸ I) (L ⧸ I) m →
      ∃ y ∈ LieModule.lowerCentralSeries ℤ L L m, tailQuotLieHom I y = w := by
    intro m
    induction m with
    | zero =>
        intro w _
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I.toSubmodule w
        exact ⟨y, Submodule.mem_top, rfl⟩
    | succ m ih =>
        intro w hw
        rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
          LieSubmodule.lieIdeal_oper_eq_linear_span'] at hw
        refine Submodule.span_induction (fun z hz ↦ ?_) ⟨0, Submodule.zero_mem _, map_zero _⟩
          (fun u v _ _ hu hv ↦ ?_) (fun r u _ hu ↦ ?_) hw
        · obtain ⟨u, _, v, hv, rfl⟩ := hz
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I.toSubmodule u
          obtain ⟨y, hy, rfl⟩ := ih v hv
          refine ⟨⁅x, y⁆, ?_, (tailQuotLieHom I).map_lie x y⟩
          rw [LieModule.lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie (Submodule.mem_top : x ∈ (⊤ : LieIdeal ℤ L)) hy
        · obtain ⟨y₁, hy₁, rfl⟩ := hu
          obtain ⟨y₂, hy₂, rfl⟩ := hv
          exact ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, map_add _ _ _⟩
        · obtain ⟨y₁, hy₁, rfl⟩ := hu
          exact ⟨r • y₁, Submodule.smul_mem _ r hy₁,
            map_zsmul (tailQuotLieHom I).toLinearMap.toAddMonoidHom r y₁⟩
  refine ⟨k, eq_bot_iff.mpr fun w hw ↦ ?_⟩
  rw [LieSubmodule.mem_bot]
  obtain ⟨y, hy, rfl⟩ := hlift k w hw
  have hy0 : y = 0 := by
    rw [← LieSubmodule.mem_bot (R := ℤ) (L := L), ← hk]
    exact hy
  rw [hy0, map_zero]

private lemma mk_bchMul_add_of_mem_tailIdeal [Module ℚ L] [LieRing.IsNilpotent L]
    {s : ℕ} {𝔤 : Fin s → Submodule ℝ L} (h𝔤 : LieAlgebra.IsGradedLieAlgebra s 𝔤)
    (m : ℕ) (a x₀ z : L) (hz : z ∈ tailIdeal 𝔤 h𝔤 m) :
    tailQuotLieHom (tailIdeal 𝔤 h𝔤 (m + 1)) (TauCeti.bchMul a (x₀ + z)) =
      tailQuotLieHom (tailIdeal 𝔤 h𝔤 (m + 1)) (TauCeti.bchMul a x₀) +
        tailQuotLieHom (tailIdeal 𝔤 h𝔤 (m + 1)) z ∧
    tailQuotLieHom (tailIdeal 𝔤 h𝔤 (m + 1)) (TauCeti.bchMul (x₀ + z) a) =
      tailQuotLieHom (tailIdeal 𝔤 h𝔤 (m + 1)) z +
        tailQuotLieHom (tailIdeal 𝔤 h𝔤 (m + 1)) (TauCeti.bchMul x₀ a) := by
  let I := tailIdeal 𝔤 h𝔤 (m + 1)
  let mkI : L →ₗ⁅ℝ⁆ L ⧸ I := tailQuotLieHom I
  have hsurj : Function.Surjective mkI := Submodule.Quotient.mk_surjective I.toSubmodule
  have : LieRing.IsNilpotent (L ⧸ I) := isNilpotent_quotient_lieIdeal I
  have hcentral : ∀ w : L ⧸ I, ⁅mkI z, w⁆ = 0 := by
    intro w
    obtain ⟨y, rfl⟩ := hsurj w
    change LieSubmodule.Quotient.mk (N := I) ⁅z, y⁆ = 0
    rw [LieSubmodule.Quotient.mk_eq_zero']
    exact lie_mem_tailIdeal_succ h𝔤 hz
  have hxz : TauCeti.bchMul (mkI x₀) (mkI z) = mkI x₀ + mkI z :=
    TauCeti.bchMul_of_commute (by
      have h0 : ⁅mkI z, mkI x₀⁆ = 0 := hcentral (mkI x₀)
      rw [← lie_skew, neg_eq_zero] at h0; exact h0)
  have hzx : TauCeti.bchMul (mkI z) (mkI x₀) = mkI z + mkI x₀ :=
    TauCeti.bchMul_of_commute (hcentral (mkI x₀))
  have hmap : ∀ u v : L, mkI (TauCeti.bchMul u v) = TauCeti.bchMul (mkI u) (mkI v) :=
    fun u v ↦ TauCeti.map_bchMul mkI u v
  refine ⟨?_, ?_⟩
  · rw [hmap, map_add, ← hxz, ← TauCeti.bchMul_assoc, ← hmap a x₀]
    exact TauCeti.bchMul_of_commute (by
      have h0 : ⁅mkI z, mkI (TauCeti.bchMul a x₀)⁆ = 0 :=
        hcentral (mkI (TauCeti.bchMul a x₀))
      rw [← lie_skew, neg_eq_zero] at h0; exact h0)
  · rw [hmap, map_add, add_comm (mkI x₀) (mkI z), ← hzx, TauCeti.bchMul_assoc, ← hmap x₀ a]
    exact TauCeti.bchMul_of_commute (hcentral (mkI (TauCeti.bchMul x₀ a)))

private lemma volume_measurePreserving_lowerTriangular :
    ∀ (d : ℕ) (shift : (k : Fin d) → (Fin k → ℝ) → ℝ)
      (_hmeas : ∀ k : Fin d, Measurable (shift k)),
      MeasurePreserving
        (fun x : Fin d → ℝ ↦ fun k : Fin d ↦
          shift k (fun j : Fin k ↦ x (Fin.castLT j (by omega))) + x k)
        volume volume
  | 0, _, _ => by
      convert MeasurePreserving.id volume
  | n + 1, shift, hmeas => by
      let T_init : (Fin n → ℝ) → (Fin n → ℝ) := fun y j ↦
        shift j.castSucc (fun l : Fin j ↦ y (Fin.castLT l (by omega))) + y j
      have hT_init : MeasurePreserving T_init volume volume :=
        volume_measurePreserving_lowerTriangular n
          (fun j ↦ shift j.castSucc) (fun j ↦ hmeas j.castSucc)
      let eLast : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
      have heLast_mp : MeasurePreserving eLast volume (volume.prod volume) :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
      let F : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) := fun q ↦
        (shift (Fin.last n) q.2 + q.1, T_init q.2)
      have hF_meas : Measurable F :=
        (((hmeas (Fin.last n)).comp measurable_snd).add measurable_fst).prodMk
          (hT_init.measurable.comp measurable_snd)
      have hF_mp : MeasurePreserving F (volume.prod volume) (volume.prod volume) := by
        refine ⟨hF_meas, ?_⟩
        symm
        refine Measure.prod_eq fun s t hs ht ↦ ?_
        rw [Measure.map_apply hF_meas (hs.prod ht),
          Measure.prod_apply_symm ((hs.prod ht).preimage hF_meas)]
        have hslice : ∀ y : Fin n → ℝ,
            volume ((fun r : ℝ ↦ (r, y)) ⁻¹' (F ⁻¹' (s ×ˢ t))) =
              (T_init ⁻¹' t).indicator (fun _ ↦ volume s) y := by
          intro y
          by_cases hy : y ∈ T_init ⁻¹' t
          · rw [Set.indicator_of_mem hy]
            have hset : (fun r : ℝ ↦ (r, y)) ⁻¹' (F ⁻¹' (s ×ˢ t)) =
                (fun r : ℝ ↦ shift (Fin.last n) y + r) ⁻¹' s := by
              ext r
              simp only [Set.mem_preimage, Set.mem_prod, F] at hy ⊢
              exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hy⟩⟩
            rw [hset]
            exact (measurePreserving_add_left (volume : Measure ℝ)
              (shift (Fin.last n) y)).measure_preimage hs.nullMeasurableSet
          · rw [Set.indicator_of_notMem hy]
            have hset : (fun r : ℝ ↦ (r, y)) ⁻¹' (F ⁻¹' (s ×ˢ t)) = ∅ := by
              ext r
              simp only [Set.mem_preimage, Set.mem_prod, F, Set.mem_empty_iff_false,
                iff_false, not_and] at hy ⊢
              exact fun _ hmem ↦ hy hmem
            rw [hset, measure_empty]
        rw [lintegral_congr hslice]
        rw [lintegral_indicator_const (ht.preimage hT_init.measurable) (volume s),
          hT_init.measure_preimage ht.nullMeasurableSet]
      have hconj : (fun x : Fin (n + 1) → ℝ ↦ fun k : Fin (n + 1) ↦
          shift k (fun j : Fin k ↦ x (Fin.castLT j (by omega))) + x k) =
          eLast.symm ∘ F ∘ eLast := by
        ext x k
        obtain ⟨r, y, rfl⟩ : ∃ r y, x = eLast.symm (r, y) :=
          ⟨(eLast x).1, (eLast x).2, (eLast.symm_apply_apply x).symm⟩
        have heLast_id : eLast (eLast.symm (r, y)) = (r, y) := eLast.apply_symm_apply (r, y)
        simp only [Function.comp_apply, F, eLast,
          MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply] at heLast_id ⊢
        rw [heLast_id]
        refine Fin.lastCases ?_ ?_ k
        · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
          congr 1; congr 1
          ext j
          have hj : (j.castLT (by omega) : Fin (n + 1)) = (Fin.last n).succAbove j :=
            Fin.ext (by simp [Fin.succAbove_last])
          rw [hj, Fin.insertNth_apply_succAbove]
        · intro j
          have hj : j.castSucc = (Fin.last n).succAbove j := congrFun Fin.succAbove_last.symm j
          rw [hj, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, ← hj]
          dsimp only [T_init]
          congr 1; congr 1
          ext l
          have hl : (l.castLT (by omega) : Fin (n + 1)) =
              (Fin.last n).succAbove (l.castLT (by omega)) :=
            Fin.ext (by simp [Fin.succAbove_last])
          rw [hl, Fin.insertNth_apply_succAbove]
      rw [hconj]
      exact (heLast_mp.symm.comp hF_mp).comp heLast_mp

/-- In graded basis coordinates `b : Module.Basis (Fin d) ℝ L`, both left and right
Baker–Campbell–Hausdorff translations preserve Lebesgue `volume` on `Fin d → ℝ`. -/
theorem volume_measurePreserving_bchMul_coord [Module ℚ L] [LieRing.IsNilpotent L]
    [FiniteDimensional ℝ L] {s : ℕ} {𝔤 : Fin s → Submodule ℝ L}
    (h𝔤 : LieAlgebra.IsGradedLieAlgebra s 𝔤) {d : ℕ} (b : Module.Basis (Fin d) ℝ L)
    (deg : Fin d → Fin s) (hmono : Monotone deg) (hmem : ∀ i : Fin d, b i ∈ 𝔤 (deg i))
    (a : L) :
    MeasurePreserving
      (fun x : Fin d → ℝ ↦ b.equivFun (TauCeti.bchMul a (b.equivFun.symm x))) volume volume ∧
    MeasurePreserving
      (fun x : Fin d → ℝ ↦ b.equivFun (TauCeti.bchMul (b.equivFun.symm x) a)) volume volume := by
  let xLtCoord : (k : Fin d) → (Fin k → ℝ) → (Fin d → ℝ) := fun k prefix_x r ↦
    if hlt : deg r < deg k then
      prefix_x ⟨r.1, lt_of_not_ge fun hge ↦ not_lt_of_ge (hmono hge) hlt⟩
    else 0
  let shiftL : (k : Fin d) → (Fin k → ℝ) → ℝ := fun k prefix_x ↦
    b.equivFun (TauCeti.bchMul a (b.equivFun.symm (xLtCoord k prefix_x))) k
  let shiftR : (k : Fin d) → (Fin k → ℝ) → ℝ := fun k prefix_x ↦
    b.equivFun (TauCeti.bchMul (b.equivFun.symm (xLtCoord k prefix_x)) a) k
  have hcont_xLtCoord : ∀ k : Fin d, Continuous (xLtCoord k) := by
    intro k
    refine continuous_pi fun r ↦ ?_
    by_cases hlt : deg r < deg k
    · have heq : (fun prefix_x : Fin k → ℝ ↦ xLtCoord k prefix_x r) =
          fun prefix_x ↦ prefix_x ⟨r.1, lt_of_not_ge fun hge ↦ not_lt_of_ge (hmono hge) hlt⟩ :=
        funext fun _ ↦ dite_eq_left hlt
      rw [heq]; exact continuous_apply _
    · have heq : (fun prefix_x : Fin k → ℝ ↦ xLtCoord k prefix_x r) = fun _ ↦ 0 :=
        funext fun _ ↦ dite_eq_right hlt
      rw [heq]; exact continuous_const
  have hmulCoord_cont := (contDiff_bchMul_coord b).continuous
  have hmeasL : ∀ k : Fin d, Measurable (shiftL k) := by
    intro k
    have heq : shiftL k = (fun v : Fin d → ℝ ↦ v k) ∘
        (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
          b.equivFun (TauCeti.bchMul (b.equivFun.symm p.1) (b.equivFun.symm p.2))) ∘
        (fun prefix_x : Fin k → ℝ ↦ (b.equivFun a, xLtCoord k prefix_x)) :=
      funext fun prefix_x ↦ by simp [shiftL]
    rw [heq]
    exact ((continuous_apply k).comp
      (hmulCoord_cont.comp (continuous_const.prodMk (hcont_xLtCoord k)))).measurable
  have hmeasR : ∀ k : Fin d, Measurable (shiftR k) := by
    intro k
    have heq : shiftR k = (fun v : Fin d → ℝ ↦ v k) ∘
        (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
          b.equivFun (TauCeti.bchMul (b.equivFun.symm p.1) (b.equivFun.symm p.2))) ∘
        (fun prefix_x : Fin k → ℝ ↦ (xLtCoord k prefix_x, b.equivFun a)) :=
      funext fun prefix_x ↦ by simp [shiftR]
    rw [heq]
    exact ((continuous_apply k).comp
      (hmulCoord_cont.comp ((hcont_xLtCoord k).prodMk continuous_const))).measurable
  have hcoord_zero_tail : ∀ (k : Fin d) {w : L},
      w ∈ tailIdeal 𝔤 h𝔤 ((deg k).1 + 2) → b.repr w k = 0 := by
    intro k w hw
    refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
      (fun u₁ u₂ _ _ h₁ h₂ ↦ by simp [h₁, h₂])
      (fun r u _ hu ↦ by simp [hu]) hw
    obtain ⟨i, hmi, hu⟩ := hu
    have hne_deg : deg k ≠ i := fun heq ↦ by rw [heq] at hmi; omega
    have hdisj : Disjoint (𝔤 (deg k)) (⨆ (j : Fin s) (_ : j ≠ deg k), 𝔤 j) :=
      h𝔤.isInternal.submodule_iSupIndep (deg k)
    let uEq : L := ∑ r ∈ Finset.univ.filter (fun r ↦ deg r = deg k), (b.repr u r) • b r
    let uNe : L := ∑ r ∈ Finset.univ.filter (fun r ↦ deg r ≠ deg k), (b.repr u r) • b r
    have hu_split : u = uEq + uNe := by
      conv_lhs => rw [← b.sum_repr u]
      symm
      exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun r ↦ deg r = deg k) _
    have huEq_mem : uEq ∈ 𝔤 (deg k) := by
      refine Submodule.sum_mem _ fun r hr ↦ ?_
      have hdeg_r : deg r = deg k := (Finset.mem_filter.mp hr).2
      rw [← hdeg_r]
      exact (𝔤 (deg r)).smul_mem _ (hmem r)
    have huNe_mem : uNe ∈ ⨆ (j : Fin s) (_ : j ≠ deg k), 𝔤 j := by
      refine Submodule.sum_mem _ fun r hr ↦ ?_
      have hdeg_r : deg r ≠ deg k := (Finset.mem_filter.mp hr).2
      exact Submodule.mem_iSup_of_mem (deg r)
        (Submodule.mem_iSup_of_mem hdeg_r ((𝔤 (deg r)).smul_mem _ (hmem r)))
    have hu_mem_sup : u ∈ ⨆ (j : Fin s) (_ : j ≠ deg k), 𝔤 j :=
      Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hne_deg.symm hu)
    have huEq_zero : uEq = 0 := by
      rw [← Submodule.mem_bot (R := ℝ), ← disjoint_iff.mp hdisj]
      refine ⟨huEq_mem, ?_⟩
      rw [eq_sub_of_add_eq hu_split.symm]
      exact Submodule.sub_mem _ hu_mem_sup huNe_mem
    have eval_sum : ∀ (s : Finset (Fin d)) (g : Fin d → (Fin d →₀ ℝ)),
        (∑ r ∈ s, g r) k = ∑ r ∈ s, g r k := fun s g ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha _ => simp [Finset.sum_insert ha]
    have hcoord := congr_arg (fun z : L ↦ b.repr z k) huEq_zero
    simp only [uEq, map_sum, map_smul, Module.Basis.repr_self, map_zero] at hcoord
    rw [eval_sum, Finsupp.coe_zero, Pi.zero_apply] at hcoord
    simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero] at hcoord
    simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and,
      ↓reduceIte] at hcoord
    exact hcoord
  have hformula : ∀ (x : Fin d → ℝ) (k : Fin d),
      b.equivFun (TauCeti.bchMul a (b.equivFun.symm x)) k =
        shiftL k (fun j : Fin k ↦ x (Fin.castLT j (by omega))) + x k ∧
      b.equivFun (TauCeti.bchMul (b.equivFun.symm x) a) k =
        shiftR k (fun j : Fin k ↦ x (Fin.castLT j (by omega))) + x k := by
    intro x k
    let y : L := b.equivFun.symm x
    let yLt : L := b.equivFun.symm (xLtCoord k (fun j : Fin k ↦ x (Fin.castLT j (by omega))))
    let yEq : L := ∑ r : Fin d, if deg r = deg k then x r • b r else 0
    let yGt : L := ∑ r : Fin d, if deg k < deg r then x r • b r else 0
    have hyLt_sum : yLt = ∑ r : Fin d,
        if hlt : deg r < deg k then x r • b r else 0 := by
      simp only [yLt, xLtCoord, Module.Basis.equivFun_symm_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hlt : deg r < deg k
      · simp [dite_eq_left hlt]
      · simp [dite_eq_right hlt]
    have hy_split : y = yLt + yEq + yGt := by
      have hy_repr : y = ∑ r : Fin d, x r • b r := by
        simp [y, Module.Basis.equivFun_symm_apply]
      rw [hy_repr, hyLt_sum]
      simp only [yEq, yGt, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rcases lt_trichotomy (deg r) (deg k) with h1 | h2 | h3
      · rw [dite_eq_left h1, ite_eq_right (ne_of_lt h1), ite_eq_right (not_lt_of_gt h1),
          add_zero, add_zero]
      · rw [dite_eq_right (not_lt_of_ge (le_of_eq h2.symm)), ite_eq_left h2,
          ite_eq_right (not_lt_of_ge (le_of_eq h2)), zero_add, add_zero]
      · rw [dite_eq_right (not_lt_of_gt h3), ite_eq_right (ne_of_gt h3), ite_eq_left h3,
          zero_add, zero_add]
    have hyEq_mem : yEq ∈ tailIdeal 𝔤 h𝔤 ((deg k).1 + 1) := by
      refine (tailIdeal 𝔤 h𝔤 ((deg k).1 + 1)).sum_mem fun r _ ↦ ?_
      split_ifs with h2
      · have h2' : (deg r).1 = (deg k).1 := congrArg Fin.val h2
        refine mem_tailIdeal_of_mem h𝔤 (i := deg r) (by omega) ?_
        exact (𝔤 (deg r)).smul_mem _ (hmem r)
      · exact (tailIdeal 𝔤 h𝔤 ((deg k).1 + 1)).zero_mem
    have hyGt_mem : yGt ∈ tailIdeal 𝔤 h𝔤 ((deg k).1 + 2) := by
      refine (tailIdeal 𝔤 h𝔤 ((deg k).1 + 2)).sum_mem fun r _ ↦ ?_
      split_ifs with h3
      · have hlt_nat : (deg k).1 < (deg r).1 := Fin.lt_def.mp h3
        refine mem_tailIdeal_of_mem h𝔤 (i := deg r) (by omega) ?_
        exact (𝔤 (deg r)).smul_mem _ (hmem r)
      · exact (tailIdeal 𝔤 h𝔤 ((deg k).1 + 2)).zero_mem
    let I := tailIdeal 𝔤 h𝔤 ((deg k).1 + 2)
    let mkI : L →ₗ⁅ℝ⁆ L ⧸ I := tailQuotLieHom I
    have : LieRing.IsNilpotent (L ⧸ I) := isNilpotent_quotient_lieIdeal I
    have hgt_zero : mkI yGt = 0 := by
      change LieSubmodule.Quotient.mk yGt = 0
      rw [LieSubmodule.Quotient.mk_eq_zero']; exact hyGt_mem
    have hmap : ∀ u v : L, mkI (TauCeti.bchMul u v) = TauCeti.bchMul (mkI u) (mkI v) :=
      fun u v ↦ TauCeti.map_bchMul mkI u v
    obtain ⟨hstepL, hstepR⟩ :=
      mk_bchMul_add_of_mem_tailIdeal h𝔤 ((deg k).1 + 1) a yLt yEq hyEq_mem
    have hdiffL : TauCeti.bchMul a y - (TauCeti.bchMul a yLt + yEq) ∈ I := by
      rw [← LieSubmodule.Quotient.mk_eq_zero']
      change mkI (TauCeti.bchMul a y - (TauCeti.bchMul a yLt + yEq)) = 0
      rw [map_sub, map_add, hy_split, hmap, map_add, hgt_zero, add_zero, ← hmap, hstepL, sub_self]
    have hdiffR : TauCeti.bchMul y a - (yEq + TauCeti.bchMul yLt a) ∈ I := by
      rw [← LieSubmodule.Quotient.mk_eq_zero']
      change mkI (TauCeti.bchMul y a - (yEq + TauCeti.bchMul yLt a)) = 0
      rw [map_sub, map_add, hy_split, hmap, map_add, hgt_zero, add_zero, ← hmap, hstepR, sub_self]
    have hyEq_coord : b.repr yEq k = x k := by
      have eval_sum' : ∀ (s : Finset (Fin d)) (g : Fin d → (Fin d →₀ ℝ)),
          (∑ r ∈ s, g r) k = ∑ r ∈ s, g r k := fun s g ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha _ => simp [Finset.sum_insert ha]
      simp only [yEq, map_sum]
      rw [eval_sum', Finset.sum_eq_single k]
      · simp
      · intro r _ hrk; split_ifs <;> simp [hrk]
      · intro hk_not; exact absurd (Finset.mem_univ k) hk_not
    refine ⟨?_, ?_⟩
    · have h0 := hcoord_zero_tail k hdiffL
      rw [map_sub, map_add, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
        sub_eq_zero, hyEq_coord] at h0
      exact h0
    · have h0 := hcoord_zero_tail k hdiffR
      rw [map_sub, map_add, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
        sub_eq_zero, hyEq_coord, add_comm] at h0
      exact h0
  refine ⟨?_, ?_⟩
  · convert volume_measurePreserving_lowerTriangular d shiftL hmeasL using 1
    ext x k; exact (hformula x k).1
  · convert volume_measurePreserving_lowerTriangular d shiftR hmeasR using 1
    ext x k; exact (hformula x k).2

/-- One-parameter group of Baker–Campbell–Hausdorff group automorphisms
`TauCeti.NilpotentBCHGroup L ≃* TauCeti.NilpotentBCHGroup L` lifting `LieAlgebra.lieDilation`. -/
noncomputable def bchDilationMulEquiv [Module ℚ L] [LieRing.IsNilpotent L]
    {n : ℕ} (b : Module.Basis (Fin n) ℝ L) (ν : Fin n → ℝ)
    (A : LieDerivation ℝ L L) (hA : ∀ i, A (b i) = ν i • b i)
    (r : ℝ) (hr : 0 < r) :
    TauCeti.NilpotentBCHGroup L ≃* TauCeti.NilpotentBCHGroup L :=
  TauCeti.NilpotentBCHGroup.mapEquiv (R := ℝ) (LieAlgebra.lieDilation b ν A hA r hr)

@[simp]
theorem log_bchDilationMulEquiv [Module ℚ L] [LieRing.IsNilpotent L]
    {n : ℕ} (b : Module.Basis (Fin n) ℝ L) (ν : Fin n → ℝ)
    (A : LieDerivation ℝ L L) (hA : ∀ i, A (b i) = ν i • b i)
    (r : ℝ) (hr : 0 < r) (g : TauCeti.NilpotentBCHGroup L) :
    (bchDilationMulEquiv b ν A hA r hr g).log = LieAlgebra.lieDilation b ν A hA r hr g.log :=
  rfl

/-- Nominal carrier wrapping `TauCeti.NilpotentBCHGroup L` with canonical topological-group, Borel,
and `SmoothHomogeneousGroup` structures induced from any finite-dimensional graded real Lie
algebra `L`. -/
@[ext] structure GradedBCHGroup (L : Type*) where
  /-- The underlying element of `TauCeti.NilpotentBCHGroup L`. -/
  toBCH : TauCeti.NilpotentBCHGroup L

namespace GradedBCHGroup

section Algebraic

variable [Module ℚ L] [LieRing.IsNilpotent L]

/-- Group structure inherited from `TauCeti.NilpotentBCHGroup L`. -/
noncomputable instance instGroup : Group (GradedBCHGroup L) where
  mul g h := ⟨g.toBCH * h.toBCH⟩
  mul_assoc a b c := GradedBCHGroup.ext (mul_assoc _ _ _)
  one := ⟨1⟩
  one_mul a := GradedBCHGroup.ext (one_mul _)
  mul_one a := GradedBCHGroup.ext (mul_one _)
  inv g := ⟨g.toBCH⁻¹⟩
  inv_mul_cancel g := GradedBCHGroup.ext (inv_mul_cancel _)

omit [LieAlgebra ℝ L] in
@[simp] theorem toBCH_one : (1 : GradedBCHGroup L).toBCH = 1 := rfl
omit [LieAlgebra ℝ L] in
@[simp] theorem toBCH_mul (g h : GradedBCHGroup L) : (g * h).toBCH = g.toBCH * h.toBCH := rfl
omit [LieAlgebra ℝ L] in
@[simp] theorem toBCH_inv (g : GradedBCHGroup L) : (g⁻¹).toBCH = g.toBCH⁻¹ := rfl

/-- Canonical group isomorphism `GradedBCHGroup L ≃* TauCeti.NilpotentBCHGroup L`. -/
noncomputable def mulEquivBCH : GradedBCHGroup L ≃* TauCeti.NilpotentBCHGroup L where
  toFun g := g.toBCH
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end Algebraic

section TopologicalBorel

variable [FiniteDimensional ℝ L]

/-- Coordinate bijection `GradedBCHGroup L ≃ (Fin (finrank ℝ L) → ℝ)` via `Module.finBasis`. -/
noncomputable def finCoordEquiv : GradedBCHGroup L ≃ (Fin (Module.finrank ℝ L) → ℝ) where
  toFun g := (Module.finBasis ℝ L).equivFun g.toBCH.log
  invFun x := ⟨TauCeti.NilpotentBCHGroup.exp ((Module.finBasis ℝ L).equivFun.symm x)⟩
  left_inv g := by ext1; simp [TauCeti.NilpotentBCHGroup.exp_log]
  right_inv x := (Module.finBasis ℝ L).equivFun.apply_symm_apply x

/-- Canonical topology on `GradedBCHGroup L` induced from `Fin (finrank ℝ L) → ℝ`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (GradedBCHGroup L) :=
  TopologicalSpace.induced
    (finCoordEquiv : GradedBCHGroup L → (Fin (Module.finrank ℝ L) → ℝ))
    (Pi.topologicalSpace : TopologicalSpace (Fin (Module.finrank ℝ L) → ℝ))

/-- Canonical homeomorphism `GradedBCHGroup L ≃ₜ (Fin (finrank ℝ L) → ℝ)`. -/
noncomputable def finCoordHomeomorph : GradedBCHGroup L ≃ₜ (Fin (Module.finrank ℝ L) → ℝ) where
  toEquiv := finCoordEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr (by
    convert continuous_id
    ext1 x
    exact finCoordEquiv.apply_symm_apply x)

instance instT2Space : T2Space (GradedBCHGroup L) :=
  finCoordHomeomorph.isEmbedding.t2Space

/-- Canonical measurable space on `GradedBCHGroup L` induced from `Fin (finrank ℝ L) → ℝ`. -/
noncomputable instance instMeasurableSpace : MeasurableSpace (GradedBCHGroup L) :=
  MeasurableSpace.comap finCoordEquiv MeasurableSpace.pi

instance instBorelSpace : BorelSpace (GradedBCHGroup L) := by
  refine ⟨?_⟩
  have hborel : (borel (Fin (Module.finrank ℝ L) → ℝ)) = MeasurableSpace.pi :=
    (BorelSpace.measurable_eq (α := Fin (Module.finrank ℝ L) → ℝ)).symm
  change MeasurableSpace.comap finCoordEquiv MeasurableSpace.pi =
    borel (GradedBCHGroup L)
  rw [← hborel, ← borel_comap]

instance instIsTopologicalGroup [Module ℚ L] [LieRing.IsNilpotent L] :
    IsTopologicalGroup (GradedBCHGroup L) := by
  let b := Module.finBasis ℝ L
  let hc : GradedBCHGroup L ≃ₜ (Fin (Module.finrank ℝ L) → ℝ) := finCoordHomeomorph
  refine
    { continuous_mul := ?_
      continuous_inv := ?_ }
  · have hmul : (fun p : GradedBCHGroup L × GradedBCHGroup L ↦ p.1 * p.2) =
        hc.symm ∘
          (fun q : (Fin (Module.finrank ℝ L) → ℝ) × (Fin (Module.finrank ℝ L) → ℝ) ↦
            b.equivFun (TauCeti.bchMul (b.equivFun.symm q.1) (b.equivFun.symm q.2))) ∘
          Prod.map hc hc := by
      ext1 p
      apply finCoordHomeomorph.injective
      simp only [Function.comp_apply, hc, finCoordHomeomorph.apply_symm_apply]
      change b.equivFun (p.1 * p.2).toBCH.log =
        b.equivFun (TauCeti.bchMul (b.equivFun.symm (b.equivFun p.1.toBCH.log))
          (b.equivFun.symm (b.equivFun p.2.toBCH.log)))
      rw [b.equivFun.symm_apply_apply, b.equivFun.symm_apply_apply, GradedBCHGroup.toBCH_mul,
        TauCeti.NilpotentBCHGroup.log_mul]
    rw [hmul]
    exact hc.symm.continuous.comp ((contDiff_bchMul_coord b).continuous.comp
      (hc.continuous.prodMap hc.continuous))
  · have hinv : (fun g : GradedBCHGroup L ↦ g⁻¹) =
        hc.symm ∘
          (fun x : Fin (Module.finrank ℝ L) → ℝ ↦
            b.equivFun ((TauCeti.NilpotentBCHGroup.exp (b.equivFun.symm x))⁻¹).log) ∘
          hc := by
      ext1 g
      apply finCoordHomeomorph.injective
      simp only [Function.comp_apply, hc, finCoordHomeomorph.apply_symm_apply]
      change b.equivFun (g⁻¹).toBCH.log =
        b.equivFun
          ((TauCeti.NilpotentBCHGroup.exp (b.equivFun.symm (b.equivFun g.toBCH.log)))⁻¹).log
      rw [b.equivFun.symm_apply_apply, TauCeti.NilpotentBCHGroup.exp_log, GradedBCHGroup.toBCH_inv]
    rw [hinv]
    exact hc.symm.continuous.comp ((contDiff_bchInv_coord b).continuous.comp hc.continuous)

end TopologicalBorel

end GradedBCHGroup

/-- Every finite-dimensional graded real Lie algebra `𝔤 = ⨁_{j=1}^s V_j` equips its
Baker–Campbell–Hausdorff group `GradedBCHGroup L` with a canonical `SmoothHomogeneousGroup`
structure whose dilations lift `τ_t(v_j) = t^j v_j`. -/
@[instance_reducible]
noncomputable def smoothHomogeneousGroupOfIsGraded [Module ℚ L] [FiniteDimensional ℝ L]
    {s : ℕ} {𝔤 : Fin s → Submodule ℝ L} (h𝔤 : LieAlgebra.IsGradedLieAlgebra s 𝔤)
    [LieRing.IsNilpotent L] :
    SmoothHomogeneousGroup (GradedBCHGroup L) := by
  classical
  let hgb := exists_graded_basis s 𝔤 h𝔤.isInternal
  let d : ℕ := Classical.choose hgb
  let hb_spec := Classical.choose_spec hgb
  let b : Module.Basis (Fin d) ℝ L := Classical.choose hb_spec
  let hdeg_spec := Classical.choose_spec hb_spec
  let deg : Fin d → Fin s := Classical.choose hdeg_spec
  have hmono : Monotone deg := (Classical.choose_spec hdeg_spec).1
  have hmem : ∀ i : Fin d, b i ∈ 𝔤 (deg i) := (Classical.choose_spec hdeg_spec).2
  let weights : Fin d → ℝ := fun i ↦ ((deg i).1 + 1 : ℝ)
  have hweights_pos : ∀ i : Fin d, 0 < weights i := fun i ↦ by positivity
  have hA : ∀ i : Fin d, h𝔤.gradingDerivation (b i) = weights i • b i := fun i ↦
    h𝔤.gradingDerivation_apply_of_mem (hmem i)
  let b₀ := Module.finBasis ℝ L
  let eChange : (Fin (Module.finrank ℝ L) → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
    (b₀.equivFun.symm.trans b.equivFun).toContinuousLinearEquiv
  let coords : GradedBCHGroup L ≃ₜ (Fin d → ℝ) :=
    GradedBCHGroup.finCoordHomeomorph.trans eChange.toHomeomorph
  have hcoords_apply : ∀ g : GradedBCHGroup L, coords g = b.equivFun g.toBCH.log := by
    intro g
    change b.equivFun (b₀.equivFun.symm (b₀.equivFun g.toBCH.log)) = b.equivFun g.toBCH.log
    rw [b₀.equivFun.symm_apply_apply]
  have hcoords_symm : ∀ x : Fin d → ℝ,
      coords.symm x = ⟨TauCeti.NilpotentBCHGroup.exp (b.equivFun.symm x)⟩ := by
    intro x
    ext1
    apply (TauCeti.NilpotentBCHGroup.expEquiv L).symm.injective
    have h1 : b.equivFun (coords.symm x).toBCH.log = x := by
      rw [← hcoords_apply]; exact coords.apply_symm_apply x
    apply b.equivFun.injective
    simp only [TauCeti.NilpotentBCHGroup.expEquiv_symm_apply, TauCeti.NilpotentBCHGroup.log_exp,
      b.equivFun.apply_symm_apply]
    exact h1
  have hdil_eq : ∀ {r : ℝ} (hr : 0 < r) (g : GradedBCHGroup L),
      coords.symm (fun i ↦ r ^ weights i * coords g i) =
        ⟨bchDilationMulEquiv b weights h𝔤.gradingDerivation hA r hr g.toBCH⟩ := by
    intro r hr g
    rw [hcoords_symm]
    ext1
    apply (TauCeti.NilpotentBCHGroup.expEquiv L).symm.injective
    simp only [TauCeti.NilpotentBCHGroup.expEquiv_symm_apply, TauCeti.NilpotentBCHGroup.log_exp,
      log_bchDilationMulEquiv, hcoords_apply]
    rw [Module.Basis.equivFun_symm_apply]
    conv_rhs => rw [← b.sum_repr g.toBCH.log]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, LieAlgebra.lieDilation_apply_basis, smul_smul, mul_comm]
    rfl
  have hhaar_mp : ∀ a : GradedBCHGroup L,
      MeasurePreserving (fun g ↦ a * g) (Measure.map coords.symm volume)
        (Measure.map coords.symm volume) ∧
      MeasurePreserving (fun g ↦ g * a) (Measure.map coords.symm volume)
        (Measure.map coords.symm volume) := by
    intro a
    obtain ⟨hmpL, hmpR⟩ := volume_measurePreserving_bchMul_coord h𝔤 b deg hmono hmem a.toBCH.log
    have hmeas_symm : Measurable coords.symm := coords.symm.continuous.measurable
    have hmeas_to : Measurable coords := coords.continuous.measurable
    have hmp_symm : MeasurePreserving coords.symm volume (Measure.map coords.symm volume) :=
      ⟨hmeas_symm, rfl⟩
    have hmp_to : MeasurePreserving coords (Measure.map coords.symm volume) volume := by
      refine ⟨hmeas_to, ?_⟩
      rw [Measure.map_map hmeas_to hmeas_symm]
      have hid : (coords ∘ coords.symm) = id := funext fun x ↦ coords.apply_symm_apply x
      rw [hid, Measure.map_id]
    have hconjL : (fun g : GradedBCHGroup L ↦ a * g) =
        coords.symm ∘
          (fun x : Fin d → ℝ ↦ b.equivFun (TauCeti.bchMul a.toBCH.log (b.equivFun.symm x))) ∘
          coords := by
      ext g
      simp [hcoords_apply, hcoords_symm, TauCeti.NilpotentBCHGroup.log_mul,
        TauCeti.NilpotentBCHGroup.log_exp]
    have hconjR : (fun g : GradedBCHGroup L ↦ g * a) =
        coords.symm ∘
          (fun x : Fin d → ℝ ↦ b.equivFun (TauCeti.bchMul (b.equivFun.symm x) a.toBCH.log)) ∘
          coords := by
      ext g
      simp [hcoords_apply, hcoords_symm, TauCeti.NilpotentBCHGroup.log_mul,
        TauCeti.NilpotentBCHGroup.log_exp]
    refine ⟨?_, ?_⟩
    · rw [hconjL]; exact (hmp_symm.comp hmpL).comp hmp_to
    · rw [hconjR]; exact (hmp_symm.comp hmpR).comp hmp_to
  refine
    { dim := d
      coords := coords
      coords_one := by ext i; simp [hcoords_apply]
      weights := weights
      weights_pos := hweights_pos
      dilation_mul_raw := fun {r} hr x y ↦ by
        rw [hdil_eq hr x, hdil_eq hr y, hdil_eq hr (x * y)]
        exact congrArg GradedBCHGroup.mk
          (map_mul (bchDilationMulEquiv b weights h𝔤.gradingDerivation hA r hr)
            x.toBCH y.toBCH).symm
      isLeftInvariant_haarMeasure := ⟨fun a ↦ (hhaar_mp a).1.map_eq⟩
      isRightInvariant_haarMeasure := ⟨fun a ↦ (hhaar_mp a).2.map_eq⟩
      contDiff_mul_coords := by
        convert contDiff_bchMul_coord b using 2 with p
        simp [hcoords_apply, hcoords_symm, TauCeti.NilpotentBCHGroup.log_exp]
      contDiff_inv_coords := by
        convert contDiff_bchInv_coord b using 2 with x
        simp [hcoords_apply, hcoords_symm] }

/-- The homogeneous dimension of `smoothHomogeneousGroupOfIsGraded h𝔤` equals
`∑ j : Fin s, (j.1 + 1) * finrank ℝ (𝔤 j)`. -/
theorem homDim_smoothHomogeneousGroupOfIsGraded [Module ℚ L] [FiniteDimensional ℝ L]
    {s : ℕ} {𝔤 : Fin s → Submodule ℝ L} (h𝔤 : LieAlgebra.IsGradedLieAlgebra s 𝔤)
    [LieRing.IsNilpotent L] :
    @HomogeneousGroup.homDim (GradedBCHGroup L) inferInstance _ _ _ _
      (smoothHomogeneousGroupOfIsGraded h𝔤).toHomogeneousGroup =
      ∑ i : Fin s, ((i.1 + 1 : ℝ) * Module.finrank ℝ (𝔤 i)) := by
  classical
  let hgb := exists_graded_basis s 𝔤 h𝔤.isInternal
  let d : ℕ := Classical.choose hgb
  let hb_spec := Classical.choose_spec hgb
  let b : Module.Basis (Fin d) ℝ L := Classical.choose hb_spec
  let hdeg_spec := Classical.choose_spec hb_spec
  let deg : Fin d → Fin s := Classical.choose hdeg_spec
  have hmem : ∀ i : Fin d, b i ∈ 𝔤 (deg i) := (Classical.choose_spec hdeg_spec).2
  let weights : Fin d → ℝ := fun i ↦ ((deg i).1 + 1 : ℝ)
  have hA : ∀ i : Fin d, h𝔤.gradingDerivation (b i) = weights i • b i := fun i ↦
    h𝔤.gradingDerivation_apply_of_mem (hmem i)
  let instSmooth : SmoothHomogeneousGroup (GradedBCHGroup L) :=
    smoothHomogeneousGroupOfIsGraded h𝔤
  have heq : @HomogeneousGroup.homDim (GradedBCHGroup L) inferInstance _ _ _ _
      instSmooth.toHomogeneousGroup = ∑ i : Fin d, weights i := rfl
  rw [heq, ← LieAlgebra.homDim_eq_sum_weights b weights h𝔤.gradingDerivation hA,
    h𝔤.homDim_gradingDerivation]

/-! ### 4. Concrete witnesses: Heisenberg Lie algebra (`Q = 4`) and Euclidean space (`Q = n`) -/

/-- The Baker–Campbell–Hausdorff group of the 3-dimensional Heisenberg Lie algebra
`TauCeti.heisenberg ℝ` is a `SmoothHomogeneousGroup` of homogeneous dimension `4` (`s = 2`,
`dim V₁ = 2`, `dim V₂ = 1`). -/
@[instance_reducible]
noncomputable def heisenbergBCHSmoothHomogeneousGroup :
    SmoothHomogeneousGroup (GradedBCHGroup (TauCeti.heisenberg ℝ)) :=
  smoothHomogeneousGroupOfIsGraded LieAlgebra.isGradedLieAlgebra_heisenberg

theorem homDim_heisenbergBCHSmoothHomogeneousGroup :
    @HomogeneousGroup.homDim (GradedBCHGroup (TauCeti.heisenberg ℝ)) inferInstance _ _ _ _
      heisenbergBCHSmoothHomogeneousGroup.toHomogeneousGroup = 4 := by
  have h := homDim_smoothHomogeneousGroupOfIsGraded LieAlgebra.isGradedLieAlgebra_heisenberg
  change @HomogeneousGroup.homDim (GradedBCHGroup (TauCeti.heisenberg ℝ)) inferInstance _ _ _ _
      heisenbergBCHSmoothHomogeneousGroup.toHomogeneousGroup = _
  rw [heisenbergBCHSmoothHomogeneousGroup, h]
  simp [Fin.sum_univ_two, LieAlgebra.finrank_heisenbergGrading_zero,
    LieAlgebra.finrank_heisenbergGrading_one]
  norm_num

end GradedBasisAndHaar

section AbelianBCHWitness

/-- Nominal abelian real Lie algebra `ℝⁿ` (`Fin n → ℝ` with trivial Lie bracket), carrying
global `LieRing`, `LieAlgebra ℝ`, `IsLieAbelian`, `LieRing.IsNilpotent`, and `FiniteDimensional ℝ`
instances without leaking local associative-ring Lie instances. -/
@[ext] structure AbelianLie (n : ℕ) where
  /-- Underlying Euclidean vector in `Fin n → ℝ`. -/
  toFun : Fin n → ℝ

namespace AbelianLie

instance (n : ℕ) : AddCommGroup (AbelianLie n) where
  add x y := ⟨x.toFun + y.toFun⟩
  add_assoc a b c := AbelianLie.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add a := AbelianLie.ext (zero_add _)
  add_zero a := AbelianLie.ext (add_zero _)
  nsmul k a := ⟨k • a.toFun⟩
  nsmul_zero a := AbelianLie.ext (zero_smul ℕ _)
  nsmul_succ k a := AbelianLie.ext (succ_nsmul _ _)
  neg a := ⟨-a.toFun⟩
  zsmul k a := ⟨k • a.toFun⟩
  zsmul_zero' a := AbelianLie.ext (zero_smul ℤ _)
  zsmul_succ' k a := AbelianLie.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' k a := AbelianLie.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel a := AbelianLie.ext (neg_add_cancel _)
  add_comm a b := AbelianLie.ext (add_comm _ _)

instance (n : ℕ) : Module ℝ (AbelianLie n) where
  smul r a := ⟨r • a.toFun⟩
  one_smul _ := AbelianLie.ext (one_smul ℝ _)
  mul_smul r s _ := AbelianLie.ext (mul_smul r s _)
  smul_zero r := AbelianLie.ext (smul_zero r)
  smul_add r _ _ := AbelianLie.ext (smul_add r _ _)
  add_smul r s _ := AbelianLie.ext (add_smul r s _)
  zero_smul _ := AbelianLie.ext (zero_smul ℝ _)

noncomputable instance (n : ℕ) : Module ℚ (AbelianLie n) :=
  Module.compHom (AbelianLie n) (Rat.castHom ℝ)

instance (n : ℕ) : Bracket (AbelianLie n) (AbelianLie n) := ⟨fun _ _ ↦ 0⟩

@[simp] theorem bracket_eq_zero (n : ℕ) (x y : AbelianLie n) : ⁅x, y⁆ = 0 := rfl

instance (n : ℕ) : LieRing (AbelianLie n) where
  add_lie _ _ _ := (add_zero _).symm
  lie_add _ _ _ := (add_zero _).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := (add_zero _).symm

instance (n : ℕ) : IsLieAbelian (AbelianLie n) := ⟨fun _ _ ↦ rfl⟩

instance (n : ℕ) : LieAlgebra ℝ (AbelianLie n) where
  lie_smul _ _ _ := (smul_zero _).symm

instance (n : ℕ) : LieRing.IsNilpotent (AbelianLie n) := inferInstance

/-- Canonical linear equivalence `AbelianLie n ≃ₗ[ℝ] (Fin n → ℝ)`. -/
def linearEquiv (n : ℕ) : AbelianLie n ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun := toFun
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance (n : ℕ) : FiniteDimensional ℝ (AbelianLie n) :=
  (linearEquiv n).symm.finiteDimensional

@[simp] theorem finrank_eq (n : ℕ) : Module.finrank ℝ (AbelianLie n) = n := by
  rw [(linearEquiv n).finrank_eq, Module.finrank_pi, Fintype.card_fin]

end AbelianLie

/-- Every finite-dimensional abelian real Lie algebra `L` is `1`-step graded and equips
`GradedBCHGroup L` with a `SmoothHomogeneousGroup` structure of homogeneous dimension
`Module.finrank ℝ L`. -/
@[instance_reducible]
noncomputable def smoothHomogeneousGroupOfIsLieAbelian (L : Type*)
    [LieRing L] [LieAlgebra ℝ L] [IsLieAbelian L] [Module ℚ L] [FiniteDimensional ℝ L] :
    SmoothHomogeneousGroup (GradedBCHGroup L) :=
  let _ : LieRing.IsNilpotent L := inferInstance
  smoothHomogeneousGroupOfIsGraded (LieAlgebra.isGradedLieAlgebra_of_isLieAbelian (L := L))

theorem homDim_smoothHomogeneousGroupOfIsLieAbelian (L : Type*)
    [LieRing L] [LieAlgebra ℝ L] [IsLieAbelian L] [Module ℚ L] [FiniteDimensional ℝ L] :
    @HomogeneousGroup.homDim (GradedBCHGroup L) inferInstance _ _ _ _
      (smoothHomogeneousGroupOfIsLieAbelian L).toHomogeneousGroup =
      Module.finrank ℝ L := by
  let _ : LieRing.IsNilpotent L := inferInstance
  have h := homDim_smoothHomogeneousGroupOfIsGraded
    (LieAlgebra.isGradedLieAlgebra_of_isLieAbelian (L := L))
  change @HomogeneousGroup.homDim (GradedBCHGroup L) inferInstance _ _ _ _
      (smoothHomogeneousGroupOfIsLieAbelian L).toHomogeneousGroup = _
  rw [smoothHomogeneousGroupOfIsLieAbelian, h, Fin.sum_univ_one, finrank_top]
  norm_num

/-- The Baker–Campbell–Hausdorff group of the abelian Euclidean Lie algebra `AbelianLie n`
(`ℝⁿ`) is a `SmoothHomogeneousGroup` of homogeneous dimension `n` (`s = 1`, `dim V₁ = n`). -/
@[instance_reducible]
noncomputable def abelianBCHSmoothHomogeneousGroup (n : ℕ) :
    SmoothHomogeneousGroup (GradedBCHGroup (AbelianLie n)) :=
  smoothHomogeneousGroupOfIsLieAbelian (AbelianLie n)

theorem homDim_abelianBCHSmoothHomogeneousGroup (n : ℕ) :
    @HomogeneousGroup.homDim (GradedBCHGroup (AbelianLie n)) inferInstance _ _ _ _
      (abelianBCHSmoothHomogeneousGroup n).toHomogeneousGroup = n := by
  rw [abelianBCHSmoothHomogeneousGroup, homDim_smoothHomogeneousGroupOfIsLieAbelian,
    AbelianLie.finrank_eq]

end AbelianBCHWitness

end Papers.arxiv_1201_1749.HomogeneousLocalization
