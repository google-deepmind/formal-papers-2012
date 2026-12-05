module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingfei Pan, Kun Wang, "About the bound of
   the C* exponential length", arXiv:1212.6809, https://arxiv.org/abs/1212.6809. Public domain
   dedication under CC-PDDC (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.ExponentialLength
public import PaperLib.Analysis.OperatorAlgebraClassification.SimplePurelyInfinite
public import PaperLib.Topology.Constructions.Sym.Invariants
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Isometry
public import Papers.arxiv_1212_6809.Defs
public import Papers.arxiv_1212_6809.EigenvalueLifting

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Basic.Denumerable
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Bases
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Hom.ContinuousEvalConst
import Mathlib.Topology.Separation.Basic

/-!
# Simple Inductive Limits, Ordered-Tuple Isometry, Thomsen Equivalence, and Commutators

Formalizes the structural ingredients of Section 3 of Qingfei Pan and Kun Wang,
*About the bound of the $C^*$ exponential length* (`arXiv:1212.6809`):

1. Simplicity and concrete witness existence for the Goodearl-type inductive limit
   `ex2Limit x k` (Example `\label{Ex2}`).
2. Isometric sorted representative map `sortSym L : Sym ℝ L → Fin L → ℝ`
   (Lemma `\label{isometry}`).
3. Thomsen's approximate unitary equivalence for diagonal continuous unitaries in
   `M_L(C([0,1], ℂ))` having identical pointwise unordered spectra (`main.tex:498`).
4. Determinant obstruction and membership in the norm-closed unitary commutator subgroup
   $CU(A) = \overline{[\mathcal{U}(A), \mathcal{U}(A)]}$ for `diagUnitary`, `ex1Unitary`,
   `ex2RemarkUnitary`, and their stage embeddings into `ex2Limit x k` (`main.tex:525`).

## Main declarations

- `Ex2ProdHyp`, `one_le_of_ex2ProdHyp`, `prod_Ico_gt_eleven_twelfths`, `tendsto_of_ex2ProdHyp`,
  `isSimpleCStarAlgebra_ex2Limit`, `exists_ex2_witness`: simplicity and witness for `\label{Ex2}`.
- `sortTuple`, `sortSym`, `sortSym_ofFn`, `monotone_sortSym`, `ofFn_sortSym`,
  `dist_sortSym_eq_bottleneckDist`, `isometry_sortSym`: Lemma `\label{isometry}`.
- `circleToUnitaryFun`, `unitaryFunToCircle`, `thomsen_diag_approx_unitary_equiv`,
  `thomsen_diag_approx_unitary_equiv_unitary`: Thomsen's diagonal unitary approximation.
- `detMap_eq_one_of_mem_unitaryCommutatorClosure`, `diagUnitary_mem_commutator_of_prod_eq_one`,
  `ex1Unitary_mem_unitaryCommutatorClosure`, `ex2Embed_ex1Unitary_mem_unitaryCommutatorClosure`,
  `ex2RemarkUnitary_mem_unitaryCommutatorClosure`,
  `ex2Embed_ex2RemarkUnitary_mem_unitaryCommutatorClosure`: $CU(A)$ membership results.

## Source correspondence

`main.tex` (`arXiv:1212.6809`, lines 407--542):
- Section 3, Example `\label{Ex2}` (lines 407--426): `Ex2ProdHyp`,
  `isSimpleCStarAlgebra_ex2Limit`, `exists_ex2_witness`.
- Section 3, Lemma `\label{isometry}` (lines 430--441): `sortTuple`, `sortSym`,
  `isometry_sortSym`.
- Section 3, Theorem `\label{th2}` (line 498): `thomsen_diag_approx_unitary_equiv`.
- Section 3, Corollary `\label{co3}` & Remark 3.16 (lines 523--542):
  `detMap_eq_one_of_mem_unitaryCommutatorClosure`, `diagUnitary_mem_commutator_of_prod_eq_one`,
  `ex1Unitary_mem_unitaryCommutatorClosure`, `ex2Embed_ex1Unitary_mem_unitaryCommutatorClosure`,
  `ex2RemarkUnitary_mem_unitaryCommutatorClosure`,
  `ex2Embed_ex2RemarkUnitary_mem_unitaryCommutatorClosure`.
-/

public section
noncomputable section

open Filter Metric Topology
open scoped CStarAlgebra ComplexOrder NNReal

namespace Papers.arxiv_1212_6809

/-! ### Section 1: Simplicity and Concrete Witness for Example `\label{Ex2}` -/

section Ex2Simplicity

/-- Infinite-product condition `∏ n, (10 ^ k n - 1) / 10 ^ k n > 11 / 12` of Example
`\label{Ex2}`. -/
def Ex2ProdHyp (k : ℕ → ℕ) : Prop :=
  ∃ p : ℝ, 11 / 12 < p ∧ HasProd (fun n ↦ ((10 ^ k n : ℝ) - 1) / (10 ^ k n)) p

lemma ex2ProdHyp_def (k : ℕ → ℕ) : Ex2ProdHyp k = (∃ p : ℝ, 11 / 12 < p ∧
    HasProd (fun n ↦ ((10 ^ k n : ℝ) - 1) / (10 ^ k n)) p) := by rfl

lemma ex2ProdHyp_iff (k : ℕ → ℕ) : Ex2ProdHyp k ↔ ∃ p : ℝ, 11 / 12 < p ∧
    HasProd (fun n ↦ ((10 ^ k n : ℝ) - 1) / (10 ^ k n)) p := by rfl

private lemma ex2Factor_nonneg (m : ℕ) : 0 ≤ ((10 ^ m : ℝ) - 1) / (10 ^ m) :=
  div_nonneg (sub_nonneg.mpr (by exact_mod_cast Nat.one_le_pow m 10 (by omega))) (by positivity)

private lemma ex2Factor_le_one (m : ℕ) : ((10 ^ m : ℝ) - 1) / (10 ^ m) ≤ 1 := by
  rw [div_le_one (by positivity : (0 : ℝ) < (10 ^ m : ℝ))]; linarith

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have hag := hfg a (Finset.mem_insert_self a s)
    exact mul_le_mul hag (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)) (ha0.trans hag)

/-- Every exponent `k n` satisfying `Ex2ProdHyp k` is at least `1`. -/
theorem one_le_of_ex2ProdHyp {k : ℕ → ℕ} (hk : Ex2ProdHyp k) (n : ℕ) : 1 ≤ k n := by
  obtain ⟨p, hp_gt, hp⟩ := (ex2ProdHyp_iff k).mp hk
  by_contra hlt
  have hk0 : k n = 0 := by omega
  have hf0 : ((10 ^ k n : ℝ) - 1) / (10 ^ k n) = 0 := by simp [hk0]
  have hzero : Tendsto (fun s : Finset ℕ ↦ ∏ i ∈ s, ((10 ^ k i : ℝ) - 1) / (10 ^ k i))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨{n}, fun s hs ↦
      (Finset.prod_eq_zero (hs (Finset.mem_singleton_self n)) hf0).symm⟩)
  linarith [tendsto_nhds_unique hp hzero]

private lemma prod_finset_gt_eleven_twelfths {k : ℕ → ℕ} (hk : Ex2ProdHyp k) (s : Finset ℕ) :
    11 / 12 < ∏ i ∈ s, ((10 ^ k i : ℝ) - 1) / (10 ^ k i) := by
  obtain ⟨p, hp_gt, hp⟩ := (ex2ProdHyp_iff k).mp hk
  let f : ℕ → ℝ := fun i ↦ ((10 ^ k i : ℝ) - 1) / (10 ^ k i)
  have hp_le : p ≤ ∏ i ∈ s, f i := by
    refine le_of_tendsto hp (eventually_atTop.mpr ⟨s, fun t hst ↦ ?_⟩)
    rw [← Finset.prod_sdiff hst]
    have hcomp : ∏ i ∈ t \ s, f i ≤ 1 :=
      (finset_prod_le_prod_real (t \ s) f (fun _ ↦ 1) (fun i _ ↦ ex2Factor_nonneg (k i))
        (fun i _ ↦ ex2Factor_le_one (k i))).trans_eq Finset.prod_const_one
    have hs_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i _ ↦ ex2Factor_nonneg (k i)
    nlinarith
  exact lt_of_lt_of_le hp_gt hp_le

/-- Every finite subproduct over `Finset.Ico m n` exceeds `11 / 12` under `Ex2ProdHyp k`. -/
theorem prod_Ico_gt_eleven_twelfths {k : ℕ → ℕ} (hk : Ex2ProdHyp k) (m n : ℕ) (_hmn : m ≤ n) :
    11 / 12 < ∏ i ∈ Finset.Ico m n, ((10 ^ k i : ℝ) - 1) / (10 ^ k i) :=
  prod_finset_gt_eleven_twelfths hk (Finset.Ico m n)

/-- Under `Ex2ProdHyp k`, the exponents `k n` tend to infinity as `n → ∞`. -/
theorem tendsto_of_ex2ProdHyp {k : ℕ → ℕ} (hk : Ex2ProdHyp k) : Tendsto k atTop atTop := by
  classical
  by_contra hnot
  rw [tendsto_atTop_atTop] at hnot; push Not at hnot
  obtain ⟨M, hM⟩ := hnot
  let f : ℕ → ℝ := fun i ↦ ((10 ^ k i : ℝ) - 1) / (10 ^ k i)
  let r : ℝ := ((10 ^ M : ℝ) - 1) / (10 ^ M)
  have hr_lt : r < 1 := by rw [div_lt_one (by positivity : (0 : ℝ) < (10 ^ M : ℝ))]; linarith
  obtain ⟨t, ht⟩ :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (ex2Factor_nonneg M) hr_lt).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 11 / 12))).exists
  let idx : ℕ → ℕ := Nat.rec (hM 0).choose (fun _ prev ↦ (hM (prev + 1)).choose)
  have hmono : StrictMono idx :=
    strictMono_nat_of_lt_succ fun a ↦ Nat.lt_of_succ_le (hM (idx a + 1)).choose_spec.1
  have hkM : ∀ a : ℕ, k (idx a) < M := fun a ↦ by
    cases a with
    | zero => exact (hM 0).choose_spec.2
    | succ a => exact (hM (idx a + 1)).choose_spec.2
  let N : ℕ := idx t + 1
  let S : Finset ℕ := (Finset.range t).image idx
  have hS_sub : S ⊆ Finset.range N := fun x hx ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr ((hmono (Finset.mem_range.mp ha)).trans (Nat.lt_succ_self _))
  have hf_le : ∀ i ∈ S, f i ≤ r := fun i hi ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    have hka : (10 ^ k (idx a) : ℝ) ≤ (10 ^ M : ℝ) :=
      by exact_mod_cast Nat.pow_le_pow_right (by omega) (hkM a).le
    have h1 : (0 : ℝ) < (10 ^ k (idx a) : ℝ) := by positivity
    have h2 : (0 : ℝ) < (10 ^ M : ℝ) := by positivity
    rw [show f (idx a) = 1 - 1 / (10 ^ k (idx a) : ℝ) by simp only [f]; field_simp [h1.ne'],
      show r = 1 - 1 / (10 ^ M : ℝ) by simp only [r]; field_simp [h2.ne']]
    gcongr
  have hprod_le : ∏ i ∈ Finset.range N, f i ≤ r ^ t := by
    rw [← Finset.prod_sdiff hS_sub]
    have h1 : ∏ i ∈ Finset.range N \ S, f i ≤ 1 :=
      (finset_prod_le_prod_real (Finset.range N \ S) f (fun _ ↦ 1)
        (fun i _ ↦ ex2Factor_nonneg (k i)) (fun i _ ↦ ex2Factor_le_one (k i))).trans_eq
        Finset.prod_const_one
    have h2 : ∏ i ∈ S, f i ≤ r ^ t :=
      (finset_prod_le_prod_real S f (fun _ ↦ r) (fun i _ ↦ ex2Factor_nonneg (k i)) hf_le).trans_eq
        (by rw [Finset.prod_const, Finset.card_image_of_injective _ hmono.injective,
          Finset.card_range])
    have hS_nn : 0 ≤ ∏ i ∈ S, f i := Finset.prod_nonneg fun i _ ↦ ex2Factor_nonneg (k i)
    nlinarith
  have hgt := prod_Ico_gt_eleven_twelfths hk 0 N (Nat.zero_le N)
  rw [Nat.Ico_zero_eq_range] at hgt; linarith

private lemma ex2Connect_entry_eq (x : ℕ → unitInterval) {k : ℕ → ℕ}
    (hk1 : ∀ r, 1 ≤ k r) {n : ℕ} (a : ex2Algebra k n) (i₀ j₀ : Fin (ex2Size k n)) :
    ∀ (m : ℕ) (hnm : n ≤ m), ∃ i₁ j₁ : Fin (ex2Size k m),
      ex2FlatEquiv k m (ex2Connect x k hnm a) i₁ j₁ = ex2FlatEquiv k n a i₀ j₀
  | m, hnm => by
    induction m with
    | zero =>
      obtain rfl := Nat.le_zero.mp hnm
      exact ⟨i₀, j₀, by simp [ex2Connect_def, CStarAlgebra.seqConnect_refl]⟩
    | succ m ih =>
      by_cases h : n = m + 1
      · subst h; exact ⟨i₀, j₀, by simp [ex2Connect_def, CStarAlgebra.seqConnect_refl]⟩
      · have hle : n ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne hnm h)
        obtain ⟨i₁, j₁, hi₁j₁⟩ := ih hle
        have h10 : 2 ≤ 10 ^ k m :=
          (show 2 ≤ 10 ^ 1 by decide).trans (Nat.pow_le_pow_right (by decide) (hk1 m))
        let z₀ : Fin (10 ^ k m) := ⟨0, by omega⟩
        refine ⟨finProdFinEquiv (z₀, i₁), finProdFinEquiv (z₀, j₁), ?_⟩
        have hconn : ex2Connect x k hnm a = ex2StepMap x k m (ex2Connect x k hle a) := by
          simp only [ex2Connect_def]
          exact congrArg (fun φ ↦ φ a) (CStarAlgebra.seqConnect_step (ex2StepMap x k) hle)
        rw [hconn, ex2FlatEquiv_succ_apply, ex2StepMap_apply]
        have hlt : z₀.val + 1 < 10 ^ k m := by simp [z₀]; omega
        simp only [↓reduceIte, hlt]; exact hi₁j₁

/-- **Example `\label{Ex2}` simplicity**: if `x : ℕ → [0, 1]` is injective with dense range and
`k : ℕ → ℕ` satisfies `Ex2ProdHyp k`, then `ex2Limit x k` is a simple $C^*$-algebra. -/
theorem isSimpleCStarAlgebra_ex2Limit {x : ℕ → unitInterval} {k : ℕ → ℕ}
    (_hx_inj : Function.Injective x) (hx_dense : DenseRange x) (hk : Ex2ProdHyp k) :
    CStarAlgebra.IsSimpleCStarAlgebra (ex2Limit x k) := by
  have hk1 : ∀ r, 1 ≤ k r := one_le_of_ex2ProdHyp hk
  have hφ_inj : ∀ r, Function.Injective (ex2StepMap x k r) := fun r ↦
    ex2StepMap_injective x k r (hk1 r)
  have _ : Nontrivial (ex2Algebra k 0) := (ex2ZeroEquiv k).symm.injective.nontrivial
  refine ⟨CStarAlgebra.SeqInductiveLimit.nontrivial_of_injective hφ_inj, fun I hI ↦ ?_⟩
  rcases eq_or_ne I ⊥ with hbot | hne
  · exact Or.inl hbot
  · right
    obtain ⟨n, a, ha0, haI⟩ :=
      CStarAlgebra.SeqInductiveLimit.exists_comap_ne_bot_of_isClosed hφ_inj hI hne
    rw [← ex2Embed_def x k n] at haI
    have hflat_ne : ex2FlatEquiv k n a ≠ 0 := fun h0 ↦
      ha0 ((ex2FlatEquiv k n).injective (h0.trans (map_zero _).symm))
    obtain ⟨i₀, j₀, t₀, ht₀⟩ :
        ∃ (i₀ j₀ : Fin (ex2Size k n)) (t₀ : unitInterval), ex2FlatEquiv k n a i₀ j₀ t₀ ≠ 0 := by
      by_contra h; push Not at h
      exact hflat_ne (CStarMatrix.ext fun i j ↦ ContinuousMap.ext fun t ↦ h i j t)
    let U : Set unitInterval := {t : unitInterval | ex2FlatEquiv k n a i₀ j₀ t ≠ 0}
    have hU_open : IsOpen U :=
      isOpen_ne_fun (ex2FlatEquiv k n a i₀ j₀).continuous continuous_const
    let S : Finset unitInterval := (Finset.range n).image x
    have hUS_ne : (U \ (S : Set unitInterval)).Nonempty := by
      by_contra h_emp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h_emp
      have hU_fin : U.Finite := S.finite_toSet.subset h_emp
      have hU_univ : U = Set.univ := IsClopen.eq_univ ⟨hU_fin.isClosed, hU_open⟩ ⟨t₀, ht₀⟩
      have _ : Infinite unitInterval := (Set.Icc_infinite zero_lt_one).to_subtype
      exact (Set.infinite_univ_iff.mpr inferInstance) (hU_univ ▸ hU_fin)
    obtain ⟨t₁, ht₁_mem, m, rfl⟩ :=
      hx_dense.inter_open_nonempty (U \ (S : Set unitInterval)) (hU_open.sdiff S.isClosed) hUS_ne
    have hnm : n ≤ m := by
      by_contra hlt
      exact ht₁_mem.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨m, Finset.mem_range.mpr (by omega), rfl⟩))
    obtain ⟨i₁, j₁, hi₁j₁⟩ := ex2Connect_entry_eq x hk1 a i₀ j₀ m hnm
    let c : ex2Algebra k (m + 1) := ex2StepMap x k m (ex2Connect x k hnm a)
    have hcI : ex2Embed x k (m + 1) c ∈ I := by
      have h1 : ex2Embed x k (m + 1) c = ex2Embed x k m (ex2Connect x k hnm a) := by
        simp only [c, ex2Embed_def, ← CStarAlgebra.seqConnect_succ (ex2StepMap x k) m]
        exact CStarAlgebra.SeqInductiveLimit.embed_seqConnect (ex2StepMap x k) (Nat.le_succ m) _
      have h2 : ex2Embed x k m (ex2Connect x k hnm a) = ex2Embed x k n a := by
        simp only [ex2Embed_def, ex2Connect_def]
        exact CStarAlgebra.SeqInductiveLimit.embed_seqConnect (ex2StepMap x k) hnm a
      rwa [h1, h2]
    let last : Fin (10 ^ k m) := ⟨10 ^ k m - 1, Nat.sub_lt (Nat.pow_pos (by decide)) Nat.one_pos⟩
    let p₀ : Fin (ex2Size k (m + 1)) := finProdFinEquiv (last, i₁)
    let q₀ : Fin (ex2Size k (m + 1)) := finProdFinEquiv (last, j₁)
    let z₀ : ℂ := ex2FlatEquiv k n a i₀ j₀ (x m)
    have hz₀ : z₀ ≠ 0 := ht₁_mem.1
    have hc_entry : ex2FlatEquiv k (m + 1) c p₀ q₀ = ContinuousMap.const unitInterval z₀ := by
      ext t; simp only [p₀, q₀, c, ex2FlatEquiv_succ_apply, ex2StepMap_apply, ↓reduceIte]
      have hnot_lt : ¬ (last.val + 1 < 10 ^ k m) := by simp [last]; omega
      simp only [hnot_lt, ↓reduceIte]; rw [ex2FlatEquiv_ex2EvalConst, hi₁j₁]; rfl
    let E (r s : Fin (ex2Size k (m + 1))) :
        CStarMatrix (Fin (ex2Size k (m + 1))) (Fin (ex2Size k (m + 1))) C(unitInterval, ℂ) :=
      CStarMatrix.ofMatrix (Matrix.single r s (1 : C(unitInterval, ℂ)))
    have hsum_one : ∑ r : Fin (ex2Size k (m + 1)),
        (z₀⁻¹ • E r p₀) * ex2FlatEquiv k (m + 1) c * E q₀ r = 1 := by
      ext u v
      simp only [CStarMatrix.sum_apply, CStarMatrix.mul_apply, CStarMatrix.smul_apply,
        E, CStarMatrix.ofMatrix_apply, Matrix.single_apply]
      have hterm : ∀ r : Fin (ex2Size k (m + 1)),
          (∑ x₁, (∑ x₂, (z₀⁻¹ • if r = u ∧ p₀ = x₂ then (1 : C(unitInterval, ℂ)) else 0) *
            ex2FlatEquiv k (m + 1) c x₂ x₁) *
            (if q₀ = x₁ ∧ r = v then (1 : C(unitInterval, ℂ)) else 0)) =
            if r = u ∧ r = v then 1 else 0 := fun r ↦ by
        rw [Finset.sum_eq_single q₀ (fun x₁ _ hx₁ ↦ by simp [hx₁.symm]) (by simp),
          Finset.sum_eq_single p₀ (fun x₂ _ hx₂ ↦ by simp [hx₂.symm]) (by simp)]
        by_cases hru : r = u
        · subst hru; by_cases hrv : r = v
          · subst hrv; ext s; simp [hc_entry, hz₀]
          · simp [hrv]
        · simp [hru]
      simp_rw [hterm]
      by_cases huv : u = v
      · subst huv; rw [Finset.sum_eq_single u (fun r _ hru ↦ by simp [hru]) (by simp)]; simp
      · rw [Finset.sum_eq_zero fun r _ ↦ by by_cases hru : r = u <;> simp [hru, huv]]
        simp [CStarMatrix.one_apply_ne huv]
    have h1_mem : (1 : ex2Limit x k) ∈ I := by
      have hpre : (1 : ex2Algebra k (m + 1)) = ∑ r : Fin (ex2Size k (m + 1)),
          (ex2FlatEquiv k (m + 1)).symm (z₀⁻¹ • E r p₀) * c *
            (ex2FlatEquiv k (m + 1)).symm (E q₀ r) := by
        apply (ex2FlatEquiv k (m + 1)).injective
        rw [map_one, map_sum]
        refine hsum_one.symm.trans (Finset.sum_congr rfl fun r _ ↦ Eq.symm ?_)
        rw [map_mul, map_mul]
        change ex2FlatEquiv k (m + 1) ((ex2FlatEquiv k (m + 1)).symm (z₀⁻¹ • E r p₀)) *
            ex2FlatEquiv k (m + 1) c *
          ex2FlatEquiv k (m + 1) ((ex2FlatEquiv k (m + 1)).symm (E q₀ r)) = _
        rw [StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply]
      rw [← map_one (ex2Embed x k (m + 1)), hpre, map_sum]
      refine Finset.sum_induction _ (· ∈ I) (fun _ _ ha hb ↦ I.add_mem ha hb) I.zero_mem
        fun r _ ↦ ?_
      rw [map_mul, map_mul]
      exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hcI)
    exact TwoSidedIdeal.ext fun w ↦
      ⟨fun _ ↦ trivial, fun _ ↦ by simpa using I.mul_mem_left w 1 h1_mem⟩

/-- Concrete witness of `(x, k)` satisfying injectivity, density of `x`, and `Ex2ProdHyp k`. -/
theorem exists_ex2_witness :
    ∃ (x : ℕ → unitInterval) (k : ℕ → ℕ),
      Function.Injective x ∧ DenseRange x ∧ Ex2ProdHyp k := by
  obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense unitInterval
  have _ : Countable s := hs_cnt.to_subtype
  have hs_inf : s.Infinite := fun hs_fin ↦ by
    have huniv : s = Set.univ := by rw [← hs_fin.isClosed.closure_eq, hs_dense.closure_eq]
    have _ : Infinite unitInterval := (Set.Icc_infinite zero_lt_one).to_subtype
    exact (Set.infinite_univ_iff.mpr inferInstance) (huniv ▸ hs_fin)
  have _ : Infinite s := hs_inf.to_subtype
  let e : ℕ ≃ s := (nonempty_equiv_of_countable (α := ℕ) (β := s)).some
  let x : ℕ → unitInterval := fun n ↦ (e n : unitInterval)
  have hx_inj : Function.Injective x := Subtype.coe_injective.comp e.injective
  have hx_dense : DenseRange x := by
    have hrange : Set.range x = s := by
      ext y; simp only [x, Set.mem_range]
      exact ⟨fun ⟨n, hn⟩ ↦ hn ▸ (e n).2, fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp⟩⟩
    rwa [DenseRange, hrange]
  let k : ℕ → ℕ := fun n ↦ n + 2
  let f : ℕ → ℝ := fun n ↦ ((10 ^ k n : ℝ) - 1) / (10 ^ k n)
  have hgeom : ∀ N : ℕ, 90 * ∑ i ∈ Finset.range N, (1 / 10 : ℝ) ^ (i + 2) =
      1 - (1 / 10 : ℝ) ^ N := fun N ↦ by
    induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hbern : ∀ N : ℕ, 1 - ∑ i ∈ Finset.range N, (1 / 10 : ℝ) ^ (i + 2) ≤
      ∏ i ∈ Finset.range N, f i := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      have hfactor : f N = 1 - (1 / 10 : ℝ) ^ (N + 2) := by
        simp only [f, k, one_div]; rw [sub_div, div_self (by positivity), one_div, inv_pow]
      have hS_nn : 0 ≤ ∑ i ∈ Finset.range N, (1 / 10 : ℝ) ^ (i + 2) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      have hmul := mul_le_mul_of_nonneg_right ih (ex2Factor_nonneg (k N))
      change (1 - ∑ i ∈ Finset.range N, (1 / 10 : ℝ) ^ (i + 2)) * f N ≤
        (∏ i ∈ Finset.range N, f i) * f N at hmul
      rw [hfactor] at hmul ⊢
      nlinarith [mul_nonneg hS_nn (by positivity : 0 ≤ (1 / 10 : ℝ) ^ (N + 2))]
  have hrange_lb : ∀ N : ℕ, (89 / 90 : ℝ) ≤ ∏ i ∈ Finset.range N, f i := fun N ↦ by
    have hsum_le : ∑ i ∈ Finset.range N, (1 / 10 : ℝ) ^ (i + 2) ≤ 1 / 90 := by
      linarith [hgeom N, show (0 : ℝ) ≤ (1 / 10 : ℝ) ^ N by positivity]
    linarith [hbern N]
  let g : ℕ → ℝ≥0 := fun n ↦ ⟨f n, ex2Factor_nonneg (k n)⟩
  have hs_lb : ∀ t : Finset ℕ, (89 / 90 : ℝ≥0) ≤ ∏ i ∈ t, g i := fun t ↦ by
    let N : ℕ := t.sup id + 1
    have hsub : t ⊆ Finset.range N := fun i hi ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    have hle : ∏ i ∈ Finset.range N, g i ≤ ∏ i ∈ t, g i := by
      rw [← Finset.prod_sdiff hsub]
      exact mul_le_of_le_one_left zero_le (Finset.prod_le_one fun i _ ↦ ex2Factor_le_one (k i))
    have hN : (89 / 90 : ℝ≥0) ≤ ∏ i ∈ Finset.range N, g i := by
      change (89 / 90 : ℝ) ≤ ((∏ i ∈ Finset.range N, g i : ℝ≥0) : ℝ)
      rw [NNReal.coe_prod]; exact hrange_lb N
    exact hN.trans hle
  let S : Set ℝ≥0 := Set.range fun t : Finset ℕ ↦ ∏ i ∈ t, g i
  have hS_ne : S.Nonempty := ⟨1, ∅, by simp⟩
  have hp_has : HasProd g (sInf S) :=
    hasProd_of_isGLB_of_le_one (sInf S) (fun n ↦ ex2Factor_le_one (k n))
      (isGLB_csInf hS_ne ⟨0, fun _ _ ↦ zero_le⟩)
  have hp_real : HasProd f ((sInf S : ℝ≥0) : ℝ) := by
    have heq : (NNReal.toReal ∘ g) = f := rfl
    exact heq ▸ hp_has.map NNReal.toRealHom NNReal.continuous_coe
  have hp_gt : (11 / 12 : ℝ) < ((sInf S : ℝ≥0) : ℝ) := by
    have hge : (89 / 90 : ℝ≥0) ≤ sInf S := le_csInf hS_ne fun _ ⟨t, ht⟩ ↦ ht ▸ hs_lb t
    have hge' : (89 / 90 : ℝ) ≤ ((sInf S : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr hge
    linarith
  exact ⟨x, k, hx_inj, hx_dense, ⟨(sInf S : ℝ≥0), hp_gt, hp_real⟩⟩

end Ex2Simplicity

/-! ### Section 2: Isometry of Ordered Representatives (`\label{isometry}`) -/

section SortSymIsometry

/-- Nondecreasing rearrangement `y ∘ Tuple.sort y` of a finite real tuple `y : Fin L → ℝ`. -/
def sortTuple {L : ℕ} (y : Fin L → ℝ) : Fin L → ℝ :=
  y ∘ Tuple.sort y

lemma sortTuple_def {L : ℕ} (y : Fin L → ℝ) :
    sortTuple y = y ∘ Tuple.sort y := by rfl

/-- Two tuples generating the same element of `Sym ℝ L` have the same sorted tuple. -/
theorem sortTuple_eq_of_ofFn_eq {L : ℕ} {y y' : Fin L → ℝ}
    (h : Sym.ofFn y = Sym.ofFn y') : sortTuple y = sortTuple y' := by
  obtain ⟨σ, rfl⟩ := Sym.ofFn_eq_ofFn_iff.mp h
  rw [sortTuple_def, sortTuple_def]
  exact Tuple.comp_perm_comp_sort_eq_comp_sort.symm

/-- Canonical sorted representative `Sym ℝ L → (Fin L → ℝ)`. -/
def sortSym (L : ℕ) (s : Sym ℝ L) : Fin L → ℝ :=
  sortTuple (Function.surjInv Sym.ofFn_surjective s)

lemma sortSym_def (L : ℕ) (s : Sym ℝ L) :
    sortSym L s = sortTuple (Function.surjInv Sym.ofFn_surjective s) := by rfl

/-- Evaluating `sortSym L` on an ordered representation `Sym.ofFn y` recovers `sortTuple y`. -/
@[simp]
theorem sortSym_ofFn {L : ℕ} (y : Fin L → ℝ) :
    sortSym L (Sym.ofFn y) = sortTuple y :=
  sortTuple_eq_of_ofFn_eq (Function.surjInv_eq Sym.ofFn_surjective (Sym.ofFn y))

/-- Every sorted representative `sortSym L s` is monotone (nondecreasing). -/
theorem monotone_sortSym (L : ℕ) (s : Sym ℝ L) : Monotone (sortSym L s) := by
  obtain ⟨y, rfl⟩ := Sym.ofFn_surjective s
  rw [sortSym_ofFn, sortTuple_def]
  exact Tuple.monotone_sort y

/-- `Sym.ofFn` is a left inverse to `sortSym L`. -/
@[simp]
theorem ofFn_sortSym (L : ℕ) (s : Sym ℝ L) : Sym.ofFn (sortSym L s) = s := by
  obtain ⟨y, rfl⟩ := Sym.ofFn_surjective s
  rw [sortSym_ofFn, sortTuple_def, Sym.ofFn_comp_perm]

private lemma pigeonhole_le_perm {L : ℕ} (σ : Equiv.Perm (Fin L)) (k : Fin L) :
    ∃ i₀ : Fin L, i₀ ≤ k ∧ k ≤ σ i₀ := by
  by_contra h; push Not at h
  let A : Finset (Fin L) := Finset.univ.filter (· ≤ k)
  let B : Finset (Fin L) := Finset.univ.filter (· < k)
  have hAB : A.image σ ⊆ B := fun j hj ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i (Finset.mem_filter.mp hi).2⟩
  have hA_eq : A = insert k B := by
    ext i; simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  have hcard : A.card ≤ B.card :=
    (Finset.card_image_of_injective A σ.injective).symm.trans_le (Finset.card_le_card hAB)
  rw [hA_eq, Finset.card_insert_of_notMem (by simp [B])] at hcard; omega

/-- **Lemma `\label{isometry}` (explicit metric form)**: the `ℓ^∞` distance between `sortSym L a`
and `sortSym L b` equals `symBottleneckDist a b`. -/
theorem dist_sortSym_eq_bottleneckDist (L : ℕ) (a b : Sym ℝ L) :
    dist (sortSym L a) (sortSym L b) = symBottleneckDist a b := by
  let x : Fin L → ℝ := sortSym L a; let y : Fin L → ℝ := sortSym L b
  have hx : Monotone x := monotone_sortSym L a; have hy : Monotone y := monotone_sortSym L b
  have ha : Sym.ofFn x = a := ofFn_sortSym L a; have hb : Sym.ofFn y = b := ofFn_sortSym L b
  refine le_antisymm ?_ (calc
    symBottleneckDist a b = symBottleneckDist (Sym.ofFn x) (Sym.ofFn y) := by rw [ha, hb]
    _ ≤ dist x y := symBottleneckDist_ofFn_le_dist x y)
  conv_rhs => rw [← ha, ← hb]
  rw [symBottleneckDist_ofFn]
  refine Finset.le_inf' Finset.univ_nonempty _ fun σ _ ↦ ?_
  rw [dist_pi_le_iff dist_nonneg]; intro k; by_contra hgt; push Not at hgt
  set l : ℝ := dist x (y ∘ σ)
  rcases le_or_gt (x k) (y k) with hxy | hxy
  · obtain ⟨i₀, hi₀_le, hσ_ge⟩ := pigeonhole_le_perm σ k
    have h1 := hx hi₀_le; have h2 := hy hσ_ge
    have hdk : dist (x k) (y k) = y k - x k := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    have hdi : y (σ i₀) - x i₀ ≤ l := by
      have := dist_le_pi_dist x (y ∘ σ) i₀; rw [Real.dist_eq, abs_sub_comm] at this
      exact (le_abs_self _).trans this
    linarith
  · obtain ⟨j₀, hj₀_le, hσinv_ge⟩ := pigeonhole_le_perm σ⁻¹ k
    let i₀ : Fin L := σ⁻¹ j₀
    have h1 := hx hσinv_ge; have h2 : y (σ i₀) ≤ y k := hy (by simpa [i₀] using hj₀_le)
    have hdk : dist (x k) (y k) = x k - y k := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy.le)]
    have hdi : x i₀ - y (σ i₀) ≤ l := by
      have := dist_le_pi_dist x (y ∘ σ) i₀; rw [Real.dist_eq] at this
      exact (le_abs_self _).trans this
    linarith

/-- **Lemma `\label{isometry}`**: `sortSym L : Sym ℝ L → Fin L → ℝ` is an isometry for the
bottleneck metric `symMetricSpace ℝ L`. -/
theorem isometry_sortSym (L : ℕ) :
    let _ : MetricSpace (Sym ℝ L) := symMetricSpace ℝ L
    Isometry (sortSym L) :=
  @Isometry.of_dist_eq (Sym ℝ L) (Fin L → ℝ) (symMetricSpace ℝ L).toPseudoMetricSpace
    inferInstance (sortSym L) (fun a b ↦
      (dist_sortSym_eq_bottleneckDist L a b).trans (symMetricSpace_dist ℝ L a b).symm)

end SortSymIsometry

/-! ### Section 3: Thomsen Approximate Unitary Equivalence for Diagonal Unitaries -/

section ThomsenDiagonal

/-- Embed a continuous circle-valued map `f : C(X, Circle)` into `unitary C(X, ℂ)`. -/
def circleToUnitaryFun {X : Type*} [TopologicalSpace X] (f : C(X, Circle)) :
    unitary C(X, ℂ) :=
  ⟨⟨fun t ↦ (f t : ℂ), continuous_subtype_val.comp f.continuous⟩, by
    rw [Unitary.mem_iff]; constructor <;> ext t <;>
      have h : star (f t : ℂ) = ((f t)⁻¹ : Circle) := (Circle.coe_inv_eq_conj (f t)).symm
    · change star (f t : ℂ) * (f t : ℂ) = 1; rw [h, ← Circle.coe_mul, inv_mul_cancel]; rfl
    · change (f t : ℂ) * star (f t : ℂ) = 1; rw [h, ← Circle.coe_mul, mul_inv_cancel]; rfl⟩

lemma circleToUnitaryFun_def {X : Type*} [TopologicalSpace X] (f : C(X, Circle)) :
    (circleToUnitaryFun f : C(X, ℂ)) =
      ⟨fun t ↦ (f t : ℂ), continuous_subtype_val.comp f.continuous⟩ := by rfl

@[simp]
lemma circleToUnitaryFun_apply {X : Type*} [TopologicalSpace X] (f : C(X, Circle)) (t : X) :
    (circleToUnitaryFun f : C(X, ℂ)) t = (f t : ℂ) := by rfl

/-- Extract the circle-valued continuous function underlying a unitary `u : unitary C(X, ℂ)`. -/
def unitaryFunToCircle {X : Type*} [TopologicalSpace X] (u : unitary C(X, ℂ)) :
    C(X, Circle) where
  toFun t := ⟨(u : C(X, ℂ)) t, mem_sphere_zero_iff_norm.mpr (by
    have hmul : star ((u : C(X, ℂ)) t) * (u : C(X, ℂ)) t = 1 :=
      congrArg (fun g : C(X, ℂ) ↦ g t) u.2.1
    have hsq : ‖(u : C(X, ℂ)) t‖ ^ 2 = 1 := by
      have hnorm : ‖star ((u : C(X, ℂ)) t) * (u : C(X, ℂ)) t‖ = 1 := by rw [hmul, norm_one]
      simpa [norm_mul, norm_star, sq] using hnorm
    nlinarith [norm_nonneg ((u : C(X, ℂ)) t)])⟩
  continuous_toFun := Continuous.subtype_mk ((u : C(X, ℂ)).continuous) _

lemma unitaryFunToCircle_def {X : Type*} [TopologicalSpace X] (u : unitary C(X, ℂ)) (t : X) :
    (unitaryFunToCircle u t : ℂ) = (u : C(X, ℂ)) t := by rfl

@[simp]
lemma unitaryFunToCircle_apply {X : Type*} [TopologicalSpace X] (u : unitary C(X, ℂ)) (t : X) :
    (unitaryFunToCircle u t : ℂ) = (u : C(X, ℂ)) t := by rfl

@[simp]
lemma circleToUnitaryFun_unitaryFunToCircle {X : Type*} [TopologicalSpace X]
    (u : unitary C(X, ℂ)) : circleToUnitaryFun (unitaryFunToCircle u) = u := by
  ext t; rw [circleToUnitaryFun_apply, unitaryFunToCircle_apply]

@[simp]
lemma unitaryFunToCircle_circleToUnitaryFun {X : Type*} [TopologicalSpace X]
    (f : C(X, Circle)) : unitaryFunToCircle (circleToUnitaryFun f) = f := by
  ext t; change (unitaryFunToCircle (circleToUnitaryFun f) t : ℂ) = (f t : ℂ)
  rw [unitaryFunToCircle_apply, circleToUnitaryFun_apply]

private def circleCoe (z : Circle) : ℂ := (z : ℂ)

private def permMatrix {L : ℕ} (σ : Equiv.Perm (Fin L)) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.of fun i j ↦ if j = σ i then 1 else 0

private lemma permMatrix_mem_unitary {L : ℕ} (σ : Equiv.Perm (Fin L)) :
    permMatrix σ ∈ Matrix.unitaryGroup (Fin L) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; ext i j
  simp only [Matrix.mul_apply, permMatrix, Matrix.of_apply, Matrix.star_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; rw [Finset.sum_eq_single (σ i) (fun k _ hki ↦ by simp [hki]) (by simp)]; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hij h).elim)]
    exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases hki : k = σ i
      · subst hki; simp [show σ i ≠ σ j from fun h ↦ hij (σ.injective h)]
      · simp [hki]

private lemma permMatrix_mul_diagonal_mul_star {L : ℕ} (σ : Equiv.Perm (Fin L)) (d : Fin L → ℂ) :
    permMatrix σ * Matrix.diagonal d * star (permMatrix σ) = Matrix.diagonal (d ∘ σ) := by
  ext i j
  simp only [Matrix.mul_apply, permMatrix, Matrix.of_apply, Matrix.diagonal_apply,
    Matrix.star_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (σ j) (fun k _ hk ↦ by simp [hk]) (by simp),
    Finset.sum_eq_single (σ j) (fun k _ hk ↦ by simp [hk]) (by simp)]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, show σ j ≠ σ i from fun h ↦ hij (σ.injective h).symm]

private lemma conjTranspose_permMatrix_mul_permMatrix {L : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin L)) :
    star (permMatrix σ₁) * permMatrix σ₂ = permMatrix (σ₂ * σ₁⁻¹) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, permMatrix, Matrix.of_apply,
    Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Finset.sum_eq_single (σ₁⁻¹ i)]
  · simp [star_one]; rfl
  · intro k _ hk; simp [show i ≠ σ₁ k from fun h ↦ hk (σ₁.eq_symm_apply.mpr h.symm)]
  · simp

private lemma norm_cstarMatrix_diagonal_le {L : ℕ} (d : Fin L → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ i : Fin L, ‖d i‖ ≤ C) : ‖CStarMatrix.ofMatrix (Matrix.diagonal d)‖ ≤ C := by
  rw [CStarMatrix.norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)), mul_pow,
    WithCStarModule.pi_norm_sq, WithCStarModule.pi_norm_sq]
  have hnorm_sq : ∀ w : WithCStarModule ℂ (Fin L → ℂ),
      ‖∑ i : Fin L, inner ℂ (w i) (w i)‖ = ∑ i : Fin L, ‖w i‖ ^ 2 := fun w ↦ by
    have hinner (z : ℂ) : inner ℂ z z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [WithCStarModule.inner_def, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have heq : ∑ i : Fin L, inner ℂ (w i) (w i) = ∑ i : Fin L, ((‖w i‖ ^ 2 : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun i _ ↦ hinner (w i)
    rw [heq, ← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [hnorm_sq, hnorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hentry :
      (CStarMatrix.toCLM (CStarMatrix.ofMatrix (Matrix.diagonal d)) v) i = v i * d i := by
    rw [CStarMatrix.toCLM_apply_eq_sum]
    change ∑ k : Fin L, v k * Matrix.diagonal d k i = v i * d i
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]; simp
  rw [hentry, norm_mul, mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2)
    (sq_nonneg _)).trans_eq (mul_comm _ _)

private lemma norm_ofMatrix_unitary_conj {L : ℕ} (U : Matrix.unitaryGroup (Fin L) ℂ)
    (X : CStarMatrix (Fin L) (Fin L) ℂ) :
    ‖CStarMatrix.ofMatrix U.1 * X * star (CStarMatrix.ofMatrix U.1)‖ = ‖X‖ := by
  let Uu : unitary (CStarMatrix (Fin L) (Fin L) ℂ) :=
    ⟨CStarMatrix.ofMatrix U.1, by
      rw [Unitary.mem_iff]
      exact ⟨CStarMatrix.ofMatrix.symm.injective (Matrix.mem_unitaryGroup_iff'.mp U.2),
        CStarMatrix.ofMatrix.symm.injective (Matrix.mem_unitaryGroup_iff.mp U.2)⟩⟩
  change ‖(Uu : _) * X * (star Uu : _)‖ = ‖X‖
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

private def reachCluster {L : ℕ} (d : Fin L → ℂ) (r : ℝ) (i : Fin L) : ℕ → Finset (Fin L)
  | 0 => {i}
  | n + 1 => reachCluster d r i n ∪
      Finset.univ.filter fun k ↦ ∃ j ∈ reachCluster d r i n, ‖d j - d k‖ < r

private lemma reachCluster_mono {L : ℕ} (d : Fin L → ℂ) (r : ℝ) (i : Fin L) :
    ∀ {m n : ℕ}, m ≤ n → reachCluster d r i m ⊆ reachCluster d r i n
  | _, 0, hm => by obtain rfl := Nat.le_zero.mp hm; exact Finset.Subset.rfl
  | m, n + 1, hm => by
    rcases eq_or_lt_of_le hm with rfl | hlt
    · exact Finset.Subset.rfl
    · exact (reachCluster_mono d r i (Nat.le_of_lt_succ hlt)).trans Finset.subset_union_left

private lemma norm_sub_le_of_mem_reachCluster {L : ℕ} (d : Fin L → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (i : Fin L) : ∀ (n : ℕ) {k : Fin L}, k ∈ reachCluster d r i n → ‖d i - d k‖ ≤ (n : ℝ) * r
  | 0, k, hk => by simp only [reachCluster, Finset.mem_singleton] at hk; subst hk; simp
  | n + 1, k, hk => by
    rw [reachCluster, Finset.mem_union] at hk
    rcases hk with hk | hk
    · exact (norm_sub_le_of_mem_reachCluster d hr i n hk).trans (by push_cast; linarith)
    · obtain ⟨j, hj, hjk⟩ := (Finset.mem_filter.mp hk).2
      have h1 := norm_sub_le_of_mem_reachCluster d hr i n hj
      have htri : ‖d i - d k‖ ≤ ‖d i - d j‖ + ‖d j - d k‖ := by
        simpa only [dist_eq_norm] using dist_triangle (d i) (d j) (d k)
      push_cast; linarith

private lemma norm_sub_le_of_eqvGen {L : ℕ} (d : Fin L → ℂ) {r : ℝ} (hr : 0 ≤ r)
    {i j : Fin L} (h : Relation.EqvGen (fun u v : Fin L ↦ ‖d u - d v‖ < r) i j) :
    ‖d i - d j‖ ≤ (L : ℝ) * r := by
  refine norm_sub_le_of_mem_reachCluster d hr i L ?_
  have hstab : ∃ m ≤ L, reachCluster d r i m = reachCluster d r i (m + 1) := by
    by_contra hno; push Not at hno
    have hcard : ∀ n ≤ L, n + 1 ≤ (reachCluster d r i n).card := fun n hn ↦ by
      induction n with
      | zero => simp [reachCluster]
      | succ n ih =>
        have hlt := Finset.ssubset_iff_subset_ne.mpr
          ⟨reachCluster_mono d r i (Nat.le_succ n), hno n (by omega)⟩
        have h1 := ih (by omega)
        have h2 : (reachCluster d r i n).card < (reachCluster d r i (n + 1)).card :=
          Finset.card_lt_card hlt
        omega
    have hL1 := hcard L le_rfl
    have hL2 : (reachCluster d r i L).card ≤ L := by
      simpa using Finset.card_le_univ (reachCluster d r i L)
    omega
  obtain ⟨m, hmL, hm_eq⟩ := hstab
  have hconst : ∀ t : ℕ, reachCluster d r i (m + t) = reachCluster d r i m := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← Nat.add_assoc]
      change reachCluster d r i (m + t) ∪
          Finset.univ.filter (fun k ↦ ∃ j ∈ reachCluster d r i (m + t), ‖d j - d k‖ < r) =
        reachCluster d r i m
      rw [ih]; exact hm_eq.symm
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hmL
  have hL_eq : reachCluster d r i L = reachCluster d r i m := ht ▸ hconst t
  have hclosed : ∀ u v : Fin L, ‖d u - d v‖ < r →
      (u ∈ reachCluster d r i L ↔ v ∈ reachCluster d r i L) := fun u v huv ↦ by
    rw [hL_eq]; constructor <;> intro hu <;> rw [hm_eq, reachCluster, Finset.mem_union]
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, huv⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hu, by rwa [norm_sub_rev]⟩)
  have hiff : ∀ u v : Fin L, Relation.EqvGen (fun a b : Fin L ↦ ‖d a - d b‖ < r) u v →
        (u ∈ reachCluster d r i L ↔ v ∈ reachCluster d r i L) := fun u v huv ↦ by
    induction huv with
    | rel x y hxy => exact hclosed x y hxy
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (hiff i j h).mp (reachCluster_mono d r i (Nat.zero_le L) (by simp [reachCluster]))

private lemma exists_path_unitary_respecting_eqv {L : ℕ} (s : Setoid (Fin L))
    {Q : Matrix (Fin L) (Fin L) ℂ} (hQ : Q ∈ Matrix.unitaryGroup (Fin L) ℂ)
    (hQ_resp : ∀ i j : Fin L, ¬ s.r i j → Q i j = 0) :
    ∃ W : C(unitInterval, Matrix.unitaryGroup (Fin L) ℂ),
      W 0 = 1 ∧ W 1 = ⟨Q, hQ⟩ ∧
      ∀ (t : unitInterval) (i j : Fin L), ¬ s.r i j → (W t).1 i j = 0 := by
  classical
  let Qc (c : Quotient s) :
      Matrix {i : Fin L // Quotient.mk s i = c} {i : Fin L // Quotient.mk s i = c} ℂ :=
    Matrix.of fun u v ↦ Q u.1 v.1
  have hQ_mk : ∀ i j : Fin L, Quotient.mk s i ≠ Quotient.mk s j → Q i j = 0 := fun i j hne ↦
    hQ_resp i j fun hr ↦ hne (Quotient.sound hr)
  have hQc_unitary : ∀ c : Quotient s,
      Qc c ∈ Matrix.unitaryGroup {i : Fin L // Quotient.mk s i = c} ℂ := fun c ↦ by
    rw [Matrix.mem_unitaryGroup_iff]; ext u v
    simp only [Matrix.mul_apply, Matrix.star_apply, Qc, Matrix.of_apply, Matrix.one_apply]
    have hsum : (∑ k : {i : Fin L // Quotient.mk s i = c}, Q u.1 k.1 * star (Q v.1 k.1)) =
        ∑ k : Fin L, Q u.1 k * star (Q v.1 k) := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun k ↦ Quotient.mk s k = c)
        (fun _ ↦ by simp) (fun k ↦ Q u.1 k * star (Q v.1 k)), Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · rfl
      · simp [hQ_mk u.1 k (by rw [u.2]; exact Ne.symm hk)]
    rw [hsum]
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Subtype.ext_iff] using
      congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hQ) u.1) v.1
  have hQc_diag : ∀ c : Quotient s,
      ∃ U ∈ Matrix.unitaryGroup {i : Fin L // Quotient.mk s i = c} ℂ,
        ∃ θ : {i : Fin L // Quotient.mk s i = c} → ℝ,
          Qc c = U * Matrix.diagonal (fun u ↦ Complex.exp ((θ u : ℂ) * Complex.I)) * star U := by
    intro c
    have hnorm : IsStarNormal (Qc c) :=
      ⟨(Matrix.mem_unitaryGroup_iff'.mp (hQc_unitary c)).trans
        (Matrix.mem_unitaryGroup_iff.mp (hQc_unitary c)).symm⟩
    obtain ⟨U, hU, d, hd⟩ :=
      (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star (Qc c)).mp hnorm
    have hd_norm : ∀ u, ‖d u‖ = 1 := fun u ↦ by
      have heq : Matrix.diagonal d = star U * Qc c * U := by
        calc Matrix.diagonal d
            = (star U * U) * Matrix.diagonal d * (star U * U) := by
              rw [Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mul, Matrix.mul_one]
          _ = star U * Qc c * U := by rw [hd]; simp only [Matrix.mul_assoc]
      have hUstar : star U ∈ Matrix.unitaryGroup {i : Fin L // Quotient.mk s i = c} ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, star_star]; exact Matrix.mem_unitaryGroup_iff'.mp hU
      have hdiag_mem : Matrix.diagonal d ∈
          Matrix.unitaryGroup {i : Fin L // Quotient.mk s i = c} ℂ :=
        heq ▸ Submonoid.mul_mem _ (Submonoid.mul_mem _ hUstar (hQc_unitary c)) hU
      have hii := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hdiag_mem) u) u
      have hmul : star (d u) * d u = 1 := by simpa [Matrix.mul_apply, Matrix.diagonal] using hii
      have hsq : ‖d u‖ ^ 2 = 1 := by
        have hnorm_eq : ‖star (d u) * d u‖ = 1 := by rw [hmul, norm_one]
        simpa [norm_mul, norm_star, sq] using hnorm_eq
      nlinarith [norm_nonneg (d u)]
    refine ⟨U, hU, fun u ↦ Complex.arg (d u), hd.trans ?_⟩
    congr 1; congr 1; congr 1; funext u
    simpa [hd_norm u] using (Complex.norm_mul_exp_arg_mul_I (d u)).symm
  choose Uc hUc θc hQc_eq using hQc_diag
  let Wc (c : Quotient s) (t : unitInterval) :
      Matrix {i : Fin L // Quotient.mk s i = c} {i : Fin L // Quotient.mk s i = c} ℂ :=
    Uc c * Matrix.diagonal (fun u ↦ Complex.exp (((t : ℝ) * θc c u : ℂ) * Complex.I)) *
      star (Uc c)
  have hWc_unitary : ∀ c t,
      Wc c t ∈ Matrix.unitaryGroup {i : Fin L // Quotient.mk s i = c} ℂ := fun c t ↦ by
    have hdiag_mem :
        Matrix.diagonal (fun u ↦ Complex.exp (((t : ℝ) * θc c u : ℂ) * Complex.I)) ∈
          Matrix.unitaryGroup {i : Fin L // Quotient.mk s i = c} ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]; ext u v
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, Matrix.one_apply]
      by_cases huv : u = v
      · subst huv
        rw [Finset.sum_eq_single u (fun k _ hku ↦ by simp [Ne.symm hku]) (by simp)]
        have hstar : star (Complex.exp (((t : ℝ) * θc c u : ℂ) * Complex.I)) =
            Complex.exp (-(((t : ℝ) * θc c u : ℂ) * Complex.I)) := by
          rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
        simp [hstar, ← Complex.exp_add]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (huv h).elim)]
        exact Finset.sum_eq_zero fun k _ ↦ by
          by_cases hku : k = u
          · subst hku; simp [Ne.symm huv]
          · simp [Ne.symm hku]
    have hUstar : star (Uc c) ∈ Matrix.unitaryGroup {i : Fin L // Quotient.mk s i = c} ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, star_star]; exact Matrix.mem_unitaryGroup_iff'.mp (hUc c)
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (hUc c) hdiag_mem) hUstar
  let entry (c : Quotient s) (t : unitInterval) (i j : Fin L) : ℂ :=
    if hi : Quotient.mk s i = c then
      if hj : Quotient.mk s j = c then Wc c t ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else 0
  have hentry_eq : ∀ {c t i j} (hi : Quotient.mk s i = c) (hj : Quotient.mk s j = c),
      entry c t i j = Wc c t ⟨i, hi⟩ ⟨j, hj⟩ := fun hi hj ↦ by
    dsimp only [entry]; split_ifs; rfl
  have hentry_ne : ∀ {c t i j}, Quotient.mk s i = c → Quotient.mk s j ≠ c →
      entry c t i j = 0 := fun hi hne ↦ by
    dsimp only [entry]; split_ifs; rfl
  let Wmat (t : unitInterval) : Matrix (Fin L) (Fin L) ℂ :=
    Matrix.of fun i j ↦ entry (Quotient.mk s i) t i j
  have hWmat_unitary : ∀ t : unitInterval, Wmat t ∈ Matrix.unitaryGroup (Fin L) ℂ := fun t ↦ by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Wmat, Matrix.of_apply, Matrix.one_apply]
    by_cases hij : Quotient.mk s i = Quotient.mk s j
    · set c : Quotient s := Quotient.mk s i
      have hi : Quotient.mk s i = c := rfl
      have hj : Quotient.mk s j = c := hij.symm
      have hsum : (∑ k : {u : Fin L // Quotient.mk s u = c},
            Wc c t ⟨i, hi⟩ k * star (Wc c t ⟨j, hj⟩ k)) =
          ∑ k : Fin L, entry c t i k * star (entry (Quotient.mk s j) t j k) := by
        rw [← hij]
        have h1 : (∑ k : {u : Fin L // Quotient.mk s u = c},
              Wc c t ⟨i, hi⟩ k * star (Wc c t ⟨j, hj⟩ k)) =
            ∑ k : {u : Fin L // Quotient.mk s u = c}, entry c t i k.1 * star (entry c t j k.1) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hentry_eq hi k.2, hentry_eq hj k.2]
        rw [h1, ← Finset.sum_subtype (Finset.univ.filter fun k ↦ Quotient.mk s k = c)
          (fun _ ↦ by simp) (fun k ↦ entry c t i k * star (entry c t j k)), Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : Quotient.mk s k = c
        · simp [hk]
        · simp [hk, hentry_ne hi hk]
      rw [← hsum]
      simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Subtype.ext_iff] using
        congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (hWc_unitary c t)) ⟨i, hi⟩) ⟨j, hj⟩
    · have hne : i ≠ j := fun h ↦ hij (by rw [h])
      rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : Quotient.mk s k = Quotient.mk s i
      · rw [hentry_ne rfl (fun h ↦ hij (hik.symm.trans h)), star_zero, mul_zero]
      · rw [hentry_ne rfl hik, zero_mul]
  have hWmat_cont : Continuous Wmat := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    change Continuous fun t ↦ entry (Quotient.mk s i) t i j
    dsimp only [entry]; split_ifs
    · simp only [Wc, Matrix.mul_apply, Matrix.diagonal_apply]
      refine continuous_finsetSum _ fun a _ ↦ (continuous_finsetSum _ fun b _ ↦
        continuous_const.mul ?_).mul continuous_const
      split_ifs
      · exact Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const).mul
            continuous_const)
      · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  refine ⟨⟨fun t ↦ ⟨Wmat t, hWmat_unitary t⟩, continuous_induced_rng.mpr hWmat_cont⟩, ?_, ?_, ?_⟩
  · apply Subtype.ext; ext i j
    have hW0 : ∀ c : Quotient s, Wc c 0 = 1 := fun c ↦ by
      simp [Wc, Matrix.mem_unitaryGroup_iff.mp (hUc c)]
    change entry (Quotient.mk s i) 0 i j = (1 : Matrix (Fin L) (Fin L) ℂ) i j
    by_cases hj : Quotient.mk s j = Quotient.mk s i
    · rw [hentry_eq rfl hj, hW0]
      by_cases hij : i = j
      · subst hij; simp
      · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne (fun h ↦ hij (congrArg Subtype.val h))]
    · rw [hentry_ne rfl hj, Matrix.one_apply_ne fun h ↦ hj (by rw [h])]
  · apply Subtype.ext; ext i j
    have hW1 : ∀ c : Quotient s, Wc c 1 = Qc c := fun c ↦ by simp [Wc, ← hQc_eq c]
    change entry (Quotient.mk s i) 1 i j = Q i j
    by_cases hj : Quotient.mk s j = Quotient.mk s i
    · rw [hentry_eq rfl hj, hW1]; rfl
    · rw [hentry_ne rfl hj, hQ_mk i j (Ne.symm hj)]
  · exact fun _ i j hnot ↦ hentry_ne rfl fun h ↦ hnot (Quotient.exact h.symm)

private lemma glue_continuous_unitInterval {Y : Type*} [TopologicalSpace Y]
    {M : ℕ} (hM : 1 ≤ M) (Λ : Fin M → C(unitInterval, Y))
    (hglue : ∀ (r : Fin M) (hr : r.val + 1 < M), Λ r 1 = Λ ⟨r.val + 1, hr⟩ 0) :
    ∃ F : C(unitInterval, Y), ∀ t : unitInterval, ∃ r : Fin M,
      (r.val : ℝ) / M ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((r.val + 1 : ℕ) : ℝ) / M ∧
        F t = Λ r (Set.projIcc 0 1 zero_le_one ((M : ℝ) * (t : ℝ) - r.val)) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let seg (t : unitInterval) : Fin M := ⟨min (Nat.floor ((M : ℝ) * (t : ℝ))) (M - 1), by omega⟩
  let param (r : Fin M) (t : unitInterval) : unitInterval :=
    Set.projIcc 0 1 zero_le_one ((M : ℝ) * (t : ℝ) - r.val)
  let Ffun (t : unitInterval) : Y := Λ (seg t) (param (seg t) t)
  let Ir (r : Fin M) : Set unitInterval :=
    {t : unitInterval | (r.val : ℝ) / M ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((r.val + 1 : ℕ) : ℝ) / M}
  have hIr_eq : ∀ r : Fin M, ∀ t ∈ Ir r, Ffun t = Λ r (param r t) := fun r t ⟨ht_lo, ht_hi⟩ ↦ by
    have hfl_lo : r.val ≤ Nat.floor ((M : ℝ) * (t : ℝ)) :=
      Nat.le_floor (by have := (div_le_iff₀ hM_pos).mp ht_lo; linarith)
    rcases eq_or_lt_of_le ht_hi with h_eq | h_lt
    · have hMt : (M : ℝ) * (t : ℝ) = ((r.val + 1 : ℕ) : ℝ) := by
        rw [h_eq]; push_cast; field_simp [hM_pos.ne']
      have hfl : Nat.floor ((M : ℝ) * (t : ℝ)) = r.val + 1 := by
        rw [hMt]; exact Nat.floor_natCast _
      by_cases hr : r.val + 1 < M
      · have hseg : seg t = ⟨r.val + 1, hr⟩ := by ext; simp only [seg, hfl]; omega
        have hp_r : param r t = 1 := by
          ext; change (Set.projIcc 0 1 zero_le_one ((M : ℝ) * (t : ℝ) - r.val) : ℝ) = 1
          rw [hMt, show ((r.val + 1 : ℕ) : ℝ) - r.val = 1 by push_cast; ring,
            Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩]
        have hp_next : param ⟨r.val + 1, hr⟩ t = 0 := by
          ext
          change (Set.projIcc 0 1 zero_le_one ((M : ℝ) * (t : ℝ) - ((r.val + 1 : ℕ) : ℝ)) : ℝ) = 0
          rw [hMt, sub_self, Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩]
        simp only [Ffun, hseg, hp_next, hp_r]; exact (hglue r hr).symm
      · have hseg : seg t = r := by ext; simp only [seg, hfl]; omega
        dsimp only [Ffun]; rw [hseg]
    · have hfl_lt : Nat.floor ((M : ℝ) * (t : ℝ)) < r.val + 1 :=
        (Nat.floor_lt (mul_nonneg hM_pos.le t.2.1)).mpr
          (by have := (lt_div_iff₀ hM_pos).mp h_lt; linarith)
      have hseg : seg t = r := by ext; simp only [seg]; omega
      dsimp only [Ffun]; rw [hseg]
  have hIr_closed : ∀ r : Fin M, IsClosed (Ir r) := fun r ↦
    (isClosed_Ici.preimage continuous_subtype_val).inter
      (isClosed_Iic.preimage continuous_subtype_val)
  have hIr_cont : ∀ r : Fin M, ContinuousOn Ffun (Ir r) := fun r ↦
    ((Λ r).continuous.comp (continuous_projIcc.comp
      ((continuous_const.mul continuous_subtype_val).sub continuous_const))).continuousOn.congr
      (hIr_eq r)
  have hcover : ∀ t : unitInterval, ∃ r : Fin M, t ∈ Ir r := fun t ↦ by
    refine ⟨seg t, (div_le_iff₀ hM_pos).mpr ?_, (le_div_iff₀ hM_pos).mpr ?_⟩
    · have h1 : ((seg t).val : ℝ) ≤ (Nat.floor ((M : ℝ) * (t : ℝ)) : ℝ) := by
        exact_mod_cast Nat.min_le_left _ _
      linarith [Nat.floor_le (mul_nonneg hM_pos.le t.2.1)]
    · rw [mul_comm]
      by_cases hlt : Nat.floor ((M : ℝ) * (t : ℝ)) < M
      · have hval : (seg t).val = Nat.floor ((M : ℝ) * (t : ℝ)) := by simp only [seg]; omega
        rw [hval]; push_cast; exact (Nat.lt_floor_add_one ((M : ℝ) * (t : ℝ))).le
      · have hval : (seg t).val = M - 1 := by simp only [seg]; omega
        rw [hval, show ((M - 1 + 1 : ℕ) : ℝ) = M by exact_mod_cast (by omega : M - 1 + 1 = M)]
        nlinarith [t.2.2]
  have hcont_fin : ∀ s : Finset (Fin M), ContinuousOn Ffun (⋃ r ∈ s, Ir r) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp [continuousOn_empty]
    | @insert a s ha ih =>
      rw [show (⋃ r ∈ insert a s, Ir r) = Ir a ∪ ⋃ r ∈ s, Ir r by ext t; simp]
      exact (hIr_cont a).union_of_isClosed ih (hIr_closed a)
        (isClosed_biUnion_finset fun r _ ↦ hIr_closed r)
  have huniv : (Set.univ : Set unitInterval) = ⋃ r ∈ (Finset.univ : Finset (Fin M)), Ir r := by
    ext t; simpa using hcover t
  refine ⟨⟨Ffun, continuousOn_univ.mp (huniv ▸ hcont_fin Finset.univ)⟩, fun t ↦ ?_⟩
  obtain ⟨r, hr⟩ := hcover t; exact ⟨r, hr.1, hr.2, hIr_eq r t hr⟩

/-- **Thomsen approximate unitary equivalence for diagonal unitaries** (`main.tex:498`):
if two diagonal unitaries in $M_L(C([0,1], \mathbb{C}))$ have the same pointwise unordered
spectrum in `Sym Circle L` for every `t ∈ [0, 1]`, they are arbitrarily close to being
unitarily equivalent in $M_L(C([0,1], \mathbb{C}))$. -/
theorem thomsen_diag_approx_unitary_equiv {L : ℕ}
    (a b : Fin L → C(unitInterval, Circle))
    (hspec : ∀ t : unitInterval, Sym.ofFn (fun i ↦ a i t) = Sym.ofFn (fun i ↦ b i t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : unitary (CStarMatrix (Fin L) (Fin L) C(unitInterval, ℂ)),
      ‖(Λ : CStarMatrix (Fin L) (Fin L) C(unitInterval, ℂ)) *
          (diagUnitary (fun i ↦ circleToUnitaryFun (b i)) :
            CStarMatrix (Fin L) (Fin L) C(unitInterval, ℂ)) *
          star (Λ : CStarMatrix (Fin L) (Fin L) C(unitInterval, ℂ)) -
        (diagUnitary (fun i ↦ circleToUnitaryFun (a i)) :
          CStarMatrix (Fin L) (Fin L) C(unitInterval, ℂ))‖ < ε := by
  by_cases hL : L = 0
  · subst hL
    refine ⟨1, ?_⟩
    have hzero : ((1 : unitary (CStarMatrix (Fin 0) (Fin 0) C(unitInterval, ℂ))) :
        CStarMatrix (Fin 0) (Fin 0) C(unitInterval, ℂ)) *
        (diagUnitary (fun i ↦ circleToUnitaryFun (b i)) :
          CStarMatrix (Fin 0) (Fin 0) C(unitInterval, ℂ)) *
        star ((1 : unitary (CStarMatrix (Fin 0) (Fin 0) C(unitInterval, ℂ))) :
          CStarMatrix (Fin 0) (Fin 0) C(unitInterval, ℂ)) -
        (diagUnitary (fun i ↦ circleToUnitaryFun (a i)) :
          CStarMatrix (Fin 0) (Fin 0) C(unitInterval, ℂ)) = 0 :=
      CStarMatrix.ext fun i _ ↦ Fin.elim0 i
    rw [hzero, norm_zero]; exact hε
  let η : ℝ := ε / (2 * (4 * (L : ℝ) + 2))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  let F : unitInterval → (Fin L → ℂ) × (Fin L → ℂ) :=
    fun t ↦ (fun i ↦ circleCoe (a i t), fun i ↦ circleCoe (b i t))
  have hF_cont : Continuous F :=
    (continuous_pi fun i ↦ continuous_subtype_val.comp (a i).continuous).prodMk
      (continuous_pi fun i ↦ continuous_subtype_val.comp (b i).continuous)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hF_cont) η hη_pos
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
  let M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < M := by positivity
  have hinv_lt_δ : (1 : ℝ) / M < δ := by simpa [M] using hN
  let tGrid : Fin (M + 1) → unitInterval := fun r ↦
    ⟨(r.val : ℝ) / M, div_nonneg (Nat.cast_nonneg _) hM_pos.le,
      (div_le_one hM_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ r.2)⟩
  have hσ_exists : ∀ r : Fin (M + 1), ∃ p : Equiv.Perm (Fin L),
      ∀ i : Fin L, b (p i) (tGrid r) = a i (tGrid r) := fun r ↦ by
    obtain ⟨p, hp⟩ := Sym.ofFn_eq_ofFn_iff.mp (hspec (tGrid r))
    exact ⟨p⁻¹, fun i ↦ by simpa using (congrFun hp (p⁻¹ i)).symm⟩
  choose σ hσ using hσ_exists
  have hdist_grid : ∀ r : Fin M, dist (tGrid r.castSucc) (tGrid r.succ) < δ := fun r ↦ by
    rw [Subtype.dist_eq, Real.dist_eq, show ((tGrid r.castSucc : unitInterval) : ℝ) -
      (tGrid r.succ : unitInterval) = -(1 / (M : ℝ)) by
        simp only [tGrid, Fin.val_castSucc, Fin.val_succ]; push_cast; ring,
      abs_neg, abs_of_pos (div_pos one_pos hM_pos)]
    exact hinv_lt_δ
  let trOf (r : Fin M) : unitInterval := tGrid r.castSucc
  let sCluster (r : Fin M) : Setoid (Fin L) :=
    ⟨fun u v ↦ Relation.EqvGen
      (fun x y : Fin L ↦ ‖circleCoe (b x (trOf r)) - circleCoe (b y (trOf r))‖ < 2 * η) u v,
      Relation.EqvGen.is_equivalence _⟩
  let τ (r : Fin M) : Equiv.Perm (Fin L) := σ r.succ * (σ r.castSucc)⁻¹
  have hτ_near : ∀ (r : Fin M) (i : Fin L),
      ‖circleCoe (b (τ r i) (trOf r)) - circleCoe (b i (trOf r))‖ < 2 * η := fun r i ↦ by
    let tr := trOf r; let tr1 := tGrid r.succ; let j : Fin L := (σ r.castSucc)⁻¹ i
    have h1 : circleCoe (b (τ r i) tr1) = circleCoe (a j tr1) := congrArg circleCoe (hσ r.succ j)
    have h2 : circleCoe (a j tr) = circleCoe (b i tr) := by
      simpa [j, tr, trOf] using (congrArg circleCoe (hσ r.castSucc j)).symm
    have hF_dist : dist (F tr) (F tr1) < η := hδ (hdist_grid r)
    have hb_d : ‖circleCoe (b (τ r i) tr) - circleCoe (b (τ r i) tr1)‖ < η := by
      simpa [F, Complex.dist_eq] using (dist_le_pi_dist (F tr).2 (F tr1).2 (τ r i)).trans_lt
        (lt_of_le_of_lt (le_max_right _ _) hF_dist)
    have ha_d : ‖circleCoe (a j tr1) - circleCoe (a j tr)‖ < η := by
      rw [norm_sub_rev]
      simpa [F, Complex.dist_eq] using (dist_le_pi_dist (F tr).1 (F tr1).1 j).trans_lt
        (lt_of_le_of_lt (le_max_left _ _) hF_dist)
    have htri : ‖circleCoe (b (τ r i) tr) - circleCoe (b i tr)‖ ≤
        ‖circleCoe (b (τ r i) tr) - circleCoe (b (τ r i) tr1)‖ +
          ‖circleCoe (a j tr1) - circleCoe (a j tr)‖ := by
      rw [← h1, ← h2]
      simpa only [dist_eq_norm] using dist_triangle
        (circleCoe (b (τ r i) tr)) (circleCoe (b (τ r i) tr1)) (circleCoe (a j tr))
    linarith
  have hQ_resp : ∀ (r : Fin M) (i j : Fin L),
      ¬ (sCluster r).r i j → permMatrix (τ r) i j = 0 := fun r i j hnot ↦ by
    by_cases hj : j = τ r i
    · subst hj
      exact absurd (Relation.EqvGen.symm (τ r i) i
        (Relation.EqvGen.rel (τ r i) i (hτ_near r i))) hnot
    · simp [permMatrix, hj]
  have hW_ex : ∀ r : Fin M, ∃ W : C(unitInterval, Matrix.unitaryGroup (Fin L) ℂ),
      W 0 = 1 ∧ W 1 = ⟨permMatrix (τ r), permMatrix_mem_unitary (τ r)⟩ ∧
      ∀ (t : unitInterval) (i j : Fin L), ¬ (sCluster r).r i j → (W t).1 i j = 0 := fun r ↦
    exists_path_unitary_respecting_eqv (sCluster r)
      (permMatrix_mem_unitary (τ r)) (hQ_resp r)
  choose Wstep hW0 hW1 hW_resp using hW_ex
  let Pr (r : Fin M) : Matrix.unitaryGroup (Fin L) ℂ :=
    ⟨permMatrix (σ r.castSucc), permMatrix_mem_unitary _⟩
  let Λstep : Fin M → C(unitInterval, Matrix.unitaryGroup (Fin L) ℂ) := fun r ↦
    ⟨fun t ↦ Pr r * Wstep r t, continuous_const.mul (Wstep r).continuous⟩
  have hΛ_glue : ∀ (r : Fin M) (hr : r.val + 1 < M), Λstep r 1 = Λstep ⟨r.val + 1, hr⟩ 0 := by
    intro r hr; apply Subtype.ext
    change permMatrix (σ r.castSucc) * (Wstep r 1).1 =
      permMatrix (σ (⟨r.val + 1, hr⟩ : Fin M).castSucc) * (Wstep ⟨r.val + 1, hr⟩ 0).1
    have h1 : (Wstep r 1).1 = permMatrix (τ r) := congrArg Subtype.val (hW1 r)
    have h0 : (Wstep ⟨r.val + 1, hr⟩ 0).1 = 1 := congrArg Subtype.val (hW0 ⟨r.val + 1, hr⟩)
    rw [h1, h0, Matrix.mul_one, show permMatrix (τ r) = permMatrix (σ r.succ * (σ r.castSucc)⁻¹)
        from rfl,
      ← conjTranspose_permMatrix_mul_permMatrix, ← Matrix.mul_assoc,
      Matrix.mem_unitaryGroup_iff.mp (permMatrix_mem_unitary _), Matrix.one_mul,
      show r.succ = (⟨r.val + 1, hr⟩ : Fin M).castSucc from Fin.ext rfl]
  obtain ⟨Λpath, hΛpath⟩ := glue_continuous_unitInterval (by omega : 1 ≤ M) Λstep hΛ_glue
  let Λmat : C(unitInterval, CStarMatrix (Fin L) (Fin L) ℂ) :=
    ⟨fun t ↦ CStarMatrix.ofMatrix (Λpath t).1,
      (CStarMatrix.ofMatrixL (m := Fin L) (n := Fin L) (A := ℂ)).continuous.comp
        (continuous_subtype_val.comp Λpath.continuous)⟩
  let Λu : unitary C(unitInterval, CStarMatrix (Fin L) (Fin L) ℂ) :=
    ⟨Λmat, by
      rw [Unitary.mem_iff]
      exact ⟨ContinuousMap.ext fun t ↦
        CStarMatrix.ofMatrix.symm.injective (Matrix.mem_unitaryGroup_iff'.mp (Λpath t).2),
        ContinuousMap.ext fun t ↦
        CStarMatrix.ofMatrix.symm.injective (Matrix.mem_unitaryGroup_iff.mp (Λpath t).2)⟩⟩
  let Λ : unitary (CStarMatrix (Fin L) (Fin L) C(unitInterval, ℂ)) :=
    Unitary.mapStarAlgHom (matrixContinuousEquiv unitInterval L).symm.toStarAlgHom Λu
  refine ⟨Λ, lt_of_le_of_lt ((norm_le_iff_forall_evalMatrix _ (by linarith)).mpr fun t ↦ ?_)
    (by linarith : ε / 2 < ε)⟩
  have hΛ_ev : evalMatrix (Λ : _) t = (Λpath t).1 := by
    ext i j; rw [evalMatrix_apply]; exact matrixContinuousEquiv_symm_apply Λmat i j t
  have hdiag_ev : ∀ c : Fin L → C(unitInterval, Circle),
      evalMatrix (diagUnitary (fun i ↦ circleToUnitaryFun (c i)) : _) t =
        Matrix.diagonal (fun i ↦ circleCoe (c i t)) := fun c ↦ by
    ext i j; simp only [evalMatrix_apply, diagUnitary_apply, Matrix.diagonal_apply]
    split_ifs <;> [exact circleToUnitaryFun_apply (c i) t; rfl]
  rw [evalMatrix_sub, evalMatrix_mul, evalMatrix_mul, evalMatrix_star,
    ← Matrix.star_eq_conjTranspose, hΛ_ev, hdiag_ev a, hdiag_ev b]
  obtain ⟨r, hr_lo, hr_hi, hΛ_eq⟩ := hΛpath t
  let tr : unitInterval := trOf r
  have hdist_t_tr : dist t tr < δ := by
    change |(t : ℝ) - (r.val : ℝ) / M| < δ
    rw [abs_of_nonneg (sub_nonneg.mpr hr_lo)]
    have hdiff : ((r.val + 1 : ℕ) : ℝ) / M - (r.val : ℝ) / M = 1 / M := by push_cast; ring
    exact lt_of_le_of_lt (by linarith) hinv_lt_δ
  have hF_dist : dist (F t) (F tr) < η := hδ hdist_t_tr
  have hB_near : ‖CStarMatrix.ofMatrix (Matrix.diagonal (fun i ↦ circleCoe (b i t)) -
      Matrix.diagonal (fun i ↦ circleCoe (b i tr)))‖ ≤ η := by
    rw [Matrix.diagonal_sub]
    refine norm_cstarMatrix_diagonal_le _ hη_pos.le fun i ↦ ?_
    simpa [F, Complex.dist_eq] using
      ((dist_le_pi_dist (F t).2 (F tr).2 i).trans_lt
        (lt_of_le_of_lt (le_max_right _ _) hF_dist)).le
  have hA_near : ‖CStarMatrix.ofMatrix (Matrix.diagonal (fun i ↦ circleCoe (a i tr)) -
      Matrix.diagonal (fun i ↦ circleCoe (a i t)))‖ ≤ η := by
    rw [Matrix.diagonal_sub]
    refine norm_cstarMatrix_diagonal_le _ hη_pos.le fun i ↦ ?_
    rw [norm_sub_rev]
    simpa [F, Complex.dist_eq] using
      ((dist_le_pi_dist (F t).1 (F tr).1 i).trans_lt
        (lt_of_le_of_lt (le_max_left _ _) hF_dist)).le
  let W_u := Wstep r (Set.projIcc 0 1 zero_le_one ((M : ℝ) * (t : ℝ) - r.val))
  have hΛ_fac : (Λpath t).1 = (Pr r).1 * W_u.1 := congrArg Subtype.val hΛ_eq
  let B₀ : Matrix (Fin L) (Fin L) ℂ :=
    Matrix.diagonal (fun i ↦ circleCoe (b (Quotient.mk (sCluster r) i).out tr))
  have hW_conj_B₀ : W_u.1 * B₀ * star W_u.1 = B₀ := by
    have hcomm : W_u.1 * B₀ = B₀ * W_u.1 := by
      ext i j; simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, B₀]
      by_cases hij : (sCluster r).r i j
      · rw [Quotient.sound hij, mul_comm]
      · rw [hW_resp r _ i j hij, zero_mul, mul_zero]
    rw [hcomm, Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp W_u.2, Matrix.mul_one]
  have hB₀_near : ‖CStarMatrix.ofMatrix (Matrix.diagonal (fun i ↦ circleCoe (b i tr)) - B₀)‖ ≤
      2 * (L : ℝ) * η := by
    dsimp only [B₀]; rw [Matrix.diagonal_sub]
    refine norm_cstarMatrix_diagonal_le _ (by positivity) fun i ↦ ?_
    have hle := norm_sub_le_of_eqvGen (fun j ↦ circleCoe (b j tr)) (by positivity)
      (Quotient.exact (Quotient.out_eq (Quotient.mk (sCluster r) i)).symm)
    linarith
  have hPr_conj : (Pr r).1 * Matrix.diagonal (fun i ↦ circleCoe (b i tr)) * star (Pr r).1 =
      Matrix.diagonal (fun i ↦ circleCoe (a i tr)) := by
    rw [permMatrix_mul_diagonal_mul_star]; congr 1; funext i
    exact congrArg circleCoe (hσ r.castSucc i)
  let Bt := CStarMatrix.ofMatrix (Matrix.diagonal (fun i ↦ circleCoe (b i t)))
  let Btr := CStarMatrix.ofMatrix (Matrix.diagonal (fun i ↦ circleCoe (b i tr)))
  let B0c := CStarMatrix.ofMatrix B₀
  let Atr := CStarMatrix.ofMatrix (Matrix.diagonal (fun i ↦ circleCoe (a i tr)))
  let At := CStarMatrix.ofMatrix (Matrix.diagonal (fun i ↦ circleCoe (a i t)))
  let Λm := CStarMatrix.ofMatrix (Λpath t).1
  let Prm := CStarMatrix.ofMatrix (Pr r).1; let Wm := CStarMatrix.ofMatrix W_u.1
  have h1 : ‖Λm * (Bt - Btr) * star Λm‖ ≤ η :=
    (norm_ofMatrix_unitary_conj (Λpath t) _).trans_le hB_near
  have h2 : ‖Wm * Btr * star Wm - Btr‖ ≤ 4 * (L : ℝ) * η := by
    have hB0_fix : Wm * B0c * star Wm = B0c := CStarMatrix.ofMatrix.symm.injective hW_conj_B₀
    have heq : Wm * Btr * star Wm - Btr = Wm * (Btr - B0c) * star Wm - (Btr - B0c) := by
      rw [mul_sub, sub_mul, hB0_fix]; abel
    have hB0_eq : Btr - B0c =
        CStarMatrix.ofMatrix (Matrix.diagonal (fun i ↦ circleCoe (b i tr)) - B₀) :=
      CStarMatrix.ext fun _ _ ↦ rfl
    rw [heq]
    have htri := (norm_sub_le (Wm * (Btr - B0c) * star Wm) (Btr - B0c)).trans_eq
      (by rw [norm_ofMatrix_unitary_conj W_u, hB0_eq])
    linarith [hB₀_near]
  have h3 : ‖Prm * (Wm * Btr * star Wm - Btr) * star Prm‖ ≤ 4 * (L : ℝ) * η :=
    (norm_ofMatrix_unitary_conj (Pr r) _).trans_le h2
  have h4 : ‖Atr - At‖ ≤ η := by simpa [Atr, At, map_sub] using hA_near
  have hdecomp : CStarMatrix.ofMatrix ((Λpath t).1 * Matrix.diagonal (fun i ↦ circleCoe (b i t)) *
        star (Λpath t).1 - Matrix.diagonal (fun i ↦ circleCoe (a i t))) =
      Λm * (Bt - Btr) * star Λm + Prm * (Wm * Btr * star Wm - Btr) * star Prm + (Atr - At) := by
    apply CStarMatrix.ofMatrix.symm.injective
    change (Λpath t).1 * Matrix.diagonal (fun i ↦ circleCoe (b i t)) * star (Λpath t).1 -
        Matrix.diagonal (fun i ↦ circleCoe (a i t)) =
      (Λpath t).1 * (Matrix.diagonal (fun i ↦ circleCoe (b i t)) -
        Matrix.diagonal (fun i ↦ circleCoe (b i tr))) * star (Λpath t).1 +
      (Pr r).1 * (W_u.1 * Matrix.diagonal (fun i ↦ circleCoe (b i tr)) * star W_u.1 -
        Matrix.diagonal (fun i ↦ circleCoe (b i tr))) * star (Pr r).1 +
      (Matrix.diagonal (fun i ↦ circleCoe (a i tr)) - Matrix.diagonal (fun i ↦ circleCoe (a i t)))
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, hPr_conj]
    conv_lhs => rw [hΛ_fac]
    conv_rhs => arg 1; arg 1; arg 1; rw [hΛ_fac]
    conv_rhs => arg 1; arg 1; arg 2; rw [hΛ_fac]
    simp only [StarMul.star_mul, Matrix.mul_assoc]; abel
  rw [hdecomp]
  have htri : ‖Λm * (Bt - Btr) * star Λm + Prm * (Wm * Btr * star Wm - Btr) * star Prm +
      (Atr - At)‖ ≤ ‖Λm * (Bt - Btr) * star Λm‖ +
        ‖Prm * (Wm * Btr * star Wm - Btr) * star Prm‖ + ‖Atr - At‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have htot : η + 4 * (L : ℝ) * η + η = ε / 2 := by
    dsimp only [η]
    have hden : 4 * (L : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  linarith [htri, h1, h3, h4, htot]

/-- Corollary of `thomsen_diag_approx_unitary_equiv` directly taking tuples of scalar unitaries
`a b : Fin L → unitary C(unitInterval, ℂ)` with identical pointwise unordered spectra. -/
theorem thomsen_diag_approx_unitary_equiv_unitary {L : ℕ}
    (a b : Fin L → unitary C(unitInterval, ℂ))
    (hspec : ∀ t : unitInterval,
      Sym.ofFn (fun i ↦ (a i : C(unitInterval, ℂ)) t) =
        Sym.ofFn (fun i ↦ (b i : C(unitInterval, ℂ)) t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : unitary (CStarMatrix (Fin L) (Fin L) C(unitInterval, ℂ)),
      ‖(Λ : CStarMatrix (Fin L) (Fin L) C(unitInterval, ℂ)) *
          (diagUnitary b : CStarMatrix (Fin L) (Fin L) C(unitInterval, ℂ)) *
          star (Λ : CStarMatrix (Fin L) (Fin L) C(unitInterval, ℂ)) -
        (diagUnitary a : CStarMatrix (Fin L) (Fin L) C(unitInterval, ℂ))‖ < ε := by
  have hspec' : ∀ t : unitInterval,
      Sym.ofFn (fun i ↦ unitaryFunToCircle (a i) t) =
        Sym.ofFn (fun i ↦ unitaryFunToCircle (b i) t) := fun t ↦ by
    have hcoe : Function.Injective circleCoe := fun _ _ h ↦ Circle.coe_injective h
    refine Sym.map_injective hcoe L ?_
    rw [Sym.map_ofFn, Sym.map_ofFn]
    simpa [circleCoe, Function.comp_def, unitaryFunToCircle_apply] using hspec t
  obtain ⟨Λ, hΛ⟩ :=
    thomsen_diag_approx_unitary_equiv (fun i ↦ unitaryFunToCircle (a i))
      (fun i ↦ unitaryFunToCircle (b i)) hspec' hε
  refine ⟨Λ, ?_⟩
  simpa [circleToUnitaryFun_unitaryFunToCircle] using hΛ

end ThomsenDiagonal

/-! ### Section 4: Closure of the Unitary Commutator Subgroup $CU(A)$ (`main.tex:525`) -/

section CommutatorClosure

/-- **Determinant obstruction** (`main.tex:525`): every unitary in the norm-closed unitary
commutator subgroup `CStarAlgebra.unitaryCommutatorClosure (CStarMatrix (Fin n) (Fin n) C(X, ℂ))`
has pointwise determinant identically equal to `1`. -/
theorem detMap_eq_one_of_mem_unitaryCommutatorClosure {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {n : ℕ} {u : unitary (CStarMatrix (Fin n) (Fin n) C(X, ℂ))}
    (hu : u ∈ CStarAlgebra.unitaryCommutatorClosure (CStarMatrix (Fin n) (Fin n) C(X, ℂ)))
    (t : X) : detMap u t = 1 := by
  rw [CStarAlgebra.unitaryCommutatorClosure_def] at hu
  let φ : unitary (CStarMatrix (Fin n) (Fin n) C(X, ℂ)) →* Circle :=
    { toFun := fun v ↦ detMap v t
      map_one' := detMap_one t
      map_mul' := fun v w ↦ detMap_mul v w t }
  have hφ_cont : Continuous φ := by
    refine continuous_induced_rng.mpr (Continuous.congr (Continuous.matrix_det
      (continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_eval_const t).comp
        (((continuous_apply j).comp ((continuous_apply i).comp
          (CStarMatrix.ofMatrixL (m := Fin n) (n := Fin n) (A := C(X, ℂ))).symm.continuous)).comp
          continuous_subtype_val))) fun v ↦ ?_)
    exact (congrArg Matrix.det (Matrix.ext fun i j ↦ (evalMatrix_apply v.1 t i j).symm)).trans
      (detMap_apply v t).symm
  have hcomm_sub : (commutator (unitary (CStarMatrix (Fin n) (Fin n) C(X, ℂ))) :
      Set (unitary (CStarMatrix (Fin n) (Fin n) C(X, ℂ)))) ⊆ φ ⁻¹' {(1 : Circle)} := fun v hv ↦ by
    change φ v = 1
    have hker : commutator (unitary (CStarMatrix (Fin n) (Fin n) C(X, ℂ))) ≤ φ.ker := by
      refine Subgroup.commutator_le.mpr fun a _ b _ ↦ ?_
      rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv,
        mul_comm (φ a) (φ b), mul_assoc (φ b), mul_inv_cancel, mul_one, mul_inv_cancel]
    exact hker hv
  exact (closure_minimal hcomm_sub (isClosed_singleton.preimage hφ_cont)) hu

private def permUnitary {X : Type*} [TopologicalSpace X] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    unitary (CStarMatrix (Fin n) (Fin n) C(X, ℂ)) :=
  ⟨CStarMatrix.ofMatrix (Matrix.of fun i j ↦ if j = σ i then 1 else 0), by
    rw [Unitary.mem_iff]
    constructor <;> refine CStarMatrix.ext fun i j ↦ ?_ <;>
      simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply,
        Matrix.of_apply, CStarMatrix.one_apply]
    · by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single (σ⁻¹ i)
          (fun k _ hk ↦ by simp [show i ≠ σ k from fun h ↦ hk (σ.eq_symm_apply.mpr h.symm)])
          (by simp)]; simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hij h).elim)]
        exact Finset.sum_eq_zero fun k _ ↦ by
          by_cases hik : i = σ k <;> [simp [show j ≠ σ k from fun h ↦ hij (hik.trans h.symm)];
            simp [hik]]
    · by_cases hij : i = j
      · subst hij; rw [Finset.sum_eq_single (σ i) (fun k _ hk ↦ by simp [hk]) (by simp)]; simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hij h).elim)]
        exact Finset.sum_eq_zero fun k _ ↦ by
          by_cases hki : k = σ i
          · subst hki; simp [show σ i ≠ σ j from fun h ↦ hij (σ.injective h)]
          · simp [hki]⟩

private lemma permUnitary_conj_diagUnitary {X : Type*} [TopologicalSpace X] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (d : Fin n → unitary C(X, ℂ)) :
    permUnitary σ * diagUnitary d * (permUnitary σ)⁻¹ = diagUnitary (d ∘ σ) := by
  apply Subtype.ext; refine CStarMatrix.ext fun i j ↦ ?_
  rw [← Unitary.star_eq_inv, Submonoid.coe_mul, Submonoid.coe_mul, Unitary.coe_star]
  simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, permUnitary, diagUnitary_apply,
    CStarMatrix.ofMatrix_apply, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (σ j) (fun k _ hk ↦ by simp [hk]) (by simp),
    Finset.sum_eq_single (σ j) (fun k _ hk ↦ by simp [hk]) (by simp)]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, show σ j ≠ σ i from fun h ↦ hij (σ.injective h).symm]

private lemma diagUnitary_mul {X : Type*} [TopologicalSpace X] {n : ℕ}
    (d₁ d₂ : Fin n → unitary C(X, ℂ)) :
    diagUnitary d₁ * diagUnitary d₂ = diagUnitary (fun i ↦ d₁ i * d₂ i) := by
  apply Subtype.ext; apply CStarMatrix.ext; intro i j
  rw [Submonoid.coe_mul, CStarMatrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [diagUnitary_apply, hk]) (by simp)]
    simp [diagUnitary_apply]
  · simp only [diagUnitary_apply, hij, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases hik : i = k
      · subst hik; simp [hij]
      · simp [hik]

private lemma diagUnitary_inv {X : Type*} [TopologicalSpace X] {n : ℕ}
    (d : Fin n → unitary C(X, ℂ)) :
    (diagUnitary d)⁻¹ = diagUnitary (fun i ↦ (d i)⁻¹) := by
  rw [inv_eq_iff_mul_eq_one, diagUnitary_mul]; ext i j x
  by_cases hij : i = j <;> simp [diagUnitary_apply, hij]

private lemma diagPair_mem_commutator {X : Type*} [TopologicalSpace X] {n : ℕ}
    (z : unitary C(X, ℂ)) {i j : Fin n} (hij : i ≠ j) :
    diagUnitary (fun k ↦ if k = i then z else if k = j then z⁻¹ else 1) ∈
      commutator (unitary (CStarMatrix (Fin n) (Fin n) C(X, ℂ))) := by
  let u : unitary (CStarMatrix (Fin n) (Fin n) C(X, ℂ)) :=
    diagUnitary (fun k ↦ if k = i then z else 1)
  let w : unitary (CStarMatrix (Fin n) (Fin n) C(X, ℂ)) := permUnitary (Equiv.swap i j)
  have hconj : w * u⁻¹ * w⁻¹ = diagUnitary (fun k ↦ if k = j then z⁻¹ else 1) := by
    have hu_inv : u⁻¹ = diagUnitary (fun k ↦ if k = i then z⁻¹ else 1) := by
      simp only [u, diagUnitary_inv]; congr 1; funext k; split_ifs <;> simp
    rw [hu_inv, permUnitary_conj_diagUnitary]; congr 1; funext k; simp only [Function.comp_apply]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hne : Equiv.swap i j k ≠ i :=
        fun h ↦ hkj (by simpa using congrArg (Equiv.swap i j) h)
      simp [hkj, hne]
  have hprod : u * (w * u⁻¹ * w⁻¹) =
      diagUnitary (fun k ↦ if k = i then z else if k = j then z⁻¹ else 1) := by
    rw [hconj, diagUnitary_mul]; congr 1; funext k
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hij.symm]
      · simp [hki, hkj]
  rw [← hprod, ← mul_assoc, ← mul_assoc]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top w)

/-- Every diagonal matrix in $U(M_n(C(X, \mathbb{C})))$ whose diagonal entries multiply to `1`
lies in the algebraic commutator subgroup `[U(M_n(C(X, ℂ))), U(M_n(C(X, ℂ)))]`. -/
theorem diagUnitary_mem_commutator_of_prod_eq_one {X : Type*} [TopologicalSpace X] {n : ℕ}
    (d : Fin n → unitary C(X, ℂ)) (hd : ∏ i : Fin n, d i = 1) :
    diagUnitary d ∈ commutator (unitary (CStarMatrix (Fin n) (Fin n) C(X, ℂ))) := by
  have hcomm_scalar : ∀ u v : unitary C(X, ℂ), u * v = v * u := fun u v ↦ by
    ext t; exact mul_comm ((u : C(X, ℂ)) t) ((v : C(X, ℂ)) t)
  have hrec : ∀ k : ℕ, k < n → ∀ d' : Fin n → unitary C(X, ℂ),
      (∀ i : Fin n, k < i.val → d' i = 1) → (∏ i : Fin n, d' i = 1) →
      diagUnitary d' ∈ commutator (unitary (CStarMatrix (Fin n) (Fin n) C(X, ℂ))) := by
    intro k
    induction k with
    | zero =>
      intro hn d' hd'_tail hd'_prod
      have hd'_one : d' = 1 := funext fun i ↦ by
        rcases eq_or_ne i.val 0 with hi0 | hi0
        · rw [show i = ⟨0, hn⟩ from Fin.ext hi0]
          have htail : ∏ j ∈ Finset.univ.erase ⟨0, hn⟩, d' j = 1 :=
            Finset.prod_eq_one fun j hj ↦ hd'_tail j (by
              have : j.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h); omega)
          rwa [← Finset.mul_prod_erase Finset.univ d' (Finset.mem_univ ⟨0, hn⟩), htail,
            mul_one] at hd'_prod
        · exact hd'_tail i (by omega)
      have h1 : diagUnitary d' = 1 := by
        ext i j x; by_cases hij : i = j <;> simp [diagUnitary_apply, hd'_one, hij]
      rw [h1]; exact Subgroup.one_mem _
    | succ k ih =>
      intro hk1 d' hd'_tail hd'_prod
      let i₀ : Fin n := ⟨k + 1, hk1⟩; let j₀ : Fin n := ⟨0, by omega⟩
      have hij : i₀ ≠ j₀ := by simp [i₀, j₀, Fin.ext_iff]
      let d'' : Fin n → unitary C(X, ℂ) := fun i ↦
        if i = j₀ then d' j₀ * d' i₀ else if i = i₀ then 1 else d' i
      have hd''_tail : ∀ i : Fin n, k < i.val → d'' i = 1 := fun i hi ↦ by
        by_cases hij0 : i = j₀
        · subst hij0; exfalso; simp [j₀] at hi
        · by_cases hii0 : i = i₀
          · subst hii0; simp [d'', hij0]
          · simp [d'', hij0, hii0, hd'_tail i
              (by have : i.val ≠ k + 1 := fun h ↦ hii0 (Fin.ext h); omega)]
      have hd''_prod : ∏ i : Fin n, d'' i = 1 := by
        rw [← Finset.mul_prod_erase Finset.univ d'' (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase (Finset.univ.erase j₀) d''
            (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i₀⟩)]
        rw [← Finset.mul_prod_erase Finset.univ d' (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase (Finset.univ.erase j₀) d'
            (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i₀⟩)] at hd'_prod
        have hd''_j₀ : d'' j₀ = d' j₀ * d' i₀ := by simp [d'']
        have hd''_i₀ : d'' i₀ = 1 := by simp [d'', hij]
        have hrest : ∏ i ∈ (Finset.univ.erase j₀).erase i₀, d'' i =
            ∏ i ∈ (Finset.univ.erase j₀).erase i₀, d' i := Finset.prod_congr rfl fun i hi ↦ by
          have h1 := (Finset.mem_erase.mp hi).1
          have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [d'', h1, h2]
        rw [hd''_j₀, hd''_i₀, hrest, one_mul, mul_assoc, hd'_prod]
      have hfac : diagUnitary d' =
          diagUnitary (fun i ↦ if i = i₀ then d' i₀ else if i = j₀ then (d' i₀)⁻¹ else 1) *
            diagUnitary d'' := by
        rw [diagUnitary_mul]; congr 1; funext i
        by_cases hii0 : i = i₀
        · subst hii0; simp [d'', hij]
        · by_cases hij0 : i = j₀
          · subst hij0; simp only [d'', ↓reduceIte, hii0]
            rw [hcomm_scalar (d' j₀) (d' i₀), ← mul_assoc, inv_mul_cancel, one_mul]
          · simp [d'', hii0, hij0]
      rw [hfac]
      exact Subgroup.mul_mem _ (diagPair_mem_commutator (d' i₀) hij)
        (ih (by omega) d'' hd''_tail hd''_prod)
  by_cases hn : n = 0
  · subst hn
    have h1 : diagUnitary d = 1 := Subtype.ext (CStarMatrix.ext fun i _ ↦ Fin.elim0 i)
    rw [h1]; exact Subgroup.one_mem _
  · exact hrec (n - 1) (by omega) d (fun i hi ↦ by omega) hd

/-- `ex1Unitary` lies in the norm-closed unitary commutator subgroup of
$M_{10}(C([0,1], \mathbb{C}))$. -/
theorem ex1Unitary_mem_unitaryCommutatorClosure :
    ex1Unitary ∈ CStarAlgebra.unitaryCommutatorClosure
      (CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ)) := by
  let d : Fin 10 → unitary C(unitInterval, ℂ) := fun i ↦
    if i.val = 0 then expLinearUnitary (-2 * Real.pi * (((10 : ℝ) - 1) / (10 : ℝ) - 0))
    else expLinearUnitary (2 * Real.pi * (1 / (10 : ℝ) - 0))
  have hprod : ∏ i : Fin 10, d i = 1 := by
    ext t
    have hdet := congrArg (fun z : Circle ↦ (z : ℂ)) (detMap_ex1Unitary t)
    rw [ex1Unitary_def, diagAffineUnitary_def, detMap_diagUnitary, Circle.coe_one] at hdet
    simpa [d] using hdet
  have heq : ex1Unitary = diagUnitary d := by rw [ex1Unitary_def, diagAffineUnitary_def]; congr 1
  rw [heq]
  exact CStarAlgebra.commutator_subset_unitaryCommutatorClosure _
    (diagUnitary_mem_commutator_of_prod_eq_one d hprod)

/-- The stage-0 embedding of `ex1Unitary` lies in `unitaryCommutatorClosure (ex2Limit x k)`. -/
theorem ex2Embed_ex1Unitary_mem_unitaryCommutatorClosure
    (x : ℕ → unitInterval) (k : ℕ → ℕ) :
    Unitary.mapStarAlgHom (ex2Embed x k 0)
        (Unitary.mapStarAlgHom (ex2ZeroEquiv k).symm.toStarAlgHom ex1Unitary) ∈
      CStarAlgebra.unitaryCommutatorClosure (ex2Limit x k) :=
  CStarAlgebra.map_mem_unitaryCommutatorClosure (ex2Embed x k 0)
    (CStarAlgebra.map_mem_unitaryCommutatorClosure (ex2ZeroEquiv k).symm.toStarAlgHom
      ex1Unitary_mem_unitaryCommutatorClosure)

/-- Each Remark 3.16 unitary `ex2RemarkUnitary k n` lies in the norm-closed unitary commutator
subgroup of `ex2Algebra k (n + 1)`. -/
theorem ex2RemarkUnitary_mem_unitaryCommutatorClosure (k : ℕ → ℕ) (n : ℕ) :
    ex2RemarkUnitary k n ∈ CStarAlgebra.unitaryCommutatorClosure (ex2Algebra k (n + 1)) := by
  let g : Fin (10 ^ k n) → unitary C(unitInterval, ℂ) := fun i ↦
    if i.val = 0 then
      expLinearUnitary (-2 * Real.pi * (((10 ^ k n : ℝ) - 1) / (10 ^ k n : ℝ) - 0))
    else
      expLinearUnitary (2 * Real.pi * (1 / (10 ^ k n : ℝ) - 0))
  let e : Fin (10 ^ k n) × Fin (ex2Size k n) ≃ Fin (ex2Size k (n + 1)) :=
    finProdFinEquiv.trans (finCongr (ex2Size_succ k n).symm)
  let d : Fin (ex2Size k (n + 1)) → unitary C(unitInterval, ℂ) := fun idx ↦ g (e.symm idx).1
  have hprod_g : ∏ i : Fin (10 ^ k n), g i = 1 := by
    ext t
    have hpow : 1 ≤ 10 ^ k n := Nat.one_le_pow (k n) 10 (by omega)
    have hdet := congrArg (fun z : Circle ↦ (z : ℂ)) (detMap_diagAffineUnitary_zero hpow t)
    rw [diagAffineUnitary_def, detMap_diagUnitary, Circle.coe_one] at hdet
    simpa [g] using hdet
  have hprod_d : ∏ idx : Fin (ex2Size k (n + 1)), d idx = 1 := by
    rw [← Fintype.prod_equiv e (fun p ↦ g p.1) d fun p ↦ by simp [d], Fintype.prod_prod_type]
    dsimp only; simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ext t
    let ev : unitary C(unitInterval, ℂ) →* ℂ :=
      { toFun := fun u ↦ (u : C(unitInterval, ℂ)) t, map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    have ht := congrArg ev hprod_g; rw [map_prod, map_one] at ht
    change ev (∏ x : Fin (10 ^ k n), g x ^ ex2Size k n) = ev 1
    rw [map_prod, map_one]; simp_rw [map_pow]; rw [Finset.prod_pow, ht, one_pow]
  have hcomm_flat :
      diagUnitary d ∈
        CStarAlgebra.unitaryCommutatorClosure
          (CStarMatrix (Fin (ex2Size k (n + 1))) (Fin (ex2Size k (n + 1))) C(unitInterval, ℂ)) :=
    CStarAlgebra.commutator_subset_unitaryCommutatorClosure _
      (diagUnitary_mem_commutator_of_prod_eq_one d hprod_d)
  have heq : Unitary.mapStarAlgHom (ex2FlatEquiv k (n + 1)).symm.toStarAlgHom (diagUnitary d) =
      ex2RemarkUnitary k n := by
    apply Subtype.ext; apply (ex2FlatEquiv k (n + 1)).injective
    change ex2FlatEquiv k (n + 1) ((ex2FlatEquiv k (n + 1)).symm (diagUnitary d : _)) =
      ex2FlatEquiv k (n + 1) (ex2RemarkUnitary k n : _)
    rw [StarAlgEquiv.apply_symm_apply]
    refine CStarMatrix.ext fun r s ↦ ?_
    obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective r; obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective s
    have hlhs : (diagUnitary d :
        CStarMatrix (Fin (ex2Size k (n + 1))) (Fin (ex2Size k (n + 1))) C(unitInterval, ℂ))
        (e (i, a)) (e (j, b)) =
        if (i, a) = (j, b) then (g i : C(unitInterval, ℂ)) else 0 := by
      rw [diagUnitary_apply]
      by_cases hij : (i, a) = (j, b)
      · simp [hij, (congrArg Prod.fst hij).symm, d]
      · simp [hij]
    change (diagUnitary d :
        CStarMatrix (Fin (ex2Size k (n + 1))) (Fin (ex2Size k (n + 1))) C(unitInterval, ℂ))
        (e (i, a)) (e (j, b)) =
      ex2FlatEquiv k (n + 1) (ex2RemarkUnitary k n : _)
        (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b))
    rw [hlhs, ex2FlatEquiv_succ_apply, ex2RemarkUnitary_def, ex2RemarkUnitaryEps_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ex2FlatEquiv_ex2ScalarHom, Prod.mk.injEq, true_and]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]; dsimp only [g]; split_ifs <;> rfl
      · simp [hab]
    · simp [hij, map_zero, CStarMatrix.zero_apply]
  rw [← heq]
  exact CStarAlgebra.map_mem_unitaryCommutatorClosure (ex2FlatEquiv k (n + 1)).symm.toStarAlgHom
    hcomm_flat

/-- The inductive-limit image of each Remark 3.16 unitary lies in
`unitaryCommutatorClosure (ex2Limit x k)`. -/
theorem ex2Embed_ex2RemarkUnitary_mem_unitaryCommutatorClosure
    (x : ℕ → unitInterval) (k : ℕ → ℕ) (n : ℕ) :
    Unitary.mapStarAlgHom (ex2Embed x k (n + 1)) (ex2RemarkUnitary k n) ∈
      CStarAlgebra.unitaryCommutatorClosure (ex2Limit x k) :=
  CStarAlgebra.map_mem_unitaryCommutatorClosure (ex2Embed x k (n + 1))
    (ex2RemarkUnitary_mem_unitaryCommutatorClosure k n)

end CommutatorClosure

end Papers.arxiv_1212_6809

end
