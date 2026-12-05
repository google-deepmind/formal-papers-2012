module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingfei Pan, Kun Wang, "About the bound of
   the C* exponential length", arXiv:1212.6809, https://arxiv.org/abs/1212.6809. Public domain
   dedication under CC-PDDC (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.ExponentialLength
public import PaperLib.Analysis.CStarAlgebra.UnitaryComponent
public import PaperLib.Analysis.OperatorAlgebraClassification.SimplePurelyInfinite
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_1212_6809.Defs
public import Papers.arxiv_1212_6809.SimpleInductiveLimit

import PaperLib.Topology.Constructions.Sym.Invariants
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Hom.ContinuousEvalConst
import Papers.arxiv_1212_6809.CircleLength
import Papers.arxiv_1212_6809.EigenvalueLifting
import Papers.arxiv_1212_6809.PathApproximation
import Papers.arxiv_1212_6809.SpectralVariation
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Simple Inductive-Limit Counterexamples to $\mathrm{cel} \le \pi$ (`arXiv:1212.6809`)

Formalizes Theorem `\label{th2}`, Corollary `\label{co3}`, and Remark 3.16 of
Qingfei Pan and Kun Wang, *About the bound of the $C^*$ exponential length* (`arXiv:1212.6809`),
together with the existence of unital simple $C^*$-algebras containing norm-closed unitary
commutators of exponential length arbitrarily close to $2\pi$.

## Main declarations

- `theorem_th2`: stage-$n$ exponential length lower bound
  `2 * Real.pi * (9 / 10 - ε) - 5 * ε ≤ cel(φ_{0, n}(u_ε))` (Theorem `\label{th2}`).
- `corollary_co3`: commutator membership and inductive-limit lower bound
  `2 * Real.pi * (9 / 10) ≤ cel(φ_{0, ∞}(u))` (Corollary `\label{co3}`).
- `ex2RemarkUnitary_mem_pathComponentOne`: `ex2RemarkUnitary k i ∈ U₀(ex2Algebra k (i + 1))`.
- `remark_3_16`: existence of stages `i` whose Remark 3.16 unitary maps into `CU(A)` with
  `2 * Real.pi - ε ≤ 2 * Real.pi * ((10 ^ k i - 1) / 10 ^ k i) ≤ cel(φ_{i+1, ∞}(u))`.
- `exists_simpleCStarAlgebra_commutator_expLength_ge_two_pi_sub`: for every `ε > 0`, there is
  a unital simple $C^*$-algebra `A` and `u ∈ CU(A) ∩ U₀(A)` with `2 * Real.pi - ε ≤ cel(u)`.

## Source correspondence

`main.tex` (`arXiv:1212.6809`, lines 444--542):
- Section 3, Theorem `\label{th2}` (lines 444--520): `theorem_th2`.
- Section 3, Corollary `\label{co3}` (lines 523--530): `corollary_co3`.
- Section 3, Remark 3.16 (lines 532--542): `ex2RemarkUnitary_mem_pathComponentOne`,
  `remark_3_16`, `exists_simpleCStarAlgebra_commutator_expLength_ge_two_pi_sub`.
-/

public section
noncomputable section

open Filter Metric Topology
open scoped CStarAlgebra ComplexOrder ENNReal unitInterval

namespace Papers.arxiv_1212_6809

/-! ### Section 1: Phase Utilities, Norm Bounds, and Equivalence Invariance -/

section PhaseUtilities

private def phaseFun (p : ℝ × ℝ) (t : unitInterval) : ℝ :=
  p.1 * (t : ℝ) + p.2

private def phaseFunC (p : ℝ × ℝ) : C(unitInterval, ℝ) where
  toFun := phaseFun p
  continuous_toFun := (continuous_const.mul continuous_subtype_val).add continuous_const

@[simp]
private lemma phaseFunC_apply (p : ℝ × ℝ) (t : unitInterval) :
    phaseFunC p t = phaseFun p t := rfl

private def phaseSelfAdjoint (g : C(unitInterval, ℝ)) : selfAdjoint C(unitInterval, ℂ) :=
  ⟨{ toFun := fun t ↦ (((2 * Real.pi * g t : ℝ) : ℂ))
     continuous_toFun :=
       Complex.continuous_ofReal.comp (continuous_const.mul g.continuous) },
   by rw [selfAdjoint.mem_iff]; ext t; simp⟩

@[simp]
private lemma phaseSelfAdjoint_apply (g : C(unitInterval, ℝ)) (t : unitInterval) :
    (phaseSelfAdjoint g : C(unitInterval, ℂ)) t = (((2 * Real.pi * g t : ℝ) : ℂ)) := rfl

private def phaseUnitary (g : C(unitInterval, ℝ)) : unitary C(unitInterval, ℂ) :=
  selfAdjoint.expUnitary (phaseSelfAdjoint g)

private lemma phaseUnitary_apply (g : C(unitInterval, ℝ)) (t : unitInterval) :
    (phaseUnitary g : C(unitInterval, ℂ)) t =
      Complex.exp (Complex.I * ((2 * Real.pi * g t : ℝ) : ℂ)) := by
  have heval :
      ((selfAdjoint.expUnitary (phaseSelfAdjoint g) : C(unitInterval, ℂ)) t) =
        NormedSpace.exp (Complex.I • ((phaseSelfAdjoint g : C(unitInterval, ℂ)) t)) := by
    let ev : C(unitInterval, ℂ) →⋆ₐ[ℂ] ℂ := ContinuousMap.evalStarAlgHom ℂ ℂ t
    have hcont : Continuous ev := continuous_eval_const t
    let +nondep : NormedAlgebra ℚ C(unitInterval, ℂ) := .restrictScalars ℚ ℂ _
    have h := NormedSpace.map_exp ev hcont (Complex.I • (phaseSelfAdjoint g : _))
    simpa [ev, selfAdjoint.expUnitary] using h
  rw [phaseUnitary, heval, phaseSelfAdjoint_apply, Complex.exp_eq_exp_ℂ, smul_eq_mul]

private lemma phaseUnitary_eq_circleExp (g : C(unitInterval, ℝ)) (t : unitInterval) :
    (phaseUnitary g : C(unitInterval, ℂ)) t = (Circle.exp (2 * Real.pi * g t) : ℂ) := by
  rw [phaseUnitary_apply, Circle.coe_exp, mul_comm Complex.I]

private lemma phaseUnitary_phaseFunC_zero (c : ℝ) :
    phaseUnitary (phaseFunC (c, 0)) = expLinearUnitary (2 * Real.pi * c) := by
  ext t
  rw [phaseUnitary_apply, expLinearUnitary_apply, phaseFunC_apply, phaseFun, add_zero]
  congr 1; push_cast; ring

private lemma phaseUnitary_const_eq (c : ℝ) (t : unitInterval) :
    (phaseUnitary (phaseFunC (0, c)) : C(unitInterval, ℂ)) t =
      Complex.exp (Complex.I * ((2 * Real.pi * c : ℝ) : ℂ)) := by
  rw [phaseUnitary_apply, phaseFunC_apply, phaseFun, zero_mul, zero_add]

private lemma norm_circleExp_sub_le (a b : ℝ) :
    ‖(Circle.exp a : ℂ) - (Circle.exp b : ℂ)‖ ≤ |a - b| := by
  let f : ℝ → ℂ := fun s ↦ NormedSpace.exp (s • Complex.I)
  have hf_eq : ∀ s : ℝ, f s = (Circle.exp s : ℂ) := fun s ↦ by
    simp [f, Circle.coe_exp, Complex.exp_eq_exp_ℂ]
  have hderiv : ∀ s ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt f (f s * Complex.I) Set.univ s := fun s _ ↦
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) Complex.I s).hasDerivWithinAt
  have hbound : ∀ s ∈ (Set.univ : Set ℝ), ‖f s * Complex.I‖ ≤ 1 := fun s _ ↦ by
    rw [norm_mul, hf_eq s, Circle.norm_coe, Complex.norm_I, mul_one]
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (Set.mem_univ b) (Set.mem_univ a)
  rw [hf_eq a, hf_eq b, Real.norm_eq_abs, one_mul] at hmvt
  exact hmvt

private lemma norm_expLinearUnitary_sub_le (α β : ℝ) (t : unitInterval) :
    ‖(expLinearUnitary α : C(unitInterval, ℂ)) t -
        (expLinearUnitary β : C(unitInterval, ℂ)) t‖ ≤ |α - β| := by
  have hce : ∀ c : ℝ, (expLinearUnitary c : C(unitInterval, ℂ)) t =
      (Circle.exp ((t : ℝ) * c) : ℂ) := fun c ↦ by
    rw [expLinearUnitary_apply, Circle.coe_exp]
    congr 1; push_cast; ring
  rw [hce α, hce β]
  refine (norm_circleExp_sub_le _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg t.2.1]
  exact mul_le_of_le_one_left (abs_nonneg _) t.2.2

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

private lemma norm_diagUnitary_sub_le {L : ℕ} (d₁ d₂ : Fin L → unitary C(unitInterval, ℂ))
    {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ (i : Fin L) (t : unitInterval),
      ‖(d₁ i : C(unitInterval, ℂ)) t - (d₂ i : C(unitInterval, ℂ)) t‖ ≤ C) :
    ‖(diagUnitary d₁ : CStarMatrix (Fin L) (Fin L) C(unitInterval, ℂ)) -
        (diagUnitary d₂ : _)‖ ≤ C := by
  rw [norm_le_iff_forall_evalMatrix _ hC]
  intro t
  have hev : ∀ d : Fin L → unitary C(unitInterval, ℂ),
      evalMatrix (diagUnitary d : _) t =
        Matrix.diagonal fun i ↦ (d i : C(unitInterval, ℂ)) t := fun d ↦ by
    ext i j
    by_cases hij : i = j <;> simp [evalMatrix_apply, diagUnitary_apply, Matrix.diagonal, hij]
  rw [evalMatrix_sub, hev d₁, hev d₂, Matrix.diagonal_sub]
  exact norm_cstarMatrix_diagonal_le _ hC fun i ↦ hd i t

private lemma expLength_map_starAlgEquiv {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) (u : Subgroup.pathComponentOne (unitary A)) :
    CStarAlgebra.expLength
        ⟨Unitary.mapStarAlgHom e.toStarAlgHom u.1,
          Unitary.mapStarAlgHom_mem_pathComponentOne _ u.2⟩ =
      CStarAlgebra.expLength u := by
  refine le_antisymm (CStarAlgebra.expLength_map_le e.toStarAlgHom u) ?_
  have h := CStarAlgebra.expLength_map_le e.symm.toStarAlgHom
    ⟨Unitary.mapStarAlgHom e.toStarAlgHom u.1,
      Unitary.mapStarAlgHom_mem_pathComponentOne _ u.2⟩
  have heq :
      (⟨Unitary.mapStarAlgHom e.symm.toStarAlgHom
          (Unitary.mapStarAlgHom e.toStarAlgHom u.1),
        Unitary.mapStarAlgHom_mem_pathComponentOne _
          (Unitary.mapStarAlgHom_mem_pathComponentOne _ u.2)⟩ :
          Subgroup.pathComponentOne (unitary A)) = u :=
    Subtype.ext (Subtype.ext (e.symm_apply_apply u.1))
  rwa [heq] at h

private lemma norm_unitary_conj_sub {A : Type*} [CStarAlgebra A] (w u v : unitary A) :
    ‖((w * u * star w : unitary A) : A) - ((w * v * star w : unitary A) : A)‖ =
      ‖(u : A) - (v : A)‖ := by
  have heq :
      ((w * u * star w : unitary A) : A) - ((w * v * star w : unitary A) : A) =
        (w : A) * ((u : A) - (v : A)) * (star w : unitary A) := by
    simp [mul_sub, sub_mul]
  rw [heq, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

private lemma lo_lt_zero_of_lt {m : ℕ} (hm : 2 ≤ m) {η : ℝ}
    (hη_lt : η < 1 / (2 * (m : ℝ))) :
    -(((m : ℝ) - 1) / (m : ℝ) - η) < 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hhalf : (1 / 2 : ℝ) ≤ ((m : ℝ) - 1) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]; linarith
  have hη_quarter : η < 1 / 4 :=
    hη_lt.trans_le (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
  linarith

private lemma expLength_seqConnect_perturb_ge {k : ℕ → ℕ} (x : ℕ → unitInterval)
    {n₀ n : ℕ} (hmn : n₀ ≤ n) {u v : unitary (ex2Algebra k n₀)}
    (hu : u ∈ Subgroup.pathComponentOne (unitary (ex2Algebra k n₀)))
    (hv : v ∈ Subgroup.pathComponentOne (unitary (ex2Algebra k n₀)))
    {d : ℝ} (hd_lt2 : d < 2) (huv : ‖(u : ex2Algebra k n₀) - (v : ex2Algebra k n₀)‖ ≤ d) :
    CStarAlgebra.expLength
        ⟨Unitary.mapStarAlgHom (ex2Connect x k hmn) v,
          Unitary.mapStarAlgHom_mem_pathComponentOne _ hv⟩ - (Real.pi / 2) * d ≤
      CStarAlgebra.expLength
        ⟨Unitary.mapStarAlgHom (CStarAlgebra.seqConnect (ex2StepMap x k) hmn) u,
          Unitary.mapStarAlgHom_mem_pathComponentOne _ hu⟩ := by
  have hnorm :
      ‖((Unitary.mapStarAlgHom (CStarAlgebra.seqConnect (ex2StepMap x k) hmn) u :
          unitary (ex2Algebra k n)) : ex2Algebra k n) -
        ((Unitary.mapStarAlgHom (ex2Connect x k hmn) v :
          unitary (ex2Algebra k n)) : ex2Algebra k n)‖ ≤ d := by
    have h1 :
        (Unitary.mapStarAlgHom (CStarAlgebra.seqConnect (ex2StepMap x k) hmn) u :
          ex2Algebra k n) -
          (Unitary.mapStarAlgHom (ex2Connect x k hmn) v : ex2Algebra k n) =
          CStarAlgebra.seqConnect (ex2StepMap x k) hmn
            ((u : ex2Algebra k n₀) - (v : ex2Algebra k n₀)) := by
      rw [Unitary.coe_mapStarAlgHom, Unitary.coe_mapStarAlgHom, ex2Connect_def, map_sub]
    rw [h1]
    exact (CStarAlgebra.norm_seqConnect_le (ex2StepMap x k) hmn _).trans huv
  have hpert := CStarAlgebra.expLength_sub_le_of_norm_sub_lt_two
    (u := ⟨Unitary.mapStarAlgHom (CStarAlgebra.seqConnect (ex2StepMap x k) hmn) u,
      Unitary.mapStarAlgHom_mem_pathComponentOne _ hu⟩)
    (v := ⟨Unitary.mapStarAlgHom (ex2Connect x k hmn) v,
      Unitary.mapStarAlgHom_mem_pathComponentOne _ hv⟩)
    (hnorm.trans_lt hd_lt2)
  have hpi : (Real.pi / 2) * ‖((Unitary.mapStarAlgHom
      (CStarAlgebra.seqConnect (ex2StepMap x k) hmn) u : unitary (ex2Algebra k n)) :
      ex2Algebra k n) -
      ((Unitary.mapStarAlgHom (ex2Connect x k hmn) v :
        unitary (ex2Algebra k n)) : ex2Algebra k n)‖ ≤ (Real.pi / 2) * d :=
    mul_le_mul_of_nonneg_left hnorm (by positivity)
  linarith

end PhaseUtilities

/-! ### Section 2: Stage-by-Stage Diagonal Phase Induction -/

section StageInduction

private def ex2ProdEquiv (k : ℕ → ℕ) (n : ℕ) :
    Fin (10 ^ k n) × Fin (ex2Size k n) ≃ Fin (ex2Size k (n + 1)) :=
  finProdFinEquiv.trans (finCongr (ex2Size_succ k n).symm)

private lemma ex2FlatEquiv_ex2ProdEquiv (k : ℕ → ℕ) (n : ℕ) (M : ex2Algebra k (n + 1))
    (a b : Fin (10 ^ k n)) (c d : Fin (ex2Size k n)) :
    ex2FlatEquiv k (n + 1) M (ex2ProdEquiv k n (a, c)) (ex2ProdEquiv k n (b, d)) =
      ex2FlatEquiv k n (M a b) c d :=
  ex2FlatEquiv_succ_apply k n M a b c d

private lemma ex2FlatEquiv_diagUnitary_succ {k : ℕ → ℕ} (n : ℕ)
    (M : ex2Algebra k (n + 1))
    (d : Fin (ex2Size k (n + 1)) → unitary C(unitInterval, ℂ))
    (h : ∀ (a b : Fin (10 ^ k n)) (c d' : Fin (ex2Size k n)),
      ex2FlatEquiv k n (M a b) c d' =
        if a = b ∧ c = d' then (d (ex2ProdEquiv k n (a, c)) : C(unitInterval, ℂ)) else 0) :
    ex2FlatEquiv k (n + 1) M =
      (diagUnitary d :
        CStarMatrix (Fin (ex2Size k (n + 1))) (Fin (ex2Size k (n + 1))) C(unitInterval, ℂ)) := by
  refine CStarMatrix.ext fun r s ↦ ?_
  obtain ⟨⟨a, c⟩, rfl⟩ := (ex2ProdEquiv k n).surjective r
  obtain ⟨⟨b, d'⟩, rfl⟩ := (ex2ProdEquiv k n).surjective s
  rw [ex2FlatEquiv_ex2ProdEquiv, diagUnitary_apply, h a b c d']
  by_cases h1 : a = b ∧ c = d'
  · rcases h1 with ⟨rfl, rfl⟩; simp
  · have hne : ex2ProdEquiv k n (a, c) ≠ ex2ProdEquiv k n (b, d') := fun heq ↦ by
      have hp := (ex2ProdEquiv k n).injective heq
      exact h1 ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
    simp [h1, hne]

private lemma stage_phase_induction
    (x : ℕ → unitInterval) {k : ℕ → ℕ} (hk : Ex2ProdHyp k)
    {m : ℕ} (hm : 2 ≤ m) {η : ℝ} (hη_lt : η < 1 / (2 * (m : ℝ)))
    {n₀ n : ℕ} (hmn : n₀ ≤ n) (U : unitary (ex2Algebra k n₀))
    (A₀ : Finset (Fin (ex2Size k n₀))) (hA₀_pos : 0 < A₀.card)
    (hU_flat :
      ex2FlatEquiv k n₀ U.1 =
        (diagUnitary fun r : Fin (ex2Size k n₀) ↦
          phaseUnitary (phaseFunC (if r ∈ A₀ then
            (-(((m : ℝ) - 1) / (m : ℝ) - η), 0)
          else
            (1 / (m : ℝ) - η, 0))) :
          CStarMatrix (Fin (ex2Size k n₀)) (Fin (ex2Size k n₀)) C(unitInterval, ℂ))) :
    ∃ (φ : Fin (ex2Size k n) → ℝ × ℝ) (A N : Finset (Fin (ex2Size k n))),
      A ⊆ N ∧ 0 < A.card ∧
      ex2FlatEquiv k n (ex2Connect x k hmn U.1) =
        (diagUnitary fun r ↦ phaseUnitary (phaseFunC (φ r)) :
          CStarMatrix (Fin (ex2Size k n)) (Fin (ex2Size k n)) C(unitInterval, ℂ)) ∧
      (∀ (r : Fin (ex2Size k n)) (t : unitInterval),
        -(((m : ℝ) - 1) / (m : ℝ) - η) ≤ phaseFun (φ r) t ∧
          phaseFun (φ r) t ≤ 1 / (m : ℝ) - η) ∧
      (∀ r ∈ A, φ r = (-(((m : ℝ) - 1) / (m : ℝ) - η), 0)) ∧
      (∀ r ∉ N, ∀ t : unitInterval, 0 ≤ phaseFun (φ r) t) ∧
      (A.card : ℝ) * ∏ i ∈ Finset.Ico n₀ n, (10 ^ k i : ℝ) =
        (N.card : ℝ) * ∏ i ∈ Finset.Ico n₀ n, ((10 ^ k i : ℝ) - 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let lo : ℝ := -(((m : ℝ) - 1) / (m : ℝ) - η)
  let hi : ℝ := 1 / (m : ℝ) - η
  have hlo_lt_zero : lo < 0 := lo_lt_zero_of_lt hm hη_lt
  have hhi_pos : 0 < hi := by
    have h1 : 1 / (2 * (m : ℝ)) < 1 / (m : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hm_pos]; linarith
    change 0 < 1 / (m : ℝ) - η; linarith
  induction n, hmn using Nat.le_induction with
  | base =>
    let φ₀ : Fin (ex2Size k n₀) → ℝ × ℝ := fun r ↦ if r ∈ A₀ then (lo, 0) else (hi, 0)
    refine ⟨φ₀, A₀, A₀, Finset.Subset.rfl, hA₀_pos, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [ex2Connect_def, CStarAlgebra.seqConnect_refl, φ₀, lo, hi] using hU_flat
    · intro r t
      dsimp only [φ₀, phaseFun]
      split_ifs
      · refine ⟨?_, ?_⟩
        · have : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
          nlinarith [hlo_lt_zero]
        · have : lo * (t : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlo_lt_zero.le t.2.1
          linarith [hhi_pos]
      · refine ⟨?_, ?_⟩
        · have : 0 ≤ hi * (t : ℝ) := mul_nonneg hhi_pos.le t.2.1
          linarith [hlo_lt_zero]
        · have : hi * (t : ℝ) ≤ hi * 1 := mul_le_mul_of_nonneg_left t.2.2 hhi_pos.le
          linarith
    · intro r hr
      simp only [φ₀, hr, ↓reduceIte, lo]
    · intro r hr t
      simp only [φ₀, hr, ↓reduceIte, phaseFun, add_zero]
      exact mul_nonneg hhi_pos.le t.2.1
    · simp
  | @succ n hmn ih =>
    obtain ⟨φ, A, N, hAN, hA_pos, hflat, hbounds, hA_eq, hN_nn, hprod⟩ := ih
    let e : Fin (10 ^ k n) × Fin (ex2Size k n) ≃ Fin (ex2Size k (n + 1)) := ex2ProdEquiv k n
    have hk_one : 1 ≤ k n := one_le_of_ex2ProdHyp hk n
    have hpow_ge : 10 ≤ 10 ^ k n :=
      (show 10 ≤ 10 ^ 1 by decide).trans (Nat.pow_le_pow_right (by decide) hk_one)
    let last : Fin (10 ^ k n) := ⟨10 ^ k n - 1, by omega⟩
    let S_lin : Finset (Fin (10 ^ k n)) := Finset.univ.erase last
    have hS_lin_mem : ∀ i : Fin (10 ^ k n), i ∈ S_lin ↔ i.val + 1 < 10 ^ k n := fun i ↦ by
      simp only [S_lin, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, last]
      omega
    have hS_lin_card : S_lin.card = 10 ^ k n - 1 := by
      simp [S_lin, Finset.card_erase_of_mem (Finset.mem_univ _)]
    let emb : Fin (10 ^ k n) × Fin (ex2Size k n) ↪ Fin (ex2Size k (n + 1)) :=
      ⟨e, e.injective⟩
    let A' : Finset (Fin (ex2Size k (n + 1))) := (S_lin ×ˢ A).map emb
    let N' : Finset (Fin (ex2Size k (n + 1))) := (Finset.univ ×ˢ N).map emb
    let φ' : Fin (ex2Size k (n + 1)) → ℝ × ℝ := fun r ↦
      let p := e.symm r
      if p.1.val + 1 < 10 ^ k n then φ p.2 else (0, phaseFun (φ p.2) (x n))
    refine ⟨φ', A', N', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.map_subset_map.mpr (Finset.product_subset_product (Finset.subset_univ _) hAN)
    · rw [Finset.card_map, Finset.card_product, hS_lin_card]
      exact Nat.mul_pos (by omega) hA_pos
    · have hconn : ex2Connect x k (Nat.le_succ_of_le hmn) U.1 =
          ex2StepMap x k n (ex2Connect x k hmn U.1) := by
        simp only [ex2Connect_def]
        exact congrArg (fun ψ ↦ ψ U.1) (CStarAlgebra.seqConnect_step (ex2StepMap x k) hmn)
      rw [hconn]
      refine ex2FlatEquiv_diagUnitary_succ n _ _ fun a b c d' ↦ ?_
      rw [ex2StepMap_apply]
      by_cases hab : a = b
      · subst hab
        by_cases hlt : a.val + 1 < 10 ^ k n
        · simp only [↓reduceIte, hlt]
          rw [hflat, diagUnitary_apply]
          by_cases hcd : c = d'
          · subst hcd; simp [φ', e, hlt]
          · simp [hcd]
        · simp only [↓reduceIte, hlt]
          by_cases hcd : c = d'
          · subst hcd
            simp only [↓reduceIte, and_self, φ', e, Equiv.symm_apply_apply, hlt]
            ext t
            rw [ex2FlatEquiv_ex2EvalConst, hflat, diagUnitary_apply]
            simp only [↓reduceIte]
            rw [phaseUnitary_apply, phaseFunC_apply, phaseUnitary_const_eq]
          · simp only [hcd, and_false, ↓reduceIte]
            ext t
            rw [ex2FlatEquiv_ex2EvalConst, hflat, diagUnitary_apply]
            simp [hcd]
      · simp [hab, map_zero]
    · intro r t
      obtain ⟨⟨a, c⟩, rfl⟩ := e.surjective r
      dsimp only [φ']; rw [e.symm_apply_apply]
      split_ifs
      · exact hbounds c t
      · simp only [phaseFun, zero_mul, zero_add]; exact hbounds c (x n)
    · intro r hr
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hr
      rw [Finset.mem_product, hS_lin_mem] at hp
      dsimp only [φ', emb, Function.Embedding.coeFn_mk]
      rw [e.symm_apply_apply]; simp [hp.1, hA_eq p.2 hp.2]
    · intro r hr t
      obtain ⟨⟨a, c⟩, rfl⟩ := e.surjective r
      have hc : c ∉ N := fun hcN ↦
        hr (Finset.mem_map.mpr ⟨(a, c), Finset.mem_product.mpr ⟨Finset.mem_univ a, hcN⟩, rfl⟩)
      dsimp only [φ']; rw [e.symm_apply_apply]
      split_ifs
      · exact hN_nn c hc t
      · simpa [phaseFun] using hN_nn c hc (x n)
    · have hA'_card : (A'.card : ℝ) = ((10 ^ k n : ℝ) - 1) * (A.card : ℝ) := by
        rw [Finset.card_map, Finset.card_product, hS_lin_card, Nat.cast_mul,
          Nat.cast_sub (by omega), Nat.cast_one]
        push_cast; rfl
      have hN'_card : (N'.card : ℝ) = (10 ^ k n : ℝ) * (N.card : ℝ) := by
        rw [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]
        push_cast; rfl
      rw [Finset.prod_Ico_succ_top hmn, Finset.prod_Ico_succ_top hmn, hA'_card, hN'_card]
      calc
        ((10 ^ k n : ℝ) - 1) * (A.card : ℝ) *
            ((∏ i ∈ Finset.Ico n₀ n, (10 ^ k i : ℝ)) * (10 ^ k n : ℝ))
          = ((A.card : ℝ) * ∏ i ∈ Finset.Ico n₀ n, (10 ^ k i : ℝ)) *
              (((10 ^ k n : ℝ) - 1) * (10 ^ k n : ℝ)) := by ring
        _ = ((N.card : ℝ) * ∏ i ∈ Finset.Ico n₀ n, ((10 ^ k i : ℝ) - 1)) *
              (((10 ^ k n : ℝ) - 1) * (10 ^ k n : ℝ)) := by rw [hprod]
        _ = (10 ^ k n : ℝ) * (N.card : ℝ) *
              ((∏ i ∈ Finset.Ico n₀ n, ((10 ^ k i : ℝ) - 1)) * ((10 ^ k n : ℝ) - 1)) := by ring

private lemma card_sdiff_lt_of_prod_eq {k : ℕ → ℕ} (hk : Ex2ProdHyp k) {n₀ n : ℕ}
    (hmn : n₀ ≤ n) {L : ℕ} {A N : Finset (Fin L)} (hAN : A ⊆ N) (hA_pos : 0 < A.card)
    (hprod : (A.card : ℝ) * ∏ i ∈ Finset.Ico n₀ n, (10 ^ k i : ℝ) =
      (N.card : ℝ) * ∏ i ∈ Finset.Ico n₀ n, ((10 ^ k i : ℝ) - 1)) :
    (N \ A).card < A.card := by
  have hN_pos : 0 < N.card := lt_of_lt_of_le hA_pos (Finset.card_le_card hAN)
  have hden_pos : 0 < ∏ i ∈ Finset.Ico n₀ n, (10 ^ k i : ℝ) :=
    Finset.prod_pos fun i _ ↦ by positivity
  have hratio : (11 / 12 : ℝ) < (A.card : ℝ) / (N.card : ℝ) := by
    have hgt := prod_Ico_gt_eleven_twelfths hk n₀ n hmn
    have hdiv :
        (A.card : ℝ) / (N.card : ℝ) =
          ∏ i ∈ Finset.Ico n₀ n, ((10 ^ k i : ℝ) - 1) / (10 ^ k i : ℝ) := by
      rw [Finset.prod_div_distrib]
      have hN_real : (N.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      field_simp [hN_real, hden_pos.ne']
      linarith [hprod]
    exact hdiv ▸ hgt
  have hlt_real : ((N \ A).card : ℝ) < (A.card : ℝ) := by
    have h1 : (11 / 12 : ℝ) * (N.card : ℝ) < (A.card : ℝ) :=
      (lt_div_iff₀ (by exact_mod_cast hN_pos : (0 : ℝ) < N.card)).mp hratio
    rw [Finset.card_sdiff_of_subset hAN, Nat.cast_sub (Finset.card_le_card hAN)]
    linarith
  exact_mod_cast hlt_real

end StageInduction

/-! ### Section 3: Sorted-Branch Counting and Unified Stage Lower Bound -/

section StageLowerBound

private lemma card_filter_perm_eq {L : ℕ} (y y' : Fin L → ℝ) (h : Sym.ofFn y' = Sym.ofFn y)
    (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j : Fin L ↦ P (y' j)).card =
      (Finset.univ.filter fun q : Fin L ↦ P (y q)).card := by
  obtain ⟨perm, hperm⟩ := Sym.ofFn_eq_ofFn_iff.mp h
  refine Finset.card_bij (fun j _ ↦ perm.symm j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hval : y (perm.symm j) = y' j := by simpa using (congrFun hperm (perm.symm j)).symm
    rwa [hval]
  · intro _ _ _ _ h12; exact perm.symm.injective h12
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨perm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, perm.symm_apply_apply q⟩
    rw [show y' (perm q) = y q from congrFun hperm q]
    exact hq

private lemma sortSym_idx_eq_of_counts {L : ℕ} (y : Fin L → ℝ) (A N : Finset (Fin L)) (v : ℝ)
    (hcard : (N \ A).card < A.card) (hA : ∀ q ∈ A, y q = v) (hN : ∀ q ∉ N, v ≤ y q) :
    let idx₀ : Fin L := ⟨(N \ A).card, hcard.trans_le ((Finset.card_le_univ A).trans_eq
      (Fintype.card_fin L))⟩
    sortSym L (Sym.ofFn y) idx₀ = v := by
  classical
  intro idx₀
  let y_bar : Fin L → ℝ := sortSym L (Sym.ofFn y)
  have hmono : Monotone y_bar := monotone_sortSym L (Sym.ofFn y)
  have hsym : Sym.ofFn y_bar = Sym.ofFn y := ofFn_sortSym L (Sym.ofFn y)
  have hge : v ≤ y_bar idx₀ := by
    by_contra hlt; push Not at hlt
    have hsub : (Finset.univ.filter fun j : Fin L ↦ j ≤ idx₀) ⊆
        Finset.univ.filter fun j : Fin L ↦ y_bar j < v := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmono (Finset.mem_filter.mp hj).2).trans_lt hlt⟩
    have hcard_le : idx₀.val + 1 ≤ (Finset.univ.filter fun j : Fin L ↦ y_bar j < v).card := by
      have heq : (Finset.univ.filter fun j : Fin L ↦ j ≤ idx₀) = Finset.Iic idx₀ := by
        ext j; simp
      simpa [heq, Fin.card_Iic] using Finset.card_le_card hsub
    rw [card_filter_perm_eq y y_bar hsym (fun r ↦ r < v)] at hcard_le
    have hsub_NA : (Finset.univ.filter fun q : Fin L ↦ y q < v) ⊆ N \ A := fun q hq ↦ by
      have hqy : y q < v := (Finset.mem_filter.mp hq).2
      refine Finset.mem_sdiff.mpr ⟨?_, fun hqA ↦ (ne_of_lt hqy) (hA q hqA)⟩
      by_contra hqN
      exact (not_le_of_gt hqy) (hN q hqN)
    have : idx₀.val + 1 ≤ idx₀.val := hcard_le.trans (Finset.card_le_card hsub_NA)
    omega
  have hle : y_bar idx₀ ≤ v := by
    by_contra hgt; push Not at hgt
    have hsub : (Finset.univ.filter fun j : Fin L ↦ y_bar j ≤ v) ⊆
        Finset.univ.filter fun j : Fin L ↦ j < idx₀ := fun j hj ↦ by
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hnot
      exact (not_le_of_gt (lt_of_lt_of_le hgt (hmono (not_lt.mp hnot)))) hj.2
    have hcard_lt : (Finset.univ.filter fun j : Fin L ↦ y_bar j ≤ v).card ≤ idx₀.val := by
      have heq : (Finset.univ.filter fun j : Fin L ↦ j < idx₀) = Finset.Iio idx₀ := by
        ext j; simp
      simpa [heq, Fin.card_Iio] using Finset.card_le_card hsub
    rw [card_filter_perm_eq y y_bar hsym (fun r ↦ r ≤ v)] at hcard_lt
    have hsub_A : A ⊆ Finset.univ.filter fun q : Fin L ↦ y q ≤ v := fun q hq ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hA q hq).le⟩
    exact (not_le_of_gt hcard) ((Finset.card_le_card hsub_A).trans hcard_lt)
  exact le_antisymm hle hge

private lemma phaseUnitary_ne_of_gap_lt_one {a b : ℝ} (hab_pos : 0 < b - a) (hab_lt : b - a < 1) :
    Complex.exp (Complex.I * ((2 * Real.pi * a : ℝ) : ℂ)) ≠
      Complex.exp (Complex.I * ((2 * Real.pi * b : ℝ) : ℂ)) := by
  intro hexp
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨m, hm⟩ := hexp
  have him := congrArg Complex.im hm
  simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
    Complex.ofReal_re, one_mul, zero_add, Complex.add_im, Complex.intCast_re, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, sub_zero, mul_one, zero_mul, add_zero,
    Complex.intCast_im, sub_self] at him
  have hm_eq : a - b = (m : ℝ) := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  have hm_lt : m < 0 := by exact_mod_cast (by linarith : (m : ℝ) < 0)
  have hm_gt : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < (m : ℝ))
  omega

private lemma expLength_diagUnitary_noRepeated_ge {L : ℕ} {lo hi : ℝ} (hlo_hi : hi - lo < 1)
    {y_tilde : Fin L → C(unitInterval, ℝ)}
    (hbounds : ∀ (r : Fin L) (t : unitInterval), lo < y_tilde r t ∧ y_tilde r t < hi)
    (hstrict : ∀ (t : unitInterval) {r₁ r₂ : Fin L}, r₁ < r₂ → y_tilde r₁ t < y_tilde r₂ t)
    {idx₀ : Fin L} {α : ℝ} (hα_le : |α| ≤ 2 * Real.pi)
    (hidx₀ : phaseUnitary (y_tilde idx₀) = expLinearUnitary α) :
    |α| ≤
      CStarAlgebra.expLength
        ⟨diagUnitary fun r ↦ phaseUnitary (y_tilde r), by
          have heq :
              diagUnitary (fun r ↦ phaseUnitary (y_tilde r)) =
                selfAdjoint.expUnitary (diagSelfAdjoint fun r ↦ phaseSelfAdjoint (y_tilde r)) :=
            (expUnitary_diagSelfAdjoint (fun r ↦ phaseSelfAdjoint (y_tilde r))).symm
          rw [heq]; exact selfAdjoint.joined_one_expUnitary _⟩ := by
  let W_tilde : unitary (CStarMatrix (Fin L) (Fin L) C(unitInterval, ℂ)) :=
    diagUnitary fun r ↦ phaseUnitary (y_tilde r)
  have hW_mem : W_tilde ∈ Subgroup.pathComponentOne
      (unitary (CStarMatrix (Fin L) (Fin L) C(unitInterval, ℂ))) := by
    have heq : W_tilde =
        selfAdjoint.expUnitary (diagSelfAdjoint fun r ↦ phaseSelfAdjoint (y_tilde r)) :=
      (expUnitary_diagSelfAdjoint (fun r ↦ phaseSelfAdjoint (y_tilde r))).symm
    rw [heq]; exact selfAdjoint.joined_one_expUnitary _
  have hW_noRep : ∀ t : unitInterval,
      HasNoRepeatedEigenvalues (evalMatrix W_tilde.1 t) := fun t ↦ by
    have hev : evalMatrix W_tilde.1 t =
        Matrix.diagonal fun r ↦ (phaseUnitary (y_tilde r) : C(unitInterval, ℂ)) t := by
      ext i j; by_cases hij : i = j <;> simp [W_tilde, evalMatrix_apply, diagUnitary_apply, hij]
    rw [hev, hasNoRepeatedEigenvalues_diagonal_iff]
    intro r₁ r₂ hr
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · exfalso
      dsimp only at hr
      rw [phaseUnitary_apply, phaseUnitary_apply] at hr
      exact phaseUnitary_ne_of_gap_lt_one (sub_pos.mpr (hstrict t hlt))
        (by linarith [(hbounds r₁ t).1, (hbounds r₂ t).2]) hr
    · rfl
    · exfalso
      dsimp only at hr
      rw [phaseUnitary_apply, phaseUnitary_apply] at hr
      exact phaseUnitary_ne_of_gap_lt_one (sub_pos.mpr (hstrict t hgt))
        (by linarith [(hbounds r₂ t).1, (hbounds r₁ t).2]) hr.symm
  refine le_of_forall_pos_le_add fun ε₁ hε₁ ↦ ?_
  let ε₂ : ℝ := min (ε₁ / (Real.pi + 4)) (1 / 2)
  have hε₂_pos : 0 < ε₂ := lt_min (div_pos hε₁ (by linarith [Real.pi_pos])) (by norm_num)
  have hε₂_lt2 : ε₂ < 2 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨F_tilde, hF_tilde_len⟩ :=
    CStarAlgebra.exists_path_unitaryPathLength_lt (u := ⟨W_tilde, hW_mem⟩) hε₂_pos
  have hF_tilde_rect : CStarAlgebra.unitaryPathLength F_tilde.toContinuousMap < ⊤ :=
    hF_tilde_len.trans ENNReal.ofReal_lt_top
  have h1_noRep : ∀ t : unitInterval,
      HasNoRepeatedEigenvalues (evalMatrix (F_tilde.toContinuousMap 1).1 t) := fun t ↦ by
    change HasNoRepeatedEigenvalues (evalMatrix (F_tilde 1).1 t)
    rw [F_tilde.target]; exact hW_noRep t
  obtain ⟨F, hF_close, _, hF_noRep, hF_fin, hF_len_diff, hF_one⟩ :=
    corollary_leng_of_noRepeated_one F_tilde.toContinuousMap hF_tilde_rect h1_noRep hε₂_pos
  obtain ⟨f, hf_inj, hf_diag, hf_sym⟩ := remark_simple_unitary_diag F hF_noRep
  let w_circle : Fin L → C(unitInterval, Circle) := fun r ↦
    { toFun := fun t ↦ Circle.exp (2 * Real.pi * y_tilde r t)
      continuous_toFun :=
        Circle.exp.continuous.comp (continuous_const.mul (y_tilde r).continuous) }
  have hw_circle_eq : ∀ r t, (w_circle r t : ℂ) =
      (phaseUnitary (y_tilde r) : C(unitInterval, ℂ)) t := fun r t ↦
    (phaseUnitary_eq_circleExp (y_tilde r) t).symm
  have hsym_one : ∀ t : unitInterval,
      Sym.ofFn (fun j ↦ f j (1, t)) = Sym.ofFn (fun r ↦ w_circle r t) := fun t ↦ by
    have hF1' : evalMatrix (F 1).1 t = evalMatrix W_tilde.1 t := by
      have h1 : F 1 = W_tilde := hF_one.trans F_tilde.target
      rw [h1]
    have hW_diag : evalMatrix W_tilde.1 t =
        (1 : Matrix (Fin L) (Fin L) ℂ) *
          Matrix.diagonal (fun r ↦ (w_circle r t : ℂ)) * star 1 := by
      ext i j
      simp only [Matrix.one_mul, star_one, Matrix.mul_one, evalMatrix_apply,
        W_tilde, diagUnitary_apply, Matrix.diagonal_apply]
      split_ifs with hij
      · subst hij; exact (hw_circle_eq i t).symm
      · rfl
    exact (hf_sym 1 t).symm.trans (unitarySpectrumSym_eq_of_eq_mul_diagonal_mul_star
      (Submonoid.one_mem (Matrix.unitaryGroup (Fin L) ℂ)) (hF1'.trans hW_diag))
  have h0_mem : w_circle idx₀ 0 ∈ Sym.ofFn fun j ↦ f j (1, 0) := by
    rw [hsym_one 0]; exact Sym.mem_ofFn.mpr ⟨idx₀, rfl⟩
  obtain ⟨j₀, hj₀⟩ := Sym.mem_ofFn.mp h0_mem
  have hj₀_all : ∀ t : unitInterval, f j₀ (1, t) = w_circle idx₀ t := by
    let S : Fin L → Set unitInterval := fun r ↦ {t : unitInterval | f j₀ (1, t) = w_circle r t}
    have hS_closed : ∀ r : Fin L, IsClosed (S r) := fun r ↦
      isClosed_eq ((f j₀).continuous.comp (continuous_const.prodMk continuous_id))
        (w_circle r).continuous
    have hS_disj : ∀ r : Fin L, r ≠ idx₀ → Disjoint (S r) (S idx₀) := fun r hr ↦ by
      rw [Set.disjoint_left]; intro t ht1 ht2
      have hmem : Sym.ofFn (fun q ↦ w_circle q t) ∈ distinctSymSet Circle L := by
        rw [← hsym_one t, ofFn_mem_distinctSymSet_iff]; exact hf_inj 1 t
      exact hr ((ofFn_mem_distinctSymSet_iff.mp hmem) (ht1.symm.trans ht2))
    have hcompl : (S idx₀)ᶜ = ⋃ r ∈ Finset.univ.erase idx₀, S r := by
      ext t
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨fun ht ↦ ?_, fun ⟨r, hne, hr⟩ ht ↦ (Set.disjoint_left.mp (hS_disj r hne)) hr ht⟩
      have hmem : f j₀ (1, t) ∈ Sym.ofFn fun r ↦ w_circle r t := by
        rw [← hsym_one t]; exact Sym.mem_ofFn.mpr ⟨j₀, rfl⟩
      obtain ⟨r, hr⟩ := Sym.mem_ofFn.mp hmem
      exact ⟨r, fun hri ↦ ht (hri ▸ hr.symm), hr.symm⟩
    have hclopen : IsClopen (S idx₀) :=
      ⟨hS_closed idx₀, by
        rw [← isClosed_compl_iff, hcompl]
        exact isClosed_biUnion_finset fun r _ ↦ hS_closed r⟩
    intro t
    have ht : t ∈ S idx₀ := by rw [hclopen.eq_univ ⟨0, hj₀⟩]; trivial
    exact ht
  let γ : C(unitInterval, unitary C(unitInterval, ℂ)) := circleHomotopyToUnitaryPath (f j₀)
  have hγ0 : ‖(γ 0 : C(unitInterval, ℂ)) - 1‖ ≤ ε₂ := by
    rw [ContinuousMap.norm_le _ hε₂_pos.le]; intro t
    rw [ContinuousMap.sub_apply, ContinuousMap.one_apply, coe_circleHomotopyToUnitaryPath_apply]
    let U₀ : Matrix.unitaryGroup (Fin L) ℂ :=
      ⟨evalMatrix (F 0).1 t, evalMatrix_mem_unitaryGroup (F 0) t⟩
    let I_L : Matrix.unitaryGroup (Fin L) ℂ := 1
    have hspec_I : unitarySpectrumSym L I_L = Sym.ofFn (fun _ : Fin L ↦ (1 : Circle)) :=
      unitarySpectrumSym_eq_of_eq_mul_diagonal_mul_star
        (Submonoid.one_mem (Matrix.unitaryGroup (Fin L) ℂ)) (by simp [I_L])
    have hbd := prop_we_sym U₀ I_L
    rw [hf_sym 0 t, hspec_I] at hbd
    have hnorm_U₀ : ‖CStarMatrix.ofMatrix U₀.1 - CStarMatrix.ofMatrix I_L.1‖ < ε₂ := by
      have heq : CStarMatrix.ofMatrix U₀.1 - CStarMatrix.ofMatrix I_L.1 =
          CStarMatrix.ofMatrix (evalMatrix ((F 0).1 - (F_tilde 0).1) t) := by
        rw [evalMatrix_sub, CStarMatrix.of_sub_of]; simp [U₀, I_L, F_tilde.source]
      rw [heq]; exact (norm_ofMatrix_evalMatrix_le _ t).trans_lt (hF_close 0)
    have hbd_lt := hbd.trans_lt hnorm_U₀
    rw [symBottleneckDist_ofFn, Finset.inf'_lt_iff] at hbd_lt
    obtain ⟨perm, -, hperm⟩ := hbd_lt
    have h1 : dist (f j₀ (0, t)) (1 : Circle) < ε₂ :=
      (dist_le_pi_dist (fun j ↦ f j (0, t)) ((fun _ : Fin L ↦ (1 : Circle)) ∘ perm) j₀).trans_lt
        hperm
    change dist (f j₀ (0, t) : ℂ) (1 : ℂ) < ε₂ at h1
    rw [Complex.dist_eq] at h1; exact h1.le
  have hγ1 : ‖(γ 1 : C(unitInterval, ℂ)) - (expLinearUnitary α : C(unitInterval, ℂ))‖ ≤ 0 := by
    have hγ1_eq : γ 1 = expLinearUnitary α := by
      rw [← hidx₀]; ext t
      rw [coe_circleHomotopyToUnitaryPath_apply, hj₀_all t, hw_circle_eq]
    rw [hγ1_eq, sub_self, norm_zero]
  have hca := lemma_ca_circle F f
    (fun s t ↦ by obtain ⟨U, hU, hdiag⟩ := hf_diag s t; exact ⟨U, hU, hdiag⟩) hf_inj j₀
  have hlen_γ := (le_unitaryPathLength_of_endpoints_le_expLinearUnitary γ hα_le hγ0 hε₂_lt2
    hγ1 (by norm_num)).trans hca
  have hF_real_lt : (CStarAlgebra.unitaryPathLength F).toReal <
      CStarAlgebra.expLength ⟨W_tilde, hW_mem⟩ + 2 * ε₂ := by
    have h1 : (CStarAlgebra.unitaryPathLength F_tilde.toContinuousMap).toReal <
        CStarAlgebra.expLength ⟨W_tilde, hW_mem⟩ + ε₂ := by
      have hpos : 0 < CStarAlgebra.expLength ⟨W_tilde, hW_mem⟩ + ε₂ :=
        add_pos_of_nonneg_of_pos (CStarAlgebra.expLength_nonneg _) hε₂_pos
      rw [← ENNReal.ofReal_toReal hF_tilde_rect.ne, ENNReal.ofReal_lt_ofReal_iff hpos]
        at hF_tilde_len
      exact hF_tilde_len
    linarith [(abs_lt.mp hF_len_diff).2]
  have hlen_real : |α| - (Real.pi / 2) * (ε₂ + 0) ≤
      (CStarAlgebra.unitaryPathLength F).toReal := by
    rw [← ENNReal.ofReal_toReal hF_fin.ne, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
      at hlen_γ
    exact hlen_γ
  have hcoef : (Real.pi / 2 + 2) * ε₂ ≤ ε₁ := by
    have h1 : (Real.pi / 2 + 2) * ε₂ ≤ (Real.pi / 2 + 2) * (ε₁ / (Real.pi + 4)) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    have h2 : (Real.pi / 2 + 2) * (ε₁ / (Real.pi + 4)) = ε₁ / 2 := by
      have hden : Real.pi + 4 ≠ 0 := by linarith [Real.pi_pos]
      field_simp [hden]; ring
    linarith
  linarith

private lemma expLength_stage_lower_bound
    (x : ℕ → unitInterval) {k : ℕ → ℕ} (hk : Ex2ProdHyp k)
    {m : ℕ} (hm : 2 ≤ m) {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < 1 / (2 * (m : ℝ)))
    {n₀ n : ℕ} (hmn : n₀ ≤ n) (U : unitary (ex2Algebra k n₀))
    (hU_mem : U ∈ Subgroup.pathComponentOne (unitary (ex2Algebra k n₀)))
    (A₀ : Finset (Fin (ex2Size k n₀))) (hA₀_pos : 0 < A₀.card)
    (hU_flat :
      ex2FlatEquiv k n₀ U.1 =
        (diagUnitary fun r : Fin (ex2Size k n₀) ↦
          phaseUnitary (phaseFunC (if r ∈ A₀ then
            (-(((m : ℝ) - 1) / (m : ℝ) - η), 0)
          else
            (1 / (m : ℝ) - η, 0))) :
          CStarMatrix (Fin (ex2Size k n₀)) (Fin (ex2Size k n₀)) C(unitInterval, ℂ))) :
    2 * Real.pi * (((m : ℝ) - 1) / (m : ℝ) - η) ≤
      CStarAlgebra.expLength
        ⟨Unitary.mapStarAlgHom (ex2Connect x k hmn) U,
          Unitary.mapStarAlgHom_mem_pathComponentOne _ hU_mem⟩ := by
  obtain ⟨φ, A, N, hAN, hA_pos, hflat, hbounds, hA_eq, hN_nn, hprod⟩ :=
    stage_phase_induction x hk hm hη_lt hmn U A₀ hA₀_pos hU_flat
  have hcard : (N \ A).card < A.card := card_sdiff_lt_of_prod_eq hk hmn hAN hA_pos hprod
  let L : ℕ := ex2Size k n
  let idx₀ : Fin L := ⟨(N \ A).card, hcard.trans_le ((Finset.card_le_univ A).trans_eq
    (Fintype.card_fin L))⟩
  let lo : ℝ := -(((m : ℝ) - 1) / (m : ℝ) - η)
  let hi : ℝ := 1 / (m : ℝ) - η
  let α : ℝ := 2 * Real.pi * lo
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlo_lt_zero : lo < 0 := lo_lt_zero_of_lt hm hη_lt
  have hlo_gt_neg1 : -1 < lo := by
    have h1 : ((m : ℝ) - 1) / (m : ℝ) < 1 := by rw [div_lt_one hm_pos]; linarith
    change -1 < -(((m : ℝ) - 1) / (m : ℝ) - η); linarith
  have hα_abs : |α| = 2 * Real.pi * (((m : ℝ) - 1) / (m : ℝ) - η) := by
    have hneg : α = -(2 * Real.pi * (((m : ℝ) - 1) / (m : ℝ) - η)) := by
      dsimp only [α, lo]; ring
    rw [hneg, abs_neg, abs_of_pos]
    exact mul_pos Real.two_pi_pos (by linarith [show lo < 0 from hlo_lt_zero])
  have hα_le : |α| ≤ 2 * Real.pi := by
    rw [hα_abs]; have h1 : ((m : ℝ) - 1) / (m : ℝ) - η ≤ 1 := by linarith
    nlinarith [Real.pi_pos]
  let phaseAt : unitInterval → Fin L → ℝ := fun t q ↦ phaseFun (φ q) t
  have hphase_cont : Continuous phaseAt :=
    continuous_pi fun q ↦ (continuous_const.mul continuous_subtype_val).add continuous_const
  let y_bar_fun : unitInterval → Fin L → ℝ := fun t ↦ sortSym L (Sym.ofFn (phaseAt t))
  have hy_bar_cont : Continuous y_bar_fun := by
    let _ : MetricSpace (Sym ℝ L) := symMetricSpace ℝ L
    exact (isometry_sortSym L).continuous.comp (Sym.continuous_ofFn.comp hphase_cont)
  let y_bar : Fin L → C(unitInterval, ℝ) := fun r ↦
    { toFun := fun t ↦ y_bar_fun t r
      continuous_toFun := (continuous_apply r).comp hy_bar_cont }
  have hy_bar_mono : ∀ t : unitInterval, Monotone fun r ↦ y_bar r t := fun t ↦
    monotone_sortSym L (Sym.ofFn (phaseAt t))
  have hy_bar_bounds : ∀ (r : Fin L) (t : unitInterval), lo ≤ y_bar r t ∧ y_bar r t ≤ hi := by
    intro r t
    obtain ⟨perm, hperm⟩ := Sym.ofFn_eq_ofFn_iff.mp (ofFn_sortSym L (Sym.ofFn (phaseAt t)))
    have heq : y_bar r t = phaseFun (φ (perm.symm r)) t := by
      have h1 := congrFun hperm (perm.symm r)
      change sortSym L (Sym.ofFn (phaseAt t)) (perm (perm.symm r)) = _ at h1
      rw [perm.apply_symm_apply] at h1
      exact h1
    rw [heq]; exact hbounds (perm.symm r) t
  have hy_bar_idx₀ : ∀ t : unitInterval, y_bar idx₀ t = lo * (t : ℝ) := fun t ↦
    sortSym_idx_eq_of_counts (phaseAt t) A N (lo * (t : ℝ)) hcard
      (fun q hq ↦ by simp only [phaseAt, hA_eq q hq, phaseFun, add_zero]; rfl)
      (fun q hq ↦ (mul_nonpos_of_nonpos_of_nonneg hlo_lt_zero.le t.2.1).trans (hN_nn q hq t))
  let Un : unitary (ex2Algebra k n) := Unitary.mapStarAlgHom (ex2Connect x k hmn) U
  have hUn_mem : Un ∈ Subgroup.pathComponentOne (unitary (ex2Algebra k n)) :=
    Unitary.mapStarAlgHom_mem_pathComponentOne _ hU_mem
  let U_flat : unitary (CStarMatrix (Fin L) (Fin L) C(unitInterval, ℂ)) :=
    Unitary.mapStarAlgHom (ex2FlatEquiv k n).toStarAlgHom Un
  have hU_flat_mem : U_flat ∈ Subgroup.pathComponentOne
      (unitary (CStarMatrix (Fin L) (Fin L) C(unitInterval, ℂ))) :=
    Unitary.mapStarAlgHom_mem_pathComponentOne _ hUn_mem
  have hUn_eq : CStarAlgebra.expLength ⟨Un, hUn_mem⟩ =
      CStarAlgebra.expLength ⟨U_flat, hU_flat_mem⟩ :=
    (expLength_map_starAlgEquiv (ex2FlatEquiv k n) ⟨Un, hUn_mem⟩).symm
  rw [hUn_eq, ← hα_abs]
  refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
  let δ : ℝ := min (1 / 2) (ε' / (2 * Real.pi))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε' Real.two_pi_pos)
  let ρ : ℝ := min (η / 2) (δ / (4 * Real.pi))
  have hρ_pos : 0 < ρ := lt_min (half_pos hη_pos) (div_pos hδ_pos (by positivity))
  let ε_seq : Fin L → ℝ := fun r ↦ (ρ / ((L : ℝ) + 1)) * ((r.val : ℝ) - (idx₀.val : ℝ))
  have hε_seq_idx₀ : ε_seq idx₀ = 0 := by simp [ε_seq]
  have hε_seq_strict : StrictMono ε_seq := fun r₁ r₂ hr ↦ by
    have hcoeff : 0 < ρ / ((L : ℝ) + 1) := div_pos hρ_pos (by positivity)
    have hr' : (r₁.val : ℝ) < (r₂.val : ℝ) := by exact_mod_cast hr
    dsimp only [ε_seq]; nlinarith
  have hε_seq_bound : ∀ r : Fin L, |ε_seq r| < ρ := fun r ↦ by
    have hL_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    dsimp only [ε_seq]
    rw [abs_mul, abs_of_pos (div_pos hρ_pos hL_pos)]
    have hdiff_lt : |(r.val : ℝ) - (idx₀.val : ℝ)| < (L : ℝ) + 1 := by
      have hr_lt : (r.val : ℝ) < L := by exact_mod_cast r.2
      have hi_lt : (idx₀.val : ℝ) < L := by exact_mod_cast idx₀.2
      rw [abs_lt]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) r.val, Nat.cast_nonneg (α := ℝ) idx₀.val]
    calc
      (ρ / ((L : ℝ) + 1)) * |(r.val : ℝ) - (idx₀.val : ℝ)|
        < (ρ / ((L : ℝ) + 1)) * ((L : ℝ) + 1) :=
          mul_lt_mul_of_pos_left hdiff_lt (div_pos hρ_pos hL_pos)
      _ = ρ := div_mul_cancel₀ _ hL_pos.ne'
  let y_tilde : Fin L → C(unitInterval, ℝ) := fun r ↦
    y_bar r + ContinuousMap.const unitInterval (ε_seq r)
  have hy_tilde_bounds : ∀ (r : Fin L) (t : unitInterval),
      lo - η / 2 < y_tilde r t ∧ y_tilde r t < hi + η / 2 := fun r t ↦ by
    have h1 := hy_bar_bounds r t
    have h2 := abs_lt.mp ((hε_seq_bound r).trans_le (min_le_left _ _))
    change -(η / 2) < ε_seq r ∧ ε_seq r < η / 2 at h2
    change lo - η / 2 < y_bar r t + ε_seq r ∧ y_bar r t + ε_seq r < hi + η / 2
    constructor <;> linarith
  have hy_tilde_len : (hi + η / 2) - (lo - η / 2) < 1 := by
    have hhi_lo : hi - lo = 1 - 2 * η := by
      dsimp only [hi, lo]; field_simp [hm_pos.ne']; ring
    linarith
  have hy_tilde_strict : ∀ (t : unitInterval) {r₁ r₂ : Fin L}, r₁ < r₂ →
      y_tilde r₁ t < y_tilde r₂ t := fun t r₁ r₂ hr ↦
    add_lt_add_of_le_of_lt (hy_bar_mono t hr.le) (hε_seq_strict hr)
  have hidx₀_eq : phaseUnitary (y_tilde idx₀) = expLinearUnitary α := by
    rw [← phaseUnitary_phaseFunC_zero lo]; congr 1; ext t
    change y_bar idx₀ t + ε_seq idx₀ = lo * (t : ℝ) + 0
    rw [hy_bar_idx₀ t, hε_seq_idx₀, add_zero]
  let W_tilde : unitary (CStarMatrix (Fin L) (Fin L) C(unitInterval, ℂ)) :=
    diagUnitary fun r ↦ phaseUnitary (y_tilde r)
  have hW_tilde_mem : W_tilde ∈ Subgroup.pathComponentOne
      (unitary (CStarMatrix (Fin L) (Fin L) C(unitInterval, ℂ))) := by
    have heq : W_tilde =
        selfAdjoint.expUnitary (diagSelfAdjoint fun r ↦ phaseSelfAdjoint (y_tilde r)) :=
      (expUnitary_diagSelfAdjoint (fun r ↦ phaseSelfAdjoint (y_tilde r))).symm
    rw [heq]; exact selfAdjoint.joined_one_expUnitary _
  have hW_tilde_lb : |α| ≤ CStarAlgebra.expLength ⟨W_tilde, hW_tilde_mem⟩ :=
    expLength_diagUnitary_noRepeated_ge hy_tilde_len hy_tilde_bounds hy_tilde_strict hα_le hidx₀_eq
  let W : unitary (CStarMatrix (Fin L) (Fin L) C(unitInterval, ℂ)) :=
    diagUnitary fun r ↦ phaseUnitary (y_bar r)
  have hW_tilde_dist : ‖W_tilde.1 - W.1‖ < δ := by
    have hpt : ∀ (r : Fin L) (t : unitInterval),
        ‖(phaseUnitary (y_tilde r) : C(unitInterval, ℂ)) t -
          (phaseUnitary (y_bar r) : C(unitInterval, ℂ)) t‖ ≤ 2 * Real.pi * ρ := fun r t ↦ by
      rw [phaseUnitary_eq_circleExp, phaseUnitary_eq_circleExp]
      refine (norm_circleExp_sub_le _ _).trans ?_
      have heq : 2 * Real.pi * y_tilde r t - 2 * Real.pi * y_bar r t = 2 * Real.pi * ε_seq r := by
        change 2 * Real.pi * (y_bar r t + ε_seq r) - 2 * Real.pi * y_bar r t = _; ring
      rw [heq, abs_mul, abs_of_pos Real.two_pi_pos]
      exact mul_le_mul_of_nonneg_left (hε_seq_bound r).le Real.two_pi_pos.le
    have hle : ‖W_tilde.1 - W.1‖ ≤ 2 * Real.pi * ρ :=
      norm_diagUnitary_sub_le _ _ (by positivity) hpt
    have h2piρ : 2 * Real.pi * ρ ≤ δ / 2 := by
      have h1 : ρ ≤ δ / (4 * Real.pi) := min_le_right _ _
      calc
        2 * Real.pi * ρ ≤ 2 * Real.pi * (δ / (4 * Real.pi)) :=
          mul_le_mul_of_nonneg_left h1 Real.two_pi_pos.le
        _ = δ / 2 := by field_simp [Real.pi_pos.ne']; ring
    linarith
  have hspec_WU : ∀ t : unitInterval,
      Sym.ofFn (fun q ↦ (phaseUnitary (phaseFunC (φ q)) : C(unitInterval, ℂ)) t) =
        Sym.ofFn (fun r ↦ (phaseUnitary (y_bar r) : C(unitInterval, ℂ)) t) := fun t ↦ by
    have hmap := congrArg (Sym.map fun s : ℝ ↦
      Complex.exp (Complex.I * ((2 * Real.pi * s : ℝ) : ℂ)))
      (ofFn_sortSym L (Sym.ofFn (phaseAt t))).symm
    rw [Sym.map_ofFn, Sym.map_ofFn] at hmap
    have hLHS : (fun s : ℝ ↦ Complex.exp (Complex.I * ((2 * Real.pi * s : ℝ) : ℂ))) ∘
        phaseAt t = fun q ↦ (phaseUnitary (phaseFunC (φ q)) : C(unitInterval, ℂ)) t := by
      funext q; simp only [Function.comp_apply, phaseAt, phaseUnitary_apply, phaseFunC_apply]
    have hRHS : (fun s : ℝ ↦ Complex.exp (Complex.I * ((2 * Real.pi * s : ℝ) : ℂ))) ∘
        sortSym L (Sym.ofFn (phaseAt t)) =
        fun r ↦ (phaseUnitary (y_bar r) : C(unitInterval, ℂ)) t := by
      funext r; simp only [Function.comp_apply, phaseUnitary_apply]; rfl
    rw [hLHS, hRHS] at hmap
    exact hmap
  obtain ⟨Λ, hΛ⟩ := thomsen_diag_approx_unitary_equiv_unitary
    (fun q ↦ phaseUnitary (phaseFunC (φ q))) (fun r ↦ phaseUnitary (y_bar r)) hspec_WU hδ_pos
  have hU_flat_coe : U_flat.1 =
      (diagUnitary fun q ↦ phaseUnitary (phaseFunC (φ q)) : _) := by
    change ex2FlatEquiv k n (ex2Connect x k hmn U.1) = _; exact hflat
  have hΛ_conj_dist : ‖((Λ * W_tilde * star Λ : unitary _) :
      CStarMatrix (Fin L) (Fin L) C(unitInterval, ℂ)) - U_flat.1‖ < 2 * δ := by
    have h1 : ‖((Λ * W_tilde * star Λ : unitary _) :
        CStarMatrix (Fin L) (Fin L) C(unitInterval, ℂ)) -
        ((Λ * W * star Λ : unitary _) : _)‖ < δ := by
      rw [norm_unitary_conj_sub]; exact hW_tilde_dist
    have h2 : ‖((Λ * W * star Λ : unitary _) :
        CStarMatrix (Fin L) (Fin L) C(unitInterval, ℂ)) - U_flat.1‖ < δ := by
      rw [hU_flat_coe]; exact hΛ
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (by linarith)
  have hlt2 : ‖((Λ * W_tilde * star Λ : unitary _) :
      CStarMatrix (Fin L) (Fin L) C(unitInterval, ℂ)) - U_flat.1‖ < 2 :=
    hΛ_conj_dist.trans (by linarith [show δ ≤ 1 / 2 from min_le_left _ _])
  have hpert := CStarAlgebra.expLength_sub_le_of_norm_sub_lt_two
    (u := ⟨U_flat, hU_flat_mem⟩)
    (v := ⟨Λ * W_tilde * star Λ, CStarAlgebra.conj_mem_pathComponentOne Λ hW_tilde_mem⟩)
    (by rw [norm_sub_rev]; exact hlt2)
  rw [CStarAlgebra.expLength_conj Λ ⟨W_tilde, hW_tilde_mem⟩, norm_sub_rev] at hpert
  have hpiδ : (Real.pi / 2) * ‖((Λ * W_tilde * star Λ : unitary _) :
      CStarMatrix (Fin L) (Fin L) C(unitInterval, ℂ)) - U_flat.1‖ ≤ ε' := by
    have hle1 : (Real.pi / 2) * ‖((Λ * W_tilde * star Λ : unitary _) :
        CStarMatrix (Fin L) (Fin L) C(unitInterval, ℂ)) - U_flat.1‖ ≤ (Real.pi / 2) * (2 * δ) :=
      mul_le_mul_of_nonneg_left hΛ_conj_dist.le (by positivity)
    have hle2 : δ ≤ ε' / (2 * Real.pi) := min_le_right _ _
    have hle3 : (Real.pi / 2) * (2 * δ) ≤ ε' / 2 := by
      have h2 : Real.pi * (ε' / (2 * Real.pi)) = ε' / 2 := by field_simp [Real.pi_pos.ne']
      nlinarith [Real.pi_pos]
    linarith
  linarith

end StageLowerBound

/-! ### Section 4: Main Counterexample Results (`th2`, `co3`, Remark 3.16) -/

section MainResults

/-- **Theorem `\label{th2}`**: for every sequence `k` satisfying `Ex2ProdHyp k`, every
`ε ∈ (0, 1 / 100)`, and every stage `n : ℕ`, the stage-`n` image of `uEps ε` in `ex2Algebra k n`
has exponential length at least `2 * π * (9 / 10 - ε) - 5 * ε`. -/
theorem theorem_th2 (x : ℕ → unitInterval) {k : ℕ → ℕ} (hk : Ex2ProdHyp k)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 100)) (n : ℕ) :
    2 * Real.pi * (9 / 10 - ε) - 5 * ε ≤
      CStarAlgebra.expLength
        ⟨Unitary.mapStarAlgHom (ex2Connect x k (Nat.zero_le n))
            (Unitary.mapStarAlgHom (ex2ZeroEquiv k).symm.toStarAlgHom (uEps ε)),
          Unitary.mapStarAlgHom_mem_pathComponentOne _
            (Unitary.mapStarAlgHom_mem_pathComponentOne _ (uEps_mem_pathComponentOne ε))⟩ := by
  let U : unitary (ex2Algebra k 0) :=
    Unitary.mapStarAlgHom (ex2ZeroEquiv k).symm.toStarAlgHom (uEps ε)
  have hU_mem : U ∈ Subgroup.pathComponentOne (unitary (ex2Algebra k 0)) :=
    Unitary.mapStarAlgHom_mem_pathComponentOne _ (uEps_mem_pathComponentOne ε)
  let A₀ : Finset (Fin (ex2Size k 0)) := {⟨0, ex2Size_pos k 0⟩}
  have hA₀_pos : 0 < A₀.card := by simp [A₀]
  have hU_flat :
      ex2FlatEquiv k 0 U.1 =
        (diagUnitary fun r : Fin (ex2Size k 0) ↦
          phaseUnitary (phaseFunC (if r ∈ A₀ then
            (-(((10 : ℝ) - 1) / (10 : ℝ) - ε), 0)
          else
            (1 / (10 : ℝ) - ε, 0))) :
          CStarMatrix (Fin (ex2Size k 0)) (Fin (ex2Size k 0)) C(unitInterval, ℂ)) := by
    refine CStarMatrix.ext fun r s ↦ ?_
    dsimp only [U]
    rw [ex2FlatEquiv_zero_apply]
    change (uEps ε : CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ))
        (Fin.cast (ex2Size_zero k) r) (Fin.cast (ex2Size_zero k) s) =
      ((diagUnitary fun q : Fin (ex2Size k 0) ↦
        phaseUnitary (phaseFunC (if q ∈ A₀ then
          (-(((10 : ℝ) - 1) / (10 : ℝ) - ε), 0)
        else
          (1 / (10 : ℝ) - ε, 0))) :
        CStarMatrix (Fin (ex2Size k 0)) (Fin (ex2Size k 0)) C(unitInterval, ℂ)) r s)
    rw [uEps_def, diagAffineUnitary_apply, diagUnitary_apply]
    by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte, A₀, Finset.mem_singleton, Fin.ext_iff, Fin.val_cast]
      split_ifs with hr0
      · rw [phaseUnitary_phaseFunC_zero]; congr 2; norm_num; ring
      · rw [phaseUnitary_phaseFunC_zero]; norm_num
    · have hne : Fin.cast (ex2Size_zero k) r ≠ Fin.cast (ex2Size_zero k) s := fun h ↦
        hrs (Fin.cast_injective _ h)
      simp [hrs, hne]
  have hlb := expLength_stage_lower_bound x hk (by norm_num : 2 ≤ 10) hε.1
    (hε.2.trans (by norm_num)) (Nat.zero_le n) U hU_mem A₀ hA₀_pos hU_flat
  norm_num at hlb
  linarith [hε.1]

/-- **Corollary `\label{co3}`**: the inductive-limit image of `ex1Unitary` lies in
`unitaryCommutatorClosure (ex2Limit x k)` and has exponential length at least
`2 * π * (9 / 10)`. -/
theorem corollary_co3 (x : ℕ → unitInterval) {k : ℕ → ℕ} (hk : Ex2ProdHyp k) :
    let u_inf :=
      Unitary.mapStarAlgHom (ex2Embed x k 0)
        (Unitary.mapStarAlgHom (ex2ZeroEquiv k).symm.toStarAlgHom ex1Unitary)
    u_inf ∈ CStarAlgebra.unitaryCommutatorClosure (ex2Limit x k) ∧
      2 * Real.pi * (9 / 10 : ℝ) ≤
        CStarAlgebra.expLength
          ⟨u_inf,
            Unitary.mapStarAlgHom_mem_pathComponentOne _
              (Unitary.mapStarAlgHom_mem_pathComponentOne _ ex1Unitary_mem_pathComponentOne)⟩ := by
  refine ⟨ex2Embed_ex1Unitary_mem_unitaryCommutatorClosure x k, ?_⟩
  let u₀ : unitary (ex2Algebra k 0) :=
    Unitary.mapStarAlgHom (ex2ZeroEquiv k).symm.toStarAlgHom ex1Unitary
  have hu₀_mem : u₀ ∈ Subgroup.pathComponentOne (unitary (ex2Algebra k 0)) :=
    Unitary.mapStarAlgHom_mem_pathComponentOne _ ex1Unitary_mem_pathComponentOne
  rw [ex2Embed_def]
  refine CStarAlgebra.le_expLength_seqInductiveLimit_embed (ex2StepMap x k) 0
    ⟨u₀, hu₀_mem⟩ fun n hn ↦ ?_
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let C : ℝ := 2 * Real.pi + 5 + Real.pi ^ 2
  have hC_pos : 0 < C := by positivity
  let ε : ℝ := min (1 / 200) (δ / C)
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ hC_pos)
  have hε_mem : ε ∈ Set.Ioo (0 : ℝ) (1 / 100) :=
    ⟨hε_pos, (min_le_left _ _).trans_lt (by norm_num)⟩
  let u₀_eps : unitary (ex2Algebra k 0) :=
    Unitary.mapStarAlgHom (ex2ZeroEquiv k).symm.toStarAlgHom (uEps ε)
  have hnorm_u : ‖u₀.1 - u₀_eps.1‖ ≤ 2 * Real.pi * ε := by
    have heq : ‖u₀.1 - u₀_eps.1‖ =
        ‖(ex1Unitary : CStarMatrix (Fin 10) (Fin 10) C(unitInterval, ℂ)) - (uEps ε).1‖ := by
      change ‖(ex2ZeroEquiv k).symm ex1Unitary.1 - (ex2ZeroEquiv k).symm (uEps ε).1‖ = _
      rw [← map_sub, norm_ex2ZeroEquiv_symm]
    rw [heq, ex1Unitary_def, uEps_def, diagAffineUnitary_def, diagAffineUnitary_def]
    refine norm_diagUnitary_sub_le _ _ (by positivity) fun i t ↦ ?_
    change ‖((if i.val = 0 then expLinearUnitary (-2 * Real.pi * (((10 : ℝ) - 1) / 10 - 0))
          else expLinearUnitary (2 * Real.pi * (1 / 10 - 0)) : unitary C(unitInterval, ℂ)) :
          C(unitInterval, ℂ)) t -
        ((if i.val = 0 then expLinearUnitary (-2 * Real.pi * (((10 : ℝ) - 1) / 10 - ε))
          else expLinearUnitary (2 * Real.pi * (1 / 10 - ε)) : unitary C(unitInterval, ℂ)) :
          C(unitInterval, ℂ)) t‖ ≤ 2 * Real.pi * ε
    split_ifs
    · refine (norm_expLinearUnitary_sub_le _ _ t).trans_eq ?_
      have heq1 : -2 * Real.pi * (((10 : ℝ) - 1) / 10 - 0) -
          -2 * Real.pi * (((10 : ℝ) - 1) / 10 - ε) = -(2 * Real.pi * ε) := by ring
      rw [heq1, abs_neg, abs_of_nonneg (by positivity)]
    · refine (norm_expLinearUnitary_sub_le _ _ t).trans_eq ?_
      have heq2 : 2 * Real.pi * (1 / 10 - 0) - 2 * Real.pi * (1 / 10 - ε) =
          2 * Real.pi * ε := by ring
      rw [heq2, abs_of_nonneg (by positivity)]
  have hlt2 : 2 * Real.pi * ε < 2 := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hε_le : ε ≤ 1 / 200 := min_le_left _ _
    nlinarith
  have hpert := expLength_seqConnect_perturb_ge x hn hu₀_mem
    (Unitary.mapStarAlgHom_mem_pathComponentOne _ (uEps_mem_pathComponentOne ε)) hlt2 hnorm_u
  have hth2 := theorem_th2 x hk hε_mem n
  have hC_bound : C * ε ≤ δ :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le).trans_eq
      (mul_div_cancel₀ _ hC_pos.ne')
  have hdiff : 2 * Real.pi * (9 / 10 : ℝ) - C * ε =
      2 * Real.pi * (9 / 10 - ε) - 5 * ε - (Real.pi / 2) * (2 * Real.pi * ε) := by
    dsimp only [C]; ring
  linarith

private lemma ex2FlatEquiv_ex2RemarkUnitaryEps (k : ℕ → ℕ) (i : ℕ) (η : ℝ) :
    ex2FlatEquiv k (i + 1) (ex2RemarkUnitaryEps k i η : ex2Algebra k (i + 1)) =
      (diagUnitary fun r : Fin (ex2Size k (i + 1)) ↦
        phaseUnitary (phaseFunC (if ((ex2ProdEquiv k i).symm r).1.val = 0 then
          (-(((10 ^ k i : ℝ) - 1) / (10 ^ k i : ℝ) - η), 0)
        else
          (1 / (10 ^ k i : ℝ) - η, 0))) :
        CStarMatrix (Fin (ex2Size k (i + 1))) (Fin (ex2Size k (i + 1))) C(unitInterval, ℂ)) := by
  refine ex2FlatEquiv_diagUnitary_succ i _ _ fun a b c d' ↦ ?_
  rw [ex2RemarkUnitaryEps_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, ex2FlatEquiv_ex2ScalarHom, ex2ProdEquiv, Equiv.symm_apply_apply]
    by_cases hcd : c = d'
    · subst hcd
      simp only [↓reduceIte, and_self]
      split_ifs
      · rw [phaseUnitary_phaseFunC_zero]; congr 2; ring
      · rw [phaseUnitary_phaseFunC_zero]
    · simp [hcd]
  · simp [hab, map_zero]

private lemma ex2RemarkUnitaryEps_mem_pathComponentOne (k : ℕ → ℕ) (i : ℕ) (η : ℝ) :
    ex2RemarkUnitaryEps k i η ∈ Subgroup.pathComponentOne (unitary (ex2Algebra k (i + 1))) := by
  let g : Fin (ex2Size k (i + 1)) → selfAdjoint C(unitInterval, ℂ) := fun r ↦
    phaseSelfAdjoint (phaseFunC (if ((ex2ProdEquiv k i).symm r).1.val = 0 then
      (-(((10 ^ k i : ℝ) - 1) / (10 ^ k i : ℝ) - η), 0)
    else
      (1 / (10 ^ k i : ℝ) - η, 0)))
  let u_flat : unitary (CStarMatrix (Fin (ex2Size k (i + 1)))
      (Fin (ex2Size k (i + 1))) C(unitInterval, ℂ)) :=
    selfAdjoint.expUnitary (diagSelfAdjoint g)
  have hu_mem : u_flat ∈ Subgroup.pathComponentOne (unitary _) :=
    selfAdjoint.joined_one_expUnitary _
  have hu_eq :
      Unitary.mapStarAlgHom (ex2FlatEquiv k (i + 1)).symm.toStarAlgHom u_flat =
        ex2RemarkUnitaryEps k i η := by
    apply Subtype.ext; apply (ex2FlatEquiv k (i + 1)).injective
    change ex2FlatEquiv k (i + 1)
        ((ex2FlatEquiv k (i + 1)).symm (u_flat : CStarMatrix _ _ _)) =
      ex2FlatEquiv k (i + 1) (ex2RemarkUnitaryEps k i η : ex2Algebra k (i + 1))
    rw [StarAlgEquiv.apply_symm_apply]
    dsimp only [u_flat]
    rw [expUnitary_diagSelfAdjoint, ex2FlatEquiv_ex2RemarkUnitaryEps]
    rfl
  rw [← hu_eq]
  exact Unitary.mapStarAlgHom_mem_pathComponentOne _ hu_mem

/-- Every Remark 3.16 unitary `ex2RemarkUnitary k i` lies in the identity path component of
`unitary (ex2Algebra k (i + 1))`. -/
theorem ex2RemarkUnitary_mem_pathComponentOne (k : ℕ → ℕ) (i : ℕ) :
    ex2RemarkUnitary k i ∈ Subgroup.pathComponentOne (unitary (ex2Algebra k (i + 1))) := by
  rw [ex2RemarkUnitary_def]
  exact ex2RemarkUnitaryEps_mem_pathComponentOne k i 0

/-- **Remark 3.16**: for every `k` satisfying `Ex2ProdHyp k` and every `ε > 0`, there is a stage
`i : ℕ` such that the Remark 3.16 unitary maps into `unitaryCommutatorClosure (ex2Limit x k)` with
exponential length at least `2 * π * ((10 ^ k i - 1) / 10 ^ k i) ≥ 2 * π - ε`. -/
theorem remark_3_16 (x : ℕ → unitInterval) {k : ℕ → ℕ} (hk : Ex2ProdHyp k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ i : ℕ,
      let u_inf := Unitary.mapStarAlgHom (ex2Embed x k (i + 1)) (ex2RemarkUnitary k i)
      ((10 ^ k i : ℝ) - 1) / (10 ^ k i : ℝ) ≥ 1 - ε / (2 * Real.pi) ∧
        u_inf ∈ CStarAlgebra.unitaryCommutatorClosure (ex2Limit x k) ∧
        2 * Real.pi - ε ≤ 2 * Real.pi * (((10 ^ k i : ℝ) - 1) / (10 ^ k i : ℝ)) ∧
        2 * Real.pi * (((10 ^ k i : ℝ) - 1) / (10 ^ k i : ℝ)) ≤
          CStarAlgebra.expLength
            ⟨u_inf,
              Unitary.mapStarAlgHom_mem_pathComponentOne _
                (ex2RemarkUnitary_mem_pathComponentOne k i)⟩ := by
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * Real.pi / ε)
  have htend := tendsto_of_ex2ProdHyp hk
  rw [tendsto_atTop_atTop] at htend
  obtain ⟨i, hi⟩ := htend K
  have hpow_ge_K : (K : ℝ) ≤ (10 ^ k i : ℝ) := by
    have hK_le : K ≤ 10 ^ k i :=
      (Nat.lt_pow_self (by norm_num : 1 < 10)).le.trans
        (Nat.pow_le_pow_right (by decide) (hi i le_rfl))
    exact_mod_cast hK_le
  have hpow_pos : (0 : ℝ) < (10 ^ k i : ℝ) := by positivity
  have hinv_le : 1 / (10 ^ k i : ℝ) ≤ ε / (2 * Real.pi) := by
    have h2 : 2 * Real.pi ≤ (10 ^ k i : ℝ) * ε := (div_le_iff₀ hε).mp (hK.trans hpow_ge_K)
    rw [div_le_div_iff₀ hpow_pos Real.two_pi_pos]; linarith
  have hge_ratio : 1 - ε / (2 * Real.pi) ≤ ((10 ^ k i : ℝ) - 1) / (10 ^ k i : ℝ) := by
    have heq : ((10 ^ k i : ℝ) - 1) / (10 ^ k i : ℝ) = 1 - 1 / (10 ^ k i : ℝ) := by
      field_simp [hpow_pos.ne']
    linarith
  have hge_len : 2 * Real.pi - ε ≤ 2 * Real.pi * (((10 ^ k i : ℝ) - 1) / (10 ^ k i : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hge_ratio Real.two_pi_pos.le
    have h2 : 2 * Real.pi * (1 - ε / (2 * Real.pi)) = 2 * Real.pi - ε := by
      field_simp [Real.pi_pos.ne']
    linarith
  refine ⟨i, hge_ratio, ex2Embed_ex2RemarkUnitary_mem_unitaryCommutatorClosure x k i, hge_len, ?_⟩
  rw [ex2Embed_def]
  refine CStarAlgebra.le_expLength_seqInductiveLimit_embed (ex2StepMap x k) (i + 1)
    ⟨ex2RemarkUnitary k i, ex2RemarkUnitary_mem_pathComponentOne k i⟩ fun n hmn ↦ ?_
  let m : ℕ := 10 ^ k i
  have hm2 : 2 ≤ m := (show 2 ≤ 10 ^ 1 by decide).trans
    (Nat.pow_le_pow_right (by decide) (one_le_of_ex2ProdHyp hk i))
  let A₀ : Finset (Fin (ex2Size k (i + 1))) :=
    Finset.univ.filter fun r ↦ ((ex2ProdEquiv k i).symm r).1.val = 0
  have hA₀_pos : 0 < A₀.card :=
    Finset.card_pos.mpr ⟨ex2ProdEquiv k i (⟨0, by omega⟩, ⟨0, ex2Size_pos k i⟩), by simp [A₀]⟩
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let C : ℝ := 2 * Real.pi + Real.pi ^ 2
  have hC_pos : 0 < C := by positivity
  let η : ℝ := min (1 / (4 * (m : ℝ))) (δ / C)
  have hη_pos : 0 < η := lt_min (div_pos one_pos (by positivity)) (div_pos hδ hC_pos)
  have hη_lt : η < 1 / (2 * (m : ℝ)) :=
    (min_le_left _ _).trans_lt
      (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          linarith [show (0 : ℝ) < m from by positivity])
  have hU_flat :
      ex2FlatEquiv k (i + 1) (ex2RemarkUnitaryEps k i η).1 =
        (diagUnitary fun r : Fin (ex2Size k (i + 1)) ↦
          phaseUnitary (phaseFunC (if r ∈ A₀ then
            (-(((m : ℝ) - 1) / (m : ℝ) - η), 0)
          else
            (1 / (m : ℝ) - η, 0))) :
          CStarMatrix (Fin (ex2Size k (i + 1))) (Fin (ex2Size k (i + 1))) C(unitInterval, ℂ)) := by
    rw [ex2FlatEquiv_ex2RemarkUnitaryEps]
    refine congrArg
      (fun d : Fin (ex2Size k (i + 1)) → unitary C(unitInterval, ℂ) ↦ (diagUnitary d).1)
      (funext fun r ↦ ?_)
    simp only [A₀, Finset.mem_filter, Finset.mem_univ, true_and, m]
    split_ifs <;> · push_cast; rfl
  have hlb := expLength_stage_lower_bound x hk hm2 hη_pos hη_lt hmn
    (ex2RemarkUnitaryEps k i η) (ex2RemarkUnitaryEps_mem_pathComponentOne k i η)
    A₀ hA₀_pos hU_flat
  have hnorm_u : ‖(ex2RemarkUnitary k i).1 - (ex2RemarkUnitaryEps k i η).1‖ ≤ 2 * Real.pi * η := by
    have hiso : Isometry (ex2FlatEquiv k (i + 1)) :=
      NonUnitalStarAlgHom.isometry (ex2FlatEquiv k (i + 1)).toNonUnitalStarAlgHom
        (ex2FlatEquiv k (i + 1)).injective
    have hnorm_eq :
        ‖(ex2RemarkUnitary k i).1 - (ex2RemarkUnitaryEps k i η).1‖ =
          ‖ex2FlatEquiv k (i + 1) (ex2RemarkUnitary k i).1 -
            ex2FlatEquiv k (i + 1) (ex2RemarkUnitaryEps k i η).1‖ := by
      rw [← map_sub, hiso.norm_map_of_map_zero (map_zero _)]
    rw [hnorm_eq, ex2RemarkUnitary_def, ex2FlatEquiv_ex2RemarkUnitaryEps,
      ex2FlatEquiv_ex2RemarkUnitaryEps]
    refine norm_diagUnitary_sub_le _ _ (by positivity) fun r t ↦ ?_
    rw [phaseUnitary_eq_circleExp, phaseUnitary_eq_circleExp]
    refine (norm_circleExp_sub_le _ _).trans ?_
    have hnn : 0 ≤ 2 * Real.pi * η * (t : ℝ) := mul_nonneg (by positivity) t.2.1
    have hle : 2 * Real.pi * η * (t : ℝ) ≤ 2 * Real.pi * η :=
      mul_le_of_le_one_right (by positivity) t.2.2
    split_ifs
    · have heq : 2 * Real.pi * phaseFunC (-(((10 ^ k i : ℝ) - 1) / (10 ^ k i : ℝ) - 0), 0) t -
          2 * Real.pi * phaseFunC (-(((10 ^ k i : ℝ) - 1) / (10 ^ k i : ℝ) - η), 0) t =
          -(2 * Real.pi * η * (t : ℝ)) := by
        simp only [phaseFunC_apply, phaseFun]; ring
      rw [heq, abs_neg, abs_of_nonneg hnn]; exact hle
    · have heq : 2 * Real.pi * phaseFunC (1 / (10 ^ k i : ℝ) - 0, 0) t -
          2 * Real.pi * phaseFunC (1 / (10 ^ k i : ℝ) - η, 0) t =
          2 * Real.pi * η * (t : ℝ) := by
        simp only [phaseFunC_apply, phaseFun]; ring
      rw [heq, abs_of_nonneg hnn]; exact hle
  have hlt2 : 2 * Real.pi * η < 2 := by
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hη_eighth : η ≤ 1 / 8 := (min_le_left _ _).trans
      (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    nlinarith
  have hpert := expLength_seqConnect_perturb_ge x hmn (ex2RemarkUnitary_mem_pathComponentOne k i)
    (ex2RemarkUnitaryEps_mem_pathComponentOne k i η) hlt2 hnorm_u
  have hC_bound : C * η ≤ δ :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le).trans_eq
      (mul_div_cancel₀ _ hC_pos.ne')
  have hdiff : 2 * Real.pi * (((m : ℝ) - 1) / (m : ℝ)) - C * η =
      2 * Real.pi * (((m : ℝ) - 1) / (m : ℝ) - η) - (Real.pi / 2) * (2 * Real.pi * η) := by
    dsimp only [C]; ring
  dsimp only [m] at hlb hdiff
  push_cast at hlb hdiff
  change _ ≤ CStarAlgebra.expLength
      ⟨Unitary.mapStarAlgHom (CStarAlgebra.seqConnect (ex2StepMap x k) hmn)
          (ex2RemarkUnitary k i),
        Unitary.mapStarAlgHom_mem_pathComponentOne _
          (ex2RemarkUnitary_mem_pathComponentOne k i)⟩ + δ
  linarith

/-- For every `ε > 0`, there exists a unital simple $C^*$-algebra `A` and a unitary
`u ∈ CU(A) ∩ U₀(A)` with `CStarAlgebra.expLength ⟨u, hu⟩ ≥ 2 * π - ε`. -/
theorem exists_simpleCStarAlgebra_commutator_expLength_ge_two_pi_sub {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : Type) (_ : CStarAlgebra A),
      CStarAlgebra.IsSimpleCStarAlgebra A ∧
      ∃ u : unitary A, ∃ hu : u ∈ Subgroup.pathComponentOne (unitary A),
        u ∈ CStarAlgebra.unitaryCommutatorClosure A ∧
          2 * Real.pi - ε ≤ CStarAlgebra.expLength ⟨u, hu⟩ := by
  obtain ⟨x, k, hx_inj, hx_dense, hk⟩ := exists_ex2_witness
  have hsimple := isSimpleCStarAlgebra_ex2Limit hx_inj hx_dense hk
  obtain ⟨i, _, hu_comm, hge, hcel⟩ := remark_3_16 x hk hε
  let u_inf := Unitary.mapStarAlgHom (ex2Embed x k (i + 1)) (ex2RemarkUnitary k i)
  have hu_mem : u_inf ∈ Subgroup.pathComponentOne (unitary (ex2Limit x k)) :=
    Unitary.mapStarAlgHom_mem_pathComponentOne _ (ex2RemarkUnitary_mem_pathComponentOne k i)
  exact ⟨ex2Limit x k, inferInstance, hsimple, u_inf, hu_mem, hu_comm, hge.trans hcel⟩

end MainResults

end Papers.arxiv_1212_6809

end
