module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Lacruz, "Hardy-Littlewood
   inequalities for norms of positive operators on sequence spaces", arXiv:1208.3246,
   https://arxiv.org/abs/1208.3246. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1208_3246.Defs
public import TauCeti.Analysis.Normed.Lp.Dual
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Sequence-Space Inclusions, Duality, and Positive Transposes for `arXiv:1208.3246`

This module formalizes the sequence-space inclusion maps, standard dual identifications
$c_0^* \cong \ell_1$ and $\ell_p^* \cong \ell_{p^*}$, the $\ell_1$-operator norm identity
$\|T\|_{1,t} = \sup_j \|T e_j\|_t$, the transpose / adjoint operator $A^*$ for positive matrix
operators $A \in \mathcal{B}(\ell_p, \ell_q)$ across the full range $1 \le p, q \le \infty$,
and the row-norm duality chain
$$
  \sup_j \left(\sum_k b_{j,k}^t\right)^{1/t}
    = \sup_j \|B^* e_j\|_t
    = \|B^*\|_{1,t}
    = \|B\|_{t^*, \infty}
    \le \|B\|_{p,p}
$$
used in the proofs of Theorems 1 and 2 of Miguel Lacruz, *Hardy-Littlewood inequalities for
norms of positive operators on sequence spaces* (`arXiv:1208.3246`).

## Main definitions and results

- `Papers.arxiv_1208_3246.seqInclusion`, `Papers.arxiv_1208_3246.restrictOp`:
  contractive inclusions $\ell_p \hookrightarrow \ell_q$ ($p \le q$) and operator restrictions
  $\mathcal{B}(\ell_{p_2}, \ell_{q_1}) \to \mathcal{B}(\ell_{p_1}, \ell_{q_2})$.
- `Papers.arxiv_1208_3246.seqC0DualEquiv`, `Papers.arxiv_1208_3246.seqLpDualEquiv`:
  standard isometric dual identifications $c_0^* \cong \ell_1$ and $\ell_p^* \cong \ell_{p^*}$.
- `Papers.arxiv_1208_3246.opNorm_from_one_eq_iSup`:
  $\|T\|_{1,t} = \sup_j \|T e_j\|_t$ for every $T \in \mathcal{B}(\ell_1, \ell_t)$.
- `Papers.arxiv_1208_3246.transposeOp`, `Papers.arxiv_1208_3246.norm_transposeOp`,
  `Papers.arxiv_1208_3246.transposeOp_transposeOp`,
  `Papers.arxiv_1208_3246.transposeOp_eq_dualMap`:
  positive transpose operator $A^* \in \mathcal{B}(\ell_{q^*}, \ell_{p^*})$ with matrix entries
  $(A^*)_{k,j} = a_{j,k}$ and $\|A^*\|_{q^*, p^*} = \|A\|_{p,q}$ for all $1 \le p, q \le \infty$.
- `Papers.arxiv_1208_3246.rowTransposeOp`, `Papers.arxiv_1208_3246.iSup_row_rpow_tsum_le`:
  the paper's row-norm duality chain and conjugate exponent helpers.
-/

public section

open Filter TopologicalSpace Function Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_1208_3246

/-! ### 1. Sequence-Space Inclusions and Operator Restrictions -/

/-- For $0 < p \le q \le \infty$, the $\ell_q$ norm of a sequence $x \in \ell_p$ is bounded above
by its $\ell_p$ norm: $\|x\|_q \le \|x\|_p$. -/
theorem norm_le_norm_of_le {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hpq : p ≤ q) (x : SeqLp p) :
    ‖(⟨(x : ℕ → ℂ), (lp.memℓp x).of_exponent_ge hpq⟩ : SeqLp q)‖ ≤ ‖x‖ := by
  rcases eq_or_ne q ∞ with rfl | hq_top
  · refine lp.norm_le_of_forall_le (lp.norm_nonneg' x) fun k => ?_
    exact lp.norm_apply_le_norm hp0 x k
  · have hp_top : p ≠ ∞ := ne_top_of_le_ne_top hq_top hpq
    have hq0 : q ≠ 0 := (pos_iff_ne_zero.2 hp0 |>.trans_le hpq).ne'
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hpq_real : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq_top hpq
    rcases eq_or_lt_of_le (lp.norm_nonneg' x) with hx0 | hx_pos
    · refine lp.norm_le_of_forall_sum_le hq_pos (lp.norm_nonneg' x) fun s => ?_
      have hxk : ∀ k : ℕ, ‖x k‖ = 0 := fun k =>
        le_antisymm ((lp.norm_apply_le_norm hp0 x k).trans_eq hx0.symm) (norm_nonneg _)
      simp [hxk, Real.zero_rpow hq_pos.ne', ← hx0]
    · refine lp.norm_le_of_forall_sum_le hq_pos (lp.norm_nonneg' x) fun s => ?_
      have hdiv_le : ∑ k ∈ s, (‖x k‖ / ‖x‖) ^ q.toReal ≤ 1 := by
        have hstep : ∑ k ∈ s, (‖x k‖ / ‖x‖) ^ q.toReal ≤
            ∑ k ∈ s, (‖x k‖ / ‖x‖) ^ p.toReal := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h0 : 0 ≤ ‖x k‖ / ‖x‖ := div_nonneg (norm_nonneg _) hx_pos.le
          have h1 : ‖x k‖ / ‖x‖ ≤ 1 :=
            (div_le_one hx_pos).2 (lp.norm_apply_le_norm hp0 x k)
          exact Real.rpow_le_rpow_of_exponent_ge' h0 h1 hp_pos.le hpq_real
        refine hstep.trans ?_
        have hpull : ∑ k ∈ s, (‖x k‖ / ‖x‖) ^ p.toReal =
            (∑ k ∈ s, ‖x k‖ ^ p.toReal) / ‖x‖ ^ p.toReal := by
          simp_rw [Real.div_rpow (norm_nonneg _) hx_pos.le, Finset.sum_div]
        rw [hpull, div_le_one (Real.rpow_pos_of_pos hx_pos _)]
        exact lp.sum_rpow_le_norm_rpow hp_pos x s
      have hmul : ∑ k ∈ s, ‖x k‖ ^ q.toReal =
          (∑ k ∈ s, (‖x k‖ / ‖x‖) ^ q.toReal) * ‖x‖ ^ q.toReal := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Real.div_rpow (norm_nonneg _) hx_pos.le,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx_pos _).ne']
      calc
        ∑ k ∈ s, ‖(⟨(x : ℕ → ℂ), (lp.memℓp x).of_exponent_ge hpq⟩ : SeqLp q) k‖ ^ q.toReal
          = (∑ k ∈ s, (‖x k‖ / ‖x‖) ^ q.toReal) * ‖x‖ ^ q.toReal := hmul
        _ ≤ 1 * ‖x‖ ^ q.toReal := by
            gcongr
        _ = ‖x‖ ^ q.toReal := one_mul _

/-- The canonical contractive inclusion $\ell_p \hookrightarrow \ell_q$ for
$1 \le p \le q \le \infty$. -/
noncomputable def seqInclusion (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    SeqLp p →L[ℂ] SeqLp q :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨(x : ℕ → ℂ), (lp.memℓp x).of_exponent_ge hpq⟩
      map_add' := fun _ _ => by
        ext k
        rfl
      map_smul' := fun _ _ => by
        ext k
        rfl }
    1
    (fun x => by
      simpa [one_mul] using
        norm_le_norm_of_le (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hpq x)

@[simp]
theorem seqInclusion_apply (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (x : SeqLp p) (k : ℕ) :
    seqInclusion p q hpq x k = x k := by
  rfl

theorem norm_seqInclusion_le (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    ‖seqInclusion p q hpq‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private theorem seqInclusion_basisVec (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (k : ℕ) :
    seqInclusion p q hpq (basisVec p k) = basisVec q k := by
  ext j
  simp [seqInclusion_apply, basisVec_apply]

/-- Restrict an operator $B \in \mathcal{B}(\ell_{p_2}, \ell_{q_1})$ along contractive inclusions
$\ell_{p_1} \hookrightarrow \ell_{p_2}$ and $\ell_{q_1} \hookrightarrow \ell_{q_2}$ to obtain an
operator in $\mathcal{B}(\ell_{p_1}, \ell_{q_2})$ with the same matrix and norm at most $\|B\|$. -/
noncomputable def restrictOp (p₁ p₂ q₁ q₂ : ℝ≥0∞)
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) (B : SeqLp p₂ →L[ℂ] SeqLp q₁) :
    SeqLp p₁ →L[ℂ] SeqLp q₂ :=
  (seqInclusion q₁ q₂ hq).comp (B.comp (seqInclusion p₁ p₂ hp))

@[simp]
theorem restrictOp_apply (p₁ p₂ q₁ q₂ : ℝ≥0∞)
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) (B : SeqLp p₂ →L[ℂ] SeqLp q₁) (x : SeqLp p₁) (j : ℕ) :
    restrictOp p₁ p₂ q₁ q₂ hp hq B x j = B (seqInclusion p₁ p₂ hp x) j := by
  rfl

@[simp]
theorem matrixEntry_restrictOp (p₁ p₂ q₁ q₂ : ℝ≥0∞)
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) (B : SeqLp p₂ →L[ℂ] SeqLp q₁) (j k : ℕ) :
    matrixEntry (restrictOp p₁ p₂ q₁ q₂ hp hq B) j k = matrixEntry B j k := by
  rw [matrixEntry_def, restrictOp_apply, seqInclusion_basisVec, ← matrixEntry_def]

theorem norm_restrictOp_le (p₁ p₂ q₁ q₂ : ℝ≥0∞)
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) (B : SeqLp p₂ →L[ℂ] SeqLp q₁) :
    ‖restrictOp p₁ p₂ q₁ q₂ hp hq B‖ ≤ ‖B‖ := by
  calc
    ‖restrictOp p₁ p₂ q₁ q₂ hp hq B‖
      ≤ ‖seqInclusion q₁ q₂ hq‖ * ‖B.comp (seqInclusion p₁ p₂ hp)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖B‖ * ‖seqInclusion p₁ p₂ hp‖) := by
        gcongr
        · exact norm_seqInclusion_le q₁ q₂ hq
        · exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖B‖ * 1) := by
        gcongr
        exact norm_seqInclusion_le p₁ p₂ hp
    _ = ‖B‖ := by ring

theorem isPositiveOperator_restrictOp {p₁ p₂ q₁ q₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) {B : SeqLp p₂ →L[ℂ] SeqLp q₁}
    (hB : IsPositiveOperator B) :
    IsPositiveOperator (restrictOp p₁ p₂ q₁ q₂ hp hq B) := by
  rw [isPositiveOperator_iff] at hB ⊢
  refine ⟨?_, ?_⟩
  · rw [hasNonnegEntries_iff]
    intro j k
    simpa [matrixEntry_restrictOp] using (hasNonnegEntries_iff B).1 hB.1 j k
  · rw [isMatrixRepresented_iff]
    intro x j
    have hsum := (isMatrixRepresented_iff B).1 hB.2 (seqInclusion p₁ p₂ hp x) j
    simpa [restrictOp_apply, matrixEntry_restrictOp, seqInclusion_apply] using hsum

/-! ### 2. Dual Space Identifications ($c_0^* \cong \ell_1$ and $\ell_p^* \cong \ell_{p^*}$) -/

/-- The canonical isometric isomorphism $\ell_1 \simeq_{\mathrm{li}} c_0^*$. -/
noncomputable def seqC0DualEquiv : SeqLp 1 ≃ₗᵢ[ℂ] StrongDual ℂ SeqC0 :=
  ZeroAtInftyContinuousMap.dualEquiv ℂ ℕ

theorem seqC0DualEquiv_apply (a : SeqLp 1) (f : SeqC0) :
    seqC0DualEquiv a f = ∑' k : ℕ, a k * f k :=
  ZeroAtInftyContinuousMap.dualEquiv_apply a f

theorem seqC0DualEquiv_symm_apply (Λ : StrongDual ℂ SeqC0) (k : ℕ) :
    seqC0DualEquiv.symm Λ k = Λ (ZeroAtInftyContinuousMap.single k (1 : ℂ)) :=
  ZeroAtInftyContinuousMap.dualEquiv_symm_apply Λ k

/-- The canonical isometric isomorphism $\ell_{p^*} \simeq_{\mathrm{li}} \ell_p^*$ for
$1 \le p < \infty$ with conjugate exponent $p^*$. -/
noncomputable def seqLpDualEquiv (p p' : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [p'.HolderConjugate p] (hp : p ≠ ∞) :
    SeqLp p' ≃ₗᵢ[ℂ] StrongDual ℂ (SeqLp p) :=
  lp.dualEquiv ℂ ℕ p' p hp

theorem seqLpDualEquiv_apply (p p' : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [p'.HolderConjugate p] (hp : p ≠ ∞) (a : SeqLp p') (x : SeqLp p) :
    seqLpDualEquiv p p' hp a x = ∑' k : ℕ, a k * x k :=
  lp.dualEquiv_apply hp a x

theorem seqLpDualEquiv_symm_apply (p p' : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [p'.HolderConjugate p] (hp : p ≠ ∞) (f : StrongDual ℂ (SeqLp p)) (k : ℕ) :
    (seqLpDualEquiv p p' hp).symm f k = f (basisVec p k) := by
  rw [basisVec_def]
  exact lp.dualEquiv_symm_apply hp f k

/-! ### 3. Operator Norm from $\ell_1$: $\|T\|_{1,t} = \sup_j \|T e_j\|_t$ -/

/-- For any bounded linear operator $T \in \mathcal{B}(\ell_1, \ell_t)$, the family of basis image
norms $(\|T e_j\|_t)_{j \in \mathbb{N}}$ is bounded above by $\|T\|$. -/
theorem bddAbove_norm_apply_basisVec {t : ℝ≥0∞} [Fact (1 ≤ t)]
    (T : SeqLp 1 →L[ℂ] SeqLp t) :
    BddAbove (Set.range fun j : ℕ => ‖T (basisVec 1 j)‖) := by
  refine ⟨‖T‖, ?_⟩
  rintro _ ⟨j, rfl⟩
  simpa [norm_basisVec zero_lt_one] using T.le_opNorm (basisVec 1 j)

/-- The operator norm of any $T \in \mathcal{B}(\ell_1, \ell_t)$ equals the supremum of the norms
of its columns: $\|T\|_{1,t} = \sup_j \|T e_j\|_t$. -/
theorem opNorm_from_one_eq_iSup {t : ℝ≥0∞} [Fact (1 ≤ t)]
    (T : SeqLp 1 →L[ℂ] SeqLp t) :
    ‖T‖ = ⨆ j : ℕ, ‖T (basisVec 1 j)‖ := by
  have hbdd := bddAbove_norm_apply_basisVec T
  refine le_antisymm ?_ ?_
  · have hM_nonneg : 0 ≤ ⨆ j : ℕ, ‖T (basisVec 1 j)‖ :=
      (norm_nonneg _).trans (le_ciSup hbdd 0)
    refine ContinuousLinearMap.opNorm_le_bound T hM_nonneg fun x => ?_
    have hx_sum : HasSum (fun j : ℕ => lp.single 1 j (x j)) x :=
      lp.hasSum_single ENNReal.one_ne_top x
    have hTx : HasSum (fun j : ℕ => x j • T (basisVec 1 j)) (T x) := by
      refine (hx_sum.map T T.continuous).congr_fun fun j => ?_
      dsimp only [Function.comp_apply]
      rw [single_eq_smul_basisVec, map_smul]
    have hx_summ : Summable (fun j : ℕ => ‖x j‖) := by
      simpa using (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
    have hnorm_summ : Summable (fun j : ℕ => ‖x j • T (basisVec 1 j)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
        (hx_summ.mul_left (⨆ i : ℕ, ‖T (basisVec 1 i)‖))
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_ciSup hbdd j) (norm_nonneg _)
    have hx_norm : ∑' j : ℕ, ‖x j‖ = ‖x‖ := by
      have h := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) x
      simpa using h.symm
    calc
      ‖T x‖ = ‖∑' j : ℕ, x j • T (basisVec 1 j)‖ := by rw [hTx.tsum_eq]
      _ ≤ ∑' j : ℕ, ‖x j • T (basisVec 1 j)‖ := norm_tsum_le_tsum_norm hnorm_summ
      _ ≤ ∑' j : ℕ, (⨆ i : ℕ, ‖T (basisVec 1 i)‖) * ‖x j‖ := by
          refine Summable.tsum_le_tsum (fun j => ?_) hnorm_summ
            (hx_summ.mul_left (⨆ i : ℕ, ‖T (basisVec 1 i)‖))
          rw [norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_right (le_ciSup hbdd j) (norm_nonneg _)
      _ = (⨆ i : ℕ, ‖T (basisVec 1 i)‖) * ∑' j : ℕ, ‖x j‖ := tsum_mul_left
      _ = (⨆ i : ℕ, ‖T (basisVec 1 i)‖) * ‖x‖ := by rw [hx_norm]
  · refine ciSup_le fun j => ?_
    simpa [norm_basisVec zero_lt_one] using T.le_opNorm (basisVec 1 j)

/-! ### 4. Transpose / Adjoint Operator for Positive Operators ($1 \le p, q \le \infty$) -/

private theorem isDiffExponent_one_of_holderConjugate {q q' : ℝ≥0∞}
    [q.HolderConjugate q'] :
    IsDiffExponent q 1 q' := by
  rw [isDiffExponent_iff, inv_one, add_comm]
  exact ENNReal.HolderConjugate.inv_add_inv_eq_one q q'

private theorem summable_norm_mul_of_holderConjugate {q q' : ℝ≥0∞}
    [q.HolderConjugate q'] (u : SeqLp q) (y : SeqLp q') :
    Summable (fun j : ℕ => ‖u j‖ * ‖y j‖) := by
  have hdiff : IsDiffExponent q 1 q' := isDiffExponent_one_of_holderConjugate
  have hmem : Memℓp (fun j : ℕ => y j * u j) 1 :=
    memℓp_mul_of_isDiffExponent one_ne_zero hdiff y u
  have hsumm := hmem.summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
  simpa [norm_mul, mul_comm] using hsumm

private theorem tsum_norm_mul_le_of_holderConjugate {q q' : ℝ≥0∞}
    [q.HolderConjugate q'] (u : SeqLp q) (y : SeqLp q') :
    ∑' j : ℕ, ‖u j‖ * ‖y j‖ ≤ ‖u‖ * ‖y‖ := by
  have hdiff : IsDiffExponent q 1 q' := isDiffExponent_one_of_holderConjugate
  refine Real.tsum_le_of_sum_range_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    fun n => ?_
  have hbound := sum_mul_rpow_le_of_isDiffExponent
    (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) hdiff y u (Finset.range n)
  simpa [norm_mul, mul_comm] using hbound

/-- For any bounded linear operator $A \in \mathcal{B}(\ell_p, \ell_q)$ and $y \in \ell_{q^*}$,
the product $j \mapsto \|a_{j,k}\| \|y_j\|$ is summable for every column index $k$. -/
theorem summable_norm_matrixEntry_mul {p q q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate q']
    (A : SeqLp p →L[ℂ] SeqLp q) (y : SeqLp q') (k : ℕ) :
    Summable (fun j : ℕ => ‖matrixEntry A j k‖ * ‖y j‖) := by
  simpa [matrixEntry_def] using summable_norm_mul_of_holderConjugate (A (basisVec p k)) y

/-- For any bounded linear operator $A \in \mathcal{B}(\ell_p, \ell_q)$ and $y \in \ell_{q^*}$,
the transpose series $\sum_j a_{j,k} y_j$ converges absolutely for every $k$. -/
theorem summable_matrixEntry_mul {p q q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate q']
    (A : SeqLp p →L[ℂ] SeqLp q) (y : SeqLp q') (k : ℕ) :
    Summable (fun j : ℕ => matrixEntry A j k * y j) := by
  refine Summable.of_norm ?_
  simpa [norm_mul] using summable_norm_matrixEntry_mul A y k

private theorem norm_apply_finset_sum_nonneg {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {A : SeqLp p →L[ℂ] SeqLp q}
    (hA : HasNonnegEntries A) (s : Finset ℕ) (c : ℕ → ℝ) (hc : ∀ k ∈ s, 0 ≤ c k) (j : ℕ) :
    ‖A (∑ k ∈ s, (c k : ℂ) • basisVec p k) j‖ =
      ∑ k ∈ s, realMatrixEntry A j k * c k := by
  rw [apply_sum_single_eq_sum_matrixEntry]
  have hreal : ∑ k ∈ s, matrixEntry A j k * (c k : ℂ) =
      ((∑ k ∈ s, realMatrixEntry A j k * c k : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hA.matrixEntry_eq_ofReal, Complex.ofReal_mul]
  rw [hreal, Complex.norm_real, Real.norm_of_nonneg]
  exact Finset.sum_nonneg fun k hk =>
    mul_nonneg (hA.realMatrixEntry_nonneg j k) (hc k hk)

private theorem sum_transpose_rpow_le {p q p' q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    {A : SeqLp p →L[ℂ] SeqLp q} (hA : HasNonnegEntries A)
    (hp'_top : p' ≠ ∞) (y : SeqLp q') (s : Finset ℕ) :
    ∑ k ∈ s, ‖∑' j : ℕ, matrixEntry A j k * y j‖ ^ p'.toReal ≤ (‖A‖ * ‖y‖) ^ p'.toReal := by
  have hp'0 : p' ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p')).ne'
  have hp'_pos : 0 < p'.toReal := ENNReal.toReal_pos hp'0 hp'_top
  let w : ℕ → ℝ := fun k => ∑' j : ℕ, realMatrixEntry A j k * ‖y j‖
  have hw_summ : ∀ k : ℕ, Summable (fun j : ℕ => realMatrixEntry A j k * ‖y j‖) := fun k => by
    simpa [hA.norm_matrixEntry] using summable_norm_matrixEntry_mul A y k
  have hw_nonneg : ∀ k : ℕ, 0 ≤ w k := fun k =>
    tsum_nonneg fun j => mul_nonneg (hA.realMatrixEntry_nonneg j k) (norm_nonneg _)
  have hz_le_w : ∀ k : ℕ, ‖∑' j : ℕ, matrixEntry A j k * y j‖ ≤ w k := fun k => by
    calc
      ‖∑' j : ℕ, matrixEntry A j k * y j‖
        ≤ ∑' j : ℕ, ‖matrixEntry A j k * y j‖ :=
          norm_tsum_le_tsum_norm (by simpa [norm_mul] using summable_norm_matrixEntry_mul A y k)
      _ = w k := by
          refine tsum_congr fun j => ?_
          rw [norm_mul, hA.norm_matrixEntry]
  have hle_w : ∑ k ∈ s, ‖∑' j : ℕ, matrixEntry A j k * y j‖ ^ p'.toReal ≤
      ∑ k ∈ s, w k ^ p'.toReal := by
    refine Finset.sum_le_sum fun k _ => ?_
    exact Real.rpow_le_rpow (norm_nonneg _) (hz_le_w k) hp'_pos.le
  refine hle_w.trans ?_
  have hpairing : ∀ (c : ℕ → ℝ) (hc : ∀ k ∈ s, 0 ≤ c k),
      ∑ k ∈ s, c k * w k ≤ ‖A‖ * ‖∑ k ∈ s, (c k : ℂ) • basisVec p k‖ * ‖y‖ := by
    intro c hc
    let x : SeqLp p := ∑ k ∈ s, (c k : ℂ) • basisVec p k
    have hswap : ∑ k ∈ s, c k * w k = ∑' j : ℕ, ‖A x j‖ * ‖y j‖ := by
      calc
        ∑ k ∈ s, c k * w k
          = ∑ k ∈ s, ∑' j : ℕ, c k * (realMatrixEntry A j k * ‖y j‖) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            exact tsum_mul_left.symm
        _ = ∑' j : ℕ, ∑ k ∈ s, c k * (realMatrixEntry A j k * ‖y j‖) := by
            exact (Summable.tsum_finsetSum fun k _ => (hw_summ k).mul_left (c k)).symm
        _ = ∑' j : ℕ, ‖A x j‖ * ‖y j‖ := by
            refine tsum_congr fun j => ?_
            rw [norm_apply_finset_sum_nonneg hA s c hc j, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
    rw [hswap]
    calc
      ∑' j : ℕ, ‖A x j‖ * ‖y j‖ ≤ ‖A x‖ * ‖y‖ :=
        tsum_norm_mul_le_of_holderConjugate (A x) y
      _ ≤ (‖A‖ * ‖x‖) * ‖y‖ := by
          gcongr
          exact A.le_opNorm x
  rcases eq_or_ne p' 1 with rfl | hp'1
  · have hp_top : p = ∞ :=
      (ENNReal.HolderConjugate.eq_top_iff_eq_one (p := p) (q := 1)).2 rfl
    subst hp_top
    let c : ℕ → ℝ := fun _ => 1
    have hx_norm : ‖(∑ k ∈ s, (c k : ℂ) • basisVec ∞ k)‖ ≤ 1 := by
      refine lp.norm_le_of_forall_le zero_le_one fun i => ?_
      rw [lp.coeFn_sum, Finset.sum_apply]
      have hcoord : (∑ k ∈ s, ((c k : ℂ) • basisVec ∞ k) i) =
          if i ∈ s then (1 : ℂ) else 0 := by
        simp [c, basisVec_apply]
      rw [hcoord]
      split_ifs <;> simp
    have h1 := hpairing c (fun _ _ => zero_le_one)
    calc
      ∑ k ∈ s, w k ^ (1 : ℝ≥0∞).toReal = ∑ k ∈ s, c k * w k := by simp [c]
      _ ≤ ‖A‖ * ‖∑ k ∈ s, (c k : ℂ) • basisVec ∞ k‖ * ‖y‖ := h1
      _ ≤ ‖A‖ * 1 * ‖y‖ := by gcongr
      _ = (‖A‖ * ‖y‖) ^ (1 : ℝ≥0∞).toReal := by simp
  · have hp'_gt_one : 1 < p' := lt_of_le_of_ne (Fact.out : 1 ≤ p') hp'1.symm
    have hp_top : p ≠ ∞ :=
      (ENNReal.HolderConjugate.ne_top_iff_ne_one (p := p) (q := p')).2 hp'1
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hconj_real : p.toReal.HolderConjugate p'.toReal := by
      have hinv := ENNReal.HolderConjugate.inv_add_inv_eq_one p p'
      have hinv_real : p.toReal⁻¹ + p'.toReal⁻¹ = 1 := by
        have h := congrArg ENNReal.toReal hinv
        rw [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hp0) (ENNReal.inv_ne_top.2 hp'0),
          ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at h
        exact h
      have hpr_gt_one : 1 < p.toReal := by
        have hp_gt_one : 1 < p :=
          (ENNReal.HolderConjugate.lt_top_iff_one_lt (p := p') (q := p)).1 hp'_top.lt_top
        have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp_gt_one
        simpa using this
      exact Real.holderConjugate_iff.2 ⟨hpr_gt_one, hinv_real⟩
    let c : ℕ → ℝ := fun k => w k ^ (p'.toReal - 1)
    let x : SeqLp p := ∑ k ∈ s, (c k : ℂ) • basisVec p k
    let S : ℝ := ∑ k ∈ s, w k ^ p'.toReal
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun k _ => Real.rpow_nonneg (hw_nonneg k) _
    have hc_nonneg : ∀ k ∈ s, 0 ≤ c k := fun k _ => Real.rpow_nonneg (hw_nonneg k) _
    have hS_eq : S = ∑ k ∈ s, c k * w k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [c]
      rcases eq_or_lt_of_le (hw_nonneg k) with hwk0 | hwk_pos
      · rw [← hwk0, Real.zero_rpow hp'_pos.ne', mul_zero]
      · conv_lhs => rw [show p'.toReal = (p'.toReal - 1) + 1 by ring]
        rw [Real.rpow_add hwk_pos, Real.rpow_one]
    have hx_coord : ∀ i : ℕ, ‖x i‖ = if i ∈ s then c i else 0 := fun i => by
      have hval : x i = if i ∈ s then (c i : ℂ) else 0 := by
        change (∑ k ∈ s, (c k : ℂ) • basisVec p k) i = if i ∈ s then (c i : ℂ) else 0
        rw [lp.coeFn_sum, Finset.sum_apply]
        have hterm : ∀ k ∈ s, ((c k : ℂ) • basisVec p k) i =
            if i = k then (c k : ℂ) else 0 := fun k _ => by
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisVec_apply]
          split_ifs <;> simp
        rw [Finset.sum_congr rfl hterm]
        simp
      rw [hval]
      split_ifs with hi
      · rw [Complex.norm_real, Real.norm_of_nonneg (hc_nonneg i hi)]
      · simp
    have hpow_eq : (p'.toReal - 1) * p.toReal = p'.toReal := by
      have hne1 : p.toReal ≠ 0 := hp_pos.ne'
      have hne2 : p'.toReal ≠ 0 := hp'_pos.ne'
      have hinv := hconj_real.inv_add_inv_eq_one
      field_simp at hinv ⊢
      linarith
    have hx_norm : ‖x‖ = S ^ (1 / p.toReal) := by
      rw [lp.norm_eq_tsum_rpow hp_pos x]
      congr 1
      have htsum : ∑' i : ℕ, ‖x i‖ ^ p.toReal = ∑ i ∈ s, ‖x i‖ ^ p.toReal := by
        refine tsum_eq_sum fun i hi => ?_
        simp [hx_coord i, hi, Real.zero_rpow hp_pos.ne']
      rw [htsum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hx_coord i, ite_eq_left hi]
      dsimp [c]
      rw [← Real.rpow_mul (hw_nonneg i), hpow_eq]
    have hS_le : S ≤ (‖A‖ * ‖y‖) * S ^ (1 / p.toReal) := by
      have h1 : S ≤ ‖A‖ * ‖x‖ * ‖y‖ := hS_eq.symm ▸ hpairing c hc_nonneg
      rw [hx_norm] at h1
      linarith
    change S ≤ (‖A‖ * ‖y‖) ^ p'.toReal
    rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
    · rw [← hS0]
      exact Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _
    · have hS_div : S ^ (1 / p'.toReal) ≤ ‖A‖ * ‖y‖ := by
        have hpos_pow : 0 < S ^ (1 / p.toReal) := Real.rpow_pos_of_pos hS_pos _
        have h1 : S / S ^ (1 / p.toReal) ≤ ‖A‖ * ‖y‖ := (div_le_iff₀ hpos_pow).2 hS_le
        have h2 : S / S ^ (1 / p.toReal) = S ^ (1 / p'.toReal) := by
          calc
            S / S ^ (1 / p.toReal)
              = S ^ (1 : ℝ) / S ^ (1 / p.toReal) := by rw [Real.rpow_one]
            _ = S ^ (1 - 1 / p.toReal) := (Real.rpow_sub hS_pos 1 (1 / p.toReal)).symm
            _ = S ^ (1 / p'.toReal) := by
                congr 1
                have hinv := hconj_real.inv_add_inv_eq_one
                rw [one_div, one_div]
                linarith
        rwa [← h2]
      calc
        S = (S ^ (1 / p'.toReal)) ^ p'.toReal := by
            rw [← Real.rpow_mul hS_pos.le, one_div_mul_cancel hp'_pos.ne', Real.rpow_one]
        _ ≤ (‖A‖ * ‖y‖) ^ p'.toReal :=
            Real.rpow_le_rpow (Real.rpow_nonneg hS_pos.le _) hS_div hp'_pos.le

private theorem memℓp_transpose {p q p' q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    {A : SeqLp p →L[ℂ] SeqLp q} (hA : HasNonnegEntries A) (y : SeqLp q') :
    Memℓp (fun k : ℕ => ∑' j : ℕ, matrixEntry A j k * y j) p' := by
  rcases eq_or_ne p' ∞ with rfl | hp'_top
  · refine memℓp_infty ⟨‖A‖ * ‖y‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    calc
      ‖∑' j : ℕ, matrixEntry A j k * y j‖
        ≤ ∑' j : ℕ, ‖matrixEntry A j k * y j‖ :=
          norm_tsum_le_tsum_norm (by simpa [norm_mul] using summable_norm_matrixEntry_mul A y k)
      _ = ∑' j : ℕ, ‖A (basisVec p k) j‖ * ‖y j‖ := by
          refine tsum_congr fun j => ?_
          rw [norm_mul, matrixEntry_def]
      _ ≤ ‖A (basisVec p k)‖ * ‖y‖ :=
          tsum_norm_mul_le_of_holderConjugate (A (basisVec p k)) y
      _ ≤ (‖A‖ * ‖basisVec p k‖) * ‖y‖ := by
          gcongr
          exact A.le_opNorm (basisVec p k)
      _ = ‖A‖ * ‖y‖ := by
          rw [norm_basisVec (zero_lt_one.trans_le (Fact.out : 1 ≤ p)), mul_one]
  · exact memℓp_gen' (sum_transpose_rpow_le hA hp'_top y)

private theorem norm_transpose_seq_le {p q p' q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    {A : SeqLp p →L[ℂ] SeqLp q} (hA : HasNonnegEntries A) (y : SeqLp q') :
    ‖(⟨fun k : ℕ => ∑' j : ℕ, matrixEntry A j k * y j, memℓp_transpose hA y⟩ : SeqLp p')‖ ≤
      ‖A‖ * ‖y‖ := by
  rcases eq_or_ne p' ∞ with rfl | hp'_top
  · refine lp.norm_le_of_forall_le (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun k => ?_
    calc
      ‖∑' j : ℕ, matrixEntry A j k * y j‖
        ≤ ∑' j : ℕ, ‖matrixEntry A j k * y j‖ :=
          norm_tsum_le_tsum_norm (by simpa [norm_mul] using summable_norm_matrixEntry_mul A y k)
      _ = ∑' j : ℕ, ‖A (basisVec p k) j‖ * ‖y j‖ := by
          refine tsum_congr fun j => ?_
          rw [norm_mul, matrixEntry_def]
      _ ≤ ‖A (basisVec p k)‖ * ‖y‖ :=
          tsum_norm_mul_le_of_holderConjugate (A (basisVec p k)) y
      _ ≤ (‖A‖ * ‖basisVec p k‖) * ‖y‖ := by
          gcongr
          exact A.le_opNorm (basisVec p k)
      _ = ‖A‖ * ‖y‖ := by
          rw [norm_basisVec (zero_lt_one.trans_le (Fact.out : 1 ≤ p)), mul_one]
  · have hp'_pos : 0 < p'.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p')).ne' hp'_top
    exact lp.norm_le_of_forall_sum_le hp'_pos
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (sum_transpose_rpow_le hA hp'_top y)

/-- The positive transpose (adjoint) operator $A^* \in \mathcal{B}(\ell_{q^*}, \ell_{p^*})$ of a
positive matrix operator $A \in \mathcal{B}(\ell_p, \ell_q)$ for $1 \le p, q \le \infty$, defined
by $(A^* y)_k = \sum_{j=0}^\infty a_{j,k} y_j$. -/
noncomputable def transposeOp {p q : ℝ≥0∞} (p' q' : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    {A : SeqLp p →L[ℂ] SeqLp q} (hA : IsPositiveOperator A) :
    SeqLp q' →L[ℂ] SeqLp p' :=
  LinearMap.mkContinuous
    { toFun := fun y =>
        ⟨fun k : ℕ => ∑' j : ℕ, matrixEntry A j k * y j,
          memℓp_transpose ((isPositiveOperator_iff A).1 hA).1 y⟩
      map_add' := fun y₁ y₂ => by
        ext k
        change (∑' j : ℕ, matrixEntry A j k * (y₁ j + y₂ j)) =
          (∑' j : ℕ, matrixEntry A j k * y₁ j) + (∑' j : ℕ, matrixEntry A j k * y₂ j)
        simp_rw [mul_add]
        exact (summable_matrixEntry_mul A y₁ k).tsum_add (summable_matrixEntry_mul A y₂ k)
      map_smul' := fun c y => by
        ext k
        change (∑' j : ℕ, matrixEntry A j k * (c * y j)) =
          c * ∑' j : ℕ, matrixEntry A j k * y j
        simp_rw [mul_left_comm]
        exact tsum_mul_left }
    ‖A‖
    (fun y => norm_transpose_seq_le ((isPositiveOperator_iff A).1 hA).1 y)

@[simp]
theorem transposeOp_apply {p q p' q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    {A : SeqLp p →L[ℂ] SeqLp q} (hA : IsPositiveOperator A) (y : SeqLp q') (k : ℕ) :
    transposeOp p' q' hA y k = ∑' j : ℕ, matrixEntry A j k * y j := by
  rfl

@[simp]
theorem matrixEntry_transposeOp {p q p' q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    {A : SeqLp p →L[ℂ] SeqLp q} (hA : IsPositiveOperator A) (k j : ℕ) :
    matrixEntry (transposeOp p' q' hA) k j = matrixEntry A j k := by
  rw [matrixEntry_def, transposeOp_apply, tsum_eq_single j]
  · simp [basisVec_apply]
  · intro i hij
    simp [basisVec_apply, hij]

theorem realMatrixEntry_transposeOp {p q p' q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    {A : SeqLp p →L[ℂ] SeqLp q} (hA : IsPositiveOperator A) (k j : ℕ) :
    realMatrixEntry (transposeOp p' q' hA) k j = realMatrixEntry A j k := by
  simp [realMatrixEntry_def, matrixEntry_transposeOp]

theorem isPositiveOperator_transposeOp {p q : ℝ≥0∞} (p' q' : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    {A : SeqLp p →L[ℂ] SeqLp q} (hA : IsPositiveOperator A) :
    IsPositiveOperator (transposeOp p' q' hA) := by
  rw [isPositiveOperator_iff] at hA ⊢
  refine ⟨?_, ?_⟩
  · rw [hasNonnegEntries_iff]
    intro k j
    simpa [matrixEntry_transposeOp] using (hasNonnegEntries_iff A).1 hA.1 j k
  · rw [isMatrixRepresented_iff]
    intro y k
    rw [transposeOp_apply]
    simp_rw [matrixEntry_transposeOp]
    exact (summable_matrixEntry_mul A y k).hasSum

theorem norm_transposeOp_le {p q p' q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    {A : SeqLp p →L[ℂ] SeqLp q} (hA : IsPositiveOperator A) :
    ‖transposeOp p' q' hA‖ ≤ ‖A‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _

/-- Taking the transpose twice recovers a positive matrix operator: $(A^*)^* = A$. -/
theorem transposeOp_transposeOp {p q p' q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    [p'.HolderConjugate p] [q'.HolderConjugate q]
    {A : SeqLp p →L[ℂ] SeqLp q} (hA : IsPositiveOperator A) :
    transposeOp q p (isPositiveOperator_transposeOp p' q' hA) = A := by
  ext x j
  rw [transposeOp_apply]
  simp_rw [matrixEntry_transposeOp]
  exact (((isPositiveOperator_iff A).1 hA).2.apply_eq_tsum x j).symm

/-- For every positive operator $A \in \mathcal{B}(\ell_p, \ell_q)$ ($1 \le p, q \le \infty$),
its transpose $A^* \in \mathcal{B}(\ell_{q^*}, \ell_{p^*})$ has the same operator norm:
$\|A^*\|_{q^*, p^*} = \|A\|_{p,q}$. -/
theorem norm_transposeOp {p q p' q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    {A : SeqLp p →L[ℂ] SeqLp q} (hA : IsPositiveOperator A) :
    ‖transposeOp p' q' hA‖ = ‖A‖ := by
  have : p'.HolderConjugate p := (inferInstance : p.HolderConjugate p').symm
  have : q'.HolderConjugate q := (inferInstance : q.HolderConjugate q').symm
  refine le_antisymm (norm_transposeOp_le hA) ?_
  calc
    ‖A‖ = ‖transposeOp q p (isPositiveOperator_transposeOp p' q' hA)‖ := by
      rw [transposeOp_transposeOp hA]
    _ ≤ ‖transposeOp p' q' hA‖ :=
      norm_transposeOp_le (isPositiveOperator_transposeOp p' q' hA)

/-- When $1 \le p, q < \infty$, `transposeOp p' q' hA` agrees with the Banach-space adjoint of $A$
under the canonical dual identifications $\ell_p^* \cong \ell_{p^*}$ and
$\ell_q^* \cong \ell_{q^*}$. -/
theorem transposeOp_eq_dualMap {p q p' q' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    [p'.HolderConjugate p] [q'.HolderConjugate q]
    (hp : p ≠ ∞) (hq : q ≠ ∞) {A : SeqLp p →L[ℂ] SeqLp q} (hA : IsPositiveOperator A)
    (y : SeqLp q') (x : SeqLp p) :
    (lp.dualEquiv ℂ ℕ p' p hp) (transposeOp p' q' hA y) x =
      (lp.dualEquiv ℂ ℕ q' q hq) y (A x) := by
  let f : StrongDual ℂ (SeqLp p) := (lp.dualEquiv ℂ ℕ p' p hp) (transposeOp p' q' hA y)
  let g : StrongDual ℂ (SeqLp p) := ((lp.dualEquiv ℂ ℕ q' q hq) y).comp A
  change f x = g x
  have hf := f.hasSum_smul_lp_single hp x
  have hg := g.hasSum_smul_lp_single hp x
  have hsingle : ∀ k : ℕ, f (lp.single p k 1) = g (lp.single p k 1) := fun k => by
    dsimp [f, g]
    rw [lp.dualEquiv_apply_single, mul_one, transposeOp_apply, lp.dualEquiv_apply]
    refine tsum_congr fun j => ?_
    rw [mul_comm, matrixEntry_def, basisVec_def]
  have hf' : HasSum (fun k : ℕ => x k • g (lp.single p k 1)) (f x) :=
    hf.congr_fun fun k => by rw [hsingle k]
  exact hf'.unique hg

/-! ### 5. Conjugate Exponent Helpers and the Row-Norm Duality Chain -/

/-- The Hölder conjugate exponent $p^* = (1 - p^{-1})^{-1}$ in $\mathbb{R}_{\ge 0\infty}$. -/
noncomputable def conjExp (p : ℝ≥0∞) : ℝ≥0∞ :=
  (1 - p⁻¹)⁻¹

theorem conjExp_def (p : ℝ≥0∞) :
    conjExp p = (1 - p⁻¹)⁻¹ := by
  rfl

theorem holderConjugate_conjExp {p : ℝ≥0∞} (hp : 1 ≤ p) :
    p.HolderConjugate (conjExp p) := by
  rw [ENNReal.holderConjugate_iff, conjExp, inv_inv]
  have hle : p⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.2 hp
  exact add_tsub_cancel_of_le hle

theorem one_le_conjExp {p : ℝ≥0∞} (hp : 1 ≤ p) :
    1 ≤ conjExp p :=
  (holderConjugate_conjExp hp).symm.one_le

/-- Duality preserves the difference exponent relation $1 / r = 1 / q - 1 / p$:
if $1 / r + 1 / p = 1 / q$ then $1 / r + 1 / q^* = 1 / p^*$. -/
theorem isDiffExponent_conj {p q p' q' r : ℝ≥0∞}
    [Fact (1 ≤ p)] [p.HolderConjugate p'] [q.HolderConjugate q']
    (h : IsDiffExponent p q r) :
    IsDiffExponent q' p' r := by
  rw [isDiffExponent_iff] at h ⊢
  have hp_inv_ne_top : p⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.2 (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have h1 : p⁻¹ + (r⁻¹ + q'⁻¹) = p⁻¹ + p'⁻¹ := by
    calc
      p⁻¹ + (r⁻¹ + q'⁻¹) = (r⁻¹ + p⁻¹) + q'⁻¹ := by ac_rfl
      _ = q⁻¹ + q'⁻¹ := by rw [h]
      _ = 1 := ENNReal.HolderConjugate.inv_add_inv_eq_one q q'
      _ = p⁻¹ + p'⁻¹ := (ENNReal.HolderConjugate.inv_add_inv_eq_one p p').symm
  exact (ENNReal.add_right_inj hp_inv_ne_top).1 h1

/-- The positive row-transpose operator $B^* \in \mathcal{B}(\ell_1, \ell_t)$ obtained by
restricting $B \in \mathcal{B}(\ell_p, \ell_p)^+$ to $\mathcal{B}(\ell_{t^*}, \ell_\infty)$
(for $t^* \le p$) and taking the positive transpose. -/
noncomputable def rowTransposeOp {p : ℝ≥0∞} (t : ℝ≥0∞) {t' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ t)] [Fact (1 ≤ t')] [t.HolderConjugate t']
    (ht'p : t' ≤ p) {B : SeqLp p →L[ℂ] SeqLp p} (hB : IsPositiveOperator B) :
    SeqLp 1 →L[ℂ] SeqLp t :=
  have : t'.HolderConjugate t := (inferInstance : t.HolderConjugate t').symm
  have : (∞ : ℝ≥0∞).HolderConjugate 1 := by
    rw [ENNReal.holderConjugate_iff]
    simp
  transposeOp t 1 (isPositiveOperator_restrictOp (p₁ := t') (p₂ := p) (q₁ := p) (q₂ := ∞)
    ht'p le_top hB)

theorem rowTransposeOp_basisVec_apply {p t t' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ t)] [Fact (1 ≤ t')] [t.HolderConjugate t']
    (ht'p : t' ≤ p) {B : SeqLp p →L[ℂ] SeqLp p} (hB : IsPositiveOperator B) (j k : ℕ) :
    rowTransposeOp t ht'p hB (basisVec 1 j) k = matrixEntry B j k := by
  have : t'.HolderConjugate t := (inferInstance : t.HolderConjugate t').symm
  have : (∞ : ℝ≥0∞).HolderConjugate 1 := by
    rw [ENNReal.holderConjugate_iff]
    simp
  rw [← matrixEntry_def, rowTransposeOp, matrixEntry_transposeOp, matrixEntry_restrictOp]

theorem iSup_norm_rowTransposeOp_basisVec {p t t' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ t)] [Fact (1 ≤ t')] [t.HolderConjugate t']
    (ht'p : t' ≤ p) {B : SeqLp p →L[ℂ] SeqLp p} (hB : IsPositiveOperator B) :
    (⨆ j : ℕ, ‖rowTransposeOp t ht'p hB (basisVec 1 j)‖) = ‖rowTransposeOp t ht'p hB‖ :=
  (opNorm_from_one_eq_iSup (rowTransposeOp t ht'p hB)).symm

theorem norm_rowTransposeOp_eq_restrict {p t t' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ t)] [Fact (1 ≤ t')] [t.HolderConjugate t']
    (ht'p : t' ≤ p) {B : SeqLp p →L[ℂ] SeqLp p} (hB : IsPositiveOperator B) :
    ‖rowTransposeOp t ht'p hB‖ = ‖restrictOp t' p p ∞ ht'p le_top B‖ := by
  have : t'.HolderConjugate t := (inferInstance : t.HolderConjugate t').symm
  have : (∞ : ℝ≥0∞).HolderConjugate 1 := by
    rw [ENNReal.holderConjugate_iff]
    simp
  exact norm_transposeOp (isPositiveOperator_restrictOp (p₁ := t') (p₂ := p)
    (q₁ := p) (q₂ := ∞) ht'p le_top hB)

theorem norm_rowTransposeOp_le {p t t' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ t)] [Fact (1 ≤ t')] [t.HolderConjugate t']
    (ht'p : t' ≤ p) {B : SeqLp p →L[ℂ] SeqLp p} (hB : IsPositiveOperator B) :
    ‖rowTransposeOp t ht'p hB‖ ≤ ‖B‖ := by
  rw [norm_rowTransposeOp_eq_restrict]
  exact norm_restrictOp_le t' p p ∞ ht'p le_top B

theorem summable_row_rpow {p t t' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ t)] [Fact (1 ≤ t')] [t.HolderConjugate t']
    (ht'p : t' ≤ p) (ht_top : t ≠ ∞) {B : SeqLp p →L[ℂ] SeqLp p}
    (hB : IsPositiveOperator B) (j : ℕ) :
    Summable (fun k : ℕ => realMatrixEntry B j k ^ t.toReal) := by
  have ht_pos : 0 < t.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ t)).ne' ht_top
  have hsumm := (lp.memℓp (rowTransposeOp t ht'p hB (basisVec 1 j))).summable ht_pos
  refine hsumm.congr fun k => ?_
  rw [rowTransposeOp_basisVec_apply ht'p hB j k,
    ((isPositiveOperator_iff B).1 hB).1.norm_matrixEntry]

theorem norm_rowTransposeOp_basisVec_eq {p t t' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ t)] [Fact (1 ≤ t')] [t.HolderConjugate t']
    (ht'p : t' ≤ p) (ht_top : t ≠ ∞) {B : SeqLp p →L[ℂ] SeqLp p}
    (hB : IsPositiveOperator B) (j : ℕ) :
    ‖rowTransposeOp t ht'p hB (basisVec 1 j)‖ =
      (∑' k : ℕ, realMatrixEntry B j k ^ t.toReal) ^ (1 / t.toReal) := by
  have ht_pos : 0 < t.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ t)).ne' ht_top
  rw [lp.norm_eq_tsum_rpow ht_pos]
  congr 1
  refine tsum_congr fun k => ?_
  rw [rowTransposeOp_basisVec_apply ht'p hB j k,
    ((isPositiveOperator_iff B).1 hB).1.norm_matrixEntry]

/-- Each row $\ell_t$-norm of a positive operator $B \in \mathcal{B}(\ell_p, \ell_p)$ satisfies
$\left(\sum_k b_{j,k}^t\right)^{1/t} \le \|B\|_{p,p}$ whenever $t^* \le p$ and $t < \infty$. -/
theorem row_rpow_tsum_le {p t t' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ t)] [Fact (1 ≤ t')] [t.HolderConjugate t']
    (ht'p : t' ≤ p) (ht_top : t ≠ ∞) {B : SeqLp p →L[ℂ] SeqLp p}
    (hB : IsPositiveOperator B) (j : ℕ) :
    (∑' k : ℕ, realMatrixEntry B j k ^ t.toReal) ^ (1 / t.toReal) ≤ ‖B‖ := by
  rw [← norm_rowTransposeOp_basisVec_eq ht'p ht_top hB j]
  calc
    ‖rowTransposeOp t ht'p hB (basisVec 1 j)‖
      ≤ ⨆ i : ℕ, ‖rowTransposeOp t ht'p hB (basisVec 1 i)‖ :=
        le_ciSup (bddAbove_norm_apply_basisVec (rowTransposeOp t ht'p hB)) j
    _ = ‖rowTransposeOp t ht'p hB‖ := iSup_norm_rowTransposeOp_basisVec ht'p hB
    _ = ‖restrictOp t' p p ∞ ht'p le_top B‖ := norm_rowTransposeOp_eq_restrict ht'p hB
    _ ≤ ‖B‖ := norm_restrictOp_le t' p p ∞ ht'p le_top B

/-- The supremum of the row $\ell_t$-norms of $B \in \mathcal{B}(\ell_p, \ell_p)^+$ satisfies
$\sup_j \left(\sum_k b_{j,k}^t\right)^{1/t} \le \|B\|_{p,p}$ whenever $t^* \le p$ and
$t < \infty$. -/
theorem iSup_row_rpow_tsum_le {p t t' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ t)] [Fact (1 ≤ t')] [t.HolderConjugate t']
    (ht'p : t' ≤ p) (ht_top : t ≠ ∞) {B : SeqLp p →L[ℂ] SeqLp p}
    (hB : IsPositiveOperator B) :
    (⨆ j : ℕ, (∑' k : ℕ, realMatrixEntry B j k ^ t.toReal) ^ (1 / t.toReal)) ≤ ‖B‖ :=
  ciSup_le (row_rpow_tsum_le ht'p ht_top hB)

end Papers.arxiv_1208_3246
