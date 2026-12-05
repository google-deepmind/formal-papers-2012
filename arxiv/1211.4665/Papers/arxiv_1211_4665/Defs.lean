/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoi-To Wai, Wing-Kin Ma, "A Decentralized
   Method for Joint Admission Control and Beamforming in Coordinated Multicell Downlink",
   arXiv:1211.4665 (v1), https://arxiv.org/abs/1211.4665v1. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Definitions for Joint Admission Control and Beamforming (JACoB)

Core mathematical definitions and evaluation APIs for Wai and Ma, *A Decentralized Method for
Joint Admission Control and Beamforming in Coordinated Multicell Downlink* (`arXiv:1211.4665v1`,
compiled source `asilomar_revised_v2.tex`):

1. **Multicell downlink system model (`Section 2`)**: per-cell user partition `cellUsers`, received
   signal-to-interference-and-noise ratio `sinr` (`\eqref{eq:sinr}`), and coordinated beamforming
   power minimization feasibility `IsCoBFFeasible` (`\eqref{eq:mcbf}`).
2. **JACoB combinatorial and semidefinite formulations (`Section 3.1`)**: combinatorial user
   admission `IsAdmittedSubset`, rank-one outer product `rankOneOuter` and cone `IsRankOneCone`,
   normalized channel matrix `channelMat`, linearized SINR residual `sinrResidual`
   (`\eqref{eq:equiv}`), $\ell_0$ formulation `IsJacobL0Feasible` / `jacobL0Obj`
   (`\eqref{eq:mcadm}`), $\ell_1$-SDR relaxation `IsJacobL1Feasible` / `jacobL1Obj`
   (`\eqref{eq:mcadm_l1}`), and eliminated-`t` objective `jacobElimL1Obj` (`\eqref{eq:mcadm_bcd}`).
3. **One-sided Huber smoothing and decentralized BCD (`Section 3.2`)**: one-sided Huber loss
   `oneSidedHuber`, Huber-smoothed objective `jacobHuberObj` (`\eqref{eq:mcadm_huber}`), per-BS
   feasible set `bsFeasibleSet`, backhaul interference scalars `backhaulScalar`, and per-BS BCD
   subproblem `IsBcdSubproblemFeasible` / `bcdSubproblemObj` (`\eqref{eq:mcadm_bcd_1}`).
4. **Prescreening operator (`Section 4`)**: closed-form prescreening matrix `prescreenMat`
   (`\eqref{eq:prescreen}`).

## Main declarations

- `Papers.arxiv_1211_4665.cellUsers`, `Papers.arxiv_1211_4665.IsEqualCellPartition`
- `Papers.arxiv_1211_4665.sinr`, `Papers.arxiv_1211_4665.IsCoBFFeasible`
- `Papers.arxiv_1211_4665.IsAdmittedSubset`,
  `Papers.arxiv_1211_4665.IsJacobCombinatorialOptimal`
- `Papers.arxiv_1211_4665.channelMat`, `Papers.arxiv_1211_4665.rankOneOuter`,
  `Papers.arxiv_1211_4665.IsRankOneCone`, `Papers.arxiv_1211_4665.sinrResidual`
- `Papers.arxiv_1211_4665.IsJacobL0Feasible`, `Papers.arxiv_1211_4665.jacobL0Obj`
- `Papers.arxiv_1211_4665.IsJacobL1Feasible`, `Papers.arxiv_1211_4665.jacobL1Obj`,
  `Papers.arxiv_1211_4665.jacobElimL1Obj`
- `Papers.arxiv_1211_4665.oneSidedHuber`, `Papers.arxiv_1211_4665.jacobHuberObj`,
  `Papers.arxiv_1211_4665.bsFeasibleSet`, `Papers.arxiv_1211_4665.backhaulScalar`,
  `Papers.arxiv_1211_4665.IsBcdSubproblemFeasible`, `Papers.arxiv_1211_4665.bcdSubproblemObj`
- `Papers.arxiv_1211_4665.prescreenMat`

## Source correspondence

Read against `asilomar_revised_v2.tex` (`arXiv:1211.4665v1`):

- `asilomar_revised_v2.tex:267-290` (`\eqref{eq:sinr}`): `cellUsers`, `IsEqualCellPartition`,
  `sinr`.
- `asilomar_revised_v2.tex:303-310` (`\eqref{eq:mcbf}`): `cobfPower`, `bsBeamformerPower`,
  `IsCoBFFeasible`.
- `asilomar_revised_v2.tex:340-347`: `IsAdmittedSubset`, `IsJacobCombinatorialOptimal`.
- `asilomar_revised_v2.tex:358-375` (`\eqref{eq:equiv}`, `\eqref{eq:mcadm}`): `rankOneOuter`,
  `IsRankOneCone`, `channelMat`, `sinrResidual`, `l0Count`, `jacobL0Obj`, `IsJacobL0Feasible`.
- `asilomar_revised_v2.tex:400-407`, `436-442` (`\eqref{eq:mcadm_l1}`, `\eqref{eq:mcadm_bcd}`):
  `l1Norm`, `jacobL1Obj`, `IsJacobL1Feasible`, `jacobElimL1Obj`.
- `asilomar_revised_v2.tex:453-506` (`\eqref{eq:mcadm_huber}`, `\eqref{eq:mcadm_bcd_1}`):
  `oneSidedHuber`, `jacobHuberObj`, `bsFeasibleSet`, `backhaulScalar`, `extendBlock`,
  `assembleBlocks`, `bcdBlockResidual`, `IsBcdSubproblemFeasible`, `bcdSubproblemObj`.
- `asilomar_revised_v2.tex:575-581` (`\eqref{eq:prescreen}`): `prescreenMat`.

## Formalization Notes

None in definitions; see `README.md#formalization-notes` regarding strict rank-one vs
rank-at-most-one notation in `\eqref{eq:mcadm_l1e}` (`asilomar_revised_v2.tex:373`).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_1211_4665

section CellPartition

variable {M : ℕ} {ι : Type*} [Fintype ι]

/-- The finite set `\mathcal{K}_i` of users associated with base station `i : Fin M`. -/
def cellUsers (cell : ι → Fin M) (i : Fin M) : Finset ι :=
  Finset.univ.filter fun q ↦ cell q = i

lemma cellUsers_def (cell : ι → Fin M) (i : Fin M) :
    cellUsers cell i = Finset.univ.filter fun q ↦ cell q = i := rfl

@[simp]
lemma mem_cellUsers {cell : ι → Fin M} {i : Fin M} {q : ι} :
    q ∈ cellUsers cell i ↔ cell q = i := by
  simp [cellUsers]

/-- Equal-cell-size partition condition: each of the `M` base stations serves `K` users. -/
def IsEqualCellPartition (K : ℕ) (cell : ι → Fin M) : Prop :=
  ∀ i : Fin M, (cellUsers cell i).card = K

lemma isEqualCellPartition_def (K : ℕ) (cell : ι → Fin M) :
    IsEqualCellPartition K cell = ∀ i : Fin M, (cellUsers cell i).card = K := rfl

lemma pairwiseDisjoint_cellUsers (cell : ι → Fin M) :
    (↑(Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint (cellUsers cell) := by
  intro i _ j _ hij
  change Disjoint (cellUsers cell i) (cellUsers cell j)
  rw [Finset.disjoint_left]
  intro q hqi hqj
  exact hij ((mem_cellUsers.mp hqi).symm.trans (mem_cellUsers.mp hqj))

lemma biUnion_cellUsers [DecidableEq ι] (cell : ι → Fin M) :
    Finset.univ.biUnion (cellUsers cell) = Finset.univ := by
  ext q
  simp

lemma sum_cellUsers {α : Type*} [AddCommMonoid α] (cell : ι → Fin M) (f : ι → α) :
    ∑ i : Fin M, ∑ q ∈ cellUsers cell i, f q = ∑ q : ι, f q := by
  classical
  rw [← Finset.sum_biUnion (pairwiseDisjoint_cellUsers cell), biUnion_cellUsers]

lemma card_eq_mul_of_isEqualCellPartition {K : ℕ} {cell : ι → Fin M}
    (hpart : IsEqualCellPartition K cell) :
    Fintype.card ι = K * M := by
  have h := sum_cellUsers cell (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
  have h2 : ∑ i : Fin M, (cellUsers cell i).card = ∑ _ : Fin M, K :=
    Finset.sum_congr rfl fun i _ ↦ hpart i
  simpa [Finset.sum_const, Finset.card_univ, mul_comm] using h.symm.trans h2

end CellPartition

section SystemModel

variable {M N : ℕ} {ι : Type*} [Fintype ι]

/-- Total transmit power `\sum_{q} \|w_q\|_2^2` in `\eqref{eq:mcbf}`. -/
noncomputable def cobfPower (w : ι → (Fin N → ℂ)) : ℝ :=
  ∑ q : ι, ∑ a : Fin N, ‖w q a‖ ^ 2

lemma cobfPower_def (w : ι → (Fin N → ℂ)) :
    cobfPower w = ∑ q : ι, ∑ a : Fin N, ‖w q a‖ ^ 2 := rfl

/-- Transmit power `\sum_{q \in \mathcal{K}_i} \|w_q\|_2^2` at base station `i`. -/
noncomputable def bsBeamformerPower (cell : ι → Fin M) (w : ι → (Fin N → ℂ)) (i : Fin M) : ℝ :=
  ∑ q ∈ cellUsers cell i, ∑ a : Fin N, ‖w q a‖ ^ 2

lemma bsBeamformerPower_def (cell : ι → Fin M) (w : ι → (Fin N → ℂ)) (i : Fin M) :
    bsBeamformerPower cell w i = ∑ q ∈ cellUsers cell i, ∑ a : Fin N, ‖w q a‖ ^ 2 := rfl

variable [DecidableEq ι]

/-- Received signal-to-interference-and-noise ratio `\mathsf{SINR}_q` (`\eqref{eq:sinr}`). -/
noncomputable def sinr (h : Fin M → ι → (Fin N → ℂ)) (σSq : ι → ℝ) (cell : ι → Fin M)
    (w : ι → (Fin N → ℂ)) (q : ι) : ℝ :=
  ‖star (h (cell q) q) ⬝ᵥ w q‖ ^ 2 /
    (σSq q + ∑ m ∈ Finset.univ.erase q, ‖star (h (cell m) q) ⬝ᵥ w m‖ ^ 2)

lemma sinr_def (h : Fin M → ι → (Fin N → ℂ)) (σSq : ι → ℝ) (cell : ι → Fin M)
    (w : ι → (Fin N → ℂ)) (q : ι) :
    sinr h σSq cell w q =
      ‖star (h (cell q) q) ⬝ᵥ w q‖ ^ 2 /
        (σSq q + ∑ m ∈ Finset.univ.erase q, ‖star (h (cell m) q) ⬝ᵥ w m‖ ^ 2) := rfl

/-- Exact equality between `sinr` and the intracell/intercell two-sum form in `\eqref{eq:sinr}`. -/
theorem sinr_eq_two_sum (h : Fin M → ι → (Fin N → ℂ)) (σSq : ι → ℝ) (cell : ι → Fin M)
    (w : ι → (Fin N → ℂ)) (q : ι) :
    sinr h σSq cell w q =
      ‖star (h (cell q) q) ⬝ᵥ w q‖ ^ 2 /
        (σSq q +
          (∑ m ∈ (cellUsers cell (cell q)).erase q, ‖star (h (cell q) q) ⬝ᵥ w m‖ ^ 2) +
          ∑ j ∈ Finset.univ.erase (cell q),
            ∑ m ∈ cellUsers cell j, ‖star (h j q) ⬝ᵥ w m‖ ^ 2) := by
  rw [sinr_def]
  congr 1
  have hpart : ∑ m ∈ Finset.univ.erase q, ‖star (h (cell m) q) ⬝ᵥ w m‖ ^ 2 =
      (∑ m ∈ (cellUsers cell (cell q)).erase q, ‖star (h (cell q) q) ⬝ᵥ w m‖ ^ 2) +
      ∑ j ∈ Finset.univ.erase (cell q), ∑ m ∈ cellUsers cell j, ‖star (h j q) ⬝ᵥ w m‖ ^ 2 := by
    have hsplit : ∑ m : ι, ‖star (h (cell m) q) ⬝ᵥ w m‖ ^ 2 =
        (∑ m ∈ cellUsers cell (cell q), ‖star (h (cell q) q) ⬝ᵥ w m‖ ^ 2) +
        ∑ j ∈ Finset.univ.erase (cell q),
          ∑ m ∈ cellUsers cell j, ‖star (h j q) ⬝ᵥ w m‖ ^ 2 := by
      rw [← sum_cellUsers cell, ← Finset.add_sum_erase _ _ (Finset.mem_univ (cell q))]
      congr 1
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [mem_cellUsers.mp hm]
      · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
        rw [mem_cellUsers.mp hm]
    have hq_mem : q ∈ cellUsers cell (cell q) := mem_cellUsers.mpr rfl
    conv_lhs at hsplit => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
    conv_rhs at hsplit => rw [← Finset.add_sum_erase _ _ hq_mem]
    linarith
  linarith

/-- Feasibility predicate for the coordinated beamforming problem `\eqref{eq:mcbf}`. -/
def IsCoBFFeasible (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ) (pMax : Fin M → ℝ)
    (cell : ι → Fin M) (w : ι → (Fin N → ℂ)) : Prop :=
  (∀ q, γ q ≤ sinr h σSq cell w q) ∧ (∀ i, bsBeamformerPower cell w i ≤ pMax i)

lemma isCoBFFeasible_def (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ) (pMax : Fin M → ℝ)
    (cell : ι → Fin M) (w : ι → (Fin N → ℂ)) :
    IsCoBFFeasible h σSq γ pMax cell w =
      ((∀ q, γ q ≤ sinr h σSq cell w q) ∧ (∀ i, bsBeamformerPower cell w i ≤ pMax i)) := rfl

/-- Admissibility of a user subset `S : Finset ι` in the combinatorial JACoB problem: there exist
beamforming vectors supported on `S` satisfying all admitted users' SINR thresholds and all
per-BS power budgets. -/
def IsAdmittedSubset (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ) (pMax : Fin M → ℝ)
    (cell : ι → Fin M) (S : Finset ι) : Prop :=
  ∃ w : ι → (Fin N → ℂ),
    (∀ q, q ∉ S → w q = 0) ∧
    (∀ q ∈ S, γ q ≤ sinr h σSq cell w q) ∧
    (∀ i, bsBeamformerPower cell w i ≤ pMax i)

lemma isAdmittedSubset_def (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ) (pMax : Fin M → ℝ)
    (cell : ι → Fin M) (S : Finset ι) :
    IsAdmittedSubset h σSq γ pMax cell S =
      ∃ w : ι → (Fin N → ℂ),
        (∀ q, q ∉ S → w q = 0) ∧
        (∀ q ∈ S, γ q ≤ sinr h σSq cell w q) ∧
        (∀ i, bsBeamformerPower cell w i ≤ pMax i) := rfl

/-- Optimality of an admitted user subset `S` for the combinatorial JACoB problem. -/
def IsJacobCombinatorialOptimal (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ) (pMax : Fin M → ℝ)
    (cell : ι → Fin M) (S : Finset ι) : Prop :=
  IsAdmittedSubset h σSq γ pMax cell S ∧
    ∀ S', IsAdmittedSubset h σSq γ pMax cell S' → S'.card ≤ S.card

lemma isJacobCombinatorialOptimal_def (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    (pMax : Fin M → ℝ) (cell : ι → Fin M) (S : Finset ι) :
    IsJacobCombinatorialOptimal h σSq γ pMax cell S =
      (IsAdmittedSubset h σSq γ pMax cell S ∧
        ∀ S', IsAdmittedSubset h σSq γ pMax cell S' → S'.card ≤ S.card) := rfl

end SystemModel

section MatrixObjects

variable {M N : ℕ} {ι : Type*}

/-- Rank-one Hermitian outer product `w wᴴ` of a beamforming vector `w : Fin N → ℂ`. -/
def rankOneOuter (w : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.vecMulVec w (star w)

lemma rankOneOuter_def (w : Fin N → ℂ) :
    rankOneOuter w = Matrix.vecMulVec w (star w) := rfl

@[simp]
lemma rankOneOuter_zero : rankOneOuter (0 : Fin N → ℂ) = 0 := by
  ext i j
  simp [rankOneOuter, Matrix.vecMulVec]

lemma rankOneOuter_posSemidef (w : Fin N → ℂ) : (rankOneOuter w).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star w

lemma rankOneOuter_isHermitian (w : Fin N → ℂ) : (rankOneOuter w).IsHermitian :=
  (rankOneOuter_posSemidef w).isHermitian

/-- Positive semidefinite cone of matrices of rank at most one (`W ⪰ 0` and `rank(W) ≤ 1`). -/
def IsRankOneCone (W : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  W.PosSemidef ∧ W.rank ≤ 1

lemma isRankOneCone_def (W : Matrix (Fin N) (Fin N) ℂ) :
    IsRankOneCone W = (W.PosSemidef ∧ W.rank ≤ 1) := rfl

/-- Noise-normalized rank-one channel covariance matrix `H_{j,q} = h_{j,q} h_{j,q}ᴴ / σ_q^2`. -/
noncomputable def channelMat (h : Fin M → ι → (Fin N → ℂ)) (σSq : ι → ℝ)
    (j : Fin M) (q : ι) : Matrix (Fin N) (Fin N) ℂ :=
  ((1 / σSq q : ℝ) : ℂ) • rankOneOuter (h j q)

lemma channelMat_def (h : Fin M → ι → (Fin N → ℂ)) (σSq : ι → ℝ) (j : Fin M) (q : ι) :
    channelMat h σSq j q = ((1 / σSq q : ℝ) : ℂ) • rankOneOuter (h j q) := rfl

lemma channelMat_posSemidef {h : Fin M → ι → (Fin N → ℂ)} {σSq : ι → ℝ} {q : ι} (hσ : 0 ≤ σSq q)
    (j : Fin M) : (channelMat h σSq j q).PosSemidef := by
  rw [channelMat_def]
  have hnonneg : (0 : ℂ) ≤ ((1 / σSq q : ℝ) : ℂ) := by
    exact_mod_cast div_nonneg zero_le_one hσ
  exact (rankOneOuter_posSemidef (h j q)).smul hnonneg

lemma channelMat_isHermitian (h : Fin M → ι → (Fin N → ℂ)) (σSq : ι → ℝ)
    (j : Fin M) (q : ι) : (channelMat h σSq j q).IsHermitian := by
  rw [channelMat_def]
  exact IsSelfAdjoint.smul (Complex.conj_ofReal _) (rankOneOuter_isHermitian (h j q))

/-- One-sided Huber smoothing function `h(x)` defined in Section 3.2. -/
noncomputable def oneSidedHuber (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ 1 then (1 / 2 : ℝ) * x ^ 2 else x - 1 / 2

lemma oneSidedHuber_def (x : ℝ) :
    oneSidedHuber x =
      if x ≤ 0 then 0 else if x ≤ 1 then (1 / 2 : ℝ) * x ^ 2 else x - 1 / 2 := rfl

@[simp]
lemma oneSidedHuber_of_nonpos {x : ℝ} (hx : x ≤ 0) : oneSidedHuber x = 0 := by
  simp [oneSidedHuber, hx]

lemma oneSidedHuber_of_pos_of_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    oneSidedHuber x = (1 / 2 : ℝ) * x ^ 2 := by
  simp [oneSidedHuber, not_le.mpr hx0, hx1]

lemma oneSidedHuber_of_one_lt {x : ℝ} (hx : 1 < x) :
    oneSidedHuber x = x - 1 / 2 := by
  have hx0 : ¬ x ≤ 0 := by linarith
  have hx1 : ¬ x ≤ 1 := not_le.mpr hx
  simp [oneSidedHuber, hx0, hx1]

end MatrixObjects

section JacobFormulations

variable {M N : ℕ} {ι : Type*} [Fintype ι]

/-- Total trace power `\sum_{q \in \mathcal{K}_i} \mathrm{Tr}(W_q)` at base station `i`. -/
def bsTracePower (cell : ι → Fin M) (W : ι → Matrix (Fin N) (Fin N) ℂ) (i : Fin M) : ℝ :=
  ∑ q ∈ cellUsers cell i, ((W q).trace).re

lemma bsTracePower_def (cell : ι → Fin M) (W : ι → Matrix (Fin N) (Fin N) ℂ) (i : Fin M) :
    bsTracePower cell W i = ∑ q ∈ cellUsers cell i, ((W q).trace).re := rfl

/-- Semidefinite relaxation (SDR) feasibility (`W_q ⪰ 0` and per-BS trace budgets). -/
def IsSdrFeasible (pMax : Fin M → ℝ) (cell : ι → Fin M)
    (W : ι → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (∀ q, (W q).PosSemidef) ∧ (∀ i, bsTracePower cell W i ≤ pMax i)

lemma isSdrFeasible_def (pMax : Fin M → ℝ) (cell : ι → Fin M)
    (W : ι → Matrix (Fin N) (Fin N) ℂ) :
    IsSdrFeasible pMax cell W =
      ((∀ q, (W q).PosSemidef) ∧ (∀ i, bsTracePower cell W i ≤ pMax i)) := rfl

/-- Per-BS compact convex feasible block `X_i` for block coordinate descent. -/
def bsFeasibleSet (pMax : Fin M → ℝ) (cell : ι → Fin M) (i : Fin M) :
    Set (cellUsers cell i → Matrix (Fin N) (Fin N) ℂ) :=
  {Wi | (∀ m, (Wi m).PosSemidef) ∧ ∑ m : cellUsers cell i, ((Wi m).trace).re ≤ pMax i}

lemma bsFeasibleSet_def (pMax : Fin M → ℝ) (cell : ι → Fin M) (i : Fin M) :
    bsFeasibleSet (N := N) pMax cell i =
      {Wi | (∀ m, (Wi m).PosSemidef) ∧ ∑ m : cellUsers cell i, ((Wi m).trace).re ≤ pMax i} := rfl

/-- The `\ell_0` pseudo-norm `\|t\|_0` counting nonzero coordinates of `t : ι → ℝ`. -/
noncomputable def l0Count (t : ι → ℝ) : ℕ :=
  (Finset.univ.filter fun q ↦ t q ≠ 0).card

lemma l0Count_def (t : ι → ℝ) :
    l0Count t = (Finset.univ.filter fun q ↦ t q ≠ 0).card := rfl

/-- The `\ell_1` norm `\|t\|_1 = \sum_q |t_q|`. -/
def l1Norm (t : ι → ℝ) : ℝ :=
  ∑ q : ι, |t q|

lemma l1Norm_def (t : ι → ℝ) :
    l1Norm t = ∑ q : ι, |t q| := rfl

/-- Objective function `\|t\|_0 + \epsilon \sum_q \mathrm{Tr}(W_q)` of `\eqref{eq:mcadm}`. -/
noncomputable def jacobL0Obj (ε : ℝ) (t : ι → ℝ) (W : ι → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (l0Count t : ℝ) + ε * ∑ q : ι, ((W q).trace).re

lemma jacobL0Obj_def (ε : ℝ) (t : ι → ℝ) (W : ι → Matrix (Fin N) (Fin N) ℂ) :
    jacobL0Obj ε t W = (l0Count t : ℝ) + ε * ∑ q : ι, ((W q).trace).re := rfl

/-- Objective function `\|t\|_1 + \epsilon \sum_q \mathrm{Tr}(W_q)` of `\eqref{eq:mcadm_l1}`. -/
def jacobL1Obj (ε : ℝ) (t : ι → ℝ) (W : ι → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  l1Norm t + ε * ∑ q : ι, ((W q).trace).re

lemma jacobL1Obj_def (ε : ℝ) (t : ι → ℝ) (W : ι → Matrix (Fin N) (Fin N) ℂ) :
    jacobL1Obj ε t W = l1Norm t + ε * ∑ q : ι, ((W q).trace).re := rfl

/-- Zero-padded extension of a single base station's block `Wi` to all users `ι`. -/
def extendBlock (cell : ι → Fin M) (i : Fin M)
    (Wi : cellUsers cell i → Matrix (Fin N) (Fin N) ℂ) (q : ι) : Matrix (Fin N) (Fin N) ℂ :=
  if hq : cell q = i then Wi ⟨q, mem_cellUsers.mpr hq⟩ else 0

lemma extendBlock_def (cell : ι → Fin M) (i : Fin M)
    (Wi : cellUsers cell i → Matrix (Fin N) (Fin N) ℂ) (q : ι) :
    extendBlock cell i Wi q =
      if hq : cell q = i then Wi ⟨q, mem_cellUsers.mpr hq⟩ else 0 := rfl

/-- Assembles a full matrix family `ι → Matrix (Fin N) (Fin N) ℂ` from per-BS blocks `Wblk`. -/
def assembleBlocks (cell : ι → Fin M)
    (Wblk : ∀ i : Fin M, cellUsers cell i → Matrix (Fin N) (Fin N) ℂ) (q : ι) :
    Matrix (Fin N) (Fin N) ℂ :=
  Wblk (cell q) ⟨q, mem_cellUsers.mpr rfl⟩

lemma assembleBlocks_def (cell : ι → Fin M)
    (Wblk : ∀ i : Fin M, cellUsers cell i → Matrix (Fin N) (Fin N) ℂ) (q : ι) :
    assembleBlocks cell Wblk q = Wblk (cell q) ⟨q, mem_cellUsers.mpr rfl⟩ := rfl

/-- Objective function of the `i`-th BS BCD subproblem `\eqref{eq:mcadm_bcd_1}`. -/
noncomputable def bcdSubproblemObj {cell : ι → Fin M} {i : Fin M} (ε : ℝ) (u v : ι → ℝ)
    (Wi : cellUsers cell i → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (∑ q : ι, ((1 / 2 : ℝ) * (u q) ^ 2 + v q)) + ∑ m : cellUsers cell i, ε * ((Wi m).trace).re

lemma bcdSubproblemObj_def {cell : ι → Fin M} {i : Fin M} (ε : ℝ) (u v : ι → ℝ)
    (Wi : cellUsers cell i → Matrix (Fin N) (Fin N) ℂ) :
    bcdSubproblemObj ε u v Wi =
      (∑ q : ι, ((1 / 2 : ℝ) * (u q) ^ 2 + v q)) +
        ∑ m : cellUsers cell i, ε * ((Wi m).trace).re := rfl

variable [DecidableEq ι]

/-- Linearized SINR residual `f_q({W_m})` defined in `\eqref{eq:equiv}`. -/
noncomputable def sinrResidual (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    (cell : ι → Fin M) (W : ι → Matrix (Fin N) (Fin N) ℂ) (q : ι) : ℝ :=
  1 +
    (∑ j ∈ Finset.univ.erase (cell q),
      ((channelMat h σSq j q * ∑ m ∈ cellUsers cell j, W m).trace).re) +
    ((channelMat h σSq (cell q) q *
      ((∑ m ∈ (cellUsers cell (cell q)).erase q, W m) -
        ((1 / γ q : ℝ) : ℂ) • W q)).trace).re

lemma sinrResidual_def (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    (cell : ι → Fin M) (W : ι → Matrix (Fin N) (Fin N) ℂ) (q : ι) :
    sinrResidual h σSq γ cell W q =
      1 +
        (∑ j ∈ Finset.univ.erase (cell q),
          ((channelMat h σSq j q * ∑ m ∈ cellUsers cell j, W m).trace).re) +
        ((channelMat h σSq (cell q) q *
          ((∑ m ∈ (cellUsers cell (cell q)).erase q, W m) -
            ((1 / γ q : ℝ) : ℂ) • W q)).trace).re := rfl

/-- Single-sum expansion of `sinrResidual` across all users `m ≠ q` and self-user `q`. -/
theorem sinrResidual_eq_single_sum (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    (cell : ι → Fin M) (W : ι → Matrix (Fin N) (Fin N) ℂ) (q : ι) :
    sinrResidual h σSq γ cell W q =
      1 +
        (∑ m ∈ Finset.univ.erase q, ((channelMat h σSq (cell m) q * W m).trace).re) -
        (1 / γ q) * ((channelMat h σSq (cell q) q * W q).trace).re := by
  rw [sinrResidual_def]
  have hself_mat : channelMat h σSq (cell q) q *
      ((∑ m ∈ (cellUsers cell (cell q)).erase q, W m) - ((1 / γ q : ℝ) : ℂ) • W q) =
      (∑ m ∈ (cellUsers cell (cell q)).erase q, channelMat h σSq (cell q) q * W m) -
        ((1 / γ q : ℝ) : ℂ) • (channelMat h σSq (cell q) q * W q) := by
    rw [Matrix.mul_sub, Matrix.mul_sum, Matrix.mul_smul]
  have hself_tr : ((channelMat h σSq (cell q) q *
      ((∑ m ∈ (cellUsers cell (cell q)).erase q, W m) - ((1 / γ q : ℝ) : ℂ) • W q)).trace).re =
      (∑ m ∈ (cellUsers cell (cell q)).erase q,
        ((channelMat h σSq (cell q) q * W m).trace).re) -
      (1 / γ q) * ((channelMat h σSq (cell q) q * W q).trace).re := by
    rw [hself_mat, Matrix.trace_sub, Complex.sub_re, Matrix.trace_sum, Complex.re_sum,
      Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hother_tr : (∑ j ∈ Finset.univ.erase (cell q),
      ((channelMat h σSq j q * ∑ m ∈ cellUsers cell j, W m).trace).re) =
      ∑ j ∈ Finset.univ.erase (cell q),
        ∑ m ∈ cellUsers cell j, ((channelMat h σSq (cell m) q * W m).trace).re := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [mem_cellUsers.mp hm]
  have hpart : ∑ m ∈ Finset.univ.erase q, ((channelMat h σSq (cell m) q * W m).trace).re =
      (∑ m ∈ (cellUsers cell (cell q)).erase q,
        ((channelMat h σSq (cell q) q * W m).trace).re) +
      ∑ j ∈ Finset.univ.erase (cell q),
        ∑ m ∈ cellUsers cell j, ((channelMat h σSq (cell m) q * W m).trace).re := by
    have hsplit : ∑ m : ι, ((channelMat h σSq (cell m) q * W m).trace).re =
        (∑ m ∈ cellUsers cell (cell q), ((channelMat h σSq (cell m) q * W m).trace).re) +
        ∑ j ∈ Finset.univ.erase (cell q),
          ∑ m ∈ cellUsers cell j, ((channelMat h σSq (cell m) q * W m).trace).re := by
      rw [← sum_cellUsers cell, ← Finset.add_sum_erase _ _ (Finset.mem_univ (cell q))]
    have hq_mem : q ∈ cellUsers cell (cell q) := mem_cellUsers.mpr rfl
    conv_lhs at hsplit => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
    conv_rhs at hsplit => rw [← Finset.add_sum_erase _ _ hq_mem]
    have hsame : ∑ m ∈ (cellUsers cell (cell q)).erase q,
          ((channelMat h σSq (cell m) q * W m).trace).re =
        ∑ m ∈ (cellUsers cell (cell q)).erase q,
          ((channelMat h σSq (cell q) q * W m).trace).re := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [mem_cellUsers.mp (Finset.mem_of_mem_erase hm)]
    linarith
  linarith

/-- Feasibility for the `\ell_0`-minimization formulation `\eqref{eq:mcadm}` (with sharp
rank-at-most-one cone constraint `rank(W_q) ≤ 1` accommodating unadmitted users `W_q = 0`). -/
def IsJacobL0Feasible (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ) (pMax : Fin M → ℝ)
    (cell : ι → Fin M) (t : ι → ℝ) (W : ι → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  IsSdrFeasible pMax cell W ∧
    (∀ q, t q = max 0 (sinrResidual h σSq γ cell W q)) ∧
    (∀ q, (W q).rank ≤ 1)

lemma isJacobL0Feasible_def (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ) (pMax : Fin M → ℝ)
    (cell : ι → Fin M) (t : ι → ℝ) (W : ι → Matrix (Fin N) (Fin N) ℂ) :
    IsJacobL0Feasible h σSq γ pMax cell t W =
      (IsSdrFeasible pMax cell W ∧
        (∀ q, t q = max 0 (sinrResidual h σSq γ cell W q)) ∧
        (∀ q, (W q).rank ≤ 1)) := rfl

/-- Feasibility for the centralized `\ell_1`-SDR problem `\eqref{eq:mcadm_l1}`. -/
def IsJacobL1Feasible (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ) (pMax : Fin M → ℝ)
    (cell : ι → Fin M) (t : ι → ℝ) (W : ι → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  IsSdrFeasible pMax cell W ∧ (∀ q, 0 ≤ t q) ∧ (∀ q, sinrResidual h σSq γ cell W q ≤ t q)

lemma isJacobL1Feasible_def (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ) (pMax : Fin M → ℝ)
    (cell : ι → Fin M) (t : ι → ℝ) (W : ι → Matrix (Fin N) (Fin N) ℂ) :
    IsJacobL1Feasible h σSq γ pMax cell t W =
      (IsSdrFeasible pMax cell W ∧ (∀ q, 0 ≤ t q) ∧ (∀ q, sinrResidual h σSq γ cell W q ≤ t q)) :=
  rfl

/-- Eliminated-`t` objective of `\eqref{eq:mcadm_bcd}`. -/
noncomputable def jacobElimL1Obj (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    (cell : ι → Fin M) (ε : ℝ) (W : ι → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ q : ι, (max 0 (sinrResidual h σSq γ cell W q) + ε * ((W q).trace).re)

lemma jacobElimL1Obj_def (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    (cell : ι → Fin M) (ε : ℝ) (W : ι → Matrix (Fin N) (Fin N) ℂ) :
    jacobElimL1Obj h σSq γ cell ε W =
      ∑ q : ι, (max 0 (sinrResidual h σSq γ cell W q) + ε * ((W q).trace).re) := rfl

/-- Smooth Huber approximate JACoB objective `\eqref{eq:mcadm_huber}`. -/
noncomputable def jacobHuberObj (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    (cell : ι → Fin M) (ε : ℝ) (W : ι → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ q : ι, (oneSidedHuber (sinrResidual h σSq γ cell W q) + ε * ((W q).trace).re)

lemma jacobHuberObj_def (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    (cell : ι → Fin M) (ε : ℝ) (W : ι → Matrix (Fin N) (Fin N) ℂ) :
    jacobHuberObj h σSq γ cell ε W =
      ∑ q : ι, (oneSidedHuber (sinrResidual h σSq γ cell W q) + ε * ((W q).trace).re) := rfl

/-- Backhaul broadcast scalar `\hat{\Omega}_{j,q}` summarizing base station `j`'s effect on user
`q` in Section 3.2. -/
noncomputable def backhaulScalar (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    (cell : ι → Fin M) (W : ι → Matrix (Fin N) (Fin N) ℂ) (j : Fin M) (q : ι) : ℝ :=
  if cell q = j then
    ((channelMat h σSq j q *
      ((∑ m ∈ (cellUsers cell j).erase q, W m) - ((1 / γ q : ℝ) : ℂ) • W q)).trace).re
  else
    ((channelMat h σSq j q * ∑ m ∈ cellUsers cell j, W m).trace).re

lemma backhaulScalar_def (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    (cell : ι → Fin M) (W : ι → Matrix (Fin N) (Fin N) ℂ) (j : Fin M) (q : ι) :
    backhaulScalar h σSq γ cell W j q =
      if cell q = j then
        ((channelMat h σSq j q *
          ((∑ m ∈ (cellUsers cell j).erase q, W m) - ((1 / γ q : ℝ) : ℂ) • W q)).trace).re
      else
        ((channelMat h σSq j q * ∑ m ∈ cellUsers cell j, W m).trace).re := rfl

/-- Local residual at base station `i` given broadcast scalars `omegaOther` from `j ≠ i`. -/
noncomputable def bcdBlockResidual (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    (cell : ι → Fin M) (i : Fin M) (omegaOther : Fin M → ι → ℝ)
    (Wi : cellUsers cell i → Matrix (Fin N) (Fin N) ℂ) (q : ι) : ℝ :=
  1 + (∑ j ∈ Finset.univ.erase i, omegaOther j q) +
    backhaulScalar h σSq γ cell (extendBlock cell i Wi) i q

lemma bcdBlockResidual_def (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    (cell : ι → Fin M) (i : Fin M) (omegaOther : Fin M → ι → ℝ)
    (Wi : cellUsers cell i → Matrix (Fin N) (Fin N) ℂ) (q : ι) :
    bcdBlockResidual h σSq γ cell i omegaOther Wi q =
      1 + (∑ j ∈ Finset.univ.erase i, omegaOther j q) +
        backhaulScalar h σSq γ cell (extendBlock cell i Wi) i q := rfl

/-- Feasibility for the decentralized `i`-th BS BCD update subproblem `\eqref{eq:mcadm_bcd_1}`. -/
def IsBcdSubproblemFeasible (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ) (pMax : Fin M → ℝ)
    (cell : ι → Fin M) (i : Fin M) (omegaOther : Fin M → ι → ℝ)
    (u v : ι → ℝ) (Wi : cellUsers cell i → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (∀ q, bcdBlockResidual h σSq γ cell i omegaOther Wi q ≤ u q + v q) ∧
    (∀ q, 0 ≤ u q) ∧
    (∀ q, 0 ≤ v q) ∧
    (∑ m : cellUsers cell i, ((Wi m).trace).re ≤ pMax i) ∧
    (∀ m, (Wi m).PosSemidef)

lemma isBcdSubproblemFeasible_def (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    (pMax : Fin M → ℝ) (cell : ι → Fin M) (i : Fin M) (omegaOther : Fin M → ι → ℝ)
    (u v : ι → ℝ) (Wi : cellUsers cell i → Matrix (Fin N) (Fin N) ℂ) :
    IsBcdSubproblemFeasible h σSq γ pMax cell i omegaOther u v Wi =
      ((∀ q, bcdBlockResidual h σSq γ cell i omegaOther Wi q ≤ u q + v q) ∧
        (∀ q, 0 ≤ u q) ∧
        (∀ q, 0 ≤ v q) ∧
        (∑ m : cellUsers cell i, ((Wi m).trace).re ≤ pMax i) ∧
        (∀ m, (Wi m).PosSemidef)) := rfl

/-- Closed-form prescreening matrix `\Phi_q` defined in Section 4 (`\eqref{eq:prescreen}`). -/
noncomputable def prescreenMat (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    (cell : ι → Fin M) (ε : ℝ) (q : ι) : Matrix (Fin N) (Fin N) ℂ :=
  (ε : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
    (∑ m ∈ Finset.univ.erase q, channelMat h σSq (cell q) m) -
    ((1 / γ q : ℝ) : ℂ) • channelMat h σSq (cell q) q

lemma prescreenMat_def (h : Fin M → ι → (Fin N → ℂ)) (σSq γ : ι → ℝ)
    (cell : ι → Fin M) (ε : ℝ) (q : ι) :
    prescreenMat h σSq γ cell ε q =
      (ε : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
        (∑ m ∈ Finset.univ.erase q, channelMat h σSq (cell q) m) -
        ((1 / γ q : ℝ) : ℂ) • channelMat h σSq (cell q) q := rfl

end JacobFormulations

end Papers.arxiv_1211_4665
