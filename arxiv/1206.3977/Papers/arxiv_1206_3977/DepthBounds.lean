module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorin Popescu, "Upper bounds of depth of
   monomial ideals", arXiv:1206.3977, https://arxiv.org/abs/1206.3977v1. Public domain dedication
   under CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1206_3977.KoszulSquarefree

import PaperLib.RingTheory.Depth.Exact
import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.KoszulComplex.Depth
import PaperLib.RingTheory.StanleyDepth.Basic

/-!
# Depth Upper Bounds for Squarefree Monomial Ideal Factors

Formalization of the alternating degree-slice invariant $\alpha_j$, the general depth upper bound
(Theorem `\label{m}`), its specialization to the initial degree bound (Theorem `\label{m0}`),
the resulting degree-slice inequalities for factors of depth at least $d + 2$
(Corollary `\label{c}`), and the principal squarefree numerator bound (Proposition `\label{el}`),
for Dorin Popescu, *Upper bounds of depth of monomial ideals*, `arXiv:1206.3977v1`
(`https://arxiv.org/abs/1206.3977v1`).

Several theorems strictly generalize the source paper by omitting standing hypotheses not used in
the proofs: `depth_eq_of_lt_alternatingRhoSum` omits
`IsGeneratedInDegreeGe J (d + 1)`, and `depth_eq_add_one_of_principal_squarefree`
omits `1 ≤ d`, `IsGeneratedInDegreeGe J (d + 1)`, and `J ≤ I` / `J < I` (holding for
`idealFactor (Ideal.span {squarefreeMonomial K f}) J` whenever `J` is a squarefree monomial ideal
satisfying the slice-count strict inequality).

## Main declarations

All declarations below reside in `namespace Papers.arxiv_1206_3977`.

- **Alternating degree-slice sum**: `alternatingRhoSum` (`alternatingRhoSum_def`,
  `alternatingRhoSum_self`, `alternatingRhoSum_succ`).
- **General upper bound**: `depth_eq_of_lt_alternatingRhoSum`.
- **Initial-degree bound**: `depth_eq_of_squarefreeIdealCount_gt`.
- **Specialization at `t = d + 1` (`main.tex`, line 225)**:
  `depth_le_add_one_of_add_lt_squarefreeDiffCount`,
  `depth_eq_add_one_of_add_lt_squarefreeDiffCount`.
- **Consequences for depth $\ge d + 2$**:
  `squarefreeIdealCount_le_and_le_of_add_two_le_depth`.
- **Principal squarefree numerator**:
  `depth_eq_add_one_of_principal_squarefree`,
  `exists_principal_squarefree_depth_eq_add_one`.

## Source correspondence

- `main.tex` (`arXiv:1206.3977v1`), `\label{m0}` (lines 221–222),
  `t = d + 1` bound (line 225), `\label{el}` (lines 231–240), `\label{m}` (lines 265–276), and
  `\label{c}` (lines 283–285), in `namespace Papers.arxiv_1206_3977`:
  `alternatingRhoSum`, `depth_eq_of_lt_alternatingRhoSum`,
  `depth_eq_of_squarefreeIdealCount_gt`, `depth_le_add_one_of_add_lt_squarefreeDiffCount`,
  `depth_eq_add_one_of_add_lt_squarefreeDiffCount`,
  `squarefreeIdealCount_le_and_le_of_add_two_le_depth`,
  `depth_eq_add_one_of_principal_squarefree`,
  `exists_principal_squarefree_depth_eq_add_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1206_3977

universe u

open CategoryTheory MvPolynomial
open scoped Pointwise

/-! ### 1. Alternating Degree-Slice Sum -/

section AlternatingRhoSum

/-- Alternating sum $\alpha_j = \sum_{i=0}^{j-d} (-1)^{j-d+i} \rho_{d+i}(I \setminus J)$ of
squarefree degree-slice cardinalities. -/
noncomputable def alternatingRhoSum (K : Type u) [CommSemiring K] {n : ℕ}
    (I J : Ideal (MvPolynomial (Fin n) K)) (d j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (j - d + 1),
    (-1 : ℤ) ^ (j - d + i) * (squarefreeDiffCount K I J (d + i) : ℤ)

/-- Definitional unfolding of `alternatingRhoSum`. -/
lemma alternatingRhoSum_def (K : Type u) [CommSemiring K] {n : ℕ}
    (I J : Ideal (MvPolynomial (Fin n) K)) (d j : ℕ) :
    alternatingRhoSum K I J d j =
      ∑ i ∈ Finset.range (j - d + 1),
        (-1 : ℤ) ^ (j - d + i) * (squarefreeDiffCount K I J (d + i) : ℤ) := by rfl

/-- At `j = d`, `alternatingRhoSum K I J d d` equals `(squarefreeDiffCount K I J d : ℤ)`. -/
@[simp, grind =]
theorem alternatingRhoSum_self (K : Type u) [CommSemiring K] {n : ℕ}
    (I J : Ideal (MvPolynomial (Fin n) K)) (d : ℕ) :
    alternatingRhoSum K I J d d = (squarefreeDiffCount K I J d : ℤ) := by
  simp [alternatingRhoSum_def]

/-- Recurrence relation for `alternatingRhoSum` when `d < j`:
$\alpha_j = \rho_j(I \setminus J) - \alpha_{j-1}$. -/
theorem alternatingRhoSum_succ (K : Type u) [CommSemiring K] {n : ℕ}
    (I J : Ideal (MvPolynomial (Fin n) K)) {d j : ℕ} (hdj : d < j) :
    alternatingRhoSum K I J d j =
      (squarefreeDiffCount K I J j : ℤ) - alternatingRhoSum K I J d (j - 1) := by
  have hk : j - d = (j - 1 - d) + 1 := by omega
  rw [alternatingRhoSum_def, alternatingRhoSum_def, hk, Finset.sum_range_succ,
    show (-1 : ℤ) ^ (j - 1 - d + 1 + (j - 1 - d + 1)) = 1 by
      rw [← two_mul, pow_mul]; norm_num,
    one_mul, show d + (j - 1 - d + 1) = j by omega, add_comm]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show j - 1 - d + 1 + i = (j - 1 - d + i) + 1 by omega, pow_succ, mul_neg, mul_one,
    neg_mul]

end AlternatingRhoSum

/-! ### 2. Theorems `\label{m}`, and Corollary `\label{c}` -/

section MainBounds

private lemma mvPolyGradedDepth_idealFactor_le_card {K : Type u} [Field K] {n : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J) (hJI : J < I) :
    mvPolyGradedDepth K (Fin n) (idealFactor I J) ≤ (n : ℕ∞) := by
  obtain ⟨A₀, hA₀⟩ := squarefreeDiffSet_nonempty_of_lt hI hJI
  have hne : (squarefreeDiffFinset K I J).Nonempty :=
    ⟨A₀, mem_squarefreeDiffFinset_iff.mpr (mem_squarefreeDiffSet_iff.mp hA₀)⟩
  obtain ⟨A, hA_mem, hA_min⟩ :=
    Finset.exists_min_image (squarefreeDiffFinset K I J) Finset.card hne
  obtain ⟨hAI, hAJ⟩ := mem_squarefreeDiffFinset_iff.mp hA_mem
  let 𝔪 := coordVarIdeal K (Set.univ : Set (Fin n))
  let φ := idealFactorCoeff (I := I) hJ.isMonomialIdeal A hAJ
  let y : idealFactor I J := Submodule.Quotient.mk ⟨squarefreeMonomial K A, hAI⟩
  have hvan : ∀ z ∈ 𝔪 • (⊤ : Submodule (MvPolynomial (Fin n) K) (idealFactor I J)), φ z = 0 := by
    intro z hz
    refine Submodule.smul_induction_on hz ?_ ?_
    · rintro f hf m -
      induction m using Submodule.Quotient.induction_on with | H g =>
      rw [← Submodule.Quotient.mk_smul]
      change φ (Submodule.Quotient.mk ⟨f * g.1, I.mul_mem_left f g.2⟩) = 0
      rw [idealFactorCoeff_mk, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      by_cases hf0 : f.coeff x.1 = 0
      · simp [hf0]
      · by_cases hg0 : g.1.coeff x.2 = 0
        · simp [hg0]
        · exfalso
          have hx_add : x.1 + x.2 = finsetExp A := Finset.mem_antidiagonal.mp hx
          have hx1_ne : x.1 ≠ 0 := fun h0 ↦ hf0 (h0 ▸ mem_coordVarIdeal_univ_iff_coeff_zero.mp hf)
          have hx2_sub : x.2.support ⊆ A := fun i hi ↦ by
            have hle : x.2 i ≤ finsetExp A i := by
              have := congrArg (fun p : Fin n →₀ ℕ ↦ p i) hx_add
              dsimp at this; omega
            have hpos : 0 < finsetExp A i :=
              lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)) hle
            by_contra hiA
            rw [finsetExp_apply, ite_eq_right hiA] at hpos
            omega
          obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hx1_ne
          have hj1 : 0 < x.1 j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
          have hj_add := congrArg (fun p : Fin n →₀ ℕ ↦ p j) hx_add
          dsimp at hj_add
          have hjA : j ∈ A := by
            by_contra hjA
            rw [finsetExp_apply, ite_eq_right hjA] at hj_add
            omega
          have hj2 : x.2 j = 0 := by
            rw [finsetExp_apply, ite_eq_left hjA] at hj_add
            omega
          have hcard_lt : x.2.support.card < A.card := by
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hx2_sub, fun heq ↦ ?_⟩)
            have hj_supp : j ∈ x.2.support := heq ▸ hjA
            exact Finsupp.mem_support_iff.mp hj_supp hj2
          have hx2_I : squarefreeMonomial K x.2.support ∈ I := by
            rw [← hI.monomial_one_mem_iff_squarefreeMonomial_mem]
            exact hI.isMonomialIdeal.mem_iff.mp g.2 x.2 (mem_support_iff.mpr hg0)
          have hx2_J : squarefreeMonomial K x.2.support ∉ J := fun hmemJ ↦ by
            obtain ⟨q, hq⟩ := squarefreeMonomial_dvd_of_subset K hx2_sub
            exact hAJ (hq ▸ J.mul_mem_right q hmemJ)
          have hx2_min := hA_min x.2.support (mem_squarefreeDiffFinset_iff.mpr ⟨hx2_I, hx2_J⟩)
          omega
    · intro u v hu hv
      rw [map_add, hu, hv, add_zero]
  have hy_notMem : y ∉ 𝔪 • (⊤ : Submodule (MvPolynomial (Fin n) K) (idealFactor I J)) :=
    fun h ↦ one_ne_zero
      ((idealFactorCoeff_mk_squarefreeMonomial _ _ hAJ hAI).symm.trans (hvan y h))
  have hlt : 𝔪 • (⊤ : Submodule (MvPolynomial (Fin n) K) (idealFactor I J)) < ⊤ :=
    lt_top_iff_ne_top.mpr fun htop ↦ hy_notMem (by rw [htop]; exact Submodule.mem_top)
  exact mvPolyGradedDepth_le_card_of_smul_top_lt_top hlt

/-- **Theorem `\label{m}`**: For squarefree monomial ideals `J < I` in `K[x_1, …, x_n]`
(`[Field K]`) with `I` generated in degrees `≥ d` (`1 ≤ d ≤ t ≤ n`), if
`t ≤ mvPolyGradedDepth K (Fin n) (idealFactor I J)` and
`squarefreeDiffCount K I J (t + 1) < alternatingRhoSum K I J d t`, then
`mvPolyGradedDepth K (Fin n) (idealFactor I J) = t`.
This generalizes the source statement by omitting the unused hypothesis
`IsGeneratedInDegreeGe J (d + 1)`. -/
theorem depth_eq_of_lt_alternatingRhoSum {K : Type u} [Field K] {n d t : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)} (hd_pos : 1 ≤ d) (hdt : d ≤ t) (htn : t ≤ n)
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J) (hJI : J < I)
    (hI_deg : IsGeneratedInDegreeGe I d)
    (hdepth : (t : ℕ∞) ≤ mvPolyGradedDepth K (Fin n) (idealFactor I J))
    (hlt : (squarefreeDiffCount K I J (t + 1) : ℤ) < alternatingRhoSum K I J d t) :
    mvPolyGradedDepth K (Fin n) (idealFactor I J) = (t : ℕ∞) := by
  rcases eq_or_lt_of_le htn with rfl | htn_lt
  · exact le_antisymm (mvPolyGradedDepth_idealFactor_le_card hI hJ hJI) hdepth
  · have hrank0 :
        Module.finrank K (LinearMap.range (koszulSquarefreeMap K I J (d - 1))) = 0 := by
      rw [koszulSquarefreeMap_eq_zero_of_isGeneratedInDegreeGe hI_deg hd_pos,
        LinearMap.range_zero, finrank_bot]
    have hrank : ∀ k : ℕ, k + 1 ≤ t - d →
        (Module.finrank K (LinearMap.range (koszulSquarefreeMap K I J (d + k))) : ℤ) =
          alternatingRhoSum K I J d (d + k) := by
      intro k
      induction k with
      | zero =>
        intro hk_le
        have hlt_depth : ((d + 0 : ℕ) : ℕ∞) < mvPolyGradedDepth K (Fin n) (idealFactor I J) :=
          lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hdepth
        have hadd := squarefreeDiffCount_eq_finrank_add_of_lt_depth hI hJ hd_pos
          (by omega : 0 < n - d) hlt_depth
        have h0 :
            Module.finrank K (LinearMap.range (koszulSquarefreeMap K I J (d + 0 - 1))) = 0 :=
          hrank0
        rw [h0, zero_add] at hadd
        have heq_z :
            (Module.finrank K (LinearMap.range (koszulSquarefreeMap K I J (d + 0))) : ℤ) =
              (squarefreeDiffCount K I J (d + 0) : ℤ) := by exact_mod_cast hadd.symm
        exact heq_z.trans (alternatingRhoSum_self K I J d).symm
      | succ k ih =>
        intro hk_le
        have hlt_depth :
            ((d + (k + 1) : ℕ) : ℕ∞) < mvPolyGradedDepth K (Fin n) (idealFactor I J) :=
          lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hdepth
        have hadd := squarefreeDiffCount_eq_finrank_add_of_lt_depth hI hJ hd_pos
          (by omega : k + 1 < n - d) hlt_depth
        have hih :
            (Module.finrank K
                (LinearMap.range (koszulSquarefreeMap K I J (d + (k + 1) - 1))) : ℤ) =
              alternatingRhoSum K I J d (d + k) := ih (by omega)
        have hadd_z : (squarefreeDiffCount K I J (d + (k + 1)) : ℤ) =
            (Module.finrank K
                (LinearMap.range (koszulSquarefreeMap K I J (d + (k + 1) - 1))) : ℤ) +
              (Module.finrank K
                (LinearMap.range (koszulSquarefreeMap K I J (d + (k + 1)))) : ℤ) := by
          exact_mod_cast hadd
        have hsucc := alternatingRhoSum_succ K I J (by omega : d < d + (k + 1))
        rw [show d + (k + 1) - 1 = d + k by omega] at hsucc
        omega
    have hcod_le : Module.finrank K (LinearMap.range (koszulSquarefreeMap K I J t)) ≤
        squarefreeDiffCount K I J (t + 1) := by
      calc Module.finrank K (LinearMap.range (koszulSquarefreeMap K I J t))
          ≤ Module.finrank K (↥(squarefreeDiffDegFinset K I J (t + 1)) → K) :=
            Submodule.finrank_le _
        _ = squarefreeDiffCount K I J (t + 1) := by
            rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, squarefreeDiffCount_def]
    rcases eq_or_lt_of_le hdt with rfl | hdt_lt
    · have hstrict :
          Module.finrank K (LinearMap.range (koszulSquarefreeMap K I J (d + 0 - 1))) +
            Module.finrank K (LinearMap.range (koszulSquarefreeMap K I J (d + 0))) <
            squarefreeDiffCount K I J (d + 0) := by
        have h0 :
            Module.finrank K (LinearMap.range (koszulSquarefreeMap K I J (d + 0 - 1))) = 0 :=
          hrank0
        rw [alternatingRhoSum_self] at hlt
        rw [h0, zero_add]
        change Module.finrank K (LinearMap.range (koszulSquarefreeMap K I J d)) <
          squarefreeDiffCount K I J d
        omega
      have hle := mvPolyGradedDepth_le_of_finrank_add_lt hI hJ hd_pos
        (by omega : 0 < n - d) hstrict
      change mvPolyGradedDepth K (Fin n) (idealFactor I J) ≤ (d : ℕ∞) at hle
      exact le_antisymm hle hdepth
    · obtain ⟨m, rfl⟩ : ∃ m, t = d + (m + 1) := ⟨t - d - 1, by omega⟩
      have hih :
          (Module.finrank K
              (LinearMap.range (koszulSquarefreeMap K I J (d + (m + 1) - 1))) : ℤ) =
            alternatingRhoSum K I J d (d + m) := hrank m (by omega)
      have hsucc := alternatingRhoSum_succ K I J (by omega : d < d + (m + 1))
      rw [show d + (m + 1) - 1 = d + m by omega] at hsucc
      have hstrict :
          Module.finrank K (LinearMap.range (koszulSquarefreeMap K I J (d + (m + 1) - 1))) +
            Module.finrank K (LinearMap.range (koszulSquarefreeMap K I J (d + (m + 1)))) <
            squarefreeDiffCount K I J (d + (m + 1)) := by
        omega
      have hle := mvPolyGradedDepth_le_of_finrank_add_lt hI hJ hd_pos
        (by omega : m + 1 < n - d) hstrict
      exact le_antisymm hle hdepth

/-- **Theorem `\label{m0}`**: For squarefree monomial ideals `J < I` in `K[x_1, …, x_n]`
(`1 ≤ d`) with `I` generated in degrees `≥ d` and `J` generated in degrees `≥ d + 1`, if
`squarefreeDiffCount K I J (d + 1) < squarefreeIdealCount K I d`, then
`mvPolyGradedDepth K (Fin n) (idealFactor I J) = d`. -/
theorem depth_eq_of_squarefreeIdealCount_gt {K : Type u} [Field K] {n d : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)} (hd_pos : 1 ≤ d)
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J) (hJI : J < I)
    (hI_deg : IsGeneratedInDegreeGe I d) (hJ_deg : IsGeneratedInDegreeGe J (d + 1))
    (hgt : squarefreeDiffCount K I J (d + 1) < squarefreeIdealCount K I d) :
    mvPolyGradedDepth K (Fin n) (idealFactor I J) = (d : ℕ∞) := by
  have hdn : d ≤ n := by
    by_contra! hnd
    have h0 := squarefreeDiffCount_eq_zero_of_gt_card (K := K) (I := I) (J := ⊥) (t := d)
      (by simpa [Fintype.card_fin] using hnd)
    rw [← squarefreeIdealCount_def] at h0
    omega
  have hdepth := le_mvPolyGradedDepth_idealFactor hI hJ hI_deg
  have hlt : (squarefreeDiffCount K I J (d + 1) : ℤ) < alternatingRhoSum K I J d d := by
    rw [alternatingRhoSum_self, squarefreeDiffCount_eq_squarefreeIdealCount hJ hJ_deg]
    exact_mod_cast hgt
  exact depth_eq_of_lt_alternatingRhoSum hd_pos le_rfl hdn hI hJ hJI hI_deg hdepth hlt

/-- **Specialization at `t = d + 1` (`main.tex`, line 225)**: For squarefree monomial ideals
`J < I` in `K[x_1, …, x_n]` (`1 ≤ d`) with `I` generated in degrees `≥ d`, if
`squarefreeDiffCount K I J d + squarefreeDiffCount K I J (d + 2) <`
`squarefreeDiffCount K I J (d + 1)`, then `mvPolyGradedDepth K (Fin n) (idealFactor I J) ≤
  d + 1`. -/
theorem depth_le_add_one_of_add_lt_squarefreeDiffCount {K : Type u} [Field K] {n d : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)} (hd_pos : 1 ≤ d)
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J) (hJI : J < I)
    (hI_deg : IsGeneratedInDegreeGe I d)
    (hgt : squarefreeDiffCount K I J d + squarefreeDiffCount K I J (d + 2) <
      squarefreeDiffCount K I J (d + 1)) :
    mvPolyGradedDepth K (Fin n) (idealFactor I J) ≤ ((d + 1 : ℕ) : ℕ∞) := by
  by_cases hdn : d + 1 ≤ n
  · by_cases hdepth : ((d + 1 : ℕ) : ℕ∞) ≤ mvPolyGradedDepth K (Fin n) (idealFactor I J)
    · have hlt : (squarefreeDiffCount K I J ((d + 1) + 1) : ℤ) <
          alternatingRhoSum K I J d (d + 1) := by
        change (squarefreeDiffCount K I J (d + 2) : ℤ) < alternatingRhoSum K I J d (d + 1)
        rw [alternatingRhoSum_succ K I J (by omega : d < d + 1), Nat.add_sub_cancel,
          alternatingRhoSum_self]
        omega
      exact (depth_eq_of_lt_alternatingRhoSum hd_pos (by omega : d ≤ d + 1) hdn hI hJ hJI
        hI_deg hdepth hlt).le
    · exact le_of_not_ge hdepth
  · exact (mvPolyGradedDepth_idealFactor_le_card hI hJ hJI).trans
      (Nat.cast_le.mpr (by omega))

/-- Equality form of the `t = d + 1` specialization: when in addition
`d + 1 ≤ mvPolyGradedDepth K (Fin n) (idealFactor I J)`, one has
`mvPolyGradedDepth K (Fin n) (idealFactor I J) = d + 1`. -/
theorem depth_eq_add_one_of_add_lt_squarefreeDiffCount {K : Type u} [Field K] {n d : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)} (hd_pos : 1 ≤ d)
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J) (hJI : J < I)
    (hI_deg : IsGeneratedInDegreeGe I d)
    (hdepth : ((d + 1 : ℕ) : ℕ∞) ≤ mvPolyGradedDepth K (Fin n) (idealFactor I J))
    (hgt : squarefreeDiffCount K I J d + squarefreeDiffCount K I J (d + 2) <
      squarefreeDiffCount K I J (d + 1)) :
    mvPolyGradedDepth K (Fin n) (idealFactor I J) = ((d + 1 : ℕ) : ℕ∞) :=
  le_antisymm (depth_le_add_one_of_add_lt_squarefreeDiffCount hd_pos hI hJ hJI hI_deg hgt) hdepth

/-- **Corollary `\label{c}`**: For squarefree monomial ideals `J < I` in `K[x_1, …, x_n]`
(`1 ≤ d`) with `I` generated in degrees `≥ d` and `J` generated in degrees `≥ d + 1`, if
`((d + 2 : ℕ) : ℕ∞) ≤ mvPolyGradedDepth K (Fin n) (idealFactor I J)`, then:
(1) `squarefreeIdealCount K I d ≤ squarefreeDiffCount K I J (d + 1)`;
(2) `squarefreeDiffCount K I J (d + 1) ≤`
  `squarefreeIdealCount K I d + squarefreeDiffCount K I J (d + 2)`;
(3) `squarefreeDiffCount K I J (d + 2) = 0 →`
  `squarefreeIdealCount K I d = squarefreeDiffCount K I J (d + 1)`. -/
theorem squarefreeIdealCount_le_and_le_of_add_two_le_depth {K : Type u} [Field K] {n d : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)} (hd_pos : 1 ≤ d)
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J) (hJI : J < I)
    (hI_deg : IsGeneratedInDegreeGe I d) (hJ_deg : IsGeneratedInDegreeGe J (d + 1))
    (hdepth : ((d + 2 : ℕ) : ℕ∞) ≤ mvPolyGradedDepth K (Fin n) (idealFactor I J)) :
    squarefreeIdealCount K I d ≤ squarefreeDiffCount K I J (d + 1) ∧
      squarefreeDiffCount K I J (d + 1) ≤
        squarefreeIdealCount K I d + squarefreeDiffCount K I J (d + 2) ∧
      (squarefreeDiffCount K I J (d + 2) = 0 →
        squarefreeIdealCount K I d = squarefreeDiffCount K I J (d + 1)) := by
  have hle_n : ((d + 2 : ℕ) : ℕ∞) ≤ (n : ℕ∞) :=
    hdepth.trans (mvPolyGradedDepth_idealFactor_le_card hI hJ hJI)
  have hdn : d + 1 ≤ n := by
    have := Nat.cast_le.mp hle_n
    omega
  have h1 : squarefreeIdealCount K I d ≤ squarefreeDiffCount K I J (d + 1) := by
    by_contra! hgt
    have heq := depth_eq_of_squarefreeIdealCount_gt hd_pos hI hJ hJI hI_deg hJ_deg hgt
    rw [heq] at hdepth
    have := Nat.cast_le.mp hdepth
    omega
  have h2 : squarefreeDiffCount K I J (d + 1) ≤
      squarefreeIdealCount K I d + squarefreeDiffCount K I J (d + 2) := by
    by_contra! hgt
    have hdepth1 : ((d + 1 : ℕ) : ℕ∞) ≤ mvPolyGradedDepth K (Fin n) (idealFactor I J) :=
      le_trans (Nat.cast_le.mpr (by omega)) hdepth
    have hlt : (squarefreeDiffCount K I J (d + 2) : ℤ) <
        alternatingRhoSum K I J d (d + 1) := by
      rw [alternatingRhoSum_succ K I J (by omega : d < d + 1), Nat.add_sub_cancel,
        alternatingRhoSum_self, squarefreeDiffCount_eq_squarefreeIdealCount hJ hJ_deg]
      omega
    have heq := depth_eq_of_lt_alternatingRhoSum hd_pos (by omega : d ≤ d + 1) hdn
      hI hJ hJI hI_deg hdepth1 hlt
    rw [heq] at hdepth
    have := Nat.cast_le.mp hdepth
    omega
  refine ⟨h1, h2, fun h0 ↦ by omega⟩

end MainBounds

/-! ### 3. Proposition `\label{el}`: Principal Squarefree Numerator -/

section PrincipalSquarefree

private lemma squarefreeMonomial_mem_span_image_iff {K : Type u} [CommSemiring K] [Nontrivial K]
    {σ : Type*} {s : Set (Finset σ)} {A : Finset σ} :
    squarefreeMonomial K A ∈ Ideal.span (squarefreeMonomial K '' s) ↔ ∃ C ∈ s, C ⊆ A := by
  classical
  have himg : (squarefreeMonomial K '' s : Set (MvPolynomial σ K)) =
      (fun m : σ →₀ ℕ ↦ monomial m (1 : K)) '' (finsetExp '' s) := by
    ext p
    simp only [Set.mem_image, exists_exists_and_eq_and, squarefreeMonomial_eq_monomial_finsetExp]
  rw [himg, squarefreeMonomial_eq_monomial_finsetExp, mem_ideal_span_monomial_image]
  have hsupp : finsetExp A ∈ (monomial (finsetExp A) (1 : K)).support := by
    rw [support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self _
  refine ⟨fun h ↦ ?_, fun ⟨C, hCs, hCA⟩ α hα ↦ ?_⟩
  · obtain ⟨_, ⟨C, hCs, rfl⟩, hle⟩ := h _ hsupp
    rw [finsetExp_le_iff, support_finsetExp, Finset.coe_subset] at hle
    exact ⟨C, hCs, hle⟩
  · have hα_eq : α = finsetExp A := by
      rw [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hα
      exact hα
    subst hα_eq
    exact ⟨finsetExp C, ⟨C, hCs, rfl⟩,
      finsetExp_le_iff.mpr (by rw [support_finsetExp, Finset.coe_subset]; exact hCA)⟩

private lemma squarefreeMonomial_mem_span_singleton_iff {K : Type u} [CommSemiring K]
    [Nontrivial K] {σ : Type*} {f A : Finset σ} :
    squarefreeMonomial K A ∈ Ideal.span ({squarefreeMonomial K f} : Set (MvPolynomial σ K)) ↔
      f ⊆ A := by
  rw [← Set.image_singleton, squarefreeMonomial_mem_span_image_iff]
  simp

private lemma exists_insert_eq_of_subset_card_add_one {σ : Type*} [DecidableEq σ]
    {f A : Finset σ} (hfA : f ⊆ A) (hcard : A.card = f.card + 1) :
    ∃ k : σ, k ∉ f ∧ insert k f = A := by
  have hdiff : (A \ f).card = 1 := by
    rw [Finset.card_sdiff_of_subset hfA, hcard, Nat.add_sub_cancel_left]
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hdiff
  have hkA : k ∈ A := (Finset.mem_sdiff.mp (hk ▸ Finset.mem_singleton_self k)).1
  have hkf : k ∉ f := (Finset.mem_sdiff.mp (hk ▸ Finset.mem_singleton_self k)).2
  refine ⟨k, hkf, Finset.Subset.antisymm (Finset.insert_subset hkA hfA) fun x hx ↦ ?_⟩
  by_cases hxf : x ∈ f
  · exact Finset.mem_insert_of_mem hxf
  · have hxs : x ∈ ({k} : Finset σ) := hk ▸ Finset.mem_sdiff.mpr ⟨hx, hxf⟩
    exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hxs))

private lemma exists_two_insert_eq_of_subset_card_add_two {σ : Type*} [DecidableEq σ]
    {f G : Finset σ} (hfG : f ⊆ G) (hcard : G.card = f.card + 2) :
    ∃ u v : σ, u ≠ v ∧ u ∉ f ∧ v ∉ f ∧ insert u (insert v f) = G := by
  have hdiff : (G \ f).card = 2 := by
    rw [Finset.card_sdiff_of_subset hfG, hcard, Nat.add_sub_cancel_left]
  obtain ⟨u, v, huv, hG⟩ := Finset.card_eq_two.mp hdiff
  have hu_mem : u ∈ G \ f := hG ▸ Finset.mem_insert_self u {v}
  have hv_mem : v ∈ G \ f := hG ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  refine ⟨u, v, huv, (Finset.mem_sdiff.mp hu_mem).2, (Finset.mem_sdiff.mp hv_mem).2, ?_⟩
  refine Finset.Subset.antisymm
    (Finset.insert_subset (Finset.mem_sdiff.mp hu_mem).1
      (Finset.insert_subset (Finset.mem_sdiff.mp hv_mem).1 hfG)) fun x hx ↦ ?_
  by_cases hxf : x ∈ f
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxf)
  · have hxuv : x ∈ ({u, v} : Finset σ) := hG ▸ Finset.mem_sdiff.mpr ⟨hx, hxf⟩
    rcases Finset.mem_insert.mp hxuv with hxu | hxv
    · rw [hxu]; exact Finset.mem_insert_self u _
    · rw [Finset.mem_singleton.mp hxv]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self v f)

private noncomputable def principalExtSet {K : Type u} [CommSemiring K] {n : ℕ}
    (f : Finset (Fin n)) (J : Ideal (MvPolynomial (Fin n) K)) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun k ↦ k ∉ f ∧ squarefreeMonomial K (insert k f) ∉ J

private lemma mem_principalExtSet {K : Type u} [CommSemiring K] {n : ℕ}
    {f : Finset (Fin n)} {J : Ideal (MvPolynomial (Fin n) K)} {k : Fin n} :
    k ∈ principalExtSet f J ↔ k ∉ f ∧ squarefreeMonomial K (insert k f) ∉ J := by
  classical simp [principalExtSet]

private lemma card_principalExtSet {K : Type u} [CommSemiring K] [Nontrivial K] {n d : ℕ}
    {f : Finset (Fin n)} {J : Ideal (MvPolynomial (Fin n) K)} (hf_card : f.card = d) :
    (principalExtSet f J).card =
      squarefreeDiffCount K (Ideal.span {squarefreeMonomial K f}) J (d + 1) := by
  classical
  rw [squarefreeDiffCount_def]
  refine Finset.card_bij (fun k _ ↦ insert k f) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
    (fun A hA ↦ ?_)
  · obtain ⟨hkf, hkJ⟩ := mem_principalExtSet.mp hk
    exact mem_squarefreeDiffDegFinset_iff.mpr
      ⟨by rw [Finset.card_insert_of_notMem hkf, hf_card],
       squarefreeMonomial_mem_span_singleton_iff.mpr (Finset.subset_insert k f), hkJ⟩
  · have hk₁f := (mem_principalExtSet.mp hk₁).1
    by_contra hne
    have hk₁_in : k₁ ∈ insert k₂ f := heq ▸ Finset.mem_insert_self k₁ f
    rcases Finset.mem_insert.mp hk₁_in with rfl | hmem
    · exact hne rfl
    · exact hk₁f hmem
  · obtain ⟨hA_card, hAI, hAJ⟩ := mem_squarefreeDiffDegFinset_iff.mp hA
    obtain ⟨k, hkf, rfl⟩ := exists_insert_eq_of_subset_card_add_one
      (squarefreeMonomial_mem_span_singleton_iff.mp hAI) (by omega)
    exact ⟨k, mem_principalExtSet.mpr ⟨hkf, hAJ⟩, rfl⟩

private noncomputable def idealFactor_linearEquiv_quotient_colon {K : Type u} [CommRing K]
    {σ : Type*} (f : MvPolynomial σ K) (J : Ideal (MvPolynomial σ K)) :
    (MvPolynomial σ K ⧸ J.colon ({f} : Set (MvPolynomial σ K))) ≃ₗ[MvPolynomial σ K]
      idealFactor (Ideal.span ({f} : Set (MvPolynomial σ K))) J := by
  let S := MvPolynomial σ K
  let I : Ideal S := Ideal.span ({f} : Set S)
  let ISub : Submodule S S := I
  let JSub : Submodule S S := J
  let JCom : Submodule S ↥ISub := Submodule.comap ISub.subtype JSub
  let mulMap : S →ₗ[S] ↥ISub :=
    { toFun := fun p ↦ ⟨p * f, Ideal.mul_mem_left I p (Ideal.mem_span_singleton_self f)⟩
      map_add' := fun p q ↦ Subtype.ext (add_mul p q f)
      map_smul' := fun c p ↦ Subtype.ext (mul_assoc c p f) }
  let ψ : S →ₗ[S] idealFactor I J := JCom.mkQ.comp mulMap
  have hker : LinearMap.ker ψ = (J.colon ({f} : Set S) : Submodule S S) := by
    ext p
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact (Submodule.mem_colon_singleton).symm
  have hsurj : Function.Surjective ψ := by
    intro q
    induction q using Submodule.Quotient.induction_on with | H x =>
    obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp x.2
    refine ⟨p, (Submodule.Quotient.eq JCom).mpr ?_⟩
    change p * f - x.1 ∈ J
    rw [hp, sub_self]
    exact J.zero_mem
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (ψ.quotKerEquivOfSurjective hsurj)

private noncomputable def idealFactor_inf_linearEquiv {K : Type u} [CommRing K] {σ : Type*}
    (T J : Ideal (MvPolynomial σ K)) :
    idealFactor T J ≃ₗ[MvPolynomial σ K] idealFactor T (T ⊓ J) := by
  refine Submodule.quotEquivOfEq _ _ ?_
  ext ⟨x, hx⟩
  simp [Submodule.mem_comap]

private lemma exact_idealFactor_of_le {K : Type u} [CommRing K] {σ : Type*}
    {T I : Ideal (MvPolynomial σ K)} (hTI : T ≤ I) (J : Ideal (MvPolynomial σ K)) :
    let first : idealFactor T J →ₗ[MvPolynomial σ K] idealFactor I J :=
      (Submodule.comap (T : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
        (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))).liftQ
        ((Submodule.comap (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
          (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))).mkQ.comp
          (Submodule.inclusion hTI))
        fun _ hx ↦ by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          exact hx
    let second : idealFactor I J →ₗ[MvPolynomial σ K] idealFactor I (T ⊔ J) :=
      Submodule.factor (Submodule.comap_mono (le_sup_right : J ≤ T ⊔ J))
    Function.Exact first second ∧ Function.Injective first ∧ Function.Surjective second := by
  intro first second
  let JComI := Submodule.comap (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
    (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))
  let JComT := Submodule.comap (T : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
    (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))
  refine ⟨fun q ↦ ?_, ?_, Submodule.factor_surjective _⟩
  · induction q using Submodule.Quotient.induction_on with | H x =>
    change Submodule.Quotient.mk (p := Submodule.comap _ (T ⊔ J : Ideal _)) x = 0 ↔
      ∃ z : idealFactor T J, first z = Submodule.Quotient.mk x
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    refine ⟨fun hxTJ ↦ ?_, ?_⟩
    · obtain ⟨t, htT, j, hjJ, htj⟩ := Submodule.mem_sup.mp hxTJ
      refine ⟨Submodule.Quotient.mk ⟨t, htT⟩, (Submodule.Quotient.eq JComI).mpr ?_⟩
      change t - x.1 ∈ J
      have hdiff : t - x.1 = -j := by dsimp at htj; rw [← htj]; abel
      rw [hdiff]
      exact J.neg_mem hjJ
    · rintro ⟨z, hz⟩
      induction z using Submodule.Quotient.induction_on with | H y =>
      have hyx : y.1 - x.1 ∈ J := (Submodule.Quotient.eq JComI).mp hz
      change x.1 ∈ T ⊔ J
      rw [show x.1 = y.1 - (y.1 - x.1) by abel]
      exact Ideal.sub_mem _ (Ideal.mem_sup_left y.2) (Ideal.mem_sup_right hyx)
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    induction q using Submodule.Quotient.induction_on with | H x =>
    rw [LinearMap.mem_ker] at hq
    have hxJ : x.1 ∈ J := (Submodule.Quotient.mk_eq_zero JComI).mp hq
    rw [Submodule.mem_bot]
    exact (Submodule.Quotient.mk_eq_zero JComT).mpr hxJ

private lemma isSMulRegular_quotient_coordVarIdeal {K : Type u} [CommRing K]
    {n : ℕ} {C : Finset (Fin n)} {a : Fin n} (ha : a ∉ C) :
    IsSMulRegular (MvPolynomial (Fin n) K ⧸ coordVarIdeal K (C : Set (Fin n)))
      (MvPolynomial.X a : MvPolynomial (Fin n) K) := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro q hq
  induction q using Submodule.Quotient.induction_on with | H p =>
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul,
    mem_coordVarIdeal_iff] at hq
  rw [Submodule.Quotient.mk_eq_zero, mem_coordVarIdeal_iff]
  intro m hm
  have hsupp : Finsupp.single a 1 + m ∈ ((X a : MvPolynomial (Fin n) K) * p).support := by
    rw [X, mem_support_iff, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp hm
  obtain ⟨i, hiC, hi0⟩ := hq (Finsupp.single a 1 + m) hsupp
  have hne : a ≠ i := fun heq ↦ ha (heq ▸ hiC)
  simp only [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right hne, zero_add] at hi0
  exact ⟨i, hiC, hi0⟩

private lemma mvPolyGradedDepth_quotient_coordVarIdeal {K : Type u} [Field K] {n : ℕ}
    (C : Finset (Fin n)) :
    mvPolyGradedDepth K (Fin n) (MvPolynomial (Fin n) K ⧸ coordVarIdeal K (C : Set (Fin n))) +
        (C.card : ℕ∞) = (n : ℕ∞) := by
  let S := MvPolynomial (Fin n) K
  let 𝔪 := coordVarIdeal K (Set.univ : Set (Fin n))
  induction C using Finset.induction with
  | empty =>
    rw [Finset.coe_empty, coordVarIdeal_empty, Finset.card_empty, Nat.cast_zero, add_zero,
      mvPolyGradedDepth_congr (Submodule.quotEquivOfEqBot (⊥ : Submodule S S) rfl),
      mvPolyGradedDepth_self K n]
  | @insert a C ha ih =>
    let Q := S ⧸ coordVarIdeal K (C : Set (Fin n))
    have ha_mem : (X a : S) ∈ 𝔪 := by
      dsimp only [𝔪]; rw [coordVarIdeal_def]
      exact Ideal.subset_span ⟨a, Set.mem_univ a, rfl⟩
    have ha_reg := isSMulRegular_quotient_coordVarIdeal (K := K) ha
    let π : Q →ₗ[S] (S ⧸ coordVarIdeal K ((insert a C : Finset (Fin n)) : Set (Fin n))) :=
      Submodule.factor (by
        rw [coordVarIdeal_def, coordVarIdeal_def]
        exact Ideal.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert a C))))
    have hπ_surj : Function.Surjective π := Submodule.factor_surjective _
    have hπ_ker : LinearMap.ker π = (X a : S) • (⊤ : Submodule S Q) := by
      ext q
      induction q using Submodule.Quotient.induction_on with | H p =>
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (p := coordVarIdeal K _) p = 0 ↔
        Submodule.Quotient.mk (p := coordVarIdeal K _) p ∈ (X a : S) • (⊤ : Submodule S Q)
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
      refine ⟨fun hp ↦ ?_, ?_⟩
      · have hsup : coordVarIdeal K ((insert a C : Finset (Fin n)) : Set (Fin n)) =
            coordVarIdeal K (C : Set (Fin n)) ⊔ Ideal.span {(X a : S)} := by
          rw [Finset.coe_insert, Set.insert_eq, coordVarIdeal_union, coordVarIdeal_def,
            Set.image_singleton, sup_comm]
        rw [hsup] at hp
        obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hp
        obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz
        refine ⟨Submodule.Quotient.mk w, Submodule.mem_top, ?_⟩
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, smul_eq_mul]
        exact (show (X a : S) * w - p = -y by rw [← hyz]; abel) ▸
          (coordVarIdeal K (C : Set (Fin n))).neg_mem hy
      · rintro ⟨q', -, hq'⟩
        induction q' using Submodule.Quotient.induction_on with | H w =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, smul_eq_mul] at hq'
        have hXa : (X a : S) * w ∈
            coordVarIdeal K ((insert a C : Finset (Fin n)) : Set (Fin n)) := by
          refine Ideal.mul_mem_right w _ ?_
          rw [coordVarIdeal_def]
          exact Ideal.subset_span ⟨a, by simp, rfl⟩
        have hdiff : (X a : S) * w - p ∈
            coordVarIdeal K ((insert a C : Finset (Fin n)) : Set (Fin n)) := by
          have hsub : coordVarIdeal K (C : Set (Fin n)) ≤
              coordVarIdeal K ((insert a C : Finset (Fin n)) : Set (Fin n)) := by
            rw [coordVarIdeal_def, coordVarIdeal_def]
            exact Ideal.span_mono
              (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert a C)))
          exact hsub hq'
        exact (show p = (X a : S) * w - ((X a : S) * w - p) by abel) ▸ Ideal.sub_mem _ hXa hdiff
    let eQuot : QuotSMulTop (X a : S) Q ≃ₗ[S]
        (S ⧸ coordVarIdeal K ((insert a C : Finset (Fin n)) : Set (Fin n))) :=
      (Submodule.quotEquivOfEq _ _ hπ_ker.symm).trans (π.quotKerEquivOfSurjective hπ_surj)
    have hd_succ := 𝔪.depth_quotSMulTop_succ_eq_depth (ModuleCat.of S Q) ha_mem ha_reg
    change (coordVarIdeal K (Set.univ : Set (Fin n))).depth
        (ModuleCat.of S (QuotSMulTop (X a) Q)) + 1 =
      (coordVarIdeal K (Set.univ : Set (Fin n))).depth (ModuleCat.of S Q) at hd_succ
    rw [Finset.card_insert_of_notMem ha, Nat.cast_succ, ← add_assoc, add_right_comm,
      ← mvPolyGradedDepth_congr eQuot, mvPolyGradedDepth_def, hd_succ,
      ← mvPolyGradedDepth_def, ih]

private lemma mvPolyGradedDepth_principal_of_q_pos {K : Type u} [Field K] {n d : ℕ}
    {f : Finset (Fin n)} {J : Ideal (MvPolynomial (Fin n) K)}
    (hJ : IsSquarefreeMonomialIdeal J) (hf_card : f.card = d)
    (hs : squarefreeDiffCount K (Ideal.span {squarefreeMonomial K f}) J (d + 2) + 1 <
      squarefreeDiffCount K (Ideal.span {squarefreeMonomial K f}) J (d + 1))
    (hq_pos : 0 < squarefreeDiffCount K (Ideal.span {squarefreeMonomial K f}) J (d + 2)) :
    mvPolyGradedDepth K (Fin n) (idealFactor (Ideal.span {squarefreeMonomial K f}) J) =
      ((d + 1 : ℕ) : ℕ∞) := by
  classical
  let S := MvPolynomial (Fin n) K
  let I : Ideal S := Ideal.span {squarefreeMonomial K f}
  have hI : IsSquarefreeMonomialIdeal I := by
    change IsSquarefreeMonomialIdeal (Ideal.span {squarefreeMonomial K f})
    rw [← Set.image_singleton]
    exact isSquarefreeMonomialIdeal_span_image {f}
  have hs' : squarefreeDiffCount K I J (d + 2) + 1 < squarefreeDiffCount K I J (d + 1) := hs
  have hq_pos'' : 0 < squarefreeDiffCount K I J (d + 2) := hq_pos
  have hq_pos' : 0 < (squarefreeDiffDegFinset K I J (d + 2)).card := by
    rwa [← squarefreeDiffCount_def]
  obtain ⟨G, hG⟩ := Finset.card_pos.mp hq_pos'
  obtain ⟨hG_card, hGI, hGJ⟩ := mem_squarefreeDiffDegFinset_iff.mp hG
  have hfG : f ⊆ G := squarefreeMonomial_mem_span_singleton_iff.mp hGI
  obtain ⟨u, v, huv, hu_not, hv_not, hG_eq⟩ :=
    exists_two_insert_eq_of_subset_card_add_two hfG (by omega)
  let B := principalExtSet f J
  have huB : u ∈ B := mem_principalExtSet.mpr ⟨hu_not, fun hmem ↦ by
    obtain ⟨r, hr⟩ := squarefreeMonomial_dvd_of_subset K (show insert u f ⊆ G by
      rw [← hG_eq]; exact Finset.insert_subset_insert u (Finset.subset_insert v f))
    exact hGJ (hr ▸ J.mul_mem_right r hmem)⟩
  have hvB : v ∈ B := mem_principalExtSet.mpr ⟨hv_not, fun hmem ↦ by
    obtain ⟨r, hr⟩ := squarefreeMonomial_dvd_of_subset K (show insert v f ⊆ G by
      rw [← hG_eq]; intro x hx
      rcases Finset.mem_insert.mp hx with hxv | hxf
      · rw [hxv]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self v f)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxf))
    exact hGJ (hr ▸ J.mul_mem_right r hmem)⟩
  have hB_card : B.card = squarefreeDiffCount K I J (d + 1) := card_principalExtSet hf_card
  let B' : Finset (Fin n) := (B.erase u).erase v
  have mem_B' : ∀ k, k ∈ B' ↔ k ≠ v ∧ k ≠ u ∧ k ∈ B := fun k ↦ by
    simp [B', Finset.mem_erase]
  have hB'_card : B'.card = B.card - 2 := by
    have hv_er : v ∈ B.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvB⟩
    rw [Finset.card_erase_of_mem hv_er, Finset.card_erase_of_mem huB]
    omega
  have hB'_ne : B'.Nonempty := Finset.card_pos.mp (by omega)
  let T : Ideal S :=
    Ideal.span (squarefreeMonomial K '' ((fun k ↦ insert k f) '' (B' : Set (Fin n))))
  have hT : IsSquarefreeMonomialIdeal T := isSquarefreeMonomialIdeal_span_image _
  have hTI : T ≤ I := by
    rw [Ideal.span_le]
    rintro _ ⟨A, ⟨k, _, rfl⟩, rfl⟩
    exact squarefreeMonomial_mem_span_singleton_iff.mpr (Finset.subset_insert k f)
  have hT_deg : IsGeneratedInDegreeGe T (d + 1) := by
    refine (isSquarefreeMonomialIdeal_and_isGeneratedInDegreeGe_iff_exists_span.mpr
      ⟨(fun k ↦ insert k f) '' (B' : Set (Fin n)), ?_, rfl⟩).2
    rintro _ ⟨k, hk, rfl⟩
    have hkf := (mem_principalExtSet.mp ((mem_B' k).mp hk).2.2).1
    rw [Finset.card_insert_of_notMem hkf, hf_card]
  have hTJ_deg : IsGeneratedInDegreeGe (T ⊓ J) ((d + 1) + 1) := by
    rw [(hT.inf hJ).isGeneratedInDegreeGe_iff]
    intro A ⟨hAT, hAJ⟩
    have hdeg_le := hT.isGeneratedInDegreeGe_iff.mp hT_deg A hAT
    by_contra! hlt
    have hA_card : A.card = d + 1 := by omega
    obtain ⟨_, ⟨k, hkB', rfl⟩, hle⟩ := squarefreeMonomial_mem_span_image_iff.mp hAT
    obtain ⟨hkf, hkJ⟩ := mem_principalExtSet.mp ((mem_B' k).mp hkB').2.2
    have hcard_ins : (insert k f).card = A.card := by
      rw [Finset.card_insert_of_notMem hkf, hf_card, hA_card]
    have heq : insert k f = A := Finset.eq_of_subset_of_card_le hle hcard_ins.ge
    exact hkJ (heq ▸ hAJ)
  have hTJ_lt : T ⊓ J < T := by
    refine lt_of_le_of_ne inf_le_left fun heq ↦ ?_
    obtain ⟨k₀, hk₀⟩ := hB'_ne
    have hk₀J := (mem_principalExtSet.mp ((mem_B' k₀).mp hk₀).2.2).2
    have hmem : squarefreeMonomial K (insert k₀ f) ∈ T :=
      Ideal.subset_span ⟨insert k₀ f, ⟨k₀, hk₀, rfl⟩, rfl⟩
    rw [← heq] at hmem
    exact hk₀J hmem.2
  have hT_count : squarefreeIdealCount K T (d + 1) = B'.card := by
    rw [squarefreeIdealCount_def, squarefreeDiffCount_def]
    refine (Finset.card_bij (fun k _ ↦ insert k f) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
      (fun A hA ↦ ?_)).symm
    · have hkf := (mem_principalExtSet.mp ((mem_B' k).mp hk).2.2).1
      exact mem_squarefreeDiffDegFinset_iff.mpr
        ⟨by rw [Finset.card_insert_of_notMem hkf, hf_card],
         Ideal.subset_span ⟨insert k f, ⟨k, hk, rfl⟩, rfl⟩, squarefreeMonomial_notMem_bot _⟩
    · have hk₁f := (mem_principalExtSet.mp ((mem_B' k₁).mp hk₁).2.2).1
      by_contra hne
      have hk₁_in : k₁ ∈ insert k₂ f := heq ▸ Finset.mem_insert_self k₁ f
      rcases Finset.mem_insert.mp hk₁_in with rfl | hmem
      · exact hne rfl
      · exact hk₁f hmem
    · obtain ⟨hA_card, hAT, _⟩ := mem_squarefreeDiffDegFinset_iff.mp hA
      obtain ⟨_, ⟨k, hkB', rfl⟩, hle⟩ := squarefreeMonomial_mem_span_image_iff.mp hAT
      have hkf := (mem_principalExtSet.mp ((mem_B' k).mp hkB').2.2).1
      have hcard_ins : (insert k f).card = A.card := by
        rw [Finset.card_insert_of_notMem hkf, hf_card, hA_card]
      exact ⟨k, hkB', Finset.eq_of_subset_of_card_le hle hcard_ins.ge⟩
  have hG_not_T : squarefreeMonomial K G ∉ T := by
    intro hGT
    obtain ⟨_, ⟨k, hkB', rfl⟩, hle⟩ := squarefreeMonomial_mem_span_image_iff.mp hGT
    have hkf := (mem_principalExtSet.mp ((mem_B' k).mp hkB').2.2).1
    have hkv := ((mem_B' k).mp hkB').1
    have hku := ((mem_B' k).mp hkB').2.1
    have hkG : k ∈ G := hle (Finset.mem_insert_self k f)
    rw [← hG_eq] at hkG
    rcases Finset.mem_insert.mp hkG with h | h
    · exact hku h
    · rcases Finset.mem_insert.mp h with h | h
      · exact hkv h
      · exact hkf h
  have hTJ_eq_TJ :
      squarefreeDiffCount K T (T ⊓ J) (d + 2) = squarefreeDiffCount K T J (d + 2) := by
    rw [squarefreeDiffCount_def, squarefreeDiffCount_def]
    congr 1; ext A
    simp only [mem_squarefreeDiffDegFinset_iff, Ideal.mem_inf]
    exact and_congr_right fun _ ↦ ⟨fun ⟨hAT, hnot⟩ ↦ ⟨hAT, fun hAJ ↦ hnot ⟨hAT, hAJ⟩⟩,
      fun ⟨hAT, hnot⟩ ↦ ⟨hAT, fun ⟨_, hAJ⟩ ↦ hnot hAJ⟩⟩
  have hTJ_lt_count : squarefreeDiffCount K T (T ⊓ J) ((d + 1) + 1) <
      squarefreeIdealCount K T (d + 1) := by
    have hlt_q := squarefreeDiffCount_lt_of_mem_sdiff hTI hG hG_not_T
    rw [hTJ_eq_TJ, hT_count]
    omega
  have hd_left : mvPolyGradedDepth K (Fin n) (idealFactor T J) = ((d + 1 : ℕ) : ℕ∞) := by
    rw [mvPolyGradedDepth_congr (idealFactor_inf_linearEquiv T J)]
    exact depth_eq_of_squarefreeIdealCount_gt (Nat.succ_pos d) hT (hT.inf hJ) hTJ_lt
      hT_deg hTJ_deg hTJ_lt_count
  let Gc : Finset (Fin n) := Finset.univ \ G
  have hcolon : (T ⊔ J).colon ({squarefreeMonomial K f} : Set S) =
      coordVarIdeal K (Gc : Set (Fin n)) := by
    refine le_antisymm ?_ ?_
    · intro p hp
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hp
      rw [mem_coordVarIdeal_iff]
      intro β hβ
      by_contra hnone
      push Not at hnone
      have hβG : β.support ⊆ G := fun i hi ↦ by
        by_contra hiG
        exact absurd (hnone i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiG⟩))
          (Finsupp.mem_support_iff.mp hi)
      have hsupp_mul : β + finsetExp f ∈ (p * squarefreeMonomial K f).support := by
        rw [squarefreeMonomial_eq_monomial_finsetExp, mem_support_iff, coeff_mul_monomial]
        simpa using mem_support_iff.mp hβ
      have hmon_TJ : monomial (β + finsetExp f) (1 : K) ∈ T ⊔ J :=
        (hT.isMonomialIdeal.sup hJ.isMonomialIdeal).mem_iff.mp hp _ hsupp_mul
      have hsq_TJ : squarefreeMonomial K (β + finsetExp f).support ∈ T ⊔ J :=
        (hT.sup hJ).monomial_one_mem_iff_squarefreeMonomial_mem.mp hmon_TJ
      have hsub_G : (β + finsetExp f).support ⊆ G := by
        intro i hi
        rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hi
        by_cases hβi : β i = 0
        · have hif : i ∈ f := by
            by_contra hnot
            rw [finsetExp_apply, ite_eq_right hnot] at hi
            omega
          exact hfG hif
        · exact hβG (Finsupp.mem_support_iff.mpr hβi)
      obtain ⟨r, hr⟩ := squarefreeMonomial_dvd_of_subset K hsub_G
      have hG_TJ : squarefreeMonomial K G ∈ T ⊔ J := hr ▸ Ideal.mul_mem_right r _ hsq_TJ
      rw [squarefreeMonomial_eq_monomial_finsetExp] at hG_TJ
      rcases (hT.isMonomialIdeal.monomial_mem_sup_iff hJ.isMonomialIdeal).mp hG_TJ with hGT | hGJ'
      · rw [← squarefreeMonomial_eq_monomial_finsetExp] at hGT; exact hG_not_T hGT
      · rw [← squarefreeMonomial_eq_monomial_finsetExp] at hGJ'; exact hGJ hGJ'
    · rw [coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨k, hk, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul]
      have hkG : k ∉ G := (Finset.mem_sdiff.mp hk).2
      have hkf : k ∉ f := fun hmem ↦ hkG (hfG hmem)
      have hku : k ≠ u := fun hmem ↦
        hkG (by rw [← hG_eq, hmem]; exact Finset.mem_insert_self _ _)
      have hkv : k ≠ v := fun hmem ↦
        hkG (by rw [← hG_eq, hmem]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      rw [← squarefreeMonomial_insert K hkf]
      by_cases hkJ : squarefreeMonomial K (insert k f) ∈ J
      · exact Ideal.mem_sup_right hkJ
      · have hkB' : k ∈ B' := (mem_B' k).mpr ⟨hkv, hku, mem_principalExtSet.mpr ⟨hkf, hkJ⟩⟩
        exact Ideal.mem_sup_left (Ideal.subset_span ⟨insert k f, ⟨k, hkB', rfl⟩, rfl⟩)
  have hd_right : mvPolyGradedDepth K (Fin n) (idealFactor I (T ⊔ J)) = ((d + 2 : ℕ) : ℕ∞) := by
    have heq_quot : idealFactor I (T ⊔ J) ≃ₗ[S] (S ⧸ coordVarIdeal K (Gc : Set (Fin n))) :=
      (idealFactor_linearEquiv_quotient_colon (squarefreeMonomial K f) (T ⊔ J)).symm.trans
        (Submodule.quotEquivOfEq _ _ hcolon)
    rw [mvPolyGradedDepth_congr heq_quot]
    have hsum := mvPolyGradedDepth_quotient_coordVarIdeal (K := K) Gc
    have hGc_card : Gc.card = n - (d + 2) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ G), Finset.card_univ, Fintype.card_fin,
        hG_card]
    have hG_le : d + 2 ≤ n := by
      have := Finset.card_le_univ G
      rw [hG_card, Fintype.card_fin] at this
      exact this
    rw [hGc_card] at hsum
    cases hval : mvPolyGradedDepth K (Fin n) (S ⧸ coordVarIdeal K (Gc : Set (Fin n))) with
    | top => rw [hval] at hsum; simp at hsum
    | coe m =>
      rw [hval] at hsum
      norm_cast at hsum
      exact congrArg Nat.cast (by omega : m = d + 2)
  obtain ⟨hexact, hinj, hsurj⟩ := exact_idealFactor_of_le hTI J
  let 𝔪 := coordVarIdeal K (Set.univ : Set (Fin n))
  have hne : 𝔪.depth (ModuleCat.of S (idealFactor T J)) ≠
      𝔪.depth (ModuleCat.of S (idealFactor I (T ⊔ J))) + 1 := by
    rw [← mvPolyGradedDepth_def, ← mvPolyGradedDepth_def, hd_left, hd_right]
    norm_cast; omega
  have hmid := 𝔪.depth_snd_eq_inf_of_ne_add_one_of_exact _ _ hexact hinj hsurj hne
  rw [mvPolyGradedDepth_def, hmid, ← mvPolyGradedDepth_def, ← mvPolyGradedDepth_def,
    hd_left, hd_right]
  exact inf_of_le_left (Nat.cast_le.mpr (by omega))

private lemma mvPolyGradedDepth_principal_of_q_zero {K : Type u} [Field K] {n d : ℕ}
    {f : Finset (Fin n)} {J : Ideal (MvPolynomial (Fin n) K)}
    (hJ : IsSquarefreeMonomialIdeal J) (hf_card : f.card = d)
    (hs : squarefreeDiffCount K (Ideal.span {squarefreeMonomial K f}) J (d + 2) + 1 <
      squarefreeDiffCount K (Ideal.span {squarefreeMonomial K f}) J (d + 1))
    (hq0 : squarefreeDiffCount K (Ideal.span {squarefreeMonomial K f}) J (d + 2) = 0) :
    mvPolyGradedDepth K (Fin n) (idealFactor (Ideal.span {squarefreeMonomial K f}) J) =
      ((d + 1 : ℕ) : ℕ∞) := by
  classical
  let S := MvPolynomial (Fin n) K
  let I : Ideal S := Ideal.span {squarefreeMonomial K f}
  have hs' : squarefreeDiffCount K I J (d + 2) + 1 < squarefreeDiffCount K I J (d + 1) := hs
  have hq0' : squarefreeDiffCount K I J (d + 2) = 0 := hq0
  let B := principalExtSet f J
  have hB_card : B.card = squarefreeDiffCount K I J (d + 1) := card_principalExtSet hf_card
  have hB_ge2 : 2 ≤ B.card := by omega
  obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
  have hfJ : squarefreeMonomial K f ∉ J := fun hmem ↦
    (mem_principalExtSet.mp hb₁).2 (by
      obtain ⟨r, hr⟩ := squarefreeMonomial_dvd_of_subset K (Finset.subset_insert b₁ f)
      exact hr ▸ J.mul_mem_right r hmem)
  let pairSet : Set (Fin n × Fin n) := {p | p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≠ p.2}
  let L : Ideal S := Ideal.span ((fun p : Fin n × Fin n ↦ (X p.1 : S) * X p.2) '' pairSet)
  have hL_span : L = Ideal.span ((fun α : Fin n →₀ ℕ ↦ monomial α (1 : K)) ''
      ((fun p : Fin n × Fin n ↦ Finsupp.single p.1 1 + Finsupp.single p.2 1) '' pairSet)) := by
    dsimp only [L]
    rw [Set.image_image]
    congr 1; ext q
    simp only [Set.mem_image]
    refine exists_congr fun p ↦ and_congr_right fun _ ↦ by
      rw [X, X, monomial_mul_monomial, one_mul]
  have hL_mon : IsMonomialIdeal L := hL_span ▸ isMonomialIdeal_span_monomial_image _
  have mem_L_mon : ∀ β : Fin n →₀ ℕ, monomial β (1 : K) ∈ L ↔
      ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ a ∈ β.support ∧ b ∈ β.support := by
    intro β
    rw [hL_span, mem_ideal_span_monomial_image]
    have hsupp : β ∈ (monomial β (1 : K)).support := by
      rw [support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self _
    refine ⟨fun h ↦ ?_, fun ⟨a, haB, b, hbB, hab, haβ, hbβ⟩ γ hγ ↦ ?_⟩
    · obtain ⟨_, ⟨p, hp, rfl⟩, hle⟩ := h _ hsupp
      refine ⟨p.1, hp.1, p.2, hp.2.1, hp.2.2, Finsupp.mem_support_iff.mpr ?_,
        Finsupp.mem_support_iff.mpr ?_⟩
      · have h1 := hle p.1
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h1
        omega
      · have h2 := hle p.2
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h2
        omega
    · have hγ_eq : γ = β := by
        rw [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hγ
        exact hγ
      subst hγ_eq
      refine ⟨Finsupp.single a 1 + Finsupp.single b 1, ⟨⟨a, b⟩, ⟨haB, hbB, hab⟩, rfl⟩, fun i ↦ ?_⟩
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      by_cases hia : a = i
      · subst hia
        have hba : b ≠ a := hab.symm
        simp [hba, Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp haβ)]
      · by_cases hib : b = i
        · subst hib
          simp [hia, Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hbβ)]
        · simp [hia, hib]
  have mem_sup_L_mon : ∀ (C : Finset (Fin n)) (β : Fin n →₀ ℕ),
      monomial β (1 : K) ∈ coordVarIdeal K (C : Set (Fin n)) ⊔ L ↔
        (∃ k ∈ C, k ∈ β.support) ∨
          (∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ a ∈ β.support ∧ b ∈ β.support) := by
    intro C β
    rw [(isMonomialIdeal_coordVarIdeal K (C : Set (Fin n))).monomial_mem_sup_iff hL_mon,
      mem_L_mon, mem_coordVarIdeal_iff]
    refine or_congr ⟨fun h ↦ ?_, fun ⟨k, hkC, hkβ⟩ γ hγ ↦ ?_⟩ Iff.rfl
    · obtain ⟨i, hiC, hi0⟩ := h β (by
        rw [support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self _)
      exact ⟨i, hiC, Finsupp.mem_support_iff.mpr hi0⟩
    · have hγ_eq : γ = β := by
        rw [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hγ
        exact hγ
      exact ⟨k, hkC, Finsupp.mem_support_iff.mp (hγ_eq ▸ hkβ)⟩
  let C₀ : Finset (Fin n) := Finset.univ \ (f ∪ B)
  let K₀ : Ideal S := coordVarIdeal K (C₀ : Set (Fin n)) ⊔ L
  have hcolon : J.colon ({squarefreeMonomial K f} : Set S) = K₀ := by
    refine le_antisymm ?_ ?_
    · intro p hp
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hp
      rw [(isMonomialIdeal_coordVarIdeal K (C₀ : Set (Fin n))).sup hL_mon |>.mem_iff]
      intro β hβ
      rw [mem_sup_L_mon]
      by_cases hC₀ : ∃ k ∈ C₀, k ∈ β.support
      · exact Or.inl hC₀
      · right
        push Not at hC₀
        have hβ_sub : β.support ⊆ f ∪ B := fun i hi ↦ by
          by_contra hnot
          exact hC₀ i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩) hi
        have hdiff_sub : β.support \ f ⊆ B := fun i hi ↦ by
          rcases Finset.mem_union.mp (hβ_sub (Finset.mem_sdiff.mp hi).1) with hif | hiB
          · exact absurd hif (Finset.mem_sdiff.mp hi).2
          · exact hiB
        have hsupp_mul : β + finsetExp f ∈ (p * squarefreeMonomial K f).support := by
          rw [squarefreeMonomial_eq_monomial_finsetExp, mem_support_iff, coeff_mul_monomial]
          simpa using mem_support_iff.mp hβ
        have hsq_J : squarefreeMonomial K (β + finsetExp f).support ∈ J :=
          hJ.monomial_one_mem_iff_squarefreeMonomial_mem.mp
            (hJ.isMonomialIdeal.mem_iff.mp hp _ hsupp_mul)
        have hsupp_eq : (β + finsetExp f).support = β.support ∪ f := by
          ext i
          simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_union,
            finsetExp_apply]
          by_cases hif : i ∈ f <;> simp [hif]
        rw [hsupp_eq] at hsq_J
        have h1lt : 1 < (β.support \ f).card := by
          by_contra! hle
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
          · have hsubf : β.support ⊆ f :=
              Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
            rw [Finset.union_eq_right.mpr hsubf] at hsq_J
            exact hfJ hsq_J
          · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
            have hk_diff : k ∈ β.support \ f := hk ▸ Finset.mem_singleton_self k
            have hkJ := (mem_principalExtSet.mp (hdiff_sub hk_diff)).2
            have hsub_ins : β.support ∪ f = insert k f := by
              ext i
              simp only [Finset.mem_union, Finset.mem_insert]
              by_cases hif : i ∈ f
              · simp [hif]
              · have : i ∈ β.support \ f ↔ i = k := by rw [hk, Finset.mem_singleton]
                simp [Finset.mem_sdiff, hif] at this
                simp [hif, this]
            rw [hsub_ins] at hsq_J
            exact hkJ hsq_J
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
        exact ⟨a, hdiff_sub ha, b, hdiff_sub hb, hab,
          (Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp hb).1⟩
    · refine sup_le ?_ ?_
      · rw [coordVarIdeal_def, Ideal.span_le]
        rintro _ ⟨k, hk, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul]
        have hk_not : k ∉ f ∪ B := (Finset.mem_sdiff.mp hk).2
        have hkf : k ∉ f := fun h ↦ hk_not (Finset.mem_union_left B h)
        have hkB : k ∉ B := fun h ↦ hk_not (Finset.mem_union_right f h)
        rw [← squarefreeMonomial_insert K hkf]
        by_contra hkJ
        exact hkB (mem_principalExtSet.mpr ⟨hkf, hkJ⟩)
      · rw [Ideal.span_le]
        rintro _ ⟨p, ⟨haB, hbB, hab⟩, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul]
        have haf := (mem_principalExtSet.mp haB).1
        have hbf := (mem_principalExtSet.mp hbB).1
        have hmul : (X p.1 * X p.2 : S) * squarefreeMonomial K f =
            squarefreeMonomial K (insert p.1 (insert p.2 f)) := by
          rw [mul_assoc, ← squarefreeMonomial_insert K hbf,
            ← squarefreeMonomial_insert K (by simp [hab, haf])]
        rw [hmul]
        by_contra hmem
        have hdeg : (insert p.1 (insert p.2 f)).card = d + 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, haf]),
            Finset.card_insert_of_notMem hbf, hf_card]
        have hmem_deg : insert p.1 (insert p.2 f) ∈ squarefreeDiffDegFinset K I J (d + 2) :=
          mem_squarefreeDiffDegFinset_iff.mpr ⟨hdeg,
            squarefreeMonomial_mem_span_singleton_iff.mpr
              (fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)), hmem⟩
        have hpos : 0 < squarefreeDiffCount K I J (d + 2) := by
          rw [squarefreeDiffCount_def]
          exact Finset.card_pos.mpr ⟨_, hmem_deg⟩
        omega
  let 𝔪 := coordVarIdeal K (Set.univ : Set (Fin n))
  have hpeel : ∀ g : Finset (Fin n), g ⊆ f →
      mvPolyGradedDepth K (Fin n)
          (S ⧸ (coordVarIdeal K ((C₀ ∪ g : Finset (Fin n)) : Set (Fin n)) ⊔ L)) +
        (g.card : ℕ∞) = mvPolyGradedDepth K (Fin n) (S ⧸ K₀) := by
    intro g hg
    induction g using Finset.induction with
    | empty =>
      dsimp only [K₀]
      rw [Finset.union_empty, Finset.card_empty, Nat.cast_zero, add_zero]
    | @insert a g ha ih =>
      have haf : a ∈ f := hg (Finset.mem_insert_self a g)
      have hgf : g ⊆ f := Finset.Subset.trans (Finset.subset_insert a g) hg
      have ha_not_C0g : a ∉ C₀ ∪ g := fun h ↦ by
        rcases Finset.mem_union.mp h with hC0 | hg_mem
        · exact (Finset.mem_sdiff.mp hC0).2 (Finset.mem_union_left B haf)
        · exact ha hg_mem
      have ha_not_B : a ∉ B := fun hB ↦ (mem_principalExtSet.mp hB).1 haf
      let K_g := coordVarIdeal K ((C₀ ∪ g : Finset (Fin n)) : Set (Fin n)) ⊔ L
      let K_ag := coordVarIdeal K ((C₀ ∪ insert a g : Finset (Fin n)) : Set (Fin n)) ⊔ L
      have hreg : IsSMulRegular (S ⧸ K_g) (X a : S) := by
        rw [isSMulRegular_iff_right_eq_zero_of_smul]
        intro q hq
        induction q using Submodule.Quotient.induction_on with | H p =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul] at hq
        rw [Submodule.Quotient.mk_eq_zero]
        have hKg_mon : IsMonomialIdeal K_g :=
          (isMonomialIdeal_coordVarIdeal K _).sup hL_mon
        rw [hKg_mon.mem_iff]
        intro β hβ
        have hsupp : Finsupp.single a 1 + β ∈ ((X a : S) * p).support := by
          rw [X, mem_support_iff, coeff_monomial_mul, one_mul]
          exact mem_support_iff.mp hβ
        have hmon := hKg_mon.mem_iff.mp hq _ hsupp
        rw [mem_sup_L_mon] at hmon ⊢
        rcases hmon with ⟨k, hk, hk_supp⟩ | ⟨x, hxB, y, hyB, hxy, hx_supp, hy_supp⟩
        · left
          have hka : k ≠ a := fun heq ↦ ha_not_C0g (heq ▸ hk)
          rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
            ite_eq_right hka.symm, zero_add] at hk_supp
          exact ⟨k, hk, Finsupp.mem_support_iff.mpr hk_supp⟩
        · right
          have hxa : x ≠ a := fun heq ↦ ha_not_B (heq ▸ hxB)
          have hya : y ≠ a := fun heq ↦ ha_not_B (heq ▸ hyB)
          rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
            ite_eq_right hxa.symm, zero_add] at hx_supp
          rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
            ite_eq_right hya.symm, zero_add] at hy_supp
          exact ⟨x, hxB, y, hyB, hxy, Finsupp.mem_support_iff.mpr hx_supp,
            Finsupp.mem_support_iff.mpr hy_supp⟩
      let π : (S ⧸ K_g) →ₗ[S] (S ⧸ K_ag) := Submodule.factor (sup_le_sup_right (by
        rw [coordVarIdeal_def, coordVarIdeal_def]
        exact Ideal.span_mono (Set.image_mono (Finset.coe_subset.mpr
          (Finset.union_subset_union Finset.Subset.rfl (Finset.subset_insert a g))))) L)
      have hπ_surj : Function.Surjective π := Submodule.factor_surjective _
      have hπ_ker : LinearMap.ker π = (X a : S) • (⊤ : Submodule S (S ⧸ K_g)) := by
        ext q
        induction q using Submodule.Quotient.induction_on with | H p =>
        rw [LinearMap.mem_ker]
        change Submodule.Quotient.mk (p := K_ag) p = 0 ↔
          Submodule.Quotient.mk (p := K_g) p ∈ (X a : S) • (⊤ : Submodule S (S ⧸ K_g))
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
        refine ⟨fun hp ↦ ?_, ?_⟩
        · have hsup : K_ag = K_g ⊔ Ideal.span {(X a : S)} := by
            dsimp only [K_ag, K_g]
            have hunion : ((C₀ ∪ insert a g : Finset (Fin n)) : Set (Fin n)) =
                ({a} : Set (Fin n)) ∪ ((C₀ ∪ g : Finset (Fin n)) : Set (Fin n)) := by
              ext i; simp [or_comm]
            rw [hunion, coordVarIdeal_union, coordVarIdeal_def, Set.image_singleton]
            ac_rfl
          rw [hsup] at hp
          obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hp
          obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz
          refine ⟨Submodule.Quotient.mk w, Submodule.mem_top, ?_⟩
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, smul_eq_mul]
          exact (show (X a : S) * w - p = -y by rw [← hyz]; abel) ▸ K_g.neg_mem hy
        · rintro ⟨q', -, hq'⟩
          induction q' using Submodule.Quotient.induction_on with | H w =>
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, smul_eq_mul] at hq'
          have hXa : (X a : S) * w ∈ K_ag := Ideal.mul_mem_right w _ <| Ideal.mem_sup_left <| by
            rw [coordVarIdeal_def]
            exact Ideal.subset_span ⟨a, by simp, rfl⟩
          have hsub : K_g ≤ K_ag := sup_le_sup_right (by
            rw [coordVarIdeal_def, coordVarIdeal_def]
            exact Ideal.span_mono (Set.image_mono (Finset.coe_subset.mpr
              (Finset.union_subset_union Finset.Subset.rfl (Finset.subset_insert a g))))) L
          exact (show p = (X a : S) * w - ((X a : S) * w - p) by abel) ▸
            K_ag.sub_mem hXa (hsub hq')
      let eQuot : QuotSMulTop (X a : S) (S ⧸ K_g) ≃ₗ[S] (S ⧸ K_ag) :=
        (Submodule.quotEquivOfEq _ _ hπ_ker.symm).trans (π.quotKerEquivOfSurjective hπ_surj)
      have ha_mem : (X a : S) ∈ 𝔪 := by
        dsimp only [𝔪]; rw [coordVarIdeal_def]
        exact Ideal.subset_span ⟨a, Set.mem_univ a, rfl⟩
      have hd_succ := 𝔪.depth_quotSMulTop_succ_eq_depth (ModuleCat.of S (S ⧸ K_g)) ha_mem hreg
      change 𝔪.depth (ModuleCat.of S (QuotSMulTop (X a) (S ⧸ K_g))) + 1 =
        𝔪.depth (ModuleCat.of S (S ⧸ K_g)) at hd_succ
      rw [Finset.card_insert_of_notMem ha, Nat.cast_succ, ← add_assoc, add_right_comm]
      change mvPolyGradedDepth K (Fin n) (S ⧸ K_ag) + 1 + (g.card : ℕ∞) = _
      rw [← mvPolyGradedDepth_congr eQuot, mvPolyGradedDepth_def, hd_succ,
        ← mvPolyGradedDepth_def]
      exact ih hgf
  have hC1 : C₀ ∪ f = Finset.univ \ B := by
    ext i
    simp only [C₀, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, not_or]
    by_cases hif : i ∈ f
    · have hiB : i ∉ B := fun hB ↦ (mem_principalExtSet.mp hB).1 hif
      simp [hif, hiB]
    · simp [hif]
  let C₁ : Finset (Fin n) := Finset.univ \ B
  let K₁ : Ideal S := coordVarIdeal K (C₁ : Set (Fin n)) ⊔ L
  have hK1_mon : IsMonomialIdeal K₁ := (isMonomialIdeal_coordVarIdeal K _).sup hL_mon
  let M₀ := S ⧸ K₁
  let θ : S := ∑ b ∈ B, X b
  have hθ_mem : θ ∈ 𝔪 := Ideal.sum_mem _ fun b _ ↦ by
    dsimp only [𝔪]; rw [coordVarIdeal_def]
    exact Ideal.subset_span ⟨b, Set.mem_univ b, rfl⟩
  have hnot_pow_K1 : ∀ b ∈ B, ∀ m : ℕ, m ≠ 0 → monomial (Finsupp.single b m) (1 : K) ∉ K₁ := by
    intro b hbB m hm hmem
    rw [mem_sup_L_mon] at hmem
    have hsupp_sing : ∀ j, j ∈ (Finsupp.single b m).support → j = b := fun j hj ↦ by
      rw [Finsupp.mem_support_iff] at hj
      by_contra hne
      simp [hne] at hj
    rcases hmem with ⟨k, hkC1, hk_supp⟩ | ⟨x, _, y, _, hxy, hx_supp, hy_supp⟩
    · exact (Finset.mem_sdiff.mp hkC1).2 (hsupp_sing k hk_supp ▸ hbB)
    · exact hxy ((hsupp_sing x hx_supp).trans (hsupp_sing y hy_supp).symm)
  have hθ_reg : IsSMulRegular M₀ θ := by
    rw [isSMulRegular_iff_right_eq_zero_of_smul]
    intro q hq
    induction q using Submodule.Quotient.induction_on with | H p =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul] at hq
    rw [Submodule.Quotient.mk_eq_zero]
    by_contra hp_not
    let S₀ : Finset (Fin n →₀ ℕ) := p.support.filter fun α ↦ monomial α (1 : K) ∉ K₁
    have hS₀_ne : S₀.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hp_not
      rw [hK1_mon.mem_iff]
      intro α hα
      by_contra hnot
      have hmem : α ∈ S₀ := Finset.mem_filter.mpr ⟨hα, hnot⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty α hmem
    let p₀ : S := ∑ α ∈ S₀, monomial α (p.coeff α)
    have hp_sub : p - p₀ ∈ K₁ := by
      have hdecomp : p - p₀ = ∑ α ∈ p.support with monomial α (1 : K) ∈ K₁,
          monomial α (p.coeff α) := by
        have hsum := p.as_sum
        have hsplit := Finset.sum_filter_add_sum_filter_not p.support
          (fun α ↦ monomial α (1 : K) ∈ K₁) (fun α ↦ monomial α (p.coeff α))
        change (∑ α ∈ p.support with monomial α (1 : K) ∈ K₁, monomial α (p.coeff α)) + p₀ =
          ∑ α ∈ p.support, monomial α (p.coeff α) at hsplit
        rw [← hsum] at hsplit
        exact sub_eq_of_eq_add hsplit.symm
      rw [hdecomp]
      refine Ideal.sum_mem _ fun α hα ↦ ?_
      rw [← mul_one (p.coeff α), ← C_mul_monomial]
      exact K₁.mul_mem_left _ (Finset.mem_filter.mp hα).2
    have hθp₀ : θ * p₀ ∈ K₁ := by
      rw [show θ * p₀ = θ * p - θ * (p - p₀) by ring]
      exact K₁.sub_mem hq (K₁.mul_mem_left θ hp_sub)
    obtain ⟨α₀, hα₀⟩ := hS₀_ne
    have hα₀_supp : α₀ ∈ p.support := (Finset.mem_filter.mp hα₀).1
    have hα₀_not : monomial α₀ (1 : K) ∉ K₁ := (Finset.mem_filter.mp hα₀).2
    have hα₀_sub : α₀.support ⊆ B := fun i hi ↦ by
      by_contra hiB
      apply hα₀_not
      rw [mem_sup_L_mon]
      exact Or.inl ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiB⟩, hi⟩
    have hα₀_card : α₀.support.card ≤ 1 := by
      by_contra! hgt
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
      apply hα₀_not
      rw [mem_sup_L_mon]
      exact Or.inr ⟨x, hα₀_sub hx, y, hα₀_sub hy, hxy, hx, hy⟩
    have hp₀_coeff : p₀.coeff α₀ = p.coeff α₀ := by
      dsimp only [p₀]
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single α₀]
      · simp
      · intro γ _ hγα; simp [coeff_monomial, hγα]
      · intro hnot; exact absurd hα₀ hnot
    have h_coeff_mul_X : ∀ (b₀ : Fin n), b₀ ∈ B → ∀ (k : ℕ),
        (θ * p₀).coeff (Finsupp.single b₀ (k + 1)) = p₀.coeff (Finsupp.single b₀ k) := by
      intro b₀ hb₀ k
      dsimp only [θ]
      rw [Finset.sum_mul, MvPolynomial.coeff_sum, Finset.sum_eq_single b₀]
      · rw [X, show Finsupp.single b₀ (k + 1) = Finsupp.single b₀ 1 + Finsupp.single b₀ k by
          rw [← Finsupp.single_add, add_comm], coeff_monomial_mul, one_mul]
      · intro b _ hbb₀
        rw [X, coeff_monomial_mul', ite_eq_right_iff]
        intro hle
        exfalso
        have h1 := hle b
        simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hbb₀] at h1
        omega
      · intro hnot; exact absurd hb₀ hnot
    obtain ⟨b₀, hb₀, k, hk_ne⟩ : ∃ b₀ ∈ B, ∃ k : ℕ, p₀.coeff (Finsupp.single b₀ k) ≠ 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hα₀_card with h0 | h1
      · have h_emp : α₀ = 0 := Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp h0)
        refine ⟨b₁, hb₁, 0, ?_⟩
        rw [Finsupp.single_zero, ← h_emp, hp₀_coeff]
        exact mem_support_iff.mp hα₀_supp
      · obtain ⟨b₀, hb₀_eq⟩ := Finset.card_eq_one.mp h1
        have hb₀ : b₀ ∈ B := hα₀_sub (hb₀_eq ▸ Finset.mem_singleton_self b₀)
        have hα₀_eq : α₀ = Finsupp.single b₀ (α₀ b₀) := by
          ext i
          by_cases hib : i = b₀
          · subst hib; simp
          · have hi_not : i ∉ α₀.support := by rw [hb₀_eq]; simp [hib]
            rw [Finsupp.notMem_support_iff.mp hi_not, Finsupp.single_eq_of_ne hib]
        refine ⟨b₀, hb₀, α₀ b₀, ?_⟩
        rw [← hα₀_eq, hp₀_coeff]
        exact mem_support_iff.mp hα₀_supp
    have hcoeff_succ : (θ * p₀).coeff (Finsupp.single b₀ (k + 1)) ≠ 0 := by
      rw [h_coeff_mul_X b₀ hb₀ k]; exact hk_ne
    exact hnot_pow_K1 b₀ hb₀ (k + 1) (Nat.succ_ne_zero k)
      (hK1_mon.mem_iff.mp hθp₀ _ (mem_support_iff.mpr hcoeff_succ))
  have hd_M0_quot : mvPolyGradedDepth K (Fin n) (QuotSMulTop θ M₀) = 0 := by
    rw [mvPolyGradedDepth_def, Ideal.depth_eq_zero_iff_torsionBySet_ne_bot, Submodule.ne_bot_iff]
    let w : QuotSMulTop θ M₀ := Submodule.Quotient.mk (Submodule.Quotient.mk (X b₁) : M₀)
    refine ⟨w, ?_, ?_⟩
    · rw [Submodule.mem_torsionBySet_iff]
      rintro ⟨a, ha⟩
      have hle : 𝔪 ≤ (⊥ : Submodule S (QuotSMulTop θ M₀)).colon {w} := by
        dsimp only [𝔪]; rw [coordVarIdeal_def, Ideal.span_le]
        rintro _ ⟨i, _, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_colon_singleton, Submodule.mem_bot]
        change Submodule.Quotient.mk (p := θ • (⊤ : Submodule S M₀))
          ((X i : S) • (Submodule.Quotient.mk (X b₁) : M₀)) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        by_cases hiB : i ∈ B
        · by_cases hib1 : i = b₁
          · subst hib1
            refine ⟨(Submodule.Quotient.mk (X i) : M₀), Submodule.mem_top, ?_⟩
            change (Submodule.Quotient.mk (θ * X i) : M₀) = Submodule.Quotient.mk (X i * X i)
            rw [Submodule.Quotient.eq]
            dsimp only [θ]
            rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ hb₁, add_sub_cancel_left]
            exact K₁.sum_mem fun b hb ↦ Ideal.mem_sup_right <| Ideal.subset_span
              ⟨(b, i), ⟨(Finset.mem_erase.mp hb).2, hb₁, (Finset.mem_erase.mp hb).1⟩, rfl⟩
          · suffices h0 : (X i : S) • (Submodule.Quotient.mk (X b₁) : M₀) = 0 by
              rw [h0]; exact Submodule.zero_mem _
            rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
            exact Ideal.mem_sup_right <| Ideal.subset_span ⟨(i, b₁), ⟨hiB, hb₁, hib1⟩, rfl⟩
        · suffices h0 : (X i : S) • (Submodule.Quotient.mk (X b₁) : M₀) = 0 by
            rw [h0]; exact Submodule.zero_mem _
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
          exact Ideal.mem_sup_left <| Ideal.mul_mem_right (X b₁) _ <| by
            rw [coordVarIdeal_def]
            exact Ideal.subset_span ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiB⟩, rfl⟩
      exact (Submodule.mem_bot S).mp (Submodule.mem_colon_singleton.mp (hle ha))
    · intro hw0
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists] at hw0
      obtain ⟨q', -, hq'⟩ := hw0
      induction q' using Submodule.Quotient.induction_on with | H q =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, smul_eq_mul] at hq'
      have hcoeff_single : ∀ b₀ ∈ B,
          (θ * q - X b₁ : MvPolynomial (Fin n) K).coeff (Finsupp.single b₀ 1) =
            q.coeff 0 - if b₀ = b₁ then 1 else 0 := by
        intro b₀ hb₀
        rw [coeff_sub, X, coeff_monomial]
        have hsum : (θ * q : MvPolynomial (Fin n) K).coeff (Finsupp.single b₀ 1) = q.coeff 0 := by
          dsimp only [θ]
          rw [Finset.sum_mul, MvPolynomial.coeff_sum, Finset.sum_eq_single b₀]
          · rw [X]
            have h00 : (monomial (Finsupp.single b₀ 1) (1 : K) * q).coeff
                (Finsupp.single b₀ 1 + 0) = q.coeff 0 := by rw [coeff_monomial_mul, one_mul]
            simpa using h00
          · intro b _ hbb₀
            rw [X, coeff_monomial_mul', ite_eq_right_iff]
            intro hle
            exfalso
            have h0 := hle b
            simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hbb₀] at h0
            omega
          · intro hnot; exact absurd hb₀ hnot
        rw [hsum]
        by_cases hbb : b₀ = b₁
        · subst hbb; simp
        · have hne : Finsupp.single b₁ (1 : ℕ) ≠ Finsupp.single b₀ 1 := fun heq ↦ by
            have := congrArg (fun p : Fin n →₀ ℕ ↦ p b₁) heq
            simp [Ne.symm hbb] at this
          simp [hbb, hne]
      have h1 : (θ * q - X b₁ : MvPolynomial (Fin n) K).coeff (Finsupp.single b₁ 1) = 0 := by
        by_contra hc
        exact hnot_pow_K1 b₁ hb₁ 1 one_ne_zero (hK1_mon.mem_iff.mp hq' _ (mem_support_iff.mpr hc))
      have h2 : (θ * q - X b₁ : MvPolynomial (Fin n) K).coeff (Finsupp.single b₂ 1) = 0 := by
        by_contra hc
        exact hnot_pow_K1 b₂ hb₂ 1 one_ne_zero (hK1_mon.mem_iff.mp hq' _ (mem_support_iff.mpr hc))
      rw [hcoeff_single b₁ hb₁, ite_eq_left rfl] at h1
      rw [hcoeff_single b₂ hb₂, ite_eq_right hb12.symm, sub_zero] at h2
      have hq0 : q.coeff 0 = 1 := sub_eq_zero.mp h1
      rw [hq0] at h2
      exact one_ne_zero h2
  have hd_M0 : mvPolyGradedDepth K (Fin n) M₀ = 1 := by
    have hd_succ := 𝔪.depth_quotSMulTop_succ_eq_depth (ModuleCat.of S M₀) hθ_mem hθ_reg
    change 𝔪.depth (ModuleCat.of S (QuotSMulTop θ M₀)) + 1 =
      𝔪.depth (ModuleCat.of S M₀) at hd_succ
    rw [mvPolyGradedDepth_def, ← hd_succ, ← mvPolyGradedDepth_def, hd_M0_quot, zero_add]
  have heq_quot : idealFactor I J ≃ₗ[S] (S ⧸ K₀) :=
    (idealFactor_linearEquiv_quotient_colon (squarefreeMonomial K f) J).symm.trans
      (Submodule.quotEquivOfEq _ _ hcolon)
  have hpeel_f := hpeel f Finset.Subset.rfl
  rw [hC1, hf_card] at hpeel_f
  change mvPolyGradedDepth K (Fin n) M₀ + (d : ℕ∞) =
    mvPolyGradedDepth K (Fin n) (S ⧸ K₀) at hpeel_f
  rw [mvPolyGradedDepth_congr heq_quot, ← hpeel_f, hd_M0, add_comm]
  norm_cast

/-- **Proposition `\label{el}`**: Let `K` be a field, `f : Finset (Fin n)` with `f.card = d`,
`J ⊆ K[x_1, …, x_n]` a squarefree monomial ideal, and suppose
`squarefreeDiffCount K (Ideal.span {squarefreeMonomial K f}) J (d + 2) + 1 <
  squarefreeDiffCount K (Ideal.span {squarefreeMonomial K f}) J (d + 1)`.
Then `mvPolyGradedDepth K (Fin n) (idealFactor (Ideal.span {squarefreeMonomial K f}) J) = d + 1`.
This generalizes the source statement by omitting the unused hypotheses `1 ≤ d`,
`IsGeneratedInDegreeGe J (d + 1)`, and `J ≤ Ideal.span {squarefreeMonomial K f}`. -/
theorem depth_eq_add_one_of_principal_squarefree {K : Type u} [Field K] {n d : ℕ}
    {f : Finset (Fin n)} {J : Ideal (MvPolynomial (Fin n) K)}
    (hJ : IsSquarefreeMonomialIdeal J) (hf_card : f.card = d)
    (hs : squarefreeDiffCount K (Ideal.span {squarefreeMonomial K f}) J (d + 2) + 1 <
      squarefreeDiffCount K (Ideal.span {squarefreeMonomial K f}) J (d + 1)) :
    mvPolyGradedDepth K (Fin n) (idealFactor (Ideal.span {squarefreeMonomial K f}) J) =
      ((d + 1 : ℕ) : ℕ∞) := by
  rcases Nat.eq_zero_or_pos
      (squarefreeDiffCount K (Ideal.span {squarefreeMonomial K f}) J (d + 2)) with hq0 | hq_pos
  · exact mvPolyGradedDepth_principal_of_q_zero hJ hf_card hs hq0
  · exact mvPolyGradedDepth_principal_of_q_pos hJ hf_card hs hq_pos

/-- Non-degenerate joint-hypothesis witness for Proposition `\label{el}` on
`MvPolynomial (Fin 3) K` (`d = 1`, `I = (x₀)`, `J = (x₀ x₁ x₂)`), verifying
`J < I`, `J ≠ ⊥`, `I ≠ ⊤`, `f.card = 1`, `ρ₃(I \ J) + 1 < ρ₂(I \ J)` (`0 + 1 < 2`), and
`mvPolyGradedDepth K (Fin 3) (idealFactor I J) = 2`. -/
theorem exists_principal_squarefree_depth_eq_add_one (K : Type u) [Field K] :
    ∃ (f : Finset (Fin 3)) (J : Ideal (MvPolynomial (Fin 3) K)),
      let I : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {squarefreeMonomial K f}
      IsSquarefreeMonomialIdeal I ∧ IsSquarefreeMonomialIdeal J ∧
        J < I ∧ J ≠ ⊥ ∧ I ≠ ⊤ ∧ f.card = 1 ∧
        squarefreeDiffCount K I J 3 + 1 < squarefreeDiffCount K I J 2 ∧
        mvPolyGradedDepth K (Fin 3) (idealFactor I J) = 2 := by
  let f : Finset (Fin 3) := {0}
  let J : Ideal (MvPolynomial (Fin 3) K) :=
    Ideal.span {squarefreeMonomial K ({0, 1, 2} : Finset (Fin 3))}
  let I : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {squarefreeMonomial K f}
  have hI : IsSquarefreeMonomialIdeal I := by
    change IsSquarefreeMonomialIdeal (Ideal.span {squarefreeMonomial K f})
    rw [← Set.image_singleton]
    exact isSquarefreeMonomialIdeal_span_image {f}
  have hJ : IsSquarefreeMonomialIdeal J := by
    change IsSquarefreeMonomialIdeal (Ideal.span {squarefreeMonomial K ({0, 1,
      2} : Finset (Fin 3))})
    rw [← Set.image_singleton]
    exact isSquarefreeMonomialIdeal_span_image {{0, 1, 2}}
  have hJI : J < I := by
    refine lt_of_le_of_ne (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)) fun heq ↦ ?_
    · exact squarefreeMonomial_mem_span_singleton_iff.mpr
        (by decide : ({0} : Finset (Fin 3)) ⊆ {0, 1, 2})
    · have hmem : squarefreeMonomial K ({0} : Finset (Fin 3)) ∈ J := by
        rw [heq]; exact Ideal.subset_span (Set.mem_singleton _)
      have hsub := squarefreeMonomial_mem_span_singleton_iff.mp hmem
      revert hsub; decide
  have hJ_ne : J ≠ ⊥ := by
    intro hbot
    have hmem : squarefreeMonomial K ({0, 1, 2} : Finset (Fin 3)) ∈ J :=
      Ideal.subset_span (Set.mem_singleton _)
    rw [hbot] at hmem
    exact squarefreeMonomial_notMem_bot _ hmem
  have hI_ne : I ≠ ⊤ := by
    intro htop
    have hmem : squarefreeMonomial K (∅ : Finset (Fin 3)) ∈ I := htop ▸ Submodule.mem_top
    have hsub := squarefreeMonomial_mem_span_singleton_iff.mp hmem
    revert hsub; decide
  have hdeg2 : squarefreeDiffDegFinset K I J 2 = {{0, 1}, {0, 2}} := by
    ext A
    rw [mem_squarefreeDiffDegFinset_iff, squarefreeMonomial_mem_span_singleton_iff,
      squarefreeMonomial_mem_span_singleton_iff]
    revert A; decide
  have hdeg3 : squarefreeDiffDegFinset K I J 3 = ∅ := by
    ext A
    rw [mem_squarefreeDiffDegFinset_iff, squarefreeMonomial_mem_span_singleton_iff,
      squarefreeMonomial_mem_span_singleton_iff]
    revert A; decide
  have hs : squarefreeDiffCount K I J 3 + 1 < squarefreeDiffCount K I J 2 := by
    rw [squarefreeDiffCount_def, squarefreeDiffCount_def, hdeg2, hdeg3]
    decide
  refine ⟨f, J, hI, hJ, hJI, hJ_ne, hI_ne, by decide, hs, ?_⟩
  simpa using depth_eq_add_one_of_principal_squarefree hJ (by decide : f.card = 1) hs

end PrincipalSquarefree

end Papers.arxiv_1206_3977
