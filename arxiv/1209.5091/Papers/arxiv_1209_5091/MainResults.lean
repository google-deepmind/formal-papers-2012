module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Steenbergen, Caroline Klivans, Sayan
   Mukherjee, "A Cheeger-Type Inequality on Simplicial Complexes", arXiv:1209.5091,
   https://arxiv.org/abs/1209.5091. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1209_5091.DirichletGraph
public import Papers.arxiv_1209_5091.FamilyX
public import Papers.arxiv_1209_5091.FamilyY
public import Papers.arxiv_1209_5091.SharpnessExamples
public import Papers.arxiv_1209_5091.SimplexCheeger

/-!
# Main Results Summary: Graph Cheeger, Standard Simplex Spectrum, and Cochain Counterexamples

Synthesizing headline theorems for `arXiv:1209.5091` (*A Cheeger-type inequality on simplicial
complexes* by John Steenbergen, Caroline Klivans, and Sayan Mukherjee):
1. **Classical two-sided graph Cheeger inequality** (`Sections 1.1–1.2`):
   $(\widetilde{h}^0(K))^2 / (2 \max_{v} d_v) \le \widetilde{\lambda}^0(K) \le 2 \widetilde{h}^0(K)$
   (`reducedCoboundaryCheeger_sq_div_le_reducedUpSpectralGapZero`,
   `two_sided_classical_graph_cheeger`) via median splitting into two Dirichlet problems on the
   $1$-skeleton graph `oneSkeletonGraph K`.
2. **Standard simplex Laplacian spectrum** (`Section 2.5, line 308`):
   $L_k(\Sigma^{m - 1}) = m \cdot \mathrm{id}$ for $1 \le k \le m - 1$
   (`laplacian_standardSimplex_succ`) and $\widetilde{\lambda}^0(\Sigma^{m - 1}) = m$ for $m \ge 2$
   (`reducedUpSpectralGapZero_standardSimplex`).
3. **Failure of higher-dimensional cochain Cheeger inequalities and Proposition 2.10**
   (Section 1.2 and Proposition 2.10):
   no universal upper or lower polynomial Cheeger bound holds for $h^{m - 1}$ and $\lambda^{m - 1}$
   in dimension $m \ge 2$ (`not_exists_cheeger_upper_bound`, `exists_cofaceCount_familyY_eq_two`,
   `not_exists_cheeger_lower_bound`, `proposition_cochain`).

## Main declarations

- **Classical graph Cheeger inequality** (`Papers.arxiv_1209_5091`):
  `oneSkeletonGraph`, `reducedCoboundaryCheeger_sq_div_le_reducedUpSpectralGapZero`,
  `two_sided_classical_graph_cheeger`.
- **Standard simplex Laplacian spectrum** (`Papers.arxiv_1209_5091`):
  `laplacian_standardSimplex_succ`, `hasEigenvalue_laplacian_standardSimplex_succ`,
  `reducedUpSpectralGapZero_standardSimplex`.
- **Proposition 2.10 and cochain impossibilities** (`Papers.arxiv_1209_5091`):
  `not_exists_cheeger_upper_bound_familyX`, `not_exists_cheeger_upper_bound`,
  `exists_cofaceCount_familyY_eq_two`, `sup_cofaceCount_familyY_eq_two`,
  `not_exists_cheeger_lower_bound`, `proposition_cochain`.

## Source correspondence

- `Comb_Boundary_Cheeger_Inequality.tex` (`arXiv:1209.5091`):
  - Section 1.1 (lines 112–116): classical two-sided graph Cheeger inequality
    $h^2 / (2 \max_v d_v) \le \lambda \le 2 h$.
  - Section 1.2 (lines 128–136): impossibility of two-sided polynomial Cheeger bounds on the
    cochain complex for $m > 1$, alongside the positive two-sided top-dimensional boundary Cheeger
    inequality on orientable pseudomanifolds (`two_sided_cheeger_of_isOrientablePseudomanifold`).
  - Section 2.5 (line 308): all nontrivial Laplacian eigenvalues of $\Sigma^{m - 1}$ equal $m$.
  - Section 2.6, Proposition 2.10 (lines 425–431): existential counterexample
    families $X_k$ and $Y_k$ of simplicial $m$-balls.

## Formalization Notes

None in this module; Section 2.5 Lemma 2.6 (`SimplexCheeger`) and Section 2.6 Lemma 2.17
(`FamilyYCounts`, `FamilyY`) discrepancies are documented in `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped InnerProductSpace

universe u

namespace Papers.arxiv_1209_5091

open AbstractSimplicialComplex

/-! ### 1. Classical graph Cheeger inequality ($\widetilde{h}^0, \widetilde{\lambda}^0$) -/

section ClassicalGraphCheeger

/-- Underlying $1$-skeleton simple graph of a simplicial complex `K` on vertex type `ι`: two
distinct vertices `u ≠ v` are adjacent iff `{u, v}` is a $1$-simplex of `K`. -/
def oneSkeletonGraph {ι : Type u} [DecidableEq ι] (K : AbstractSimplicialComplex ι) :
    SimpleGraph ι where
  Adj u v := u ≠ v ∧ ({u, v} : Finset ι) ∈ K
  symm := ⟨fun u v h ↦ ⟨h.1.symm, Finset.pair_comm u v ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional adjacency characterization of `oneSkeletonGraph`. -/
@[simp, grind =]
theorem oneSkeletonGraph_adj {ι : Type u} [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {u v : ι} : (oneSkeletonGraph K).Adj u v ↔ u ≠ v ∧ ({u, v} : Finset ι) ∈ K :=
  Iff.rfl

private theorem lp_two_norm_sq_eq_sum {α : Type u} [Fintype α] (x : lp (fun _ : α ↦ ℝ) 2) :
    ‖x‖ ^ 2 = ∑ c : α, (x c) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, tsum_fintype]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [RCLike.inner_apply, conj_trivial, sq]

private theorem exists_median_le_double_ncard {ι : Type u} [Finite ι] [Nonempty ι] (h : ι → ℝ) :
    ∃ m : ℝ, Nat.card ι ≤ 2 * {v : ι | h v ≤ m}.ncard ∧
      Nat.card ι ≤ 2 * {v : ι | m ≤ h v}.ncard := by
  classical
  let _ := Fintype.ofFinite ι
  let T : Finset ℝ := Finset.univ.image h
  let P : Finset ℝ :=
    T.filter fun x ↦ Fintype.card ι ≤ 2 * (Finset.univ.filter fun v ↦ h v ≤ x).card
  let M : ℝ := T.max' (Finset.image_nonempty.mpr Finset.univ_nonempty)
  have hM_P : M ∈ P := by
    refine Finset.mem_filter.mpr ⟨T.max'_mem _, ?_⟩
    have hfilt : (Finset.univ.filter fun v ↦ h v ≤ M) = Finset.univ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Finset.le_max' T (h v) (Finset.mem_image_of_mem h (Finset.mem_univ v))
    rw [hfilt, Finset.card_univ]
    omega
  set m : ℝ := P.min' ⟨M, hM_P⟩
  have hm_mem : m ∈ P := Finset.min'_mem P ⟨M, hM_P⟩
  have hm_le : Fintype.card ι ≤ 2 * (Finset.univ.filter fun v ↦ h v ≤ m).card :=
    (Finset.mem_filter.mp hm_mem).2
  have hlt_le : 2 * (Finset.univ.filter fun v ↦ h v < m).card ≤ Fintype.card ι := by
    by_cases hemp : (Finset.univ.filter fun v ↦ h v < m).Nonempty
    · let Tlt : Finset ℝ := (Finset.univ.filter fun v ↦ h v < m).image h
      have hTlt_ne : Tlt.Nonempty := Finset.image_nonempty.mpr hemp
      let x₀ : ℝ := Tlt.max' hTlt_ne
      obtain ⟨v₁, hv₁_filt, hv₁_eq⟩ := Finset.mem_image.mp (Tlt.max'_mem hTlt_ne)
      have hx₀_T : x₀ ∈ T := Finset.mem_image.mpr ⟨v₁, Finset.mem_univ v₁, hv₁_eq⟩
      have hx₀_lt : x₀ < m := calc
        x₀ = h v₁ := hv₁_eq.symm
        _ < m := (Finset.mem_filter.mp hv₁_filt).2
      have hx₀_notP : x₀ ∉ P := fun hx₀P ↦ not_lt_of_ge (Finset.min'_le P x₀ hx₀P) hx₀_lt
      have hx₀_card_lt : 2 * (Finset.univ.filter fun v ↦ h v ≤ x₀).card < Fintype.card ι := by
        rw [Finset.mem_filter] at hx₀_notP
        push Not at hx₀_notP
        exact hx₀_notP hx₀_T
      have hsub : (Finset.univ.filter fun v ↦ h v < m) ⊆
          Finset.univ.filter fun v ↦ h v ≤ x₀ := fun v hv ↦
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ v, Finset.le_max' Tlt (h v) (Finset.mem_image_of_mem h hv)⟩
      exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans hx₀_card_lt.le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]
      omega
  have hge_le : Fintype.card ι ≤ 2 * (Finset.univ.filter fun v ↦ m ≤ h v).card := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (p := fun v ↦ h v < m)
    have hcomp : (Finset.univ.filter fun v ↦ ¬ h v < m) =
        Finset.univ.filter fun v ↦ m ≤ h v := by
      ext v; simp [not_lt]
    rw [hcomp, Finset.card_univ] at hsplit
    omega
  refine ⟨m, ?_, ?_⟩
  · simpa [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card'] using hm_le
  · simpa [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card'] using hge_le

private theorem real_posPart_negPart_sq_diff_le (x y m : ℝ) :
    (max (x - m) 0 - max (y - m) 0) ^ 2 + (max (m - x) 0 - max (m - y) 0) ^ 2 ≤
      (x - y) ^ 2 := by
  rcases le_total x m with hxm | hmx <;> rcases le_total y m with hym | hmy
  · rw [max_eq_right (sub_nonpos.mpr hxm), max_eq_right (sub_nonpos.mpr hym),
      max_eq_left (sub_nonneg.mpr hxm), max_eq_left (sub_nonneg.mpr hym)]
    nlinarith
  · rw [max_eq_right (sub_nonpos.mpr hxm), max_eq_left (sub_nonneg.mpr hmy),
      max_eq_left (sub_nonneg.mpr hxm), max_eq_right (sub_nonpos.mpr hmy)]
    have hprod : 0 ≤ (m - x) * (y - m) := mul_nonneg (sub_nonneg.mpr hxm) (sub_nonneg.mpr hmy)
    nlinarith
  · rw [max_eq_left (sub_nonneg.mpr hmx), max_eq_right (sub_nonpos.mpr hym),
      max_eq_right (sub_nonpos.mpr hmx), max_eq_left (sub_nonneg.mpr hym)]
    have hprod : 0 ≤ (x - m) * (m - y) := mul_nonneg (sub_nonneg.mpr hmx) (sub_nonneg.mpr hym)
    nlinarith
  · rw [max_eq_left (sub_nonneg.mpr hmx), max_eq_left (sub_nonneg.mpr hmy),
      max_eq_right (sub_nonpos.mpr hmx), max_eq_right (sub_nonpos.mpr hmy)]
    nlinarith

private theorem realizationCell1_val_eq {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (e : K.RealizationCell 1) :
    e.1.1 = {e.vertexEmbedding 0, e.vertexEmbedding 1} := by
  rw [← e.image_vertexEmbedding]
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩) (fun h1 ↦ ⟨1, h1.symm⟩)⟩
  fin_cases i <;> [exact Or.inl hi.symm; exact Or.inr hi.symm]

private theorem oneSkeletonGraph_neighborSet_ncard_le {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] (v : ι) :
    ((oneSkeletonGraph K).neighborSet v).ncard ≤ cofaceCount K (RealizationCell.vertex K v) := by
  let C : Set (K.RealizationCell 1) :=
    {τ : K.RealizationCell 1 | (RealizationCell.vertex K v).1.1 ⊆ τ.1.1}
  let g : K.RealizationCell 1 → ι := fun τ ↦
    if τ.vertexEmbedding 0 = v then τ.vertexEmbedding 1 else τ.vertexEmbedding 0
  have hsub : (oneSkeletonGraph K).neighborSet v ⊆ g '' C := by
    intro w hw
    rw [SimpleGraph.mem_neighborSet, oneSkeletonGraph_adj] at hw
    let τ : K.RealizationCell 1 := ⟨⟨{v, w}, hw.2⟩, Finset.card_pair hw.1⟩
    refine ⟨τ, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, C, RealizationCell.vertex_val, Finset.singleton_subset_iff]
      exact Finset.mem_insert_self v {w}
    · have hne01 : τ.vertexEmbedding 0 ≠ τ.vertexEmbedding 1 := fun h ↦
        (by decide : (0 : Fin 2) ≠ 1) (τ.vertexEmbedding.injective h)
      have hmem0 : τ.vertexEmbedding 0 ∈ ({v, w} : Finset ι) := τ.vertexEmbedding_mem 0
      have hmem1 : τ.vertexEmbedding 1 ∈ ({v, w} : Finset ι) := τ.vertexEmbedding_mem 1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem0 hmem1
      rcases hmem0 with h0v | h0w
      · simp only [g, h0v, ↓reduceIte]
        exact hmem1.resolve_left (h0v ▸ hne01.symm)
      · simp only [g, h0w, hw.1.symm, ↓reduceIte]
  exact (Set.ncard_le_ncard hsub ((Set.toFinite C).image g)).trans
    (Set.ncard_image_le (Set.toFinite C))

private def edgeFinsetOfSym2 {ι : Type u} [DecidableEq ι] (s : Sym2 ι) : Finset ι :=
  s.lift ⟨fun x y ↦ {x, y}, fun _ _ ↦ Finset.pair_comm _ _⟩

private def cellOneEquivOneSkeletonEdge {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) :
    K.RealizationCell 1 ≃ (oneSkeletonGraph K).edgeSet where
  toFun e :=
    ⟨s(e.vertexEmbedding 0, e.vertexEmbedding 1), by
      rw [SimpleGraph.mem_edgeSet, oneSkeletonGraph_adj]
      refine ⟨fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (e.vertexEmbedding.injective h), ?_⟩
      rw [← realizationCell1_val_eq e]
      exact e.1.2⟩
  invFun s :=
    ⟨⟨edgeFinsetOfSym2 s.1, by
        obtain ⟨s0, hs0⟩ := s
        induction s0 using Sym2.ind with
        | _ x y =>
          have hadj := (oneSkeletonGraph_adj K).mp (((oneSkeletonGraph K).mem_edgeSet).mp hs0)
          change edgeFinsetOfSym2 s(x, y) ∈ K
          rw [edgeFinsetOfSym2, Sym2.lift_mk]
          exact hadj.2⟩,
      by
        obtain ⟨s0, hs0⟩ := s
        induction s0 using Sym2.ind with
        | _ x y =>
          have hadj := (oneSkeletonGraph_adj K).mp (((oneSkeletonGraph K).mem_edgeSet).mp hs0)
          change (edgeFinsetOfSym2 s(x, y)).card = 1 + 1
          rw [edgeFinsetOfSym2, Sym2.lift_mk]
          exact Finset.card_pair hadj.1⟩
  left_inv e := by
    apply RealizationCell.ext
    change edgeFinsetOfSym2 s(e.vertexEmbedding 0, e.vertexEmbedding 1) = e.1.1
    rw [edgeFinsetOfSym2, Sym2.lift_mk, realizationCell1_val_eq e]
  right_inv s := by
    obtain ⟨s0, hs0⟩ := s
    apply Subtype.ext
    induction s0 using Sym2.ind with
    | _ x y =>
      have hadj := (oneSkeletonGraph_adj K).mp (((oneSkeletonGraph K).mem_edgeSet).mp hs0)
      change s(_, _) = s(x, y)
      let e : K.RealizationCell 1 :=
        ⟨⟨edgeFinsetOfSym2 s(x, y), by
            change ({x, y} : Finset ι) ∈ K; exact hadj.2⟩,
          by change ({x, y} : Finset ι).card = 1 + 1; exact Finset.card_pair hadj.1⟩
      have heval : e.1.1 = ({x, y} : Finset ι) := by
        change edgeFinsetOfSym2 s(x, y) = {x, y}
        rw [edgeFinsetOfSym2, Sym2.lift_mk]
      have h0 : e.vertexEmbedding 0 ∈ ({x, y} : Finset ι) := by
        rw [← heval]
        exact e.vertexEmbedding_mem 0
      have h1 : e.vertexEmbedding 1 ∈ ({x, y} : Finset ι) := by
        rw [← heval]
        exact e.vertexEmbedding_mem 1
      have he_eq : ∀ z, z ∈ s(e.vertexEmbedding 0, e.vertexEmbedding 1) ↔ z ∈ s(x, y) := by
        intro z
        simp only [Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton] at h0 h1 ⊢
        have hne : e.vertexEmbedding 0 ≠ e.vertexEmbedding 1 := fun h ↦
          (by decide : (0 : Fin 2) ≠ 1) (e.vertexEmbedding.injective h)
        rcases h0 with h0x | h0y
        · have h1y : e.vertexEmbedding 1 = y := h1.resolve_left (h0x ▸ hne.symm)
          simp [h0x, h1y]
        · have h1x : e.vertexEmbedding 1 = x := h1.resolve_right (h0y ▸ hne.symm)
          simp [h0y, h1x, or_comm]
      exact Sym2.ext he_eq

private theorem reducedCoboundaryCheeger_le_dirichletGraphCheeger_of_median
    {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι) [Finite ι] [Nontrivial ι]
    {S : Set ι} (hS_half : Nat.card ι ≤ 2 * S.ncard) (hS_ne : ∃ v : ι, v ∉ S) :
    reducedCoboundaryCheeger K 0 ≤ dirichletGraphCheeger (oneSkeletonGraph K) S := by
  classical
  let _ := Fintype.ofFinite ι
  refine le_dirichletGraphCheeger hS_ne fun A hAne hdisj ↦ ?_
  let A_fin : Finset ι := (Set.toFinite A).toFinset
  have hAfin_ne : A_fin.Nonempty := (Set.Finite.toFinset_nonempty _).mpr hAne
  have hAfin_le : A_fin.card ≤ Sᶜ.ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact Set.ncard_le_ncard (Set.disjoint_left.mp hdisj) (Set.toFinite _)
  have hS_comp : S.ncard + Sᶜ.ncard = Fintype.card ι := by
    rw [← Set.ncard_union_add_ncard_inter S Sᶜ (Set.toFinite _) (Set.toFinite _),
      Set.union_compl_self, Set.inter_compl_self, Set.ncard_empty, add_zero, Set.ncard_univ,
      Nat.card_eq_fintype_card]
  have h2A : 2 * A_fin.card ≤ Fintype.card ι := by
    rw [Nat.card_eq_fintype_card] at hS_half
    omega
  have hAfin_ne_univ : A_fin ≠ Finset.univ := fun huniv ↦ by
    have hc := Fintype.one_lt_card_iff.mpr (exists_pair_ne ι)
    rw [huniv, Finset.card_univ] at h2A
    omega
  have heq_cut :
      ({e : K.RealizationCell 1 | (e.1.1 ∩ A_fin).card = 1}.ncard : ℝ) =
        ((dirichletEdgeBoundary (oneSkeletonGraph K) A).ncard : ℝ) := by
    congr 1
    let equiv := cellOneEquivOneSkeletonEdge K
    refine Set.ncard_congr (fun e _ ↦ (equiv e).1) (fun e he ↦ ?_)
      (fun e₁ e₂ _ _ h ↦ equiv.injective (Subtype.ext h)) (fun s hs ↦ ?_)
    · change s(e.vertexEmbedding 0, e.vertexEmbedding 1) ∈
        dirichletEdgeBoundary (oneSkeletonGraph K) A
      rw [mk_mem_dirichletEdgeBoundary_iff]
      refine ⟨(equiv e).2, ?_⟩
      have hne : e.vertexEmbedding 0 ≠ e.vertexEmbedding 1 := fun h ↦
        (by decide : (0 : Fin 2) ≠ 1) (e.vertexEmbedding.injective h)
      have hval := realizationCell1_val_eq e
      have hmem0 : e.vertexEmbedding 0 ∈ A ↔ e.vertexEmbedding 0 ∈ A_fin := by simp [A_fin]
      have hmem1 : e.vertexEmbedding 1 ∈ A ↔ e.vertexEmbedding 1 ∈ A_fin := by simp [A_fin]
      change (e.1.1 ∩ A_fin).card = 1 at he
      rw [hval] at he
      by_cases h0 : e.vertexEmbedding 0 ∈ A_fin <;>
        by_cases h1 : e.vertexEmbedding 1 ∈ A_fin
      · simp [Finset.insert_inter_of_mem h0, Finset.singleton_inter_of_mem h1,
          Finset.card_pair hne] at he
      · simp [hmem0, hmem1, h0, h1]
      · simp [hmem0, hmem1, h0, h1]
      · simp [Finset.insert_inter_of_notMem h0, Finset.singleton_inter_of_notMem h1] at he
    · have hs_edge : s ∈ (oneSkeletonGraph K).edgeSet := by
        rw [dirichletEdgeBoundary_def] at hs
        exact hs.1
      obtain ⟨e, he_eq⟩ := equiv.surjective ⟨s, hs_edge⟩
      have he_val : (equiv e).1 = s := congrArg Subtype.val he_eq
      have hcard : (e.1.1 ∩ A_fin).card = 1 := by
        have hs' : (equiv e).1 ∈ dirichletEdgeBoundary (oneSkeletonGraph K) A := by
          rwa [he_val]
        change s(e.vertexEmbedding 0, e.vertexEmbedding 1) ∈
          dirichletEdgeBoundary (oneSkeletonGraph K) A at hs'
        rw [mk_mem_dirichletEdgeBoundary_iff] at hs'
        rw [realizationCell1_val_eq e]
        have hm := hs'.2
        by_cases h0 : e.vertexEmbedding 0 ∈ A <;> by_cases h1 : e.vertexEmbedding 1 ∈ A
        · exfalso; exact (hm.mp h0) h1
        · have h0' : e.vertexEmbedding 0 ∈ A_fin := by simpa [A_fin] using h0
          have h1' : e.vertexEmbedding 1 ∉ A_fin := by simpa [A_fin] using h1
          simp [h0', h1']
        · have h0' : e.vertexEmbedding 0 ∉ A_fin := by simpa [A_fin] using h0
          have h1' : e.vertexEmbedding 1 ∈ A_fin := by simpa [A_fin] using h1
          simp [h0', h1']
        · exfalso; exact h0 (hm.mpr h1)
      exact ⟨e, hcard, he_val⟩
  have hcheeger := reducedCoboundaryCheeger_zero_eq_graphCut K
  have hle : reducedCoboundaryCheeger K 0 ≤
      ({e : K.RealizationCell 1 | (e.1.1 ∩ A_fin).card = 1}.ncard : ℝ) /
        (min (A_fin.card : ℝ) ((Fintype.card ι : ℝ) - (A_fin.card : ℝ))) := by
    rw [hcheeger]
    refine csInf_le ⟨0, ?_⟩ ⟨A_fin, ⟨hAfin_ne, hAfin_ne_univ⟩, ?_⟩
    · rintro _ ⟨B, -, rfl⟩
      exact div_nonneg (Nat.cast_nonneg _)
        (le_min (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr (Finset.card_le_univ B))))
    · push_cast [Nat.cast_sub (Finset.card_le_univ A_fin)]
      rfl
  have hmin_r : min (A_fin.card : ℝ) ((Fintype.card ι : ℝ) - (A_fin.card : ℝ)) =
      (A_fin.card : ℝ) := min_eq_left (by
    have h2A_r : 2 * (A_fin.card : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast h2A
    linarith)
  rw [heq_cut, hmin_r, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset] at hle
  exact hle

/-- **Classical Graph Cheeger Lower Bound** (`Sections 1.1–1.2`, lines 115 and 131): on any finite
simplicial complex $K$ with nontrivial vertex set and maximum vertex degree bound $d_v \le d$
($0 < d$),
$$
  \frac{(\widetilde{h}^0(K))^2}{2 d} \le \widetilde{\lambda}^0(K).
$$
-/
theorem reducedCoboundaryCheeger_sq_div_le_reducedUpSpectralGapZero {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] [Finite ι]
    [Nontrivial ι] {d : ℕ} (hd : 0 < d)
    (hdeg : ∀ v : K.RealizationCell 0, cofaceCount K v ≤ d) :
    (reducedCoboundaryCheeger K 0) ^ 2 / (2 * (d : ℝ)) ≤ reducedUpSpectralGapZero K := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite (K.RealizationCell 0)
  let _ := Fintype.ofFinite (K.RealizationCell 1)
  let G : SimpleGraph ι := oneSkeletonGraph K
  have hG_deg : ∀ v : ι, (G.neighborSet v).ncard ≤ d := fun v ↦
    (oneSkeletonGraph_neighborSet_ncard_le K v).trans (hdeg (RealizationCell.vertex K v))
  have hd2_pos : (0 : ℝ) < 2 * (d : ℝ) := by
    exact_mod_cast Nat.mul_pos (by decide : 0 < 2) hd
  obtain ⟨v₀, v₁, hne₀₁⟩ := ‹Nontrivial ι›
  let f₀ : K.HilbertChain 0 :=
    K.hilbertBasis 0 (RealizationCell.vertex K v₀) -
      K.hilbertBasis 0 (RealizationCell.vertex K v₁)
  have hf₀_orth : f₀ ∈ (Submodule.span ℝ {hilbertConstantZero K})ᗮ := by
    rw [mem_orthogonal_span_hilbertConstantZero_iff, inner_sub_right,
      K.inner_hilbertBasis_right, K.inner_hilbertBasis_right, hilbertConstantZero_apply,
      hilbertConstantZero_apply, sub_self]
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ by
    have hv_ne : RealizationCell.vertex K v₀ ≠ RealizationCell.vertex K v₁ := fun heq ↦
      hne₀₁ (by simpa using congrArg (fun c : K.RealizationCell 0 ↦ c.vertexEmbedding 0) heq)
    have hval := congrArg (fun x : K.HilbertChain 0 ↦ x (RealizationCell.vertex K v₀)) h0
    simp only [f₀, lp.coeFn_sub, Pi.sub_apply, K.hilbertBasis_apply_self,
      K.hilbertBasis_apply_of_ne 0 hv_ne, sub_zero, lp.coeFn_zero, Pi.zero_apply] at hval
    exact one_ne_zero hval
  rw [reducedUpSpectralGapZero_def]
  refine le_csInf ⟨_, f₀, ⟨hf₀_orth, hf₀_ne⟩, rfl⟩ ?_
  rintro _ ⟨f, ⟨hf_orth, hf_ne⟩, rfl⟩
  let h : ι → ℝ := fun v ↦ f (RealizationCell.vertex K v)
  let hve : ι ≃ K.RealizationCell 0 :=
    { toFun := RealizationCell.vertex K
      invFun := fun c ↦ c.vertexEmbedding 0
      left_inv := fun v ↦ RealizationCell.vertexEmbedding_vertex v 0
      right_inv := fun c ↦ (RealizationCell.eq_vertex c).symm }
  have hsum_zero : ∑ v : ι, h v = 0 := by
    have horth := (mem_orthogonal_span_hilbertConstantZero_iff K).mp hf_orth
    rw [inner_hilbertConstantZero_left] at horth
    rwa [← Fintype.sum_equiv hve h (fun c ↦ f c) fun v ↦ rfl] at horth
  have hnorm_f : ‖f‖ ^ 2 = ∑ v : ι, h v ^ 2 := by
    rw [lp_two_norm_sq_eq_sum]
    exact (Fintype.sum_equiv hve (fun v ↦ h v ^ 2) (fun c ↦ f c ^ 2) fun v ↦ rfl).symm
  obtain ⟨m, hm_le, hm_ge⟩ := exists_median_le_double_ncard h
  let S₁ : Set ι := {v : ι | h v ≤ m}
  let S₂ : Set ι := {v : ι | m ≤ h v}
  let g₁ : DirichletCochain0 ι S₁ := ⟨fun u ↦ h u.1 - m, Memℓp.all _⟩
  let g₂ : DirichletCochain0 ι S₂ := ⟨fun u ↦ m - h u.1, Memℓp.all _⟩
  have hext₁ : ∀ v : ι, dirichletExtend S₁ g₁ v = max (h v - m) 0 := fun v ↦ by
    by_cases hv : v ∈ S₁
    · have hle : h v - m ≤ 0 := sub_nonpos.mpr hv
      rw [dirichletExtend_of_mem g₁ hv, max_eq_right hle]
    · have hlt : m < h v := lt_of_not_ge hv
      rw [dirichletExtend_of_notMem g₁ hv, max_eq_left (sub_nonneg.mpr hlt.le)]
  have hext₂ : ∀ v : ι, dirichletExtend S₂ g₂ v = max (m - h v) 0 := fun v ↦ by
    by_cases hv : v ∈ S₂
    · have hle : m - h v ≤ 0 := sub_nonpos.mpr hv
      rw [dirichletExtend_of_mem g₂ hv, max_eq_right hle]
    · have hlt : h v < m := lt_of_not_ge hv
      rw [dirichletExtend_of_notMem g₂ hv, max_eq_left (sub_nonneg.mpr hlt.le)]
  have hdir_bound : ∀ (S : Set ι) (g : DirichletCochain0 ι S),
      Nat.card ι ≤ 2 * S.ncard →
        (reducedCoboundaryCheeger K 0) ^ 2 / (2 * (d : ℝ)) * ‖g‖ ^ 2 ≤
          ⟪g, dirichletGraphLaplacian G S g⟫_ℝ := fun S g hS_half ↦ by
    by_cases hg : g = 0
    · subst hg; simp
    · have hS_ne : ∃ v : ι, v ∉ S := by
        by_contra hnone
        push Not at hnone
        exact hg (lp.ext (funext fun u ↦ (u.2 (hnone u.1)).elim))
      have hcheeger_le :=
        reducedCoboundaryCheeger_le_dirichletGraphCheeger_of_median K hS_half hS_ne
      have hnn := reducedCoboundaryCheeger_nonneg K 0
      have hsq : (reducedCoboundaryCheeger K 0) ^ 2 ≤ (dirichletGraphCheeger G S) ^ 2 :=
        sq_le_sq.mpr
          (by rw [abs_of_nonneg hnn, abs_of_nonneg (hnn.trans hcheeger_le)]; exact hcheeger_le)
      have hdiv : (reducedCoboundaryCheeger K 0) ^ 2 / (2 * (d : ℝ)) ≤
          dirichletGraphSpectralGap G S :=
        (div_le_div_of_nonneg_right hsq hd2_pos.le).trans
          (dirichletGraphCheeger_sq_div_le_dirichletGraphSpectralGap_of_ncard G hd hS_ne hG_deg)
      have hray : dirichletGraphSpectralGap G S * ‖g‖ ^ 2 ≤ ⟪g, dirichletGraphLaplacian G S g⟫_ℝ :=
        (le_div_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hg))).mp
          (dirichletGraphSpectralGap_le_rayleigh hg)
      exact (mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)).trans hray
  have hnorm_ge : ‖f‖ ^ 2 ≤ ‖g₁‖ ^ 2 + ‖g₂‖ ^ 2 := by
    have hnorm_g : ∀ (S : Set ι) (g : DirichletCochain0 ι S),
        ‖g‖ ^ 2 = ∑ v : ι, (dirichletExtend S g v) ^ 2 := fun S g ↦ by
      rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, tsum_fintype]
      symm
      calc ∑ v : ι, dirichletExtend S g v ^ 2
          = ∑ v ∈ Finset.univ.filter (· ∉ S), dirichletExtend S g v ^ 2 := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_).symm
            rw [Finset.mem_filter, not_and] at hv
            have hvS : v ∈ S := by_contra fun hnot ↦ hv (Finset.mem_univ v) hnot
            simp [dirichletExtend_of_mem g hvS]
        _ = ∑ u : {v : ι // v ∉ S}, ⟪g u, g u⟫_ℝ :=
            Finset.sum_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).2⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ congrArg Subtype.val heq)
              (fun ⟨v, hv⟩ _ ↦ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩)
              fun v hv ↦ by
                rw [dirichletExtend_of_notMem g (Finset.mem_filter.mp hv).2,
                  RCLike.inner_apply, conj_trivial, sq]
    rw [hnorm_g S₁ g₁, hnorm_g S₂ g₂, ← Finset.sum_add_distrib]
    have hsum_sq : (∑ v : ι, (dirichletExtend S₁ g₁ v ^ 2 + dirichletExtend S₂ g₂ v ^ 2)) =
        ∑ v : ι, (h v - m) ^ 2 := Finset.sum_congr rfl fun v _ ↦ by
      rw [hext₁ v, hext₂ v]
      rcases le_total (h v) m with hvm | hmv
      · rw [max_eq_right (sub_nonpos.mpr hvm), max_eq_left (sub_nonneg.mpr hvm)]; ring
      · rw [max_eq_left (sub_nonneg.mpr hmv), max_eq_right (sub_nonpos.mpr hmv)]; ring
    have hshift : (∑ v : ι, (h v - m) ^ 2) =
        ∑ v : ι, h v ^ 2 + (Fintype.card ι : ℝ) * m ^ 2 := by
      have hterm : (∑ v : ι, (h v - m) ^ 2) =
          (∑ v : ι, h v ^ 2) - 2 * m * (∑ v : ι, h v) + ∑ _ : ι, m ^ 2 := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        ring
      rw [hterm, hsum_zero, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum_sq, hshift, hnorm_f]
    linarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg m)]
  have hcob_sq : ‖hilbertCoboundary K 0 f‖ ^ 2 =
      ∑ s ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (h u - h v) ^ 2, fun u v ↦ by ring⟩ s := by
    rw [lp_two_norm_sq_eq_sum]
    let equiv := cellOneEquivOneSkeletonEdge K
    let eFin : K.RealizationCell 1 ≃ {s : Sym2 ι // s ∈ G.edgeFinset} :=
      equiv.trans (Equiv.subtypeEquivRight fun s ↦ G.mem_edgeFinset.symm)
    rw [← Finset.sum_coe_sort G.edgeFinset]
    refine Fintype.sum_equiv eFin
      (fun e ↦ (hilbertCoboundary K 0 f e) ^ 2)
      (fun s ↦ Sym2.lift ⟨fun u v ↦ (h u - h v) ^ 2, fun u v ↦ by ring⟩ s.1) fun e ↦ ?_
    change (hilbertCoboundary K 0 f e) ^ 2 =
      Sym2.lift ⟨fun u v ↦ (h u - h v) ^ 2, fun u v ↦ by ring⟩
        s(e.vertexEmbedding 0, e.vertexEmbedding 1)
    rw [Sym2.lift_mk, hilbertCoboundary_apply, Fin.sum_univ_two]
    have hf0 : e.face 0 = RealizationCell.vertex K (e.vertexEmbedding 1) := by
      rw [RealizationCell.eq_vertex (e.face 0)]; simp
    have hf1 : e.face 1 = RealizationCell.vertex K (e.vertexEmbedding 0) := by
      rw [RealizationCell.eq_vertex (e.face 1)]; simp
    rw [hf0, hf1]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul]
    change (h (e.vertexEmbedding 1) + -h (e.vertexEmbedding 0)) ^ 2 =
      (h (e.vertexEmbedding 0) - h (e.vertexEmbedding 1)) ^ 2
    ring
  have hquad_le :
      ⟪g₁, dirichletGraphLaplacian G S₁ g₁⟫_ℝ + ⟪g₂, dirichletGraphLaplacian G S₂ g₂⟫_ℝ ≤
        ‖hilbertCoboundary K 0 f‖ ^ 2 := by
    rw [inner_dirichletGraphLaplacian_self_edgeFinset,
      inner_dirichletGraphLaplacian_self_edgeFinset, hcob_sq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    induction s using Sym2.ind with
    | _ u v =>
      rw [Sym2.lift_mk, Sym2.lift_mk, Sym2.lift_mk]
      dsimp only
      rw [hext₁ u, hext₁ v, hext₂ u, hext₂ v]
      exact real_posPart_negPart_sq_diff_le (h u) (h v) m
  have hmul : (reducedCoboundaryCheeger K 0) ^ 2 / (2 * (d : ℝ)) * ‖f‖ ^ 2 ≤
      ‖hilbertCoboundary K 0 f‖ ^ 2 := by
    calc (reducedCoboundaryCheeger K 0) ^ 2 / (2 * (d : ℝ)) * ‖f‖ ^ 2
        ≤ (reducedCoboundaryCheeger K 0) ^ 2 / (2 * (d : ℝ)) * (‖g₁‖ ^ 2 + ‖g₂‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_ge (div_nonneg (sq_nonneg _) hd2_pos.le)
      _ = (reducedCoboundaryCheeger K 0) ^ 2 / (2 * (d : ℝ)) * ‖g₁‖ ^ 2 +
            (reducedCoboundaryCheeger K 0) ^ 2 / (2 * (d : ℝ)) * ‖g₂‖ ^ 2 := by ring
      _ ≤ ⟪g₁, dirichletGraphLaplacian G S₁ g₁⟫_ℝ + ⟪g₂, dirichletGraphLaplacian G S₂ g₂⟫_ℝ :=
          add_le_add (hdir_bound S₁ g₁ hm_le) (hdir_bound S₂ g₂ hm_ge)
      _ ≤ ‖hilbertCoboundary K 0 f‖ ^ 2 := hquad_le
  exact (le_div_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf_ne))).mpr hmul

/-- **Classical Two-Sided Graph Cheeger Inequality** (`Sections 1.1–1.2`, lines 115 and 131): on
any finite simplicial complex $K$ with nontrivial vertex set and maximum vertex degree bound
$d_v \le d$ ($0 < d$),
$$
  \frac{(\widetilde{h}^0(K))^2}{2 d} \le \widetilde{\lambda}^0(K) \le 2 \widetilde{h}^0(K).
$$
-/
theorem two_sided_classical_graph_cheeger {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] [Finite ι]
    [Nontrivial ι] {d : ℕ} (hd : 0 < d)
    (hdeg : ∀ v : K.RealizationCell 0, cofaceCount K v ≤ d) :
    (reducedCoboundaryCheeger K 0) ^ 2 / (2 * (d : ℝ)) ≤ reducedUpSpectralGapZero K ∧
      reducedUpSpectralGapZero K ≤ 2 * reducedCoboundaryCheeger K 0 :=
  ⟨reducedCoboundaryCheeger_sq_div_le_reducedUpSpectralGapZero K hd hdeg,
    reducedUpSpectralGapZero_le_two_mul_reducedCoboundaryCheeger K⟩

end ClassicalGraphCheeger

/-! ### 2. Standard simplex Laplacian spectrum (`Section 2.5`, line 308) -/

section StandardSimplexSpectrum

private theorem vertexEmbedding_index_eq_card_filter_lt {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {k : ℕ} (τ : K.RealizationCell k) (i : Fin (k + 1)) :
    (i : ℕ) = (τ.1.1.filter fun z ↦ z < τ.vertexEmbedding i).card := by
  have himg : τ.1.1.filter (fun z ↦ z < τ.vertexEmbedding i) =
      (Finset.univ.filter (fun j : Fin (k + 1) ↦ j < i)).image τ.vertexEmbedding := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hzτ, hzl⟩ ↦ ?_, fun ⟨j, hji, hjz⟩ ↦ ?_⟩
    · have hm : z ∈ (Finset.univ.image τ.vertexEmbedding) := by
        rwa [τ.image_vertexEmbedding]
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hm
      exact ⟨j, τ.strictMono_vertexEmbedding.lt_iff_lt.mp hzl, rfl⟩
    · subst hjz
      refine ⟨?_, τ.strictMono_vertexEmbedding.lt_iff_lt.mpr hji⟩
      rw [← τ.image_vertexEmbedding]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  rw [himg, Finset.card_image_of_injective _ τ.vertexEmbedding.injective]
  have hbij : (Finset.univ.filter fun j : Fin (k + 1) ↦ j < i) =
      Finset.Iio i := by ext j; simp
  rw [hbij, Fin.card_Iio]

private theorem inner_hilbertBasis_basis {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (k : ℕ) (x y : K.RealizationCell k) :
    ⟪K.hilbertBasis k x, K.hilbertBasis k y⟫_ℝ = if x = y then 1 else 0 := by
  rw [K.inner_hilbertBasis_left]
  split_ifs with h
  · subst h; exact K.hilbertBasis_apply_self k x
  · exact K.hilbertBasis_apply_of_ne k h

private theorem inner_unit_hodgeLaplacian_standardSimplex_offDiag (n r : ℕ)
    {c d : (standardSimplex n).RealizationCell (r + 1)} (hne : c ≠ d) :
    ⟪laplacian (standardSimplex n) (r + 1) (hilbertBasis (standardSimplex n) (r + 1) c),
      hilbertBasis (standardSimplex n) (r + 1) d⟫_ℝ = 0 := by
  let K := standardSimplex n
  classical
  let _ := Fintype.ofFinite (K.RealizationCell (r + 2))
  have hinner_split :
      ⟪laplacian K (r + 1) (K.hilbertBasis (r + 1) c), K.hilbertBasis (r + 1) d⟫_ℝ =
        ⟪hilbertCoboundary K (r + 1) (K.hilbertBasis (r + 1) c),
          hilbertCoboundary K (r + 1) (K.hilbertBasis (r + 1) d)⟫_ℝ +
        ⟪K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight r
            (K.hilbertBasis (r + 1) c),
          K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight r
            (K.hilbertBasis (r + 1) d)⟫_ℝ := by
    rw [laplacian_eq_upLaplacian_add_downLaplacian, add_apply, inner_add_left,
      upLaplacian_apply, downLaplacian_succ, ContinuousLinearMap.comp_apply]
    congr 1
    · rw [← ContinuousLinearMap.adjoint_inner_right]
      rfl
    · rw [hilbertCoboundary_def, ContinuousLinearMap.adjoint_inner_left]
  by_cases hinter : (c.1.1 ∩ d.1.1).card = r + 1
  · have hunion_card : (c.1.1 ∪ d.1.1).card = r + 3 := by
      have hu := Finset.card_union_add_card_inter c.1.1 d.1.1
      rw [c.2, d.2, hinter] at hu
      omega
    have hc_sdiff : (c.1.1 \ d.1.1).card = 1 := by
      have hsd := Finset.card_sdiff_add_card_inter c.1.1 d.1.1
      rw [c.2, hinter] at hsd
      omega
    have hd_sdiff : (d.1.1 \ c.1.1).card = 1 := by
      have hsd := Finset.card_sdiff_add_card_inter d.1.1 c.1.1
      rw [Finset.inter_comm, d.2, hinter] at hsd
      omega
    obtain ⟨v, hv_sdiff⟩ := Finset.card_eq_one.mp hc_sdiff
    obtain ⟨w, hw_sdiff⟩ := Finset.card_eq_one.mp hd_sdiff
    have hv_mem : v ∈ c.1.1 ∧ v ∉ d.1.1 := by
      rw [← Finset.mem_sdiff, hv_sdiff]
      exact Finset.mem_singleton_self v
    have hw_mem : w ∈ d.1.1 ∧ w ∉ c.1.1 := by
      rw [← Finset.mem_sdiff, hw_sdiff]
      exact Finset.mem_singleton_self w
    have hvw_ne : v ≠ w := fun h ↦ hw_mem.2 (h ▸ hv_mem.1)
    let sFin : Finset (Fin (n + 1)) := c.1.1 ∩ d.1.1
    have hs_mem : sFin ∈ K := mem_standardSimplex_iff.mpr
      (Finset.card_pos.mp (by dsimp [sFin]; rw [hinter]; exact Nat.succ_pos _))
    let s : K.RealizationCell r := ⟨⟨sFin, hs_mem⟩, hinter⟩
    have hc_ins : c.1.1 = insert v sFin := by
      ext z
      simp only [Finset.mem_insert, sFin, Finset.mem_inter]
      constructor
      · intro hzc
        by_cases hzd : z ∈ d.1.1
        · exact Or.inr ⟨hzc, hzd⟩
        · left
          have hz_mem : z ∈ c.1.1 \ d.1.1 := Finset.mem_sdiff.mpr ⟨hzc, hzd⟩
          rw [hv_sdiff, Finset.mem_singleton] at hz_mem
          exact hz_mem
      · rintro (rfl | ⟨hzc, -⟩)
        · exact hv_mem.1
        · exact hzc
    have hd_ins : d.1.1 = insert w sFin := by
      ext z
      simp only [Finset.mem_insert, sFin, Finset.mem_inter]
      constructor
      · intro hzd
        by_cases hzc : z ∈ c.1.1
        · exact Or.inr ⟨hzc, hzd⟩
        · left
          have hz_mem : z ∈ d.1.1 \ c.1.1 := Finset.mem_sdiff.mpr ⟨hzd, hzc⟩
          rw [hw_sdiff, Finset.mem_singleton] at hz_mem
          exact hz_mem
      · rintro (rfl | ⟨-, hzd⟩)
        · exact hw_mem.1
        · exact hzd
    let uFin : Finset (Fin (n + 1)) := c.1.1 ∪ d.1.1
    have hu_mem : uFin ∈ K := mem_standardSimplex_iff.mpr
      (Finset.card_pos.mp (by dsimp [uFin]; rw [hunion_card]; exact Nat.succ_pos _))
    let u : K.RealizationCell (r + 2) := ⟨⟨uFin, hu_mem⟩, hunion_card⟩
    have hcu : c.1.1 ⊆ u.1.1 := Finset.subset_union_left
    have hdu : d.1.1 ⊆ u.1.1 := Finset.subset_union_right
    have hsc : s.1.1 ⊆ c.1.1 := Finset.inter_subset_left
    have hsd : s.1.1 ⊆ d.1.1 := Finset.inter_subset_right
    obtain ⟨i_w, hi_w⟩ := (u.exists_face_eq_iff_subset c).mpr hcu
    obtain ⟨i_v, hi_v⟩ := (u.exists_face_eq_iff_subset d).mpr hdu
    obtain ⟨j_v, hj_v⟩ := (c.exists_face_eq_iff_subset s).mpr hsc
    obtain ⟨j_w, hj_w⟩ := (d.exists_face_eq_iff_subset s).mpr hsd
    have huniq_u : ∀ u' : K.RealizationCell (r + 2), c.1.1 ⊆ u'.1.1 → d.1.1 ⊆ u'.1.1 → u' = u :=
      fun u' hcu' hdu' ↦ RealizationCell.ext <| (Finset.eq_of_subset_of_card_le
        (Finset.union_subset hcu' hdu') (by rw [hunion_card, u'.2])).symm
    have huniq_s : ∀ s' : K.RealizationCell r, s'.1.1 ⊆ c.1.1 → s'.1.1 ⊆ d.1.1 → s' = s :=
      fun s' hsc' hsd' ↦ RealizationCell.ext <| Finset.eq_of_subset_of_card_le
        (Finset.subset_inter hsc' hsd') (by rw [s'.2, hinter])
    have hu_cob : ⟪hilbertCoboundary K (r + 1) (K.hilbertBasis (r + 1) c),
          hilbertCoboundary K (r + 1) (K.hilbertBasis (r + 1) d)⟫_ℝ =
        (-1 : ℝ) ^ (i_w : ℕ) * (-1 : ℝ) ^ (i_v : ℕ) := by
      rw [lp.inner_eq_tsum, tsum_fintype, Finset.sum_eq_single u]
      · simp only [RCLike.inner_apply, conj_trivial, hilbertCoboundary_apply]
        have hsum_c : (∑ i : Fin (r + 3),
            (-1 : ℝ) ^ (i : ℕ) * K.hilbertBasis (r + 1) c (u.face i)) = (-1 : ℝ) ^ (i_w : ℕ) := by
          rw [Finset.sum_eq_single i_w]
          · rw [hi_w, K.hilbertBasis_apply_self, mul_one]
          · intro i _ hi
            rw [K.hilbertBasis_apply_of_ne _ (fun h ↦ hi (u.face_injective (h.trans hi_w.symm))),
              mul_zero]
          · simp
        have hsum_d : (∑ i : Fin (r + 3),
            (-1 : ℝ) ^ (i : ℕ) * K.hilbertBasis (r + 1) d (u.face i)) = (-1 : ℝ) ^ (i_v : ℕ) := by
          rw [Finset.sum_eq_single i_v]
          · rw [hi_v, K.hilbertBasis_apply_self, mul_one]
          · intro i _ hi
            rw [K.hilbertBasis_apply_of_ne _ (fun h ↦ hi (u.face_injective (h.trans hi_v.symm))),
              mul_zero]
          · simp
        rw [hsum_c, hsum_d, mul_comm]
      · intro u' _ hu'
        have hnot : ¬ (c.1.1 ⊆ u'.1.1 ∧ d.1.1 ⊆ u'.1.1) := fun ⟨hc', hd'⟩ ↦ hu' (huniq_u u' hc' hd')
        rcases not_and_or.mp hnot with hc' | hd'
        · have h0 : hilbertCoboundary K (r + 1) (K.hilbertBasis (r + 1) c) u' = 0 := by
            rw [hilbertCoboundary_apply]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hne_f : u'.face i ≠ c := fun h ↦ hc' (by rw [← h]; exact u'.face_val_subset i)
            rw [K.hilbertBasis_apply_of_ne _ hne_f, mul_zero]
          simp [h0]
        · have h0 : hilbertCoboundary K (r + 1) (K.hilbertBasis (r + 1) d) u' = 0 := by
            rw [hilbertCoboundary_apply]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hne_f : u'.face i ≠ d := fun h ↦ hd' (by rw [← h]; exact u'.face_val_subset i)
            rw [K.hilbertBasis_apply_of_ne _ hne_f, mul_zero]
          simp [h0]
      · simp
    have hs_bdy :
        ⟪K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight r
            (K.hilbertBasis (r + 1) c),
          K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight r
            (K.hilbertBasis (r + 1) d)⟫_ℝ =
        (-1 : ℝ) ^ (j_v : ℕ) * (-1 : ℝ) ^ (j_w : ℕ) := by
      rw [K.weightedBoundary_hilbertBasis _ r c, K.weightedBoundary_hilbertBasis _ r d,
        sum_inner]
      simp_rw [inner_sum]
      simp only [K.unitSimplicialWeight_apply, Real.sqrt_one, one_div, inv_one,
        real_inner_smul_left, real_inner_smul_right, inner_hilbertBasis_basis]
      rw [Finset.sum_eq_single j_v]
      · rw [Finset.sum_eq_single j_w]
        · rw [hj_v, hj_w]
          simp only [↓reduceIte, mul_one]
          rw [mul_comm]
        · intro j' _ hj'
          have hne_f : c.face j_v ≠ d.face j' := fun h ↦
            hj' (d.face_injective (hj_w.trans (hj_v.symm.trans h)).symm)
          simp only [hne_f, ↓reduceIte, mul_zero]
        · simp
      · intro j _ hj
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        have hne_f : c.face j ≠ d.face j' := fun h ↦ by
          have hs_eq : c.face j = s := huniq_s (c.face j) (c.face_val_subset j)
            (h ▸ d.face_val_subset j')
          exact hj (c.face_injective (hs_eq.trans hj_v.symm))
        simp only [hne_f, ↓reduceIte, mul_zero]
      · simp
    have hu_emb_w : u.vertexEmbedding i_w = w := by
      have hw_u : w ∈ u.1.1 := hdu hw_mem.1
      have hw_not_c : w ∉ (u.face i_w).1.1 := hi_w ▸ hw_mem.2
      rw [u.face_val] at hw_not_c
      by_contra hne_w
      exact hw_not_c (Finset.mem_erase.mpr ⟨fun h ↦ hne_w h.symm, hw_u⟩)
    have hu_emb_v : u.vertexEmbedding i_v = v := by
      have hv_u : v ∈ u.1.1 := hcu hv_mem.1
      have hv_not_d : v ∉ (u.face i_v).1.1 := hi_v ▸ hv_mem.2
      rw [u.face_val] at hv_not_d
      by_contra hne_v
      exact hv_not_d (Finset.mem_erase.mpr ⟨fun h ↦ hne_v h.symm, hv_u⟩)
    have hc_emb_v : c.vertexEmbedding j_v = v := by
      have hv_not_s : v ∉ (c.face j_v).1.1 := by
        rw [hj_v]
        exact fun hv ↦ hv_mem.2 (hsd hv)
      rw [c.face_val] at hv_not_s
      by_contra hne_v
      exact hv_not_s (Finset.mem_erase.mpr ⟨fun h ↦ hne_v h.symm, hv_mem.1⟩)
    have hd_emb_w : d.vertexEmbedding j_w = w := by
      have hw_not_s : w ∉ (d.face j_w).1.1 := by
        rw [hj_w]
        exact fun hw ↦ hw_mem.2 (hsc hw)
      rw [d.face_val] at hw_not_s
      by_contra hne_w
      exact hw_not_s (Finset.mem_erase.mpr ⟨fun h ↦ hne_w h.symm, hw_mem.1⟩)
    have hiw_idx : (i_w : ℕ) = (u.1.1.filter (· < w)).card := by
      simpa [hu_emb_w] using vertexEmbedding_index_eq_card_filter_lt u i_w
    have hiv_idx : (i_v : ℕ) = (u.1.1.filter (· < v)).card := by
      simpa [hu_emb_v] using vertexEmbedding_index_eq_card_filter_lt u i_v
    have hjv_idx : (j_v : ℕ) = (c.1.1.filter (· < v)).card := by
      simpa [hc_emb_v] using vertexEmbedding_index_eq_card_filter_lt c j_v
    have hjw_idx : (j_w : ℕ) = (d.1.1.filter (· < w)).card := by
      simpa [hd_emb_w] using vertexEmbedding_index_eq_card_filter_lt d j_w
    have hu_eq_vc : u.1.1 = insert w c.1.1 := by
      ext z
      change z ∈ c.1.1 ∪ d.1.1 ↔ z ∈ insert w c.1.1
      rw [Finset.mem_union, Finset.mem_insert, hc_ins, hd_ins, Finset.mem_insert,
        Finset.mem_insert]
      tauto
    have hu_eq_wd : u.1.1 = insert v d.1.1 := by
      ext z
      change z ∈ c.1.1 ∪ d.1.1 ↔ z ∈ insert v d.1.1
      rw [Finset.mem_union, Finset.mem_insert, hc_ins, hd_ins, Finset.mem_insert,
        Finset.mem_insert]
      tauto
    have hpar_diff : (i_w : ℕ) + (i_v : ℕ) = (j_v : ℕ) + (j_w : ℕ) + 1 := by
      rw [hiw_idx, hiv_idx, hjv_idx, hjw_idx]
      have hu_lt_v : (u.1.1.filter (· < v)).card =
          (c.1.1.filter (· < v)).card + if w < v then 1 else 0 := by
        rw [hu_eq_vc, Finset.filter_insert]
        split_ifs with hlt <;> simp [hw_mem.2]
      have hu_lt_w : (u.1.1.filter (· < w)).card =
          (d.1.1.filter (· < w)).card + if v < w then 1 else 0 := by
        rw [hu_eq_wd, Finset.filter_insert]
        split_ifs with hlt <;> simp [hv_mem.2]
      rw [hu_lt_v, hu_lt_w]
      rcases lt_or_gt_of_ne hvw_ne with hlt | hgt <;> split_ifs <;> omega
    rw [hinner_split, hu_cob, hs_bdy, ← pow_add, ← pow_add, hpar_diff, pow_succ]
    ring
  · have hno_u : ∀ u : K.RealizationCell (r + 2), ¬ (c.1.1 ⊆ u.1.1 ∧ d.1.1 ⊆ u.1.1) := by
      rintro u ⟨hc, hd⟩
      have hu_ge : (c.1.1 ∪ d.1.1).card ≤ r + 3 :=
        (Finset.card_le_card (Finset.union_subset hc hd)).trans_eq u.2
      have hinc := Finset.card_union_add_card_inter c.1.1 d.1.1
      rw [c.2, d.2] at hinc
      have hcd_le : (c.1.1 ∩ d.1.1).card ≤ r + 1 := by
        by_contra hge
        have hsub : c.1.1 ∩ d.1.1 = c.1.1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hsub' : c.1.1 ∩ d.1.1 = d.1.1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact hne (RealizationCell.ext (hsub.symm.trans hsub'))
      omega
    have hno_s : ∀ s : K.RealizationCell r, ¬ (s.1.1 ⊆ c.1.1 ∧ s.1.1 ⊆ d.1.1) := by
      rintro s ⟨hc, hd⟩
      have hs_le : r + 1 ≤ (c.1.1 ∩ d.1.1).card :=
        s.2.symm.trans_le (Finset.card_le_card (Finset.subset_inter hc hd))
      have hcd_le : (c.1.1 ∩ d.1.1).card ≤ r + 1 := by
        by_contra hge
        have hsub : c.1.1 ∩ d.1.1 = c.1.1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hsub' : c.1.1 ∩ d.1.1 = d.1.1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact hne (RealizationCell.ext (hsub.symm.trans hsub'))
      exact hinter (by omega)
    have hcob0 : ⟪hilbertCoboundary K (r + 1) (K.hilbertBasis (r + 1) c),
        hilbertCoboundary K (r + 1) (K.hilbertBasis (r + 1) d)⟫_ℝ = 0 := by
      rw [lp.inner_eq_tsum, tsum_fintype]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      rcases not_and_or.mp (hno_u u) with hc' | hd'
      · have h0 : hilbertCoboundary K (r + 1) (K.hilbertBasis (r + 1) c) u = 0 := by
          rw [hilbertCoboundary_apply]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hne_f : u.face i ≠ c := fun h ↦ hc' (by rw [← h]; exact u.face_val_subset i)
          rw [K.hilbertBasis_apply_of_ne _ hne_f, mul_zero]
        simp [h0]
      · have h0 : hilbertCoboundary K (r + 1) (K.hilbertBasis (r + 1) d) u = 0 := by
          rw [hilbertCoboundary_apply]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hne_f : u.face i ≠ d := fun h ↦ hd' (by rw [← h]; exact u.face_val_subset i)
          rw [K.hilbertBasis_apply_of_ne _ hne_f, mul_zero]
        simp [h0]
    have hbdy0 :
        ⟪K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight r
            (K.hilbertBasis (r + 1) c),
          K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight r
            (K.hilbertBasis (r + 1) d)⟫_ℝ = 0 := by
      rw [K.weightedBoundary_hilbertBasis _ r c, K.weightedBoundary_hilbertBasis _ r d,
        sum_inner]
      simp_rw [inner_sum]
      simp only [K.unitSimplicialWeight_apply, Real.sqrt_one, one_div, inv_one,
        real_inner_smul_left, real_inner_smul_right, inner_hilbertBasis_basis]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hne_f : c.face i ≠ d.face j := fun h ↦
        hno_s (c.face i) ⟨c.face_val_subset i, by rw [h]; exact d.face_val_subset j⟩
      simp only [hne_f, ↓reduceIte, mul_zero]
    rw [hinner_split, hcob0, hbdy0, add_zero]

private theorem inner_unit_hodgeLaplacian_standardSimplex_diag (n r : ℕ)
    (c : (standardSimplex n).RealizationCell (r + 1)) :
    ⟪laplacian (standardSimplex n) (r + 1) (hilbertBasis (standardSimplex n) (r + 1) c),
      hilbertBasis (standardSimplex n) (r + 1) c⟫_ℝ = (n + 1 : ℝ) := by
  let K := standardSimplex n
  rw [laplacian_def, K.inner_unit_hodgeLaplacian_succ_hilbertBasis r c]
  have hup_card : K.upDegree (r + 1) c = (Finset.univ \ c.1.1).card := by
    rw [K.upDegree_def]
    let f : {x : Fin (n + 1) // x ∈ Finset.univ \ c.1.1} →
        {c' : K.RealizationCell (r + 2) | c.1.1 ⊆ c'.1.1} := fun ⟨x, hx⟩ ↦
      have hx_not : x ∉ c.1.1 := (Finset.mem_sdiff.mp hx).2
      ⟨⟨⟨insert x c.1.1, mem_standardSimplex_iff.mpr (Finset.insert_nonempty x c.1.1)⟩,
        by rw [Finset.card_insert_of_notMem hx_not, c.2]⟩, Finset.subset_insert x c.1.1⟩
    have hf_inj : Function.Injective f := fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq ↦ Subtype.ext <| by
      have hval : insert x₁ c.1.1 = insert x₂ c.1.1 := congrArg (fun z ↦ z.1.1.1) heq
      have hmem : x₁ ∈ insert x₂ c.1.1 := by
        rw [← hval]
        exact Finset.mem_insert_self x₁ c.1.1
      exact (Finset.mem_insert.mp hmem).elim id fun hc ↦ ((Finset.mem_sdiff.mp hx₁).2 hc).elim
    have hf_surj : Function.Surjective f := fun ⟨c', hc'⟩ ↦ by
      have hcard_sdiff : (c'.1.1 \ c.1.1).card = 1 := by
        rw [Finset.card_sdiff_of_subset hc', c'.2, c.2]
        omega
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
      have hx_mem : x ∈ c'.1.1 ∧ x ∉ c.1.1 := by
        rw [← Finset.mem_sdiff, hx_eq]
        exact Finset.mem_singleton_self x
      refine ⟨⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_mem.2⟩⟩, Subtype.ext <|
        RealizationCell.ext ?_⟩
      change insert x c.1.1 = c'.1.1
      ext y
      simp only [Finset.mem_insert]
      refine ⟨fun h ↦ h.elim (fun hxy ↦ hxy ▸ hx_mem.1) fun hyc ↦ hc' hyc, fun hy ↦ ?_⟩
      by_cases hyc : y ∈ c.1.1
      · exact Or.inr hyc
      · left
        have hys : y ∈ c'.1.1 \ c.1.1 := Finset.mem_sdiff.mpr ⟨hy, hyc⟩
        rwa [hx_eq, Finset.mem_singleton] at hys
    let e := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_congr (fun c' hc' ↦ (e.symm ⟨c', hc'⟩).1)
      (fun c' hc' ↦ Finset.mem_coe.mpr (e.symm ⟨c', hc'⟩).2)
      (fun c₁ c₂ hc₁ hc₂ h ↦ congrArg Subtype.val (e.symm.injective (Subtype.ext h)))
      fun x hx ↦ ⟨(e ⟨x, Finset.mem_coe.mp hx⟩).1, (e ⟨x, Finset.mem_coe.mp hx⟩).2,
        congrArg Subtype.val (e.symm_apply_apply ⟨x, Finset.mem_coe.mp hx⟩)⟩
  rw [hup_card, Finset.card_sdiff_of_subset (Finset.subset_univ c.1.1), Finset.card_univ,
    Fintype.card_fin, c.2]
  have hle : r + 2 ≤ n + 1 := by
    have := Finset.card_le_univ c.1.1
    rw [Fintype.card_fin, c.2] at this
    exact this
  have hsum_nat : n + 1 - (r + 1 + 1) + (r + 1 + 1) = n + 1 := by omega
  have hcast : ((n + 1 - (r + 1 + 1) : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 1 := by
    exact_mod_cast hsum_nat
  linarith

/-- **Standard Simplex Positive-Dimension Laplacian Identity** (`Section 2.5, line 308`): for
every $n \ge 0$ and every positive degree $k = r + 1 \ge 1$, the combinatorial $k$-th Laplacian on
$\Sigma^n$ (`standardSimplex n`) equals $(n + 1) \cdot \mathrm{id}$. -/
theorem laplacian_standardSimplex_succ (n r : ℕ) :
    laplacian (standardSimplex n) (r + 1) =
      (n + 1 : ℝ) • ContinuousLinearMap.id ℝ ((standardSimplex n).HilbertChain (r + 1)) := by
  let K := standardSimplex n
  classical
  let _ := Fintype.ofFinite (K.RealizationCell (r + 1))
  ext f c
  rw [← K.inner_hilbertBasis_right (r + 1) (laplacian K (r + 1) f) c,
    smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have hf_exp : f = ∑ d : K.RealizationCell (r + 1), f d • K.hilbertBasis (r + 1) d := by
    ext x
    rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single x]
    · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, K.hilbertBasis_apply_self, mul_one]
    · intro d _ hdx
      simp [K.hilbertBasis_apply_of_ne _ hdx.symm]
    · simp
  conv_lhs => rw [hf_exp, map_sum]
  rw [sum_inner]
  simp_rw [map_smul, real_inner_smul_left]
  rw [Finset.sum_eq_single c]
  · rw [inner_unit_hodgeLaplacian_standardSimplex_diag n r c, mul_comm]
  · intro d _ hdc
    rw [inner_unit_hodgeLaplacian_standardSimplex_offDiag n r hdc, mul_zero]
  · simp

/-- **Standard Simplex Laplacian Eigenvalue Characterization** (`Section 2.5, line 308`): for
every $m \ge 1$ and $1 \le k < m$, the combinatorial Laplacian $L_k(\Sigma^{m - 1})$ has $m$ as an
eigenvalue and every eigenvalue of $L_k(\Sigma^{m - 1})$ equals $m$. -/
theorem hasEigenvalue_laplacian_standardSimplex_succ {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    ∀ μ : ℝ, Module.End.HasEigenvalue (laplacian (standardSimplex (m - 1)) k).toLinearMap μ ↔
      μ = (m : ℝ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  subst hn
  rw [Nat.succ_sub_one]
  intro μ
  have hlap := laplacian_standardSimplex_succ n r
  have hne : Nonempty ((standardSimplex n).RealizationCell (r + 1)) := by
    obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (n + 1))))
      (n := r + 2) (by rw [Finset.card_fin]; omega)
    exact ⟨⟨⟨s, mem_standardSimplex_iff.mpr (Finset.card_pos.mp (by omega))⟩, hs⟩⟩
  obtain ⟨c₀⟩ := hne
  have hbc : (standardSimplex n).hilbertBasis (r + 1) c₀ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x ↦ x c₀) h0
    rw [(standardSimplex n).hilbertBasis_apply_self, lp.coeFn_zero, Pi.zero_apply] at h1
    exact one_ne_zero h1
  constructor
  · intro hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv1 : laplacian (standardSimplex n) (r + 1) v = μ • v := hv.apply_eq_smul
    rw [hlap, smul_apply, ContinuousLinearMap.id_apply] at hv1
    rw [Nat.cast_succ]
    exact (smul_left_injective ℝ hv.2 hv1).symm
  · rintro rfl
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_, hbc⟩
    change laplacian (standardSimplex n) (r + 1) ((standardSimplex n).hilbertBasis (r + 1) c₀) =
      ((n.succ : ℕ) : ℝ) • ((standardSimplex n).hilbertBasis (r + 1) c₀)
    rw [hlap, smul_apply, ContinuousLinearMap.id_apply, Nat.cast_succ]

/-- **Standard Simplex Reduced Degree-$0$ Spectral Gap** (`Section 2.5, line 308`): for every
$m \ge 2$, $\widetilde{\lambda}^0(\Sigma^{m - 1}) = m$. -/
theorem reducedUpSpectralGapZero_standardSimplex {m : ℕ} (hm : 2 ≤ m) :
    reducedUpSpectralGapZero (standardSimplex (m - 1)) = (m : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.succ_sub_one]
  let K := standardSimplex n
  classical
  let _ := Fintype.ofFinite (K.RealizationCell 0)
  let _ := Fintype.ofFinite (K.RealizationCell 1)
  have hray : ∀ f : K.HilbertChain 0, f ∈ (Submodule.span ℝ {hilbertConstantZero K})ᗮ → f ≠ 0 →
      ‖hilbertCoboundary K 0 f‖ ^ 2 / ‖f‖ ^ 2 = ((n + 1 : ℕ) : ℝ) := fun f hf_orth hf0 ↦ by
    let h : Fin (n + 1) → ℝ := fun v ↦ f (RealizationCell.vertex K v)
    let hve : Fin (n + 1) ≃ K.RealizationCell 0 :=
      { toFun := RealizationCell.vertex K
        invFun := fun c ↦ c.vertexEmbedding 0
        left_inv := fun v ↦ RealizationCell.vertexEmbedding_vertex v 0
        right_inv := fun c ↦ (RealizationCell.eq_vertex c).symm }
    have hsum_zero : ∑ v : Fin (n + 1), h v = 0 := by
      have horth := (mem_orthogonal_span_hilbertConstantZero_iff K).mp hf_orth
      rw [inner_hilbertConstantZero_left] at horth
      rwa [← Fintype.sum_equiv hve h (fun c ↦ f c) fun _ ↦ rfl] at horth
    have hnorm_f : ‖f‖ ^ 2 = ∑ v : Fin (n + 1), h v ^ 2 := by
      rw [lp_two_norm_sq_eq_sum]
      exact (Fintype.sum_equiv hve (fun v ↦ h v ^ 2) (fun c ↦ f c ^ 2) fun _ ↦ rfl).symm
    have hpair_sum :
        (∑ u : Fin (n + 1), ∑ v : Fin (n + 1), (h u - h v) ^ 2) =
          2 * ((n + 1 : ℝ) * ∑ u : Fin (n + 1), h u ^ 2 - (∑ u : Fin (n + 1), h u) ^ 2) := by
      simp_rw [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
        ← Finset.sum_mul]
      push_cast
      ring
    have hG_cob : 2 * ‖hilbertCoboundary K 0 f‖ ^ 2 =
        ∑ u : Fin (n + 1), ∑ v : Fin (n + 1), (h u - h v) ^ 2 := by
      let P : Finset (Fin (n + 1) × Fin (n + 1)) :=
        Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 ≠ p.2
      have hP_sum : (∑ u : Fin (n + 1), ∑ v : Fin (n + 1), (h u - h v) ^ 2) =
          ∑ p ∈ P, (h p.1 - h p.2) ^ 2 := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases huv : u = v <;> simp [huv]
      let equiv := cellOneEquivOneSkeletonEdge K
      let π : Fin (n + 1) × Fin (n + 1) → Sym2 (Fin (n + 1)) := fun p ↦ s(p.1, p.2)
      have hmaps : ∀ p ∈ P, π p ∈ (oneSkeletonGraph K).edgeSet := fun p hp ↦ by
        rw [SimpleGraph.mem_edgeSet, oneSkeletonGraph_adj]
        exact ⟨(Finset.mem_filter.mp hp).2,
          mem_standardSimplex_iff.mpr (Finset.insert_nonempty _ _)⟩
      have hmaps_fin : ∀ p ∈ P, π p ∈ (Set.toFinite (oneSkeletonGraph K).edgeSet).toFinset :=
        fun p hp ↦ (Set.Finite.mem_toFinset _).mpr (hmaps p hp)
      rw [hP_sum, ← Finset.sum_fiberwise_of_maps_to hmaps_fin]
      rw [lp_two_norm_sq_eq_sum, Finset.mul_sum]
      let eFin : K.RealizationCell 1 ≃
          {s : Sym2 (Fin (n + 1)) // s ∈ (Set.toFinite (oneSkeletonGraph K).edgeSet).toFinset} :=
        equiv.trans (Equiv.subtypeEquivRight fun s ↦ (Set.Finite.mem_toFinset _).symm)
      rw [← Finset.sum_coe_sort ((Set.toFinite (oneSkeletonGraph K).edgeSet).toFinset)]
      refine Fintype.sum_equiv eFin (fun e ↦ 2 * (hilbertCoboundary K 0 f e) ^ 2)
        (fun s ↦ ∑ p ∈ P.filter (fun p ↦ π p = s.1), (h p.1 - h p.2) ^ 2) fun e ↦ ?_
      have hfib : P.filter (fun p ↦ π p = s(e.vertexEmbedding 0, e.vertexEmbedding 1)) =
          {(e.vertexEmbedding 0, e.vertexEmbedding 1),
            (e.vertexEmbedding 1, e.vertexEmbedding 0)} := by
        ext ⟨x, y⟩
        have hne : e.vertexEmbedding 0 ≠ e.vertexEmbedding 1 := fun heq ↦
          (by decide : (0 : Fin 2) ≠ 1) (e.vertexEmbedding.injective heq)
        simp only [P, π, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        refine ⟨fun ⟨_, he⟩ ↦ he, fun h ↦ ?_⟩
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hne, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hne.symm, Or.inr ⟨rfl, rfl⟩⟩
      have hne_p : (e.vertexEmbedding 0, e.vertexEmbedding 1) ≠
          (e.vertexEmbedding 1, e.vertexEmbedding 0) := fun heq ↦
        (by decide : (0 : Fin 2) ≠ 1) (e.vertexEmbedding.injective (Prod.ext_iff.mp heq).1)
      change 2 * (hilbertCoboundary K 0 f e) ^ 2 =
        ∑ p ∈ P.filter (fun p ↦ π p = (eFin e).1), (h p.1 - h p.2) ^ 2
      have he1 : (eFin e).1 = s(e.vertexEmbedding 0, e.vertexEmbedding 1) := rfl
      rw [he1, hfib, Finset.sum_pair hne_p, hilbertCoboundary_apply, Fin.sum_univ_two]
      have hf0 : e.face 0 = RealizationCell.vertex K (e.vertexEmbedding 1) := by
        rw [RealizationCell.eq_vertex (e.face 0)]; simp
      have hf1 : e.face 1 = RealizationCell.vertex K (e.vertexEmbedding 0) := by
        rw [RealizationCell.eq_vertex (e.face 1)]; simp
      rw [hf0, hf1]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul]
      change 2 * (h (e.vertexEmbedding 1) + -h (e.vertexEmbedding 0)) ^ 2 =
        (h (e.vertexEmbedding 0) - h (e.vertexEmbedding 1)) ^ 2 +
          (h (e.vertexEmbedding 1) - h (e.vertexEmbedding 0)) ^ 2
      ring
    rw [hsum_zero, zero_pow two_ne_zero, sub_zero, ← hnorm_f] at hpair_sum
    have hcob_eq : ‖hilbertCoboundary K 0 f‖ ^ 2 = ((n + 1 : ℕ) : ℝ) * ‖f‖ ^ 2 := by
      push_cast at hpair_sum ⊢
      linarith
    have hfn_pos : 0 < ‖f‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf0)
    rw [hcob_eq, mul_div_cancel_right₀ _ hfn_pos.ne']
  have h0_ne_1 : (0 : Fin (n + 1)) ≠ ⟨1, by omega⟩ := Fin.ext_iff.ne.mpr (by simp)
  let f₀ : K.HilbertChain 0 :=
    K.hilbertBasis 0 (RealizationCell.vertex K 0) -
      K.hilbertBasis 0 (RealizationCell.vertex K ⟨1, by omega⟩)
  have hf₀_orth : f₀ ∈ (Submodule.span ℝ {hilbertConstantZero K})ᗮ := by
    rw [mem_orthogonal_span_hilbertConstantZero_iff, inner_sub_right,
      K.inner_hilbertBasis_right, K.inner_hilbertBasis_right, hilbertConstantZero_apply,
      hilbertConstantZero_apply, sub_self]
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ by
    have hv_ne : RealizationCell.vertex K 0 ≠ RealizationCell.vertex K ⟨1, by omega⟩ := fun heq ↦
      h0_ne_1 (by simpa using congrArg (fun c : K.RealizationCell 0 ↦ c.vertexEmbedding 0) heq)
    have hval := congrArg (fun x : K.HilbertChain 0 ↦ x (RealizationCell.vertex K 0)) h0
    simp only [f₀, lp.coeFn_sub, Pi.sub_apply, K.hilbertBasis_apply_self,
      K.hilbertBasis_apply_of_ne 0 hv_ne, sub_zero, lp.coeFn_zero, Pi.zero_apply] at hval
    exact one_ne_zero hval
  have hset : ((fun f : K.HilbertChain 0 ↦ ‖hilbertCoboundary K 0 f‖ ^ 2 / ‖f‖ ^ 2) ''
      {f | f ∈ (Submodule.span ℝ {hilbertConstantZero K})ᗮ ∧ f ≠ 0}) = {((n + 1 : ℕ) : ℝ)} := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨f, ⟨hf_orth, hf_ne⟩, hr⟩ ↦ hr ▸ hray f hf_orth hf_ne,
      fun hr ↦ ⟨f₀, ⟨hf₀_orth, hf₀_ne⟩, (hray f₀ hf₀_orth hf₀_ne).trans hr.symm⟩⟩
  rw [reducedUpSpectralGapZero_def, hset, csInf_singleton]

end StandardSimplexSpectrum

/-! ### 3. Higher-dimensional cochain impossibilities and Proposition 2.10 -/

section CochainImpossibilityAndProp210

/-- **Section 1.2 / Proposition 2.10(1) upper-bound impossibility on $X_k$**: for every $m \ge 2$
and every $C > 0$, $p_1 > 0$, there exists $k \ge 1$ such that `familyX m k` is a simplicial
$m$-ball satisfying $\lambda^{m - 1}(X_k) > C (h^{m - 1}(X_k))^{p_1}$. -/
theorem not_exists_cheeger_upper_bound_familyX {m : ℕ} (hm : 2 ≤ m) {C p₁ : ℝ}
    (hC : 0 < C) (hp₁ : 0 < p₁) :
    ∃ k : ℕ, 1 ≤ k ∧
      let _ := (isSimplicialBall_familyX (m := m) (k := k) (by omega)).1.finite_face
      IsSimplicialBall (familyX m k) m ∧
        C * (coboundaryCheeger (familyX m k) (m - 1)) ^ p₁ <
          upSpectralGap (familyX m k) (m - 1) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < ((m - 1 : ℝ) ^ 2) / (2 * (m + 1 : ℝ)) := by
    have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    positivity
  have hdiv : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ)⁻¹) ^ p₁) Filter.atTop (nhds 0) := by
    have h_inv : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [Real.zero_rpow hp₁.ne'] using h_inv.rpow_const (Or.inr hp₁.le)
  have hpos_div : 0 < (((m - 1 : ℝ) ^ 2) / (2 * (m + 1 : ℝ))) / C := div_pos hpos hC
  obtain ⟨k, hlt_div, hk⟩ := ((hdiv.eventually (gt_mem_nhds hpos_div)).and
    (Filter.eventually_ge_atTop 1)).exists
  have hlt : C * ((k : ℝ)⁻¹) ^ p₁ < ((m - 1 : ℝ) ^ 2) / (2 * (m + 1 : ℝ)) := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp hlt_div
  have hcb : coboundaryCheeger (familyX m k) (m - 1) = (k : ℝ)⁻¹ := by
    rw [coboundaryCheeger_familyX hm hk, one_div]
  refine ⟨k, hk, isSimplicialBall_familyX (by omega), ?_⟩
  rw [hcb]
  exact hlt.trans_le (upSpectralGap_familyX_ge hm hk)

/-- **Section 1.2 cochain upper-bound impossibility** (`Comb_Boundary_Cheeger_Inequality.tex`,
lines 128–131): for any $m \ge 2$ and any $C > 0$, $p_1 > 0$, no inequality
$\lambda^{m - 1}(K) \le C (h^{m - 1}(K))^{p_1}$ holds across all finite simplicial $m$-balls (and
hence across all simplicial $m$-complexes). -/
theorem not_exists_cheeger_upper_bound {m : ℕ} (hm : 2 ≤ m) {C p₁ : ℝ}
    (hC : 0 < C) (hp₁ : 0 < p₁) :
    ¬ (∀ (ι : Type) [LinearOrder ι] (K : AbstractSimplicialComplex ι)
        [Finite (TauCeti.SetLike.Face K)],
        IsSimplicialBall K m →
          upSpectralGap K (m - 1) ≤ C * (coboundaryCheeger K (m - 1)) ^ p₁) := by
  intro hall
  obtain ⟨k, _, hball, hlt⟩ := not_exists_cheeger_upper_bound_familyX hm hC hp₁
  let _ := hball.1.finite_face
  exact not_le_of_gt hlt (hall (familyXVert m k) (familyX m k) hball)

/-- Every `familyY m k` with $m \ge 2$ and $k \ge 1$ has at least one $(m - 1)$-cell with
`cofaceCount` equal to $2$, matching $\max_{s \in S_{m - 1}} d_s = 2$ in Section 1.2. -/
theorem exists_cofaceCount_familyY_eq_two {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    ∃ s : (familyY m k).RealizationCell (m - 1), cofaceCount (familyY m k) s = 2 := by
  have hm1 : 1 ≤ m := by omega
  have hfin := familyYPre_finite (m := m) (k := k) hm1
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  cases r with
  | zero =>
    have _ := (isSimplicialMComplex_familyY (m := m) (k := 1) hm1).finite_face
    let σ₀ : Finset ℕ := insert (centralVertex m) ((Finset.range (m + 1)).erase 0)
    let σ₁ : Finset ℕ := insert (centralVertex m) ((Finset.range (m + 1)).erase 1)
    let ρ : Finset ℕ := insert (centralVertex m) (((Finset.range (m + 1)).erase 0).erase 1)
    have hσ₀ := (facet_familyY_one_iff σ₀).mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    have hσ₁ := (facet_familyY_one_iff σ₁).mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
    have hρσ₀ : ρ ⊆ σ₀ := Finset.insert_subset_insert _ (Finset.erase_subset 1 _)
    have hρσ₁ : ρ ⊆ σ₁ := Finset.insert_subset_insert _ (by
      rw [Finset.erase_right_comm]
      exact Finset.erase_subset 0 _)
    have hρ_ne : ρ.Nonempty := ⟨centralVertex m, Finset.mem_insert_self _ _⟩
    have hρP : ρ ∈ familyYPre m 1 := ((familyYPre m 1).isRelLowerSet_faces hσ₀.1).2 hρσ₀ hρ_ne
    have hcent_not : centralVertex m ∉ ((Finset.range (m + 1)).erase 0).erase 1 := fun hmem ↦ by
      have hlt := Finset.mem_range.mp (Finset.erase_subset 0 _ (Finset.erase_subset 1 _ hmem))
      rw [centralVertex_def] at hlt
      omega
    have h1_in_er0 : 1 ∈ (Finset.range (m + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have h0_in_rng : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    have hρc : ρ.card = m - 1 + 1 := by
      rw [Finset.card_insert_of_notMem hcent_not, Finset.card_erase_of_mem h1_in_er0,
        Finset.card_erase_of_mem h0_in_rng, Finset.card_range]
      omega
    let s : (familyY m 1).RealizationCell (m - 1) := liftYCell ρ hρP hρc
    let τ₀ : (familyY m 1).RealizationCell (m - 1 + 1) :=
      liftYCell σ₀ hσ₀.1 (by rw [hσ₀.2]; omega)
    let τ₁ : (familyY m 1).RealizationCell (m - 1 + 1) :=
      liftYCell σ₁ hσ₁.1 (by rw [hσ₁.2]; omega)
    have hs₀ : s.1.1 ⊆ τ₀.1.1 := by
      rw [← Finset.image_subset_image_iff Subtype.val_injective, liftYCell_image_val,
        liftYCell_image_val]
      exact hρσ₀
    have hs₁ : s.1.1 ⊆ τ₁.1.1 := by
      rw [← Finset.image_subset_image_iff Subtype.val_injective, liftYCell_image_val,
        liftYCell_image_val]
      exact hρσ₁
    have hτ_ne : τ₀ ≠ τ₁ := fun heq ↦ by
      have himg := congrArg (fun c : (familyY m 1).RealizationCell _ ↦ c.1.1.image Subtype.val) heq
      rw [liftYCell_image_val, liftYCell_image_val] at himg
      have h1_mem : 1 ∈ σ₀ := Finset.mem_insert_of_mem h1_in_er0
      rw [himg] at h1_mem
      rcases Finset.mem_insert.mp h1_mem with hc | he
      · rw [centralVertex_def] at hc; omega
      · exact (Finset.mem_erase.mp he).1 rfl
    have hge2 : 2 ≤ cofaceCount (familyY m 1) s := by
      have hsub : ({τ₀, τ₁} : Set ((familyY m 1).RealizationCell (m - 1 + 1))) ⊆
          {τ : (familyY m 1).RealizationCell (m - 1 + 1) | s.1.1 ⊆ τ.1.1} := by
        rintro τ (rfl | rfl) <;> [exact hs₀; exact hs₁]
      rw [cofaceCount_def]
      exact (Set.ncard_pair hτ_ne).symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))
    exact ⟨s, le_antisymm (cofaceCount_familyY_le_two hm1 s) hge2⟩
  | succ k' =>
    have hk' : 1 ≤ k' + 1 := Nat.succ_pos k'
    have _ := (isSimplicialMComplex_familyY (m := m) (k := k' + 1 + 1) hm1).finite_face
    have hfin' := familyYPre_finite (m := m) (k := k' + 1) hm1
    have hpure' := familyYPre_isPure (m := m) (k := k' + 1) hm1
    have hvalid := validFacetSubdivisionPairs_innerSubdivisionPairs hfin'
      (fun _ hτ ↦ hpure'.card_le hτ)
    have hpos_inner : 0 < (innerFacetsFinset m (familyYPre m (k' + 1))).card := by
      rw [innerFacetCount_familyY hm1 hk']
      positivity
    obtain ⟨σ, hσI⟩ := Finset.card_pos.mp hpos_inner
    obtain ⟨p, hp_list, rfl⟩ := (innerFacetsFinset_sub_pairs_fst σ).mp hσI
    obtain ⟨hpI, idx, hfresh_eq⟩ := mem_innerSubdivisionPairs_iff hp_list
    obtain ⟨hpP, hpc, _⟩ := (mem_innerFacetsFinset_iff hfin').mp hpI
    obtain ⟨v₁, hv₁, v₂, hv₂, hne₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < p.1.card)
    let σ₁ : Finset ℕ := insert p.2 (p.1.erase v₁)
    let σ₂ : Finset ℕ := insert p.2 (p.1.erase v₂)
    let ρ : Finset ℕ := insert p.2 ((p.1.erase v₁).erase v₂)
    have hσ₁ := (facets_iteratedStellarSubdivision hvalid σ₁).mpr
      (Or.inr ⟨p, hp_list, v₁, hv₁, rfl⟩)
    have hσ₂ := (facets_iteratedStellarSubdivision hvalid σ₂).mpr
      (Or.inr ⟨p, hp_list, v₂, hv₂, rfl⟩)
    have hσ₁P : σ₁ ∈ familyYPre m (k' + 1 + 1) := by
      rw [familyYPre_succ hk', subdivideInnerStep_def]
      exact hσ₁.1
    have hσ₂P : σ₂ ∈ familyYPre m (k' + 1 + 1) := by
      rw [familyYPre_succ hk', subdivideInnerStep_def]
      exact hσ₂.1
    have hρσ₁ : ρ ⊆ σ₁ := Finset.insert_subset_insert _ (Finset.erase_subset v₂ _)
    have hρσ₂ : ρ ⊆ σ₂ := Finset.insert_subset_insert _ (by
      rw [Finset.erase_right_comm]
      exact Finset.erase_subset v₁ _)
    have hρP : ρ ∈ familyYPre m (k' + 1 + 1) :=
      ((familyYPre m (k' + 1 + 1)).isRelLowerSet_faces hσ₁P).2 hρσ₁
        ⟨p.2, Finset.mem_insert_self _ _⟩
    have hp2_not : p.2 ∉ p.1 := hfresh_eq ▸ freshVertex_notMem_of_mem hfin' idx hpP
    have hp2_not_er : p.2 ∉ (p.1.erase v₁).erase v₂ := fun hmem ↦
      hp2_not (Finset.erase_subset v₁ _ (Finset.erase_subset v₂ _ hmem))
    have hv₂_er : v₂ ∈ p.1.erase v₁ := Finset.mem_erase.mpr ⟨hne₁₂.symm, hv₂⟩
    have hρc : ρ.card = m - 1 + 1 := by
      rw [Finset.card_insert_of_notMem hp2_not_er, Finset.card_erase_of_mem hv₂_er,
        Finset.card_erase_of_mem hv₁, hpc]
      omega
    let s : (familyY m (k' + 1 + 1)).RealizationCell (m - 1) := liftYCell ρ hρP hρc
    let τ₁ : (familyY m (k' + 1 + 1)).RealizationCell (m - 1 + 1) :=
      liftYCell σ₁ hσ₁P (by rw [hσ₁.2]; omega)
    let τ₂ : (familyY m (k' + 1 + 1)).RealizationCell (m - 1 + 1) :=
      liftYCell σ₂ hσ₂P (by rw [hσ₂.2]; omega)
    have hs₁ : s.1.1 ⊆ τ₁.1.1 := by
      rw [← Finset.image_subset_image_iff Subtype.val_injective, liftYCell_image_val,
        liftYCell_image_val]
      exact hρσ₁
    have hs₂ : s.1.1 ⊆ τ₂.1.1 := by
      rw [← Finset.image_subset_image_iff Subtype.val_injective, liftYCell_image_val,
        liftYCell_image_val]
      exact hρσ₂
    have hτ_ne : τ₁ ≠ τ₂ := fun heq ↦ by
      have himg := congrArg (fun c : (familyY m (k' + 1 + 1)).RealizationCell _ ↦
        c.1.1.image Subtype.val) heq
      rw [liftYCell_image_val, liftYCell_image_val] at himg
      have hv₂_in : v₂ ∈ σ₁ := Finset.mem_insert_of_mem hv₂_er
      rw [himg] at hv₂_in
      rcases Finset.mem_insert.mp hv₂_in with hvp | hve
      · exact hp2_not (hvp ▸ hv₂)
      · exact (Finset.mem_erase.mp hve).1 rfl
    have hge2 : 2 ≤ cofaceCount (familyY m (k' + 1 + 1)) s := by
      have hsub : ({τ₁, τ₂} : Set ((familyY m (k' + 1 + 1)).RealizationCell (m - 1 + 1))) ⊆
          {τ : (familyY m (k' + 1 + 1)).RealizationCell (m - 1 + 1) | s.1.1 ⊆ τ.1.1} := by
        rintro τ (rfl | rfl) <;> [exact hs₁; exact hs₂]
      rw [cofaceCount_def]
      exact (Set.ncard_pair hτ_ne).symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))
    exact ⟨s, le_antisymm (cofaceCount_familyY_le_two hm1 s) hge2⟩

/-- Exact maximum codimension-one coface degree $\max_{s \in S_{m - 1}(Y_k)} d_s = 2$ for all
$m \ge 2$ and $k \ge 1$. -/
theorem sup_cofaceCount_familyY_eq_two {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    [Fintype ((familyY m k).RealizationCell (m - 1))] :
    Finset.univ.sup (fun s : (familyY m k).RealizationCell (m - 1) ↦ cofaceCount (familyY m k) s) =
      2 := by
  obtain ⟨s₀, hs₀⟩ := exists_cofaceCount_familyY_eq_two hm hk
  refine le_antisymm ?_ ?_
  · exact Finset.sup_le fun s _ ↦ cofaceCount_familyY_le_two (by omega) s
  · rw [← hs₀]
    exact Finset.le_sup (f := fun s ↦ cofaceCount (familyY m k) s) (Finset.mem_univ s₀)

/-- **Section 1.2 cochain lower-bound impossibility** (`Comb_Boundary_Cheeger_Inequality.tex`,
lines 128–131): for any $m \ge 2$ and any $C > 0$, $p_2 > 0$, no inequality
$C (h^{m - 1}(K))^{p_2} / \max_{s \in S_{m - 1}} d_s \le \lambda^{m - 1}(K)$ holds across all
non-branching finite simplicial $m$-balls (and hence across all simplicial $m$-complexes). -/
theorem not_exists_cheeger_lower_bound {m : ℕ} (hm : 2 ≤ m) {C p₂ : ℝ}
    (hC : 0 < C) (hp₂ : 0 < p₂) :
    ¬ (∀ (ι : Type) [LinearOrder ι] (K : AbstractSimplicialComplex ι)
        [Finite (TauCeti.SetLike.Face K)],
        let _ := Fintype.ofFinite (K.RealizationCell (m - 1))
        IsSimplicialBall K m → IsNonBranching K m →
          C * (coboundaryCheeger K (m - 1)) ^ p₂ /
            ((Finset.univ.sup fun s : K.RealizationCell (m - 1) ↦ cofaceCount K s : ℕ) : ℝ) ≤
            upSpectralGap K (m - 1)) := by
  intro hall
  obtain ⟨k, hk, hball, -, hlt⟩ := not_exists_cheeger_lower_bound_familyY hm hC hp₂
  let _ := hball.1.finite_face
  have hspec := hall (familyYVert m k) (familyY m k) hball (isNonBranching_familyY (by omega))
  have hsup : ∀ inst : Fintype ((familyY m k).RealizationCell (m - 1)),
      (@Finset.univ _ inst).sup (fun s ↦ cofaceCount (familyY m k) s) = 2 := fun inst ↦
    sup_cofaceCount_familyY_eq_two hm hk
  rw [hsup _] at hspec
  norm_num at hspec
  exact not_le_of_gt hlt hspec

/-- **Proposition 2.10** (label: `cochain`, `Comb_Boundary_Cheeger_Inequality.tex`, lines 425–431):
for every $m \ge 2$, there exist families $X_k$ and $Y_k$ of simplicial $m$-balls (`familyX m k` and
`familyY m k`) such that:
1. for $X_k$, $\lambda^{m - 1}(X_k) \ge (m - 1)^2 / (2(m + 1))$ for all $k \ge 1$ while
   $h^{m - 1}(X_k) \to 0$ as $k \to \infty$; and
2. for $Y_k$, $\lambda^{m - 1}(Y_k) \le 1 / m^{k - 1}$ for $k > 1$ while $h^{m - 1}(Y_k) \ge 1 / k$
   for all $k \ge 1$. -/
theorem proposition_cochain {m : ℕ} (hm : 2 ≤ m) :
    ∃ (X_vert Y_vert : ℕ → Type)
      (hX_lin : ∀ k, LinearOrder (X_vert k)) (hY_lin : ∀ k, LinearOrder (Y_vert k))
      (X : ∀ k, AbstractSimplicialComplex (X_vert k))
      (Y : ∀ k, AbstractSimplicialComplex (Y_vert k))
      (hX_fin : ∀ k, Finite (TauCeti.SetLike.Face (X k)))
      (hY_fin : ∀ k, Finite (TauCeti.SetLike.Face (Y k))),
      (∀ k, 1 ≤ k →
        let _ := hX_lin k
        let _ := hX_fin k
        IsSimplicialBall (X k) m ∧
          ((m - 1 : ℝ) ^ 2) / (2 * (m + 1 : ℝ)) ≤ upSpectralGap (X k) (m - 1)) ∧
      Filter.Tendsto (fun k : ℕ ↦
        let _ := hX_lin (k + 1)
        let _ := hX_fin (k + 1)
        coboundaryCheeger (X (k + 1)) (m - 1)) Filter.atTop (nhds 0) ∧
      (∀ k, 1 ≤ k →
        let _ := hY_lin k
        let _ := hY_fin k
        IsSimplicialBall (Y k) m ∧
          (1 : ℝ) / (k : ℝ) ≤ coboundaryCheeger (Y k) (m - 1)) ∧
      (∀ k, 1 < k →
        let _ := hY_lin k
        let _ := hY_fin k
        upSpectralGap (Y k) (m - 1) ≤ (1 : ℝ) / ((m : ℝ) ^ (k - 1))) := by
  refine ⟨familyXVert m, familyYVert m, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    familyX m, familyY m,
    fun k ↦ (isSimplicialBall_familyX (m := m) (k := k) (by omega)).1.finite_face,
    fun k ↦ (isSimplicialBall_familyY (m := m) (k := k) (by omega)).1.finite_face,
    fun k hk ↦ ⟨isSimplicialBall_familyX (by omega), upSpectralGap_familyX_ge hm hk⟩,
    tendsto_coboundaryCheeger_familyX hm,
    fun k hk ↦ ⟨isSimplicialBall_familyY (by omega), coboundaryCheeger_familyY_ge hm hk⟩,
    fun k hk ↦ upSpectralGap_familyY_le hm (by omega)⟩

end CochainImpossibilityAndProp210

end Papers.arxiv_1209_5091
