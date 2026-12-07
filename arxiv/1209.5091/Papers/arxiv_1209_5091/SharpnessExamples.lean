module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Steenbergen, Caroline Klivans, Sayan
   Mukherjee, "A Cheeger-Type Inequality on Simplicial Complexes", arXiv:1209.5091,
   https://arxiv.org/abs/1209.5091. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1209_5091.NonOrientableExample
import Mathlib.Algebra.Field.ZMod

/-!
# Barbell / Double-Star Sharpness Family ($G_k$) and Graph Buser Inequality

Section 1.1 / 2.6 graph Buser inequality $\widetilde{\lambda}^0(K) \le 2 \widetilde{h}^0(K)$ and
Example 2.9 (lines 345–353) from `arXiv:1209.5091` (*A Cheeger-type inequality
on simplicial complexes* by John Steenbergen, Caroline Klivans, and Sayan Mukherjee), using
Example 2.8 and the line-433 cohomology torsion remark from
`NonOrientableExample`.

## Main declarations

- **General graph Buser inequality** (`Papers.arxiv_1209_5091`):
  `reducedUpSpectralGapZero_le_two_mul_reducedCoboundaryCheeger`.
- **Barbell / double-star tree family $G_k$** (`Papers.arxiv_1209_5091`):
  `barbellAdj`, `barbellTree`, `mem_barbellTree_iff`, `isSimplicialMComplex_barbellTree`,
  `cofaceCount_barbellTree_zero`, `cofaceCount_barbellTree_one`,
  `not_isNonBranching_barbellTree`, `subsingleton_simplicialHomology_barbellTree_one`,
  `simplicialDiam_barbellTree`, `boundaryCheeger_barbellTree_one`,
  `reducedCoboundaryCheeger_barbellTree_zero`, `reducedUpSpectralGapZero_barbellTree_pos`,
  `downSpectralGap_barbellTree_one_pos`, `downSpectralGap_barbellTree_one_eq_reducedUp`,
  `downSpectralGap_barbellTree_one_le`, `tendsto_downSpectralGap_barbellTree_one`,
  `downSpectralGap_lt_cheeger_bound_barbellTree`.

## Source correspondence

- `Comb_Boundary_Cheeger_Inequality.tex` (`arXiv:1209.5091`):
  - Section 1.1 (lines 112–116): graph Buser inequality
    $\widetilde{\lambda}^0 \le 2 \widetilde{h}^0$.
  - Section 2.6, Example 2.8 (lines 335–343) and line 433 remark (imported
    from `Papers.arxiv_1209_5091.NonOrientableExample`).
  - Section 2.6, Example 2.9 (lines 345–353): double-star/barbell graph family
    $G_k$, $\widetilde{h}^0(G_k) = 1/(k + 1)$, $h_1(G_k) = 2/3$ via Lemma 2.3,
    $\lambda_1(G_k) = \widetilde{\lambda}^0(G_k) \le 2/(k + 1) \to 0$, and irreducibility of
    the non-branching hypothesis in Theorem 2.7(2).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace

universe u

namespace Papers.arxiv_1209_5091

open AbstractSimplicialComplex

/-! ### 1. General graph Buser inequality $\widetilde{\lambda}^0(K) \le 2 \widetilde{h}^0(K)$ -/

section GraphBuser

private theorem lp_two_norm_sq_eq_sum {α : Type u} [Fintype α] (x : lp (fun _ : α ↦ ℝ) 2) :
    ‖x‖ ^ 2 = ∑ c : α, (x c) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, tsum_fintype]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [RCLike.inner_apply, conj_trivial, sq]

private theorem realizationCell1_val_eq {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (e : K.RealizationCell 1) :
    e.1.1 = {e.vertexEmbedding 0, e.vertexEmbedding 1} := by
  rw [← e.image_vertexEmbedding]; ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩) (fun h1 ↦ ⟨1, h1.symm⟩)⟩
  fin_cases i <;> [exact Or.inl hi.symm; exact Or.inr hi.symm]

/-- Classical graph Buser inequality (Section 1.1 line 115, Section 2.6 line 346): for every
finite simplicial complex $K$ on a nontrivial finite vertex set $\iota$,
$\widetilde{\lambda}^0(K) \le 2 \widetilde{h}^0(K)$. -/
theorem reducedUpSpectralGapZero_le_two_mul_reducedCoboundaryCheeger {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] [Finite ι]
    [Nontrivial ι] :
    reducedUpSpectralGapZero K ≤ 2 * reducedCoboundaryCheeger K 0 := by
  classical
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite (K.RealizationCell 0)
  let _ := Fintype.ofFinite (K.RealizationCell 1); rw [reducedCoboundaryCheeger_zero_eq_graphCut]
  let q : Finset ι → ℝ := fun S ↦ ({e : K.RealizationCell 1 | (e.1.1 ∩ S).card = 1}.ncard : ℝ) /
    (min S.card (Fintype.card ι - S.card) : ℝ)
  let A : Set (Finset ι) := {S : Finset ι | S.Nonempty ∧ S ≠ Finset.univ}
  obtain ⟨v₀, v₁, hne₀₁⟩ := ‹Nontrivial ι›
  have hAne : (q '' A).Nonempty := ⟨q {v₀}, {v₀}, ⟨Finset.singleton_nonempty v₀, fun h ↦
    hne₀₁ (Finset.mem_singleton.mp (h ▸ Finset.mem_univ v₁)).symm⟩, rfl⟩
  obtain ⟨S, hSA, hS_eq⟩ := Set.Nonempty.csInf_mem hAne ((Set.toFinite A).image q)
  change reducedUpSpectralGapZero K ≤ 2 * sInf (q '' A); rw [← hS_eq]
  have hle_univ : S.card ≤ Fintype.card ι :=
    (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSA.2)).le
  let a : ℝ := S.card; let b : ℝ := (Fintype.card ι - S.card : ℕ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr hSA.1.card_pos
  have hb_pos : 0 < b := Nat.cast_pos.mpr
    (Nat.sub_pos_of_lt (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSA.2)))
  let f : K.HilbertChain 0 := (hilbertToCochainEquiv K 0).symm
    fun v ↦ if v.vertexEmbedding 0 ∈ S then b else -a
  let hve : ι ≃ K.RealizationCell 0 :=
    { toFun := RealizationCell.vertex K, invFun := fun c ↦ c.vertexEmbedding 0,
      left_inv := fun v ↦ RealizationCell.vertexEmbedding_vertex v 0,
      right_inv := fun c ↦ (RealizationCell.eq_vertex c).symm }
  have hf_val : ∀ c : K.RealizationCell 0, f c = if c.vertexEmbedding 0 ∈ S then b else -a :=
    fun c ↦ hilbertToCochainEquiv_symm_apply K 0 _ c
  have horth : f ∈ (Submodule.span ℝ {hilbertConstantZero K})ᗮ := by
    rw [mem_orthogonal_span_hilbertConstantZero_iff, inner_hilbertConstantZero_left,
      Fintype.sum_equiv hve.symm _ (fun v ↦ if v ∈ S then b else -a) (fun c ↦ hf_val c)]
    simp only [Finset.sum_ite, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.filter_notMem_eq_sdiff, ← Finset.compl_eq_univ_sdiff, Finset.card_compl,
      nsmul_eq_mul, a, b]; ring
  have hf_ne0 : f ≠ 0 := fun h0 ↦ by
    obtain ⟨v, hv⟩ := hSA.1
    have hval := congrArg (fun g : K.HilbertChain 0 ↦ g (RealizationCell.vertex K v)) h0
    rw [hf_val, RealizationCell.vertexEmbedding_vertex, ite_eq_left hv] at hval
    exact hb_pos.ne' hval
  have hnorm_sq : ‖f‖ ^ 2 = a * b * (a + b) := by
    rw [lp_two_norm_sq_eq_sum, Fintype.sum_equiv hve.symm _ (fun v ↦ if v ∈ S then b ^ 2 else a ^ 2)
      fun c ↦ by
        change (f c) ^ 2 = if c.vertexEmbedding 0 ∈ S then b ^ 2 else a ^ 2
        rw [hf_val c]; split_ifs <;> ring]
    simp only [Finset.sum_ite, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.filter_notMem_eq_sdiff, ← Finset.compl_eq_univ_sdiff, Finset.card_compl, nsmul_eq_mul]
    dsimp only [a, b]; ring
  have hcob_sq : ‖hilbertCoboundary K 0 f‖ ^ 2 =
      ({e : K.RealizationCell 1 | (e.1.1 ∩ S).card = 1}.ncard : ℝ) * (a + b) ^ 2 := by
    rw [lp_two_norm_sq_eq_sum]
    have hterm : ∀ e : K.RealizationCell 1, (hilbertCoboundary K 0 f e) ^ 2 =
        if (e.1.1 ∩ S).card = 1 then (a + b) ^ 2 else 0 := fun e ↦ by
      rw [hilbertCoboundary_apply, Fin.sum_univ_two, hf_val, hf_val]
      have hf0 : (e.face 0).vertexEmbedding 0 = e.vertexEmbedding 1 := by simp
      have hf1 : (e.face 1).vertexEmbedding 0 = e.vertexEmbedding 0 := by simp
      have huv : e.vertexEmbedding 0 ≠ e.vertexEmbedding 1 := fun h ↦
        (by decide : (0 : Fin 2) ≠ 1) (e.vertexEmbedding.injective h)
      rw [hf0, hf1, realizationCell1_val_eq e]
      by_cases h0 : e.vertexEmbedding 0 ∈ S <;> by_cases h1 : e.vertexEmbedding 1 ∈ S <;>
        simp [h0, h1, Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem,
          Finset.singleton_inter_of_notMem, huv] <;> ring
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [show (Finset.univ.filter fun e : K.RealizationCell 1 ↦ (e.1.1 ∩ S).card = 1).card =
        {e : K.RealizationCell 1 | (e.1.1 ∩ S).card = 1}.ncard by
      rw [← Set.ncard_coe_finset]; congr 1; ext e; simp]
  refine (reducedUpSpectralGapZero_le_rayleigh horth hf_ne0).trans ?_
  rw [hcob_sq, hnorm_sq]; dsimp only [q]
  have hmin_le : (a + b) / (a * b) ≤ 2 / min a b := by
    have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
    have hmp : 0 ≤ min a b := (lt_min ha_pos hb_pos).le
    rw [div_le_div_iff₀ (mul_pos ha_pos hb_pos) (lt_min ha_pos hb_pos), ← min_mul_max a b]
    nlinarith
  rw [← Nat.cast_sub hle_univ,
    show min (S.card : ℝ) ((Fintype.card ι - S.card : ℕ) : ℝ) = min a b from rfl]
  have hab_ne : a + b ≠ 0 := (add_pos ha_pos hb_pos).ne'
  calc ({e : K.RealizationCell 1 | (e.1.1 ∩ S).card = 1}.ncard : ℝ) * (a + b) ^ 2 /
        (a * b * (a + b))
      = ({e : K.RealizationCell 1 | (e.1.1 ∩ S).card = 1}.ncard : ℝ) * ((a + b) / (a * b)) := by
          field_simp [hab_ne]
    _ ≤ ({e : K.RealizationCell 1 | (e.1.1 ∩ S).card = 1}.ncard : ℝ) * (2 / min a b) :=
          mul_le_mul_of_nonneg_left hmin_le (Nat.cast_nonneg _)
    _ = 2 * (({e : K.RealizationCell 1 | (e.1.1 ∩ S).card = 1}.ncard : ℝ) / min a b) := by ring

end GraphBuser

/-! ### 2. Example 2.9: Barbell / Double-Star Tree Family $G_k$ -/

section BarbellExample

/-- Two vertices `u, v` of `Fin (2 * k + 2)` span an edge in `barbellTree k` iff `{u, v}` is the
central bridge `{0, 1}`, a leaf-to-`0` spoke `{0, j}` (`2 ≤ j ≤ k + 1`), or a leaf-to-`1` spoke
`{1, j}` (`k + 2 ≤ j ≤ 2 * k + 1`). -/
def barbellAdj (k : ℕ) (u v : Fin (2 * k + 2)) : Prop :=
  (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0) ∨
    (u.1 = 0 ∧ 2 ≤ v.1 ∧ v.1 ≤ k + 1) ∨ (v.1 = 0 ∧ 2 ≤ u.1 ∧ u.1 ≤ k + 1) ∨
    (u.1 = 1 ∧ k + 2 ≤ v.1) ∨ (v.1 = 1 ∧ k + 2 ≤ u.1)

/-- Explicit face set of the barbell / double-star $1$-complex $G_k$ on `Fin (2 * k + 2)`: all
singletons $\{v\}$ and all $2$-element edge sets $\{u, v\}$ with `barbellAdj k u v`. -/
def barbellTree (k : ℕ) : AbstractSimplicialComplex (Fin (2 * k + 2)) where
  faces := {σ : Finset (Fin (2 * k + 2)) |
    σ.Nonempty ∧ (σ.card = 1 ∨ (σ.card = 2 ∧ ∃ u v, u ≠ v ∧ barbellAdj k u v ∧ σ = {u, v}))}
  isRelLowerSet_faces := by
    intro σ ⟨hσ_ne, hσ⟩; refine ⟨hσ_ne, fun τ hτσ hτ_ne ↦ ⟨hτ_ne, ?_⟩⟩
    have hle := Finset.card_le_card hτσ; have hpos := hτ_ne.card_pos
    rcases hσ with h1 | ⟨h2, u, v, huv, hadj, rfl⟩
    · exact Or.inl (by omega)
    · exact if hcard : τ.card = 1 then Or.inl hcard
        else Or.inr ⟨by omega, u, v, huv, hadj, Finset.eq_of_subset_of_card_le hτσ (by omega)⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, Or.inl (Finset.card_singleton v)⟩

/-- Definitional characterization of membership in `barbellTree k`. -/
@[simp, grind =]
theorem mem_barbellTree_iff {k : ℕ} {σ : Finset (Fin (2 * k + 2))} :
    σ ∈ barbellTree k ↔
      σ.Nonempty ∧
        (σ.card = 1 ∨ (σ.card = 2 ∧ ∃ u v, u ≠ v ∧ barbellAdj k u v ∧ σ = {u, v})) :=
  Iff.rfl

private def finZero (k : ℕ) : Fin (2 * k + 2) := ⟨0, by omega⟩
private def finOne (k : ℕ) : Fin (2 * k + 2) := ⟨1, by omega⟩
private def isSide0 (k : ℕ) (v : Fin (2 * k + 2)) : Prop := v.1 = 0 ∨ (2 ≤ v.1 ∧ v.1 ≤ k + 1)
private def barbellParent (k : ℕ) (v : Fin (2 * k + 2)) : Fin (2 * k + 2) :=
  if 2 ≤ v.1 ∧ v.1 ≤ k + 1 then finZero k else if k + 2 ≤ v.1 then finOne k else finZero k

private instance (k : ℕ) : DecidablePred (isSide0 k) :=
  fun v ↦ inferInstanceAs (Decidable (v.1 = 0 ∨ (2 ≤ v.1 ∧ v.1 ≤ k + 1)))

private theorem finZero_val (k : ℕ) : (finZero k).1 = 0 := rfl
private theorem finOne_val (k : ℕ) : (finOne k).1 = 1 := rfl
private theorem finZero_ne_finOne (k : ℕ) : finZero k ≠ finOne k :=
  Fin.ne_of_val_ne (by rw [finZero_val, finOne_val]; exact Nat.zero_ne_one)
private theorem barbellAdj_ne {k : ℕ} {u v : Fin (2 * k + 2)} (h : barbellAdj k u v) : u ≠ v := by
  rintro rfl; unfold barbellAdj at h; omega
private theorem barbellAdj_symm {k : ℕ} {u v : Fin (2 * k + 2)} (h : barbellAdj k u v) :
    barbellAdj k v u := by unfold barbellAdj at h ⊢; tauto
private theorem barbellParent_val_le {k : ℕ} (v : Fin (2 * k + 2)) : (barbellParent k v).1 ≤ 1 := by
  unfold barbellParent finZero finOne; split_ifs <;> simp
private theorem barbellParent_lt {k : ℕ} {v : Fin (2 * k + 2)} (hv : v.1 ≠ 0) :
    (barbellParent k v).1 < v.1 := by
  unfold barbellParent
  split_ifs <;> [rw [finZero_val]; rw [finOne_val]; rw [finZero_val]] <;> omega

private theorem barbellAdj_iff_parent {k : ℕ} {u v : Fin (2 * k + 2)} :
    barbellAdj k u v ↔
      (v.1 ≠ 0 ∧ u = barbellParent k v) ∨ (u.1 ≠ 0 ∧ v = barbellParent k u) := by
  unfold barbellAdj barbellParent finZero finOne; constructor
  · rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;>
      [left; right; left; right; left; right] <;> exact ⟨by omega, Fin.ext (by split_ifs <;> omega)⟩
  · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> split_ifs with hL hR
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hL⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hR⟩))))
    · exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hL⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hR⟩))))
    · exact Or.inr (Or.inl ⟨by omega, rfl⟩)

private theorem barbellParent_adj {k : ℕ} {v : Fin (2 * k + 2)} (hv0 : v.1 ≠ 0) :
    barbellAdj k (barbellParent k v) v := barbellAdj_iff_parent.mpr (Or.inl ⟨hv0, rfl⟩)
private theorem barbellParent_eq_finZero_iff {k : ℕ} {v : Fin (2 * k + 2)} :
    barbellParent k v = finZero k ↔ v.1 ≤ k + 1 := by
  unfold barbellParent finZero finOne; rw [Fin.ext_iff]; split_ifs <;> simp <;> omega
private theorem barbellParent_eq_finOne_iff {k : ℕ} {v : Fin (2 * k + 2)} :
    barbellParent k v = finOne k ↔ k + 2 ≤ v.1 := by
  unfold barbellParent finZero finOne; rw [Fin.ext_iff]; split_ifs <;> simp <;> omega
private theorem barbellParent_isSide0 {k : ℕ} {v : Fin (2 * k + 2)} (hv : 2 ≤ v.1) :
    isSide0 k (barbellParent k v) ↔ isSide0 k v := by
  unfold barbellParent isSide0 finZero finOne; split_ifs with hL hR
  · exact ⟨fun _ ↦ Or.inr hL, fun _ ↦ Or.inl rfl⟩
  · simp only [Nat.reduceLeDiff, false_and, or_self, false_iff]; rintro (h0 | ⟨_, hvk⟩) <;> omega
  · omega

private def barbellEdgeCell {k : ℕ} {u v : Fin (2 * k + 2)} (hadj : barbellAdj k u v) :
    (barbellTree k).RealizationCell 1 :=
  ⟨⟨{u, v}, mem_barbellTree_iff.mpr ⟨Finset.insert_nonempty _ _,
    Or.inr ⟨Finset.card_pair (barbellAdj_ne hadj), u, v, barbellAdj_ne hadj, hadj, rfl⟩⟩⟩,
    Finset.card_pair (barbellAdj_ne hadj)⟩

private theorem eq_barbellEdge_of_cell {k : ℕ} (e : (barbellTree k).RealizationCell 1) :
    ∃ a b : Fin (2 * k + 2), ∃ hadj : barbellAdj k a b, e = barbellEdgeCell hadj := by
  rcases (mem_barbellTree_iff.mp e.1.2).2 with h1 | ⟨-, a, b, -, hadj, heq⟩
  · have := e.2; omega
  · exact ⟨a, b, hadj, RealizationCell.ext heq⟩

private theorem barbellEdgeCell_vertices {k : ℕ} {a b : Fin (2 * k + 2)}
    (hab : barbellAdj k a b) :
    ((barbellEdgeCell hab).vertexEmbedding 0 = a ∧
      (barbellEdgeCell hab).vertexEmbedding 1 = b) ∨
    ((barbellEdgeCell hab).vertexEmbedding 0 = b ∧
      (barbellEdgeCell hab).vertexEmbedding 1 = a) := by
  let e := barbellEdgeCell hab
  have hset : ({e.vertexEmbedding 0, e.vertexEmbedding 1} : Finset (Fin (2 * k + 2))) = {a, b} :=
    (realizationCell1_val_eq e).symm
  have huv : e.vertexEmbedding 0 ≠ e.vertexEmbedding 1 := fun h ↦
    (by decide : (0 : Fin 2) ≠ 1) (e.vertexEmbedding.injective h)
  rcases Finset.mem_insert.mp (show e.vertexEmbedding 0 ∈ ({a, b} : Finset _) by
      rw [← hset]; simp) with h0a | h0b <;>
    rcases Finset.mem_insert.mp (show e.vertexEmbedding 1 ∈ ({a, b} : Finset _) by
      rw [← hset]; simp) with h1a | h1b
  · exact (huv (h0a.trans h1a.symm)).elim
  · exact Or.inl ⟨h0a, Finset.mem_singleton.mp h1b⟩
  · exact Or.inr ⟨Finset.mem_singleton.mp h0b, h1a⟩
  · exact (huv ((Finset.mem_singleton.mp h0b).trans (Finset.mem_singleton.mp h1b).symm)).elim

/-- Every barbell graph `barbellTree k` is a simplicial $1$-complex. -/
theorem isSimplicialMComplex_barbellTree (k : ℕ) : IsSimplicialMComplex (barbellTree k) 1 := by
  refine ⟨Set.toFinite _,
    ⟨barbellEdgeCell (barbellParent_adj (show (finOne k).1 ≠ 0 by rw [finOne_val]; decide))⟩,
    ⟨fun c ↦ ?_⟩⟩
  rcases (mem_barbellTree_iff.mp c.1.2).2 with h1 | ⟨h2, -⟩ <;> have hc := c.2 <;> omega

private theorem cofaceCount_barbellTree_center {k : ℕ} (c₀ : Fin (2 * k + 2))
    (v : Fin (k + 1) → Fin (2 * k + 2)) (hv_inj : Function.Injective v)
    (hc₀_ne : ∀ i, v i ≠ c₀) (hadj : ∀ i, barbellAdj k c₀ (v i))
    (hmem : ∀ {a b : Fin (2 * k + 2)},
      barbellAdj k a b → (a = c₀ → b ∈ Set.range v) ∧ (b = c₀ → a ∈ Set.range v)) :
    cofaceCount (barbellTree k) (RealizationCell.vertex (barbellTree k) c₀) = k + 1 := by
  let g : Fin (k + 1) → (barbellTree k).RealizationCell 1 := fun i ↦ barbellEdgeCell (hadj i)
  have hinj : Function.Injective g := fun i j heq ↦ by
    have hval := congrArg (fun c : (barbellTree k).RealizationCell 1 ↦ c.1.1) heq
    change ({c₀, v i} : Finset _) = {c₀, v j} at hval
    rcases Finset.mem_insert.mp (show v i ∈ ({c₀, v j} : Finset _) by rw [← hval]; simp) with
      hi | hij
    · exact (hc₀_ne i hi).elim
    · exact hv_inj (Finset.mem_singleton.mp hij)
  have himg : Set.range g = {τ : (barbellTree k).RealizationCell 1 |
      (RealizationCell.vertex (barbellTree k) c₀).1.1 ⊆ τ.1.1} := by
    ext τ; simp only [Set.mem_range, Set.mem_ofPred_eq, RealizationCell.vertex_val,
      Finset.singleton_subset_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.mem_insert_self _ _, fun hc₀_mem ↦ ?_⟩
    obtain ⟨a, b, hab, rfl⟩ := eq_barbellEdge_of_cell τ
    rcases Finset.mem_insert.mp (show c₀ ∈ ({a, b} : Finset _) from hc₀_mem) with rfl | hcb
    · obtain ⟨i, hi⟩ := (hmem hab).1 rfl
      exact ⟨i, RealizationCell.ext (by change ({c₀, v i} : Finset _) = {c₀, b}; rw [hi])⟩
    · obtain ⟨rfl⟩ := Finset.mem_singleton.mp hcb; obtain ⟨i, hi⟩ := (hmem hab).2 rfl
      exact ⟨i, RealizationCell.ext
        (by change ({c₀, v i} : Finset _) = {a, c₀}; rw [hi, Finset.pair_comm])⟩
  change {τ : (barbellTree k).RealizationCell 1 |
    (RealizationCell.vertex (barbellTree k) c₀).1.1 ⊆ τ.1.1}.ncard = k + 1
  rw [← himg, Set.ncard_range_of_injective hinj, Nat.card_fin]

/-- **Example 2.9** (Vertex degree of center `0`): `cofaceCount (barbellTree k) {0} = k + 1`. -/
theorem cofaceCount_barbellTree_zero (k : ℕ) :
    cofaceCount (barbellTree k) (RealizationCell.vertex (barbellTree k) ⟨0, by omega⟩) = k + 1 := by
  let v : Fin (k + 1) → Fin (2 * k + 2) := fun i ↦ ⟨i.1 + 1, by omega⟩
  refine cofaceCount_barbellTree_center (finZero k) v
    (fun i j h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [v] at this; omega))
    (fun i h ↦ by have := congrArg Fin.val h; dsimp [v, finZero] at this; omega)
    (fun i ↦ by dsimp [barbellAdj, finZero, v]; omega) (fun {a b} hab ↦ ?_)
  dsimp [barbellAdj, finZero] at hab
  exact ⟨fun ha ↦ ⟨⟨b.1 - 1, by
      have := congrArg Fin.val ha; change a.1 = 0 at this; omega⟩, Fin.ext (by
      have := congrArg Fin.val ha; change a.1 = 0 at this; dsimp [v]; omega)⟩,
    fun hb ↦ ⟨⟨a.1 - 1, by
      have := congrArg Fin.val hb; change b.1 = 0 at this; omega⟩, Fin.ext (by
      have := congrArg Fin.val hb; change b.1 = 0 at this; dsimp [v]; omega)⟩⟩

/-- **Example 2.9** (Vertex degree of center `1`): `cofaceCount (barbellTree k) {1} = k + 1`. -/
theorem cofaceCount_barbellTree_one (k : ℕ) :
    cofaceCount (barbellTree k) (RealizationCell.vertex (barbellTree k) ⟨1, by omega⟩) = k + 1 := by
  let v : Fin (k + 1) → Fin (2 * k + 2) :=
    fun i ↦ ⟨if i.1 = 0 then 0 else k + 1 + i.1, by split_ifs <;> omega⟩
  refine cofaceCount_barbellTree_center (finOne k) v (fun i j h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp [v] at this; split_ifs at this <;> omega))
    (fun i h ↦ by
      have := congrArg Fin.val h; dsimp [v] at this; rw [finOne_val] at this; split_ifs at this
      omega)
    (fun i ↦ by dsimp [barbellAdj, v]; rw [finOne_val]; split_ifs <;> omega) (fun {a b} hab ↦ ?_)
  dsimp [barbellAdj] at hab
  exact ⟨fun ha ↦ ⟨⟨if b.1 = 0 then 0 else b.1 - (k + 1), by
      have := congrArg Fin.val ha; rw [finOne_val] at this; split_ifs <;> omega⟩, Fin.ext (by
      have := congrArg Fin.val ha; rw [finOne_val] at this; dsimp [v]; split_ifs <;> omega)⟩,
    fun hb ↦ ⟨⟨if a.1 = 0 then 0 else a.1 - (k + 1), by
      have := congrArg Fin.val hb; rw [finOne_val] at this; split_ifs <;> omega⟩, Fin.ext (by
      have := congrArg Fin.val hb; rw [finOne_val] at this; dsimp [v]; split_ifs <;> omega)⟩⟩

/-- **Example 2.9** (Branching degree): for every $k \ge 2$, the central vertices `0` and `1` of
`barbellTree k` have $k + 1 \ge 3$ cofaces, so `barbellTree k` is not non-branching. -/
theorem not_isNonBranching_barbellTree {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsNonBranching (barbellTree k) 1 := fun hnb ↦ by
  have henc := hnb (PreAbstractSimplicialComplex.isRidge_iff.mpr
    ⟨(RealizationCell.vertex (barbellTree k) (finZero k)).1.2,
      (RealizationCell.vertex (barbellTree k) (finZero k)).2⟩)
  have heq := cofaceCount_eq_ncard_incidentFacets (barbellTree k) le_rfl
    (RealizationCell.vertex (barbellTree k) (finZero k))
  change cofaceCount (barbellTree k) (RealizationCell.vertex (barbellTree k) ⟨0, by omega⟩) = _
    at heq
  rw [cofaceCount_barbellTree_zero] at heq
  have hfin : ((barbellTree k).toPreAbstractSimplicialComplex.incidentFacets 1
      (RealizationCell.vertex (barbellTree k) (finZero k)).1.1).Finite :=
    PreAbstractSimplicialComplex.finite_incidentFacets_of_finite_faces (Set.toFinite _) 1 _
  rw [← hfin.cast_ncard_eq, ← heq] at henc; have hle : k + 1 ≤ 2 := Nat.cast_le.mp henc; omega

private theorem barbellEdgeCell_boundary {k : ℕ} (𝔽 : Type*) [Ring 𝔽] {a b : Fin (2 * k + 2)}
    (hab : barbellAdj k a b) :
    ∃ s : 𝔽, (s = 1 ∨ s = -1) ∧
      TauCeti.OrderedSimplicialChain.boundary 𝔽 0
          (Finsupp.single (barbellEdgeCell hab) (1 : 𝔽)) =
        s • (Finsupp.single (RealizationCell.vertex (barbellTree k) a) 1 -
          Finsupp.single (RealizationCell.vertex (barbellTree k) b) 1) := by
  have hb_eq : TauCeti.OrderedSimplicialChain.boundary 𝔽 0
      (Finsupp.single (barbellEdgeCell hab) (1 : 𝔽)) =
      Finsupp.single (RealizationCell.vertex (barbellTree k)
        ((barbellEdgeCell hab).vertexEmbedding 1)) 1 -
      Finsupp.single (RealizationCell.vertex (barbellTree k)
        ((barbellEdgeCell hab).vertexEmbedding 0)) 1 := by
    rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two,
      RealizationCell.eq_vertex ((barbellEdgeCell hab).face 0),
      RealizationCell.eq_vertex ((barbellEdgeCell hab).face 1)]; simp [sub_eq_add_neg]
  rcases barbellEdgeCell_vertices hab with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact ⟨-1, Or.inr rfl, by
      rw [hb_eq, congrArg (RealizationCell.vertex (barbellTree k)) hb,
        congrArg (RealizationCell.vertex (barbellTree k)) ha, neg_one_smul, neg_sub]⟩
  · exact ⟨1, Or.inl rfl, by
      rw [hb_eq, congrArg (RealizationCell.vertex (barbellTree k)) ha,
        congrArg (RealizationCell.vertex (barbellTree k)) hb, one_smul]⟩

private theorem barbellEdgeCell_boundary_zmod2 {k : ℕ} {a b : Fin (2 * k + 2)}
    (hab : barbellAdj k a b) :
    TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0
        (Finsupp.single (barbellEdgeCell hab) (1 : ZMod 2)) =
      Finsupp.single (RealizationCell.vertex (barbellTree k) a) 1 +
        Finsupp.single (RealizationCell.vertex (barbellTree k) b) 1 := by
  obtain ⟨s, hs, hbdry⟩ := barbellEdgeCell_boundary (ZMod 2) hab
  rw [hbdry, (by rcases hs with rfl | rfl <;> decide : s = 1), one_smul, sub_eq_add_neg]
  congr 1; ext c; simp only [Finsupp.neg_apply]; exact CharTwo.neg_eq _

private theorem barbellTree_diff_mem_range_boundary {k : ℕ} (𝔽 : Type*) [Field 𝔽]
    (v : Fin (2 * k + 2)) :
    Finsupp.single (RealizationCell.vertex (barbellTree k) v) (1 : 𝔽) -
        Finsupp.single (RealizationCell.vertex (barbellTree k) (finZero k)) 1 ∈
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := barbellTree k) 𝔽 0) := by
  have hstep : ∀ {a b : Fin (2 * k + 2)}, barbellAdj k a b →
      Finsupp.single (RealizationCell.vertex (barbellTree k) a) (1 : 𝔽) -
        Finsupp.single (RealizationCell.vertex (barbellTree k) b) 1 ∈
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := barbellTree k) 𝔽 0) := by
    intro a b hab; obtain ⟨s, hs, hbdry⟩ := barbellEdgeCell_boundary 𝔽 hab
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    exact ⟨s⁻¹ • Finsupp.single (barbellEdgeCell hab) 1,
      by rw [map_smul, hbdry, smul_smul, inv_mul_cancel₀ hs0, one_smul]⟩
  by_cases hv0 : v.1 = 0
  · exact ⟨0, by rw [Fin.ext (hv0.trans (finZero_val k).symm)]; simp⟩
  · have hp := hstep (barbellAdj_symm (barbellParent_adj hv0))
    by_cases hv_par : v.1 ≤ k + 1
    · rwa [barbellParent_eq_finZero_iff.mpr hv_par] at hp
    · have hpar1 : barbellParent k v = finOne k := barbellParent_eq_finOne_iff.mpr (by omega)
      have hpar0 : barbellParent k (finOne k) = finZero k :=
        barbellParent_eq_finZero_iff.mpr (by rw [finOne_val]; omega)
      have h10 := hstep (barbellAdj_symm (barbellParent_adj (show (finOne k).1 ≠ 0 by
        rw [finOne_val]; decide)))
      rw [hpar1] at hp; rw [hpar0] at h10; simpa using Submodule.add_mem _ hp h10

private theorem barbellTree_faceCount_one (k : ℕ) : (barbellTree k).faceCount 1 = 2 * k + 1 := by
  rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
  let v : Fin (2 * k + 1) → Fin (2 * k + 2) := fun i ↦ ⟨i.1 + 1, by omega⟩
  let g : Fin (2 * k + 1) → Finset (Fin (2 * k + 2)) := fun i ↦ {barbellParent k (v i), v i}
  have hinj : Function.Injective g := fun i j heq ↦ by
    have hmax : ∀ {x : Fin (2 * k + 2)}, x.1 ≠ 0 → ∀ y ∈ ({barbellParent k x, x} : Finset _),
        y.1 ≤ x.1 := fun {x} hx y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hy1
      · exact (barbellParent_lt hx).le
      · exact le_of_eq (congrArg Fin.val (Finset.mem_singleton.mp hy1))
    have h1 := hmax (x := v j) (by change j.1 + 1 ≠ 0; omega) (v i)
      (by change v i ∈ g j; rw [← heq]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have h2 := hmax (x := v i) (by change i.1 + 1 ≠ 0; omega) (v j)
      (by change v j ∈ g i; rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact Fin.ext (by change i.1 + 1 ≤ j.1 + 1 at h1; change j.1 + 1 ≤ i.1 + 1 at h2; omega)
  have himg : Set.range g = {σ : Finset (Fin (2 * k + 2)) |
      σ ∈ (barbellTree k).toPreAbstractSimplicialComplex ∧ σ.card = 2} := by
    ext σ; simp only [Set.mem_range, Set.mem_ofPred_eq, mem_toPreAbstractSimplicialComplex,
      mem_barbellTree_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩; have hadj := barbellParent_adj (v := v i) (by change i.1 + 1 ≠ 0; omega)
      exact ⟨⟨Finset.insert_nonempty _ _, Or.inr ⟨Finset.card_pair (barbellAdj_ne hadj),
        _, _, barbellAdj_ne hadj, hadj, rfl⟩⟩, Finset.card_pair (barbellAdj_ne hadj)⟩
    · rintro ⟨⟨_, hσ⟩, h2⟩; rcases hσ with h1 | ⟨-, a, b, -, hadj, rfl⟩
      · omega
      · rw [barbellAdj_iff_parent] at hadj; rcases hadj with ⟨hb, rfl⟩ | ⟨ha, rfl⟩
        · exact ⟨⟨b.1 - 1, by omega⟩, by dsimp [g]; rw [show v ⟨b.1 - 1, by omega⟩ = b from
            Fin.ext (by change (b.1 - 1) + 1 = b.1; omega)]⟩
        · exact ⟨⟨a.1 - 1, by omega⟩, by dsimp [g]; rw [show v ⟨a.1 - 1, by omega⟩ = a from
            Fin.ext (by change (a.1 - 1) + 1 = a.1; omega), Finset.pair_comm]⟩
  rw [← himg, Set.ncard_range_of_injective hinj, Nat.card_fin]

/-- For every $k$ and every field $\mathbb{F}$, `barbellTree k` is a tree and hence has vanishing
first homology: $H_1(G_k; \mathbb{F}) = 0$. -/
theorem subsingleton_simplicialHomology_barbellTree_one (𝔽 : Type*) [Field 𝔽] (k : ℕ) :
    Subsingleton ((barbellTree k).SimplicialHomology 𝔽 1) := by
  have hM := isSimplicialMComplex_barbellTree k
  have hd : ∀ σ ∈ barbellTree k, σ.card ≤ 2 := fun σ hσ ↦ by
    rcases (mem_barbellTree_iff.mp hσ).2 with h1 | ⟨h2, -⟩ <;> omega
  have hf0 : (barbellTree k).faceCount 0 = 2 * k + 2 := by
    rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
    have himg : {σ : Finset (Fin (2 * k + 2)) |
        σ ∈ (barbellTree k).toPreAbstractSimplicialComplex ∧ σ.card = 1} =
        Set.range (fun v : Fin (2 * k + 2) ↦ ({v} : Finset (Fin (2 * k + 2)))) := by
      ext σ; simp only [Set.mem_ofPred_eq, mem_toPreAbstractSimplicialComplex, mem_barbellTree_iff,
        Set.mem_range]
      exact ⟨fun ⟨_, hc⟩ ↦ let ⟨v, hv⟩ := Finset.card_eq_one.mp hc; ⟨v, hv.symm⟩,
        fun ⟨v, hv⟩ ↦ hv ▸ ⟨⟨Finset.singleton_nonempty v, Or.inl (Finset.card_singleton v)⟩,
          Finset.card_singleton v⟩⟩
    rw [himg, Set.ncard_range_of_injective Finset.singleton_injective, Nat.card_fin]
  have hb0 : (barbellTree k).bettiNumber 𝔽 0 = 1 := by
    let ε : TauCeti.OrderedSimplicialChain (barbellTree k) 𝔽 0 →ₗ[𝔽] 𝔽 :=
      Finsupp.linearCombination 𝔽 fun _ ↦ (1 : 𝔽)
    have hker_out : LinearMap.ker ((barbellTree k).orderedOutBoundary 𝔽 0) = ⊤ := by ext x; simp
    have hrange : LinearMap.range
        (TauCeti.OrderedSimplicialChain.boundary (K := barbellTree k) 𝔽 0) = LinearMap.ker ε := by
      refine le_antisymm (LinearMap.range_le_ker_iff.mpr
        (TauCeti.OrderedSimplicialChain.augmentation_comp_boundary 𝔽)) fun z hz ↦ ?_
      rw [LinearMap.mem_ker] at hz; let v0 := RealizationCell.vertex (barbellTree k) (finZero k)
      have hdecomp : z = ε z • Finsupp.single v0 1 +
          ∑ c ∈ z.support, z c • (Finsupp.single c 1 - Finsupp.single v0 1) := by
        classical
        rw [show ε z = ∑ c ∈ z.support, z c by simp [ε, Finsupp.linearCombination_apply,
          Finsupp.sum], Finset.sum_smul]; conv_lhs => rw [← z.sum_single]
        simp only [Finsupp.sum, smul_sub, Finset.sum_sub_distrib, Finsupp.smul_single,
          smul_eq_mul, mul_one]; abel
      rw [hz, zero_smul, zero_add] at hdecomp; rw [hdecomp]
      refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ ?_
      rw [c.eq_vertex]; exact barbellTree_diff_mem_range_boundary 𝔽 (c.vertexEmbedding 0)
    let eHom : (barbellTree k).SimplicialHomology 𝔽 0 ≃ₗ[𝔽] 𝔽 :=
      (Submodule.Quotient.equiv _ (LinearMap.ker ε)
        { toFun := Subtype.val, invFun := fun z ↦ ⟨z, hker_out ▸ Submodule.mem_top⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } (by
        ext x; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, hrange,
          LinearMap.mem_ker]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy,
          fun hx ↦ ⟨⟨x, hker_out ▸ Submodule.mem_top⟩, hx, rfl⟩⟩)).trans
        (ε.quotKerEquivOfSurjective fun a ↦
          ⟨Finsupp.single (RealizationCell.vertex (barbellTree k) (finZero k)) a, by simp [ε]⟩)
    rw [bettiNumber_def, eHom.finrank_eq, Module.finrank_self]
  have _ : Finite (TauCeti.SetLike.Face (barbellTree k)) := hM.finite_face
  have hep := (barbellTree k).eulerChar_eq_sum_bettiNumber 𝔽 hd
  rw [eulerChar_eq_sum_faceCount (Set.toFinite _) hd, Finset.sum_range_succ, Finset.sum_range_one,
    hf0, barbellTree_faceCount_one k, Finset.sum_range_succ, Finset.sum_range_one, hb0] at hep
  have hb1 : (barbellTree k).bettiNumber 𝔽 1 = 0 := by omega
  rw [bettiNumber_def] at hb1; exact Module.finrank_zero_iff.mp hb1

private theorem zmod2_cancel_center {α : Type*} (a b c : α) :
    (Finsupp.single a (1 : ZMod 2) + Finsupp.single c 1) +
      (Finsupp.single b 1 + Finsupp.single c 1) = Finsupp.single a 1 + Finsupp.single b 1 := by
  classical
  ext x; simp only [Finsupp.add_apply, Finsupp.single_apply]
  exact (by decide : ∀ va vb vc : ZMod 2, va + vc + (vb + vc) = va + vb) _ _ _

private theorem isSide0_edge_iff_bridge {k : ℕ} {a b : Fin (2 * k + 2)} (hadj : barbellAdj k a b) :
    (isSide0 k a ↔ ¬ isSide0 k b) ↔
      barbellEdgeCell hadj =
        barbellEdgeCell (barbellParent_adj (show (finOne k).1 ≠ 0 by rw [finOne_val]; decide)) := by
  have hpar1 : barbellParent k (finOne k) = finZero k :=
    barbellParent_eq_finZero_iff.mpr (by rw [finOne_val]; omega)
  constructor
  · intro hdiff; rw [barbellAdj_iff_parent] at hadj; rcases hadj with ⟨hb, rfl⟩ | ⟨ha, rfl⟩
    · by_cases hb2 : 2 ≤ b.1
      · exact absurd (barbellParent_isSide0 hb2) (by tauto)
      · have hbeq : b = finOne k := Fin.ext (by rw [finOne_val]; omega)
        exact RealizationCell.ext (by subst hbeq; rfl)
    · by_cases ha2 : 2 ≤ a.1
      · exact absurd (barbellParent_isSide0 ha2) (by tauto)
      · have haeq : a = finOne k := Fin.ext (by rw [finOne_val]; omega)
        exact RealizationCell.ext (by subst haeq; exact Finset.pair_comm _ _)
  · intro heq; have hval := congrArg (fun c : (barbellTree k).RealizationCell 1 ↦ c.1.1) heq
    change ({a, b} : Finset _) = {barbellParent k (finOne k), finOne k} at hval; rw [hpar1] at hval
    rcases Finset.mem_insert.mp (show a ∈ ({finZero k, finOne k} : Finset _) by rw [← hval]; simp)
        with rfl | ha1 <;>
      rcases Finset.mem_insert.mp (show b ∈ ({finZero k, finOne k} : Finset _) by rw [← hval]; simp)
        with rfl | hb1
    · exact (barbellAdj_ne hadj rfl).elim
    · rw [Finset.mem_singleton.mp hb1]; simp [isSide0, finZero_val, finOne_val]
    · rw [Finset.mem_singleton.mp ha1]; simp [isSide0, finZero_val, finOne_val]
    · exact (barbellAdj_ne hadj ((Finset.mem_singleton.mp ha1).trans
        (Finset.mem_singleton.mp hb1).symm)).elim

private theorem barbellEdge_mem_support_of_cut_aug {k : ℕ} (P : Fin (2 * k + 2) → Prop)
    [DecidablePred P] (eb : (barbellTree k).RealizationCell 1)
    {γ : TauCeti.OrderedSimplicialChain (barbellTree k) (ZMod 2) 1}
    (hother : ∀ {a b : Fin (2 * k + 2)} (hadj : barbellAdj k a b),
      barbellEdgeCell hadj ≠ eb → (P a ↔ P b))
    (haug : (Finsupp.linearCombination (ZMod 2) fun c : (barbellTree k).RealizationCell 0 ↦
        if P (c.vertexEmbedding 0) then (1 : ZMod 2) else 0)
        (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 γ) = 1) :
    eb ∈ γ.support := by
  let aug : TauCeti.OrderedSimplicialChain (barbellTree k) (ZMod 2) 0 →ₗ[ZMod 2] ZMod 2 :=
    Finsupp.linearCombination (ZMod 2) fun c ↦ if P (c.vertexEmbedding 0) then 1 else 0
  have hzero : ∀ e ∈ γ.support, e ≠ eb →
      aug (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 (Finsupp.single e (1 : ZMod 2))) =
        0 := by
    intro e _ hne; obtain ⟨a, b, hadj, rfl⟩ := eq_barbellEdge_of_cell e
    rw [barbellEdgeCell_boundary_zmod2 hadj, map_add]
    simp only [aug, Finsupp.linearCombination_single, smul_eq_mul, one_mul,
      RealizationCell.vertexEmbedding_vertex]
    by_cases ha : P a
    · rw [ite_eq_left ha, ite_eq_left ((hother hadj hne).mp ha)]; decide
    · rw [ite_eq_right ha, ite_eq_right (mt (hother hadj hne).mpr ha), add_zero]
  by_contra heb
  have h0 : aug (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 γ) = 0 := by
    conv_lhs => rw [← Finsupp.sum_single γ]
    rw [Finsupp.sum, map_sum, map_sum]; refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [show Finsupp.single e (γ e) = γ e • Finsupp.single e (1 : ZMod 2) by simp,
      map_smul, map_smul, smul_eq_mul, hzero e he (fun h ↦ heb (h ▸ he)), mul_zero]
  exact one_ne_zero (haug.symm.trans h0)

private theorem barbell_path_to_center {k : ℕ} (v : Fin (2 * k + 2)) :
    (∃ γ : TauCeti.OrderedSimplicialChain (barbellTree k) (ZMod 2) 1,
      TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 γ =
        Finsupp.single (RealizationCell.vertex (barbellTree k) v) 1 +
          Finsupp.single (RealizationCell.vertex (barbellTree k) (finZero k)) 1 ∧
      chainHammingNorm γ ≤ if isSide0 k v then 1 else 2) ∧
    (¬ isSide0 k v →
      ∃ γ : TauCeti.OrderedSimplicialChain (barbellTree k) (ZMod 2) 1,
        TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 γ =
          Finsupp.single (RealizationCell.vertex (barbellTree k) v) 1 +
            Finsupp.single (RealizationCell.vertex (barbellTree k) (finOne k)) 1 ∧
        chainHammingNorm γ ≤ 1) := by
  classical
  have hstep : ∀ (a b : Fin (2 * k + 2)) (hv0 : a.1 ≠ 0), barbellParent k a = b →
      ∃ γ : TauCeti.OrderedSimplicialChain (barbellTree k) (ZMod 2) 1,
        TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 γ =
          Finsupp.single (RealizationCell.vertex (barbellTree k) a) 1 +
            Finsupp.single (RealizationCell.vertex (barbellTree k) b) 1 ∧
        chainHammingNorm γ ≤ 1 := fun a b hv0 hpar ↦ by
    refine ⟨Finsupp.single (barbellEdgeCell (barbellParent_adj hv0)) 1, ?_, by simp⟩
    rw [barbellEdgeCell_boundary_zmod2 (barbellParent_adj hv0),
      show RealizationCell.vertex (barbellTree k) (barbellParent k a) =
        RealizationCell.vertex (barbellTree k) b from congrArg _ hpar]; exact add_comm _ _
  have h10 := hstep (finOne k) (finZero k) (by rw [finOne_val]; decide)
    (barbellParent_eq_finZero_iff.mpr (by rw [finOne_val]; omega))
  have hside1 : ¬ isSide0 k v →
      ∃ γ : TauCeti.OrderedSimplicialChain (barbellTree k) (ZMod 2) 1,
        TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 γ =
          Finsupp.single (RealizationCell.vertex (barbellTree k) v) 1 +
            Finsupp.single (RealizationCell.vertex (barbellTree k) (finOne k)) 1 ∧
        chainHammingNorm γ ≤ 1 := fun hv ↦ by
    by_cases hv1 : v.1 = 1
    · refine ⟨0, ?_, by simp⟩
      rw [map_zero, Fin.ext (hv1.trans (finOne_val k).symm)]; ext x
      simp only [Finsupp.zero_apply, Finsupp.add_apply]
      exact ((by decide : ∀ t : ZMod 2, t + t = 0) _).symm
    · have hv0 : v.1 ≠ 0 := fun h0 ↦ hv (Or.inl h0)
      have hvk2 : k + 2 ≤ v.1 := by by_contra hlt; exact hv (Or.inr ⟨by omega, by omega⟩)
      exact hstep v (finOne k) hv0 (barbellParent_eq_finOne_iff.mpr hvk2)
  refine ⟨?_, hside1⟩
  by_cases hv0 : v.1 = 0
  · refine ⟨0, ?_, by split_ifs <;> simp⟩
    rw [map_zero, Fin.ext (hv0.trans (finZero_val k).symm)]; ext x
    simp only [Finsupp.zero_apply, Finsupp.add_apply]
    exact ((by decide : ∀ t : ZMod 2, t + t = 0) _).symm
  · by_cases hside : isSide0 k v
    · have hpar0 : barbellParent k v = finZero k :=
        barbellParent_eq_finZero_iff.mpr (by rcases hside with h0 | ⟨_, hvk⟩ <;> omega)
      obtain ⟨γ, hγ, hn⟩ := hstep v (finZero k) hv0 hpar0
      exact ⟨γ, hγ, by rwa [ite_eq_left hside]⟩
    · obtain ⟨γ₁, hγ₁, hn₁⟩ := hside1 hside; obtain ⟨γb, hγb, hnb⟩ := h10
      refine ⟨γ₁ + γb, ?_, ?_⟩
      · rw [map_add, hγ₁, hγb,
          add_comm (Finsupp.single (RealizationCell.vertex (barbellTree k) (finOne k)) 1)]
        exact zmod2_cancel_center _ _ _
      · rw [ite_eq_right hside]
        exact (chainHammingNorm_add_le γ₁ γb).trans (Nat.add_le_add hn₁ hnb)

private theorem barbellEdge_ne_of_not_mem {k : ℕ} {a b c d : Fin (2 * k + 2)}
    (hab : barbellAdj k a b) (hcd : barbellAdj k c d) (hbc : b ≠ c) (hbd : b ≠ d) :
    barbellEdgeCell hab ≠ barbellEdgeCell hcd := fun h ↦ by
  have hm : b ∈ ({c, d} : Finset _) := by
    change b ∈ (barbellEdgeCell hcd).1.1
    rw [← congrArg (fun x : (barbellTree k).RealizationCell 1 ↦ x.1.1) h]
    change b ∈ ({a, b} : Finset _); simp
  rcases Finset.mem_insert.mp hm with h1 | h2
  · exact hbc h1
  · exact hbd (Finset.mem_singleton.mp h2)

/-- **Example 2.9** (Diameter): for every $k \ge 1$, `simplicialDiam (barbellTree k) = 3`. -/
theorem simplicialDiam_barbellTree {k : ℕ} (hk : 1 ≤ k) :
    simplicialDiam (barbellTree k) = 3 := by
  classical
  let _ := Fintype.ofFinite ((barbellTree k).RealizationCell 0)
  let u : Fin (2 * k + 2) := ⟨2, by omega⟩; let w : Fin (2 * k + 2) := ⟨k + 2, by omega⟩
  let uc := RealizationCell.vertex (barbellTree k) u
  let wc := RealizationCell.vertex (barbellTree k) w
  have hu_val : u.1 = 2 := rfl; have hw_val : w.1 = k + 2 := rfl
  have hlower : 3 ≤ simplicialDist (barbellTree k) uc wc := by
    obtain ⟨γu, hγu, _⟩ := (barbell_path_to_center u).1
    obtain ⟨γw, hγw, _⟩ := (barbell_path_to_center w).1
    have hγ₀ : TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 (γu + γw) =
        Finsupp.single uc 1 + Finsupp.single wc 1 := by
      rw [map_add, hγu, hγw]; exact zmod2_cancel_center uc wc _
    obtain ⟨γ, hγ, hnorm⟩ := Nat.sInf_mem (s := chainHammingNorm ''
      {ϕ : TauCeti.OrderedSimplicialChain (barbellTree k) (ZMod 2) 1 |
        TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 ϕ =
          Finsupp.single uc 1 + Finsupp.single wc 1}) ⟨_, _, hγ₀, rfl⟩
    rw [Set.mem_ofPred_eq] at hγ; rw [simplicialDist_def, ← hnorm, chainHammingNorm_def]
    have hadj_u := barbellParent_adj (k := k) (v := u) (by rw [hu_val]; omega)
    have hadj_w := barbellParent_adj (k := k) (v := w) (by rw [hw_val]; omega)
    have hadj_b := barbellParent_adj (show (finOne k).1 ≠ 0 by rw [finOne_val]; decide)
    have hleaf_mem : ∀ (v : Fin (2 * k + 2)) (_ : 2 ≤ v.1)
        (hadj_v : barbellAdj k (barbellParent k v) v),
        ((if u = v then (1 : ZMod 2) else 0) + (if w = v then 1 else 0) = 1) →
        barbellEdgeCell hadj_v ∈ γ.support := fun v hv hadj_v hsum ↦ by
      refine barbellEdge_mem_support_of_cut_aug (fun x : Fin (2 * k + 2) ↦ x = v)
        (barbellEdgeCell hadj_v) (fun {a b} hadj hne ↦ ?_) ?_
      · have hno : ∀ {x y : Fin (2 * k + 2)} (hxy : barbellAdj k x y),
            barbellEdgeCell hxy ≠ barbellEdgeCell hadj_v → x ≠ v := fun {x y} hxy heq hxv ↦ by
          subst hxv; rw [barbellAdj_iff_parent] at hxy; apply heq; apply RealizationCell.ext
          rcases hxy with ⟨_, hpx⟩ | ⟨_, rfl⟩
          · have hle := barbellParent_val_le y; rw [← hpx] at hle; omega
          · exact Finset.pair_comm x (barbellParent k x)
        exact ⟨fun ha ↦ (hno hadj hne ha).elim, fun hb ↦ (hno (barbellAdj_symm hadj)
          (fun h ↦ hne (RealizationCell.ext
            ((congrArg (fun c : (barbellTree k).RealizationCell 1 ↦ c.1.1) h).symm.trans
              (Finset.pair_comm b a)).symm)) hb).elim⟩
      · rw [hγ, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
        simpa [uc, wc, RealizationCell.vertexEmbedding_vertex] using hsum
    have hne_uw : u ≠ w := Fin.ne_of_val_ne (by rw [hu_val, hw_val]; omega)
    have hleaf_u := hleaf_mem u (by rw [hu_val]) hadj_u (by simp [hne_uw.symm])
    have hleaf_w := hleaf_mem w (by rw [hw_val]; omega) hadj_w (by simp [hne_uw])
    have heb_mem : barbellEdgeCell hadj_b ∈ γ.support := by
      refine barbellEdge_mem_support_of_cut_aug (isSide0 k) (barbellEdgeCell hadj_b)
        (fun {a b} hadj hne ↦ ?_) ?_
      · by_contra hnot; exact hne ((isSide0_edge_iff_bridge hadj).mp (by
          by_cases ha : isSide0 k a <;> by_cases hb : isSide0 k b <;> simp_all))
      · rw [hγ, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
        simp only [smul_eq_mul, one_mul, uc, wc, RealizationCell.vertexEmbedding_vertex, isSide0]
        rw [ite_eq_left (Or.inr ⟨by rw [hu_val], by rw [hu_val]; omega⟩),
          ite_eq_right (by rw [hw_val]; omega), add_zero]
    have hd1 : barbellEdgeCell hadj_u ≠ barbellEdgeCell hadj_w := barbellEdge_ne_of_not_mem _ _
      (Fin.ne_of_val_ne (by have := barbellParent_val_le w; rw [hu_val]; omega)) hne_uw
    have hd2 : barbellEdgeCell hadj_u ≠ barbellEdgeCell hadj_b := barbellEdge_ne_of_not_mem _ _
      (Fin.ne_of_val_ne (by have := barbellParent_val_le (finOne k); rw [hu_val]; omega))
      (Fin.ne_of_val_ne (by rw [finOne_val, hu_val]; omega))
    have hd3 : barbellEdgeCell hadj_w ≠ barbellEdgeCell hadj_b := barbellEdge_ne_of_not_mem _ _
      (Fin.ne_of_val_ne (by have := barbellParent_val_le (finOne k); rw [hw_val]; omega))
      (Fin.ne_of_val_ne (by rw [finOne_val, hw_val]; omega))
    have hsub3 : ({barbellEdgeCell hadj_u, barbellEdgeCell hadj_w, barbellEdgeCell hadj_b} :
        Finset _) ⊆ γ.support := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    exact (by rw [Finset.card_insert_of_notMem, Finset.card_pair hd3]; simp [hd1, hd2] :
      ({barbellEdgeCell hadj_u, barbellEdgeCell hadj_w, barbellEdgeCell hadj_b} :
        Finset _).card = 3) ▸ Finset.card_le_card hsub3
  have hupper : ∀ c₁ c₂ : (barbellTree k).RealizationCell 0,
      simplicialDist (barbellTree k) c₁ c₂ ≤ 3 := fun c₁ c₂ ↦ by
    rw [c₁.eq_vertex, c₂.eq_vertex]
    set v₁ := c₁.vertexEmbedding 0; set v₂ := c₂.vertexEmbedding 0
    obtain ⟨γ₁, hγ₁, hn₁⟩ := (barbell_path_to_center v₁).1
    obtain ⟨γ₂, hγ₂, hn₂⟩ := (barbell_path_to_center v₂).1
    by_cases hdist : isSide0 k v₁ ∨ isSide0 k v₂
    · refine (simplicialDist_le_of_boundary_eq (ϕ := γ₁ + γ₂)
        (by rw [map_add, hγ₁, hγ₂]; exact zmod2_cancel_center _ _ _)).trans
        ((chainHammingNorm_add_le γ₁ γ₂).trans ?_)
      have hle2 : ∀ (v : Fin (2 * k + 2))
            {η : TauCeti.OrderedSimplicialChain (barbellTree k) (ZMod 2) 1},
            chainHammingNorm η ≤ (if isSide0 k v then 1 else 2) → chainHammingNorm η ≤ 2 :=
          fun v η hη ↦ hη.trans (by split_ifs <;> omega)
      rcases hdist with h1 | h2
      · rw [ite_eq_left h1] at hn₁; exact Nat.add_le_add hn₁ (hle2 v₂ hn₂)
      · rw [ite_eq_left h2] at hn₂; exact Nat.add_le_add (hle2 v₁ hn₁) hn₂
    · rw [not_or] at hdist
      obtain ⟨η₁, hη₁, hnη₁⟩ := (barbell_path_to_center v₁).2 hdist.1
      obtain ⟨η₂, hη₂, hnη₂⟩ := (barbell_path_to_center v₂).2 hdist.2
      exact (simplicialDist_le_of_boundary_eq (ϕ := η₁ + η₂)
        (by rw [map_add, hη₁, hη₂]; exact zmod2_cancel_center _ _ _)).trans
        ((chainHammingNorm_add_le η₁ η₂).trans (Nat.add_le_add hnη₁ hnη₂ |>.trans (by norm_num)))
  refine le_antisymm ?_ (hlower.trans (simplicialDist_le_simplicialDiam uc wc))
  rw [simplicialDiam_def]
  refine csSup_le ⟨0, (RealizationCell.vertex (barbellTree k) (finZero k),
    RealizationCell.vertex (barbellTree k) (finZero k)), by simp⟩ ?_
  rintro _ ⟨⟨c₁, c₂⟩, rfl⟩; exact hupper c₁ c₂

/-- **Example 2.9** (Boundary Cheeger number $h_1(G_k) = 2/3$ via Lemma 2.3): for every $k \ge 1$,
`boundaryCheeger (barbellTree k) 1 = 2 / 3`. -/
theorem boundaryCheeger_barbellTree_one {k : ℕ} (hk : 1 ≤ k) :
    boundaryCheeger (barbellTree k) 1 = 2 / 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [boundaryCheeger_one_eq_two_div_simplicialDiam (by omega) (isSimplicialMComplex_barbellTree k)
    (subsingleton_simplicialHomology_barbellTree_one (ZMod 2) k), simplicialDiam_barbellTree hk]
  norm_num

private theorem barbell_leaf_cut_card {k : ℕ} (S' : Finset (Fin (2 * k + 2)))
    (hsame : finZero k ∈ S' ↔ finOne k ∈ S') (A' : Finset (Fin (2 * k + 2)))
    (hA2 : ∀ v ∈ A', 2 ≤ v.1) (hA_diff : ∀ v ∈ A', (v ∈ S') ≠ (finZero k ∈ S')) :
    A'.card ≤ ({e : (barbellTree k).RealizationCell 1 | (e.1.1 ∩ S').card = 1}).ncard := by
  classical
  let eb := barbellEdgeCell (barbellParent_adj (show (finOne k).1 ≠ 0 by rw [finOne_val]; decide))
  let g : Fin (2 * k + 2) → (barbellTree k).RealizationCell 1 := fun v ↦
    if hv : v.1 ≠ 0 then barbellEdgeCell (barbellParent_adj hv) else eb
  have hinj : Set.InjOn g (A' : Set (Fin (2 * k + 2))) := fun v₁ hv₁ v₂ hv₂ heq ↦ by
    have hv10 : v₁.1 ≠ 0 := by have := hA2 v₁ hv₁; omega
    have hv20 : v₂.1 ≠ 0 := by have := hA2 v₂ hv₂; omega
    have hval := congrArg (fun c : (barbellTree k).RealizationCell 1 ↦ c.1.1) heq
    simp only [g, dite_eq_left hv10, dite_eq_left hv20] at hval
    have hv₁_mem : v₁ ∈ ({barbellParent k v₂, v₂} : Finset _) := by
      change v₁ ∈ (barbellEdgeCell (barbellParent_adj hv20)).1.1
      rw [← hval]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
    rcases Finset.mem_insert.mp hv₁_mem with hpar | hv_eq
    · exfalso; have h2 := hA2 v₁ hv₁
      have hle := barbellParent_val_le v₂; have hv1p := congrArg Fin.val hpar; omega
    · exact Finset.mem_singleton.mp hv_eq
  have hsub : g '' (A' : Set (Fin (2 * k + 2))) ⊆
      {e : (barbellTree k).RealizationCell 1 | (e.1.1 ∩ S').card = 1} := by
    rintro _ ⟨v, hvA, rfl⟩; have hv0 : v.1 ≠ 0 := by have := hA2 v hvA; omega
    dsimp only [g]; rw [dite_eq_left hv0]
    change (({barbellParent k v, v} : Finset _) ∩ S').card = 1
    have hp_mem : barbellParent k v ∈ S' ↔ finZero k ∈ S' := by
      unfold barbellParent; split_ifs <;> [rfl; exact hsame.symm; rfl]
    have hdv := hA_diff v hvA; have hne := barbellAdj_ne (barbellParent_adj hv0)
    by_cases hvS : v ∈ S' <;> by_cases h0S : finZero k ∈ S'
    · exact (hdv (by rw [eq_iff_iff]; simp [hvS, h0S])).elim
    · simp [hvS, hp_mem.not.mpr h0S, Finset.insert_inter_of_notMem]
    · simp [hvS, hp_mem.mpr h0S, Finset.insert_inter_of_mem, Finset.singleton_inter_of_notMem]
    · exact (hdv (by rw [eq_iff_iff]; simp [hvS, h0S])).elim
  rw [← Set.ncard_coe_finset A', ← hinj.ncard_image]; exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- **Example 2.9** (Reduced graph Cheeger cut $\widetilde{h}^0(G_k) = 1/(k + 1)$): for every
$k \ge 1$, cutting the central bridge `{0, 1}` minimizes the vertex-cut ratio at `1 / (k + 1)`. -/
theorem reducedCoboundaryCheeger_barbellTree_zero {k : ℕ} (hk : 1 ≤ k) :
    reducedCoboundaryCheeger (barbellTree k) 0 = 1 / (k + 1 : ℝ) := by
  classical
  rw [reducedCoboundaryCheeger_zero_eq_graphCut]
  let S₀ : Finset (Fin (2 * k + 2)) := Finset.univ.filter (isSide0 k)
  let cut : Finset (Fin (2 * k + 2)) → Set ((barbellTree k).RealizationCell 1) :=
    fun S ↦ {e : (barbellTree k).RealizationCell 1 | (e.1.1 ∩ S).card = 1}
  let q : Finset (Fin (2 * k + 2)) → ℝ := fun S ↦
    ((cut S).ncard : ℝ) / (min S.card (Fintype.card (Fin (2 * k + 2)) - S.card) : ℝ)
  let A : Set (Finset (Fin (2 * k + 2))) := {S | S.Nonempty ∧ S ≠ Finset.univ}
  have hcut_pair : ∀ (S : Finset (Fin (2 * k + 2))) {a b : Fin (2 * k + 2)}
      (hadj : barbellAdj k a b), barbellEdgeCell hadj ∈ cut S ↔ ((a ∈ S) ↔ (b ∉ S)) :=
    fun S a b hadj ↦ by
      change (({a, b} : Finset _) ∩ S).card = 1 ↔ _
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
        simp [ha, hb, Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem,
          Finset.singleton_inter_of_notMem, Finset.card_pair (barbellAdj_ne hadj)]
  have hS₀_card : S₀.card = k + 1 := by
    let v : Fin (k + 1) → Fin (2 * k + 2) :=
      fun i ↦ ⟨if i.1 = 0 then 0 else i.1 + 1, by split_ifs <;> omega⟩
    have hv_inj : Function.Injective v := fun i j h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp [v] at this; split_ifs at this <;> omega)
    have hS₀_eq : S₀ = Finset.univ.image v := by
      ext x; simp only [S₀, isSide0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨?_, fun ⟨i, hi⟩ ↦ by subst hi; dsimp [v]; split_ifs <;> omega⟩
      rintro (hx | ⟨hx2, hxk⟩)
      · exact ⟨⟨0, by omega⟩, Fin.ext (by dsimp [v]; simp [hx])⟩
      · exact ⟨⟨x.1 - 1, by omega⟩, Fin.ext (by dsimp [v]; split_ifs <;> omega)⟩
    rw [hS₀_eq, Finset.card_image_of_injective _ hv_inj, Finset.card_fin]
  have hS₀_A : S₀ ∈ A := ⟨Finset.card_pos.mp (by omega), fun h ↦ by
    have := congrArg Finset.card h; rw [hS₀_card, Finset.card_fin] at this; omega⟩
  let eb := barbellEdgeCell (barbellParent_adj (show (finOne k).1 ≠ 0 by rw [finOne_val]; decide))
  have hpar1 : barbellParent k (finOne k) = finZero k :=
    barbellParent_eq_finZero_iff.mpr (by rw [finOne_val]; omega)
  have hcut_S₀ : cut S₀ = {eb} := by
    ext e; obtain ⟨a, b, hadj, rfl⟩ := eq_barbellEdge_of_cell e
    rw [Set.mem_singleton_iff, hcut_pair S₀ hadj]; simpa [S₀] using isSide0_edge_iff_bridge hadj
  have hq_S₀ : q S₀ = 1 / (k + 1 : ℝ) := by
    dsimp only [q]; rw [hcut_S₀, Set.ncard_singleton, Fintype.card_fin, hS₀_card]
    have hsub : ((2 * k + 2 - (k + 1) : ℕ) : ℝ) = (2 * k + 2 : ℕ) - (k + 1 : ℕ) :=
      Nat.cast_sub (by omega)
    rw [← hsub, ← Nat.cast_min, show min (k + 1) (2 * k + 2 - (k + 1)) = k + 1 by omega]
    push_cast; rfl
  refine le_antisymm ?_ (le_csInf ⟨q S₀, S₀, hS₀_A, rfl⟩ ?_)
  · rw [← hq_S₀]; refine csInf_le ⟨0, ?_⟩ ⟨S₀, hS₀_A, rfl⟩
    rintro _ ⟨S, -, rfl⟩; exact div_nonneg (Nat.cast_nonneg _)
      (le_min (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr (Finset.card_le_univ S))))
  · rintro _ ⟨S, hSA, rfl⟩
    have hbound : ∀ S' : Finset (Fin (2 * k + 2)),
        S'.Nonempty → S'.card ≤ k + 1 → 1 / (k + 1 : ℝ) ≤ q S' := fun S' hS'_ne hS'_le ↦ by
      have hsub : ((Fintype.card (Fin (2 * k + 2)) - S'.card : ℕ) : ℝ) =
          (Fintype.card (Fin (2 * k + 2)) : ℝ) - S'.card := Nat.cast_sub (Finset.card_le_univ S')
      dsimp only [q]; rw [← hsub, ← Nat.cast_min, show min S'.card
        (Fintype.card (Fin (2 * k + 2)) - S'.card) = S'.card by rw [Fintype.card_fin]; omega]
      have hS'_pos : (0 : ℝ) < S'.card := Nat.cast_pos.mpr hS'_ne.card_pos
      by_cases h01 : (finZero k ∈ S' ↔ finOne k ∉ S')
      · have hbr : eb ∈ cut S' := by
          rw [hcut_pair S' (barbellParent_adj (show (finOne k).1 ≠ 0 by rw [finOne_val]; decide)),
            hpar1]; exact h01
        exact (one_div_le_one_div_of_le hS'_pos (by exact_mod_cast hS'_le)).trans
          (div_le_div_of_nonneg_right
            (by exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, hbr⟩) hS'_pos.le)
      · have hsame : (finZero k ∈ S' ↔ finOne k ∈ S') := by tauto
        have hncard_le : S'.card ≤ (cut S').ncard := by
          by_cases h0 : finZero k ∈ S'
          · have h1 : finOne k ∈ S' := hsame.mp h0
            have hT_card : k + 1 ≤ S'ᶜ.card := by
              have hc := Finset.card_compl S'; rw [Fintype.card_fin] at hc; omega
            refine hS'_le.trans (hT_card.trans (barbell_leaf_cut_card S' hsame S'ᶜ (fun v hv ↦ ?_)
              (fun v hv ↦ by simp [Finset.mem_compl.mp hv, h0])))
            by_contra hv_lt; rcases (by omega : v.1 = 0 ∨ v.1 = 1) with hv0' | hv1'
            · exact (Finset.mem_compl.mp hv) (Fin.ext (hv0'.trans (finZero_val k).symm) ▸ h0)
            · exact (Finset.mem_compl.mp hv) (Fin.ext (hv1'.trans (finOne_val k).symm) ▸ h1)
          · have h1 : finOne k ∉ S' := mt hsame.mpr h0
            refine barbell_leaf_cut_card S' hsame S' (fun v hv ↦ ?_) (fun v hv ↦ by simp [hv, h0])
            by_contra hv_lt; rcases (by omega : v.1 = 0 ∨ v.1 = 1) with hv0' | hv1'
            · exact h0 (Fin.ext (hv0'.trans (finZero_val k).symm) ▸ hv)
            · exact h1 (Fin.ext (hv1'.trans (finOne_val k).symm) ▸ hv)
        exact ((div_le_one (by positivity : (0 : ℝ) < k + 1)).mpr (by linarith)).trans
          ((one_le_div hS'_pos).mpr (by exact_mod_cast hncard_le))
    by_cases hle : S.card ≤ k + 1
    · exact hbound S hSA.1 hle
    · have hcompl_ne : Sᶜ.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]; exact hSA.2
      have hcompl_le : Sᶜ.card ≤ k + 1 := by
        have hc := Finset.card_compl S; rw [Fintype.card_fin] at hc; omega
      have hq_eq : q S = q Sᶜ := by
        dsimp only [q]; have hc := Finset.card_compl S
        have hcut_compl : cut S = cut Sᶜ := by
          ext e; obtain ⟨a, b, hadj, rfl⟩ := eq_barbellEdge_of_cell e
          rw [hcut_pair S hadj, hcut_pair Sᶜ hadj, Finset.mem_compl, Finset.mem_compl]; tauto
        rw [hcut_compl, ← Nat.cast_sub (Finset.card_le_univ S),
          ← Nat.cast_sub (Finset.card_le_univ Sᶜ), hc,
          Nat.sub_sub_self (Finset.card_le_univ S), min_comm]
      change 1 / (k + 1 : ℝ) ≤ q S; rw [hq_eq]; exact hbound Sᶜ hcompl_ne hcompl_le

/-- **Example 2.9** (Positivity of $\widetilde{\lambda}^0(G_k)$): for every $k$,
$0 < \widetilde{\lambda}^0(G_k)$. -/
theorem reducedUpSpectralGapZero_barbellTree_pos (k : ℕ) :
    0 < reducedUpSpectralGapZero (barbellTree k) := by
  have _ : Finite (TauCeti.SetLike.Face (barbellTree k)) :=
    (isSimplicialMComplex_barbellTree k).finite_face
  have _ : Nontrivial (Fin (2 * k + 2)) := ⟨⟨finZero k, finOne k, finZero_ne_finOne k⟩⟩
  have hne0 : reducedUpSpectralGapZero (barbellTree k) ≠ 0 := fun h0 ↦ by
    rw [reducedUpSpectralGapZero_eq_zero_iff] at h0
    obtain ⟨φ, hdφ, hnot⟩ := (nontrivial_reducedCohomologyZero_iff (barbellTree k) ℝ).mp h0
    apply hnot; refine ⟨φ (RealizationCell.vertex (barbellTree k) (finZero k)), funext fun c ↦ ?_⟩
    rw [constantCochainMap_apply, c.eq_vertex]; let v := c.vertexEmbedding 0
    have hpar_eq : ∀ w : Fin (2 * k + 2), w.1 ≠ 0 →
        φ (RealizationCell.vertex (barbellTree k) w) =
          φ (RealizationCell.vertex (barbellTree k) (barbellParent k w)) := fun w hw ↦ by
      have hzero : coboundaryMap (barbellTree k) ℝ 0 φ
          (barbellEdgeCell (barbellParent_adj hw)) = 0 := by rw [hdφ]; rfl
      rw [coboundaryMap_apply, Fin.sum_univ_two,
        RealizationCell.eq_vertex ((barbellEdgeCell (barbellParent_adj hw)).face 0),
        RealizationCell.eq_vertex ((barbellEdgeCell (barbellParent_adj hw)).face 1)] at hzero
      have h0e : ((barbellEdgeCell (barbellParent_adj hw)).face 0).vertexEmbedding 0 =
          (barbellEdgeCell (barbellParent_adj hw)).vertexEmbedding 1 := by simp
      have h1e : ((barbellEdgeCell (barbellParent_adj hw)).face 1).vertexEmbedding 0 =
          (barbellEdgeCell (barbellParent_adj hw)).vertexEmbedding 0 := by simp
      rw [h0e, h1e] at hzero; simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one] at hzero
      rcases barbellEdgeCell_vertices (barbellParent_adj hw) with ⟨hx', hy'⟩ | ⟨hy', hx'⟩ <;>
        [rw [hx', hy'] at hzero; rw [hx', hy'] at hzero] <;> linarith
    suffices φ (RealizationCell.vertex (barbellTree k) v) =
        φ (RealizationCell.vertex (barbellTree k) (finZero k)) from this.symm
    by_cases hv0 : v.1 = 0
    · rw [Fin.ext (hv0.trans (finZero_val k).symm)]
    · rw [hpar_eq v hv0]
      by_cases hp0 : (barbellParent k v).1 = 0
      · rw [Fin.ext (hp0.trans (finZero_val k).symm)]
      · have hp1 : barbellParent k v = finOne k :=
          Fin.ext (by have hle := barbellParent_val_le v; rw [finOne_val]; omega)
        rw [hp1, hpar_eq (finOne k) (by rw [finOne_val]; decide),
          barbellParent_eq_finZero_iff.mpr (by rw [finOne_val]; omega)]
  exact lt_of_le_of_ne (reducedUpSpectralGapZero_nonneg (barbellTree k)) hne0.symm

/-- **Example 2.9** (Positivity of $\lambda_1(G_k)$): for every $k$, $0 < \lambda_1(G_k)$. -/
theorem downSpectralGap_barbellTree_one_pos (k : ℕ) : 0 < downSpectralGap (barbellTree k) 1 := by
  have _ : Finite (TauCeti.SetLike.Face (barbellTree k)) :=
    (isSimplicialMComplex_barbellTree k).finite_face
  have _ := subsingleton_simplicialHomology_barbellTree_one ℝ k
  have hne0 : downSpectralGap (barbellTree k) 1 ≠ 0 := fun h0 ↦ by
    rw [downSpectralGap_top_eq_zero_iff (isSimplicialMComplex_barbellTree k)] at h0
    exact false_of_nontrivial_of_subsingleton ((barbellTree k).SimplicialHomology ℝ 1)
  exact lt_of_le_of_ne (downSpectralGap_nonneg (barbellTree k) 1) hne0.symm

/-- **Example 2.9** (Laplacian spectral shift): $\lambda_1(G_k) = \widetilde{\lambda}^0(G_k)$. -/
theorem downSpectralGap_barbellTree_one_eq_reducedUp (k : ℕ) :
    downSpectralGap (barbellTree k) 1 = reducedUpSpectralGapZero (barbellTree k) := by
  have _ : Finite (TauCeti.SetLike.Face (barbellTree k)) :=
    (isSimplicialMComplex_barbellTree k).finite_face
  exact (reducedUpSpectralGapZero_eq_downSpectralGap_one (K := barbellTree k)
    (reducedUpSpectralGapZero_barbellTree_pos k).ne'
    (downSpectralGap_barbellTree_one_pos k).ne').symm

/-- **Example 2.9** ($\lambda_1(G_k) \le 2 / (k + 1)$): for every $k \ge 1$,
$\lambda_1(G_k) = \widetilde{\lambda}^0(G_k) \le 2 \widetilde{h}^0(G_k) = 2 / (k + 1)$. -/
theorem downSpectralGap_barbellTree_one_le {k : ℕ} (hk : 1 ≤ k) :
    downSpectralGap (barbellTree k) 1 ≤ 2 / (k + 1 : ℝ) := by
  have _ : Finite (TauCeti.SetLike.Face (barbellTree k)) :=
    (isSimplicialMComplex_barbellTree k).finite_face
  have _ : Nontrivial (Fin (2 * k + 2)) := ⟨⟨finZero k, finOne k, finZero_ne_finOne k⟩⟩
  rw [downSpectralGap_barbellTree_one_eq_reducedUp k]
  calc reducedUpSpectralGapZero (barbellTree k)
      ≤ 2 * reducedCoboundaryCheeger (barbellTree k) 0 :=
          reducedUpSpectralGapZero_le_two_mul_reducedCoboundaryCheeger (barbellTree k)
    _ = 2 * (1 / (k + 1 : ℝ)) := by rw [reducedCoboundaryCheeger_barbellTree_zero hk]
    _ = 2 / (k + 1 : ℝ) := by ring

/-- **Example 2.9** ($\lambda_1(G_k) \to 0$ as $k \to \infty$): the bottom positive Laplacian
spectral gaps $\lambda_1(G_{k+1})$ converge to $0$. -/
theorem tendsto_downSpectralGap_barbellTree_one :
    Filter.Tendsto (fun k : ℕ ↦ downSpectralGap (barbellTree (k + 1)) 1)
      Filter.atTop (nhds 0) := by
  have hbound : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun k ↦ downSpectralGap_nonneg (barbellTree (k + 1)) 1) (fun k ↦ ?_)
  have hk := downSpectralGap_barbellTree_one_le (k := k + 1) (by omega)
  rwa [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring] at hk

/-- **Example 2.9** (label: `graph`, `Comb_Boundary_Cheeger_Inequality.tex`, lines 345–353,
violation of Theorem 2.7(2) without non-branching): for every $k \ge 19$, $h_1(G_k) = 2/3$ stays
bounded away from $0$ while $\lambda_1(G_k) \le 2/(k + 1) < 1/9 = h_1(G_k)^2 / (2(1 + 1))$, showing
the non-branching hypothesis in Theorem 2.7(2) cannot be removed. -/
theorem downSpectralGap_lt_cheeger_bound_barbellTree {k : ℕ} (hk : 19 ≤ k) :
    downSpectralGap (barbellTree k) 1 <
      (boundaryCheeger (barbellTree k) 1) ^ 2 / (2 * (1 + 1 : ℝ)) := by
  have h1 := boundaryCheeger_barbellTree_one (by omega : 1 ≤ k)
  have hlam := downSpectralGap_barbellTree_one_le (by omega : 1 ≤ k)
  have hk_real : (20 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast (by omega : 20 ≤ k + 1)
  have hlt : 2 / (k + 1 : ℝ) < (2 / 3 : ℝ) ^ 2 / (2 * (1 + 1 : ℝ)) := by
    have hpos : (0 : ℝ) < (k + 1 : ℝ) := by linarith
    rw [div_lt_div_iff₀ hpos (by norm_num)]; nlinarith
  rw [h1]; exact hlam.trans_lt hlt

end BarbellExample

end Papers.arxiv_1209_5091
