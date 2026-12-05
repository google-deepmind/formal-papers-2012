module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Cardona, Arnau Mir, Francesc
   Rossello, "The expected value under the Yule model of the squared path-difference distance",
   arXiv:1203.2503 (v1), https://arxiv.org/abs/1203.2503v1. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.PhylogeneticTree.YuleModel
public import Papers.arxiv_1203_2503.HarmonicIdentities

import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Recursive Decompositions and Yule Expectations of $S^{(2)}$ and $D^{(2)}$

This module formalizes the squared Sackin index $S^{(2)}(T) = \sum_{i} \delta_T(i)^2$ and the
total squared pairwise path distance $D^{(2)}(T) = \sum_{i < j} d_T(i, j)^2$ on binary tree
shapes and phylogenetic trees, proves their root-join recurrences (Lemma `rec` (1)–(2)), and
derives the exact closed-form expectations $\mathbb{E}_Y[S_n^{(2)}]$ (Proposition `EY:S2`) and
$\mathbb{E}_Y[D_n^{(2)}]$ (Theorem `EY:D2`) under the Yule model over both `ℚ` and `ℝ`. All
results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1203_2503

/-! ### 1. Squared Sackin Index $S^{(2)}$ -/

section SackinSqShape

private theorem sum_map_add_one_sq {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map fun x ↦ (f x + 1) ^ 2).sum =
      (l.map fun x ↦ f x ^ 2).sum + 2 * (l.map f).sum + l.length := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    ring

variable {α : Type*} [DecidableEq α]

/-- Squared Sackin index $S^{(2)}(t) = \sum_{a \in L(t)} \delta_t(a)^2$ of a binary tree shape. -/
@[expose] def sackinSqShape (t : BinaryTreeShape α) : ℕ :=
  (t.leafLabels.map (fun a ↦ t.leafDepth a ^ 2)).sum

/-- Definitional unfolding of `sackinSqShape`. -/
theorem sackinSqShape_def (t : BinaryTreeShape α) :
    sackinSqShape t = (t.leafLabels.map (fun a ↦ t.leafDepth a ^ 2)).sum :=
  rfl

@[simp, grind =]
theorem sackinSqShape_leaf (a : α) : sackinSqShape (.leaf a : BinaryTreeShape α) = 0 :=
  rfl

/-- Branch decomposition of `sackinSqShape` on a duplicate-free binary tree shape. -/
theorem sackinSqShape_branch {l r : BinaryTreeShape α}
    (hd : (.branch l r : BinaryTreeShape α).leafLabels.Nodup) :
    sackinSqShape (.branch l r) =
      sackinSqShape l + sackinSqShape r +
        2 * (l.sackinIndex + r.sackinIndex) + (l.numBranches + r.numBranches + 2) := by
  have hl : l.leafLabels.map (fun x ↦ (.branch l r : BinaryTreeShape α).leafDepth x ^ 2) =
      l.leafLabels.map (fun x ↦ (l.leafDepth x + 1) ^ 2) :=
    List.map_congr_left fun x hx ↦ by rw [BinaryTreeShape.leafDepth_branch_of_mem_left hx]
  have hr : r.leafLabels.map (fun x ↦ (.branch l r : BinaryTreeShape α).leafDepth x ^ 2) =
      r.leafLabels.map (fun x ↦ (r.leafDepth x + 1) ^ 2) :=
    List.map_congr_left fun x hx ↦ by rw [BinaryTreeShape.leafDepth_branch_of_mem_right hd hx]
  rw [sackinSqShape_def, BinaryTreeShape.leafLabels_branch, List.map_append, List.sum_append,
    hl, hr, sum_map_add_one_sq, sum_map_add_one_sq,
    BinaryTreeShape.length_leafLabels_eq_numBranches_add_one,
    BinaryTreeShape.length_leafLabels_eq_numBranches_add_one,
    ← sackinSqShape_def, ← sackinSqShape_def,
    ← BinaryTreeShape.sackinIndex_def, ← BinaryTreeShape.sackinIndex_def]
  ring

/-- Nonplanar-equivalent duplicate-free binary tree shapes have the same squared Sackin index. -/
theorem SameNonplanarTree.sackinSqShape_eq {t₁ t₂ : BinaryTreeShape α}
    (h : BinaryTreeShape.SameNonplanarTree t₁ t₂) (hd : t₁.leafLabels.Nodup) :
    sackinSqShape t₁ = sackinSqShape t₂ := by
  have hperm : (t₁.leafLabels.map fun a ↦ t₁.leafDepth a ^ 2).Perm
      (t₂.leafLabels.map fun a ↦ t₁.leafDepth a ^ 2) :=
    h.leafLabels_perm.map _
  have hcongr : (t₂.leafLabels.map fun a ↦ t₁.leafDepth a ^ 2) =
      (t₂.leafLabels.map fun a ↦ t₂.leafDepth a ^ 2) :=
    List.map_congr_left fun x hx ↦ by
      rw [h.leafDepth_eq hd (h.leafLabels_perm.mem_iff.mpr hx)]
  rw [sackinSqShape_def, sackinSqShape_def, hperm.sum_eq, hcongr]

end SackinSqShape

section SackinSqLinear

variable {α : Type*} [LinearOrder α]

/-- Branch decomposition of `sackinSqShape` on `symmBranch t₁ t₂`. -/
theorem sackinSqShape_symmBranch {t₁ t₂ : BinaryTreeShape α}
    (hd : (BinaryTreeShape.symmBranch t₁ t₂).leafLabels.Nodup) :
    sackinSqShape (BinaryTreeShape.symmBranch t₁ t₂) =
      sackinSqShape t₁ + sackinSqShape t₂ +
        2 * (t₁.sackinIndex + t₂.sackinIndex) + (t₁.numBranches + t₂.numBranches + 2) := by
  have hs := BinaryTreeShape.sameNonplanarTree_symmBranch t₁ t₂
  rw [SameNonplanarTree.sackinSqShape_eq hs hd,
    sackinSqShape_branch (hs.nodup_leafLabels_iff.mp hd)]

/-- Part (1) of Lemma `rec` on binary tree shapes: recursive formula for `sackinSqShape` under
`symmBranch`. -/
theorem rec_sackinSqShape {t₁ t₂ : BinaryTreeShape α}
    (hd : (BinaryTreeShape.symmBranch t₁ t₂).leafLabels.Nodup) :
    sackinSqShape (BinaryTreeShape.symmBranch t₁ t₂) =
      sackinSqShape t₁ + sackinSqShape t₂ +
        2 * (t₁.sackinIndex + t₂.sackinIndex) + (t₁.numBranches + t₂.numBranches + 2) :=
  sackinSqShape_symmBranch hd

end SackinSqLinear

/-- Injective leaf relabelling preserves `sackinSqShape`. -/
theorem sackinSqShape_mapLabels {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (t : BinaryTreeShape α) :
    sackinSqShape (t.mapLabels f) = sackinSqShape t := by
  simp [sackinSqShape_def, BinaryTreeShape.leafLabels_mapLabels, Function.comp_def,
    BinaryTreeShape.leafDepth_mapLabels hf]

/-- Squared Sackin index $S^{(2)}(T) = \sum_{i = 1}^{n + 1} \delta_T(i)^2$ of a phylogenetic
tree. -/
@[expose] def sackinSq {n : ℕ} (T : PhylogeneticTree n) : ℕ :=
  sackinSqShape T.val

/-- Definitional unfolding of `sackinSq`. -/
theorem sackinSq_def {n : ℕ} (T : PhylogeneticTree n) :
    sackinSq T = sackinSqShape T.val :=
  rfl

@[simp]
theorem sackinSq_zero (T : PhylogeneticTree 0) : sackinSq T = 0 := by
  rw [Subsingleton.elim T default, sackinSq_def, PhylogeneticTree.val_default_zero,
    sackinSqShape_leaf]

/-- Order-preserving subset relabelling preserves `sackinSq`. -/
theorem sackinSq_relabelToSub (S : Finset ℕ) {m : ℕ} (hS : S.card = m + 1)
    (T : PhylogeneticTree m) :
    sackinSqShape (PhylogeneticTree.relabelToSub S hS T).1 = sackinSq T := by
  rw [sackinSq_def, sackinSqShape_def, sackinSqShape_def, PhylogeneticTree.relabelToSub_apply_val,
    BinaryTreeShape.leafLabels_mapLabels, List.map_map]
  congr 1
  refine List.map_congr_left fun a ha ↦ ?_
  have hb := T.mem_leafLabels_iff.mp ha
  have h1 := PhylogeneticTree.leafDepth_relabelToSub_orderEmbOfFin S hS T ⟨a - 1, by omega⟩
  have ha1 : (a - 1) + 1 = a := by omega
  rw [PhylogeneticTree.relabelToSub_apply_val, PhylogeneticTree.leafDepth_def, ha1] at h1
  dsimp only [Function.comp_def]
  simp only [hb, and_self, ↓reduceDIte]
  rw [h1]

/-- Part (1) of Lemma `rec` on complementary subset-labelled phylogenetic trees. -/
theorem rec_sackinSq {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 (n + 2))
    (T₁ : PhylogeneticTree.SubPhylogeneticTree S)
    (T₂ : PhylogeneticTree.SubPhylogeneticTree (Finset.Icc 1 (n + 2) \ S)) :
    sackinSq (PhylogeneticTree.mk (BinaryTreeShape.symmBranch T₁.1 T₂.1)
      (PhylogeneticTree.isPhylogeneticTree_symmBranch_sub hS T₁ T₂)) =
      sackinSqShape T₁.1 + sackinSqShape T₂.1 +
        2 * (T₁.1.sackinIndex + T₂.1.sackinIndex) + (n + 2) := by
  have htree := PhylogeneticTree.isPhylogeneticTree_symmBranch_sub hS T₁ T₂
  have hnodup := htree.2.nodup_iff.mpr List.nodup_range'
  have hbr : (BinaryTreeShape.symmBranch T₁.1 T₂.1).numBranches = n + 1 :=
    (PhylogeneticTree.mk (BinaryTreeShape.symmBranch T₁.1 T₂.1) htree).numBranches_eq
  rw [BinaryTreeShape.numBranches_symmBranch] at hbr
  rw [sackinSq_def, PhylogeneticTree.val_mk, sackinSqShape_symmBranch hnodup]
  omega

/-! ### 2. Squared Pairwise Path Distance $D^{(2)}$ -/

section TotalLeafDistSq

private theorem sum_toFinset_eq_sackinIndex {α : Type*} [DecidableEq α]
    {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) :
    ∑ a ∈ t.leafLabels.toFinset, t.leafDepth a = t.sackinIndex := by
  rw [BinaryTreeShape.sackinIndex_def, ← List.sum_toFinset _ hd]

private theorem sum_toFinset_eq_sackinSqShape {α : Type*} [DecidableEq α]
    {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) :
    ∑ a ∈ t.leafLabels.toFinset, t.leafDepth a ^ 2 = sackinSqShape t := by
  rw [sackinSqShape_def, ← List.sum_toFinset _ hd]

private theorem cross_pair_sum_sq_eq {α : Type*} [LinearOrder α]
    (L R : Finset α) (hdisj : Disjoint L R) (f : α → α → ℕ) :
    (∑ a ∈ L, ∑ b ∈ R.filter (a < ·), f a b) +
      (∑ a ∈ R, ∑ b ∈ L.filter (a < ·), f b a) =
      ∑ a ∈ L, ∑ b ∈ R, f a b := by
  classical
  have hswap : ∑ a ∈ R, ∑ b ∈ L.filter (a < ·), f b a =
      ∑ a ∈ L, ∑ b ∈ R.filter (· < a), f a b := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hpart : R.filter (a < ·) ∪ R.filter (· < a) = R := by
    ext b
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨?_, fun hb ↦ ?_⟩
    · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
    · have hne : a ≠ b := fun heq ↦ Finset.disjoint_left.mp hdisj ha (heq ▸ hb)
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact Or.inl ⟨hb, hlt⟩
      · exact absurd heq hne
      · exact Or.inr ⟨hb, hgt⟩
  have hdisj' : Disjoint (R.filter (a < ·)) (R.filter (· < a)) :=
    Finset.disjoint_left.mpr fun b hb1 hb2 ↦ by
      simp only [Finset.mem_filter] at hb1 hb2
      exact lt_asymm hb1.2 hb2.2
  rw [← Finset.sum_union hdisj', hpart]

variable {α : Type*} [LinearOrder α]

/-- Total squared pairwise path distance
$D^{(2)}(t) = \sum_{a < b \in \mathrm{supp}(t)} d_t(a, b)^2$ of a binary tree shape. -/
@[expose] def totalLeafDistSqShape (t : BinaryTreeShape α) : ℕ :=
  ∑ a ∈ t.leafLabels.toFinset, ∑ b ∈ t.leafLabels.toFinset.filter (a < ·), t.leafDist a b ^ 2

/-- Definitional unfolding of `totalLeafDistSqShape`. -/
theorem totalLeafDistSqShape_def (t : BinaryTreeShape α) :
    totalLeafDistSqShape t =
      ∑ a ∈ t.leafLabels.toFinset,
        ∑ b ∈ t.leafLabels.toFinset.filter (a < ·), t.leafDist a b ^ 2 :=
  rfl

@[simp, grind =]
theorem totalLeafDistSqShape_leaf (a : α) :
    totalLeafDistSqShape (.leaf a : BinaryTreeShape α) = 0 := by
  simp [totalLeafDistSqShape_def]

/-- Branch decomposition of `totalLeafDistSqShape` on a duplicate-free binary tree shape. -/
theorem totalLeafDistSqShape_branch {l r : BinaryTreeShape α}
    (hd : (.branch l r : BinaryTreeShape α).leafLabels.Nodup) :
    totalLeafDistSqShape (.branch l r) =
      totalLeafDistSqShape l + totalLeafDistSqShape r +
        (r.numBranches + 1) * (sackinSqShape l + 4 * l.sackinIndex) +
        (l.numBranches + 1) * (sackinSqShape r + 4 * r.sackinIndex) +
        2 * l.sackinIndex * r.sackinIndex +
        4 * (l.numBranches + 1) * (r.numBranches + 1) := by
  rcases List.nodup_append.mp hd with ⟨hdl, hdr, hdisj_list⟩
  let L := l.leafLabels.toFinset
  let R := r.leafLabels.toFinset
  have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun a ha hb ↦
    hdisj_list a (List.mem_toFinset.mp ha) a (List.mem_toFinset.mp hb) rfl
  have hLcard : L.card = l.numBranches + 1 := by
    rw [List.toFinset_card_of_nodup hdl, BinaryTreeShape.length_leafLabels_eq_numBranches_add_one]
  have hRcard : R.card = r.numBranches + 1 := by
    rw [List.toFinset_card_of_nodup hdr, BinaryTreeShape.length_leafLabels_eq_numBranches_add_one]
  have hLR : (.branch l r : BinaryTreeShape α).leafLabels.toFinset = L ∪ R := by
    ext x
    simp [L, R]
  rw [totalLeafDistSqShape_def, hLR, Finset.sum_union hdisj]
  have hsumL : ∑ a ∈ L, ∑ b ∈ (L ∪ R).filter (a < ·),
      (.branch l r : BinaryTreeShape α).leafDist a b ^ 2 =
      totalLeafDistSqShape l +
        ∑ a ∈ L, ∑ b ∈ R.filter (a < ·), (l.leafDepth a + r.leafDepth b + 2) ^ 2 := by
    rw [totalLeafDistSqShape_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.filter_union, Finset.sum_union (hdisj.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))]
    congr 1
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [BinaryTreeShape.leafDist_branch_left_left
        (List.mem_toFinset.mp ha) (List.mem_toFinset.mp (Finset.mem_of_mem_filter b hb))]
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [BinaryTreeShape.leafDist_branch_left_right hd
        (List.mem_toFinset.mp ha) (List.mem_toFinset.mp (Finset.mem_of_mem_filter b hb))]
  have hsumR : ∑ a ∈ R, ∑ b ∈ (L ∪ R).filter (a < ·),
      (.branch l r : BinaryTreeShape α).leafDist a b ^ 2 =
      (∑ a ∈ R, ∑ b ∈ L.filter (a < ·), (l.leafDepth b + r.leafDepth a + 2) ^ 2) +
        totalLeafDistSqShape r := by
    rw [totalLeafDistSqShape_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.filter_union, Finset.sum_union (hdisj.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))]
    congr 1
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [BinaryTreeShape.leafDist_branch_right_left hd (List.mem_toFinset.mp ha)
        (List.mem_toFinset.mp (Finset.mem_of_mem_filter b hb))]
      congr 1
      omega
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [BinaryTreeShape.leafDist_branch_right_right hd
        (List.mem_toFinset.mp ha) (List.mem_toFinset.mp (Finset.mem_of_mem_filter b hb))]
  rw [hsumL, hsumR]
  have hcross := cross_pair_sum_sq_eq L R hdisj (fun a b ↦ (l.leafDepth a + r.leafDepth b + 2) ^ 2)
  have hcross_eval : ∑ a ∈ L, ∑ b ∈ R, (l.leafDepth a + r.leafDepth b + 2) ^ 2 =
      R.card * (sackinSqShape l + 4 * l.sackinIndex) +
        L.card * (sackinSqShape r + 4 * r.sackinIndex) +
        2 * l.sackinIndex * r.sackinIndex +
        4 * L.card * R.card := by
    have hexp : ∀ a b, (l.leafDepth a + r.leafDepth b + 2) ^ 2 =
        l.leafDepth a ^ 2 + r.leafDepth b ^ 2 + 2 * l.leafDepth a * r.leafDepth b +
          4 * l.leafDepth a + 4 * r.leafDepth b + 4 := fun _ _ ↦ by ring
    simp_rw [hexp]
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
      ← Finset.sum_mul]
    rw [sum_toFinset_eq_sackinIndex hdl, sum_toFinset_eq_sackinIndex hdr,
      sum_toFinset_eq_sackinSqShape hdl, sum_toFinset_eq_sackinSqShape hdr]
    ring
  rw [hLcard, hRcard] at hcross_eval
  linarith

/-- Nonplanar-equivalent duplicate-free binary tree shapes have the same squared pairwise path
distance. -/
theorem SameNonplanarTree.totalLeafDistSqShape_eq {t₁ t₂ : BinaryTreeShape α}
    (h : BinaryTreeShape.SameNonplanarTree t₁ t₂) (hd : t₁.leafLabels.Nodup) :
    totalLeafDistSqShape t₁ = totalLeafDistSqShape t₂ := by
  have hset : t₁.leafLabels.toFinset = t₂.leafLabels.toFinset := by
    ext x
    simp [h.leafLabels_perm.mem_iff]
  rw [totalLeafDistSqShape_def, totalLeafDistSqShape_def, ← hset]
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
  rw [h.leafDist_eq hd (List.mem_toFinset.mp ha)
    (List.mem_toFinset.mp (Finset.mem_of_mem_filter b hb))]

/-- Branch decomposition of `totalLeafDistSqShape` on `symmBranch t₁ t₂`. -/
theorem totalLeafDistSqShape_symmBranch {t₁ t₂ : BinaryTreeShape α}
    (hd : (BinaryTreeShape.symmBranch t₁ t₂).leafLabels.Nodup) :
    totalLeafDistSqShape (BinaryTreeShape.symmBranch t₁ t₂) =
      totalLeafDistSqShape t₁ + totalLeafDistSqShape t₂ +
        (t₂.numBranches + 1) * (sackinSqShape t₁ + 4 * t₁.sackinIndex) +
        (t₁.numBranches + 1) * (sackinSqShape t₂ + 4 * t₂.sackinIndex) +
        2 * t₁.sackinIndex * t₂.sackinIndex +
        4 * (t₁.numBranches + 1) * (t₂.numBranches + 1) := by
  have hs := BinaryTreeShape.sameNonplanarTree_symmBranch t₁ t₂
  rw [SameNonplanarTree.totalLeafDistSqShape_eq hs hd,
    totalLeafDistSqShape_branch (hs.nodup_leafLabels_iff.mp hd)]

/-- Part (2) of Lemma `rec` on binary tree shapes: recursive formula for `totalLeafDistSqShape`
under `symmBranch`. -/
theorem rec_totalLeafDistSqShape {t₁ t₂ : BinaryTreeShape α}
    (hd : (BinaryTreeShape.symmBranch t₁ t₂).leafLabels.Nodup) :
    totalLeafDistSqShape (BinaryTreeShape.symmBranch t₁ t₂) =
      totalLeafDistSqShape t₁ + totalLeafDistSqShape t₂ +
        (t₂.numBranches + 1) * (sackinSqShape t₁ + 4 * t₁.sackinIndex) +
        (t₁.numBranches + 1) * (sackinSqShape t₂ + 4 * t₂.sackinIndex) +
        2 * t₁.sackinIndex * t₂.sackinIndex +
        4 * (t₁.numBranches + 1) * (t₂.numBranches + 1) :=
  totalLeafDistSqShape_symmBranch hd

end TotalLeafDistSq

/-- Strictly monotone leaf relabelling preserves `totalLeafDistSqShape`. -/
theorem totalLeafDistSqShape_mapLabels {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (t : BinaryTreeShape α) :
    totalLeafDistSqShape (t.mapLabels f) = totalLeafDistSqShape t := by
  have hset : (t.mapLabels f).leafLabels.toFinset = t.leafLabels.toFinset.image f := by
    ext y
    simp [BinaryTreeShape.leafLabels_mapLabels]
  rw [totalLeafDistSqShape_def, totalLeafDistSqShape_def, hset,
    Finset.sum_image (fun _ _ _ _ h ↦ hf.injective h)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hfilt : (t.leafLabels.toFinset.image f).filter (f a < ·) =
      (t.leafLabels.toFinset.filter (a < ·)).image f := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨b, hb, rfl⟩, hlt⟩
      exact ⟨b, ⟨hb, hf.lt_iff_lt.mp hlt⟩, rfl⟩
    · rintro ⟨b, ⟨hb, hlt⟩, rfl⟩
      exact ⟨⟨b, hb, rfl⟩, hf hlt⟩
  rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ hf.injective h)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [BinaryTreeShape.leafDist_mapLabels hf.injective]

/-- Total squared pairwise path distance
$D^{(2)}(T) = \sum_{1 \le i < j \le n + 1} d_T(i, j)^2$ of a phylogenetic tree. -/
@[expose] def totalLeafDistSq {n : ℕ} (T : PhylogeneticTree n) : ℕ :=
  totalLeafDistSqShape T.val

/-- Definitional unfolding of `totalLeafDistSq`. -/
theorem totalLeafDistSq_def {n : ℕ} (T : PhylogeneticTree n) :
    totalLeafDistSq T = totalLeafDistSqShape T.val :=
  rfl

@[simp]
theorem totalLeafDistSq_zero (T : PhylogeneticTree 0) : totalLeafDistSq T = 0 := by
  rw [Subsingleton.elim T default, totalLeafDistSq_def, PhylogeneticTree.val_default_zero,
    totalLeafDistSqShape_leaf]

/-- Order-preserving subset relabelling preserves `totalLeafDistSq`. -/
theorem totalLeafDistSq_relabelToSub (S : Finset ℕ) {m : ℕ} (hS : S.card = m + 1)
    (T : PhylogeneticTree m) :
    totalLeafDistSqShape (PhylogeneticTree.relabelToSub S hS T).1 = totalLeafDistSq T := by
  have hset : (PhylogeneticTree.relabelToSub S hS T).1.leafLabels.toFinset = S :=
    (PhylogeneticTree.relabelToSub S hS T).2.2.2
  rw [totalLeafDistSq_def, totalLeafDistSqShape_def, totalLeafDistSqShape_def, hset,
    T.toFinset_leafLabels]
  refine (Finset.sum_bij
    (fun a ha ↦ S.orderEmbOfFin hS ⟨a - 1, by have := Finset.mem_Icc.mp ha; omega⟩)
    (fun _ _ ↦ S.orderEmbOfFin_mem hS _)
    (fun a₁ ha₁ a₂ ha₂ heq ↦ by
      have h1 := Fin.ext_iff.mp ((S.orderEmbOfFin hS).injective heq)
      have ha₁' := Finset.mem_Icc.mp ha₁
      have ha₂' := Finset.mem_Icc.mp ha₂
      dsimp only at h1
      omega)
    (fun y hy ↦ by
      let i : Fin (m + 1) := (S.orderIsoOfFin hS).symm ⟨y, hy⟩
      refine ⟨(i : ℕ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have hi : (⟨(i : ℕ) + 1 - 1, by omega⟩ : Fin (m + 1)) = i := by ext; simp
      rw [hi, ← S.coe_orderIsoOfFin_apply hS i]
      simp [i])
    (fun a ha ↦ ?_)).symm
  have ha' := Finset.mem_Icc.mp ha
  refine Finset.sum_bij
    (fun b hb ↦ S.orderEmbOfFin hS
      ⟨b - 1, by have := Finset.mem_Icc.mp (Finset.mem_of_mem_filter b hb); omega⟩)
    (fun b hb ↦ by
      rcases Finset.mem_filter.mp hb with ⟨hbIcc, hab⟩
      have hb' := Finset.mem_Icc.mp hbIcc
      refine Finset.mem_filter.mpr ⟨S.orderEmbOfFin_mem hS _, ?_⟩
      exact (S.orderEmbOfFin hS).strictMono (Fin.mk_lt_mk.mpr (by omega)))
    (fun b₁ hb₁ b₂ hb₂ heq ↦ by
      have h1 := Fin.ext_iff.mp ((S.orderEmbOfFin hS).injective heq)
      have hb₁' := Finset.mem_Icc.mp (Finset.mem_of_mem_filter b₁ hb₁)
      have hb₂' := Finset.mem_Icc.mp (Finset.mem_of_mem_filter b₂ hb₂)
      dsimp only at h1
      omega)
    (fun y hy ↦ by
      rcases Finset.mem_filter.mp hy with ⟨hyS, hlt⟩
      let i : Fin (m + 1) := (S.orderIsoOfFin hS).symm ⟨y, hyS⟩
      have hi_eq : S.orderEmbOfFin hS i = y := by
        rw [← S.coe_orderIsoOfFin_apply hS i]
        simp [i]
      have hlt_i : ⟨a - 1, by omega⟩ < i := by
        rw [← (S.orderEmbOfFin hS).lt_iff_lt, hi_eq]
        exact hlt
      refine ⟨(i : ℕ) + 1, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by
          have : a - 1 < (i : ℕ) := Fin.mk_lt_mk.mp hlt_i
          omega⟩, ?_⟩
      have hi : (⟨(i : ℕ) + 1 - 1, by omega⟩ : Fin (m + 1)) = i := by ext; simp
      rw [hi]
      exact hi_eq)
    (fun b hb ↦ by
      have hb' := Finset.mem_Icc.mp (Finset.mem_of_mem_filter b hb)
      have ha1 : (a - 1) + 1 = a := by omega
      have hb1 : (b - 1) + 1 = b := by omega
      have hd := PhylogeneticTree.leafDist_relabelToSub_orderEmbOfFin S hS T
        ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩
      rw [PhylogeneticTree.leafDist_def, ha1, hb1] at hd
      rw [hd])

/-- Part (2) of Lemma `rec` on complementary subset-labelled phylogenetic trees. -/
theorem rec_totalLeafDistSq {n k : ℕ} (hk : k ∈ Finset.Icc 1 (n + 1))
    {S : Finset ℕ} (hS : S ∈ (Finset.Icc 1 (n + 2)).powersetCard k)
    (T₁ : PhylogeneticTree.SubPhylogeneticTree S)
    (T₂ : PhylogeneticTree.SubPhylogeneticTree (Finset.Icc 1 (n + 2) \ S)) :
    totalLeafDistSq (PhylogeneticTree.mk (BinaryTreeShape.symmBranch T₁.1 T₂.1)
      (PhylogeneticTree.isPhylogeneticTree_symmBranch_sub
        (Finset.mem_powersetCard.mp hS).1 T₁ T₂)) =
      totalLeafDistSqShape T₁.1 + totalLeafDistSqShape T₂.1 +
        (n + 2 - k) * (sackinSqShape T₁.1 + 4 * T₁.1.sackinIndex) +
        k * (sackinSqShape T₂.1 + 4 * T₂.1.sackinIndex) +
        2 * T₁.1.sackinIndex * T₂.1.sackinIndex +
        4 * k * (n + 2 - k) := by
  have hk' := Finset.mem_Icc.mp hk
  have htree := PhylogeneticTree.isPhylogeneticTree_symmBranch_sub
    (Finset.mem_powersetCard.mp hS).1 T₁ T₂
  have hnodup := htree.2.nodup_iff.mpr List.nodup_range'
  have hL := PhylogeneticTree.card_sub_eq_pred_add_one hk hS
  have hR := PhylogeneticTree.card_sdiff_sub_eq_pred_add_one hk hS
  have hb₁ : T₁.1.numBranches = k - 1 := by
    have h := PhylogeneticTree.numBranches_relabelToSub S hL
      ((PhylogeneticTree.relabelToSub S hL).symm T₁)
    rwa [Equiv.apply_symm_apply] at h
  have hb₂ : T₂.1.numBranches = n + 1 - k := by
    have h := PhylogeneticTree.numBranches_relabelToSub (Finset.Icc 1 (n + 2) \ S) hR
      ((PhylogeneticTree.relabelToSub (Finset.Icc 1 (n + 2) \ S) hR).symm T₂)
    rwa [Equiv.apply_symm_apply] at h
  have hk1 : (k - 1) + 1 = k := by omega
  have hk2 : (n + 1 - k) + 1 = n + 2 - k := by omega
  rw [totalLeafDistSq_def, PhylogeneticTree.val_mk, totalLeafDistSqShape_symmBranch hnodup,
    hb₁, hb₂, hk1, hk2]

/-! ### 3. Private Yule Summation Helpers -/

section YuleHelpers

private theorem sum_yule_prod_left {m₁ m₂ : ℕ} (f : PhylogeneticTree m₁ → ℚ) :
    ∑ T₁ : PhylogeneticTree m₁, ∑ T₂ : PhylogeneticTree m₂,
      f T₁ * T₁.yuleProb * T₂.yuleProb =
      ∑ T₁ : PhylogeneticTree m₁, f T₁ * T₁.yuleProb := by
  simp_rw [← Finset.mul_sum, PhylogeneticTree.sum_yuleProb_eq_one, mul_one]

private theorem sum_yule_prod_right {m₁ m₂ : ℕ} (g : PhylogeneticTree m₂ → ℚ) :
    ∑ T₁ : PhylogeneticTree m₁, ∑ T₂ : PhylogeneticTree m₂,
      g T₂ * T₁.yuleProb * T₂.yuleProb =
      ∑ T₂ : PhylogeneticTree m₂, g T₂ * T₂.yuleProb := by
  have hswap : ∀ (T₁ : PhylogeneticTree m₁) (T₂ : PhylogeneticTree m₂),
      g T₂ * T₁.yuleProb * T₂.yuleProb = T₁.yuleProb * (g T₂ * T₂.yuleProb) :=
    fun _ _ ↦ by ring
  simp_rw [hswap, ← Finset.mul_sum, ← Finset.sum_mul,
    PhylogeneticTree.sum_yuleProb_eq_one, one_mul]

private theorem sum_yule_prod_pair {m₁ m₂ : ℕ}
    (f : PhylogeneticTree m₁ → ℚ) (g : PhylogeneticTree m₂ → ℚ) :
    ∑ T₁ : PhylogeneticTree m₁, ∑ T₂ : PhylogeneticTree m₂,
      (f T₁ * g T₂) * T₁.yuleProb * T₂.yuleProb =
      (∑ T₁ : PhylogeneticTree m₁, f T₁ * T₁.yuleProb) *
        (∑ T₂ : PhylogeneticTree m₂, g T₂ * T₂.yuleProb) := by
  have hrew : ∀ (T₁ : PhylogeneticTree m₁) (T₂ : PhylogeneticTree m₂),
      (f T₁ * g T₂) * T₁.yuleProb * T₂.yuleProb =
        (f T₁ * T₁.yuleProb) * (g T₂ * T₂.yuleProb) := fun _ _ ↦ by ring
  simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul]

private theorem sum_yule_prod_const {m₁ m₂ : ℕ} (c : ℚ) :
    ∑ T₁ : PhylogeneticTree m₁, ∑ T₂ : PhylogeneticTree m₂,
      c * T₁.yuleProb * T₂.yuleProb = c := by
  rw [sum_yule_prod_left, ← Finset.mul_sum, PhylogeneticTree.sum_yuleProb_eq_one, mul_one]

private theorem sum_Icc_symm_pair (N : ℕ) (f : ℕ → ℚ) :
    ∑ k ∈ Finset.Icc 1 N, (f k + f (N + 1 - k)) = 2 * ∑ k ∈ Finset.Icc 1 N, f k := by
  rw [Finset.sum_add_distrib, two_mul]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ N + 1 - k)
    (fun _ hk ↦ by
      have := Finset.mem_Icc.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ ha _ hb heq ↦ by
      have := Finset.mem_Icc.mp ha
      have := Finset.mem_Icc.mp hb
      omega)
    (fun y hy ↦ by
      have := Finset.mem_Icc.mp hy
      exact ⟨N + 1 - y, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun _ _ ↦ rfl)

private theorem sum_Icc_symm_ref (N : ℕ) (f : ℕ → ℚ) :
    ∑ k ∈ Finset.Icc 1 N, f (N + 1 - k) = ∑ k ∈ Finset.Icc 1 N, f k := by
  have h := sum_Icc_symm_pair N f
  rw [Finset.sum_add_distrib, two_mul] at h
  linarith

private theorem sum_Icc_one_succ_rat (f : ℕ → ℚ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 (m + 1), f k = (∑ k ∈ Finset.Icc 1 m, f k) + f (m + 1) := by
  have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : m + 1 ∉ Finset.Icc 1 m := by
    simp only [Finset.mem_Icc]
    omega
  rw [hins, Finset.sum_insert hnot, add_comm]

private theorem sum_Icc_id_rat (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℚ) = (N : ℚ) * ((N : ℚ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_one_succ_rat, ih]
    push_cast
    ring

private theorem sum_Icc_sq_rat (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℚ) ^ 2 = (N : ℚ) * ((N : ℚ) + 1) * (2 * (N : ℚ) + 1) / 6 := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_one_succ_rat, ih]
    push_cast
    ring

private theorem expectedSackin_eval (m : ℕ) :
    (∑ T : PhylogeneticTree m, (T.sackinIndex : ℚ) * T.yuleProb) =
      2 * ((m + 1 : ℚ)) * (harmonic (m + 1) - 1) :=
  PhylogeneticTree.expectedSackinIndex m

end YuleHelpers

/-! ### 4. Expected Value of $S_n^{(2)}$ under the Yule Model (Proposition `EY:S2`) -/

/-- Expected squared Sackin index $\mathbb{E}_Y[S_{n+1}^{(2)}]$ on phylogenetic trees with
$N = n + 1$ leaves under the Yule distribution. -/
@[expose] def expectedSackinSq (n : ℕ) : ℚ :=
  ∑ T : PhylogeneticTree n, (sackinSq T : ℚ) * T.yuleProb

/-- Definitional unfolding of `expectedSackinSq`. -/
theorem expectedSackinSq_def (n : ℕ) :
    expectedSackinSq n = ∑ T : PhylogeneticTree n, (sackinSq T : ℚ) * T.yuleProb :=
  rfl

@[simp]
theorem expectedSackinSq_zero : expectedSackinSq 0 = 0 := by
  rw [expectedSackinSq_def, Finset.univ_unique, Finset.sum_singleton,
    PhylogeneticTree.yuleProb_zero, sackinSq_zero]
  norm_num

private theorem expectedSackinSq_succ_split (m : ℕ) :
    ((m + 1 : ℚ)) * expectedSackinSq (m + 1) =
      2 * ∑ k ∈ Finset.Icc 1 (m + 1), expectedSackinSq (k - 1) +
        4 * ∑ k ∈ Finset.Icc 1 (m + 1), 2 * (k : ℚ) * (harmonic k - 1) +
        ((m + 1 : ℚ)) * ((m + 2 : ℚ)) := by
  have hsplit := PhylogeneticTree.sum_yuleProb_mul_split (n := m)
    (fun T ↦ (sackinSq T : ℚ))
    (fun k _ T₁ T₂ ↦
      (sackinSq T₁ : ℚ) + (sackinSq T₂ : ℚ) +
        2 * ((T₁.sackinIndex : ℚ) + (T₂.sackinIndex : ℚ)) + ((m + 2 : ℚ)))
    (fun k hk S hS T₁ T₂ ↦ by
      rw [rec_sackinSq (Finset.mem_powersetCard.mp hS).1,
        sackinSq_relabelToSub, sackinSq_relabelToSub,
        PhylogeneticTree.sackinIndex_relabelToSub, PhylogeneticTree.sackinIndex_relabelToSub,
        ← PhylogeneticTree.sackinIndex_def, ← PhylogeneticTree.sackinIndex_def]
      push_cast
      ring)
  rw [expectedSackinSq_def, hsplit,
    Finset.sum_attach (Finset.Icc 1 (m + 1)) (fun k ↦
      ∑ T₁ : PhylogeneticTree (k - 1), ∑ T₂ : PhylogeneticTree (m + 1 - k),
        ((sackinSq T₁ : ℚ) + (sackinSq T₂ : ℚ) +
          2 * ((T₁.sackinIndex : ℚ) + (T₂.sackinIndex : ℚ)) + ((m + 2 : ℚ))) *
          T₁.yuleProb * T₂.yuleProb)]
  have hne : ((m + 1 : ℚ)) ≠ 0 := by positivity
  rw [mul_inv_cancel_left₀ hne]
  have hinner : ∀ k ∈ Finset.Icc 1 (m + 1),
      (∑ T₁ : PhylogeneticTree (k - 1), ∑ T₂ : PhylogeneticTree (m + 1 - k),
        ((sackinSq T₁ : ℚ) + (sackinSq T₂ : ℚ) +
          2 * ((T₁.sackinIndex : ℚ) + (T₂.sackinIndex : ℚ)) + ((m + 2 : ℚ))) *
          T₁.yuleProb * T₂.yuleProb) =
      (expectedSackinSq (k - 1) + 4 * (k : ℚ) * (harmonic k - 1)) +
      (expectedSackinSq (m + 1 - k) +
        4 * ((m + 2 - k : ℕ) : ℚ) * (harmonic (m + 2 - k) - 1)) +
      ((m + 2 : ℚ)) := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hk1 : k - 1 + 1 = k := by omega
    have hk2 : m + 1 - k + 1 = m + 2 - k := by omega
    have hcast1 : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by exact_mod_cast hk1
    have hcast2 : ((m + 1 - k : ℕ) : ℚ) + 1 = ((m + 2 - k : ℕ) : ℚ) := by
      exact_mod_cast hk2
    have hrew : ∀ (T₁ : PhylogeneticTree (k - 1)) (T₂ : PhylogeneticTree (m + 1 - k)),
        ((sackinSq T₁ : ℚ) + (sackinSq T₂ : ℚ) +
          2 * ((T₁.sackinIndex : ℚ) + (T₂.sackinIndex : ℚ)) + ((m + 2 : ℚ))) *
          T₁.yuleProb * T₂.yuleProb =
        (sackinSq T₁ : ℚ) * T₁.yuleProb * T₂.yuleProb +
          (sackinSq T₂ : ℚ) * T₁.yuleProb * T₂.yuleProb +
          (2 * ((T₁.sackinIndex : ℚ) * T₁.yuleProb)) * T₂.yuleProb +
          (2 * ((T₂.sackinIndex : ℚ) * T₂.yuleProb)) * T₁.yuleProb +
          ((m + 2 : ℚ)) * T₁.yuleProb * T₂.yuleProb := fun _ _ ↦ by ring
    simp_rw [hrew, Finset.sum_add_distrib]
    have h3 : ∑ T₁ : PhylogeneticTree (k - 1), ∑ T₂ : PhylogeneticTree (m + 1 - k),
        (2 * ((T₁.sackinIndex : ℚ) * T₁.yuleProb)) * T₂.yuleProb =
        2 * ∑ T₁ : PhylogeneticTree (k - 1), (T₁.sackinIndex : ℚ) * T₁.yuleProb := by
      simp_rw [← Finset.mul_sum, PhylogeneticTree.sum_yuleProb_eq_one, mul_one, ← Finset.mul_sum]
    have h4 : ∑ T₁ : PhylogeneticTree (k - 1), ∑ T₂ : PhylogeneticTree (m + 1 - k),
        (2 * ((T₂.sackinIndex : ℚ) * T₂.yuleProb)) * T₁.yuleProb =
        2 * ∑ T₂ : PhylogeneticTree (m + 1 - k), (T₂.sackinIndex : ℚ) * T₂.yuleProb := by
      have hs : ∀ (T₁ : PhylogeneticTree (k - 1)) (T₂ : PhylogeneticTree (m + 1 - k)),
          (2 * ((T₂.sackinIndex : ℚ) * T₂.yuleProb)) * T₁.yuleProb =
            T₁.yuleProb * (2 * ((T₂.sackinIndex : ℚ) * T₂.yuleProb)) := fun _ _ ↦ by ring
      simp_rw [hs, ← Finset.mul_sum, ← Finset.sum_mul,
        PhylogeneticTree.sum_yuleProb_eq_one, one_mul]
    rw [sum_yule_prod_left, sum_yule_prod_right, h3, h4, sum_yule_prod_const,
      expectedSackin_eval (k - 1), expectedSackin_eval (m + 1 - k),
      ← expectedSackinSq_def, ← expectedSackinSq_def]
    rw [hk1, hk2, hcast1, hcast2]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
  have hsym : ∑ k ∈ Finset.Icc 1 (m + 1),
      ((expectedSackinSq (k - 1) + 4 * (k : ℚ) * (harmonic k - 1)) +
      (expectedSackinSq (m + 1 - k) +
        4 * ((m + 2 - k : ℕ) : ℚ) * (harmonic (m + 2 - k) - 1))) =
      2 * ∑ k ∈ Finset.Icc 1 (m + 1),
        (expectedSackinSq (k - 1) + 4 * (k : ℚ) * (harmonic k - 1)) := by
    have hs := sum_Icc_symm_pair (m + 1) (fun k ↦
      expectedSackinSq (k - 1) + 4 * (k : ℚ) * (harmonic k - 1))
    rw [← hs]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    have hidx : m + 1 + 1 - k - 1 = m + 1 - k := by omega
    have hidx' : m + 1 + 1 - k = m + 2 - k := by omega
    rw [hidx, hidx']
  have hconst : ∑ _k ∈ Finset.Icc 1 (m + 1), ((m + 2 : ℚ)) =
      ((m + 1 : ℚ)) * ((m + 2 : ℚ)) := by
    rw [Finset.sum_const, Nat.card_Icc]
    have hsub : m + 1 + 1 - 1 = m + 1 := by omega
    rw [hsub, nsmul_eq_mul]
    push_cast
    ring
  rw [hsym, Finset.sum_add_distrib, mul_add, hconst]
  have h4 : 2 * ∑ k ∈ Finset.Icc 1 (m + 1), 4 * (k : ℚ) * (harmonic k - 1) =
      4 * ∑ k ∈ Finset.Icc 1 (m + 1), 2 * (k : ℚ) * (harmonic k - 1) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h4]

private theorem expectedSackinSq_step (m : ℕ) :
    expectedSackinSq (m + 1) / ((m + 2 : ℚ)) =
      expectedSackinSq m / ((m + 1 : ℚ)) +
        8 * harmonic (m + 1) / ((m + 2 : ℚ)) - 6 / ((m + 2 : ℚ)) := by
  cases m with
  | zero =>
    have h0 := expectedSackinSq_succ_split 0
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, expectedSackinSq_zero,
      Nat.cast_one, harmonic_succ, harmonic_zero] at h0
    norm_num at h0
    simp only [expectedSackinSq_zero, harmonic_succ, harmonic_zero]
    linarith
  | succ r =>
    have h1 := expectedSackinSq_succ_split (r + 1)
    have h0 := expectedSackinSq_succ_split r
    rw [sum_Icc_one_succ_rat (fun k ↦ expectedSackinSq (k - 1)) (r + 1),
      sum_Icc_one_succ_rat (fun k ↦ 2 * (k : ℚ) * (harmonic k - 1)) (r + 1)] at h1
    have hr1 : r + 1 + 1 = r + 2 := by omega
    have hr21 : r + 2 - 1 = r + 1 := by omega
    rw [hr1, hr21] at h1
    have hdiff : ((r : ℚ) + 2) * expectedSackinSq (r + 2) =
        ((r : ℚ) + 3) * expectedSackinSq (r + 1) +
          8 * ((r : ℚ) + 2) * harmonic (r + 2) - 6 * ((r : ℚ) + 2) := by
      push_cast at h0 h1
      linarith
    have hne2 : ((r : ℚ) + 2) ≠ 0 := by positivity
    have hne3 : ((r : ℚ) + 3) ≠ 0 := by positivity
    rw [hr1]
    push_cast
    have hdiv_lhs : expectedSackinSq (r + 2) / ((r : ℚ) + 1 + 2) =
        (((r : ℚ) + 2) * expectedSackinSq (r + 2)) /
          (((r : ℚ) + 2) * ((r : ℚ) + 3)) := by
      field_simp [hne2, hne3]
      ring
    rw [hdiv_lhs, hdiff]
    field_simp [hne2, hne3]
    ring

/-- Proposition `EY:S2`: under the Yule model on $N = n + 1$ leaves,
$\mathbb{E}_Y[S_N^{(2)}] = 4 N (H_N^2 - H_N^{(2)}) - 6 N (H_N - 1)$. -/
theorem expectedSackinSq_eq (n : ℕ) :
    expectedSackinSq n =
      4 * ((n + 1 : ℚ)) * (harmonic (n + 1) ^ 2 - harmonicSq (n + 1)) -
        6 * ((n + 1 : ℚ)) * (harmonic (n + 1) - 1) := by
  induction n with
  | zero =>
    simp [expectedSackinSq_zero]
  | succ m ih =>
    have hstep := expectedSackinSq_step m
    have hne1 : ((m + 1 : ℚ)) ≠ 0 := by positivity
    have hne2 : ((m + 2 : ℚ)) ≠ 0 := by positivity
    have hdiv : expectedSackinSq m / ((m + 1 : ℚ)) =
        4 * (harmonic (m + 1) ^ 2 - harmonicSq (m + 1)) - 6 * (harmonic (m + 1) - 1) := by
      rw [ih]
      field_simp [hne1]
    rw [hdiv] at hstep
    push_cast at hstep ⊢
    have hmul : expectedSackinSq (m + 1) =
        ((m : ℚ) + 2) * (expectedSackinSq (m + 1) / ((m : ℚ) + 2)) := by
      field_simp [hne2]
    rw [hmul, hstep, harmonic_succ (m + 1), harmonicSq_succ (m + 1)]
    push_cast
    field_simp [hne2]
    ring

/-- `ℝ`-cast corollary of Proposition `EY:S2`. -/
theorem expectedSackinSq_real_eq (n : ℕ) :
    (expectedSackinSq n : ℝ) =
      4 * ((n + 1 : ℝ)) * (harmonicReal (n + 1) ^ 2 - harmonicSqReal (n + 1)) -
        6 * ((n + 1 : ℝ)) * (harmonicReal (n + 1) - 1) := by
  have h := congrArg (Rat.cast (K := ℝ)) (expectedSackinSq_eq n)
  simpa [harmonicReal_apply, harmonicSqReal_apply] using h

/-! ### 5. Expected Value of $D_n^{(2)}$ under the Yule Model (Theorem `EY:D2`) -/

/-- Expected total squared pairwise path distance $\mathbb{E}_Y[D_{n+1}^{(2)}]$ on phylogenetic
trees with $N = n + 1$ leaves under the Yule distribution. -/
@[expose] def expectedTotalLeafDistSq (n : ℕ) : ℚ :=
  ∑ T : PhylogeneticTree n, (totalLeafDistSq T : ℚ) * T.yuleProb

/-- Definitional unfolding of `expectedTotalLeafDistSq`. -/
theorem expectedTotalLeafDistSq_def (n : ℕ) :
    expectedTotalLeafDistSq n =
      ∑ T : PhylogeneticTree n, (totalLeafDistSq T : ℚ) * T.yuleProb :=
  rfl

@[simp]
theorem expectedTotalLeafDistSq_zero : expectedTotalLeafDistSq 0 = 0 := by
  rw [expectedTotalLeafDistSq_def, Finset.univ_unique, Finset.sum_singleton,
    PhylogeneticTree.yuleProb_zero, totalLeafDistSq_zero]
  norm_num

private theorem expectedTotalLeafDistSq_succ_split (m : ℕ) :
    ((m + 1 : ℚ)) * expectedTotalLeafDistSq (m + 1) =
      2 * ∑ k ∈ Finset.Icc 1 (m + 1),
        (expectedTotalLeafDistSq (k - 1) +
          (2 * (k : ℚ) * (harmonic k - 1)) *
            (2 * ((m + 2 - k : ℕ) : ℚ) * (harmonic (m + 2 - k) - 1)) +
          ((m + 2 - k : ℕ) : ℚ) * expectedSackinSq (k - 1) +
          4 * ((m + 2 - k : ℕ) : ℚ) * (2 * (k : ℚ) * (harmonic k - 1))) +
      (2 / 3 : ℚ) * ((m + 1 : ℚ)) * ((m + 2 : ℚ)) * ((m + 3 : ℚ)) := by
  have hsplit := PhylogeneticTree.sum_yuleProb_mul_split (n := m)
    (fun T ↦ (totalLeafDistSq T : ℚ))
    (fun k _ T₁ T₂ ↦
      (totalLeafDistSq T₁ : ℚ) + (totalLeafDistSq T₂ : ℚ) +
        ((m + 2 - k : ℕ) : ℚ) * ((sackinSq T₁ : ℚ) + 4 * (T₁.sackinIndex : ℚ)) +
        (k : ℚ) * ((sackinSq T₂ : ℚ) + 4 * (T₂.sackinIndex : ℚ)) +
        2 * (T₁.sackinIndex : ℚ) * (T₂.sackinIndex : ℚ) +
        4 * (k : ℚ) * ((m + 2 - k : ℕ) : ℚ))
    (fun k hk S hS T₁ T₂ ↦ by
      rw [rec_totalLeafDistSq hk hS,
        totalLeafDistSq_relabelToSub, totalLeafDistSq_relabelToSub,
        sackinSq_relabelToSub, sackinSq_relabelToSub,
        PhylogeneticTree.sackinIndex_relabelToSub, PhylogeneticTree.sackinIndex_relabelToSub,
        ← PhylogeneticTree.sackinIndex_def, ← PhylogeneticTree.sackinIndex_def]
      push_cast
      ring)
  rw [expectedTotalLeafDistSq_def, hsplit,
    Finset.sum_attach (Finset.Icc 1 (m + 1)) (fun k ↦
      ∑ T₁ : PhylogeneticTree (k - 1), ∑ T₂ : PhylogeneticTree (m + 1 - k),
        ((totalLeafDistSq T₁ : ℚ) + (totalLeafDistSq T₂ : ℚ) +
          ((m + 2 - k : ℕ) : ℚ) * ((sackinSq T₁ : ℚ) + 4 * (T₁.sackinIndex : ℚ)) +
          (k : ℚ) * ((sackinSq T₂ : ℚ) + 4 * (T₂.sackinIndex : ℚ)) +
          2 * (T₁.sackinIndex : ℚ) * (T₂.sackinIndex : ℚ) +
          4 * (k : ℚ) * ((m + 2 - k : ℕ) : ℚ)) *
          T₁.yuleProb * T₂.yuleProb)]
  have hne : ((m + 1 : ℚ)) ≠ 0 := by positivity
  rw [mul_inv_cancel_left₀ hne]
  let g : ℕ → ℚ := fun k ↦
    expectedTotalLeafDistSq (k - 1) +
      (2 * (k : ℚ) * (harmonic k - 1)) *
        (2 * ((m + 2 - k : ℕ) : ℚ) * (harmonic (m + 2 - k) - 1)) +
      ((m + 2 - k : ℕ) : ℚ) * expectedSackinSq (k - 1) +
      4 * ((m + 2 - k : ℕ) : ℚ) * (2 * (k : ℚ) * (harmonic k - 1))
  have hinner : ∀ k ∈ Finset.Icc 1 (m + 1),
      (∑ T₁ : PhylogeneticTree (k - 1), ∑ T₂ : PhylogeneticTree (m + 1 - k),
        ((totalLeafDistSq T₁ : ℚ) + (totalLeafDistSq T₂ : ℚ) +
          ((m + 2 - k : ℕ) : ℚ) * ((sackinSq T₁ : ℚ) + 4 * (T₁.sackinIndex : ℚ)) +
          (k : ℚ) * ((sackinSq T₂ : ℚ) + 4 * (T₂.sackinIndex : ℚ)) +
          2 * (T₁.sackinIndex : ℚ) * (T₂.sackinIndex : ℚ) +
          4 * (k : ℚ) * ((m + 2 - k : ℕ) : ℚ)) *
          T₁.yuleProb * T₂.yuleProb) =
      g k + g (m + 2 - k) + 4 * (k : ℚ) * ((m + 2 - k : ℕ) : ℚ) := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hk1 : k - 1 + 1 = k := by omega
    have hk2 : m + 1 - k + 1 = m + 2 - k := by omega
    have hcast1 : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by exact_mod_cast hk1
    have hcast2 : ((m + 1 - k : ℕ) : ℚ) + 1 = ((m + 2 - k : ℕ) : ℚ) := by
      exact_mod_cast hk2
    have hrew : ∀ (T₁ : PhylogeneticTree (k - 1)) (T₂ : PhylogeneticTree (m + 1 - k)),
        ((totalLeafDistSq T₁ : ℚ) + (totalLeafDistSq T₂ : ℚ) +
          ((m + 2 - k : ℕ) : ℚ) * ((sackinSq T₁ : ℚ) + 4 * (T₁.sackinIndex : ℚ)) +
          (k : ℚ) * ((sackinSq T₂ : ℚ) + 4 * (T₂.sackinIndex : ℚ)) +
          2 * (T₁.sackinIndex : ℚ) * (T₂.sackinIndex : ℚ) +
          4 * (k : ℚ) * ((m + 2 - k : ℕ) : ℚ)) *
          T₁.yuleProb * T₂.yuleProb =
        (totalLeafDistSq T₁ : ℚ) * T₁.yuleProb * T₂.yuleProb +
          (totalLeafDistSq T₂ : ℚ) * T₁.yuleProb * T₂.yuleProb +
          (((m + 2 - k : ℕ) : ℚ) * ((sackinSq T₁ : ℚ) * T₁.yuleProb)) * T₂.yuleProb +
          (4 * ((m + 2 - k : ℕ) : ℚ) * ((T₁.sackinIndex : ℚ) * T₁.yuleProb)) * T₂.yuleProb +
          ((k : ℚ) * ((sackinSq T₂ : ℚ) * T₂.yuleProb)) * T₁.yuleProb +
          (4 * (k : ℚ) * ((T₂.sackinIndex : ℚ) * T₂.yuleProb)) * T₁.yuleProb +
          (2 * ((T₁.sackinIndex : ℚ) * T₁.yuleProb)) * ((T₂.sackinIndex : ℚ) * T₂.yuleProb) +
          (4 * (k : ℚ) * ((m + 2 - k : ℕ) : ℚ)) * T₁.yuleProb * T₂.yuleProb := fun _ _ ↦ by
      ring
    have hc1 : ∑ T₁ : PhylogeneticTree (k - 1), ∑ T₂ : PhylogeneticTree (m + 1 - k),
        (((m + 2 - k : ℕ) : ℚ) * ((sackinSq T₁ : ℚ) * T₁.yuleProb)) * T₂.yuleProb =
        ((m + 2 - k : ℕ) : ℚ) * expectedSackinSq (k - 1) := by
      simp_rw [← Finset.mul_sum, PhylogeneticTree.sum_yuleProb_eq_one, mul_one,
        ← Finset.mul_sum, ← expectedSackinSq_def]
    have hc2 : ∑ T₁ : PhylogeneticTree (k - 1), ∑ T₂ : PhylogeneticTree (m + 1 - k),
        (4 * ((m + 2 - k : ℕ) : ℚ) * ((T₁.sackinIndex : ℚ) * T₁.yuleProb)) * T₂.yuleProb =
        4 * ((m + 2 - k : ℕ) : ℚ) *
          ∑ T₁ : PhylogeneticTree (k - 1), (T₁.sackinIndex : ℚ) * T₁.yuleProb := by
      simp_rw [← Finset.mul_sum, PhylogeneticTree.sum_yuleProb_eq_one, mul_one, ← Finset.mul_sum]
    have hc3 : ∑ T₁ : PhylogeneticTree (k - 1), ∑ T₂ : PhylogeneticTree (m + 1 - k),
        ((k : ℚ) * ((sackinSq T₂ : ℚ) * T₂.yuleProb)) * T₁.yuleProb =
        (k : ℚ) * expectedSackinSq (m + 1 - k) := by
      have hs : ∀ (T₁ : PhylogeneticTree (k - 1)) (T₂ : PhylogeneticTree (m + 1 - k)),
          ((k : ℚ) * ((sackinSq T₂ : ℚ) * T₂.yuleProb)) * T₁.yuleProb =
            T₁.yuleProb * ((k : ℚ) * ((sackinSq T₂ : ℚ) * T₂.yuleProb)) := fun _ _ ↦ by ring
      simp_rw [hs, ← Finset.mul_sum, ← Finset.sum_mul,
        PhylogeneticTree.sum_yuleProb_eq_one, one_mul]
      rw [← expectedSackinSq_def]
    have hc4 : ∑ T₁ : PhylogeneticTree (k - 1), ∑ T₂ : PhylogeneticTree (m + 1 - k),
        (4 * (k : ℚ) * ((T₂.sackinIndex : ℚ) * T₂.yuleProb)) * T₁.yuleProb =
        4 * (k : ℚ) *
          ∑ T₂ : PhylogeneticTree (m + 1 - k), (T₂.sackinIndex : ℚ) * T₂.yuleProb := by
      have hs : ∀ (T₁ : PhylogeneticTree (k - 1)) (T₂ : PhylogeneticTree (m + 1 - k)),
          (4 * (k : ℚ) * ((T₂.sackinIndex : ℚ) * T₂.yuleProb)) * T₁.yuleProb =
            T₁.yuleProb * (4 * (k : ℚ) * ((T₂.sackinIndex : ℚ) * T₂.yuleProb)) := fun _ _ ↦ by ring
      simp_rw [hs, ← Finset.mul_sum, ← Finset.sum_mul,
        PhylogeneticTree.sum_yuleProb_eq_one, one_mul]
    have hc5 : ∑ T₁ : PhylogeneticTree (k - 1), ∑ T₂ : PhylogeneticTree (m + 1 - k),
        (2 * ((T₁.sackinIndex : ℚ) * T₁.yuleProb)) * ((T₂.sackinIndex : ℚ) * T₂.yuleProb) =
        2 * (∑ T₁ : PhylogeneticTree (k - 1), (T₁.sackinIndex : ℚ) * T₁.yuleProb) *
          (∑ T₂ : PhylogeneticTree (m + 1 - k), (T₂.sackinIndex : ℚ) * T₂.yuleProb) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    simp_rw [hrew, Finset.sum_add_distrib]
    rw [sum_yule_prod_left, sum_yule_prod_right, hc1, hc2, hc3, hc4, hc5, sum_yule_prod_const,
      expectedSackin_eval (k - 1), expectedSackin_eval (m + 1 - k),
      ← expectedTotalLeafDistSq_def, ← expectedTotalLeafDistSq_def]
    rw [hk1, hk2, hcast1, hcast2]
    have hsub_idem : m + 2 - (m + 2 - k) = k := by omega
    have hsub1 : m + 2 - k - 1 = m + 1 - k := by omega
    simp only [g, hsub_idem, hsub1]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
  have hsym : ∑ k ∈ Finset.Icc 1 (m + 1), (g k + g (m + 2 - k)) =
      2 * ∑ k ∈ Finset.Icc 1 (m + 1), g k := by
    simpa [show m + 1 + 1 = m + 2 by omega] using sum_Icc_symm_pair (m + 1) g
  have hquad : ∑ k ∈ Finset.Icc 1 (m + 1), 4 * (k : ℚ) * ((m + 2 - k : ℕ) : ℚ) =
      (2 / 3 : ℚ) * ((m + 1 : ℚ)) * ((m + 2 : ℚ)) * ((m + 3 : ℚ)) := by
    have hexp : ∑ k ∈ Finset.Icc 1 (m + 1), 4 * (k : ℚ) * ((m + 2 - k : ℕ) : ℚ) =
        4 * ((m : ℚ) + 2) * (∑ k ∈ Finset.Icc 1 (m + 1), (k : ℚ)) -
          4 * ∑ k ∈ Finset.Icc 1 (m + 1), (k : ℚ) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_Icc.mp hk
      have hcast : ((m + 2 - k : ℕ) : ℚ) = (m : ℚ) + 2 - (k : ℚ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hcast]
      ring
    rw [hexp, sum_Icc_id_rat, sum_Icc_sq_rat]
    push_cast
    ring
  rw [hsym, hquad]

private theorem expectedTotalLeafDistSq_step_aux (r : ℕ) :
    ((r + 2 : ℚ)) * expectedTotalLeafDistSq (r + 2) =
      ((r + 3 : ℚ)) * expectedTotalLeafDistSq (r + 1) +
        8 * ((r + 2 : ℚ)) * ((r + 3 : ℚ)) * (harmonic (r + 3) ^ 2 - harmonicSq (r + 3)) -
        14 * ((r + 2 : ℚ)) * ((r + 3 : ℚ)) * harmonic (r + 2) +
        15 * ((r + 2 : ℚ)) * ((r + 3 : ℚ)) - 14 * ((r + 2 : ℚ)) := by
  have h1 := expectedTotalLeafDistSq_succ_split (r + 1)
  have h0 := expectedTotalLeafDistSq_succ_split r
  let E_S : ℕ → ℚ := fun j ↦ 2 * (j : ℚ) * (harmonic j - 1)
  change ((r + 1 : ℕ) + 1 : ℚ) * expectedTotalLeafDistSq (r + 1 + 1) =
    2 * ∑ k ∈ Finset.Icc 1 (r + 1 + 1),
      (expectedTotalLeafDistSq (k - 1) +
        E_S k * E_S (r + 1 + 2 - k) +
        ((r + 1 + 2 - k : ℕ) : ℚ) * expectedSackinSq (k - 1) +
        4 * ((r + 1 + 2 - k : ℕ) : ℚ) * E_S k) +
    (2 / 3 : ℚ) * ((r + 1 : ℕ) + 1 : ℚ) * ((r + 1 : ℕ) + 2 : ℚ) * ((r + 1 : ℕ) + 3 : ℚ) at h1
  change ((r : ℚ) + 1) * expectedTotalLeafDistSq (r + 1) =
    2 * ∑ k ∈ Finset.Icc 1 (r + 1),
      (expectedTotalLeafDistSq (k - 1) +
        E_S k * E_S (r + 2 - k) +
        ((r + 2 - k : ℕ) : ℚ) * expectedSackinSq (k - 1) +
        4 * ((r + 2 - k : ℕ) : ℚ) * E_S k) +
    (2 / 3 : ℚ) * ((r : ℚ) + 1) * ((r : ℚ) + 2) * ((r : ℚ) + 3) at h0
  have hES1 : E_S 1 = 0 := by
    simp [E_S, harmonic_succ]
  have hES_step : ∀ j : ℕ, 1 ≤ j → E_S (j + 1) - E_S j = 2 * harmonic j := by
    intro j hj
    simp only [E_S, harmonic_succ]
    have hne : ((j : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
    ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at h1 h0
  rw [sum_Icc_one_succ_rat (fun k ↦ expectedTotalLeafDistSq (k - 1)) (r + 1),
    sum_Icc_one_succ_rat (fun k ↦ E_S k * E_S (r + 1 + 2 - k)) (r + 1),
    sum_Icc_one_succ_rat (fun k ↦ ((r + 1 + 2 - k : ℕ) : ℚ) * expectedSackinSq (k - 1)) (r + 1),
    sum_Icc_one_succ_rat (fun k ↦ 4 * ((r + 1 + 2 - k : ℕ) : ℚ) * E_S k) (r + 1)] at h1
  have hr1 : r + 1 + 1 = r + 2 := by omega
  have hr2 : r + 1 + 2 = r + 3 := by omega
  have hr21 : r + 2 - 1 = r + 1 := by omega
  have htail_es : E_S (r + 1 + 1) * E_S (r + 1 + 2 - (r + 1 + 1)) = 0 := by
    have hone : r + 1 + 2 - (r + 1 + 1) = 1 := by omega
    rw [hone, hES1, mul_zero]
  have htail_s2 : ((r + 1 + 2 - (r + 1 + 1) : ℕ) : ℚ) * expectedSackinSq (r + 1 + 1 - 1) =
      expectedSackinSq (r + 1) := by
    have hone : r + 1 + 2 - (r + 1 + 1) = 1 := by omega
    have hr1' : r + 1 + 1 - 1 = r + 1 := by omega
    rw [hone, hr1']
    norm_num
  have htail_s : 4 * ((r + 1 + 2 - (r + 1 + 1) : ℕ) : ℚ) * E_S (r + 1 + 1) =
      4 * E_S (r + 2) := by
    have hone : r + 1 + 2 - (r + 1 + 1) = 1 := by omega
    rw [hone, hr1]
    norm_num
  rw [htail_es, htail_s2, htail_s] at h1
  have hdiff_s2 :
      (∑ k ∈ Finset.Icc 1 (r + 1), ((r + 1 + 2 - k : ℕ) : ℚ) * expectedSackinSq (k - 1)) +
        expectedSackinSq (r + 1) -
      ∑ k ∈ Finset.Icc 1 (r + 1), ((r + 2 - k : ℕ) : ℚ) * expectedSackinSq (k - 1) =
      ∑ k ∈ Finset.Icc 1 (r + 2), expectedSackinSq (k - 1) := by
    rw [sum_Icc_one_succ_rat (fun k ↦ expectedSackinSq (k - 1)) (r + 1), hr21]
    have hsub : (∑ k ∈ Finset.Icc 1 (r + 1), ((r + 1 + 2 - k : ℕ) : ℚ) * expectedSackinSq (k - 1)) -
        ∑ k ∈ Finset.Icc 1 (r + 1), ((r + 2 - k : ℕ) : ℚ) * expectedSackinSq (k - 1) =
        ∑ k ∈ Finset.Icc 1 (r + 1), expectedSackinSq (k - 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_Icc.mp hk
      have hcast : ((r + 1 + 2 - k : ℕ) : ℚ) = ((r + 2 - k : ℕ) : ℚ) + 1 := by
        exact_mod_cast (by omega : r + 1 + 2 - k = (r + 2 - k) + 1)
      rw [hcast]
      ring
    linarith
  have hdiff_s :
      (∑ k ∈ Finset.Icc 1 (r + 1), 4 * ((r + 1 + 2 - k : ℕ) : ℚ) * E_S k) +
        4 * E_S (r + 2) -
      ∑ k ∈ Finset.Icc 1 (r + 1), 4 * ((r + 2 - k : ℕ) : ℚ) * E_S k =
      4 * ∑ k ∈ Finset.Icc 1 (r + 2), E_S k := by
    rw [sum_Icc_one_succ_rat E_S (r + 1), hr1, mul_add]
    have hsub : (∑ k ∈ Finset.Icc 1 (r + 1), 4 * ((r + 1 + 2 - k : ℕ) : ℚ) * E_S k) -
        ∑ k ∈ Finset.Icc 1 (r + 1), 4 * ((r + 2 - k : ℕ) : ℚ) * E_S k =
        4 * ∑ k ∈ Finset.Icc 1 (r + 1), E_S k := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_Icc.mp hk
      have hcast : ((r + 1 + 2 - k : ℕ) : ℚ) = ((r + 2 - k : ℕ) : ℚ) + 1 := by
        exact_mod_cast (by omega : r + 1 + 2 - k = (r + 2 - k) + 1)
      rw [hcast]
      ring
    linarith
  have hdiff_es :
      (∑ k ∈ Finset.Icc 1 (r + 1), E_S k * E_S (r + 1 + 2 - k)) -
      ∑ k ∈ Finset.Icc 1 (r + 1), E_S k * E_S (r + 2 - k) =
      4 * ∑ k ∈ Finset.Icc 1 (r + 1), (k : ℚ) * (harmonic k - 1) * harmonic (r + 2 - k) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    have hidx1 : r + 1 + 2 - k = (r + 2 - k) + 1 := by omega
    have hfact : E_S k * E_S (r + 1 + 2 - k) - E_S k * E_S (r + 2 - k) =
        E_S k * (E_S ((r + 2 - k) + 1) - E_S (r + 2 - k)) := by
      rw [hidx1]
      ring
    rw [hfact, hES_step (r + 2 - k) (by omega)]
    simp only [E_S]
    ring
  have hcomb_s2_s :
      2 * (∑ k ∈ Finset.Icc 1 (r + 2), expectedSackinSq (k - 1)) +
        8 * (∑ k ∈ Finset.Icc 1 (r + 2), E_S k) =
      8 * (∑ k ∈ Finset.Icc 1 (r + 2), (k : ℚ) * (harmonic k ^ 2 - harmonicSq k)) +
        4 * (∑ k ∈ Finset.Icc 1 (r + 2), (k : ℚ) * (harmonic k - 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    have hk1 : k - 1 + 1 = k := by omega
    have hcast : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by exact_mod_cast hk1
    rw [expectedSackinSq_eq, hk1, hcast]
    simp only [E_S]
    ring
  have hr31 : r + 3 - 1 = r + 2 := by omega
  have hsum_h2 :
      ∑ k ∈ Finset.Icc 1 (r + 2), (k : ℚ) * (harmonic k ^ 2 - harmonicSq k) =
        ((Nat.choose (r + 3) 2 : ℚ)) * (harmonic (r + 3) ^ 2 - harmonicSq (r + 3)) -
          (1 / 4 : ℚ) * ((r + 3 : ℚ)) * (((r + 3 : ℚ)) - 1) * (2 * harmonic (r + 3) - 1) := by
    have h6 := sum_mul_harmonic_sq_sub_harmonicSq (n := r + 3) (by omega)
    rw [hr31] at h6
    rw [h6]
    push_cast
    ring
  have hsum_h1 :
      ∑ k ∈ Finset.Icc 1 (r + 2), (k : ℚ) * (harmonic k - 1) =
        (1 / 4 : ℚ) * ((r + 3 : ℚ)) * (((r + 3 : ℚ)) - 1) * (2 * harmonic (r + 3) - 1) -
          ((r + 3 : ℚ)) * ((r + 2 : ℚ)) / 2 := by
    have hrew : ∑ k ∈ Finset.Icc 1 (r + 2), (k : ℚ) * (harmonic k - 1) =
        (∑ k ∈ Finset.Icc 1 (r + 2), (k : ℚ) * harmonic k) -
          ∑ k ∈ Finset.Icc 1 (r + 2), (k : ℚ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 := sum_mul_harmonic_Icc (n := r + 3) (by omega)
    rw [hr31] at h2
    rw [hrew, h2, sum_Icc_id_rat]
    push_cast
    ring
  have hsum_cross :
      ∑ k ∈ Finset.Icc 1 (r + 1), (k : ℚ) * (harmonic k - 1) * harmonic (r + 2 - k) =
        ((Nat.choose (r + 3) 2 : ℚ)) *
            (harmonic (r + 3) ^ 2 - harmonicSq (r + 3) - 2 * harmonic (r + 3) + 2) -
          ((r + 2 : ℚ)) * ((r + 2 : ℚ)) * (harmonic (r + 2) - 1) +
          (1 / 4 : ℚ) * ((r + 2 : ℚ)) * (((r + 2 : ℚ)) - 1) * (2 * harmonic (r + 2) - 1) := by
    have hrew : ∑ k ∈ Finset.Icc 1 (r + 1), (k : ℚ) * (harmonic k - 1) * harmonic (r + 2 - k) =
        (∑ k ∈ Finset.Icc 1 (r + 1), (k : ℚ) * harmonic k * harmonic (r + 2 - k)) -
          ∑ k ∈ Finset.Icc 1 (r + 1), (k : ℚ) * harmonic (r + 2 - k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have href : ∑ k ∈ Finset.Icc 1 (r + 1), (k : ℚ) * harmonic (r + 2 - k) =
        ((r + 2 : ℚ)) * (∑ k ∈ Finset.Icc 1 (r + 1), harmonic k) -
          ∑ k ∈ Finset.Icc 1 (r + 1), (k : ℚ) * harmonic k := by
      have hs := sum_Icc_symm_ref (r + 1) (fun k ↦ (k : ℚ) * harmonic (r + 2 - k))
      rw [← hs, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_Icc.mp hk
      have hsub1 : r + 2 - (r + 1 + 1 - k) = k := by omega
      have hcast : ((r + 1 + 1 - k : ℕ) : ℚ) = (r : ℚ) + 2 - (k : ℚ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hsub1, hcast]
      ring
    have h4 := sum_mul_harmonic_mul_harmonic_sub (n := r + 2) (by omega)
    have h1_harm := sum_harmonic_Icc (n := r + 2) (by omega)
    have h2_harm := sum_mul_harmonic_Icc (n := r + 2) (by omega)
    rw [hr21] at h4 h1_harm h2_harm
    rw [hrew, href, h4, h1_harm, h2_harm]
    push_cast
    ring
  have hc3 : (Nat.choose (r + 3) 2 : ℚ) = ((r : ℚ) + 3) * ((r : ℚ) + 2) / 2 := by
    have hnat : Nat.choose (r + 3) 2 * 2 = (r + 3) * (r + 2) := by
      rw [Nat.choose_two_right]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self (r + 3)).two_dvd
    have hq : (Nat.choose (r + 3) 2 : ℚ) * 2 = ((r : ℚ) + 3) * ((r : ℚ) + 2) := by
      exact_mod_cast hnat
    linarith
  have hstep_h : harmonic (r + 3) = harmonic (r + 2) + ((r : ℚ) + 3)⁻¹ := by
    rw [harmonic_succ]
    push_cast
    ring
  have hstep_h2 : harmonicSq (r + 3) = harmonicSq (r + 2) + (((r : ℚ) + 3) ^ 2)⁻¹ := by
    rw [harmonicSq_succ]
    push_cast
    ring
  have hne3 : (r : ℚ) + 3 ≠ 0 := by positivity
  have hrec : ((r + 2 : ℚ)) * expectedTotalLeafDistSq (r + 2) -
      ((r + 1 : ℚ)) * expectedTotalLeafDistSq (r + 1) =
      2 * expectedTotalLeafDistSq (r + 1) +
        2 * (4 * ∑ k ∈ Finset.Icc 1 (r + 1), (k : ℚ) * (harmonic k - 1) * harmonic (r + 2 - k)) +
        (2 * (∑ k ∈ Finset.Icc 1 (r + 2), expectedSackinSq (k - 1)) +
          8 * (∑ k ∈ Finset.Icc 1 (r + 2), E_S k)) +
        ((2 / 3 : ℚ) * ((r + 2 : ℚ)) * ((r + 3 : ℚ)) * ((r + 4 : ℚ)) -
          (2 / 3 : ℚ) * ((r + 1 : ℚ)) * ((r + 2 : ℚ)) * ((r + 3 : ℚ))) := by
    rw [hr1] at h1
    push_cast at h0 h1
    linarith [hdiff_es, hdiff_s2, hdiff_s]
  rw [hcomb_s2_s, hsum_h2, hsum_h1, hsum_cross, hc3, hstep_h, hstep_h2] at hrec
  have halg :
      2 * expectedTotalLeafDistSq (r + 1) +
        2 * (4 * (((r : ℚ) + 3) * ((r : ℚ) + 2) / 2 *
          ((harmonic (r + 2) + ((r : ℚ) + 3)⁻¹) ^ 2 -
            (harmonicSq (r + 2) + (((r : ℚ) + 3) ^ 2)⁻¹) -
            2 * (harmonic (r + 2) + ((r : ℚ) + 3)⁻¹) + 2) -
          ((r : ℚ) + 2) * ((r : ℚ) + 2) * (harmonic (r + 2) - 1) +
          (1 / 4 : ℚ) * ((r : ℚ) + 2) * (((r : ℚ) + 2) - 1) * (2 * harmonic (r + 2) - 1))) +
        (8 * (((r : ℚ) + 3) * ((r : ℚ) + 2) / 2 *
          ((harmonic (r + 2) + ((r : ℚ) + 3)⁻¹) ^ 2 -
            (harmonicSq (r + 2) + (((r : ℚ) + 3) ^ 2)⁻¹)) -
          (1 / 4 : ℚ) * ((r : ℚ) + 3) * (((r : ℚ) + 3) - 1) *
            (2 * (harmonic (r + 2) + ((r : ℚ) + 3)⁻¹) - 1)) +
        4 * ((1 / 4 : ℚ) * ((r : ℚ) + 3) * (((r : ℚ) + 3) - 1) *
          (2 * (harmonic (r + 2) + ((r : ℚ) + 3)⁻¹) - 1) -
          ((r : ℚ) + 3) * ((r : ℚ) + 2) / 2)) +
        ((2 / 3 : ℚ) * ((r : ℚ) + 2) * ((r : ℚ) + 3) * ((r : ℚ) + 4) -
          (2 / 3 : ℚ) * ((r : ℚ) + 1) * ((r : ℚ) + 2) * ((r : ℚ) + 3)) =
      2 * expectedTotalLeafDistSq (r + 1) +
        8 * ((r : ℚ) + 2) * ((r : ℚ) + 3) *
          ((harmonic (r + 2) + ((r : ℚ) + 3)⁻¹) ^ 2 -
            (harmonicSq (r + 2) + (((r : ℚ) + 3) ^ 2)⁻¹)) -
        14 * ((r : ℚ) + 2) * ((r : ℚ) + 3) * harmonic (r + 2) +
        15 * ((r : ℚ) + 2) * ((r : ℚ) + 3) - 14 * ((r : ℚ) + 2) := by
    field_simp [hne3]
    ring
  rw [hstep_h, hstep_h2]
  linarith [hrec, halg]

private theorem expectedTotalLeafDistSq_step (m : ℕ) :
    expectedTotalLeafDistSq (m + 1) / ((m + 2 : ℚ)) =
      expectedTotalLeafDistSq m / ((m + 1 : ℚ)) +
        8 * (harmonic (m + 2) ^ 2 - harmonicSq (m + 2)) -
        14 * harmonic (m + 1) + 15 - 14 / ((m + 2 : ℚ)) := by
  cases m with
  | zero =>
    have h0 := expectedTotalLeafDistSq_succ_split 0
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
      expectedTotalLeafDistSq_zero, expectedSackinSq_zero, Nat.cast_one,
      harmonic_succ, harmonic_zero] at h0
    norm_num at h0
    simp only [expectedTotalLeafDistSq_zero, harmonic_succ, harmonic_zero,
      harmonicSq_succ, harmonicSq_zero]
    linarith
  | succ r =>
    have haux := expectedTotalLeafDistSq_step_aux r
    have hne2 : ((r : ℚ) + 2) ≠ 0 := by positivity
    have hne3 : ((r : ℚ) + 3) ≠ 0 := by positivity
    have hr1 : r + 1 + 1 = r + 2 := by omega
    have hr2 : r + 1 + 2 = r + 3 := by omega
    rw [hr1, hr2]
    push_cast at haux ⊢
    have hdiv_lhs : expectedTotalLeafDistSq (r + 2) / ((r : ℚ) + 1 + 2) =
        (((r : ℚ) + 2) * expectedTotalLeafDistSq (r + 2)) /
          (((r : ℚ) + 2) * ((r : ℚ) + 3)) := by
      field_simp [hne2, hne3]
      ring
    rw [hdiv_lhs, haux]
    field_simp [hne2, hne3]
    ring

/-- Theorem `EY:D2`: under the Yule model on $N = n + 1$ leaves,
$\mathbb{E}_Y[D_N^{(2)}] = 8 N (N + 1) (H_N^2 - H_N^{(2)}) - 2 N (15 N + 7) H_N + 45 N^2 - N$. -/
theorem expectedTotalLeafDistSq_eq (n : ℕ) :
    expectedTotalLeafDistSq n =
      8 * ((n + 1 : ℚ)) * ((n + 2 : ℚ)) * (harmonic (n + 1) ^ 2 - harmonicSq (n + 1)) -
        2 * ((n + 1 : ℚ)) * (15 * ((n + 1 : ℚ)) + 7) * harmonic (n + 1) +
        45 * ((n + 1 : ℚ)) ^ 2 - ((n + 1 : ℚ)) := by
  induction n with
  | zero =>
    simp only [expectedTotalLeafDistSq_zero, Nat.cast_zero, zero_add,
      harmonic_succ, harmonic_zero, harmonicSq_succ, harmonicSq_zero]
    norm_num
  | succ m ih =>
    have hstep := expectedTotalLeafDistSq_step m
    have hne1 : ((m + 1 : ℚ)) ≠ 0 := by positivity
    have hne2 : ((m + 2 : ℚ)) ≠ 0 := by positivity
    have hdiv : expectedTotalLeafDistSq m / ((m + 1 : ℚ)) =
        8 * ((m + 2 : ℚ)) * (harmonic (m + 1) ^ 2 - harmonicSq (m + 1)) -
          2 * (15 * ((m + 1 : ℚ)) + 7) * harmonic (m + 1) +
          45 * ((m + 1 : ℚ)) - 1 := by
      rw [ih]
      field_simp [hne1]
    rw [hdiv] at hstep
    push_cast at hstep ⊢
    have hmul : expectedTotalLeafDistSq (m + 1) =
        ((m : ℚ) + 2) * (expectedTotalLeafDistSq (m + 1) / ((m : ℚ) + 2)) := by
      field_simp [hne2]
    rw [hmul, hstep, harmonic_succ (m + 1), harmonicSq_succ (m + 1)]
    push_cast
    field_simp [hne2]
    ring

/-- `ℝ`-cast corollary of Theorem `EY:D2`. -/
theorem expectedTotalLeafDistSq_real_eq (n : ℕ) :
    (expectedTotalLeafDistSq n : ℝ) =
      8 * ((n + 1 : ℝ)) * ((n + 2 : ℝ)) *
          (harmonicReal (n + 1) ^ 2 - harmonicSqReal (n + 1)) -
        2 * ((n + 1 : ℝ)) * (15 * ((n + 1 : ℝ)) + 7) * harmonicReal (n + 1) +
        45 * ((n + 1 : ℝ)) ^ 2 - ((n + 1 : ℝ)) := by
  have h := congrArg (Rat.cast (K := ℝ)) (expectedTotalLeafDistSq_eq n)
  simpa [harmonicReal_apply, harmonicSqReal_apply] using h

end Papers.arxiv_1203_2503
