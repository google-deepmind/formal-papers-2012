module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxuan Luo, "An Invariant of Algebraic
   Curves from the Pascal Theorem", arXiv:1201.1344 (v1), https://arxiv.org/abs/1201.1344.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1201_1344.CharacteristicMapping

/-!
# Pascal Mapping, Classical Pascal Theorem, and Higher-Degree Pascal-Type Theorems

This module formalizes under standard Lean axioms the hexagon opposite-side meet map `Φ`, the
Pascal mapping `Ψ`, the classical Pascal theorem and its characteristic-mapping reformulation, the
alternative-vertex remark, and the cubic and arbitrary-degree (`n ≥ 3`) Pascal-type theorems from
Sections 3 and 4 of Zhongxuan Luo, *"An Invariant of Algebraic Curves from the Pascal Theorem"*,
`arXiv:1201.1344v1`. The worked real cubic example and concrete counterexample to the literal
higher-degree statement live in `Papers.arxiv_1201_1344.PascalExamples`.

## Main declarations

- **Hexagon meets and Pascal mapping**:
  `Papers.arxiv_1201_1344.joinLine_ne_joinLine_of_noThreeCollinear`,
  `pascal_opposite_sides_ne`, `pascalHexagonMeets`, `pascalMap`,
  `pascalHexagonMeets_mem_and_off_vertices`, `coordRatio_pascalHexagonMeets_zero`,
  `coordRatio_pascalHexagonMeets_one`, `coordRatio_pascalHexagonMeets_two`,
  `pascalMap_mem_and_off_vertices`, `coordRatio_pascalMap_zero`, `coordRatio_pascalMap_one`,
  `coordRatio_pascalMap_two`, `coordRatio_pascalMap_mul`, `side_coords_off_pair`,
  `pascalMap_on_sides_props`.
- **Classical Pascal theorem, Pascal-mapping form, and alternative-vertex remark**:
  `pascal_theorem_iff`, `pascalMap_collinear_iff`, `pascal_theorem_via_pascalMap`,
  `altPascalMap`, `altPascalMap_collinear_iff`.
- **Combinatorial selection, cubic Pascal theorem, and higher-degree Pascal-type theorems**:
  `noThreeCollinear_comp_equiv`, `two_per_side_of_noThreeCollinear`,
  `exists_side_grouping_of_noThreeCollinear`, `replaceFirstTwo`, `isLineIntersections_comp_equiv`,
  `triangleCharacteristicProduct_replaceFirstTwo_pascalMap`,
  `pascal_type_theorem_isLineIntersections`, `pascal_type_theorem_isLineIntersections_subset`,
  `pascal_type_theorem_repaired_forward`, `pascal_type_theorem_repaired`,
  `cubic_pascal_theorem_ordered`, `cubic_pascal_theorem`.

## Source correspondence

Citing `Invariant_Luo_Final.tex` (lines 366–392, 474–520, 577–616,
668–680): Proof of Pascal theorem (lines 366–392: `pascal_theorem_iff`); Definition 3.10 &
alternative-vertex remark (lines 474–496: `pascal_opposite_sides_ne`, `pascalHexagonMeets`,
`pascalMap`, `altPascalMap`, `altPascalMap_collinear_iff`); Theorem 3.11 (lines 514–518:
`pascalMap_collinear_iff`, `pascal_theorem_via_pascalMap`); Theorem 4.3 (lines 577–616:
`two_per_side_of_noThreeCollinear`, `cubic_pascal_theorem_ordered`, `cubic_pascal_theorem`);
Theorem 4.5 (lines 668–680: `pascal_type_theorem_isLineIntersections`,
`pascal_type_theorem_isLineIntersections_subset`, `pascal_type_theorem_repaired_forward`,
`pascal_type_theorem_repaired`).

## Formalization notes

In `Invariant_Luo_Final.tex` (lines 668–680), Theorem 4.5 omits the
standing hypothesis (present in Definition 3.9 and Theorem 4.3) that none of the three lines
`a, b, c` is a component of the degree-`n` curve (and, for the set-theoretic converse,
multiplicity-counted intersections or pairwise distinct reduced points). The multiplicity-aware
unconditional equivalence and repaired set-theoretic forms are proved here in
`pascal_type_theorem_isLineIntersections` and `pascal_type_theorem_repaired`, while the literal
statement is refuted over `ℝ` for `n = 3` in `Papers.arxiv_1201_1344.PascalExamples`. (Minor
display typos on lines 378 and 653–654 of the TeX source do not affect the formal statements.)
-/

public section

open scoped LinearAlgebra.Projectivization Matrix

namespace Papers.arxiv_1201_1344

section PascalMapping

variable {K : Type*} [Field K]

/-- In a family of projective points with no three collinear, two join lines determined by pairs
where an endpoint of the second pair differs from both endpoints of the first pair are distinct. -/
theorem joinLine_ne_joinLine_of_noThreeCollinear {m : ℕ} {p : Fin m → ℙ K (Fin 3 → K)}
    (hp : NoThreeCollinear p) {i j k l : Fin m} (hij : i ≠ j) (hkl : k ≠ l)
    (hki : k ≠ i) (hkj : k ≠ j) :
    joinLine (hp.1.ne hij) ≠ joinLine (hp.1.ne hkl) := fun heq ↦ by
  have hmem : p k ∈ dualLine (joinLine (hp.1.ne hij)) :=
    heq ▸ left_mem_dualLine_joinLine (hp.1.ne hkl)
  exact hp.2 hij hkj.symm hki.symm ((mem_dualLine_joinLine_iff_isCollinear (hp.1.ne hij)).mp hmem)

/-- For six projective points in general position (`NoThreeCollinear`), the three pairs of opposite
sides of the hexagon `(p₀, p₁, p₂, p₃, p₄, p₅)` are pairwise distinct lines. -/
theorem pascal_opposite_sides_ne {p : Fin 6 → ℙ K (Fin 3 → K)} (hp : NoThreeCollinear p) :
    joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1)) ≠
      joinLine (hp.1.ne (by decide : (3 : Fin 6) ≠ 4)) ∧
    joinLine (hp.1.ne (by decide : (1 : Fin 6) ≠ 2)) ≠
      joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5)) ∧
    joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3)) ≠
      joinLine (hp.1.ne (by decide : (5 : Fin 6) ≠ 0)) :=
  ⟨joinLine_ne_joinLine_of_noThreeCollinear hp (by decide) (by decide) (by decide) (by decide),
   joinLine_ne_joinLine_of_noThreeCollinear hp (by decide) (by decide) (by decide) (by decide),
   joinLine_ne_joinLine_of_noThreeCollinear hp (by decide) (by decide) (by decide) (by decide)⟩

/-- Opposite-side intersection map `Φ` on a hexagon `p : Fin 6 → ℙ K (Fin 3 → K)` with no three
collinear: `q₁ = <(p₀, p₁), (p₃, p₄)>`, `q₂ = <(p₁, p₂), (p₄, p₅)>`, `q₃ = <(p₂, p₃), (p₅, p₀)>`.
-/
@[expose] noncomputable def pascalHexagonMeets {p : Fin 6 → ℙ K (Fin 3 → K)}
    (hp : NoThreeCollinear p) : Fin 3 → ℙ K (Fin 3 → K) :=
  ![meetPoint (pascal_opposite_sides_ne hp).1,
    meetPoint (pascal_opposite_sides_ne hp).2.1,
    meetPoint (pascal_opposite_sides_ne hp).2.2]

/-- Unfolding equation for `pascalHexagonMeets`. -/
theorem pascalHexagonMeets_def {p : Fin 6 → ℙ K (Fin 3 → K)} (hp : NoThreeCollinear p) :
    pascalHexagonMeets hp = ![meetPoint (pascal_opposite_sides_ne hp).1,
      meetPoint (pascal_opposite_sides_ne hp).2.1,
      meetPoint (pascal_opposite_sides_ne hp).2.2] := rfl

/-- First opposite-side meet `q₁ = <(p₀, p₁), (p₃, p₄)>`. -/
@[simp] theorem pascalHexagonMeets_zero {p : Fin 6 → ℙ K (Fin 3 → K)} (hp : NoThreeCollinear p) :
    pascalHexagonMeets hp 0 = meetPoint (pascal_opposite_sides_ne hp).1 := rfl

/-- Second opposite-side meet `q₂ = <(p₁, p₂), (p₄, p₅)>`. -/
@[simp] theorem pascalHexagonMeets_one {p : Fin 6 → ℙ K (Fin 3 → K)} (hp : NoThreeCollinear p) :
    pascalHexagonMeets hp 1 = meetPoint (pascal_opposite_sides_ne hp).2.1 := rfl

/-- Third opposite-side meet `q₃ = <(p₂, p₃), (p₅, p₀)>`. -/
@[simp] theorem pascalHexagonMeets_two {p : Fin 6 → ℙ K (Fin 3 → K)} (hp : NoThreeCollinear p) :
    pascalHexagonMeets hp 2 = meetPoint (pascal_opposite_sides_ne hp).2.2 := rfl

/-- Pascal mapping `Ψ` for vertex reps `u₀, v₀, w₀` and a general-position hexagon `p`:
`0 ↦ χ_{(u₀, v₀)}(q₁)`, `1 ↦ χ_{(w₀, u₀)}(q₂)`, `2 ↦ χ_{(v₀, w₀)}(q₃)`. -/
@[expose] noncomputable def pascalMap (u₀ v₀ w₀ : Fin 3 → K) {p : Fin 6 → ℙ K (Fin 3 → K)}
    (hp : NoThreeCollinear p) : Fin 3 → ℙ K (Fin 3 → K) :=
  ![characteristicMap u₀ v₀ (pascalHexagonMeets hp 0),
    characteristicMap w₀ u₀ (pascalHexagonMeets hp 1),
    characteristicMap v₀ w₀ (pascalHexagonMeets hp 2)]

/-- Unfolding equation for `pascalMap`. -/
theorem pascalMap_def (u₀ v₀ w₀ : Fin 3 → K) {p : Fin 6 → ℙ K (Fin 3 → K)}
    (hp : NoThreeCollinear p) :
    pascalMap u₀ v₀ w₀ hp = ![characteristicMap u₀ v₀ (pascalHexagonMeets hp 0),
      characteristicMap w₀ u₀ (pascalHexagonMeets hp 1),
      characteristicMap v₀ w₀ (pascalHexagonMeets hp 2)] := rfl

/-- First Pascal mapping point `χ_{(u₀, v₀)}(q₁)` on side `(p₀, p₁)`. -/
@[simp] theorem pascalMap_zero (u₀ v₀ w₀ : Fin 3 → K) {p : Fin 6 → ℙ K (Fin 3 → K)}
    (hp : NoThreeCollinear p) :
    pascalMap u₀ v₀ w₀ hp 0 = characteristicMap u₀ v₀ (pascalHexagonMeets hp 0) := rfl

/-- Second Pascal mapping point `χ_{(w₀, u₀)}(q₂)` on side `(p₄, p₅)`. -/
@[simp] theorem pascalMap_one (u₀ v₀ w₀ : Fin 3 → K) {p : Fin 6 → ℙ K (Fin 3 → K)}
    (hp : NoThreeCollinear p) :
    pascalMap u₀ v₀ w₀ hp 1 = characteristicMap w₀ u₀ (pascalHexagonMeets hp 1) := rfl

/-- Third Pascal mapping point `χ_{(v₀, w₀)}(q₃)` on side `(p₂, p₃)`. -/
@[simp] theorem pascalMap_two (u₀ v₀ w₀ : Fin 3 → K) {p : Fin 6 → ℙ K (Fin 3 → K)}
    (hp : NoThreeCollinear p) :
    pascalMap u₀ v₀ w₀ hp 2 = characteristicMap v₀ w₀ (pascalHexagonMeets hp 2) := rfl

private lemma linearIndependent_pair_of_mk_ne {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) :
    LinearIndependent K ![u, v] := by
  rw [LinearIndependent.pair_iff' hu]
  intro t ht; apply huv; rw [eq_comm, Projectivization.mk_eq_mk_iff']; exact ⟨t, ht⟩

/-- Any point on the line joining two distinct projective points `[u]` and `[v]` that differs from
both endpoints admits a representative `a • u + b • v` with `a ≠ 0` and `b ≠ 0`. -/
theorem side_coords_off_pair {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) {x : ℙ K (Fin 3 → K)}
    (hx : x ∈ dualLine (joinLine huv)) (hxu : x ≠ Projectivization.mk K u hu)
    (hxv : x ≠ Projectivization.mk K v hv) :
    ∃ (a b : K) (hne : a • u + b • v ≠ 0), a ≠ 0 ∧ b ≠ 0 ∧
      x = Projectivization.mk K (a • u + b • v) hne := by
  obtain ⟨a, b, hab⟩ := exists_rep_eq_smul_add_smul hu hv huv hx
  have hne : a • u + b • v ≠ 0 := hab ▸ x.rep_ne_zero
  have hxeq : x = Projectivization.mk K (a • u + b • v) hne := by
    rw [← x.mk_rep, Projectivization.mk_eq_mk_iff']; exact ⟨1, by rw [one_smul, hab]⟩
  refine ⟨a, b, hne,
    fun h0 ↦ hxv (by rw [hxeq, Projectivization.mk_eq_mk_iff']; exact ⟨b, by simp [h0]⟩),
    fun h0 ↦ hxu (by rw [hxeq, Projectivization.mk_eq_mk_iff']; exact ⟨a, by simp [h0]⟩), hxeq⟩

private lemma opposite_meet_side_and_coordRatio {u₀ v₀ w₀ : Fin 3 → K}
    (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (huv : Projectivization.mk K u₀ hu₀ ≠ Projectivization.mk K v₀ hv₀)
    (hvw : Projectivization.mk K v₀ hv₀ ≠ Projectivization.mk K w₀ hw₀)
    (hwu : Projectivization.mk K w₀ hw₀ ≠ Projectivization.mk K u₀ hu₀)
    {x y : ℙ K (Fin 3 → K)} (hx : x ∈ dualLine (joinLine hvw)) (hy : y ∈ dualLine (joinLine hwu))
    (hxv : x ≠ Projectivization.mk K v₀ hv₀) (hxw : x ≠ Projectivization.mk K w₀ hw₀)
    (hyw : y ≠ Projectivization.mk K w₀ hw₀) (hyu : y ≠ Projectivization.mk K u₀ hu₀)
    (hxy : x ≠ y) (ha_xy : joinLine huv ≠ joinLine hxy) :
    meetPoint ha_xy ∈ dualLine (joinLine huv) ∧
    meetPoint ha_xy ≠ Projectivization.mk K u₀ hu₀ ∧
    meetPoint ha_xy ≠ Projectivization.mk K v₀ hv₀ ∧
    coordRatio u₀ v₀ (meetPoint ha_xy) = -(coordRatio v₀ w₀ x * coordRatio w₀ u₀ y)⁻¹ := by
  obtain ⟨a₁, b₁, hx_ne, ha₁, hb₁, hxeq⟩ := side_coords_off_pair hv₀ hw₀ hvw hx hxv hxw
  obtain ⟨a₂, b₂, hy_ne, ha₂, hb₂, hyeq⟩ := side_coords_off_pair hw₀ hu₀ hwu hy hyw hyu
  have hli : LinearIndependent K ![u₀, v₀] := linearIndependent_pair_of_mk_ne hu₀ hv₀ huv
  let v₁ : Fin 3 → K := (b₁ * b₂) • u₀ + (-(a₁ * a₂)) • v₀
  have hv₁ : v₁ ≠ 0 := fun h0 ↦ mul_ne_zero hb₁ hb₂ (LinearIndependent.pair_iff.mp hli _ _ h0).1
  have hv₁_a : Projectivization.mk K v₁ hv₁ ∈ dualLine (joinLine huv) := by
    rw [← Projectivization.Subspace.mem_submodule_iff _ hv₁,
      submodule_dualLine_joinLine_mk hu₀ hv₀ huv]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert u₀ {v₀})))
      (Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert_of_mem u₀ (Set.mem_singleton _))))
  have hv₁_xy : Projectivization.mk K v₁ hv₁ ∈ dualLine (joinLine hxy) := by
    rw [← Projectivization.Subspace.mem_submodule_iff _ hv₁]
    have hx_sub : a₁ • v₀ + b₁ • w₀ ∈ (dualLine (joinLine hxy)).submodule := by
      rw [Projectivization.Subspace.mem_submodule_iff _ hx_ne, ← hxeq]
      exact left_mem_dualLine_joinLine hxy
    have hy_sub : a₂ • w₀ + b₂ • u₀ ∈ (dualLine (joinLine hxy)).submodule := by
      rw [Projectivization.Subspace.mem_submodule_iff _ hy_ne, ← hyeq]
      exact right_mem_dualLine_joinLine hxy
    have hcomb : b₁ • (a₂ • w₀ + b₂ • u₀) + (-a₂) • (a₁ • v₀ + b₁ • w₀) = v₁ := by
      simp only [v₁]; module
    rw [← hcomb]
    exact Submodule.add_mem _ (Submodule.smul_mem _ b₁ hy_sub) (Submodule.smul_mem _ (-a₂) hx_sub)
  have hqeq : meetPoint ha_xy = Projectivization.mk K v₁ hv₁ :=
    (eq_meetPoint_of_mem ha_xy hv₁_a hv₁_xy).symm
  have hqu : meetPoint ha_xy ≠ Projectivization.mk K u₀ hu₀ := fun h ↦ by
    rw [hqeq, Projectivization.mk_eq_mk_iff'] at h; obtain ⟨t, ht⟩ := h
    have h0 : (b₁ * b₂ - t) • u₀ + (-(a₁ * a₂)) • v₀ = 0 := by
      have : v₁ - t • u₀ = 0 := sub_eq_zero.mpr ht.symm
      simpa only [v₁, sub_smul] using by linear_combination this
    exact neg_ne_zero.mpr (mul_ne_zero ha₁ ha₂) (LinearIndependent.pair_iff.mp hli _ _ h0).2
  have hqv : meetPoint ha_xy ≠ Projectivization.mk K v₀ hv₀ := fun h ↦ by
    rw [hqeq, Projectivization.mk_eq_mk_iff'] at h; obtain ⟨t, ht⟩ := h
    have h0 : (b₁ * b₂) • u₀ + (-(a₁ * a₂) - t) • v₀ = 0 := by
      have : v₁ - t • v₀ = 0 := sub_eq_zero.mpr ht.symm
      simpa only [v₁, sub_smul] using by linear_combination this
    exact mul_ne_zero hb₁ hb₂ (LinearIndependent.pair_iff.mp hli _ _ h0).1
  refine ⟨hqeq.symm ▸ hv₁_a, hqu, hqv, ?_⟩
  rw [hqeq, hxeq, hyeq, coordRatio_mk hu₀ hv₀ huv, coordRatio_mk hv₀ hw₀ hvw,
    coordRatio_mk hw₀ hu₀ hwu]
  field_simp [ha₁, hb₁, ha₂, hb₂]

private lemma hexagon_core_properties {p : Fin 6 → ℙ K (Fin 3 → K)} (hp : NoThreeCollinear p)
    (hnc : ¬ IsConcurrent ({joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1)),
      joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3)),
      joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5))} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule) :
    let hne := pairwise_ne_of_not_isConcurrent hnc
    let q := pascalHexagonMeets hp
    (q 0 ∈ dualLine (joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1))) ∧
      q 0 ≠ meetPoint hne.2.2 ∧ q 0 ≠ meetPoint hne.1 ∧
      coordRatio u₀ v₀ (q 0) = -(coordRatio v₀ w₀ (p 3) * coordRatio w₀ u₀ (p 4))⁻¹) ∧
    (q 1 ∈ dualLine (joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5))) ∧
      q 1 ≠ meetPoint hne.2.1 ∧ q 1 ≠ meetPoint hne.2.2 ∧
      coordRatio w₀ u₀ (q 1) = -(coordRatio u₀ v₀ (p 1) * coordRatio v₀ w₀ (p 2))⁻¹) ∧
    (q 2 ∈ dualLine (joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3))) ∧
      q 2 ≠ meetPoint hne.1 ∧ q 2 ≠ meetPoint hne.2.1 ∧
      coordRatio v₀ w₀ (q 2) = -(coordRatio w₀ u₀ (p 5) * coordRatio u₀ v₀ (p 0))⁻¹) := by
  intro hne q
  obtain ⟨huv, hvw, hwu, ha, hb, hc⟩ :=
    triangle_rep_mk_ne hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem
  have hu := mk_eq_of_mem_submodule hu₀ hu₀_mem
  have hv := mk_eq_of_mem_submodule hv₀ hv₀_mem
  have hw := mk_eq_of_mem_submodule hw₀ hw₀_mem
  obtain ⟨⟨h0u, h0v⟩, ⟨h1u, h1v⟩, ⟨h2v, h2w⟩, ⟨h3v, h3w⟩, ⟨h4w, h4u⟩, ⟨h5w, h5u⟩⟩ :=
    six_noThreeCollinear_off_vertices hp hnc
  have hq0_ne : joinLine huv ≠ joinLine (hp.1.ne (by decide : (3 : Fin 6) ≠ 4)) := by
    rw [← ha]; exact (pascal_opposite_sides_ne hp).1
  have hq1_ne : joinLine hwu ≠ joinLine (hp.1.ne (by decide : (1 : Fin 6) ≠ 2)) := by
    rw [← hc]; exact (pascal_opposite_sides_ne hp).2.1.symm
  have hq2_ne : joinLine hvw ≠ joinLine (hp.1.ne (by decide : (5 : Fin 6) ≠ 0)) := by
    rw [← hb]; exact (pascal_opposite_sides_ne hp).2.2
  have h0 := opposite_meet_side_and_coordRatio hu₀ hv₀ hw₀ huv hvw hwu
    (hb ▸ right_mem_dualLine_joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3)))
    (hc ▸ left_mem_dualLine_joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5)))
    (hv.symm ▸ h3v) (hw.symm ▸ h3w) (hw.symm ▸ h4w) (hu.symm ▸ h4u) _ hq0_ne
  have h1 := opposite_meet_side_and_coordRatio hw₀ hu₀ hv₀ hwu huv hvw
    (ha ▸ right_mem_dualLine_joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1)))
    (hb ▸ left_mem_dualLine_joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3)))
    (hu.symm ▸ h1u) (hv.symm ▸ h1v) (hv.symm ▸ h2v) (hw.symm ▸ h2w) _ hq1_ne
  have h2 := opposite_meet_side_and_coordRatio hv₀ hw₀ hu₀ hvw hwu huv
    (hc ▸ right_mem_dualLine_joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5)))
    (ha ▸ left_mem_dualLine_joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1)))
    (hw.symm ▸ h5w) (hu.symm ▸ h5u) (hu.symm ▸ h0u) (hv.symm ▸ h0v) _ hq2_ne
  have heq0 : q 0 = meetPoint hq0_ne := eq_meetPoint_of_mem hq0_ne
    (ha ▸ meetPoint_mem_left (pascal_opposite_sides_ne hp).1)
    (meetPoint_mem_right (pascal_opposite_sides_ne hp).1)
  have heq1 : q 1 = meetPoint hq1_ne := eq_meetPoint_of_mem hq1_ne
    (hc ▸ meetPoint_mem_right (pascal_opposite_sides_ne hp).2.1)
    (meetPoint_mem_left (pascal_opposite_sides_ne hp).2.1)
  have heq2 : q 2 = meetPoint hq2_ne := eq_meetPoint_of_mem hq2_ne
    (hb ▸ meetPoint_mem_left (pascal_opposite_sides_ne hp).2.2)
    (meetPoint_mem_right (pascal_opposite_sides_ne hp).2.2)
  refine ⟨⟨by rw [heq0, ha]; exact h0.1, by rw [heq0, ← hu]; exact h0.2.1,
      by rw [heq0, ← hv]; exact h0.2.2.1, by rw [heq0]; exact h0.2.2.2⟩,
    ⟨by rw [heq1, hc]; exact h1.1, by rw [heq1, ← hw]; exact h1.2.1,
      by rw [heq1, ← hu]; exact h1.2.2.1, by rw [heq1]; exact h1.2.2.2⟩,
    ⟨by rw [heq2, hb]; exact h2.1, by rw [heq2, ← hv]; exact h2.2.1,
      by rw [heq2, ← hw]; exact h2.2.2.1, by rw [heq2]; exact h2.2.2.2⟩⟩

/-- Incidence and vertex-avoidance of `pascalHexagonMeets hp` on `(p₀, p₁), (p₂, p₃), (p₄, p₅)`. -/
theorem pascalHexagonMeets_mem_and_off_vertices {p : Fin 6 → ℙ K (Fin 3 → K)}
    (hp : NoThreeCollinear p)
    (hnc : ¬ IsConcurrent ({joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1)),
      joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3)),
      joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5))} : Set (ℙ K (Fin 3 → K)))) :
    let hne := pairwise_ne_of_not_isConcurrent hnc
    (pascalHexagonMeets hp 0 ∈ dualLine (joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1))) ∧
      pascalHexagonMeets hp 0 ≠ meetPoint hne.2.2 ∧ pascalHexagonMeets hp 0 ≠ meetPoint hne.1) ∧
    (pascalHexagonMeets hp 1 ∈ dualLine (joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5))) ∧
      pascalHexagonMeets hp 1 ≠ meetPoint hne.2.1 ∧ pascalHexagonMeets hp 1 ≠ meetPoint hne.2.2) ∧
    (pascalHexagonMeets hp 2 ∈ dualLine (joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3))) ∧
      pascalHexagonMeets hp 2 ≠ meetPoint hne.1 ∧ pascalHexagonMeets hp 2 ≠ meetPoint hne.2.1) := by
  let hne := pairwise_ne_of_not_isConcurrent hnc
  let u := meetPoint hne.2.2; let v := meetPoint hne.1; let w := meetPoint hne.2.1
  have hmem : ∀ r : ℙ K (Fin 3 → K), r.rep ∈ r.submodule := fun r ↦ by
    rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _
  have h := hexagon_core_properties hp hnc u.rep_ne_zero v.rep_ne_zero w.rep_ne_zero
    (hmem u) (hmem v) (hmem w)
  exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1⟩, ⟨h.2.1.1, h.2.1.2.1, h.2.1.2.2.1⟩,
    ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩⟩

/-- Coordinate ratio of the first opposite-side meet `q₁ = <(p₀, p₁), (p₃, p₄)>` along `(u₀, v₀)`.
-/
theorem coordRatio_pascalHexagonMeets_zero {p : Fin 6 → ℙ K (Fin 3 → K)} (hp : NoThreeCollinear p)
    (hnc : ¬ IsConcurrent ({joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1)),
      joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3)),
      joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5))} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule) :
    coordRatio u₀ v₀ (pascalHexagonMeets hp 0) =
      -(coordRatio v₀ w₀ (p 3) * coordRatio w₀ u₀ (p 4))⁻¹ :=
  (hexagon_core_properties hp hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem).1.2.2.2

/-- Coordinate ratio of the second opposite-side meet `q₂ = <(p₁, p₂), (p₄, p₅)>` along `(w₀, u₀)`.
-/
theorem coordRatio_pascalHexagonMeets_one {p : Fin 6 → ℙ K (Fin 3 → K)} (hp : NoThreeCollinear p)
    (hnc : ¬ IsConcurrent ({joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1)),
      joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3)),
      joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5))} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule) :
    coordRatio w₀ u₀ (pascalHexagonMeets hp 1) =
      -(coordRatio u₀ v₀ (p 1) * coordRatio v₀ w₀ (p 2))⁻¹ :=
  (hexagon_core_properties hp hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem).2.1.2.2.2

/-- Coordinate ratio of the third opposite-side meet `q₃ = <(p₂, p₃), (p₅, p₀)>` along `(v₀, w₀)`.
-/
theorem coordRatio_pascalHexagonMeets_two {p : Fin 6 → ℙ K (Fin 3 → K)} (hp : NoThreeCollinear p)
    (hnc : ¬ IsConcurrent ({joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1)),
      joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3)),
      joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5))} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule) :
    coordRatio v₀ w₀ (pascalHexagonMeets hp 2) =
      -(coordRatio w₀ u₀ (p 5) * coordRatio u₀ v₀ (p 0))⁻¹ :=
  (hexagon_core_properties hp hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem).2.2.2.2.2

/-- Incidence and vertex-avoidance of `pascalMap u₀ v₀ w₀ hp` on `(p₀, p₁), (p₄, p₅), (p₂, p₃)`. -/
theorem pascalMap_mem_and_off_vertices {p : Fin 6 → ℙ K (Fin 3 → K)} (hp : NoThreeCollinear p)
    (hnc : ¬ IsConcurrent ({joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1)),
      joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3)),
      joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5))} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule) :
    let hne := pairwise_ne_of_not_isConcurrent hnc
    (pascalMap u₀ v₀ w₀ hp 0 ∈ dualLine (joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1))) ∧
      pascalMap u₀ v₀ w₀ hp 0 ≠ meetPoint hne.2.2 ∧ pascalMap u₀ v₀ w₀ hp 0 ≠ meetPoint hne.1) ∧
    (pascalMap u₀ v₀ w₀ hp 1 ∈ dualLine (joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5))) ∧
      pascalMap u₀ v₀ w₀ hp 1 ≠ meetPoint hne.2.1 ∧ pascalMap u₀ v₀ w₀ hp 1 ≠ meetPoint hne.2.2) ∧
    (pascalMap u₀ v₀ w₀ hp 2 ∈ dualLine (joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3))) ∧
      pascalMap u₀ v₀ w₀ hp 2 ≠ meetPoint hne.1 ∧ pascalMap u₀ v₀ w₀ hp 2 ≠ meetPoint hne.2.1) := by
  obtain ⟨huv, hvw, hwu, ha, hb, hc⟩ :=
    triangle_rep_mk_ne hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem
  have hu := mk_eq_of_mem_submodule hu₀ hu₀_mem; have hv := mk_eq_of_mem_submodule hv₀ hv₀_mem
  have hw := mk_eq_of_mem_submodule hw₀ hw₀_mem
  obtain ⟨⟨hq0, hq0u, hq0v⟩, ⟨hq1, hq1w, hq1u⟩, ⟨hq2, hq2v, hq2w⟩⟩ :=
    pascalHexagonMeets_mem_and_off_vertices hp hnc
  exact ⟨⟨ha.symm ▸ characteristicMap_mem_dualLine hu₀ hv₀ huv (ha ▸ hq0),
      hu ▸ characteristicMap_ne_left hu₀ hv₀ huv (ha ▸ hq0) (hv.symm ▸ hq0v),
      hv ▸ characteristicMap_ne_right hu₀ hv₀ huv (ha ▸ hq0) (hu.symm ▸ hq0u)⟩,
    ⟨hc.symm ▸ characteristicMap_mem_dualLine hw₀ hu₀ hwu (hc ▸ hq1),
      hw ▸ characteristicMap_ne_left hw₀ hu₀ hwu (hc ▸ hq1) (hu.symm ▸ hq1u),
      hu ▸ characteristicMap_ne_right hw₀ hu₀ hwu (hc ▸ hq1) (hw.symm ▸ hq1w)⟩,
    ⟨hb.symm ▸ characteristicMap_mem_dualLine hv₀ hw₀ hvw (hb ▸ hq2),
      hv ▸ characteristicMap_ne_left hv₀ hw₀ hvw (hb ▸ hq2) (hw.symm ▸ hq2w),
      hw ▸ characteristicMap_ne_right hv₀ hw₀ hvw (hb ▸ hq2) (hv.symm ▸ hq2v)⟩⟩

/-- Coordinate ratio of the first Pascal mapping point `Ψ(p) 0 = χ_{(u₀, v₀)}(q₁)`. -/
theorem coordRatio_pascalMap_zero {p : Fin 6 → ℙ K (Fin 3 → K)} (hp : NoThreeCollinear p)
    (hnc : ¬ IsConcurrent ({joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1)),
      joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3)),
      joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5))} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule) :
    coordRatio u₀ v₀ (pascalMap u₀ v₀ w₀ hp 0) =
      -(coordRatio v₀ w₀ (p 3) * coordRatio w₀ u₀ (p 4)) := by
  obtain ⟨huv, _, _, ha, _, _⟩ := triangle_rep_mk_ne hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem
  have hm := (pascalHexagonMeets_mem_and_off_vertices hp hnc).1
  rw [pascalMap_zero, coordRatio_characteristicMap hu₀ hv₀ huv (ha ▸ hm.1)
      (mk_eq_of_mem_submodule hu₀ hu₀_mem ▸ hm.2.1)
      (mk_eq_of_mem_submodule hv₀ hv₀_mem ▸ hm.2.2),
    coordRatio_pascalHexagonMeets_zero hp hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem, inv_neg, inv_inv]

/-- Coordinate ratio of the second Pascal mapping point `Ψ(p) 1 = χ_{(w₀, u₀)}(q₂)`. -/
theorem coordRatio_pascalMap_one {p : Fin 6 → ℙ K (Fin 3 → K)} (hp : NoThreeCollinear p)
    (hnc : ¬ IsConcurrent ({joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1)),
      joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3)),
      joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5))} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule) :
    coordRatio w₀ u₀ (pascalMap u₀ v₀ w₀ hp 1) =
      -(coordRatio u₀ v₀ (p 1) * coordRatio v₀ w₀ (p 2)) := by
  obtain ⟨_, _, hwu, _, _, hc⟩ := triangle_rep_mk_ne hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem
  have hm := (pascalHexagonMeets_mem_and_off_vertices hp hnc).2.1
  rw [pascalMap_one, coordRatio_characteristicMap hw₀ hu₀ hwu (hc ▸ hm.1)
      (mk_eq_of_mem_submodule hw₀ hw₀_mem ▸ hm.2.1)
      (mk_eq_of_mem_submodule hu₀ hu₀_mem ▸ hm.2.2),
    coordRatio_pascalHexagonMeets_one hp hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem, inv_neg, inv_inv]

/-- Coordinate ratio of the third Pascal mapping point `Ψ(p) 2 = χ_{(v₀, w₀)}(q₃)`. -/
theorem coordRatio_pascalMap_two {p : Fin 6 → ℙ K (Fin 3 → K)} (hp : NoThreeCollinear p)
    (hnc : ¬ IsConcurrent ({joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1)),
      joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3)),
      joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5))} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule) :
    coordRatio v₀ w₀ (pascalMap u₀ v₀ w₀ hp 2) =
      -(coordRatio w₀ u₀ (p 5) * coordRatio u₀ v₀ (p 0)) := by
  obtain ⟨_, hvw, _, _, hb, _⟩ := triangle_rep_mk_ne hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem
  have hm := (pascalHexagonMeets_mem_and_off_vertices hp hnc).2.2
  rw [pascalMap_two, coordRatio_characteristicMap hv₀ hw₀ hvw (hb ▸ hm.1)
      (mk_eq_of_mem_submodule hv₀ hv₀_mem ▸ hm.2.1)
      (mk_eq_of_mem_submodule hw₀ hw₀_mem ▸ hm.2.2),
    coordRatio_pascalHexagonMeets_two hp hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem, inv_neg, inv_inv]

/-- Multiplicative identity linking the coordinate ratios of `pascalMap u₀ v₀ w₀ hp` to the negated
product of the three side characteristic ratios of `p`. -/
theorem coordRatio_pascalMap_mul {p : Fin 6 → ℙ K (Fin 3 → K)} (hp : NoThreeCollinear p)
    (hnc : ¬ IsConcurrent ({joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1)),
      joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3)),
      joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5))} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule) :
    coordRatio u₀ v₀ (pascalMap u₀ v₀ w₀ hp 0) * coordRatio v₀ w₀ (pascalMap u₀ v₀ w₀ hp 2) *
        coordRatio w₀ u₀ (pascalMap u₀ v₀ w₀ hp 1) =
      -(characteristicRatio u₀ v₀ ![p 0, p 1] * characteristicRatio v₀ w₀ ![p 2, p 3] *
        characteristicRatio w₀ u₀ ![p 4, p 5]) := by
  rw [coordRatio_pascalMap_zero hp hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem,
    coordRatio_pascalMap_two hp hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem,
    coordRatio_pascalMap_one hp hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem]
  simp only [characteristicRatio_def, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end PascalMapping

section ClassicalPascalAndTheorem311

variable {K : Type*} [Field K]

private lemma set_triple_swap23 {α : Type*} (x y z : α) : ({x, y, z} : Set α) = {x, z, y} := by
  ext w; simp; tauto

/-- Classical Pascal theorem (equivalence) for six points in general position whose alternating
hexagon sides `(p₀, p₁), (p₂, p₃), (p₄, p₅)` are non-concurrent. -/
theorem pascal_theorem_iff {p : Fin 6 → ℙ K (Fin 3 → K)} (hp : NoThreeCollinear p)
    (hnc : ¬ IsConcurrent ({joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1)),
      joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3)),
      joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5))} : Set (ℙ K (Fin 3 → K)))) :
    (∃ F : MvPolynomial (Fin 3) K, F ≠ 0 ∧ F.IsHomogeneous 2 ∧
        ∀ i : Fin 6, p i ∈ curveZeroLocus F) ↔
      Projectivization.IsCollinear ({pascalHexagonMeets hp 0, pascalHexagonMeets hp 1,
        pascalHexagonMeets hp 2} : Set (ℙ K (Fin 3 → K))) := by
  let hne := pairwise_ne_of_not_isConcurrent hnc
  let u := meetPoint hne.2.2; let v := meetPoint hne.1; let w := meetPoint hne.2.1
  have hmem : ∀ r : ℙ K (Fin 3 → K), r.rep ∈ r.submodule := fun r ↦ by
    rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _
  obtain ⟨⟨hq0, _, hq0v⟩, ⟨hq1, _, hq1u⟩, ⟨hq2, _, hq2w⟩⟩ :=
    pascalHexagonMeets_mem_and_off_vertices hp hnc
  rw [exists_conic_through_six_iff_characteristicRatio_mul_eq_one hp hnc
      u.rep_ne_zero v.rep_ne_zero w.rep_ne_zero (hmem u) (hmem v) (hmem w),
    set_triple_swap23,
    isCollinear_on_triangle_iff_coordRatio_mul_eq_neg_one hnc
      u.rep_ne_zero v.rep_ne_zero w.rep_ne_zero (hmem u) (hmem v) (hmem w)
      hq0 hq2 hq1 hq0v hq2w hq1u,
    coordRatio_pascalHexagonMeets_zero hp hnc u.rep_ne_zero v.rep_ne_zero w.rep_ne_zero
      (hmem u) (hmem v) (hmem w),
    coordRatio_pascalHexagonMeets_two hp hnc u.rep_ne_zero v.rep_ne_zero w.rep_ne_zero
      (hmem u) (hmem v) (hmem w),
    coordRatio_pascalHexagonMeets_one hp hnc u.rep_ne_zero v.rep_ne_zero w.rep_ne_zero
      (hmem u) (hmem v) (hmem w)]
  have hprod :
      -(coordRatio v.rep w.rep (p 3) * coordRatio w.rep u.rep (p 4))⁻¹ *
        -(coordRatio w.rep u.rep (p 5) * coordRatio u.rep v.rep (p 0))⁻¹ *
        -(coordRatio u.rep v.rep (p 1) * coordRatio v.rep w.rep (p 2))⁻¹ =
      -(characteristicRatio u.rep v.rep ![p 0, p 1] *
        characteristicRatio v.rep w.rep ![p 2, p 3] *
        characteristicRatio w.rep u.rep ![p 4, p 5])⁻¹ := by
    simp only [characteristicRatio_def, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_inv]; ring
  rw [hprod]
  exact ⟨fun h ↦ by rw [h, inv_one], fun h ↦ by
    simpa using congrArg Inv.inv (neg_inj.mp h)⟩

/-- Pascal theorem via the Pascal mapping `Ψ` (equivalence): six points in general position with
non-concurrent alternating sides `(p₀, p₁), (p₂, p₃), (p₄, p₅)` lie on a conic iff
`pascalMap u₀ v₀ w₀ hp` is collinear. -/
theorem pascalMap_collinear_iff {p : Fin 6 → ℙ K (Fin 3 → K)} (hp : NoThreeCollinear p)
    (hnc : ¬ IsConcurrent ({joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1)),
      joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3)),
      joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5))} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule) :
    (∃ F : MvPolynomial (Fin 3) K, F ≠ 0 ∧ F.IsHomogeneous 2 ∧
        ∀ i : Fin 6, p i ∈ curveZeroLocus F) ↔
      Projectivization.IsCollinear ({pascalMap u₀ v₀ w₀ hp 0, pascalMap u₀ v₀ w₀ hp 1,
        pascalMap u₀ v₀ w₀ hp 2} : Set (ℙ K (Fin 3 → K))) := by
  obtain ⟨⟨h0, _, h0v⟩, ⟨h1, _, h1u⟩, ⟨h2, _, h2w⟩⟩ :=
    pascalMap_mem_and_off_vertices hp hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem
  rw [exists_conic_through_six_iff_characteristicRatio_mul_eq_one hp hnc
      hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem, set_triple_swap23,
    isCollinear_on_triangle_iff_coordRatio_mul_eq_neg_one hnc
      hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem h0 h2 h1 h0v h2w h1u,
    coordRatio_pascalMap_mul hp hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem]
  exact ⟨fun h ↦ by rw [h], fun h ↦ neg_inj.mp h⟩

/-- Forward direction of the Pascal theorem via `pascalMap`. -/
theorem pascal_theorem_via_pascalMap {p : Fin 6 → ℙ K (Fin 3 → K)} (hp : NoThreeCollinear p)
    (hnc : ¬ IsConcurrent ({joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1)),
      joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3)),
      joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5))} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule)
    {F : MvPolynomial (Fin 3) K} (hF0 : F ≠ 0) (hF : F.IsHomogeneous 2)
    (hall : ∀ i : Fin 6, p i ∈ curveZeroLocus F) :
    Projectivization.IsCollinear ({pascalMap u₀ v₀ w₀ hp 0, pascalMap u₀ v₀ w₀ hp 1,
      pascalMap u₀ v₀ w₀ hp 2} : Set (ℙ K (Fin 3 → K))) :=
  (pascalMap_collinear_iff hp hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem).mp ⟨F, hF0, hF, hall⟩

/-- Alternative-vertex Pascal mapping using the shifted triangle
`u' = <(p₁, p₂), (p₃, p₄)>`, `v' = <(p₁, p₂), (p₅, p₀)>`, `w' = <(p₃, p₄), (p₅, p₀)>`. -/
@[expose] noncomputable def altPascalMap (u'₀ v'₀ w'₀ : Fin 3 → K) {p : Fin 6 → ℙ K (Fin 3 → K)}
    (hp : NoThreeCollinear p) : Fin 3 → ℙ K (Fin 3 → K) :=
  ![characteristicMap u'₀ w'₀ (pascalHexagonMeets hp 0),
    characteristicMap u'₀ v'₀ (pascalHexagonMeets hp 1),
    characteristicMap v'₀ w'₀ (pascalHexagonMeets hp 2)]

/-- Unfolding equation for `altPascalMap`. -/
theorem altPascalMap_def (u'₀ v'₀ w'₀ : Fin 3 → K) {p : Fin 6 → ℙ K (Fin 3 → K)}
    (hp : NoThreeCollinear p) :
    altPascalMap u'₀ v'₀ w'₀ hp = ![characteristicMap u'₀ w'₀ (pascalHexagonMeets hp 0),
      characteristicMap u'₀ v'₀ (pascalHexagonMeets hp 1),
      characteristicMap v'₀ w'₀ (pascalHexagonMeets hp 2)] := rfl

/-- First point `χ_{(u'₀, w'₀)}(q₁)` of `altPascalMap`. -/
@[simp] theorem altPascalMap_zero (u'₀ v'₀ w'₀ : Fin 3 → K) {p : Fin 6 → ℙ K (Fin 3 → K)}
    (hp : NoThreeCollinear p) :
    altPascalMap u'₀ v'₀ w'₀ hp 0 = characteristicMap u'₀ w'₀ (pascalHexagonMeets hp 0) := rfl

/-- Second point `χ_{(u'₀, v'₀)}(q₂)` of `altPascalMap`. -/
@[simp] theorem altPascalMap_one (u'₀ v'₀ w'₀ : Fin 3 → K) {p : Fin 6 → ℙ K (Fin 3 → K)}
    (hp : NoThreeCollinear p) :
    altPascalMap u'₀ v'₀ w'₀ hp 1 = characteristicMap u'₀ v'₀ (pascalHexagonMeets hp 1) := rfl

/-- Third point `χ_{(v'₀, w'₀)}(q₃)` of `altPascalMap`. -/
@[simp] theorem altPascalMap_two (u'₀ v'₀ w'₀ : Fin 3 → K) {p : Fin 6 → ℙ K (Fin 3 → K)}
    (hp : NoThreeCollinear p) :
    altPascalMap u'₀ v'₀ w'₀ hp 2 = characteristicMap v'₀ w'₀ (pascalHexagonMeets hp 2) := rfl

/-- Alternative-vertex remark for the Pascal theorem: using the shifted triangle
`(p₁, p₂), (p₃, p₄), (p₅, p₀)` with vertices `v' = <c', a'>`, `u' = <a', b'>`, `w' = <b', c'>`,
six points in general position lie on a conic iff `altPascalMap u'₀ v'₀ w'₀ hp` is collinear. -/
theorem altPascalMap_collinear_iff {p : Fin 6 → ℙ K (Fin 3 → K)} (hp : NoThreeCollinear p)
    (hnc' : ¬ IsConcurrent ({joinLine (hp.1.ne (by decide : (1 : Fin 6) ≠ 2)),
      joinLine (hp.1.ne (by decide : (3 : Fin 6) ≠ 4)),
      joinLine (hp.1.ne (by decide : (5 : Fin 6) ≠ 0))} : Set (ℙ K (Fin 3 → K))))
    {u'₀ v'₀ w'₀ : Fin 3 → K} (hu'₀ : u'₀ ≠ 0) (hv'₀ : v'₀ ≠ 0) (hw'₀ : w'₀ ≠ 0)
    (hv'₀_mem : v'₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc').2.2).submodule)
    (hu'₀_mem : u'₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc').1).submodule)
    (hw'₀_mem : w'₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc').2.1).submodule) :
    (∃ F : MvPolynomial (Fin 3) K, F ≠ 0 ∧ F.IsHomogeneous 2 ∧
        ∀ i : Fin 6, p i ∈ curveZeroLocus F) ↔
      Projectivization.IsCollinear ({altPascalMap u'₀ v'₀ w'₀ hp 0, altPascalMap u'₀ v'₀ w'₀ hp 1,
        altPascalMap u'₀ v'₀ w'₀ hp 2} : Set (ℙ K (Fin 3 → K))) := by
  let shift : Equiv.Perm (Fin 6) :=
    ⟨(· + 1), (· - 1), fun i ↦ by simp, fun i ↦ by simp⟩
  let p' : Fin 6 → ℙ K (Fin 3 → K) := p ∘ shift
  have hp' : NoThreeCollinear p' :=
    ⟨hp.1.comp shift.injective, fun _ _ _ hij hjk hik ↦
      hp.2 (shift.injective.ne hij) (shift.injective.ne hjk) (shift.injective.ne hik)⟩
  have hnc_p' : ¬ IsConcurrent ({joinLine (hp'.1.ne (by decide : (0 : Fin 6) ≠ 1)),
    joinLine (hp'.1.ne (by decide : (2 : Fin 6) ≠ 3)),
    joinLine (hp'.1.ne (by decide : (4 : Fin 6) ≠ 5))} : Set (ℙ K (Fin 3 → K))) := hnc'
  obtain ⟨hv'u', _, hw'v', ha', _, hc'⟩ :=
    triangle_rep_mk_ne hnc_p' hv'₀ hu'₀ hw'₀ hv'₀_mem hu'₀_mem hw'₀_mem
  have hq0_eq : pascalHexagonMeets hp' 0 = pascalHexagonMeets hp 1 := eq_meetPoint_of_mem
    (pascal_opposite_sides_ne hp).2.1 (meetPoint_mem_left (pascal_opposite_sides_ne hp').1)
    (meetPoint_mem_right (pascal_opposite_sides_ne hp').1)
  have hq1_eq : pascalHexagonMeets hp' 1 = pascalHexagonMeets hp 2 := eq_meetPoint_of_mem
    (pascal_opposite_sides_ne hp).2.2 (meetPoint_mem_left (pascal_opposite_sides_ne hp').2.1)
    (meetPoint_mem_right (pascal_opposite_sides_ne hp').2.1)
  have hq2_eq : pascalHexagonMeets hp' 2 = pascalHexagonMeets hp 0 := eq_meetPoint_of_mem
    (pascal_opposite_sides_ne hp).1 (meetPoint_mem_right (pascal_opposite_sides_ne hp').2.2)
    (meetPoint_mem_left (pascal_opposite_sides_ne hp').2.2)
  have hconic_iff : (∃ F : MvPolynomial (Fin 3) K, F ≠ 0 ∧ F.IsHomogeneous 2 ∧
        ∀ i : Fin 6, p i ∈ curveZeroLocus F) ↔
      (∃ F : MvPolynomial (Fin 3) K, F ≠ 0 ∧ F.IsHomogeneous 2 ∧
        ∀ i : Fin 6, p' i ∈ curveZeroLocus F) :=
    ⟨fun ⟨F, hF0, hF, h⟩ ↦ ⟨F, hF0, hF, fun i ↦ h (shift i)⟩,
     fun ⟨F, hF0, hF, h⟩ ↦ ⟨F, hF0, hF, fun i ↦ by simpa [p'] using h (shift.symm i)⟩⟩
  rw [hconic_iff, pascalMap_collinear_iff hp' hnc_p' hv'₀ hu'₀ hw'₀ hv'₀_mem hu'₀_mem hw'₀_mem]
  have hswap1 : characteristicMap v'₀ u'₀ (pascalHexagonMeets hp 1) =
      characteristicMap u'₀ v'₀ (pascalHexagonMeets hp 1) :=
    characteristicMap_swap hu'₀ hv'₀ hv'u'.symm ((joinLine_comm hv'u').symm ▸ ha' ▸ hq0_eq ▸
      (pascalHexagonMeets_mem_and_off_vertices hp' hnc_p').1.1)
  have hswap2 : characteristicMap w'₀ v'₀ (pascalHexagonMeets hp 2) =
      characteristicMap v'₀ w'₀ (pascalHexagonMeets hp 2) :=
    characteristicMap_swap hv'₀ hw'₀ hw'v'.symm ((joinLine_comm hw'v').symm ▸ hc' ▸ hq1_eq ▸
      (pascalHexagonMeets_mem_and_off_vertices hp' hnc_p').2.1.1)
  have hset : ({pascalMap v'₀ u'₀ w'₀ hp' 0, pascalMap v'₀ u'₀ w'₀ hp' 1,
        pascalMap v'₀ u'₀ w'₀ hp' 2} : Set (ℙ K (Fin 3 → K))) =
      {altPascalMap u'₀ v'₀ w'₀ hp 0, altPascalMap u'₀ v'₀ w'₀ hp 1,
        altPascalMap u'₀ v'₀ w'₀ hp 2} := by
    simp only [pascalMap_zero, pascalMap_one, pascalMap_two, altPascalMap_zero, altPascalMap_one,
      altPascalMap_two, hq0_eq, hq1_eq, hq2_eq, hswap1, hswap2]
    ext x; simp; tauto
  rw [hset]

end ClassicalPascalAndTheorem311

section HigherDegreePascal

variable {K : Type*} [Field K]

/-- General position (`NoThreeCollinear`) is preserved under permuting indices. -/
theorem noThreeCollinear_comp_equiv {m : ℕ} {p : Fin m → ℙ K (Fin 3 → K)}
    (hp : NoThreeCollinear p) (σ : Equiv.Perm (Fin m)) : NoThreeCollinear (p ∘ σ) :=
  ⟨hp.1.comp σ.injective, fun _ _ _ hij hjk hik ↦
    hp.2 (σ.injective.ne hij) (σ.injective.ne hjk) (σ.injective.ne hik)⟩

/-- Combinatorial 2-per-line lemma: if six points chosen from three families lying on lines
`a, b, c` satisfy `NoThreeCollinear`, then exactly two of the six chosen points lie on each line.
-/
theorem two_per_side_of_noThreeCollinear {a b c : ℙ K (Fin 3 → K)} {n : ℕ}
    {p_a p_b p_c : Fin n → ℙ K (Fin 3 → K)}
    (hpa : ∀ i, p_a i ∈ dualLine a) (hpb : ∀ i, p_b i ∈ dualLine b)
    (hpc : ∀ i, p_c i ∈ dualLine c) {S : Fin 6 → Fin 3 × Fin n}
    (hS : NoThreeCollinear (fun k ↦ ![p_a, p_b, p_c] (S k).1 (S k).2)) :
    ∀ s : Fin 3, (Finset.univ.filter (fun k : Fin 6 ↦ (S k).1 = s)).card = 2 := by
  have hle : ∀ s : Fin 3, (Finset.univ.filter (fun k : Fin 6 ↦ (S k).1 = s)).card ≤ 2 := by
    intro s; by_contra! hlt
    obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp hlt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hk
    have hmem : ∀ r : Fin 6, (S r).1 = s →
        ![p_a, p_b, p_c] (S r).1 (S r).2 ∈ dualLine (![a, b, c] s) := fun r hr ↦ by
      rw [hr]; fin_cases s
      · exact hpa _
      · exact hpb _
      · exact hpc _
    refine hS.2 hij hjk hik
      ⟨dualLine (![a, b, c] s), inferInstance, (finrank_submodule_dualLine _).le, fun q hq ↦ ?_⟩
    rcases hq with rfl | rfl | rfl
    · exact hmem i hi
    · exact hmem j hj
    · exact hmem k hk
  have hsum : ∑ s : Fin 3, (Finset.univ.filter (fun k : Fin 6 ↦ (S k).1 = s)).card = 6 := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin 6)))
      (t := (Finset.univ : Finset (Fin 3))) (f := fun k ↦ (S k).1) (fun _ _ ↦ Finset.mem_univ _)
    simpa using this.symm
  rw [Fin.sum_univ_three] at hsum
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
  have hc0 : (Finset.univ.filter (fun k : Fin 6 ↦ (S k).1 = 0)).card = 2 := by omega
  have hc1 : (Finset.univ.filter (fun k : Fin 6 ↦ (S k).1 = 1)).card = 2 := by omega
  have hc2 : (Finset.univ.filter (fun k : Fin 6 ↦ (S k).1 = 2)).card = 2 := by omega
  intro s; fin_cases s
  · exact hc0
  · exact hc1
  · exact hc2

/-- Existence of a side-grouping permutation `σ : Equiv.Perm (Fin 6)` ordering any six
`NoThreeCollinear` points from three line families so positions `0, 1` lie on `a`, `2, 3` on `b`,
and `4, 5` on `c`. -/
theorem exists_side_grouping_of_noThreeCollinear {a b c : ℙ K (Fin 3 → K)} {n : ℕ}
    {p_a p_b p_c : Fin n → ℙ K (Fin 3 → K)}
    (hpa : ∀ i, p_a i ∈ dualLine a) (hpb : ∀ i, p_b i ∈ dualLine b)
    (hpc : ∀ i, p_c i ∈ dualLine c) {S : Fin 6 → Fin 3 × Fin n}
    (hS : NoThreeCollinear (fun k ↦ ![p_a, p_b, p_c] (S k).1 (S k).2)) :
    ∃ σ : Equiv.Perm (Fin 6),
      (S (σ 0)).1 = 0 ∧ (S (σ 1)).1 = 0 ∧ (S (σ 2)).1 = 1 ∧
      (S (σ 3)).1 = 1 ∧ (S (σ 4)).1 = 2 ∧ (S (σ 5)).1 = 2 := by
  have hcard := two_per_side_of_noThreeCollinear hpa hpb hpc hS
  obtain ⟨k₀, k₁, h01, hf0⟩ := Finset.card_eq_two.mp (hcard 0)
  obtain ⟨k₂, k₃, h23, hf1⟩ := Finset.card_eq_two.mp (hcard 1)
  obtain ⟨k₄, k₅, h45, hf2⟩ := Finset.card_eq_two.mp (hcard 2)
  have hmem : ∀ {k : Fin 6} {s : Fin 3},
      k ∈ Finset.univ.filter (fun r : Fin 6 ↦ (S r).1 = s) → (S k).1 = s :=
    fun hk ↦ (Finset.mem_filter.mp hk).2
  have hk0 : (S k₀).1 = 0 := hmem (hf0 ▸ Finset.mem_insert_self _ _)
  have hk1 : (S k₁).1 = 0 := hmem (hf0 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hk2 : (S k₂).1 = 1 := hmem (hf1 ▸ Finset.mem_insert_self _ _)
  have hk3 : (S k₃).1 = 1 := hmem (hf1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hk4 : (S k₄).1 = 2 := hmem (hf2 ▸ Finset.mem_insert_self _ _)
  have hk5 : (S k₅).1 = 2 := hmem (hf2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let g : Fin 6 → Fin 6 := ![k₀, k₁, k₂, k₃, k₄, k₅]
  let sideOf : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]
  have hside : ∀ i : Fin 6, (S (g i)).1 = sideOf i := fun i ↦ by
    fin_cases i <;> assumption
  have hginj : Function.Injective g := fun i j hij ↦ by
    have hs : sideOf i = sideOf j := by rw [← hside i, ← hside j, hij]
    fin_cases i <;> fin_cases j <;>
      simp [g, sideOf, h01, h01.symm, h23, h23.symm, h45, h45.symm] at hij hs ⊢
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj),
    hk0, hk1, hk2, hk3, hk4, hk5⟩

private lemma exists_perm_first_two {n : ℕ} (hn : 2 ≤ n) {i₀ i₁ : Fin n} (hi : i₀ ≠ i₁) :
    ∃ e : Equiv.Perm (Fin n), e ⟨0, by omega⟩ = i₀ ∧ e ⟨1, by omega⟩ = i₁ := by
  let e₁ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ i₀
  let j₁ : Fin n := e₁.symm i₁
  have hj0 : (⟨0, by omega⟩ : Fin n) ≠ j₁ := fun h ↦ hi <| by
    have := congrArg e₁ h; simpa [e₁, j₁] using this
  let e₂ : Equiv.Perm (Fin n) := Equiv.swap ⟨1, by omega⟩ j₁
  refine ⟨e₂.trans e₁, ?_, ?_⟩
  · have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by intro h; simp at h
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne01 hj0, Equiv.swap_apply_left]
  · simp [e₂, j₁]

/-- Replace the first two entries of `p : Fin n → α` (`2 ≤ n`) by a single element `x`, yielding a
family of length `n - 1` sending `0 ↦ x` and `j + 1 ↦ p (j + 2)`. -/
@[expose] def replaceFirstTwo {α : Type*} {n : ℕ} (hn : 2 ≤ n) (x : α) (p : Fin n → α) :
    Fin (n - 1) → α :=
  fun i ↦ if i.1 = 0 then x else p ⟨i.1 + 1, by omega⟩

/-- Unfolding equation for `replaceFirstTwo`. -/
theorem replaceFirstTwo_def {α : Type*} {n : ℕ} (hn : 2 ≤ n) (x : α) (p : Fin n → α) :
    replaceFirstTwo hn x p = fun i ↦ if i.1 = 0 then x else p ⟨i.1 + 1, by omega⟩ := rfl

/-- Leading entry of `replaceFirstTwo hn x p`. -/
@[simp] theorem replaceFirstTwo_zero {α : Type*} {n : ℕ} (hn : 2 ≤ n) (x : α) (p : Fin n → α) :
    replaceFirstTwo hn x p ⟨0, by omega⟩ = x := rfl

/-- Tail entries of `replaceFirstTwo hn x p`. -/
@[simp] theorem replaceFirstTwo_succ {α : Type*} {n : ℕ} (hn : 2 ≤ n) (x : α) (p : Fin n → α)
    (j : Fin (n - 2)) :
    replaceFirstTwo hn x p ⟨j.1 + 1, by omega⟩ = p ⟨j.1 + 2, by omega⟩ := by
  simp [replaceFirstTwo_def]

private lemma prod_fin_split_one {n : ℕ} (hn : 2 ≤ n) (g : Fin (n - 1) → K) :
    (∏ i : Fin (n - 1), g i) =
      g ⟨0, by omega⟩ * ∏ j : Fin (n - 2), g ⟨j.1 + 1, by omega⟩ := by
  have he := Equiv.prod_comp (finCongr (show n - 2 + 1 = n - 1 by omega)) g
  rw [← he, Fin.prod_univ_succ]; congr 1

private lemma prod_fin_split_two {n : ℕ} (hn : 2 ≤ n) (h : Fin n → K) :
    (∏ i : Fin n, h i) =
      h ⟨0, by omega⟩ * h ⟨1, by omega⟩ * ∏ j : Fin (n - 2), h ⟨j.1 + 2, by omega⟩ := by
  have he := Equiv.prod_comp (finCongr (show (n - 2 + 1) + 1 = n by omega)) h
  rw [← he, Fin.prod_univ_succ, Fin.prod_univ_succ, mul_assoc]; rfl

/-- Reindexing a family by a permutation of `Fin n` preserves `IsLineIntersections`. -/
theorem isLineIntersections_comp_equiv {a : ℙ K (Fin 3 → K)} {F : MvPolynomial (Fin 3) K}
    {n : ℕ} {p : Fin n → ℙ K (Fin 3 → K)} (e : Equiv.Perm (Fin n)) :
    IsLineIntersections a F (p ∘ e) ↔ IsLineIntersections a F p := by
  have mp : ∀ (q : Fin n → ℙ K (Fin 3 → K)) (σ : Equiv.Perm (Fin n)),
      IsLineIntersections a F q → IsLineIntersections a F (q ∘ σ) := fun q σ hq ↦ by
    refine ⟨fun i ↦ hq.1 (σ i), fun u v hu hv huv ha ↦ ?_⟩
    obtain ⟨c, α, β, hne, hc, hpeq, hfac⟩ := hq.2 u v hu hv huv ha
    refine ⟨c, α ∘ σ, β ∘ σ, fun i ↦ hne (σ i), hc, fun i ↦ hpeq (σ i), ?_⟩
    rw [hfac]; congr 1
    exact (Equiv.prod_comp σ fun i ↦ MvPolynomial.C (β i) * MvPolynomial.X 0 -
      MvPolynomial.C (α i) * MvPolynomial.X 1).symm
  exact ⟨fun h ↦ by simpa [Function.comp_assoc] using mp (p ∘ e) e.symm h, mp p e⟩

/-- Side incidence, vertex avoidance, and multiplicative coordinate-ratio identity for
`pascalMap` on a hexagon whose opposite-pair sides are non-concurrent lines `a, b, c`. -/
theorem pascalMap_on_sides_props {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule)
    {p : Fin 6 → ℙ K (Fin 3 → K)} (hp : NoThreeCollinear p)
    (hp0 : p 0 ∈ dualLine a) (hp1 : p 1 ∈ dualLine a) (hp2 : p 2 ∈ dualLine b)
    (hp3 : p 3 ∈ dualLine b) (hp4 : p 4 ∈ dualLine c) (hp5 : p 5 ∈ dualLine c) :
    let hne := pairwise_ne_of_not_isConcurrent hnc
    let Ψ := pascalMap u₀ v₀ w₀ hp
    (Ψ 0 ∈ dualLine a ∧ Ψ 0 ≠ meetPoint hne.2.2 ∧ Ψ 0 ≠ meetPoint hne.1) ∧
    (Ψ 2 ∈ dualLine b ∧ Ψ 2 ≠ meetPoint hne.1 ∧ Ψ 2 ≠ meetPoint hne.2.1) ∧
    (Ψ 1 ∈ dualLine c ∧ Ψ 1 ≠ meetPoint hne.2.1 ∧ Ψ 1 ≠ meetPoint hne.2.2) ∧
    coordRatio u₀ v₀ (Ψ 0) * coordRatio v₀ w₀ (Ψ 2) * coordRatio w₀ u₀ (Ψ 1) =
      -(characteristicRatio u₀ v₀ ![p 0, p 1] * characteristicRatio v₀ w₀ ![p 2, p 3] *
        characteristicRatio w₀ u₀ ![p 4, p 5]) := by
  have ha : a = joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1)) := eq_joinLine_of_mem _ hp0 hp1
  have hb : b = joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3)) := eq_joinLine_of_mem _ hp2 hp3
  have hc : c = joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5)) := eq_joinLine_of_mem _ hp4 hp5
  subst ha; subst hb; subst hc
  have hmem := pascalMap_mem_and_off_vertices hp hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem
  exact ⟨hmem.1, hmem.2.2, hmem.2.1,
    coordRatio_pascalMap_mul hp hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem⟩

private lemma replaceFirstTwo_side_and_off {a u v : ℙ K (Fin 3 → K)} {n : ℕ} (hn : 2 ≤ n)
    {x : ℙ K (Fin 3 → K)} {p : Fin n → ℙ K (Fin 3 → K)}
    (hx : x ∈ dualLine a) (hxu : x ≠ u) (hxv : x ≠ v)
    (hp : ∀ i, p i ∈ dualLine a) (hpu : ∀ i, p i ≠ u) (hpv : ∀ i, p i ≠ v) :
    (∀ i, replaceFirstTwo hn x p i ∈ dualLine a) ∧
    (∀ i, replaceFirstTwo hn x p i ≠ u) ∧ (∀ i, replaceFirstTwo hn x p i ≠ v) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · by_cases h0 : i.1 = 0
    · simpa [replaceFirstTwo_def, h0] using hx
    · simpa [replaceFirstTwo_def, h0] using hp _
  · by_cases h0 : i.1 = 0
    · simpa [replaceFirstTwo_def, h0] using hxu
    · simpa [replaceFirstTwo_def, h0] using hpu _
  · by_cases h0 : i.1 = 0
    · simpa [replaceFirstTwo_def, h0] using hxv
    · simpa [replaceFirstTwo_def, h0] using hpv _

private lemma replaceFirstTwo_pascalMap_side_and_off {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule)
    {n : ℕ} (hn : 2 ≤ n) {p_a p_b p_c : Fin n → ℙ K (Fin 3 → K)}
    (hpa : ∀ i, p_a i ∈ dualLine a) (hpb : ∀ i, p_b i ∈ dualLine b)
    (hpc : ∀ i, p_c i ∈ dualLine c)
    (hpa_u : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hpa_v : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_v : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_w : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_w : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_u : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hp6 : NoThreeCollinear ![p_a ⟨0, by omega⟩, p_a ⟨1, by omega⟩, p_b ⟨0, by omega⟩,
      p_b ⟨1, by omega⟩, p_c ⟨0, by omega⟩, p_c ⟨1, by omega⟩]) :
    let hne := pairwise_ne_of_not_isConcurrent hnc
    ((∀ i, replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 0) p_a i ∈ dualLine a) ∧
      (∀ i, replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 0) p_a i ≠ meetPoint hne.2.2) ∧
      (∀ i, replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 0) p_a i ≠ meetPoint hne.1)) ∧
    ((∀ i, replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 2) p_b i ∈ dualLine b) ∧
      (∀ i, replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 2) p_b i ≠ meetPoint hne.1) ∧
      (∀ i, replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 2) p_b i ≠ meetPoint hne.2.1)) ∧
    ((∀ i, replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 1) p_c i ∈ dualLine c) ∧
      (∀ i, replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 1) p_c i ≠ meetPoint hne.2.1) ∧
      (∀ i, replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 1) p_c i ≠ meetPoint hne.2.2)) := by
  have hΨ := pascalMap_on_sides_props hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem hp6
    (hpa _) (hpa _) (hpb _) (hpb _) (hpc _) (hpc _)
  exact ⟨replaceFirstTwo_side_and_off hn hΨ.1.1 hΨ.1.2.1 hΨ.1.2.2 hpa hpa_u hpa_v,
    replaceFirstTwo_side_and_off hn hΨ.2.1.1 hΨ.2.1.2.1 hΨ.2.1.2.2 hpb hpb_v hpb_w,
    replaceFirstTwo_side_and_off hn hΨ.2.2.1.1 hΨ.2.2.1.2.1 hΨ.2.2.1.2.2 hpc hpc_w hpc_u⟩

/-- Replacing the first two points on each side of a non-concurrent triangle by the corresponding
Pascal mapping point negates `triangleCharacteristicProduct`. -/
theorem triangleCharacteristicProduct_replaceFirstTwo_pascalMap {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule)
    {n : ℕ} (hn : 2 ≤ n) {p_a p_b p_c : Fin n → ℙ K (Fin 3 → K)}
    (hpa : ∀ i, p_a i ∈ dualLine a) (hpb : ∀ i, p_b i ∈ dualLine b)
    (hpc : ∀ i, p_c i ∈ dualLine c)
    (hpa_u : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hpa_v : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_v : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_w : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_w : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_u : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hp6 : NoThreeCollinear ![p_a ⟨0, by omega⟩, p_a ⟨1, by omega⟩, p_b ⟨0, by omega⟩,
      p_b ⟨1, by omega⟩, p_c ⟨0, by omega⟩, p_c ⟨1, by omega⟩]) :
    triangleCharacteristicProduct hnc
        (replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 0) p_a)
        (replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 2) p_b)
        (replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 1) p_c) =
      -triangleCharacteristicProduct hnc p_a p_b p_c := by
  have hΨ := pascalMap_on_sides_props hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem hp6
    (hpa _) (hpa _) (hpb _) (hpb _) (hpc _) (hpc _)
  obtain ⟨⟨hqa, hqa_u, hqa_v⟩, ⟨hqb, hqb_v, hqb_w⟩, ⟨hqc, hqc_w, hqc_u⟩⟩ :=
    replaceFirstTwo_pascalMap_side_and_off hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem hn
      hpa hpb hpc hpa_u hpa_v hpb_v hpb_w hpc_w hpc_u hp6
  rw [← triangleCharacteristicProduct_eq_of_reps hnc hu₀ hv₀ hw₀
      hu₀_mem hv₀_mem hw₀_mem hqa hqb hqc hqa_u hqa_v hqb_v hqb_w hqc_w hqc_u,
    ← triangleCharacteristicProduct_eq_of_reps hnc hu₀ hv₀ hw₀
      hu₀_mem hv₀_mem hw₀_mem hpa hpb hpc hpa_u hpa_v hpb_v hpb_w hpc_w hpc_u]
  simp only [characteristicRatio_def]
  rw [prod_fin_split_one hn, prod_fin_split_one hn, prod_fin_split_one hn,
    prod_fin_split_two hn, prod_fin_split_two hn, prod_fin_split_two hn]
  simp only [replaceFirstTwo_zero, replaceFirstTwo_succ]
  have hmul : coordRatio u₀ v₀ (pascalMap u₀ v₀ w₀ hp6 0) *
      coordRatio v₀ w₀ (pascalMap u₀ v₀ w₀ hp6 2) *
      coordRatio w₀ u₀ (pascalMap u₀ v₀ w₀ hp6 1) =
      -((coordRatio u₀ v₀ (p_a ⟨0, by omega⟩) * coordRatio u₀ v₀ (p_a ⟨1, by omega⟩)) *
        (coordRatio v₀ w₀ (p_b ⟨0, by omega⟩) * coordRatio v₀ w₀ (p_b ⟨1, by omega⟩)) *
        (coordRatio w₀ u₀ (p_c ⟨0, by omega⟩) * coordRatio w₀ u₀ (p_c ⟨1, by omega⟩))) := by
    simpa [characteristicRatio_def, Fin.prod_univ_two] using hΨ.2.2.2
  calc (coordRatio u₀ v₀ (pascalMap u₀ v₀ w₀ hp6 0) *
          ∏ j : Fin (n - 2), coordRatio u₀ v₀ (p_a ⟨j.1 + 2, by omega⟩)) *
        (coordRatio v₀ w₀ (pascalMap u₀ v₀ w₀ hp6 2) *
          ∏ j : Fin (n - 2), coordRatio v₀ w₀ (p_b ⟨j.1 + 2, by omega⟩)) *
        (coordRatio w₀ u₀ (pascalMap u₀ v₀ w₀ hp6 1) *
          ∏ j : Fin (n - 2), coordRatio w₀ u₀ (p_c ⟨j.1 + 2, by omega⟩))
      = (coordRatio u₀ v₀ (pascalMap u₀ v₀ w₀ hp6 0) *
          coordRatio v₀ w₀ (pascalMap u₀ v₀ w₀ hp6 2) *
          coordRatio w₀ u₀ (pascalMap u₀ v₀ w₀ hp6 1)) *
        ((∏ j : Fin (n - 2), coordRatio u₀ v₀ (p_a ⟨j.1 + 2, by omega⟩)) *
          (∏ j : Fin (n - 2), coordRatio v₀ w₀ (p_b ⟨j.1 + 2, by omega⟩)) *
          (∏ j : Fin (n - 2), coordRatio w₀ u₀ (p_c ⟨j.1 + 2, by omega⟩))) := by ring
    _ = _ := by rw [hmul]; ring

private lemma neg_one_pow_succ_sub {n : ℕ} (hn : 2 ≤ n) :
    (-1 : K) ^ n = -((-1 : K) ^ (n - 1)) := by
  have hn1 : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hn1, pow_succ]
  ring

private lemma align_subset_perms {n : ℕ} (hn : 2 ≤ n) {p_a p_b p_c : Fin n → ℙ K (Fin 3 → K)}
    {S : Fin 6 → Fin 3 × Fin n}
    (hS : NoThreeCollinear (fun k ↦ ![p_a, p_b, p_c] (S k).1 (S k).2))
    {σ : Equiv.Perm (Fin 6)}
    (h0 : (S (σ 0)).1 = 0) (h1 : (S (σ 1)).1 = 0) (h2 : (S (σ 2)).1 = 1)
    (h3 : (S (σ 3)).1 = 1) (h4 : (S (σ 4)).1 = 2) (h5 : (S (σ 5)).1 = 2) :
    ∃ (e_a e_b e_c : Equiv.Perm (Fin n)),
      e_a ⟨0, by omega⟩ = (S (σ 0)).2 ∧ e_a ⟨1, by omega⟩ = (S (σ 1)).2 ∧
      e_b ⟨0, by omega⟩ = (S (σ 2)).2 ∧ e_b ⟨1, by omega⟩ = (S (σ 3)).2 ∧
      e_c ⟨0, by omega⟩ = (S (σ 4)).2 ∧ e_c ⟨1, by omega⟩ = (S (σ 5)).2 ∧
      (fun k ↦ ![p_a, p_b, p_c] (S (σ k)).1 (S (σ k)).2) =
        ![(p_a ∘ e_a) ⟨0, by omega⟩, (p_a ∘ e_a) ⟨1, by omega⟩,
          (p_b ∘ e_b) ⟨0, by omega⟩, (p_b ∘ e_b) ⟨1, by omega⟩,
          (p_c ∘ e_c) ⟨0, by omega⟩, (p_c ∘ e_c) ⟨1, by omega⟩] := by
  have hSσ := noThreeCollinear_comp_equiv hS σ
  obtain ⟨e_a, hea0, hea1⟩ := exists_perm_first_two hn (i₀ := (S (σ 0)).2) (i₁ := (S (σ 1)).2)
    (fun heq ↦ hSσ.1.ne (by decide : (0 : Fin 6) ≠ 1) (by dsimp [Function.comp]; rw [h0, h1, heq]))
  obtain ⟨e_b, heb0, heb1⟩ := exists_perm_first_two hn (i₀ := (S (σ 2)).2) (i₁ := (S (σ 3)).2)
    (fun heq ↦ hSσ.1.ne (by decide : (2 : Fin 6) ≠ 3) (by dsimp [Function.comp]; rw [h2, h3, heq]))
  obtain ⟨e_c, hec0, hec1⟩ := exists_perm_first_two hn (i₀ := (S (σ 4)).2) (i₁ := (S (σ 5)).2)
    (fun heq ↦ hSσ.1.ne (by decide : (4 : Fin 6) ≠ 5) (by dsimp [Function.comp]; rw [h4, h5, heq]))
  refine ⟨e_a, e_b, e_c, hea0, hea1, heb0, heb1, hec0, hec1, funext fun k ↦ ?_⟩
  fin_cases k <;> simp [Function.comp, hea0, hea1, heb0, heb1, hec0, hec1, h0, h1, h2, h3, h4, h5]

/-- Multiplicity-aware higher-degree Pascal-type theorem (unconditional equivalence for all
`2 ≤ n`, hence all `n ≥ 3`): `n` points per side avoiding triangle vertices arise as
`IsLineIntersections` of a degree-`n` curve iff replacing the first two points per side (assuming
they satisfy `NoThreeCollinear`) by `pascalMap` yields `IsLineIntersections` of a degree-`(n - 1)`
curve. -/
theorem pascal_type_theorem_isLineIntersections {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule)
    {n : ℕ} (hn : 2 ≤ n) {p_a p_b p_c : Fin n → ℙ K (Fin 3 → K)}
    (hpa : ∀ i, p_a i ∈ dualLine a) (hpb : ∀ i, p_b i ∈ dualLine b)
    (hpc : ∀ i, p_c i ∈ dualLine c)
    (hpa_u : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hpa_v : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_v : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_w : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_w : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_u : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hp6 : NoThreeCollinear ![p_a ⟨0, by omega⟩, p_a ⟨1, by omega⟩, p_b ⟨0, by omega⟩,
      p_b ⟨1, by omega⟩, p_c ⟨0, by omega⟩, p_c ⟨1, by omega⟩]) :
    (∃ F : MvPolynomial (Fin 3) K, F ≠ 0 ∧ F.IsHomogeneous n ∧
        meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2 ∉ curveZeroLocus F ∧
        meetPoint (pairwise_ne_of_not_isConcurrent hnc).1 ∉ curveZeroLocus F ∧
        meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1 ∉ curveZeroLocus F ∧
        IsLineIntersections a F p_a ∧ IsLineIntersections b F p_b ∧
        IsLineIntersections c F p_c) ↔
      (∃ G : MvPolynomial (Fin 3) K, G ≠ 0 ∧ G.IsHomogeneous (n - 1) ∧
        meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2 ∉ curveZeroLocus G ∧
        meetPoint (pairwise_ne_of_not_isConcurrent hnc).1 ∉ curveZeroLocus G ∧
        meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1 ∉ curveZeroLocus G ∧
        IsLineIntersections a G (replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 0) p_a) ∧
        IsLineIntersections b G (replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 2) p_b) ∧
        IsLineIntersections c G (replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 1) p_c)) := by
  obtain ⟨⟨hqa, hqa_u, hqa_v⟩, ⟨hqb, hqb_v, hqb_w⟩, ⟨hqc, hqc_w, hqc_u⟩⟩ :=
    replaceFirstTwo_pascalMap_side_and_off hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem hn
      hpa hpb hpc hpa_u hpa_v hpb_v hpb_w hpc_w hpc_u hp6
  rw [exists_curve_of_triangleCharacteristicProduct_eq_neg_one_pow hnc (by omega)
      hpa hpb hpc hpa_u hpa_v hpb_v hpb_w hpc_w hpc_u,
    exists_curve_of_triangleCharacteristicProduct_eq_neg_one_pow hnc (by omega)
      hqa hqb hqc hqa_u hqa_v hqb_v hqb_w hqc_w hqc_u,
    triangleCharacteristicProduct_replaceFirstTwo_pascalMap hnc hu₀ hv₀ hw₀
      hu₀_mem hv₀_mem hw₀_mem hn hpa hpb hpc hpa_u hpa_v hpb_v hpb_w hpc_w hpc_u hp6,
    neg_one_pow_succ_sub hn]
  exact ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [← h, neg_neg]⟩

/-- General-subset multiplicity-aware higher-degree Pascal-type theorem (`2 ≤ n`): for ANY six
points `S : Fin 6 → Fin 3 × Fin n` satisfying `NoThreeCollinear` among `3n` intersections avoiding
vertices, a side-grouping permutation `σ` exists, and for every such `σ` there exist side
alignments `e_a, e_b, e_c` under which the degree-`n` and degree-`(n - 1)` `IsLineIntersections`
conditions are equivalent. -/
theorem pascal_type_theorem_isLineIntersections_subset {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule)
    {n : ℕ} (hn : 2 ≤ n) {p_a p_b p_c : Fin n → ℙ K (Fin 3 → K)}
    (hpa : ∀ i, p_a i ∈ dualLine a) (hpb : ∀ i, p_b i ∈ dualLine b)
    (hpc : ∀ i, p_c i ∈ dualLine c)
    (hpa_u : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hpa_v : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_v : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_w : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_w : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_u : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    {S : Fin 6 → Fin 3 × Fin n}
    (hS : NoThreeCollinear (fun k ↦ ![p_a, p_b, p_c] (S k).1 (S k).2)) :
    (∃ σ : Equiv.Perm (Fin 6),
      (S (σ 0)).1 = 0 ∧ (S (σ 1)).1 = 0 ∧ (S (σ 2)).1 = 1 ∧
      (S (σ 3)).1 = 1 ∧ (S (σ 4)).1 = 2 ∧ (S (σ 5)).1 = 2) ∧
    ∀ (σ : Equiv.Perm (Fin 6)),
      (S (σ 0)).1 = 0 → (S (σ 1)).1 = 0 → (S (σ 2)).1 = 1 →
      (S (σ 3)).1 = 1 → (S (σ 4)).1 = 2 → (S (σ 5)).1 = 2 →
      ∃ (e_a e_b e_c : Equiv.Perm (Fin n)),
        e_a ⟨0, by omega⟩ = (S (σ 0)).2 ∧ e_a ⟨1, by omega⟩ = (S (σ 1)).2 ∧
        e_b ⟨0, by omega⟩ = (S (σ 2)).2 ∧ e_b ⟨1, by omega⟩ = (S (σ 3)).2 ∧
        e_c ⟨0, by omega⟩ = (S (σ 4)).2 ∧ e_c ⟨1, by omega⟩ = (S (σ 5)).2 ∧
        ((∃ F : MvPolynomial (Fin 3) K, F ≠ 0 ∧ F.IsHomogeneous n ∧
            meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2 ∉ curveZeroLocus F ∧
            meetPoint (pairwise_ne_of_not_isConcurrent hnc).1 ∉ curveZeroLocus F ∧
            meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1 ∉ curveZeroLocus F ∧
            IsLineIntersections a F p_a ∧ IsLineIntersections b F p_b ∧
            IsLineIntersections c F p_c) ↔
          (∃ G : MvPolynomial (Fin 3) K, G ≠ 0 ∧ G.IsHomogeneous (n - 1) ∧
            meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2 ∉ curveZeroLocus G ∧
            meetPoint (pairwise_ne_of_not_isConcurrent hnc).1 ∉ curveZeroLocus G ∧
            meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1 ∉ curveZeroLocus G ∧
            IsLineIntersections a G (replaceFirstTwo hn
              (pascalMap u₀ v₀ w₀ (noThreeCollinear_comp_equiv hS σ) 0) (p_a ∘ e_a)) ∧
            IsLineIntersections b G (replaceFirstTwo hn
              (pascalMap u₀ v₀ w₀ (noThreeCollinear_comp_equiv hS σ) 2) (p_b ∘ e_b)) ∧
            IsLineIntersections c G (replaceFirstTwo hn
              (pascalMap u₀ v₀ w₀ (noThreeCollinear_comp_equiv hS σ) 1) (p_c ∘ e_c)))) := by
  refine ⟨exists_side_grouping_of_noThreeCollinear hpa hpb hpc hS,
    fun σ h0 h1 h2 h3 h4 h5 ↦ ?_⟩
  obtain ⟨e_a, e_b, e_c, hea0, hea1, heb0, heb1, hec0, hec1, hfun_eq⟩ :=
    align_subset_perms hn hS h0 h1 h2 h3 h4 h5
  have hSσ := noThreeCollinear_comp_equiv hS σ
  have hp6 : NoThreeCollinear ![(p_a ∘ e_a) ⟨0, by omega⟩, (p_a ∘ e_a) ⟨1, by omega⟩,
      (p_b ∘ e_b) ⟨0, by omega⟩, (p_b ∘ e_b) ⟨1, by omega⟩,
      (p_c ∘ e_c) ⟨0, by omega⟩, (p_c ∘ e_c) ⟨1, by omega⟩] := hfun_eq ▸ hSσ
  have hΨeq : pascalMap u₀ v₀ w₀ hSσ = pascalMap u₀ v₀ w₀ hp6 := by congr 1
  refine ⟨e_a, e_b, e_c, hea0, hea1, heb0, heb1, hec0, hec1, ?_⟩
  have hmain := pascal_type_theorem_isLineIntersections hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem hn
    (p_a := p_a ∘ e_a) (p_b := p_b ∘ e_b) (p_c := p_c ∘ e_c)
    (fun i ↦ hpa (e_a i)) (fun i ↦ hpb (e_b i)) (fun i ↦ hpc (e_c i))
    (fun i ↦ hpa_u (e_a i)) (fun i ↦ hpa_v (e_a i)) (fun i ↦ hpb_v (e_b i))
    (fun i ↦ hpb_w (e_b i)) (fun i ↦ hpc_w (e_c i)) (fun i ↦ hpc_u (e_c i)) hp6
  rw [hΨeq, ← hmain]
  exact ⟨fun ⟨F, hF0, hF, hu, hv, hw, hia, hib, hic⟩ ↦ ⟨F, hF0, hF, hu, hv, hw,
      (isLineIntersections_comp_equiv e_a).mpr hia, (isLineIntersections_comp_equiv e_b).mpr hib,
      (isLineIntersections_comp_equiv e_c).mpr hic⟩,
    fun ⟨F, hF0, hF, hu, hv, hw, hia, hib, hic⟩ ↦ ⟨F, hF0, hF, hu, hv, hw,
      (isLineIntersections_comp_equiv e_a).mp hia, (isLineIntersections_comp_equiv e_b).mp hib,
      (isLineIntersections_comp_equiv e_c).mp hic⟩⟩

/-- Set-theoretic repaired higher-degree Pascal-type theorem (unconditional forward direction,
all `2 ≤ n`): holds even if a Pascal mapping point coincides with a remaining point. -/
theorem pascal_type_theorem_repaired_forward {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule)
    {n : ℕ} (hn : 2 ≤ n) {p_a p_b p_c : Fin n → ℙ K (Fin 3 → K)}
    (hpa : ∀ i, p_a i ∈ dualLine a) (hpb : ∀ i, p_b i ∈ dualLine b)
    (hpc : ∀ i, p_c i ∈ dualLine c)
    (hpa_pair : Pairwise (fun i j ↦ p_a i ≠ p_a j))
    (hpb_pair : Pairwise (fun i j ↦ p_b i ≠ p_b j))
    (hpc_pair : Pairwise (fun i j ↦ p_c i ≠ p_c j))
    (hpa_u : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hpa_v : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_v : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_w : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_w : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_u : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hp6 : NoThreeCollinear ![p_a ⟨0, by omega⟩, p_a ⟨1, by omega⟩, p_b ⟨0, by omega⟩,
      p_b ⟨1, by omega⟩, p_c ⟨0, by omega⟩, p_c ⟨1, by omega⟩])
    {F : MvPolynomial (Fin 3) K} (hF0 : F ≠ 0) (hF : F.IsHomogeneous n)
    (hna : ¬ IsLineComponent a F) (hnb : ¬ IsLineComponent b F) (hnc' : ¬ IsLineComponent c F)
    (hpa_c : ∀ i, p_a i ∈ curveZeroLocus F) (hpb_c : ∀ i, p_b i ∈ curveZeroLocus F)
    (hpc_c : ∀ i, p_c i ∈ curveZeroLocus F) :
    ∃ G : MvPolynomial (Fin 3) K, G ≠ 0 ∧ G.IsHomogeneous (n - 1) ∧
      ¬ IsLineComponent a G ∧ ¬ IsLineComponent b G ∧ ¬ IsLineComponent c G ∧
      (∀ i, replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 0) p_a i ∈ curveZeroLocus G) ∧
      (∀ i, replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 2) p_b i ∈ curveZeroLocus G) ∧
      (∀ i, replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 1) p_c i ∈ curveZeroLocus G) := by
  have hprod : triangleCharacteristicProduct hnc p_a p_b p_c = (-1 : K) ^ n :=
    (exists_curve_of_pairwise_ne_iff hnc (by omega) hpa hpb hpc hpa_pair hpb_pair hpc_pair
      hpa_u hpa_v hpb_v hpb_w hpc_w hpc_u).mp ⟨F, hF0, hF, hna, hnb, hnc', hpa_c, hpb_c, hpc_c⟩
  obtain ⟨⟨hqa, hqa_u, hqa_v⟩, ⟨hqb, hqb_v, hqb_w⟩, ⟨hqc, hqc_w, hqc_u⟩⟩ :=
    replaceFirstTwo_pascalMap_side_and_off hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem hn
      hpa hpb hpc hpa_u hpa_v hpb_v hpb_w hpc_w hpc_u hp6
  have hprod' : triangleCharacteristicProduct hnc
      (replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 0) p_a)
      (replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 2) p_b)
      (replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 1) p_c) = (-1 : K) ^ (n - 1) := by
    rw [triangleCharacteristicProduct_replaceFirstTwo_pascalMap hnc hu₀ hv₀ hw₀
      hu₀_mem hv₀_mem hw₀_mem hn hpa hpb hpc hpa_u hpa_v hpb_v hpb_w hpc_w hpc_u hp6,
      hprod, neg_one_pow_succ_sub hn, neg_neg]
  obtain ⟨G, hG0, hG, _, _, _, hia, hib, hic⟩ :=
    (exists_curve_of_triangleCharacteristicProduct_eq_neg_one_pow hnc (by omega)
      hqa hqb hqc hqa_u hqa_v hqb_v hqb_w hqc_w hqc_u).mpr hprod'
  exact ⟨G, hG0, hG, hia.not_isLineComponent, hib.not_isLineComponent, hic.not_isLineComponent,
    fun i ↦ hia.mem_curveZeroLocus hG i, fun i ↦ hib.mem_curveZeroLocus hG i,
    fun i ↦ hic.mem_curveZeroLocus hG i⟩

/-- Set-theoretic repaired higher-degree Pascal-type theorem (equivalence, all `2 ≤ n`): when the
`n` points per side and the `n - 1` reduced points per side are each pairwise distinct (avoiding
vertices), a degree-`n` curve without components `a, b, c` passes through the `3n` points iff a
degree-`(n - 1)` curve without components `a, b, c` passes through the `3(n - 1)` reduced points.
-/
theorem pascal_type_theorem_repaired {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule)
    {n : ℕ} (hn : 2 ≤ n) {p_a p_b p_c : Fin n → ℙ K (Fin 3 → K)}
    (hpa : ∀ i, p_a i ∈ dualLine a) (hpb : ∀ i, p_b i ∈ dualLine b)
    (hpc : ∀ i, p_c i ∈ dualLine c)
    (hpa_pair : Pairwise (fun i j ↦ p_a i ≠ p_a j))
    (hpb_pair : Pairwise (fun i j ↦ p_b i ≠ p_b j))
    (hpc_pair : Pairwise (fun i j ↦ p_c i ≠ p_c j))
    (hpa_u : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hpa_v : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_v : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_w : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_w : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_u : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hp6 : NoThreeCollinear ![p_a ⟨0, by omega⟩, p_a ⟨1, by omega⟩, p_b ⟨0, by omega⟩,
      p_b ⟨1, by omega⟩, p_c ⟨0, by omega⟩, p_c ⟨1, by omega⟩])
    (hqa_pair : Pairwise (fun i j ↦ replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 0) p_a i ≠
      replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 0) p_a j))
    (hqb_pair : Pairwise (fun i j ↦ replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 2) p_b i ≠
      replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 2) p_b j))
    (hqc_pair : Pairwise (fun i j ↦ replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 1) p_c i ≠
      replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 1) p_c j)) :
    (∃ F : MvPolynomial (Fin 3) K, F ≠ 0 ∧ F.IsHomogeneous n ∧
        ¬ IsLineComponent a F ∧ ¬ IsLineComponent b F ∧ ¬ IsLineComponent c F ∧
        (∀ i, p_a i ∈ curveZeroLocus F) ∧ (∀ i, p_b i ∈ curveZeroLocus F) ∧
        (∀ i, p_c i ∈ curveZeroLocus F)) ↔
      (∃ G : MvPolynomial (Fin 3) K, G ≠ 0 ∧ G.IsHomogeneous (n - 1) ∧
        ¬ IsLineComponent a G ∧ ¬ IsLineComponent b G ∧ ¬ IsLineComponent c G ∧
        (∀ i, replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 0) p_a i ∈ curveZeroLocus G) ∧
        (∀ i, replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 2) p_b i ∈ curveZeroLocus G) ∧
        (∀ i, replaceFirstTwo hn (pascalMap u₀ v₀ w₀ hp6 1) p_c i ∈ curveZeroLocus G)) := by
  obtain ⟨⟨hqa, hqa_u, hqa_v⟩, ⟨hqb, hqb_v, hqb_w⟩, ⟨hqc, hqc_w, hqc_u⟩⟩ :=
    replaceFirstTwo_pascalMap_side_and_off hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem hn
      hpa hpb hpc hpa_u hpa_v hpb_v hpb_w hpc_w hpc_u hp6
  rw [exists_curve_of_pairwise_ne_iff hnc (by omega) hpa hpb hpc hpa_pair hpb_pair hpc_pair
      hpa_u hpa_v hpb_v hpb_w hpc_w hpc_u,
    exists_curve_of_pairwise_ne_iff hnc (by omega) hqa hqb hqc hqa_pair hqb_pair hqc_pair
      hqa_u hqa_v hqb_v hqb_w hqc_w hqc_u,
    triangleCharacteristicProduct_replaceFirstTwo_pascalMap hnc hu₀ hv₀ hw₀
      hu₀_mem hv₀_mem hw₀_mem hn hpa hpb hpc hpa_u hpa_v hpb_v hpb_w hpc_w hpc_u hp6,
    neg_one_pow_succ_sub hn]
  exact ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [← h, neg_neg]⟩

/-- Ordered form of the generalization of Pascal's theorem to cubics (`n = 3`): the three Pascal
mapping points together with `p_a 2, p_b 2, p_c 2` lie on a conic without components `a, b, c`. -/
theorem cubic_pascal_theorem_ordered {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule)
    {p_a p_b p_c : Fin 3 → ℙ K (Fin 3 → K)}
    (hpa : ∀ i, p_a i ∈ dualLine a) (hpb : ∀ i, p_b i ∈ dualLine b)
    (hpc : ∀ i, p_c i ∈ dualLine c)
    (hpa_pair : Pairwise (fun i j ↦ p_a i ≠ p_a j))
    (hpb_pair : Pairwise (fun i j ↦ p_b i ≠ p_b j))
    (hpc_pair : Pairwise (fun i j ↦ p_c i ≠ p_c j))
    (hpa_u : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hpa_v : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_v : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_w : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_w : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_u : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hp6 : NoThreeCollinear ![p_a 0, p_a 1, p_b 0, p_b 1, p_c 0, p_c 1])
    {F : MvPolynomial (Fin 3) K} (hF0 : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hna : ¬ IsLineComponent a F) (hnb : ¬ IsLineComponent b F) (hnc' : ¬ IsLineComponent c F)
    (hpa_c : ∀ i, p_a i ∈ curveZeroLocus F) (hpb_c : ∀ i, p_b i ∈ curveZeroLocus F)
    (hpc_c : ∀ i, p_c i ∈ curveZeroLocus F) :
    ∃ G : MvPolynomial (Fin 3) K, G ≠ 0 ∧ G.IsHomogeneous 2 ∧
      ¬ IsLineComponent a G ∧ ¬ IsLineComponent b G ∧ ¬ IsLineComponent c G ∧
      pascalMap u₀ v₀ w₀ hp6 0 ∈ curveZeroLocus G ∧ p_a 2 ∈ curveZeroLocus G ∧
      pascalMap u₀ v₀ w₀ hp6 2 ∈ curveZeroLocus G ∧ p_b 2 ∈ curveZeroLocus G ∧
      pascalMap u₀ v₀ w₀ hp6 1 ∈ curveZeroLocus G ∧ p_c 2 ∈ curveZeroLocus G := by
  obtain ⟨G, hG0, hG, hGa, hGb, hGc, hqa, hqb, hqc⟩ :=
    pascal_type_theorem_repaired_forward hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem
      (by decide : 2 ≤ 3) hpa hpb hpc hpa_pair hpb_pair hpc_pair
      hpa_u hpa_v hpb_v hpb_w hpc_w hpc_u hp6 hF0 hF hna hnb hnc' hpa_c hpb_c hpc_c
  exact ⟨G, hG0, hG, hGa, hGb, hGc, hqa 0, hqa 1, hqb 0, hqb 1, hqc 0, hqc 1⟩

private lemma nine_distinct_off_vertices {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {F : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous 3)
    (hna : ¬ IsLineComponent a F) (hnb : ¬ IsLineComponent b F) (hnc' : ¬ IsLineComponent c F)
    {p_a p_b p_c : Fin 3 → ℙ K (Fin 3 → K)}
    (hpa : ∀ i, p_a i ∈ dualLine a) (hpb : ∀ i, p_b i ∈ dualLine b)
    (hpc : ∀ i, p_c i ∈ dualLine c)
    (hpa_c : ∀ i, p_a i ∈ curveZeroLocus F) (hpb_c : ∀ i, p_b i ∈ curveZeroLocus F)
    (hpc_c : ∀ i, p_c i ∈ curveZeroLocus F)
    (hinj : Function.Injective (fun x : Fin 3 × Fin 3 ↦ ![p_a, p_b, p_c] x.1 x.2)) :
    let hne := pairwise_ne_of_not_isConcurrent hnc
    (∀ i, p_a i ≠ meetPoint hne.2.2) ∧ (∀ i, p_a i ≠ meetPoint hne.1) ∧
    (∀ i, p_b i ≠ meetPoint hne.1) ∧ (∀ i, p_b i ≠ meetPoint hne.2.1) ∧
    (∀ i, p_c i ≠ meetPoint hne.2.1) ∧ (∀ i, p_c i ≠ meetPoint hne.2.2) := by
  have haux : ∀ {l : ℙ K (Fin 3 → K)} (s t : Fin 3) (_ : s ≠ t)
      (v : ℙ K (Fin 3 → K)), ¬ IsLineComponent l F →
      (∀ j, ![p_a, p_b, p_c] t j ∈ dualLine l) →
      (∀ j, ![p_a, p_b, p_c] t j ∈ curveZeroLocus F) →
      (∀ i, ![p_a, p_b, p_c] s i ∈ curveZeroLocus F) →
      v ∈ dualLine l → ∀ i, ![p_a, p_b, p_c] s i ≠ v := by
    intro l s t hst v hnl htl htc hsc hvl i hiv
    apply hnl
    refine isLineComponent_of_vanishes_on_more_than_deg (d := 3) hF
      (p := Fin.cons v (![p_a, p_b, p_c] t))
      (fun k ↦ Fin.cases hvl htl k) (fun k ↦ Fin.cases (hiv ▸ hsc i) htc k) ?_
    intro x y hxy heq
    cases x using Fin.cases with
    | zero =>
      cases y using Fin.cases with
      | zero => exact hxy rfl
      | succ y' =>
        exact hst (congrArg Prod.fst (@hinj (s, i) (t, y') (hiv.trans (by simpa using heq))))
    | succ x' =>
      cases y using Fin.cases with
      | zero =>
        have h' : ![p_a, p_b, p_c] t x' = v := by simpa using heq
        exact hst (congrArg Prod.fst (@hinj (t, x') (s, i) (h'.trans hiv.symm))).symm
      | succ y' =>
        exact hxy (congrArg Fin.succ (congrArg Prod.snd
          (@hinj (t, x') (t, y') (by simpa using heq))))
  let hne := pairwise_ne_of_not_isConcurrent hnc
  exact ⟨haux 0 2 (by decide) _ hnc' hpc hpc_c hpa_c (meetPoint_mem_left hne.2.2),
    haux 0 1 (by decide) _ hnb hpb hpb_c hpa_c (meetPoint_mem_right hne.1),
    haux 1 0 (by decide) _ hna hpa hpa_c hpb_c (meetPoint_mem_left hne.1),
    haux 1 2 (by decide) _ hnc' hpc hpc_c hpb_c (meetPoint_mem_right hne.2.1),
    haux 2 1 (by decide) _ hnb hpb hpb_c hpc_c (meetPoint_mem_left hne.2.1),
    haux 2 0 (by decide) _ hna hpa hpa_c hpc_c (meetPoint_mem_right hne.2.2)⟩

/-- Generalization of Pascal's theorem to cubics (full subset quantification): given nine distinct
intersections of a cubic `F` with non-concurrent lines `a, b, c` (none a component of `F`), for
any six chosen points `S : Fin 6 → Fin 3 × Fin 3` with no three collinear, a side-grouping
permutation `σ` exists, and for every such `σ` the three Pascal mapping points and the remaining
three intersections lie on a conic having none of `a, b, c` as a component. -/
theorem cubic_pascal_theorem {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule)
    {p_a p_b p_c : Fin 3 → ℙ K (Fin 3 → K)}
    (hpa : ∀ i, p_a i ∈ dualLine a) (hpb : ∀ i, p_b i ∈ dualLine b)
    (hpc : ∀ i, p_c i ∈ dualLine c)
    (hinj : Function.Injective (fun x : Fin 3 × Fin 3 ↦ ![p_a, p_b, p_c] x.1 x.2))
    {F : MvPolynomial (Fin 3) K} (hF0 : F ≠ 0) (hF : F.IsHomogeneous 3)
    (hna : ¬ IsLineComponent a F) (hnb : ¬ IsLineComponent b F) (hnc' : ¬ IsLineComponent c F)
    (hpa_c : ∀ i, p_a i ∈ curveZeroLocus F) (hpb_c : ∀ i, p_b i ∈ curveZeroLocus F)
    (hpc_c : ∀ i, p_c i ∈ curveZeroLocus F)
    {S : Fin 6 → Fin 3 × Fin 3}
    (hS : NoThreeCollinear (fun k ↦ ![p_a, p_b, p_c] (S k).1 (S k).2)) :
    (∃ σ : Equiv.Perm (Fin 6),
      (S (σ 0)).1 = 0 ∧ (S (σ 1)).1 = 0 ∧ (S (σ 2)).1 = 1 ∧
      (S (σ 3)).1 = 1 ∧ (S (σ 4)).1 = 2 ∧ (S (σ 5)).1 = 2) ∧
    ∀ (σ : Equiv.Perm (Fin 6)),
      (S (σ 0)).1 = 0 → (S (σ 1)).1 = 0 → (S (σ 2)).1 = 1 →
      (S (σ 3)).1 = 1 → (S (σ 4)).1 = 2 → (S (σ 5)).1 = 2 →
      ∃ G : MvPolynomial (Fin 3) K, G ≠ 0 ∧ G.IsHomogeneous 2 ∧
        ¬ IsLineComponent a G ∧ ¬ IsLineComponent b G ∧ ¬ IsLineComponent c G ∧
        (∀ j : Fin 3, pascalMap u₀ v₀ w₀ (noThreeCollinear_comp_equiv hS σ) j ∈ curveZeroLocus G) ∧
        (∀ x : Fin 3 × Fin 3, x ∉ Set.range S →
          ![p_a, p_b, p_c] x.1 x.2 ∈ curveZeroLocus G) := by
  obtain ⟨hpa_u, hpa_v, hpb_v, hpb_w, hpc_w, hpc_u⟩ :=
    nine_distinct_off_vertices hnc hF hna hnb hnc' hpa hpb hpc hpa_c hpb_c hpc_c hinj
  refine ⟨exists_side_grouping_of_noThreeCollinear hpa hpb hpc hS,
    fun σ h0 h1 h2 h3 h4 h5 ↦ ?_⟩
  obtain ⟨e_a, e_b, e_c, hea0, hea1, heb0, heb1, hec0, hec1, hfun_eq⟩ :=
    align_subset_perms (by decide : 2 ≤ 3) hS h0 h1 h2 h3 h4 h5
  have hSσ := noThreeCollinear_comp_equiv hS σ
  have hp6 : NoThreeCollinear ![(p_a ∘ e_a) 0, (p_a ∘ e_a) 1, (p_b ∘ e_b) 0, (p_b ∘ e_b) 1,
      (p_c ∘ e_c) 0, (p_c ∘ e_c) 1] := hfun_eq ▸ hSσ
  have hΨeq : pascalMap u₀ v₀ w₀ hSσ = pascalMap u₀ v₀ w₀ hp6 := by congr 1
  have hpair_s : ∀ (s : Fin 3) (e : Equiv.Perm (Fin 3)),
      Pairwise (fun i j ↦ (![p_a, p_b, p_c] s ∘ e) i ≠ (![p_a, p_b, p_c] s ∘ e) j) :=
    fun s e i j hij heq ↦ hij (e.injective (congrArg Prod.snd (@hinj (s, e i) (s, e j) heq)))
  obtain ⟨G, hG0, hG, hGa, hGb, hGc, hΨ0, ha2, hΨ2, hb2, hΨ1, hc2⟩ :=
    cubic_pascal_theorem_ordered hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem
      (fun i ↦ hpa (e_a i)) (fun i ↦ hpb (e_b i)) (fun i ↦ hpc (e_c i))
      (hpair_s 0 e_a) (hpair_s 1 e_b) (hpair_s 2 e_c)
      (fun i ↦ hpa_u (e_a i)) (fun i ↦ hpa_v (e_a i)) (fun i ↦ hpb_v (e_b i))
      (fun i ↦ hpb_w (e_b i)) (fun i ↦ hpc_w (e_c i)) (fun i ↦ hpc_u (e_c i)) hp6
      hF0 hF hna hnb hnc' (fun i ↦ hpa_c (e_a i)) (fun i ↦ hpb_c (e_b i)) (fun i ↦ hpc_c (e_c i))
  refine ⟨G, hG0, hG, hGa, hGb, hGc, fun j ↦ by rw [hΨeq]; fin_cases j <;> assumption,
    fun ⟨s, idx⟩ hnot ↦ ?_⟩
  have hidx_eq : ∀ (e : Equiv.Perm (Fin 3)) (k₀ k₁ : Fin 6),
      (S (σ k₀)).1 = s → (S (σ k₁)).1 = s → e 0 = (S (σ k₀)).2 → e 1 = (S (σ k₁)).2 →
      idx = e 2 := fun e k₀ k₁ hk0 hk1 he0 he1 ↦ by
    have hi : e.symm idx = 0 ∨ e.symm idx = 1 ∨ e.symm idx = 2 := by omega
    rcases hi with h | h | h
    · exfalso; apply hnot; exact ⟨σ k₀, Prod.ext hk0 (by simpa [he0] using congrArg e h.symm)⟩
    · exfalso; apply hnot; exact ⟨σ k₁, Prod.ext hk1 (by simpa [he1] using congrArg e h.symm)⟩
    · simpa using congrArg e h
  fin_cases s
  · simpa [hidx_eq e_a 0 1 h0 h1 hea0 hea1] using ha2
  · simpa [hidx_eq e_b 2 3 h2 h3 heb0 heb1] using hb2
  · simpa [hidx_eq e_c 4 5 h4 h5 hec0 hec1] using hc2

end HigherDegreePascal

end Papers.arxiv_1201_1344
