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

public import Papers.arxiv_1201_1344.PascalTheorem

/-!
# Worked Cubic Pascal Example and Literal Higher-Degree Counterexample

This module formalizes under standard Lean axioms the worked rational/real cubic example and a
concrete counterexample over `ℝ` to the literal higher-degree Pascal-type statement from Section 4
of Zhongxuan Luo, *"An Invariant of Algebraic Curves from the Pascal Theorem"*,
`arXiv:1201.1344v1`.

## Main declarations

- `Papers.arxiv_1201_1344.luoExampleCubic`, `luoExampleCubic_def`: explicit homogeneous cubic
  from Section 4.
- `Papers.arxiv_1201_1344.luoExampleConic`, `luoExampleConic_def`: explicit homogeneous conic
  from Section 4.
- `Papers.arxiv_1201_1344.luoExample_cubic_pascal`: complete verification of Luo's worked real
  cubic example (lines 630–656), including exact opposite-side meets, exact Pascal mapping image,
  and incidence of all six resulting points on `luoExampleConic`.
- `Papers.arxiv_1201_1344.pascal_type_theorem_literal_counterexample`: concrete counterexample
  over `ℝ` for `n = 3` refuting the literal statement of Theorem 4.5 (`arXiv:1201.1344v1`,
  lines 668–680).

## Source correspondence

Citing `Invariant_Luo_Final.tex` (lines 630–656, 668–680): worked
cubic example (lines 630–656: `luoExampleCubic`, `luoExampleConic`, `luoExample_cubic_pascal`);
literal Theorem 4.5 counterexample (lines 668–680: `pascal_type_theorem_literal_counterexample`).

## Formalization notes

In `Invariant_Luo_Final.tex` (lines 668–680), Theorem 4.5 omits the
standing hypothesis (present in Definition 3.9 and Theorem 4.3) that none of the three lines
`a, b, c` is a component of the degree-`n` curve (and, for the set-theoretic converse,
multiplicity-counted intersections or pairwise distinct reduced points). The literal statement is
refuted over `ℝ` for `n = 3` via `F = X 0 * X 1 * X 2` in
`pascal_type_theorem_literal_counterexample`.
-/

public section

open scoped LinearAlgebra.Projectivization Matrix

namespace Papers.arxiv_1201_1344

section WorkedExampleAndCounterexample

private lemma noThreeCollinear_of_det_ne_zero {v : Fin 6 → (Fin 3 → ℝ)} (hv : ∀ i, v i ≠ 0)
    (hdet : ∀ i j k : Fin 6, i < j → j < k → Matrix.det (Matrix.of ![v i, v j, v k]) ≠ 0) :
    NoThreeCollinear (fun i ↦ Projectivization.mk ℝ (v i) (hv i)) := by
  have hord : ∀ {a b c : Fin 6}, a < b → b < c → ¬ Projectivization.IsCollinear
      ({Projectivization.mk ℝ (v a) (hv a), Projectivization.mk ℝ (v b) (hv b),
        Projectivization.mk ℝ (v c) (hv c)} : Set (ℙ ℝ (Fin 3 → ℝ))) :=
    fun hab hbc hcol ↦ hdet _ _ _ hab hbc ((isCollinear_triple_mk_iff _ _ _).mp hcol)
  have hperm : ∀ {x y z : ℙ ℝ (Fin 3 → ℝ)},
      ({x, y, z} : Set _) = {x, z, y} ∧ ({x, y, z} : Set _) = {y, x, z} ∧
      ({x, y, z} : Set _) = {y, z, x} ∧ ({x, y, z} : Set _) = {z, x, y} ∧
      ({x, y, z} : Set _) = {z, y, x} :=
    ⟨by ext; simp; tauto, by ext; simp; tauto, by ext; simp; tauto,
      by ext; simp; tauto, by ext; simp; tauto⟩
  have hncol : ∀ {i j k : Fin 6}, i ≠ j → j ≠ k → i ≠ k → ¬ Projectivization.IsCollinear
      ({Projectivization.mk ℝ (v i) (hv i), Projectivization.mk ℝ (v j) (hv j),
        Projectivization.mk ℝ (v k) (hv k)} : Set (ℙ ℝ (Fin 3 → ℝ))) := by
    intro i j k hij hjk hik hcol
    rcases lt_or_gt_of_ne hij with h1 | h1 <;> rcases lt_or_gt_of_ne hjk with h2 | h2 <;>
      rcases lt_or_gt_of_ne hik with h3 | h3
    · exact hord h1 h2 hcol
    · omega
    · exact hord h3 h2 (hperm.1 ▸ hcol)
    · exact hord h3 h1 (hperm.2.2.2.1 ▸ hcol)
    · exact hord h1 h3 (hperm.2.1 ▸ hcol)
    · exact hord h2 h3 (hperm.2.2.1 ▸ hcol)
    · omega
    · exact hord h2 h1 (hperm.2.2.2.2 ▸ hcol)
  refine ⟨fun i j hij ↦ by_contra fun hne ↦ ?_, fun _ _ _ hij hjk hik ↦ hncol hij hjk hik⟩
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 6, k ≠ i ∧ k ≠ j := by
    by_cases h0 : (0 : Fin 6) ≠ i ∧ (0 : Fin 6) ≠ j
    · exact ⟨0, h0⟩
    · by_cases h1 : (1 : Fin 6) ≠ i ∧ (1 : Fin 6) ≠ j
      · exact ⟨1, h1⟩
      · exact ⟨2, by omega, by omega⟩
  refine hncol hne hkj.symm hki.symm ?_
  rw [isCollinear_triple_iff_det_eq_zero]
  exact Matrix.det_zero_of_row_eq (by decide : (0 : Fin 3) ≠ 1) (by ext m; simp [hij])

private lemma forall_fin6_lt {P : Fin 6 → Fin 6 → Fin 6 → Prop}
    (h012 : P 0 1 2) (h013 : P 0 1 3) (h014 : P 0 1 4) (h015 : P 0 1 5)
    (h023 : P 0 2 3) (h024 : P 0 2 4) (h025 : P 0 2 5) (h034 : P 0 3 4)
    (h035 : P 0 3 5) (h045 : P 0 4 5) (h123 : P 1 2 3) (h124 : P 1 2 4)
    (h125 : P 1 2 5) (h134 : P 1 3 4) (h135 : P 1 3 5) (h145 : P 1 4 5)
    (h234 : P 2 3 4) (h235 : P 2 3 5) (h245 : P 2 4 5) (h345 : P 3 4 5) :
    ∀ i j k : Fin 6, i < j → j < k → P i j k := by
  intro i j k hij hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | (exfalso; revert hij hjk; decide) | assumption

/-- Explicit real homogeneous cubic used in the worked cubic Pascal-mapping example:
`-1120 x³ + 560 x² y - 60 x y² + 1008 y³ - 450 x y z + 1200 y² z + 580 x z² - 1514 y z² - 729 z³`.
-/
@[expose] noncomputable def luoExampleCubic : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.C (-1120 : ℝ) * MvPolynomial.X 0 ^ 3 +
  MvPolynomial.C 560 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 -
  MvPolynomial.C 60 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
  MvPolynomial.C 1008 * MvPolynomial.X 1 ^ 3 -
  MvPolynomial.C 450 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
  MvPolynomial.C 1200 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 +
  MvPolynomial.C 580 * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 -
  MvPolynomial.C 1514 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 -
  MvPolynomial.C 729 * MvPolynomial.X 2 ^ 3

/-- Unfolding equation for `luoExampleCubic`. -/
theorem luoExampleCubic_def : luoExampleCubic =
    MvPolynomial.C (-1120 : ℝ) * MvPolynomial.X 0 ^ 3 +
    MvPolynomial.C 560 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 -
    MvPolynomial.C 60 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
    MvPolynomial.C 1008 * MvPolynomial.X 1 ^ 3 -
    MvPolynomial.C 450 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
    MvPolynomial.C 1200 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 +
    MvPolynomial.C 580 * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 -
    MvPolynomial.C 1514 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 -
    MvPolynomial.C 729 * MvPolynomial.X 2 ^ 3 := rfl

/-- Explicit real homogeneous conic passing through the six reduced points of the worked cubic
example: `4 x² + 39 x y - 126 y² - 65 x z + 312 y z - 174 z²`. -/
@[expose] noncomputable def luoExampleConic : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.C (4 : ℝ) * MvPolynomial.X 0 ^ 2 +
  MvPolynomial.C 39 * MvPolynomial.X 0 * MvPolynomial.X 1 -
  MvPolynomial.C 126 * MvPolynomial.X 1 ^ 2 -
  MvPolynomial.C 65 * MvPolynomial.X 0 * MvPolynomial.X 2 +
  MvPolynomial.C 312 * MvPolynomial.X 1 * MvPolynomial.X 2 -
  MvPolynomial.C 174 * MvPolynomial.X 2 ^ 2

/-- Unfolding equation for `luoExampleConic`. -/
theorem luoExampleConic_def : luoExampleConic =
    MvPolynomial.C (4 : ℝ) * MvPolynomial.X 0 ^ 2 +
    MvPolynomial.C 39 * MvPolynomial.X 0 * MvPolynomial.X 1 -
    MvPolynomial.C 126 * MvPolynomial.X 1 ^ 2 -
    MvPolynomial.C 65 * MvPolynomial.X 0 * MvPolynomial.X 2 +
    MvPolynomial.C 312 * MvPolynomial.X 1 * MvPolynomial.X 2 -
    MvPolynomial.C 174 * MvPolynomial.X 2 ^ 2 := rfl

private lemma luoExampleCubic_isHomogeneous : luoExampleCubic.IsHomogeneous 3 := by
  have hX : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℝ
  have hC : ∀ c : ℝ, (MvPolynomial.C c : MvPolynomial (Fin 3) ℝ).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin 3)
  have h3 : ∀ (c : ℝ) (i : Fin 3), (MvPolynomial.C c * MvPolynomial.X i ^ 3).IsHomogeneous 3 :=
    fun c i ↦ by simpa using (hC c).mul ((hX i).pow 3)
  have h21 : ∀ (c : ℝ) (i j : Fin 3),
      (MvPolynomial.C c * MvPolynomial.X i ^ 2 * MvPolynomial.X j).IsHomogeneous 3 :=
    fun c i j ↦ by simpa using ((hC c).mul ((hX i).pow 2)).mul (hX j)
  have h12 : ∀ (c : ℝ) (i j : Fin 3),
      (MvPolynomial.C c * MvPolynomial.X i * MvPolynomial.X j ^ 2).IsHomogeneous 3 :=
    fun c i j ↦ by simpa using ((hC c).mul (hX i)).mul ((hX j).pow 2)
  have h111 : ((MvPolynomial.C (450 : ℝ) : MvPolynomial (Fin 3) ℝ) * MvPolynomial.X 0 *
      MvPolynomial.X 1 * MvPolynomial.X 2).IsHomogeneous 3 := by
    simpa using (((hC 450).mul (hX 0)).mul (hX 1)).mul (hX 2)
  exact ((((((((h3 _ 0).add (h21 _ 0 1)).sub (h12 _ 0 1)).add (h3 _ 1)).sub h111).add
    (h21 _ 1 2)).add (h12 _ 0 2)).sub (h12 _ 1 2)).sub (h3 _ 2)

private lemma luoExampleConic_isHomogeneous : luoExampleConic.IsHomogeneous 2 := by
  have hX : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℝ
  have hC : ∀ c : ℝ, (MvPolynomial.C c : MvPolynomial (Fin 3) ℝ).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin 3)
  have h2 : ∀ (c : ℝ) (i : Fin 3), (MvPolynomial.C c * MvPolynomial.X i ^ 2).IsHomogeneous 2 :=
    fun c i ↦ by simpa using (hC c).mul ((hX i).pow 2)
  have h11 : ∀ (c : ℝ) (i j : Fin 3),
      (MvPolynomial.C c * MvPolynomial.X i * MvPolynomial.X j).IsHomogeneous 2 :=
    fun c i j ↦ by simpa using ((hC c).mul (hX i)).mul (hX j)
  exact (((((h2 _ 0).add (h11 _ 0 1)).sub (h2 _ 1)).sub (h11 _ 0 2)).add (h11 _ 1 2)).sub (h2 _ 2)

private lemma luoExample_vecs_det_ne_zero :
    let vecs : Fin 6 → (Fin 3 → ℝ) :=
      ![![-4, -1, 4], ![-1, -3 / 2, 1], ![1 / 4, 1, 1], ![-1 / 4, 1, 1],
        ![1, -3 / 2, 1], ![1, -3 / 4, 1]]
    ∀ i j k : Fin 6, i < j → j < k → Matrix.det (Matrix.of ![vecs i, vecs j, vecs k]) ≠ 0 := by
  intro vecs
  refine forall_fin6_lt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals rw [Matrix.det_fin_three]; norm_num [vecs]

/-- Complete verification of the worked real cubic Pascal-mapping example:
lines `a : x + z = 0`, `b : -y + z = 0`, `c : -x + z = 0`, vertices `u = (0, -1, 0)`,
`v = (-1, 1, 1)`, `w = (1, 1, 1)`, nine intersections `p₁..p₉`, exact opposite-side meets
`q₁ = (-1, 5/2, 1)`, `q₂ = (1, 5/2, 1)`, `q₃ = (-6, 1, 1)`, exact Pascal mapping image
`Ψ(p) = {(-1, 5/3, 1), (1, 5/3, 1), (6, 1, 1)}`, and incidence of all six points
`{Ψ 0, Ψ 1, Ψ 2, p₇, p₈, p₉}` on `luoExampleConic`. -/
theorem luoExample_cubic_pascal :
    let a := Projectivization.mk ℝ ![1, 0, 1]
      (by intro h; have := congrFun h 0; norm_num at this)
    let b := Projectivization.mk ℝ ![0, -1, 1]
      (by intro h; have := congrFun h 2; norm_num at this)
    let c := Projectivization.mk ℝ ![-1, 0, 1]
      (by intro h; have := congrFun h 2; norm_num at this)
    let u₀ : Fin 3 → ℝ := ![0, -1, 0]
    let v₀ : Fin 3 → ℝ := ![-1, 1, 1]
    let w₀ : Fin 3 → ℝ := ![1, 1, 1]
    let p₁ := Projectivization.mk ℝ ![-4, -1, 4]
      (by intro h; have := congrFun h 2; norm_num at this)
    let p₂ := affineToProj (-1 : ℝ) (-3 / 2)
    let p₃ := affineToProj (1 / 4 : ℝ) 1
    let p₄ := affineToProj (-1 / 4 : ℝ) 1
    let p₅ := affineToProj (1 : ℝ) (-3 / 2)
    let p₆ := affineToProj (1 : ℝ) (-3 / 4)
    let p₇ := Projectivization.mk ℝ ![2, -1, -2]
      (by intro h; have := congrFun h 0; norm_num at this)
    let p₈ := affineToProj (1 / 2 : ℝ) 1
    let p₉ := affineToProj (1 : ℝ) (47 / 42)
    ∃ (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ ℝ (Fin 3 → ℝ))))
      (hp6 : NoThreeCollinear ![p₁, p₂, p₃, p₄, p₅, p₆]),
      u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule ∧
      v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule ∧
      w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule ∧
      luoExampleCubic ≠ 0 ∧ luoExampleCubic.IsHomogeneous 3 ∧
      ¬ IsLineComponent a luoExampleCubic ∧ ¬ IsLineComponent b luoExampleCubic ∧
      ¬ IsLineComponent c luoExampleCubic ∧
      (∀ q ∈ ({p₁, p₂, p₇} : Set (ℙ ℝ (Fin 3 → ℝ))), q ∈ dualLine a) ∧
      (∀ q ∈ ({p₃, p₄, p₈} : Set (ℙ ℝ (Fin 3 → ℝ))), q ∈ dualLine b) ∧
      (∀ q ∈ ({p₅, p₆, p₉} : Set (ℙ ℝ (Fin 3 → ℝ))), q ∈ dualLine c) ∧
      (∀ q ∈ ({p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉} : Set (ℙ ℝ (Fin 3 → ℝ))),
        q ∈ curveZeroLocus luoExampleCubic) ∧
      pascalHexagonMeets hp6 0 = affineToProj (-1 : ℝ) (5 / 2) ∧
      pascalHexagonMeets hp6 1 = affineToProj (1 : ℝ) (5 / 2) ∧
      pascalHexagonMeets hp6 2 = affineToProj (-6 : ℝ) 1 ∧
      pascalMap u₀ v₀ w₀ hp6 0 = affineToProj (-1 : ℝ) (5 / 3) ∧
      pascalMap u₀ v₀ w₀ hp6 1 = affineToProj (1 : ℝ) (5 / 3) ∧
      pascalMap u₀ v₀ w₀ hp6 2 = affineToProj (6 : ℝ) 1 ∧
      luoExampleConic ≠ 0 ∧ luoExampleConic.IsHomogeneous 2 ∧
      (∀ q ∈ ({pascalMap u₀ v₀ w₀ hp6 0, pascalMap u₀ v₀ w₀ hp6 1, pascalMap u₀ v₀ w₀ hp6 2,
        p₇, p₈, p₉} : Set (ℙ ℝ (Fin 3 → ℝ))), q ∈ curveZeroLocus luoExampleConic) := by
  intro a b c u₀ v₀ w₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉
  have hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ ℝ (Fin 3 → ℝ))) := by
    rw [← isCollinear_triple_iff_isConcurrent_triple, isCollinear_triple_mk_iff]
    rw [Matrix.det_fin_three]; norm_num
  have hne := pairwise_ne_of_not_isConcurrent hnc
  have hu₀ : u₀ ≠ 0 := by intro h; have := congrFun h 1; norm_num [u₀] at this
  have hv₀ : v₀ ≠ 0 := by intro h; have := congrFun h 2; norm_num [v₀] at this
  have hw₀ : w₀ ≠ 0 := by intro h; have := congrFun h 2; norm_num [w₀] at this
  have hu_eq : Projectivization.mk ℝ u₀ hu₀ = meetPoint hne.2.2 := eq_meetPoint_of_mem hne.2.2
    ((mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three, u₀]))
    ((mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three, u₀]))
  have hv_eq : Projectivization.mk ℝ v₀ hv₀ = meetPoint hne.1 := eq_meetPoint_of_mem hne.1
    ((mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three, v₀]))
    ((mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three, v₀]))
  have hw_eq : Projectivization.mk ℝ w₀ hw₀ = meetPoint hne.2.1 := eq_meetPoint_of_mem hne.2.1
    ((mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three, w₀]))
    ((mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three, w₀]))
  let vecs : Fin 6 → (Fin 3 → ℝ) :=
    ![![-4, -1, 4], ![-1, -3 / 2, 1], ![1 / 4, 1, 1], ![-1 / 4, 1, 1],
      ![1, -3 / 2, 1], ![1, -3 / 4, 1]]
  have hvecs : ∀ i, vecs i ≠ 0 := fun i h ↦ by
    fin_cases i <;> (have := congrFun h 2; norm_num [vecs] at this)
  have hp6_aux : NoThreeCollinear (fun i ↦ Projectivization.mk ℝ (vecs i) (hvecs i)) :=
    noThreeCollinear_of_det_ne_zero hvecs luoExample_vecs_det_ne_zero
  have hp6_eq : (fun i ↦ Projectivization.mk ℝ (vecs i) (hvecs i)) = ![p₁, p₂, p₃, p₄, p₅, p₆] := by
    ext i; fin_cases i <;> simp [p₁, p₂, p₃, p₄, p₅, p₆, vecs, affineToProj_def]
  have hp6 : NoThreeCollinear ![p₁, p₂, p₃, p₄, p₅, p₆] := hp6_eq ▸ hp6_aux
  have hF_hom := luoExampleCubic_isHomogeneous
  have hG_hom := luoExampleConic_isHomogeneous
  have hFv : MvPolynomial.eval v₀ luoExampleCubic ≠ 0 := by
    simp only [luoExampleCubic_def, v₀, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hFw : MvPolynomial.eval w₀ luoExampleCubic ≠ 0 := by
    simp only [luoExampleCubic_def, w₀, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hno_comp : ∀ {l : ℙ ℝ (Fin 3 → ℝ)} {x : Fin 3 → ℝ} (hx : x ≠ 0),
      Projectivization.mk ℝ x hx ∈ dualLine l → MvPolynomial.eval x luoExampleCubic ≠ 0 →
      ¬ IsLineComponent l luoExampleCubic := fun {l x} hx hxl hFx ⟨Q, hQ⟩ ↦ hFx <| by
    have h0 := congrArg (MvPolynomial.eval x) hQ
    have hl0 : MvPolynomial.eval x (linePoly l) = 0 := by
      rw [eval_linePoly]; exact (mk_mem_dualLine_iff hx).mp hxl
    rw [map_mul, hl0, zero_mul] at h0; exact h0
  have ha_eq : a = joinLine (hp6.1.ne (by decide : (0 : Fin 6) ≠ 1)) := eq_joinLine_of_mem _
    ((mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three]))
    ((mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three]))
  have hb_eq : b = joinLine (hp6.1.ne (by decide : (2 : Fin 6) ≠ 3)) := eq_joinLine_of_mem _
    ((mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three]))
    ((mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three]))
  have hc_eq : c = joinLine (hp6.1.ne (by decide : (4 : Fin 6) ≠ 5)) := eq_joinLine_of_mem _
    ((mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three]))
    ((mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three]))
  have hq1 : pascalHexagonMeets hp6 0 = affineToProj (-1 : ℝ) (5 / 2) := (eq_meetPoint_of_mem
    (pascal_opposite_sides_ne hp6).1
    (ha_eq ▸ (mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three]))
    ((mem_dualLine_joinLine_iff_isCollinear _).mpr
      ((isCollinear_triple_mk_iff _ _ _).mpr (by rw [Matrix.det_fin_three]; norm_num)))).symm
  have hq2 : pascalHexagonMeets hp6 1 = affineToProj (1 : ℝ) (5 / 2) := (eq_meetPoint_of_mem
    (pascal_opposite_sides_ne hp6).2.1
    ((mem_dualLine_joinLine_iff_isCollinear _).mpr
      ((isCollinear_triple_mk_iff _ _ _).mpr (by rw [Matrix.det_fin_three]; norm_num)))
    (hc_eq ▸ (mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three]))).symm
  have hq3 : pascalHexagonMeets hp6 2 = affineToProj (-6 : ℝ) 1 := (eq_meetPoint_of_mem
    (pascal_opposite_sides_ne hp6).2.2
    (hb_eq ▸ (mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three]))
    ((mem_dualLine_joinLine_iff_isCollinear _).mpr
      ((isCollinear_triple_mk_iff _ _ _).mpr (by rw [Matrix.det_fin_three]; norm_num)))).symm
  have hvne := triangle_vertices_pairwise_ne hnc
  have huv : Projectivization.mk ℝ u₀ hu₀ ≠ Projectivization.mk ℝ v₀ hv₀ := by
    rw [hu_eq, hv_eq]; exact hvne.1
  have hvw : Projectivization.mk ℝ v₀ hv₀ ≠ Projectivization.mk ℝ w₀ hw₀ := by
    rw [hv_eq, hw_eq]; exact hvne.2.1
  have hwu : Projectivization.mk ℝ w₀ hw₀ ≠ Projectivization.mk ℝ u₀ hu₀ := by
    rw [hw_eq, hu_eq]; exact hvne.2.2
  have hΨ1 : pascalMap u₀ v₀ w₀ hp6 0 = affineToProj (-1 : ℝ) (5 / 3) := by
    rw [pascalMap_zero, hq1]
    have h1 : (-3 / 2 : ℝ) • u₀ + (1 : ℝ) • v₀ = ![-1, 5 / 2, 1] := by
      ext i; fin_cases i <;> norm_num [u₀, v₀]
    have h2 : (1 : ℝ) • u₀ + (-3 / 2 : ℝ) • v₀ = (-3 / 2 : ℝ) • ![-1, 5 / 3, 1] := by
      ext i; fin_cases i <;> norm_num [u₀, v₀]
    have hne1 : (-3 / 2 : ℝ) • u₀ + (1 : ℝ) • v₀ ≠ 0 := h1 ▸ affineVec_ne_zero _ _
    have hne2 : (1 : ℝ) • u₀ + (-3 / 2 : ℝ) • v₀ ≠ 0 :=
      h2 ▸ smul_ne_zero (by norm_num) (affineVec_ne_zero _ _)
    rw [show affineToProj (-1 : ℝ) (5 / 2) = Projectivization.mk ℝ _ hne1 by
      rw [affineToProj_def, Projectivization.mk_eq_mk_iff']; exact ⟨1, by rw [one_smul, h1]⟩,
      characteristicMap_mk hu₀ hv₀ huv _ _ hne1 hne2, affineToProj_def,
      Projectivization.mk_eq_mk_iff']
    exact ⟨-3 / 2, h2.symm⟩
  have hΨ2 : pascalMap u₀ v₀ w₀ hp6 1 = affineToProj (1 : ℝ) (5 / 3) := by
    rw [pascalMap_one, hq2]
    have h1 : (1 : ℝ) • w₀ + (-3 / 2 : ℝ) • u₀ = ![1, 5 / 2, 1] := by
      ext i; fin_cases i <;> norm_num [w₀, u₀]
    have h2 : (-3 / 2 : ℝ) • w₀ + (1 : ℝ) • u₀ = (-3 / 2 : ℝ) • ![1, 5 / 3, 1] := by
      ext i; fin_cases i <;> norm_num [w₀, u₀]
    have hne1 : (1 : ℝ) • w₀ + (-3 / 2 : ℝ) • u₀ ≠ 0 := h1 ▸ affineVec_ne_zero _ _
    have hne2 : (-3 / 2 : ℝ) • w₀ + (1 : ℝ) • u₀ ≠ 0 :=
      h2 ▸ smul_ne_zero (by norm_num) (affineVec_ne_zero _ _)
    rw [show affineToProj (1 : ℝ) (5 / 2) = Projectivization.mk ℝ _ hne1 by
      rw [affineToProj_def, Projectivization.mk_eq_mk_iff']; exact ⟨1, by rw [one_smul, h1]⟩,
      characteristicMap_mk hw₀ hu₀ hwu _ _ hne1 hne2, affineToProj_def,
      Projectivization.mk_eq_mk_iff']
    exact ⟨-3 / 2, h2.symm⟩
  have hΨ3 : pascalMap u₀ v₀ w₀ hp6 2 = affineToProj (6 : ℝ) 1 := by
    rw [pascalMap_two, hq3]
    have h1 : (7 / 2 : ℝ) • v₀ + (-5 / 2 : ℝ) • w₀ = ![-6, 1, 1] := by
      ext i; fin_cases i <;> norm_num [v₀, w₀]
    have h2 : (-5 / 2 : ℝ) • v₀ + (7 / 2 : ℝ) • w₀ = ![6, 1, 1] := by
      ext i; fin_cases i <;> norm_num [v₀, w₀]
    have hne1 : (7 / 2 : ℝ) • v₀ + (-5 / 2 : ℝ) • w₀ ≠ 0 := h1 ▸ affineVec_ne_zero _ _
    have hne2 : (-5 / 2 : ℝ) • v₀ + (7 / 2 : ℝ) • w₀ ≠ 0 := h2 ▸ affineVec_ne_zero _ _
    rw [show affineToProj (-6 : ℝ) 1 = Projectivization.mk ℝ _ hne1 by
      rw [affineToProj_def, Projectivization.mk_eq_mk_iff']; exact ⟨1, by rw [one_smul, h1]⟩,
      characteristicMap_mk hv₀ hw₀ hvw _ _ hne1 hne2, affineToProj_def,
      Projectivization.mk_eq_mk_iff']
    exact ⟨1, by rw [one_smul, h2]⟩
  refine ⟨hnc, hp6,
    by rw [← hu_eq, Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _,
    by rw [← hv_eq, Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _,
    by rw [← hw_eq, Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _,
    fun h0 ↦ hFv (by simp [h0]), hF_hom,
    hno_comp hv₀ (hv_eq ▸ meetPoint_mem_left hne.1) hFv,
    hno_comp hv₀ (hv_eq ▸ meetPoint_mem_right hne.1) hFv,
    hno_comp hw₀ (hw_eq ▸ meetPoint_mem_right hne.2.1) hFw,
    fun q hq ↦ by rcases hq with rfl | rfl | rfl <;>
      exact (mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three]),
    fun q hq ↦ by rcases hq with rfl | rfl | rfl <;>
      exact (mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three]),
    fun q hq ↦ by rcases hq with rfl | rfl | rfl <;>
      exact (mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three]),
    fun q hq ↦ by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (mem_curveZeroLocus_mk_iff hF_hom _).mpr (by
        simp only [luoExampleCubic_def, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_C,
          MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
        norm_num),
    hq1, hq2, hq3, hΨ1, hΨ2, hΨ3,
    fun h0 ↦ by
      have := congrArg (MvPolynomial.eval ![1, 0, 0]) h0
      simp only [luoExampleConic_def, map_add, map_sub, map_mul, map_pow, map_zero,
        MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at this; norm_num at this,
    hG_hom, fun q hq ↦ by
      rw [hΨ1, hΨ2, hΨ3] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact (mem_curveZeroLocus_mk_iff hG_hom _).mpr (by
          simp only [luoExampleConic_def, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_C,
            MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
          norm_num)⟩

private lemma counterexample_v6_det_ne_zero :
    let v6 : Fin 6 → (Fin 3 → ℝ) :=
      ![![1, 1, 0], ![1, 2, 0], ![0, 1, 1], ![0, 1, 2], ![1, 0, 1], ![2, 0, 1]]
    ∀ i j k : Fin 6, i < j → j < k → Matrix.det (Matrix.of ![v6 i, v6 j, v6 k]) ≠ 0 := by
  intro v6
  refine forall_fin6_lt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals rw [Matrix.det_fin_three]; norm_num [v6]

private lemma counterexample_qv_det_ne_zero :
    let qv : Fin 6 → (Fin 3 → ℝ) :=
      ![![1, -2, 0], ![1, 3, 0], ![0, 1, -2], ![0, 1, 3], ![-2, 0, 1], ![3, 0, 1]]
    ∀ i j k : Fin 6, i < j → j < k → Matrix.det (Matrix.of ![qv i, qv j, qv k]) ≠ 0 := by
  intro qv
  refine forall_fin6_lt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals rw [Matrix.det_fin_three]; norm_num [qv]

/-- Counterexample over `ℝ` for `n = 3` refuting the unguarded higher-degree Pascal-type
equivalence without the non-component condition: on the three non-concurrent coordinate lines
`z = 0, x = 0, y = 0`, nine pairwise distinct points (avoiding all vertices, with the first six in
general position) lie on the degenerate cubic `F = X 0 * X 1 * X 2`, yet NO nonzero conic passes
through the three Pascal mapping points and the remaining three points. -/
theorem pascal_type_theorem_literal_counterexample :
    ∃ (a b c : ℙ ℝ (Fin 3 → ℝ))
      (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ ℝ (Fin 3 → ℝ))))
      (u₀ v₀ w₀ : Fin 3 → ℝ)
      (p_a p_b p_c : Fin 3 → ℙ ℝ (Fin 3 → ℝ))
      (hp6 : NoThreeCollinear ![p_a 0, p_a 1, p_b 0, p_b 1, p_c 0, p_c 1]),
      u₀ ≠ 0 ∧ v₀ ≠ 0 ∧ w₀ ≠ 0 ∧
      u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule ∧
      v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule ∧
      w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule ∧
      (∀ i, p_a i ∈ dualLine a) ∧ (∀ i, p_b i ∈ dualLine b) ∧ (∀ i, p_c i ∈ dualLine c) ∧
      Function.Injective (fun x : Fin 3 × Fin 3 ↦ ![p_a, p_b, p_c] x.1 x.2) ∧
      (∃ F : MvPolynomial (Fin 3) ℝ, F ≠ 0 ∧ F.IsHomogeneous 3 ∧
        (∀ i, p_a i ∈ curveZeroLocus F) ∧ (∀ i, p_b i ∈ curveZeroLocus F) ∧
        (∀ i, p_c i ∈ curveZeroLocus F)) ∧
      ¬ (∃ G : MvPolynomial (Fin 3) ℝ, G ≠ 0 ∧ G.IsHomogeneous 2 ∧
        (∀ j : Fin 3, pascalMap u₀ v₀ w₀ hp6 j ∈ curveZeroLocus G) ∧
        p_a 2 ∈ curveZeroLocus G ∧ p_b 2 ∈ curveZeroLocus G ∧ p_c 2 ∈ curveZeroLocus G) := by
  let a : ℙ ℝ (Fin 3 → ℝ) := coordPoint 2
  let b : ℙ ℝ (Fin 3 → ℝ) := coordPoint 0
  let c : ℙ ℝ (Fin 3 → ℝ) := coordPoint 1
  have hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ ℝ (Fin 3 → ℝ))) := by
    have hset : ({a, b, c} : Set (ℙ ℝ (Fin 3 → ℝ))) =
        {coordPoint 0, coordPoint 1, coordPoint 2} := by
      ext x; simp [a, b, c]; tauto
    rw [hset]; exact not_isConcurrent_coordPoints
  let hne := pairwise_ne_of_not_isConcurrent hnc
  let u₀ : Fin 3 → ℝ := ![1, 0, 0]
  let v₀ : Fin 3 → ℝ := ![0, 1, 0]
  let w₀ : Fin 3 → ℝ := ![0, 0, 1]
  have hu₀ : u₀ ≠ 0 := by intro h; have := congrFun h 0; norm_num [u₀] at this
  have hv₀ : v₀ ≠ 0 := by intro h; have := congrFun h 1; norm_num [v₀] at this
  have hw₀ : w₀ ≠ 0 := by intro h; have := congrFun h 2; norm_num [w₀] at this
  have hu_eq : Projectivization.mk ℝ u₀ hu₀ = meetPoint hne.2.2 := eq_meetPoint_of_mem hne.2.2
    ((mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three, u₀]))
    ((mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three, u₀]))
  have hv_eq : Projectivization.mk ℝ v₀ hv₀ = meetPoint hne.1 := eq_meetPoint_of_mem hne.1
    ((mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three, v₀]))
    ((mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three, v₀]))
  have hw_eq : Projectivization.mk ℝ w₀ hw₀ = meetPoint hne.2.1 := eq_meetPoint_of_mem hne.2.1
    ((mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three, w₀]))
    ((mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three, w₀]))
  have hu_mem : u₀ ∈ (meetPoint hne.2.2).submodule := by
    rw [← hu_eq, Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _
  have hv_mem : v₀ ∈ (meetPoint hne.1).submodule := by
    rw [← hv_eq, Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _
  have hw_mem : w₀ ∈ (meetPoint hne.2.1).submodule := by
    rw [← hw_eq, Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _
  let pa_v : Fin 3 → (Fin 3 → ℝ) := ![![1, 1, 0], ![1, 2, 0], ![1, 3, 0]]
  let pb_v : Fin 3 → (Fin 3 → ℝ) := ![![0, 1, 1], ![0, 1, 2], ![0, 1, 3]]
  let pc_v : Fin 3 → (Fin 3 → ℝ) := ![![1, 0, 1], ![2, 0, 1], ![3, 0, 1]]
  have hpa_ne : ∀ i, pa_v i ≠ 0 := fun i h ↦ by
    fin_cases i <;> (have := congrFun h 0; norm_num [pa_v] at this)
  have hpb_ne : ∀ i, pb_v i ≠ 0 := fun i h ↦ by
    fin_cases i <;> (have := congrFun h 1; norm_num [pb_v] at this)
  have hpc_ne : ∀ i, pc_v i ≠ 0 := fun i h ↦ by
    fin_cases i <;> (have := congrFun h 2; norm_num [pc_v] at this)
  let p_a : Fin 3 → ℙ ℝ (Fin 3 → ℝ) := fun i ↦ Projectivization.mk ℝ (pa_v i) (hpa_ne i)
  let p_b : Fin 3 → ℙ ℝ (Fin 3 → ℝ) := fun i ↦ Projectivization.mk ℝ (pb_v i) (hpb_ne i)
  let p_c : Fin 3 → ℙ ℝ (Fin 3 → ℝ) := fun i ↦ Projectivization.mk ℝ (pc_v i) (hpc_ne i)
  let v6 : Fin 6 → (Fin 3 → ℝ) := ![pa_v 0, pa_v 1, pb_v 0, pb_v 1, pc_v 0, pc_v 1]
  have hv6 : ∀ i, v6 i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact hpa_ne 0
    · exact hpa_ne 1
    · exact hpb_ne 0
    · exact hpb_ne 1
    · exact hpc_ne 0
    · exact hpc_ne 1
  have hp6_aux := noThreeCollinear_of_det_ne_zero hv6 counterexample_v6_det_ne_zero
  have hp6 : NoThreeCollinear ![p_a 0, p_a 1, p_b 0, p_b 1, p_c 0, p_c 1] := by
    convert hp6_aux using 1; ext i; fin_cases i <;> rfl
  have hpa : ∀ i, p_a i ∈ dualLine a := fun i ↦
    (mk_mem_dualLine_mk_iff _ _).mpr <| by
      fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, pa_v]
  have hpb : ∀ i, p_b i ∈ dualLine b := fun i ↦
    (mk_mem_dualLine_mk_iff _ _).mpr <| by
      fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, pb_v]
  have hpc : ∀ i, p_c i ∈ dualLine c := fun i ↦
    (mk_mem_dualLine_mk_iff _ _).mpr <| by
      fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, pc_v]
  have hpa_c : ∀ i, pa_v i 0 = 1 ∧ pa_v i 1 = (i.1 : ℝ) + 1 ∧ pa_v i 2 = 0 := fun i ↦ by
    fin_cases i <;> norm_num [pa_v]
  have hpb_c : ∀ i, pb_v i 0 = 0 ∧ pb_v i 1 = 1 ∧ pb_v i 2 = (i.1 : ℝ) + 1 := fun i ↦ by
    fin_cases i <;> norm_num [pb_v]
  have hpc_c : ∀ i, pc_v i 0 = (i.1 : ℝ) + 1 ∧ pc_v i 1 = 0 ∧ pc_v i 2 = 1 := fun i ↦ by
    fin_cases i <;> norm_num [pc_v]
  have hinj : Function.Injective (fun x : Fin 3 × Fin 3 ↦ ![p_a, p_b, p_c] x.1 x.2) := by
    rintro ⟨s₁, i₁⟩ ⟨s₂, i₂⟩ h
    fin_cases s₁ <;> fin_cases s₂ <;>
      (dsimp [p_a, p_b, p_c] at h; rw [Projectivization.mk_eq_mk_iff'] at h; obtain ⟨t, ht⟩ := h;
       have h0 := congrFun ht 0; have h1 := congrFun ht 1; have h2 := congrFun ht 2;
       simp only [Pi.smul_apply, smul_eq_mul] at h0 h1 h2)
    · rcases hpa_c i₁ with ⟨a0, a1, a2⟩; rcases hpa_c i₂ with ⟨b0, b1, b2⟩
      rw [a0, b0] at h0; rw [a1, b1] at h1
      have : (i₁.1 : ℝ) = i₂.1 := by nlinarith
      exact Prod.ext rfl (Fin.ext (by exact_mod_cast this))
    · rcases hpa_c i₁ with ⟨a0, a1, a2⟩; rcases hpb_c i₂ with ⟨b0, b1, b2⟩
      have hpos : (0 : ℝ) < (i₂.1 : ℝ) + 1 := by positivity
      rw [a0, b0] at h0; rw [a2, b2] at h2; nlinarith
    · rcases hpa_c i₁ with ⟨a0, a1, a2⟩; rcases hpc_c i₂ with ⟨b0, b1, b2⟩
      rw [a2, b2] at h2; rw [a0, b0] at h0; nlinarith
    · rcases hpb_c i₁ with ⟨a0, a1, a2⟩; rcases hpa_c i₂ with ⟨b0, b1, b2⟩
      rw [a0, b0] at h0; rw [a1, b1] at h1; nlinarith
    · rcases hpb_c i₁ with ⟨a0, a1, a2⟩; rcases hpb_c i₂ with ⟨b0, b1, b2⟩
      rw [a1, b1] at h1; rw [a2, b2] at h2
      have : (i₁.1 : ℝ) = i₂.1 := by nlinarith
      exact Prod.ext rfl (Fin.ext (by exact_mod_cast this))
    · rcases hpb_c i₁ with ⟨a0, a1, a2⟩; rcases hpc_c i₂ with ⟨b0, b1, b2⟩
      have hpos : (0 : ℝ) < (i₂.1 : ℝ) + 1 := by positivity
      rw [a0, b0] at h0; nlinarith
    · rcases hpc_c i₁ with ⟨a0, a1, a2⟩; rcases hpa_c i₂ with ⟨b0, b1, b2⟩
      have hpos : (0 : ℝ) < (i₂.1 : ℝ) + 1 := by positivity
      rw [a1, b1] at h1; nlinarith
    · rcases hpc_c i₁ with ⟨a0, a1, a2⟩; rcases hpb_c i₂ with ⟨b0, b1, b2⟩
      rw [a1, b1] at h1; rw [a2, b2] at h2; nlinarith
    · rcases hpc_c i₁ with ⟨a0, a1, a2⟩; rcases hpc_c i₂ with ⟨b0, b1, b2⟩
      rw [a0, b0] at h0; rw [a2, b2] at h2
      have : (i₁.1 : ℝ) = i₂.1 := by nlinarith
      exact Prod.ext rfl (Fin.ext (by exact_mod_cast this))
  have hF_ex : ∃ F : MvPolynomial (Fin 3) ℝ, F ≠ 0 ∧ F.IsHomogeneous 3 ∧
      (∀ i, p_a i ∈ curveZeroLocus F) ∧ (∀ i, p_b i ∈ curveZeroLocus F) ∧
      (∀ i, p_c i ∈ curveZeroLocus F) := by
    let F : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
    have hF_hom : F.IsHomogeneous 3 := by
      simpa using ((MvPolynomial.isHomogeneous_X ℝ (0 : Fin 3)).mul
        (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 3))).mul
        (MvPolynomial.isHomogeneous_X ℝ (2 : Fin 3))
    refine ⟨F, fun h0 ↦ by have := congrArg (MvPolynomial.eval ![1, 1, 1]) h0; simp [F] at this,
      hF_hom,
      fun i ↦ (mem_curveZeroLocus_mk_iff hF_hom _).mpr (by fin_cases i <;> simp [F, pa_v]),
      fun i ↦ (mem_curveZeroLocus_mk_iff hF_hom _).mpr (by fin_cases i <;> simp [F, pb_v]),
      fun i ↦ (mem_curveZeroLocus_mk_iff hF_hom _).mpr (by fin_cases i <;> simp [F, pc_v])⟩
  have hΨ := pascalMap_on_sides_props hnc hu₀ hv₀ hw₀ hu_mem hv_mem hw_mem hp6
    (hpa 0) (hpa 1) (hpb 0) (hpb 1) (hpc 0) (hpc 1)
  have hcr : ∀ (u v : Fin 3 → ℝ) (hu : u ≠ 0) (hv : v ≠ 0)
      (huv : Projectivization.mk ℝ u hu ≠ Projectivization.mk ℝ v hv) (a₁ b₁ : ℝ)
      (hne' : a₁ • u + b₁ • v ≠ 0),
      coordRatio u v (Projectivization.mk ℝ (a₁ • u + b₁ • v) hne') = b₁ / a₁ :=
    fun _ _ hu hv huv _ _ hne' ↦ coordRatio_mk hu hv huv _ _ hne'
  obtain ⟨huv, hvw, hwu, ha_j, hb_j, hc_j⟩ :=
    triangle_rep_mk_ne hnc hu₀ hv₀ hw₀ hu_mem hv_mem hw_mem
  have ha0 : a = joinLine (hp6.1.ne (by decide : (0 : Fin 6) ≠ 1)) :=
    eq_joinLine_of_mem _ (hpa 0) (hpa 1)
  have hb0 : b = joinLine (hp6.1.ne (by decide : (2 : Fin 6) ≠ 3)) :=
    eq_joinLine_of_mem _ (hpb 0) (hpb 1)
  have hc0 : c = joinLine (hp6.1.ne (by decide : (4 : Fin 6) ≠ 5)) :=
    eq_joinLine_of_mem _ (hpc 0) (hpc 1)
  have hnc_j : ¬ IsConcurrent
      ({joinLine (hp6.1.ne (by decide : (0 : Fin 6) ≠ 1)),
        joinLine (hp6.1.ne (by decide : (2 : Fin 6) ≠ 3)),
        joinLine (hp6.1.ne (by decide : (4 : Fin 6) ≠ 5))} : Set (ℙ ℝ (Fin 3 → ℝ))) :=
    ha0 ▸ hb0 ▸ hc0 ▸ hnc
  have hu_mem' : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc_j).2.2).submodule := by
    have heq : Projectivization.mk ℝ u₀ hu₀ =
        meetPoint (pairwise_ne_of_not_isConcurrent hnc_j).2.2 := eq_meetPoint_of_mem _
      (hc0 ▸ hu_eq ▸ meetPoint_mem_left hne.2.2) (ha0 ▸ hu_eq ▸ meetPoint_mem_right hne.2.2)
    rw [← heq, Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _
  have hv_mem' : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc_j).1).submodule := by
    have heq : Projectivization.mk ℝ v₀ hv₀ =
        meetPoint (pairwise_ne_of_not_isConcurrent hnc_j).1 := eq_meetPoint_of_mem _
      (ha0 ▸ hv_eq ▸ meetPoint_mem_left hne.1) (hb0 ▸ hv_eq ▸ meetPoint_mem_right hne.1)
    rw [← heq, Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _
  have hw_mem' : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc_j).2.1).submodule := by
    have heq : Projectivization.mk ℝ w₀ hw₀ =
        meetPoint (pairwise_ne_of_not_isConcurrent hnc_j).2.1 := eq_meetPoint_of_mem _
      (hb0 ▸ hw_eq ▸ meetPoint_mem_left hne.2.1) (hc0 ▸ hw_eq ▸ meetPoint_mem_right hne.2.1)
    rw [← heq, Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _
  have hq0_v : pascalMap u₀ v₀ w₀ hp6 0 =
      Projectivization.mk ℝ ![1, -2, 0]
        (by intro h; have := congrFun h 0; norm_num at this) := by
    have hq0_m := hΨ.1.1
    obtain ⟨α, β, hne', hα, _, heq⟩ := side_coords_off_pair hu₀ hv₀ huv (ha_j ▸ hq0_m)
      (hu_eq.symm ▸ hΨ.1.2.1) (hv_eq.symm ▸ hΨ.1.2.2)
    have hrat : coordRatio u₀ v₀ (pascalMap u₀ v₀ w₀ hp6 0) = -2 := by
      have h0 := coordRatio_pascalMap_zero hp6 hnc_j hu₀ hv₀ hw₀ hu_mem' hv_mem' hw_mem'
      rw [h0]
      have hr3 : coordRatio v₀ w₀ (p_b 1) = 2 := by
        simpa [p_b, pb_v, v₀, w₀] using hcr v₀ w₀ hv₀ hw₀ hvw 1 2 (by
          intro h; have := congrFun h 1; norm_num [v₀, w₀] at this)
      have hr4 : coordRatio w₀ u₀ (p_c 0) = 1 := by
        simpa [p_c, pc_v, w₀, u₀] using hcr w₀ u₀ hw₀ hu₀ hwu 1 1 (by
          intro h; have := congrFun h 0; norm_num [w₀, u₀] at this)
      change -(coordRatio v₀ w₀ (p_b 1) * coordRatio w₀ u₀ (p_c 0)) = -2
      rw [hr3, hr4]; norm_num
    rw [heq, coordRatio_mk hu₀ hv₀ huv] at hrat
    have hβα : β = -2 * α := by field_simp [hα] at hrat; linarith
    rw [heq, Projectivization.mk_eq_mk_iff']
    exact ⟨α, by ext i; fin_cases i <;> simp [u₀, v₀, hβα, mul_comm]⟩
  have hq1_v : pascalMap u₀ v₀ w₀ hp6 1 =
      Projectivization.mk ℝ ![-2, 0, 1]
        (by intro h; have := congrFun h 2; norm_num at this) := by
    obtain ⟨α, β, hne', hα, _, heq⟩ := side_coords_off_pair hw₀ hu₀ hwu (hc_j ▸ hΨ.2.2.1.1)
      (hw_eq.symm ▸ hΨ.2.2.1.2.1) (hu_eq.symm ▸ hΨ.2.2.1.2.2)
    have hrat : coordRatio w₀ u₀ (pascalMap u₀ v₀ w₀ hp6 1) = -2 := by
      have h1 := coordRatio_pascalMap_one hp6 hnc_j hu₀ hv₀ hw₀ hu_mem' hv_mem' hw_mem'
      rw [h1]
      have hr1 : coordRatio u₀ v₀ (p_a 1) = 2 := by
        simpa [p_a, pa_v, u₀, v₀] using hcr u₀ v₀ hu₀ hv₀ huv 1 2 (by
          intro h; have := congrFun h 0; norm_num [u₀, v₀] at this)
      have hr2 : coordRatio v₀ w₀ (p_b 0) = 1 := by
        simpa [p_b, pb_v, v₀, w₀] using hcr v₀ w₀ hv₀ hw₀ hvw 1 1 (by
          intro h; have := congrFun h 1; norm_num [v₀, w₀] at this)
      change -(coordRatio u₀ v₀ (p_a 1) * coordRatio v₀ w₀ (p_b 0)) = -2
      rw [hr1, hr2]; norm_num
    rw [heq, coordRatio_mk hw₀ hu₀ hwu] at hrat
    have hβα : β = -2 * α := by field_simp [hα] at hrat; linarith
    rw [heq, Projectivization.mk_eq_mk_iff']
    exact ⟨α, by ext i; fin_cases i <;> simp [w₀, u₀, hβα, mul_comm]⟩
  have hq2_v : pascalMap u₀ v₀ w₀ hp6 2 =
      Projectivization.mk ℝ ![0, 1, -2]
        (by intro h; have := congrFun h 1; norm_num at this) := by
    obtain ⟨α, β, hne', hα, _, heq⟩ := side_coords_off_pair hv₀ hw₀ hvw (hb_j ▸ hΨ.2.1.1)
      (hv_eq.symm ▸ hΨ.2.1.2.1) (hw_eq.symm ▸ hΨ.2.1.2.2)
    have hrat : coordRatio v₀ w₀ (pascalMap u₀ v₀ w₀ hp6 2) = -2 := by
      have h2 := coordRatio_pascalMap_two hp6 hnc_j hu₀ hv₀ hw₀ hu_mem' hv_mem' hw_mem'
      rw [h2]
      have hr5 : coordRatio w₀ u₀ (p_c 1) = 2 := by
        simpa [p_c, pc_v, w₀, u₀] using hcr w₀ u₀ hw₀ hu₀ hwu 1 2 (by
          intro h; have := congrFun h 2; norm_num [w₀, u₀] at this)
      have hr0 : coordRatio u₀ v₀ (p_a 0) = 1 := by
        simpa [p_a, pa_v, u₀, v₀] using hcr u₀ v₀ hu₀ hv₀ huv 1 1 (by
          intro h; have := congrFun h 0; norm_num [u₀, v₀] at this)
      change -(coordRatio w₀ u₀ (p_c 1) * coordRatio u₀ v₀ (p_a 0)) = -2
      rw [hr5, hr0]; norm_num
    rw [heq, coordRatio_mk hv₀ hw₀ hvw] at hrat
    have hβα : β = -2 * α := by field_simp [hα] at hrat; linarith
    rw [heq, Projectivization.mk_eq_mk_iff']
    exact ⟨α, by ext i; fin_cases i <;> simp [v₀, w₀, hβα, mul_comm]⟩
  refine ⟨a, b, c, hnc, u₀, v₀, w₀, p_a, p_b, p_c, hp6, hu₀, hv₀, hw₀, hu_mem, hv_mem, hw_mem,
    hpa, hpb, hpc, hinj, hF_ex, fun ⟨G, hG0, hG, hGΨ, hGa2, hGb2, hGc2⟩ ↦ ?_⟩
  let qv : Fin 6 → (Fin 3 → ℝ) :=
    ![![1, -2, 0], ![1, 3, 0], ![0, 1, -2], ![0, 1, 3], ![-2, 0, 1], ![3, 0, 1]]
  have hqv : ∀ i, qv i ≠ 0 := fun i h ↦ by
    fin_cases i
    · have := congrFun h 0; norm_num [qv] at this
    · have := congrFun h 0; norm_num [qv] at this
    · have := congrFun h 1; norm_num [qv] at this
    · have := congrFun h 1; norm_num [qv] at this
    · have := congrFun h 0; norm_num [qv] at this
    · have := congrFun h 0; norm_num [qv] at this
  have hq6_ntc : NoThreeCollinear (fun i ↦ Projectivization.mk ℝ (qv i) (hqv i)) :=
    noThreeCollinear_of_det_ne_zero hqv counterexample_qv_det_ne_zero
  have hqa_j : a = joinLine (hq6_ntc.1.ne (by decide : (0 : Fin 6) ≠ 1)) := eq_joinLine_of_mem _
    ((mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three, qv]))
    ((mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three, qv]))
  have hqb_j : b = joinLine (hq6_ntc.1.ne (by decide : (2 : Fin 6) ≠ 3)) := eq_joinLine_of_mem _
    ((mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three, qv]))
    ((mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three, qv]))
  have hqc_j : c = joinLine (hq6_ntc.1.ne (by decide : (4 : Fin 6) ≠ 5)) := eq_joinLine_of_mem _
    ((mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three, qv]))
    ((mk_mem_dualLine_mk_iff _ _).mpr (by simp [dotProduct, Fin.sum_univ_three, qv]))
  have hnc_q : ¬ IsConcurrent
      ({joinLine (hq6_ntc.1.ne (by decide : (0 : Fin 6) ≠ 1)),
        joinLine (hq6_ntc.1.ne (by decide : (2 : Fin 6) ≠ 3)),
        joinLine (hq6_ntc.1.ne (by decide : (4 : Fin 6) ≠ 5))} : Set (ℙ ℝ (Fin 3 → ℝ))) := by
    rw [← hqa_j, ← hqb_j, ← hqc_j]; exact hnc
  have hu_mem_q : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc_q).2.2).submodule := by
    have heq : Projectivization.mk ℝ u₀ hu₀ =
        meetPoint (pairwise_ne_of_not_isConcurrent hnc_q).2.2 := eq_meetPoint_of_mem _
      (hqc_j ▸ hu_eq ▸ meetPoint_mem_left hne.2.2) (hqa_j ▸ hu_eq ▸ meetPoint_mem_right hne.2.2)
    rw [← heq, Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _
  have hv_mem_q : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc_q).1).submodule := by
    have heq : Projectivization.mk ℝ v₀ hv₀ =
        meetPoint (pairwise_ne_of_not_isConcurrent hnc_q).1 := eq_meetPoint_of_mem _
      (hqa_j ▸ hv_eq ▸ meetPoint_mem_left hne.1) (hqb_j ▸ hv_eq ▸ meetPoint_mem_right hne.1)
    rw [← heq, Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _
  have hw_mem_q : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc_q).2.1).submodule := by
    have heq : Projectivization.mk ℝ w₀ hw₀ =
        meetPoint (pairwise_ne_of_not_isConcurrent hnc_q).2.1 := eq_meetPoint_of_mem _
      (hqb_j ▸ hw_eq ▸ meetPoint_mem_left hne.2.1) (hqc_j ▸ hw_eq ▸ meetPoint_mem_right hne.2.1)
    rw [← heq, Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _
  have hprod1 := (exists_conic_through_six_iff_characteristicRatio_mul_eq_one hq6_ntc hnc_q
    hu₀ hv₀ hw₀ hu_mem_q hv_mem_q hw_mem_q).mp
    ⟨G, hG0, hG, fun i ↦ by
      fin_cases i
      · exact hq0_v ▸ hGΨ 0
      · exact hGa2
      · exact hq2_v ▸ hGΨ 2
      · exact hGb2
      · exact hq1_v ▸ hGΨ 1
      · exact hGc2⟩
  simp only [characteristicRatio_def, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hprod1
  have hr_q0 : coordRatio u₀ v₀ (Projectivization.mk ℝ (qv 0) (hqv 0)) = -2 := by
    simpa [qv, u₀, v₀] using hcr u₀ v₀ hu₀ hv₀ huv 1 (-2) (by
      intro h; have := congrFun h 0; norm_num [u₀, v₀] at this)
  have hr_q1 : coordRatio u₀ v₀ (Projectivization.mk ℝ (qv 1) (hqv 1)) = 3 := by
    simpa [qv, u₀, v₀] using hcr u₀ v₀ hu₀ hv₀ huv 1 3 (by
      intro h; have := congrFun h 0; norm_num [u₀, v₀] at this)
  have hr_q2 : coordRatio v₀ w₀ (Projectivization.mk ℝ (qv 2) (hqv 2)) = -2 := by
    simpa [qv, v₀, w₀] using hcr v₀ w₀ hv₀ hw₀ hvw 1 (-2) (by
      intro h; have := congrFun h 1; norm_num [v₀, w₀] at this)
  have hr_q3 : coordRatio v₀ w₀ (Projectivization.mk ℝ (qv 3) (hqv 3)) = 3 := by
    simpa [qv, v₀, w₀] using hcr v₀ w₀ hv₀ hw₀ hvw 1 3 (by
      intro h; have := congrFun h 1; norm_num [v₀, w₀] at this)
  have hr_q4 : coordRatio w₀ u₀ (Projectivization.mk ℝ (qv 4) (hqv 4)) = -2 := by
    simpa [qv, w₀, u₀] using hcr w₀ u₀ hw₀ hu₀ hwu 1 (-2) (by
      intro h; have := congrFun h 2; norm_num [w₀, u₀] at this)
  have hr_q5 : coordRatio w₀ u₀ (Projectivization.mk ℝ (qv 5) (hqv 5)) = 3 := by
    simpa [qv, w₀, u₀] using hcr w₀ u₀ hw₀ hu₀ hwu 1 3 (by
      intro h; have := congrFun h 2; norm_num [w₀, u₀] at this)
  rw [hr_q0, hr_q1, hr_q2, hr_q3, hr_q4, hr_q5] at hprod1
  norm_num at hprod1

end WorkedExampleAndCounterexample

end Papers.arxiv_1201_1344
