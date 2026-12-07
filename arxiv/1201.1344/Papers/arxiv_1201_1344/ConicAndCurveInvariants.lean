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

public import Papers.arxiv_1201_1344.CharacteristicInvariant

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Conic Invariants and Degree-`n` Curve Characteristic Numbers

This module formalizes under standard Lean axioms the characteristic number invariant of plane
algebraic curves of arbitrary degree `n`, its specializations to lines, conics, and cubics,
multiplicativity for reducible curves, and the general degree-`n` triangle-curve existence criterion
with conic and cubic characterizations from Sections 3 and 4 of Zhongxuan Luo, *"An Invariant of
Algebraic Curves from the Pascal Theorem"*, `arXiv:1201.1344v1`.

## Main declarations

- **Curve characteristic numbers**: `Papers.arxiv_1201_1344.characteristicNumber`,
  `characteristicNumber_eq_of_reps`, `characteristicNumber_append`, `characteristicNumber_mul`,
  `notMem_curveZeroLocus_of_isLineIntersections`, `characteristicNumber_eq_neg_one_pow`,
  `characteristicRatio_mul_eq_neg_one_pow`, `line_characteristicNumber_eq_neg_one`,
  `conic_characteristicNumber_eq_one`, `conic_characteristicRatio_mul_eq_one`,
  `cubic_characteristicNumber_eq_neg_one`, `characteristicNumber_mul_typo_counterexample`.
- **Triangle-curve existence & conic/cubic criteria**:
  `triangle_rep_mk_ne`, `isLineComponent_of_vanishes_on_more_than_deg`,
  `exists_curve_of_triangleCharacteristicProduct_eq_neg_one_pow`,
  `exists_curve_of_pairwise_ne_iff`, `NoThreeCollinear`, `six_noThreeCollinear_off_vertices`,
  `conic_no_lineComponent_of_noThreeCollinear`, `exists_conic_through_six_on_triangle_iff`,
  `exists_conic_through_six_iff_triangleCharacteristicProduct_eq_one`,
  `exists_conic_through_six_iff_characteristicRatio_mul_eq_one`,
  `exists_cubic_differs_from_triangle_iff`,
  `exists_cubic_differs_from_triangle_iff_characteristicRatio_mul`.

## Source correspondence

Citing `Invariant_Luo_Final.tex` (lines 306–365, 450–473, 529–574,
661–664): Theorem 3.2 (`conic_characteristicNumber_eq_one`, `conic_characteristicRatio_mul_eq_one`);
Proposition 3.3 (`NoThreeCollinear`, `exists_conic_through_six_on_triangle_iff`,
`exists_conic_through_six_iff_triangleCharacteristicProduct_eq_one`,
`exists_conic_through_six_iff_characteristicRatio_mul_eq_one`); Definition 3.9 & remarks
(`characteristicNumber`, `characteristicNumber_mul`, `line_characteristicNumber_eq_neg_one`,
`conic_characteristicNumber_eq_one`); Theorem 4.1 (`cubic_characteristicNumber_eq_neg_one`);
Proposition 4.2 (`exists_cubic_differs_from_triangle_iff`,
`exists_cubic_differs_from_triangle_iff_characteristicRatio_mul`); Theorem 4.4
(`characteristicNumber_eq_neg_one_pow`, `characteristicRatio_mul_eq_neg_one_pow`).

## Formalization notes

In `Invariant_Luo_Final.tex` (lines 464–467), the reducible-curve
multiplicativity identity prints `\mathcal K_n(\Gamma_n) = \mathcal K_{n_1}(\Gamma_{n_1}) \cdot
\mathcal K_{n_1}(\Gamma_{n_1})` instead of `\mathcal K_{n_1}(\Gamma_{n_1}) \cdot
\mathcal K_{n_2}(\Gamma_{n_2})`. The literal formula is refuted over `ℝ` for `n₁ = 1, n₂ = 2` in
`characteristicNumber_mul_typo_counterexample`, and the repaired identity is proved in
`characteristicNumber_mul`.
-/

public section

open scoped LinearAlgebra.Projectivization Matrix

namespace Papers.arxiv_1201_1344

section CurveCharacteristicNumber

variable {K : Type*} [Field K]

/-- Any nonzero homogeneous representatives `u₀, v₀, w₀` of the three vertices of a non-concurrent
triangle `a, b, c` are pairwise projectively distinct and their joins recover `a, b, c`. -/
theorem triangle_rep_mk_ne {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule) :
    ∃ (huv : Projectivization.mk K u₀ hu₀ ≠ Projectivization.mk K v₀ hv₀)
      (hvw : Projectivization.mk K v₀ hv₀ ≠ Projectivization.mk K w₀ hw₀)
      (hwu : Projectivization.mk K w₀ hw₀ ≠ Projectivization.mk K u₀ hu₀),
      a = joinLine huv ∧ b = joinLine hvw ∧ c = joinLine hwu := by
  have hvne := triangle_vertices_pairwise_ne hnc
  have hu := mk_eq_of_mem_submodule hu₀ hu₀_mem; have hv := mk_eq_of_mem_submodule hv₀ hv₀_mem
  have hw := mk_eq_of_mem_submodule hw₀ hw₀_mem
  exact ⟨by rw [hu, hv]; exact hvne.1, by rw [hv, hw]; exact hvne.2.1,
    by rw [hw, hu]; exact hvne.2.2,
    eq_joinLine_of_mem _ (hu ▸ meetPoint_mem_right _) (hv ▸ meetPoint_mem_left _),
    eq_joinLine_of_mem _ (hv ▸ meetPoint_mem_right _) (hw ▸ meetPoint_mem_left _),
    eq_joinLine_of_mem _ (hw ▸ meetPoint_mem_right _) (hu ▸ meetPoint_mem_left _)⟩

private lemma joinLine_reps_eq_sides' {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K)))) :
    let hne := pairwise_ne_of_not_isConcurrent hnc
    let u := meetPoint hne.2.2; let v := meetPoint hne.1; let w := meetPoint hne.2.1
    ∃ (huv : Projectivization.mk K u.rep u.rep_ne_zero ≠ Projectivization.mk K v.rep v.rep_ne_zero)
      (hvw : Projectivization.mk K v.rep v.rep_ne_zero ≠ Projectivization.mk K w.rep w.rep_ne_zero)
      (hwu : Projectivization.mk K w.rep w.rep_ne_zero ≠ Projectivization.mk K u.rep u.rep_ne_zero),
      a = joinLine huv ∧ b = joinLine hvw ∧ c = joinLine hwu := by
  have hmem : ∀ p : ℙ K (Fin 3 → K), p.rep ∈ p.submodule := fun p ↦ by
    rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _
  exact triangle_rep_mk_ne hnc _ _ _ (hmem _) (hmem _) (hmem _)

/-- Characteristic number of a degree-`n` plane curve cut by three non-concurrent lines `a, b, c`
at multiplicity-counted intersections `p_a, p_b, p_c`. -/
@[expose] noncomputable def characteristicNumber {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K)))) {n : ℕ}
    (p_a p_b p_c : Fin n → ℙ K (Fin 3 → K)) : K :=
  triangleCharacteristicProduct hnc p_a p_b p_c

/-- Unfolding equation for `characteristicNumber`. -/
theorem characteristicNumber_def {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K)))) {n : ℕ}
    (p_a p_b p_c : Fin n → ℙ K (Fin 3 → K)) :
    characteristicNumber hnc p_a p_b p_c = triangleCharacteristicProduct hnc p_a p_b p_c := rfl

/-- Independence of `characteristicNumber` from nonzero homogeneous vertex representatives, for
points avoiding the triangle vertices. -/
theorem characteristicNumber_eq_of_reps {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule)
    {n : ℕ} {p_a p_b p_c : Fin n → ℙ K (Fin 3 → K)} (hpa : ∀ i, p_a i ∈ dualLine a)
    (hpb : ∀ i, p_b i ∈ dualLine b) (hpc : ∀ i, p_c i ∈ dualLine c)
    (hpa_u : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hpa_v : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_v : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_w : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_w : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_u : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2) :
    characteristicRatio u₀ v₀ p_a * characteristicRatio v₀ w₀ p_b *
      characteristicRatio w₀ u₀ p_c = characteristicNumber hnc p_a p_b p_c :=
  triangleCharacteristicProduct_eq_of_reps hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem
    hpa hpb hpc hpa_u hpa_v hpb_v hpb_w hpc_w hpc_u

/-- Concatenating two families on each side multiplies their characteristic numbers. -/
theorem characteristicNumber_append {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K)))) {n₁ n₂ : ℕ}
    (p_a1 p_b1 p_c1 : Fin n₁ → ℙ K (Fin 3 → K)) (p_a2 p_b2 p_c2 : Fin n₂ → ℙ K (Fin 3 → K)) :
    characteristicNumber hnc (Fin.append p_a1 p_a2) (Fin.append p_b1 p_b2)
        (Fin.append p_c1 p_c2) =
      characteristicNumber hnc p_a1 p_b1 p_c1 * characteristicNumber hnc p_a2 p_b2 p_c2 := by
  simp only [characteristicNumber_def, triangleCharacteristicProduct_def,
    characteristicRatio_append]; ring

/-- Multiplicativity of line intersections and characteristic numbers for reducible curves whose
components avoid the triangle vertices. -/
theorem characteristicNumber_mul {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {F₁ F₂ : MvPolynomial (Fin 3) K} {n₁ n₂ : ℕ}
    (_hF₁ : F₁.IsHomogeneous n₁) (_hF₂ : F₂.IsHomogeneous n₂)
    (_hu_not : meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2 ∉ curveZeroLocus (F₁ * F₂))
    (_hv_not : meetPoint (pairwise_ne_of_not_isConcurrent hnc).1 ∉ curveZeroLocus (F₁ * F₂))
    (_hw_not : meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1 ∉ curveZeroLocus (F₁ * F₂))
    {p_a1 p_b1 p_c1 : Fin n₁ → ℙ K (Fin 3 → K)} {p_a2 p_b2 p_c2 : Fin n₂ → ℙ K (Fin 3 → K)}
    (hpa1 : IsLineIntersections a F₁ p_a1) (hpb1 : IsLineIntersections b F₁ p_b1)
    (hpc1 : IsLineIntersections c F₁ p_c1) (hpa2 : IsLineIntersections a F₂ p_a2)
    (hpb2 : IsLineIntersections b F₂ p_b2) (hpc2 : IsLineIntersections c F₂ p_c2) :
    IsLineIntersections a (F₁ * F₂) (Fin.append p_a1 p_a2) ∧
    IsLineIntersections b (F₁ * F₂) (Fin.append p_b1 p_b2) ∧
    IsLineIntersections c (F₁ * F₂) (Fin.append p_c1 p_c2) ∧
    characteristicNumber hnc (Fin.append p_a1 p_a2) (Fin.append p_b1 p_b2)
      (Fin.append p_c1 p_c2) =
      characteristicNumber hnc p_a1 p_b1 p_c1 * characteristicNumber hnc p_a2 p_b2 p_c2 :=
  ⟨isLineIntersections_mul hpa1 hpa2, isLineIntersections_mul hpb1 hpb2,
    isLineIntersections_mul hpc1 hpc2,
    characteristicNumber_append hnc p_a1 p_b1 p_c1 p_a2 p_b2 p_c2⟩

/-- If `F` has line intersections `p` on `a = (u, v)` avoiding `[u]` and `[v]`, then neither
`[u]` nor `[v]` lies on `curveZeroLocus F`. -/
theorem notMem_curveZeroLocus_of_isLineIntersections {a : ℙ K (Fin 3 → K)}
    {F : MvPolynomial (Fin 3) K} {n : ℕ} (hF : F.IsHomogeneous n)
    {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) (ha : a = joinLine huv)
    {p : Fin n → ℙ K (Fin 3 → K)} (hp : IsLineIntersections a F p)
    (hpu : ∀ i, p i ≠ Projectivization.mk K u hu) (hpv : ∀ i, p i ≠ Projectivization.mk K v hv) :
    Projectivization.mk K u hu ∉ curveZeroLocus F ∧
    Projectivization.mk K v hv ∉ curveZeroLocus F := by
  obtain ⟨c, α, β, _, hc, hpeq, hfac⟩ := hp.2 u v hu hv huv ha
  refine ⟨fun hu_mem ↦ ?_, fun hv_mem ↦ ?_⟩
  · have h1 := congrArg (MvPolynomial.eval ![1, 0]) hfac
    rw [eval_restrictToLine, one_smul, zero_smul, add_zero,
      (mem_curveZeroLocus_mk_iff hF hu).mp hu_mem] at h1
    simp only [map_mul, map_prod, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero] at h1
    obtain ⟨i, _, hβi⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp h1.symm).resolve_left hc)
    exact hpu i (by rw [hpeq i, Projectivization.mk_eq_mk_iff']; exact ⟨α i, by simp [hβi]⟩)
  · have h1 := congrArg (MvPolynomial.eval ![0, 1]) hfac
    rw [eval_restrictToLine, zero_smul, one_smul, zero_add,
      (mem_curveZeroLocus_mk_iff hF hv).mp hv_mem] at h1
    simp only [map_mul, map_prod, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, zero_sub,
      Finset.prod_neg, Finset.card_univ, Fintype.card_fin] at h1
    obtain ⟨i, _, hαi⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp
      (show (c * (-1 : K) ^ n) * (∏ i : Fin n, α i) = 0 by rw [mul_assoc]; exact h1.symm)
      ).resolve_left (mul_ne_zero hc (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))))
    exact hpv i (by rw [hpeq i, Projectivization.mk_eq_mk_iff']; exact ⟨β i, by simp [hαi]⟩)

/-- The characteristic number of any homogeneous degree-`n` plane curve cut by three non-concurrent
lines whose vertices avoid the curve equals `(-1)^n`. -/
theorem characteristicNumber_eq_neg_one_pow {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {F : MvPolynomial (Fin 3) K} {n : ℕ} (hF : F.IsHomogeneous n)
    (hu_not : meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2 ∉ curveZeroLocus F)
    (hv_not : meetPoint (pairwise_ne_of_not_isConcurrent hnc).1 ∉ curveZeroLocus F)
    (hw_not : meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1 ∉ curveZeroLocus F)
    {p_a p_b p_c : Fin n → ℙ K (Fin 3 → K)} (hpa : IsLineIntersections a F p_a)
    (hpb : IsLineIntersections b F p_b) (hpc : IsLineIntersections c F p_c) :
    characteristicNumber hnc p_a p_b p_c = (-1 : K) ^ n := by
  let hne := pairwise_ne_of_not_isConcurrent hnc
  let u := meetPoint hne.2.2; let v := meetPoint hne.1; let w := meetPoint hne.2.1
  obtain ⟨huv, hvw, hwu, ha, hb, hc⟩ := joinLine_reps_eq_sides' hnc
  let eu := MvPolynomial.eval u.rep F; let ev := MvPolynomial.eval v.rep F
  let ew := MvPolynomial.eval w.rep F
  have hFu : eu ≠ 0 := by rwa [ne_eq, ← mem_curveZeroLocus_iff_eval_rep hF]
  have hFv : ev ≠ 0 := by rwa [ne_eq, ← mem_curveZeroLocus_iff_eval_rep hF]
  have hFw : ew ≠ 0 := by rwa [ne_eq, ← mem_curveZeroLocus_iff_eval_rep hF]
  rw [characteristicNumber_def, triangleCharacteristicProduct_def]; dsimp only
  rw [characteristicRatio_of_isLineIntersections hF u.rep_ne_zero v.rep_ne_zero huv ha
      (by simpa [Projectivization.mk_rep] using hv_not) hpa,
    characteristicRatio_of_isLineIntersections hF v.rep_ne_zero w.rep_ne_zero hvw hb
      (by simpa [Projectivization.mk_rep] using hw_not) hpb,
    characteristicRatio_of_isLineIntersections hF w.rep_ne_zero u.rep_ne_zero hwu hc
      (by simpa [Projectivization.mk_rep] using hu_not) hpc]
  have hpow : (-1 : K) ^ n * (-1 : K) ^ n * (-1 : K) ^ n = (-1 : K) ^ n := by
    rw [← mul_pow, ← mul_pow]; congr 1; ring
  have hfrac : (eu / ev) * (ev / ew) * (ew / eu) = 1 := by field_simp [hFu, hFv, hFw]
  calc ((-1 : K) ^ n * (eu / ev)) * ((-1 : K) ^ n * (ev / ew)) * ((-1 : K) ^ n * (ew / eu))
      = ((-1 : K) ^ n * (-1 : K) ^ n * (-1 : K) ^ n) * ((eu / ev) * (ev / ew) * (ew / eu)) := by
        ring
    _ = (-1 : K) ^ n := by rw [hpow, hfrac, mul_one]

/-- Arbitrary-representative form of the degree-`n` curve characteristic number invariant. -/
theorem characteristicRatio_mul_eq_neg_one_pow {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {F : MvPolynomial (Fin 3) K} {n : ℕ} (hF : F.IsHomogeneous n)
    (hu_not : meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2 ∉ curveZeroLocus F)
    (hv_not : meetPoint (pairwise_ne_of_not_isConcurrent hnc).1 ∉ curveZeroLocus F)
    (hw_not : meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1 ∉ curveZeroLocus F)
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule)
    {p_a p_b p_c : Fin n → ℙ K (Fin 3 → K)} (hpa : IsLineIntersections a F p_a)
    (hpb : IsLineIntersections b F p_b) (hpc : IsLineIntersections c F p_c) :
    characteristicRatio u₀ v₀ p_a * characteristicRatio v₀ w₀ p_b *
      characteristicRatio w₀ u₀ p_c = (-1 : K) ^ n := by
  rw [characteristicNumber_eq_of_reps hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem hpa.1 hpb.1 hpc.1
    (fun i h ↦ hu_not (h ▸ hpa.mem_curveZeroLocus hF i))
    (fun i h ↦ hv_not (h ▸ hpa.mem_curveZeroLocus hF i))
    (fun i h ↦ hv_not (h ▸ hpb.mem_curveZeroLocus hF i))
    (fun i h ↦ hw_not (h ▸ hpb.mem_curveZeroLocus hF i))
    (fun i h ↦ hw_not (h ▸ hpc.mem_curveZeroLocus hF i))
    (fun i h ↦ hu_not (h ▸ hpc.mem_curveZeroLocus hF i))]
  exact characteristicNumber_eq_neg_one_pow hnc hF hu_not hv_not hw_not hpa hpb hpc

/-- The characteristic number of a line (degree `1` curve) off the triangle vertices equals `-1`. -/
theorem line_characteristicNumber_eq_neg_one {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {F : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous 1)
    (hu_not : meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2 ∉ curveZeroLocus F)
    (hv_not : meetPoint (pairwise_ne_of_not_isConcurrent hnc).1 ∉ curveZeroLocus F)
    (hw_not : meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1 ∉ curveZeroLocus F)
    {p_a p_b p_c : Fin 1 → ℙ K (Fin 3 → K)} (hpa : IsLineIntersections a F p_a)
    (hpb : IsLineIntersections b F p_b) (hpc : IsLineIntersections c F p_c) :
    characteristicNumber hnc p_a p_b p_c = -1 := by
  simpa using characteristicNumber_eq_neg_one_pow hnc hF hu_not hv_not hw_not hpa hpb hpc

/-- The characteristic number of a conic (degree `2` curve) off the triangle vertices equals `1`. -/
theorem conic_characteristicNumber_eq_one {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {F : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous 2)
    (hu_not : meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2 ∉ curveZeroLocus F)
    (hv_not : meetPoint (pairwise_ne_of_not_isConcurrent hnc).1 ∉ curveZeroLocus F)
    (hw_not : meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1 ∉ curveZeroLocus F)
    {p_a p_b p_c : Fin 2 → ℙ K (Fin 3 → K)} (hpa : IsLineIntersections a F p_a)
    (hpb : IsLineIntersections b F p_b) (hpc : IsLineIntersections c F p_c) :
    characteristicNumber hnc p_a p_b p_c = 1 := by
  simpa using characteristicNumber_eq_neg_one_pow hnc hF hu_not hv_not hw_not hpa hpb hpc

/-- Explicit characteristic-ratio form of the conic invariant for any vertex representatives. -/
theorem conic_characteristicRatio_mul_eq_one {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {F : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous 2)
    (hu_not : meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2 ∉ curveZeroLocus F)
    (hv_not : meetPoint (pairwise_ne_of_not_isConcurrent hnc).1 ∉ curveZeroLocus F)
    (hw_not : meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1 ∉ curveZeroLocus F)
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule)
    {p_a p_b p_c : Fin 2 → ℙ K (Fin 3 → K)} (hpa : IsLineIntersections a F p_a)
    (hpb : IsLineIntersections b F p_b) (hpc : IsLineIntersections c F p_c) :
    characteristicRatio u₀ v₀ p_a * characteristicRatio v₀ w₀ p_b *
      characteristicRatio w₀ u₀ p_c = 1 := by
  simpa using characteristicRatio_mul_eq_neg_one_pow hnc hF hu_not hv_not hw_not
    hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem hpa hpb hpc

/-- The characteristic number of a cubic (degree `3` curve) off the triangle vertices equals `-1`.
-/
theorem cubic_characteristicNumber_eq_neg_one {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {F : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous 3)
    (hu_not : meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2 ∉ curveZeroLocus F)
    (hv_not : meetPoint (pairwise_ne_of_not_isConcurrent hnc).1 ∉ curveZeroLocus F)
    (hw_not : meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1 ∉ curveZeroLocus F)
    {p_a p_b p_c : Fin 3 → ℙ K (Fin 3 → K)} (hpa : IsLineIntersections a F p_a)
    (hpb : IsLineIntersections b F p_b) (hpc : IsLineIntersections c F p_c) :
    characteristicNumber hnc p_a p_b p_c = -1 := by
  simpa [show (-1 : K) ^ 3 = -1 by ring] using
    characteristicNumber_eq_neg_one_pow hnc hF hu_not hv_not hw_not hpa hpb hpc

private lemma pairwise_fin_two {α : Type*} {x y : α} (hxy : x ≠ y) :
    Pairwise (fun i j : Fin 2 ↦ ![x, y] i ≠ ![x, y] j) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all [hxy.symm]

private lemma coord_linear_intersections (c₀ c₁ c₂ : ℝ) (h0 : c₀ ≠ 0) (h1 : c₁ ≠ 0) (h2 : c₂ ≠ 0) :
    let hnc := not_isConcurrent_coordPoints (K := ℝ)
    let hne := pairwise_ne_of_not_isConcurrent hnc
    let F : MvPolynomial (Fin 3) ℝ := MvPolynomial.C c₀ * MvPolynomial.X 0 +
      MvPolynomial.C c₁ * MvPolynomial.X 1 + MvPolynomial.C c₂ * MvPolynomial.X 2
    ∃ (p_a p_b p_c : Fin 1 → ℙ ℝ (Fin 3 → ℝ)), F.IsHomogeneous 1 ∧
      meetPoint hne.2.2 ∉ curveZeroLocus F ∧ meetPoint hne.1 ∉ curveZeroLocus F ∧
      meetPoint hne.2.1 ∉ curveZeroLocus F ∧ IsLineIntersections (coordPoint 0) F p_a ∧
      IsLineIntersections (coordPoint 1) F p_b ∧ IsLineIntersections (coordPoint 2) F p_c := by
  intro hnc hne F
  have hF : F.IsHomogeneous 1 :=
    ((MvPolynomial.isHomogeneous_C_mul_X c₀ 0).add (MvPolynomial.isHomogeneous_C_mul_X c₁ 1)).add
      (MvPolynomial.isHomogeneous_C_mul_X c₂ 2)
  have hcp : ∀ i j : Fin 3, i ≠ j → coordPoint (K := ℝ) i ∈ dualLine (coordPoint j) :=
    fun i j hij ↦ by
      rw [coordPoint_def (K := ℝ) i, coordPoint_def (K := ℝ) j, mk_mem_dualLine_mk_iff]
      simp [hij]
  have hu : meetPoint hne.2.2 ∉ curveZeroLocus F := fun h ↦ h1 <| by
    rw [← eq_meetPoint_of_mem hne.2.2 (hcp 1 2 (by decide)) (hcp 1 0 (by decide)),
      coordPoint_def, mem_curveZeroLocus_mk_iff hF] at h; simpa [F] using h
  have hv : meetPoint hne.1 ∉ curveZeroLocus F := fun h ↦ h2 <| by
    rw [← eq_meetPoint_of_mem hne.1 (hcp 2 0 (by decide)) (hcp 2 1 (by decide)),
      coordPoint_def, mem_curveZeroLocus_mk_iff hF] at h; simpa [F] using h
  have hw : meetPoint hne.2.1 ∉ curveZeroLocus F := fun h ↦ h0 <| by
    rw [← eq_meetPoint_of_mem hne.2.1 (hcp 0 1 (by decide)) (hcp 0 2 (by decide)),
      coordPoint_def, mem_curveZeroLocus_mk_iff hF] at h; simpa [F] using h
  have mkI : ∀ {l p q : ℙ ℝ (Fin 3 → ℝ)}, p ∈ dualLine l → p ∉ curveZeroLocus F →
      q ∈ dualLine l → q ∈ curveZeroLocus F → IsLineIntersections l F ![q] :=
    fun {l p q} hpl hpn hql hqc ↦ isLineIntersections_of_pairwise_ne hF
      (fun ⟨Q, hQ⟩ ↦ hpn <| mem_curveZeroLocus_iff.mpr fun v hv ↦ by
        rw [hQ, map_mul, mem_curveZeroLocus_iff.mp (show p ∈ curveZeroLocus (linePoly l) by
          rwa [curveZeroLocus_linePoly]) v hv, zero_mul])
      (fun i ↦ by fin_cases i; exact hql) (fun i ↦ by fin_cases i; exact hqc)
      (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
  exact ⟨![Projectivization.mk ℝ ![0, c₂, -c₁] (fun h ↦ h2 (by simpa using congrFun h 1))],
    ![Projectivization.mk ℝ ![c₂, 0, -c₀] (fun h ↦ h2 (by simpa using congrFun h 0))],
    ![Projectivization.mk ℝ ![c₁, -c₀, 0] (fun h ↦ h1 (by simpa using congrFun h 0))],
    hF, hu, hv, hw,
    mkI (meetPoint_mem_right hne.2.2) hu
      (by rw [coordPoint_def, mk_mem_dualLine_mk_iff]; simp)
      ((mem_curveZeroLocus_mk_iff hF _).mpr (by simp [F]; ring)),
    mkI (meetPoint_mem_right hne.1) hv
      (by rw [coordPoint_def, mk_mem_dualLine_mk_iff]; simp)
      ((mem_curveZeroLocus_mk_iff hF _).mpr (by simp [F]; ring)),
    mkI (meetPoint_mem_right hne.2.1) hw
      (by rw [coordPoint_def, mk_mem_dualLine_mk_iff]; simp)
      ((mem_curveZeroLocus_mk_iff hF _).mpr (by simp [F]; ring))⟩

/-- Concrete real counterexample refuting the literal repeated-subscript reducible-curve formula
`K_{n₁ + n₂}(Γ₁ ∪ Γ₂) = K_{n₁}(Γ₁) * K_{n₁}(Γ₁)` for `n₁ = 1` and `n₂ = 2`. -/
theorem characteristicNumber_mul_typo_counterexample :
    ∃ (a b c : ℙ ℝ (Fin 3 → ℝ)) (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ ℝ (Fin 3 → ℝ))))
      (F₁ F₂ : MvPolynomial (Fin 3) ℝ) (p_a1 p_b1 p_c1 : Fin 1 → ℙ ℝ (Fin 3 → ℝ))
      (p_a2 p_b2 p_c2 : Fin 2 → ℙ ℝ (Fin 3 → ℝ)),
      F₁.IsHomogeneous 1 ∧ F₂.IsHomogeneous 2 ∧ IsLineIntersections a F₁ p_a1 ∧
      IsLineIntersections b F₁ p_b1 ∧ IsLineIntersections c F₁ p_c1 ∧
      IsLineIntersections a F₂ p_a2 ∧ IsLineIntersections b F₂ p_b2 ∧
      IsLineIntersections c F₂ p_c2 ∧ IsLineIntersections a (F₁ * F₂) (Fin.append p_a1 p_a2) ∧
      IsLineIntersections b (F₁ * F₂) (Fin.append p_b1 p_b2) ∧
      IsLineIntersections c (F₁ * F₂) (Fin.append p_c1 p_c2) ∧
      characteristicNumber hnc (Fin.append p_a1 p_a2) (Fin.append p_b1 p_b2)
        (Fin.append p_c1 p_c2) = -1 ∧
      characteristicNumber hnc p_a1 p_b1 p_c1 * characteristicNumber hnc p_a1 p_b1 p_c1 = 1 ∧
      characteristicNumber hnc (Fin.append p_a1 p_a2) (Fin.append p_b1 p_b2)
        (Fin.append p_c1 p_c2) ≠
        characteristicNumber hnc p_a1 p_b1 p_c1 * characteristicNumber hnc p_a1 p_b1 p_c1 := by
  have hnc := not_isConcurrent_coordPoints (K := ℝ)
  obtain ⟨pa1, pb1, pc1, hF1, hu1, hv1, hw1, hpa1, hpb1, hpc1⟩ :=
    coord_linear_intersections 1 1 1 one_ne_zero one_ne_zero one_ne_zero
  obtain ⟨pa2, pb2, pc2, hF2, hu2, hv2, hw2, hpa2, hpb2, hpc2⟩ :=
    coord_linear_intersections 1 2 1 one_ne_zero (by norm_num) one_ne_zero
  obtain ⟨pa3, pb3, pc3, hF3, hu3, hv3, hw3, hpa3, hpb3, hpc3⟩ :=
    coord_linear_intersections 1 1 2 one_ne_zero one_ne_zero (by norm_num)
  let F₁ : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.C 1 * MvPolynomial.X 0 + MvPolynomial.C 1 * MvPolynomial.X 1 +
      MvPolynomial.C 1 * MvPolynomial.X 2
  let F₂ : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.C 1 * MvPolynomial.X 0 + MvPolynomial.C 2 * MvPolynomial.X 1 +
      MvPolynomial.C 1 * MvPolynomial.X 2
  let F₃ : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.C 1 * MvPolynomial.X 0 + MvPolynomial.C 1 * MvPolynomial.X 1 +
      MvPolynomial.C 2 * MvPolynomial.X 2
  have hu23 : meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2 ∉ curveZeroLocus (F₂ * F₃) := by
    rw [curveZeroLocus_mul hF2 hF3, Set.mem_union]; rintro (h | h) <;> [exact hu2 h; exact hu3 h]
  have hv23 : meetPoint (pairwise_ne_of_not_isConcurrent hnc).1 ∉ curveZeroLocus (F₂ * F₃) := by
    rw [curveZeroLocus_mul hF2 hF3, Set.mem_union]; rintro (h | h) <;> [exact hv2 h; exact hv3 h]
  have hw23 : meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1 ∉ curveZeroLocus (F₂ * F₃) := by
    rw [curveZeroLocus_mul hF2 hF3, Set.mem_union]; rintro (h | h) <;> [exact hw2 h; exact hw3 h]
  have hu123 : meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2 ∉
      curveZeroLocus (F₁ * (F₂ * F₃)) := by
    rw [curveZeroLocus_mul hF1 (hF2.mul hF3), Set.mem_union]
    rintro (h | h) <;> [exact hu1 h; exact hu23 h]
  have hv123 : meetPoint (pairwise_ne_of_not_isConcurrent hnc).1 ∉
      curveZeroLocus (F₁ * (F₂ * F₃)) := by
    rw [curveZeroLocus_mul hF1 (hF2.mul hF3), Set.mem_union]
    rintro (h | h) <;> [exact hv1 h; exact hv23 h]
  have hw123 : meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1 ∉
      curveZeroLocus (F₁ * (F₂ * F₃)) := by
    rw [curveZeroLocus_mul hF1 (hF2.mul hF3), Set.mem_union]
    rintro (h | h) <;> [exact hw1 h; exact hw23 h]
  obtain ⟨hpa23, hpb23, hpc23, hK23⟩ :=
    characteristicNumber_mul hnc hF2 hF3 hu23 hv23 hw23 hpa2 hpb2 hpc2 hpa3 hpb3 hpc3
  obtain ⟨hpa123, hpb123, hpc123, hK123⟩ :=
    characteristicNumber_mul hnc hF1 (hF2.mul hF3)
      hu123 hv123 hw123 hpa1 hpb1 hpc1 hpa23 hpb23 hpc23
  have hK1 := line_characteristicNumber_eq_neg_one hnc hF1 hu1 hv1 hw1 hpa1 hpb1 hpc1
  have hK2 := line_characteristicNumber_eq_neg_one hnc hF2 hu2 hv2 hw2 hpa2 hpb2 hpc2
  have hK3 := line_characteristicNumber_eq_neg_one hnc hF3 hu3 hv3 hw3 hpa3 hpb3 hpc3
  exact ⟨coordPoint 0, coordPoint 1, coordPoint 2, hnc, _, _, pa1, pb1, pc1,
    Fin.append pa2 pa3, Fin.append pb2 pb3, Fin.append pc2 pc3,
    hF1, hF2.mul hF3, hpa1, hpb1, hpc1, hpa23, hpb23, hpc23, hpa123, hpb123, hpc123,
    by rw [hK123, hK23, hK1, hK2, hK3]; norm_num, by rw [hK1]; norm_num,
    by rw [hK123, hK23, hK1, hK2, hK3]; norm_num⟩

end CurveCharacteristicNumber

section TriangleCurveExistence

variable {K : Type*} [Field K]

private lemma isHomogeneous_of_mul_homog {P Q : MvPolynomial (Fin 3) K} {m n : ℕ}
    (hPQ : (P * Q).IsHomogeneous (m + n)) (hP : P.IsHomogeneous m) (hP0 : P ≠ 0) :
    Q.IsHomogeneous n := by
  have hcz : ∀ d, d ≠ n → MvPolynomial.homogeneousComponent d Q = 0 := fun d hdn ↦ by
    have hm := hP.homogeneousComponent_mul_right Q (d + m)
    rw [mul_comm Q P, ite_eq_left (Nat.le_add_left m d), Nat.add_sub_cancel] at hm
    have h0 := MvPolynomial.homogeneousComponent_eq_zero' (d + m) (P * Q) fun s hs ↦ by
      have hd : s.degree = m + n := by
        simpa [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum] using
          hPQ (MvPolynomial.mem_support_iff.mp hs)
      omega
    exact (mul_eq_zero.mp (h0 ▸ hm).symm).resolve_right hP0
  have hQ_eq : Q = MvPolynomial.homogeneousComponent n Q := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent Q]
    by_cases hlt : n ∈ Finset.range (Q.totalDegree + 1)
    · rw [Finset.sum_eq_single n (fun d _ ↦ hcz d) (fun h ↦ (h hlt).elim)]
    · rw [Finset.sum_eq_zero fun d hd ↦ hcz d (fun h ↦ hlt (h ▸ hd))]
      exact (MvPolynomial.homogeneousComponent_eq_zero n Q (by
        simp only [Finset.mem_range, not_lt] at hlt; omega)).symm
  exact hQ_eq ▸ MvPolynomial.homogeneousComponent_isHomogeneous n Q

/-- Any homogeneous degree-`d` polynomial vanishing at `d + 1` pairwise distinct points of a line
`a` has `a` as a line component. -/
theorem isLineComponent_of_vanishes_on_more_than_deg {a : ℙ K (Fin 3 → K)}
    {F : MvPolynomial (Fin 3) K} {d : ℕ} (hF : F.IsHomogeneous d)
    {p : Fin (d + 1) → ℙ K (Fin 3 → K)} (hmem : ∀ i, p i ∈ dualLine a)
    (hcurve : ∀ i, p i ∈ curveZeroLocus F) (hpair : Pairwise (fun i j ↦ p i ≠ p j)) :
    IsLineComponent a F := by
  by_contra hna
  have hp' := isLineIntersections_of_pairwise_ne hF hna (fun i : Fin d ↦ hmem i.castSucc)
    (fun i ↦ hcurve i.castSucc) (fun i j hij ↦ hpair ((Fin.castSucc_injective d).ne hij))
  obtain ⟨u, v, hu, hv, huv, ha⟩ := exists_joinLine_eq a
  obtain ⟨c, α, β, hne, hc, hpeq, hfac⟩ := hp'.2 u v hu hv huv ha
  obtain ⟨s, t, hst⟩ := exists_rep_eq_smul_add_smul hu hv huv (ha ▸ hmem (Fin.last d))
  have hq0 : MvPolynomial.eval ![s, t] (restrictToLine u v F) = 0 := by
    rw [eval_restrictToLine, hst]; exact (mem_curveZeroLocus_iff_eval_rep hF).mp (hcurve _)
  rw [hfac] at hq0
  simp only [map_mul, map_prod, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hq0
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hq0).resolve_left hc)
  have hrel : β i * s = α i * t := sub_eq_zero.mp hi
  have hst_ne : s • u + t • v ≠ 0 := hst ▸ (p (Fin.last d)).rep_ne_zero
  apply hpair (Fin.castSucc_lt_last i).ne
  have hpi : p i.castSucc = Projectivization.mk K (α i • u + β i • v) (hne i) := hpeq i
  rw [hpi, ← (p (Fin.last d)).mk_rep, Projectivization.mk_eq_mk_iff']
  by_cases hα : α i = 0
  · have hs : s = 0 := (mul_eq_zero.mp (by rwa [hα, zero_mul] at hrel)).resolve_left
      (fun h ↦ hne i (by simp [hα, h]))
    have ht : t ≠ 0 := fun h ↦ hst_ne (by simp [hs, h])
    exact ⟨β i / t, by rw [← hst, hα, hs, zero_smul, zero_add, zero_add, smul_smul,
      div_mul_cancel₀ _ ht]⟩
  · have hs : s ≠ 0 := fun hs0 ↦ hst_ne <| by
      rw [hs0, mul_zero] at hrel; simp [hs0, (mul_eq_zero.mp hrel.symm).resolve_left hα]
    refine ⟨α i / s, ?_⟩
    rw [← hst, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hs]
    congr 2; rw [div_mul_eq_mul_div, div_eq_iff hs]; exact hrel.symm

private lemma exists_side_coords_off_vertices {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) {n : ℕ}
    {p : Fin n → ℙ K (Fin 3 → K)} (hmem : ∀ i, p i ∈ dualLine (joinLine huv))
    (hpu : ∀ i, p i ≠ Projectivization.mk K u hu) (hpv : ∀ i, p i ≠ Projectivization.mk K v hv) :
    ∃ (α β : Fin n → K) (hne : ∀ i, α i • u + β i • v ≠ 0), (∀ i, α i ≠ 0) ∧ (∀ i, β i ≠ 0) ∧
      (∀ i, p i = Projectivization.mk K (α i • u + β i • v) (hne i)) := by
  choose α β hαβ using fun i ↦ exists_rep_eq_smul_add_smul hu hv huv (hmem i)
  have hne : ∀ i, α i • u + β i • v ≠ 0 := fun i ↦ hαβ i ▸ (p i).rep_ne_zero
  have hp_eq : ∀ i, p i = Projectivization.mk K (α i • u + β i • v) (hne i) := fun i ↦ by
    rw [← (p i).mk_rep, Projectivization.mk_eq_mk_iff']; exact ⟨1, by rw [one_smul, hαβ i]⟩
  exact ⟨α, β, hne,
    fun i h0 ↦ hpv i (by rw [hp_eq i, Projectivization.mk_eq_mk_iff']; exact ⟨β i, by simp [h0]⟩),
    fun i h0 ↦ hpu i (by rw [hp_eq i, Projectivization.mk_eq_mk_iff']; exact ⟨α i, by simp [h0]⟩),
    hp_eq⟩

private noncomputable def sideMidPoly {n : ℕ} (α β : Fin n → K) (i j : Fin 3) :
    MvPolynomial (Fin 3) K :=
  (∏ k : Fin n, (MvPolynomial.C (β k) * MvPolynomial.X i -
    MvPolynomial.C (α k) * MvPolynomial.X j)) -
    MvPolynomial.C (∏ k : Fin n, β k) * MvPolynomial.X i ^ n -
    MvPolynomial.C ((-1 : K) ^ n * ∏ k : Fin n, α k) * MvPolynomial.X j ^ n

private lemma isHomogeneous_sideMidPoly {n : ℕ} (α β : Fin n → K) (i j : Fin 3) :
    (sideMidPoly α β i j).IsHomogeneous n := by
  have hC : ∀ (c₀ : K) (m : Fin 3), (MvPolynomial.C c₀ * MvPolynomial.X m ^ n).IsHomogeneous n :=
    fun c₀ m ↦ by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 3) c₀).mul
        ((MvPolynomial.isHomogeneous_X K m).pow n)
  have hP : (∏ k : Fin n, (MvPolynomial.C (β k) * MvPolynomial.X i -
      MvPolynomial.C (α k) * MvPolynomial.X j)).IsHomogeneous n := by
    simpa using MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin n))
      (fun k ↦ MvPolynomial.C (β k) * MvPolynomial.X i - MvPolynomial.C (α k) * MvPolynomial.X j)
      (fun _ ↦ 1) (fun k _ ↦ (MvPolynomial.isHomogeneous_C_mul_X (β k) i).sub
        (MvPolynomial.isHomogeneous_C_mul_X (α k) j))
  exact (hP.sub (hC _ i)).sub (hC _ j)

private lemma aeval_sideMidPoly_zero {n : ℕ} (hn0 : n ≠ 0) (α β : Fin n → K)
    {i j : Fin 3} (v : Fin 3 → MvPolynomial (Fin 2) K) (hv : v i = 0 ∨ v j = 0) :
    MvPolynomial.aeval v (sideMidPoly α β i j) = 0 := by
  simp only [sideMidPoly, map_sub, map_mul, map_prod, map_pow, MvPolynomial.algHom_C,
    MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X]
  rcases hv with hi | hj
  · rw [hi, zero_pow hn0, mul_zero, sub_zero]
    simp only [mul_zero, zero_sub, Finset.prod_neg, Finset.prod_mul_distrib,
      Finset.card_univ, Fintype.card_fin, Finset.prod_const, ← map_prod, map_neg, map_one]; ring
  · rw [hj, zero_pow hn0, mul_zero, sub_zero]
    simp only [mul_zero, sub_zero, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← map_prod, sub_self]

private noncomputable def triangleCurvePoly {n : ℕ} (αa βa αb βb αc βc : Fin n → K) :
    MvPolynomial (Fin 3) K :=
  let Aa := ∏ i : Fin n, αa i; let Ba := ∏ i : Fin n, βa i
  let Ab := ∏ i : Fin n, αb i; let Bb := ∏ i : Fin n, βb i; let Bc := ∏ i : Fin n, βc i
  MvPolynomial.C (Ba * Bb * Bc) * MvPolynomial.X 0 ^ n +
  MvPolynomial.C ((-1 : K) ^ n * Aa * Bb * Bc) * MvPolynomial.X 1 ^ n +
  MvPolynomial.C (Aa * Ab * Bc) * MvPolynomial.X 2 ^ n +
  MvPolynomial.C (Bb * Bc) * sideMidPoly αa βa 0 1 +
  MvPolynomial.C ((-1 : K) ^ n * Aa * Bc) * sideMidPoly αb βb 1 2 +
  MvPolynomial.C (Aa * Ab) * sideMidPoly αc βc 2 0

private lemma isHomogeneous_triangleCurvePoly {n : ℕ} (αa βa αb βb αc βc : Fin n → K) :
    (triangleCurvePoly αa βa αb βb αc βc).IsHomogeneous n := by
  have hC : ∀ (c₀ : K) {P : MvPolynomial (Fin 3) K}, P.IsHomogeneous n →
      (MvPolynomial.C c₀ * P).IsHomogeneous n := fun c₀ P hP ↦ by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 3) c₀).mul hP
  have hX : ∀ (c₀ : K) (i : Fin 3), (MvPolynomial.C c₀ * MvPolynomial.X i ^ n).IsHomogeneous n :=
    fun c₀ i ↦ hC c₀ (by simpa using (MvPolynomial.isHomogeneous_X K i).pow n)
  exact (((((hX _ 0).add (hX _ 1)).add (hX _ 2)).add
    (hC _ (isHomogeneous_sideMidPoly αa βa 0 1))).add
    (hC _ (isHomogeneous_sideMidPoly αb βb 1 2))).add
    (hC _ (isHomogeneous_sideMidPoly αc βc 2 0))

private noncomputable def basisSideEval (i₀ i₁ : Fin 3) : Fin 3 → MvPolynomial (Fin 2) K :=
  fun k ↦ MvPolynomial.C ((Pi.single i₀ (1 : K) : Fin 3 → K) k) * MvPolynomial.X (0 : Fin 2) +
    MvPolynomial.C ((Pi.single i₁ (1 : K) : Fin 3 → K) k) * MvPolynomial.X (1 : Fin 2)

private lemma restrictToLine_linearSubst_basis {N : Matrix (Fin 3) (Fin 3) K}
    {x y : Fin 3 → K} {i₀ i₁ : Fin 3} (hx : N *ᵥ x = Pi.single i₀ 1) (hy : N *ᵥ y = Pi.single i₁ 1)
    (G : MvPolynomial (Fin 3) K) :
    restrictToLine x y (MvPolynomial.linearSubst N G) =
      MvPolynomial.aeval (basisSideEval (K := K) i₀ i₁) G := by
  rw [restrictToLine_def]
  let f : Fin 3 → MvPolynomial (Fin 2) K :=
    fun j ↦ MvPolynomial.C (x j) * MvPolynomial.X 0 + MvPolynomial.C (y j) * MvPolynomial.X 1
  change ((MvPolynomial.aeval f).comp (MvPolynomial.linearSubst N)) G = _
  refine congrFun (congrArg DFunLike.coe (MvPolynomial.algHom_ext fun k ↦ ?_)) G
  rw [AlgHom.comp_apply, MvPolynomial.linearSubst_X, MvPolynomial.aeval_X, map_sum]
  calc ∑ j : Fin 3, MvPolynomial.aeval f (MvPolynomial.C (N k j) * MvPolynomial.X j)
      = ∑ j : Fin 3, (MvPolynomial.C (N k j * x j) * MvPolynomial.X 0 +
          MvPolynomial.C (N k j * y j) * MvPolynomial.X 1) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X]
          simp only [f, mul_add, ← mul_assoc, ← map_mul]
    _ = MvPolynomial.C ((N *ᵥ x) k) * MvPolynomial.X 0 +
          MvPolynomial.C ((N *ᵥ y) k) * MvPolynomial.X 1 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← map_sum, ← map_sum]; rfl
    _ = basisSideEval (K := K) i₀ i₁ k := by rw [hx, hy, basisSideEval]

private lemma aeval_triangleCurvePoly {n : ℕ} (hn0 : n ≠ 0) (αa βa αb βb αc βc : Fin n → K)
    (hrel : (∏ i, βa i) * (∏ i, βb i) * (∏ i, βc i) =
      (-1 : K) ^ n * ((∏ i, αa i) * (∏ i, αb i) * (∏ i, αc i))) :
    let G := triangleCurvePoly αa βa αb βb αc βc
    (MvPolynomial.aeval (basisSideEval (K := K) 0 1) G =
      MvPolynomial.C ((∏ i, βb i) * (∏ i, βc i)) * ∏ i : Fin n,
        (MvPolynomial.C (βa i) * MvPolynomial.X (0 : Fin 2) -
          MvPolynomial.C (αa i) * MvPolynomial.X (1 : Fin 2))) ∧
    (MvPolynomial.aeval (basisSideEval (K := K) 1 2) G =
      MvPolynomial.C ((-1 : K) ^ n * (∏ i, αa i) * (∏ i, βc i)) * ∏ i : Fin n,
        (MvPolynomial.C (βb i) * MvPolynomial.X (0 : Fin 2) -
          MvPolynomial.C (αb i) * MvPolynomial.X (1 : Fin 2))) ∧
    (MvPolynomial.aeval (basisSideEval (K := K) 2 0) G =
      MvPolynomial.C ((∏ i, αa i) * (∏ i, αb i)) * ∏ i : Fin n,
        (MvPolynomial.C (βc i) * MvPolynomial.X (0 : Fin 2) -
          MvPolynomial.C (αc i) * MvPolynomial.X (1 : Fin 2))) := by
  intro G
  have hsq : (-1 : MvPolynomial (Fin 2) K) ^ n * (-1 : MvPolynomial (Fin 2) K) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  have hrel' : (∏ i, MvPolynomial.C (σ := Fin 2) (βa i)) *
      (∏ i, MvPolynomial.C (σ := Fin 2) (βb i)) *
      (∏ i, MvPolynomial.C (σ := Fin 2) (βc i)) = (-1 : MvPolynomial (Fin 2) K) ^ n *
      ((∏ i, MvPolynomial.C (σ := Fin 2) (αa i)) *
        (∏ i, MvPolynomial.C (σ := Fin 2) (αb i)) *
        (∏ i, MvPolynomial.C (σ := Fin 2) (αc i))) := by
    simpa only [map_mul, map_prod, map_pow, map_neg, map_one] using
      congrArg (MvPolynomial.C (σ := Fin 2)) hrel
  refine ⟨?_, ?_, ?_⟩
  · have e0 : basisSideEval (K := K) 0 1 0 = MvPolynomial.X 0 := by simp [basisSideEval]
    have e1 : basisSideEval (K := K) 0 1 1 = MvPolynomial.X 1 := by simp [basisSideEval]
    have e2 : basisSideEval (K := K) 0 1 2 = 0 := by simp [basisSideEval]
    simp only [G, triangleCurvePoly, map_add, map_mul, map_pow, MvPolynomial.algHom_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X,
      aeval_sideMidPoly_zero hn0 αb βb _ (Or.inr e2),
      aeval_sideMidPoly_zero hn0 αc βc _ (Or.inl e2), mul_zero, add_zero, e2, zero_pow hn0]
    simp only [sideMidPoly, map_sub, map_mul, map_prod, map_pow, map_neg, map_one,
      MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, e0, e1]; ring
  · have e0 : basisSideEval (K := K) 1 2 0 = 0 := by simp [basisSideEval]
    have e1 : basisSideEval (K := K) 1 2 1 = MvPolynomial.X 0 := by simp [basisSideEval]
    have e2 : basisSideEval (K := K) 1 2 2 = MvPolynomial.X 1 := by simp [basisSideEval]
    simp only [G, triangleCurvePoly, map_add, map_mul, map_pow, MvPolynomial.algHom_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X,
      aeval_sideMidPoly_zero hn0 αa βa _ (Or.inl e0),
      aeval_sideMidPoly_zero hn0 αc βc _ (Or.inr e0), mul_zero, add_zero, zero_add, e0,
      zero_pow hn0]
    simp only [sideMidPoly, map_sub, map_mul, map_prod, map_pow, map_neg, map_one,
      MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, e1, e2]
    linear_combination (∏ i, MvPolynomial.C (σ := Fin 2) (αa i)) *
      (∏ i, MvPolynomial.C (σ := Fin 2) (αb i)) *
      (∏ i, MvPolynomial.C (σ := Fin 2) (βc i)) * MvPolynomial.X (1 : Fin 2) ^ n * (-hsq)
  · have e0 : basisSideEval (K := K) 2 0 0 = MvPolynomial.X 1 := by simp [basisSideEval]
    have e1 : basisSideEval (K := K) 2 0 1 = 0 := by simp [basisSideEval]
    have e2 : basisSideEval (K := K) 2 0 2 = MvPolynomial.X 0 := by simp [basisSideEval]
    simp only [G, triangleCurvePoly, map_add, map_mul, map_pow, MvPolynomial.algHom_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X,
      aeval_sideMidPoly_zero hn0 αa βa _ (Or.inr e1),
      aeval_sideMidPoly_zero hn0 αb βb _ (Or.inl e1), mul_zero, add_zero, e1, zero_pow hn0]
    simp only [sideMidPoly, map_sub, map_mul, map_prod, map_pow, map_neg, map_one,
      MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, e0, e2]
    linear_combination MvPolynomial.X (1 : Fin 2) ^ n * hrel'

/-- General degree-`n` (`1 ≤ n`) triangle-curve existence criterion: `n` points per side on a
non-concurrent triangle `a, b, c` avoiding the vertices arise as multiplicity-counted
intersections of a degree-`n` curve avoiding the vertices iff their triangle characteristic
product equals `(-1)^n`. -/
theorem exists_curve_of_triangleCharacteristicProduct_eq_neg_one_pow
    {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K)))) {n : ℕ} (hn : 1 ≤ n)
    {p_a p_b p_c : Fin n → ℙ K (Fin 3 → K)} (hpa : ∀ i, p_a i ∈ dualLine a)
    (hpb : ∀ i, p_b i ∈ dualLine b) (hpc : ∀ i, p_c i ∈ dualLine c)
    (hpa_u : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hpa_v : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_v : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_w : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_w : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_u : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2) :
    (∃ F : MvPolynomial (Fin 3) K, F ≠ 0 ∧ F.IsHomogeneous n ∧
        meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2 ∉ curveZeroLocus F ∧
        meetPoint (pairwise_ne_of_not_isConcurrent hnc).1 ∉ curveZeroLocus F ∧
        meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1 ∉ curveZeroLocus F ∧
        IsLineIntersections a F p_a ∧ IsLineIntersections b F p_b ∧
        IsLineIntersections c F p_c) ↔
      triangleCharacteristicProduct hnc p_a p_b p_c = (-1 : K) ^ n := by
  refine ⟨fun ⟨F, _, hF, hu, hv, hw, hia, hib, hic⟩ ↦
    characteristicNumber_eq_neg_one_pow hnc hF hu hv hw hia hib hic, fun hprod ↦ ?_⟩
  let hne := pairwise_ne_of_not_isConcurrent hnc
  let u := meetPoint hne.2.2; let v := meetPoint hne.1; let w := meetPoint hne.2.1
  obtain ⟨huv, hvw, hwu, ha, hb, hc⟩ := joinLine_reps_eq_sides' hnc
  obtain ⟨αa, βa, hne_a, hαa, _, hpa_eq⟩ := exists_side_coords_off_vertices _ _ huv
    (fun i ↦ ha ▸ hpa i) (fun i ↦ by simpa [Projectivization.mk_rep] using hpa_u i)
    (fun i ↦ by simpa [Projectivization.mk_rep] using hpa_v i)
  obtain ⟨αb, βb, hne_b, hαb, hβb, hpb_eq⟩ := exists_side_coords_off_vertices _ _ hvw
    (fun i ↦ hb ▸ hpb i) (fun i ↦ by simpa [Projectivization.mk_rep] using hpb_v i)
    (fun i ↦ by simpa [Projectivization.mk_rep] using hpb_w i)
  obtain ⟨αc, βc, hne_c, hαc, hβc, hpc_eq⟩ := exists_side_coords_off_vertices _ _ hwu
    (fun i ↦ hc ▸ hpc i) (fun i ↦ by simpa [Projectivization.mk_rep] using hpc_w i)
    (fun i ↦ by simpa [Projectivization.mk_rep] using hpc_u i)
  have hp0 : ∀ {f : Fin n → K}, (∀ i, f i ≠ 0) → (∏ i, f i) ≠ 0 :=
    fun hf ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦ hf i
  have hrel : (∏ i, βa i) * (∏ i, βb i) * (∏ i, βc i) =
      (-1 : K) ^ n * ((∏ i, αa i) * (∏ i, αb i) * (∏ i, αc i)) := by
    rw [triangleCharacteristicProduct_def] at hprod; dsimp only at hprod
    rw [show p_a = fun i ↦ Projectivization.mk K (αa i • u.rep + βa i • v.rep) (hne_a i) from
        funext hpa_eq,
      show p_b = fun i ↦ Projectivization.mk K (αb i • v.rep + βb i • w.rep) (hne_b i) from
        funext hpb_eq,
      show p_c = fun i ↦ Projectivization.mk K (αc i • w.rep + βc i • u.rep) (hne_c i) from
        funext hpc_eq,
      characteristicRatio_mk u.rep_ne_zero v.rep_ne_zero huv αa βa hαa hne_a,
      characteristicRatio_mk v.rep_ne_zero w.rep_ne_zero hvw αb βb hαb hne_b,
      characteristicRatio_mk w.rep_ne_zero u.rep_ne_zero hwu αc βc hαc hne_c] at hprod
    have hmul := congrArg (· * ((∏ i, αa i) * (∏ i, αb i) * (∏ i, αc i))) hprod
    rwa [show ((∏ i, βa i) / ∏ i, αa i) * ((∏ i, βb i) / ∏ i, αb i) *
        ((∏ i, βc i) / ∏ i, αc i) * ((∏ i, αa i) * (∏ i, αb i) * (∏ i, αc i)) =
        (∏ i, βa i) * (∏ i, βb i) * (∏ i, βc i) by field_simp [hp0 hαa, hp0 hαb, hp0 hαc]] at hmul
  obtain ⟨hπa, hπb, hπc⟩ := aeval_triangleCurvePoly (by omega : n ≠ 0) αa βa αb βb αc βc hrel
  let M : Matrix (Fin 3) (Fin 3) K := (Matrix.of ![u.rep, v.rep, w.rep])ᵀ
  have hNM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (by
    rw [isUnit_iff_ne_zero, Matrix.det_transpose]
    exact fun hd ↦ (triangle_joinLines_and_not_isCollinear hnc).2.2.2.1
      (isCollinear_triple_iff_det_eq_zero.mpr hd))
  have hNcol : ∀ j : Fin 3, M⁻¹ *ᵥ ![u.rep, v.rep, w.rep] j = Pi.single j 1 := fun j ↦ by
    ext k; simpa [M, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply,
      Pi.single_apply] using congrFun (congrFun hNM k) j
  let F := MvPolynomial.linearSubst M⁻¹ (triangleCurvePoly αa βa αb βb αc βc)
  have hF_hom : F.IsHomogeneous n :=
    (isHomogeneous_triangleCurvePoly αa βa αb βb αc βc).linearSubst M⁻¹
  have hia : IsLineIntersections a F p_a := isLineIntersections_iff_exists_basis.mpr
    ⟨hpa, u.rep, v.rep, _, _, huv, ha, _, αa, βa, hne_a, mul_ne_zero (hp0 hβb) (hp0 hβc), hpa_eq,
      (restrictToLine_linearSubst_basis (hNcol 0) (hNcol 1) _).trans hπa⟩
  have hib : IsLineIntersections b F p_b := isLineIntersections_iff_exists_basis.mpr
    ⟨hpb, v.rep, w.rep, _, _, hvw, hb, _, αb, βb, hne_b,
      mul_ne_zero (mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) (hp0 hαa)) (hp0 hβc),
      hpb_eq, (restrictToLine_linearSubst_basis (hNcol 1) (hNcol 2) _).trans hπb⟩
  have hic : IsLineIntersections c F p_c := isLineIntersections_iff_exists_basis.mpr
    ⟨hpc, w.rep, u.rep, _, _, hwu, hc, _, αc, βc, hne_c, mul_ne_zero (hp0 hαa) (hp0 hαb), hpc_eq,
      (restrictToLine_linearSubst_basis (hNcol 2) (hNcol 0) _).trans hπc⟩
  have huv_not := notMem_curveZeroLocus_of_isLineIntersections hF_hom _ _ huv ha hia
    (fun i ↦ by simpa [Projectivization.mk_rep] using hpa_u i)
    (fun i ↦ by simpa [Projectivization.mk_rep] using hpa_v i)
  have hvw_not := notMem_curveZeroLocus_of_isLineIntersections hF_hom _ _ hvw hb hib
    (fun i ↦ by simpa [Projectivization.mk_rep] using hpb_v i)
    (fun i ↦ by simpa [Projectivization.mk_rep] using hpb_w i)
  have hu_not : u ∉ curveZeroLocus F := by simpa [Projectivization.mk_rep] using huv_not.1
  exact ⟨F, fun h ↦ hu_not (by simp [h, mem_curveZeroLocus_iff]), hF_hom, hu_not,
    by simpa [Projectivization.mk_rep] using huv_not.2,
    by simpa [Projectivization.mk_rep] using hvw_not.2, hia, hib, hic⟩

/-- General degree-`n` (`1 ≤ n`) existence criterion for pairwise distinct points per side on a
non-concurrent triangle avoiding the vertices. -/
theorem exists_curve_of_pairwise_ne_iff {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K)))) {n : ℕ} (hn : 1 ≤ n)
    {p_a p_b p_c : Fin n → ℙ K (Fin 3 → K)} (hpa : ∀ i, p_a i ∈ dualLine a)
    (hpb : ∀ i, p_b i ∈ dualLine b) (hpc : ∀ i, p_c i ∈ dualLine c)
    (hpa_pair : Pairwise (fun i j ↦ p_a i ≠ p_a j))
    (hpb_pair : Pairwise (fun i j ↦ p_b i ≠ p_b j))
    (hpc_pair : Pairwise (fun i j ↦ p_c i ≠ p_c j))
    (hpa_u : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hpa_v : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_v : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_w : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_w : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_u : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2) :
    (∃ F : MvPolynomial (Fin 3) K, F ≠ 0 ∧ F.IsHomogeneous n ∧
        ¬ IsLineComponent a F ∧ ¬ IsLineComponent b F ∧ ¬ IsLineComponent c F ∧
        (∀ i, p_a i ∈ curveZeroLocus F) ∧ (∀ i, p_b i ∈ curveZeroLocus F) ∧
        (∀ i, p_c i ∈ curveZeroLocus F)) ↔
      triangleCharacteristicProduct hnc p_a p_b p_c = (-1 : K) ^ n := by
  rw [← exists_curve_of_triangleCharacteristicProduct_eq_neg_one_pow hnc hn
    hpa hpb hpc hpa_u hpa_v hpb_v hpb_w hpc_w hpc_u]
  refine ⟨fun ⟨F, hF0, hF, hna, hnb, hnc', ha_c, hb_c, hc_c⟩ ↦ ?_,
    fun ⟨F, hF0, hF, _, _, _, hia, hib, hic⟩ ↦
      ⟨F, hF0, hF, hia.not_isLineComponent, hib.not_isLineComponent, hic.not_isLineComponent,
        fun i ↦ hia.mem_curveZeroLocus hF i, fun i ↦ hib.mem_curveZeroLocus hF i,
        fun i ↦ hic.mem_curveZeroLocus hF i⟩⟩
  have hia := isLineIntersections_of_pairwise_ne hF hna hpa ha_c hpa_pair
  have hib := isLineIntersections_of_pairwise_ne hF hnb hpb hb_c hpb_pair
  have hic := isLineIntersections_of_pairwise_ne hF hnc' hpc hc_c hpc_pair
  obtain ⟨huv, hvw, _, ha, hb, _⟩ := joinLine_reps_eq_sides' hnc
  have huv_not := notMem_curveZeroLocus_of_isLineIntersections hF _ _ huv ha hia
    (fun i ↦ by simpa [Projectivization.mk_rep] using hpa_u i)
    (fun i ↦ by simpa [Projectivization.mk_rep] using hpa_v i)
  have hvw_not := notMem_curveZeroLocus_of_isLineIntersections hF _ _ hvw hb hib
    (fun i ↦ by simpa [Projectivization.mk_rep] using hpb_v i)
    (fun i ↦ by simpa [Projectivization.mk_rep] using hpb_w i)
  exact ⟨F, hF0, hF, by simpa [Projectivization.mk_rep] using huv_not.1,
    by simpa [Projectivization.mk_rep] using huv_not.2,
    by simpa [Projectivization.mk_rep] using hvw_not.2, hia, hib, hic⟩

/-- General-position predicate: a finite family of projective points is injective and has no
three collinear points. -/
@[expose] def NoThreeCollinear {m : ℕ} (p : Fin m → ℙ K (Fin 3 → K)) : Prop :=
  Function.Injective p ∧ ∀ ⦃i j k : Fin m⦄, i ≠ j → j ≠ k → i ≠ k →
    ¬ Projectivization.IsCollinear ({p i, p j, p k} : Set (ℙ K (Fin 3 → K)))

/-- Unfolding equation for `NoThreeCollinear`. -/
theorem noThreeCollinear_def {m : ℕ} (p : Fin m → ℙ K (Fin 3 → K)) :
    NoThreeCollinear p = (Function.Injective p ∧ ∀ ⦃i j k : Fin m⦄, i ≠ j → j ≠ k → i ≠ k →
      ¬ Projectivization.IsCollinear ({p i, p j, p k} : Set (ℙ K (Fin 3 → K)))) := rfl

/-- Equivalence unfolding `NoThreeCollinear`. -/
@[grind =]
theorem noThreeCollinear_iff {m : ℕ} {p : Fin m → ℙ K (Fin 3 → K)} :
    NoThreeCollinear p ↔ Function.Injective p ∧ ∀ ⦃i j k : Fin m⦄, i ≠ j → j ≠ k → i ≠ k →
      ¬ Projectivization.IsCollinear ({p i, p j, p k} : Set (ℙ K (Fin 3 → K))) := Iff.rfl

/-- Six points lying two per side on a non-concurrent triangle `a, b, c` (distinct on each side
and distinct from the vertices) lie on a conic having none of `a, b, c` as a component iff their
triangle characteristic product equals `1`. -/
theorem exists_conic_through_six_on_triangle_iff {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K)))) {p : Fin 6 → ℙ K (Fin 3 → K)}
    (hp0 : p 0 ∈ dualLine a) (hp1 : p 1 ∈ dualLine a) (hp2 : p 2 ∈ dualLine b)
    (hp3 : p 3 ∈ dualLine b) (hp4 : p 4 ∈ dualLine c) (hp5 : p 5 ∈ dualLine c)
    (hp01 : p 0 ≠ p 1) (hp23 : p 2 ≠ p 3) (hp45 : p 4 ≠ p 5)
    (hp0u : p 0 ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hp0v : p 0 ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hp1u : p 1 ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hp1v : p 1 ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hp2v : p 2 ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hp2w : p 2 ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hp3v : p 3 ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hp3w : p 3 ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hp4w : p 4 ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hp4u : p 4 ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hp5w : p 5 ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hp5u : p 5 ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2) :
    (∃ F : MvPolynomial (Fin 3) K, F ≠ 0 ∧ F.IsHomogeneous 2 ∧
        ¬ IsLineComponent a F ∧ ¬ IsLineComponent b F ∧ ¬ IsLineComponent c F ∧
        ∀ i : Fin 6, p i ∈ curveZeroLocus F) ↔
      triangleCharacteristicProduct hnc ![p 0, p 1] ![p 2, p 3] ![p 4, p 5] = 1 := by
  have hmain := exists_curve_of_pairwise_ne_iff hnc (by decide : 1 ≤ 2)
    (p_a := ![p 0, p 1]) (p_b := ![p 2, p 3]) (p_c := ![p 4, p 5])
    (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
    (fun i ↦ by fin_cases i <;> assumption) (pairwise_fin_two hp01) (pairwise_fin_two hp23)
    (pairwise_fin_two hp45) (fun i ↦ by fin_cases i <;> assumption)
    (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
    (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
    (fun i ↦ by fin_cases i <;> assumption)
  rw [show (-1 : K) ^ 2 = 1 by norm_num] at hmain; rw [← hmain]
  exact ⟨fun ⟨F, hF0, hF, hna, hnb, hnc', hall⟩ ↦
      ⟨F, hF0, hF, hna, hnb, hnc', fun i ↦ by fin_cases i <;> exact hall _,
        fun i ↦ by fin_cases i <;> exact hall _, fun i ↦ by fin_cases i <;> exact hall _⟩,
    fun ⟨F, hF0, hF, hna, hnb, hnc', ha, hb, hc⟩ ↦ ⟨F, hF0, hF, hna, hnb, hnc',
      fun | 0 => ha 0 | 1 => ha 1 | 2 => hb 0 | 3 => hb 1 | 4 => hc 0 | 5 => hc 1⟩⟩

private lemma notMem_joinLine_of_noThreeCollinear {m : ℕ} {p : Fin m → ℙ K (Fin 3 → K)}
    (hp : NoThreeCollinear p) {i j : Fin m} (k : Fin m)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : p k ∉ dualLine (joinLine (hp.1.ne hij)) := by
  rw [mem_dualLine_joinLine_iff_isCollinear]; exact hp.2 hij hjk hik

/-- Six points in general position (`NoThreeCollinear`) whose pairing lines `(p₀, p₁), (p₂, p₃),
(p₄, p₅)` are non-concurrent avoid all three vertices of the resulting triangle. -/
theorem six_noThreeCollinear_off_vertices {p : Fin 6 → ℙ K (Fin 3 → K)}
    (hp : NoThreeCollinear p)
    (hnc : ¬ IsConcurrent
      ({joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1)),
        joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3)),
        joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5))} : Set (ℙ K (Fin 3 → K)))) :
    let hne := pairwise_ne_of_not_isConcurrent hnc
    (p 0 ≠ meetPoint hne.2.2 ∧ p 0 ≠ meetPoint hne.1) ∧
    (p 1 ≠ meetPoint hne.2.2 ∧ p 1 ≠ meetPoint hne.1) ∧
    (p 2 ≠ meetPoint hne.1 ∧ p 2 ≠ meetPoint hne.2.1) ∧
    (p 3 ≠ meetPoint hne.1 ∧ p 3 ≠ meetPoint hne.2.1) ∧
    (p 4 ≠ meetPoint hne.2.1 ∧ p 4 ≠ meetPoint hne.2.2) ∧
    (p 5 ≠ meetPoint hne.2.1 ∧ p 5 ≠ meetPoint hne.2.2) := by
  intro hne
  have h : ∀ {l₁ l₂} (hl : l₁ ≠ l₂) (i j k : Fin 6) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
      meetPoint hl ∈ dualLine (joinLine (hp.1.ne hij)) → p k ≠ meetPoint hl :=
    fun _ _ _ k hij hjk hik hm hE ↦ notMem_joinLine_of_noThreeCollinear hp k hij hjk hik (hE ▸ hm)
  exact ⟨⟨h hne.2.2 4 5 0 (by decide) (by decide) (by decide) (meetPoint_mem_left _),
          h hne.1 2 3 0 (by decide) (by decide) (by decide) (meetPoint_mem_right _)⟩,
         ⟨h hne.2.2 4 5 1 (by decide) (by decide) (by decide) (meetPoint_mem_left _),
          h hne.1 2 3 1 (by decide) (by decide) (by decide) (meetPoint_mem_right _)⟩,
         ⟨h hne.1 0 1 2 (by decide) (by decide) (by decide) (meetPoint_mem_left _),
          h hne.2.1 4 5 2 (by decide) (by decide) (by decide) (meetPoint_mem_right _)⟩,
         ⟨h hne.1 0 1 3 (by decide) (by decide) (by decide) (meetPoint_mem_left _),
          h hne.2.1 4 5 3 (by decide) (by decide) (by decide) (meetPoint_mem_right _)⟩,
         ⟨h hne.2.1 2 3 4 (by decide) (by decide) (by decide) (meetPoint_mem_left _),
          h hne.2.2 0 1 4 (by decide) (by decide) (by decide) (meetPoint_mem_right _)⟩,
         ⟨h hne.2.1 2 3 5 (by decide) (by decide) (by decide) (meetPoint_mem_left _),
          h hne.2.2 0 1 5 (by decide) (by decide) (by decide) (meetPoint_mem_right _)⟩⟩

/-- A nonzero conic passing through six points with no three collinear cannot contain any of the
pairing lines `(p₀, p₁), (p₂, p₃), (p₄, p₅)` as a line component. -/
theorem conic_no_lineComponent_of_noThreeCollinear {p : Fin 6 → ℙ K (Fin 3 → K)}
    (hp : NoThreeCollinear p) {F : MvPolynomial (Fin 3) K} (hF0 : F ≠ 0) (hF : F.IsHomogeneous 2)
    (hall : ∀ i : Fin 6, p i ∈ curveZeroLocus F) :
    ¬ IsLineComponent (joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1))) F ∧
    ¬ IsLineComponent (joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3))) F ∧
    ¬ IsLineComponent (joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5))) F := by
  have aux : ∀ (i₀ i₁ j₀ j₁ j₂ : Fin 6) (hi : i₀ ≠ i₁), j₀ ≠ j₁ → j₁ ≠ j₂ → j₀ ≠ j₂ → i₀ ≠ j₀ →
      i₁ ≠ j₀ → i₀ ≠ j₁ → i₁ ≠ j₁ → i₀ ≠ j₂ → i₁ ≠ j₂ →
      ¬ IsLineComponent (joinLine (hp.1.ne hi)) F := by
    intro i₀ i₁ j₀ j₁ j₂ hi hj01 hj12 hj02 hi0j0 hi1j0 hi0j1 hi1j1 hi0j2 hi1j2 ⟨L, hFL⟩
    have hL_hom := isHomogeneous_of_mul_homog (m := 1) (n := 1) (hFL ▸ hF)
      (isHomogeneous_linePoly _) (linePoly_ne_zero _)
    let w : Fin 3 → K := fun j ↦ L.coeff (Finsupp.single j 1)
    have hL_eq : L = ∑ j : Fin 3, MvPolynomial.C (w j) * MvPolynomial.X j := by
      simpa [w, MvPolynomial.smul_eq_C_mul, MvPolynomial.homogeneousComponent_eq_self hL_hom] using
        MvPolynomial.homogeneousComponent_one_eq_sum L
    have hw0 : w ≠ 0 := fun h ↦ hF0 (by simp [hFL, hL_eq, h])
    let l' := Projectivization.mk K w hw0
    have hzero_L : curveZeroLocus L = (dualLine l' : Set (ℙ K (Fin 3 → K))) := by
      ext q; rw [mem_curveZeroLocus_iff_eval_rep hL_hom, hL_eq, SetLike.mem_coe,
        mem_dualLine_mk_iff hw0]; simp [dotProduct]
    have hmem_L : ∀ j : Fin 6, i₀ ≠ j → i₁ ≠ j → p j ∈ dualLine l' := fun j hij0 hij1 ↦ by
      have hm := hall j
      rw [hFL, curveZeroLocus_mul (isHomogeneous_linePoly _) hL_hom, curveZeroLocus_linePoly,
        hzero_L, Set.mem_union] at hm
      exact hm.resolve_left (notMem_joinLine_of_noThreeCollinear hp j hi hij1 hij0)
    refine hp.2 hj01 hj12 hj02 ⟨dualLine l', inferInstance, (finrank_submodule_dualLine l').le,
      fun q hq ↦ ?_⟩
    rcases hq with rfl | rfl | rfl
    · exact hmem_L j₀ hi0j0 hi1j0
    · exact hmem_L j₁ hi0j1 hi1j1
    · exact hmem_L j₂ hi0j2 hi1j2
  exact ⟨aux 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide),
    aux 2 3 0 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide),
    aux 4 5 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)⟩

/-- Six points in general position (`NoThreeCollinear`) whose pairing lines `a = (p₀, p₁)`,
`b = (p₂, p₃)`, `c = (p₄, p₅)` are non-concurrent lie on a conic iff their triangle characteristic
product equals `1`. -/
theorem exists_conic_through_six_iff_triangleCharacteristicProduct_eq_one
    {p : Fin 6 → ℙ K (Fin 3 → K)} (hp : NoThreeCollinear p)
    (hnc : ¬ IsConcurrent
      ({joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1)),
        joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3)),
        joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5))} : Set (ℙ K (Fin 3 → K)))) :
    (∃ F : MvPolynomial (Fin 3) K, F ≠ 0 ∧ F.IsHomogeneous 2 ∧
        ∀ i : Fin 6, p i ∈ curveZeroLocus F) ↔
      triangleCharacteristicProduct hnc ![p 0, p 1] ![p 2, p 3] ![p 4, p 5] = 1 := by
  obtain ⟨⟨h0u, h0v⟩, ⟨h1u, h1v⟩, ⟨h2v, h2w⟩, ⟨h3v, h3w⟩, ⟨h4w, h4u⟩, ⟨h5w, h5u⟩⟩ :=
    six_noThreeCollinear_off_vertices hp hnc
  rw [← exists_conic_through_six_on_triangle_iff hnc
    (left_mem_dualLine_joinLine _) (right_mem_dualLine_joinLine _)
    (left_mem_dualLine_joinLine _) (right_mem_dualLine_joinLine _)
    (left_mem_dualLine_joinLine _) (right_mem_dualLine_joinLine _)
    (hp.1.ne (by decide)) (hp.1.ne (by decide)) (hp.1.ne (by decide))
    h0u h0v h1u h1v h2v h2w h3v h3w h4w h4u h5w h5u]
  refine ⟨fun ⟨F, hF0, hF, hall⟩ ↦ ?_, fun ⟨F, hF0, hF, _, _, _, hall⟩ ↦ ⟨F, hF0, hF, hall⟩⟩
  obtain ⟨hna, hnb, hnc'⟩ := conic_no_lineComponent_of_noThreeCollinear hp hF0 hF hall
  exact ⟨F, hF0, hF, hna, hnb, hnc', hall⟩

/-- Arbitrary-representative form of the six-point conic criterion in general position. -/
theorem exists_conic_through_six_iff_characteristicRatio_mul_eq_one
    {p : Fin 6 → ℙ K (Fin 3 → K)} (hp : NoThreeCollinear p)
    (hnc : ¬ IsConcurrent
      ({joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1)),
        joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3)),
        joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5))} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule) :
    (∃ F : MvPolynomial (Fin 3) K, F ≠ 0 ∧ F.IsHomogeneous 2 ∧
        ∀ i : Fin 6, p i ∈ curveZeroLocus F) ↔
      characteristicRatio u₀ v₀ ![p 0, p 1] * characteristicRatio v₀ w₀ ![p 2, p 3] *
        characteristicRatio w₀ u₀ ![p 4, p 5] = 1 := by
  have hmem2 : ∀ {x y : ℙ K (Fin 3 → K)} (hxy : x ≠ y) (i : Fin 2),
      ![x, y] i ∈ dualLine (joinLine hxy) := fun hxy i ↦
    match i with | 0 => left_mem_dualLine_joinLine hxy | 1 => right_mem_dualLine_joinLine hxy
  obtain ⟨⟨h0u, h0v⟩, ⟨h1u, h1v⟩, ⟨h2v, h2w⟩, ⟨h3v, h3w⟩, ⟨h4w, h4u⟩, ⟨h5w, h5u⟩⟩ :=
    six_noThreeCollinear_off_vertices hp hnc
  rw [triangleCharacteristicProduct_eq_of_reps hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem
    (hmem2 _) (hmem2 _) (hmem2 _)
    (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
    (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
    (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)]
  exact exists_conic_through_six_iff_triangleCharacteristicProduct_eq_one hp hnc

private lemma cubic_factor_triangle_of_isLineComponent {a₁ a₂ a₃ : ℙ K (Fin 3 → K)}
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃) {F : MvPolynomial (Fin 3) K}
    (hF : F.IsHomogeneous 3) (hcomp : IsLineComponent a₁ F) {p₂ p₃ : Fin 3 → ℙ K (Fin 3 → K)}
    (hp₂ : ∀ i, p₂ i ∈ dualLine a₂) (hp₃ : ∀ i, p₃ i ∈ dualLine a₃)
    (hp₂_pair : Pairwise (fun i j ↦ p₂ i ≠ p₂ j)) (hp₃_pair : Pairwise (fun i j ↦ p₃ i ≠ p₃ j))
    (hp₂_off : ∀ i, p₂ i ≠ meetPoint ha₁₂) (hp₃_off1 : ∀ i, p₃ i ≠ meetPoint ha₁₃)
    (hp₃_off2 : ∀ i, p₃ i ≠ meetPoint ha₂₃) (hp₂_c : ∀ i, p₂ i ∈ curveZeroLocus F)
    (hp₃_c : ∀ i, p₃ i ∈ curveZeroLocus F) :
    ∃ c₀ : K, F = MvPolynomial.C c₀ * (linePoly a₁ * linePoly a₂ * linePoly a₃) := by
  obtain ⟨Q, hFQ⟩ := hcomp
  have hQ_hom := isHomogeneous_of_mul_homog (m := 1) (n := 2) (hFQ ▸ hF)
    (isHomogeneous_linePoly a₁) (linePoly_ne_zero a₁)
  have hp₂_Q : ∀ i, p₂ i ∈ curveZeroLocus Q := fun i ↦ by
    have hm := hp₂_c i
    rw [hFQ, curveZeroLocus_mul (isHomogeneous_linePoly a₁) hQ_hom, curveZeroLocus_linePoly,
      Set.mem_union] at hm
    exact hm.resolve_left fun h1 ↦ hp₂_off i (eq_meetPoint_of_mem ha₁₂ h1 (hp₂ i))
  obtain ⟨L, hQL⟩ := isLineComponent_of_vanishes_on_more_than_deg (d := 2) hQ_hom hp₂ hp₂_Q hp₂_pair
  have hL_hom := isHomogeneous_of_mul_homog (m := 1) (n := 1) (hQL ▸ hQ_hom)
    (isHomogeneous_linePoly a₂) (linePoly_ne_zero a₂)
  have hp₃_L : ∀ i, p₃ i ∈ curveZeroLocus L := fun i ↦ by
    have hm := hp₃_c i
    rw [hFQ, hQL, curveZeroLocus_mul (isHomogeneous_linePoly a₁)
        ((isHomogeneous_linePoly a₂).mul hL_hom),
      curveZeroLocus_mul (isHomogeneous_linePoly a₂) hL_hom,
      curveZeroLocus_linePoly, curveZeroLocus_linePoly, Set.mem_union, Set.mem_union] at hm
    exact (hm.resolve_left fun h1 ↦ hp₃_off1 i (eq_meetPoint_of_mem ha₁₃ h1 (hp₃ i))).resolve_left
      fun h2 ↦ hp₃_off2 i (eq_meetPoint_of_mem ha₂₃ h2 (hp₃ i))
  obtain ⟨R, hLR⟩ := isLineComponent_of_vanishes_on_more_than_deg (d := 1) hL_hom
    (p := ![p₃ 0, p₃ 1]) (fun i ↦ by fin_cases i <;> exact hp₃ _)
    (fun i ↦ by fin_cases i <;> exact hp₃_L _)
    (pairwise_fin_two (hp₃_pair (by decide : (0 : Fin 3) ≠ 1)))
  have hR_hom := isHomogeneous_of_mul_homog (m := 1) (n := 0) (hLR ▸ hL_hom)
    (isHomogeneous_linePoly a₃) (linePoly_ne_zero a₃)
  have hR_eq : R = MvPolynomial.C (R.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hR_hom.totalDegree_le)
  let c₀ : K := R.coeff 0; exact ⟨c₀, by rw [hFQ, hQL, hLR, hR_eq]; ring⟩

/-- Nine points taken three pairwise distinct per side on a non-concurrent triangle `a, b, c`
avoiding the vertices lie on a cubic not proportional to `linePoly a * linePoly b * linePoly c`
iff their triangle characteristic product equals `-1`. -/
theorem exists_cubic_differs_from_triangle_iff {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {p_a p_b p_c : Fin 3 → ℙ K (Fin 3 → K)} (hpa : ∀ i, p_a i ∈ dualLine a)
    (hpb : ∀ i, p_b i ∈ dualLine b) (hpc : ∀ i, p_c i ∈ dualLine c)
    (hpa_pair : Pairwise (fun i j ↦ p_a i ≠ p_a j))
    (hpb_pair : Pairwise (fun i j ↦ p_b i ≠ p_b j))
    (hpc_pair : Pairwise (fun i j ↦ p_c i ≠ p_c j))
    (hpa_u : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hpa_v : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_v : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_w : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_w : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_u : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2) :
    (∃ F : MvPolynomial (Fin 3) K, F ≠ 0 ∧ F.IsHomogeneous 3 ∧
        (¬ ∃ c₀ : K, F = MvPolynomial.C c₀ * (linePoly a * linePoly b * linePoly c)) ∧
        (∀ i, p_a i ∈ curveZeroLocus F) ∧ (∀ i, p_b i ∈ curveZeroLocus F) ∧
        (∀ i, p_c i ∈ curveZeroLocus F)) ↔
      triangleCharacteristicProduct hnc p_a p_b p_c = -1 := by
  have hmain := exists_curve_of_pairwise_ne_iff hnc (by decide : 1 ≤ 3)
    hpa hpb hpc hpa_pair hpb_pair hpc_pair hpa_u hpa_v hpb_v hpb_w hpc_w hpc_u
  rw [show (-1 : K) ^ 3 = -1 by ring] at hmain; rw [← hmain]
  let hne := pairwise_ne_of_not_isConcurrent hnc
  refine ⟨fun ⟨F, hF0, hF, hndiff, ha_c, hb_c, hc_c⟩ ↦ ⟨F, hF0, hF,
      fun hc ↦ by
        obtain ⟨c₀, h⟩ := cubic_factor_triangle_of_isLineComponent hne.1 hne.2.2.symm hne.2.1
          hF hc hpb hpc hpb_pair hpc_pair hpb_v
          (fun i ↦ by rw [meetPoint_comm]; exact hpc_u i) hpc_w hb_c hc_c
        exact hndiff ⟨c₀, h⟩,
      fun hc ↦ by
        obtain ⟨c₀, h⟩ := cubic_factor_triangle_of_isLineComponent hne.2.1 hne.1.symm hne.2.2
          hF hc hpc hpa hpc_pair hpa_pair hpc_w
          (fun i ↦ by rw [meetPoint_comm]; exact hpa_v i) hpa_u hc_c ha_c
        exact hndiff ⟨c₀, by rw [h]; ring⟩,
      fun hc ↦ by
        obtain ⟨c₀, h⟩ := cubic_factor_triangle_of_isLineComponent hne.2.2 hne.2.1.symm hne.1
          hF hc hpa hpb hpa_pair hpb_pair hpa_u
          (fun i ↦ by rw [meetPoint_comm]; exact hpb_w i) hpb_v ha_c hb_c
        exact hndiff ⟨c₀, by rw [h]; ring⟩,
      ha_c, hb_c, hc_c⟩,
    fun ⟨F, hF0, hF, hna, _, _, ha_c, hb_c, hc_c⟩ ↦ ⟨F, hF0, hF,
      fun ⟨c₀, h⟩ ↦ hna ⟨MvPolynomial.C c₀ * (linePoly b * linePoly c), by rw [h]; ring⟩,
      ha_c, hb_c, hc_c⟩⟩

/-- Arbitrary-representative form of the nine-point cubic criterion on a non-concurrent triangle.
-/
theorem exists_cubic_differs_from_triangle_iff_characteristicRatio_mul
    {a b c : ℙ K (Fin 3 → K)} (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule)
    {p_a p_b p_c : Fin 3 → ℙ K (Fin 3 → K)} (hpa : ∀ i, p_a i ∈ dualLine a)
    (hpb : ∀ i, p_b i ∈ dualLine b) (hpc : ∀ i, p_c i ∈ dualLine c)
    (hpa_pair : Pairwise (fun i j ↦ p_a i ≠ p_a j))
    (hpb_pair : Pairwise (fun i j ↦ p_b i ≠ p_b j))
    (hpc_pair : Pairwise (fun i j ↦ p_c i ≠ p_c j))
    (hpa_u : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hpa_v : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_v : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_w : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_w : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_u : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2) :
    (∃ F : MvPolynomial (Fin 3) K, F ≠ 0 ∧ F.IsHomogeneous 3 ∧
        (¬ ∃ c₀ : K, F = MvPolynomial.C c₀ * (linePoly a * linePoly b * linePoly c)) ∧
        (∀ i, p_a i ∈ curveZeroLocus F) ∧ (∀ i, p_b i ∈ curveZeroLocus F) ∧
        (∀ i, p_c i ∈ curveZeroLocus F)) ↔
      characteristicRatio u₀ v₀ p_a * characteristicRatio v₀ w₀ p_b *
        characteristicRatio w₀ u₀ p_c = -1 := by
  rw [triangleCharacteristicProduct_eq_of_reps hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem
    hpa hpb hpc hpa_u hpa_v hpb_v hpb_w hpc_w hpc_u]
  exact exists_cubic_differs_from_triangle_iff hnc hpa hpb hpc hpa_pair hpb_pair hpc_pair
    hpa_u hpa_v hpb_v hpb_w hpc_w hpc_u

end TriangleCurveExistence

end Papers.arxiv_1201_1344
