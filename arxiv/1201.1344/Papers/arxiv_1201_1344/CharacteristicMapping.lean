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

public import Papers.arxiv_1201_1344.ConicAndCurveInvariants

/-!
# Characteristic Mapping Involution and Collinearity / Conic Invariance

This module formalizes under standard Lean axioms the characteristic mapping involution
`χ_{(u, v)}` on a projective line, its affine midpoint-symmetry interpretation, and its
collinearity and conic-incidence invariance corollaries from Section 3 of Zhongxuan Luo,
*"An Invariant of Algebraic Curves from the Pascal Theorem"*, `arXiv:1201.1344v1`.

## Main declarations

- `Papers.arxiv_1201_1344.characteristicMap`, `characteristicMap_def`, `characteristicMap_mk`,
  `characteristicMap_left`, `characteristicMap_right`, `characteristicMap_mem_dualLine`,
  `characteristicMap_characteristicMap`, `characteristicMap_ne_left`, `characteristicMap_ne_right`,
  `characteristicMap_swap`, `coordRatio_characteristicMap`,
  `characteristicRatio_characteristicMap`, `characteristicRatio_characteristicMap_pair`,
  `characteristicMap_affineToProj`, `coordRatio_characteristicMap_smul`,
  `isCollinear_iff_isCollinear_characteristicMap`, `noThreeCollinear_characteristicMap_six`,
  `exists_conic_iff_exists_conic_characteristicMap`,
  `exists_conic_iff_exists_conic_characteristicMap_of_noThreeCollinear`.

## Source correspondence

Citing `Invariant_Luo_Final.tex` (lines 414–442): Definition 3.6 &
remarks (`characteristicMap`, `characteristicMap_mk`, `coordRatio_characteristicMap`,
`characteristicRatio_characteristicMap_pair`, `characteristicMap_characteristicMap`,
`characteristicMap_affineToProj`); Corollary 3.7 (`isCollinear_iff_isCollinear_characteristicMap`);
Corollary 3.8 (`exists_conic_iff_exists_conic_characteristicMap`,
`exists_conic_iff_exists_conic_characteristicMap_of_noThreeCollinear`).

## Formalization notes

None.
-/

public section

open scoped LinearAlgebra.Projectivization Matrix

namespace Papers.arxiv_1201_1344

section CharacteristicMapping

variable {K : Type*} [Field K]

private lemma cross3_ne_zero_of_mk_ne' {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) : cross3 u v ≠ 0 := by
  rw [cross3_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff' hu]
  intro t ht; apply huv; rw [eq_comm, Projectivization.mk_eq_mk_iff']; exact ⟨t, ht⟩

/-- Characteristic mapping `χ_{(u, v)}(p)` on `(u, v)` sending `[a • u + b • v]` to
`[b • u + a • v]` via cross-product coordinates, with fallback `p` off the line or when `u, v`
are linearly dependent. -/
@[expose] noncomputable def characteristicMap (u v : Fin 3 → K) (p : ℙ K (Fin 3 → K)) :
    ℙ K (Fin 3 → K) :=
  @dite (ℙ K (Fin 3 → K)) (∃ k : Fin 3, cross3 u v k ≠ 0) (Classical.propDecidable _)
    (fun h ↦ let k := Classical.choose h; let w := cross3 u p.rep k • u + cross3 p.rep v k • v
      @dite (ℙ K (Fin 3 → K)) (w ≠ 0) (Classical.propDecidable _)
        (fun hw ↦ Projectivization.mk K w hw) (fun _ ↦ p)) (fun _ ↦ p)

/-- Unfolding equation for `characteristicMap`. -/
theorem characteristicMap_def (u v : Fin 3 → K) (p : ℙ K (Fin 3 → K)) :
    characteristicMap u v p =
      @dite (ℙ K (Fin 3 → K)) (∃ k : Fin 3, cross3 u v k ≠ 0) (Classical.propDecidable _)
        (fun h ↦ let k := Classical.choose h; let w := cross3 u p.rep k • u + cross3 p.rep v k • v
          @dite (ℙ K (Fin 3 → K)) (w ≠ 0) (Classical.propDecidable _)
            (fun hw ↦ Projectivization.mk K w hw) (fun _ ↦ p)) (fun _ ↦ p) := rfl

/-- Explicit coordinate action: `characteristicMap u v [a • u + b • v] = [b • u + a • v]`. -/
theorem characteristicMap_mk {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) (a b : K)
    (hne : a • u + b • v ≠ 0) (hne' : b • u + a • v ≠ 0) :
    characteristicMap u v (Projectivization.mk K (a • u + b • v) hne) =
      Projectivization.mk K (b • u + a • v) hne' := by
  have hex : ∃ k : Fin 3, cross3 u v k ≠ 0 :=
    Function.ne_iff.mp (cross3_ne_zero_of_mk_ne' hu hv huv)
  have hk := Classical.choose_spec hex
  set k := Classical.choose hex
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K (a • u + b • v) hne
  have hcb : cross3 u (Projectivization.mk K (a • u + b • v) hne).rep k =
      ((c : K) * b) * cross3 u v k := by
    rw [← hc, Units.smul_def,
      show (c : K) • (a • u + b • v) = ((c : K) * a) • u + ((c : K) * b) • v by
        rw [smul_add, smul_smul, smul_smul]]
    have hv : cross3 u (((c : K) * a) • u + ((c : K) * b) • v) =
        ((c : K) * b) • cross3 u v := by
      ext j; fin_cases j <;> simp [cross3_def] <;> ring
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hv k
  have hca : cross3 (Projectivization.mk K (a • u + b • v) hne).rep v k =
      ((c : K) * a) * cross3 u v k := by
    rw [← hc, Units.smul_def,
      show (c : K) • (a • u + b • v) = ((c : K) * a) • u + ((c : K) * b) • v by
        rw [smul_add, smul_smul, smul_smul]]
    have hv : cross3 (((c : K) * a) • u + ((c : K) * b) • v) v =
        ((c : K) * a) • cross3 u v := by
      ext j; fin_cases j <;> simp [cross3_def] <;> ring
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hv k
  have hw_eq : cross3 u (Projectivization.mk K (a • u + b • v) hne).rep k • u +
      cross3 (Projectivization.mk K (a • u + b • v) hne).rep v k • v =
      ((c : K) * cross3 u v k) • (b • u + a • v) := by
    rw [hcb, hca, smul_add, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> ring
  have hw_ne : cross3 u (Projectivization.mk K (a • u + b • v) hne).rep k • u +
      cross3 (Projectivization.mk K (a • u + b • v) hne).rep v k • v ≠ 0 :=
    hw_eq ▸ smul_ne_zero (mul_ne_zero c.ne_zero hk) hne'
  rw [characteristicMap_def, dite_eq_left_of_eq_true (eq_true hex)]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hw_ne), Projectivization.mk_eq_mk_iff']
  exact ⟨(c : K) * cross3 u v k, hw_eq.symm⟩

private lemma exists_mk_dualLine_coords {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv)
    {p : ℙ K (Fin 3 → K)} (hp : p ∈ dualLine (joinLine huv)) :
    ∃ (a b : K) (hne : a • u + b • v ≠ 0) (_ : b • u + a • v ≠ 0),
      p = Projectivization.mk K (a • u + b • v) hne := by
  obtain ⟨a, b, hab⟩ := exists_rep_eq_smul_add_smul hu hv huv hp
  have hne : a • u + b • v ≠ 0 := hab ▸ p.rep_ne_zero
  have hli : LinearIndependent K ![u, v] :=
    (cross3_ne_zero_iff_linearIndependent (x := u) (y := v)).mp
      (cross3_ne_zero_of_mk_ne' hu hv huv)
  have hne' : b • u + a • v ≠ 0 := fun h0 ↦ hne <| by
    have hpair := LinearIndependent.pair_iff.mp hli b a h0
    simp [hpair.1, hpair.2]
  exact ⟨a, b, hne, hne', by
    rw [← p.mk_rep, Projectivization.mk_eq_mk_iff']; exact ⟨1, by simp [hab]⟩⟩

/-- `characteristicMap u v` sends `[u]` to `[v]`. -/
theorem characteristicMap_left {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) :
    characteristicMap u v (Projectivization.mk K u hu) = Projectivization.mk K v hv := by
  have hne : (1 : K) • u + (0 : K) • v ≠ 0 := by simpa using hu
  have hne' : (0 : K) • u + (1 : K) • v ≠ 0 := by simpa using hv
  have h1 := characteristicMap_mk hu hv huv 1 0 hne hne'
  rw [show Projectivization.mk K ((1 : K) • u + (0 : K) • v) hne = Projectivization.mk K u hu by
    rw [Projectivization.mk_eq_mk_iff']; exact ⟨1, by simp⟩,
    show Projectivization.mk K ((0 : K) • u + (1 : K) • v) hne' = Projectivization.mk K v hv by
    rw [Projectivization.mk_eq_mk_iff']; exact ⟨1, by simp⟩] at h1
  exact h1

/-- `characteristicMap u v` sends `[v]` to `[u]`. -/
theorem characteristicMap_right {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) :
    characteristicMap u v (Projectivization.mk K v hv) = Projectivization.mk K u hu := by
  have hne : (0 : K) • u + (1 : K) • v ≠ 0 := by simpa using hv
  have hne' : (1 : K) • u + (0 : K) • v ≠ 0 := by simpa using hu
  have h1 := characteristicMap_mk hu hv huv 0 1 hne hne'
  rw [show Projectivization.mk K ((0 : K) • u + (1 : K) • v) hne = Projectivization.mk K v hv by
    rw [Projectivization.mk_eq_mk_iff']; exact ⟨1, by simp⟩,
    show Projectivization.mk K ((1 : K) • u + (0 : K) • v) hne' = Projectivization.mk K u hu by
    rw [Projectivization.mk_eq_mk_iff']; exact ⟨1, by simp⟩] at h1
  exact h1

/-- `characteristicMap u v` preserves the line joining `[u]` and `[v]`. -/
theorem characteristicMap_mem_dualLine {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv)
    {p : ℙ K (Fin 3 → K)} (hp : p ∈ dualLine (joinLine huv)) :
    characteristicMap u v p ∈ dualLine (joinLine huv) := by
  obtain ⟨a, b, hne, hne', rfl⟩ := exists_mk_dualLine_coords hu hv huv hp
  rw [characteristicMap_mk hu hv huv a b hne hne',
    ← Projectivization.Subspace.mem_submodule_iff _ hne',
    submodule_dualLine_joinLine_mk hu hv huv]
  exact Submodule.add_mem _ (Submodule.smul_mem _ b (Submodule.subset_span (Set.mem_insert u {v})))
    (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v))))

/-- `characteristicMap u v` is an involution on the line `(u, v)`. -/
theorem characteristicMap_characteristicMap {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv)
    {p : ℙ K (Fin 3 → K)} (hp : p ∈ dualLine (joinLine huv)) :
    characteristicMap u v (characteristicMap u v p) = p := by
  obtain ⟨a, b, hne, hne', rfl⟩ := exists_mk_dualLine_coords hu hv huv hp
  rw [characteristicMap_mk hu hv huv a b hne hne', characteristicMap_mk hu hv huv b a hne' hne]

/-- If `p ∈ (u, v)` is distinct from `[v]`, then `χ_{(u, v)}(p) ≠ [u]`. -/
theorem characteristicMap_ne_left {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv)
    {p : ℙ K (Fin 3 → K)} (hp : p ∈ dualLine (joinLine huv))
    (hpv : p ≠ Projectivization.mk K v hv) :
    characteristicMap u v p ≠ Projectivization.mk K u hu := fun h ↦ hpv <| by
  have := congrArg (characteristicMap u v) h
  rwa [characteristicMap_characteristicMap hu hv huv hp, characteristicMap_left hu hv huv] at this

/-- If `p ∈ (u, v)` is distinct from `[u]`, then `χ_{(u, v)}(p) ≠ [v]`. -/
theorem characteristicMap_ne_right {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv)
    {p : ℙ K (Fin 3 → K)} (hp : p ∈ dualLine (joinLine huv))
    (hpu : p ≠ Projectivization.mk K u hu) :
    characteristicMap u v p ≠ Projectivization.mk K v hv := fun h ↦ hpu <| by
  have := congrArg (characteristicMap u v) h
  rwa [characteristicMap_characteristicMap hu hv huv hp, characteristicMap_right hu hv huv] at this

/-- Swapping `u` and `v` leaves `characteristicMap u v p` unchanged for `p ∈ (u, v)`. -/
theorem characteristicMap_swap {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv)
    {p : ℙ K (Fin 3 → K)} (hp : p ∈ dualLine (joinLine huv)) :
    characteristicMap v u p = characteristicMap u v p := by
  obtain ⟨a, b, hne, hne', rfl⟩ := exists_mk_dualLine_coords hu hv huv hp
  have hne1 : b • v + a • u ≠ 0 := by rwa [add_comm]
  have hne1' : a • v + b • u ≠ 0 := by rwa [add_comm]
  rw [characteristicMap_mk hu hv huv a b hne hne',
    show Projectivization.mk K (a • u + b • v) hne = Projectivization.mk K (b • v + a • u) hne1 by
      rw [Projectivization.mk_eq_mk_iff']; exact ⟨1, by rw [one_smul, add_comm]⟩,
    characteristicMap_mk hv hu huv.symm b a hne1 hne1', Projectivization.mk_eq_mk_iff']
  exact ⟨1, by rw [one_smul, add_comm]⟩

/-- The coordinate ratio of `χ_{(u, v)}(p)` is the reciprocal of the coordinate ratio of `p`, for
`p ∈ dualLine (joinLine huv)` distinct from `[u]` and `[v]`. -/
theorem coordRatio_characteristicMap {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv)
    {p : ℙ K (Fin 3 → K)} (hp : p ∈ dualLine (joinLine huv))
    (hpu : p ≠ Projectivization.mk K u hu) (hpv : p ≠ Projectivization.mk K v hv) :
    coordRatio u v (characteristicMap u v p) = (coordRatio u v p)⁻¹ := by
  obtain ⟨a, b, hne, hne', rfl⟩ := exists_mk_dualLine_coords hu hv huv hp
  rw [characteristicMap_mk hu hv huv a b hne hne',
    coordRatio_mk hu hv huv b a hne', coordRatio_mk hu hv huv a b hne, inv_div]

/-- The characteristic ratio of a family transformed by `χ_{(u, v)}` is the reciprocal of the
original characteristic ratio, when every point avoids `[u]` and `[v]`. -/
theorem characteristicRatio_characteristicMap {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) {k : ℕ}
    {p : Fin k → ℙ K (Fin 3 → K)} (hp : ∀ i, p i ∈ dualLine (joinLine huv))
    (hpu : ∀ i, p i ≠ Projectivization.mk K u hu)
    (hpv : ∀ i, p i ≠ Projectivization.mk K v hv) :
    characteristicRatio u v (fun i ↦ characteristicMap u v (p i)) =
      (characteristicRatio u v p)⁻¹ := by
  simp only [characteristicRatio_def,
    coordRatio_characteristicMap hu hv huv (hp _) (hpu _) (hpv _), Finset.prod_inv_distrib]

/-- Defining equation of the characteristic mapping: `[u, v; p, χ_{(u, v)}(p)] = 1` for `p` on
`(u, v)` distinct from `[u]` and `[v]`. -/
theorem characteristicRatio_characteristicMap_pair {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv)
    {p : ℙ K (Fin 3 → K)} (hp : p ∈ dualLine (joinLine huv))
    (hpu : p ≠ Projectivization.mk K u hu) (hpv : p ≠ Projectivization.mk K v hv) :
    characteristicRatio u v ![p, characteristicMap u v p] = 1 := by
  rw [characteristicRatio_def, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    coordRatio_characteristicMap hu hv huv hp hpu hpv]
  exact mul_inv_cancel₀ (coordRatio_ne_zero hu hv huv hp hpu hpv)

/-- Affine midpoint symmetry: for normalized affine representatives `u = ![x₁, y₁, 1]` and
`v = ![x₂, y₂, 1]`, `χ_{(u, v)}` reflects affine points on the line `(u, v)` across the midpoint
of `(x₁, y₁)` and `(x₂, y₂)`. -/
theorem characteristicMap_affineToProj {x₁ y₁ x₂ y₂ : K}
    (hne : (x₁, y₁) ≠ (x₂, y₂)) (t : K) :
    characteristicMap ![x₁, y₁, 1] ![x₂, y₂, 1]
      (affineToProj ((1 - t) * x₁ + t * x₂) ((1 - t) * y₁ + t * y₂)) =
      affineToProj (t * x₁ + (1 - t) * x₂) (t * y₁ + (1 - t) * y₂) := by
  have huv : Projectivization.mk K ![x₁, y₁, 1] (affineVec_ne_zero x₁ y₁) ≠
      Projectivization.mk K ![x₂, y₂, 1] (affineVec_ne_zero x₂ y₂) := fun h ↦ hne <| by
    have h' := affineToProj_eq_iff.mp (by simpa only [affineToProj_def] using h)
    exact Prod.ext h'.1 h'.2
  have hvec1 : (1 - t) • (![x₁, y₁, 1] : Fin 3 → K) + t • ![x₂, y₂, 1] =
      ![(1 - t) * x₁ + t * x₂, (1 - t) * y₁ + t * y₂, 1] := by
    ext i; fin_cases i <;> simp
  have hvec2 : t • (![x₁, y₁, 1] : Fin 3 → K) + (1 - t) • ![x₂, y₂, 1] =
      ![t * x₁ + (1 - t) * x₂, t * y₁ + (1 - t) * y₂, 1] := by
    ext i; fin_cases i <;> simp
  have hne1 : (1 - t) • (![x₁, y₁, 1] : Fin 3 → K) + t • ![x₂, y₂, 1] ≠ 0 :=
    hvec1 ▸ affineVec_ne_zero _ _
  have hne2 : t • (![x₁, y₁, 1] : Fin 3 → K) + (1 - t) • ![x₂, y₂, 1] ≠ 0 :=
    hvec2 ▸ affineVec_ne_zero _ _
  have h1 := characteristicMap_mk (affineVec_ne_zero x₁ y₁) (affineVec_ne_zero x₂ y₂) huv (1 - t) t
    hne1 hne2
  simp only [affineToProj_def]
  rw [show Projectivization.mk K ![((1 - t) * x₁ + t * x₂), ((1 - t) * y₁ + t * y₂), 1] _ =
      Projectivization.mk K ((1 - t) • ![x₁, y₁, 1] + t • ![x₂, y₂, 1]) hne1 by
    rw [Projectivization.mk_eq_mk_iff']; exact ⟨1, by rw [one_smul, hvec1]⟩, h1,
    Projectivization.mk_eq_mk_iff']
  exact ⟨1, by rw [one_smul, hvec2]⟩

/-- Scaling representatives `u ↦ c₁ • u`, `v ↦ c₂ • v` scales the coordinate ratio of the
characteristic map image by `(c₂ / c₁)^2` away from `[u]` and `[v]`. -/
theorem coordRatio_characteristicMap_smul {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv)
    {c₁ c₂ : K} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    {p : ℙ K (Fin 3 → K)} (hp : p ∈ dualLine (joinLine huv))
    (hpu : p ≠ Projectivization.mk K u hu) (hpv : p ≠ Projectivization.mk K v hv) :
    coordRatio u v (characteristicMap (c₁ • u) (c₂ • v) p) =
      (c₂ / c₁) ^ 2 * (coordRatio u v p)⁻¹ := by
  have hu' : c₁ • u ≠ 0 := smul_ne_zero hc₁ hu
  have hv' : c₂ • v ≠ 0 := smul_ne_zero hc₂ hv
  have heq_u : Projectivization.mk K (c₁ • u) hu' = Projectivization.mk K u hu :=
    (Projectivization.mk_eq_mk_iff' K _ _ hu' hu).mpr ⟨c₁, rfl⟩
  have heq_v : Projectivization.mk K (c₂ • v) hv' = Projectivization.mk K v hv :=
    (Projectivization.mk_eq_mk_iff' K _ _ hv' hv).mpr ⟨c₂, rfl⟩
  have huv' : Projectivization.mk K (c₁ • u) hu' ≠ Projectivization.mk K (c₂ • v) hv' := by
    rwa [heq_u, heq_v]
  have hjoin : joinLine huv' = joinLine huv := eq_joinLine_of_mem huv
    (heq_u ▸ left_mem_dualLine_joinLine huv') (heq_v ▸ right_mem_dualLine_joinLine huv')
  have hpu' : p ≠ Projectivization.mk K (c₁ • u) hu' := heq_u.symm ▸ hpu
  have hpv' : p ≠ Projectivization.mk K (c₂ • v) hv' := heq_v.symm ▸ hpv
  have hchi_ne : characteristicMap (c₁ • u) (c₂ • v) p ≠ Projectivization.mk K v hv :=
    heq_v ▸ characteristicMap_ne_right hu' hv' huv' (hjoin.symm ▸ hp) hpu'
  have h1 := coordRatio_smul hu hv huv hc₁ hc₂
    (hjoin ▸ characteristicMap_mem_dualLine hu' hv' huv' (hjoin.symm ▸ hp)) hchi_ne
  rw [coordRatio_characteristicMap hu' hv' huv' (hjoin.symm ▸ hp) hpu' hpv',
    coordRatio_smul hu hv huv hc₁ hc₂ hp hpv] at h1
  have hmul := congrArg ((c₂ / c₁) * ·) h1
  rw [show (c₂ / c₁) * ((c₁ / c₂) * coordRatio u v (characteristicMap (c₁ • u) (c₂ • v) p)) =
      coordRatio u v (characteristicMap (c₁ • u) (c₂ • v) p) by
    rw [← mul_assoc, show (c₂ / c₁) * (c₁ / c₂) = 1 by field_simp [hc₁, hc₂], one_mul]] at hmul
  rw [← hmul, mul_inv, inv_div]; ring

private lemma chi_side_props {l U V : ℙ K (Fin 3 → K)} {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) (hl : l = joinLine huv)
    (hU : Projectivization.mk K u hu = U) (hV : Projectivization.mk K v hv = V)
    {x : ℙ K (Fin 3 → K)} (hx : x ∈ dualLine l) (hxU : x ≠ U) (hxV : x ≠ V) :
    characteristicMap u v x ∈ dualLine l ∧ characteristicMap u v x ≠ U ∧
      characteristicMap u v x ≠ V :=
  ⟨hl ▸ characteristicMap_mem_dualLine hu hv huv (hl ▸ hx),
   hU ▸ characteristicMap_ne_left hu hv huv (hl ▸ hx) (hV.symm ▸ hxV),
   hV ▸ characteristicMap_ne_right hu hv huv (hl ▸ hx) (hU.symm ▸ hxU)⟩

/-- Three points `P, Q, R` on the sides of a non-concurrent triangle `a, b, c` (avoiding vertices)
are collinear iff their characteristic mapping images are collinear, for any nonzero vertex
representatives `u₀, v₀, w₀`. -/
theorem isCollinear_iff_isCollinear_characteristicMap {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule)
    {P Q R : ℙ K (Fin 3 → K)} (hPa : P ∈ dualLine a) (hQb : Q ∈ dualLine b) (hRc : R ∈ dualLine c)
    (hPu : P ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hPv : P ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hQv : Q ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hQw : Q ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hRw : R ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hRu : R ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2) :
    Projectivization.IsCollinear ({P, Q, R} : Set (ℙ K (Fin 3 → K))) ↔
      Projectivization.IsCollinear
        ({characteristicMap u₀ v₀ P, characteristicMap v₀ w₀ Q,
          characteristicMap w₀ u₀ R} : Set (ℙ K (Fin 3 → K))) := by
  obtain ⟨huv, hvw, hwu, ha, hb, hc⟩ :=
    triangle_rep_mk_ne hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem
  have hu := mk_eq_of_mem_submodule hu₀ hu₀_mem
  have hv := mk_eq_of_mem_submodule hv₀ hv₀_mem
  have hw := mk_eq_of_mem_submodule hw₀ hw₀_mem
  have hP' := chi_side_props hu₀ hv₀ huv ha hu hv hPa hPu hPv
  have hQ' := chi_side_props hv₀ hw₀ hvw hb hv hw hQb hQv hQw
  have hR' := chi_side_props hw₀ hu₀ hwu hc hw hu hRc hRw hRu
  rw [isCollinear_on_triangle_iff_coordRatio_mul_eq_neg_one hnc hu₀ hv₀ hw₀
      hu₀_mem hv₀_mem hw₀_mem hPa hQb hRc hPv hQw hRu,
    isCollinear_on_triangle_iff_coordRatio_mul_eq_neg_one hnc hu₀ hv₀ hw₀
      hu₀_mem hv₀_mem hw₀_mem hP'.1 hQ'.1 hR'.1 hP'.2.2 hQ'.2.2 hR'.2.2,
    coordRatio_characteristicMap hu₀ hv₀ huv (ha ▸ hPa) (hu ▸ hPu) (hv ▸ hPv),
    coordRatio_characteristicMap hv₀ hw₀ hvw (hb ▸ hQb) (hv ▸ hQv) (hw ▸ hQw),
    coordRatio_characteristicMap hw₀ hu₀ hwu (hc ▸ hRc) (hw ▸ hRw) (hu ▸ hRu),
    ← mul_inv, ← mul_inv]
  exact ⟨fun h ↦ by rw [h]; norm_num, fun h ↦ by simpa using congrArg Inv.inv h⟩

private lemma characteristicMap_inj_on_dualLine {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) {x y : ℙ K (Fin 3 → K)}
    (hx : x ∈ dualLine (joinLine huv)) (hy : y ∈ dualLine (joinLine huv))
    (hxy : characteristicMap u v x = characteristicMap u v y) : x = y := by
  have h2 := congrArg (characteristicMap u v) hxy
  rwa [characteristicMap_characteristicMap hu hv huv hx,
    characteristicMap_characteristicMap hu hv huv hy] at h2

/-- Six points taken two distinct per side on a non-concurrent triangle `a, b, c` (avoiding
vertices) lie on a conic without components `a, b, c` iff their characteristic mapping images do.
-/
theorem exists_conic_iff_exists_conic_characteristicMap {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule)
    {p : Fin 6 → ℙ K (Fin 3 → K)} (hp0 : p 0 ∈ dualLine a) (hp1 : p 1 ∈ dualLine a)
    (hp2 : p 2 ∈ dualLine b) (hp3 : p 3 ∈ dualLine b) (hp4 : p 4 ∈ dualLine c)
    (hp5 : p 5 ∈ dualLine c) (hp01 : p 0 ≠ p 1) (hp23 : p 2 ≠ p 3) (hp45 : p 4 ≠ p 5)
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
    let q : Fin 6 → ℙ K (Fin 3 → K) :=
      ![characteristicMap u₀ v₀ (p 0), characteristicMap u₀ v₀ (p 1),
        characteristicMap v₀ w₀ (p 2), characteristicMap v₀ w₀ (p 3),
        characteristicMap w₀ u₀ (p 4), characteristicMap w₀ u₀ (p 5)]
    (∃ F : MvPolynomial (Fin 3) K, F ≠ 0 ∧ F.IsHomogeneous 2 ∧
        ¬ IsLineComponent a F ∧ ¬ IsLineComponent b F ∧ ¬ IsLineComponent c F ∧
        ∀ i : Fin 6, p i ∈ curveZeroLocus F) ↔
      (∃ F : MvPolynomial (Fin 3) K, F ≠ 0 ∧ F.IsHomogeneous 2 ∧
        ¬ IsLineComponent a F ∧ ¬ IsLineComponent b F ∧ ¬ IsLineComponent c F ∧
        ∀ i : Fin 6, q i ∈ curveZeroLocus F) := by
  intro q
  obtain ⟨huv, hvw, hwu, ha, hb, hc⟩ :=
    triangle_rep_mk_ne hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem
  have hu := mk_eq_of_mem_submodule hu₀ hu₀_mem; have hv := mk_eq_of_mem_submodule hv₀ hv₀_mem
  have hw := mk_eq_of_mem_submodule hw₀ hw₀_mem
  obtain ⟨hq0, hq0u, hq0v⟩ := chi_side_props hu₀ hv₀ huv ha hu hv hp0 hp0u hp0v
  obtain ⟨hq1, hq1u, hq1v⟩ := chi_side_props hu₀ hv₀ huv ha hu hv hp1 hp1u hp1v
  obtain ⟨hq2, hq2v, hq2w⟩ := chi_side_props hv₀ hw₀ hvw hb hv hw hp2 hp2v hp2w
  obtain ⟨hq3, hq3v, hq3w⟩ := chi_side_props hv₀ hw₀ hvw hb hv hw hp3 hp3v hp3w
  obtain ⟨hq4, hq4w, hq4u⟩ := chi_side_props hw₀ hu₀ hwu hc hw hu hp4 hp4w hp4u
  obtain ⟨hq5, hq5w, hq5u⟩ := chi_side_props hw₀ hu₀ hwu hc hw hu hp5 hp5w hp5u
  have hcr2 : ∀ {u v : Fin 3 → K} (hu' : u ≠ 0) (hv' : v ≠ 0)
      (huv' : Projectivization.mk K u hu' ≠ Projectivization.mk K v hv') (x y : ℙ K (Fin 3 → K)),
      x ∈ dualLine (joinLine huv') → y ∈ dualLine (joinLine huv') →
      x ≠ Projectivization.mk K u hu' → y ≠ Projectivization.mk K u hu' →
      x ≠ Projectivization.mk K v hv' → y ≠ Projectivization.mk K v hv' →
      characteristicRatio u v ![characteristicMap u v x, characteristicMap u v y] =
        (characteristicRatio u v ![x, y])⁻¹ :=
    fun hu' hv' huv' x y hx hy hxu hyu hxv hyv ↦ by
      rw [show (![characteristicMap _ _ x, characteristicMap _ _ y] : Fin 2 → ℙ K (Fin 3 → K)) =
          fun i ↦ characteristicMap _ _ (![x, y] i) by ext i; fin_cases i <;> rfl]
      exact characteristicRatio_characteristicMap hu' hv' huv'
        (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
        (fun i ↦ by fin_cases i <;> assumption)
  rw [exists_conic_through_six_on_triangle_iff hnc hp0 hp1 hp2 hp3 hp4 hp5 hp01 hp23 hp45
      hp0u hp0v hp1u hp1v hp2v hp2w hp3v hp3w hp4w hp4u hp5w hp5u,
    exists_conic_through_six_on_triangle_iff hnc hq0 hq1 hq2 hq3 hq4 hq5
      (fun h ↦ hp01 (characteristicMap_inj_on_dualLine hu₀ hv₀ huv (ha ▸ hp0) (ha ▸ hp1) h))
      (fun h ↦ hp23 (characteristicMap_inj_on_dualLine hv₀ hw₀ hvw (hb ▸ hp2) (hb ▸ hp3) h))
      (fun h ↦ hp45 (characteristicMap_inj_on_dualLine hw₀ hu₀ hwu (hc ▸ hp4) (hc ▸ hp5) h))
      hq0u hq0v hq1u hq1v hq2v hq2w hq3v hq3w hq4w hq4u hq5w hq5u,
    ← triangleCharacteristicProduct_eq_of_reps hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem
      (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
      (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
      (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
      (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
      (fun i ↦ by fin_cases i <;> assumption),
    ← triangleCharacteristicProduct_eq_of_reps hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem
      (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
      (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
      (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
      (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
      (fun i ↦ by fin_cases i <;> assumption)]
  change (_ = 1) ↔ (characteristicRatio u₀ v₀ ![characteristicMap u₀ v₀ (p 0),
      characteristicMap u₀ v₀ (p 1)] *
    characteristicRatio v₀ w₀ ![characteristicMap v₀ w₀ (p 2), characteristicMap v₀ w₀ (p 3)] *
    characteristicRatio w₀ u₀ ![characteristicMap w₀ u₀ (p 4), characteristicMap w₀ u₀ (p 5)] = 1)
  rw [hcr2 hu₀ hv₀ huv _ _ (ha ▸ hp0) (ha ▸ hp1) (hu ▸ hp0u) (hu ▸ hp1u) (hv ▸ hp0v) (hv ▸ hp1v),
    hcr2 hv₀ hw₀ hvw _ _ (hb ▸ hp2) (hb ▸ hp3) (hv ▸ hp2v) (hv ▸ hp3v) (hw ▸ hp2w) (hw ▸ hp3w),
    hcr2 hw₀ hu₀ hwu _ _ (hc ▸ hp4) (hc ▸ hp5) (hw ▸ hp4w) (hw ▸ hp5w) (hu ▸ hp4u) (hu ▸ hp5u),
    ← mul_inv, ← mul_inv]
  exact ⟨fun h ↦ by rw [h]; norm_num, fun h ↦ by simpa using congrArg Inv.inv h⟩

private lemma set_triple_perms {α : Type*} (x y z : α) :
    ({x, y, z} : Set α) = {x, z, y} ∧ ({x, y, z} : Set α) = {y, x, z} ∧
    ({x, y, z} : Set α) = {y, z, x} ∧ ({x, y, z} : Set α) = {z, x, y} ∧
    ({x, y, z} : Set α) = {z, y, x} :=
  ⟨by ext w; simp; tauto, by ext w; simp; tauto, by ext w; simp; tauto,
    by ext w; simp; tauto, by ext w; simp; tauto⟩

/-- Characteristic mapping along the sides of `(p₀, p₁), (p₂, p₃), (p₄, p₅)` preserves
`NoThreeCollinear`. -/
theorem noThreeCollinear_characteristicMap_six {p : Fin 6 → ℙ K (Fin 3 → K)}
    (hp : NoThreeCollinear p)
    (hnc : ¬ IsConcurrent
      ({joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1)),
        joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3)),
        joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5))} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule) :
    NoThreeCollinear
      ![characteristicMap u₀ v₀ (p 0), characteristicMap u₀ v₀ (p 1),
        characteristicMap v₀ w₀ (p 2), characteristicMap v₀ w₀ (p 3),
        characteristicMap w₀ u₀ (p 4), characteristicMap w₀ u₀ (p 5)] := by
  let a := joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1))
  let b := joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3))
  let c := joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5))
  let hne := pairwise_ne_of_not_isConcurrent hnc
  obtain ⟨huv, hvw, hwu, ha, hb, hc⟩ :=
    triangle_rep_mk_ne hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem
  change a = joinLine huv at ha; change b = joinLine hvw at hb; change c = joinLine hwu at hc
  have hu := mk_eq_of_mem_submodule hu₀ hu₀_mem; have hv := mk_eq_of_mem_submodule hv₀ hv₀_mem
  have hw := mk_eq_of_mem_submodule hw₀ hw₀_mem
  obtain ⟨⟨h0u, h0v⟩, ⟨h1u, h1v⟩, ⟨h2v, h2w⟩, ⟨h3v, h3w⟩, ⟨h4w, h4u⟩, ⟨h5w, h5u⟩⟩ :=
    six_noThreeCollinear_off_vertices hp hnc
  have hp0 : p 0 ∈ dualLine a := left_mem_dualLine_joinLine _
  have hp1 : p 1 ∈ dualLine a := right_mem_dualLine_joinLine _
  have hp2 : p 2 ∈ dualLine b := left_mem_dualLine_joinLine _
  have hp3 : p 3 ∈ dualLine b := right_mem_dualLine_joinLine _
  have hp4 : p 4 ∈ dualLine c := left_mem_dualLine_joinLine _
  have hp5 : p 5 ∈ dualLine c := right_mem_dualLine_joinLine _
  obtain ⟨hq0, hq0u, hq0v⟩ := chi_side_props hu₀ hv₀ huv ha hu hv hp0 h0u h0v
  obtain ⟨hq1, hq1u, hq1v⟩ := chi_side_props hu₀ hv₀ huv ha hu hv hp1 h1u h1v
  obtain ⟨hq2, hq2v, hq2w⟩ := chi_side_props hv₀ hw₀ hvw hb hv hw hp2 h2v h2w
  obtain ⟨hq3, hq3v, hq3w⟩ := chi_side_props hv₀ hw₀ hvw hb hv hw hp3 h3v h3w
  obtain ⟨hq4, hq4w, hq4u⟩ := chi_side_props hw₀ hu₀ hwu hc hw hu hp4 h4w h4u
  obtain ⟨hq5, hq5w, hq5u⟩ := chi_side_props hw₀ hu₀ hwu hc hw hu hp5 h5w h5u
  let q : Fin 6 → ℙ K (Fin 3 → K) :=
    ![characteristicMap u₀ v₀ (p 0), characteristicMap u₀ v₀ (p 1),
      characteristicMap v₀ w₀ (p 2), characteristicMap v₀ w₀ (p 3),
      characteristicMap w₀ u₀ (p 4), characteristicMap w₀ u₀ (p 5)]
  let side : ℕ → ℙ K (Fin 3 → K) | 0 => a | 1 => b | _ => c
  have hq_mem : ∀ i : Fin 6, q i ∈ dualLine (side (i.1 / 2)) :=
    fun | 0 => hq0 | 1 => hq1 | 2 => hq2 | 3 => hq3 | 4 => hq4 | 5 => hq5
  have hq_not : ∀ (i : Fin 6) (s : ℕ), s < 3 → i.1 / 2 ≠ s → q i ∉ dualLine (side s) := by
    intro i s hs hne_s hm
    fin_cases i <;> rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl
    · exact absurd rfl hne_s
    · exact hq0v (eq_meetPoint_of_mem hne.1 hq0 hm)
    · exact hq0u (eq_meetPoint_of_mem hne.2.2 hm hq0)
    · exact absurd rfl hne_s
    · exact hq1v (eq_meetPoint_of_mem hne.1 hq1 hm)
    · exact hq1u (eq_meetPoint_of_mem hne.2.2 hm hq1)
    · exact hq2v (eq_meetPoint_of_mem hne.1 hm hq2)
    · exact absurd rfl hne_s
    · exact hq2w (eq_meetPoint_of_mem hne.2.1 hq2 hm)
    · exact hq3v (eq_meetPoint_of_mem hne.1 hm hq3)
    · exact absurd rfl hne_s
    · exact hq3w (eq_meetPoint_of_mem hne.2.1 hq3 hm)
    · exact hq4u (eq_meetPoint_of_mem hne.2.2 hq4 hm)
    · exact hq4w (eq_meetPoint_of_mem hne.2.1 hm hq4)
    · exact absurd rfl hne_s
    · exact hq5u (eq_meetPoint_of_mem hne.2.2 hq5 hm)
    · exact hq5w (eq_meetPoint_of_mem hne.2.1 hm hq5)
    · exact absurd rfl hne_s
  have hq_inj : Function.Injective q := fun i j hij ↦ by
    by_contra hne_ij
    by_cases hs : i.1 / 2 = j.1 / 2
    · have haI := characteristicMap_inj_on_dualLine hu₀ hv₀ huv (ha ▸ hp0) (ha ▸ hp1)
      have hbI := characteristicMap_inj_on_dualLine hv₀ hw₀ hvw (hb ▸ hp2) (hb ▸ hp3)
      have hcI := characteristicMap_inj_on_dualLine hw₀ hu₀ hwu (hc ▸ hp4) (hc ▸ hp5)
      rcases (show (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨
          (i = 3 ∧ j = 2) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) by omega) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp.1.ne (by decide : (0 : Fin 6) ≠ 1) (haI hij)
      · exact hp.1.ne (by decide : (0 : Fin 6) ≠ 1) (haI hij.symm)
      · exact hp.1.ne (by decide : (2 : Fin 6) ≠ 3) (hbI hij)
      · exact hp.1.ne (by decide : (2 : Fin 6) ≠ 3) (hbI hij.symm)
      · exact hp.1.ne (by decide : (4 : Fin 6) ≠ 5) (hcI hij)
      · exact hp.1.ne (by decide : (4 : Fin 6) ≠ 5) (hcI hij.symm)
    · exact hq_not i (j.1 / 2) (by omega) hs (hij ▸ hq_mem j)
  have hcol_trans : ∀ {i j k : Fin 6}, i.1 / 2 = 0 → j.1 / 2 = 1 → k.1 / 2 = 2 →
      ¬ Projectivization.IsCollinear ({q i, q j, q k} : Set (ℙ K (Fin 3 → K))) := by
    intro i j k hi hj hk
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 2 ∨ j = 3 := by omega
    have hk' : k = 4 ∨ k = 5 := by omega
    have hPa : p i ∈ dualLine a ∧ p i ≠ meetPoint hne.2.2 ∧ p i ≠ meetPoint hne.1 :=
      hi'.elim (fun h ↦ h.symm ▸ ⟨hp0, h0u, h0v⟩) (fun h ↦ h.symm ▸ ⟨hp1, h1u, h1v⟩)
    have hQb : p j ∈ dualLine b ∧ p j ≠ meetPoint hne.1 ∧ p j ≠ meetPoint hne.2.1 :=
      hj'.elim (fun h ↦ h.symm ▸ ⟨hp2, h2v, h2w⟩) (fun h ↦ h.symm ▸ ⟨hp3, h3v, h3w⟩)
    have hRc : p k ∈ dualLine c ∧ p k ≠ meetPoint hne.2.1 ∧ p k ≠ meetPoint hne.2.2 :=
      hk'.elim (fun h ↦ h.symm ▸ ⟨hp4, h4w, h4u⟩) (fun h ↦ h.symm ▸ ⟨hp5, h5w, h5u⟩)
    rw [show q i = characteristicMap u₀ v₀ (p i) by rcases hi' with rfl | rfl <;> rfl,
      show q j = characteristicMap v₀ w₀ (p j) by rcases hj' with rfl | rfl <;> rfl,
      show q k = characteristicMap w₀ u₀ (p k) by rcases hk' with rfl | rfl <;> rfl,
      ← isCollinear_iff_isCollinear_characteristicMap hnc hu₀ hv₀ hw₀
        hu₀_mem hv₀_mem hw₀_mem hPa.1 hQb.1 hRc.1 hPa.2.1 hPa.2.2 hQb.2.1 hQb.2.2 hRc.2.1 hRc.2.2]
    exact hp.2 (by omega) (by omega) (by omega)
  have hpair_line : ∀ {l x y z : ℙ K (Fin 3 → K)}, x ≠ y → x ∈ dualLine l → y ∈ dualLine l →
      z ∉ dualLine l → ¬ Projectivization.IsCollinear ({x, y, z} : Set (ℙ K (Fin 3 → K))) :=
    fun hxy hx hy hz ↦ by
      rw [← mem_dualLine_joinLine_iff_isCollinear hxy, ← eq_joinLine_of_mem hxy hx hy]; exact hz
  rw [noThreeCollinear_iff]
  refine ⟨hq_inj, fun i j k hij hjk hik ↦ ?_⟩
  by_cases h1 : i.1 / 2 = j.1 / 2
  · exact hpair_line (hq_inj.ne hij) (hq_mem i) (h1 ▸ hq_mem j)
      (hq_not k (i.1 / 2) (by omega) (by omega))
  · by_cases h2 : j.1 / 2 = k.1 / 2
    · rw [(set_triple_perms (q i) (q j) (q k)).2.2.1]
      exact hpair_line (hq_inj.ne hjk) (hq_mem j) (h2 ▸ hq_mem k)
        (hq_not i (j.1 / 2) (by omega) (by omega))
    · by_cases h3 : i.1 / 2 = k.1 / 2
      · rw [(set_triple_perms (q i) (q j) (q k)).1]
        exact hpair_line (hq_inj.ne hik) (hq_mem i) (h3 ▸ hq_mem k)
          (hq_not j (i.1 / 2) (by omega) (by omega))
      · have hi3 : i.1 / 2 = 0 ∨ i.1 / 2 = 1 ∨ i.1 / 2 = 2 := by omega
        have hj3 : j.1 / 2 = 0 ∨ j.1 / 2 = 1 ∨ j.1 / 2 = 2 := by omega
        have hk3 : k.1 / 2 = 0 ∨ k.1 / 2 = 1 ∨ k.1 / 2 = 2 := by omega
        rcases hi3 with hi | hi | hi <;> rcases hj3 with hj | hj | hj <;>
          rcases hk3 with hk | hk | hk
        · exact absurd (hi.trans hj.symm) h1
        · exact absurd (hi.trans hj.symm) h1
        · exact absurd (hi.trans hj.symm) h1
        · exact absurd (hi.trans hk.symm) h3
        · exact absurd (hj.trans hk.symm) h2
        · exact hcol_trans hi hj hk
        · exact absurd (hi.trans hk.symm) h3
        · rw [(set_triple_perms _ _ _).1]; exact hcol_trans hi hk hj
        · exact absurd (hj.trans hk.symm) h2
        · exact absurd (hj.trans hk.symm) h2
        · exact absurd (hi.trans hk.symm) h3
        · rw [(set_triple_perms _ _ _).2.1]; exact hcol_trans hj hi hk
        · exact absurd (hi.trans hj.symm) h1
        · exact absurd (hi.trans hj.symm) h1
        · exact absurd (hi.trans hj.symm) h1
        · rw [(set_triple_perms _ _ _).2.2.2.1]; exact hcol_trans hk hi hj
        · exact absurd (hi.trans hk.symm) h3
        · exact absurd (hj.trans hk.symm) h2
        · exact absurd (hj.trans hk.symm) h2
        · rw [(set_triple_perms _ _ _).2.2.1]; exact hcol_trans hj hk hi
        · exact absurd (hi.trans hk.symm) h3
        · rw [(set_triple_perms _ _ _).2.2.2.2]; exact hcol_trans hk hj hi
        · exact absurd (hj.trans hk.symm) h2
        · exact absurd (hi.trans hk.symm) h3
        · exact absurd (hi.trans hj.symm) h1
        · exact absurd (hi.trans hj.symm) h1
        · exact absurd (hi.trans hj.symm) h1

/-- General-position form of conic invariance under the characteristic mapping: six points in
general position with non-concurrent pairing lines lie on a conic iff their characteristic mapping
images lie on a conic. -/
theorem exists_conic_iff_exists_conic_characteristicMap_of_noThreeCollinear
    {p : Fin 6 → ℙ K (Fin 3 → K)} (hp : NoThreeCollinear p)
    (hnc : ¬ IsConcurrent
      ({joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1)),
        joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3)),
        joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5))} : Set (ℙ K (Fin 3 → K))))
    {u₀ v₀ w₀ : Fin 3 → K} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hu₀_mem : u₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).submodule)
    (hv₀_mem : v₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).submodule)
    (hw₀_mem : w₀ ∈ (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).submodule) :
    let q : Fin 6 → ℙ K (Fin 3 → K) :=
      ![characteristicMap u₀ v₀ (p 0), characteristicMap u₀ v₀ (p 1),
        characteristicMap v₀ w₀ (p 2), characteristicMap v₀ w₀ (p 3),
        characteristicMap w₀ u₀ (p 4), characteristicMap w₀ u₀ (p 5)]
    (∃ F : MvPolynomial (Fin 3) K, F ≠ 0 ∧ F.IsHomogeneous 2 ∧
        ∀ i : Fin 6, p i ∈ curveZeroLocus F) ↔
      (∃ F : MvPolynomial (Fin 3) K, F ≠ 0 ∧ F.IsHomogeneous 2 ∧
        ∀ i : Fin 6, q i ∈ curveZeroLocus F) := by
  intro q
  have hq_ntc : NoThreeCollinear q :=
    noThreeCollinear_characteristicMap_six hp hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem
  obtain ⟨huv, hvw, hwu, ha, hb, hc⟩ :=
    triangle_rep_mk_ne hnc hu₀ hv₀ hw₀ hu₀_mem hv₀_mem hw₀_mem
  obtain ⟨⟨h0u, h0v⟩, ⟨h1u, h1v⟩, ⟨h2v, h2w⟩, ⟨h3v, h3w⟩, ⟨h4w, h4u⟩, ⟨h5w, h5u⟩⟩ :=
    six_noThreeCollinear_off_vertices hp hnc
  have hjeq : ∀ {u v : Fin 3 → K} (hu' : u ≠ 0) (hv' : v ≠ 0)
      (huv' : Projectivization.mk K u hu' ≠ Projectivization.mk K v hv') {x y : ℙ K (Fin 3 → K)}
      (hxy : x ≠ y) (hxy' : characteristicMap u v x ≠ characteristicMap u v y),
      joinLine hxy = joinLine huv' → joinLine hxy' = joinLine hxy := by
    intro u v hu' hv' huv' x y hxy hxy' hl
    have hx : x ∈ dualLine (joinLine huv') := hl ▸ left_mem_dualLine_joinLine hxy
    have hy : y ∈ dualLine (joinLine huv') := hl ▸ right_mem_dualLine_joinLine hxy
    exact (eq_joinLine_of_mem hxy'
      (hl.symm ▸ characteristicMap_mem_dualLine hu' hv' huv' hx)
      (hl.symm ▸ characteristicMap_mem_dualLine hu' hv' huv' hy)).symm
  have htri := exists_conic_iff_exists_conic_characteristicMap hnc hu₀ hv₀ hw₀
    hu₀_mem hv₀_mem hw₀_mem (left_mem_dualLine_joinLine _) (right_mem_dualLine_joinLine _)
    (left_mem_dualLine_joinLine _) (right_mem_dualLine_joinLine _)
    (left_mem_dualLine_joinLine _) (right_mem_dualLine_joinLine _)
    (hp.1.ne (by decide)) (hp.1.ne (by decide)) (hp.1.ne (by decide))
    h0u h0v h1u h1v h2v h2w h3v h3w h4w h4u h5w h5u
  refine ⟨fun ⟨F, hF0, hF, hall⟩ ↦ ?_, fun ⟨G, hG0, hG, hGall⟩ ↦ ?_⟩
  · obtain ⟨hna, hnb, hnc'⟩ := conic_no_lineComponent_of_noThreeCollinear hp hF0 hF hall
    obtain ⟨G, hG0, hG, _, _, _, hGall⟩ := htri.mp ⟨F, hF0, hF, hna, hnb, hnc', hall⟩
    exact ⟨G, hG0, hG, hGall⟩
  · obtain ⟨hna, hnb, hnc'⟩ := conic_no_lineComponent_of_noThreeCollinear hq_ntc hG0 hG hGall
    have hna' : ¬ IsLineComponent (joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1))) G := by
      have heq := hjeq hu₀ hv₀ huv (hp.1.ne (by decide : (0 : Fin 6) ≠ 1))
        (hq_ntc.1.ne (by decide : (0 : Fin 6) ≠ 1)) ha
      rwa [← heq]
    have hnb' : ¬ IsLineComponent (joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3))) G := by
      have heq := hjeq hv₀ hw₀ hvw (hp.1.ne (by decide : (2 : Fin 6) ≠ 3))
        (hq_ntc.1.ne (by decide : (2 : Fin 6) ≠ 3)) hb
      rwa [← heq]
    have hnc'' : ¬ IsLineComponent (joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5))) G := by
      have heq := hjeq hw₀ hu₀ hwu (hp.1.ne (by decide : (4 : Fin 6) ≠ 5))
        (hq_ntc.1.ne (by decide : (4 : Fin 6) ≠ 5)) hc
      rwa [← heq]
    obtain ⟨F, hF0, hF, _, _, _, hall⟩ := htri.mpr ⟨G, hG0, hG, hna', hnb', hnc'', hGall⟩
    exact ⟨F, hF0, hF, hall⟩

end CharacteristicMapping

end Papers.arxiv_1201_1344
