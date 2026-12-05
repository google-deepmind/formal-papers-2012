module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyun Dai, Bican Xia, "Non-Termination Sets
   of Simple Linear Loops", arXiv:1206.0232, https://arxiv.org/abs/1206.0232. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1206_0232.Defs
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Homeomorph.Defs
import Papers.arxiv_1206_0232.Prelims
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Real

/-!
# Two-Variable Geometry of Non-Termination Sets (Proposition 2 and Lemmas 1–3)

Formalization of Proposition 2 (`prop:2`, `main.tex:150-159`) and Lemmas 1–3 (`le:1`, `le:2`,
`le:3`, `main.tex:193-294`) of Liyun Dai and Bican Xia, *Non-Termination Sets of Simple Linear
Loops* (`arXiv:1206.0232`).

## Main results

* `Papers.arxiv_1206_0232.IsSectorBetween.frontier_eq`: the topological frontier of any sector
  `IsSectorBetween S u v` is `closedRay u ∪ closedRay v`.
* `Papers.arxiv_1206_0232.prop2_nt_classification`: Proposition 2 (`prop:2`,
  `main.tex:150-159`) — `NT` is empty, an open ray from the origin, or a sector between two
  distinct rays from the origin.
* `Papers.arxiv_1206_0232.lemma1_frontier_mulVec`: Lemma 1 (`le:1`, `main.tex:193-202`) — if
  `x ∈ ∂NT` and `B ⬝ᵥ x ≠ 0`, then `A *ᵥ x ∈ ∂NT`.
* `Papers.arxiv_1206_0232.lemma2_mulVec_mem_nt`: Lemma 2 (`le:2`, `main.tex:213-267`) — if `NT`
  is neither empty nor a ray, `∂NT ∩ {x | B ⬝ᵥ x = 0} = {0}`, `B ⬝ᵥ y = 0`, and
  `0 < B ⬝ᵥ (A *ᵥ y)`, then `A *ᵥ y ∈ NT`.
* `Papers.arxiv_1206_0232.lemma3_frontier_ray_on_guard`: Lemma 3 (`le:3`, `main.tex:277-294`) —
  if `∂NT = closedRay u ∪ closedRay v` for two distinct rays, then one of the rays lies on
  `{x | B ⬝ᵥ x = 0}`.
-/

public section

namespace Papers.arxiv_1206_0232

open Matrix Filter Topology

/-! ### Elementary `ℝ²` basis and topological helpers -/

/-- The `2 × 2` determinant `u 0 * v 1 - u 1 * v 0` of two vectors in `ℝ²`. -/
def det2 (u v : Fin 2 → ℝ) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Formula for `det2 u v`. -/
theorem det2_eq (u v : Fin 2 → ℝ) : det2 u v = u 0 * v 1 - u 1 * v 0 := by
  rfl

/-- Linear independence of `![u, v]` in `ℝ²` is equivalent to `det2 u v ≠ 0`. -/
theorem linearIndependent_fin2_iff (u v : Fin 2 → ℝ) :
    LinearIndependent ℝ ![u, v] ↔ det2 u v ≠ 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hli hdet
    rw [det2_eq] at hdet
    by_cases hu : u = 0
    · have h0 := hli ![1, 0] (by
        rw [Fin.sum_univ_two]
        simp [hu]) 0
      norm_num at h0
    · have hu_nz : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hu
        ext i
        fin_cases i <;> simp [h]
      rcases hu_nz with hu0 | hu1
      · have hrel : ∑ i : Fin 2, (![-v 0, u 0] i) • ![u, v] i = 0 := by
          rw [Fin.sum_univ_two]
          ext j
          fin_cases j
          · change (-v 0) * u 0 + u 0 * v 0 = 0
            ring
          · change (-v 0) * u 1 + u 0 * v 1 = 0
            linarith
        exact hu0 (by simpa using hli ![-v 0, u 0] hrel 1)
      · have hrel : ∑ i : Fin 2, (![-v 1, u 1] i) • ![u, v] i = 0 := by
          rw [Fin.sum_univ_two]
          ext j
          fin_cases j
          · change (-v 1) * u 0 + u 1 * v 0 = 0
            linarith
          · change (-v 1) * u 1 + u 1 * v 1 = 0
            ring
        exact hu1 (by simpa using hli ![-v 1, u 1] hrel 1)
  · intro hdet g hg i
    rw [Fin.sum_univ_two] at hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
    have hmul0 : det2 u v * g 0 = 0 := by
      rw [det2_eq]
      linear_combination v 1 * h0 - v 0 * h1
    have hmul1 : det2 u v * g 1 = 0 := by
      rw [det2_eq]
      linear_combination u 0 * h1 - u 1 * h0
    fin_cases i
    · exact (mul_eq_zero.mp hmul0).resolve_left hdet
    · exact (mul_eq_zero.mp hmul1).resolve_left hdet

/-- Explicit coordinate homeomorphism `(Fin 2 → ℝ) ≃ₜ ℝ × ℝ` associated to any linearly
independent pair `u, v : Fin 2 → ℝ`. -/
noncomputable def fin2BasisHomeomorph {u v : Fin 2 → ℝ} (hli : LinearIndependent ℝ ![u, v]) :
    (Fin 2 → ℝ) ≃ₜ (ℝ × ℝ) :=
  have hdet : det2 u v ≠ 0 := (linearIndependent_fin2_iff u v).mp hli
  { toFun := fun x ↦ (det2 x v / det2 u v, det2 u x / det2 u v)
    invFun := fun p ↦ p.1 • u + p.2 • v
    left_inv := fun x ↦ by
      ext i
      rw [det2_eq] at hdet
      fin_cases i
      · change (det2 x v / det2 u v) * u 0 + (det2 u x / det2 u v) * v 0 = x 0
        simp only [det2_eq]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
        ring
      · change (det2 x v / det2 u v) * u 1 + (det2 u x / det2 u v) * v 1 = x 1
        simp only [det2_eq]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
        ring
    right_inv := fun ⟨a, b⟩ ↦ by
      rw [det2_eq] at hdet
      ext
      · change det2 (a • u + b • v) v / det2 u v = a
        simp only [det2_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [div_eq_iff hdet]
        ring
      · change det2 u (a • u + b • v) / det2 u v = b
        simp only [det2_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [div_eq_iff hdet]
        ring
    continuous_toFun := by
      simp_rw [det2_eq]
      fun_prop
    continuous_invFun := by
      refine continuous_pi fun i ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop }

/-- Unique linear decomposition of any `x : Fin 2 → ℝ` in a linearly independent basis `u, v`. -/
theorem fin2_basis_decomp {u v : Fin 2 → ℝ} (hli : LinearIndependent ℝ ![u, v]) (x : Fin 2 → ℝ) :
    ∃! p : ℝ × ℝ, x = p.1 • u + p.2 • v := by
  let e := fin2BasisHomeomorph hli
  refine ⟨e x, (e.left_inv x).symm, fun p hp ↦ ?_⟩
  have h1 : e x = e (e.symm p) := congrArg e hp
  simpa using h1.symm

/-- Linear independence of `u` (nonzero, `f ⬝ᵥ u = 0`) and `v` (`f ⬝ᵥ v ≠ 0`) in `ℝ²`. -/
theorem linearIndependent_of_dotProduct_zero_ne {f u v : Fin 2 → ℝ} (hu : u ≠ 0)
    (hfu : f ⬝ᵥ u = 0) (hfv : f ⬝ᵥ v ≠ 0) : LinearIndependent ℝ ![u, v] := by
  rw [linearIndependent_fin2_iff, det2_eq]
  intro hdet
  simp only [dotProduct, Fin.sum_univ_two] at hfu hfv
  have hu_nz : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hu
    ext i
    fin_cases i <;> simp [h]
  rcases hu_nz with hu0 | hu1
  · have hmul : u 0 * (f 0 * v 0 + f 1 * v 1) = 0 := by
      linear_combination v 0 * hfu + f 1 * hdet
    exact hfv ((mul_eq_zero.mp hmul).resolve_left hu0)
  · have hmul : u 1 * (f 0 * v 0 + f 1 * v 1) = 0 := by
      linear_combination v 1 * hfu - f 0 * hdet
    exact hfv ((mul_eq_zero.mp hmul).resolve_left hu1)

private lemma dotProduct_fin2_eq (f x : Fin 2 → ℝ) :
    f ⬝ᵥ x = f 0 * x 0 + f 1 * x 1 := by
  simp [dotProduct, Fin.sum_univ_two]

private lemma continuous_dotProduct_fin2 (f : Fin 2 → ℝ) :
    Continuous (fun x : Fin 2 → ℝ ↦ f ⬝ᵥ x) := by
  simp_rw [dotProduct_fin2_eq]
  fun_prop

private lemma continuous_mulVec_fin2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (fun x : Fin 2 → ℝ ↦ A *ᵥ x) := by
  refine continuous_pi fun i ↦ ?_
  have heq : (fun x : Fin 2 → ℝ ↦ (A *ᵥ x) i) =
      fun x ↦ A i 0 * x 0 + A i 1 * x 1 := by
    funext x
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [heq]
  fun_prop

/-- The frontier of an open ray `openRay v` (`v ≠ 0`) in `ℝ²` is `closedRay v`. -/
theorem frontier_openRay {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    frontier (openRay v) = closedRay v := by
  let w : Fin 2 → ℝ := ![-v 1, v 0]
  have hli : LinearIndependent ℝ ![v, w] := by
    rw [linearIndependent_fin2_iff, det2_eq]
    simp only [w, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      by_contra h
      push Not at h
      have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      apply hv
      ext i
      fin_cases i <;> simp [h0, h1]
    linarith
  let e := fin2BasisHomeomorph hli
  have himg : e '' openRay v = Set.Ioi (0 : ℝ) ×ˢ ({0} : Set ℝ) := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨x, hx, hxe⟩
      obtain ⟨k, hk, rfl⟩ := mem_openRay_iff.mp hx
      have hp : e (k • v) = (k, 0) := by
        have : e.symm (k, 0) = k • v := by simp [e, fin2BasisHomeomorph]
        rw [← this, e.apply_symm_apply]
      rw [← hxe, hp]
      exact ⟨hk, rfl⟩
    · rintro ⟨ha, rfl⟩
      refine ⟨a • v, mem_openRay_iff.mpr ⟨a, ha, rfl⟩, ?_⟩
      have : e.symm (a, 0) = a • v := by simp [e, fin2BasisHomeomorph]
      rw [← this, e.apply_symm_apply]
  have hcl_prod :
      closure (Set.Ioi (0 : ℝ) ×ˢ ({0} : Set ℝ)) = Set.Ici (0 : ℝ) ×ˢ ({0} : Set ℝ) := by
    rw [closure_prod_eq, closure_Ioi, closure_singleton]
  have hint_prod : interior (Set.Ioi (0 : ℝ) ×ˢ ({0} : Set ℝ)) = ∅ := by
    rw [interior_prod_eq]
    have h0 : interior ({0} : Set ℝ) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
      obtain ⟨r, hr, hball⟩ := hx
      have hmem : x + r / 2 ∈ Metric.ball x r := by
        rw [Metric.mem_ball, Real.dist_eq, show x + r / 2 - x = r / 2 by ring,
          abs_of_pos (half_pos hr)]
        linarith
      have h1 := Set.mem_singleton_iff.mp (hball hmem)
      have h2 := Set.mem_singleton_iff.mp (hball (Metric.mem_ball_self hr))
      linarith
    rw [h0, Set.prod_empty]
  have hfront_img : e '' frontier (openRay v) = Set.Ici (0 : ℝ) ×ˢ ({0} : Set ℝ) := by
    rw [e.image_frontier, himg, frontier, hcl_prod, hint_prod, Set.sdiff_empty]
  ext x
  rw [mem_closedRay_iff]
  constructor
  · intro hx
    have hmem : e x ∈ Set.Ici (0 : ℝ) ×ˢ ({0} : Set ℝ) := hfront_img ▸ Set.mem_image_of_mem e hx
    obtain ⟨ha, hb⟩ := hmem
    have hb0 : (e x).2 = 0 := Set.mem_singleton_iff.mp hb
    have hrec : x = (e x).1 • v + (e x).2 • w := (e.left_inv x).symm
    rw [hb0, zero_smul, add_zero] at hrec
    exact ⟨(e x).1, ha, hrec⟩
  · rintro ⟨k, hk, rfl⟩
    have hp : e (k • v) = (k, 0) := by
      have : e.symm (k, 0) = k • v := by simp [e, fin2BasisHomeomorph]
      rw [← this, e.apply_symm_apply]
    have hmem : e (k • v) ∈ e '' frontier (openRay v) := by
      rw [hfront_img, hp]
      exact ⟨hk, rfl⟩
    exact (e.injective.mem_set_image).mp hmem

/-- The frontier of an open half-plane `{x | 0 < f ⬝ᵥ x}` (`f ≠ 0`) is `{x | f ⬝ᵥ x = 0}`. -/
theorem frontier_openHalfPlane {f : Fin 2 → ℝ} (hf : f ≠ 0) :
    frontier {x : Fin 2 → ℝ | 0 < f ⬝ᵥ x} = {x : Fin 2 → ℝ | f ⬝ᵥ x = 0} := by
  let u : Fin 2 → ℝ := ![-f 1, f 0]
  have hfu : f ⬝ᵥ u = 0 := by
    rw [dotProduct_fin2_eq]
    simp only [u, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hff : 0 < f ⬝ᵥ f := by
    rw [dotProduct_fin2_eq]
    by_contra h
    push Not at h
    have h0 : f 0 = 0 := by nlinarith [sq_nonneg (f 0), sq_nonneg (f 1)]
    have h1 : f 1 = 0 := by nlinarith [sq_nonneg (f 0), sq_nonneg (f 1)]
    apply hf
    ext i
    fin_cases i <;> simp [h0, h1]
  have hu : u ≠ 0 := by
    intro hu0
    have h0 := congrFun hu0 0
    have h1 := congrFun hu0 1
    simp only [u, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
    apply hf
    ext i
    fin_cases i <;> simp [neg_eq_zero.mp h0, h1]
  have hli : LinearIndependent ℝ ![u, f] :=
    linearIndependent_of_dotProduct_zero_ne hu hfu hff.ne'
  let e := fin2BasisHomeomorph hli
  have hdot_symm : ∀ a b : ℝ, f ⬝ᵥ e.symm (a, b) = b * (f ⬝ᵥ f) := by
    intro a b
    change f ⬝ᵥ (a • u + b • f) = b * (f ⬝ᵥ f)
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hfu, smul_eq_mul, smul_eq_mul,
      mul_zero, zero_add]
  have himg : e '' {x : Fin 2 → ℝ | 0 < f ⬝ᵥ x} = Set.univ ×ˢ Set.Ioi (0 : ℝ) := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨x, hx, hxe⟩
      refine ⟨Set.mem_univ _, ?_⟩
      have h1 : f ⬝ᵥ e.symm (a, b) = b * (f ⬝ᵥ f) := hdot_symm a b
      rw [← hxe, e.symm_apply_apply] at h1
      have hpos : 0 < b * (f ⬝ᵥ f) := h1 ▸ hx
      exact pos_of_mul_pos_left hpos hff.le
    · rintro ⟨_, hb⟩
      refine ⟨e.symm (a, b), ?_, e.apply_symm_apply _⟩
      change 0 < f ⬝ᵥ e.symm (a, b)
      rw [hdot_symm]
      exact mul_pos hb hff
  have hfront_img : e '' frontier {x : Fin 2 → ℝ | 0 < f ⬝ᵥ x} = Set.univ ×ˢ ({0} : Set ℝ) := by
    rw [e.image_frontier, himg, frontier, closure_prod_eq, closure_univ, closure_Ioi,
      interior_prod_eq, interior_univ, isOpen_Ioi.interior_eq]
    ext ⟨a, b⟩
    simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_univ, Set.mem_Ici, Set.mem_Ioi,
      Set.mem_singleton_iff, true_and, not_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩
  ext x
  have hdotx : f ⬝ᵥ x = (e x).2 * (f ⬝ᵥ f) := by
    have h := hdot_symm (e x).1 (e x).2
    rwa [Prod.mk.eta, e.symm_apply_apply] at h
  constructor
  · intro hx
    have hmem : e x ∈ Set.univ ×ˢ ({0} : Set ℝ) := hfront_img ▸ Set.mem_image_of_mem e hx
    have hb0 : (e x).2 = 0 := Set.mem_singleton_iff.mp hmem.2
    change f ⬝ᵥ x = 0
    rw [hdotx, hb0, zero_mul]
  · intro hx
    have h0 : (e x).2 = 0 := (mul_eq_zero.mp (hdotx.symm.trans hx)).resolve_right hff.ne'
    have hmem : e x ∈ e '' frontier {x : Fin 2 → ℝ | 0 < f ⬝ᵥ x} := by
      rw [hfront_img]
      exact ⟨Set.mem_univ _, h0⟩
    exact (e.injective.mem_set_image).mp hmem

/-- The topological frontier of any planar sector `IsSectorBetween S u v` is precisely the union
of its two bounding closed rays `closedRay u ∪ closedRay v`. -/
theorem IsSectorBetween.frontier_eq {S : Set (Fin 2 → ℝ)} {u v : Fin 2 → ℝ}
    (hsec : IsSectorBetween S u v) : frontier S = closedRay u ∪ closedRay v := by
  rcases isSectorBetween_iff.mp hsec with
    ⟨hu, _, _, _, ⟨hli, hopen_sub, hsub_union⟩ | ⟨rfl, f, hf, hfu, rfl⟩⟩
  · let e := fin2BasisHomeomorph hli
    have h1 : Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ⊆ e '' S := by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      refine ⟨a • u + b • v, hopen_sub (mem_openSector_iff.mpr ⟨a, b, ha, hb, rfl⟩), ?_⟩
      have : e.symm (a, b) = a • u + b • v := rfl
      rw [← this, e.apply_symm_apply]
    have h2 : e '' S ⊆ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) := by
      rintro ⟨a, b⟩ ⟨x, hx, hxe⟩
      rw [← hxe]
      rcases hsub_union hx with (hx_sec | hx_u) | hx_v
      · obtain ⟨k₁, k₂, hk₁, hk₂, hxeq⟩ := mem_openSector_iff.mp hx_sec
        have hpair : e x = (k₁, k₂) := by
          have : e.symm (k₁, k₂) = x := hxeq.symm
          rw [← this, e.apply_symm_apply]
        rw [hpair]
        exact ⟨hk₁.le, hk₂.le⟩
      · obtain ⟨k, hk, hxeq⟩ := mem_openRay_iff.mp hx_u
        have hpair : e x = (k, 0) := by
          have : e.symm (k, 0) = x := by simp [e, fin2BasisHomeomorph, hxeq]
          rw [← this, e.apply_symm_apply]
        rw [hpair]
        exact ⟨hk.le, le_rfl⟩
      · obtain ⟨k, hk, hxeq⟩ := mem_openRay_iff.mp hx_v
        have hpair : e x = (0, k) := by
          have : e.symm (0, k) = x := by simp [e, fin2BasisHomeomorph, hxeq]
          rw [← this, e.apply_symm_apply]
        rw [hpair]
        exact ⟨le_rfl, hk.le⟩
    have hcl : closure (e '' S) = Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) := by
      refine le_antisymm ?_ ?_
      · exact closure_minimal h2 (isClosed_Ici.prod isClosed_Ici)
      · rw [← closure_Ioi, ← closure_prod_eq]
        exact closure_mono h1
    have hint : interior (e '' S) = Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
      refine le_antisymm ?_ ?_
      · calc interior (e '' S)
            ⊆ interior (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) := interior_mono h2
          _ = Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
            rw [interior_prod_eq, interior_Ici]
      · exact interior_maximal h1 (isOpen_Ioi.prod isOpen_Ioi)
    have hfront_img : e '' frontier S =
        (Set.Ici (0 : ℝ) ×ˢ ({0} : Set ℝ)) ∪ (({0} : Set ℝ) ×ˢ Set.Ici (0 : ℝ)) := by
      rw [e.image_frontier, frontier, hcl, hint]
      ext ⟨a, b⟩
      simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_Ici, Set.mem_Ioi, Set.mem_union,
        Set.mem_singleton_iff, not_and_or, not_lt]
      constructor
      · rintro ⟨⟨ha, hb⟩, ha0 | hb0⟩
        · exact Or.inr ⟨le_antisymm ha0 ha, hb⟩
        · exact Or.inl ⟨ha, le_antisymm hb0 hb⟩
      · rintro (⟨ha, rfl⟩ | ⟨rfl, hb⟩)
        · exact ⟨⟨ha, le_rfl⟩, Or.inr le_rfl⟩
        · exact ⟨⟨le_rfl, hb⟩, Or.inl le_rfl⟩
    ext x
    constructor
    · intro hx
      have hmem := hfront_img ▸ Set.mem_image_of_mem e hx
      have hrec : x = (e x).1 • u + (e x).2 • v := (e.left_inv x).symm
      rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hb0 : (e x).2 = 0 := Set.mem_singleton_iff.mp hb
        rw [hb0, zero_smul, add_zero] at hrec
        exact Or.inl (mem_closedRay_iff.mpr ⟨(e x).1, ha, hrec⟩)
      · have ha0 : (e x).1 = 0 := Set.mem_singleton_iff.mp ha
        rw [ha0, zero_smul, zero_add] at hrec
        exact Or.inr (mem_closedRay_iff.mpr ⟨(e x).2, hb, hrec⟩)
    · intro hx
      rcases hx with hxu | hxv
      · obtain ⟨k, hk, rfl⟩ := mem_closedRay_iff.mp hxu
        have hp : e (k • u) = (k, 0) := by
          have : e.symm (k, 0) = k • u := by simp [e, fin2BasisHomeomorph]
          rw [← this, e.apply_symm_apply]
        have hmem : e (k • u) ∈ e '' frontier S := by
          rw [hfront_img, hp]
          exact Or.inl ⟨hk, rfl⟩
        exact (e.injective.mem_set_image).mp hmem
      · obtain ⟨k, hk, rfl⟩ := mem_closedRay_iff.mp hxv
        have hp : e (k • v) = (0, k) := by
          have : e.symm (0, k) = k • v := by simp [e, fin2BasisHomeomorph]
          rw [← this, e.apply_symm_apply]
        have hmem : e (k • v) ∈ e '' frontier S := by
          rw [hfront_img, hp]
          exact Or.inr ⟨rfl, hk⟩
        exact (e.injective.mem_set_image).mp hmem
  · rw [frontier_openHalfPlane hf]
    have hff : 0 < f ⬝ᵥ f := by
      rw [dotProduct_fin2_eq]
      by_contra h
      push Not at h
      have h0 : f 0 = 0 := by nlinarith [sq_nonneg (f 0), sq_nonneg (f 1)]
      have h1 : f 1 = 0 := by nlinarith [sq_nonneg (f 0), sq_nonneg (f 1)]
      apply hf
      ext i
      fin_cases i <;> simp [h0, h1]
    have hli : LinearIndependent ℝ ![u, f] :=
      linearIndependent_of_dotProduct_zero_ne hu hfu hff.ne'
    ext x
    constructor
    · intro hx
      obtain ⟨⟨a, b⟩, hab, _⟩ := fin2_basis_decomp hli x
      dsimp only at hab
      have hfx : f ⬝ᵥ x = b * (f ⬝ᵥ f) := by
        rw [hab, dotProduct_add, dotProduct_smul, dotProduct_smul, hfu, smul_eq_mul, smul_eq_mul,
          mul_zero, zero_add]
      have hb0 : b = 0 := (mul_eq_zero.mp (hfx.symm.trans hx)).resolve_right hff.ne'
      rw [hb0, zero_smul, add_zero] at hab
      rcases le_or_gt 0 a with ha | ha
      · exact Or.inl (mem_closedRay_iff.mpr ⟨a, ha, hab⟩)
      · exact Or.inr (mem_closedRay_iff.mpr
          ⟨-a, (neg_pos.mpr ha).le, by rw [hab, neg_smul, smul_neg, neg_neg]⟩)
    · intro hx
      rcases hx with hxu | hxv
      · obtain ⟨k, _, rfl⟩ := mem_closedRay_iff.mp hxu
        change f ⬝ᵥ (k • u) = 0
        rw [dotProduct_smul, hfu, smul_eq_mul, mul_zero]
      · obtain ⟨k, _, rfl⟩ := mem_closedRay_iff.mp hxv
        change f ⬝ᵥ (k • (-u)) = 0
        rw [dotProduct_smul, dotProduct_neg, hfu, neg_zero, smul_eq_mul, mul_zero]

/-! ### Proposition 2 (`prop:2`, `main.tex:150-159`) -/

/-- Proposition 2 (`prop:2`, `main.tex:150-159`): for any two-variable single-guard homogeneous
linear loop `while (B x > 0) { x := A x }`, `homogNT A B` is either empty, an open ray starting
from the origin, or a sector between two distinct rays starting from the origin. -/
theorem prop2_nt_classification (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 2 → ℝ) :
    homogNT A B = ∅ ∨ (∃ v ≠ 0, homogNT A B = openRay v) ∨
      (∃ u v, IsSectorBetween (homogNT A B) u v) := by
  by_cases hne : homogNT A B = ∅
  · exact Or.inl hne
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hBx₀ : 0 < B ⬝ᵥ x₀ := dotProduct_pos_of_mem_homogNT hx₀
  have hB_ne : B ≠ 0 := by
    intro h0
    rw [h0, zero_dotProduct] at hBx₀
    exact lt_irrefl 0 hBx₀
  let e₁ : Fin 2 → ℝ := (B ⬝ᵥ x₀)⁻¹ • x₀
  have he₁_nt : e₁ ∈ homogNT A B := smul_mem_homogNT hx₀ (inv_pos.mpr hBx₀)
  have hBe₁ : B ⬝ᵥ e₁ = 1 := by
    simp only [e₁, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hBx₀.ne']
  let α : Fin 2 → ℝ := ![-B 1, B 0]
  have hBα : B ⬝ᵥ α = 0 := by
    rw [dotProduct_fin2_eq]
    simp only [α, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hα_ne : α ≠ 0 := by
    intro h0
    have ha0 := congrFun h0 0
    have ha1 := congrFun h0 1
    simp only [α, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at ha0 ha1
    apply hB_ne
    ext i
    fin_cases i <;> simp [neg_eq_zero.mp ha0, ha1]
  have hli : LinearIndependent ℝ ![α, e₁] :=
    linearIndependent_of_dotProduct_zero_ne hα_ne hBα (by rw [hBe₁]; exact one_ne_zero)
  let I : Set ℝ := {t : ℝ | t • α + e₁ ∈ homogNT A B}
  have hI_nonempty : I.Nonempty := ⟨0, by simpa [I] using he₁_nt⟩
  have hI_conv : Convex ℝ I := by
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    change (a * t₁ + b * t₂) • α + e₁ ∈ homogNT A B
    have heq : (a * t₁ + b * t₂) • α + e₁ = a • (t₁ • α + e₁) + b • (t₂ • α + e₁) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -e₁ i * hab
    rw [heq]
    exact convex_homogNT A B ht₁ ht₂ ha hb hab
  have hI_ord : I.OrdConnected := hI_conv.ordConnected
  have hmem_iff : ∀ x : Fin 2 → ℝ,
      x ∈ homogNT A B ↔ ∃ k : ℝ, 0 < k ∧ ∃ t ∈ I, x = k • (t • α + e₁) := by
    intro x
    constructor
    · intro hx
      have hBx : 0 < B ⬝ᵥ x := dotProduct_pos_of_mem_homogNT hx
      obtain ⟨⟨c₁, c₂⟩, hx_eq, _⟩ := fin2_basis_decomp hli x
      dsimp only at hx_eq
      have hc₂ : c₂ = B ⬝ᵥ x := by
        have := congrArg (B ⬝ᵥ ·) hx_eq
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hBα, hBe₁, smul_eq_mul,
          smul_eq_mul, mul_zero, zero_add, mul_one] at this
        exact this.symm
      have hx_rew : x = (B ⬝ᵥ x) • ((c₁ / (B ⬝ᵥ x)) • α + e₁) := by
        ext i
        have hi := congrFun hx_eq i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        rw [hi, hc₂]
        field_simp [hBx.ne']
      have ht_mem : c₁ / (B ⬝ᵥ x) ∈ I := by
        change (c₁ / (B ⬝ᵥ x)) • α + e₁ ∈ homogNT A B
        have hinv : (B ⬝ᵥ x)⁻¹ • x = (c₁ / (B ⬝ᵥ x)) • α + e₁ := by
          calc (B ⬝ᵥ x)⁻¹ • x = (B ⬝ᵥ x)⁻¹ • ((B ⬝ᵥ x) • ((c₁ / (B ⬝ᵥ x)) • α + e₁)) := by
                rw [← hx_rew]
            _ = (c₁ / (B ⬝ᵥ x)) • α + e₁ := inv_smul_smul₀ hBx.ne' _
        rw [← hinv]
        exact smul_mem_homogNT hx (inv_pos.mpr hBx)
      exact ⟨B ⬝ᵥ x, hBx, c₁ / (B ⬝ᵥ x), ht_mem, hx_rew⟩
    · rintro ⟨k, hk, t, ht, rfl⟩
      exact smul_mem_homogNT ht hk
  have hline_li : ∀ a b : ℝ, a ≠ b → LinearIndependent ℝ ![a • α + e₁, b • α + e₁] := by
    intro a b hab
    rw [linearIndependent_fin2_iff]
    have hdet_base : det2 α e₁ ≠ 0 := (linearIndependent_fin2_iff α e₁).mp hli
    have hdet_eq : det2 (a • α + e₁) (b • α + e₁) = (a - b) * det2 α e₁ := by
      simp only [det2_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hdet_eq]
    exact mul_ne_zero (sub_ne_zero.mpr hab) hdet_base
  by_cases hbl : BddBelow I <;> by_cases hba : BddAbove I
  · -- Case 1: I is bounded below and above.
    let a : ℝ := sInf I
    let b : ℝ := sSup I
    have hab : a ≤ b := by
      obtain ⟨t₀, ht₀⟩ := hI_nonempty
      exact (csInf_le hbl ht₀).trans (le_csSup hba ht₀)
    rcases eq_or_lt_of_le hab with heq | hlt
    · -- Subcase a = b: I = {a}, so NT = openRay (a • α + e₁).
      refine Or.inr (Or.inl ⟨a • α + e₁, ?_, ?_⟩)
      · intro h0
        have := congrArg (B ⬝ᵥ ·) h0
        rw [dotProduct_add, dotProduct_smul, hBα, hBe₁, smul_eq_mul, mul_zero, zero_add,
          dotProduct_zero] at this
        exact one_ne_zero this
      · ext x
        rw [hmem_iff, mem_openRay_iff]
        constructor
        · rintro ⟨k, hk, t, ht, rfl⟩
          have hta : t = a := le_antisymm (heq ▸ le_csSup hba ht) (csInf_le hbl ht)
          exact ⟨k, hk, by rw [hta]⟩
        · rintro ⟨k, hk, rfl⟩
          obtain ⟨t₀, ht₀⟩ := hI_nonempty
          have ht₀a : t₀ = a := le_antisymm (heq ▸ le_csSup hba ht₀) (csInf_le hbl ht₀)
          exact ⟨k, hk, a, ht₀a ▸ ht₀, rfl⟩
    · -- Subcase a < b: sector between u = a • α + e₁ and v = b • α + e₁.
      let u : Fin 2 → ℝ := a • α + e₁
      let v : Fin 2 → ℝ := b • α + e₁
      have hli_uv : LinearIndependent ℝ ![u, v] := hline_li a b hlt.ne
      have hBu : B ⬝ᵥ u = 1 := by
        simp [u, dotProduct_add, dotProduct_smul, hBα, hBe₁]
      have hBv : B ⬝ᵥ v = 1 := by
        simp [v, dotProduct_add, dotProduct_smul, hBα, hBe₁]
      have hu_ne : u ≠ 0 := by
        intro h0; rw [h0, dotProduct_zero] at hBu; exact one_ne_zero hBu.symm
      have hv_ne : v ≠ 0 := by
        intro h0; rw [h0, dotProduct_zero] at hBv; exact one_ne_zero hBv.symm
      have hdist : ∀ k : ℝ, 0 < k → v ≠ k • u := by
        intro k _ hvk
        have hdet := (linearIndependent_fin2_iff u v).mp hli_uv
        apply hdet
        rw [hvk, det2_eq]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      have hIoo_sub : Set.Ioo a b ⊆ I := by
        intro t ⟨hat, htb⟩
        obtain ⟨t₁, ht₁, ht₁_lt⟩ := exists_lt_of_csInf_lt hI_nonempty hat
        obtain ⟨t₂, ht₂, ht₂_gt⟩ := exists_lt_of_lt_csSup hI_nonempty htb
        exact hI_ord.out ht₁ ht₂ ⟨ht₁_lt.le, ht₂_gt.le⟩
      refine Or.inr (Or.inr ⟨u, v, isSectorBetween_iff.mpr
        ⟨hu_ne, hv_ne, hdist, fun x hx k hk ↦ smul_mem_homogNT hx hk,
          Or.inl ⟨hli_uv, ?_, ?_⟩⟩⟩)
      · intro x hx
        obtain ⟨k₁, k₂, hk₁, hk₂, rfl⟩ := mem_openSector_iff.mp hx
        rw [hmem_iff]
        let t : ℝ := (k₁ * a + k₂ * b) / (k₁ + k₂)
        have hsum_pos : 0 < k₁ + k₂ := add_pos hk₁ hk₂
        have ht_mem : t ∈ I := by
          apply hIoo_sub
          constructor
          · rw [lt_div_iff₀ hsum_pos]; nlinarith
          · rw [div_lt_iff₀ hsum_pos]; nlinarith
        refine ⟨k₁ + k₂, hsum_pos, t, ht_mem, ?_⟩
        simp only [u, v, t, smul_add, smul_smul]
        have h1 : (k₁ + k₂) * ((k₁ * a + k₂ * b) / (k₁ + k₂)) = k₁ * a + k₂ * b :=
          mul_div_cancel₀ _ hsum_pos.ne'
        rw [h1, add_smul, add_smul]
        abel
      · intro x hx
        obtain ⟨k, hk, t, ht, rfl⟩ := (hmem_iff x).mp hx
        have hat : a ≤ t := csInf_le hbl ht
        have htb : t ≤ b := le_csSup hba ht
        let c₁ : ℝ := k * (b - t) / (b - a)
        let c₂ : ℝ := k * (t - a) / (b - a)
        have hba_pos : 0 < b - a := sub_pos.mpr hlt
        have hrepr : k • (t • α + e₁) = c₁ • u + c₂ • v := by
          simp only [u, v, c₁, c₂, smul_add, smul_smul]
          have hαc : k * t = k * (b - t) / (b - a) * a + k * (t - a) / (b - a) * b := by
            field_simp [hba_pos.ne']
            ring
          have hec : k = k * (b - t) / (b - a) + k * (t - a) / (b - a) := by
            field_simp [hba_pos.ne']
            ring
          calc (k * t) • α + k • e₁
              = (k * (b - t) / (b - a) * a + k * (t - a) / (b - a) * b) • α +
                  (k * (b - t) / (b - a) + k * (t - a) / (b - a)) • e₁ := by rw [← hαc, ← hec]
            _ = (k * (b - t) / (b - a) * a) • α + (k * (b - t) / (b - a)) • e₁ +
                  ((k * (t - a) / (b - a) * b) • α + (k * (t - a) / (b - a)) • e₁) := by
                rw [add_smul, add_smul]; abel
        rcases eq_or_lt_of_le hat with rfl | hat_lt
        · exact Or.inl (Or.inr (mem_openRay_iff.mpr ⟨k, hk, rfl⟩))
        · rcases eq_or_lt_of_le htb with rfl | htb_lt
          · exact Or.inr (mem_openRay_iff.mpr ⟨k, hk, rfl⟩)
          · exact Or.inl (Or.inl (mem_openSector_iff.mpr
              ⟨c₁, c₂, div_pos (mul_pos hk (sub_pos.mpr htb_lt)) hba_pos,
                div_pos (mul_pos hk (sub_pos.mpr hat_lt)) hba_pos, hrepr⟩))
  · -- Case 2: BddBelow I ∧ ¬ BddAbove I: sector between u = α and v = (sInf I) • α + e₁.
    let a : ℝ := sInf I
    let u : Fin 2 → ℝ := α
    let v : Fin 2 → ℝ := a • α + e₁
    have hBv : B ⬝ᵥ v = 1 := by
      simp [v, dotProduct_add, dotProduct_smul, hBα, hBe₁]
    have hv_ne : v ≠ 0 := by
      intro h0; rw [h0, dotProduct_zero] at hBv; exact one_ne_zero hBv.symm
    have hli_uv : LinearIndependent ℝ ![u, v] :=
      linearIndependent_of_dotProduct_zero_ne hα_ne hBα (by rw [hBv]; exact one_ne_zero)
    have hdist : ∀ k : ℝ, 0 < k → v ≠ k • u := by
      intro k _ hvk
      have := congrArg (B ⬝ᵥ ·) hvk
      rw [hBv, dotProduct_smul, hBα, smul_eq_mul, mul_zero] at this
      exact one_ne_zero this
    have hIoi_sub : Set.Ioi a ⊆ I := by
      intro t hat
      obtain ⟨t₁, ht₁, ht₁_lt⟩ := exists_lt_of_csInf_lt hI_nonempty hat
      have hnotub : ¬ ∀ x ∈ I, x ≤ t := fun hub ↦ hba ⟨t, hub⟩
      push Not at hnotub
      obtain ⟨t₂, ht₂, ht₂_gt⟩ := hnotub
      exact hI_ord.out ht₁ ht₂ ⟨ht₁_lt.le, ht₂_gt.le⟩
    refine Or.inr (Or.inr ⟨u, v, isSectorBetween_iff.mpr
      ⟨hα_ne, hv_ne, hdist, fun x hx k hk ↦ smul_mem_homogNT hx hk,
        Or.inl ⟨hli_uv, ?_, ?_⟩⟩⟩)
    · intro x hx
      obtain ⟨k₁, k₂, hk₁, hk₂, rfl⟩ := mem_openSector_iff.mp hx
      rw [hmem_iff]
      have ht_mem : a + k₁ / k₂ ∈ I := hIoi_sub (lt_add_of_pos_right a (div_pos hk₁ hk₂))
      refine ⟨k₂, hk₂, a + k₁ / k₂, ht_mem, ?_⟩
      ext i
      simp only [u, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hk₂.ne']
      ring
    · intro x hx
      obtain ⟨k, hk, t, ht, rfl⟩ := (hmem_iff x).mp hx
      have hat : a ≤ t := csInf_le hbl ht
      rcases eq_or_lt_of_le hat with rfl | hat_lt
      · exact Or.inr (mem_openRay_iff.mpr ⟨k, hk, rfl⟩)
      · refine Or.inl (Or.inl (mem_openSector_iff.mpr
          ⟨k * (t - a), k, mul_pos hk (sub_pos.mpr hat_lt), hk, ?_⟩))
        simp only [u, v, smul_add, smul_smul]
        have h1 : k * t = k * (t - a) + k * a := by ring
        rw [h1, add_smul]
        abel
  · -- Case 3: ¬ BddBelow I ∧ BddAbove I: sector between u = -α and v = (sSup I) • α + e₁.
    let b : ℝ := sSup I
    let u : Fin 2 → ℝ := -α
    let v : Fin 2 → ℝ := b • α + e₁
    have hu_ne : u ≠ 0 := neg_ne_zero.mpr hα_ne
    have hBu : B ⬝ᵥ u = 0 := by simp [u, dotProduct_neg, hBα]
    have hBv : B ⬝ᵥ v = 1 := by
      simp [v, dotProduct_add, dotProduct_smul, hBα, hBe₁]
    have hv_ne : v ≠ 0 := by
      intro h0; rw [h0, dotProduct_zero] at hBv; exact one_ne_zero hBv.symm
    have hli_uv : LinearIndependent ℝ ![u, v] :=
      linearIndependent_of_dotProduct_zero_ne hu_ne hBu (by rw [hBv]; exact one_ne_zero)
    have hdist : ∀ k : ℝ, 0 < k → v ≠ k • u := by
      intro k _ hvk
      have := congrArg (B ⬝ᵥ ·) hvk
      rw [hBv, dotProduct_smul, hBu, smul_eq_mul, mul_zero] at this
      exact one_ne_zero this
    have hIio_sub : Set.Iio b ⊆ I := by
      intro t htb
      obtain ⟨t₂, ht₂, ht₂_gt⟩ := exists_lt_of_lt_csSup hI_nonempty htb
      have hnotlb : ¬ ∀ x ∈ I, t ≤ x := fun hlb ↦ hbl ⟨t, hlb⟩
      push Not at hnotlb
      obtain ⟨t₁, ht₁, ht₁_lt⟩ := hnotlb
      exact hI_ord.out ht₁ ht₂ ⟨ht₁_lt.le, ht₂_gt.le⟩
    refine Or.inr (Or.inr ⟨u, v, isSectorBetween_iff.mpr
      ⟨hu_ne, hv_ne, hdist, fun x hx k hk ↦ smul_mem_homogNT hx hk,
        Or.inl ⟨hli_uv, ?_, ?_⟩⟩⟩)
    · intro x hx
      obtain ⟨k₁, k₂, hk₁, hk₂, rfl⟩ := mem_openSector_iff.mp hx
      rw [hmem_iff]
      have ht_mem : b - k₁ / k₂ ∈ I := hIio_sub (sub_lt_self b (div_pos hk₁ hk₂))
      refine ⟨k₂, hk₂, b - k₁ / k₂, ht_mem, ?_⟩
      ext i
      simp only [u, v, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      field_simp [hk₂.ne']
      ring
    · intro x hx
      obtain ⟨k, hk, t, ht, rfl⟩ := (hmem_iff x).mp hx
      have htb : t ≤ b := le_csSup hba ht
      rcases eq_or_lt_of_le htb with rfl | htb_lt
      · exact Or.inr (mem_openRay_iff.mpr ⟨k, hk, rfl⟩)
      · refine Or.inl (Or.inl (mem_openSector_iff.mpr
          ⟨k * (b - t), k, mul_pos hk (sub_pos.mpr htb_lt), hk, ?_⟩))
        simp only [u, v, smul_neg, smul_add, smul_smul]
        have h1 : k * t = k * b - k * (b - t) := by ring
        rw [h1, sub_smul]
        abel
  · -- Case 4: ¬ BddBelow I ∧ ¬ BddAbove I: I = Set.univ, so NT = {x | 0 < B ⬝ᵥ x}.
    have hI_univ : ∀ t : ℝ, t ∈ I := by
      intro t
      have hnotlb : ¬ ∀ x ∈ I, t ≤ x := fun hlb ↦ hbl ⟨t, hlb⟩
      have hnotub : ¬ ∀ x ∈ I, x ≤ t := fun hub ↦ hba ⟨t, hub⟩
      push Not at hnotlb hnotub
      obtain ⟨t₁, ht₁, ht₁_lt⟩ := hnotlb
      obtain ⟨t₂, ht₂, ht₂_gt⟩ := hnotub
      exact hI_ord.out ht₁ ht₂ ⟨ht₁_lt.le, ht₂_gt.le⟩
    have hNT_eq : homogNT A B = {x : Fin 2 → ℝ | 0 < B ⬝ᵥ x} := by
      ext x
      constructor
      · exact dotProduct_pos_of_mem_homogNT
      · intro hBx
        rw [Set.mem_ofPred_eq] at hBx
        obtain ⟨⟨c₁, c₂⟩, hx_eq, _⟩ := fin2_basis_decomp hli x
        dsimp only at hx_eq
        have hc₂ : c₂ = B ⬝ᵥ x := by
          have := congrArg (B ⬝ᵥ ·) hx_eq
          rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hBα, hBe₁, smul_eq_mul,
            smul_eq_mul, mul_zero, zero_add, mul_one] at this
          exact this.symm
        have hx_rew : x = (B ⬝ᵥ x) • ((c₁ / (B ⬝ᵥ x)) • α + e₁) := by
          ext i
          have hi := congrFun hx_eq i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
          rw [hi, hc₂]
          field_simp [hBx.ne']
        exact (hmem_iff x).mpr ⟨B ⬝ᵥ x, hBx, c₁ / (B ⬝ᵥ x), hI_univ _, hx_rew⟩
    refine Or.inr (Or.inr ⟨α, -α, isSectorBetween_iff.mpr
      ⟨hα_ne, neg_ne_zero.mpr hα_ne, ?_,
        fun x hx k hk ↦ smul_mem_homogNT hx hk, Or.inr ⟨rfl, B, hB_ne, hBα, hNT_eq⟩⟩⟩)
    intro k hk hneg
    have h0 : (k + 1) • α = 0 := by
      rw [add_smul, one_smul]
      linear_combination -hneg
    have hne0 : k + 1 ≠ 0 := by linarith
    exact hα_ne ((smul_eq_zero.mp h0).resolve_left hne0)

/-! ### Lemmas 1–3 (`le:1`, `le:2`, `le:3`, `main.tex:193-294`) -/

/-- Lemma 1 (`le:1`, `main.tex:193-202`): if `x ∈ ∂NT` and `B ⬝ᵥ x ≠ 0`, then `A *ᵥ x ∈ ∂NT`. -/
theorem lemma1_frontier_mulVec (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 2 → ℝ) {x : Fin 2 → ℝ}
    (hx : x ∈ frontier (homogNT A B)) (hBx : B ⬝ᵥ x ≠ 0) :
    A *ᵥ x ∈ frontier (homogNT A B) := by
  have hnonneg : 0 ≤ B ⬝ᵥ x := by
    have hsub : homogNT A B ⊆ {y : Fin 2 → ℝ | 0 ≤ B ⬝ᵥ y} :=
      fun y hy ↦ (dotProduct_pos_of_mem_homogNT hy).le
    have hcl : IsClosed {y : Fin 2 → ℝ | 0 ≤ B ⬝ᵥ y} :=
      isClosed_le continuous_const (continuous_dotProduct_fin2 B)
    exact closure_minimal hsub hcl hx.1
  have hpos : 0 < B ⬝ᵥ x := lt_of_le_of_ne hnonneg hBx.symm
  rw [frontier_eq_closure_inter_closure] at hx ⊢
  let U : Set (Fin 2 → ℝ) := {y | 0 < B ⬝ᵥ y}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_dotProduct_fin2 B)
  have hcontA : Continuous (fun y : Fin 2 → ℝ ↦ A *ᵥ y) := continuous_mulVec_fin2 A
  refine ⟨?_, ?_⟩
  · rw [mem_closure_iff]
    intro V hV hAxV
    have hW_open : IsOpen (U ∩ (fun y ↦ A *ᵥ y) ⁻¹' V) := hU_open.inter (hV.preimage hcontA)
    have hxW : x ∈ U ∩ (fun y ↦ A *ᵥ y) ⁻¹' V := ⟨hpos, hAxV⟩
    obtain ⟨y, ⟨_, hyV⟩, hyNT⟩ := (mem_closure_iff.mp hx.1) _ hW_open hxW
    exact ⟨A *ᵥ y, hyV, mulVec_mem_homogNT hyNT⟩
  · rw [mem_closure_iff]
    intro V hV hAxV
    have hW_open : IsOpen (U ∩ (fun y ↦ A *ᵥ y) ⁻¹' V) := hU_open.inter (hV.preimage hcontA)
    have hxW : x ∈ U ∩ (fun y ↦ A *ᵥ y) ⁻¹' V := ⟨hpos, hAxV⟩
    obtain ⟨z, ⟨hzU, hzV⟩, hzNot⟩ := (mem_closure_iff.mp hx.2) _ hW_open hxW
    refine ⟨A *ᵥ z, hzV, fun hAzNT ↦ hzNot ?_⟩
    exact mem_homogNT_iff_pos_and_mulVec.mpr ⟨hzU, hAzNT⟩

private lemma not_sq_eq_zero_of_homogNT_ne_empty {A : Matrix (Fin 2) (Fin 2) ℝ} {B : Fin 2 → ℝ}
    (hne : homogNT A B ≠ ∅) (hsq : A ^ 2 = 0) : False := by
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have h2 := (mem_homogNT_iff.mp hx) 2
  rw [hsq, zero_mulVec, dotProduct_zero] at h2
  exact lt_irrefl 0 h2

private lemma openSector_mem_closure_left {y w : Fin 2 → ℝ} {S : Set (Fin 2 → ℝ)}
    (hsub : openSector y w ⊆ S) : y ∈ closure S := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let M : ℝ := max (|w 0|) (|w 1|) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ max (|w 0|) (|w 1|) := le_trans (abs_nonneg (w 0)) (le_max_left _ _)
    linarith
  let δ : ℝ := ε / (2 * M)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  refine ⟨y + δ • w, hsub (mem_openSector_iff.mpr ⟨1, δ, zero_lt_one, hδ_pos, by simp⟩), ?_⟩
  rw [dist_pi_lt_iff hε]
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.dist_eq, sub_add_cancel_left, abs_neg,
    abs_mul, abs_of_pos hδ_pos]
  have hwi : |w i| ≤ M := by
    fin_cases i
    · change |w 0| ≤ M
      have : |w 0| ≤ max (|w 0|) (|w 1|) := le_max_left _ _
      linarith
    · change |w 1| ≤ M
      have : |w 1| ≤ max (|w 0|) (|w 1|) := le_max_right _ _
      linarith
  calc δ * |w i| ≤ δ * M := mul_le_mul_of_nonneg_left hwi hδ_pos.le
    _ = ε / 2 := by
      simp only [δ]
      field_simp [hM_pos.ne']
    _ < ε := half_lt_self hε

/-- Lemma 2 (`le:2`, `main.tex:213-267`): if `NT` is neither empty nor a ray,
`∂NT ∩ {x | B ⬝ᵥ x = 0} = {0}`, `B ⬝ᵥ y = 0`, and `0 < B ⬝ᵥ (A *ᵥ y)`, then `A *ᵥ y ∈ NT`. -/
theorem lemma2_mulVec_mem_nt (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 2 → ℝ)
    (hne : homogNT A B ≠ ∅) (hnotray : ∀ v ≠ 0, homogNT A B ≠ openRay v)
    (hfront : frontier (homogNT A B) ∩ {x : Fin 2 → ℝ | B ⬝ᵥ x = 0} = {0})
    {y : Fin 2 → ℝ} (hBy : B ⬝ᵥ y = 0) (hBAy : 0 < B ⬝ᵥ (A *ᵥ y)) :
    A *ᵥ y ∈ homogNT A B := by
  rcases prop2_nt_classification A B with h0 | ⟨w, hw, hray⟩ | ⟨z, v, hsec⟩
  · exact absurd h0 hne
  · exact absurd hray (hnotray w hw)
  have hfront_eq : frontier (homogNT A B) = closedRay z ∪ closedRay v := hsec.frontier_eq
  have hsec' := isSectorBetween_iff.mp hsec
  have hz_ne : z ≠ 0 := hsec'.1
  have hv_ne : v ≠ 0 := hsec'.2.1
  have hnonneg_cl : ∀ w ∈ closure (homogNT A B), 0 ≤ B ⬝ᵥ w := by
    intro w hw
    have hsub : homogNT A B ⊆ {u : Fin 2 → ℝ | 0 ≤ B ⬝ᵥ u} :=
      fun u hu ↦ (dotProduct_pos_of_mem_homogNT hu).le
    exact closure_minimal hsub (isClosed_le continuous_const (continuous_dotProduct_fin2 B)) hw
  have hz_front : z ∈ frontier (homogNT A B) := hfront_eq ▸ Or.inl (self_mem_closedRay z)
  have hv_front : v ∈ frontier (homogNT A B) := hfront_eq ▸ Or.inr (self_mem_closedRay v)
  have hBz : 0 < B ⬝ᵥ z := by
    refine lt_of_le_of_ne (hnonneg_cl z hz_front.1) fun h0 ↦ hz_ne ?_
    have hmem : z ∈ frontier (homogNT A B) ∩ {x : Fin 2 → ℝ | B ⬝ᵥ x = 0} := ⟨hz_front, h0.symm⟩
    rw [hfront] at hmem
    exact Set.mem_singleton_iff.mp hmem
  have hBv : 0 < B ⬝ᵥ v := by
    refine lt_of_le_of_ne (hnonneg_cl v hv_front.1) fun h0 ↦ hv_ne ?_
    have hmem : v ∈ frontier (homogNT A B) ∩ {x : Fin 2 → ℝ | B ⬝ᵥ x = 0} := ⟨hv_front, h0.symm⟩
    rw [hfront] at hmem
    exact Set.mem_singleton_iff.mp hmem
  have hli : LinearIndependent ℝ ![z, v] := by
    rcases hsec'.2.2.2.2 with ⟨hli, _, _⟩ | ⟨rfl, _, _, _, _⟩
    · exact hli
    · rw [dotProduct_neg] at hBv
      linarith
  obtain ⟨⟨t₁, t₂⟩, hy_eq, _⟩ := fin2_basis_decomp hli y
  dsimp only at hy_eq
  have hAz : A *ᵥ z ∈ closedRay z ∪ closedRay v :=
    hfront_eq ▸ lemma1_frontier_mulVec A B hz_front hBz.ne'
  have hAv : A *ᵥ v ∈ closedRay z ∪ closedRay v :=
    hfront_eq ▸ lemma1_frontier_mulVec A B hv_front hBv.ne'
  have hpow_nilp : ∀ (h1 : A *ᵥ (A *ᵥ z) = 0) (h2 : A *ᵥ (A *ᵥ v) = 0), False := by
    intro h1 h2
    apply not_sq_eq_zero_of_homogNT_ne_empty hne
    have hzero : ∀ x : Fin 2 → ℝ, (A ^ 2) *ᵥ x = 0 := by
      intro x
      obtain ⟨⟨a, b⟩, hx_eq, _⟩ := fin2_basis_decomp hli x
      dsimp only at hx_eq
      rw [hx_eq, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, mulVec_smul, mulVec_add, mulVec_smul,
        mulVec_smul, h1, h2, smul_zero, smul_zero, add_zero]
    ext i j
    have hj := congrFun (hzero (Pi.single j 1)) i
    simpa [mulVec_single] using hj
  rcases hAz with hAz_z | hAz_v <;> rcases hAv with hAv_z | hAv_v
  · -- Case (1): A *ᵥ z = k₁ • z and A *ᵥ v = k₂ • z.
    obtain ⟨k₁, hk₁, hAz_eq⟩ := mem_closedRay_iff.mp hAz_z
    obtain ⟨k₂, hk₂, hAv_eq⟩ := mem_closedRay_iff.mp hAv_z
    have hk₁_pos : 0 < k₁ := by
      rcases eq_or_lt_of_le hk₁ with rfl | hpos
      · exfalso
        apply hpow_nilp
        · rw [hAz_eq, zero_smul, mulVec_zero]
        · rw [hAv_eq, mulVec_smul, hAz_eq, zero_smul, smul_zero]
      · exact hpos
    have hAy_eq : A *ᵥ y = (t₁ * k₁ + t₂ * k₂) • z := by
      rw [hy_eq, mulVec_add, mulVec_smul, mulVec_smul, hAz_eq, hAv_eq, smul_smul, smul_smul,
        ← add_smul]
    have hpow_z : ∀ n : ℕ, (A ^ n) *ᵥ z = k₁ ^ n • z := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← mulVec_mulVec, hAz_eq, mulVec_smul, ih, smul_smul, pow_succ']
    rw [mem_homogNT_iff]
    intro n
    rw [hAy_eq, mulVec_smul, hpow_z n, smul_smul, dotProduct_smul, smul_eq_mul]
    have hcoeff_pos : 0 < (t₁ * k₁ + t₂ * k₂) * (B ⬝ᵥ z) := by
      rw [hAy_eq, dotProduct_smul, smul_eq_mul] at hBAy
      exact hBAy
    nlinarith [pow_pos hk₁_pos n]
  · -- Case (2): A *ᵥ z = k₁ • z and A *ᵥ v = k₂ • v.
    obtain ⟨k₁, hk₁, hAz_eq⟩ := mem_closedRay_iff.mp hAz_z
    obtain ⟨k₂, hk₂, hAv_eq⟩ := mem_closedRay_iff.mp hAv_v
    have hpow_z : ∀ n : ℕ, (A ^ n) *ᵥ z = k₁ ^ n • z := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← mulVec_mulVec, hAz_eq, mulVec_smul, ih, smul_smul, pow_succ']
    have hpow_v : ∀ n : ℕ, (A ^ n) *ᵥ v = k₂ ^ n • v := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← mulVec_mulVec, hAv_eq, mulVec_smul, ih, smul_smul, pow_succ']
    have hsum0 : t₁ * (B ⬝ᵥ z) + t₂ * (B ⬝ᵥ v) = 0 := by
      have h := hBy
      rw [hy_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
      exact h
    have hAy_eq : A *ᵥ y = (t₁ * k₁) • z + (t₂ * k₂) • v := by
      rw [hy_eq, mulVec_add, mulVec_smul, mulVec_smul, hAz_eq, hAv_eq, smul_smul, smul_smul]
    have hBAy_eq : B ⬝ᵥ (A *ᵥ y) = (t₁ * (B ⬝ᵥ z)) * (k₁ - k₂) := by
      rw [hAy_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      linear_combination k₂ * hsum0
    rw [mem_homogNT_iff]
    intro n
    have hAn : B ⬝ᵥ ((A ^ n) *ᵥ (A *ᵥ y)) = (t₁ * (B ⬝ᵥ z)) * (k₁ ^ (n + 1) - k₂ ^ (n + 1)) := by
      rw [hAy_eq, mulVec_add, mulVec_smul, mulVec_smul, hpow_z n, hpow_v n, smul_smul, smul_smul,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, pow_succ,
        pow_succ]
      linear_combination (k₂ ^ n * k₂) * hsum0
    rw [hAn]
    have hprod_pos : 0 < (t₁ * (B ⬝ᵥ z)) * (k₁ - k₂) := hBAy_eq ▸ hBAy
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hprod_pos.ne') with hneg | hpos
    · have hk12 : k₁ < k₂ := by nlinarith
      have hpow_lt : k₁ ^ (n + 1) < k₂ ^ (n + 1) :=
        pow_lt_pow_left₀ hk12 hk₁ (Nat.succ_ne_zero n)
      exact mul_pos_of_neg_of_neg hneg (sub_neg.mpr hpow_lt)
    · have hk21 : k₂ < k₁ := by nlinarith
      have hpow_lt : k₂ ^ (n + 1) < k₁ ^ (n + 1) :=
        pow_lt_pow_left₀ hk21 hk₂ (Nat.succ_ne_zero n)
      exact mul_pos hpos (sub_pos.mpr hpow_lt)
  · -- Case (3): A *ᵥ z = k₁ • v and A *ᵥ v = k₂ • z (impossible).
    exfalso
    obtain ⟨k₁, hk₁, hAz_eq⟩ := mem_closedRay_iff.mp hAz_v
    obtain ⟨k₂, hk₂, hAv_eq⟩ := mem_closedRay_iff.mp hAv_z
    have hk₁_pos : 0 < k₁ := by
      rcases eq_or_lt_of_le hk₁ with rfl | hpos
      · exfalso
        apply hpow_nilp
        · rw [hAz_eq, zero_smul, mulVec_zero]
        · rw [hAv_eq, mulVec_smul, hAz_eq, zero_smul, smul_zero]
      · exact hpos
    have hk₂_pos : 0 < k₂ := by
      rcases eq_or_lt_of_le hk₂ with rfl | hpos
      · exfalso
        apply hpow_nilp
        · rw [hAz_eq, mulVec_smul, hAv_eq, zero_smul, smul_zero]
        · rw [hAv_eq, zero_smul, mulVec_zero]
      · exact hpos
    have hA2y : A *ᵥ (A *ᵥ y) = (k₁ * k₂) • y := by
      rw [hy_eq, mulVec_add, mulVec_smul, mulVec_smul, hAz_eq, hAv_eq, mulVec_add, mulVec_smul,
        mulVec_smul, mulVec_smul, mulVec_smul, hAv_eq, hAz_eq, smul_add]
      simp only [smul_smul]
      have h1 : t₁ * (k₁ * k₂) = k₁ * k₂ * t₁ := by ring
      have h2 : t₂ * (k₂ * k₁) = k₁ * k₂ * t₂ := by ring
      rw [h1, h2]
    have hS_inv : ∀ w ∈ openSector y (A *ᵥ y), A *ᵥ w ∈ openSector y (A *ᵥ y) := by
      intro w hw
      obtain ⟨r₁, r₂, hr₁, hr₂, rfl⟩ := mem_openSector_iff.mp hw
      refine mem_openSector_iff.mpr ⟨r₂ * (k₁ * k₂), r₁, mul_pos hr₂ (mul_pos hk₁_pos hk₂_pos),
        hr₁, ?_⟩
      rw [mulVec_add, mulVec_smul, mulVec_smul, hA2y, smul_smul, add_comm]
    have hS_pos : ∀ w ∈ openSector y (A *ᵥ y), 0 < B ⬝ᵥ w := by
      intro w hw
      obtain ⟨r₁, r₂, _, hr₂, rfl⟩ := mem_openSector_iff.mp hw
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hBy, smul_eq_mul, smul_eq_mul,
        mul_zero, zero_add]
      exact mul_pos hr₂ hBAy
    have hS_sub : openSector y (A *ᵥ y) ⊆ homogNT A B := by
      intro w hw
      rw [mem_homogNT_iff]
      intro n
      have hpow : (A ^ n) *ᵥ w ∈ openSector y (A *ᵥ y) := by
        induction n generalizing w with
        | zero => simpa using hw
        | succ n ih =>
          rw [pow_succ, ← mulVec_mulVec]
          exact ih (hS_inv w hw)
      exact hS_pos _ hpow
    have hy_cl : y ∈ closure (homogNT A B) := openSector_mem_closure_left hS_sub
    have hy_not_int : y ∉ interior (homogNT A B) := fun h_int ↦
      (dotProduct_pos_of_mem_homogNT (interior_subset h_int)).ne' hBy
    have hy_mem : y ∈ frontier (homogNT A B) ∩ {x : Fin 2 → ℝ | B ⬝ᵥ x = 0} :=
      ⟨⟨hy_cl, hy_not_int⟩, hBy⟩
    rw [hfront] at hy_mem
    have hy0 : y = 0 := Set.mem_singleton_iff.mp hy_mem
    rw [hy0, mulVec_zero, dotProduct_zero] at hBAy
    exact lt_irrefl 0 hBAy
  · -- Case (4): A *ᵥ z = k₁ • v and A *ᵥ v = k₂ • v.
    obtain ⟨k₁, hk₁, hAz_eq⟩ := mem_closedRay_iff.mp hAz_v
    obtain ⟨k₂, hk₂, hAv_eq⟩ := mem_closedRay_iff.mp hAv_v
    have hk₂_pos : 0 < k₂ := by
      rcases eq_or_lt_of_le hk₂ with rfl | hpos
      · exfalso
        apply hpow_nilp
        · rw [hAz_eq, mulVec_smul, hAv_eq, zero_smul, smul_zero]
        · rw [hAv_eq, zero_smul, mulVec_zero]
      · exact hpos
    have hAy_eq : A *ᵥ y = (t₁ * k₁ + t₂ * k₂) • v := by
      rw [hy_eq, mulVec_add, mulVec_smul, mulVec_smul, hAz_eq, hAv_eq, smul_smul, smul_smul,
        ← add_smul]
    have hpow_v : ∀ n : ℕ, (A ^ n) *ᵥ v = k₂ ^ n • v := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← mulVec_mulVec, hAv_eq, mulVec_smul, ih, smul_smul, pow_succ']
    rw [mem_homogNT_iff]
    intro n
    rw [hAy_eq, mulVec_smul, hpow_v n, smul_smul, dotProduct_smul, smul_eq_mul]
    have hcoeff_pos : 0 < (t₁ * k₁ + t₂ * k₂) * (B ⬝ᵥ v) := by
      rw [hAy_eq, dotProduct_smul, smul_eq_mul] at hBAy
      exact hBAy
    nlinarith [pow_pos hk₂_pos n]

/-- Lemma 3 (`le:3`, `main.tex:277-294`): if `∂NT` is composed of two distinct rays `closedRay u`
and `closedRay v`, then either `closedRay u` or `closedRay v` lies on `{x | B ⬝ᵥ x = 0}`. -/
theorem lemma3_frontier_ray_on_guard (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 2 → ℝ)
    {u v : Fin 2 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hdistinct : ∀ k : ℝ, 0 < k → v ≠ k • u)
    (hfront : frontier (homogNT A B) = closedRay u ∪ closedRay v) :
    B ⬝ᵥ u = 0 ∨ B ⬝ᵥ v = 0 := by
  have hne : homogNT A B ≠ ∅ := by
    intro h0
    rw [h0, frontier_empty] at hfront
    have : u ∈ (∅ : Set (Fin 2 → ℝ)) := hfront ▸ Or.inl (self_mem_closedRay u)
    exact this
  have hnotray : ∀ w ≠ 0, homogNT A B ≠ openRay w := by
    intro w hw hray
    rw [hray, frontier_openRay hw] at hfront
    have hu_mem : u ∈ closedRay w := hfront ▸ Or.inl (self_mem_closedRay u)
    have hv_mem : v ∈ closedRay w := hfront ▸ Or.inr (self_mem_closedRay v)
    obtain ⟨c₁, hc₁, hu_eq⟩ := mem_closedRay_iff.mp hu_mem
    obtain ⟨c₂, hc₂, hv_eq⟩ := mem_closedRay_iff.mp hv_mem
    have hc₁_pos : 0 < c₁ := lt_of_le_of_ne hc₁ fun h0 ↦ hu (by rw [hu_eq, ← h0, zero_smul])
    have hc₂_pos : 0 < c₂ := lt_of_le_of_ne hc₂ fun h0 ↦ hv (by rw [hv_eq, ← h0, zero_smul])
    refine hdistinct (c₂ / c₁) (div_pos hc₂_pos hc₁_pos) ?_
    rw [hu_eq, hv_eq, smul_smul, div_mul_cancel₀ _ hc₁_pos.ne']
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hBz : 0 < B ⬝ᵥ z := dotProduct_pos_of_mem_homogNT hz
  have hB_ne : B ≠ 0 := by
    intro h0; rw [h0, zero_dotProduct] at hBz; exact lt_irrefl 0 hBz
  by_contra hneither
  push Not at hneither
  obtain ⟨hBu_ne, hBv_ne⟩ := hneither
  have hfront_inter : frontier (homogNT A B) ∩ {x : Fin 2 → ℝ | B ⬝ᵥ x = 0} = {0} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, hfront]
    constructor
    · rintro ⟨hxu | hxv, hBx⟩
      · obtain ⟨k, _, rfl⟩ := mem_closedRay_iff.mp hxu
        rw [dotProduct_smul, smul_eq_mul] at hBx
        have hk0 : k = 0 := (mul_eq_zero.mp hBx).resolve_right hBu_ne
        rw [hk0, zero_smul]
      · obtain ⟨k, _, rfl⟩ := mem_closedRay_iff.mp hxv
        rw [dotProduct_smul, smul_eq_mul] at hBx
        have hk0 : k = 0 := (mul_eq_zero.mp hBx).resolve_right hBv_ne
        rw [hk0, zero_smul]
    · rintro rfl
      exact ⟨Or.inl (zero_mem_closedRay u), dotProduct_zero B⟩
  let y₀ : Fin 2 → ℝ := ![-B 1, B 0]
  have hy₀_ne : y₀ ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    have h01 := congrFun h0 1
    simp only [y₀, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
      at h00 h01
    apply hB_ne
    ext i
    fin_cases i <;> simp [neg_eq_zero.mp h00, h01]
  have hBy₀ : B ⬝ᵥ y₀ = 0 := by
    rw [dotProduct_fin2_eq]
    simp only [y₀, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hex_y : ∃ y : Fin 2 → ℝ, y ≠ 0 ∧ B ⬝ᵥ y = 0 ∧ 0 ≤ B ⬝ᵥ (A *ᵥ y) := by
    rcases le_or_gt 0 (B ⬝ᵥ (A *ᵥ y₀)) with hge | hlt
    · exact ⟨y₀, hy₀_ne, hBy₀, hge⟩
    · refine ⟨-y₀, neg_ne_zero.mpr hy₀_ne, by rw [dotProduct_neg, hBy₀, neg_zero], ?_⟩
      rw [mulVec_neg, dotProduct_neg]
      linarith
  obtain ⟨y, hy_ne, hBy, hBAy_nonneg⟩ := hex_y
  rcases eq_or_lt_of_le hBAy_nonneg with hBAy_zero | hBAy_pos
  · -- Subcase B ⬝ᵥ (A *ᵥ y) = 0: NT = {x | 0 < B ⬝ᵥ x}, so ∂NT = {x | B ⬝ᵥ x = 0}.
    have hli : LinearIndependent ℝ ![y, z] :=
      linearIndependent_of_dotProduct_zero_ne hy_ne hBy hBz.ne'
    obtain ⟨⟨h₂, h₁⟩, hAy_eq, _⟩ := fin2_basis_decomp hli (A *ᵥ y)
    dsimp only at hAy_eq
    have hh₁ : h₁ = 0 := by
      have := congrArg (B ⬝ᵥ ·) hAy_eq
      rw [← hBAy_zero, dotProduct_add, dotProduct_smul, dotProduct_smul, hBy, smul_eq_mul,
        smul_eq_mul, mul_zero, zero_add] at this
      exact (mul_eq_zero.mp this.symm).resolve_right hBz.ne'
    rw [hh₁, zero_smul, add_zero] at hAy_eq
    have hpow_y : ∀ n : ℕ, (A ^ n) *ᵥ y = h₂ ^ n • y := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← mulVec_mulVec, hAy_eq, mulVec_smul, ih, smul_smul, pow_succ']
    have hNT_half : homogNT A B = {x : Fin 2 → ℝ | 0 < B ⬝ᵥ x} := by
      ext x
      constructor
      · exact dotProduct_pos_of_mem_homogNT
      · intro hBx
        rw [Set.mem_ofPred_eq] at hBx
        obtain ⟨⟨k₂, k₁⟩, hx_eq, _⟩ := fin2_basis_decomp hli x
        dsimp only at hx_eq
        have hk₁ : 0 < k₁ := by
          rw [hx_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, hBy, smul_eq_mul,
            smul_eq_mul, mul_zero, zero_add] at hBx
          exact pos_of_mul_pos_left hBx hBz.le
        rw [mem_homogNT_iff]
        intro n
        rw [hx_eq, mulVec_add, mulVec_smul, mulVec_smul, hpow_y n, smul_smul, dotProduct_add,
          dotProduct_smul, dotProduct_smul, hBy, smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
        exact mul_pos hk₁ ((mem_homogNT_iff.mp hz) n)
    have hy_front : y ∈ frontier (homogNT A B) := by
      rw [hNT_half, frontier_openHalfPlane hB_ne]
      exact hBy
    have hy_mem : y ∈ frontier (homogNT A B) ∩ {x : Fin 2 → ℝ | B ⬝ᵥ x = 0} := ⟨hy_front, hBy⟩
    rw [hfront_inter] at hy_mem
    exact hy_ne (Set.mem_singleton_iff.mp hy_mem)
  · -- Subcase 0 < B ⬝ᵥ (A *ᵥ y): by Lemma 2, A *ᵥ y ∈ NT, so openSector y (A *ᵥ y) ⊆ NT.
    have hAy_nt : A *ᵥ y ∈ homogNT A B :=
      lemma2_mulVec_mem_nt A B hne hnotray hfront_inter hBy hBAy_pos
    have hS_sub : openSector y (A *ᵥ y) ⊆ homogNT A B := by
      intro w hw
      obtain ⟨k₁, k₂, hk₁, hk₂, rfl⟩ := mem_openSector_iff.mp hw
      rw [mem_homogNT_iff]
      intro n
      cases n with
      | zero =>
        simp only [pow_zero, one_mulVec, dotProduct_add, dotProduct_smul, hBy, smul_eq_mul,
          mul_zero, zero_add]
        exact mul_pos hk₂ hBAy_pos
      | succ n =>
        rw [mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, pow_succ, ← mulVec_mulVec]
        exact add_pos (mul_pos hk₁ ((mem_homogNT_iff.mp hAy_nt) n))
          (mul_pos hk₂ ((mem_homogNT_iff.mp hAy_nt) (n + 1)))
    have hy_cl : y ∈ closure (homogNT A B) := openSector_mem_closure_left hS_sub
    have hy_not_int : y ∉ interior (homogNT A B) := fun h_int ↦
      (dotProduct_pos_of_mem_homogNT (interior_subset h_int)).ne' hBy
    have hy_mem : y ∈ frontier (homogNT A B) ∩ {x : Fin 2 → ℝ | B ⬝ᵥ x = 0} :=
      ⟨⟨hy_cl, hy_not_int⟩, hBy⟩
    rw [hfront_inter] at hy_mem
    exact hy_ne (Set.mem_singleton_iff.mp hy_mem)

end Papers.arxiv_1206_0232
