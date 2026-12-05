module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaofei Qi, Jinchuan Hou, "Strong skew
   commutativity preserving maps on von Neumann algebras", arXiv:1204.1841,
   https://arxiv.org/abs/1204.1841, DOI: https://doi.org/10.1016/j.jmaa.2012.07.036. Original
   paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1204_1841.Defs
public import PaperLib.Analysis.VonNeumannAlgebra.CentralCarrier

import Mathlib.Tactic.Abel

/-!
# Strong Skew Commutativity Preserving Maps on Von Neumann Algebras

Formalization of Section 3 of Qi and Hou, "Strong skew commutativity preserving maps on von
Neumann algebras" (`arXiv:1204.1841`): surjective strong skew commutativity preserving (SSCP) maps
on a von Neumann algebra `M : VonNeumannAlgebra H` without Type `I₁` central summands have the
exact form `φ a = z * a` for a central self-adjoint involution `z ∈ Z_S(M)` with `z ^ 2 = 1`.

## Main declarations

* `Papers.arxiv_1204_1841.mem_centralSelfAdjoint_vonNeumannAlgebra_iff`: equivalence between
  `z ∈ centralSelfAdjoint M` and `(z : H →L[ℂ] H) ∈ M.center ∧ IsSelfAdjoint z`.
* `Papers.arxiv_1204_1841.exists_coreFree_centralCarrier_eq`,
  `Papers.arxiv_1204_1841.exists_coreFree_centralCarrier_one`: Miers's core-free projection
  existence lemma (Lemma 3.2).
* `Papers.arxiv_1204_1841.mem_center_of_commute_offDiag`: Miers's off-diagonal commutant
  lemma (Lemma 3.3).
* `Papers.arxiv_1204_1841.isCentralStarProjection_of_proj_mul_one_sub_eq_zero`: corner
  annihilation criterion for centrality (Claim).
* `Papers.arxiv_1204_1841.eq_zero_of_mem_center_mul_proj_mul_one_sub_eq_zero`: central
  annihilation lemma for core-free projections of carrier `1` (Lemma 3.4).
* `Papers.arxiv_1204_1841.isStrongSkewCommPreserving_of_eq_centralSelfAdjoint_mul`,
  `Papers.arxiv_1204_1841.isStrongSkewCommPreserving_iff_exists_centralSelfAdjoint_sq_one`,
  `Papers.arxiv_1204_1841.isStrongSkewCommPreserving_iff_exists_mem_center_selfAdjoint_sq_one`:
  characterization of surjective SSCP maps on von Neumann algebras without Type `I₁` central
  summands (Theorem 3.1).
* `Papers.arxiv_1204_1841.positive_witness_top_euclideanSpace_two`,
  `Papers.arxiv_1204_1841.sharpness_coreFree_diagVonNeumannAlgebra`: concrete positive and
  sharpness witnesses on `⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))` and
  `VonNeumannAlgebra.diagVonNeumannAlgebra`.

## Source correspondence

* `main.tex` (Section 3, `L465-843`):
  * Lemma 3.2 (`L499-503`): `exists_coreFree_centralCarrier_eq`,
    `exists_coreFree_centralCarrier_one`.
  * Lemma 3.3 (`L506-510`): `mem_center_of_commute_offDiag`.
  * Claim (`L539-541`): `isCentralStarProjection_of_proj_mul_one_sub_eq_zero`.
  * Lemma 3.4 (`L512-560`): `eq_zero_of_mem_center_mul_proj_mul_one_sub_eq_zero`.
  * Theorem 3.1 (`L469-474`, `L564-843`, Steps 1–7):
    `isStrongSkewCommPreserving_of_eq_centralSelfAdjoint_mul`,
    `isStrongSkewCommPreserving_iff_exists_centralSelfAdjoint_sq_one`,
    `isStrongSkewCommPreserving_iff_exists_mem_center_selfAdjoint_sq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1204_1841

section CenterBridge

/-- Membership in `centralSelfAdjoint M` for a concrete von Neumann algebra `M` is equivalent to
lying in `M.center` and being self-adjoint. -/
theorem mem_centralSelfAdjoint_vonNeumannAlgebra_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {z : M} :
    z ∈ centralSelfAdjoint M ↔ (z : H →L[ℂ] H) ∈ M.center ∧ IsSelfAdjoint z := by
  rw [mem_centralSelfAdjoint_iff, Set.mem_center_iff, VonNeumannAlgebra.mem_center_iff]
  refine ⟨fun ⟨hz, hza⟩ ↦ ⟨⟨z.2, VonNeumannAlgebra.mem_commutant_iff.mpr fun y hy ↦ ?_⟩, hza⟩,
    fun ⟨⟨_, hzc⟩, hza⟩ ↦ ⟨⟨fun x ↦ Subtype.ext
      (VonNeumannAlgebra.mem_commutant_iff.mp hzc x.1 x.2).symm,
      fun _ _ ↦ (mul_assoc _ _ _).symm, fun _ _ ↦ mul_assoc _ _ _⟩, hza⟩⟩
  exact congrArg Subtype.val (hz.1 ⟨y, hy⟩).symm

private lemma isCentralStarProjection_iff_isStarProjection_and_mem_center {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {p : M} :
    StarProjection.IsCentralStarProjection p ↔
      IsStarProjection p ∧ (p : H →L[ℂ] H) ∈ M.center := by
  rw [StarProjection.isCentralStarProjection_iff, VonNeumannAlgebra.mem_center_iff]
  refine ⟨fun ⟨hp, hcomm⟩ ↦ ⟨hp, p.2, VonNeumannAlgebra.mem_commutant_iff.mpr fun y hy ↦ ?_⟩,
    fun ⟨hp, _, hcomm⟩ ↦ ⟨hp, fun x ↦ ?_⟩⟩
  · exact congrArg Subtype.val (hcomm ⟨y, hy⟩)
  · exact Subtype.ext (VonNeumannAlgebra.mem_commutant_iff.mp hcomm x.1 x.2)

end CenterBridge

section MiersAndClaim

/-- If a concrete von Neumann algebra `M` has no Type `I₁` central summand, then every nonzero
central projection `c : M` is the central carrier of a nonzero core-free projection `p : M`. -/
theorem exists_coreFree_centralCarrier_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    (hM : ¬ M.HasTypeIOneCentralSummand) {c : M}
    (hc : StarProjection.IsCentralStarProjection c) (hc0 : c ≠ 0) :
    ∃ p : M, p ≠ 0 ∧ M.IsCoreFree p ∧ M.centralCarrier p = c := by
  obtain ⟨p, hp_cf, hp_cc⟩ := VonNeumannAlgebra.exists_proj_isCoreFree_centralCarrier_eq hM hc
  refine ⟨p, fun hp0 ↦ hc0 ?_, hp_cf, hp_cc⟩
  rw [← hp_cc, hp0, VonNeumannAlgebra.centralCarrier_zero]

/-- On a nontrivial Hilbert space `H`, if `M` has no Type `I₁` central summand, then `M` admits a
nonzero core-free projection `p : M` with `centralCarrier p = 1`. -/
theorem exists_coreFree_centralCarrier_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] (M : VonNeumannAlgebra H)
    (hM : ¬ M.HasTypeIOneCentralSummand) :
    ∃ p : M, p ≠ 0 ∧ M.IsCoreFree p ∧ M.centralCarrier p = 1 :=
  VonNeumannAlgebra.exists_proj_ne_zero_isCoreFree_centralCarrier_one hM

/-- If `p, q : M` are complementary `*`-projections with equal central carriers and `t : M`
commutes with every off-diagonal element `p * x * q` and `q * x * p`, then `t` lies in
`M.center`. -/
theorem mem_center_of_commute_offDiag {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} {p q t : M} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hpq : p + q = 1)
    (hc : M.centralCarrier p = M.centralCarrier q)
    (hpxq : ∀ x : M, t * (p * x * q) = (p * x * q) * t)
    (hqxp : ∀ x : M, t * (q * x * p) = (q * x * p) * t) :
    (t : H →L[ℂ] H) ∈ M.center :=
  VonNeumannAlgebra.mem_center_of_commute_offDiag hp hq hpq hc hpxq hqxp

/-- If a `*`-projection `p : M` satisfies `p * a * (1 - p) = 0` for all `a : M`, then `p` is a
central `*`-projection of `M`. -/
theorem isCentralStarProjection_of_proj_mul_one_sub_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) (h : ∀ a : M, p * a * (1 - p) = 0) :
    StarProjection.IsCentralStarProjection p :=
  VonNeumannAlgebra.isCentralStarProjection_of_proj_mul_one_sub_eq_zero hp h

/-- If `p : M` is a core-free `*`-projection with `centralCarrier p = 1`, and `z` in `M.center`
satisfies `z * p * a * (1 - p) = 0` for all `a : M`, then `z = 0`. -/
theorem eq_zero_of_mem_center_mul_proj_mul_one_sub_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {p z : M}
    (hp_cf : M.IsCoreFree p) (hp_cc : M.centralCarrier p = 1)
    (hz : (z : H →L[ℂ] H) ∈ M.center) (h : ∀ a : M, z * p * a * (1 - p) = 0) :
    z = 0 := by
  let T : H →L[ℂ] H := z
  have hq_center : T.kerᗮ.starProjection ∈ M.center :=
    M.center.starProjection_ker_orthogonal_mem hz
  let q : M := ⟨T.kerᗮ.starProjection, M.center_le hq_center⟩
  have hq_central : StarProjection.IsCentralStarProjection q := by
    refine isCentralStarProjection_iff_isStarProjection_and_mem_center.mpr ⟨⟨Subtype.ext ?_,
      Subtype.ext ?_⟩, hq_center⟩
    · exact isStarProjection_starProjection.isIdempotentElem.eq
    · exact isStarProjection_starProjection.isSelfAdjoint.star_eq
  have hq_kill : ∀ a : M, q * (p * a * (1 - p)) = 0 := fun a ↦ by
    apply Subtype.ext; ext v
    change T.kerᗮ.starProjection ((p * a * (1 - p)).1 v) = 0
    rw [Submodule.starProjection_apply_eq_zero_iff]
    refine Submodule.le_orthogonal_orthogonal _ ?_
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    change z.1 ((p * a * (1 - p)).1 v) = 0
    have hmul0 : z * (p * a * (1 - p)) = 0 := by
      calc z * (p * a * (1 - p)) = z * p * a * (1 - p) := by simp only [mul_assoc]
        _ = 0 := h a
    exact DFunLike.congr_fun (congrArg Subtype.val hmul0) v
  have hqp_proj : IsStarProjection (q * p) :=
    hq_central.isStarProjection_mul hp_cf.isStarProjection
  have hqp_kill : ∀ a : M, (q * p) * a * (1 - q * p) = 0 := fun a ↦ by
    have hq_idem : q * q = q := hq_central.isStarProjection.isIdempotentElem.eq
    have hq_comm_a : a * q = q * a := hq_central.mul_comm a
    have hq_comm_p : p * q = q * p := hq_central.mul_comm p
    calc (q * p) * a * (1 - q * p)
        = q * (p * a) - q * (p * (a * (q * p))) := by
            rw [mul_sub, mul_one]; simp only [mul_assoc]
      _ = q * (p * a) - q * (p * ((a * q) * p)) := by rw [mul_assoc a q p]
      _ = q * (p * a) - q * (p * (q * (a * p))) := by rw [hq_comm_a, mul_assoc q a p]
      _ = q * (p * a) - q * ((p * q) * (a * p)) := by simp only [mul_assoc]
      _ = q * (p * a) - (q * q) * (p * (a * p)) := by rw [hq_comm_p]; simp only [mul_assoc]
      _ = q * (p * a * (1 - p)) := by
            rw [hq_idem, mul_sub, mul_one, ← mul_sub]; simp only [mul_assoc]
      _ = 0 := hq_kill a
  have hqp_central : StarProjection.IsCentralStarProjection (q * p) :=
    isCentralStarProjection_of_proj_mul_one_sub_eq_zero hqp_proj hqp_kill
  have hqp_le_p : StarProjection.ProjLe (q * p) p := by
    rw [StarProjection.projLe_iff, mul_assoc, hp_cf.isStarProjection.isIdempotentElem.eq]
  have hqp_le_core :=
    VonNeumannAlgebra.projLe_projCore_of_isCentralStarProjection hqp_central hqp_le_p
  have hqp0 : q * p = 0 := by
    rw [← hqp_le_core.mul_eq, hp_cf.projCore_eq_zero, mul_zero]
  have h1q_central : StarProjection.IsCentralStarProjection (1 - q) :=
    ⟨hq_central.isStarProjection.one_sub, fun x ↦ by
      rw [mul_sub, sub_mul, mul_one, one_mul, hq_central.mul_comm x]⟩
  have h1q_p : (1 - q) * p = p := by rw [sub_mul, one_mul, hqp0, sub_zero]
  have hcc_le := VonNeumannAlgebra.centralCarrier_le_of_mul_eq h1q_central h1q_p
  rw [hp_cc, StarProjection.projLe_iff, one_mul] at hcc_le
  have hq0 : q = 0 := by
    calc q = 1 - (1 - q) := (sub_sub_cancel 1 q).symm
      _ = 1 - 1 := by rw [hcc_le]
      _ = 0 := sub_self 1
  have hzq : z * q = z := by
    apply Subtype.ext; ext v
    have hv_mem : v - T.kerᗮ.starProjection v ∈ T.ker := by
      have hsub := Submodule.sub_starProjection_mem_orthogonal (K := T.kerᗮ) v
      rwa [Submodule.orthogonal_orthogonal_eq_closure,
        T.isClosed_ker.submodule_topologicalClosure_eq] at hsub
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero] at hv_mem
    exact hv_mem.symm
  rw [← hzq, hq0, mul_zero]

end MiersAndClaim

section Theorem31

/-- Any map of the form `a ↦ z * a` with `z ∈ centralSelfAdjoint R` and `z ^ 2 = 1` is strong
skew commutativity preserving on a unital `*`-ring `R`. -/
theorem isStrongSkewCommPreserving_of_eq_centralSelfAdjoint_mul {R : Type*} [Ring R] [StarRing R]
    {φ : R → R} {z : R} (hz : z ∈ centralSelfAdjoint R) (hz2 : z ^ 2 = 1)
    (hφ : ∀ a : R, φ a = z * a) :
    IsStrongSkewCommPreserving φ := by
  rw [isStrongSkewCommPreserving_iff]
  intro a b
  rw [mem_centralSelfAdjoint_iff] at hz
  have hzs : star z = z := hz.2.star_eq
  have hz_mul : z * z = 1 := by simpa [sq] using hz2
  rw [hφ a, hφ b, skewLie_def, skewLie_def, star_mul, hzs]
  have h1 : (z * a) * (z * b) = a * b := by
    calc (z * a) * (z * b) = z * (a * z) * b := by simp only [mul_assoc]
      _ = z * (z * a) * b := by rw [hz.1.comm a]
      _ = (z * z) * (a * b) := by simp only [mul_assoc]
      _ = a * b := by rw [hz_mul, one_mul]
  have h2 : (z * b) * (star a * z) = b * star a := by
    calc (z * b) * (star a * z) = z * (b * (star a * z)) := by simp only [mul_assoc]
      _ = z * (b * (z * star a)) := by rw [hz.1.comm (star a)]
      _ = z * ((b * z) * star a) := by simp only [mul_assoc]
      _ = z * ((z * b) * star a) := by rw [hz.1.comm b]
      _ = (z * z) * (b * star a) := by simp only [mul_assoc]
      _ = b * star a := by rw [hz_mul, one_mul]
  rw [h1, h2]

private theorem mem_centralSelfAdjoint_of_φ_mem {R : Type*} [Ring R] [StarRing R]
    {φ : R → R} (hφ : IsStrongSkewCommPreserving φ) {a : R}
    (ha : φ a ∈ centralSelfAdjoint R) :
    a ∈ centralSelfAdjoint R := by
  rw [mem_centralSelfAdjoint_iff_forall_skewLie_eq_zero]
  intro s
  rw [← isStrongSkewCommPreserving_iff.mp hφ a s]
  exact mem_centralSelfAdjoint_iff_forall_skewLie_eq_zero.mp ha (φ s)

private theorem φ_mem_centralSelfAdjoint {R : Type*} [Ring R] [StarRing R]
    {φ : R → R} (hφ : IsStrongSkewCommPreserving φ) (hsurj : Function.Surjective φ) {z : R}
    (hz : z ∈ centralSelfAdjoint R) :
    φ z ∈ centralSelfAdjoint R := by
  rw [mem_centralSelfAdjoint_iff_forall_skewLie_eq_zero]
  intro x
  obtain ⟨t, rfl⟩ := hsurj x
  rw [isStrongSkewCommPreserving_iff.mp hφ z t]
  exact mem_centralSelfAdjoint_iff_forall_skewLie_eq_zero.mp hz t

private theorem φ_add_sub_mem_centralSelfAdjoint {R : Type*} [Ring R] [StarRing R]
    {φ : R → R} (hφ : IsStrongSkewCommPreserving φ) (hsurj : Function.Surjective φ)
    (t s : R) :
    φ (t + s) - φ t - φ s ∈ centralSelfAdjoint R := by
  rw [mem_centralSelfAdjoint_iff_forall_skewLie_eq_zero]
  intro x
  obtain ⟨r, rfl⟩ := hsurj x
  have hφ' := isStrongSkewCommPreserving_iff.mp hφ
  rw [skewLie_sub_left, skewLie_sub_left, hφ' (t + s) r, hφ' t r, hφ' s r, skewLie_add_left]
  abel

private theorem φ_add4_sub_mem_centralSelfAdjoint {R : Type*} [Ring R] [StarRing R]
    {φ : R → R} (hφ : IsStrongSkewCommPreserving φ) (hsurj : Function.Surjective φ)
    (a₁ a₂ a₃ a₄ : R) :
    φ (a₁ + a₂ + a₃ + a₄) - (φ a₁ + φ a₂ + φ a₃ + φ a₄) ∈ centralSelfAdjoint R := by
  have h12 := φ_add_sub_mem_centralSelfAdjoint hφ hsurj a₁ a₂
  have h123 := φ_add_sub_mem_centralSelfAdjoint hφ hsurj (a₁ + a₂) a₃
  have h1234 := φ_add_sub_mem_centralSelfAdjoint hφ hsurj (a₁ + a₂ + a₃) a₄
  have hid :
      φ (a₁ + a₂ + a₃ + a₄) - (φ a₁ + φ a₂ + φ a₃ + φ a₄) =
        (φ (a₁ + a₂ + a₃ + a₄) - φ (a₁ + a₂ + a₃) - φ a₄) +
          ((φ (a₁ + a₂ + a₃) - φ (a₁ + a₂) - φ a₃) + (φ (a₁ + a₂) - φ a₁ - φ a₂)) := by
    abel
  rw [hid]
  exact add_mem_centralSelfAdjoint h1234 (add_mem_centralSelfAdjoint h123 h12)

private theorem step1_selfAdjoint_image_proj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {φ : M → M} (hφ : IsStrongSkewCommPreserving φ) (hsurj : Function.Surjective φ)
    {p : M} (hp : IsStarProjection p) :
    IsSelfAdjoint (φ p) := by
  obtain ⟨z, hz1⟩ := hsurj 1
  obtain ⟨hz_c, -⟩ := mem_centralSelfAdjoint_iff.mp
    (mem_centralSelfAdjoint_of_φ_mem hφ (by rw [hz1]; exact one_mem_centralSelfAdjoint))
  have hpz0 : skewLie p z = 0 := by
    rw [skewLie_def, hp.isSelfAdjoint.star_eq, hz_c.comm p, sub_self]
  have hcalc : φ p - star (φ p) = 0 := by
    calc φ p - star (φ p) = skewLie (φ p) 1 := by rw [skewLie_def, mul_one, one_mul]
      _ = skewLie (φ p) (φ z) := by rw [hz1]
      _ = skewLie p z := isStrongSkewCommPreserving_iff.mp hφ p z
      _ = 0 := hpz0
  change star (φ p) = φ p
  exact (sub_eq_zero.mp hcalc).symm

private theorem step2_image_proj_decomp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {φ : M → M} (hφ : IsStrongSkewCommPreserving φ) (hsurj : Function.Surjective φ)
    {p : M} (hp_cf : M.IsCoreFree p) (hp_cc : M.centralCarrier p = 1) (hp0 : p ≠ 0) :
    ∃ z₁ z₂ z₃ : M,
      z₁ ∈ centralSelfAdjoint M ∧ z₂ ∈ centralSelfAdjoint M ∧ z₃ ∈ centralSelfAdjoint M ∧
        z₁ ≠ 0 ∧ φ p = z₁ * p + z₂ ∧ φ (1 - p) = z₁ * (1 - p) + z₃ := by
  obtain ⟨q, hq_eq⟩ : ∃ q : M, q = 1 - p := ⟨1 - p, rfl⟩
  have hp : IsStarProjection p := hp_cf.isStarProjection
  have hq : IsStarProjection q := by rw [hq_eq]; exact hp.one_sub
  have hpq : p + q = 1 := by rw [hq_eq]; exact add_sub_cancel p 1
  have hq_cc : M.centralCarrier q = 1 := by
    rw [hq_eq]
    exact (VonNeumannAlgebra.isCoreFree_iff_centralCarrier_one_sub.mp hp_cf).2
  have hcc_eq : M.centralCarrier p = M.centralCarrier q := hp_cc.trans hq_cc.symm
  have hp_idem : p * p = p := hp.isIdempotentElem.eq
  have hq_idem : q * q = q := hq.isIdempotentElem.eq
  have hp_mul_q : p * q = 0 := by
    rw [hq_eq, mul_sub, mul_one, hp_idem, sub_self]
  have hq_mul_p : q * p = 0 := by
    rw [hq_eq, sub_mul, one_mul, hp_idem, sub_self]
  have hp_sa : star p = p := hp.isSelfAdjoint.star_eq
  have hφp_sa : star (φ p) = φ p := (step1_selfAdjoint_image_proj hφ hsurj hp).star_eq
  have heq33 : ∀ a : M, skewLie p (skewLie p (skewLie (φ p) a)) = skewLie (φ p) a := by
    intro a
    obtain ⟨b, rfl⟩ := hsurj a
    rw [isStrongSkewCommPreserving_iff.mp hφ p b, skewLie_proj_triple hp b]
  have heq34 : ∀ a : M,
      p * (φ p * a - a * φ p) * p = 0 ∧ q * (φ p * a - a * φ p) * q = 0 := by
    intro a
    let b : M := skewLie (φ p) a
    have hb_sa : φ p * a - a * φ p = b := by
      dsimp only [b]; rw [skewLie_def, hφp_sa]
    have htriple : p * b - (p * b * p + p * b * p) + b * p = b := by
      have h0 : skewLie p (skewLie p b) = b := heq33 a
      rw [skewLie_def, skewLie_def] at h0
      simp only [hp_sa, mul_sub, sub_mul] at h0
      rw [← mul_assoc p p b, hp_idem, mul_assoc b p p, hp_idem, ← mul_assoc p b p] at h0
      calc p * b - (p * b * p + p * b * p) + b * p
          = p * b - p * b * p - (p * b * p - b * p) := by abel
        _ = b := h0
    rw [hb_sa]
    refine ⟨?_, ?_⟩
    · have hp1 := congrArg (fun x ↦ p * x * p) htriple
      have hz : p * (p * b - (p * b * p + p * b * p) + b * p) * p = 0 := by
        simp only [mul_add, mul_sub, add_mul, sub_mul, ← mul_assoc, hp_idem]
        simp only [mul_assoc, hp_idem]
        abel
      exact (hz.symm.trans hp1).symm
    · have hq1 := congrArg (fun x ↦ q * x * q) htriple
      have hz : q * (p * b - (p * b * p + p * b * p) + b * p) * q = 0 := by
        simp only [mul_add, mul_sub, add_mul, sub_mul, ← mul_assoc, hq_mul_p, zero_mul]
        simp only [mul_assoc, hp_mul_q, mul_zero]
        abel
      exact (hz.symm.trans hq1).symm
  let s₁₁ : M := p * φ p * p
  let s₂₁ : M := q * φ p * p
  let s₂₂ : M := q * φ p * q
  have hs₂₁_center : (s₂₁ : H →L[ℂ] H) ∈ M.center := by
    refine mem_center_of_commute_offDiag hp hq hpq hcc_eq ?_ ?_
    · intro t
      have hL : (p * t * q) * s₂₁ = 0 := by
        have h0 := (heq34 (p * t * q)).1
        have hdrop : p * (φ p * (p * t * q)) * p = 0 := by
          simp only [mul_assoc, hq_mul_p, mul_zero]
        have hterm : p * ((p * t * q) * φ p) * p = (p * t * q) * s₂₁ := by
          dsimp only [s₂₁]
          simp only [mul_assoc]
          rw [← mul_assoc p p, hp_idem, ← mul_assoc q q, hq_idem]
        rw [mul_sub, sub_mul, hdrop, zero_sub, hterm, neg_eq_zero] at h0
        exact h0
      have hR : s₂₁ * (p * t * q) = 0 := by
        have h0 := (heq34 (p * t * q)).2
        have hdrop : q * ((p * t * q) * φ p) * q = 0 := by
          simp only [← mul_assoc, hq_mul_p, zero_mul]
        have hterm : q * (φ p * (p * t * q)) * q = s₂₁ * (p * t * q) := by
          dsimp only [s₂₁]
          simp only [mul_assoc, hq_idem]
          rw [← mul_assoc p p, hp_idem]
        rw [mul_sub, sub_mul, hdrop, sub_zero, hterm] at h0
        exact h0
      exact hR.trans hL.symm
    · intro t
      have h1 : s₂₁ * (q * t * p) = 0 := by
        dsimp only [s₂₁]; simp only [mul_assoc]; rw [← mul_assoc p q, hp_mul_q, zero_mul,
          mul_zero, mul_zero]
      have h2 : (q * t * p) * s₂₁ = 0 := by
        dsimp only [s₂₁]; simp only [mul_assoc]; rw [← mul_assoc p q, hp_mul_q, zero_mul,
          mul_zero, mul_zero]
      exact h1.trans h2.symm
  have hs₂₁ : s₂₁ = 0 := by
    have hcomm : s₂₁ * p = p * s₂₁ :=
      Subtype.ext (VonNeumannAlgebra.mul_comm_of_mem_center hs₂₁_center p.2)
    calc s₂₁ = q * (s₂₁ * p) := by
          dsimp only [s₂₁]; simp only [mul_assoc, hp_idem]
          rw [← mul_assoc q q, hq_idem]
      _ = (q * p) * s₂₁ := by rw [hcomm, ← mul_assoc]
      _ = 0 := by rw [hq_mul_p, zero_mul]
  have hs₁₂ : p * φ p * q = 0 := by
    have hstar : star s₂₁ = p * φ p * q := by
      dsimp only [s₂₁]
      rw [star_mul, star_mul, hp_sa, hφp_sa, hq.isSelfAdjoint.star_eq, mul_assoc]
    rw [← hstar, hs₂₁, star_zero]
  have hφp_diag : φ p = s₁₁ + s₂₂ := by
    calc φ p = (p + q) * φ p * (p + q) := by rw [hpq, one_mul, mul_one]
      _ = s₁₁ + p * φ p * q + s₂₁ + s₂₂ := by
          dsimp only [s₁₁, s₂₁, s₂₂]; simp only [add_mul, mul_add]; abel
      _ = s₁₁ + s₂₂ := by rw [hs₁₂, hs₂₁, add_zero, add_zero]
  have hs₁₁_corner : p * s₁₁ * p = s₁₁ := by
    dsimp only [s₁₁]; simp only [mul_assoc, hp_idem]; rw [← mul_assoc, hp_idem]
  have hs₁₁_comm : ∀ x : M, s₁₁ * (p * x * p) = (p * x * p) * s₁₁ := fun x ↦ by
    have h0 := (heq34 (p * x * p)).1
    have hL : p * (φ p * (p * x * p)) * p = s₁₁ * (p * x * p) := by
      dsimp only [s₁₁]
      simp only [mul_assoc, hp_idem]
      rw [← mul_assoc p p, hp_idem]
    have hR : p * ((p * x * p) * φ p) * p = (p * x * p) * s₁₁ := by
      dsimp only [s₁₁]
      simp only [mul_assoc]
      rw [← mul_assoc p p (x * (p * (φ p * p))), hp_idem, ← mul_assoc p p (φ p * p), hp_idem]
    rw [mul_sub, sub_mul, hL, hR] at h0
    exact sub_eq_zero.mp h0
  have hs₁₁_sa : IsSelfAdjoint s₁₁ := by
    change star s₁₁ = s₁₁
    dsimp only [s₁₁]
    rw [star_mul, star_mul, hp_sa, hφp_sa, mul_assoc]
  obtain ⟨z₁₁, hz₁₁_center, hz₁₁_p, -, hz₁₁_sa⟩ :=
    VonNeumannAlgebra.exists_mem_center_mul_eq_of_commute_corner hp hs₁₁_corner hs₁₁_comm
  have hz₁₁_csa : z₁₁ ∈ centralSelfAdjoint M :=
    mem_centralSelfAdjoint_vonNeumannAlgebra_iff.mpr ⟨hz₁₁_center, hz₁₁_sa hs₁₁_sa⟩
  have hs₂₂_corner : q * s₂₂ * q = s₂₂ := by
    dsimp only [s₂₂]; simp only [mul_assoc, hq_idem]; rw [← mul_assoc, hq_idem]
  have hs₂₂_comm : ∀ x : M, s₂₂ * (q * x * q) = (q * x * q) * s₂₂ := fun x ↦ by
    have h0 := (heq34 (q * x * q)).2
    have hL : q * (φ p * (q * x * q)) * q = s₂₂ * (q * x * q) := by
      dsimp only [s₂₂]
      simp only [mul_assoc, hq_idem]
      rw [← mul_assoc q q, hq_idem]
    have hR : q * ((q * x * q) * φ p) * q = (q * x * q) * s₂₂ := by
      dsimp only [s₂₂]
      simp only [mul_assoc]
      rw [← mul_assoc q q (x * (q * (φ p * q))), hq_idem, ← mul_assoc q q (φ p * q), hq_idem]
    rw [mul_sub, sub_mul, hL, hR] at h0
    exact sub_eq_zero.mp h0
  have hs₂₂_sa : IsSelfAdjoint s₂₂ := by
    change star s₂₂ = s₂₂
    dsimp only [s₂₂]
    rw [star_mul, star_mul, hq.isSelfAdjoint.star_eq, hφp_sa, mul_assoc]
  obtain ⟨z₂₂, hz₂₂_center, hz₂₂_q, -, hz₂₂_sa⟩ :=
    VonNeumannAlgebra.exists_mem_center_mul_eq_of_commute_corner hq hs₂₂_corner hs₂₂_comm
  have hz₂₂_csa : z₂₂ ∈ centralSelfAdjoint M :=
    mem_centralSelfAdjoint_vonNeumannAlgebra_iff.mpr ⟨hz₂₂_center, hz₂₂_sa hs₂₂_sa⟩
  let z₁ : M := z₁₁ - z₂₂
  let z₂ : M := z₂₂
  let z₃₃ : M := φ 1 - (φ (p + q) - φ p - φ q)
  let z₃ : M := z₃₃ - z₁₁
  have hz₁_csa : z₁ ∈ centralSelfAdjoint M := sub_mem_centralSelfAdjoint hz₁₁_csa hz₂₂_csa
  have hz₃₃_csa : z₃₃ ∈ centralSelfAdjoint M :=
    sub_mem_centralSelfAdjoint (φ_mem_centralSelfAdjoint hφ hsurj one_mem_centralSelfAdjoint)
      (φ_add_sub_mem_centralSelfAdjoint hφ hsurj p q)
  have hz₃_csa : z₃ ∈ centralSelfAdjoint M := sub_mem_centralSelfAdjoint hz₃₃_csa hz₁₁_csa
  have hφp_eq : φ p = z₁ * p + z₂ := by
    calc φ p = s₁₁ + s₂₂ := hφp_diag
      _ = z₁₁ * p + z₂₂ * q := by rw [hz₁₁_p, hz₂₂_q]
      _ = z₁₁ * p + z₂₂ * (1 - p) := by rw [hq_eq]
      _ = (z₁₁ - z₂₂) * p + z₂₂ := by rw [mul_sub, mul_one, sub_mul]; abel
  have hφq_eq : φ q = z₁ * q + z₃ := by
    have hz₃₃_eq : z₃₃ = φ p + φ q := by dsimp only [z₃₃]; rw [hpq]; abel
    calc φ q = z₃₃ - φ p := by rw [hz₃₃_eq]; abel
      _ = z₃₃ - ((z₁₁ - z₂₂) * (1 - q) + z₂₂) := by
          rw [hφp_eq]; congr 2; rw [hq_eq, sub_sub_cancel]
      _ = (z₁₁ - z₂₂) * q + (z₃₃ - z₁₁) := by rw [mul_sub, mul_one]; abel
  have hφ1p_eq : φ (1 - p) = z₁ * (1 - p) + z₃ := by rw [← hq_eq]; exact hφq_eq
  refine ⟨z₁, z₂, z₃, hz₁_csa, hz₂₂_csa, hz₃_csa, ?_, hφp_eq, hφ1p_eq⟩
  intro hz₁0
  have hφp_csa : φ p ∈ centralSelfAdjoint M := by
    rw [hφp_eq, hz₁0, zero_mul, zero_add]; exact hz₂₂_csa
  have hp_csa : p ∈ centralSelfAdjoint M := mem_centralSelfAdjoint_of_φ_mem hφ hφp_csa
  have hp_central : StarProjection.IsCentralStarProjection p :=
    isCentralStarProjection_iff_isStarProjection_and_mem_center.mpr
      ⟨hp, (mem_centralSelfAdjoint_vonNeumannAlgebra_iff.mp hp_csa).1⟩
  have hle := VonNeumannAlgebra.projLe_projCore_of_isCentralStarProjection hp_central
    (StarProjection.projLe_refl hp)
  have hp_zero : p = 0 := by rw [← hle.mul_eq, hp_cf.projCore_eq_zero, mul_zero]
  exact hp0 hp_zero

private lemma complementary_proj_eqns {R : Type*} [Ring R] [StarRing R] {p q : R}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : p + q = 1) :
    (star p = p ∧ star q = q) ∧ (p * p = p ∧ q * q = q) ∧ (p * q = 0 ∧ q * p = 0) := by
  have hp_idem : p * p = p := hp.isIdempotentElem.eq
  exact ⟨⟨hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq⟩,
    ⟨hp_idem, hq.isIdempotentElem.eq⟩,
    ⟨by rw [eq_sub_of_add_eq' hpq, mul_sub, mul_one, hp_idem, sub_self],
     by rw [eq_sub_of_add_eq' hpq, sub_mul, one_mul, hp_idem, sub_self]⟩⟩

private theorem step3_preimage_proj_diag {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {φ : M → M} (hφ : IsStrongSkewCommPreserving φ)
    {p q z₁ z₂ : M} (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : p + q = 1)
    (hz₁ : z₁ ∈ centralSelfAdjoint M) (hz₂ : z₂ ∈ centralSelfAdjoint M)
    (hφp : φ p = z₁ * p + z₂) {t : M} (ht : φ t = p) :
    p * t * q = 0 ∧ q * t * p = 0 := by
  obtain ⟨hz₁_c, hz₁_sa⟩ := mem_centralSelfAdjoint_iff.mp hz₁
  obtain ⟨hz₂_c, hz₂_sa⟩ := mem_centralSelfAdjoint_iff.mp hz₂
  obtain ⟨⟨hp_sa, -⟩, ⟨hp_idem, hq_idem⟩, ⟨hp_mul_q, hq_mul_p⟩⟩ :=
    complementary_proj_eqns hp hq hpq
  have hrhs : skewLie (φ p) (φ t) = 0 := by
    rw [ht, hφp, skewLie_def, star_add, star_mul, hz₁_sa.star_eq, hz₂_sa.star_eq, hp_sa,
      add_mul, mul_add, mul_assoc z₁ p p, hp_idem, ← mul_assoc p p z₁, hp_idem,
      hz₁_c.comm p, hz₂_c.comm p, sub_self]
  have hlhs : skewLie p t = p * t * q - q * t * p := by
    calc skewLie p t = p * t * (p + q) - (p + q) * t * p := by
            rw [skewLie_def, hp_sa, hpq, mul_one, one_mul]
      _ = p * t * q - q * t * p := by simp only [add_mul, mul_add]; abel
  have hdiff : p * t * q - q * t * p = 0 := by
    rw [← hlhs, ← isStrongSkewCommPreserving_iff.mp hφ p t, hrhs]
  refine ⟨?_, ?_⟩
  · have h0 := congrArg (fun x ↦ p * x * q) hdiff
    simp only [mul_sub, sub_mul, mul_zero, zero_mul, ← mul_assoc, hp_idem, hp_mul_q] at h0
    simp only [mul_assoc, hq_idem, sub_zero] at h0
    exact h0
  · have h0 := congrArg (fun x ↦ q * x * p) hdiff
    simp only [mul_sub, sub_mul, mul_zero, zero_mul, ← mul_assoc, hq_idem, hq_mul_p] at h0
    simp only [mul_assoc, hp_idem, zero_sub, neg_eq_zero] at h0
    exact h0

private theorem step4_offDiag_image_aux {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {φ : M → M} (hφ : IsStrongSkewCommPreserving φ) (hsurj : Function.Surjective φ)
    {p q z₁ z₂ z₃ : M} (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : p + q = 1)
    (hp_cc : M.centralCarrier p = 1) (hq_cc : M.centralCarrier q = 1)
    (hz₁ : z₁ ∈ centralSelfAdjoint M) (hz₂ : z₂ ∈ centralSelfAdjoint M)
    (hz₃ : z₃ ∈ centralSelfAdjoint M)
    (hφp : φ p = z₁ * p + z₂) (hφq : φ q = z₁ * q + z₃)
    {a₁₂ : M} (ha₁₂ : a₁₂ ∈ peirceBlock p q) :
    φ a₁₂ ∈ peirceBlock p q ∧ z₁ * (p * φ a₁₂ * q) = a₁₂ := by
  obtain ⟨-, hz₁_sa⟩ := mem_centralSelfAdjoint_iff.mp hz₁
  obtain ⟨hz₂_c, hz₂_sa⟩ := mem_centralSelfAdjoint_iff.mp hz₂
  obtain ⟨⟨hp_sa, hq_sa⟩, ⟨hp_idem, hq_idem⟩, ⟨hp_mul_q, hq_mul_p⟩⟩ :=
    complementary_proj_eqns hp hq hpq
  have hcc_eq : M.centralCarrier p = M.centralCarrier q := hp_cc.trans hq_cc.symm
  have hpa : p * a₁₂ = a₁₂ := left_mul_of_mem_peirceBlock hp.isIdempotentElem ha₁₂
  have haq : a₁₂ * q = a₁₂ := right_mul_of_mem_peirceBlock hq.isIdempotentElem ha₁₂
  have hqa : q * a₁₂ = 0 := by rw [← hpa, ← mul_assoc, hq_mul_p, zero_mul]
  have hap : a₁₂ * p = 0 := by rw [← haq, mul_assoc, hq_mul_p, mul_zero]
  obtain ⟨t, ht⟩ := hsurj p
  obtain ⟨ht12, ht21⟩ := step3_preimage_proj_diag hφ hp hq hpq hz₁ hz₂ hφp ht
  obtain ⟨s, hs⟩ := hsurj q
  obtain ⟨hs21, hs12⟩ := step3_preimage_proj_diag hφ hq hp (by rw [add_comm, hpq]) hz₁ hz₃ hφq hs
  let s₁₁ : M := p * φ a₁₂ * p
  let s₁₂ : M := p * φ a₁₂ * q
  let s₂₁ : M := q * φ a₁₂ * p
  let s₂₂ : M := q * φ a₁₂ * q
  have hs₂₁ : s₂₁ = 0 := by
    have heq := isStrongSkewCommPreserving_iff.mp hφ t a₁₂
    rw [ht] at heq
    have hq_lhs : q * skewLie p (φ a₁₂) * p = -s₂₁ := by
      dsimp only [s₂₁]; rw [skewLie_def, hp_sa, mul_sub, sub_mul, ← mul_assoc q p, hq_mul_p,
        zero_mul, zero_mul, zero_sub]
      simp only [mul_assoc, hp_idem]
    have hq_rhs : q * skewLie t a₁₂ * p = 0 := by
      rw [skewLie_def, mul_sub, sub_mul]
      have h1 : q * (t * a₁₂) * p = 0 := by
        calc q * (t * a₁₂) * p = q * (t * (p * a₁₂ * q)) * p := by
                conv_lhs => rw [← mem_peirceBlock_iff.mp ha₁₂]
          _ = q * t * p * a₁₂ * (q * p) := by simp only [mul_assoc]
          _ = 0 := by rw [hq_mul_p, mul_zero]
      have h2 : q * (a₁₂ * star t) * p = 0 := by
        rw [← mul_assoc q a₁₂, hqa, zero_mul, zero_mul]
      rw [h1, h2, sub_zero]
    have hneg := (hq_lhs.symm.trans (congrArg (fun x ↦ q * x * p) heq)).trans hq_rhs
    exact neg_eq_zero.mp hneg
  have hs₁₁_sa : star s₁₁ = s₁₁ := by
    have heq := isStrongSkewCommPreserving_iff.mp hφ a₁₂ t
    rw [ht] at heq
    have hp_lhs : p * skewLie (φ a₁₂) p * p = s₁₁ - star s₁₁ := by
      dsimp only [s₁₁]
      rw [skewLie_def, mul_sub, sub_mul, star_mul, star_mul, hp_sa]
      simp only [mul_assoc, hp_idem]
      rw [← mul_assoc p p (star (φ a₁₂) * p), hp_idem]
    have hp_rhs : p * skewLie a₁₂ t * p = 0 := by
      rw [skewLie_def, mul_sub, sub_mul]
      have h1 : p * (a₁₂ * t) * p = 0 := by
        calc p * (a₁₂ * t) * p = p * ((a₁₂ * q) * t) * p := by rw [haq]
          _ = p * (a₁₂ * (q * t * p)) := by simp only [mul_assoc]
          _ = 0 := by rw [ht21, mul_zero, mul_zero]
      have h2 : p * (t * star a₁₂) * p = 0 := by
        have hst : star a₁₂ = q * star a₁₂ * p := by
          conv_lhs => rw [← mem_peirceBlock_iff.mp ha₁₂]
          rw [star_mul, star_mul, hp_sa, hq_sa, mul_assoc]
        calc p * (t * star a₁₂) * p = (p * t * q) * (star a₁₂ * p) := by
                conv_lhs => rw [hst]
                simp only [mul_assoc, hp_idem]
          _ = 0 := by rw [ht12, zero_mul]
      rw [h1, h2, sub_zero]
    have h0 := (hp_lhs.symm.trans (congrArg (fun x ↦ p * x * p) heq)).trans hp_rhs
    exact (sub_eq_zero.mp h0).symm
  have hs₂₂_sa : star s₂₂ = s₂₂ := by
    have heq := isStrongSkewCommPreserving_iff.mp hφ a₁₂ s
    rw [hs] at heq
    have hq_lhs : q * skewLie (φ a₁₂) q * q = s₂₂ - star s₂₂ := by
      dsimp only [s₂₂]
      rw [skewLie_def, mul_sub, sub_mul, star_mul, star_mul, hq_sa]
      simp only [mul_assoc, hq_idem]
      rw [← mul_assoc q q (star (φ a₁₂) * q), hq_idem]
    have hq_rhs : q * skewLie a₁₂ s * q = 0 := by
      rw [skewLie_def, mul_sub, sub_mul]
      have h1 : q * (a₁₂ * s) * q = 0 := by
        rw [← mul_assoc q a₁₂, hqa, zero_mul, zero_mul]
      have h2 : q * (s * star a₁₂) * q = 0 := by
        have hst : star a₁₂ * q = 0 := by
          have h0 := congrArg star hqa
          simpa [star_mul, hq_sa] using h0
        rw [← mul_assoc q s (star a₁₂), mul_assoc (q * s) (star a₁₂) q, hst, mul_zero]
      rw [h1, h2, sub_zero]
    have h0 := (hq_lhs.symm.trans (congrArg (fun x ↦ q * x * q) heq)).trans hq_rhs
    exact (sub_eq_zero.mp h0).symm
  have hcross : ∀ x : M, q * skewLie x (φ a₁₂) * p = 0 := fun x ↦ by
    obtain ⟨r, rfl⟩ := hsurj x
    rw [isStrongSkewCommPreserving_iff.mp hφ r a₁₂, skewLie_def, mul_sub, sub_mul]
    have h1 : q * (r * a₁₂) * p = 0 := by
      rw [← mul_assoc q r a₁₂, mul_assoc (q * r) a₁₂ p, hap, mul_zero]
    have h2 : q * (a₁₂ * star r) * p = 0 := by
      rw [← mul_assoc q a₁₂, hqa, zero_mul, zero_mul]
    rw [h1, h2, sub_zero]
  have hs₁₁_center : (s₁₁ : H →L[ℂ] H) ∈ M.center := by
    have hqbp_s11 : ∀ b : M, (q * b * p) * s₁₁ = 0 := fun b ↦ by
      have h0 := hcross (q * b * p)
      rw [skewLie_def, mul_sub, sub_mul] at h0
      have h1 : q * ((q * b * p) * φ a₁₂) * p = (q * b * p) * s₁₁ := by
        dsimp only [s₁₁]
        simp only [← mul_assoc, hq_idem]; simp only [mul_assoc, hp_idem]
      have h2 : q * (φ a₁₂ * star (q * b * p)) * p = 0 := by
        rw [star_mul, star_mul, hq_sa, hp_sa]
        simp only [mul_assoc, hq_mul_p, mul_zero]
      rwa [h1, h2, sub_zero] at h0
    have hs11_pbq : ∀ b : M, s₁₁ * (p * b * q) = 0 := fun b ↦ by
      have h0 := congrArg star (hqbp_s11 (star b))
      simpa [star_mul, hs₁₁_sa, hp_sa, hq_sa, mul_assoc] using h0
    refine mem_center_of_commute_offDiag hp hq hpq hcc_eq ?_ ?_
    · intro b
      have h1 : s₁₁ * (p * b * q) = 0 := hs11_pbq b
      have h2 : (p * b * q) * s₁₁ = 0 := by
        dsimp only [s₁₁]; simp only [mul_assoc, ← mul_assoc q p, hq_mul_p, zero_mul, mul_zero]
      exact h1.trans h2.symm
    · intro b
      have h1 : s₁₁ * (q * b * p) = 0 := by
        dsimp only [s₁₁]; simp only [mul_assoc, ← mul_assoc p q, hp_mul_q, zero_mul, mul_zero]
      exact h1.trans (hqbp_s11 b).symm
  have hs₁₁ : s₁₁ = 0 := by
    have h0 := VonNeumannAlgebra.forall_mul_mul_eq_zero_iff_mul_centralCarrier.mp fun r ↦ by
      have hcomm : s₁₁ * r = r * s₁₁ :=
        Subtype.ext (VonNeumannAlgebra.mul_comm_of_mem_center hs₁₁_center r.2)
      calc s₁₁ * r * q = r * (s₁₁ * q) := by rw [hcomm, mul_assoc]
        _ = 0 := by
            dsimp only [s₁₁]
            rw [mul_assoc, mul_assoc, hp_mul_q, mul_zero, mul_zero, mul_zero]
    rwa [hq_cc, mul_one] at h0
  have hs₂₂_center : (s₂₂ : H →L[ℂ] H) ∈ M.center := by
    have hs22_qbp : ∀ b : M, s₂₂ * (q * b * p) = 0 := fun b ↦ by
      have h0 := hcross (p * star b * q)
      rw [skewLie_def, mul_sub, sub_mul] at h0
      have h1 : q * ((p * star b * q) * φ a₁₂) * p = 0 := by
        simp only [← mul_assoc, hq_mul_p, zero_mul]
      have h2 : q * (φ a₁₂ * star (p * star b * q)) * p = s₂₂ * (q * b * p) := by
        dsimp only [s₂₂]
        rw [star_mul, star_mul, star_star, hq_sa, hp_sa]
        simp only [mul_assoc, hp_idem]
        rw [← mul_assoc q q, hq_idem]
      rw [h1, h2, zero_sub, neg_eq_zero] at h0
      exact h0
    have hpbq_s22 : ∀ b : M, (p * b * q) * s₂₂ = 0 := fun b ↦ by
      have h0 := congrArg star (hs22_qbp (star b))
      simpa [star_mul, hs₂₂_sa, hp_sa, hq_sa, mul_assoc] using h0
    refine mem_center_of_commute_offDiag hp hq hpq hcc_eq ?_ ?_
    · intro b
      have h1 : s₂₂ * (p * b * q) = 0 := by
        dsimp only [s₂₂]; simp only [mul_assoc, ← mul_assoc q p, hq_mul_p, zero_mul, mul_zero]
      exact h1.trans (hpbq_s22 b).symm
    · intro b
      have h2 : (q * b * p) * s₂₂ = 0 := by
        dsimp only [s₂₂]; simp only [mul_assoc, ← mul_assoc p q, hp_mul_q, zero_mul, mul_zero]
      exact (hs22_qbp b).trans h2.symm
  have hs₂₂ : s₂₂ = 0 := by
    have h0 := VonNeumannAlgebra.forall_mul_mul_eq_zero_iff_mul_centralCarrier.mp fun r ↦ by
      have hcomm : s₂₂ * r = r * s₂₂ :=
        Subtype.ext (VonNeumannAlgebra.mul_comm_of_mem_center hs₂₂_center r.2)
      calc s₂₂ * r * p = r * (s₂₂ * p) := by rw [hcomm, mul_assoc]
        _ = 0 := by
            dsimp only [s₂₂]
            rw [mul_assoc, mul_assoc, hq_mul_p, mul_zero, mul_zero, mul_zero]
    rwa [hp_cc, mul_one] at h0
  have hmem : φ a₁₂ ∈ peirceBlock p q := by
    rw [mem_peirceBlock_iff]
    calc p * φ a₁₂ * q = s₁₁ + p * φ a₁₂ * q + s₂₁ + s₂₂ := by
            rw [hs₁₁, hs₂₁, hs₂₂]; abel
      _ = (p + q) * φ a₁₂ * (p + q) := by
            dsimp only [s₁₁, s₂₁, s₂₂]; simp only [add_mul, mul_add]; abel
      _ = φ a₁₂ := by rw [hpq, one_mul, mul_one]
  refine ⟨hmem, ?_⟩
  rw [mem_peirceBlock_iff.mp hmem]
  have heq := isStrongSkewCommPreserving_iff.mp hφ p a₁₂
  have hlhs : skewLie p a₁₂ = a₁₂ := by
    rw [skewLie_def, hp_sa, hpa, hap, sub_zero]
  have hrhs : skewLie (φ p) (φ a₁₂) = z₁ * φ a₁₂ := by
    have hp_φ : p * φ a₁₂ = φ a₁₂ := left_mul_of_mem_peirceBlock hp.isIdempotentElem hmem
    have hφ_p : φ a₁₂ * p = 0 := by
      rw [← mem_peirceBlock_iff.mp hmem, mul_assoc, hq_mul_p, mul_zero]
    rw [hφp, skewLie_def, star_add, star_mul, hz₁_sa.star_eq, hz₂_sa.star_eq, hp_sa]
    calc (z₁ * p + z₂) * φ a₁₂ - φ a₁₂ * (p * z₁ + z₂)
        = z₁ * (p * φ a₁₂) + z₂ * φ a₁₂ - ((φ a₁₂ * p) * z₁ + φ a₁₂ * z₂) := by
            rw [add_mul, mul_add, mul_assoc z₁ p, mul_assoc (φ a₁₂) p]
      _ = z₁ * φ a₁₂ + z₂ * φ a₁₂ - φ a₁₂ * z₂ := by rw [hp_φ, hφ_p, zero_mul, zero_add]
      _ = z₁ * φ a₁₂ := by rw [hz₂_c.comm (φ a₁₂)]; abel
  rw [← hrhs, heq, hlhs]

private theorem step5_diag_image_aux {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {φ : M → M} (hφ : IsStrongSkewCommPreserving φ)
    {p q z₁ : M} (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : p + q = 1)
    (hp_cc : M.centralCarrier p = 1) (hq_cc : M.centralCarrier q = 1)
    (hz₁ : z₁ ∈ centralSelfAdjoint M)
    (h12 : ∀ a₁₂ : M, a₁₂ ∈ peirceBlock p q →
      φ a₁₂ ∈ peirceBlock p q ∧ z₁ * (p * φ a₁₂ * q) = a₁₂)
    (h21 : ∀ a₂₁ : M, a₂₁ ∈ peirceBlock q p →
      φ a₂₁ ∈ peirceBlock q p ∧ z₁ * (q * φ a₂₁ * p) = a₂₁)
    {a₁₁ : M} (ha₁₁ : a₁₁ ∈ peirceBlock p p) :
    φ a₁₁ = z₁ * a₁₁ := by
  obtain ⟨hz₁_c, hz₁_sa⟩ := mem_centralSelfAdjoint_iff.mp hz₁
  obtain ⟨⟨hp_sa, hq_sa⟩, ⟨hp_idem, hq_idem⟩, ⟨hp_mul_q, hq_mul_p⟩⟩ :=
    complementary_proj_eqns hp hq hpq
  have hcc_eq : M.centralCarrier p = M.centralCarrier q := hp_cc.trans hq_cc.symm
  have hpa : p * a₁₁ = a₁₁ := left_mul_of_mem_peirceBlock hp.isIdempotentElem ha₁₁
  have hap : a₁₁ * p = a₁₁ := right_mul_of_mem_peirceBlock hp.isIdempotentElem ha₁₁
  have hqa : q * a₁₁ = 0 := by rw [← hpa, ← mul_assoc, hq_mul_p, zero_mul]
  have haq : a₁₁ * q = 0 := by rw [← hap, mul_assoc, hp_mul_q, mul_zero]
  let s₁₁ : M := p * φ a₁₁ * p
  let s₁₂ : M := p * φ a₁₁ * q
  let s₂₁ : M := q * φ a₁₁ * p
  let s₂₂ : M := q * φ a₁₁ * q
  have h4_12 : ∀ b : M, z₁ * φ (p * b * q) = p * b * q ∧ φ (p * b * q) ∈ peirceBlock p q :=
    fun b ↦ by
      obtain ⟨hm, hz⟩ := h12 (p * b * q)
        (mul_mem_peirceBlock hp.isIdempotentElem hq.isIdempotentElem b)
      rw [mem_peirceBlock_iff.mp hm] at hz
      exact ⟨hz, hm⟩
  have h4_21 : ∀ b : M, z₁ * φ (q * b * p) = q * b * p ∧ φ (q * b * p) ∈ peirceBlock q p :=
    fun b ↦ by
      obtain ⟨hm, hz⟩ := h21 (q * b * p)
        (mul_mem_peirceBlock hq.isIdempotentElem hp.isIdempotentElem b)
      rw [mem_peirceBlock_iff.mp hm] at hz
      exact ⟨hz, hm⟩
  have heq_zero : ∀ b : M, skewLie (φ (p * b * q)) (φ a₁₁) = 0 := fun b ↦ by
    rw [isStrongSkewCommPreserving_iff.mp hφ, skewLie_def]
    have h0 : (p * b * q) * a₁₁ = 0 := by
      rw [mul_assoc (p * b) q a₁₁, hqa, mul_zero]
    have h1 : a₁₁ * star (p * b * q) = 0 := by
      rw [star_mul, star_mul, hq_sa, hp_sa, ← mul_assoc a₁₁ q, haq, zero_mul]
    rw [h0, h1, sub_self]
  have heq317 : ∀ b : M, (p * b * q) * s₂₁ = s₁₂ * (q * star b * p) := fun b ↦ by
    let w := φ (p * b * q)
    have hw_mem := (h4_12 b).2
    have hw_mul := (h4_12 b).1
    have hpw : p * w = w := left_mul_of_mem_peirceBlock hp.isIdempotentElem hw_mem
    have hwq : w * q = w := right_mul_of_mem_peirceBlock hq.isIdempotentElem hw_mem
    have hstar_w : star w ∈ peirceBlock q p :=
      peirceBlock_star_mem hp.isSelfAdjoint hq.isSelfAdjoint hw_mem
    have hq_sw : q * star w = star w := left_mul_of_mem_peirceBlock hq.isIdempotentElem hstar_w
    have hsw_p : star w * p = star w := right_mul_of_mem_peirceBlock hp.isIdempotentElem hstar_w
    have h0 := congrArg (fun x ↦ p * x * p) (heq_zero b)
    rw [skewLie_def, mul_sub, sub_mul, mul_zero, zero_mul] at h0
    have h1 : p * (w * φ a₁₁) * p = w * s₂₁ := by
      dsimp only [s₂₁]
      calc p * (w * φ a₁₁) * p = (p * w) * φ a₁₁ * p := by simp only [mul_assoc]
        _ = (w * q) * φ a₁₁ * p := by rw [hpw, hwq]
        _ = w * (q * φ a₁₁ * p) := by simp only [mul_assoc]
    have h2 : p * (φ a₁₁ * star w) * p = s₁₂ * star w := by
      dsimp only [s₁₂]
      calc p * (φ a₁₁ * star w) * p = p * φ a₁₁ * (star w * p) := by simp only [mul_assoc]
        _ = p * φ a₁₁ * (q * star w) := by rw [hsw_p, hq_sw]
        _ = (p * φ a₁₁ * q) * star w := by simp only [mul_assoc]
    rw [h1, h2] at h0
    have hz := congrArg (fun x ↦ z₁ * x) (sub_eq_zero.mp h0)
    have hzw_star : z₁ * star w = q * star b * p := by
      have hs : star (z₁ * w) = star (p * b * q) := congrArg star hw_mul
      rw [star_mul, hz₁_sa.star_eq, ← hz₁_c.comm (star w), star_mul, star_mul, hq_sa, hp_sa,
        ← mul_assoc] at hs
      exact hs
    calc (p * b * q) * s₂₁ = (z₁ * w) * s₂₁ := by rw [hw_mul]
      _ = z₁ * (w * s₂₁) := mul_assoc _ _ _
      _ = z₁ * (s₁₂ * star w) := hz
      _ = s₁₂ * (z₁ * star w) := by rw [← mul_assoc, hz₁_c.comm s₁₂, mul_assoc]
      _ = s₁₂ * (q * star b * p) := by rw [hzw_star]
  have hs₂₂_center : (s₂₂ : H →L[ℂ] H) ∈ M.center := by
    have hpbq_s22 : ∀ b : M, (p * b * q) * s₂₂ = 0 := fun b ↦ by
      let w := φ (p * b * q)
      have hw_mem := (h4_12 b).2
      have hpw : p * w = w := left_mul_of_mem_peirceBlock hp.isIdempotentElem hw_mem
      have hwq : w * q = w := right_mul_of_mem_peirceBlock hq.isIdempotentElem hw_mem
      have hstar_w : star w ∈ peirceBlock q p :=
        peirceBlock_star_mem hp.isSelfAdjoint hq.isSelfAdjoint hw_mem
      have hsw_p : star w * p = star w := right_mul_of_mem_peirceBlock hp.isIdempotentElem hstar_w
      have h0 := congrArg (fun x ↦ p * x * q) (heq_zero b)
      rw [skewLie_def, mul_sub, sub_mul, mul_zero, zero_mul] at h0
      have h1 : p * (w * φ a₁₁) * q = w * s₂₂ := by
        dsimp only [s₂₂]
        calc p * (w * φ a₁₁) * q = (p * w) * φ a₁₁ * q := by simp only [mul_assoc]
          _ = (w * q) * φ a₁₁ * q := by rw [hpw, hwq]
          _ = w * (q * φ a₁₁ * q) := by simp only [mul_assoc]
      have h2 : p * (φ a₁₁ * star w) * q = 0 := by
        calc p * (φ a₁₁ * star w) * q = p * φ a₁₁ * ((star w * p) * q) := by
                rw [hsw_p]; simp only [mul_assoc]
          _ = 0 := by rw [mul_assoc (star w) p q, hp_mul_q, mul_zero, mul_zero]
      rw [h1, h2, sub_zero] at h0
      have hz := congrArg (fun x ↦ z₁ * x) h0
      rw [mul_zero, ← mul_assoc, (h4_12 b).1] at hz
      exact hz
    have hs22_qbp : ∀ b : M, s₂₂ * (q * b * p) = 0 := fun b ↦ by
      let w := φ (p * star b * q)
      have hw_mem := (h4_12 (star b)).2
      have hpw : p * w = w := left_mul_of_mem_peirceBlock hp.isIdempotentElem hw_mem
      have hstar_w : star w ∈ peirceBlock q p :=
        peirceBlock_star_mem hp.isSelfAdjoint hq.isSelfAdjoint hw_mem
      have hq_sw : q * star w = star w := left_mul_of_mem_peirceBlock hq.isIdempotentElem hstar_w
      have hsw_p : star w * p = star w := right_mul_of_mem_peirceBlock hp.isIdempotentElem hstar_w
      have h0 := congrArg (fun x ↦ q * x * p) (heq_zero (star b))
      rw [skewLie_def, mul_sub, sub_mul, mul_zero, zero_mul] at h0
      have h1 : q * (w * φ a₁₁) * p = 0 := by
        calc q * (w * φ a₁₁) * p = q * ((p * w) * φ a₁₁) * p := by conv_lhs => rw [← hpw]
          _ = (q * p) * (w * φ a₁₁ * p) := by simp only [mul_assoc]
          _ = 0 := by rw [hq_mul_p, zero_mul]
      have h2 : q * (φ a₁₁ * star w) * p = s₂₂ * star w := by
        dsimp only [s₂₂]
        calc q * (φ a₁₁ * star w) * p = q * (φ a₁₁ * (q * star w)) * p := by rw [hq_sw]
          _ = (q * φ a₁₁ * q) * (star w * p) := by simp only [mul_assoc]
          _ = (q * φ a₁₁ * q) * star w := by rw [hsw_p]
      rw [h1, h2, zero_sub, neg_eq_zero] at h0
      have hz := congrArg (fun x ↦ z₁ * x) h0
      have hzw_star : z₁ * star w = q * b * p := by
        have hs : star (z₁ * w) = star (p * star b * q) := congrArg star (h4_12 (star b)).1
        rw [star_mul, hz₁_sa.star_eq, ← hz₁_c.comm (star w), star_mul, star_mul, star_star, hq_sa,
          hp_sa, ← mul_assoc] at hs
        exact hs
      rwa [mul_zero, ← mul_assoc, hz₁_c.comm s₂₂, mul_assoc, hzw_star] at hz
    refine mem_center_of_commute_offDiag hp hq hpq hcc_eq ?_ ?_
    · intro b
      have h1 : s₂₂ * (p * b * q) = 0 := by
        dsimp only [s₂₂]; simp only [mul_assoc, ← mul_assoc q p, hq_mul_p, zero_mul, mul_zero]
      exact h1.trans (hpbq_s22 b).symm
    · intro b
      have h2 : (q * b * p) * s₂₂ = 0 := by
        dsimp only [s₂₂]; simp only [mul_assoc, ← mul_assoc p q, hp_mul_q, zero_mul, mul_zero]
      exact (hs22_qbp b).trans h2.symm
  have hs₂₂ : s₂₂ = 0 := by
    have h0 := VonNeumannAlgebra.forall_mul_mul_eq_zero_iff_mul_centralCarrier.mp fun r ↦ by
      have hcomm : s₂₂ * r = r * s₂₂ :=
        Subtype.ext (VonNeumannAlgebra.mul_comm_of_mem_center hs₂₂_center r.2)
      calc s₂₂ * r * p = r * (s₂₂ * p) := by rw [hcomm, mul_assoc]
        _ = 0 := by
            dsimp only [s₂₂]
            rw [mul_assoc, mul_assoc, hq_mul_p, mul_zero, mul_zero, mul_zero]
    rwa [hp_cc, mul_one] at h0
  have ha11_pbq : ∀ b : M, (z₁ * a₁₁ - s₁₁) * (p * b * q) = 0 ∧
      s₂₁ * (p * b * q) = 0 ∧ (p * b * q) * star s₁₂ = 0 := fun b ↦ by
    let w := φ (p * b * q)
    have hw_mem := (h4_12 b).2
    have hpw : p * w = w := left_mul_of_mem_peirceBlock hp.isIdempotentElem hw_mem
    have hwq : w * q = w := right_mul_of_mem_peirceBlock hq.isIdempotentElem hw_mem
    have heq := isStrongSkewCommPreserving_iff.mp hφ a₁₁ (p * b * q)
    have hlhs : skewLie a₁₁ (p * b * q) = a₁₁ * (p * b * q) := by
      rw [skewLie_def]
      have h2 : (p * b * q) * star a₁₁ = 0 := by
        have hap_star : p * star a₁₁ = star a₁₁ := by
          have h0 := congrArg star hap; simpa [star_mul, hp_sa] using h0
        have hqa_star : q * star a₁₁ = 0 := by
          rw [← hap_star, ← mul_assoc, hq_mul_p, zero_mul]
        rw [mul_assoc (p * b) q (star a₁₁), hqa_star, mul_zero]
      rw [h2, sub_zero]
    have h12_eq : p * skewLie (φ a₁₁) w * q = s₁₁ * w := by
      rw [skewLie_def, mul_sub, sub_mul]
      have h1 : p * (φ a₁₁ * w) * q = s₁₁ * w := by
        dsimp only [s₁₁]
        calc p * (φ a₁₁ * w) * q = p * (φ a₁₁ * (p * w)) * q := by conv_lhs => rw [← hpw]
          _ = (p * φ a₁₁ * p) * (w * q) := by simp only [mul_assoc]
          _ = (p * φ a₁₁ * p) * w := by rw [hwq]
      have h2 : p * (w * star (φ a₁₁)) * q = 0 := by
        have hs₂₂_star : star s₂₂ = q * star (φ a₁₁) * q := by
          dsimp only [s₂₂]; rw [star_mul, star_mul, hq_sa, mul_assoc]
        calc p * (w * star (φ a₁₁)) * q = (p * w) * (star (φ a₁₁) * q) := by
                simp only [mul_assoc]
          _ = (w * q) * (star (φ a₁₁) * q) := by rw [hpw, hwq]
          _ = w * (q * star (φ a₁₁) * q) := by simp only [mul_assoc]
          _ = w * star s₂₂ := by rw [hs₂₂_star]
          _ = 0 := by rw [hs₂₂, star_zero, mul_zero]
      rw [h1, h2, sub_zero]
    have h22_eq : q * skewLie (φ a₁₁) w * q = s₂₁ * w := by
      rw [skewLie_def, mul_sub, sub_mul]
      have h1 : q * (φ a₁₁ * w) * q = s₂₁ * w := by
        dsimp only [s₂₁]
        calc q * (φ a₁₁ * w) * q = q * (φ a₁₁ * (p * w)) * q := by conv_lhs => rw [← hpw]
          _ = (q * φ a₁₁ * p) * (w * q) := by simp only [mul_assoc]
          _ = (q * φ a₁₁ * p) * w := by rw [hwq]
      have h2 : q * (w * star (φ a₁₁)) * q = 0 := by
        calc q * (w * star (φ a₁₁)) * q = q * ((p * w) * star (φ a₁₁)) * q := by
                conv_lhs => rw [← hpw]
          _ = ((q * p) * w) * star (φ a₁₁) * q := by simp only [mul_assoc]
          _ = 0 := by rw [hq_mul_p, zero_mul, zero_mul, zero_mul]
      rw [h1, h2, sub_zero]
    have h11_eq : p * skewLie (φ a₁₁) w * p = -(w * star s₁₂) := by
      rw [skewLie_def, mul_sub, sub_mul]
      have h1 : p * (φ a₁₁ * w) * p = 0 := by
        calc p * (φ a₁₁ * w) * p = p * (φ a₁₁ * (w * q)) * p := by conv_lhs => rw [← hwq]
          _ = p * φ a₁₁ * w * (q * p) := by simp only [mul_assoc]
          _ = 0 := by rw [hq_mul_p, mul_zero]
      have h2 : p * (w * star (φ a₁₁)) * p = w * star s₁₂ := by
        have hs₁₂_star : star s₁₂ = q * star (φ a₁₁) * p := by
          dsimp only [s₁₂]; rw [star_mul, star_mul, hq_sa, hp_sa, mul_assoc]
        calc p * (w * star (φ a₁₁)) * p = (p * w) * (star (φ a₁₁) * p) := by
                simp only [mul_assoc]
          _ = (w * q) * (star (φ a₁₁) * p) := by rw [hpw, hwq]
          _ = w * (q * star (φ a₁₁) * p) := by simp only [mul_assoc]
          _ = w * star s₁₂ := by rw [hs₁₂_star]
      rw [h1, h2, zero_sub]
    refine ⟨?_, ?_, ?_⟩
    · have h0' : s₁₁ * w = a₁₁ * (p * b * q) := by
        have h0 := congrArg (fun x ↦ p * x * q) heq
        rw [h12_eq, hlhs] at h0
        have hr : p * (a₁₁ * (p * b * q)) * q = a₁₁ * (p * b * q) := by
          calc p * (a₁₁ * (p * b * q)) * q = (p * a₁₁) * (p * b * (q * q)) := by
                  simp only [mul_assoc]
            _ = a₁₁ * (p * b * q) := by rw [hpa, hq_idem, mul_assoc]
        exact h0.trans hr
      have hz := congrArg (fun x ↦ z₁ * x) h0'.symm
      rw [← mul_assoc z₁ s₁₁ w, hz₁_c.comm s₁₁, mul_assoc s₁₁ z₁ w, (h4_12 b).1] at hz
      rw [sub_mul, mul_assoc z₁ a₁₁, hz, sub_self]
    · have h0 := congrArg (fun x ↦ q * x * q) heq
      rw [h22_eq, hlhs, ← mul_assoc q a₁₁, hqa, zero_mul, zero_mul] at h0
      have hz := congrArg (fun x ↦ z₁ * x) h0
      rw [mul_zero, ← mul_assoc, hz₁_c.comm s₂₁, mul_assoc, (h4_12 b).1] at hz
      exact hz
    · have h0' : -(w * star s₁₂) = 0 := by
        have h0 := congrArg (fun x ↦ p * x * p) heq
        rw [h11_eq, hlhs] at h0
        have hr : p * (a₁₁ * (p * b * q)) * p = 0 := by
          calc p * (a₁₁ * (p * b * q)) * p = (p * a₁₁) * (p * b * (q * p)) := by
                  simp only [mul_assoc]
            _ = 0 := by rw [hq_mul_p, mul_zero, mul_zero]
        exact h0.trans hr
      have hz := congrArg (fun x ↦ z₁ * x) (neg_eq_zero.mp h0')
      rwa [mul_zero, ← mul_assoc, (h4_12 b).1] at hz
  have hs₁₂_qbp : ∀ b : M, s₁₂ * (q * b * p) = 0 := fun b ↦ by
    have h0 := congrArg star (ha11_pbq (star b)).2.2
    simpa [star_mul, hq_sa, hp_sa, mul_assoc] using h0
  have hpbq_s21 : ∀ b : M, (p * b * q) * s₂₁ = 0 := fun b ↦ by
    rw [heq317 b, hs₁₂_qbp (star b)]
  have hs₂₁_center : (s₂₁ : H →L[ℂ] H) ∈ M.center := by
    refine mem_center_of_commute_offDiag hp hq hpq hcc_eq ?_ ?_
    · intro b
      have h1 : s₂₁ * (p * b * q) = 0 := (ha11_pbq b).2.1
      exact h1.trans (hpbq_s21 b).symm
    · intro b
      have h1 : s₂₁ * (q * b * p) = 0 := by
        dsimp only [s₂₁]; simp only [mul_assoc, ← mul_assoc p q, hp_mul_q, zero_mul, mul_zero]
      have h2 : (q * b * p) * s₂₁ = 0 := by
        dsimp only [s₂₁]; simp only [mul_assoc, ← mul_assoc p q, hp_mul_q, zero_mul, mul_zero]
      exact h1.trans h2.symm
  have hs₂₁ : s₂₁ = 0 := by
    have h0 := VonNeumannAlgebra.forall_mul_mul_eq_zero_iff_mul_centralCarrier.mp fun r ↦ by
      have hcomm : s₂₁ * r = r * s₂₁ :=
        Subtype.ext (VonNeumannAlgebra.mul_comm_of_mem_center hs₂₁_center r.2)
      calc s₂₁ * r * q = r * (s₂₁ * q) := by rw [hcomm, mul_assoc]
        _ = 0 := by
            dsimp only [s₂₁]
            rw [mul_assoc, mul_assoc, hp_mul_q, mul_zero, mul_zero, mul_zero]
    rwa [hq_cc, mul_one] at h0
  have hdiag_21 : ∀ b : M, (q * b * p) * (z₁ * a₁₁ - s₁₁) = 0 ∧
      (q * b * p) * s₁₂ = 0 := fun b ↦ by
    let u := φ (q * b * p)
    have hu_mem := (h4_21 b).2
    have hqu : q * u = u := left_mul_of_mem_peirceBlock hq.isIdempotentElem hu_mem
    have hup : u * p = u := right_mul_of_mem_peirceBlock hp.isIdempotentElem hu_mem
    have heq := isStrongSkewCommPreserving_iff.mp hφ (q * b * p) a₁₁
    have hlhs : q * skewLie (q * b * p) a₁₁ * p = (q * b * p) * a₁₁ := by
      rw [skewLie_def, mul_sub, sub_mul]
      have h1 : q * ((q * b * p) * a₁₁) * p = (q * b * p) * a₁₁ := by
        rw [← mul_assoc q (q * b * p) a₁₁, ← mul_assoc q (q * b) p, ← mul_assoc q q b, hq_idem,
          mul_assoc (q * b * p) a₁₁ p, hap]
      have h2 : q * (a₁₁ * star (q * b * p)) * p = 0 := by
        rw [← mul_assoc q a₁₁, hqa, zero_mul, zero_mul]
      rw [h1, h2, sub_zero]
    have h21_eq : q * skewLie u (φ a₁₁) * p = u * s₁₁ := by
      rw [skewLie_def, mul_sub, sub_mul]
      have h1 : q * (u * φ a₁₁) * p = u * s₁₁ := by
        dsimp only [s₁₁]
        calc q * (u * φ a₁₁) * p = (q * u) * φ a₁₁ * p := by simp only [mul_assoc]
          _ = (u * p) * φ a₁₁ * p := by rw [hqu, hup]
          _ = u * (p * φ a₁₁ * p) := by simp only [mul_assoc]
      have h2 : q * (φ a₁₁ * star u) * p = 0 := by
        have hsu_q : star u * q = star u := by
          have h0 := congrArg star hqu; simpa [star_mul, hq_sa] using h0
        calc q * (φ a₁₁ * star u) * p = q * (φ a₁₁ * (star u * q)) * p := by
                conv_lhs => rw [← hsu_q]
          _ = q * φ a₁₁ * star u * (q * p) := by simp only [mul_assoc]
          _ = 0 := by rw [hq_mul_p, mul_zero]
      rw [h1, h2, sub_zero]
    have h22_eq : q * skewLie u (φ a₁₁) * q = u * s₁₂ := by
      rw [skewLie_def, mul_sub, sub_mul]
      have h1 : q * (u * φ a₁₁) * q = u * s₁₂ := by
        dsimp only [s₁₂]
        calc q * (u * φ a₁₁) * q = (q * u) * φ a₁₁ * q := by simp only [mul_assoc]
          _ = (u * p) * φ a₁₁ * q := by rw [hqu, hup]
          _ = u * (p * φ a₁₁ * q) := by simp only [mul_assoc]
      have h2 : q * (φ a₁₁ * star u) * q = 0 := by
        have hsu_q : star u * q = star u := by
          have h0 := congrArg star hqu; simpa [star_mul, hq_sa] using h0
        have hsu_p : p * star u = star u := by
          have h0 := congrArg star hup; simpa [star_mul, hp_sa] using h0
        calc q * (φ a₁₁ * star u) * q = q * (φ a₁₁ * (p * star u)) * q := by
                conv_lhs => rw [← hsu_p]
          _ = (q * φ a₁₁ * p) * (star u * q) := by simp only [mul_assoc]
          _ = s₂₁ * star u := by rw [hsu_q]
          _ = 0 := by rw [hs₂₁, zero_mul]
      rw [h1, h2, sub_zero]
    refine ⟨?_, ?_⟩
    · have h0 := congrArg (fun x ↦ q * x * p) heq
      rw [h21_eq, hlhs] at h0
      have hz := congrArg (fun x ↦ z₁ * x) h0.symm
      rw [← mul_assoc z₁ u s₁₁, (h4_21 b).1, ← mul_assoc z₁ (q * b * p) a₁₁,
        hz₁_c.comm (q * b * p), mul_assoc (q * b * p) z₁ a₁₁] at hz
      rw [mul_sub, hz, sub_self]
    · have h0 := congrArg (fun x ↦ q * x * q) heq
      have hq_lhs : q * skewLie (q * b * p) a₁₁ * q = 0 := by
        rw [skewLie_def, mul_sub, sub_mul]
        have h1 : q * ((q * b * p) * a₁₁) * q = 0 := by
          rw [mul_assoc q (q * b * p * a₁₁) q, mul_assoc (q * b * p) a₁₁ q, haq, mul_zero,
            mul_zero]
        have h2 : q * (a₁₁ * star (q * b * p)) * q = 0 := by
          rw [← mul_assoc q a₁₁, hqa, zero_mul, zero_mul]
        rw [h1, h2, sub_self]
      rw [h22_eq, hq_lhs] at h0
      have hz := congrArg (fun x ↦ z₁ * x) h0
      rw [mul_zero, ← mul_assoc, (h4_21 b).1] at hz
      exact hz
  have hs₁₂_center : (s₁₂ : H →L[ℂ] H) ∈ M.center := by
    refine mem_center_of_commute_offDiag hp hq hpq hcc_eq ?_ ?_
    · intro b
      have h1 : s₁₂ * (p * b * q) = 0 := by
        dsimp only [s₁₂]; simp only [mul_assoc, ← mul_assoc q p, hq_mul_p, zero_mul, mul_zero]
      have h2 : (p * b * q) * s₁₂ = 0 := by
        dsimp only [s₁₂]; simp only [mul_assoc, ← mul_assoc q p, hq_mul_p, zero_mul, mul_zero]
      exact h1.trans h2.symm
    · intro b
      exact (hs₁₂_qbp b).trans (hdiag_21 b).2.symm
  have hs₁₂ : s₁₂ = 0 := by
    have h0 := VonNeumannAlgebra.forall_mul_mul_eq_zero_iff_mul_centralCarrier.mp fun r ↦ by
      have hcomm : s₁₂ * r = r * s₁₂ :=
        Subtype.ext (VonNeumannAlgebra.mul_comm_of_mem_center hs₁₂_center r.2)
      calc s₁₂ * r * p = r * (s₁₂ * p) := by rw [hcomm, mul_assoc]
        _ = 0 := by
            dsimp only [s₁₂]
            rw [mul_assoc, mul_assoc, hq_mul_p, mul_zero, mul_zero, mul_zero]
    rwa [hp_cc, mul_one] at h0
  have hdiff_center : ((z₁ * a₁₁ - s₁₁ : M) : H →L[ℂ] H) ∈ M.center := by
    have hd_q : (z₁ * a₁₁ - s₁₁) * q = 0 := by
      dsimp only [s₁₁]
      rw [sub_mul, mul_assoc z₁ a₁₁ q, haq, mul_zero, mul_assoc (p * φ a₁₁), hp_mul_q, mul_zero,
        sub_zero]
    have hq_d : q * (z₁ * a₁₁ - s₁₁) = 0 := by
      dsimp only [s₁₁]
      rw [mul_sub, ← mul_assoc q z₁ a₁₁, ← hz₁_c.comm q, mul_assoc z₁ q a₁₁, hqa, mul_zero,
        ← mul_assoc q (p * φ a₁₁) p, ← mul_assoc q p (φ a₁₁), hq_mul_p, zero_mul, zero_mul,
        sub_self]
    refine mem_center_of_commute_offDiag hp hq hpq hcc_eq ?_ ?_
    · intro b
      have h2 : (p * b * q) * (z₁ * a₁₁ - s₁₁) = 0 := by
        rw [mul_assoc (p * b) q (z₁ * a₁₁ - s₁₁), hq_d, mul_zero]
      exact (ha11_pbq b).1.trans h2.symm
    · intro b
      have h1 : (z₁ * a₁₁ - s₁₁) * (q * b * p) = 0 := by
        rw [← mul_assoc (z₁ * a₁₁ - s₁₁) (q * b) p, ← mul_assoc (z₁ * a₁₁ - s₁₁) q b, hd_q,
          zero_mul, zero_mul]
      exact h1.trans (hdiag_21 b).1.symm
  have hs₁₁ : s₁₁ = z₁ * a₁₁ := by
    have h0 := VonNeumannAlgebra.forall_mul_mul_eq_zero_iff_mul_centralCarrier.mp fun r ↦ by
      have hcomm : (z₁ * a₁₁ - s₁₁) * r = r * (z₁ * a₁₁ - s₁₁) :=
        Subtype.ext (VonNeumannAlgebra.mul_comm_of_mem_center hdiff_center r.2)
      calc (z₁ * a₁₁ - s₁₁) * r * q = r * ((z₁ * a₁₁ - s₁₁) * q) := by rw [hcomm, mul_assoc]
        _ = 0 := by
            dsimp only [s₁₁]
            rw [sub_mul, mul_assoc z₁ a₁₁ q, haq, mul_zero, mul_assoc (p * φ a₁₁), hp_mul_q,
              mul_zero, sub_self, mul_zero]
    rw [hq_cc, mul_one, sub_eq_zero] at h0
    exact h0.symm
  calc φ a₁₁ = (p + q) * φ a₁₁ * (p + q) := by rw [hpq, one_mul, mul_one]
    _ = s₁₁ + s₁₂ + s₂₁ + s₂₂ := by
        dsimp only [s₁₁, s₁₂, s₂₁, s₂₂]; simp only [add_mul, mul_add]; abel
    _ = z₁ * a₁₁ := by rw [hs₁₁, hs₁₂, hs₂₁, hs₂₂, add_zero, add_zero, add_zero]

private theorem step6_central_sq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {φ : M → M} (hφ : IsStrongSkewCommPreserving φ)
    {p q z₁ : M} (hp_cf : M.IsCoreFree p) (hp_cc : M.centralCarrier p = 1)
    (hq_eq : q = 1 - p) (hz₁ : z₁ ∈ centralSelfAdjoint M)
    (h12 : ∀ a₁₂ : M, a₁₂ ∈ peirceBlock p q →
      φ a₁₂ ∈ peirceBlock p q ∧ z₁ * (p * φ a₁₂ * q) = a₁₂)
    (h21 : ∀ a₂₁ : M, a₂₁ ∈ peirceBlock q p →
      φ a₂₁ ∈ peirceBlock q p ∧ z₁ * (q * φ a₂₁ * p) = a₂₁) :
    z₁ ^ 2 = 1 := by
  obtain ⟨hz₁_c, -⟩ := mem_centralSelfAdjoint_iff.mp hz₁
  have hp : IsStarProjection p := hp_cf.isStarProjection
  have hq : IsStarProjection q := by rw [hq_eq]; exact hp.one_sub
  have hp_idem : p * p = p := hp.isIdempotentElem.eq
  have hq_idem : q * q = q := hq.isIdempotentElem.eq
  have hp_sa : star p = p := hp.isSelfAdjoint.star_eq
  have hq_sa : star q = q := hq.isSelfAdjoint.star_eq
  have hp_mul_q : p * q = 0 := by rw [hq_eq, mul_sub, mul_one, hp_idem, sub_self]
  have hkill : ∀ a : M, (z₁ ^ 2 - 1) * p * a * (1 - p) = 0 := fun a ↦ by
    have h0 := (VonNeumannAlgebra.forall_mul_mul_eq_zero_iff_mul_centralCarrier
      (x := (z₁ ^ 2 - 1) * (p * a * q)) (a := p)).mp fun b ↦ by
      let a₁₂ : M := p * a * q
      let b₂₁ : M := q * b * p
      obtain ⟨hm12, hz12⟩ := h12 a₁₂
        (mul_mem_peirceBlock hp.isIdempotentElem hq.isIdempotentElem a)
      obtain ⟨hm21, hz21⟩ := h21 b₂₁
        (mul_mem_peirceBlock hq.isIdempotentElem hp.isIdempotentElem b)
      have heq := isStrongSkewCommPreserving_iff.mp hφ a₁₂ b₂₁
      have hlhs : skewLie a₁₂ b₂₁ = p * a * q * b * p := by
        rw [skewLie_def]
        have h1 : a₁₂ * b₂₁ = p * a * q * b * p := by
          dsimp only [a₁₂, b₂₁]
          calc (p * a * q) * (q * b * p) = p * a * (q * q) * b * p := by simp only [mul_assoc]
            _ = p * a * q * b * p := by rw [hq_idem]
        have h2 : b₂₁ * star a₁₂ = 0 := by
          dsimp only [a₁₂, b₂₁]
          rw [star_mul, star_mul, hq_sa, hp_sa]
          simp only [mul_assoc, ← mul_assoc p q, hp_mul_q, zero_mul, mul_zero]
        rw [h1, h2, sub_zero]
      have hrhs : skewLie (φ a₁₂) (φ b₂₁) = (p * φ a₁₂ * q) * (q * φ b₂₁ * p) := by
        rw [skewLie_def]
        have h1 : φ a₁₂ * φ b₂₁ = (p * φ a₁₂ * q) * (q * φ b₂₁ * p) := by
          rw [mem_peirceBlock_iff.mp hm12, mem_peirceBlock_iff.mp hm21]
        have h2 : φ b₂₁ * star (φ a₁₂) = 0 := by
          have hst := peirceBlock_star_mem hp.isSelfAdjoint hq.isSelfAdjoint hm12
          rw [← mem_peirceBlock_iff.mp hm21, ← mem_peirceBlock_iff.mp hst]
          simp only [mul_assoc, ← mul_assoc p q, hp_mul_q, zero_mul, mul_zero]
        rw [h1, h2, sub_zero]
      have hz_eq : z₁ ^ 2 * (p * a * q * b * p) = p * a * q * b * p := by
        calc z₁ ^ 2 * (p * a * q * b * p)
            = z₁ * (z₁ * (p * a * q * b * p)) := by rw [sq, mul_assoc]
          _ = z₁ * (z₁ * ((p * φ a₁₂ * q) * (q * φ b₂₁ * p))) := by rw [← hlhs, ← heq, hrhs]
          _ = (z₁ * (p * φ a₁₂ * q)) * (z₁ * (q * φ b₂₁ * p)) := by
                rw [← mul_assoc z₁ (p * φ a₁₂ * q) (q * φ b₂₁ * p),
                  ← mul_assoc z₁ (z₁ * (p * φ a₁₂ * q)) (q * φ b₂₁ * p),
                  hz₁_c.comm (z₁ * (p * φ a₁₂ * q)), mul_assoc]
          _ = a₁₂ * b₂₁ := by rw [hz12, hz21]
          _ = p * a * q * b * p := by
                dsimp only [a₁₂, b₂₁]
                calc (p * a * q) * (q * b * p) = p * a * (q * q) * b * p := by
                        simp only [mul_assoc]
                  _ = p * a * q * b * p := by rw [hq_idem]
      calc ((z₁ ^ 2 - 1) * (p * a * q)) * b * p
          = (z₁ ^ 2 - 1) * (p * a * q * b * p) := by simp only [mul_assoc]
        _ = z₁ ^ 2 * (p * a * q * b * p) - p * a * q * b * p := by rw [sub_mul, one_mul]
        _ = 0 := sub_eq_zero.mpr hz_eq
    rw [hp_cc, mul_one, ← mul_assoc (z₁ ^ 2 - 1) (p * a) q, ← mul_assoc (z₁ ^ 2 - 1) p a] at h0
    rw [hq_eq] at h0
    exact h0
  have hcz : ((z₁ ^ 2 - 1 : M) : H →L[ℂ] H) ∈ M.center :=
    (mem_centralSelfAdjoint_vonNeumannAlgebra_iff.mp
      (sub_mem_centralSelfAdjoint (by rw [sq]; exact mul_mem_centralSelfAdjoint hz₁ hz₁)
        one_mem_centralSelfAdjoint)).1
  exact sub_eq_zero.mp (eq_zero_of_mem_center_mul_proj_mul_one_sub_eq_zero hp_cf hp_cc hcz hkill)

private theorem step7_eq_mul_of_steps {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {φ : M → M} (hφ : IsStrongSkewCommPreserving φ) (hsurj : Function.Surjective φ)
    {p q z₁ : M} (hp : IsStarProjection p) (hq : IsStarProjection q) (hq_eq : q = 1 - p)
    (hz₁ : z₁ ∈ centralSelfAdjoint M) (hz₁_sq : z₁ ^ 2 = 1)
    (h12 : ∀ a₁₂ : M, a₁₂ ∈ peirceBlock p q →
      φ a₁₂ ∈ peirceBlock p q ∧ z₁ * (p * φ a₁₂ * q) = a₁₂)
    (h21 : ∀ a₂₁ : M, a₂₁ ∈ peirceBlock q p →
      φ a₂₁ ∈ peirceBlock q p ∧ z₁ * (q * φ a₂₁ * p) = a₂₁)
    (h11 : ∀ a₁₁ : M, a₁₁ ∈ peirceBlock p p → φ a₁₁ = z₁ * a₁₁)
    (h22 : ∀ a₂₂ : M, a₂₂ ∈ peirceBlock q q → φ a₂₂ = z₁ * a₂₂) :
    ∀ a : M, φ a = z₁ * a := by
  obtain ⟨hz₁_c, hz₁_sa⟩ := mem_centralSelfAdjoint_iff.mp hz₁
  have hz₁_mul : z₁ * z₁ = 1 := by simpa [sq] using hz₁_sq
  have hφ12 : ∀ a₁₂ : M, a₁₂ ∈ peirceBlock p q → φ a₁₂ = z₁ * a₁₂ := fun a₁₂ ha ↦ by
    obtain ⟨hm, hz⟩ := h12 a₁₂ ha
    rw [mem_peirceBlock_iff.mp hm] at hz
    calc φ a₁₂ = 1 * φ a₁₂ := (one_mul _).symm
      _ = (z₁ * z₁) * φ a₁₂ := by rw [hz₁_mul]
      _ = z₁ * (z₁ * φ a₁₂) := mul_assoc _ _ _
      _ = z₁ * a₁₂ := by rw [hz]
  have hφ21 : ∀ a₂₁ : M, a₂₁ ∈ peirceBlock q p → φ a₂₁ = z₁ * a₂₁ := fun a₂₁ ha ↦ by
    obtain ⟨hm, hz⟩ := h21 a₂₁ ha
    rw [mem_peirceBlock_iff.mp hm] at hz
    calc φ a₂₁ = 1 * φ a₂₁ := (one_mul _).symm
      _ = (z₁ * z₁) * φ a₂₁ := by rw [hz₁_mul]
      _ = z₁ * (z₁ * φ a₂₁) := mul_assoc _ _ _
      _ = z₁ * a₂₁ := by rw [hz]
  let f : M → M := fun a ↦ φ a - z₁ * a
  have hf_csa : ∀ a : M, f a ∈ centralSelfAdjoint M := fun a ↦ by
    let a₁₁ := p * a * p
    let a₁₂ := p * a * q
    let a₂₁ := q * a * p
    let a₂₂ := q * a * q
    have hdecomp : a = a₁₁ + a₁₂ + a₂₁ + a₂₂ := by
      dsimp only [a₁₁, a₁₂, a₂₁, a₂₂]; rw [hq_eq]; exact peirce_decomp p a
    have hsum : φ a₁₁ + φ a₁₂ + φ a₂₁ + φ a₂₂ = z₁ * a := by
      rw [h11 a₁₁ (mul_mem_peirceBlock hp.isIdempotentElem hp.isIdempotentElem a),
        hφ12 a₁₂ (mul_mem_peirceBlock hp.isIdempotentElem hq.isIdempotentElem a),
        hφ21 a₂₁ (mul_mem_peirceBlock hq.isIdempotentElem hp.isIdempotentElem a),
        h22 a₂₂ (mul_mem_peirceBlock hq.isIdempotentElem hq.isIdempotentElem a),
        ← mul_add, ← mul_add, ← mul_add, ← hdecomp]
    have hfa_eq : f a = φ (a₁₁ + a₁₂ + a₂₁ + a₂₂) - (φ a₁₁ + φ a₁₂ + φ a₂₁ + φ a₂₂) := by
      dsimp only [f]; rw [← hdecomp, hsum]
    rw [hfa_eq]
    exact φ_add4_sub_mem_centralSelfAdjoint hφ hsurj a₁₁ a₁₂ a₂₁ a₂₂
  have hkill : ∀ a b : M, f b * (a - star a) = 0 := fun a b ↦ by
    have hfb := hf_csa b
    have hfa := hf_csa a
    obtain ⟨hfb_c, -⟩ := mem_centralSelfAdjoint_iff.mp hfb
    have hφa : φ a = z₁ * a + f a := by dsimp only [f]; abel
    have hφb : φ b = z₁ * b + f b := by dsimp only [f]; abel
    have hbase := isStrongSkewCommPreserving_iff.mp
      (isStrongSkewCommPreserving_of_eq_centralSelfAdjoint_mul hz₁ hz₁_sq
        (fun _ : M ↦ rfl)) a b
    have h1 : skewLie (f a) (z₁ * b) = 0 :=
      mem_centralSelfAdjoint_iff_forall_skewLie_eq_zero.mp hfa (z₁ * b)
    have h2 : skewLie (f a) (f b) = 0 :=
      mem_centralSelfAdjoint_iff_forall_skewLie_eq_zero.mp hfa (f b)
    have h3 : skewLie (z₁ * a) (f b) = z₁ * f b * (a - star a) := by
      rw [skewLie_def, star_mul, hz₁_sa.star_eq]
      calc (z₁ * a) * f b - f b * (star a * z₁)
          = z₁ * (a * f b) - (f b * star a) * z₁ := by simp only [mul_assoc]
        _ = z₁ * (f b * a) - z₁ * (f b * star a) := by
            rw [hfb_c.comm a, hz₁_c.comm (f b * star a)]
        _ = z₁ * f b * (a - star a) := by rw [mul_sub]; simp only [mul_assoc]
    have hcalc : skewLie a b = skewLie a b + z₁ * f b * (a - star a) := by
      calc skewLie a b = skewLie (φ a) (φ b) := (isStrongSkewCommPreserving_iff.mp hφ a b).symm
        _ = skewLie (z₁ * a + f a) (z₁ * b + f b) := by rw [hφa, hφb]
        _ = skewLie (z₁ * a) (z₁ * b) + skewLie (z₁ * a) (f b) +
              (skewLie (f a) (z₁ * b) + skewLie (f a) (f b)) := by
            rw [skewLie_add_left, skewLie_add_right, skewLie_add_right]
        _ = skewLie a b + z₁ * f b * (a - star a) := by rw [hbase, h1, h2, h3, add_zero, add_zero]
    have h0 : z₁ * f b * (a - star a) = 0 := by
      calc z₁ * f b * (a - star a)
          = skewLie a b + z₁ * f b * (a - star a) - skewLie a b := by abel
        _ = skewLie a b - skewLie a b := by rw [← hcalc]
        _ = 0 := sub_self _
    have hz := congrArg (fun x ↦ z₁ * x) h0
    rwa [mul_zero, ← mul_assoc, ← mul_assoc, hz₁_mul, one_mul] at hz
  intro b
  have hi := hkill (Complex.I • (1 : M)) b
  have hstar_i : star (Complex.I • (1 : M)) = (-Complex.I) • (1 : M) := by
    rw [star_smul, star_one, Complex.star_def, Complex.conj_I]
  have hsub_i : Complex.I • (1 : M) - star (Complex.I • (1 : M)) = (2 * Complex.I) • (1 : M) := by
    rw [hstar_i, ← sub_smul]
    congr 1; ring
  rw [hsub_i, mul_smul_comm, mul_one, smul_eq_zero] at hi
  rcases hi with h2i | hfb0
  · exfalso
    have hne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    exact hne h2i
  · exact sub_eq_zero.mp hfb0

/-- **Characterization of surjective strong skew commutativity preserving maps:** Let
`M : VonNeumannAlgebra H` be a von Neumann algebra without central summands of Type `I₁`, and let
`φ : M → M` be a surjective map. Then `φ` is strong skew commutativity preserving if and only if
there exists `z ∈ centralSelfAdjoint M` with `z ^ 2 = 1` such that `φ a = z * a` for all
`a : M`. -/
theorem isStrongSkewCommPreserving_iff_exists_centralSelfAdjoint_sq_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (hM : ¬ M.HasTypeIOneCentralSummand)
    {φ : M → M} (hsurj : Function.Surjective φ) :
    IsStrongSkewCommPreserving φ ↔
      ∃ z : M, z ∈ centralSelfAdjoint M ∧ z ^ 2 = 1 ∧ ∀ a : M, φ a = z * a := by
  refine ⟨fun hφ ↦ ?_, fun ⟨z, hz, hz2, hmul⟩ ↦
    isStrongSkewCommPreserving_of_eq_centralSelfAdjoint_mul hz hz2 hmul⟩
  rcases subsingleton_or_nontrivial H with hsub | hnontriv
  · have hsubM : Subsingleton M := ⟨fun u v ↦ Subtype.ext (Subsingleton.elim u.1 v.1)⟩
    exact ⟨1, one_mem_centralSelfAdjoint, one_pow 2, fun a ↦ Subsingleton.elim (φ a) (1 * a)⟩
  · obtain ⟨p, hp0, hp_cf, hp_cc⟩ := exists_coreFree_centralCarrier_one M hM
    let q : M := 1 - p
    have hp : IsStarProjection p := hp_cf.isStarProjection
    have hq_cf : M.IsCoreFree q := hp_cf.one_sub hp_cc
    have hq : IsStarProjection q := hq_cf.isStarProjection
    have hpq : p + q = 1 := add_sub_cancel p 1
    have hqp : q + p = 1 := by rw [add_comm, hpq]
    have hq_cc : M.centralCarrier q = 1 :=
      (VonNeumannAlgebra.isCoreFree_iff_centralCarrier_one_sub.mp hp_cf).2
    obtain ⟨z₁, z₂, z₃, hz₁, hz₂, hz₃, _, hφp, hφq⟩ :=
      step2_image_proj_decomp hφ hsurj hp_cf hp_cc hp0
    have h12 : ∀ a₁₂ : M, a₁₂ ∈ peirceBlock p q →
        φ a₁₂ ∈ peirceBlock p q ∧ z₁ * (p * φ a₁₂ * q) = a₁₂ := fun a₁₂ ha ↦
      step4_offDiag_image_aux hφ hsurj hp hq hpq hp_cc hq_cc hz₁ hz₂ hz₃ hφp hφq ha
    have h21 : ∀ a₂₁ : M, a₂₁ ∈ peirceBlock q p →
        φ a₂₁ ∈ peirceBlock q p ∧ z₁ * (q * φ a₂₁ * p) = a₂₁ := fun a₂₁ ha ↦
      step4_offDiag_image_aux hφ hsurj hq hp hqp hq_cc hp_cc hz₁ hz₃ hz₂ hφq hφp ha
    have h11 : ∀ a₁₁ : M, a₁₁ ∈ peirceBlock p p → φ a₁₁ = z₁ * a₁₁ := fun a₁₁ ha ↦
      step5_diag_image_aux hφ hp hq hpq hp_cc hq_cc hz₁ h12 h21 ha
    have h22 : ∀ a₂₂ : M, a₂₂ ∈ peirceBlock q q → φ a₂₂ = z₁ * a₂₂ := fun a₂₂ ha ↦
      step5_diag_image_aux hφ hq hp hqp hq_cc hp_cc hz₁ h21 h12 ha
    have hz₁_sq : z₁ ^ 2 = 1 :=
      step6_central_sq_one hφ hp_cf hp_cc rfl hz₁ h12 h21
    exact ⟨z₁, hz₁, hz₁_sq, step7_eq_mul_of_steps hφ hsurj hp hq rfl hz₁ hz₁_sq h12 h21 h11 h22⟩

/-- Reformulation of the main theorem stating center membership `(z : H →L[ℂ] H) ∈ M.center` and
`IsSelfAdjoint z` explicitly. -/
theorem isStrongSkewCommPreserving_iff_exists_mem_center_selfAdjoint_sq_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (hM : ¬ M.HasTypeIOneCentralSummand)
    {φ : M → M} (hsurj : Function.Surjective φ) :
    IsStrongSkewCommPreserving φ ↔
      ∃ z : M, (z : H →L[ℂ] H) ∈ M.center ∧ IsSelfAdjoint z ∧ z ^ 2 = 1 ∧
        ∀ a : M, φ a = z * a := by
  rw [isStrongSkewCommPreserving_iff_exists_centralSelfAdjoint_sq_one M hM hsurj]
  constructor
  · rintro ⟨z, hz, hz2, hmul⟩
    obtain ⟨hzc, hzs⟩ := mem_centralSelfAdjoint_vonNeumannAlgebra_iff.mp hz
    exact ⟨z, hzc, hzs, hz2, hmul⟩
  · rintro ⟨z, hzc, hzs, hz2, hmul⟩
    exact ⟨z, mem_centralSelfAdjoint_vonNeumannAlgebra_iff.mpr ⟨hzc, hzs⟩, hz2, hmul⟩

end Theorem31

section Witnesses

/-- Non-vacuity positive witness: on `⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))` (which has
no Type `I₁` central summand), negation `a ↦ -a` is a nontrivial surjective SSCP map
represented by `z = -1 ∈ Z_S(M)` with `z ^ 2 = 1`. -/
theorem positive_witness_top_euclideanSpace_two :
    let M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)) := ⊤
    let φ : M → M := fun a ↦ -a
    ¬ M.HasTypeIOneCentralSummand ∧ Function.Surjective φ ∧
      IsStrongSkewCommPreserving φ ∧ φ ≠ id ∧
      ∃ z : M, z ∈ centralSelfAdjoint M ∧ z ^ 2 = 1 ∧ ∀ a : M, φ a = z * a := by
  let M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)) := ⊤
  let φ : M → M := fun a ↦ -a
  have hM : ¬ M.HasTypeIOneCentralSummand :=
    VonNeumannAlgebra.not_hasTypeIOneCentralSummand_top_euclideanSpace_two
  have hsurj : Function.Surjective φ := Function.Involutive.surjective neg_neg
  have hrep : ∃ z : M, z ∈ centralSelfAdjoint M ∧ z ^ 2 = 1 ∧ ∀ a : M, φ a = z * a :=
    ⟨-1, neg_mem_centralSelfAdjoint one_mem_centralSelfAdjoint, by simp,
      fun a ↦ (neg_one_mul a).symm⟩
  have hsscp : IsStrongSkewCommPreserving φ :=
    (isStrongSkewCommPreserving_iff_exists_centralSelfAdjoint_sq_one M hM hsurj).mpr hrep
  have hne : φ ≠ id := fun hid ↦ by
    have h1 : (-1 : M) = 1 := congrFun hid 1
    have h1v : ((-1 : M) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (PiLp.single 2 (0 : Fin 2) (1 : ℂ)) =
        ((1 : M) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          (PiLp.single 2 (0 : Fin 2) (1 : ℂ)) :=
      congrArg (fun x : M ↦ (x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (PiLp.single 2 (0 : Fin 2) (1 : ℂ))) h1
    have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) h1v
    simp at h0
    norm_num at h0
  exact ⟨hM, hsurj, hsscp, hne, hrep⟩

/-- Sharpness witness for the Type `I₁` exclusion in Miers's core-free lemma:
`VonNeumannAlgebra.diagVonNeumannAlgebra` has a Type `I₁` central summand and admits no nonzero
core-free projection. -/
theorem sharpness_coreFree_diagVonNeumannAlgebra :
    VonNeumannAlgebra.diagVonNeumannAlgebra.HasTypeIOneCentralSummand ∧
      ¬ ∃ p : VonNeumannAlgebra.diagVonNeumannAlgebra,
        p ≠ 0 ∧ VonNeumannAlgebra.diagVonNeumannAlgebra.IsCoreFree p :=
  ⟨VonNeumannAlgebra.hasTypeIOneCentralSummand_diagVonNeumannAlgebra,
    VonNeumannAlgebra.not_exists_proj_ne_zero_isCoreFree_diagVonNeumannAlgebra⟩

end Witnesses

end Papers.arxiv_1204_1841
