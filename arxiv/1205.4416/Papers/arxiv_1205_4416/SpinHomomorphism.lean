/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ApollonianSpin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral Spin Homomorphism on the Chosen Apollonian Subgroup

Constructs the restriction of the spin map to the chosen lifts
`apollonianSpinToSOHom : apollonianSpinGroup →* Matrix (Fin 4) (Fin 4) ℤ`
connecting Varjú's Kleinian spin subgroup `apollonianSpinGroup ≤ SL₂(ℤ[i])` to the
orientation-preserving Apollonian group `apollonianSOMonoid ≤ SO_F(ℤ)`:
- `spinIota0Int` / `spinIota0Real`: covariant spin map on $2 \times 2$ matrices (transpose of
  Bourgain–Kontorovich's $\iota_0$),
- `varjuConjU`, `spinConjJ`, `spinConjJInv4`: exact integer/quarter-integer conjugation matrices
  sending `apollonianSpinGen1/2/3` to `S1 * S2`, `S1 * S3`, `S1 * S4`,
- `apollonianSpinToSO_mem_apollonianSOMonoid` & `apollonianSpinToSO_surjective_apollonianSOMonoid`:
  the image of `apollonianSpinGroup` is literally `apollonianSOMonoid`,
- `apollonianSpinToSO_curv_mem`: every orbit coordinate lies in `gasketCurvatures v₀`,
- `apollonianSpinToSO_curv_abs_le`: quadratic archimedean bound by `sl2NormSq`, and
- `apollonianSpinToSO_modEq_of_sl2GaussianMod_eq`: for every odd modulus `q`, the image
  `apollonianSpinToSO g mod q` factors through `sl2GaussianMod q g ∈ varjuGammaBar q`.
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix Finset

/-- Covariant spin map on $2 \times 2$ Gaussian-integer matrices (transpose of Bourgain–Kontorovich
$\iota_0$), mapping $M_2(\mathbb{Z}[i])$ multiplicatively into $M_4(\mathbb{Z})$. -/
@[expose] def spinIota0Int (g : Matrix (Fin 2) (Fin 2) GaussianInt) : Matrix (Fin 4) (Fin 4) ℤ :=
  let a := (g 0 0).re; let al := (g 0 0).im
  let b := (g 0 1).re; let be := (g 0 1).im
  let c := (g 1 0).re; let ga := (g 1 0).im
  let d := (g 1 1).re; let de := (g 1 1).im
  !![a * a + al * al, a * b + al * be, a * be - b * al, -(b * b + be * be);
     2 * (a * c + al * ga), b * c + a * d + be * ga + al * de,
       -d * al + c * be - b * ga + a * de, -2 * (b * d + be * de);
     2 * (c * al - a * ga), d * al + c * be - b * ga - a * de,
       -b * c + a * d - be * ga + al * de, 2 * (b * de - d * be);
     -(c * c + ga * ga), -(c * d + ga * de), d * ga - c * de, d * d + de * de]

theorem spinIota0Int_one : spinIota0Int (1 : Matrix (Fin 2) (Fin 2) GaussianInt) = 1 := by
  decide

theorem spinIota0Int_mul (g₁ g₂ : Matrix (Fin 2) (Fin 2) GaussianInt) :
    spinIota0Int (g₁ * g₂) = spinIota0Int g₁ * spinIota0Int g₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinIota0Int, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four] <;>
    ring

/-- Conjugation matrix `U = !![1, 1; 0, -i]` in `GL₂(ℤ[i])` relating Varjú's generators to
Fuchs's generators. -/
@[expose] def varjuConjU : Matrix (Fin 2) (Fin 2) GaussianInt :=
  !![1, 1; 0, ⟨0, -1⟩]

/-- Inverse conjugation matrix `U⁻¹ = !![1, -i; 0, i]` in `GL₂(ℤ[i])`. -/
@[expose] def varjuConjUInv : Matrix (Fin 2) (Fin 2) GaussianInt :=
  !![1, ⟨0, -1⟩; 0, ⟨0, 1⟩]

theorem varjuConjU_mul_inv : varjuConjU * varjuConjUInv = 1 := by decide
theorem varjuConjUInv_mul : varjuConjUInv * varjuConjU = 1 := by decide

/-- Integer change-of-basis matrix `J` intertwining `spinIota0Int` (on Fuchs's generators)
with `apollonianSOMonoid`. -/
@[expose] def spinConjJ : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, -1, -1, 1;
     -1, -1,  1, 1;
      0, -1,  0, 4;
      0,  1,  0, 0]

/-- Scaled inverse `4 * J⁻¹` with exact integer entries. -/
@[expose] def spinConjJInv4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-2, -2, 1, -3;
      0,  0, 0,  4;
     -2,  2, 0,  0;
      0,  0, 1,  1]

theorem spinConjJ_mul_inv4 :
    spinConjJ * spinConjJInv4 = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  decide

theorem spinConjJInv4_mul :
    spinConjJInv4 * spinConjJ = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  decide

/-- Scaled integer spin map `g ↦ 4 * (J * spinIota0Int (U * g * U⁻¹) * J⁻¹)` on
$M_2(\mathbb{Z}[i])$. -/
@[expose] def spinIota4Int (g : Matrix (Fin 2) (Fin 2) GaussianInt) : Matrix (Fin 4) (Fin 4) ℤ :=
  spinConjJ * spinIota0Int (varjuConjU * g * varjuConjUInv) * spinConjJInv4

theorem spinIota4Int_one :
    spinIota4Int (1 : Matrix (Fin 2) (Fin 2) GaussianInt) =
      (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  decide

theorem spinIota4Int_mul (g₁ g₂ : Matrix (Fin 2) (Fin 2) GaussianInt) :
    (4 : ℤ) • spinIota4Int (g₁ * g₂) = spinIota4Int g₁ * spinIota4Int g₂ := by
  have hconj : varjuConjU * (g₁ * g₂) * varjuConjUInv =
      (varjuConjU * g₁ * varjuConjUInv) * (varjuConjU * g₂ * varjuConjUInv) := by
    calc varjuConjU * (g₁ * g₂) * varjuConjUInv
        = varjuConjU * g₁ * (1 * (g₂ * varjuConjUInv)) := by simp [Matrix.mul_assoc]
      _ = varjuConjU * g₁ * ((varjuConjUInv * varjuConjU) * (g₂ * varjuConjUInv)) := by
          rw [varjuConjUInv_mul]
      _ = (varjuConjU * g₁ * varjuConjUInv) * (varjuConjU * g₂ * varjuConjUInv) := by
          simp [Matrix.mul_assoc]
  dsimp only [spinIota4Int]
  rw [hconj, spinIota0Int_mul]
  calc (4 : ℤ) • (spinConjJ * (spinIota0Int (varjuConjU * g₁ * varjuConjUInv) *
          spinIota0Int (varjuConjU * g₂ * varjuConjUInv)) * spinConjJInv4)
      = spinConjJ * spinIota0Int (varjuConjU * g₁ * varjuConjUInv) *
          ((4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) *
          spinIota0Int (varjuConjU * g₂ * varjuConjUInv) * spinConjJInv4 := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = spinConjJ * spinIota0Int (varjuConjU * g₁ * varjuConjUInv) *
          (spinConjJInv4 * spinConjJ) *
          spinIota0Int (varjuConjU * g₂ * varjuConjUInv) * spinConjJInv4 := by
        rw [spinConjJInv4_mul]
    _ = (spinConjJ * spinIota0Int (varjuConjU * g₁ * varjuConjUInv) * spinConjJInv4) *
          (spinConjJ * spinIota0Int (varjuConjU * g₂ * varjuConjUInv) * spinConjJInv4) := by
        simp [Matrix.mul_assoc]

theorem spinIota4Int_gen1 :
    spinIota4Int apollonianSpinGen1.val = (4 : ℤ) • (S1 * S2) := by decide

theorem spinIota4Int_gen2 :
    spinIota4Int apollonianSpinGen2.val = (4 : ℤ) • (S1 * S3) := by decide

theorem spinIota4Int_gen3 :
    spinIota4Int apollonianSpinGen3.val = (4 : ℤ) • (S1 * S4) := by decide

theorem spinIota4Int_gen1_inv :
    spinIota4Int (apollonianSpinGen1⁻¹).val = (4 : ℤ) • (S2 * S1) := by decide

theorem spinIota4Int_gen2_inv :
    spinIota4Int (apollonianSpinGen2⁻¹).val = (4 : ℤ) • (S3 * S1) := by decide

theorem spinIota4Int_gen3_inv :
    spinIota4Int (apollonianSpinGen3⁻¹).val = (4 : ℤ) • (S4 * S1) := by decide

private lemma S1_mul_S3_mem_apollonianSO : S1 * S3 ∈ apollonianSOMonoid := by
  have h12 : S1 * S2 ∈ apollonianSOMonoid := Submonoid.subset_closure (by simp)
  have h23 : S2 * S3 ∈ apollonianSOMonoid := Submonoid.subset_closure (by simp)
  have heq : (S1 * S2) * (S2 * S3) = S1 * S3 := by
    calc (S1 * S2) * (S2 * S3) = S1 * (S2 * S2) * S3 := by simp [Matrix.mul_assoc]
      _ = S1 * S3 := by rw [S2_sq, Matrix.mul_one]
  rw [← heq]
  exact apollonianSOMonoid.mul_mem h12 h23

private lemma S1_mul_S4_mem_apollonianSO : S1 * S4 ∈ apollonianSOMonoid := by
  have h13 : S1 * S3 ∈ apollonianSOMonoid := S1_mul_S3_mem_apollonianSO
  have h34 : S3 * S4 ∈ apollonianSOMonoid := Submonoid.subset_closure (by simp)
  have heq : (S1 * S3) * (S3 * S4) = S1 * S4 := by
    calc (S1 * S3) * (S3 * S4) = S1 * (S3 * S3) * S4 := by simp [Matrix.mul_assoc]
      _ = S1 * S4 := by rw [S3_sq, Matrix.mul_one]
  rw [← heq]
  exact apollonianSOMonoid.mul_mem h13 h34

private lemma S3_mul_S1_mem_apollonianSO : S3 * S1 ∈ apollonianSOMonoid := by
  have h32 : S3 * S2 ∈ apollonianSOMonoid := Submonoid.subset_closure (by simp)
  have h21 : S2 * S1 ∈ apollonianSOMonoid := Submonoid.subset_closure (by simp)
  have heq : (S3 * S2) * (S2 * S1) = S3 * S1 := by
    calc (S3 * S2) * (S2 * S1) = S3 * (S2 * S2) * S1 := by simp [Matrix.mul_assoc]
      _ = S3 * S1 := by rw [S2_sq, Matrix.mul_one]
  rw [← heq]
  exact apollonianSOMonoid.mul_mem h32 h21

private lemma S4_mul_S1_mem_apollonianSO : S4 * S1 ∈ apollonianSOMonoid := by
  have h43 : S4 * S3 ∈ apollonianSOMonoid := Submonoid.subset_closure (by simp)
  have h31 : S3 * S1 ∈ apollonianSOMonoid := S3_mul_S1_mem_apollonianSO
  have heq : (S4 * S3) * (S3 * S1) = S4 * S1 := by
    calc (S4 * S3) * (S3 * S1) = S4 * (S3 * S3) * S1 := by simp [Matrix.mul_assoc]
      _ = S4 * S1 := by rw [S3_sq, Matrix.mul_one]
  rw [← heq]
  exact apollonianSOMonoid.mul_mem h43 h31

private lemma apollonianSOMonoid_inv_exists {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hM : M ∈ apollonianSOMonoid) :
    ∃ M' ∈ apollonianSOMonoid, M * M' = 1 ∧ M' * M = 1 := by
  induction hM using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨S2 * S1, Submonoid.subset_closure (by simp), by decide, by decide⟩
    · refine ⟨S3 * S2, Submonoid.subset_closure (by simp), by decide, by decide⟩
    · refine ⟨S4 * S3, Submonoid.subset_closure (by simp), by decide, by decide⟩
    · refine ⟨S1 * S2, Submonoid.subset_closure (by simp), by decide, by decide⟩
    · refine ⟨S2 * S3, Submonoid.subset_closure (by simp), by decide, by decide⟩
    · refine ⟨S3 * S4, Submonoid.subset_closure (by simp), by decide, by decide⟩
  | one =>
    exact ⟨1, apollonianSOMonoid.one_mem, Matrix.mul_one _, Matrix.one_mul _⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨x', hx', hxx', hx'x⟩ := ihx
    obtain ⟨y', hy', hyy', hy'y⟩ := ihy
    refine ⟨y' * x', apollonianSOMonoid.mul_mem hy' hx', ?_, ?_⟩
    · calc (x * y) * (y' * x') = x * (y * y') * x' := by simp [Matrix.mul_assoc]
        _ = x * x' := by rw [hyy', Matrix.mul_one]
        _ = 1 := hxx'
    · calc (y' * x') * (x * y) = y' * (x' * x) * y := by simp [Matrix.mul_assoc]
        _ = y' * y := by rw [hx'x, Matrix.mul_one]
        _ = 1 := hy'y

private lemma spinIota4Int_exists_apollonianSO
    {g : Matrix.SpecialLinearGroup (Fin 2) GaussianInt} (hg : g ∈ apollonianSpinGroup) :
    ∃ M ∈ apollonianSOMonoid, spinIota4Int g.val = (4 : ℤ) • M := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl
    · exact ⟨S1 * S2, Submonoid.subset_closure (by simp), spinIota4Int_gen1⟩
    · exact ⟨S1 * S3, S1_mul_S3_mem_apollonianSO, spinIota4Int_gen2⟩
    · exact ⟨S1 * S4, S1_mul_S4_mem_apollonianSO, spinIota4Int_gen3⟩
  | one =>
    exact ⟨1, apollonianSOMonoid.one_mem, spinIota4Int_one⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨Mx, hMx, h4x⟩ := ihx
    obtain ⟨My, hMy, h4y⟩ := ihy
    refine ⟨Mx * My, apollonianSOMonoid.mul_mem hMx hMy, ?_⟩
    have hmul := spinIota4Int_mul x.val y.val
    rw [h4x, h4y] at hmul
    ext i j
    have hij := congr_fun (congr_fun hmul i) j
    simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul] at hij ⊢
    have h4 : (4 : ℤ) * spinIota4Int (x.val * y.val) i j =
        (4 : ℤ) * ((4 : ℤ) * ∑ k : Fin 4, Mx i k * My k j) := by
      calc (4 : ℤ) * spinIota4Int (x.val * y.val) i j
          = ∑ k : Fin 4, 4 * Mx i k * (4 * My k j) := hij
        _ = (4 : ℤ) * ((4 : ℤ) * ∑ k : Fin 4, Mx i k * My k j) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
    exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) h4
  | inv x _ ihx =>
    obtain ⟨Mx, hMx, h4x⟩ := ihx
    obtain ⟨Mx', hMx', hxx', hx'x⟩ := apollonianSOMonoid_inv_exists hMx
    refine ⟨Mx', hMx', ?_⟩
    have hmul := spinIota4Int_mul x.val (x⁻¹).val
    have hxx1 : x.val * (x⁻¹).val = (1 : Matrix (Fin 2) (Fin 2) GaussianInt) := by
      change (x * x⁻¹).val = 1
      rw [mul_inv_cancel]
      rfl
    rw [hxx1, spinIota4Int_one, h4x] at hmul
    have hmul_left : ((4 : ℤ) • Mx') * ((4 : ℤ) • ((4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ))) =
        ((4 : ℤ) • Mx') * (((4 : ℤ) • Mx) * spinIota4Int (x⁻¹).val) :=
      congr_arg (fun A ↦ ((4 : ℤ) • Mx') * A) hmul
    have hsimp : ((4 : ℤ) • Mx') * (((4 : ℤ) • Mx) * spinIota4Int (x⁻¹).val) =
        (16 : ℤ) • spinIota4Int (x⁻¹).val := by
      calc ((4 : ℤ) • Mx') * (((4 : ℤ) • Mx) * spinIota4Int (x⁻¹).val)
          = (((4 : ℤ) • Mx') * ((4 : ℤ) • Mx)) * spinIota4Int (x⁻¹).val := by
            rw [Matrix.mul_assoc]
        _ = (16 : ℤ) • ((Mx' * Mx) * spinIota4Int (x⁻¹).val) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            norm_num
        _ = (16 : ℤ) • spinIota4Int (x⁻¹).val := by rw [hx'x, Matrix.one_mul]
    rw [hsimp] at hmul_left
    have hlhs : ((4 : ℤ) • Mx') * ((4 : ℤ) • ((4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ))) =
        (64 : ℤ) • Mx' := by
      simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul]
      norm_num
    rw [hlhs] at hmul_left
    ext i j
    have hij := congr_fun (congr_fun hmul_left i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at hij ⊢
    linarith

/-- **Explicit Integer Spin Homomorphism** from Varjú's Kleinian group `apollonianSpinGroup`
to `Matrix (Fin 4) (Fin 4) ℤ`, landing in `apollonianSOMonoid ≤ SO_F(ℤ)`. -/
@[expose] def apollonianSpinToSO (g : apollonianSpinGroup) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j ↦ spinIota4Int g.val.val i j / 4

theorem four_smul_apollonianSpinToSO (g : apollonianSpinGroup) :
    (4 : ℤ) • apollonianSpinToSO g = spinIota4Int g.val.val := by
  obtain ⟨M, _, hM⟩ := spinIota4Int_exists_apollonianSO g.property
  ext i j
  simp only [Matrix.smul_apply, apollonianSpinToSO, smul_eq_mul]
  have hij : spinIota4Int g.val.val i j = 4 * M i j := congr_fun (congr_fun hM i) j
  rw [hij, Int.mul_ediv_cancel_left _ (by norm_num)]

theorem apollonianSpinToSO_mem_apollonianSOMonoid (g : apollonianSpinGroup) :
    apollonianSpinToSO g ∈ apollonianSOMonoid := by
  obtain ⟨M, hM, h4M⟩ := spinIota4Int_exists_apollonianSO g.property
  have heq : apollonianSpinToSO g = M := by
    ext i j
    have h1 := congr_fun (congr_fun (four_smul_apollonianSpinToSO g) i) j
    have h2 := congr_fun (congr_fun h4M i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at h1 h2
    linarith
  rwa [heq]

theorem apollonianSpinToSO_mem_apollonianMonoid (g : apollonianSpinGroup) :
    apollonianSpinToSO g ∈ apollonianMonoid :=
  apollonianSOMonoid_le_apollonianMonoid (apollonianSpinToSO_mem_apollonianSOMonoid g)

theorem apollonianSpinToSO_one : apollonianSpinToSO 1 = 1 := by
  ext i j
  have h1 := congr_fun (congr_fun (four_smul_apollonianSpinToSO 1) i) j
  have h2 := congr_fun (congr_fun spinIota4Int_one i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at h1 h2
  change 4 * apollonianSpinToSO 1 i j = spinIota4Int 1 i j at h1
  linarith

theorem apollonianSpinToSO_mul (g₁ g₂ : apollonianSpinGroup) :
    apollonianSpinToSO (g₁ * g₂) = apollonianSpinToSO g₁ * apollonianSpinToSO g₂ := by
  have hmul := spinIota4Int_mul g₁.val.val g₂.val.val
  rw [← four_smul_apollonianSpinToSO g₁, ← four_smul_apollonianSpinToSO g₂] at hmul
  have h12 : spinIota4Int (g₁.val.val * g₂.val.val) = (4 : ℤ) • apollonianSpinToSO (g₁ * g₂) :=
    (four_smul_apollonianSpinToSO (g₁ * g₂)).symm
  rw [h12] at hmul
  ext i j
  have hij := congr_fun (congr_fun hmul i) j
  simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul] at hij ⊢
  have hrhs : ∑ k : Fin 4, 4 * apollonianSpinToSO g₁ i k * (4 * apollonianSpinToSO g₂ k j) =
      16 * ∑ k : Fin 4, apollonianSpinToSO g₁ i k * apollonianSpinToSO g₂ k j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Bundled `MonoidHom` version of `apollonianSpinToSO`. -/
@[expose] def apollonianSpinToSOHom : apollonianSpinGroup →* Matrix (Fin 4) (Fin 4) ℤ where
  toFun := apollonianSpinToSO
  map_one' := apollonianSpinToSO_one
  map_mul' := apollonianSpinToSO_mul

theorem apollonianSpinToSO_gen1 :
    apollonianSpinToSO ⟨apollonianSpinGen1, Subgroup.subset_closure (by simp)⟩ = S1 * S2 := by
  ext i j
  have h1 := congr_fun (congr_fun (four_smul_apollonianSpinToSO
    ⟨apollonianSpinGen1, Subgroup.subset_closure (by simp)⟩) i) j
  have h2 := congr_fun (congr_fun spinIota4Int_gen1 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at h1 h2
  linarith

theorem apollonianSpinToSO_gen2 :
    apollonianSpinToSO ⟨apollonianSpinGen2, Subgroup.subset_closure (by simp)⟩ = S1 * S3 := by
  ext i j
  have h1 := congr_fun (congr_fun (four_smul_apollonianSpinToSO
    ⟨apollonianSpinGen2, Subgroup.subset_closure (by simp)⟩) i) j
  have h2 := congr_fun (congr_fun spinIota4Int_gen2 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at h1 h2
  linarith

theorem apollonianSpinToSO_gen3 :
    apollonianSpinToSO ⟨apollonianSpinGen3, Subgroup.subset_closure (by simp)⟩ = S1 * S4 := by
  ext i j
  have h1 := congr_fun (congr_fun (four_smul_apollonianSpinToSO
    ⟨apollonianSpinGen3, Subgroup.subset_closure (by simp)⟩) i) j
  have h2 := congr_fun (congr_fun spinIota4Int_gen3 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at h1 h2
  linarith

/-- **Surjectivity onto the Orientation-Preserving Apollonian Group**:
every `M ∈ apollonianSOMonoid` is the image `apollonianSpinToSO g` of some
`g ∈ apollonianSpinGroup`. -/
theorem apollonianSpinToSO_surjective_apollonianSOMonoid
    {M : Matrix (Fin 4) (Fin 4) ℤ} (hM : M ∈ apollonianSOMonoid) :
    ∃ g : apollonianSpinGroup, apollonianSpinToSO g = M := by
  let g1 : apollonianSpinGroup := ⟨apollonianSpinGen1, Subgroup.subset_closure (by simp)⟩
  let g2 : apollonianSpinGroup := ⟨apollonianSpinGen2, Subgroup.subset_closure (by simp)⟩
  let g3 : apollonianSpinGroup := ⟨apollonianSpinGen3, Subgroup.subset_closure (by simp)⟩
  have hinv_eq : ∀ g : apollonianSpinGroup, ∀ M' : Matrix (Fin 4) (Fin 4) ℤ,
      apollonianSpinToSO g * M' = 1 → M' * apollonianSpinToSO g = 1 →
      apollonianSpinToSO g⁻¹ = M' := by
    intro g M' _ hM'g
    calc apollonianSpinToSO g⁻¹
        = 1 * apollonianSpinToSO g⁻¹ := (Matrix.one_mul _).symm
      _ = (M' * apollonianSpinToSO g) * apollonianSpinToSO g⁻¹ := by rw [hM'g]
      _ = M' * (apollonianSpinToSO g * apollonianSpinToSO g⁻¹) := Matrix.mul_assoc _ _ _
      _ = M' * apollonianSpinToSO (g * g⁻¹) := by rw [apollonianSpinToSO_mul]
      _ = M' * 1 := by rw [mul_inv_cancel, apollonianSpinToSO_one]
      _ = M' := Matrix.mul_one _
  have hg1_inv : apollonianSpinToSO g1⁻¹ = S2 * S1 :=
    hinv_eq g1 (S2 * S1) (by rw [apollonianSpinToSO_gen1]; decide)
      (by rw [apollonianSpinToSO_gen1]; decide)
  have hg2_inv : apollonianSpinToSO g2⁻¹ = S3 * S1 :=
    hinv_eq g2 (S3 * S1) (by rw [apollonianSpinToSO_gen2]; decide)
      (by rw [apollonianSpinToSO_gen2]; decide)
  have hg3_inv : apollonianSpinToSO g3⁻¹ = S4 * S1 :=
    hinv_eq g3 (S4 * S1) (by rw [apollonianSpinToSO_gen3]; decide)
      (by rw [apollonianSpinToSO_gen3]; decide)
  induction hM using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨g1, apollonianSpinToSO_gen1⟩
    · refine ⟨g1⁻¹ * g2, ?_⟩
      rw [apollonianSpinToSO_mul, hg1_inv, apollonianSpinToSO_gen2]; decide
    · refine ⟨g2⁻¹ * g3, ?_⟩
      rw [apollonianSpinToSO_mul, hg2_inv, apollonianSpinToSO_gen3]; decide
    · exact ⟨g1⁻¹, hg1_inv⟩
    · refine ⟨g2⁻¹ * g1, ?_⟩
      rw [apollonianSpinToSO_mul, hg2_inv, apollonianSpinToSO_gen1]; decide
    · refine ⟨g3⁻¹ * g2, ?_⟩
      rw [apollonianSpinToSO_mul, hg3_inv, apollonianSpinToSO_gen2]; decide
  | one => exact ⟨1, apollonianSpinToSO_one⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨gx, rfl⟩ := ihx
    obtain ⟨gy, rfl⟩ := ihy
    exact ⟨gx * gy, apollonianSpinToSO_mul gx gy⟩

/-- **Gasket Curvature Membership**: for every `g ∈ apollonianSpinGroup`, every coordinate
`(apollonianSpinToSO g *ᵥ v₀) i` belongs to `gasketCurvatures v₀`. -/
theorem apollonianSpinToSO_curv_mem (v₀ : Fin 4 → ℤ) (g : apollonianSpinGroup) (i : Fin 4) :
    (apollonianSpinToSO g *ᵥ v₀) i ∈ gasketCurvatures v₀ :=
  ⟨apollonianSpinToSO g, apollonianSpinToSO_mem_apollonianMonoid g, i, rfl⟩

/-- **Congruence Factorization for Odd Moduli**: for every odd modulus `q` and any
`g₁, g₂ ∈ apollonianSpinGroup` with `sl2GaussianMod q g₁.val = sl2GaussianMod q g₂.val`,
their spin images in `SO_F(ℤ)` are entrywise congruent modulo `q`. -/
theorem apollonianSpinToSO_modEq_of_sl2GaussianMod_eq (q : ℕ) (hq_odd : Odd q)
    (g₁ g₂ : apollonianSpinGroup)
    (hmod : sl2GaussianMod q g₁.val = sl2GaussianMod q g₂.val) (i j : Fin 4) :
    apollonianSpinToSO g₁ i j ≡ apollonianSpinToSO g₂ i j [ZMOD q] := by
  let φ := gaussianToZiMod q
  let u₁ := varjuConjU * g₁.val.val * varjuConjUInv
  let u₂ := varjuConjU * g₂.val.val * varjuConjUInv
  have hg_map : g₁.val.val.map φ = g₂.val.val.map φ := congr_arg Subtype.val hmod
  have hu_map : u₁.map φ = u₂.map φ := by
    dsimp only [u₁, u₂]
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, hg_map]
  have hu_re : ∀ r c : Fin 2, ((u₁ r c).re : ZMod q) = ((u₂ r c).re : ZMod q) := fun r c ↦
    congr_arg ZiMod.re (congr_fun (congr_fun hu_map r) c)
  have hu_im : ∀ r c : Fin 2, ((u₁ r c).im : ZMod q) = ((u₂ r c).im : ZMod q) := fun r c ↦
    congr_arg ZiMod.im (congr_fun (congr_fun hu_map r) c)
  have h0mod : ∀ r c : Fin 4,
      ((spinIota0Int u₁ r c : ℤ) : ZMod q) = ((spinIota0Int u₂ r c : ℤ) : ZMod q) := by
    intro r c
    fin_cases r <;> fin_cases c <;>
      simp only [spinIota0Int, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val', Matrix.cons_val_fin_one,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      push_cast <;>
      simp only [hu_re, hu_im]
  have h4mod : spinIota4Int g₁.val.val i j ≡ spinIota4Int g₂.val.val i j [ZMOD q] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [spinIota4Int, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    exact h0mod l k
  have h4eq1 : 4 * apollonianSpinToSO g₁ i j = spinIota4Int g₁.val.val i j :=
    congr_fun (congr_fun (four_smul_apollonianSpinToSO g₁) i) j
  have h4eq2 : 4 * apollonianSpinToSO g₂ i j = spinIota4Int g₂.val.val i j :=
    congr_fun (congr_fun (four_smul_apollonianSpinToSO g₂) i) j
  rw [← h4eq1, ← h4eq2] at h4mod
  have hcop : IsCoprime (q : ℤ) (4 : ℤ) := by
    have hnat : Nat.Coprime q 4 := by
      have h2 : Nat.Coprime q 2 := Nat.coprime_two_right.mpr hq_odd
      simpa using h2.pow_right 2
    exact_mod_cast hnat.isCoprime
  rw [Int.modEq_iff_dvd] at h4mod ⊢
  have hdvd : (q : ℤ) ∣ 4 * (apollonianSpinToSO g₂ i j - apollonianSpinToSO g₁ i j) := by
    simpa [mul_sub] using h4mod
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- **Orbit Curvature Congruence Factorization**: for every odd modulus `q` and any
`g₁, g₂ ∈ apollonianSpinGroup` in the same `varjuGammaBar q` coset,
`(apollonianSpinToSO g₁ *ᵥ v₀) i ≡ (apollonianSpinToSO g₂ *ᵥ v₀) i [ZMOD q]`. -/
theorem apollonianSpinToSO_curv_modEq (q : ℕ) (hq_odd : Odd q) (v₀ : Fin 4 → ℤ)
    (g₁ g₂ : apollonianSpinGroup)
    (hmod : sl2GaussianMod q g₁.val = sl2GaussianMod q g₂.val) (i : Fin 4) :
    (apollonianSpinToSO g₁ *ᵥ v₀) i ≡ (apollonianSpinToSO g₂ *ᵥ v₀) i [ZMOD q] := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  refine ((((apollonianSpinToSO_modEq_of_sl2GaussianMod_eq q hq_odd g₁ g₂ hmod i 0).mul_right _).add
    ((apollonianSpinToSO_modEq_of_sl2GaussianMod_eq q hq_odd g₁ g₂ hmod i 1).mul_right _)).add
    ((apollonianSpinToSO_modEq_of_sl2GaussianMod_eq q hq_odd g₁ g₂ hmod i 2).mul_right _)).add
    ((apollonianSpinToSO_modEq_of_sl2GaussianMod_eq q hq_odd g₁ g₂ hmod i 3).mul_right _)

private lemma spinIota0Int_entry_abs_le (u : Matrix (Fin 2) (Fin 2) GaussianInt) (r c : Fin 4) :
    |(spinIota0Int u r c : ℝ)| ≤
      2 * (((u 0 0).re : ℝ) ^ 2 + ((u 0 0).im : ℝ) ^ 2 +
        ((u 0 1).re : ℝ) ^ 2 + ((u 0 1).im : ℝ) ^ 2 +
        ((u 1 0).re : ℝ) ^ 2 + ((u 1 0).im : ℝ) ^ 2 +
        ((u 1 1).re : ℝ) ^ 2 + ((u 1 1).im : ℝ) ^ 2) := by
  set x0 : ℝ := ((u 0 0).re : ℝ)
  set x1 : ℝ := ((u 0 0).im : ℝ)
  set x2 : ℝ := ((u 0 1).re : ℝ)
  set x3 : ℝ := ((u 0 1).im : ℝ)
  set x4 : ℝ := ((u 1 0).re : ℝ)
  set x5 : ℝ := ((u 1 0).im : ℝ)
  set x6 : ℝ := ((u 1 1).re : ℝ)
  set x7 : ℝ := ((u 1 1).im : ℝ)
  set S' : ℝ := x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2 + x6 ^ 2 + x7 ^ 2
  have hxy : ∀ p q : ℝ, |p * q| ≤ (p ^ 2 + q ^ 2) / 2 := fun p q ↦ by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (p - q), sq_nonneg (p + q)]
  have hsum2 : ∀ p q : ℝ, |p + q| ≤ |p| + |q| := abs_add_le
  have hsub2 : ∀ p q : ℝ, |p - q| ≤ |p| + |q| := abs_sub
  have hnn : ∀ x : ℝ, 0 ≤ x ^ 2 := sq_nonneg
  fin_cases r <;> fin_cases c <;>
    simp only [spinIota0Int, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    push_cast <;>
    change _ ≤ 2 * S'
  · rw [abs_of_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]
    nlinarith [hnn x2, hnn x3, hnn x4, hnn x5, hnn x6, hnn x7]
  · linarith [hsum2 (x0 * x2) (x1 * x3), hxy x0 x2, hxy x1 x3,
      hnn x0, hnn x1, hnn x2, hnn x3, hnn x4, hnn x5, hnn x6, hnn x7]
  · linarith [hsub2 (x0 * x3) (x2 * x1), hxy x0 x3, hxy x2 x1,
      hnn x0, hnn x1, hnn x2, hnn x3, hnn x4, hnn x5, hnn x6, hnn x7]
  · rw [abs_neg, abs_of_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]
    nlinarith [hnn x0, hnn x1, hnn x4, hnn x5, hnn x6, hnn x7]
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hsum2 (x0 * x4) (x1 * x5), hxy x0 x4, hxy x1 x5,
      hnn x0, hnn x1, hnn x2, hnn x3, hnn x4, hnn x5, hnn x6, hnn x7]
  · have h1 := hsum2 (x2 * x4 + x0 * x6 + x3 * x5) (x1 * x7)
    have h2 := hsum2 (x2 * x4 + x0 * x6) (x3 * x5)
    have h3 := hsum2 (x2 * x4) (x0 * x6)
    linarith [hxy x2 x4, hxy x0 x6, hxy x3 x5, hxy x1 x7,
      hnn x0, hnn x1, hnn x2, hnn x3, hnn x4, hnn x5, hnn x6, hnn x7]
  · have h1 := hsum2 (-x6 * x1 + x4 * x3 - x2 * x5) (x0 * x7)
    have h2 := hsub2 (-x6 * x1 + x4 * x3) (x2 * x5)
    have h3 : |-x6 * x1 + x4 * x3| ≤ |x6 * x1| + |x4 * x3| :=
      (hsum2 (-x6 * x1) (x4 * x3)).trans (by rw [neg_mul, abs_neg])
    linarith [hxy x6 x1, hxy x4 x3, hxy x2 x5, hxy x0 x7,
      hnn x0, hnn x1, hnn x2, hnn x3, hnn x4, hnn x5, hnn x6, hnn x7]
  · rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hsum2 (x2 * x6) (x3 * x7), hxy x2 x6, hxy x3 x7,
      hnn x0, hnn x1, hnn x2, hnn x3, hnn x4, hnn x5, hnn x6, hnn x7]
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hsub2 (x4 * x1) (x0 * x5), hxy x4 x1, hxy x0 x5,
      hnn x0, hnn x1, hnn x2, hnn x3, hnn x4, hnn x5, hnn x6, hnn x7]
  · have h1 := hsub2 (x6 * x1 + x4 * x3 - x2 * x5) (x0 * x7)
    have h2 := hsub2 (x6 * x1 + x4 * x3) (x2 * x5)
    have h3 := hsum2 (x6 * x1) (x4 * x3)
    linarith [hxy x6 x1, hxy x4 x3, hxy x2 x5, hxy x0 x7,
      hnn x0, hnn x1, hnn x2, hnn x3, hnn x4, hnn x5, hnn x6, hnn x7]
  · have h1 := hsum2 (-x2 * x4 + x0 * x6 - x3 * x5) (x1 * x7)
    have h2 := hsub2 (-x2 * x4 + x0 * x6) (x3 * x5)
    have h3 : |-x2 * x4 + x0 * x6| ≤ |x2 * x4| + |x0 * x6| :=
      (hsum2 (-x2 * x4) (x0 * x6)).trans (by rw [neg_mul, abs_neg])
    linarith [hxy x2 x4, hxy x0 x6, hxy x3 x5, hxy x1 x7,
      hnn x0, hnn x1, hnn x2, hnn x3, hnn x4, hnn x5, hnn x6, hnn x7]
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hsub2 (x2 * x7) (x6 * x3), hxy x2 x7, hxy x6 x3,
      hnn x0, hnn x1, hnn x2, hnn x3, hnn x4, hnn x5, hnn x6, hnn x7]
  · rw [abs_neg, abs_of_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]
    nlinarith [hnn x0, hnn x1, hnn x2, hnn x3, hnn x6, hnn x7]
  · rw [abs_neg]
    linarith [hsum2 (x4 * x6) (x5 * x7), hxy x4 x6, hxy x5 x7,
      hnn x0, hnn x1, hnn x2, hnn x3, hnn x4, hnn x5, hnn x6, hnn x7]
  · linarith [hsub2 (x6 * x5) (x4 * x7), hxy x6 x5, hxy x4 x7,
      hnn x0, hnn x1, hnn x2, hnn x3, hnn x4, hnn x5, hnn x6, hnn x7]
  · rw [abs_of_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))]
    nlinarith [hnn x0, hnn x1, hnn x2, hnn x3, hnn x4, hnn x5]

/-- **Entrywise Archimedean Bound**: every entry of `apollonianSpinToSO g` is bounded in absolute
value by `2048 * sl2NormSq (sl2GaussianToComplex g.val)`. -/
theorem apollonianSpinToSO_entry_abs_le (g : apollonianSpinGroup) (i j : Fin 4) :
    |(apollonianSpinToSO g i j : ℝ)| ≤ 2048 * sl2NormSq (sl2GaussianToComplex g.val) := by
  have hnorm := sl2NormSq_sl2GaussianToComplex g.val
  set a0 : ℝ := ((g.val.val 0 0).re : ℝ)
  set a1 : ℝ := ((g.val.val 0 0).im : ℝ)
  set b0 : ℝ := ((g.val.val 0 1).re : ℝ)
  set b1 : ℝ := ((g.val.val 0 1).im : ℝ)
  set c0 : ℝ := ((g.val.val 1 0).re : ℝ)
  set c1 : ℝ := ((g.val.val 1 0).im : ℝ)
  set d0 : ℝ := ((g.val.val 1 1).re : ℝ)
  set d1 : ℝ := ((g.val.val 1 1).im : ℝ)
  set S : ℝ := a0 ^ 2 + a1 ^ 2 + b0 ^ 2 + b1 ^ 2 + c0 ^ 2 + c1 ^ 2 + d0 ^ 2 + d1 ^ 2
  have hS_eq : sl2NormSq (sl2GaussianToComplex g.val) = S := hnorm
  rw [hS_eq]
  have h4eq : (4 : ℝ) * (apollonianSpinToSO g i j : ℝ) = (spinIota4Int g.val.val i j : ℝ) := by
    exact_mod_cast congr_fun (congr_fun (four_smul_apollonianSpinToSO g) i) j
  let u := varjuConjU * g.val.val * varjuConjUInv
  have hu_norm :
      ((u 0 0).re : ℝ) ^ 2 + ((u 0 0).im : ℝ) ^ 2 +
      ((u 0 1).re : ℝ) ^ 2 + ((u 0 1).im : ℝ) ^ 2 +
      ((u 1 0).re : ℝ) ^ 2 + ((u 1 0).im : ℝ) ^ 2 +
      ((u 1 1).re : ℝ) ^ 2 + ((u 1 1).im : ℝ) ^ 2 ≤ 16 * S := by
    have hu00 : u 0 0 = g.val.val 0 0 + g.val.val 1 0 := by
      simp only [u, Matrix.mul_apply, Fin.sum_univ_two, varjuConjU, varjuConjUInv,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
        Matrix.cons_val_fin_one]
      ring
    have hu01 : u 0 1 = (g.val.val 0 0 + g.val.val 1 0) * ⟨0, -1⟩ +
        (g.val.val 0 1 + g.val.val 1 1) * ⟨0, 1⟩ := by
      simp only [u, Matrix.mul_apply, Fin.sum_univ_two, varjuConjU, varjuConjUInv,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
        Matrix.cons_val_fin_one]
      ring
    have hu10 : u 1 0 = ⟨0, -1⟩ * g.val.val 1 0 := by
      simp only [u, Matrix.mul_apply, Fin.sum_univ_two, varjuConjU, varjuConjUInv,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
        Matrix.cons_val_fin_one]
      ring
    have hu11 : u 1 1 = ⟨0, -1⟩ * g.val.val 1 0 * ⟨0, -1⟩ + ⟨0, -1⟩ * g.val.val 1 1 * ⟨0, 1⟩ := by
      simp only [u, Matrix.mul_apply, Fin.sum_univ_two, varjuConjU, varjuConjUInv,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
        Matrix.cons_val_fin_one]
      ring
    have hexp :
        ((u 0 0).re : ℝ) ^ 2 + ((u 0 0).im : ℝ) ^ 2 +
        ((u 0 1).re : ℝ) ^ 2 + ((u 0 1).im : ℝ) ^ 2 +
        ((u 1 0).re : ℝ) ^ 2 + ((u 1 0).im : ℝ) ^ 2 +
        ((u 1 1).re : ℝ) ^ 2 + ((u 1 1).im : ℝ) ^ 2 =
        (a0 + c0) ^ 2 + (a1 + c1) ^ 2 +
        (a1 + c1 - b1 - d1) ^ 2 + (b0 + d0 - a0 - c0) ^ 2 +
        c1 ^ 2 + c0 ^ 2 + (c0 - d0) ^ 2 + (c1 - d1) ^ 2 := by
      rw [hu00, hu01, hu10, hu11]
      simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul]
      push_cast
      dsimp only [a0, a1, b0, b1, c0, c1, d0, d1]
      ring
    rw [hexp]
    have h2sq : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := fun x y ↦ by
      nlinarith [sq_nonneg (x - y)]
    have h2sub : ∀ x y : ℝ, (x - y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := fun x y ↦ by
      nlinarith [sq_nonneg (x + y)]
    have h4sq : ∀ x y z w : ℝ, (x + y - z - w) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by
      intro x y z w
      have h1 := h2sub (x + y) (z + w)
      have h2 := h2sq x y
      have h3 := h2sq z w
      have heq : x + y - z - w = (x + y) - (z + w) := by ring
      rw [heq]; linarith
    have h1 := h2sq a0 c0
    have h2 := h2sq a1 c1
    have h3 := h4sq a1 c1 b1 d1
    have h4 := h4sq b0 d0 a0 c0
    have h5 := h2sub c0 d0
    have h6 := h2sub c1 d1
    linarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg b0, sq_nonneg b1,
      sq_nonneg c0, sq_nonneg c1, sq_nonneg d0, sq_nonneg d1]
  have hM0 : ∀ r c : Fin 4, |(spinIota0Int u r c : ℝ)| ≤ 32 * S := fun r c ↦
    (spinIota0Int_entry_abs_le u r c).trans (by linarith)
  have hJ : ∀ r c : Fin 4, |(spinConjJ r c : ℝ)| ≤ 4 := by
    intro r c
    fin_cases r <;> fin_cases c <;>
      simp [spinConjJ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three]
  have hJinv : ∀ r c : Fin 4, |(spinConjJInv4 r c : ℝ)| ≤ 4 := by
    intro r c
    fin_cases r <;> fin_cases c <;>
      simp [spinConjJInv4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three] <;> norm_num
  have h4abs : |(spinIota4Int g.val.val i j : ℝ)| ≤ 8192 * S := by
    have hexpand : (spinIota4Int g.val.val i j : ℝ) =
        ∑ k : Fin 4, ∑ l : Fin 4,
          (spinConjJ i l : ℝ) * (spinIota0Int u l k : ℝ) * (spinConjJInv4 k j : ℝ) := by
      simp only [spinIota4Int, u, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    rw [hexpand]
    have hstep1 : |∑ k : Fin 4, ∑ l : Fin 4,
          (spinConjJ i l : ℝ) * (spinIota0Int u l k : ℝ) * (spinConjJInv4 k j : ℝ)| ≤
        ∑ k : Fin 4, ∑ l : Fin 4,
          |(spinConjJ i l : ℝ) * (spinIota0Int u l k : ℝ) * (spinConjJInv4 k j : ℝ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _
    have hS_nn : 0 ≤ S := by positivity
    have hterm : ∀ k l : Fin 4,
        |(spinConjJ i l : ℝ) * (spinIota0Int u l k : ℝ) * (spinConjJInv4 k j : ℝ)| ≤
          4 * (32 * S) * 4 := by
      intro k l
      rw [abs_mul, abs_mul]
      have h1 := hJ i l
      have h2 := hM0 l k
      have h3 := hJinv k j
      gcongr
    have hstep2 : ∑ k : Fin 4, ∑ l : Fin 4,
          |(spinConjJ i l : ℝ) * (spinIota0Int u l k : ℝ) * (spinConjJInv4 k j : ℝ)| ≤
        ∑ _k : Fin 4, ∑ _l : Fin 4, (4 * (32 * S) * 4) :=
      Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hterm k l
    have hconst : ∑ _k : Fin 4, ∑ _l : Fin 4, (4 * (32 * S) * 4) = 8192 * S := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    linarith [hstep1, hstep2, hconst]
  have h4pos : |(4 : ℝ) * (apollonianSpinToSO g i j : ℝ)| =
      4 * |(apollonianSpinToSO g i j : ℝ)| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [h4eq] at h4pos
  linarith

/-- **Archimedean Curvature Bound for the Full Apollonian Spin Group**:
`|((apollonianSpinToSO g *ᵥ v₀) i : ℝ)| ≤ 2048 * (∑ j, |(v₀ j : ℝ)|) * sl2NormSq g`. -/
theorem apollonianSpinToSO_curv_abs_le (v₀ : Fin 4 → ℤ) (g : apollonianSpinGroup) (i : Fin 4) :
    |((apollonianSpinToSO g *ᵥ v₀) i : ℝ)| ≤
      (2048 * ∑ j : Fin 4, |(v₀ j : ℝ)|) * sl2NormSq (sl2GaussianToComplex g.val) := by
  have hmul : ((apollonianSpinToSO g *ᵥ v₀) i : ℝ) =
      ∑ j : Fin 4, (apollonianSpinToSO g i j : ℝ) * (v₀ j : ℝ) := by
    simp [Matrix.mulVec, dotProduct]
  rw [hmul]
  calc |∑ j : Fin 4, (apollonianSpinToSO g i j : ℝ) * (v₀ j : ℝ)|
      ≤ ∑ j : Fin 4, |(apollonianSpinToSO g i j : ℝ) * (v₀ j : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin 4, |(apollonianSpinToSO g i j : ℝ)| * |(v₀ j : ℝ)| := by
        refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : Fin 4, (2048 * sl2NormSq (sl2GaussianToComplex g.val)) * |(v₀ j : ℝ)| :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (apollonianSpinToSO_entry_abs_le g i j) (abs_nonneg _)
    _ = (2048 * ∑ j : Fin 4, |(v₀ j : ℝ)|) * sl2NormSq (sl2GaussianToComplex g.val) := by
        rw [← Finset.mul_sum]
        ring

end Papers.arxiv_1205_4416
