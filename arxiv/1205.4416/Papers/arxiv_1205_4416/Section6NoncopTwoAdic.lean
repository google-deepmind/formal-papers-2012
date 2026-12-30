/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.Section6NoncopDensity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6 2-Adic Vanishing & Uniform Non-Coprime Singular-Series Bound

Completes `Section6NoncopDensity` by proving:
- `apollonianNoncopLocalDensity0_pow_two_eq_zero`: unconditional 2-adic vanishing
  `apollonianNoncopLocalDensity0 v₀ x y n (2 ^ k) = 0` for every `k ≥ 12` and every `(x, y) ∈ ℤ × ℤ`
  via normality of `ker(SL₂(ZiMod (4 * 2^k)) → SL₂(ZiMod (2^8))) ≤ varjuGammaBar (4 * 2^k)`, and
- `noncoprime_localDensity_sum_norm_le`: for every `ε > 0`, there exists `C_σ > 0` such that
  for every `n ≥ 1`, `Q₀ ≥ 1`, primitive Descartes quadruple `v₀`, and **every** `(x, y) ∈ ℤ × ℤ`,
  $$\left\|\sum_{1 \le q < Q_0} \sigma_q(v_0, x, y, n)\right\| \le C_\sigma \cdot n^\varepsilon.$$
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix

/-! ### 1. 2-Adic Prime-Power Vanishing for Arbitrary `(x, y) ∈ ℤ × ℤ` -/

private lemma ncLieMat_eq_p2LieMat (m : Fin 6) : ncLieMat m = p2LieMat m := by
  fin_cases m <;> decide

private lemma ncLieMat_even (m : Fin 6) (r c : Fin 4) : (2 : ℤ) ∣ ncLieMat m r c := by
  fin_cases m <;> fin_cases r <;> fin_cases c <;> decide

private lemma sl2ZiReduce_ker_mem_varjuGammaBar_pow_two {k : ℕ} (hk : 6 ≤ k)
    (g : SpecialLinearGroup (Fin 2) (ZiMod (4 * 2 ^ k)))
    (hred : sl2ZiReduce (show 2 ^ 8 ∣ 4 * 2 ^ k by
      rw [show 4 * 2 ^ k = 2 ^ (k + 2) by ring]; exact pow_dvd_pow 2 (by omega)) g = 1) :
    g ∈ varjuGammaBar (4 * 2 ^ k) := by
  have hpow : 4 * 2 ^ k = 2 ^ (k + 2) := by ring
  have hmem : ∀ (N : ℕ) (hN : N = 2 ^ (k + 2))
      (x : SpecialLinearGroup (Fin 2) (ZiMod N)),
      sl2ZiReduce (show 2 ^ 8 ∣ N by rw [hN]; exact pow_dvd_pow 2 (by omega)) x = 1 →
      x ∈ varjuGammaBar N := by
    intro N hN x hx
    subst hN
    refine sl2ZiProj_ker_mem_varjuGammaBar_pow_two (by omega : 8 ≤ k + 2) ?_
    apply Subtype.ext
    ext r c
    · have h1 := congrArg (fun M : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ 8)) ↦ (M.val r c).re) hx
      simpa [sl2ZiProj, sl2ZiReduce, ziCastPow, ziModReduce] using h1
    · have h1 := congrArg (fun M : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ 8)) ↦ (M.val r c).im) hx
      simpa [sl2ZiProj, sl2ZiReduce, ziCastPow, ziModReduce] using h1
  exact hmem (4 * 2 ^ k) hpow g hred

private def ncShiftElem2S0 {k a : ℕ} (h2a : k + 2 ≤ 2 * a) (m : Fin 6) (b : ℕ) :
    SpecialLinearGroup (Fin 2) (ZiMod (4 * 2 ^ k)) :=
  let t : ℤ := (b : ℤ) * ((2 ^ a : ℕ) : ℤ)
  have ht2 : ((4 * 2 ^ k : ℕ) : ℤ) ∣ t ^ 2 := by
    dsimp only [t]; rw [mul_pow]
    refine dvd_mul_of_dvd_right ?_ _
    exact_mod_cast (show 4 * 2 ^ k ∣ (2 ^ a) ^ 2 by
      rw [show 4 * 2 ^ k = 2 ^ (k + 2) by ring, ← pow_mul]
      exact pow_dvd_pow 2 (by omega))
  ⟨ncShiftMat (4 * 2 ^ k) t m, ncShiftMat_det (4 * 2 ^ k) t ht2 m⟩

private lemma ncShiftElem2S0_red {k a : ℕ} (hk : 6 ≤ k) (ha8 : 8 ≤ a)
    (h2a : k + 2 ≤ 2 * a) (m : Fin 6) (b : ℕ) :
    sl2ZiReduce (show 2 ^ 8 ∣ 4 * 2 ^ k by
      rw [show 4 * 2 ^ k = 2 ^ (k + 2) by ring]; exact pow_dvd_pow 2 (by omega))
      (ncShiftElem2S0 h2a m b) = 1 := by
  have hdvd8 : 2 ^ 8 ∣ 4 * 2 ^ k := by
    rw [show 4 * 2 ^ k = 2 ^ (k + 2) by ring]; exact pow_dvd_pow 2 (by omega)
  exact Subtype.ext (ncShiftMat_red hdvd8 _ (dvd_mul_of_dvd_right
    (by exact_mod_cast pow_dvd_pow 2 ha8) _) m)

/-- Conjugated 2-adic infinitesimal shift element in `varjuGammaBar (4 * 2 ^ k)`. -/
private def ncShiftElem2 {k a : ℕ} (hk : 6 ≤ k) (ha8 : 8 ≤ a) (h2a : k + 2 ≤ 2 * a)
    (x y : ℤ) (m : Fin 6) (b : ℕ) : varjuGammaBar (4 * 2 ^ k) :=
  let Mq : SpecialLinearGroup (Fin 2) (ZiMod (4 * 2 ^ k)) :=
    sl2GaussianMod (4 * 2 ^ k) (noncopSpinMat x y)
  let s_conj : SpecialLinearGroup (Fin 2) (ZiMod (4 * 2 ^ k)) :=
    Mq⁻¹ * ncShiftElem2S0 h2a m b * Mq
  have hdvd8 : 2 ^ 8 ∣ 4 * 2 ^ k := by
    rw [show 4 * 2 ^ k = 2 ^ (k + 2) by ring]; exact pow_dvd_pow 2 (by omega)
  have hred_conj : sl2ZiReduce hdvd8 s_conj = 1 := by
    dsimp only [s_conj]
    rw [map_mul, map_mul, map_inv, ncShiftElem2S0_red hk ha8 h2a m b, mul_one, inv_mul_cancel]
  ⟨s_conj, sl2ZiReduce_ker_mem_varjuGammaBar_pow_two hk s_conj hred_conj⟩

private lemma ncShiftElem2_red {k a : ℕ} (hk : 6 ≤ k) (ha8 : 8 ≤ a) (h2a : k + 2 ≤ 2 * a)
    (x y : ℤ) (m : Fin 6) (b : ℕ) :
    sl2ZiReduce (show 2 ^ 8 ∣ 4 * 2 ^ k by
      rw [show 4 * 2 ^ k = 2 ^ (k + 2) by ring]; exact pow_dvd_pow 2 (by omega))
      (ncShiftElem2 hk ha8 h2a x y m b).val = 1 := by
  change sl2ZiReduce _ ((sl2GaussianMod (4 * 2 ^ k) (noncopSpinMat x y))⁻¹ *
    ncShiftElem2S0 h2a m b * sl2GaussianMod (4 * 2 ^ k) (noncopSpinMat x y)) = 1
  rw [map_mul, map_mul, map_inv, ncShiftElem2S0_red hk ha8 h2a m b, mul_one, inv_mul_cancel]

private lemma apollonianMonoid_preserves_descartesForm_nc2 {γ : Matrix (Fin 4) (Fin 4) ℤ}
    (hγ : γ ∈ apollonianMonoid) (v : Fin 4 → ℤ) :
    descartesForm (γ *ᵥ v) = descartesForm v := by
  induction hγ using Submonoid.closure_induction generalizing v with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · exact S1_preserves_descartesForm v
    · exact S2_preserves_descartesForm v
    · exact S3_preserves_descartesForm v
    · exact S4_preserves_descartesForm v
  | one => simp
  | mul x y _ _ ihx ihy => rw [← Matrix.mulVec_mulVec, ihx, ihy]

private lemma nc_pow_two_phase_shift {k a : ℕ} (hk : 12 ≤ k) (ha8 : 8 ≤ a)
    (ha_lo : k - 2 ≤ a) (h2a : k + 2 ≤ 2 * a)
    {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0) (x y : ℤ) (m : Fin 6)
    (g0 g : varjuGammaBar (4 * 2 ^ k))
    (hfib : sl2ZiReduce (show 2 ^ 8 ∣ 4 * 2 ^ k by
      rw [show 4 * 2 ^ k = 2 ^ (k + 2) by ring]; exact pow_dvd_pow 2 (by omega)) g.val =
      sl2ZiReduce (show 2 ^ 8 ∣ 4 * 2 ^ k by
      rw [show 4 * 2 ^ k = 2 ^ (k + 2) by ring]; exact pow_dvd_pow 2 (by omega)) g0.val)
    {c' : ℤ}
    (hc' : ((2 ^ a : ℕ) : ℤ) * ((ncLieMat m *ᵥ (noncopSpinSO x y *ᵥ
      (apollonianSpinToSO (apollonianSpinMod_surjective (4 * 2 ^ k) g0).choose *ᵥ
        (noncopSpinSign x y • v₀)))) (noncopSpinCoord x y)) =
      4 * (c' * ((2 ^ (k - 1) : ℕ) : ℤ)))
    (b : ℕ) :
    apollonianNoncopPhaseFull v₀ x y (2 ^ k) (ncShiftElem2 (by omega) ha8 h2a x y m b * g) ≡
      apollonianNoncopPhaseFull v₀ x y (2 ^ k) g +
        (b : ℤ) * c' * ((2 ^ (k - 1) : ℕ) : ℤ) [ZMOD (2 ^ k : ℕ)] := by
  have hdvd8 : 2 ^ 8 ∣ 4 * 2 ^ k := by
    rw [show 4 * 2 ^ k = 2 ^ (k + 2) by ring]; exact pow_dvd_pow 2 (by omega)
  let s : ℤ := noncopSpinSign x y
  let i₀ : Fin 4 := noncopSpinCoord x y
  let lift0 := (apollonianSpinMod_surjective (4 * 2 ^ k) g0).choose
  have hlift0 : apollonianSpinMod (4 * 2 ^ k) lift0 = g0 :=
    (apollonianSpinMod_surjective (4 * 2 ^ k) g0).choose_spec
  let v0g : Fin 4 → ℤ := noncopSpinSO x y *ᵥ (apollonianSpinToSO lift0 *ᵥ (s • v₀))
  let c2 : ℤ := (ncLieMat m *ᵥ v0g) i₀
  let liftg := (apollonianSpinMod_surjective (4 * 2 ^ k) g).choose
  have hlg : apollonianSpinMod (4 * 2 ^ k) liftg = g :=
    (apollonianSpinMod_surjective (4 * 2 ^ k) g).choose_spec
  let lifts := (apollonianSpinMod_surjective (4 * 2 ^ k)
    (ncShiftElem2 (by omega) ha8 h2a x y m b * g)).choose
  have hls : apollonianSpinMod (4 * 2 ^ k) lifts = ncShiftElem2 (by omega) ha8 h2a x y m b * g :=
    (apollonianSpinMod_surjective (4 * 2 ^ k)
      (ncShiftElem2 (by omega) ha8 h2a x y m b * g)).choose_spec
  let Mq : SpecialLinearGroup (Fin 2) (ZiMod (4 * 2 ^ k)) :=
    sl2GaussianMod (4 * 2 ^ k) (noncopSpinMat x y)
  let t : ℤ := (b : ℤ) * ((2 ^ a : ℕ) : ℤ)
  let S_int : Matrix (Fin 2) (Fin 2) GaussianInt :=
    varjuConjUInv * (1 + (⟨t, 0⟩ : GaussianInt) • ncSl2Basis m) * varjuConjU
  have hmod_mat : ((noncopSpinMat x y).val * lifts.val.val).map (gaussianToZiMod (4 * 2 ^ k)) =
      (S_int * ((noncopSpinMat x y).val * liftg.val.val)).map (gaussianToZiMod (4 * 2 ^ k)) := by
    have h1 : ((noncopSpinMat x y).val * lifts.val.val).map (gaussianToZiMod (4 * 2 ^ k)) =
        (noncopSpinMat x y).val.map (gaussianToZiMod (4 * 2 ^ k)) *
          lifts.val.val.map (gaussianToZiMod (4 * 2 ^ k)) := Matrix.map_mul
    have ha :
        (S_int * ((noncopSpinMat x y).val * liftg.val.val)).map (gaussianToZiMod (4 * 2 ^ k)) =
        S_int.map (gaussianToZiMod (4 * 2 ^ k)) *
          ((noncopSpinMat x y).val * liftg.val.val).map (gaussianToZiMod (4 * 2 ^ k)) :=
        Matrix.map_mul
    have hb : ((noncopSpinMat x y).val * liftg.val.val).map (gaussianToZiMod (4 * 2 ^ k)) =
        (noncopSpinMat x y).val.map (gaussianToZiMod (4 * 2 ^ k)) *
          liftg.val.val.map (gaussianToZiMod (4 * 2 ^ k)) := Matrix.map_mul
    rw [h1, ha, hb]
    have hl_val : lifts.val.val.map (gaussianToZiMod (4 * 2 ^ k)) =
        (ncShiftElem2 (by omega) ha8 h2a x y m b).val.val * g.val.val := by
      have := congrArg (fun z : varjuGammaBar (4 * 2 ^ k) ↦ z.val.val) hls
      simpa [apollonianSpinMod, sl2GaussianMod] using this
    have hg_val : liftg.val.val.map (gaussianToZiMod (4 * 2 ^ k)) = g.val.val := by
      have := congrArg (fun z : varjuGammaBar (4 * 2 ^ k) ↦ z.val.val) hlg
      simpa [apollonianSpinMod, sl2GaussianMod] using this
    have hM_val : (noncopSpinMat x y).val.map (gaussianToZiMod (4 * 2 ^ k)) = Mq.val := rfl
    have hS_val : S_int.map (gaussianToZiMod (4 * 2 ^ k)) = ncShiftMat (4 * 2 ^ k) t m := rfl
    rw [hl_val, hg_val, hM_val, hS_val]
    have hshift_val : (ncShiftElem2 (by omega) ha8 h2a x y m b).val.val =
        Mq⁻¹.val * ncShiftMat (4 * 2 ^ k) t m * Mq.val := rfl
    rw [hshift_val]
    have hMM : Mq.val * Mq⁻¹.val = 1 := by
      change (Mq * Mq⁻¹).val = 1; rw [mul_inv_cancel]; rfl
    calc Mq.val * (Mq⁻¹.val * ncShiftMat (4 * 2 ^ k) t m * Mq.val * g.val.val)
        = (Mq.val * Mq⁻¹.val) * ncShiftMat (4 * 2 ^ k) t m * (Mq.val * g.val.val) := by
          simp only [Matrix.mul_assoc]
      _ = ncShiftMat (4 * 2 ^ k) t m * (Mq.val * g.val.val) := by rw [hMM, Matrix.one_mul]
  have hdesc_s : descartesForm (apollonianSpinToSO lifts *ᵥ v₀) = 0 :=
    (apollonianMonoid_preserves_descartesForm_nc2
      (apollonianSpinToSO_mem_apollonianMonoid lifts) v₀).trans hdesc
  have hdesc_g : descartesForm (apollonianSpinToSO liftg *ᵥ v₀) = 0 :=
    (apollonianMonoid_preserves_descartesForm_nc2
      (apollonianSpinToSO_mem_apollonianMonoid liftg) v₀).trans hdesc
  obtain ⟨w₂, hw₂⟩ := spinIota4Int_ncShift_mulVec m t
    (noncopSpinSO x y * apollonianSpinToSO liftg)
    ((noncopSpinMat x y).val * liftg.val.val)
    (four_smul_noncopSpinSO_mul_apollonianSpinToSO x y liftg) (s • v₀)
  have h4_lhs : 4 * apollonianNoncopPhaseFull v₀ x y (2 ^ k)
      (ncShiftElem2 (by omega) ha8 h2a x y m b * g) =
      (spinIota4Int ((noncopSpinMat x y).val * lifts.val.val) *ᵥ (s • v₀)) i₀ := by
    change 4 * (parabolicQuad (apollonianSpinToSO lifts *ᵥ v₀) x y -
      (apollonianSpinToSO lifts *ᵥ v₀) 0) = _
    rw [← noncopSpinSO_mulVec_coord x y hdesc_s, ← Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      ← four_smul_noncopSpinSO_mul_apollonianSpinToSO x y lifts, Matrix.smul_mulVec]; rfl
  have h4_g : 4 * apollonianNoncopPhaseFull v₀ x y (2 ^ k) g =
      (4 : ℤ) * ((noncopSpinSO x y * apollonianSpinToSO liftg) *ᵥ (s • v₀)) i₀ := by
    change 4 * (parabolicQuad (apollonianSpinToSO liftg *ᵥ v₀) x y -
      (apollonianSpinToSO liftg *ᵥ v₀) 0) = _
    rw [← noncopSpinSO_mulVec_coord x y hdesc_g, ← Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  have h4_congr : 4 * apollonianNoncopPhaseFull v₀ x y (2 ^ k)
      (ncShiftElem2 (by omega) ha8 h2a x y m b * g) ≡
      4 * apollonianNoncopPhaseFull v₀ x y (2 ^ k) g +
        t * (ncLieMat m *ᵥ ((noncopSpinSO x y * apollonianSpinToSO liftg) *ᵥ (s • v₀))) i₀
        [ZMOD (4 * 2 ^ k : ℕ)] := by
    rw [h4_lhs]
    have hmod_vec : (spinIota4Int ((noncopSpinMat x y).val * lifts.val.val) *ᵥ (s • v₀)) i₀ ≡
        (spinIota4Int (S_int * ((noncopSpinMat x y).val * liftg.val.val)) *ᵥ (s • v₀)) i₀
          [ZMOD (4 * 2 ^ k : ℕ)] := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have hent := fun c ↦ spinIota4Int_modEq_of_sl2GaussianMod_eq _ _ hmod_mat i₀ c
      exact ((((hent 0).mul_right _).add ((hent 1).mul_right _)).add
        ((hent 2).mul_right _)).add ((hent 3).mul_right _)
    refine hmod_vec.trans ?_
    have hval := congrFun hw₂ i₀
    dsimp only [S_int]
    rw [hval, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, ← h4_g]
    have ht2_dvd : ((4 * 2 ^ k : ℕ) : ℤ) ∣ t ^ 2 * w₂ i₀ := by
      refine dvd_mul_of_dvd_left ?_ _
      dsimp only [t]; rw [mul_pow]; refine dvd_mul_of_dvd_right ?_ _
      exact_mod_cast (show 4 * 2 ^ k ∣ (2 ^ a) ^ 2 by
        rw [show 4 * 2 ^ k = 2 ^ (k + 2) by ring, ← pow_mul]; exact pow_dvd_pow 2 (by omega))
    exact Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr ht2_dvd)
  -- Since g ∈ fib, liftg ≡ lift0 (mod 4 * 2^6), so curvatures agree mod 2^6
  have hmod8_g0 : sl2GaussianMod (4 * 2 ^ 6) liftg.val = sl2GaussianMod (4 * 2 ^ 6) lift0.val := by
    have h256 : 4 * 2 ^ 6 = 2 ^ 8 := by norm_num
    have h1 : sl2GaussianMod (2 ^ 8) liftg.val = sl2GaussianMod (2 ^ 8) lift0.val := by
      rw [← sl2GaussianMod_reduce_nc hdvd8 liftg.val, ← sl2GaussianMod_reduce_nc hdvd8 lift0.val]
      have hlg_v : sl2GaussianMod (4 * 2 ^ k) liftg.val = g.val := congrArg Subtype.val hlg
      have hl0_v : sl2GaussianMod (4 * 2 ^ k) lift0.val = g0.val := congrArg Subtype.val hlift0
      rw [hlg_v, hl0_v, hfib]
    exact h256 ▸ h1
  have hc2_congr : (ncLieMat m *ᵥ ((noncopSpinSO x y * apollonianSpinToSO liftg) *ᵥ (s • v₀)))
      i₀ ≡ c2 [ZMOD (2 ^ 6 : ℕ)] := by
    have hcurv : ∀ l : Fin 4,
        ((noncopSpinSO x y * apollonianSpinToSO liftg) *ᵥ (s • v₀)) l ≡
          v0g l [ZMOD (2 ^ 6 : ℕ)] := by
      intro l
      dsimp only [v0g]
      rw [← Matrix.mulVec_mulVec (s • v₀) (noncopSpinSO x y) (apollonianSpinToSO liftg)]
      have hso : ∀ j : Fin 4, (apollonianSpinToSO liftg *ᵥ (s • v₀)) j ≡
          (apollonianSpinToSO lift0 *ᵥ (s • v₀)) j [ZMOD (2 ^ 6 : ℕ)] :=
        fun j ↦ apollonianSpinToSO_curv_modEq_four (2 ^ 6) (s • v₀) liftg lift0 hmod8_g0 j
      change (∑ j : Fin 4, noncopSpinSO x y l j * (apollonianSpinToSO liftg *ᵥ (s • v₀)) j) ≡
          (∑ j : Fin 4, noncopSpinSO x y l j * (apollonianSpinToSO lift0 *ᵥ (s • v₀)) j)
          [ZMOD (2 ^ 6 : ℕ)]
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      exact ((((hso 0).mul_left _).add ((hso 1).mul_left _)).add
        ((hso 2).mul_left _)).add ((hso 3).mul_left _)
    change (∑ j : Fin 4, ncLieMat m i₀ j *
        ((noncopSpinSO x y * apollonianSpinToSO liftg) *ᵥ (s • v₀)) j) ≡
        (∑ j : Fin 4, ncLieMat m i₀ j * v0g j) [ZMOD (2 ^ 6 : ℕ)]
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    exact ((((hcurv 0).mul_left _).add ((hcurv 1).mul_left _)).add
      ((hcurv 2).mul_left _)).add ((hcurv 3).mul_left _)
  have ht_c2 : t * (ncLieMat m *ᵥ ((noncopSpinSO x y * apollonianSpinToSO liftg) *ᵥ (s • v₀)))
      i₀ ≡ 4 * ((b : ℤ) * c' * ((2 ^ (k - 1) : ℕ) : ℤ)) [ZMOD (4 * 2 ^ k : ℕ)] := by
    have htc_eq : t * c2 = 4 * ((b : ℤ) * c' * ((2 ^ (k - 1) : ℕ) : ℤ)) := by
      dsimp only [t, c2, v0g]
      calc (b : ℤ) * ((2 ^ a : ℕ) : ℤ) * (ncLieMat m *ᵥ (noncopSpinSO x y *ᵥ
              (apollonianSpinToSO lift0 *ᵥ (s • v₀)))) i₀
          = (b : ℤ) * (((2 ^ a : ℕ) : ℤ) * (ncLieMat m *ᵥ (noncopSpinSO x y *ᵥ
              (apollonianSpinToSO lift0 *ᵥ (s • v₀)))) i₀) := by ring
        _ = (b : ℤ) * (4 * (c' * ((2 ^ (k - 1) : ℕ) : ℤ))) := by rw [hc']
        _ = 4 * ((b : ℤ) * c' * ((2 ^ (k - 1) : ℕ) : ℤ)) := by ring
    rw [← htc_eq, Int.modEq_iff_dvd]
    rw [Int.modEq_iff_dvd] at hc2_congr
    obtain ⟨r, hr⟩ := hc2_congr
    have hdvd_pow : 4 * 2 ^ k ∣ 2 ^ a * 2 ^ 6 := by
      rw [show 4 * 2 ^ k = 2 ^ (k + 2) by ring, ← pow_add]
      exact pow_dvd_pow 2 (by omega)
    obtain ⟨q0, hq0⟩ := hdvd_pow
    refine ⟨(b : ℤ) * (q0 : ℤ) * r, ?_⟩
    dsimp only [t]
    have hq0Z : ((2 ^ a : ℕ) : ℤ) * ((2 ^ 6 : ℕ) : ℤ) = ((4 * 2 ^ k : ℕ) : ℤ) * (q0 : ℤ) := by
      exact_mod_cast hq0
    linear_combination (b : ℤ) * ((2 ^ a : ℕ) : ℤ) * hr + (b : ℤ) * r * hq0Z
  have h4_all := h4_congr.trans (Int.ModEq.add_left _ ht_c2)
  rw [← mul_add, Int.modEq_iff_dvd] at h4_all
  rw [Int.modEq_iff_dvd]
  obtain ⟨r, hr⟩ := h4_all
  refine ⟨r, ?_⟩
  have h4mul : ((4 * 2 ^ k : ℕ) : ℤ) = 4 * ((2 ^ k : ℕ) : ℤ) := by push_cast; ring
  rw [h4mul] at hr
  linarith

/-- **2-Adic Prime-Power Vanishing for Arbitrary `(x, y) ∈ ℤ × ℤ`**:
for every `k ≥ 12`, primitive Descartes quadruple `v₀` at `2`, and arbitrary `(x, y) ∈ ℤ × ℤ`,
`apollonianNoncopLocalDensity0 v₀ x y n (2 ^ k) = 0`. -/
theorem apollonianNoncopLocalDensity0_pow_two_eq_zero {k : ℕ} (hk : 12 ≤ k)
    {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (hprim : ∃ j : Fin 4, ¬ (2 : ℤ) ∣ v₀ j) (x y n : ℤ) :
    apollonianNoncopLocalDensity0 v₀ x y n (2 ^ k) = 0 := by
  classical
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have : NeZero (4 * 2 ^ k) := ⟨by positivity⟩
  have : NeZero (2 ^ 8) := ⟨by norm_num⟩
  have : Finite (varjuGammaBar (4 * 2 ^ k)) := finite_varjuGammaBar_of_neZero _
  have : Finite (varjuGammaBar (2 ^ 8)) := finite_varjuGammaBar_of_neZero _
  let : Fintype (varjuGammaBar (4 * 2 ^ k)) := Fintype.ofFinite _
  let : Fintype (varjuGammaBar (2 ^ 8)) := Fintype.ofFinite _
  rw [apollonianNoncopLocalDensity0_eq v₀ x y n (by positivity)]
  unfold apollonianNoncopLocalDensity
  suffices hsum0 : ∑ γ₀ : varjuGammaBar (4 * 2 ^ k),
      ramanujanSum (2 ^ k) (apollonianNoncopPhaseFull v₀ x y (2 ^ k) γ₀ - n) = 0 by
    rw [hsum0, mul_zero]
  have hdvd8 : 2 ^ 8 ∣ 4 * 2 ^ k := by
    rw [show 4 * 2 ^ k = 2 ^ (k + 2) by ring]; exact pow_dvd_pow 2 (by omega)
  let red8 : varjuGammaBar (4 * 2 ^ k) → varjuGammaBar (2 ^ 8) := fun g ↦
    ⟨sl2ZiReduce hdvd8 g.val, sl2ZiReduce_mem_varjuGammaBar hdvd8 g.property⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := red8)
    (t := (Finset.univ : Finset (varjuGammaBar (2 ^ 8)))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_eq_zero fun gbar _ ↦ ?_
  let fib := Finset.univ.filter (fun g : varjuGammaBar (4 * 2 ^ k) ↦ red8 g = gbar)
  by_cases hne : fib.Nonempty
  · obtain ⟨g0, hg0⟩ := hne
    have hg0_eq : red8 g0 = gbar := (Finset.mem_filter.mp hg0).2
    let lift0 := (apollonianSpinMod_surjective (4 * 2 ^ k) g0).choose
    let s : ℤ := noncopSpinSign x y
    let i₀ : Fin 4 := noncopSpinCoord x y
    let v0g : Fin 4 → ℤ := noncopSpinSO x y *ᵥ (apollonianSpinToSO lift0 *ᵥ (s • v₀))
    have hs_unit : s = 1 ∨ s = -1 := by
      dsimp only [s, noncopSpinSign]; split_ifs <;> simp
    have hv0g_desc : descartesForm v0g = 0 := by
      dsimp only [v0g]
      rw [descartesForm_noncopSpinSO,
        apollonianMonoid_preserves_descartesForm_nc2
          (apollonianSpinToSO_mem_apollonianMonoid lift0)]
      have hds : descartesForm (s • v₀) = s ^ 2 * descartesForm v₀ := by
        simp only [descartesForm, Pi.smul_apply, smul_eq_mul]; ring
      rw [hds, hdesc, mul_zero]
    have hv0g_prim : ∃ j : Fin 4, ¬ (2 : ℤ) ∣ v0g j := by
      apply noncopSpinSO_preserves_prim x y
      have hprim_s : ∃ j : Fin 4, ¬ (2 : ℤ) ∣ (s • v₀) j := by
        obtain ⟨j, hj⟩ := hprim
        refine ⟨j, fun hd ↦ hj ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul] at hd
        rcases hs_unit with hs1 | hs1 <;> rw [hs1] at hd
        · simpa using hd
        · exact dvd_neg.mp (by simpa using hd)
      by_contra hall
      push Not at hall
      obtain ⟨j, hj⟩ := hprim_s
      apply hj
      have hinv : apollonianSpinToSO lift0⁻¹ * apollonianSpinToSO lift0 = 1 := by
        rw [← apollonianSpinToSO_mul, inv_mul_cancel, apollonianSpinToSO_one]
      have hv_eq : s • v₀ =
          apollonianSpinToSO lift0⁻¹ *ᵥ (apollonianSpinToSO lift0 *ᵥ (s • v₀)) := by
        rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
      rw [hv_eq]
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.dvd_sum fun l _ ↦ dvd_mul_of_dvd_right (hall l) _
    obtain ⟨m, hm⟩ := descartes_p2_lie_deriv_not_dvd_16 v0g hv0g_desc hv0g_prim i₀
    rw [← ncLieMat_eq_p2LieMat m] at hm
    let c2 : ℤ := (ncLieMat m *ᵥ v0g) i₀
    have hc2_even : (2 : ℤ) ∣ c2 := by
      dsimp only [c2, Matrix.mulVec, dotProduct]
      exact Finset.dvd_sum fun l _ ↦ dvd_mul_of_dvd_left (ncLieMat_even m i₀ l) _
    -- Pick a ∈ {k, k-1, k-2} and odd c' so 2^a * c2 = 4 * (c' * 2^(k-1))
    have hex_a : ∃ (a : ℕ) (c' : ℤ), 8 ≤ a ∧ k - 2 ≤ a ∧ k + 2 ≤ 2 * a ∧ ¬ (2 : ℤ) ∣ c' ∧
        ((2 ^ a : ℕ) : ℤ) * c2 = 4 * (c' * ((2 ^ (k - 1) : ℕ) : ℤ)) := by
      by_cases h4 : (4 : ℤ) ∣ c2
      · by_cases h8 : (8 : ℤ) ∣ c2
        · obtain ⟨c', hc'⟩ := h8
          refine ⟨k - 2, c', by omega, by omega, by omega, fun hd ↦ hm ?_, ?_⟩
          · obtain ⟨r, hr⟩ := hd; exact ⟨r, by change c2 = 16 * r; rw [hc', hr]; ring⟩
          · have h2k : ((2 ^ (k - 1) : ℕ) : ℤ) = 2 * ((2 ^ (k - 2) : ℕ) : ℤ) := by
              have : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
                conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ, mul_comm]
              exact_mod_cast this
            rw [hc', h2k]; ring
        · obtain ⟨c', hc'⟩ := h4
          refine ⟨k - 1, c', by omega, by omega, by omega, fun hd ↦ h8 ?_, ?_⟩
          · obtain ⟨r, hr⟩ := hd; exact ⟨r, by rw [hc', hr]; ring⟩
          · rw [hc']; ring
      · obtain ⟨c', hc'⟩ := hc2_even
        refine ⟨k, c', by omega, by omega, by omega, fun hd ↦ h4 ?_, ?_⟩
        · obtain ⟨r, hr⟩ := hd; exact ⟨r, by rw [hc', hr]; ring⟩
        · have h2k : ((2 ^ k : ℕ) : ℤ) = 2 * ((2 ^ (k - 1) : ℕ) : ℤ) := by
            have : 2 ^ k = 2 * 2 ^ (k - 1) := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
            exact_mod_cast this
          rw [hc', h2k]; ring
    obtain ⟨a, c', ha8, ha_lo, h2a, hc'_odd, hc'_eq⟩ := hex_a
    set f : varjuGammaBar (4 * 2 ^ k) → ℂ := fun g ↦
      ramanujanSum (2 ^ k) (apollonianNoncopPhaseFull v₀ x y (2 ^ k) g - n)
    set se : ℕ → varjuGammaBar (4 * 2 ^ k) := ncShiftElem2 (by omega) ha8 h2a x y m
    have hred_shift : ∀ b : ℕ, red8 (se b) = 1 := fun b ↦
      Subtype.ext (ncShiftElem2_red (by omega) ha8 h2a x y m b)
    have hbij_b : ∀ b ∈ Finset.range 2, ∑ g ∈ fib, f (se b * g) = ∑ g ∈ fib, f g := by
      intro b _
      refine Finset.sum_bij (fun g _ ↦ se b * g) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro g hg
        rw [Finset.mem_filter] at hg ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hr : red8 (se b * g) = red8 (se b) * red8 g := by
          apply Subtype.ext; exact map_mul (sl2ZiReduce hdvd8) _ _
        rw [hr, hred_shift b, one_mul, hg.2]
      · intro g₁ _ g₂ _ h; exact mul_left_cancel h
      · intro g hg
        refine ⟨(se b)⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
        rw [Finset.mem_filter] at hg ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hr : red8 ((se b)⁻¹ * g) = (red8 (se b))⁻¹ * red8 g := by
          apply Subtype.ext
          change sl2ZiReduce hdvd8 ((se b).val⁻¹ * g.val) = (sl2ZiReduce hdvd8 (se b).val)⁻¹ * _
          rw [map_mul, map_inv]
        rw [hr, hred_shift b, inv_one, one_mul, hg.2]
    have h2sum : (2 : ℂ) * ∑ g ∈ fib, f g = 0 := by
      calc (2 : ℂ) * ∑ g ∈ fib, f g
          = ∑ b ∈ Finset.range 2, ∑ g ∈ fib, f (se b * g) := by
            rw [Finset.sum_congr rfl fun b hb ↦ hbij_b b hb, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]; norm_cast
        _ = ∑ g ∈ fib, ∑ b ∈ Finset.range 2, f (se b * g) := Finset.sum_comm
        _ = ∑ g ∈ fib, (0 : ℂ) := by
            refine Finset.sum_congr rfl fun g hg ↦ ?_
            have hfib : sl2ZiReduce hdvd8 g.val = sl2ZiReduce hdvd8 g0.val :=
              congrArg Subtype.val ((Finset.mem_filter.mp hg).2.trans hg0_eq.symm)
            have hcongr_b : ∑ b ∈ Finset.range 2, f (se b * g) =
                ∑ b ∈ Finset.range 2,
                  ramanujanSum (2 ^ k) ((apollonianNoncopPhaseFull v₀ x y (2 ^ k) g - n) +
                    (b : ℤ) * c' * ((2 ^ (k - 1) : ℕ) : ℤ)) := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              refine ramanujanSum_modEq h2k_pos ?_
              have hp := (nc_pow_two_phase_shift hk ha8 ha_lo h2a hdesc x y m g0 g
                hfib hc'_eq b).sub_right n
              have heq : apollonianNoncopPhaseFull v₀ x y (2 ^ k) g +
                  (b : ℤ) * c' * ((2 ^ (k - 1) : ℕ) : ℤ) - n =
                  (apollonianNoncopPhaseFull v₀ x y (2 ^ k) g - n) +
                  (b : ℤ) * c' * ((2 ^ (k - 1) : ℕ) : ℤ) := by ring
              rw [heq] at hp
              exact hp
            rw [hcongr_b]
            exact ramanujanSum_prime_pow_shift_sum_eq_zero (p := 2) (k := k)
              Nat.prime_two (by omega) _ c' hc'_odd
        _ = 0 := Finset.sum_const_zero
    exact (mul_eq_zero.mp h2sum).resolve_left (by norm_num)
  · have hfib_empty : fib = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    change (∑ g ∈ fib, _) = 0
    rw [hfib_empty, Finset.sum_empty]

/-! ### 2. Uniform Non-Coprime Truncated Singular-Series Upper Bound -/

/-- Unique factorization of `q ≥ 1` into `2 ^ a * 3 ^ b * q₆` with `Nat.Coprime q₆ 6`. -/
private lemma nat_pow_two_three_mul_coprime_six (q : ℕ) (hq : 1 ≤ q) :
    ∃ a b q₆ : ℕ, Nat.Coprime q₆ 6 ∧ q = 2 ^ a * 3 ^ b * q₆ := by
  have hq0 : q ≠ 0 := by omega
  let a := q.factorization 2
  let q_odd := q / 2 ^ a
  have h2a_dvd : 2 ^ a ∣ q := Nat.ordProj_dvd q 2
  have hq_odd_eq : q = 2 ^ a * q_odd := (Nat.mul_div_cancel' h2a_dvd).symm
  have hq_odd_ne0 : q_odd ≠ 0 := by
    intro h; rw [h, mul_zero] at hq_odd_eq; exact hq0 hq_odd_eq
  have hndvd2 : ¬ 2 ∣ q_odd := Nat.not_dvd_ordCompl Nat.prime_two hq0
  let b := q_odd.factorization 3
  let q₆ := q_odd / 3 ^ b
  have h3b_dvd : 3 ^ b ∣ q_odd := Nat.ordProj_dvd q_odd 3
  have hq_odd_eq2 : q_odd = 3 ^ b * q₆ := (Nat.mul_div_cancel' h3b_dvd).symm
  have hndvd3 : ¬ 3 ∣ q₆ := Nat.not_dvd_ordCompl (by decide : Nat.Prime 3) hq_odd_ne0
  have hndvd2_q6 : ¬ 2 ∣ q₆ := fun hd ↦ hndvd2 (hd.trans (dvd_mul_left q₆ (3 ^ b) |>.trans
    (by rw [← hq_odd_eq2])))
  have hcop2 : Nat.Coprime q₆ 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hndvd2_q6).symm
  have hcop3 : Nat.Coprime q₆ 3 := ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hndvd3).symm
  refine ⟨a, b, q₆, ?_, by rw [hq_odd_eq, hq_odd_eq2, mul_assoc]⟩
  simpa [show (6 : ℕ) = 2 * 3 by norm_num] using hcop2.mul_right hcop3

private lemma factorization_two_three_coprime_six (a b q₆ : ℕ) (hq₆ : 1 ≤ q₆)
    (hcop6 : Nat.Coprime q₆ 6) :
    (2 ^ a * 3 ^ b * q₆).factorization 2 = a ∧ (2 ^ a * 3 ^ b * q₆).factorization 3 = b := by
  have h23 : 2 ^ a * 3 ^ b ≠ 0 := by positivity
  have hq6_2 : q₆.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp
      (hcop6.coprime_dvd_right (by norm_num : 2 ∣ 6)).symm)
  have hq6_3 : q₆.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mp
      (hcop6.coprime_dvd_right (by norm_num : 3 ∣ 6)).symm)
  constructor
  · rw [Nat.factorization_mul h23 (by omega), Nat.factorization_mul (by positivity) (by positivity)]
    simp [Nat.Prime.factorization_pow Nat.prime_two,
      Nat.Prime.factorization_pow (by decide : Nat.Prime 3), hq6_2]
  · rw [Nat.factorization_mul h23 (by omega), Nat.factorization_mul (by positivity) (by positivity)]
    simp [Nat.Prime.factorization_pow Nat.prime_two,
      Nat.Prime.factorization_pow (by decide : Nat.Prime 3), hq6_3]

/-- **Uniform Truncated Singular-Series Upper Bound for Arbitrary `(x, y) ∈ ℤ × ℤ`**:
for every `ε > 0`, there exists `C_σ > 0` (depending only on `ε`) such that for every `n ≥ 1`,
`Q₀ ≥ 1`, primitive Descartes quadruple `v₀`, and **every** `(x, y) ∈ ℤ × ℤ` (coprime or not),
$$\left\|\sum_{1 \le q < Q_0} \sigma_q(v_0, x, y, n)\right\| \le C_\sigma \cdot n^\varepsilon.$$ -/
theorem noncoprime_localDensity_sum_norm_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C_σ : ℝ, 0 < C_σ ∧
      ∀ (n Q₀ : ℕ) (v₀ : Fin 4 → ℤ) (x y : ℤ),
        1 ≤ n → 1 ≤ Q₀ →
        descartesForm v₀ = 0 →
        (∀ p, Nat.Prime p → p < Q₀ → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j) →
        ‖∑ q ∈ Finset.Ico 1 Q₀, apollonianNoncopLocalDensity0 v₀ x y (n : ℤ) q‖ ≤
          C_σ * (n : ℝ) ^ ε := by
  obtain ⟨K_6, hK_6_pos, hdiff6⟩ := apollonian_coprime_six_diff_bound ε hε
  refine ⟨12 * 2 * (2 ^ 11 : ℝ) * 3 * K_6, by positivity,
    fun n Q₀ v₀ x y hn hQ₀ hdesc hprim ↦ ?_⟩
  let s : ℤ := noncopSpinSign x y
  let i₀ : Fin 4 := noncopSpinCoord x y
  have hs_unit : s = 1 ∨ s = -1 := by
    dsimp only [s, noncopSpinSign]; split_ifs <;> simp
  have hdesc_s : descartesForm (s • v₀) = 0 := by
    have : descartesForm (s • v₀) = s ^ 2 * descartesForm v₀ := by
      simp only [descartesForm, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, hdesc, mul_zero]
  have hprim_s : ∀ p, Nat.Prime p → p < Q₀ → ∃ j : Fin 4, ¬ (p : ℤ) ∣ (s • v₀) j := by
    intro p hp hpQ
    obtain ⟨j, hj⟩ := hprim p hp hpQ
    refine ⟨j, fun hd ↦ hj ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul] at hd
    rcases hs_unit with hs1 | hs1 <;> rw [hs1] at hd
    · simpa using hd
    · exact dvd_neg.mp (by simpa using hd)
  -- Decompose ∑_{1 ≤ q < Q₀} σ(q) by (a, b) ∈ range 12 × range 2
  let Qab : ℕ → ℕ → ℕ := fun a b ↦ (Q₀ + 2 ^ a * 3 ^ b - 1) / (2 ^ a * 3 ^ b)
  have hdecomp : ∑ q ∈ Finset.Ico 1 Q₀, apollonianNoncopLocalDensity0 v₀ x y (n : ℤ) q =
      ∑ a ∈ Finset.range 12, ∑ b ∈ Finset.range 2,
        apollonianNoncopLocalDensity0 v₀ x y (n : ℤ) (2 ^ a) *
          apollonianNoncopLocalDensity0 v₀ x y (n : ℤ) (3 ^ b) *
          ∑ q₆ ∈ (Finset.Ico 1 (Qab a b)).filter (fun q ↦ Nat.Coprime q 6),
            apollonianLocalDensity0 (s • v₀) i₀ (n : ℤ) q₆ := by
    -- Rewrite RHS as a single sum over the disjoint union of images of (a, b, q₆) ↦ 2^a*3^b*q₆
    have hrhs : ∑ a ∈ Finset.range 12, ∑ b ∈ Finset.range 2,
          apollonianNoncopLocalDensity0 v₀ x y (n : ℤ) (2 ^ a) *
            apollonianNoncopLocalDensity0 v₀ x y (n : ℤ) (3 ^ b) *
            ∑ q₆ ∈ (Finset.Ico 1 (Qab a b)).filter (fun q ↦ Nat.Coprime q 6),
              apollonianLocalDensity0 (s • v₀) i₀ (n : ℤ) q₆ =
        ∑ ab ∈ Finset.range 12 ×ˢ Finset.range 2,
          ∑ q₆ ∈ (Finset.Ico 1 (Qab ab.1 ab.2)).filter (fun q ↦ Nat.Coprime q 6),
            apollonianNoncopLocalDensity0 v₀ x y (n : ℤ) (2 ^ ab.1 * 3 ^ ab.2 * q₆) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₆ hq₆ ↦ ?_
      have hq₆_mem := Finset.mem_filter.mp hq₆
      have hq₆_pos : 1 ≤ q₆ := (Finset.mem_Ico.mp hq₆_mem.1).1
      have hcop6 : Nat.Coprime q₆ 6 := hq₆_mem.2
      have hodd6 : Odd q₆ :=
        Nat.coprime_two_left.mp (hcop6.coprime_dvd_right (by norm_num : 2 ∣ 6)).symm
      have hcop26 : Nat.Coprime (2 ^ a) q₆ :=
        Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hodd6)
      have hcop36 : Nat.Coprime (3 ^ b) q₆ :=
        Nat.Coprime.pow_left b ((hcop6.coprime_dvd_right (by norm_num : 3 ∣ 6)).symm)
      have hcop23 : Nat.Coprime (2 ^ a) (3 ^ b) :=
        (by decide : Nat.Coprime 2 3).pow a b
      have hodd3b : Odd (3 ^ b) := (by decide : Odd 3).pow
      rw [apollonianNoncopLocalDensity0_mul hdesc x y (n : ℤ)
          (Nat.mul_pos (by positivity) (by positivity)) hq₆_pos (hcop26.mul_left hcop36) hodd6,
        apollonianNoncopLocalDensity0_mul hdesc x y (n : ℤ)
          (Nat.one_le_pow a 2 (by norm_num)) (Nat.one_le_pow b 3 (by norm_num)) hcop23 hodd3b,
        apollonianNoncopLocalDensity0_coprime_six_eq hdesc x y (n : ℤ) hq₆_pos hcop6]
    rw [hrhs]
    -- Partition Finset.Ico 1 Q₀ by (q.factorization 2, q.factorization 3)
    let Sgood := (Finset.Ico 1 Q₀).filter (fun q ↦ q.factorization 2 < 12 ∧ q.factorization 3 < 2)
    have hvanish : ∑ q ∈ Finset.Ico 1 Q₀, apollonianNoncopLocalDensity0 v₀ x y (n : ℤ) q =
        ∑ q ∈ Sgood, apollonianNoncopLocalDensity0 v₀ x y (n : ℤ) q := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot ↦ ?_).symm
      have hq_pos : 1 ≤ q := (Finset.mem_Ico.mp hq).1
      have hq_lt : q < Q₀ := (Finset.mem_Ico.mp hq).2
      have hnot_cond : ¬ (q.factorization 2 < 12 ∧ q.factorization 3 < 2) := fun hc ↦
        hnot (Finset.mem_filter.mpr ⟨hq, hc⟩)
      obtain ⟨a, b, q₆, hcop6, hq_eq⟩ := nat_pow_two_three_mul_coprime_six q hq_pos
      have hq₆_pos : 1 ≤ q₆ := by
        by_contra h0; push Not at h0
        have : q₆ = 0 := by omega
        rw [this, mul_zero] at hq_eq; omega
      have hodd6 : Odd q₆ :=
        Nat.coprime_two_left.mp (hcop6.coprime_dvd_right (by norm_num : 2 ∣ 6)).symm
      have hcop26 : Nat.Coprime (2 ^ a) q₆ :=
        Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hodd6)
      have hcop36 : Nat.Coprime (3 ^ b) q₆ :=
        Nat.Coprime.pow_left b ((hcop6.coprime_dvd_right (by norm_num : 3 ∣ 6)).symm)
      have hcop23 : Nat.Coprime (2 ^ a) (3 ^ b) := (by decide : Nat.Coprime 2 3).pow a b
      have hodd3b : Odd (3 ^ b) := (by decide : Odd 3).pow
      have ⟨hfac2, hfac3⟩ := hq_eq ▸ factorization_two_three_coprime_six a b q₆ hq₆_pos hcop6
      rw [hq_eq,
        apollonianNoncopLocalDensity0_mul hdesc x y (n : ℤ)
          (Nat.mul_pos (by positivity) (by positivity)) hq₆_pos (hcop26.mul_left hcop36) hodd6,
        apollonianNoncopLocalDensity0_mul hdesc x y (n : ℤ)
          (Nat.one_le_pow a 2 (by norm_num)) (Nat.one_le_pow b 3 (by norm_num)) hcop23 hodd3b]
      by_cases ha12 : 12 ≤ a
      · have h2_lt : 2 < Q₀ := by
          have h1 : 2 ≤ 2 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha12)
          have h2 : 2 ^ a ≤ 2 ^ a * 3 ^ b * q₆ := by
            calc 2 ^ a ≤ 2 ^ a * 3 ^ b := Nat.le_mul_of_pos_right _ (by positivity)
              _ ≤ 2 ^ a * 3 ^ b * q₆ := Nat.le_mul_of_pos_right _ (by omega)
          omega
        rw [apollonianNoncopLocalDensity0_pow_two_eq_zero ha12 hdesc
          (hprim 2 Nat.prime_two h2_lt) x y (n : ℤ), zero_mul, zero_mul]
      · have hb2 : 2 ≤ b := by omega
        have h3_lt : 3 < Q₀ := by
          have : 3 ≤ 3 ^ b := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hb2)
          have hle : 3 ^ b ≤ 2 ^ a * 3 ^ b * q₆ := by
            calc 3 ^ b ≤ 2 ^ a * 3 ^ b := Nat.le_mul_of_pos_left _ (by positivity)
              _ ≤ 2 ^ a * 3 ^ b * q₆ := Nat.le_mul_of_pos_right _ (by omega)
          omega
        rw [apollonianNoncopLocalDensity0_pow_three_eq_zero hb2 hdesc
          (hprim 3 (by decide) h3_lt) x y (n : ℤ), mul_zero, zero_mul]
    rw [hvanish]
    have hsig : (∑ p ∈ (Finset.range 12 ×ˢ Finset.range 2).sigma
          (fun ab ↦ (Finset.Ico 1 (Qab ab.1 ab.2)).filter (fun q ↦ Nat.Coprime q 6)),
          apollonianNoncopLocalDensity0 v₀ x y (n : ℤ) (2 ^ p.1.1 * 3 ^ p.1.2 * p.2)) =
        ∑ ab ∈ Finset.range 12 ×ˢ Finset.range 2,
          ∑ q₆ ∈ (Finset.Ico 1 (Qab ab.1 ab.2)).filter (fun q ↦ Nat.Coprime q 6),
            apollonianNoncopLocalDensity0 v₀ x y (n : ℤ) (2 ^ ab.1 * 3 ^ ab.2 * q₆) :=
      Finset.sum_sigma _ _ _
    rw [← hsig]
    refine (Finset.sum_bij (fun p _ ↦ 2 ^ p.1.1 * 3 ^ p.1.2 * p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_range, Finset.mem_range,
        Finset.mem_filter, Finset.mem_Ico] at hp
      obtain ⟨⟨ha, hb⟩, ⟨hq6_pos, hq6_lt⟩, hcop6⟩ := hp
      have hprod_lt : 2 ^ p.1.1 * 3 ^ p.1.2 * p.2 < Q₀ := by
        have h2 : (2 ^ p.1.1 * 3 ^ p.1.2) * p.2 + (2 ^ p.1.1 * 3 ^ p.1.2) ≤
            Q₀ + 2 ^ p.1.1 * 3 ^ p.1.2 - 1 := by
          have := Nat.mul_div_le (Q₀ + 2 ^ p.1.1 * 3 ^ p.1.2 - 1) (2 ^ p.1.1 * 3 ^ p.1.2)
          have h3 : (2 ^ p.1.1 * 3 ^ p.1.2) * (p.2 + 1) ≤
              (2 ^ p.1.1 * 3 ^ p.1.2) *
                ((Q₀ + 2 ^ p.1.1 * 3 ^ p.1.2 - 1) / (2 ^ p.1.1 * 3 ^ p.1.2)) :=
            Nat.mul_le_mul_left _ (by dsimp only [Qab] at hq6_lt; omega)
          nlinarith
        omega
      have ⟨hfac2, hfac3⟩ := factorization_two_three_coprime_six p.1.1 p.1.2 p.2 hq6_pos hcop6
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) (by omega), hprod_lt⟩,
        hfac2.symm ▸ ha, hfac3.symm ▸ hb⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_Ico] at hp₁ hp₂
      have hf1 := factorization_two_three_coprime_six p₁.1.1 p₁.1.2 p₁.2 hp₁.2.1.1 hp₁.2.2
      have hf2 := factorization_two_three_coprime_six p₂.1.1 p₂.1.2 p₂.2 hp₂.2.1.1 hp₂.2.2
      have ha_eq : p₁.1.1 = p₂.1.1 := by rw [← hf1.1, heq, hf2.1]
      have hb_eq : p₁.1.2 = p₂.1.2 := by rw [← hf1.2, heq, hf2.2]
      have hq_eq : p₁.2 = p₂.2 := by
        rw [ha_eq, hb_eq] at heq
        exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ p₂.1.1 * 3 ^ p₂.1.2) heq
      cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq]
      exact ⟨Prod.ext ha_eq hb_eq, hq_eq⟩
    · intro q hq
      rw [Finset.mem_filter, Finset.mem_Ico] at hq
      obtain ⟨⟨hq_pos, hq_lt⟩, ha_lt, hb_lt⟩ := hq
      obtain ⟨a, b, q₆, hcop6, hq_eq⟩ := nat_pow_two_three_mul_coprime_six q hq_pos
      have hq₆_pos : 1 ≤ q₆ := by
        by_contra h0; push Not at h0
        have : q₆ = 0 := by omega
        rw [this, mul_zero] at hq_eq; omega
      have ⟨hfac2, hfac3⟩ := hq_eq ▸ factorization_two_three_coprime_six a b q₆ hq₆_pos hcop6
      refine ⟨⟨(a, b), q₆⟩, ?_, hq_eq.symm⟩
      rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_range, Finset.mem_range,
        Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hfac2 ▸ ha_lt, hfac3 ▸ hb_lt⟩, ⟨hq₆_pos, ?_⟩, hcop6⟩
      dsimp only [Qab]
      have hmul_pos : 0 < 2 ^ a * 3 ^ b := by positivity
      rw [Nat.lt_div_iff_mul_lt hmul_pos]
      have h1 : 2 ^ a * 3 ^ b * q₆ + 1 ≤ Q₀ := by omega
      have hsub : Q₀ + 2 ^ a * 3 ^ b - 1 - (2 ^ a * 3 ^ b - 1) = Q₀ := by omega
      rw [hsub]
      nlinarith
  -- Bound the decomposed sum using apollonian_coprime_six_diff_bound with Q₁ = 1
  rw [hdecomp]
  calc ‖∑ a ∈ Finset.range 12, ∑ b ∈ Finset.range 2,
          apollonianNoncopLocalDensity0 v₀ x y (n : ℤ) (2 ^ a) *
            apollonianNoncopLocalDensity0 v₀ x y (n : ℤ) (3 ^ b) *
            ∑ q₆ ∈ (Finset.Ico 1 (Qab a b)).filter (fun q ↦ Nat.Coprime q 6),
              apollonianLocalDensity0 (s • v₀) i₀ (n : ℤ) q₆‖
      ≤ ∑ a ∈ Finset.range 12, ∑ b ∈ Finset.range 2,
          ‖apollonianNoncopLocalDensity0 v₀ x y (n : ℤ) (2 ^ a)‖ *
            ‖apollonianNoncopLocalDensity0 v₀ x y (n : ℤ) (3 ^ b)‖ *
            ‖∑ q₆ ∈ (Finset.Ico 1 (Qab a b)).filter (fun q ↦ Nat.Coprime q 6),
              apollonianLocalDensity0 (s • v₀) i₀ (n : ℤ) q₆‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
        rw [norm_mul, norm_mul]
    _ ≤ ∑ _a ∈ Finset.range 12, ∑ _b ∈ Finset.range 2,
          (2 ^ 11 : ℝ) * 3 * (K_6 * (n : ℝ) ^ ε) := by
        refine Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ ?_
        have ha11 : a ≤ 11 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hb1 : b ≤ 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        have h2a_le : ‖apollonianNoncopLocalDensity0 v₀ x y (n : ℤ) (2 ^ a)‖ ≤ (2 ^ 11 : ℝ) :=
          (apollonianNoncopLocalDensity0_norm_le v₀ x y (n : ℤ)
            (Nat.one_le_pow a 2 (by norm_num))).trans
            (by exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) ha11)
        have h3b_le : ‖apollonianNoncopLocalDensity0 v₀ x y (n : ℤ) (3 ^ b)‖ ≤ (3 : ℝ) :=
          (apollonianNoncopLocalDensity0_norm_le v₀ x y (n : ℤ)
            (Nat.one_le_pow b 3 (by norm_num))).trans
            (by exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) hb1)
        have hS6_le : ‖∑ q₆ ∈ (Finset.Ico 1 (Qab a b)).filter (fun q ↦ Nat.Coprime q 6),
            apollonianLocalDensity0 (s • v₀) i₀ (n : ℤ) q₆‖ ≤ K_6 * (n : ℝ) ^ ε := by
          by_cases hQab : 1 ≤ Qab a b
          · have hQab_le : Qab a b ≤ Q₀ := by
              dsimp only [Qab]
              have hpos : 1 ≤ 2 ^ a * 3 ^ b := Nat.mul_pos (by positivity) (by positivity)
              refine Nat.div_le_of_le_mul ?_
              have : Q₀ + 2 ^ a * 3 ^ b - 1 ≤ Q₀ * (2 ^ a * 3 ^ b) := by
                zify [show 1 ≤ Q₀ + 2 ^ a * 3 ^ b by omega]; nlinarith
              linarith
            have hd := hdiff6 n 1 (Qab a b) (s • v₀) i₀ hn le_rfl hQab hdesc_s
              (fun p hp _ hpQ ↦ hprim_s p hp (lt_of_lt_of_le hpQ hQab_le))
            have hIco1 : (Finset.Ico 1 1).filter (fun q ↦ Nat.Coprime q 6) = ∅ := by simp
            rw [hIco1, Finset.sum_empty, sub_zero, Nat.cast_one, Real.sqrt_one, div_one] at hd
            exact hd
          · have hQab0 : Qab a b = 0 := by omega
            rw [hQab0]
            simp only [Finset.Ico_eq_empty (by omega : ¬ (1 < 0)), Finset.filter_empty,
              Finset.sum_empty, norm_zero]
            positivity
        exact mul_le_mul (mul_le_mul h2a_le h3b_le (norm_nonneg _) (by positivity))
          hS6_le (norm_nonneg _) (by positivity)
    _ = 12 * 2 * (2 ^ 11 : ℝ) * 3 * K_6 * (n : ℝ) ^ ε := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end Papers.arxiv_1205_4416
