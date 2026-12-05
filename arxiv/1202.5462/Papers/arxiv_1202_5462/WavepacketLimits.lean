module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregg M. Gallatin, Ben McMorran,
   "Propagation of Vortex Electron Wave Functions in a Magnetic Field", arXiv:1202.5462 (v1),
   https://arxiv.org/abs/1202.5462v1, DOI: https://doi.org/10.1103/PhysRevA.86.012701. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1202_5462.WavepacketModulus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Right-Hand Time Limits at Initial and Cyclotron-Period Times

This module formalizes the `t → 0+` convergence to the initial states `psi0Init`/`psi1Init` and
the `t → (n τ)+` continuation to smooth cyclotron-period wavefunctions `psi0PeriodState` and
`psi1PeriodState` (Section 4 of Gallatin and McMorran, *Propagation of Vortex Electron Wave
Functions in a Magnetic Field*), using standard Lean axioms:

1. Removable-singularity rewrite `smoothQuadExp` eliminating `cot(ω t / 2)` singularities across
   `t = n τ`.
2. Right-hand limit `t → 0+` of `psi0Evolved` and `psi1Evolved` to `psi0Init` and `psi1Init`.
3. Smooth cyclotron-period states `psi0PeriodState` and `psi1PeriodState` at `t = n τ`, agreement
   with `psi0Init`/`psi1Init` at `n = 0`, and right-hand limits `t → (n τ)+` for all `n : ℕ`.
-/

public section

namespace Papers.arxiv_1202_5462

open scoped Topology
open Filter

private theorem ofReal_mul_cpow {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ((r : ℂ) * z) ^ w = (r : ℂ) ^ w * z ^ w := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hrC hz), Complex.log_ofReal_mul hr hz,
    Complex.ofReal_log hr.le, add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero hrC,
    ← Complex.cpow_def_of_ne_zero hz]

private theorem continuousAt_vortexDenom (m ω σ hbar : ℝ) (t0 : ℝ) :
    ContinuousAt (fun t : ℝ ↦ (Real.sin (ω / 2 * t) : ℂ) *
      (2 * (hbar : ℂ) / (Complex.I * m * ω * σ ^ 2)) - (Real.cos (ω / 2 * t) : ℂ)) t0 := by
  fun_prop

private noncomputable def psi0QuadExp (m ω R σ L hbar t : ℝ) (r : Euclid3) : ℂ :=
  (Complex.I * (m : ℂ) / (2 * (hbar : ℂ) * (t : ℂ)) * (r 2 : ℂ) ^ 2 +
    Complex.I * (m : ℂ) * (ω : ℂ) / (4 * (hbar : ℂ)) *
      ((Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ)) *
      ((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2)) +
    ((2 : ℂ)⁻¹ * betaX m ω σ hbar t * alphaX m ω hbar t r ^ 2 +
      (2 : ℂ)⁻¹ * betaY m ω L hbar t * alphaY m ω R hbar t r ^ 2 +
      (2 : ℂ)⁻¹ * betaZ m σ hbar t * alphaZ m hbar t r ^ 2)

private theorem psi0Evolved_eq_pref_mul_exp (m ω R σ L hbar t : ℝ) (r : Euclid3) :
    psi0Evolved m ω R σ L hbar t r =
      (propNormN m ω σ L hbar t *
        ((2 * Real.pi * betaX m ω σ hbar t) ^ (1 / 2 : ℂ) *
          (2 * Real.pi * betaY m ω L hbar t) ^ (1 / 2 : ℂ) *
          (2 * Real.pi * betaZ m σ hbar t) ^ (1 / 2 : ℂ))) *
        Complex.exp (psi0QuadExp m ω R σ L hbar t r) := by
  rw [psi0Evolved_apply]; dsimp only [psi0QuadExp]; conv_rhs => rw [Complex.exp_add]
  ring

private noncomputable def smoothQuadExp (m ω R σ L hbar t : ℝ) (r : Euclid3) : ℂ :=
  let S : ℂ := (Real.sin (ω / 2 * t) : ℂ); let C : ℂ := (Real.cos (ω / 2 * t) : ℂ)
  let κ : ℂ := Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ))
  let dx : ℂ := S * (2 * (hbar : ℂ) / (Complex.I * m * ω * σ ^ 2)) - C
  let dy : ℂ := S * (2 * (hbar : ℂ) / (Complex.I * m * ω * L ^ 2)) - C
  (-((r 2 : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) / (1 - (hbar : ℂ) * t / (Complex.I * m * σ ^ 2)) +
      (2 : ℂ)⁻¹ * ((C * ((σ : ℂ) ^ 2)⁻¹ + κ * S) / dx) * (uPerp ω t r : ℂ) ^ 2 +
      ((2 : ℂ)⁻¹ * ((C * ((L : ℂ) ^ 2)⁻¹ + κ * S) / dy) * (uPar ω t r : ℂ) ^ 2 -
        2 * (R : ℂ) * κ / dy * (uPar ω t r : ℂ) + 2 * (R : ℂ) ^ 2 * κ * S / dy))

private theorem smoothQuad_coeff {κ C S σ2 : ℂ} (hκ : κ ≠ 0) (hσ2 : σ2 ≠ 0) (hS : S ≠ 0)
    (_hb : σ2⁻¹ - κ * (C / S) ≠ 0) (hd : S / (κ * σ2) - C ≠ 0) (hcs : C ^ 2 + S ^ 2 = 1) :
    (2 : ℂ)⁻¹ * κ * (C / S) + (2 : ℂ)⁻¹ * (σ2⁻¹ - κ * (C / S))⁻¹ * (κ / S) ^ 2 =
      (2 : ℂ)⁻¹ * ((C * σ2⁻¹ + κ * S) / (S / (κ * σ2) - C)) := by
  set D : ℂ := S - C * (κ * σ2)
  have hd' : D ≠ 0 := fun h0 ↦ hd <| by
    rw [show S / (κ * σ2) - C = D / (κ * σ2) by dsimp [D]; field_simp [hκ, hσ2], h0, zero_div]
  have h1 : (σ2⁻¹ - κ * (C / S))⁻¹ = (S * σ2) / D := by
    rw [show σ2⁻¹ - κ * (C / S) = D / (S * σ2) by dsimp [D]; field_simp [hS, hσ2], inv_div]
  have h2 : S / (κ * σ2) - C = D / (κ * σ2) := by
    dsimp [D]; field_simp [hκ, hσ2]
  have hL_eq : (2 : ℂ)⁻¹ * κ * (C / S) + (2 : ℂ)⁻¹ * ((S * σ2) / D) * (κ / S) ^ 2 =
      (κ * C * D + κ ^ 2 * σ2) / (2 * S * D) := by
    field_simp [hS, hd']
  have hR_eq : (2 : ℂ)⁻¹ * ((C * σ2⁻¹ + κ * S) / (D / (κ * σ2))) =
      (κ * S * C + κ ^ 2 * σ2 * S ^ 2) / (2 * S * D) := by
    field_simp [hκ, hσ2, hS, hd']
  rw [h1, h2, hL_eq, hR_eq]
  congr 1
  dsimp [D]
  linear_combination -(κ ^ 2 * σ2) * hcs

private theorem psi0QuadExp_eq_smoothQuadExp {m ω R σ L hbar t : ℝ} (hm : 0 < m) (hhbar : 0 < hbar)
    (hσ : 0 < σ) (hL : 0 < L) (hω : ω ≠ 0) (ht : t ≠ 0) (hsin : Real.sin (ω / 2 * t) ≠ 0)
    (r : Euclid3) : psi0QuadExp m ω R σ L hbar t r = smoothQuadExp m ω R σ L hbar t r := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hhbarC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar.ne'
  have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  set S : ℂ := ((Real.sin (ω / 2 * t) : ℝ) : ℂ); set C : ℂ := ((Real.cos (ω / 2 * t) : ℝ) : ℂ)
  set κ : ℂ := Complex.I * (m : ℂ) * (ω : ℂ) / (2 * (hbar : ℂ))
  have hS_ne : S ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hκ_ne : κ ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hmC) hωC)
    (mul_ne_zero two_ne_zero hhbarC)
  have hbx_inv : ((σ : ℂ) ^ 2)⁻¹ - κ * (C / S) ≠ 0 := by
    have hre := re_inv_betaX m ω σ hbar t; rw [betaX_apply, inv_inv] at hre
    intro h0; rw [h0, Complex.zero_re] at hre; exact absurd hre (by positivity)
  have hby_inv : ((L : ℂ) ^ 2)⁻¹ - κ * (C / S) ≠ 0 := by
    have hre := re_inv_betaY m ω L hbar t; rw [betaY_apply, inv_inv] at hre
    intro h0; rw [h0, Complex.zero_re] at hre; exact absurd hre (by positivity)
  have hbz_inv : ((σ : ℂ) ^ 2)⁻¹ - Complex.I * (m : ℂ) / ((hbar : ℂ) * (t : ℂ)) ≠ 0 := by
    have hre := re_inv_betaZ m σ hbar t; rw [betaZ_apply, inv_inv] at hre
    intro h0; rw [h0, Complex.zero_re] at hre; exact absurd hre (by positivity)
  have hdz := vortexFactor_axialDenom_ne_zero hm hσ hbar t
  have hcs : C ^ 2 + S ^ 2 = 1 := by dsimp [C, S]; exact_mod_cast Real.cos_sq_add_sin_sq (ω / 2 * t)
  have hdx_eq : S / (κ * (σ : ℂ) ^ 2) - C =
      S * (2 * (hbar : ℂ) / (Complex.I * m * ω * σ ^ 2)) - C := by
    dsimp [κ]; field_simp [Complex.I_ne_zero, hmC, hωC, hhbarC, hσC]
  have hdy_eq : S / (κ * (L : ℂ) ^ 2) - C =
      S * (2 * (hbar : ℂ) / (Complex.I * m * ω * L ^ 2)) - C := by
    dsimp [κ]; field_simp [Complex.I_ne_zero, hmC, hωC, hhbarC, hLC]
  have hdx' : S / (κ * (σ : ℂ) ^ 2) - C ≠ 0 :=
    hdx_eq ▸ vortexFactor_transverseDenom_ne_zero hm hσ hhbar ω t
  have hdy' : S / (κ * (L : ℂ) ^ 2) - C ≠ 0 :=
    hdy_eq ▸ vortexFactor_transverseDenom_ne_zero hm hL hhbar ω t
  have hxy : (r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2 = (uPerp ω t r : ℂ) ^ 2 + (uPar ω t r : ℂ) ^ 2 := by
    exact_mod_cast (uPerp_sq_add_uPar_sq ω t r).symm
  have hax : alphaX m ω hbar t r = -(κ / S) * (uPerp ω t r : ℂ) := by
    rw [alphaX_apply, uPerp_apply]; simp only [Complex.ofReal_add, Complex.ofReal_mul]
    change -(κ * (C / S) * (r 0 : ℂ)) - κ * (r 1 : ℂ) =
      -(κ / S) * (C * (r 0 : ℂ) + S * (r 1 : ℂ)); field_simp [hS_ne]; ring
  have hay : alphaY m ω R hbar t r = -(κ / S) * ((uPar ω t r : ℂ) - 2 * (R : ℂ) * S) := by
    rw [alphaY_apply, uPar_apply]
    simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul]
    change -(κ * (C / S) * (r 1 : ℂ)) + κ * (r 0 : ℂ) +
        Complex.I * (m : ℂ) * (ω : ℂ) * (R : ℂ) / (hbar : ℂ) =
      -(κ / S) * (-S * (r 0 : ℂ) + C * (r 1 : ℂ) - 2 * (R : ℂ) * S)
    dsimp [κ]; field_simp [hS_ne]; ring
  have hay_sq : (-(κ / S) * ((uPar ω t r : ℂ) - 2 * (R : ℂ) * S)) ^ 2 =
      (κ / S) ^ 2 * (uPar ω t r : ℂ) ^ 2 - 4 * (R : ℂ) * (κ ^ 2 / S) * (uPar ω t r : ℂ) +
        4 * (R : ℂ) ^ 2 * κ ^ 2 := by
    field_simp [hS_ne]; ring
  have hby_eq : betaY m ω L hbar t = (S / κ) / (S / (κ * (L : ℂ) ^ 2) - C) := by
    rw [betaY_apply]
    change (((L : ℂ) ^ 2)⁻¹ - κ * (C / S))⁻¹ = (S / κ) / (S / (κ * (L : ℂ) ^ 2) - C)
    field_simp [hκ_ne, hLC, hS_ne, hby_inv, hdy']
  have hz_eq : Complex.I * (m : ℂ) / (2 * (hbar : ℂ) * (t : ℂ)) * (r 2 : ℂ) ^ 2 +
      (2 : ℂ)⁻¹ * betaZ m σ hbar t * alphaZ m hbar t r ^ 2 =
      -((r 2 : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) / (1 - (hbar : ℂ) * t / (Complex.I * m * σ ^ 2)) := by
    rw [betaZ_apply, alphaZ_apply]
    have h1 : Complex.I * (m : ℂ) * (σ : ℂ) ^ 2 - (hbar : ℂ) * t ≠ 0 := fun h0 ↦
      hdz (by rw [show 1 - (hbar : ℂ) * t / (Complex.I * m * σ ^ 2) =
        (Complex.I * m * σ ^ 2 - hbar * t) / (Complex.I * m * σ ^ 2) by
          field_simp [Complex.I_ne_zero, hmC, hσC], h0, zero_div])
    have h2 : (hbar : ℂ) * t - Complex.I * (m : ℂ) * (σ : ℂ) ^ 2 ≠ 0 :=
      fun h0 ↦ h1 (by linear_combination -h0)
    field_simp [hbz_inv, hdz, h1, h2, Complex.I_ne_zero, hmC, hσC, hhbarC, htC]; ring
  have hbx_c : (2 : ℂ)⁻¹ * κ * (C / S) + (2 : ℂ)⁻¹ * betaX m ω σ hbar t * (κ / S) ^ 2 =
      (2 : ℂ)⁻¹ * ((C * ((σ : ℂ) ^ 2)⁻¹ + κ * S) / (S / (κ * (σ : ℂ) ^ 2) - C)) := by
    rw [betaX_apply]; exact smoothQuad_coeff hκ_ne (pow_ne_zero 2 hσC) hS_ne hbx_inv hdx' hcs
  have hby_c : (2 : ℂ)⁻¹ * κ * (C / S) + (2 : ℂ)⁻¹ * betaY m ω L hbar t * (κ / S) ^ 2 =
      (2 : ℂ)⁻¹ * ((C * ((L : ℂ) ^ 2)⁻¹ + κ * S) / (S / (κ * (L : ℂ) ^ 2) - C)) := by
    rw [betaY_apply]; exact smoothQuad_coeff hκ_ne (pow_ne_zero 2 hLC) hS_ne hby_inv hdy' hcs
  rw [psi0QuadExp, smoothQuadExp, show Complex.I * (m : ℂ) * (ω : ℂ) / (4 * (hbar : ℂ)) =
      (2 : ℂ)⁻¹ * κ by dsimp [κ]; ring, hxy, hax, hay, hay_sq]
  calc (Complex.I * (m : ℂ) / (2 * (hbar : ℂ) * (t : ℂ)) * (r 2 : ℂ) ^ 2 +
        (2 : ℂ)⁻¹ * κ * (C / S) * ((uPerp ω t r : ℂ) ^ 2 + (uPar ω t r : ℂ) ^ 2)) +
      ((2 : ℂ)⁻¹ * betaX m ω σ hbar t * (-(κ / S) * (uPerp ω t r : ℂ)) ^ 2 +
        (2 : ℂ)⁻¹ * betaY m ω L hbar t * ((κ / S) ^ 2 * (uPar ω t r : ℂ) ^ 2 -
          4 * (R : ℂ) * (κ ^ 2 / S) * (uPar ω t r : ℂ) + 4 * (R : ℂ) ^ 2 * κ ^ 2) +
        (2 : ℂ)⁻¹ * betaZ m σ hbar t * alphaZ m hbar t r ^ 2)
      = (Complex.I * (m : ℂ) / (2 * (hbar : ℂ) * (t : ℂ)) * (r 2 : ℂ) ^ 2 +
          (2 : ℂ)⁻¹ * betaZ m σ hbar t * alphaZ m hbar t r ^ 2) +
        ((2 : ℂ)⁻¹ * κ * (C / S) + (2 : ℂ)⁻¹ * betaX m ω σ hbar t * (κ / S) ^ 2) *
          (uPerp ω t r : ℂ) ^ 2 +
        (((2 : ℂ)⁻¹ * κ * (C / S) + (2 : ℂ)⁻¹ * betaY m ω L hbar t * (κ / S) ^ 2) *
          (uPar ω t r : ℂ) ^ 2 -
          2 * (R : ℂ) * (κ ^ 2 / S) * betaY m ω L hbar t * (uPar ω t r : ℂ) +
          2 * (R : ℂ) ^ 2 * κ ^ 2 * betaY m ω L hbar t) := by ring
    _ = -((r 2 : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) / (1 - (hbar : ℂ) * t / (Complex.I * m * σ ^ 2)) +
        (2 : ℂ)⁻¹ * ((C * ((σ : ℂ) ^ 2)⁻¹ + κ * S) / (S / (κ * (σ : ℂ) ^ 2) - C)) *
          (uPerp ω t r : ℂ) ^ 2 +
        ((2 : ℂ)⁻¹ * ((C * ((L : ℂ) ^ 2)⁻¹ + κ * S) / (S / (κ * (L : ℂ) ^ 2) - C)) *
          (uPar ω t r : ℂ) ^ 2 -
          2 * (R : ℂ) * κ / (S / (κ * (L : ℂ) ^ 2) - C) * (uPar ω t r : ℂ) +
          2 * (R : ℂ) ^ 2 * κ * S / (S / (κ * (L : ℂ) ^ 2) - C)) := by
          rw [hz_eq, hbx_c, hby_c, hby_eq]; field_simp [hκ_ne, hS_ne, hdy']
    _ = _ := by dsimp only; rw [hdx_eq, hdy_eq]

private theorem ev_pos_sin_ne_zero {ω : ℝ} (hω : ω ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ Real.sin (ω / 2 * t) ≠ 0 := by
  filter_upwards [Ioo_mem_nhdsGT (div_pos Real.pi_pos (abs_pos.mpr hω))] with t ht
  refine ⟨ht.1, ?_⟩
  have hlt : |ω| / 2 * t < Real.pi := by
    have : |ω| * t < Real.pi := (lt_div_iff₀' (abs_pos.mpr hω)).mp ht.2; linarith [Real.pi_pos]
  have hsp := Real.sin_pos_of_pos_of_lt_pi (mul_pos (div_pos (abs_pos.mpr hω) two_pos) ht.1) hlt
  rcases lt_or_gt_of_ne hω with hωn | hωp
  · rw [abs_of_neg hωn] at hsp
    intro hs; rw [show -ω / 2 * t = -(ω / 2 * t) by ring, Real.sin_neg, hs, neg_zero] at hsp
    exact lt_irrefl 0 hsp
  · rw [abs_of_pos hωp] at hsp; exact hsp.ne'

private theorem complex_sub_I_mul_ne_zero {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (a : ℂ) - Complex.I * (b : ℂ) ≠ 0 := fun h0 ↦ ha (by simpa using congrArg Complex.re h0)

private theorem tendsto_cpow_inv_u_factor (a : ℝ) {ω : ℝ}
    (hsinc : Tendsto (fun t : ℝ ↦ ω / 2 * t / Real.sin (ω / 2 * t)) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun t : ℝ ↦ (((a * t : ℝ) : ℂ) - Complex.I *
        (((ω / 2 * t / Real.sin (ω / 2 * t)) * Real.cos (ω / 2 * t) : ℝ) : ℂ))⁻¹ ^
      (1 / 2 : ℂ)) (𝓝[>] 0) (𝓝 (Complex.I ^ (1 / 2 : ℂ))) := by
  have h0_r : Tendsto (fun t : ℝ ↦ a * t) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ a * t) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun t : ℝ ↦ ((a * t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp h0_r).mono_right
      (by rw [Complex.ofReal_zero])
  have h0_w : Tendsto (fun t : ℝ ↦ ω / 2 * t) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ ω / 2 * t) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hcos : Tendsto (fun t : ℝ ↦ Real.cos (ω / 2 * t)) (𝓝[>] 0) (𝓝 1) :=
    (Real.continuous_cos.continuousAt.tendsto.comp h0_w).mono_right (by rw [Real.cos_zero])
  have h2r : Tendsto (fun t : ℝ ↦ ω / 2 * t / Real.sin (ω / 2 * t) * Real.cos (ω / 2 * t))
      (𝓝[>] 0) (𝓝 1) := by simpa using hsinc.mul hcos
  have h2 : Tendsto (fun t : ℝ ↦
      ((ω / 2 * t / Real.sin (ω / 2 * t) * Real.cos (ω / 2 * t) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp h2r).mono_right
      (by rw [Complex.ofReal_one])
  have hu : Tendsto (fun t : ℝ ↦ ((a * t : ℝ) : ℂ) -
      Complex.I * (((ω / 2 * t / Real.sin (ω / 2 * t)) * Real.cos (ω / 2 * t) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (-Complex.I)) := by
    simpa only [zero_sub, mul_one] using h1.sub (tendsto_const_nhds.mul h2)
  have hcpow : Tendsto (fun z : ℂ ↦ z ^ (1 / 2 : ℂ)) (𝓝 Complex.I)
      (𝓝 (Complex.I ^ (1 / 2 : ℂ))) :=
    (_root_.continuousAt_cpow_const (by rw [Complex.mem_slitPlane_iff]; right; simp)).tendsto
  exact hcpow.comp
    (by simpa [inv_neg, Complex.inv_I] using hu.inv₀ (neg_ne_zero.mpr Complex.I_ne_zero))

private theorem two_pi_mul_betaX_eq {m ω σ hbar t : ℝ} (hm : m ≠ 0)
    (hσ : σ ≠ 0) (hhbar : hbar ≠ 0) (ht : t ≠ 0) :
    2 * Real.pi * betaX m ω σ hbar t = ((2 * Real.pi * hbar * t / m : ℝ) : ℂ) *
      (((hbar / (m * σ ^ 2) * t : ℝ) : ℂ) -
        Complex.I * (((ω / 2 * t / Real.sin (ω / 2 * t)) * Real.cos (ω / 2 * t) : ℝ) : ℂ))⁻¹ := by
  refine inv_inj.mp ?_; rw [betaX_apply]
  conv_lhs => rw [mul_inv_rev, inv_inv]
  conv_rhs => rw [mul_inv_rev, inv_inv]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
  field_simp [Complex.I_ne_zero, Real.pi_ne_zero, hm, hhbar, hσ, ht]

private theorem cpow_phase_cancel : (-Complex.I) ^ (3 / 2 : ℂ) *
    (Complex.I ^ (1 / 2 : ℂ) * Complex.I ^ (1 / 2 : ℂ) * Complex.I ^ (1 / 2 : ℂ)) = 1 := by
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero),
    Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_neg_I, Complex.log_I,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  convert Complex.exp_zero; ring

private theorem continuousAt_smoothQuadExp {m ω R σ L hbar : ℝ} (hm : 0 < m)
    (hσ : 0 < σ) (r : Euclid3) (t0 : ℝ)
    (hd1x : ((Real.sin (ω / 2 * t0) : ℂ) *
      (2 * (hbar : ℂ) / (Complex.I * m * ω * σ ^ 2)) - (Real.cos (ω / 2 * t0) : ℂ)) ≠ 0)
    (hd1y : ((Real.sin (ω / 2 * t0) : ℂ) *
      (2 * (hbar : ℂ) / (Complex.I * m * ω * L ^ 2)) - (Real.cos (ω / 2 * t0) : ℂ)) ≠ 0) :
    ContinuousAt (fun t : ℝ ↦ smoothQuadExp m ω R σ L hbar t r) t0 := by
  have hdz0 : (1 : ℂ) - (hbar : ℂ) * (t0 : ℂ) / (Complex.I * m * σ ^ 2) ≠ 0 :=
    vortexFactor_axialDenom_ne_zero hm hσ hbar t0
  have hd_z := ContinuousAt.div
    (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ -((r 2 : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2))) t0)
    (by fun_prop : ContinuousAt (fun t : ℝ ↦ 1 - (hbar : ℂ) * t / (Complex.I * m * σ ^ 2)) t0)
    hdz0
  have hd_x := ((continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (2 : ℂ)⁻¹) t0).mul
    (ContinuousAt.div (f := fun t : ℝ ↦
      (Real.cos (ω / 2 * t) : ℂ) * ((σ : ℂ) ^ 2)⁻¹ +
      (Complex.I * m * ω / (2 * hbar)) * (Real.sin (ω / 2 * t) : ℂ))
    (by fun_prop) (continuousAt_vortexDenom m ω σ hbar t0) hd1x)).mul
    ((Complex.continuous_ofReal.comp
      (by simp only [uPerp_apply]; fun_prop : Continuous fun t ↦ uPerp ω t r)).pow 2).continuousAt
  have hd_y1 := ((continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (2 : ℂ)⁻¹) t0).mul
    (ContinuousAt.div (f := fun t : ℝ ↦
      (Real.cos (ω / 2 * t) : ℂ) * ((L : ℂ) ^ 2)⁻¹ +
      (Complex.I * m * ω / (2 * hbar)) * (Real.sin (ω / 2 * t) : ℂ))
    (by fun_prop) (continuousAt_vortexDenom m ω L hbar t0) hd1y)).mul
    ((Complex.continuous_ofReal.comp
      (by simp only [uPar_apply]; fun_prop : Continuous fun t ↦ uPar ω t r)).pow 2).continuousAt
  have hd_y2 := (ContinuousAt.div
    (continuousAt_const :
      ContinuousAt (fun _ : ℝ ↦ 2 * (R : ℂ) * (Complex.I * m * ω / (2 * hbar))) t0)
    (continuousAt_vortexDenom m ω L hbar t0) hd1y).mul
    (Complex.continuous_ofReal.comp
      (by simp only [uPar_apply]; fun_prop : Continuous fun t ↦ uPar ω t r)).continuousAt
  have hd_y3 := ContinuousAt.div (f := fun t : ℝ ↦ 2 * (R : ℂ) ^ 2 *
      (Complex.I * m * ω / (2 * hbar)) * (Real.sin (ω / 2 * t) : ℂ))
    (by fun_prop) (continuousAt_vortexDenom m ω L hbar t0) hd1y
  exact ((hd_z.add hd_x).add ((hd_y1.sub hd_y2).add hd_y3)).congr
    (Eventually.of_forall fun _ ↦ rfl)

/-- Convergence of `psi0Evolved` as `t → 0+` to `psi0Init σ L (m * ω * R) hbar r`. -/
theorem tendsto_psi0Evolved_zero_right {m ω R σ L hbar : ℝ} (hm : 0 < m) (hω : ω ≠ 0)
    (hσ : 0 < σ) (hL : 0 < L) (hhbar : 0 < hbar) (r : Euclid3) :
    Tendsto (fun t ↦ psi0Evolved m ω R σ L hbar t r) (𝓝[>] 0)
      (𝓝 (psi0Init σ L (m * ω * R) hbar r)) := by
  let ux : ℝ → ℂ := fun t ↦ ((hbar / (m * σ ^ 2) * t : ℝ) : ℂ) -
    Complex.I * (((ω / 2 * t / Real.sin (ω / 2 * t)) * Real.cos (ω / 2 * t) : ℝ) : ℂ)
  let uy : ℝ → ℂ := fun t ↦ ((hbar / (m * L ^ 2) * t : ℝ) : ℂ) -
    Complex.I * (((ω / 2 * t / Real.sin (ω / 2 * t)) * Real.cos (ω / 2 * t) : ℝ) : ℂ)
  let uz : ℝ → ℂ := fun t ↦ ((hbar * t / (m * σ ^ 2) : ℝ) : ℂ) - Complex.I
  let N0 : ℂ := (Real.sqrt (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2)) : ℂ)⁻¹
  let smoothPref : ℝ → ℂ := fun t ↦ N0 * ((ω / 2 * t : ℂ) / Complex.sin (ω / 2 * t)) *
    (-Complex.I) ^ (3 / 2 : ℂ) * ((ux t)⁻¹ ^ (1 / 2 : ℂ) * (uy t)⁻¹ ^ (1 / 2 : ℂ) *
      (uz t)⁻¹ ^ (1 / 2 : ℂ))
  have hev_eq : (fun t ↦ psi0Evolved m ω R σ L hbar t r) =ᶠ[𝓝[>] 0]
      fun t ↦ smoothPref t * Complex.exp (smoothQuadExp m ω R σ L hbar t r) := by
    filter_upwards [ev_pos_sin_ne_zero hω] with t ⟨ht0, hsin⟩
    rw [psi0Evolved_eq_pref_mul_exp, psi0QuadExp_eq_smoothQuadExp hm hhbar hσ hL hω ht0.ne' hsin r]
    congr 1; set c : ℝ := 2 * Real.pi * hbar * t / m; have hc_pos : 0 < c := by positivity
    have hux_ne : ux t ≠ 0 := complex_sub_I_mul_ne_zero (by positivity) _
    have huy_ne : uy t ≠ 0 := complex_sub_I_mul_ne_zero (by positivity) _
    have huz_ne : uz t ≠ 0 := by
      simpa [uz] using complex_sub_I_mul_ne_zero (by positivity : hbar * t / (m * σ ^ 2) ≠ 0) 1
    have hbx : 2 * Real.pi * betaX m ω σ hbar t = (c : ℂ) * (ux t)⁻¹ :=
      two_pi_mul_betaX_eq hm.ne' hσ.ne' hhbar.ne' ht0.ne'
    have hby : 2 * Real.pi * betaY m ω L hbar t = (c : ℂ) * (uy t)⁻¹ := by
      rw [betaY_apply, ← betaX_apply]
      exact two_pi_mul_betaX_eq hm.ne' hL.ne' hhbar.ne' ht0.ne'
    have hbz : 2 * Real.pi * betaZ m σ hbar t = (c : ℂ) * (uz t)⁻¹ := by
      refine inv_inj.mp ?_; rw [betaZ_apply]
      conv_lhs => rw [mul_inv_rev, inv_inv]
      conv_rhs => rw [mul_inv_rev, inv_inv]
      dsimp [c, uz]; push_cast
      field_simp [Complex.I_ne_zero, Real.pi_ne_zero, hm.ne', hhbar.ne', hσ.ne', ht0.ne']
    have hw : (m : ℂ) / (2 * Real.pi * Complex.I * hbar * t) = ((c⁻¹ : ℝ) : ℂ) * (-Complex.I) := by
      dsimp [c]; push_cast; field_simp [Complex.I_ne_zero, Real.pi_ne_zero, hm.ne', hhbar.ne',
        ht0.ne']; ring_nf; simp [Complex.I_sq]
    rw [propNormN_apply, hw, hbx, hby, hbz,
      ofReal_mul_cpow (inv_pos.mpr hc_pos) (neg_ne_zero.mpr Complex.I_ne_zero) (3 / 2 : ℂ),
      ofReal_mul_cpow hc_pos (inv_ne_zero hux_ne) (1 / 2 : ℂ),
      ofReal_mul_cpow hc_pos (inv_ne_zero huy_ne) (1 / 2 : ℂ),
      ofReal_mul_cpow hc_pos (inv_ne_zero huz_ne) (1 / 2 : ℂ),
      Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hc_pos.le]
    have hcancel : ((c : ℂ) ^ (3 / 2 : ℂ))⁻¹ *
        ((c : ℂ) ^ (1 / 2 : ℂ) * (c : ℂ) ^ (1 / 2 : ℂ) * (c : ℂ) ^ (1 / 2 : ℂ)) = 1 := by
      rw [show (c : ℂ) ^ (1 / 2 : ℂ) * (c : ℂ) ^ (1 / 2 : ℂ) * (c : ℂ) ^ (1 / 2 : ℂ) =
        ((c : ℂ) ^ (1 / 2 : ℂ)) ^ (3 : ℕ) by ring, ← Complex.cpow_nat_mul,
        show ((3 : ℕ) : ℂ) * (1 / 2 : ℂ) = (3 / 2 : ℂ) by norm_num]
      exact inv_mul_cancel₀ ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero
        (by norm_num : (3 / 2 : ℂ) ≠ 0)).mpr (Complex.ofReal_ne_zero.mpr hc_pos.ne'))
    dsimp [smoothPref, N0]
    linear_combination (N0 * ((ω / 2 * t : ℂ) / Complex.sin (ω / 2 * t)) *
      (-Complex.I) ^ (3 / 2 : ℂ) * ((ux t)⁻¹ ^ (1 / 2 : ℂ) * (uy t)⁻¹ ^ (1 / 2 : ℂ) *
        (uz t)⁻¹ ^ (1 / 2 : ℂ))) * hcancel
  have hsinc_r : Tendsto (fun t : ℝ ↦ ω / 2 * t / Real.sin (ω / 2 * t)) (𝓝[>] 0) (𝓝 1) := by
    have h0_w : Tendsto (fun t : ℝ ↦ ω / 2 * t) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ ω / 2 * t) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hmap : Tendsto (fun t : ℝ ↦ ω / 2 * t) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun t : ℝ ↦ ω / 2 * t) h0_w
        (by filter_upwards [self_mem_nhdsWithin] with t ht
            exact mul_ne_zero (div_ne_zero hω two_ne_zero) ht.ne')
    simpa [inv_div, inv_one] using (Real.tendsto_sin_div_nhdsNE_zero.comp hmap).inv₀ one_ne_zero
  have hsinc_c : Tendsto (fun t : ℝ ↦ (ω / 2 * t : ℂ) / Complex.sin (ω / 2 * t))
      (𝓝[>] 0) (𝓝 1) := by
    have heq : (fun t : ℝ ↦ ((ω / 2 * t / Real.sin (ω / 2 * t) : ℝ) : ℂ)) =
        fun t : ℝ ↦ (ω / 2 * t : ℂ) / Complex.sin (ω / 2 * t) := by ext t; push_cast; rfl
    rw [← heq]
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hsinc_r).mono_right
      (by rw [Complex.ofReal_one])
  have huz_lim : Tendsto uz (𝓝[>] 0) (𝓝 (-Complex.I)) := by
    have hc : ContinuousAt (fun t : ℝ ↦ hbar * t / (m * σ ^ 2)) 0 := by fun_prop
    have h0 : Tendsto (fun t : ℝ ↦ hbar * t / (m * σ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun t : ℝ ↦ ((hbar * t / (m * σ ^ 2) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp h0).mono_right
        (by rw [Complex.ofReal_zero])
    simpa only [uz, zero_sub] using h1.sub tendsto_const_nhds
  have hcpow_I : Tendsto (fun z : ℂ ↦ z ^ (1 / 2 : ℂ)) (𝓝 Complex.I)
      (𝓝 (Complex.I ^ (1 / 2 : ℂ))) :=
    (_root_.continuousAt_cpow_const (by rw [Complex.mem_slitPlane_iff]; right; simp)).tendsto
  have huxp := tendsto_cpow_inv_u_factor (hbar / (m * σ ^ 2)) hsinc_r
  have huyp := tendsto_cpow_inv_u_factor (hbar / (m * L ^ 2)) hsinc_r
  have huzp := hcpow_I.comp
    (by simpa [inv_neg, Complex.inv_I] using huz_lim.inv₀ (neg_ne_zero.mpr Complex.I_ne_zero))
  have hpref_lim : Tendsto smoothPref (𝓝[>] 0) (𝓝 N0) := by
    have hlim :=
      ((((tendsto_const_nhds (x := N0)).mul hsinc_c).mul
        (tendsto_const_nhds (x := (-Complex.I) ^ (3 / 2 : ℂ)))).mul
        ((huxp.mul huyp).mul huzp))
    refine hlim.mono_right ?_; rw [mul_one, mul_assoc N0, cpow_phase_cancel, mul_one]
  have hsm_cont : ContinuousAt (fun t : ℝ ↦ smoothQuadExp m ω R σ L hbar t r) 0 :=
    continuousAt_smoothQuadExp hm hσ r 0 (by simp) (by simp)
  have hsm_val : smoothQuadExp m ω R σ L hbar 0 r =
      -(((r 0 : ℂ) ^ 2 + (r 2 : ℂ) ^ 2) / (2 * (σ : ℂ) ^ 2)) - (r 1 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2) +
        Complex.I / (hbar : ℂ) * ((m * ω * R : ℝ) : ℂ) * (r 1 : ℂ) := by
    simp [smoothQuadExp, uPerp_apply, uPar_apply, div_neg]; ring
  have hexp_lim : Tendsto (fun t : ℝ ↦ Complex.exp (smoothQuadExp m ω R σ L hbar t r)) (𝓝[>] 0)
      (𝓝 (Complex.exp (-(((r 0 : ℂ) ^ 2 + (r 2 : ℂ) ^ 2) / (2 * (σ : ℂ) ^ 2)) -
        (r 1 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2) +
        Complex.I / (hbar : ℂ) * ((m * ω * R : ℝ) : ℂ) * (r 1 : ℂ)))) := by
    rw [← hsm_val]
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      (hsm_cont.tendsto.mono_left nhdsWithin_le_nhds)
  refine Tendsto.congr' hev_eq.symm ?_
  simpa [psi0Init_apply, N0] using hpref_lim.mul hexp_lim

/-- Convergence of `psi1Evolved` as `t → 0+` to `psi1Init σ L (m * ω * R) hbar r`. -/
theorem tendsto_psi1Evolved_zero_right {m ω R σ L hbar : ℝ} (hm : 0 < m) (hω : ω ≠ 0)
    (hσ : 0 < σ) (hL : 0 < L) (hhbar : 0 < hbar) (r : Euclid3) :
    Tendsto (fun t ↦ psi1Evolved m ω R σ L hbar t r) (𝓝[>] 0)
      (𝓝 (psi1Init σ L (m * ω * R) hbar r)) := by
  have hev_eq : (fun t ↦ psi1Evolved m ω R σ L hbar t r) =ᶠ[𝓝[>] 0]
      fun t ↦ vortexFactor m ω σ hbar t r * ((σ : ℂ) ^ 2)⁻¹ * psi0Evolved m ω R σ L hbar t r := by
    filter_upwards [ev_pos_sin_ne_zero hω] with t ⟨ht0, hsin⟩
    exact psi1Evolved_eq_vortexFactor hm hσ hhbar ht0.ne' hsin r
  have hv_lim : Tendsto (fun t ↦ vortexFactor m ω σ hbar t r) (𝓝[>] 0)
      (𝓝 (-(r 0 : ℂ) + Complex.I * (r 2 : ℂ))) := by
    rw [← vortexFactor_zero m ω σ hbar r]
    exact (continuousAt_vortexFactor_zero m ω σ hbar r).tendsto.mono_left nhdsWithin_le_nhds
  have hmul := (hv_lim.mul (tendsto_const_nhds (x := ((σ : ℂ) ^ 2)⁻¹))).mul
    (tendsto_psi0Evolved_zero_right (R := R) hm hω hσ hL hhbar r)
  rw [show (-(r 0 : ℂ) + Complex.I * (r 2 : ℂ)) * ((σ : ℂ) ^ 2)⁻¹ *
      psi0Init σ L (m * ω * R) hbar r = psi1Init σ L (m * ω * R) hbar r by
    rw [psi1Init_eq]; ring] at hmul
  exact hmul.congr' hev_eq.symm

/-! ### 2. Smooth Continuation to Cyclotron Period Multiples `t = n τ` -/

/-- Smooth unitary continuation of `psi0Evolved` at integer cyclotron periods `t = n τ`. -/
noncomputable def psi0PeriodState (m ω R σ L hbar : ℝ) (n : ℕ) (r : Euclid3) : ℂ :=
  let t : ℝ := n * cyclotronPeriod ω
  (Real.sqrt (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2)) : ℂ)⁻¹ * (-1 : ℂ) ^ n *
    (1 - (hbar : ℂ) * t / (Complex.I * m * σ ^ 2)) ^ (-(1 / 2 : ℂ)) *
    Complex.exp (-((r 0 : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) -
      (r 1 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2) +
      Complex.I / (hbar : ℂ) * ((m * ω * R : ℝ) : ℂ) * (r 1 : ℂ) -
      ((r 2 : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) / (1 - (hbar : ℂ) * t / (Complex.I * m * σ ^ 2)))

/-- Unapplied definition of `psi0PeriodState`. -/
theorem psi0PeriodState_def (m ω R σ L hbar : ℝ) (n : ℕ) :
    psi0PeriodState m ω R σ L hbar n = fun r : Euclid3 ↦
      let t : ℝ := n * cyclotronPeriod ω
      (Real.sqrt (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2)) : ℂ)⁻¹ * (-1 : ℂ) ^ n *
        (1 - (hbar : ℂ) * t / (Complex.I * m * σ ^ 2)) ^ (-(1 / 2 : ℂ)) *
        Complex.exp (-((r 0 : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) -
          (r 1 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2) +
          Complex.I / (hbar : ℂ) * ((m * ω * R : ℝ) : ℂ) * (r 1 : ℂ) -
          ((r 2 : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) / (1 - (hbar : ℂ) * t / (Complex.I * m * σ ^ 2))) :=
  (rfl)

/-- Evaluation formula for `psi0PeriodState`. -/
@[simp]
theorem psi0PeriodState_apply (m ω R σ L hbar : ℝ) (n : ℕ) (r : Euclid3) :
    psi0PeriodState m ω R σ L hbar n r =
      let t : ℝ := n * cyclotronPeriod ω
      (Real.sqrt (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2)) : ℂ)⁻¹ * (-1 : ℂ) ^ n *
        (1 - (hbar : ℂ) * t / (Complex.I * m * σ ^ 2)) ^ (-(1 / 2 : ℂ)) *
        Complex.exp (-((r 0 : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) -
          (r 1 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2) +
          Complex.I / (hbar : ℂ) * ((m * ω * R : ℝ) : ℂ) * (r 1 : ℂ) -
          ((r 2 : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) / (1 - (hbar : ℂ) * t / (Complex.I * m * σ ^ 2))) :=
  (rfl)

/-- Smooth unitary continuation of `psi1Evolved` at integer cyclotron periods `t = n τ`. -/
noncomputable def psi1PeriodState (m ω R σ L hbar : ℝ) (n : ℕ) (r : Euclid3) : ℂ :=
  vortexFactor m ω σ hbar (n * cyclotronPeriod ω) r * ((σ : ℂ) ^ 2)⁻¹ *
    psi0PeriodState m ω R σ L hbar n r

/-- Unapplied definition of `psi1PeriodState`. -/
theorem psi1PeriodState_def (m ω R σ L hbar : ℝ) (n : ℕ) :
    psi1PeriodState m ω R σ L hbar n = fun r : Euclid3 ↦
      vortexFactor m ω σ hbar (n * cyclotronPeriod ω) r * ((σ : ℂ) ^ 2)⁻¹ *
        psi0PeriodState m ω R σ L hbar n r := (rfl)

/-- Evaluation formula for `psi1PeriodState`. -/
@[simp]
theorem psi1PeriodState_apply (m ω R σ L hbar : ℝ) (n : ℕ) (r : Euclid3) :
    psi1PeriodState m ω R σ L hbar n r =
      vortexFactor m ω σ hbar (n * cyclotronPeriod ω) r * ((σ : ℂ) ^ 2)⁻¹ *
        psi0PeriodState m ω R σ L hbar n r := (rfl)

/-- At `n = 0`, `psi0PeriodState` recovers `psi0Init σ L (m * ω * R) hbar`. -/
theorem psi0PeriodState_zero (m ω R σ L hbar : ℝ) (r : Euclid3) :
    psi0PeriodState m ω R σ L hbar 0 r = psi0Init σ L (m * ω * R) hbar r := by
  rw [psi0PeriodState_apply, psi0Init_apply]
  simp only [Nat.cast_zero, zero_mul, Complex.ofReal_zero,
    mul_zero, zero_div, sub_zero, pow_zero, mul_one, Complex.one_cpow, div_one]; push_cast; ring_nf

/-- At `n = 0`, `psi1PeriodState` recovers `psi1Init σ L (m * ω * R) hbar`. -/
theorem psi1PeriodState_zero (m ω R σ L hbar : ℝ) (r : Euclid3) :
    psi1PeriodState m ω R σ L hbar 0 r = psi1Init σ L (m * ω * R) hbar r := by
  rw [psi1PeriodState_apply, Nat.cast_zero, zero_mul, vortexFactor_zero, psi0PeriodState_zero,
    psi1Init_eq]
  ring

private theorem re_cpow_neg_half_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let z : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
    0 < (z ^ (-(1 / 2 : ℂ))).re ∧ (z ^ (-(1 / 2 : ℂ))).im < 0 := by
  intro z
  have hz0 : z ≠ 0 := fun h0 ↦ ha.ne' (by simpa [z] using congrArg Complex.re h0)
  have hw_sq : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
    rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
    exact Complex.cpow_nat_inv_pow z two_ne_zero
  set u : ℂ := z ^ (1 / 2 : ℂ)
  have hu_re_nn : 0 ≤ u.re := by
    dsimp [u]; rw [Complex.cpow_def_of_ne_zero hz0, Complex.exp_re]
    have him : (Complex.log z * (1 / 2 : ℂ)).im = z.arg / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.mul_im]
      simp [Complex.log_im]; ring
    rw [him]
    exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith [Complex.arg_le_pi z]⟩)
  have him_sq : 2 * u.re * u.im = b := by
    have hz_im : z.im = b := by simp [z]
    have h := congrArg Complex.im hw_sq
    change (u ^ 2).im = z.im at h
    rw [hz_im, sq, Complex.mul_im] at h
    linarith
  have hu_re : 0 < u.re := by
    rcases eq_or_lt_of_le hu_re_nn with h0 | hp
    · exfalso; change 0 = u.re at h0; rw [← h0] at him_sq; simp at him_sq; linarith
    · exact hp
  have hu_im : 0 < u.im := by nlinarith
  have hinv_eq : z ^ (-(1 / 2 : ℂ)) = u⁻¹ := by
    rw [Complex.cpow_neg, inv_inj]
  rw [hinv_eq, Complex.inv_re, Complex.inv_im]
  have hns : 0 < Complex.normSq u := Complex.normSq_pos.mpr fun h0 ↦ hu_re.ne' (by simp [h0])
  exact ⟨div_pos hu_re hns, div_neg_of_neg_of_pos (neg_neg_of_pos hu_im) hns⟩

private theorem cpow_I_mul_inv_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let z : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
    (Complex.I * z⁻¹) ^ (1 / 2 : ℂ) = Complex.I ^ (1 / 2 : ℂ) * z ^ (-(1 / 2 : ℂ)) := by
  intro z
  have hz0 : z ≠ 0 := fun h0 ↦ ha.ne' (by simpa [z] using congrArg Complex.re h0)
  set P : ℂ := Complex.I ^ (1 / 2 : ℂ) * z ^ (-(1 / 2 : ℂ))
  set Q : ℂ := (Complex.I * z⁻¹) ^ (1 / 2 : ℂ)
  have hQ2 : Q ^ 2 = Complex.I * z⁻¹ := by
    dsimp [Q]; rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
    exact Complex.cpow_nat_inv_pow _ two_ne_zero
  have hP2 : P ^ 2 = Complex.I * z⁻¹ := by
    dsimp [P]; rw [mul_pow, show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num,
      Complex.cpow_nat_inv_pow Complex.I two_ne_zero, ← Complex.cpow_nat_mul,
      show ((2 : ℕ) : ℂ) * -((2 : ℕ) : ℂ)⁻¹ = (-1 : ℂ) by norm_num, Complex.cpow_neg_one]
  have hQ_re : 0 ≤ Q.re := by
    have hne : Complex.I * z⁻¹ ≠ 0 := mul_ne_zero Complex.I_ne_zero (inv_ne_zero hz0)
    rw [show Q = (Complex.I * z⁻¹) ^ (1 / 2 : ℂ) from rfl, Complex.cpow_def_of_ne_zero hne,
      Complex.exp_re]
    have him : (Complex.log (Complex.I * z⁻¹) * (1 / 2 : ℂ)).im = (Complex.I * z⁻¹).arg / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.mul_im]
      simp [Complex.log_im]; ring
    rw [him]
    exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Complex.neg_pi_lt_arg (Complex.I * z⁻¹)],
       by linarith [Complex.arg_le_pi (Complex.I * z⁻¹)]⟩)
  have hI_half : Complex.I ^ (1 / 2 : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I,
      show (Real.pi / 2 * Complex.I) * (1 / 2 : ℂ) = (((Real.pi / 4 : ℝ) : ℂ)) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  have hP_re : 0 < P.re := by
    rcases re_cpow_neg_half_pos ha hb with ⟨hur, hui⟩
    rw [show P = Complex.I ^ (1 / 2 : ℂ) * z ^ (-(1 / 2 : ℂ)) from rfl, hI_half]
    set u := z ^ (-(1 / 2 : ℂ))
    have hre : (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) * u).re =
        (Real.sqrt 2 / 2) * (u.re - u.im) := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre]; exact mul_pos (by positivity) (by linarith)
  have hmul0 : (Q - P) * (Q + P) = 0 := by linear_combination hQ2 - hP2
  rcases mul_eq_zero.mp hmul0 with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hre := congrArg Complex.re hadd
    simp only [Complex.add_re, Complex.zero_re] at hre
    linarith

/-- Right-hand limit `t → (n τ)+` of `psi0Evolved` equals `psi0PeriodState` for all `n : ℕ`. -/
theorem tendsto_psi0Evolved_mul_cyclotronPeriod_right {m ω R σ L hbar : ℝ} (hm : 0 < m)
    (hω : 0 < ω) (hσ : 0 < σ) (hL : 0 < L) (hhbar : 0 < hbar) (n : ℕ) (r : Euclid3) :
    Tendsto (fun t ↦ psi0Evolved m ω R σ L hbar t r) (𝓝[>] (n * cyclotronPeriod ω))
      (𝓝 (psi0PeriodState m ω R σ L hbar n r)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, zero_mul, psi0PeriodState_zero]
    exact tendsto_psi0Evolved_zero_right (R := R) hm hω.ne' hσ hL hhbar r
  set τ : ℝ := cyclotronPeriod ω
  set t0 : ℝ := (n : ℝ) * τ
  have hτ_eq : τ = 2 * Real.pi / ω := cyclotronPeriod_apply ω
  have ht0_pos : 0 < t0 := by
    dsimp [t0]; rw [hτ_eq]; exact mul_pos (Nat.cast_pos.mpr hn) (div_pos Real.two_pi_pos hω)
  let ux_p : ℝ → ℂ := fun t ↦
    ((2 * hbar / (m * ω * σ ^ 2) * Real.sin (ω / 2 * (t - t0)) : ℝ) : ℂ) -
      Complex.I * (Real.cos (ω / 2 * (t - t0)) : ℂ)
  let uy_p : ℝ → ℂ := fun t ↦
    ((2 * hbar / (m * ω * L ^ 2) * Real.sin (ω / 2 * (t - t0)) : ℝ) : ℂ) -
      Complex.I * (Real.cos (ω / 2 * (t - t0)) : ℂ)
  let dz : ℝ → ℂ := fun t ↦ (1 : ℂ) - (hbar : ℂ) * (t : ℂ) / (Complex.I * m * σ ^ 2)
  let N0 : ℂ := (Real.sqrt (Real.pi * σ ^ 2 * Real.sqrt (Real.pi * L ^ 2)) : ℂ)⁻¹
  let smoothPref : ℝ → ℂ := fun t ↦ N0 * (-1 : ℂ) ^ n * (dz t) ^ (-(1 / 2 : ℂ)) *
    ((-Complex.I) ^ (3 / 2 : ℂ) *
      ((ux_p t)⁻¹ ^ (1 / 2 : ℂ) * (uy_p t)⁻¹ ^ (1 / 2 : ℂ) * Complex.I ^ (1 / 2 : ℂ)))
  have hτ_pos : 0 < τ := by rw [hτ_eq]; exact div_pos Real.two_pi_pos hω
  have hev_eq : (fun t ↦ psi0Evolved m ω R σ L hbar t r) =ᶠ[𝓝[>] t0]
      fun t ↦ smoothPref t * Complex.exp (smoothQuadExp m ω R σ L hbar t r) := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith : t0 < t0 + τ)] with t ht
    have ht_pos : 0 < t := lt_trans ht0_pos ht.1
    have hδ0 : 0 < ω / 2 * (t - t0) := mul_pos (by positivity) (sub_pos.mpr ht.1)
    have hδ1 : ω / 2 * (t - t0) < Real.pi := by
      have : t - t0 < 2 * Real.pi / ω := by rw [← hτ_eq]; linarith [ht.2]
      calc ω / 2 * (t - t0) < ω / 2 * (2 * Real.pi / ω) :=
            mul_lt_mul_of_pos_left this (by positivity)
        _ = Real.pi := by field_simp [hω.ne']
    have hsin_δ_pos : 0 < Real.sin (ω / 2 * (t - t0)) := Real.sin_pos_of_pos_of_lt_pi hδ0 hδ1
    have hang : ω / 2 * t = (n : ℝ) * Real.pi + ω / 2 * (t - t0) := by
      dsimp [t0]; rw [hτ_eq]; field_simp [hω.ne']; ring
    have hsin_eq : Real.sin (ω / 2 * t) = (-1 : ℝ) ^ n * Real.sin (ω / 2 * (t - t0)) := by
      rw [hang, Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; ring
    have hcos_eq : Real.cos (ω / 2 * t) = (-1 : ℝ) ^ n * Real.cos (ω / 2 * (t - t0)) := by
      rw [hang, Real.cos_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; ring
    have hsin_ne : Real.sin (ω / 2 * t) ≠ 0 := by
      rw [hsin_eq]; exact mul_ne_zero (pow_ne_zero n (by norm_num)) hsin_δ_pos.ne'
    have hcot_eq : (Real.cos (ω / 2 * t) : ℂ) / (Real.sin (ω / 2 * t) : ℂ) =
        (Real.cos (ω / 2 * (t - t0)) : ℂ) / (Real.sin (ω / 2 * (t - t0)) : ℂ) := by
      rw [hcos_eq, hsin_eq]; push_cast
      have hm1 : ((-1 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
      field_simp [hm1]
    rw [psi0Evolved_eq_pref_mul_exp,
      psi0QuadExp_eq_smoothQuadExp hm hhbar hσ hL hω.ne' ht_pos.ne' hsin_ne r]
    congr 1
    set c : ℝ := 4 * Real.pi * hbar / (m * ω) * Real.sin (ω / 2 * (t - t0))
    have hc_pos : 0 < c := by positivity
    set a : ℝ := 2 * Real.pi * hbar * t / m
    have ha_pos : 0 < a := by positivity
    have hux_ne : ux_p t ≠ 0 := complex_sub_I_mul_ne_zero (by positivity) _
    have huy_ne : uy_p t ≠ 0 := complex_sub_I_mul_ne_zero (by positivity) _
    let sδ : ℝ := Real.sin (ω / 2 * (t - t0))
    let cδ : ℝ := Real.cos (ω / 2 * (t - t0))
    have hsδ_eq : Real.sin (ω / 2 * (t - t0)) = sδ := rfl
    have hcδ_eq : Real.cos (ω / 2 * (t - t0)) = cδ := rfl
    have hsδ_ne : sδ ≠ 0 := hsin_δ_pos.ne'
    have hbx : 2 * Real.pi * betaX m ω σ hbar t = (c : ℂ) * (ux_p t)⁻¹ := by
      refine inv_inj.mp ?_; rw [betaX_apply]
      conv_lhs => rw [mul_inv_rev, inv_inv]
      conv_rhs => rw [mul_inv_rev, inv_inv]
      rw [hcot_eq]
      dsimp [c, ux_p]
      rw [hsδ_eq, hcδ_eq]
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
      field_simp [Complex.I_ne_zero, Real.pi_ne_zero, hm.ne', hω.ne', hhbar.ne', hσ.ne',
        hsδ_ne]; ring
    have hby : 2 * Real.pi * betaY m ω L hbar t = (c : ℂ) * (uy_p t)⁻¹ := by
      refine inv_inj.mp ?_; rw [betaY_apply]
      conv_lhs => rw [mul_inv_rev, inv_inv]
      conv_rhs => rw [mul_inv_rev, inv_inv]
      rw [hcot_eq]
      dsimp [c, uy_p]
      rw [hsδ_eq, hcδ_eq]
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
      field_simp [Complex.I_ne_zero, Real.pi_ne_zero, hm.ne', hω.ne', hhbar.ne', hL.ne',
        hsδ_ne]; ring
    have hdz_eq : dz t = (1 : ℂ) + Complex.I * ((hbar * t / (m * σ ^ 2) : ℝ) : ℂ) := by
      dsimp [dz]; push_cast; field_simp [Complex.I_ne_zero, hm.ne', hσ.ne']; ring_nf
      simp [Complex.I_sq]; ring
    have hdz_ne : dz t ≠ 0 := vortexFactor_axialDenom_ne_zero hm hσ hbar t
    have hbz : 2 * Real.pi * betaZ m σ hbar t = (a : ℂ) * (Complex.I * (dz t)⁻¹) := by
      refine inv_inj.mp ?_; rw [betaZ_apply]
      conv_lhs => rw [mul_inv_rev, inv_inv]
      conv_rhs => rw [mul_inv_rev, mul_inv_rev, inv_inv]
      rw [hdz_eq]
      dsimp [a]; push_cast
      field_simp [Complex.I_ne_zero, Real.pi_ne_zero, hm.ne', hhbar.ne', hσ.ne', ht_pos.ne']
      ring_nf; simp [Complex.I_sq]
    have hw : (m : ℂ) / (2 * Real.pi * Complex.I * hbar * t) = ((a⁻¹ : ℝ) : ℂ) * (-Complex.I) := by
      dsimp [a]; push_cast
      field_simp [Complex.I_ne_zero, Real.pi_ne_zero, hm.ne', hhbar.ne', ht_pos.ne']
      ring_nf; simp [Complex.I_sq]
    have hdz_cpow : (Complex.I * (dz t)⁻¹) ^ (1 / 2 : ℂ) =
        Complex.I ^ (1 / 2 : ℂ) * (dz t) ^ (-(1 / 2 : ℂ)) := by
      rw [hdz_eq]; exact cpow_I_mul_inv_eq one_pos (by positivity)
    have hcc : (c : ℂ) ^ (1 / 2 : ℂ) * (c : ℂ) ^ (1 / 2 : ℂ) = (c : ℂ) := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hc_pos.ne'),
        show (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 by norm_num, Complex.cpow_one]
    have hc_sin : ((ω / 2 * t : ℂ) / Complex.sin (ω / 2 * t)) * (c : ℂ) =
        (-1 : ℂ) ^ n * (a : ℂ) := by
      have hsc : Complex.sin (ω / 2 * t) = (-1 : ℂ) ^ n * (sδ : ℂ) := by
        rw [show (ω / 2 * t : ℂ) = ((ω / 2 * t : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sin,
          hsin_eq, hsδ_eq]
        simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
      have hneg1 : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hsc]; dsimp [c, a]; rw [hsδ_eq]
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hsδ_C : (sδ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsδ_ne
      have hm1 : ((-1 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
      change ((ω : ℂ) / 2 * (t : ℂ) / ((-1 : ℂ) ^ n * (sδ : ℂ))) *
          (4 * (Real.pi : ℂ) * (hbar : ℂ) / ((m : ℂ) * (ω : ℂ)) * (sδ : ℂ)) =
        (-1 : ℂ) ^ n * (2 * (Real.pi : ℂ) * (hbar : ℂ) * (t : ℂ) / (m : ℂ))
      field_simp [hm.ne', hω.ne', hsδ_C, hm1]
      rw [hneg1]; ring
    have ha_pow : (a : ℂ) ^ (-3 / 2 : ℂ) * (a : ℂ) * (a : ℂ) ^ (1 / 2 : ℂ) = 1 := by
      have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
      rw [mul_assoc]; nth_rw 2 [← Complex.cpow_one (a : ℂ)]
      rw [← Complex.cpow_add _ _ haC, ← Complex.cpow_add _ _ haC,
        show (-3 / 2 : ℂ) + ((1 : ℂ) + (1 / 2 : ℂ)) = 0 by norm_num, Complex.cpow_zero]
    rw [propNormN_apply, hw, hbx, hby, hbz,
      ofReal_mul_cpow (inv_pos.mpr ha_pos) (neg_ne_zero.mpr Complex.I_ne_zero) (3 / 2 : ℂ),
      ofReal_mul_cpow hc_pos (inv_ne_zero hux_ne) (1 / 2 : ℂ),
      ofReal_mul_cpow hc_pos (inv_ne_zero huy_ne) (1 / 2 : ℂ),
      ofReal_mul_cpow ha_pos (mul_ne_zero Complex.I_ne_zero (inv_ne_zero hdz_ne)) (1 / 2 : ℂ),
      hdz_cpow, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg ha_pos.le,
      show ((a : ℂ) ^ (3 / 2 : ℂ))⁻¹ = (a : ℂ) ^ (-3 / 2 : ℂ) by
        rw [← Complex.cpow_neg]; norm_num]
    calc (a : ℂ) ^ (-3 / 2 : ℂ) * (-Complex.I) ^ (3 / 2 : ℂ) *
          ((ω / 2 * t : ℂ) / Complex.sin (ω / 2 * t)) * N0 *
          ((c : ℂ) ^ (1 / 2 : ℂ) * (ux_p t)⁻¹ ^ (1 / 2 : ℂ) *
            ((c : ℂ) ^ (1 / 2 : ℂ) * (uy_p t)⁻¹ ^ (1 / 2 : ℂ)) *
            ((a : ℂ) ^ (1 / 2 : ℂ) * (Complex.I ^ (1 / 2 : ℂ) * (dz t) ^ (-(1 / 2 : ℂ)))))
        = N0 * ((a : ℂ) ^ (-3 / 2 : ℂ) * (((ω / 2 * t : ℂ) / Complex.sin (ω / 2 * t)) *
            ((c : ℂ) ^ (1 / 2 : ℂ) * (c : ℂ) ^ (1 / 2 : ℂ))) * (a : ℂ) ^ (1 / 2 : ℂ)) *
          (dz t) ^ (-(1 / 2 : ℂ)) *
          ((-Complex.I) ^ (3 / 2 : ℂ) *
            ((ux_p t)⁻¹ ^ (1 / 2 : ℂ) * (uy_p t)⁻¹ ^ (1 / 2 : ℂ) * Complex.I ^ (1 / 2 : ℂ))) := by
            ring
      _ = N0 * (-1 : ℂ) ^ n * (dz t) ^ (-(1 / 2 : ℂ)) *
          ((-Complex.I) ^ (3 / 2 : ℂ) *
            ((ux_p t)⁻¹ ^ (1 / 2 : ℂ) * (uy_p t)⁻¹ ^ (1 / 2 : ℂ) * Complex.I ^ (1 / 2 : ℂ))) := by
            rw [hcc, hc_sin, show (a : ℂ) ^ (-3 / 2 : ℂ) * ((-1 : ℂ) ^ n * (a : ℂ)) *
              (a : ℂ) ^ (1 / 2 : ℂ) = (-1 : ℂ) ^ n * ((a : ℂ) ^ (-3 / 2 : ℂ) * (a : ℂ) *
                (a : ℂ) ^ (1 / 2 : ℂ)) by ring, ha_pow, mul_one]
  have hdz_lim : Tendsto (fun t ↦ (dz t) ^ (-(1 / 2 : ℂ))) (𝓝[>] t0)
      (𝓝 ((dz t0) ^ (-(1 / 2 : ℂ)))) := by
    have hdz_c : ContinuousAt dz t0 := by dsimp [dz]; fun_prop
    have hslit : dz t0 ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; left
      rw [show dz t0 = (1 : ℂ) + Complex.I * ((hbar * t0 / (m * σ ^ 2) : ℝ) : ℂ) by
        dsimp [dz]; push_cast; field_simp [Complex.I_ne_zero, hm.ne', hσ.ne']; ring_nf
        simp [Complex.I_sq]; ring]
      simp only [Complex.add_re, Complex.one_re, Complex.I_mul_re, Complex.ofReal_im,
        neg_zero, add_zero, zero_lt_one]
    exact ((_root_.continuousAt_cpow_const hslit).comp hdz_c).tendsto.mono_left nhdsWithin_le_nhds
  have hux_lim : Tendsto (fun t ↦ (ux_p t)⁻¹ ^ (1 / 2 : ℂ)) (𝓝[>] t0)
      (𝓝 (Complex.I ^ (1 / 2 : ℂ))) := by
    have hux_c : ContinuousAt ux_p t0 := by dsimp [ux_p]; fun_prop
    have hux_val : ux_p t0 = -Complex.I := by simp [ux_p]
    have hux_inv : Tendsto (fun t ↦ (ux_p t)⁻¹) (𝓝[>] t0) (𝓝 Complex.I) := by
      have ht0 :=
        (hux_c.inv₀ (by rw [hux_val]; exact neg_ne_zero.mpr Complex.I_ne_zero)).tendsto
      change Tendsto (fun t ↦ (ux_p t)⁻¹) (𝓝 t0) (𝓝 (ux_p t0)⁻¹) at ht0
      rw [hux_val, inv_neg, Complex.inv_I, neg_neg] at ht0
      exact ht0.mono_left (nhdsWithin_le_nhds : 𝓝[>] t0 ≤ 𝓝 t0)
    have hcp : ContinuousAt (fun z : ℂ ↦ z ^ (1 / 2 : ℂ)) Complex.I :=
      _root_.continuousAt_cpow_const (by rw [Complex.mem_slitPlane_iff]; right; simp)
    exact hcp.tendsto.comp hux_inv
  have huy_lim : Tendsto (fun t ↦ (uy_p t)⁻¹ ^ (1 / 2 : ℂ)) (𝓝[>] t0)
      (𝓝 (Complex.I ^ (1 / 2 : ℂ))) := by
    have huy_c : ContinuousAt uy_p t0 := by dsimp [uy_p]; fun_prop
    have huy_val : uy_p t0 = -Complex.I := by simp [uy_p]
    have huy_inv : Tendsto (fun t ↦ (uy_p t)⁻¹) (𝓝[>] t0) (𝓝 Complex.I) := by
      have ht0 :=
        (huy_c.inv₀ (by rw [huy_val]; exact neg_ne_zero.mpr Complex.I_ne_zero)).tendsto
      change Tendsto (fun t ↦ (uy_p t)⁻¹) (𝓝 t0) (𝓝 (uy_p t0)⁻¹) at ht0
      rw [huy_val, inv_neg, Complex.inv_I, neg_neg] at ht0
      exact ht0.mono_left (nhdsWithin_le_nhds : 𝓝[>] t0 ≤ 𝓝 t0)
    have hcp : ContinuousAt (fun z : ℂ ↦ z ^ (1 / 2 : ℂ)) Complex.I :=
      _root_.continuousAt_cpow_const (by rw [Complex.mem_slitPlane_iff]; right; simp)
    exact hcp.tendsto.comp huy_inv
  have hpref_lim : Tendsto smoothPref (𝓝[>] t0)
      (𝓝 (N0 * (-1 : ℂ) ^ n * (dz t0) ^ (-(1 / 2 : ℂ)))) := by
    have hlim :=
      (((tendsto_const_nhds (x := N0 * (-1 : ℂ) ^ n)).mul hdz_lim).mul
        ((tendsto_const_nhds (x := (-Complex.I) ^ (3 / 2 : ℂ))).mul
          ((hux_lim.mul huy_lim).mul (tendsto_const_nhds (x := Complex.I ^ (1 / 2 : ℂ))))))
    refine hlim.mono_right ?_; rw [cpow_phase_cancel, mul_one]
  have hd1_val : ∀ a : ℝ, ((Real.sin (ω / 2 * t0) : ℂ) *
      (2 * (hbar : ℂ) / (Complex.I * m * ω * a ^ 2)) - (Real.cos (ω / 2 * t0) : ℂ)) =
      -((-1 : ℂ) ^ n) := fun a ↦ by
    have hθ : ω / 2 * t0 = n * Real.pi := by
      dsimp [t0]; rw [hτ_eq]; field_simp [hω.ne']
    rw [hθ, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; simp
  have hd1x : ((Real.sin (ω / 2 * t0) : ℂ) *
      (2 * (hbar : ℂ) / (Complex.I * m * ω * σ ^ 2)) - (Real.cos (ω / 2 * t0) : ℂ)) ≠ 0 := by
    rw [hd1_val σ]; exact neg_ne_zero.mpr (pow_ne_zero n (by norm_num))
  have hd1y : ((Real.sin (ω / 2 * t0) : ℂ) *
      (2 * (hbar : ℂ) / (Complex.I * m * ω * L ^ 2)) - (Real.cos (ω / 2 * t0) : ℂ)) ≠ 0 := by
    rw [hd1_val L]; exact neg_ne_zero.mpr (pow_ne_zero n (by norm_num))
  have hsm_cont : ContinuousAt (fun t : ℝ ↦ smoothQuadExp m ω R σ L hbar t r) t0 :=
    continuousAt_smoothQuadExp hm hσ r t0 hd1x hd1y
  have hsm_val : smoothQuadExp m ω R σ L hbar t0 r =
      -((r 0 : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) - (r 1 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2) +
        Complex.I / (hbar : ℂ) * ((m * ω * R : ℝ) : ℂ) * (r 1 : ℂ) -
        ((r 2 : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) /
          (1 - (hbar : ℂ) * t0 / (Complex.I * m * σ ^ 2)) := by
    have hθ : ω / 2 * t0 = n * Real.pi := by
      dsimp [t0]; rw [hτ_eq]; field_simp [hω.ne']
    have hm1 : ((-1 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    have hsq1 : ((-1 : ℂ) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have huperp : (uPerp ω t0 r : ℂ) = (-1 : ℂ) ^ n * (r 0 : ℂ) := by
      rw [uPerp_apply, hθ, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; push_cast; ring
    have hupar : (uPar ω t0 r : ℂ) = (-1 : ℂ) ^ n * (r 1 : ℂ) := by
      rw [uPar_apply, hθ, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; push_cast; ring
    dsimp only [smoothQuadExp]
    rw [huperp, hupar, hθ, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
    simp only [Complex.ofReal_zero, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      mul_zero, zero_mul, add_zero, zero_sub]
    rw [show ((-1 : ℂ) ^ n * (r 0 : ℂ)) ^ 2 = ((-1 : ℂ) ^ n) ^ 2 * (r 0 : ℂ) ^ 2 by ring,
      show ((-1 : ℂ) ^ n * (r 1 : ℂ)) ^ 2 = ((-1 : ℂ) ^ n) ^ 2 * (r 1 : ℂ) ^ 2 by ring, hsq1,
      one_mul]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hm.ne', Complex.ofReal_ne_zero.mpr hhbar.ne',
      Complex.ofReal_ne_zero.mpr hσ.ne', Complex.ofReal_ne_zero.mpr hL.ne', hm1]
    ring
  have hexp_lim : Tendsto (fun t : ℝ ↦ Complex.exp (smoothQuadExp m ω R σ L hbar t r)) (𝓝[>] t0)
      (𝓝 (Complex.exp (-((r 0 : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) - (r 1 : ℂ) ^ 2 / (2 * (L : ℂ) ^ 2) +
        Complex.I / (hbar : ℂ) * ((m * ω * R : ℝ) : ℂ) * (r 1 : ℂ) -
        ((r 2 : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) /
          (1 - (hbar : ℂ) * t0 / (Complex.I * m * σ ^ 2))))) := by
    rw [← hsm_val]
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      (hsm_cont.tendsto.mono_left nhdsWithin_le_nhds)
  refine Tendsto.congr' hev_eq.symm ?_
  simpa [psi0PeriodState_apply, N0, dz, t0, τ] using hpref_lim.mul hexp_lim

/-- Right-hand limit `t → (n τ)+` of `psi1Evolved` equals `psi1PeriodState` for all `n : ℕ`. -/
theorem tendsto_psi1Evolved_mul_cyclotronPeriod_right {m ω R σ L hbar : ℝ} (hm : 0 < m)
    (hω : 0 < ω) (hσ : 0 < σ) (hL : 0 < L) (hhbar : 0 < hbar) (n : ℕ) (r : Euclid3) :
    Tendsto (fun t ↦ psi1Evolved m ω R σ L hbar t r) (𝓝[>] (n * cyclotronPeriod ω))
      (𝓝 (psi1PeriodState m ω R σ L hbar n r)) := by
  set t0 : ℝ := n * cyclotronPeriod ω
  have hτ_eq : cyclotronPeriod ω = 2 * Real.pi / ω := cyclotronPeriod_apply ω
  have hev_eq : (fun t ↦ psi1Evolved m ω R σ L hbar t r) =ᶠ[𝓝[>] t0]
      fun t ↦ vortexFactor m ω σ hbar t r * ((σ : ℂ) ^ 2)⁻¹ * psi0Evolved m ω R σ L hbar t r := by
    filter_upwards [Ioo_mem_nhdsGT (by
      rw [hτ_eq]; linarith [div_pos Real.two_pi_pos hω] : t0 < t0 + cyclotronPeriod ω)] with t ht
    have ht_pos : 0 < t := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg n)
      (by rw [hτ_eq]; exact (div_pos Real.two_pi_pos hω).le)) ht.1
    have hδ0 : 0 < ω / 2 * (t - t0) := mul_pos (by positivity) (sub_pos.mpr ht.1)
    have hδ1 : ω / 2 * (t - t0) < Real.pi := by
      have : t - t0 < 2 * Real.pi / ω := by rw [← hτ_eq]; linarith [ht.2]
      calc ω / 2 * (t - t0) < ω / 2 * (2 * Real.pi / ω) :=
            mul_lt_mul_of_pos_left this (by positivity)
        _ = Real.pi := by field_simp [hω.ne']
    have hang : ω / 2 * t = (n : ℝ) * Real.pi + ω / 2 * (t - t0) := by
      dsimp [t0]; rw [hτ_eq]; field_simp [hω.ne']; ring
    have hsin_ne : Real.sin (ω / 2 * t) ≠ 0 := by
      rw [hang, Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, zero_mul, zero_add]
      exact mul_ne_zero (pow_ne_zero n (by norm_num))
        (Real.sin_pos_of_pos_of_lt_pi hδ0 hδ1).ne'
    exact psi1Evolved_eq_vortexFactor hm hσ hhbar ht_pos.ne' hsin_ne r
  have hv_cont : ContinuousAt (fun t ↦ vortexFactor m ω σ hbar t r) t0 := by
    have hd1 : ((Real.sin (ω / 2 * t0) : ℂ) *
        (2 * (hbar : ℂ) / (Complex.I * m * ω * σ ^ 2)) - (Real.cos (ω / 2 * t0) : ℂ)) ≠ 0 :=
      vortexFactor_transverseDenom_ne_zero hm hσ hhbar ω t0
    have hd2 : (1 : ℂ) - (hbar : ℂ) * (t0 : ℂ) / (Complex.I * m * σ ^ 2) ≠ 0 :=
      vortexFactor_axialDenom_ne_zero hm hσ hbar t0
    have h1 := ContinuousAt.div (f := fun t : ℝ ↦ (Real.cos (ω / 2 * t) : ℂ) * (r 0 : ℂ) +
        (Real.sin (ω / 2 * t) : ℂ) * (r 1 : ℂ))
        (by fun_prop) (continuousAt_vortexDenom m ω σ hbar t0) hd1
    have h2 : ContinuousAt (fun t : ℝ ↦
        Complex.I * ((r 2 : ℂ) / (1 - (hbar : ℂ) * t / (Complex.I * m * σ ^ 2)))) t0 :=
      continuousAt_const.mul (ContinuousAt.div continuousAt_const (by fun_prop) hd2)
    exact (h1.add h2).congr
      (Filter.Eventually.of_forall fun t ↦ (vortexFactor_apply m ω σ hbar t r).symm)
  have hmul := ((hv_cont.tendsto.mono_left nhdsWithin_le_nhds).mul
      (tendsto_const_nhds (x := ((σ : ℂ) ^ 2)⁻¹))).mul
    (tendsto_psi0Evolved_mul_cyclotronPeriod_right (R := R) hm hω hσ hL hhbar n r)
  exact hmul.congr' hev_eq.symm

end Papers.arxiv_1202_5462
