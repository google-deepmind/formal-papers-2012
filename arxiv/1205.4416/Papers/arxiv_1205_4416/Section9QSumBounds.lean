/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.Section8QSumBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 9 Gaussian Tail Truncation & Arithmetic `q`-Sum Bounds (`X ≤ q ≤ M`)

Provides the four analytic/arithmetic lemmas used in `Section9MinorArcs.lean` (`thm:IQM`):
1. `tsum_gauss_4d_tail_le`: truncates a 4D Gaussian-weighted `tsum` over `(ℤ × ℤ) × (ℤ × ℤ)`
   to the finite box `[-L, L]^4` with explicit exponential tail
   `B * (1 + 1 / √(c₀ / 2))^4 * exp(-(π / 2) * c₀ * L^2)`.
2. `section9_offdiag_q_sum_le`: bounds the `q ∈ [X_nat, M_nat]` sum for `I_Q^{(≠)}` (`a ≠ a'`).
3. `section9_diag_neq_q_sum_le`: bounds the `q ∈ [X_nat, M_nat]` sum for `I_Q^{(=, ≠)}` (`a = a'`,
   `Δ ≠ 0`) via the 5-factor splitting `q = q_1 * g * q_sq * q_d * qt` (`g = gcd(q_sf, a)`).
4. `section9_diag_zero_q_sum_le`: bounds the `q ∈ [X_nat, M_nat]` sum for the `(m, n) = (0, 0)`
   diagonal term via telescoping `1 / k^2 ≤ 1 / (k - 1) - 1 / k`.
-/

public section

namespace Papers.arxiv_1205_4416

open Finset Real

/-- Sum of nonneg terms over a `biUnion` is at most the double sum. -/
private lemma finset_sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ ↦ hf b
    linarith

/-! ### 1. 4D Gaussian Truncation & Exponential Tail Bound -/

/-- 1D Gaussian lattice sum bound `∑' n : ℤ, exp (-(π * c * n^2)) ≤ 1 + 1 / √c` for `c > 0`. -/
theorem tsum_exp_neg_pi_mul_sq_le_s9 {c : ℝ} (hc : 0 < c) :
    ∑' n : ℤ, Real.exp (-(Real.pi * c * (n : ℝ) ^ 2)) ≤ 1 + 1 / Real.sqrt c := by
  have hrew : (fun n : ℤ ↦ Real.exp (-(Real.pi * c * (n : ℝ) ^ 2))) =
      fun n : ℤ ↦ Real.exp (-(Real.pi * c) * (n : ℝ) ^ 2) := by
    ext n; congr 1; ring
  rw [hrew]
  refine (tsum_exp_neg_sq_le (mul_pos Real.pi_pos hc)).trans_eq ?_
  rw [show Real.pi / (Real.pi * c) = 1 / c by field_simp, Real.sqrt_div zero_le_one,
    Real.sqrt_one]

/-- Truncates a 4D Gaussian-weighted `tsum` over `ℤ × ℤ` × `ℤ × ℤ` to `[-L, L]^4` with an explicit
exponential tail bound. -/
theorem tsum_gauss_4d_tail_le {c₀ B : ℝ} (hc₀ : 0 < c₀) (hB : 0 ≤ B) {L : ℕ}
    (f : ℤ × ℤ → ℤ × ℤ → ℝ) (hf_nn : ∀ x y, 0 ≤ f x y) (hf_le : ∀ x y, f x y ≤ B) :
    let box2 := Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)
    ∑' x : ℤ × ℤ, ∑' y : ℤ × ℤ,
        Real.exp (-(Real.pi * c₀ * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2))) *
        Real.exp (-(Real.pi * c₀ * ((y.1 : ℝ) ^ 2 + (y.2 : ℝ) ^ 2))) * f x y ≤
      ∑ x ∈ box2, ∑ y ∈ box2,
        Real.exp (-(Real.pi * c₀ * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2))) *
        Real.exp (-(Real.pi * c₀ * ((y.1 : ℝ) ^ 2 + (y.2 : ℝ) ^ 2))) * f x y +
      B * (1 + 1 / Real.sqrt (c₀ / 2)) ^ 4 * Real.exp (-(Real.pi / 2 * c₀ * (L : ℝ) ^ 2)) := by
  intro box2
  let w : ℝ → ℤ → ℝ := fun c n ↦ Real.exp (-(Real.pi * c * (n : ℝ) ^ 2))
  let W : ℝ → ℤ × ℤ → ℝ := fun c x ↦ Real.exp (-(Real.pi * c * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2)))
  have hW_eq : ∀ (c : ℝ) (x : ℤ × ℤ), W c x = w c x.1 * w c x.2 := fun c x ↦ by
    dsimp only [W, w]; rw [← Real.exp_add]; congr 1; ring
  have hw_sb : ∀ {c : ℝ}, 0 < c → Summable (w c) := fun {c} hc ↦ by
    have h := summable_exp_neg_sq (mul_pos Real.pi_pos hc)
    convert h using 1; ext n; dsimp only [w]; congr 1; ring
  have hW_sb : ∀ {c : ℝ}, 0 < c → Summable (W c) := fun {c} hc ↦ by
    have h1 := (hw_sb hc).mul_of_nonneg (hw_sb hc)
      (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
    convert h1 using 1; ext x; exact hW_eq c x
  have hW_tsum : ∀ {c : ℝ}, 0 < c → ∑' x : ℤ × ℤ, W c x = (∑' n : ℤ, w c n) ^ 2 := fun {c} hc ↦ by
    have h1 := (hw_sb hc).mul_of_nonneg (hw_sb hc)
      (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
    calc ∑' x : ℤ × ℤ, W c x = ∑' x : ℤ × ℤ, w c x.1 * w c x.2 := by
          congr 1; ext x; exact hW_eq c x
      _ = ∑' n : ℤ, ∑' m : ℤ, w c n * w c m := h1.tsum_prod
      _ = (∑' n : ℤ, w c n) ^ 2 := by simp_rw [tsum_mul_left, tsum_mul_right, sq]
  let G : (ℤ × ℤ) × (ℤ × ℤ) → ℝ := fun xy ↦ W c₀ xy.1 * W c₀ xy.2 * f xy.1 xy.2
  have hG_nn : ∀ xy, 0 ≤ G xy := fun xy ↦
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (hf_nn xy.1 xy.2)
  have hG_sb : Summable G := by
    have hdom := ((hW_sb hc₀).mul_of_nonneg (hW_sb hc₀)
      (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)).mul_right B
    exact Summable.of_nonneg_of_le hG_nn
      (fun xy ↦ mul_le_mul_of_nonneg_left (hf_le xy.1 xy.2)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) hdom
  have hG_prod : ∑' x : ℤ × ℤ, ∑' y : ℤ × ℤ, G (x, y) = ∑' xy : (ℤ × ℤ) × (ℤ × ℤ), G xy :=
    hG_sb.tsum_prod.symm
  -- Split G = G_in + G_out on box4 := box2 ×ˢ box2
  set box4 := box2 ×ˢ box2
  let G_in : (ℤ × ℤ) × (ℤ × ℤ) → ℝ := fun xy ↦ if xy ∈ box4 then G xy else 0
  let G_out : (ℤ × ℤ) × (ℤ × ℤ) → ℝ := fun xy ↦ if xy ∈ box4 then 0 else G xy
  have hG_split : G = fun xy ↦ G_in xy + G_out xy := by
    ext xy; dsimp only [G_in, G_out]; split_ifs <;> ring
  have hG_in_sb : Summable G_in :=
    Summable.of_nonneg_of_le (fun xy ↦ by dsimp only [G_in]; split_ifs <;> [exact hG_nn xy; rfl])
      (fun xy ↦ by dsimp only [G_in]; split_ifs <;> [rfl; exact hG_nn xy]) hG_sb
  have hG_out_sb : Summable G_out :=
    Summable.of_nonneg_of_le (fun xy ↦ by dsimp only [G_out]; split_ifs <;> [rfl; exact hG_nn xy])
      (fun xy ↦ by dsimp only [G_out]; split_ifs <;> [exact hG_nn xy; rfl]) hG_sb
  have hin_eq : ∑' xy, G_in xy = ∑ x ∈ box2, ∑ y ∈ box2, G (x, y) := by
    rw [tsum_eq_sum (s := box4) (fun xy hxy ↦ by simp [G_in, hxy])]
    have hcongr : ∑ xy ∈ box4, G_in xy = ∑ xy ∈ box4, G xy :=
      Finset.sum_congr rfl (fun xy hxy ↦ by simp [G_in, hxy])
    rw [hcongr]
    exact Finset.sum_product box2 box2 G
  have hc2 : 0 < c₀ / 2 := by positivity
  have hdom_out_sb : Summable (fun xy : (ℤ × ℤ) × (ℤ × ℤ) ↦
      B * Real.exp (-(Real.pi / 2 * c₀ * (L : ℝ) ^ 2)) * (W (c₀ / 2) xy.1 * W (c₀ / 2) xy.2)) :=
    ((hW_sb hc2).mul_of_nonneg (hW_sb hc2)
      (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)).mul_left _
  have hout_pt : ∀ xy, G_out xy ≤
      B * Real.exp (-(Real.pi / 2 * c₀ * (L : ℝ) ^ 2)) * (W (c₀ / 2) xy.1 * W (c₀ / 2) xy.2) := by
    intro xy
    dsimp only [G_out]
    split_ifs with hmem
    · positivity
    · have hnorm_ge : (L : ℝ) ^ 2 ≤
          (xy.1.1 : ℝ) ^ 2 + (xy.1.2 : ℝ) ^ 2 + (xy.2.1 : ℝ) ^ 2 + (xy.2.2 : ℝ) ^ 2 := by
        have hnot : ¬ ((-(L : ℤ) ≤ xy.1.1 ∧ xy.1.1 ≤ (L : ℤ)) ∧
            (-(L : ℤ) ≤ xy.1.2 ∧ xy.1.2 ≤ (L : ℤ)) ∧
            (-(L : ℤ) ≤ xy.2.1 ∧ xy.2.1 ≤ (L : ℤ)) ∧
            (-(L : ℤ) ≤ xy.2.2 ∧ xy.2.2 ≤ (L : ℤ))) := by
          intro h; apply hmem
          exact Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr h.1, Finset.mem_Icc.mpr h.2.1⟩,
             Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr h.2.2.1, Finset.mem_Icc.mpr h.2.2.2⟩⟩
        have hsq_of : ∀ z : ℤ, ¬ (-(L : ℤ) ≤ z ∧ z ≤ (L : ℤ)) → (L : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 := by
          intro z hz
          have h1 : (L : ℝ) ≤ |(z : ℝ)| := by
            rcases lt_or_ge z (-(L : ℤ)) with hlt | hge
            · have h2 : (L : ℝ) < -(z : ℝ) := by exact_mod_cast (by omega : (L : ℤ) < -z)
              have h3 : -(z : ℝ) ≤ |(z : ℝ)| := neg_le_abs _
              linarith
            · have hgt : (L : ℤ) < z := by omega
              have h2 : (L : ℝ) < (z : ℝ) := by exact_mod_cast hgt
              have h3 : (z : ℝ) ≤ |(z : ℝ)| := le_abs_self _
              linarith
          calc (L : ℝ) ^ 2 ≤ |(z : ℝ)| ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
            _ = (z : ℝ) ^ 2 := sq_abs _
        by_cases h1 : -(L : ℤ) ≤ xy.1.1 ∧ xy.1.1 ≤ (L : ℤ)
        · by_cases h2 : -(L : ℤ) ≤ xy.1.2 ∧ xy.1.2 ≤ (L : ℤ)
          · by_cases h3 : -(L : ℤ) ≤ xy.2.1 ∧ xy.2.1 ≤ (L : ℤ)
            · have h4 : ¬ (-(L : ℤ) ≤ xy.2.2 ∧ xy.2.2 ≤ (L : ℤ)) := fun h ↦ hnot ⟨h1, h2, h3, h⟩
              linarith [hsq_of _ h4, sq_nonneg (xy.1.1 : ℝ), sq_nonneg (xy.1.2 : ℝ),
                sq_nonneg (xy.2.1 : ℝ)]
            · linarith [hsq_of _ h3, sq_nonneg (xy.1.1 : ℝ), sq_nonneg (xy.1.2 : ℝ),
                sq_nonneg (xy.2.2 : ℝ)]
          · linarith [hsq_of _ h2, sq_nonneg (xy.1.1 : ℝ), sq_nonneg (xy.2.1 : ℝ),
              sq_nonneg (xy.2.2 : ℝ)]
        · linarith [hsq_of _ h1, sq_nonneg (xy.1.2 : ℝ), sq_nonneg (xy.2.1 : ℝ),
            sq_nonneg (xy.2.2 : ℝ)]
      have hexp : W c₀ xy.1 * W c₀ xy.2 ≤
          Real.exp (-(Real.pi / 2 * c₀ * (L : ℝ) ^ 2)) * (W (c₀ / 2) xy.1 * W (c₀ / 2) xy.2) := by
        dsimp only [W]
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hpi : (Real.pi / 2 * c₀) * (L : ℝ) ^ 2 ≤
            (Real.pi / 2 * c₀) *
              ((xy.1.1 : ℝ) ^ 2 + (xy.1.2 : ℝ) ^ 2 + (xy.2.1 : ℝ) ^ 2 + (xy.2.2 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_ge (by positivity)
        linarith
      calc G xy = W c₀ xy.1 * W c₀ xy.2 * f xy.1 xy.2 := rfl
        _ ≤ W c₀ xy.1 * W c₀ xy.2 * B :=
            mul_le_mul_of_nonneg_left (hf_le xy.1 xy.2) (by positivity)
        _ ≤ Real.exp (-(Real.pi / 2 * c₀ * (L : ℝ) ^ 2)) *
              (W (c₀ / 2) xy.1 * W (c₀ / 2) xy.2) * B :=
            mul_le_mul_of_nonneg_right hexp hB
        _ = _ := by ring
  have hout_le : ∑' xy, G_out xy ≤
      B * (1 + 1 / Real.sqrt (c₀ / 2)) ^ 4 * Real.exp (-(Real.pi / 2 * c₀ * (L : ℝ) ^ 2)) := by
    have hprod_half : ∑' xy : (ℤ × ℤ) × (ℤ × ℤ), W (c₀ / 2) xy.1 * W (c₀ / 2) xy.2 =
        (∑' n : ℤ, w (c₀ / 2) n) ^ 4 := by
      have hsb := (hW_sb hc2).mul_of_nonneg (hW_sb hc2)
        (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
      rw [hsb.tsum_prod]
      simp_rw [tsum_mul_left, tsum_mul_right, hW_tsum hc2]
      ring
    have hle_out : ∑' xy : (ℤ × ℤ) × (ℤ × ℤ), G_out xy ≤
        ∑' xy : (ℤ × ℤ) × (ℤ × ℤ), B * Real.exp (-(Real.pi / 2 * c₀ * (L : ℝ) ^ 2)) *
          (W (c₀ / 2) xy.1 * W (c₀ / 2) xy.2) :=
      Summable.tsum_le_tsum hout_pt hG_out_sb hdom_out_sb
    calc ∑' xy, G_out xy
        ≤ ∑' xy : (ℤ × ℤ) × (ℤ × ℤ), B * Real.exp (-(Real.pi / 2 * c₀ * (L : ℝ) ^ 2)) *
            (W (c₀ / 2) xy.1 * W (c₀ / 2) xy.2) := hle_out
      _ = B * Real.exp (-(Real.pi / 2 * c₀ * (L : ℝ) ^ 2)) *
            (∑' n : ℤ, w (c₀ / 2) n) ^ 4 := by rw [tsum_mul_left, hprod_half]
      _ ≤ B * Real.exp (-(Real.pi / 2 * c₀ * (L : ℝ) ^ 2)) *
            (1 + 1 / Real.sqrt (c₀ / 2)) ^ 4 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
              (tsum_exp_neg_pi_mul_sq_le_s9 hc2) 4) (by positivity)
      _ = _ := by ring
  calc ∑' x : ℤ × ℤ, ∑' y : ℤ × ℤ, G (x, y)
      = ∑' xy, G xy := hG_prod
    _ = ∑' xy, (G_in xy + G_out xy) := by rw [hG_split]
    _ = (∑' xy, G_in xy) + ∑' xy, G_out xy := hG_in_sb.tsum_add hG_out_sb
    _ ≤ _ := by rw [hin_eq]; linarith

/-! ### 2. Section 9 Off-Diagonal `q`-Sum (`I_Q^{(≠)}`) -/

/-- Elementary power sum: `∑ m ∈ Icc 1 B, (m : ℝ) ^ α ≤ (B : ℝ) ^ (α + 1)` for `α ≥ 0`. -/
private lemma sum_rpow_Icc_le (B : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    ∑ m ∈ Finset.Icc 1 B, (m : ℝ) ^ α ≤ (B : ℝ) ^ (α + 1) := by
  cases B with
  | zero => simp [Real.zero_rpow (by linarith : α + 1 ≠ 0)]
  | succ k =>
    have hB_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    calc ∑ m ∈ Finset.Icc 1 (k + 1), (m : ℝ) ^ α
        ≤ ∑ _m ∈ Finset.Icc 1 (k + 1), ((k + 1 : ℕ) : ℝ) ^ α :=
          Finset.sum_le_sum fun m hm ↦ Real.rpow_le_rpow (Nat.cast_nonneg _)
            (by exact_mod_cast (Finset.mem_Icc.mp hm).2) hα
      _ = ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ α := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ = ((k + 1 : ℕ) : ℝ) ^ (α + 1) := by
          rw [Real.rpow_add hB_pos, Real.rpow_one, mul_comm]

/-- **Section 9 Off-Diagonal `q`-Sum (`I_Q^{(≠)}`)**: bounds the `q ∈ [X_nat, M_nat]` sum of
`(q / X)^3 * offdiagPairBound` for `a ≠ a'`, `1 ≤ a, a' ≤ C_v * T`, `M_nat ≤ T * X`. -/
theorem section9_offdiag_q_sum_le
    {d X_nat M_nat a a' : ℕ} {X T C_v ε : ℝ}
    (hd : 1 ≤ d) (hX_nat : 1 ≤ X_nat) (hX : 0 < X) (hT : 0 < T) (hCv : 1 ≤ C_v) (hε : 0 < ε)
    (hM_le : (M_nat : ℝ) ≤ T * X)
    (ha : 1 ≤ a) (ha' : 1 ≤ a') (hne : a ≠ a')
    (ha_ub : (a : ℝ) ≤ C_v * T) (ha'_ub : (a' : ℝ) ≤ C_v * T) :
    let C_τ : ℝ := Nat.divisorRpowBoundConst ε
    ∑ q ∈ Finset.Icc X_nat M_nat,
      ((q : ℝ) / X) ^ 3 *
      (if hq₀ : 1 ≤ q / Nat.gcd (d ^ 2) q then
        let qt := Nat.gcd (d ^ 2) q
        let sp := exists_q0_qtilde_split (qtilde := qt) hq₀
        let q_sf := sp.choose
        let q_sq := sp.choose_spec.choose
        let q_d := sp.choose_spec.choose_spec.choose
        16 * (2 : ℝ) ^ q_sf.primeFactors.card * (qt : ℝ) *
          Real.sqrt ((Nat.gcd (a ^ 2) q_sf : ℝ) * (Nat.gcd (a' ^ 2) q_sf : ℝ)) *
          ((Nat.gcd ((a' : ℤ) - (a : ℤ)).natAbs q_sf : ℝ) ^ (1 / 4 : ℝ)) *
          (q_sf : ℝ) ^ (-(5 / 4 : ℝ)) *
          (Real.sqrt ((Nat.gcd (a ^ 2) (q_sq * q_d) : ℝ) *
            (Nat.gcd (a' ^ 2) (q_sq * q_d) : ℝ)) / ((q_sq * q_d : ℕ) : ℝ))
       else 0) ≤
      512 * C_τ * (d : ℝ) ^ 7 * (T * X) ^ ε * (C_v * T) ^ (9 / 4 : ℝ) *
        T ^ (11 / 4 : ℝ) * X ^ (-(1 / 4 : ℝ)) := by
  classical
  intro C_τ
  have hCτ_nn : 0 ≤ C_τ := by
    have h1 := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε 1
    simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, Real.one_rpow, mul_one] at h1
    dsimp only [C_τ]; linarith
  have hTX_pos : 0 < T * X := mul_pos hT hX
  let S_sq := (Finset.Icc 1 M_nat).filter (fun n ↦ ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ 2 ∣ n)
  let cod := (d ^ 2).divisors ×ˢ ((d ^ 2).divisors ×ˢ (S_sq ×ˢ Finset.Icc 1 M_nat))
  let q_split : ℕ → ℕ × ℕ × ℕ × ℕ := fun q ↦
    let qt := Nat.gcd (d ^ 2) q
    if hq₀ : 1 ≤ q / qt then
      let sp := exists_q0_qtilde_split (qtilde := qt) hq₀
      (qt, sp.choose_spec.choose_spec.choose, sp.choose_spec.choose, sp.choose)
    else (1, 1, 1, 1)
  have hdiff_le : (((a' : ℤ) - (a : ℤ)).natAbs : ℝ) ≤ C_v * T := by
    have h1 : (((a' : ℤ) - (a : ℤ)).natAbs : ℝ) = |(a' : ℝ) - (a : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
    rw [h1, abs_le]; constructor <;> linarith
  have hpt : ∀ q ∈ Finset.Icc X_nat M_nat,
      q_split q ∈ cod ∧
      q = (q_split q).1 * (q_split q).2.1 * (q_split q).2.2.1 * (q_split q).2.2.2 ∧
      ((q : ℝ) / X) ^ 3 *
      (if hq₀ : 1 ≤ q / Nat.gcd (d ^ 2) q then
        let qt := Nat.gcd (d ^ 2) q
        let sp := exists_q0_qtilde_split (qtilde := qt) hq₀
        let q_sf := sp.choose
        let q_sq := sp.choose_spec.choose
        let q_d := sp.choose_spec.choose_spec.choose
        16 * (2 : ℝ) ^ q_sf.primeFactors.card * (qt : ℝ) *
          Real.sqrt ((Nat.gcd (a ^ 2) q_sf : ℝ) * (Nat.gcd (a' ^ 2) q_sf : ℝ)) *
          ((Nat.gcd ((a' : ℤ) - (a : ℤ)).natAbs q_sf : ℝ) ^ (1 / 4 : ℝ)) *
          (q_sf : ℝ) ^ (-(5 / 4 : ℝ)) *
          (Real.sqrt ((Nat.gcd (a ^ 2) (q_sq * q_d) : ℝ) *
            (Nat.gcd (a' ^ 2) (q_sq * q_d) : ℝ)) / ((q_sq * q_d : ℕ) : ℝ))
       else 0) ≤
      16 * C_τ * (T * X) ^ ε * (C_v * T) ^ (9 / 4 : ℝ) / X ^ 3 *
        (((q_split q).1 : ℝ) ^ 4 * ((q_split q).2.1 : ℝ) ^ 2 * ((q_split q).2.2.1 : ℝ) ^ 2 *
          ((q_split q).2.2.2 : ℝ) ^ (7 / 4 : ℝ)) := by
    intro q hq
    have hq1 : 1 ≤ q := le_trans hX_nat (Finset.mem_Icc.mp hq).1
    have hqM : q ≤ M_nat := (Finset.mem_Icc.mp hq).2
    set qt := Nat.gcd (d ^ 2) q
    have hqt_pos : 1 ≤ qt := Nat.pos_of_ne_zero (by
      intro h0; have := (Nat.gcd_eq_zero_iff.mp h0).2; omega)
    have hq₀_pos : 1 ≤ q / qt :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hqt_pos
    set sp := exists_q0_qtilde_split (qtilde := qt) hq₀_pos
    set q_sf := sp.choose
    set q_sq := sp.choose_spec.choose
    set q_d := sp.choose_spec.choose_spec.choose
    obtain ⟨hsf_pos, hsq_pos, hd_pos, hq₀_eq, _, _, hcop_sf_rest, hsq_pf, hqd_dvd, _⟩ :=
      sp.choose_spec.choose_spec.choose_spec
    have hq_eq : q = qt * q_d * q_sq * q_sf := by
      have h1 : q / qt * qt = q := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
      rw [hq₀_eq] at h1
      exact h1.symm.trans (by ring)
    have hqsplit_eq : q_split q = (qt, q_d, q_sq, q_sf) := by
      dsimp only [q_split]
      split_ifs with h
      · rfl
      · exact absurd hq₀_pos h
    have hqt_mem : qt ∈ (d ^ 2).divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, by positivity⟩
    have hqd_mem : q_d ∈ (d ^ 2).divisors :=
      Nat.mem_divisors.mpr ⟨dvd_trans hqd_dvd (Nat.gcd_dvd_left _ _), by positivity⟩
    have hqsq_le : q_sq ≤ M_nat := by
      have : q_sq ≤ qt * q_d * q_sq * q_sf := by
        calc q_sq = 1 * 1 * q_sq * 1 := by ring
          _ ≤ qt * q_d * q_sq * q_sf := by gcongr
      omega
    have hqsf_le : q_sf ≤ M_nat := by
      have : q_sf ≤ qt * q_d * q_sq * q_sf := by
        calc q_sf = 1 * 1 * 1 * q_sf := by ring
          _ ≤ qt * q_d * q_sq * q_sf := by gcongr
      omega
    have hmem : (qt, q_d, q_sq, q_sf) ∈ cod :=
      Finset.mem_product.mpr ⟨hqt_mem, Finset.mem_product.mpr ⟨hqd_mem,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsq_pos, hqsq_le⟩,
          hsq_pf⟩, Finset.mem_Icc.mpr ⟨hsf_pos, hqsf_le⟩⟩⟩⟩
    rw [hqsplit_eq]
    refine ⟨hmem, hq_eq, ?_⟩
    simp only [hq₀_pos, ↓reduceDIte]
    have h2p : (2 : ℝ) ^ q_sf.primeFactors.card ≤ C_τ * (T * X) ^ ε := by
      have h1 : (2 : ℝ) ^ q_sf.primeFactors.card ≤ (q_sf.divisors.card : ℝ) := by
        exact_mod_cast Nat.two_pow_card_primeFactors_le_card_divisors (by omega : q_sf ≠ 0)
      have h2 := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε q_sf
      have h3 : (q_sf : ℝ) ≤ T * X := le_trans (by exact_mod_cast hqsf_le) hM_le
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) h3 hε.le) hCτ_nn))
    have hcop_sf_sqd : Nat.Coprime q_sf (q_sq * q_d) :=
      (Nat.coprime_mul_iff_right.mp hcop_sf_rest).1
    have hgcd_a : Real.sqrt ((Nat.gcd (a ^ 2) q_sf : ℝ) * (Nat.gcd (a' ^ 2) q_sf : ℝ)) *
        Real.sqrt ((Nat.gcd (a ^ 2) (q_sq * q_d) : ℝ) * (Nat.gcd (a' ^ 2) (q_sq * q_d) : ℝ)) ≤
        (C_v * T) ^ 2 := by
      rw [← Real.sqrt_mul (by positivity)]
      have h1 : (Nat.gcd (a ^ 2) q_sf : ℝ) * (Nat.gcd (a ^ 2) (q_sq * q_d) : ℝ) ≤ (a : ℝ) ^ 2 := by
        have hnat : Nat.gcd (a ^ 2) q_sf * Nat.gcd (a ^ 2) (q_sq * q_d) ≤ a ^ 2 :=
          Nat.le_of_dvd (by positivity)
            ((hcop_sf_sqd.coprime_dvd_left (Nat.gcd_dvd_right _ _) |>.coprime_dvd_right
              (Nat.gcd_dvd_right _ _)).mul_dvd_of_dvd_of_dvd
              (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        exact_mod_cast hnat
      have h2 : (Nat.gcd (a' ^ 2) q_sf : ℝ) * (Nat.gcd (a' ^ 2) (q_sq * q_d) : ℝ) ≤
          (a' : ℝ) ^ 2 := by
        have hnat : Nat.gcd (a' ^ 2) q_sf * Nat.gcd (a' ^ 2) (q_sq * q_d) ≤ a' ^ 2 :=
          Nat.le_of_dvd (by positivity)
            ((hcop_sf_sqd.coprime_dvd_left (Nat.gcd_dvd_right _ _) |>.coprime_dvd_right
              (Nat.gcd_dvd_right _ _)).mul_dvd_of_dvd_of_dvd
              (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        exact_mod_cast hnat
      have h3 : (Nat.gcd (a ^ 2) q_sf : ℝ) * (Nat.gcd (a' ^ 2) q_sf : ℝ) *
          ((Nat.gcd (a ^ 2) (q_sq * q_d) : ℝ) * (Nat.gcd (a' ^ 2) (q_sq * q_d) : ℝ)) ≤
          ((C_v * T) ^ 2) ^ 2 := by
        have ha2 : (a : ℝ) ^ 2 ≤ (C_v * T) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) ha_ub 2
        have ha'2 : (a' : ℝ) ^ 2 ≤ (C_v * T) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) ha'_ub 2
        have hmul := mul_le_mul (h1.trans ha2) (h2.trans ha'2) (by positivity) (by positivity)
        linarith
      exact (Real.sqrt_le_sqrt h3).trans_eq (Real.sqrt_sq (by positivity))
    have hdiff_gcd : (Nat.gcd ((a' : ℤ) - (a : ℤ)).natAbs q_sf : ℝ) ^ (1 / 4 : ℝ) ≤
        (C_v * T) ^ (1 / 4 : ℝ) := by
      have hne0 : ((a' : ℤ) - (a : ℤ)).natAbs ≠ 0 := by omega
      have hle_nat : Nat.gcd ((a' : ℤ) - (a : ℤ)).natAbs q_sf ≤ ((a' : ℤ) - (a : ℤ)).natAbs :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) (Nat.gcd_dvd_left _ _)
      have hle : (Nat.gcd ((a' : ℤ) - (a : ℤ)).natAbs q_sf : ℝ) ≤ C_v * T :=
        le_trans (by exact_mod_cast hle_nat) hdiff_le
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by norm_num)
    have hq_cast : (q : ℝ) = (qt : ℝ) * (q_d : ℝ) * (q_sq : ℝ) * (q_sf : ℝ) := by
      exact_mod_cast hq_eq
    have hsf_rpow : (q_sf : ℝ) ^ 3 * (q_sf : ℝ) ^ (-(5 / 4 : ℝ)) = (q_sf : ℝ) ^ (7 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (q_sf : ℝ) 3, ← Real.rpow_add (by exact_mod_cast hsf_pos)]
      norm_num
    have hCv_rpow : (C_v * T) ^ 2 * (C_v * T) ^ (1 / 4 : ℝ) = (C_v * T) ^ (9 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (C_v * T) 2, ← Real.rpow_add (by positivity)]; norm_num
    have hqsq_ne : (q_sq : ℝ) ≠ 0 := by positivity
    have hqd_ne : (q_d : ℝ) ≠ 0 := by positivity
    have hLHS_rew : ((q : ℝ) / X) ^ 3 *
        (16 * (2 : ℝ) ^ q_sf.primeFactors.card * (qt : ℝ) *
          Real.sqrt ((Nat.gcd (a ^ 2) q_sf : ℝ) * (Nat.gcd (a' ^ 2) q_sf : ℝ)) *
          ((Nat.gcd ((a' : ℤ) - (a : ℤ)).natAbs q_sf : ℝ) ^ (1 / 4 : ℝ)) *
          (q_sf : ℝ) ^ (-(5 / 4 : ℝ)) *
          (Real.sqrt ((Nat.gcd (a ^ 2) (q_sq * q_d) : ℝ) *
            (Nat.gcd (a' ^ 2) (q_sq * q_d) : ℝ)) / ((q_sq * q_d : ℕ) : ℝ))) =
        16 * (2 : ℝ) ^ q_sf.primeFactors.card *
          (Real.sqrt ((Nat.gcd (a ^ 2) q_sf : ℝ) * (Nat.gcd (a' ^ 2) q_sf : ℝ)) *
            Real.sqrt ((Nat.gcd (a ^ 2) (q_sq * q_d) : ℝ) * (Nat.gcd (a' ^ 2) (q_sq * q_d) : ℝ))) *
          ((Nat.gcd ((a' : ℤ) - (a : ℤ)).natAbs q_sf : ℝ) ^ (1 / 4 : ℝ)) / X ^ 3 *
          ((qt : ℝ) ^ 4 * (q_d : ℝ) ^ 2 * (q_sq : ℝ) ^ 2 * (q_sf : ℝ) ^ (7 / 4 : ℝ)) := by
      rw [hq_cast, Nat.cast_mul, ← hsf_rpow]
      field_simp
    rw [hLHS_rew]
    have hfac : 16 * (2 : ℝ) ^ q_sf.primeFactors.card *
        (Real.sqrt ((Nat.gcd (a ^ 2) q_sf : ℝ) * (Nat.gcd (a' ^ 2) q_sf : ℝ)) *
          Real.sqrt ((Nat.gcd (a ^ 2) (q_sq * q_d) : ℝ) * (Nat.gcd (a' ^ 2) (q_sq * q_d) : ℝ))) *
        ((Nat.gcd ((a' : ℤ) - (a : ℤ)).natAbs q_sf : ℝ) ^ (1 / 4 : ℝ)) ≤
        16 * (C_τ * (T * X) ^ ε) * (C_v * T) ^ 2 * (C_v * T) ^ (1 / 4 : ℝ) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h2p (by norm_num)) hgcd_a
        (by positivity) (by positivity)) hdiff_gcd (by positivity) (by positivity)
    have hfac2 : 16 * (C_τ * (T * X) ^ ε) * (C_v * T) ^ 2 * (C_v * T) ^ (1 / 4 : ℝ) =
        16 * C_τ * (T * X) ^ ε * (C_v * T) ^ (9 / 4 : ℝ) := by rw [← hCv_rpow]; ring
    rw [hfac2] at hfac
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hfac (by positivity)) (by positivity)
  -- Inject q ∈ Icc X_nat M_nat into cod with product ≤ M_nat
  have hinj : Set.InjOn q_split (Finset.Icc X_nat M_nat : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have h1 := (hpt q₁ hq₁).2.1
    have h2 := (hpt q₂ hq₂).2.1
    rw [h1, h2, heq]
  set sub_cod := (Finset.Icc X_nat M_nat).image q_split
  have hsub_le : ∀ t ∈ sub_cod, t.1 * t.2.1 * t.2.2.1 * t.2.2.2 ≤ M_nat := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    rw [← (hpt q hq).2.1]; exact (Finset.mem_Icc.mp hq).2
  have hsum_step : ∑ q ∈ Finset.Icc X_nat M_nat,
      (((q_split q).1 : ℝ) ^ 4 * ((q_split q).2.1 : ℝ) ^ 2 * ((q_split q).2.2.1 : ℝ) ^ 2 *
        ((q_split q).2.2.2 : ℝ) ^ (7 / 4 : ℝ)) ≤
      32 * (d : ℝ) ^ 7 * (T * X) ^ (11 / 4 : ℝ) := by
    rw [← Finset.sum_image (f := fun t : ℕ × ℕ × ℕ × ℕ ↦
      (t.1 : ℝ) ^ 4 * (t.2.1 : ℝ) ^ 2 * (t.2.2.1 : ℝ) ^ 2 * (t.2.2.2 : ℝ) ^ (7 / 4 : ℝ)) hinj]
    have hsub_in : sub_cod ⊆ ((d ^ 2).divisors ×ˢ ((d ^ 2).divisors ×ˢ S_sq)).biUnion
        (fun u ↦ (Finset.Icc 1 (M_nat / (u.1 * u.2.1 * u.2.2))).image
          (fun m ↦ (u.1, u.2.1, u.2.2, m))) := by
      intro t ht
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
      have hm := (hpt q hq).1
      have hprod := hsub_le _ (Finset.mem_image_of_mem q_split hq)
      have h1 := Finset.mem_product.mp hm
      have h2 := Finset.mem_product.mp h1.2
      have h3 := Finset.mem_product.mp h2.2
      have hu_pos : 0 < (q_split q).1 * (q_split q).2.1 * (q_split q).2.2.1 := by
        have hp1 : 0 < (q_split q).1 := Nat.pos_of_mem_divisors h1.1
        have hp2 : 0 < (q_split q).2.1 := Nat.pos_of_mem_divisors h2.1
        have hp3 : 0 < (q_split q).2.2.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h3.1).1).1
        positivity
      refine Finset.mem_biUnion.mpr ⟨((q_split q).1, (q_split q).2.1, (q_split q).2.2.1),
        Finset.mem_product.mpr ⟨h1.1, Finset.mem_product.mpr ⟨h2.1, h3.1⟩⟩,
        Finset.mem_image.mpr ⟨(q_split q).2.2.2, Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp h3.2).1, (Nat.le_div_iff_mul_le hu_pos).mpr (by linarith)⟩, rfl⟩⟩
    have hsum1 : ∑ t ∈ sub_cod,
        ((t.1 : ℝ) ^ 4 * (t.2.1 : ℝ) ^ 2 * (t.2.2.1 : ℝ) ^ 2 * (t.2.2.2 : ℝ) ^ (7 / 4 : ℝ)) ≤
        ∑ u ∈ (d ^ 2).divisors ×ˢ ((d ^ 2).divisors ×ˢ S_sq),
          ∑ m ∈ Finset.Icc 1 (M_nat / (u.1 * u.2.1 * u.2.2)),
            ((u.1 : ℝ) ^ 4 * (u.2.1 : ℝ) ^ 2 * (u.2.2 : ℝ) ^ 2 * (m : ℝ) ^ (7 / 4 : ℝ)) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_in (fun _ _ _ ↦ by positivity)).trans ?_
      refine (finset_sum_biUnion_le _ _ (fun t : ℕ × ℕ × ℕ × ℕ ↦
        (t.1 : ℝ) ^ 4 * (t.2.1 : ℝ) ^ 2 * (t.2.2.1 : ℝ) ^ 2 *
          (t.2.2.2 : ℝ) ^ (7 / 4 : ℝ)) (fun _ ↦ by positivity)).trans ?_
      refine Finset.sum_le_sum fun u _ ↦ Finset.sum_image_le_of_nonneg (fun _ _ ↦ by positivity)
    refine hsum1.trans ?_
    have hper_u : ∀ u ∈ (d ^ 2).divisors ×ˢ ((d ^ 2).divisors ×ˢ S_sq),
        ∑ m ∈ Finset.Icc 1 (M_nat / (u.1 * u.2.1 * u.2.2)),
          ((u.1 : ℝ) ^ 4 * (u.2.1 : ℝ) ^ 2 * (u.2.2 : ℝ) ^ 2 * (m : ℝ) ^ (7 / 4 : ℝ)) ≤
        (T * X) ^ (11 / 4 : ℝ) * (d : ℝ) ^ 3 * (u.2.2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
      intro u hu
      have h1 := Finset.mem_product.mp hu
      have h2 := Finset.mem_product.mp h1.2
      have hu1_pos : (0 : ℝ) < (u.1 : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors h1.1
      have hu2_pos : (0 : ℝ) < (u.2.1 : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors h2.1
      have hu3_pos : (0 : ℝ) < (u.2.2 : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp h2.2).1).1
      have hu1_le : (u.1 : ℝ) ≤ (d : ℝ) ^ 2 := by
        exact_mod_cast Nat.le_of_dvd (by positivity) (Nat.dvd_of_mem_divisors h1.1)
      have hu2_ge1 : (1 : ℝ) ≤ (u.2.1 : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors h2.1
      rw [← Finset.mul_sum]
      have hmsum : ∑ m ∈ Finset.Icc 1 (M_nat / (u.1 * u.2.1 * u.2.2)), (m : ℝ) ^ (7 / 4 : ℝ) ≤
          ((T * X) / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ))) ^ (11 / 4 : ℝ) := by
        have hB := sum_rpow_Icc_le (M_nat / (u.1 * u.2.1 * u.2.2)) (by norm_num : (0 : ℝ) ≤ 7 / 4)
        norm_num at hB
        have hBle : ((M_nat / (u.1 * u.2.1 * u.2.2) : ℕ) : ℝ) ≤
            (T * X) / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have hnat : (M_nat / (u.1 * u.2.1 * u.2.2)) * (u.1 * u.2.1 * u.2.2) ≤ M_nat :=
            Nat.div_mul_le_self _ _
          have hR : ((M_nat / (u.1 * u.2.1 * u.2.2) : ℕ) : ℝ) *
              ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) ≤ (M_nat : ℝ) := by exact_mod_cast hnat
          exact hR.trans hM_le
        exact hB.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hBle (by norm_num))
      have hdiv_rpow : ((T * X) / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ))) ^ (11 / 4 : ℝ) =
          (T * X) ^ (11 / 4 : ℝ) * (u.1 : ℝ) ^ (-(11 / 4 : ℝ)) *
            (u.2.1 : ℝ) ^ (-(11 / 4 : ℝ)) * (u.2.2 : ℝ) ^ (-(11 / 4 : ℝ)) := by
        rw [Real.div_rpow hTX_pos.le (by positivity),
          Real.mul_rpow (by positivity) hu3_pos.le,
          Real.mul_rpow hu1_pos.le hu2_pos.le,
          Real.rpow_neg hu1_pos.le, Real.rpow_neg hu2_pos.le, Real.rpow_neg hu3_pos.le]
        ring
      have hr1 : (u.1 : ℝ) ^ 4 * (u.1 : ℝ) ^ (-(11 / 4 : ℝ)) ≤ (d : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast (u.1 : ℝ) 4, ← Real.rpow_add hu1_pos]
        norm_num
        calc (u.1 : ℝ) ^ (5 / 4 : ℝ) ≤ ((d : ℝ) ^ 2) ^ (5 / 4 : ℝ) :=
              Real.rpow_le_rpow hu1_pos.le hu1_le (by norm_num)
          _ = (d : ℝ) ^ (5 / 2 : ℝ) := by
              rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
          _ ≤ (d : ℝ) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by norm_num)
          _ = (d : ℝ) ^ 3 := Real.rpow_natCast _ 3
      have hr2 : (u.2.1 : ℝ) ^ 2 * (u.2.1 : ℝ) ^ (-(11 / 4 : ℝ)) ≤ 1 := by
        rw [← Real.rpow_natCast (u.2.1 : ℝ) 2, ← Real.rpow_add hu2_pos]
        norm_num
        exact Real.rpow_le_one_of_one_le_of_nonpos hu2_ge1 (by norm_num)
      have hr3 : (u.2.2 : ℝ) ^ 2 * (u.2.2 : ℝ) ^ (-(11 / 4 : ℝ)) =
          (u.2.2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast (u.2.2 : ℝ) 2, ← Real.rpow_add hu3_pos]; norm_num
      calc (u.1 : ℝ) ^ 4 * (u.2.1 : ℝ) ^ 2 * (u.2.2 : ℝ) ^ 2 *
            ∑ m ∈ Finset.Icc 1 (M_nat / (u.1 * u.2.1 * u.2.2)), (m : ℝ) ^ (7 / 4 : ℝ)
          ≤ (u.1 : ℝ) ^ 4 * (u.2.1 : ℝ) ^ 2 * (u.2.2 : ℝ) ^ 2 *
              ((T * X) ^ (11 / 4 : ℝ) * (u.1 : ℝ) ^ (-(11 / 4 : ℝ)) *
                (u.2.1 : ℝ) ^ (-(11 / 4 : ℝ)) * (u.2.2 : ℝ) ^ (-(11 / 4 : ℝ))) := by
            rw [← hdiv_rpow]; exact mul_le_mul_of_nonneg_left hmsum (by positivity)
        _ = (T * X) ^ (11 / 4 : ℝ) * ((u.1 : ℝ) ^ 4 * (u.1 : ℝ) ^ (-(11 / 4 : ℝ))) *
              ((u.2.1 : ℝ) ^ 2 * (u.2.1 : ℝ) ^ (-(11 / 4 : ℝ))) *
              ((u.2.2 : ℝ) ^ 2 * (u.2.2 : ℝ) ^ (-(11 / 4 : ℝ))) := by ring
        _ ≤ (T * X) ^ (11 / 4 : ℝ) * (d : ℝ) ^ 3 * 1 * (u.2.2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
            rw [hr3]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hr1 (by positivity)) hr2
                (by positivity) (by positivity)) (by positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum hper_u).trans ?_
    simp_rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    have hsq_sum : ∑ q_sq ∈ S_sq, (q_sq : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 32 :=
      squarefull_sum_inv_rpow_le M_nat
    have hd_card : ((d ^ 2).divisors.card : ℝ) ≤ (d : ℝ) ^ 2 := by
      have h1 : (d ^ 2).divisors.card ≤ d ^ 2 := by
        have hsub : (d ^ 2).divisors ⊆ Finset.Icc 1 (d ^ 2) := fun x hx ↦
          Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hx,
            Nat.le_of_dvd (by positivity) (Nat.dvd_of_mem_divisors hx)⟩
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
      exact_mod_cast h1
    simp only [Finset.sum_const, nsmul_eq_mul]
    calc (T * X) ^ (11 / 4 : ℝ) * (d : ℝ) ^ 3 *
          (((d ^ 2).divisors.card : ℝ) * (((d ^ 2).divisors.card : ℝ) *
            ∑ q_sq ∈ S_sq, (q_sq : ℝ) ^ (-(3 / 4 : ℝ))))
        ≤ (T * X) ^ (11 / 4 : ℝ) * (d : ℝ) ^ 3 * ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 * 32)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine mul_le_mul hd_card ?_ (by positivity) (by positivity)
          exact mul_le_mul hd_card hsq_sum
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = 32 * (d : ℝ) ^ 7 * (T * X) ^ (11 / 4 : ℝ) := by ring
  calc ∑ q ∈ Finset.Icc X_nat M_nat, _
      ≤ ∑ q ∈ Finset.Icc X_nat M_nat,
          (16 * C_τ * (T * X) ^ ε * (C_v * T) ^ (9 / 4 : ℝ) / X ^ 3 *
            (((q_split q).1 : ℝ) ^ 4 * ((q_split q).2.1 : ℝ) ^ 2 * ((q_split q).2.2.1 : ℝ) ^ 2 *
              ((q_split q).2.2.2 : ℝ) ^ (7 / 4 : ℝ))) :=
        Finset.sum_le_sum fun q hq ↦ (hpt q hq).2.2
    _ = 16 * C_τ * (T * X) ^ ε * (C_v * T) ^ (9 / 4 : ℝ) / X ^ 3 *
          ∑ q ∈ Finset.Icc X_nat M_nat,
            (((q_split q).1 : ℝ) ^ 4 * ((q_split q).2.1 : ℝ) ^ 2 * ((q_split q).2.2.1 : ℝ) ^ 2 *
              ((q_split q).2.2.2 : ℝ) ^ (7 / 4 : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ 16 * C_τ * (T * X) ^ ε * (C_v * T) ^ (9 / 4 : ℝ) / X ^ 3 *
          (32 * (d : ℝ) ^ 7 * (T * X) ^ (11 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_step (by positivity)
    _ = 512 * C_τ * (d : ℝ) ^ 7 * (T * X) ^ ε * (C_v * T) ^ (9 / 4 : ℝ) *
          T ^ (11 / 4 : ℝ) * (X ^ (11 / 4 : ℝ) / X ^ 3) := by
        rw [Real.mul_rpow hT.le hX.le (z := (11 / 4 : ℝ))]; ring
    _ = 512 * C_τ * (d : ℝ) ^ 7 * (T * X) ^ ε * (C_v * T) ^ (9 / 4 : ℝ) *
          T ^ (11 / 4 : ℝ) * X ^ (-(1 / 4 : ℝ)) := by
        have hXpow : X ^ (11 / 4 : ℝ) / X ^ 3 = X ^ (-(1 / 4 : ℝ)) := by
          rw [← Real.rpow_natCast X 3, ← Real.rpow_sub hX]; norm_num
        rw [hXpow]

/-! ### 3. Section 9 Diagonal `Δ ≠ 0` `q`-Sum (`I_Q^{(=, ≠)}`) -/

/-- **Section 9 Diagonal `Δ ≠ 0` `q`-Sum (`I_Q^{(=, ≠)}`)**: bounds the `q ∈ [X_nat, M_nat]` sum
of `(q / X)^(7/2) * diagNeqFactor` via the 5-factor split `q = qt * q_d * q_sq * g * q_1`
(`g = gcd(q_sf, a)`). -/
theorem section9_diag_neq_q_sum_le
    {d X_nat M_nat a : ℕ} {X T C_v : ℝ}
    (hd : 1 ≤ d) (hX_nat : 1 ≤ X_nat) (hX : 0 < X) (hT : 0 < T) (hCv : 1 ≤ C_v)
    (hM_le : (M_nat : ℝ) ≤ T * X) (ha : 1 ≤ a) (ha_ub : (a : ℝ) ≤ C_v * T) :
    ∑ q ∈ Finset.Icc X_nat M_nat,
      ((q : ℝ) / X) ^ (7 / 2 : ℝ) *
      (if hq₀ : 1 ≤ q / Nat.gcd (d ^ 2) q then
        let qt := Nat.gcd (d ^ 2) q
        let sp := exists_q0_qtilde_split (qtilde := qt) hq₀
        let q_sf := sp.choose
        let q_sq := sp.choose_spec.choose
        let q_d := sp.choose_spec.choose_spec.choose
        let g := Nat.gcd q_sf a
        let q₁ := q_sf / g
        16 * (qt : ℝ) * (Nat.gcd (a ^ 2) (g * q_sq * q_d) : ℝ) *
          (q₁ : ℝ) ^ (-(5 / 4 : ℝ)) / ((g * q_sq * q_d : ℕ) : ℝ)
       else 0) ≤
      512 * (d : ℝ) ^ 7 * (a.divisors.card : ℝ) * (C_v * T) ^ 2 *
        T ^ (13 / 4 : ℝ) * X ^ (-(1 / 4 : ℝ)) := by
  classical
  have hTX_pos : 0 < T * X := mul_pos hT hX
  let S_sq := (Finset.Icc 1 M_nat).filter (fun n ↦ ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ 2 ∣ n)
  let q_split : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ := fun q ↦
    let qt := Nat.gcd (d ^ 2) q
    if hq₀ : 1 ≤ q / qt then
      let sp := exists_q0_qtilde_split (qtilde := qt) hq₀
      let q_sf := sp.choose
      let g := Nat.gcd q_sf a
      (qt, sp.choose_spec.choose_spec.choose, g, sp.choose_spec.choose, q_sf / g)
    else (1, 1, 1, 1, 1)
  have hpt : ∀ q ∈ Finset.Icc X_nat M_nat,
      (q_split q).1 ∈ (d ^ 2).divisors ∧ (q_split q).2.1 ∈ (d ^ 2).divisors ∧
      (q_split q).2.2.1 ∈ a.divisors ∧ (q_split q).2.2.2.1 ∈ S_sq ∧
      1 ≤ (q_split q).2.2.2.2 ∧
      q = (q_split q).1 * (q_split q).2.1 * (q_split q).2.2.1 * (q_split q).2.2.2.1 *
        (q_split q).2.2.2.2 ∧
      ((q : ℝ) / X) ^ (7 / 2 : ℝ) *
      (if hq₀ : 1 ≤ q / Nat.gcd (d ^ 2) q then
        let qt := Nat.gcd (d ^ 2) q
        let sp := exists_q0_qtilde_split (qtilde := qt) hq₀
        let q_sf := sp.choose
        let q_sq := sp.choose_spec.choose
        let q_d := sp.choose_spec.choose_spec.choose
        let g := Nat.gcd q_sf a
        let q₁ := q_sf / g
        16 * (qt : ℝ) * (Nat.gcd (a ^ 2) (g * q_sq * q_d) : ℝ) *
          (q₁ : ℝ) ^ (-(5 / 4 : ℝ)) / ((g * q_sq * q_d : ℕ) : ℝ)
       else 0) ≤
      16 * (C_v * T) ^ 2 / X ^ (7 / 2 : ℝ) *
        (((q_split q).1 : ℝ) ^ (9 / 2 : ℝ) * ((q_split q).2.1 : ℝ) ^ (5 / 2 : ℝ) *
          ((q_split q).2.2.1 : ℝ) ^ (5 / 2 : ℝ) * ((q_split q).2.2.2.1 : ℝ) ^ (5 / 2 : ℝ) *
          ((q_split q).2.2.2.2 : ℝ) ^ (9 / 4 : ℝ)) := by
    intro q hq
    have hq1 : 1 ≤ q := le_trans hX_nat (Finset.mem_Icc.mp hq).1
    have hqM : q ≤ M_nat := (Finset.mem_Icc.mp hq).2
    set qt := Nat.gcd (d ^ 2) q
    have hqt_pos : 1 ≤ qt := Nat.pos_of_ne_zero (by
      intro h0; have := (Nat.gcd_eq_zero_iff.mp h0).2; omega)
    have hq₀_pos : 1 ≤ q / qt :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hqt_pos
    set sp := exists_q0_qtilde_split (qtilde := qt) hq₀_pos
    set q_sf := sp.choose
    set q_sq := sp.choose_spec.choose
    set q_d := sp.choose_spec.choose_spec.choose
    obtain ⟨hsf_pos, hsq_pos, hd_pos, hq₀_eq, _, _, _, hsq_pf, hqd_dvd, _⟩ :=
      sp.choose_spec.choose_spec.choose_spec
    set g := Nat.gcd q_sf a
    set q₁ := q_sf / g
    have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (by
      intro h0; have := (Nat.gcd_eq_zero_iff.mp h0).2; omega)
    have hq₁_pos : 1 ≤ q₁ :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) hg_pos
    have hqsf_eq : q_sf = g * q₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have hq_eq : q = qt * q_d * g * q_sq * q₁ := by
      have h1 : q / qt * qt = q := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
      calc q = q / qt * qt := h1.symm
        _ = q_sf * (q_sq * q_d) * qt := by rw [hq₀_eq]
        _ = (g * q₁) * (q_sq * q_d) * qt := by rw [hqsf_eq]
        _ = qt * q_d * g * q_sq * q₁ := by ring
    have hqsplit_eq : q_split q = (qt, q_d, g, q_sq, q₁) := by
      dsimp only [q_split]
      split_ifs with h
      · rfl
      · exact absurd hq₀_pos h
    have hqsq_le : q_sq ≤ M_nat := by
      have : q_sq ≤ qt * q_d * g * q_sq * q₁ := by
        calc q_sq = 1 * 1 * 1 * q_sq * 1 := by ring
          _ ≤ qt * q_d * g * q_sq * q₁ := by gcongr
      omega
    rw [hqsplit_eq]
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, by positivity⟩,
      Nat.mem_divisors.mpr ⟨dvd_trans hqd_dvd (Nat.gcd_dvd_left _ _), by positivity⟩,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsq_pos, hqsq_le⟩, hsq_pf⟩,
      hq₁_pos, hq_eq, ?_⟩
    simp only [hq₀_pos, ↓reduceDIte]
    have hgcd_le : (Nat.gcd (a ^ 2) (g * q_sq * q_d) : ℝ) ≤ (C_v * T) ^ 2 := by
      have h1 : (Nat.gcd (a ^ 2) (g * q_sq * q_d) : ℝ) ≤ (a : ℝ) ^ 2 := by
        exact_mod_cast Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_left _ _)
      exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ha_ub 2)
    have hq_cast : (q : ℝ) = (qt : ℝ) * (q_d : ℝ) * (g : ℝ) * (q_sq : ℝ) * (q₁ : ℝ) := by
      exact_mod_cast hq_eq
    have hq_rpow : ((q : ℝ) / X) ^ (7 / 2 : ℝ) =
        (qt : ℝ) ^ (7 / 2 : ℝ) * (q_d : ℝ) ^ (7 / 2 : ℝ) * (g : ℝ) ^ (7 / 2 : ℝ) *
          (q_sq : ℝ) ^ (7 / 2 : ℝ) * (q₁ : ℝ) ^ (7 / 2 : ℝ) / X ^ (7 / 2 : ℝ) := by
      rw [Real.div_rpow (Nat.cast_nonneg _) hX.le, hq_cast,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
    have hqt_rpow : (qt : ℝ) ^ (7 / 2 : ℝ) * (qt : ℝ) = (qt : ℝ) ^ (9 / 2 : ℝ) := by
      conv_rhs => rw [show (9 / 2 : ℝ) = 7 / 2 + 1 by norm_num]
      rw [Real.rpow_add (by exact_mod_cast hqt_pos), Real.rpow_one]
    have hdiv1 : ∀ x : ℝ, 0 < x → x ^ (7 / 2 : ℝ) / x = x ^ (5 / 2 : ℝ) := fun x hx ↦ by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hx]; norm_num
    have hq1_rpow : (q₁ : ℝ) ^ (7 / 2 : ℝ) * (q₁ : ℝ) ^ (-(5 / 4 : ℝ)) =
        (q₁ : ℝ) ^ (9 / 4 : ℝ) := by
      rw [← Real.rpow_add (by exact_mod_cast hq₁_pos)]; norm_num
    have hrew : ((q : ℝ) / X) ^ (7 / 2 : ℝ) *
        (16 * (qt : ℝ) * (Nat.gcd (a ^ 2) (g * q_sq * q_d) : ℝ) *
          (q₁ : ℝ) ^ (-(5 / 4 : ℝ)) / ((g * q_sq * q_d : ℕ) : ℝ)) =
        16 * (Nat.gcd (a ^ 2) (g * q_sq * q_d) : ℝ) / X ^ (7 / 2 : ℝ) *
          ((qt : ℝ) ^ (9 / 2 : ℝ) * (q_d : ℝ) ^ (5 / 2 : ℝ) * (g : ℝ) ^ (5 / 2 : ℝ) *
            (q_sq : ℝ) ^ (5 / 2 : ℝ) * (q₁ : ℝ) ^ (9 / 4 : ℝ)) := by
      rw [hq_rpow, Nat.cast_mul, Nat.cast_mul, ← hqt_rpow,
        ← hdiv1 (q_d : ℝ) (by exact_mod_cast hd_pos),
        ← hdiv1 (g : ℝ) (by exact_mod_cast hg_pos),
        ← hdiv1 (q_sq : ℝ) (by exact_mod_cast hsq_pos), ← hq1_rpow]
      ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgcd_le (by norm_num))
        (by positivity)) (by positivity)
  have hinj : Set.InjOn q_split (Finset.Icc X_nat M_nat : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have h1 := (hpt q₁ (Finset.mem_coe.mp hq₁)).2.2.2.2.2.1
    have h2 := (hpt q₂ (Finset.mem_coe.mp hq₂)).2.2.2.2.2.1
    rw [h1, h2, heq]
  set sub_cod := (Finset.Icc X_nat M_nat).image q_split
  let Uset := (d ^ 2).divisors ×ˢ ((d ^ 2).divisors ×ˢ (a.divisors ×ˢ S_sq))
  have hsub_in : sub_cod ⊆ Uset.biUnion
      (fun u ↦ (Finset.Icc 1 (M_nat / (u.1 * u.2.1 * u.2.2.1 * u.2.2.2))).image
        (fun m ↦ (u.1, u.2.1, u.2.2.1, u.2.2.2, m))) := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨h1, h2, h3, h4, h5, hq_eq, _⟩ := hpt q hq
    have hqM : q ≤ M_nat := (Finset.mem_Icc.mp hq).2
    have hu_pos :
        0 < (q_split q).1 * (q_split q).2.1 * (q_split q).2.2.1 * (q_split q).2.2.2.1 := by
      have hp1 : 0 < (q_split q).1 := Nat.pos_of_mem_divisors h1
      have hp2 : 0 < (q_split q).2.1 := Nat.pos_of_mem_divisors h2
      have hp3 : 0 < (q_split q).2.2.1 := Nat.pos_of_mem_divisors h3
      have hp4 : 0 < (q_split q).2.2.2.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h4).1).1
      positivity
    refine Finset.mem_biUnion.mpr
      ⟨((q_split q).1, (q_split q).2.1, (q_split q).2.2.1, (q_split q).2.2.2.1),
        Finset.mem_product.mpr ⟨h1, Finset.mem_product.mpr ⟨h2, Finset.mem_product.mpr ⟨h3, h4⟩⟩⟩,
        Finset.mem_image.mpr ⟨(q_split q).2.2.2.2, Finset.mem_Icc.mpr
          ⟨h5, (Nat.le_div_iff_mul_le hu_pos).mpr
            (by rw [mul_comm, ← hq_eq]; exact hqM)⟩, rfl⟩⟩
  have hsum_step : ∑ q ∈ Finset.Icc X_nat M_nat,
      (((q_split q).1 : ℝ) ^ (9 / 2 : ℝ) * ((q_split q).2.1 : ℝ) ^ (5 / 2 : ℝ) *
        ((q_split q).2.2.1 : ℝ) ^ (5 / 2 : ℝ) * ((q_split q).2.2.2.1 : ℝ) ^ (5 / 2 : ℝ) *
        ((q_split q).2.2.2.2 : ℝ) ^ (9 / 4 : ℝ)) ≤
      32 * (d : ℝ) ^ 7 * (a.divisors.card : ℝ) * (T * X) ^ (13 / 4 : ℝ) := by
    rw [← Finset.sum_image (f := fun t : ℕ × ℕ × ℕ × ℕ × ℕ ↦
      (t.1 : ℝ) ^ (9 / 2 : ℝ) * (t.2.1 : ℝ) ^ (5 / 2 : ℝ) * (t.2.2.1 : ℝ) ^ (5 / 2 : ℝ) *
        (t.2.2.2.1 : ℝ) ^ (5 / 2 : ℝ) * (t.2.2.2.2 : ℝ) ^ (9 / 4 : ℝ)) hinj]
    have hsum1 : ∑ t ∈ sub_cod,
        ((t.1 : ℝ) ^ (9 / 2 : ℝ) * (t.2.1 : ℝ) ^ (5 / 2 : ℝ) * (t.2.2.1 : ℝ) ^ (5 / 2 : ℝ) *
          (t.2.2.2.1 : ℝ) ^ (5 / 2 : ℝ) * (t.2.2.2.2 : ℝ) ^ (9 / 4 : ℝ)) ≤
        ∑ u ∈ Uset,
          ∑ m ∈ Finset.Icc 1 (M_nat / (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)),
            ((u.1 : ℝ) ^ (9 / 2 : ℝ) * (u.2.1 : ℝ) ^ (5 / 2 : ℝ) * (u.2.2.1 : ℝ) ^ (5 / 2 : ℝ) *
              (u.2.2.2 : ℝ) ^ (5 / 2 : ℝ) * (m : ℝ) ^ (9 / 4 : ℝ)) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_in (fun _ _ _ ↦ by positivity)).trans ?_
      refine (finset_sum_biUnion_le _ _ (fun t : ℕ × ℕ × ℕ × ℕ × ℕ ↦
        (t.1 : ℝ) ^ (9 / 2 : ℝ) * (t.2.1 : ℝ) ^ (5 / 2 : ℝ) * (t.2.2.1 : ℝ) ^ (5 / 2 : ℝ) *
          (t.2.2.2.1 : ℝ) ^ (5 / 2 : ℝ) * (t.2.2.2.2 : ℝ) ^ (9 / 4 : ℝ))
        (fun _ ↦ by positivity)).trans ?_
      refine Finset.sum_le_sum fun u _ ↦ Finset.sum_image_le_of_nonneg (fun _ _ ↦ by positivity)
    refine hsum1.trans ?_
    have hper_u : ∀ u ∈ Uset,
        ∑ m ∈ Finset.Icc 1 (M_nat / (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)),
          ((u.1 : ℝ) ^ (9 / 2 : ℝ) * (u.2.1 : ℝ) ^ (5 / 2 : ℝ) * (u.2.2.1 : ℝ) ^ (5 / 2 : ℝ) *
            (u.2.2.2 : ℝ) ^ (5 / 2 : ℝ) * (m : ℝ) ^ (9 / 4 : ℝ)) ≤
        (T * X) ^ (13 / 4 : ℝ) * (d : ℝ) ^ 3 * (u.2.2.2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
      intro u hu
      have h1 := Finset.mem_product.mp hu
      have h2 := Finset.mem_product.mp h1.2
      have h3 := Finset.mem_product.mp h2.2
      have hu1_pos : (0 : ℝ) < (u.1 : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors h1.1
      have hu2_pos : (0 : ℝ) < (u.2.1 : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors h2.1
      have hu3_pos : (0 : ℝ) < (u.2.2.1 : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors h3.1
      have hu4_pos : (0 : ℝ) < (u.2.2.2 : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp h3.2).1).1
      have hu1_le : (u.1 : ℝ) ≤ (d : ℝ) ^ 2 := by
        exact_mod_cast Nat.le_of_dvd (by positivity) (Nat.dvd_of_mem_divisors h1.1)
      have hu2_ge1 : (1 : ℝ) ≤ (u.2.1 : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors h2.1
      have hu3_ge1 : (1 : ℝ) ≤ (u.2.2.1 : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors h3.1
      rw [← Finset.mul_sum]
      have hmsum : ∑ m ∈ Finset.Icc 1 (M_nat / (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)),
            (m : ℝ) ^ (9 / 4 : ℝ) ≤
          ((T * X) / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ))) ^ (13 / 4 : ℝ) := by
        have hB := sum_rpow_Icc_le (M_nat / (u.1 * u.2.1 * u.2.2.1 * u.2.2.2))
          (by norm_num : (0 : ℝ) ≤ 9 / 4)
        norm_num at hB
        have hBle : ((M_nat / (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ) ≤
            (T * X) / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have hnat := Nat.div_mul_le_self M_nat (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)
          have hR : ((M_nat / (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℕ) : ℝ) *
              ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ)) ≤ (M_nat : ℝ) := by
            exact_mod_cast hnat
          exact hR.trans hM_le
        exact hB.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hBle (by norm_num))
      have hdiv_rpow :
          ((T * X) / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ))) ^ (13 / 4 : ℝ) =
          (T * X) ^ (13 / 4 : ℝ) * (u.1 : ℝ) ^ (-(13 / 4 : ℝ)) *
            (u.2.1 : ℝ) ^ (-(13 / 4 : ℝ)) * (u.2.2.1 : ℝ) ^ (-(13 / 4 : ℝ)) *
            (u.2.2.2 : ℝ) ^ (-(13 / 4 : ℝ)) := by
        rw [Real.div_rpow hTX_pos.le (by positivity),
          Real.mul_rpow (by positivity) hu4_pos.le,
          Real.mul_rpow (by positivity) hu3_pos.le,
          Real.mul_rpow hu1_pos.le hu2_pos.le,
          Real.rpow_neg hu1_pos.le, Real.rpow_neg hu2_pos.le,
          Real.rpow_neg hu3_pos.le, Real.rpow_neg hu4_pos.le]
        ring
      have hr1 : (u.1 : ℝ) ^ (9 / 2 : ℝ) * (u.1 : ℝ) ^ (-(13 / 4 : ℝ)) ≤ (d : ℝ) ^ 3 := by
        rw [← Real.rpow_add hu1_pos]; norm_num
        calc (u.1 : ℝ) ^ (5 / 4 : ℝ) ≤ ((d : ℝ) ^ 2) ^ (5 / 4 : ℝ) :=
              Real.rpow_le_rpow hu1_pos.le hu1_le (by norm_num)
          _ = (d : ℝ) ^ (5 / 2 : ℝ) := by
              rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
          _ ≤ (d : ℝ) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by norm_num)
          _ = (d : ℝ) ^ 3 := Real.rpow_natCast _ 3
      have hr2 : (u.2.1 : ℝ) ^ (5 / 2 : ℝ) * (u.2.1 : ℝ) ^ (-(13 / 4 : ℝ)) ≤ 1 := by
        rw [← Real.rpow_add hu2_pos]; norm_num
        exact Real.rpow_le_one_of_one_le_of_nonpos hu2_ge1 (by norm_num)
      have hr3 : (u.2.2.1 : ℝ) ^ (5 / 2 : ℝ) * (u.2.2.1 : ℝ) ^ (-(13 / 4 : ℝ)) ≤ 1 := by
        rw [← Real.rpow_add hu3_pos]; norm_num
        exact Real.rpow_le_one_of_one_le_of_nonpos hu3_ge1 (by norm_num)
      have hr4 : (u.2.2.2 : ℝ) ^ (5 / 2 : ℝ) * (u.2.2.2 : ℝ) ^ (-(13 / 4 : ℝ)) =
          (u.2.2.2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_add hu4_pos]; norm_num
      calc (u.1 : ℝ) ^ (9 / 2 : ℝ) * (u.2.1 : ℝ) ^ (5 / 2 : ℝ) * (u.2.2.1 : ℝ) ^ (5 / 2 : ℝ) *
            (u.2.2.2 : ℝ) ^ (5 / 2 : ℝ) *
            ∑ m ∈ Finset.Icc 1 (M_nat / (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)),
              (m : ℝ) ^ (9 / 4 : ℝ)
          ≤ (u.1 : ℝ) ^ (9 / 2 : ℝ) * (u.2.1 : ℝ) ^ (5 / 2 : ℝ) * (u.2.2.1 : ℝ) ^ (5 / 2 : ℝ) *
              (u.2.2.2 : ℝ) ^ (5 / 2 : ℝ) *
              ((T * X) ^ (13 / 4 : ℝ) * (u.1 : ℝ) ^ (-(13 / 4 : ℝ)) *
                (u.2.1 : ℝ) ^ (-(13 / 4 : ℝ)) * (u.2.2.1 : ℝ) ^ (-(13 / 4 : ℝ)) *
                (u.2.2.2 : ℝ) ^ (-(13 / 4 : ℝ))) := by
            rw [← hdiv_rpow]; exact mul_le_mul_of_nonneg_left hmsum (by positivity)
        _ = (T * X) ^ (13 / 4 : ℝ) *
              ((u.1 : ℝ) ^ (9 / 2 : ℝ) * (u.1 : ℝ) ^ (-(13 / 4 : ℝ))) *
              ((u.2.1 : ℝ) ^ (5 / 2 : ℝ) * (u.2.1 : ℝ) ^ (-(13 / 4 : ℝ))) *
              ((u.2.2.1 : ℝ) ^ (5 / 2 : ℝ) * (u.2.2.1 : ℝ) ^ (-(13 / 4 : ℝ))) *
              ((u.2.2.2 : ℝ) ^ (5 / 2 : ℝ) * (u.2.2.2 : ℝ) ^ (-(13 / 4 : ℝ))) := by ring
        _ ≤ (T * X) ^ (13 / 4 : ℝ) * (d : ℝ) ^ 3 * 1 * 1 * (u.2.2.2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
            rw [hr4]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hr1 (by positivity)) hr2
                (by positivity) (by positivity)) hr3 (by positivity) (by positivity))
              (by positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum hper_u).trans ?_
    dsimp only [Uset]
    simp_rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    have hsq_sum : ∑ q_sq ∈ S_sq, (q_sq : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 32 :=
      squarefull_sum_inv_rpow_le M_nat
    have hd_card : ((d ^ 2).divisors.card : ℝ) ≤ (d : ℝ) ^ 2 := by
      have h1 : (d ^ 2).divisors.card ≤ d ^ 2 := by
        have hsub : (d ^ 2).divisors ⊆ Finset.Icc 1 (d ^ 2) := fun x hx ↦
          Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hx,
            Nat.le_of_dvd (by positivity) (Nat.dvd_of_mem_divisors hx)⟩
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
      exact_mod_cast h1
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hsq_nn : 0 ≤ ∑ q_sq ∈ S_sq, (q_sq : ℝ) ^ (-(3 / 4 : ℝ)) :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hTXd_nn : 0 ≤ (T * X) ^ (13 / 4 : ℝ) * (d : ℝ) ^ 3 :=
      mul_nonneg (Real.rpow_nonneg hTX_pos.le _) (pow_nonneg (Nat.cast_nonneg _) 3)
    have hda_nn : 0 ≤ (d : ℝ) ^ 2 := sq_nonneg _
    have ha_nn : 0 ≤ (a.divisors.card : ℝ) := Nat.cast_nonneg _
    calc (T * X) ^ (13 / 4 : ℝ) * (d : ℝ) ^ 3 *
          (((d ^ 2).divisors.card : ℝ) * (((d ^ 2).divisors.card : ℝ) *
            ((a.divisors.card : ℝ) * ∑ q_sq ∈ S_sq, (q_sq : ℝ) ^ (-(3 / 4 : ℝ)))))
        ≤ (T * X) ^ (13 / 4 : ℝ) * (d : ℝ) ^ 3 *
            ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 * ((a.divisors.card : ℝ) * 32))) := by
          refine mul_le_mul_of_nonneg_left ?_ hTXd_nn
          refine mul_le_mul hd_card ?_
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ha_nn hsq_nn)) hda_nn
          refine mul_le_mul hd_card ?_ (mul_nonneg ha_nn hsq_nn) hda_nn
          exact mul_le_mul_of_nonneg_left hsq_sum ha_nn
      _ = 32 * (d : ℝ) ^ 7 * (a.divisors.card : ℝ) * (T * X) ^ (13 / 4 : ℝ) := by ring
  calc ∑ q ∈ Finset.Icc X_nat M_nat, _
      ≤ ∑ q ∈ Finset.Icc X_nat M_nat,
          (16 * (C_v * T) ^ 2 / X ^ (7 / 2 : ℝ) *
            (((q_split q).1 : ℝ) ^ (9 / 2 : ℝ) * ((q_split q).2.1 : ℝ) ^ (5 / 2 : ℝ) *
              ((q_split q).2.2.1 : ℝ) ^ (5 / 2 : ℝ) * ((q_split q).2.2.2.1 : ℝ) ^ (5 / 2 : ℝ) *
              ((q_split q).2.2.2.2 : ℝ) ^ (9 / 4 : ℝ))) :=
        Finset.sum_le_sum fun q hq ↦ (hpt q hq).2.2.2.2.2.2
    _ = 16 * (C_v * T) ^ 2 / X ^ (7 / 2 : ℝ) *
          ∑ q ∈ Finset.Icc X_nat M_nat, _ := by rw [← Finset.mul_sum]
    _ ≤ 16 * (C_v * T) ^ 2 / X ^ (7 / 2 : ℝ) *
          (32 * (d : ℝ) ^ 7 * (a.divisors.card : ℝ) * (T * X) ^ (13 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_step (by positivity)
    _ = 512 * (d : ℝ) ^ 7 * (a.divisors.card : ℝ) * (C_v * T) ^ 2 *
          T ^ (13 / 4 : ℝ) * (X ^ (13 / 4 : ℝ) / X ^ (7 / 2 : ℝ)) := by
        rw [Real.mul_rpow hT.le hX.le]; ring
    _ = 512 * (d : ℝ) ^ 7 * (a.divisors.card : ℝ) * (C_v * T) ^ 2 *
          T ^ (13 / 4 : ℝ) * X ^ (-(1 / 4 : ℝ)) := by
        have hXpow : X ^ (13 / 4 : ℝ) / X ^ (7 / 2 : ℝ) = X ^ (-(1 / 4 : ℝ)) := by
          rw [← Real.rpow_sub hX]; norm_num
        rw [hXpow]

/-! ### 4. Section 9 `(m, n) = (0, 0)` Diagonal `q`-Sum (`I_Q^{(=, =, 0)}`) -/

/-- Telescoping tail sum of `1 / k^2`: for `2 ≤ K₀`,
`∑ k ∈ Icc K₀ B, 1 / (k : ℝ)^2 ≤ 2 / (K₀ : ℝ)`. -/
private lemma sum_inv_sq_tail_le {K₀ B : ℕ} (hK₀ : 2 ≤ K₀) :
    ∑ k ∈ Finset.Icc K₀ B, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 / (K₀ : ℝ) := by
  have hterm : ∀ k ∈ Finset.Icc K₀ B,
      (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := le_trans hK₀ (Finset.mem_Icc.mp hk).1
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ k)
    rw [hk_sub]
    have hdiff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
      have h1 : (k : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [hdiff, sq]
    exact one_div_le_one_div_of_le (mul_pos (by linarith) hk_pos)
      (mul_le_mul_of_nonneg_right (by linarith) hk_pos.le)
  have htel : ∀ n : ℕ,
      ∑ k ∈ Finset.Icc K₀ n, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) ≤
        1 / ((K₀ - 1 : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => rw [Finset.Icc_eq_empty (by omega : ¬ K₀ ≤ 0), Finset.sum_empty]; positivity
    | succ m ih =>
      by_cases hm : K₀ ≤ m + 1
      · have hIcc : Finset.Icc K₀ (m + 1) = insert (m + 1) (Finset.Icc K₀ m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        by_cases hm0 : K₀ ≤ m
        · -- Explicit telescoping: sum over Icc K₀ (m+1) = 1/(K₀-1) - 1/(m+1) ≤ 1/(K₀-1)
          have hexact : ∀ r : ℕ, K₀ ≤ r →
              ∑ k ∈ Finset.Icc K₀ r, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
                1 / ((K₀ - 1 : ℕ) : ℝ) - 1 / (r : ℝ) := by
            intro r
            induction r with
            | zero => intro h; omega
            | succ j ihj =>
              intro hj
              by_cases hj0 : K₀ ≤ j
              · have hI : Finset.Icc K₀ (j + 1) = insert (j + 1) (Finset.Icc K₀ j) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hI, Finset.sum_insert (by simp), ihj hj0, Nat.add_sub_cancel]; ring
              · have hjeq : j + 1 = K₀ := by omega
                rw [hjeq, Finset.Icc_self, Finset.sum_singleton]
          rw [hexact m hm0, Nat.add_sub_cancel]
          have : 0 ≤ (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
          linarith
        · have hmeq : m + 1 = K₀ := by omega
          have hempty : Finset.Icc K₀ m = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hempty, Finset.sum_empty, add_zero, hmeq]
          have : 0 ≤ (1 : ℝ) / (K₀ : ℝ) := by positivity
          linarith
      · rw [Finset.Icc_eq_empty hm, Finset.sum_empty]; positivity
  refine (Finset.sum_le_sum hterm).trans ((htel B).trans ?_)
  have hsub : ((K₀ - 1 : ℕ) : ℝ) = (K₀ : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ K₀)
  have hK₀R : (2 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
  rw [hsub, div_le_div_iff₀ (by linarith) (by positivity)]
  linarith

/-- **Section 9 `(m, n) = (0, 0)` Diagonal `q`-Sum**: when `X / 2 ≤ X_nat` and `4 * d^2 * a^2 ≤ X`,
$$\sum_{q = X_{\mathrm{nat}}}^{M_{\mathrm{nat}}} \frac{X}{q} \cdot
  \left(4 \cdot q_{\mathrm{tilde}} \cdot \frac{(a^2, q_0)}{q_0}\right) \le
  32 \cdot d^4 \cdot \tau(a^2).$$ -/
theorem section9_diag_zero_q_sum_le
    {d X_nat M_nat a : ℕ} {X : ℝ}
    (hd : 1 ≤ d) (hX_nat : 1 ≤ X_nat) (ha : 1 ≤ a) (hX : 0 < X)
    (hX_half : X / 2 ≤ (X_nat : ℝ))
    (hsmall : 4 * (d : ℝ) ^ 2 * (a : ℝ) ^ 2 ≤ X) :
    ∑ q ∈ Finset.Icc X_nat M_nat,
      (X / (q : ℝ)) *
        (4 * (Nat.gcd (d ^ 2) q : ℝ) * (Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) /
          ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ)) ≤
      32 * (d : ℝ) ^ 4 * ((a ^ 2).divisors.card : ℝ) := by
  classical
  let q_split : ℕ → ℕ × ℕ × ℕ := fun q ↦
    let qt := Nat.gcd (d ^ 2) q
    let q₀ := q / qt
    let g := Nat.gcd (a ^ 2) q₀
    (qt, g, q₀ / g)
  have hpt : ∀ q ∈ Finset.Icc X_nat M_nat,
      (q_split q).1 ∈ (d ^ 2).divisors ∧ (q_split q).2.1 ∈ (a ^ 2).divisors ∧
      Nat.floor (X / (2 * (d : ℝ) ^ 2 * ((q_split q).2.1 : ℝ))) ≤ (q_split q).2.2 ∧
      (q_split q).2.2 ≤ M_nat ∧
      q = (q_split q).1 * (q_split q).2.1 * (q_split q).2.2 ∧
      (X / (q : ℝ)) *
        (4 * (Nat.gcd (d ^ 2) q : ℝ) * (Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) /
          ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ)) =
      4 * X / ((q_split q).2.1 : ℝ) * (1 / ((q_split q).2.2 : ℝ) ^ 2) := by
    intro q hq
    have hq1 : 1 ≤ q := le_trans hX_nat (Finset.mem_Icc.mp hq).1
    have hqM : q ≤ M_nat := (Finset.mem_Icc.mp hq).2
    set qt := Nat.gcd (d ^ 2) q
    have hqt_pos : 1 ≤ qt := Nat.pos_of_ne_zero (by
      intro h0; have := (Nat.gcd_eq_zero_iff.mp h0).2; omega)
    set q₀ := q / qt
    have hq₀_pos : 1 ≤ q₀ :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hqt_pos
    set g := Nat.gcd (a ^ 2) q₀
    have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (by
      intro h0; have := (Nat.gcd_eq_zero_iff.mp h0).2; omega)
    set k := q₀ / g
    have hk_pos : 1 ≤ k :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hg_pos
    have hq_eq : q = qt * g * k := by
      have h1 : q₀ * qt = q := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
      have h2 : k * g = q₀ := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
      rw [← h2] at h1; linarith
    have hqt_le : (qt : ℝ) ≤ (d : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_left _ _)
    have hk_lb : X / (2 * (d : ℝ) ^ 2 * (g : ℝ)) ≤ (k : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hq_ge : X / 2 ≤ (q : ℝ) := hX_half.trans (by exact_mod_cast (Finset.mem_Icc.mp hq).1)
      have hq_le : (q : ℝ) ≤ (d : ℝ) ^ 2 * (g : ℝ) * (k : ℝ) := by
        have hqR : (q : ℝ) = (qt : ℝ) * (g : ℝ) * (k : ℝ) := by exact_mod_cast hq_eq
        rw [hqR]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hqt_le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      linarith
    have hk_floor : Nat.floor (X / (2 * (d : ℝ) ^ 2 * (g : ℝ))) ≤ k :=
      Nat.floor_le_of_le hk_lb
    have hk_le_M : k ≤ M_nat := by
      have : k ≤ qt * g * k := by calc k = 1 * 1 * k := by ring
        _ ≤ qt * g * k := by gcongr
      omega
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, by positivity⟩,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, by positivity⟩,
      hk_floor, hk_le_M, hq_eq, ?_⟩
    have hqR : (q : ℝ) = (qt : ℝ) * (g : ℝ) * (k : ℝ) := by exact_mod_cast hq_eq
    have hq0R : (q₀ : ℝ) = (g : ℝ) * (k : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right (a ^ 2) q₀)).symm
    change (X / (q : ℝ)) * (4 * (qt : ℝ) * (g : ℝ) / (q₀ : ℝ)) =
      4 * X / (g : ℝ) * (1 / (k : ℝ) ^ 2)
    rw [hqR, hq0R]
    have hqt_ne : (qt : ℝ) ≠ 0 := by positivity
    have hg_ne : (g : ℝ) ≠ 0 := by positivity
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    field_simp
  have hinj : Set.InjOn q_split (Finset.Icc X_nat M_nat : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    rw [(hpt q₁ hq₁).2.2.2.2.1, (hpt q₂ hq₂).2.2.2.2.1, heq]
  calc ∑ q ∈ Finset.Icc X_nat M_nat,
        (X / (q : ℝ)) *
          (4 * (Nat.gcd (d ^ 2) q : ℝ) * (Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) /
            ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ))
      = ∑ q ∈ Finset.Icc X_nat M_nat,
          (4 * X / ((q_split q).2.1 : ℝ) * (1 / ((q_split q).2.2 : ℝ) ^ 2)) :=
        Finset.sum_congr rfl fun q hq ↦ (hpt q hq).2.2.2.2.2
    _ = ∑ t ∈ (Finset.Icc X_nat M_nat).image q_split,
          (4 * X / (t.2.1 : ℝ) * (1 / (t.2.2 : ℝ) ^ 2)) :=
        (Finset.sum_image (f := fun t : ℕ × ℕ × ℕ ↦
          4 * X / (t.2.1 : ℝ) * (1 / (t.2.2 : ℝ) ^ 2)) hinj).symm
    _ ≤ ∑ u ∈ (d ^ 2).divisors ×ˢ (a ^ 2).divisors,
          ∑ k ∈ Finset.Icc (Nat.floor (X / (2 * (d : ℝ) ^ 2 * (u.2 : ℝ)))) M_nat,
            (4 * X / (u.2 : ℝ) * (1 / (k : ℝ) ^ 2)) := by
        have hsub : (Finset.Icc X_nat M_nat).image q_split ⊆
            ((d ^ 2).divisors ×ˢ (a ^ 2).divisors).biUnion (fun u ↦
              (Finset.Icc (Nat.floor (X / (2 * (d : ℝ) ^ 2 * (u.2 : ℝ)))) M_nat).image
                (fun k ↦ (u.1, u.2, k))) := by
          intro t ht
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
          obtain ⟨h1, h2, h3, h4, _, _⟩ := hpt q hq
          exact Finset.mem_biUnion.mpr ⟨((q_split q).1, (q_split q).2.1),
            Finset.mem_product.mpr ⟨h1, h2⟩,
            Finset.mem_image.mpr ⟨(q_split q).2.2, Finset.mem_Icc.mpr ⟨h3, h4⟩, rfl⟩⟩
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans ?_
        refine (finset_sum_biUnion_le _ _ (fun t : ℕ × ℕ × ℕ ↦
          4 * X / (t.2.1 : ℝ) * (1 / (t.2.2 : ℝ) ^ 2)) (fun _ ↦ by positivity)).trans ?_
        exact Finset.sum_le_sum fun u _ ↦ Finset.sum_image_le_of_nonneg (fun _ _ ↦ by positivity)
    _ ≤ ∑ _u ∈ (d ^ 2).divisors ×ˢ (a ^ 2).divisors, (32 * (d : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        have hg_pos : (0 : ℝ) < (u.2 : ℝ) := by
          exact_mod_cast Nat.pos_of_mem_divisors (Finset.mem_product.mp hu).2
        have hg_le : (u.2 : ℝ) ≤ (a : ℝ) ^ 2 := by
          exact_mod_cast Nat.le_of_dvd (by positivity)
            (Nat.dvd_of_mem_divisors (Finset.mem_product.mp hu).2)
        have hval_ge2 : (2 : ℝ) ≤ X / (2 * (d : ℝ) ^ 2 * (u.2 : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have : 4 * (d : ℝ) ^ 2 * (u.2 : ℝ) ≤ 4 * (d : ℝ) ^ 2 * (a : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hg_le (by positivity)
          linarith
        set K₀ := Nat.floor (X / (2 * (d : ℝ) ^ 2 * (u.2 : ℝ)))
        have hK₀_ge2 : 2 ≤ K₀ := Nat.le_floor hval_ge2
        have hK₀_ge_half : X / (4 * (d : ℝ) ^ 2 * (u.2 : ℝ)) ≤ (K₀ : ℝ) := by
          have hlt : X / (2 * (d : ℝ) ^ 2 * (u.2 : ℝ)) - 1 < (K₀ : ℝ) :=
            sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
          have hhalf : X / (4 * (d : ℝ) ^ 2 * (u.2 : ℝ)) =
              (X / (2 * (d : ℝ) ^ 2 * (u.2 : ℝ))) / 2 := by ring
          linarith
        rw [← Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le hK₀_ge2) (by positivity)).trans ?_
        have h2K : 2 / (K₀ : ℝ) ≤ 8 * (d : ℝ) ^ 2 * (u.2 : ℝ) / X := by
          rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < K₀)) hX]
          have h1 : 2 * X =
              (8 * (d : ℝ) ^ 2 * (u.2 : ℝ)) * (X / (4 * (d : ℝ) ^ 2 * (u.2 : ℝ))) := by
            field_simp; ring
          rw [h1]
          exact mul_le_mul_of_nonneg_left hK₀_ge_half (by positivity)
        calc 4 * X / (u.2 : ℝ) * (2 / (K₀ : ℝ))
            ≤ 4 * X / (u.2 : ℝ) * (8 * (d : ℝ) ^ 2 * (u.2 : ℝ) / X) :=
              mul_le_mul_of_nonneg_left h2K (by positivity)
          _ = 32 * (d : ℝ) ^ 2 := by field_simp; ring
    _ = (((d ^ 2).divisors.card : ℝ) * ((a ^ 2).divisors.card : ℝ)) * (32 * (d : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
    _ ≤ ((d : ℝ) ^ 2 * ((a ^ 2).divisors.card : ℝ)) * (32 * (d : ℝ) ^ 2) := by
        have hd_card : ((d ^ 2).divisors.card : ℝ) ≤ (d : ℝ) ^ 2 := by
          have h1 : (d ^ 2).divisors.card ≤ d ^ 2 := by
            have hsub : (d ^ 2).divisors ⊆ Finset.Icc 1 (d ^ 2) := fun x hx ↦
              Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hx,
                Nat.le_of_dvd (by positivity) (Nat.dvd_of_mem_divisors hx)⟩
            exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
          exact_mod_cast h1
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hd_card (Nat.cast_nonneg _)) (by positivity)
    _ = 32 * (d : ℝ) ^ 4 * ((a ^ 2).divisors.card : ℝ) := by ring

end Papers.arxiv_1205_4416
