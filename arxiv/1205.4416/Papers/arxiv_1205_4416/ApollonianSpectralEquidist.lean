/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.AppendixASpectralGap
public import Papers.arxiv_1205_4416.CongruenceMixing
public import Papers.arxiv_1205_4416.CriticalExponentStrict
public import Papers.arxiv_1205_4416.SpinHomomorphism
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Apollonian Spectral Gap, Congruence Phase Factorization, and $L^2$ Contraction

Bridges Varjú's Appendix A spectral gap (`AppendixASpectralGap.lean`), the full spin isomorphism
(`SpinHomomorphism.lean`), and the congruence mixing / circle-method interface
(`CongruenceMixing.lean`, `GasketCircleMethod.lean`):
- `apollonianSpinPhase` & `apollonianSpinToSO_curv_modEq_phase`: canonical odd-modulus phase
  function on `varjuGammaBar q` discharging `hphase_mod` for the full Apollonian spin group,
- `cayleyAvg_insert_one_l2_contraction`: converts any $L^2$ spectral gap `c_gap` for `cayleyAvg S`
  (with `1 ∉ S`, `1 ≤ S.card ≤ 6`) into an explicit $L^2$ contraction
  `1 - (12 / 49) * c_gap` for `cayleyAvg (insert 1 S)`,
- `one_not_mem_varjuCayleySet_of_odd`: `1 ∉ varjuCayleySet q` for every odd `q ≥ 3`, and
- `varjuCayleySet_insert_one_l2_gap_odd`: uniform odd-modulus $L^2$ contraction for
  `cayleyAvg (insert 1 (varjuCayleySet q))` directly from `th_sg_l2_gap`.
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix Finset

/-- Canonical odd-modulus curvature phase function on `varjuGammaBar q`: picks a preimage in
`apollonianSpinGroup` via `apollonianSpinMod_surjective` and evaluates coordinate `i` of its
spin-orbit image of `v₀`. By `apollonianSpinToSO_curv_modEq`, its residue mod `q` is independent
of the chosen lift whenever `q` is odd. -/
@[expose] noncomputable def apollonianSpinPhase (v₀ : Fin 4 → ℤ) (i : Fin 4) (q : ℕ)
    (γ₀ : varjuGammaBar q) : ℤ :=
  (apollonianSpinToSO (apollonianSpinMod_surjective q γ₀).choose *ᵥ v₀) i

/-- **Odd-Modulus Phase Congruence (`hphase_mod` for the Full Apollonian Spin Group)**:
for every odd modulus `q` and every `g ∈ apollonianSpinGroup`,
`(apollonianSpinToSO g *ᵥ v₀) i ≡ apollonianSpinPhase v₀ i q (apollonianSpinMod q g) [ZMOD q]`. -/
theorem apollonianSpinToSO_curv_modEq_phase (v₀ : Fin 4 → ℤ) (i : Fin 4) (q : ℕ)
    (hq_odd : Odd q) (g : apollonianSpinGroup) :
    (apollonianSpinToSO g *ᵥ v₀) i ≡
      apollonianSpinPhase v₀ i q (apollonianSpinMod q g) [ZMOD q] := by
  let g₀ := (apollonianSpinMod_surjective q (apollonianSpinMod q g)).choose
  have hg₀ : apollonianSpinMod q g₀ = apollonianSpinMod q g :=
    (apollonianSpinMod_surjective q (apollonianSpinMod q g)).choose_spec
  have hmod : sl2GaussianMod q g.val = sl2GaussianMod q g₀.val :=
    (congr_arg Subtype.val hg₀).symm
  exact apollonianSpinToSO_curv_modEq q hq_odd v₀ g g₀ hmod i

/-- **Lazy-Insert $L^2$ Contraction from Spectral Gap**:
if `S : Finset G` satisfies `1 ∉ S` and `1 ≤ S.card ≤ 6`, and `cayleyAvg S` has spectral gap
`c_gap ≥ 0` on `φ` (i.e. `c_gap * ‖φ‖₂² ≤ ‖φ‖₂² - ⟨cayleyAvg S φ, φ⟩`), then
`cayleyAvg (insert 1 S)` contracts `‖φ‖₂²` by `1 - (12 / 49) * c_gap`. -/
theorem cayleyAvg_insert_one_l2_contraction {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) (h1 : (1 : G) ∉ S) (hS_ne : S.Nonempty) (hS_le : S.card ≤ 6)
    (c_gap : ℝ) (hc_nn : 0 ≤ c_gap) (φ : G → ℝ)
    (hgap : c_gap * ∑ g : G, φ g ^ 2 ≤
      ∑ g : G, φ g ^ 2 - ∑ g : G, cayleyAvg S φ g * φ g) :
    ∑ g : G, (cayleyAvg (insert 1 S) φ g) ^ 2 ≤
      (1 - (12 / 49 : ℝ) * c_gap) * ∑ g : G, φ g ^ 2 := by
  let k : ℝ := (S.card : ℝ)
  have hk_ge1 : (1 : ℝ) ≤ k := by dsimp only [k]; exact_mod_cast Nat.succ_le_of_lt hS_ne.card_pos
  have hk_le6 : k ≤ 6 := by dsimp only [k]; exact_mod_cast hS_le
  have hk1_pos : (0 : ℝ) < k + 1 := by linarith
  have hcard_ins : ((insert (1 : G) S).card : ℝ) = k + 1 := by
    rw [Finset.card_insert_of_notMem h1]; push_cast; rfl
  let α : ℝ := 1 / (k + 1)
  let β : ℝ := k / (k + 1)
  have hα_pos : 0 < α := by positivity
  have hβ_pos : 0 < β := by positivity
  have hαβ_sum : α + β = 1 := by
    dsimp only [α, β]; field_simp [hk1_pos.ne']; ring
  have havg_eq : ∀ g : G, cayleyAvg (insert 1 S) φ g = α * φ g + β * cayleyAvg S φ g := by
    intro g
    dsimp only [cayleyAvg, α, β]
    rw [Finset.sum_insert h1, hcard_ins, one_mul]
    have hk_ne : k ≠ 0 := by linarith
    field_simp [hk1_pos.ne', hk_ne]; dsimp only [k]; ring
  have hnorm_le : ∑ g : G, (cayleyAvg S φ g) ^ 2 ≤ ∑ g : G, φ g ^ 2 := by
    have hpt : ∀ g : G, (cayleyAvg S φ g) ^ 2 ≤ (∑ s ∈ S, φ (s * g) ^ 2) / k := by
      intro g
      dsimp only [cayleyAvg]
      rw [div_pow]
      have hcs : (∑ s ∈ S, φ (s * g)) ^ 2 ≤ k * ∑ s ∈ S, φ (s * g) ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun s ↦ φ (s * g))
        simpa [k] using h
      have hk_pos : 0 < k := by linarith
      rw [div_le_div_iff₀ (sq_pos_of_pos hk_pos) hk_pos]
      nlinarith
    calc ∑ g : G, (cayleyAvg S φ g) ^ 2
        ≤ ∑ g : G, (∑ s ∈ S, φ (s * g) ^ 2) / k := Finset.sum_le_sum fun g _ ↦ hpt g
      _ = (∑ s ∈ S, ∑ g : G, φ (s * g) ^ 2) / k := by
          rw [← Finset.sum_div, Finset.sum_comm]
      _ = (∑ _s ∈ S, ∑ g : G, φ g ^ 2) / k := by
          congr 1
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          exact Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun _ ↦ rfl
      _ = ∑ g : G, φ g ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hk_ne : k ≠ 0 := by linarith
          field_simp [hk_ne]; dsimp only [k]; ring
  have hexpand : ∑ g : G, (cayleyAvg (insert 1 S) φ g) ^ 2 =
      α ^ 2 * ∑ g : G, φ g ^ 2 +
        2 * α * β * ∑ g : G, cayleyAvg S φ g * φ g +
        β ^ 2 * ∑ g : G, (cayleyAvg S φ g) ^ 2 := by
    have hpt : ∀ g : G, (cayleyAvg (insert 1 S) φ g) ^ 2 =
        α ^ 2 * φ g ^ 2 + 2 * α * β * (cayleyAvg S φ g * φ g) +
          β ^ 2 * (cayleyAvg S φ g) ^ 2 := fun g ↦ by
      rw [havg_eq g]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hinner_le : ∑ g : G, cayleyAvg S φ g * φ g ≤ (1 - c_gap) * ∑ g : G, φ g ^ 2 := by
    linarith
  have h2αβ_ge : (12 / 49 : ℝ) ≤ 2 * α * β := by
    dsimp only [α, β]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 49)]
    have h1 : 2 * (1 / (k + 1)) * (k / (k + 1)) * 49 = 98 * k / (k + 1) ^ 2 := by
      field_simp [hk1_pos.ne']; ring
    rw [h1, le_div_iff₀ (sq_pos_of_pos hk1_pos)]
    nlinarith
  have hsq_nn : 0 ≤ ∑ g : G, φ g ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [hexpand]
  have hstep1 : α ^ 2 * ∑ g : G, φ g ^ 2 + 2 * α * β * ∑ g : G, cayleyAvg S φ g * φ g +
        β ^ 2 * ∑ g : G, (cayleyAvg S φ g) ^ 2 ≤
      α ^ 2 * ∑ g : G, φ g ^ 2 + 2 * α * β * ((1 - c_gap) * ∑ g : G, φ g ^ 2) +
        β ^ 2 * ∑ g : G, φ g ^ 2 := by
    have h1 : 2 * α * β * ∑ g : G, cayleyAvg S φ g * φ g ≤
        2 * α * β * ((1 - c_gap) * ∑ g : G, φ g ^ 2) :=
      mul_le_mul_of_nonneg_left hinner_le (by positivity)
    have h2 : β ^ 2 * ∑ g : G, (cayleyAvg S φ g) ^ 2 ≤ β ^ 2 * ∑ g : G, φ g ^ 2 :=
      mul_le_mul_of_nonneg_left hnorm_le (by positivity)
    linarith
  have hstep2 : α ^ 2 * ∑ g : G, φ g ^ 2 + 2 * α * β * ((1 - c_gap) * ∑ g : G, φ g ^ 2) +
        β ^ 2 * ∑ g : G, φ g ^ 2 =
      (1 - 2 * α * β * c_gap) * ∑ g : G, φ g ^ 2 := by
    have hsum_sq : (α + β) ^ 2 = 1 := by rw [hαβ_sum]; norm_num
    nlinarith
  have hstep3 : (1 - 2 * α * β * c_gap) * ∑ g : G, φ g ^ 2 ≤
      (1 - (12 / 49 : ℝ) * c_gap) * ∑ g : G, φ g ^ 2 := by
    have : (12 / 49 : ℝ) * c_gap ≤ 2 * α * β * c_gap :=
      mul_le_mul_of_nonneg_right h2αβ_ge hc_nn
    nlinarith
  linarith

/-- For every odd modulus `q ≥ 3`, the identity matrix does not belong to `varjuCayleySet q`. -/
theorem one_not_mem_varjuCayleySet_of_odd (q : ℕ) (hq_odd : Odd q) (hq3 : 3 ≤ q) :
    (1 : varjuGammaBar q) ∉ varjuCayleySet q := by
  have hne1 : (1 : ZMod q) ≠ 0 := by
    have : NeZero q := ⟨by omega⟩
    have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
    exact one_ne_zero
  have hne4 : (4 : ZMod q) ≠ 0 := by
    intro h4
    have hdvd : q ∣ 4 := (ZMod.natCast_eq_zero_iff 4 q).mp h4
    have hcop : Nat.Coprime q 4 := by
      have h2 : Nat.Coprime q 2 := Nat.coprime_two_right.mpr hq_odd
      simpa using h2.pow_right 2
    have hq1 : q = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd))
    omega
  have hre4 : (4 : ZiMod q).re = (4 : ZMod q) := by
    rw [show (4 : ZiMod q) = 1 + 1 + 1 + 1 by ring]
    change (1 + 1 + 1 + 1 : ZMod q) = 4
    ring
  intro hmem
  simp only [varjuCayleySet, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h
  · have h01 : ((1 : Matrix (Fin 2) (Fin 2) (ZiMod q)) 0 1).re = ((varjuG1 q).val 0 1).re :=
      congr_arg (fun x : varjuGammaBar q ↦ (x.val.val 0 1).re) h
    exact hne4 (by simpa [varjuG1, hre4] using h01.symm)
  · have h10 : ((1 : Matrix (Fin 2) (Fin 2) (ZiMod q)) 1 0).re = ((varjuG2 q).val 1 0).re :=
      congr_arg (fun x : varjuGammaBar q ↦ (x.val.val 1 0).re) h
    exact hne1 (by simpa [varjuG2] using h10.symm)
  · have h10 : ((1 : Matrix (Fin 2) (Fin 2) (ZiMod q)) 1 0).re = ((varjuG3 q).val 1 0).re :=
      congr_arg (fun x : varjuGammaBar q ↦ (x.val.val 1 0).re) h
    exact hne1 (by simpa [varjuG3] using h10.symm)
  · have hinv : varjuG1Bar q = 1 := by
      have := congr_arg Inv.inv h; simpa using this.symm
    have h01 : ((varjuG1 q).val 0 1).re = ((1 : Matrix (Fin 2) (Fin 2) (ZiMod q)) 0 1).re :=
      congr_arg (fun x : varjuGammaBar q ↦ (x.val.val 0 1).re) hinv
    exact hne4 (by simpa [varjuG1, hre4] using h01)
  · have hinv : varjuG2Bar q = 1 := by
      have := congr_arg Inv.inv h; simpa using this.symm
    have h10 : ((varjuG2 q).val 1 0).re = ((1 : Matrix (Fin 2) (Fin 2) (ZiMod q)) 1 0).re :=
      congr_arg (fun x : varjuGammaBar q ↦ (x.val.val 1 0).re) hinv
    exact hne1 (by simpa [varjuG2] using h10)
  · have hinv : varjuG3Bar q = 1 := by
      have := congr_arg Inv.inv h; simpa using this.symm
    have h10 : ((varjuG3 q).val 1 0).re = ((1 : Matrix (Fin 2) (Fin 2) (ZiMod q)) 1 0).re :=
      congr_arg (fun x : varjuGammaBar q ↦ (x.val.val 1 0).re) hinv
    exact hne1 (by simpa [varjuG3] using h10)

/-- **Uniform Odd-Modulus $L^2$ Contraction for `insert 1 (varjuCayleySet q)`**:
connects Varjú's Appendix A spectral gap (`th_sg_l2_gap`) directly to the `cayleyAvg` $L^2$
contraction hypothesis `hgap` required by `CongruenceMixing.walk_image_coset_h3Ball_equidist_full`,
uniformly for every odd modulus `q ≥ 1`. -/
theorem varjuCayleySet_insert_one_l2_gap_odd (q : ℕ) [NeZero q] (hq_odd : Odd q)
    [Fintype (varjuGammaBar q)]
    (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hgap₁ : ∀ [Fintype (varjuGamma1Sub q)] [DecidablePred (· ∈ varjuGamma1Sub q)],
      ∀ φ : varjuGamma1Sub q → ℝ, (∑ x : varjuGamma1Sub q, φ x = 0) →
      ((varjuCayleySet q).filter (· ∈ varjuGamma1Sub q)).Nonempty →
      c₁ * ∑ x : varjuGamma1Sub q, φ x ^ 2 ≤
        ∑ x : varjuGamma1Sub q, φ x ^ 2 -
          (∑ s : (varjuCayleySet q).filter (· ∈ varjuGamma1Sub q),
            ∑ x : varjuGamma1Sub q,
              φ ⟨s.val * x.val, (varjuGamma1Sub q).mul_mem
                (Finset.mem_filter.mp s.property).right x.property⟩ * φ x) /
            (((varjuCayleySet q).filter (· ∈ varjuGamma1Sub q)).card : ℝ))
    (hgap₂ : ∀ [Fintype (varjuGamma2Sub q)] [DecidablePred (· ∈ varjuGamma2Sub q)],
      ∀ φ : varjuGamma2Sub q → ℝ, (∑ x : varjuGamma2Sub q, φ x = 0) →
      ((varjuCayleySet q).filter (· ∈ varjuGamma2Sub q)).Nonempty →
      c₂ * ∑ x : varjuGamma2Sub q, φ x ^ 2 ≤
        ∑ x : varjuGamma2Sub q, φ x ^ 2 -
          (∑ s : (varjuCayleySet q).filter (· ∈ varjuGamma2Sub q),
            ∑ x : varjuGamma2Sub q,
              φ ⟨s.val * x.val, (varjuGamma2Sub q).mul_mem
                (Finset.mem_filter.mp s.property).right x.property⟩ * φ x) /
            (((varjuCayleySet q).filter (· ∈ varjuGamma2Sub q)).card : ℝ))
    (φ : varjuGammaBar q → ℝ) (hφ0 : ∑ g : varjuGammaBar q, φ g = 0) :
    let c_gap : ℝ := min c₁ c₂ / (12 * (2 * ((72 + 768 ^ 8 : ℕ) : ℝ)) ^ 2)
    ∑ g : varjuGammaBar q, (cayleyAvg (insert 1 (varjuCayleySet q)) φ g) ^ 2 ≤
      (1 - (12 / 49 : ℝ) * c_gap) * ∑ g : varjuGammaBar q, φ g ^ 2 := by
  intro c_gap
  by_cases hq1 : q = 1
  · subst hq1
    have hsub : Subsingleton (varjuGammaBar 1) := by
      refine ⟨fun x y ↦ ?_⟩
      apply Subtype.ext; apply Subtype.ext; apply Matrix.ext; intro i j
      ext <;> exact Subsingleton.elim _ _
    have hφ_zero : ∀ g : varjuGammaBar 1, φ g = 0 := by
      intro g
      have hsum : ∑ x : varjuGammaBar 1, φ x = φ g := by
        rw [Finset.sum_eq_single g]
        · intro b _ hb; exact absurd (Subsingleton.elim b g) hb
        · intro hg; exact absurd (Finset.mem_univ g) hg
      linarith
    have havg_zero : ∀ g : varjuGammaBar 1,
        cayleyAvg (insert 1 (varjuCayleySet 1)) φ g = 0 := by
      intro g; simp [cayleyAvg, hφ_zero]
    simp [havg_zero, hφ_zero]
  · have hq3 : 3 ≤ q := by
      have hq_ne0 : q ≠ 0 := NeZero.ne q
      rcases hq_odd with ⟨k, hk⟩
      omega
    have h1_not : (1 : varjuGammaBar q) ∉ varjuCayleySet q :=
      one_not_mem_varjuCayleySet_of_odd q hq_odd hq3
    let K : ℕ := 72 + 768 ^ 8
    have hgen : ∀ x : varjuGammaBar q, inVarjuGamma12Prod q K x := fun x ↦
      inVarjuAk_to_inVarjuGamma12Prod_of_odd hq_odd K x
        (lemma_A_4_generation q (Nat.pos_of_ne_zero (NeZero.ne q)) x.val x.prop)
    have hsg := th_sg_l2_gap q K (by omega) hgen c₁ c₂ hc₁ hc₂ hgap₁ hgap₂ φ hφ0
    have hsg' : c_gap * ∑ g : varjuGammaBar q, φ g ^ 2 ≤
        ∑ g : varjuGammaBar q, φ g ^ 2 -
          ∑ g : varjuGammaBar q, cayleyAvg (varjuCayleySet q) φ g * φ g := by
      have hinner_eq :
          (∑ s ∈ varjuCayleySet q, ∑ g : varjuGammaBar q, φ (s * g) * φ g) /
            ((varjuCayleySet q).card : ℝ) =
          ∑ g : varjuGammaBar q, cayleyAvg (varjuCayleySet q) φ g * φ g := by
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        dsimp only [cayleyAvg]
        rw [← Finset.sum_mul, div_mul_eq_mul_div]
      rw [← hinner_eq]
      exact hsg
    have hc_nn : 0 ≤ c_gap := by dsimp only [c_gap]; positivity
    exact cayleyAvg_insert_one_l2_contraction (varjuCayleySet q) h1_not
      (varjuCayleySet_nonempty q) (varjuCayleySet_card_le q) c_gap hc_nn φ hsg'

end Papers.arxiv_1205_4416
