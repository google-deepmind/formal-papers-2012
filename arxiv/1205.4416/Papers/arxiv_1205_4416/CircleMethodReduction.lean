/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.CongruenceAndAdmissible
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Setup and Reductions to the Circle Method (Section 1 & Section 3)

Formalizes:
- **Conjecture 1.1** (`LocalGlobalConjecture`): the Local-Global Conjecture for primitive
  integral Apollonian gaskets,
- **Theorem 1.2** (`MainTheoremStatement`): quantitative density-one local-to-global bound
  with power savings $O(N^{1-\eta})$,
- **Theorem 3.2 $\implies$ Theorem 3.1** (`thm_3_1_of_thm_3_2`): Markov / $L^2$ reduction from
  the major/minor-arc decomposition $\mathcal{R}_N^U = \mathcal{M}_N^U + \mathcal{E}_N^U$,
- **Theorem 3.1 $\implies$ Theorem 1.2** (`thm_1_2_of_thm_3_1`): $\ell^1$ Möbius-truncation
  transfer from $\mathcal{R}_N^U$ to $\mathcal{R}_N$.
-/

public section

namespace Papers.arxiv_1205_4416

/-- **Conjecture 1.1 (Local-Global Conjecture)** for a bounded primitive integral Apollonian
gasket with root quadruple $v_0$ ($v_0(0) < 0 < v_0(1), v_0(2), v_0(3)$): every sufficiently
large admissible integer is a curvature in the gasket. -/
@[expose] def LocalGlobalConjecture (v₀ : Fin 4 → ℤ) : Prop :=
  descartesForm v₀ = 0 →
  Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) = 1 →
  v₀ 0 < 0 → 0 < v₀ 1 → 0 < v₀ 2 → 0 < v₀ 3 →
  ∃ N₀ : ℤ, ∀ n : ℤ, N₀ ≤ n → n ∈ admissibleCurvatures v₀ → n ∈ gasketCurvatures v₀

/-- **Theorem 1.2 (Main Theorem)** statement for a bounded primitive integral Apollonian gasket
with root quadruple $v_0$ ($v_0(0) < 0 < v_0(1), v_0(2), v_0(3)$): the number of admissible
integers in $[1, N]$ missing from $\mathcal{B}_{\mathcal{G}}$ is $O(N^{1-\eta})$ for some
$\eta > 0$. -/
@[expose] def MainTheoremStatement (v₀ : Fin 4 → ℤ) : Prop :=
  descartesForm v₀ = 0 →
  Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) = 1 →
  v₀ 0 < 0 → 0 < v₀ 1 → 0 < v₀ 2 → 0 < v₀ 3 →
  ∃ (η C : ℝ), 0 < η ∧ 0 < C ∧
    ∀ N : ℕ, 1 ≤ N →
      open scoped Classical in
      (((Finset.Icc 1 N).filter (fun n : ℕ ↦
        (n : ℤ) ∈ admissibleCurvatures v₀ ∧ (n : ℤ) ∉ gasketCurvatures v₀)).card : ℝ) ≤
        C * (N : ℝ) ^ (1 - η)

private lemma card_mul_le_sum_range {S : Finset ℕ} {N : ℕ} {f : ℕ → ℝ} {c : ℝ}
    (hsub : S ⊆ Finset.range N) (hpt : ∀ n ∈ S, c ≤ f n) (hf_nn : ∀ n, 0 ≤ f n) :
    (S.card : ℝ) * c ≤ ∑ n ∈ Finset.range N, f n := by
  calc (S.card : ℝ) * c
      = ∑ _n ∈ S, c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ S, f n := Finset.sum_le_sum hpt
    _ ≤ ∑ n ∈ Finset.range N, f n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ ↦ hf_nn n)

/-- **Theorem 3.2 $\implies$ Theorem 3.1** (`thm:CircMeth` $\implies$ `thm:RNU`):
Given $\mathcal{R}_N^U = \mathcal{M}_N^U + \mathcal{E}_N^U$ with major-arc lower bound
$\mathcal{M}_N^U(n) \ge c_1 \mathfrak{S}(n) T^{\delta-1}$ outside an exceptional set $E_1$,
singular series lower bound $\mathfrak{S}(n) \ge c_2 N^{-\varepsilon}$, and minor-arc $L^2$
bound $\sum_{n < N} |\mathcal{E}_N^U(n)|^2 \le C_3 N T^{2(\delta-1)} N^{-\eta}$, the set of
admissible $n \in (N/2, N) \setminus E_1$ with $\mathcal{R}_N^U(n) < \frac{1}{2} \mathcal{M}_N^U(n)$
has cardinality at most $\frac{4 C_3}{(c_1 c_2)^2} N^{1 - \eta + 2\varepsilon}$. -/
theorem thm_3_1_of_thm_3_2
    (N : ℕ) (hN : 1 ≤ N) (T δ η ε c₁ c₂ C₃ : ℝ)
    (hT : 0 < T) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (_hC₃ : 0 ≤ C₃)
    (R_N_U M_N_U E_N_U singSeries : ℕ → ℝ)
    (hdecomp : ∀ n, R_N_U n = M_N_U n + E_N_U n)
    (adm : Finset ℕ) (hadm_lt : ∀ n ∈ adm, n < N)
    (hM_lb : ∀ n ∈ adm, c₁ * singSeries n * T ^ (δ - 1) ≤ M_N_U n)
    (hsing_lb : ∀ n ∈ adm, c₂ * (N : ℝ) ^ (-ε) ≤ singSeries n)
    (hE_l2 : ∑ n ∈ Finset.range N, (E_N_U n) ^ 2 ≤
      C₃ * (N : ℝ) * T ^ (2 * (δ - 1)) * (N : ℝ) ^ (-η)) :
    let Z := adm.filter (fun n ↦ R_N_U n < (1 / 2 : ℝ) * M_N_U n)
    (Z.card : ℝ) ≤ (4 * C₃ / (c₁ * c₂) ^ 2) * (N : ℝ) ^ (1 - η + 2 * ε) := by
  intro Z
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hT_pow_pos : 0 < T ^ (δ - 1) := Real.rpow_pos_of_pos hT _
  have hN_eps_pos : 0 < (N : ℝ) ^ (-ε) := Real.rpow_pos_of_pos hN_pos _
  have hdenom_pos : 0 < ((c₁ * c₂ * (N : ℝ) ^ (-ε) * T ^ (δ - 1)) / 2) ^ 2 := by positivity
  have hZ_pt : ∀ n ∈ Z,
      ((c₁ * c₂ * (N : ℝ) ^ (-ε) * T ^ (δ - 1)) / 2) ^ 2 ≤ (E_N_U n) ^ 2 := by
    intro n hn
    obtain ⟨hn_adm, hlt⟩ := Finset.mem_filter.mp hn
    have hM := hM_lb n hn_adm
    have hS := hsing_lb n hn_adm
    have hc₁S : c₁ * (c₂ * (N : ℝ) ^ (-ε)) * T ^ (δ - 1) ≤ M_N_U n := by
      have h1 : c₁ * (c₂ * (N : ℝ) ^ (-ε)) ≤ c₁ * singSeries n :=
        mul_le_mul_of_nonneg_left hS hc₁.le
      exact (mul_le_mul_of_nonneg_right h1 hT_pow_pos.le).trans hM
    have hE_neg : E_N_U n < -(1 / 2 : ℝ) * M_N_U n := by
      have hd := hdecomp n
      linarith
    have hM_half : (c₁ * c₂ * (N : ℝ) ^ (-ε) * T ^ (δ - 1)) / 2 ≤ -E_N_U n := by
      linarith
    have hpos_lhs : 0 ≤ (c₁ * c₂ * (N : ℝ) ^ (-ε) * T ^ (δ - 1)) / 2 := by positivity
    calc ((c₁ * c₂ * (N : ℝ) ^ (-ε) * T ^ (δ - 1)) / 2) ^ 2
        ≤ (-E_N_U n) ^ 2 := sq_le_sq' (by linarith) hM_half
      _ = (E_N_U n) ^ 2 := neg_sq _
  have hZ_sub : Z ⊆ Finset.range N := fun n hn ↦ by
    obtain ⟨hn_adm, _⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_range.mpr (hadm_lt n hn_adm)
  have hsum_Z : (Z.card : ℝ) * ((c₁ * c₂ * (N : ℝ) ^ (-ε) * T ^ (δ - 1)) / 2) ^ 2 ≤
      ∑ n ∈ Finset.range N, (E_N_U n) ^ 2 :=
    card_mul_le_sum_range hZ_sub hZ_pt (fun n ↦ sq_nonneg (E_N_U n))
  have hsum_le := hsum_Z.trans hE_l2
  have hpow_T : (T ^ (δ - 1)) ^ 2 = T ^ (2 * (δ - 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]; ring_nf
  have hpow_N : ((N : ℝ) ^ (-ε)) ^ 2 = (N : ℝ) ^ (-2 * ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; ring_nf
  have hpow_N_comb : (N : ℝ) * (N : ℝ) ^ (-η) / (N : ℝ) ^ (-2 * ε) =
      (N : ℝ) ^ (1 - η + 2 * ε) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hN_pos.le, neg_mul, neg_neg, mul_assoc,
      ← Real.rpow_add hN_pos]
    conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN_pos]
    congr 1
    ring
  have hmul_eq : ((c₁ * c₂ * (N : ℝ) ^ (-ε) * T ^ (δ - 1)) / 2) ^ 2 =
      ((c₁ * c₂) ^ 2 / 4) * (N : ℝ) ^ (-2 * ε) * T ^ (2 * (δ - 1)) := by
    calc ((c₁ * c₂ * (N : ℝ) ^ (-ε) * T ^ (δ - 1)) / 2) ^ 2
        = ((c₁ * c₂) ^ 2 / 4) * ((N : ℝ) ^ (-ε)) ^ 2 * (T ^ (δ - 1)) ^ 2 := by ring
      _ = ((c₁ * c₂) ^ 2 / 4) * (N : ℝ) ^ (-2 * ε) * T ^ (2 * (δ - 1)) := by
          rw [hpow_N, hpow_T]
  rw [← le_div_iff₀ hdenom_pos] at hsum_le
  calc (Z.card : ℝ)
      ≤ (C₃ * (N : ℝ) * T ^ (2 * (δ - 1)) * (N : ℝ) ^ (-η)) /
          (((c₁ * c₂ * (N : ℝ) ^ (-ε) * T ^ (δ - 1)) / 2) ^ 2) := hsum_le
    _ = (4 * C₃ / (c₁ * c₂) ^ 2) * ((N : ℝ) * (N : ℝ) ^ (-η) / (N : ℝ) ^ (-2 * ε)) := by
        rw [hmul_eq]
        have hT2_ne : T ^ (2 * (δ - 1)) ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
        have hN2_ne : (N : ℝ) ^ (-2 * ε) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
        have hc_ne : (c₁ * c₂) ^ 2 ≠ 0 := by positivity
        field_simp
    _ = (4 * C₃ / (c₁ * c₂) ^ 2) * (N : ℝ) ^ (1 - η + 2 * ε) := by rw [hpow_N_comb]

/-- **Theorem 3.1 $\implies$ Theorem 1.2** (`thm:RNU` $\implies$ `thm:Main`, eq. (3.10)):
Given the $\ell^1$ Möbius-truncation bound
$\sum_{n < N} |\mathcal{R}_N(n) - \mathcal{R}_N^U(n)| \le C_2 T^\delta X^2 / U$
and Theorem 3.1's lower bound
$\mathcal{R}_N^U(n) \ge c_1 c_2 N^{-\varepsilon} T^{\delta - 1}$ on $W \subseteq \mathrm{adm}$,
the set $Z = \{ n \in \mathrm{adm} \mid \mathcal{R}_N(n) = 0 \}$ has cardinality at most
$|(adm \setminus W)| + \frac{C_2}{c_1 c_2} \frac{T X^2}{U} N^\varepsilon$. -/
theorem thm_1_2_of_thm_3_1
    (N : ℕ) (hN : 1 ≤ N) (T X U δ ε c₁ c₂ C₂ : ℝ)
    (hT : 0 < T) (hU : 0 < U) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (R_N R_N_U : ℕ → ℝ) (adm W : Finset ℕ) (hW_sub : W ⊆ adm)
    (hadm_lt : ∀ n ∈ adm, n < N)
    (hRNU_lb : ∀ n ∈ W, c₁ * c₂ * (N : ℝ) ^ (-ε) * T ^ (δ - 1) ≤ R_N_U n)
    (hL1 : ∑ n ∈ Finset.range N, |R_N n - R_N_U n| ≤ C₂ * T ^ δ * X ^ 2 / U) :
    let Z := adm.filter (fun n ↦ R_N n = 0)
    (Z.card : ℝ) ≤ ((adm \ W).card : ℝ) +
      (C₂ / (c₁ * c₂)) * ((T * X ^ 2) / U) * (N : ℝ) ^ ε := by
  intro Z
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hT_pow_pos : 0 < T ^ (δ - 1) := Real.rpow_pos_of_pos hT _
  have hN_eps_pos : 0 < (N : ℝ) ^ (-ε) := Real.rpow_pos_of_pos hN_pos _
  have hstep_pos : 0 < c₁ * c₂ * (N : ℝ) ^ (-ε) * T ^ (δ - 1) := by positivity
  have hZW : Z = (Z \ W) ∪ (Z ∩ W) := (Finset.sdiff_union_inter Z W).symm
  have hdisj : Disjoint (Z \ W) (Z ∩ W) := Finset.disjoint_sdiff_inter Z W
  have hcard_split : (Z.card : ℝ) = ((Z \ W).card : ℝ) + ((Z ∩ W).card : ℝ) := by
    nth_rw 1 [hZW]
    rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  have hZW_c : (Z \ W).card ≤ (adm \ W).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) Finset.Subset.rfl)
  have hZW_sub : Z ∩ W ⊆ Finset.range N := fun n hn ↦ by
    obtain ⟨_, hnW⟩ := Finset.mem_inter.mp hn
    exact Finset.mem_range.mpr (hadm_lt n (hW_sub hnW))
  have hZW_pt : ∀ n ∈ Z ∩ W,
      c₁ * c₂ * (N : ℝ) ^ (-ε) * T ^ (δ - 1) ≤ |R_N n - R_N_U n| := by
    intro n hn
    obtain ⟨hnZ, hnW⟩ := Finset.mem_inter.mp hn
    obtain ⟨_, hR0⟩ := Finset.mem_filter.mp hnZ
    have hlb := hRNU_lb n hnW
    rw [hR0, zero_sub, abs_neg]
    exact hlb.trans (le_abs_self _)
  have hZW_sum : ((Z ∩ W).card : ℝ) * (c₁ * c₂ * (N : ℝ) ^ (-ε) * T ^ (δ - 1)) ≤
      C₂ * T ^ δ * X ^ 2 / U :=
    (card_mul_le_sum_range hZW_sub hZW_pt (fun n ↦ abs_nonneg (R_N n - R_N_U n))).trans hL1
  have hZW_card : ((Z ∩ W).card : ℝ) ≤ (C₂ / (c₁ * c₂)) * ((T * X ^ 2) / U) * (N : ℝ) ^ ε := by
    rw [← le_div_iff₀ hstep_pos] at hZW_sum
    have hT_split : T ^ δ / T ^ (δ - 1) = T := by
      have h1 : T ^ δ = T ^ (δ - 1) * T := by
        calc T ^ δ = T ^ ((δ - 1) + 1) := by ring_nf
          _ = T ^ (δ - 1) * T ^ (1 : ℝ) := Real.rpow_add hT _ _
          _ = T ^ (δ - 1) * T := by simp
      rw [h1, mul_div_cancel_left₀ _ hT_pow_pos.ne']
    have hN_inv : ((N : ℝ) ^ (-ε))⁻¹ = (N : ℝ) ^ ε := by
      rw [← Real.rpow_neg hN_pos.le, neg_neg]
    calc ((Z ∩ W).card : ℝ)
        ≤ (C₂ * T ^ δ * X ^ 2 / U) / (c₁ * c₂ * (N : ℝ) ^ (-ε) * T ^ (δ - 1)) := hZW_sum
      _ = (C₂ / (c₁ * c₂)) * ((T ^ δ / T ^ (δ - 1)) * X ^ 2 / U) * ((N : ℝ) ^ (-ε))⁻¹ := by
          have hc_ne : c₁ * c₂ ≠ 0 := by positivity
          have hT1_ne : T ^ (δ - 1) ≠ 0 := hT_pow_pos.ne'
          have hN1_ne : (N : ℝ) ^ (-ε) ≠ 0 := hN_eps_pos.ne'
          field_simp
      _ = (C₂ / (c₁ * c₂)) * ((T * X ^ 2) / U) * (N : ℝ) ^ ε := by
          rw [hT_split, hN_inv]
  have hZW_real : ((Z \ W).card : ℝ) ≤ ((adm \ W).card : ℝ) := by exact_mod_cast hZW_c
  linarith

end Papers.arxiv_1205_4416
