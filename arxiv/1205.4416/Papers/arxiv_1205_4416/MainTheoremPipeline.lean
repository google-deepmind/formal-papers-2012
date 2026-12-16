/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.CircleMethodReduction
public import Papers.arxiv_1205_4416.DispersionAssembly
public import Papers.arxiv_1205_4416.FourierCircleMethod
public import Papers.arxiv_1205_4416.InfiniteVolumeCounting
public import Papers.arxiv_1205_4416.MinorArcDispersion
public import Papers.arxiv_1205_4416.Section4Counting
public import Papers.arxiv_1205_4416.SingularSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Circle-Method Pipeline to Theorem 1.2

Connects the Section 4 two-scale congruence counting lemma (`lemma_4_3_small_q`, `lem:spec3`),
the Section 6 major-arc lower bound (`thm_6_1_major_arc_lower`, `thm:cMNis`) and exceptional-set
transfer (`thm_6_2_exceptional_set`, `thm:cMNtoMNU`), the Sections 7–9 minor-arc dyadic $L^2$
assembly (`minorArc_dyadic_assembly`), and the Section 3 Markov / Möbius reductions
(`thm_3_1_of_thm_3_2`, `thm_1_2_of_thm_3_1`) into a single unified Theorem 1.2 pipeline
`thm_1_2_circle_method_pipeline`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset

/-- **Lemma 4.3 (`lem:spec3`, small-$q$ regime, `Apoll19.tex:1822`)**:
Given a two-scale factorization $\gamma = \gamma_1 \gamma_2$ with $\gamma_1 \in F_1$,
$|F_1| \le C_1 T_1^\delta$, at most $C_2 q$ cosets $\gamma_2' \in G_0(q)$ satisfying
$\langle e_1, \gamma_1 \gamma_2' v_0 \rangle \equiv r \pmod q$, and the `lem:spec0` coset
count bound $\le C_0 T_2^\delta / q^2 + C_{\mathrm{err}} T_2^{\Theta_0}$ on each coset, the
total congruence-restricted count is at most
$$
C_1 C_2 \left(\frac{C_0}{q} T_1^\delta T_2^\delta +
  C_{\mathrm{err}} q T_1^\delta T_2^{\Theta_0}\right).
$$ -/
theorem lemma_4_3_small_q {Γ₁ Γ₀ : Type*}
    (F₁ : Finset Γ₁) (G₀ : Finset Γ₀)
    (satisfies : Γ₁ → Γ₀ → Prop) [∀ g₁, DecidablePred (satisfies g₁)]
    (cosetCount : Γ₁ → Γ₀ → ℝ)
    (q T₁ T₂ δ Θ₀ C₀ C₁ C₂ C_err : ℝ)
    (hq : 0 < q) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (hCerr : 0 ≤ C_err)
    (hF₁ : (F₁.card : ℝ) ≤ C₁ * T₁ ^ δ)
    (hcosets : ∀ g₁ ∈ F₁, ((G₀.filter (satisfies g₁)).card : ℝ) ≤ C₂ * q)
    (hspec0 : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁),
      cosetCount g₁ g₂ ≤ C₀ * T₂ ^ δ / q ^ 2 + C_err * T₂ ^ Θ₀) :
    ∑ g₁ ∈ F₁, ∑ g₂ ∈ G₀.filter (satisfies g₁), cosetCount g₁ g₂ ≤
      C₁ * C₂ * (C₀ / q * (T₁ ^ δ * T₂ ^ δ) + C_err * q * (T₁ ^ δ * T₂ ^ Θ₀)) := by
  have hB_nonneg : 0 ≤ C₀ * T₂ ^ δ / q ^ 2 + C_err * T₂ ^ Θ₀ := by positivity
  have hinner : ∀ g₁ ∈ F₁,
      ∑ g₂ ∈ G₀.filter (satisfies g₁), cosetCount g₁ g₂ ≤
        C₂ * q * (C₀ * T₂ ^ δ / q ^ 2 + C_err * T₂ ^ Θ₀) := by
    intro g₁ hg₁
    calc ∑ g₂ ∈ G₀.filter (satisfies g₁), cosetCount g₁ g₂
        ≤ ∑ _g₂ ∈ G₀.filter (satisfies g₁), (C₀ * T₂ ^ δ / q ^ 2 + C_err * T₂ ^ Θ₀) :=
          Finset.sum_le_sum (fun g₂ hg₂ ↦ hspec0 g₁ hg₁ g₂ hg₂)
      _ = ((G₀.filter (satisfies g₁)).card : ℝ) * (C₀ * T₂ ^ δ / q ^ 2 + C_err * T₂ ^ Θ₀) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C₂ * q) * (C₀ * T₂ ^ δ / q ^ 2 + C_err * T₂ ^ Θ₀) := by
          gcongr
          exact hcosets g₁ hg₁
  have houter : ∑ g₁ ∈ F₁, ∑ g₂ ∈ G₀.filter (satisfies g₁), cosetCount g₁ g₂ ≤
      (C₁ * T₁ ^ δ) * (C₂ * q * (C₀ * T₂ ^ δ / q ^ 2 + C_err * T₂ ^ Θ₀)) := by
    calc ∑ g₁ ∈ F₁, ∑ g₂ ∈ G₀.filter (satisfies g₁), cosetCount g₁ g₂
        ≤ ∑ _g₁ ∈ F₁, C₂ * q * (C₀ * T₂ ^ δ / q ^ 2 + C_err * T₂ ^ Θ₀) :=
          Finset.sum_le_sum hinner
      _ = (F₁.card : ℝ) * (C₂ * q * (C₀ * T₂ ^ δ / q ^ 2 + C_err * T₂ ^ Θ₀)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C₁ * T₁ ^ δ) * (C₂ * q * (C₀ * T₂ ^ δ / q ^ 2 + C_err * T₂ ^ Θ₀)) := by
          gcongr
  have heq : (C₁ * T₁ ^ δ) * (C₂ * q * (C₀ * T₂ ^ δ / q ^ 2 + C_err * T₂ ^ Θ₀)) =
      C₁ * C₂ * (C₀ / q * (T₁ ^ δ * T₂ ^ δ) + C_err * q * (T₁ ^ δ * T₂ ^ Θ₀)) := by
    field_simp [hq.ne']
  linarith [houter, heq]

/-- **Lemma 4.3 (`lem:spec3`, large-$q$ regime, `Apoll19.tex:1905-1960`)**:
When $q > 120 T_1^4$ and $\gcd(v_0, q) = 1$, `claim_wStar` lifts the modular condition
$\langle \gamma, v \rangle \equiv r \pmod q$ on $S$ to an exact equality
$\langle \gamma, v_* \rangle = z_*$ ($v_* \neq 0$), which reduces modulo any auxiliary modulus
$q_0 > 0$ to $\langle \gamma, v_* \rangle \equiv z_* \pmod{q_0}$. Combined with `lem:spec0`
at modulus $q_0$, this yields
$$|S| \le C_2 q_0 \left(\frac{C_0 T_1^\delta}{q_0^2} + C_{\mathrm{err}} T_1^{\Theta_0}\right).$$ -/
theorem lemma_4_3_large_q {Γ₀ : Type*}
    (S : Finset (Fin 4 → ℤ)) (v : Fin 4 → ℤ) (r : ℤ) (q T₁ : ℕ)
    (hT₁ : 1 ≤ T₁) (hq : 120 * T₁ ^ 4 < q) (hcop : IsCoprime (v 0) (q : ℤ))
    (hbound : ∀ γ ∈ S, ∀ j : Fin 4, (γ j).natAbs ≤ T₁)
    (hcong : ∀ γ ∈ S, (∑ j : Fin 4, γ j * v j) ≡ r [ZMOD q])
    (G₀ : (Fin 4 → ℤ) → ℤ → ℕ → Finset Γ₀)
    (cosetCount : (Fin 4 → ℤ) → ℤ → ℕ → Γ₀ → ℝ)
    (q₀ : ℕ) (hq₀ : 0 < q₀) (δ Θ₀ C₀ C₂ C_err : ℝ)
    (hC₀ : 0 ≤ C₀) (hCerr : 0 ≤ C_err)
    (hcover : ∀ vStar : Fin 4 → ℤ, vStar ≠ 0 → ∀ zStar : ℤ,
      (∀ γ ∈ S, (∑ j : Fin 4, γ j * vStar j) ≡ zStar [ZMOD q₀]) →
      (S.card : ℝ) ≤ ∑ g₀ ∈ G₀ vStar zStar q₀, cosetCount vStar zStar q₀ g₀)
    (hcosets : ∀ vStar : Fin 4 → ℤ, vStar ≠ 0 → ∀ zStar : ℤ,
      ((G₀ vStar zStar q₀).card : ℝ) ≤ C₂ * (q₀ : ℝ))
    (hspec0 : ∀ vStar : Fin 4 → ℤ, vStar ≠ 0 → ∀ zStar : ℤ,
      ∀ g₀ ∈ G₀ vStar zStar q₀,
        cosetCount vStar zStar q₀ g₀ ≤
          C₀ * (T₁ : ℝ) ^ δ / (q₀ : ℝ) ^ 2 + C_err * (T₁ : ℝ) ^ Θ₀) :
    (S.card : ℝ) ≤
      C₂ * (q₀ : ℝ) * (C₀ * (T₁ : ℝ) ^ δ / (q₀ : ℝ) ^ 2 + C_err * (T₁ : ℝ) ^ Θ₀) := by
  obtain ⟨vStar, hvStar, zStar, hzStar⟩ := claim_wStar S v r q T₁ hT₁ hq hcop hbound hcong
  have hmod : ∀ γ ∈ S, (∑ j : Fin 4, γ j * vStar j) ≡ zStar [ZMOD q₀] := by
    intro γ hγ
    rw [hzStar γ hγ]
  have hcov := hcover vStar hvStar zStar hmod
  have hT₁_pos : (0 : ℝ) < (T₁ : ℝ) := Nat.cast_pos.mpr hT₁
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀
  have hB_nonneg : 0 ≤ C₀ * (T₁ : ℝ) ^ δ / (q₀ : ℝ) ^ 2 + C_err * (T₁ : ℝ) ^ Θ₀ := by positivity
  calc (S.card : ℝ)
      ≤ ∑ g₀ ∈ G₀ vStar zStar q₀, cosetCount vStar zStar q₀ g₀ := hcov
    _ ≤ ∑ _g₀ ∈ G₀ vStar zStar q₀,
          (C₀ * (T₁ : ℝ) ^ δ / (q₀ : ℝ) ^ 2 + C_err * (T₁ : ℝ) ^ Θ₀) :=
        Finset.sum_le_sum (hspec0 vStar hvStar zStar)
    _ = ((G₀ vStar zStar q₀).card : ℝ) *
          (C₀ * (T₁ : ℝ) ^ δ / (q₀ : ℝ) ^ 2 + C_err * (T₁ : ℝ) ^ Θ₀) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C₂ * (q₀ : ℝ)) *
          (C₀ * (T₁ : ℝ) ^ δ / (q₀ : ℝ) ^ 2 + C_err * (T₁ : ℝ) ^ Θ₀) := by
        gcongr
        exact hcosets vStar hvStar zStar

/-- **End-to-End Circle-Method Pipeline to Theorem 1.2** (`Apoll19.tex:166,1077,1168,3456,3539`):
Composes the Section 6 major-arc lower bound (`thm_6_1_major_arc_lower`), the exceptional-set
transfer (`thm_6_2_exceptional_set`), the Sections 7–9 minor-arc dyadic $L^2$ assembly
(`minorArc_dyadic_assembly`), and the Section 3 Markov / Möbius reductions
(`thm_3_1_of_thm_3_2`, `thm_1_2_of_thm_3_1`) to bound the cardinality of admissible
curvatures $n \in \mathrm{adm}$ with $\mathcal{R}_N(n) = 0$. -/
theorem thm_1_2_circle_method_pipeline
    (N : ℕ) (hN : 1 ≤ N) (T X U δ ε η c₁ c₂ C₂ C₃ : ℝ)
    (hT : 0 < T) (hU : 0 < U) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hC₃ : 0 ≤ C₃)
    (R_N R_N_U M_N M_N_U E_N_U singSeries : ℕ → ℝ)
    (adm : Finset ℕ) (hadm_lt : ∀ n ∈ adm, n < N)
    (hdecomp : ∀ n, R_N_U n = M_N_U n + E_N_U n)
    (hsing : ∀ n ∈ adm, c₂ * (N : ℝ) ^ (-ε) ≤ singSeries n)
    (hM_lb : ∀ n ∈ adm, 2 * c₁ * singSeries n * T ^ (δ - 1) ≤ M_N n)
    (hM_l1 : ∑ n ∈ adm, |M_N n - M_N_U n| ≤ C₂ * T ^ δ * X ^ 2 / U)
    (hE_l2 : ∑ n ∈ Finset.range N, (E_N_U n) ^ 2 ≤
      C₃ * (N : ℝ) * T ^ (2 * (δ - 1)) * (N : ℝ) ^ (-η))
    (hRN_l1 : ∑ n ∈ Finset.range N, |R_N n - R_N_U n| ≤ C₂ * T ^ δ * X ^ 2 / U) :
    let L_min : ℝ := 2 * c₁ * (c₂ * (N : ℝ) ^ (-ε)) * T ^ (δ - 1)
    let Z := adm.filter (fun n ↦ R_N n = 0)
    (Z.card : ℝ) ≤
      2 * (C₂ * T ^ δ * X ^ 2 / U) / L_min +
      (4 * C₃ / (c₁ * c₂) ^ 2) * (N : ℝ) ^ (1 - η + 2 * ε) +
      (C₂ / ((c₁ / 2) * c₂)) * ((T * X ^ 2) / U) * (N : ℝ) ^ ε := by
  intro L_min Z
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hL_min_pos : 0 < L_min := by
    dsimp [L_min]
    have h1 : 0 < (N : ℝ) ^ (-ε) := Real.rpow_pos_of_pos hN_pos _
    have h2 : 0 < T ^ (δ - 1) := Real.rpow_pos_of_pos hT _
    positivity
  have hM_min : ∀ n ∈ adm, L_min ≤ M_N n := by
    intro n hn
    have h1 : L_min ≤ 2 * c₁ * singSeries n * T ^ (δ - 1) := by
      dsimp [L_min]
      have hs := hsing n hn
      have h2 : 0 ≤ T ^ (δ - 1) := (Real.rpow_pos_of_pos hT _).le
      gcongr
    exact h1.trans (hM_lb n hn)
  let W₁ := adm.filter (fun n ↦ (1 / 2 : ℝ) * L_min ≤ M_N_U n)
  let W₂ := W₁.filter (fun n ↦ (1 / 2 : ℝ) * M_N_U n ≤ R_N_U n)
  have hW₁_sub : W₁ ⊆ adm := Finset.filter_subset _ _
  have hW₂_sub : W₂ ⊆ adm := (Finset.filter_subset _ _).trans hW₁_sub
  have h_exc1 := thm_6_2_exceptional_set adm M_N M_N_U L_min (C₂ * T ^ δ * X ^ 2 / U)
    hL_min_pos hM_min hM_l1
  have h_sdiff1 : (adm \ W₁).card ≤ (adm.filter (fun n ↦ M_N_U n < (1 / 2 : ℝ) * L_min)).card := by
    refine Finset.card_le_card fun n hn ↦ ?_
    rw [Finset.mem_sdiff] at hn
    rw [Finset.mem_filter]
    refine ⟨hn.1, lt_of_not_ge fun hle ↦ hn.2 (Finset.mem_filter.mpr ⟨hn.1, hle⟩)⟩
  have h_exc1' : ((adm \ W₁).card : ℝ) ≤ 2 * (C₂ * T ^ δ * X ^ 2 / U) / L_min :=
    (Nat.cast_le.mpr h_sdiff1).trans h_exc1
  have hM_U_lb : ∀ n ∈ W₁, c₁ * (c₂ * (N : ℝ) ^ (-ε)) * T ^ (δ - 1) ≤ M_N_U n := by
    intro n hn
    have hmem := (Finset.mem_filter.mp hn).2
    dsimp [L_min] at hmem
    linarith
  have h_3_1 := thm_3_1_of_thm_3_2 N hN T δ η ε c₁ c₂ C₃ hT hc₁ hc₂ hC₃
    R_N_U M_N_U E_N_U (fun _ ↦ c₂ * (N : ℝ) ^ (-ε)) hdecomp W₁
    (fun n hn ↦ hadm_lt n (hW₁_sub hn)) hM_U_lb (fun _ _ ↦ le_rfl) hE_l2
  have h_sdiff2 : (W₁ \ W₂).card ≤
      (W₁.filter (fun n ↦ R_N_U n < (1 / 2 : ℝ) * M_N_U n)).card := by
    refine Finset.card_le_card fun n hn ↦ ?_
    rw [Finset.mem_sdiff] at hn
    rw [Finset.mem_filter]
    refine ⟨hn.1, lt_of_not_ge fun hle ↦ hn.2 (Finset.mem_filter.mpr ⟨hn.1, hle⟩)⟩
  have h_exc2 : ((W₁ \ W₂).card : ℝ) ≤
      (4 * C₃ / (c₁ * c₂) ^ 2) * (N : ℝ) ^ (1 - η + 2 * ε) :=
    (Nat.cast_le.mpr h_sdiff2).trans h_3_1
  have h_RNU_lb : ∀ n ∈ W₂, (c₁ / 2) * c₂ * (N : ℝ) ^ (-ε) * T ^ (δ - 1) ≤ R_N_U n := by
    intro n hn
    have h2 := (Finset.mem_filter.mp hn).2
    have h1 := hM_U_lb n ((Finset.mem_filter.mp hn).1)
    linarith
  have h_1_2 := thm_1_2_of_thm_3_1 N hN T X U δ ε (c₁ / 2) c₂ C₂ hT hU (by linarith) hc₂
    R_N R_N_U adm W₂ hW₂_sub hadm_lt h_RNU_lb hRN_l1
  have h_union : adm \ W₂ ⊆ (adm \ W₁) ∪ (W₁ \ W₂) := by
    intro n hn
    rw [Finset.mem_sdiff] at hn
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
    by_cases h1 : n ∈ W₁
    · right; exact ⟨h1, hn.2⟩
    · left; exact ⟨hn.1, h1⟩
  have h_card_union : ((adm \ W₂).card : ℝ) ≤
      ((adm \ W₁).card : ℝ) + ((W₁ \ W₂).card : ℝ) := by
    have hle := (Finset.card_le_card h_union).trans (Finset.card_union_le _ _)
    exact_mod_cast hle
  linarith [h_1_2, h_card_union, h_exc1', h_exc2]

/-- Dyadic interval summation: if a predicate $P$ holds on at most $C M^{1-\eta}$ elements of
$(M/2, M]$ for every $M \ge 1$ (with $0 < \eta < 1$), then it holds on at most
$\frac{C}{1 - 2^{-(1-\eta)}} N^{1-\eta}$ elements of $[1, N]$ for all $N \ge 1$. -/
theorem dyadic_Icc_bound (P : ℕ → Prop) [DecidablePred P] (C η : ℝ)
    (hC : 0 < C) (hη1 : η < 1)
    (hdy : ∀ M : ℕ, 1 ≤ M →
      (((Finset.Ioc (M / 2) M).filter P).card : ℝ) ≤ C * (M : ℝ) ^ (1 - η)) :
    ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N).filter P).card : ℝ) ≤
        (C / (1 - (1 / 2 : ℝ) ^ (1 - η))) * (N : ℝ) ^ (1 - η) := by
  have hexp_pos : 0 < 1 - η := sub_pos.mpr hη1
  have hr_lt : (1 / 2 : ℝ) ^ (1 - η) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hexp_pos
  have hdenom_pos : 0 < 1 - (1 / 2 : ℝ) ^ (1 - η) := sub_pos.mpr hr_lt
  let C' : ℝ := C / (1 - (1 / 2 : ℝ) ^ (1 - η))
  have hC'_pos : 0 < C' := div_pos hC hdenom_pos
  intro N hN
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hN1 : N / 2 = 0
    · have hN_eq : N = 1 := by omega
      subst hN_eq
      have hsub : Finset.Icc 1 1 = Finset.Ioc (1 / 2) 1 := by ext x; simp
      rw [hsub]
      have h1 := hdy 1 (by omega)
      have hC_le : C ≤ C' := by
        dsimp [C']
        rw [le_div_iff₀ hdenom_pos]
        have hr_nonneg : 0 ≤ (1 / 2 : ℝ) ^ (1 - η) := by positivity
        nlinarith
      calc (((Finset.Ioc (1 / 2) 1).filter P).card : ℝ)
          ≤ C * ((1 : ℕ) : ℝ) ^ (1 - η) := h1
        _ ≤ C' * ((1 : ℕ) : ℝ) ^ (1 - η) := by gcongr
    · have hhalf_ge : 1 ≤ N / 2 := Nat.pos_of_ne_zero hN1
      have hhalf_lt : N / 2 < N := Nat.div_lt_self hN (by decide)
      have hsplit : Finset.Icc 1 N = Finset.Icc 1 (N / 2) ∪ Finset.Ioc (N / 2) N := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
        omega
      have hcard_split :
          (((Finset.Icc 1 N).filter P).card : ℝ) ≤
            (((Finset.Icc 1 (N / 2)).filter P).card : ℝ) +
              (((Finset.Ioc (N / 2) N).filter P).card : ℝ) := by
        rw [hsplit, Finset.filter_union]
        exact_mod_cast Finset.card_union_le _ _
      have ih_half := ih (N / 2) hhalf_lt hhalf_ge
      have hdy_N := hdy N hN
      have hhalf_le_real : ((N / 2 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) := by
        have hnat : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast Nat.mul_div_le N 2
        linarith
      have hpow_half : ((N / 2 : ℕ) : ℝ) ^ (1 - η) ≤
          (1 / 2 : ℝ) ^ (1 - η) * (N : ℝ) ^ (1 - η) := by
        calc ((N / 2 : ℕ) : ℝ) ^ (1 - η)
            ≤ ((1 / 2 : ℝ) * (N : ℝ)) ^ (1 - η) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hhalf_le_real hexp_pos.le
          _ = (1 / 2 : ℝ) ^ (1 - η) * (N : ℝ) ^ (1 - η) :=
              Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
      have hC'_eq : C' * (1 / 2 : ℝ) ^ (1 - η) + C = C' := by
        dsimp [C']
        field_simp [hdenom_pos.ne']
        ring
      calc (((Finset.Icc 1 N).filter P).card : ℝ)
          ≤ (((Finset.Icc 1 (N / 2)).filter P).card : ℝ) +
              (((Finset.Ioc (N / 2) N).filter P).card : ℝ) := hcard_split
        _ ≤ C' * ((N / 2 : ℕ) : ℝ) ^ (1 - η) + C * (N : ℝ) ^ (1 - η) :=
            add_le_add ih_half hdy_N
        _ ≤ C' * ((1 / 2 : ℝ) ^ (1 - η) * (N : ℝ) ^ (1 - η)) + C * (N : ℝ) ^ (1 - η) := by
            gcongr
        _ = (C' * (1 / 2 : ℝ) ^ (1 - η) + C) * (N : ℝ) ^ (1 - η) := by ring
        _ = C' * (N : ℝ) ^ (1 - η) := by rw [hC'_eq]

/-- **Bridge from the Dyadic Circle-Method Pipeline to `MainTheoremStatement`**:
If for a primitive integral Apollonian gasket $v_0$, each dyadic range $(N/2, N]$ admits a
circle-method representation count $\mathcal{R}_N$ (`R_N n ≠ 0 → (n : ℤ) ∈ gasketCurvatures v₀`)
satisfying the dyadic bound $\le C N^{1-\eta}$ ($0 < \eta < 1$), then
`MainTheoremStatement v₀` holds unconditionally. -/
theorem mainTheorem_of_dyadic_circle_method (v₀ : Fin 4 → ℤ)
    (hMain : descartesForm v₀ = 0 →
      Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) = 1 →
      ∃ (η C : ℝ), 0 < η ∧ η < 1 ∧ 0 < C ∧
        ∀ N : ℕ, 1 ≤ N →
          open scoped Classical in
          (((Finset.Ioc (N / 2) N).filter (fun n : ℕ ↦
            (n : ℤ) ∈ admissibleCurvatures v₀ ∧ (n : ℤ) ∉ gasketCurvatures v₀)).card : ℝ) ≤
            C * (N : ℝ) ^ (1 - η)) :
    MainTheoremStatement v₀ := by
  intro hdesc hprim _ _ _ _
  obtain ⟨η, C, hη0, hη1, hC, hdy⟩ := hMain hdesc hprim
  have hr_lt : (1 / 2 : ℝ) ^ (1 - η) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hη1)
  refine ⟨η, C / (1 - (1 / 2 : ℝ) ^ (1 - η)), hη0, div_pos hC (sub_pos.mpr hr_lt), ?_⟩
  intro N hN
  classical
  exact dyadic_Icc_bound
    (fun n : ℕ ↦ (n : ℤ) ∈ admissibleCurvatures v₀ ∧ (n : ℤ) ∉ gasketCurvatures v₀)
    C η hC hη1 hdy N hN

/-- **Dyadic Power-Saving Reduction to `MainTheoremStatement`**:
If for a primitive integral Descartes-zero quadruple $v_0$, every dyadic scale $N \ge 1$
admits a circle-method decomposition $R_N^U = M_N^U + E_N^U$ with $T = N$, $X = N^\alpha$,
$U = N^\beta$ ($0 < 2\alpha < \beta$), singular-series lower bound $c_2 N^{-\varepsilon}$,
minor-arc $L^2$ saving $N^{-\eta}$ ($0 < \eta < 1$), and
$0 < \varepsilon < \min(\eta/4, (\beta - 2\alpha)/2)$, then `MainTheoremStatement v₀` holds
with explicit exponent $\eta_0 = \min(\eta - 2\varepsilon, \beta - 2\alpha - \varepsilon)$. -/
theorem dyadic_circle_method_power_saving (v₀ : Fin 4 → ℤ)
    (α β δ η ε c₁ c₂ C₂ C₃ : ℝ)
    (hη1 : η < 1)
    (hε0 : 0 < ε) (hε1 : ε < η / 4) (hε2 : ε < (β - 2 * α) / 2)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃)
    (hdata : descartesForm v₀ = 0 →
      Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) = 1 →
      ∀ N : ℕ, 1 ≤ N →
        ∃ (R_N R_N_U M_N M_N_U E_N_U singSeries : ℕ → ℝ),
          (∀ n : ℕ, R_N n ≠ 0 → (n : ℤ) ∈ gasketCurvatures v₀) ∧
          (∀ n : ℕ, R_N_U n = M_N_U n + E_N_U n) ∧
          (∀ n : ℕ, n ∈ Finset.Ioc (N / 2) N → (n : ℤ) ∈ admissibleCurvatures v₀ →
            c₂ * ((N + 1 : ℕ) : ℝ) ^ (-ε) ≤ singSeries n) ∧
          (∀ n : ℕ, n ∈ Finset.Ioc (N / 2) N → (n : ℤ) ∈ admissibleCurvatures v₀ →
            2 * c₁ * singSeries n * (N : ℝ) ^ (δ - 1) ≤ M_N n) ∧
          (open scoped Classical in
          ∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n : ℕ ↦ (n : ℤ) ∈ admissibleCurvatures v₀),
            |M_N n - M_N_U n| ≤ C₂ * (N : ℝ) ^ δ * ((N : ℝ) ^ α) ^ 2 / (N : ℝ) ^ β) ∧
          (∑ n ∈ Finset.range (N + 1), (E_N_U n) ^ 2 ≤
            C₃ * ((N + 1 : ℕ) : ℝ) * (N : ℝ) ^ (2 * (δ - 1)) * ((N + 1 : ℕ) : ℝ) ^ (-η)) ∧
          (∑ n ∈ Finset.range (N + 1), |R_N n - R_N_U n| ≤
            C₂ * (N : ℝ) ^ δ * ((N : ℝ) ^ α) ^ 2 / (N : ℝ) ^ β)) :
    MainTheoremStatement v₀ := by
  refine mainTheorem_of_dyadic_circle_method v₀ fun hdesc hprim ↦ ?_
  let η₀ : ℝ := min (η - 2 * ε) (β - 2 * α - ε)
  have hη₀_pos : 0 < η₀ := lt_min (by linarith) (by linarith)
  have hη₀_lt1 : η₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let C_tot : ℝ :=
    3 * (C₂ / (c₁ * c₂)) * (2 : ℝ) ^ ε + (4 * C₃ / (c₁ * c₂) ^ 2) * (2 : ℝ) ^ (1 - η + 2 * ε)
  have hC_tot_pos : 0 < C_tot := by
    have h1 : 0 < 3 * (C₂ / (c₁ * c₂)) * (2 : ℝ) ^ ε := by positivity
    have h2 : 0 ≤ (4 * C₃ / (c₁ * c₂) ^ 2) * (2 : ℝ) ^ (1 - η + 2 * ε) := by positivity
    linarith
  refine ⟨η₀, C_tot, hη₀_pos, hη₀_lt1, hC_tot_pos, fun N hN ↦ ?_⟩
  obtain ⟨R_N, R_N_U, M_N, M_N_U, E_N_U, singSeries,
    hGasket, hdecomp, hsing, hM_lb, hM_l1, hE_l2, hRN_l1⟩ := hdata hdesc hprim N hN
  classical
  let adm := (Finset.Ioc (N / 2) N).filter (fun n : ℕ ↦ (n : ℤ) ∈ admissibleCurvatures v₀)
  have hadm_lt : ∀ n ∈ adm, n < N + 1 := by
    intro n hn
    have hmem := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
    omega
  have hpipe := thm_1_2_circle_method_pipeline (N + 1) (by omega) (N : ℝ) ((N : ℝ) ^ α)
    ((N : ℝ) ^ β) δ ε η c₁ c₂ C₂ C₃ (Nat.cast_pos.mpr hN)
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _) hc₁ hc₂ hC₃
    R_N R_N_U M_N M_N_U E_N_U singSeries adm hadm_lt hdecomp
    (fun n hn ↦ hsing n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2)
    (fun n hn ↦ hM_lb n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2)
    (by simpa [adm] using hM_l1) hE_l2 hRN_l1
  have hsub : (Finset.Ioc (N / 2) N).filter (fun n : ℕ ↦
      (n : ℤ) ∈ admissibleCurvatures v₀ ∧ (n : ℤ) ∉ gasketCurvatures v₀) ⊆
      adm.filter (fun n ↦ R_N n = 0) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    refine ⟨Finset.mem_filter.mpr ⟨hn.1, hn.2.1⟩, ?_⟩
    by_contra hne
    exact hn.2.2 (hGasket n hne)
  have hcard_le : (((Finset.Ioc (N / 2) N).filter (fun n : ℕ ↦
      (n : ℤ) ∈ admissibleCurvatures v₀ ∧ (n : ℤ) ∉ gasketCurvatures v₀)).card : ℝ) ≤
      ((adm.filter (fun n ↦ R_N n = 0)).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by norm_num) hN_ge1
  have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    push_cast; linarith
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hLmin_eq :
      2 * (C₂ * (N : ℝ) ^ δ * ((N : ℝ) ^ α) ^ 2 / (N : ℝ) ^ β) /
          (2 * c₁ * (c₂ * ((N + 1 : ℕ) : ℝ) ^ (-ε)) * (N : ℝ) ^ (δ - 1)) =
        (C₂ / (c₁ * c₂)) * ((N : ℝ) * ((N : ℝ) ^ α) ^ 2 / (N : ℝ) ^ β) *
          ((N + 1 : ℕ) : ℝ) ^ ε := by
    have hpow_d : (N : ℝ) ^ δ = (N : ℝ) ^ (δ - 1) * (N : ℝ) := by
      calc (N : ℝ) ^ δ = (N : ℝ) ^ ((δ - 1) + 1) := by congr 1; ring
        _ = (N : ℝ) ^ (δ - 1) * (N : ℝ) ^ (1 : ℝ) := Real.rpow_add hN_pos _ _
        _ = (N : ℝ) ^ (δ - 1) * (N : ℝ) := by rw [Real.rpow_one]
    have hpow_e : (((N + 1 : ℕ) : ℝ) ^ (-ε))⁻¹ = ((N + 1 : ℕ) : ℝ) ^ ε := by
      rw [Real.rpow_neg hN1_pos.le, inv_inv]
    have hd1 : (N : ℝ) ^ (δ - 1) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
    have he1 : ((N + 1 : ℕ) : ℝ) ^ (-ε) ≠ 0 := (Real.rpow_pos_of_pos hN1_pos _).ne'
    have hb1 : (N : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
    rw [hpow_d]
    calc 2 * (C₂ * ((N : ℝ) ^ (δ - 1) * (N : ℝ)) * ((N : ℝ) ^ α) ^ 2 / (N : ℝ) ^ β) /
          (2 * c₁ * (c₂ * ((N + 1 : ℕ) : ℝ) ^ (-ε)) * (N : ℝ) ^ (δ - 1))
        = (C₂ / (c₁ * c₂)) * ((N : ℝ) * ((N : ℝ) ^ α) ^ 2 / (N : ℝ) ^ β) *
            (((N + 1 : ℕ) : ℝ) ^ (-ε))⁻¹ := by
          field_simp [hc₁.ne', hc₂.ne', hd1, he1, hb1]
      _ = (C₂ / (c₁ * c₂)) * ((N : ℝ) * ((N : ℝ) ^ α) ^ 2 / (N : ℝ) ^ β) *
            ((N + 1 : ℕ) : ℝ) ^ ε := by rw [hpow_e]
  have hterm_pow1 :
      ((N : ℝ) * ((N : ℝ) ^ α) ^ 2 / (N : ℝ) ^ β) * ((N + 1 : ℕ) : ℝ) ^ ε ≤
        (2 : ℝ) ^ ε * (N : ℝ) ^ (1 - η₀) := by
    have hα2 : ((N : ℝ) ^ α) ^ 2 = (N : ℝ) ^ (2 * α) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ α) 2, ← Real.rpow_mul hN_pos.le]
      congr 1; ring
    have hN1_eps : ((N + 1 : ℕ) : ℝ) ^ ε ≤ (2 : ℝ) ^ ε * (N : ℝ) ^ ε := by
      calc ((N + 1 : ℕ) : ℝ) ^ ε
          ≤ (2 * (N : ℝ)) ^ ε := Real.rpow_le_rpow hN1_pos.le hN1_le hε0.le
        _ = (2 : ℝ) ^ ε * (N : ℝ) ^ ε := Real.mul_rpow (by norm_num) hN_pos.le
    have hN_main :
        ((N : ℝ) * (N : ℝ) ^ (2 * α) / (N : ℝ) ^ β) * (N : ℝ) ^ ε =
          (N : ℝ) ^ (1 - (β - 2 * α - ε)) := by
      have h1 := Real.rpow_add hN_pos 1 (2 * α)
      have h2 := Real.rpow_sub hN_pos (1 + 2 * α) β
      have h3 := Real.rpow_add hN_pos (1 + 2 * α - β) ε
      calc ((N : ℝ) * (N : ℝ) ^ (2 * α) / (N : ℝ) ^ β) * (N : ℝ) ^ ε
          = ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (2 * α) / (N : ℝ) ^ β) * (N : ℝ) ^ ε := by
              rw [Real.rpow_one]
        _ = ((N : ℝ) ^ (1 + 2 * α) / (N : ℝ) ^ β) * (N : ℝ) ^ ε := by rw [← h1]
        _ = (N : ℝ) ^ (1 + 2 * α - β) * (N : ℝ) ^ ε := by rw [← h2]
        _ = (N : ℝ) ^ (1 + 2 * α - β + ε) := by rw [← h3]
        _ = (N : ℝ) ^ (1 - (β - 2 * α - ε)) := by congr 1; ring
    have hN_le : (N : ℝ) ^ (1 - (β - 2 * α - ε)) ≤ (N : ℝ) ^ (1 - η₀) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1
        (by linarith [min_le_right (η - 2 * ε) (β - 2 * α - ε)])
    calc ((N : ℝ) * ((N : ℝ) ^ α) ^ 2 / (N : ℝ) ^ β) * ((N + 1 : ℕ) : ℝ) ^ ε
        ≤ ((N : ℝ) * (N : ℝ) ^ (2 * α) / (N : ℝ) ^ β) * ((2 : ℝ) ^ ε * (N : ℝ) ^ ε) := by
          rw [hα2]; gcongr
      _ = (2 : ℝ) ^ ε * (((N : ℝ) * (N : ℝ) ^ (2 * α) / (N : ℝ) ^ β) * (N : ℝ) ^ ε) := by ring
      _ = (2 : ℝ) ^ ε * (N : ℝ) ^ (1 - (β - 2 * α - ε)) := by rw [hN_main]
      _ ≤ (2 : ℝ) ^ ε * (N : ℝ) ^ (1 - η₀) := by gcongr
  have hterm_pow2 :
      ((N + 1 : ℕ) : ℝ) ^ (1 - η + 2 * ε) ≤
        (2 : ℝ) ^ (1 - η + 2 * ε) * (N : ℝ) ^ (1 - η₀) := by
    have hexp_pos : 0 ≤ 1 - η + 2 * ε := by linarith
    have hN1_p : ((N + 1 : ℕ) : ℝ) ^ (1 - η + 2 * ε) ≤
        (2 : ℝ) ^ (1 - η + 2 * ε) * (N : ℝ) ^ (1 - η + 2 * ε) := by
      calc ((N + 1 : ℕ) : ℝ) ^ (1 - η + 2 * ε)
          ≤ (2 * (N : ℝ)) ^ (1 - η + 2 * ε) := Real.rpow_le_rpow hN1_pos.le hN1_le hexp_pos
        _ = (2 : ℝ) ^ (1 - η + 2 * ε) * (N : ℝ) ^ (1 - η + 2 * ε) :=
            Real.mul_rpow (by norm_num) hN_pos.le
    have hN_le : (N : ℝ) ^ (1 - η + 2 * ε) ≤ (N : ℝ) ^ (1 - η₀) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1
        (by linarith [min_le_left (η - 2 * ε) (β - 2 * α - ε)])
    calc ((N + 1 : ℕ) : ℝ) ^ (1 - η + 2 * ε)
        ≤ (2 : ℝ) ^ (1 - η + 2 * ε) * (N : ℝ) ^ (1 - η + 2 * ε) := hN1_p
      _ ≤ (2 : ℝ) ^ (1 - η + 2 * ε) * (N : ℝ) ^ (1 - η₀) := by gcongr
  have hthird_eq :
      C₂ / ((c₁ / 2) * c₂) * ((N : ℝ) * ((N : ℝ) ^ α) ^ 2 / (N : ℝ) ^ β) *
          ((N + 1 : ℕ) : ℝ) ^ ε =
        2 * (C₂ / (c₁ * c₂)) *
          (((N : ℝ) * ((N : ℝ) ^ α) ^ 2 / (N : ℝ) ^ β) * ((N + 1 : ℕ) : ℝ) ^ ε) := by
    field_simp [hc₁.ne', hc₂.ne']
  calc (((Finset.Ioc (N / 2) N).filter (fun n : ℕ ↦
          (n : ℤ) ∈ admissibleCurvatures v₀ ∧ (n : ℤ) ∉ gasketCurvatures v₀)).card : ℝ)
      ≤ ((adm.filter (fun n ↦ R_N n = 0)).card : ℝ) := hcard_le
    _ ≤ 2 * (C₂ * (N : ℝ) ^ δ * ((N : ℝ) ^ α) ^ 2 / (N : ℝ) ^ β) /
            (2 * c₁ * (c₂ * ((N + 1 : ℕ) : ℝ) ^ (-ε)) * (N : ℝ) ^ (δ - 1)) +
          4 * C₃ / (c₁ * c₂) ^ 2 * ((N + 1 : ℕ) : ℝ) ^ (1 - η + 2 * ε) +
          C₂ / ((c₁ / 2) * c₂) * ((N : ℝ) * ((N : ℝ) ^ α) ^ 2 / (N : ℝ) ^ β) *
            ((N + 1 : ℕ) : ℝ) ^ ε := hpipe
    _ = 3 * (C₂ / (c₁ * c₂)) *
            (((N : ℝ) * ((N : ℝ) ^ α) ^ 2 / (N : ℝ) ^ β) * ((N + 1 : ℕ) : ℝ) ^ ε) +
          (4 * C₃ / (c₁ * c₂) ^ 2) * ((N + 1 : ℕ) : ℝ) ^ (1 - η + 2 * ε) := by
          rw [hLmin_eq, hthird_eq]; ring
    _ ≤ 3 * (C₂ / (c₁ * c₂)) * ((2 : ℝ) ^ ε * (N : ℝ) ^ (1 - η₀)) +
          (4 * C₃ / (c₁ * c₂) ^ 2) * ((2 : ℝ) ^ (1 - η + 2 * ε) * (N : ℝ) ^ (1 - η₀)) := by
          gcongr
    _ = C_tot * (N : ℝ) ^ (1 - η₀) := by dsimp [C_tot]; ring

/-- **Fourier-Analytic Circle-Method Bridge to `MainTheoremStatement`**:
Specializes `dyadic_circle_method_power_saving` to the concrete Fourier decomposition
`R_N_U n = Re(fourierCoeffUnit Rhat n)`, `M_N_U n = Re(majorArcTerm T_arc Rhat n)`,
`E_N_U n = Re(minorArcTerm T_arc Rhat n)` via `circleMethod_decomp` and the Bessel
minor-arc bound `minorArc_L2_le`. -/
theorem fourier_circle_method_to_MainTheorem (v₀ : Fin 4 → ℤ)
    (α β δ η ε c₁ c₂ C₂ C₃ : ℝ)
    (hη1 : η < 1)
    (hε0 : 0 < ε) (hε1 : ε < η / 4) (hε2 : ε < (β - 2 * α) / 2)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃)
    (hdata : descartesForm v₀ = 0 →
      Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) = 1 →
      ∀ N : ℕ, 1 ≤ N →
        ∃ (T_arc Rhat : ℝ → ℂ) (R_N M_N singSeries : ℕ → ℝ),
          (∀ n : ℕ, R_N n ≠ 0 → (n : ℤ) ∈ gasketCurvatures v₀) ∧
          (∀ n : ℕ, n < N + 1 →
            IntervalIntegrable (fun θ ↦ T_arc θ * Rhat θ *
              Complex.exp (-2 * Real.pi * Complex.I * (n : ℤ) * θ))
              MeasureTheory.volume 0 1) ∧
          (∀ n : ℕ, n < N + 1 →
            IntervalIntegrable (fun θ ↦ (1 - T_arc θ) * Rhat θ *
              Complex.exp (-2 * Real.pi * Complex.I * (n : ℤ) * θ))
              MeasureTheory.volume 0 1) ∧
          IntervalIntegrable (fun θ ↦ ‖(1 - T_arc θ) * Rhat θ‖ ^ 2)
            MeasureTheory.volume 0 1 ∧
          (∀ n : ℕ, n ∈ Finset.Ioc (N / 2) N → (n : ℤ) ∈ admissibleCurvatures v₀ →
            c₂ * ((N + 1 : ℕ) : ℝ) ^ (-ε) ≤ singSeries n) ∧
          (∀ n : ℕ, n ∈ Finset.Ioc (N / 2) N → (n : ℤ) ∈ admissibleCurvatures v₀ →
            2 * c₁ * singSeries n * (N : ℝ) ^ (δ - 1) ≤ M_N n) ∧
          (open scoped Classical in
          ∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n : ℕ ↦ (n : ℤ) ∈ admissibleCurvatures v₀),
            |M_N n - (majorArcTerm T_arc Rhat n).re| ≤
              C₂ * (N : ℝ) ^ δ * ((N : ℝ) ^ α) ^ 2 / (N : ℝ) ^ β) ∧
          (∫ θ in (0 : ℝ)..1, ‖1 - T_arc θ‖ ^ 2 * ‖Rhat θ‖ ^ 2 ≤
            C₃ * ((N + 1 : ℕ) : ℝ) * (N : ℝ) ^ (2 * (δ - 1)) * ((N + 1 : ℕ) : ℝ) ^ (-η)) ∧
          (∑ n ∈ Finset.range (N + 1), |R_N n - (fourierCoeffUnit Rhat n).re| ≤
            C₂ * (N : ℝ) ^ δ * ((N : ℝ) ^ α) ^ 2 / (N : ℝ) ^ β)) :
    MainTheoremStatement v₀ := by
  refine dyadic_circle_method_power_saving v₀ α β δ η ε c₁ c₂ C₂ C₃
    hη1 hε0 hε1 hε2 hc₁ hc₂ hC₂ hC₃ fun hdesc hprim N hN ↦ ?_
  obtain ⟨T_arc, Rhat, R_N, M_N, singSeries,
    hGasket, hM_int, hE_int, hE_sq, hsing, hM_lb, hM_l1, hL2_int, hRN_l1⟩ :=
    hdata hdesc hprim N hN
  let R_N_U : ℕ → ℝ := fun n ↦ if n < N + 1 then (fourierCoeffUnit Rhat n).re else 0
  let M_N_U : ℕ → ℝ := fun n ↦ if n < N + 1 then (majorArcTerm T_arc Rhat n).re else 0
  let E_N_U : ℕ → ℝ := fun n ↦ if n < N + 1 then (minorArcTerm T_arc Rhat n).re else 0
  refine ⟨R_N, R_N_U, M_N, M_N_U, E_N_U, singSeries,
    hGasket, ?_, hsing, hM_lb, ?_, ?_, ?_⟩
  · intro n
    dsimp only [R_N_U, M_N_U, E_N_U]
    split_ifs with hn
    · have hc := circleMethod_decomp T_arc Rhat n (hM_int n hn) (hE_int n hn)
      rw [hc, Complex.add_re]
    · ring
  · classical
    refine le_trans (le_of_eq ?_) hM_l1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hlt : n ≤ N := by
      have hmem := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
      exact hmem
    simp [M_N_U, hlt]
  · let S_Z : Finset ℤ := (Finset.range (N + 1)).image (fun n : ℕ ↦ (n : ℤ))
    have hE_coeff : ∀ k ∈ S_Z, IntervalIntegrable
        (fun θ ↦ (1 - T_arc θ) * Rhat θ * Complex.exp (-2 * Real.pi * Complex.I * k * θ))
        MeasureTheory.volume 0 1 := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
      exact hE_int n (Finset.mem_range.mp hn)
    have hbes := minorArc_L2_le T_arc Rhat S_Z hE_sq hE_coeff
    have hsum_re : ∑ n ∈ Finset.range (N + 1), (E_N_U n) ^ 2 ≤
        ∑ k ∈ S_Z, ‖minorArcTerm T_arc Rhat k‖ ^ 2 := by
      have hinj : ∀ a ∈ Finset.range (N + 1), ∀ b ∈ Finset.range (N + 1),
          (a : ℤ) = (b : ℤ) → a = b := fun a _ b _ h ↦ Int.ofNat.inj h
      calc ∑ n ∈ Finset.range (N + 1), (E_N_U n) ^ 2
          = ∑ n ∈ Finset.range (N + 1), ((minorArcTerm T_arc Rhat n).re) ^ 2 := by
              refine Finset.sum_congr rfl fun n hn ↦ ?_
              have hlt : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
              simp [E_N_U, hlt]
        _ ≤ ∑ n ∈ Finset.range (N + 1), ‖minorArcTerm T_arc Rhat n‖ ^ 2 := by
              refine Finset.sum_le_sum fun n _ ↦ ?_
              have hre : |(minorArcTerm T_arc Rhat n).re| ≤ ‖minorArcTerm T_arc Rhat n‖ :=
                Complex.abs_re_le_norm _
              calc ((minorArcTerm T_arc Rhat n).re) ^ 2
                  = |(minorArcTerm T_arc Rhat n).re| ^ 2 := (sq_abs _).symm
                _ ≤ ‖minorArcTerm T_arc Rhat n‖ ^ 2 :=
                    pow_le_pow_left₀ (abs_nonneg _) hre 2
        _ = ∑ k ∈ S_Z, ‖minorArcTerm T_arc Rhat k‖ ^ 2 := by
              dsimp only [S_Z]
              rw [Finset.sum_image hinj]
    exact hsum_re.trans (hbes.trans hL2_int)
  · refine le_trans (le_of_eq ?_) hRN_l1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hlt : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    simp [R_N_U, hlt]

/-- **Three-Regime Minor-Arc + Major-Arc Bridge to `MainTheoremStatement`**:
Composes `minorArc_three_regime_L2_bound` (the Sections 7–9 $Q < Q_0$, $Q_0 \le Q < X$,
$X \le Q < M$ minor-arc decomposition) with `fourier_circle_method_to_MainTheorem` to derive
`MainTheoremStatement v₀`. -/
theorem three_regime_circle_method_to_MainTheorem {J_mid J_hi : Type*} (v₀ : Fin 4 → ℤ)
    (α β δ η ε c₁ c₂ C₂ C₃ : ℝ)
    (hη1 : η < 1)
    (hε0 : 0 < ε) (hε1 : ε < η / 4) (hε2 : ε < (β - 2 * α) / 2)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃)
    (hdata : descartesForm v₀ = 0 →
      Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) = 1 →
      ∀ N : ℕ, 1 ≤ N →
        ∃ (T_arc Rhat : ℝ → ℂ) (R_N M_N singSeries : ℕ → ℝ)
          (S_mid : Finset J_mid) (S_hi : Finset J_hi)
          (I_Q0 : ℝ) (I_mid : J_mid → ℝ) (I_hi : J_hi → ℝ)
          (B_Q0 : ℝ) (B_mid : J_mid → ℝ) (B_hi : J_hi → ℝ),
          (∀ n : ℕ, R_N n ≠ 0 → (n : ℤ) ∈ gasketCurvatures v₀) ∧
          (∀ n : ℕ, n < N + 1 →
            IntervalIntegrable (fun θ ↦ T_arc θ * Rhat θ *
              Complex.exp (-2 * Real.pi * Complex.I * (n : ℤ) * θ))
              MeasureTheory.volume 0 1) ∧
          (∀ n : ℕ, n < N + 1 →
            IntervalIntegrable (fun θ ↦ (1 - T_arc θ) * Rhat θ *
              Complex.exp (-2 * Real.pi * Complex.I * (n : ℤ) * θ))
              MeasureTheory.volume 0 1) ∧
          IntervalIntegrable (fun θ ↦ ‖(1 - T_arc θ) * Rhat θ‖ ^ 2)
            MeasureTheory.volume 0 1 ∧
          (∀ n : ℕ, n ∈ Finset.Ioc (N / 2) N → (n : ℤ) ∈ admissibleCurvatures v₀ →
            c₂ * ((N + 1 : ℕ) : ℝ) ^ (-ε) ≤ singSeries n) ∧
          (∀ n : ℕ, n ∈ Finset.Ioc (N / 2) N → (n : ℤ) ∈ admissibleCurvatures v₀ →
            2 * c₁ * singSeries n * (N : ℝ) ^ (δ - 1) ≤ M_N n) ∧
          (open scoped Classical in
          ∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n : ℕ ↦ (n : ℤ) ∈ admissibleCurvatures v₀),
            |M_N n - (majorArcTerm T_arc Rhat n).re| ≤
              C₂ * (N : ℝ) ^ δ * ((N : ℝ) ^ α) ^ 2 / (N : ℝ) ^ β) ∧
          (∫ θ in (0 : ℝ)..1, ‖1 - T_arc θ‖ ^ 2 * ‖Rhat θ‖ ^ 2 ≤
            I_Q0 + ∑ j ∈ S_mid, I_mid j + ∑ j ∈ S_hi, I_hi j) ∧
          (I_Q0 ≤ B_Q0) ∧
          (∀ j ∈ S_mid, I_mid j ≤ B_mid j) ∧
          (∀ j ∈ S_hi, I_hi j ≤ B_hi j) ∧
          (B_Q0 + ∑ j ∈ S_mid, B_mid j + ∑ j ∈ S_hi, B_hi j ≤
            C₃ * ((N + 1 : ℕ) : ℝ) * (N : ℝ) ^ (2 * (δ - 1)) * ((N + 1 : ℕ) : ℝ) ^ (-η)) ∧
          (∑ n ∈ Finset.range (N + 1), |R_N n - (fourierCoeffUnit Rhat n).re| ≤
            C₂ * (N : ℝ) ^ δ * ((N : ℝ) ^ α) ^ 2 / (N : ℝ) ^ β)) :
    MainTheoremStatement v₀ := by
  refine fourier_circle_method_to_MainTheorem v₀ α β δ η ε c₁ c₂ C₂ C₃
    hη1 hε0 hε1 hε2 hc₁ hc₂ hC₂ hC₃ fun hdesc hprim N hN ↦ ?_
  obtain ⟨T_arc, Rhat, R_N, M_N, singSeries, S_mid, S_hi, I_Q0, I_mid, I_hi,
    B_Q0, B_mid, B_hi, hGasket, hM_int, hE_int, hE_sq, hsing, hM_lb, hM_l1,
    hL2_split, h0, hmid, hhi, htot, hRN_l1⟩ := hdata hdesc hprim N hN
  refine ⟨T_arc, Rhat, R_N, M_N, singSeries,
    hGasket, hM_int, hE_int, hE_sq, hsing, hM_lb, hM_l1, ?_, hRN_l1⟩
  have hbound := minorArc_three_regime_L2_bound S_mid S_hi I_Q0 I_mid I_hi B_Q0 B_mid B_hi
    (N : ℝ) ((N : ℝ) ^ (δ - 1)) η C₃ h0 hmid hhi ?_
  · have hpow : ((N : ℝ) ^ (δ - 1)) ^ 2 = (N : ℝ) ^ (2 * (δ - 1)) := by
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      rw [← Real.rpow_natCast ((N : ℝ) ^ (δ - 1)) 2, ← Real.rpow_mul hN_nn]
      congr 1; ring
    rw [hpow] at hbound
    simpa [Nat.cast_add, Nat.cast_one] using hL2_split.trans hbound
  · have hpow : ((N : ℝ) ^ (δ - 1)) ^ 2 = (N : ℝ) ^ (2 * (δ - 1)) := by
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      rw [← Real.rpow_natCast ((N : ℝ) ^ (δ - 1)) 2, ← Real.rpow_mul hN_nn]
      congr 1; ring
    rw [hpow]
    simpa [Nat.cast_add, Nat.cast_one] using htot

/-- **Euler-Product + Major-Arc + Three-Regime Bridge to `MainTheoremStatement`**:
Composes `singularSeries_euler_rpow_lower` (Euler-product lower bound for $\mathfrak{S}(n)$),
`thm_6_1_major_arc_lower` (Section 6 major-arc lower bound $\operatorname{Re}(\mathfrak{M}) \ge
\frac{1}{5} c_{\mathfrak{S}} \frac{K_0}{N} \#\{\gamma \in F : |\mathrm{val}(\gamma)| <
\frac{N}{2K_0}\}$), `thm_7_1_IQ0_from_decay` (Section 7 small-$q$ decay-to-$L^2$ bound), and
`three_regime_circle_method_to_MainTheorem` to derive `MainTheoremStatement v₀`. -/
theorem euler_major_arc_three_regime_to_MainTheorem {G J_mid J_hi : Type*} (v₀ : Fin 4 → ℤ)
    (P₀ : Finset ℕ) (c₀ c_arch α β δ η ε C₂ C₃ : ℝ)
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1) (hc_arch : 0 < c_arch)
    (hη1 : η < 1)
    (hε0 : 0 < ε) (hε1 : ε < η / 4) (hε2 : ε < (β - 2 * α) / 2)
    (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃)
    (hdata : descartesForm v₀ = 0 →
      Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) = 1 →
      ∀ N : ℕ, 1 ≤ N →
        ∃ (T_arc Rhat : ℝ → ℂ) (R_N M_N singSeries : ℕ → ℝ)
          (P_n : ℕ → Finset ℕ) (f_n : ℕ → ℕ → ℝ)
          (Q₀ : ℕ) (R_q : ℕ → ℕ → ℝ → ℂ) (B_q : ℕ → ℝ)
          (C_7 U_7 K₀_7 Tdelta1_7 : ℝ)
          (S_mid : Finset J_mid) (S_hi : Finset J_hi)
          (I_mid : J_mid → ℝ) (I_hi : J_hi → ℝ)
          (B_mid : J_mid → ℝ) (B_hi : J_hi → ℝ),
          1 ≤ Q₀ ∧ 0 ≤ C_7 ∧ 0 ≤ Tdelta1_7 ∧ 0 < K₀_7 ∧
          (∀ q ∈ Finset.Ico 1 Q₀, K₀_7 / (N : ℝ) ≤ B_q q) ∧
          (∀ q ∈ Finset.Ico 1 Q₀,
            ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            IntervalIntegrable (fun β ↦ ‖R_q q r β‖ ^ 2)
              MeasureTheory.volume (-K₀_7 / (N : ℝ)) (K₀_7 / (N : ℝ))) ∧
          (∀ q ∈ Finset.Ico 1 Q₀,
            ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            IntervalIntegrable (fun β ↦ ‖R_q q r β‖ ^ 2)
              MeasureTheory.volume (K₀_7 / (N : ℝ)) (B_q q)) ∧
          (∀ q ∈ Finset.Ico 1 Q₀,
            ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            IntervalIntegrable (fun β ↦ ‖R_q q r β‖ ^ 2)
              MeasureTheory.volume (-B_q q) (-K₀_7 / (N : ℝ))) ∧
          (∀ q ∈ Finset.Ico 1 Q₀,
            ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            ∀ β ∈ Set.Icc (-B_q q) (B_q q), β ≠ 0 →
              ‖R_q q r β‖ ≤ C_7 * U_7 ^ 2 * Tdelta1_7 / Real.sqrt (q : ℝ) *
                min ((N : ℝ) / K₀_7) (1 / |β|)) ∧
          (∀ q ∈ Finset.Ico 1 Q₀,
            ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            ‖R_q q r 0‖ ≤ C_7 * ((N : ℝ) / K₀_7) * U_7 ^ 2 * Tdelta1_7 /
              Real.sqrt (q : ℝ)) ∧
          (∀ n : ℕ, R_N n ≠ 0 → (n : ℤ) ∈ gasketCurvatures v₀) ∧
          (∀ n : ℕ, n < N + 1 →
            IntervalIntegrable (fun θ ↦ T_arc θ * Rhat θ *
              Complex.exp (-2 * Real.pi * Complex.I * (n : ℤ) * θ))
              MeasureTheory.volume 0 1) ∧
          (∀ n : ℕ, n < N + 1 →
            IntervalIntegrable (fun θ ↦ (1 - T_arc θ) * Rhat θ *
              Complex.exp (-2 * Real.pi * Complex.I * (n : ℤ) * θ))
              MeasureTheory.volume 0 1) ∧
          IntervalIntegrable (fun θ ↦ ‖(1 - T_arc θ) * Rhat θ‖ ^ 2)
            MeasureTheory.volume 0 1 ∧
          (∀ n ∈ Finset.Ioc (N / 2) N, (n : ℤ) ∈ admissibleCurvatures v₀ →
            singSeries n = ∏ p ∈ P_n n, f_n n p ∧
            (∀ p ∈ P_n n, 2 ≤ p) ∧
            (∀ p ∈ P_n n ∩ P₀, c₀ ≤ f_n n p) ∧
            (∀ p ∈ P_n n \ P₀, p ∈ n.primeFactors → 1 - 1 / (p : ℝ) ≤ f_n n p) ∧
            (∀ p ∈ P_n n \ P₀, p ∉ n.primeFactors → 1 - 1 / ((p : ℝ) ^ 2) ≤ f_n n p)) ∧
          (∀ n ∈ Finset.Ioc (N / 2) N, (n : ℤ) ∈ admissibleCurvatures v₀ →
            ∃ (F : Finset G) (G₀ : ℕ → Type*) (_ : ∀ q, Fintype (G₀ q))
              (_ : ∀ q, DecidableEq (G₀ q))
              (coset : ∀ q, G → G₀ q) (phase : ∀ q, G₀ q → ℤ) (idx : ℕ → ℕ)
              (val : G → ℝ) (K₀ E_coset : ℝ),
              0 < K₀ ∧ 0 ≤ E_coset ∧
              (∀ q, 1 ≤ q → q < Q₀ → Fintype.card (G₀ q) ≤ q ^ 2) ∧
              (∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q,
                ‖∑ γ ∈ F.filter (fun γ ↦ coset q γ = γ₀),
                    ((hatFuncFT (K₀ / (N : ℝ) * val γ) : ℝ) : ℂ) -
                  (1 / (idx q : ℂ)) * ∑ γ ∈ F,
                    ((hatFuncFT (K₀ / (N : ℝ) * val γ) : ℝ) : ℂ)‖ ≤ E_coset) ∧
              singSeries n ≤ (singularSeriesTrunc Q₀ G₀ phase idx).re ∧
              (Q₀ : ℝ) ^ 4 * (K₀ / (N : ℝ) * E_coset) ≤
                (1 / 2 : ℝ) * singSeries n * archimedeanWeight F val (N : ℝ) K₀ ∧
              c_arch * ((N : ℝ) / K₀) * (N : ℝ) ^ (δ - 1) ≤
                ((F.filter (fun γ ↦ |val γ| < (N : ℝ) / (2 * K₀))).card : ℝ) ∧
              (∑ q ∈ Finset.Ico 1 Q₀,
                ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
                ∑ γ ∈ F,
                  Complex.exp (2 * Real.pi * Complex.I *
                    (((r : ℤ) * phase q (coset q γ) : ℤ) : ℝ) / (q : ℝ)) *
                  ∫ β in (-K₀ / (N : ℝ))..(K₀ / (N : ℝ)),
                    (hatFunc ((N : ℝ) / K₀ * β) : ℂ) *
                      Complex.exp (2 * Real.pi * Complex.I * β * val γ)).re ≤ M_N n) ∧
          (open scoped Classical in
          ∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n : ℕ ↦ (n : ℤ) ∈ admissibleCurvatures v₀),
            |M_N n - (majorArcTerm T_arc Rhat n).re| ≤
              C₂ * (N : ℝ) ^ δ * ((N : ℝ) ^ α) ^ 2 / (N : ℝ) ^ β) ∧
          (∫ θ in (0 : ℝ)..1, ‖1 - T_arc θ‖ ^ 2 * ‖Rhat θ‖ ^ 2 ≤
            ((∑ q ∈ Finset.Ico 1 Q₀,
                ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
                  ∫ β in (-K₀_7 / (N : ℝ))..(K₀_7 / (N : ℝ)), ‖R_q q r β‖ ^ 2) +
              (∑ q ∈ Finset.Ico 1 Q₀,
                ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
                  ∫ β in (K₀_7 / (N : ℝ))..(B_q q), ‖R_q q r β‖ ^ 2) +
              (∑ q ∈ Finset.Ico 1 Q₀,
                ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
                  ∫ β in (-B_q q)..(-K₀_7 / (N : ℝ)), ‖R_q q r β‖ ^ 2)) +
              ∑ j ∈ S_mid, I_mid j + ∑ j ∈ S_hi, I_hi j) ∧
          (∀ j ∈ S_mid, I_mid j ≤ B_mid j) ∧
          (∀ j ∈ S_hi, I_hi j ≤ B_hi j) ∧
          (4 * C_7 ^ 2 * (Q₀ : ℝ) * U_7 ^ 4 * ((N : ℝ) / K₀_7) * Tdelta1_7 ^ 2 +
              ∑ j ∈ S_mid, B_mid j + ∑ j ∈ S_hi, B_hi j ≤
            C₃ * ((N + 1 : ℕ) : ℝ) * (N : ℝ) ^ (2 * (δ - 1)) * ((N + 1 : ℕ) : ℝ) ^ (-η)) ∧
          (∑ n ∈ Finset.range (N + 1), |R_N n - (fourierCoeffUnit Rhat n).re| ≤
            C₂ * (N : ℝ) ^ δ * ((N : ℝ) ^ α) ^ 2 / (N : ℝ) ^ β)) :
    MainTheoremStatement v₀ := by
  obtain ⟨c₂, hc₂, heuler⟩ := singularSeries_euler_rpow_lower P₀ c₀ ε hc₀_pos hc₀_le hε0
  refine three_regime_circle_method_to_MainTheorem (J_mid := J_mid) (J_hi := J_hi)
    v₀ α β δ η ε ((1 / 10 : ℝ) * c_arch) c₂ C₂ C₃
    hη1 hε0 hε1 hε2 (by positivity) hc₂ hC₂ hC₃ fun hdesc hprim N hN ↦ ?_
  obtain ⟨T_arc, Rhat, R_N, M_N, singSeries, P_n, f_n, Q₀, R_q, B_q, C_7, U_7, K₀_7, Tdelta1_7,
    S_mid, S_hi, I_mid, I_hi, B_mid, B_hi,
    hQ₀, hC_7, hT_7, hK₀_7, hBq, hR_int_in, hR_int_pos, hR_int_neg, hdecay, hdecay0,
    hGasket, hM_int, hE_int, hE_sq, hSingData, hMajData, hM_l1, hL2_split,
    hmid, hhi, htot, hRN_l1⟩ := hdata hdesc hprim N hN
  let I_Q0 : ℝ :=
    (∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-K₀_7 / (N : ℝ))..(K₀_7 / (N : ℝ)), ‖R_q q r β‖ ^ 2) +
    (∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (K₀_7 / (N : ℝ))..(B_q q), ‖R_q q r β‖ ^ 2) +
    (∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-B_q q)..(-K₀_7 / (N : ℝ)), ‖R_q q r β‖ ^ 2)
  let B_Q0 : ℝ := 4 * C_7 ^ 2 * (Q₀ : ℝ) * U_7 ^ 4 * ((N : ℝ) / K₀_7) * Tdelta1_7 ^ 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsing_lb : ∀ n : ℕ, n ∈ Finset.Ioc (N / 2) N → (n : ℤ) ∈ admissibleCurvatures v₀ →
      c₂ * ((N + 1 : ℕ) : ℝ) ^ (-ε) ≤ singSeries n := by
    intro n hn hadm
    obtain ⟨hseq, hP, hsmall, hdiv, hgood⟩ := hSingData n hn hadm
    have hn_pos : 1 ≤ n := by
      have h1 := (Finset.mem_Ioc.mp hn).1
      omega
    have hn_le : (n : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_trans (Finset.mem_Ioc.mp hn).2 (Nat.le_succ N)
    have hrpow : ((N + 1 : ℕ) : ℝ) ^ (-ε) ≤ (n : ℝ) ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hn_le (by linarith)
    calc c₂ * ((N + 1 : ℕ) : ℝ) ^ (-ε)
        ≤ c₂ * (n : ℝ) ^ (-ε) := mul_le_mul_of_nonneg_left hrpow hc₂.le
      _ ≤ ∏ p ∈ P_n n, f_n n p := heuler n (P_n n) (f_n n) hn_pos hP hsmall hdiv hgood
      _ = singSeries n := hseq.symm
  refine ⟨T_arc, Rhat, R_N, M_N, singSeries, S_mid, S_hi, I_Q0, I_mid, I_hi,
    B_Q0, B_mid, B_hi, hGasket, hM_int, hE_int, hE_sq, hsing_lb, ?_, hM_l1,
    hL2_split, ?_, hmid, hhi, htot, hRN_l1⟩
  · intro n hn hadm
    obtain ⟨F, G₀, hFin, hDec, coset, phase, idx, val, K₀, E_coset,
      hK₀_pos, hE_nn, hG₀_card, hcoset, hS_re, herr, harch, hfM_le⟩ :=
      hMajData n hn hadm
    have hsing_nn : 0 ≤ singSeries n := by
      have h1 : 0 < c₂ * ((N + 1 : ℕ) : ℝ) ^ (-ε) := by positivity
      exact h1.le.trans (hsing_lb n hn hadm)
    have hmaj := thm_6_1_major_arc_lower F Q₀ hQ₀ G₀ coset phase idx hG₀_card
      val (N : ℝ) K₀ E_coset (singSeries n) hN_pos hK₀_pos hE_nn hsing_nn
      hcoset hS_re herr
    have hpre : 0 ≤ (1 / 5 : ℝ) * singSeries n * (K₀ / (N : ℝ)) := by positivity
    calc 2 * ((1 / 10 : ℝ) * c_arch) * singSeries n * (N : ℝ) ^ (δ - 1)
        = (1 / 5 : ℝ) * singSeries n * (K₀ / (N : ℝ)) *
            (c_arch * ((N : ℝ) / K₀) * (N : ℝ) ^ (δ - 1)) := by
          field_simp [hN_pos.ne', hK₀_pos.ne']; ring
      _ ≤ (1 / 5 : ℝ) * singSeries n * (K₀ / (N : ℝ)) *
            ((F.filter (fun γ ↦ |val γ| < (N : ℝ) / (2 * K₀))).card : ℝ) :=
          mul_le_mul_of_nonneg_left harch hpre
      _ ≤ _ := hmaj
      _ ≤ M_N n := hfM_le
  · exact thm_7_1_IQ0_from_decay Q₀ R_q B_q C_7 U_7 (N : ℝ) K₀_7 Tdelta1_7
      hC_7 hT_7 hN_pos hK₀_7 hBq hR_int_in hR_int_pos hR_int_neg hdecay hdecay0

/-- **Full Dispersion Circle-Method Pipeline to `MainTheoremStatement`**:
Composes all three concrete minor-arc dispersion bounds (`thm_7_1_IQ0_from_decay` for $q < Q_0$,
`dispersion_dyadic_integral_bound` for $Q_0 \le Q < X$, and
`thm_9_1_incomplete_dyadic_integral_bound` for $X \le Q < M$) with `thm_6_1_major_arc_lower`,
`singularSeries_euler_rpow_lower`, and `three_regime_circle_method_to_MainTheorem`. -/
theorem full_dispersion_circle_method_to_MainTheorem {G ι_mid ι_hi ν_hi : Type*}
    (v₀ : Fin 4 → ℤ)
    (P₀ : Finset ℕ) (c₀ c_arch α β δ η ε C₂ C₃ : ℝ)
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1) (hc_arch : 0 < c_arch)
    (hη1 : η < 1)
    (hε0 : 0 < ε) (hε1 : ε < η / 4) (hε2 : ε < (β - 2 * α) / 2)
    (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃)
    (hdata : descartesForm v₀ = 0 →
      Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) = 1 →
      ∀ N : ℕ, 1 ≤ N →
        ∃ (T_arc Rhat : ℝ → ℂ) (R_N M_N singSeries : ℕ → ℝ)
          (P_n : ℕ → Finset ℕ) (f_n : ℕ → ℕ → ℝ)
          (Q₀ : ℕ) (R_q : ℕ → ℕ → ℝ → ℂ) (B_q : ℕ → ℝ)
          (C_7 U_7 K₀_7 Tdelta1_7 : ℝ)
          (Q_mid : Finset (ℕ × ℕ)) (F_mid : Finset ι_mid)
          (A_mid B_f_mid C_f_mid a_mid n_mid m_mid : ι_mid → ℤ)
          (w_mid : ℕ → ℕ → ι_mid → ℝ → ℂ) (B_mid W_max : ℕ → ℕ → ℝ) (L_mid M_a_mid : ℕ)
          (Q_hi : Finset (ℕ × ℕ)) (U_hi : ℕ → ℕ → Finset ν_hi) (F_hi : Finset ι_hi)
          (A_hi B_f_hi C_f_hi a_hi : ι_hi → ℤ)
          (S_hi : ℕ → ℕ → ι_hi → ν_hi → Finset (ℤ × ℤ))
          (W_hi : ℕ → ℕ → ι_hi → ν_hi → ℝ → ℤ × ℤ → ℂ)
          (w_hi : ℕ → ℕ → ι_hi → ν_hi → ℝ → ℂ)
          (B_hi Λ_max : ℕ → ℕ → ℝ) (L_hi M_a_hi : ℕ),
          1 ≤ Q₀ ∧ 0 ≤ C_7 ∧ 0 ≤ Tdelta1_7 ∧ 0 < K₀_7 ∧
          (∀ q ∈ Finset.Ico 1 Q₀, K₀_7 / (N : ℝ) ≤ B_q q) ∧
          (∀ q ∈ Finset.Ico 1 Q₀,
            ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            IntervalIntegrable (fun β ↦ ‖R_q q r β‖ ^ 2)
              MeasureTheory.volume (-K₀_7 / (N : ℝ)) (K₀_7 / (N : ℝ))) ∧
          (∀ q ∈ Finset.Ico 1 Q₀,
            ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            IntervalIntegrable (fun β ↦ ‖R_q q r β‖ ^ 2)
              MeasureTheory.volume (K₀_7 / (N : ℝ)) (B_q q)) ∧
          (∀ q ∈ Finset.Ico 1 Q₀,
            ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            IntervalIntegrable (fun β ↦ ‖R_q q r β‖ ^ 2)
              MeasureTheory.volume (-B_q q) (-K₀_7 / (N : ℝ))) ∧
          (∀ q ∈ Finset.Ico 1 Q₀,
            ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            ∀ β ∈ Set.Icc (-B_q q) (B_q q), β ≠ 0 →
              ‖R_q q r β‖ ≤ C_7 * U_7 ^ 2 * Tdelta1_7 / Real.sqrt (q : ℝ) *
                min ((N : ℝ) / K₀_7) (1 / |β|)) ∧
          (∀ q ∈ Finset.Ico 1 Q₀,
            ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            ‖R_q q r 0‖ ≤ C_7 * ((N : ℝ) / K₀_7) * U_7 ^ 2 * Tdelta1_7 /
              Real.sqrt (q : ℝ)) ∧
          (∀ p ∈ Q_mid, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Nat.Coprime p.1 p.2) ∧
          (∀ p ∈ Q_mid, 0 ≤ B_mid p.1 p.2) ∧
          (∀ p ∈ Q_mid, 0 ≤ W_max p.1 p.2) ∧
          (∀ p ∈ Q_mid, ∀ β ∈ Set.Icc (-B_mid p.1 p.2) (B_mid p.1 p.2),
            ∀ f ∈ F_mid, ‖w_mid p.1 p.2 f β‖ ≤ W_max p.1 p.2) ∧
          (∀ f ∈ F_mid, ∀ f' ∈ F_mid, (a_mid f' - a_mid f).natAbs ≤ L_mid) ∧
          (∀ a₀ : ℤ, (F_mid.filter (fun f ↦ a_mid f = a₀)).card ≤ M_a_mid) ∧
          (∀ p ∈ Q_mid,
            IntervalIntegrable
              (fun β ↦ ∑ r ∈ (Finset.range (p.1 * p.2)).filter
                  (fun r ↦ Nat.Coprime r (p.1 * p.2)),
                ‖∑ f ∈ F_mid, w_mid p.1 p.2 f β *
                  expSumQuad (A_mid f) (B_f_mid f) (C_f_mid f) p.1
                    ((r : ℤ) * (p.2 : ℤ)) (n_mid f) (m_mid f) *
                  addCharMod (p.1 * p.2) (-(r : ℤ) * a_mid f)‖ ^ 2)
              MeasureTheory.volume (-B_mid p.1 p.2) (B_mid p.1 p.2)) ∧
          (∀ p ∈ Q_hi, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Nat.Coprime p.1 p.2) ∧
          (∀ p ∈ Q_hi, 0 ≤ B_hi p.1 p.2) ∧
          (∀ p ∈ Q_hi, 0 ≤ Λ_max p.1 p.2) ∧
          (∀ p ∈ Q_hi, ∀ β ∈ Set.Icc (-B_hi p.1 p.2) (B_hi p.1 p.2),
            ∀ u ∈ U_hi p.1 p.2, ∀ f ∈ F_hi, ∀ n m : ℕ, n < p.1 → m < p.1 →
              ‖w_hi p.1 p.2 f u β * ∑ xy ∈ S_hi p.1 p.2 f u,
                W_hi p.1 p.2 f u β xy *
                  addCharMod p.1 (-((n : ℤ) * xy.1) - (m : ℤ) * xy.2)‖ ≤
                Λ_max p.1 p.2) ∧
          (∀ f ∈ F_hi, ∀ f' ∈ F_hi, (a_hi f' - a_hi f).natAbs ≤ L_hi) ∧
          (∀ a₀ : ℤ, (F_hi.filter (fun f ↦ a_hi f = a₀)).card ≤ M_a_hi) ∧
          (∀ p ∈ Q_hi,
            IntervalIntegrable
              (fun β ↦ ∑ r ∈ (Finset.range (p.1 * p.2)).filter
                  (fun r ↦ Nat.Coprime r (p.1 * p.2)),
                ‖∑ u ∈ U_hi p.1 p.2, ∑ f ∈ F_hi,
                  w_hi p.1 p.2 f u β * addCharMod (p.1 * p.2) (-(r : ℤ) * a_hi f) *
                    ∑ xy ∈ S_hi p.1 p.2 f u, W_hi p.1 p.2 f u β xy *
                      addCharMod p.1 ((r : ℤ) * (p.2 : ℤ) *
                        (A_hi f * xy.1 ^ 2 + 2 * B_f_hi f * xy.1 * xy.2 +
                          C_f_hi f * xy.2 ^ 2))‖ ^ 2)
              MeasureTheory.volume (-B_hi p.1 p.2) (B_hi p.1 p.2)) ∧
          (∀ n : ℕ, R_N n ≠ 0 → (n : ℤ) ∈ gasketCurvatures v₀) ∧
          (∀ n : ℕ, n < N + 1 →
            IntervalIntegrable (fun θ ↦ T_arc θ * Rhat θ *
              Complex.exp (-2 * Real.pi * Complex.I * (n : ℤ) * θ))
              MeasureTheory.volume 0 1) ∧
          (∀ n : ℕ, n < N + 1 →
            IntervalIntegrable (fun θ ↦ (1 - T_arc θ) * Rhat θ *
              Complex.exp (-2 * Real.pi * Complex.I * (n : ℤ) * θ))
              MeasureTheory.volume 0 1) ∧
          IntervalIntegrable (fun θ ↦ ‖(1 - T_arc θ) * Rhat θ‖ ^ 2)
            MeasureTheory.volume 0 1 ∧
          (∀ n ∈ Finset.Ioc (N / 2) N, (n : ℤ) ∈ admissibleCurvatures v₀ →
            singSeries n = ∏ p ∈ P_n n, f_n n p ∧
            (∀ p ∈ P_n n, 2 ≤ p) ∧
            (∀ p ∈ P_n n ∩ P₀, c₀ ≤ f_n n p) ∧
            (∀ p ∈ P_n n \ P₀, p ∈ n.primeFactors → 1 - 1 / (p : ℝ) ≤ f_n n p) ∧
            (∀ p ∈ P_n n \ P₀, p ∉ n.primeFactors → 1 - 1 / ((p : ℝ) ^ 2) ≤ f_n n p)) ∧
          (∀ n ∈ Finset.Ioc (N / 2) N, (n : ℤ) ∈ admissibleCurvatures v₀ →
            ∃ (F : Finset G) (G₀ : ℕ → Type*) (_ : ∀ q, Fintype (G₀ q))
              (_ : ∀ q, DecidableEq (G₀ q))
              (coset : ∀ q, G → G₀ q) (phase : ∀ q, G₀ q → ℤ) (idx : ℕ → ℕ)
              (val : G → ℝ) (K₀ E_coset : ℝ),
              0 < K₀ ∧ 0 ≤ E_coset ∧
              (∀ q, 1 ≤ q → q < Q₀ → Fintype.card (G₀ q) ≤ q ^ 2) ∧
              (∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q,
                ‖∑ γ ∈ F.filter (fun γ ↦ coset q γ = γ₀),
                    ((hatFuncFT (K₀ / (N : ℝ) * val γ) : ℝ) : ℂ) -
                  (1 / (idx q : ℂ)) * ∑ γ ∈ F,
                    ((hatFuncFT (K₀ / (N : ℝ) * val γ) : ℝ) : ℂ)‖ ≤ E_coset) ∧
              singSeries n ≤ (singularSeriesTrunc Q₀ G₀ phase idx).re ∧
              (Q₀ : ℝ) ^ 4 * (K₀ / (N : ℝ) * E_coset) ≤
                (1 / 2 : ℝ) * singSeries n * archimedeanWeight F val (N : ℝ) K₀ ∧
              c_arch * ((N : ℝ) / K₀) * (N : ℝ) ^ (δ - 1) ≤
                ((F.filter (fun γ ↦ |val γ| < (N : ℝ) / (2 * K₀))).card : ℝ) ∧
              (∑ q ∈ Finset.Ico 1 Q₀,
                ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
                ∑ γ ∈ F,
                  Complex.exp (2 * Real.pi * Complex.I *
                    (((r : ℤ) * phase q (coset q γ) : ℤ) : ℝ) / (q : ℝ)) *
                  ∫ β in (-K₀ / (N : ℝ))..(K₀ / (N : ℝ)),
                    (hatFunc ((N : ℝ) / K₀ * β) : ℂ) *
                      Complex.exp (2 * Real.pi * Complex.I * β * val γ)).re ≤ M_N n) ∧
          (open scoped Classical in
          ∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n : ℕ ↦ (n : ℤ) ∈ admissibleCurvatures v₀),
            |M_N n - (majorArcTerm T_arc Rhat n).re| ≤
              C₂ * (N : ℝ) ^ δ * ((N : ℝ) ^ α) ^ 2 / (N : ℝ) ^ β) ∧
          (∫ θ in (0 : ℝ)..1, ‖1 - T_arc θ‖ ^ 2 * ‖Rhat θ‖ ^ 2 ≤
            ((∑ q ∈ Finset.Ico 1 Q₀,
                ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
                  ∫ β in (-K₀_7 / (N : ℝ))..(K₀_7 / (N : ℝ)), ‖R_q q r β‖ ^ 2) +
              (∑ q ∈ Finset.Ico 1 Q₀,
                ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
                  ∫ β in (K₀_7 / (N : ℝ))..(B_q q), ‖R_q q r β‖ ^ 2) +
              (∑ q ∈ Finset.Ico 1 Q₀,
                ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
                  ∫ β in (-B_q q)..(-K₀_7 / (N : ℝ)), ‖R_q q r β‖ ^ 2)) +
              (∑ p ∈ Q_mid, ∫ β in (-B_mid p.1 p.2)..(B_mid p.1 p.2),
                ∑ r ∈ (Finset.range (p.1 * p.2)).filter
                    (fun r ↦ Nat.Coprime r (p.1 * p.2)),
                  ‖∑ f ∈ F_mid, w_mid p.1 p.2 f β *
                    expSumQuad (A_mid f) (B_f_mid f) (C_f_mid f) p.1
                      ((r : ℤ) * (p.2 : ℤ)) (n_mid f) (m_mid f) *
                    addCharMod (p.1 * p.2) (-(r : ℤ) * a_mid f)‖ ^ 2) +
              (∑ p ∈ Q_hi, ∫ β in (-B_hi p.1 p.2)..(B_hi p.1 p.2),
                ∑ r ∈ (Finset.range (p.1 * p.2)).filter
                    (fun r ↦ Nat.Coprime r (p.1 * p.2)),
                  ‖∑ u ∈ U_hi p.1 p.2, ∑ f ∈ F_hi,
                    w_hi p.1 p.2 f u β * addCharMod (p.1 * p.2) (-(r : ℤ) * a_hi f) *
                      ∑ xy ∈ S_hi p.1 p.2 f u, W_hi p.1 p.2 f u β xy *
                        addCharMod p.1 ((r : ℤ) * (p.2 : ℤ) *
                          (A_hi f * xy.1 ^ 2 + 2 * B_f_hi f * xy.1 * xy.2 +
                            C_f_hi f * xy.2 ^ 2))‖ ^ 2)) ∧
          (4 * C_7 ^ 2 * (Q₀ : ℝ) * U_7 ^ 4 * ((N : ℝ) / K₀_7) * Tdelta1_7 ^ 2 +
              (∑ p ∈ Q_mid, 2 * B_mid p.1 p.2 * W_max p.1 p.2 ^ 2 * (F_mid.card : ℝ) *
                (M_a_mid : ℝ) * (p.1 : ℝ) *
                ((p.2 : ℝ) + 2 * (p.2.divisors.card : ℝ) * (L_mid : ℝ))) +
              (∑ p ∈ Q_hi, 2 * B_hi p.1 p.2 * ((U_hi p.1 p.2).card : ℝ) ^ 2 *
                Λ_max p.1 p.2 ^ 2 * (F_hi.card : ℝ) * (M_a_hi : ℝ) * (p.1 : ℝ) ^ 5 *
                ((p.2 : ℝ) + 2 * (p.2.divisors.card : ℝ) * (L_hi : ℝ))) ≤
            C₃ * ((N + 1 : ℕ) : ℝ) * (N : ℝ) ^ (2 * (δ - 1)) * ((N + 1 : ℕ) : ℝ) ^ (-η)) ∧
          (∑ n ∈ Finset.range (N + 1), |R_N n - (fourierCoeffUnit Rhat n).re| ≤
            C₂ * (N : ℝ) ^ δ * ((N : ℝ) ^ α) ^ 2 / (N : ℝ) ^ β)) :
    MainTheoremStatement v₀ := by
  refine euler_major_arc_three_regime_to_MainTheorem
    (G := G) (J_mid := Unit) (J_hi := Unit)
    v₀ P₀ c₀ c_arch α β δ η ε C₂ C₃
    hc₀_pos hc₀_le hc_arch hη1 hε0 hε1 hε2 hC₂ hC₃ fun hdesc hprim N hN ↦ ?_
  obtain ⟨T_arc, Rhat, R_N, M_N, singSeries, P_n, f_n, Q₀, R_q, B_q, C_7, U_7, K₀_7, Tdelta1_7,
    Q_mid, F_mid, A_mid, B_f_mid, C_f_mid, a_mid, n_mid, m_mid, w_mid, B_mid, W_max,
    L_mid, M_a_mid, Q_hi, U_hi, F_hi, A_hi, B_f_hi, C_f_hi, a_hi, S_hi, W_hi, w_hi,
    B_hi, Λ_max, L_hi, M_a_hi,
    hQ₀, hC_7, hT_7, hK₀_7, hBq, hR_int_in, hR_int_pos, hR_int_neg, hdecay, hdecay0,
    hQ_mid, hB_mid, hW_nn, hW, hdiff_mid, hmult_mid, hint_mid,
    hQ_hi, hB_hi, hΛ_nn, hΛ, hdiff_hi, hmult_hi, hint_hi,
    hGasket, hM_int, hE_int, hE_sq, hSingData, hMajData, hM_l1, hL2_split, htot, hRN_l1⟩ :=
    hdata hdesc hprim N hN
  let I_mid_val : ℝ :=
    ∑ p ∈ Q_mid, ∫ β in (-B_mid p.1 p.2)..(B_mid p.1 p.2),
      ∑ r ∈ (Finset.range (p.1 * p.2)).filter (fun r ↦ Nat.Coprime r (p.1 * p.2)),
        ‖∑ f ∈ F_mid, w_mid p.1 p.2 f β *
          expSumQuad (A_mid f) (B_f_mid f) (C_f_mid f) p.1
            ((r : ℤ) * (p.2 : ℤ)) (n_mid f) (m_mid f) *
          addCharMod (p.1 * p.2) (-(r : ℤ) * a_mid f)‖ ^ 2
  let B_mid_val : ℝ :=
    ∑ p ∈ Q_mid, 2 * B_mid p.1 p.2 * W_max p.1 p.2 ^ 2 * (F_mid.card : ℝ) *
      (M_a_mid : ℝ) * (p.1 : ℝ) * ((p.2 : ℝ) + 2 * (p.2.divisors.card : ℝ) * (L_mid : ℝ))
  let I_hi_val : ℝ :=
    ∑ p ∈ Q_hi, ∫ β in (-B_hi p.1 p.2)..(B_hi p.1 p.2),
      ∑ r ∈ (Finset.range (p.1 * p.2)).filter (fun r ↦ Nat.Coprime r (p.1 * p.2)),
        ‖∑ u ∈ U_hi p.1 p.2, ∑ f ∈ F_hi,
          w_hi p.1 p.2 f u β * addCharMod (p.1 * p.2) (-(r : ℤ) * a_hi f) *
            ∑ xy ∈ S_hi p.1 p.2 f u, W_hi p.1 p.2 f u β xy *
              addCharMod p.1 ((r : ℤ) * (p.2 : ℤ) *
                (A_hi f * xy.1 ^ 2 + 2 * B_f_hi f * xy.1 * xy.2 +
                  C_f_hi f * xy.2 ^ 2))‖ ^ 2
  let B_hi_val : ℝ :=
    ∑ p ∈ Q_hi, 2 * B_hi p.1 p.2 * ((U_hi p.1 p.2).card : ℝ) ^ 2 * Λ_max p.1 p.2 ^ 2 *
      (F_hi.card : ℝ) * (M_a_hi : ℝ) * (p.1 : ℝ) ^ 5 *
      ((p.2 : ℝ) + 2 * (p.2.divisors.card : ℝ) * (L_hi : ℝ))
  refine ⟨T_arc, Rhat, R_N, M_N, singSeries, P_n, f_n, Q₀, R_q, B_q, C_7, U_7, K₀_7, Tdelta1_7,
    {Unit.unit}, {Unit.unit}, fun _ ↦ I_mid_val, fun _ ↦ I_hi_val,
    fun _ ↦ B_mid_val, fun _ ↦ B_hi_val,
    hQ₀, hC_7, hT_7, hK₀_7, hBq, hR_int_in, hR_int_pos, hR_int_neg, hdecay, hdecay0,
    hGasket, hM_int, hE_int, hE_sq, hSingData, hMajData, hM_l1, ?_, ?_, ?_, ?_, hRN_l1⟩
  · simpa [I_mid_val, I_hi_val] using hL2_split
  · intro j hj
    exact dispersion_dyadic_integral_bound Q_mid F_mid A_mid B_f_mid C_f_mid a_mid n_mid m_mid
      w_mid B_mid W_max L_mid M_a_mid hQ_mid hB_mid hW_nn hW hdiff_mid hmult_mid hint_mid
  · intro j hj
    exact thm_9_1_incomplete_dyadic_integral_bound Q_hi U_hi F_hi A_hi B_f_hi C_f_hi a_hi
      S_hi W_hi w_hi B_hi Λ_max L_hi M_a_hi hQ_hi hB_hi hΛ_nn hΛ hdiff_hi hmult_hi hint_hi
  · simpa [B_mid_val, B_hi_val] using htot

/-- **Lemma 4.3 (`lem:spec3`, small-$q$ regime from `lem:spec0` Three-Range Smoothing)**:
Composes `lemma_4_1_spec0_from_threeRange` at each $(g_1, g_2)$ with `lemma_4_3_small_q`
to derive the two-scale small-$q$ counting bound with exponent $\Theta_0 = \delta - \varepsilon/11$.
-/
theorem lemma_4_3_small_q_from_threeRange {Γ Γ₁ Γ₀ : Type*} [DecidableEq Γ]
    (F₁ : Finset Γ₁) (G₀ : Finset Γ₀)
    (satisfies : Γ₁ → Γ₀ → Prop) [∀ g₁, DecidablePred (satisfies g₁)]
    (S_q S_1 : Γ₁ → Γ₀ → Finset Γ) (f_q f_1 : Γ₁ → Γ₀ → Γ → ℂ)
    (h_q h_1 : Γ₁ → Γ₀ → ℝ → Γ → ℂ)
    (S_out_q S_in_q S_bdry_q S_out_1 S_in_1 S_bdry_1 : Γ₁ → Γ₀ → ℝ → Finset Γ)
    (I_q q T₁ T₂ δ ε C₀ C₁ C₂ C_bdry C_mix : ℝ)
    (hq : 0 < q) (hIq : 1 ≤ I_q) (hq_Iq : q ^ 2 ≤ I_q)
    (hT₁ : 0 < T₁) (hT₂ : 1 ≤ T₂) (hε : 0 < ε)
    (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (hC_bdry : 0 ≤ C_bdry) (hC_mix : 0 ≤ C_mix)
    (hF₁ : (F₁.card : ℝ) ≤ C₁ * T₁ ^ δ)
    (hcosets : ∀ g₁ ∈ F₁, ((G₀.filter (satisfies g₁)).card : ℝ) ≤ C₂ * q)
    (hN1 : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁),
      ‖∑ g ∈ S_1 g₁ g₂, f_1 g₁ g₂ g‖ ≤ C₀ * T₂ ^ δ)
    (hcover_q : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁), ∀ η : ℝ, 0 < η → η ≤ 1 →
      S_q g₁ g₂ ⊆ S_out_q g₁ g₂ η ∪ S_in_q g₁ g₂ η ∪ S_bdry_q g₁ g₂ η)
    (hout_q : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁), ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ g ∈ S_out_q g₁ g₂ η, f_q g₁ g₂ g = 0 ∧ h_q g₁ g₂ η g = 0)
    (hin_q : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁), ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ g ∈ S_in_q g₁ g₂ η, f_q g₁ g₂ g = h_q g₁ g₂ η g)
    (hbdry_q : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁), ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ g ∈ S_bdry_q g₁ g₂ η, ‖f_q g₁ g₂ g - h_q g₁ g₂ η g‖ ≤ 2)
    (hcard_q : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁), ∀ η : ℝ, 0 < η → η ≤ 1 →
      ((S_bdry_q g₁ g₂ η).card : ℝ) ≤ C_bdry * (η * T₂ ^ δ + T₂ ^ (δ - ε)))
    (hcover_1 : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁), ∀ η : ℝ, 0 < η → η ≤ 1 →
      S_1 g₁ g₂ ⊆ S_out_1 g₁ g₂ η ∪ S_in_1 g₁ g₂ η ∪ S_bdry_1 g₁ g₂ η)
    (hout_1 : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁), ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ g ∈ S_out_1 g₁ g₂ η, f_1 g₁ g₂ g = 0 ∧ h_1 g₁ g₂ η g = 0)
    (hin_1 : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁), ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ g ∈ S_in_1 g₁ g₂ η, f_1 g₁ g₂ g = h_1 g₁ g₂ η g)
    (hbdry_1 : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁), ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ g ∈ S_bdry_1 g₁ g₂ η, ‖f_1 g₁ g₂ g - h_1 g₁ g₂ η g‖ ≤ 2)
    (hcard_1 : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁), ∀ η : ℝ, 0 < η → η ≤ 1 →
      ((S_bdry_1 g₁ g₂ η).card : ℝ) ≤ C_bdry * (η * T₂ ^ δ + T₂ ^ (δ - ε)))
    (H_q_const H_1_const : Γ₁ → Γ₀ → ℂ)
    (hH_q : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁), ∀ η : ℝ, 0 < η → η ≤ 1 →
      H_q_const g₁ g₂ = ∑ g ∈ S_q g₁ g₂, h_q g₁ g₂ η g)
    (hH_1 : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁), ∀ η : ℝ, 0 < η → η ≤ 1 →
      H_1_const g₁ g₂ = ∑ g ∈ S_1 g₁ g₂, h_1 g₁ g₂ η g)
    (hmix : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁), ∀ η : ℝ, 0 < η → η ≤ 1 →
      ‖H_q_const g₁ g₂ - (1 / (I_q : ℂ)) * H_1_const g₁ g₂‖ ≤
        C_mix * T₂ ^ (δ - ε) * η ^ (-(10 : ℝ))) :
    ∑ g₁ ∈ F₁, ∑ g₂ ∈ G₀.filter (satisfies g₁), ‖∑ g ∈ S_q g₁ g₂, f_q g₁ g₂ g‖ ≤
      C₁ * C₂ * (C₀ / q * (T₁ ^ δ * T₂ ^ δ) +
        (4 * (2 * C_bdry) + C_mix) * q * (T₁ ^ δ * T₂ ^ (δ - ε / 11))) := by
  refine lemma_4_3_small_q F₁ G₀ satisfies
    (fun g₁ g₂ ↦ ‖∑ g ∈ S_q g₁ g₂, f_q g₁ g₂ g‖) q T₁ T₂ δ (δ - ε / 11) C₀ C₁ C₂
    (4 * (2 * C_bdry) + C_mix) hq hT₁ (by linarith) hC₀ hC₂ (by positivity)
    hF₁ hcosets ?_
  intro g₁ hg₁ g₂ hg₂
  have hspec := lemma_4_1_spec0_from_threeRange (S_q g₁ g₂) (S_1 g₁ g₂) (f_q g₁ g₂) (f_1 g₁ g₂)
    (h_q g₁ g₂) (h_1 g₁ g₂) (S_out_q g₁ g₂) (S_in_q g₁ g₂) (S_bdry_q g₁ g₂)
    (S_out_1 g₁ g₂) (S_in_1 g₁ g₂) (S_bdry_1 g₁ g₂) I_q T₂ δ ε C_bdry C_mix
    hIq hT₂ hε hC_bdry
    (hcover_q g₁ hg₁ g₂ hg₂) (hout_q g₁ hg₁ g₂ hg₂) (hin_q g₁ hg₁ g₂ hg₂)
    (hbdry_q g₁ hg₁ g₂ hg₂) (hcard_q g₁ hg₁ g₂ hg₂)
    (hcover_1 g₁ hg₁ g₂ hg₂) (hout_1 g₁ hg₁ g₂ hg₂) (hin_1 g₁ hg₁ g₂ hg₂)
    (hbdry_1 g₁ hg₁ g₂ hg₂) (hcard_1 g₁ hg₁ g₂ hg₂)
    (H_q_const g₁ g₂) (H_1_const g₁ g₂)
    (hH_q g₁ hg₁ g₂ hg₂) (hH_1 g₁ hg₁ g₂ hg₂) (hmix g₁ hg₁ g₂ hg₂)
  have htri : ‖∑ g ∈ S_q g₁ g₂, f_q g₁ g₂ g‖ ≤
      ‖(1 / (I_q : ℂ)) * ∑ g ∈ S_1 g₁ g₂, f_1 g₁ g₂ g‖ +
        ‖∑ g ∈ S_q g₁ g₂, f_q g₁ g₂ g - (1 / (I_q : ℂ)) * ∑ g ∈ S_1 g₁ g₂, f_1 g₁ g₂ g‖ :=
    norm_le_insert' _ _
  have hmain : ‖(1 / (I_q : ℂ)) * ∑ g ∈ S_1 g₁ g₂, f_1 g₁ g₂ g‖ ≤ C₀ * T₂ ^ δ / q ^ 2 := by
    have hIq_pos : 0 < I_q := by linarith
    have hq2_pos : 0 < q ^ 2 := by positivity
    rw [norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hIq_pos.le,
      inv_mul_eq_div]
    calc ‖∑ g ∈ S_1 g₁ g₂, f_1 g₁ g₂ g‖ / I_q
        ≤ (C₀ * T₂ ^ δ) / I_q := div_le_div_of_nonneg_right (hN1 g₁ hg₁ g₂ hg₂) hIq_pos.le
      _ ≤ (C₀ * T₂ ^ δ) / q ^ 2 := div_le_div_of_nonneg_left (by positivity) hq2_pos hq_Iq
  linarith

/-- **Lemma 4.3 (`lem:spec3`, small-$q$ regime from Effective Hyperbolic Ball Counting)**:
Composes `lemma_4_1_spec0_from_h3Ball` (hyperbolic ball shift smoothing + annulus bound) with
`lemma_4_3_small_q` to derive the two-scale small-$q$ congruence counting bound directly from
effective ball counting on $\mathrm{SL}_2(\mathbb{C})$. -/
theorem lemma_4_3_small_q_from_h3Ball {Γ₁ Γ₀ : Type*}
    (F₁ : Finset Γ₁) (G₀ : Finset Γ₀)
    (satisfies : Γ₁ → Γ₀ → Prop) [∀ g₁, DecidablePred (satisfies g₁)]
    (Γ_q Γ_1 : Γ₁ → Γ₀ → Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (g_q g_1 : Γ₁ → Γ₀ → ℝ → Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (w_q w_1 : Γ₁ → Γ₀ → Matrix.SpecialLinearGroup (Fin 2) ℂ → ℂ)
    (N_q N_1 H_q H_1 : Γ₁ → Γ₀ → ℂ)
    (I_q q T₁ R δ Θ₀ C₀ C₁ C₂ C_main C_err C_mix : ℝ)
    (hq : 0 < q) (hIq : 1 ≤ I_q) (hq_Iq : q ^ 2 ≤ I_q)
    (hT₁ : 0 < T₁) (hR : 1 ≤ R)
    (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) (hΘ0 : 0 ≤ Θ₀) (hΘδ : Θ₀ < δ)
    (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (hC_main : 0 ≤ C_main) (hC_err : 0 ≤ C_err) (hC_mix : 0 ≤ C_mix)
    (hF₁ : (F₁.card : ℝ) ≤ C₁ * T₁ ^ δ)
    (hcosets : ∀ g₁ ∈ F₁, ((G₀.filter (satisfies g₁)).card : ℝ) ≤ C₂ * q)
    (hN1 : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁),
      ‖N_1 g₁ g₂‖ ≤ C₀ * (Real.exp R) ^ δ)
    (hw_q : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁), ∀ g ∈ Γ_q g₁ g₂, ‖w_q g₁ g₂ g‖ ≤ 1)
    (hw_1 : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁), ∀ g ∈ Γ_1 g₁ g₂, ‖w_1 g₁ g₂ g‖ ≤ 1)
    (hg_q : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁), ∀ η : ℝ, 0 < η → η ≤ 1 →
      h3Dist (h3Act (g_q g₁ g₂ η) h3Basepoint) h3Basepoint ≤ η)
    (hg_1 : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁), ∀ η : ℝ, 0 < η → η ≤ 1 →
      h3Dist (h3Act (g_1 g₁ g₂ η) h3Basepoint) h3Basepoint ≤ η)
    (hcount_q : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁), ∀ r : ℝ, 0 ≤ r →
      |(((Γ_q g₁ g₂).filter
          (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (hcount_1 : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁), ∀ r : ℝ, 0 ≤ r →
      |(((Γ_1 g₁ g₂).filter
          (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (hH_q : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁), H_q g₁ g₂ = ∑ g ∈ Γ_q g₁ g₂,
      if h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R then w_q g₁ g₂ g else 0)
    (hH_1 : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁), H_1 g₁ g₂ = ∑ g ∈ Γ_1 g₁ g₂,
      if h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R then w_1 g₁ g₂ g else 0)
    (hN_q : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁), ∀ η : ℝ, 0 < η → η ≤ 1 →
      N_q g₁ g₂ = ∑ g ∈ Γ_q g₁ g₂,
        if h3Dist (h3Act (g_q g₁ g₂ η * g) h3Basepoint) h3Basepoint ≤ R then w_q g₁ g₂ g else 0)
    (hN_1 : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁), ∀ η : ℝ, 0 < η → η ≤ 1 →
      N_1 g₁ g₂ = ∑ g ∈ Γ_1 g₁ g₂,
        if h3Dist (h3Act (g_1 g₁ g₂ η * g) h3Basepoint) h3Basepoint ≤ R then w_1 g₁ g₂ g else 0)
    (hmix : ∀ g₁ ∈ F₁, ∀ g₂ ∈ G₀.filter (satisfies g₁), ∀ η : ℝ, 0 < η → η ≤ 1 →
      ‖H_q g₁ g₂ - (1 / (I_q : ℂ)) * H_1 g₁ g₂‖ ≤
        C_mix * (Real.exp R) ^ (δ - (δ - Θ₀)) * η ^ (-(10 : ℝ))) :
    let Y : ℝ := Real.exp R
    let ε : ℝ := δ - Θ₀
    let C_bdry : ℝ := C_main * (Real.exp 2 + 1) * δ + 2 * C_err * Real.exp 2
    ∑ g₁ ∈ F₁, ∑ g₂ ∈ G₀.filter (satisfies g₁), ‖N_q g₁ g₂‖ ≤
      C₁ * C₂ * (C₀ / q * (T₁ ^ δ * Y ^ δ) +
        (4 * C_bdry + C_mix) * q * (T₁ ^ δ * Y ^ (δ - ε / 11))) := by
  intro Y ε C_bdry
  have hY_pos : 0 < Y := Real.exp_pos R
  have hC_bdry : 0 ≤ C_bdry := by positivity
  refine lemma_4_3_small_q F₁ G₀ satisfies (fun g₁ g₂ ↦ ‖N_q g₁ g₂‖) q T₁ Y δ (δ - ε / 11)
    C₀ C₁ C₂ (4 * C_bdry + C_mix) hq hT₁ hY_pos hC₀ hC₂ (by positivity) hF₁ hcosets ?_
  intro g₁ hg₁ g₂ hg₂
  have hspec := lemma_4_1_spec0_from_h3Ball (Γ_q g₁ g₂) (Γ_1 g₁ g₂) (g_q g₁ g₂) (g_1 g₁ g₂)
    (w_q g₁ g₂) (w_1 g₁ g₂) I_q R δ Θ₀ C_main C_err C_mix hIq hR hδ0 hδ2 hΘ0 hΘδ
    hC_main hC_err (hw_q g₁ hg₁ g₂ hg₂) (hw_1 g₁ hg₁ g₂ hg₂)
    (hg_q g₁ hg₁ g₂ hg₂) (hg_1 g₁ hg₁ g₂ hg₂)
    (hcount_q g₁ hg₁ g₂ hg₂) (hcount_1 g₁ hg₁ g₂ hg₂)
    (N_q g₁ g₂) (N_1 g₁ g₂) (H_q g₁ g₂) (H_1 g₁ g₂)
    (hH_q g₁ hg₁ g₂ hg₂) (hH_1 g₁ hg₁ g₂ hg₂)
    (hN_q g₁ hg₁ g₂ hg₂) (hN_1 g₁ hg₁ g₂ hg₂) (hmix g₁ hg₁ g₂ hg₂)
  have htri : ‖N_q g₁ g₂‖ ≤
      ‖(1 / (I_q : ℂ)) * N_1 g₁ g₂‖ + ‖N_q g₁ g₂ - (1 / (I_q : ℂ)) * N_1 g₁ g₂‖ :=
    norm_le_insert' _ _
  have hmain : ‖(1 / (I_q : ℂ)) * N_1 g₁ g₂‖ ≤ C₀ * Y ^ δ / q ^ 2 := by
    have hIq_pos : 0 < I_q := by linarith
    have hq2_pos : 0 < q ^ 2 := by positivity
    rw [norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hIq_pos.le,
      inv_mul_eq_div]
    calc ‖N_1 g₁ g₂‖ / I_q
        ≤ (C₀ * Y ^ δ) / I_q := div_le_div_of_nonneg_right (hN1 g₁ hg₁ g₂ hg₂) hIq_pos.le
      _ ≤ (C₀ * Y ^ δ) / q ^ 2 := div_le_div_of_nonneg_left (by positivity) hq2_pos hq_Iq
  dsimp only at hspec
  linarith

/-- **Large-`q` Lemma 4.3 (`lemma_4_3_large_q`) from `h3Dist` Ball Counting**:
Combines `lemma_4_3_large_q` (via `claim_wStar` mod-`q₀` coset decomposition) with
`lemma_4_1_spec0_from_h3Ball` on each coset `g₀ ∈ G₀ vStar zStar q₀`, eliminating the
abstract `cosetCount` bound in favor of hyperbolic-ball counting and mixing. -/
theorem lemma_4_3_large_q_from_h3Ball {Γ₀ : Type*}
    (S : Finset (Fin 4 → ℤ)) (v : Fin 4 → ℤ) (r : ℤ) (q T₁ : ℕ)
    (hT₁ : 1 ≤ T₁) (hq : 120 * T₁ ^ 4 < q) (hcop : IsCoprime (v 0) (q : ℤ))
    (hbound : ∀ γ ∈ S, ∀ j : Fin 4, (γ j).natAbs ≤ T₁)
    (hcong : ∀ γ ∈ S, (∑ j : Fin 4, γ j * v j) ≡ r [ZMOD q])
    (G₀ : (Fin 4 → ℤ) → ℤ → ℕ → Finset Γ₀)
    (q₀ : ℕ) (hq₀ : 0 < q₀) (R₁ I_q δ Θ₀ C₀ C₂ C_main C_err C_mix : ℝ)
    (hR₁ : 1 ≤ R₁) (hT₁_eq : (T₁ : ℝ) = Real.exp R₁)
    (hIq : 1 ≤ I_q) (hq₀_Iq : (q₀ : ℝ) ^ 2 ≤ I_q)
    (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) (hΘ0 : 0 ≤ Θ₀) (hΘδ : Θ₀ < δ)
    (hC₀ : 0 ≤ C₀) (hC_main : 0 ≤ C_main) (hC_err : 0 ≤ C_err) (hC_mix : 0 ≤ C_mix)
    (Γ_q Γ_1 : (Fin 4 → ℤ) → ℤ → Γ₀ → Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (g_q g_1 : (Fin 4 → ℤ) → ℤ → Γ₀ → ℝ → Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (w_q w_1 : (Fin 4 → ℤ) → ℤ → Γ₀ → Matrix.SpecialLinearGroup (Fin 2) ℂ → ℂ)
    (N_q N_1 H_q H_1 : (Fin 4 → ℤ) → ℤ → Γ₀ → ℂ)
    (hcover : ∀ vStar : Fin 4 → ℤ, vStar ≠ 0 → ∀ zStar : ℤ,
      (∀ γ ∈ S, (∑ j : Fin 4, γ j * vStar j) ≡ zStar [ZMOD q₀]) →
      (S.card : ℝ) ≤ ∑ g₀ ∈ G₀ vStar zStar q₀, ‖N_q vStar zStar g₀‖)
    (hcosets : ∀ vStar : Fin 4 → ℤ, vStar ≠ 0 → ∀ zStar : ℤ,
      ((G₀ vStar zStar q₀).card : ℝ) ≤ C₂ * (q₀ : ℝ))
    (hN1 : ∀ vStar : Fin 4 → ℤ, vStar ≠ 0 → ∀ zStar : ℤ,
      ∀ g₀ ∈ G₀ vStar zStar q₀, ‖N_1 vStar zStar g₀‖ ≤ C₀ * (Real.exp R₁) ^ δ)
    (hw_q : ∀ vStar : Fin 4 → ℤ, vStar ≠ 0 → ∀ zStar : ℤ,
      ∀ g₀ ∈ G₀ vStar zStar q₀, ∀ g ∈ Γ_q vStar zStar g₀, ‖w_q vStar zStar g₀ g‖ ≤ 1)
    (hw_1 : ∀ vStar : Fin 4 → ℤ, vStar ≠ 0 → ∀ zStar : ℤ,
      ∀ g₀ ∈ G₀ vStar zStar q₀, ∀ g ∈ Γ_1 vStar zStar g₀, ‖w_1 vStar zStar g₀ g‖ ≤ 1)
    (hg_q : ∀ vStar : Fin 4 → ℤ, vStar ≠ 0 → ∀ zStar : ℤ,
      ∀ g₀ ∈ G₀ vStar zStar q₀, ∀ η : ℝ, 0 < η → η ≤ 1 →
        h3Dist (h3Act (g_q vStar zStar g₀ η) h3Basepoint) h3Basepoint ≤ η)
    (hg_1 : ∀ vStar : Fin 4 → ℤ, vStar ≠ 0 → ∀ zStar : ℤ,
      ∀ g₀ ∈ G₀ vStar zStar q₀, ∀ η : ℝ, 0 < η → η ≤ 1 →
        h3Dist (h3Act (g_1 vStar zStar g₀ η) h3Basepoint) h3Basepoint ≤ η)
    (hcount_q : ∀ vStar : Fin 4 → ℤ, vStar ≠ 0 → ∀ zStar : ℤ,
      ∀ g₀ ∈ G₀ vStar zStar q₀, ∀ r' : ℝ, 0 ≤ r' →
        |(((Γ_q vStar zStar g₀).filter
            (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r')).card : ℝ) -
          C_main * Real.exp (δ * r')| ≤ C_err * Real.exp (Θ₀ * r'))
    (hcount_1 : ∀ vStar : Fin 4 → ℤ, vStar ≠ 0 → ∀ zStar : ℤ,
      ∀ g₀ ∈ G₀ vStar zStar q₀, ∀ r' : ℝ, 0 ≤ r' →
        |(((Γ_1 vStar zStar g₀).filter
            (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r')).card : ℝ) -
          C_main * Real.exp (δ * r')| ≤ C_err * Real.exp (Θ₀ * r'))
    (hH_q : ∀ vStar : Fin 4 → ℤ, vStar ≠ 0 → ∀ zStar : ℤ,
      ∀ g₀ ∈ G₀ vStar zStar q₀, H_q vStar zStar g₀ = ∑ g ∈ Γ_q vStar zStar g₀,
        if h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R₁ then w_q vStar zStar g₀ g else 0)
    (hH_1 : ∀ vStar : Fin 4 → ℤ, vStar ≠ 0 → ∀ zStar : ℤ,
      ∀ g₀ ∈ G₀ vStar zStar q₀, H_1 vStar zStar g₀ = ∑ g ∈ Γ_1 vStar zStar g₀,
        if h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R₁ then w_1 vStar zStar g₀ g else 0)
    (hN_q : ∀ vStar : Fin 4 → ℤ, vStar ≠ 0 → ∀ zStar : ℤ,
      ∀ g₀ ∈ G₀ vStar zStar q₀, ∀ η : ℝ, 0 < η → η ≤ 1 →
        N_q vStar zStar g₀ = ∑ g ∈ Γ_q vStar zStar g₀,
          if h3Dist (h3Act (g_q vStar zStar g₀ η * g) h3Basepoint) h3Basepoint ≤ R₁
          then w_q vStar zStar g₀ g else 0)
    (hN_1 : ∀ vStar : Fin 4 → ℤ, vStar ≠ 0 → ∀ zStar : ℤ,
      ∀ g₀ ∈ G₀ vStar zStar q₀, ∀ η : ℝ, 0 < η → η ≤ 1 →
        N_1 vStar zStar g₀ = ∑ g ∈ Γ_1 vStar zStar g₀,
          if h3Dist (h3Act (g_1 vStar zStar g₀ η * g) h3Basepoint) h3Basepoint ≤ R₁
          then w_1 vStar zStar g₀ g else 0)
    (hmix : ∀ vStar : Fin 4 → ℤ, vStar ≠ 0 → ∀ zStar : ℤ,
      ∀ g₀ ∈ G₀ vStar zStar q₀, ∀ η : ℝ, 0 < η → η ≤ 1 →
        ‖H_q vStar zStar g₀ - (1 / (I_q : ℂ)) * H_1 vStar zStar g₀‖ ≤
          C_mix * (Real.exp R₁) ^ (δ - (δ - Θ₀)) * η ^ (-(10 : ℝ))) :
    let C_bdry : ℝ := C_main * (Real.exp 2 + 1) * δ + 2 * C_err * Real.exp 2
    (S.card : ℝ) ≤
      C₂ * (q₀ : ℝ) *
        (C₀ * (T₁ : ℝ) ^ δ / (q₀ : ℝ) ^ 2 +
          (4 * C_bdry + C_mix) * (T₁ : ℝ) ^ (δ - (δ - Θ₀) / 11)) := by
  intro C_bdry
  have hC_bdry : 0 ≤ C_bdry := by positivity
  have hCerr_tot : 0 ≤ 4 * C_bdry + C_mix := by positivity
  refine lemma_4_3_large_q S v r q T₁ hT₁ hq hcop hbound hcong G₀
    (fun vStar zStar _q₀ g₀ ↦ ‖N_q vStar zStar g₀‖)
    q₀ hq₀ δ (δ - (δ - Θ₀) / 11) C₀ C₂ (4 * C_bdry + C_mix)
    hC₀ hCerr_tot hcover hcosets ?_
  intro vStar hvStar zStar g₀ hg₀
  have hspec := lemma_4_1_spec0_from_h3Ball
    (Γ_q vStar zStar g₀) (Γ_1 vStar zStar g₀)
    (g_q vStar zStar g₀) (g_1 vStar zStar g₀)
    (w_q vStar zStar g₀) (w_1 vStar zStar g₀)
    I_q R₁ δ Θ₀ C_main C_err C_mix
    hIq hR₁ hδ0 hδ2 hΘ0 hΘδ hC_main hC_err
    (hw_q vStar hvStar zStar g₀ hg₀) (hw_1 vStar hvStar zStar g₀ hg₀)
    (hg_q vStar hvStar zStar g₀ hg₀) (hg_1 vStar hvStar zStar g₀ hg₀)
    (hcount_q vStar hvStar zStar g₀ hg₀) (hcount_1 vStar hvStar zStar g₀ hg₀)
    (N_q vStar zStar g₀) (N_1 vStar zStar g₀) (H_q vStar zStar g₀) (H_1 vStar zStar g₀)
    (hH_q vStar hvStar zStar g₀ hg₀) (hH_1 vStar hvStar zStar g₀ hg₀)
    (hN_q vStar hvStar zStar g₀ hg₀) (hN_1 vStar hvStar zStar g₀ hg₀)
    (hmix vStar hvStar zStar g₀ hg₀)
  have htri : ‖N_q vStar zStar g₀‖ ≤
      ‖(1 / (I_q : ℂ)) * N_1 vStar zStar g₀‖ +
        ‖N_q vStar zStar g₀ - (1 / (I_q : ℂ)) * N_1 vStar zStar g₀‖ :=
    norm_le_insert' _ _
  have hmain : ‖(1 / (I_q : ℂ)) * N_1 vStar zStar g₀‖ ≤
      C₀ * (Real.exp R₁) ^ δ / (q₀ : ℝ) ^ 2 := by
    have hIq_pos : 0 < I_q := by linarith
    have hq₀2_pos : (0 : ℝ) < (q₀ : ℝ) ^ 2 := by positivity
    rw [norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hIq_pos.le,
      inv_mul_eq_div]
    calc ‖N_1 vStar zStar g₀‖ / I_q
        ≤ (C₀ * (Real.exp R₁) ^ δ) / I_q :=
          div_le_div_of_nonneg_right (hN1 vStar hvStar zStar g₀ hg₀) hIq_pos.le
      _ ≤ (C₀ * (Real.exp R₁) ^ δ) / (q₀ : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) hq₀2_pos hq₀_Iq
  dsimp only at hspec
  rw [← hT₁_eq] at hspec hmain
  linarith

/-- **Section 6.1 Major-Arc Coset Equidistribution from `h3Dist` Ball Counting**:
Discharges the `hatFuncFT`-weighted coset equidistribution bound (`E_coset`) required by
`majorArc_singularSeries_approx` and `full_dispersion_circle_method_to_MainTheorem` directly
from `lemma_4_1_spec0_from_h3Ball`, using `0 ≤ hatFuncFT ≤ 1` (`hatFuncFT_nonneg`,
`hatFuncFT_le_one`). -/
theorem majorArc_coset_equidist_from_h3Ball
    (Γ_q Γ_1 : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (g_q g_1 : ℝ → Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (val : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℝ)
    (N K₀ I_q R δ Θ₀ C_main C_err C_mix : ℝ)
    (hIq : 1 ≤ I_q) (hR : 1 ≤ R)
    (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) (hΘ0 : 0 ≤ Θ₀) (hΘδ : Θ₀ < δ)
    (hC_main : 0 ≤ C_main) (hC_err : 0 ≤ C_err)
    (hg_q : ∀ η : ℝ, 0 < η → η ≤ 1 →
      h3Dist (h3Act (g_q η) h3Basepoint) h3Basepoint ≤ η)
    (hg_1 : ∀ η : ℝ, 0 < η → η ≤ 1 →
      h3Dist (h3Act (g_1 η) h3Basepoint) h3Basepoint ≤ η)
    (hcount_q : ∀ r : ℝ, 0 ≤ r →
      |((Γ_q.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (hcount_1 : ∀ r : ℝ, 0 ≤ r →
      |((Γ_1.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (N_q N_1 H_q H_1 : ℂ)
    (hH_q : H_q = ∑ g ∈ Γ_q,
      if h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R
      then ((hatFuncFT (K₀ / N * val g) : ℝ) : ℂ) else 0)
    (hH_1 : H_1 = ∑ g ∈ Γ_1,
      if h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R
      then ((hatFuncFT (K₀ / N * val g) : ℝ) : ℂ) else 0)
    (hN_q : ∀ η : ℝ, 0 < η → η ≤ 1 → N_q = ∑ g ∈ Γ_q,
      if h3Dist (h3Act (g_q η * g) h3Basepoint) h3Basepoint ≤ R
      then ((hatFuncFT (K₀ / N * val g) : ℝ) : ℂ) else 0)
    (hN_1 : ∀ η : ℝ, 0 < η → η ≤ 1 → N_1 = ∑ g ∈ Γ_1,
      if h3Dist (h3Act (g_1 η * g) h3Basepoint) h3Basepoint ≤ R
      then ((hatFuncFT (K₀ / N * val g) : ℝ) : ℂ) else 0)
    (hmix : ∀ η : ℝ, 0 < η → η ≤ 1 →
      ‖H_q - (1 / (I_q : ℂ)) * H_1‖ ≤
        C_mix * (Real.exp R) ^ (δ - (δ - Θ₀)) * η ^ (-(10 : ℝ))) :
    let Y : ℝ := Real.exp R
    let ε : ℝ := δ - Θ₀
    let C_bdry : ℝ := C_main * (Real.exp 2 + 1) * δ + 2 * C_err * Real.exp 2
    ‖N_q - (1 / (I_q : ℂ)) * N_1‖ ≤ (4 * C_bdry + C_mix) * Y ^ (δ - ε / 11) := by
  have hw : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      ‖((hatFuncFT (K₀ / N * val g) : ℝ) : ℂ)‖ ≤ 1 := by
    intro g
    rw [Complex.norm_real, Real.norm_of_nonneg (hatFuncFT_nonneg _)]
    exact hatFuncFT_le_one _
  exact lemma_4_1_spec0_from_h3Ball Γ_q Γ_1 g_q g_1
    (fun g ↦ ((hatFuncFT (K₀ / N * val g) : ℝ) : ℂ))
    (fun g ↦ ((hatFuncFT (K₀ / N * val g) : ℝ) : ℂ))
    I_q R δ Θ₀ C_main C_err C_mix
    hIq hR hδ0 hδ2 hΘ0 hΘδ hC_main hC_err
    (fun g _ ↦ hw g) (fun g _ ↦ hw g)
    hg_q hg_1 hcount_q hcount_1 N_q N_1 H_q H_1 hH_q hH_1 hN_q hN_1 hmix

/-- **Section 6.1 Major-Arc Lower Bound from `h3Dist` Ball Counting & Archimedean Mass**:
Composes `majorArc_coset_equidist_from_h3Ball`, `thm_6_1_major_arc_lower`, and
`archimedeanWeight_ge` to bound the major-arc contribution `fM.re` directly from
hyperbolic-ball counting/mixing, truncated singular-series lower bound `c_S`, and
Archimedean curvature mass `c_arch * (N / K₀) * N ^ (δ - 1)`. -/
theorem majorArc_lower_from_h3Ball_and_arch
    (F : Finset (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (Q₀ : ℕ) (hQ₀ : 1 ≤ Q₀)
    (G₀ : ℕ → Type*) [∀ q, Fintype (G₀ q)] [∀ q, DecidableEq (G₀ q)]
    (coset : ∀ q, Matrix.SpecialLinearGroup (Fin 2) ℂ → G₀ q)
    (phase : ∀ q, G₀ q → ℤ) (idx : ℕ → ℕ)
    (hG₀_card : ∀ q, 1 ≤ q → q < Q₀ → Fintype.card (G₀ q) ≤ q ^ 2)
    (val : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℝ)
    (N K₀ R δ Θ₀ C_main C_err C_mix c_S c_arch : ℝ)
    (hN : 0 < N) (hK₀ : 0 < K₀) (hR : 1 ≤ R)
    (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) (hΘ0 : 0 ≤ Θ₀) (hΘδ : Θ₀ < δ)
    (hC_main : 0 ≤ C_main) (hC_err : 0 ≤ C_err) (hC_mix : 0 ≤ C_mix)
    (hc_S : 0 ≤ c_S)
    (hidx : ∀ q, 1 ≤ q → q < Q₀ → 1 ≤ (idx q : ℝ))
    (g_q g_1 : ∀ q, G₀ q → ℝ → Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (H_q H_1 : ∀ q, G₀ q → ℂ)
    (hg_q : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q, ∀ η : ℝ, 0 < η → η ≤ 1 →
      h3Dist (h3Act (g_q q γ₀ η) h3Basepoint) h3Basepoint ≤ η)
    (hg_1 : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q, ∀ η : ℝ, 0 < η → η ≤ 1 →
      h3Dist (h3Act (g_1 q γ₀ η) h3Basepoint) h3Basepoint ≤ η)
    (hcount_q : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q, ∀ r : ℝ, 0 ≤ r →
      |(((F.filter (fun γ ↦ coset q γ = γ₀)).filter
          (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (hcount_1 : ∀ q, 1 ≤ q → q < Q₀ → ∀ _γ₀ : G₀ q, ∀ r : ℝ, 0 ≤ r →
      |((F.filter (fun g ↦ h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ r)).card : ℝ) -
        C_main * Real.exp (δ * r)| ≤ C_err * Real.exp (Θ₀ * r))
    (hH_q : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q,
      H_q q γ₀ = ∑ g ∈ F.filter (fun γ ↦ coset q γ = γ₀),
        if h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R
        then ((hatFuncFT (K₀ / N * val g) : ℝ) : ℂ) else 0)
    (hH_1 : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q,
      H_1 q γ₀ = ∑ g ∈ F,
        if h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R
        then ((hatFuncFT (K₀ / N * val g) : ℝ) : ℂ) else 0)
    (hN_q : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q, ∀ η : ℝ, 0 < η → η ≤ 1 →
      (∑ g ∈ F.filter (fun γ ↦ coset q γ = γ₀),
          ((hatFuncFT (K₀ / N * val g) : ℝ) : ℂ)) =
        ∑ g ∈ F.filter (fun γ ↦ coset q γ = γ₀),
          if h3Dist (h3Act (g_q q γ₀ η * g) h3Basepoint) h3Basepoint ≤ R
          then ((hatFuncFT (K₀ / N * val g) : ℝ) : ℂ) else 0)
    (hN_1 : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q, ∀ η : ℝ, 0 < η → η ≤ 1 →
      (∑ g ∈ F, ((hatFuncFT (K₀ / N * val g) : ℝ) : ℂ)) =
        ∑ g ∈ F,
          if h3Dist (h3Act (g_1 q γ₀ η * g) h3Basepoint) h3Basepoint ≤ R
          then ((hatFuncFT (K₀ / N * val g) : ℝ) : ℂ) else 0)
    (hmix : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q, ∀ η : ℝ, 0 < η → η ≤ 1 →
      ‖H_q q γ₀ - (1 / (idx q : ℂ)) * H_1 q γ₀‖ ≤
        C_mix * (Real.exp R) ^ (δ - (δ - Θ₀)) * η ^ (-(10 : ℝ)))
    (hS_re : c_S ≤ (singularSeriesTrunc Q₀ G₀ phase idx).re)
    (harch_card : c_arch * (N / K₀) * N ^ (δ - 1) ≤
      ((F.filter (fun γ ↦ |val γ| < N / (2 * K₀))).card : ℝ))
    (herr : let C_bdry : ℝ := C_main * (Real.exp 2 + 1) * δ + 2 * C_err * Real.exp 2
      let E_coset : ℝ := (4 * C_bdry + C_mix) * (Real.exp R) ^ (δ - (δ - Θ₀) / 11)
      (Q₀ : ℝ) ^ 4 * (K₀ / N * E_coset) ≤
        (1 / 2 : ℝ) * c_S * archimedeanWeight F val N K₀) :
    let eMod : ℕ → ℤ → ℂ := fun q a ↦
      Complex.exp (2 * Real.pi * Complex.I * (a : ℝ) / (q : ℝ))
    let fM : ℂ := ∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∑ γ ∈ F, eMod q ((r : ℤ) * phase q (coset q γ)) *
        ∫ β in (-K₀ / N)..(K₀ / N), (hatFunc (N / K₀ * β) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * β * val γ)
    (1 / 5 : ℝ) * c_S * c_arch * N ^ (δ - 1) ≤ fM.re := by
  intro eMod fM
  let C_bdry : ℝ := C_main * (Real.exp 2 + 1) * δ + 2 * C_err * Real.exp 2
  let E_coset : ℝ := (4 * C_bdry + C_mix) * (Real.exp R) ^ (δ - (δ - Θ₀) / 11)
  have hC_bdry : 0 ≤ C_bdry := by positivity
  have hE_nn : 0 ≤ E_coset := by
    dsimp only [E_coset]
    have hexp : 0 ≤ Real.exp R := (Real.exp_pos R).le
    positivity
  have hcoset : ∀ q, 1 ≤ q → q < Q₀ → ∀ γ₀ : G₀ q,
      ‖∑ γ ∈ F.filter (fun γ ↦ coset q γ = γ₀),
          ((hatFuncFT (K₀ / N * val γ) : ℝ) : ℂ) -
        (1 / (idx q : ℂ)) * ∑ γ ∈ F, ((hatFuncFT (K₀ / N * val γ) : ℝ) : ℂ)‖ ≤ E_coset := by
    intro q hq1 hqQ γ₀
    exact majorArc_coset_equidist_from_h3Ball
      (F.filter (fun γ ↦ coset q γ = γ₀)) F
      (g_q q γ₀) (g_1 q γ₀) val N K₀ (idx q : ℝ) R δ Θ₀ C_main C_err C_mix
      (hidx q hq1 hqQ) hR hδ0 hδ2 hΘ0 hΘδ hC_main hC_err
      (hg_q q hq1 hqQ γ₀) (hg_1 q hq1 hqQ γ₀)
      (hcount_q q hq1 hqQ γ₀) (hcount_1 q hq1 hqQ γ₀)
      (∑ g ∈ F.filter (fun γ ↦ coset q γ = γ₀), ((hatFuncFT (K₀ / N * val g) : ℝ) : ℂ))
      (∑ g ∈ F, ((hatFuncFT (K₀ / N * val g) : ℝ) : ℂ))
      (H_q q γ₀) (H_1 q γ₀)
      (hH_q q hq1 hqQ γ₀) (hH_1 q hq1 hqQ γ₀)
      (hN_q q hq1 hqQ γ₀) (hN_1 q hq1 hqQ γ₀)
      (hmix q hq1 hqQ γ₀)
  have hlow := thm_6_1_major_arc_lower F Q₀ hQ₀ G₀ coset phase idx hG₀_card val N K₀
    E_coset c_S hN hK₀ hE_nn hc_S hcoset hS_re herr
  have hpre : 0 ≤ (1 / 5 : ℝ) * c_S * (K₀ / N) := by positivity
  have hcomb : (1 / 5 : ℝ) * c_S * c_arch * N ^ (δ - 1) ≤
      (1 / 5 : ℝ) * c_S * (K₀ / N) *
        ((F.filter (fun γ ↦ |val γ| < N / (2 * K₀))).card : ℝ) := by
    calc (1 / 5 : ℝ) * c_S * c_arch * N ^ (δ - 1)
        = (1 / 5 : ℝ) * c_S * (K₀ / N) * (c_arch * (N / K₀) * N ^ (δ - 1)) := by
          field_simp [hN.ne', hK₀.ne']
      _ ≤ (1 / 5 : ℝ) * c_S * (K₀ / N) *
            ((F.filter (fun γ ↦ |val γ| < N / (2 * K₀))).card : ℝ) :=
          mul_le_mul_of_nonneg_left harch_card hpre
  exact hcomb.trans hlow

end Papers.arxiv_1205_4416
