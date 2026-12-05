module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Erdoğan Şen, Mehmet Acikgoz,
   "A note on the modified q-Dedekind sums", arXiv:1212.5837 (v1),
   https://arxiv.org/abs/1212.5837. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1212_5837.QGenocchi
public import Papers.arxiv_1212_5837.ExtendedDedekindSums

/-!
# Concrete $p$-adic Counterexamples to Literal Formulas in `arXiv:1212.5837v1`

This module constructs compiling counterexamples in the genuine $p$-adic fields $\mathbb{Q}_3$
(with $p = 3$, $q = 4 \in \mathbb{Q}_3$, $\lVert 4 - 1 \rVert_3 = 3^{-1} < 1$) and $\mathbb{Q}_5$
(with $p = 5$, $q = 6 \in \mathbb{Q}_5$, $\lVert 6 - 1 \rVert_5 = 5^{-1} < 1$), at weight
$\alpha = 1$, showing that the literal formulas printed in `arXiv:1212.5837v1` for Equations (4),
(5), (7), (8), the unshifted interpolation series $\widetilde{E}_q^{(\alpha)}$ (line 294), and
Theorem 2.2 (line 486) fail under the paper's standing assumptions.

## Main declarations

* `Papers.arxiv_1212_5837.erratum_eq4_counterexample`: refutes the literal exponent
  $q^{\alpha l x}$ in Equation (4) (`main.tex:206`) at $p = 3, q = 4, \alpha = 1, n = 2, x = 1$.
* `Papers.arxiv_1212_5837.erratum_eq5_counterexample`: refutes the unscaled parameter $q$
  (instead of $q^d$) in Equation (5) (`main.tex:215`) at $p = 5, q = 6, \alpha = 1, n = 2, d = 3,
  x = 0$.
* `Papers.arxiv_1212_5837.erratum_eq7_counterexample`: refutes the weight $(-1)^i$ (instead
  of $(-q)^i$) in Equation (7) (`main.tex:391`) at $p = 3, q = 4, \alpha = 1, m = 3, k = 1,
  x = 0$.
* `Papers.arxiv_1212_5837.erratum_eq8_counterexample`: refutes the weight $(-1)^i$ (instead
  of $(-q^N)^i$) in Equation (8) (`main.tex:409`) at $p = 3, q = 4, \alpha = 1, m = 1, a = 1,
  N = 3$.
* `Papers.arxiv_1212_5837.erratum_interp_unshifted_counterexample`: refutes the unshifted
  Genocchi-number series $\widetilde{E}_q^{(\alpha)}(m, a, N : q^N)$ (`main.tex:294`) as an
  interpolant of $\int_{\mathbb{Z}_p} ([a + N\xi]_{q^\alpha})^m\,\mathrm{d}\mu_{q^N}(\xi)$ at
  $p = 3, q = 4, \alpha = 1, a = 1, N = 3, m = 1$.
* `Papers.arxiv_1212_5837.erratum_theorem22_counterexample`: refutes Theorem 2.2
  (`main.tex:486`) when the factor $\frac{1+q^k}{1+q^{pk}}(-q^k)^{i_0(M)}$ is omitted, at
  $p = 3, q = 4, \alpha = 1, m = 1, h = 1, h' = 1, k = 2$.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1212_5837

/-- Ultrametric unit-ball witness `‖(4 : ℚ_[3]) - 1‖ = 3⁻¹ < 1`. -/
theorem norm_four_sub_one_lt_one_three : ‖(4 : ℚ_[3]) - 1‖ < 1 := by
  have h41 : (4 : ℚ_[3]) - 1 = ((3 : ℕ) : ℚ_[3]) := by norm_num
  rw [h41, Padic.norm_p]
  norm_num

private lemma qInt_four_three :
    QAnalogue.qInt (PadicInt.padicQPow 3 (4 : ℚ_[3]) norm_four_sub_one_lt_one_three 1) 3 =
      (21 : ℚ_[3]) := by
  have h1 : PadicInt.padicQPow 3 (4 : ℚ_[3]) norm_four_sub_one_lt_one_three 1 = 4 := by simp
  rw [h1]
  simp only [QAnalogue.qInt_succ, QAnalogue.qInt_zero]
  norm_num

private lemma weightedQGenocchiNum_four_two :
    weightedQGenocchiNum 3 (by decide) (4 : ℚ_[3]) norm_four_sub_one_lt_one_three 1 2 =
      (-8 / 17 : ℚ) := by
  have hsb := shiftedBracketIntegral_one_eq (p := 3) (by decide)
    norm_four_sub_one_lt_one_three (by norm_num) 0 1
  rw [shiftedBracketIntegral_def] at hsb
  simp only [Nat.cast_zero, Nat.cast_one, one_mul, pow_one] at hsb
  rw [weightedQGenocchiNum_def, weightedQGenocchiPoly_def]
  change (2 : ℚ_[3]) * PadicInt.fermionicQIntegral 3 (by decide) (4 : ℚ_[3])
    norm_four_sub_one_lt_one_three
    ((PadicInt.padicQBracket 3
      (PadicInt.padicQPow 3 (4 : ℚ_[3]) norm_four_sub_one_lt_one_three 1)
      (norm_padicQPow_sub_one_lt_one norm_four_sub_one_lt_one_three 1)).comp
      ⟨fun ξ ↦ 0 + ξ, by fun_prop⟩ ^ 1) = (-8 / 17 : ℚ)
  rw [pow_one, hsb]
  norm_num

private lemma weightedQGenocchiPoly_four_two_one :
    weightedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) norm_four_sub_one_lt_one_three 1 1 2 =
      (2 / 17 : ℚ) := by
  have hsb := shiftedBracketIntegral_one_eq (p := 3) (by decide)
    norm_four_sub_one_lt_one_three (by norm_num) 1 1
  rw [shiftedBracketIntegral_def] at hsb
  simp only [Nat.cast_one, one_mul, pow_one] at hsb
  rw [weightedQGenocchiPoly_def]
  change (2 : ℚ_[3]) * PadicInt.fermionicQIntegral 3 (by decide) (4 : ℚ_[3])
    norm_four_sub_one_lt_one_three
    ((PadicInt.padicQBracket 3
      (PadicInt.padicQPow 3 (4 : ℚ_[3]) norm_four_sub_one_lt_one_three 1)
      (norm_padicQPow_sub_one_lt_one norm_four_sub_one_lt_one_three 1)).comp
      ⟨fun ξ ↦ 1 + ξ, by fun_prop⟩ ^ 1) = (2 / 17 : ℚ)
  rw [pow_one, hsb]
  norm_num

/-- **Counterexample to Equation (4)** (`arXiv:1212.5837v1`, line 206):
the source paper states
$$\widetilde{G}_{n,q}^{(\alpha)}(x) = \sum_{l=0}^n \binom{n}{l} q^{\alpha l x}
\widetilde{G}_{l,q}^{(\alpha)} \left(\frac{1 - q^{\alpha x}}{1 - q^\alpha}\right)^{n-l}$$
with exponent $q^{\alpha l x}$ rather than $q^{\alpha(l-1)x}$. In $\mathbb{Q}_3$ with
$q = 4, \alpha = 1, n = 2, x = 1$, the LHS is $2/17$ whereas the literal RHS is $8/17$. -/
theorem erratum_eq4_counterexample :
    let hq := norm_four_sub_one_lt_one_three
    let u := PadicInt.padicQPow 3 (4 : ℚ_[3]) hq 1
    weightedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) hq 1 1 2 ≠
      ∑ l ∈ Finset.range 3,
        (Nat.choose 2 l : ℚ_[3]) *
          (PadicInt.padicQPow 3 (4 : ℚ_[3]) hq (1 * (l : ℤ_[3]) * 1)) *
          weightedQGenocchiNum 3 (by decide) (4 : ℚ_[3]) hq 1 l *
          ((1 - PadicInt.padicQPow 3 (4 : ℚ_[3]) hq (1 * 1)) / (1 - u)) ^ (2 - l) := by
  intro hq u
  rw [weightedQGenocchiPoly_four_two_one, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hu : u = 4 := by simp [u]
  have hpow0 : PadicInt.padicQPow 3 (4 : ℚ_[3]) hq (1 * ((0 : ℕ) : ℤ_[3]) * 1) = 1 := by simp
  have hpow1 : PadicInt.padicQPow 3 (4 : ℚ_[3]) hq (1 * ((1 : ℕ) : ℤ_[3]) * 1) = 4 := by simp
  have hpow2 : PadicInt.padicQPow 3 (4 : ℚ_[3]) hq (1 * ((2 : ℕ) : ℤ_[3]) * 1) = 16 := by
    have h2 : (1 : ℤ_[3]) * ((2 : ℕ) : ℤ_[3]) * 1 = ((2 : ℕ) : ℤ_[3]) := by ring
    rw [h2, PadicInt.padicQPow_natCast]
    norm_num
  have h11 : PadicInt.padicQPow 3 (4 : ℚ_[3]) hq (1 * 1) = 4 := by simp
  rw [hu, hpow0, hpow1, hpow2, h11, weightedQGenocchiNum_zero, weightedQGenocchiNum_one,
    weightedQGenocchiNum_four_two]
  norm_num

/-- **Counterexample to Equation (5)** (`arXiv:1212.5837v1`, line 215):
the source paper states for odd $d$
$$\widetilde{G}_{n,q}^{(\alpha)}(dx) = \left(\frac{1+q}{1+q^d}\right)
\left(\frac{1-q^{\alpha d}}{1-q^\alpha}\right)^{n-1} \sum_{a=0}^{d-1} q^a (-1)^a
\widetilde{G}_{n,q}^{(\alpha)}\left(x + \frac{a}{d}\right)$$
using parameter $q$ rather than $q^d$ inside $\widetilde{G}_{n,q^d}^{(\alpha)}(x + a/d)$.
In $\mathbb{Q}_5$ with $p = 5, q = 6, \alpha = 1, n = 2, d = 3, x = 0$, the LHS equals $-12/37$,
whereas the literal RHS fails to equal $-12/37$. -/
theorem erratum_eq5_counterexample :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hq : ‖(6 : ℚ_[5]) - 1‖ < 1 := by
      have h61 : (6 : ℚ_[5]) - 1 = ((5 : ℕ) : ℚ_[5]) := by norm_num
      rw [h61, Padic.norm_p]
      norm_num
    let u := PadicInt.padicQPow 5 (6 : ℚ_[5]) hq 1
    weightedQGenocchiPoly 5 (by decide) (6 : ℚ_[5]) hq 1 ((3 : ℕ) * (0 : ℤ_[5])) 2 ≠
      ((1 + (6 : ℚ_[5])) / (1 + (6 : ℚ_[5]) ^ 3)) *
        ((1 - u ^ 3) / (1 - u)) ^ (2 - 1) *
        ∑ a ∈ Finset.range 3,
          (6 : ℚ_[5]) ^ a * (-1 : ℚ_[5]) ^ a *
            weightedQGenocchiPoly 5 (by decide) (6 : ℚ_[5]) hq 1
              ((0 : ℤ_[5]) + PadicInt.ofRat 5 ((a : ℚ) / 3)) 2 := by
  intro _ hq u h_eq
  have hodd := weightedQGenocchiPoly_mul_odd (p := 5) (by decide) hq
    (by decide : Odd 3) (by decide : ¬ 5 ∣ 3) 1 (0 : ℤ_[5]) 2
  rw [hodd] at h_eq
  have hu : u = 6 := by simp [u]
  set c : ℚ_[5] := PadicInt.padicQPow 5 (6 : ℚ_[5]) hq (PadicInt.ofRat 5 (1 / 3))
  have hc3 : c ^ 3 = 6 := by
    calc c ^ 3 = c * (c * c) := by ring
      _ = PadicInt.padicQPow 5 (6 : ℚ_[5]) hq
            (PadicInt.ofRat 5 (1 / 3) + (PadicInt.ofRat 5 (1 / 3) + PadicInt.ofRat 5 (1 / 3))) := by
          rw [← PadicInt.padicQPow_add, ← PadicInt.padicQPow_add]
      _ = PadicInt.padicQPow 5 (6 : ℚ_[5]) hq 1 := by
          congr 1
          apply Subtype.ext
          simp only [PadicInt.coe_add, PadicInt.coe_one]
          rw [PadicInt.coe_ofRat (by norm_num)]
          norm_num
      _ = 6 := by simp
  have hg_form : ∀ (v : ℚ_[5]) (hv : ‖v - 1‖ < 1) (hv1 : v ≠ 1) (z : ℤ_[5]),
      weightedQGenocchiPoly 5 (by decide) v hv 1 z 2 =
        2 * (1 - PadicInt.padicQPow 5 v hv z * ((1 + v) / (1 + v ^ 2))) / (1 - v) := by
    intro v hv hv1 z
    rw [weightedQGenocchiPoly_def]
    change (2 : ℚ_[5]) * PadicInt.fermionicQIntegral 5 (by decide) v hv
      ((PadicInt.padicQBracket 5 (PadicInt.padicQPow 5 v hv 1)
        (norm_padicQPow_sub_one_lt_one hv 1)).comp
        ⟨fun ξ ↦ z + ξ, by fun_prop⟩ ^ 1) =
      2 * (1 - PadicInt.padicQPow 5 v hv z * ((1 + v) / (1 + v ^ 2))) / (1 - v)
    rw [pow_one]
    have h1v : 1 - v ≠ 0 := sub_ne_zero.mpr hv1.symm
    have h1v1 : 1 + v ≠ 0 := by
      simpa only [zpow_one] using PadicInt.one_add_zpow_ne_zero (p := 5) (by decide) hv 1
    have hmul : (1 - v) * PadicInt.fermionicQIntegral 5 (by decide) v hv
        ((PadicInt.padicQBracket 5 (PadicInt.padicQPow 5 v hv 1)
          (norm_padicQPow_sub_one_lt_one hv 1)).comp
          ⟨fun ξ ↦ z + ξ, by fun_prop⟩) =
        1 - PadicInt.padicQPow 5 v hv z * ((1 + v) / (1 + v ^ 2)) := by
      rw [← smul_eq_mul, ← map_smul]
      have hfn : (1 - v) •
          ((PadicInt.padicQBracket 5 (PadicInt.padicQPow 5 v hv 1)
            (norm_padicQPow_sub_one_lt_one hv 1)).comp
            ⟨fun ξ ↦ z + ξ, by fun_prop⟩) =
          (1 : C(ℤ_[5], ℚ_[5])) -
            (PadicInt.padicQPow 5 v hv z) • (PadicInt.padicQPow 5 v hv) := by
        ext ξ
        simp only [ContinuousMap.smul_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
          ContinuousMap.sub_apply, ContinuousMap.one_apply, smul_eq_mul]
        have hv1_pow : PadicInt.padicQPow 5 v hv 1 = v := by simp
        have hbr := PadicInt.one_sub_mul_padicQBracket (p := 5) v hv (z + ξ)
        have hbr' : PadicInt.padicQBracket 5 (PadicInt.padicQPow 5 v hv 1)
            (norm_padicQPow_sub_one_lt_one hv 1) (z + ξ) =
            PadicInt.padicQBracket 5 v hv (z + ξ) := by simp only [hv1_pow]
        rw [hbr', hbr, PadicInt.padicQPow_add]
      have hc1 : ‖(1 : ℚ_[5]) - 1‖ < 1 := by simp
      have h1_eq : (1 : C(ℤ_[5], ℚ_[5])) = PadicInt.padicQPow 5 (1 : ℚ_[5]) hc1 := by
        ext ξ; simp [PadicInt.padicQPow_one_left]
      rw [hfn, h1_eq, map_sub, map_smul, smul_eq_mul,
        PadicInt.fermionicQIntegral_padicQPow (by decide) hv hc1,
        PadicInt.fermionicQIntegral_padicQPow (by decide) hv hv]
      simp only [mul_one, div_self h1v1, sq]
    have hdiv : PadicInt.fermionicQIntegral 5 (by decide) v hv
        ((PadicInt.padicQBracket 5 (PadicInt.padicQPow 5 v hv 1)
          (norm_padicQPow_sub_one_lt_one hv 1)).comp
          ⟨fun ξ ↦ z + ξ, by fun_prop⟩) =
        (1 - PadicInt.padicQPow 5 v hv z * ((1 + v) / (1 + v ^ 2))) / (1 - v) :=
      (eq_div_iff h1v).mpr (by rw [mul_comm]; exact hmul)
    rw [hdiv, mul_div_assoc]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h_eq
  rw [hg_form ((6 : ℚ_[5]) ^ 3) (norm_pow_sub_one_lt_one hq 3) (by norm_num),
    hg_form ((6 : ℚ_[5]) ^ 3) (norm_pow_sub_one_lt_one hq 3) (by norm_num),
    hg_form ((6 : ℚ_[5]) ^ 3) (norm_pow_sub_one_lt_one hq 3) (by norm_num),
    hg_form (6 : ℚ_[5]) hq (by norm_num), hg_form (6 : ℚ_[5]) hq (by norm_num),
    hg_form (6 : ℚ_[5]) hq (by norm_num)] at h_eq
  have hz0 : PadicInt.ofRat 5 (0 / 3) = 0 := by simp
  have hz2 : PadicInt.ofRat 5 (2 / 3) =
      PadicInt.ofRat 5 (1 / 3) + PadicInt.ofRat 5 (1 / 3) := by
    apply Subtype.ext
    simp only [PadicInt.coe_add]
    rw [PadicInt.coe_ofRat (by norm_num), PadicInt.coe_ofRat (by norm_num)]
    norm_num
  have hp0 : PadicInt.padicQPow 5 (6 : ℚ_[5]) hq 0 = 1 := PadicInt.padicQPow_zero _ _
  have hp1 : PadicInt.padicQPow 5 (6 : ℚ_[5]) hq (PadicInt.ofRat 5 (1 / 3)) = c := rfl
  have hp2 : PadicInt.padicQPow 5 (6 : ℚ_[5]) hq
      (PadicInt.ofRat 5 (1 / 3) + PadicInt.ofRat 5 (1 / 3)) = c ^ 2 := by
    rw [PadicInt.padicQPow_add, sq]
  have hp3_0 : PadicInt.padicQPow 5 ((6 : ℚ_[5]) ^ 3) (norm_pow_sub_one_lt_one hq 3) 0 = 1 :=
    PadicInt.padicQPow_zero _ _
  have hp3_1 : PadicInt.padicQPow 5 ((6 : ℚ_[5]) ^ 3) (norm_pow_sub_one_lt_one hq 3)
      (PadicInt.ofRat 5 (1 / 3)) = 6 := by
    calc PadicInt.padicQPow 5 ((6 : ℚ_[5]) ^ 3) (norm_pow_sub_one_lt_one hq 3)
          (PadicInt.ofRat 5 (1 / 3))
      _ = PadicInt.padicQPow 5 (PadicInt.padicQPow 5 (6 : ℚ_[5]) hq (3 : ℕ))
            (norm_padicQPow_sub_one_lt_one hq (3 : ℕ)) (PadicInt.ofRat 5 (1 / 3)) := by
          simp only [PadicInt.padicQPow_natCast]
      _ = PadicInt.padicQPow 5 (6 : ℚ_[5]) hq ((3 : ℕ) * PadicInt.ofRat 5 (1 / 3)) :=
          padicQPow_padicQPow hq (3 : ℕ) (PadicInt.ofRat 5 (1 / 3))
      _ = PadicInt.padicQPow 5 (6 : ℚ_[5]) hq 1 := by
          congr 1
          apply Subtype.ext
          simp only [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_one]
          rw [PadicInt.coe_ofRat (by norm_num)]
          norm_num
      _ = 6 := by simp
  have hp3_2 : PadicInt.padicQPow 5 ((6 : ℚ_[5]) ^ 3) (norm_pow_sub_one_lt_one hq 3)
      (PadicInt.ofRat 5 (1 / 3) + PadicInt.ofRat 5 (1 / 3)) = 36 := by
    rw [PadicInt.padicQPow_add, hp3_1]
    norm_num
  have hq3 : QAnalogue.qInt (PadicInt.padicQPow 5 (6 : ℚ_[5]) hq 1) 3 = (43 : ℚ_[5]) := by
    have h1 : PadicInt.padicQPow 5 (6 : ℚ_[5]) hq 1 = 6 := by simp
    rw [h1]
    simp only [QAnalogue.qInt_succ, QAnalogue.qInt_zero]
    norm_num
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h_eq
  rw [hq3, hu, hz0, hz2, hp0, hp1, hp2, hp3_0, hp3_1, hp3_2] at h_eq
  let A : ℚ := -61562464534863 / 147995116
  let B : ℚ := 20520821511621 / 295990232
  let C : ℚ := 546426526297815 / 295990232
  have hpoly : (A : ℚ_[5]) * c ^ 2 + (B : ℚ_[5]) * c + (C : ℚ_[5]) = 0 := by
    dsimp only [A, B, C]
    linear_combination (795380678745 / 7225568 : ℚ_[5]) * h_eq
  have hc_lin : ((B ^ 2 - A * C : ℚ) : ℚ_[5]) * c + ((B * C - 6 * A ^ 2 : ℚ) : ℚ_[5]) = 0 := by
    dsimp only [A, B, C]
    linear_combination ((B : ℚ_[5]) - (A : ℚ_[5]) * c) * hpoly + (A : ℚ_[5]) ^ 2 * hc3
  have hc_val : c = ((-(B * C - 6 * A ^ 2) / (B ^ 2 - A * C) : ℚ) : ℚ_[5]) := by
    dsimp only [A, B, C]
    linear_combination (1 / ((B ^ 2 - A * C : ℚ) : ℚ_[5])) * hc_lin
  rw [hc_val] at hc3
  norm_num [A, B, C] at hc3

/-- **Counterexample to Equation (7)** (`arXiv:1212.5837v1`, line 391):
the source paper writes weight $(-1)^i$ instead of $(-q)^i$ (and omits the parity condition
that $m$ is odd). In $\mathbb{Q}_3$ with $q = 4, \alpha = 1, m = 3, k = 1, x = 0$, the LHS is
$-4/17$, whereas the literal RHS with $(-1)^i$ equals $-446431/1431655767 \ne -4/17$. -/
theorem erratum_eq7_counterexample :
    let hq := norm_four_sub_one_lt_one_three
    let u := PadicInt.padicQPow 3 (4 : ℚ_[3]) hq 1
    shiftedBracketIntegral 3 (by decide) (4 : ℚ_[3]) hq 1 1 0 1 ≠
      (QAnalogue.qInt u 3) ^ 1 * ((1 + (4 : ℚ_[3])) / (1 + (4 : ℚ_[3]) ^ 3)) *
        ∑ i ∈ Finset.range 3,
          (-1 : ℚ_[3]) ^ i *
            shiftedBracketIntegral 3 (by decide) ((4 : ℚ_[3]) ^ 3)
              (norm_pow_sub_one_lt_one hq 3) 1 1 (0 + i) 3 := by
  intro hq u
  rw [qInt_four_three, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  rw [shiftedBracketIntegral_one_eq (by decide) hq (by norm_num) 0 1,
    shiftedBracketIntegral_one_eq (by decide) (norm_pow_sub_one_lt_one hq 3)
      (by norm_num) (0 + 0) 3,
    shiftedBracketIntegral_one_eq (by decide) (norm_pow_sub_one_lt_one hq 3)
      (by norm_num) (0 + 1) 3,
    shiftedBracketIntegral_one_eq (by decide) (norm_pow_sub_one_lt_one hq 3)
      (by norm_num) (0 + 2) 3]
  norm_num

/-- **Counterexample to Equation (8)** (`arXiv:1212.5837v1`, line 409):
the source paper writes weight $(-1)^i$ instead of $(-q^N)^i$. In $\mathbb{Q}_3$ with
$q = 4, \alpha = 1, m = 1, a = 1, N = 3$, the LHS equals $1279/4097$, whereas the literal RHS
with $(-1)^i$ gives a distinct rational value. -/
theorem erratum_eq8_counterexample :
    let hq := norm_four_sub_one_lt_one_three
    shiftedBracketIntegral 3 (by decide) (4 : ℚ_[3]) hq 1 1 1 3 ≠
      ((1 + (4 : ℚ_[3]) ^ 3) / (1 + (4 : ℚ_[3]) ^ (3 * 3))) *
        ∑ i ∈ Finset.range 3,
          (-1 : ℚ_[3]) ^ i *
            shiftedBracketIntegral 3 (by decide) (4 : ℚ_[3]) hq 1 1 (1 + i * 3) (3 * 3) := by
  intro hq
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  rw [shiftedBracketIntegral_one_eq (by decide) hq (by norm_num) 1 3,
    shiftedBracketIntegral_one_eq (by decide) hq (by norm_num) (1 + 0 * 3) (3 * 3),
    shiftedBracketIntegral_one_eq (by decide) hq (by norm_num) (1 + 1 * 3) (3 * 3),
    shiftedBracketIntegral_one_eq (by decide) hq (by norm_num) (1 + 2 * 3) (3 * 3)]
  norm_num

/-- **Counterexample to the unshifted interpolation series $\widetilde{E}_q^{(\alpha)}$**
(`arXiv:1212.5837v1`, line 294 & line 303):
the literal series `padicModifiedEulerInterp` uses $\widetilde{G}_{j, q^N}^{(\alpha)}$ (unshifted
index $j$) rather than $\widetilde{G}_{j+1, q^N}^{(\alpha)} / (j + 1)$. In $\mathbb{Q}_3$ with
$q = 4, \alpha = 1, a = 1, N = 3, m = 1$ (where $(3 - 1) \mid (1 + 1)$), the literal series
evaluates to $84$ while the target integral `shiftedBracketIntegral` equals $1279/4097$. -/
theorem erratum_interp_unshifted_counterexample :
    let hq := norm_four_sub_one_lt_one_three
    padicModifiedEulerInterp 3 (by decide) (4 : ℚ_[3]) hq 1 1 3 (by decide) ((1 : ℕ) : ℤ_[3]) ≠
      shiftedBracketIntegral 3 (by decide) (4 : ℚ_[3]) hq 1 1 1 3 := by
  intro hq
  rw [padicModifiedEulerInterp_natCast_eq_sum (by decide) hq 1 (by decide)
      (by decide : (3 - 1) ∣ (1 + 1)),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    weightedQGenocchiNum_zero, weightedQGenocchiNum_one,
    shiftedBracketIntegral_one_eq (by decide) hq (by norm_num) 1 3]
  have h1 : PadicInt.padicQPow 3 (4 : ℚ_[3]) hq 1 = 4 := by simp
  rw [h1]
  simp only [QAnalogue.qInt_succ, QAnalogue.qInt_zero]
  norm_num

/-- **Counterexample to Theorem 2.2** (`arXiv:1212.5837v1`, line 486):
Theorem 2.2 omits the factor $\frac{1 + q^k}{1 + q^{pk}} (-q^k)^{i_0(M)}$ on the second sum
(where $i_0(M) = (p((h'M) \bmod k) - ((hM) \bmod k)) / k$). In $\mathbb{Q}_3$ with
$q = 4, \alpha = 1, m = 1, h = 1, h' = 1, k = 2$ (where $3 \cdot 1 \equiv 1 \pmod 2$ and
$i_0(1) = (3 \cdot 1 - 1)/2 = 1$), the true value `padicQDedekindSum` differs from the literal
RHS of Theorem 2.2. -/
theorem erratum_theorem22_counterexample :
    let hq := norm_four_sub_one_lt_one_three
    let u := PadicInt.padicQPow 3 (4 : ℚ_[3]) hq 1
    @padicQDedekindSum 3 ⟨by decide⟩ (by decide) ℚ_[3] _ _ _ _
      (4 : ℚ_[3]) hq 1 (1 : ℤ_[3]) 1 2 ≠
      QAnalogue.qInt u 2 *
        @higherOrderQDedekindSum 3 ⟨by decide⟩ (by decide) ℚ_[3] _ _ _ _
          (4 : ℚ_[3]) hq 1 1 1 2 -
      (QAnalogue.qInt u 2) ^ (1 + 1) *
        (QAnalogue.qInt (PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ 3)
          (norm_pow_sub_one_lt_one hq 3) 1) 2 / QAnalogue.qInt u 2) *
        @higherOrderQDedekindSum 3 ⟨by decide⟩ (by decide) ℚ_[3] _ _ _ _
          ((4 : ℚ_[3]) ^ 3) (norm_pow_sub_one_lt_one hq 3) 1 1 1 2 := by
  intro hq u
  have heval := padicQDedekindSum_three_witness_eval
  dsimp only at heval
  rw [heval]
  have hIcc : Finset.Icc 1 (2 - 1) = {1} := by decide
  rw [higherOrderQDedekindSum_def, higherOrderQDedekindSum_def, hIcc, Finset.sum_singleton,
    Finset.sum_singleton]
  have hu : u = 4 := by simp [u]
  have hu3 : PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ 3) (norm_pow_sub_one_lt_one hq 3) 1 = 64 := by
    have h1 : PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ 3) (norm_pow_sub_one_lt_one hq 3) 1 =
        (4 : ℚ_[3]) ^ 3 := by simp
    rw [h1]; norm_num
  have hq2 : QAnalogue.qInt u 2 = 5 := by
    rw [hu]; simp only [QAnalogue.qInt_succ, QAnalogue.qInt_zero]; norm_num
  have hq1 : QAnalogue.qInt u 1 = 1 := by
    rw [hu]; simp only [QAnalogue.qInt_succ, QAnalogue.qInt_zero]; norm_num
  have hq3_2 : QAnalogue.qInt (PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ 3)
      (norm_pow_sub_one_lt_one hq 3) 1) 2 = 65 := by
    rw [hu3]; simp only [QAnalogue.qInt_succ, QAnalogue.qInt_zero]; norm_num
  have hq3_1 : QAnalogue.qInt (PadicInt.padicQPow 3 ((4 : ℚ_[3]) ^ 3)
      (norm_pow_sub_one_lt_one hq 3) 1) 1 = 1 := by
    rw [hu3]; simp only [QAnalogue.qInt_succ, QAnalogue.qInt_zero]; norm_num
  rw [hq2, hq1, hq3_2, hq3_1,
    shiftedBracketIntegral_one_eq (by decide) hq (by norm_num) ((1 * 1) % 2) 2,
    shiftedBracketIntegral_one_eq (by decide) (norm_pow_sub_one_lt_one hq 3)
      (by norm_num) ((1 * 1) % 2) 2]
  norm_num

end Papers.arxiv_1212_5837
