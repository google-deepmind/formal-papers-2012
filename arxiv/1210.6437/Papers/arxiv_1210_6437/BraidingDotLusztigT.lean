/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.BraidingDotSerre

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lusztig's Braid Group Generators $T''_{i,-1}$ and $T_i$ in $\dot{U}^n(\mathfrak{gl}_m)$

Formalizes the definitions, Lemma 6.1.1 (`le:singlesum`), and base-case specializations of §6.1
of Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`):

1. Lusztig's element $T''_{i,-1} \mathbf{1}_{\underline{k}}$ (`lusztigT''`, Eq. (6.2)
   `eq:temp3`), as a morphism $\underline{k} \to \underline{l}$ for an arbitrary pair of weights
   which vanishes unless $\underline{l} = s_i(\underline{k})$ (`lusztigT''_eq_zero`).
2. **Lemma 6.1.1 (`le:singlesum`)** in both orders (`lusztigT''_eq_sum_divF_comp_divE` and
   `lusztigT''_eq_sum_divE_comp_divF`), proved from the relations (4.1) and (4.5) and the
   $q$-binomial alternating sum identity `qBinom_alt_sum`. The index set
   $\{(a, b) : a, b \ge 0,\ -a + b = p\}$ of the sum is parametrized by
   $s \mapsto (s + \max(-p, 0), s + \max(p, 0))$. The same sums over a square
   $0 \le a, b \le N$ are `lusztigT''_eq_sum_sum_divF_comp_divE` and
   `lusztigT''_eq_sum_sum_divE_comp_divF`.
3. The rescaled generator $T_i \mathbf{1}_{\underline{k}}$ (`braidGenT`) and its values when
   one of the two strands is zero (`braidGenT_zero_left`, `braidGenT_zero_right`).

The single-sum formula of Lemma 6.1.1 is the form in which $T_i$ is compared with the $R$-matrix
in Theorem 6.2.1 (`BraidingDotSingleSum`, `BraidingDotStandardBraid`), and it is the formula that
Corollary 6.2.3 transports to the spider.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

/-! ### Lusztig's $T''_{i,-1}$, Lemma 6.1.1 (`le:singlesum`), and $T_i$ -/

section LusztigT

open DotUqGlTrunc

variable {K : Type u} [Field K] {q : K} {m n : ℕ}

/-- Lusztig's braiding element $T''_{i,-1} \mathbf{1}_{\underline{k}} = \sum_{-a + b - c =
\langle \underline{k}, \alpha_i \rangle} (-1)^b q^{ac - b} E_i^{(a)} F_i^{(b)} E_i^{(c)}
\mathbf{1}_{\underline{k}}$ of $\dot{U}^n(\mathfrak{gl}_m)$ (Eq. (6.2) `eq:temp3` of
`arXiv:1210.6437v4`), as a morphism $\underline{k} \to \underline{l}$ for an arbitrary pair of
weights. It is zero unless $\underline{l} = s_i(\underline{k})$ (`lusztigT''_eq_zero`). The sum
is finite because $E_i^{(r)}$ and $F_i^{(r)}$ vanish in $\dot{U}^n(\mathfrak{gl}_m)$ for
$r > n$. -/
def lusztigT'' (i : Fin (m - 1)) (k l : GlWeight m) :
    dotTruncObj (q := q) m n k ⟶ dotTruncObj m n l :=
  ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1),
    ∑ c ∈ range (n + 1) with -(a : ℤ) + b - (c : ℕ) = weightPairing k i,
      ((-1 : K) ^ b * q ^ ((a : ℤ) * (c : ℤ) - (b : ℤ))) •
        (divE i c k (k + c • simpleRoot i) ≫
          divF i b (k + c • simpleRoot i) (k + c • simpleRoot i - b • simpleRoot i) ≫
          divE i a (k + c • simpleRoot i - b • simpleRoot i) l)

/-- The defining formula (6.2) of `arXiv:1210.6437v4` for
$T''_{i,-1} \mathbf{1}_{\underline{k}}$. -/
theorem lusztigT''_def (i : Fin (m - 1)) (k l : GlWeight m) :
    lusztigT'' (q := q) (n := n) i k l =
      ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1),
        ∑ c ∈ range (n + 1) with -(a : ℤ) + b - (c : ℕ) = weightPairing k i,
          ((-1 : K) ^ b * q ^ ((a : ℤ) * (c : ℤ) - (b : ℤ))) •
            (divE i c k (k + c • simpleRoot i) ≫
              divF i b (k + c • simpleRoot i) (k + c • simpleRoot i - b • simpleRoot i) ≫
              divE i a (k + c • simpleRoot i - b • simpleRoot i) l) := by
  rfl

/-- Eq. (6.2) of `arXiv:1210.6437v4` with the constraint
$-a + b - c = \langle \underline{k}, \alpha_i \rangle$ written as a condition on the summand. -/
private theorem lusztigT''_eq_sum_ite (i : Fin (m - 1)) (k l : GlWeight m) :
    lusztigT'' (q := q) (n := n) i k l =
      ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1),
        if -(a : ℤ) + (b : ℤ) - (c : ℤ) = weightPairing k i then
          ((-1 : K) ^ b * q ^ ((a : ℤ) * (c : ℤ) - (b : ℤ))) •
            (divE i c k (k + c • simpleRoot i) ≫
              divF i b (k + c • simpleRoot i) (k + c • simpleRoot i - b • simpleRoot i) ≫
              divE i a (k + c • simpleRoot i - b • simpleRoot i) l)
        else 0 := by
  simp only [lusztigT'', sum_filter]

/-- $T''_{i,-1} \mathbf{1}_{\underline{k}} : \underline{k} \to \underline{l}$ vanishes unless
$\underline{l} = s_i(\underline{k})$: every summand of Eq. (6.2) of `arXiv:1210.6437v4` has
target $s_i(\underline{k})$. -/
theorem lusztigT''_eq_zero (i : Fin (m - 1)) {k l : GlWeight m} (h : l ≠ swapWeight i k) :
    lusztigT'' (q := q) (n := n) i k l = 0 := by
  rw [lusztigT''_eq_sum_ite]
  refine sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦ sum_eq_zero fun c _ ↦ ?_
  split_ifs with hw
  · rw [divE_eq_zero i a fun hl ↦ h (hl.trans (swapWeight_eq_triple i k hw)),
      Limits.comp_zero, Limits.comp_zero, smul_zero]
  · rfl

/-- When $-a + b = \langle \underline{k}, \alpha_i \rangle$, the relation (4.1) of
`arXiv:1210.6437v4` has a single term: $E_i^{(a)} F_i^{(b)} \mathbf{1}_{\underline{k}} =
F_i^{(b)} E_i^{(a)} \mathbf{1}_{\underline{k}}$. -/
theorem divF_comp_divE_of_weightPairing_eq (i : Fin (m - 1))
    {a b : ℕ} {k : GlWeight m} (l : GlWeight m)
    (h : -(a : ℤ) + (b : ℤ) = weightPairing k i) :
    divF (q := q) (n := n) i b k (k - b • simpleRoot i) ≫ divE i a (k - b • simpleRoot i) l =
      divE i a k (k + a • simpleRoot i) ≫ divF i b (k + a • simpleRoot i) l := by
  rw [divF_comp_divE i a b l rfl, show weightPairing k i + (a : ℤ) - (b : ℤ) = ((0 : ℕ) : ℤ) by
    rw [← h]; simp, Finset.sum_eq_single 0]
  · simp only [qBinom_zero_right, one_smul, Nat.sub_zero]
  · intro t _ ht
    rw [qBinom_natCast_eq_zero_of_lt q (Nat.pos_of_ne_zero ht), zero_smul]
  · intro h0
    exact absurd (mem_range.mpr (Nat.succ_pos _)) h0

/-- The word $E_i^{(a)} F_i^{(b)} E_i^{(c)} \mathbf{1}_{\underline{k}}$ expanded in the words
$F_i^{(B)} E_i^{(A)} \mathbf{1}_{\underline{k}}$, by the relations (4.1) and (4.5) of
`arXiv:1210.6437v4`. -/
private theorem divE_comp_divF_comp_divE (i : Fin (m - 1)) (a b c : ℕ) (k l : GlWeight m) :
    divE (q := q) (n := n) i c k (k + c • simpleRoot i) ≫
        divF i b (k + c • simpleRoot i) (k + c • simpleRoot i - b • simpleRoot i) ≫
        divE i a (k + c • simpleRoot i - b • simpleRoot i) l =
      ∑ t ∈ range (min a b + 1),
        (qBinom q (weightPairing k i + 2 * (c : ℤ) + (a : ℤ) - (b : ℤ)) t *
            qBinom q ((c + (a - t) : ℕ) : ℤ) c) •
          (divE i (c + (a - t)) k (k + (c + (a - t)) • simpleRoot i) ≫
            divF i (b - t) (k + (c + (a - t)) • simpleRoot i) l) := by
  rw [divF_comp_divE i a b l rfl, Preadditive.comp_sum, weightPairing_add_simpleRoot]
  refine sum_congr rfl fun t _ ↦ ?_
  have hw : k + c • simpleRoot i + (a - t) • simpleRoot i =
      k + (c + (a - t)) • simpleRoot i := by
    rw [add_smul, add_assoc]
  rw [Linear.comp_smul, divE_comp_divE_assoc i c (a - t) _ rfl, Linear.smul_comp, smul_smul, hw]

/-- Eq. (6.2) of `arXiv:1210.6437v4` with each word $E_i^{(a)} F_i^{(b)} E_i^{(c)}$ expanded in
the words $F_i^{(b - t)} E_i^{(a + c - t)}$. -/
private theorem lusztigT''_eq_sum_quad (i : Fin (m - 1))
    (k l : GlWeight m) :
    lusztigT'' (q := q) (n := n) i k l =
      ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1), ∑ t ∈ range (n + 1),
        if -(a : ℤ) + (b : ℤ) - (c : ℤ) = weightPairing k i ∧ t ≤ a ∧ t ≤ b ∧ t ≤ c ∧
            a + c - t ≤ n then
          ((-1 : K) ^ b * q ^ ((a : ℤ) * (c : ℤ) - (b : ℤ)) * qBinom q (c : ℤ) t *
              qBinom q ((a + c - t : ℕ) : ℤ) c) •
            (divE i (a + c - t) k (k + (a + c - t) • simpleRoot i) ≫
              divF i (b - t) (k + (a + c - t) • simpleRoot i) l)
        else 0 := by
  rw [lusztigT''_eq_sum_ite]
  refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ sum_congr rfl fun c hc ↦ ?_
  simp only [mem_range] at ha hb hc
  by_cases h : -(a : ℤ) + (b : ℤ) - (c : ℤ) = weightPairing k i
  · simp only [h, ↓reduceIte, true_and]
    rw [divE_comp_divF_comp_divE, Finset.smul_sum,
      show weightPairing k i + 2 * (c : ℤ) + (a : ℤ) - (b : ℤ) = (c : ℤ) by linarith,
      ← Finset.sum_subset (Finset.range_mono (show min a b + 1 ≤ n + 1 by omega))]
    · refine sum_congr rfl fun t ht ↦ ?_
      simp only [mem_range] at ht
      rw [show c + (a - t) = a + c - t by omega, smul_smul]
      split_ifs with hcond
      · simp only [mul_assoc]
      · by_cases htc : t ≤ c
        · rw [divE_eq_zero_of_gt i (by omega), Limits.zero_comp, smul_zero]
        · rw [qBinom_natCast_eq_zero_of_lt q (by omega), zero_mul, mul_zero, zero_smul]
    · intro t _ ht
      simp only [mem_range, not_lt] at ht
      split_ifs with hcond
      · omega
      · rfl
  · simp only [h, false_and, ↓reduceIte, sum_const_zero]

/-- A double sum of coefficients of the words $F_i^{(B)} E_i^{(A)} \mathbf{1}_{\underline{k}}$
with $-A + B = \langle \underline{k}, \alpha_i \rangle$, written as a sum over four indices in
`range (n + 1)`. -/
private theorem sum_smul_divE_comp_divF_eq_sum_quad (i : Fin (m - 1)) (k l : GlWeight m)
    (f : ℕ → ℕ → ℕ → ℕ → K) :
    (∑ A ∈ range (n + 1), ∑ B ∈ range (n + 1),
      if -(A : ℤ) + (B : ℤ) = weightPairing k i then
        (∑ c ∈ range (A + 1), ∑ t ∈ range (c + 1), f A B c t) •
          (divE (q := q) (n := n) i A k (k + A • simpleRoot i) ≫
            divF i B (k + A • simpleRoot i) l)
      else 0) =
    ∑ A ∈ range (n + 1), ∑ B ∈ range (n + 1), ∑ c ∈ range (n + 1), ∑ t ∈ range (n + 1),
      if -(A : ℤ) + (B : ℤ) = weightPairing k i ∧ t ≤ c ∧ c ≤ A ∧ B + t ≤ n then
        f A B c t •
          (divE i A k (k + A • simpleRoot i) ≫ divF i B (k + A • simpleRoot i) l)
      else 0 := by
  refine sum_congr rfl fun A hA ↦ sum_congr rfl fun B hB ↦ ?_
  simp only [mem_range] at hA hB
  by_cases hAB : -(A : ℤ) + (B : ℤ) = weightPairing k i
  · simp only [hAB, true_and, ↓reduceIte, Finset.sum_smul]
    by_cases hkA : IsNBounded n (k + A • simpleRoot i)
    · have hBA_le : B + A ≤ n := by
        have h1 := hkA ⟨i.val, by omega⟩
        have h2 := hkA ⟨i.val + 1, by omega⟩
        simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot,
          ↓reduceIte, show ¬ (i.val + 1 = i.val) by omega] at h1 h2
        simp only [weightPairing] at hAB
        omega
      rw [← Finset.sum_subset (Finset.range_mono (show A + 1 ≤ n + 1 by omega))]
      · refine sum_congr rfl fun c hc ↦ ?_
        simp only [mem_range] at hc
        rw [← Finset.sum_subset (Finset.range_mono (show c + 1 ≤ n + 1 by omega))]
        · refine sum_congr rfl fun t ht ↦ ?_
          simp only [mem_range] at ht
          simp only [show t ≤ c ∧ c ≤ A ∧ B + t ≤ n by omega, and_self, ↓reduceIte]
        · intro t _ ht
          simp only [mem_range, not_lt] at ht
          split_ifs with hcond
          · omega
          · rfl
      · intro c _ hc
        simp only [mem_range, not_lt] at hc
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        split_ifs with hcond
        · omega
        · rfl
    · simp only [hom_eq_zero_of_not_isNBounded_right hkA (divE i A k _), Limits.zero_comp,
        smul_zero, ite_self, sum_const_zero]
  · simp only [hAB, false_and, ↓reduceIte, sum_const_zero]

/-- Reindexing of the four-fold sum by $(A, B) = (a + c - t, b - t)$. -/
private theorem sum_quad_reindex (k : GlWeight m) (i : Fin (m - 1))
    {M : Type*} [AddCommMonoid M] (g : ℕ → ℕ → ℕ → ℕ → M) :
    (∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1), ∑ t ∈ range (n + 1),
      if -(a : ℤ) + (b : ℤ) - (c : ℤ) = weightPairing k i ∧ t ≤ a ∧ t ≤ b ∧ t ≤ c ∧
          a + c - t ≤ n then
        g (a + c - t) (b - t) c t
      else 0) =
    ∑ A ∈ range (n + 1), ∑ B ∈ range (n + 1), ∑ c ∈ range (n + 1), ∑ t ∈ range (n + 1),
      if -(A : ℤ) + (B : ℤ) = weightPairing k i ∧ t ≤ c ∧ c ≤ A ∧ B + t ≤ n then g A B c t
      else 0 := by
  classical
  set R := range (n + 1)
  have hL := Finset.sum_nbij' (M := M)
    (s := (R ×ˢ R ×ˢ R ×ˢ R).filter fun (a, b, c, t) ↦
      -(a : ℤ) + (b : ℤ) - (c : ℤ) = weightPairing k i ∧ t ≤ a ∧ t ≤ b ∧ t ≤ c ∧ a + c - t ≤ n)
    (t := (R ×ˢ R ×ˢ R ×ˢ R).filter fun (A, B, c, t) ↦
      -(A : ℤ) + (B : ℤ) = weightPairing k i ∧ t ≤ c ∧ c ≤ A ∧ B + t ≤ n)
    (f := fun (a, b, c, t) ↦ g (a + c - t) (b - t) c t) (g := fun (A, B, c, t) ↦ g A B c t)
    (fun (a, b, c, t) ↦ (a + c - t, b - t, c, t)) (fun (A, B, c, t) ↦ (A - c + t, B + t, c, t))
    (by
      rintro ⟨a, b, c, t⟩ h
      simp only [R, mem_filter, mem_product, mem_range] at h ⊢
      omega)
    (by
      rintro ⟨A, B, c, t⟩ h
      simp only [R, mem_filter, mem_product, mem_range] at h ⊢
      omega)
    (by
      rintro ⟨a, b, c, t⟩ h
      simp only [R, mem_filter, mem_product, mem_range] at h
      simp only [Prod.mk.injEq, and_true]
      omega)
    (by
      rintro ⟨A, B, c, t⟩ h
      simp only [R, mem_filter, mem_product, mem_range] at h
      simp only [Prod.mk.injEq, and_true]
      omega)
    (fun _ _ ↦ rfl)
  simpa only [sum_filter, sum_product] using hL

private theorem lusztigT''_inner_coeff_sum (hq : q ≠ 0) (A B : ℕ) :
    ∑ c ∈ range (A + 1), ∑ t ∈ range (c + 1),
      (-1 : K) ^ (B + t) * q ^ (((A - c + t : ℕ) : ℤ) * (c : ℤ) - ((B + t : ℕ) : ℤ)) *
        qBinom q (c : ℤ) t * qBinom q (A : ℤ) c =
    (-q) ^ (-(B : ℤ)) := by
  have hinner : ∀ c ∈ range (A + 1),
      ∑ t ∈ range (c + 1),
        (-1 : K) ^ (B + t) * q ^ (((A - c + t : ℕ) : ℤ) * (c : ℤ) - ((B + t : ℕ) : ℤ)) *
          qBinom q (c : ℤ) t * qBinom q (A : ℤ) c =
      if c = 0 then (-q) ^ (-(B : ℤ)) else 0 := by
    intro c hc
    simp only [mem_range] at hc
    have hfac :
        ∑ t ∈ range (c + 1),
          (-1 : K) ^ (B + t) * q ^ (((A - c + t : ℕ) : ℤ) * (c : ℤ) - ((B + t : ℕ) : ℤ)) *
            qBinom q (c : ℤ) t * qBinom q (A : ℤ) c =
        ((-1 : K) ^ B * q ^ (((A - c : ℕ) : ℤ) * (c : ℤ) - (B : ℤ)) * qBinom q (A : ℤ) c) *
          ∑ t ∈ range (c + 1),
            (-1 : K) ^ t * q ^ (((c : ℤ) - 1) * (t : ℤ)) * qBinom q (c : ℤ) t := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun t _ ↦ ?_
      have hpow1 : (-1 : K) ^ (B + t) = (-1 : K) ^ B * (-1 : K) ^ t := pow_add _ B t
      have hpowq : q ^ (((A - c + t : ℕ) : ℤ) * (c : ℤ) - ((B + t : ℕ) : ℤ)) =
          q ^ (((A - c : ℕ) : ℤ) * (c : ℤ) - (B : ℤ)) *
            q ^ (((c : ℤ) - 1) * (t : ℤ)) := by
        rw [← zpow_add₀ hq]; congr 1; push_cast; ring
      rw [hpow1, hpowq]; ring
    rw [hfac, qBinom_alt_sum hq c]
    split_ifs with hc0
    · subst hc0
      simp only [Nat.cast_zero, mul_zero, zero_sub, qBinom_zero_right, mul_one]
      have hnegB : (-1 : K) ^ (-(B : ℤ)) = (-1 : K) ^ B := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg_one]
      rw [neg_eq_neg_one_mul q, mul_zpow, hnegB]
    · ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp

/-- Lemma 6.1.1 of `arXiv:1210.6437v4` with the sum over
$\{(a, b) : -a + b = \langle \underline{k}, \alpha_i \rangle\}$ written as a sum over the square
$0 \le a, b \le N$ for any $N \ge n$ (the terms with $a > n$ or $b > n$ vanish). This form is
convenient for shifting $a$ and $b$ independently; the statement of the lemma as a single sum is
`lusztigT''_eq_sum_divE_comp_divF`. -/
theorem lusztigT''_eq_sum_sum_divE_comp_divF (hq : q ≠ 0) {N : ℕ}
    (hN : n ≤ N) (i : Fin (m - 1)) (k l : GlWeight m) :
    lusztigT'' (q := q) (n := n) i k l =
      ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1),
        if -(a : ℤ) + (b : ℤ) = weightPairing k i then
          (-q) ^ (-(b : ℤ)) •
            (divE i a k (k + a • simpleRoot i) ≫ divF i b (k + a • simpleRoot i) l)
        else 0 := by
  have hn : lusztigT'' (q := q) (n := n) i k l =
      ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1),
        if -(a : ℤ) + (b : ℤ) = weightPairing k i then
          (-q) ^ (-(b : ℤ)) •
            (divE i a k (k + a • simpleRoot i) ≫ divF i b (k + a • simpleRoot i) l)
        else 0 := by
    refine ((lusztigT''_eq_sum_quad i k l).trans ?_).trans
      ((sum_quad_reindex k i fun A B c t ↦
        ((-1 : K) ^ (B + t) * q ^ (((A - c + t : ℕ) : ℤ) * (c : ℤ) - ((B + t : ℕ) : ℤ)) *
          qBinom q (c : ℤ) t * qBinom q (A : ℤ) c) •
          (divE (q := q) (n := n) i A k (k + A • simpleRoot i) ≫
            divF i B (k + A • simpleRoot i) l)).trans
        ((sum_smul_divE_comp_divF_eq_sum_quad i k l _).symm.trans ?_))
    · refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦
        sum_congr rfl fun t _ ↦ ?_
      split_ifs with h
      · rw [show b - t + t = b by omega, show a + c - t - c + t = a by omega]
      · rfl
    · simp only [lusztigT''_inner_coeff_sum hq]
  rw [hn]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun a _ ha ↦ ?_).trans
    (sum_congr rfl fun a _ ↦
      Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun b _ hb ↦ ?_)
  · simp only [mem_range, not_lt] at ha
    simp only [divE_eq_zero_of_gt i (show n < a by omega), Limits.zero_comp, smul_zero, ite_self,
      sum_const_zero]
  · simp only [mem_range, not_lt] at hb
    simp only [divF_eq_zero_of_gt i (show n < b by omega), Limits.comp_zero, smul_zero, ite_self]

/-- Lemma 6.1.1 of `arXiv:1210.6437v4` in the order $F_i^{(b)}$ first, written as a sum over the
square $0 \le a, b \le N$ for any $N \ge n$; see `lusztigT''_eq_sum_sum_divE_comp_divF`. The
statement as a single sum is `lusztigT''_eq_sum_divF_comp_divE`. -/
theorem lusztigT''_eq_sum_sum_divF_comp_divE (hq : q ≠ 0) {N : ℕ}
    (hN : n ≤ N) (i : Fin (m - 1)) (k l : GlWeight m) :
    lusztigT'' (q := q) (n := n) i k l =
      ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1),
        if -(a : ℤ) + (b : ℤ) = weightPairing k i then
          (-q) ^ (-(b : ℤ)) •
            (divF i b k (k - b • simpleRoot i) ≫ divE i a (k - b • simpleRoot i) l)
        else 0 := by
  rw [lusztigT''_eq_sum_sum_divE_comp_divF hq hN]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  split_ifs with h
  · rw [divF_comp_divE_of_weightPairing_eq i l h]
  · rfl

/-- The pairs $(a, b)$ of natural numbers with $-a + b = p$ are
$(s + \max(-p, 0), s + \max(p, 0))$ for $s \ge 0$: a sum over the pairs in a square, of a
function vanishing outside the square, is a sum over $s$. -/
private theorem sum_sum_ite_eq_sum_toNat {M : Type*} [AddCommMonoid M] (p : ℤ) (N : ℕ)
    (f : ℕ → ℕ → M) (hf : ∀ a b, N < a ∨ N < b → f a b = 0) :
    (∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), if -(a : ℤ) + (b : ℤ) = p then f a b else 0) =
      ∑ s ∈ range (N + 1), f (s + (-p).toNat) (s + p.toNat) := by
  classical
  rw [← sum_product', ← sum_filter]
  refine (sum_nbij' (fun x ↦ min x.fst x.snd) (fun s ↦ (s + (-p).toNat, s + p.toNat))
    ?_ ?_ ?_ ?_ ?_).trans (sum_subset (filter_subset
      (fun s ↦ s + (-p).toNat ≤ N ∧ s + p.toNat ≤ N) _) fun s _ hs ↦ hf _ _ ?_)
  · rintro ⟨a, b⟩ h
    simp only [mem_filter, mem_product, mem_range] at h ⊢
    omega
  · intro s h
    simp only [mem_filter, mem_product, mem_range] at h ⊢
    omega
  · rintro ⟨a, b⟩ h
    simp only [mem_filter, mem_product, mem_range] at h
    simp only [Prod.mk.injEq]
    omega
  · intro s h
    simp only [mem_filter, mem_range] at h
    omega
  · rintro ⟨a, b⟩ h
    simp only [mem_filter, mem_product, mem_range] at h
    congr 1 <;> omega
  · simp only [mem_filter, not_and, not_le] at hs
    simp only [mem_range] at *
    omega

/-- **Lemma 6.1.1 (`le:singlesum`)** of `arXiv:1210.6437v4`, with the divided powers in the order
$F_i^{(b)} E_i^{(a)}$: for $q \ne 0$, in $\dot{U}^n(\mathfrak{gl}_m)$,
$T''_{i,-1} \mathbf{1}_{\underline{k}} = \sum_{a, b \ge 0,\ -a + b = p}
(-q)^{-b} F_i^{(b)} E_i^{(a)} \mathbf{1}_{\underline{k}}$, where
$p = \langle \underline{k}, \alpha_i \rangle = k_i - k_{i+1}$. The pairs $(a, b)$ are
$(s + \max(-p, 0), s + \max(p, 0))$ for $s \ge 0$, and the terms with $s > n$ vanish. -/
theorem lusztigT''_eq_sum_divE_comp_divF (hq : q ≠ 0) (i : Fin (m - 1)) (k l : GlWeight m) :
    lusztigT'' (q := q) (n := n) i k l =
      ∑ s ∈ range (n + 1),
        (-q) ^ (-((s + (weightPairing k i).toNat : ℕ) : ℤ)) •
          (divE i (s + (-weightPairing k i).toNat) k
              (k + (s + (-weightPairing k i).toNat) • simpleRoot i) ≫
            divF i (s + (weightPairing k i).toNat)
              (k + (s + (-weightPairing k i).toNat) • simpleRoot i) l) := by
  rw [lusztigT''_eq_sum_sum_divE_comp_divF hq le_rfl]
  refine sum_sum_ite_eq_sum_toNat (weightPairing k i) n (fun a b ↦ (-q) ^ (-(b : ℤ)) •
    (divE i a k (k + a • simpleRoot i) ≫ divF i b (k + a • simpleRoot i) l)) fun a b h ↦ ?_
  rcases h with h | h
  · rw [divE_eq_zero_of_gt i h, Limits.zero_comp, smul_zero]
  · rw [divF_eq_zero_of_gt i h, Limits.comp_zero, smul_zero]

/-- **Lemma 6.1.1 (`le:singlesum`)** of `arXiv:1210.6437v4`: for $q \ne 0$, in
$\dot{U}^n(\mathfrak{gl}_m)$,
$T''_{i,-1} \mathbf{1}_{\underline{k}} = \sum_{a, b \ge 0,\ -a + b = p}
(-q)^{-b} E_i^{(a)} F_i^{(b)} \mathbf{1}_{\underline{k}}$, where
$p = \langle \underline{k}, \alpha_i \rangle = k_i - k_{i+1}$. The pairs $(a, b)$ are
$(s + \max(-p, 0), s + \max(p, 0))$ for $s \ge 0$, and the terms with $s > n$ vanish. -/
theorem lusztigT''_eq_sum_divF_comp_divE (hq : q ≠ 0) (i : Fin (m - 1)) (k l : GlWeight m) :
    lusztigT'' (q := q) (n := n) i k l =
      ∑ s ∈ range (n + 1),
        (-q) ^ (-((s + (weightPairing k i).toNat : ℕ) : ℤ)) •
          (divF i (s + (weightPairing k i).toNat) k
              (k - (s + (weightPairing k i).toNat) • simpleRoot i) ≫
            divE i (s + (-weightPairing k i).toNat)
              (k - (s + (weightPairing k i).toNat) • simpleRoot i) l) := by
  rw [lusztigT''_eq_sum_divE_comp_divF hq]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [divF_comp_divE_of_weightPairing_eq i l (by omega)]

/-- The rescaled braiding generator $T_i \mathbf{1}_{\underline{k}} =
(-1)^{k_i + k_i k_{i+1}} q^{k_i} v^{-k_i k_{i+1}} T''_{i,-1} \mathbf{1}_{\underline{k}}$
(§6.1 of `arXiv:1210.6437v4`, with $v = q^{1/n}$), as a morphism
$\underline{k} \to \underline{l}$ for an arbitrary pair of weights. It is zero unless
$\underline{l} = s_i(\underline{k})$. -/
def braidGenT (v : Kˣ) (i : Fin (m - 1)) (k l : GlWeight m) :
    dotTruncObj (q := q) m n k ⟶ dotTruncObj m n l :=
  ((-1 : K) ^ (k ⟨i.val, by omega⟩ + k ⟨i.val, by omega⟩ * k ⟨i.val + 1, by omega⟩) *
    q ^ (k ⟨i.val, by omega⟩) *
    (v : K) ^ (-(k ⟨i.val, by omega⟩ * k ⟨i.val + 1, by omega⟩))) •
    lusztigT'' (q := q) (n := n) i k l

/-- The defining formula $T_i \mathbf{1}_{\underline{k}} =
(-1)^{k_i + k_i k_{i+1}} q^{k_i} v^{-k_i k_{i+1}} T''_{i,-1} \mathbf{1}_{\underline{k}}$
(§6.1 of `arXiv:1210.6437v4`). -/
theorem braidGenT_def (v : Kˣ) (i : Fin (m - 1)) (k l : GlWeight m) :
    braidGenT (q := q) v (n := n) i k l =
      ((-1 : K) ^ (k ⟨i.val, by omega⟩ + k ⟨i.val, by omega⟩ * k ⟨i.val + 1, by omega⟩) *
        q ^ (k ⟨i.val, by omega⟩) *
        (v : K) ^ (-(k ⟨i.val, by omega⟩ * k ⟨i.val + 1, by omega⟩))) •
        lusztigT'' (q := q) (n := n) i k l := by
  rfl

/-- $T_i \mathbf{1}_{\underline{k}} : \underline{k} \to \underline{l}$ vanishes unless
$\underline{l} = s_i(\underline{k})$. -/
theorem braidGenT_eq_zero (v : Kˣ) (i : Fin (m - 1)) {k l : GlWeight m}
    (h : l ≠ swapWeight i k) : braidGenT (q := q) v (n := n) i k l = 0 := by
  rw [braidGenT, lusztigT''_eq_zero i h, smul_zero]

/-- When $k_i = 0$, the braiding generator is a divided power:
$T_i \mathbf{1}_{\underline{k}} = E_i^{(k_{i+1})} \mathbf{1}_{\underline{k}}$ (proof of
Theorem 6.2.1 of `arXiv:1210.6437v4`). -/
theorem braidGenT_zero_left (hq : q ≠ 0) (v : Kˣ)
    (i : Fin (m - 1)) {k : GlWeight m} (hk : IsNBounded n k) (hk0 : k ⟨i.val, by omega⟩ = 0)
    (l : GlWeight m) :
    braidGenT (q := q) v (n := n) i k l = divE i (k ⟨i.val + 1, by omega⟩).toNat k l := by
  obtain ⟨hl0, hln⟩ := hk ⟨i.val + 1, by omega⟩
  have hp : weightPairing k i = -k ⟨i.val + 1, by omega⟩ := by
    simp only [weightPairing, hk0, zero_sub]
  have hpos : (weightPairing k i).toNat = 0 := by omega
  have hneg : (-weightPairing k i).toNat = (k ⟨i.val + 1, by omega⟩).toNat := by rw [hp, neg_neg]
  rw [braidGenT, lusztigT''_eq_sum_divF_comp_divE hq, hpos, hneg, Finset.sum_eq_single 0]
  · simp only [hk0, zero_mul, add_zero, neg_zero, zpow_zero, mul_one, Nat.cast_zero, zero_add,
      one_smul]
    rw [show k - 0 • simpleRoot i = k by simp, divF_zero, Category.id_comp]
  · intro s _ hs
    rw [divF_eq_zero_of_lt i (by rw [hk0]; exact_mod_cast (show 0 < s + _ by omega)),
      Limits.zero_comp, smul_zero]
  · intro h0
    exact absurd (mem_range.mpr (Nat.succ_pos _)) h0

/-- When $k_{i+1} = 0$, the braiding generator is a divided power:
$T_i \mathbf{1}_{\underline{k}} = F_i^{(k_i)} \mathbf{1}_{\underline{k}}$ (proof of
Theorem 6.2.1 of `arXiv:1210.6437v4`). -/
theorem braidGenT_zero_right (hq : q ≠ 0) (v : Kˣ)
    (i : Fin (m - 1)) {k : GlWeight m} (hk : IsNBounded n k)
    (hk1 : k ⟨i.val + 1, by omega⟩ = 0) (l : GlWeight m) :
    braidGenT (q := q) v (n := n) i k l = divF i (k ⟨i.val, by omega⟩).toNat k l := by
  obtain ⟨hl0, hln⟩ := hk ⟨i.val, by omega⟩
  have hp : weightPairing k i = k ⟨i.val, by omega⟩ := by
    simp only [weightPairing, hk1, sub_zero]
  have hneg : (-weightPairing k i).toNat = 0 := by omega
  have hpos : (weightPairing k i).toNat = (k ⟨i.val, by omega⟩).toNat := by rw [hp]
  have hsc : (-1 : K) ^ k ⟨i.val, by omega⟩ * q ^ k ⟨i.val, by omega⟩ *
      (-q) ^ (-k ⟨i.val, by omega⟩) = 1 := by
    rw [← mul_zpow, neg_one_mul, ← zpow_add₀ (neg_ne_zero.mpr hq), add_neg_cancel,
      zpow_zero]
  rw [braidGenT, lusztigT''_eq_sum_divE_comp_divF hq, hneg, hpos, Finset.sum_eq_single 0]
  · simp only [hk1, Int.toNat_of_nonneg hl0, mul_zero, add_zero, neg_zero, zpow_zero,
      mul_one, zero_add, smul_smul, hsc, one_smul]
    rw [show k + 0 • simpleRoot i = k by simp, divE_zero, Category.id_comp]
  · intro s _ hs
    rw [divE_eq_zero_of_lt i (by rw [hk1]; exact_mod_cast (show 0 < s + _ by omega)),
      Limits.zero_comp, smul_zero]
  · intro h0
    exact absurd (mem_range.mpr (Nat.succ_pos _)) h0

end LusztigT

end Papers.arxiv_1210_6437
