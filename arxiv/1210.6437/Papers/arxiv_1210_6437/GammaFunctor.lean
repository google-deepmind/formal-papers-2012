/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.GammaSwitch

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Square Switch Relation (2.10) and Theorem 3.2.1 (`thm:gamma`)

Proves the mirror of the square switch Eq. (2.10) in the quantum exterior algebra
(`qExtRungF_comp_qExtRungE`), transports both directions to `gammaFree`
(`gammaFree_map_rungE_comp_rungF`, `gammaFree_map_rungF_comp_rungE`), verifies that `gammaFree`
identifies the two sides of every
spider relation (`gammaFree_map_eq_of_spiderRel`), and constructs the $K$-linear strong monoidal
pivotal functor `gammaFunctor : Spider K q n ⥤ RepSLn K q n`
(**Theorem 3.2.1 `thm:gamma`**).
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory ExactPairing Finset TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section SquareSwitch

variable {K : Type u} [Field K] {q : K}

/-! ### The mirror case $s = 1$ -/

/-- The mirror of the square switch (`eq:commutation`) for $s = 1$ and a rung $F^{(r + 1)}$:
$E F^{(r + 1)} = F^{(r + 1)} E + [l - k - r]_q F^{(r)}$. -/
private theorem qExtRungF_succ_comp_qExtRungE_one (hq : IsGenericQuantumParameter q) {n : ℕ}
    (r : ℕ) : ∀ {k l k₁ l₁ k₂ l₂ : ℕ}, k + (r + 1) = k₁ → l₁ + (r + 1) = l → k₂ + 1 = k₁ →
      l₁ + 1 = l₂ →
    qExtRungF q n (r + 1) k l k₁ l₁ ≫
        qExtRungE q n 1 k₁ l₁ k₂ l₂ =
      qExtRungE q n 1 k l (k - 1) (l + 1) ≫
          qExtRungF q n (r + 1) (k - 1) (l + 1) k₂ l₂ +
        quantumInteger q ((l : ℤ) - k - r) • qExtRungF q n r k l k₂ l₂ := by
  have hq' := hq.sub_inv_ne_zero
  induction r with
  | zero =>
    intro k l k₁ l₁ k₂ l₂ hk hl hk₂ hl₂
    obtain rfl : k₁ = k + 1 := by omega
    obtain rfl : l₁ = l - 1 := by omega
    obtain rfl : k₂ = k := by omega
    obtain rfl : l₂ = l := by omega
    rw [qExtRungF_zero]
    simpa using qExtRungF_one_comp_qExtRungE_one hq.sub_inv_ne_zero n k₂ l₂
  | succ r ih =>
    intro k l k₁ l₁ k₂ l₂ hk hl hk₂ hl₂
    obtain rfl : k₁ = k₂ + 1 := by omega
    obtain rfl : l₁ = l₂ - 1 := by omega
    have hFF : qExtRungE q n 1 k l (k - 1) (l + 1) ≫
        qExtRungF q n (r + 1) (k - 1) (l + 1) (k₂ - 1) (l₂ + 1) ≫
          qExtRungF q n 1 (k₂ - 1) (l₂ + 1) k₂ l₂ =
        quantumInteger q ((r + 1 + 1 : ℕ) : ℤ) • (qExtRungE q n 1 k l (k - 1) (l + 1) ≫
          qExtRungF q n (r + 1 + 1) (k - 1) (l + 1) k₂ l₂) := by
      by_cases hk0 : k = 0
      · rw [qExtRungE_eq_zero (s := 1) (k := k) (l := l) (by omega), Limits.zero_comp,
          Limits.zero_comp, smul_zero]
      · rw [qExtRungF_comp_qExtRungF_one hq.sub_inv_ne_zero (by omega) rfl, Linear.comp_smul]
    have hsc : quantumInteger q ((l : ℤ) - k - r) * quantumInteger q ((r + 1 : ℕ) : ℤ) +
        quantumInteger q ((l₂ : ℤ) - k₂) =
        quantumInteger q ((r + 1 + 1 : ℕ) : ℤ) * quantumInteger q ((l : ℤ) - k - (r + 1 : ℕ)) := by
      rw [quantumInteger_switch_step (ne_zero_of_sub_inv_ne_zero hq') ((l : ℤ) - k) (r + 1),
        show (l : ℤ) - k + 1 - (r + 1 : ℕ) = (l : ℤ) - k - r by push_cast; ring,
        show (l : ℤ) - k - 2 * (r + 1 : ℕ) = (l₂ : ℤ) - k₂ by push_cast; omega]
    apply smul_right_injective _
      (quantumInteger_ne_zero hq (show ((r + 1 + 1 : ℕ) : ℤ) ≠ 0 by omega))
    dsimp only
    rw [← Linear.smul_comp,
      ← qExtRungF_comp_qExtRungF_one hq.sub_inv_ne_zero (by omega : k + (r + 1) = k₂) hl₂,
      Category.assoc, qExtRungF_one_comp_qExtRungE_one hq.sub_inv_ne_zero n k₂ l₂,
      Preadditive.comp_add,
      Linear.comp_smul, Category.comp_id, ← Category.assoc,
      ih (by omega) (by omega) (by omega) rfl, Preadditive.add_comp, Linear.smul_comp,
      Category.assoc, hFF, qExtRungF_comp_qExtRungF_one hq.sub_inv_ne_zero (by omega) rfl,
      smul_add, smul_smul,
      smul_smul, add_assoc, ← add_smul, hsc, mul_comm]

/-- The mirror of the square switch (`eq:commutation`) for $s = 1$:
$E F^{(r)} = F^{(r)} E + [l - k + 1 - r]_q F^{(r - 1)}$ on $\bigwedge_q^k \otimes
\bigwedge_q^l$, where the last term is zero for $r = 0$. -/
theorem qExtRungF_comp_qExtRungE_one (hq : IsGenericQuantumParameter q)
    {n r k l k₁ l₁ k₂ l₂ : ℕ} (hk : k + r = k₁) (hl : l₁ + r = l) (hk₂ : k₂ + 1 = k₁)
    (hl₂ : l₁ + 1 = l₂) :
    qExtRungF q n r k l k₁ l₁ ≫ qExtRungE q n 1 k₁ l₁ k₂ l₂ =
      qExtRungE q n 1 k l (k - 1) (l + 1) ≫
          qExtRungF q n r (k - 1) (l + 1) k₂ l₂ +
        quantumInteger q ((l : ℤ) - k + 1 - r) •
          qExtRungF q n (r - 1) k l k₂ l₂ := by
  have hq' := hq.sub_inv_ne_zero
  rcases r with _ | r
  · obtain rfl : k = k₁ := hk
    obtain rfl : l₁ = l := hl
    obtain rfl : k₂ = k - 1 := by omega
    obtain rfl : l₂ = l₁ + 1 := hl₂.symm
    simp only [qExtRungF_zero, Category.id_comp, Category.comp_id]
    rw [qExtRungF_eq_zero (by omega), smul_zero, add_zero]
  · rw [qExtRungF_succ_comp_qExtRungE_one hq r hk hl hk₂ hl₂, Nat.add_sub_cancel,
      show (l : ℤ) - k + 1 - (r + 1 : ℕ) = (l : ℤ) - k - r by push_cast; ring]

/-! ### The mirror of the square switch -/

/-- The inductive step of the mirror of the square switch: composing $F^{(r)} E^{(s)}$ with one
more rung $E$ gives $[s + 1]_q F^{(r)} E^{(s + 1)} + [l - k + 2s + 1 - r]_q F^{(r - 1)} E^{(s)}$. -/
private theorem qExtRungE_comp_qExtRungF_comp_qExtRungE_one (hq : IsGenericQuantumParameter q)
    {n r s k l c d k₂ l₂ : ℕ} (hd : d + r = l + s) (hc : c + s = k + r) (hl₂ : d + 1 = l₂)
    (hk₂ : k₂ + 1 = c) :
    (qExtRungE q n s k l (k - s) (l + s) ≫
        qExtRungF q n r (k - s) (l + s) c d) ≫
        qExtRungE q n 1 c d k₂ l₂ =
      quantumInteger q ((s + 1 : ℕ) : ℤ) •
          (qExtRungE q n (s + 1) k l (k - (s + 1)) (l + (s + 1)) ≫
            qExtRungF q n r (k - (s + 1)) (l + (s + 1)) k₂ l₂) +
        quantumInteger q ((l : ℤ) - k + 2 * s + 1 - r) •
          (qExtRungE q n s k l (k - s) (l + s) ≫
            qExtRungF q n (r - 1) (k - s) (l + s) k₂ l₂) := by
  have hq' := hq.sub_inv_ne_zero
  by_cases hs : s ≤ k
  · rw [Category.assoc, qExtRungF_comp_qExtRungE_one hq (by omega) hd hk₂ hl₂,
      Preadditive.comp_add, Linear.comp_smul, ← Category.assoc,
      show ((l + s : ℕ) : ℤ) - (k - s : ℕ) + 1 - r = (l : ℤ) - k + 2 * s + 1 - r by omega]
    congr 1
    by_cases hs' : s < k
    · rw [qExtRungE_comp_qExtRungE_one hq.sub_inv_ne_zero (by omega) rfl, Linear.smul_comp]
      rfl
    · rw [qExtRungE_eq_zero (s := 1) (k := k - s) (l := l + s) (by omega),
        qExtRungE_eq_zero (s := s + 1) (k := k) (l := l) (by omega)]
      simp only [Limits.zero_comp, Limits.comp_zero, smul_zero]
  · rw [qExtRungE_eq_zero (s := s) (k := k) (l := l) (by omega),
      qExtRungE_eq_zero (s := s + 1) (k := k) (l := l) (by omega)]
    simp only [Limits.zero_comp, smul_zero, add_zero]

/-- Mirror of square switch (`eq:commutation`) in the quantum exterior algebra:
$E^{(s)} F^{(r)} = \sum_t \begin{bmatrix} l - k + s - r \\ t \end{bmatrix}_q
F^{(r - t)} E^{(s - t)}$ on $\bigwedge_q^k \otimes \bigwedge_q^l$. -/
theorem qExtRungF_comp_qExtRungE (hq : IsGenericQuantumParameter q)
    {n r s k l k₁ l₁ k₂ l₂ : ℕ} (hk : k + r = k₁) (hl : l₁ + r = l) (hk₂ : k₂ + s = k₁)
    (hl₂ : l₁ + s = l₂) :
    qExtRungF q n r k l k₁ l₁ ≫ qExtRungE q n s k₁ l₁ k₂ l₂ =
      ∑ t ∈ range (min r s + 1), qBinom q ((l : ℤ) - k + s - r) t •
        (qExtRungE q n (s - t) k l (k - (s - t)) (l + (s - t)) ≫
          qExtRungF q n (r - t) (k - (s - t)) (l + (s - t)) k₂ l₂) := by
  have hq' := hq.sub_inv_ne_zero
  induction s generalizing k₂ l₂ with
  | zero =>
    obtain rfl : k₂ = k₁ := hk₂
    obtain rfl : l₁ = l₂ := hl₂
    rw [Nat.min_zero, zero_add, range_one, sum_singleton, Nat.sub_self, Nat.add_zero,
      Nat.sub_zero, Nat.sub_zero, qExtRungE_zero, qExtRungE_zero, Category.comp_id,
      Category.id_comp, qBinom_zero_right, one_smul]
  | succ s ih =>
    let term : ℕ → (fundObj K q n k ⊗ fundObj K q n l ⟶ fundObj K q n k₂ ⊗ fundObj K q n l₂) :=
      fun j ↦ qExtRungE q n (s + 1 - j) k l (k - (s + 1 - j)) (l + (s + 1 - j)) ≫
        qExtRungF q n (r - j) (k - (s + 1 - j)) (l + (s + 1 - j)) k₂ l₂
    have hterm : ¬ (s + 1 ≤ r) → term (r + 1) = 0 := fun hle ↦ by
      simp only [term]
      rw [qExtRungF_eq_zero (r := r - (r + 1)) (by omega), Limits.comp_zero]
    have hsplit : ∀ t ∈ range (min s r + 1),
        (qBinom q ((l : ℤ) - k + s - r) t •
          (qExtRungE q n (s - t) k l (k - (s - t)) (l + (s - t)) ≫
            qExtRungF q n (r - t) (k - (s - t)) (l + (s - t)) (k₂ + 1) (l₁ + s))) ≫
          qExtRungE q n 1 (k₂ + 1) (l₁ + s) k₂ l₂ =
        (qBinom q ((l : ℤ) - k + s - r) t * quantumInteger q ((s + 1 : ℕ) - (t : ℤ))) • term t +
        (qBinom q ((l : ℤ) - k + s - r) t *
          quantumInteger q ((l : ℤ) - k + s - r + s + 1 - t)) • term (t + 1) := by
      intro t ht
      have ht' : t ≤ min s r := Nat.lt_succ_iff.mp (mem_range.mp ht)
      rw [Linear.smul_comp, qExtRungE_comp_qExtRungF_comp_qExtRungE_one hq (by omega) (by omega)
        (by omega) rfl, smul_add, smul_smul, smul_smul,
        show ((s - t + 1 : ℕ) : ℤ) = ((s + 1 : ℕ) : ℤ) - t by omega,
        show (l : ℤ) - k + 2 * (s - t : ℕ) + 1 - (r - t : ℕ) = (l : ℤ) - k + s - r + s + 1 - t by
          omega]
      simp only [term]
      rw [show s + 1 - t = s - t + 1 by omega, Nat.add_sub_add_right, Nat.sub_add_eq r t 1]
    apply smul_right_injective _
      (quantumInteger_ne_zero hq (show ((s + 1 : ℕ) : ℤ) ≠ 0 by omega))
    dsimp only
    rw [← Linear.comp_smul,
      ← qExtRungE_comp_qExtRungE_one hq.sub_inv_ne_zero (k₁ := k₂ + 1) (l₁ := l₁ + s) rfl rfl,
      ← Category.assoc, ih (by omega) rfl, Nat.min_comm r s, Nat.min_comm r (s + 1),
      Preadditive.sum_comp, smul_sum, sum_congr rfl hsplit, sum_add_distrib,
      qBinom_switch_sum_step hq.ne_zero ((l : ℤ) - k + s - r) s r term hterm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, show (l : ℤ) - k + (s + 1 : ℕ) - r = (l : ℤ) - k + s - r + 1 by push_cast; ring]

/-- $\Gamma_n$ respects **Relation (2.10) (`eq:commutation`)**, the square switch. -/
theorem gammaFree_map_rungE_comp_rungF (hq : IsGenericQuantumParameter q)
    {n r s k l k₁ l₁ k₂ l₂ : ℕ} (hk : k₁ + s = k) (hl : l + s = l₁) (hk₂ : k₁ + r = k₂)
    (hl₂ : l₂ + r = l₁) (hkn : k ≤ n) (hln : l₁ ≤ n) (hk₂n : k₂ ≤ n) :
    (gammaFree K q n).map
        (FreeSpider.rungE K n s k l k₁ l₁ ≫ FreeSpider.rungF K n r k₁ l₁ k₂ l₂) =
      (gammaFree K q n).map
        (∑ t ∈ Finset.range (min r s + 1), qBinom q ((k : ℤ) - l + r - s) t •
          (FreeSpider.rungF K n (r - t) k l (k + (r - t)) (l - (r - t)) ≫
            FreeSpider.rungE K n (s - t) (k + (r - t)) (l - (r - t)) k₂ l₂)) := by
  have hq' := hq.sub_inv_ne_zero
  apply ObjectProperty.hom_ext
  rw [gammaFree_map_rungE_comp_rungF_hom hq' hkn (show l ≤ n by omega) hk₂n
      (show l₂ ≤ n by omega), qExtRungE_comp_qExtRungF hq hk hl hk₂ hl₂, Functor.map_sum,
    repSLn_sum_hom, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Functor.map_smul]
  rw [repSLn_smul_hom,
    gammaFree_map_rungF_comp_rungE_hom hq' hkn (show l ≤ n by omega) hk₂n
    (show l₂ ≤ n by omega)]
  simp only [Linear.smul_comp, Linear.comp_smul]

/-- $\Gamma_n$ respects the mirror image of **Relation (2.10) (`eq:commutation`)**. -/
theorem gammaFree_map_rungF_comp_rungE (hq : IsGenericQuantumParameter q)
    {n r s k l k₁ l₁ k₂ l₂ : ℕ} (hk : k + r = k₁) (hl : l₁ + r = l) (hk₂ : k₂ + s = k₁)
    (hl₂ : l₁ + s = l₂) (hk₁n : k₁ ≤ n) (hln : l ≤ n) (hl₂n : l₂ ≤ n) :
    (gammaFree K q n).map
        (FreeSpider.rungF K n r k l k₁ l₁ ≫ FreeSpider.rungE K n s k₁ l₁ k₂ l₂) =
      (gammaFree K q n).map
        (∑ t ∈ Finset.range (min r s + 1), qBinom q ((l : ℤ) - k + s - r) t •
          (FreeSpider.rungE K n (s - t) k l (k - (s - t)) (l + (s - t)) ≫
            FreeSpider.rungF K n (r - t) (k - (s - t)) (l + (s - t)) k₂ l₂)) := by
  have hq' := hq.sub_inv_ne_zero
  apply ObjectProperty.hom_ext
  rw [gammaFree_map_rungF_comp_rungE_hom hq' (show k ≤ n by omega) hln
      (show k₂ ≤ n by omega) hl₂n, qExtRungF_comp_qExtRungE hq hk hl hk₂ hl₂, Functor.map_sum,
    repSLn_sum_hom, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Functor.map_smul]
  rw [repSLn_smul_hom,
    gammaFree_map_rungE_comp_rungF_hom hq' (show k ≤ n by omega) hln
    (show k₂ ≤ n by omega) hl₂n]
  simp only [Linear.smul_comp, Linear.comp_smul]

end SquareSwitch

section GammaTheorem

variable {K : Type u} [Field K] {q : K}

/-- `gammaFree` identifies the two sides of every generating spider relation in
`SpiderRel K q n`. -/
theorem gammaFree_map_eq_of_spiderRel (hq : IsGenericQuantumParameter q) (n : ℕ)
    {X Y : FreeSpider K n} {f g : X ⟶ Y} (hrel : SpiderRel K q n f g) :
    (gammaFree K q n).map f = (gammaFree K q n).map g := by
  have hq' := hq.sub_inv_ne_zero
  cases hrel with
  | core hrel =>
    cases hrel with
    | switch_up k l hk hl h => exact gammaFree_map_switch_up hq.sub_inv_ne_zero hk hl h
    | switch_down k l hk hl h => exact gammaFree_map_switch_down hq.sub_inv_ne_zero hk hl h
    | bigon1 k l m h hm => exact gammaFree_map_bigon1 hq.sub_inv_ne_zero h hm
    | bigon2_left k l m h hm => exact gammaFree_map_bigon2_left hq.sub_inv_ne_zero h hm
    | bigon2_right k l m h hm => exact gammaFree_map_bigon2_right hq.sub_inv_ne_zero h hm
    | merge_assoc k l m a b c ha hb hc => exact gammaFree_map_merge_assoc hq' ha hb hc
    | split_coassoc k l m a b c ha hb hc => exact gammaFree_map_split_coassoc hq' ha hb hc
    | rungE_comp_rungE r s k l k₁ l₁ k₂ l₂ hk hl =>
      exact gammaFree_map_rungE_comp_rungE hq.sub_inv_ne_zero hk hl
    | rungF_comp_rungF r s k l k₁ l₁ k₂ l₂ hk hl =>
      exact gammaFree_map_rungF_comp_rungF hq.sub_inv_ne_zero hk hl
    | rungE_comp_rungF r s k l k₁ l₁ k₂ l₂ hk hl hk₂ hl₂ hkn hln hk₂n =>
      exact gammaFree_map_rungE_comp_rungF hq hk hl hk₂ hl₂ hkn hln hk₂n
    | rungF_comp_rungE r s k l k₁ l₁ k₂ l₂ hk hl hk₂ hl₂ hk₁n hln hl₂n =>
      exact gammaFree_map_rungF_comp_rungE hq hk hl hk₂ hl₂ hk₁n hln hl₂n
  | tag_migration k l a b c hk hl hc ha hb hn =>
    exact gammaFree_map_tag_migration hq' hk hl hc ha hb hn
  | tag_migration_mirror k l a b c hk hl hc ha hb hn =>
    exact gammaFree_map_tag_migration_mirror hq' hk hl hc ha hb hn
  | tag_migration2 k l a b c hk hl hc ha hb hn =>
    exact gammaFree_map_tag_migration2 hq' hk hl hc ha hb hn
  | tag_migration2_mirror k l a b c hk hl hc ha hb hn =>
    exact gammaFree_map_tag_migration2_mirror hq' hk hl hc ha hb hn

/-- **Theorem 3.2.1 (`thm:gamma`)** of Cautis–Kamnitzer–Morrison (`arXiv:1210.6437v4`):
there is a well-defined $K$-linear strong monoidal pivotal functor
$$\Gamma_n : \mathcal{S}p(\mathrm{SL}_n) \to \mathcal{R}ep(\mathrm{SL}_n)$$
sending $k^+$ to $\bigwedge_q^k \mathbb{C}_q^n$ and the merge, split, and tag generators to the
quantum exterior multiplication, comultiplication, and duality maps. -/
@[expose]
def gammaFunctor (hq : IsGenericQuantumParameter q) (n : ℕ) :
    Spider K q n ⥤ RepSLn K q n :=
  Spider.lift (gammaData q n)
    (fun _ _ h ↦ gammaFree_map_eq_of_spiderRel hq n h)

/-- $\Gamma_n$ is additive. -/
instance gammaFunctor_additive (hq : IsGenericQuantumParameter q) (n : ℕ) :
    (gammaFunctor hq n).Additive :=
  Spider.lift_additive _ _

/-- $\Gamma_n$ is $K$-linear. -/
instance gammaFunctor_linear (hq : IsGenericQuantumParameter q) (n : ℕ) :
    (gammaFunctor hq n).Linear K :=
  Spider.lift_linear _ _

/-- $\Gamma_n$ is monoidal. -/
instance gammaFunctorMonoidal (hq : IsGenericQuantumParameter q) (n : ℕ) :
    (gammaFunctor hq n).Monoidal :=
  Spider.liftMonoidal _ _

/-- $\Gamma_n$ is pivotal. -/
instance gammaFunctor_isPivotal (hq : IsGenericQuantumParameter q) (n : ℕ) :
    (gammaFunctor hq n).IsPivotal :=
  Spider.lift_isPivotal _ _

/-- `gammaFunctor` agrees with `gammaFree` on morphisms in the image of `toSpider`. -/
theorem gammaFunctor_map_toSpider (hq : IsGenericQuantumParameter q) (n : ℕ)
    {X Y : FreeSpider K n} (f : X ⟶ Y) :
    (gammaFunctor hq n).map ((toSpider K q n).map f) =
      (gammaFree K q n).map f :=
  Spider.lift_comp_toSpider _ _ f

end GammaTheorem

end Papers.arxiv_1210_6437
