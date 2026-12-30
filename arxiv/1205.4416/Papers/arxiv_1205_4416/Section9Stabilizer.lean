/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ApollonianFreeProduct
public import Papers.arxiv_1205_4416.GaussianProductEnsemble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 9 Bounded Descartes Quadruple Stabilizer Bound

Proves that any bounded Descartes quadruple `v₀` (`descartesForm v₀ = 0`, `v₀ 0 < 0`,
`0 < v₀ 1, v₀ 2, v₀ 3`) has stabilizer of cardinality at most `2` in `apollonianMonoid`.
Combined with `apollonianSpinToSO_injective`, every target quadruple `v'` has at most
`2 * #(apollonianSpinBall R₁)` preimages `p' ∈ spinProdEnsemble R₁ R₂`
(`spinProdMat_fiber_card_le`).
-/

public section

namespace Papers.arxiv_1205_4416

open Finset Matrix

/-- A bounded Descartes quadruple (`v 0 < 0 < v 1, v 2, v 3`) lies in the positive cone
`0 < v 0 + v 1 + v 2 + v 3`. -/
theorem descartesForm_pos_sum_of_bounded {v : Fin 4 → ℤ} (hdesc : descartesForm v = 0)
    (h0 : v 0 < 0) (h1 : 0 < v 1) (h2 : 0 < v 2) (h3 : 0 < v 3) :
    0 < v 0 + v 1 + v 2 + v 3 := by
  unfold descartesForm at hdesc
  nlinarith [sq_nonneg (v 1 + v 2 + v 3)]

/-- Any four pairwise distinct indices `i, j, k, l : Fin 4` sum `f` to `f 0 + f 1 + f 2 + f 3`. -/
private lemma fin4_sum_perm (f : Fin 4 → ℤ) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    f 0 + f 1 + f 2 + f 3 = f i + f j + f k + f l := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {i, j, k, l} := by
    refine (Finset.eq_univ_of_card ({i, j, k, l} : Finset (Fin 4)) ?_).symm
    rw [Finset.card_insert_of_notMem (by simp [hij, hik, hil]),
      Finset.card_insert_of_notMem (by simp [hjk, hjl]),
      Finset.card_insert_of_notMem (by simp [hkl]), Finset.card_singleton, Fintype.card_fin]
  have h1 : ∑ x : Fin 4, f x = f 0 + f 1 + f 2 + f 3 := by
    rw [Fin.sum_univ_four]
  have h2 : ∑ x : Fin 4, f x = f i + f j + f k + f l := by
    rw [huniv, Finset.sum_insert (by simp [hij, hik, hil]),
      Finset.sum_insert (by simp [hjk, hjl]),
      Finset.sum_insert (by simp [hkl]), Finset.sum_singleton]
    ring
  linarith

/-- Pair-sum identity on the Descartes cone: for any partition `{i, j} ⊔ {k, l}` of `Fin 4`,
`0 ≤ (v i + v j) * (v k + v l)`. -/
private lemma descartesForm_pair_prod_nonneg {v : Fin 4 → ℤ} (hdesc : descartesForm v = 0)
    (i j k l : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    0 ≤ (v i + v j) * (v k + v l) := by
  have hsum_eq := fin4_sum_perm v hij hik hil hjk hjl hkl
  have hsq_eq := fin4_sum_perm (fun m ↦ v m ^ 2) hij hik hil hjk hjl hkl
  unfold descartesForm at hdesc
  rw [hsum_eq, hsq_eq] at hdesc
  nlinarith [sq_nonneg (v i - v j), sq_nonneg (v k - v l)]

/-- On the positive Descartes cone, if `2 * v i > ∑ v`, then `2 * v j < ∑ v` for all `j ≠ i`. -/
private lemma descartesForm_unique_large {v : Fin 4 → ℤ} (hdesc : descartesForm v = 0)
    (hsum : 0 < v 0 + v 1 + v 2 + v 3) {i j : Fin 4} (hij : i ≠ j)
    (hi : v 0 + v 1 + v 2 + v 3 < 2 * v i) :
    2 * v j < v 0 + v 1 + v 2 + v 3 := by
  by_contra hle
  push Not at hle
  obtain ⟨k, l, hik, hil, hjk, hjl, hkl⟩ :
      ∃ k l : Fin 4, i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
    revert hij; fin_cases i <;> fin_cases j <;> decide
  have hsum_eq := fin4_sum_perm v hij hik hil hjk hjl hkl
  have hprod := descartesForm_pair_prod_nonneg hdesc i j k l hij hik hil hjk hjl hkl
  nlinarith

/-- Explicit action of `apollonianRefl i` on coordinates and coordinate sum. -/
private lemma apollonianRefl_sum (i : Fin 4) (v : Fin 4 → ℤ) :
    (apollonianRefl i *ᵥ v) i = 2 * (v 0 + v 1 + v 2 + v 3) - 3 * v i ∧
    (∀ j : Fin 4, j ≠ i → (apollonianRefl i *ᵥ v) j = v j) ∧
    ((apollonianRefl i *ᵥ v) 0 + (apollonianRefl i *ᵥ v) 1 +
      (apollonianRefl i *ᵥ v) 2 + (apollonianRefl i *ᵥ v) 3) =
      3 * (v 0 + v 1 + v 2 + v 3) - 4 * v i := by
  fin_cases i <;>
    (refine ⟨?_, ?_, ?_⟩
     · simp [apollonianRefl, S1, S2, S3, S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
     · intro j hj; fin_cases j <;>
         first | exact absurd rfl hj |
           simp [apollonianRefl, S1, S2, S3, S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
     · simp [apollonianRefl, S1, S2, S3, S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring)

/-- `apollonianRefl i` preserves `descartesForm v = 0`. -/
private lemma apollonianRefl_preserves_descartesForm (i : Fin 4) {v : Fin 4 → ℤ}
    (hdesc : descartesForm v = 0) : descartesForm (apollonianRefl i *ᵥ v) = 0 := by
  fin_cases i <;>
    (unfold descartesForm at hdesc ⊢
     simp [apollonianRefl, S1, S2, S3, S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
     linarith [show 2 * ((-v 0 + 2 * v 1 + 2 * v 2 + 2 * v 3) ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) -
         (-v 0 + 2 * v 1 + 2 * v 2 + 2 * v 3 + v 1 + v 2 + v 3) ^ 2 =
         2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) - (v 0 + v 1 + v 2 + v 3) ^ 2 by ring,
       show 2 * (v 0 ^ 2 + (2 * v 0 + -v 1 + 2 * v 2 + 2 * v 3) ^ 2 + v 2 ^ 2 + v 3 ^ 2) -
         (v 0 + (2 * v 0 + -v 1 + 2 * v 2 + 2 * v 3) + v 2 + v 3) ^ 2 =
         2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) - (v 0 + v 1 + v 2 + v 3) ^ 2 by ring,
       show 2 * (v 0 ^ 2 + v 1 ^ 2 + (2 * v 0 + 2 * v 1 + -v 2 + 2 * v 3) ^ 2 + v 3 ^ 2) -
         (v 0 + v 1 + (2 * v 0 + 2 * v 1 + -v 2 + 2 * v 3) + v 3) ^ 2 =
         2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) - (v 0 + v 1 + v 2 + v 3) ^ 2 by ring,
       show 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + (2 * v 0 + 2 * v 1 + 2 * v 2 + -v 3) ^ 2) -
         (v 0 + v 1 + v 2 + (2 * v 0 + 2 * v 1 + 2 * v 2 + -v 3)) ^ 2 =
         2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) - (v 0 + v 1 + v 2 + v 3) ^ 2 by ring])

/-- `apollonianRefl i` preserves the positive cone `0 < ∑ v` on `descartesForm v = 0`. -/
private lemma apollonianRefl_preserves_pos_cone (i : Fin 4) {v : Fin 4 → ℤ}
    (hdesc : descartesForm v = 0) (hsum : 0 < v 0 + v 1 + v 2 + v 3) :
    0 < (apollonianRefl i *ᵥ v) 0 + (apollonianRefl i *ᵥ v) 1 +
      (apollonianRefl i *ᵥ v) 2 + (apollonianRefl i *ᵥ v) 3 := by
  obtain ⟨_, _, hsum'⟩ := apollonianRefl_sum i v
  obtain ⟨j, k, l, hij, hik, hil, hjk, hjl, hkl⟩ :
      ∃ j k l : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
    fin_cases i <;> decide
  have hseq := fin4_sum_perm v hij hik hil hjk hjl hkl
  have hqeq := fin4_sum_perm (fun m ↦ v m ^ 2) hij hik hil hjk hjl hkl
  unfold descartesForm at hdesc
  rw [hseq, hqeq] at hdesc
  have htri : (v j + v k + v l) ^ 2 ≤ 3 * (v j ^ 2 + v k ^ 2 + v l ^ 2) := by
    nlinarith [sq_nonneg (v j - v k), sq_nonneg (v j - v l), sq_nonneg (v k - v l)]
  have hS3 : 0 < v j + v k + v l := by nlinarith
  have hbd : v i < 3 * (v j + v k + v l) := by nlinarith
  linarith

/-- `apollonianMonoid` preserves `descartesForm v = 0`. -/
theorem apollonianMonoid_preserves_descartesForm_s9 {g : Matrix (Fin 4) (Fin 4) ℤ}
    (hg : g ∈ apollonianMonoid) {v : Fin 4 → ℤ} (hdesc : descartesForm v = 0) :
    descartesForm (g *ᵥ v) = 0 := by
  induction hg using Submonoid.closure_induction generalizing v with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · exact apollonianRefl_preserves_descartesForm 0 hdesc
    · exact apollonianRefl_preserves_descartesForm 1 hdesc
    · exact apollonianRefl_preserves_descartesForm 2 hdesc
    · exact apollonianRefl_preserves_descartesForm 3 hdesc
  | one => simpa using hdesc
  | mul x y _ _ ihx ihy => rw [← Matrix.mulVec_mulVec]; exact ihx (ihy hdesc)

/-- `apollonianMonoid` preserves the positive Descartes cone `0 < ∑ v`. -/
theorem apollonianMonoid_preserves_pos_cone_s9 {g : Matrix (Fin 4) (Fin 4) ℤ}
    (hg : g ∈ apollonianMonoid) {v : Fin 4 → ℤ} (hdesc : descartesForm v = 0)
    (hsum : 0 < v 0 + v 1 + v 2 + v 3) :
    0 < (g *ᵥ v) 0 + (g *ᵥ v) 1 + (g *ᵥ v) 2 + (g *ᵥ v) 3 := by
  induction hg using Submonoid.closure_induction generalizing v with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · exact apollonianRefl_preserves_pos_cone 0 hdesc hsum
    · exact apollonianRefl_preserves_pos_cone 1 hdesc hsum
    · exact apollonianRefl_preserves_pos_cone 2 hdesc hsum
    · exact apollonianRefl_preserves_pos_cone 3 hdesc hsum
  | one => simpa using hsum
  | mul x y hx hy ihx ihy =>
    rw [← Matrix.mulVec_mulVec]
    exact ihx (apollonianMonoid_preserves_descartesForm_s9 hy hdesc) (ihy hdesc hsum)

/-- `apollonianRefl i` fixes `v` iff `2 * v i = ∑ v`. -/
private lemma apollonianRefl_fix_iff (i : Fin 4) (v : Fin 4 → ℤ) :
    apollonianRefl i *ᵥ v = v ↔ 2 * v i = v 0 + v 1 + v 2 + v 3 := by
  obtain ⟨hi, hne, _⟩ := apollonianRefl_sum i v
  constructor
  · intro h; have := congr_fun h i; omega
  · intro h; funext j
    by_cases hji : j = i
    · subst hji; omega
    · exact hne j hji

/-- Ping-pong on the positive Descartes cone for reduced words whose last letter satisfies
`2 * v last < ∑ v`. -/
private lemma descartes_pingpong :
    ∀ (w : List (Fin 4)) (i : Fin 4) (v : Fin 4 → ℤ),
      List.IsChain (· ≠ ·) (i :: w) →
      descartesForm v = 0 →
      0 < v 0 + v 1 + v 2 + v 3 →
      (∀ k : Fin 4, 2 * v k ≤ v 0 + v 1 + v 2 + v 3) →
      2 * v ((i :: w).getLast (List.cons_ne_nil i w)) < v 0 + v 1 + v 2 + v 3 →
      let u := evalApollonianWord (i :: w) *ᵥ v
      descartesForm u = 0 ∧
      v 0 + v 1 + v 2 + v 3 < u 0 + u 1 + u 2 + u 3 ∧
      u 0 + u 1 + u 2 + u 3 < 2 * u i := by
  intro w
  induction w with
  | nil =>
    intro i v _ hdesc hsum _ hlt
    simp only [List.getLast_singleton] at hlt
    obtain ⟨hi, _, hS⟩ := apollonianRefl_sum i v
    have hdesc' := apollonianRefl_preserves_descartesForm i hdesc
    have heval : evalApollonianWord [i] = apollonianRefl i := by simp [evalApollonianWord]
    dsimp only; rw [heval]
    exact ⟨hdesc', by omega, by omega⟩
  | cons j t ih =>
    intro i v hchain hdesc hsum hroot hlt
    have hij : i ≠ j := List.IsChain.rel hchain
    have hchain_t : List.IsChain (· ≠ ·) (j :: t) := List.IsChain.tail hchain
    have hlt' : 2 * v ((j :: t).getLast (List.cons_ne_nil j t)) < v 0 + v 1 + v 2 + v 3 := by
      simpa [List.getLast_cons (List.cons_ne_nil j t)] using hlt
    obtain ⟨hdesc_u, hsum_lt, hlarge_j⟩ := ih j v hchain_t hdesc hsum hroot hlt'
    set u := evalApollonianWord (j :: t) *ᵥ v
    have hsum_u : 0 < u 0 + u 1 + u 2 + u 3 := by omega
    have hsmall_i : 2 * u i < u 0 + u 1 + u 2 + u 3 :=
      descartesForm_unique_large hdesc_u hsum_u hij.symm hlarge_j
    obtain ⟨hi', _, hS'⟩ := apollonianRefl_sum i u
    have hdesc' := apollonianRefl_preserves_descartesForm i hdesc_u
    have heq : evalApollonianWord (i :: j :: t) *ᵥ v = apollonianRefl i *ᵥ u := by
      rw [evalApollonianWord_cons, Matrix.mulVec_mulVec]
    dsimp only; rw [heq]
    exact ⟨hdesc', by omega, by omega⟩

/-- Every element of `apollonianMonoid` is `evalApollonianWord w` for a reduced word `w`. -/
private lemma exists_reduced_word_of_mem_apollonianMonoid {g : Matrix (Fin 4) (Fin 4) ℤ}
    (hg : g ∈ apollonianMonoid) :
    ∃ w : List (Fin 4), List.IsChain (· ≠ ·) w ∧ evalApollonianWord w = g := by
  have hcons : ∀ (a : Fin 4) (w : List (Fin 4)), List.IsChain (· ≠ ·) w →
      ∃ w' : List (Fin 4), List.IsChain (· ≠ ·) w' ∧
        evalApollonianWord w' = apollonianRefl a * evalApollonianWord w := by
    intro a w hw
    cases w with
    | nil => exact ⟨[a], List.isChain_singleton a, by simp [evalApollonianWord]⟩
    | cons b t =>
      by_cases hab : a = b
      · subst hab
        refine ⟨t, List.IsChain.tail hw, ?_⟩
        rw [evalApollonianWord_cons, ← Matrix.mul_assoc, apollonianRefl_sq, one_mul]
      · exact ⟨a :: b :: t, List.isChain_cons_cons.mpr ⟨hab, hw⟩, rfl⟩
  have hmul : ∀ (w₁ w₂ : List (Fin 4)), List.IsChain (· ≠ ·) w₁ → List.IsChain (· ≠ ·) w₂ →
      ∃ w : List (Fin 4), List.IsChain (· ≠ ·) w ∧
        evalApollonianWord w = evalApollonianWord w₁ * evalApollonianWord w₂ := by
    intro w₁
    induction w₁ with
    | nil => intro w₂ _ hw₂; exact ⟨w₂, hw₂, by simp [evalApollonianWord]⟩
    | cons a t ih =>
      intro w₂ hw₁ hw₂
      obtain ⟨w', hw', heq'⟩ := ih w₂ (List.IsChain.tail hw₁) hw₂
      obtain ⟨w'', hw'', heq''⟩ := hcons a w' hw'
      refine ⟨w'', hw'', ?_⟩
      rw [heq'', heq', evalApollonianWord_cons, Matrix.mul_assoc]
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨[0], List.isChain_singleton _, by simp [evalApollonianWord, apollonianRefl]⟩
    · exact ⟨[1], List.isChain_singleton _, by simp [evalApollonianWord, apollonianRefl]⟩
    · exact ⟨[2], List.isChain_singleton _, by simp [evalApollonianWord, apollonianRefl]⟩
    · exact ⟨[3], List.isChain_singleton _, by simp [evalApollonianWord, apollonianRefl]⟩
  | one => exact ⟨[], List.isChain_nil, rfl⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨w₁, hw₁, rfl⟩ := ihx
    obtain ⟨w₂, hw₂, rfl⟩ := ihy
    exact hmul w₁ w₂ hw₁ hw₂

private lemma evalApollonianWord_reverse_mul (w : List (Fin 4)) :
    evalApollonianWord w.reverse * evalApollonianWord w = 1 := by
  induction w with
  | nil => simp [evalApollonianWord]
  | cons a t ih =>
    rw [List.reverse_cons, evalApollonianWord_append, evalApollonianWord_cons]
    simp only [evalApollonianWord_cons, evalApollonianWord_nil, mul_one, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (apollonianRefl a), apollonianRefl_sq, one_mul, ih]

private lemma evalApollonianWord_mul_reverse (w : List (Fin 4)) :
    evalApollonianWord w * evalApollonianWord w.reverse = 1 := by
  simpa using evalApollonianWord_reverse_mul w.reverse

private lemma evalApollonianWord_mem_apollonianMonoid (w : List (Fin 4)) :
    evalApollonianWord w ∈ apollonianMonoid := by
  induction w with
  | nil => exact apollonianMonoid.one_mem
  | cons a t ih =>
    rw [evalApollonianWord_cons]
    exact apollonianMonoid.mul_mem (apollonianRefl_mem_apollonianMonoid a) ih

/-- Every positive-cone Descartes quadruple lies in the `apollonianMonoid`-orbit of a root
quadruple (`∀ k, 2 * v_root k ≤ ∑ v_root`). -/
private lemma exists_root_quadruple (v : Fin 4 → ℤ) (hdesc : descartesForm v = 0)
    (hsum : 0 < v 0 + v 1 + v 2 + v 3) :
    ∃ (h : Matrix (Fin 4) (Fin 4) ℤ) (v_root : Fin 4 → ℤ),
      h ∈ apollonianMonoid ∧
      h *ᵥ v_root = v ∧
      descartesForm v_root = 0 ∧
      0 < v_root 0 + v_root 1 + v_root 2 + v_root 3 ∧
      (∀ k : Fin 4, 2 * v_root k ≤ v_root 0 + v_root 1 + v_root 2 + v_root 3) := by
  have haux : ∀ (S : ℕ) (u : Fin 4 → ℤ),
      (u 0 + u 1 + u 2 + u 3).toNat = S →
      descartesForm u = 0 →
      0 < u 0 + u 1 + u 2 + u 3 →
      ∃ (h : Matrix (Fin 4) (Fin 4) ℤ) (v_root : Fin 4 → ℤ),
        h ∈ apollonianMonoid ∧ h *ᵥ v_root = u ∧
        descartesForm v_root = 0 ∧ 0 < v_root 0 + v_root 1 + v_root 2 + v_root 3 ∧
        (∀ k : Fin 4, 2 * v_root k ≤ v_root 0 + v_root 1 + v_root 2 + v_root 3) := by
    intro S
    induction S using Nat.strongRecOn with
    | ind S ih =>
      intro u hS hdu hsu
      by_cases hroot : ∀ k : Fin 4, 2 * u k ≤ u 0 + u 1 + u 2 + u 3
      · exact ⟨1, u, apollonianMonoid.one_mem, by simp, hdu, hsu, hroot⟩
      · push Not at hroot
        obtain ⟨i, hi⟩ := hroot
        set u' := apollonianRefl i *ᵥ u
        have hdu' := apollonianRefl_preserves_descartesForm i hdu
        have hsum_pos' := apollonianRefl_preserves_pos_cone i hdu hsu
        obtain ⟨_, _, hsum'⟩ := apollonianRefl_sum i u
        have hlt_S : (u' 0 + u' 1 + u' 2 + u' 3).toNat < S := by
          have : u' 0 + u' 1 + u' 2 + u' 3 < u 0 + u 1 + u 2 + u 3 := by linarith
          omega
        obtain ⟨h, v_root, hh, hhv, hdr, hsr, hr⟩ := ih _ hlt_S u' rfl hdu' hsum_pos'
        refine ⟨apollonianRefl i * h, v_root,
          apollonianMonoid.mul_mem (apollonianRefl_mem_apollonianMonoid i) hh, ?_, hdr, hsr, hr⟩
        rw [← Matrix.mulVec_mulVec, hhv]
        simp only [u', Matrix.mulVec_mulVec, apollonianRefl_sq, Matrix.one_mulVec]
  exact haux (v 0 + v 1 + v 2 + v 3).toNat v rfl hdesc hsum

/-- A nonneg root quadruple stays nonneg under every reduced word in `apollonianMonoid`. -/
private lemma apollonian_word_preserves_nonneg_root {u : Fin 4 → ℤ}
    (hdesc : descartesForm u = 0) (hsum : 0 < u 0 + u 1 + u 2 + u 3)
    (hnn : ∀ k : Fin 4, 0 ≤ u k) (hroot : ∀ k : Fin 4, 2 * u k ≤ u 0 + u 1 + u 2 + u 3) :
    ∀ (w : List (Fin 4)), List.IsChain (· ≠ ·) w →
      ∀ k : Fin 4, 0 ≤ (evalApollonianWord w *ᵥ u) k := by
  have haux : ∀ (n : ℕ) (w : List (Fin 4)), w.length = n → List.IsChain (· ≠ ·) w →
      ∀ k : Fin 4, 0 ≤ (evalApollonianWord w *ᵥ u) k := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hlen hchain k
      cases w with
      | nil => simpa [evalApollonianWord] using hnn k
      | cons i t =>
        by_cases hlast :
            2 * u ((i :: t).getLast (List.cons_ne_nil i t)) = u 0 + u 1 + u 2 + u 3
        · cases t with
          | nil =>
            simp only [List.getLast_singleton] at hlast
            have hfix := (apollonianRefl_fix_iff i u).mpr hlast
            simpa [evalApollonianWord, hfix] using hnn k
          | cons j t' =>
            have hsnoc : j :: t' =
                (j :: t').dropLast ++ [(j :: t').getLast (List.cons_ne_nil j t')] :=
              (List.dropLast_append_getLast (List.cons_ne_nil j t')).symm
            have hfix : apollonianRefl ((j :: t').getLast (List.cons_ne_nil j t')) *ᵥ u = u :=
              (apollonianRefl_fix_iff _ u).mpr (by
                simpa [List.getLast_cons (List.cons_ne_nil j t')] using hlast)
            have hdrop : evalApollonianWord (i :: j :: t') *ᵥ u =
                evalApollonianWord (i :: (j :: t').dropLast) *ᵥ u := by
              conv_lhs => rw [hsnoc, ← List.cons_append, evalApollonianWord_append,
                ← Matrix.mulVec_mulVec]
              simp [evalApollonianWord, hfix]
            rw [hdrop]
            have hsub_chain : List.IsChain (· ≠ ·) (i :: (j :: t').dropLast) :=
              List.IsChain.prefix hchain (List.cons_prefix_cons.mpr ⟨rfl, List.dropLast_prefix _⟩)
            have hlt_len : (i :: (j :: t').dropLast).length < n := by
              simp only [List.length_cons, List.length_dropLast] at hlen ⊢; omega
            exact ih _ hlt_len _ rfl hsub_chain k
        · have hlt : 2 * u ((i :: t).getLast (List.cons_ne_nil i t)) <
              u 0 + u 1 + u 2 + u 3 := lt_of_le_of_ne (hroot _) hlast
          cases t with
          | nil =>
            obtain ⟨hi, hne, _⟩ := apollonianRefl_sum i u
            have heval : evalApollonianWord [i] = apollonianRefl i := by simp [evalApollonianWord]
            rw [heval]
            by_cases hki : k = i
            · subst hki; have := hroot k; have := hnn k; omega
            · rw [hne k hki]; exact hnn k
          | cons j t' =>
            have hlt_len : (j :: t').length < n := by simp only [List.length_cons] at hlen ⊢; omega
            have hvt_nn := ih _ hlt_len (j :: t') rfl (List.IsChain.tail hchain)
            have hlt' : 2 * u ((j :: t').getLast (List.cons_ne_nil j t')) <
                u 0 + u 1 + u 2 + u 3 := by
              simpa [List.getLast_cons (List.cons_ne_nil j t')] using hlt
            obtain ⟨hdu', hsum_lt, hlarge_j⟩ :=
              descartes_pingpong t' j u (List.IsChain.tail hchain) hdesc hsum hroot hlt'
            set v := evalApollonianWord (j :: t') *ᵥ u
            have hij : i ≠ j := List.IsChain.rel hchain
            have hsmall_i : 2 * v i < v 0 + v 1 + v 2 + v 3 :=
              descartesForm_unique_large hdu' (by omega) hij.symm hlarge_j
            obtain ⟨hi', hne', _⟩ := apollonianRefl_sum i v
            have heq : evalApollonianWord (i :: j :: t') *ᵥ u = apollonianRefl i *ᵥ v := by
              rw [evalApollonianWord_cons, Matrix.mulVec_mulVec]
            rw [heq]
            by_cases hki : k = i
            · subst hki; have := hvt_nn k; omega
            · rw [hne' k hki]; exact hvt_nn k
  exact fun w hw k ↦ haux w.length w rfl hw k

/-- Any bounded Descartes quadruple (`v₀ 0 < 0 < v₀ 1, v₀ 2, v₀ 3`) has stabilizer of size at most
`2` in `apollonianMonoid`, so for any target `v'`, at most `2` elements of `apollonianSpinGroup`
satisfy `apollonianSpinToSO g *ᵥ v₀ = v'`. -/
theorem apollonianSpinToSO_stabilizer_le_two {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (hsum : 0 < v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3) (hneg : ∃ i₀ : Fin 4, v₀ i₀ < 0) (v' : Fin 4 → ℤ) :
    ∃ g₁ g₂ : apollonianSpinGroup,
      ∀ g : apollonianSpinGroup, apollonianSpinToSO g *ᵥ v₀ = v' → g = g₁ ∨ g = g₂ := by
  obtain ⟨h, v_root, hh_mem, hhv, hdr, hsr, hroot⟩ := exists_root_quadruple v₀ hdesc hsum
  obtain ⟨wh, _, rfl⟩ := exists_reduced_word_of_mem_apollonianMonoid hh_mem
  have hatmost1 : ∀ i j : Fin 4,
      2 * v_root i = v_root 0 + v_root 1 + v_root 2 + v_root 3 →
      2 * v_root j = v_root 0 + v_root 1 + v_root 2 + v_root 3 → i = j := by
    intro i j hi hj
    by_contra hij
    obtain ⟨k, l, hik, hil, hjk, hjl, hkl⟩ :
        ∃ k l : Fin 4, i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
      revert hij; fin_cases i <;> fin_cases j <;> decide
    have hseq := fin4_sum_perm v_root hij hik hil hjk hjl hkl
    have hqeq := fin4_sum_perm (fun m ↦ v_root m ^ 2) hij hik hil hjk hjl hkl
    have hdr' := hdr
    unfold descartesForm at hdr'
    rw [hseq, hqeq] at hdr'
    have hkl0 : v_root k = 0 ∧ v_root l = 0 := by
      have h1' : v_root k + v_root l = 0 := by linarith
      have h2' : v_root k ^ 2 + v_root l ^ 2 = 0 := by nlinarith [sq_nonneg (v_root i - v_root j)]
      exact ⟨by nlinarith, by nlinarith⟩
    have hnn : ∀ m : Fin 4, 0 ≤ v_root m := by
      have huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [Finset.card_insert_of_notMem (by simp [hij, hik, hil]),
          Finset.card_insert_of_notMem (by simp [hjk, hjl]),
          Finset.card_insert_of_notMem (by simp [hkl]), Finset.card_singleton, Fintype.card_fin]
      intro m
      have hm : m ∈ ({i, j, k, l} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ m
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> omega
    obtain ⟨wh', hwh'_red, hwh'_eq⟩ :=
      exists_reduced_word_of_mem_apollonianMonoid (evalApollonianWord_mem_apollonianMonoid wh)
    obtain ⟨i_neg, hi_neg⟩ := hneg
    have hv0_nn := apollonian_word_preserves_nonneg_root hdr hsr hnn hroot wh' hwh'_red i_neg
    rw [hwh'_eq, hhv] at hv0_nn
    omega
  have hstab_root : ∃ s : Matrix (Fin 4) (Fin 4) ℤ,
      ∀ m : Matrix (Fin 4) (Fin 4) ℤ, m ∈ apollonianMonoid → m *ᵥ v_root = v_root →
        m = 1 ∨ m = s := by
    by_cases hex : ∃ i₀ : Fin 4, 2 * v_root i₀ = v_root 0 + v_root 1 + v_root 2 + v_root 3
    · obtain ⟨i₀, hi₀⟩ := hex
      refine ⟨apollonianRefl i₀, fun m hm hfix ↦ ?_⟩
      obtain ⟨w, hw_red, rfl⟩ := exists_reduced_word_of_mem_apollonianMonoid hm
      cases w with
      | nil => exact Or.inl rfl
      | cons a t =>
        by_cases hlast : (a :: t).getLast (List.cons_ne_nil a t) = i₀
        · cases t with
          | nil =>
            simp only [List.getLast_singleton] at hlast
            subst hlast; exact Or.inr (by simp [evalApollonianWord])
          | cons b t' =>
            exfalso
            have hsnoc : b :: t' = (b :: t').dropLast ++ [i₀] := by
              have h1 := (List.dropLast_append_getLast (List.cons_ne_nil b t')).symm
              simp only [List.getLast_cons (List.cons_ne_nil b t')] at hlast
              simpa [hlast] using h1
            set w' := a :: (b :: t').dropLast
            have hw'_red : List.IsChain (· ≠ ·) w' :=
              List.IsChain.prefix hw_red (List.cons_prefix_cons.mpr ⟨rfl, List.dropLast_prefix _⟩)
            have hw'_last_ne : w'.getLast (List.cons_ne_nil a _) ≠ i₀ := by
              have hchain_app : List.IsChain (· ≠ ·) (w' ++ [i₀]) := by
                rwa [show w' ++ [i₀] = a :: b :: t' by
                  simp only [w', List.cons_append]; rw [← hsnoc]]
              have := (List.isChain_append.mp hchain_app).2.2
              exact this (w'.getLast (List.cons_ne_nil a _))
                (List.getLast?_eq_some_getLast (List.cons_ne_nil a _)) i₀ (by simp)
            have hw'_lt : 2 * v_root (w'.getLast (List.cons_ne_nil a _)) <
                v_root 0 + v_root 1 + v_root 2 + v_root 3 :=
              lt_of_le_of_ne (hroot _) (fun heq ↦ hw'_last_ne (hatmost1 _ _ heq hi₀))
            have heval_eq : evalApollonianWord (a :: b :: t') *ᵥ v_root =
                evalApollonianWord w' *ᵥ v_root := by
              have hfix0 : apollonianRefl i₀ *ᵥ v_root = v_root :=
                (apollonianRefl_fix_iff i₀ v_root).mpr hi₀
              conv_lhs => rw [show a :: b :: t' = w' ++ [i₀] by
                simp only [w', List.cons_append]; rw [← hsnoc]]
              rw [evalApollonianWord_append, ← Matrix.mulVec_mulVec]
              simp [evalApollonianWord, hfix0]
            have hsum_gt := (descartes_pingpong (b :: t').dropLast a v_root hw'_red hdr hsr
              hroot hw'_lt).2.1
            rw [← heval_eq, hfix] at hsum_gt
            omega
        · exfalso
          have hlt : 2 * v_root ((a :: t).getLast (List.cons_ne_nil a t)) <
              v_root 0 + v_root 1 + v_root 2 + v_root 3 :=
            lt_of_le_of_ne (hroot _) (fun heq ↦ hlast (hatmost1 _ _ heq hi₀))
          have hsum_gt := (descartes_pingpong t a v_root hw_red hdr hsr hroot hlt).2.1
          rw [hfix] at hsum_gt
          omega
    · refine ⟨1, fun m hm hfix ↦ Or.inl ?_⟩
      obtain ⟨w, hw_red, rfl⟩ := exists_reduced_word_of_mem_apollonianMonoid hm
      cases w with
      | nil => rfl
      | cons a t =>
        exfalso
        have hlt : 2 * v_root ((a :: t).getLast (List.cons_ne_nil a t)) <
            v_root 0 + v_root 1 + v_root 2 + v_root 3 :=
          lt_of_le_of_ne (hroot _) (fun heq ↦ hex ⟨_, heq⟩)
        have hsum_gt := (descartes_pingpong t a v_root hw_red hdr hsr hroot hlt).2.1
        rw [hfix] at hsum_gt
        omega
  obtain ⟨s, hs⟩ := hstab_root
  by_cases hex1 : ∃ g₁ : apollonianSpinGroup, apollonianSpinToSO g₁ *ᵥ v₀ = v'
  · obtain ⟨g₁, hg₁⟩ := hex1
    by_cases hex2 : ∃ g₂ : apollonianSpinGroup, apollonianSpinToSO g₂ *ᵥ v₀ = v' ∧ g₂ ≠ g₁
    · obtain ⟨g₂, hg₂, hg₂_ne⟩ := hex2
      refine ⟨g₁, g₂, fun g hg ↦ ?_⟩
      by_cases hgg1 : g = g₁
      · exact Or.inl hgg1
      · right
        have hconj : ∀ x : apollonianSpinGroup, apollonianSpinToSO x *ᵥ v₀ = v' → x ≠ g₁ →
            evalApollonianWord wh.reverse * apollonianSpinToSO (g₁⁻¹ * x) *
              evalApollonianWord wh = s := by
          intro x hx hne
          have hmem : evalApollonianWord wh.reverse * apollonianSpinToSO (g₁⁻¹ * x) *
              evalApollonianWord wh ∈ apollonianMonoid :=
            apollonianMonoid.mul_mem
              (apollonianMonoid.mul_mem (evalApollonianWord_mem_apollonianMonoid _)
                (apollonianSOMonoid_le_apollonianMonoid
                  (apollonianSpinToSO_mem_apollonianSOMonoid _)))
              (evalApollonianWord_mem_apollonianMonoid _)
          have hfix_r : (evalApollonianWord wh.reverse * apollonianSpinToSO (g₁⁻¹ * x) *
              evalApollonianWord wh) *ᵥ v_root = v_root := by
            rw [← Matrix.mulVec_mulVec, hhv, ← Matrix.mulVec_mulVec,
              apollonianSpinToSO_mul g₁⁻¹ x, ← Matrix.mulVec_mulVec, hx, ← hg₁,
              Matrix.mulVec_mulVec v₀ (apollonianSpinToSO g₁⁻¹) (apollonianSpinToSO g₁),
              ← apollonianSpinToSO_mul, inv_mul_cancel, apollonianSpinToSO_one,
              Matrix.one_mulVec, ← hhv, Matrix.mulVec_mulVec, evalApollonianWord_reverse_mul,
              Matrix.one_mulVec]
          rcases hs _ hmem hfix_r with h1 | hs_eq
          · exfalso
            have hso : apollonianSpinToSO (g₁⁻¹ * x) = 1 := by
              calc apollonianSpinToSO (g₁⁻¹ * x)
                  = evalApollonianWord wh *
                      (evalApollonianWord wh.reverse * apollonianSpinToSO (g₁⁻¹ * x) *
                        evalApollonianWord wh) * evalApollonianWord wh.reverse := by
                    simp only [Matrix.mul_assoc, evalApollonianWord_mul_reverse, mul_one]
                    rw [← Matrix.mul_assoc, evalApollonianWord_mul_reverse, one_mul]
                _ = evalApollonianWord wh * 1 * evalApollonianWord wh.reverse := by rw [h1]
                _ = 1 := by rw [mul_one, evalApollonianWord_mul_reverse]
            have hxeq : g₁⁻¹ * x = 1 :=
              apollonianSpinToSO_injective (hso.trans apollonianSpinToSO_one.symm)
            exact hne (by simpa using congr_arg (g₁ * ·) hxeq)
          · exact hs_eq
        have heq_conj : evalApollonianWord wh.reverse * apollonianSpinToSO (g₁⁻¹ * g) *
            evalApollonianWord wh =
            evalApollonianWord wh.reverse * apollonianSpinToSO (g₁⁻¹ * g₂) *
              evalApollonianWord wh := by
          rw [hconj g hg hgg1, hconj g₂ hg₂ hg₂_ne]
        have hso_eq : apollonianSpinToSO (g₁⁻¹ * g) = apollonianSpinToSO (g₁⁻¹ * g₂) := by
          calc apollonianSpinToSO (g₁⁻¹ * g)
              = evalApollonianWord wh *
                  (evalApollonianWord wh.reverse * apollonianSpinToSO (g₁⁻¹ * g) *
                    evalApollonianWord wh) * evalApollonianWord wh.reverse := by
                simp only [Matrix.mul_assoc, evalApollonianWord_mul_reverse, mul_one]
                rw [← Matrix.mul_assoc, evalApollonianWord_mul_reverse, one_mul]
            _ = evalApollonianWord wh *
                  (evalApollonianWord wh.reverse * apollonianSpinToSO (g₁⁻¹ * g₂) *
                    evalApollonianWord wh) * evalApollonianWord wh.reverse := by rw [heq_conj]
            _ = apollonianSpinToSO (g₁⁻¹ * g₂) := by
                simp only [Matrix.mul_assoc, evalApollonianWord_mul_reverse, mul_one]
                rw [← Matrix.mul_assoc, evalApollonianWord_mul_reverse, one_mul]
        have hmul_eq : g₁⁻¹ * g = g₁⁻¹ * g₂ := apollonianSpinToSO_injective hso_eq
        exact mul_left_cancel hmul_eq
    · push Not at hex2
      exact ⟨g₁, g₁, fun g hg ↦ Or.inl (hex2 g hg)⟩
  · push Not at hex1
    exact ⟨1, 1, fun g hg ↦ absurd hg (hex1 g)⟩

/-- Product-ensemble fiber bound: for a bounded Descartes quadruple `v₀` and any target `v'`,
at most `2 * #(apollonianSpinBall R₁)` pairs `p' ∈ spinProdEnsemble R₁ R₂` satisfy
`spinProdMat R₁ R₂ p' *ᵥ v₀ = v'`. -/
theorem spinProdMat_fiber_card_le {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (hsum : 0 < v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3) (hneg : ∃ i₀ : Fin 4, v₀ i₀ < 0)
    (R₁ R₂ : ℝ) (v' : Fin 4 → ℤ) :
    ((spinProdEnsemble R₁ R₂).filter (fun p' ↦ spinProdMat R₁ R₂ p' *ᵥ v₀ = v')).card ≤
      2 * (apollonianSpinBall R₁).card := by
  classical
  obtain ⟨g₁, g₂, hg⟩ := apollonianSpinToSO_stabilizer_le_two hdesc hsum hneg v'
  set S := (spinProdEnsemble R₁ R₂).filter (fun p' ↦ spinProdMat R₁ R₂ p' *ᵥ v₀ = v')
  let toG : ({x // x ∈ apollonianSpinBall R₁} × {x // x ∈ apollonianSpinBall R₂}) →
      apollonianSpinGroup := fun p' ↦
    ⟨p'.1.val, ((mem_apollonianSpinBall R₁ p'.1.val).mp p'.1.property).2⟩ *
    ⟨p'.2.val, ((mem_apollonianSpinBall R₂ p'.2.val).mp p'.2.property).2⟩
  let φ : ({x // x ∈ apollonianSpinBall R₁} × {x // x ∈ apollonianSpinBall R₂}) →
      {x // x ∈ apollonianSpinBall R₁} × Bool :=
    fun p' ↦ (p'.1, decide (toG p' = g₁))
  have hinj : Set.InjOn φ (S : Set _) := by
    intro p₁ hp₁ p₂ hp₂ hφ
    have hp₁' : apollonianSpinToSO (toG p₁) *ᵥ v₀ = v' := (Finset.mem_filter.mp hp₁).2
    have hp₂' : apollonianSpinToSO (toG p₂) *ᵥ v₀ = v' := (Finset.mem_filter.mp hp₂).2
    have h1eq : p₁.1 = p₂.1 := congr_arg (fun x ↦ x.1) hφ
    have hbeq : decide (toG p₁ = g₁) = decide (toG p₂ = g₁) := congr_arg (fun x ↦ x.2) hφ
    have hprod_eq : toG p₁ = toG p₂ := by
      rcases hg _ hp₁' with h1' | h1' <;> rcases hg _ hp₂' with h2' | h2'
      · rw [h1', h2']
      · simp only [h1', decide_true] at hbeq
        have : toG p₂ = g₁ := of_decide_eq_true hbeq.symm
        rw [h1', this]
      · simp only [h2', decide_true] at hbeq
        have : toG p₁ = g₁ := of_decide_eq_true hbeq
        rw [this, h2']
      · rw [h1', h2']
    have h1g : (⟨p₁.1.val, ((mem_apollonianSpinBall R₁ p₁.1.val).mp p₁.1.property).2⟩ :
        apollonianSpinGroup) =
        ⟨p₂.1.val, ((mem_apollonianSpinBall R₁ p₂.1.val).mp p₂.1.property).2⟩ :=
      Subtype.ext (congr_arg (fun x : {x // x ∈ apollonianSpinBall R₁} ↦ x.val) h1eq)
    have h2g : (⟨p₁.2.val, ((mem_apollonianSpinBall R₂ p₁.2.val).mp p₁.2.property).2⟩ :
        apollonianSpinGroup) =
        ⟨p₂.2.val, ((mem_apollonianSpinBall R₂ p₂.2.val).mp p₂.2.property).2⟩ := by
      dsimp only [toG] at hprod_eq
      rw [h1g] at hprod_eq
      exact mul_left_cancel hprod_eq
    have h2val : p₁.2.val = p₂.2.val := congr_arg (fun x : apollonianSpinGroup ↦ x.val) h2g
    exact Prod.ext h1eq (Subtype.ext h2val)
  calc S.card = (S.image φ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((apollonianSpinBall R₁).attach ×ˢ (Finset.univ : Finset Bool)).card :=
        Finset.card_le_card fun y hy ↦ by
          obtain ⟨p', _, rfl⟩ := Finset.mem_image.mp hy
          exact Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩
    _ = 2 * (apollonianSpinBall R₁).card := by
        rw [Finset.card_product, Finset.card_attach, Finset.card_univ, Fintype.card_bool, mul_comm]

end Papers.arxiv_1205_4416
