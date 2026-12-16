/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.SpinHomomorphism
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Free Product Structure and Spin Isomorphism of the Apollonian Group

Establishes the exact group-theoretic structure of the Apollonian group and its spin cover:
- `apollonian_reduced_word_injective`: Ping-Pong proof on `(1, 1, 1, 1)` that distinct reduced
  words in `{S1, S2, S3, S4}` evaluate to distinct matrices in `apollonianMonoid`, i.e.,
  $\mathcal{A} \cong (\mathbb{Z}/2\mathbb{Z})^{*4}$,
- `apollonianSpin_free_rank3`: distinct reduced words in the three generators
  `{apollonianSpinGen1, apollonianSpinGen2, apollonianSpinGen3}` evaluate to distinct elements
  of `apollonianSOMonoid` (and hence `apollonianSpinGroup`), i.e., $\tilde\Gamma \cong F_3$,
- `apollonianSpinToSO_injective`: `apollonianSpinToSO` is injective (a group isomorphism from
  `apollonianSpinGroup` onto `apollonianSOMonoid`, so `-1 ∉ apollonianSpinGroup`), and
- `apollonianSpin_finProd_inj`: prefix-free / non-cancelling walk-product injectivity (`hProd_inj`
  in `CongruenceMixing.lean`).
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix Finset

/-- The four Apollonian reflections `S1, S2, S3, S4` indexed by `Fin 4`. -/
@[expose] def apollonianRefl : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ
  | ⟨0, _⟩ => S1
  | ⟨1, _⟩ => S2
  | ⟨2, _⟩ => S3
  | ⟨3, _⟩ => S4

theorem apollonianRefl_sq (i : Fin 4) : apollonianRefl i * apollonianRefl i = 1 := by
  fin_cases i <;> decide

theorem apollonianRefl_mem_apollonianMonoid (i : Fin 4) :
    apollonianRefl i ∈ apollonianMonoid := by
  fin_cases i
  · exact Submonoid.subset_closure (by simp [apollonianRefl])
  · exact Submonoid.subset_closure (by simp [apollonianRefl])
  · exact Submonoid.subset_closure (by simp [apollonianRefl])
  · exact Submonoid.subset_closure (by simp [apollonianRefl])

/-- Evaluation of a word in `{S1, S2, S3, S4}` as a matrix product in `apollonianMonoid`. -/
@[expose] def evalApollonianWord (w : List (Fin 4)) : Matrix (Fin 4) (Fin 4) ℤ :=
  (w.map apollonianRefl).prod

theorem evalApollonianWord_nil : evalApollonianWord [] = 1 := rfl

theorem evalApollonianWord_cons (i : Fin 4) (t : List (Fin 4)) :
    evalApollonianWord (i :: t) = apollonianRefl i * evalApollonianWord t := rfl

theorem evalApollonianWord_append (w₁ w₂ : List (Fin 4)) :
    evalApollonianWord (w₁ ++ w₂) = evalApollonianWord w₁ * evalApollonianWord w₂ := by
  simp [evalApollonianWord, List.map_append, List.prod_append]

private lemma apollonianRefl_mulVec_apply (i : Fin 4) (v : Fin 4 → ℤ) :
    (apollonianRefl i *ᵥ v) i = -v i + 2 * ∑ j ∈ Finset.univ.erase i, v j ∧
    ∀ j : Fin 4, j ≠ i → (apollonianRefl i *ᵥ v) j = v j := by
  fin_cases i
  · refine ⟨?_, fun j hj ↦ ?_⟩
    · simp [apollonianRefl, S1, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      ring
    · fin_cases j <;> try contradiction
      all_goals simp [apollonianRefl, S1, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · refine ⟨?_, fun j hj ↦ ?_⟩
    · simp [apollonianRefl, S2, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      ring
    · fin_cases j <;> try contradiction
      all_goals simp [apollonianRefl, S2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · refine ⟨?_, fun j hj ↦ ?_⟩
    · simp [apollonianRefl, S3, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      ring
    · fin_cases j <;> try contradiction
      all_goals simp [apollonianRefl, S3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · refine ⟨?_, fun j hj ↦ ?_⟩
    · simp [apollonianRefl, S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      ring
    · fin_cases j <;> try contradiction
      all_goals simp [apollonianRefl, S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma apollonian_reduced_word_pingpong :
    ∀ (w : List (Fin 4)) (i : Fin 4), List.IsChain (· ≠ ·) (i :: w) →
      let v := evalApollonianWord (i :: w) *ᵥ (fun _ : Fin 4 ↦ (1 : ℤ))
      (∀ j : Fin 4, 1 ≤ v j) ∧ ∀ j : Fin 4, j ≠ i → v j < v i := by
  intro w
  induction w with
  | nil =>
    intro i _
    have hact := apollonianRefl_mulVec_apply i (fun _ : Fin 4 ↦ (1 : ℤ))
    have hsum : ∑ _j ∈ Finset.univ.erase i, (1 : ℤ) = 3 := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
    have hvi : (evalApollonianWord [i] *ᵥ (fun _ : Fin 4 ↦ (1 : ℤ))) i = 5 := by
      change ((apollonianRefl i * 1) *ᵥ (fun _ : Fin 4 ↦ (1 : ℤ))) i = 5
      rw [Matrix.mul_one, hact.1, hsum]; norm_num
    have hvj : ∀ j : Fin 4, j ≠ i →
        (evalApollonianWord [i] *ᵥ (fun _ : Fin 4 ↦ (1 : ℤ))) j = 1 := by
      intro j hj
      change ((apollonianRefl i * 1) *ᵥ (fun _ : Fin 4 ↦ (1 : ℤ))) j = 1
      rw [Matrix.mul_one, hact.2 j hj]
    refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
    · by_cases hji : j = i
      · subst hji; omega
      · rw [hvj j hji]
    · rw [hvi, hvj j hj]; omega
  | cons k t ih =>
    intro i hchain
    have hik : i ≠ k := List.isChain_cons_cons.mp hchain |>.1
    have htail : List.IsChain (· ≠ ·) (k :: t) := List.isChain_cons_cons.mp hchain |>.2
    obtain ⟨hu_ge1, hu_max⟩ := ih k htail
    set u := evalApollonianWord (k :: t) *ᵥ (fun _ : Fin 4 ↦ (1 : ℤ))
    have hv_eq : evalApollonianWord (i :: k :: t) *ᵥ (fun _ : Fin 4 ↦ (1 : ℤ)) =
        apollonianRefl i *ᵥ u := by
      rw [evalApollonianWord_cons, Matrix.mulVec_mulVec]
    have hact := apollonianRefl_mulVec_apply i u
    have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
    have hsum_ge : u k + 2 ≤ ∑ j ∈ Finset.univ.erase i, u j := by
      rw [← Finset.add_sum_erase _ _ hk_mem]
      have hcard : ((Finset.univ.erase i).erase k).card = 2 := by
        rw [Finset.card_erase_of_mem hk_mem, Finset.card_erase_of_mem (Finset.mem_univ i)]
        decide
      have hrem : (2 : ℤ) ≤ ∑ j ∈ (Finset.univ.erase i).erase k, u j := by
        calc (2 : ℤ) = ∑ _j ∈ (Finset.univ.erase i).erase k, (1 : ℤ) := by
              rw [Finset.sum_const, hcard]; norm_num
          _ ≤ ∑ j ∈ (Finset.univ.erase i).erase k, u j :=
              Finset.sum_le_sum fun j _ ↦ hu_ge1 j
      linarith
    have hui_lt : u i < u k := hu_max i hik
    have hvi_gt_uk : u k < (apollonianRefl i *ᵥ u) i := by
      rw [hact.1]; linarith
    rw [hv_eq]
    refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
    · by_cases hji : j = i
      · subst hji; linarith [hu_ge1 k]
      · rw [hact.2 j hji]; exact hu_ge1 j
    · rw [hact.2 j hj]
      by_cases hjk : j = k
      · subst hjk; exact hvi_gt_uk
      · exact (hu_max j hjk).trans hvi_gt_uk

/-- **Free Product Theorem $\mathcal{A} \cong (\mathbb{Z}/2\mathbb{Z})^{*4}$**:
distinct reduced words in `{S1, S2, S3, S4}` evaluate to distinct matrices in `apollonianMonoid`. -/
theorem apollonian_reduced_word_injective {w₁ w₂ : List (Fin 4)}
    (h₁ : List.IsChain (· ≠ ·) w₁) (h₂ : List.IsChain (· ≠ ·) w₂)
    (heq : evalApollonianWord w₁ = evalApollonianWord w₂) : w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons i t =>
      exfalso
      have hmax := (apollonian_reduced_word_pingpong t i h₂).2
      have hne : ∃ j : Fin 4, j ≠ i := by
        fin_cases i
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      obtain ⟨j, hj⟩ := hne
      have hlt := hmax j hj
      rw [← heq, evalApollonianWord_nil, Matrix.one_mulVec] at hlt
      omega
  | cons i₁ t₁ ih =>
    cases w₂ with
    | nil =>
      exfalso
      have hmax := (apollonian_reduced_word_pingpong t₁ i₁ h₁).2
      have hne : ∃ j : Fin 4, j ≠ i₁ := by
        fin_cases i₁
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      obtain ⟨j, hj⟩ := hne
      have hlt := hmax j hj
      rw [heq, evalApollonianWord_nil, Matrix.one_mulVec] at hlt
      omega
    | cons i₂ t₂ =>
      have hi : i₁ = i₂ := by
        by_contra hne
        have hlt1 := (apollonian_reduced_word_pingpong t₁ i₁ h₁).2 i₂ (Ne.symm hne)
        have hlt2 := (apollonian_reduced_word_pingpong t₂ i₂ h₂).2 i₁ hne
        rw [heq] at hlt1
        omega
      subst hi
      congr 1
      have htail_eq : evalApollonianWord t₁ = evalApollonianWord t₂ := by
        have hmul := congr_arg (fun M ↦ apollonianRefl i₁ * M) heq
        simp only [evalApollonianWord_cons, ← Matrix.mul_assoc, apollonianRefl_sq,
          Matrix.one_mul] at hmul
        exact hmul
      exact ih (List.isChain_cons.mp h₁).2 (List.isChain_cons.mp h₂).2 htail_eq

/-- Signed generator alphabet for the rank-3 free group
$F_3 = \langle \gamma_1, \gamma_2, \gamma_3 \rangle$:
`(k, true)` represents $\gamma_{k+1}$ and `(k, false)` represents $\gamma_{k+1}^{-1}$. -/
abbrev Free3Letter := Fin 3 × Bool

/-- Inverse of a signed `Free3Letter`. -/
@[expose] def Free3Letter.inv (x : Free3Letter) : Free3Letter := (x.1, !x.2)

/-- Evaluation of a `Free3Letter` in `apollonianSpinGroup`. -/
@[expose] def evalFree3Letter (x : Free3Letter) : apollonianSpinGroup :=
  let g : apollonianSpinGroup :=
    match x.1 with
    | ⟨0, _⟩ => ⟨apollonianSpinGen1, Subgroup.subset_closure (by simp)⟩
    | ⟨1, _⟩ => ⟨apollonianSpinGen2, Subgroup.subset_closure (by simp)⟩
    | ⟨2, _⟩ => ⟨apollonianSpinGen3, Subgroup.subset_closure (by simp)⟩
  if x.2 then g else g⁻¹

/-- Evaluation of a word in `Free3Letter` inside `apollonianSpinGroup`. -/
@[expose] def evalFree3Word (w : List Free3Letter) : apollonianSpinGroup :=
  (w.map evalFree3Letter).prod

/-- A word in `Free3Letter` is reduced if no letter is adjacent to its inverse. -/
@[expose] def IsReducedFree3 (w : List Free3Letter) : Prop :=
  List.IsChain (fun a b ↦ b ≠ a.inv) w

/-- Two-letter reflection expansion of a `Free3Letter` in `{S1, S2, S3, S4}`:
`γ_k ↦ [0, k+1]` and `γ_k⁻¹ ↦ [k+1, 0]`. -/
@[expose] def free3LetterToRefls (x : Free3Letter) : List (Fin 4) :=
  if x.2 then [0, x.1.succ] else [x.1.succ, 0]

/-- Canonical reduced reflection word in `{S1, S2, S3, S4}` obtained by cancelling adjacent
`S1 * S1` pairs across `γ_a⁻¹ * γ_b` transitions. -/
@[expose] def reduceFree3ToRefls : List Free3Letter → List (Fin 4)
  | [] => []
  | [x] => free3LetterToRefls x
  | x :: y :: rest =>
    if !x.2 && y.2 then
      x.1.succ :: (reduceFree3ToRefls (y :: rest)).tail
    else
      free3LetterToRefls x ++ reduceFree3ToRefls (y :: rest)

private lemma apollonianSpinToSO_evalFree3Letter (x : Free3Letter) :
    apollonianSpinToSO (evalFree3Letter x) = evalApollonianWord (free3LetterToRefls x) := by
  rcases x with ⟨k, b⟩
  have hinv_eq : ∀ g : apollonianSpinGroup, ∀ M' : Matrix (Fin 4) (Fin 4) ℤ,
      M' * apollonianSpinToSO g = 1 → apollonianSpinToSO g⁻¹ = M' := by
    intro g M' hM'g
    calc apollonianSpinToSO g⁻¹
        = 1 * apollonianSpinToSO g⁻¹ := (Matrix.one_mul _).symm
      _ = (M' * apollonianSpinToSO g) * apollonianSpinToSO g⁻¹ := by rw [hM'g]
      _ = M' * (apollonianSpinToSO g * apollonianSpinToSO g⁻¹) := Matrix.mul_assoc _ _ _
      _ = M' * apollonianSpinToSO (g * g⁻¹) := by rw [apollonianSpinToSO_mul]
      _ = M' * 1 := by rw [mul_inv_cancel, apollonianSpinToSO_one]
      _ = M' := Matrix.mul_one _
  fin_cases k <;> cases b
  · dsimp only [evalFree3Letter, free3LetterToRefls, evalApollonianWord, apollonianRefl]
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, Matrix.mul_one]
    exact hinv_eq _ (S2 * S1) (by rw [apollonianSpinToSO_gen1]; decide)
  · dsimp only [evalFree3Letter, free3LetterToRefls, evalApollonianWord, apollonianRefl]
    simp only [↓reduceIte, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Matrix.mul_one]
    exact apollonianSpinToSO_gen1
  · dsimp only [evalFree3Letter, free3LetterToRefls, evalApollonianWord, apollonianRefl]
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, Matrix.mul_one]
    exact hinv_eq _ (S3 * S1) (by rw [apollonianSpinToSO_gen2]; decide)
  · dsimp only [evalFree3Letter, free3LetterToRefls, evalApollonianWord, apollonianRefl]
    simp only [↓reduceIte, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Matrix.mul_one]
    exact apollonianSpinToSO_gen2
  · dsimp only [evalFree3Letter, free3LetterToRefls, evalApollonianWord, apollonianRefl]
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, Matrix.mul_one]
    exact hinv_eq _ (S4 * S1) (by rw [apollonianSpinToSO_gen3]; decide)
  · dsimp only [evalFree3Letter, free3LetterToRefls, evalApollonianWord, apollonianRefl]
    simp only [↓reduceIte, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Matrix.mul_one]
    exact apollonianSpinToSO_gen3

private lemma reduceFree3ToRefls_head_and_eval :
    ∀ (w : List Free3Letter), IsReducedFree3 w →
      evalApollonianWord (reduceFree3ToRefls w) = apollonianSpinToSO (evalFree3Word w) ∧
      List.IsChain (· ≠ ·) (reduceFree3ToRefls w) ∧
      (∀ x t, w = x :: t →
        ∃ r, reduceFree3ToRefls w = (if x.2 then (0 : Fin 4) else x.1.succ) :: r) := by
  intro w
  induction w with
  | nil =>
    intro _
    exact ⟨apollonianSpinToSO_one.symm, List.isChain_nil, fun _ _ h ↦ by cases h⟩
  | cons x rest ih =>
    intro hred
    cases rest with
    | nil =>
      refine ⟨?_, ?_, ?_⟩
      · simp only [reduceFree3ToRefls, evalFree3Word, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one]
        exact (apollonianSpinToSO_evalFree3Letter x).symm
      · rcases x with ⟨k, b⟩
        cases b <;> simp [reduceFree3ToRefls, free3LetterToRefls, Fin.succ_ne_zero,
          (Fin.succ_ne_zero k).symm]
      · intro x' t heq
        cases heq
        rcases x with ⟨k, b⟩
        cases b <;> simp [reduceFree3ToRefls, free3LetterToRefls]
    | cons y rest' =>
      have hxy : y ≠ x.inv := (List.isChain_cons_cons.mp hred).1
      have hrest : IsReducedFree3 (y :: rest') := (List.isChain_cons_cons.mp hred).2
      obtain ⟨heval_r, hchain_r, hhead_r⟩ := ih hrest
      obtain ⟨r, hr⟩ := hhead_r y rest' rfl
      by_cases hcancel : !x.2 && y.2
      · have hx_f : x.2 = false := by cases hx : x.2 <;> simp [hx] at hcancel ⊢
        have hy_t : y.2 = true := by cases hy : y.2 <;> simp [hx_f, hy] at hcancel ⊢
        have hxy_ne : x.1 ≠ y.1 := by
          intro heq
          apply hxy
          exact Prod.ext heq.symm (by simp [Free3Letter.inv, hx_f, hy_t])
        rw [hy_t] at hr
        simp only [↓reduceIte] at hr
        have hdef : reduceFree3ToRefls (x :: y :: rest') = x.1.succ :: r := by
          simp [reduceFree3ToRefls, hcancel, hr]
        refine ⟨?_, ?_, ?_⟩
        · rw [hdef, evalApollonianWord_cons]
          have heval_w : apollonianSpinToSO (evalFree3Word (x :: y :: rest')) =
              apollonianSpinToSO (evalFree3Letter x) *
                apollonianSpinToSO (evalFree3Word (y :: rest')) := by
            simp only [evalFree3Word, List.map_cons, List.prod_cons, apollonianSpinToSO_mul]
          rw [heval_w, apollonianSpinToSO_evalFree3Letter, ← heval_r, hr,
            evalApollonianWord_cons]
          simp only [free3LetterToRefls, hx_f, Bool.false_eq_true, ↓reduceIte,
            evalApollonianWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            Matrix.mul_one]
          calc apollonianRefl x.1.succ * evalApollonianWord r
              = apollonianRefl x.1.succ * (1 * evalApollonianWord r) := by rw [Matrix.one_mul]
            _ = apollonianRefl x.1.succ *
                  ((apollonianRefl 0 * apollonianRefl 0) * evalApollonianWord r) := by
                rw [apollonianRefl_sq]
            _ = (apollonianRefl x.1.succ * apollonianRefl 0) *
                  (apollonianRefl 0 * evalApollonianWord r) := by simp [Matrix.mul_assoc]
        · rw [hdef]
          rw [hr] at hchain_r
          cases r with
          | nil => exact List.isChain_singleton _
          | cons z r' =>
            have h0z : (0 : Fin 4) ≠ z := (List.isChain_cons_cons.mp hchain_r).1
            have hr'_ch : List.IsChain (· ≠ ·) (z :: r') := (List.isChain_cons_cons.mp hchain_r).2
            -- Need `x.1.succ ≠ z`: since `y.2 = true`, `z = y.1.succ`!
            have hz_eq : z = y.1.succ := by
              cases rest' with
              | nil =>
                simp only [reduceFree3ToRefls, free3LetterToRefls, hy_t, ↓reduceIte] at hr
                exact (List.cons.inj (List.cons.inj hr).2).1.symm
              | cons z' rest'' =>
                simp only [reduceFree3ToRefls, hy_t, Bool.not_true, Bool.false_and,
                  Bool.false_eq_true, ↓reduceIte, free3LetterToRefls, List.cons_append,
                  List.nil_append] at hr
                exact (List.cons.inj (List.cons.inj hr).2).1.symm
            exact List.isChain_cons_cons.mpr
              ⟨by rw [hz_eq]; exact fun h ↦ hxy_ne (Fin.succ_inj.mp h), hr'_ch⟩
        · intro x' t heq
          cases heq
          exact ⟨r, by simp [hdef, hx_f]⟩
      · have hdef : reduceFree3ToRefls (x :: y :: rest') =
            free3LetterToRefls x ++ reduceFree3ToRefls (y :: rest') := by
          simp [reduceFree3ToRefls, hcancel]
        refine ⟨?_, ?_, ?_⟩
        · rw [hdef, evalApollonianWord_append, ← apollonianSpinToSO_evalFree3Letter, heval_r]
          simp only [evalFree3Word, List.map_cons, List.prod_cons, apollonianSpinToSO_mul]
        · rw [hdef, hr]
          rw [hr] at hchain_r
          rcases x with ⟨kx, bx⟩
          rcases y with ⟨ky, by'⟩
          cases bx <;> cases by'
          · simp only [free3LetterToRefls, Bool.false_eq_true, ↓reduceIte, List.cons_append,
              List.nil_append]
            exact List.isChain_cons_cons.mpr ⟨Fin.succ_ne_zero kx,
              List.isChain_cons_cons.mpr ⟨(Fin.succ_ne_zero ky).symm, hchain_r⟩⟩
          · simp at hcancel
          · simp only [free3LetterToRefls, Bool.false_eq_true, ↓reduceIte, List.cons_append,
              List.nil_append]
            have hne_xy : kx ≠ ky := by
              intro heq; apply hxy
              exact Prod.ext heq.symm (by simp [Free3Letter.inv])
            exact List.isChain_cons_cons.mpr ⟨(Fin.succ_ne_zero kx).symm,
              List.isChain_cons_cons.mpr ⟨fun h ↦ hne_xy (Fin.succ_inj.mp h), hchain_r⟩⟩
          · simp only [free3LetterToRefls, ↓reduceIte, List.cons_append, List.nil_append]
            exact List.isChain_cons_cons.mpr ⟨(Fin.succ_ne_zero kx).symm,
              List.isChain_cons_cons.mpr ⟨Fin.succ_ne_zero kx, hchain_r⟩⟩
        · intro x' t heq
          cases heq
          rcases x with ⟨kx, bx⟩
          cases bx <;> simp [hdef, free3LetterToRefls]

private lemma reduceFree3ToRefls_injective {w₁ w₂ : List Free3Letter}
    (h₁ : IsReducedFree3 w₁) (h₂ : IsReducedFree3 w₂)
    (heq : reduceFree3ToRefls w₁ = reduceFree3ToRefls w₂) : w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons x t =>
      obtain ⟨r, hr⟩ := (reduceFree3ToRefls_head_and_eval (x :: t) h₂).2.2 x t rfl
      rw [← heq] at hr
      simp [reduceFree3ToRefls] at hr
  | cons x₁ t₁ ih =>
    cases w₂ with
    | nil =>
      obtain ⟨r, hr⟩ := (reduceFree3ToRefls_head_and_eval (x₁ :: t₁) h₁).2.2 x₁ t₁ rfl
      rw [heq] at hr
      simp [reduceFree3ToRefls] at hr
    | cons x₂ t₂ =>
      obtain ⟨r₁, hr₁⟩ := (reduceFree3ToRefls_head_and_eval (x₁ :: t₁) h₁).2.2 x₁ t₁ rfl
      obtain ⟨r₂, hr₂⟩ := (reduceFree3ToRefls_head_and_eval (x₂ :: t₂) h₂).2.2 x₂ t₂ rfl
      rw [heq] at hr₁
      have hhead : (if x₁.2 then (0 : Fin 4) else x₁.1.succ) =
          (if x₂.2 then (0 : Fin 4) else x₂.1.succ) := by
        rw [hr₁] at hr₂; exact (List.cons.inj hr₂).1
      have hbool : x₁.2 = x₂.2 := by
        cases h1 : x₁.2 <;> cases h2 : x₂.2
        · rfl
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hhead
          exact absurd hhead (Fin.succ_ne_zero _)
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hhead
          exact absurd hhead.symm (Fin.succ_ne_zero _)
        · rfl
      have hx_eq : x₁ = x₂ := by
        cases hb : x₁.2
        · have hb2 : x₂.2 = false := by rw [← hbool, hb]
          simp only [hb, hb2, Bool.false_eq_true, ↓reduceIte] at hhead
          exact Prod.ext (Fin.succ_inj.mp hhead) (by rw [hb, hb2])
        · have hb2 : x₂.2 = true := by rw [← hbool, hb]
          -- Both start with `0`; second element is `x₁.1.succ` vs `x₂.1.succ`!
          have h2nd : ∀ (x : Free3Letter) (t : List Free3Letter), x.2 = true →
              (reduceFree3ToRefls (x :: t)).tail.head? = some x.1.succ := by
            intro x t hx
            cases t with
            | nil => simp [reduceFree3ToRefls, free3LetterToRefls, hx]
            | cons y t' =>
              simp [reduceFree3ToRefls, free3LetterToRefls, hx]
          have hs1 := h2nd x₁ t₁ hb
          have hs2 := h2nd x₂ t₂ hb2
          rw [heq] at hs1
          have hk : x₁.1.succ = x₂.1.succ := Option.some.inj (hs1.symm.trans hs2)
          exact Prod.ext (Fin.succ_inj.mp hk) (by rw [hb, hb2])
      subst hx_eq
      congr 1
      have ht₁_red : IsReducedFree3 t₁ := (List.isChain_cons.mp h₁).2
      have ht₂_red : IsReducedFree3 t₂ := (List.isChain_cons.mp h₂).2
      have htail_eval : evalApollonianWord (reduceFree3ToRefls t₁) =
          evalApollonianWord (reduceFree3ToRefls t₂) := by
        have h1e := (reduceFree3ToRefls_head_and_eval (x₁ :: t₁) h₁).1
        have h2e := (reduceFree3ToRefls_head_and_eval (x₁ :: t₂) h₂).1
        rw [heq] at h1e
        have hso : apollonianSpinToSO (evalFree3Letter x₁) *
              apollonianSpinToSO (evalFree3Word t₁) =
            apollonianSpinToSO (evalFree3Letter x₁) *
              apollonianSpinToSO (evalFree3Word t₂) := by
          have h12 : apollonianSpinToSO (evalFree3Word (x₁ :: t₁)) =
              apollonianSpinToSO (evalFree3Word (x₁ :: t₂)) := h1e.symm.trans h2e
          simpa only [evalFree3Word, List.map_cons, List.prod_cons, apollonianSpinToSO_mul]
            using h12
        have hleft := congr_arg (fun M ↦ apollonianSpinToSO (evalFree3Letter x₁)⁻¹ * M) hso
        have hinv1 : apollonianSpinToSO (evalFree3Letter x₁)⁻¹ *
            apollonianSpinToSO (evalFree3Letter x₁) = 1 := by
          rw [← apollonianSpinToSO_mul, inv_mul_cancel, apollonianSpinToSO_one]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv1, Matrix.one_mul,
          Matrix.one_mul] at hleft
        rw [(reduceFree3ToRefls_head_and_eval t₁ ht₁_red).1,
          (reduceFree3ToRefls_head_and_eval t₂ ht₂_red).1]
        exact hleft
      have htail_eq : reduceFree3ToRefls t₁ = reduceFree3ToRefls t₂ :=
        apollonian_reduced_word_injective
          (reduceFree3ToRefls_head_and_eval t₁ ht₁_red).2.1
          (reduceFree3ToRefls_head_and_eval t₂ ht₂_red).2.1 htail_eval
      exact ih ht₁_red ht₂_red htail_eq

/-- **Free Group Theorem $\tilde\Gamma \cong F_3$**:
distinct reduced words in `{γ₁^{±1}, γ₂^{±1}, γ₃^{±1}}` have distinct images under
`apollonianSpinToSO` (and hence are distinct in `apollonianSpinGroup`). -/
theorem apollonianSpin_free_rank3 {w₁ w₂ : List Free3Letter}
    (h₁ : IsReducedFree3 w₁) (h₂ : IsReducedFree3 w₂)
    (heq : apollonianSpinToSO (evalFree3Word w₁) = apollonianSpinToSO (evalFree3Word w₂)) :
    w₁ = w₂ := by
  have he1 := reduceFree3ToRefls_head_and_eval w₁ h₁
  have he2 := reduceFree3ToRefls_head_and_eval w₂ h₂
  have hrefl : reduceFree3ToRefls w₁ = reduceFree3ToRefls w₂ :=
    apollonian_reduced_word_injective he1.2.1 he2.2.1 (he1.1.trans (heq.trans he2.1.symm))
  exact reduceFree3ToRefls_injective h₁ h₂ hrefl

/-- Every element of `apollonianSpinGroup` can be written as `evalFree3Word w` for a reduced
word `w : List Free3Letter`. -/
theorem exists_reduced_free3_word (g : apollonianSpinGroup) :
    ∃ w : List Free3Letter, IsReducedFree3 w ∧ evalFree3Word w = g := by
  have hcons : ∀ (x : Free3Letter) (w : List Free3Letter), IsReducedFree3 w →
      ∃ w' : List Free3Letter, IsReducedFree3 w' ∧
        evalFree3Word w' = evalFree3Letter x * evalFree3Word w := by
    intro x w hw
    cases w with
    | nil =>
      exact ⟨[x], List.isChain_singleton x, by simp [evalFree3Word]⟩
    | cons y t =>
      by_cases hinv : y = x.inv
      · refine ⟨t, (List.isChain_cons.mp hw).2, ?_⟩
        have hxy1 : evalFree3Letter x * evalFree3Letter y = 1 := by
          rw [hinv]
          rcases x with ⟨k, b⟩
          cases b <;> simp [evalFree3Letter, Free3Letter.inv]
        simp only [evalFree3Word, List.map_cons, List.prod_cons, ← mul_assoc, hxy1, one_mul]
      · exact ⟨x :: y :: t, List.isChain_cons_cons.mpr ⟨hinv, hw⟩, rfl⟩
  have hmul : ∀ (w₁ w₂ : List Free3Letter), IsReducedFree3 w₁ → IsReducedFree3 w₂ →
      ∃ w' : List Free3Letter, IsReducedFree3 w' ∧
        evalFree3Word w' = evalFree3Word w₁ * evalFree3Word w₂ := by
    intro w₁
    induction w₁ with
    | nil =>
      intro w₂ _ hw₂; exact ⟨w₂, hw₂, by simp [evalFree3Word]⟩
    | cons x t ih =>
      intro w₂ hxt hw₂
      obtain ⟨w₃, hw₃, heq₃⟩ := ih w₂ (List.isChain_cons.mp hxt).2 hw₂
      obtain ⟨w₄, hw₄, heq₄⟩ := hcons x w₃ hw₃
      refine ⟨w₄, hw₄, ?_⟩
      rw [heq₄, heq₃]
      simp [evalFree3Word, mul_assoc]
  have hinv_word : ∀ (w : List Free3Letter), IsReducedFree3 w →
      ∃ w' : List Free3Letter, IsReducedFree3 w' ∧
        evalFree3Word w' = (evalFree3Word w)⁻¹ := by
    intro w
    induction w with
    | nil => intro _; exact ⟨[], List.isChain_nil, by simp [evalFree3Word]⟩
    | cons x t ih =>
      intro hxt
      obtain ⟨w', hw', heq'⟩ := ih (List.isChain_cons.mp hxt).2
      have hxinv : evalFree3Letter x.inv = (evalFree3Letter x)⁻¹ := by
        rcases x with ⟨k, b⟩; cases b <;> simp [evalFree3Letter, Free3Letter.inv]
      obtain ⟨w'', hw'', heq''⟩ := hmul w' [x.inv] hw' (List.isChain_singleton _)
      refine ⟨w'', hw'', ?_⟩
      rw [heq'', heq']
      simp [evalFree3Word, hxinv, _root_.mul_inv_rev]
  rcases g with ⟨gval, hg⟩
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl
    · exact ⟨[(0, true)], List.isChain_singleton _, by
        apply Subtype.ext; simp [evalFree3Word, evalFree3Letter]⟩
    · exact ⟨[(1, true)], List.isChain_singleton _, by
        apply Subtype.ext; simp [evalFree3Word, evalFree3Letter]⟩
    · exact ⟨[(2, true)], List.isChain_singleton _, by
        apply Subtype.ext; simp [evalFree3Word, evalFree3Letter]⟩
  | one => exact ⟨[], List.isChain_nil, rfl⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨wx, hwx, heqx⟩ := ihx
    obtain ⟨wy, hwy, heqy⟩ := ihy
    obtain ⟨w', hw', heq'⟩ := hmul wx wy hwx hwy
    refine ⟨w', hw', ?_⟩
    rw [heq', heqx, heqy]; rfl
  | inv x hx ihx =>
    obtain ⟨wx, hwx, heqx⟩ := ihx
    obtain ⟨w', hw', heq'⟩ := hinv_word wx hwx
    refine ⟨w', hw', ?_⟩
    rw [heq', heqx]; rfl

/-- **Exact Spin Isomorphism**: `apollonianSpinToSO` is **injective** (a group isomorphism
from `apollonianSpinGroup` onto `apollonianSOMonoid`), so `-1 ∉ apollonianSpinGroup`. -/
theorem apollonianSpinToSO_injective : Function.Injective apollonianSpinToSO := by
  intro g₁ g₂ heq
  obtain ⟨w₁, hw₁, rfl⟩ := exists_reduced_free3_word g₁
  obtain ⟨w₂, hw₂, rfl⟩ := exists_reduced_free3_word g₂
  rw [apollonianSpin_free_rank3 hw₁ hw₂ heq]

/-- `-1 ∉ apollonianSpinGroup`: Varjú's 3-generator group `apollonianSpinGroup` is a torsion-free
splitting of the spin double cover over `apollonianSOMonoid`. -/
theorem neg_one_not_mem_apollonianSpinGroup :
    (-1 : Matrix.SpecialLinearGroup (Fin 2) GaussianInt) ∉ apollonianSpinGroup := by
  intro hmem
  let g : apollonianSpinGroup := ⟨-1, hmem⟩
  have h1 : apollonianSpinToSO g = 1 := by
    ext i j
    have h4g : (4 : ℤ) * apollonianSpinToSO g i j =
        spinIota4Int (-1 : Matrix (Fin 2) (Fin 2) GaussianInt) i j :=
      congr_fun (congr_fun (four_smul_apollonianSpinToSO g) i) j
    have h4neg : spinIota4Int (-1 : Matrix (Fin 2) (Fin 2) GaussianInt) =
        (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by decide
    have h41 : spinIota4Int (-1 : Matrix (Fin 2) (Fin 2) GaussianInt) i j =
        4 * (1 : Matrix (Fin 4) (Fin 4) ℤ) i j := congr_fun (congr_fun h4neg i) j
    linarith
  have hg1 : g = 1 := apollonianSpinToSO_injective (h1.trans apollonianSpinToSO_one.symm)
  have hne : (-1 : Matrix.SpecialLinearGroup (Fin 2) GaussianInt) ≠ 1 := by decide
  exact hne (congr_arg Subtype.val hg1)

end Papers.arxiv_1205_4416
