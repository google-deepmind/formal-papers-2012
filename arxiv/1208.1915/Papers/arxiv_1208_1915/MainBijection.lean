module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherry H. F. Yan, "Ascent sequences and
   3-nonnesting set partitions", arXiv:1208.1915, https://arxiv.org/abs/1208.1915. Original
   paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1208_1915.BackwardSequence

/-!
# Main Bijection Between `210`-Avoiding Ascent Sequences and `3`-Nonnesting Partitions

This module completes Section 3.2 and the main theorem (Conjecture 1.1) of Sherry H. F. Yan,
*"Ascent sequences and 3-nonnesting set partitions"* (`arXiv:1208.1915`, lines 673–783):

1. **Mutual inverses (`Theorem 3.6`)**: `psiPrime_psi`, `psi_psiPrime`, and the
   bundled equivalence `psiEquiv : {x : AscentSequence (n + 1) // x.Avoids210} ≃
   VacillatingTwoColSeq n` for all `n ≥ 0`.
2. **Main set-partition bijection (`Theorem 3.7` and `Conjecture 1.1`)**:
   `avoids210EquivThreeNonnestingIcc`, `threeNoncrossingIccEquivThreeNonnestingIcc`,
   `avoids210EquivThreeNoncrossingIcc`, `card_avoids210_eq_card_threeNonnesting`, and
   `card_avoids210_eq_card_threeNoncrossing` for every `n : ℕ`.
3. **Worked example & joint non-vacuity (`Figure \ref{growth}`, lines 694–776)**:
   `workedExample_section3_nonvacuous` checking `x = [0, 0, 1, 2, 3, 0, 3, 2, 2, 2, 3, 5, 3]`,
   its primitive core `[0, 1, 2, 3, 0, 3, 2, 3, 5, 3]`, its coordinate image
   `![1, 2, 3, 1, 4, 4, 5, 7, 6]`, non-triviality in `\mathcal{V}_{12}`, and round-trip under
   `avoids210EquivThreeNonnestingIcc 13`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1208_1915.psiPrime_psi`, `Papers.arxiv_1208_1915.psi_psiPrime`,
  `Papers.arxiv_1208_1915.psiEquiv`: Theorem 3.6.
* `Papers.arxiv_1208_1915.avoids210EquivThreeNonnestingIcc`: Theorem 3.7.
* `Papers.arxiv_1208_1915.threeNoncrossingIccEquivThreeNonnestingIcc`,
  `Papers.arxiv_1208_1915.avoids210EquivThreeNoncrossingIcc`,
  `Papers.arxiv_1208_1915.card_avoids210_eq_card_threeNonnesting`,
  `Papers.arxiv_1208_1915.card_avoids210_eq_card_threeNoncrossing`:
  Conjecture 1.1.
* `Papers.arxiv_1208_1915.workedExample_section3_nonvacuous`: concrete Section 3.2 witness.

## Source correspondence

Source file: `main.tex` (`arXiv:1208.1915`):

* Theorem 3.6 (`\label{mainth}`, lines 673–691): `psiPrime_psi`, `psi_psiPrime`, `psiEquiv`.
* Section 3.2 worked example (lines 694–776, Figure `\ref{growth}`):
  `workedExample_section3_nonvacuous`.
* Theorem 3.7 (lines 779–782) and Conjecture 1.1 (`\label{con}`, lines 117–120):
  `avoids210EquivThreeNonnestingIcc`, `threeNoncrossingIccEquivThreeNonnestingIcc`,
  `avoids210EquivThreeNoncrossingIcc`, `card_avoids210_eq_card_threeNonnesting`,
  `card_avoids210_eq_card_threeNoncrossing`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1208_1915

section BijectionAndConjecture

private lemma eq_of_pairwise_lt_of_mem_iff :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hmem => absurd ((hmem y).mpr List.mem_cons_self) List.not_mem_nil
  | x :: _, [], _, _, hmem => absurd ((hmem x).mp List.mem_cons_self) List.not_mem_nil
  | x :: xs, y :: ys, h₁, h₂, hmem => by
    have hx_lt : ∀ z ∈ xs, x < z := (List.pairwise_cons.mp h₁).1
    have hy_lt : ∀ z ∈ ys, y < z := (List.pairwise_cons.mp h₂).1
    have hx_mem : x ∈ y :: ys := (hmem x).mp List.mem_cons_self
    have hy_mem : y ∈ x :: xs := (hmem y).mpr List.mem_cons_self
    have hxy : x = y := by
      rcases List.mem_cons.mp hx_mem with rfl | hxs
      · rfl
      · rcases List.mem_cons.mp hy_mem with hxy | hys
        · exact hxy.symm
        · exact absurd (Nat.lt_trans (hy_lt x hxs) (hx_lt y hys)) (Nat.lt_irrefl y)
    subst hxy
    congr 1
    refine eq_of_pairwise_lt_of_mem_iff (List.pairwise_cons.mp h₁).2
      (List.pairwise_cons.mp h₂).2 fun a ↦ ?_
    constructor
    · intro ha
      have hne : a ≠ x := Nat.ne_of_gt (hx_lt a ha)
      exact (List.mem_cons.mp ((hmem a).mp (List.mem_cons_of_mem x ha))).resolve_left hne
    · intro ha
      have hne : a ≠ x := Nat.ne_of_gt (hy_lt a ha)
      exact (List.mem_cons.mp ((hmem a).mpr (List.mem_cons_of_mem x ha))).resolve_left hne

private lemma runPack_subtype_ext {n : ℕ}
    {p q : {p : Σ k : ℕ, Combinatorics.PrimitiveAscentSequence (k + 1) × (Fin (k + 1) → ℕ) //
      (∀ i, 1 ≤ p.2.2 i) ∧ ∑ i, p.2.2 i = n + 1}}
    (hk : p.1.1 = q.1.1)
    (hprim : ∀ i : Fin (p.1.1 + 1), p.1.2.1 i = q.1.2.1 (i.cast (by rw [hk])))
    (hc : ∀ i : Fin (p.1.1 + 1), p.1.2.2 i = q.1.2.2 (i.cast (by rw [hk]))) : p = q := by
  rcases p with ⟨⟨k₁, pr₁, c₁⟩, hp1, hp2⟩
  rcases q with ⟨⟨k₂, pr₂, c₂⟩, hq1, hq2⟩
  dsimp only at hk
  subst hk
  have hpr : pr₁ = pr₂ := Combinatorics.PrimitiveAscentSequence.ext hprim
  have hc' : c₁ = c₂ := funext hc
  subst hpr hc'
  rfl

/-- **Theorem 3.6 (`\label{mainth}`, left inverse)**: `ψ'(ψ(x)) = x` for all `x ∈ A_{n+1}(210)`. -/
@[simp]
theorem psiPrime_psi (n : ℕ)
    (x : {x : Combinatorics.AscentSequence (n + 1) // x.Avoids210}) :
    psiPrime n (psi n x) = x := by
  apply Subtype.ext
  let p := Combinatorics.ascentSequenceRunEquiv n x.1
  let k := p.1.1
  let c := p.1.2.2
  let prim : {u : Combinatorics.PrimitiveAscentSequence (k + 1) // u.Avoids210} :=
    ⟨p.1.2.1, (Combinatorics.avoids210_ascentSequenceRunEquiv_iff n x.1).mpr x.2⟩
  let lam := nSetEquivRowAddTwoColSeq k (phi k prim)
  let μ := collapseTwoColSeq k lam
  let V := psi n x
  have hc_pos : ∀ i, 1 ≤ c i := p.2.1
  have hc_sum : ∑ i, c i = n + 1 := p.2.2
  have hV_eq : V.1.1 = expandByRuns c hc_sum μ := by
    change (psi n x).1.1 = _
    rw [psi_apply_coe n x]
  have hact_eq : activeSteps n V = List.ofFn fun i : Fin k ↦ runPrefixSum c (i.1 + 1) - 1 := by
    refine eq_of_pairwise_lt_of_mem_iff (activeSteps_pairwise_lt n V) ?_ fun a ↦ ?_
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_ofFn] at hi hj
      simp only [List.getElem_ofFn]
      have h1 := runPrefixSum_lt_succ c hc_pos (Nat.lt_succ_of_lt hi)
      have hmono := runPrefixSum_strictMono c hc_pos (a := i + 1) (b := j + 1)
        (Nat.add_lt_add_right hij 1) (by omega)
      omega
    · rw [mem_activeSteps_iff, List.mem_ofFn]
      constructor
      · rintro ⟨ha, hne⟩
        rcases (psi_active_iff n x ⟨a, ha⟩).mp hne with ⟨i, hi⟩
        exact ⟨i, hi.symm⟩
      · rintro ⟨i, rfl⟩
        have hlt := runPrefixSum_strictMono c hc_pos (a := i.1 + 1) (b := k + 1) (by omega) le_rfl
        rw [runPrefixSum_ge c le_rfl, hc_sum] at hlt
        have hpos := runPrefixSum_lt_succ c hc_pos (Nat.lt_succ_of_lt i.isLt)
        have ha : runPrefixSum c (i.1 + 1) - 1 < n := by omega
        exact ⟨ha, (psi_active_iff n x ⟨_, ha⟩).mpr ⟨i, rfl⟩⟩
  have hm_eq : (activeSteps n V).length = k := by rw [hact_eq, List.length_ofFn]
  have hj_eq : ∀ i : Fin ((activeSteps n V).length + 1),
      activeEndpoint n V i = runPrefixSum c (i.1 + 1) - 1 := by
    intro i
    by_cases hi : i.1 < (activeSteps n V).length
    · rw [activeEndpoint_of_lt V hi]
      simp_rw [hact_eq]
      rw [List.getElem_ofFn]
    · have hi_val : i.1 = k := by have := i.isLt; omega
      have hi_last : i = Fin.last (activeSteps n V).length :=
        Fin.ext (by simp only [Fin.val_last]; omega)
      have hlast_val : (Fin.last (activeSteps n V).length).1 + 1 = k + 1 := by
        simp only [Fin.val_last]; omega
      rw [hi_last, activeEndpoint_last, hlast_val, runPrefixSum_ge c le_rfl, hc_sum]
      omega
  have hc'_eq : ∀ i : Fin ((activeSteps n V).length + 1),
      psiPrimeRuns n V i = c (i.cast (by rw [hm_eq])) := by
    intro i
    by_cases h0 : i.1 = 0
    · have hi0 : i = 0 := Fin.ext h0
      have hS1 : runPrefixSum c 1 = c 0 := by
        rw [runPrefixSum_succ c (Nat.succ_pos _), runPrefixSum_zero, Nat.zero_add]; rfl
      have hS1_0 : (0 : Fin ((activeSteps n V).length + 1)).1 + 1 = 1 := rfl
      have hcast0 : (0 : Fin ((activeSteps n V).length + 1)).cast (by rw [hm_eq]) =
          (0 : Fin (k + 1)) := Fin.ext rfl
      have hpos := hc_pos (0 : Fin (k + 1))
      rw [hi0, psiPrimeRuns_zero, hj_eq 0, hS1_0, hS1, hcast0]
      omega
    · have hsub_lt : i.1 - 1 < (activeSteps n V).length + 1 := by omega
      have hsub_val : (⟨i.1 - 1, hsub_lt⟩ : Fin ((activeSteps n V).length + 1)).1 + 1 = i.1 := by
        dsimp only; omega
      have hj_prev : activeEndpoint n V ⟨i.1 - 1, hsub_lt⟩ = runPrefixSum c i.1 - 1 := by
        rw [hj_eq ⟨i.1 - 1, hsub_lt⟩, hsub_val]
      have hS_prev := runPrefixSum_lt_succ c hc_pos (i := i.1 - 1) (by omega)
      have hsucc : i.1 - 1 + 1 = i.1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
      rw [hsucc] at hS_prev
      have hS_curr := runPrefixSum_succ c (i := i.1) (by have := i.isLt; omega)
      have hcast : (⟨i.1, by have := i.isLt; omega⟩ : Fin (k + 1)) =
          i.cast (by rw [hm_eq]) := Fin.ext rfl
      have hci_pos := hc_pos (i.cast (by rw [hm_eq]))
      rw [psiPrimeRuns_of_ne_zero n V h0, hj_eq i, hj_prev, hS_curr, hcast]
      omega
  have hrow_eq : ∀ (t : Fin (2 * (activeSteps n V).length + 1)),
      (psiPrimeRowAddSeq n V).1.1 t = lam.1.1 (t.cast (by rw [hm_eq])) := by
    intro t
    rw [psiPrimeRowAddSeq_apply_coe]
    rcases Nat.even_or_odd' t.1 with ⟨r, hr | hr⟩
    · have hr_lt : r < (activeSteps n V).length + 1 := by have := t.isLt; omega
      have hrk : r < k + 1 := by omega
      have ht_fin : t = ⟨2 * (⟨r, hr_lt⟩ : Fin ((activeSteps n V).length + 1)).1,
          by omega⟩ := Fin.ext hr
      have hcast : (⟨2 * (⟨r, hr_lt⟩ : Fin ((activeSteps n V).length + 1)).1,
          by omega⟩ : Fin (2 * (activeSteps n V).length + 1)).cast (by rw [hm_eq]) =
          ⟨2 * r, by omega⟩ := Fin.ext rfl
      rw [ht_fin, hcast, psiPrimeRowAddSeqFun_even]
      have hjr := hj_eq ⟨r, hr_lt⟩
      dsimp only at hjr
      have hS_lt := runPrefixSum_lt_succ c hc_pos hrk
      have hS_le : runPrefixSum c (r + 1) ≤ n + 1 := by
        calc
          runPrefixSum c (r + 1) ≤ runPrefixSum c (k + 1) :=
            runPrefixSum_mono c (a := r + 1) (b := k + 1) (by omega)
          _ = n + 1 := by rw [runPrefixSum_ge c le_rfl, hc_sum]
      have hfin_V : (⟨2 * activeEndpoint n V ⟨r, hr_lt⟩,
          by have := activeEndpoint_le_n V ⟨r, hr_lt⟩; omega⟩ : Fin (2 * n + 1)) =
          ⟨2 * (runPrefixSum c (r + 1) - 1), by omega⟩ := Fin.ext (by simp [hjr])
      rw [hfin_V, hV_eq]
      have hev := expandByRuns_eq_even_of_mem hc_pos hc_sum μ
        (l := ⟨2 * (runPrefixSum c (r + 1) - 1), by omega⟩) (i := ⟨r, hrk⟩)
        (by dsimp only; omega) (by dsimp only; omega)
      rw [hev]
      exact collapseTwoColSeq_even k lam ⟨r, hrk⟩
    · have hr_lt : r < (activeSteps n V).length := by have := t.isLt; omega
      have hrk : r < k := by omega
      let idx : Fin (activeSteps n V).length := ⟨r, hr_lt⟩
      have ht_fin : t = ⟨2 * idx.1 + 1, by omega⟩ := Fin.ext hr
      have hcast : (⟨2 * idx.1 + 1, by omega⟩ :
          Fin (2 * (activeSteps n V).length + 1)).cast (by rw [hm_eq]) =
          ⟨2 * r + 1, by omega⟩ := Fin.ext rfl
      rw [ht_fin, hcast]
      have hj0 : activeEndpoint n V idx.castSucc = runPrefixSum c (r + 1) - 1 := by
        have h := hj_eq idx.castSucc; exact h
      have hj1 : activeEndpoint n V idx.succ = runPrefixSum c (r + 2) - 1 := by
        have h := hj_eq idx.succ; exact h
      have hS_r := runPrefixSum_lt_succ c hc_pos (Nat.lt_succ_of_lt hrk)
      have hS_r1 : runPrefixSum c (r + 1) < runPrefixSum c (r + 2) :=
        runPrefixSum_lt_succ c hc_pos (i := r + 1) (by omega)
      have hS_le : runPrefixSum c (r + 2) ≤ n + 1 := by
        calc
          runPrefixSum c (r + 2) ≤ runPrefixSum c (k + 1) :=
            runPrefixSum_mono c (a := r + 2) (b := k + 1) (by omega)
          _ = n + 1 := by rw [runPrefixSum_ge c le_rfl, hc_sum]
      have hj0_ev : V.1.1 ⟨2 * activeEndpoint n V idx.castSucc,
          by have := activeEndpoint_le_n V idx.castSucc; omega⟩ =
          lam.1.1 ⟨2 * r, by omega⟩ := by
        rw [hV_eq]
        have hev := expandByRuns_eq_even_of_mem hc_pos hc_sum μ
          (l := ⟨2 * activeEndpoint n V idx.castSucc,
            by have := activeEndpoint_le_n V idx.castSucc; omega⟩)
          (i := ⟨r, Nat.lt_succ_of_lt hrk⟩)
          (by dsimp only; rw [hj0]; omega) (by dsimp only; rw [hj0]; omega)
        rw [hev]
        exact collapseTwoColSeq_even k lam ⟨r, Nat.lt_succ_of_lt hrk⟩
      have hj0_odd : V.1.1 ⟨2 * activeEndpoint n V idx.castSucc + 1,
          by have := activeEndpoint_lt_n V (i := idx.castSucc) idx.isLt; omega⟩ =
          μ ⟨2 * r + 1, by omega⟩ := by
        rw [hV_eq]
        exact expandByRuns_eq_odd_of_mem hc_pos hc_sum μ
          (l := ⟨2 * activeEndpoint n V idx.castSucc + 1,
            by have := activeEndpoint_lt_n V (i := idx.castSucc) idx.isLt; omega⟩)
          (i := ⟨r, hrk⟩) (by dsimp only; rw [hj0]; omega)
      have hj1_ev : V.1.1 ⟨2 * activeEndpoint n V idx.succ,
          by have := activeEndpoint_le_n V idx.succ; omega⟩ =
          lam.1.1 ⟨2 * r + 2, by omega⟩ := by
        rw [hV_eq]
        have hev := expandByRuns_eq_even_of_mem hc_pos hc_sum μ
          (l := ⟨2 * activeEndpoint n V idx.succ,
            by have := activeEndpoint_le_n V idx.succ; omega⟩)
          (i := ⟨r + 1, by omega⟩)
          (by dsimp only; rw [hj1]; omega)
          (by dsimp only; rw [Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl, hj1]; omega)
        rw [hev]
        have hev2 := collapseTwoColSeq_even k lam ⟨r + 1, by omega⟩
        convert hev2 using 2
      by_cases hcard : (lam.1.1 ⟨2 * r + 1, by omega⟩).card =
          (lam.1.1 ⟨2 * r, by omega⟩).card + 2
      · have hμ_odd : μ ⟨2 * r + 1, by omega⟩ = lam.1.1 ⟨2 * r + 2, by omega⟩ := by
          dsimp only [μ]
          rw [collapseTwoColSeq_odd k lam ⟨r, hrk⟩]
          exact ite_eq_left_iff.mpr fun h ↦ (h hcard).elim
        have heq_V : V.1.1 ⟨2 * activeEndpoint n V idx.castSucc + 1,
            by have := activeEndpoint_lt_n V (i := idx.castSucc) idx.isLt; omega⟩ =
            V.1.1 ⟨2 * activeEndpoint n V idx.succ,
              by have := activeEndpoint_le_n V idx.succ; omega⟩ := by
          rw [hj0_odd, hμ_odd, hj1_ev]
        rw [psiPrimeRowAddSeqFun_odd_of_eq n V idx heq_V, hj0_ev]
        exact (eq_addTwoColHorizStrip_of_card_eq_add_two (lam.2 _)
          (lam.1.2.even_interlacedBy ⟨r, hrk⟩) hcard).symm
      · have hμ_odd : μ ⟨2 * r + 1, by omega⟩ = lam.1.1 ⟨2 * r + 1, by omega⟩ := by
          dsimp only [μ]
          rw [collapseTwoColSeq_odd k lam ⟨r, hrk⟩]
          exact ite_eq_right_iff.mpr fun h ↦ (hcard h).elim
        have hs := lam.1.2.odd_isSingleSquareAdd ⟨r, hrk⟩
        have hne_lam : lam.1.1 ⟨2 * r + 1, by omega⟩ ≠ lam.1.1 ⟨2 * r + 2, by omega⟩ := by
          intro hbad
          have hc := hs.card_eq
          dsimp only at hc
          rw [hbad] at hc
          omega
        have hne_V : V.1.1 ⟨2 * activeEndpoint n V idx.castSucc + 1,
            by have := activeEndpoint_lt_n V (i := idx.castSucc) idx.isLt; omega⟩ ≠
            V.1.1 ⟨2 * activeEndpoint n V idx.succ,
              by have := activeEndpoint_le_n V idx.succ; omega⟩ := by
          rw [hj0_odd, hμ_odd, hj1_ev]
          exact hne_lam
        rw [psiPrimeRowAddSeqFun_odd_of_ne n V idx hne_V, hj0_odd, hμ_odd]
  have hlam_eq : ∀ {m k : ℕ} (hm : m = k) (L₁ : RowAddBoundedSeq m 2)
      (L₂ : RowAddBoundedSeq k 2)
      (hL : ∀ t : Fin (2 * m + 1), L₁.1.1 t = L₂.1.1 (t.cast (by rw [hm])))
      (i : Fin (m + 1)),
      (phiPrime m ((nSetEquivRowAddTwoColSeq m).symm L₁)).1 i =
        (phiPrime k ((nSetEquivRowAddTwoColSeq k).symm L₂)).1 (i.cast (by rw [hm])) := by
    intro m k hm L₁ L₂ hL i
    subst hm
    have hL_eq : L₁ = L₂ := by
      apply Subtype.ext; apply Subtype.ext; funext t; exact hL t
    simp [hL_eq]
  have hprim_eq : ∀ i : Fin ((activeSteps n V).length + 1),
      (phiPrime _ ((nSetEquivRowAddTwoColSeq _).symm (psiPrimeRowAddSeq n V))).1 i =
        p.1.2.1 (i.cast (by rw [hm_eq])) := by
    intro i
    rw [hlam_eq hm_eq (psiPrimeRowAddSeq n V) lam hrow_eq i]
    dsimp only [lam]
    rw [Equiv.symm_apply_apply]
    exact congrArg (fun u : {u : Combinatorics.PrimitiveAscentSequence (k + 1) //
        u.Avoids210} ↦ u.1 (i.cast (by rw [hm_eq]))) (phiPrime_phi k prim)
  rw [psiPrime_apply_coe n V, (Combinatorics.ascentSequenceRunEquiv n).symm_apply_eq]
  exact runPack_subtype_ext hm_eq hprim_eq hc'_eq

/-- **Theorem 3.6 (`\label{mainth}`, right inverse)**: `ψ(ψ'(V)) = V` for all
`V ∈ \mathcal{V}_n`. -/
@[simp]
theorem psi_psiPrime (n : ℕ) (V : VacillatingTwoColSeq n) : psi n (psiPrime n V) = V := by
  apply Subtype.ext
  apply Subtype.ext
  funext l
  let m := (activeSteps n V).length
  let c' := psiPrimeRuns n V
  let υ := psiPrimeRowAddSeq n V
  let prim := phiPrime m ((nSetEquivRowAddTwoColSeq m).symm υ)
  have hrun := ascentSequenceRunEquiv_psiPrime n V
  have hcollapse : ∀ (t : Fin (2 * m + 1)),
      collapseTwoColSeq m υ t =
        if h : Even t.1 then
          V.1.1 ⟨2 * activeEndpoint n V ⟨t.1 / 2, by have := t.isLt; omega⟩,
            by have := activeEndpoint_le_n V ⟨t.1 / 2, by have := t.isLt; omega⟩; omega⟩
        else
          have hne : t.1 ≠ 2 * m := fun he ↦ h ⟨m, by omega⟩
          V.1.1 ⟨2 * activeEndpoint n V ⟨t.1 / 2, by have := t.isLt; omega⟩ + 1,
            by have := activeEndpoint_lt_n V (i := ⟨t.1 / 2, by have := t.isLt; omega⟩)
                (by dsimp only; omega); omega⟩ := by
    intro t
    rcases Nat.even_or_odd' t.1 with ⟨r, hr | hr⟩
    · have hr_lt : r < m + 1 := by have := t.isLt; omega
      let i0 : Fin (m + 1) := ⟨r, hr_lt⟩
      have ht_fin : t = ⟨2 * i0.1, by omega⟩ := Fin.ext hr
      have heven : Even t.1 := ⟨r, by omega⟩
      simp only [heven, ↓reduceDIte]
      conv_lhs => rw [ht_fin, collapseTwoColSeq_even]
      dsimp only [υ]
      rw [psiPrimeRowAddSeq_apply_coe, psiPrimeRowAddSeqFun_even]
      have hdiv : (⟨t.1 / 2, by have := t.isLt; omega⟩ : Fin (m + 1)) = i0 :=
        Fin.ext (by dsimp only [i0]; omega)
      exact congrArg V.1.1 (Fin.ext (by dsimp only; rw [congrArg (activeEndpoint n V) hdiv]))
    · have hr_lt : r < m := by have := t.isLt; omega
      let idx : Fin m := ⟨r, hr_lt⟩
      have ht_fin : t = ⟨2 * idx.1 + 1, by omega⟩ := Fin.ext hr
      have hodd : ¬ Even t.1 := fun ⟨q, hq⟩ ↦ by omega
      simp only [hodd, ↓reduceDIte]
      conv_lhs => rw [ht_fin, collapseTwoColSeq_odd m υ idx]
      dsimp only [υ]
      simp only [psiPrimeRowAddSeq_apply_coe]
      have h20 : (⟨2 * idx.1, by omega⟩ : Fin (2 * m + 1)) =
          ⟨2 * idx.castSucc.1, by omega⟩ := Fin.ext rfl
      have hfin_even := psiPrimeRowAddSeqFun_even n V idx.castSucc
      have hj_lt := activeEndpoint_lt_n V (i := idx.castSucc) idx.isLt
      have hvac := ((YoungDiagram.isVacillatingSeq_iff n V.1.1).mp V.1.2).2.2
        ⟨activeEndpoint n V idx.castSucc, hj_lt⟩
      dsimp only at hvac
      have hdiv : (⟨t.1 / 2, by have := t.isLt; omega⟩ : Fin (m + 1)) = idx.castSucc :=
        Fin.ext (by simp only [Fin.val_castSucc]; dsimp only [idx]; omega)
      by_cases heq :
          V.1.1 ⟨2 * activeEndpoint n V idx.castSucc + 1, by omega⟩ =
            V.1.1 ⟨2 * activeEndpoint n V idx.succ,
              by have := activeEndpoint_le_n V idx.succ; omega⟩
      · rw [psiPrimeRowAddSeqFun_odd_of_eq n V idx heq, h20, hfin_even]
        have hcard2 := card_addTwoColHorizStrip
          (V.2 ⟨2 * activeEndpoint n V idx.castSucc,
            by have := activeEndpoint_le_n V idx.castSucc; omega⟩)
        rw [ite_eq_left_iff.mpr fun h ↦ (h hcard2).elim]
        have h22 : (⟨2 * idx.1 + 2, by omega⟩ : Fin (2 * m + 1)) =
            ⟨2 * idx.succ.1, by simp only [Fin.val_succ]; omega⟩ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        rw [h22, psiPrimeRowAddSeqFun_even, ← heq]
        exact congrArg V.1.1 (Fin.ext (by dsimp only; rw [congrArg (activeEndpoint n V) hdiv]))
      · rw [psiPrimeRowAddSeqFun_odd_of_ne n V idx heq, h20, hfin_even]
        have hcard1 := hvac.1.card_le
        have hne_card :
            (V.1.1 ⟨2 * activeEndpoint n V idx.castSucc + 1, by omega⟩).card ≠
              (V.1.1 ⟨2 * activeEndpoint n V idx.castSucc, by omega⟩).card + 2 := by
          omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hne_card h).elim]
        exact congrArg V.1.1 (Fin.ext (by dsimp only; rw [congrArg (activeEndpoint n V) hdiv]))
  let r := runIndexOf c' (sum_psiPrimeRuns n V) (l.1 / 2) (by omega)
  have hr1 : runPrefixSum c' r.1 ≤ l.1 / 2 :=
    runPrefixSum_runIndexOf_le c' (sum_psiPrimeRuns n V) (t := l.1 / 2) (by omega)
  have hr2 : l.1 / 2 < runPrefixSum c' (r.1 + 1) :=
    lt_runPrefixSum_runIndexOf_succ c' (sum_psiPrimeRuns n V) (t := l.1 / 2) (by omega)
  have hrS : runPrefixSum c' (r.1 + 1) = activeEndpoint n V r + 1 :=
    runPrefixSum_psiPrimeRuns_succ n V r
  have hrS1 : runPrefixSum (psiPrimeRuns n V) r.1 ≤ l.1 / 2 := hr1
  have hS_lt := runPrefixSum_lt_succ c' (one_le_psiPrimeRuns n V) r.isLt
  have hstep : ∀ (p : {p : Σ k : ℕ, Combinatorics.PrimitiveAscentSequence (k + 1) ×
          (Fin (k + 1) → ℕ) // (∀ i, 1 ≤ p.2.2 i) ∧ ∑ i, p.2.2 i = n + 1})
      (hp_av : p.1.2.1.Avoids210)
      (hpq : p = ⟨⟨m, prim.1, c'⟩, one_le_psiPrimeRuns n V, sum_psiPrimeRuns n V⟩),
      expandByRuns p.1.2.2 p.2.2
        (collapseTwoColSeq p.1.1
          (nSetEquivRowAddTwoColSeq p.1.1 (phi p.1.1 ⟨p.1.2.1, hp_av⟩))) l =
      expandByRuns c' (sum_psiPrimeRuns n V) (collapseTwoColSeq m υ) l := by
    intro p hp_av hpq
    subst hpq
    have hphi : phi m ⟨prim.1, hp_av⟩ = (nSetEquivRowAddTwoColSeq m).symm υ := by
      change phi m (phiPrime m ((nSetEquivRowAddTwoColSeq m).symm υ)) = _
      exact phi_phiPrime m _
    rw [hphi, Equiv.apply_symm_apply]
  have hrhs : (psi n (psiPrime n V)).1.1 l =
      expandByRuns c' (sum_psiPrimeRuns n V) (collapseTwoColSeq m υ) l := by
    rw [psi_apply_coe n (psiPrime n V)]
    exact hstep (Combinatorics.ascentSequenceRunEquiv n (psiPrime n V).1)
      ((Combinatorics.avoids210_ascentSequenceRunEquiv_iff n (psiPrime n V).1).mpr
        (psiPrime n V).2) hrun
  rw [hrhs]
  by_cases hl_odd : l.1 = 2 * runPrefixSum c' (r.1 + 1) - 1
  · have hrm : r.1 < m := by
      by_contra hnot
      have hr_last : r.1 = m := by have := r.isLt; omega
      have hS_last : runPrefixSum c' (r.1 + 1) = n + 1 := by
        rw [hr_last, runPrefixSum_ge c' le_rfl, sum_psiPrimeRuns]
      omega
    rw [expandByRuns_eq_odd_of_mem (one_le_psiPrimeRuns n V) (sum_psiPrimeRuns n V) _
        (i := ⟨r.1, hrm⟩) (by dsimp only; exact hl_odd),
      hcollapse ⟨2 * r.1 + 1, by omega⟩]
    have hodd : ¬ Even (2 * r.1 + 1) := fun ⟨q, hq⟩ ↦ by omega
    simp only [hodd, ↓reduceDIte]
    have hdiv : (⟨(2 * r.1 + 1) / 2, by have := r.isLt; omega⟩ : Fin (m + 1)) = r :=
      Fin.ext (by dsimp only; omega)
    have hact_eq : activeEndpoint n V ⟨(2 * r.1 + 1) / 2, by have := r.isLt; omega⟩ =
        activeEndpoint n V r := congrArg (activeEndpoint n V) hdiv
    exact congrArg V.1.1 (Fin.ext (by dsimp only; rw [hl_odd, hrS, hact_eq]; omega))
  · have hl_le : l.1 ≤ 2 * runPrefixSum c' (r.1 + 1) - 2 := by omega
    rw [expandByRuns_eq_even_of_mem (one_le_psiPrimeRuns n V) (sum_psiPrimeRuns n V) _
        (i := r) (by omega) hl_le,
      hcollapse ⟨2 * r.1, by omega⟩]
    have heven : Even (2 * r.1) := ⟨r.1, two_mul r.1⟩
    simp only [heven, ↓reduceDIte]
    have hdiv : (⟨(2 * r.1) / 2, by have := r.isLt; omega⟩ : Fin (m + 1)) = r :=
      Fin.ext (by dsimp only; omega)
    have hact_eq : activeEndpoint n V ⟨(2 * r.1) / 2, by have := r.isLt; omega⟩ =
        activeEndpoint n V r := congrArg (activeEndpoint n V) hdiv
    rcases Nat.even_or_odd' l.1 with ⟨t, ht | ht⟩
    · have hle : t ≤ activeEndpoint n V r := by omega
      have heq := V_eq_of_forall_not_mem_activeSteps V hle (activeEndpoint_le_n V r)
        fun u hu1 hu2 ↦ not_mem_activeSteps_between V r (by omega) hu2
      have heq2 : V.1.1 ⟨2 * activeEndpoint n V r,
          by have := activeEndpoint_le_n V r; omega⟩ =
          V.1.1 ⟨2 * activeEndpoint n V ⟨(2 * r.1) / 2, by have := r.isLt; omega⟩,
            by have := activeEndpoint_le_n V ⟨(2 * r.1) / 2, by have := r.isLt; omega⟩; omega⟩ :=
        congrArg V.1.1 (Fin.ext (by dsimp only; rw [hact_eq]))
      have heq_l : V.1.1 l = V.1.1 ⟨2 * t, by omega⟩ :=
        congrArg V.1.1 (Fin.ext ht)
      exact (heq_l.trans (heq.trans heq2)).symm
    · have hlt : t < activeEndpoint n V r := by omega
      have heq := V_odd_eq_of_not_mem_activeSteps V hlt (activeEndpoint_le_n V r)
        fun u hu1 hu2 ↦ not_mem_activeSteps_between V r (by omega) hu2
      have heq2 : V.1.1 ⟨2 * activeEndpoint n V r,
          by have := activeEndpoint_le_n V r; omega⟩ =
          V.1.1 ⟨2 * activeEndpoint n V ⟨(2 * r.1) / 2, by have := r.isLt; omega⟩,
            by have := activeEndpoint_le_n V ⟨(2 * r.1) / 2, by have := r.isLt; omega⟩; omega⟩ :=
        congrArg V.1.1 (Fin.ext (by dsimp only; rw [hact_eq]))
      have heq_l : V.1.1 l = V.1.1 ⟨2 * t + 1, by omega⟩ :=
        congrArg V.1.1 (Fin.ext ht)
      exact (heq_l.trans (heq.trans heq2)).symm

/-- **Theorem 3.6**: explicit bijection between `210`-avoiding ascent
sequences of length `n + 1` (`\mathcal{A}_{n+1}(210)`) and two-column vacillating sequences of
length `2n` (`\mathcal{V}_n`) for every `n ≥ 0`. -/
noncomputable def psiEquiv (n : ℕ) :
    {x : Combinatorics.AscentSequence (n + 1) // x.Avoids210} ≃ VacillatingTwoColSeq n where
  toFun := psi n
  invFun := psiPrime n
  left_inv := psiPrime_psi n
  right_inv := psi_psiPrime n

/-- Forward evaluation of `psiEquiv n`. -/
@[simp]
theorem psiEquiv_apply (n : ℕ)
    (x : {x : Combinatorics.AscentSequence (n + 1) // x.Avoids210}) :
    psiEquiv n x = psi n x := by
  rfl

/-- Inverse evaluation of `psiEquiv n`. -/
@[simp]
theorem psiEquiv_symm_apply (n : ℕ) (V : VacillatingTwoColSeq n) :
    (psiEquiv n).symm V = psiPrime n V := by
  rfl

private lemma finpartition_Icc_zero_parts_empty (P : Finpartition (Finset.Icc 1 0)) :
    P.parts = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro B hB
  have hsub : B ⊆ Finset.Icc 1 0 := P.le hB
  rw [Finset.Icc_eq_empty (by decide)] at hsub
  exact P.ne_bot hB (Finset.subset_empty.mp hsub)

private lemma isKNonnesting_Icc_zero (P : Finpartition (Finset.Icc 1 0)) :
    P.IsKNonnesting 3 := by
  have hbot : P = ⊥ := Finpartition.ext (by rw [finpartition_Icc_zero_parts_empty P]; rfl)
  rw [hbot]
  exact Finpartition.isKNonnesting_bot_of_pos _ (by decide)

/-- **Theorem 3.7**: for every `n : ℕ`, `210`-avoiding ascent sequences of length `n` are in
explicit bijection with `3`-nonnesting set partitions of `[n]` (`Finset.Icc 1 n`). -/
noncomputable def avoids210EquivThreeNonnestingIcc :
    (n : ℕ) →
      {x : Combinatorics.AscentSequence n // x.Avoids210} ≃
        {P : Finpartition (Finset.Icc 1 n) // P.IsKNonnesting 3}
  | 0 =>
    { toFun := fun _ ↦ ⟨⊥, isKNonnesting_Icc_zero ⊥⟩
      invFun := fun _ ↦
        ⟨⟨[], rfl, List.isAscentSequence_nil⟩,
          (Combinatorics.AscentSequence.avoids210_iff _).mpr List.avoids210_nil⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        apply Combinatorics.AscentSequence.ext
        intro i; exact i.elim0
      right_inv := fun P ↦ by
        apply Subtype.ext
        apply Finpartition.ext
        rw [finpartition_Icc_zero_parts_empty P.1]
        rfl }
  | m + 1 => (psiEquiv m).trans (threeNonnestingIccEquivVacillatingTwoColSeq m).symm

/-- Chen–Deng–Du–Stanley–Yan crossing/nesting bijection lifted to set partitions of
`Finset.Icc 1 n` (`[n]`) for all `n : ℕ`. -/
noncomputable def threeNoncrossingIccEquivThreeNonnestingIcc (n : ℕ) :
    {P : Finpartition (Finset.Icc 1 n) // P.IsKNoncrossing 3} ≃
      {P : Finpartition (Finset.Icc 1 n) // P.IsKNonnesting 3} :=
  (Equiv.subtypeEquiv (finpartitionIccEquivFin n) fun P ↦
      (isKNoncrossing_finpartitionIccEquivFin_iff n 3 P).symm).trans
    ((Finpartition.isKNoncrossingEquivIsKNonnesting n 3).trans
      (Equiv.subtypeEquiv (finpartitionIccEquivFin n).symm fun Q ↦ by
        have h := isKNonnesting_finpartitionIccEquivFin_iff n 3
          ((finpartitionIccEquivFin n).symm Q)
        rwa [(finpartitionIccEquivFin n).apply_symm_apply Q] at h))

/-- Combined bijection between `210`-avoiding ascent sequences of length `n` and `3`-noncrossing
set partitions of `[n]` (`Finset.Icc 1 n`) for all `n : ℕ`. -/
noncomputable def avoids210EquivThreeNoncrossingIcc (n : ℕ) :
    {x : Combinatorics.AscentSequence n // x.Avoids210} ≃
      {P : Finpartition (Finset.Icc 1 n) // P.IsKNoncrossing 3} :=
  (avoids210EquivThreeNonnestingIcc n).trans (threeNoncrossingIccEquivThreeNonnestingIcc n).symm

/-- **Conjecture 1.1 (`\label{con}`, 3-nonnesting case)**: `210`-avoiding ascent sequences of
length `n` are equinumerous with `3`-nonnesting set partitions of `{1, 2, …, n}` for all
`n : ℕ`. -/
theorem card_avoids210_eq_card_threeNonnesting (n : ℕ) :
    Fintype.card {x : Combinatorics.AscentSequence n // x.Avoids210} =
      Fintype.card {P : Finpartition (Finset.Icc 1 n) // P.IsKNonnesting 3} :=
  Fintype.card_congr (avoids210EquivThreeNonnestingIcc n)

/-- **Conjecture 1.1 (`\label{con}`, 3-noncrossing case)**: `210`-avoiding ascent sequences of
length `n` are equinumerous with `3`-noncrossing set partitions of `{1, 2, …, n}` for all
`n : ℕ`. -/
theorem card_avoids210_eq_card_threeNoncrossing (n : ℕ) :
    Fintype.card {x : Combinatorics.AscentSequence n // x.Avoids210} =
      Fintype.card {P : Finpartition (Finset.Icc 1 n) // P.IsKNoncrossing 3} :=
  Fintype.card_congr (avoids210EquivThreeNoncrossingIcc n)

/-- Non-vacuity witness from the worked example in Section 3.2 (`main.tex`, lines 694–776,
Figure `\ref{growth}`): `x = [0, 0, 1, 2, 3, 0, 3, 2, 2, 2, 3, 5, 3]` is a genuine `210`-avoiding
ascent sequence of length `13` whose primitive core `[0, 1, 2, 3, 0, 3, 2, 3, 5, 3]` maps under
`φ` to `![1, 2, 3, 1, 4, 4, 5, 7, 6]`, whose `ψ`-image is non-trivial (distinct from
`emptyVacillatingTwoColSeq 12`), and whose `3`-nonnesting partition image round-trips cleanly. -/
theorem workedExample_section3_nonvacuous :
    ∃ (x : {x : Combinatorics.AscentSequence 13 // x.Avoids210})
        (xp : {u : Combinatorics.PrimitiveAscentSequence 10 // u.Avoids210}),
      x.1.toList = [0, 0, 1, 2, 3, 0, 3, 2, 2, 2, 3, 5, 3] ∧
        xp.1.toList = [0, 1, 2, 3, 0, 3, 2, 3, 5, 3] ∧
        (Combinatorics.ascentSequenceRunEquiv 12 x.1).1.1 = 9 ∧
        (∃ (c : Fin 10 → ℕ) (hc1 : ∀ i, 1 ≤ c i) (hc2 : ∑ i, c i = 13),
          Combinatorics.ascentSequenceRunEquiv 12 x.1 = ⟨⟨9, xp.1, c⟩, hc1, hc2⟩ ∧
            c = ![2, 1, 1, 1, 1, 1, 3, 1, 1, 1]) ∧
        (phiCoord 9 xp).1 = ![1, 2, 3, 1, 4, 4, 5, 7, 6] ∧
        psiEquiv 12 x ≠ emptyVacillatingTwoColSeq 12 ∧
        (avoids210EquivThreeNonnestingIcc 13).symm (avoids210EquivThreeNonnestingIcc 13 x) = x := by
  let lx : List ℕ := [0, 0, 1, 2, 3, 0, 3, 2, 2, 2, 3, 5, 3]
  have hlx_asc : lx.IsAscentSequence := by
    refine (List.isAscentSequence_iff lx).mpr ⟨fun _ ↦ rfl, fun i hi h0 ↦ ?_⟩
    simp only [lx, List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
        i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [lx, List.ascentCount_cons_cons, List.ascentCount_singleton]
  have hdec_x : ∀ i j k : Fin 13, i < j → j < k →
      ([0, 0, 1, 2, 3, 0, 3, 2, 2, 2, 3, 5, 3] : List ℕ)[k.1] <
          ([0, 0, 1, 2, 3, 0, 3, 2, 2, 2, 3, 5, 3] : List ℕ)[j.1] →
        ¬ ([0, 0, 1, 2, 3, 0, 3, 2, 2, 2, 3, 5, 3] : List ℕ)[j.1] <
          ([0, 0, 1, 2, 3, 0, 3, 2, 2, 2, 3, 5, 3] : List ℕ)[i.1] := by
    decide
  have hlx_av : lx.Avoids210 :=
    (List.avoids210_iff_forall lx).mpr fun i j k hi hj hk hij hjk hkj ↦
      hdec_x ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ hij hjk hkj
  let x : {x : Combinatorics.AscentSequence 13 // x.Avoids210} :=
    ⟨⟨lx, rfl, hlx_asc⟩, (Combinatorics.AscentSequence.avoids210_iff _).mpr hlx_av⟩
  let lp : List ℕ := [0, 1, 2, 3, 0, 3, 2, 3, 5, 3]
  have hlp_asc : lp.IsAscentSequence := by
    refine (List.isAscentSequence_iff lp).mpr ⟨fun _ ↦ rfl, fun i hi h0 ↦ ?_⟩
    simp only [lp, List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
        i = 7 ∨ i = 8 ∨ i = 9) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [lp, List.ascentCount_cons_cons, List.ascentCount_singleton]
  have hlp_prim : lp.IsChain (· ≠ ·) := by decide
  have hdec_p : ∀ i j k : Fin 10, i < j → j < k →
      ([0, 1, 2, 3, 0, 3, 2, 3, 5, 3] : List ℕ)[k.1] <
          ([0, 1, 2, 3, 0, 3, 2, 3, 5, 3] : List ℕ)[j.1] →
        ¬ ([0, 1, 2, 3, 0, 3, 2, 3, 5, 3] : List ℕ)[j.1] <
          ([0, 1, 2, 3, 0, 3, 2, 3, 5, 3] : List ℕ)[i.1] := by
    decide
  have hlp_av : lp.Avoids210 :=
    (List.avoids210_iff_forall lp).mpr fun i j k hi hj hk hij hjk hkj ↦
      hdec_p ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ hij hjk hkj
  let xp0 : Combinatorics.PrimitiveAscentSequence 10 := ⟨⟨lp, rfl, hlp_asc⟩, hlp_prim⟩
  let xp : {u : Combinatorics.PrimitiveAscentSequence 10 // u.Avoids210} :=
    ⟨xp0, (Combinatorics.PrimitiveAscentSequence.avoids210_iff xp0).mpr hlp_av⟩
  let c : Fin 10 → ℕ := ![2, 1, 1, 1, 1, 1, 3, 1, 1, 1]
  have hc_pos : ∀ i : Fin 10, 1 ≤ c i := fun i ↦ by
    rcases i with ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [c]
  have hc_sum : ∑ i : Fin 10, c i = 13 := by
    simp [c, Fin.sum_univ_succ]
  have hexp : Combinatorics.expandRunsFin xp0 c = x.1.toList := by
    rw [Combinatorics.expandRunsFin_def]
    simp only [List.finRange_succ, List.finRange_zero, List.flatMap_cons]
    rw [← Combinatorics.PrimitiveAscentSequence.coe_toAscentSequence]
    change _ = lx
    simp [Combinatorics.AscentSequence.apply_eq_getElem, xp0, lp, c, lx]
  have hx_symm : x.1 = (Combinatorics.ascentSequenceRunEquiv 12).symm
      ⟨⟨9, xp0, c⟩, hc_pos, hc_sum⟩ := by
    apply Combinatorics.AscentSequence.ext_toList
    rw [Combinatorics.ascentSequenceRunEquiv_symm_toList, hexp]
  have hpack : Combinatorics.ascentSequenceRunEquiv 12 x.1 =
      ⟨⟨9, xp0, c⟩, hc_pos, hc_sum⟩ := by
    rw [hx_symm, (Combinatorics.ascentSequenceRunEquiv 12).apply_symm_apply]
  have hk9 : (Combinatorics.ascentSequenceRunEquiv 12 x.1).1.1 = 9 := by
    rw [hpack]
  have hne_empty : psiEquiv 12 x ≠ emptyVacillatingTwoColSeq 12 := by
    intro hbad
    have hact_bad : ∀ j : Fin 12,
        ((psi 12 x).1.1 ⟨2 * j.1, by omega⟩ = (psi 12 x).1.1 ⟨2 * j.1 + 1, by omega⟩ ∧
          (psi 12 x).1.1 ⟨2 * j.1 + 1, by omega⟩ = (psi 12 x).1.1 ⟨2 * j.1 + 2, by omega⟩) := by
      intro j
      rw [← psiEquiv_apply 12 x, hbad]
      simp [emptyVacillatingTwoColSeq_apply_coe]
    let j1 : Fin 12 := ⟨1, by decide⟩
    have hact_ex : ¬ ((psi 12 x).1.1 ⟨2 * j1.1, by omega⟩ =
          (psi 12 x).1.1 ⟨2 * j1.1 + 1, by omega⟩ ∧
          (psi 12 x).1.1 ⟨2 * j1.1 + 1, by omega⟩ = (psi 12 x).1.1 ⟨2 * j1.1 + 2, by omega⟩) := by
      refine (psi_active_iff 12 x j1).mpr ?_
      have hrun_eq : ∀ {k₁ : ℕ} (hk : k₁ = 9) (c₁ : Fin (k₁ + 1) → ℕ),
          (∀ i : Fin (k₁ + 1), c₁ i = c (i.cast (by rw [hk]))) →
          ∃ i : Fin k₁, j1.1 = runPrefixSum c₁ (i.1 + 1) - 1 := by
        intro k₁ hk c₁ hc₁
        subst hk
        have hc_eq : c₁ = c := funext hc₁
        subst hc_eq
        refine ⟨0, ?_⟩
        rw [Fin.val_zero, Nat.zero_add, runPrefixSum_succ c (by decide), runPrefixSum_zero]
        simp [c, j1]
      have hfun : ∀ {p₁ p₂ : {p : Σ k : ℕ, Combinatorics.PrimitiveAscentSequence (k + 1) ×
            (Fin (k + 1) → ℕ) // (∀ i, 1 ≤ p.2.2 i) ∧ ∑ i, p.2.2 i = 12 + 1}}
          (hp : p₁ = p₂) (i : Fin (p₁.1.1 + 1)),
          p₁.1.2.2 i = p₂.1.2.2 (i.cast (by rw [hp])) := by
        intro p₁ p₂ hp i; subst hp; rfl
      refine hrun_eq hk9 _ fun i ↦ hfun hpack i
    exact hact_ex (hact_bad j1)
  refine ⟨x, xp, rfl, rfl, hk9, ⟨c, hc_pos, hc_sum, hpack, rfl⟩, ?_, hne_empty,
    (avoids210EquivThreeNonnestingIcc 13).symm_apply_apply x⟩
  funext j
  rw [phiCoord_apply_val, phiCoordFun_def,
    ← Combinatorics.PrimitiveAscentSequence.coe_toAscentSequence,
    Combinatorics.AscentSequence.apply_eq_getElem]
  rcases j with ⟨j, hj⟩
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
      j = 6 ∨ j = 7 ∨ j = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [xp, xp0, lp, List.ascentCount_cons_cons, List.ascentCount_singleton]

end BijectionAndConjecture

end Papers.arxiv_1208_1915
