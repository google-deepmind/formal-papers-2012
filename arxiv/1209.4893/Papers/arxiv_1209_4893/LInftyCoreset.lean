module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasturi Varadarajan, Xin Xiao, "On the
   Sensitivity of Shape Fitting Problems", arXiv:1209.4893, https://arxiv.org/abs/1209.4893.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1209_4893.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# General $L_\infty$-Coreset Peeling and Sensitivity Subadditivity

This helper module provides two general tools shared by the $k$-line clustering bounds
(`KLine.lean`) and the integer $(j, k)$-projective clustering bounds (`IntegerProjective.lean`) of
Varadarajan and Xiao, *On the Sensitivity of Shape Fitting Problems* (`arXiv:1209.4893`):

1. **General $L_\infty$-coreset peeling lemma (`multisetTotalSensitivity_le_of_lInftyCoreset`)**:
   if every nonempty subset $A \subseteq P.\mathrm{toFinset}$ admits an $L_\infty$ $\Lambda$-coreset
   $C \subseteq A$ of size at most $g$ ($\Lambda \ge 1$), then
   $\mathfrak{S}_P \le \Lambda g (1 + \ln |P|)$ (and $0$ when $P = 0$).
2. **Subadditivity of multiset total sensitivity (`multisetTotalSensitivity_add_le`,
   `multisetTotalSensitivity_sum_le`)**: $\mathfrak{S}_{P_1 + P_2} \le \mathfrak{S}_{P_1} +
   \mathfrak{S}_{P_2}$ and its finite-sum version.
-/

namespace Papers.arxiv_1209_4893

public section

/-- Harmonic sum bound: $\sum_{t = 0}^{n - 1} \frac{1}{t + 1} \le 1 + \ln n$ for $n \ge 1$. -/
lemma harmonic_sum_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    ∑ t ∈ Finset.range n, (1 : ℝ) / ((t + 1 : ℕ) : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ r =>
      have hm1 : 1 ≤ r + 1 := Nat.succ_pos r
      have ihm := ih hm1
      rw [Finset.sum_range_succ]
      have hstep : (1 : ℝ) / ((r + 1 + 1 : ℕ) : ℝ) ≤
          Real.log ((r + 1 + 1 : ℕ) : ℝ) - Real.log ((r + 1 : ℕ) : ℝ) := by
        have ha : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
        have hb : (0 : ℝ) < ((r + 1 + 1 : ℕ) : ℝ) := by positivity
        have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
        rw [Real.log_div ha.ne' hb.ne'] at h1
        have hdiff : ((r + 1 : ℕ) : ℝ) / ((r + 1 + 1 : ℕ) : ℝ) - 1 =
            -((1 : ℝ) / ((r + 1 + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hb.ne']
          ring
        linarith
      linarith

private lemma mem_list_map_val_sum {α : Type*} {L : List (Finset α)} {t : Fin L.length} {p : α}
    (hp : p ∈ L.get t) : p ∈ (L.map Finset.val).sum := by
  induction L with
  | nil => exact Fin.elim0 t
  | cons C R ih =>
    cases t using Fin.cases with
    | zero =>
      simp only [List.map_cons, List.sum_cons, Multiset.mem_add]
      exact Or.inl (by simpa using hp)
    | succ t' =>
      simp only [List.map_cons, List.sum_cons, Multiset.mem_add]
      exact Or.inr (ih (by simpa using hp))

/-- **General $L_\infty$-Coreset Peeling Lemma** (Varadarajan–Xiao SODA 2012):
if every nonempty subset $A \subseteq P.\mathrm{toFinset}$ admits an $L_\infty$ $\Lambda$-coreset
$C \subseteq A$ of size at most $g$ ($\Lambda \ge 1$), then
$\mathfrak{S}_P \le \Lambda g (1 + \ln |P|)$ (and $0$ when $P = 0$). -/
theorem multisetTotalSensitivity_le_of_lInftyCoreset {d : ℕ} (prob : ShapeFittingProblem d)
    {P : Multiset (EuclideanSpace ℝ (Fin d))} {Λ : ℝ} (hΛ : 1 ≤ Λ) {g : ℕ}
    (hLinf : ∀ A : Finset (EuclideanSpace ℝ (Fin d)), A.Nonempty → A ⊆ P.toFinset →
      ∃ C : Finset (EuclideanSpace ℝ (Fin d)), C ⊆ A ∧ C.card ≤ g ∧
        ∀ F ∈ prob.shapes, ∀ p ∈ A,
          ∃ q ∈ C, prob.pointShapeDist p F ≤ Λ * prob.pointShapeDist q F) :
    prob.multisetTotalSensitivity P ≤
      if P.card = 0 then 0 else Λ * (g : ℝ) * (1 + Real.log (P.card : ℝ)) := by
  classical
  by_cases hP0 : P.card = 0
  · rw [ite_eq_left hP0]
    have hPe : P = 0 := Multiset.card_eq_zero.mp hP0
    subst hPe
    rw [prob.multisetTotalSensitivity_eq_sum]
    simp
  rw [ite_eq_right hP0]
  have hPpos : 1 ≤ P.card := Nat.one_le_iff_ne_zero.mpr hP0
  by_cases hsh : prob.shapes.Nonempty
  · have hpeel : ∀ (n : ℕ) (Q : Multiset (EuclideanSpace ℝ (Fin d))), Q.card ≤ n → Q ≤ P →
        ∃ L : List (Finset (EuclideanSpace ℝ (Fin d))),
          (L.map Finset.val).sum = Q ∧
          L.length ≤ Q.card ∧
          (∀ C ∈ L, C.card ≤ g) ∧
          (∀ (s t : Fin L.length), s.val ≤ t.val → ∀ p ∈ L.get t, ∀ F ∈ prob.shapes,
            ∃ q ∈ L.get s, prob.pointShapeDist p F ≤ Λ * prob.pointShapeDist q F) := by
      intro n
      induction n with
      | zero =>
        intro Q hQ _
        have hQ0 : Q = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hQ)
        subst hQ0
        exact ⟨[], by simp, by simp, by simp, fun s _ _ _ _ _ _ ↦ Fin.elim0 s⟩
      | succ m ih =>
        intro Q hQ hQP
        by_cases hQ0 : Q = 0
        · subst hQ0
          exact ⟨[], by simp, by simp, by simp, fun s _ _ _ _ _ _ ↦ Fin.elim0 s⟩
        · have hAne : Q.toFinset.Nonempty := by
            rcases Multiset.exists_mem_of_ne_zero hQ0 with ⟨p₀, hp₀⟩
            exact ⟨p₀, Multiset.mem_toFinset.mpr hp₀⟩
          have hAsub : Q.toFinset ⊆ P.toFinset := fun x hx ↦
            Multiset.mem_toFinset.mpr (Multiset.mem_of_le hQP (Multiset.mem_toFinset.mp hx))
          obtain ⟨C, hCsub, hCcard, hCprop⟩ := hLinf Q.toFinset hAne hAsub
          have hCne : C.Nonempty := by
            obtain ⟨F₀, hF₀⟩ := hsh
            obtain ⟨p₀, hp₀⟩ := hAne
            obtain ⟨q, hqC, _⟩ := hCprop F₀ hF₀ p₀ hp₀
            exact ⟨q, hqC⟩
          have hCle : C.val ≤ Q := by
            rw [Multiset.le_iff_count]
            intro x
            by_cases hx : x ∈ C
            · rw [Multiset.count_eq_one_of_mem C.nodup hx]
              exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hCsub hx))
            · rw [Multiset.count_eq_zero_of_notMem hx]
              exact Nat.zero_le _
          let Q' : Multiset (EuclideanSpace ℝ (Fin d)) := Q - C.val
          have hQ'Q : C.val + Q' = Q := by
            rw [add_comm]
            exact Multiset.sub_add_cancel hCle
          have hQ'card_lt : Q'.card < Q.card := by
            have hsum : C.card + Q'.card = Q.card := by
              have := congrArg Multiset.card hQ'Q
              simpa using this
            have hCpos : 0 < C.card := Finset.card_pos.mpr hCne
            omega
          have hQ'le : Q' ≤ P := (Multiset.sub_le_self Q C.val).trans hQP
          have hQ'sub : ∀ x ∈ Q', x ∈ Q.toFinset := fun x hx ↦
            Multiset.mem_toFinset.mpr (Multiset.mem_of_le (Multiset.sub_le_self Q C.val) hx)
          obtain ⟨L', hL'sum, hL'len, hL'card, hL'prop⟩ := ih Q' (by omega) hQ'le
          refine ⟨C :: L', ?_, ?_, ?_, ?_⟩
          · simp only [List.map_cons, List.sum_cons, hL'sum, hQ'Q]
          · simp only [List.length_cons]; omega
          · intro D hD
            rcases List.mem_cons.mp hD with rfl | hD'
            · exact hCcard
            · exact hL'card D hD'
          · intro s t hst p hp F hF
            cases s using Fin.cases with
            | zero =>
              cases t using Fin.cases with
              | zero => exact hCprop F hF p (hCsub (by simpa using hp))
              | succ t' =>
                have hpQ' : p ∈ Q' := by
                  rw [← hL'sum]
                  exact mem_list_map_val_sum (t := t') (by simpa using hp)
                exact hCprop F hF p (hQ'sub p hpQ')
            | succ s' =>
              cases t using Fin.cases with
              | zero => exact absurd hst (by simp)
              | succ t' =>
                exact hL'prop s' t' (Nat.le_of_succ_le_succ hst) p hp F hF
    obtain ⟨L, hLsum, hLlen, hLcard, hLprop⟩ := hpeel P.card P le_rfl le_rfl
    have hΛpos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
    have hmultiset_list_sum : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ),
        (P.map f).sum = ∑ t : Fin L.length, ∑ p ∈ L.get t, f p := by
      intro f
      have haux : ∀ (M : List (Finset (EuclideanSpace ℝ (Fin d)))),
          (((M.map Finset.val).sum).map f).sum = ∑ t : Fin M.length, ∑ p ∈ M.get t, f p := by
        intro M
        induction M with
        | nil => simp
        | cons C R ihR =>
          simp only [List.map_cons, List.sum_cons, Multiset.map_add, Multiset.sum_add, ihR,
            List.length_cons, Fin.sum_univ_succ]
          rfl
      rw [← hLsum, haux L]
    have hsens_layer : ∀ (t : Fin L.length) (p : EuclideanSpace ℝ (Fin d)), p ∈ L.get t →
        prob.multisetSensitivity P p ≤ Λ / ((t.val + 1 : ℕ) : ℝ) := by
      intro t p hp
      refine prob.multisetSensitivity_le (by positivity) fun F hF ↦ ?_
      rw [prob.multisetCost_eq_sum, hmultiset_list_sum]
      have hsub_sum : ∑ s ∈ Finset.univ.filter (fun s : Fin L.length ↦ s.val ≤ t.val),
          prob.pointShapeDist p F / Λ ≤
          ∑ s : Fin L.length, ∑ q ∈ L.get s, prob.pointShapeDist q F := by
        have hstep1 : ∑ s ∈ Finset.univ.filter (fun s : Fin L.length ↦ s.val ≤ t.val),
            prob.pointShapeDist p F / Λ ≤
            ∑ s ∈ Finset.univ.filter (fun s : Fin L.length ↦ s.val ≤ t.val),
              ∑ q ∈ L.get s, prob.pointShapeDist q F := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          obtain ⟨q, hq, hqle⟩ := hLprop s t (Finset.mem_filter.mp hs).2 p hp F hF
          calc prob.pointShapeDist p F / Λ
              ≤ prob.pointShapeDist q F := (div_le_iff₀' hΛpos).mpr hqle
            _ ≤ ∑ x ∈ L.get s, prob.pointShapeDist x F :=
                Finset.single_le_sum (f := fun x ↦ prob.pointShapeDist x F)
                  (fun x _ ↦ prob.pointShapeDist_nonneg x F) hq
        exact hstep1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun s _ _ ↦ Finset.sum_nonneg fun q _ ↦ prob.pointShapeDist_nonneg q F)
      have hfilt_card : (Finset.univ.filter (fun s : Fin L.length ↦ s.val ≤ t.val)).card =
          t.val + 1 := by
        have ht_lt : t.val < L.length := t.isLt
        have hbij : (Finset.univ.filter (fun s : Fin L.length ↦ s.val ≤ t.val)).image Fin.val =
            Finset.range (t.val + 1) := by
          ext k
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          constructor
          · rintro ⟨s, hs, rfl⟩; omega
          · intro hk; exact ⟨⟨k, by omega⟩, by dsimp only; omega, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
      rw [Finset.sum_const, hfilt_card, nsmul_eq_mul] at hsub_sum
      have htpos : (0 : ℝ) < ((t.val + 1 : ℕ) : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsub_sum (by positivity :
        0 ≤ Λ / ((t.val + 1 : ℕ) : ℝ))
      have hlhs : Λ / ((t.val + 1 : ℕ) : ℝ) *
          (((t.val + 1 : ℕ) : ℝ) * (prob.pointShapeDist p F / Λ)) = prob.pointShapeDist p F := by
        field_simp [hΛpos.ne', htpos.ne']
      rw [hlhs] at hmul
      exact hmul
    rw [prob.multisetTotalSensitivity_eq_sum, hmultiset_list_sum]
    calc ∑ t : Fin L.length, ∑ p ∈ L.get t, prob.multisetSensitivity P p
        ≤ ∑ t : Fin L.length, ∑ _p ∈ L.get t, (Λ / ((t.val + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun p hp ↦ hsens_layer t p hp
      _ = ∑ t : Fin L.length, ((L.get t).card : ℝ) * (Λ / ((t.val + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun t _ ↦ by simp
      _ ≤ ∑ t : Fin L.length, (g : ℝ) * (Λ / ((t.val + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (hLcard _ (List.get_mem L t))) (by positivity)
      _ = Λ * (g : ℝ) * ∑ t ∈ Finset.range L.length, (1 : ℝ) / ((t + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_range, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ by ring
      _ ≤ Λ * (g : ℝ) * ∑ t ∈ Finset.range P.card, (1 : ℝ) / ((t + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono hLlen) fun _ _ _ ↦ by positivity) (by positivity)
      _ ≤ Λ * (g : ℝ) * (1 + Real.log (P.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log hPpos) (by positivity)
  · have hts0 : prob.multisetTotalSensitivity P = 0 := by
      rw [prob.multisetTotalSensitivity_eq_sum]
      refine Multiset.sum_eq_zero fun x hx ↦ ?_
      rcases Multiset.mem_map.mp hx with ⟨p, _, rfl⟩
      refine le_antisymm ?_ (prob.multisetSensitivity_nonneg P p)
      exact prob.multisetSensitivity_le le_rfl fun F hF ↦ False.elim (hsh ⟨F, hF⟩)
    rw [hts0]
    have hlog : 0 ≤ Real.log (P.card : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hPpos)
    positivity

/-- Subadditivity of multiset total sensitivity:
$\mathfrak{S}_{P_1 + P_2} \le \mathfrak{S}_{P_1} + \mathfrak{S}_{P_2}$. -/
lemma multisetTotalSensitivity_add_le {d : ℕ} (prob : ShapeFittingProblem d)
    (P₁ P₂ : Multiset (EuclideanSpace ℝ (Fin d))) :
    prob.multisetTotalSensitivity (P₁ + P₂) ≤
      prob.multisetTotalSensitivity P₁ + prob.multisetTotalSensitivity P₂ := by
  have hmono : ∀ (A B : Multiset (EuclideanSpace ℝ (Fin d))), A ≤ B →
      ∀ p ∈ A, prob.multisetSensitivity B p ≤ prob.multisetSensitivity A p := by
    intro A B hAB p hp
    refine prob.multisetSensitivity_le (prob.multisetSensitivity_nonneg A p) fun F hF ↦ ?_
    have hcost_le : prob.multisetCost A F ≤ prob.multisetCost B F := by
      obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.mp hAB
      rw [prob.multisetCost_eq_sum, prob.multisetCost_eq_sum, Multiset.map_add, Multiset.sum_add]
      have hR : 0 ≤ (R.map fun q ↦ prob.pointShapeDist q F).sum :=
        Multiset.sum_nonneg fun x hx ↦ by
          rcases Multiset.mem_map.mp hx with ⟨q, _, rfl⟩
          exact prob.pointShapeDist_nonneg q F
      linarith
    calc prob.pointShapeDist p F
        ≤ prob.multisetSensitivity A p * prob.multisetCost A F :=
          prob.pointShapeDist_le_multisetSensitivity_mul hp hF
      _ ≤ prob.multisetSensitivity A p * prob.multisetCost B F :=
          mul_le_mul_of_nonneg_left hcost_le (prob.multisetSensitivity_nonneg A p)
  rw [prob.multisetTotalSensitivity_eq_sum, prob.multisetTotalSensitivity_eq_sum,
    prob.multisetTotalSensitivity_eq_sum, Multiset.map_add, Multiset.sum_add]
  have hmap_le : ∀ (Q : Multiset (EuclideanSpace ℝ (Fin d))) (f g : EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ x ∈ Q, f x ≤ g x) → (Q.map f).sum ≤ (Q.map g).sum := by
    intro Q f g hfg
    induction Q using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact add_le_add (hfg a (Multiset.mem_cons_self a s))
        (ih fun x hx ↦ hfg x (Multiset.mem_cons_of_mem hx))
  exact add_le_add
    (hmap_le P₁ _ _ fun p hp ↦ hmono P₁ (P₁ + P₂) (Multiset.le_add_right P₁ P₂) p hp)
    (hmap_le P₂ _ _ fun p hp ↦ hmono P₂ (P₁ + P₂) (Multiset.le_add_left P₂ P₁) p hp)

/-- Subadditivity of multiset total sensitivity over a finite indexed sum of multisets. -/
lemma multisetTotalSensitivity_sum_le {d k : ℕ} (prob : ShapeFittingProblem d)
    (f : Fin k → Multiset (EuclideanSpace ℝ (Fin d))) :
    prob.multisetTotalSensitivity (∑ i : Fin k, f i) ≤
      ∑ i : Fin k, prob.multisetTotalSensitivity (f i) := by
  have haux : ∀ s : Finset (Fin k),
      prob.multisetTotalSensitivity (∑ i ∈ s, f i) ≤
        ∑ i ∈ s, prob.multisetTotalSensitivity (f i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp [prob.multisetTotalSensitivity_eq_sum]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (multisetTotalSensitivity_add_le prob _ _).trans (add_le_add le_rfl ih)
  exact haux Finset.univ

end

end Papers.arxiv_1209_4893
