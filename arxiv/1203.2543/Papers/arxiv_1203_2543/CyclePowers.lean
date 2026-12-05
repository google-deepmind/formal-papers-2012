module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hélio B. Macêdo Filho, Simone Dantas,
   Raphael C. S. Machado, Celina M. H. de Figueiredo, "Biclique-colouring verification
   complexity and biclique-colouring power graphs", arXiv:1203.2543,
   https://arxiv.org/abs/1203.2543. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1203_2543.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bicliques and Upper/Mid-Range Biclique-Chromatic Bounds of Powers of Cycles

This module formalizes the biclique classification of powers of cycles $C_n^k$ and the first
half of Section 5 of Macêdo Filho, Dantas, Machado, and de Figueiredo (`arXiv:1203.2543`,
`main.tex`):

* **Section 3** (`lem:powerofcyclesbicliques`, `main.tex:437-484`): $C_n^k$ is $K_{1,3}$-free and
  its bicliques are precisely $P_2$ bicliques ($n \le 2k+1$), $C_4$ bicliques
  ($2k+2 \le n \le 3k+1$), $P_3$ and $C_4$ bicliques ($3k+2 \le n \le 4k$), and $P_3$ bicliques
  ($n \ge 4k+1$).
* **Section 5** (`thm:division`, `main.tex:594-599`; `lem:3colouringnomonoP3`, `main.tex:614-640`;
  `thm:bicliqueupperboundpowerofcycle`, `main.tex:642-646`;
  `thm:kappabpowerofcyclesecondinterval`, `main.tex:702-721`): the even-quotient division
  algorithm, an explicit 3-colouring with no monochromatic $P_3$ for all $n \ge 2k+2$ yielding
  $\kappa_B(C_n^k) \le 3$, $\kappa_B(C_n^k) = n$ for $n \le 2k+1$, and $\kappa_B(C_n^k) = 2$ for
  $2k+2 \le n \le 3k+1$.
-/

public section

namespace Papers.arxiv_1203_2543

open SimpleGraph

section CyclePowerHelpers

/-- For `u, v : Fin n`, `cycleReach u v` expressed directly in terms of `u.val` and `v.val`. -/
theorem cycleReach_eq_min_nat {n : ℕ} (u v : Fin n) :
    cycleReach u v =
      if u.val ≤ v.val then min (v.val - u.val) (n - (v.val - u.val))
      else min (u.val - v.val) (n - (u.val - v.val)) := by
  rw [cycleReach_eq_min]
  split_ifs with hle
  · by_cases heq : u.val = v.val
    · have : u = v := Fin.ext heq
      subst this
      have : NeZero n := u.neZero
      simp
    · have hlt : u < v := Fin.lt_def.mpr (by omega)
      have h1 := Fin.coe_sub_iff_le.mpr hlt.le
      have h2 := Fin.coe_sub_iff_lt.mpr hlt
      rw [min_comm]
      omega
  · have hlt : v < u := Fin.lt_def.mpr (by omega)
    have h1 := Fin.coe_sub_iff_le.mpr hlt.le
    have h2 := Fin.coe_sub_iff_lt.mpr hlt
    omega

/-- Adjacency in `cyclePower n k` when `u.val < v.val`: holds iff `v - u ≤ k` or
`n - (v - u) ≤ k`. -/
theorem cyclePower_adj_of_lt {n k : ℕ} {u v : Fin n} (hlt : u.val < v.val) :
    (cyclePower n k).Adj u v ↔ v.val - u.val ≤ k ∨ n - (v.val - u.val) ≤ k := by
  rw [cyclePower_adj_iff, cycleReach_eq_min_nat]
  simp only [hlt.le, ↓reduceIte, min_le_iff]
  have hne : u ≠ v := fun h ↦ by have := congrArg Fin.val h; omega
  simp [hne]

/-- `cyclePower n 1` coincides with `SimpleGraph.cycleGraph n` for all `n`. -/
theorem cyclePower_one_eq_cycleGraph (n : ℕ) : cyclePower n 1 = SimpleGraph.cycleGraph n := by
  ext u v
  rw [cyclePower_adj_iff, cycleReach_eq_min, SimpleGraph.cycleGraph_adj']
  constructor
  · rintro ⟨hne, hle⟩
    have hpos1 : 1 ≤ (u - v).val := by
      have : NeZero n := u.neZero
      have hsub : u - v ≠ 0 := sub_ne_zero.mpr hne
      have : (u - v).val ≠ 0 := fun h ↦ hsub (Fin.ext h)
      omega
    have hpos2 : 1 ≤ (v - u).val := by
      have : NeZero n := u.neZero
      have hsub : v - u ≠ 0 := sub_ne_zero.mpr hne.symm
      have : (v - u).val ≠ 0 := fun h ↦ hsub (Fin.ext h)
      omega
    rw [min_le_iff] at hle
    rcases hle with h1 | h2 <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
  · rintro (h1 | h2)
    · have hne : u ≠ v := by
        rintro rfl; have : NeZero n := u.neZero; simp at h1
      exact ⟨hne, min_le_iff.mpr (Or.inl (by omega))⟩
    · have hne : u ≠ v := by
        rintro rfl; have : NeZero n := u.neZero; simp at h2
      exact ⟨hne, min_le_iff.mpr (Or.inr (by omega))⟩

/-- When `n ≤ 2 * k + 1`, the power of a cycle `C_n^k` is the complete graph `⊤` on `Fin n`. -/
theorem cyclePower_eq_top_of_le (n k : ℕ) (h : n ≤ 2 * k + 1) : cyclePower n k = ⊤ := by
  ext u v
  rw [cyclePower_adj_iff, top_adj]
  refine ⟨fun h' ↦ h'.1, fun hne ↦ ⟨hne, (cycleReach_le_half u v).trans (by omega)⟩⟩

/-- Every power of a cycle `C_n^k` is `K_{1,3}`-free (claw-free). -/
theorem cyclePower_clawFree (n k : ℕ) : IsClawFree (cyclePower n k) := by
  rw [isClawFree_iff]
  intro c x y z hcx hcy hcz hxy hyz hxz
  have : NeZero n := c.neZero
  let f := cyclePowerAddRightIso n k (-c)
  have h0x : (cyclePower n k).Adj 0 (f x) := by
    have : f c = 0 := by simp [f]
    rw [← this]; exact f.map_rel_iff.mpr hcx
  have h0y : (cyclePower n k).Adj 0 (f y) := by
    have : f c = 0 := by simp [f]
    rw [← this]; exact f.map_rel_iff.mpr hcy
  have h0z : (cyclePower n k).Adj 0 (f z) := by
    have : f c = 0 := by simp [f]
    rw [← this]; exact f.map_rel_iff.mpr hcz
  have hne_xy : f x ≠ f y := f.injective.ne hxy
  have hne_yz : f y ≠ f z := f.injective.ne hyz
  have hne_xz : f x ≠ f z := f.injective.ne hxz
  have hside : ∀ u : Fin n, (cyclePower n k).Adj 0 u →
      (1 ≤ u.val ∧ u.val ≤ k) ∨ (n - k ≤ u.val ∧ u.val < n) := by
    intro u h0u
    have h0pos : 0 < u.val := by
      have hne : (0 : Fin n) ≠ u := h0u.ne
      have : (0 : Fin n).val ≠ u.val := fun h ↦ hne (Fin.ext h)
      simp only [Fin.val_zero] at this; omega
    have h := (cyclePower_adj_of_lt h0pos).mp h0u
    simp only [Fin.val_zero, Nat.sub_zero] at h
    rcases h with h1 | h2
    · exact Or.inl ⟨by omega, h1⟩
    · exact Or.inr ⟨by omega, u.isLt⟩
  have hsame : ∀ u v : Fin n, u ≠ v →
      ((1 ≤ u.val ∧ u.val ≤ k ∧ 1 ≤ v.val ∧ v.val ≤ k) ∨
       (n - k ≤ u.val ∧ n - k ≤ v.val)) →
      (cyclePower n k).Adj u v := by
    intro u v huv hcases
    rw [cyclePower_adj_iff, cycleReach_eq_min_nat]
    refine ⟨huv, ?_⟩
    split_ifs <;> rw [min_le_iff] <;> left <;> omega
  suffices (cyclePower n k).Adj (f x) (f y) ∨
      (cyclePower n k).Adj (f y) (f z) ∨ (cyclePower n k).Adj (f x) (f z) by
    rcases this with h | h | h
    · exact Or.inl (f.map_rel_iff.mp h)
    · exact Or.inr (Or.inl (f.map_rel_iff.mp h))
    · exact Or.inr (Or.inr (f.map_rel_iff.mp h))
  rcases hside (f x) h0x with hxL | hxR <;>
    rcases hside (f y) h0y with hyL | hyR <;>
      rcases hside (f z) h0z with hzL | hzR
  · exact Or.inl (hsame _ _ hne_xy (Or.inl ⟨hxL.1, hxL.2, hyL.1, hyL.2⟩))
  · exact Or.inl (hsame _ _ hne_xy (Or.inl ⟨hxL.1, hxL.2, hyL.1, hyL.2⟩))
  · exact Or.inr (Or.inr (hsame _ _ hne_xz (Or.inl ⟨hxL.1, hxL.2, hzL.1, hzL.2⟩)))
  · exact Or.inr (Or.inl (hsame _ _ hne_yz (Or.inr ⟨hyR.1, hzR.1⟩)))
  · exact Or.inr (Or.inl (hsame _ _ hne_yz (Or.inl ⟨hyL.1, hyL.2, hzL.1, hzL.2⟩)))
  · exact Or.inr (Or.inr (hsame _ _ hne_xz (Or.inr ⟨hxR.1, hzR.1⟩)))
  · exact Or.inl (hsame _ _ hne_xy (Or.inr ⟨hxR.1, hyR.1⟩))
  · exact Or.inl (hsame _ _ hne_xy (Or.inr ⟨hxR.1, hyR.1⟩))

/-- Every biclique of `C_n^k` is a `P_2`, a `P_3`, or a `C_4`. -/
theorem isInducedP2_or_isInducedP3_or_isInducedC4_of_isBiclique_cyclePower {n k : ℕ}
    {B : Set (Fin n)} (hB : IsBiclique (cyclePower n k) B) :
    IsInducedP2 (cyclePower n k) B ∨ IsInducedP3 (cyclePower n k) B ∨
      IsInducedC4 (cyclePower n k) B :=
  (cyclePower_clawFree n k).isInducedP2_or_isInducedP3_or_isInducedC4 (isBiclique_iff.mp hB).prop

/-- Every induced `C_4` in `C_n^k` is automatically a biclique. -/
theorem isBiclique_cyclePower_of_isInducedC4 {n k : ℕ} {S : Set (Fin n)}
    (hS : IsInducedC4 (cyclePower n k) S) :
    IsBiclique (cyclePower n k) S :=
  (cyclePower_clawFree n k).isBiclique_of_isInducedC4 hS

/-- Normal form for any induced `P_3` in `C_n^k` with `2 * k + 2 ≤ n`: there is a
reach-preserving automorphism `φ` of `C_n^k` (a translation optionally composed with reflection)
sending the `P_3` `{a, b, c}` (missing edge `{a, c}`) to `{0, s, r}` with `1 ≤ s ≤ k` and
`k + 1 ≤ r ≤ s + k`. -/
theorem exists_iso_P3_normal_form {n k : ℕ} (hn : 2 * k + 2 ≤ n) {a b c : Fin n}
    (hab : (cyclePower n k).Adj a b) (hbc : (cyclePower n k).Adj b c)
    (hac : a ≠ c) (hnac : ¬(cyclePower n k).Adj a c) :
    ∃ φ : cyclePower n k ≃g cyclePower n k,
      (∀ u v : Fin n, cycleReach (φ u) (φ v) = cycleReach u v) ∧
      φ a = ⟨0, by omega⟩ ∧
      1 ≤ (φ b).val ∧ (φ b).val ≤ k ∧
      k + 1 ≤ (φ c).val ∧ (φ c).val ≤ (φ b).val + k := by
  have : NeZero n := ⟨by omega⟩
  let τ := cyclePowerAddRightIso n k (-a)
  have hτ_reach : ∀ u v : Fin n, cycleReach (τ u) (τ v) = cycleReach u v := fun u v ↦ by
    simp only [τ, cyclePowerAddRightIso_apply, cycleReach_add_right]
  have hτa : τ a = 0 := by simp [τ]
  have h0b : (cyclePower n k).Adj 0 (τ b) := hτa ▸ τ.map_rel_iff.mpr hab
  have hbc' : (cyclePower n k).Adj (τ b) (τ c) := τ.map_rel_iff.mpr hbc
  have h0c : ¬(cyclePower n k).Adj 0 (τ c) := by
    rw [← hτa]; exact fun h ↦ hnac (τ.map_rel_iff.mp h)
  have h0ne_b : 0 < (τ b).val := by
    have h := h0b.ne
    have : (0 : Fin n).val ≠ (τ b).val := fun heq ↦ h (Fin.ext heq)
    simp only [Fin.val_zero] at this; omega
  have hb_side := (cyclePower_adj_of_lt h0ne_b).mp h0b
  simp only [Fin.val_zero, Nat.sub_zero] at hb_side
  have hfinish : ∀ ψ : cyclePower n k ≃g cyclePower n k,
      (∀ u v : Fin n, cycleReach (ψ u) (ψ v) = cycleReach u v) →
      ψ a = 0 → 1 ≤ (ψ b).val → (ψ b).val ≤ k →
      ∃ φ : cyclePower n k ≃g cyclePower n k,
        (∀ u v : Fin n, cycleReach (φ u) (φ v) = cycleReach u v) ∧
        φ a = ⟨0, by omega⟩ ∧ 1 ≤ (φ b).val ∧ (φ b).val ≤ k ∧
        k + 1 ≤ (φ c).val ∧ (φ c).val ≤ (φ b).val + k := by
    intro ψ hψ_reach hψa hsb1 hsb2
    have hψbc : (cyclePower n k).Adj (ψ b) (ψ c) := ψ.map_rel_iff.mpr hbc
    have hψ0c : ¬(cyclePower n k).Adj 0 (ψ c) := by
      rw [← hψa]; exact fun h ↦ hnac (ψ.map_rel_iff.mp h)
    have h0ne_c : (0 : Fin n) ≠ ψ c := by
      rw [← hψa]; exact ψ.injective.ne hac
    have hc_pos : 0 < (ψ c).val := by
      have : (0 : Fin n).val ≠ (ψ c).val := fun h ↦ h0ne_c (Fin.ext h)
      simp only [Fin.val_zero] at this; omega
    have hc_bounds : k + 1 ≤ (ψ c).val ∧ (ψ c).val ≤ n - k - 1 := by
      have h := (cyclePower_adj_of_lt hc_pos).not.mp hψ0c
      simp only [Fin.val_zero, Nat.sub_zero, not_or, not_le] at h
      omega
    have hbc_lt : (ψ b).val < (ψ c).val := by omega
    have hbc_adj := (cyclePower_adj_of_lt hbc_lt).mp hψbc
    have hbc_le : (ψ c).val ≤ (ψ b).val + k := by omega
    refine ⟨ψ, hψ_reach, ?_, hsb1, hsb2, hc_bounds.1, hbc_le⟩
    exact hψa
  rcases hb_side with hbL | hbR
  · exact hfinish τ hτ_reach hτa (by omega) hbL
  · let ρ := τ.trans (cyclePowerNegIso n k)
    have hρ_reach : ∀ u v : Fin n, cycleReach (ρ u) (ρ v) = cycleReach u v := fun u v ↦ by
      simp only [ρ, RelIso.trans_apply, cyclePowerNegIso_apply, cycleReach_neg, hτ_reach]
    have hρa : ρ a = 0 := by simp [ρ, hτa]
    have hρb_val : (ρ b).val = n - (τ b).val := by
      simp only [ρ, RelIso.trans_apply, cyclePowerNegIso_apply]
      rw [Fin.val_neg]
      simp [show (τ b) ≠ 0 from h0b.ne.symm]
    exact hfinish ρ hρ_reach hρa (by omega) (by omega)

/-- When `2 * k + 2 ≤ n`, every `P_2` in `C_n^k` is properly contained in an induced `P_3`,
so `C_n^k` has no `P_2` bicliques (and no `P_2` maximal stars). -/
theorem not_isBiclique_isInducedP2_cyclePower {n k : ℕ} (hn : 2 * k + 2 ≤ n)
    {B : Set (Fin n)} (h2 : IsInducedP2 (cyclePower n k) B) :
    ¬IsBiclique (cyclePower n k) B := by
  intro hB
  obtain ⟨u, v, huv, rfl⟩ := isInducedP2_iff.mp h2
  have : NeZero n := ⟨by omega⟩
  let τ := cyclePowerAddRightIso n k (-u)
  have hτu : τ u = 0 := by simp [τ]
  have h0v : (cyclePower n k).Adj 0 (τ v) := hτu ▸ τ.map_rel_iff.mpr huv
  have h0pos : 0 < (τ v).val := by
    have h := h0v.ne
    have : (0 : Fin n).val ≠ (τ v).val := fun heq ↦ h (Fin.ext heq)
    simp only [Fin.val_zero] at this; omega
  have hv_side := (cyclePower_adj_of_lt h0pos).mp h0v
  simp only [Fin.val_zero, Nat.sub_zero] at hv_side
  have hex : ∃ w : Fin n, IsInducedP3 (cyclePower n k) {u, v, w} := by
    rcases hv_side with hvL | hvR
    · let z : Fin n := ⟨k + 1, by omega⟩
      let w : Fin n := τ.symm z
      refine ⟨w, isInducedP3_iff.mpr ⟨u, v, w, huv, ?_, ?_, ?_, rfl⟩⟩
      · rw [← τ.map_rel_iff]; simp only [w, RelIso.apply_symm_apply]
        have hlt : (τ v).val < z.val := by dsimp [z]; omega
        rw [cyclePower_adj_of_lt hlt]; left; dsimp [z]; omega
      · intro heq; have h1 := congrArg τ heq
        simp only [w, hτu, RelIso.apply_symm_apply] at h1
        have := congrArg Fin.val h1; dsimp [z] at this; omega
      · intro hadj; have h1 := τ.map_rel_iff.mpr hadj
        simp only [w, hτu, RelIso.apply_symm_apply] at h1
        have hlt : (0 : Fin n).val < z.val := by dsimp [z]; omega
        have := (cyclePower_adj_of_lt hlt).mp h1
        dsimp [z] at this; omega
    · let z : Fin n := ⟨n - k - 1, by omega⟩
      let w : Fin n := τ.symm z
      refine ⟨w, isInducedP3_iff.mpr ⟨u, v, w, huv, ?_, ?_, ?_, rfl⟩⟩
      · rw [← τ.map_rel_iff]; simp only [w, RelIso.apply_symm_apply]
        have hlt : z.val < (τ v).val := by dsimp [z]; omega
        rw [SimpleGraph.adj_comm, cyclePower_adj_of_lt hlt]; left; dsimp [z]; omega
      · intro heq; have h1 := congrArg τ heq
        simp only [w, hτu, RelIso.apply_symm_apply] at h1
        have := congrArg Fin.val h1; dsimp [z] at this; omega
      · intro hadj; have h1 := τ.map_rel_iff.mpr hadj
        simp only [w, hτu, RelIso.apply_symm_apply] at h1
        have hlt : (0 : Fin n).val < z.val := by dsimp [z]; omega
        have := (cyclePower_adj_of_lt hlt).mp h1
        dsimp [z] at this; omega
  obtain ⟨w, hp3⟩ := hex
  have hsub : ({u, v} : Set (Fin n)) ⊆ {u, v, w} := by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto
  have hle := (isBiclique_iff.mp hB).le_of_ge hp3.isCompleteBipartiteSet hsub
  obtain ⟨a, b, c, hab, hbc, hac, hnac, hset⟩ := isInducedP3_iff.mp hp3
  have hwmem : w ∈ ({u, v} : Set (Fin n)) := hle (by simp)
  have h3card : ({u, v, w} : Finset (Fin n)).card ≤ 2 := by
    have hsubf : ({u, v, w} : Finset (Fin n)) ⊆ {u, v} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · simpa using hwmem
    exact (Finset.card_le_card hsubf).trans (Finset.card_le_two)
  have h3eq : ({a, b, c} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc.ne]
    · simp [hab.ne, hac]
  have hfeq : ({u, v, w} : Finset (Fin n)) = {a, b, c} := by
    ext x
    have := Set.ext_iff.mp hset x
    simpa using this
  rw [hfeq, h3eq] at h3card
  omega

/-- Every `P_2` in `C_n^k` (`2 * k + 2 ≤ n`) is contained in an induced `P_3`, hence no `P_2` is
a maximal star either. -/
theorem isMaximalStar_cyclePower_iff_isInducedP3 {n k : ℕ} (hn : 2 * k + 2 ≤ n)
    {S : Set (Fin n)} :
    IsMaximalStar (cyclePower n k) S ↔ IsInducedP3 (cyclePower n k) S := by
  constructor
  · intro hS
    rcases (cyclePower_clawFree n k).isInducedP2_or_isInducedP3_of_star
      (isMaximalStar_iff.mp hS).prop with h2 | h3
    · exfalso
      obtain ⟨u, v, huv, rfl⟩ := isInducedP2_iff.mp h2
      have : NeZero n := ⟨by omega⟩
      let τ := cyclePowerAddRightIso n k (-u)
      have hτu : τ u = 0 := by simp [τ]
      have h0v : (cyclePower n k).Adj 0 (τ v) := hτu ▸ τ.map_rel_iff.mpr huv
      have h0pos : 0 < (τ v).val := by
        have h := h0v.ne
        have : (0 : Fin n).val ≠ (τ v).val := fun heq ↦ h (Fin.ext heq)
        simp only [Fin.val_zero] at this; omega
      have hv_side := (cyclePower_adj_of_lt h0pos).mp h0v
      simp only [Fin.val_zero, Nat.sub_zero] at hv_side
      have hex : ∃ w : Fin n, IsInducedP3 (cyclePower n k) {u, v, w} := by
        rcases hv_side with hvL | hvR
        · let z : Fin n := ⟨k + 1, by omega⟩
          let w : Fin n := τ.symm z
          refine ⟨w, isInducedP3_iff.mpr ⟨u, v, w, huv, ?_, ?_, ?_, rfl⟩⟩
          · rw [← τ.map_rel_iff]; simp only [w, RelIso.apply_symm_apply]
            have hlt : (τ v).val < z.val := by dsimp [z]; omega
            rw [cyclePower_adj_of_lt hlt]; left; dsimp [z]; omega
          · intro heq; have h1 := congrArg τ heq
            simp only [w, hτu, RelIso.apply_symm_apply] at h1
            have := congrArg Fin.val h1; dsimp [z] at this; omega
          · intro hadj; have h1 := τ.map_rel_iff.mpr hadj
            simp only [w, hτu, RelIso.apply_symm_apply] at h1
            have hlt : (0 : Fin n).val < z.val := by dsimp [z]; omega
            have := (cyclePower_adj_of_lt hlt).mp h1
            dsimp [z] at this; omega
        · let z : Fin n := ⟨n - k - 1, by omega⟩
          let w : Fin n := τ.symm z
          refine ⟨w, isInducedP3_iff.mpr ⟨u, v, w, huv, ?_, ?_, ?_, rfl⟩⟩
          · rw [← τ.map_rel_iff]; simp only [w, RelIso.apply_symm_apply]
            have hlt : z.val < (τ v).val := by dsimp [z]; omega
            rw [SimpleGraph.adj_comm, cyclePower_adj_of_lt hlt]; left; dsimp [z]; omega
          · intro heq; have h1 := congrArg τ heq
            simp only [w, hτu, RelIso.apply_symm_apply] at h1
            have := congrArg Fin.val h1; dsimp [z] at this; omega
          · intro hadj; have h1 := τ.map_rel_iff.mpr hadj
            simp only [w, hτu, RelIso.apply_symm_apply] at h1
            have hlt : (0 : Fin n).val < z.val := by dsimp [z]; omega
            have := (cyclePower_adj_of_lt hlt).mp h1
            dsimp [z] at this; omega
      obtain ⟨w, hp3⟩ := hex
      have hsub : ({u, v} : Set (Fin n)) ⊆ {u, v, w} := by
        intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto
      have hle := (isMaximalStar_iff.mp hS).le_of_ge hp3.isInducedStarSet hsub
      obtain ⟨a, b, c, hab, hbc, hac, -, hset⟩ := isInducedP3_iff.mp hp3
      have hwmem : w ∈ ({u, v} : Set (Fin n)) := hle (by simp)
      have h3card : ({u, v, w} : Finset (Fin n)).card ≤ 2 := by
        have hsubf : ({u, v, w} : Finset (Fin n)) ⊆ {u, v} := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · simpa using hwmem
        exact (Finset.card_le_card hsubf).trans Finset.card_le_two
      have h3eq : ({a, b, c} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hbc.ne]
        · simp [hab.ne, hac]
      have hfeq : ({u, v, w} : Finset (Fin n)) = {a, b, c} := by
        ext x; have := Set.ext_iff.mp hset x; simpa using this
      rw [hfeq, h3eq] at h3card
      omega
    · exact h3
  · exact (cyclePower_clawFree n k).isMaximalStar_of_isInducedP3

/-- When `2 * k + 2 ≤ n ≤ 4 * k`, `C_n^k` contains an induced `C_4` biclique
`{v_0, v_{⌈n/4⌉}, v_{⌈n/2⌉}, v_{⌈3n/4⌉}}` (`main.tex:458-462`). -/
theorem exists_isInducedC4_cyclePower {n k : ℕ} (h1 : 2 * k + 2 ≤ n) (h2 : n ≤ 4 * k) :
    ∃ B : Set (Fin n), IsBiclique (cyclePower n k) B ∧ IsInducedC4 (cyclePower n k) B := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨(n + 3) / 4, by omega⟩
  let v2 : Fin n := ⟨(n + 1) / 2, by omega⟩
  let v3 : Fin n := ⟨(3 * n + 3) / 4, by omega⟩
  have hc4 : IsInducedC4 (cyclePower n k) {v0, v1, v2, v3} := by
    rw [isInducedC4_iff]
    refine ⟨v0, v1, v2, v3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · rw [cyclePower_adj_of_lt (by dsimp [v0, v1]; omega)]; left; dsimp [v0, v1]; omega
    · rw [cyclePower_adj_of_lt (by dsimp [v1, v2]; omega)]; left; dsimp [v1, v2]; omega
    · rw [cyclePower_adj_of_lt (by dsimp [v2, v3]; omega)]; left; dsimp [v2, v3]; omega
    · rw [SimpleGraph.adj_comm, cyclePower_adj_of_lt (by dsimp [v0, v3]; omega)]
      right; dsimp [v0, v3]; omega
    · intro h; have := congrArg Fin.val h; dsimp [v0, v2] at this; omega
    · rw [cyclePower_adj_of_lt (by dsimp [v0, v2]; omega)]
      dsimp [v0, v2]; omega
    · intro h; have := congrArg Fin.val h; dsimp [v1, v3] at this; omega
    · rw [cyclePower_adj_of_lt (by dsimp [v1, v3]; omega)]
      dsimp [v1, v3]; omega
  exact ⟨{v0, v1, v2, v3}, isBiclique_cyclePower_of_isInducedC4 hc4, hc4⟩

/-- When `4 * k + 1 ≤ n`, `C_n^k` has no induced `C_4` (`main.tex:464-469`). -/
theorem not_hasInducedCycle_four_cyclePower {n k : ℕ} (hn : 4 * k + 1 ≤ n) :
    ¬(cyclePower n k).HasInducedCycle 4 := by
  rw [hasInducedCycle_four_iff]
  rintro ⟨a, b, c, d, hab, hbc, hcd, hda, hac, hnac, hbd, hnbd⟩
  obtain ⟨φ, -, hφa, hsb1, hsb2, hrc1, hrc2⟩ :=
    exists_iso_P3_normal_form (by omega) hab hbc hac hnac
  have hda' : (cyclePower n k).Adj (φ d) ⟨0, by omega⟩ := hφa ▸ φ.map_rel_iff.mpr hda
  have hcd' : (cyclePower n k).Adj (φ c) (φ d) := φ.map_rel_iff.mpr hcd
  have hbd' : ¬(cyclePower n k).Adj (φ b) (φ d) := fun h ↦ hnbd (φ.map_rel_iff.mp h)
  have hd_pos : 0 < (φ d).val := by
    have h := hda'.ne
    have : (φ d).val ≠ 0 := fun heq ↦ h (Fin.ext heq)
    omega
  have hd_side := (cyclePower_adj_of_lt hd_pos).mp hda'.symm
  simp only [Nat.sub_zero] at hd_side
  rcases hd_side with hdL | hdR
  · exfalso
    have hne : φ b ≠ φ d := φ.injective.ne hbd
    apply hbd'
    rw [cyclePower_adj_iff, cycleReach_eq_min_nat]
    refine ⟨hne, ?_⟩
    split_ifs <;> rw [min_le_iff] <;> left <;> omega
  · have hlt : (φ c).val < (φ d).val := by omega
    have h := (cyclePower_adj_of_lt hlt).mp hcd'
    omega

/-- When `1 ≤ k` and `2 * k + 2 ≤ n ≤ 3 * k + 1`, every induced `P_3` in `C_n^k` is contained in
an induced `C_4`, so no `P_3` is a biclique (`main.tex:471-478`). -/
theorem not_isBiclique_isInducedP3_cyclePower_of_le {n k : ℕ} (hk : 1 ≤ k)
    (h1 : 2 * k + 2 ≤ n) (h2 : n ≤ 3 * k + 1) {B : Set (Fin n)}
    (h3 : IsInducedP3 (cyclePower n k) B) :
    ¬IsBiclique (cyclePower n k) B := by
  intro hB
  obtain ⟨a, b, c, hab, hbc, hac, hnac, rfl⟩ := isInducedP3_iff.mp h3
  obtain ⟨φ, -, hφa, hsb1, hsb2, hrc1, hrc2⟩ := exists_iso_P3_normal_form h1 hab hbc hac hnac
  let tval := max (n - k) ((φ b).val + k + 1)
  have ht_lt : tval < n := by dsimp [tval]; omega
  let z : Fin n := ⟨tval, ht_lt⟩
  let d : Fin n := φ.symm z
  have hc4 : IsInducedC4 (cyclePower n k) {a, b, c, d} := by
    rw [isInducedC4_iff]
    refine ⟨a, b, c, d, hab, hbc, ?_, ?_, hac, hnac, ?_, ?_, rfl⟩
    · rw [← φ.map_rel_iff]; simp only [d, RelIso.apply_symm_apply]
      have hlt : (φ c).val < z.val := by dsimp [z, tval]; omega
      rw [cyclePower_adj_of_lt hlt]; left; dsimp [z, tval]; omega
    · rw [← φ.map_rel_iff]; simp only [d, RelIso.apply_symm_apply, hφa]
      have hlt : 0 < z.val := by dsimp [z, tval]; omega
      rw [SimpleGraph.adj_comm, cyclePower_adj_of_lt hlt]; right; dsimp [z, tval]; omega
    · intro h; have h1' := congrArg φ h
      simp only [d, RelIso.apply_symm_apply] at h1'
      have := congrArg Fin.val h1'; dsimp [z, tval] at this; omega
    · intro h; have h1' := φ.map_rel_iff.mpr h
      simp only [d, RelIso.apply_symm_apply] at h1'
      have hlt : (φ b).val < z.val := by dsimp [z, tval]; omega
      have := (cyclePower_adj_of_lt hlt).mp h1'
      dsimp [z, tval] at this; omega
  have hsub : ({a, b, c} : Set (Fin n)) ⊆ {a, b, c, d} := by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto
  have hle := (isBiclique_iff.mp hB).le_of_ge hc4.isCompleteBipartiteSet hsub
  have hdmem : d ∈ ({a, b, c} : Set (Fin n)) := hle (by simp)
  rcases hdmem with hda | hdb | hdc
  · have h1' := congrArg φ hda
    simp only [d, RelIso.apply_symm_apply, hφa] at h1'
    have := congrArg Fin.val h1'; dsimp [z, tval] at this; omega
  · have h1' := congrArg φ hdb
    simp only [d, RelIso.apply_symm_apply] at h1'
    have := congrArg Fin.val h1'; dsimp [z, tval] at this; omega
  · have h1' := congrArg φ hdc
    simp only [d, RelIso.apply_symm_apply] at h1'
    have := congrArg Fin.val h1'; dsimp [z, tval] at this; omega

/-- When `1 ≤ k` and `3 * k + 2 ≤ n`, `{v_0, v_k, v_{k+1}}` is a `P_3` biclique of `C_n^k`
(`main.tex:480-483`). -/
theorem exists_isInducedP3_biclique_cyclePower {n k : ℕ} (hk : 1 ≤ k) (hn : 3 * k + 2 ≤ n) :
    ∃ B : Set (Fin n), IsBiclique (cyclePower n k) B ∧ IsInducedP3 (cyclePower n k) B := by
  let v0 : Fin n := ⟨0, by omega⟩
  let vk : Fin n := ⟨k, by omega⟩
  let vk1 : Fin n := ⟨k + 1, by omega⟩
  have h0k : (cyclePower n k).Adj v0 vk := by
    rw [cyclePower_adj_of_lt (by dsimp [v0, vk]; omega)]; left; dsimp [v0, vk]; omega
  have hkk1 : (cyclePower n k).Adj vk vk1 := by
    rw [cyclePower_adj_of_lt (by dsimp [vk, vk1]; omega)]; left; dsimp [vk, vk1]; omega
  have h0ne : v0 ≠ vk1 := by
    intro h; have := congrArg Fin.val h; dsimp [v0, vk1] at this; omega
  have h0nk1 : ¬(cyclePower n k).Adj v0 vk1 := by
    rw [cyclePower_adj_of_lt (by dsimp [v0, vk1]; omega)]; dsimp [v0, vk1]; omega
  have hp3 : IsInducedP3 (cyclePower n k) {v0, vk, vk1} :=
    isInducedP3_iff.mpr ⟨v0, vk, vk1, h0k, hkk1, h0ne, h0nk1, rfl⟩
  have hset : ({v0, vk, vk1} : Set (Fin n)) = {vk} ∪ {v0, vk1} := by
    ext x; simp [or_comm]
  have hbic : IsBiclique (cyclePower n k) {v0, vk, vk1} := by
    have hdisj : Disjoint ({vk} : Set (Fin n)) {v0, vk1} := by
      rw [Set.disjoint_singleton_left]
      rintro (h1 | h2)
      · exact h0k.ne h1.symm
      · exact hkk1.ne h2
    rw [hset, isBiclique_iff_no_extension ⟨vk, rfl⟩ ⟨v0, Or.inl rfl⟩ hdisj
      (by rintro _ rfl _ rfl; exact (cyclePower n k).loopless.irrefl _)
      (by rintro _ (rfl | rfl) _ (rfl | rfl)
          · exact (cyclePower n k).loopless.irrefl _
          · exact h0nk1
          · exact fun h ↦ h0nk1 h.symm
          · exact (cyclePower n k).loopless.irrefl _)
      (by rintro _ rfl _ (rfl | rfl)
          · exact h0k.symm
          · exact hkk1)]
    intro w hw
    have hw0 : w ≠ v0 := fun h ↦ hw (Or.inr (Or.inl h))
    have hwk : w ≠ vk := fun h ↦ hw (Or.inl h)
    have hwk1 : w ≠ vk1 := fun h ↦ hw (Or.inr (Or.inr h))
    have hw0v : 0 < w.val := by
      have : w.val ≠ 0 := fun h ↦ hw0 (Fin.ext h)
      omega
    have hwkv : w.val ≠ k := fun h ↦ hwk (Fin.ext h)
    have hwk1v : w.val ≠ k + 1 := fun h ↦ hwk1 (Fin.ext h)
    constructor
    · rintro ⟨hw_nk, hw_b⟩
      have hw_0 : (cyclePower n k).Adj w v0 := hw_b v0 (Or.inl rfl)
      have hw_k1 : (cyclePower n k).Adj w vk1 := hw_b vk1 (Or.inr rfl)
      have hside := (cyclePower_adj_of_lt hw0v).mp hw_0.symm
      dsimp only [v0] at hside
      rcases hside with hwL | hwR
      · apply hw_nk vk rfl
        rw [cyclePower_adj_iff, cycleReach_eq_min_nat]
        refine ⟨hwk, ?_⟩
        split_ifs <;> rw [min_le_iff] <;> left <;> dsimp [vk] <;> omega
      · have hlt : vk1.val < w.val := by dsimp [vk1]; omega
        have := (cyclePower_adj_of_lt hlt).mp hw_k1.symm
        dsimp [vk1] at this; omega
    · rintro ⟨hw_nb, hw_k⟩
      have hw_n0 : ¬(cyclePower n k).Adj w v0 := hw_nb v0 (Or.inl rfl)
      have hw_nk1 : ¬(cyclePower n k).Adj w vk1 := hw_nb vk1 (Or.inr rfl)
      have hw_adjk : (cyclePower n k).Adj w vk := hw_k vk rfl
      have h0n : k + 1 ≤ w.val ∧ w.val ≤ n - k - 1 := by
        have := (cyclePower_adj_of_lt hw0v).not.mp (fun h ↦ hw_n0 h.symm)
        dsimp only [v0] at this; simp only [not_or, not_le] at this; omega
      have hlt : vk1.val < w.val := by dsimp [vk1]; omega
      have hk1n := (cyclePower_adj_of_lt hlt).not.mp (fun h ↦ hw_nk1 h.symm)
      simp only [not_or, not_le] at hk1n
      have hlt' : vk.val < w.val := by dsimp [vk, vk1] at *; omega
      have hkadj := (cyclePower_adj_of_lt hlt').mp hw_adjk.symm
      dsimp [vk, vk1] at hk1n hkadj; omega
  exact ⟨{v0, vk, vk1}, hbic, hp3⟩

end CyclePowerHelpers

section Lemma4AndBounds

/-- **Lemma 4 (Case 1, `lem:powerofcyclesbicliques`, `main.tex:437-444`)**: When `n ≤ 2 * k + 1`,
the bicliques of `C_n^k` are precisely the `P_2` subgraphs. -/
theorem isBiclique_cyclePower_iff_le {n k : ℕ} (h : n ≤ 2 * k + 1) {B : Set (Fin n)} :
    IsBiclique (cyclePower n k) B ↔ IsInducedP2 (cyclePower n k) B := by
  rw [cyclePower_eq_top_of_le n k h]
  exact isBiclique_top_iff

/-- **Lemma 4 (Case 2, `lem:powerofcyclesbicliques`, `main.tex:437-444`)**: When `1 ≤ k` and
`2 * k + 2 ≤ n ≤ 3 * k + 1`, the bicliques of `C_n^k` are precisely the induced `C_4` subgraphs,
and at least one `C_4` biclique exists. -/
theorem isBiclique_cyclePower_iff_mid {n k : ℕ} (hk : 1 ≤ k) (h1 : 2 * k + 2 ≤ n)
    (h2 : n ≤ 3 * k + 1) {B : Set (Fin n)} :
    IsBiclique (cyclePower n k) B ↔ IsInducedC4 (cyclePower n k) B := by
  constructor
  · intro hB
    rcases isInducedP2_or_isInducedP3_or_isInducedC4_of_isBiclique_cyclePower hB with
      hP2 | hP3 | hC4
    · exact absurd hB (not_isBiclique_isInducedP2_cyclePower h1 hP2)
    · exact absurd hB (not_isBiclique_isInducedP3_cyclePower_of_le hk h1 h2 hP3)
    · exact hC4
  · exact isBiclique_cyclePower_of_isInducedC4

/-- **Lemma 4 (Case 3, `lem:powerofcyclesbicliques`, `main.tex:437-444`)**: When `1 ≤ k` and
`3 * k + 2 ≤ n ≤ 4 * k`, every biclique of `C_n^k` is a `P_3` or a `C_4`, and both a `P_3`
biclique and a `C_4` biclique exist. -/
theorem cyclePower_bicliques_three_four {n k : ℕ} (hk : 1 ≤ k) (h1 : 3 * k + 2 ≤ n)
    (h2 : n ≤ 4 * k) :
    (∀ B, IsBiclique (cyclePower n k) B →
      IsInducedP3 (cyclePower n k) B ∨ IsInducedC4 (cyclePower n k) B) ∧
    (∃ B, IsBiclique (cyclePower n k) B ∧ IsInducedP3 (cyclePower n k) B) ∧
    (∃ B, IsBiclique (cyclePower n k) B ∧ IsInducedC4 (cyclePower n k) B) := by
  refine ⟨fun B hB ↦ ?_, exists_isInducedP3_biclique_cyclePower hk h1,
    exists_isInducedC4_cyclePower (by omega) h2⟩
  rcases isInducedP2_or_isInducedP3_or_isInducedC4_of_isBiclique_cyclePower hB with
    hP2 | hP3 | hC4
  · exact absurd hB (not_isBiclique_isInducedP2_cyclePower (by omega) hP2)
  · exact Or.inl hP3
  · exact Or.inr hC4

/-- **Lemma 4 (Case 4, `lem:powerofcyclesbicliques`, `main.tex:437-444`)**: When `1 ≤ k` and
`4 * k + 1 ≤ n`, the bicliques of `C_n^k` are precisely the induced `P_3` subgraphs, and a `P_3`
biclique exists. -/
theorem isBiclique_cyclePower_iff_ge {n k : ℕ} (hk : 1 ≤ k) (hn : 4 * k + 1 ≤ n)
    {B : Set (Fin n)} :
    IsBiclique (cyclePower n k) B ↔ IsInducedP3 (cyclePower n k) B := by
  constructor
  · intro hB
    rcases isInducedP2_or_isInducedP3_or_isInducedC4_of_isBiclique_cyclePower hB with
      hP2 | hP3 | hC4
    · exact absurd hB (not_isBiclique_isInducedP2_cyclePower (by omega) hP2)
    · exact hP3
    · exact absurd (exists_isInducedC4_iff.mp ⟨B, hC4⟩)
        (not_hasInducedCycle_four_cyclePower hn)
  · intro hP3
    exact (cyclePower_clawFree n k).isBiclique_of_isInducedP3_of_not_hasInducedCycle_four
      (not_hasInducedCycle_four_cyclePower hn) hP3

/-- Extreme dense case (Section 5, `main.tex:578-579`): when `n ≤ 2 * k + 1`,
`κ_B(C_n^k) = n`. -/
theorem bicliqueChromaticNumber_cyclePower_of_le (n k : ℕ) (h : n ≤ 2 * k + 1) :
    bicliqueChromaticNumber (cyclePower n k) = n := by
  rw [cyclePower_eq_top_of_le n k h, bicliqueChromaticNumber_top_fin]

/-- **Theorem 7 (Division algorithm, `thm:division`, `main.tex:594-599`)**: Given natural numbers
`n` and `k` with `1 ≤ k` and `2 * k ≤ n`, there exist unique natural numbers `a` and `t` such
that `n = a * k + t`, `a ≥ 2` is even, and `0 ≤ t < 2 * k`. -/
theorem even_division_algorithm (n k : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ∃! p : ℕ × ℕ, n = p.1 * k + p.2 ∧ Even p.1 ∧ 2 ≤ p.1 ∧ p.2 < 2 * k := by
  let q := n / (2 * k)
  let t := n % (2 * k)
  refine ⟨(2 * q, t), ?_, ?_⟩
  · refine ⟨?_, ⟨q, by omega⟩, ?_, Nat.mod_lt n (by omega)⟩
    · have hdiv := Nat.div_add_mod n (2 * k)
      dsimp only [q, t]
      nlinarith
    · have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
  · rintro ⟨a, t'⟩ ⟨heq, ⟨r, hr⟩, -, ht'⟩
    have h2k : n = (2 * k) * r + t' := by nlinarith
    have hq_eq : r = q := by
      have h1 : n / (2 * k) = r := by
        rw [h2k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht', add_zero]
      exact h1.symm
    have ht_eq : t' = t := by
      have h1 : n % (2 * k) = t' := by
        rw [h2k, Nat.mul_add_mod, Nat.mod_eq_of_lt ht']
      exact h1.symm
    exact Prod.ext (by omega) ht_eq

/-- Explicit `3`-colouring of `C_n^k` for `n ≥ 2 * k + 2` (Lemma 8, `main.tex:614-640`):
with `a = 2 * (n / (2 * k))` (even, `≥ 2`) and `t = n % (2 * k) < 2 * k`:
* if `t ≤ k`: `a` alternating red/blue blocks of size `k`, followed by a green block of size `t`;
* if `k < t`: `a - 1` alternating red/blue blocks of size `k`, followed by a green block of size
  `k`, a blue block of size `k`, and a green block of size `t - k`. -/
def cyclePowerThreeColoring (n k : ℕ) (v : Fin n) : Fin 3 :=
  let a := 2 * (n / (2 * k))
  let t := n % (2 * k)
  let q := v.val / k
  if t ≤ k then
    if q < a then ⟨q % 2, by omega⟩ else ⟨2, by omega⟩
  else
    if q < a - 1 then ⟨q % 2, by omega⟩
    else if q = a - 1 then ⟨2, by omega⟩
    else if q = a then ⟨1, by omega⟩
    else ⟨2, by omega⟩

private lemma cyclePowerThreeColoring_val (n k : ℕ) (v : Fin n) :
    (cyclePowerThreeColoring n k v).val =
      let a := 2 * (n / (2 * k))
      let t := n % (2 * k)
      let q := v.val / k
      if t ≤ k then
        if q < a then q % 2 else 2
      else
        if q < a - 1 then q % 2
        else if q = a - 1 then 2
        else if q = a then 1
        else 2 := by
  dsimp only [cyclePowerThreeColoring]
  split_ifs <;> rfl

private lemma cyclePowerThreeColoring_div_eq_of_adj {n k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k + 2 ≤ n) {u v : Fin n} (hadj : (cyclePower n k).Adj u v)
    (hcol : cyclePowerThreeColoring n k u = cyclePowerThreeColoring n k v) :
    u.val / k = v.val / k := by
  set m := n / (2 * k)
  set a := 2 * m
  set t := n % (2 * k)
  have hm1 : 1 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have ha2 : 2 ≤ a := by omega
  have ht_lt : t < 2 * k := Nat.mod_lt n (by omega)
  have hdiv : n = k * a + t := by
    have := Nat.div_add_mod n (2 * k)
    dsimp only [a, m, t]; ring_nf at this ⊢; omega
  have hordered : ∀ x y : Fin n, x.val ≤ y.val →
      (y.val - x.val ≤ k ∨ n - (y.val - x.val) ≤ k) →
      cyclePowerThreeColoring n k x = cyclePowerThreeColoring n k y →
      x.val / k = y.val / k := by
    intro x y hxy hstep hxycol
    set qx := x.val / k
    set qy := y.val / k
    have hx_div : k * qx + x.val % k = x.val := Nat.div_add_mod x.val k
    have hy_div : k * qy + y.val % k = y.val := Nat.div_add_mod y.val k
    have hx_mod := Nat.mod_lt x.val (by omega : 0 < k)
    have hy_mod := Nat.mod_lt y.val (by omega : 0 < k)
    have ha_even : a % 2 = 0 := by dsimp only [a]; omega
    have hqy_le_a : t ≤ k → qy ≤ a := by
      intro htk
      by_contra hgt
      have hge : a + 1 ≤ qy := by omega
      have hmul := Nat.mul_le_mul_left k hge
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    have hqy_le_a1 : qy ≤ a + 1 := by
      by_contra hgt
      have hge : a + 2 ≤ qy := by omega
      have hmul := Nat.mul_le_mul_left k hge
      rw [Nat.mul_add] at hmul
      omega
    have hcv := congrArg Fin.val hxycol
    rw [cyclePowerThreeColoring_val, cyclePowerThreeColoring_val] at hcv
    dsimp only at hcv
    change (if t ≤ k then if qx < a then qx % 2 else 2
      else if qx < a - 1 then qx % 2 else if qx = a - 1 then 2
      else if qx = a then 1 else 2) =
      (if t ≤ k then if qy < a then qy % 2 else 2
      else if qy < a - 1 then qy % 2 else if qy = a - 1 then 2
      else if qy = a then 1 else 2) at hcv
    have hqx_le_qy : qx ≤ qy := Nat.div_le_div_right hxy
    rcases hstep with hfwd | hwrap
    · have hqy_le : qy ≤ qx + 1 := by
        by_contra hgt
        have hge : qx + 2 ≤ qy := by omega
        have hmul := Nat.mul_le_mul_left k hge
        rw [Nat.mul_add] at hmul
        omega
      by_cases htk : t ≤ k
      · have := hqy_le_a htk
        have hcv1 : (if qx < a then qx % 2 else 2) = (if qy < a then qy % 2 else 2) := by
          simpa [htk] using hcv
        split_ifs at hcv1 <;> omega
      · have hcv1 : (if qx < a - 1 then qx % 2 else if qx = a - 1 then 2
            else if qx = a then 1 else 2) =
          (if qy < a - 1 then qy % 2 else if qy = a - 1 then 2
            else if qy = a then 1 else 2) := by
          simpa [htk] using hcv
        split_ifs at hcv1 <;> omega
    · have hqx0 : qx = 0 := by
        by_contra hne
        have hge : 1 ≤ qx := Nat.pos_of_ne_zero hne
        have hmul := Nat.mul_le_mul_left k hge
        rw [Nat.mul_one] at hmul
        omega
      have hqy_hi : (t ≤ k ∧ a - 1 ≤ qy) ∨ (k < t ∧ a ≤ qy) := by
        by_cases htk : t ≤ k
        · left
          refine ⟨htk, ?_⟩
          by_contra hlt
          have hle : qy + 2 ≤ a := by omega
          have hmul := Nat.mul_le_mul_left k hle
          rw [Nat.mul_add] at hmul
          omega
        · right
          refine ⟨by omega, ?_⟩
          by_contra hlt
          have hle : qy + 1 ≤ a := by omega
          have hmul := Nat.mul_le_mul_left k hle
          rw [Nat.mul_add, Nat.mul_one] at hmul
          omega
      rcases hqy_hi with ⟨htk, hhi⟩ | ⟨htk, hhi⟩
      · have := hqy_le_a htk
        have hcv1 : (if qx < a then qx % 2 else 2) = (if qy < a then qy % 2 else 2) := by
          simpa [htk] using hcv
        split_ifs at hcv1 <;> omega
      · have hntk : ¬t ≤ k := by omega
        have hcv1 : (if qx < a - 1 then qx % 2 else if qx = a - 1 then 2
            else if qx = a then 1 else 2) =
          (if qy < a - 1 then qy % 2 else if qy = a - 1 then 2
            else if qy = a then 1 else 2) := by
          simpa [hntk] using hcv
        split_ifs at hcv1 <;> omega
  have hreach : cycleReach u v ≤ k := (cyclePower_adj_iff.mp hadj).2
  rw [cycleReach_eq_min_nat] at hreach
  split_ifs at hreach with hle
  · rw [min_le_iff] at hreach
    exact hordered u v hle hreach hcol
  · rw [min_le_iff] at hreach
    exact (hordered v u (by omega) hreach hcol.symm).symm

/-- **Lemma 8 (Explicit witness, `lem:3colouringnomonoP3`, `main.tex:614-640`)**: The
`3`-colouring `cyclePowerThreeColoring n k` of `C_n^k` (`1 ≤ k`, `2 * k + 2 ≤ n`) has no
monochromatic induced `P_3`. -/
theorem no_mono_P3_cyclePowerThreeColoring {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n)
    {S : Set (Fin n)} (hS : IsInducedP3 (cyclePower n k) S) :
    ∃ u ∈ S, ∃ v ∈ S, cyclePowerThreeColoring n k u ≠ cyclePowerThreeColoring n k v := by
  by_contra hmono
  push Not at hmono
  obtain ⟨u, v, w, huv, hvw, huw, hnuw, rfl⟩ := isInducedP3_iff.mp hS
  have hq1 := cyclePowerThreeColoring_div_eq_of_adj hk hn huv (hmono u (by simp) v (by simp))
  have hq2 := cyclePowerThreeColoring_div_eq_of_adj hk hn hvw (hmono v (by simp) w (by simp))
  have hquw : u.val / k = w.val / k := hq1.trans hq2
  have hu_div := Nat.div_add_mod u.val k
  have hw_div := Nat.div_add_mod w.val k
  have hu_mod := Nat.mod_lt u.val (by omega : 0 < k)
  have hw_mod := Nat.mod_lt w.val (by omega : 0 < k)
  apply hnuw
  rw [cyclePower_adj_iff, cycleReach_eq_min_nat]
  refine ⟨huw, ?_⟩
  rw [hquw] at hu_div
  split_ifs <;> rw [min_le_iff] <;> left <;> omega

/-- **Lemma 8 (`lem:3colouringnomonoP3`, `main.tex:614-618`)**: Any power of a cycle `C_n^k` with
`1 ≤ k` and `2 * k + 2 ≤ n` admits a `3`-colouring with no monochromatic induced `P_3`. -/
theorem exists_three_coloring_no_mono_P3_cyclePower (n k : ℕ) (hk : 1 ≤ k)
    (hn : 2 * k + 2 ≤ n) :
    ∃ π : Fin n → Fin 3,
      ∀ S : Set (Fin n), IsInducedP3 (cyclePower n k) S → ∃ u ∈ S, ∃ v ∈ S, π u ≠ π v :=
  ⟨cyclePowerThreeColoring n k, fun _ hS ↦ no_mono_P3_cyclePowerThreeColoring hk hn hS⟩

/-- Any vertex colouring of `C_n^k` (`n ≥ 2 * k + 2`) with no monochromatic induced `P_3` is both
a biclique-colouring and a star-colouring. -/
theorem isBicliqueColoring_cyclePower_of_no_mono_P3 {n k : ℕ} {α : Type*} (hn : 2 * k + 2 ≤ n)
    {π : Fin n → α}
    (hno : ∀ S : Set (Fin n), IsInducedP3 (cyclePower n k) S → ∃ u ∈ S, ∃ v ∈ S, π u ≠ π v) :
    IsBicliqueColoring (cyclePower n k) π := by
  rw [isBicliqueColoring_iff]
  intro B hB
  rcases isInducedP2_or_isInducedP3_or_isInducedC4_of_isBiclique_cyclePower hB with
    h2 | h3 | h4
  · exact absurd hB (not_isBiclique_isInducedP2_cyclePower hn h2)
  · exact hno B h3
  · obtain ⟨T, hTB, hT⟩ := h4.exists_subset_isInducedP3
    obtain ⟨u, hu, v, hv, hne⟩ := hno T hT
    exact ⟨u, hTB hu, v, hTB hv, hne⟩

/-- **Theorem 9 (`thm:bicliqueupperboundpowerofcycle`, `main.tex:642-646`)**: A power of a cycle
`C_n^k` with `1 ≤ k` and `2 * k + 2 ≤ n` has biclique-chromatic number at most `3`. -/
theorem bicliqueChromaticNumber_cyclePower_le_three (n k : ℕ) (hk : 1 ≤ k)
    (hn : 2 * k + 2 ≤ n) :
    bicliqueChromaticNumber (cyclePower n k) ≤ 3 := by
  rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, bicliqueChromaticNumber_le_iff,
    bicliqueColorable_iff]
  exact ⟨cyclePowerThreeColoring n k,
    isBicliqueColoring_cyclePower_of_no_mono_P3 hn
      (fun _ hS ↦ no_mono_P3_cyclePowerThreeColoring hk hn hS)⟩

/-- Any power of a cycle `C_n^k` with `1 ≤ k` and `2 * k + 2 ≤ n` also has star-chromatic number
at most `3`. -/
theorem starChromaticNumber_cyclePower_le_three (n k : ℕ) (hk : 1 ≤ k)
    (hn : 2 * k + 2 ≤ n) :
    starChromaticNumber (cyclePower n k) ≤ 3 := by
  rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, starChromaticNumber_le_iff, starColorable_iff]
  refine ⟨cyclePowerThreeColoring n k, isStarColoring_iff.mpr fun S hS ↦ ?_⟩
  exact no_mono_P3_cyclePowerThreeColoring hk hn
    ((isMaximalStar_cyclePower_iff_isInducedP3 hn).mp hS)

/-- Explicit `2`-biclique-colouring of `C_n^k` for `2 * k + 2 ≤ n ≤ 3 * k + 1`
(Theorem 10, `main.tex:709-712`): a monochromatic block of size `k` (colour `0`) followed by a
monochromatic block of size `n - k` (colour `1`). -/
def cyclePowerMidColoring (n k : ℕ) (v : Fin n) : Fin 2 :=
  if v.val < k then ⟨0, by omega⟩ else ⟨1, by omega⟩

/-- The `2`-colouring `cyclePowerMidColoring` is a valid biclique-colouring of `C_n^k` whenever
`1 ≤ k` and `2 * k + 2 ≤ n ≤ 3 * k + 1`. -/
theorem isBicliqueColoring_cyclePowerMidColoring {n k : ℕ} (hk : 1 ≤ k)
    (h1 : 2 * k + 2 ≤ n) (h2 : n ≤ 3 * k + 1) :
    IsBicliqueColoring (cyclePower n k) (cyclePowerMidColoring n k) := by
  rw [isBicliqueColoring_iff]
  intro B hB
  by_contra hmono
  push Not at hmono
  have hc4 := (isBiclique_cyclePower_iff_mid hk h1 h2).mp hB
  obtain ⟨a, b, c, d, hab, hbc, hcd, hda, hac, hnac, hbd, hnbd, rfl⟩ := isInducedC4_iff.mp hc4
  have hcol_ab : cyclePowerMidColoring n k a = cyclePowerMidColoring n k b :=
    hmono a (by simp) b (by simp)
  have hcol_ac : cyclePowerMidColoring n k a = cyclePowerMidColoring n k c :=
    hmono a (by simp) c (by simp)
  have hcol_ad : cyclePowerMidColoring n k a = cyclePowerMidColoring n k d :=
    hmono a (by simp) d (by simp)
  have hlt_or_ge : (a.val < k ∧ b.val < k ∧ c.val < k ∧ d.val < k) ∨
      (k ≤ a.val ∧ k ≤ b.val ∧ k ≤ c.val ∧ k ≤ d.val) := by
    have h1' := congrArg Fin.val hcol_ab
    have h2' := congrArg Fin.val hcol_ac
    have h3' := congrArg Fin.val hcol_ad
    dsimp only [cyclePowerMidColoring] at h1' h2' h3'
    split_ifs at h1' h2' h3' <;> omega
  rcases hlt_or_ge with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
  · apply hnac
    rw [cyclePower_adj_iff, cycleReach_eq_min_nat]
    refine ⟨hac, ?_⟩
    split_ifs <;> rw [min_le_iff] <;> left <;> omega
  · have hno_wrap : ∀ x y : Fin n, k ≤ x.val → k ≤ y.val →
        ((cyclePower n k).Adj x y ↔ x ≠ y ∧ Nat.dist x.val y.val ≤ k) := by
      intro x y hx hy
      rw [cyclePower_adj_iff, cycleReach_eq_min_nat, Nat.dist]
      refine and_congr_right fun _ ↦ ?_
      split_ifs <;> rw [min_le_iff] <;> omega
    have hab' := (hno_wrap a b ha hb).mp hab
    have hbc' := (hno_wrap b c hb hc).mp hbc
    have hcd' := (hno_wrap c d hc hd).mp hcd
    have hda' := (hno_wrap d a hd ha).mp hda
    have hnac' : k < Nat.dist a.val c.val := by
      by_contra hle; exact hnac ((hno_wrap a c ha hc).mpr ⟨hac, by omega⟩)
    have hnbd' : k < Nat.dist b.val d.val := by
      by_contra hle; exact hnbd ((hno_wrap b d hb hd).mpr ⟨hbd, by omega⟩)
    simp only [Nat.dist] at hab' hbc' hcd' hda' hnac' hnbd'
    omega

/-- **Theorem 10 (`thm:kappabpowerofcyclesecondinterval`, `main.tex:702-721`)**: A power of a cycle
`C_n^k` with `1 ≤ k` and `2 * k + 2 ≤ n ≤ 3 * k + 1` has biclique-chromatic number `2`. -/
theorem bicliqueChromaticNumber_cyclePower_mid (n k : ℕ) (hk : 1 ≤ k)
    (h1 : 2 * k + 2 ≤ n) (h2 : n ≤ 3 * k + 1) :
    bicliqueChromaticNumber (cyclePower n k) = 2 := by
  apply le_antisymm
  · rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, bicliqueChromaticNumber_le_iff,
      bicliqueColorable_iff]
    exact ⟨cyclePowerMidColoring n k, isBicliqueColoring_cyclePowerMidColoring hk h1 h2⟩
  · obtain ⟨B, hB, _⟩ := exists_isInducedC4_cyclePower h1 (by omega)
    exact two_le_bicliqueChromaticNumber_of_exists_isBiclique ⟨B, hB⟩

end Lemma4AndBounds

end Papers.arxiv_1203_2543
