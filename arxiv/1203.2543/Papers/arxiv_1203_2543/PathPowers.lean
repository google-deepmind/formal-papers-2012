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

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Bicliques and Biclique- and Star-Chromatic Numbers of Powers of Paths

This module formalizes the complete biclique classification, biclique-chromatic number, and
star-chromatic number of powers of paths $P_n^k$ from Macêdo Filho, Dantas, Machado, and de
Figueiredo (`arXiv:1203.2543`, `main.tex`):

* **Section 3** (`lem:powerofpathsbicliques`, `main.tex:407-435`): $P_n^k$ is
  $\{K_{1,3}, C_4\}$-free and its bicliques are precisely $P_2$ bicliques ($n \le k+1$),
  $P_2$ and $P_3$ bicliques ($k+2 \le n \le 2k$), and $P_3$ bicliques ($n \ge 2k+1$).
* **Section 4** (`thm:kappabpowerofpathfirstinterval`, `main.tex:504-530`;
  `thm:kappabpowerofpathsecondinterval`, `main.tex:532-552`; Abstract & Table 1):
  $\kappa_B(P_n^k) = n$ for $n \le k+1$, $\kappa_B(P_n^k) = 2k + 2 - n$ for $k+2 \le n \le 2k$,
  and $\kappa_B(P_n^k) = 2$ for $n \ge 2k+1$, with explicit computable optimal colourings.
* **Section 6** (`main.tex:1105-1108`): $\kappa_S(P_n^k) = \kappa_B(P_n^k)$ for every power of a
  path $P_n^k$.
-/

public section

namespace Papers.arxiv_1203_2543

open SimpleGraph

section PathPowerStructure

/-- `pathPower n 1` coincides with `SimpleGraph.pathGraph n`. -/
theorem pathPower_one_eq_pathGraph (n : ℕ) : pathPower n 1 = SimpleGraph.pathGraph n := by
  ext u v
  rw [pathPower_adj_iff, SimpleGraph.pathGraph_adj, Nat.dist]
  constructor
  · rintro ⟨hne, hle⟩
    have hval : u.val ≠ v.val := fun h ↦ hne (Fin.ext h)
    omega
  · rintro (h | h)
    · exact ⟨fun heq ↦ by omega, by omega⟩
    · exact ⟨fun heq ↦ by omega, by omega⟩

/-- When `n ≤ k + 1`, the power of a path `P_n^k` is the complete graph `⊤` on `Fin n`. -/
theorem pathPower_eq_top_of_le (n k : ℕ) (h : n ≤ k + 1) : pathPower n k = ⊤ := by
  ext u v
  rw [pathPower_adj_iff, top_adj, Nat.dist]
  refine ⟨fun h' ↦ h'.1, fun hne ↦ ⟨hne, ?_⟩⟩
  omega

/-- Every power of a path `P_n^k` is `K_{1,3}`-free (claw-free). -/
theorem pathPower_clawFree (n k : ℕ) : IsClawFree (pathPower n k) := by
  rw [isClawFree_iff]
  intro c x y z hcx hcy hcz hxy hyz hxz
  rw [pathPower_adj_iff, Nat.dist] at hcx hcy hcz
  have hxy' : x.val ≠ y.val := fun h ↦ hxy (Fin.ext h)
  have hyz' : y.val ≠ z.val := fun h ↦ hyz (Fin.ext h)
  have hxz' : x.val ≠ z.val := fun h ↦ hxz (Fin.ext h)
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hnxy, hnyz, hnxz⟩
  rw [pathPower_adj_iff, Nat.dist] at hnxy hnyz hnxz
  have dxy : k < (x.val - y.val) + (y.val - x.val) := by
    by_contra hle; exact hnxy ⟨hxy, by omega⟩
  have dyz : k < (y.val - z.val) + (z.val - y.val) := by
    by_contra hle; exact hnyz ⟨hyz, by omega⟩
  have dxz : k < (x.val - z.val) + (z.val - x.val) := by
    by_contra hle; exact hnxz ⟨hxz, by omega⟩
  omega

/-- Every power of a path `P_n^k` is induced-`C_4`-free. -/
theorem pathPower_not_hasInducedCycle_four (n k : ℕ) :
    ¬(pathPower n k).HasInducedCycle 4 := by
  rw [hasInducedCycle_four_iff]
  rintro ⟨a, b, c, d, hab, hbc, hcd, hda, hac, hnac, hbd, hnbd⟩
  rw [pathPower_adj_iff, Nat.dist] at hab hbc hcd hda hnac hnbd
  have h1 : k < (a.val - c.val) + (c.val - a.val) := by
    by_contra h; exact hnac ⟨hac, by omega⟩
  have h2 : k < (b.val - d.val) + (d.val - b.val) := by
    by_contra h; exact hnbd ⟨hbd, by omega⟩
  omega

/-- Every biclique of a power of a path `P_n^k` is either a `P_2` or a `P_3`. -/
theorem isInducedP2_or_isInducedP3_of_isBiclique_pathPower {n k : ℕ} {B : Set (Fin n)}
    (hB : IsBiclique (pathPower n k) B) :
    IsInducedP2 (pathPower n k) B ∨ IsInducedP3 (pathPower n k) B := by
  rcases (pathPower_clawFree n k).isInducedP2_or_isInducedP3_or_isInducedC4
    ((isBiclique_iff.mp hB).prop) with h2 | h3 | h4
  · exact Or.inl h2
  · exact Or.inr h3
  · exfalso
    exact pathPower_not_hasInducedCycle_four n k (exists_isInducedC4_iff.mp ⟨B, h4⟩)

/-- Every induced `P_3` in `pathPower n k` is a biclique. -/
theorem isBiclique_pathPower_of_isInducedP3 {n k : ℕ} {S : Set (Fin n)}
    (hS : IsInducedP3 (pathPower n k) S) :
    IsBiclique (pathPower n k) S :=
  (pathPower_clawFree n k).isBiclique_of_isInducedP3_of_not_hasInducedCycle_four
    (pathPower_not_hasInducedCycle_four n k) hS

/-- In `pathPower n k`, every vertex `v_i` with `n - 1 - k ≤ i ≤ k` is universal. -/
theorem isUniversal_pathPower_of_mem_mid {n k : ℕ}
    {v : Fin n} (hv1 : n - 1 - k ≤ v.val) (hv2 : v.val ≤ k) :
    (pathPower n k).IsUniversal v := by
  intro w hne
  rw [pathPower_adj_iff, Nat.dist]
  exact ⟨hne, by omega⟩

/-- **Lemma 3 (Case 1, `lem:powerofpathsbicliques`, `main.tex:407-413`)**: When `n ≤ k + 1`,
the bicliques of `P_n^k` are precisely all `P_2` subgraphs. -/
theorem isBiclique_pathPower_iff_le {n k : ℕ} (h : n ≤ k + 1) {B : Set (Fin n)} :
    IsBiclique (pathPower n k) B ↔ IsInducedP2 (pathPower n k) B := by
  rw [pathPower_eq_top_of_le n k h]
  exact isBiclique_top_iff

/-- Existence witness for Lemma 3 (Case 1): when `2 ≤ n ≤ k + 1`, `P_n^k` has a `P_2` biclique. -/
theorem exists_isInducedP2_biclique_pathPower_of_le {n k : ℕ} (hn : 2 ≤ n) (h : n ≤ k + 1) :
    ∃ B : Set (Fin n), IsBiclique (pathPower n k) B ∧ IsInducedP2 (pathPower n k) B := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  have h01 : (pathPower n k).Adj v0 v1 := by
    rw [pathPower_eq_top_of_le n k h, top_adj]
    intro heq
    have := congrArg Fin.val heq
    dsimp [v0, v1] at this
    omega
  have hp2 : IsInducedP2 (pathPower n k) {v0, v1} := isInducedP2_iff.mpr ⟨v0, v1, h01, rfl⟩
  exact ⟨{v0, v1}, (isBiclique_pathPower_iff_le h).mpr hp2, hp2⟩

/-- **Lemma 3 (Case 2, `lem:powerofpathsbicliques`, `main.tex:407-413`)**: When
`k + 2 ≤ n ≤ 2 * k`, every biclique of `P_n^k` is a `P_2` or a `P_3`, and both a `P_2` biclique
and a `P_3` biclique exist. -/
theorem pathPower_bicliques_mid {n k : ℕ} (h1 : k + 2 ≤ n) (h2 : n ≤ 2 * k) :
    (∀ B, IsBiclique (pathPower n k) B →
      IsInducedP2 (pathPower n k) B ∨ IsInducedP3 (pathPower n k) B) ∧
    (∃ B, IsBiclique (pathPower n k) B ∧ IsInducedP2 (pathPower n k) B) ∧
    (∃ B, IsBiclique (pathPower n k) B ∧ IsInducedP3 (pathPower n k) B) := by
  refine ⟨fun _ hB ↦ isInducedP2_or_isInducedP3_of_isBiclique_pathPower hB, ?_, ?_⟩
  · let u : Fin n := ⟨n - 1 - k, by omega⟩
    let v : Fin n := ⟨k, by omega⟩
    have huv : u ≠ v := by
      intro heq
      have := congrArg Fin.val heq
      dsimp [u, v] at this
      omega
    have hu : (pathPower n k).IsUniversal u :=
      isUniversal_pathPower_of_mem_mid (by dsimp [u]; omega) (by dsimp [u]; omega)
    have hv : (pathPower n k).IsUniversal v :=
      isUniversal_pathPower_of_mem_mid (by dsimp [v]; omega) (by dsimp [v]; omega)
    exact ⟨{u, v}, isBiclique_pair_of_isUniversal huv hu hv,
      isInducedP2_iff.mpr ⟨u, v, hu huv, rfl⟩⟩
  · let v0 : Fin n := ⟨0, by omega⟩
    let vk : Fin n := ⟨k, by omega⟩
    let vk1 : Fin n := ⟨k + 1, by omega⟩
    have hp3 : IsInducedP3 (pathPower n k) {v0, vk, vk1} := by
      rw [isInducedP3_iff]
      refine ⟨v0, vk, vk1, ?_, ?_, ?_, ?_, rfl⟩
      · rw [pathPower_adj_iff, Nat.dist]
        exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [v0, vk] at this; omega,
          by dsimp [v0, vk]; omega⟩
      · rw [pathPower_adj_iff, Nat.dist]
        exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [vk, vk1] at this; omega,
          by dsimp [vk, vk1]; omega⟩
      · intro h; have := congrArg Fin.val h; dsimp [v0, vk1] at this; omega
      · rw [pathPower_adj_iff, Nat.dist]
        rintro ⟨_, hle⟩; dsimp [v0, vk1] at hle; omega
    exact ⟨{v0, vk, vk1}, isBiclique_pathPower_of_isInducedP3 hp3, hp3⟩

/-- **Lemma 3 (Case 3, `lem:powerofpathsbicliques`, `main.tex:407-413`)**: When `1 ≤ k` and
`2 * k + 1 ≤ n`, the bicliques of `P_n^k` are precisely the induced `P_3` subgraphs, and a `P_3`
biclique exists. -/
theorem isBiclique_pathPower_iff_ge {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n)
    {B : Set (Fin n)} :
    IsBiclique (pathPower n k) B ↔ IsInducedP3 (pathPower n k) B := by
  constructor
  · intro hB
    rcases isInducedP2_or_isInducedP3_of_isBiclique_pathPower hB with h2 | h3
    · exfalso
      obtain ⟨u, v, huv, rfl⟩ := isInducedP2_iff.mp h2
      have hne := huv.ne
      rw [pathPower_adj_iff, Nat.dist] at huv
      have hordered : ∀ a b : Fin n, IsBiclique (pathPower n k) {a, b} →
          a ≠ b ∧ (a.val - b.val) + (b.val - a.val) ≤ k → a.val < b.val → False := by
        intro a b hBab hab hlt
        by_cases hbk : b.val ≤ k
        · let w : Fin n := ⟨b.val + k, by omega⟩
          have hp3 : IsInducedP3 (pathPower n k) {a, b, w} := by
            rw [isInducedP3_iff]
            refine ⟨a, b, w, ?_, ?_, ?_, ?_, rfl⟩
            · rw [pathPower_adj_iff, Nat.dist]; exact hab
            · rw [pathPower_adj_iff, Nat.dist]
              exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [w] at this; omega,
                by dsimp [w]; omega⟩
            · intro h; have := congrArg Fin.val h; dsimp [w] at this; omega
            · rw [pathPower_adj_iff, Nat.dist]
              rintro ⟨_, hle⟩; dsimp [w] at hle; omega
          have hsub : ({a, b} : Set (Fin n)) ⊆ {a, b, w} := by
            intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto
          have hle := (isBiclique_iff.mp hBab).le_of_ge hp3.isCompleteBipartiteSet hsub
          have hwmem : w ∈ ({a, b} : Set (Fin n)) := hle (by simp)
          rcases hwmem with hwa | hwb
          · have := congrArg Fin.val hwa; dsimp [w] at this; omega
          · have := congrArg Fin.val hwb; dsimp [w] at this; omega
        · let w : Fin n := ⟨b.val - (k + 1), by omega⟩
          have hp3 : IsInducedP3 (pathPower n k) {w, a, b} := by
            rw [isInducedP3_iff]
            refine ⟨w, a, b, ?_, ?_, ?_, ?_, rfl⟩
            · rw [pathPower_adj_iff, Nat.dist]
              exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [w] at this; omega,
                by dsimp [w]; omega⟩
            · rw [pathPower_adj_iff, Nat.dist]; exact hab
            · intro h; have := congrArg Fin.val h; dsimp [w] at this; omega
            · rw [pathPower_adj_iff, Nat.dist]
              rintro ⟨_, hle⟩; dsimp [w] at hle; omega
          have hsub : ({a, b} : Set (Fin n)) ⊆ {w, a, b} := by
            intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto
          have hle := (isBiclique_iff.mp hBab).le_of_ge hp3.isCompleteBipartiteSet hsub
          have hwmem : w ∈ ({a, b} : Set (Fin n)) := hle (by simp)
          rcases hwmem with hwa | hwb
          · have := congrArg Fin.val hwa; dsimp [w] at this; omega
          · have := congrArg Fin.val hwb; dsimp [w] at this; omega
      rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
      · exact hordered u v hB huv hlt
      · have hB' : IsBiclique (pathPower n k) {v, u} := by
          rwa [Set.pair_comm v u]
        exact hordered v u hB' ⟨hne.symm, by omega⟩ hgt
    · exact h3
  · exact isBiclique_pathPower_of_isInducedP3

/-- Existence witness for Lemma 3 (Case 3): when `1 ≤ k` and `2 * k + 1 ≤ n`, `P_n^k` has a
`P_3` biclique. -/
theorem exists_isInducedP3_biclique_pathPower_of_ge {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    ∃ B : Set (Fin n), IsBiclique (pathPower n k) B ∧ IsInducedP3 (pathPower n k) B := by
  let v0 : Fin n := ⟨0, by omega⟩
  let vk : Fin n := ⟨k, by omega⟩
  let vk1 : Fin n := ⟨k + 1, by omega⟩
  have hp3 : IsInducedP3 (pathPower n k) {v0, vk, vk1} := by
    rw [isInducedP3_iff]
    refine ⟨v0, vk, vk1, ?_, ?_, ?_, ?_, rfl⟩
    · rw [pathPower_adj_iff, Nat.dist]
      exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [v0, vk] at this; omega,
        by dsimp [v0, vk]; omega⟩
    · rw [pathPower_adj_iff, Nat.dist]
      exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [vk, vk1] at this; omega,
        by dsimp [vk, vk1]; omega⟩
    · intro h; have := congrArg Fin.val h; dsimp [v0, vk1] at this; omega
    · rw [pathPower_adj_iff, Nat.dist]
      rintro ⟨_, hle⟩; dsimp [v0, vk1] at hle; omega
  exact ⟨{v0, vk, vk1}, (isBiclique_pathPower_iff_ge hk hn).mpr hp3, hp3⟩

end PathPowerStructure

section PathPowerChromaticNumber

/-- Extreme dense case (Section 4, `main.tex:489-491`): when `n ≤ k + 1`,
`κ_B(P_n^k) = n`. -/
theorem bicliqueChromaticNumber_pathPower_of_le (n k : ℕ) (h : n ≤ k + 1) :
    bicliqueChromaticNumber (pathPower n k) = n := by
  rw [pathPower_eq_top_of_le n k h, bicliqueChromaticNumber_top_fin]

/-- Explicit `(2 * k + 2 - n)`-biclique-colouring of `P_n^k` for `k + 2 ≤ n ≤ 2 * k`
(Theorem 5, `main.tex:517-520`): vertices before `n - k` receive colour `0`, vertices from `k`
onward receive colour `1`, and the middle vertices `n - k, ..., k - 1` receive pairwise distinct
colours `2, ..., 2k + 1 - n`. -/
def pathPowerMidColoring (n k : ℕ) (h1 : k + 2 ≤ n) (h2 : n ≤ 2 * k) (v : Fin n) :
    Fin (2 * k + 2 - n) :=
  if _ : v.val < n - k then ⟨0, by omega⟩
  else if _ : k ≤ v.val then ⟨1, by omega⟩
  else ⟨v.val - (n - k) + 2, by omega⟩

/-- The explicit colouring `pathPowerMidColoring` is a valid biclique-colouring of `P_n^k`
whenever `k + 2 ≤ n ≤ 2 * k`. -/
theorem isBicliqueColoring_pathPowerMidColoring {n k : ℕ} (h1 : k + 2 ≤ n) (h2 : n ≤ 2 * k) :
    IsBicliqueColoring (pathPower n k) (pathPowerMidColoring n k h1 h2) := by
  rw [isBicliqueColoring_iff]
  intro B hB
  by_contra hmono
  push Not at hmono
  rcases isInducedP2_or_isInducedP3_of_isBiclique_pathPower hB with h2p | h3p
  · obtain ⟨u, v, huv, rfl⟩ := isInducedP2_iff.mp h2p
    have hpi : pathPowerMidColoring n k h1 h2 u = pathPowerMidColoring n k h1 h2 v :=
      hmono u (by simp) v (by simp)
    have hne : u ≠ v := huv.ne
    rw [pathPower_adj_iff, Nat.dist] at huv
    have hordered : ∀ a b : Fin n, IsBiclique (pathPower n k) {a, b} →
        a ≠ b ∧ (a.val - b.val) + (b.val - a.val) ≤ k →
        pathPowerMidColoring n k h1 h2 a = pathPowerMidColoring n k h1 h2 b →
        a.val < b.val → False := by
      intro a b hBab hab hpi_ab hlt
      have hv_case : b.val < n - k ∨ k ≤ a.val := by
        dsimp only [pathPowerMidColoring] at hpi_ab
        have hval := congrArg Fin.val hpi_ab
        split_ifs at hval <;> dsimp only at hval <;> omega
      rcases hv_case with hleft | hright
      · let w : Fin n := ⟨b.val + k, by omega⟩
        have hp3 : IsInducedP3 (pathPower n k) {a, b, w} := by
          rw [isInducedP3_iff]
          refine ⟨a, b, w, ?_, ?_, ?_, ?_, rfl⟩
          · rw [pathPower_adj_iff, Nat.dist]; exact hab
          · rw [pathPower_adj_iff, Nat.dist]
            exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [w] at this; omega,
              by dsimp [w]; omega⟩
          · intro h; have := congrArg Fin.val h; dsimp [w] at this; omega
          · rw [pathPower_adj_iff, Nat.dist]
            rintro ⟨_, hle⟩; dsimp [w] at hle; omega
        have hsub : ({a, b} : Set (Fin n)) ⊆ {a, b, w} := by
          intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto
        have hle := (isBiclique_iff.mp hBab).le_of_ge hp3.isCompleteBipartiteSet hsub
        have hwmem : w ∈ ({a, b} : Set (Fin n)) := hle (by simp)
        rcases hwmem with hwa | hwb
        · have := congrArg Fin.val hwa; dsimp [w] at this; omega
        · have := congrArg Fin.val hwb; dsimp [w] at this; omega
      · let w : Fin n := ⟨a.val - k, by omega⟩
        have hp3 : IsInducedP3 (pathPower n k) {w, a, b} := by
          rw [isInducedP3_iff]
          refine ⟨w, a, b, ?_, ?_, ?_, ?_, rfl⟩
          · rw [pathPower_adj_iff, Nat.dist]
            exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [w] at this; omega,
              by dsimp [w]; omega⟩
          · rw [pathPower_adj_iff, Nat.dist]; exact hab
          · intro h; have := congrArg Fin.val h; dsimp [w] at this; omega
          · rw [pathPower_adj_iff, Nat.dist]
            rintro ⟨_, hle⟩; dsimp [w] at hle; omega
        have hsub : ({a, b} : Set (Fin n)) ⊆ {w, a, b} := by
          intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto
        have hle := (isBiclique_iff.mp hBab).le_of_ge hp3.isCompleteBipartiteSet hsub
        have hwmem : w ∈ ({a, b} : Set (Fin n)) := hle (by simp)
        rcases hwmem with hwa | hwb
        · have := congrArg Fin.val hwa; dsimp [w] at this; omega
        · have := congrArg Fin.val hwb; dsimp [w] at this; omega
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · exact hordered u v hB huv hpi hlt
    · have hB' : IsBiclique (pathPower n k) {v, u} := by rwa [Set.pair_comm v u]
      exact hordered v u hB' ⟨hne.symm, by omega⟩ hpi.symm hgt
  · obtain ⟨a, b, c, -, -, hac, hnac, rfl⟩ := isInducedP3_iff.mp h3p
    have hpi : pathPowerMidColoring n k h1 h2 a = pathPowerMidColoring n k h1 h2 c :=
      hmono a (by simp) c (by simp)
    have hval := congrArg Fin.val hpi
    dsimp only [pathPowerMidColoring] at hval
    have hac_val : a.val ≠ c.val := fun h ↦ hac (Fin.ext h)
    apply hnac
    rw [pathPower_adj_iff, Nat.dist]
    refine ⟨hac, ?_⟩
    split_ifs at hval <;> dsimp only at hval <;> omega

/-- **Theorem 5 (`thm:kappabpowerofpathfirstinterval`, `main.tex:504-530`)**: A power of a path
`P_n^k` with `k + 2 ≤ n ≤ 2 * k` has biclique-chromatic number `2 * k + 2 - n`. -/
theorem bicliqueChromaticNumber_pathPower_mid (n k : ℕ) (h1 : k + 2 ≤ n) (h2 : n ≤ 2 * k) :
    bicliqueChromaticNumber (pathPower n k) = (2 * k + 2 - n : ℕ) := by
  apply le_antisymm
  · rw [bicliqueChromaticNumber_le_iff, bicliqueColorable_iff]
    exact ⟨pathPowerMidColoring n k h1 h2, isBicliqueColoring_pathPowerMidColoring h1 h2⟩
  · let U : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ n - 1 - k ≤ v.val ∧ v.val ≤ k
    have hUuniv : ∀ u ∈ U, (pathPower n k).IsUniversal u := by
      intro u hu
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact isUniversal_pathPower_of_mem_mid hu.1 hu.2
    have hcard : U.card = 2 * k + 2 - n := by
      have hbij : U.card = (Finset.Icc (n - 1 - k) k).card := by
        refine Finset.card_bij (fun v _ ↦ v.val) ?_ ?_ ?_
        · intro v hv
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          simp only [Finset.mem_Icc]
          exact hv
        · intro u _ v _ h; exact Fin.ext h
        · intro m hm
          simp only [Finset.mem_Icc] at hm
          refine ⟨⟨m, by omega⟩, ?_, rfl⟩
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hm
      rw [hbij, Nat.card_Icc]
      omega
    rw [← hcard]
    exact card_le_bicliqueChromaticNumber_of_universal U hUuniv

/-- Explicit `2`-biclique-colouring of `P_n^k` for `n ≥ 2 * k + 1`
(Theorem 6, `main.tex:538-546`): alternating monochromatic blocks of size `k`. -/
def pathPowerSparseColoring (n k : ℕ) (v : Fin n) : Fin 2 :=
  ⟨(v.val / k) % 2, Nat.mod_lt _ (by omega)⟩

/-- The alternating block colouring `pathPowerSparseColoring` is a `2`-biclique-colouring of
`P_n^k` for `1 ≤ k` and `2 * k + 1 ≤ n`. -/
theorem isBicliqueColoring_pathPowerSparseColoring {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    IsBicliqueColoring (pathPower n k) (pathPowerSparseColoring n k) := by
  rw [isBicliqueColoring_iff]
  intro B hB
  by_contra hmono
  push Not at hmono
  have hp3 := (isBiclique_pathPower_iff_ge hk hn).mp hB
  obtain ⟨a, b, c, hab, hbc, hac, hnac, rfl⟩ := isInducedP3_iff.mp hp3
  have hba : (pathPowerSparseColoring n k a).val = (pathPowerSparseColoring n k b).val :=
    congrArg Fin.val (hmono a (by simp) b (by simp))
  have hbc_c : (pathPowerSparseColoring n k b).val = (pathPowerSparseColoring n k c).val :=
    congrArg Fin.val (hmono b (by simp) c (by simp))
  dsimp only [pathPowerSparseColoring] at hba hbc_c
  rw [pathPower_adj_iff, Nat.dist] at hab hbc hnac
  have hq_eq : ∀ {x y : ℕ}, (x / k) % 2 = (y / k) % 2 →
      (x - y) + (y - x) ≤ k → x / k = y / k := by
    intro x y hmod hdist
    have hx1 := Nat.div_add_mod x k
    have hy1 := Nat.div_add_mod y k
    have hxm := Nat.mod_lt x (by omega : 0 < k)
    have hym := Nat.mod_lt y (by omega : 0 < k)
    have h1 : x / k ≤ y / k + 1 := by
      by_contra hgt
      have hge : y / k + 2 ≤ x / k := by omega
      have hmul : k * (y / k + 2) ≤ k * (x / k) := Nat.mul_le_mul_left k hge
      rw [Nat.mul_add] at hmul
      omega
    have h2 : y / k ≤ x / k + 1 := by
      by_contra hgt
      have hge : x / k + 2 ≤ y / k := by omega
      have hmul : k * (x / k + 2) ≤ k * (y / k) := Nat.mul_le_mul_left k hge
      rw [Nat.mul_add] at hmul
      omega
    omega
  have hqab : a.val / k = b.val / k := hq_eq hba hab.2
  have hqbc : b.val / k = c.val / k := hq_eq hbc_c hbc.2
  have hqac : a.val / k = c.val / k := hqab.trans hqbc
  have ha1 := Nat.div_add_mod a.val k
  have hc1 := Nat.div_add_mod c.val k
  have ham := Nat.mod_lt a.val (by omega : 0 < k)
  have hcm := Nat.mod_lt c.val (by omega : 0 < k)
  apply hnac
  refine ⟨hac, ?_⟩
  rw [hqac] at ha1
  omega

/-- **Theorem 6 (`thm:kappabpowerofpathsecondinterval`, `main.tex:532-552`)**: A power of a path
`P_n^k` with `1 ≤ k` and `2 * k + 1 ≤ n` has biclique-chromatic number `2`. -/
theorem bicliqueChromaticNumber_pathPower_ge (n k : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    bicliqueChromaticNumber (pathPower n k) = 2 := by
  apply le_antisymm
  · rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, bicliqueChromaticNumber_le_iff,
      bicliqueColorable_iff]
    exact ⟨pathPowerSparseColoring n k, isBicliqueColoring_pathPowerSparseColoring hk hn⟩
  · obtain ⟨B, hB, _⟩ := exists_isInducedP3_biclique_pathPower_of_ge hk hn
    exact two_le_bicliqueChromaticNumber_of_exists_isBiclique ⟨B, hB⟩

/-- Unified formula for the biclique-chromatic number of a power of a path `P_n^k`
(Abstract `main.tex:61-63` and Table 1 `main.tex:1125-1129`):
`κ_B(P_n^k) = max (2k + 2 - n) 2` if `n ≥ k + 1`, and `n` otherwise. -/
theorem bicliqueChromaticNumber_pathPower (n k : ℕ) (hk : 1 ≤ k) :
    bicliqueChromaticNumber (pathPower n k) =
      if k + 1 ≤ n then ((max (2 * k + 2 - n) 2 : ℕ) : ℕ∞) else (n : ℕ∞) := by
  split_ifs with h
  · by_cases h1 : n = k + 1
    · subst h1
      rw [bicliqueChromaticNumber_pathPower_of_le (k + 1) k le_rfl]
      congr 1
      omega
    · by_cases h2 : n ≤ 2 * k
      · rw [bicliqueChromaticNumber_pathPower_mid n k (by omega) h2]
        congr 1
        omega
      · rw [bicliqueChromaticNumber_pathPower_ge n k hk (by omega)]
        have hmax : max (2 * k + 2 - n) 2 = 2 := by omega
        rw [hmax]
        rfl
  · exact bicliqueChromaticNumber_pathPower_of_le n k (by omega)

/-- **Section 6 Theorem (`main.tex:1105-1108`)**: For any power of a path `P_n^k`, the
star-chromatic number equals the biclique-chromatic number. -/
theorem starChromaticNumber_pathPower_eq_bicliqueChromaticNumber (n k : ℕ) :
    starChromaticNumber (pathPower n k) = bicliqueChromaticNumber (pathPower n k) :=
  starChromaticNumber_eq_bicliqueChromaticNumber_of_not_hasInducedCycle_four
    (pathPower_not_hasInducedCycle_four n k)

end PathPowerChromaticNumber

end Papers.arxiv_1203_2543
