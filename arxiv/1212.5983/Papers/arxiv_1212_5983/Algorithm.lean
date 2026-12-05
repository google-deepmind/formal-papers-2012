module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Song, Zhihui Li, "An ideal multi-secret
   sharing scheme based on minimal privileged coalitions", arXiv:1212.5983v1,
   https://arxiv.org/abs/1212.5983v1. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_1212_5983.Defs

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Papers.arxiv_1212_5983.PrivilegedCoalitions

/-!
# Algorithm 1, Example 3.1, and Remark 1

Formalizes Algorithm 1 (Section 2.3, `main.tex:244-295`), Example 3.1 (Section 3.1,
`main.tex:315-325`), and Remark 1 (Section 2.1, `main.tex:196`) of Yun Song and Zhihui Li,
*"An ideal multi-secret sharing scheme based on minimal privileged coalitions"* (`arXiv:1212.5983`).

## Main definitions

- `Papers.arxiv_1212_5983.increasingTracksFrom`, `increasingTracks`: Step 2 of Algorithm 1
  (`main.tex:254-272`), generating all strictly increasing length-`r` tracks in `{1, ..., N}`.
- `Papers.arxiv_1212_5983.vietaCoeffList`, `alg1Check`, `algorithm1`: Steps 1–3 of Algorithm 1
  (`main.tex:244-295`), computing the Vieta expansion `∏ (x + L_k)` in ascending powers of `x`
  modulo `p` and filtering privileged coalitions.
- `Papers.arxiv_1212_5983.example31Track`: the public identity track `P_i ↦ i` (`1 ≤ i ≤ 6`)
  over `F_7` in Example 3.1 (`main.tex:315`).

## Main results

- `Papers.arxiv_1212_5983.vietaCoeffList_getD_eq_esymm`: Vieta's formula connecting the ascending
  coefficient vector computed in Step 3.1.2 of Algorithm 1 with `Multiset.esymm`.
- `Papers.arxiv_1212_5983.mem_algorithm1_iff`: soundness and completeness of Algorithm 1 over
  `F_p` for prime `p` and `N < p`.
- `Papers.arxiv_1212_5983.example31_gamma0_min`, `example31_gamma1_min`, `example31_gamma2_min`,
  `example31_gamma3_min`, `example31_no_unextended`: exact verification of all access structures
  and minimal sets in Example 3.1 (`main.tex:315-325`), derived directly via `algorithm1`.
- `Papers.arxiv_1212_5983.example31_literal_not_minimal`: compiling witness showing that the
  literal wording of `(Γ_j)_min` at `main.tex:305-307` (without the word *minimal*) includes the
  non-minimal coalition `{P_1, P_2, P_3, P_4}` for `j = 2` in Example 3.1.
- `Papers.arxiv_1212_5983.remark1_not_threshold`: witness for Remark 1 (`main.tex:196`),
  showing a Shamir secret sharing scheme that is not `(t, n)`-threshold.
-/

public section

namespace Papers.arxiv_1212_5983

open Cslib.Crypto.Protocols.SecretSharing
open Polynomial

/-! ### Section 2.3: Algorithm 1 -/

section Algorithm1

/-- Step 2 of Algorithm 1 (`main.tex:254-272`): recursively enumerate all strictly increasing lists
of length `r` with entries in `{lo, ..., hi}`. -/
def increasingTracksFrom : ℕ → ℕ → ℕ → List (List ℕ)
  | _, _, 0 => [[]]
  | lo, hi, r + 1 =>
      if hi < lo then []
      else
        (List.range' lo (hi - lo + 1)).flatMap fun x ↦
          (increasingTracksFrom (x + 1) hi r).map (x :: ·)

/-- All strictly increasing length-`r` tracks with entries in `{1, ..., N}`
(Algorithm 1 Step 2, `main.tex:254-272`). -/
def increasingTracks (N r : ℕ) : List (List ℕ) :=
  increasingTracksFrom 1 N r

/-- Multiply an ascending polynomial coefficient vector over `ZMod p` by `(x + c)`
(Algorithm 1 Step 3.1.1, `main.tex:284-286`). -/
def polyMulXAddC (p : ℕ) (coeffs : List (ZMod p)) (c : ZMod p) : List (ZMod p) :=
  List.zipWith (· + ·) (coeffs.map (· * c) ++ [0]) (0 :: coeffs)

/-- Coefficient vector `m` (in ascending powers of `x`) of the Vieta polynomial
`C(x) = ∏_{x_k ∈ L} (x + x_k)` over `ZMod p` (Algorithm 1 Step 3.1.1–3.1.2, `main.tex:284-290`). -/
def vietaCoeffList (p : ℕ) (L : List ℕ) : List (ZMod p) :=
  L.foldl (fun acc (x : ℕ) ↦ polyMulXAddC p acc (x : ZMod p)) [1]

/-- Step 1 & Step 3 check of Algorithm 1 (`main.tex:250-294`): test whether all Vieta coefficients
for `ω ∈ {r - j, ..., t - 1 - j}` vanish modulo `p`. -/
def alg1Check (p t r j : ℕ) (L : List ℕ) : Bool :=
  let m := vietaCoeffList p L
  (List.range' (r - j) (t - r)).all fun ω ↦ decide (m.getD (r - ω) 0 = 0)

/-- **Algorithm 1** (`main.tex:244-295`): compute all `(t, j)`-privileged coalitions of length `r`
with entries in `{1, ..., N}` over `F_p`. -/
def algorithm1 (p N t r j : ℕ) : List (List ℕ) :=
  (increasingTracks N r).filter (alg1Check p t r j)

/-- Exact specification of `increasingTracksFrom`. -/
theorem mem_increasingTracksFrom_iff (lo hi r : ℕ) (L : List ℕ) :
    L ∈ increasingTracksFrom lo hi r ↔
      L.length = r ∧ L.Pairwise (· < ·) ∧ ∀ x ∈ L, lo ≤ x ∧ x ≤ hi := by
  induction r generalizing lo L with
  | zero =>
    simp only [increasingTracksFrom, List.mem_singleton]
    constructor
    · rintro rfl
      simp
    · rintro ⟨hlen, _, _⟩
      exact List.eq_nil_of_length_eq_zero hlen
  | succ r ih =>
    simp only [increasingTracksFrom]
    split_ifs with hlt
    · simp only [List.not_mem_nil, false_iff]
      rintro ⟨hlen, _, hmem⟩
      cases L with
      | nil => simp at hlen
      | cons x xs =>
        have hx := hmem x (List.mem_cons_self ..)
        omega
    · simp only [List.mem_flatMap, List.mem_range'_1, List.mem_map]
      constructor
      · rintro ⟨x, ⟨hlo, hhi⟩, xs, hxs, rfl⟩
        obtain ⟨hlen, hpw, hmem⟩ := (ih (x + 1) xs).mp hxs
        refine ⟨by simp [hlen], ?_, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨fun y hy ↦ by have := (hmem y hy).1; omega, hpw⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · omega
          · have := hmem y hy'
            omega
      · rintro ⟨hlen, hpw, hmem⟩
        cases L with
        | nil => simp at hlen
        | cons x xs =>
          rw [List.pairwise_cons] at hpw
          have hx := hmem x (List.mem_cons_self ..)
          refine ⟨x, ⟨hx.1, by omega⟩, xs, ?_, rfl⟩
          rw [ih (x + 1) xs]
          refine ⟨by simpa using hlen, hpw.2, fun y hy ↦ ?_⟩
          have hy' := hmem y (List.mem_cons_of_mem x hy)
          have hxy := hpw.1 y hy
          omega

/-- Exact specification of `increasingTracks` (Algorithm 1 Step 2, `main.tex:254-272`). -/
theorem mem_increasingTracks_iff (N r : ℕ) (L : List ℕ) :
    L ∈ increasingTracks N r ↔
      L.length = r ∧ L.Pairwise (· < ·) ∧ ∀ x ∈ L, 1 ≤ x ∧ x ≤ N :=
  mem_increasingTracksFrom_iff 1 N r L

private theorem getD_polyMulXAddC (p : ℕ) (coeffs : List (ZMod p)) (c : ZMod p) (d : ℕ) :
    (polyMulXAddC p coeffs c).getD d 0 =
      coeffs.getD d 0 * c + (if d = 0 then 0 else coeffs.getD (d - 1) 0) := by
  unfold polyMulXAddC
  simp only [List.getD_eq_getElem?_getD]
  by_cases hd : d < coeffs.length + 1
  · have hlenz : d < (List.zipWith (· + ·) (coeffs.map (· * c) ++ [0]) (0 :: coeffs)).length := by
      simp [hd]
    rw [List.getElem?_eq_getElem hlenz, Option.getD_some, List.getElem_zipWith]
    congr 1
    · by_cases hd' : d < coeffs.length
      · rw [List.getElem_append_left (by simp [hd']), List.getElem_map,
          List.getElem?_eq_getElem hd', Option.getD_some]
      · have hdeq : d = coeffs.length := by omega
        subst hdeq
        rw [List.getElem_append_right (by simp), List.getElem?_eq_none (by omega)]
        simp
    · cases d with
      | zero => simp
      | succ d' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getElem_cons_succ]
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none]
    have h1 : coeffs[d]? = none := List.getElem?_eq_none (by omega)
    have h2 : d ≠ 0 := by omega
    have h3 : coeffs[d - 1]? = none := List.getElem?_eq_none (by omega)
    simp [h1, h2, h3]

private theorem foldl_polyMulXAddC_getD (p : ℕ) (init : List (ZMod p)) (P : (ZMod p)[X])
    (hinit : ∀ d, init.getD d 0 = P.coeff d) (L : List ℕ) :
    ∀ d, (L.foldl (fun acc (x : ℕ) ↦ polyMulXAddC p acc (x : ZMod p)) init).getD d 0 =
      (P * (L.map fun (x : ℕ) ↦ (X : (ZMod p)[X]) + C (x : ZMod p)).prod).coeff d := by
  induction L generalizing init P with
  | nil =>
    intro d
    simpa using hinit d
  | cons x xs ih =>
    intro d
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    have hstep : ∀ k, (polyMulXAddC p init (x : ZMod p)).getD k 0 =
        (P * (X + C (x : ZMod p))).coeff k := by
      intro k
      rw [getD_polyMulXAddC, hinit k, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C]
      cases k with
      | zero =>
        simp only [↓reduceIte, Polynomial.coeff_mul_X_zero]
        ring
      | succ k' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hinit k',
          Polynomial.coeff_mul_X]
        ring
    rw [ih (polyMulXAddC p init (x : ZMod p)) (P * (X + C (x : ZMod p))) hstep d, mul_assoc]

/-- The `d`-th entry of `vietaCoeffList p L` equals the `X^d` coefficient of
`∏_{x ∈ L} (X + x)` in `(ZMod p)[X]`. -/
theorem vietaCoeffList_getD_eq_coeff (p : ℕ) (L : List ℕ) (d : ℕ) :
    (vietaCoeffList p L).getD d 0 =
      ((L.map fun (x : ℕ) ↦ (X : (ZMod p)[X]) + C (x : ZMod p)).prod).coeff d := by
  have h1 : ∀ k, ([1] : List (ZMod p)).getD k 0 = (1 : (ZMod p)[X]).coeff k := by
    intro k
    cases k with
    | zero => simp
    | succ k' => simp [Polynomial.coeff_one]
  simpa [vietaCoeffList] using foldl_polyMulXAddC_getD p [1] 1 h1 L d

/-- Vieta's formula for Algorithm 1 (`main.tex:278-292`): for `ω ≤ L.length`, the `(r - ω)`-th
component of `vietaCoeffList p L` equals the elementary symmetric polynomial `τ_ω(L)` in `ZMod p`.
-/
theorem vietaCoeffList_getD_eq_esymm (p : ℕ) (L : List ℕ) {ω : ℕ} (hω : ω ≤ L.length) :
    (vietaCoeffList p L).getD (L.length - ω) 0 =
      ((L : Multiset ℕ).map (Nat.cast : ℕ → ZMod p)).esymm ω := by
  rw [vietaCoeffList_getD_eq_coeff]
  have hmap : (L : Multiset ℕ).map (Nat.cast : ℕ → ZMod p) =
      ((L.map (Nat.cast : ℕ → ZMod p)) : Multiset (ZMod p)) := rfl
  have hprod : (L.map fun (x : ℕ) ↦ (X : (ZMod p)[X]) + C (x : ZMod p)).prod =
      (((L : Multiset ℕ).map (Nat.cast : ℕ → ZMod p)).map fun r ↦ X + C r).prod := by
    rw [hmap, Multiset.map_coe, Multiset.prod_coe, List.map_map]
    rfl
  rw [hprod]
  have hcard : ((L : Multiset ℕ).map (Nat.cast : ℕ → ZMod p)).card = L.length := by simp
  have hk : L.length - ω ≤ ((L : Multiset ℕ).map (Nat.cast : ℕ → ZMod p)).card := by
    rw [hcard]; exact Nat.sub_le _ _
  rw [Multiset.prod_X_add_C_coeff _ hk, hcard]
  have hsub : L.length - (L.length - ω) = ω := Nat.sub_sub_self hω
  rw [hsub]

private theorem multiset_map_fin_getD {r : ℕ} (p : ℕ) (L : List ℕ) (hlen : L.length = r) :
    (Finset.univ : Finset (Fin r)).val.map (fun i : Fin r ↦ (L.getD i.1 0 : ZMod p)) =
      (L : Multiset ℕ).map (Nat.cast : ℕ → ZMod p) := by
  have hfin : (Finset.univ : Finset (Fin r)).val.map (fun i : Fin r ↦ L.getD i.1 0) =
      (L : Multiset ℕ) := by
    have hL : List.ofFn (fun i : Fin r ↦ L.getD i.1 0) = L := by
      apply List.ext_getElem (by simp [hlen])
      intro k hk₁ hk₂
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₂]
    have huniv : (Finset.univ : Finset (Fin r)).val = (List.finRange r : Multiset (Fin r)) := rfl
    rw [huniv, Multiset.map_coe, ← List.ofFn_eq_map, hL]
  calc
    (Finset.univ : Finset (Fin r)).val.map (fun i : Fin r ↦ (L.getD i.1 0 : ZMod p))
        = ((Finset.univ : Finset (Fin r)).val.map (fun i : Fin r ↦ L.getD i.1 0)).map
            (Nat.cast : ℕ → ZMod p) := by
          rw [Multiset.map_map]; rfl
    _ = (L : Multiset ℕ).map (Nat.cast : ℕ → ZMod p) := by rw [hfin]

/-- **Soundness and completeness of Algorithm 1** (`main.tex:244-295`): for prime `p`, `N < p`,
`0 < j < t - 1`, and `j < r ≤ t - 1`, a list `L : List ℕ` is returned by `algorithm1 p N t r j`
if and only if `L` is a strictly increasing length-`r` list in `{1, ..., N}` whose cast into
`F_p = ZMod p` is a `(t, j)`-privileged coalition. -/
theorem mem_algorithm1_iff {p N t r j : ℕ} [Fact p.Prime]
    (hNp : N < p) (hj0 : 0 < j) (hjt : j < t - 1) (hjr : j < r) (hrt : r ≤ t - 1)
    (L : List ℕ) :
    L ∈ algorithm1 p N t r j ↔
      L.length = r ∧ L.Pairwise (· < ·) ∧ (∀ x ∈ L, 1 ≤ x ∧ x ≤ N) ∧
        IsPrivilegedCoalition t r ⟨j, by omega⟩ (fun i : Fin r ↦ (L.getD i.1 0 : ZMod p)) := by
  rw [algorithm1, List.mem_filter, mem_increasingTracks_iff]
  constructor
  · rintro ⟨⟨hlen, hpw, hmem⟩, hchk⟩
    refine ⟨hlen, hpw, hmem, ?_⟩
    have hTrack : IsTrack (fun i : Fin r ↦ (L.getD i.1 0 : ZMod p)) := by
      rw [isTrack_iff]
      intro i₁ i₂ hEq
      have hi₁ : i₁.1 < L.length := hlen ▸ i₁.2
      have hi₂ : i₂.1 < L.length := hlen ▸ i₂.2
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
        List.getElem?_eq_getElem hi₂, Option.getD_some] at hEq
      have hlt₁ : L[i₁.1] < p := lt_of_le_of_lt (hmem _ (List.getElem_mem hi₁)).2 hNp
      have hlt₂ : L[i₂.1] < p := lt_of_le_of_lt (hmem _ (List.getElem_mem hi₂)).2 hNp
      have hnat : L[i₁.1] = L[i₂.1] := by
        have hv := congrArg ZMod.val hEq
        rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact ne_of_lt (List.pairwise_iff_getElem.mp hpw i₁.1 i₂.1 hi₁ hi₂ hlt) hnat
      · exact ne_of_gt (List.pairwise_iff_getElem.mp hpw i₂.1 i₁.1 hi₂ hi₁ hgt) hnat
    rw [privilegedCoalition_iff_esymm_zero hj0 hjt hjr hrt hTrack]
    intro ω hω
    rw [Finset.mem_Icc] at hω
    dsimp only at hω
    by_cases hωr : r < ω
    · exact trackEsymm_eq_zero_of_gt _ hωr
    · push Not at hωr
      have hchk' : (vietaCoeffList p L).getD (r - ω) 0 = 0 := by
        simp only [alg1Check, List.all_eq_true, List.mem_range'_1, decide_eq_true_eq] at hchk
        exact hchk ω ⟨hω.1, by omega⟩
      rw [trackEsymm_eq_esymm, multiset_map_fin_getD p L hlen,
        ← vietaCoeffList_getD_eq_esymm p L (hlen ▸ hωr), hlen]
      exact hchk'
  · rintro ⟨hlen, hpw, hmem, hPriv⟩
    refine ⟨⟨hlen, hpw, hmem⟩, ?_⟩
    have hTrack : IsTrack (fun i : Fin r ↦ (L.getD i.1 0 : ZMod p)) :=
      ((isPrivilegedCoalition_iff t r ⟨j, by omega⟩ _).mp hPriv).2.2.2.1
    have hesymm := (privilegedCoalition_iff_esymm_zero hj0 hjt hjr hrt hTrack).mp hPriv
    simp only [alg1Check, List.all_eq_true, List.mem_range'_1, decide_eq_true_eq]
    intro ω ⟨hω1, hω2⟩
    by_cases hωr : r < ω
    · have hNe : ∀ i : Fin r, (L.getD i.1 0 : ZMod p) ≠ 0 := by
        intro i
        have hi : i.1 < L.length := hlen ▸ i.2
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        have hbd := hmem _ (List.getElem_mem hi)
        intro h0
        have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt hbd.2 hNp), ZMod.val_zero] at hv
        omega
      have hbd := privilegedCoalition_bounds_of_nonzero hPriv hNe
      dsimp only at hbd
      omega
    · push Not at hωr
      have hzero : trackEsymm (fun i : Fin r ↦ (L.getD i.1 0 : ZMod p)) ω = 0 :=
        hesymm ω (Finset.mem_Icc.mpr (by dsimp only; omega))
      rw [← hlen, vietaCoeffList_getD_eq_esymm p L (hlen ▸ hωr), ← multiset_map_fin_getD p L hlen,
        ← trackEsymm_eq_esymm]
      exact hzero

end Algorithm1

/-! ### Section 3.1 Example 3.1 and Section 2.1 Remark 1 -/

section Example31

/-- The participant track of Example 3.1 (`main.tex:315`): `P = {P_1, ..., P_6}` indexed by
`Fin 6`, `t = 5`, `q = 7`, assigning public identity `i + 1 ∈ F_7*` to participant `P_{i+1}`. -/
def example31Track : Fin 6 → ZMod 7 :=
  fun i ↦ ((i.1 + 1 : ℕ) : ZMod 7)

/-- `example31Track` is a nonzero track in `F_7*`. -/
theorem example31Track_isNonzeroTrack : IsNonzeroTrack example31Track := by
  rw [isNonzeroTrack_iff]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i
    fin_cases i <;> decide

/-- Example 3.1 (`main.tex:315`): Algorithm 1 outputs `[(1,2,5,6), (1,3,4,6), (2,3,4,5)]` for
`(5, 1)`-privileged coalitions of length `4` over `F_7`. -/
theorem example31_algorithm1_j1 :
    algorithm1 7 6 5 4 1 = [[1, 2, 5, 6], [1, 3, 4, 6], [2, 3, 4, 5]] := by
  decide

/-- Example 3.1 (`main.tex:315`): Algorithm 1 outputs `[(1,2,4), (3,5,6)]` for `(5, 2)`-privileged
coalitions of length `3` over `F_7`. -/
theorem example31_algorithm1_j2_len3 :
    algorithm1 7 6 5 3 2 = [[1, 2, 4], [3, 5, 6]] := by
  decide

/-- Example 3.1 (`main.tex:315`): Algorithm 1 outputs `[(1,2,5,6), (1,3,4,6), (2,3,4,5)]` for
`(5, 3)`-privileged coalitions of length `4` over `F_7`. -/
theorem example31_algorithm1_j3 :
    algorithm1 7 6 5 4 3 = [[1, 2, 5, 6], [1, 3, 4, 6], [2, 3, 4, 5]] := by
  decide

private theorem example31_algorithm1_j2_len4 :
    algorithm1 7 6 5 4 2 =
      [[1, 2, 3, 4], [1, 2, 4, 5], [1, 2, 4, 6], [1, 3, 5, 6], [2, 3, 5, 6], [3, 4, 5, 6]] := by
  decide

private def subsetToTrackList (A : Finset (Fin 6)) : List ℕ :=
  ((List.finRange 6).filter (· ∈ A)).map fun i ↦ i.1 + 1

private theorem length_subsetToTrackList (A : Finset (Fin 6)) :
    (subsetToTrackList A).length = A.card := by
  rw [subsetToTrackList, List.length_map]
  have hnodup : ((List.finRange 6).filter (· ∈ A)).Nodup :=
    (List.nodup_finRange 6).filter _
  have heq : ((List.finRange 6).filter (· ∈ A)).toFinset = A := by
    ext i; simp
  calc
    ((List.finRange 6).filter (· ∈ A)).length
        = ((List.finRange 6).filter (· ∈ A)).toFinset.card :=
          (List.toFinset_card_of_nodup hnodup).symm
    _ = A.card := congrArg Finset.card heq

private theorem pairwise_subsetToTrackList (A : Finset (Fin 6)) :
    (subsetToTrackList A).Pairwise (· < ·) := by
  rw [subsetToTrackList, List.pairwise_map]
  refine ((List.pairwise_lt_finRange 6).filter _).imp ?_
  intro a b hab
  exact Nat.add_lt_add_right hab 1

private theorem mem_subsetToTrackList_bounds (A : Finset (Fin 6)) :
    ∀ x ∈ subsetToTrackList A, 1 ≤ x ∧ x ≤ 6 := by
  intro x hx
  rw [subsetToTrackList, List.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  omega

private theorem mem_subsetToTrackList_iff (A : Finset (Fin 6)) (i : Fin 6) :
    i.1 + 1 ∈ subsetToTrackList A ↔ i ∈ A := by
  simp only [subsetToTrackList, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, hEq⟩
    have : a = i := Fin.ext (by omega)
    rwa [← this]
  · intro hi
    exact ⟨i, hi, rfl⟩

private theorem subset_canReconstruct_iff_mem_algorithm1 {j : Fin 4}
    (hj0 : 0 < j.1) {A : Finset (Fin 6)} (hA_lt : A.card < 5) (hjr : j.1 < A.card) :
    CanReconstructCoeff 5 (liftSecretIdx j) (fun i : A ↦ example31Track i.1) ↔
      subsetToTrackList A ∈ algorithm1 7 6 5 A.card j.1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hlen := length_subsetToTrackList A
  have hpw := pairwise_subsetToTrackList A
  have hbd := mem_subsetToTrackList_bounds A
  have hTrack := example31Track_isNonzeroTrack
  have hj_lt4 : j.1 < 5 - 1 := j.2
  have hA_le4 : A.card ≤ 5 - 1 := by omega
  rw [mem_algorithm1_iff (by decide : 6 < 7) hj0 hj_lt4 hjr hA_le4]
  simp only [hlen, hpw, true_and]
  let L' : Fin A.card → ZMod 7 := fun k ↦ ((subsetToTrackList A).getD k.1 0 : ZMod 7)
  have hPrivIff : IsPrivilegedCoalition 5 A.card ⟨j.1, by omega⟩ L' ↔
      CanReconstructCoeff 5 ⟨j.1, by omega⟩ L' := by
    rw [isPrivilegedCoalition_iff]
    have hT' : IsTrack L' := by
      rw [isTrack_iff]
      intro k₁ k₂ hEq
      have hk₁ : k₁.1 < (subsetToTrackList A).length := by rw [hlen]; exact k₁.2
      have hk₂ : k₂.1 < (subsetToTrackList A).length := by rw [hlen]; exact k₂.2
      simp only [L', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₁,
        List.getElem?_eq_getElem hk₂, Option.getD_some] at hEq
      have hlt₁ : (subsetToTrackList A)[k₁.1] < 7 :=
        lt_of_le_of_lt (hbd _ (List.getElem_mem hk₁)).2 (by decide)
      have hlt₂ : (subsetToTrackList A)[k₂.1] < 7 :=
        lt_of_le_of_lt (hbd _ (List.getElem_mem hk₂)).2 (by decide)
      have hnat : (subsetToTrackList A)[k₁.1] = (subsetToTrackList A)[k₂.1] := by
        have hv := congrArg ZMod.val hEq
        rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact ne_of_lt (List.pairwise_iff_getElem.mp hpw k₁.1 k₂.1 hk₁ hk₂ hlt) hnat
      · exact ne_of_gt (List.pairwise_iff_getElem.mp hpw k₂.1 k₁.1 hk₂ hk₁ hgt) hnat
    simp [hA_lt, hj0, hj_lt4, hT']
  rw [hPrivIff]
  have hJeq : liftSecretIdx (t := 5) j = ⟨j.1, by omega⟩ := Fin.ext (by simp)
  rw [hJeq]
  -- Reindex `L'` to `fun i : A ↦ example31Track i.1` via the filtered list of elements of `A`.
  let lA := (List.finRange 6).filter (· ∈ A)
  have hlA_len : lA.length = A.card := by
    have := hlen
    rw [subsetToTrackList, List.length_map] at this
    exact this
  have hlA_nodup : lA.Nodup := (List.nodup_finRange 6).filter _
  let e : Fin A.card ≃ A :=
    Equiv.ofBijective
      (fun k ↦ ⟨lA[k.1]'(by rw [hlA_len]; exact k.2), by
        have hm := List.getElem_mem (l := lA) (n := k.1) (by rw [hlA_len]; exact k.2)
        exact of_decide_eq_true (List.mem_filter.mp hm).2⟩)
      ⟨fun k₁ k₂ h ↦ by
          have hv := congrArg Subtype.val h
          exact Fin.ext ((List.Nodup.getElem_inj_iff hlA_nodup).mp hv),
        fun a ↦ by
          have ha : a.1 ∈ lA := by simp [lA, a.2]
          obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ha
          exact ⟨⟨idx, by rw [← hlA_len]; exact hidx⟩, Subtype.ext hget⟩⟩
  have hL'_eq : L' = (fun i : A ↦ example31Track i.1) ∘ e := by
    ext k
    have hk : k.1 < (subsetToTrackList A).length := by rw [hlen]; exact k.2
    simp only [L', Function.comp_apply, example31Track, e]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    simp only [subsetToTrackList, List.getElem_map]
    rfl
  rw [hL'_eq, canReconstructCoeff_comp_equiv]
  exact ⟨fun h ↦ ⟨hbd, h⟩, fun h ↦ h.2⟩

private theorem subset_eq_of_trackList_eq {A B : Finset (Fin 6)}
    (h : subsetToTrackList A = subsetToTrackList B) : A = B := by
  ext i
  rw [← mem_subsetToTrackList_iff A i, ← mem_subsetToTrackList_iff B i, h]

private theorem example31_priv_j1_iff {A : Finset (Fin 6)} (hA : A.card < 5) :
    CanReconstructCoeff 5 (liftSecretIdx (t := 5) ⟨1, by decide⟩)
        (fun i : A ↦ example31Track i.1) ↔
      A ∈ ({ {0, 2, 3, 5}, {0, 1, 4, 5}, {1, 2, 3, 4} } : Finset (Finset (Fin 6))) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hTrack := example31Track_isNonzeroTrack
  by_cases hcard : A.card = 4
  · rw [subset_canReconstruct_iff_mem_algorithm1 (by decide) hA (by omega), hcard,
      example31_algorithm1_j1]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
    have h1 : subsetToTrackList ({0, 1, 4, 5} : Finset (Fin 6)) = [1, 2, 5, 6] := by decide
    have h2 : subsetToTrackList ({0, 2, 3, 5} : Finset (Fin 6)) = [1, 3, 4, 6] := by decide
    have h3 : subsetToTrackList ({1, 2, 3, 4} : Finset (Fin 6)) = [2, 3, 4, 5] := by decide
    constructor
    · rintro (heq | heq | heq)
      · right; left; exact subset_eq_of_trackList_eq (heq.trans h1.symm)
      · left; exact subset_eq_of_trackList_eq (heq.trans h2.symm)
      · right; right; exact subset_eq_of_trackList_eq (heq.trans h3.symm)
    · rintro (rfl | rfl | rfl)
      · exact Or.inr (Or.inl h2)
      · exact Or.inl h1
      · exact Or.inr (Or.inr h3)
  · constructor
    · intro hrec
      exfalso
      by_cases hle : A.card ≤ 1
      · let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (by simp)).symm
        rw [← canReconstructCoeff_fin_equiv 5 _ example31Track A e] at hrec
        have hT : IsTrack (fun k : Fin A.card ↦ example31Track (e k).1) :=
          (isTrack_iff _).mpr fun _ _ h ↦ e.injective (Subtype.ext (hTrack.injective h))
        exact not_canReconstructCoeff_of_le hT (by simpa [liftSecretIdx_val] using hle) hrec
      · let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (by simp)).symm
        have hPriv : IsPrivilegedCoalition 5 A.card ⟨1, by decide⟩
            (fun k : Fin A.card ↦ example31Track (e k).1) := by
          have hT : IsTrack (fun k : Fin A.card ↦ example31Track (e k).1) :=
            (isTrack_iff _).mpr fun _ _ h ↦ e.injective (Subtype.ext (hTrack.injective h))
          rw [isPrivilegedCoalition_iff]
          refine ⟨hA, by decide, by decide, hT, ?_⟩
          have hJeq : (⟨1, by decide⟩ : Fin 5) = liftSecretIdx (t := 5) ⟨1, by decide⟩ :=
            Fin.ext (by simp)
          rw [hJeq, canReconstructCoeff_fin_equiv]
          exact hrec
        have hbd := privilegedCoalition_bounds_of_nonzero hPriv fun k ↦ hTrack.ne_zero _
        dsimp only at hbd
        omega
    · intro hmem
      exfalso
      have h4 : A.card = 4 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl <;> decide
      exact hcard h4

private theorem example31_priv_j3_iff {A : Finset (Fin 6)} (hA : A.card < 5) :
    CanReconstructCoeff 5 (liftSecretIdx (t := 5) ⟨3, by decide⟩)
        (fun i : A ↦ example31Track i.1) ↔
      A ∈ ({ {0, 2, 3, 5}, {0, 1, 4, 5}, {1, 2, 3, 4} } : Finset (Finset (Fin 6))) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hTrack := example31Track_isNonzeroTrack
  by_cases hcard : A.card = 4
  · rw [subset_canReconstruct_iff_mem_algorithm1 (by decide) hA (by omega), hcard,
      example31_algorithm1_j3]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
    have h1 : subsetToTrackList ({0, 1, 4, 5} : Finset (Fin 6)) = [1, 2, 5, 6] := by decide
    have h2 : subsetToTrackList ({0, 2, 3, 5} : Finset (Fin 6)) = [1, 3, 4, 6] := by decide
    have h3 : subsetToTrackList ({1, 2, 3, 4} : Finset (Fin 6)) = [2, 3, 4, 5] := by decide
    constructor
    · rintro (heq | heq | heq)
      · right; left; exact subset_eq_of_trackList_eq (heq.trans h1.symm)
      · left; exact subset_eq_of_trackList_eq (heq.trans h2.symm)
      · right; right; exact subset_eq_of_trackList_eq (heq.trans h3.symm)
    · rintro (rfl | rfl | rfl)
      · exact Or.inr (Or.inl h2)
      · exact Or.inl h1
      · exact Or.inr (Or.inr h3)
  · constructor
    · intro hrec
      exfalso
      let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (by simp)).symm
      rw [← canReconstructCoeff_fin_equiv 5 _ example31Track A e] at hrec
      have hT : IsTrack (fun k : Fin A.card ↦ example31Track (e k).1) :=
        (isTrack_iff _).mpr fun _ _ h ↦ e.injective (Subtype.ext (hTrack.injective h))
      exact not_canReconstructCoeff_of_le hT (by simp [liftSecretIdx_val]; omega) hrec
    · intro hmem
      exfalso
      have h4 : A.card = 4 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl <;> decide
      exact hcard h4

private theorem example31_priv_j2_iff {A : Finset (Fin 6)} (hA : A.card < 5) :
    CanReconstructCoeff 5 (liftSecretIdx (t := 5) ⟨2, by decide⟩)
        (fun i : A ↦ example31Track i.1) ↔
      ({0, 1, 3} : Finset (Fin 6)) ⊆ A ∨ ({2, 4, 5} : Finset (Fin 6)) ⊆ A := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hTrack := example31Track_isNonzeroTrack
  by_cases hcard3 : A.card = 3
  · rw [subset_canReconstruct_iff_mem_algorithm1 (j := ⟨2, by decide⟩) (by decide) hA
      (by simp [hcard3]), hcard3, example31_algorithm1_j2_len3]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    have h1 : subsetToTrackList ({0, 1, 3} : Finset (Fin 6)) = [1, 2, 4] := by decide
    have h2 : subsetToTrackList ({2, 4, 5} : Finset (Fin 6)) = [3, 5, 6] := by decide
    constructor
    · rintro (heq | heq)
      · left; rw [subset_eq_of_trackList_eq (heq.trans h1.symm)]
      · right; rw [subset_eq_of_trackList_eq (heq.trans h2.symm)]
    · rintro (hsub | hsub)
      · have hEq : ({0, 1, 3} : Finset (Fin 6)) = A :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard3]; decide)
        exact Or.inl (hEq ▸ h1)
      · have hEq : ({2, 4, 5} : Finset (Fin 6)) = A :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard3]; decide)
        exact Or.inr (hEq ▸ h2)
  · by_cases hcard4 : A.card = 4
    · rw [subset_canReconstruct_iff_mem_algorithm1 (by decide) hA (by omega), hcard4,
        example31_algorithm1_j2_len4]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      have h1 : subsetToTrackList ({0, 1, 2, 3} : Finset (Fin 6)) = [1, 2, 3, 4] := by decide
      have h2 : subsetToTrackList ({0, 1, 3, 4} : Finset (Fin 6)) = [1, 2, 4, 5] := by decide
      have h3 : subsetToTrackList ({0, 1, 3, 5} : Finset (Fin 6)) = [1, 2, 4, 6] := by decide
      have h4 : subsetToTrackList ({0, 2, 4, 5} : Finset (Fin 6)) = [1, 3, 5, 6] := by decide
      have h5 : subsetToTrackList ({1, 2, 4, 5} : Finset (Fin 6)) = [2, 3, 5, 6] := by decide
      have h6 : subsetToTrackList ({2, 3, 4, 5} : Finset (Fin 6)) = [3, 4, 5, 6] := by decide
      constructor
      · rintro (heq | heq | heq | heq | heq | heq)
        · left; rw [subset_eq_of_trackList_eq (heq.trans h1.symm)]; decide
        · left; rw [subset_eq_of_trackList_eq (heq.trans h2.symm)]; decide
        · left; rw [subset_eq_of_trackList_eq (heq.trans h3.symm)]; decide
        · right; rw [subset_eq_of_trackList_eq (heq.trans h4.symm)]; decide
        · right; rw [subset_eq_of_trackList_eq (heq.trans h5.symm)]; decide
        · right; rw [subset_eq_of_trackList_eq (heq.trans h6.symm)]; decide
      · rintro (hsub | hsub)
        · have hcompl : (A \ ({0, 1, 3} : Finset (Fin 6))).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard4]
            decide
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcompl
          have hAeq : A = insert x ({0, 1, 3} : Finset (Fin 6)) := by
            rw [← Finset.sdiff_union_of_subset hsub, hx, Finset.singleton_union]
          have hxnot : x ∉ ({0, 1, 3} : Finset (Fin 6)) := by
            have : x ∈ A \ ({0, 1, 3} : Finset (Fin 6)) := by
              rw [hx]; exact Finset.mem_singleton_self x
            exact (Finset.mem_sdiff.mp this).2
          fin_cases x <;>
            first
            | exact absurd (by decide) hxnot
            | (rw [hAeq]; decide)
        · have hcompl : (A \ ({2, 4, 5} : Finset (Fin 6))).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard4]
            decide
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcompl
          have hAeq : A = insert x ({2, 4, 5} : Finset (Fin 6)) := by
            rw [← Finset.sdiff_union_of_subset hsub, hx, Finset.singleton_union]
          have hxnot : x ∉ ({2, 4, 5} : Finset (Fin 6)) := by
            have : x ∈ A \ ({2, 4, 5} : Finset (Fin 6)) := by
              rw [hx]; exact Finset.mem_singleton_self x
            exact (Finset.mem_sdiff.mp this).2
          fin_cases x <;>
            first
            | exact absurd (by decide) hxnot
            | (rw [hAeq]; decide)
    · constructor
      · intro hrec
        exfalso
        let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (by simp)).symm
        rw [← canReconstructCoeff_fin_equiv 5 _ example31Track A e] at hrec
        have hT : IsTrack (fun k : Fin A.card ↦ example31Track (e k).1) :=
          (isTrack_iff _).mpr fun _ _ h ↦ e.injective (Subtype.ext (hTrack.injective h))
        exact not_canReconstructCoeff_of_le hT (by simp [liftSecretIdx_val]; omega) hrec
      · rintro (hsub | hsub)
        · have hle := Finset.card_le_card hsub
          simp only [show ({0, 1, 3} : Finset (Fin 6)).card = 3 by decide] at hle
          omega
        · have hle := Finset.card_le_card hsub
          simp only [show ({2, 4, 5} : Finset (Fin 6)).card = 3 by decide] at hle
          omega

private theorem fin6_card_five_eq_erase {A : Finset (Fin 6)} (h5 : A.card = 5) :
    ∃ x : Fin 6, A = Finset.univ.erase x := by
  have hc : (Finset.univ \ A).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, h5]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
  refine ⟨x, ?_⟩
  ext y
  have hy : y ∈ Finset.univ \ A ↔ y = x := by rw [hx, Finset.mem_singleton]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hy
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  tauto

/-- Example 3.1 (`main.tex:318-320`): `(Γ_0)_min` consists of all six `5`-element subsets of
`{P_1, ..., P_6}` (0-indexed as `Fin 6`). -/
theorem example31_gamma0_min (A : Finset (Fin 6)) :
    A ∈ imsssMinimalSets 5 example31Track ⟨0, by decide⟩ ↔
      A ∈ ({ {0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}, {0, 1, 3, 4, 5},
             {0, 1, 2, 4, 5}, {0, 2, 3, 4, 5}, {1, 2, 3, 4, 5} } : Finset (Finset (Fin 6))) := by
  rw [mem_imsssMinimalSets_zero example31Track (by decide)]
  constructor
  · intro h5
    obtain ⟨x, rfl⟩ := fin6_card_five_eq_erase h5
    fin_cases x <;> decide
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem example31_no_unextended_aux (j : Fin 4) (hj : j.1 ≠ 0) (A : Finset (Fin 6)) :
    ¬ IsUnextendedSubset 5 (liftSecretIdx j) example31Track A := by
  intro hUnext
  obtain ⟨h5, _, _, _, hMin⟩ := (isUnextendedSubset_iff 5 _ _ A).mp hUnext
  obtain ⟨x, rfl⟩ := fin6_card_five_eq_erase h5
  fin_cases j
  · exact absurd rfl hj
  · fin_cases x
    · exact hMin {1, 2, 3, 4} (by decide) ((example31_priv_j1_iff (by decide)).mpr (by decide))
    · exact hMin {0, 2, 3, 5} (by decide) ((example31_priv_j1_iff (by decide)).mpr (by decide))
    · exact hMin {0, 1, 4, 5} (by decide) ((example31_priv_j1_iff (by decide)).mpr (by decide))
    · exact hMin {0, 1, 4, 5} (by decide) ((example31_priv_j1_iff (by decide)).mpr (by decide))
    · exact hMin {0, 2, 3, 5} (by decide) ((example31_priv_j1_iff (by decide)).mpr (by decide))
    · exact hMin {1, 2, 3, 4} (by decide) ((example31_priv_j1_iff (by decide)).mpr (by decide))
  · fin_cases x
    · exact hMin {2, 4, 5} (by decide) ((example31_priv_j2_iff (by decide)).mpr (by decide))
    · exact hMin {2, 4, 5} (by decide) ((example31_priv_j2_iff (by decide)).mpr (by decide))
    · exact hMin {0, 1, 3} (by decide) ((example31_priv_j2_iff (by decide)).mpr (by decide))
    · exact hMin {2, 4, 5} (by decide) ((example31_priv_j2_iff (by decide)).mpr (by decide))
    · exact hMin {0, 1, 3} (by decide) ((example31_priv_j2_iff (by decide)).mpr (by decide))
    · exact hMin {0, 1, 3} (by decide) ((example31_priv_j2_iff (by decide)).mpr (by decide))
  · fin_cases x
    · exact hMin {1, 2, 3, 4} (by decide) ((example31_priv_j3_iff (by decide)).mpr (by decide))
    · exact hMin {0, 2, 3, 5} (by decide) ((example31_priv_j3_iff (by decide)).mpr (by decide))
    · exact hMin {0, 1, 4, 5} (by decide) ((example31_priv_j3_iff (by decide)).mpr (by decide))
    · exact hMin {0, 1, 4, 5} (by decide) ((example31_priv_j3_iff (by decide)).mpr (by decide))
    · exact hMin {0, 2, 3, 5} (by decide) ((example31_priv_j3_iff (by decide)).mpr (by decide))
    · exact hMin {1, 2, 3, 4} (by decide) ((example31_priv_j3_iff (by decide)).mpr (by decide))

/-- Example 3.1 (`main.tex:315`): there are no `(5, j)`-unextended tracks in `{P_1, ..., P_6}`
for any `j ∈ {1, 2, 3}`. -/
theorem example31_no_unextended (j : Fin 4) (hj : j.1 ≠ 0) (A : Finset (Fin 6)) :
    ¬ IsUnextendedSubset 5 (liftSecretIdx j) example31Track A :=
  example31_no_unextended_aux j hj A

/-- Example 3.1 (`main.tex:322`): `(Γ_1)_min = {{P_1,P_3,P_4,P_6}, {P_1,P_2,P_5,P_6},
{P_2,P_3,P_4,P_5}}` (0-indexed as `Fin 6`). -/
theorem example31_gamma1_min (A : Finset (Fin 6)) :
    A ∈ imsssMinimalSets 5 example31Track ⟨1, by decide⟩ ↔
      A ∈ ({ {0, 2, 3, 5}, {0, 1, 4, 5}, {1, 2, 3, 4} } : Finset (Finset (Fin 6))) := by
  rw [mem_imsssMinimalSets_pos example31Track (by decide)]
  constructor
  · rintro (hUnext | hMinPriv)
    · exact absurd hUnext (example31_no_unextended ⟨1, by decide⟩ (by decide) A)
    · obtain ⟨hPriv, _⟩ := (isMinimalPrivilegedSubset_iff 5 _ _ A).mp hMinPriv
      obtain ⟨hA5, _, _, _, hRec⟩ := (isPrivilegedSubset_iff 5 _ _ A).mp hPriv
      exact (example31_priv_j1_iff hA5).mp hRec
  · intro hmem
    right
    have hA4 : A.card = 4 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;> decide
    rw [isMinimalPrivilegedSubset_iff, isPrivilegedSubset_iff]
    refine ⟨⟨by omega, by simp, by simp, example31Track_isNonzeroTrack.injective.injOn,
      (example31_priv_j1_iff (by omega)).mpr hmem⟩, fun B hBA hBrec ↦ ?_⟩
    have hBlt : B.card < 4 := hA4 ▸ Finset.card_lt_card hBA
    have hBmem := (example31_priv_j1_iff (by omega)).mp hBrec
    simp only [Finset.mem_insert, Finset.mem_singleton] at hBmem
    rcases hBmem with rfl | rfl | rfl <;> simp at hBlt

/-- Example 3.1 (`main.tex:325`): `(Γ_2)_min = {{P_1,P_2,P_4}, {P_3,P_5,P_6}}`
(0-indexed as `Fin 6`). -/
theorem example31_gamma2_min (A : Finset (Fin 6)) :
    A ∈ imsssMinimalSets 5 example31Track ⟨2, by decide⟩ ↔
      A ∈ ({ {0, 1, 3}, {2, 4, 5} } : Finset (Finset (Fin 6))) := by
  rw [mem_imsssMinimalSets_pos example31Track (by decide)]
  constructor
  · rintro (hUnext | hMinPriv)
    · exact absurd hUnext (example31_no_unextended ⟨2, by decide⟩ (by decide) A)
    · obtain ⟨hPriv, hMin⟩ := (isMinimalPrivilegedSubset_iff 5 _ _ A).mp hMinPriv
      obtain ⟨hA5, _, _, _, hRec⟩ := (isPrivilegedSubset_iff 5 _ _ A).mp hPriv
      rcases (example31_priv_j2_iff hA5).mp hRec with hsub | hsub
      · by_cases heq : ({0, 1, 3} : Finset (Fin 6)) = A
        · subst heq; decide
        · exact absurd ((example31_priv_j2_iff (by decide)).mpr (Or.inl Finset.Subset.rfl))
            (hMin {0, 1, 3} (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩))
      · by_cases heq : ({2, 4, 5} : Finset (Fin 6)) = A
        · subst heq; decide
        · exact absurd ((example31_priv_j2_iff (by decide)).mpr (Or.inr Finset.Subset.rfl))
            (hMin {2, 4, 5} (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩))
  · intro hmem
    right
    have hA3 : A.card = 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> decide
    have hsub : ({0, 1, 3} : Finset (Fin 6)) ⊆ A ∨ ({2, 4, 5} : Finset (Fin 6)) ⊆ A := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact Or.inl Finset.Subset.rfl
      · exact Or.inr Finset.Subset.rfl
    rw [isMinimalPrivilegedSubset_iff, isPrivilegedSubset_iff]
    refine ⟨⟨by omega, by simp, by simp, example31Track_isNonzeroTrack.injective.injOn,
      (example31_priv_j2_iff (by omega)).mpr hsub⟩, fun B hBA hBrec ↦ ?_⟩
    have hBlt : B.card < 3 := hA3 ▸ Finset.card_lt_card hBA
    rcases (example31_priv_j2_iff (by omega)).mp hBrec with hBsub | hBsub
    · have := Finset.card_le_card hBsub
      simp only [show ({0, 1, 3} : Finset (Fin 6)).card = 3 by decide] at this
      omega
    · have := Finset.card_le_card hBsub
      simp only [show ({2, 4, 5} : Finset (Fin 6)).card = 3 by decide] at this
      omega

/-- Example 3.1 (`main.tex:322`): `(Γ_3)_min = (Γ_1)_min`. -/
theorem example31_gamma3_min (A : Finset (Fin 6)) :
    A ∈ imsssMinimalSets 5 example31Track ⟨3, by decide⟩ ↔
      A ∈ ({ {0, 2, 3, 5}, {0, 1, 4, 5}, {1, 2, 3, 4} } : Finset (Finset (Fin 6))) := by
  rw [mem_imsssMinimalSets_pos example31Track (by decide)]
  constructor
  · rintro (hUnext | hMinPriv)
    · exact absurd hUnext (example31_no_unextended ⟨3, by decide⟩ (by decide) A)
    · obtain ⟨hPriv, _⟩ := (isMinimalPrivilegedSubset_iff 5 _ _ A).mp hMinPriv
      obtain ⟨hA5, _, _, _, hRec⟩ := (isPrivilegedSubset_iff 5 _ _ A).mp hPriv
      exact (example31_priv_j3_iff hA5).mp hRec
  · intro hmem
    right
    have hA4 : A.card = 4 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;> decide
    rw [isMinimalPrivilegedSubset_iff, isPrivilegedSubset_iff]
    refine ⟨⟨by omega, by simp, by simp, example31Track_isNonzeroTrack.injective.injOn,
      (example31_priv_j3_iff (by omega)).mpr hmem⟩, fun B hBA hBrec ↦ ?_⟩
    have hBlt : B.card < 4 := hA4 ▸ Finset.card_lt_card hBA
    have hBmem := (example31_priv_j3_iff (by omega)).mp hBrec
    simp only [Finset.mem_insert, Finset.mem_singleton] at hBmem
    rcases hBmem with rfl | rfl | rfl <;> simp at hBlt

/-- Compiling witness for the wording discrepancy at `main.tex:305-307`: the literal generating
family `imsssLiteralMinimalSets` (using all privileged coalitions instead of minimal ones) contains
`{P_1, P_2, P_3, P_4}` for `j = 2` in Example 3.1, which is not a minimal authorized coalition
because its proper subset `{P_1, P_2, P_4}` is already authorized. -/
theorem example31_literal_not_minimal :
    ({0, 1, 2, 3} : Finset (Fin 6)) ∈
        imsssLiteralMinimalSets 5 example31Track ⟨2, by decide⟩ ∧
      ¬ (imsssAccessStructure 5 example31Track ⟨2, by decide⟩).IsMinimalAuthorized
        ({0, 1, 2, 3} : Finset (Fin 6)) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  constructor
  · rw [mem_imsssLiteralMinimalSets_pos example31Track (by decide)]
    right
    rw [isPrivilegedSubset_iff]
    refine ⟨by decide, by simp, by simp, example31Track_isNonzeroTrack.injective.injOn, ?_⟩
    exact (example31_priv_j2_iff (by decide)).mpr (Or.inl (by decide))
  · rw [imsssAccessStructure_isMinimalAuthorized_iff (by decide) example31Track_isNonzeroTrack,
      example31_gamma2_min]
    decide

/-- **Remark 1** (`main.tex:196`): a Shamir secret sharing scheme need not be a Shamir
`(t, n)`-threshold secret sharing scheme; concretely, `example31Track` is a nonzero track over
`F_7`, yet is not `(5, 2)`-admissible since `{P_1, P_2, P_4}` reconstructs `a_2`. -/
theorem remark1_not_threshold :
    IsNonzeroTrack example31Track ∧
      ¬ IsAdmissibleTrack 5 ⟨2, by decide⟩ example31Track := by
  refine ⟨example31Track_isNonzeroTrack, fun hadm ↦ ?_⟩
  have hnot := ((isAdmissibleTrack_iff 5 ⟨2, by decide⟩ example31Track).mp hadm).2
    ({0, 1, 3} : Finset (Fin 6)) (by decide)
  have hrec := (example31_priv_j2_iff (A := {0, 1, 3}) (by decide)).mpr (Or.inl Finset.Subset.rfl)
  have hjEq : liftSecretIdx (t := 5) ⟨2, by decide⟩ = ⟨2, by decide⟩ := Fin.ext (by simp)
  rw [hjEq] at hrec
  exact hnot hrec

end Example31

end Papers.arxiv_1212_5983

end
