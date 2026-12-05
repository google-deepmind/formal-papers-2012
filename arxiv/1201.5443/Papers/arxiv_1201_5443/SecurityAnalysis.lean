module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sohail Abid, Shahid Abid, "Dynamic Session
   Key Exchange Method using Two S-Boxes", arXiv:1201.5443, https://arxiv.org/abs/1201.5443.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Defs
public import Papers.arxiv_1201_5443.BoxStructure
public import Papers.arxiv_1201_5443.Protocol
public import Papers.arxiv_1201_5443.WorkedExample

import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
import Cslib.Probability.PMF
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Security Analysis and Formal Refutations of Section 3 (`arXiv:1201.5443`)

Provides an exact mathematical analysis of the three-layer security claims in Section 3
of `arXiv:1201.5443`, proving sharp negative refutations (Case II)
alongside exact positive sharpness counterparts under standard Lean axioms:

1. **Zero-layer leakage (`S2` public injectivity)**:
   - Every ciphertext reveals its exact global `S2` coordinates
     (`ciphertext_reveals_global_coords`).
   - Any two ciphertexts in a session leak exact plaintext equality and exact 2D subbox
     displacement (`two_ciphertexts_reveal_displacement`), refuting two-message perfect
     secrecy for any deterministic key distribution (`not_perfectlySecret_twoMessage_of_pure`).
   - Any two ciphertexts spanning width and height `k - 1` uniquely recover Layer 3 with
     zero layers compromised (`zero_layer_spanning_recovers_layer3`).

2. **Case II refutation (Section 3.2, "layer 1 and layer 2 are broken")**:
   - `not_perfectlySecret_caseII`: for every `2 ≤ k ≤ 6` (covering all paper sizes
     `k ∈ {3, 4, 5}`), every duplicate-free Layer-2 subbox, and every distribution
     `gen : PMF (SubboxOffset k)` on Layer 3, `dskeCaseIIScheme` is never `PerfectlySecret`.
   - `not_perfectlySecret_caseII_shannon`: direct proof via Shannon's key-space bound
     (`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.perfectlySecret_keySpace_ge`) for `k ≥ 4`.
   - `caseII_corner_unique_recovery`: observing any of the four corner bytes of `S2`
     (`0x1a`, `0x6a`, `0x6f`, `0xbf`) uniquely recovers both Layer 3 and the plaintext key
     from a single ciphertext.
   - `caseII_compatibleOffsets_card_eq`, `caseII_compatibleOffsets_card_k4_le`,
     `caseII_compatibleOffsets_card_k5_le`, `caseII_paperExample_3b_card`,
     `caseII_paperExample_4c_card`: exact single-ciphertext candidate counts (and positive
     sharpness witness `caseII_interior_5c_full_ambiguity` for central cell `0x5c` at `k = 3`).
   - `caseII_two_ciphertext_total_break`: on every `k × k` subbox (including interior subboxes),
     observing opposite-corner ciphertexts uniquely recovers Layer 3 and decrypts the entire
     session.

3. **Case I algebraic Layer-1 recovery (Section 3.1)**:
   - `caseI_recover_p_and_n_mod_q`: for every odd modulus `q` (in particular every odd prime `q`),
     every `3 ≤ k ≤ 6`, and every Layer-2 offset `w₁`, explicit linear formulas `recoverPModQ`
     and `recoverNModQ` recover `(p : ZMod q)` and `(n : ZMod q)` solely from `w₁.row` and the
     `k × k` subbox `s1Subbox p q n w₁`, uniquely determining all 30 linear entries of `S1`
     (`caseI_recovers_all_linear_rows`) and all 36 entries whenever `n < q`
     (`caseI_recovers_full_s1Box`).
   - `caseI_wraparound_recovers_modulus` & `paperExample_caseI_recovers_p_q_n`: wrap-around in
     a linear progression recovers the prime modulus `q` itself (recovering `Q = 29`, `P = 5`,
     and `n = 3` directly from the paper's `3 × 3` subbox).

4. **Case III partial-compromise bounds (Section 3.3)**:
   - `caseIII_layer3_reveals_exact_coords`: breaking Layer 3 alone reveals exact local coordinates.
   - `caseIII_layer1_bounds_keyspace`: breaking Layer 1 alone restricts all session keys to
     `≤ 36` known values and Layer 2 to `(7 - k) ^ 2` choices (`16`, `9`, or `4` for `k = 3, 4, 5`).

## Main results

- `Papers.arxiv_1201_5443.two_ciphertexts_reveal_displacement`
- `Papers.arxiv_1201_5443.zero_layer_spanning_recovers_layer3`
- `Papers.arxiv_1201_5443.not_perfectlySecret_twoMessage_of_pure`
- `Papers.arxiv_1201_5443.not_perfectlySecret_caseII`
- `Papers.arxiv_1201_5443.not_perfectlySecret_caseII_shannon`
- `Papers.arxiv_1201_5443.caseII_corner_unique_recovery`
- `Papers.arxiv_1201_5443.caseII_compatibleOffsets_card_eq`
- `Papers.arxiv_1201_5443.caseII_two_ciphertext_total_break`
- `Papers.arxiv_1201_5443.caseI_recover_p_and_n_mod_q`
- `Papers.arxiv_1201_5443.caseI_recovers_all_linear_rows`
- `Papers.arxiv_1201_5443.caseI_recovers_full_s1Box`
- `Papers.arxiv_1201_5443.caseI_wraparound_recovers_modulus`
- `Papers.arxiv_1201_5443.paperExample_caseI_recovers_p_q_n`
- `Papers.arxiv_1201_5443.caseIII_layer3_reveals_exact_coords`
- `Papers.arxiv_1201_5443.caseIII_layer1_bounds_keyspace`
-/

public section

namespace Papers.arxiv_1201_5443

open Cslib.Crypto.Protocols.PerfectSecrecy

/-! ### Part A: Zero-Layer Leakage from Public `S2` Injectivity -/

/-- With zero layers compromised, any transmitted ciphertext `s2Subbox w₂ i j` publicly reveals
its exact global `S2` coordinates `(w₂.rowAt i, w₂.colAt j)`. -/
theorem ciphertext_reveals_global_coords {k : ℕ} (w₂ : SubboxOffset k) (i j : Fin k) :
    decodeS2GlobalPos? (s2Subbox w₂ i j) = some (w₂.rowAt i, w₂.colAt j) := by
  rw [s2Subbox_apply, decodeS2GlobalPos?_s2Box]

/-- With zero layers compromised, any two ciphertexts from the same session reveal both
plaintext equality and the exact signed 2D displacement `(i₁ - i₂, j₁ - j₂)` inside the
secret `k × k` subbox. -/
theorem two_ciphertexts_reveal_displacement {k : ℕ} (w₂ : SubboxOffset k)
    (i₁ j₁ i₂ j₂ : Fin k) :
    ((w₂.rowAt i₁).val : ℤ) - ((w₂.rowAt i₂).val : ℤ) = (i₁.val : ℤ) - (i₂.val : ℤ) ∧
    ((w₂.colAt j₁).val : ℤ) - ((w₂.colAt j₂).val : ℤ) = (j₁.val : ℤ) - (j₂.val : ℤ) ∧
    (s2Subbox w₂ i₁ j₁ = s2Subbox w₂ i₂ j₂ ↔ (i₁, j₁) = (i₂, j₂)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [SubboxOffset.rowAt_val, Nat.cast_add]; ring
  · simp only [SubboxOffset.colAt_val, Nat.cast_add]; ring
  · exact ⟨fun h ↦ s2Subbox_injective w₂ h, fun h ↦ by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl⟩

/-- Zero-layer full Layer-3 recovery from spanning ciphertexts: if a session transmits two
ciphertexts attaining row span `k - 1` and column span `k - 1` (e.g., top-left and bottom-right
of any `k × k` subbox), then the Layer-3 offset `w₂` is uniquely determined from the public
ciphertexts alone. -/
theorem zero_layer_spanning_recovers_layer3 {k : ℕ} (hk : 1 ≤ k)
    (w₂ w₂' : SubboxOffset k)
    (p₁ p₂ : Fin k × Fin k)
    (h₁ : s2Subbox w₂' p₁.1 p₁.2 = s2Subbox w₂ ⟨0, hk⟩ ⟨0, hk⟩)
    (h₂ : s2Subbox w₂' p₂.1 p₂.2 = s2Subbox w₂ ⟨k - 1, by omega⟩ ⟨k - 1, by omega⟩) :
    w₂' = w₂ := by
  rw [s2Subbox_apply, s2Subbox_apply, s2Box_eq_iff] at h₁ h₂
  have hr₁ := congrArg Fin.val h₁.1
  have hc₁ := congrArg Fin.val h₁.2
  have hr₂ := congrArg Fin.val h₂.1
  have hc₂ := congrArg Fin.val h₂.2
  simp only [SubboxOffset.rowAt_val, SubboxOffset.colAt_val] at hr₁ hc₁ hr₂ hc₂
  have hp₁r := p₁.1.isLt
  have hp₁c := p₁.2.isLt
  have hp₂r := p₂.1.isLt
  have hp₂c := p₂.2.isLt
  ext <;> omega

private theorem mem_support_ciphertextDist_iff {M K C : Type}
    (scheme : EncScheme M K C) (m : M) (c : C) :
    c ∈ (scheme.ciphertextDist m).support ↔
      ∃ k ∈ scheme.gen.support, c ∈ (scheme.enc k m).support :=
  PMF.mem_support_bind_iff scheme.gen (fun k ↦ scheme.enc k m) c

/-- No deterministic encryption scheme over a nontrivial message space achieves two-message
perfect secrecy when the same session key is reused for two messages. -/
theorem not_perfectlySecret_twoMessage_of_pure {M K C : Type} [Nontrivial M]
    (gen : PMF K) (enc : K → M → C) (dec : K → C → M)
    (h : ∀ key, Function.LeftInverse (dec key) (enc key)) :
    ¬ (twoMessageScheme gen enc dec h).PerfectlySecret := by
  intro hPS
  have hCI := (EncScheme.perfectlySecret_iff_ciphertextIndist _).mp hPS
  obtain ⟨m₀, m₁, hne⟩ := exists_pair_ne M
  obtain ⟨k₀, hk₀⟩ := gen.support_nonempty
  set c₀ := enc k₀ m₀
  have hmem₀ : (c₀, c₀) ∈ ((twoMessageScheme gen enc dec h).ciphertextDist (m₀, m₀)).support := by
    rw [mem_support_ciphertextDist_iff]
    exact ⟨k₀, by simpa using hk₀, by simp [c₀]⟩
  have hmem₁ : (c₀, c₀) ∈ ((twoMessageScheme gen enc dec h).ciphertextDist (m₀, m₁)).support := by
    rw [← hCI (m₀, m₀) (m₀, m₁)]
    exact hmem₀
  rw [mem_support_ciphertextDist_iff] at hmem₁
  rcases hmem₁ with ⟨k, _, hpair⟩
  rw [twoMessageScheme_enc, PMF.mem_support_pure_iff, Prod.mk.injEq] at hpair
  have henc : enc k m₀ = enc k m₁ := hpair.1.symm.trans hpair.2
  exact hne ((h k m₀).symm.trans (congrArg (dec k) henc |>.trans (h k m₁)))

/-! ### Part B: Refutation of Section 3.2 (Case II) -/

/-- **Main Case II Refutation of Section 3.2**:
Under Case II (Layer 1 and Layer 2 compromised, Layer 3 secret), for every subbox size
`2 ≤ k ≤ 6` (in particular every paper size `k ∈ {3, 4, 5}`), every duplicate-free `S1`
subbox `w₁`, and **every** probability distribution `gen : PMF (SubboxOffset k)` on Layer 3,
the DSKE session encryption scheme `dskeCaseIIScheme` is **never** `PerfectlySecret`. -/
theorem not_perfectlySecret_caseII {p q n k : ℕ} (w₁ : SubboxOffset k)
    (hInj : Function.Injective (Function.uncurry (s1Subbox p q n w₁)))
    (hk₂ : 2 ≤ k) (gen : PMF (SubboxOffset k)) :
    ¬ (dskeCaseIIScheme w₁ hInj (by omega) gen).PerfectlySecret := by
  classical
  intro hPS
  have hCI := (EncScheme.perfectlySecret_iff_ciphertextIndist _).mp hPS
  obtain ⟨w₀, hw₀⟩ := gen.support_nonempty
  set S : Finset (SubboxOffset k) := Finset.univ.filter fun w ↦ w ∈ gen.support
  have hS : S.Nonempty := ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hw₀⟩⟩
  obtain ⟨wmin, hwminS, hwmin_le⟩ := Finset.exists_min_image S (fun w ↦ w.row.val) hS
  have hwmin_supp : wmin ∈ gen.support := (Finset.mem_filter.mp hwminS).2
  let m₀ := keyAlphabetPosEquiv hInj (⟨0, by omega⟩, ⟨0, by omega⟩)
  let m₁ := keyAlphabetPosEquiv hInj (⟨1, by omega⟩, ⟨0, by omega⟩)
  let cStar := s2Subbox wmin ⟨0, by omega⟩ ⟨0, by omega⟩
  have hmem₀ : cStar ∈
      ((dskeCaseIIScheme w₁ hInj (by omega) gen).ciphertextDist m₀).support := by
    rw [mem_support_ciphertextDist_iff]
    refine ⟨wmin, by simpa using hwmin_supp, ?_⟩
    rw [dskeCaseIIScheme_enc, PMF.mem_support_pure_iff, dskeEncrypt_keyAlphabetPosEquiv]
  have hmem₁ : cStar ∈
      ((dskeCaseIIScheme w₁ hInj (by omega) gen).ciphertextDist m₁).support := by
    rw [← hCI m₀ m₁]
    exact hmem₀
  rw [mem_support_ciphertextDist_iff] at hmem₁
  rcases hmem₁ with ⟨w, hw_supp, hcw⟩
  rw [dskeCaseIIScheme_gen] at hw_supp
  rw [dskeCaseIIScheme_enc, PMF.mem_support_pure_iff, dskeEncrypt_keyAlphabetPosEquiv] at hcw
  dsimp only [cStar] at hcw
  rw [s2Subbox_apply, s2Subbox_apply, s2Box_eq_iff] at hcw
  have hrow := congrArg Fin.val hcw.1
  simp only [SubboxOffset.rowAt_val] at hrow
  have hle : wmin.row.val ≤ w.row.val :=
    hwmin_le w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_supp⟩)
  omega

/-- Direct Shannon key-space refutation of Case II for `k ∈ {4, 5, 6}` via
`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.perfectlySecret_keySpace_ge`:
the `k ^ 2` plaintexts strictly outnumber the `(7 - k) ^ 2` possible Layer-3 windows. -/
theorem not_perfectlySecret_caseII_shannon {p q n k : ℕ} (w₁ : SubboxOffset k)
    (hInj : Function.Injective (Function.uncurry (s1Subbox p q n w₁)))
    (hk₄ : 4 ≤ k) (gen : PMF (SubboxOffset k)) :
    ¬ (dskeCaseIIScheme w₁ hInj (by omega) gen).PerfectlySecret := by
  have hk₆ : k ≤ 6 := by have := w₁.row_add_le; omega
  intro hPS
  have hle := EncScheme.perfectlySecret_keySpace_ge _ hPS
  rw [card_keyAlphabet_eq hInj, Nat.card_eq_fintype_card,
    SubboxOffset.card_eq (by omega) hk₆] at hle
  have : (7 - k) ^ 2 < k ^ 2 := by
    interval_cases k <;> decide
  omega

/-- Single-ciphertext corner break under Case II (Section 3.2):
if the observed ciphertext is any of the four corners of `S2` — `0x1a` at `(0, 0)`,
`0x6a` at `(0, 5)`, `0x6f` at `(5, 0)`, or `0xbf` at `(5, 5)` — then both the Layer-3
offset `w₂` and the local plaintext coordinates `(i, j)` are uniquely determined from
that single ciphertext alone. -/
theorem caseII_corner_unique_recovery {k : ℕ}
    (w₂ : SubboxOffset k) (i j : Fin k) :
    (s2Subbox w₂ i j = s2Box 0 0 →
      w₂.row.val = 0 ∧ w₂.col.val = 0 ∧ i.val = 0 ∧ j.val = 0) ∧
    (s2Subbox w₂ i j = s2Box 0 5 →
      w₂.row.val = 0 ∧ w₂.col.val = 6 - k ∧ i.val = 0 ∧ j.val = k - 1) ∧
    (s2Subbox w₂ i j = s2Box 5 0 →
      w₂.row.val = 6 - k ∧ w₂.col.val = 0 ∧ i.val = k - 1 ∧ j.val = 0) ∧
    (s2Subbox w₂ i j = s2Box 5 5 →
      w₂.row.val = 6 - k ∧ w₂.col.val = 6 - k ∧ i.val = k - 1 ∧ j.val = k - 1) := by
  have hrw := w₂.row_add_le
  have hcw := w₂.col_add_le
  have hi := i.isLt
  have hj := j.isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    rw [s2Subbox_apply, s2Box_eq_iff] at h
    have hr := congrArg Fin.val h.1
    have hc := congrArg Fin.val h.2
    simp only [SubboxOffset.rowAt_val, SubboxOffset.colAt_val] at hr hc
    omega
  · intro h
    rw [s2Subbox_apply, s2Box_eq_iff] at h
    have hr := congrArg Fin.val h.1
    have hc := congrArg Fin.val h.2
    simp only [SubboxOffset.rowAt_val, SubboxOffset.colAt_val] at hr hc
    omega
  · intro h
    rw [s2Subbox_apply, s2Box_eq_iff] at h
    have hr := congrArg Fin.val h.1
    have hc := congrArg Fin.val h.2
    simp only [SubboxOffset.rowAt_val, SubboxOffset.colAt_val] at hr hc
    omega
  · intro h
    rw [s2Subbox_apply, s2Box_eq_iff] at h
    have hr := congrArg Fin.val h.1
    have hc := congrArg Fin.val h.2
    simp only [SubboxOffset.rowAt_val, SubboxOffset.colAt_val] at hr hc
    omega

/-- The set of Layer-3 `k × k` offsets compatible with an observed ciphertext `c : Fin 256`. -/
def compatibleOffsets (k : ℕ) (c : Fin 256) : Finset (SubboxOffset k) :=
  Finset.univ.filter fun w₂ ↦ (decodeS2Pos? w₂ c).isSome

/-- A Layer-3 offset `w₂` lies in `compatibleOffsets k (s2Box r col)` iff `w₂` covers `(r, col)`. -/
theorem mem_compatibleOffsets_s2Box_iff {k : ℕ} (w₂ : SubboxOffset k) (r col : Fin 6) :
    w₂ ∈ compatibleOffsets k (s2Box r col) ↔
      (w₂.row.val ≤ r.val ∧ r.val < w₂.row.val + k) ∧
      (w₂.col.val ≤ col.val ∧ col.val < w₂.col.val + k) := by
  simp only [compatibleOffsets, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨⟨i, j⟩, hij⟩ := Option.isSome_iff_exists.mp h
    have hs := s2Subbox_of_decodeS2Pos?_eq_some hij
    rw [s2Subbox_apply, s2Box_eq_iff] at hs
    have hr := congrArg Fin.val hs.1
    have hc := congrArg Fin.val hs.2
    simp only [SubboxOffset.rowAt_val, SubboxOffset.colAt_val] at hr hc
    have hi := i.isLt
    have hj := j.isLt
    omega
  · rintro ⟨⟨hr₁, hr₂⟩, ⟨hc₁, hc₂⟩⟩
    let i : Fin k := ⟨r.val - w₂.row.val, by omega⟩
    let j : Fin k := ⟨col.val - w₂.col.val, by omega⟩
    have hs : s2Subbox w₂ i j = s2Box r col := by
      rw [s2Subbox_apply]
      congr 1 <;> (apply Fin.ext; simp [i, j]; omega)
    rw [← hs, decodeS2Pos?_s2Subbox]
    rfl

private theorem card_row_interval {k : ℕ} (hk₁ : 1 ≤ k) (hk₆ : k ≤ 6) (r : Fin 6) :
    (Finset.univ.filter fun a : Fin (7 - k) ↦ a.val ≤ r.val ∧ r.val < a.val + k).card =
      min r.val (6 - k) + 1 - (r.val + 1 - k) := by
  have hr := r.isLt
  have hbi : (Finset.univ.filter fun a : Fin (7 - k) ↦ a.val ≤ r.val ∧ r.val < a.val + k).card =
      (Finset.Icc (r.val + 1 - k) (min r.val (6 - k))).card := by
    refine Finset.card_bij (fun a _ ↦ a.val) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp only [Finset.mem_Icc]
      have haLt := a.isLt
      omega
    · intro a₁ _ a₂ _ h
      exact Fin.ext h
    · intro b hb
      simp only [Finset.mem_Icc] at hb
      refine ⟨⟨b, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  rw [hbi, Nat.card_Icc]

/-- Exact candidate count for Case II single-ciphertext ambiguity: for `1 ≤ k ≤ 6` and any
`S2` entry `s2Box r col`, the number of compatible contiguous `k × k` Layer-3 subboxes is
`(min r (6 - k) + 1 - (r + 1 - k)) * (min col (6 - k) + 1 - (col + 1 - k))`. -/
theorem caseII_compatibleOffsets_card_eq {k : ℕ} (hk₁ : 1 ≤ k) (hk₆ : k ≤ 6) (r col : Fin 6) :
    (compatibleOffsets k (s2Box r col)).card =
      (min r.val (6 - k) + 1 - (r.val + 1 - k)) *
      (min col.val (6 - k) + 1 - (col.val + 1 - k)) := by
  let e := SubboxOffset.equivFinProd hk₁ hk₆
  let R := Finset.univ.filter fun a : Fin (7 - k) ↦ a.val ≤ r.val ∧ r.val < a.val + k
  let C := Finset.univ.filter fun b : Fin (7 - k) ↦ b.val ≤ col.val ∧ col.val < b.val + k
  have hbij : (compatibleOffsets k (s2Box r col)).card = (R ×ˢ C).card := by
    refine Finset.card_bij (fun w _ ↦ e w) ?_ ?_ ?_
    · intro w hw
      rw [mem_compatibleOffsets_s2Box_iff] at hw
      simp only [Finset.mem_product, R, C, Finset.mem_filter, Finset.mem_univ, true_and, e,
        SubboxOffset.equivFinProd_fst_val, SubboxOffset.equivFinProd_snd_val]
      exact hw
    · intro w₁ _ w₂ _ h
      exact e.injective h
    · intro p hp
      simp only [Finset.mem_product, R, C, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      rw [mem_compatibleOffsets_s2Box_iff]
      simp only [e, SubboxOffset.equivFinProd_symm_row_val,
        SubboxOffset.equivFinProd_symm_col_val]
      exact hp
  rw [hbij, Finset.card_product, card_row_interval hk₁ hk₆ r, card_row_interval hk₁ hk₆ col]

/-- For `k = 4`, every ciphertext leaves at most `9` of the `16` plaintexts possible
under Case II. -/
theorem caseII_compatibleOffsets_card_k4_le (c : Fin 256) :
    (compatibleOffsets 4 c).card ≤ 9 := by
  calc (compatibleOffsets 4 c).card
      ≤ Fintype.card (SubboxOffset 4) := Finset.card_le_univ _
    _ = 9 := by rw [SubboxOffset.card_eq (by omega) (by omega)]; decide

/-- For `k = 5`, every ciphertext leaves at most `4` of the `25` plaintexts possible
under Case II. -/
theorem caseII_compatibleOffsets_card_k5_le (c : Fin 256) :
    (compatibleOffsets 5 c).card ≤ 4 := by
  calc (compatibleOffsets 5 c).card
      ≤ Fintype.card (SubboxOffset 5) := Finset.card_le_univ _
    _ = 4 := by rw [SubboxOffset.card_eq (by omega) (by omega)]; decide

/-- In the paper's `3 × 3` worked example (Section 2), observing `0x3b = S2(1, 1)` leaves
only `4` of `9` candidate Layer-3 offsets. -/
theorem caseII_paperExample_3b_card :
    (compatibleOffsets 3 (s2Box 1 1)).card = 4 := by
  rw [caseII_compatibleOffsets_card_eq (by omega) (by omega)]
  decide

/-- In the paper's Section 3.1 example, observing `0x4c = S2(2, 1)` leaves
only `6` of `9` candidate Layer-3 offsets. -/
theorem caseII_paperExample_4c_card :
    (compatibleOffsets 3 (s2Box 2 1)).card = 6 := by
  rw [caseII_compatibleOffsets_card_eq (by omega) (by omega)]
  decide

/-- Positive sharpness counterpart for `k = 3`: for the central `S2` cell `0x5c = S2(2, 2)`,
all 9 local positions `(i, j) : Fin 3 × Fin 3` are simultaneously consistent with observing `0x5c`
under Case II. -/
theorem caseII_interior_5c_full_ambiguity (i j : Fin 3) :
    ∃ w₂ : SubboxOffset 3, s2Subbox w₂ i j = s2Box 2 2 := by
  refine ⟨⟨⟨2 - i.val, by omega⟩, ⟨2 - j.val, by omega⟩,
    by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
  rw [s2Subbox_apply]
  congr 1 <;> (apply Fin.ext; simp; omega)

/-- Two-ciphertext total break of Case II on every valid `k × k` subbox (including completely
interior subboxes such as the paper's `(1, 1)`): observing the top-left and bottom-right
ciphertexts uniquely recovers Layer 3 `w₂` and therefore decrypts every ciphertext in the
session. -/
theorem caseII_two_ciphertext_total_break {p q n k : ℕ} (hk : 1 ≤ k)
    (w₁ w₂ w₂' : SubboxOffset k)
    (p₁ p₂ : Fin k × Fin k)
    (h₁ : s2Subbox w₂' p₁.1 p₁.2 = s2Subbox w₂ ⟨0, hk⟩ ⟨0, hk⟩)
    (h₂ : s2Subbox w₂' p₂.1 p₂.2 = s2Subbox w₂ ⟨k - 1, by omega⟩ ⟨k - 1, by omega⟩) :
    w₂' = w₂ ∧ ∀ c : Fin 256, decodeKey? p q n w₁ w₂' c = decodeKey? p q n w₁ w₂ c := by
  have hw := zero_layer_spanning_recovers_layer3 hk w₂ w₂' p₁ p₂ h₁ h₂
  exact ⟨hw, fun c ↦ by rw [hw]⟩

/-! ### Part C: Algebraic Layer-1 Recovery under Section 3.1 (Case I) -/

/-- Closed-form algebraic extractor recovering `(p : ZMod q)` solely from the Layer-2 row index
`row` and the `k × k` subbox matrix `B` (`3 ≤ k`). -/
def recoverPModQ {q k : ℕ} (hk₃ : 3 ≤ k) (row : Fin 6)
    (B : Matrix (Fin k) (Fin k) (ZMod q)) : ZMod q :=
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  match row.val with
  | 0 => (2 : ZMod q)⁻¹ * (B i1 i0 + B i2 i0)
  | 1 => B i2 i1 - B i2 i0
  | 2 => B i1 i1 - B i1 i0
  | _ => B i0 i1 - B i0 i0

/-- Closed-form algebraic extractor recovering `(n : ZMod q)` solely from the Layer-2 row index
`row` and the `k × k` subbox matrix `B` (`3 ≤ k`). -/
def recoverNModQ {q k : ℕ} (hk₃ : 3 ≤ k) (row : Fin 6)
    (B : Matrix (Fin k) (Fin k) (ZMod q)) : ZMod q :=
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  match row.val with
  | 0 => B i2 i1 - B i2 i0
  | 1 => B i1 i1 - B i1 i0
  | 2 => B i0 i1 - B i0 i0
  | _ => (2 : ZMod q)⁻¹ * (B i2 i0 - B i0 i0)

private theorem two_inv_mul_two {q : ℕ} (hq2 : Nat.Coprime 2 q) (x : ZMod q) :
    (2 : ZMod q)⁻¹ * ((x : ZMod q) + x) = x := by
  have h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one 2 hq2
  calc (2 : ZMod q)⁻¹ * (x + x)
      = ((2 : ZMod q) * (2 : ZMod q)⁻¹) * x := by ring
    _ = x := by rw [h2, one_mul]

/-- **Main Case I Algebraic Layer-1 Recovery Theorem (Section 3.1)**:
For every odd modulus `q` (`Nat.Coprime 2 q`, in particular every odd prime `q`), every
`3 ≤ k ≤ 6` (covering all paper sizes `k ∈ {3, 4, 5}`), and every contiguous Layer-2 offset
`w₁ : SubboxOffset k`, the explicit extractors `recoverPModQ` and `recoverNModQ` recover
`(p : ZMod q)` and `(n : ZMod q)` exactly from `w₁.row` and `s1Subbox p q n w₁` alone
(independent of `w₁.col`). -/
theorem caseI_recover_p_and_n_mod_q {p q n k : ℕ} (hq2 : Nat.Coprime 2 q)
    (hk₃ : 3 ≤ k) (w₁ : SubboxOffset k) :
    recoverPModQ hk₃ w₁.row (s1Subbox p q n w₁) = (p : ZMod q) ∧
    recoverNModQ hk₃ w₁.row (s1Subbox p q n w₁) = (n : ZMod q) := by
  have hrowLe : w₁.row.val ≤ 3 := by have := w₁.row_add_le; omega
  have hcol1 : (w₁.colAt ⟨1, by omega⟩).val = (w₁.colAt ⟨0, by omega⟩).val + 1 := by
    simp [SubboxOffset.colAt_val]
  have hrCase : w₁.row.val = 0 ∨ w₁.row.val = 1 ∨ w₁.row.val = 2 ∨ w₁.row.val = 3 := by omega
  rcases hrCase with hr0 | hr1 | hr2 | hr3
  · have h1 : w₁.rowAt ⟨1, by omega⟩ = 1 := by apply Fin.ext; simp [SubboxOffset.rowAt_val, hr0]
    have h2 : w₁.rowAt ⟨2, by omega⟩ = 2 := by apply Fin.ext; simp [SubboxOffset.rowAt_val, hr0]
    refine ⟨?_, ?_⟩
    · simp only [recoverPModQ, hr0, s1Subbox_apply, h1, h2, s1Box_row1, s1Box_row2]
      have hsum : ((p : ZMod q) - (((w₁.colAt ⟨0, by omega⟩).val + 1 : ℕ) : ZMod q) * (n : ZMod q))
          + ((p : ZMod q) + (((w₁.colAt ⟨0, by omega⟩).val + 1 : ℕ) : ZMod q) * (n : ZMod q))
          = (p : ZMod q) + (p : ZMod q) := by ring
      rw [hsum, two_inv_mul_two hq2]
    · simp only [recoverNModQ, hr0, s1Subbox_apply, h2, s1Box_row2, hcol1]
      push_cast
      ring
  · have h1 : w₁.rowAt ⟨1, by omega⟩ = 2 := by apply Fin.ext; simp [SubboxOffset.rowAt_val, hr1]
    have h2 : w₁.rowAt ⟨2, by omega⟩ = 3 := by apply Fin.ext; simp [SubboxOffset.rowAt_val, hr1]
    refine ⟨?_, ?_⟩
    · simp only [recoverPModQ, hr1, s1Subbox_apply, h2, s1Box_row3, hcol1]
      push_cast
      ring
    · simp only [recoverNModQ, hr1, s1Subbox_apply, h1, s1Box_row2, hcol1]
      push_cast
      ring
  · have h0 : w₁.rowAt ⟨0, by omega⟩ = 2 := by apply Fin.ext; simp [SubboxOffset.rowAt_val, hr2]
    have h1 : w₁.rowAt ⟨1, by omega⟩ = 3 := by apply Fin.ext; simp [SubboxOffset.rowAt_val, hr2]
    refine ⟨?_, ?_⟩
    · simp only [recoverPModQ, hr2, s1Subbox_apply, h1, s1Box_row3, hcol1]
      push_cast
      ring
    · simp only [recoverNModQ, hr2, s1Subbox_apply, h0, s1Box_row2, hcol1]
      push_cast
      ring
  · have h0 : w₁.rowAt ⟨0, by omega⟩ = 3 := by apply Fin.ext; simp [SubboxOffset.rowAt_val, hr3]
    have h2 : w₁.rowAt ⟨2, by omega⟩ = 5 := by apply Fin.ext; simp [SubboxOffset.rowAt_val, hr3]
    refine ⟨?_, ?_⟩
    · simp only [recoverPModQ, hr3, s1Subbox_apply, h0, s1Box_row3, hcol1]
      push_cast
      ring
    · simp only [recoverNModQ, hr3, s1Subbox_apply, h0, h2, s1Box_row3, s1Box_row5]
      have hdiff : ((((w₁.colAt ⟨0, by omega⟩).val + 2 : ℕ) : ZMod q) * (p : ZMod q) + (n : ZMod q))
          - ((((w₁.colAt ⟨0, by omega⟩).val + 2 : ℕ) : ZMod q) * (p : ZMod q) - (n : ZMod q))
          = (n : ZMod q) + (n : ZMod q) := by ring
      rw [hdiff, two_inv_mul_two hq2]

/-- Consequence of Case I compromise: for any odd modulus `q` and any `3 ≤ k ≤ 6`,
a single Layer-2 subbox uniquely determines all 30 entries of the linear rows (Rows 1–5)
of the entire long-term `6 × 6` box `S1`. -/
theorem caseI_recovers_all_linear_rows {p p' q n n' k : ℕ} (hq2 : Nat.Coprime 2 q)
    (hk₃ : 3 ≤ k) (w₁ : SubboxOffset k)
    (hsub : s1Subbox p' q n' w₁ = s1Subbox p q n w₁) :
    ∀ (i j : Fin 6), i ≠ 0 → s1Box p' q n' i j = s1Box p q n i j := by
  have h1 := caseI_recover_p_and_n_mod_q (p := p) (n := n) hq2 hk₃ w₁
  have h2 := caseI_recover_p_and_n_mod_q (p := p') (n := n') hq2 hk₃ w₁
  have hp : (p' : ZMod q) = (p : ZMod q) := by rw [← h2.1, hsub, h1.1]
  have hn : (n' : ZMod q) = (n : ZMod q) := by rw [← h2.2, hsub, h1.2]
  intro i j hi0
  fin_cases i
  · exact absurd rfl hi0
  · change s1Box p' q n' 1 j = s1Box p q n 1 j; simp only [s1Box_row1, hp, hn]
  · change s1Box p' q n' 2 j = s1Box p q n 2 j; simp only [s1Box_row2, hp, hn]
  · change s1Box p' q n' 3 j = s1Box p q n 3 j; simp only [s1Box_row3, hp, hn]
  · change s1Box p' q n' 4 j = s1Box p q n 4 j; simp only [s1Box_row4, hp, hn]
  · change s1Box p' q n' 5 j = s1Box p q n 5 j; simp only [s1Box_row5, hp, hn]

/-- When the small secret `n` satisfies `n < q` (and `n' < q`), compromising a single
Layer-2 subbox uniquely determines all 36 entries of the entire long-term Layer-1 box `S1`. -/
theorem caseI_recovers_full_s1Box {p p' q n n' k : ℕ} (hq2 : Nat.Coprime 2 q)
    (hk₃ : 3 ≤ k) (w₁ : SubboxOffset k) (hn : n < q) (hn' : n' < q)
    (hsub : s1Subbox p' q n' w₁ = s1Subbox p q n w₁) :
    s1Box p' q n' = s1Box p q n := by
  have h1 := caseI_recover_p_and_n_mod_q (p := p) (n := n) hq2 hk₃ w₁
  have h2 := caseI_recover_p_and_n_mod_q (p := p') (n := n') hq2 hk₃ w₁
  have hp : (p' : ZMod q) = (p : ZMod q) := by rw [← h2.1, hsub, h1.1]
  have hnc : (n' : ZMod q) = (n : ZMod q) := by rw [← h2.2, hsub, h1.2]
  have hneq : n' = n := by
    have hv := congrArg ZMod.val hnc
    rwa [ZMod.val_natCast_of_lt hn', ZMod.val_natCast_of_lt hn] at hv
  ext i j
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j = 0
    · subst hj0; simp only [s1Box_row0_zero, hp]
    · rw [s1Box_row0_of_ne_zero p' q n' hj0, s1Box_row0_of_ne_zero p q n hj0, hp, hneq]
  · exact caseI_recovers_all_linear_rows hq2 hk₃ w₁ hsub i j hi0

/-- Wrap-around modulus recovery: whenever three consecutive modular residues `a, b, c` in
an arithmetic progression with positive step `d < q` satisfy `a < b` (no wrap) and `c < b`
(wrap around `q`), the integer combination `(b - a) + (b - c)` equals `q` exactly, while
`b - a = d`. -/
theorem caseI_wraparound_recovers_modulus {a b c d q : ℕ}
    (hd : d < q) (hb : b = (a + d) % q) (hc : c = (b + d) % q)
    (hab : a < b) (hcb : c < b) :
    b - a = d ∧ (b - a) + (b - c) = q := by
  have hb_lt : b < q := hb ▸ Nat.mod_lt _ (by omega)
  have ha : a < q := lt_trans hab hb_lt
  have h1 : a + d < q := by
    by_contra hge
    push Not at hge
    have hmod : (a + d) % q = a + d - q := by
      have hsub := Nat.mod_eq_sub_mod hge
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
    omega
  have hb_eq : b = a + d := by rw [hb, Nat.mod_eq_of_lt h1]
  have h2 : q ≤ b + d := by
    by_contra hlt
    push Not at hlt
    have hc_eq : c = b + d := by rw [hc, Nat.mod_eq_of_lt hlt]
    omega
  have hc_eq : c = b + d - q := by
    rw [hc, Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Concrete Case I break on the paper's own `3 × 3` Layer-2 subbox (Section 2):
Row 2 gives `n = 20 - 17 = 3`, and Row 3 (`22, 27, 3`) wraps around modulo `Q`, directly
recovering `P = 27 - 22 = 5` and `Q = (27 - 22) + (27 - 3) = 29`. -/
theorem paperExample_caseI_recovers_p_q_n :
    (s1Subbox 5 29 3 paperLayer2 0 1).val - (s1Subbox 5 29 3 paperLayer2 0 0).val = 3 ∧
    (s1Subbox 5 29 3 paperLayer2 1 1).val - (s1Subbox 5 29 3 paperLayer2 1 0).val = 5 ∧
    ((s1Subbox 5 29 3 paperLayer2 1 1).val - (s1Subbox 5 29 3 paperLayer2 1 0).val) +
      ((s1Subbox 5 29 3 paperLayer2 1 1).val - (s1Subbox 5 29 3 paperLayer2 1 2).val) = 29 := by
  have h00 : s1Subbox 5 29 3 paperLayer2 0 0 = 17 := by
    rw [s1Subbox_apply]
    have hr : paperLayer2.rowAt 0 = 2 := by apply Fin.ext; simp [paperLayer2_row]
    have hc : paperLayer2.colAt 0 = 3 := by apply Fin.ext; simp [paperLayer2_col]
    rw [hr, hc]; exact paperExample_row2.2.2.2.1
  have h01 : s1Subbox 5 29 3 paperLayer2 0 1 = 20 := by
    rw [s1Subbox_apply]
    have hr : paperLayer2.rowAt 0 = 2 := by apply Fin.ext; simp [paperLayer2_row]
    have hc : paperLayer2.colAt 1 = 4 := by apply Fin.ext; simp [paperLayer2_col]
    rw [hr, hc]; exact paperExample_row2.2.2.2.2.1
  have h10 : s1Subbox 5 29 3 paperLayer2 1 0 = 22 := by
    rw [s1Subbox_apply]
    have hr : paperLayer2.rowAt 1 = 3 := by apply Fin.ext; simp [paperLayer2_row]
    have hc : paperLayer2.colAt 0 = 3 := by apply Fin.ext; simp [paperLayer2_col]
    rw [hr, hc]; exact paperExample_row3.2.2.2.1
  have h11 : s1Subbox 5 29 3 paperLayer2 1 1 = 27 := by
    rw [s1Subbox_apply]
    have hr : paperLayer2.rowAt 1 = 3 := by apply Fin.ext; simp [paperLayer2_row]
    have hc : paperLayer2.colAt 1 = 4 := by apply Fin.ext; simp [paperLayer2_col]
    rw [hr, hc]; exact paperExample_row3.2.2.2.2.1
  have h12 : s1Subbox 5 29 3 paperLayer2 1 2 = 3 := by
    rw [s1Subbox_apply]
    have hr : paperLayer2.rowAt 1 = 3 := by apply Fin.ext; simp [paperLayer2_row]
    have hc : paperLayer2.colAt 2 = 5 := by apply Fin.ext; simp [paperLayer2_col]
    rw [hr, hc]; exact paperExample_row3.2.2.2.2.2
  rw [h00, h01, h10, h11, h12]
  decide

/-! ### Part D: Case III Partial-Compromise Bounds (Section 3.3) and Non-Vacuity -/

/-- Under Case III when only Layer 3 is broken, every transmitted ciphertext uniquely reveals
the exact local subbox coordinates `(i, j)` of the plaintext key. -/
theorem caseIII_layer3_reveals_exact_coords {p q n k : ℕ} (w₁ : SubboxOffset k)
    (hInj : Function.Injective (Function.uncurry (s1Subbox p q n w₁)))
    (w₂ : SubboxOffset k) (m : KeyAlphabet p q n w₁) :
    decodeS2Pos? w₂ (dskeEncrypt w₁ hInj w₂ m) = some ((keyAlphabetPosEquiv hInj).symm m) := by
  obtain ⟨pos, rfl⟩ := (keyAlphabetPosEquiv hInj).surjective m
  rw [dskeEncrypt_keyAlphabetPosEquiv, decodeS2Pos?_s2Subbox, Equiv.symm_apply_apply]

/-- Under Case III when only Layer 1 `(p, q, n)` is broken, every plaintext key belongs to the
known image of `s1Box p q n` (size `≤ 36`), and combined with a known Layer-3 offset `w₂`
(recoverable with zero layers compromised from spanning ciphertexts), the set of candidate
plaintexts for any ciphertext `c` has cardinality at most `(7 - k) ^ 2` (`16`, `9`, or `4`
for `k = 3, 4, 5`). -/
theorem caseIII_layer1_bounds_keyspace {p q n k : ℕ} (hk₁ : 1 ≤ k)
    (w₂ : SubboxOffset k) (c : Fin 256) :
    (Finset.univ.image (Function.uncurry (s1Box p q n))).card ≤ 36 ∧
    (Finset.univ.image fun w₁ : SubboxOffset k ↦ decodeKey? p q n w₁ w₂ c).card ≤ (7 - k) ^ 2 := by
  have hk₆ : k ≤ 6 := by have := w₂.row_add_le; omega
  refine ⟨?_, ?_⟩
  · calc (Finset.univ.image (Function.uncurry (s1Box p q n))).card
        ≤ (Finset.univ : Finset (Fin 6 × Fin 6)).card := Finset.card_image_le
      _ = 36 := by decide
  · calc (Finset.univ.image fun w₁ : SubboxOffset k ↦ decodeKey? p q n w₁ w₂ c).card
        ≤ (Finset.univ : Finset (SubboxOffset k)).card := Finset.card_image_le
      _ = (7 - k) ^ 2 := SubboxOffset.card_eq hk₁ hk₆

/-- Joint non-vacuity witness for `not_perfectlySecret_caseII` across all valid paper box sizes
`k ∈ {3, 4, 5}` using the uniform distribution over Layer-3 offsets and prime parameters
`P = 17, Q = 89, n = 8`. -/
theorem caseII_refutation_nonvacuous {k : ℕ} (hk : ValidBoxSize k) :
    ∃ (cfg : SessionConfig k) (hk₁ : 1 ≤ k) (gen : PMF (SubboxOffset k)),
      ¬ (dskeCaseIIScheme cfg.layer2 cfg.layer2_inj hk₁ gen).PerfectlySecret := by
  have hk2 : 2 ≤ k := hk.two_le
  have hk6 : k ≤ 6 := hk.le_six
  have : Nonempty (SubboxOffset k) := SubboxOffset.nonempty_of_le hk6
  let cfg := largePrimeSessionConfig (SubboxOffset.topLeft hk6) (SubboxOffset.topLeft hk6)
  exact ⟨cfg, by omega, Cslib.Probability.PMF.uniformOfFintype (SubboxOffset k),
    not_perfectlySecret_caseII cfg.layer2 cfg.layer2_inj hk2 _⟩

end Papers.arxiv_1201_5443
