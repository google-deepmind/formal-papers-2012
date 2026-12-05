module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Allouch, Idriss Chana, Mostafa
   Belkasmi, "Iterative decoding of Generalized Parallel Concatenated Block codes using cyclic
   permutations", arXiv:1211.2960, https://arxiv.org/abs/1211.2960. Original paper copyright (c)
   2012 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1211_2960.ComponentDecoder
public import Papers.arxiv_1211_2960.GPCBCode
public import Papers.arxiv_1211_2960.SoleymaniSoftOutput

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterative Pyndiah–Soleymani Decoding of GPCB Codes and Codeword Equivariance

Formalization of Section 4.2 (Fig. 7) of Allouch, Chana, and Belkasmi, *Iterative decoding of
Generalized Parallel Concatenated Block codes using cyclic permutations* (`arXiv:1211.2960`,
`paper.md` lines 233–245):

1. Component SIHO decoder abstraction `ComponentSIHODecoder k r` pairing hard decisions with
   confidence values `Φ`, and a concrete canonical bounded-distance SIHO decoder `boundedDistSIHO`
   computing confidence via Equation (3) `Φ = f(Dist_dest)` (`destructiveDist`).
2. Component SISO extrinsic information `componentSISOExtrinsic` using Equation (12) without
   scaling factors `α` or `β` (`paper.md` lines 19, 182), and the full Pyndiah–Soleymani iterative
   GPCB turbo decoding loop (`gpcbHalfIter1`, `gpcbHalfIter2`, `gpcbTurboStep`,
   `gpcbTurboExtrinsic`, `gpcbTurboSoftOutput`, `gpcbTurboHardDecision`).
3. Zero-confidence pass-through (`gpcbTurboSoftOutput_zero_conf`), strict reliability reinforcement
   and zero-error recovery under correct component decoding (`gpcbTurbo_reinforces_correct`), and
   **BPSK codeword equivariance** (`gpcbTurbo_codeword_equivariant` and
   `gpcbTurbo_hammingDist_invariant`) proving that bit error counts are identical across all GPCB
   codewords, justifying all-zero codeword BER evaluation in Section 5.
4. Concrete unconditional non-degenerate witness on the `[20, 8]` Hamming-based GPCB code with
   `diagonalInterleaver`, `boundedDistSIHO` (`t = 1`), `4` turbo iterations, a nonzero codeword,
   and a corrupted received word.

## Main definitions

- `Papers.arxiv_1211_2960.ComponentSIHODecoder`, `boundedDistDecode`, `boundedDistSIHO`,
  `IsNonzeroCodewordEquivariant`
- `Papers.arxiv_1211_2960.componentSISOExtrinsic`, `gpcbDec1Input`, `gpcbHalfIter1`,
  `gpcbDec2Input`, `gpcbHalfIter2`, `gpcbTurboStep`, `gpcbTurboExtrinsic`,
  `gpcbTurboSoftOutput`, `gpcbTurboHardDecision`

## Main results

- `Papers.arxiv_1211_2960.boundedDistDecode_eq_of_unique`, `boundedDistSIHO_equivariant`
- `Papers.arxiv_1211_2960.gpcbTurboSoftOutput_zero_conf`
- `Papers.arxiv_1211_2960.gpcbTurbo_reinforces_correct`
- `Papers.arxiv_1211_2960.gpcbTurbo_codeword_equivariant`,
  `Papers.arxiv_1211_2960.gpcbTurbo_hammingDist_invariant`
- `Papers.arxiv_1211_2960.iterativeDecoding_hamming74_nonvacuity_witness`
-/

public section

namespace Papers.arxiv_1211_2960

open Finset Matrix TauCeti Coding CodingTheory

/-! ### Component SIHO Decoder and Concrete Bounded-Distance Realization -/

section ComponentSIHO

/-- A component soft-input hard-output (SIHO) decoder with confidence estimator for a systematic
`(k + r, k)` binary block code (Sections 2–3, `paper.md` lines 30–119). -/
@[ext]
structure ComponentSIHODecoder (k r : ℕ) where
  /-- Hard decision output word in `(Fin k ⊕ Fin r) → ZMod 2`. -/
  decode : (Fin k ⊕ Fin r → ℝ) → (Fin k ⊕ Fin r → ZMod 2)
  /-- Confidence value `Φ` associated to the decision (Equation (3), `Φ = f(Dist_dest)`). -/
  confidence : (Fin k ⊕ Fin r → ℝ) → ℝ

/-- A component SIHO decoder is codeword-equivariant off the measure-zero coordinate hyperplanes
`y i = 0` if modulating any coordinatewise-nonzero input `y` by a codeword `v ∈ C` translates the
hard decision by `+ v` and preserves the confidence value `Φ`. -/
def IsNonzeroCodewordEquivariant {k r : ℕ}
    (C : LinearCode (ZMod 2) (Fin k ⊕ Fin r)) (D : ComponentSIHODecoder k r) : Prop :=
  ∀ v ∈ C, ∀ y : Fin k ⊕ Fin r → ℝ, (∀ i, y i ≠ 0) →
    D.decode (bpskModulate v y) = v + D.decode y ∧
      D.confidence (bpskModulate v y) = D.confidence y

/-- Bounded-distance hard-decision component decoder for a binary linear code `C` with decoding
radius `t`: returns the unique codeword `c ∈ C` within Hamming distance `t` of
`hardDecision y`, falling back to `hardDecision y` if no
unique such codeword exists. -/
noncomputable def boundedDistDecode {k r : ℕ}
    (C : LinearCode (ZMod 2) (Fin k ⊕ Fin r)) (t : ℕ) (y : Fin k ⊕ Fin r → ℝ) :
    Fin k ⊕ Fin r → ZMod 2 := by
  classical
  let h := hardDecision y
  exact if hex : ∃! c : Fin k ⊕ Fin r → ZMod 2, c ∈ C ∧ hammingDist h c ≤ t then
    hex.choose
  else
    h

/-- Concrete component SIHO decoder pairing `boundedDistDecode C t` with destructive-distance
confidence `Φ = f(Dist_dest(y, bpskWord(d)))` (Equations (2)–(3), `paper.md` lines 106–119). -/
noncomputable def boundedDistSIHO {k r : ℕ}
    (C : LinearCode (ZMod 2) (Fin k ⊕ Fin r)) (t : ℕ) (f : ℝ → ℝ) :
    ComponentSIHODecoder k r where
  decode := boundedDistDecode C t
  confidence y := f (destructiveDist y (bpskWord (boundedDistDecode C t y)))

private lemma zmod2_add_self {ι : Type*} (v : ι → ZMod 2) : v + v = 0 := by
  ext i
  change v i + v i = 0
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul, h2, zero_mul]

private lemma zmod2_add_add_cancel_left {ι : Type*} (v x : ι → ZMod 2) : v + (v + x) = x := by
  rw [← add_assoc, zmod2_add_self, zero_add]

private lemma hammingDist_add_left_zmod2 {ι : Type*} [Fintype ι] (v x y : ι → ZMod 2) :
    hammingDist (v + x) (v + y) = hammingDist x y := by
  simp only [hammingDist, Pi.add_apply, ne_eq, add_right_inj]

/-- When `2 * t + 1 ≤ d_min(C)` and `hardDecision y` lies within Hamming distance `t` of a
codeword `c₀ ∈ C`, `boundedDistDecode C t y` recovers `c₀` exactly. -/
theorem boundedDistDecode_eq_of_unique {k r : ℕ}
    {C : LinearCode (ZMod 2) (Fin k ⊕ Fin r)} {t : ℕ}
    (hd : 2 * t + 1 ≤ (C : Set (Fin k ⊕ Fin r → ZMod 2)).hammingMinDist)
    {y : Fin k ⊕ Fin r → ℝ} {c₀ : Fin k ⊕ Fin r → ZMod 2}
    (hc₀ : c₀ ∈ C) (hdist : hammingDist (hardDecision y) c₀ ≤ t) :
    boundedDistDecode C t y = c₀ := by
  classical
  have hex : ∃! c : Fin k ⊕ Fin r → ZMod 2,
      c ∈ C ∧ hammingDist (hardDecision y) c ≤ t := by
    refine ⟨c₀, ⟨hc₀, hdist⟩, fun c ⟨hc, hcd⟩ ↦ ?_⟩
    exact TauCeti.eq_of_mem_hammingBall_of_two_mul_add_one_le_hammingMinDist hd hc hc₀
      (TauCeti.mem_hammingBall.mpr (by simpa [hammingDist_comm] using hcd))
      (TauCeti.mem_hammingBall.mpr (by simpa [hammingDist_comm] using hdist))
  unfold boundedDistDecode
  rw [dite_eq_left hex]
  exact hex.unique hex.choose_spec.1 ⟨hc₀, hdist⟩

/-- **Codeword equivariance of `boundedDistSIHO`**: for every binary linear code `C`, radius `t`,
and confidence profile `f`, `boundedDistSIHO C t f` is codeword-equivariant on all
coordinatewise-nonzero received blocks. -/
theorem boundedDistSIHO_equivariant {k r : ℕ}
    (C : LinearCode (ZMod 2) (Fin k ⊕ Fin r)) (t : ℕ) (f : ℝ → ℝ) :
    IsNonzeroCodewordEquivariant C (boundedDistSIHO C t f) := by
  classical
  intro v hv y hy
  have hhd : hardDecision (bpskModulate v y) =
      v + hardDecision y := by
    ext i
    simp only [hardDecision_apply, bpskModulate_apply, Pi.add_apply]
    exact hardDecisionBit_bpskSign_mul (v i) (hy i)
  have hdec : boundedDistDecode C t (bpskModulate v y) = v + boundedDistDecode C t y := by
    unfold boundedDistDecode
    rw [hhd]
    have hiff :
        (∃! c : Fin k ⊕ Fin r → ZMod 2,
            c ∈ C ∧ hammingDist (v + hardDecision y) c ≤ t) ↔
          (∃! c : Fin k ⊕ Fin r → ZMod 2,
            c ∈ C ∧ hammingDist (hardDecision y) c ≤ t) := by
      constructor
      · rintro ⟨c, ⟨hc, hcd⟩, huniq⟩
        refine ⟨v + c, ⟨C.add_mem hv hc, ?_⟩, fun c' ⟨hc', hcd'⟩ ↦ ?_⟩
        · rw [← hammingDist_add_left_zmod2 v, zmod2_add_add_cancel_left]
          exact hcd
        · have hcd'' : hammingDist (v + hardDecision y) (v + c') ≤ t := by
            rw [hammingDist_add_left_zmod2]
            exact hcd'
          have heq := huniq (v + c') ⟨C.add_mem hv hc', hcd''⟩
          calc c' = v + (v + c') := (zmod2_add_add_cancel_left v c').symm
            _ = v + c := by rw [heq]
      · rintro ⟨c, ⟨hc, hcd⟩, huniq⟩
        refine ⟨v + c, ⟨C.add_mem hv hc, by rw [hammingDist_add_left_zmod2]; exact hcd⟩,
          fun c' ⟨hc', hcd'⟩ ↦ ?_⟩
        have hcd'' : hammingDist (hardDecision y) (v + c') ≤ t := by
          rw [← hammingDist_add_left_zmod2 v, zmod2_add_add_cancel_left]
          exact hcd'
        have heq := huniq (v + c') ⟨C.add_mem hv hc', hcd''⟩
        calc c' = v + (v + c') := (zmod2_add_add_cancel_left v c').symm
          _ = v + c := by rw [heq]
    by_cases h1 : ∃! c : Fin k ⊕ Fin r → ZMod 2,
        c ∈ C ∧ hammingDist (hardDecision y) c ≤ t
    · have h2 := hiff.mpr h1
      rw [dite_eq_left h2, dite_eq_left h1]
      exact h2.unique h2.choose_spec.1
        ⟨C.add_mem hv h1.choose_spec.1.1,
          by rw [hammingDist_add_left_zmod2]; exact h1.choose_spec.1.2⟩
    · have h2 : ¬ ∃! c : Fin k ⊕ Fin r → ZMod 2,
          c ∈ C ∧ hammingDist (v + hardDecision y) c ≤ t :=
        fun h ↦ h1 (hiff.mp h)
      rw [dite_eq_right h2, dite_eq_right h1]
  refine ⟨hdec, ?_⟩
  change f (destructiveDist (bpskModulate v y)
      (bpskWord (boundedDistDecode C t (bpskModulate v y)))) =
    f (destructiveDist y (bpskWord (boundedDistDecode C t y)))
  rw [hdec, ← bpskModulate_bpskWord]
  congr 1
  have hmod1 : bpskModulate v y = fun i ↦ bpskWord v i * y i := by
    ext i; rw [bpskModulate_apply, bpskWord_apply]
  have hmod2 : bpskModulate v (bpskWord (boundedDistDecode C t y)) =
      fun i ↦ bpskWord v i * bpskWord (boundedDistDecode C t y) i := by
    ext i; simp only [bpskModulate_apply, bpskWord_apply]
  rw [hmod1, hmod2]
  exact destructiveDist_mul_bipolar (bpskWord v) y (bpskWord (boundedDistDecode C t y))
    (fun i ↦ by rw [bpskWord_apply]; exact bpskSign_eq_one_or_neg_one (v i))

end ComponentSIHO

/-! ### Pyndiah–Soleymani Iterative GPCB Turbo Decoder (Section 4.2, Fig. 7) -/

section GPCBTurboLoop

/-- Component SISO extrinsic output on systematic coordinate `j : Fin k`, applying Equation (12)
(`soleymaniExtrinsic`) directly without weighting factor `α` (`paper.md` lines 19, 182). -/
noncomputable def componentSISOExtrinsic {k r : ℕ} (D : ComponentSIHODecoder k r)
    (σ : ℝ) (y : Fin k ⊕ Fin r → ℝ) (j : Fin k) : ℝ :=
  soleymaniExtrinsic (y (Sum.inl j)) σ (D.confidence y) (bpskSign (D.decode y (Sum.inl j)))

/-- Input soft block to Component Decoder 1 on sub-block `m`, combining channel systematic values
plus prior extrinsic `w` with channel first-parity values (`paper.md` line 235). -/
def gpcbDec1Input {M k r₁ r₂ : ℕ} (r : GPCBCoord M k r₁ r₂ → ℝ)
    (w : Fin M × Fin k → ℝ) (m : Fin M) : Fin k ⊕ Fin r₁ → ℝ :=
  Sum.elim (fun j ↦ gpcbSys r (m, j) + w (m, j)) (fun j ↦ gpcbPar1 r (m, j))

/-- First half-iteration of the GPCB turbo decoder: applies Component Decoder 1 across all `M`
sub-blocks to generate extrinsic information `w₁` (`paper.md` lines 235–236). -/
noncomputable def gpcbHalfIter1 {M k r₁ r₂ : ℕ} (D₁ : ComponentSIHODecoder k r₁)
    (σ : ℝ) (r : GPCBCoord M k r₁ r₂ → ℝ) (w : Fin M × Fin k → ℝ) :
    Fin M × Fin k → ℝ :=
  fun p ↦ componentSISOExtrinsic D₁ σ (gpcbDec1Input r w p.1) p.2

/-- Input soft block to Component Decoder 2 on sub-block `m`, formed by interleaving the updated
systematic reliabilities `gpcbSys r + w₁` through `π` and pairing with channel second-parity
values (`paper.md` line 236). -/
def gpcbDec2Input {M k r₁ r₂ : ℕ} (π : Equiv.Perm (Fin M × Fin k))
    (r : GPCBCoord M k r₁ r₂ → ℝ) (w₁ : Fin M × Fin k → ℝ) (m : Fin M) :
    Fin k ⊕ Fin r₂ → ℝ :=
  Sum.elim (fun j ↦ gpcbSys r (π (m, j)) + w₁ (π (m, j))) (fun j ↦ gpcbPar2 r (m, j))

/-- Second half-iteration of the GPCB turbo decoder: applies Component Decoder 2 to the interleaved
systematic reliabilities and second parity bits, then de-interleaves via `π.symm` (`paper.md`
line 244). -/
noncomputable def gpcbHalfIter2 {M k r₁ r₂ : ℕ} (D₂ : ComponentSIHODecoder k r₂)
    (π : Equiv.Perm (Fin M × Fin k)) (σ : ℝ) (r : GPCBCoord M k r₁ r₂ → ℝ)
    (w₁ : Fin M × Fin k → ℝ) : Fin M × Fin k → ℝ :=
  fun p ↦ componentSISOExtrinsic D₂ σ (gpcbDec2Input π r w₁ (π.symm p).1) (π.symm p).2

/-- One complete turbo iteration (Decoder 1 followed by interleaving, Decoder 2, and
de-interleaving; Fig. 7, `paper.md` lines 235–244). -/
noncomputable def gpcbTurboStep {M k r₁ r₂ : ℕ}
    (D₁ : ComponentSIHODecoder k r₁) (D₂ : ComponentSIHODecoder k r₂)
    (π : Equiv.Perm (Fin M × Fin k)) (σ : ℝ) (r : GPCBCoord M k r₁ r₂ → ℝ)
    (w : Fin M × Fin k → ℝ) : Fin M × Fin k → ℝ :=
  gpcbHalfIter2 D₂ π σ r (gpcbHalfIter1 D₁ σ r w)

/-- Extrinsic information vector after `J` iterations of the GPCB turbo decoder starting from
zero a priori extrinsic information `w₀ = 0`. -/
noncomputable def gpcbTurboExtrinsic {M k r₁ r₂ : ℕ}
    (D₁ : ComponentSIHODecoder k r₁) (D₂ : ComponentSIHODecoder k r₂)
    (π : Equiv.Perm (Fin M × Fin k)) (σ : ℝ) (r : GPCBCoord M k r₁ r₂ → ℝ) (J : ℕ) :
    Fin M × Fin k → ℝ :=
  (gpcbTurboStep D₁ D₂ π σ r)^[J] 0

/-- Total updated systematic soft output `gpcbSys r + w_J` after `J` turbo iterations. -/
noncomputable def gpcbTurboSoftOutput {M k r₁ r₂ : ℕ}
    (D₁ : ComponentSIHODecoder k r₁) (D₂ : ComponentSIHODecoder k r₂)
    (π : Equiv.Perm (Fin M × Fin k)) (σ : ℝ) (r : GPCBCoord M k r₁ r₂ → ℝ) (J : ℕ) :
    Fin M × Fin k → ℝ :=
  gpcbSys r + gpcbTurboExtrinsic D₁ D₂ π σ r J

/-- Final hard decision on the `M * k` information bits after `J` turbo iterations. -/
noncomputable def gpcbTurboHardDecision {M k r₁ r₂ : ℕ}
    (D₁ : ComponentSIHODecoder k r₁) (D₂ : ComponentSIHODecoder k r₂)
    (π : Equiv.Perm (Fin M × Fin k)) (σ : ℝ) (r : GPCBCoord M k r₁ r₂ → ℝ) (J : ℕ) :
    Fin M × Fin k → ZMod 2 :=
  hardDecision (gpcbTurboSoftOutput D₁ D₂ π σ r J)

/-- At `J = 0` iterations, extrinsic information is `0`. -/
@[simp]
theorem gpcbTurboExtrinsic_zero {M k r₁ r₂ : ℕ}
    (D₁ : ComponentSIHODecoder k r₁) (D₂ : ComponentSIHODecoder k r₂)
    (π : Equiv.Perm (Fin M × Fin k)) (σ : ℝ) (r : GPCBCoord M k r₁ r₂ → ℝ) :
    gpcbTurboExtrinsic D₁ D₂ π σ r 0 = 0 := by
  rfl

/-- Iteration recurrence for `gpcbTurboExtrinsic`. -/
theorem gpcbTurboExtrinsic_succ {M k r₁ r₂ : ℕ}
    (D₁ : ComponentSIHODecoder k r₁) (D₂ : ComponentSIHODecoder k r₂)
    (π : Equiv.Perm (Fin M × Fin k)) (σ : ℝ) (r : GPCBCoord M k r₁ r₂ → ℝ) (J : ℕ) :
    gpcbTurboExtrinsic D₁ D₂ π σ r (J + 1) =
      gpcbTurboStep D₁ D₂ π σ r (gpcbTurboExtrinsic D₁ D₂ π σ r J) :=
  Function.iterate_succ_apply' _ J 0

/-- **Zero-confidence pass-through**: if the second component decoder outputs zero confidence
`Φ = 0`, then every turbo iteration produces identically zero extrinsic information and leaves the
soft output equal to the raw channel systematic observations `gpcbSys r`. -/
theorem gpcbTurboSoftOutput_zero_conf {M k r₁ r₂ : ℕ}
    (D₁ : ComponentSIHODecoder k r₁) (D₂ : ComponentSIHODecoder k r₂)
    (π : Equiv.Perm (Fin M × Fin k)) {σ : ℝ} (hσ : σ ≠ 0)
    (r : GPCBCoord M k r₁ r₂ → ℝ)
    (hconf₂ : ∀ y, D₂.confidence y = 0) (J : ℕ) :
    gpcbTurboExtrinsic D₁ D₂ π σ r J = 0 ∧
      gpcbTurboSoftOutput D₁ D₂ π σ r J = gpcbSys r := by
  have hextr : ∀ j, gpcbTurboExtrinsic D₁ D₂ π σ r j = 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j _ =>
      rw [gpcbTurboExtrinsic_succ]
      ext p
      unfold gpcbTurboStep gpcbHalfIter2 componentSISOExtrinsic
      rw [hconf₂]
      exact soleymaniExtrinsic_zero hσ
  refine ⟨hextr J, ?_⟩
  unfold gpcbTurboSoftOutput
  rw [hextr J, add_zero]

/-- **Strict reliability reinforcement and zero-error recovery**: if at iteration `J + 1` the
second component decoder recovers the true interleaved information bits `u ∘ π` with confidence
`0 < Φ < 1`, then the updated extrinsic information strictly reinforces `u` at every bit; if in
addition the channel systematic bits do not oppose `u`, the final hard decision recovers `u` with
zero errors. -/
theorem gpcbTurbo_reinforces_correct {M k r₁ r₂ : ℕ}
    (D₁ : ComponentSIHODecoder k r₁) (D₂ : ComponentSIHODecoder k r₂)
    (π : Equiv.Perm (Fin M × Fin k)) {σ : ℝ} (hσ : σ ≠ 0)
    (r : GPCBCoord M k r₁ r₂ → ℝ) (u : Fin M × Fin k → ZMod 2) (J : ℕ)
    (hdec₂ : ∀ m : Fin M, ∀ j : Fin k,
      D₂.decode (gpcbDec2Input π r (gpcbHalfIter1 D₁ σ r (gpcbTurboExtrinsic D₁ D₂ π σ r J)) m)
        (Sum.inl j) = u (π (m, j)))
    (hconf₂_pos : ∀ m : Fin M,
      0 < D₂.confidence
        (gpcbDec2Input π r (gpcbHalfIter1 D₁ σ r (gpcbTurboExtrinsic D₁ D₂ π σ r J)) m))
    (hconf₂_lt : ∀ m : Fin M,
      D₂.confidence
        (gpcbDec2Input π r (gpcbHalfIter1 D₁ σ r (gpcbTurboExtrinsic D₁ D₂ π σ r J)) m) < 1) :
    (∀ p : Fin M × Fin k, 0 < bpskSign (u p) * gpcbTurboExtrinsic D₁ D₂ π σ r (J + 1) p) ∧
      ((∀ p : Fin M × Fin k, 0 ≤ bpskSign (u p) * gpcbSys r p) →
        gpcbTurboHardDecision D₁ D₂ π σ r (J + 1) = u) := by
  have hrein : ∀ p : Fin M × Fin k,
      0 < bpskSign (u p) * gpcbTurboExtrinsic D₁ D₂ π σ r (J + 1) p := by
    intro p
    rw [gpcbTurboExtrinsic_succ]
    unfold gpcbTurboStep gpcbHalfIter2 componentSISOExtrinsic
    set q := π.symm p
    have hq : π q = p := Equiv.apply_symm_apply π p
    have hd := hdec₂ q.1 q.2
    rw [Prod.mk.eta, hq] at hd
    rw [hd]
    exact mul_soleymaniExtrinsic_pos hσ (hconf₂_pos q.1) (hconf₂_lt q.1)
      (bpskSign_eq_one_or_neg_one (u p))
  refine ⟨hrein, fun hsys ↦ ?_⟩
  ext p
  rw [gpcbTurboHardDecision, hardDecision_apply]
  apply hardDecisionBit_eq_of_mul_bpskSign_pos
  unfold gpcbTurboSoftOutput
  rw [Pi.add_apply, mul_add]
  linarith [hsys p, hrein p]

end GPCBTurboLoop

/-! ### BPSK Codeword Equivariance and All-Zero BER Invariance -/

section CodewordEquivariance

private lemma gpcbSys_bpskModulate {M k r₁ r₂ : ℕ}
    (c : GPCBCoord M k r₁ r₂ → ZMod 2) (r : GPCBCoord M k r₁ r₂ → ℝ) (p : Fin M × Fin k) :
    gpcbSys (bpskModulate c r) p = bpskSign (gpcbSys c p) * gpcbSys r p := by
  have hmod : bpskModulate c r = fun i ↦ bpskSign (c i) * r i := funext (bpskModulate_apply c r)
  rw [hmod]
  exact gpcbSys_comp (fun b x ↦ bpskSign b * x) c r p

private lemma gpcbPar1_bpskModulate {M k r₁ r₂ : ℕ}
    (c : GPCBCoord M k r₁ r₂ → ZMod 2) (r : GPCBCoord M k r₁ r₂ → ℝ) (p : Fin M × Fin r₁) :
    gpcbPar1 (bpskModulate c r) p = bpskSign (gpcbPar1 c p) * gpcbPar1 r p := by
  have hmod : bpskModulate c r = fun i ↦ bpskSign (c i) * r i := funext (bpskModulate_apply c r)
  rw [hmod]
  exact gpcbPar1_comp (fun b x ↦ bpskSign b * x) c r p

private lemma gpcbPar2_bpskModulate {M k r₁ r₂ : ℕ}
    (c : GPCBCoord M k r₁ r₂ → ZMod 2) (r : GPCBCoord M k r₁ r₂ → ℝ) (p : Fin M × Fin r₂) :
    gpcbPar2 (bpskModulate c r) p = bpskSign (gpcbPar2 c p) * gpcbPar2 r p := by
  have hmod : bpskModulate c r = fun i ↦ bpskSign (c i) * r i := funext (bpskModulate_apply c r)
  rw [hmod]
  exact gpcbPar2_comp (fun b x ↦ bpskSign b * x) c r p

private lemma gpcbDec1Input_modulate {M k r₁ r₂ : ℕ}
    (c : GPCBCoord M k r₁ r₂ → ZMod 2) (r : GPCBCoord M k r₁ r₂ → ℝ)
    (w : Fin M × Fin k → ℝ) (m : Fin M) :
    gpcbDec1Input (bpskModulate c r) (bpskModulate (gpcbSys c) w) m =
      bpskModulate (gpcbBlock1 c m) (gpcbDec1Input r w m) := by
  ext (j | j)
  · simp only [gpcbDec1Input, Sum.elim_inl, gpcbSys_bpskModulate, bpskModulate_apply,
      gpcbBlock1_inl, mul_add]
  · simp only [gpcbDec1Input, Sum.elim_inr, gpcbPar1_bpskModulate, bpskModulate_apply,
      gpcbBlock1_inr]

private lemma gpcbDec2Input_modulate {M k r₁ r₂ : ℕ}
    (π : Equiv.Perm (Fin M × Fin k))
    (c : GPCBCoord M k r₁ r₂ → ZMod 2) (r : GPCBCoord M k r₁ r₂ → ℝ)
    (w₁ : Fin M × Fin k → ℝ) (m : Fin M) :
    gpcbDec2Input π (bpskModulate c r) (bpskModulate (gpcbSys c) w₁) m =
      bpskModulate (gpcbBlock2 π c m) (gpcbDec2Input π r w₁ m) := by
  ext (j | j)
  · simp only [gpcbDec2Input, Sum.elim_inl, gpcbSys_bpskModulate, bpskModulate_apply,
      gpcbBlock2_inl, mul_add]
  · simp only [gpcbDec2Input, Sum.elim_inr, gpcbPar2_bpskModulate, bpskModulate_apply,
      gpcbBlock2_inr]

/-- **Codeword Equivariance Theorem for GPCB Iterative Decoding**: for any binary GPCB codeword
`c = gpcbEncoder P₁ P₂ π u`, any codeword-equivariant component SIHO decoders `D₁, D₂` (such as
`boundedDistSIHO`), and any noise realization `r` whose decoding trajectory avoids the measure-zero
coordinate hyperplanes `0` through iteration `J`, modulating `r` by `c` modulates the `J`-iteration
extrinsic vector and soft output by `u`. -/
theorem gpcbTurbo_codeword_equivariant {M k r₁ r₂ : ℕ}
    (P₁ : Matrix (Fin k) (Fin r₁) (ZMod 2)) (P₂ : Matrix (Fin k) (Fin r₂) (ZMod 2))
    (π : Equiv.Perm (Fin M × Fin k))
    (D₁ : ComponentSIHODecoder k r₁) (D₂ : ComponentSIHODecoder k r₂)
    (hEq₁ : IsNonzeroCodewordEquivariant (CodingTheory.systematicCode P₁) D₁)
    (hEq₂ : IsNonzeroCodewordEquivariant (CodingTheory.systematicCode P₂) D₂)
    (σ : ℝ) (u : Fin M × Fin k → ZMod 2) (r : GPCBCoord M k r₁ r₂ → ℝ) (J : ℕ)
    (hTraj₁ : ∀ t < J, ∀ m : Fin M, ∀ i : Fin k ⊕ Fin r₁,
      gpcbDec1Input r (gpcbTurboExtrinsic D₁ D₂ π σ r t) m i ≠ 0)
    (hTraj₂ : ∀ t < J, ∀ m : Fin M, ∀ i : Fin k ⊕ Fin r₂,
      gpcbDec2Input π r (gpcbHalfIter1 D₁ σ r (gpcbTurboExtrinsic D₁ D₂ π σ r t)) m i ≠ 0) :
    let c := gpcbEncoder P₁ P₂ π u
    gpcbTurboExtrinsic D₁ D₂ π σ (bpskModulate c r) J =
        bpskModulate u (gpcbTurboExtrinsic D₁ D₂ π σ r J) ∧
      gpcbTurboSoftOutput D₁ D₂ π σ (bpskModulate c r) J =
        bpskModulate u (gpcbTurboSoftOutput D₁ D₂ π σ r J) := by
  intro c
  have hc_mem : c ∈ gpcbCode P₁ P₂ π := gpcbEncoder_mem_gpcbCode P₁ P₂ π u
  have hconst := (mem_gpcbCode_iff_constituents P₁ P₂ π).mp hc_mem
  have hsys_c : gpcbSys c = u := gpcbSys_gpcbEncoder P₁ P₂ π u
  have hextr : ∀ t ≤ J,
      gpcbTurboExtrinsic D₁ D₂ π σ (bpskModulate c r) t =
        bpskModulate u (gpcbTurboExtrinsic D₁ D₂ π σ r t) := by
    intro t ht
    induction t with
    | zero =>
      ext p
      simp [gpcbTurboExtrinsic, bpskModulate_apply]
    | succ t ih =>
      have htJ : t < J := Nat.lt_of_succ_le ht
      have iht := ih htJ.le
      rw [gpcbTurboExtrinsic_succ, gpcbTurboExtrinsic_succ, iht]
      unfold gpcbTurboStep
      have h1 : gpcbHalfIter1 D₁ σ (bpskModulate c r)
            (bpskModulate u (gpcbTurboExtrinsic D₁ D₂ π σ r t)) =
          bpskModulate u (gpcbHalfIter1 D₁ σ r (gpcbTurboExtrinsic D₁ D₂ π σ r t)) := by
        ext ⟨m, j⟩
        unfold gpcbHalfIter1 componentSISOExtrinsic
        rw [← hsys_c, gpcbDec1Input_modulate]
        obtain ⟨hdec, hconf⟩ := hEq₁ (gpcbBlock1 c m) (hconst.1 m) _ (hTraj₁ t htJ m)
        rw [hdec, hconf, bpskModulate_apply, Pi.add_apply, bpskSign_add]
        simp only [gpcbBlock1_inl, hsys_c, bpskModulate_apply]
        exact soleymaniExtrinsic_mul_bipolar (bpskSign_eq_one_or_neg_one (u (m, j)))
      rw [h1]
      ext p
      unfold gpcbHalfIter2 componentSISOExtrinsic
      rw [← hsys_c, gpcbDec2Input_modulate]
      set q := π.symm p
      have hq : π q = p := Equiv.apply_symm_apply π p
      obtain ⟨hdec, hconf⟩ := hEq₂ (gpcbBlock2 π c q.1) (hconst.2 q.1) _ (hTraj₂ t htJ q.1)
      rw [hdec, hconf, bpskModulate_apply, Pi.add_apply, bpskSign_add]
      have hblk : gpcbBlock2 π c q.1 (Sum.inl q.2) = u p := by
        rw [gpcbBlock2_inl, hsys_c, Prod.mk.eta, hq]
      rw [hblk, bpskModulate_apply, hsys_c]
      exact soleymaniExtrinsic_mul_bipolar (bpskSign_eq_one_or_neg_one (u p))
  refine ⟨hextr J le_rfl, ?_⟩
  ext p
  unfold gpcbTurboSoftOutput
  rw [Pi.add_apply, hextr J le_rfl, gpcbSys_bpskModulate, hsys_c, bpskModulate_apply,
    bpskModulate_apply, Pi.add_apply, mul_add]

/-- **All-Zero Codeword BER Invariance**: under the hypotheses of `gpcbTurbo_codeword_equivariant`
and coordinatewise-nonzero final soft output, the Hamming bit error count of the `J`-iteration GPCB
turbo decoder when transmitting codeword `c = gpcbEncoder P₁ P₂ π u` equals the bit error count
when transmitting the all-zero codeword `0`. -/
theorem gpcbTurbo_hammingDist_invariant {M k r₁ r₂ : ℕ}
    (P₁ : Matrix (Fin k) (Fin r₁) (ZMod 2)) (P₂ : Matrix (Fin k) (Fin r₂) (ZMod 2))
    (π : Equiv.Perm (Fin M × Fin k))
    (D₁ : ComponentSIHODecoder k r₁) (D₂ : ComponentSIHODecoder k r₂)
    (hEq₁ : IsNonzeroCodewordEquivariant (CodingTheory.systematicCode P₁) D₁)
    (hEq₂ : IsNonzeroCodewordEquivariant (CodingTheory.systematicCode P₂) D₂)
    (σ : ℝ) (u : Fin M × Fin k → ZMod 2) (r : GPCBCoord M k r₁ r₂ → ℝ) (J : ℕ)
    (hTraj₁ : ∀ t < J, ∀ m : Fin M, ∀ i : Fin k ⊕ Fin r₁,
      gpcbDec1Input r (gpcbTurboExtrinsic D₁ D₂ π σ r t) m i ≠ 0)
    (hTraj₂ : ∀ t < J, ∀ m : Fin M, ∀ i : Fin k ⊕ Fin r₂,
      gpcbDec2Input π r (gpcbHalfIter1 D₁ σ r (gpcbTurboExtrinsic D₁ D₂ π σ r t)) m i ≠ 0)
    (hSoftNe : ∀ p : Fin M × Fin k, gpcbTurboSoftOutput D₁ D₂ π σ r J p ≠ 0) :
    let c := gpcbEncoder P₁ P₂ π u
    gpcbTurboHardDecision D₁ D₂ π σ (bpskModulate c r) J =
        u + gpcbTurboHardDecision D₁ D₂ π σ r J ∧
      hammingDist (gpcbTurboHardDecision D₁ D₂ π σ (bpskModulate c r) J) u =
        hammingDist (gpcbTurboHardDecision D₁ D₂ π σ r J) 0 := by
  intro c
  have hsoft := (gpcbTurbo_codeword_equivariant P₁ P₂ π D₁ D₂ hEq₁ hEq₂ σ u r J hTraj₁ hTraj₂).2
  have hhd : gpcbTurboHardDecision D₁ D₂ π σ (bpskModulate c r) J =
      u + gpcbTurboHardDecision D₁ D₂ π σ r J := by
    ext p
    unfold gpcbTurboHardDecision
    rw [hsoft, hardDecision_apply, Pi.add_apply, hardDecision_apply, bpskModulate_apply]
    exact hardDecisionBit_bpskSign_mul (u p) (hSoftNe p)
  refine ⟨hhd, ?_⟩
  rw [hhd]
  simpa only [add_zero] using
    hammingDist_add_left_zmod2 u (gpcbTurboHardDecision D₁ D₂ π σ r J) 0

end CodewordEquivariance

/-! ### Unconditional Non-Degenerate Witness on the `[20, 8]` Hamming GPCB Code -/

section Witness

private lemma hamming74_minDist_ge_three :
    3 ≤ (CodingTheory.systematicCode hamming74ParityMatrix :
      Set (Fin 4 ⊕ Fin 3 → ZMod 2)).hammingMinDist := by
  have hnt : (CodingTheory.systematicCode hamming74ParityMatrix :
      Set (Fin 4 ⊕ Fin 3 → ZMod 2)).Nontrivial := by
    refine ⟨0, (CodingTheory.systematicCode hamming74ParityMatrix).zero_mem,
      Sum.elim (fun _ ↦ 1) ((fun _ ↦ 1) ᵥ* hamming74ParityMatrix),
      CodingTheory.mem_systematicCode_iff_sum_elim.mpr ⟨fun _ ↦ 1, rfl⟩, ?_⟩
    intro h
    have h0 := congrFun h (Sum.inl 0)
    simp at h0
  obtain ⟨x, hx, y, hy, hne, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist hnt
  rw [← hdist, hammingDist_eq_hammingNorm, neg_add_eq_sub]
  have hsub := (CodingTheory.systematicCode hamming74ParityMatrix).sub_mem hy hx
  obtain ⟨u, hu⟩ := CodingTheory.mem_systematicCode_iff_sum_elim.mp hsub
  rw [← hu]
  have hu0 : u ≠ 0 := by
    intro h0
    apply sub_ne_zero.mpr hne.symm
    rw [← hu, h0]
    ext (i | j) <;> simp
  have hall : ∀ v : Fin 4 → ZMod 2, v ≠ 0 →
      3 ≤ hammingNorm (Sum.elim v (v ᵥ* hamming74ParityMatrix)) := by
    decide
  exact hall u hu0

private lemma hamming74_witness_zero_traj
    (π : Equiv.Perm (Fin 2 × Fin 4))
    (r₀ : GPCBCoord 2 4 3 3 → ℝ)
    (hsys : ∀ p, (1 : ℝ) ≤ gpcbSys r₀ p)
    (hp1 : ∀ m, hammingDist (hardDecision
        (Sum.elim (fun _ : Fin 4 ↦ (1 : ℝ)) (fun j ↦ gpcbPar1 r₀ (m, j)))) 0 ≤ 1)
    (hp1_ne : ∀ p, gpcbPar1 r₀ p ≠ 0)
    (hp2 : ∀ m, hammingDist (hardDecision
        (Sum.elim (fun _ : Fin 4 ↦ (1 : ℝ)) (fun j ↦ gpcbPar2 r₀ (m, j)))) 0 ≤ 1)
    (hp2_ne : ∀ p, gpcbPar2 r₀ p ≠ 0) :
    let D := boundedDistSIHO (CodingTheory.systematicCode hamming74ParityMatrix) 1
      (fun d ↦ (1 / 2 : ℝ) * Real.exp (-d))
    ∀ t : ℕ,
      (∀ p, 0 ≤ gpcbTurboExtrinsic D D π 1 r₀ t p) ∧
      (∀ m i, gpcbDec1Input r₀ (gpcbTurboExtrinsic D D π 1 r₀ t) m i ≠ 0) ∧
      (∀ m i, gpcbDec2Input π r₀
        (gpcbHalfIter1 D 1 r₀ (gpcbTurboExtrinsic D D π 1 r₀ t)) m i ≠ 0) ∧
      (∀ p, 0 < gpcbTurboSoftOutput D D π 1 r₀ t p) ∧
      gpcbTurboHardDecision D D π 1 r₀ t = 0 := by
  intro D t
  have hhd_eq : ∀ (a : Fin 4 → ℝ) (b : Fin 3 → ℝ), (∀ j, 0 < a j) →
      hardDecision (Sum.elim a b) =
        hardDecision (Sum.elim (fun _ : Fin 4 ↦ (1 : ℝ)) b) := by
    intro a b ha
    ext (j | j)
    · simp only [hardDecision_apply, Sum.elim_inl]
      rw [(hardDecisionBit_eq_zero_iff (a j)).mpr (ha j).le,
        (hardDecisionBit_eq_zero_iff 1).mpr zero_le_one]
    · simp only [hardDecision_apply, Sum.elim_inr]
  have hconf_pos : ∀ y, 0 < D.confidence y := fun y ↦ by
    change 0 < (1 / 2 : ℝ) * Real.exp (-(destructiveDist y _))
    positivity
  have hconf_lt : ∀ y, D.confidence y < 1 := fun y ↦ by
    change (1 / 2 : ℝ) *
      Real.exp (-(destructiveDist y (bpskWord (boundedDistDecode
        (CodingTheory.systematicCode hamming74ParityMatrix) 1 y)))) < 1
    have hle : Real.exp (-(destructiveDist y (bpskWord (boundedDistDecode
        (CodingTheory.systematicCode hamming74ParityMatrix) 1 y)))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (destructiveDist_nonneg _ _))
    linarith
  have hstep_nonneg : ∀ w : Fin 2 × Fin 4 → ℝ, (∀ p, 0 ≤ w p) →
      (∀ m i, gpcbDec1Input r₀ w m i ≠ 0) ∧
      (∀ p, 0 ≤ gpcbHalfIter1 D 1 r₀ w p) ∧
      (∀ m i, gpcbDec2Input π r₀ (gpcbHalfIter1 D 1 r₀ w) m i ≠ 0) ∧
      (∀ p, 0 ≤ gpcbTurboStep D D π 1 r₀ w p) := by
    intro w hw
    have hd1_pos : ∀ m j, 0 < gpcbSys r₀ (m, j) + w (m, j) := fun m j ↦ by
      linarith [hsys (m, j), hw (m, j)]
    have h1_ne : ∀ m i, gpcbDec1Input r₀ w m i ≠ 0 := by
      rintro m (j | j)
      · exact (hd1_pos m j).ne'
      · exact hp1_ne (m, j)
    have hdec1_zero : ∀ m, D.decode (gpcbDec1Input r₀ w m) = 0 := fun m ↦ by
      apply boundedDistDecode_eq_of_unique hamming74_minDist_ge_three
        (CodingTheory.systematicCode hamming74ParityMatrix).zero_mem
      rw [gpcbDec1Input, hhd_eq _ _ (hd1_pos m)]
      exact hp1 m
    have hw1_nonneg : ∀ p, 0 ≤ gpcbHalfIter1 D 1 r₀ w p := fun ⟨m, j⟩ ↦ by
      unfold gpcbHalfIter1 componentSISOExtrinsic
      rw [hdec1_zero m, Pi.zero_apply, bpskSign_zero]
      have hpos := mul_soleymaniExtrinsic_pos (r := gpcbDec1Input r₀ w m (Sum.inl j))
        (σ := 1) (Φ := D.confidence (gpcbDec1Input r₀ w m)) (d := 1)
        one_ne_zero (hconf_pos _) (hconf_lt _) (Or.inl rfl)
      linarith
    have hd2_pos : ∀ m j, 0 < gpcbSys r₀ (π (m, j)) + gpcbHalfIter1 D 1 r₀ w (π (m, j)) :=
      fun m j ↦ by linarith [hsys (π (m, j)), hw1_nonneg (π (m, j))]
    have h2_ne : ∀ m i, gpcbDec2Input π r₀ (gpcbHalfIter1 D 1 r₀ w) m i ≠ 0 := by
      rintro m (j | j)
      · exact (hd2_pos m j).ne'
      · exact hp2_ne (m, j)
    have hdec2_zero : ∀ m, D.decode (gpcbDec2Input π r₀ (gpcbHalfIter1 D 1 r₀ w) m) = 0 :=
      fun m ↦ by
        apply boundedDistDecode_eq_of_unique hamming74_minDist_ge_three
          (CodingTheory.systematicCode hamming74ParityMatrix).zero_mem
        rw [gpcbDec2Input, hhd_eq _ _ (hd2_pos m)]
        exact hp2 m
    have hw2_nonneg : ∀ p, 0 ≤ gpcbTurboStep D D π 1 r₀ w p := fun p ↦ by
      unfold gpcbTurboStep gpcbHalfIter2 componentSISOExtrinsic
      rw [hdec2_zero (π.symm p).1, Pi.zero_apply, bpskSign_zero]
      let blk := gpcbDec2Input π r₀ (gpcbHalfIter1 D 1 r₀ w) (π.symm p).1
      have hpos := mul_soleymaniExtrinsic_pos
        (r := blk (Sum.inl (π.symm p).2)) (σ := 1) (Φ := D.confidence blk) (d := 1)
        one_ne_zero (hconf_pos blk) (hconf_lt blk) (Or.inl rfl)
      linarith
    exact ⟨h1_ne, hw1_nonneg, h2_ne, hw2_nonneg⟩
  have hw_nonneg : ∀ s, ∀ p, 0 ≤ gpcbTurboExtrinsic D D π 1 r₀ s p := by
    intro s
    induction s with
    | zero => intro p; simp
    | succ s ih =>
      rw [gpcbTurboExtrinsic_succ]
      exact (hstep_nonneg _ ih).2.2.2
  have hst := hstep_nonneg _ (hw_nonneg t)
  have hsoft_pos : ∀ p, 0 < gpcbTurboSoftOutput D D π 1 r₀ t p := fun p ↦ by
    unfold gpcbTurboSoftOutput
    rw [Pi.add_apply]
    linarith [hsys p, hw_nonneg t p]
  refine ⟨hw_nonneg t, hst.1, hst.2.2.1, hsoft_pos, ?_⟩
  ext p
  rw [gpcbTurboHardDecision, hardDecision_apply, Pi.zero_apply,
    hardDecisionBit_eq_zero_iff]
  exact (hsoft_pos p).le

/-- **Unconditional non-degenerate intended-domain witness for Section 4.2**: on the `[20, 8]`
Hamming-based GPCB code with `diagonalInterleaver`, `boundedDistSIHO` (`t = 1`), noise `σ = 1`,
a nonzero information word `u₀ ≠ 0`, a corrupted received vector containing a sign-flipped parity
error, and `J = 4` turbo iterations, all equivariance and trajectory hypotheses hold simultaneously
and the decoder recovers `u₀` with zero bit errors. -/
theorem iterativeDecoding_hamming74_nonvacuity_witness :
    let P := hamming74ParityMatrix
    let π := diagonalInterleaver (by decide : 0 < 2) 4
    let D := boundedDistSIHO (CodingTheory.systematicCode P) 1
      (fun d ↦ (1 / 2 : ℝ) * Real.exp (-d))
    let u₀ : Fin 2 × Fin 4 → ZMod 2 := fun p ↦ if p = (0, 0) then 1 else 0
    let c₀ := gpcbEncoder P P π u₀
    let r₀ : GPCBCoord 2 4 3 3 → ℝ :=
      mkGPCBWord (fun _ ↦ 1) (fun p ↦ if p = (0, 0) then -0.5 else 1) (fun _ ↦ 1)
    u₀ ≠ 0 ∧
      IsNonzeroCodewordEquivariant (CodingTheory.systematicCode P) D ∧
      gpcbTurboHardDecision D D π 1 (bpskModulate c₀ r₀) 4 = u₀ ∧
      hammingDist (gpcbTurboHardDecision D D π 1 (bpskModulate c₀ r₀) 4) u₀ = 0 := by
  intro P π D u₀ c₀ r₀
  have hu₀ : u₀ ≠ 0 := by
    intro h
    have h0 := congrFun h (0, 0)
    simp [u₀] at h0
  have hEq : IsNonzeroCodewordEquivariant (CodingTheory.systematicCode P) D :=
    boundedDistSIHO_equivariant (CodingTheory.systematicCode P) 1 _
  have hsys : ∀ p, (1 : ℝ) ≤ gpcbSys r₀ p := fun p ↦ by
    rw [gpcbSys_mkGPCBWord]
  have hp1_ne : ∀ p, gpcbPar1 r₀ p ≠ 0 := fun p ↦ by
    rw [gpcbPar1_mkGPCBWord]
    split_ifs <;> norm_num
  have hp2_ne : ∀ p, gpcbPar2 r₀ p ≠ 0 := fun p ↦ by
    rw [gpcbPar2_mkGPCBWord]
    exact one_ne_zero
  have hp1 : ∀ m, hammingDist (hardDecision
      (Sum.elim (fun _ : Fin 4 ↦ (1 : ℝ)) (fun j ↦ gpcbPar1 r₀ (m, j)))) 0 ≤ 1 := by
    intro m
    have hsub : (Finset.univ.filter fun i : Fin 4 ⊕ Fin 3 ↦
        hardDecision
          (Sum.elim (fun _ : Fin 4 ↦ (1 : ℝ)) (fun j ↦ gpcbPar1 r₀ (m, j))) i ≠ 0) ⊆
        {Sum.inr 0} := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_singleton]
      rcases i with j | j
      · exfalso
        apply hi.2
        simp [hardDecision_apply, hardDecisionBit_eq_zero_iff]
      · by_cases hj : j = 0
        · rw [hj]
        · exfalso
          apply hi.2
          have hne : (m, j) ≠ (0, 0) := fun h ↦ hj (congrArg Prod.snd h)
          simp only [hardDecision_apply, Sum.elim_inr, hardDecisionBit_eq_zero_iff]
          dsimp only [r₀]
          rw [gpcbPar1_mkGPCBWord, ite_eq_right hne]
          norm_num
    exact (Finset.card_le_card hsub).trans (by simp)
  have hp2 : ∀ m, hammingDist (hardDecision
      (Sum.elim (fun _ : Fin 4 ↦ (1 : ℝ)) (fun j ↦ gpcbPar2 r₀ (m, j)))) 0 ≤ 1 := by
    intro m
    have h0 : hardDecision
        (Sum.elim (fun _ : Fin 4 ↦ (1 : ℝ)) (fun j ↦ gpcbPar2 r₀ (m, j))) = 0 := by
      ext (j | j)
      · simp [hardDecision_apply, hardDecisionBit_eq_zero_iff]
      · simp only [hardDecision_apply, Sum.elim_inr, Pi.zero_apply, hardDecisionBit_eq_zero_iff]
        dsimp only [r₀]
        rw [gpcbPar2_mkGPCBWord]
        norm_num
    rw [h0, hammingDist_self]
    exact Nat.zero_le 1
  have htraj := hamming74_witness_zero_traj π r₀ hsys hp1 hp1_ne hp2 hp2_ne
  have hinv := gpcbTurbo_hammingDist_invariant P P π D D hEq hEq 1 u₀ r₀ 4
    (fun t _ ↦ (htraj t).2.1)
    (fun t _ ↦ (htraj t).2.2.1)
    (fun p ↦ ((htraj 4).2.2.2.1 p).ne')
  refine ⟨hu₀, hEq, ?_, ?_⟩
  · rw [hinv.1, (htraj 4).2.2.2.2, add_zero]
  · rw [hinv.2, (htraj 4).2.2.2.2, hammingDist_self]

end Witness

end Papers.arxiv_1211_2960
