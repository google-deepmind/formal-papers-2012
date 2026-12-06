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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1211_2960.SoleymaniSoftOutput

/-!
# Iterative Pyndiah–Soleymani Decoding of GPCB Codes and Codeword Equivariance

Formalization of Section 4.2 (Fig. 7) of Allouch, Chana, and Belkasmi, *Iterative decoding of
Generalized Parallel Concatenated Block codes using cyclic permutations* (`arXiv:1211.2960`,
`paper.md` lines 233–245):

1. Component SIHO decoder abstraction `ComponentSIHODecoder k r` pairing hard decisions with
   confidence values `Φ`, concrete bounded-distance decoder `boundedDistSIHO`, and concrete
   Section 2 cyclic-permutation light SIHO decoder `cyclicLightSIHO` with destructive Euclidean
   distance cost (`destructiveDist`) and systematic cyclic encoder `cyclicGenSysEncode`.
2. Component SISO extrinsic information `componentSISOExtrinsic` using Equation (12) without
   scaling factors `α` or `β` (`paper.md` lines 19, 182), and the full Pyndiah–Soleymani iterative
   GPCB turbo decoding loop (`gpcbHalfIter1`, `gpcbHalfIter2`, `gpcbTurboStep`,
   `gpcbTurboExtrinsic1`, `gpcbTurboExtrinsic`, `gpcbTurboSoftOutput`, `gpcbTurboHardDecision`).
3. Zero-confidence pass-through (`gpcbTurboSoftOutput_zero_conf`), strict reliability reinforcement
   and unconditional zero-error recovery for `1 / 2 ≤ Φ₂ < 1` (`gpcbTurbo_reinforces_correct`),
   and **BPSK codeword equivariance** (`gpcbTurbo_codeword_equivariant`,
   `gpcbTurbo_hammingDist_invariant`) justifying all-zero codeword BER evaluation in Section 5.
4. Concrete unconditional non-degenerate witnesses on `[20, 8]` Hamming-based GPCB codes using both
   `boundedDistSIHO` (including channel systematic bit-error recovery) and `cyclicLightSIHO`.

## Main definitions

- `Papers.arxiv_1211_2960.ComponentSIHODecoder`, `boundedDistDecode`, `boundedDistSIHO`,
  `cyclicLightSIHO`, `cyclicGenParityMatrix`, `IsNonzeroCodewordEquivariant`
- `Papers.arxiv_1211_2960.componentSISOExtrinsic`, `gpcbDec1Input`, `gpcbHalfIter1`,
  `gpcbDec2Input`, `gpcbHalfIter2`, `gpcbTurboStep`, `gpcbTurboExtrinsic1`,
  `gpcbTurboExtrinsic`, `gpcbTurboSoftOutput`, `gpcbTurboHardDecision`

## Main results

- `Papers.arxiv_1211_2960.boundedDistDecode_eq_of_unique`, `boundedDistSIHO_equivariant`,
  `cyclicLightSIHO_equivariant`, `cyclicLightSIHO_cyclicCodeOfGenPoly_equivariant`
- `Papers.arxiv_1211_2960.gpcbTurboSoftOutput_zero_conf`, `gpcbTurbo_reinforces_correct`
- `Papers.arxiv_1211_2960.gpcbTurbo_codeword_equivariant`,
  `Papers.arxiv_1211_2960.gpcbTurbo_hammingDist_invariant`
- `Papers.arxiv_1211_2960.iterativeDecoding_hamming74_nonvacuity_witness`,
  `gpcbTurbo_systematic_error_recovery_witness`,
  `iterativeDecoding_cyclicLightSIHO_nonvacuity_witness`
-/

public section

namespace Papers.arxiv_1211_2960

open Finset Matrix Polynomial TauCeti Coding CodingTheory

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

/-- Concrete Section 2 cyclic-permutation light SIHO component decoder (`ComponentSIHODecoder k r`),
bridging `Fin k ⊕ Fin r` with `Fin (k + r)` via `finSumFinEquiv`, searching cyclic-shift and
least-reliable error-pattern candidates via `cyclicLightDecode` with destructive Euclidean distance
cost `destructiveDist`, and computing confidence `Φ = f(Dist_dest)` (Sections 2–3, Fig. 1,
Eqs. (1)–(3)). -/
noncomputable def cyclicLightSIHO {k r K_perm : ℕ} (p : ℕ) (hK_pos : 0 < K_perm)
    (hK_le : K_perm ≤ k + r) (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (k + r) → ZMod 2))
    (threshold : ℝ) (f : ℝ → ℝ) : ComponentSIHODecoder k r where
  decode y :=
    (cyclicLightDecode p hK_pos hK_le enc
      (fun y' c ↦ destructiveDist y' (bpskWord c)) threshold
      (y ∘ finSumFinEquiv.symm)) ∘ finSumFinEquiv
  confidence y :=
    f (destructiveDist y (bpskWord
      ((cyclicLightDecode p hK_pos hK_le enc
        (fun y' c ↦ destructiveDist y' (bpskWord c)) threshold
        (y ∘ finSumFinEquiv.symm)) ∘ finSumFinEquiv)))

/-- **Codeword equivariance of `cyclicLightSIHO`**: if every codeword of `systematicCode P` maps
into a cyclic code `C` on `Fin (k + r)` under `finSumFinEquiv` and `enc` reconstructs codewords
of `C` from their first `k` coordinates, then `cyclicLightSIHO` is codeword-equivariant off the
coordinate hyperplanes `y i = 0`. -/
theorem cyclicLightSIHO_equivariant {k r K_perm : ℕ} (p : ℕ) (hK_pos : 0 < K_perm)
    (hK_le : K_perm ≤ k + r) (P : Matrix (Fin k) (Fin r) (ZMod 2))
    {C : LinearCode (ZMod 2) (Fin (k + r))} (hC : IsCyclicCode C)
    (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (k + r) → ZMod 2))
    (henc_reenc : ∀ w ∈ C, enc (fun j ↦ w (Fin.castAdd r j)) = w)
    (hSub : ∀ v ∈ CodingTheory.systematicCode P, v ∘ finSumFinEquiv.symm ∈ C)
    (threshold : ℝ) (f : ℝ → ℝ) :
    IsNonzeroCodewordEquivariant (CodingTheory.systematicCode P)
      (cyclicLightSIHO p hK_pos hK_le enc threshold f) := by
  intro v hv y hy
  have hvC : v ∘ finSumFinEquiv.symm ∈ C := hSub v hv
  have hy' : ∀ i : Fin (k + r), (y ∘ finSumFinEquiv.symm) i ≠ 0 :=
    fun i ↦ hy (finSumFinEquiv.symm i)
  have hmod : (bpskModulate v y) ∘ finSumFinEquiv.symm =
      bpskModulate (v ∘ finSumFinEquiv.symm) (y ∘ finSumFinEquiv.symm) := by
    ext i
    simp [bpskModulate_apply]
  have hcost : ∀ c : Fin (k + r) → ZMod 2,
      destructiveDist (bpskModulate (v ∘ finSumFinEquiv.symm) (y ∘ finSumFinEquiv.symm))
          (bpskWord (v ∘ finSumFinEquiv.symm + c)) =
        destructiveDist (y ∘ finSumFinEquiv.symm) (bpskWord c) := by
    intro c
    rw [← bpskModulate_bpskWord]
    have h1 : bpskModulate (v ∘ finSumFinEquiv.symm) (y ∘ finSumFinEquiv.symm) =
        fun i ↦ bpskWord (v ∘ finSumFinEquiv.symm) i * (y ∘ finSumFinEquiv.symm) i := by
      funext i; simp [bpskModulate_apply, bpskWord_apply]
    have h2 : bpskModulate (v ∘ finSumFinEquiv.symm) (bpskWord c) =
        fun i ↦ bpskWord (v ∘ finSumFinEquiv.symm) i * bpskWord c i := by
      funext i; simp [bpskModulate_apply, bpskWord_apply]
    rw [h1, h2]
    exact destructiveDist_mul_bipolar (bpskWord (v ∘ finSumFinEquiv.symm))
      (y ∘ finSumFinEquiv.symm) (bpskWord c)
      (fun i ↦ by rw [bpskWord_apply]; exact bpskSign_eq_one_or_neg_one _)
  have hdec' := (cyclicLightDecode_bpskModulate p hK_pos hK_le hC enc henc_reenc
    (fun y' c ↦ destructiveDist y' (bpskWord c)) hvC hy' hcost threshold).1
  have hdec : (cyclicLightSIHO p hK_pos hK_le enc threshold f).decode (bpskModulate v y) =
      v + (cyclicLightSIHO p hK_pos hK_le enc threshold f).decode y := by
    ext i
    simp only [cyclicLightSIHO, Function.comp_apply, hmod, hdec', Pi.add_apply,
      Equiv.symm_apply_apply]
  refine ⟨hdec, ?_⟩
  change f (destructiveDist (bpskModulate v y)
      (bpskWord ((cyclicLightSIHO p hK_pos hK_le enc threshold f).decode (bpskModulate v y)))) =
    f (destructiveDist y
      (bpskWord ((cyclicLightSIHO p hK_pos hK_le enc threshold f).decode y)))
  rw [hdec, ← bpskModulate_bpskWord]
  congr 1
  have h1 : bpskModulate v y = fun i ↦ bpskWord v i * y i := by
    funext i; simp [bpskModulate_apply, bpskWord_apply]
  have h2 : bpskModulate v (bpskWord
      ((cyclicLightSIHO p hK_pos hK_le enc threshold f).decode y)) =
      fun i ↦ bpskWord v i *
        bpskWord ((cyclicLightSIHO p hK_pos hK_le enc threshold f).decode y) i := by
    funext i; simp [bpskModulate_apply, bpskWord_apply]
  rw [h1, h2]
  exact destructiveDist_mul_bipolar (bpskWord v) y _
    (fun i ↦ by rw [bpskWord_apply]; exact bpskSign_eq_one_or_neg_one (v i))

/-- Systematic parity matrix `P : Matrix (Fin k) (Fin r) (ZMod 2)` induced by `cyclicGenSysEncode`
for a monic generator polynomial `g : (ZMod 2)[X]` of degree `r`. -/
noncomputable def cyclicGenParityMatrix (k r : ℕ) (g : (ZMod 2)[X]) :
    Matrix (Fin k) (Fin r) (ZMod 2) :=
  Matrix.of fun i j ↦ cyclicGenSysEncode (r := r) g (Pi.single i 1) (Fin.natAdd k j)

/-- Every codeword of `CodingTheory.systematicCode (cyclicGenParityMatrix k r g)` maps into
`cyclicCodeOfGenPoly (k + r) g` under `finSumFinEquiv`. -/
theorem mem_cyclicCodeOfGenPoly_of_mem_systematicCode {k r : ℕ} {g : (ZMod 2)[X]}
    (hg_monic : g.Monic) (hg_dvd : g ∣ Polynomial.X ^ (k + r) - 1) (hg_deg : g.natDegree = r)
    {v : Fin k ⊕ Fin r → ZMod 2}
    (hv : v ∈ CodingTheory.systematicCode (cyclicGenParityMatrix k r g)) :
    v ∘ finSumFinEquiv.symm ∈ cyclicCodeOfGenPoly (k + r) g := by
  obtain ⟨u, hu⟩ := CodingTheory.mem_systematicCode_iff_sum_elim.mp hv
  have hvec : v ∘ finSumFinEquiv.symm = cyclicGenSysEncode (r := r) g u := by
    have hu_sum : u = ∑ i : Fin k, u i • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have henc_eq : (cyclicGenSysEncode (r := r) g u) ∘ finSumFinEquiv =
        Sum.elim u (u ᵥ* cyclicGenParityMatrix k r g) := by
      ext (j | j)
      · simp [cyclicGenSysEncode_apply_castAdd hg_monic hg_deg]
      · simp only [Function.comp_apply, finSumFinEquiv_apply_right, Sum.elim_inr]
        conv_lhs => rw [hu_sum, map_sum]
        simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.vecMul, dotProduct, cyclicGenParityMatrix, Matrix.of_apply]
    rw [← hu, ← henc_eq]
    ext i
    simp
  rw [hvec]
  exact cyclicGenSysEncode_mem hg_monic hg_dvd hg_deg u

/-- **Codeword equivariance of `cyclicLightSIHO` for any cyclic code `cyclicCodeOfGenPoly`**:
given any monic `g ∣ X ^ (k + r) - 1` of degree `r`, `cyclicLightSIHO` using `cyclicGenSysEncode g`
is codeword-equivariant on `CodingTheory.systematicCode (cyclicGenParityMatrix k r g)`. -/
theorem cyclicLightSIHO_cyclicCodeOfGenPoly_equivariant {k r K_perm : ℕ} (p : ℕ)
    (hK_pos : 0 < K_perm) (hK_le : K_perm ≤ k + r) {g : (ZMod 2)[X]} (hg_monic : g.Monic)
    (hg_dvd : g ∣ Polynomial.X ^ (k + r) - 1) (hg_deg : g.natDegree = r)
    (threshold : ℝ) (f : ℝ → ℝ) :
    IsNonzeroCodewordEquivariant
      (CodingTheory.systematicCode (cyclicGenParityMatrix k r g))
      (cyclicLightSIHO p hK_pos hK_le (cyclicGenSysEncode (r := r) g) threshold f) := by
  have : NeZero (k + r) := ⟨by omega⟩
  exact cyclicLightSIHO_equivariant p hK_pos hK_le (cyclicGenParityMatrix k r g)
    (isCyclicCode_cyclicCodeOfGenPoly hg_dvd) (cyclicGenSysEncode (r := r) g)
    (fun _ hw ↦ cyclicGenSysEncode_reencode hg_monic hg_dvd hg_deg hw)
    (fun _ hv ↦ mem_cyclicCodeOfGenPoly_of_mem_systematicCode hg_monic hg_dvd hg_deg hv)
    threshold f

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

/-- Decoder 1's extrinsic information vector `w₁^{(J)}` at iteration `J` (`0` prior to iteration
`1`, and `gpcbHalfIter1 D₁ σ r (gpcbTurboExtrinsic ... (J - 1))` for `J ≥ 1`; Section 4.2, Fig. 7,
`paper.md` lines 235–244). -/
noncomputable def gpcbTurboExtrinsic1 {M k r₁ r₂ : ℕ}
    (D₁ : ComponentSIHODecoder k r₁) (D₂ : ComponentSIHODecoder k r₂)
    (π : Equiv.Perm (Fin M × Fin k)) (σ : ℝ) (r : GPCBCoord M k r₁ r₂ → ℝ) :
    ℕ → Fin M × Fin k → ℝ
  | 0 => 0
  | J + 1 => gpcbHalfIter1 D₁ σ r (gpcbTurboExtrinsic D₁ D₂ π σ r J)

/-- At `J = 0` iterations, Decoder 1's extrinsic information is `0`. -/
@[simp]
theorem gpcbTurboExtrinsic1_zero {M k r₁ r₂ : ℕ}
    (D₁ : ComponentSIHODecoder k r₁) (D₂ : ComponentSIHODecoder k r₂)
    (π : Equiv.Perm (Fin M × Fin k)) (σ : ℝ) (r : GPCBCoord M k r₁ r₂ → ℝ) :
    gpcbTurboExtrinsic1 D₁ D₂ π σ r 0 = 0 := by
  rfl

/-- Iteration recurrence for `gpcbTurboExtrinsic1`. -/
theorem gpcbTurboExtrinsic1_succ {M k r₁ r₂ : ℕ}
    (D₁ : ComponentSIHODecoder k r₁) (D₂ : ComponentSIHODecoder k r₂)
    (π : Equiv.Perm (Fin M × Fin k)) (σ : ℝ) (r : GPCBCoord M k r₁ r₂ → ℝ) (J : ℕ) :
    gpcbTurboExtrinsic1 D₁ D₂ π σ r (J + 1) =
      gpcbHalfIter1 D₁ σ r (gpcbTurboExtrinsic D₁ D₂ π σ r J) := by
  rfl

/-- Total updated systematic soft output `gpcbSys r + w₁^{(J)} + w₂^{(J)}` after `J` turbo
iterations (Section 4.2, Fig. 7, `paper.md` lines 235–244), summing the channel systematic
observations with the final-iteration extrinsic outputs of both component decoders. -/
noncomputable def gpcbTurboSoftOutput {M k r₁ r₂ : ℕ}
    (D₁ : ComponentSIHODecoder k r₁) (D₂ : ComponentSIHODecoder k r₂)
    (π : Equiv.Perm (Fin M × Fin k)) (σ : ℝ) (r : GPCBCoord M k r₁ r₂ → ℝ) (J : ℕ) :
    Fin M × Fin k → ℝ :=
  gpcbSys r + gpcbTurboExtrinsic1 D₁ D₂ π σ r J + gpcbTurboExtrinsic D₁ D₂ π σ r J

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

/-- **Zero-confidence pass-through**: if both component decoders output zero confidence `Φ = 0`,
then every turbo iteration produces identically zero extrinsic information `w₁^{(J)} = 0` and
`w₂^{(J)} = 0`, leaving the soft output equal to the raw channel systematic observations
`gpcbSys r`. -/
theorem gpcbTurboSoftOutput_zero_conf {M k r₁ r₂ : ℕ}
    (D₁ : ComponentSIHODecoder k r₁) (D₂ : ComponentSIHODecoder k r₂)
    (π : Equiv.Perm (Fin M × Fin k)) {σ : ℝ} (hσ : σ ≠ 0)
    (r : GPCBCoord M k r₁ r₂ → ℝ)
    (hconf₁ : ∀ y, D₁.confidence y = 0)
    (hconf₂ : ∀ y, D₂.confidence y = 0) (J : ℕ) :
    gpcbTurboExtrinsic1 D₁ D₂ π σ r J = 0 ∧
      gpcbTurboExtrinsic D₁ D₂ π σ r J = 0 ∧
      gpcbTurboSoftOutput D₁ D₂ π σ r J = gpcbSys r := by
  have hextr1 : ∀ j, gpcbTurboExtrinsic1 D₁ D₂ π σ r j = 0 := by
    intro j
    cases j with
    | zero => rfl
    | succ j =>
      rw [gpcbTurboExtrinsic1_succ]
      ext p
      unfold gpcbHalfIter1 componentSISOExtrinsic
      rw [hconf₁]
      exact soleymaniExtrinsic_zero hσ
  have hextr2 : ∀ j, gpcbTurboExtrinsic D₁ D₂ π σ r j = 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j _ =>
      rw [gpcbTurboExtrinsic_succ]
      ext p
      unfold gpcbTurboStep gpcbHalfIter2 componentSISOExtrinsic
      rw [hconf₂]
      exact soleymaniExtrinsic_zero hσ
  refine ⟨hextr1 J, hextr2 J, ?_⟩
  unfold gpcbTurboSoftOutput
  rw [hextr1 J, hextr2 J, add_zero, add_zero]

/-- **Strict reliability reinforcement and zero-error recovery**: if at iteration `J + 1` the
second component decoder recovers the true interleaved information bits `u ∘ π` with confidence
`0 < Φ₂ < 1`, then:
1. Decoder 2's extrinsic information `w₂^{(J+1)}` strictly reinforces `u` at every bit;
2. whenever `1 / 2 ≤ Φ₂`, the full APP soft output `r_sys + w₁^{(J+1)} + w₂^{(J+1)}` recovers `u`
   with zero errors regardless of channel systematic bit errors or `w₁^{(J+1)}`;
3. for arbitrary `0 < Φ₂ < 1`, whenever Decoder 1's updated reliability `r_sys + w₁^{(J+1)}` does
   not oppose `u`, the final hard decision recovers `u` with zero errors. -/
theorem gpcbTurbo_reinforces_correct {M k r₁ r₂ : ℕ}
    (D₁ : ComponentSIHODecoder k r₁) (D₂ : ComponentSIHODecoder k r₂)
    (π : Equiv.Perm (Fin M × Fin k)) {σ : ℝ} (hσ : σ ≠ 0)
    (r : GPCBCoord M k r₁ r₂ → ℝ) (u : Fin M × Fin k → ZMod 2) (J : ℕ)
    (hdec₂ : ∀ m : Fin M, ∀ j : Fin k,
      D₂.decode (gpcbDec2Input π r (gpcbTurboExtrinsic1 D₁ D₂ π σ r (J + 1)) m)
        (Sum.inl j) = u (π (m, j)))
    (hconf₂_pos : ∀ m : Fin M,
      0 < D₂.confidence
        (gpcbDec2Input π r (gpcbTurboExtrinsic1 D₁ D₂ π σ r (J + 1)) m))
    (hconf₂_lt : ∀ m : Fin M,
      D₂.confidence
        (gpcbDec2Input π r (gpcbTurboExtrinsic1 D₁ D₂ π σ r (J + 1)) m) < 1) :
    (∀ p : Fin M × Fin k, 0 < bpskSign (u p) * gpcbTurboExtrinsic D₁ D₂ π σ r (J + 1) p) ∧
      ((∀ m : Fin M,
          1 / 2 ≤ D₂.confidence
            (gpcbDec2Input π r (gpcbTurboExtrinsic1 D₁ D₂ π σ r (J + 1)) m)) →
        gpcbTurboHardDecision D₁ D₂ π σ r (J + 1) = u) ∧
      ((∀ p : Fin M × Fin k,
          0 ≤ bpskSign (u p) * (gpcbSys r p + gpcbTurboExtrinsic1 D₁ D₂ π σ r (J + 1) p)) →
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
    rw [← gpcbTurboExtrinsic1_succ, hd]
    exact mul_soleymaniExtrinsic_pos hσ (hconf₂_pos q.1) (hconf₂_lt q.1)
      (bpskSign_eq_one_or_neg_one (u p))
  refine ⟨hrein, fun hhalf ↦ ?_, fun hsys1 ↦ ?_⟩
  · ext p
    rw [gpcbTurboHardDecision, hardDecision_apply]
    apply hardDecisionBit_eq_of_mul_bpskSign_pos
    unfold gpcbTurboSoftOutput
    rw [Pi.add_apply, Pi.add_apply, gpcbTurboExtrinsic_succ]
    unfold gpcbTurboStep gpcbHalfIter2 componentSISOExtrinsic
    set q := π.symm p
    have hq : π q = p := Equiv.apply_symm_apply π p
    have hd := hdec₂ q.1 q.2
    rw [Prod.mk.eta, hq] at hd
    have hblk : gpcbDec2Input π r (gpcbTurboExtrinsic1 D₁ D₂ π σ r (J + 1)) q.1 (Sum.inl q.2) =
        gpcbSys r p + gpcbTurboExtrinsic1 D₁ D₂ π σ r (J + 1) p := by
      simp only [gpcbDec2Input, Sum.elim_inl, Prod.mk.eta, hq, gpcbTurboExtrinsic1_succ]
    change 0 < bpskSign (u p) * ((gpcbSys r p + gpcbTurboExtrinsic1 D₁ D₂ π σ r (J + 1) p) +
      soleymaniExtrinsic
        (gpcbDec2Input π r (gpcbHalfIter1 D₁ σ r (gpcbTurboExtrinsic D₁ D₂ π σ r J)) q.1
          (Sum.inl q.2))
        σ
        (D₂.confidence
          (gpcbDec2Input π r (gpcbHalfIter1 D₁ σ r (gpcbTurboExtrinsic D₁ D₂ π σ r J)) q.1))
        (bpskSign (D₂.decode
          (gpcbDec2Input π r (gpcbHalfIter1 D₁ σ r (gpcbTurboExtrinsic D₁ D₂ π σ r J)) q.1)
          (Sum.inl q.2))))
    rw [← gpcbTurboExtrinsic1_succ, ← hblk, hd]
    exact mul_add_soleymaniExtrinsic_pos_of_half_le hσ (hhalf q.1) (hconf₂_lt q.1)
      (bpskSign_eq_one_or_neg_one (u p))
  · ext p
    rw [gpcbTurboHardDecision, hardDecision_apply]
    apply hardDecisionBit_eq_of_mul_bpskSign_pos
    unfold gpcbTurboSoftOutput
    rw [Pi.add_apply, Pi.add_apply, mul_add]
    linarith [hsys1 p, hrein p]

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
`boundedDistSIHO` or `cyclicLightSIHO`), and any noise realization `r` whose decoding trajectory
avoids the measure-zero coordinate hyperplanes `0` through iteration `J`, modulating `r` by `c`
modulates the `J`-iteration extrinsic vector and soft output by `u`. -/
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
  have hhalf1 : ∀ t < J,
      gpcbHalfIter1 D₁ σ (bpskModulate c r) (bpskModulate u (gpcbTurboExtrinsic D₁ D₂ π σ r t)) =
        bpskModulate u (gpcbHalfIter1 D₁ σ r (gpcbTurboExtrinsic D₁ D₂ π σ r t)) := by
    intro t htJ
    ext ⟨m, j⟩
    unfold gpcbHalfIter1 componentSISOExtrinsic
    rw [← hsys_c, gpcbDec1Input_modulate]
    obtain ⟨hdec, hconf⟩ := hEq₁ (gpcbBlock1 c m) (hconst.1 m) _ (hTraj₁ t htJ m)
    rw [hdec, hconf, bpskModulate_apply, Pi.add_apply, bpskSign_add]
    simp only [gpcbBlock1_inl, hsys_c, bpskModulate_apply]
    exact soleymaniExtrinsic_mul_bipolar (bpskSign_eq_one_or_neg_one (u (m, j)))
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
      rw [hhalf1 t htJ]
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
  have hextr1 : gpcbTurboExtrinsic1 D₁ D₂ π σ (bpskModulate c r) J =
      bpskModulate u (gpcbTurboExtrinsic1 D₁ D₂ π σ r J) := by
    cases J with
    | zero =>
      ext p
      simp [gpcbTurboExtrinsic1_zero, bpskModulate_apply]
    | succ J =>
      rw [gpcbTurboExtrinsic1_succ, gpcbTurboExtrinsic1_succ, hextr J (Nat.le_succ J)]
      exact hhalf1 J (Nat.lt_succ_self J)
  refine ⟨hextr J le_rfl, ?_⟩
  ext p
  unfold gpcbTurboSoftOutput
  rw [Pi.add_apply, Pi.add_apply, hextr1, hextr J le_rfl, gpcbSys_bpskModulate, hsys_c,
    bpskModulate_apply, bpskModulate_apply, bpskModulate_apply, Pi.add_apply, Pi.add_apply,
    mul_add, mul_add]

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
  have hw1_nonneg : ∀ s, ∀ p, 0 ≤ gpcbTurboExtrinsic1 D D π 1 r₀ s p := by
    intro s
    cases s with
    | zero => intro p; simp [gpcbTurboExtrinsic1_zero]
    | succ s =>
      rw [gpcbTurboExtrinsic1_succ]
      exact (hstep_nonneg _ (hw_nonneg s)).2.1
  have hst := hstep_nonneg _ (hw_nonneg t)
  have hsoft_pos : ∀ p, 0 < gpcbTurboSoftOutput D D π 1 r₀ t p := fun p ↦ by
    unfold gpcbTurboSoftOutput
    rw [Pi.add_apply, Pi.add_apply]
    linarith [hsys p, hw1_nonneg t p, hw_nonneg t p]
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

/-- **Systematic channel-error recovery witness**: even when a raw channel systematic bit has the
wrong sign (`gpcbSys r_err (0, 0) = -0.2 < 0` for `u = 0`), a `1`-iteration GPCB turbo pass with
`boundedDistSIHO` corrects the bit via Decoder 1's extrinsic update `w₁^{(1)}` and recovers
`u = 0` with zero errors via `gpcbTurbo_reinforces_correct`. -/
theorem gpcbTurbo_systematic_error_recovery_witness :
    let P := hamming74ParityMatrix
    let π := diagonalInterleaver (by decide : 0 < 2) 4
    let D := boundedDistSIHO (CodingTheory.systematicCode P) 1
      (fun d ↦ (3 / 4 : ℝ) / (1 + d / 4))
    let r_err : GPCBCoord 2 4 3 3 → ℝ :=
      mkGPCBWord (fun p ↦ if p = (0, 0) then -0.2 else 1) (fun _ ↦ 1) (fun _ ↦ 1)
    gpcbSys r_err (0, 0) < 0 ∧
      gpcbTurboHardDecision D D π 1 r_err 1 = 0 := by
  intro P π D r_err
  have hlt0 : gpcbSys r_err (0, 0) < 0 := by
    rw [gpcbSys_mkGPCBWord]
    norm_num
  have hconf_pos : ∀ y, 0 < D.confidence y := fun y ↦ by
    change 0 < (3 / 4 : ℝ) / (1 + destructiveDist y _ / 4)
    have hden : 0 < 1 + destructiveDist y (bpskWord (boundedDistDecode
        (CodingTheory.systematicCode P) 1 y)) / 4 := by
      linarith [destructiveDist_nonneg y (bpskWord (boundedDistDecode
        (CodingTheory.systematicCode P) 1 y))]
    positivity
  have hconf_lt : ∀ y, D.confidence y < 1 := fun y ↦ by
    change (3 / 4 : ℝ) / (1 + destructiveDist y _ / 4) < 1
    have hden : 1 ≤ 1 + destructiveDist y (bpskWord (boundedDistDecode
        (CodingTheory.systematicCode P) 1 y)) / 4 := by
      linarith [destructiveDist_nonneg y (bpskWord (boundedDistDecode
        (CodingTheory.systematicCode P) 1 y))]
    rw [div_lt_one (by linarith)]
    linarith
  have hd_le : ∀ m, hammingDist (hardDecision (gpcbDec1Input r_err 0 m)) 0 ≤ 1 := by
    intro m
    have hsub : (Finset.univ.filter fun i : Fin 4 ⊕ Fin 3 ↦
        hardDecision (gpcbDec1Input r_err 0 m) i ≠ 0) ⊆ {Sum.inl 0} := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_singleton]
      rcases i with j | j
      · by_cases hj : j = 0
        · rw [hj]
        · exfalso
          apply hi.2
          have hne : (m, j) ≠ (0, 0) := fun h ↦ hj (congrArg Prod.snd h)
          simp only [hardDecision_apply, gpcbDec1Input, Sum.elim_inl, Pi.zero_apply, add_zero,
            hardDecisionBit_eq_zero_iff]
          dsimp only [r_err]
          rw [gpcbSys_mkGPCBWord, ite_eq_right hne]
          norm_num
      · exfalso
        apply hi.2
        simp [hardDecision_apply, gpcbDec1Input, r_err, hardDecisionBit_eq_zero_iff]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hdec1 : ∀ m, D.decode (gpcbDec1Input r_err 0 m) = 0 := fun m ↦
    boundedDistDecode_eq_of_unique hamming74_minDist_ge_three
      (CodingTheory.systematicCode P).zero_mem (hd_le m)
  have hw1_pos : ∀ p, 0 ≤ gpcbSys r_err p + gpcbTurboExtrinsic1 D D π 1 r_err 1 p := by
    intro ⟨m, j⟩
    rw [gpcbTurboExtrinsic1_succ, gpcbTurboExtrinsic_zero]
    unfold gpcbHalfIter1 componentSISOExtrinsic
    rw [hdec1 m, Pi.zero_apply, bpskSign_zero]
    have hdest : destructiveDist (gpcbDec1Input r_err 0 m)
        (bpskWord (D.decode (gpcbDec1Input r_err 0 m))) ≤ 1.44 := by
      rw [hdec1 m]
      have hsub : destructiveSet (gpcbDec1Input r_err 0 m) (bpskWord 0) ⊆ {Sum.inl 0} := by
        intro i hi
        rw [mem_destructiveSet_iff_of_bipolar _ _
          (by rw [bpskWord_apply]; exact bpskSign_eq_one_or_neg_one _)] at hi
        rw [Finset.mem_singleton]
        rcases i with a | a
        · by_cases ha : a = 0
          · rw [ha]
          · exfalso
            have hne : (m, a) ≠ (0, 0) := fun h ↦ ha (congrArg Prod.snd h)
            simp only [gpcbDec1Input, Sum.elim_inl, Pi.zero_apply, add_zero,
              bpskWord_apply, bpskSign_zero, mul_one] at hi
            dsimp only [r_err] at hi
            rw [gpcbSys_mkGPCBWord, ite_eq_right hne] at hi
            linarith
        · exfalso
          simp only [gpcbDec1Input, Sum.elim_inr, r_err, gpcbPar1_mkGPCBWord, bpskWord_apply,
            Pi.zero_apply, bpskSign_zero, mul_one] at hi
          linarith
      calc destructiveDist (gpcbDec1Input r_err 0 m) (bpskWord 0)
          ≤ ∑ i ∈ ({Sum.inl 0} : Finset (Fin 4 ⊕ Fin 3)),
              (gpcbDec1Input r_err 0 m i - bpskWord 0 i) ^ 2 :=
            destructiveDist_le_sum_of_subset _ _ hsub
        _ = (gpcbDec1Input r_err 0 m (Sum.inl 0) - 1) ^ 2 := by simp
        _ ≤ 1.44 := by
          simp only [gpcbDec1Input, Sum.elim_inl, Pi.zero_apply, add_zero]
          dsimp only [r_err]
          rw [gpcbSys_mkGPCBWord]
          split_ifs <;> norm_num
    have hconf_ge : 1 / 2 ≤ D.confidence (gpcbDec1Input r_err 0 m) := by
      have hdec1' : boundedDistDecode (CodingTheory.systematicCode P) 1
          (gpcbDec1Input r_err 0 m) = 0 := hdec1 m
      change 1 / 2 ≤ (3 / 4 : ℝ) / (1 + destructiveDist (gpcbDec1Input r_err 0 m)
        (bpskWord (boundedDistDecode (CodingTheory.systematicCode P) 1
          (gpcbDec1Input r_err 0 m))) / 4)
      rw [hdec1']
      have hden : 0 < 1 + destructiveDist (gpcbDec1Input r_err 0 m) (bpskWord 0) / 4 := by
        linarith [destructiveDist_nonneg (gpcbDec1Input r_err 0 m) (bpskWord 0)]
      rw [le_div_iff₀ hden]
      rw [hdec1 m] at hdest
      linarith
    have hpos := mul_add_soleymaniExtrinsic_pos_of_half_le
      (r := gpcbDec1Input r_err 0 m (Sum.inl j)) (σ := 1)
      (Φ := D.confidence (gpcbDec1Input r_err 0 m)) (d := 1)
      one_ne_zero hconf_ge (hconf_lt _) (Or.inl rfl)
    rw [one_mul] at hpos
    change 0 ≤ gpcbSys r_err (m, j) +
      soleymaniExtrinsic (gpcbDec1Input r_err 0 m (Sum.inl j)) 1
        (D.confidence (gpcbDec1Input r_err 0 m)) 1
    have hin : gpcbDec1Input r_err 0 m (Sum.inl j) = gpcbSys r_err (m, j) := by
      simp [gpcbDec1Input]
    rw [← hin]
    exact hpos.le
  have hd2_le : ∀ m, hammingDist (hardDecision
      (gpcbDec2Input π r_err (gpcbTurboExtrinsic1 D D π 1 r_err 1) m)) 0 ≤ 1 := by
    intro m
    have hzero : hardDecision
        (gpcbDec2Input π r_err (gpcbTurboExtrinsic1 D D π 1 r_err 1) m) = 0 := by
      ext (j | j)
      · simp only [hardDecision_apply, gpcbDec2Input, Sum.elim_inl, Pi.zero_apply,
          hardDecisionBit_eq_zero_iff]
        exact hw1_pos (π (m, j))
      · simp [hardDecision_apply, gpcbDec2Input, r_err, hardDecisionBit_eq_zero_iff]
    rw [hzero, hammingDist_self]
    exact Nat.zero_le 1
  have hdec2 : ∀ m j, D.decode
      (gpcbDec2Input π r_err (gpcbTurboExtrinsic1 D D π 1 r_err 1) m) (Sum.inl j) = 0 := by
    intro m j
    change boundedDistDecode (CodingTheory.systematicCode P) 1
      (gpcbDec2Input π r_err (gpcbTurboExtrinsic1 D D π 1 r_err 1) m) (Sum.inl j) = 0
    rw [boundedDistDecode_eq_of_unique hamming74_minDist_ge_three
      (CodingTheory.systematicCode P).zero_mem (hd2_le m), Pi.zero_apply]
  have hrec := (gpcbTurbo_reinforces_correct D D π one_ne_zero r_err 0 0 hdec2
    (fun m ↦ hconf_pos _) (fun m ↦ hconf_lt _)).2.2
  refine ⟨hlt0, hrec fun p ↦ ?_⟩
  simpa [bpskSign_zero, one_mul] using hw1_pos p

private lemma cyclicHamming74_gen_dvd :
    (Polynomial.X ^ 3 + Polynomial.X + 1 : (ZMod 2)[X]) ∣ Polynomial.X ^ 7 - 1 := by
  refine ⟨Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X + 1, ?_⟩
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    change ((2 : ℕ) : (ZMod 2)[X]) = 0
    rw [← Polynomial.C_eq_natCast]
    have : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [this, map_zero]
  have hneg : (-1 : (ZMod 2)[X]) = 1 := by
    rw [← Polynomial.C_1, ← Polynomial.C_neg]
    congr 1
  calc (Polynomial.X ^ 7 - 1 : (ZMod 2)[X])
      = Polynomial.X ^ 7 + (-1 : (ZMod 2)[X]) := sub_eq_add_neg _ _
    _ = Polynomial.X ^ 7 + 1 := by rw [hneg]
    _ = Polynomial.X ^ 7 + 2 * Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 +
          2 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1 := by
      rw [h2]; ring
    _ = (Polynomial.X ^ 3 + Polynomial.X + 1) *
          (Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X + 1) := by ring

private lemma cyclicHamming74_gen_monic :
    (Polynomial.X ^ 3 + Polynomial.X + 1 : (ZMod 2)[X]).Monic := by
  have hdeg :
      (Polynomial.X + 1 : (ZMod 2)[X]).degree < (Polynomial.X ^ 3 : (ZMod 2)[X]).degree := by
    have h1 : (Polynomial.X + 1 : (ZMod 2)[X]).degree ≤ 1 :=
      (Polynomial.degree_add_le _ _).trans
        (max_le Polynomial.degree_X_le (Polynomial.degree_one_le.trans (by norm_num)))
    rw [Polynomial.degree_X_pow]
    exact h1.trans_lt (by norm_num)
  simpa [add_assoc] using (Polynomial.monic_X_pow 3).add_of_left hdeg

private lemma cyclicHamming74_gen_natDegree :
    (Polynomial.X ^ 3 + Polynomial.X + 1 : (ZMod 2)[X]).natDegree = 3 := by
  have h1 : (Polynomial.X + 1 : (ZMod 2)[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
  have hlt : (Polynomial.X + 1 : (ZMod 2)[X]).natDegree <
      (Polynomial.X ^ 3 : (ZMod 2)[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    omega
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

private lemma cyclicHamming74_minDist_ge_three :
    ∀ w ∈ cyclicCodeOfGenPoly 7 (Polynomial.X ^ 3 + Polynomial.X + 1 : (ZMod 2)[X]),
      w ≠ 0 → 3 ≤ hammingNorm w := by
  obtain ⟨_, _, _, _, hrel⟩ := Coding.cyclicHammingSeven_witness_zmod_two
  rw [Coding.relHammingMinDist_def, Fintype.card_fin] at hrel
  have hmin : (cyclicCodeOfGenPoly 7 (Polynomial.X ^ 3 + Polynomial.X + 1 : (ZMod 2)[X]) :
      Set (Fin 7 → ZMod 2)).hammingMinDist = 3 := by
    have hq : ((cyclicCodeOfGenPoly 7 (Polynomial.X ^ 3 + Polynomial.X + 1 : (ZMod 2)[X]) :
        Set (Fin 7 → ZMod 2)).hammingMinDist : ℝ) = 3 := by
      linarith
    exact_mod_cast hq
  intro w hw hw0
  have hle := Set.hammingMinDist_le hw
    (cyclicCodeOfGenPoly 7 (Polynomial.X ^ 3 + Polynomial.X + 1 : (ZMod 2)[X])).zero_mem hw0
  rw [hmin, hammingDist_zero_right] at hle
  exact hle

/-- **Concrete Section 2 cyclic-permutation light SIHO turbo witness**: on the `[20, 8]` GPCB
code built from `[7, 4, 3]` cyclic Hamming (`g = X ^ 3 + X + 1`) with `diagonalInterleaver`,
`cyclicLightSIHO` (`K_perm = 4`, `p = 1`, `threshold = 3.0`, `Φ = (1/2) e^{-Dist}`),
noise `σ = 1`, a nonzero information word `u₀ ≠ 0`, a corrupted received vector containing a
sign-flipped parity error, and `J = 4` turbo iterations, equivariance holds and the turbo decoder
recovers `u₀` with zero bit errors. -/
theorem iterativeDecoding_cyclicLightSIHO_nonvacuity_witness :
    let g : (ZMod 2)[X] := Polynomial.X ^ 3 + Polynomial.X + 1
    let P := cyclicGenParityMatrix 4 3 g
    let π := diagonalInterleaver (by decide : 0 < 2) 4
    let D := cyclicLightSIHO 1 (by decide : 0 < 4) (by decide : 4 ≤ 4 + 3)
      (cyclicGenSysEncode (r := 3) g) 3.0 (fun d ↦ (1 / 2 : ℝ) * Real.exp (-d))
    let u₀ : Fin 2 × Fin 4 → ZMod 2 := fun p ↦ if p = (0, 0) then 1 else 0
    let c₀ := gpcbEncoder P P π u₀
    let r₀ : GPCBCoord 2 4 3 3 → ℝ :=
      mkGPCBWord (fun _ ↦ 1) (fun p ↦ if p = (0, 0) then -0.5 else 1) (fun _ ↦ 1)
    u₀ ≠ 0 ∧
      IsNonzeroCodewordEquivariant (CodingTheory.systematicCode P) D ∧
      gpcbTurboHardDecision D D π 1 (bpskModulate c₀ r₀) 4 = u₀ ∧
      hammingDist (gpcbTurboHardDecision D D π 1 (bpskModulate c₀ r₀) 4) u₀ = 0 := by
  intro g P π D u₀ c₀ r₀
  have hu₀ : u₀ ≠ 0 := by
    intro h
    have h0 := congrFun h (0, 0)
    simp [u₀] at h0
  have hEq : IsNonzeroCodewordEquivariant (CodingTheory.systematicCode P) D :=
    cyclicLightSIHO_cyclicCodeOfGenPoly_equivariant 1 (by decide : 0 < 4)
      (by decide : 4 ≤ 4 + 3) cyclicHamming74_gen_monic cyclicHamming74_gen_dvd
      cyclicHamming74_gen_natDegree 3.0 (fun d ↦ (1 / 2 : ℝ) * Real.exp (-d))
  have hconf_pos : ∀ y, 0 < D.confidence y := fun y ↦ by
    change 0 < (1 / 2 : ℝ) * Real.exp (-(destructiveDist y _))
    positivity
  have hconf_lt : ∀ y, D.confidence y < 1 := fun y ↦ by
    have hle : Real.exp (-(destructiveDist y (bpskWord (D.decode y)))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (destructiveDist_nonneg _ _))
    change (1 / 2 : ℝ) * Real.exp (-(destructiveDist y (bpskWord (D.decode y)))) < 1
    linarith
  have hdec_zero_of : ∀ (y : Fin 4 ⊕ Fin 3 → ℝ),
      (∀ j : Fin 4, 1 ≤ y (Sum.inl j)) →
      (∀ j : Fin 3, j ≠ 0 → 1 ≤ y (Sum.inr j)) →
      (y (Sum.inr 0) = -0.5 ∨ 1 ≤ y (Sum.inr 0)) →
      D.decode y = 0 := by
    intro y hyl hyr hy0
    let y' : Fin 7 → ℝ := fun i ↦ y (finSumFinEquiv.symm i)
    let i₀ : Fin 7 := (finSumFinEquiv (m := 4) (n := 3)) (Sum.inr 0)
    have hy'_ge : ∀ i : Fin 7, i ≠ i₀ → 1 ≤ y' i := by
      intro i hi
      dsimp only [y']
      obtain ⟨x, rfl⟩ := (finSumFinEquiv (m := 4) (n := 3)).surjective i
      simp only [Equiv.symm_apply_apply]
      rcases x with j | j
      · exact hyl j
      · exact hyr j (fun h ↦ hi (by rw [h]))
    have hy'0 : y' i₀ = -0.5 ∨ 1 ≤ y' i₀ := by
      dsimp only [y', i₀]
      rw [Equiv.symm_apply_apply]
      exact hy0
    have hcost_zero : destructiveDist y' (bpskWord 0) < 3.0 := by
      have hsub : destructiveSet y' (bpskWord 0) ⊆ {i₀} := by
        intro i hi
        rw [mem_destructiveSet_iff_of_bipolar _ _
          (by rw [bpskWord_apply]; exact bpskSign_eq_one_or_neg_one _)] at hi
        rw [Finset.mem_singleton]
        by_contra hne
        have hge := hy'_ge i hne
        simp only [bpskWord_apply, Pi.zero_apply, bpskSign_zero, mul_one] at hi
        linarith
      have hle : destructiveDist y' (bpskWord 0) ≤ (y' i₀ - 1) ^ 2 := by
        calc destructiveDist y' (bpskWord 0)
            ≤ ∑ i ∈ ({i₀} : Finset (Fin 7)), (y' i - bpskWord 0 i) ^ 2 :=
              destructiveDist_le_sum_of_subset _ _ hsub
          _ = (y' i₀ - 1) ^ 2 := by simp
      rcases hy'0 with h | h
      · rw [h] at hle
        linarith
      · have h0 : destructiveSet y' (bpskWord 0) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi
          rw [mem_destructiveSet_iff_of_bipolar _ _
            (by rw [bpskWord_apply]; exact bpskSign_eq_one_or_neg_one _)] at hi
          simp only [bpskWord_apply, Pi.zero_apply, bpskSign_zero, mul_one] at hi
          by_cases hEq0 : i = i₀
          · rw [hEq0] at hi; linarith
          · linarith [hy'_ge i hEq0]
        rw [destructiveDist_eq_zero_of_empty h0]
        norm_num
    have hcost_nz : ∀ c ∈ cyclicCodeOfGenPoly 7 g, c ≠ 0 →
        (3.0 : ℝ) ≤ destructiveDist y' (bpskWord c) := by
      intro c hc hc0
      have hnorm := cyclicHamming74_minDist_ge_three c hc hc0
      let S := (Finset.univ.filter fun i : Fin 7 ↦ c i ≠ 0) \ {i₀}
      have hS_sub : S ⊆ destructiveSet y' (bpskWord c) := by
        intro i hi
        have hi' := Finset.mem_sdiff.mp hi
        have hc1 : c i = 1 := by
          have hci : c i ≠ 0 := (Finset.mem_filter.mp hi'.1).2
          revert hci
          generalize c i = b
          decide +revert
        have hne : i ≠ i₀ := fun h ↦ hi'.2 (Finset.mem_singleton.mpr h)
        rw [mem_destructiveSet_iff_of_bipolar _ _
          (by rw [bpskWord_apply]; exact bpskSign_eq_one_or_neg_one _)]
        rw [bpskWord_apply, hc1, bpskSign_one]
        linarith [hy'_ge i hne]
      have hS_card : 2 ≤ S.card := by
        have hsub : Finset.univ.filter (fun i : Fin 7 ↦ c i ≠ 0) ⊆ S ∪ {i₀} := by
          intro i hi
          by_cases h : i = i₀
          · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr h)
          · exact Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨hi, Finset.mem_singleton.not.mpr h⟩)
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le S {i₀})
        simp only [Finset.card_singleton] at hle
        change 3 ≤ (Finset.univ.filter fun i : Fin 7 ↦ c i ≠ 0).card at hnorm
        omega
      have hterm : ∀ i ∈ S, (4 : ℝ) ≤ (y' i - bpskWord c i) ^ 2 := by
        intro i hi
        have hi' := Finset.mem_sdiff.mp hi
        have hc1 : c i = 1 := by
          have hci : c i ≠ 0 := (Finset.mem_filter.mp hi'.1).2
          revert hci
          generalize c i = b
          decide +revert
        have hne : i ≠ i₀ := fun h ↦ hi'.2 (Finset.mem_singleton.mpr h)
        rw [bpskWord_apply, hc1, bpskSign_one]
        nlinarith [hy'_ge i hne]
      have hsum_le : ∑ i ∈ S, (4 : ℝ) ≤ ∑ i ∈ S, (y' i - bpskWord c i) ^ 2 :=
        Finset.sum_le_sum hterm
      have hsum_ge : (8 : ℝ) ≤ ∑ i ∈ S, (4 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hS_real : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS_card
        linarith
      have hsub_le : ∑ i ∈ S, (y' i - bpskWord c i) ^ 2 ≤ destructiveDist y' (bpskWord c) :=
        sum_le_destructiveDist_of_subset y' (bpskWord c) hS_sub
      linarith
    have hex_cand : ∃ idx : Fin (4 * 2 ^ 1),
        cyclicLightCandidate 1 (by decide : 4 ≤ 4 + 3) (cyclicGenSysEncode (r := 3) g) y' idx =
          0 := by
      let t₀ : Fin 7 :=
        cyclicWindowOrder (Nat.le_add_right 4 3) y' (Fin.castLE (by decide : 4 ≤ 4 + 3) (0 : Fin 4))
      let perm_t₀ := ((cyclicShiftPerm 7) ^ t₀.val).symm
      let y_sys : Fin 4 → ℝ := fun j ↦ y' (perm_t₀ (Fin.castAdd 3 j))
      by_cases hpos : ∀ j : Fin 4, 0 < y_sys j
      · refine ⟨finProdFinEquiv ((0 : Fin 4), 0), ?_⟩
        rw [cyclicLightCandidate_apply]
        have hhd : hardDecision y_sys = 0 := by
          ext j
          rw [hardDecision_apply, Pi.zero_apply]
          exact (hardDecisionBit_eq_zero_iff _).mpr (hpos j).le
        change ((cyclicShiftEquiv (ZMod 2) 7).symm ^ t₀.val)
            (cyclicGenSysEncode (r := 3) g (hardDecision y_sys +
              leastRelErrorPattern 1 y_sys 0)) = 0
        rw [hhd, leastRelErrorPattern_zero, add_zero, map_zero, map_zero]
      · push Not at hpos
        obtain ⟨j₀, hj₀⟩ := hpos
        have hj₀_eq : perm_t₀ (Fin.castAdd 3 j₀) = i₀ := by
          by_contra hne
          linarith [hy'_ge _ hne]
        have hy_j₀ : y_sys j₀ = -0.5 := by
          dsimp only [y_sys]
          rw [hj₀_eq]
          rcases hy'0 with h | h
          · exact h
          · exfalso; dsimp only [y_sys] at hj₀; rw [hj₀_eq] at hj₀; linarith
        have hy_other : ∀ j : Fin 4, j ≠ j₀ → 1 ≤ y_sys j := by
          intro j hj
          apply hy'_ge
          intro heq
          apply hj
          apply Fin.ext
          have hinj := perm_t₀.injective (heq.trans hj₀_eq.symm)
          simpa using congrArg Fin.val hinj
        have hhd : hardDecision y_sys = Pi.single j₀ 1 := by
          ext j
          by_cases hj : j = j₀
          · subst hj
            simp only [hardDecision_apply, Pi.single_eq_same]
            rw [hardDecisionBit_eq_one_iff, hy_j₀]
            norm_num
          · simp only [hardDecision_apply, Pi.single_eq_of_ne hj]
            rw [hardDecisionBit_eq_zero_iff]
            linarith [hy_other j hj]
        let σ := reliabilitySortPerm y_sys
        have hrank_j₀ : (σ.symm j₀).val = 3 := by
          by_contra hne
          have hlt : σ.symm j₀ < 3 := Fin.lt_def.mpr (by have := (σ.symm j₀).isLt; omega)
          have hant := reliabilitySortedWord_antitone y_sys hlt.le
          simp only [reliabilitySortedWord_apply] at hant
          change |y_sys (σ 3)| ≤ |y_sys (σ (σ.symm j₀))| at hant
          rw [Equiv.apply_symm_apply] at hant
          have hne3 : σ 3 ≠ j₀ := fun h ↦ hne (by rw [← h, Equiv.symm_apply_apply]; rfl)
          have h1 := hy_other (σ 3) hne3
          rw [hy_j₀] at hant
          have h_abs1 : |(-0.5 : ℝ)| = 0.5 := by norm_num
          have h_abs2 : |y_sys (σ 3)| = y_sys (σ 3) := abs_of_nonneg (by linarith)
          rw [h_abs1, h_abs2] at hant
          linarith
        have hpat : leastRelErrorPattern 1 y_sys ⟨1, by decide⟩ = Pi.single j₀ 1 := by
          ext j
          rw [leastRelErrorPattern_apply]
          change (if 4 - 1 ≤ (σ.symm j).val then
              if Nat.testBit 1 ((σ.symm j).val - (4 - 1)) then (1 : ZMod 2) else 0
            else 0) = (Pi.single j₀ (1 : ZMod 2) : Fin 4 → ZMod 2) j
          by_cases hj : j = j₀
          · subst hj
            rw [hrank_j₀]
            simp [Pi.single_eq_same]
          · have hlt : (σ.symm j).val < 3 := by
              have hne' : σ.symm j ≠ σ.symm j₀ := fun h ↦ hj (σ.symm.injective h)
              have hval_ne : (σ.symm j).val ≠ 3 := fun h ↦ hne' (Fin.ext (by rw [h, hrank_j₀]))
              have := (σ.symm j).isLt
              omega
            have hnot : ¬ (4 - 1 ≤ (σ.symm j).val) := by omega
            rw [ite_eq_right hnot, Pi.single_eq_of_ne hj]
        refine ⟨finProdFinEquiv ((0 : Fin 4), ⟨1, by decide⟩), ?_⟩
        rw [cyclicLightCandidate_apply]
        change ((cyclicShiftEquiv (ZMod 2) 7).symm ^ t₀.val)
            (cyclicGenSysEncode (r := 3) g (hardDecision y_sys +
              leastRelErrorPattern 1 y_sys ⟨1, by decide⟩)) = 0
        rw [hhd, hpat, zmod2_add_self, map_zero, map_zero]
    have hlt_cost : destructiveDist y' (bpskWord
        (cyclicLightDecode 1 (by decide : 0 < 4) (by decide : 4 ≤ 4 + 3)
          (cyclicGenSysEncode (r := 3) g)
          (fun y'' c ↦ destructiveDist y'' (bpskWord c)) 3.0 y')) < 3.0 := by
      obtain ⟨idx, hidx⟩ := hex_cand
      exact cyclicLightDecode_cost_lt_of_exists 1 (by decide : 0 < 4) (by decide : 4 ≤ 4 + 3)
        (cyclicGenSysEncode (r := 3) g) (fun y'' c ↦ destructiveDist y'' (bpskWord c)) 3.0 y'
        ⟨idx, by rw [hidx]; exact hcost_zero⟩
    have hmem : cyclicLightDecode 1 (by decide : 0 < 4) (by decide : 4 ≤ 4 + 3)
        (cyclicGenSysEncode (r := 3) g)
        (fun y'' c ↦ destructiveDist y'' (bpskWord c)) 3.0 y' ∈ cyclicCodeOfGenPoly 7 g :=
      cyclicLightDecode_mem 1 (by decide : 0 < 4) (by decide : 4 ≤ 4 + 3)
        (isCyclicCode_cyclicCodeOfGenPoly cyclicHamming74_gen_dvd)
        (cyclicGenSysEncode (r := 3) g)
        (cyclicGenSysEncode_mem cyclicHamming74_gen_monic cyclicHamming74_gen_dvd
          cyclicHamming74_gen_natDegree)
        _ 3.0 y'
    have hdec_y' : cyclicLightDecode 1 (by decide : 0 < 4) (by decide : 4 ≤ 4 + 3)
        (cyclicGenSysEncode (r := 3) g)
        (fun y'' c ↦ destructiveDist y'' (bpskWord c)) 3.0 y' = 0 := by
      by_contra hne
      linarith [hcost_nz _ hmem hne]
    ext i
    change (cyclicLightDecode 1 (by decide : 0 < 4) (by decide : 4 ≤ 4 + 3)
        (cyclicGenSysEncode (r := 3) g)
        (fun y'' c ↦ destructiveDist y'' (bpskWord c)) 3.0 y') (finSumFinEquiv i) = 0
    rw [hdec_y', Pi.zero_apply]
  have htraj : ∀ t : ℕ,
      (∀ p, 0 ≤ gpcbTurboExtrinsic D D π 1 r₀ t p) ∧
      (∀ m i, gpcbDec1Input r₀ (gpcbTurboExtrinsic D D π 1 r₀ t) m i ≠ 0) ∧
      (∀ m i, gpcbDec2Input π r₀
        (gpcbHalfIter1 D 1 r₀ (gpcbTurboExtrinsic D D π 1 r₀ t)) m i ≠ 0) ∧
      (∀ p, 0 < gpcbTurboSoftOutput D D π 1 r₀ t p) ∧
      gpcbTurboHardDecision D D π 1 r₀ t = 0 := by
    intro t
    have hstep_nonneg : ∀ w : Fin 2 × Fin 4 → ℝ, (∀ p, 0 ≤ w p) →
        (∀ m i, gpcbDec1Input r₀ w m i ≠ 0) ∧
        (∀ p, 0 ≤ gpcbHalfIter1 D 1 r₀ w p) ∧
        (∀ m i, gpcbDec2Input π r₀ (gpcbHalfIter1 D 1 r₀ w) m i ≠ 0) ∧
        (∀ p, 0 ≤ gpcbTurboStep D D π 1 r₀ w p) := by
      intro w hw
      have hd1_pos : ∀ m j, 1 ≤ gpcbDec1Input r₀ w m (Sum.inl j) := fun m j ↦ by
        simp only [gpcbDec1Input, Sum.elim_inl, r₀, gpcbSys_mkGPCBWord]
        linarith [hw (m, j)]
      have h1_ne : ∀ m i, gpcbDec1Input r₀ w m i ≠ 0 := by
        rintro m (j | j)
        · linarith [hd1_pos m j]
        · simp only [gpcbDec1Input, Sum.elim_inr, r₀, gpcbPar1_mkGPCBWord]
          split_ifs <;> norm_num
      have hdec1_zero : ∀ m, D.decode (gpcbDec1Input r₀ w m) = 0 := fun m ↦ by
        apply hdec_zero_of _ (hd1_pos m)
        · intro j hj
          have hne : (m, j) ≠ (0, 0) := fun h ↦ hj (congrArg Prod.snd h)
          simp only [gpcbDec1Input, Sum.elim_inr, r₀, gpcbPar1_mkGPCBWord, ite_eq_right hne]
          norm_num
        · simp only [gpcbDec1Input, Sum.elim_inr, r₀, gpcbPar1_mkGPCBWord]
          split_ifs <;> [left; right] <;> norm_num
      have hw1_nonneg : ∀ p, 0 ≤ gpcbHalfIter1 D 1 r₀ w p := fun ⟨m, j⟩ ↦ by
        unfold gpcbHalfIter1 componentSISOExtrinsic
        rw [hdec1_zero m, Pi.zero_apply, bpskSign_zero]
        have hpos := mul_soleymaniExtrinsic_pos (r := gpcbDec1Input r₀ w m (Sum.inl j))
          (σ := 1) (Φ := D.confidence (gpcbDec1Input r₀ w m)) (d := 1)
          one_ne_zero (hconf_pos _) (hconf_lt _) (Or.inl rfl)
        linarith
      have hd2_pos : ∀ m j, 1 ≤ gpcbDec2Input π r₀ (gpcbHalfIter1 D 1 r₀ w) m (Sum.inl j) :=
        fun m j ↦ by
          have hsys1 : gpcbSys r₀ (π (m, j)) = 1 := congrFun (gpcbSys_mkGPCBWord _ _ _) _
          simp only [gpcbDec2Input, Sum.elim_inl, hsys1]
          linarith [hw1_nonneg (π (m, j))]
      have h2_ne : ∀ m i, gpcbDec2Input π r₀ (gpcbHalfIter1 D 1 r₀ w) m i ≠ 0 := by
        rintro m (j | j)
        · linarith [hd2_pos m j]
        · simp [gpcbDec2Input, r₀, gpcbPar2_mkGPCBWord]
      have hdec2_zero : ∀ m, D.decode (gpcbDec2Input π r₀ (gpcbHalfIter1 D 1 r₀ w) m) = 0 :=
        fun m ↦ by
          apply hdec_zero_of _ (hd2_pos m)
          · intro j _
            simp [gpcbDec2Input, r₀, gpcbPar2_mkGPCBWord]
          · right
            simp [gpcbDec2Input, r₀, gpcbPar2_mkGPCBWord]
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
    have hw1_nonneg : ∀ s, ∀ p, 0 ≤ gpcbTurboExtrinsic1 D D π 1 r₀ s p := by
      intro s
      cases s with
      | zero => intro p; simp [gpcbTurboExtrinsic1_zero]
      | succ s =>
        rw [gpcbTurboExtrinsic1_succ]
        exact (hstep_nonneg _ (hw_nonneg s)).2.1
    have hst := hstep_nonneg _ (hw_nonneg t)
    have hsoft_pos : ∀ p, 0 < gpcbTurboSoftOutput D D π 1 r₀ t p := fun p ↦ by
      unfold gpcbTurboSoftOutput
      rw [Pi.add_apply, Pi.add_apply]
      have hsys : (1 : ℝ) ≤ gpcbSys r₀ p := by rw [gpcbSys_mkGPCBWord]
      linarith [hsys, hw1_nonneg t p, hw_nonneg t p]
    refine ⟨hw_nonneg t, hst.1, hst.2.2.1, hsoft_pos, ?_⟩
    ext p
    rw [gpcbTurboHardDecision, hardDecision_apply, Pi.zero_apply, hardDecisionBit_eq_zero_iff]
    exact (hsoft_pos p).le
  have hinv := gpcbTurbo_hammingDist_invariant P P π D D hEq hEq 1 u₀ r₀ 4
    (fun t _ ↦ (htraj t).2.1)
    (fun t _ ↦ (htraj t).2.2.1)
    (fun p ↦ ((htraj 4).2.2.2.1 p).ne')
  refine ⟨hu₀, hEq, ?_, ?_⟩
  · rw [hinv.1, (htraj 4).2.2.2.2, add_zero]
  · rw [hinv.2, (htraj 4).2.2.2.2, hammingDist_self]

end Witness

end Papers.arxiv_1211_2960
