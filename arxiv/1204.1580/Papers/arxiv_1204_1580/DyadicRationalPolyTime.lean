module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afonso S. Bandeira, Edgar Dobriban, Dustin
   G. Mixon, William F. Sawin, "Certifying the restricted isometry property is hard",
   arXiv:1204.1580 (v2), https://arxiv.org/abs/1204.1580, DOI:
   https://doi.org/10.1109/TIT.2013.2248414. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1204_1580.BinaryGcdPolyTime
public import Papers.arxiv_1204_1580.SpectralBound

import Mathlib.Tactic.FinCases

/-!
# Polynomial-Time Dyadic Rational Reduction, Matrix Max-Norm, and Scaling Exponents

Formalizes the polynomial-time bit-level operations needed to construct the scaled rational
matrix $\Phi = C^{-1} \Psi$ (`scaledMatrixRat I`) and distortion $\delta = 1 - 2^{-5 M N B}$
(`ripDeltaRat M N B`) in Theorem 4 (`\label{thm.rip}`, lines 119--163 of `rip_np_hard.tex`):

- **Canonical boundary witnesses**: `yesRIPInstance` (`∈ ripLanguage`) and `noRIPInstance`
  (`∉ ripLanguage`).
- **Lowest-terms dyadic rational encoding**: `dyadicEntryChunks`, dividing an integer entry `z`
  by `2 ^ c` in lowest terms by stripping `min c (trailingZerosBits |z|)` trailing zeros,
  with `dyadicEntryChunks_spec` and `computableInPolyTime_dyadicEntryChunks`.
- **Maximum entry magnitude & dyadic exponent**: `maxMatrixMagBits` and `computeDyadicScaleExp`,
  computing `maxEntryAbs I.Ψ` in binary and `dyadicScaleExp M N P` in unary in polynomial time.

## Main declarations

- `Papers.arxiv_1204_1580.yesRIPInstance`, `Papers.arxiv_1204_1580.noRIPInstance`,
  `Papers.arxiv_1204_1580.yesRIPInstance_mem_ripLanguage`,
  `Papers.arxiv_1204_1580.noRIPInstance_not_mem_ripLanguage`
- `Papers.arxiv_1204_1580.dyadicEntryChunks`, `Papers.arxiv_1204_1580.dyadicEntryChunks_spec`,
  `Papers.arxiv_1204_1580.computableInPolyTime_dyadicEntryChunks`
- `Papers.arxiv_1204_1580.maxMatrixMagBits`,
  `Papers.arxiv_1204_1580.maxMatrixMagBits_encodeSparkInstance`,
  `Papers.arxiv_1204_1580.computableInPolyTime_maxMatrixMagBits`
- `Papers.arxiv_1204_1580.computeDyadicScaleExp`,
  `Papers.arxiv_1204_1580.computeDyadicScaleExp_eq`,
  `Papers.arxiv_1204_1580.computableInPolyTime_computeDyadicScaleExp`

## Source correspondence

- `rip_np_hard.tex`:
  - `\label{thm.rip}` (`Theorem 4`, lines 119--120, 159--163): polynomial-time bit-length
    representation of `Φ = C⁻¹ Ψ` and `δ = 1 - 2⁻⁵ᴹᴺᵖ⁽ᴹ,ᴺ⁾`.
-/

@[expose] public section

namespace Papers.arxiv_1204_1580

open Computability
open scoped Matrix

section PolyCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] (ea : α → List αΓ) (eb : β → List βΓ) :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] (ea : α → List αΓ) (eb : β → List βΓ) :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

end PolyCombinators

private lemma computableInPolyTime_list_drop :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ p.1.drop p.2) := by
  let eid : List Bool → List Bool := id
  let enc0 := encodeProdList eid unaryUnit
  let enc1 := encodeProdList (encodeProdList enc0 unaryUnit) eid
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun q ↦ q.2.tail
  have hstep : ComputableInPolyTime enc1 eid step :=
    (psnd (encodeProdList enc0 unaryUnit) eid).comp computableInPolyTime_list_tail
  have hinv : ∀ (L : List Bool) (m : ℕ),
      iterUnary step (fun p ↦ p.1) (L, m) m = L.drop m := by
    intro L m
    have haux : ∀ k, iterUnary step (fun p ↦ p.1) (L, m) k = L.drop k := by
      intro k
      induction k with
      | zero => simp [iterUnary_zero]
      | succ k ihk => rw [iterUnary_succ, ihk]; dsimp only [step]; simp
    exact haux m
  exact ((psnd eid unaryUnit).iterate_unary (pfst eid unaryUnit) hstep Polynomial.X
    fun p j _ ↦ by
      have hlen : ∀ k, (iterUnary step (fun q ↦ q.1) p k).length ≤ p.1.length := by
        intro k
        induction k with
        | zero => simp [iterUnary_zero]
        | succ k ihk =>
          rw [iterUnary_succ]
          change (iterUnary step (fun q ↦ q.1) p k).tail.length ≤ p.1.length
          simp only [List.length_tail]
          omega
      refine (hlen j).trans ?_
      simp only [length_encodeProdList, eid, id_eq, Polynomial.eval_X]
      omega).of_eq fun ⟨L, m⟩ ↦ hinv L m

/-! ### Section 1: Canonical Yes/No Boundary Witnesses for `ripLanguage` -/

/-- Canonical yes-instance of `ripLanguage`: `1 × 1` identity matrix with `K = 1` and
`δ = 1 / 2`. -/
def yesRIPInstance : RIPInstance where
  M := 1
  N := 1
  Φ := !![1]
  K := 1
  δ := 1 / 2

/-- Canonical no-instance of `ripLanguage`: `1 × 1` zero matrix with `K = 1` and `δ = 1 / 2`. -/
def noRIPInstance : RIPInstance where
  M := 1
  N := 1
  Φ := !![0]
  K := 1
  δ := 1 / 2

/-- `yesRIPInstance` belongs to `ripLanguage`. -/
theorem yesRIPInstance_mem_ripLanguage : yesRIPInstance ∈ ripLanguage := by
  rw [mem_ripLanguage_iff]
  refine ⟨by norm_num [yesRIPInstance], by norm_num [yesRIPInstance],
    by norm_num [yesRIPInstance], ?_⟩
  rw [Matrix.isRestrictedIsometry_iff]
  refine ⟨by norm_num [yesRIPInstance], fun x _ ↦ ?_⟩
  have hnorm :
      PaperLib.Matrix.vecL2NormSq ((yesRIPInstance.Φ.map (Rat.cast : ℚ → ℝ)).mulVec x) =
        PaperLib.Matrix.vecL2NormSq x := by
    have hmul : (yesRIPInstance.Φ.map (Rat.cast : ℚ → ℝ)).mulVec x = x := by
      ext i
      have hi0 : i = ⟨0, by decide⟩ :=
        Fin.ext (by have := i.2; dsimp [yesRIPInstance] at this; dsimp; omega)
      subst hi0
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single ⟨0, by decide⟩]
      · simp [yesRIPInstance]
      · intro j _ hj
        exact (hj (Fin.ext (by have := j.2; dsimp [yesRIPInstance] at this; dsimp; omega))).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hmul]
    rfl
  rw [hnorm]
  have hx : 0 ≤ PaperLib.Matrix.vecL2NormSq x := PaperLib.Matrix.vecL2NormSq_nonneg x
  norm_num [yesRIPInstance]
  exact ⟨by linarith, by linarith⟩

/-- `noRIPInstance` does not belong to `ripLanguage`. -/
theorem noRIPInstance_not_mem_ripLanguage : noRIPInstance ∉ ripLanguage := by
  rw [mem_ripLanguage_iff]
  rintro ⟨_, _, _, hrip⟩
  let x : Fin noRIPInstance.N → ℝ := fun _ ↦ 1
  have hsp : Matrix.IsSparseVec noRIPInstance.K x :=
    ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin]; simp [noRIPInstance],
      fun j hj ↦ (hj (Finset.mem_univ j)).elim⟩
  have hlow := hrip.lower_bound hsp
  have hzero :
      PaperLib.Matrix.vecL2NormSq ((noRIPInstance.Φ.map (Rat.cast : ℚ → ℝ)).mulVec x) = 0 := by
    rw [PaperLib.Matrix.vecL2NormSq_def]
    simp [noRIPInstance, Matrix.mulVec, dotProduct]
  have hx1 : PaperLib.Matrix.vecL2NormSq x = 1 := by
    rw [PaperLib.Matrix.vecL2NormSq_def]
    simp [x, noRIPInstance]
    rfl
  rw [hzero, hx1] at hlow
  norm_num [noRIPInstance] at hlow

/-! ### Section 2: Lowest-Terms Dyadic Rational Bit Encoding -/

private lemma normalizeBits_of_reverse_headD {w : List Bool} (hw : w.reverse.headD false = true) :
    normalizeBits w = w := by
  have hstep : ∀ m, iterUnary trimStep List.reverse w m = w.reverse := by
    intro m
    induction m with
    | zero => simp [iterUnary_zero]
    | succ m ihm =>
      rw [iterUnary_succ, ihm, trimStep_def]
      rw [ite_eq_left hw]
  rw [normalizeBits_def, hstep w.length, List.reverse_reverse]

private lemma drop_encodeBinaryNat_of_le_trailingZeros {n k : ℕ} (hn : 0 < n)
    (hk : k ≤ trailingZerosBits (encodeBinaryNat n)) :
    n = 2 ^ k * (n / 2 ^ k) ∧
    encodeBinaryNat (n / 2 ^ k) = (encodeBinaryNat n).drop k := by
  let bs := encodeBinaryNat n
  obtain ⟨ht_lt, hzeros, _⟩ := trailingZerosBits_spec n hn
  have hbs_len : bs.length = (encodeBinaryNat n).length := rfl
  have htake : bs.take k = List.replicate k false := by
    refine List.ext_getElem (by rw [List.length_take, Nat.min_eq_left (by omega),
      List.length_replicate]) fun i hi1 _ ↦ ?_
    rw [List.getElem_take, List.getElem_replicate]
    have hik : i < k := by simp only [List.length_take] at hi1; omega
    have hget := hzeros i (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at hget
    exact hget
  have hsplit : bs = List.replicate k false ++ bs.drop k := by
    conv_lhs => rw [← List.take_append_drop k bs, htake]
  have hn_eq : n = 2 ^ k * bitsToNat (bs.drop k) := by
    have hbits := bitsToNat_encodeBinaryNat n
    change bitsToNat bs = n at hbits
    conv_lhs => rw [← hbits, hsplit, bitsToNat_append, bitsToNat_replicate_false,
      List.length_replicate, zero_add]
  have hdiv : n / 2 ^ k = bitsToNat (bs.drop k) := by
    rw [hn_eq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
  have hdrop_ne : bs.drop k ≠ [] := by
    intro hemp
    have hlen : (bs.drop k).length = 0 := by rw [hemp]; rfl
    rw [List.length_drop] at hlen
    omega
  have hlast_eq : (bs.drop k).getLast hdrop_ne =
      bs.getLast (encodeBinaryNat_ne_nil (by omega)) := by
    have h1 : (List.replicate k false ++ bs.drop k).getLast (by simp [hdrop_ne]) =
        (bs.drop k).getLast hdrop_ne := List.getLast_append_of_ne_nil _ hdrop_ne
    have h2 : (List.replicate k false ++ bs.drop k).getLast (by simp [hdrop_ne]) =
        bs.getLast (encodeBinaryNat_ne_nil (by omega)) := by
      congr 1
      exact hsplit.symm
    exact h1.symm.trans h2
  have hrev_head : (bs.drop k).reverse.headD false = true := by
    rw [List.headD_eq_head?, List.head?_reverse, List.getLast?_eq_some_getLast hdrop_ne,
      Option.getD_some, hlast_eq]
    exact encodeBinaryNat_getLast (by omega)
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hn_eq, ← hdiv]
  · rw [hdiv, encodeBinaryNat_bitsToNat, normalizeBits_of_reverse_headD hrev_head]

private lemma odd_div_two_pow_trailingZeros {n : ℕ} (hn : 0 < n) :
    Odd (n / 2 ^ trailingZerosBits (encodeBinaryNat n)) := by
  let bs := encodeBinaryNat n
  let t := trailingZerosBits bs
  obtain ⟨_, _, htrue⟩ := trailingZerosBits_spec n hn
  obtain ⟨_, hdrop⟩ := drop_encodeBinaryNat_of_le_trailingZeros hn le_rfl
  have hhead : (bs.drop t).headD false = true := by
    rw [List.headD_eq_head?, List.head?_drop, ← List.getD_eq_getElem?_getD]
    exact htrue
  rw [← hdrop] at hhead
  rcases Nat.even_or_odd' (n / 2 ^ t) with ⟨m, hm | hm⟩
  · have hm0 : m ≠ 0 := by
      intro h0
      subst h0
      rw [hm] at hhead
      simp at hhead
    have hbits : encodeBinaryNat (2 * m) = false :: encodeBinaryNat m := by
      rw [encodeBinaryNat_def, Nat.bit0_bits m hm0, ← encodeBinaryNat_def]
    rw [hm, hbits] at hhead
    simp at hhead
  · exact ⟨m, hm⟩

/-- Lowest-terms binary chunks `[tag, numMag, den]` for `intOfSignMag tag mag / 2 ^ c`. -/
def dyadicEntryChunks (c : ℕ) (tagBits magBits : List Bool) : List Bool :=
  if magBits.isEmpty then
    encodeBinaryNatChunk [] ++ encodeBinaryNatChunk [] ++ encodeBinaryNatChunk [true]
  else
    let tz := trailingZerosBits magBits
    let k := min c tz
    encodeBinaryNatChunk tagBits ++ encodeBinaryNatChunk (magBits.drop k) ++
      encodeBinaryNatChunk (powBitsUnary 2 (c - k))

/-- Definitional unfolding of `dyadicEntryChunks`. -/
lemma dyadicEntryChunks_def (c : ℕ) (tagBits magBits : List Bool) :
    dyadicEntryChunks c tagBits magBits =
      if magBits.isEmpty then
        encodeBinaryNatChunk [] ++ encodeBinaryNatChunk [] ++ encodeBinaryNatChunk [true]
      else
        let tz := trailingZerosBits magBits
        let k := min c tz
        encodeBinaryNatChunk tagBits ++ encodeBinaryNatChunk (magBits.drop k) ++
          encodeBinaryNatChunk (powBitsUnary 2 (c - k)) := rfl

/-- Exact specification of `dyadicEntryChunks` on canonical binary sign-magnitude inputs. -/
theorem dyadicEntryChunks_spec (c : ℕ) (z : ℤ) :
    dyadicEntryChunks c (encodeBinaryNat (intSignTag z)) (encodeBinaryNat z.natAbs) =
      encodeBinaryNatChunk (encodeBinaryNat (intSignTag ((z : ℚ) / ((2 ^ c : ℕ) : ℚ)).num)) ++
        encodeBinaryNatChunk (encodeBinaryNat ((z : ℚ) / ((2 ^ c : ℕ) : ℚ)).num.natAbs) ++
        encodeBinaryNatChunk (encodeBinaryNat ((z : ℚ) / ((2 ^ c : ℕ) : ℚ)).den) := by
  by_cases hz : z = 0
  · subst hz
    simp [dyadicEntryChunks, intSignTag_def, encodeBinaryNat_def, Nat.one_bits, Nat.zero_bits]
  · have hnat_ne : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
    have hnat_pos : 0 < z.natAbs := Nat.pos_of_ne_zero hnat_ne
    have hne : (encodeBinaryNat z.natAbs).isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr (encodeBinaryNat_ne_nil hnat_ne)
    let t := trailingZerosBits (encodeBinaryNat z.natAbs)
    let k := min c t
    obtain ⟨hn_mul, hdrop⟩ :=
      drop_encodeBinaryNat_of_le_trailingZeros hnat_pos (Nat.min_le_right c t)
    have hdiv_pos : 0 < z.natAbs / 2 ^ k := by
      by_contra h0
      have heq0 : z.natAbs / 2 ^ k = 0 := Nat.eq_zero_of_not_pos h0
      rw [heq0, mul_zero] at hn_mul
      exact hnat_ne hn_mul
    have hcop : Nat.Coprime (z.natAbs / 2 ^ k) (2 ^ (c - k)) := by
      by_cases hct : c ≤ t
      · have hkc : k = c := Nat.min_eq_left hct
        simp [hkc]
      · have hkt : k = t := Nat.min_eq_right (by omega)
        rw [hkt]
        exact (odd_div_two_pow_trailingZeros hnat_pos).coprime_two_right.pow_right (c - t)
    let numZ : ℤ := intOfSignMag (intSignTag z) (z.natAbs / 2 ^ k)
    have hnum_natAbs : numZ.natAbs = z.natAbs / 2 ^ k := by
      change (intOfSignMag (intSignTag z) (z.natAbs / 2 ^ k)).natAbs = z.natAbs / 2 ^ k
      rw [intOfSignMag_def, intSignTag_def]
      split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]
    have hnum_sign : intSignTag numZ = intSignTag z := by
      by_cases hz_neg : z < 0
      · have hnum_eq : numZ = -(((z.natAbs / 2 ^ k : ℕ) : ℤ)) := by
          dsimp only [numZ]
          rw [intOfSignMag_def, intSignTag_def]
          simp [hz_neg]
        have hlt : numZ < 0 := by
          rw [hnum_eq]
          have : (0 : ℤ) < ((z.natAbs / 2 ^ k : ℕ) : ℤ) := Nat.cast_pos.mpr hdiv_pos
          omega
        rw [intSignTag_def, intSignTag_def]
        simp [hz_neg, hlt]
      · have hnum_eq : numZ = (((z.natAbs / 2 ^ k : ℕ) : ℤ)) := by
          dsimp only [numZ]
          rw [intOfSignMag_def, intSignTag_def]
          simp [hz_neg]
        have hge : 0 ≤ numZ := by
          rw [hnum_eq]
          exact Nat.cast_nonneg _
        rw [intSignTag_def, intSignTag_def]
        simp [hz_neg, not_lt.mpr hge]
    let q : ℚ := ⟨numZ, 2 ^ (c - k), pow_ne_zero _ (by decide), by rwa [hnum_natAbs]⟩
    have hq_eq : (z : ℚ) / ((2 ^ c : ℕ) : ℚ) = q := by
      have hq_div : (q : ℚ) = (numZ : ℚ) / (((2 ^ (c - k) : ℕ) : ℚ)) := by
        rw [← Rat.num_div_den q]
      rw [hq_div]
      have h2c_ne : (((2 ^ c : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
      have h2ck_ne : (((2 ^ (c - k) : ℕ) : ℚ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
      rw [div_eq_div_iff h2c_ne h2ck_ne]
      norm_cast
      have hc_split : c = k + (c - k) := (Nat.add_sub_of_le (Nat.min_le_left c t)).symm
      have hpow_c : ((2 ^ c : ℕ) : ℤ) = (2 : ℤ) ^ k * (2 : ℤ) ^ (c - k) := by
        push_cast
        rw [← pow_add, ← hc_split]
      by_cases hz_neg : z < 0
      · have hz_eq : z = -((z.natAbs : ℕ) : ℤ) := by
          have h := Int.ofNat_natAbs_of_nonpos (le_of_lt hz_neg)
          omega
        have hnum_eq : numZ = -(((z.natAbs / 2 ^ k : ℕ) : ℤ)) := by
          dsimp only [numZ]
          rw [intOfSignMag_def, intSignTag_def]
          simp [hz_neg]
        have hn_z : ((z.natAbs : ℕ) : ℤ) = (2 : ℤ) ^ k * (((z.natAbs / 2 ^ k : ℕ) : ℤ)) := by
          exact_mod_cast hn_mul
        rw [hz_eq, hnum_eq, hn_z, hpow_c]
        push_cast
        ring
      · have hz_eq : z = ((z.natAbs : ℕ) : ℤ) := (Int.natAbs_of_nonneg (not_lt.mp hz_neg)).symm
        have hnum_eq : numZ = (((z.natAbs / 2 ^ k : ℕ) : ℤ)) := by
          dsimp only [numZ]
          rw [intOfSignMag_def, intSignTag_def]
          simp [hz_neg]
        have hn_z : ((z.natAbs : ℕ) : ℤ) = (2 : ℤ) ^ k * (((z.natAbs / 2 ^ k : ℕ) : ℤ)) := by
          exact_mod_cast hn_mul
        rw [hz_eq, hnum_eq, hn_z, hpow_c]
        push_cast
        ring
    dsimp only [dyadicEntryChunks]
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte, hq_eq, q, hnum_sign, hnum_natAbs,
      powBitsUnary_eq, t, k, hdrop]

/-- `dyadicEntryChunks` is computable in polynomial time. -/
theorem computableInPolyTime_dyadicEntryChunks :
    ComputableInPolyTime (encodeProdList unaryUnit (encodeProdList id id)) id
      (fun p ↦ dyadicEntryChunks p.1 p.2.1 p.2.2) := by
  let eid : List Bool → List Bool := id
  let enc := encodeProdList unaryUnit (encodeProdList eid eid)
  have hc : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1) :=
    pfst unaryUnit (encodeProdList eid eid)
  have htag : ComputableInPolyTime enc eid (fun p ↦ p.2.1) :=
    (psnd unaryUnit (encodeProdList eid eid)).comp (pfst eid eid)
  have hmag : ComputableInPolyTime enc eid (fun p ↦ p.2.2) :=
    (psnd unaryUnit (encodeProdList eid eid)).comp (psnd eid eid)
  have htz : ComputableInPolyTime enc unaryUnit (fun p ↦ trailingZerosBits p.2.2) :=
    hmag.comp computableInPolyTime_trailingZerosBits
  have hk : ComputableInPolyTime enc unaryUnit (fun p ↦ min p.1 (trailingZerosBits p.2.2)) :=
    (ComputableInPolyTime.ite (ple hc htz) hc htz).of_eq fun p ↦ by
      simp only [decide_eq_true_eq]
      exact Nat.min_def.symm
  have hdrop : ComputableInPolyTime enc eid
      (fun p ↦ p.2.2.drop (min p.1 (trailingZerosBits p.2.2))) :=
    (hmag.prodMk hk).comp computableInPolyTime_list_drop
  have hden : ComputableInPolyTime enc eid
      (fun p ↦ powBitsUnary 2 (p.1 - min p.1 (trailingZerosBits p.2.2))) :=
    ((pconst 2).prodMk (psub hc hk)).comp computableInPolyTime_powBitsUnary
  have hnonempty := papp
    (papp (htag.comp computableInPolyTime_encodeBinaryNatChunk)
      (hdrop.comp computableInPolyTime_encodeBinaryNatChunk))
    (hden.comp computableInPolyTime_encodeBinaryNatChunk)
  have hemp_cond : ComputableInPolyTime enc encodeBool (fun p ↦ p.2.2.isEmpty) :=
    ((hmag.comp (computableInPolyTime_length eid)).prodMk (pconst 0) |>.comp
      computableInPolyTime_eq_unary).of_eq fun p ↦ by
        dsimp only [Function.comp_def, eid, id_eq]
        cases p.2.2 <;> rfl
  exact (ComputableInPolyTime.ite hemp_cond
    (pconst (eb := eid)
      (encodeBinaryNatChunk [] ++ encodeBinaryNatChunk [] ++ encodeBinaryNatChunk [true]))
    hnonempty).of_eq fun p ↦ by
      dsimp only [dyadicEntryChunks, Function.comp_def, eid, id_eq]

/-! ### Section 3: Matrix Max-Norm and Dyadic Scaling Exponent in Polynomial Time -/

/-- Compute `encodeBinaryNat (maxEntryAbs I.Ψ)` from `bits = encodeSparkInstance I` by scanning the
`mn = M * N` magnitude chunks `extractNatBits bits (3 + 2 * idx + 1)`. -/
def maxMatrixMagBits (bits : List Bool) (mn : ℕ) : List Bool :=
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun p ↦
    let cand := extractNatBits p.1.1.1 (3 + 2 * p.1.2 + 1)
    let nxt := maxBits p.2 cand
    if nxt.length ≤ p.1.1.1.length then nxt else []
  iterUnary step (fun _ ↦ []) (bits, mn) mn

/-- `maxMatrixMagBits` recovers `encodeBinaryNat (maxEntryAbs I.Ψ)` on `encodeSparkInstance I`. -/
theorem maxMatrixMagBits_encodeSparkInstance (I : SparkInstance) (hN : 1 ≤ I.N) :
    maxMatrixMagBits (encodeSparkInstance I) (I.M * I.N) =
      encodeBinaryNat (maxEntryAbs I.Ψ) := by
  let bits := encodeSparkInstance I
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun p ↦
    let cand := extractNatBits p.1.1.1 (3 + 2 * p.1.2 + 1)
    let nxt := maxBits p.2 cand
    if nxt.length ≤ p.1.1.1.length then nxt else []
  let entryAt : ℕ → ℕ := fun idx ↦
    if hlt : idx < I.M * I.N then
      (I.Ψ ⟨idx / I.N, Nat.div_lt_of_lt_mul (Nat.mul_comm I.M I.N ▸ hlt)⟩
        ⟨idx % I.N, Nat.mod_lt idx (by omega)⟩).natAbs
    else 0
  have hcand_spec : ∀ idx < I.M * I.N,
      extractNatBits bits (3 + 2 * idx + 1) = encodeBinaryNat (entryAt idx) ∧
        (encodeBinaryNat (entryAt idx)).length ≤ bits.length := by
    intro idx hidx
    let i : Fin I.M := ⟨idx / I.N, Nat.div_lt_of_lt_mul (Nat.mul_comm I.M I.N ▸ hidx)⟩
    let j : Fin I.N := ⟨idx % I.N, Nat.mod_lt idx (by omega)⟩
    have hent : entryAt idx = (I.Ψ i j).natAbs := by
      dsimp only [entryAt, i, j]
      rw [dite_eq_left hidx]
    have hget : (sparkToNatList I)[3 + 2 * idx + 1]? = some (I.Ψ i j).natAbs := by
      rw [sparkToNatList_def]
      rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_cons, List.length_nil]
      rw [show 3 + 2 * idx + 1 - 3 = 2 * idx + 1 by omega]
      have hlen_pair : ∀ (m : ℕ) (g : ℕ → ℕ × ℕ),
          ((List.range m).flatMap fun r ↦ [(g r).1, (g r).2]).length = 2 * m := by
        intro m g
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.length_append, ihm]
          simp; omega
      have hget_pair : ∀ (m : ℕ) (g : ℕ → ℕ × ℕ) (r : ℕ), r < m →
          ((List.range m).flatMap fun q ↦ [(g q).1, (g q).2])[2 * r + 1]? = some (g r).2 := by
        intro m g
        induction m with
        | zero => intro r hr; omega
        | succ m ihm =>
          intro r hr
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
          by_cases hrm : r < m
          · rw [List.getElem?_append_left (by rw [hlen_pair]; omega)]
            exact ihm r hrm
          · obtain rfl : r = m := by omega
            rw [List.getElem?_append_right (by rw [hlen_pair]; omega), hlen_pair,
              show 2 * r + 1 - 2 * r = 1 by omega]
            rfl
      let g : ℕ → ℕ × ℕ := fun r ↦
        if hr : r < I.M * I.N then
          let i' : Fin I.M := ⟨r / I.N, Nat.div_lt_of_lt_mul (Nat.mul_comm I.M I.N ▸ hr)⟩
          let j' : Fin I.N := ⟨r % I.N, Nat.mod_lt r (by omega)⟩
          (intSignTag (I.Ψ i' j'), (I.Ψ i' j').natAbs)
        else (0, 0)
      have heq : ((List.range (I.M * I.N)).flatMap fun r ↦
          if hN0 : 0 < I.N then
            if hr : r < I.M * I.N then
              let i' : Fin I.M := ⟨r / I.N, Nat.div_lt_of_lt_mul (Nat.mul_comm I.M I.N ▸ hr)⟩
              let j' : Fin I.N := ⟨r % I.N, Nat.mod_lt r hN0⟩
              [intSignTag (I.Ψ i' j'), (I.Ψ i' j').natAbs]
            else []
          else []) = (List.range (I.M * I.N)).flatMap fun r ↦ [(g r).1, (g r).2] := by
        refine List.flatMap_congr fun r hr ↦ ?_
        have hr' := List.mem_range.mp hr
        simp [g, show 0 < I.N by omega, hr']
      rw [heq, hget_pair (I.M * I.N) g idx hidx]
      simp [g, hidx, i, j]
    have hext : extractNatBits bits (3 + 2 * idx + 1) = encodeBinaryNat (entryAt idx) := by
      have h0 := extractNatBits_encodeBinaryNatList (sparkToNatList I) (3 + 2 * idx + 1)
      rw [List.getD_eq_getElem?_getD, hget] at h0
      exact h0.trans (congrArg encodeBinaryNat hent.symm)
    have hlen_le : (encodeBinaryNat (entryAt idx)).length ≤ bits.length := by
      rw [hent]
      have hmem : (I.Ψ i j).natAbs ∈ sparkToNatList I := List.mem_of_getElem? hget
      have haux : ∀ (l : List ℕ) (x : ℕ), x ∈ l →
          (encodeBinaryNat x).length ≤ (encodeBinaryNatList l).length := by
        intro l x hx
        induction l with
        | nil => cases hx
        | cons y ys ihy =>
          rw [encodeBinaryNatList_cons, List.length_append, List.length_append]
          rcases List.mem_cons.mp hx with rfl | hmem_ys
          · have hfm : ((encodeBinaryNat x).flatMap fun b ↦ [true, b]).length =
                2 * (encodeBinaryNat x).length := by
              induction encodeBinaryNat x with | nil => rfl | cons _ _ ihb => simp; omega
            rw [hfm]; omega
          · exact (ihy hmem_ys).trans (by omega)
      exact haux (sparkToNatList I) (I.Ψ i j).natAbs hmem
    exact ⟨hext, hlen_le⟩
  have hnorm_len : ∀ l : List Bool, (normalizeBits l).length ≤ l.length := by
    intro l
    have hstep : ∀ k, (iterUnary trimStep List.reverse l k).length ≤ l.length := by
      intro k
      induction k with
      | zero => simp [iterUnary_zero]
      | succ k ihk =>
        rw [iterUnary_succ, trimStep_def]
        split_ifs
        · exact ihk
        · simp only [List.length_tail]; omega
    rw [normalizeBits_def, List.length_reverse]
    exact hstep l.length
  have hmax_len : ∀ a b : List Bool, (maxBits a b).length ≤ max a.length b.length := by
    intro a b
    rw [maxBits_def]
    refine (hnorm_len _).trans ?_
    split_ifs <;> omega
  have hlen_sup : ∀ m ≤ I.M * I.N,
      (encodeBinaryNat ((Finset.range m).sup entryAt)).length ≤ bits.length := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.range_add_one, Finset.sup_insert, Nat.max_comm, ← maxBits_encodeBinaryNat]
      exact (hmax_len _ _).trans
        (max_le (ihm (by omega)) (hcand_spec m (by omega)).2)
  have hinv : ∀ m ≤ I.M * I.N,
      iterUnary step (fun _ ↦ []) (bits, I.M * I.N) m =
        encodeBinaryNat ((Finset.range m).sup entryAt) := by
    intro m hm
    induction m with
    | zero => simp [iterUnary_zero]
    | succ m ihm =>
      rw [iterUnary_succ, ihm (by omega)]
      obtain ⟨hext, _⟩ := hcand_spec m (by omega)
      have hsup_succ :
          (Finset.range (m + 1)).sup entryAt = max ((Finset.range m).sup entryAt) (entryAt m) := by
        rw [Finset.range_add_one, Finset.sup_insert, Nat.max_comm]
      have hmax_bits :
          maxBits (encodeBinaryNat ((Finset.range m).sup entryAt))
              (extractNatBits bits (3 + 2 * m + 1)) =
            encodeBinaryNat ((Finset.range (m + 1)).sup entryAt) := by
        rw [hext, maxBits_encodeBinaryNat, hsup_succ]
      have hlen_nxt := hlen_sup (m + 1) hm
      dsimp only [step]
      rw [hmax_bits]
      simp only [hlen_nxt, ↓reduceIte]
  dsimp only [maxMatrixMagBits]
  rw [hinv (I.M * I.N) le_rfl]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun idx hidx ↦ ?_
    have hlt := Finset.mem_range.mp hidx
    dsimp only [entryAt]
    rw [dite_eq_left hlt]
    exact natAbs_le_maxEntryAbs I.Ψ _ _
  · refine Finset.sup_le fun p _ ↦ ?_
    let idx := p.1.1 * I.N + p.2.1
    have hidx : idx < I.M * I.N := by
      calc p.1.1 * I.N + p.2.1 < p.1.1 * I.N + I.N := Nat.add_lt_add_left p.2.2 _
        _ = (p.1.1 + 1) * I.N := by ring
        _ ≤ I.M * I.N := Nat.mul_le_mul_right I.N p.1.2
    have hdiv : idx / I.N = p.1.1 := by
      rw [show idx = p.2.1 + I.N * p.1.1 by dsimp [idx]; ring, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt p.2.2, zero_add]
    have hmod : idx % I.N = p.2.1 := by
      rw [show idx = p.2.1 + I.N * p.1.1 by dsimp [idx]; ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt p.2.2]
    have hle := Finset.le_sup (f := entryAt) (Finset.mem_range.mpr hidx)
    dsimp only [entryAt] at hle
    rw [dite_eq_left hidx] at hle
    simpa [hdiv, hmod] using hle

/-- `maxMatrixMagBits` is computable in polynomial time. -/
theorem computableInPolyTime_maxMatrixMagBits :
    ComputableInPolyTime (encodeProdList id unaryUnit) id
      (fun p ↦ maxMatrixMagBits p.1 p.2) := by
  let eid : List Bool → List Bool := id
  let enc0 := encodeProdList eid unaryUnit
  let enc1 := encodeProdList (encodeProdList enc0 unaryUnit) eid
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun p ↦
    let cand := extractNatBits p.1.1.1 (3 + 2 * p.1.2 + 1)
    let nxt := maxBits p.2 cand
    if nxt.length ≤ p.1.1.1.length then nxt else []
  have hbits : ComputableInPolyTime enc1 eid (fun q ↦ q.1.1.1) :=
    ((pfst (encodeProdList enc0 unaryUnit) eid).comp (pfst enc0 unaryUnit)).comp
      (pfst eid unaryUnit)
  have hidx : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.2) :=
    (pfst (encodeProdList enc0 unaryUnit) eid).comp (psnd enc0 unaryUnit)
  have hacc : ComputableInPolyTime enc1 eid (fun q ↦ q.2) :=
    psnd (encodeProdList enc0 unaryUnit) eid
  have hpos : ComputableInPolyTime enc1 unaryUnit (fun q ↦ 3 + 2 * q.1.2 + 1) :=
    padd (padd (pconst 3) (pmul (pconst 2) hidx)) (pconst 1)
  have hcand : ComputableInPolyTime enc1 eid
      (fun q ↦ extractNatBits q.1.1.1 (3 + 2 * q.1.2 + 1)) :=
    (hbits.prodMk hpos).comp computableInPolyTime_extractNatBits
  have hnxt : ComputableInPolyTime enc1 eid
      (fun q ↦ maxBits q.2 (extractNatBits q.1.1.1 (3 + 2 * q.1.2 + 1))) :=
    (hacc.prodMk hcand).comp computableInPolyTime_maxBits
  have hstep : ComputableInPolyTime enc1 eid step :=
    (ComputableInPolyTime.ite
      (ple (hnxt.comp (computableInPolyTime_length eid))
        (hbits.comp (computableInPolyTime_length eid)))
      hnxt (pconst [])).of_eq fun q ↦ by
        dsimp only [step, Function.comp_def, eid, id_eq]
        simp only [decide_eq_true_eq]
  exact (psnd eid unaryUnit).iterate_unary (pconst []) hstep Polynomial.X fun p j _ ↦ by
    have hlen : ∀ m, (iterUnary step (fun _ ↦ []) p m).length ≤ p.1.length := by
      intro m
      induction m with
      | zero => simp [iterUnary_zero]
      | succ m _ =>
        rw [iterUnary_succ]
        dsimp only [step]
        split_ifs <;> first | assumption | exact Nat.zero_le _
    refine (hlen j).trans ?_
    simp only [length_encodeProdList, eid, id_eq, Polynomial.eval_X]
    omega

/-- Compute `dyadicScaleExp M N P` in unary from `(M, N)` in unary and
`pBits = encodeBinaryNat P`. -/
def computeDyadicScaleExp (M N : ℕ) (pBits : List Bool) : ℕ :=
  (clog2Bits (maxBits [true]
    (mulBits (mulBits (encodeNatUnary M) (encodeNatUnary N)) (mulBits pBits pBits))) + 1) / 2

/-- `computeDyadicScaleExp M N (encodeBinaryNat P)` equals `dyadicScaleExp M N P`. -/
theorem computeDyadicScaleExp_eq (M N P : ℕ) :
    computeDyadicScaleExp M N (encodeBinaryNat P) = dyadicScaleExp M N P := by
  rw [dyadicScaleExp_def]
  dsimp only [computeDyadicScaleExp]
  rw [encodeNatUnary_eq, encodeNatUnary_eq, mulBits_encodeBinaryNat, mulBits_encodeBinaryNat,
    mulBits_encodeBinaryNat, show [true] = encodeBinaryNat 1 by
      rw [encodeBinaryNat_def, Nat.one_bits],
    maxBits_encodeBinaryNat, clog2Bits_encodeBinaryNat, sq]

/-- `computeDyadicScaleExp` is computable in polynomial time. -/
theorem computableInPolyTime_computeDyadicScaleExp :
    ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit unaryUnit) id) unaryUnit
      (fun p ↦ computeDyadicScaleExp p.1.1 p.1.2 p.2) := by
  let eid : List Bool → List Bool := id
  let enc := encodeProdList (encodeProdList unaryUnit unaryUnit) eid
  have hM : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1) :=
    (pfst (encodeProdList unaryUnit unaryUnit) eid).comp (pfst unaryUnit unaryUnit)
  have hN : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.2) :=
    (pfst (encodeProdList unaryUnit unaryUnit) eid).comp (psnd unaryUnit unaryUnit)
  have hP : ComputableInPolyTime enc eid (fun p ↦ p.2) :=
    psnd (encodeProdList unaryUnit unaryUnit) eid
  have hMB := hM.comp computableInPolyTime_encodeNatUnary
  have hNB := hN.comp computableInPolyTime_encodeNatUnary
  have hMN := (hMB.prodMk hNB).comp computableInPolyTime_mulBits
  have hP2 := (hP.prodMk hP).comp computableInPolyTime_mulBits
  have hprod := (hMN.prodMk hP2).comp computableInPolyTime_mulBits
  have hmax := ((pconst [true]).prodMk hprod).comp computableInPolyTime_maxBits
  have hclog := hmax.comp computableInPolyTime_clog2Bits
  exact pdiv (padd hclog (pconst 1)) (pconst 2)

end Papers.arxiv_1204_1580
