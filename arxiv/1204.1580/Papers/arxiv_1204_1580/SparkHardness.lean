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

public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import PaperLib.Computability.Complexity.PartitionReduction
public import Papers.arxiv_1204_1580.PolyTimeReduction
public import Papers.arxiv_1204_1580.VandermondeSpark

import Papers.arxiv_1204_1580.BinaryGcdPolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $\mathrm{NP}$-Hardness of Bounded-Entry Spark and Certifying RIP (`Theorem 4`)

Completes the deterministic polynomial-time Karp reduction chain of
`rip_np_hard.tex` (`Problem 3`, and
`Theorem 4`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- `computableInPolyTime_partitionToSpark`: realizes `encodeSparkInstance ∘ partitionToSpark` on
  `FinTM2` in deterministic polynomial time.
- `polyTimeManyOneReducible_posPartition_boundedSpark`,
  `polyTimeManyOneReducible_threeSAT_boundedSpark`: polynomial-time many-one reductions from
  `posPartitionLanguage` and `threeSATLanguage` to `boundedSparkLanguage p` for every polynomial
  `p : Polynomial ℕ` satisfying `∀ x, x ≤ p.eval x` (such as `Polynomial.X`).
- `boundedSparkLanguage_isNPHard`, `sparkLanguage_isNPHard`: unconditional $\mathrm{NP}$-hardness of
  polynomial-bit-length integer Spark (`Problem 3`).
- `ripLanguage_compl_isNPHard`: unconditional $\mathrm{NP}$-hardness of `(ripLanguage)ᶜ` under
  `encodeRIPInstance` (`Theorem 4`).
- `boundedSpark_witness_separation`, `ripLanguage_witness_separation`: concrete non-vacuity
  yes/no separation witnesses.

## Main declarations

- `Papers.arxiv_1204_1580.computableInPolyTime_partitionToSpark`
- `Papers.arxiv_1204_1580.polyTimeManyOneReducible_posPartition_boundedSpark`
- `Papers.arxiv_1204_1580.polyTimeManyOneReducible_threeSAT_boundedSpark`
- `Papers.arxiv_1204_1580.boundedSparkLanguage_isNPHard`
- `Papers.arxiv_1204_1580.sparkLanguage_isNPHard`
- `Papers.arxiv_1204_1580.ripLanguage_compl_isNPHard`

## Source correspondence

- `rip_np_hard.tex`:
  - `\label{prob.spark}` (`Problem 3`, lines 96--106): polynomial-bit-length integer Spark
    $\mathrm{NP}$-hardness.
  - `\label{thm.rip}` (`Theorem 4`, lines 111--163): $\mathrm{NP}$-hardness of certifying RIP.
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
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

end PolyCombinators

/-! ### Section 1: Binary Exponentiation and Bit-Length Bounds -/

private lemma encodeBinaryNat_length_le_of_lt_pow {m k : ℕ} (hlt : m < 2 ^ k) :
    (encodeBinaryNat m).length ≤ k := by
  rcases eq_or_ne m 0 with rfl | hne
  · simp [encodeBinaryNat_zero]
  · have hlog : Nat.log 2 m < k := Nat.log_lt_of_lt_pow hne hlt
    exact (length_encodeBinaryNat_le m).trans (by omega)

private lemma encodeBinaryNat_length_mono {a b : ℕ} (hab : a ≤ b) :
    (encodeBinaryNat a).length ≤ (encodeBinaryNat b).length := by
  have hlt : b < 2 ^ (encodeBinaryNat b).length := by
    simpa [bitsToNat_encodeBinaryNat] using bitsToNat_lt_two_pow_length (encodeBinaryNat b)
  exact encodeBinaryNat_length_le_of_lt_pow (hab.trans_lt hlt)

private lemma addBits_encodeBinaryNat_length_le (a b : ℕ) :
    (addBits (encodeBinaryNat a) (encodeBinaryNat b)).length ≤
      max (encodeBinaryNat a).length (encodeBinaryNat b).length + 1 := by
  rw [addBits_encodeBinaryNat]
  let m := max (encodeBinaryNat a).length (encodeBinaryNat b).length
  have ha0 : a < 2 ^ (encodeBinaryNat a).length := by
    simpa [bitsToNat_encodeBinaryNat] using bitsToNat_lt_two_pow_length (encodeBinaryNat a)
  have hb0 : b < 2 ^ (encodeBinaryNat b).length := by
    simpa [bitsToNat_encodeBinaryNat] using bitsToNat_lt_two_pow_length (encodeBinaryNat b)
  have ha : a < 2 ^ m := ha0.trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hb : b < 2 ^ m := hb0.trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hsum : a + b < 2 ^ (m + 1) := by rw [pow_succ']; omega
  exact encodeBinaryNat_length_le_of_lt_pow hsum

private lemma subBits_encodeBinaryNat {a b : ℕ} (hab : b ≤ a) :
    subBits (encodeBinaryNat a) (encodeBinaryNat b) = encodeBinaryNat (a - b) := by
  have h1 := bitsToNat_subBits (encodeBinaryNat_length_mono hab)
    (by simpa [bitsToNat_encodeBinaryNat] using hab)
  rw [bitsToNat_encodeBinaryNat, bitsToNat_encodeBinaryNat] at h1
  have h2 := congrArg encodeBinaryNat h1
  rw [encodeBinaryNat_bitsToNat, subBits_def] at h2
  rw [subBits_def]
  rwa [normalizeBits_normalizeBits] at h2

private lemma iterUnary_capped_length_le {α : Type} (nxtFn : (α × ℕ) × List Bool → List Bool)
    (capFn : α → ℕ) (init : α → List Bool) (hinit : ∀ x, (init x).length ≤ capFn x)
    (x : α) (m : ℕ) :
    (iterUnary (fun p ↦ let nxt := nxtFn p; if nxt.length ≤ capFn p.1.1 then nxt else [])
      init x m).length ≤ capFn x := by
  induction m with
  | zero => simpa [iterUnary_zero] using hinit x
  | succ m _ =>
    rw [iterUnary_succ]
    dsimp only
    split_ifs <;> first | assumption | exact Nat.zero_le _

/-- Binary exponentiation `encodeBinaryNat (base ^ exp)` from binary `baseBits` and unary `exp`,
guarded by a quadratic length cap for `FinTM2` polynomial-time iteration. -/
def powBitsBinary (baseBits : List Bool) (exp : ℕ) : List Bool :=
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun p ↦
    let nxt := mulBits p.2 p.1.1.1
    if nxt.length ≤ (p.1.1.1.length + p.1.1.2) ^ 2 + 1 then nxt else []
  iterUnary step (fun _ ↦ [true]) (baseBits, exp) exp

private lemma powBitsBinary_encodeBinaryNat (base exp : ℕ) :
    powBitsBinary (encodeBinaryNat base) exp = encodeBinaryNat (base ^ exp) := by
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun p ↦
    let nxt := mulBits p.2 p.1.1.1
    if nxt.length ≤ (p.1.1.1.length + p.1.1.2) ^ 2 + 1 then nxt else []
  have hinv : ∀ m ≤ exp,
      iterUnary step (fun _ ↦ [true]) (encodeBinaryNat base, exp) m =
        encodeBinaryNat (base ^ m) := by
    intro m hm
    induction m with
    | zero => simp [iterUnary_zero, encodeBinaryNat_def, Nat.one_bits]
    | succ m ih =>
      rw [iterUnary_succ, ih (by omega)]
      dsimp only [step]
      rw [mulBits_encodeBinaryNat, ← pow_succ]
      have hbase_lt : base < 2 ^ (encodeBinaryNat base).length := by
        simpa [bitsToNat_encodeBinaryNat] using
          bitsToNat_lt_two_pow_length (encodeBinaryNat base)
      have hpow_lt : base ^ (m + 1) < 2 ^ ((encodeBinaryNat base).length * (m + 1)) := by
        calc base ^ (m + 1) < (2 ^ (encodeBinaryNat base).length) ^ (m + 1) :=
              Nat.pow_lt_pow_left hbase_lt (by omega)
          _ = 2 ^ ((encodeBinaryNat base).length * (m + 1)) := by rw [← pow_mul]
      have hlen_le : (encodeBinaryNat (base ^ (m + 1))).length ≤
          ((encodeBinaryNat base).length + exp) ^ 2 + 1 := by
        have h1 := encodeBinaryNat_length_le_of_lt_pow hpow_lt
        have h2 : (encodeBinaryNat base).length * (m + 1) ≤
            ((encodeBinaryNat base).length + exp) ^ 2 := by nlinarith
        omega
      rw [ite_eq_left hlen_le]
  exact hinv exp le_rfl

private theorem computableInPolyTime_powBitsBinary :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ powBitsBinary p.1 p.2) := by
  let eid : List Bool → List Bool := id
  let enc0 := encodeProdList eid unaryUnit
  let enc1 := encodeProdList (encodeProdList enc0 unaryUnit) eid
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun p ↦
    let nxt := mulBits p.2 p.1.1.1
    if nxt.length ≤ (p.1.1.1.length + p.1.1.2) ^ 2 + 1 then nxt else []
  have hq11 : ComputableInPolyTime enc1 enc0 (fun q ↦ q.1.1) :=
    (pfst (encodeProdList enc0 unaryUnit) eid).comp (pfst enc0 unaryUnit)
  have hbase : ComputableInPolyTime enc1 eid (fun q ↦ q.1.1.1) := hq11.comp (pfst eid unaryUnit)
  have hexp : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.1.2) :=
    hq11.comp (psnd eid unaryUnit)
  have hacc : ComputableInPolyTime enc1 eid (fun q ↦ q.2) :=
    psnd (encodeProdList enc0 unaryUnit) eid
  have hnxt : ComputableInPolyTime enc1 eid (fun q ↦ mulBits q.2 q.1.1.1) :=
    (hacc.prodMk hbase).comp computableInPolyTime_mulBits
  have hbase_len : ComputableInPolyTime enc1 unaryUnit
      (fun q ↦ ((fun x ↦ (eid x).length) ∘ fun q ↦ q.1.1.1) q + q.1.1.2) :=
    padd (hbase.comp (computableInPolyTime_length eid)) hexp
  have hcap : ComputableInPolyTime enc1 unaryUnit
      (fun q ↦ (q.1.1.1.length + q.1.1.2) ^ 2 + 1) :=
    (padd (pmul hbase_len hbase_len) (pconst 1)).of_eq fun q ↦ by
      dsimp only [Function.comp_def, eid, id_eq]
      simp only [sq]
  have hstep : ComputableInPolyTime enc1 eid step :=
    (ComputableInPolyTime.ite
      (ple (hnxt.comp (computableInPolyTime_length eid)) hcap) hnxt (pconst [])).of_eq fun q ↦ by
        dsimp only [step, Function.comp_def, eid, id_eq]
        simp only [decide_eq_true_eq, sq]
  exact (psnd eid unaryUnit).iterate_unary (pconst [true]) hstep
    (Polynomial.X ^ 2 + Polynomial.C 1) fun p j _ ↦ by
      refine (iterUnary_capped_length_le (fun q ↦ mulBits q.2 q.1.1.1)
        (fun x ↦ (x.1.length + x.2) ^ 2 + 1) (fun _ ↦ [true]) (fun _ ↦ by simp) p j).trans ?_
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        length_encodeProdList, eid, id_eq, length_unaryUnit]
      omega

/-! ### Section 2: `FinTM2` Polynomial-Time Realization of `partitionToSpark` -/

/-- Sum the first `n` binary items encoded in `w` (`= encodeBinaryNat ds.sum`). -/
def sumListBits (w : List Bool) (n : ℕ) : List Bool :=
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun p ↦
    let nxt := addBits p.2 (extractNatBits p.1.1.1 p.1.2)
    if nxt.length ≤ p.1.1.1.length + p.1.1.2 + 1 then nxt else []
  iterUnary step (fun _ ↦ []) (w, n) n

/-- Binary representation of `B = 2 * W + 2` from `w` and `n`. -/
def khachiyanBaseBits (w : List Bool) (n : ℕ) : List Bool :=
  let wBits := sumListBits w n
  addBits (addBits wBits wBits) [false, true]

/-- Binary representation of `S_off = ∑_{k=0}^{n-2} B ^ (k + 1)` from `bBits` and `n`. -/
def khachiyanSOffBits (bBits : List Bool) (n : ℕ) : List Bool :=
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun p ↦
    let nxt := addBits p.2 (powBitsBinary p.1.1.1 (p.1.2 + 1))
    if nxt.length ≤ (p.1.1.1.length + p.1.1.2 + 1) ^ 2 + 1 then nxt else []
  iterUnary step (fun _ ↦ []) (bBits, n) (n - 1)

/-- Prefix-free chunk pair `(signTag, magBits)` for entry `idx` of `partitionToSpark ds`. -/
def khachiyanEntryChunks (w bBits sOffBits : List Bool) (n N idx : ℕ) : List Bool :=
  let r := idx / N
  let j := idx % N
  if r < n && j < 2 * n then
    let i := j / 2
    let b := j % 2
    let diBits := extractNatBits w i
    let e := if r + 1 = n then n else r
    let signTag := if i + 1 < n then 0 else if e % 2 = 1 then 1 else 0
    let baseMag :=
      if i + 1 < n then
        let powi := powBitsBinary bBits (i + 1)
        if b = 0 then subBits powi diBits else addBits powi diBits
      else
        if b = 0 then addBits sOffBits diBits else subBits sOffBits diBits
    let magBits := powBitsBinary baseMag e
    encodeBinaryNatChunk (encodeNatUnary signTag) ++ encodeBinaryNatChunk magBits
  else
    let signTag := 0
    let magBits := if n ≤ r && 2 * n ≤ j && r - n = j - 2 * n then [true] else []
    encodeBinaryNatChunk (encodeNatUnary signTag) ++ encodeBinaryNatChunk magBits

/-- Bit-string realization of `partitionToSpark` on `encodeBinaryNatList ds`. -/
def partitionToSparkBits (w : List Bool) : List Bool :=
  let n := natListLengthUnary w
  let allPos :=
    (List.range n).all fun i ↦ decide (0 < (extractNatBits w i).length)
  if decide (2 ≤ n) && allPos then
    let L := (2 * w.length + 2) * (n * n) + 1
    let M := n + L
    let N := 2 * n + L
    let bBits := khachiyanBaseBits w n
    let sOffBits := khachiyanSOffBits bBits n
    let hdr :=
      encodeBinaryNatChunk (encodeNatUnary M) ++
      encodeBinaryNatChunk (encodeNatUnary N) ++
      encodeBinaryNatChunk (encodeNatUnary n)
    let body :=
      (List.range (M * N)).flatMap fun idx ↦ khachiyanEntryChunks w bBits sOffBits n N idx
    hdr ++ body
  else
    encodeSparkInstance noSparkInstance

private lemma sumListBits_encodeBinaryNatList (ds : List ℕ) :
    sumListBits (encodeBinaryNatList ds) ds.length = encodeBinaryNat ds.sum := by
  let w := encodeBinaryNatList ds
  let n := ds.length
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun p ↦
    let nxt := addBits p.2 (extractNatBits p.1.1.1 p.1.2)
    if nxt.length ≤ p.1.1.1.length + p.1.1.2 + 1 then nxt else []
  have hsum_le : ds.sum < 2 ^ w.length := by
    have hgen : ∀ l : List ℕ, l.sum < 2 ^ (encodeBinaryNatList l).length := by
      intro l
      induction l with
      | nil => simp [encodeBinaryNatList_nil]
      | cons x xs ih =>
        rw [List.sum_cons, encodeBinaryNatList_cons, List.length_append, List.length_append]
        have hx_lt : x < 2 ^ (encodeBinaryNat x).length := by
          simpa [bitsToNat_encodeBinaryNat] using bitsToNat_lt_two_pow_length (encodeBinaryNat x)
        have hfm : ((encodeBinaryNat x).flatMap fun b ↦ [true, b]).length =
            2 * (encodeBinaryNat x).length := by
          induction encodeBinaryNat x with
          | nil => rfl
          | cons _ _ ihb => simp; omega
        have hlen2 : ([false, false] : List Bool).length = 2 := rfl
        rw [hfm, hlen2]
        have hpow_x : x < 2 ^ (2 * (encodeBinaryNat x).length) :=
          hx_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        have hpow_sum : 2 ^ (2 * (encodeBinaryNat x).length) +
            2 ^ (encodeBinaryNatList xs).length ≤
            2 ^ (2 * (encodeBinaryNat x).length + 2 + (encodeBinaryNatList xs).length) := by
          have h1 : 2 ^ (2 * (encodeBinaryNat x).length) ≤
              2 ^ (2 * (encodeBinaryNat x).length + 2 + (encodeBinaryNatList xs).length - 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          have h2' : 2 ^ (encodeBinaryNatList xs).length ≤
              2 ^ (2 * (encodeBinaryNat x).length + 2 + (encodeBinaryNatList xs).length - 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          have hsucc : 2 * (encodeBinaryNat x).length + 2 + (encodeBinaryNatList xs).length =
              (2 * (encodeBinaryNat x).length + 2 + (encodeBinaryNatList xs).length - 1) + 1 := by
            omega
          rw [hsucc, pow_succ']
          omega
        omega
    exact hgen ds
  have hlist_sum : ∀ l : List ℕ, ∑ i ∈ Finset.range l.length, l.getD i 0 = l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ihs =>
      rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
        List.getElem?_cons_succ] at ihs ⊢
      omega
  have hinv : ∀ m ≤ n,
      iterUnary step (fun _ ↦ []) (w, n) m =
        encodeBinaryNat (∑ i ∈ Finset.range m, ds.getD i 0) := by
    intro m hm
    induction m with
    | zero => simp [iterUnary_zero, encodeBinaryNat_zero]
    | succ m ih =>
      rw [iterUnary_succ, ih (by omega)]
      dsimp only [step]
      rw [extractNatBits_encodeBinaryNatList ds m, addBits_encodeBinaryNat,
        ← Finset.sum_range_succ]
      have hpart_le : (∑ i ∈ Finset.range (m + 1), ds.getD i 0) ≤ ds.sum := by
        rw [← hlist_sum ds]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) fun _ _ _ ↦ Nat.zero_le _
      have hlen_le : (encodeBinaryNat (∑ i ∈ Finset.range (m + 1), ds.getD i 0)).length ≤
          w.length + n + 1 :=
        (encodeBinaryNat_length_le_of_lt_pow (hpart_le.trans_lt hsum_le)).trans (by omega)
      rw [ite_eq_left hlen_le]
  rw [sumListBits, hinv n le_rfl]
  congr 1
  exact hlist_sum ds

private lemma khachiyanBaseBits_encodeBinaryNatList (ds : List ℕ) :
    khachiyanBaseBits (encodeBinaryNatList ds) ds.length = encodeBinaryNat (2 * ds.sum + 2) := by
  dsimp only [khachiyanBaseBits]
  rw [sumListBits_encodeBinaryNatList, addBits_encodeBinaryNat,
    show ([false, true] : List Bool) = encodeBinaryNat 2 by
      simp [encodeBinaryNat_def, Nat.bit0_bits 1 (by decide), Nat.one_bits],
    addBits_encodeBinaryNat]
  congr 1
  omega

private lemma khachiyanSOffBits_encodeBinaryNatList (ds : List ℕ) (hn2 : 2 ≤ ds.length) :
    khachiyanSOffBits (khachiyanBaseBits (encodeBinaryNatList ds) ds.length) ds.length =
      encodeBinaryNat (∑ k ∈ Finset.range (ds.length - 1), (2 * ds.sum + 2) ^ (k + 1)) := by
  rw [khachiyanBaseBits_encodeBinaryNatList]
  let B := 2 * ds.sum + 2
  let bBits := encodeBinaryNat B
  let n := ds.length
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun p ↦
    let nxt := addBits p.2 (powBitsBinary p.1.1.1 (p.1.2 + 1))
    if nxt.length ≤ (p.1.1.1.length + p.1.1.2 + 1) ^ 2 + 1 then nxt else []
  have hB_lt : B < 2 ^ bBits.length := by
    have h := bitsToNat_lt_two_pow_length bBits
    dsimp only [bBits] at h
    rwa [bitsToNat_encodeBinaryNat] at h
  have hinv : ∀ m ≤ n - 1,
      iterUnary step (fun _ ↦ []) (bBits, n) m =
        encodeBinaryNat (∑ k ∈ Finset.range m, B ^ (k + 1)) := by
    intro m hm
    induction m with
    | zero => simp [iterUnary_zero, encodeBinaryNat_zero]
    | succ m ih =>
      rw [iterUnary_succ, ih (by omega)]
      dsimp only [step]
      rw [powBitsBinary_encodeBinaryNat, addBits_encodeBinaryNat, ← Finset.sum_range_succ]
      have hB_ge : 2 ≤ B := by dsimp only [B]; omega
      have hsum_lt : ∑ k ∈ Finset.range (m + 1), B ^ (k + 1) < B ^ (m + 2) := by
        have hgeom : (B - 1) * ∑ k ∈ Finset.range (m + 1), B ^ (k + 1) = B ^ (m + 2) - B := by
          clear ih hm
          induction m with
          | zero =>
            simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_one]
            rw [Nat.sub_mul, one_mul, sq]
          | succ r ihr =>
            have hpow2 : B ^ (r + 1 + 1) = B ^ (r + 2) := rfl
            have hpow3 : B ^ (r + 1 + 2) = B * B ^ (r + 2) := by
              rw [show r + 1 + 2 = (r + 2) + 1 by omega]
              exact pow_succ' B (r + 2)
            rw [Finset.sum_range_succ, mul_add, ihr, hpow2, Nat.sub_mul, one_mul, hpow3]
            have hle1 : B ≤ B ^ (r + 2) := by
              simpa using Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ r + 2)
            have hle2 : B ^ (r + 2) ≤ B * B ^ (r + 2) :=
              Nat.le_mul_of_pos_left _ (by omega)
            omega
        have hge1 : 1 ≤ B - 1 := by omega
        have hle_mul : 1 * ∑ k ∈ Finset.range (m + 1), B ^ (k + 1) ≤
            (B - 1) * ∑ k ∈ Finset.range (m + 1), B ^ (k + 1) :=
          Nat.mul_le_mul_right _ hge1
        have hposB : 0 < B ^ (m + 2) := Nat.pow_pos (by omega)
        omega
      have hpow_lt : B ^ (m + 2) < 2 ^ (bBits.length * (m + 2)) := by
        calc B ^ (m + 2) < (2 ^ bBits.length) ^ (m + 2) := Nat.pow_lt_pow_left hB_lt (by omega)
          _ = 2 ^ (bBits.length * (m + 2)) := by rw [← pow_mul]
      have hlen_le : (encodeBinaryNat (∑ k ∈ Finset.range (m + 1), B ^ (k + 1))).length ≤
          (bBits.length + n + 1) ^ 2 + 1 := by
        have h1 := encodeBinaryNat_length_le_of_lt_pow (hsum_lt.trans hpow_lt)
        have hm2 : m + 2 ≤ n := by omega
        have h2 : bBits.length * (m + 2) ≤ (bBits.length + n + 1) ^ 2 := by nlinarith
        omega
      rw [ite_eq_left hlen_le]
  exact hinv (n - 1) le_rfl

/-- `partitionToSparkBits` agrees with `encodeSparkInstance ∘ partitionToSpark` on every
`ds : List ℕ`. -/
theorem partitionToSparkBits_encodeBinaryNatList (ds : List ℕ) :
    partitionToSparkBits (encodeBinaryNatList ds) = encodeSparkInstance (partitionToSpark ds) := by
  let w := encodeBinaryNatList ds
  have hn : natListLengthUnary w = ds.length := natListLengthUnary_encodeBinaryNatList ds
  have hallPos :
      ((List.range ds.length).all fun i ↦ decide (0 < (extractNatBits w i).length)) = true ↔
        ∀ d ∈ ds, 1 ≤ d := by
    rw [List.all_eq_true]
    simp only [List.mem_range, decide_eq_true_eq]
    constructor
    · intro h d hd
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
      have hpos := h i hi
      dsimp only [w] at hpos
      rw [extractNatBits_encodeBinaryNatList] at hpos
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hpos
      by_contra h0
      have hzero : ds[i] = 0 := by omega
      rw [hzero, encodeBinaryNat_zero] at hpos
      exact Nat.lt_irrefl 0 hpos
    · intro h i hi
      have hd : ds[i] ∈ ds := List.getElem_mem hi
      have h1 := h _ hd
      have hget_eq : ds.getD i 0 = ds[i] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      dsimp only [w]
      rw [extractNatBits_encodeBinaryNatList, hget_eq]
      by_contra hlen0
      have heq0 : encodeBinaryNat ds[i] = [] := List.length_eq_zero_iff.mp (by omega)
      have h0 := encodeBinaryNat_injective (heq0.trans encodeBinaryNat_zero.symm)
      omega
  rw [partitionToSpark_def]
  dsimp only [partitionToSparkBits]
  rw [hn]
  by_cases hv : 2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d
  · have hcond1 : (decide (2 ≤ ds.length) &&
        (List.range ds.length).all fun i ↦ decide (0 < (extractNatBits w i).length)) = true :=
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true hv.1, hallPos.mpr hv.2⟩
    have hcond2 : (decide (2 ≤ ds.length) && decide (∀ d ∈ ds, 1 ≤ d)) = true :=
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true hv.1, decide_eq_true hv.2⟩
    rw [ite_eq_left hcond1, ite_eq_left hcond2]
    let n := ds.length
    let L := khachiyanPadSize ds
    have hL : (2 * w.length + 2) * (n * n) + 1 = L := by
      dsimp only [L, w, n]; rw [khachiyanPadSize_def, sq]
    rw [hL, encodeSparkInstance_def, sparkToNatList_def]
    have hflat_flat : ∀ (l : List ℕ) (f : ℕ → List ℕ) (g : ℕ → List Bool),
        (l.flatMap f).flatMap g = l.flatMap fun a ↦ (f a).flatMap g := by
      intro l f g
      induction l with
      | nil => rfl
      | cons x xs ih => simp [List.flatMap_cons, ih]
    conv_rhs =>
      rw [encodeBinaryNatList_eq_flatMap_chunk, List.flatMap_append, List.flatMap_cons,
        List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, hflat_flat]
    simp only [encodeNatUnary_eq, List.append_assoc]
    congr 3
    refine List.flatMap_congr fun idx hidx ↦ ?_
    have hlt : idx < (n + L) * (2 * n + L) := List.mem_range.mp hidx
    have hNpos : 0 < 2 * n + L := by omega
    rw [dite_eq_left hNpos, dite_eq_left hlt]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [padIdentityMatrix_def]
    dsimp only [khachiyanEntryChunks, Matrix.of_apply]
    set r := idx / (2 * n + L)
    set j := idx % (2 * n + L)
    by_cases hrc : r < n ∧ j < 2 * n
    · have hcond_rj : (r < n && j < 2 * n) = true :=
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true hrc.1, decide_eq_true hrc.2⟩
      rw [ite_eq_left hcond_rj, dite_eq_left hrc.1, dite_eq_left hrc.2, khachiyanCoreMatrix_def]
      dsimp only [Matrix.of_apply]
      rw [dite_eq_left hrc.2]
      let i := j / 2
      let b := j % 2
      let e := if r + 1 = n then n else r
      have hi_lt : i < n := by dsimp only [i]; omega
      have hdi_eq : extractNatBits w i = encodeBinaryNat (ds[i]'hi_lt) := by
        rw [extractNatBits_encodeBinaryNatList]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
      rw [khachiyanSOffBits_encodeBinaryNatList ds hv.1, khachiyanBaseBits_encodeBinaryNatList,
        hdi_eq]
      let B : ℕ := 2 * ds.sum + 2
      let sOff : ℕ := ∑ k ∈ Finset.range (n - 1), B ^ (k + 1)
      have hsOff_lt : ds[i]'hi_lt < sOff := by
        have hd_le : ds[i]'hi_lt ≤ ds.sum := List.le_sum_of_mem (List.getElem_mem hi_lt)
        have h0mem : 0 ∈ Finset.range (n - 1) := Finset.mem_range.mpr (by omega)
        have hB_le : B ≤ sOff := by
          calc B = B ^ (0 + 1) := by ring
            _ ≤ sOff := Finset.single_le_sum (f := fun k ↦ B ^ (k + 1))
                (fun _ _ ↦ Nat.zero_le _) h0mem
        dsimp only [B] at hB_le; omega
      have hsOff_ge : ds[i]'hi_lt ≤ sOff := Nat.le_of_lt hsOff_lt
      have hpow_ge : ds[i]'hi_lt ≤ B ^ (i + 1) := by
        have hd_le : ds[i]'hi_lt ≤ ds.sum := List.le_sum_of_mem (List.getElem_mem hi_lt)
        have hB_le : B ≤ B ^ (i + 1) := Nat.le_self_pow (by omega) B
        dsimp only [B] at hB_le ⊢; omega
      have hbase_eq :
          (if i + 1 < n then
            if b = 0 then
              subBits (powBitsBinary (encodeBinaryNat B) (i + 1)) (encodeBinaryNat (ds[i]'hi_lt))
            else
              addBits (powBitsBinary (encodeBinaryNat B) (i + 1)) (encodeBinaryNat (ds[i]'hi_lt))
          else
            if b = 0 then addBits (encodeBinaryNat sOff) (encodeBinaryNat (ds[i]'hi_lt))
            else subBits (encodeBinaryNat sOff) (encodeBinaryNat (ds[i]'hi_lt))) =
          encodeBinaryNat (khachiyanNode ds ⟨i, hi_lt⟩ ⟨b, Nat.mod_lt _ (by decide)⟩).natAbs := by
        rw [khachiyanNode_def]
        by_cases hil : i + 1 < n
        · rw [ite_eq_left hil, ite_eq_left hil]
          rw [powBitsBinary_encodeBinaryNat]
          by_cases hb0 : b = 0
          · rw [ite_eq_left hb0, ite_eq_left hb0, subBits_encodeBinaryNat hpow_ge]
            congr 1
            have hcast : (2 * (ds.sum : ℤ) + 2) ^ (i + 1) = ((B ^ (i + 1) : ℕ) : ℤ) := by
              dsimp only [B]; push_cast; rfl
            rw [hcast]; simp only; omega
          · rw [ite_eq_right hb0, ite_eq_right hb0, addBits_encodeBinaryNat]
            congr 1
        · rw [ite_eq_right hil, ite_eq_right hil]
          by_cases hb0 : b = 0
          · rw [ite_eq_left hb0, ite_eq_left hb0, addBits_encodeBinaryNat]
            congr 1
            have hcast : (∑ k ∈ Finset.range (n - 1), (2 * (ds.sum : ℤ) + 2) ^ (k + 1)) =
                (sOff : ℤ) := by
              dsimp only [sOff, B]; push_cast; rfl
            rw [hcast]; simp only; omega
          · rw [ite_eq_right hb0, ite_eq_right hb0, subBits_encodeBinaryNat hsOff_ge]
            congr 1
            have hcast : (∑ k ∈ Finset.range (n - 1), (2 * (ds.sum : ℤ) + 2) ^ (k + 1)) =
                (sOff : ℤ) := by
              dsimp only [sOff, B]; push_cast; rfl
            rw [hcast]; simp only; omega
      rw [hbase_eq, powBitsBinary_encodeBinaryNat, ← Int.natAbs_pow, encodeNatUnary_eq]
      have hsign_eq :
          (if i + 1 < n then 0 else if e % 2 = 1 then 1 else 0) =
            intSignTag ((khachiyanNode ds ⟨i, hi_lt⟩ ⟨b, Nat.mod_lt _ (by decide)⟩) ^ e) := by
        rw [intSignTag_def, khachiyanNode_def]
        by_cases hil : i + 1 < n
        · rw [ite_eq_left hil, ite_eq_left hil]
          have hpos_node : 0 ≤ (2 * (ds.sum : ℤ) + 2) ^ (i + 1) +
              (if b = 0 then -(ds[i]'hi_lt : ℤ) else (ds[i]'hi_lt : ℤ)) := by
            have hcast : (2 * (ds.sum : ℤ) + 2) ^ (i + 1) = ((B ^ (i + 1) : ℕ) : ℤ) := by
              dsimp only [B]; push_cast; rfl
            rw [hcast]; split_ifs <;> omega
          have hpow_nonneg : 0 ≤ ((2 * (ds.sum : ℤ) + 2) ^ (i + 1) +
              (if b = 0 then -(ds[i]'hi_lt : ℤ) else (ds[i]'hi_lt : ℤ))) ^ e :=
            pow_nonneg hpos_node e
          rw [ite_eq_right (not_lt.mpr hpow_nonneg)]
        · rw [ite_eq_right hil, ite_eq_right hil]
          have hd_pos : 1 ≤ (ds[i]'hi_lt : ℤ) := by exact_mod_cast hv.2 _ (List.getElem_mem hi_lt)
          have hsOff_int : (ds[i]'hi_lt : ℤ) <
              ∑ k ∈ Finset.range (ds.length - 1), (2 * (ds.sum : ℤ) + 2) ^ (k + 1) := by
            have h1 : ((ds[i]'hi_lt : ℕ) : ℤ) < (sOff : ℤ) := Nat.cast_lt.mpr hsOff_lt
            dsimp only [sOff, B, n] at h1
            push_cast at h1
            simpa [Nat.cast_sum] using h1
          have hneg_node : -(∑ k ∈ Finset.range (ds.length - 1), (2 * (ds.sum : ℤ) + 2) ^ (k + 1)) +
              (if b = 0 then -(ds[i]'hi_lt : ℤ) else (ds[i]'hi_lt : ℤ)) < 0 := by
            split_ifs <;> linarith
          by_cases hodd : e % 2 = 1
          · rw [ite_eq_left hodd]
            have hpow_neg : (-(∑ k ∈ Finset.range (n - 1), (2 * (ds.sum : ℤ) + 2) ^ (k + 1)) +
                (if b = 0 then -(ds[i]'hi_lt : ℤ) else (ds[i]'hi_lt : ℤ))) ^ e < 0 :=
              Odd.pow_neg (Nat.odd_iff.mpr hodd) hneg_node
            rw [ite_eq_left hpow_neg]
          · rw [ite_eq_right hodd]
            have heven : Even e := Nat.even_iff.mpr (by omega)
            have hpow_nonneg :
                0 ≤ (-(∑ k ∈ Finset.range (n - 1), (2 * (ds.sum : ℤ) + 2) ^ (k + 1)) +
                  (if b = 0 then -(ds[i]'hi_lt : ℤ) else (ds[i]'hi_lt : ℤ))) ^ e :=
              heven.pow_nonneg _
            rw [ite_eq_right (not_lt.mpr hpow_nonneg)]
      rw [hsign_eq]
    · have hcond_rj : (r < n && j < 2 * n) = false :=
        Bool.eq_false_iff.mpr fun ht ↦ hrc (by simpa using ht)
      rw [ite_eq_right (by rw [hcond_rj]; decide)]
      have hsign0 : encodeNatUnary 0 = encodeBinaryNat 0 := encodeNatUnary_eq 0
      rw [hsign0]
      by_cases hr : r < n
      · rw [dite_eq_left hr, dite_eq_right (by omega : ¬ j < 2 * n)]
        have hnot_pad : (n ≤ r && 2 * n ≤ j && r - n = j - 2 * n) = false := by
          simp [show ¬ n ≤ r by omega]
        rw [ite_eq_right (by rw [hnot_pad]; decide), intSignTag_def]
        simp [encodeBinaryNat_zero]
      · by_cases hj : j < 2 * n
        · rw [dite_eq_right hr, dite_eq_left hj]
          have hnot_pad : (n ≤ r && 2 * n ≤ j && r - n = j - 2 * n) = false := by
            simp [show ¬ 2 * n ≤ j by omega]
          rw [ite_eq_right (by rw [hnot_pad]; decide), intSignTag_def]
          simp [encodeBinaryNat_zero]
        · rw [dite_eq_right hr, dite_eq_right hj]
          by_cases hdiag : r - n = j - 2 * n
          · have hpad_true : (n ≤ r && 2 * n ≤ j && r - n = j - 2 * n) = true :=
              Bool.and_eq_true_iff.mpr
                ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩,
                 decide_eq_true hdiag⟩
            rw [ite_eq_left hpad_true, ite_eq_left hdiag, intSignTag_def]
            simp [encodeBinaryNat_def, Nat.one_bits]
          · have hpad_false : (n ≤ r && 2 * n ≤ j && r - n = j - 2 * n) = false := by
              simp [hdiag]
            rw [ite_eq_right (by rw [hpad_false]; decide), ite_eq_right hdiag, intSignTag_def]
            simp [encodeBinaryNat_zero]
  · have hcond1 : (decide (2 ≤ ds.length) &&
        (List.range ds.length).all fun i ↦ decide (0 < (extractNatBits w i).length)) = false :=
      Bool.eq_false_iff.mpr fun ht ↦ by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
        exact hv ⟨ht.1, hallPos.mp ht.2⟩
    have hcond2 : (decide (2 ≤ ds.length) && decide (∀ d ∈ ds, 1 ≤ d)) = false :=
      Bool.eq_false_iff.mpr fun ht ↦ hv (by simpa using ht)
    rw [ite_eq_right (by rw [hcond1]; decide), ite_eq_right (by rw [hcond2]; decide)]

private theorem computableInPolyTime_sumListBits :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ sumListBits p.1 p.2) := by
  let eid : List Bool → List Bool := id
  let enc0 := encodeProdList eid unaryUnit
  let enc1 := encodeProdList (encodeProdList enc0 unaryUnit) eid
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun p ↦
    let nxt := addBits p.2 (extractNatBits p.1.1.1 p.1.2)
    if nxt.length ≤ p.1.1.1.length + p.1.1.2 + 1 then nxt else []
  have hq11 : ComputableInPolyTime enc1 enc0 (fun q ↦ q.1.1) :=
    (pfst (encodeProdList enc0 unaryUnit) eid).comp (pfst enc0 unaryUnit)
  have hq12 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.2) :=
    (pfst (encodeProdList enc0 unaryUnit) eid).comp (psnd enc0 unaryUnit)
  have hw : ComputableInPolyTime enc1 eid (fun q ↦ q.1.1.1) := hq11.comp (pfst eid unaryUnit)
  have hn : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.1.2) := hq11.comp (psnd eid unaryUnit)
  have hacc : ComputableInPolyTime enc1 eid (fun q ↦ q.2) :=
    psnd (encodeProdList enc0 unaryUnit) eid
  have hnxt : ComputableInPolyTime enc1 eid (fun q ↦ addBits q.2 (extractNatBits q.1.1.1 q.1.2)) :=
    (hacc.prodMk ((hw.prodMk hq12).comp computableInPolyTime_extractNatBits)).comp
      computableInPolyTime_addBits
  have hcap : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.1.1.length + q.1.1.2 + 1) :=
    padd (padd (hw.comp (computableInPolyTime_length eid)) hn) (pconst 1)
  have hstep : ComputableInPolyTime enc1 eid step :=
    (ComputableInPolyTime.ite
      (ple (hnxt.comp (computableInPolyTime_length eid)) hcap) hnxt (pconst [])).of_eq fun q ↦ by
        dsimp only [step, Function.comp_def, eid, id_eq]
        simp only [decide_eq_true_eq]
  exact ((psnd eid unaryUnit).iterate_unary (pconst []) hstep
    (Polynomial.X + Polynomial.C 1) fun p j _ ↦ by
      have hcap_le := iterUnary_capped_length_le
        (fun q : ((List Bool × ℕ) × ℕ) × List Bool ↦ addBits q.2 (extractNatBits q.1.1.1 q.1.2))
        (fun x ↦ x.1.length + x.2 + 1) (fun _ ↦ []) (fun _ ↦ by simp) p j
      dsimp only [step] at hcap_le ⊢
      refine hcap_le.trans ?_
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        length_encodeProdList, eid, id_eq, length_unaryUnit]
      omega).of_eq fun p ↦ rfl

private theorem computableInPolyTime_khachiyanBaseBits :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ khachiyanBaseBits p.1 p.2) := by
  let eid : List Bool → List Bool := id
  let enc0 := encodeProdList eid unaryUnit
  have hw : ComputableInPolyTime enc0 eid (fun p ↦ sumListBits p.1 p.2) :=
    computableInPolyTime_sumListBits
  have h2w : ComputableInPolyTime enc0 eid
      (fun p ↦ addBits (sumListBits p.1 p.2) (sumListBits p.1 p.2)) :=
    (hw.prodMk hw).comp computableInPolyTime_addBits
  exact (h2w.prodMk (pconst [false, true])).comp computableInPolyTime_addBits

private theorem computableInPolyTime_khachiyanSOffBits :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ khachiyanSOffBits p.1 p.2) := by
  let eid : List Bool → List Bool := id
  let enc0 := encodeProdList eid unaryUnit
  let enc1 := encodeProdList (encodeProdList enc0 unaryUnit) eid
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun p ↦
    let nxt := addBits p.2 (powBitsBinary p.1.1.1 (p.1.2 + 1))
    if nxt.length ≤ (p.1.1.1.length + p.1.1.2 + 1) ^ 2 + 1 then nxt else []
  have hq11 : ComputableInPolyTime enc1 enc0 (fun q ↦ q.1.1) :=
    (pfst (encodeProdList enc0 unaryUnit) eid).comp (pfst enc0 unaryUnit)
  have hq12 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.2) :=
    (pfst (encodeProdList enc0 unaryUnit) eid).comp (psnd enc0 unaryUnit)
  have hb : ComputableInPolyTime enc1 eid (fun q ↦ q.1.1.1) := hq11.comp (pfst eid unaryUnit)
  have hn : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.1.2) := hq11.comp (psnd eid unaryUnit)
  have hacc : ComputableInPolyTime enc1 eid (fun q ↦ q.2) :=
    psnd (encodeProdList enc0 unaryUnit) eid
  have hnxt : ComputableInPolyTime enc1 eid
      (fun q ↦ addBits q.2 (powBitsBinary q.1.1.1 (q.1.2 + 1))) :=
    (hacc.prodMk ((hb.prodMk (padd hq12 (pconst 1))).comp computableInPolyTime_powBitsBinary)).comp
      computableInPolyTime_addBits
  have hbase_len : ComputableInPolyTime enc1 unaryUnit
      (fun q ↦ ((fun x ↦ (eid x).length) ∘ fun q ↦ q.1.1.1) q + q.1.1.2 + 1) :=
    padd (padd (hb.comp (computableInPolyTime_length eid)) hn) (pconst 1)
  have hcap : ComputableInPolyTime enc1 unaryUnit
      (fun q ↦ (q.1.1.1.length + q.1.1.2 + 1) ^ 2 + 1) :=
    (padd (pmul hbase_len hbase_len) (pconst 1)).of_eq fun q ↦ by
      dsimp only [Function.comp_def, eid, id_eq]
      simp only [sq]
  have hstep : ComputableInPolyTime enc1 eid step :=
    (ComputableInPolyTime.ite
      (ple (hnxt.comp (computableInPolyTime_length eid)) hcap) hnxt (pconst [])).of_eq fun q ↦ by
        dsimp only [step, Function.comp_def, eid, id_eq]
        simp only [decide_eq_true_eq, sq]
  exact (psub (psnd eid unaryUnit) (pconst 1)).iterate_unary (pconst []) hstep
    ((Polynomial.X + Polynomial.C 1) ^ 2 + Polynomial.C 1) fun p j _ ↦ by
      refine (iterUnary_capped_length_le (fun q ↦ addBits q.2 (powBitsBinary q.1.1.1 (q.1.2 + 1)))
        (fun x ↦ (x.1.length + x.2 + 1) ^ 2 + 1) (fun _ ↦ []) (fun _ ↦ by simp) p j).trans ?_
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        length_encodeProdList, eid, id_eq, length_unaryUnit]
      omega

private theorem computableInPolyTime_khachiyanEntryChunks :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList
          (encodeProdList
            (encodeProdList
              (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
              (id : List Bool → List Bool))
            unaryUnit)
          unaryUnit)
        unaryUnit)
      (id : List Bool → List Bool)
      (fun q ↦ khachiyanEntryChunks q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2) := by
  let eid : List Bool → List Bool := id
  let e0 := encodeProdList eid eid
  let e1 := encodeProdList e0 eid
  let e2 := encodeProdList e1 unaryUnit
  let e3 := encodeProdList e2 unaryUnit
  let e4 := encodeProdList e3 unaryUnit
  have hw : ComputableInPolyTime e4 eid (fun q ↦ q.1.1.1.1.1) :=
    (((pfst e3 unaryUnit).comp (pfst e2 unaryUnit)).comp (pfst e1 unaryUnit)).comp
      ((pfst e0 eid).comp (pfst eid eid))
  have hbBits : ComputableInPolyTime e4 eid (fun q ↦ q.1.1.1.1.2) :=
    (((pfst e3 unaryUnit).comp (pfst e2 unaryUnit)).comp (pfst e1 unaryUnit)).comp
      ((pfst e0 eid).comp (psnd eid eid))
  have hsOff : ComputableInPolyTime e4 eid (fun q ↦ q.1.1.1.2) :=
    (((pfst e3 unaryUnit).comp (pfst e2 unaryUnit)).comp (pfst e1 unaryUnit)).comp (psnd e0 eid)
  have hn : ComputableInPolyTime e4 unaryUnit (fun q ↦ q.1.1.2) :=
    ((pfst e3 unaryUnit).comp (pfst e2 unaryUnit)).comp (psnd e1 unaryUnit)
  have hN : ComputableInPolyTime e4 unaryUnit (fun q ↦ q.1.2) :=
    (pfst e3 unaryUnit).comp (psnd e2 unaryUnit)
  have hidx : ComputableInPolyTime e4 unaryUnit (fun q ↦ q.2) := psnd e3 unaryUnit
  have hr : ComputableInPolyTime e4 unaryUnit (fun q ↦ q.2 / q.1.2) := pdiv hidx hN
  have hj : ComputableInPolyTime e4 unaryUnit (fun q ↦ q.2 - q.1.2 * (q.2 / q.1.2)) :=
    psub hidx (pmul hN hr)
  have hj_mod : ComputableInPolyTime e4 unaryUnit (fun q ↦ q.2 % q.1.2) :=
    hj.of_eq fun q ↦ (Nat.mod_eq_sub_mul_div (x := q.2) (k := q.1.2)).symm
  have hi : ComputableInPolyTime e4 unaryUnit (fun q ↦ (q.2 % q.1.2) / 2) :=
    pdiv hj_mod (pconst 2)
  have hb : ComputableInPolyTime e4 unaryUnit (fun q ↦ (q.2 % q.1.2) - 2 * ((q.2 % q.1.2) / 2)) :=
    psub hj_mod (pmul (pconst 2) hi)
  have hb_mod : ComputableInPolyTime e4 unaryUnit (fun q ↦ (q.2 % q.1.2) % 2) :=
    hb.of_eq fun q ↦ (Nat.mod_eq_sub_mul_div (x := q.2 % q.1.2) (k := 2)).symm
  have hdi : ComputableInPolyTime e4 eid (fun q ↦ extractNatBits q.1.1.1.1.1 ((q.2 % q.1.2) / 2)) :=
    (hw.prodMk hi).comp computableInPolyTime_extractNatBits
  have he : ComputableInPolyTime e4 unaryUnit
      (fun q ↦ if q.2 / q.1.2 + 1 = q.1.1.2 then q.1.1.2 else q.2 / q.1.2) :=
    (ComputableInPolyTime.ite (peq (padd hr (pconst 1)) hn) hn hr).of_eq fun q ↦ by
      simp only [decide_eq_true_eq]
  have he_odd : ComputableInPolyTime e4 encodeBool
      (fun q ↦ decide ((if q.2 / q.1.2 + 1 = q.1.1.2 then q.1.1.2 else q.2 / q.1.2) -
        2 * ((if q.2 / q.1.2 + 1 = q.1.1.2 then q.1.1.2 else q.2 / q.1.2) / 2) = 1)) :=
    peq (psub he (pmul (pconst 2) (pdiv he (pconst 2)))) (pconst 1)
  have hsign : ComputableInPolyTime e4 unaryUnit
      (fun q ↦ if (q.2 % q.1.2) / 2 + 1 < q.1.1.2 then 0
        else if (if q.2 / q.1.2 + 1 = q.1.1.2 then q.1.1.2 else q.2 / q.1.2) % 2 = 1
          then 1 else 0) :=
    (ComputableInPolyTime.ite (plt (padd hi (pconst 1)) hn) (pconst 0)
      (ComputableInPolyTime.ite he_odd (pconst 1) (pconst 0))).of_eq fun q ↦ by
        simp only [Nat.mod_eq_sub_mul_div, decide_eq_true_eq]
  have hpowi : ComputableInPolyTime e4 eid
      (fun q ↦ powBitsBinary q.1.1.1.1.2 ((q.2 % q.1.2) / 2 + 1)) :=
    (hbBits.prodMk (padd hi (pconst 1))).comp computableInPolyTime_powBitsBinary
  have hbaseMag : ComputableInPolyTime e4 eid
      (fun q ↦
        if (q.2 % q.1.2) / 2 + 1 < q.1.1.2 then
          if (q.2 % q.1.2) % 2 = 0 then
            subBits (powBitsBinary q.1.1.1.1.2 ((q.2 % q.1.2) / 2 + 1))
              (extractNatBits q.1.1.1.1.1 ((q.2 % q.1.2) / 2))
          else
            addBits (powBitsBinary q.1.1.1.1.2 ((q.2 % q.1.2) / 2 + 1))
              (extractNatBits q.1.1.1.1.1 ((q.2 % q.1.2) / 2))
        else
          if (q.2 % q.1.2) % 2 = 0 then
            addBits q.1.1.1.2 (extractNatBits q.1.1.1.1.1 ((q.2 % q.1.2) / 2))
          else
            subBits q.1.1.1.2 (extractNatBits q.1.1.1.1.1 ((q.2 % q.1.2) / 2))) :=
    (ComputableInPolyTime.ite (plt (padd hi (pconst 1)) hn)
      (ComputableInPolyTime.ite (peq hb_mod (pconst 0))
        ((hpowi.prodMk hdi).comp computableInPolyTime_subBits)
        ((hpowi.prodMk hdi).comp computableInPolyTime_addBits))
      (ComputableInPolyTime.ite (peq hb_mod (pconst 0))
        ((hsOff.prodMk hdi).comp computableInPolyTime_addBits)
        ((hsOff.prodMk hdi).comp computableInPolyTime_subBits))).of_eq fun q ↦ by
          dsimp only [Function.comp_def, eid, id_eq]
          simp only [decide_eq_true_eq]
  have hmag : ComputableInPolyTime e4 eid
      (fun q ↦ powBitsBinary
        (if (q.2 % q.1.2) / 2 + 1 < q.1.1.2 then
          if (q.2 % q.1.2) % 2 = 0 then
            subBits (powBitsBinary q.1.1.1.1.2 ((q.2 % q.1.2) / 2 + 1))
              (extractNatBits q.1.1.1.1.1 ((q.2 % q.1.2) / 2))
          else
            addBits (powBitsBinary q.1.1.1.1.2 ((q.2 % q.1.2) / 2 + 1))
              (extractNatBits q.1.1.1.1.1 ((q.2 % q.1.2) / 2))
        else
          if (q.2 % q.1.2) % 2 = 0 then
            addBits q.1.1.1.2 (extractNatBits q.1.1.1.1.1 ((q.2 % q.1.2) / 2))
          else
            subBits q.1.1.1.2 (extractNatBits q.1.1.1.1.1 ((q.2 % q.1.2) / 2)))
        (if q.2 / q.1.2 + 1 = q.1.1.2 then q.1.1.2 else q.2 / q.1.2)) :=
    (hbaseMag.prodMk he).comp computableInPolyTime_powBitsBinary
  have hbranch1 : ComputableInPolyTime e4 eid
      (fun q ↦
        encodeBinaryNatChunk (encodeNatUnary
          (if (q.2 % q.1.2) / 2 + 1 < q.1.1.2 then 0
           else if (if q.2 / q.1.2 + 1 = q.1.1.2 then q.1.1.2 else q.2 / q.1.2) % 2 = 1
             then 1 else 0)) ++
        encodeBinaryNatChunk (powBitsBinary
          (if (q.2 % q.1.2) / 2 + 1 < q.1.1.2 then
            if (q.2 % q.1.2) % 2 = 0 then
              subBits (powBitsBinary q.1.1.1.1.2 ((q.2 % q.1.2) / 2 + 1))
                (extractNatBits q.1.1.1.1.1 ((q.2 % q.1.2) / 2))
            else
              addBits (powBitsBinary q.1.1.1.1.2 ((q.2 % q.1.2) / 2 + 1))
                (extractNatBits q.1.1.1.1.1 ((q.2 % q.1.2) / 2))
          else
            if (q.2 % q.1.2) % 2 = 0 then
              addBits q.1.1.1.2 (extractNatBits q.1.1.1.1.1 ((q.2 % q.1.2) / 2))
            else
              subBits q.1.1.1.2 (extractNatBits q.1.1.1.1.1 ((q.2 % q.1.2) / 2)))
          (if q.2 / q.1.2 + 1 = q.1.1.2 then q.1.1.2 else q.2 / q.1.2))) :=
    papp
      ((hsign.comp computableInPolyTime_encodeNatUnary).comp
        computableInPolyTime_encodeBinaryNatChunk)
      (hmag.comp computableInPolyTime_encodeBinaryNatChunk)
  have hpadCond : ComputableInPolyTime e4 encodeBool
      (fun q ↦ decide (q.1.1.2 ≤ q.2 / q.1.2) &&
        decide (2 * q.1.1.2 ≤ q.2 % q.1.2) &&
        decide (q.2 / q.1.2 - q.1.1.2 = q.2 % q.1.2 - 2 * q.1.1.2)) :=
    ((ple hn hr).and (ple (pmul (pconst 2) hn) hj_mod)).and
      (peq (psub hr hn) (psub hj_mod (pmul (pconst 2) hn)))
  have hbranch2 : ComputableInPolyTime e4 eid
      (fun q ↦
        encodeBinaryNatChunk (encodeNatUnary 0) ++
        encodeBinaryNatChunk
          (if decide (q.1.1.2 ≤ q.2 / q.1.2) && decide (2 * q.1.1.2 ≤ q.2 % q.1.2) &&
              decide (q.2 / q.1.2 - q.1.1.2 = q.2 % q.1.2 - 2 * q.1.1.2)
           then [true] else [])) :=
    papp (pconst (encodeBinaryNatChunk (encodeNatUnary 0)))
      ((ComputableInPolyTime.ite hpadCond (pconst [true]) (pconst [])).comp
        computableInPolyTime_encodeBinaryNatChunk)
  exact (ComputableInPolyTime.ite ((plt hr hn).and (plt hj_mod (pmul (pconst 2) hn)))
    hbranch1 hbranch2).of_eq fun q ↦ by
      dsimp only [khachiyanEntryChunks, Function.comp_def, eid, id_eq]

/-- `partitionToSparkBits` is computable in polynomial time on `FinTM2`. -/
theorem computableInPolyTime_partitionToSparkBits :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      partitionToSparkBits := by
  let eid : List Bool → List Bool := id
  have hw : ComputableInPolyTime eid eid id := computableInPolyTime_id eid
  have hn : ComputableInPolyTime eid unaryUnit natListLengthUnary :=
    computableInPolyTime_natListLengthUnary
  have hallPos : ComputableInPolyTime eid encodeBool
      (fun w ↦ (List.range (natListLengthUnary w)).all fun i ↦
        decide (0 < (extractNatBits w i).length)) :=
    hn.forall_lt
      (plt (pconst 0)
        (((pfst eid unaryUnit).prodMk (psnd eid unaryUnit)).comp
          computableInPolyTime_extractNatBits |>.comp (computableInPolyTime_length eid)))
  have hwLen : ComputableInPolyTime eid unaryUnit (fun w : List Bool ↦ w.length) :=
    computableInPolyTime_length eid
  have hL : ComputableInPolyTime eid unaryUnit
      (fun w ↦ (2 * w.length + 2) * (natListLengthUnary w * natListLengthUnary w) + 1) :=
    padd (pmul (padd (pmul (pconst 2) hwLen) (pconst 2)) (pmul hn hn)) (pconst 1)
  have hM : ComputableInPolyTime eid unaryUnit
      (fun w ↦ natListLengthUnary w +
        ((2 * w.length + 2) * (natListLengthUnary w * natListLengthUnary w) + 1)) :=
    padd hn hL
  have hN : ComputableInPolyTime eid unaryUnit
      (fun w ↦ 2 * natListLengthUnary w +
        ((2 * w.length + 2) * (natListLengthUnary w * natListLengthUnary w) + 1)) :=
    padd (pmul (pconst 2) hn) hL
  have hbBits : ComputableInPolyTime eid eid (fun w ↦ khachiyanBaseBits w (natListLengthUnary w)) :=
    (hw.prodMk hn).comp computableInPolyTime_khachiyanBaseBits
  have hsOff : ComputableInPolyTime eid eid
      (fun w ↦
        khachiyanSOffBits (khachiyanBaseBits w (natListLengthUnary w)) (natListLengthUnary w)) :=
    (hbBits.prodMk hn).comp computableInPolyTime_khachiyanSOffBits
  have hhdr : ComputableInPolyTime eid eid
      (fun w ↦
        encodeBinaryNatChunk (encodeNatUnary (natListLengthUnary w +
          ((2 * w.length + 2) * (natListLengthUnary w * natListLengthUnary w) + 1))) ++
        encodeBinaryNatChunk (encodeNatUnary (2 * natListLengthUnary w +
          ((2 * w.length + 2) * (natListLengthUnary w * natListLengthUnary w) + 1))) ++
        encodeBinaryNatChunk (encodeNatUnary (natListLengthUnary w))) :=
    papp
      (papp
        ((hM.comp computableInPolyTime_encodeNatUnary).comp
          computableInPolyTime_encodeBinaryNatChunk)
        ((hN.comp computableInPolyTime_encodeNatUnary).comp
          computableInPolyTime_encodeBinaryNatChunk))
      ((hn.comp computableInPolyTime_encodeNatUnary).comp
        computableInPolyTime_encodeBinaryNatChunk)
  let encCtx := encodeProdList
    (encodeProdList
      (encodeProdList
        (encodeProdList eid eid) eid) unaryUnit) unaryUnit
  let encPair := encodeProdList encCtx unaryUnit
  have hbodyCtx : ComputableInPolyTime (encodeProdList encPair unaryUnit) eid
      (fun q ↦
        khachiyanEntryChunks q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.2) :=
    (((pfst encPair unaryUnit).comp (pfst encCtx unaryUnit)).prodMk (psnd encPair unaryUnit)).comp
      computableInPolyTime_khachiyanEntryChunks
  have hctx : ComputableInPolyTime eid encPair
      (fun w ↦
        (((((w, khachiyanBaseBits w (natListLengthUnary w)),
            khachiyanSOffBits (khachiyanBaseBits w (natListLengthUnary w)) (natListLengthUnary w)),
          natListLengthUnary w),
          2 * natListLengthUnary w +
            ((2 * w.length + 2) * (natListLengthUnary w * natListLengthUnary w) + 1)),
        (natListLengthUnary w +
          ((2 * w.length + 2) * (natListLengthUnary w * natListLengthUnary w) + 1)) *
        (2 * natListLengthUnary w +
          ((2 * w.length + 2) * (natListLengthUnary w * natListLengthUnary w) + 1)))) :=
    ((((hw.prodMk hbBits).prodMk hsOff).prodMk hn).prodMk hN).prodMk (pmul hM hN)
  have hbody : ComputableInPolyTime eid eid
      (fun w ↦
        (List.range ((natListLengthUnary w +
            ((2 * w.length + 2) * (natListLengthUnary w * natListLengthUnary w) + 1)) *
          (2 * natListLengthUnary w +
            ((2 * w.length + 2) * (natListLengthUnary w * natListLengthUnary w) + 1)))).flatMap
          fun idx ↦ khachiyanEntryChunks w
            (khachiyanBaseBits w (natListLengthUnary w))
            (khachiyanSOffBits (khachiyanBaseBits w (natListLengthUnary w)) (natListLengthUnary w))
            (natListLengthUnary w)
            (2 * natListLengthUnary w +
              ((2 * w.length + 2) * (natListLengthUnary w * natListLengthUnary w) + 1))
            idx) :=
    (hctx.comp ((psnd encCtx unaryUnit).build_flatMap_bool hbodyCtx)).of_eq fun w ↦ by
      dsimp only [Function.comp_def, eid, id_eq]
  exact (ComputableInPolyTime.ite ((ple (pconst 2) hn).and hallPos)
    (papp hhdr hbody) (pconst (encodeSparkInstance noSparkInstance))).of_eq fun w ↦ by
      dsimp only [partitionToSparkBits, Function.comp_def, eid, id_eq]

/-- `partitionToSpark` is computable in deterministic polynomial time from `encodeBinaryNatList`
to `encodeSparkInstance`. -/
theorem computableInPolyTime_partitionToSpark :
    ComputableInPolyTime encodeBinaryNatList encodeSparkInstance partitionToSpark :=
  computableInPolyTime_partitionToSparkBits.reencode fun ds ↦
    (partitionToSparkBits_encodeBinaryNatList ds).symm

/-! ### Section 3: Main Complexity Theorems (`Problem 3` and `Theorem 4`) -/

/-- Polynomial-time Karp reduction `posPartitionLanguage ≤_m^p boundedSparkLanguage p` for every
polynomial `p : Polynomial ℕ` satisfying `∀ x, x ≤ p.eval x` (such as `Polynomial.X`). -/
theorem polyTimeManyOneReducible_posPartition_boundedSpark {p : Polynomial ℕ}
    (hp : ∀ x, x ≤ p.eval x) :
    PolyTimeManyOneReducible encodeBinaryNatList encodeSparkInstance
      posPartitionLanguage (boundedSparkLanguage p) :=
  polyTimeManyOneReducible_iff.mpr
    ⟨partitionToSpark, computableInPolyTime_partitionToSpark,
     fun ds ↦ (partitionToSpark_mem_boundedSparkLanguage_iff hp ds).symm⟩

/-- Polynomial-time Karp reduction `threeSATLanguage ≤_m^p boundedSparkLanguage p` for every
polynomial `p : Polynomial ℕ` satisfying `∀ x, x ≤ p.eval x` (such as `Polynomial.X`). -/
theorem polyTimeManyOneReducible_threeSAT_boundedSpark {p : Polynomial ℕ}
    (hp : ∀ x, x ≤ p.eval x) :
    PolyTimeManyOneReducible encodeThreeSAT encodeSparkInstance
      threeSATLanguage (boundedSparkLanguage p) :=
  polyTimeManyOneReducible_threeSAT_posPartition.trans
    (polyTimeManyOneReducible_posPartition_boundedSpark hp)

/-- **$\mathrm{NP}$-Hardness of Bounded-Entry Spark** (`Problem 3`):
for every polynomial `p : Polynomial ℕ` satisfying `∀ x, x ≤ p.eval x`, `boundedSparkLanguage p`
is unconditionally $\mathrm{NP}$-hard under `encodeSparkInstance`. -/
theorem boundedSparkLanguage_isNPHard {p : Polynomial ℕ} (hp : ∀ x, x ≤ p.eval x) :
    IsNPHard encodeSparkInstance (boundedSparkLanguage p) :=
  IsNPHard.of_threeSAT_reducible (polyTimeManyOneReducible_threeSAT_boundedSpark hp)

/-- **$\mathrm{NP}$-Hardness of Integer Matrix Spark** (`Problem 3`):
`sparkLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeSparkInstance`. -/
theorem sparkLanguage_isNPHard :
    IsNPHard encodeSparkInstance sparkLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_posPartition.trans
      (polyTimeManyOneReducible_iff.mpr
        ⟨partitionToSpark, computableInPolyTime_partitionToSpark,
         fun ds ↦ (partitionToSpark_mem_sparkLanguage_iff ds).symm⟩))

/-- **Main Theorem (`Theorem 4`)**:
the complement of the Restricted Isometry Property certification language `(ripLanguage)ᶜ`
(`Problem 2`) is unconditionally $\mathrm{NP}$-hard under `encodeRIPInstance`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem ripLanguage_compl_isNPHard :
    IsNPHard encodeRIPInstance (ripLanguage)ᶜ :=
  isNPHard_ripCompl_of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_boundedSpark
      (p := Polynomial.X) (fun x ↦ by simp))

/-- Concrete non-vacuity separation witness for `boundedSparkLanguage Polynomial.X` and
`(ripLanguage)ᶜ`: both languages contain genuine yes- and no-instances, separating them from `∅`
and `Set.univ`. -/
theorem boundedSpark_rip_witness_separation :
    (yesSparkInstance ∈ boundedSparkLanguage Polynomial.X ∧
      noSparkInstance ∉ boundedSparkLanguage Polynomial.X) ∧
    (sparkToRIP Polynomial.X yesSparkInstance ∈ (ripLanguage)ᶜ ∧
      sparkToRIP Polynomial.X noSparkInstance ∉ (ripLanguage)ᶜ) :=
  ⟨⟨yesSparkInstance_mem_boundedSparkLanguage Polynomial.X,
    noSparkInstance_not_mem_boundedSparkLanguage Polynomial.X⟩,
   ⟨(sparkToRIP_mem_iff Polynomial.X yesSparkInstance).mp
      (yesSparkInstance_mem_boundedSparkLanguage Polynomial.X),
    fun h ↦ noSparkInstance_not_mem_boundedSparkLanguage Polynomial.X
      ((sparkToRIP_mem_iff Polynomial.X noSparkInstance).mpr h)⟩⟩

end Papers.arxiv_1204_1580
