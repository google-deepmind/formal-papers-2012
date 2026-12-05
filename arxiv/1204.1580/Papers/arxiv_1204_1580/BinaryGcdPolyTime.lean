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

public import Papers.arxiv_1204_1580.BinaryListPolyTime

/-!
# Polynomial-Time Binary Comparison, Subtraction, Coprimality, and Chunk Encoding

Internal `FinTM2` polynomial-time primitives over `Computability.encodeBinaryNat` (`Nat.bits`)
used by `PolyTimeReduction.lean` and `SparkHardness.lean`:

- `encodeBinaryNatChunk`: prefix-free encoding of a single binary natural number for
  `encodeBinaryNatList`.
- `ltBits`: strict order comparison `<` on binary natural numbers.
- `subBits`: schoolbook ripple-borrow subtraction on binary natural numbers.
- `coprimeBits`: Stein's binary GCD coprimality test `Nat.Coprime` on binary natural numbers.

## Main declarations

- `Papers.arxiv_1204_1580.encodeBinaryNatChunk`,
  `Papers.arxiv_1204_1580.computableInPolyTime_encodeBinaryNatChunk`
- `Papers.arxiv_1204_1580.ltBits`, `Papers.arxiv_1204_1580.computableInPolyTime_ltBits`
- `Papers.arxiv_1204_1580.subBits`, `Papers.arxiv_1204_1580.computableInPolyTime_subBits`
- `Papers.arxiv_1204_1580.coprimeBits`,
  `Papers.arxiv_1204_1580.computableInPolyTime_coprimeBits`

## Source correspondence

- Supporting polynomial-time binary rational arithmetic for Section 3 of
  `rip_np_hard.tex`.
-/

@[expose] public section

namespace Papers.arxiv_1204_1580

open Computability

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
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pcons {f : α → Bool} {g : α → List Bool} (hf : ComputableInPolyTime ea encodeBool f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x :: g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_cons

end PolyCombinators

/-! ### Section 1: Prefix-Free Single-Element Chunk Encoding -/

/-- Prefix-free chunk encoding of a single binary natural number `bs : List Bool` inside
`encodeBinaryNatList`. -/
def encodeBinaryNatChunk (bs : List Bool) : List Bool :=
  (bs.flatMap fun b ↦ [true, b]) ++ [false, false]

/-- Definitional unfolding of `encodeBinaryNatChunk`. -/
lemma encodeBinaryNatChunk_def (bs : List Bool) :
    encodeBinaryNatChunk bs = (bs.flatMap fun b ↦ [true, b]) ++ [false, false] := rfl

lemma encodeBinaryNatChunk_encodeBinaryNat (n : ℕ) :
    encodeBinaryNatChunk (encodeBinaryNat n) = encodeBinaryNatList [n] := by
  simp [encodeBinaryNatChunk, encodeBinaryNatList_cons, encodeBinaryNatList_nil]

lemma flatMap_encodeBinaryNatChunk_eq (bss : List (List Bool)) :
    bss.flatMap encodeBinaryNatChunk =
      (bss.flatMap fun bs ↦ (bs.flatMap fun b ↦ [true, b]) ++ [false, false]) := rfl

lemma encodeBinaryNatList_eq_flatMap_chunk (ds : List ℕ) :
    encodeBinaryNatList ds = ds.flatMap (fun n ↦ encodeBinaryNatChunk (encodeBinaryNat n)) := by
  induction ds with
  | nil => simp [encodeBinaryNatList_nil]
  | cons d ds ih =>
    rw [encodeBinaryNatList_cons, List.flatMap_cons, ih, encodeBinaryNatChunk, List.append_assoc]

/-- `encodeBinaryNatChunk` is computable in polynomial time. -/
theorem computableInPolyTime_encodeBinaryNatChunk :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      encodeBinaryNatChunk := by
  let eid : List Bool → List Bool := id
  have hfm := (computableInPolyTime_length eid).build_flatMap_bool
    (pcons (pconst true)
      (pcons
        (((pfst eid unaryUnit).prodMk (psnd eid unaryUnit)).comp computableInPolyTime_list_getD)
        (pconst [])))
  have heq_fm : ∀ bs : List Bool,
      (List.range bs.length).flatMap (fun i ↦ [true, bs.getD i false]) =
        bs.flatMap (fun b ↦ [true, b]) := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        List.flatMap_cons]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [ih]
  exact (papp hfm (pconst [false, false])).of_eq fun bs ↦ by
    dsimp only [encodeBinaryNatChunk, Function.comp_def, eid, id_eq]
    rw [heq_fm bs]

/-! ### Section 2: Strict Order Comparison `ltBits` -/

/-- Strict less-than comparison `bitsToNat a < bitsToNat b` on little-endian bit lists. -/
def ltBits (a b : List Bool) : Bool :=
  let na := normalizeBits a
  let nb := normalizeBits b
  if na.length < nb.length then true
  else if nb.length < na.length then false
  else
    let step : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun p ↦
      let ai := p.1.1.1.getD p.1.2 false
      let bi := p.1.1.2.getD p.1.2 false
      if ai == bi then p.2 else [!ai && bi]
    (iterUnary step (fun _ ↦ [false]) (na, nb) na.length).headD false

private lemma bitsToNat_lt_two_pow_length (bs : List Bool) :
    bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [bitsToNat_cons, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

private lemma two_pow_pred_le_bitsToNat_of_normalized {bs : List Bool}
    (hnorm : normalizeBits bs = bs) (hne : bs ≠ []) :
    2 ^ (bs.length - 1) ≤ bitsToNat bs := by
  have hne0 : bitsToNat bs ≠ 0 := by
    intro h0
    have heq : bs = encodeBinaryNat (bitsToNat bs) :=
      hnorm.symm.trans (encodeBinaryNat_bitsToNat bs).symm
    rw [h0, encodeBinaryNat_def, Nat.zero_bits] at heq
    exact hne heq
  have hlast : bs.getLast hne = true := by
    have heq : encodeBinaryNat (bitsToNat bs) = bs := (encodeBinaryNat_bitsToNat bs).trans hnorm
    have hgl := encodeBinaryNat_getLast hne0
    rw [List.getLast_eq_getElem] at hgl ⊢
    simp only [heq] at hgl
    exact hgl
  have hsplit : bs = bs.dropLast ++ [true] := by
    conv_lhs => rw [← List.dropLast_append_getLast hne, hlast]
  rw [hsplit, bitsToNat_append, List.length_append, List.length_singleton]
  simp only [bitsToNat_cons, bitsToNat_nil, ↓reduceIte, mul_zero, add_zero, Nat.add_sub_cancel]
  have : 1 ≤ 2 ^ bs.dropLast.length := Nat.one_le_two_pow
  omega

theorem ltBits_spec (a b : List Bool) :
    ltBits a b = decide (bitsToNat a < bitsToNat b) := by
  let na := normalizeBits a
  let nb := normalizeBits b
  have ha : bitsToNat na = bitsToNat a := bitsToNat_normalizeBits a
  have hb : bitsToNat nb = bitsToNat b := bitsToNat_normalizeBits b
  have hna_norm : normalizeBits na = na := normalizeBits_normalizeBits a
  have hnb_norm : normalizeBits nb = nb := normalizeBits_normalizeBits b
  dsimp only [ltBits]
  change (if na.length < nb.length then true
    else if nb.length < na.length then false
    else _) = decide (bitsToNat a < bitsToNat b)
  rw [← ha, ← hb]
  by_cases hlt1 : na.length < nb.length
  · rw [ite_eq_left hlt1]
    have hnb_ne : nb ≠ [] := by intro h; simp [h] at hlt1
    have h1 : bitsToNat na < 2 ^ na.length := bitsToNat_lt_two_pow_length na
    have h2 : 2 ^ na.length ≤ 2 ^ (nb.length - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ (nb.length - 1) ≤ bitsToNat nb :=
      two_pow_pred_le_bitsToNat_of_normalized hnb_norm hnb_ne
    exact (decide_eq_true (by omega)).symm
  · rw [ite_eq_right hlt1]
    by_cases hlt2 : nb.length < na.length
    · rw [ite_eq_left hlt2]
      have hna_ne : na ≠ [] := by intro h; simp [h] at hlt2
      have h1 : bitsToNat nb < 2 ^ nb.length := bitsToNat_lt_two_pow_length nb
      have h2 : 2 ^ nb.length ≤ 2 ^ (na.length - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 2 ^ (na.length - 1) ≤ bitsToNat na :=
        two_pow_pred_le_bitsToNat_of_normalized hna_norm hna_ne
      exact (decide_eq_false (by omega)).symm
    · rw [ite_eq_right hlt2]
      have hlen_eq : na.length = nb.length := by omega
      let step : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun p ↦
        let ai := p.1.1.1.getD p.1.2 false
        let bi := p.1.1.2.getD p.1.2 false
        if ai == bi then p.2 else [!ai && bi]
      have hinv : ∀ k ≤ na.length,
          iterUnary step (fun _ ↦ [false]) (na, nb) k =
            [decide (bitsToNat (na.take k) < bitsToNat (nb.take k))] := by
        intro k hk
        induction k with
        | zero => simp [iterUnary_zero]
        | succ k ih =>
          rw [iterUnary_succ, ih (by omega)]
          dsimp only [step]
          have htake_a : na.take (k + 1) = na.take k ++ [na.getD k false] := by
            rw [List.take_succ_eq_append_getElem (by omega), List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega)]
            rfl
          have htake_b : nb.take (k + 1) = nb.take k ++ [nb.getD k false] := by
            rw [List.take_succ_eq_append_getElem (by omega), List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega)]
            rfl
          rw [htake_a, htake_b, bitsToNat_append, bitsToNat_append]
          simp only [List.length_take_of_le (by omega : k ≤ na.length),
            List.length_take_of_le (by omega : k ≤ nb.length),
            bitsToNat_cons, bitsToNat_nil]
          have hlt_a : bitsToNat (na.take k) < 2 ^ k := by
            simpa [List.length_take_of_le (by omega : k ≤ na.length)] using
              bitsToNat_lt_two_pow_length (na.take k)
          have hlt_b : bitsToNat (nb.take k) < 2 ^ k := by
            simpa [List.length_take_of_le (by omega : k ≤ nb.length)] using
              bitsToNat_lt_two_pow_length (nb.take k)
          cases na.getD k false <;> cases nb.getD k false <;> simp <;> omega
      rw [hinv na.length le_rfl, List.take_of_length_le le_rfl,
        List.take_of_length_le (by omega : nb.length ≤ na.length)]
      rfl

/-- `ltBits` is computable in polynomial time. -/
theorem computableInPolyTime_ltBits :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (fun p ↦ ltBits p.1 p.2) := by
  let eid : List Bool → List Bool := id
  let enc0 := encodeProdList eid eid
  let enc1 := encodeProdList (encodeProdList enc0 unaryUnit) eid
  have hna : ComputableInPolyTime enc0 eid (fun p ↦ normalizeBits p.1) :=
    (pfst eid eid).comp computableInPolyTime_normalizeBits
  have hnb : ComputableInPolyTime enc0 eid (fun p ↦ normalizeBits p.2) :=
    (psnd eid eid).comp computableInPolyTime_normalizeBits
  have hnalen : ComputableInPolyTime enc0 unaryUnit (fun p ↦ (normalizeBits p.1).length) :=
    hna.comp (computableInPolyTime_length eid)
  have hnblen : ComputableInPolyTime enc0 unaryUnit (fun p ↦ (normalizeBits p.2).length) :=
    hnb.comp (computableInPolyTime_length eid)
  let step : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun p ↦
    let ai := p.1.1.1.getD p.1.2 false
    let bi := p.1.1.2.getD p.1.2 false
    if ai == bi then p.2 else [!ai && bi]
  have hq11 : ComputableInPolyTime enc1 enc0 (fun q ↦ q.1.1) :=
    (pfst (encodeProdList enc0 unaryUnit) eid).comp (pfst enc0 unaryUnit)
  have hq12 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.2) :=
    (pfst (encodeProdList enc0 unaryUnit) eid).comp (psnd enc0 unaryUnit)
  have hq2 : ComputableInPolyTime enc1 eid (fun q ↦ q.2) :=
    psnd (encodeProdList enc0 unaryUnit) eid
  have hai : ComputableInPolyTime enc1 encodeBool (fun q ↦ q.1.1.1.getD q.1.2 false) :=
    ((hq11.comp (pfst eid eid)).prodMk hq12).comp computableInPolyTime_list_getD
  have hbi : ComputableInPolyTime enc1 encodeBool (fun q ↦ q.1.1.2.getD q.1.2 false) :=
    ((hq11.comp (psnd eid eid)).prodMk hq12).comp computableInPolyTime_list_getD
  have heq_b : ComputableInPolyTime enc1 encodeBool
      (fun q ↦ (q.1.1.1.getD q.1.2 false) == (q.1.1.2.getD q.1.2 false)) :=
    ((hai.and hbi).or (hai.not.and hbi.not)).of_eq fun q ↦ by
      cases q.1.1.1.getD q.1.2 false <;> cases q.1.1.2.getD q.1.2 false <;> rfl
  have hstep : ComputableInPolyTime enc1 eid step :=
    (ComputableInPolyTime.ite heq_b hq2
      ((hai.not.and hbi).comp computableInPolyTime_list_encodeBool_to_list)).of_eq fun q ↦ by
        dsimp only [step, Function.comp_def]
  have hiter := ((pfst eid eid).comp (computableInPolyTime_length eid)).iterate_unary
    (pconst [false]) hstep (Polynomial.C 1) fun p j _ ↦ by
      have hlen1 : ∀ m, (iterUnary step (fun _ ↦ [false]) p m).length = 1 := by
        intro m
        induction m with
        | zero => simp [iterUnary_zero]
        | succ m ihm =>
          rw [iterUnary_succ]
          change (step ((p, m), iterUnary step (fun _ ↦ [false]) p m)).length = 1
          dsimp only [step]
          split_ifs
          · exact ihm
          · rfl
      rw [hlen1 j]
      simp
  have hcmp := ((hna.prodMk hnb).comp (hiter.comp computableInPolyTime_list_headD))
  exact (ComputableInPolyTime.ite (plt hnalen hnblen) (pconst true)
    (ComputableInPolyTime.ite (plt hnblen hnalen) (pconst false) hcmp)).of_eq fun p ↦ by
      dsimp only [ltBits, step, Function.comp_def, eid]
      simp only [decide_eq_true_eq, id_eq]

/-! ### Section 3: Schoolbook Binary Subtraction `subBits` -/

/-- One ripple-borrow subtraction step on `(borrow :: diff_bits_so_far)`. -/
def subStep : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun p ↦
  let borrow := p.2.headD false
  let ai := p.1.1.1.getD p.1.2 false
  let bi := p.1.1.2.getD p.1.2 false
  let diff := ai ^^ bi ^^ borrow
  let borrow' := (!ai && (bi || borrow)) || (bi && borrow)
  borrow' :: diff :: p.2.tail

/-- Ripple-borrow schoolbook subtraction returning `normalizeBits` of `bitsToNat a - bitsToNat b`
whenever `bitsToNat b ≤ bitsToNat a` and `b.length ≤ a.length`. -/
def subBits (a b : List Bool) : List Bool :=
  normalizeBits (iterUnary subStep (fun _ ↦ [false]) (a, b) a.length).tail.reverse

/-- Definitional unfolding of `subBits`. -/
lemma subBits_def (a b : List Bool) :
    subBits a b =
      normalizeBits (iterUnary subStep (fun _ ↦ [false]) (a, b) a.length).tail.reverse := rfl

theorem bitsToNat_subBits {a b : List Bool} (hlen : b.length ≤ a.length)
    (hle : bitsToNat b ≤ bitsToNat a) :
    bitsToNat (subBits a b) = bitsToNat a - bitsToNat b := by
  have hlen_full : ∀ m, (iterUnary subStep (fun _ ↦ [false]) (a, b) m).length = m + 1 := by
    intro m
    induction m with
    | zero => simp [iterUnary_zero]
    | succ m ihm =>
      rw [iterUnary_succ]
      have hpos : 1 ≤ (iterUnary subStep (fun _ ↦ [false]) (a, b) m).length := by
        cases m with
        | zero => simp [iterUnary_zero]
        | succ k => rw [iterUnary_succ]; dsimp only [subStep]; simp
      have h1 : (subStep (((a, b), m), iterUnary subStep (fun _ ↦ [false]) (a, b) m)).length =
          (iterUnary subStep (fun _ ↦ [false]) (a, b) m).length + 1 := by
        have hcons : ∀ (x y : Bool) (xs : List Bool),
            (x :: y :: xs.tail).length = xs.length - 1 + 2 := by
          intro x y xs; simp
        change (_ :: _ :: (iterUnary subStep (fun _ ↦ [false]) (a, b) m).tail).length = _
        rw [hcons]
        omega
      exact h1.trans (congrArg (· + 1) ihm)
  have hinv : ∀ k ≤ a.length,
      let st := iterUnary subStep (fun _ ↦ [false]) (a, b) k
      bitsToNat st.tail.reverse + bitsToNat (b.take k) =
        bitsToNat (a.take k) + 2 ^ k * (if st.headD false then 1 else 0) := by
    intro k hk
    induction k with
    | zero => simp [iterUnary_zero]
    | succ k ih =>
      have ihk := ih (by omega)
      rw [iterUnary_succ]
      set st := iterUnary subStep (fun _ ↦ [false]) (a, b) k
      have htake_a : a.take (k + 1) = a.take k ++ [a.getD k false] := by
        rw [List.take_succ_eq_append_getElem (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega)]
        rfl
      have htake_b : bitsToNat (b.take (k + 1)) = bitsToNat (b.take k ++ [b.getD k false]) := by
        by_cases hkb : k < b.length
        · have heq : b.take (k + 1) = b.take k ++ [b.getD k false] := by
            rw [List.take_succ_eq_append_getElem hkb, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hkb]
            rfl
          rw [heq]
        · have hb0 : b.getD k false = false := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
            rfl
          rw [hb0, List.take_of_length_le (by omega : b.length ≤ k + 1),
            List.take_of_length_le (by omega : b.length ≤ k), bitsToNat_append]
          simp
      have hlen_st : st.tail.length = k := by
        have h := hlen_full k
        dsimp only [st]
        simp only [List.length_tail]
        omega
      have htail_step :
          bitsToNat (subStep (((a, b), k), st)).tail.reverse =
            bitsToNat st.tail.reverse +
              2 ^ k * (if (a.getD k false ^^ b.getD k false ^^ st.headD false) then 1 else 0) := by
        dsimp only [subStep]
        simp only [List.tail_cons, List.reverse_cons, bitsToNat_append,
          List.length_reverse, bitsToNat_cons, bitsToNat_nil, hlen_st]
        cases a.getD k false <;> cases b.getD k false <;> cases st.headD false <;> simp
      change bitsToNat (subStep (((a, b), k), st)).tail.reverse + bitsToNat (b.take (k + 1)) =
        bitsToNat (a.take (k + 1)) +
          2 ^ (k + 1) * (if (subStep (((a, b), k), st)).headD false then 1 else 0)
      have hhead_step :
          (subStep (((a, b), k), st)).headD false =
            ((!a.getD k false && (b.getD k false || st.headD false)) ||
              (b.getD k false && st.headD false)) := rfl
      rw [htail_step, hhead_step, htake_a, htake_b, bitsToNat_append, bitsToNat_append,
        List.length_take_of_le (by omega : k ≤ a.length), pow_succ']
      simp only [bitsToNat_cons, bitsToNat_nil]
      change bitsToNat st.tail.reverse + bitsToNat (b.take k) =
        bitsToNat (a.take k) + 2 ^ k * (if st.headD false then 1 else 0) at ihk
      simp only [List.getD_eq_getElem?_getD]
      by_cases hkb : k < b.length
      · have hlen_tk : (b.take k).length = k := List.length_take_of_le (le_of_lt hkb)
        rw [hlen_tk]
        cases hst : st.headD false <;> cases ha : a[k]?.getD false <;>
          cases hb : b[k]?.getD false
        all_goals
          simp only [hst, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
            Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or, Bool.false_eq_true,
            ↓reduceIte, mul_zero, mul_one, add_zero] at ihk ⊢
          omega
      · have hb : b[k]?.getD false = false := by
          rw [List.getElem?_eq_none (by omega)]; rfl
        rw [hb]
        cases hst : st.headD false <;> cases ha : a[k]?.getD false
        all_goals
          simp only [hst, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
            Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or, Bool.false_eq_true,
            ↓reduceIte, mul_zero, mul_one, add_zero] at ihk ⊢
          omega
  have hfinal := hinv a.length le_rfl
  rw [List.take_of_length_le le_rfl, List.take_of_length_le hlen] at hfinal
  dsimp only at hfinal
  have hno_borrow : (iterUnary subStep (fun _ ↦ [false]) (a, b) a.length).headD false = false := by
    by_contra hne
    have htrue : (iterUnary subStep (fun _ ↦ [false]) (a, b) a.length).headD false = true := by
      cases h : (iterUnary subStep (fun _ ↦ [false]) (a, b) a.length).headD false <;> simp_all
    rw [htrue] at hfinal
    simp only [↓reduceIte, mul_one] at hfinal
    have hlt := bitsToNat_lt_two_pow_length a
    have hlen_rev : (iterUnary subStep (fun _ ↦ [false]) (a, b) a.length).tail.reverse.length =
        a.length := by
      simp only [List.length_reverse, List.length_tail, hlen_full a.length]
      omega
    have hlt_st :
        bitsToNat (iterUnary subStep (fun _ ↦ [false]) (a, b) a.length).tail.reverse <
          2 ^ a.length := by
      simpa [hlen_rev] using bitsToNat_lt_two_pow_length
        (iterUnary subStep (fun _ ↦ [false]) (a, b) a.length).tail.reverse
    omega
  rw [hno_borrow] at hfinal
  simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at hfinal
  change bitsToNat
    (normalizeBits (iterUnary subStep (fun _ ↦ [false]) (a, b) a.length).tail.reverse) =
    bitsToNat a - bitsToNat b
  rw [bitsToNat_normalizeBits]
  omega

/-- `subBits` is computable in polynomial time. -/
theorem computableInPolyTime_subBits :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ subBits p.1 p.2) := by
  let eid : List Bool → List Bool := id
  let enc0 := encodeProdList eid eid
  let enc1 := encodeProdList (encodeProdList enc0 unaryUnit) eid
  have hq11 : ComputableInPolyTime enc1 enc0 (fun q ↦ q.1.1) :=
    (pfst (encodeProdList enc0 unaryUnit) eid).comp (pfst enc0 unaryUnit)
  have hq12 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.2) :=
    (pfst (encodeProdList enc0 unaryUnit) eid).comp (psnd enc0 unaryUnit)
  have hq2 : ComputableInPolyTime enc1 eid (fun q ↦ q.2) :=
    psnd (encodeProdList enc0 unaryUnit) eid
  have hbrw := hq2.comp computableInPolyTime_list_headD
  have hai : ComputableInPolyTime enc1 encodeBool (fun q ↦ q.1.1.1.getD q.1.2 false) :=
    ((hq11.comp (pfst eid eid)).prodMk hq12).comp computableInPolyTime_list_getD
  have hbi : ComputableInPolyTime enc1 encodeBool (fun q ↦ q.1.1.2.getD q.1.2 false) :=
    ((hq11.comp (psnd eid eid)).prodMk hq12).comp computableInPolyTime_list_getD
  have hxor_ab : ComputableInPolyTime enc1 encodeBool
      (fun q ↦ (q.1.1.1.getD q.1.2 false) ^^ (q.1.1.2.getD q.1.2 false)) :=
    ((hai.and hbi.not).or (hai.not.and hbi)).of_eq fun q ↦ by
      cases q.1.1.1.getD q.1.2 false <;> cases q.1.1.2.getD q.1.2 false <;> rfl
  have hdiff : ComputableInPolyTime enc1 encodeBool
      (fun q ↦ (q.1.1.1.getD q.1.2 false) ^^ (q.1.1.2.getD q.1.2 false) ^^ q.2.headD false) :=
    ((hxor_ab.and hbrw.not).or (hxor_ab.not.and hbrw)).of_eq fun q ↦ by
      dsimp only [Function.comp_def]
      cases q.1.1.1.getD q.1.2 false <;> cases q.1.1.2.getD q.1.2 false <;>
        cases q.2.headD false <;> rfl
  have hbrw' := (hai.not.and (hbi.or hbrw)).or (hbi.and hbrw)
  have hstep : ComputableInPolyTime enc1 eid subStep :=
    (pcons hbrw' (pcons hdiff (hq2.comp computableInPolyTime_list_tail))).of_eq fun q ↦ rfl
  have hiter := ((pfst eid eid).comp (computableInPolyTime_length eid)).iterate_unary
    (pconst [false]) hstep (Polynomial.X + Polynomial.C 1) fun p j hj ↦ by
      have hlen : ∀ m, (iterUnary subStep (fun _ ↦ [false]) p m).length ≤ m + 1 := by
        intro m
        induction m with
        | zero => simp [iterUnary_zero]
        | succ m ihm =>
          rw [iterUnary_succ]
          have hpos : 1 ≤ (iterUnary subStep (fun _ ↦ [false]) p m).length := by
            cases m with
            | zero => simp [iterUnary_zero]
            | succ k => rw [iterUnary_succ]; dsimp only [subStep]; simp
          have h1 : (subStep ((p, m), iterUnary subStep (fun _ ↦ [false]) p m)).length ≤
              (iterUnary subStep (fun _ ↦ [false]) p m).length + 1 := by
            have hcons : ∀ (x y : Bool) (xs : List Bool),
                (x :: y :: xs.tail).length = xs.length - 1 + 2 := by
              intro x y xs; simp
            change (_ :: _ :: (iterUnary subStep (fun _ ↦ [false]) p m).tail).length ≤ _
            rw [hcons]
            omega
          exact h1.trans (Nat.add_le_add_right ihm 1)
      refine (hlen j).trans ?_
      dsimp only [enc0, eid, id_eq, Function.comp_def] at hj ⊢
      rw [length_encodeProdList]
      simp only [id_eq, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hj ⊢
      omega
  exact (((hiter.comp computableInPolyTime_list_tail).comp computableInPolyTime_list_reverse).comp
    computableInPolyTime_normalizeBits).of_eq fun p ↦ (subBits_def p.1 p.2).symm

/-! ### Section 4: Stein's Binary Coprimality Test `coprimeBits` -/

/-- One step of Stein's binary GCD algorithm on state `st = encodeBinaryNatList [u, v]`,
capped at `2 * (p.1.1.1.length + p.1.1.2.length) + 4` bits. -/
def steinStep : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun p ↦
  let cap := 2 * (p.1.1.1.length + p.1.1.2.length) + 4
  let st := p.2
  let x := extractNatBits st 0
  let y := extractNatBits st 1
  let isOneX := decide (x.length = 1) && x.headD false
  let isOneY := decide (y.length = 1) && y.headD false
  let isEq := decide (x.length = y.length) && !(ltBits x y) && !(ltBits y x)
  let nxt :=
    if isOneX || isOneY || isEq then
      st
    else if !x.headD false then
      encodeBinaryNatChunk x.tail ++ encodeBinaryNatChunk y
    else if !y.headD false then
      encodeBinaryNatChunk x ++ encodeBinaryNatChunk y.tail
    else if ltBits x y then
      encodeBinaryNatChunk x ++ encodeBinaryNatChunk (subBits y x).tail
    else
      encodeBinaryNatChunk (subBits x y).tail ++ encodeBinaryNatChunk y
  if nxt.length ≤ cap then nxt else []

/-- Coprimality test `decide (Nat.Coprime (bitsToNat a) (bitsToNat b))` in polynomial time. -/
def coprimeBits (a b : List Bool) : Bool :=
  let na := normalizeBits a
  let nb := normalizeBits b
  if na.length = 0 then
    decide (nb.length = 1) && nb.headD false
  else if nb.length = 0 then
    decide (na.length = 1) && na.headD false
  else if !na.headD false && !nb.headD false then
    false
  else
    let init := encodeBinaryNatChunk na ++ encodeBinaryNatChunk nb
    let res := iterUnary steinStep (fun _ ↦ init) (na, nb) (na.length + nb.length)
    let rx := extractNatBits res 0
    let ry := extractNatBits res 1
    (decide (rx.length = 1) && rx.headD false) || (decide (ry.length = 1) && ry.headD false)

private lemma encodeBinaryNat_eq_one_iff (n : ℕ) :
    ((decide ((encodeBinaryNat n).length = 1) && (encodeBinaryNat n).headD false) = true) ↔
      n = 1 := by
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hlen, hhd⟩
    cases hbits : encodeBinaryNat n with
    | nil => simp [hbits] at hlen
    | cons b rest =>
      rw [hbits, List.length_cons] at hlen
      obtain rfl : rest = [] := List.length_eq_zero_iff.mp (by omega)
      rw [hbits, List.headD_cons] at hhd
      subst hhd
      have hv := bitsToNat_encodeBinaryNat n
      rw [hbits] at hv
      simpa using hv.symm
  · rintro rfl
    simp [encodeBinaryNat_def, Nat.one_bits]

private lemma encodeBinaryNat_tail_eq {n : ℕ} (hn : 0 < n) :
    (encodeBinaryNat n).tail = encodeBinaryNat (n / 2) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk : k ≠ 0 := by omega
    rw [encodeBinaryNat_def, Nat.bit0_bits k hk, ← encodeBinaryNat_def, List.tail_cons]
    congr 1; omega
  · rw [encodeBinaryNat_def, Nat.bit1_bits k, ← encodeBinaryNat_def, List.tail_cons]
    congr 1; omega

private lemma encodeBinaryNat_headD_eq (n : ℕ) :
    (encodeBinaryNat n).headD false = decide (n % 2 = 1) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hk : k ≠ 0 := by omega
      rw [encodeBinaryNat_def, Nat.bit0_bits k hk]
      simp [Nat.mul_mod_right]
    · rw [encodeBinaryNat_def, Nat.bit1_bits k]
      simp

private lemma encodeBinaryNatList_pair_eq (a b : ℕ) :
    encodeBinaryNatChunk (encodeBinaryNat a) ++ encodeBinaryNatChunk (encodeBinaryNat b) =
      encodeBinaryNatList [a, b] := by
  rw [encodeBinaryNatList_eq_flatMap_chunk]
  simp

private lemma encodeBinaryNat_length_mono {a b : ℕ} (hab : a ≤ b) :
    (encodeBinaryNat a).length ≤ (encodeBinaryNat b).length := by
  by_contra hlt
  have hlt' : (encodeBinaryNat b).length < (encodeBinaryNat a).length := by omega
  have ha0 : a ≠ 0 := by
    intro h
    simp [h, encodeBinaryNat_def, Nat.zero_bits] at hlt'
  have ha_ne : encodeBinaryNat a ≠ [] := encodeBinaryNat_ne_nil ha0
  have hnorm_a : normalizeBits (encodeBinaryNat a) = encodeBinaryNat a := by
    rw [← encodeBinaryNat_bitsToNat (encodeBinaryNat a), bitsToNat_encodeBinaryNat]
  have h1 : bitsToNat (encodeBinaryNat b) < 2 ^ (encodeBinaryNat b).length :=
    bitsToNat_lt_two_pow_length _
  have h2 : 2 ^ (encodeBinaryNat b).length ≤ 2 ^ ((encodeBinaryNat a).length - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2 ^ ((encodeBinaryNat a).length - 1) ≤ bitsToNat (encodeBinaryNat a) :=
    two_pow_pred_le_bitsToNat_of_normalized hnorm_a ha_ne
  rw [bitsToNat_encodeBinaryNat] at h1 h3
  omega

private lemma encodeBinaryNat_length_div2_lt {u : ℕ} (hu : 1 ≤ u) :
    (encodeBinaryNat (u / 2)).length + 1 ≤ (encodeBinaryNat u).length := by
  rcases Nat.even_or_odd' u with ⟨k, rfl | rfl⟩
  · have hk : k ≠ 0 := by omega
    have hdiv : 2 * k / 2 = k := by omega
    simp only [encodeBinaryNat_def, Nat.bit0_bits k hk, List.length_cons, hdiv]
    exact le_rfl
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    simp only [encodeBinaryNat_def, Nat.bit1_bits k, List.length_cons, hdiv]
    exact le_rfl

private lemma coprime_two_mul_left_iff {k v : ℕ} (hv : v % 2 = 1) :
    Nat.Coprime (2 * k) v ↔ Nat.Coprime k v := by
  rw [Nat.coprime_mul_iff_left]
  have h2v : Nat.Coprime 2 v := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd2 : Nat.gcd 2 v ∣ 2 := Nat.gcd_dvd_left 2 v
    have hdvdv : Nat.gcd 2 v ∣ v := Nat.gcd_dvd_right 2 v
    have hle : Nat.gcd 2 v ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    have hpos : 0 < Nat.gcd 2 v := Nat.gcd_pos_of_pos_left v (by decide)
    rcases eq_or_ne (Nat.gcd 2 v) 2 with h2 | hne2
    · rw [h2] at hdvdv; omega
    · omega
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h2v, h⟩⟩

private lemma coprime_sub_self_left_iff {a b : ℕ} (hba : b ≤ a) :
    Nat.Coprime (a - b) b ↔ Nat.Coprime a b := by
  simp only [Nat.coprime_iff_gcd_eq_one]
  suffices hgcd : Nat.gcd (a - b) b = Nat.gcd a b by rw [hgcd]
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have h1 := Nat.dvd_add (Nat.gcd_dvd_left (a - b) b) (Nat.gcd_dvd_right (a - b) b)
    rwa [Nat.sub_add_cancel hba] at h1
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    exact Nat.dvd_sub (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)

private lemma subBits_encodeBinaryNat_tail_eq {a b : ℕ} (hba : b < a) :
    (subBits (encodeBinaryNat a) (encodeBinaryNat b)).tail = encodeBinaryNat ((a - b) / 2) := by
  have hnorm : normalizeBits (subBits (encodeBinaryNat a) (encodeBinaryNat b)) =
      subBits (encodeBinaryNat a) (encodeBinaryNat b) := by
    dsimp only [subBits]
    exact normalizeBits_normalizeBits _
  have hsub : subBits (encodeBinaryNat a) (encodeBinaryNat b) = encodeBinaryNat (a - b) := by
    rw [← hnorm, ← encodeBinaryNat_bitsToNat,
      bitsToNat_subBits (encodeBinaryNat_length_mono (le_of_lt hba))
        (by simp only [bitsToNat_encodeBinaryNat]; omega)]
    simp only [bitsToNat_encodeBinaryNat]
  rw [hsub, encodeBinaryNat_tail_eq (by omega)]

private lemma encodeBinaryNatList_pair_length_le {na nb : List Bool} {u v : ℕ}
    (h : (encodeBinaryNat u).length + (encodeBinaryNat v).length ≤ na.length + nb.length) :
    (encodeBinaryNatList [u, v]).length ≤ 2 * (na.length + nb.length) + 4 := by
  rw [← encodeBinaryNatList_pair_eq]
  dsimp only [encodeBinaryNatChunk]
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
    intro bs; induction bs with | nil => rfl | cons _ _ ih => simp; omega
  simp only [List.length_append, List.length_cons, List.length_nil, hfm]
  omega

private lemma steinStep_invariant (na nb : List Bool) (k u v : ℕ)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hodd : u % 2 = 1 ∨ v % 2 = 1)
    (hle_len : (encodeBinaryNat u).length + (encodeBinaryNat v).length ≤ na.length + nb.length) :
    ∃ u' v' : ℕ,
      steinStep (((na, nb), k), encodeBinaryNatList [u, v]) = encodeBinaryNatList [u', v'] ∧
      1 ≤ u' ∧ 1 ≤ v' ∧ (u' % 2 = 1 ∨ v' % 2 = 1) ∧
      (encodeBinaryNat u').length + (encodeBinaryNat v').length ≤ na.length + nb.length ∧
      (Nat.Coprime u' v' ↔ Nat.Coprime u v) ∧
      ((u' = 1 ∨ v' = 1 ∨ u' = v') ∨
        (¬(u = 1 ∨ v = 1 ∨ u = v) ∧
          (encodeBinaryNat u').length + (encodeBinaryNat v').length + 1 ≤
            (encodeBinaryNat u).length + (encodeBinaryNat v).length)) := by
  have hx : extractNatBits (encodeBinaryNatList [u, v]) 0 = encodeBinaryNat u := by
    simpa using extractNatBits_encodeBinaryNatList [u, v] 0
  have hy : extractNatBits (encodeBinaryNatList [u, v]) 1 = encodeBinaryNat v := by
    simpa using extractNatBits_encodeBinaryNatList [u, v] 1
  have hlt_xy : ltBits (encodeBinaryNat u) (encodeBinaryNat v) = decide (u < v) := by
    rw [ltBits_spec, bitsToNat_encodeBinaryNat, bitsToNat_encodeBinaryNat]
  have hlt_yx : ltBits (encodeBinaryNat v) (encodeBinaryNat u) = decide (v < u) := by
    rw [ltBits_spec, bitsToNat_encodeBinaryNat, bitsToNat_encodeBinaryNat]
  dsimp only [steinStep]
  rw [hx, hy]
  by_cases hbase : u = 1 ∨ v = 1 ∨ u = v
  · have hcond : ((decide ((encodeBinaryNat u).length = 1) && (encodeBinaryNat u).headD false) ||
        (decide ((encodeBinaryNat v).length = 1) && (encodeBinaryNat v).headD false) ||
        (decide ((encodeBinaryNat u).length = (encodeBinaryNat v).length) &&
          !ltBits (encodeBinaryNat u) (encodeBinaryNat v) &&
          !ltBits (encodeBinaryNat v) (encodeBinaryNat u))) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        hlt_xy, hlt_yx, decide_eq_false_iff_not]
      rcases hbase with rfl | rfl | rfl
      · have h1 := (encodeBinaryNat_eq_one_iff 1).mpr rfl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        exact Or.inl (Or.inl h1)
      · have h1 := (encodeBinaryNat_eq_one_iff 1).mpr rfl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        exact Or.inl (Or.inr h1)
      · exact Or.inr ⟨⟨rfl, by omega⟩, by omega⟩
    simp only [hcond, ↓reduceIte, encodeBinaryNatList_pair_length_le hle_len]
    exact ⟨u, v, rfl, hu, hv, hodd, hle_len, Iff.rfl, Or.inl hbase⟩
  · have hu1 : u ≠ 1 := fun h ↦ hbase (Or.inl h)
    have hv1 : v ≠ 1 := fun h ↦ hbase (Or.inr (Or.inl h))
    have huv : u ≠ v := fun h ↦ hbase (Or.inr (Or.inr h))
    have hcond_false :
        ((decide ((encodeBinaryNat u).length = 1) && (encodeBinaryNat u).headD false) ||
          (decide ((encodeBinaryNat v).length = 1) && (encodeBinaryNat v).headD false) ||
          (decide ((encodeBinaryNat u).length = (encodeBinaryNat v).length) &&
            !ltBits (encodeBinaryNat u) (encodeBinaryNat v) &&
            !ltBits (encodeBinaryNat v) (encodeBinaryNat u))) = false := by
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
        Bool.not_eq_false', hlt_xy, hlt_yx, decide_eq_true_eq]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · by_cases h1 : (encodeBinaryNat u).length = 1
        · right; by_contra hhd
          have hhd_t : (encodeBinaryNat u).headD false = true := by
            cases h : (encodeBinaryNat u).headD false <;> simp_all
          have h1' :
              (decide ((encodeBinaryNat u).length = 1) &&
                (encodeBinaryNat u).headD false) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, hhd_t⟩
          exact hu1 ((encodeBinaryNat_eq_one_iff u).mp h1')
        · exact Or.inl h1
      · by_cases h1 : (encodeBinaryNat v).length = 1
        · right; by_contra hhd
          have hhd_t : (encodeBinaryNat v).headD false = true := by
            cases h : (encodeBinaryNat v).headD false <;> simp_all
          have h1' :
              (decide ((encodeBinaryNat v).length = 1) &&
                (encodeBinaryNat v).headD false) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, hhd_t⟩
          exact hv1 ((encodeBinaryNat_eq_one_iff v).mp h1')
        · exact Or.inl h1
      · by_cases hlt1 : u < v
        · exact Or.inl (Or.inr hlt1)
        · exact Or.inr (by omega)
    simp only [hcond_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hu_even : u % 2 = 0
    · have hv_odd : v % 2 = 1 := by omega
      have hhd_u : (!(encodeBinaryNat u).headD false) = true := by
        rw [encodeBinaryNat_headD_eq]; simp [hu_even]
      have hlen_dec := encodeBinaryNat_length_div2_lt hu
      have hcap_le := encodeBinaryNatList_pair_length_le (na := na) (nb := nb)
        (u := u / 2) (v := v) (by omega)
      rw [hhd_u]
      simp only [↓reduceIte, encodeBinaryNat_tail_eq (by omega : 0 < u),
        encodeBinaryNatList_pair_eq, hcap_le]
      have hu2 : u = 2 * (u / 2) := by omega
      have hcop : Nat.Coprime (u / 2) v ↔ Nat.Coprime u v := by
        conv_rhs => rw [hu2]
        exact (coprime_two_mul_left_iff hv_odd).symm
      exact ⟨u / 2, v, rfl, by omega, hv, Or.inr hv_odd, by omega, hcop, Or.inr ⟨hbase, by omega⟩⟩
    · have hu_odd : u % 2 = 1 := by omega
      have hhd_u : (!(encodeBinaryNat u).headD false) = false := by
        rw [encodeBinaryNat_headD_eq]; simp [hu_odd]
      rw [hhd_u]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hv_even : v % 2 = 0
      · have hhd_v : (!(encodeBinaryNat v).headD false) = true := by
          rw [encodeBinaryNat_headD_eq]; simp [hv_even]
        have hlen_dec := encodeBinaryNat_length_div2_lt hv
        have hcap_le := encodeBinaryNatList_pair_length_le (na := na) (nb := nb)
          (u := u) (v := v / 2) (by omega)
        rw [hhd_v]
        simp only [↓reduceIte, encodeBinaryNat_tail_eq (by omega : 0 < v),
          encodeBinaryNatList_pair_eq, hcap_le]
        have hv2 : v = 2 * (v / 2) := by omega
        have hcop : Nat.Coprime u (v / 2) ↔ Nat.Coprime u v := by
          conv_lhs => rw [Nat.coprime_comm]
          conv_rhs => rw [Nat.coprime_comm, hv2]
          exact (coprime_two_mul_left_iff hu_odd).symm
        exact ⟨u, v / 2, rfl, hu, by omega, Or.inl hu_odd, by omega, hcop, Or.inr ⟨hbase, by omega⟩⟩
      · have hv_odd : v % 2 = 1 := by omega
        have hhd_v : (!(encodeBinaryNat v).headD false) = false := by
          rw [encodeBinaryNat_headD_eq]; simp [hv_odd]
        rw [hhd_v]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases huv_lt : u < v
        · have hlen1 := encodeBinaryNat_length_div2_lt (by omega : 1 ≤ v - u)
          have hlen2 := encodeBinaryNat_length_mono (by omega : v - u ≤ v)
          have hcap_le := encodeBinaryNatList_pair_length_le (na := na) (nb := nb)
            (u := u) (v := (v - u) / 2) (by omega)
          rw [hlt_xy]
          simp only [decide_eq_true huv_lt, ↓reduceIte,
            subBits_encodeBinaryNat_tail_eq huv_lt, encodeBinaryNatList_pair_eq, hcap_le]
          have hv_sub : v - u = 2 * ((v - u) / 2) := by omega
          have hcop : Nat.Coprime u ((v - u) / 2) ↔ Nat.Coprime u v := by
            conv_lhs => rw [Nat.coprime_comm]
            conv_rhs => rw [Nat.coprime_comm]
            have h1 : Nat.Coprime ((v - u) / 2) u ↔ Nat.Coprime (v - u) u := by
              conv_rhs => rw [hv_sub]
              exact (coprime_two_mul_left_iff hu_odd).symm
            rw [h1, coprime_sub_self_left_iff (le_of_lt huv_lt)]
          exact ⟨u, (v - u) / 2, rfl, hu, by omega, Or.inl hu_odd, by omega, hcop,
            Or.inr ⟨hbase, by omega⟩⟩
        · have hvu_lt : v < u := by omega
          have hlen1 := encodeBinaryNat_length_div2_lt (by omega : 1 ≤ u - v)
          have hlen2 := encodeBinaryNat_length_mono (by omega : u - v ≤ u)
          have hcap_le := encodeBinaryNatList_pair_length_le (na := na) (nb := nb)
            (u := (u - v) / 2) (v := v) (by omega)
          rw [hlt_xy]
          simp only [decide_eq_false (by omega), Bool.false_eq_true, ↓reduceIte,
            subBits_encodeBinaryNat_tail_eq hvu_lt, encodeBinaryNatList_pair_eq, hcap_le]
          have hu_sub : u - v = 2 * ((u - v) / 2) := by omega
          have hcop : Nat.Coprime ((u - v) / 2) v ↔ Nat.Coprime u v := by
            have h1 : Nat.Coprime ((u - v) / 2) v ↔ Nat.Coprime (u - v) v := by
              conv_rhs => rw [hu_sub]
              exact (coprime_two_mul_left_iff hv_odd).symm
            rw [h1, coprime_sub_self_left_iff (le_of_lt hvu_lt)]
          exact ⟨(u - v) / 2, v, rfl, by omega, hv, Or.inr hv_odd, by omega, hcop,
            Or.inr ⟨hbase, by omega⟩⟩

theorem coprimeBits_spec (a b : List Bool) :
    coprimeBits a b = decide (Nat.Coprime (bitsToNat a) (bitsToNat b)) := by
  let u₀ := bitsToNat a
  let v₀ := bitsToNat b
  have hna_eq : normalizeBits a = encodeBinaryNat u₀ := (encodeBinaryNat_bitsToNat a).symm
  have hnb_eq : normalizeBits b = encodeBinaryNat v₀ := (encodeBinaryNat_bitsToNat b).symm
  dsimp only [coprimeBits]
  change (if (normalizeBits a).length = 0 then _ else if (normalizeBits b).length = 0 then _ else
    if !(normalizeBits a).headD false && !(normalizeBits b).headD false then false else _) =
    decide (Nat.Coprime u₀ v₀)
  rw [hna_eq, hnb_eq]
  rcases eq_or_ne u₀ 0 with hu0 | hu_ne0
  · rw [hu0]
    simp only [encodeBinaryNat_def, Nat.zero_bits, List.length_nil, ↓reduceIte,
      Nat.coprime_zero_left]
    apply Bool.eq_iff_iff.mpr
    simp only [← encodeBinaryNat_def, encodeBinaryNat_eq_one_iff, decide_eq_true_eq]
  · have hlen_u : (encodeBinaryNat u₀).length ≠ 0 := by
      simp [encodeBinaryNat_ne_nil hu_ne0]
    simp only [hlen_u, ↓reduceIte]
    rcases eq_or_ne v₀ 0 with hv0 | hv_ne0
    · rw [hv0]
      simp only [encodeBinaryNat_def, Nat.zero_bits, List.length_nil, ↓reduceIte,
        Nat.coprime_zero_right]
      apply Bool.eq_iff_iff.mpr
      simp only [← encodeBinaryNat_def, encodeBinaryNat_eq_one_iff, decide_eq_true_eq]
    · have hlen_v : (encodeBinaryNat v₀).length ≠ 0 := by
        simp [encodeBinaryNat_ne_nil hv_ne0]
      simp only [hlen_v, ↓reduceIte]
      by_cases hboth_even : u₀ % 2 = 0 ∧ v₀ % 2 = 0
      · have hcond_even :
            (!(encodeBinaryNat u₀).headD false && !(encodeBinaryNat v₀).headD false) = true := by
          rw [encodeBinaryNat_headD_eq, encodeBinaryNat_headD_eq]
          simp [hboth_even.1, hboth_even.2]
        simp only [hcond_even, ↓reduceIte]
        have hnot_cop : ¬ Nat.Coprime u₀ v₀ := by
          intro hcop
          have h2 : 2 ∣ Nat.gcd u₀ v₀ := Nat.dvd_gcd (by omega) (by omega)
          rw [hcop.gcd_eq_one] at h2
          omega
        exact (decide_eq_false hnot_cop).symm
      · have hodd : u₀ % 2 = 1 ∨ v₀ % 2 = 1 := by omega
        have hcond_not_even :
            (!(encodeBinaryNat u₀).headD false && !(encodeBinaryNat v₀).headD false) = false := by
          rw [encodeBinaryNat_headD_eq, encodeBinaryNat_headD_eq]
          rcases hodd with h1 | h2
          · simp [h1]
          · simp [h2]
        simp only [hcond_not_even, Bool.false_eq_true, ↓reduceIte]
        let p0 := (encodeBinaryNat u₀, encodeBinaryNat v₀)
        let init0 := encodeBinaryNatChunk (encodeBinaryNat u₀) ++
          encodeBinaryNatChunk (encodeBinaryNat v₀)
        have hinit_eq : init0 = encodeBinaryNatList [u₀, v₀] := encodeBinaryNatList_pair_eq u₀ v₀
        have hinv : ∀ m, ∃ u v : ℕ,
            iterUnary steinStep (fun _ ↦ init0) p0 m = encodeBinaryNatList [u, v] ∧
            1 ≤ u ∧ 1 ≤ v ∧ (u % 2 = 1 ∨ v % 2 = 1) ∧
            (encodeBinaryNat u).length + (encodeBinaryNat v).length ≤
              (encodeBinaryNat u₀).length + (encodeBinaryNat v₀).length ∧
            (Nat.Coprime u v ↔ Nat.Coprime u₀ v₀) ∧
            ((u = 1 ∨ v = 1 ∨ u = v) ∨
              (encodeBinaryNat u).length + (encodeBinaryNat v).length + m ≤
                (encodeBinaryNat u₀).length + (encodeBinaryNat v₀).length) := by
          intro m
          induction m with
          | zero =>
            exact ⟨u₀, v₀, by rw [iterUnary_zero]; exact hinit_eq, by omega, by omega, hodd,
              le_rfl, Iff.rfl, Or.inr (by omega)⟩
          | succ m ihm =>
            obtain ⟨u, v, hst, hu1, hv1, hodd', hle_len, hcop', hmeas⟩ := ihm
            rw [iterUnary_succ, hst]
            obtain ⟨u', v', hst', hu1', hv1', hodd'', hle_len', hcop'', hstep_meas⟩ :=
              steinStep_invariant (encodeBinaryNat u₀) (encodeBinaryNat v₀) m u v hu1 hv1 hodd'
                hle_len
            refine ⟨u', v', hst', hu1', hv1', hodd'', hle_len', hcop''.trans hcop', ?_⟩
            rcases hstep_meas with hbase | ⟨hnot_base, hdec⟩
            · exact Or.inl hbase
            · rcases hmeas with hbase_old | hle_old
              · exact absurd hbase_old hnot_base
              · exact Or.inr (by omega)
        obtain ⟨uf, vf, hres, huf1, hvf1, _, _, hcopf, hmeasf⟩ :=
          hinv ((encodeBinaryNat u₀).length + (encodeBinaryNat v₀).length)
        have hbasef : uf = 1 ∨ vf = 1 ∨ uf = vf := by
          rcases hmeasf with hb | hle
          · exact hb
          · have h1 : 1 ≤ (encodeBinaryNat uf).length :=
              List.length_pos_iff.mpr (encodeBinaryNat_ne_nil (by omega))
            have h2 : 1 ≤ (encodeBinaryNat vf).length :=
              List.length_pos_iff.mpr (encodeBinaryNat_ne_nil (by omega))
            omega
        rw [hres]
        have hrx : extractNatBits (encodeBinaryNatList [uf, vf]) 0 = encodeBinaryNat uf := by
          simpa using extractNatBits_encodeBinaryNatList [uf, vf] 0
        have hry : extractNatBits (encodeBinaryNatList [uf, vf]) 1 = encodeBinaryNat vf := by
          simpa using extractNatBits_encodeBinaryNatList [uf, vf] 1
        rw [hrx, hry]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, encodeBinaryNat_eq_one_iff, decide_eq_true_eq, ← hcopf]
        rcases hbasef with rfl | rfl | rfl
        · simp
        · simp
        · refine ⟨fun h ↦ by rcases h with rfl | rfl <;> simp, fun hcop ↦ ?_⟩
          rw [Nat.coprime_self] at hcop
          exact Or.inl hcop

/-- `coprimeBits` is computable in polynomial time. -/
theorem computableInPolyTime_coprimeBits :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (fun p ↦ coprimeBits p.1 p.2) := by
  let eid : List Bool → List Bool := id
  let enc0 := encodeProdList eid eid
  let enc1 := encodeProdList (encodeProdList enc0 unaryUnit) eid
  have hna : ComputableInPolyTime enc0 eid (fun p ↦ normalizeBits p.1) :=
    (pfst eid eid).comp computableInPolyTime_normalizeBits
  have hnb : ComputableInPolyTime enc0 eid (fun p ↦ normalizeBits p.2) :=
    (psnd eid eid).comp computableInPolyTime_normalizeBits
  have hnalen : ComputableInPolyTime enc0 unaryUnit (fun p ↦ (normalizeBits p.1).length) :=
    hna.comp (computableInPolyTime_length eid)
  have hnblen : ComputableInPolyTime enc0 unaryUnit (fun p ↦ (normalizeBits p.2).length) :=
    hnb.comp (computableInPolyTime_length eid)
  have hq11 : ComputableInPolyTime enc1 enc0 (fun q ↦ q.1.1) :=
    (pfst (encodeProdList enc0 unaryUnit) eid).comp (pfst enc0 unaryUnit)
  have hq2 : ComputableInPolyTime enc1 eid (fun q ↦ q.2) :=
    psnd (encodeProdList enc0 unaryUnit) eid
  have hcap :
      ComputableInPolyTime enc1 unaryUnit (fun q ↦ 2 * (q.1.1.1.length + q.1.1.2.length) + 4) :=
    (((pconst 2).prodMk
      (padd ((hq11.comp (pfst eid eid)).comp (computableInPolyTime_length eid))
        ((hq11.comp (psnd eid eid)).comp (computableInPolyTime_length eid)))).comp
      computableInPolyTime_mul_unary).prodMk (pconst 4) |>.comp computableInPolyTime_add_unary
  have hx : ComputableInPolyTime enc1 eid (fun q ↦ extractNatBits q.2 0) :=
    (hq2.prodMk (pconst 0)).comp computableInPolyTime_extractNatBits
  have hy : ComputableInPolyTime enc1 eid (fun q ↦ extractNatBits q.2 1) :=
    (hq2.prodMk (pconst 1)).comp computableInPolyTime_extractNatBits
  have hxlen := hx.comp (computableInPolyTime_length eid)
  have hylen := hy.comp (computableInPolyTime_length eid)
  have hxhd := hx.comp computableInPolyTime_list_headD
  have hyhd := hy.comp computableInPolyTime_list_headD
  have hisOneX := ((hxlen.prodMk (pconst 1)).comp computableInPolyTime_eq_unary).and hxhd
  have hisOneY := ((hylen.prodMk (pconst 1)).comp computableInPolyTime_eq_unary).and hyhd
  have hisEq := (((hxlen.prodMk hylen).comp computableInPolyTime_eq_unary).and
    ((hx.prodMk hy).comp computableInPolyTime_ltBits).not).and
    ((hy.prodMk hx).comp computableInPolyTime_ltBits).not
  have hnxt : ComputableInPolyTime enc1 eid
      (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦
        let st := q.2
        let x := extractNatBits st 0
        let y := extractNatBits st 1
        let isOneX := decide (x.length = 1) && x.headD false
        let isOneY := decide (y.length = 1) && y.headD false
        let isEq := decide (x.length = y.length) && !(ltBits x y) && !(ltBits y x)
        if isOneX || isOneY || isEq then st
        else if !x.headD false then encodeBinaryNatChunk x.tail ++ encodeBinaryNatChunk y
        else if !y.headD false then encodeBinaryNatChunk x ++ encodeBinaryNatChunk y.tail
        else if ltBits x y then encodeBinaryNatChunk x ++ encodeBinaryNatChunk (subBits y x).tail
        else encodeBinaryNatChunk (subBits x y).tail ++ encodeBinaryNatChunk y) :=
    (ComputableInPolyTime.ite ((hisOneX.or hisOneY).or hisEq) hq2
      (ComputableInPolyTime.ite hxhd.not
        (papp
          ((hx.comp computableInPolyTime_list_tail).comp computableInPolyTime_encodeBinaryNatChunk)
          (hy.comp computableInPolyTime_encodeBinaryNatChunk))
        (ComputableInPolyTime.ite hyhd.not
          (papp (hx.comp computableInPolyTime_encodeBinaryNatChunk)
            ((hy.comp computableInPolyTime_list_tail).comp
              computableInPolyTime_encodeBinaryNatChunk))
          (ComputableInPolyTime.ite ((hx.prodMk hy).comp computableInPolyTime_ltBits)
            (papp (hx.comp computableInPolyTime_encodeBinaryNatChunk)
              ((((hy.prodMk hx).comp computableInPolyTime_subBits).comp
                computableInPolyTime_list_tail).comp computableInPolyTime_encodeBinaryNatChunk))
            (papp
              ((((hx.prodMk hy).comp computableInPolyTime_subBits).comp
                computableInPolyTime_list_tail).comp computableInPolyTime_encodeBinaryNatChunk)
              (hy.comp computableInPolyTime_encodeBinaryNatChunk)))))).of_eq fun q ↦ by
      dsimp only [Function.comp_def, eid, id_eq]
  have hstep : ComputableInPolyTime enc1 eid steinStep :=
    (ComputableInPolyTime.ite ((hnxt.comp (computableInPolyTime_length eid)).prodMk hcap |>.comp
        computableInPolyTime_le_unary)
      hnxt (pconst [])).of_eq fun q ↦ by
      dsimp only [steinStep, Function.comp_def, eid, id_eq]
      simp only [decide_eq_true_eq]
  have hinit : ComputableInPolyTime enc0 eid
      (fun x ↦ encodeBinaryNatChunk x.1 ++ encodeBinaryNatChunk x.2) :=
    papp ((pfst eid eid).comp computableInPolyTime_encodeBinaryNatChunk)
      ((psnd eid eid).comp computableInPolyTime_encodeBinaryNatChunk)
  have hbound : ComputableInPolyTime enc0 unaryUnit
      (fun x ↦ x.1.length + x.2.length) :=
    padd ((pfst eid eid).comp (computableInPolyTime_length eid))
      ((psnd eid eid).comp (computableInPolyTime_length eid))
  have hiter := (hna.prodMk hnb).comp (hbound.iterate_unary hinit hstep
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) fun p j _ ↦ by
      have hlen_cap : ∀ m, (iterUnary steinStep
          (fun x : List Bool × List Bool ↦
            encodeBinaryNatChunk x.1 ++ encodeBinaryNatChunk x.2) p m).length ≤
          2 * (p.1.length + p.2.length) + 4 := by
        intro m
        induction m with
        | zero =>
          rw [iterUnary_zero]
          dsimp only [encodeBinaryNatChunk]
          have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
            intro bs; induction bs with | nil => rfl | cons _ _ ih => simp; omega
          simp only [List.length_append, List.length_cons, List.length_nil, hfm]
          omega
        | succ m _ =>
          rw [iterUnary_succ]
          dsimp only [steinStep]
          split_ifs <;> first | assumption | exact Nat.zero_le _
      refine (hlen_cap j).trans ?_
      dsimp only [enc0]
      simp only [length_encodeProdList, eid, id_eq, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have hrx := (hiter.prodMk (pconst 0)).comp computableInPolyTime_extractNatBits
  have hry := (hiter.prodMk (pconst 1)).comp computableInPolyTime_extractNatBits
  have hres_bool :=
    (((hrx.comp (computableInPolyTime_length eid)).prodMk (pconst 1)).comp
        computableInPolyTime_eq_unary |>.and (hrx.comp computableInPolyTime_list_headD)).or
      (((hry.comp (computableInPolyTime_length eid)).prodMk (pconst 1)).comp
        computableInPolyTime_eq_unary |>.and (hry.comp computableInPolyTime_list_headD))
  have hna0 := (hnalen.prodMk (pconst 0)).comp computableInPolyTime_eq_unary
  have hnb0 := (hnblen.prodMk (pconst 0)).comp computableInPolyTime_eq_unary
  have hnb1 := ((hnblen.prodMk (pconst 1)).comp computableInPolyTime_eq_unary).and
    (hnb.comp computableInPolyTime_list_headD)
  have hna1 := ((hnalen.prodMk (pconst 1)).comp computableInPolyTime_eq_unary).and
    (hna.comp computableInPolyTime_list_headD)
  have hboth_even := (hna.comp computableInPolyTime_list_headD).not.and
    (hnb.comp computableInPolyTime_list_headD).not
  have hinit_congr : ∀ (x₀ : List Bool × List Bool) (m : ℕ),
      iterUnary steinStep
        (fun x ↦ encodeBinaryNatChunk x.1 ++ encodeBinaryNatChunk x.2) x₀ m =
      iterUnary steinStep
        (fun _ ↦ encodeBinaryNatChunk x₀.1 ++ encodeBinaryNatChunk x₀.2) x₀ m := by
    intro x₀ m
    induction m with
    | zero => simp [iterUnary_zero]
    | succ m ih => rw [iterUnary_succ, iterUnary_succ, ih]
  exact (ComputableInPolyTime.ite hna0 hnb1
    (ComputableInPolyTime.ite hnb0 hna1
      (ComputableInPolyTime.ite hboth_even (pconst false) hres_bool))).of_eq fun p ↦ by
    dsimp only [coprimeBits, Function.comp_def, eid, id_eq]
    simp only [decide_eq_true_eq, hinit_congr]

end Papers.arxiv_1204_1580
