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

public import Papers.arxiv_1204_1580.BinaryArithPolyTime

/-!
# Polynomial-Time Bit-Valuation and Prefix-Free List Parsing Helpers

Internal `FinTM2` polynomial-time bit-valuation (`trailingZerosBits`, `clog2Bits`) and
prefix-free list parsing combinators (`extractNatBits`, `natListLengthUnary`,
`natFromBitsCapped`) over `Computability.encodeBinaryNat` and
`Computability.encodeBinaryNatList` used by `PolyTimeReduction.lean` and `SparkHardness.lean`.

## Main declarations

- `Papers.arxiv_1204_1580.trailingZerosBits`,
  `Papers.arxiv_1204_1580.computableInPolyTime_trailingZerosBits`
- `Papers.arxiv_1204_1580.clog2Bits`, `Papers.arxiv_1204_1580.computableInPolyTime_clog2Bits`
- `Papers.arxiv_1204_1580.extractNatBits`,
  `Papers.arxiv_1204_1580.computableInPolyTime_extractNatBits`
- `Papers.arxiv_1204_1580.natListLengthUnary`,
  `Papers.arxiv_1204_1580.computableInPolyTime_natListLengthUnary`
- `Papers.arxiv_1204_1580.natFromBitsCapped`,
  `Papers.arxiv_1204_1580.computableInPolyTime_natFromBitsCapped`

## Source correspondence

- Supporting polynomial-time Turing-machine list parsing and bit-length computations for
  Section 3 of `rip_np_hard.tex`.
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
private lemma pcons {f : α → Bool} {g : α → List Bool} (hf : ComputableInPolyTime ea encodeBool f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x :: g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_cons

end PolyCombinators

/-! ### Section 1: Trailing Zero Count and `Nat.clog 2` on Binary Natural Numbers -/

private lemma sum_bits_pow_eq (n : ℕ) :
    ∑ j ∈ Finset.range (encodeBinaryNat n).length,
      (if (encodeBinaryNat n).getD j false then 2 ^ j else 0) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have hk : k ≠ 0 := by omega
        have hbits : encodeBinaryNat (2 * k) = false :: encodeBinaryNat k := by
          rw [encodeBinaryNat_def, Nat.bit0_bits k hk, ← encodeBinaryNat_def]
        rw [hbits, List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte,
          pow_succ']
        rw [show ∑ j ∈ Finset.range (encodeBinaryNat k).length,
              (if (encodeBinaryNat k).getD j false = true then 2 * 2 ^ j else 0) =
              2 * ∑ j ∈ Finset.range (encodeBinaryNat k).length,
                (if (encodeBinaryNat k).getD j false = true then 2 ^ j else 0) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp,
          ih k (by omega)]
        omega
      · have hbits : encodeBinaryNat (2 * k + 1) = true :: encodeBinaryNat k := by
          rw [encodeBinaryNat_def, Nat.bit1_bits k, ← encodeBinaryNat_def]
        rw [hbits, List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte, pow_zero, pow_succ']
        rw [show ∑ j ∈ Finset.range (encodeBinaryNat k).length,
              (if (encodeBinaryNat k).getD j false = true then 2 * 2 ^ j else 0) =
              2 * ∑ j ∈ Finset.range (encodeBinaryNat k).length,
                (if (encodeBinaryNat k).getD j false = true then 2 ^ j else 0) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp,
          ih k (by omega)]

/-- Count leading `false` bits (trailing binary zeros) in `bs : List Bool`. -/
def trailingZerosBits (bs : List Bool) : ℕ :=
  let step : (List Bool × ℕ) × List Bool → List Bool := fun p ↦
    if p.2.headD false && !(p.1.1.getD p.1.2 false) then
      true :: true :: p.2.tail
    else
      false :: p.2.tail
  (iterUnary step (fun _ ↦ [true]) bs bs.length).tail.length

theorem trailingZerosBits_spec (n : ℕ) (hn : 0 < n) :
    let t := trailingZerosBits (encodeBinaryNat n)
    t < (encodeBinaryNat n).length ∧
      (∀ i < t, (encodeBinaryNat n).getD i false = false) ∧
      (encodeBinaryNat n).getD t false = true := by
  let bs := encodeBinaryNat n
  let step : (List Bool × ℕ) × List Bool → List Bool := fun p ↦
    if p.2.headD false && !(p.1.1.getD p.1.2 false) then
      true :: true :: p.2.tail
    else
      false :: p.2.tail
  have hinv : ∀ k ≤ bs.length,
      let st := iterUnary step (fun _ ↦ [true]) bs k
      ∃ still : Bool, ∃ cnt : ℕ,
        st = still :: List.replicate cnt true ∧
        cnt ≤ k ∧
        (∀ i < cnt, bs.getD i false = false) ∧
        (still = true ↔ cnt = k) ∧
        (still = false → bs.getD cnt false = true) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨true, 0, by simp [iterUnary_zero], le_rfl, fun _ h ↦ by simp at h,
        by simp, fun h ↦ by cases h⟩
    | succ k ih =>
      obtain ⟨still, cnt, hst, hcnt, hzeros, hstill_iff, htrue_at⟩ := ih (by omega)
      rw [iterUnary_succ]
      dsimp only [step]
      rw [hst]
      simp only [List.headD_cons, List.tail_cons]
      cases still
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have hlt : cnt < k := by
          have : cnt ≠ k := fun h ↦ by subst h; have := hstill_iff.mpr rfl; cases this
          omega
        exact ⟨false, cnt, rfl, by omega, hzeros, by simp [show cnt ≠ k + 1 by omega],
          fun _ ↦ htrue_at rfl⟩
      · obtain hck : cnt = k := hstill_iff.mp rfl
        subst cnt
        cases hb : bs.getD k false
        · simp only [Bool.true_and, Bool.not_false, ↓reduceIte]
          refine ⟨true, k + 1, rfl, le_rfl, fun i hi ↦ ?_, by simp, fun h ↦ by cases h⟩
          by_cases hik : i < k
          · exact hzeros i hik
          · obtain rfl : i = k := by omega
            exact hb
        · simp only [Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ⟨false, k, rfl, by omega, hzeros, by simp, fun _ ↦ hb⟩
  obtain ⟨still, cnt, hst, hcnt, hzeros, hstill_iff, htrue_at⟩ := hinv bs.length le_rfl
  have hnot_all_zero : still = false := by
    by_contra hne
    have htrue : still = true := by cases still <;> simp_all
    obtain rfl := hstill_iff.mp htrue
    have h0 : bitsToNat bs = 0 := by
      have hall : ∀ u : List Bool, (∀ i < u.length, u.getD i false = false) → bitsToNat u = 0 := by
        intro u
        induction u with
        | nil => intro _; rfl
        | cons b u ihu =>
          intro hall
          have hb0 : b = false := hall 0 (by simp)
          subst hb0
          simp [ihu fun i hi ↦ hall (i + 1) (by simp; omega)]
      exact hall bs hzeros
    rw [bitsToNat_encodeBinaryNat] at h0
    omega
  have hcnt_lt : cnt < bs.length := by
    have : cnt ≠ bs.length := fun h ↦ by
      have := hstill_iff.mpr h
      rw [hnot_all_zero] at this
      cases this
    omega
  dsimp only [trailingZerosBits]
  change (iterUnary step (fun _ ↦ [true]) bs bs.length).tail.length < _ ∧ _
  rw [hst]
  simp only [List.tail_cons, List.length_replicate]
  exact ⟨hcnt_lt, hzeros, htrue_at hnot_all_zero⟩

/-- `trailingZerosBits` is computable in polynomial time. -/
theorem computableInPolyTime_trailingZerosBits :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit trailingZerosBits := by
  let eid : List Bool → List Bool := id
  let enc1 := encodeProdList (encodeProdList eid unaryUnit) eid
  have hq11 : ComputableInPolyTime enc1 eid (fun q ↦ q.1.1) :=
    (pfst (encodeProdList eid unaryUnit) eid).comp (pfst eid unaryUnit)
  have hq12 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.2) :=
    (pfst (encodeProdList eid unaryUnit) eid).comp (psnd eid unaryUnit)
  have hq2 : ComputableInPolyTime enc1 eid (fun q ↦ q.2) :=
    psnd (encodeProdList eid unaryUnit) eid
  let step : (List Bool × ℕ) × List Bool → List Bool := fun p ↦
    if p.2.headD false && !(p.1.1.getD p.1.2 false) then
      true :: true :: p.2.tail
    else
      false :: p.2.tail
  have hcond := (hq2.comp computableInPolyTime_list_headD).and
    ((hq11.prodMk hq12).comp computableInPolyTime_list_getD).not
  have hstep : ComputableInPolyTime enc1 eid step :=
    ComputableInPolyTime.ite hcond
      (pcons (pconst true) (pcons (pconst true) (hq2.comp computableInPolyTime_list_tail)))
      (pcons (pconst false) (hq2.comp computableInPolyTime_list_tail))
  have hiter := (computableInPolyTime_length eid).iterate_unary (pconst [true]) hstep
    (Polynomial.X + Polynomial.C 1) fun bs j hj ↦ by
      have hlen : ∀ m, (iterUnary step (fun _ ↦ [true]) bs m).length ≤ m + 1 := by
        intro m
        induction m with
        | zero => simp [iterUnary_zero]
        | succ m ihm =>
          rw [iterUnary_succ]
          set st := iterUnary step (fun _ ↦ [true]) bs m
          change (if st.headD false && !(bs.getD m false) then
            true :: true :: st.tail
          else false :: st.tail).length ≤ m + 1 + 1
          split_ifs <;> simp only [List.length_cons, List.length_tail] <;> omega
      refine (hlen j).trans ?_
      dsimp only [eid] at hj ⊢
      simp only [id_eq, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hj ⊢
      omega
  exact ((hiter.comp computableInPolyTime_list_tail).comp (computableInPolyTime_length eid)).of_eq
    fun _ ↦ rfl

private lemma single_le_sum_range (f : ℕ → ℕ) (n j : ℕ) (hj : j < n) :
    f j ≤ ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact (ih hlt).trans (Nat.le_add_right _ _)
    · exact Nat.le_add_left _ _

/-- Compute `Nat.clog 2 n` directly from `bs = encodeBinaryNat n`. -/
def clog2Bits (bs : List Bool) : ℕ :=
  let nb := normalizeBits bs
  let ones := ((List.range nb.length).filter fun j ↦ nb.getD j false).length
  if nb.length ≤ 1 ∨ ones ≤ 1 then nb.length - 1 else nb.length

theorem clog2Bits_encodeBinaryNat (n : ℕ) :
    clog2Bits (encodeBinaryNat n) = Nat.clog 2 n := by
  let nb := normalizeBits (encodeBinaryNat n)
  have hnb : nb = encodeBinaryNat n := by
    dsimp only [nb]
    rw [← encodeBinaryNat_bitsToNat (encodeBinaryNat n), bitsToNat_encodeBinaryNat]
  dsimp only [clog2Bits]
  change (if nb.length ≤ 1 ∨ ((List.range nb.length).filter fun j ↦ nb.getD j false).length ≤ 1
    then nb.length - 1 else nb.length) = Nat.clog 2 n
  rw [hnb]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · by_cases hn1 : n = 1
    · subst hn1; simp [encodeBinaryNat_def, Nat.one_bits]
    · have hn2 : 2 ≤ n := by omega
      have hlen_ge : 2 ≤ (encodeBinaryNat n).length := by
        by_contra hlt
        have hle1 : (encodeBinaryNat n).length ≤ 1 := by omega
        have hval : bitsToNat (encodeBinaryNat n) ≤ 1 := by
          cases h : encodeBinaryNat n with
          | nil => simp
          | cons b rest =>
            rw [h, List.length_cons] at hle1
            obtain rfl : rest = [] := List.length_eq_zero_iff.mp (by omega)
            cases b <;> simp
        rw [bitsToNat_encodeBinaryNat] at hval
        omega
      let L := (encodeBinaryNat n).length
      have hlast_true : (encodeBinaryNat n).getD (L - 1) false = true := by
        have hlast := encodeBinaryNat_getLast hn0
        have hget : (encodeBinaryNat n).getLast (encodeBinaryNat_ne_nil hn0) =
            (encodeBinaryNat n).getD (L - 1) false := by
          rw [List.getLast_eq_getElem, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega)]
          rfl
        rw [← hget]; exact hlast
      have hlower : 2 ^ (L - 1) ≤ n := by
        have hsum := sum_bits_pow_eq n
        have hle := single_le_sum_range
          (fun j ↦ if (encodeBinaryNat n).getD j false then 2 ^ j else 0) L (L - 1) (by omega)
        simp only [hlast_true, ↓reduceIte] at hle
        exact hle.trans (le_of_eq hsum)
      have hupper : n < 2 ^ L := by
        have hsum := sum_bits_pow_eq n
        have hlt_pow : ∀ m, (∑ j ∈ Finset.range m,
            if (encodeBinaryNat n).getD j false then 2 ^ j else 0) < 2 ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, pow_succ']
            split_ifs <;> omega
        rw [← hsum]; exact hlt_pow L
      let ones := ((List.range L).filter fun j ↦ (encodeBinaryNat n).getD j false).length
      have hones_pos : 1 ≤ ones := by
        have hmem : L - 1 ∈ (List.range L).filter fun j ↦ (encodeBinaryNat n).getD j false := by
          rw [List.mem_filter]
          exact ⟨List.mem_range.mpr (by omega), hlast_true⟩
        exact List.length_pos_of_mem hmem
      by_cases hones1 : ones ≤ 1
      · have hones_eq : ones = 1 := by omega
        have hlow_zeros : ∀ j < L - 1, (encodeBinaryNat n).getD j false = false := by
          intro j hj
          by_contra hne
          have hjt : (encodeBinaryNat n).getD j false = true := by
            cases h : (encodeBinaryNat n).getD j false <;> simp_all
          have hsub : [j, L - 1].Sublist
              ((List.range L).filter fun r ↦ (encodeBinaryNat n).getD r false) := by
            let m := L - 1
            have hrange : List.range L =
                List.range j ++ [j] ++ (List.range (m - (j + 1))).map (j + 1 + ·) ++ [m] := by
              have h1 : L = m + 1 := by omega
              rw [h1, List.range_succ, show m = (j + 1) + (m - (j + 1)) by omega,
                List.range_add, List.range_succ]
              simp [List.append_assoc]
            rw [hrange]
            simp only [List.filter_append, List.filter_cons, List.filter_nil, hjt, hlast_true,
              ↓reduceIte, m]
            exact List.Sublist.append (List.Sublist.append
              (List.Sublist.append (List.nil_sublist _) (List.Sublist.refl [j]))
              (List.nil_sublist _)) (List.Sublist.refl [L - 1])
          have hlen2 := hsub.length_le
          simp only [List.length_cons, List.length_nil] at hlen2
          change 2 ≤ ones at hlen2
          omega
        have hn_pow : n = 2 ^ (L - 1) := by
          have hsum := sum_bits_pow_eq n
          change (∑ j ∈ Finset.range L, if (encodeBinaryNat n).getD j false then 2 ^ j else 0) = n
            at hsum
          have hL1 : L = (L - 1) + 1 := by omega
          rw [hL1] at hsum
          simp only [Finset.sum_range_succ, hlast_true, ↓reduceIte] at hsum
          have hz : ∑ x ∈ Finset.range (L - 1),
              (if (encodeBinaryNat n).getD x false then 2 ^ x else 0) = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by rw [hlow_zeros x (Finset.mem_range.mp hx)]; rfl
          rw [hz, zero_add] at hsum
          exact hsum.symm
        rw [ite_eq_left (Or.inr hones1)]
        change L - 1 = Nat.clog 2 n
        rw [hn_pow, Nat.clog_pow 2 _ (by decide)]
      · have hgt : 2 ^ (L - 1) < n := by
          by_contra hle
          have hn_eq : n = 2 ^ (L - 1) := by omega
          have hbits_pow : encodeBinaryNat n = List.replicate (L - 1) false ++ [true] := by
            rw [hn_eq]
            induction L - 1 with
            | zero => simp [encodeBinaryNat_def, Nat.one_bits]
            | succ m ihm =>
              rw [pow_succ', encodeBinaryNat_def, Nat.bit0_bits _ (by positivity),
                ← encodeBinaryNat_def, ihm]
              rfl
          have hones_pow : ones = 1 := by
            dsimp only [ones]
            rw [hbits_pow]
            have hfilt : ((List.range L).filter fun j ↦
                (List.replicate (L - 1) false ++ [true]).getD j false) = [L - 1] := by
              have hL1 : L = (L - 1) + 1 := by omega
              have hrangeL : List.range L = List.range (L - 1) ++ [L - 1] := by
                conv_lhs => rw [hL1, List.range_succ]
              rw [hrangeL, List.filter_append]
              have hpre : ((List.range (L - 1)).filter fun j ↦
                  (List.replicate (L - 1) false ++ [true]).getD j false) = [] := by
                rw [List.filter_eq_nil_iff]
                intro j hj
                have hjlt := List.mem_range.mp hj
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hjlt]),
                  List.getElem?_replicate]
                simp [hjlt]
              rw [hpre, List.nil_append]
              simp [List.getD_eq_getElem?_getD]
            rw [hfilt]; rfl
          omega
        rw [ite_eq_right (not_or.mpr ⟨by change ¬ L ≤ 1; omega, by omega⟩)]
        change L = Nat.clog 2 n
        have hL2 : 2 ≤ L := hlen_ge
        exact le_antisymm
          (by
            by_contra hlt
            have hle_exp : Nat.clog 2 n ≤ L - 1 := by omega
            have hle_pow := (Nat.clog_le_iff_le_pow (by decide)).mp hle_exp
            omega)
          (Nat.clog_le_of_le_pow (le_of_lt hupper))

/-- `clog2Bits` is computable in polynomial time. -/
theorem computableInPolyTime_clog2Bits :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit clog2Bits := by
  let eid : List Bool → List Bool := id
  have hnb := computableInPolyTime_normalizeBits
  have hnblen : ComputableInPolyTime eid unaryUnit (fun bs ↦ (normalizeBits bs).length) :=
    hnb.comp (computableInPolyTime_length eid)
  have hones : ComputableInPolyTime eid unaryUnit
      (fun bs ↦ ((List.range (normalizeBits bs).length).filter fun j ↦
        (normalizeBits bs).getD j false).length) :=
    hnblen.count_lt
      (((pfst eid unaryUnit).comp hnb).prodMk (psnd eid unaryUnit) |>.comp
        computableInPolyTime_list_getD)
  have hcond := (ple hnblen (pconst 1)).or (ple hones (pconst 1))
  exact (ComputableInPolyTime.ite hcond (psub hnblen (pconst 1)) hnblen).of_eq fun bs ↦ by
    dsimp only [clog2Bits]
    simp only [Bool.or_eq_true, decide_eq_true_eq] at *

/-! ### Section 2: Parsing `encodeBinaryNatList` and Unary Conversion -/

/-- One scanning step for extracting the `k`-th binary natural number from `encodeBinaryNatList`. -/
def extractStep : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun p ↦
  let L := p.1.1.1
  let k := p.1.1.2
  let idx := p.1.2
  let st := p.2
  let isBit := L.getD (2 * idx) false
  let bit := L.getD (2 * idx + 1) false
  if st.headD false then
    if isBit then
      true :: bit :: st.tail
    else
      false :: (List.replicate (k + 1) false ++ st.tail)
  else
    if st.length ≤ k then
      if isBit then
        st
      else
        if st.length = k then
          [true]
        else
          false :: st
    else
      st

/-- Definitional unfolding of `extractStep`. -/
lemma extractStep_def (p : ((List Bool × ℕ) × ℕ) × List Bool) :
    extractStep p =
      let L := p.1.1.1
      let k := p.1.1.2
      let idx := p.1.2
      let st := p.2
      let isBit := L.getD (2 * idx) false
      let bit := L.getD (2 * idx + 1) false
      if st.headD false then
        if isBit then
          true :: bit :: st.tail
        else
          false :: (List.replicate (k + 1) false ++ st.tail)
      else
        if st.length ≤ k then
          if isBit then
            st
          else
            if st.length = k then
              [true]
            else
              false :: st
        else
          st := rfl

/-- Extract `encodeBinaryNat (ds.getD k 0)` directly from `L = encodeBinaryNatList ds`. -/
def extractNatBits (L : List Bool) (k : ℕ) : List Bool :=
  let init := if k = 0 then [true] else [false]
  let st := iterUnary extractStep (fun _ ↦ init) (L, k) (L.length / 2)
  (if st.headD false then st.tail else st.drop (k + 2)).reverse

/-- Definitional unfolding of `extractNatBits`. -/
lemma extractNatBits_def (L : List Bool) (k : ℕ) :
    extractNatBits L k =
      let init := if k = 0 then [true] else [false]
      let st := iterUnary extractStep (fun _ ↦ init) (L, k) (L.length / 2)
      (if st.headD false then st.tail else st.drop (k + 2)).reverse := rfl

theorem extractNatBits_encodeBinaryNatList (ds : List ℕ) (k : ℕ) :
    extractNatBits (encodeBinaryNatList ds) k = encodeBinaryNat (ds.getD k 0) := by
  have hmain : ∀ (l : List ℕ) (k : ℕ),
      let L := encodeBinaryNatList l
      let init := if k = 0 then [true] else [false]
      let st := iterUnary extractStep (fun _ ↦ init) (L, k) (L.length / 2)
      (if st.headD false then st.tail else st.drop (k + 2)).reverse =
        encodeBinaryNat (l.getD k 0) := by
    intro l
    induction l with
    | nil =>
      intro k
      dsimp only
      rw [encodeBinaryNatList_nil, List.length_nil, Nat.zero_div, iterUnary_zero]
      split_ifs <;> simp
    | cons d ds ih =>
      intro k
      let m := (encodeBinaryNat d).length
      let L := encodeBinaryNatList (d :: ds)
      let L' := encodeBinaryNatList ds
      have hev : ∀ u, (encodeBinaryNatList u).length % 2 = 0 := by
        intro u
        induction u with
        | nil => simp [encodeBinaryNatList_nil]
        | cons x xs ihu =>
          have hfm : ((encodeBinaryNat x).flatMap fun b ↦ [true, b]).length =
              2 * (encodeBinaryNat x).length := by
            induction encodeBinaryNat x with
            | nil => rfl
            | cons _ _ ihb => simp; omega
          rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
          simp; omega
      have hfm : ((encodeBinaryNat d).flatMap fun b ↦ [true, b]).length = 2 * m := by
        dsimp only [m]
        induction encodeBinaryNat d with
        | nil => rfl
        | cons _ _ ihb => simp; omega
      have hlen : L.length / 2 = m + 1 + L'.length / 2 := by
        have := hev ds
        dsimp only [L, L']
        rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
        simp; omega
      have hget : ∀ p,
          (p < m → L.getD (2 * p) false = true ∧
            L.getD (2 * p + 1) false = (encodeBinaryNat d).getD p false) ∧
          L.getD (2 * m) false = false ∧
          (L.getD (2 * (m + 1 + p)) false = L'.getD (2 * p) false) ∧
          (L.getD (2 * (m + 1 + p) + 1) false = L'.getD (2 * p + 1) false) := by
        have haux : ∀ (bs r : List Bool) (q : ℕ),
            (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
              (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
            (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false =
              r.getD q false := by
          intro bs r
          induction bs with
          | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
          | cons b bs ihb =>
            intro q
            refine ⟨fun hq ↦ ?_, ?_⟩
            · cases q with
              | zero => simp
              | succ q' =>
                simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
                  show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using
                  (ihb q').1 (by simpa using hq)
            · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using
                (ihb q).2
        intro p
        dsimp only [L, L', m]
        rw [encodeBinaryNatList_cons, List.append_assoc]
        have h0 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 0).2
        have hr1 :=
          (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * p + 2)).2
        have hr2 :=
          (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * p + 3)).2
        refine ⟨(haux _ _ p).1, by simpa using h0,
          by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) =
            2 * (encodeBinaryNat d).length + (2 * p + 2) by omega] using hr1,
          by simpa [show 2 * ((encodeBinaryNat d).length + 1 + p) + 1 =
            2 * (encodeBinaryNat d).length + (2 * p + 3) by omega] using hr2⟩
      cases k with
      | zero =>
        have hphase2 : ∀ j ≤ m,
            iterUnary extractStep (fun _ ↦ [true]) (L, 0) j =
              true :: ((encodeBinaryNat d).take j).reverse := by
          intro j hj
          induction j with
          | zero => simp [iterUnary_zero]
          | succ j ihj =>
            rw [iterUnary_succ, ihj (by omega)]
            dsimp only [extractStep]
            rw [((hget j).1 (by omega)).1, ((hget j).1 (by omega)).2]
            have htake : (encodeBinaryNat d).take (j + 1) =
                (encodeBinaryNat d).take j ++ [(encodeBinaryNat d)[j]'(by omega)] :=
              List.take_succ_eq_append_getElem (by omega)
            have hgetj : (encodeBinaryNat d).getD j false = (encodeBinaryNat d)[j]'(by omega) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
              rfl
            rw [htake, hgetj, List.reverse_append, List.reverse_singleton, List.singleton_append]
            rfl
        have hdelim := hphase2 m le_rfl
        rw [List.take_of_length_le le_rfl] at hdelim
        have hafter_delim : iterUnary extractStep (fun _ ↦ [true]) (L, 0) (m + 1) =
            false :: false :: (encodeBinaryNat d).reverse := by
          rw [iterUnary_succ, hdelim]
          dsimp only [extractStep]
          rw [(hget 0).2.1]
          rfl
        have hstay : ∀ r, iterUnary extractStep (fun _ ↦ [true]) (L, 0) (m + 1 + r) =
            false :: false :: (encodeBinaryNat d).reverse := by
          intro r
          induction r with
          | zero => exact hafter_delim
          | succ r ihr =>
            rw [show m + 1 + (r + 1) = (m + 1 + r) + 1 by omega, iterUnary_succ, ihr]
            dsimp only [extractStep]
            rfl
        dsimp only
        have hinit0 : (if (0 : ℕ) = 0 then [true] else [false]) = [true] := rfl
        rw [hinit0, hlen, hstay (L'.length / 2)]
        simp [List.reverse_reverse]
      | succ k =>
        have hphase1 : ∀ j ≤ m,
            iterUnary extractStep (fun _ ↦ [false]) (L, k + 1) j = [false] := by
          intro j hj
          induction j with
          | zero => simp [iterUnary_zero]
          | succ j ihj =>
            rw [iterUnary_succ, ihj (by omega)]
            dsimp only [extractStep]
            rw [((hget j).1 (by omega)).1]
            rfl
        have hdelim : iterUnary extractStep (fun _ ↦ [false]) (L, k + 1) (m + 1) =
            if k = 0 then [true] else [false, false] := by
          rw [iterUnary_succ, hphase1 m le_rfl]
          dsimp only [extractStep]
          rw [(hget 0).2.1]
          cases k <;> rfl
        have hshift_rec : ∀ r,
            iterUnary extractStep (fun _ ↦ [false]) (L, k + 1) (m + 1 + r) =
              let s := iterUnary extractStep (fun _ ↦ if k = 0 then [true] else [false]) (L', k) r
              if s.headD false then s else false :: s := by
          intro r
          induction r with
          | zero =>
            rw [Nat.add_zero, hdelim]
            simp only [iterUnary_zero]
            cases k <;> rfl
          | succ r ihr =>
            rw [show m + 1 + (r + 1) = (m + 1 + r) + 1 by omega,
              iterUnary_succ, iterUnary_succ, ihr]
            set s := iterUnary extractStep (fun _ ↦ if k = 0 then [true] else [false]) (L', k) r
            dsimp only [extractStep]
            rw [(hget r).2.2.1, (hget r).2.2.2]
            by_cases hs : s.headD false = true
            · rw [ite_eq_left hs, ite_eq_left hs, ite_eq_left hs]
              cases hb : L'.getD (2 * r) false
              · simp [List.replicate_succ]
              · rfl
            · rw [ite_eq_right hs, ite_eq_right hs]
              simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons]
              by_cases hlen_s : s.length ≤ k
              · rw [ite_eq_left hlen_s, ite_eq_left (by omega : s.length + 1 ≤ k + 1)]
                cases hb : L'.getD (2 * r) false
                · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_right_cancel_iff]
                  by_cases heq : s.length = k <;> simp [heq]
                · simp only [↓reduceIte]
                  exact (ite_eq_right hs).symm
              · rw [ite_eq_right hlen_s, ite_eq_right (by omega : ¬ s.length + 1 ≤ k + 1)]
                exact (ite_eq_right hs).symm
        dsimp only
        rw [hlen, show (if k + 1 = 0 then [true] else [false]) = [false] by simp,
          hshift_rec (L'.length / 2)]
        set s := iterUnary extractStep (fun _ ↦ if k = 0 then [true] else [false])
          (L', k) (L'.length / 2)
        have hih := ih k
        dsimp only [L'] at hih
        change (if (if s.headD false = true then s else false :: s).headD false = true then
            (if s.headD false = true then s else false :: s).tail
          else (if s.headD false = true then s else false :: s).drop (k + 1 + 2)).reverse =
          encodeBinaryNat ((d :: ds).getD (k + 1) 0)
        by_cases hs : s.headD false = true
        · rw [ite_eq_left hs] at hih ⊢
          rw [ite_eq_left hs]
          exact hih
        · rw [ite_eq_right hs] at hih ⊢
          simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte, List.drop_succ_cons,
            List.getD_cons_succ]
          exact hih
  dsimp only [extractNatBits]
  exact hmain ds k

private lemma extractStep_iter_length_le (p : List Bool × ℕ) (m : ℕ) :
    (iterUnary extractStep
      (fun p : List Bool × ℕ ↦ if p.2 = 0 then [true] else [false]) p m).length ≤
      m * (p.2 + 1) + 1 := by
  set init : List Bool × ℕ → List Bool := fun p ↦ if p.2 = 0 then [true] else [false]
  induction m with
  | zero =>
    rw [iterUnary_zero]
    dsimp only [init]
    split_ifs <;> simp
  | succ m ihm =>
    rw [iterUnary_succ]
    set st := iterUnary extractStep init p m
    have htail : st.length - 1 ≤ st.length := Nat.sub_le _ _
    have hstep_eq : (m + 1) * (p.2 + 1) + 1 = m * (p.2 + 1) + p.2 + 2 := by ring
    change (extractStep ((p, m), st)).length ≤ (m + 1) * (p.2 + 1) + 1
    dsimp only [extractStep]
    split_ifs <;>
      (try simp only [List.length_cons, List.length_append, List.length_replicate,
        List.length_tail, List.length_nil]) <;>
      omega

/-- `extractNatBits` is computable in polynomial time. -/
theorem computableInPolyTime_extractNatBits :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ extractNatBits p.1 p.2) := by
  let eid : List Bool → List Bool := id
  let enc0 := encodeProdList eid unaryUnit
  let enc1 := encodeProdList (encodeProdList enc0 unaryUnit) eid
  have hbound : ComputableInPolyTime enc0 unaryUnit (fun p : List Bool × ℕ ↦ p.1.length / 2) :=
    pdiv ((pfst eid unaryUnit).comp (computableInPolyTime_length eid)) (pconst 2)
  have hinit : ComputableInPolyTime enc0 eid
      (fun p : List Bool × ℕ ↦ if p.2 = 0 then [true] else [false]) :=
    (ComputableInPolyTime.ite (peq (psnd eid unaryUnit) (pconst 0))
      (pconst [true]) (pconst [false])).of_eq fun p ↦ by
        simp only [decide_eq_true_eq] at *
  have hq11 : ComputableInPolyTime enc1 enc0 (fun q ↦ q.1.1) :=
    (pfst (encodeProdList enc0 unaryUnit) eid).comp (pfst enc0 unaryUnit)
  have hq12 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.2) :=
    (pfst (encodeProdList enc0 unaryUnit) eid).comp (psnd enc0 unaryUnit)
  have hq2 : ComputableInPolyTime enc1 eid (fun q ↦ q.2) :=
    psnd (encodeProdList enc0 unaryUnit) eid
  have hL : ComputableInPolyTime enc1 eid (fun q ↦ q.1.1.1) := hq11.comp (pfst eid unaryUnit)
  have hk : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.1.2) := hq11.comp (psnd eid unaryUnit)
  have h2idx : ComputableInPolyTime enc1 unaryUnit (fun q ↦ 2 * q.1.2) :=
    pmul (pconst 2) hq12
  have hisBit : ComputableInPolyTime enc1 encodeBool
      (fun q ↦ q.1.1.1.getD (2 * q.1.2) false) :=
    (hL.prodMk h2idx).comp computableInPolyTime_list_getD
  have hbit : ComputableInPolyTime enc1 encodeBool
      (fun q ↦ q.1.1.1.getD (2 * q.1.2 + 1) false) :=
    (hL.prodMk (padd h2idx (pconst 1))).comp computableInPolyTime_list_getD
  have hst_hd := hq2.comp computableInPolyTime_list_headD
  have hst_tl := hq2.comp computableInPolyTime_list_tail
  have hst_len := hq2.comp (computableInPolyTime_length eid)
  have hbr1 := ComputableInPolyTime.ite hisBit
    (pcons (pconst true) (pcons hbit hst_tl))
    (pcons (pconst false)
      (papp (((padd hk (pconst 1)).prodMk (pconst false)).comp computableInPolyTime_list_replicate)
        hst_tl))
  have hbr2 := ComputableInPolyTime.ite (ple hst_len hk)
    (ComputableInPolyTime.ite hisBit hq2
      (ComputableInPolyTime.ite (peq hst_len hk) (pconst [true])
        (pcons (pconst false) hq2)))
    hq2
  have hstep : ComputableInPolyTime enc1 eid extractStep :=
    (ComputableInPolyTime.ite hst_hd hbr1 hbr2).of_eq fun q ↦ by
      dsimp only [extractStep, Function.comp_def, eid, id_eq]
      simp only [decide_eq_true_eq]
  have hiter := hbound.iterate_unary hinit hstep (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C 2)
    fun p j hj ↦ by
      have h1 := extractStep_iter_length_le p j
      refine h1.trans ?_
      dsimp only [enc0]
      simp only [length_encodeProdList, eid, id_eq, length_unaryUnit,
        Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      have hj' : j ≤ p.1.length := hj.trans (Nat.div_le_self _ _)
      have hmul : j * (p.2 + 1) ≤ (p.1.length + p.2) * (p.1.length + p.2 + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hexp : (p.1.length + p.2) * (p.1.length + p.2 + 1) =
          (p.1.length + p.2) ^ 2 + (p.1.length + p.2) := by ring
      omega
  have hdrop : ComputableInPolyTime enc0 eid
      (fun p : List Bool × ℕ ↦
        (iterUnary extractStep (fun x : List Bool × ℕ ↦ if x.2 = 0 then [true] else [false])
          p (p.1.length / 2)).drop (p.2 + 2)) := by
    have hdrop_iter := (padd (psnd eid unaryUnit) (pconst 2)).iterate_unary hiter
      ((psnd (encodeProdList enc0 unaryUnit) eid).comp computableInPolyTime_list_tail)
      (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C 2)
      fun p j _ ↦ by
        have hlen_drop : ∀ m,
            (iterUnary (List.tail ∘ Prod.snd)
              (fun x : List Bool × ℕ ↦
                iterUnary extractStep (fun y : List Bool × ℕ ↦ if y.2 = 0 then [true] else [false])
                  x (x.1.length / 2)) p m).length ≤
              (iterUnary extractStep (fun y : List Bool × ℕ ↦ if y.2 = 0 then [true] else [false])
                p (p.1.length / 2)).length := by
          intro m
          induction m with
          | zero => simp [iterUnary_zero]
          | succ m ihm =>
            rw [iterUnary_succ]
            change (iterUnary (List.tail ∘ Prod.snd) _ p m).tail.length ≤ _
            simp only [List.length_tail]
            omega
        have hlen0 := extractStep_iter_length_le p (p.1.length / 2)
        refine (hlen_drop j).trans (hlen0.trans ?_)
        simp only [length_encodeProdList, eid, id_eq, length_unaryUnit,
          Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        have hdiv : p.1.length / 2 ≤ p.1.length := Nat.div_le_self _ _
        have hmul : p.1.length / 2 * (p.2 + 1) ≤ (p.1.length + p.2) * (p.1.length + p.2 + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hexp : (p.1.length + p.2) * (p.1.length + p.2 + 1) =
            (p.1.length + p.2) ^ 2 + (p.1.length + p.2) := by ring
        omega
    refine hdrop_iter.of_eq fun p ↦ ?_
    have htail_drop : ∀ (m : ℕ) (f : List Bool × ℕ → List Bool),
        iterUnary (List.tail ∘ Prod.snd) f p m = (f p).drop m := by
      intro m
      induction m with
      | zero => intro f; simp [iterUnary_zero]
      | succ m ihm =>
        intro f
        rw [iterUnary_succ, ihm f]
        clear ihm
        generalize f p = u
        induction m generalizing u with
        | zero => cases u <;> rfl
        | succ m ihm2 => cases u with | nil => rfl | cons _ xs => exact ihm2 xs
    exact htail_drop (p.2 + 2)
      (fun x : List Bool × ℕ ↦
        iterUnary extractStep (fun y : List Bool × ℕ ↦ if y.2 = 0 then [true] else [false])
          x (x.1.length / 2))
  have hsel := ComputableInPolyTime.ite (hiter.comp computableInPolyTime_list_headD)
    (hiter.comp computableInPolyTime_list_tail) hdrop
  exact (hsel.comp computableInPolyTime_list_reverse).of_eq fun p ↦ by
    have hinit_eq : ∀ m,
        iterUnary extractStep (fun x : List Bool × ℕ ↦ if x.2 = 0 then [true] else [false]) p m =
        iterUnary extractStep (fun _ ↦ if p.2 = 0 then [true] else [false]) p m := by
      intro m
      induction m with
      | zero => simp [iterUnary_zero]
      | succ m ihm => rw [iterUnary_succ, iterUnary_succ, ihm]
    dsimp only [extractNatBits, Function.comp_def]
    congr 1
    simp only [hinit_eq (p.1.length / 2)]

/-- Number of items encoded in `L = encodeBinaryNatList ds` (computed in unary). -/
def natListLengthUnary (L : List Bool) : ℕ :=
  ((List.range (L.length / 2)).filter fun p ↦ !(L.getD (2 * p) false)).length

theorem natListLengthUnary_encodeBinaryNatList (ds : List ℕ) :
    natListLengthUnary (encodeBinaryNatList ds) = ds.length := by
  induction ds with
  | nil => simp [natListLengthUnary]
  | cons d ds ih =>
    let m := (encodeBinaryNat d).length
    let L := encodeBinaryNatList (d :: ds)
    let L' := encodeBinaryNatList ds
    have hev : ∀ u, (encodeBinaryNatList u).length % 2 = 0 := by
      intro u
      induction u with
      | nil => simp [encodeBinaryNatList_nil]
      | cons x xs ihu =>
        have hfm : ((encodeBinaryNat x).flatMap fun b ↦ [true, b]).length =
            2 * (encodeBinaryNat x).length := by
          induction encodeBinaryNat x with
          | nil => rfl
          | cons _ _ ihb => simp; omega
        rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
        simp; omega
    have hfm : ((encodeBinaryNat d).flatMap fun b ↦ [true, b]).length = 2 * m := by
      dsimp only [m]
      induction encodeBinaryNat d with
      | nil => rfl
      | cons _ _ ihb => simp; omega
    have hlen : L.length / 2 = m + 1 + L'.length / 2 := by
      have := hev ds
      dsimp only [L, L']
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
      simp; omega
    have haux : ∀ (bs r : List Bool) (q : ℕ),
        (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true) ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
      intro bs r
      induction bs with
      | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
      | cons b bs ihb =>
        intro q
        refine ⟨fun hq ↦ ?_, ?_⟩
        · cases q with
          | zero => simp
          | succ q' =>
            simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega] using (ihb q').1 (by simpa using hq)
        · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ihb q).2
    have hget0 : ∀ p < m, L.getD (2 * p) false = true := by
      intro p hp
      dsimp only [L]
      rw [encodeBinaryNatList_cons, List.append_assoc]
      exact (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) p).1 hp
    have hgetm : L.getD (2 * m) false = false := by
      dsimp only [L, m]
      rw [encodeBinaryNatList_cons, List.append_assoc]
      simpa using (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 0).2
    have hget_tail : ∀ q, L.getD (2 * (m + 1 + q)) false = L'.getD (2 * q) false := by
      intro q
      dsimp only [L, L', m]
      rw [encodeBinaryNatList_cons, List.append_assoc]
      simpa [show 2 * ((encodeBinaryNat d).length + 1 + q) =
        2 * (encodeBinaryNat d).length + (2 * q + 2) by omega] using
        (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * q + 2)).2
    have hrange_add : ∀ a b, List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
      intro a b
      induction b with
      | zero => simp
      | succ b ihb =>
        rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ihb, List.range_succ,
          List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    dsimp only [natListLengthUnary]
    change ((List.range (L.length / 2)).filter fun p ↦ !(L.getD (2 * p) false)).length =
      ds.length + 1
    rw [hlen, hrange_add (m + 1), List.range_succ, List.filter_append, List.filter_append,
      List.length_append, List.length_append]
    have h1 : ((List.range m).filter fun p ↦ !(L.getD (2 * p) false)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp
      rw [hget0 p (List.mem_range.mp hp)]
      simp
    have h2 : ([m].filter fun p ↦ !(L.getD (2 * p) false)).length = 1 := by
      simp only [List.filter_cons, List.filter_nil, hgetm, Bool.not_false, ↓reduceIte]
      rfl
    have h3 : (((List.range (L'.length / 2)).map (m + 1 + ·)).filter
        fun p ↦ !(L.getD (2 * p) false)).length = ds.length := by
      rw [List.filter_map, List.length_map, ← ih]
      congr 1
      refine List.filter_congr fun q _ ↦ ?_
      dsimp only [Function.comp_def, L']
      rw [hget_tail q]
    rw [h1, h2, h3]; omega

/-- `natListLengthUnary` is computable in polynomial time. -/
theorem computableInPolyTime_natListLengthUnary :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit natListLengthUnary := by
  let eid : List Bool → List Bool := id
  have hbound : ComputableInPolyTime eid unaryUnit (fun L : List Bool ↦ L.length / 2) :=
    pdiv (computableInPolyTime_length eid) (pconst 2)
  exact hbound.count_lt
    (((pfst eid unaryUnit).prodMk (pmul (pconst 2) (psnd eid unaryUnit))).comp
      computableInPolyTime_list_getD).not

/-- Convert a bit list `bs : List Bool` into a unary natural number capped at `cap + 1`. -/
def natFromBitsCapped (bs : List Bool) (cap : ℕ) : ℕ :=
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun p ↦
    let idx := p.1.1.1.length - 1 - p.1.2
    let bit := p.1.1.1.getD idx false
    let nxt := p.2 ++ p.2 ++ (if bit then [true] else [])
    if p.1.1.2 < nxt.length then List.replicate (p.1.1.2 + 1) true else nxt
  (iterUnary step (fun _ ↦ []) (bs, cap) bs.length).length

theorem natFromBitsCapped_eq_of_le (bs : List Bool) {cap : ℕ} (hle : bitsToNat bs ≤ cap) :
    natFromBitsCapped bs cap = bitsToNat bs := by
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun p ↦
    let idx := p.1.1.1.length - 1 - p.1.2
    let bit := p.1.1.1.getD idx false
    let nxt := p.2 ++ p.2 ++ (if bit then [true] else [])
    if p.1.1.2 < nxt.length then List.replicate (p.1.1.2 + 1) true else nxt
  have hdrop_le : ∀ k ≤ bs.length, bitsToNat (bs.drop (bs.length - k)) ≤ bitsToNat bs := by
    intro k hk
    have hsplit : bs = bs.take (bs.length - k) ++ bs.drop (bs.length - k) :=
      (List.take_append_drop _ _).symm
    conv_rhs => rw [hsplit, bitsToNat_append]
    have : 1 ≤ 2 ^ (bs.take (bs.length - k)).length := Nat.one_le_two_pow
    nlinarith
  have hinv : ∀ k ≤ bs.length,
      (iterUnary step (fun _ ↦ []) (bs, cap) k).length = bitsToNat (bs.drop (bs.length - k)) := by
    intro k hk
    induction k with
    | zero => simp [iterUnary_zero]
    | succ k ih =>
      rw [iterUnary_succ]
      have hdrop : bs.drop (bs.length - (k + 1)) =
          bs.getD (bs.length - 1 - k) false :: bs.drop (bs.length - k) := by
        have hidx : bs.length - (k + 1) < bs.length := by omega
        have heq_idx : bs.length - (k + 1) = bs.length - 1 - k := by omega
        have hcons : bs[bs.length - (k + 1)] :: bs.drop (bs.length - (k + 1) + 1) =
            bs.drop (bs.length - (k + 1)) := List.cons_getElem_drop_succ
        rw [← hcons]
        congr 1
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          simp [heq_idx]
        · congr 1; omega
      have hnxt_len :
          (iterUnary step (fun _ ↦ []) (bs, cap) k ++
            iterUnary step (fun _ ↦ []) (bs, cap) k ++
            if bs.getD (bs.length - 1 - k) false then [true] else []).length =
          bitsToNat (bs.drop (bs.length - (k + 1))) := by
        rw [hdrop, bitsToNat_cons]
        simp only [List.length_append, ih (by omega)]
        split_ifs <;> simp <;> omega
      have hnxt_le :
          (iterUnary step (fun _ ↦ []) (bs, cap) k ++
            iterUnary step (fun _ ↦ []) (bs, cap) k ++
            if bs.getD (bs.length - 1 - k) false then [true] else []).length ≤ cap := by
        rw [hnxt_len]
        exact (hdrop_le (k + 1) hk).trans hle
      have hnot_lt : ¬ cap <
          (iterUnary step (fun _ ↦ []) (bs, cap) k ++
            iterUnary step (fun _ ↦ []) (bs, cap) k ++
            if bs.getD (bs.length - 1 - k) false then [true] else []).length := by
        omega
      change (let prev := iterUnary step (fun _ ↦ []) (bs, cap) k
        let nxt := prev ++ prev ++ (if bs.getD (bs.length - 1 - k) false then [true] else [])
        if cap < nxt.length then List.replicate (cap + 1) true else nxt).length =
        bitsToNat (bs.drop (bs.length - (k + 1)))
      dsimp only
      rw [ite_eq_right hnot_lt, hnxt_len]
  dsimp only [natFromBitsCapped]
  rw [hinv bs.length le_rfl, Nat.sub_self, List.drop_zero]

theorem natFromBitsCapped_encodeBinaryNat (n cap : ℕ) (hle : n ≤ cap) :
    natFromBitsCapped (encodeBinaryNat n) cap = n := by
  rw [natFromBitsCapped_eq_of_le (encodeBinaryNat n) (by simpa using hle),
    bitsToNat_encodeBinaryNat]

/-- `natFromBitsCapped` is computable in polynomial time. -/
theorem computableInPolyTime_natFromBitsCapped :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ natFromBitsCapped p.1 p.2) := by
  let eid : List Bool → List Bool := id
  let enc0 := encodeProdList eid unaryUnit
  let enc1 := encodeProdList (encodeProdList enc0 unaryUnit) eid
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun p ↦
    let idx := p.1.1.1.length - 1 - p.1.2
    let bit := p.1.1.1.getD idx false
    let nxt := p.2 ++ p.2 ++ (if bit then [true] else [])
    if p.1.1.2 < nxt.length then List.replicate (p.1.1.2 + 1) true else nxt
  have hq11 : ComputableInPolyTime enc1 enc0 (fun q ↦ q.1.1) :=
    (pfst (encodeProdList enc0 unaryUnit) eid).comp (pfst enc0 unaryUnit)
  have hq12 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.2) :=
    (pfst (encodeProdList enc0 unaryUnit) eid).comp (psnd enc0 unaryUnit)
  have hq2 : ComputableInPolyTime enc1 eid (fun q ↦ q.2) :=
    psnd (encodeProdList enc0 unaryUnit) eid
  have hbs : ComputableInPolyTime enc1 eid (fun q ↦ q.1.1.1) := hq11.comp (pfst eid unaryUnit)
  have hcap : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.1.2) :=
    hq11.comp (psnd eid unaryUnit)
  have hidx : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.1.1.length - 1 - q.1.2) :=
    psub (psub (hbs.comp (computableInPolyTime_length eid)) (pconst 1)) hq12
  have hbit : ComputableInPolyTime enc1 encodeBool
      (fun q ↦ q.1.1.1.getD (q.1.1.1.length - 1 - q.1.2) false) :=
    (hbs.prodMk hidx).comp computableInPolyTime_list_getD
  have hnxt : ComputableInPolyTime enc1 eid
      (fun q : ((List Bool × ℕ) × ℕ) × List Bool ↦
        q.2 ++ q.2 ++ (if q.1.1.1.getD (q.1.1.1.length - 1 - q.1.2) false then [true] else [])) :=
    papp (papp hq2 hq2)
      ((ComputableInPolyTime.ite hbit (pconst [true]) (pconst [])).of_eq fun q ↦ by
        split_ifs <;> rfl)
  have hstep : ComputableInPolyTime enc1 eid step :=
    (ComputableInPolyTime.ite (plt hcap (hnxt.comp (computableInPolyTime_length eid)))
      (((padd hcap (pconst 1)).prodMk (pconst true)).comp computableInPolyTime_list_replicate)
      hnxt).of_eq fun q ↦ by
        dsimp only [step, Function.comp_def, eid, id_eq]
        simp only [decide_eq_true_eq] at *
  have hiter := ((pfst eid unaryUnit).comp (computableInPolyTime_length eid)).iterate_unary
    (pconst []) hstep (Polynomial.X + Polynomial.C 1) fun p j _ ↦ by
      have hlen_bound : ∀ m, (iterUnary step (fun _ ↦ []) p m).length ≤ p.2 + 1 := by
        intro m
        induction m with
        | zero => simp [iterUnary_zero]
        | succ m ihm =>
          rw [iterUnary_succ]
          change (let prev := iterUnary step (fun _ ↦ []) p m
            let nxt := prev ++ prev ++ (if p.1.getD (p.1.length - 1 - m) false then [true] else [])
            if p.2 < nxt.length then List.replicate (p.2 + 1) true else nxt).length ≤ p.2 + 1
          dsimp only
          split_ifs <;>
            simp only [List.length_replicate, List.length_append, List.length_nil] at * <;>
            omega
      refine (hlen_bound j).trans ?_
      simp only [length_encodeProdList, eid, id_eq, length_unaryUnit,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega
  exact hiter.comp (computableInPolyTime_length eid)

end Papers.arxiv_1204_1580
