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

public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Computability.Complexity.PolynomialTime.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Binary Arithmetic over `encodeBinaryNat`

Internal `FinTM2` polynomial-time binary arithmetic combinators over
`Computability.encodeBinaryNat` (`Nat.bits`) used by the polynomial-time reductions in
`PolyTimeReduction.lean` and `SparkHardness.lean`.

## Main declarations

- `Papers.arxiv_1204_1580.bitsToNat`, `Papers.arxiv_1204_1580.normalizeBits`,
  `Papers.arxiv_1204_1580.computableInPolyTime_normalizeBits`
- `Papers.arxiv_1204_1580.addBits`, `Papers.arxiv_1204_1580.computableInPolyTime_addBits`
- `Papers.arxiv_1204_1580.mulBits`, `Papers.arxiv_1204_1580.computableInPolyTime_mulBits`
- `Papers.arxiv_1204_1580.encodeNatUnary`,
  `Papers.arxiv_1204_1580.computableInPolyTime_encodeNatUnary`
- `Papers.arxiv_1204_1580.powBitsUnary`,
  `Papers.arxiv_1204_1580.computableInPolyTime_powBitsUnary`
- `Papers.arxiv_1204_1580.maxBits`, `Papers.arxiv_1204_1580.computableInPolyTime_maxBits`

## Source correspondence

- Supporting polynomial-time Turing-machine binary arithmetic for Section 3
  of `rip_np_hard.tex`.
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
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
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

/-! ### Section 1: Bit-List Evaluation and Trailing-Zero Normalization -/

/-- Evaluate an LSB-first bit list as a natural number. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- Definitional unfolding of `bitsToNat`. -/
lemma bitsToNat_def (bs : List Bool) :
    bitsToNat bs = match bs with
      | [] => 0
      | b :: rest => (if b then 1 else 0) + 2 * bitsToNat rest := by
  cases bs <;> rfl

@[simp] lemma bitsToNat_nil : bitsToNat [] = 0 := rfl

@[simp] lemma bitsToNat_cons (b : Bool) (bs : List Bool) :
    bitsToNat (b :: bs) = (if b then 1 else 0) + 2 * bitsToNat bs := rfl

lemma bitsToNat_append (bs₁ bs₂ : List Bool) :
    bitsToNat (bs₁ ++ bs₂) = bitsToNat bs₁ + 2 ^ bs₁.length * bitsToNat bs₂ := by
  induction bs₁ with
  | nil => simp
  | cons b bs₁ ih =>
    simp only [List.cons_append, bitsToNat_cons, ih, List.length_cons, pow_succ']
    ring

@[simp] lemma bitsToNat_replicate_false (k : ℕ) :
    bitsToNat (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

@[simp] lemma bitsToNat_encodeBinaryNat (n : ℕ) :
    bitsToNat (encodeBinaryNat n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [encodeBinaryNat_def]
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have hk : k ≠ 0 := by omega
        rw [Nat.bit0_bits k hk, ← encodeBinaryNat_def, bitsToNat_cons, ih k (by omega)]
        simp
      · rw [Nat.bit1_bits k, ← encodeBinaryNat_def, bitsToNat_cons, ih k (by omega)]
        simp; omega

lemma encodeBinaryNat_ne_nil {n : ℕ} (hn : n ≠ 0) : encodeBinaryNat n ≠ [] :=
  fun h ↦ hn (encodeBinaryNat_injective (h.trans encodeBinaryNat_zero.symm))

lemma encodeBinaryNat_getLast {n : ℕ} (hn : n ≠ 0) :
    (encodeBinaryNat n).getLast (encodeBinaryNat_ne_nil hn) = true := by
  have haux : ∀ (m : ℕ) (hm : encodeBinaryNat m ≠ []),
      (encodeBinaryNat m).getLast hm = true := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · intro hm; simp at hm
      · rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
        · have hk : k ≠ 0 := by omega
          have hbits : encodeBinaryNat (2 * k) = false :: encodeBinaryNat k := by
            rw [encodeBinaryNat_def, Nat.bit0_bits k hk, ← encodeBinaryNat_def]
          intro hm
          simp only [hbits, List.getLast_cons (encodeBinaryNat_ne_nil hk)]
          exact ih k (by omega) _
        · have hbits : encodeBinaryNat (2 * k + 1) = true :: encodeBinaryNat k := by
            rw [encodeBinaryNat_def, Nat.bit1_bits k, ← encodeBinaryNat_def]
          intro hm
          rcases eq_or_ne k 0 with rfl | hk
          · simp [hbits]
          · simp only [hbits, List.getLast_cons (encodeBinaryNat_ne_nil hk)]
            exact ih k (by omega) _
  exact haux n (encodeBinaryNat_ne_nil hn)

/-- One step of trailing-zero removal on a reversed bit list. -/
def trimStep : (List Bool × ℕ) × List Bool → List Bool := fun p ↦
  if p.2.headD false then p.2 else p.2.tail

/-- Definitional unfolding of `trimStep`. -/
lemma trimStep_def (p : (List Bool × ℕ) × List Bool) :
    trimStep p = if p.2.headD false then p.2 else p.2.tail := rfl

/-- Drop trailing `false` bits from an LSB-first bit list so canonical `encodeBinaryNat`
representation is preserved. -/
def normalizeBits (bs : List Bool) : List Bool :=
  (iterUnary trimStep List.reverse bs bs.length).reverse

/-- Definitional unfolding of `normalizeBits`. -/
lemma normalizeBits_def (bs : List Bool) :
    normalizeBits bs = (iterUnary trimStep List.reverse bs bs.length).reverse := rfl

private lemma trimStep_length_le (u : List Bool) (k : ℕ) :
    (iterUnary trimStep List.reverse u k).length ≤ u.length := by
  induction k with
  | zero => rw [iterUnary_zero]; simp only [List.length_reverse]; exact le_rfl
  | succ k ih =>
    rw [iterUnary_succ]; dsimp only [trimStep]
    split_ifs
    · exact ih
    · simp only [List.length_tail]; omega

private lemma trimStep_to_const (u : List Bool) (k : ℕ) :
    iterUnary trimStep List.reverse u k = iterUnary trimStep (fun _ ↦ u.reverse) [] k := by
  induction k with
  | zero => rw [iterUnary_zero, iterUnary_zero]
  | succ k ih => rw [iterUnary_succ, iterUnary_succ, ih]; rfl

private lemma trimStep_shift (w : List Bool) (x : List Bool) (k : ℕ) :
    iterUnary trimStep (fun _ ↦ w) x (k + 1) =
      iterUnary trimStep (fun _ ↦ if w.headD false then w else w.tail) x k := by
  induction k with
  | zero => rw [iterUnary_succ, iterUnary_zero, iterUnary_zero]; rfl
  | succ k ih => rw [iterUnary_succ, ih, iterUnary_succ]; rfl

lemma bitsToNat_normalizeBits (bs : List Bool) :
    bitsToNat (normalizeBits bs) = bitsToNat bs := by
  have hrev_step : ∀ (u : List Bool) (k : ℕ),
      bitsToNat (iterUnary trimStep List.reverse u k).reverse = bitsToNat u := by
    intro u k
    induction k with
    | zero => simp [iterUnary_zero, List.reverse_reverse]
    | succ k ih =>
      rw [iterUnary_succ]
      dsimp only [trimStep]
      set s := iterUnary trimStep List.reverse u k
      cases hs : s with
      | nil =>
        rw [hs] at ih
        simpa using ih
      | cons b rest =>
        cases b
        · have h1 : bitsToNat (false :: rest).reverse = bitsToNat rest.reverse := by
            rw [List.reverse_cons, bitsToNat_append]
            simp
          rw [← ih, hs]
          simpa using h1.symm
        · simpa [hs] using ih
  exact hrev_step bs bs.length

lemma encodeBinaryNat_bitsToNat (bs : List Bool) :
    encodeBinaryNat (bitsToNat bs) = normalizeBits bs := by
  have hcanon_gen : ∀ (k : ℕ) (w : List Bool), w.length ≤ k →
      let s := iterUnary trimStep (fun _ ↦ w) [] k
      s = [] ∨ s.headD false = true := by
    intro k
    induction k with
    | zero =>
      intro w hw
      obtain rfl : w = [] := List.length_eq_zero_iff.mp (by omega)
      left; simp only [iterUnary_zero]
    | succ k ih =>
      intro w hw
      dsimp only
      rw [trimStep_shift]
      cases hw' : w with
      | nil =>
        have h := ih [] (by simp)
        simpa using h
      | cons b rest =>
        cases b
        · simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
          apply ih rest
          rw [hw', List.length_cons] at hw
          omega
        · simp only [List.headD_cons, ↓reduceIte]
          have hfix : ∀ m, iterUnary trimStep (fun _ ↦ true :: rest) [] m = true :: rest := by
            intro m
            induction m with
            | zero => simp only [iterUnary_zero]
            | succ m ihm => rw [iterUnary_succ, ihm]; rfl
          right; rw [hfix k]; rfl
  have hcanon : normalizeBits bs = [] ∨ (normalizeBits bs).reverse.headD false = true := by
    dsimp only [normalizeBits]
    rw [trimStep_to_const bs bs.length]
    simpa using hcanon_gen bs.length bs.reverse (by simp)
  have hbits_eq : ∀ (u v : List Bool),
      bitsToNat u = bitsToNat v →
      (u = [] ∨ u.reverse.headD false = true) →
      (v = [] ∨ v.reverse.headD false = true) → u = v := by
    intro u
    induction u with
    | nil =>
      intro v hval _ hv
      rcases hv with rfl | hhd
      · rfl
      · exfalso
        cases v with
        | nil => simp at hhd
        | cons b rest =>
          have hpos : 0 < bitsToNat (b :: rest) := by
            cases hrev : rest.reverse with
            | nil =>
              have hrest_nil : rest = [] := List.reverse_eq_nil_iff.mp hrev
              subst hrest_nil
              simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
                List.headD_cons] at hhd
              subst hhd; simp
            | cons last pre =>
              have hrest_eq : rest = pre.reverse ++ [last] := by
                have := congrArg List.reverse hrev
                simpa using this
              rw [hrest_eq, List.reverse_cons, List.reverse_append, List.reverse_reverse] at hhd
              simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
                List.cons_append, List.headD_cons] at hhd
              subst hhd
              rw [hrest_eq, bitsToNat_cons, bitsToNat_append]
              have : 0 < 2 ^ pre.reverse.length := by positivity
              simp
          rw [bitsToNat_nil] at hval
          omega
    | cons b₁ u ih =>
      intro v hval hu hv
      cases v with
      | nil =>
        exfalso
        rcases hu with hnil | hhd
        · cases hnil
        · cases hrev : u.reverse with
          | nil =>
            have hu_nil : u = [] := List.reverse_eq_nil_iff.mp hrev
            subst hu_nil
            simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
              List.headD_cons] at hhd
            subst hhd; simp at hval
          | cons last pre =>
            have hu_eq : u = pre.reverse ++ [last] := by
              have := congrArg List.reverse hrev
              simpa using this
            rw [hu_eq, List.reverse_cons, List.reverse_append, List.reverse_reverse] at hhd
            simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
              List.cons_append, List.headD_cons] at hhd
            subst hhd
            rw [hu_eq, bitsToNat_cons, bitsToNat_append] at hval
            have : 0 < 2 ^ pre.reverse.length := by positivity
            simp at hval
      | cons b₂ v =>
        simp only [bitsToNat_cons] at hval
        have hb : b₁ = b₂ := by
          cases b₁ <;> cases b₂
          · rfl
          · simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hval; omega
          · simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hval; omega
          · rfl
        subst hb
        have hval' : bitsToNat u = bitsToNat v := by omega
        have hu' : u = [] ∨ u.reverse.headD false = true := by
          rcases hu with hnil | hhd
          · cases hnil
          · cases hrev : u.reverse with
            | nil => left; exact List.reverse_eq_nil_iff.mp hrev
            | cons last pre =>
              right
              have h1 : (b₁ :: u).reverse = last :: (pre ++ [b₁]) := by
                rw [List.reverse_cons, hrev, List.cons_append]
              rw [h1, List.headD_cons] at hhd
              subst hhd; rfl
        have hv' : v = [] ∨ v.reverse.headD false = true := by
          rcases hv with hnil | hhd
          · cases hnil
          · cases hrev : v.reverse with
            | nil => left; exact List.reverse_eq_nil_iff.mp hrev
            | cons last pre =>
              right
              have h1 : (b₁ :: v).reverse = last :: (pre ++ [b₁]) := by
                rw [List.reverse_cons, hrev, List.cons_append]
              rw [h1, List.headD_cons] at hhd
              subst hhd; rfl
        rw [ih v hval' hu' hv']
  have hcan_enc : encodeBinaryNat (bitsToNat bs) = [] ∨
      (encodeBinaryNat (bitsToNat bs)).reverse.headD false = true := by
    rcases eq_or_ne (bitsToNat bs) 0 with h0 | hne
    · left; rw [h0]; simp
    · right
      have hlast := encodeBinaryNat_getLast hne
      cases hrev : (encodeBinaryNat (bitsToNat bs)).reverse with
      | nil =>
        have hnil := List.reverse_eq_nil_iff.mp hrev
        exact absurd hnil (encodeBinaryNat_ne_nil hne)
      | cons last pre =>
        have h1 : encodeBinaryNat (bitsToNat bs) = pre.reverse ++ [last] := by
          have := congrArg List.reverse hrev
          simpa using this
        have hget :
            (encodeBinaryNat (bitsToNat bs)).getLast (encodeBinaryNat_ne_nil hne) = last := by
          simp [h1]
        rw [hget] at hlast
        simp [hlast]
  refine hbits_eq _ _ ?_ hcan_enc hcanon
  rw [bitsToNat_encodeBinaryNat, bitsToNat_normalizeBits]

lemma normalizeBits_normalizeBits (bs : List Bool) :
    normalizeBits (normalizeBits bs) = normalizeBits bs := by
  rw [← encodeBinaryNat_bitsToNat, bitsToNat_normalizeBits, encodeBinaryNat_bitsToNat]

/-- `normalizeBits` is computable in polynomial time on `FinTM2`. -/
theorem computableInPolyTime_normalizeBits :
    ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) normalizeBits := by
  let eid : List Bool → List Bool := id
  let enc1 := encodeProdList (encodeProdList eid unaryUnit) eid
  have hstep : ComputableInPolyTime enc1 eid trimStep :=
    ComputableInPolyTime.ite
      ((psnd (encodeProdList eid unaryUnit) eid).comp computableInPolyTime_list_headD)
      (psnd (encodeProdList eid unaryUnit) eid)
      ((psnd (encodeProdList eid unaryUnit) eid).comp computableInPolyTime_list_tail)
  have hiter := (computableInPolyTime_length eid).iterate_unary
    computableInPolyTime_list_reverse hstep Polynomial.X fun u j _ ↦ by
      simpa only [eid, id_eq, Polynomial.eval_X] using trimStep_length_le u j
  exact hiter.comp computableInPolyTime_list_reverse

/-! ### Section 2: Binary Addition, Multiplication, Exponentiation, and Maximum -/

/-- One ripple-carry step of binary addition. -/
def addStep : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun p ↦
  let c := p.2.headD false
  let aj := p.1.1.1.getD p.1.2 false
  let bj := p.1.1.2.getD p.1.2 false
  let sumBit := xor (xor aj bj) c
  let nextCarry := (aj && bj) || (c && (aj || bj))
  nextCarry :: sumBit :: p.2.tail

/-- Canonical binary addition on `List Bool`. -/
def addBits (a b : List Bool) : List Bool :=
  let n := max a.length b.length
  let st := iterUnary addStep (fun _ ↦ [false]) (a, b) n
  normalizeBits (st.tail.reverse ++ [st.headD false])

private lemma bitsToNat_take_succ (u : List Bool) (k : ℕ) :
    bitsToNat (u.take (k + 1)) =
      bitsToNat (u.take k) + 2 ^ k * (if u.getD k false then 1 else 0) := by
  induction u generalizing k with
  | nil => simp
  | cons b u ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, bitsToNat_cons, List.getD_cons_succ, ih k, pow_succ']
      ring

theorem bitsToNat_addBits (a b : List Bool) :
    bitsToNat (addBits a b) = bitsToNat a + bitsToNat b := by
  have hinv : ∀ k,
      let st := iterUnary addStep (fun _ ↦ [false]) (a, b) k
      ∃ c : Bool, ∃ rev : List Bool, st = c :: rev ∧ rev.length = k ∧
        bitsToNat rev.reverse + 2 ^ k * (if c then 1 else 0) =
          bitsToNat (a.take k) + bitsToNat (b.take k) := by
    intro k
    induction k with
    | zero => exact ⟨false, [], by simp [iterUnary_zero], rfl, by simp⟩
    | succ k ih =>
      obtain ⟨c, rev, hst, hlen, hval⟩ := ih
      rw [iterUnary_succ]
      dsimp only [addStep]
      rw [hst]
      simp only [List.headD_cons, List.tail_cons]
      let aj := a.getD k false
      let bj := b.getD k false
      refine ⟨(aj && bj) || (c && (aj || bj)), xor (xor aj bj) c :: rev, rfl, by simp [hlen], ?_⟩
      rw [List.reverse_cons, bitsToNat_append, List.length_reverse, hlen, bitsToNat_cons,
        bitsToNat_nil, mul_zero, add_zero, bitsToNat_take_succ, bitsToNat_take_succ, pow_succ]
      have hbit : (if xor (xor aj bj) c then 1 else 0) +
          2 * (if (aj && bj) || (c && (aj || bj)) then 1 else 0) =
          (if aj then 1 else 0) + (if bj then 1 else 0) + (if c then 1 else 0) := by
        cases aj <;> cases bj <;> cases c <;> decide
      have hmul : 2 ^ k * (if xor (xor aj bj) c then 1 else 0) +
          2 ^ k * 2 * (if (aj && bj) || (c && (aj || bj)) then 1 else 0) =
          2 ^ k * ((if aj then 1 else 0) + (if bj then 1 else 0) + (if c then 1 else 0)) := by
        rw [← hbit]; ring
      dsimp only [aj, bj] at hmul
      linarith
  dsimp only [addBits]
  rw [bitsToNat_normalizeBits]
  obtain ⟨c, rev, hst, hlen, hval⟩ := hinv (max a.length b.length)
  rw [hst]
  simp only [List.tail_cons, List.headD_cons]
  rw [bitsToNat_append, List.length_reverse, hlen, bitsToNat_cons, bitsToNat_nil, mul_zero,
    add_zero, hval, List.take_of_length_le (le_max_left _ _),
    List.take_of_length_le (le_max_right _ _)]

@[simp] theorem addBits_encodeBinaryNat (m n : ℕ) :
    addBits (encodeBinaryNat m) (encodeBinaryNat n) = encodeBinaryNat (m + n) := by
  have h1 := bitsToNat_addBits (encodeBinaryNat m) (encodeBinaryNat n)
  rw [bitsToNat_encodeBinaryNat, bitsToNat_encodeBinaryNat] at h1
  have h2 := congrArg encodeBinaryNat h1
  rw [encodeBinaryNat_bitsToNat] at h2
  dsimp only [addBits] at h2 ⊢
  rwa [normalizeBits_normalizeBits] at h2

/-- `addBits` is computable in polynomial time on `FinTM2`. -/
theorem computableInPolyTime_addBits :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ addBits p.1 p.2) := by
  let eid : List Bool → List Bool := id
  let enc0 := encodeProdList eid eid
  let enc1 := encodeProdList (encodeProdList enc0 unaryUnit) eid
  have ha_len : ComputableInPolyTime enc0 unaryUnit (fun p : List Bool × List Bool ↦ p.1.length) :=
    (pfst eid eid).comp (computableInPolyTime_length eid)
  have hb_len : ComputableInPolyTime enc0 unaryUnit (fun p : List Bool × List Bool ↦ p.2.length) :=
    (psnd eid eid).comp (computableInPolyTime_length eid)
  have hbound : ComputableInPolyTime enc0 unaryUnit
      (fun p : List Bool × List Bool ↦ max p.1.length p.2.length) :=
    (ComputableInPolyTime.ite (plt ha_len hb_len) hb_len ha_len).of_eq fun ⟨a, b⟩ ↦ by
      by_cases h : a.length < b.length
      · simp [h, max_eq_right (le_of_lt h)]
      · simp [h, max_eq_left (by omega : b.length ≤ a.length)]
  have hc : ComputableInPolyTime enc1 encodeBool (fun q ↦ q.2.headD false) :=
    (psnd (encodeProdList enc0 unaryUnit) eid).comp computableInPolyTime_list_headD
  have hq11 : ComputableInPolyTime enc1 enc0 (fun q ↦ q.1.1) :=
    (pfst (encodeProdList enc0 unaryUnit) eid).comp (pfst enc0 unaryUnit)
  have hq12 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.2) :=
    (pfst (encodeProdList enc0 unaryUnit) eid).comp (psnd enc0 unaryUnit)
  have haj : ComputableInPolyTime enc1 encodeBool (fun q ↦ q.1.1.1.getD q.1.2 false) :=
    ((hq11.comp (pfst eid eid)).prodMk hq12).comp computableInPolyTime_list_getD
  have hbj : ComputableInPolyTime enc1 encodeBool (fun q ↦ q.1.1.2.getD q.1.2 false) :=
    ((hq11.comp (psnd eid eid)).prodMk hq12).comp computableInPolyTime_list_getD
  let xorC (f g : ((List Bool × List Bool) × ℕ) × List Bool → Bool)
      (hf : ComputableInPolyTime enc1 encodeBool f)
      (hg : ComputableInPolyTime enc1 encodeBool g) :
      ComputableInPolyTime enc1 encodeBool (fun q ↦ xor (f q) (g q)) :=
    ((hf.beq_bool hg).not).of_eq fun q ↦ by cases f q <;> cases g q <;> rfl
  have hsumBit := xorC _ _ (xorC _ _ haj hbj) hc
  have hcarry := (haj.and hbj).or (hc.and (haj.or hbj))
  have hstep : ComputableInPolyTime enc1 eid addStep :=
    pcons hcarry (pcons hsumBit
      ((psnd (encodeProdList enc0 unaryUnit) eid).comp computableInPolyTime_list_tail))
  have hiter := hbound.iterate_unary (pconst [false]) hstep (Polynomial.X + Polynomial.C 1)
    fun p j _ ↦ by
      have hlen_step : ∀ m,
          (iterUnary addStep (fun _ ↦ [false]) p m).length = m + 1 := by
        intro m
        induction m with
        | zero => simp [iterUnary_zero]
        | succ m ihm => rw [iterUnary_succ]; simp [addStep, ihm]
      rw [hlen_step j]
      have hmax_le : max p.1.length p.2.length ≤ (enc0 p).length := by
        simp only [enc0, length_encodeProdList, eid, id_eq]
        omega
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega
  have hrev := (hiter.comp computableInPolyTime_list_tail).comp computableInPolyTime_list_reverse
  have hlast := (hiter.comp computableInPolyTime_list_headD).comp
    computableInPolyTime_list_encodeBool_to_list
  exact (papp hrev hlast).comp computableInPolyTime_normalizeBits

/-- Canonical binary multiplication on `List Bool`. -/
def mulBits (a b : List Bool) : List Bool :=
  let step : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun p ↦
    if p.1.1.2.getD p.1.2 false then
      addBits p.2 (List.replicate p.1.2 false ++ p.1.1.1)
    else p.2
  normalizeBits (iterUnary step (fun _ ↦ []) (a, b) b.length)

theorem bitsToNat_mulBits (a b : List Bool) :
    bitsToNat (mulBits a b) = bitsToNat a * bitsToNat b := by
  let step : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun p ↦
    if p.1.1.2.getD p.1.2 false then
      addBits p.2 (List.replicate p.1.2 false ++ p.1.1.1)
    else p.2
  have hinv : ∀ k, bitsToNat (iterUnary step (fun _ ↦ []) (a, b) k) =
      bitsToNat a * bitsToNat (b.take k) := by
    intro k
    induction k with
    | zero => simp [iterUnary_zero]
    | succ k ih =>
      rw [iterUnary_succ]
      change bitsToNat (if b.getD k false then
        addBits (iterUnary step (fun _ ↦ []) (a, b) k) (List.replicate k false ++ a)
      else iterUnary step (fun _ ↦ []) (a, b) k) = _
      rw [bitsToNat_take_succ, mul_add]
      cases hb : b.getD k false
      · simp only [Bool.false_eq_true, ↓reduceIte, ih, mul_zero, add_zero]
      · simp only [↓reduceIte, bitsToNat_addBits, bitsToNat_append, bitsToNat_replicate_false,
          List.length_replicate, zero_add, ih, mul_one]
        ring
  dsimp only [mulBits]
  rw [bitsToNat_normalizeBits, hinv b.length, List.take_of_length_le le_rfl]

@[simp] theorem mulBits_encodeBinaryNat (m n : ℕ) :
    mulBits (encodeBinaryNat m) (encodeBinaryNat n) = encodeBinaryNat (m * n) := by
  have h1 := bitsToNat_mulBits (encodeBinaryNat m) (encodeBinaryNat n)
  rw [bitsToNat_encodeBinaryNat, bitsToNat_encodeBinaryNat] at h1
  have h2 := congrArg encodeBinaryNat h1
  rw [encodeBinaryNat_bitsToNat] at h2
  dsimp only [mulBits] at h2 ⊢
  rwa [normalizeBits_normalizeBits] at h2

/-- `mulBits` is computable in polynomial time on `FinTM2`. -/
theorem computableInPolyTime_mulBits :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ mulBits p.1 p.2) := by
  let eid : List Bool → List Bool := id
  let enc0 := encodeProdList eid eid
  let enc1 := encodeProdList (encodeProdList enc0 unaryUnit) eid
  let step : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun p ↦
    if p.1.1.2.getD p.1.2 false then
      addBits p.2 (List.replicate p.1.2 false ++ p.1.1.1)
    else p.2
  have hq11 : ComputableInPolyTime enc1 enc0 (fun q ↦ q.1.1) :=
    (pfst (encodeProdList enc0 unaryUnit) eid).comp (pfst enc0 unaryUnit)
  have hq12 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.2) :=
    (pfst (encodeProdList enc0 unaryUnit) eid).comp (psnd enc0 unaryUnit)
  have hcond : ComputableInPolyTime enc1 encodeBool (fun q ↦ q.1.1.2.getD q.1.2 false) :=
    ((hq11.comp (psnd eid eid)).prodMk hq12).comp computableInPolyTime_list_getD
  have hshift : ComputableInPolyTime enc1 eid
      (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦
        List.replicate q.1.2 false ++ q.1.1.1) :=
    papp ((hq12.prodMk (pconst false)).comp computableInPolyTime_list_replicate)
      (hq11.comp (pfst eid eid))
  have hstep : ComputableInPolyTime enc1 eid step :=
    ComputableInPolyTime.ite hcond
      (((psnd (encodeProdList enc0 unaryUnit) eid).prodMk hshift).comp computableInPolyTime_addBits)
      (psnd (encodeProdList enc0 unaryUnit) eid)
  have hbound : ComputableInPolyTime enc0 unaryUnit (fun p : List Bool × List Bool ↦ p.2.length) :=
    (psnd eid eid).comp (computableInPolyTime_length eid)
  have hiter := hbound.iterate_unary (pconst []) hstep
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) fun p j hj ↦ by
      have hlen_bound : ∀ m ≤ p.2.length,
          (iterUnary step (fun _ ↦ []) p m).length ≤ p.1.length + m + 1 := by
        intro m hm
        induction m with
        | zero => simp [iterUnary_zero]
        | succ m ihm =>
          rw [iterUnary_succ]
          have hprev := ihm (by omega)
          change (if p.2.getD m false = true then
              addBits (iterUnary step (fun _ ↦ []) p m) (List.replicate m false ++ p.1)
            else iterUnary step (fun _ ↦ []) p m).length ≤ p.1.length + (m + 1) + 1
          split_ifs
          · dsimp only [addBits, normalizeBits]
            rw [List.length_reverse]
            have h1 := trimStep_length_le
              ((iterUnary addStep (fun _ ↦ [false])
                (iterUnary step (fun _ ↦ []) p m, List.replicate m false ++ p.1)
                (max (iterUnary step (fun _ ↦ []) p m).length
                  (List.replicate m false ++ p.1).length)).tail.reverse ++
                [(iterUnary addStep (fun _ ↦ [false])
                  (iterUnary step (fun _ ↦ []) p m, List.replicate m false ++ p.1)
                  (max (iterUnary step (fun _ ↦ []) p m).length
                    (List.replicate m false ++ p.1).length)).headD false])
              ((iterUnary addStep (fun _ ↦ [false])
                (iterUnary step (fun _ ↦ []) p m, List.replicate m false ++ p.1)
                (max (iterUnary step (fun _ ↦ []) p m).length
                  (List.replicate m false ++ p.1).length)).tail.reverse ++
                [(iterUnary addStep (fun _ ↦ [false])
                  (iterUnary step (fun _ ↦ []) p m, List.replicate m false ++ p.1)
                  (max (iterUnary step (fun _ ↦ []) p m).length
                    (List.replicate m false ++ p.1).length)).headD false]).length
            have hadd_len : ∀ x y k,
                (iterUnary addStep (fun _ ↦ [false]) (x, y) k).length = k + 1 := by
              intro x y k
              induction k with
              | zero => simp [iterUnary_zero]
              | succ k ihk => rw [iterUnary_succ]; simp [addStep, ihk]
            simp only [List.length_append, List.length_reverse, List.length_tail,
              List.length_replicate, List.length_cons, List.length_nil] at h1 ⊢
            rw [hadd_len] at h1 ⊢
            omega
          · omega
      have h1 := hlen_bound j hj
      simp only [enc0, length_encodeProdList, eid, id_eq, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
  exact hiter.comp computableInPolyTime_normalizeBits

/-- Convert a unary natural number `n` into `encodeBinaryNat n` in polynomial time. -/
def encodeNatUnary (n : ℕ) : List Bool :=
  iterUnary (fun p : (ℕ × ℕ) × List Bool ↦ addBits p.2 [true]) (fun _ ↦ []) n n

theorem encodeNatUnary_eq (n : ℕ) : encodeNatUnary n = encodeBinaryNat n := by
  induction n with
  | zero => simp [encodeNatUnary, iterUnary_zero]
  | succ n ih =>
    dsimp only [encodeNatUnary] at ih ⊢
    rw [iterUnary_succ]
    have haut : ∀ k m,
        iterUnary (fun p : (ℕ × ℕ) × List Bool ↦ addBits p.2 [true]) (fun _ ↦ []) k m =
        iterUnary (fun p : (ℕ × ℕ) × List Bool ↦ addBits p.2 [true]) (fun _ ↦ []) n m := by
      intro k m
      induction m with
      | zero => simp only [iterUnary_zero]
      | succ m ihm => rw [iterUnary_succ, iterUnary_succ, ihm]
    rw [haut (n + 1) n, ih]
    have h1 : [true] = encodeBinaryNat 1 := by simp [encodeBinaryNat_def, Nat.one_bits]
    rw [h1, addBits_encodeBinaryNat]

/-- `encodeNatUnary` is computable in polynomial time from `unaryUnit` to `List Bool`. -/
theorem computableInPolyTime_encodeNatUnary :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) encodeNatUnary := by
  let eid : List Bool → List Bool := id
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) eid) eid
      (fun p : (ℕ × ℕ) × List Bool ↦ addBits p.2 [true]) :=
    ((psnd (encodeProdList unaryUnit unaryUnit) eid).prodMk (pconst [true])).comp
      computableInPolyTime_addBits
  refine (computableInPolyTime_id unaryUnit).iterate_unary (pconst []) hstep
    (Polynomial.X + Polynomial.C 1) fun n j hj ↦ ?_
  simp only [id_eq] at hj
  have haut : ∀ m k, iterUnary (fun p : (ℕ × ℕ) × List Bool ↦ addBits p.2 [true]) (fun _ ↦ []) k m =
      encodeNatUnary m := by
    intro m
    induction m with
    | zero => intro k; simp [encodeNatUnary, iterUnary_zero]
    | succ m ihm =>
      intro k
      dsimp only [encodeNatUnary]
      rw [iterUnary_succ, iterUnary_succ, ihm k, ihm (m + 1)]
  rw [haut j n, encodeNatUnary_eq]
  have hlen := (length_encodeBinaryNat_le j).trans (Nat.add_le_add_right (Nat.log_le_self 2 j) 1)
  have hlen_le : (encodeBinaryNat j).length ≤ n + 1 := hlen.trans (by omega)
  simp only [length_unaryUnit, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

/-- Binary power `encodeBinaryNat (base ^ exp)` computed from unary `(base, exp)`. -/
def powBitsUnary (base exp : ℕ) : List Bool :=
  iterUnary (fun p : ((ℕ × ℕ) × ℕ) × List Bool ↦ mulBits p.2 (encodeNatUnary p.1.1.1))
    (fun _ ↦ [true]) (base, exp) exp

theorem powBitsUnary_eq (base exp : ℕ) :
    powBitsUnary base exp = encodeBinaryNat (base ^ exp) := by
  induction exp with
  | zero => simp [powBitsUnary, iterUnary_zero, encodeBinaryNat_def, Nat.one_bits]
  | succ exp ih =>
    dsimp only [powBitsUnary] at ih ⊢
    rw [iterUnary_succ]
    have haut : ∀ m,
        iterUnary (fun p : ((ℕ × ℕ) × ℕ) × List Bool ↦ mulBits p.2 (encodeNatUnary p.1.1.1))
          (fun _ ↦ [true]) (base, exp + 1) m =
        iterUnary (fun p : ((ℕ × ℕ) × ℕ) × List Bool ↦ mulBits p.2 (encodeNatUnary p.1.1.1))
          (fun _ ↦ [true]) (base, exp) m := by
      intro m
      induction m with
      | zero => simp only [iterUnary_zero]
      | succ m ihm => rw [iterUnary_succ, iterUnary_succ, ihm]
    rw [haut exp, ih, encodeNatUnary_eq, mulBits_encodeBinaryNat, pow_succ]

/-- `powBitsUnary` is computable in polynomial time. -/
theorem computableInPolyTime_powBitsUnary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ powBitsUnary p.1 p.2) := by
  let eid : List Bool → List Bool := id
  let enc0 := encodeProdList unaryUnit unaryUnit
  let enc1 := encodeProdList (encodeProdList enc0 unaryUnit) eid
  have hq11 : ComputableInPolyTime enc1 enc0 (fun q ↦ q.1.1) :=
    (pfst (encodeProdList enc0 unaryUnit) eid).comp (pfst enc0 unaryUnit)
  have hstep : ComputableInPolyTime enc1 eid
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ mulBits q.2 (encodeNatUnary q.1.1.1)) :=
    ((psnd (encodeProdList enc0 unaryUnit) eid).prodMk
      ((hq11.comp (pfst unaryUnit unaryUnit)).comp computableInPolyTime_encodeNatUnary)).comp
      computableInPolyTime_mulBits
  refine (psnd unaryUnit unaryUnit).iterate_unary (pconst [true]) hstep
    (Polynomial.X ^ 2 + Polynomial.C 1) fun p j _ ↦ ?_
  have haut : ∀ m e,
      iterUnary (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ mulBits q.2 (encodeNatUnary q.1.1.1))
        (fun _ ↦ [true]) (p.1, e) m = powBitsUnary p.1 m := by
    intro m
    induction m with
    | zero => intro e; simp [powBitsUnary, iterUnary_zero]
    | succ m ihm =>
      intro e
      dsimp only [powBitsUnary]
      rw [iterUnary_succ, iterUnary_succ, ihm e, ihm (m + 1)]
  rw [haut j p.2, powBitsUnary_eq]
  have hpow_le : p.1 ^ j ≤ 2 ^ (p.1 * j) := by
    calc p.1 ^ j ≤ (2 ^ p.1) ^ j := Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) j
      _ = 2 ^ (p.1 * j) := by rw [← pow_mul]
  have hlen : (encodeBinaryNat (p.1 ^ j)).length ≤ p.1 * j + 1 := by
    rcases eq_or_ne (p.1 ^ j) 0 with h0 | hne
    · simp [h0]
    · have hlog : Nat.log 2 (p.1 ^ j) ≤ p.1 * j :=
        (Nat.log_mono_right hpow_le).trans_eq (Nat.log_pow (by decide) _)
      exact (length_encodeBinaryNat_le _).trans (by omega)
  have hmul_le : p.1 * j ≤ (enc0 p).length ^ 2 := by
    simp only [enc0, length_encodeProdList, length_unaryUnit]
    nlinarith
  have hlen_poly : (encodeBinaryNat (p.1 ^ j)).length ≤ (enc0 p).length ^ 2 + 1 := by omega
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  omega

/-- Binary maximum of two bit lists `a, b : List Bool`. -/
def maxBits (a b : List Bool) : List Bool :=
  let step : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun p ↦
    let aj := p.1.1.1.getD p.1.2 false
    let bj := p.1.1.2.getD p.1.2 false
    if aj == bj then p.2 else [aj]
  let ge := (iterUnary step (fun _ ↦ [true]) (a, b) (max a.length b.length)).headD false
  normalizeBits (if ge then a else b)

/-- Definitional unfolding of `maxBits`. -/
lemma maxBits_def (a b : List Bool) :
    maxBits a b =
      let step : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun p ↦
        let aj := p.1.1.1.getD p.1.2 false
        let bj := p.1.1.2.getD p.1.2 false
        if aj == bj then p.2 else [aj]
      let ge := (iterUnary step (fun _ ↦ [true]) (a, b) (max a.length b.length)).headD false
      normalizeBits (if ge then a else b) := rfl

theorem bitsToNat_maxBits (a b : List Bool) :
    bitsToNat (maxBits a b) = max (bitsToNat a) (bitsToNat b) := by
  let step : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun p ↦
    let aj := p.1.1.1.getD p.1.2 false
    let bj := p.1.1.2.getD p.1.2 false
    if aj == bj then p.2 else [aj]
  have hinv : ∀ k,
      let st := iterUnary step (fun _ ↦ [true]) (a, b) k
      st.length = 1 ∧
        (st.headD false = true ↔ bitsToNat (b.take k) ≤ bitsToNat (a.take k)) := by
    intro k
    induction k with
    | zero => simp [iterUnary_zero]
    | succ k ih =>
      obtain ⟨hlen, hiff⟩ := ih
      rw [iterUnary_succ]
      change (if (a.getD k false == b.getD k false) = true then
          iterUnary step (fun _ ↦ [true]) (a, b) k
        else [a.getD k false]).length = 1 ∧
        ((if (a.getD k false == b.getD k false) = true then
          iterUnary step (fun _ ↦ [true]) (a, b) k
        else [a.getD k false]).headD false = true ↔
          bitsToNat (b.take (k + 1)) ≤ bitsToNat (a.take (k + 1)))
      rw [bitsToNat_take_succ, bitsToNat_take_succ]
      have hlt_pow : ∀ (m : ℕ) (u : List Bool), bitsToNat (u.take m) < 2 ^ m := by
        intro m
        induction m with
        | zero => intro u; simp
        | succ m ihm =>
          intro u
          cases u with
          | nil => simp
          | cons bit rest =>
            simp only [List.take_succ_cons, bitsToNat_cons, pow_succ']
            have := ihm rest
            cases bit <;> simp <;> omega
      have ha_lt := hlt_pow k a
      have hb_lt := hlt_pow k b
      cases ha : a.getD k false <;> cases hb : b.getD k false
      · simp only [beq_self_eq_true, ↓reduceIte, hlen, hiff, Bool.false_eq_true, mul_zero,
          add_zero, true_and]
      · simp only [show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          List.length_singleton, List.headD_cons, mul_zero, add_zero, mul_one, true_and]
        exact ⟨False.elim, fun hle ↦ by omega⟩
      · simp only [show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          List.length_singleton, List.headD_cons, mul_one, mul_zero, add_zero, true_and]
        exact ⟨fun _ ↦ by omega, fun _ ↦ trivial⟩
      · simp only [beq_self_eq_true, ↓reduceIte, hlen, hiff, mul_one, true_and]
        exact ⟨fun hle ↦ by omega, fun hle ↦ by omega⟩
  dsimp only [maxBits]
  rw [bitsToNat_normalizeBits]
  obtain ⟨_, hiff⟩ := hinv (max a.length b.length)
  rw [List.take_of_length_le (le_max_left _ _), List.take_of_length_le (le_max_right _ _)] at hiff
  by_cases hge : (iterUnary step (fun _ ↦ [true]) (a, b) (max a.length b.length)).headD false = true
  · rw [ite_eq_left hge]
    exact (max_eq_left (hiff.mp hge)).symm
  · have hnot : ¬ bitsToNat b ≤ bitsToNat a := fun hle ↦ hge (hiff.mpr hle)
    rw [ite_eq_right hge]
    exact (max_eq_right (by omega)).symm

@[simp] theorem maxBits_encodeBinaryNat (m n : ℕ) :
    maxBits (encodeBinaryNat m) (encodeBinaryNat n) = encodeBinaryNat (max m n) := by
  have h1 := bitsToNat_maxBits (encodeBinaryNat m) (encodeBinaryNat n)
  rw [bitsToNat_encodeBinaryNat, bitsToNat_encodeBinaryNat] at h1
  have h2 := congrArg encodeBinaryNat h1
  rw [encodeBinaryNat_bitsToNat] at h2
  dsimp only [maxBits] at h2 ⊢
  rwa [normalizeBits_normalizeBits] at h2

/-- `maxBits` is computable in polynomial time on `FinTM2`. -/
theorem computableInPolyTime_maxBits :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ maxBits p.1 p.2) := by
  let eid : List Bool → List Bool := id
  let enc0 := encodeProdList eid eid
  let enc1 := encodeProdList (encodeProdList enc0 unaryUnit) eid
  let step : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun p ↦
    let aj := p.1.1.1.getD p.1.2 false
    let bj := p.1.1.2.getD p.1.2 false
    if aj == bj then p.2 else [aj]
  have hq11 : ComputableInPolyTime enc1 enc0 (fun q ↦ q.1.1) :=
    (pfst (encodeProdList enc0 unaryUnit) eid).comp (pfst enc0 unaryUnit)
  have hq12 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.2) :=
    (pfst (encodeProdList enc0 unaryUnit) eid).comp (psnd enc0 unaryUnit)
  have haj : ComputableInPolyTime enc1 encodeBool (fun q ↦ q.1.1.1.getD q.1.2 false) :=
    ((hq11.comp (pfst eid eid)).prodMk hq12).comp computableInPolyTime_list_getD
  have hbj : ComputableInPolyTime enc1 encodeBool (fun q ↦ q.1.1.2.getD q.1.2 false) :=
    ((hq11.comp (psnd eid eid)).prodMk hq12).comp computableInPolyTime_list_getD
  have hstep : ComputableInPolyTime enc1 eid step :=
    ComputableInPolyTime.ite (haj.beq_bool hbj) (psnd (encodeProdList enc0 unaryUnit) eid)
      (haj.comp computableInPolyTime_list_encodeBool_to_list)
  have ha_len : ComputableInPolyTime enc0 unaryUnit (fun p : List Bool × List Bool ↦ p.1.length) :=
    (pfst eid eid).comp (computableInPolyTime_length eid)
  have hb_len : ComputableInPolyTime enc0 unaryUnit (fun p : List Bool × List Bool ↦ p.2.length) :=
    (psnd eid eid).comp (computableInPolyTime_length eid)
  have hbound : ComputableInPolyTime enc0 unaryUnit
      (fun p : List Bool × List Bool ↦ max p.1.length p.2.length) :=
    (ComputableInPolyTime.ite (plt ha_len hb_len) hb_len ha_len).of_eq fun ⟨a, b⟩ ↦ by
      by_cases h : a.length < b.length
      · simp [h, max_eq_right (le_of_lt h)]
      · simp [h, max_eq_left (by omega : b.length ≤ a.length)]
  have hiter := hbound.iterate_unary (pconst [true]) hstep (Polynomial.C 1) fun p j _ ↦ by
    have hlen1 : ∀ m, (iterUnary step (fun _ ↦ [true]) p m).length = 1 := by
      intro m
      induction m with
      | zero => simp [iterUnary_zero]
      | succ m ihm =>
        rw [iterUnary_succ]
        change (if (p.1.getD m false == p.2.getD m false) = true then
            iterUnary step (fun _ ↦ [true]) p m
          else [p.1.getD m false]).length = 1
        split_ifs
        · exact ihm
        · rfl
    rw [hlen1 j]; simp
  have hge := hiter.comp computableInPolyTime_list_headD
  exact (ComputableInPolyTime.ite hge (pfst eid eid) (psnd eid eid)).comp
    computableInPolyTime_normalizeBits

end Papers.arxiv_1204_1580
