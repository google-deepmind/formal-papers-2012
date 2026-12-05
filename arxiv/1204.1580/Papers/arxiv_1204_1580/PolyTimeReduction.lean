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

public import Papers.arxiv_1204_1580.DyadicRationalPolyTime
public import PaperLib.Computability.Complexity.CookLevin.Reduction

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Polynomial-Time Karp Reduction from Bounded-Entry Spark (`Problem 3`) to `(RIP)ᶜ` (`Problem 2`)

Formalizes the polynomial-time many-one reduction of Theorem 4 (`\label{thm.rip}`, lines 118--163
of `rip_np_hard.tex`) from `boundedSparkLanguage p` (`Problem 3`) to `(ripLanguage)ᶜ` (`Problem 2`):

- **Reduction map (`sparkToRIP`)**: maps a `SparkInstance` $I = (M, N, \Psi, K)$ with entries
  bounded by $2^{p(M + N)}$ to the scaled rational `RIPInstance`
  $(M, N, C^{-1}\Psi, K, \delta)$ where $C = 2^{\lceil \log_2(\sqrt{MN}\,\|\Psi\|_{\max}) \rceil}$
  (`dyadicScale`) and $\delta = 1 - 2^{-5 M N \max(1, p(M + N))}$ (`ripDeltaRat`).
- **Exact membership equivalence (`sparkToRIP_mem_iff`)**:
  `I ∈ boundedSparkLanguage p ↔ sparkToRIP p I ∈ (ripLanguage)ᶜ`, combining Direction (i)
  (`not_isRestrictedIsometry_of_mem_sparkLanguage`) and Direction (ii)
  (`scaledMatrixReal_isRestrictedIsometry_of_not_mem_sparkLanguage`).
- **Deterministic polynomial-time computability (`computableInPolyTime_sparkToRIP`)**:
  realizes `encodeRIPInstance ∘ sparkToRIP p` on `FinTM2` in deterministic polynomial time via
  `sparkToRIPBits p` and `ComputableInPolyTime.reencode`, yielding
  `polyTimeManyOneReducible_boundedSpark_rip_compl` and `isNPHard_ripCompl_of_threeSAT_reducible`.

## Main declarations

- `Papers.arxiv_1204_1580.sparkToRIP`
- `Papers.arxiv_1204_1580.sparkToRIP_mem_iff`
- `Papers.arxiv_1204_1580.sparkToRIPBits`,
  `Papers.arxiv_1204_1580.sparkToRIPBits_encodeSparkInstance`,
  `Papers.arxiv_1204_1580.computableInPolyTime_sparkToRIPBits`,
  `Papers.arxiv_1204_1580.computableInPolyTime_sparkToRIP`
- `Papers.arxiv_1204_1580.polyTimeManyOneReducible_boundedSpark_rip_compl`,
  `Papers.arxiv_1204_1580.isNPHard_ripCompl_of_threeSAT_reducible`

## Source correspondence

- `rip_np_hard.tex`:
  - `\label{thm.rip}` (`Theorem 4`, lines 118--163): Karp reduction from `Problem 3`
    (`boundedSparkLanguage p`) to the complement of `Problem 2` (`(ripLanguage)ᶜ`).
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
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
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

/-! ### Section 1: Reduction Map `sparkToRIP` and Exact Equisatisfiability -/

/-- Karp reduction from `boundedSparkLanguage p` (`Problem 3`) to `(ripLanguage)ᶜ` (`Problem 2`):
maps `(M, N, Ψ, K)` with `M ≥ 1`, `1 ≤ K ≤ N`, and `maxEntryAbs Ψ ≤ 2 ^ p.eval (M + N)` to the
scaled dyadic rational instance `(M, N, C⁻¹ Ψ, K, 1 - 2 ^ (-5 * M * N * max 1 (p.eval (M + N))))`,
routing zero-row and out-of-range instances to the canonical witnesses `noRIPInstance` and
`yesRIPInstance`. -/
def sparkToRIP (p : Polynomial ℕ) (I : SparkInstance) : RIPInstance :=
  if I.M = 0 then
    if 1 ≤ I.K ∧ I.K ≤ I.N then noRIPInstance else yesRIPInstance
  else if 1 ≤ I.K ∧ I.K ≤ I.N ∧ maxEntryAbs I.Ψ ≤ 2 ^ p.eval (I.M + I.N) then
    let B := max 1 (p.eval (I.M + I.N))
    ⟨I.M, I.N, scaledMatrixRat I, I.K, ripDeltaRat I.M I.N B⟩
  else
    yesRIPInstance

private lemma ripDeltaRat_pos {M N B : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hB : 1 ≤ B) :
    0 < ripDeltaRat M N B := by
  have hexp : 1 ≤ ripDeltaExp M N B := by
    rw [ripDeltaExp_def]
    have h1 : 1 ≤ M * N := Nat.mul_pos hM hN
    have h2 : 1 ≤ M * N * B := Nat.mul_pos h1 hB
    have h3 : 5 * M * N * B = 5 * (M * N * B) := by ring
    omega
  have hpow : (2 : ℚ) ≤ ((2 ^ ripDeltaExp M N B : ℕ) : ℚ) := by
    have h2 : 2 ≤ 2 ^ ripDeltaExp M N B :=
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ ripDeltaExp M N B := Nat.pow_le_pow_right (by decide) hexp
    exact_mod_cast h2
  rw [ripDeltaRat_def]
  have hdiv : (1 : ℚ) / ((2 ^ ripDeltaExp M N B : ℕ) : ℚ) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  linarith

private lemma ripDeltaRat_lt_one (M N B : ℕ) : ripDeltaRat M N B < 1 := by
  rw [ripDeltaRat_def]
  have hpos : (0 : ℚ) < 1 / ((2 ^ ripDeltaExp M N B : ℕ) : ℚ) := by positivity
  linarith

/-- Exact membership equivalence for Theorem 4:
`I ∈ boundedSparkLanguage p ↔ sparkToRIP p I ∈ (ripLanguage)ᶜ`. -/
theorem sparkToRIP_mem_iff (p : Polynomial ℕ) (I : SparkInstance) :
    I ∈ boundedSparkLanguage p ↔ sparkToRIP p I ∈ (ripLanguage)ᶜ := by
  rw [Set.mem_compl_iff, mem_boundedSparkLanguage_iff]
  by_cases hM0 : I.M = 0
  · have hmax : maxEntryAbs I.Ψ ≤ 2 ^ p.eval (I.M + I.N) := by
      have h0 : maxEntryAbs I.Ψ = 0 :=
        Nat.eq_zero_of_le_zero (Finset.sup_le fun q _ ↦ by have := q.1.2; omega)
      rw [h0]
      exact Nat.zero_le _
    have hspark : I ∈ sparkLanguage ↔ 1 ≤ I.K ∧ I.K ≤ I.N := by
      rw [mem_sparkLanguage_iff]
      refine ⟨fun ⟨hK1, S, hScard, _⟩ ↦ ⟨hK1, ?_⟩, fun ⟨hK1, hKN⟩ ↦ ⟨hK1, ?_⟩⟩
      · calc I.K = S.card := hScard.symm
          _ ≤ Fintype.card (Fin I.N) := Finset.card_le_univ S
          _ = I.N := Fintype.card_fin I.N
      · obtain ⟨S, _, hScard⟩ :=
          Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin I.N)))
            (by simpa [Finset.card_univ, Fintype.card_fin] using hKN)
        refine ⟨S, hScard, ?_⟩
        rw [Fintype.not_linearIndependent_iff]
        have hSpos : 0 < S.card := by omega
        obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hSpos
        refine ⟨fun _ ↦ 1, ?_, ⟨j₀, hj₀⟩, one_ne_zero⟩
        ext i
        have hlt := i.2
        omega
    dsimp only [sparkToRIP]
    rw [ite_eq_left hM0]
    by_cases hKN : 1 ≤ I.K ∧ I.K ≤ I.N
    · rw [ite_eq_left hKN]
      have hno : noRIPInstance ∉ ripLanguage := noRIPInstance_not_mem_ripLanguage
      simp only [hspark, hKN, and_self, hmax, true_iff]
      exact hno
    · rw [ite_eq_right hKN]
      have hyes : yesRIPInstance ∈ ripLanguage := yesRIPInstance_mem_ripLanguage
      simp only [hspark, hKN, false_and, false_iff, not_not]
      exact hyes
  · have hM1 : 1 ≤ I.M := Nat.pos_of_ne_zero hM0
    dsimp only [sparkToRIP]
    rw [ite_eq_right hM0]
    by_cases hcond : 1 ≤ I.K ∧ I.K ≤ I.N ∧ maxEntryAbs I.Ψ ≤ 2 ^ p.eval (I.M + I.N)
    · rw [ite_eq_left hcond]
      rcases hcond with ⟨hK1, hKN, hP⟩
      have hN1 : 1 ≤ I.N := hK1.trans hKN
      let B := max 1 (p.eval (I.M + I.N))
      have hB1 : 1 ≤ B := le_max_left 1 _
      have hPB : maxEntryAbs I.Ψ ≤ 2 ^ B :=
        hP.trans (Nat.pow_le_pow_right (by decide) (le_max_right 1 _))
      have hδ0 : 0 < ripDeltaRat I.M I.N B := ripDeltaRat_pos hM1 hN1 hB1
      have hδ1 : ripDeltaRat I.M I.N B < 1 := ripDeltaRat_lt_one I.M I.N B
      have hδ1_real : (ripDeltaRat I.M I.N B : ℝ) < 1 := by exact_mod_cast hδ1
      have hmem_iff :
          (⟨I.M, I.N, scaledMatrixRat I, I.K, ripDeltaRat I.M I.N B⟩ : RIPInstance) ∈
            ripLanguage ↔
            (scaledMatrixReal I).IsRestrictedIsometry I.K (ripDeltaRat I.M I.N B : ℝ) := by
        simp only [mem_ripLanguage_iff, hK1, hδ0, hδ1, true_and, scaledMatrixRat_map_ratCast]
      rw [hmem_iff]
      simp only [hP, and_true]
      refine ⟨fun hsp hrip ↦ not_isRestrictedIsometry_of_mem_sparkLanguage hsp hδ1_real hrip,
        fun hnot_rip ↦ ?_⟩
      by_contra hnot_sp
      exact hnot_rip
        (scaledMatrixReal_isRestrictedIsometry_of_not_mem_sparkLanguage hK1 hKN hnot_sp hB1 hPB)
    · rw [ite_eq_right hcond]
      have hnot_lhs : ¬ (I ∈ sparkLanguage ∧ maxEntryAbs I.Ψ ≤ 2 ^ p.eval (I.M + I.N)) := by
        rintro ⟨⟨hK1, S, hScard, _⟩, hP⟩
        have hKN : I.K ≤ I.N := by
          calc I.K = S.card := hScard.symm
            _ ≤ Fintype.card (Fin I.N) := Finset.card_le_univ S
            _ = I.N := Fintype.card_fin I.N
        exact hcond ⟨hK1, hKN, hP⟩
      have hyes : yesRIPInstance ∈ ripLanguage := yesRIPInstance_mem_ripLanguage
      simp only [hnot_lhs, false_iff, not_not]
      exact hyes

/-! ### Section 2: Bit-Level Realization and Polynomial-Time Computability -/

/-- Decide in polynomial time whether `P = encodeBinaryNat n` satisfies `n ≤ 2 ^ E`. -/
def isPow2BoundBits (P : List Bool) (E : ℕ) : Bool :=
  decide (P.length ≤ E) ||
    (decide (P.length = E + 1) && (List.range E).all fun i ↦ !(P.getD i false))

private lemma encodeBinaryNat_two_pow (E : ℕ) :
    encodeBinaryNat (2 ^ E) = List.replicate E false ++ [true] := by
  induction E with
  | zero =>
    rw [pow_zero, encodeBinaryNat_def, Nat.one_bits, List.replicate_zero, List.nil_append]
  | succ E ih =>
    have hpow : 2 ^ (E + 1) = 2 * 2 ^ E := by ring
    rw [hpow, encodeBinaryNat_def, Nat.bit0_bits (2 ^ E) (pow_ne_zero E (by decide)),
      ← encodeBinaryNat_def, ih, List.replicate_succ, List.cons_append]

private lemma isPow2BoundBits_encodeBinaryNat (n E : ℕ) :
    isPow2BoundBits (encodeBinaryNat n) E = true ↔ n ≤ 2 ^ E := by
  dsimp only [isPow2BoundBits]
  rw [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  by_cases hn0 : n = 0
  · subst hn0
    simp [encodeBinaryNat_zero]
  · have hlen : (encodeBinaryNat n).length = Nat.size n := by
      rw [encodeBinaryNat_def, Nat.size_eq_bits_len]
    by_cases hlt : n < 2 ^ E
    · have hsize : Nat.size n ≤ E := Nat.size_le.mpr hlt
      simp [hlen, hsize, le_of_lt hlt]
    · by_cases heq : n = 2 ^ E
      · subst heq
        rw [encodeBinaryNat_two_pow]
        simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
          List.mem_range, Bool.not_eq_true']
        refine ⟨fun _ ↦ le_rfl, fun _ ↦ Or.inr ⟨trivial, fun i hi ↦ ?_⟩⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hi]),
          List.getElem?_replicate]
        simp [hi]
      · have hgt : 2 ^ E < n := by omega
        have hsize_gt : E < Nat.size n := by
          by_contra hle
          have := Nat.size_le.mp (by omega : Nat.size n ≤ E)
          omega
        have hnot_le : ¬ ((encodeBinaryNat n).length ≤ E) := by omega
        refine ⟨?_, fun h ↦ by omega⟩
        rintro (h1 | ⟨hlen1, hall⟩)
        · exact (hnot_le h1).elim
        · exfalso
          have hlast : (encodeBinaryNat n)[E]? = some true := by
            have hne := encodeBinaryNat_ne_nil hn0
            have hgl := List.getLast?_eq_some_getLast hne
            rw [List.getLast?_eq_getElem?, hlen1] at hgl
            simp only [Nat.add_sub_cancel] at hgl
            rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hgl
            rw [List.getElem?_eq_getElem (by omega)]
            exact congrArg some (hgl.trans (encodeBinaryNat_getLast hn0))
          have hbits_eq : encodeBinaryNat n = List.replicate E false ++ [true] := by
            refine List.ext_getElem (by simp [hlen1]) fun i hi1 hi2 ↦ ?_
            by_cases hiE : i < E
            · have halli := hall i (List.mem_range.mpr hiE)
              simp only [Bool.not_eq_true', List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hi1, Option.getD_some] at halli
              rw [List.getElem_append_left (by simp [hiE]), List.getElem_replicate]
              exact halli
            · obtain rfl : i = E := by omega
              have hE1 : (encodeBinaryNat n)[i] = true := by
                have := hlast
                rw [List.getElem?_eq_getElem hi1, Option.some.injEq] at this
                exact this
              rw [hE1, List.getElem_append_right (by simp)]
              simp
          have hn_eq : n = 2 ^ E := by
            rw [← bitsToNat_encodeBinaryNat n, hbits_eq, bitsToNat_append,
              bitsToNat_replicate_false, List.length_replicate, bitsToNat_def]
            simp
          exact heq hn_eq

private lemma computableInPolyTime_isPow2BoundBits :
    ComputableInPolyTime (encodeProdList id unaryUnit) encodeBool
      (fun p ↦ isPow2BoundBits p.1 p.2) := by
  let eid : List Bool → List Bool := id
  let enc := encodeProdList eid unaryUnit
  let enc2 := encodeProdList enc unaryUnit
  have hP : ComputableInPolyTime enc eid (fun p ↦ p.1) := pfst eid unaryUnit
  have hE : ComputableInPolyTime enc unaryUnit (fun p ↦ p.2) := psnd eid unaryUnit
  have hlenP : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.length) :=
    hP.comp (computableInPolyTime_length eid)
  have hc1 : ComputableInPolyTime enc encodeBool (fun p ↦ decide (p.1.length ≤ p.2)) :=
    ple hlenP hE
  have hc2 : ComputableInPolyTime enc encodeBool (fun p ↦ decide (p.1.length = p.2 + 1)) :=
    peq hlenP (padd hE (pconst 1))
  have hpred : ComputableInPolyTime enc2 encodeBool
      (fun q ↦ !(q.1.1.getD q.2 false)) :=
    ((((pfst enc unaryUnit).comp (pfst eid unaryUnit)).prodMk
      (psnd enc unaryUnit)).comp computableInPolyTime_list_getD).not
  have hall : ComputableInPolyTime enc encodeBool
      (fun p ↦ (List.range p.2).all fun i ↦ !(p.1.getD i false)) :=
    (hE.forall_lt hpred).of_eq fun p ↦ by
      dsimp only [Function.comp_def, eid, id_eq]
  exact (hc1.or (hc2.and hall)).of_eq fun p ↦ by
    dsimp only [isPow2BoundBits, Function.comp_def, eid, id_eq]

private lemma extractNatBits_length_le (w : List Bool) (k : ℕ) :
    (extractNatBits w k).length ≤ w.length := by
  let init : List Bool × ℕ → List Bool := fun x ↦ if x.2 = 0 then [true] else [false]
  have hinv : ∀ m,
      let s := iterUnary extractStep init (w, k) m
      (s.headD false = true → s.length ≤ m + 1) ∧
      (s.headD false = false → s.length ≤ k + 1 ∨ s.length ≤ m + k + 2) := by
    intro m
    induction m with
    | zero =>
      simp only [iterUnary_zero, init]
      by_cases hk0 : k = 0 <;> simp [hk0]
    | succ m ihm =>
      rw [iterUnary_succ, extractStep_def]
      set s := iterUnary extractStep init (w, k) m
      dsimp only
      by_cases hhd : s.headD false = true
      · have hs_le := ihm.1 hhd
        have hs_pos : 0 < s.length := by
          cases hs : s with
          | nil => rw [hs] at hhd; simp at hhd
          | cons _ _ => simp
        rw [ite_eq_left hhd]
        by_cases hbit : w.getD (2 * m) false = true
        · rw [ite_eq_left hbit]
          simp only [List.headD_cons, Bool.true_eq_false, IsEmpty.forall_iff,
            and_true, List.length_cons, List.length_tail]
          omega
        · rw [ite_eq_right hbit]
          simp only [List.headD_cons, Bool.false_eq_true, IsEmpty.forall_iff,
            true_and, List.length_cons, List.length_append, List.length_replicate,
            List.length_tail]
          exact fun _ ↦ Or.inr (by omega)
      · have hhd_f : s.headD false = false := by
          cases hb : s.headD false with | false => rfl | true => exact (hhd hb).elim
        have hs_or := ihm.2 hhd_f
        rw [ite_eq_right hhd]
        by_cases hle : s.length ≤ k
        · rw [ite_eq_left hle]
          by_cases hbit : w.getD (2 * m) false = true
          · rw [ite_eq_left hbit]
            exact ⟨fun h ↦ (hhd h).elim, fun _ ↦ Or.inl (by omega)⟩
          · rw [ite_eq_right hbit]
            by_cases heq : s.length = k
            · rw [ite_eq_left heq]
              simp
            · rw [ite_eq_right heq]
              simp only [List.headD_cons, Bool.false_eq_true, IsEmpty.forall_iff,
                true_and, List.length_cons]
              exact fun _ ↦ Or.inl (by omega)
        · rw [ite_eq_right hle]
          exact ⟨fun h ↦ (hhd h).elim, fun _ ↦ Or.inr (by
            rcases hs_or with h1 | h2 <;> omega)⟩
  have hinit_eq : iterUnary extractStep (fun _ ↦ if k = 0 then [true] else [false])
      (w, k) (w.length / 2) = iterUnary extractStep init (w, k) (w.length / 2) := by
    have haux : ∀ m, iterUnary extractStep (fun _ ↦ if k = 0 then [true] else [false])
        (w, k) m = iterUnary extractStep init (w, k) m := by
      intro m
      induction m with
      | zero => simp [iterUnary_zero, init]
      | succ m ihm => rw [iterUnary_succ, iterUnary_succ, ihm]
    exact haux (w.length / 2)
  have hdiv : w.length / 2 ≤ w.length := Nat.div_le_self _ _
  rw [extractNatBits_def, List.length_reverse, hinit_eq]
  set s := iterUnary extractStep init (w, k) (w.length / 2)
  by_cases hhd : s.headD false = true
  · rw [ite_eq_left hhd, List.length_tail]
    have hs_le : s.length ≤ w.length / 2 + 1 := (hinv (w.length / 2)).1 hhd
    omega
  · have hhd_f : s.headD false = false := by
      cases hb : s.headD false with | false => rfl | true => exact (hhd hb).elim
    rw [ite_eq_right hhd, List.length_drop]
    have hs_or : s.length ≤ k + 1 ∨ s.length ≤ w.length / 2 + k + 2 :=
      (hinv (w.length / 2)).2 hhd_f
    rcases hs_or with h1 | h2 <;> omega

/-- Extract the `idx`-th binary natural number from `w` as a unary integer capped at
`w.length + 1`. -/
def extractNatCapped (w : List Bool) (idx : ℕ) : ℕ :=
  natFromBitsCapped (extractNatBits w idx) w.length

private lemma extractNatCapped_encodeBinaryNatList (ds : List ℕ) (idx : ℕ)
    (hle : ds.getD idx 0 ≤ (encodeBinaryNatList ds).length) :
    extractNatCapped (encodeBinaryNatList ds) idx = ds.getD idx 0 := by
  dsimp only [extractNatCapped]
  rw [extractNatBits_encodeBinaryNatList,
    natFromBitsCapped_eq_of_le _ (by rwa [bitsToNat_encodeBinaryNat]),
    bitsToNat_encodeBinaryNat]

private lemma computableInPolyTime_extractNatCapped :
    ComputableInPolyTime (encodeProdList id unaryUnit) unaryUnit
      (fun p ↦ extractNatCapped p.1 p.2) := by
  let eid : List Bool → List Bool := id
  let enc := encodeProdList eid unaryUnit
  have hw : ComputableInPolyTime enc eid (fun p ↦ p.1) := pfst eid unaryUnit
  have hbits : ComputableInPolyTime enc eid (fun p ↦ extractNatBits p.1 p.2) :=
    computableInPolyTime_extractNatBits
  exact (hbits.prodMk (hw.comp (computableInPolyTime_length eid))).comp
    computableInPolyTime_natFromBitsCapped

/-- Build the concatenated prefix-free dyadic rational chunks for the `mn = M * N` matrix entries
of `scaledMatrixRat I` directly from `w = encodeSparkInstance I` and scaling exponent `c`. -/
def buildScaledBodyBits (w : List Bool) (mn c : ℕ) : List Bool :=
  let step : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    let idx := q.1.2
    let chunk := dyadicEntryChunks q.1.1.2
      (extractNatBits q.1.1.1.1 (3 + 2 * idx))
      (extractNatBits q.1.1.1.1 (3 + 2 * idx + 1))
    let nxt := q.2 ++ chunk
    let cap := (q.1.1.1.2 + 1) * (4 * q.1.1.1.1.length + 2 * q.1.1.2 + 12)
    if nxt.length ≤ cap then nxt else []
  iterUnary step (fun _ ↦ []) ((w, mn), c) mn

private lemma dyadicEntryChunks_length_le (c : ℕ) (tagBits magBits : List Bool) :
    (dyadicEntryChunks c tagBits magBits).length ≤
      4 * max tagBits.length magBits.length + 2 * c + 12 := by
  have hchunk : ∀ b : List Bool, (encodeBinaryNatChunk b).length = 2 * b.length + 2 := by
    intro b
    rw [encodeBinaryNatChunk_def]
    simp
    omega
  rw [dyadicEntryChunks_def]
  split_ifs
  · simp [hchunk]
  · simp only [List.length_append, hchunk, List.length_drop, powBitsUnary_eq,
      encodeBinaryNat_two_pow, List.length_replicate, List.length_cons, List.length_nil]
    omega

private lemma buildScaledBodyBits_eq (w : List Bool) (mn c : ℕ) :
    buildScaledBodyBits w mn c =
      (List.range mn).flatMap fun idx ↦
        dyadicEntryChunks c
          (extractNatBits w (3 + 2 * idx))
          (extractNatBits w (3 + 2 * idx + 1)) := by
  let step : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    let idx := q.1.2
    let chunk := dyadicEntryChunks q.1.1.2
      (extractNatBits q.1.1.1.1 (3 + 2 * idx))
      (extractNatBits q.1.1.1.1 (3 + 2 * idx + 1))
    let nxt := q.2 ++ chunk
    let cap := (q.1.1.1.2 + 1) * (4 * q.1.1.1.1.length + 2 * q.1.1.2 + 12)
    if nxt.length ≤ cap then nxt else []
  have haux : ∀ k ≤ mn,
      iterUnary step (fun _ ↦ []) ((w, mn), c) k =
        (List.range k).flatMap fun idx ↦
          dyadicEntryChunks c
            (extractNatBits w (3 + 2 * idx))
            (extractNatBits w (3 + 2 * idx + 1)) := by
    intro k hk
    induction k with
    | zero => simp [iterUnary_zero]
    | succ k ihk =>
      rw [iterUnary_succ, ihk (by omega)]
      dsimp only [step]
      have hlen_chunk : ∀ idx,
          (dyadicEntryChunks c (extractNatBits w (3 + 2 * idx))
            (extractNatBits w (3 + 2 * idx + 1))).length ≤
            4 * w.length + 2 * c + 12 := by
        intro idx
        have h1 := extractNatBits_length_le w (3 + 2 * idx)
        have h2 := extractNatBits_length_le w (3 + 2 * idx + 1)
        exact (dyadicEntryChunks_length_le c _ _).trans (by omega)
      have hlen_prev :
          ((List.range k).flatMap fun idx ↦
            dyadicEntryChunks c (extractNatBits w (3 + 2 * idx))
              (extractNatBits w (3 + 2 * idx + 1))).length ≤
            k * (4 * w.length + 2 * c + 12) := by
        clear ihk hk
        induction k with
        | zero => simp
        | succ r ihr =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.length_append]
          have := hlen_chunk r
          have : (r + 1) * (4 * w.length + 2 * c + 12) =
              r * (4 * w.length + 2 * c + 12) + (4 * w.length + 2 * c + 12) := by ring
          omega
      have hfit :
          (((List.range k).flatMap fun idx ↦
            dyadicEntryChunks c (extractNatBits w (3 + 2 * idx))
              (extractNatBits w (3 + 2 * idx + 1))) ++
            dyadicEntryChunks c (extractNatBits w (3 + 2 * k))
              (extractNatBits w (3 + 2 * k + 1))).length ≤
            (mn + 1) * (4 * w.length + 2 * c + 12) := by
        rw [List.length_append]
        have := hlen_chunk k
        have hmul : (k + 1) * (4 * w.length + 2 * c + 12) ≤
            (mn + 1) * (4 * w.length + 2 * c + 12) :=
          Nat.mul_le_mul_right _ (by omega)
        have : (k + 1) * (4 * w.length + 2 * c + 12) =
            k * (4 * w.length + 2 * c + 12) + (4 * w.length + 2 * c + 12) := by ring
        omega
      rw [ite_eq_left hfit, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
  exact haux mn le_rfl

private lemma computableInPolyTime_buildScaledBodyBits :
    ComputableInPolyTime (encodeProdList (encodeProdList id unaryUnit) unaryUnit) id
      (fun p ↦ buildScaledBodyBits p.1.1 p.1.2 p.2) := by
  let eid : List Bool → List Bool := id
  let enc0 := encodeProdList eid unaryUnit
  let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList (encodeProdList enc1 unaryUnit) eid
  let step : (((List Bool × ℕ) × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    let idx := q.1.2
    let chunk := dyadicEntryChunks q.1.1.2
      (extractNatBits q.1.1.1.1 (3 + 2 * idx))
      (extractNatBits q.1.1.1.1 (3 + 2 * idx + 1))
    let nxt := q.2 ++ chunk
    let cap := (q.1.1.1.2 + 1) * (4 * q.1.1.1.1.length + 2 * q.1.1.2 + 12)
    if nxt.length ≤ cap then nxt else []
  have hw : ComputableInPolyTime enc2 eid (fun q ↦ q.1.1.1.1) :=
    (((pfst (encodeProdList enc1 unaryUnit) eid).comp (pfst enc1 unaryUnit)).comp
      (pfst enc0 unaryUnit)).comp (pfst eid unaryUnit)
  have hmn : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.1.2) :=
    (((pfst (encodeProdList enc1 unaryUnit) eid).comp (pfst enc1 unaryUnit)).comp
      (pfst enc0 unaryUnit)).comp (psnd eid unaryUnit)
  have hc : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.2) :=
    ((pfst (encodeProdList enc1 unaryUnit) eid).comp (pfst enc1 unaryUnit)).comp
      (psnd enc0 unaryUnit)
  have hidx : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) :=
    (pfst (encodeProdList enc1 unaryUnit) eid).comp (psnd enc1 unaryUnit)
  have hacc : ComputableInPolyTime enc2 eid (fun q ↦ q.2) :=
    psnd (encodeProdList enc1 unaryUnit) eid
  have hpos1 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ 3 + 2 * q.1.2) :=
    padd (pconst 3) (pmul (pconst 2) hidx)
  have hpos2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ 3 + 2 * q.1.2 + 1) :=
    padd hpos1 (pconst 1)
  have htag : ComputableInPolyTime enc2 eid (fun q ↦ extractNatBits q.1.1.1.1 (3 + 2 * q.1.2)) :=
    (hw.prodMk hpos1).comp computableInPolyTime_extractNatBits
  have hmag : ComputableInPolyTime enc2 eid
      (fun q ↦ extractNatBits q.1.1.1.1 (3 + 2 * q.1.2 + 1)) :=
    (hw.prodMk hpos2).comp computableInPolyTime_extractNatBits
  have hchunk : ComputableInPolyTime enc2 eid
      (fun q ↦ dyadicEntryChunks q.1.1.2
        (extractNatBits q.1.1.1.1 (3 + 2 * q.1.2))
        (extractNatBits q.1.1.1.1 (3 + 2 * q.1.2 + 1))) :=
    (hc.prodMk (htag.prodMk hmag)).comp computableInPolyTime_dyadicEntryChunks
  have hnxt : ComputableInPolyTime enc2 eid
      (fun q ↦ q.2 ++ dyadicEntryChunks q.1.1.2
        (extractNatBits q.1.1.1.1 (3 + 2 * q.1.2))
        (extractNatBits q.1.1.1.1 (3 + 2 * q.1.2 + 1))) :=
    papp hacc hchunk
  have hcap : ComputableInPolyTime enc2 unaryUnit
      (fun q ↦ (q.1.1.1.2 + 1) * (4 * q.1.1.1.1.length + 2 * q.1.1.2 + 12)) :=
    pmul (padd hmn (pconst 1))
      (padd (padd (pmul (pconst 4) (hw.comp (computableInPolyTime_length eid)))
        (pmul (pconst 2) hc)) (pconst 12))
  have hstep : ComputableInPolyTime enc2 eid step :=
    (ComputableInPolyTime.ite
      (ple (hnxt.comp (computableInPolyTime_length eid)) hcap)
      hnxt (pconst [])).of_eq fun q ↦ by
        dsimp only [step, Function.comp_def, eid, id_eq]
        simp only [decide_eq_true_eq]
  let pBound : Polynomial ℕ :=
    (Polynomial.X + Polynomial.C 1) * (Polynomial.C 4 * Polynomial.X + Polynomial.C 12)
  exact ((pfst enc0 unaryUnit).comp (psnd eid unaryUnit)).iterate_unary
    (pconst []) hstep pBound fun p j _ ↦ by
      have hlen : ∀ m,
          (iterUnary step (fun _ ↦ []) p m).length ≤
            (p.1.2 + 1) * (4 * p.1.1.length + 2 * p.2 + 12) := by
        intro m
        induction m with
        | zero => simp [iterUnary_zero]
        | succ m _ =>
          rw [iterUnary_succ]
          dsimp only [step]
          split_ifs <;> first | assumption | exact Nat.zero_le _
      refine (hlen j).trans ?_
      have hlen_p : (encodeProdList enc0 unaryUnit p).length =
          p.1.1.length + p.1.2 + p.2 := by
        simp only [enc0, length_encodeProdList, eid, id_eq, length_unaryUnit]
      simp only [pBound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, hlen_p]
      exact Nat.mul_le_mul (by omega) (by omega)

/-- Bit-string realization of `sparkToRIP p` on `encodeSparkInstance I`. -/
def sparkToRIPBits (p : Polynomial ℕ) (w : List Bool) : List Bool :=
  let mBits := extractNatBits w 0
  let nBits := extractNatBits w 1
  let kBits := extractNatBits w 2
  let validKN := ltBits [] kBits && !(ltBits nBits kBits)
  if mBits.isEmpty then
    if validKN then encodeRIPInstance noRIPInstance else encodeRIPInstance yesRIPInstance
  else if validKN then
    let M := extractNatCapped w 0
    let N := extractNatCapped w 1
    let K := extractNatCapped w 2
    let P := maxMatrixMagBits w (M * N)
    let E := p.eval (M + N)
    if isPow2BoundBits P E then
      let B := max 1 E
      let c := computeDyadicScaleExp M N P
      let dExp := 5 * M * N * B
      let hdr :=
        encodeBinaryNatChunk (encodeNatUnary M) ++
        encodeBinaryNatChunk (encodeNatUnary N) ++
        encodeBinaryNatChunk (encodeNatUnary K) ++
        encodeBinaryNatChunk [] ++
        encodeBinaryNatChunk (List.replicate dExp true) ++
        encodeBinaryNatChunk (List.replicate dExp false ++ [true])
      hdr ++ buildScaledBodyBits w (M * N) c
    else
      encodeRIPInstance yesRIPInstance
  else
    encodeRIPInstance yesRIPInstance

private lemma ripDeltaRat_num_den {M N B : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hB : 1 ≤ B) :
    intSignTag (ripDeltaRat M N B).num = 0 ∧
    (ripDeltaRat M N B).num.natAbs = 2 ^ ripDeltaExp M N B - 1 ∧
    (ripDeltaRat M N B).den = 2 ^ ripDeltaExp M N B := by
  have hexp : 1 ≤ ripDeltaExp M N B := by
    rw [ripDeltaExp_def]
    have h1 : 1 ≤ M * N := Nat.mul_pos hM hN
    have h2 : 1 ≤ M * N * B := Nat.mul_pos h1 hB
    have h3 : 5 * M * N * B = 5 * (M * N * B) := by ring
    omega
  have hpow_ge2 : 2 ≤ 2 ^ ripDeltaExp M N B :=
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ ripDeltaExp M N B := Nat.pow_le_pow_right (by decide) hexp
  have hpow_pos : 0 < 2 ^ ripDeltaExp M N B := by omega
  have hcop : Nat.Coprime (2 ^ ripDeltaExp M N B - 1) (2 ^ ripDeltaExp M N B) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hsub : 2 ^ ripDeltaExp M N B = (2 ^ ripDeltaExp M N B - 1) + 1 := by omega
    conv_lhs => rhs; rw [hsub]
    rw [Nat.gcd_self_add_right, Nat.gcd_one_right]
  let q : ℚ := ⟨((2 ^ ripDeltaExp M N B - 1 : ℕ) : ℤ), 2 ^ ripDeltaExp M N B,
    Nat.ne_of_gt hpow_pos, by simp only [Int.natAbs_natCast]; exact hcop⟩
  have hq_eq : ripDeltaRat M N B = q := by
    have hq_div : (q : ℚ) =
        (((2 ^ ripDeltaExp M N B - 1 : ℕ) : ℚ)) / (((2 ^ ripDeltaExp M N B : ℕ) : ℚ)) :=
      (Rat.num_div_den q).symm
    rw [hq_div, ripDeltaRat_def]
    have hne : (((2 ^ ripDeltaExp M N B : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [one_sub_div hne]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ ripDeltaExp M N B)]
    norm_num
  rw [hq_eq]
  refine ⟨?_, ?_, rfl⟩
  · dsimp only [q]
    rw [intSignTag_def]
    simp only [Nat.cast_nonneg, not_lt_of_ge, ↓reduceIte]
  · dsimp only [q]
    exact Int.natAbs_natCast _

private lemma encodeBinaryNat_two_pow_sub_one (d : ℕ) :
    encodeBinaryNat (2 ^ d - 1) = List.replicate d true := by
  induction d with
  | zero => simp [encodeBinaryNat_zero]
  | succ d ih =>
    have hsub : 2 ^ (d + 1) - 1 = 2 * (2 ^ d - 1) + 1 := by
      have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    rw [hsub, encodeBinaryNat_def, Nat.bit1_bits, ← encodeBinaryNat_def, ih, List.replicate_succ]

private lemma length_encodeBinaryNatList_ge_two_mul_length (ds : List ℕ) :
    2 * ds.length ≤ (encodeBinaryNatList ds).length := by
  rw [encodeBinaryNatList_eq_flatMap_chunk]
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have hchunk : 2 ≤ (encodeBinaryNatChunk (encodeBinaryNat d)).length := by
      rw [encodeBinaryNatChunk_def]
      simp
    omega

/-- `sparkToRIPBits p` agrees with `encodeRIPInstance ∘ sparkToRIP p` on every `SparkInstance`. -/
theorem sparkToRIPBits_encodeSparkInstance (p : Polynomial ℕ) (I : SparkInstance) :
    sparkToRIPBits p (encodeSparkInstance I) = encodeRIPInstance (sparkToRIP p I) := by
  have hmBits : extractNatBits (encodeSparkInstance I) 0 = encodeBinaryNat I.M := by
    have h := extractNatBits_encodeBinaryNatList (sparkToNatList I) 0
    rw [← encodeSparkInstance_def, sparkToNatList_def] at h
    simpa using h
  have hnBits : extractNatBits (encodeSparkInstance I) 1 = encodeBinaryNat I.N := by
    have h := extractNatBits_encodeBinaryNatList (sparkToNatList I) 1
    rw [← encodeSparkInstance_def, sparkToNatList_def] at h
    simpa using h
  have hkBits : extractNatBits (encodeSparkInstance I) 2 = encodeBinaryNat I.K := by
    have h := extractNatBits_encodeBinaryNatList (sparkToNatList I) 2
    rw [← encodeSparkInstance_def, sparkToNatList_def] at h
    simpa using h
  have hvalidKN :
      (ltBits [] (extractNatBits (encodeSparkInstance I) 2) &&
        !(ltBits (extractNatBits (encodeSparkInstance I) 1)
          (extractNatBits (encodeSparkInstance I) 2))) = true ↔
        1 ≤ I.K ∧ I.K ≤ I.N := by
    rw [hkBits, hnBits, Bool.and_eq_true, Bool.not_eq_true',
      show ([] : List Bool) = encodeBinaryNat 0 from encodeBinaryNat_zero.symm,
      ltBits_spec, Bool.eq_false_iff, ne_eq, ltBits_spec,
      bitsToNat_encodeBinaryNat, bitsToNat_encodeBinaryNat, bitsToNat_encodeBinaryNat,
      decide_eq_true_eq, decide_eq_true_eq]
    omega
  dsimp only [sparkToRIPBits, sparkToRIP]
  have hmEmp : (extractNatBits (encodeSparkInstance I) 0).isEmpty = true ↔ I.M = 0 := by
    rw [hmBits, List.isEmpty_iff]
    exact ⟨fun h ↦ by
        have := congrArg bitsToNat h
        simpa [bitsToNat_encodeBinaryNat, bitsToNat_nil] using this,
      fun h ↦ by simp [h, encodeBinaryNat_zero]⟩
  by_cases hM0 : I.M = 0
  · rw [ite_eq_left (hmEmp.mpr hM0), ite_eq_left hM0]
    by_cases hKN : 1 ≤ I.K ∧ I.K ≤ I.N
    · rw [ite_eq_left (hvalidKN.mpr hKN), ite_eq_left hKN]
    · have hvalid_false :
          (ltBits [] (extractNatBits (encodeSparkInstance I) 2) &&
            !(ltBits (extractNatBits (encodeSparkInstance I) 1)
              (extractNatBits (encodeSparkInstance I) 2))) = false := by
        cases hb : ltBits [] (extractNatBits (encodeSparkInstance I) 2) &&
            !(ltBits (extractNatBits (encodeSparkInstance I) 1)
              (extractNatBits (encodeSparkInstance I) 2)) with
        | false => rfl
        | true => exact (hKN (hvalidKN.mp hb)).elim
      rw [ite_eq_right (by intro h; rw [hvalid_false] at h; cases h), ite_eq_right hKN]
  · have hmEmp_false : (extractNatBits (encodeSparkInstance I) 0).isEmpty = false := by
      cases hb : (extractNatBits (encodeSparkInstance I) 0).isEmpty with
      | false => rfl
      | true => exact (hM0 (hmEmp.mp hb)).elim
    have hM1 : 1 ≤ I.M := Nat.pos_of_ne_zero hM0
    rw [ite_eq_right (by intro h; rw [hmEmp_false] at h; cases h), ite_eq_right hM0]
    by_cases hKN : 1 ≤ I.K ∧ I.K ≤ I.N
    · rw [ite_eq_left (hvalidKN.mpr hKN)]
      have hN1 : 1 ≤ I.N := hKN.1.trans hKN.2
      have hlen_list : (sparkToNatList I).length = 3 + 2 * (I.M * I.N) := by
        have hflat : ∀ (m : ℕ) (g : ℕ → List ℕ), (∀ r < m, (g r).length = 2) →
            ((List.range m).flatMap g).length = 2 * m := by
          intro m g hg
          induction m with
          | zero => simp
          | succ m ih =>
            rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, List.length_append, ih (fun r hr ↦ hg r (by omega)),
              hg m (by omega)]
            omega
        rw [sparkToNatList_def, List.length_append, hflat]
        · simp
        · intro idx hidx
          split_ifs
          · simp
          · omega
      have hlen_bits : 6 + 4 * (I.M * I.N) ≤ (encodeSparkInstance I).length := by
        have h := length_encodeBinaryNatList_ge_two_mul_length (sparkToNatList I)
        rw [hlen_list] at h
        rw [encodeSparkInstance_def]
        omega
      have hMN_bounds : I.M ≤ (encodeSparkInstance I).length ∧
          I.N ≤ (encodeSparkInstance I).length ∧ I.K ≤ (encodeSparkInstance I).length := by
        have hM_le_MN : I.M ≤ I.M * I.N := Nat.le_mul_of_pos_right I.M hN1
        have hN_le_MN : I.N ≤ I.M * I.N := Nat.le_mul_of_pos_left I.N hM1
        omega
      have hg0 : (sparkToNatList I).getD 0 0 = I.M := rfl
      have hg1 : (sparkToNatList I).getD 1 0 = I.N := rfl
      have hg2 : (sparkToNatList I).getD 2 0 = I.K := rfl
      have hM : extractNatCapped (encodeSparkInstance I) 0 = I.M := by
        rw [encodeSparkInstance_def]
        rw [extractNatCapped_encodeBinaryNatList _ _ (by rw [hg0]; exact hMN_bounds.1), hg0]
      have hN : extractNatCapped (encodeSparkInstance I) 1 = I.N := by
        rw [encodeSparkInstance_def]
        rw [extractNatCapped_encodeBinaryNatList _ _ (by rw [hg1]; exact hMN_bounds.2.1), hg1]
      have hK : extractNatCapped (encodeSparkInstance I) 2 = I.K := by
        rw [encodeSparkInstance_def]
        rw [extractNatCapped_encodeBinaryNatList _ _ (by rw [hg2]; exact hMN_bounds.2.2), hg2]
      rw [hM, hN, hK, maxMatrixMagBits_encodeSparkInstance _ hN1]
      let E := p.eval (I.M + I.N)
      by_cases hP : maxEntryAbs I.Ψ ≤ 2 ^ E
      · have hPbits : isPow2BoundBits (encodeBinaryNat (maxEntryAbs I.Ψ)) E = true :=
          (isPow2BoundBits_encodeBinaryNat (maxEntryAbs I.Ψ) E).mpr hP
        have hcond : 1 ≤ I.K ∧ I.K ≤ I.N ∧ maxEntryAbs I.Ψ ≤ 2 ^ E := ⟨hKN.1, hKN.2, hP⟩
        rw [ite_eq_left hPbits, ite_eq_left hcond]
        let B := max 1 E
        have hB1 : 1 ≤ B := le_max_left 1 E
        let c := dyadicScaleExp I.M I.N (maxEntryAbs I.Ψ)
        have hc_eq : computeDyadicScaleExp I.M I.N (encodeBinaryNat (maxEntryAbs I.Ψ)) = c :=
          computeDyadicScaleExp_eq I.M I.N (maxEntryAbs I.Ψ)
        rw [hc_eq]
        obtain ⟨hδ_sign, hδ_num, hδ_den⟩ := ripDeltaRat_num_den hM1 hN1 hB1
        rw [encodeRIPInstance_def, ripToNatList_def, encodeBinaryNatList_eq_flatMap_chunk]
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          encodeNatUnary_eq, buildScaledBodyBits_eq, ← List.append_assoc]
        rw [hδ_sign, hδ_num, hδ_den, encodeBinaryNat_zero, encodeBinaryNat_two_pow_sub_one,
          encodeBinaryNat_two_pow, ripDeltaExp_def]
        congr 1
        have hpair_get : ∀ (m : ℕ) (g : ℕ → ℕ × ℕ) (idx : ℕ), idx < m →
            ((List.range m).flatMap fun r ↦ [(g r).1, (g r).2])[2 * idx]? = some (g idx).1 ∧
            ((List.range m).flatMap fun r ↦ [(g r).1, (g r).2])[2 * idx + 1]? = some (g idx).2 := by
          intro m g
          have hlen_p : ∀ r,
              ((List.range r).flatMap fun u ↦ [(g u).1, (g u).2]).length = 2 * r := by
            intro r
            induction r with
            | zero => simp
            | succ r ihr =>
              rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.length_append, ihr]
              simp; omega
          induction m with
          | zero => intro idx hidx; omega
          | succ m ih =>
            intro idx hidx
            rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil]
            by_cases hltm : idx < m
            · rw [List.getElem?_append_left (by rw [hlen_p]; omega),
                List.getElem?_append_left (by rw [hlen_p]; omega)]
              exact ih idx hltm
            · obtain rfl : idx = m := by omega
              rw [List.getElem?_append_right (by rw [hlen_p]),
                List.getElem?_append_right (by rw [hlen_p]; omega), hlen_p, Nat.sub_self,
                show 2 * idx + 1 - 2 * idx = 1 by omega]
              exact ⟨rfl, rfl⟩
        have hitem : ∀ idx < I.M * I.N,
            dyadicEntryChunks c
              (extractNatBits (encodeSparkInstance I) (3 + 2 * idx))
              (extractNatBits (encodeSparkInstance I) (3 + 2 * idx + 1)) =
            (if hN : 0 < I.N then
              if hlt : idx < I.M * I.N then
                let i : Fin I.M := ⟨idx / I.N, Nat.div_lt_of_lt_mul (Nat.mul_comm I.M I.N ▸ hlt)⟩
                let j : Fin I.N := ⟨idx % I.N, Nat.mod_lt idx hN⟩
                [intSignTag ((scaledMatrixRat I) i j).num,
                 ((scaledMatrixRat I) i j).num.natAbs,
                 ((scaledMatrixRat I) i j).den]
              else []
            else []).flatMap (fun n ↦ encodeBinaryNatChunk (encodeBinaryNat n)) := by
          intro idx hlt
          have hN_pos : 0 < I.N := by omega
          let i : Fin I.M := ⟨idx / I.N, Nat.div_lt_of_lt_mul (Nat.mul_comm I.M I.N ▸ hlt)⟩
          let j : Fin I.N := ⟨idx % I.N, Nat.mod_lt idx hN_pos⟩
          let g : ℕ → ℕ × ℕ := fun r ↦
            if hr : r < I.M * I.N then
              let a : Fin I.M := ⟨r / I.N, Nat.div_lt_of_lt_mul (Nat.mul_comm I.M I.N ▸ hr)⟩
              let b : Fin I.N := ⟨r % I.N, Nat.mod_lt r hN_pos⟩
              (intSignTag (I.Ψ a b), (I.Ψ a b).natAbs)
            else (0, 0)
          have hspark_flat :
              ((List.range (I.M * I.N)).flatMap fun r ↦
                if hN' : 0 < I.N then
                  if hr : r < I.M * I.N then
                    let a : Fin I.M := ⟨r / I.N, Nat.div_lt_of_lt_mul (Nat.mul_comm I.M I.N ▸ hr)⟩
                    let b : Fin I.N := ⟨r % I.N, Nat.mod_lt r hN'⟩
                    [intSignTag (I.Ψ a b), (I.Ψ a b).natAbs]
                  else []
                else []) =
              (List.range (I.M * I.N)).flatMap fun r ↦ [(g r).1, (g r).2] := by
            refine List.flatMap_congr fun r hr ↦ ?_
            have hrlt : r < I.M * I.N := List.mem_range.mp hr
            simp [g, hN_pos, hrlt]
          have htag_bits : extractNatBits (encodeSparkInstance I) (3 + 2 * idx) =
              encodeBinaryNat (intSignTag (I.Ψ i j)) := by
            have hex := extractNatBits_encodeBinaryNatList (sparkToNatList I) (3 + 2 * idx)
            have hget : (sparkToNatList I).getD (3 + 2 * idx) 0 = intSignTag (I.Ψ i j) := by
              rw [sparkToNatList_def, List.getD_eq_getElem?_getD,
                show 3 + 2 * idx = [I.M, I.N, I.K].length + 2 * idx by simp,
                List.getElem?_append_right (by simp), Nat.add_sub_cancel_left, hspark_flat,
                (hpair_get (I.M * I.N) g idx hlt).1]
              simp [g, hlt, i, j]
            rw [hget] at hex
            exact hex
          have hmag_bits : extractNatBits (encodeSparkInstance I) (3 + 2 * idx + 1) =
              encodeBinaryNat (I.Ψ i j).natAbs := by
            have hex := extractNatBits_encodeBinaryNatList (sparkToNatList I) (3 + 2 * idx + 1)
            have hget : (sparkToNatList I).getD (3 + 2 * idx + 1) 0 = (I.Ψ i j).natAbs := by
              rw [sparkToNatList_def, List.getD_eq_getElem?_getD,
                show 3 + 2 * idx + 1 = [I.M, I.N, I.K].length + (2 * idx + 1) by simp; omega,
                List.getElem?_append_right (by simp), Nat.add_sub_cancel_left, hspark_flat,
                (hpair_get (I.M * I.N) g idx hlt).2]
              simp [g, hlt, i, j]
            rw [hget] at hex
            exact hex
          rw [htag_bits, hmag_bits, dyadicEntryChunks_spec c (I.Ψ i j),
            dite_eq_left hN_pos, dite_eq_left hlt, scaledMatrixRat_def, dyadicScale_def]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
            Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
            one_div_mul_eq_div, i, j, c, List.append_assoc]
        have hflat_eq : ∀ (m : ℕ) (f : ℕ → List Bool) (g : ℕ → List ℕ),
            (∀ r < m, f r = (g r).flatMap (fun n ↦ encodeBinaryNatChunk (encodeBinaryNat n))) →
            (List.range m).flatMap f =
              ((List.range m).flatMap g).flatMap
                (fun n ↦ encodeBinaryNatChunk (encodeBinaryNat n)) := by
          intro m f g hfg
          induction m with
          | zero => simp
          | succ m ih =>
            rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_append,
              List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_cons,
              List.flatMap_nil, List.append_nil, ih (fun r hr ↦ hfg r (by omega)),
              hfg m (by omega)]
        exact hflat_eq (I.M * I.N) _ _ hitem
      · have hPbits : isPow2BoundBits (encodeBinaryNat (maxEntryAbs I.Ψ)) E = false := by
          cases hb : isPow2BoundBits (encodeBinaryNat (maxEntryAbs I.Ψ)) E with
          | false => rfl
          | true => exact (hP ((isPow2BoundBits_encodeBinaryNat (maxEntryAbs I.Ψ) E).mp hb)).elim
        have hcond : ¬ (1 ≤ I.K ∧ I.K ≤ I.N ∧ maxEntryAbs I.Ψ ≤ 2 ^ E) :=
          fun ⟨_, _, h⟩ ↦ hP h
        rw [ite_eq_right (by intro h; rw [hPbits] at h; cases h), ite_eq_right hcond]
    · have hvalid_false :
          (ltBits [] (extractNatBits (encodeSparkInstance I) 2) &&
            !(ltBits (extractNatBits (encodeSparkInstance I) 1)
              (extractNatBits (encodeSparkInstance I) 2))) = false := by
        cases hb : ltBits [] (extractNatBits (encodeSparkInstance I) 2) &&
            !(ltBits (extractNatBits (encodeSparkInstance I) 1)
              (extractNatBits (encodeSparkInstance I) 2)) with
        | false => rfl
        | true => exact (hKN (hvalidKN.mp hb)).elim
      have hcond : ¬ (1 ≤ I.K ∧ I.K ≤ I.N ∧ maxEntryAbs I.Ψ ≤ 2 ^ p.eval (I.M + I.N)) :=
        fun ⟨h1, h2, _⟩ ↦ hKN ⟨h1, h2⟩
      rw [ite_eq_right (by intro h; rw [hvalid_false] at h; cases h), ite_eq_right hcond]

/-- `sparkToRIPBits p` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_sparkToRIPBits (p : Polynomial ℕ) :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (sparkToRIPBits p) := by
  let eid : List Bool → List Bool := id
  have hw : ComputableInPolyTime eid eid (fun w ↦ w) := computableInPolyTime_id eid
  have hmBits : ComputableInPolyTime eid eid (fun w ↦ extractNatBits w 0) :=
    (hw.prodMk (pconst 0)).comp computableInPolyTime_extractNatBits
  have hnBits : ComputableInPolyTime eid eid (fun w ↦ extractNatBits w 1) :=
    (hw.prodMk (pconst 1)).comp computableInPolyTime_extractNatBits
  have hkBits : ComputableInPolyTime eid eid (fun w ↦ extractNatBits w 2) :=
    (hw.prodMk (pconst 2)).comp computableInPolyTime_extractNatBits
  have hM : ComputableInPolyTime eid unaryUnit (fun w ↦ extractNatCapped w 0) :=
    (hw.prodMk (pconst 0)).comp computableInPolyTime_extractNatCapped
  have hN : ComputableInPolyTime eid unaryUnit (fun w ↦ extractNatCapped w 1) :=
    (hw.prodMk (pconst 1)).comp computableInPolyTime_extractNatCapped
  have hK : ComputableInPolyTime eid unaryUnit (fun w ↦ extractNatCapped w 2) :=
    (hw.prodMk (pconst 2)).comp computableInPolyTime_extractNatCapped
  have hMN : ComputableInPolyTime eid unaryUnit
      (fun w ↦ extractNatCapped w 0 * extractNatCapped w 1) := pmul hM hN
  have hP : ComputableInPolyTime eid eid
      (fun w ↦ maxMatrixMagBits w (extractNatCapped w 0 * extractNatCapped w 1)) :=
    (hw.prodMk hMN).comp computableInPolyTime_maxMatrixMagBits
  have hE : ComputableInPolyTime eid unaryUnit
      (fun w ↦ p.eval (extractNatCapped w 0 + extractNatCapped w 1)) :=
    ((padd hM hN).comp (computableInPolyTime_evalPoly_unary (ea := unaryUnit) p)).of_eq fun w ↦ by
      simp only [Function.comp_def, length_unaryUnit]
  have hPbound : ComputableInPolyTime eid encodeBool
      (fun w ↦ isPow2BoundBits (maxMatrixMagBits w (extractNatCapped w 0 * extractNatCapped w 1))
        (p.eval (extractNatCapped w 0 + extractNatCapped w 1))) :=
    (hP.prodMk hE).comp computableInPolyTime_isPow2BoundBits
  have hB : ComputableInPolyTime eid unaryUnit
      (fun w ↦ max 1 (p.eval (extractNatCapped w 0 + extractNatCapped w 1))) :=
    (ComputableInPolyTime.ite (ple (pconst 1) hE) hE (pconst 1)).of_eq fun w ↦ by
      simp only [decide_eq_true_eq, Nat.max_def]
  have hc : ComputableInPolyTime eid unaryUnit
      (fun w ↦ computeDyadicScaleExp (extractNatCapped w 0) (extractNatCapped w 1)
        (maxMatrixMagBits w (extractNatCapped w 0 * extractNatCapped w 1))) :=
    ((hM.prodMk hN).prodMk hP).comp computableInPolyTime_computeDyadicScaleExp
  have hdExp : ComputableInPolyTime eid unaryUnit
      (fun w ↦ 5 * extractNatCapped w 0 * extractNatCapped w 1 *
        max 1 (p.eval (extractNatCapped w 0 + extractNatCapped w 1))) :=
    pmul (pmul (pmul (pconst 5) hM) hN) hB
  have hrepT : ComputableInPolyTime eid eid
      (fun w ↦ List.replicate (5 * extractNatCapped w 0 * extractNatCapped w 1 *
        max 1 (p.eval (extractNatCapped w 0 + extractNatCapped w 1))) true) :=
    (hdExp.prodMk (pconst true)).comp computableInPolyTime_list_replicate
  have hrepF : ComputableInPolyTime eid eid
      (fun w ↦ List.replicate (5 * extractNatCapped w 0 * extractNatCapped w 1 *
        max 1 (p.eval (extractNatCapped w 0 + extractNatCapped w 1))) false) :=
    (hdExp.prodMk (pconst false)).comp computableInPolyTime_list_replicate
  have hhdr : ComputableInPolyTime eid eid
      (fun w ↦
        encodeBinaryNatChunk (encodeNatUnary (extractNatCapped w 0)) ++
        encodeBinaryNatChunk (encodeNatUnary (extractNatCapped w 1)) ++
        encodeBinaryNatChunk (encodeNatUnary (extractNatCapped w 2)) ++
        encodeBinaryNatChunk [] ++
        encodeBinaryNatChunk (List.replicate (5 * extractNatCapped w 0 * extractNatCapped w 1 *
          max 1 (p.eval (extractNatCapped w 0 + extractNatCapped w 1))) true) ++
        encodeBinaryNatChunk (List.replicate (5 * extractNatCapped w 0 * extractNatCapped w 1 *
          max 1 (p.eval (extractNatCapped w 0 + extractNatCapped w 1))) false ++ [true])) :=
    papp
      (papp
        (papp
          (papp
            (papp
              ((hM.comp computableInPolyTime_encodeNatUnary).comp
                computableInPolyTime_encodeBinaryNatChunk)
              ((hN.comp computableInPolyTime_encodeNatUnary).comp
                computableInPolyTime_encodeBinaryNatChunk))
            ((hK.comp computableInPolyTime_encodeNatUnary).comp
              computableInPolyTime_encodeBinaryNatChunk))
          (pconst (encodeBinaryNatChunk [])))
        (hrepT.comp computableInPolyTime_encodeBinaryNatChunk))
      ((papp hrepF (pconst [true])).comp computableInPolyTime_encodeBinaryNatChunk)
  have hbody : ComputableInPolyTime eid eid
      (fun w ↦ buildScaledBodyBits w (extractNatCapped w 0 * extractNatCapped w 1)
        (computeDyadicScaleExp (extractNatCapped w 0) (extractNatCapped w 1)
          (maxMatrixMagBits w (extractNatCapped w 0 * extractNatCapped w 1)))) :=
    ((hw.prodMk hMN).prodMk hc).comp computableInPolyTime_buildScaledBodyBits
  have hmain : ComputableInPolyTime eid eid
      (fun w ↦
        encodeBinaryNatChunk (encodeNatUnary (extractNatCapped w 0)) ++
        encodeBinaryNatChunk (encodeNatUnary (extractNatCapped w 1)) ++
        encodeBinaryNatChunk (encodeNatUnary (extractNatCapped w 2)) ++
        encodeBinaryNatChunk [] ++
        encodeBinaryNatChunk (List.replicate (5 * extractNatCapped w 0 * extractNatCapped w 1 *
          max 1 (p.eval (extractNatCapped w 0 + extractNatCapped w 1))) true) ++
        encodeBinaryNatChunk (List.replicate (5 * extractNatCapped w 0 * extractNatCapped w 1 *
          max 1 (p.eval (extractNatCapped w 0 + extractNatCapped w 1))) false ++ [true]) ++
        buildScaledBodyBits w (extractNatCapped w 0 * extractNatCapped w 1)
          (computeDyadicScaleExp (extractNatCapped w 0) (extractNatCapped w 1)
            (maxMatrixMagBits w (extractNatCapped w 0 * extractNatCapped w 1)))) :=
    papp hhdr hbody
  have hKN : ComputableInPolyTime eid encodeBool
      (fun w ↦ ltBits [] (extractNatBits w 2) &&
        !(ltBits (extractNatBits w 1) (extractNatBits w 2))) :=
    (((pconst []).prodMk hkBits).comp computableInPolyTime_ltBits).and
      (((hnBits.prodMk hkBits).comp computableInPolyTime_ltBits).not)
  have hM0 : ComputableInPolyTime eid encodeBool (fun w ↦ (extractNatBits w 0).isEmpty) :=
    ((hmBits.comp (computableInPolyTime_length eid)).prodMk (pconst 0) |>.comp
      computableInPolyTime_eq_unary).of_eq fun w ↦ by
        dsimp only [Function.comp_def, eid, id_eq]
        cases extractNatBits w 0 <;> rfl
  have hbranch0 := ComputableInPolyTime.ite hKN
    (pconst (eb := eid) (encodeRIPInstance noRIPInstance))
    (pconst (eb := eid) (encodeRIPInstance yesRIPInstance))
  have hbranchPos := ComputableInPolyTime.ite hKN
    (ComputableInPolyTime.ite hPbound hmain
      (pconst (eb := eid) (encodeRIPInstance yesRIPInstance)))
    (pconst (eb := eid) (encodeRIPInstance yesRIPInstance))
  exact (ComputableInPolyTime.ite hM0 hbranch0 hbranchPos).of_eq fun w ↦ by
    dsimp only [sparkToRIPBits, Function.comp_def, eid, id_eq]

/-- `sparkToRIP p` is computable in deterministic polynomial time from `encodeSparkInstance` to
`encodeRIPInstance`. -/
theorem computableInPolyTime_sparkToRIP (p : Polynomial ℕ) :
    ComputableInPolyTime encodeSparkInstance encodeRIPInstance (sparkToRIP p) :=
  (computableInPolyTime_sparkToRIPBits p).reencode fun I ↦
    (sparkToRIPBits_encodeSparkInstance p I).symm

/-- Polynomial-time Karp reduction `boundedSparkLanguage p ≤_m^p (ripLanguage)ᶜ`
(`Theorem 4`). -/
theorem polyTimeManyOneReducible_boundedSpark_rip_compl (p : Polynomial ℕ) :
    PolyTimeManyOneReducible encodeSparkInstance encodeRIPInstance
      (boundedSparkLanguage p) (ripLanguage)ᶜ :=
  polyTimeManyOneReducible_iff.mpr
    ⟨sparkToRIP p, computableInPolyTime_sparkToRIP p, sparkToRIP_mem_iff p⟩

/-- $\mathrm{NP}$-hardness of `(ripLanguage)ᶜ` under `encodeRIPInstance` from any polynomial-time
reduction `threeSATLanguage ≤_m^p boundedSparkLanguage p` (`Theorem 4`). -/
theorem isNPHard_ripCompl_of_threeSAT_reducible {p : Polynomial ℕ}
    (hRed : PolyTimeManyOneReducible encodeThreeSAT encodeSparkInstance
      threeSATLanguage (boundedSparkLanguage p)) :
    IsNPHard encodeRIPInstance (ripLanguage)ᶜ :=
  IsNPHard.of_threeSAT_reducible (hRed.trans (polyTimeManyOneReducible_boundedSpark_rip_compl p))

end Papers.arxiv_1204_1580
