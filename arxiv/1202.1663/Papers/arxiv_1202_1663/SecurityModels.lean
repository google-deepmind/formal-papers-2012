module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Savu, "Signcryption scheme based on
   schnorr digital signature", arXiv:1202.1663, https://arxiv.org/abs/1202.1663. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import Papers.arxiv_1202_1663.SchnorrSigncryption
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.NormNum

/-!
# Two-User and Multi-User Security Models, Refutations, and Non-Vacuity

This module formalizes the two-user and multi-user outsider and insider security models from
Sections 5–7 of Laura Savu, *"Signcryption scheme based on schnorr digital signature"*
(`arXiv:1202.1663`, `paper.md:305-363`), together with concrete standard-Lean-axioms refutations
of two key confidentiality properties for the Section 3 Schnorr signcryption scheme, a public-key
binding repair analysis, and an unconditional non-degenerate witness of all standing hypotheses.

## Main definitions

- `Papers.arxiv_1202_1663.TwoUserOracleSpec`,
  `Papers.arxiv_1202_1663.FlexSigncryptSpec`,
  `Papers.arxiv_1202_1663.FlexUnsigncryptSpec`: typed oracle interfaces for two-user outsider,
  multi-user outsider (`FSO`/`FUO`, `paper.md:344-353`), and insider (`paper.md:357-363`) games.
- `Papers.arxiv_1202_1663.twoUserOutsiderLRGame`,
  `Papers.arxiv_1202_1663.twoUserInsiderLRGame`,
  `Papers.arxiv_1202_1663.twoUserInsiderWinGame`,
  `Papers.arxiv_1202_1663.multiUserOutsiderLRGame`,
  `Papers.arxiv_1202_1663.multiUserOutsiderWinGame`,
  `Papers.arxiv_1202_1663.multiUserInsiderLRGame`,
  `Papers.arxiv_1202_1663.multiUserInsiderWinGame`: left-or-right and random-bit winning games
  matching Sections 6.1, 6.2, 7.1, and 7.2 verbatim.
- `Papers.arxiv_1202_1663.schnorrInsiderRecoverNonce`,
  `Papers.arxiv_1202_1663.schnorrInsiderDecrypt`,
  `Papers.arxiv_1202_1663.twoUserInsiderAttacker`,
  `Papers.arxiv_1202_1663.multiUserInsiderAttacker`: zero-query deterministic sender-key
  plaintext recovery and insider confidentiality adversaries.
- `Papers.arxiv_1202_1663.keySubstTransform`,
  `Papers.arxiv_1202_1663.multiUserOutsiderAttacker`: public key-substitution transformation
  `(Ya, (r, s, c)) ↦ (Ya · g ^ (-Δ), (r, s + r · Δ, c))` and 1-query FSO/FUO-IND-CCA2 adversary.
- `Papers.arxiv_1202_1663.keyBoundSchnorrSigncryptWith`,
  `Papers.arxiv_1202_1663.keyBoundSchnorrUnsigncrypt`: sender/receiver public-key-bound variant
  blocking key-substitution malleability.

## Main results

- `Papers.arxiv_1202_1663.schnorrInsiderDecrypt_signcrypt`: given only the sender secret key `Xa`,
  receiver public key `Yb`, and signcryptext `(r, s, c)`, `schnorrInsiderDecrypt` deterministically
  recovers `some m` (refuting Section 6.2, `paper.md:334`).
- `Papers.arxiv_1202_1663.refute_twoUser_insider_confidentiality` and
  `Papers.arxiv_1202_1663.refute_multiUser_insider_confidentiality`: formal advantage-`1`
  (winning probability `1`, guessing advantage `1/2`, zero oracle queries) disproofs of two-user
  and multi-user insider confidentiality (`paper.md:334, 355-363`), plus asymptotic
  `¬ Game.Indistinguishable` refutations.
- `Papers.arxiv_1202_1663.keySubstTransform_preserves_unsigncrypt`,
  `Papers.arxiv_1202_1663.keySubstTransform_existential_forgery`, and
  `Papers.arxiv_1202_1663.refute_multiUser_outsider_ind_cca2`: formal 1-query advantage-`1`
  disproof of multi-user outsider FSO/FUO-IND-CCA2 (`paper.md:342-354`) obeying the Section 7.1
  Step 5 oracle restriction `(pk', C') ≠ (pkS, C*)`, plus multi-user key-substitution forgery.
- `Papers.arxiv_1202_1663.keyBoundSchnorr_correct` and
  `Papers.arxiv_1202_1663.keyBoundSchnorr_rejects_keySubst`: binding `(Ya, Yb)` into `KH`
  preserves correctness and rejects substituted sender keys.
- `Papers.arxiv_1202_1663.nonvacuity_schnorr_signcryption`: concrete unconditional witness
  inhabiting all standing hypotheses on `(p, q, g) = (23, 11, 2)` (`paper.md:291`).
-/

public section

namespace Papers.arxiv_1202_1663

open Cslib Cslib.Probability Cslib.Crypto
open scoped NNReal

/-! ### Oracle Interfaces and Security Games (Sections 6–7, `paper.md:328-363`) -/

section SecurityGames

variable {PKS SKS PKR SKR M C σ : Type}

/-- Two-user oracle specification (`paper.md:330`): fixed-key signcryption oracle (`Sum.inl m`)
and fixed-key unsigncryption oracle (`Sum.inr c`). -/
abbrev TwoUserOracleSpec (M C : Type) : OracleSpec (M ⊕ C)
  | Sum.inl _ => C
  | Sum.inr _ => Option M

/-- Two-user unsigncryption-only oracle specification (`paper.md:334`): fixed-key unsigncryption
oracle `C → Option M`. -/
abbrev TwoUserUnsigncryptSpec (M C : Type) : OracleSpec C :=
  fun _ ↦ Option M

/-- Multi-user flexible signcryption/unsigncryption oracle specification (`FSO`/`FUO`,
`paper.md:344-352`): flexible signcryption `(pk, m) ↦ C` and flexible unsigncryption
`(pk', c) ↦ Option M`. -/
abbrev FlexSigncryptSpec (PKS PKR M C : Type) : OracleSpec ((PKR × M) ⊕ (PKS × C))
  | Sum.inl _ => C
  | Sum.inr _ => Option M

/-- Multi-user flexible unsigncryption-only oracle specification (Section 7.2 insider model,
`paper.md:360-362`). -/
abbrev FlexUnsigncryptSpec (PKS M C : Type) : OracleSpec (PKS × C) :=
  fun _ ↦ Option M

/-- Two-stage adversary in the two-user outsider confidentiality model (Section 6.1,
`paper.md:328-331`). -/
structure TwoUserOutsiderAdversary (PKS PKR M C σ : Type) where
  /-- Stage 1: given `(pkS, pkR)` with signcryption/unsigncryption oracles, outputs challenge
  messages `(m₀, m₁)` and saved state `σ`. -/
  choose : PKS → PKR → ProbOracleComp (TwoUserOracleSpec M C) ((M × M) × σ)
  /-- Stage 2: given saved state and challenge ciphertext `C*` with guarded oracles, outputs guess
  bit. -/
  guess : σ → C → ProbOracleComp (TwoUserOracleSpec M C) Bool

/-- Two-stage adversary in the two-user insider confidentiality model (Section 6.2,
`paper.md:332-335`): receives the sender's key pair `(pkS, skS)` and receiver's public key `pkR`,
with access to the receiver's unsigncryption oracle. -/
structure TwoUserInsiderAdversary (PKS SKS PKR M C σ : Type) where
  /-- Stage 1: given `(pkS, skS, pkR)` and receiver unsigncryption oracle, outputs challenge
  messages `(m₀, m₁)` and saved state `σ`. -/
  choose : PKS → SKS → PKR → ProbOracleComp (TwoUserUnsigncryptSpec M C) ((M × M) × σ)
  /-- Stage 2: given saved state and challenge ciphertext `C*` with guarded unsigncryption oracle,
  outputs guess bit. -/
  guess : σ → C → ProbOracleComp (TwoUserUnsigncryptSpec M C) Bool

/-- Two-stage adversary in the multi-user outsider FSO/FUO-IND-CCA2 model (Section 7.1,
`paper.md:342-354`). -/
structure MultiUserOutsiderAdversary (PKS PKR M C σ : Type) where
  /-- Stage 1 (`A₁`): given `(pkS, pkR)` with flexible signcryption and unsigncryption oracles,
  outputs equal-length `(m₀, m₁)` and state `α`. -/
  choose : PKS → PKR → ProbOracleComp (FlexSigncryptSpec PKS PKR M C) ((M × M) × σ)
  /-- Stage 2 (`A₂`): given `(α, C*)` with flexible signcryption and guarded unsigncryption
  oracles (forbidding `(pkS, C*)`), outputs guess bit `b'`. -/
  guess : σ → C → ProbOracleComp (FlexSigncryptSpec PKS PKR M C) Bool

/-- Two-stage adversary in the multi-user insider confidentiality model (Section 7.2,
`paper.md:355-363`). -/
structure MultiUserInsiderAdversary (PKS SKS PKR M C σ : Type) where
  /-- Stage 1 (`A₁`): given `pkR` with receiver unsigncryption oracle (no signcryption oracle),
  outputs an attacked sender key pair `(pkS, skS)`, challenge messages `(m₀, m₁)`, and state `α`. -/
  choose : PKR → ProbOracleComp (FlexUnsigncryptSpec PKS M C) (((PKS × SKS) × (M × M)) × σ)
  /-- Stage 2 (`A₂`): given `(α, C*)` with receiver's guarded unsigncryption oracle (forbidding
  `(pkS, C*)`), outputs guess bit `b'`. -/
  guess : σ → C → ProbOracleComp (FlexUnsigncryptSpec PKS M C) Bool

/-- Interpret a `ProbOracleComp` with private coins evaluated by `ProbComp.unifOracle` and
external queries answered by `oracle`. -/
noncomputable def evalProbOracle {Query α : Type} {spec : Query → Type}
    (oracle : (q : Query) → PMF (spec q)) (prog : ProbOracleComp spec α) : PMF α :=
  OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle oracle) prog

/-- Pure programs evaluate to point masses under any oracle handler. -/
theorem evalProbOracle_pure {Query α : Type} {spec : Query → Type}
    (oracle : (q : Query) → PMF (spec q)) (a : α) :
    evalProbOracle oracle (pure a) = PMF.pure a :=
  OracleComp.interpret_pure _ a

/-- Bind distributes over `evalProbOracle`. -/
theorem evalProbOracle_bind {Query α β : Type} {spec : Query → Type}
    (oracle : (q : Query) → PMF (spec q))
    (prog : ProbOracleComp spec α) (next : α → ProbOracleComp spec β) :
    evalProbOracle oracle (prog >>= next) =
      (evalProbOracle oracle prog).bind (fun a ↦ evalProbOracle oracle (next a)) :=
  OracleComp.interpret_bind _ prog next

/-- A single external query evaluates to the oracle's response distribution. -/
theorem evalProbOracle_query {Query : Type} {spec : Query → Type}
    (oracle : (q : Query) → PMF (spec q)) (q : Query) :
    evalProbOracle oracle (ProbOracleComp.query q) = oracle q :=
  ProbOracleComp.interpret_query ProbComp.unifOracle oracle q

/-- Select `m₀` when `b = false` and `m₁` when `b = true`. -/
def selectMsg (msgs : M × M) (b : Bool) : M :=
  if b then msgs.2 else msgs.1

/-- Left-or-right two-user outsider IND-CCA2 game (Section 6.1, `paper.md:328-331`). -/
noncomputable def twoUserOutsiderLRGame [DecidableEq C]
    (S : Signcryption PKS SKS PKR SKR M C) (valid : M → M → Bool)
    (A : TwoUserOutsiderAdversary PKS PKR M C σ) (b : Bool) : Game :=
  (ProbComp.eval S.keyGenS).bind fun (pkS, skS) ↦
    (ProbComp.eval S.keyGenR).bind fun (pkR, skR) ↦
      let oracle₁ : (q : M ⊕ C) → PMF (TwoUserOracleSpec M C q) :=
        fun
          | Sum.inl m => ProbComp.eval (S.signcrypt skS pkR m)
          | Sum.inr c => PMF.pure (S.unsigncrypt pkS skR c)
      (evalProbOracle oracle₁ (A.choose pkS pkR)).bind fun (msgs, st) ↦
        if valid msgs.1 msgs.2 then
          (ProbComp.eval (S.signcrypt skS pkR (selectMsg msgs b))).bind fun cStar ↦
            let oracle₂ : (q : M ⊕ C) → PMF (TwoUserOracleSpec M C q) :=
              fun
                | Sum.inl m => ProbComp.eval (S.signcrypt skS pkR m)
                | Sum.inr c =>
                    PMF.pure (if c = cStar then none else S.unsigncrypt pkS skR c)
            evalProbOracle oracle₂ (A.guess st cStar)
        else
          PMF.pure false

/-- Left-or-right two-user insider confidentiality game (Section 6.2, `paper.md:332-335`):
the adversary receives the sender's key pair `(pkS, skS)` and receiver's public key `pkR`. -/
noncomputable def twoUserInsiderLRGame [DecidableEq C]
    (S : Signcryption PKS SKS PKR SKR M C) (valid : M → M → Bool)
    (A : TwoUserInsiderAdversary PKS SKS PKR M C σ) (b : Bool) : Game :=
  (ProbComp.eval S.keyGenS).bind fun (pkS, skS) ↦
    (ProbComp.eval S.keyGenR).bind fun (pkR, skR) ↦
      let oracle₁ : (c : C) → PMF (Option M) :=
        fun c ↦ PMF.pure (S.unsigncrypt pkS skR c)
      (evalProbOracle oracle₁ (A.choose pkS skS pkR)).bind fun (msgs, st) ↦
        if valid msgs.1 msgs.2 then
          (ProbComp.eval (S.signcrypt skS pkR (selectMsg msgs b))).bind fun cStar ↦
            let oracle₂ : (c : C) → PMF (Option M) :=
              fun c ↦ PMF.pure (if c = cStar then none else S.unsigncrypt pkS skR c)
            evalProbOracle oracle₂ (A.guess st cStar)
        else
          PMF.pure false

/-- Random-bit winning game for two-user insider confidentiality (`b ←_R Bool`, wins iff
`b' = b`). -/
noncomputable def twoUserInsiderWinGame [DecidableEq C]
    (S : Signcryption PKS SKS PKR SKR M C) (valid : M → M → Bool)
    (A : TwoUserInsiderAdversary PKS SKS PKR M C σ) : Game :=
  (PMF.uniformOfFintype Bool).bind fun b ↦
    (twoUserInsiderLRGame S valid A b).map fun b' ↦ decide (b' = b)

/-- Left-or-right multi-user outsider FSO/FUO-IND-CCA2 game (Section 7.1, `paper.md:346-354`):
implements Steps 1–6 verbatim with flexible signcryption/unsigncryption oracles and the Step 5
restriction forbidding `(pkS, C*)` to the unsigncryption oracle. -/
noncomputable def multiUserOutsiderLRGame [DecidableEq PKS] [DecidableEq C]
    (S : Signcryption PKS SKS PKR SKR M C) (valid : M → M → Bool)
    (A : MultiUserOutsiderAdversary PKS PKR M C σ) (b : Bool) : Game :=
  (ProbComp.eval S.keyGenS).bind fun (pkS, skS) ↦
    (ProbComp.eval S.keyGenR).bind fun (pkR, skR) ↦
      let oracle₁ : (q : (PKR × M) ⊕ (PKS × C)) → PMF (FlexSigncryptSpec PKS PKR M C q) :=
        fun
          | Sum.inl p => ProbComp.eval (S.signcrypt skS p.1 p.2)
          | Sum.inr p => PMF.pure (S.unsigncrypt p.1 skR p.2)
      (evalProbOracle oracle₁ (A.choose pkS pkR)).bind fun (msgs, st) ↦
        if valid msgs.1 msgs.2 then
          (ProbComp.eval (S.signcrypt skS pkR (selectMsg msgs b))).bind fun cStar ↦
            let oracle₂ :
                (q : (PKR × M) ⊕ (PKS × C)) → PMF (FlexSigncryptSpec PKS PKR M C q) :=
              fun
                | Sum.inl p => ProbComp.eval (S.signcrypt skS p.1 p.2)
                | Sum.inr p =>
                    PMF.pure
                      (if p.1 = pkS ∧ p.2 = cStar then none else S.unsigncrypt p.1 skR p.2)
            evalProbOracle oracle₂ (A.guess st cStar)
        else
          PMF.pure false

/-- Random-bit winning game for multi-user outsider FSO/FUO-IND-CCA2 (Section 7.1 Step 4–6,
`paper.md:351-353`): picks `b ←_R Bool` and outputs `true` iff `b' = b`. -/
noncomputable def multiUserOutsiderWinGame [DecidableEq PKS] [DecidableEq C]
    (S : Signcryption PKS SKS PKR SKR M C) (valid : M → M → Bool)
    (A : MultiUserOutsiderAdversary PKS PKR M C σ) : Game :=
  (PMF.uniformOfFintype Bool).bind fun b ↦
    (multiUserOutsiderLRGame S valid A b).map fun b' ↦ decide (b' = b)

/-- Left-or-right multi-user insider confidentiality game (Section 7.2, `paper.md:357-363`):
implements Steps 1–5 verbatim, where `A₁` receives `pkR`, has access only to `R`'s unsigncryption
oracle, and outputs the attacked sender key pair `(pkS, skS)` together with `(m₀, m₁)` and state
`α`. -/
noncomputable def multiUserInsiderLRGame [DecidableEq PKS] [DecidableEq C]
    (S : Signcryption PKS SKS PKR SKR M C) (valid : M → M → Bool)
    (A : MultiUserInsiderAdversary PKS SKS PKR M C σ) (b : Bool) : Game :=
  (ProbComp.eval S.keyGenR).bind fun (pkR, skR) ↦
    let oracle₁ : (q : PKS × C) → PMF (Option M) :=
      fun p ↦ PMF.pure (S.unsigncrypt p.1 skR p.2)
    (evalProbOracle oracle₁ (A.choose pkR)).bind fun (((pkS, skS), msgs), st) ↦
      if valid msgs.1 msgs.2 then
        (ProbComp.eval (S.signcrypt skS pkR (selectMsg msgs b))).bind fun cStar ↦
          let oracle₂ : (q : PKS × C) → PMF (Option M) :=
            fun p ↦ PMF.pure
              (if p.1 = pkS ∧ p.2 = cStar then none else S.unsigncrypt p.1 skR p.2)
          evalProbOracle oracle₂ (A.guess st cStar)
      else
        PMF.pure false

/-- Random-bit winning game for multi-user insider confidentiality (Section 7.2,
`paper.md:357-363`). -/
noncomputable def multiUserInsiderWinGame [DecidableEq PKS] [DecidableEq C]
    (S : Signcryption PKS SKS PKR SKR M C) (valid : M → M → Bool)
    (A : MultiUserInsiderAdversary PKS SKS PKR M C σ) : Game :=
  (PMF.uniformOfFintype Bool).bind fun b ↦
    (multiUserInsiderLRGame S valid A b).map fun b' ↦ decide (b' = b)

/-- Helper: if a left-or-right family produces `PMF.pure false` on `b = false` and `PMF.pure true`
on `b = true`, then its LR distinguishing advantage is `1`. -/
theorem lr_advantage_eq_one_of_pure {g : Bool → Game}
    (h0 : g false = PMF.pure false) (h1 : g true = PMF.pure true) :
    Game.advantage (g true) (g false) = 1 := by
  rw [h1, h0, Game.advantage_pure_false]
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- Helper: if a left-or-right family produces `PMF.pure b` on every `b : Bool`, then the
random-bit winning game equals `PMF.pure true` (winning probability `1`, guessing advantage
`1 / 2`). -/
theorem winGame_eq_pure_true_of_lr {g : Bool → Game}
    (hb : ∀ b : Bool, g b = PMF.pure b) :
    ((PMF.uniformOfFintype Bool).bind fun b ↦ (g b).map fun b' ↦ decide (b' = b)) =
      PMF.pure true := by
  have hstep : ∀ b : Bool, (g b).map (fun b' ↦ decide (b' = b)) = PMF.pure true := by
    intro b
    rw [hb b, PMF.pure_map]
    simp only [decide_true]
  simp only [hstep, PMF.bind_const]

/-- Helper: a `PMF.pure true` game has success probability `1` and guessing advantage `1 / 2`. -/
theorem succProbability_and_guessingAdvantage_pure_true :
    Game.succProbability (PMF.pure true) = 1 ∧
      Game.guessingAdvantage (PMF.pure true) = (1 / 2 : ℝ≥0) := by
  constructor
  · simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]
  · apply NNReal.eq
    rw [Game.coe_guessingAdvantage]
    have hs : (Game.succProbability (PMF.pure true) : ℝ) = 1 := by
      simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one,
        NNReal.coe_one]
    rw [hs]
    norm_num

end SecurityGames

/-! ### Refutation 1: Insider Confidentiality Fails (`paper.md:334, 355-363`) -/

section InsiderRefutation

variable {P : ModularSubgroup}

/-- Deterministic recovery of the ephemeral nonce `x` from `(r, s)` and the sender's secret key
`Xa`: `x = s - r · Xa (mod q)`. -/
def schnorrInsiderRecoverNonce (Xa : ZMod P.q) (r : ℕ) (s : ZMod P.q) : ZMod P.q :=
  s - (r : ZMod P.q) * Xa

/-- `schnorrInsiderRecoverNonce` recovers the exact ephemeral secret `x` from `s = x + r · Xa`. -/
theorem schnorrInsiderRecoverNonce_eq (Xa x : ZMod P.q) (r : ℕ) :
    schnorrInsiderRecoverNonce Xa r (x + (r : ZMod P.q) * Xa) = x := by
  simp only [schnorrInsiderRecoverNonce, add_sub_cancel_right]

/-- Deterministic sender-key decryption algorithm for Schnorr signcryption: using only the sender's
private key `Xa`, the receiver's public key `Yb`, and the signcryptext `(r, s, c)` (with zero
oracle queries and no knowledge of `x` or `Xb`), recovers `x = s - r · Xa`, recomputes
`K = Yb ^ x mod p`, derives `(k₁, k₂) = split(hash(K))`, and outputs `D_{k₁}(c)`. -/
def schnorrInsiderDecrypt (S : SigncryptionSuite P) (Yb : (ZMod P.p)ˣ) (Xa : ZMod P.q)
    (ct : Signcryptext P S.CT) : Option S.M :=
  let x := schnorrInsiderRecoverNonce Xa ct.r ct.s
  let (k₁, _) := S.deriveKeys (P.zmodPow Yb x)
  S.cipher.decrypt k₁ ct.c

/-- Core algebraic refutation of Section 6.2 (`paper.md:334`): given the sender's private key `Xa`,
`schnorrInsiderDecrypt` deterministically recovers `some m` from every signcryptext produced by
`schnorrSigncryptWith` for every correct symmetric cipher, without knowing the ephemeral nonce `x`
or the receiver's private key `Xb`. -/
theorem schnorrInsiderDecrypt_signcrypt (S : SigncryptionSuite P) (hC : S.cipher.Correct)
    (Xa : ZMod P.q) (Yb : (ZMod P.p)ˣ) (x : ZMod P.q) (m : S.M) {ct : Signcryptext P S.CT}
    (hct : ct ∈ (ProbComp.eval (schnorrSigncryptWith S Xa Yb x m)).support) :
    schnorrInsiderDecrypt S Yb Xa ct = some m := by
  rw [mem_support_schnorrSigncryptWith_iff] at hct
  rcases hct with ⟨c, hc, rfl⟩
  simp only [schnorrInsiderDecrypt, schnorrInsiderRecoverNonce_eq]
  exact hC (S.deriveKeys (P.zmodPow Yb x)).1 m c hc

/-- Explicit zero-query adversary breaking two-user insider confidentiality (`paper.md:334`). -/
def twoUserInsiderAttacker (S : SigncryptionSuite P) [DecidableEq S.M] (m₀ m₁ : S.M) :
    TwoUserInsiderAdversary (ZMod P.p)ˣ (ZMod P.q) (ZMod P.p)ˣ S.M (Signcryptext P S.CT)
      (ZMod P.q × (ZMod P.p)ˣ) where
  choose _ Xa Yb := pure ((m₀, m₁), (Xa, Yb))
  guess st cStar := pure (decide (schnorrInsiderDecrypt S st.2 st.1 cStar = some m₁))

/-- `twoUserInsiderAttacker` makes zero oracle queries in both stages. -/
theorem twoUserInsiderAttacker_queryBounded (S : SigncryptionSuite P) [DecidableEq S.M]
    (m₀ m₁ : S.M) (Ya : (ZMod P.p)ˣ) (Xa : ZMod P.q) (Yb : (ZMod P.p)ˣ)
    (st : ZMod P.q × (ZMod P.p)ˣ) (cStar : Signcryptext P S.CT) :
    ((twoUserInsiderAttacker S m₀ m₁).choose Ya Xa Yb).IsQueryBounded 0 ∧
      ((twoUserInsiderAttacker S m₀ m₁).guess st cStar).IsQueryBounded 0 :=
  ⟨OracleComp.IsCostBounded.pure _ 0, OracleComp.IsCostBounded.pure _ 0⟩

/-- In the two-user insider confidentiality game, `twoUserInsiderAttacker` outputs the exact
challenge bit `b` with probability `1`. -/
theorem twoUserInsiderLRGame_attacker_eq_pure (S : SigncryptionSuite P)
    [DecidableEq S.M] [DecidableEq S.CT]
    (hC : S.cipher.Correct) {valid : S.M → S.M → Bool} {m₀ m₁ : S.M}
    (hvalid : valid m₀ m₁ = true) (hne : m₀ ≠ m₁) (b : Bool) :
    twoUserInsiderLRGame (schnorrSigncryptionScheme S) valid
      (twoUserInsiderAttacker S m₀ m₁) b = PMF.pure b := by
  classical
  unfold twoUserInsiderLRGame twoUserInsiderAttacker
  simp only [evalProbOracle_pure, PMF.pure_bind, hvalid, ↓reduceIte]
  have hinner : ∀ (ks : (ZMod P.p)ˣ × ZMod P.q) (kr : (ZMod P.p)ˣ × ZMod P.q),
      (ProbComp.eval ((schnorrSigncryptionScheme S).signcrypt ks.2 kr.1
        (selectMsg (m₀, m₁) b))).bind
        (fun cStar ↦ PMF.pure (decide (schnorrInsiderDecrypt S kr.1 ks.2 cStar = some m₁))) =
        PMF.pure b := by
    intro ks kr
    have hsupp : ∀ cStar ∈
        (ProbComp.eval ((schnorrSigncryptionScheme S).signcrypt ks.2 kr.1
          (selectMsg (m₀, m₁) b))).support,
        decide (schnorrInsiderDecrypt S kr.1 ks.2 cStar = some m₁) = b := by
      intro cStar hcStar
      rw [mem_support_schnorrSigncryptionScheme_signcrypt_iff] at hcStar
      rcases hcStar with ⟨x, -, hxct⟩
      rw [schnorrInsiderDecrypt_signcrypt S hC ks.2 kr.1 x (selectMsg (m₀, m₁) b) hxct]
      cases b
      · simp only [selectMsg, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          decide_eq_false_iff_not]
        exact hne
      · simp only [selectMsg, ↓reduceIte, decide_true]
    have hbind : ∀ (p : PMF (Signcryptext P S.CT)) (f : Signcryptext P S.CT → Bool),
        (∀ x ∈ p.support, f x = b) → p.bind (fun x ↦ PMF.pure (f x)) = PMF.pure b := by
      intro p f hf
      calc
        p.bind (fun x ↦ PMF.pure (f x)) = p.bind (fun _ ↦ PMF.pure b) :=
          PMF.bind_congr_on_support p _ _ fun x hx ↦ congrArg PMF.pure (hf x hx)
        _ = PMF.pure b := PMF.bind_const p (PMF.pure b)
    exact hbind _ _ hsupp
  simp only [hinner, PMF.bind_const]

/-- Refutation of two-user insider confidentiality (Section 6.2, `paper.md:334`):
for every `P : ModularSubgroup`, every `S : SigncryptionSuite P` with a correct symmetric cipher,
and any distinct admissible messages `m₀ ≠ m₁`, the zero-query adversary `twoUserInsiderAttacker`
achieves left-or-right distinguishing advantage `1`, random-bit winning probability `1`, and
guessing advantage `1 / 2`. -/
theorem refute_twoUser_insider_confidentiality (S : SigncryptionSuite P)
    [DecidableEq S.M] [DecidableEq S.CT]
    (hC : S.cipher.Correct) {valid : S.M → S.M → Bool} {m₀ m₁ : S.M}
    (hvalid : valid m₀ m₁ = true) (hne : m₀ ≠ m₁) :
    Game.advantage
      (twoUserInsiderLRGame (schnorrSigncryptionScheme S) valid
        (twoUserInsiderAttacker S m₀ m₁) true)
      (twoUserInsiderLRGame (schnorrSigncryptionScheme S) valid
        (twoUserInsiderAttacker S m₀ m₁) false) = 1 ∧
    Game.succProbability
      (twoUserInsiderWinGame (schnorrSigncryptionScheme S) valid
        (twoUserInsiderAttacker S m₀ m₁)) = 1 ∧
    Game.guessingAdvantage
      (twoUserInsiderWinGame (schnorrSigncryptionScheme S) valid
        (twoUserInsiderAttacker S m₀ m₁)) = (1 / 2 : ℝ≥0) := by
  have hb : ∀ b : Bool,
      twoUserInsiderLRGame (schnorrSigncryptionScheme S) valid
        (twoUserInsiderAttacker S m₀ m₁) b = PMF.pure b :=
    twoUserInsiderLRGame_attacker_eq_pure S hC hvalid hne
  have hwin :
      twoUserInsiderWinGame (schnorrSigncryptionScheme S) valid
        (twoUserInsiderAttacker S m₀ m₁) = PMF.pure true :=
    winGame_eq_pure_true_of_lr hb
  refine ⟨lr_advantage_eq_one_of_pure (hb false) (hb true), ?_⟩
  rw [hwin]
  exact succProbability_and_guessingAdvantage_pure_true

/-- Explicit zero-query adversary breaking multi-user insider confidentiality (Section 7.2,
`paper.md:355-363`): chooses an honest sender key pair `(g ^ (-1), 1)` with secret `1 ∈ [1, q - 1]`
and recovers the challenge plaintext directly using `schnorrInsiderDecrypt`. -/
def multiUserInsiderAttacker (S : SigncryptionSuite P) [DecidableEq S.M] (m₀ m₁ : S.M) :
    MultiUserInsiderAdversary (ZMod P.p)ˣ (ZMod P.q) (ZMod P.p)ˣ S.M (Signcryptext P S.CT)
      (ZMod P.q × (ZMod P.p)ˣ) where
  choose Yb := pure (((schnorrPubKey P 1, 1), (m₀, m₁)), (1, Yb))
  guess st cStar := pure (decide (schnorrInsiderDecrypt S st.2 st.1 cStar = some m₁))

/-- `multiUserInsiderAttacker` makes zero oracle queries in both stages. -/
theorem multiUserInsiderAttacker_queryBounded (S : SigncryptionSuite P) [DecidableEq S.M]
    (m₀ m₁ : S.M) (Yb : (ZMod P.p)ˣ) (st : ZMod P.q × (ZMod P.p)ˣ)
    (cStar : Signcryptext P S.CT) :
    ((multiUserInsiderAttacker S m₀ m₁).choose Yb).IsQueryBounded 0 ∧
      ((multiUserInsiderAttacker S m₀ m₁).guess st cStar).IsQueryBounded 0 :=
  ⟨OracleComp.IsCostBounded.pure _ 0, OracleComp.IsCostBounded.pure _ 0⟩

/-- In the multi-user insider confidentiality game (Section 7.2), `multiUserInsiderAttacker`
outputs the exact challenge bit `b` with probability `1`. -/
theorem multiUserInsiderLRGame_attacker_eq_pure (S : SigncryptionSuite P)
    [DecidableEq S.M] [DecidableEq S.CT]
    (hC : S.cipher.Correct) {valid : S.M → S.M → Bool} {m₀ m₁ : S.M}
    (hvalid : valid m₀ m₁ = true) (hne : m₀ ≠ m₁) (b : Bool) :
    multiUserInsiderLRGame (schnorrSigncryptionScheme S) valid
      (multiUserInsiderAttacker S m₀ m₁) b = PMF.pure b := by
  classical
  unfold multiUserInsiderLRGame multiUserInsiderAttacker
  simp only [evalProbOracle_pure, PMF.pure_bind, hvalid, ↓reduceIte]
  have hinner : ∀ kr : (ZMod P.p)ˣ × ZMod P.q,
      (ProbComp.eval ((schnorrSigncryptionScheme S).signcrypt (1 : ZMod P.q) kr.1
        (selectMsg (m₀, m₁) b))).bind
        (fun cStar ↦ PMF.pure
          (decide (schnorrInsiderDecrypt S kr.1 (1 : ZMod P.q) cStar = some m₁))) =
        PMF.pure b := by
    intro kr
    have hsupp : ∀ cStar ∈
        (ProbComp.eval ((schnorrSigncryptionScheme S).signcrypt (1 : ZMod P.q) kr.1
          (selectMsg (m₀, m₁) b))).support,
        decide (schnorrInsiderDecrypt S kr.1 (1 : ZMod P.q) cStar = some m₁) = b := by
      intro cStar hcStar
      rw [mem_support_schnorrSigncryptionScheme_signcrypt_iff] at hcStar
      rcases hcStar with ⟨x, -, hxct⟩
      rw [schnorrInsiderDecrypt_signcrypt S hC (1 : ZMod P.q) kr.1 x
        (selectMsg (m₀, m₁) b) hxct]
      cases b
      · simp only [selectMsg, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          decide_eq_false_iff_not]
        exact hne
      · simp only [selectMsg, ↓reduceIte, decide_true]
    calc
      (ProbComp.eval ((schnorrSigncryptionScheme S).signcrypt (1 : ZMod P.q) kr.1
          (selectMsg (m₀, m₁) b))).bind
          (fun cStar ↦ PMF.pure
            (decide (schnorrInsiderDecrypt S kr.1 (1 : ZMod P.q) cStar = some m₁)))
          = (ProbComp.eval ((schnorrSigncryptionScheme S).signcrypt (1 : ZMod P.q) kr.1
              (selectMsg (m₀, m₁) b))).bind (fun _ ↦ PMF.pure b) :=
            PMF.bind_congr_on_support _ _ _ fun x hx ↦ congrArg PMF.pure (hsupp x hx)
      _ = PMF.pure b := PMF.bind_const _ _
  simp only [hinner, PMF.bind_const]

/-- Refutation of multi-user insider confidentiality (Section 7.2, `paper.md:355-363`):
for every `P : ModularSubgroup`, every `S : SigncryptionSuite P` with a correct symmetric cipher,
and any distinct admissible messages `m₀ ≠ m₁`, the zero-query adversary
`multiUserInsiderAttacker` achieves left-or-right distinguishing advantage `1`, random-bit winning
probability `1`, and guessing advantage `1 / 2`. -/
theorem refute_multiUser_insider_confidentiality (S : SigncryptionSuite P)
    [DecidableEq S.M] [DecidableEq S.CT]
    (hC : S.cipher.Correct) {valid : S.M → S.M → Bool} {m₀ m₁ : S.M}
    (hvalid : valid m₀ m₁ = true) (hne : m₀ ≠ m₁) :
    Game.advantage
      (multiUserInsiderLRGame (schnorrSigncryptionScheme S) valid
        (multiUserInsiderAttacker S m₀ m₁) true)
      (multiUserInsiderLRGame (schnorrSigncryptionScheme S) valid
        (multiUserInsiderAttacker S m₀ m₁) false) = 1 ∧
    Game.succProbability
      (multiUserInsiderWinGame (schnorrSigncryptionScheme S) valid
        (multiUserInsiderAttacker S m₀ m₁)) = 1 ∧
    Game.guessingAdvantage
      (multiUserInsiderWinGame (schnorrSigncryptionScheme S) valid
        (multiUserInsiderAttacker S m₀ m₁)) = (1 / 2 : ℝ≥0) := by
  have hb : ∀ b : Bool,
      multiUserInsiderLRGame (schnorrSigncryptionScheme S) valid
        (multiUserInsiderAttacker S m₀ m₁) b = PMF.pure b :=
    multiUserInsiderLRGame_attacker_eq_pure S hC hvalid hne
  have hwin :
      multiUserInsiderWinGame (schnorrSigncryptionScheme S) valid
        (multiUserInsiderAttacker S m₀ m₁) = PMF.pure true :=
    winGame_eq_pure_true_of_lr hb
  refine ⟨lr_advantage_eq_one_of_pure (hb false) (hb true), ?_⟩
  rw [hwin]
  exact succProbability_and_guessingAdvantage_pure_true

/-- Asymptotic refutation of `Game.Indistinguishable` for two-user insider confidentiality across
any family of Schnorr signcryption instances. -/
theorem not_indistinguishable_twoUser_insider
    {P : ℕ → ModularSubgroup} (S : (n : ℕ) → SigncryptionSuite (P n))
    [∀ n, DecidableEq (S n).CT]
    (hC : ∀ n, (S n).cipher.Correct) (valid : (n : ℕ) → (S n).M → (S n).M → Bool)
    (m₀ m₁ : (n : ℕ) → (S n).M) (hvalid : ∀ n, valid n (m₀ n) (m₁ n) = true)
    (hne : ∀ n, m₀ n ≠ m₁ n) :
    ¬ Game.Indistinguishable
        (fun (A : (n : ℕ) → TwoUserInsiderAdversary (ZMod (P n).p)ˣ (ZMod (P n).q)
            (ZMod (P n).p)ˣ (S n).M (Signcryptext (P n) (S n).CT)
            (ZMod (P n).q × (ZMod (P n).p)ˣ)) n ↦
          twoUserInsiderLRGame (schnorrSigncryptionScheme (S n)) (valid n) (A n) true)
        (fun A n ↦
          twoUserInsiderLRGame (schnorrSigncryptionScheme (S n)) (valid n) (A n) false)
        (fun A ↦ ∀ n Ya Xa Yb st cStar,
          ((A n).choose Ya Xa Yb).IsQueryBounded 0 ∧
            ((A n).guess st cStar).IsQueryBounded 0) := by
  classical
  intro hInd
  have hneg := hInd (fun n ↦ twoUserInsiderAttacker (S n) (m₀ n) (m₁ n))
    (fun n ↦ twoUserInsiderAttacker_queryBounded (S n) (m₀ n) (m₁ n))
  have hconst : (fun n ↦ Game.advantage
      (twoUserInsiderLRGame (schnorrSigncryptionScheme (S n)) (valid n)
        (twoUserInsiderAttacker (S n) (m₀ n) (m₁ n)) true)
      (twoUserInsiderLRGame (schnorrSigncryptionScheme (S n)) (valid n)
        (twoUserInsiderAttacker (S n) (m₀ n) (m₁ n)) false)) = fun _ ↦ (1 : ℝ≥0) := by
    funext n
    exact (refute_twoUser_insider_confidentiality (S n) (hC n) (hvalid n) (hne n)).1
  rw [hconst] at hneg
  exact not_negligible_const one_ne_zero hneg

end InsiderRefutation

/-! ### Refutation 2: Multi-User Outsider FSO/FUO-IND-CCA2 Fails (`paper.md:342-354`) -/

section MultiUserOutsiderRefutation

variable {P : ModularSubgroup}

/-- Public sender-key-substitution transformation for Schnorr signcryption: shifts the sender
public key by `g ^ (-Δ)` and shifts `s` by `r · Δ (mod q)` while leaving `r` and `c` unchanged.
This transformation requires only public information `(P, Δ, Ya, ct)`. -/
def keySubstTransform (P : ModularSubgroup) {CT : Type} (Δ : ZMod P.q) (Ya : (ZMod P.p)ˣ)
    (ct : Signcryptext P CT) : (ZMod P.p)ˣ × Signcryptext P CT :=
  (Ya * schnorrPubKey P Δ, ⟨ct.r, ct.s + (ct.r : ZMod P.q) * Δ, ct.c⟩)

/-- For any nonzero shift `Δ ≠ 0`, `keySubstTransform` produces a strictly distinct sender public
key `Ya' ≠ Ya`. -/
theorem keySubstTransform_pk_ne (P : ModularSubgroup) {CT : Type} {Δ : ZMod P.q} (hΔ : Δ ≠ 0)
    (Ya : (ZMod P.p)ˣ) (ct : Signcryptext P CT) :
    (keySubstTransform P Δ Ya ct).1 ≠ Ya := by
  intro heq
  have hmul : Ya * schnorrPubKey P Δ = Ya * 1 := by
    simpa only [keySubstTransform, mul_one] using heq
  have h1 : schnorrPubKey P Δ = 1 := mul_left_cancel hmul
  exact hΔ ((schnorrPubKey_eq_one_iff P Δ).mp h1)

/-- `keySubstTransform` preserves the exact recovered commitment `g ^ s · Ya ^ r` for every
`Δ : ZMod q` and every `Ya, ct`. -/
theorem keySubstTransform_preserves_commitment (P : ModularSubgroup) {CT : Type}
    (Δ : ZMod P.q) (Ya : (ZMod P.p)ˣ) (ct : Signcryptext P CT) :
    let res := keySubstTransform P Δ Ya ct
    schnorrRecoveredCommitment P res.1 res.2.r res.2.s =
      schnorrRecoveredCommitment P Ya ct.r ct.s := by
  dsimp only [keySubstTransform]
  rw [schnorrRecoveredCommitment_eq, schnorrRecoveredCommitment_eq, mul_pow,
    schnorrPubKey_pow_nat, P.zmodPow_add P.g_pow_q]
  have hcancel : P.zmodPow P.g ((ct.r : ZMod P.q) * Δ) *
      P.zmodPow P.g (-((ct.r : ZMod P.q) * Δ)) = 1 := by
    rw [← P.zmodPow_add P.g_pow_q, add_neg_cancel, P.zmodPow_zero]
  calc
    P.zmodPow P.g ct.s * P.zmodPow P.g ((ct.r : ZMod P.q) * Δ) *
        (Ya ^ ct.r * P.zmodPow P.g (-((ct.r : ZMod P.q) * Δ)))
        = P.zmodPow P.g ct.s * Ya ^ ct.r *
            (P.zmodPow P.g ((ct.r : ZMod P.q) * Δ) *
              P.zmodPow P.g (-((ct.r : ZMod P.q) * Δ))) := by
          ac_rfl
    _ = P.zmodPow P.g ct.s * Ya ^ ct.r := by rw [hcancel, mul_one]

/-- `keySubstTransform` leaves the receiver's `schnorrUnsigncrypt` output completely invariant. -/
theorem keySubstTransform_preserves_unsigncrypt (S : SigncryptionSuite P)
    (Δ : ZMod P.q) (Ya : (ZMod P.p)ˣ) (Xb : ZMod P.q) (ct : Signcryptext P S.CT) :
    let res := keySubstTransform P Δ Ya ct
    schnorrUnsigncrypt S res.1 Xb res.2 = schnorrUnsigncrypt S Ya Xb ct := by
  dsimp only [keySubstTransform]
  exact schnorrUnsigncrypt_congr_commitment S Xb
    (keySubstTransform_preserves_commitment P Δ Ya ct)

/-- Multi-user sender-key-substitution existential forgery: any honestly produced signcryptext from
`Ya` to `Yb` for message `m` can be publicly transformed (without knowing `Xa`, `Xb`, or `m`) into
a valid signcryptext under a strictly different sender public key `Ya' ≠ Ya` that unsigncrypts to
`some m`. Moreover, when `Ya = schnorrPubKey P Xa`, `Ya' = schnorrPubKey P (Xa + Δ)` lies in the
order-`q` subgroup `⟨g⟩`. -/
theorem keySubstTransform_existential_forgery (S : SigncryptionSuite P) (hC : S.cipher.Correct)
    (Xa Xb x : ZMod P.q) {Δ : ZMod P.q} (hΔ : Δ ≠ 0) (m : S.M) {ct : Signcryptext P S.CT}
    (hct : ct ∈ (ProbComp.eval (schnorrSigncryptWith S Xa (schnorrPubKey P Xb) x m)).support) :
    let res := keySubstTransform P Δ (schnorrPubKey P Xa) ct
    res.1 ≠ schnorrPubKey P Xa ∧
      res.1 = schnorrPubKey P (Xa + Δ) ∧
      schnorrUnsigncrypt S res.1 Xb res.2 = some m := by
  dsimp only
  refine ⟨keySubstTransform_pk_ne P hΔ (schnorrPubKey P Xa) ct, ?_, ?_⟩
  · dsimp only [keySubstTransform]
    exact (schnorrPubKey_add P Xa Δ).symm
  · rw [keySubstTransform_preserves_unsigncrypt]
    exact schnorr_unsigncrypt_signcrypt S hC Xa Xb x m hct

/-- Explicit 1-query FSO/FUO-IND-CCA2 adversary breaking multi-user outsider confidentiality
(Section 7.1, `paper.md:342-354`): makes `0` pre-challenge queries, transforms `(pkS, C*)` via
`keySubstTransform P 1`, submits the single admissible query `(pk', C') ≠ (pkS, C*)` to the
flexible unsigncryption oracle `FUO`, and returns `decide (res = some m₁)`. -/
def multiUserOutsiderAttacker (S : SigncryptionSuite P) [DecidableEq S.M] (m₀ m₁ : S.M) :
    MultiUserOutsiderAdversary (ZMod P.p)ˣ (ZMod P.p)ˣ S.M (Signcryptext P S.CT) (ZMod P.p)ˣ where
  choose pkS _ := pure ((m₀, m₁), pkS)
  guess pkS cStar := do
    let q := keySubstTransform P 1 pkS cStar
    let res : Option S.M ← ProbOracleComp.query (Sum.inr q)
    pure (decide (res = some m₁))

/-- `multiUserOutsiderAttacker` makes `0` pre-challenge queries, at most `1` post-challenge query,
and every post-challenge query strictly obeys the Section 7.1 Step 5 restriction
`q ≠ Sum.inr (pkS, cStar)` (`paper.md:352`). -/
theorem multiUserOutsiderAttacker_admissible (S : SigncryptionSuite P) [DecidableEq S.M]
    (m₀ m₁ : S.M) (pkS pkR : (ZMod P.p)ˣ) (cStar : Signcryptext P S.CT) :
    ((multiUserOutsiderAttacker S m₀ m₁).choose pkS pkR).IsQueryBounded 0 ∧
      ((multiUserOutsiderAttacker S m₀ m₁).guess pkS cStar).IsQueryBounded 1 ∧
      ProbOracleComp.QueriesSatisfy (fun q ↦ q ≠ Sum.inr (pkS, cStar))
        ((multiUserOutsiderAttacker S m₀ m₁).guess pkS cStar) := by
  have : Fact P.q.Prime := ⟨P.prime_q⟩
  have h1ne0 : (1 : ZMod P.q) ≠ 0 := one_ne_zero
  have hpk_ne : (keySubstTransform P 1 pkS cStar).1 ≠ pkS :=
    keySubstTransform_pk_ne P h1ne0 pkS cStar
  refine ⟨OracleComp.IsCostBounded.pure _ 0, ?_, ?_⟩
  · unfold multiUserOutsiderAttacker
    dsimp only
    have hq : (ProbOracleComp.query
        (spec := FlexSigncryptSpec (ZMod P.p)ˣ (ZMod P.p)ˣ S.M (Signcryptext P S.CT))
        (Sum.inr (keySubstTransform P 1 pkS cStar))).IsQueryBounded 1 :=
      ProbOracleComp.isCostBounded_query _ _
    have hbind := hq.bind (fun res : Option S.M ↦
      OracleComp.IsCostBounded.pure (decide (res = some m₁)) 0)
    exact hbind.mono (by decide)
  · unfold multiUserOutsiderAttacker
    dsimp only
    refine OracleComp.QueriesSatisfy.bind ?_ (fun _ ↦ OracleComp.QueriesSatisfy.pure _)
    refine OracleComp.QueriesSatisfy.query ?_
    intro heq
    have hp : keySubstTransform P 1 pkS cStar = (pkS, cStar) := Sum.inr.inj heq
    exact hpk_ne (congrArg Prod.fst hp)

/-- In the multi-user outsider FSO/FUO-IND-CCA2 game (Section 7.1), `multiUserOutsiderAttacker`
outputs the exact challenge bit `b` with probability `1`. -/
theorem multiUserOutsiderLRGame_attacker_eq_pure (S : SigncryptionSuite P)
    [DecidableEq S.M] [DecidableEq S.CT]
    (hC : S.cipher.Correct) {valid : S.M → S.M → Bool} {m₀ m₁ : S.M}
    (hvalid : valid m₀ m₁ = true) (hne : m₀ ≠ m₁) (b : Bool) :
    multiUserOutsiderLRGame (schnorrSigncryptionScheme S) valid
      (multiUserOutsiderAttacker S m₀ m₁) b = PMF.pure b := by
  classical
  have : Fact P.q.Prime := ⟨P.prime_q⟩
  have h1ne0 : (1 : ZMod P.q) ≠ 0 := one_ne_zero
  unfold multiUserOutsiderLRGame multiUserOutsiderAttacker
  simp only [evalProbOracle_pure, PMF.pure_bind, hvalid, ↓reduceIte]
  have houter : ∀ ks ∈ (ProbComp.eval (schnorrSigncryptionScheme S).keyGenS).support,
      ∀ kr ∈ (ProbComp.eval (schnorrSigncryptionScheme S).keyGenR).support,
      (ProbComp.eval ((schnorrSigncryptionScheme S).signcrypt ks.2 kr.1
        (selectMsg (m₀, m₁) b))).bind
        (fun cStar ↦
          evalProbOracle
            (spec := FlexSigncryptSpec (ZMod P.p)ˣ (ZMod P.p)ˣ S.M (Signcryptext P S.CT))
            (fun
              | Sum.inl p =>
                  ProbComp.eval ((schnorrSigncryptionScheme S).signcrypt ks.2 p.1 p.2)
              | Sum.inr p =>
                  PMF.pure (if p.1 = ks.1 ∧ p.2 = cStar then none
                    else (schnorrSigncryptionScheme S).unsigncrypt p.1 kr.2 p.2))
            (do
              let res : Option S.M ←
                ProbOracleComp.query
                  (spec := FlexSigncryptSpec (ZMod P.p)ˣ (ZMod P.p)ˣ S.M (Signcryptext P S.CT))
                  (Sum.inr (keySubstTransform P 1 ks.1 cStar))
              pure (decide (res = some m₁)))) = PMF.pure b := by
    intro ks hks kr hkr
    have hsupp : ∀ cStar ∈
        (ProbComp.eval ((schnorrSigncryptionScheme S).signcrypt ks.2 kr.1
          (selectMsg (m₀, m₁) b))).support,
        evalProbOracle
          (spec := FlexSigncryptSpec (ZMod P.p)ˣ (ZMod P.p)ˣ S.M (Signcryptext P S.CT))
          (fun
            | Sum.inl p =>
                ProbComp.eval ((schnorrSigncryptionScheme S).signcrypt ks.2 p.1 p.2)
            | Sum.inr p =>
                PMF.pure (if p.1 = ks.1 ∧ p.2 = cStar then none
                  else (schnorrSigncryptionScheme S).unsigncrypt p.1 kr.2 p.2))
          (do
            let res : Option S.M ←
              ProbOracleComp.query
                (spec := FlexSigncryptSpec (ZMod P.p)ˣ (ZMod P.p)ˣ S.M (Signcryptext P S.CT))
                (Sum.inr (keySubstTransform P 1 ks.1 cStar))
            pure (decide (res = some m₁))) = PMF.pure b := by
      intro cStar hcStar
      rw [evalProbOracle_bind, evalProbOracle_query]
      simp only [PMF.pure_bind, evalProbOracle_pure]
      have hne_pk : (keySubstTransform P 1 ks.1 cStar).1 ≠ ks.1 :=
        keySubstTransform_pk_ne P h1ne0 ks.1 cStar
      have hcond : ¬ ((keySubstTransform P 1 ks.1 cStar).1 = ks.1 ∧
          (keySubstTransform P 1 ks.1 cStar).2 = cStar) := fun h ↦ hne_pk h.1
      simp only [hcond, ↓reduceIte]
      have hpres : (schnorrSigncryptionScheme S).unsigncrypt
          (keySubstTransform P 1 ks.1 cStar).1 kr.2 (keySubstTransform P 1 ks.1 cStar).2 =
          (schnorrSigncryptionScheme S).unsigncrypt ks.1 kr.2 cStar := by
        rw [schnorrSigncryptionScheme_unsigncrypt_eq]
        exact keySubstTransform_preserves_unsigncrypt S 1 ks.1 kr.2 cStar
      rw [hpres]
      have hcorr : (schnorrSigncryptionScheme S).unsigncrypt ks.1 kr.2 cStar =
          some (selectMsg (m₀, m₁) b) :=
        (schnorrSigncryptionScheme_correct S hC).unsigncrypt_eq hks hkr hcStar
      rw [hcorr]
      cases b
      · simp only [selectMsg, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
        exact congrArg PMF.pure (decide_eq_false hne)
      · simp only [selectMsg, ↓reduceIte, decide_true]
    calc
      (ProbComp.eval ((schnorrSigncryptionScheme S).signcrypt ks.2 kr.1
          (selectMsg (m₀, m₁) b))).bind _
          = (ProbComp.eval ((schnorrSigncryptionScheme S).signcrypt ks.2 kr.1
              (selectMsg (m₀, m₁) b))).bind (fun _ ↦ PMF.pure b) :=
            PMF.bind_congr_on_support _ _ _ hsupp
      _ = PMF.pure b := PMF.bind_const _ _
  calc
    (ProbComp.eval (schnorrSigncryptionScheme S).keyGenS).bind (fun ks ↦
        (ProbComp.eval (schnorrSigncryptionScheme S).keyGenR).bind (fun kr ↦ _))
        = (ProbComp.eval (schnorrSigncryptionScheme S).keyGenS).bind (fun _ ↦ PMF.pure b) := by
          refine PMF.bind_congr_on_support _ _ _ fun ks hks ↦ ?_
          calc
            (ProbComp.eval (schnorrSigncryptionScheme S).keyGenR).bind (fun kr ↦ _)
                = (ProbComp.eval (schnorrSigncryptionScheme S).keyGenR).bind
                    (fun _ ↦ PMF.pure b) :=
                  PMF.bind_congr_on_support _ _ _ fun kr hkr ↦ houter ks hks kr hkr
            _ = PMF.pure b := PMF.bind_const _ _
    _ = PMF.pure b := PMF.bind_const _ _

/-- Refutation of multi-user outsider FSO/FUO-IND-CCA2 (Section 7.1, `paper.md:342-354`):
for every `P : ModularSubgroup`, every `S : SigncryptionSuite P` with a correct symmetric cipher,
and any distinct admissible messages `m₀ ≠ m₁`, the 1-query admissible adversary
`multiUserOutsiderAttacker` achieves left-or-right distinguishing advantage `1`, random-bit
winning probability `1`, and guessing advantage `1 / 2`. -/
theorem refute_multiUser_outsider_ind_cca2 (S : SigncryptionSuite P)
    [DecidableEq S.M] [DecidableEq S.CT]
    (hC : S.cipher.Correct) {valid : S.M → S.M → Bool} {m₀ m₁ : S.M}
    (hvalid : valid m₀ m₁ = true) (hne : m₀ ≠ m₁) :
    Game.advantage
      (multiUserOutsiderLRGame (schnorrSigncryptionScheme S) valid
        (multiUserOutsiderAttacker S m₀ m₁) true)
      (multiUserOutsiderLRGame (schnorrSigncryptionScheme S) valid
        (multiUserOutsiderAttacker S m₀ m₁) false) = 1 ∧
    Game.succProbability
      (multiUserOutsiderWinGame (schnorrSigncryptionScheme S) valid
        (multiUserOutsiderAttacker S m₀ m₁)) = 1 ∧
    Game.guessingAdvantage
      (multiUserOutsiderWinGame (schnorrSigncryptionScheme S) valid
        (multiUserOutsiderAttacker S m₀ m₁)) = (1 / 2 : ℝ≥0) := by
  have hb : ∀ b : Bool,
      multiUserOutsiderLRGame (schnorrSigncryptionScheme S) valid
        (multiUserOutsiderAttacker S m₀ m₁) b = PMF.pure b :=
    multiUserOutsiderLRGame_attacker_eq_pure S hC hvalid hne
  have hwin :
      multiUserOutsiderWinGame (schnorrSigncryptionScheme S) valid
        (multiUserOutsiderAttacker S m₀ m₁) = PMF.pure true :=
    winGame_eq_pure_true_of_lr hb
  refine ⟨lr_advantage_eq_one_of_pure (hb false) (hb true), ?_⟩
  rw [hwin]
  exact succProbability_and_guessingAdvantage_pure_true

/-- Asymptotic refutation of `Game.Indistinguishable` for multi-user outsider FSO/FUO-IND-CCA2
across any family of Schnorr signcryption instances. -/
theorem not_indistinguishable_multiUser_outsider
    {P : ℕ → ModularSubgroup} (S : (n : ℕ) → SigncryptionSuite (P n))
    [∀ n, DecidableEq (S n).CT]
    (hC : ∀ n, (S n).cipher.Correct) (valid : (n : ℕ) → (S n).M → (S n).M → Bool)
    (m₀ m₁ : (n : ℕ) → (S n).M) (hvalid : ∀ n, valid n (m₀ n) (m₁ n) = true)
    (hne : ∀ n, m₀ n ≠ m₁ n) :
    ¬ Game.Indistinguishable
        (fun (A : (n : ℕ) → MultiUserOutsiderAdversary (ZMod (P n).p)ˣ (ZMod (P n).p)ˣ
            (S n).M (Signcryptext (P n) (S n).CT) (ZMod (P n).p)ˣ) n ↦
          multiUserOutsiderLRGame (schnorrSigncryptionScheme (S n)) (valid n) (A n) true)
        (fun A n ↦
          multiUserOutsiderLRGame (schnorrSigncryptionScheme (S n)) (valid n) (A n) false)
        (fun A ↦ ∀ n pkS pkR cStar,
          ((A n).choose pkS pkR).IsQueryBounded 0 ∧
            ((A n).guess pkS cStar).IsQueryBounded 1 ∧
            ProbOracleComp.QueriesSatisfy (fun q ↦ q ≠ Sum.inr (pkS, cStar))
              ((A n).guess pkS cStar)) := by
  classical
  intro hInd
  have hneg := hInd (fun n ↦ multiUserOutsiderAttacker (S n) (m₀ n) (m₁ n))
    (fun n ↦ multiUserOutsiderAttacker_admissible (S n) (m₀ n) (m₁ n))
  have hconst : (fun n ↦ Game.advantage
      (multiUserOutsiderLRGame (schnorrSigncryptionScheme (S n)) (valid n)
        (multiUserOutsiderAttacker (S n) (m₀ n) (m₁ n)) true)
      (multiUserOutsiderLRGame (schnorrSigncryptionScheme (S n)) (valid n)
        (multiUserOutsiderAttacker (S n) (m₀ n) (m₁ n)) false)) = fun _ ↦ (1 : ℝ≥0) := by
    funext n
    exact (refute_multiUser_outsider_ind_cca2 (S n) (hC n) (hvalid n) (hne n)).1
  rw [hconst] at hneg
  exact not_negligible_const one_ne_zero hneg

end MultiUserOutsiderRefutation

/-! ### Constructive Analysis: Sender/Receiver Key-Binding Blocks Key Substitution -/

section KeyBindingRepair

variable {P : ModularSubgroup}

/-- Public-key-bound variant of Schnorr signcryption implementing the informal multi-user identity
binding mentioned in Section 6 (`paper.md:324-325`): binds `(Ya, Yb)` into the keyed hash
`r = KH_{k₂}(m, Ya, Yb)`. -/
def keyBoundSchnorrSigncryptWith (S : SigncryptionSuite P)
    (boundKH : S.K₂ → S.M → (ZMod P.p)ˣ → (ZMod P.p)ˣ → ℕ)
    (Xa : ZMod P.q) (Yb : (ZMod P.p)ˣ) (x : ZMod P.q) (m : S.M) :
    ProbComp (Signcryptext P S.CT) := do
  let K := P.zmodPow Yb x
  let (k₁, k₂) := S.deriveKeys K
  let r := boundKH k₂ m (schnorrPubKey P Xa) Yb
  let s := x + (r : ZMod P.q) * Xa
  let c ← S.cipher.encrypt k₁ m
  pure ⟨r, s, c⟩

/-- Public-key-bound variant of Schnorr unsigncryption verifying `boundKH k₂ m Ya Yb = r`. -/
def keyBoundSchnorrUnsigncrypt (S : SigncryptionSuite P)
    (boundKH : S.K₂ → S.M → (ZMod P.p)ˣ → (ZMod P.p)ˣ → ℕ)
    (Ya : (ZMod P.p)ˣ) (Xb : ZMod P.q) (ct : Signcryptext P S.CT) : Option S.M :=
  let K := schnorrRecoveredKey P Ya Xb ct.r ct.s
  let (k₁, k₂) := S.deriveKeys K
  match S.cipher.decrypt k₁ ct.c with
  | none => none
  | some m => if boundKH k₂ m Ya (schnorrPubKey P Xb) = ct.r then some m else none

/-- Public-key-bound Schnorr signcryption remains unconditionally correct. -/
theorem keyBoundSchnorr_correct (S : SigncryptionSuite P)
    (boundKH : S.K₂ → S.M → (ZMod P.p)ˣ → (ZMod P.p)ˣ → ℕ)
    (hC : S.cipher.Correct) (Xa Xb x : ZMod P.q) (m : S.M) {ct : Signcryptext P S.CT}
    (hct : ct ∈ (ProbComp.eval
      (keyBoundSchnorrSigncryptWith S boundKH Xa (schnorrPubKey P Xb) x m)).support) :
    keyBoundSchnorrUnsigncrypt S boundKH (schnorrPubKey P Xa) Xb ct = some m := by
  simp only [keyBoundSchnorrSigncryptWith, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hct
  rcases hct with ⟨c, hc, rfl⟩
  simp only [keyBoundSchnorrUnsigncrypt]
  rw [schnorr_key_agreement P Xa Xb x _]
  have hdec := hC (S.deriveKeys (P.zmodPow (schnorrPubKey P Xb) x)).1 m c hc
  rw [hdec]
  simp only [↓reduceIte]

/-- Binding `(Ya, Yb)` into `KH` blocks `keySubstTransform`: whenever `boundKH` distinguishes the
substituted sender key `Ya' ≠ Ya` from `Ya`, `keyBoundSchnorrUnsigncrypt` rejects `(Ya', ct')`. -/
theorem keyBoundSchnorr_rejects_keySubst (S : SigncryptionSuite P)
    (boundKH : S.K₂ → S.M → (ZMod P.p)ˣ → (ZMod P.p)ˣ → ℕ)
    (hC : S.cipher.Correct) (Xa Xb x Δ : ZMod P.q) (m : S.M) {ct : Signcryptext P S.CT}
    (hct : ct ∈ (ProbComp.eval
      (keyBoundSchnorrSigncryptWith S boundKH Xa (schnorrPubKey P Xb) x m)).support)
    (hbind_ne : boundKH (S.deriveKeys (P.zmodPow (schnorrPubKey P Xb) x)).2 m
      (schnorrPubKey P Xa * schnorrPubKey P Δ) (schnorrPubKey P Xb) ≠
      boundKH (S.deriveKeys (P.zmodPow (schnorrPubKey P Xb) x)).2 m
        (schnorrPubKey P Xa) (schnorrPubKey P Xb)) :
    let res := keySubstTransform P Δ (schnorrPubKey P Xa) ct
    keyBoundSchnorrUnsigncrypt S boundKH res.1 Xb res.2 = none := by
  simp only [keyBoundSchnorrSigncryptWith, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hct
  rcases hct with ⟨c, hc, rfl⟩
  dsimp only [keyBoundSchnorrUnsigncrypt]
  rw [schnorrRecoveredKey_eq, keySubstTransform_preserves_commitment, ← schnorrRecoveredKey_eq]
  rw [schnorr_key_agreement P Xa Xb x _]
  dsimp only [keySubstTransform]
  have hdec := hC (S.deriveKeys (P.zmodPow (schnorrPubKey P Xb) x)).1 m c hc
  rw [hdec]
  simp only [hbind_ne, ↓reduceIte]

end KeyBindingRepair

/-! ### Unconditional Non-Degenerate Standing-Hypothesis Witness -/

section NonVacuity

/-- Concrete non-degenerate byte-wise additive symmetric cipher on `ZMod 256` (strictly correct). -/
def exampleCipher : SymmetricCipher (ZMod 256) (ZMod 256) (ZMod 256) where
  encrypt k m := pure (m + k)
  decrypt k c := some (c - k)

/-- `exampleCipher` satisfies `SymmetricCipher.Correct`. -/
theorem exampleCipher_correct : exampleCipher.Correct := by
  intro k m c hc
  simp only [exampleCipher, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
  subst hc
  simp only [exampleCipher, add_sub_cancel_right]

/-- Concrete non-degenerate `SigncryptionSuite` over the Section 4 subgroup
`(p, q, g) = (23, 11, 2)` (`paper.md:291`). -/
abbrev exampleSuite : SigncryptionSuite exampleSubgroup where
  Digest := ZMod 256 × ZMod 256
  K₁ := ZMod 256
  K₂ := ZMod 256
  M := ZMod 256
  CT := ZMod 256
  hash u := ((u.val.val : ZMod 256), (u.val.val + 1 : ZMod 256))
  split d := d
  keyedHash k₂ m := (k₂.val + m.val) % 23
  cipher := exampleCipher

/-- Unconditional standing-hypothesis non-vacuity theorem: the concrete Section 4 parameter
instance `(p, q, g) = (23, 11, 2)` with `exampleSuite` and distinct messages `0 ≠ 1` in `ZMod 256`
simultaneously inhabits all standing hypotheses, scheme correctness, and all three advantage-`1`
security refutations. -/
theorem nonvacuity_schnorr_signcryption :
    exampleSuite.cipher.Correct ∧
      (schnorrSigncryptionScheme exampleSuite).Correct ∧
      Game.advantage
        (twoUserInsiderLRGame (schnorrSigncryptionScheme exampleSuite) (fun _ _ ↦ true)
          (twoUserInsiderAttacker exampleSuite (0 : ZMod 256) (1 : ZMod 256)) true)
        (twoUserInsiderLRGame (schnorrSigncryptionScheme exampleSuite) (fun _ _ ↦ true)
          (twoUserInsiderAttacker exampleSuite (0 : ZMod 256) (1 : ZMod 256)) false) = 1 ∧
      Game.advantage
        (multiUserInsiderLRGame (schnorrSigncryptionScheme exampleSuite) (fun _ _ ↦ true)
          (multiUserInsiderAttacker exampleSuite (0 : ZMod 256) (1 : ZMod 256)) true)
        (multiUserInsiderLRGame (schnorrSigncryptionScheme exampleSuite) (fun _ _ ↦ true)
          (multiUserInsiderAttacker exampleSuite (0 : ZMod 256) (1 : ZMod 256)) false) = 1 ∧
      Game.advantage
        (multiUserOutsiderLRGame (schnorrSigncryptionScheme exampleSuite) (fun _ _ ↦ true)
          (multiUserOutsiderAttacker exampleSuite (0 : ZMod 256) (1 : ZMod 256)) true)
        (multiUserOutsiderLRGame (schnorrSigncryptionScheme exampleSuite) (fun _ _ ↦ true)
          (multiUserOutsiderAttacker exampleSuite (0 : ZMod 256) (1 : ZMod 256)) false) = 1 := by
  have hC : exampleSuite.cipher.Correct := exampleCipher_correct
  have hne : (0 : ZMod 256) ≠ (1 : ZMod 256) := by decide
  refine ⟨hC, schnorrSigncryptionScheme_correct exampleSuite hC, ?_, ?_, ?_⟩
  · exact (refute_twoUser_insider_confidentiality exampleSuite hC
      (valid := fun _ _ ↦ true) rfl hne).1
  · exact (refute_multiUser_insider_confidentiality exampleSuite hC
      (valid := fun _ _ ↦ true) rfl hne).1
  · exact (refute_multiUser_outsider_ind_cca2 exampleSuite hC
      (valid := fun _ _ ↦ true) rfl hne).1

end NonVacuity

end Papers.arxiv_1202_1663
