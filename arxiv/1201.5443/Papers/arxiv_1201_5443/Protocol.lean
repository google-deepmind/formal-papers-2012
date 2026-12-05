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

public import Cslib.Crypto.Protocols.PerfectSecrecy.Encryption
public import Papers.arxiv_1201_5443.Defs

import Mathlib.SetTheory.Cardinal.Finite

/-!
# DSKE Protocol Correctness via `Cslib` Encryption Interfaces

Formalizes the operational correctness of the Dynamic Session Key Exchange (DSKE)
method (`arXiv:1201.5443`, Sections 2–3)
using canonical `Cslib` cryptographic interfaces:

- Computable bijection `keyAlphabetPosEquiv` between local coordinates `Fin k × Fin k`
  and the duplicate-free session key alphabet `KeyAlphabet p q n w₁`, with
  `Nat.card (KeyAlphabet p q n w₁) = k ^ 2`.
- Total deterministic session encryption `dskeEncrypt` and decryption `dskeDecrypt`,
  satisfying `dskeDecrypt_dskeEncrypt`.
- `dskeCaseIIScheme`: the DSKE session cipher with fixed Layer 1 & Layer 2 and arbitrary
  Layer-3 distribution `gen : PMF (SubboxOffset k)` as a
  `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`.
- `twoMessageScheme`: the two-message deterministic session cipher as a
  `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`.
- `SessionOutcome` and `dskeExecution`: probabilistic honest two-party execution law
  with `dskeExecution_correct` proving Alice and Bob always agree on the session key.

## Main definitions

- `Papers.arxiv_1201_5443.keyAlphabetPosEquiv`
- `Papers.arxiv_1201_5443.dskeEncrypt`
- `Papers.arxiv_1201_5443.dskeDecrypt`
- `Papers.arxiv_1201_5443.dskeCaseIIScheme`
- `Papers.arxiv_1201_5443.twoMessageScheme`
- `Papers.arxiv_1201_5443.dskeExecution`

## Main results

- `Papers.arxiv_1201_5443.card_keyAlphabet_eq`
- `Papers.arxiv_1201_5443.dskeDecrypt_dskeEncrypt`
- `Papers.arxiv_1201_5443.dskeEncrypt_injective`
- `Papers.arxiv_1201_5443.dskeExecution_correct`
-/

public section

namespace Papers.arxiv_1201_5443

/-- Every element of `KeyAlphabet p q n w₁` is located by `findS1Pos?` when `s1Subbox`
is duplicate-free. -/
theorem findS1Pos?_isSome_of_mem {p q n k : ℕ} {w₁ : SubboxOffset k}
    (hInj : Function.Injective (Function.uncurry (s1Subbox p q n w₁)))
    (m : KeyAlphabet p q n w₁) :
    (findS1Pos? p q n w₁ m.val).isSome := by
  rcases m.property with ⟨⟨i, j⟩, hij⟩
  rw [← hij, findS1Pos?_s1Subbox hInj i j]
  rfl

/-- Computable bijection between local coordinates `Fin k × Fin k` and the duplicate-free
session key alphabet `KeyAlphabet p q n w₁`. -/
def keyAlphabetPosEquiv {p q n k : ℕ} {w₁ : SubboxOffset k}
    (hInj : Function.Injective (Function.uncurry (s1Subbox p q n w₁))) :
    Fin k × Fin k ≃ KeyAlphabet p q n w₁ where
  toFun pos := ⟨s1Subbox p q n w₁ pos.1 pos.2, ⟨pos, rfl⟩⟩
  invFun m := (findS1Pos? p q n w₁ m.val).get (findS1Pos?_isSome_of_mem hInj m)
  left_inv pos := by
    have h := findS1Pos?_s1Subbox hInj pos.1 pos.2
    dsimp only
    simp only [h, Option.get_some]
  right_inv m := by
    apply Subtype.ext
    exact s1Subbox_of_findS1Pos?_eq_some (Option.some_get _).symm

/-- Value of `keyAlphabetPosEquiv` at local coordinates `(i, j)`. -/
@[simp]
theorem keyAlphabetPosEquiv_val {p q n k : ℕ} {w₁ : SubboxOffset k}
    (hInj : Function.Injective (Function.uncurry (s1Subbox p q n w₁)))
    (pos : Fin k × Fin k) :
    (keyAlphabetPosEquiv hInj pos).val = s1Subbox p q n w₁ pos.1 pos.2 := by
  rfl

/-- Cardinality of a duplicate-free `k × k` DSKE key alphabet is `k ^ 2`. -/
theorem card_keyAlphabet_eq {p q n k : ℕ} {w₁ : SubboxOffset k}
    (hInj : Function.Injective (Function.uncurry (s1Subbox p q n w₁))) :
    Nat.card (KeyAlphabet p q n w₁) = k ^ 2 := by
  rw [Nat.card_congr (keyAlphabetPosEquiv hInj).symm, Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_fin, sq]

/-- Total deterministic DSKE encryption on `KeyAlphabet p q n w₁` using Layer-3 offset `w₂`. -/
def dskeEncrypt {p q n k : ℕ} (w₁ : SubboxOffset k)
    (hInj : Function.Injective (Function.uncurry (s1Subbox p q n w₁)))
    (w₂ : SubboxOffset k) (m : KeyAlphabet p q n w₁) : Fin 256 :=
  let pos := (keyAlphabetPosEquiv hInj).symm m
  s2Subbox w₂ pos.1 pos.2

/-- Total deterministic DSKE decryption into `KeyAlphabet p q n w₁` (for `1 ≤ k`),
defaulting to the `(0, 0)` key on bytes outside `s2Subbox w₂`. -/
def dskeDecrypt {p q n k : ℕ} (w₁ : SubboxOffset k) (hk : 1 ≤ k)
    (w₂ : SubboxOffset k) (c : Fin 256) : KeyAlphabet p q n w₁ :=
  match decodeS2Pos? w₂ c with
  | some pos => ⟨s1Subbox p q n w₁ pos.1 pos.2, ⟨pos, rfl⟩⟩
  | none =>
    ⟨s1Subbox p q n w₁ ⟨0, hk⟩ ⟨0, hk⟩, ⟨(⟨0, hk⟩, ⟨0, hk⟩), rfl⟩⟩

/-- Encryption of the key at local position `pos` produces `s2Subbox w₂ pos.1 pos.2`. -/
@[simp]
theorem dskeEncrypt_keyAlphabetPosEquiv {p q n k : ℕ} (w₁ : SubboxOffset k)
    (hInj : Function.Injective (Function.uncurry (s1Subbox p q n w₁)))
    (w₂ : SubboxOffset k) (pos : Fin k × Fin k) :
    dskeEncrypt w₁ hInj w₂ (keyAlphabetPosEquiv hInj pos) = s2Subbox w₂ pos.1 pos.2 := by
  simp [dskeEncrypt]

/-- Round-trip correctness of total DSKE encryption and decryption (Sections 2–3). -/
theorem dskeDecrypt_dskeEncrypt {p q n k : ℕ} (w₁ : SubboxOffset k)
    (hInj : Function.Injective (Function.uncurry (s1Subbox p q n w₁)))
    (hk : 1 ≤ k) (w₂ : SubboxOffset k) (m : KeyAlphabet p q n w₁) :
    dskeDecrypt w₁ hk w₂ (dskeEncrypt w₁ hInj w₂ m) = m := by
  simp only [dskeDecrypt, dskeEncrypt, decodeS2Pos?_s2Subbox]
  exact (keyAlphabetPosEquiv hInj).apply_symm_apply m

/-- DSKE session encryption is injective on `KeyAlphabet p q n w₁` for every Layer-3 offset. -/
theorem dskeEncrypt_injective {p q n k : ℕ} (w₁ : SubboxOffset k)
    (hInj : Function.Injective (Function.uncurry (s1Subbox p q n w₁)))
    (hk : 1 ≤ k) (w₂ : SubboxOffset k) :
    Function.Injective (dskeEncrypt w₁ hInj w₂) :=
  Function.LeftInverse.injective (dskeDecrypt_dskeEncrypt w₁ hInj hk w₂)

/-- Compatibility of `dskeEncrypt` with the partial lookup encoder `encodeKey?`. -/
theorem encodeKey?_eq_some_dskeEncrypt {p q n k : ℕ} (w₁ : SubboxOffset k)
    (hInj : Function.Injective (Function.uncurry (s1Subbox p q n w₁)))
    (w₂ : SubboxOffset k) (m : KeyAlphabet p q n w₁) :
    encodeKey? p q n w₁ w₂ m.val = some (dskeEncrypt w₁ hInj w₂ m) := by
  obtain ⟨pos, rfl⟩ := (keyAlphabetPosEquiv hInj).surjective m
  rw [keyAlphabetPosEquiv_val, dskeEncrypt_keyAlphabetPosEquiv]
  exact encodeKey?_s1Subbox hInj pos.1 pos.2

/-- The DSKE single-session encryption scheme under Case II (fixed Layer 1 and Layer 2,
secret Layer 3 sampled from `gen : PMF (SubboxOffset k)`), modeled as a canonical
`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` (Sections 2 and 3.2). -/
noncomputable def dskeCaseIIScheme {p q n k : ℕ} (w₁ : SubboxOffset k)
    (hInj : Function.Injective (Function.uncurry (s1Subbox p q n w₁)))
    (hk : 1 ≤ k) (gen : PMF (SubboxOffset k)) :
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme
      (KeyAlphabet p q n w₁) (SubboxOffset k) (Fin 256) :=
  Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.ofPure
    gen (dskeEncrypt w₁ hInj) (dskeDecrypt w₁ hk)
    (fun w₂ m ↦ dskeDecrypt_dskeEncrypt w₁ hInj hk w₂ m)

/-- Key distribution of `dskeCaseIIScheme`. -/
@[simp]
theorem dskeCaseIIScheme_gen {p q n k : ℕ} (w₁ : SubboxOffset k)
    (hInj : Function.Injective (Function.uncurry (s1Subbox p q n w₁)))
    (hk : 1 ≤ k) (gen : PMF (SubboxOffset k)) :
    (dskeCaseIIScheme w₁ hInj hk gen).gen = gen := by
  rfl

/-- Encryption law of `dskeCaseIIScheme`. -/
@[simp]
theorem dskeCaseIIScheme_enc {p q n k : ℕ} (w₁ : SubboxOffset k)
    (hInj : Function.Injective (Function.uncurry (s1Subbox p q n w₁)))
    (hk : 1 ≤ k) (gen : PMF (SubboxOffset k))
    (w₂ : SubboxOffset k) (m : KeyAlphabet p q n w₁) :
    (dskeCaseIIScheme w₁ hInj hk gen).enc w₂ m = PMF.pure (dskeEncrypt w₁ hInj w₂ m) := by
  rfl

/-- Two-message product of any deterministic encryption scheme reusing the same key
across two messages in one session. -/
noncomputable def twoMessageScheme {M K C : Type} (gen : PMF K)
    (enc : K → M → C) (dec : K → C → M)
    (h : ∀ key, Function.LeftInverse (dec key) (enc key)) :
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme (M × M) K (C × C) :=
  Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.ofPure
    gen (fun key m ↦ (enc key m.1, enc key m.2)) (fun key c ↦ (dec key c.1, dec key c.2))
    (fun key m ↦ Prod.ext (h key m.1) (h key m.2))

/-- Key distribution of `twoMessageScheme`. -/
@[simp]
theorem twoMessageScheme_gen {M K C : Type} (gen : PMF K)
    (enc : K → M → C) (dec : K → C → M)
    (h : ∀ key, Function.LeftInverse (dec key) (enc key)) :
    (twoMessageScheme gen enc dec h).gen = gen := by
  rfl

/-- Encryption law of `twoMessageScheme`. -/
@[simp]
theorem twoMessageScheme_enc {M K C : Type} (gen : PMF K)
    (enc : K → M → C) (dec : K → C → M)
    (h : ∀ key, Function.LeftInverse (dec key) (enc key))
    (key : K) (m : M × M) :
    (twoMessageScheme gen enc dec h).enc key m = PMF.pure (enc key m.1, enc key m.2) := by
  rfl

/-- Probabilistic law of one honest DSKE session execution: Alice draws a session key `m`
from `msgDist` and Layer-3 offset `w₂` from `layer3Dist`, transmits `c = dskeEncrypt w₁ hInj w₂ m`,
and Bob outputs `dskeDecrypt w₁ hk w₂ c` (Sections 2–3). -/
noncomputable def dskeExecution {p q n k : ℕ} (w₁ : SubboxOffset k)
    (hInj : Function.Injective (Function.uncurry (s1Subbox p q n w₁)))
    (hk : 1 ≤ k) (msgDist : PMF (KeyAlphabet p q n w₁))
    (layer3Dist : PMF (SubboxOffset k)) :
    PMF (SessionOutcome (KeyAlphabet p q n w₁)) :=
  layer3Dist.bind fun w₂ ↦
    msgDist.bind fun m ↦
      let c := dskeEncrypt w₁ hInj w₂ m
      PMF.pure
        { transcript := c
          aliceKey := m
          bobKey := dskeDecrypt w₁ hk w₂ c }

/-- Correctness of honest DSKE session execution (Section 3):
for every execution outcome in the support of `dskeExecution`, Alice and Bob agree on
the session key. -/
theorem dskeExecution_correct {p q n k : ℕ} (w₁ : SubboxOffset k)
    (hInj : Function.Injective (Function.uncurry (s1Subbox p q n w₁)))
    (hk : 1 ≤ k) (msgDist : PMF (KeyAlphabet p q n w₁))
    (layer3Dist : PMF (SubboxOffset k)) :
    ∀ outcome ∈ (dskeExecution w₁ hInj hk msgDist layer3Dist).support,
      outcome.aliceKey = outcome.bobKey := by
  intro outcome hout
  unfold dskeExecution at hout
  rw [PMF.mem_support_bind_iff] at hout
  rcases hout with ⟨w₂, _, hm⟩
  rw [PMF.mem_support_bind_iff] at hm
  rcases hm with ⟨m, _, hp⟩
  rw [PMF.mem_support_pure_iff] at hp
  subst hp
  exact (dskeDecrypt_dskeEncrypt w₁ hInj hk w₂ m).symm

end Papers.arxiv_1201_5443
