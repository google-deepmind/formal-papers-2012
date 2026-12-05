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

public import Papers.arxiv_1202_1663.Defs
import Mathlib.Algebra.Field.ZMod

/-!
# ElGamal Signcryption (Zheng's SCS1 and SCS2)

This module formalizes Section 2 of Laura Savu, *"Signcryption scheme based on schnorr digital
signature"* (`arXiv:1202.1663`, `paper.md:82-128`), presenting Youliang Zheng's original ElGamal
signcryption schemes SCS1 (using shortened digital signature standard SDSS1) and SCS2 (using SDSS2).

## Main definitions

- `Papers.arxiv_1202_1663.elGamalPubKey`: public key `Y = g ^ X mod p` (`paper.md:104, 108`).
- `Papers.arxiv_1202_1663.scs1SigncryptWith`, `Papers.arxiv_1202_1663.scs1Unsigncrypt`:
  Zheng's SCS1 signcryption (`s = x / (r + Xa) mod q`) and unsigncryption
  (`K = (Ya · g^r)^(s · Xb) mod p`, `paper.md:115, 122`).
- `Papers.arxiv_1202_1663.scs2SigncryptWith`, `Papers.arxiv_1202_1663.scs2Unsigncrypt`:
  Zheng's SCS2 signcryption (`s = x / (1 + Xa · r) mod q`) and unsigncryption
  (`K = (g · Ya^r)^(s · Xb) mod p`, `paper.md:116, 123`).
- `Papers.arxiv_1202_1663.scs1InsiderDecrypt`, `Papers.arxiv_1202_1663.scs2InsiderDecrypt`:
  deterministic sender-key plaintext recovery algorithms for SCS1 and SCS2.

## Main results

- `Papers.arxiv_1202_1663.scs1_key_agreement`, `Papers.arxiv_1202_1663.scs2_key_agreement`:
  algebraic key-agreement identities under the non-zero denominator conditions
  `r + Xa ≠ 0 (mod q)` and `1 + Xa · r ≠ 0 (mod q)`.
- `Papers.arxiv_1202_1663.scs1_unsigncrypt_signcrypt`,
  `Papers.arxiv_1202_1663.scs2_unsigncrypt_signcrypt`: full correctness of SCS1 and SCS2
  whenever the underlying symmetric cipher is correct and the modular denominator is nonzero.
- `Papers.arxiv_1202_1663.scs1_zero_denominator_exists`,
  `Papers.arxiv_1202_1663.scs2_zero_denominator_exists`: existence of zero-denominator hash
  values where modular inversion modulo `q` fails (contrasting with Schnorr signcryption,
  `paper.md:206`).
- `Papers.arxiv_1202_1663.scs1_insider_decrypt_signcrypt`,
  `Papers.arxiv_1202_1663.scs2_insider_decrypt_signcrypt`: sender-key recovery of `x` and `m`
  for SCS1 and SCS2.
-/

public section

namespace Papers.arxiv_1202_1663

open Cslib

section ElGamal

variable {P : ModularSubgroup}

/-- ElGamal signcryption public key `Y = g ^ X mod p` (`paper.md:104, 108`). -/
def elGamalPubKey (P : ModularSubgroup) (x : ZMod P.q) : (ZMod P.p)ˣ :=
  P.zmodPow P.g x

/-- ElGamal public keys are `q`-torsion units. -/
theorem elGamalPubKey_pow_q (P : ModularSubgroup) (x : ZMod P.q) :
    (elGamalPubKey P x) ^ P.q = 1 :=
  P.g_zmodPow_pow_q x

/-- Key generation for ElGamal signcryption sender/receiver (`paper.md:100-108`). -/
def elGamalKeyGen (P : ModularSubgroup) : ProbComp ((ZMod P.p)ˣ × ZMod P.q) := do
  let x ← P.sampleSecret
  pure (elGamalPubKey P x, x)

/-- SCS1 (SDSS1) signcryption with explicit ephemeral secret `x` (`paper.md:109-118`):
computes `K = Yb ^ x mod p`, `(k₁, k₂) = split(hash(K))`, `r = KH_{k₂}(m)`,
`s = x · (r + Xa)⁻¹ mod q`, and `c ← E_{k₁}(m)`. -/
def scs1SigncryptWith (S : SigncryptionSuite P) (Xa : ZMod P.q) (Yb : (ZMod P.p)ˣ)
    (x : ZMod P.q) (m : S.M) : ProbComp (Signcryptext P S.CT) := do
  let K := P.zmodPow Yb x
  let (k₁, k₂) := S.deriveKeys K
  let r := S.keyedHash k₂ m
  let s := x * ((r : ZMod P.q) + Xa)⁻¹
  let c ← S.cipher.encrypt k₁ m
  pure ⟨r, s, c⟩

/-- SCS2 (SDSS2) signcryption with explicit ephemeral secret `x` (`paper.md:109-118`):
computes `K = Yb ^ x mod p`, `(k₁, k₂) = split(hash(K))`, `r = KH_{k₂}(m)`,
`s = x · (1 + Xa · r)⁻¹ mod q`, and `c ← E_{k₁}(m)`. -/
def scs2SigncryptWith (S : SigncryptionSuite P) (Xa : ZMod P.q) (Yb : (ZMod P.p)ˣ)
    (x : ZMod P.q) (m : S.M) : ProbComp (Signcryptext P S.CT) := do
  let K := P.zmodPow Yb x
  let (k₁, k₂) := S.deriveKeys K
  let r := S.keyedHash k₂ m
  let s := x * (1 + Xa * (r : ZMod P.q))⁻¹
  let c ← S.cipher.encrypt k₁ m
  pure ⟨r, s, c⟩

/-- Group element recovered during SCS1 unsigncryption: `(Ya · g ^ r) ^ (s · Xb) mod p`
(`paper.md:122`). -/
def scs1RecoveredKey (P : ModularSubgroup) (Ya : (ZMod P.p)ˣ) (Xb : ZMod P.q)
    (r : ℕ) (s : ZMod P.q) : (ZMod P.p)ˣ :=
  P.zmodPow (Ya * P.g ^ r) (s * Xb)

/-- Group element recovered during SCS2 unsigncryption: `(g · Ya ^ r) ^ (s · Xb) mod p`
(`paper.md:123`). -/
def scs2RecoveredKey (P : ModularSubgroup) (Ya : (ZMod P.p)ˣ) (Xb : ZMod P.q)
    (r : ℕ) (s : ZMod P.q) : (ZMod P.p)ˣ :=
  P.zmodPow (P.g * Ya ^ r) (s * Xb)

/-- SCS1 unsigncryption (`paper.md:119-126`): recovers `K = (Ya · g ^ r) ^ (s · Xb) mod p`,
splits `hash(K)` into `(k₁, k₂)`, decrypts `m = D_{k₁}(c)`, and accepts iff `KH_{k₂}(m) = r`. -/
def scs1Unsigncrypt (S : SigncryptionSuite P) (Ya : (ZMod P.p)ˣ) (Xb : ZMod P.q)
    (ct : Signcryptext P S.CT) : Option S.M :=
  let K := scs1RecoveredKey P Ya Xb ct.r ct.s
  let (k₁, k₂) := S.deriveKeys K
  match S.cipher.decrypt k₁ ct.c with
  | none => none
  | some m => if S.keyedHash k₂ m = ct.r then some m else none

/-- SCS2 unsigncryption (`paper.md:119-126`): recovers `K = (g · Ya ^ r) ^ (s · Xb) mod p`,
splits `hash(K)` into `(k₁, k₂)`, decrypts `m = D_{k₁}(c)`, and accepts iff `KH_{k₂}(m) = r`. -/
def scs2Unsigncrypt (S : SigncryptionSuite P) (Ya : (ZMod P.p)ˣ) (Xb : ZMod P.q)
    (ct : Signcryptext P S.CT) : Option S.M :=
  let K := scs2RecoveredKey P Ya Xb ct.r ct.s
  let (k₁, k₂) := S.deriveKeys K
  match S.cipher.decrypt k₁ ct.c with
  | none => none
  | some m => if S.keyedHash k₂ m = ct.r then some m else none

/-- SCS1 algebraic key agreement (`paper.md:112, 115, 122`): whenever `r + Xa ≠ 0 (mod q)`,
`(Ya · g ^ r) ^ (s · Xb) = Yb ^ x` in `(ZMod p)ˣ`. -/
theorem scs1_key_agreement (P : ModularSubgroup) (Xa Xb x : ZMod P.q) (r : ℕ)
    (hden : (r : ZMod P.q) + Xa ≠ 0) :
    scs1RecoveredKey P (elGamalPubKey P Xa) Xb r (x * ((r : ZMod P.q) + Xa)⁻¹) =
      P.zmodPow (elGamalPubKey P Xb) x := by
  have : Fact P.q.Prime := ⟨P.prime_q⟩
  have hbase : elGamalPubKey P Xa * P.g ^ r = P.zmodPow P.g ((r : ZMod P.q) + Xa) := by
    rw [elGamalPubKey, ← P.zmodPow_natCast P.g_pow_q r, ← P.zmodPow_add P.g_pow_q, add_comm]
  have hcancel :
      ((r : ZMod P.q) + Xa) * (x * ((r : ZMod P.q) + Xa)⁻¹ * Xb) = Xb * x := by
    calc
      ((r : ZMod P.q) + Xa) * (x * ((r : ZMod P.q) + Xa)⁻¹ * Xb)
          = (((r : ZMod P.q) + Xa) * ((r : ZMod P.q) + Xa)⁻¹) * (Xb * x) := by ring
      _ = 1 * (Xb * x) := by rw [mul_inv_cancel₀ hden]
      _ = Xb * x := one_mul _
  rw [scs1RecoveredKey, hbase, ← P.zmodPow_mul P.g_pow_q, hcancel,
    P.zmodPow_mul P.g_pow_q, elGamalPubKey]

/-- SCS2 algebraic key agreement (`paper.md:112, 116, 123`): whenever `1 + Xa · r ≠ 0 (mod q)`,
`(g · Ya ^ r) ^ (s · Xb) = Yb ^ x` in `(ZMod p)ˣ`. -/
theorem scs2_key_agreement (P : ModularSubgroup) (Xa Xb x : ZMod P.q) (r : ℕ)
    (hden : 1 + Xa * (r : ZMod P.q) ≠ 0) :
    scs2RecoveredKey P (elGamalPubKey P Xa) Xb r (x * (1 + Xa * (r : ZMod P.q))⁻¹) =
      P.zmodPow (elGamalPubKey P Xb) x := by
  have : Fact P.q.Prime := ⟨P.prime_q⟩
  have hpow : (elGamalPubKey P Xa) ^ r = P.zmodPow P.g (Xa * (r : ZMod P.q)) := by
    rw [← P.zmodPow_natCast (elGamalPubKey_pow_q P Xa) r, elGamalPubKey,
      ← P.zmodPow_mul P.g_pow_q]
  have hbase : P.g * (elGamalPubKey P Xa) ^ r = P.zmodPow P.g (1 + Xa * (r : ZMod P.q)) := by
    rw [P.zmodPow_add P.g_pow_q, P.zmodPow_one, hpow]
  have hcancel :
      (1 + Xa * (r : ZMod P.q)) * (x * (1 + Xa * (r : ZMod P.q))⁻¹ * Xb) = Xb * x := by
    calc
      (1 + Xa * (r : ZMod P.q)) * (x * (1 + Xa * (r : ZMod P.q))⁻¹ * Xb)
          = ((1 + Xa * (r : ZMod P.q)) * (1 + Xa * (r : ZMod P.q))⁻¹) * (Xb * x) := by ring
      _ = 1 * (Xb * x) := by rw [mul_inv_cancel₀ hden]
      _ = Xb * x := one_mul _
  rw [scs2RecoveredKey, hbase, ← P.zmodPow_mul P.g_pow_q, hcancel,
    P.zmodPow_mul P.g_pow_q, elGamalPubKey]

/-- Correctness of Zheng's SCS1 signcryption (`paper.md:109-126`): whenever the underlying
symmetric cipher is correct and `r + Xa ≠ 0 (mod q)`, unsigncrypting recovers `some m`. -/
theorem scs1_unsigncrypt_signcrypt (S : SigncryptionSuite P) (hC : S.cipher.Correct)
    (Xa Xb x : ZMod P.q) (m : S.M)
    (hden : (S.keyedHash (S.deriveKeys (P.zmodPow (elGamalPubKey P Xb) x)).2 m : ZMod P.q) +
      Xa ≠ 0)
    {ct : Signcryptext P S.CT}
    (hct : ct ∈ (ProbComp.eval (scs1SigncryptWith S Xa (elGamalPubKey P Xb) x m)).support) :
    scs1Unsigncrypt S (elGamalPubKey P Xa) Xb ct = some m := by
  simp only [scs1SigncryptWith, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hct
  rcases hct with ⟨c, hc, rfl⟩
  simp only [scs1Unsigncrypt]
  rw [scs1_key_agreement P Xa Xb x _ hden]
  have hdec := hC (S.deriveKeys (P.zmodPow (elGamalPubKey P Xb) x)).1 m c hc
  rw [hdec]
  simp only [↓reduceIte]

/-- Correctness of Zheng's SCS2 signcryption (`paper.md:109-126`): whenever the underlying
symmetric cipher is correct and `1 + Xa · r ≠ 0 (mod q)`, unsigncrypting recovers `some m`. -/
theorem scs2_unsigncrypt_signcrypt (S : SigncryptionSuite P) (hC : S.cipher.Correct)
    (Xa Xb x : ZMod P.q) (m : S.M)
    (hden : 1 + Xa * (S.keyedHash (S.deriveKeys (P.zmodPow (elGamalPubKey P Xb) x)).2 m :
      ZMod P.q) ≠ 0)
    {ct : Signcryptext P S.CT}
    (hct : ct ∈ (ProbComp.eval (scs2SigncryptWith S Xa (elGamalPubKey P Xb) x m)).support) :
    scs2Unsigncrypt S (elGamalPubKey P Xa) Xb ct = some m := by
  simp only [scs2SigncryptWith, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hct
  rcases hct with ⟨c, hc, rfl⟩
  simp only [scs2Unsigncrypt]
  rw [scs2_key_agreement P Xa Xb x _ hden]
  have hdec := hC (S.deriveKeys (P.zmodPow (elGamalPubKey P Xb) x)).1 m c hc
  rw [hdec]
  simp only [↓reduceIte]

/-- Zero-denominator obstruction for SDSS1 (`paper.md:115, 206`): for every sender secret `Xa`,
there exists a natural digest `r` such that `r + Xa = 0` in `ZMod q`, so modular division by
`r + Xa` modulo `q` is undefined. -/
theorem scs1_zero_denominator_exists (P : ModularSubgroup) (Xa : ZMod P.q) :
    ∃ r : ℕ, (r : ZMod P.q) + Xa = 0 := by
  have : NeZero P.q := P.neZero_q
  refine ⟨(-Xa).val, ?_⟩
  rw [ZMod.natCast_zmod_val, neg_add_cancel]

/-- Zero-denominator obstruction for SDSS2 (`paper.md:116, 206`): for every nonzero sender secret
`Xa`, there exists a natural digest `r` such that `1 + Xa · r = 0` in `ZMod q`, so modular
division by `1 + Xa · r` modulo `q` is undefined. -/
theorem scs2_zero_denominator_exists (P : ModularSubgroup) {Xa : ZMod P.q} (hXa : Xa ≠ 0) :
    ∃ r : ℕ, 1 + Xa * (r : ZMod P.q) = 0 := by
  have : Fact P.q.Prime := ⟨P.prime_q⟩
  refine ⟨(-(Xa⁻¹)).val, ?_⟩
  rw [ZMod.natCast_zmod_val, mul_neg, mul_inv_cancel₀ hXa, add_neg_cancel]

/-- Deterministic sender-key recovery algorithm for SCS1: given `Xa` and `ct = (r, s, c)`, recovers
the ephemeral nonce `x = s · (r + Xa) mod q`, recomputes `K = Yb ^ x`, and decrypts `c`. -/
def scs1InsiderDecrypt (S : SigncryptionSuite P) (Yb : (ZMod P.p)ˣ) (Xa : ZMod P.q)
    (ct : Signcryptext P S.CT) : Option S.M :=
  let x := ct.s * ((ct.r : ZMod P.q) + Xa)
  let (k₁, _) := S.deriveKeys (P.zmodPow Yb x)
  S.cipher.decrypt k₁ ct.c

/-- Deterministic sender-key recovery algorithm for SCS2: given `Xa` and `ct = (r, s, c)`, recovers
the ephemeral nonce `x = s · (1 + Xa · r) mod q`, recomputes `K = Yb ^ x`, and decrypts `c`. -/
def scs2InsiderDecrypt (S : SigncryptionSuite P) (Yb : (ZMod P.p)ˣ) (Xa : ZMod P.q)
    (ct : Signcryptext P S.CT) : Option S.M :=
  let x := ct.s * (1 + Xa * (ct.r : ZMod P.q))
  let (k₁, _) := S.deriveKeys (P.zmodPow Yb x)
  S.cipher.decrypt k₁ ct.c

/-- SCS1 does not provide insider confidentiality under sender-key disclosure: knowing `Xa`
deterministically recovers `some m` whenever `r + Xa ≠ 0 (mod q)`. -/
theorem scs1_insider_decrypt_signcrypt (S : SigncryptionSuite P) (hC : S.cipher.Correct)
    (Xa : ZMod P.q) (Yb : (ZMod P.p)ˣ) (x : ZMod P.q) (m : S.M)
    (hden : (S.keyedHash (S.deriveKeys (P.zmodPow Yb x)).2 m : ZMod P.q) + Xa ≠ 0)
    {ct : Signcryptext P S.CT}
    (hct : ct ∈ (ProbComp.eval (scs1SigncryptWith S Xa Yb x m)).support) :
    scs1InsiderDecrypt S Yb Xa ct = some m := by
  have : Fact P.q.Prime := ⟨P.prime_q⟩
  simp only [scs1SigncryptWith, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hct
  rcases hct with ⟨c, hc, rfl⟩
  simp only [scs1InsiderDecrypt, mul_assoc, inv_mul_cancel₀ hden, mul_one]
  exact hC (S.deriveKeys (P.zmodPow Yb x)).1 m c hc

/-- SCS2 does not provide insider confidentiality under sender-key disclosure: knowing `Xa`
deterministically recovers `some m` whenever `1 + Xa · r ≠ 0 (mod q)`. -/
theorem scs2_insider_decrypt_signcrypt (S : SigncryptionSuite P) (hC : S.cipher.Correct)
    (Xa : ZMod P.q) (Yb : (ZMod P.p)ˣ) (x : ZMod P.q) (m : S.M)
    (hden : 1 + Xa * (S.keyedHash (S.deriveKeys (P.zmodPow Yb x)).2 m : ZMod P.q) ≠ 0)
    {ct : Signcryptext P S.CT}
    (hct : ct ∈ (ProbComp.eval (scs2SigncryptWith S Xa Yb x m)).support) :
    scs2InsiderDecrypt S Yb Xa ct = some m := by
  have : Fact P.q.Prime := ⟨P.prime_q⟩
  simp only [scs2SigncryptWith, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hct
  rcases hct with ⟨c, hc, rfl⟩
  simp only [scs2InsiderDecrypt, mul_assoc, inv_mul_cancel₀ hden, mul_one]
  exact hC (S.deriveKeys (P.zmodPow Yb x)).1 m c hc

end ElGamal

end Papers.arxiv_1202_1663
