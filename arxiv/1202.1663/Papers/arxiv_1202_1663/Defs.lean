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

public import CslibFrontier.Crypto.Computational.Encryption.Cipher
public import CslibFrontier.Crypto.Computational.Encryption.Scheme
public import CslibFrontier.Languages.Probabilistic.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Core Definitions for Signcryption Based on Schnorr Digital Signature

This module defines the shared mathematical and cryptographic interfaces for the formalization of
Laura Savu, *"Signcryption scheme based on schnorr digital signature"* (`arXiv:1202.1663`).

## Main definitions

- `Papers.arxiv_1202_1663.PublicKeyEncryption` and `Papers.arxiv_1202_1663.SymmetricCipher`:
  transparent abbreviations for upstream `Cslib.Crypto.PKE` and `Cslib.Crypto.Cipher`, matching
  the public-key encryption interface (`paper.md:74-80`) and symmetric private-key cipher
  `(E, D)` (`paper.md:98, 174`).
- `Papers.arxiv_1202_1663.Signcryption`: the five-algorithm signcryption abstraction
  (`Setup` / `KeyGenS` / `KeyGenR` / `Signcrypt` / `Unsigncrypt`, `paper.md:62-71`) together with
  `Signcryption.Correct` and `Signcryption.CorrectOn`.
- `Papers.arxiv_1202_1663.ModularSubgroup`: modular prime-order subgroup parameters
  `(p, q, g)` where `p` and `q` are primes, `q ∣ p - 1`, and `g ∈ (ZMod p)ˣ` has exact order `q`
  (`paper.md:92-95, 168-171`), with canonical `ZMod q`-exponentiation `ModularSubgroup.zmodPow`.
- `Papers.arxiv_1202_1663.SigncryptionSuite`: hash, key-splitting, keyed-hash, and symmetric
  cipher components (`paper.md:96-98, 172-174`).
- `Papers.arxiv_1202_1663.Signcryptext`: the `(r, s, c)` ciphertext triple produced by ElGamal
  and Schnorr signcryption (`paper.md:118, 195`).
-/

public section

namespace Papers.arxiv_1202_1663

open Cslib

/-! ### Upstream Cryptographic Primitives (Section 1, `paper.md:74-80, 98, 174`) -/

/-- Public-key encryption scheme `(EncKeyGen, Encrypt, Decrypt)` (`paper.md:74-80`), reusing the
canonical `Cslib.Crypto.PKE` structure. -/
abbrev PublicKeyEncryption := Cslib.Crypto.PKE

/-- Correctness of a public-key encryption scheme (`paper.md:80`). -/
abbrev PublicKeyEncryption.Correct {PK SK M C : Type}
    (E : PublicKeyEncryption PK SK M C) : Prop :=
  Cslib.Crypto.PKE.Correct E

/-- Symmetric private-key cipher `(E, D)` (`paper.md:98, 174`), reusing the canonical
`Cslib.Crypto.Cipher` structure. -/
abbrev SymmetricCipher := Cslib.Crypto.Cipher

/-- Correctness of a symmetric private-key cipher (`paper.md:98, 174`). -/
abbrev SymmetricCipher.Correct {K M C : Type} (E : SymmetricCipher K M C) : Prop :=
  Cslib.Crypto.Cipher.Correct E

/-! ### Signcryption Scheme Interface (Section 1, `paper.md:62-71`) -/

/-- A signcryption scheme for fixed common parameters, consisting of probabilistic sender and
receiver key generation, probabilistic signcryption, and deterministic unsigncryption that returns
`none` on rejection (`paper.md:62-71`). -/
@[ext] structure Signcryption (PKS SKS PKR SKR M C : Type) where
  /-- Sender key generation returning `(pkS, skS)` (`paper.md:66`). -/
  keyGenS : ProbComp (PKS × SKS)
  /-- Receiver key generation returning `(pkR, skR)` (`paper.md:67`). -/
  keyGenR : ProbComp (PKR × SKR)
  /-- Probabilistic signcryption taking `(skS, pkR, m)` and outputting a signcryptext
  (`paper.md:68`). -/
  signcrypt : SKS → PKR → M → ProbComp C
  /-- Deterministic unsigncryption taking `(pkS, skR, c)` and returning `some m` or rejection
  `none` (`paper.md:69`). -/
  unsigncrypt : PKS → SKR → C → Option M

namespace Signcryption

variable {PKS SKS PKR SKR M C : Type}

/-- A signcryption scheme is correct when unsigncryption recovers every honestly signcrypted
message for every supported sender and receiver key pair. -/
def Correct (S : Signcryption PKS SKS PKR SKR M C) : Prop :=
  ∀ ks ∈ (ProbComp.eval S.keyGenS).support,
    ∀ kr ∈ (ProbComp.eval S.keyGenR).support,
      ∀ m, ∀ c ∈ (ProbComp.eval (S.signcrypt ks.2 kr.1 m)).support,
        S.unsigncrypt ks.1 kr.2 c = some m

/-- Correctness restricted to an admissible message predicate. -/
def CorrectOn (S : Signcryption PKS SKS PKR SKR M C) (admissible : M → Prop) : Prop :=
  ∀ ks ∈ (ProbComp.eval S.keyGenS).support,
    ∀ kr ∈ (ProbComp.eval S.keyGenR).support,
      ∀ m, admissible m → ∀ c ∈ (ProbComp.eval (S.signcrypt ks.2 kr.1 m)).support,
        S.unsigncrypt ks.1 kr.2 c = some m

/-- Characterization of `Signcryption.Correct` in terms of `ProbComp.eval` supports. -/
theorem correct_iff (S : Signcryption PKS SKS PKR SKR M C) :
    S.Correct ↔
      ∀ ks ∈ (ProbComp.eval S.keyGenS).support,
        ∀ kr ∈ (ProbComp.eval S.keyGenR).support,
          ∀ m, ∀ c ∈ (ProbComp.eval (S.signcrypt ks.2 kr.1 m)).support,
            S.unsigncrypt ks.1 kr.2 c = some m :=
  Iff.rfl

/-- Applying correctness to a supported sender key pair, receiver key pair, and signcryptext
recovers the encrypted message. -/
theorem Correct.unsigncrypt_eq {S : Signcryption PKS SKS PKR SKR M C} (h : S.Correct)
    {ks : PKS × SKS} (hks : ks ∈ (ProbComp.eval S.keyGenS).support)
    {kr : PKR × SKR} (hkr : kr ∈ (ProbComp.eval S.keyGenR).support)
    {m : M} {c : C} (hc : c ∈ (ProbComp.eval (S.signcrypt ks.2 kr.1 m)).support) :
    S.unsigncrypt ks.1 kr.2 c = some m :=
  h ks hks kr hkr m c hc

/-- Full correctness implies correctness on any admissible message predicate. -/
theorem Correct.correctOn {S : Signcryption PKS SKS PKR SKR M C} (h : S.Correct)
    (admissible : M → Prop) : S.CorrectOn admissible :=
  fun ks hks kr hkr m _ c hc => h ks hks kr hkr m c hc

/-- Correctness on all messages coincides with `CorrectOn (fun _ ↦ True)`. -/
theorem correctOn_true_iff (S : Signcryption PKS SKS PKR SKR M C) :
    S.CorrectOn (fun _ ↦ True) ↔ S.Correct :=
  ⟨fun h ks hks kr hkr m c hc => h ks hks kr hkr m trivial c hc,
    fun h => h.correctOn _⟩

end Signcryption

/-! ### Prime-Order Modular Subgroup Parameters (Sections 2–3, `paper.md:92-95, 168-171`) -/

/-- Prime-order modular subgroup parameters `(p, q, g)` for ElGamal and Schnorr signcryption
(`paper.md:92-95, 168-171`): `p` and `q` are prime, `q ∣ p - 1`, and `g ∈ (ZMod p)ˣ` has exact
multiplicative order `q`. -/
@[ext] structure ModularSubgroup where
  /-- Prime modulus `p`. -/
  p : ℕ
  /-- Prime subgroup order `q`. -/
  q : ℕ
  /-- Primality of `p`. -/
  prime_p : p.Prime
  /-- Primality of `q`. -/
  prime_q : q.Prime
  /-- Divisibility `q ∣ p - 1`. -/
  dvd_pred : q ∣ p - 1
  /-- Generator `g ∈ (ZMod p)ˣ` of the order-`q` subgroup. -/
  g : (ZMod p)ˣ
  /-- Exact multiplicative order of `g` modulo `p`. -/
  orderOf_g : orderOf g = q

namespace ModularSubgroup

variable (P : ModularSubgroup)

/-- `p > 0`. -/
theorem p_pos : 0 < P.p := P.prime_p.pos

/-- `q > 0`. -/
theorem q_pos : 0 < P.q := P.prime_q.pos

/-- `1 < p`. -/
theorem one_lt_p : 1 < P.p := P.prime_p.one_lt

/-- `1 < q`. -/
theorem one_lt_q : 1 < P.q := P.prime_q.one_lt

/-- `NeZero P.p`. -/
theorem neZero_p : NeZero P.p := ⟨P.prime_p.ne_zero⟩

/-- `NeZero P.q`. -/
theorem neZero_q : NeZero P.q := ⟨P.prime_q.ne_zero⟩

/-- The generator satisfies `g ^ q = 1` in `(ZMod p)ˣ`. -/
theorem g_pow_q : P.g ^ P.q = 1 := by
  rw [← P.orderOf_g]
  exact pow_orderOf_eq_one P.g

/-- The generator is nontrivial (`g ≠ 1`) since its order `q` is prime. -/
theorem g_ne_one : P.g ≠ 1 := by
  intro h
  have h1 : P.q = 1 := by
    rw [← P.orderOf_g, h, orderOf_one]
  exact P.prime_q.ne_one h1

/-- The inverse of the generator is also nontrivial. -/
theorem g_inv_ne_one : P.g⁻¹ ≠ 1 := by
  intro h
  exact P.g_ne_one (inv_eq_one.mp h)

/-- Canonical `ZMod q`-exponentiation `u ^ a.val` in `(ZMod p)ˣ`. For elements `u` satisfying
`u ^ q = 1`, this depends only on `a` modulo `q` and obeys the full exponential laws. -/
def zmodPow (u : (ZMod P.p)ˣ) (a : ZMod P.q) : (ZMod P.p)ˣ :=
  u ^ a.val

/-- Expresses `zmodPow` as natural-number exponentiation by the canonical residue `a.val`. -/
theorem zmodPow_eq_pow_val (u : (ZMod P.p)ˣ) (a : ZMod P.q) : P.zmodPow u a = u ^ a.val := by
  rfl

/-- Raising to the exponent `0 : ZMod q` yields `1`. -/
@[simp] theorem zmodPow_zero (u : (ZMod P.p)ˣ) : P.zmodPow u 0 = 1 := by
  simp only [zmodPow, ZMod.val_zero, pow_zero]

/-- Raising to the exponent `1 : ZMod q` yields `u`. -/
@[simp] theorem zmodPow_one (u : (ZMod P.p)ˣ) : P.zmodPow u 1 = u := by
  have : Fact (1 < P.q) := ⟨P.one_lt_q⟩
  simp only [zmodPow, ZMod.val_one, pow_one]

/-- Natural-number powers agree with `zmodPow` for every `q`-torsion unit `u`. -/
theorem zmodPow_natCast {u : (ZMod P.p)ˣ} (hu : u ^ P.q = 1) (n : ℕ) :
    P.zmodPow u (n : ZMod P.q) = u ^ n := by
  have : NeZero P.q := P.neZero_q
  rw [zmodPow, ZMod.val_natCast]
  have hdiv := Nat.mod_add_div n P.q
  conv_rhs => rw [← hdiv, pow_add, pow_mul, hu, one_pow, mul_one]

/-- `zmodPow` converts addition in `ZMod q` into multiplication in `(ZMod p)ˣ`. -/
theorem zmodPow_add {u : (ZMod P.p)ˣ} (hu : u ^ P.q = 1) (a b : ZMod P.q) :
    P.zmodPow u (a + b) = P.zmodPow u a * P.zmodPow u b := by
  have : NeZero P.q := P.neZero_q
  calc
    P.zmodPow u (a + b)
        = P.zmodPow u ((a.val + b.val : ℕ) : ZMod P.q) := by
          simp only [Nat.cast_add, ZMod.natCast_zmod_val]
    _ = u ^ (a.val + b.val) := P.zmodPow_natCast hu (a.val + b.val)
    _ = u ^ a.val * u ^ b.val := pow_add u a.val b.val
    _ = P.zmodPow u a * P.zmodPow u b := rfl

/-- `zmodPow` converts negation in `ZMod q` into inversion in `(ZMod p)ˣ`. -/
theorem zmodPow_neg {u : (ZMod P.p)ˣ} (hu : u ^ P.q = 1) (a : ZMod P.q) :
    P.zmodPow u (-a) = (P.zmodPow u a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← P.zmodPow_add hu, neg_add_cancel, P.zmodPow_zero]

/-- `zmodPow` agrees with negative integer exponentiation `u ^ (-(a.val : ℤ))`. -/
theorem zmodPow_neg_eq_zpow {u : (ZMod P.p)ˣ} (hu : u ^ P.q = 1) (a : ZMod P.q) :
    P.zmodPow u (-a) = u ^ (-(a.val : ℤ)) := by
  rw [P.zmodPow_neg hu, zpow_neg, zpow_natCast, zmodPow]

/-- `zmodPow` converts subtraction in `ZMod q` into division in `(ZMod p)ˣ`. -/
theorem zmodPow_sub {u : (ZMod P.p)ˣ} (hu : u ^ P.q = 1) (a b : ZMod P.q) :
    P.zmodPow u (a - b) = P.zmodPow u a * (P.zmodPow u b)⁻¹ := by
  rw [sub_eq_add_neg, P.zmodPow_add hu, P.zmodPow_neg hu]

/-- `zmodPow` is preserved under raising to the `q`-th power. -/
theorem zmodPow_pow_q {u : (ZMod P.p)ˣ} (hu : u ^ P.q = 1) (a : ZMod P.q) :
    (P.zmodPow u a) ^ P.q = 1 := by
  rw [zmodPow, ← pow_mul, mul_comm, pow_mul, hu, one_pow]

/-- `zmodPow` converts multiplication in `ZMod q` into iterated exponentiation. -/
theorem zmodPow_mul {u : (ZMod P.p)ˣ} (hu : u ^ P.q = 1) (a b : ZMod P.q) :
    P.zmodPow u (a * b) = P.zmodPow (P.zmodPow u a) b := by
  have : NeZero P.q := P.neZero_q
  calc
    P.zmodPow u (a * b)
        = P.zmodPow u ((a.val * b.val : ℕ) : ZMod P.q) := by
          simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
    _ = u ^ (a.val * b.val) := P.zmodPow_natCast hu (a.val * b.val)
    _ = (u ^ a.val) ^ b.val := pow_mul u a.val b.val
    _ = P.zmodPow (P.zmodPow u a) b := rfl

/-- Iterated `zmodPow` commutes in its exponents for every `q`-torsion unit `u`. -/
theorem zmodPow_comm {u : (ZMod P.p)ˣ} (hu : u ^ P.q = 1) (a b : ZMod P.q) :
    P.zmodPow (P.zmodPow u a) b = P.zmodPow (P.zmodPow u b) a := by
  rw [← P.zmodPow_mul hu, mul_comm, P.zmodPow_mul hu]

/-- `zmodPow` distributes over products of units. -/
theorem zmodPow_mul_base (u v : (ZMod P.p)ˣ) (a : ZMod P.q) :
    P.zmodPow (u * v) a = P.zmodPow u a * P.zmodPow v a := by
  simp only [zmodPow, mul_pow]

/-- `zmodPow` commutes with inversion of the base. -/
theorem zmodPow_inv_base (u : (ZMod P.p)ˣ) (a : ZMod P.q) :
    P.zmodPow u⁻¹ a = (P.zmodPow u a)⁻¹ := by
  simp only [zmodPow, inv_pow]

/-- Every power `P.zmodPow P.g a` is `q`-torsion. -/
theorem g_zmodPow_pow_q (a : ZMod P.q) : (P.zmodPow P.g a) ^ P.q = 1 :=
  P.zmodPow_pow_q P.g_pow_q a

/-- Products of `q`-torsion units are `q`-torsion. -/
theorem mul_pow_q {u v : (ZMod P.p)ˣ} (hu : u ^ P.q = 1) (hv : v ^ P.q = 1) :
    (u * v) ^ P.q = 1 := by
  rw [mul_pow, hu, hv, mul_one]

/-- Inverses of `q`-torsion units are `q`-torsion. -/
theorem inv_pow_q {u : (ZMod P.p)ˣ} (hu : u ^ P.q = 1) : (u⁻¹) ^ P.q = 1 := by
  rw [inv_pow, hu, inv_one]

/-- Discrete logarithm uniqueness in the prime-order subgroup: `a ↦ g ^ a` is injective on
`ZMod q`. -/
theorem g_zmodPow_injective : Function.Injective (P.zmodPow P.g) := by
  intro a b hab
  have : NeZero P.q := P.neZero_q
  have h1 : P.g ^ (a - b).val = 1 := by
    change P.zmodPow P.g (a - b) = 1
    rw [P.zmodPow_sub P.g_pow_q, hab, mul_inv_cancel]
  have hdvd : P.q ∣ (a - b).val := by
    have hord : orderOf P.g ∣ (a - b).val := orderOf_dvd_of_pow_eq_one h1
    rwa [P.orderOf_g] at hord
  have hlt : (a - b).val < P.q := ZMod.val_lt (a - b)
  have hval : (a - b).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  have hsub : a - b = 0 := by
    rw [← ZMod.natCast_zmod_val (a - b), hval, Nat.cast_zero]
  exact sub_eq_zero.mp hsub

/-- `g ^ a = 1` in `(ZMod p)ˣ` iff `a = 0` in `ZMod q`. -/
theorem g_zmodPow_eq_one_iff (a : ZMod P.q) : P.zmodPow P.g a = 1 ↔ a = 0 := by
  constructor
  · intro h
    apply P.g_zmodPow_injective
    rwa [P.zmodPow_zero]
  · rintro rfl
    exact P.zmodPow_zero P.g

/-- Any nonzero exponent `a : ZMod q` produces a non-identity element `g ^ a ≠ 1`. -/
theorem g_zmodPow_ne_one {a : ZMod P.q} (ha : a ≠ 0) : P.zmodPow P.g a ≠ 1 :=
  fun h => ha ((P.g_zmodPow_eq_one_iff a).mp h)

/-- Every element in the cyclic subgroup generated by `g` has `q`-th power `1`. -/
theorem pow_q_eq_one_of_mem_zpowers {u : (ZMod P.p)ˣ} (hu : u ∈ Subgroup.zpowers P.g) :
    u ^ P.q = 1 := by
  rcases Subgroup.mem_zpowers_iff.mp hu with ⟨k, rfl⟩
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, P.g_pow_q, one_zpow]

/-- Every element `P.zmodPow P.g a` lies in `Subgroup.zpowers P.g`. -/
theorem g_zmodPow_mem_zpowers (a : ZMod P.q) : P.zmodPow P.g a ∈ Subgroup.zpowers P.g := by
  refine Subgroup.mem_zpowers_iff.mpr ⟨(a.val : ℤ), ?_⟩
  rw [zpow_natCast, zmodPow]

/-- Nonzero elements of `ZMod q` form a nonempty finite type (modeling uniform draws from
`[1, ..., q - 1]`). -/
theorem nonempty_zmod_units : Nonempty (ZMod P.q)ˣ := ⟨1⟩

/-- Uniform random draw of a secret exponent from `{1, ..., q - 1} ⊆ ZMod q`
(`paper.md:103, 107, 178, 182`). -/
def sampleSecret : ProbComp (ZMod P.q) :=
  (fun i : Fin (P.q - 2 + 1) ↦ ((i.val + 1 : ℕ) : ZMod P.q)) <$> ProbComp.unifFin (P.q - 2)

/-- The support of `sampleSecret` is precisely the set of nonzero elements of `ZMod q`. -/
theorem mem_support_sampleSecret_iff (x : ZMod P.q) :
    x ∈ (ProbComp.eval P.sampleSecret).support ↔ x ≠ 0 := by
  have : NeZero P.q := P.neZero_q
  have h2 : 2 ≤ P.q := P.prime_q.two_le
  rw [sampleSecret, ProbComp.eval_map, ProbComp.eval_unifFin, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨i, -, rfl⟩
    intro h0
    have hlt : i.val + 1 < P.q := by omega
    have hval : ((i.val + 1 : ℕ) : ZMod P.q).val = i.val + 1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [h0, ZMod.val_zero] at hval
    omega
  · intro hx
    have hpos : 0 < x.val := by
      by_contra h0
      have hv : x.val = 0 := by omega
      apply hx
      rw [← ZMod.natCast_zmod_val x, hv, Nat.cast_zero]
    have hlt : x.val < P.q := ZMod.val_lt x
    refine ⟨⟨x.val - 1, by omega⟩, by simp, ?_⟩
    have hadd : x.val - 1 + 1 = x.val := by omega
    rw [hadd, ZMod.natCast_zmod_val]

/-- Every secret sampled by `sampleSecret` is nonzero in `ZMod q`. -/
theorem ne_zero_of_mem_support_sampleSecret {x : ZMod P.q}
    (hx : x ∈ (ProbComp.eval P.sampleSecret).support) : x ≠ 0 :=
  (P.mem_support_sampleSecret_iff x).mp hx

end ModularSubgroup

/-! ### Cryptographic Building Blocks & Signcryptext (Sections 2–3, `paper.md:96-98, 172-174`) -/

/-- Cryptographic building blocks shared by ElGamal and Schnorr signcryption
(`paper.md:96-98, 172-174`): a one-way hash `hash`, a key-splitting map `split`, a keyed hash
`keyedHash` (converted to a natural number as in Section 4, `paper.md:255-266`), and a symmetric
private-key cipher `cipher`. -/
structure SigncryptionSuite (P : ModularSubgroup) where
  /-- Digest type produced by `hash`. -/
  Digest : Type
  /-- Symmetric encryption key type `k₁`. -/
  K₁ : Type
  /-- Keyed-hash key type `k₂`. -/
  K₂ : Type
  /-- Message type `M`. -/
  M : Type
  /-- Symmetric ciphertext type `CT`. -/
  CT : Type
  /-- One-way hash function applied to the shared group element (`paper.md:96, 172`). -/
  hash : (ZMod P.p)ˣ → Digest
  /-- Key-splitting function splitting `hash(K)` into `(k₁, k₂)` (`paper.md:113, 191`). -/
  split : Digest → K₁ × K₂
  /-- Keyed one-way hash function `KH_{k₂}(m)` mapped to `ℕ` (`paper.md:97, 173, 255-266`). -/
  keyedHash : K₂ → M → ℕ
  /-- Underlying symmetric private-key cipher `(E, D)` (`paper.md:98, 174`). -/
  cipher : SymmetricCipher K₁ M CT

namespace SigncryptionSuite

/-- Derived symmetric key pair `(k₁, k₂) = split (hash K)` from a shared group element `K`. -/
def deriveKeys {P : ModularSubgroup} (S : SigncryptionSuite P) (K : (ZMod P.p)ˣ) :
    S.K₁ × S.K₂ :=
  S.split (S.hash K)

/-- Unfolding characterization of `deriveKeys` in terms of `split` and `hash`. -/
theorem deriveKeys_eq {P : ModularSubgroup} (S : SigncryptionSuite P) (K : (ZMod P.p)ˣ) :
    S.deriveKeys K = S.split (S.hash K) := by
  rfl

end SigncryptionSuite

/-- A signcryptext triple `(r, s, c)` produced by ElGamal or Schnorr signcryption
(`paper.md:118, 195`). -/
@[ext] structure Signcryptext (P : ModularSubgroup) (CT : Type) where
  /-- Keyed-hash authentication tag `r = KH_{k₂}(m)`. -/
  r : ℕ
  /-- Signature scalar `s ∈ ZMod q`. -/
  s : ZMod P.q
  /-- Symmetric ciphertext `c = E_{k₁}(m)`. -/
  c : CT

/-- Computable decidable equality on `Signcryptext P CT`. -/
instance Signcryptext.instDecidableEq {P : ModularSubgroup} {CT : Type} [DecidableEq CT] :
    DecidableEq (Signcryptext P CT) :=
  fun a b ↦
    if hr : a.r = b.r then
      if hs : a.s = b.s then
        if hc : a.c = b.c then isTrue (Signcryptext.ext hr hs hc)
        else isFalse (fun h ↦ hc (congrArg Signcryptext.c h))
      else isFalse (fun h ↦ hs (congrArg Signcryptext.s h))
    else isFalse (fun h ↦ hr (congrArg Signcryptext.r h))

end Papers.arxiv_1202_1663
