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

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamir
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
public import Mathlib.Algebra.Module.ZMod
public import Papers.arxiv_1202_1663.Defs
import CslibFrontier.Probability.Uniform
import Mathlib.Algebra.Field.ZMod

/-!
# Schnorr Digital Signature Scheme and Upstream Sigma-Protocol Bridge

This module formalizes the Schnorr digital signature algorithm and its demonstration of correctness
from Section 3 of Laura Savu, *"Signcryption scheme based on schnorr digital signature"*
(`arXiv:1202.1663`, `paper.md:129-163`), and connects the order-`q` subgroup of `(ZMod p)ˣ` directly
to the upstream `Cslib.Crypto.Protocols.SigmaProtocol.schnorr` and
`Cslib.Crypto.Protocols.SigmaProtocol.fiatShamir` formalizations.

## Main definitions

- `Papers.arxiv_1202_1663.schnorrSigPubKey`: public verification key `y = g ^ x` (`paper.md:138`).
- `Papers.arxiv_1202_1663.schnorrSign`: Schnorr signing `(s, e)` with `r = g ^ k`,
  `e = H(M, r)`, `s = k - x · e` (`paper.md:141-149`).
- `Papers.arxiv_1202_1663.schnorrVerifyCommitment`, `Papers.arxiv_1202_1663.schnorrVerify`:
  verifier commitment `r_v = g ^ s · y ^ e` and check `H(M, r_v) = e` (`paper.md:150-155`).
- `Papers.arxiv_1202_1663.SubgroupAdditive`: additive `ZMod q`-module carrier of the order-`q`
  subgroup `⟨g⟩ ≤ (ZMod p)ˣ`, instantiating `Cslib.Crypto.Protocols.SigmaProtocol.schnorr`.

## Main results

- `Papers.arxiv_1202_1663.schnorrSig_commitment_recovery`,
  `Papers.arxiv_1202_1663.schnorrSig_correct`: exact demonstration of correctness
  `r_v = g ^ s · y ^ e = g ^ k = r` and `e_v = e` (`paper.md:157-161`).
- `Papers.arxiv_1202_1663.schnorrSig_special_soundness`: discrete-logarithm key extraction from
  two accepting signatures sharing the same commitment with distinct challenges.
- `Papers.arxiv_1202_1663.schnorrSigma_complete`,
  `Papers.arxiv_1202_1663.schnorrSigma_specialSoundness`,
  `Papers.arxiv_1202_1663.schnorrSigma_specialHVZK`,
  `Papers.arxiv_1202_1663.schnorrFiatShamir_correct`,
  `Papers.arxiv_1202_1663.schnorrFiatShamir_eufCma_bound`: direct instantiations of upstream
  `CslibFrontier` completeness, special soundness, special HVZK, Fiat–Shamir correctness, and
  random-oracle EUF-CMA reduction (`paper.md:131`).
-/

public section

namespace Papers.arxiv_1202_1663

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols
  Cslib.Crypto.Protocols.SigmaProtocol

section MultiplicativeSchnorr

variable {P : ModularSubgroup} {M : Type}

/-- Schnorr digital signature public verification key `y = g ^ x mod p` (`paper.md:138`). -/
def schnorrSigPubKey (P : ModularSubgroup) (x : ZMod P.q) : (ZMod P.p)ˣ :=
  P.zmodPow P.g x

/-- Schnorr digital signature generation with explicit nonce `k : ZMod q` (`paper.md:141-149`):
computes `r = g ^ k`, `e = H(m, r)`, and `s = k - x · e`, returning `(s, e)`. -/
def schnorrSign (P : ModularSubgroup) (H : M → (ZMod P.p)ˣ → ZMod P.q)
    (x k : ZMod P.q) (m : M) : ZMod P.q × ZMod P.q :=
  let r := P.zmodPow P.g k
  let e := H m r
  (k - x * e, e)

/-- Schnorr verification commitment `r_v = g ^ s · y ^ e` (`paper.md:152`). -/
def schnorrVerifyCommitment (P : ModularSubgroup) (y : (ZMod P.p)ˣ)
    (s e : ZMod P.q) : (ZMod P.p)ˣ :=
  P.zmodPow P.g s * P.zmodPow y e

/-- Schnorr signature verification predicate: `H(m, g ^ s · y ^ e) = e` (`paper.md:154-155`). -/
def schnorrVerify (P : ModularSubgroup) (H : M → (ZMod P.p)ˣ → ZMod P.q)
    (y : (ZMod P.p)ˣ) (m : M) (sig : ZMod P.q × ZMod P.q) : Prop :=
  H m (schnorrVerifyCommitment P y sig.1 sig.2) = sig.2

/-- Core algebraic identity of Schnorr verification (`paper.md:160`):
`g ^ (k - x · e) · (g ^ x) ^ e = g ^ k`. -/
theorem schnorrSig_commitment_recovery (P : ModularSubgroup) (x k e : ZMod P.q) :
    schnorrVerifyCommitment P (schnorrSigPubKey P x) (k - x * e) e = P.zmodPow P.g k := by
  rw [schnorrVerifyCommitment, schnorrSigPubKey, ← P.zmodPow_mul P.g_pow_q,
    ← P.zmodPow_add P.g_pow_q, sub_add_cancel]

/-- Demonstration of correctness of the Schnorr digital signature scheme (`paper.md:157-161`):
every signature `(s, e)` produced by `schnorrSign` under `x` verifies under `y = g ^ x`. -/
theorem schnorrSig_correct (P : ModularSubgroup) (H : M → (ZMod P.p)ˣ → ZMod P.q)
    (x k : ZMod P.q) (m : M) :
    schnorrVerify P H (schnorrSigPubKey P x) m (schnorrSign P H x k m) := by
  simp only [schnorrVerify, schnorrSign, schnorrSig_commitment_recovery]

/-- Special soundness / discrete-logarithm key extraction for multiplicative Schnorr signatures:
two transcripts `(s₁, e₁)` and `(s₂, e₂)` with the same verification commitment
`g ^ s₁ · y ^ e₁ = g ^ s₂ · y ^ e₂` and `e₁ ≠ e₂` determine `x = (s₁ - s₂) · (e₂ - e₁)⁻¹`. -/
theorem schnorrSig_special_soundness (P : ModularSubgroup) (x s₁ e₁ s₂ e₂ : ZMod P.q)
    (hne : e₁ ≠ e₂)
    (hcomm : schnorrVerifyCommitment P (schnorrSigPubKey P x) s₁ e₁ =
      schnorrVerifyCommitment P (schnorrSigPubKey P x) s₂ e₂) :
    x = (s₁ - s₂) * (e₂ - e₁)⁻¹ := by
  have : Fact P.q.Prime := ⟨P.prime_q⟩
  have heq : P.zmodPow P.g (s₁ + x * e₁) = P.zmodPow P.g (s₂ + x * e₂) := by
    simpa only [schnorrVerifyCommitment, schnorrSigPubKey, ← P.zmodPow_mul P.g_pow_q,
      ← P.zmodPow_add P.g_pow_q] using hcomm
  have hlin : s₁ + x * e₁ = s₂ + x * e₂ := P.g_zmodPow_injective heq
  have hdiff : x * (e₂ - e₁) = s₁ - s₂ := by
    linear_combination -hlin
  have hsub_ne : e₂ - e₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  calc
    x = x * ((e₂ - e₁) * (e₂ - e₁)⁻¹) := by rw [mul_inv_cancel₀ hsub_ne, mul_one]
    _ = (x * (e₂ - e₁)) * (e₂ - e₁)⁻¹ := by ring
    _ = (s₁ - s₂) * (e₂ - e₁)⁻¹ := by rw [hdiff]

end MultiplicativeSchnorr

/-! ### Additive `ZMod q`-Module Bridge to Upstream `CslibFrontier` Schnorr & Fiat–Shamir -/

/-- Elements of the order-`q` subgroup `⟨g⟩ ≤ (ZMod p)ˣ` packaged as an additive `ZMod q`-module
for direct instantiation of `Cslib.Crypto.Protocols.SigmaProtocol.schnorr`. -/
@[ext] structure SubgroupAdditive (P : ModularSubgroup) where
  /-- Underlying unit in `(ZMod p)ˣ`. -/
  val : (ZMod P.p)ˣ
  /-- Proof of membership in the cyclic subgroup generated by `P.g`. -/
  mem : val ∈ Subgroup.zpowers P.g

namespace SubgroupAdditive

variable (P : ModularSubgroup)

/-- Additive commutative group structure on `SubgroupAdditive P` induced by multiplication in
`(ZMod p)ˣ`. -/
instance instAddCommGroup : AddCommGroup (SubgroupAdditive P) where
  add a b := ⟨a.val * b.val, mul_mem a.mem b.mem⟩
  zero := ⟨1, one_mem _⟩
  neg a := ⟨a.val⁻¹, inv_mem a.mem⟩
  sub a b := ⟨a.val * b.val⁻¹, mul_mem a.mem (inv_mem b.mem)⟩
  nsmul n a := ⟨a.val ^ n, pow_mem a.mem n⟩
  zsmul z a := ⟨a.val ^ z, zpow_mem a.mem z⟩
  add_assoc a b c := SubgroupAdditive.ext (mul_assoc a.val b.val c.val)
  zero_add a := SubgroupAdditive.ext (one_mul a.val)
  add_zero a := SubgroupAdditive.ext (mul_one a.val)
  nsmul_zero a := SubgroupAdditive.ext (pow_zero a.val)
  nsmul_succ n a := SubgroupAdditive.ext (pow_succ a.val n)
  zsmul_zero' a := SubgroupAdditive.ext (zpow_zero a.val)
  zsmul_succ' n a := SubgroupAdditive.ext (by
    change a.val ^ (↑(n + 1) : ℤ) = a.val ^ (↑n : ℤ) * a.val
    rw [zpow_natCast, zpow_natCast, pow_succ])
  zsmul_neg' n a := SubgroupAdditive.ext (by
    change a.val ^ (Int.negSucc n) = (a.val ^ (↑(n + 1) : ℤ))⁻¹
    rw [zpow_negSucc, zpow_natCast])
  sub_eq_add_neg _ _ := rfl
  neg_add_cancel a := SubgroupAdditive.ext (inv_mul_cancel a.val)
  add_comm a b := SubgroupAdditive.ext (mul_comm a.val b.val)

/-- Decidable equality on `SubgroupAdditive P`, inherited from `(ZMod P.p)ˣ`. -/
instance instDecidableEq : DecidableEq (SubgroupAdditive P) :=
  fun a b =>
    if h : a.val = b.val then isTrue (SubgroupAdditive.ext h)
    else isFalse (fun hab => h (congrArg SubgroupAdditive.val hab))

/-- Every element of `SubgroupAdditive P` has additive order dividing `P.q`. -/
theorem nsmul_q_eq_zero (a : SubgroupAdditive P) : P.q • a = 0 :=
  SubgroupAdditive.ext (P.pow_q_eq_one_of_mem_zpowers a.mem)

/-- `ZMod P.q`-module structure on `SubgroupAdditive P` via `AddCommGroup.zmodModule`. -/
instance instModuleZMod : Module (ZMod P.q) (SubgroupAdditive P) :=
  AddCommGroup.zmodModule (nsmul_q_eq_zero P)

/-- The canonical generator `g` as an element of `SubgroupAdditive P`. -/
def gen : SubgroupAdditive P :=
  ⟨P.g, Subgroup.mem_zpowers P.g⟩

/-- `SubgroupAdditive P` is nonempty (inhabited by `0`). -/
instance instNonempty : Nonempty (SubgroupAdditive P) := ⟨0⟩

/-- Scalar multiplication `a • gen P` equals `P.zmodPow P.g a` on the underlying unit. -/
theorem smul_gen_val (a : ZMod P.q) : (a • gen P).val = P.zmodPow P.g a := by
  have : NeZero P.q := P.neZero_q
  rw [P.zmodPow_eq_pow_val]
  conv_lhs => rw [← ZMod.natCast_zmod_val a, Nat.cast_smul_eq_nsmul (ZMod P.q)]
  rfl

/-- Uniqueness of discrete logarithms in `SubgroupAdditive P`. -/
theorem smul_gen_injective : Function.Injective (fun a : ZMod P.q ↦ a • gen P) := by
  intro a b hab
  apply P.g_zmodPow_injective
  have hv : (a • gen P).val = (b • gen P).val := congrArg SubgroupAdditive.val hab
  rwa [smul_gen_val, smul_gen_val] at hv

end SubgroupAdditive

section UpstreamSchnorrBridge

variable (P : ModularSubgroup) [Fact P.q.Prime]

/-- Instantiation of upstream `Cslib.Crypto.Protocols.SigmaProtocol.schnorr` on the order-`q`
subgroup `SubgroupAdditive P` (`paper.md:131-163`). -/
noncomputable def schnorrSigma :
    SigmaProtocol (ZMod P.q) (SubgroupAdditive P) (SubgroupAdditive P) (ZMod P.q) (ZMod P.q) :=
  Cslib.Crypto.Protocols.SigmaProtocol.schnorr (Function.Embedding.refl (ZMod P.q))
    (SubgroupAdditive.gen P)

/-- Completeness of the Schnorr Sigma protocol on `SubgroupAdditive P`, directly referencing
upstream `Cslib.Crypto.Protocols.SigmaProtocol.schnorr_complete`. -/
theorem schnorrSigma_complete :
    (schnorrSigma P).Complete fun α u ↦ α • SubgroupAdditive.gen P = u :=
  Cslib.Crypto.Protocols.SigmaProtocol.schnorr_complete

/-- Special soundness of the Schnorr Sigma protocol on `SubgroupAdditive P`, directly referencing
upstream `Cslib.Crypto.Protocols.SigmaProtocol.schnorr_specialSoundness`. -/
theorem schnorrSigma_specialSoundness :
    (schnorrSigma P).SpecialSoundness (fun α u ↦ α • SubgroupAdditive.gen P = u)
      (linearExtract (Function.Embedding.refl (ZMod P.q))) :=
  Cslib.Crypto.Protocols.SigmaProtocol.schnorr_specialSoundness

/-- Special honest-verifier zero knowledge of the Schnorr Sigma protocol on `SubgroupAdditive P`,
directly referencing upstream `Cslib.Crypto.Protocols.SigmaProtocol.schnorr_specialHVZK`. -/
theorem schnorrSigma_specialHVZK :
    (schnorrSigma P).SpecialHVZK (fun α u ↦ α • SubgroupAdditive.gen P = u)
      (linearSimulate (fun _ ↦ LinearMap.toSpanSingleton (ZMod P.q) (SubgroupAdditive P)
        (SubgroupAdditive.gen P)) id (Function.Embedding.refl (ZMod P.q))) :=
  Cslib.Crypto.Protocols.SigmaProtocol.schnorr_specialHVZK

/-- Uniform key generation `(x, x • g)` for the Fiat–Shamir Schnorr signature scheme on
`SubgroupAdditive P`. -/
noncomputable def schnorrFiatShamirKeyGen : PMF (ZMod P.q × SubgroupAdditive P) :=
  (PMF.uniformOfFintype (ZMod P.q)).map fun x ↦ (x, x • SubgroupAdditive.gen P)

/-- Correctness of the random-oracle Fiat–Shamir Schnorr signature scheme on `SubgroupAdditive P`,
directly instantiating upstream `Cslib.Crypto.Protocols.SigmaProtocol.fiatShamir_correct`. -/
theorem schnorrFiatShamir_correct {M Query : Type} [DecidableEq Query]
    (hashPoint : M × SubgroupAdditive P ↪ Query) :
    (fiatShamir hashPoint (schnorrSigma P) (schnorrFiatShamirKeyGen P)).Correct := by
  refine fiatShamir_correct hashPoint (R := fun α u ↦ α • SubgroupAdditive.gen P = u)
    (schnorrSigma_complete P) ?_
  intro key hkey
  rw [schnorrFiatShamirKeyGen, PMF.mem_support_map_iff] at hkey
  rcases hkey with ⟨x, -, rfl⟩
  rfl

/-- Concrete random-oracle EUF-CMA security bound for the Fiat–Shamir Schnorr signature scheme on
`SubgroupAdditive P` (`paper.md:131`), directly instantiating upstream
`Cslib.Crypto.Protocols.SigmaProtocol.succProbability_eufCmaGame_le`. -/
theorem schnorrFiatShamir_eufCma_bound {M Query : Type} [DecidableEq M] [DecidableEq Query]
    (hashPoint : M × SubgroupAdditive P ↪ Query)
    (A : ROMSignature.Forger (SubgroupAdditive P) M (SubgroupAdditive P × ZMod P.q) Query
      (ZMod P.q))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (Game.succProbability
      (ROMSignature.eufCmaGame
        (fiatShamir hashPoint (schnorrSigma P) (schnorrFiatShamirKeyGen P)) A) : ℝ) ≤
      Qs * (Qs + Qro) * ((1 / P.q : NNReal) : ℝ) + (Qro + 1) / Fintype.card (ZMod P.q) +
        √((Qro + 1) * Game.succProbability
          (oneWayGame (schnorrFiatShamirKeyGen P) (fun α u ↦ α • SubgroupAdditive.gen P = u)
            (FiatShamir.reduction hashPoint (schnorrSigma P)
              (linearSimulate (fun _ ↦ LinearMap.toSpanSingleton (ZMod P.q) (SubgroupAdditive P)
                (SubgroupAdditive.gen P)) id (Function.Embedding.refl (ZMod P.q)))
              (linearExtract (Function.Embedding.refl (ZMod P.q))) 0 A Qs Qro))) := by
  have hkey : ∀ key ∈ (schnorrFiatShamirKeyGen P).support,
      key.1 • SubgroupAdditive.gen P = key.2 := by
    intro key hkey'
    rw [schnorrFiatShamirKeyGen, PMF.mem_support_map_iff] at hkey'
    rcases hkey' with ⟨x, -, rfl⟩
    rfl
  have hcommit : ∀ key ∈ (schnorrFiatShamirKeyGen P).support, ∀ t : SubgroupAdditive P,
      ((schnorrSigma P).commit key.1 key.2).map Prod.fst t ≤ ((1 / P.q : NNReal) : ENNReal) := by
    intro key _ t
    have hmap : ((schnorrSigma P).commit key.1 key.2).map Prod.fst =
        (PMF.uniformOfFintype (ZMod P.q)).map (fun r : ZMod P.q ↦ r • SubgroupAdditive.gen P) := by
      simp only [schnorrSigma, Cslib.Crypto.Protocols.SigmaProtocol.schnorr, linear,
        PMF.map_comp, LinearMap.toSpanSingleton_apply]
      rfl
    rw [hmap, PMF.map_apply]
    by_cases hmem : ∃ r : ZMod P.q, r • SubgroupAdditive.gen P = t
    · rcases hmem with ⟨r₀, hr₀⟩
      rw [tsum_eq_single r₀]
      · simp only [hr₀, ↓reduceIte, PMF.uniformOfFintype_apply, ZMod.card, one_div]
        rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr P.prime_q.ne_zero), ENNReal.coe_natCast]
      · intro r hr
        have hne : t ≠ r • SubgroupAdditive.gen P :=
          fun heq ↦ hr (SubgroupAdditive.smul_gen_injective P (heq.symm.trans hr₀.symm))
        simp only [hne, ↓reduceIte]
    · push Not at hmem
      have hne : ∀ a : ZMod P.q, t ≠ a • SubgroupAdditive.gen P := fun a ↦ (hmem a).symm
      simp only [hne, ↓reduceIte, tsum_zero, zero_le]
  exact succProbability_eufCmaGame_le hashPoint hkey
    ((schnorrSigma_specialSoundness P).specialSoundOn _) (schnorrSigma_specialHVZK P) hcommit
    0 A hA

end UpstreamSchnorrBridge

end Papers.arxiv_1202_1663
