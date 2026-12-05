module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Allouch, Idriss Chana, Mostafa
   Belkasmi, "Iterative decoding of Generalized Parallel Concatenated Block codes using cyclic
   permutations", arXiv:1211.2960, https://arxiv.org/abs/1211.2960. Original paper copyright (c)
   2012 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BinaryBCH
public import PaperLib.InformationTheory.Coding.CyclicGenerator
public import PaperLib.InformationTheory.Coding.RandomSchurSquare
public import PaperLib.InformationTheory.Coding.SpherePacking

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Parallel Concatenated Block (GPCB) Codes and Table 2 Parameters

Formalization of Section 4.1 and Table 2 of Allouch, Chana, and Belkasmi, *Iterative decoding of
Generalized Parallel Concatenated Block codes using cyclic permutations* (`arXiv:1211.2960`,
`paper.md` lines 184–231):

1. Explicit systematic linear code construction `gpcbCode P₁ P₂ π` on canonical `TauCeti.LinearCode`
   via `CodingTheory.systematicCode` (`PaperLib.InformationTheory.Coding.RandomSchurSquare`) for
   any field `F`, sub-block count `M`, component systematic parity matrices `P₁`, `P₂`, and
   interleaver permutation `π : Equiv.Perm (Fin M × Fin k)`.
2. Exact constituent-code characterization `mem_gpcbCode_iff_constituents`: a word belongs to the
   GPCB code if and only if each of its `M` first sub-blocks lies in `C₁` and each of its `M`
   interleaved second sub-blocks lies in `C₂`.
3. Exact information length `N = M * k`, parity lengths `P₁ = M * (n₁ - k)`, `P₂ = M * (n₂ - k)`,
   total parity `P = M * (n₁ + n₂ - 2k)`, total codeword length `L = M * (n₁ + n₂ - k)`, and
   code rate `R = k / (n₁ + n₂ - k)` via `Coding.linearCodeRate`, proving independence of both
   interleaver size `M > 0` and interleaver pattern `π` (`paper.md` lines 203–206).
4. Hamming weight decomposition and minimum Hamming distance lower bound
   `max d₁ d₂ ≤ d_min(gpcbCode)`.
5. Concrete interleaver families (`blockInterleaver`, `cyclicInterleaver`, `diagonalInterleaver`)
   referenced in Sections 4.1 and 5 (`paper.md` lines 190, 258, 312).
6. Table 2 parameter verification (`paper.md` lines 208–231), exact BCH component parameter bounds
   for `BCH(63, 51, 5)`, `BCH(127, 106, 7)`, and `BCH(255, 215, 11)` via `TauCeti.binaryBCHCode`,
   and formal disproofs of the two Table 2 misprints (`gpcbCodewordLen_bch63_51_M200_ne_14000` and
   `not_exists_binary_linearCode_63_51_7`).

## Main definitions

- `Papers.arxiv_1211_2960.GPCBCoord`, `gpcbInfoLen`, `gpcbParityLen1`, `gpcbParityLen2`,
  `gpcbTotalParityLen`, `gpcbCodewordLen`
- `Papers.arxiv_1211_2960.gpcbParityMatrix`, `gpcbEncoder`, `gpcbCode`
- `Papers.arxiv_1211_2960.gpcbSys`, `gpcbPar1`, `gpcbPar2`, `gpcbBlock1`, `gpcbBlock2`
- `Papers.arxiv_1211_2960.blockInterleaver`, `cyclicInterleaver`, `diagonalInterleaver`

## Main results

- `Papers.arxiv_1211_2960.mem_gpcbCode_iff_constituents`
- `Papers.arxiv_1211_2960.finrank_gpcbCode`, `card_gpcbCoord`, `linearCodeRate_gpcbCode`,
  `linearCodeRate_gpcbCode_indep`
- `Papers.arxiv_1211_2960.hammingNorm_gpcbEncoder`, `max_hammingMinDist_le_gpcbCode`
- `Papers.arxiv_1211_2960.bch_63_51_5_parameters`, `bch_127_106_7_parameters`,
  `bch_255_215_11_parameters`
- `Papers.arxiv_1211_2960.gpcbCodewordLen_bch63_51_M200_ne_14000`,
  `not_exists_binary_linearCode_63_51_7`
-/

public section

namespace Papers.arxiv_1211_2960

open Finset Matrix TauCeti Coding CodingTheory

/-! ### GPCB Coordinate Layout and Parameter Formulas (Section 4.1, `paper.md` lines 203–206) -/

section GPCBParameters

/-- Coordinate index type for a systematic GPCB codeword: `M` information sub-blocks of length `k`,
followed by `M` first-encoder parity sub-blocks of length `r₁` and `M` second-encoder parity
sub-blocks of length `r₂`. -/
abbrev GPCBCoord (M k r₁ r₂ : ℕ) : Type :=
  (Fin M × Fin k) ⊕ ((Fin M × Fin r₁) ⊕ (Fin M × Fin r₂))

/-- Information-word length `N = M * k` (`paper.md` line 203). -/
def gpcbInfoLen (M k : ℕ) : ℕ := M * k

/-- First-encoder parity length `P₁ = M * (n₁ - k)` (`paper.md` line 204). -/
def gpcbParityLen1 (M k n₁ : ℕ) : ℕ := M * (n₁ - k)

/-- Second-encoder parity length `P₂ = M * (n₂ - k)` (`paper.md` line 204). -/
def gpcbParityLen2 (M k n₂ : ℕ) : ℕ := M * (n₂ - k)

/-- Total parity length `P = P₁ + P₂` (`paper.md` line 204). -/
def gpcbTotalParityLen (M k n₁ n₂ : ℕ) : ℕ :=
  gpcbParityLen1 M k n₁ + gpcbParityLen2 M k n₂

/-- Total GPCB codeword length `L = N + P` (`paper.md` line 205). -/
def gpcbCodewordLen (M k n₁ n₂ : ℕ) : ℕ :=
  gpcbInfoLen M k + gpcbTotalParityLen M k n₁ n₂

/-- Total parity length formula `P = M * (n₁ + n₂ - 2 * k)` (`paper.md` line 204). -/
theorem gpcbTotalParityLen_eq (M : ℕ) {k n₁ n₂ : ℕ} (hk₁ : k ≤ n₁) (hk₂ : k ≤ n₂) :
    gpcbTotalParityLen M k n₁ n₂ = M * (n₁ + n₂ - 2 * k) := by
  unfold gpcbTotalParityLen gpcbParityLen1 gpcbParityLen2
  rw [← Nat.mul_add]
  congr 1
  omega

/-- Total codeword length formula `L = M * (n₁ + n₂ - k)` (`paper.md` line 205). -/
theorem gpcbCodewordLen_eq (M : ℕ) {k n₁ n₂ : ℕ} (hk₁ : k ≤ n₁) (hk₂ : k ≤ n₂) :
    gpcbCodewordLen M k n₁ n₂ = M * (n₁ + n₂ - k) := by
  unfold gpcbCodewordLen gpcbInfoLen
  rw [gpcbTotalParityLen_eq M hk₁ hk₂, ← Nat.mul_add]
  congr 1
  omega

/-- Cardinality of `GPCBCoord M k r₁ r₂` equals `M * (k + r₁ + r₂)`. -/
theorem card_gpcbCoord_eq (M k r₁ r₂ : ℕ) :
    Fintype.card (GPCBCoord M k r₁ r₂) = M * (k + r₁ + r₂) := by
  simp only [GPCBCoord, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Cardinality of `GPCBCoord M k (n₁ - k) (n₂ - k)` equals `M * (n₁ + n₂ - k)` when
`k ≤ n₁` and `k ≤ n₂`. -/
theorem card_gpcbCoord (M : ℕ) {k n₁ n₂ : ℕ} (hk₁ : k ≤ n₁) (hk₂ : k ≤ n₂) :
    Fintype.card (GPCBCoord M k (n₁ - k) (n₂ - k)) = M * (n₁ + n₂ - k) := by
  rw [card_gpcbCoord_eq]
  congr 1
  omega

end GPCBParameters

/-! ### Systematic Linear GPCB Code Construction (Section 4.1, Figs. 5–6) -/

section GPCBConstruction

/-- Systematic part `Fin M × Fin k → α` of a GPCB word. -/
def gpcbSys {M k r₁ r₂ : ℕ} {α : Type*} (w : GPCBCoord M k r₁ r₂ → α) :
    Fin M × Fin k → α :=
  fun p ↦ w (Sum.inl p)

/-- First parity block `Fin M × Fin r₁ → α` of a GPCB word. -/
def gpcbPar1 {M k r₁ r₂ : ℕ} {α : Type*} (w : GPCBCoord M k r₁ r₂ → α) :
    Fin M × Fin r₁ → α :=
  fun p ↦ w (Sum.inr (Sum.inl p))

/-- Second parity block `Fin M × Fin r₂ → α` of a GPCB word. -/
def gpcbPar2 {M k r₁ r₂ : ℕ} {α : Type*} (w : GPCBCoord M k r₁ r₂ → α) :
    Fin M × Fin r₂ → α :=
  fun p ↦ w (Sum.inr (Sum.inr p))

/-- Assemble a GPCB word from its systematic, first-parity, and second-parity blocks. -/
def mkGPCBWord {M k r₁ r₂ : ℕ} {α : Type*}
    (u : Fin M × Fin k → α) (p₁ : Fin M × Fin r₁ → α) (p₂ : Fin M × Fin r₂ → α) :
    GPCBCoord M k r₁ r₂ → α :=
  Sum.elim u (Sum.elim p₁ p₂)

/-- The `m`-th constituent sub-block `(sys_m, par1_m)` seen by the first encoder/decoder. -/
def gpcbBlock1 {M k r₁ r₂ : ℕ} {α : Type*} (w : GPCBCoord M k r₁ r₂ → α) (m : Fin M) :
    Fin k ⊕ Fin r₁ → α :=
  Sum.elim (fun j ↦ gpcbSys w (m, j)) (fun j ↦ gpcbPar1 w (m, j))

/-- The `m`-th interleaved constituent sub-block `((sys ∘ π)_m, par2_m)` seen by the second
encoder/decoder. -/
def gpcbBlock2 {M k r₁ r₂ : ℕ} {α : Type*} (π : Equiv.Perm (Fin M × Fin k))
    (w : GPCBCoord M k r₁ r₂ → α) (m : Fin M) :
    Fin k ⊕ Fin r₂ → α :=
  Sum.elim (fun j ↦ gpcbSys w (π (m, j))) (fun j ↦ gpcbPar2 w (m, j))

@[simp]
theorem gpcbBlock1_inl {M k r₁ r₂ : ℕ} {α : Type*} (w : GPCBCoord M k r₁ r₂ → α)
    (m : Fin M) (j : Fin k) :
    gpcbBlock1 w m (Sum.inl j) = gpcbSys w (m, j) := by
  rfl

@[simp]
theorem gpcbBlock1_inr {M k r₁ r₂ : ℕ} {α : Type*} (w : GPCBCoord M k r₁ r₂ → α)
    (m : Fin M) (j : Fin r₁) :
    gpcbBlock1 w m (Sum.inr j) = gpcbPar1 w (m, j) := by
  rfl

@[simp]
theorem gpcbBlock2_inl {M k r₁ r₂ : ℕ} {α : Type*} (π : Equiv.Perm (Fin M × Fin k))
    (w : GPCBCoord M k r₁ r₂ → α) (m : Fin M) (j : Fin k) :
    gpcbBlock2 π w m (Sum.inl j) = gpcbSys w (π (m, j)) := by
  rfl

@[simp]
theorem gpcbBlock2_inr {M k r₁ r₂ : ℕ} {α : Type*} (π : Equiv.Perm (Fin M × Fin k))
    (w : GPCBCoord M k r₁ r₂ → α) (m : Fin M) (j : Fin r₂) :
    gpcbBlock2 π w m (Sum.inr j) = gpcbPar2 w (m, j) := by
  rfl

/-- Pointwise evaluation of `gpcbSys` on a coordinatewise binary operation. -/
theorem gpcbSys_comp {M k r₁ r₂ : ℕ} {α β γ : Type*} (f : α → β → γ)
    (w₁ : GPCBCoord M k r₁ r₂ → α) (w₂ : GPCBCoord M k r₁ r₂ → β) (p : Fin M × Fin k) :
    gpcbSys (fun i ↦ f (w₁ i) (w₂ i)) p = f (gpcbSys w₁ p) (gpcbSys w₂ p) := by
  rfl

/-- Pointwise evaluation of `gpcbPar1` on a coordinatewise binary operation. -/
theorem gpcbPar1_comp {M k r₁ r₂ : ℕ} {α β γ : Type*} (f : α → β → γ)
    (w₁ : GPCBCoord M k r₁ r₂ → α) (w₂ : GPCBCoord M k r₁ r₂ → β) (p : Fin M × Fin r₁) :
    gpcbPar1 (fun i ↦ f (w₁ i) (w₂ i)) p = f (gpcbPar1 w₁ p) (gpcbPar1 w₂ p) := by
  rfl

/-- Pointwise evaluation of `gpcbPar2` on a coordinatewise binary operation. -/
theorem gpcbPar2_comp {M k r₁ r₂ : ℕ} {α β γ : Type*} (f : α → β → γ)
    (w₁ : GPCBCoord M k r₁ r₂ → α) (w₂ : GPCBCoord M k r₁ r₂ → β) (p : Fin M × Fin r₂) :
    gpcbPar2 (fun i ↦ f (w₁ i) (w₂ i)) p = f (gpcbPar2 w₁ p) (gpcbPar2 w₂ p) := by
  rfl

@[simp]
theorem gpcbSys_mkGPCBWord {M k r₁ r₂ : ℕ} {α : Type*}
    (u : Fin M × Fin k → α) (p₁ : Fin M × Fin r₁ → α) (p₂ : Fin M × Fin r₂ → α) :
    gpcbSys (mkGPCBWord u p₁ p₂) = u := by
  rfl

@[simp]
theorem gpcbPar1_mkGPCBWord {M k r₁ r₂ : ℕ} {α : Type*}
    (u : Fin M × Fin k → α) (p₁ : Fin M × Fin r₁ → α) (p₂ : Fin M × Fin r₂ → α) :
    gpcbPar1 (mkGPCBWord u p₁ p₂) = p₁ := by
  rfl

@[simp]
theorem gpcbPar2_mkGPCBWord {M k r₁ r₂ : ℕ} {α : Type*}
    (u : Fin M × Fin k → α) (p₁ : Fin M × Fin r₁ → α) (p₂ : Fin M × Fin r₂ → α) :
    gpcbPar2 (mkGPCBWord u p₁ p₂) = p₂ := by
  rfl

/-- The combined parity matrix of the GPCB encoder built from component parity blocks
`P₁ : Matrix (Fin k) (Fin r₁) F`, `P₂ : Matrix (Fin k) (Fin r₂) F`, and interleaver
`π : Equiv.Perm (Fin M × Fin k)`. -/
def gpcbParityMatrix {F : Type*} [Zero F] {M k r₁ r₂ : ℕ}
    (P₁ : Matrix (Fin k) (Fin r₁) F) (P₂ : Matrix (Fin k) (Fin r₂) F)
    (π : Equiv.Perm (Fin M × Fin k)) :
    Matrix (Fin M × Fin k) ((Fin M × Fin r₁) ⊕ (Fin M × Fin r₂)) F :=
  Matrix.of fun p q ↦
    match q with
    | Sum.inl (m, j) => if p.1 = m then P₁ p.2 j else 0
    | Sum.inr (m, j) => if (π.symm p).1 = m then P₂ (π.symm p).2 j else 0

/-- The systematic linear GPCB code `gpcbCode P₁ P₂ π : TauCeti.LinearCode F (GPCBCoord M k r₁ r₂)`
generated by `[I | gpcbParityMatrix P₁ P₂ π]` via `CodingTheory.systematicCode`. -/
def gpcbCode {F : Type*} [Field F] {M k r₁ r₂ : ℕ}
    (P₁ : Matrix (Fin k) (Fin r₁) F) (P₂ : Matrix (Fin k) (Fin r₂) F)
    (π : Equiv.Perm (Fin M × Fin k)) :
    LinearCode F (GPCBCoord M k r₁ r₂) :=
  CodingTheory.systematicCode (gpcbParityMatrix P₁ P₂ π)

/-- The systematic `F`-linear GPCB encoder mapping an information block `u : Fin M × Fin k → F`
to its GPCB codeword `u ᵥ* [I | gpcbParityMatrix P₁ P₂ π]`. -/
def gpcbEncoder {F : Type*} [Field F] {M k r₁ r₂ : ℕ}
    (P₁ : Matrix (Fin k) (Fin r₁) F) (P₂ : Matrix (Fin k) (Fin r₂) F)
    (π : Equiv.Perm (Fin M × Fin k)) :
    (Fin M × Fin k → F) →ₗ[F] (GPCBCoord M k r₁ r₂ → F) where
  toFun u := u ᵥ* CodingTheory.systematicGeneratorMatrix (gpcbParityMatrix P₁ P₂ π)
  map_add' u v := Matrix.add_vecMul _ u v
  map_smul' a u := Matrix.smul_vecMul a u _

/-- Pointwise evaluation of `u ᵥ* gpcbParityMatrix P₁ P₂ π` on the first parity block recovers
sub-blockwise multiplication by `P₁`. -/
theorem vecMul_gpcbParityMatrix_inl {F : Type*} [Semiring F] {M k r₁ r₂ : ℕ}
    (P₁ : Matrix (Fin k) (Fin r₁) F) (P₂ : Matrix (Fin k) (Fin r₂) F)
    (π : Equiv.Perm (Fin M × Fin k)) (u : Fin M × Fin k → F) (m : Fin M) (j : Fin r₁) :
    (u ᵥ* gpcbParityMatrix P₁ P₂ π) (Sum.inl (m, j)) = ((fun a ↦ u (m, a)) ᵥ* P₁) j := by
  simp only [Matrix.vecMul, dotProduct, gpcbParityMatrix, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single m]
  · simp only [↓reduceIte]
  · intro m' _ hm'
    simp only [hm', ↓reduceIte, mul_zero, Finset.sum_const_zero]
  · intro hm
    exact absurd (Finset.mem_univ m) hm

/-- Pointwise evaluation of `u ᵥ* gpcbParityMatrix P₁ P₂ π` on the second parity block recovers
sub-blockwise multiplication of the interleaved word `u ∘ π` by `P₂`. -/
theorem vecMul_gpcbParityMatrix_inr {F : Type*} [Semiring F] {M k r₁ r₂ : ℕ}
    (P₁ : Matrix (Fin k) (Fin r₁) F) (P₂ : Matrix (Fin k) (Fin r₂) F)
    (π : Equiv.Perm (Fin M × Fin k)) (u : Fin M × Fin k → F) (m : Fin M) (j : Fin r₂) :
    (u ᵥ* gpcbParityMatrix P₁ P₂ π) (Sum.inr (m, j)) = ((fun a ↦ u (π (m, a))) ᵥ* P₂) j := by
  simp only [Matrix.vecMul, dotProduct, gpcbParityMatrix, Matrix.of_apply]
  rw [← Equiv.sum_comp π]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single m]
  · simp only [↓reduceIte]
  · intro m' _ hm'
    simp only [hm', ↓reduceIte, mul_zero, Finset.sum_const_zero]
  · intro hm
    exact absurd (Finset.mem_univ m) hm

/-- Systematic part of `gpcbEncoder P₁ P₂ π u` equals `u`. -/
@[simp]
theorem gpcbSys_gpcbEncoder {F : Type*} [Field F] {M k r₁ r₂ : ℕ}
    (P₁ : Matrix (Fin k) (Fin r₁) F) (P₂ : Matrix (Fin k) (Fin r₂) F)
    (π : Equiv.Perm (Fin M × Fin k)) (u : Fin M × Fin k → F) :
    gpcbSys (gpcbEncoder P₁ P₂ π u) = u := by
  ext p
  simp [gpcbSys, gpcbEncoder, CodingTheory.systematicGeneratorMatrix_def, Matrix.vecMul_fromCols]

/-- First parity coordinates of `gpcbEncoder P₁ P₂ π u`. -/
@[simp]
theorem gpcbPar1_gpcbEncoder {F : Type*} [Field F] {M k r₁ r₂ : ℕ}
    (P₁ : Matrix (Fin k) (Fin r₁) F) (P₂ : Matrix (Fin k) (Fin r₂) F)
    (π : Equiv.Perm (Fin M × Fin k)) (u : Fin M × Fin k → F) (m : Fin M) (j : Fin r₁) :
    gpcbPar1 (gpcbEncoder P₁ P₂ π u) (m, j) = ((fun a ↦ u (m, a)) ᵥ* P₁) j := by
  simp [gpcbPar1, gpcbEncoder, CodingTheory.systematicGeneratorMatrix_def, Matrix.vecMul_fromCols,
    vecMul_gpcbParityMatrix_inl]

/-- Second parity coordinates of `gpcbEncoder P₁ P₂ π u`. -/
@[simp]
theorem gpcbPar2_gpcbEncoder {F : Type*} [Field F] {M k r₁ r₂ : ℕ}
    (P₁ : Matrix (Fin k) (Fin r₁) F) (P₂ : Matrix (Fin k) (Fin r₂) F)
    (π : Equiv.Perm (Fin M × Fin k)) (u : Fin M × Fin k → F) (m : Fin M) (j : Fin r₂) :
    gpcbPar2 (gpcbEncoder P₁ P₂ π u) (m, j) = ((fun a ↦ u (π (m, a))) ᵥ* P₂) j := by
  simp [gpcbPar2, gpcbEncoder, CodingTheory.systematicGeneratorMatrix_def, Matrix.vecMul_fromCols,
    vecMul_gpcbParityMatrix_inr]

/-- `gpcbEncoder` is injective. -/
theorem gpcbEncoder_injective {F : Type*} [Field F] {M k r₁ r₂ : ℕ}
    (P₁ : Matrix (Fin k) (Fin r₁) F) (P₂ : Matrix (Fin k) (Fin r₂) F)
    (π : Equiv.Perm (Fin M × Fin k)) :
    Function.Injective (gpcbEncoder P₁ P₂ π) := by
  intro u₁ u₂ h
  have hsys := congrArg gpcbSys h
  simpa only [gpcbSys_gpcbEncoder] using hsys

/-- Every encoded word belongs to `gpcbCode P₁ P₂ π`. -/
theorem gpcbEncoder_mem_gpcbCode {F : Type*} [Field F] {M k r₁ r₂ : ℕ}
    (P₁ : Matrix (Fin k) (Fin r₁) F) (P₂ : Matrix (Fin k) (Fin r₂) F)
    (π : Equiv.Perm (Fin M × Fin k)) (u : Fin M × Fin k → F) :
    gpcbEncoder P₁ P₂ π u ∈ gpcbCode P₁ P₂ π :=
  CodingTheory.mem_systematicCode_iff.mpr ⟨u, rfl⟩

/-- Range of `gpcbEncoder P₁ P₂ π` equals `gpcbCode P₁ P₂ π`. -/
theorem range_gpcbEncoder_eq_gpcbCode {F : Type*} [Field F] {M k r₁ r₂ : ℕ}
    (P₁ : Matrix (Fin k) (Fin r₁) F) (P₂ : Matrix (Fin k) (Fin r₂) F)
    (π : Equiv.Perm (Fin M × Fin k)) :
    LinearMap.range (gpcbEncoder P₁ P₂ π) = gpcbCode P₁ P₂ π := by
  ext w
  simp [LinearMap.mem_range, gpcbCode, CodingTheory.mem_systematicCode_iff, gpcbEncoder]

/-- **Constituent-code characterization of GPCB codes** (Section 4.1, `paper.md` line 188):
a word `w` lies in `gpcbCode P₁ P₂ π` if and only if every first sub-block `gpcbBlock1 w m` lies
in `C₁ = systematicCode P₁` and every interleaved second sub-block `gpcbBlock2 π w m` lies in
`C₂ = systematicCode P₂`. -/
theorem mem_gpcbCode_iff_constituents {F : Type*} [Field F] {M k r₁ r₂ : ℕ}
    (P₁ : Matrix (Fin k) (Fin r₁) F) (P₂ : Matrix (Fin k) (Fin r₂) F)
    (π : Equiv.Perm (Fin M × Fin k)) {w : GPCBCoord M k r₁ r₂ → F} :
    w ∈ gpcbCode P₁ P₂ π ↔
      (∀ m : Fin M, gpcbBlock1 w m ∈ CodingTheory.systematicCode P₁) ∧
      (∀ m : Fin M, gpcbBlock2 π w m ∈ CodingTheory.systematicCode P₂) := by
  rw [gpcbCode, CodingTheory.mem_systematicCode_iff_sum_elim]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
    · rw [CodingTheory.mem_systematicCode_iff_sum_elim]
      refine ⟨fun j ↦ u (m, j), ?_⟩
      ext (j | j)
      · rfl
      · simp [gpcbBlock1, gpcbPar1, vecMul_gpcbParityMatrix_inl]
    · rw [CodingTheory.mem_systematicCode_iff_sum_elim]
      refine ⟨fun j ↦ u (π (m, j)), ?_⟩
      ext (j | j)
      · rfl
      · simp [gpcbBlock2, gpcbPar2, vecMul_gpcbParityMatrix_inr]
  · rintro ⟨h₁, h₂⟩
    refine ⟨gpcbSys w, ?_⟩
    ext (p | (⟨m, j⟩ | ⟨m, j⟩))
    · rfl
    · obtain ⟨u₁, hu₁⟩ := (CodingTheory.mem_systematicCode_iff_sum_elim).mp (h₁ m)
      have hsys : u₁ = fun a ↦ gpcbSys w (m, a) := by
        ext a
        have ha := congrFun hu₁ (Sum.inl a)
        simpa [gpcbBlock1] using ha
      have hpar := congrFun hu₁ (Sum.inr j)
      simp only [Sum.elim_inr, gpcbBlock1, gpcbPar1, hsys] at hpar
      simp [vecMul_gpcbParityMatrix_inl, hpar]
    · obtain ⟨u₂, hu₂⟩ := (CodingTheory.mem_systematicCode_iff_sum_elim).mp (h₂ m)
      have hsys : u₂ = fun a ↦ gpcbSys w (π (m, a)) := by
        ext a
        have ha := congrFun hu₂ (Sum.inl a)
        simpa [gpcbBlock2] using ha
      have hpar := congrFun hu₂ (Sum.inr j)
      simp only [Sum.elim_inr, gpcbBlock2, gpcbPar2, hsys] at hpar
      simp [vecMul_gpcbParityMatrix_inr, hpar]

/-- **Dimension of a GPCB code**: `dim_F(gpcbCode P₁ P₂ π) = M * k` (`paper.md` line 203). -/
theorem finrank_gpcbCode {F : Type*} [Field F] {M k r₁ r₂ : ℕ}
    (P₁ : Matrix (Fin k) (Fin r₁) F) (P₂ : Matrix (Fin k) (Fin r₂) F)
    (π : Equiv.Perm (Fin M × Fin k)) :
    Module.finrank F (gpcbCode P₁ P₂ π) = M * k := by
  rw [gpcbCode, CodingTheory.finrank_systematicCode, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-- **Code rate of a GPCB code** (Section 4.1, `paper.md` line 205): for `M ≠ 0`, `k ≤ n₁`, and
`k ≤ n₂`, the exact code rate `Coding.linearCodeRate (gpcbCode P₁ P₂ π)` equals
`k / (n₁ + n₂ - k)`. -/
theorem linearCodeRate_gpcbCode {F : Type*} [Field F] {M k n₁ n₂ : ℕ}
    (hM : M ≠ 0) (hk₁ : k ≤ n₁) (hk₂ : k ≤ n₂)
    (P₁ : Matrix (Fin k) (Fin (n₁ - k)) F) (P₂ : Matrix (Fin k) (Fin (n₂ - k)) F)
    (π : Equiv.Perm (Fin M × Fin k)) :
    Coding.linearCodeRate (gpcbCode P₁ P₂ π) = (k : ℝ) / ((n₁ + n₂ - k : ℕ) : ℝ) := by
  rw [Coding.linearCodeRate_def, finrank_gpcbCode, card_gpcbCoord M hk₁ hk₂]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hM_ne]

/-- **Interleaver-size and pattern independence of the GPCB code rate** (`paper.md` line 206):
for any two nonzero sub-block counts `M₁, M₂` and arbitrary interleavers `π₁, π₂`, the GPCB code
rate is identical. -/
theorem linearCodeRate_gpcbCode_indep {F : Type*} [Field F] {M₁ M₂ k n₁ n₂ : ℕ}
    (hM₁ : M₁ ≠ 0) (hM₂ : M₂ ≠ 0) (hk₁ : k ≤ n₁) (hk₂ : k ≤ n₂)
    (P₁ : Matrix (Fin k) (Fin (n₁ - k)) F) (P₂ : Matrix (Fin k) (Fin (n₂ - k)) F)
    (π₁ : Equiv.Perm (Fin M₁ × Fin k)) (π₂ : Equiv.Perm (Fin M₂ × Fin k)) :
    Coding.linearCodeRate (gpcbCode P₁ P₂ π₁) = Coding.linearCodeRate (gpcbCode P₁ P₂ π₂) := by
  rw [linearCodeRate_gpcbCode hM₁ hk₁ hk₂ P₁ P₂ π₁,
    linearCodeRate_gpcbCode hM₂ hk₁ hk₂ P₁ P₂ π₂]

end GPCBConstruction

/-! ### Hamming Weight Decomposition and Minimum Distance Lower Bound -/

section GPCBWeight

private lemma hammingNorm_sum_elim {α β F : Type*} [Fintype α] [Fintype β] [Zero F]
    [DecidableEq F] (f : α → F) (g : β → F) :
    hammingNorm (Sum.elim f g) = hammingNorm f + hammingNorm g := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

private lemma hammingNorm_prod {α β F : Type*} [Fintype α] [Fintype β] [Zero F]
    [DecidableEq F] (f : α × β → F) :
    hammingNorm f = ∑ a : α, hammingNorm (fun b ↦ f (a, b)) := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type]

/-- Exact additive Hamming weight decomposition of a GPCB codeword into systematic weight plus the
sum of first-encoder and second-encoder sub-block parity weights. -/
theorem hammingNorm_gpcbEncoder {F : Type*} [Field F] [DecidableEq F] {M k r₁ r₂ : ℕ}
    (P₁ : Matrix (Fin k) (Fin r₁) F) (P₂ : Matrix (Fin k) (Fin r₂) F)
    (π : Equiv.Perm (Fin M × Fin k)) (u : Fin M × Fin k → F) :
    hammingNorm (gpcbEncoder P₁ P₂ π u) =
      hammingNorm u +
        (∑ m : Fin M, hammingNorm ((fun a ↦ u (m, a)) ᵥ* P₁)) +
        (∑ m : Fin M, hammingNorm ((fun a ↦ u (π (m, a))) ᵥ* P₂)) := by
  have heq : gpcbEncoder P₁ P₂ π u =
      Sum.elim u (Sum.elim (fun p : Fin M × Fin r₁ ↦ ((fun a ↦ u (p.1, a)) ᵥ* P₁) p.2)
        (fun p : Fin M × Fin r₂ ↦ ((fun a ↦ u (π (p.1, a))) ᵥ* P₂) p.2)) := by
    ext (p | (⟨m, j⟩ | ⟨m, j⟩))
    · exact congrFun (gpcbSys_gpcbEncoder P₁ P₂ π u) p
    · exact gpcbPar1_gpcbEncoder P₁ P₂ π u m j
    · exact gpcbPar2_gpcbEncoder P₁ P₂ π u m j
  rw [heq, hammingNorm_sum_elim, hammingNorm_sum_elim, ← add_assoc]
  congr 1
  · congr 1
    exact hammingNorm_prod (fun p : Fin M × Fin r₁ ↦ ((fun a ↦ u (p.1, a)) ᵥ* P₁) p.2)
  · exact hammingNorm_prod (fun p : Fin M × Fin r₂ ↦ ((fun a ↦ u (π (p.1, a))) ᵥ* P₂) p.2)

/-- The Hamming weight of every nonzero GPCB codeword is bounded below by the minimum Hamming
distance of both constituent codes `C₁ = systematicCode P₁` and `C₂ = systematicCode P₂`. -/
theorem max_hammingMinDist_le_hammingNorm_of_mem_gpcbCode {F : Type*} [Field F] [DecidableEq F]
    {M k r₁ r₂ : ℕ} (P₁ : Matrix (Fin k) (Fin r₁) F) (P₂ : Matrix (Fin k) (Fin r₂) F)
    (π : Equiv.Perm (Fin M × Fin k)) {w : GPCBCoord M k r₁ r₂ → F}
    (hw : w ∈ gpcbCode P₁ P₂ π) (hw0 : w ≠ 0) :
    max (CodingTheory.systematicCode P₁ : Set (Fin k ⊕ Fin r₁ → F)).hammingMinDist
        (CodingTheory.systematicCode P₂ : Set (Fin k ⊕ Fin r₂ → F)).hammingMinDist ≤
      hammingNorm w := by
  obtain ⟨u, rfl⟩ := (range_gpcbEncoder_eq_gpcbCode P₁ P₂ π ▸ hw)
  have hu0 : u ≠ 0 := fun h ↦ hw0 (by rw [h, map_zero])
  obtain ⟨p₀, hp₀⟩ : ∃ p : Fin M × Fin k, u p ≠ 0 := by
    by_contra hall; push Not at hall; exact hu0 (funext hall)
  have hmem := (mem_gpcbCode_iff_constituents P₁ P₂ π).mp (gpcbEncoder_mem_gpcbCode P₁ P₂ π u)
  rw [max_le_iff]
  constructor
  · have hb1_mem : gpcbBlock1 (gpcbEncoder P₁ P₂ π u) p₀.1 ∈ CodingTheory.systematicCode P₁ :=
      hmem.1 p₀.1
    have hb1_ne : gpcbBlock1 (gpcbEncoder P₁ P₂ π u) p₀.1 ≠ 0 := by
      intro h
      have h0 := congrFun h (Sum.inl p₀.2)
      simp only [gpcbBlock1, Sum.elim_inl, gpcbSys_gpcbEncoder, Pi.zero_apply] at h0
      exact hp₀ h0
    have hd1 : (CodingTheory.systematicCode P₁ : Set (Fin k ⊕ Fin r₁ → F)).hammingMinDist ≤
        hammingNorm (gpcbBlock1 (gpcbEncoder P₁ P₂ π u) p₀.1) := by
      simpa [hammingDist_zero_right] using
        Set.hammingMinDist_le (C := (CodingTheory.systematicCode P₁ : Set (Fin k ⊕ Fin r₁ → F)))
          hb1_mem (CodingTheory.systematicCode P₁).zero_mem hb1_ne
    have hnorm1 : hammingNorm (gpcbBlock1 (gpcbEncoder P₁ P₂ π u) p₀.1) =
        hammingNorm (fun a ↦ u (p₀.1, a)) + hammingNorm ((fun a ↦ u (p₀.1, a)) ᵥ* P₁) := by
      have hfun : gpcbBlock1 (gpcbEncoder P₁ P₂ π u) p₀.1 =
          Sum.elim (fun a ↦ u (p₀.1, a)) ((fun a ↦ u (p₀.1, a)) ᵥ* P₁) := by
        ext (a | j)
        · simp [gpcbBlock1]
        · simp [gpcbBlock1]
      rw [hfun, hammingNorm_sum_elim]
    have hle_u : hammingNorm (fun a ↦ u (p₀.1, a)) ≤ hammingNorm u := by
      rw [hammingNorm_prod]
      exact Finset.single_le_sum (f := fun m : Fin M ↦ hammingNorm (fun b ↦ u (m, b)))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p₀.1)
    have hle_p1 : hammingNorm ((fun a ↦ u (p₀.1, a)) ᵥ* P₁) ≤
        ∑ m : Fin M, hammingNorm ((fun a ↦ u (m, a)) ᵥ* P₁) :=
      Finset.single_le_sum (f := fun m : Fin M ↦ hammingNorm ((fun a ↦ u (m, a)) ᵥ* P₁))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p₀.1)
    rw [hammingNorm_gpcbEncoder]
    omega
  · let q₀ : Fin M × Fin k := π.symm p₀
    have hq₀ : u (π q₀) ≠ 0 := by simpa [q₀] using hp₀
    have hb2_mem : gpcbBlock2 π (gpcbEncoder P₁ P₂ π u) q₀.1 ∈ CodingTheory.systematicCode P₂ :=
      hmem.2 q₀.1
    have hb2_ne : gpcbBlock2 π (gpcbEncoder P₁ P₂ π u) q₀.1 ≠ 0 := by
      intro h
      have h0 := congrFun h (Sum.inl q₀.2)
      simp only [gpcbBlock2, Sum.elim_inl, gpcbSys_gpcbEncoder, Pi.zero_apply] at h0
      exact hq₀ h0
    have hd2 : (CodingTheory.systematicCode P₂ : Set (Fin k ⊕ Fin r₂ → F)).hammingMinDist ≤
        hammingNorm (gpcbBlock2 π (gpcbEncoder P₁ P₂ π u) q₀.1) := by
      simpa [hammingDist_zero_right] using
        Set.hammingMinDist_le (C := (CodingTheory.systematicCode P₂ : Set (Fin k ⊕ Fin r₂ → F)))
          hb2_mem (CodingTheory.systematicCode P₂).zero_mem hb2_ne
    have hnorm2 : hammingNorm (gpcbBlock2 π (gpcbEncoder P₁ P₂ π u) q₀.1) =
        hammingNorm (fun a ↦ u (π (q₀.1, a))) + hammingNorm ((fun a ↦ u (π (q₀.1, a))) ᵥ* P₂) := by
      have hfun : gpcbBlock2 π (gpcbEncoder P₁ P₂ π u) q₀.1 =
          Sum.elim (fun a ↦ u (π (q₀.1, a))) ((fun a ↦ u (π (q₀.1, a))) ᵥ* P₂) := by
        ext (a | j)
        · simp [gpcbBlock2]
        · simp [gpcbBlock2]
      rw [hfun, hammingNorm_sum_elim]
    have hle_u : hammingNorm (fun a ↦ u (π (q₀.1, a))) ≤ hammingNorm u := by
      have hperm : hammingNorm (fun q : Fin M × Fin k ↦ u (π q)) = hammingNorm u := by
        classical
        simp only [hammingNorm, Finset.card_filter]
        exact Equiv.sum_comp π (fun p ↦ if u p ≠ 0 then 1 else 0)
      rw [← hperm, hammingNorm_prod]
      exact Finset.single_le_sum (f := fun m : Fin M ↦ hammingNorm (fun b ↦ u (π (m, b))))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q₀.1)
    have hle_p2 : hammingNorm ((fun a ↦ u (π (q₀.1, a))) ᵥ* P₂) ≤
        ∑ m : Fin M, hammingNorm ((fun a ↦ u (π (m, a))) ᵥ* P₂) :=
      Finset.single_le_sum (f := fun m : Fin M ↦ hammingNorm ((fun a ↦ u (π (m, a))) ᵥ* P₂))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q₀.1)
    rw [hammingNorm_gpcbEncoder]
    omega

/-- **Minimum distance lower bound for GPCB codes**: for `0 < M` and `0 < k`, the minimum Hamming
distance of `gpcbCode P₁ P₂ π` is at least `max d_min(C₁) d_min(C₂)`. -/
theorem max_hammingMinDist_le_gpcbCode {F : Type*} [Field F] [DecidableEq F]
    {M k r₁ r₂ : ℕ} (hM : 0 < M) (hk : 0 < k)
    (P₁ : Matrix (Fin k) (Fin r₁) F) (P₂ : Matrix (Fin k) (Fin r₂) F)
    (π : Equiv.Perm (Fin M × Fin k)) :
    max (CodingTheory.systematicCode P₁ : Set (Fin k ⊕ Fin r₁ → F)).hammingMinDist
        (CodingTheory.systematicCode P₂ : Set (Fin k ⊕ Fin r₂ → F)).hammingMinDist ≤
      (gpcbCode P₁ P₂ π : Set (GPCBCoord M k r₁ r₂ → F)).hammingMinDist := by
  have hnt : (gpcbCode P₁ P₂ π : Set (GPCBCoord M k r₁ r₂ → F)).Nontrivial := by
    let u₀ : Fin M × Fin k → F := fun _ ↦ 1
    have hu₀ : u₀ ≠ 0 := by
      intro h
      have h1 := congrFun h (⟨0, hM⟩, ⟨0, hk⟩)
      exact one_ne_zero h1
    refine ⟨0, (gpcbCode P₁ P₂ π).zero_mem, gpcbEncoder P₁ P₂ π u₀,
      gpcbEncoder_mem_gpcbCode P₁ P₂ π u₀, ?_⟩
    intro h
    exact hu₀ (gpcbEncoder_injective P₁ P₂ π (by simpa [map_zero] using h.symm))
  obtain ⟨x, hx, y, hy, hne, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist hnt
  rw [← hdist, hammingDist_eq_hammingNorm, neg_add_eq_sub]
  exact max_hammingMinDist_le_hammingNorm_of_mem_gpcbCode P₁ P₂ π
    ((gpcbCode P₁ P₂ π).sub_mem hy hx) (sub_ne_zero.mpr hne.symm)

end GPCBWeight

/-! ### Concrete Interleaver Families (Section 4.1 line 190 & Section 5 line 258) -/

section Interleavers

/-- Block (row-write, column-read) interleaver on `Fin M × Fin k`, reading an `M × k` array by
columns and re-packing into `M` rows of length `k`. -/
def blockInterleaver (M k : ℕ) : Equiv.Perm (Fin M × Fin k) :=
  (Equiv.prodComm (Fin M) (Fin k)).trans
    ((finProdFinEquiv.trans (finCongr (Nat.mul_comm k M))).trans finProdFinEquiv.symm)

/-- Cyclic interleaver on `Fin M × Fin k` shifting linearized positions by `s (mod M * k)` via
`TauCeti.cyclicShiftPerm`. -/
def cyclicInterleaver (M k s : ℕ) : Equiv.Perm (Fin M × Fin k) :=
  finProdFinEquiv.trans (((cyclicShiftPerm (M * k)) ^ s).trans finProdFinEquiv.symm)

/-- Diagonal / helical interleaver on `Fin M × Fin k` (`0 < M`), shifting row index `m` by column
index `j (mod M)` so each sub-block spreads across distinct rows. -/
def diagonalInterleaver {M : ℕ} (hM : 0 < M) (k : ℕ) : Equiv.Perm (Fin M × Fin k) where
  toFun p := (⟨(p.1.val + p.2.val) % M, Nat.mod_lt _ hM⟩, p.2)
  invFun p := (⟨(p.1.val + (M - p.2.val % M)) % M, Nat.mod_lt _ hM⟩, p.2)
  left_inv := fun ⟨m, j⟩ ↦ by
    refine Prod.ext (Fin.ext ?_) rfl
    dsimp only
    have hlt : j.val % M < M := Nat.mod_lt _ hM
    rw [Nat.mod_add_mod]
    have hdm := Nat.div_add_mod j.val M
    have hmul : (j.val / M + 1) * M = M * (j.val / M) + M := by ring
    have heq : m.val + j.val + (M - j.val % M) = m.val + (j.val / M + 1) * M := by omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt m.isLt]
  right_inv := fun ⟨m, j⟩ ↦ by
    refine Prod.ext (Fin.ext ?_) rfl
    dsimp only
    have hlt : j.val % M < M := Nat.mod_lt _ hM
    rw [Nat.mod_add_mod]
    have hdm := Nat.div_add_mod j.val M
    have hmul : (j.val / M + 1) * M = M * (j.val / M) + M := by ring
    have heq : m.val + (M - j.val % M) + j.val = m.val + (j.val / M + 1) * M := by omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt m.isLt]

end Interleavers

/-! ### Table 2 Verification, BCH Component Parameters, and Formalization Notes -/

section Table2AndBCH

/-- Parameter verification for `BCH(63, 51, 5)` (`m = 6, t = 2`) using `TauCeti.binaryBCHCode`
(Fig. 4, Section 5, and Table 2 of `paper.md`): for any primitive element `α` of `GaloisField 2 6`
(`orderOf α = 63`), `binaryBCHCode α 2` has dimension `≥ 51`, minimum Hamming distance `≥ 5`, and
(by the Hamming sphere-packing bound) strictly less than `7`. -/
theorem bch_63_51_5_parameters {α : (GaloisField 2 6)ˣ} (hα : orderOf α = 2 ^ 6 - 1) :
    51 ≤ Module.finrank (ZMod 2) (TauCeti.binaryBCHCode α 2) ∧
      5 ≤ (TauCeti.binaryBCHCode α 2 : Set (Fin (2 ^ 6 - 1) → ZMod 2)).hammingMinDist ∧
      (TauCeti.binaryBCHCode α 2 : Set (Fin (2 ^ 6 - 1) → ZMod 2)).hammingMinDist < 7 := by
  have hdim : 51 ≤ Module.finrank (ZMod 2) (TauCeti.binaryBCHCode α 2) := by
    have h := TauCeti.le_finrank_binaryBCHCode (m := 6) (by decide) α 2
    norm_num at h
    exact h
  have hne : TauCeti.binaryBCHCode α 2 ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hdim
    omega
  have hlb : 5 ≤ (TauCeti.binaryBCHCode α 2 : Set (Fin (2 ^ 6 - 1) → ZMod 2)).hammingMinDist :=
    TauCeti.le_hammingMinDist_binaryBCHCode (m := 6) (by decide) hα (by decide) hne
  have hub : (TauCeti.binaryBCHCode α 2 : Set (Fin (2 ^ 6 - 1) → ZMod 2)).hammingMinDist < 7 := by
    by_contra hge
    push Not at hge
    have hsp := TauCeti.sphere_packing_bound
      (C := (TauCeti.binaryBCHCode α 2 : Set (Fin (2 ^ 6 - 1) → ZMod 2))) (t := 3) (Or.inr hge)
    have hnat : Nat.card (TauCeti.binaryBCHCode α 2 : Set (Fin (2 ^ 6 - 1) → ZMod 2)) =
        2 ^ Module.finrank (ZMod 2) (TauCeti.binaryBCHCode α 2) := by
      have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := TauCeti.binaryBCHCode α 2)
      rw [Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card] at h
      exact h
    rw [hnat, ZMod.card, Fintype.card_fin] at hsp
    have hpow_le : 2 ^ 51 ≤ 2 ^ Module.finrank (ZMod 2) (TauCeti.binaryBCHCode α 2) :=
      Nat.pow_le_pow_right (by decide) hdim
    have hvol : TauCeti.hammingBallVolume 2 (2 ^ 6 - 1) 3 = 41728 := by
      rw [TauCeti.hammingBallVolume_def]
      decide
    rw [hvol] at hsp
    have hmul : 2 ^ 51 * 41728 ≤ 2 ^ (2 ^ 6 - 1) :=
      (Nat.mul_le_mul_right 41728 hpow_le).trans hsp
    have hpow : 2 ^ (2 ^ 6 - 1) = 2 ^ 51 * 4096 := by norm_num
    rw [hpow] at hmul
    have hle : 41728 ≤ 4096 := Nat.le_of_mul_le_mul_left hmul (by positivity)
    omega
  exact ⟨hdim, hlb, hub⟩

/-- Parameter verification for `BCH(127, 106, 7)` (`m = 7, t = 3`) using `TauCeti.binaryBCHCode`
(Table 2, `paper.md` line 221): dimension `≥ 106` and minimum Hamming distance `≥ 7`. -/
theorem bch_127_106_7_parameters {α : (GaloisField 2 7)ˣ} (hα : orderOf α = 2 ^ 7 - 1) :
    106 ≤ Module.finrank (ZMod 2) (TauCeti.binaryBCHCode α 3) ∧
      7 ≤ (TauCeti.binaryBCHCode α 3 : Set (Fin (2 ^ 7 - 1) → ZMod 2)).hammingMinDist := by
  have hdim : 106 ≤ Module.finrank (ZMod 2) (TauCeti.binaryBCHCode α 3) := by
    have h := TauCeti.le_finrank_binaryBCHCode (m := 7) (by decide) α 3
    norm_num at h
    exact h
  have hne : TauCeti.binaryBCHCode α 3 ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hdim
    omega
  exact ⟨hdim, TauCeti.le_hammingMinDist_binaryBCHCode (m := 7) (by decide) hα (by decide) hne⟩

/-- Parameter verification for `BCH(255, 215, 11)` (`m = 8, t = 5`) using `TauCeti.binaryBCHCode`
(Table 2, `paper.md` line 225): dimension `≥ 215` and minimum Hamming distance `≥ 11`. -/
theorem bch_255_215_11_parameters {α : (GaloisField 2 8)ˣ} (hα : orderOf α = 2 ^ 8 - 1) :
    215 ≤ Module.finrank (ZMod 2) (TauCeti.binaryBCHCode α 5) ∧
      11 ≤ (TauCeti.binaryBCHCode α 5 : Set (Fin (2 ^ 8 - 1) → ZMod 2)).hammingMinDist := by
  have hdim : 215 ≤ Module.finrank (ZMod 2) (TauCeti.binaryBCHCode α 5) := by
    have h := TauCeti.le_finrank_binaryBCHCode (m := 8) (by decide) α 5
    norm_num at h
    exact h
  have hne : TauCeti.binaryBCHCode α 5 ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hdim
    omega
  exact ⟨hdim, TauCeti.le_hammingMinDist_binaryBCHCode (m := 8) (by decide) hα (by decide) hne⟩

/-- **Formalization Note — Table 2 (`paper.md` line 213) vs. Fig. 4 (`paper.md` line 77)**:
by the Hamming sphere-packing bound, no binary linear `[63, 51]` code can have minimum Hamming
distance `≥ 7` (`2^51 * V_2(63, 3) = 2^51 * 41728 > 2^63 = 2^51 * 4096`). Thus `BCH(63, 51, 7)`
in Table 2 is a misprint for `BCH(63, 51, 5)` (as written in Fig. 4, `paper.md` line 77). -/
theorem not_exists_binary_linearCode_63_51_7 :
    ¬ ∃ C : LinearCode (ZMod 2) (Fin 63),
      Module.finrank (ZMod 2) C = 51 ∧
        7 ≤ (C : Set (Fin 63 → ZMod 2)).hammingMinDist := by
  rintro ⟨C, hdim, hd⟩
  have hsp := TauCeti.sphere_packing_bound (C := (C : Set (Fin 63 → ZMod 2))) (t := 3) (Or.inr hd)
  have hnat : Nat.card (C : Set (Fin 63 → ZMod 2)) = 2 ^ 51 := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C)
    rw [hdim, Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card] at h
    exact h
  rw [hnat, ZMod.card, Fintype.card_fin] at hsp
  have hvol : TauCeti.hammingBallVolume 2 63 3 = 41728 := by
    rw [TauCeti.hammingBallVolume_def]
    decide
  rw [hvol] at hsp
  have hpow : 2 ^ 63 = 2 ^ 51 * 4096 := by norm_num
  rw [hpow] at hsp
  have hpos : 0 < 2 ^ 51 := by positivity
  have hle : 41728 ≤ 4096 := Nat.le_of_mul_le_mul_left hsp hpos
  omega

/-- **Formalization Note — Table 2 (`paper.md` line 216)**: for component code `BCH(63, 51)` and
`M = 200`, the GPCB formula `L = M * (n₁ + n₂ - k)` gives `L = 200 * 75 = 15000` (not `14000`,
as misprinted in Table 2 as `GPCB-BCH(14000, 10200)`). -/
theorem gpcbCodewordLen_bch63_51_M200_ne_14000 :
    gpcbCodewordLen 200 51 63 63 = 15000 ∧
      gpcbInfoLen 200 51 = 10200 ∧
      gpcbCodewordLen 200 51 63 63 ≠ 14000 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [gpcbCodewordLen_eq 200 (by decide) (by decide)]
  · rfl
  · rw [gpcbCodewordLen_eq 200 (by decide) (by decide)]
    decide

/-- Verification of all valid `(L, N)` entries in Table 2 (`paper.md` lines 208–231) and
Section 5.1 (`M = 50`, `paper.md` line 268). -/
theorem table2_gpcb_parameters :
    (gpcbCodewordLen 1 51 63 63, gpcbInfoLen 1 51) = (75, 51) ∧
    (gpcbCodewordLen 10 51 63 63, gpcbInfoLen 10 51) = (750, 510) ∧
    (gpcbCodewordLen 50 51 63 63, gpcbInfoLen 50 51) = (3750, 2550) ∧
    (gpcbCodewordLen 100 51 63 63, gpcbInfoLen 100 51) = (7500, 5100) ∧
    (gpcbCodewordLen 200 51 63 63, gpcbInfoLen 200 51) = (15000, 10200) ∧
    (gpcbCodewordLen 1 24 47 47, gpcbInfoLen 1 24) = (70, 24) ∧
    (gpcbCodewordLen 10 24 47 47, gpcbInfoLen 10 24) = (700, 240) ∧
    (gpcbCodewordLen 100 24 47 47, gpcbInfoLen 100 24) = (7000, 2400) ∧
    (gpcbCodewordLen 200 24 47 47, gpcbInfoLen 200 24) = (14000, 4800) ∧
    (gpcbCodewordLen 1 106 127 127, gpcbInfoLen 1 106) = (148, 106) ∧
    (gpcbCodewordLen 10 106 127 127, gpcbInfoLen 10 106) = (1480, 1060) ∧
    (gpcbCodewordLen 100 106 127 127, gpcbInfoLen 100 106) = (14800, 10600) ∧
    (gpcbCodewordLen 200 106 127 127, gpcbInfoLen 200 106) = (29600, 21200) ∧
    (gpcbCodewordLen 1 215 255 255, gpcbInfoLen 1 215) = (295, 215) ∧
    (gpcbCodewordLen 10 215 255 255, gpcbInfoLen 10 215) = (2950, 2150) ∧
    (gpcbCodewordLen 100 215 255 255, gpcbInfoLen 100 215) = (29500, 21500) ∧
    (gpcbCodewordLen 200 215 255 255, gpcbInfoLen 200 215) = (59000, 43000) := by
  decide

end Table2AndBCH

/-! ### Concrete Non-Degenerate Intended-Domain Witness (`[20, 8]` Hamming-Based GPCB Code) -/

section Witness

/-- Parity matrix `P : Matrix (Fin 4) (Fin 3) (ZMod 2)` of the systematic binary `[7, 4, 3]`
Hamming code. -/
@[expose]
def hamming74ParityMatrix : Matrix (Fin 4) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0
    | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1
    | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 1
    | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 1
    | _, _ => 0

/-- Concrete non-degenerate GPCB witness: parallel concatenation of two `[7, 4]` systematic
Hamming codes with `M = 2` sub-blocks and `diagonalInterleaver` yields a genuine `[20, 8]` binary
linear code of rate `2 / 5`, matching the `M = 1` (`[10, 4]`) rate `2 / 5` regardless of `M`. -/
theorem gpcbCode_hamming74_nonvacuity_witness :
    let P := hamming74ParityMatrix
    let π₂ := diagonalInterleaver (by decide : 0 < 2) 4
    let π₁ := Equiv.refl (Fin 1 × Fin 4)
    Module.finrank (ZMod 2) (gpcbCode P P π₂) = 8 ∧
      Fintype.card (GPCBCoord 2 4 3 3) = 20 ∧
      Coding.linearCodeRate (gpcbCode P P π₂) = 2 / 5 ∧
      Coding.linearCodeRate (gpcbCode P P π₂) = Coding.linearCodeRate (gpcbCode P P π₁) := by
  refine ⟨finrank_gpcbCode _ _ _, by rw [card_gpcbCoord_eq], ?_, ?_⟩
  · have h := linearCodeRate_gpcbCode (F := ZMod 2) (M := 2) (k := 4) (n₁ := 7) (n₂ := 7)
      (by decide) (by decide) (by decide) hamming74ParityMatrix hamming74ParityMatrix
      (diagonalInterleaver (by decide : 0 < 2) 4)
    norm_num at h ⊢
    exact h
  · exact linearCodeRate_gpcbCode_indep (F := ZMod 2) (M₁ := 2) (M₂ := 1) (k := 4)
      (n₁ := 7) (n₂ := 7) (by decide) (by decide) (by decide) (by decide)
      hamming74ParityMatrix hamming74ParityMatrix
      (diagonalInterleaver (by decide : 0 < 2) 4) (Equiv.refl (Fin 1 × Fin 4))

end Witness

end Papers.arxiv_1211_2960
