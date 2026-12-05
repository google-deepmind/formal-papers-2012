module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Song, Zhihui Li, "An ideal multi-secret
   sharing scheme based on minimal privileged coalitions", arXiv:1212.5983v1,
   https://arxiv.org/abs/1212.5983v1. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_1212_5983.Algorithm
public import Papers.arxiv_1212_5983.Defs

import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_1212_5983.PrivilegedCoalitions

/-!
# Correctness, Per-Secret Security, and Refutation of Theorem 4.1

Formalizes the information-theoretic analysis of Section 4 (`main.tex:348-384`) of Yun Song and
Zhihui Li, *"An ideal multi-secret sharing scheme based on minimal privileged coalitions"*
(`arXiv:1212.5983`).

## Main results

### Verified parts of Section 4
- `Papers.arxiv_1212_5983.imsssFullDist_correct` and `imsssNonzeroDist_correct`: Definition
  1.1(1) correctness (`H(S_j | A) = 0` for every `A ∈ Γ_j`) holds under both the full-field
  uniform distribution (`F^t`) and the literal nonzero distribution (`(F*)^t`).
- `Papers.arxiv_1212_5983.imsssFullDist_singleSecret_secure` and
  `imsssFullDist_computableSecrets_secure`: under the full-field uniform distribution `F^t`, every
  unauthorized coalition `A ∉ Γ_j` satisfies `H(S_j | A) = H(S_j) = log₂ |F|` and
  `H(S_j | A T_comp(A)) = H(S_j | T_comp(A))`, where `T_comp(A)` is the subset of other secrets
  computable by `A` (the scope actually addressed by the proof at `main.tex:375`).
- `Papers.arxiv_1212_5983.imsssFullDist_perfect_of_two`: in the single-secret degenerate case
  `t = 2` (`m = 1`), `imsssFullDist` satisfies Definition 1.1.
- `Papers.arxiv_1212_5983.imsssFullDist_ideal` and `imsssNonzeroDist_not_ideal`: share-size
  ideality holds for `imsssFullDist` (`|F| = |F|`) and fails for `imsssNonzeroDist`
  (`|F*| = |F| - 1 ≠ |F|`).

### Refutations of Theorem 4.1 (`main.tex:352-353`)
- `Papers.arxiv_1212_5983.theorem_4_1_refuted_full`: for **every** `t ≥ 3`, finite `P` with
  `|P| ≥ t`, finite field `F`, and nonzero track `L : P → F`, the full-field Section 3 scheme
  fails Definition 1.1(2) (choosing `A = {p₁, p₂} ∉ Γ_0` with `L(p₁)^{t-1} ≠ L(p₂)^{t-1}` and
  `T = {S_1, ..., S_{t-2}}` gives `H(S_0 | A T) = 0 < log₂ |F| = H(S_0 | T)`).
- `Papers.arxiv_1212_5983.theorem_4_1_refuted_nonzero`: the same universal refutation holds for
  the literal nonzero distribution `imsssNonzeroDist` (`main.tex:334-338`) for all `t ≥ 3`.
- `Papers.arxiv_1212_5983.imsssNonzeroDist_not_singleSecret_secure` and
  `theorem_4_1_refuted_nonzero_of_two_le`: under the literal nonzero distribution (`0 < s_j,
  a_{t-1} < q`), even single-secret security `H(S_0 | A) = H(S_0)` (`T = ∅`) fails for every
  `t ≥ 2` and every `(t - 1)`-coalition `A`.
- `Papers.arxiv_1212_5983.single_leaked_secret_breaks_security` and
  `example31_refutes_theorem_4_1_single_leaked_secret`: even a single known other secret
  (`|T| = 1`) completely determines `S_0` for a `(t - 1)`-coalition `A ∉ Γ_k`, illustrated on
  Example 3.1 (`t = 5, q = 7, A = {P_1, P_2, P_3, P_4}, T = {S_1}`).
- `Papers.arxiv_1212_5983.theorem_4_1_standing_hypotheses_nonvacuous`: unconditional
  standing-hypothesis non-vacuity witness on Example 3.1 (`t = 5, n = 6, q = 7`).
-/

public section

namespace Papers.arxiv_1212_5983

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability.PMF
open Polynomial

/-! ### Private Entropy Helpers -/

section EntropyHelpers

private theorem conditionalEntropy_map_eq_zero_of_determined {Ω α β : Type*}
    [Finite Ω] [Finite α] [Finite β]
    (p : PMF Ω) (obs : Ω → α) (val : Ω → β)
    (hdet : ∀ x y, obs x = obs y → val x = val y) :
    conditionalEntropy (p.map fun ω ↦ (obs ω, val ω)) = 0 := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let _ : Fintype β := Fintype.ofFinite β
  have hle := conditionalEntropy_map_le_of_determined p obs val (fun _ ↦ False)
    (fun x y _ hxy ↦ hdet x y hxy)
  simp only [↓reduceIte, mul_zero, Finset.sum_const_zero] at hle
  exact le_antisymm hle (conditionalEntropy_nonneg _)

/-- For uniform independent tuples `(s, aLast) ∈ (Fin m → S) × S`, the conditional entropy
`H(S_j | T)` equals `log₂ |S|` whenever `j ∉ T`. -/
private theorem conditionalEntropy_uniform_subsetSecrets {m : ℕ} {S : Type*}
    [Fintype S] [Nonempty S] (j : Fin m) (T : Finset (Fin m)) (hjT : j ∉ T) :
    conditionalEntropy
        ((uniformOfFintype ((Fin m → S) × S)).map fun p ↦ (subsetSecrets T p.1, p.1 j)) =
      Real.logb 2 (Fintype.card S) := by
  classical
  let Rest := {k : Fin m // k ≠ j} → S
  let e : (Rest × S) × S ≃ ((Fin m → S) × S) :=
    { toFun := fun q ↦ (fun k ↦ if h : k = j then q.2 else q.1.1 ⟨k, h⟩, q.1.2)
      invFun := fun p ↦ ((fun k ↦ p.1 k.1, p.2), p.1 j)
      left_inv := fun q ↦ by
        rcases q with ⟨⟨r, a⟩, sj⟩
        apply Prod.ext
        · apply Prod.ext
          · apply _root_.funext
            intro k
            dsimp only
            simp [k.2]
          · rfl
        · simp
      right_inv := fun p ↦ by
        rcases p with ⟨s, a⟩
        apply Prod.ext
        · apply _root_.funext
          intro k
          dsimp only
          split_ifs with h
          · rw [h]
          · rfl
        · rfl }
  have hcomp :
      (uniformOfFintype ((Fin m → S) × S)).map (fun p ↦ (subsetSecrets T p.1, p.1 j)) =
        (uniformOfFintype ((Rest × S) × S)).map
          (fun q ↦ (fun k : T ↦ q.1.1 ⟨k.1, fun h ↦ hjT (h ▸ k.2)⟩, q.2)) := by
    rw [← uniformOfFintype_map_equiv e, PMF.map_comp]
    congr 1
    apply _root_.funext
    intro q
    apply Prod.ext
    · apply _root_.funext
      intro k
      have hk : k.1 ≠ j := fun h ↦ hjT (h ▸ k.2)
      simp [e, hk]
    · simp [e]
  rw [hcomp]
  let f : Rest × S → ((k : T) → S) := fun q k ↦ q.1 ⟨k.1, fun h ↦ hjT (h ▸ k.2)⟩
  have hbind :
      (uniformOfFintype ((Rest × S) × S)).map (fun q ↦ (f q.1, q.2)) =
        ((uniformOfFintype (Rest × S)).map f).bind fun t ↦
          (uniformOfFintype S).map (t, ·) := by
    rw [← uniformOfFintype_prod (Rest × S) S, PMF.map_bind, PMF.bind_map]
    congr 1
    apply _root_.funext
    intro q
    simp only [PMF.map_comp, Function.comp_def]
  rw [hbind, conditionalEntropy_bind_pair]
  simp only [entropy_uniform, ← Finset.sum_mul, sum_toReal, one_mul]

/-- Marginal entropy of `S_j` under `uniformOfFintype ((Fin m → S) × S)` equals `log₂ |S|`. -/
private theorem entropy_uniform_secret_coord {m : ℕ} {S : Type*}
    [Fintype S] [Nonempty S] (j : Fin m) :
    entropy ((uniformOfFintype ((Fin m → S) × S)).map fun p ↦ p.1 j) =
      Real.logb 2 (Fintype.card S) := by
  classical
  have h := conditionalEntropy_uniform_subsetSecrets (m := m) (S := S) j ∅ (by simp)
  have hconst : (uniformOfFintype ((Fin m → S) × S)).map (fun p ↦ (subsetSecrets ∅ p.1, p.1 j)) =
      ((uniformOfFintype ((Fin m → S) × S)).map fun p ↦ p.1 j).map
        (fun sj ↦ ((fun k : (∅ : Finset (Fin m)) ↦ (False.elim (Finset.notMem_empty k.1 k.2))),
          sj)) := by
    rw [PMF.map_comp]
    congr 1
    apply _root_.funext
    intro p
    apply Prod.ext
    · apply _root_.funext
      intro k
      exact False.elim (Finset.notMem_empty k.1 k.2)
    · rfl
  rw [hconst, conditionalEntropy_map_const] at h
  exact h

end EntropyHelpers

/-! ### Verified Parts of Section 4: Correctness, Ideality, and Per-Secret Security -/

section PositiveResults

/-- **Section 4 Part (1) — Correctness for `imsssFullDist`** (`main.tex:356-372`):
for every `t ≥ 2`, nonzero track `L : P → F`, secret index `j : Fin (t - 1)`, and authorized
coalition `A ∈ Γ_j`, we have `H(S_j | A) = 0`. -/
theorem imsssFullDist_correct {F P : Type*} [Field F] [Fintype F] [Finite P]
    {t : ℕ} (ht : 2 ≤ t) {L : P → F} (hL : IsNonzeroTrack L)
    (j : Fin (t - 1)) {A : Finset P} (hA : (imsssAccessStructure t L j).authorized A) :
    condEntropySecretGivenCoalition (imsssFullDist t L) j A = 0 := by
  have hRec : CanReconstructCoeff t (liftSecretIdx j) (fun i : A ↦ L i.1) :=
    (imsssAccessStructure_authorized_iff ht hL j A).mp hA
  rw [imsssFullDist_eq_map, condEntropySecretGivenCoalition_map]
  refine conditionalEntropy_map_eq_zero_of_determined _ _ _ fun x y hxy ↦ ?_
  have hmul :
      (trackMatrix (fun i : A ↦ L i.1) t).mulVec (imsssCoeffTuple t x.1 x.2) =
        (trackMatrix (fun i : A ↦ L i.1) t).mulVec (imsssCoeffTuple t y.1 y.2) := by
    ext i
    have hi := congrFun hxy i
    simp only [coalitionShares_apply, imsssShare_eq_mulVec] at hi
    simpa only [trackMatrix_mulVec_apply] using hi
  have hj := (canReconstructCoeff_iff t (liftSecretIdx j) _).mp hRec _ _ hmul
  simpa only [imsssCoeffTuple_liftSecretIdx] using hj

/-- **Section 4 Part (1) — Correctness for `imsssNonzeroDist`** (`main.tex:356-372`):
Definition 1.1(1) correctness (`H(S_j | A) = 0`) also holds under the literal nonzero distribution
`imsssNonzeroDist`. -/
theorem imsssNonzeroDist_correct {F P : Type*} [Field F] [Finite F] [Finite P]
    {t : ℕ} (ht : 2 ≤ t) {L : P → F} (hL : IsNonzeroTrack L)
    (j : Fin (t - 1)) {A : Finset P} (hA : (imsssAccessStructure t L j).authorized A) :
    condEntropySecretGivenCoalition (imsssNonzeroDist t L) j A = 0 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hRec : CanReconstructCoeff t (liftSecretIdx j) (fun i : A ↦ L i.1) :=
    (imsssAccessStructure_authorized_iff ht hL j A).mp hA
  rw [imsssNonzeroDist_eq_map, condEntropySecretGivenCoalition_map]
  refine conditionalEntropy_map_eq_zero_of_determined _ _ _ fun x y hxy ↦ ?_
  have hmul :
      (trackMatrix (fun i : A ↦ L i.1) t).mulVec
          (imsssCoeffTuple t (fun k ↦ (x.1 k : F)) (x.2 : F)) =
        (trackMatrix (fun i : A ↦ L i.1) t).mulVec
          (imsssCoeffTuple t (fun k ↦ (y.1 k : F)) (y.2 : F)) := by
    ext i
    have hi := congrFun hxy i
    simp only [coalitionShares_apply, imsssShare_eq_mulVec] at hi
    simpa only [trackMatrix_mulVec_apply] using hi
  have hj := (canReconstructCoeff_iff t (liftSecretIdx j) _).mp hRec _ _ hmul
  simp only [imsssCoeffTuple_liftSecretIdx] at hj
  exact Units.ext hj

/-- Share-size ideality holds for the full-field scheme `imsssFullDist` (`main.tex:299, 380`). -/
theorem imsssFullDist_ideal {F P : Type*} [Fintype F] (t : ℕ) :
    IsIdealMSSS P (t - 1) (fun _ ↦ F) (fun _ ↦ F) := by
  rw [isIdealMSSS_iff]
  intro _ _
  rfl

/-- Under the literal nonzero secret space `F*` (`main.tex:334-336`), share-size ideality fails
whenever `t ≥ 2` and `P` is nonempty, since `|F*| = |F| - 1 ≠ |F|`. -/
theorem imsssNonzeroDist_not_ideal {F P : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Nonempty P] {t : ℕ} (ht : 2 ≤ t) :
    ¬ IsIdealMSSS P (t - 1) (fun _ ↦ Fˣ) (fun _ ↦ F) := by
  rw [isIdealMSSS_iff]
  intro hIdeal
  obtain ⟨p⟩ := ‹Nonempty P›
  have hEq := hIdeal ⟨0, by omega⟩ p
  rw [Fintype.card_units] at hEq
  have hpos : 0 < Fintype.card F := Fintype.card_pos
  omega

/-- **Per-secret security (`T = ∅`) under `imsssFullDist`** (`main.tex:375`):
for every `t ≥ 2`, nonzero track `L : P → F`, secret index `j : Fin (t - 1)`, and unauthorized
coalition `A ∉ Γ_j`, the coalition's shares reveal zero information about `S_j` alone:
`H(S_j | A) = H(S_j) = log₂ |F|`. -/
theorem imsssFullDist_singleSecret_secure {F P : Type*} [Field F] [Fintype F] [Finite P]
    {t : ℕ} (ht : 2 ≤ t) {L : P → F} (hL : IsNonzeroTrack L) (j : Fin (t - 1)) {A : Finset P}
    (hA : ¬ (imsssAccessStructure t L j).authorized A) :
    condEntropySecretGivenCoalition (imsssFullDist t L) j A =
      entropy ((imsssFullDist t L).map fun x ↦ x.1 j) := by
  classical
  have hNotRec : ¬ CanReconstructCoeff t (liftSecretIdx j) (fun i : A ↦ L i.1) := by
    rwa [← imsssAccessStructure_authorized_iff ht hL j A]
  rw [canReconstructCoeff_iff_ker] at hNotRec
  push Not at hNotRec
  obtain ⟨v, hv_ker, hvj_ne⟩ := hNotRec
  let w : Fin t → F := (v (liftSecretIdx j))⁻¹ • v
  have hw_ker : (trackMatrix (fun i : A ↦ L i.1) t).mulVec w = 0 := by
    simp only [w, Matrix.mulVec_smul, hv_ker, smul_zero]
  have hwj : w (liftSecretIdx j) = 1 := by
    simp only [w, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hvj_ne]
  -- Parametrize `Fin t → F` by `{a // a j = 0} × F` via `(a₀, c) ↦ a₀ + c • w`.
  let ZeroAt := {a : Fin t → F // a (liftSecretIdx j) = 0}
  have : Nonempty ZeroAt := ⟨⟨0, rfl⟩⟩
  let eSplit : (ZeroAt × F) ≃ (Fin t → F) :=
    { toFun := fun q ↦ q.1.1 + q.2 • w
      invFun := fun a ↦ (⟨a - a (liftSecretIdx j) • w, by simp [hwj]⟩, a (liftSecretIdx j))
      left_inv := fun q ↦ by
        rcases q with ⟨⟨a₀, ha₀⟩, c⟩
        apply Prod.ext
        · apply Subtype.ext
          simp [ha₀, hwj]
        · simp [ha₀, hwj]
      right_inv := fun a ↦ by
        ext ν
        simp }
  let eCoeff : ((Fin (t - 1) → F) × F) ≃ (ZeroAt × F) :=
    (imsssCoeffEquiv t (by omega)).trans eSplit.symm
  have hEq_coeff : ∀ q : ZeroAt × F,
      imsssCoeffTuple t (eCoeff.symm q).1 (eCoeff.symm q).2 = q.1.1 + q.2 • w := by
    intro q
    rw [← imsssCoeffEquiv_apply t (by omega)]
    change (imsssCoeffEquiv t (by omega)) ((imsssCoeffEquiv t (by omega)).symm (eSplit q)) =
      eSplit q
    exact (imsssCoeffEquiv t (by omega)).apply_symm_apply (eSplit q)
  have hLHS :
      condEntropySecretGivenCoalition (imsssFullDist t L) j A =
        Real.logb 2 (Fintype.card F) := by
    rw [imsssFullDist_eq_map, condEntropySecretGivenCoalition_map]
    let f : ZeroAt → ((i : A) → F) :=
      fun a₀ i ↦ (trackMatrix (fun k : A ↦ L k.1) t).mulVec a₀.1 i
    have hmap :
        (uniformOfFintype ((Fin (t - 1) → F) × F)).map
            (fun p ↦ (coalitionShares A (imsssShare t L p.1 p.2), p.1 j)) =
          (uniformOfFintype (ZeroAt × F)).map (fun q ↦ (f q.1, q.2)) := by
      rw [← uniformOfFintype_map_equiv eCoeff.symm, PMF.map_comp]
      congr 1
      apply _root_.funext
      intro q
      apply Prod.ext
      · apply _root_.funext
        intro i
        simp only [Function.comp_apply, coalitionShares_apply, imsssShare_eq_mulVec]
        have htm : (trackMatrix L t).mulVec
            (imsssCoeffTuple t (eCoeff.symm q).1 (eCoeff.symm q).2) i.1 =
            (trackMatrix (fun k : A ↦ L k.1) t).mulVec
              (imsssCoeffTuple t (eCoeff.symm q).1 (eCoeff.symm q).2) i := by
          rw [trackMatrix_mulVec_apply, trackMatrix_mulVec_apply]
        rw [htm, hEq_coeff q, Matrix.mulVec_add, Matrix.mulVec_smul, hw_ker, smul_zero, add_zero]
      · have hj := congrFun (hEq_coeff q) (liftSecretIdx j)
        simp only [imsssCoeffTuple_liftSecretIdx, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          q.1.2, hwj, mul_one, zero_add] at hj
        exact hj
    rw [hmap]
    have hbind :
        (uniformOfFintype (ZeroAt × F)).map (fun q ↦ (f q.1, q.2)) =
          ((uniformOfFintype ZeroAt).map f).bind fun y ↦ (uniformOfFintype F).map (y, ·) := by
      rw [← uniformOfFintype_prod ZeroAt F, PMF.map_bind, PMF.bind_map]
      congr 1
      apply _root_.funext
      intro q
      simp only [PMF.map_comp, Function.comp_def]
    rw [hbind, conditionalEntropy_bind_pair]
    simp only [entropy_uniform, ← Finset.sum_mul, sum_toReal, one_mul]
  have hRHS :
      entropy ((imsssFullDist t L).map fun x ↦ x.1 j) = Real.logb 2 (Fintype.card F) := by
    rw [imsssFullDist_eq_map, PMF.map_comp]
    exact entropy_uniform_secret_coord j
  rw [hLHS, hRHS]

/-- The set `T_comp(A)` of other secrets (`k ≠ j`) that coalition `A` can compute from its own
shares (`main.tex:375`: "where `T` denotes the secrets that `A` can compute"). -/
noncomputable def computableOtherSecrets {F P : Type*} [CommRing F]
    (t : ℕ) (L : P → F) (j : Fin (t - 1)) (A : Finset P) :
    Finset (Fin (t - 1)) :=
  @Finset.filter _ (fun k ↦ k ≠ j ∧ (imsssAccessStructure t L k).authorized A)
    (Classical.decPred _) Finset.univ

/-- Membership characterization for `computableOtherSecrets`. -/
theorem mem_computableOtherSecrets {F P : Type*} [CommRing F]
    (t : ℕ) (L : P → F) (j : Fin (t - 1)) (A : Finset P) (k : Fin (t - 1)) :
    k ∈ computableOtherSecrets t L j A ↔
      k ≠ j ∧ (imsssAccessStructure t L k).authorized A := by
  simp [computableOtherSecrets]

/-- **Weakened security matching `main.tex:375`**: under `imsssFullDist`, for any `A ∉ Γ_j`,
letting `T = computableOtherSecrets t L j A` be the secrets that `A` can compute from its own
shares, we have `H(S_j | A T) = H(S_j | T)`. -/
theorem imsssFullDist_computableSecrets_secure {F P : Type*} [Field F] [Fintype F] [Finite P]
    {t : ℕ} (ht : 2 ≤ t) {L : P → F} (hL : IsNonzeroTrack L) (j : Fin (t - 1)) {A : Finset P}
    (hA : ¬ (imsssAccessStructure t L j).authorized A) :
    condEntropySecretGivenCoalitionAndSubset (imsssFullDist t L) j A
        (computableOtherSecrets t L j A) =
      condEntropySecretGivenSubset (imsssFullDist t L) j (computableOtherSecrets t L j A) := by
  classical
  set T := computableOtherSecrets t L j A
  have hjT : j ∉ T := by
    simp [T, computableOtherSecrets]
  have hT_det : ∀ x y : (Fin (t - 1) → F) × F,
      coalitionShares A (imsssShare t L x.1 x.2) = coalitionShares A (imsssShare t L y.1 y.2) →
        subsetSecrets T x.1 = subsetSecrets T y.1 := by
    intro x y hxy
    apply _root_.funext
    intro k
    have hk_auth : (imsssAccessStructure t L k.1).authorized A := by
      have hk := k.2
      simp only [T, computableOtherSecrets, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact hk.2
    have hRec := (imsssAccessStructure_authorized_iff ht hL k.1 A).mp hk_auth
    have hmul :
        (trackMatrix (fun i : A ↦ L i.1) t).mulVec (imsssCoeffTuple t x.1 x.2) =
          (trackMatrix (fun i : A ↦ L i.1) t).mulVec (imsssCoeffTuple t y.1 y.2) := by
      ext i
      have hi := congrFun hxy i
      simp only [coalitionShares_apply, imsssShare_eq_mulVec] at hi
      simpa only [trackMatrix_mulVec_apply] using hi
    have hkEq := (canReconstructCoeff_iff t (liftSecretIdx k.1) _).mp hRec _ _ hmul
    simpa only [subsetSecrets_apply, imsssCoeffTuple_liftSecretIdx] using hkEq
  let shareA : ((Fin (t - 1) → F) × F) → ((i : A) → F) :=
    fun p ↦ coalitionShares A (imsssShare t L p.1 p.2)
  let g : ((i : A) → F) → ((k : T) → F) := fun y ↦
    if h : ∃ p, shareA p = y then subsetSecrets T h.choose.1 else fun _ ↦ 0
  have hg_eq : ∀ p : (Fin (t - 1) → F) × F, g (shareA p) = subsetSecrets T p.1 := by
    intro p
    have hex : ∃ p', shareA p' = shareA p := ⟨p, rfl⟩
    simp only [g, hex, ↓reduceDIte]
    exact hT_det hex.choose p hex.choose_spec
  have hLHS :
      condEntropySecretGivenCoalitionAndSubset (imsssFullDist t L) j A T =
        condEntropySecretGivenCoalition (imsssFullDist t L) j A := by
    rw [imsssFullDist_eq_map, condEntropySecretGivenCoalitionAndSubset_map,
      condEntropySecretGivenCoalition_map, conditionalEntropy, conditionalEntropy]
    have h1 :
        ((uniformOfFintype ((Fin (t - 1) → F) × F)).map
            fun p ↦ ((shareA p, subsetSecrets T p.1), p.1 j)) =
          ((uniformOfFintype ((Fin (t - 1) → F) × F)).map fun p ↦ (shareA p, p.1 j)).map
            fun pair ↦ ((pair.1, g pair.1), pair.2) := by
      rw [PMF.map_comp]
      congr 1
      apply _root_.funext
      intro p
      exact Prod.ext (Prod.ext rfl (hg_eq p).symm) rfl
    have h2 :
        (((uniformOfFintype ((Fin (t - 1) → F) × F)).map
            fun p ↦ ((shareA p, subsetSecrets T p.1), p.1 j)).map Prod.fst) =
          (((uniformOfFintype ((Fin (t - 1) → F) × F)).map
              fun p ↦ (shareA p, p.1 j)).map Prod.fst).map fun y ↦ (y, g y) := by
      rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
      congr 1
      apply _root_.funext
      intro p
      exact Prod.ext rfl (hg_eq p).symm
    have hinj1 : Function.Injective (fun pair : ((i : A) → F) × F ↦ ((pair.1, g pair.1), pair.2)) :=
      fun _ _ h ↦ Prod.ext (congrArg (fun z ↦ z.1.1) h) (congrArg (fun z ↦ z.2) h)
    have hinj2 : Function.Injective (fun y : (i : A) → F ↦ (y, g y)) :=
      fun _ _ h ↦ congrArg Prod.fst h
    rw [h1, entropy_map_of_injective _ hinj1]
    rw [← h1, h2, entropy_map_of_injective _ hinj2]
  have hRHS :
      condEntropySecretGivenSubset (imsssFullDist t L) j T = Real.logb 2 (Fintype.card F) := by
    rw [imsssFullDist_eq_map, condEntropySecretGivenSubset_map]
    exact conditionalEntropy_uniform_subsetSecrets j T hjT
  rw [hLHS, imsssFullDist_singleSecret_secure ht hL j hA, hRHS, imsssFullDist_eq_map, PMF.map_comp]
  exact entropy_uniform_secret_coord j

/-- Degenerate single-secret case (`t = 2`, `m = 1`): `imsssFullDist` satisfies Definition 1.1
because there are no other secrets (`T = ∅` is the only subset avoiding `j`). -/
theorem imsssFullDist_perfect_of_two {F P : Type*} [Field F] [Fintype F] [Finite P]
    {L : P → F} (hL : IsNonzeroTrack L) :
    IsPerfectMSSS (imsssAccessStructure 2 L) (imsssFullDist 2 L) := by
  rw [isPerfectMSSS_iff]
  refine ⟨fun j A hA ↦ imsssFullDist_correct (by decide) hL j hA, fun j A hA T hjT ↦ ?_⟩
  have hTempty : T = ∅ := by
    ext k
    simp only [Finset.notMem_empty, iff_false]
    intro hk
    have hkj : k = j := Fin.ext (by omega)
    exact hjT (hkj ▸ hk)
  subst hTempty
  have hcomp : computableOtherSecrets 2 L j A = ∅ := by
    ext k
    simp only [computableOtherSecrets, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_and]
    intro hne
    exact absurd (Fin.ext (by omega)) hne
  rw [← hcomp]
  exact imsssFullDist_computableSecrets_secure (by decide) hL j hA

end PositiveResults

/-! ### Refutations of Theorem 4.1 (`main.tex:352-353`) -/

section Refutations

variable {F P : Type*} [Field F]

/-- Over a field `F`, any injective track `L : P → F` with `t ≤ |P|` and `t ≥ 3` contains two
distinct participants `p₁ ≠ p₂` whose `(t - 1)`-th powers `L p₁ ^ (t - 1)` and `L p₂ ^ (t - 1)`
differ. -/
private theorem exists_ne_pow_pred_of_card_ge [Fintype P] {t : ℕ} (ht : 3 ≤ t)
    (htP : t ≤ Fintype.card P) {L : P → F} (hL : IsTrack L) :
    ∃ p₁ p₂ : P, p₁ ≠ p₂ ∧ L p₁ ^ (t - 1) ≠ L p₂ ^ (t - 1) := by
  classical
  have hPpos : 0 < Fintype.card P := by omega
  have : Nonempty P := Fintype.card_pos_iff.mp hPpos
  obtain ⟨p₁⟩ := ‹Nonempty P›
  by_contra hall
  push Not at hall
  have hconst : ∀ p : P, L p ^ (t - 1) = L p₁ ^ (t - 1) := by
    intro p
    by_cases hp : p₁ = p
    · rw [hp]
    · exact (hall p₁ p hp).symm
  let f : F[X] := X ^ (t - 1) - C (L p₁ ^ (t - 1))
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hc := congrArg (fun g : F[X] ↦ g.coeff (t - 1)) hf0
    have ht1 : t - 1 ≠ 0 := by omega
    simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_C, ht1,
      ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hc
    exact one_ne_zero hc
  have hf_natDeg : f.natDegree ≤ t - 1 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    simp
  have hsub : (Finset.univ.image L).val ≤ f.roots := by
    refine (Multiset.le_iff_subset (Finset.univ.image L).nodup).mpr fun x hx ↦ ?_
    rw [Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hx)
    simp [f, hconst p]
  have hcard_le : (Finset.univ.image L).card ≤ t - 1 := by
    calc
      (Finset.univ.image L).card = (Finset.univ.image L).val.card := rfl
      _ ≤ f.roots.card := Multiset.card_le_card hsub
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ ≤ t - 1 := hf_natDeg
  rw [Finset.card_image_of_injective _ hL.injective, Finset.card_univ] at hcard_le
  omega

/-- Algebraic core of the Theorem 4.1 refutation: knowing all `t - 2` secrets other than `s_0`
together with the shares of any two participants `p₁, p₂` satisfying `L(p₁)^{t-1} ≠ L(p₂)^{t-1}`
uniquely determines `s_0`. -/
private theorem two_shares_and_other_secrets_determine_s0 {t : ℕ} (ht : 3 ≤ t) (L : P → F)
    {p₁ p₂ : P} (hpow : L p₁ ^ (t - 1) ≠ L p₂ ^ (t - 1))
    (s s' : Fin (t - 1) → F) (aLast aLast' : F)
    (hy₁ : imsssShare t L s aLast p₁ = imsssShare t L s' aLast' p₁)
    (hy₂ : imsssShare t L s aLast p₂ = imsssShare t L s' aLast' p₂)
    (hT : ∀ k : Fin (t - 1), k ≠ ⟨0, by omega⟩ → s k = s' k) :
    s ⟨0, by omega⟩ = s' ⟨0, by omega⟩ := by
  have hdiff : ∀ p : P,
      imsssShare t L s aLast p = imsssShare t L s' aLast' p →
        (s ⟨0, by omega⟩ - s' ⟨0, by omega⟩) +
          (aLast - aLast') * L p ^ (t - 1) = 0 := by
    intro p hyp
    have hyp' : ∑ ν : Fin t, imsssCoeffTuple t s aLast ν * L p ^ (ν : ℕ) =
        ∑ ν : Fin t, imsssCoeffTuple t s' aLast' ν * L p ^ (ν : ℕ) := by
      have h1 := congrFun (imsssShare_eq_mulVec t L s aLast) p
      have h2 := congrFun (imsssShare_eq_mulVec t L s' aLast') p
      rw [trackMatrix_mulVec_apply, eval_schemePoly] at h1 h2
      rw [← h1, ← h2]
      exact hyp
    have hsub : ∑ ν : Fin t, (imsssCoeffTuple t s aLast ν - imsssCoeffTuple t s' aLast' ν) *
        L p ^ (ν : ℕ) = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, hyp', sub_self]
    let j0 : Fin t := ⟨0, by omega⟩
    let jLast : Fin t := ⟨t - 1, by omega⟩
    have hj0_ne : j0 ≠ jLast := by
      intro hEq
      have hv := congrArg Fin.val hEq
      dsimp only [j0, jLast] at hv
      omega
    have hpair : ∑ ν : Fin t, (imsssCoeffTuple t s aLast ν - imsssCoeffTuple t s' aLast' ν) *
        L p ^ (ν : ℕ) =
        (imsssCoeffTuple t s aLast j0 - imsssCoeffTuple t s' aLast' j0) * L p ^ (j0 : ℕ) +
        (imsssCoeffTuple t s aLast jLast - imsssCoeffTuple t s' aLast' jLast) *
          L p ^ (jLast : ℕ) := by
      classical
      rw [← Finset.sum_subset (s₁ := ({j0, jLast} : Finset (Fin t))) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hj0_ne]
      · intro ν _ hν
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hν
        have hlt : ν.1 < t - 1 := by
          have h1 := ν.2
          have h2 : ν.1 ≠ t - 1 := fun heq ↦ hν.2 (Fin.ext heq)
          omega
        have hkEq : ν = liftSecretIdx ⟨ν.1, hlt⟩ := Fin.ext (by simp)
        have hne0 : (⟨ν.1, hlt⟩ : Fin (t - 1)) ≠ ⟨0, by omega⟩ := fun heq ↦
          hν.1 (Fin.ext (congrArg (Fin.val : Fin (t - 1) → ℕ) heq))
        rw [hkEq, imsssCoeffTuple_liftSecretIdx, imsssCoeffTuple_liftSecretIdx, hT _ hne0,
          sub_self, zero_mul]
    rw [hpair] at hsub
    have hj0_eq : j0 = liftSecretIdx (t := t) ⟨0, by omega⟩ := Fin.ext (by simp [j0])
    rw [hj0_eq, imsssCoeffTuple_liftSecretIdx, imsssCoeffTuple_liftSecretIdx] at hsub
    have hlast_eq : jLast = ⟨t - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := rfl
    rw [hlast_eq, imsssCoeffTuple_last (by omega), imsssCoeffTuple_last (by omega)] at hsub
    simpa only [liftSecretIdx_val, pow_zero, mul_one] using hsub
  have heq₁ := hdiff p₁ hy₁
  have heq₂ := hdiff p₂ hy₂
  have hmul : (aLast - aLast') * (L p₁ ^ (t - 1) - L p₂ ^ (t - 1)) = 0 := by
    linear_combination heq₁ - heq₂
  have haEq : aLast - aLast' = 0 :=
    (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hpow)
  rw [haEq, zero_mul, add_zero] at heq₁
  exact sub_eq_zero.mp heq₁

/-- **Universal Refutation of Theorem 4.1 (full-field distribution)** (`main.tex:352-353`):
For every `t ≥ 3`, finite participant set `P` with `|P| ≥ t`, finite field `F`, and nonzero track
`L : P → F`, the Section 3 scheme with uniform coefficients in `F^t` is **not** a perfect
multi-secret sharing scheme in the sense of Definition 1.1 (`main.tex:152-168`). -/
theorem theorem_4_1_refuted_full [Fintype F] [Fintype P]
    {t : ℕ} (ht : 3 ≤ t) (htP : t ≤ Fintype.card P) {L : P → F} (hL : IsNonzeroTrack L) :
    ¬ IsPerfectMSSS (imsssAccessStructure t L) (imsssFullDist t L) := by
  classical
  intro hPerf
  obtain ⟨p₁, p₂, hpne, hpow⟩ := exists_ne_pow_pred_of_card_ge ht htP hL.isTrack
  let A : Finset P := {p₁, p₂}
  let j₀ : Fin (t - 1) := ⟨0, by omega⟩
  let T : Finset (Fin (t - 1)) := Finset.univ.erase j₀
  have hAcard : A.card < t := by
    rw [Finset.card_pair hpne]
    omega
  have hNotAuth : ¬ (imsssAccessStructure t L j₀).authorized A := by
    rw [imsssAccessStructure_authorized_iff (by omega) hL j₀ A]
    have hjEq : liftSecretIdx j₀ = ⟨0, by omega⟩ := Fin.ext (by simp [j₀])
    rw [hjEq]
    exact ((isAdmissibleTrack_iff t ⟨0, by omega⟩ L).mp
      (isAdmissibleTrack_zero (by omega) hL)).2 A hAcard
  have hjT : j₀ ∉ T := Finset.notMem_erase j₀ Finset.univ
  have hSec := ((isPerfectMSSS_iff _ _).mp hPerf).2 j₀ A hNotAuth T hjT
  have hLHS : condEntropySecretGivenCoalitionAndSubset (imsssFullDist t L) j₀ A T = 0 := by
    rw [imsssFullDist_eq_map, condEntropySecretGivenCoalitionAndSubset_map]
    refine conditionalEntropy_map_eq_zero_of_determined _ _ _ fun x y hxy ↦ ?_
    have hshares := (Prod.mk.inj hxy).1
    have hsecrets := (Prod.mk.inj hxy).2
    have hy₁ : imsssShare t L x.1 x.2 p₁ = imsssShare t L y.1 y.2 p₁ := by
      have h := congrFun hshares ⟨p₁, Finset.mem_insert_self p₁ {p₂}⟩
      simpa only [coalitionShares_apply] using h
    have hy₂ : imsssShare t L x.1 x.2 p₂ = imsssShare t L y.1 y.2 p₂ := by
      have h := congrFun hshares ⟨p₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂)⟩
      simpa only [coalitionShares_apply] using h
    have hT' : ∀ k : Fin (t - 1), k ≠ j₀ → x.1 k = y.1 k := fun k hk ↦ by
      have h := congrFun hsecrets ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
      simpa only [subsetSecrets_apply] using h
    exact two_shares_and_other_secrets_determine_s0 ht L hpow x.1 y.1 x.2 y.2 hy₁ hy₂ hT'
  have hRHS : condEntropySecretGivenSubset (imsssFullDist t L) j₀ T =
      Real.logb 2 (Fintype.card F) := by
    rw [imsssFullDist_eq_map, condEntropySecretGivenSubset_map]
    exact conditionalEntropy_uniform_subsetSecrets j₀ T hjT
  rw [hLHS, hRHS] at hSec
  have hcardF : 2 ≤ Fintype.card F := by
    have hle := Fintype.card_le_of_injective L hL.injective
    omega
  have hlog_pos : 0 < Real.logb 2 (Fintype.card F) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < Fintype.card F by omega))
  linarith

/-- **Universal Refutation of Theorem 4.1 (literal nonzero distribution)**
(`main.tex:334-338, 352-353`): For every `t ≥ 3`, finite participant set `P` with `|P| ≥ t`,
finite field `F`, and nonzero track `L : P → F`, the literal Section 3.2.2 scheme with
`0 < s_0, ..., s_{t-2}, a_{t-1} < q` (`(F*)^t`) is **not** a perfect multi-secret sharing scheme
in the sense of Definition 1.1 (`main.tex:152-168`). -/
theorem theorem_4_1_refuted_nonzero [Finite F] [Fintype P]
    {t : ℕ} (ht : 3 ≤ t) (htP : t ≤ Fintype.card P) {L : P → F} (hL : IsNonzeroTrack L) :
    ¬ IsPerfectMSSS (imsssAccessStructure t L) (imsssNonzeroDist t L) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  intro hPerf
  obtain ⟨p₁, p₂, hpne, hpow⟩ := exists_ne_pow_pred_of_card_ge ht htP hL.isTrack
  let A : Finset P := {p₁, p₂}
  let j₀ : Fin (t - 1) := ⟨0, by omega⟩
  let T : Finset (Fin (t - 1)) := Finset.univ.erase j₀
  have hAcard : A.card < t := by
    rw [Finset.card_pair hpne]
    omega
  have hNotAuth : ¬ (imsssAccessStructure t L j₀).authorized A := by
    rw [imsssAccessStructure_authorized_iff (by omega) hL j₀ A]
    have hjEq : liftSecretIdx j₀ = ⟨0, by omega⟩ := Fin.ext (by simp [j₀])
    rw [hjEq]
    exact ((isAdmissibleTrack_iff t ⟨0, by omega⟩ L).mp
      (isAdmissibleTrack_zero (by omega) hL)).2 A hAcard
  have hjT : j₀ ∉ T := Finset.notMem_erase j₀ Finset.univ
  have hSec := ((isPerfectMSSS_iff _ _).mp hPerf).2 j₀ A hNotAuth T hjT
  have hLHS : condEntropySecretGivenCoalitionAndSubset (imsssNonzeroDist t L) j₀ A T = 0 := by
    rw [imsssNonzeroDist_eq_map, condEntropySecretGivenCoalitionAndSubset_map]
    refine conditionalEntropy_map_eq_zero_of_determined _ _ _ fun x y hxy ↦ ?_
    have hshares := (Prod.mk.inj hxy).1
    have hsecrets := (Prod.mk.inj hxy).2
    have hy₁ : imsssShare t L (fun k ↦ (x.1 k : F)) (x.2 : F) p₁ =
        imsssShare t L (fun k ↦ (y.1 k : F)) (y.2 : F) p₁ := by
      have h := congrFun hshares ⟨p₁, Finset.mem_insert_self p₁ {p₂}⟩
      simpa only [coalitionShares_apply] using h
    have hy₂ : imsssShare t L (fun k ↦ (x.1 k : F)) (x.2 : F) p₂ =
        imsssShare t L (fun k ↦ (y.1 k : F)) (y.2 : F) p₂ := by
      have h := congrFun hshares ⟨p₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂)⟩
      simpa only [coalitionShares_apply] using h
    have hT' : ∀ k : Fin (t - 1), k ≠ j₀ → (x.1 k : F) = (y.1 k : F) := fun k hk ↦ by
      have h := congrFun hsecrets ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
      simp only [subsetSecrets_apply] at h
      exact congrArg Units.val h
    exact Units.ext (two_shares_and_other_secrets_determine_s0 ht L hpow
      (fun k ↦ (x.1 k : F)) (fun k ↦ (y.1 k : F)) (x.2 : F) (y.2 : F) hy₁ hy₂ hT')
  have hRHS : condEntropySecretGivenSubset (imsssNonzeroDist t L) j₀ T =
      Real.logb 2 (Fintype.card Fˣ) := by
    rw [imsssNonzeroDist_eq_map, condEntropySecretGivenSubset_map]
    exact conditionalEntropy_uniform_subsetSecrets j₀ T hjT
  rw [hLHS, hRHS] at hSec
  have hcardUnits : 2 ≤ Fintype.card Fˣ := by
    have hinjU : Function.Injective (fun p : P ↦ Units.mk0 (L p) (hL.ne_zero p)) :=
      fun p₁ p₂ h ↦ hL.injective (congrArg Units.val h)
    have hle := Fintype.card_le_of_injective _ hinjU
    omega
  have hlog_pos : 0 < Real.logb 2 (Fintype.card Fˣ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < Fintype.card Fˣ by omega))
  linarith

/-- **Failure of even single-secret security (`T = ∅`) under the literal nonzero distribution**
(`main.tex:334-338`): for every `t ≥ 2`, finite participant set `P` with `|P| ≥ t`, finite field
`F`, nonzero track `L : P → F`, and every `(t - 1)`-coalition `A`, `A ∉ Γ_0` yet
`H(S_0 | A) < H(S_0)`. -/
theorem imsssNonzeroDist_not_singleSecret_secure [Finite F] [Fintype P]
    {t : ℕ} (ht : 2 ≤ t) (htP : t ≤ Fintype.card P) {L : P → F} (hL : IsNonzeroTrack L)
    {A : Finset P} (hAcard : A.card = t - 1) :
    ¬ (imsssAccessStructure t L ⟨0, by omega⟩).authorized A ∧
      condEntropySecretGivenCoalition (imsssNonzeroDist t L) ⟨0, by omega⟩ A <
        entropy ((imsssNonzeroDist t L).map fun x ↦ x.1 ⟨0, by omega⟩) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let j₀ : Fin (t - 1) := ⟨0, by omega⟩
  have hNotAuth : ¬ (imsssAccessStructure t L j₀).authorized A := by
    rw [imsssAccessStructure_authorized_iff ht hL j₀ A]
    have hjEq : liftSecretIdx j₀ = ⟨0, by omega⟩ := Fin.ext (by simp [j₀])
    rw [hjEq]
    exact ((isAdmissibleTrack_iff t ⟨0, by omega⟩ L).mp
      (isAdmissibleTrack_zero (by omega) hL)).2 A (by omega)
  refine ⟨hNotAuth, ?_⟩
  let joint : PMF (((i : A) → F) × Fˣ) :=
    (imsssNonzeroDist t L).map fun x ↦ (coalitionShares A x.2, x.1 j₀)
  have hMargSnd : joint.map Prod.snd = (imsssNonzeroDist t L).map fun x ↦ x.1 j₀ := by
    simp [joint, PMF.map_comp, Function.comp_def]
  have hMI_nonneg : 0 ≤ mutualInfo joint := mutualInfo_nonneg joint
  have hMI_eq : mutualInfo joint = entropy (joint.map Prod.snd) - conditionalEntropy joint :=
    mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy joint
  have hle : condEntropySecretGivenCoalition (imsssNonzeroDist t L) j₀ A ≤
      entropy ((imsssNonzeroDist t L).map fun x ↦ x.1 j₀) := by
    rw [condEntropySecretGivenCoalition_eq_conditionalEntropy, ← hMargSnd]
    linarith
  refine lt_of_le_of_ne hle ?_
  intro hEq
  have hMI0 : mutualInfo joint = 0 := by
    rw [hMI_eq, hMargSnd]
    rw [condEntropySecretGivenCoalition_eq_conditionalEntropy] at hEq
    linarith
  have hindep := (mutualInfo_eq_zero_iff joint).mp hMI0
  let e : Fin (t - 1) ≃ A := (Fintype.equivFinOfCardEq (by simp [hAcard])).symm
  let L' : Fin (t - 1) → F := fun k ↦ L (e k).1
  have hL'Track : IsTrack L' := (isTrack_iff L').mpr fun _ _ h ↦
    e.injective (Subtype.ext (hL.injective h))
  let Ppoly : F[X] := vanishingPoly L'
  have hP0_ne : Ppoly.coeff 0 ≠ 0 := by
    rw [coeff_vanishingPoly L' (Nat.zero_le _), Nat.sub_zero, trackEsymm_self]
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hL.ne_zero (e k).1
  have hcardUnits : 2 ≤ Fintype.card Fˣ := by
    have hinjU : Function.Injective (fun p : P ↦ Units.mk0 (L p) (hL.ne_zero p)) :=
      fun p₁ p₂ h ↦ hL.injective (congrArg Units.val h)
    have hleU := Fintype.card_le_of_injective _ hinjU
    omega
  have hexU : ∃ u : Fˣ, (u : F) ≠ Ppoly.coeff 0 := by
    have hnt : Nontrivial Fˣ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u₁, u₂, hne⟩ := exists_pair_ne Fˣ
    by_cases h1 : (u₁ : F) = Ppoly.coeff 0
    · refine ⟨u₂, fun h2 ↦ hne (Units.ext (h1.trans h2.symm))⟩
    · exact ⟨u₁, h1⟩
  obtain ⟨u, hu_ne⟩ := hexU
  let s₀ : Fin (t - 1) → Fˣ := fun k ↦ if k = j₀ then u else 1
  let y : (i : A) → F := coalitionShares A (imsssShare t L (fun k ↦ (s₀ k : F)) (1 : F))
  let s' : Fˣ := Units.mk0 ((u : F) - Ppoly.coeff 0) (sub_ne_zero.mpr hu_ne)
  have hjoint_eq : joint = (uniformOfFintype ((Fin (t - 1) → Fˣ) × Fˣ)).map
      fun p ↦ (coalitionShares A (imsssShare t L (fun k ↦ (p.1 k : F)) (p.2 : F)), p.1 j₀) := by
    simp [joint, imsssNonzeroDist_eq_map, PMF.map_comp, Function.comp_def]
  have hunif_mem : ∀ p : (Fin (t - 1) → Fˣ) × Fˣ,
      p ∈ (uniformOfFintype ((Fin (t - 1) → Fˣ) × Fˣ)).support := fun p ↦ by
    rw [PMF.mem_support_iff, uniformOfFintype_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hy_pos : (joint.map Prod.fst) y ≠ 0 := by
    rw [hjoint_eq, PMF.map_comp]
    refine (PMF.mem_support_iff _ _).mp ((PMF.mem_support_map_iff _ _ _).mpr ?_)
    exact ⟨(s₀, 1), hunif_mem (s₀, 1), rfl⟩
  have hs'_pos : (joint.map Prod.snd) s' ≠ 0 := by
    rw [hjoint_eq, PMF.map_comp]
    refine (PMF.mem_support_iff _ _).mp ((PMF.mem_support_map_iff _ _ _).mpr ?_)
    exact ⟨(fun _ ↦ s', 1), hunif_mem (fun _ ↦ s', 1), rfl⟩
  have hys'_zero : joint (y, s') = 0 := by
    rw [hjoint_eq, PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
    rintro ⟨⟨s₁, aLast₁⟩, _, hpair⟩
    have hyEq := (Prod.mk.inj hpair).1
    have hsEq : s₁ j₀ = s' := (Prod.mk.inj hpair).2
    let a₁ : Fin t → F := imsssCoeffTuple t (fun k ↦ (s₁ k : F)) (aLast₁ : F)
    let a₀ : Fin t → F := imsssCoeffTuple t (fun k ↦ (s₀ k : F)) (1 : F)
    let diffPoly : F[X] := schemePoly (a₁ - a₀)
    have hdiff_eval : ∀ k : Fin (t - 1), diffPoly.eval (L' k) = 0 := by
      intro k
      have hk := congrFun hyEq (e k)
      simp only [y, coalitionShares_apply, imsssShare_eq_mulVec] at hk
      have heval : (trackMatrix L t).mulVec (a₁ - a₀) (e k).1 = 0 := by
        rw [Matrix.mulVec_sub]
        change (trackMatrix L t).mulVec a₁ (e k).1 - (trackMatrix L t).mulVec a₀ (e k).1 = 0
        exact sub_eq_zero.mpr hk
      rwa [trackMatrix_mulVec_apply] at heval
    obtain ⟨q, hq⟩ := (vanishingPoly_dvd_iff hL'Track diffPoly).mpr hdiff_eval
    have hq_const : ∃ c : F, diffPoly = C c * Ppoly := by
      by_cases hq0 : q = 0
      · exact ⟨0, by simp [hq, hq0]⟩
      · have hPdeg : Ppoly.degree = ((t - 1 : ℕ) : WithBot ℕ) := degree_vanishingPoly L'
        have hmul : Ppoly.degree + q.degree < t := by
          rw [← Polynomial.degree_mul, ← hq]
          exact degree_schemePoly_lt (a₁ - a₀)
        rw [hPdeg, Polynomial.degree_eq_natDegree hq0] at hmul
        have hqnat : q.natDegree = 0 := by
          norm_cast at hmul
          omega
        refine ⟨q.coeff 0, ?_⟩
        calc
          diffPoly = Ppoly * q := hq
          _ = Ppoly * C (q.coeff 0) :=
            congrArg (Ppoly * ·) (Polynomial.eq_C_of_natDegree_eq_zero hqnat)
          _ = C (q.coeff 0) * Ppoly := mul_comm _ _
    obtain ⟨c, hc⟩ := hq_const
    have hc0 : diffPoly.coeff 0 = c * Ppoly.coeff 0 := by
      rw [hc, Polynomial.coeff_C_mul]
    have hdiff0 : diffPoly.coeff 0 = -Ppoly.coeff 0 := by
      have hj0eq : (0 : ℕ) = (liftSecretIdx j₀ : ℕ) := by simp [j₀]
      rw [show diffPoly.coeff 0 = diffPoly.coeff (liftSecretIdx j₀ : ℕ) from congrArg _ hj0eq,
        coeff_schemePoly_fin]
      simp only [Pi.sub_apply, a₁, a₀, imsssCoeffTuple_liftSecretIdx, hsEq, s', Units.val_mk0,
        s₀, ↓reduceIte]
      ring
    have hc_eq : c = -1 := by
      have h : c * Ppoly.coeff 0 = (-1) * Ppoly.coeff 0 := by
        rw [← hc0, hdiff0]; ring
      exact mul_right_cancel₀ hP0_ne h
    have hct : diffPoly.coeff (t - 1) = c * Ppoly.coeff (t - 1) := by
      rw [hc, Polynomial.coeff_C_mul]
    have hPt : Ppoly.coeff (t - 1) = 1 := by
      rw [← natDegree_vanishingPoly L', (monic_vanishingPoly L').coeff_natDegree]
    have hdifft : diffPoly.coeff (t - 1) = (aLast₁ : F) - 1 := by
      have ht_eq : t - 1 = (⟨t - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ : Fin t).1 := rfl
      rw [ht_eq, coeff_schemePoly_fin]
      simp only [Pi.sub_apply, a₁, a₀]
      rw [imsssCoeffTuple_last (by omega), imsssCoeffTuple_last (by omega)]
    have haLast0 : (aLast₁ : F) = 0 := by
      rw [hdifft, hc_eq, hPt, mul_one] at hct
      exact sub_eq_zero.mp (by linear_combination hct)
    exact aLast₁.ne_zero haLast0
  have hprod := congrArg (fun μ : PMF (((i : A) → F) × Fˣ) ↦ μ (y, s')) hindep
  rw [bind_map_prodMk_apply, hys'_zero] at hprod
  exact (mul_ne_zero hy_pos hs'_pos) hprod.symm

/-- Corollary: the literal nonzero distribution (`main.tex:334-338`) fails Definition 1.1 for
**all** `t ≥ 2` (even the single-secret threshold case `t = 2`). -/
theorem theorem_4_1_refuted_nonzero_of_two_le [Finite F] [Fintype P]
    {t : ℕ} (ht : 2 ≤ t) (htP : t ≤ Fintype.card P) {L : P → F} (hL : IsNonzeroTrack L) :
    ¬ IsPerfectMSSS (imsssAccessStructure t L) (imsssNonzeroDist t L) := by
  classical
  intro hPerf
  obtain ⟨A, _, hAcard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset P)) (n := t - 1) (by
      rw [Finset.card_univ]; omega)
  obtain ⟨hNotAuth, hlt⟩ := imsssNonzeroDist_not_singleSecret_secure ht htP hL hAcard
  let j₀ : Fin (t - 1) := ⟨0, by omega⟩
  have hSec := ((isPerfectMSSS_iff _ _).mp hPerf).2 j₀ A hNotAuth ∅ (by simp)
  rw [condEntropySecretGivenCoalitionAndSubset_empty, condEntropySecretGivenSubset_empty] at hSec
  linarith

/-- **Single-leaked-secret refutation (`|T| = 1`)**: for any `(t - 1)`-coalition `A` unauthorized
for `S_k` (`k ≠ j`), knowing just the single secret `T = {S_k}` reduces `H(S_j | A, {S_k})` to `0`
while `H(S_j | {S_k}) = log₂ |F|`. -/
theorem single_leaked_secret_breaks_security [Fintype F] [Finite P]
    {t : ℕ} (ht : 3 ≤ t) {L : P → F} (hL : IsNonzeroTrack L)
    {j k : Fin (t - 1)} (hjk : j ≠ k) {A : Finset P} (hAcard : A.card = t - 1)
    (hNotAuthK : ¬ (imsssAccessStructure t L k).authorized A) :
    condEntropySecretGivenCoalitionAndSubset (imsssFullDist t L) j A {k} = 0 ∧
      condEntropySecretGivenSubset (imsssFullDist t L) j {k} = Real.logb 2 (Fintype.card F) := by
  classical
  have hNotRecK : ¬ CanReconstructCoeff t (liftSecretIdx k) (fun i : A ↦ L i.1) := by
    rwa [← imsssAccessStructure_authorized_iff (by omega) hL k A]
  let e : Fin (t - 1) ≃ A := (Fintype.equivFinOfCardEq (by simp [hAcard])).symm
  let L' : Fin (t - 1) → F := fun m ↦ L (e m).1
  have hL'Track : IsTrack L' := (isTrack_iff L').mpr fun _ _ h ↦
    e.injective (Subtype.ext (hL.injective h))
  let Ppoly : F[X] := vanishingPoly L'
  have hPk_ne : Ppoly.coeff (liftSecretIdx k : ℕ) ≠ 0 := by
    intro h0
    apply hNotRecK
    rw [← canReconstructCoeff_comp_equiv t (liftSecretIdx k) (fun i : A ↦ L i.1) e,
      canReconstructCoeff_iff_poly]
    intro f hdeg heval
    obtain ⟨q, rfl⟩ := (vanishingPoly_dvd_iff hL'Track f).mpr heval
    by_cases hq : q = 0
    · simp [hq]
    · have hPdeg : Ppoly.degree = ((t - 1 : ℕ) : WithBot ℕ) := degree_vanishingPoly L'
      have hmul : Ppoly.degree + q.degree < t := by rwa [← Polynomial.degree_mul]
      rw [hPdeg, Polynomial.degree_eq_natDegree hq] at hmul
      have hqnat : q.natDegree = 0 := by
        norm_cast at hmul
        omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hqnat, mul_comm, Polynomial.coeff_C_mul, h0,
        mul_zero]
  constructor
  · rw [imsssFullDist_eq_map, condEntropySecretGivenCoalitionAndSubset_map]
    refine conditionalEntropy_map_eq_zero_of_determined _ _ _ fun x y hxy ↦ ?_
    have hshares := (Prod.mk.inj hxy).1
    have hsec := (Prod.mk.inj hxy).2
    have hkEq : x.1 k = y.1 k := by
      have h := congrFun hsec ⟨k, Finset.mem_singleton_self k⟩
      simpa only [subsetSecrets_apply] using h
    let diffA : Fin t → F := imsssCoeffTuple t x.1 x.2 - imsssCoeffTuple t y.1 y.2
    have hdiff_eval : ∀ m : Fin (t - 1), (schemePoly diffA).eval (L' m) = 0 := by
      intro m
      have hm := congrFun hshares (e m)
      simp only [coalitionShares_apply, imsssShare_eq_mulVec] at hm
      have h0 : (trackMatrix L t).mulVec diffA (e m).1 = 0 := by
        rw [Matrix.mulVec_sub]
        exact sub_eq_zero.mpr hm
      rwa [trackMatrix_mulVec_apply] at h0
    obtain ⟨q, hq⟩ := (vanishingPoly_dvd_iff hL'Track (schemePoly diffA)).mpr hdiff_eval
    have hq0 : q = 0 := by
      by_contra hqne
      have hPdeg : Ppoly.degree = ((t - 1 : ℕ) : WithBot ℕ) := degree_vanishingPoly L'
      have hmul : Ppoly.degree + q.degree < t := by
        rw [← Polynomial.degree_mul, ← hq]
        exact degree_schemePoly_lt diffA
      rw [hPdeg, Polynomial.degree_eq_natDegree hqne] at hmul
      have hqnat : q.natDegree = 0 := by
        norm_cast at hmul
        omega
      have hc0 : q.coeff 0 * Ppoly.coeff (liftSecretIdx k : ℕ) = 0 := by
        have h := congrArg (fun p : F[X] ↦ p.coeff (liftSecretIdx k : ℕ)) hq
        rw [Polynomial.eq_C_of_natDegree_eq_zero hqnat, mul_comm, Polynomial.coeff_C_mul] at h
        rw [← h, coeff_schemePoly_fin]
        simp [diffA, hkEq]
      have hqc : q.coeff 0 = 0 := (mul_eq_zero.mp hc0).resolve_right hPk_ne
      exact hqne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hqnat, hqc, map_zero])
    have hdiff0 : schemePoly diffA = 0 := by rw [hq, hq0, mul_zero]
    have hj0 := congrArg (fun p : F[X] ↦ p.coeff (liftSecretIdx j : ℕ)) hdiff0
    rw [coeff_schemePoly_fin, Polynomial.coeff_zero] at hj0
    simp only [diffA, Pi.sub_apply, imsssCoeffTuple_liftSecretIdx] at hj0
    exact sub_eq_zero.mp hj0
  · rw [imsssFullDist_eq_map, condEntropySecretGivenSubset_map]
    exact conditionalEntropy_uniform_subsetSecrets j {k} (Finset.notMem_singleton.mpr hjk)

end Refutations

/-! ### Concrete Example 3.1 Refutation and Standing-Hypothesis Non-Vacuity Witness -/

section ConcreteWitnesses

/-- Concrete single-leaked-secret refutation on Example 3.1 (`t = 5, n = 6, q = 7`,
`main.tex:315-325`): the coalition `A = {P_1, P_2, P_3, P_4}` is unauthorized for `S_0` and `S_1`,
yet knowing just `T = {S_1}` forces `H(S_0 | A, {S_1}) = 0 < log₂ 7 = H(S_0 | {S_1})`. -/
theorem example31_refutes_theorem_4_1_single_leaked_secret :
    ¬ (imsssAccessStructure 5 example31Track ⟨0, by decide⟩).authorized
        ({0, 1, 2, 3} : Finset (Fin 6)) ∧
      condEntropySecretGivenCoalitionAndSubset (imsssFullDist 5 example31Track)
          ⟨0, by decide⟩ ({0, 1, 2, 3} : Finset (Fin 6)) {⟨1, by decide⟩} = 0 ∧
      condEntropySecretGivenSubset (imsssFullDist 5 example31Track)
          ⟨0, by decide⟩ {⟨1, by decide⟩} = Real.logb 2 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hTrack := example31Track_isNonzeroTrack
  have hNotAuth0 : ¬ (imsssAccessStructure 5 example31Track ⟨0, by decide⟩).authorized
      ({0, 1, 2, 3} : Finset (Fin 6)) := by
    rw [imsssAccessStructure_authorized_iff_exists]
    rintro ⟨B, hBmem, hBsub⟩
    rw [example31_gamma0_min] at hBmem
    have hBcard : B.card = 5 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hBmem
      rcases hBmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hle := Finset.card_le_card hBsub
    have h4 : ({0, 1, 2, 3} : Finset (Fin 6)).card = 4 := by decide
    omega
  have hNotAuth1 : ¬ (imsssAccessStructure 5 example31Track ⟨1, by decide⟩).authorized
      ({0, 1, 2, 3} : Finset (Fin 6)) := by
    rw [imsssAccessStructure_authorized_iff_exists]
    rintro ⟨B, hBmem, hBsub⟩
    rw [example31_gamma1_min] at hBmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hBmem
    rcases hBmem with rfl | rfl | rfl <;> revert hBsub <;> decide
  have hbreak := single_leaked_secret_breaks_security (ht := by decide) hTrack
    (j := ⟨0, by decide⟩) (k := ⟨1, by decide⟩) (by decide)
    (A := ({0, 1, 2, 3} : Finset (Fin 6))) (by decide) hNotAuth1
  refine ⟨hNotAuth0, hbreak.1, ?_⟩
  simpa only [ZMod.card 7, Nat.cast_ofNat] using hbreak.2

/-- **Standing-hypothesis non-vacuity witness for Sections 2–4 and the Theorem 4.1 refutations**:
Example 3.1 (`t = 5`, `P = Fin 6`, `F = ZMod 7`, `L = example31Track`) jointly inhabits all
standing hypotheses (`3 ≤ t ≤ |P|`, prime field `F_7`, nonzero track in `F_7*`, nontrivial access
structures `Γ_0, ..., Γ_3`) and satisfies both `¬ IsPerfectMSSS` refutations. -/
theorem theorem_4_1_standing_hypotheses_nonvacuous :
    (3 ≤ (5 : ℕ) ∧ 5 ≤ Fintype.card (Fin 6) ∧ Nat.Prime 7 ∧ IsNonzeroTrack example31Track) ∧
      (∀ j : Fin 4, (imsssAccessStructure 5 example31Track j).IsNontrivial) ∧
      ¬ IsPerfectMSSS (imsssAccessStructure 5 example31Track) (imsssFullDist 5 example31Track) ∧
      ¬ IsPerfectMSSS (imsssAccessStructure 5 example31Track)
          (imsssNonzeroDist 5 example31Track) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hTrack := example31Track_isNonzeroTrack
  refine ⟨⟨by decide, by decide, by decide, hTrack⟩, ?_,
    theorem_4_1_refuted_full (by decide) (by decide) hTrack,
    theorem_4_1_refuted_nonzero (by decide) (by decide) hTrack⟩
  intro j
  rw [AccessStructure.IsNontrivial,
    imsssAccessStructure_authorized_iff (t := 5) (by decide) hTrack j ∅,
    imsssAccessStructure_authorized_iff (t := 5) (by decide) hTrack j Finset.univ]
  refine ⟨?_, canReconstructCoeff_of_card_ge hTrack.injective.injOn (by decide) _⟩
  let e : Fin (∅ : Finset (Fin 6)).card ≃ (∅ : Finset (Fin 6)) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  rw [← canReconstructCoeff_fin_equiv 5 (liftSecretIdx j) example31Track ∅ e]
  have hT : IsTrack (fun k : Fin (∅ : Finset (Fin 6)).card ↦ example31Track (e k).1) :=
    (isTrack_iff _).mpr fun k₁ ↦ Fin.elim0 k₁
  exact not_canReconstructCoeff_of_le hT (Nat.zero_le _)

end ConcreteWitnesses

end Papers.arxiv_1212_5983

end
