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

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Probability.Entropy
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs

/-!
# Core Definitions for arXiv:1212.5983

Core mathematical definitions for Yun Song and Zhihui Li, *"An ideal multi-secret sharing scheme
based on minimal privileged coalitions"* (`arXiv:1212.5983`,
`main.tex`).

## Main definitions

- `Papers.arxiv_1212_5983.IsPerfectMSSS` (Definition 1.1, `main.tex:152-168`): Blundo et al.
  correctness and security requirements for a multi-secret sharing scheme via finite Shannon
  conditional entropy (`Cslib.Probability.PMF.conditionalEntropy`).
- `Papers.arxiv_1212_5983.IsIdealMSSS` (`main.tex:137-138, 299`): equality of secret and share
  cardinalities.
- `Papers.arxiv_1212_5983.schemePoly`, `trackMatrix`, `IsTrack`, `IsNonzeroTrack`,
  `CanReconstructCoeff`, `IsAdmissibleTrack` (Section 2.1, Definition 2.1, `main.tex:190-218`):
  Shamir secret sharing with the secret at coefficient `a_j`.
- `Papers.arxiv_1212_5983.trackEsymm`, `IsPrivilegedCoalition`, `IsMinimalPrivilegedCoalition`,
  `IsUnextendedTrack` and their participant-subset counterparts `IsPrivilegedSubset`,
  `IsMinimalPrivilegedSubset`, `IsUnextendedSubset` (Section 2.2, Definitions 2.2–2.4,
  `main.tex:219-237`; labeled `\label{2.3}`, `\label{2.4}`, and duplicate `\label{2.5}` in
  `main.tex`).
- `Papers.arxiv_1212_5983.imsssMinimalSets`, `imsssLiteralMinimalSets`, `imsssAccessStructure`,
  `imsssCoeffTuple`, `imsssShare`, `imsssFullDist`, `imsssNonzeroDist` (Section 3,
  `main.tex:298-347`): the access structures and distribution schemes of Section 3.
- `Papers.arxiv_1212_5983.genVandermonde`, `genVandermondeDet`, `stdExponents` (Section 4,
  `main.tex:349-350`): generalized Vandermonde matrices and determinants.
-/

public section

namespace Papers.arxiv_1212_5983

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability.PMF
open Polynomial

/-! ### Section 1: Multi-Secret Sharing Schemes (Definition 1.1) -/

section MSSS

/-- Joint probability mass function over `m`-tuples of secrets and participant share vectors for a
multi-secret sharing scheme (Section 1, `main.tex:141-168`). -/
abbrev MultiSecretJointDist (P : Type*) (m : ℕ)
    (Secret : Fin m → Type*) (Share : P → Type*) :=
  PMF (((j : Fin m) → Secret j) × ((i : P) → Share i))

variable {P : Type*} {m : ℕ} {Secret : Fin m → Type*} {Share : P → Type*}

/-- Restriction of a global share vector to a coalition `A : Finset P`. -/
def coalitionShares (A : Finset P) (y : (i : P) → Share i) : (i : A) → Share i.1 :=
  fun i ↦ y i.1

@[simp]
theorem coalitionShares_apply (A : Finset P) (y : (i : P) → Share i) (i : A) :
    coalitionShares A y i = y i.1 := by
  rfl

/-- Restriction of a secret tuple to an index subset `T : Finset (Fin m)`. -/
def subsetSecrets (T : Finset (Fin m)) (s : (j : Fin m) → Secret j) : (k : T) → Secret k.1 :=
  fun k ↦ s k.1

@[simp]
theorem subsetSecrets_apply (T : Finset (Fin m)) (s : (j : Fin m) → Secret j) (k : T) :
    subsetSecrets T s k = s k.1 := by
  rfl

/-- Conditional Shannon entropy `H(S_j | A)` of the `j`-th secret given the shares of coalition `A`
(Definition 1.1(1), `main.tex:159`). -/
noncomputable def condEntropySecretGivenCoalition [Finite P]
    [∀ j, Finite (Secret j)] [∀ i, Finite (Share i)]
    (joint : MultiSecretJointDist P m Secret Share) (j : Fin m) (A : Finset P) : ℝ :=
  conditionalEntropy (joint.map fun x ↦ (coalitionShares A x.2, x.1 j))

/-- Expression of `condEntropySecretGivenCoalition` as a `PMF.conditionalEntropy`. -/
theorem condEntropySecretGivenCoalition_eq_conditionalEntropy [Finite P]
    [∀ j, Finite (Secret j)] [∀ i, Finite (Share i)]
    (joint : MultiSecretJointDist P m Secret Share) (j : Fin m) (A : Finset P) :
    condEntropySecretGivenCoalition joint j A =
      conditionalEntropy (joint.map fun x ↦ (coalitionShares A x.2, x.1 j)) := by
  rfl

/-- Conditional Shannon entropy `H(S_j | T)` of the `j`-th secret given the secrets in `T`
(Definition 1.1(2), `main.tex:167`). -/
noncomputable def condEntropySecretGivenSubset [∀ j, Finite (Secret j)]
    (joint : MultiSecretJointDist P m Secret Share) (j : Fin m) (T : Finset (Fin m)) : ℝ :=
  conditionalEntropy (joint.map fun x ↦ (subsetSecrets T x.1, x.1 j))

/-- Conditional Shannon entropy `H(S_j | A T)` of the `j`-th secret given the shares of `A` and
the secrets in `T` (Definition 1.1(2), `main.tex:167`). -/
noncomputable def condEntropySecretGivenCoalitionAndSubset [Finite P]
    [∀ j, Finite (Secret j)] [∀ i, Finite (Share i)]
    (joint : MultiSecretJointDist P m Secret Share)
    (j : Fin m) (A : Finset P) (T : Finset (Fin m)) : ℝ :=
  conditionalEntropy (joint.map fun x ↦ ((coalitionShares A x.2, subsetSecrets T x.1), x.1 j))

/-- Conditioning on the empty secret subset `∅` leaves `H(S_j | A ∅) = H(S_j | A)`. -/
theorem condEntropySecretGivenCoalitionAndSubset_empty [Finite P]
    [∀ j, Finite (Secret j)] [∀ i, Finite (Share i)]
    (joint : MultiSecretJointDist P m Secret Share) (j : Fin m) (A : Finset P) :
    condEntropySecretGivenCoalitionAndSubset joint j A ∅ =
      condEntropySecretGivenCoalition joint j A := by
  rw [condEntropySecretGivenCoalitionAndSubset, condEntropySecretGivenCoalition,
    conditionalEntropy, conditionalEntropy]
  let eEmpty : ((i : A) → Share i.1) ≃
      (((i : A) → Share i.1) × ((k : (∅ : Finset (Fin m))) → Secret k.1)) :=
    { toFun := fun y ↦ (y, fun k ↦ False.elim (Finset.notMem_empty k.1 k.2))
      invFun := Prod.fst
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦
        Prod.ext rfl (funext fun k ↦ False.elim (Finset.notMem_empty k.1 k.2)) }
  have h1 :
      (joint.map fun x ↦ ((coalitionShares A x.2, subsetSecrets ∅ x.1), x.1 j)) =
        (joint.map fun x ↦ (coalitionShares A x.2, x.1 j)).map (Prod.map eEmpty id) := by
    rw [PMF.map_comp]
    congr 1
    funext x
    exact Prod.ext
      (Prod.ext rfl (funext fun k ↦ False.elim (Finset.notMem_empty k.1 k.2))) rfl
  have h2 :
      ((joint.map fun x ↦ ((coalitionShares A x.2, subsetSecrets ∅ x.1), x.1 j)).map Prod.fst) =
        ((joint.map fun x ↦ (coalitionShares A x.2, x.1 j)).map Prod.fst).map eEmpty := by
    rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
    congr 1
    funext x
    exact Prod.ext rfl (funext fun k ↦ False.elim (Finset.notMem_empty k.1 k.2))
  rw [h1, entropy_map_of_injective _ (eEmpty.injective.prodMap Function.injective_id),
    ← h1, h2, entropy_map_of_injective _ eEmpty.injective]

/-- Conditioning on the empty secret subset `∅` gives `H(S_j | ∅) = H(S_j)`. -/
theorem condEntropySecretGivenSubset_empty [∀ j, Finite (Secret j)]
    (joint : MultiSecretJointDist P m Secret Share) (j : Fin m) :
    condEntropySecretGivenSubset joint j ∅ = entropy (joint.map fun x ↦ x.1 j) := by
  rw [condEntropySecretGivenSubset]
  have hconst :
      (joint.map fun x ↦ (subsetSecrets ∅ x.1, x.1 j)) =
        (joint.map fun x ↦ x.1 j).map
          (fun sj ↦ (fun k : (∅ : Finset (Fin m)) ↦
            False.elim (Finset.notMem_empty k.1 k.2), sj)) := by
    rw [PMF.map_comp]
    congr 1
    funext x
    exact Prod.ext (funext fun k ↦ False.elim (Finset.notMem_empty k.1 k.2)) rfl
  rw [hconst, conditionalEntropy_map_const]

/-- Pull back `H(S_j | A)` along a deterministic map producing secrets and shares. -/
theorem condEntropySecretGivenCoalition_map {Ω : Type*} [Finite P]
    [∀ j, Finite (Secret j)] [∀ i, Finite (Share i)]
    (p : PMF Ω) (s : Ω → (j : Fin m) → Secret j) (y : Ω → (i : P) → Share i)
    (j : Fin m) (A : Finset P) :
    condEntropySecretGivenCoalition (p.map fun ω ↦ (s ω, y ω)) j A =
      conditionalEntropy (p.map fun ω ↦ (coalitionShares A (y ω), s ω j)) := by
  simp only [condEntropySecretGivenCoalition, PMF.map_comp, Function.comp_def]

/-- Pull back `H(S_j | T)` along a deterministic map producing secrets and shares. -/
theorem condEntropySecretGivenSubset_map {Ω : Type*} [∀ j, Finite (Secret j)]
    (p : PMF Ω) (s : Ω → (j : Fin m) → Secret j) (y : Ω → (i : P) → Share i)
    (j : Fin m) (T : Finset (Fin m)) :
    condEntropySecretGivenSubset (p.map fun ω ↦ (s ω, y ω)) j T =
      conditionalEntropy (p.map fun ω ↦ (subsetSecrets T (s ω), s ω j)) := by
  simp only [condEntropySecretGivenSubset, PMF.map_comp, Function.comp_def]

/-- Pull back `H(S_j | A T)` along a deterministic map producing secrets and shares. -/
theorem condEntropySecretGivenCoalitionAndSubset_map {Ω : Type*} [Finite P]
    [∀ j, Finite (Secret j)] [∀ i, Finite (Share i)]
    (p : PMF Ω) (s : Ω → (j : Fin m) → Secret j) (y : Ω → (i : P) → Share i)
    (j : Fin m) (A : Finset P) (T : Finset (Fin m)) :
    condEntropySecretGivenCoalitionAndSubset (p.map fun ω ↦ (s ω, y ω)) j A T =
      conditionalEntropy
        (p.map fun ω ↦ ((coalitionShares A (y ω), subsetSecrets T (s ω)), s ω j)) := by
  simp only [condEntropySecretGivenCoalitionAndSubset, PMF.map_comp, Function.comp_def]

/-- **Definition 1.1** (`main.tex:152-168`): A multi-secret sharing scheme realizing an `m`-tuple
of access structures `Γ` is *perfect* if:
1. (Correctness) for every `j` and every `A ∈ Γ_j`, `H(S_j | A) = 0`;
2. (Security) for every `j`, every `A ∉ Γ_j`, and every `T ⊆ {0, ..., m - 1} \ {j}`,
   `H(S_j | A T) = H(S_j | T)`. -/
def IsPerfectMSSS [Finite P] [∀ j, Finite (Secret j)] [∀ i, Finite (Share i)]
    (Γ : Fin m → AccessStructure P)
    (joint : MultiSecretJointDist P m Secret Share) : Prop :=
  (∀ (j : Fin m) (A : Finset P), (Γ j).authorized A →
      condEntropySecretGivenCoalition joint j A = 0) ∧
    (∀ (j : Fin m) (A : Finset P), ¬ (Γ j).authorized A →
      ∀ (T : Finset (Fin m)), j ∉ T →
        condEntropySecretGivenCoalitionAndSubset joint j A T =
          condEntropySecretGivenSubset joint j T)

/-- Characterization of `IsPerfectMSSS` into its correctness and security clauses. -/
theorem isPerfectMSSS_iff [Finite P] [∀ j, Finite (Secret j)] [∀ i, Finite (Share i)]
    (Γ : Fin m → AccessStructure P)
    (joint : MultiSecretJointDist P m Secret Share) :
    IsPerfectMSSS Γ joint ↔
      (∀ (j : Fin m) (A : Finset P), (Γ j).authorized A →
        condEntropySecretGivenCoalition joint j A = 0) ∧
      (∀ (j : Fin m) (A : Finset P), ¬ (Γ j).authorized A →
        ∀ (T : Finset (Fin m)), j ∉ T →
          condEntropySecretGivenCoalitionAndSubset joint j A T =
            condEntropySecretGivenSubset joint j T) := by
  rfl

/-- Ideal share-size condition (`main.tex:137-138, 299`): every participant share space has the
same cardinality as every secret space. -/
def IsIdealMSSS (P : Type*) (m : ℕ) (Secret : Fin m → Type*) (Share : P → Type*)
    [∀ j, Fintype (Secret j)] [∀ i, Fintype (Share i)] : Prop :=
  ∀ (j : Fin m) (i : P), Fintype.card (Secret j) = Fintype.card (Share i)

/-- Characterization of `IsIdealMSSS` by secret and share cardinalities. -/
theorem isIdealMSSS_iff (P : Type*) (m : ℕ) (Secret : Fin m → Type*) (Share : P → Type*)
    [∀ j, Fintype (Secret j)] [∀ i, Fintype (Share i)] :
    IsIdealMSSS P m Secret Share ↔
      ∀ (j : Fin m) (i : P), Fintype.card (Secret j) = Fintype.card (Share i) := by
  rfl

end MSSS

/-! ### Section 2.1: Shamir's Secret Sharing Scheme and Admissible Tracks -/

section TrackPredicates

variable {F : Type*} {ι : Type*}

/-- A *track* is a sequence of pairwise distinct public identities (Section 2.1, `main.tex:194`). -/
def IsTrack (L : ι → F) : Prop :=
  Function.Injective L

/-- Characterization of `IsTrack`. -/
theorem isTrack_iff (L : ι → F) : IsTrack L ↔ Function.Injective L := by
  rfl

/-- A track is an injective map. -/
theorem IsTrack.injective {L : ι → F} (h : IsTrack L) : Function.Injective L := h

/-- A *nonzero track* is a sequence of pairwise distinct elements of `F*`
(Section 2.1, `main.tex:194`). -/
def IsNonzeroTrack [Zero F] (L : ι → F) : Prop :=
  Function.Injective L ∧ ∀ i, L i ≠ 0

/-- Characterization of `IsNonzeroTrack`. -/
theorem isNonzeroTrack_iff [Zero F] (L : ι → F) :
    IsNonzeroTrack L ↔ Function.Injective L ∧ ∀ i, L i ≠ 0 := by
  rfl

/-- A nonzero track is in particular a track. -/
theorem IsNonzeroTrack.isTrack [Zero F] {L : ι → F} (h : IsNonzeroTrack L) : IsTrack L := h.1

/-- A nonzero track is injective. -/
theorem IsNonzeroTrack.injective [Zero F] {L : ι → F} (h : IsNonzeroTrack L) :
    Function.Injective L := h.1

/-- Every entry of a nonzero track is nonzero. -/
theorem IsNonzeroTrack.ne_zero [Zero F] {L : ι → F} (h : IsNonzeroTrack L) (i : ι) : L i ≠ 0 :=
  h.2 i

end TrackPredicates

section ShamirTracks

variable {F : Type*} [CommRing F] {ι : Type*}

/-- The scheme polynomial `f(x) = ∑ ν : Fin t, a ν * x ^ ν` associated with coefficient vector
`a : Fin t → F` (Section 2.1, `main.tex:193-194`). -/
noncomputable def schemePoly {t : ℕ} (a : Fin t → F) : F[X] :=
  ∑ ν : Fin t, C (a ν) * X ^ (ν : ℕ)

/-- Formula for the `k`-th coefficient of `schemePoly a`. -/
theorem coeff_schemePoly {t : ℕ} (a : Fin t → F) (k : ℕ) :
    (schemePoly a).coeff k = if h : k < t then a ⟨k, h⟩ else 0 := by
  classical
  simp only [schemePoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro b _ hne
      have hne' : k ≠ (b : ℕ) := fun heq ↦ hne (Fin.ext heq.symm)
      simp [hne']
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : k ≠ (b : ℕ) := fun heq ↦ h (heq ▸ b.2)
    simp [hne]

@[simp]
theorem coeff_schemePoly_fin {t : ℕ} (a : Fin t → F) (j : Fin t) :
    (schemePoly a).coeff (j : ℕ) = a j := by
  simp [coeff_schemePoly, j.2]

/-- Coefficients of `schemePoly a` at degrees `k ≥ t` vanish. -/
theorem coeff_schemePoly_of_ge {t : ℕ} (a : Fin t → F) {k : ℕ} (hk : t ≤ k) :
    (schemePoly a).coeff k = 0 := by
  simp [coeff_schemePoly, Nat.not_lt.mpr hk]

/-- The scheme polynomial has degree strictly less than `t`. -/
theorem degree_schemePoly_lt {t : ℕ} (a : Fin t → F) :
    (schemePoly a).degree < t := by
  exact (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun k hk ↦ coeff_schemePoly_of_ge a hk

/-- Evaluation of `schemePoly a` at `x`. -/
theorem eval_schemePoly {t : ℕ} (a : Fin t → F) (x : F) :
    (schemePoly a).eval x = ∑ ν : Fin t, a ν * x ^ (ν : ℕ) := by
  simp [schemePoly, eval_finsetSum]

/-- `schemePoly` is injective on coefficient tuples. -/
theorem schemePoly_injective {t : ℕ} : Function.Injective (schemePoly (F := F) (t := t)) := by
  intro a b hab
  ext j
  have h := congrArg (fun p : F[X] ↦ p.coeff (j : ℕ)) hab
  simpa only [coeff_schemePoly_fin] using h

/-- Every polynomial of degree strictly less than `t` is a `schemePoly`. -/
theorem exists_schemePoly_of_degree_lt {t : ℕ} {f : F[X]} (hf : f.degree < t) :
    ∃ a : Fin t → F, schemePoly a = f := by
  refine ⟨fun ν ↦ f.coeff (ν : ℕ), ?_⟩
  ext k
  rw [coeff_schemePoly]
  split_ifs with hk
  · rfl
  · exact ((Polynomial.degree_lt_iff_coeff_zero _ _).mp hf k (Nat.le_of_not_lt hk)).symm

/-- The rectangular Vandermonde matrix `A(L) = (L μ ^ ν)` of size `ι × Fin t`
(Section 2.1, `main.tex:199-201`). -/
def trackMatrix (L : ι → F) (t : ℕ) : Matrix ι (Fin t) F :=
  Matrix.of fun μ ν ↦ L μ ^ (ν : ℕ)

@[simp]
theorem trackMatrix_apply (L : ι → F) (t : ℕ) (μ : ι) (ν : Fin t) :
    trackMatrix L t μ ν = L μ ^ (ν : ℕ) := by
  rfl

/-- When the track has length `t`, `trackMatrix L t` is the square Vandermonde matrix. -/
theorem trackMatrix_eq_vandermonde {t : ℕ} (L : Fin t → F) :
    trackMatrix L t = Matrix.vandermonde L := by
  ext μ ν
  simp [Matrix.vandermonde_apply]

/-- Multiplying `trackMatrix L t` by coefficient tuple `a` evaluates `schemePoly a` along `L`. -/
theorem trackMatrix_mulVec_apply {t : ℕ} (L : ι → F) (a : Fin t → F) (μ : ι) :
    (trackMatrix L t).mulVec a μ = (schemePoly a).eval (L μ) := by
  rw [Matrix.mulVec, dotProduct, eval_schemePoly]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp [mul_comm]

/-- A coalition with identity map `L : ι → F` *can reconstruct coefficient `a_j`* of a degree `< t`
polynomial if `a_j` is uniquely determined by the share vector `A(L) a^T`
(Section 2.1–2.2, `main.tex:200-221`). -/
def CanReconstructCoeff (t : ℕ) (j : Fin t) (L : ι → F) : Prop :=
  ∀ a b : Fin t → F, (trackMatrix L t).mulVec a = (trackMatrix L t).mulVec b → a j = b j

/-- Characterization of `CanReconstructCoeff`. -/
theorem canReconstructCoeff_iff (t : ℕ) (j : Fin t) (L : ι → F) :
    CanReconstructCoeff t j L ↔
      ∀ a b : Fin t → F, (trackMatrix L t).mulVec a = (trackMatrix L t).mulVec b → a j = b j := by
  rfl

/-- **Definition 2.1** (`main.tex:214-215`): A nonzero track `L : ι → F` is `(t, j)`-admissible if
no coalition of strictly fewer than `t` participants can reconstruct coefficient `a_j` (defining a
Shamir `(t, n)`-threshold secret sharing scheme with secret `a_j`). -/
def IsAdmissibleTrack (t : ℕ) (j : Fin t) (L : ι → F) : Prop :=
  IsNonzeroTrack L ∧ ∀ A : Finset ι, A.card < t → ¬ CanReconstructCoeff t j (fun i : A ↦ L i.1)

/-- Characterization of `IsAdmissibleTrack`. -/
theorem isAdmissibleTrack_iff (t : ℕ) (j : Fin t) (L : ι → F) :
    IsAdmissibleTrack t j L ↔
      IsNonzeroTrack L ∧
        ∀ A : Finset ι, A.card < t → ¬ CanReconstructCoeff t j (fun i : A ↦ L i.1) := by
  rfl

end ShamirTracks

/-! ### Section 2.2: Privileged Coalitions and Unextended Tracks (Definitions 2.2–2.4) -/

section PrivilegedDefs

variable {F : Type*} [CommRing F]

/-- The elementary symmetric polynomial `τ_ω(L)` of total degree `ω` in the entries of
`L : Fin r → F` (Theorem 2.5, `main.tex:235-236`). -/
def trackEsymm {r : ℕ} (L : Fin r → F) (ω : ℕ) : F :=
  ((Finset.univ : Finset (Fin r)).val.map L).esymm ω

/-- Multiset elementary symmetric polynomial formula for `trackEsymm`. -/
theorem trackEsymm_eq_esymm {r : ℕ} (L : Fin r → F) (ω : ℕ) :
    trackEsymm L ω = ((Finset.univ : Finset (Fin r)).val.map L).esymm ω := by
  rfl

@[simp]
theorem trackEsymm_zero {r : ℕ} (L : Fin r → F) : trackEsymm L 0 = 1 := by
  simp [trackEsymm]

/-- `trackEsymm L ω` vanishes when the degree `ω` exceeds the track length `r`. -/
theorem trackEsymm_eq_zero_of_gt {r : ℕ} (L : Fin r → F) {ω : ℕ} (hω : r < ω) :
    trackEsymm L ω = 0 := by
  rw [trackEsymm, Multiset.esymm_of_card_lt]
  simpa using hω

/-- The top elementary symmetric polynomial `τ_r(L)` equals the product of all entries of `L`. -/
theorem trackEsymm_self {r : ℕ} (L : Fin r → F) :
    trackEsymm L r = ∏ i : Fin r, L i := by
  rw [trackEsymm, Finset.esymm_map_val]
  have hps : Finset.powersetCard r (Finset.univ : Finset (Fin r)) = {Finset.univ} := by
    simpa [Finset.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin r))
  rw [hps, Finset.sum_singleton]

/-- **Definition 2.2** (`\label{2.3}`, `main.tex:220-221`): A track `L : Fin r → F` of length
`r < t` is a `(t, j)`-privileged coalition (for `0 < j < t - 1`) if it can reconstruct coefficient
`a_j`. -/
def IsPrivilegedCoalition (t r : ℕ) (j : Fin t) (L : Fin r → F) : Prop :=
  r < t ∧ 0 < (j : ℕ) ∧ (j : ℕ) < t - 1 ∧ IsTrack L ∧ CanReconstructCoeff t j L

/-- Characterization of `IsPrivilegedCoalition`. -/
theorem isPrivilegedCoalition_iff (t r : ℕ) (j : Fin t) (L : Fin r → F) :
    IsPrivilegedCoalition t r j L ↔
      r < t ∧ 0 < (j : ℕ) ∧ (j : ℕ) < t - 1 ∧ IsTrack L ∧ CanReconstructCoeff t j L := by
  rfl

/-- **Definition 2.3** (`\label{2.4}`, `main.tex:222-223`): A `(t, j)`-privileged coalition
`L : Fin r → F` is *minimal* if no proper subtrack of `L` can reconstruct `a_j`. -/
def IsMinimalPrivilegedCoalition (t r : ℕ) (j : Fin t) (L : Fin r → F) : Prop :=
  IsPrivilegedCoalition t r j L ∧
    ∀ s : Finset (Fin r), s ⊂ Finset.univ → ¬ CanReconstructCoeff t j (fun i : s ↦ L i.1)

/-- Characterization of `IsMinimalPrivilegedCoalition`. -/
theorem isMinimalPrivilegedCoalition_iff (t r : ℕ) (j : Fin t) (L : Fin r → F) :
    IsMinimalPrivilegedCoalition t r j L ↔
      IsPrivilegedCoalition t r j L ∧
        ∀ s : Finset (Fin r), s ⊂ Finset.univ → ¬ CanReconstructCoeff t j (fun i : s ↦ L i.1) := by
  rfl

/-- **Definition 2.4** (duplicate `\label{2.5}`, `main.tex:227-228`): A track `L : Fin t → F`
of length `t` is `(t, j)`-unextended (for `0 < j < t - 1`) if it contains no proper subtrack that
is a `(t, j)`-privileged coalition. -/
def IsUnextendedTrack (t : ℕ) (j : Fin t) (L : Fin t → F) : Prop :=
  0 < (j : ℕ) ∧ (j : ℕ) < t - 1 ∧ IsTrack L ∧
    ∀ s : Finset (Fin t), s ⊂ Finset.univ → ¬ CanReconstructCoeff t j (fun i : s ↦ L i.1)

/-- Characterization of `IsUnextendedTrack`. -/
theorem isUnextendedTrack_iff (t : ℕ) (j : Fin t) (L : Fin t → F) :
    IsUnextendedTrack t j L ↔
      0 < (j : ℕ) ∧ (j : ℕ) < t - 1 ∧ IsTrack L ∧
        ∀ s : Finset (Fin t), s ⊂ Finset.univ → ¬ CanReconstructCoeff t j (fun i : s ↦ L i.1) := by
  rfl

/-- Participant-subset form of Definition 2.2 (`\label{2.3}`, `main.tex:220-221`): a coalition
`A : Finset P` is a `(t, j)`-privileged coalition under identity map `L : P → F`. -/
def IsPrivilegedSubset {P : Type*} (t : ℕ) (j : Fin t) (L : P → F) (A : Finset P) : Prop :=
  A.card < t ∧ 0 < (j : ℕ) ∧ (j : ℕ) < t - 1 ∧
    Set.InjOn L A ∧ CanReconstructCoeff t j (fun i : A ↦ L i.1)

/-- Characterization of `IsPrivilegedSubset`. -/
theorem isPrivilegedSubset_iff {P : Type*} (t : ℕ) (j : Fin t) (L : P → F) (A : Finset P) :
    IsPrivilegedSubset t j L A ↔
      A.card < t ∧ 0 < (j : ℕ) ∧ (j : ℕ) < t - 1 ∧
        Set.InjOn L A ∧ CanReconstructCoeff t j (fun i : A ↦ L i.1) := by
  rfl

/-- Participant-subset form of Definition 2.3 (`\label{2.4}`, `main.tex:222-223`): a
`(t, j)`-minimal privileged coalition `A : Finset P`. -/
def IsMinimalPrivilegedSubset {P : Type*} (t : ℕ) (j : Fin t) (L : P → F) (A : Finset P) : Prop :=
  IsPrivilegedSubset t j L A ∧
    ∀ B : Finset P, B ⊂ A → ¬ CanReconstructCoeff t j (fun i : B ↦ L i.1)

/-- Characterization of `IsMinimalPrivilegedSubset`. -/
theorem isMinimalPrivilegedSubset_iff {P : Type*} (t : ℕ) (j : Fin t) (L : P → F) (A : Finset P) :
    IsMinimalPrivilegedSubset t j L A ↔
      IsPrivilegedSubset t j L A ∧
        ∀ B : Finset P, B ⊂ A → ¬ CanReconstructCoeff t j (fun i : B ↦ L i.1) := by
  rfl

/-- Participant-subset form of Definition 2.4 (duplicate `\label{2.5}`, `main.tex:227-228`): a
`t`-coalition `A : Finset P` whose induced track is `(t, j)`-unextended. -/
def IsUnextendedSubset {P : Type*} (t : ℕ) (j : Fin t) (L : P → F) (A : Finset P) : Prop :=
  A.card = t ∧ 0 < (j : ℕ) ∧ (j : ℕ) < t - 1 ∧ Set.InjOn L A ∧
    ∀ B : Finset P, B ⊂ A → ¬ CanReconstructCoeff t j (fun i : B ↦ L i.1)

/-- Characterization of `IsUnextendedSubset`. -/
theorem isUnextendedSubset_iff {P : Type*} (t : ℕ) (j : Fin t) (L : P → F) (A : Finset P) :
    IsUnextendedSubset t j L A ↔
      A.card = t ∧ 0 < (j : ℕ) ∧ (j : ℕ) < t - 1 ∧ Set.InjOn L A ∧
        ∀ B : Finset P, B ⊂ A → ¬ CanReconstructCoeff t j (fun i : B ↦ L i.1) := by
  rfl

end PrivilegedDefs

/-! ### Section 3: Access Structures and IMSSS Construction -/

section IMSSSIdx

/-- Lift an index `j : Fin (t - 1)` into `Fin t`. -/
def liftSecretIdx {t : ℕ} (j : Fin (t - 1)) : Fin t :=
  ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le t 1)⟩

@[simp]
theorem liftSecretIdx_val {t : ℕ} (j : Fin (t - 1)) : (liftSecretIdx j : ℕ) = j.1 := by
  rfl

/-- Assemble the `t`-tuple of polynomial coefficients `(s_0, ..., s_{t-2}, a_{t-1}) ∈ F^t`
(Section 3.2.2, `main.tex:334-338, 344`). -/
def imsssCoeffTuple {F : Type*} (t : ℕ) (s : Fin (t - 1) → F) (aLast : F) : Fin t → F :=
  fun ν ↦ if h : ν.1 < t - 1 then s ⟨ν.1, h⟩ else aLast

@[simp]
theorem imsssCoeffTuple_liftSecretIdx {F : Type*} {t : ℕ} (s : Fin (t - 1) → F) (aLast : F)
    (j : Fin (t - 1)) :
    imsssCoeffTuple t s aLast (liftSecretIdx j) = s j := by
  simp [imsssCoeffTuple, liftSecretIdx, j.2]

@[simp]
theorem imsssCoeffTuple_last {F : Type*} {t : ℕ} (ht : 1 ≤ t) (s : Fin (t - 1) → F) (aLast : F) :
    imsssCoeffTuple t s aLast ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩ = aLast := by
  simp [imsssCoeffTuple]

/-- Equivalence between `((Fin (t - 1) → F) × F)` and `Fin t → F` realized by `imsssCoeffTuple`. -/
def imsssCoeffEquiv {F : Type*} (t : ℕ) (ht : 1 ≤ t) : ((Fin (t - 1) → F) × F) ≃ (Fin t → F) where
  toFun p := imsssCoeffTuple t p.1 p.2
  invFun a := (fun j ↦ a (liftSecretIdx j), a ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩)
  left_inv p := by
    ext j
    · exact imsssCoeffTuple_liftSecretIdx p.1 p.2 j
    · exact imsssCoeffTuple_last ht p.1 p.2
  right_inv a := by
    ext ν
    dsimp only
    by_cases h : ν.1 < t - 1
    · simp [imsssCoeffTuple, liftSecretIdx, h]
    · have hEq : ν = ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩ := by
        apply Fin.ext
        have hlt := ν.2
        change ν.1 = t - 1
        omega
      rw [hEq, imsssCoeffTuple_last ht]

@[simp]
theorem imsssCoeffEquiv_apply {F : Type*} (t : ℕ) (ht : 1 ≤ t) (p : (Fin (t - 1) → F) × F) :
    imsssCoeffEquiv t ht p = imsssCoeffTuple t p.1 p.2 := by
  rfl

end IMSSSIdx

section IMSSS

variable {F : Type*} [CommRing F] {P : Type*}

/-- Minimal authorized sets `(Γ_j)_min` for the Section 3 access structures (`main.tex:231,
300-310`), using `(t, j)`-minimal privileged coalitions for `1 ≤ j ≤ t - 2`. -/
def imsssMinimalSets (t : ℕ) (L : P → F) (j : Fin (t - 1)) : Set (Finset P) :=
  if j.1 = 0 then
    {A : Finset P | A.card = t}
  else
    {A : Finset P |
      IsUnextendedSubset t (liftSecretIdx j) L A ∨
        IsMinimalPrivilegedSubset t (liftSecretIdx j) L A}

/-- Literal wording of `(Γ_j)_min` from `main.tex:305-307`, which wrote `(t, j)`-privileged
coalition without the word *minimal*. Its upward closure coincides with `imsssAccessStructure`,
though the generating family itself is not always an antichain (e.g. Example 3.1 for `j = 2`). -/
def imsssLiteralMinimalSets (t : ℕ) (L : P → F) (j : Fin (t - 1)) : Set (Finset P) :=
  if j.1 = 0 then
    {A : Finset P | A.card = t}
  else
    {A : Finset P |
      IsUnextendedSubset t (liftSecretIdx j) L A ∨
        IsPrivilegedSubset t (liftSecretIdx j) L A}

/-- Membership characterization for `(Γ_0)_min`. -/
theorem mem_imsssMinimalSets_zero {t : ℕ} (L : P → F) {j : Fin (t - 1)} (hj : j.1 = 0)
    (A : Finset P) :
    A ∈ imsssMinimalSets t L j ↔ A.card = t := by
  simp [imsssMinimalSets, hj]

/-- Membership characterization for `(Γ_j)_min` with `1 ≤ j ≤ t - 2`. -/
theorem mem_imsssMinimalSets_pos {t : ℕ} (L : P → F) {j : Fin (t - 1)} (hj : j.1 ≠ 0)
    (A : Finset P) :
    A ∈ imsssMinimalSets t L j ↔
      IsUnextendedSubset t (liftSecretIdx j) L A ∨
        IsMinimalPrivilegedSubset t (liftSecretIdx j) L A := by
  simp [imsssMinimalSets, hj]

/-- Membership characterization for the literal generating set at `j = 0`. -/
theorem mem_imsssLiteralMinimalSets_zero {t : ℕ} (L : P → F) {j : Fin (t - 1)} (hj : j.1 = 0)
    (A : Finset P) :
    A ∈ imsssLiteralMinimalSets t L j ↔ A.card = t := by
  simp [imsssLiteralMinimalSets, hj]

/-- Membership characterization for the literal generating set at `1 ≤ j ≤ t - 2`. -/
theorem mem_imsssLiteralMinimalSets_pos {t : ℕ} (L : P → F) {j : Fin (t - 1)} (hj : j.1 ≠ 0)
    (A : Finset P) :
    A ∈ imsssLiteralMinimalSets t L j ↔
      IsUnextendedSubset t (liftSecretIdx j) L A ∨
        IsPrivilegedSubset t (liftSecretIdx j) L A := by
  simp [imsssLiteralMinimalSets, hj]

/-- The `(t - 1)`-tuple of monotone access structures `Γ = (Γ_0, ..., Γ_{t-2})` generated by
`(Γ_j)_min` (Section 3.1, `main.tex:300-312`). -/
def imsssAccessStructure (t : ℕ) (L : P → F) (j : Fin (t - 1)) : AccessStructure P :=
  AccessStructure.ofSets (imsssMinimalSets t L j)

/-- Characterization of authorized coalitions in `imsssAccessStructure`. -/
theorem imsssAccessStructure_authorized_iff_exists (t : ℕ) (L : P → F) (j : Fin (t - 1))
    (A : Finset P) :
    (imsssAccessStructure t L j).authorized A ↔
      ∃ B ∈ imsssMinimalSets t L j, B ⊆ A := by
  rfl

/-- Share assigned to participant `i : P` in the Section 3 distribution phase:
`y_i = f(L_i)` where `f(x) = s_0 + ... + s_{t-2} x^{t-2} + a_{t-1} x^{t-1}`
(Section 3.2.2, `main.tex:336-342`). -/
noncomputable def imsssShare (t : ℕ) (L : P → F) (s : Fin (t - 1) → F) (aLast : F) (i : P) : F :=
  (schemePoly (imsssCoeffTuple t s aLast)).eval (L i)

/-- Matrix-vector form of `imsssShare`. -/
theorem imsssShare_eq_mulVec (t : ℕ) (L : P → F) (s : Fin (t - 1) → F) (aLast : F) :
    imsssShare t L s aLast = (trackMatrix L t).mulVec (imsssCoeffTuple t s aLast) := by
  ext i
  exact (trackMatrix_mulVec_apply L (imsssCoeffTuple t s aLast) i).symm

/-- Full-field uniform distribution for the Section 3 scheme (`main.tex:194, 299, 344`):
`(s_0, ..., s_{t-2}, a_{t-1})` is sampled uniformly from `F^{t-1} × F`. -/
noncomputable def imsssFullDist (t : ℕ) [Fintype F] (L : P → F) :
    MultiSecretJointDist P (t - 1) (fun _ ↦ F) (fun _ ↦ F) :=
  (uniformOfFintype ((Fin (t - 1) → F) × F)).map fun p ↦ (p.1, imsssShare t L p.1 p.2)

/-- Map representation of `imsssFullDist`. -/
theorem imsssFullDist_eq_map (t : ℕ) [Fintype F] (L : P → F) :
    imsssFullDist t L =
      (uniformOfFintype ((Fin (t - 1) → F) × F)).map fun p ↦ (p.1, imsssShare t L p.1 p.2) := by
  rfl

/-- Literal nonzero distribution for the Section 3.2.2 distribute phase (`main.tex:334-338`):
`0 < s_0, ..., s_{t-2}, a_{t-1} < q`, i.e., `(s_0, ..., s_{t-2}, a_{t-1})` is sampled uniformly
from `(F*)^{t-1} × F*`. -/
noncomputable def imsssNonzeroDist (t : ℕ) [Finite F] (L : P → F) :
    MultiSecretJointDist P (t - 1) (fun _ ↦ Fˣ) (fun _ ↦ F) :=
  let _ : Fintype ((Fin (t - 1) → Fˣ) × Fˣ) := Fintype.ofFinite _
  (uniformOfFintype ((Fin (t - 1) → Fˣ) × Fˣ)).map fun p ↦
    (p.1, imsssShare t L (fun j ↦ (p.1 j : F)) (p.2 : F))

/-- Representation of `imsssNonzeroDist` independent of the chosen `Fintype` instance on
`((Fin (t - 1) → Fˣ) × Fˣ)`. -/
theorem imsssNonzeroDist_eq_map (t : ℕ) [Fintype ((Fin (t - 1) → Fˣ) × Fˣ)] [Finite F]
    (L : P → F) :
    imsssNonzeroDist t L =
      (uniformOfFintype ((Fin (t - 1) → Fˣ) × Fˣ)).map fun p ↦
        (p.1, imsssShare t L (fun j ↦ (p.1 j : F)) (p.2 : F)) := by
  dsimp [imsssNonzeroDist]
  congr 1
  exact congrArg (fun inst ↦ @uniformOfFintype _ inst _) (Subsingleton.elim _ _)

end IMSSS

/-! ### Section 4: Generalized Vandermonde Determinants -/

section GenVandermonde

/-- Standard Vandermonde exponent tuple `e_k = (0, 1, ..., k - 1)`
(Section 4, `main.tex:349-350`). -/
def stdExponents (k : ℕ) : Fin k → ℕ :=
  fun ν ↦ ν.1

@[simp]
theorem stdExponents_apply (k : ℕ) (ν : Fin k) : stdExponents k ν = ν.1 := by
  rfl

variable {F : Type*} [CommRing F]

/-- Generalized Vandermonde matrix `(x_μ ^ c_ν)_{μ, ν}` for exponent tuple `c : Fin k → ℕ` and
evaluation tuple `x : Fin k → F` (Section 4, `main.tex:349-350`). -/
def genVandermonde {k : ℕ} (c : Fin k → ℕ) (x : Fin k → F) : Matrix (Fin k) (Fin k) F :=
  Matrix.of fun μ ν ↦ x μ ^ c ν

@[simp]
theorem genVandermonde_apply {k : ℕ} (c : Fin k → ℕ) (x : Fin k → F) (μ ν : Fin k) :
    genVandermonde c x μ ν = x μ ^ c ν := by
  rfl

/-- Generalized Vandermonde determinant `V_c(x) = det((x_μ ^ c_ν))`
(Section 4, `main.tex:349-350`). -/
def genVandermondeDet {k : ℕ} (c : Fin k → ℕ) (x : Fin k → F) : F :=
  (genVandermonde c x).det

/-- Determinant expression for `genVandermondeDet`. -/
theorem genVandermondeDet_eq_det {k : ℕ} (c : Fin k → ℕ) (x : Fin k → F) :
    genVandermondeDet c x = (genVandermonde c x).det := by
  rfl

/-- For `c = e_k`, the generalized Vandermonde matrix is the classical Vandermonde matrix. -/
theorem genVandermonde_stdExponents {k : ℕ} (x : Fin k → F) :
    genVandermonde (stdExponents k) x = Matrix.vandermonde x := by
  ext μ ν
  simp [Matrix.vandermonde_apply]

/-- For `c = e_k`, `V_{e_k}(x)` equals the classical Vandermonde determinant `V(x)`. -/
theorem genVandermondeDet_stdExponents {k : ℕ} (x : Fin k → F) :
    genVandermondeDet (stdExponents k) x = (Matrix.vandermonde x).det := by
  rw [genVandermondeDet, genVandermonde_stdExponents]

end GenVandermonde

end Papers.arxiv_1212_5983

end
