/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.QuantumSkewHoweBimodule

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The action of $U_q(\mathfrak{sl}_n)$ and Theorem 4.2.2(2) (`th:qSkewHowe`)

For Theorem 4.2.2(2) of Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality*
(`arXiv:1210.6437v4`):

* `uqSlToDotAlgRing`: the algebra map from $U_q(\mathfrak{sl}_n)$ to the presented finite-weight
  algebra of $\mathfrak{gl}_n$ sending $K_i^{\pm 1}$ to `DotAlgRing.genK`, `DotAlgRing.genKInv`.
* `centralizer_range_comp_uqSlToDotAlgRing`: for generic `u` and weights of a fixed coordinate
  sum, the image of $U_q(\mathfrak{sl}_n)$ has the same commutant as the whole idempotent algebra,
  in any representation.
* `qExtNMDegUqSlAlgHom`, `qExtNMDegDotAlgTruncRep`: the commuting actions of
  $U_q(\mathfrak{sl}_n)$ and of the truncated idempotent algebra
  $\dot{\mathcal{A}}^n(\mathfrak{gl}_m)_K$ on
  $\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$.
* `quantumSkewHoweDoubleCentralizerUqSl`: for transcendental `q` and $0 \le K \le mn$,
  $\dot{\mathcal{A}}^n(\mathfrak{gl}_m)_K$ maps isomorphically onto the commutant of the image of
  $U_q(\mathfrak{sl}_n)$.
-/

public noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

private theorem weightPairing_simpleRoot {n : ℕ} (i j : Fin (n - 1)) :
    weightPairing (simpleRoot j) i = cartanEntry i j := by
  simp only [weightPairing, simpleRoot]
  obtain rfl | hij := eq_or_ne i j
  · rw [cartanEntry_self]; split_ifs <;> omega
  · have := Fin.val_ne_of_ne hij
    by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · rw [cartanEntry_of_adj hadj]; split_ifs <;> omega
    · rw [cartanEntry_of_dist (by omega)]; split_ifs <;> omega

section UqSlDotAlg

variable {K : Type u} [Field K]

/-! ### The algebra map from $U_q(\mathfrak{sl}_n)$ to the idempotent algebra -/

/-- The algebra map $U_q(\mathfrak{sl}_n) \to \dot{\mathcal{A}}(\mathfrak{gl}_n)/I_S$ sending the
generators $E_i$, $F_i$, $K_i^{\pm 1}$ (`uqSlE`, `uqSlF`, `uqSlK`, `uqSlKInv`) to
$E_i = \sum_\nu E_i \mathbf{1}_\nu$, $F_i = \sum_\nu F_i \mathbf{1}_\nu$ and
$K_i^{\pm 1} = \sum_\nu u^{\pm \langle \nu, \alpha_i^\vee \rangle} \mathbf{1}_\nu$. -/
def uqSlToDotAlgRing (u : Kˣ) (hq : (u : K) - (u : K)⁻¹ ≠ 0) {n : ℕ}
    (S : Finset (GlWeight n)) : UqSl K (u : K) n →ₐ[K] DotAlgRing K u S :=
  liftTypeA (DotAlgRing.genF u) (DotAlgRing.genE u) (DotAlgRing.genKInv u) (DotAlgRing.genK u)
    DotAlgRing.genKInv_mul_genK DotAlgRing.genK_mul_genKInv DotAlgRing.genKInv_mul_genKInv_comm
    (fun i j ↦ by rw [DotAlgRing.genKInv_mul_genF, weightPairing_simpleRoot])
    (fun i j ↦ by rw [DotAlgRing.genKInv_mul_genE, weightPairing_simpleRoot])
    (DotAlgRing.genF_mul_genE_sub hq)
    (fun _ _ hij ↦ (DotAlgRing.ef_comm_ne hij.symm).symm)
    (fun _ _ h ↦ DotAlgRing.ff_comm (by omega)) (fun _ _ h ↦ DotAlgRing.ee_comm (by omega))
    (fun _ _ h ↦ by
      rw [sub_add_eq_add_sub, ← mul_assoc, DotAlgRing.serre_f h, Units.val_inv_eq_inv_val,
        sub_self])
    (fun _ _ h ↦ by
      rw [sub_add_eq_add_sub, ← mul_assoc, DotAlgRing.serre_e h, Units.val_inv_eq_inv_val,
        sub_self])

/-- `uqSlToDotAlgRing` sends $E_i$ to $E_i$. -/
@[simp] theorem uqSlToDotAlgRing_uqSlE (u : Kˣ) (hq : (u : K) - (u : K)⁻¹ ≠ 0) {n : ℕ}
    (S : Finset (GlWeight n)) (i : Fin (n - 1)) :
    uqSlToDotAlgRing u hq S (uqSlE (u : K) i) = DotAlgRing.genE u i :=
  liftTypeA_f i

/-- `uqSlToDotAlgRing` sends $F_i$ to $F_i$. -/
@[simp] theorem uqSlToDotAlgRing_uqSlF (u : Kˣ) (hq : (u : K) - (u : K)⁻¹ ≠ 0) {n : ℕ}
    (S : Finset (GlWeight n)) (i : Fin (n - 1)) :
    uqSlToDotAlgRing u hq S (uqSlF (u : K) i) = DotAlgRing.genF u i :=
  liftTypeA_e i

/-- `uqSlToDotAlgRing` sends $K_i$ to the element `DotAlgRing.genK u i`. -/
@[simp] theorem uqSlToDotAlgRing_uqSlK (u : Kˣ) (hq : (u : K) - (u : K)⁻¹ ≠ 0) {n : ℕ}
    (S : Finset (GlWeight n)) (i : Fin (n - 1)) :
    uqSlToDotAlgRing u hq S (uqSlK (u : K) i) = DotAlgRing.genK u i :=
  liftTypeA_kInv i

/-- `uqSlToDotAlgRing` sends $K_i^{-1}$ to the element `DotAlgRing.genKInv u i`. -/
@[simp] theorem uqSlToDotAlgRing_uqSlKInv (u : Kˣ) (hq : (u : K) - (u : K)⁻¹ ≠ 0) {n : ℕ}
    (S : Finset (GlWeight n)) (i : Fin (n - 1)) :
    uqSlToDotAlgRing u hq S (uqSlKInv (u : K) i) = DotAlgRing.genKInv u i :=
  liftTypeA_k i

/-! ### The commutant of the image of $U_q(\mathfrak{sl}_n)$ -/

/-- If `k` commutes with `T` and acts on `a` from the right and on `b` from the left by distinct
scalars, then `a * T * b = 0`. -/
private theorem mul_mul_eq_zero_of_eigenvalue_ne {A : Type*} [Ring A] [Algebra K A]
    {a b k T : A} {α β : K} (hne : α ≠ β) (hk : k * T = T * k) (ha : a * k = α • a)
    (hb : k * b = β • b) : a * T * b = 0 := by
  have h : α • (a * T * b) = β • (a * T * b) :=
    calc α • (a * T * b) = a * (k * T) * b := by
          rw [← smul_mul_assoc, ← smul_mul_assoc, ← ha, mul_assoc a]
      _ = a * T * (k * b) := by rw [hk]; simp only [mul_assoc]
      _ = β • (a * T * b) := by rw [hb, mul_smul_comm]
  have h0 : (α - β) • (a * T * b) = 0 := by rw [sub_smul, h, sub_self]
  exact (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne)

/-- An element `T` of a ring whose off-diagonal blocks `e μ * T * e ν` with respect to a
decomposition `∑ ν ∈ s, e ν = 1` vanish commutes with every `e η`. -/
private theorem mul_comm_of_mul_mul_eq_zero {A ι : Type*} [Ring A] {s : Finset ι} {e : ι → A}
    (hsum : ∑ ν ∈ s, e ν = 1) {T : A}
    (hoff : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → e μ * T * e ν = 0) {η : ι} (hη : η ∈ s) :
    e η * T = T * e η :=
  calc e η * T = ∑ ν ∈ s, e η * T * e ν := by rw [← Finset.mul_sum, hsum, mul_one]
    _ = e η * T * e η :=
      Finset.sum_eq_single_of_mem η hη fun ν hν hne ↦ hoff η hη ν hν hne.symm
    _ = ∑ μ ∈ s, e μ * T * e η :=
      (Finset.sum_eq_single_of_mem η hη fun μ hμ hne ↦ hoff μ hμ η hη hne).symm
    _ = T * e η := by simp only [mul_assoc, ← Finset.sum_mul, hsum, one_mul]

/-- For generic `u` and a finite set `S` of weights with a common coordinate sum, the image of
$U_q(\mathfrak{sl}_n)$ under `uqSlToDotAlgRing` has the same commutant as the whole algebra
`DotAlgRing K u S`, in any representation `ρ`: the idempotents $\mathbf{1}_\eta$ are separated
by the eigenvalues of the $K_i$. -/
theorem centralizer_range_comp_uqSlToDotAlgRing {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {n : ℕ} {S : Finset (GlWeight n)} {c : ℤ}
    (hS : ∀ η ∈ S, weightSum η = c) {A : Type*} [Ring A] [Algebra K A]
    (ρB : DotAlgRing K u S →ₐ[K] A) :
    Subalgebra.centralizer K
        (Set.range (ρB.comp (uqSlToDotAlgRing u hq.sub_inv_ne_zero S))) =
      Subalgebra.centralizer K (Set.range ρB) := by
  refine le_antisymm (fun T hT ↦ ?_) (Subalgebra.centralizer_le _ _ _ <| by
    rw [AlgHom.coe_comp]; exact Set.range_comp_subset_range _ _)
  rw [Subalgebra.mem_centralizer_iff] at hT ⊢
  have hT' (a : UqSl K (u : K) n) : ρB (uqSlToDotAlgRing u hq.sub_inv_ne_zero S a) * T =
      T * ρB (uqSlToDotAlgRing u hq.sub_inv_ne_zero S a) := hT _ ⟨a, rfl⟩
  have hoff : ∀ μ ∈ S, ∀ ν ∈ S, μ ≠ ν →
      ρB (DotAlgRing.weightIdemp u μ) * T * ρB (DotAlgRing.weightIdemp u ν) = 0 := by
    intro μ hμ ν hν hne
    obtain ⟨i, hi⟩ : ∃ i, weightPairing μ i ≠ weightPairing ν i := by
      by_contra! hall
      exact hne (glWeight_eq_of_weightSum_eq_of_weightPairing_eq
        ((hS μ hμ).trans (hS ν hν).symm) hall)
    refine mul_mul_eq_zero_of_eigenvalue_ne (fun h ↦ hi (hq.zpow_injective h))
      (hT' (uqSlK (u : K) i)) ?_ ?_
    · rw [uqSlToDotAlgRing_uqSlK, ← map_mul, DotAlgRing.genK,
        DotAlgRing.weightIdemp_mul_ofWeightFun, map_smul]
    · rw [uqSlToDotAlgRing_uqSlK, ← map_mul, DotAlgRing.genK,
        DotAlgRing.ofWeightFun_mul_weightIdemp, map_smul]
  rintro _ ⟨b, rfl⟩
  induction b using DotAlgRing.induction_on with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commutes r T
  | idemp ν =>
    rw [← DotAlgRing.weightIdemp_coe]
    exact mul_comm_of_mul_mul_eq_zero (e := fun ν ↦ ρB (DotAlgRing.weightIdemp u ν))
      (by rw [← map_sum, DotAlgRing.sum_weightIdemp, map_one]) hoff ν.property
  | genE i => simpa using hT' (uqSlE (u : K) i)
  | genF i => simpa using hT' (uqSlF (u : K) i)
  | add a b ha hb => rw [map_add, add_mul, mul_add, ha, hb]
  | mul a b ha hb => rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

/-! ### The two commuting actions and Theorem 4.2.2(2) -/

open scoped Classical in
/-- The action of $U_q(\mathfrak{sl}_n)$ on $\bigwedge_q^K(\mathbb{C}_q^n \otimes
\mathbb{C}_q^m)$: for $q - q^{-1} \ne 0$ the generators $E_i$, $F_i$, $K_i^{\pm 1}$ act through
`uqSlToDotAlgRing` and the action `qExtNMDegDualDotAlgRep` of the presented algebra of
$\mathfrak{gl}_n$ (`qExtNMDegUqSlAlgHom_of_ne`). For $q - q^{-1} = 0$, where those operators do
not satisfy the relations of `UqSl K q n`, the algebra acts through its counit. -/
def qExtNMDegUqSlAlgHom (q : K) (n m K_deg : ℕ) :
    UqSl K q n →ₐ[K] Module.End K (QExtNMDeg K n m K_deg) :=
  if hq : q - q⁻¹ ≠ 0 then
    (qExtNMDegDualDotAlgRep (u := Units.mk0 q (ne_zero_of_sub_inv_ne_zero hq)) hq n m K_deg).comp
      (uqSlToDotAlgRing (Units.mk0 q (ne_zero_of_sub_inv_ne_zero hq)) hq
        (nBoundedSumFinset n m K_deg))
  else (Algebra.ofId K _).comp (Bialgebra.counitAlgHom K (UqSl K q n))

/-- For $q - q^{-1} \ne 0$ the action of $U_q(\mathfrak{sl}_n)$ on
$\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ factors through the presented algebra of
$\mathfrak{gl}_n$. -/
theorem qExtNMDegUqSlAlgHom_of_ne {q : K} (hq : q - q⁻¹ ≠ 0) (n m K_deg : ℕ) :
    qExtNMDegUqSlAlgHom q n m K_deg =
      (qExtNMDegDualDotAlgRep (u := Units.mk0 q (ne_zero_of_sub_inv_ne_zero hq)) hq n m K_deg).comp
        (uqSlToDotAlgRing (Units.mk0 q (ne_zero_of_sub_inv_ne_zero hq)) hq
          (nBoundedSumFinset n m K_deg)) := by
  simp only [qExtNMDegUqSlAlgHom, hq, ne_eq, not_false_eq_true, ↓reduceDIte]
  rfl

/-- For $q - q^{-1} = 0$ the algebra `UqSl K q n` acts on
$\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ through its counit. -/
theorem qExtNMDegUqSlAlgHom_of_eq {q : K} (hq : q - q⁻¹ = 0) (n m K_deg : ℕ) (a : UqSl K q n) :
    qExtNMDegUqSlAlgHom q n m K_deg a = Coalgebra.counit (R := K) a • 1 := by
  simp [qExtNMDegUqSlAlgHom, hq, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]

/-- The action of the truncated idempotent algebra $\dot{\mathcal{A}}^n(\mathfrak{gl}_m)_K$ on
$\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ for a generic parameter `q`: the action
`qExtNMDegDotAlgRep` of its presentation, transported along `dotAlgRingEquivDotAlgOfFinset`. -/
def qExtNMDegDotAlgTruncRep {q : K} (hq : IsGenericQuantumParameter q) (n m K_deg : ℕ) :
    DotAlgTrunc K q m n K_deg →ₐ[K] Module.End K (QExtNMDeg K n m K_deg) :=
  let u : Kˣ := Units.mk0 q hq.ne_zero
  (qExtNMDegDotAlgRep (u := u) hq.sub_inv_ne_zero n m K_deg).comp
    (dotAlgRingEquivDotAlgOfFinset (u := u) hq (IsNBounded n) (nBoundedSumFinset m n K_deg)
      (K_deg : ℤ) (fun _ ↦ mem_nBoundedSumFinset)).symm.toAlgHom

/-- On the image `y` of an element `x` of the presentation, `qExtNMDegDotAlgTruncRep` is the
action `qExtNMDegDotAlgRep` of `x`. -/
private theorem qExtNMDegDotAlgTruncRep_eq {q : K} (hq : IsGenericQuantumParameter q)
    {n m K_deg : ℕ} {x : DotAlgRing K (Units.mk0 q hq.ne_zero) (nBoundedSumFinset m n K_deg)}
    {y : DotAlgTrunc K q m n K_deg}
    (h : dotAlgToOfFinset (u := Units.mk0 q hq.ne_zero) hq (IsNBounded n)
      (nBoundedSumFinset m n K_deg) (K_deg : ℤ) (fun _ ↦ mem_nBoundedSumFinset) x = y) :
    qExtNMDegDotAlgTruncRep hq n m K_deg y =
      qExtNMDegDotAlgRep (u := Units.mk0 q hq.ne_zero) hq.sub_inv_ne_zero n m K_deg x := by
  subst h
  have h := dotAlgRingEquivDotAlgOfFinset_apply (u := Units.mk0 q hq.ne_zero) hq (IsNBounded n)
    (nBoundedSumFinset m n K_deg) (K_deg : ℤ) (fun _ ↦ mem_nBoundedSumFinset) x
  exact (congrArg (qExtNMDegDotAlgTruncRep hq n m K_deg) h.symm).trans
    (congrArg (qExtNMDegDotAlgRep (u := Units.mk0 q hq.ne_zero) hq.sub_inv_ne_zero n m K_deg)
      (AlgEquiv.symm_apply_apply _ x))

/-- The action of $\dot{\mathcal{A}}^n(\mathfrak{gl}_m)_K$ sends the idempotent
$\mathbf{1}_\nu$ to the projection onto the $\nu$-weight space. -/
theorem qExtNMDegDotAlgTruncRep_idemp {q : K} (hq : IsGenericQuantumParameter q)
    (n m K_deg : ℕ) (ν : nBoundedSumFinset m n K_deg) :
    qExtNMDegDotAlgTruncRep hq n m K_deg (DotAlgOfFinset.idemp ν) = qExtNMWeightProj ν.val :=
  (qExtNMDegDotAlgTruncRep_eq hq (dotAlgToOfFinset_idemp ..)).trans
    (qExtNMDegDotAlgRep_idemp _ n m K_deg ν)

/-- The action of $\dot{\mathcal{A}}^n(\mathfrak{gl}_m)_K$ sends $E_p$ to `qExtNMLadderE q p`. -/
theorem qExtNMDegDotAlgTruncRep_eDivElem_one {q : K} (hq : IsGenericQuantumParameter q)
    (n m K_deg : ℕ) (p : Fin (m - 1)) :
    qExtNMDegDotAlgTruncRep hq n m K_deg (DotAlgOfFinset.eDivElem p 1) = qExtNMLadderE q p :=
  (qExtNMDegDotAlgTruncRep_eq hq (dotAlgToOfFinset_genE ..)).trans
    (qExtNMDegDotAlgRep_genE _ n m K_deg p)

/-- The action of $\dot{\mathcal{A}}^n(\mathfrak{gl}_m)_K$ sends $F_p$ to `qExtNMLadderF q p`. -/
theorem qExtNMDegDotAlgTruncRep_fDivElem_one {q : K} (hq : IsGenericQuantumParameter q)
    (n m K_deg : ℕ) (p : Fin (m - 1)) :
    qExtNMDegDotAlgTruncRep hq n m K_deg (DotAlgOfFinset.fDivElem p 1) = qExtNMLadderF q p :=
  (qExtNMDegDotAlgTruncRep_eq hq (dotAlgToOfFinset_genF ..)).trans
    (qExtNMDegDotAlgRep_genF _ n m K_deg p)

/-- The actions of $\dot{\mathcal{A}}^n(\mathfrak{gl}_m)_K$ and of $U_q(\mathfrak{sl}_n)$ on
$\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ commute. -/
theorem qExtNMDegDotAlgTruncRep_comm_uqSl {q : K} (hq : IsGenericQuantumParameter q)
    (n m K_deg : ℕ) (a : DotAlgTrunc K q m n K_deg) (x : UqSl K q n) :
    qExtNMDegDotAlgTruncRep hq n m K_deg a ∘ₗ qExtNMDegUqSlAlgHom q n m K_deg x =
      qExtNMDegUqSlAlgHom q n m K_deg x ∘ₗ
        qExtNMDegDotAlgTruncRep hq n m K_deg a := by
  rw [qExtNMDegUqSlAlgHom_of_ne hq.sub_inv_ne_zero]
  exact qExtNMDegDotAlgRep_comm_dual (u := Units.mk0 q hq.ne_zero) hq n m K_deg _ _

/-- **Theorem 4.2.2(2) (`th:qSkewHowe`, part 2)**: for a transcendental parameter `q` and
$0 \le K \le m n$, the action `qExtNMDegDotAlgTruncRep` maps the truncated idempotent algebra
$\dot{\mathcal{A}}^n(\mathfrak{gl}_m)_K$ isomorphically onto the commutant of the image of
$U_q(\mathfrak{sl}_n)$ in the endomorphisms of
$\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$. -/
def quantumSkewHoweDoubleCentralizerUqSl [CharZero K] {q : K}
    (hq : Transcendental ℚ q) (n m K_deg : ℕ) (hK : K_deg ≤ m * n) :
    DotAlgTrunc K q m n K_deg ≃ₐ[K]
      Subalgebra.centralizer K
        (Set.range (qExtNMDegUqSlAlgHom q n m K_deg)) :=
  let u : Kˣ := Units.mk0 q hq.ne_zero
  let hgen := isGenericQuantumParameter_of_transcendental hq
  ((dotAlgRingEquivDotAlgOfFinset (u := u) hgen (IsNBounded n) (nBoundedSumFinset m n K_deg)
      (K_deg : ℤ) (fun _ ↦ mem_nBoundedSumFinset)).symm.trans
    (quantumSkewHoweDoubleCentralizerA (u := u) hq n m K_deg hK)).trans <|
    Subalgebra.equivOfEq _ _ <| by
      rw [qExtNMDegUqSlAlgHom_of_ne hgen.sub_inv_ne_zero]
      exact (centralizer_range_comp_uqSlToDotAlgRing (u := u) hgen
        (fun _ hη ↦ (mem_nBoundedSumFinset.mp hη).right)
        (qExtNMDegDualDotAlgRep hgen.sub_inv_ne_zero n m K_deg)).symm

/-- The isomorphism `quantumSkewHoweDoubleCentralizerUqSl` of Theorem 4.2.2(2) is the action
`qExtNMDegDotAlgTruncRep` of $\dot{\mathcal{A}}^n(\mathfrak{gl}_m)_K$. -/
theorem quantumSkewHoweDoubleCentralizerUqSl_coe [CharZero K] {q : K} (hq : Transcendental ℚ q)
    (n m K_deg : ℕ) (hK : K_deg ≤ m * n) (a : DotAlgTrunc K q m n K_deg) :
    (quantumSkewHoweDoubleCentralizerUqSl hq n m K_deg hK a).val =
      qExtNMDegDotAlgTruncRep (isGenericQuantumParameter_of_transcendental hq) n m K_deg a :=
  quantumSkewHoweDoubleCentralizerA_coe (u := Units.mk0 q hq.ne_zero) hq n m K_deg hK _

end UqSlDotAlg

end Papers.arxiv_1210_6437
