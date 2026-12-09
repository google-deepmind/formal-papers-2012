/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.QuantumSkewHoweBimodule

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantum Skew Howe Duality and Theorem 4.4.1 (`th:functorfullyfaithful`)

Completes §4.2–§4.4 of Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality*
(`arXiv:1210.6437v4`):

1. **The $U_q(\mathfrak{sl}_n)$-action on $\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$
   and Theorem 4.2.2(2) (`quantumSkewHoweDoubleCentralizerUqSl`)**:
   factors the $U_q(\mathfrak{sl}_n)$-action through `uqSlToDotAlgRing`, proves that its centralizer
   on `QExtNMDeg K n m K_deg` equals the centralizer of `qExtNMDegDualDotAlgRep`, and deduces the
   exact double-centralizer algebra isomorphism
   $$\dot{\mathcal{A}}^n(\mathfrak{gl}_m)_K \cong
     \mathrm{End}_{U_q(\mathfrak{sl}_n)}\!\left(\bigwedge_q^K(\mathbb{C}_q^n \otimes
       \mathbb{C}_q^m)\right).$$
2. **Tensor product model and Theorem 4.2.2(4) (`qExtTensorWeightEquiv`)**:
   identifies the $\underline{k}$-weight space of $\bigwedge_q^K(\mathbb{C}_q^n \otimes
   \mathbb{C}_q^m)$ as a $U_q(\mathfrak{sl}_n)$-module with
   $\bigwedge_q^{k_1}\mathbb{C}_q^n \otimes \cdots \otimes \bigwedge_q^{k_m}\mathbb{C}_q^n$,
   intertwining `qExtNMLadderE` with `repTensorLadderF` and `qExtNMLadderF` with `repTensorLadderE`.
3. **The functors $\Phi_m$, $\Phi_m^n$ and Theorem 4.4.1 (`th:functorfullyfaithful`)**:
   constructs `phiFunctor` and `phiTruncFunctor`, computes them on $E_p, F_p$, proves that
   `phiTruncFunctor` is faithful on all objects and induces an isomorphism on every Hom-space
   $\mathrm{Hom}(\underline{k}, \underline{l})$ with $\sum k_j = \sum l_j$ (or when either weight is
   not $n$-bounded), and records the counterexample when $\sum k_j \neq \sum l_j$ differ by a
   multiple of $n$.
-/

public noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

/-! ### 1. $U_q(\mathfrak{sl}_n)$-Action via `DotAlgRing` and Theorem 4.2.2(2) -/

section UqSlDotAlg

variable {K : Type u} [Field K]

private theorem weightPairing_simpleRoot {n : ℕ} (i j : Fin (n - 1)) :
    weightPairing (simpleRoot j) i = cartanEntry i j := by
  simp only [weightPairing, simpleRoot]
  by_cases hij : i = j
  · subst hij
    rw [cartanEntry_self]
    simp
  · have hijv : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    by_cases h1 : i.val + 1 = j.val
    · rw [cartanEntry_of_adj (Or.inl h1)]
      have hb : ¬ (i.val = j.val + 1) := by omega
      simp [hijv, hb, h1]
    · by_cases h2 : j.val + 1 = i.val
      · rw [cartanEntry_of_adj (Or.inr h2)]
        have hb : ¬ (j.val + 1 + 1 = j.val) := by omega
        simp [← h2, hb]
      · have hdist : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val := by omega
        rw [cartanEntry_of_dist hdist]
        have hb : ¬ (i.val = j.val + 1) := Ne.symm h2
        simp [hijv, hb, h1]

/-- Canonical $K$-algebra homomorphism $U_q(\mathfrak{sl}_n) \to \mathrm{DotAlgRing}(K, u, S)$
sending CKM generators `(ckmE, ckmF, ckmK, ckmKInv)` to `(genE, genF, ∑ q^{⟨η, α_i⟩} 1_η,
∑ q^{-⟨η, α_i⟩} 1_η)`. -/
def uqSlToDotAlgRing (u : Kˣ) (hq : (u : K) - (u : K)⁻¹ ≠ 0) {n : ℕ}
    (S : Finset (GlWeight n)) : UqSl K (u : K) n →ₐ[K] DotAlgRing K u S :=
  let q : K := u
  have hq0 : q ≠ 0 := u.ne_zero
  let fE : Fin (n - 1) → DotAlgRing K u S := DotAlgRing.genF u
  let fF : Fin (n - 1) → DotAlgRing K u S := DotAlgRing.genE u
  let fK : Fin (n - 1) → DotAlgRing K u S :=
    fun i ↦ ∑ η : S, (q ^ (-weightPairing η.val i)) • DotAlgRing.idemp u η
  let fKInv : Fin (n - 1) → DotAlgRing K u S :=
    fun i ↦ ∑ η : S, (q ^ (weightPairing η.val i)) • DotAlgRing.idemp u η
  have hfK_idemp : ∀ i (ν : S),
      fK i * DotAlgRing.idemp u ν = (q ^ (-weightPairing ν.val i)) • DotAlgRing.idemp u ν := by
    intro i ν
    simp only [fK, Finset.sum_mul, smul_mul_assoc, DotAlgRing.idemp_mul]
    rw [Finset.sum_eq_single ν]
    · simp
    · intro η _ hne; simp [hne]
    · simp
  liftTypeA fE fF fK fKInv
    (fun i ↦ by
      simp only [fK, fKInv]
      rw [Finset.sum_mul, ← DotAlgRing.sum_idemp (u := u) (S := S)]
      apply Finset.sum_congr rfl; intro η _
      rw [Finset.mul_sum, Finset.sum_eq_single η]
      · rw [smul_mul_assoc, mul_smul_comm, smul_smul, DotAlgRing.idemp_mul]
        simp only [↓reduceIte, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, one_smul]
      · intro η' _ hne
        rw [smul_mul_assoc, mul_smul_comm, DotAlgRing.idemp_mul]
        simp only [hne.symm, ↓reduceIte, smul_zero]
      · simp)
    (fun i ↦ by
      simp only [fK, fKInv]
      rw [Finset.sum_mul, ← DotAlgRing.sum_idemp (u := u) (S := S)]
      apply Finset.sum_congr rfl; intro η _
      rw [Finset.mul_sum, Finset.sum_eq_single η]
      · rw [smul_mul_assoc, mul_smul_comm, smul_smul, DotAlgRing.idemp_mul]
        simp only [↓reduceIte, ← zpow_add₀ hq0, add_neg_cancel, zpow_zero, one_smul]
      · intro η' _ hne
        rw [smul_mul_assoc, mul_smul_comm, DotAlgRing.idemp_mul]
        simp only [hne.symm, ↓reduceIte, smul_zero]
      · simp)
    (fun i j ↦ by
      simp only [fK]
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro η _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_eq_single η, Finset.sum_eq_single η]
      · rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
          mul_comm]
      · intro η' _ hne
        rw [smul_mul_assoc, mul_smul_comm, DotAlgRing.idemp_mul]
        simp only [hne.symm, ↓reduceIte, smul_zero]
      · simp
      · intro η' _ hne
        rw [smul_mul_assoc, mul_smul_comm, DotAlgRing.idemp_mul]
        simp only [hne.symm, ↓reduceIte, smul_zero]
      · simp)
    (fun i j ↦ by
      rw [← mul_one (fK i * fE j), ← DotAlgRing.sum_idemp (u := u) (S := S), Finset.mul_sum]
      simp only [fK, fE, Finset.mul_sum, mul_smul_comm, Finset.smul_sum]
      apply Finset.sum_congr rfl; intro ν _
      rw [mul_assoc, DotAlgRing.f_mul_idemp]
      by_cases h : ν.val - simpleRoot j ∈ S
      · simp only [h, ↓reduceDIte, ← mul_assoc]
        -- Refold `fK i` to apply `hfK_idemp`.
        change (fK i * DotAlgRing.idemp u ⟨ν.val - simpleRoot j, h⟩) * DotAlgRing.genF u j = _
        rw [hfK_idemp, smul_mul_assoc, smul_smul, ← zpow_add₀ hq0,
          weightPairing_sub, weightPairing_simpleRoot]
        congr 2; ring
      · simp [h])
    (fun i j ↦ by
      rw [← mul_one (fK i * fF j), ← DotAlgRing.sum_idemp (u := u) (S := S), Finset.mul_sum]
      simp only [fK, fF, Finset.mul_sum, mul_smul_comm, Finset.smul_sum]
      apply Finset.sum_congr rfl; intro ν _
      rw [mul_assoc, DotAlgRing.e_mul_idemp]
      by_cases h : ν.val + simpleRoot j ∈ S
      · simp only [h, ↓reduceDIte, ← mul_assoc]
        -- Refold `fK i` to apply `hfK_idemp`.
        change (fK i * DotAlgRing.idemp u ⟨ν.val + simpleRoot j, h⟩) * DotAlgRing.genE u j = _
        rw [hfK_idemp, smul_mul_assoc, smul_smul, ← zpow_add₀ hq0,
          weightPairing_add, weightPairing_simpleRoot]
        congr 2; ring
      · simp [h])
    (fun i ↦ by
      have hsub : fE i * fF i - fF i * fE i =
          -(DotAlgRing.genE u i * DotAlgRing.genF u i -
            DotAlgRing.genF u i * DotAlgRing.genE u i) := by
        simp [fE, fF]
      rw [hsub, DotAlgRing.ef_comm_same]
      simp only [fK, fKInv, ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro η _
      rw [← sub_smul, smul_smul, ← neg_smul, ringQInt_eq_quantumInteger u hq]
      congr 1
      rw [quantumInteger_def]
      field_simp [hq]
      ring)
    (fun i j hij ↦ (DotAlgRing.ef_comm_ne hij.symm).symm)
    (fun i j h ↦ DotAlgRing.ff_comm (by omega))
    (fun i j h ↦ DotAlgRing.ee_comm (by omega))
    (fun i j h ↦ by
      have hser := DotAlgRing.serre_f (R := K) (u := u) (S := S) h
      have hu : ((u : K) + ((u⁻¹ : Kˣ) : K)) = q + q⁻¹ := by simp [q]
      rw [hu] at hser
      have h1 : fE i * fE i * fE j + fE j * (fE i * fE i) =
          (q + q⁻¹) • (fE i * fE j * fE i) := by
        simpa [fE, mul_assoc] using hser
      rw [sub_add_eq_add_sub, h1, sub_self])
    (fun i j h ↦ by
      have hser := DotAlgRing.serre_e (R := K) (u := u) (S := S) h
      have hu : ((u : K) + ((u⁻¹ : Kˣ) : K)) = q + q⁻¹ := by simp [q]
      rw [hu] at hser
      have h1 : fF i * fF i * fF j + fF j * (fF i * fF i) =
          (q + q⁻¹) • (fF i * fF j * fF i) := by
        simpa [fF, mul_assoc] using hser
      rw [sub_add_eq_add_sub, h1, sub_self])

@[simp] theorem uqSlToDotAlgRing_ckmE (u : Kˣ) (hq : (u : K) - (u : K)⁻¹ ≠ 0) {n : ℕ}
    (S : Finset (GlWeight n)) (i : Fin (n - 1)) :
    uqSlToDotAlgRing u hq S (ckmE (u : K) i) = DotAlgRing.genE u i := by
  simp [uqSlToDotAlgRing, ckmE]

@[simp] theorem uqSlToDotAlgRing_ckmF (u : Kˣ) (hq : (u : K) - (u : K)⁻¹ ≠ 0) {n : ℕ}
    (S : Finset (GlWeight n)) (i : Fin (n - 1)) :
    uqSlToDotAlgRing u hq S (ckmF (u : K) i) = DotAlgRing.genF u i := by
  simp [uqSlToDotAlgRing, ckmF]

@[simp] theorem uqSlToDotAlgRing_ckmK (u : Kˣ) (hq : (u : K) - (u : K)⁻¹ ≠ 0) {n : ℕ}
    (S : Finset (GlWeight n)) (i : Fin (n - 1)) :
    uqSlToDotAlgRing u hq S (ckmK (u : K) i) =
      ∑ η : S, ((u : K) ^ (weightPairing η.val i)) • DotAlgRing.idemp u η := by
  simp [uqSlToDotAlgRing, ckmK]

@[simp] theorem uqSlToDotAlgRing_ckmKInv (u : Kˣ) (hq : (u : K) - (u : K)⁻¹ ≠ 0) {n : ℕ}
    (S : Finset (GlWeight n)) (i : Fin (n - 1)) :
    uqSlToDotAlgRing u hq S (ckmKInv (u : K) i) =
      ∑ η : S, ((u : K) ^ (-weightPairing η.val i)) • DotAlgRing.idemp u η := by
  simp [uqSlToDotAlgRing, ckmKInv]

/-- The $U_q(\mathfrak{sl}_n)$-representation on `QExtNMDeg K n m K_deg` factored through
`qExtNMDegDualDotAlgRep`. -/
def qExtNMDegUqSlAlgHom {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0) (n m K_deg : ℕ) :
    UqSl K (u : K) n →ₐ[K] Module.End K (QExtNMDeg K n m K_deg) :=
  (qExtNMDegDualDotAlgRep hq n m K_deg).comp (uqSlToDotAlgRing u hq (nBoundedSumFinset n m K_deg))

@[simp] theorem qExtNMDegUqSlAlgHom_ckmE {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (n m K_deg : ℕ) (i : Fin (n - 1)) :
    qExtNMDegUqSlAlgHom hq n m K_deg (ckmE (u : K) i) =
      qExtNMDegDualDotAlgRep hq n m K_deg (DotAlgRing.genE u i) := by
  simp [qExtNMDegUqSlAlgHom]

@[simp] theorem qExtNMDegUqSlAlgHom_ckmF {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (n m K_deg : ℕ) (i : Fin (n - 1)) :
    qExtNMDegUqSlAlgHom hq n m K_deg (ckmF (u : K) i) =
      qExtNMDegDualDotAlgRep hq n m K_deg (DotAlgRing.genF u i) := by
  simp [qExtNMDegUqSlAlgHom]

@[simp] theorem qExtNMDegUqSlAlgHom_ckmK {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (n m K_deg : ℕ) (i : Fin (n - 1)) :
    qExtNMDegUqSlAlgHom hq n m K_deg (ckmK (u : K) i) =
      ∑ η : nBoundedSumFinset n m K_deg,
        ((u : K) ^ (weightPairing η.val i)) •
          qExtNMDegDualDotAlgRep hq n m K_deg (DotAlgRing.idemp u η) := by
  simp [qExtNMDegUqSlAlgHom, map_sum, map_smul]

@[simp] theorem qExtNMDegUqSlAlgHom_ckmKInv {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (n m K_deg : ℕ) (i : Fin (n - 1)) :
    qExtNMDegUqSlAlgHom hq n m K_deg (ckmKInv (u : K) i) =
      ∑ η : nBoundedSumFinset n m K_deg,
        ((u : K) ^ (-weightPairing η.val i)) •
          qExtNMDegDualDotAlgRep hq n m K_deg (DotAlgRing.idemp u η) := by
  simp [qExtNMDegUqSlAlgHom, map_sum, map_smul]

/-- Two `GlWeight n` with the same coordinate sum and the same simple-root pairings are equal. -/
theorem glWeight_eq_of_weightSum_eq_of_weightPairing_eq {n : ℕ} {η η' : GlWeight n}
    (hsum : weightSum η = weightSum η')
    (hpair : ∀ i : Fin (n - 1), weightPairing η i = weightPairing η' i) :
    η = η' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · funext i; exact Fin.elim0 i
  · have hdiff : ∀ (r : ℕ) (hr : r < n),
        η ⟨r, hr⟩ - η ⟨0, hn⟩ = η' ⟨r, hr⟩ - η' ⟨0, hn⟩ := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        have hstep := hpair ⟨r, by omega⟩
        simp only [weightPairing] at hstep
        have hprev := ih (by omega)
        linarith
    have hsum_diff :
        (∑ j : Fin n, (η j - η ⟨0, hn⟩)) = ∑ j : Fin n, (η' j - η' ⟨0, hn⟩) :=
      Finset.sum_congr rfl fun j _ ↦ hdiff j.val j.isLt
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_diff
    dsimp only [weightSum] at hsum; rw [hsum] at hsum_diff
    have hn0 : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn)
    have h0 : η ⟨0, hn⟩ = η' ⟨0, hn⟩ := by
      have : (n : ℤ) * (η ⟨0, hn⟩ - η' ⟨0, hn⟩) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hn0)
    funext j
    have hj := hdiff j.val j.isLt
    rw [h0] at hj
    linarith

/-- On `QExtNMDeg K n m K_deg`, the centralizer of $U_q(\mathfrak{sl}_n)$ equals the centralizer
of the dual `DotAlgRing` action `qExtNMDegDualDotAlgRep`. -/
theorem centralizer_qExtNMDegUqSl_eq_dualDotAlg [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (n m K_deg : ℕ) :
    let hq' := HeckeAlgebra.sub_inv_ne_zero_of_transcendental hq
    letI : Module (UqSl K (u : K) n) (QExtNMDeg K n m K_deg) :=
      Module.compHom _ (qExtNMDegUqSlAlgHom hq' n m K_deg).toRingHom
    letI : IsScalarTower K (UqSl K (u : K) n) (QExtNMDeg K n m K_deg) :=
      ⟨fun c a v ↦ congrArg (· v) (map_smul (qExtNMDegUqSlAlgHom hq' n m K_deg) c a)⟩
    letI : Module (DotAlgRing K u (nBoundedSumFinset n m K_deg)) (QExtNMDeg K n m K_deg) :=
      Module.compHom _ (qExtNMDegDualDotAlgRep hq' n m K_deg).toRingHom
    letI : IsScalarTower K (DotAlgRing K u (nBoundedSumFinset n m K_deg))
        (QExtNMDeg K n m K_deg) :=
      ⟨fun c b v ↦ congrArg (· v) (map_smul (qExtNMDegDualDotAlgRep hq' n m K_deg) c b)⟩
    Subalgebra.centralizer K
        (Set.range (Algebra.lsmul K K (QExtNMDeg K n m K_deg) (A := UqSl K (u : K) n))) =
      Subalgebra.centralizer K
        (Set.range (Algebra.lsmul K K (QExtNMDeg K n m K_deg)
          (A := DotAlgRing K u (nBoundedSumFinset n m K_deg)))) := by
  let hq' := HeckeAlgebra.sub_inv_ne_zero_of_transcendental hq
  let S := nBoundedSumFinset n m K_deg
  let ρB := qExtNMDegDualDotAlgRep hq' n m K_deg
  let ρU := qExtNMDegUqSlAlgHom hq' n m K_deg
  let _ : Module (UqSl K (u : K) n) (QExtNMDeg K n m K_deg) :=
    Module.compHom _ ρU.toRingHom
  let _ : IsScalarTower K (UqSl K (u : K) n) (QExtNMDeg K n m K_deg) :=
    ⟨fun c a v ↦ congrArg (· v) (map_smul ρU c a)⟩
  let _ : Module (DotAlgRing K u S) (QExtNMDeg K n m K_deg) :=
    Module.compHom _ ρB.toRingHom
  let _ : IsScalarTower K (DotAlgRing K u S) (QExtNMDeg K n m K_deg) :=
    ⟨fun c b v ↦ congrArg (· v) (map_smul ρB c b)⟩
  have hzpow_inj : ∀ a b : ℤ, (u : K) ^ a = (u : K) ^ b → a = b := by
    intro a b hab
    wlog hle : a ≤ b generalizing a b
    · exact (this b a hab.symm (by omega)).symm
    have hdiff : (u : K) ^ (b - a).toNat = (u : K) ^ (0 : ℕ) := by
      have hcast : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
      rw [← zpow_natCast, hcast, zpow_sub₀ u.ne_zero, hab, div_self (zpow_ne_zero _ u.ne_zero),
        pow_zero]
    have h0 := pow_injective_of_transcendental hq _ _ hdiff
    omega
  apply le_antisymm
  · intro T hT
    rw [Subalgebra.mem_centralizer_iff] at hT ⊢
    rintro _ ⟨b, rfl⟩
    -- Unfold `Algebra.lsmul` under `Module.compHom` to `ρB`.
    change ρB b * T = T * ρB b
    have hcomm_gen : ∀ g : DotAlgGen n S,
        ρB (DotAlgRing.mkAlgHom (FreeAlgebra.ι K g)) * T =
          T * ρB (DotAlgRing.mkAlgHom (FreeAlgebra.ι K g)) := by
      intro g
      cases g with
      | genE i =>
        have h := hT (Algebra.lsmul K K (QExtNMDeg K n m K_deg) (ckmE (u : K) i))
          ⟨ckmE (u : K) i, rfl⟩
        -- Unfold `Algebra.lsmul` under `Module.compHom` to `ρU` in `h`.
        change ρU (ckmE (u : K) i) * T = T * ρU (ckmE (u : K) i) at h
        simpa [ρU, ρB, DotAlgRing.genE] using h
      | genF i =>
        have h := hT (Algebra.lsmul K K (QExtNMDeg K n m K_deg) (ckmF (u : K) i))
          ⟨ckmF (u : K) i, rfl⟩
        -- Unfold `Algebra.lsmul` under `Module.compHom` to `ρU` in `h`.
        change ρU (ckmF (u : K) i) * T = T * ρU (ckmF (u : K) i) at h
        simpa [ρU, ρB, DotAlgRing.genF] using h
      | idemp η =>
        -- Fold `DotAlgRing.mkAlgHom (FreeAlgebra.ι K (.idemp η))` into `DotAlgRing.idemp u η`.
        change ρB (DotAlgRing.idemp u η) * T = T * ρB (DotAlgRing.idemp u η)
        have hK_comm : ∀ i : Fin (n - 1),
            ρU (ckmK (u : K) i) * T = T * ρU (ckmK (u : K) i) := fun i ↦
          hT (Algebra.lsmul K K (QExtNMDeg K n m K_deg) (ckmK (u : K) i)) ⟨ckmK (u : K) i, rfl⟩
        have hK_idemp : ∀ (i : Fin (n - 1)) (ν : S),
            ρU (ckmK (u : K) i) * ρB (DotAlgRing.idemp u ν) =
              ((u : K) ^ (weightPairing ν.val i)) • ρB (DotAlgRing.idemp u ν) := by
          intro i ν
          simp only [ρU, ρB, qExtNMDegUqSlAlgHom_ckmK, Finset.sum_mul, smul_mul_assoc, ← map_mul,
            DotAlgRing.idemp_mul]
          rw [Finset.sum_eq_single ν]
          · simp
          · intro ν' _ hne; simp [hne]
          · simp
        have hidemp_K : ∀ (i : Fin (n - 1)) (ν : S),
            ρB (DotAlgRing.idemp u ν) * ρU (ckmK (u : K) i) =
              ((u : K) ^ (weightPairing ν.val i)) • ρB (DotAlgRing.idemp u ν) := by
          intro i ν
          simp only [ρU, ρB, qExtNMDegUqSlAlgHom_ckmK, Finset.mul_sum, mul_smul_comm, ← map_mul,
            DotAlgRing.idemp_mul]
          rw [Finset.sum_eq_single ν]
          · simp
          · intro ν' _ hne; simp [hne.symm]
          · simp
        have hoff : ∀ ν ν' : S, ν ≠ ν' →
            ρB (DotAlgRing.idemp u ν') * T * ρB (DotAlgRing.idemp u ν) = 0 := by
          intro ν ν' hne
          have hpair_ne : ∃ i : Fin (n - 1), weightPairing ν.val i ≠ weightPairing ν'.val i := by
            by_contra hall; push Not at hall
            have hsum1 := (mem_nBoundedSumFinset.mp ν.property).right
            have hsum2 := (mem_nBoundedSumFinset.mp ν'.property).right
            exact hne (Subtype.ext (glWeight_eq_of_weightSum_eq_of_weightPairing_eq
              (hsum1.trans hsum2.symm) hall))
          obtain ⟨i, hi⟩ := hpair_ne
          have h1 : ((u : K) ^ (weightPairing ν'.val i)) •
                (ρB (DotAlgRing.idemp u ν') * T * ρB (DotAlgRing.idemp u ν)) =
              ((u : K) ^ (weightPairing ν.val i)) •
                (ρB (DotAlgRing.idemp u ν') * T * ρB (DotAlgRing.idemp u ν)) := by
            calc ((u : K) ^ (weightPairing ν'.val i)) •
                  (ρB (DotAlgRing.idemp u ν') * T * ρB (DotAlgRing.idemp u ν))
                = (ρB (DotAlgRing.idemp u ν') * ρU (ckmK (u : K) i)) * T *
                    ρB (DotAlgRing.idemp u ν) := by
                  rw [hidemp_K, smul_mul_assoc, smul_mul_assoc]
              _ = ρB (DotAlgRing.idemp u ν') * (ρU (ckmK (u : K) i) * T) *
                    ρB (DotAlgRing.idemp u ν) := by simp [mul_assoc]
              _ = ρB (DotAlgRing.idemp u ν') * (T * ρU (ckmK (u : K) i)) *
                    ρB (DotAlgRing.idemp u ν) := by rw [hK_comm i]
              _ = ρB (DotAlgRing.idemp u ν') * T *
                    (ρU (ckmK (u : K) i) * ρB (DotAlgRing.idemp u ν)) := by simp [mul_assoc]
              _ = ((u : K) ^ (weightPairing ν.val i)) •
                    (ρB (DotAlgRing.idemp u ν') * T * ρB (DotAlgRing.idemp u ν)) := by
                  rw [hK_idemp, mul_smul_comm]
          have hsub : (((u : K) ^ (weightPairing ν'.val i)) - ((u : K) ^ (weightPairing ν.val i))) •
              (ρB (DotAlgRing.idemp u ν') * T * ρB (DotAlgRing.idemp u ν)) = 0 := by
            rw [sub_smul, h1, sub_self]
          have hcoeff : ((u : K) ^ (weightPairing ν'.val i)) -
              ((u : K) ^ (weightPairing ν.val i)) ≠ 0 :=
            sub_ne_zero.mpr fun heq ↦ hi ((hzpow_inj _ _ heq).symm)
          exact (smul_eq_zero.mp hsub).resolve_left hcoeff
        have hsum1 : ∑ ν : S, ρB (DotAlgRing.idemp u ν) = 1 := by
          rw [← map_sum, DotAlgRing.sum_idemp, map_one]
        calc ρB (DotAlgRing.idemp u η) * T
            = ρB (DotAlgRing.idemp u η) * T * (∑ ν : S, ρB (DotAlgRing.idemp u ν)) := by
              rw [hsum1, mul_one]
          _ = ∑ ν : S, ρB (DotAlgRing.idemp u η) * T * ρB (DotAlgRing.idemp u ν) := by
              rw [Finset.mul_sum]
          _ = ρB (DotAlgRing.idemp u η) * T * ρB (DotAlgRing.idemp u η) := by
              rw [Finset.sum_eq_single η]
              · intro ν _ hne; exact hoff ν η hne
              · simp
          _ = ∑ ν' : S, ρB (DotAlgRing.idemp u ν') * T * ρB (DotAlgRing.idemp u η) := by
              rw [Finset.sum_eq_single η]
              · intro ν' _ hne; exact hoff η ν' hne.symm
              · simp
          _ = (∑ ν' : S, ρB (DotAlgRing.idemp u ν')) * T * ρB (DotAlgRing.idemp u η) := by
              simp only [Finset.sum_mul]
          _ = T * ρB (DotAlgRing.idemp u η) := by rw [hsum1, one_mul]
    obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective K (DotAlgRel (R := K) u S) b
    induction z using FreeAlgebra.induction with
    | grade0 r =>
      have : ρB (DotAlgRing.mkAlgHom (algebraMap K _ r)) = algebraMap K _ r := by
        rw [AlgHom.commutes, AlgHom.commutes]
      rw [this, Algebra.commutes]
    | grade1 g => exact hcomm_gen g
    | mul x y ihx ihy =>
      rw [map_mul, map_mul, mul_assoc, ihy, ← mul_assoc, ihx, mul_assoc]
    | add x y ihx ihy =>
      rw [map_add, map_add, add_mul, mul_add, ihx, ihy]
  · intro T hT
    rw [Subalgebra.mem_centralizer_iff] at hT ⊢
    rintro _ ⟨a, rfl⟩
    exact hT (Algebra.lsmul K K (QExtNMDeg K n m K_deg)
      (uqSlToDotAlgRing u hq' S a)) ⟨uqSlToDotAlgRing u hq' S a, rfl⟩

/-- **Theorem 4.2.2(2) (`th:qSkewHowe`, part 2)**: for a transcendental parameter `u` and
$0 \le K \le m n$, the truncated idempotent algebra $\dot{\mathcal{A}}^n(\mathfrak{gl}_m)_K$
maps isomorphically onto the $U_q(\mathfrak{sl}_n)$-commutant of
$\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$. -/
def quantumSkewHoweDoubleCentralizerUqSl [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (n m K_deg : ℕ) (hK : K_deg ≤ m * n) :
    let hq' := HeckeAlgebra.sub_inv_ne_zero_of_transcendental hq
    letI : Module (UqSl K (u : K) n) (QExtNMDeg K n m K_deg) :=
      Module.compHom _ (qExtNMDegUqSlAlgHom hq' n m K_deg).toRingHom
    letI : IsScalarTower K (UqSl K (u : K) n) (QExtNMDeg K n m K_deg) :=
      ⟨fun c a v ↦ congrArg (· v) (map_smul (qExtNMDegUqSlAlgHom hq' n m K_deg) c a)⟩
    DotAlgTrunc K (u : K) m n K_deg ≃ₐ[K]
      Subalgebra.centralizer K
        (Set.range (Algebra.lsmul K K (QExtNMDeg K n m K_deg) (A := UqSl K (u : K) n))) :=
  let hq' := HeckeAlgebra.sub_inv_ne_zero_of_transcendental hq
  let hgen := isGenericQuantumParameter_of_transcendental hq
  letI : Module (UqSl K (u : K) n) (QExtNMDeg K n m K_deg) :=
    Module.compHom _ (qExtNMDegUqSlAlgHom hq' n m K_deg).toRingHom
  letI : IsScalarTower K (UqSl K (u : K) n) (QExtNMDeg K n m K_deg) :=
    ⟨fun c a v ↦ congrArg (· v) (map_smul (qExtNMDegUqSlAlgHom hq' n m K_deg) c a)⟩
  letI : Module (DotAlgRing K u (nBoundedSumFinset n m K_deg)) (QExtNMDeg K n m K_deg) :=
    Module.compHom _ (qExtNMDegDualDotAlgRep hq' n m K_deg).toRingHom
  letI : IsScalarTower K (DotAlgRing K u (nBoundedSumFinset n m K_deg))
      (QExtNMDeg K n m K_deg) :=
    ⟨fun c b v ↦ congrArg (· v) (map_smul (qExtNMDegDualDotAlgRep hq' n m K_deg) c b)⟩
  let eBridge : DotAlgRing K u (nBoundedSumFinset m n K_deg) ≃ₐ[K]
      DotAlgTrunc K (u : K) m n K_deg :=
    dotAlgRingEquivDotAlgOfFinset hgen (IsNBounded n) (nBoundedSumFinset m n K_deg) (K_deg : ℤ)
      (fun _ ↦ mem_nBoundedSumFinset)
  let eDC := quantumSkewHoweDoubleCentralizerA hq n m K_deg hK
  let eEq := Subalgebra.equivOfEq _ _ (centralizer_qExtNMDegUqSl_eq_dualDotAlg hq n m K_deg).symm
  (eBridge.symm.trans eDC).trans eEq

theorem quantumSkewHoweDoubleCentralizerUqSl_coe [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (n m K_deg : ℕ) (hK : K_deg ≤ m * n)
    (a : DotAlgTrunc K (u : K) m n K_deg) :
    (quantumSkewHoweDoubleCentralizerUqSl hq n m K_deg hK a).val =
      qExtNMDegDotAlgRep (HeckeAlgebra.sub_inv_ne_zero_of_transcendental hq) n m K_deg
        ((dotAlgRingEquivDotAlgOfFinset (isGenericQuantumParameter_of_transcendental hq)
          (IsNBounded n) (nBoundedSumFinset m n K_deg) (K_deg : ℤ)
          (fun _ ↦ mem_nBoundedSumFinset)).symm a) := by
  simp [quantumSkewHoweDoubleCentralizerUqSl]

end UqSlDotAlg

/-! ### 2. Tensor Product Model and Theorem 4.2.2(4) (`qExtTensorWeightEquiv`) -/

section TensorModel

variable {K : Type u} [Field K]

/-- Action of `bzDualK` on a single column monomial `bzCol q S c`. -/
theorem bzDualK_bzCol (q : K) (hq0 : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (S : Finset (Fin n)) (c : Fin m) :
    bzDualK q hq0 i (bzCol q S c) = qExtKWeight q i S • bzCol q S c := by
  induction S using Finset.induction_on_max with
  | empty =>
    rw [bzCol_empty, map_one]
    simp [qExtKWeight]
  | insert a S hmax ih =>
    have haS : a ∉ S := fun h ↦ lt_irrefl a (hmax a h)
    rw [bzCol_insert_max q hmax, map_mul, ih, bzDualK_bzGen, smul_mul_assoc, mul_smul_comm,
      smul_smul]
    congr 1
    have hdisj : Disjoint ({a} : Finset (Fin n)) S := Finset.disjoint_singleton_left.mpr haS
    rw [← Finset.singleton_union, ← qExtKWeight_union hq0 i hdisj]
    congr 1
    simp only [bzKScale_eq, qExtKWeight, mem_singleton]
    have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    by_cases h1 : a.val = i.val
    · have ha1 : a = ⟨i.val, by omega⟩ := Fin.ext h1
      simp [ha1]
    · by_cases h2 : a.val = i.val + 1
      · have ha2 : a = ⟨i.val + 1, by omega⟩ := Fin.ext h2
        simp [ha2]
      · have ha1 : a ≠ ⟨i.val, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
        have ha2 : a ≠ ⟨i.val + 1, by omega⟩ := fun h ↦ h2 (congrArg Fin.val h)
        simp [h1, h2, Ne.symm ha1, Ne.symm ha2]

/-- Action of `bzDualKInv` on a single column monomial `bzCol q S c`. -/
theorem bzDualKInv_bzCol (q : K) (hq0 : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (S : Finset (Fin n)) (c : Fin m) :
    bzDualKInv q hq0 i (bzCol q S c) = qExtKWeight q⁻¹ i S • bzCol q S c := by
  induction S using Finset.induction_on_max with
  | empty =>
    rw [bzCol_empty, map_one]; simp [qExtKWeight]
  | insert a S hmax ih =>
    have haS : a ∉ S := fun h ↦ lt_irrefl a (hmax a h)
    rw [bzCol_insert_max q hmax, map_mul, ih, bzDualKInv_bzGen, smul_mul_assoc, mul_smul_comm,
      smul_smul]
    congr 1
    have hdisj : Disjoint ({a} : Finset (Fin n)) S := Finset.disjoint_singleton_left.mpr haS
    rw [← Finset.singleton_union, ← qExtKWeight_union (inv_ne_zero hq0) i hdisj]
    congr 1
    simp only [bzKScale_eq, qExtKWeight, mem_singleton]
    by_cases h1 : a.val = i.val
    · have ha1 : a = ⟨i.val, by omega⟩ := Fin.ext h1
      simp [ha1]
    · by_cases h2 : a.val = i.val + 1
      · have ha2 : a = ⟨i.val + 1, by omega⟩ := Fin.ext h2
        simp [ha2]
      · have ha1 : a ≠ ⟨i.val, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
        have ha2 : a ≠ ⟨i.val + 1, by omega⟩ := fun h ↦ h2 (congrArg Fin.val h)
        simp [h1, h2, Ne.symm ha1, Ne.symm ha2]

/-- Action of `bzDualE` on a single column monomial `bzCol q S c`. -/
theorem bzDualE_bzCol (q : K) (hq0 : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (S : Finset (Fin n)) (c : Fin m) :
    bzDualE q hq0 i (bzCol q S c) =
      if (⟨i.val + 1, by omega⟩ : Fin n) ∈ S ∧ (⟨i.val, by omega⟩ : Fin n) ∉ S then
        bzCol q (swapElem S ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩) c
      else 0 := by
  let a0 : Fin n := ⟨i.val, by omega⟩
  let b0 : Fin n := ⟨i.val + 1, by omega⟩
  have hab : a0 < b0 := Fin.mk_lt_mk.mpr (by omega)
  -- Fold `⟨i.val, _⟩` and `⟨i.val + 1, _⟩` into local abbreviations `a0` and `b0`.
  change bzDualE q hq0 i (bzCol q S c) =
    if b0 ∈ S ∧ a0 ∉ S then bzCol q (swapElem S b0 a0) c else 0
  induction S using Finset.induction_on_max with
  | empty =>
    rw [bzCol_empty, bzDualE_one]; simp
  | insert x S hmax ih =>
    have hxS : x ∉ S := fun h ↦ lt_irrefl x (hmax x h)
    rw [bzCol_insert_max q hmax, bzDualE_mul, ih, bzDualK_bzCol]
    have hgen : bzDualE q hq0 i (bzGen q x c) = if x = b0 then bzGen q a0 c else 0 :=
      bzDualE_bzGen q hq0 i x c
    rw [hgen]
    by_cases hxb : x = b0
    · subst hxb
      have hbS : b0 ∉ S := hxS
      simp only [hbS, false_and, ↓reduceIte, mul_zero, add_zero, mem_insert, true_or, true_and,
        not_or, hab.ne, not_false_eq_true]
      by_cases haS : a0 ∈ S
      · simp only [haS, not_true_eq_false, ↓reduceIte, mul_smul_comm]
        rw [bzGen_mul_bzCol]
        simp only [haS, ↓reduceIte, smul_zero]
      · simp only [haS, not_false_eq_true, ↓reduceIte, mul_smul_comm]
        have hlt_a0 : ∀ y ∈ S, y < a0 := fun y hy ↦ by
          have hyb : y < b0 := hmax y hy
          have hya : y ≠ a0 := fun h ↦ haS (h ▸ hy)
          rw [Fin.lt_def]; dsimp only [a0]
          have : y.val < i.val + 1 := hyb
          have : y.val ≠ i.val := fun h ↦ hya (Fin.ext h)
          omega
        have hkw : qExtKWeight q i S = 1 := by simp [qExtKWeight, a0, b0, haS, hbS]
        have hsw : swapElem (insert b0 S) b0 a0 = insert a0 S := by
          ext y; simp only [swapElem_mem_iff, mem_insert]
          by_cases hyb : y = b0
          · subst hyb; simp [hab.ne', hbS]
          · simp [hyb]
        rw [hkw, one_smul, hsw, bzCol_insert_max q hlt_a0]
    · simp only [hxb, ↓reduceIte, zero_mul, zero_add]
      by_cases hcond : b0 ∈ S ∧ a0 ∉ S
      · have hxa : x ≠ a0 := fun h ↦ by
          have := hmax b0 hcond.left; rw [h] at this; exact absurd (lt_trans hab this) (lt_irrefl _)
        have hcond' : b0 ∈ insert x S ∧ a0 ∉ insert x S := by
          refine ⟨mem_insert_of_mem hcond.left, fun ha ↦ ?_⟩
          rcases mem_insert.mp ha with rfl | haS
          · exact hxa rfl
          · exact hcond.right haS
        simp only [hcond.left, hcond.right, hcond'.left, hcond'.right, not_false_eq_true,
          and_self, ↓reduceIte]
        have hmax' : ∀ y ∈ swapElem S b0 a0, y < x := fun y hy ↦ by
          rcases swapElem_mem_iff.mp hy with rfl | ⟨_, hyS⟩
          · exact lt_trans hab (hmax b0 hcond.left)
          · exact hmax y hyS
        have hsw : swapElem (insert x S) b0 a0 = insert x (swapElem S b0 a0) := by
          ext y; simp only [swapElem_mem_iff, mem_insert]
          by_cases hyx : y = x
          · subst hyx; simp [hxb, hxa]
          · simp [hyx]
        rw [hsw, bzCol_insert_max q hmax']
      · have hcond' : ¬ (b0 ∈ insert x S ∧ a0 ∉ insert x S) := by
          rintro ⟨hb, ha⟩
          rcases mem_insert.mp hb with rfl | hbS
          · exact hxb rfl
          · exact hcond ⟨hbS, fun haS ↦ ha (mem_insert_of_mem haS)⟩
        simp only [hcond, hcond', ↓reduceIte, mul_zero]

/-- Action of `bzDualF` on a single column monomial `bzCol q S c`. -/
theorem bzDualF_bzCol (q : K) (hq0 : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (S : Finset (Fin n)) (c : Fin m) :
    bzDualF q hq0 i (bzCol q S c) =
      if (⟨i.val, by omega⟩ : Fin n) ∈ S ∧ (⟨i.val + 1, by omega⟩ : Fin n) ∉ S then
        bzCol q (swapElem S ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) c
      else 0 := by
  let a0 : Fin n := ⟨i.val, by omega⟩
  let b0 : Fin n := ⟨i.val + 1, by omega⟩
  have hab : a0 < b0 := Fin.mk_lt_mk.mpr (by omega)
  -- Fold `⟨i.val, _⟩` and `⟨i.val + 1, _⟩` into local abbreviations `a0` and `b0`.
  change bzDualF q hq0 i (bzCol q S c) =
    if a0 ∈ S ∧ b0 ∉ S then bzCol q (swapElem S a0 b0) c else 0
  induction S using Finset.induction_on_max with
  | empty =>
    rw [bzCol_empty, bzDualF_one]; simp
  | insert x S hmax ih =>
    have hxS : x ∉ S := fun h ↦ lt_irrefl x (hmax x h)
    rw [bzCol_insert_max q hmax, bzDualF_mul, ih, bzDualKInv_bzGen]
    have hgen : bzDualF q hq0 i (bzGen q x c) = if x = a0 then bzGen q b0 c else 0 :=
      bzDualF_bzGen q hq0 i x c
    rw [hgen]
    by_cases hxa : x = a0
    · subst hxa
      have haS : a0 ∉ S := hxS
      have hbS : b0 ∉ S := fun h ↦ absurd (lt_trans hab (hmax b0 h)) (lt_irrefl _)
      simp only [haS, false_and, ↓reduceIte, mul_zero, add_zero, mem_insert, true_or, true_and,
        not_or, hab.ne', not_false_eq_true, hbS]
      have hmax' : ∀ y ∈ S, y < b0 := fun y hy ↦ lt_trans (hmax y hy) hab
      have hsw : swapElem (insert a0 S) a0 b0 = insert b0 S := by
        ext y; simp only [swapElem_mem_iff, mem_insert]
        by_cases hya : y = a0
        · subst hya; simp [hab.ne, haS]
        · simp [hya]
      rw [hsw, bzCol_insert_max q hmax']
    · simp only [hxa, ↓reduceIte, zero_mul, zero_add]
      by_cases hxb : x = b0
      · subst hxb
        have hnot : ¬ (a0 ∈ insert b0 S ∧ b0 ∉ insert b0 S) := fun h ↦
          h.right (mem_insert_self _ _)
        simp only [hnot, ↓reduceIte]
        by_cases hcond : a0 ∈ S ∧ b0 ∉ S
        · simp only [hcond.left, hcond.right, not_false_eq_true, and_self, ↓reduceIte,
            smul_mul_assoc]
          rw [bzGen_mul_bzCol]
          have hmem : b0 ∈ swapElem S a0 b0 := swapElem_mem_iff.mpr (Or.inl rfl)
          simp only [hmem, ↓reduceIte, smul_zero]
        · simp only [hcond, ↓reduceIte, mul_zero]
      · have hscale : bzKScale q i x = 1 := by
          apply bzKScale_other
          · exact fun h ↦ hxa (Fin.ext h)
          · exact fun h ↦ hxb (Fin.ext h)
        rw [hscale, inv_one, one_smul]
        by_cases hcond : a0 ∈ S ∧ b0 ∉ S
        · have hcond' : a0 ∈ insert x S ∧ b0 ∉ insert x S := by
            refine ⟨mem_insert_of_mem hcond.left, fun hb ↦ ?_⟩
            rcases mem_insert.mp hb with rfl | hbS
            · exact hxb rfl
            · exact hcond.right hbS
          simp only [hcond.left, hcond.right, hcond'.left, hcond'.right, not_false_eq_true,
            and_self, ↓reduceIte]
          have hxgt : b0 < x := by
            have h1 : a0 < x := hmax a0 hcond.left
            rw [Fin.lt_def]; dsimp only [b0]
            have : i.val < x.val := h1
            have : x.val ≠ i.val + 1 := fun h ↦ hxb (Fin.ext h)
            omega
          have hmax' : ∀ y ∈ swapElem S a0 b0, y < x := fun y hy ↦ by
            rcases swapElem_mem_iff.mp hy with rfl | ⟨_, hyS⟩
            · exact hxgt
            · exact hmax y hyS
          have hsw : swapElem (insert x S) a0 b0 = insert x (swapElem S a0 b0) := by
            ext y; simp only [swapElem_mem_iff, mem_insert]
            by_cases hyx : y = x
            · subst hyx; simp [hxa, hxb]
            · simp [hyx]
          rw [hsw, bzCol_insert_max q hmax']
        · have hcond' : ¬ (a0 ∈ insert x S ∧ b0 ∉ insert x S) := by
            rintro ⟨ha, hb⟩
            rcases mem_insert.mp ha with rfl | haS
            · exact hxa rfl
            · exact hcond ⟨haS, fun hbS ↦ hb (mem_insert_of_mem hbS)⟩
          simp only [hcond, hcond', ↓reduceIte, mul_zero]

/-- Tensor product $\bigwedge_q^{k_0} \mathbb{C}_q^n \otimes \cdots \otimes
\bigwedge_q^{k_{m-1}} \mathbb{C}_q^n$ in `FiniteHopfModuleCat K (UqSl K q n)`. -/
@[expose] def fundTensorObj {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ {m : ℕ}, (Fin m → ℕ) → FiniteHopfModuleCat K (UqSl K q n)
  | 0, _ => 𝟙_ (FiniteHopfModuleCat K (UqSl K q n))
  | _ + 1, k => fundObj hq n (k 0) ⊗ fundTensorObj hq n (fun j ↦ k j.succ)

/-- Standard basis vector of `fundTensorObj hq n k` indexed by a tuple of subsets `S` with
`(S j).card = k j`. -/
@[expose] def fundTensorBasis {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ {m : ℕ} {k : Fin m → ℕ} (S : Fin m → Finset (Fin n)) (_ : ∀ j, (S j).card = k j),
      fundTensorObj hq n k
  | 0, _, _, _ => (BialgebraModule.trivialEquiv K (UqSl K q n)).symm 1
  | _ + 1, _, S, hS =>
    BialgebraModule.tmul K (UqSl K q n)
      (fundVec (hq := hq) ⟨S 0, hS 0⟩)
      (fundTensorBasis hq n (fun j ↦ S j.succ) (fun j ↦ hS j.succ))

/-- Helper: $K$-linear map from `fundObj hq n k` into `BZExtAlg K q n M` sending
`fundVec S ↦ bzCol q S.1 c`. -/
def fundColToBZExt {q : K} (hq : q - q⁻¹ ≠ 0) {n M : ℕ} (k : ℕ) (c : Fin M) :
    fundObj hq n k →ₗ[K] BZExtAlg K q n M :=
  (Finsupp.lsum K fun S : SubsetCard n k ↦ LinearMap.toSpanSingleton K _ (bzCol q S.val c)) ∘ₗ
    QExtMod.toFinsuppEquiv.toLinearMap ∘ₗ
    ((fundObjEquiv hq n k).restrictScalars K).toLinearMap

theorem fundColToBZExt_fundVec {q : K} (hq : q - q⁻¹ ≠ 0) {n M : ℕ} {k : ℕ}
    (c : Fin M) (S : SubsetCard n k) :
    fundColToBZExt hq k c (fundVec S) = bzCol q S.val c := by
  rw [fundColToBZExt]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.restrictScalars_apply, fundObjEquiv_fundVec, QExtMod.toFinsuppEquiv_basisVec]
  rw [show qExtBasis K S = Finsupp.single S 1 from QExtMod.basisVec_eq_single (hq := hq) S,
    Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]

private theorem fundVec_eq_symm {q : K} (hq : q - q⁻¹ ≠ 0) {n k : ℕ} (S : SubsetCard n k) :
    (fundObjEquiv hq n k).symm (QExtMod.basisVec (hq := hq) S) = fundVec (hq := hq) S := by
  apply (fundObjEquiv hq n k).injective
  rw [LinearEquiv.apply_symm_apply, fundObjEquiv_fundVec]

private theorem fundObj_smul_fundVec {q : K} (hq : q - q⁻¹ ≠ 0) {n k : ℕ}
    (a : UqSl K q n) (S : SubsetCard n k) :
    a • fundVec (hq := hq) S =
      (fundObjEquiv hq n k).symm (a • QExtMod.basisVec (hq := hq) S) := by
  apply (fundObjEquiv hq n k).injective
  rw [map_smul, fundObjEquiv_fundVec, LinearEquiv.apply_symm_apply]

private theorem fundObj_induction {q : K} (hq : q - q⁻¹ ≠ 0) {n k : ℕ}
    {P : fundObj hq n k → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : K) x, P x → P (r • x)) (hbas : ∀ S : SubsetCard n k, P (fundVec S))
    (v : fundObj hq n k) : P v := by
  let eK := (fundObjEquiv hq n k).restrictScalars K
  have hv : v = eK.symm (eK v) := (eK.symm_apply_apply v).symm
  rw [hv]
  exact qExtMod_induction (P := fun w ↦ P (eK.symm w))
    (by rw [map_zero]; exact h0)
    (fun _ _ hx hy ↦ by rw [map_add]; exact hadd _ _ hx hy)
    (fun r _ hx ↦ by rw [map_smul]; exact hsmul r _ hx)
    (fun S ↦ by
      have hs : eK.symm (QExtMod.basisVec (hq := hq) S) = fundVec (hq := hq) S :=
        fundVec_eq_symm hq S
      rw [hs]; exact hbas S) (eK v)

theorem fundColToBZExt_ckmE {q : K} (hq : q - q⁻¹ ≠ 0) {n M : ℕ} {k : ℕ}
    (c : Fin M) (i : Fin (n - 1)) (v : fundObj hq n k) :
    fundColToBZExt hq k c (ckmE q i • v) =
      bzDualE q (ne_zero_of_sub_inv_ne_zero hq) i (fundColToBZExt hq k c v) := by
  have hq0 := ne_zero_of_sub_inv_ne_zero hq
  refine fundObj_induction hq
    (P := fun v ↦ fundColToBZExt hq k c (ckmE q i • v) =
      bzDualE q hq0 i (fundColToBZExt hq k c v))
    (by rw [smul_zero, map_zero, map_zero])
    (fun _ _ hx hy ↦ by rw [smul_add, map_add, map_add, map_add, hx, hy])
    (fun r _ hx ↦ by
      rw [smul_comm (ckmE q i) r, (fundColToBZExt hq k c).map_smul r, hx,
        (fundColToBZExt hq k c).map_smul r, (bzDualE q hq0 i).map_smul r])
    (fun S ↦ ?_) v
  rw [fundColToBZExt_fundVec, bzDualE_bzCol, fundObj_smul_fundVec, QExtMod.ckmE_smul_basisVec]
  by_cases h : (⟨i.val + 1, by omega⟩ : Fin n) ∈ S.val ∧ (⟨i.val, by omega⟩ : Fin n) ∉ S.val
  · simp only [h.left, h.right, not_false_eq_true, and_self, ↓reduceDIte, ↓reduceIte,
      fundVec_eq_symm, fundColToBZExt_fundVec]
  · simp only [h, ↓reduceDIte, ↓reduceIte, map_zero]

theorem fundColToBZExt_ckmF {q : K} (hq : q - q⁻¹ ≠ 0) {n M : ℕ} {k : ℕ}
    (c : Fin M) (i : Fin (n - 1)) (v : fundObj hq n k) :
    fundColToBZExt hq k c (ckmF q i • v) =
      bzDualF q (ne_zero_of_sub_inv_ne_zero hq) i (fundColToBZExt hq k c v) := by
  have hq0 := ne_zero_of_sub_inv_ne_zero hq
  refine fundObj_induction hq
    (P := fun v ↦ fundColToBZExt hq k c (ckmF q i • v) =
      bzDualF q hq0 i (fundColToBZExt hq k c v))
    (by rw [smul_zero, map_zero, map_zero])
    (fun _ _ hx hy ↦ by rw [smul_add, map_add, map_add, map_add, hx, hy])
    (fun r _ hx ↦ by
      rw [smul_comm (ckmF q i) r, (fundColToBZExt hq k c).map_smul r, hx,
        (fundColToBZExt hq k c).map_smul r, (bzDualF q hq0 i).map_smul r])
    (fun S ↦ ?_) v
  rw [fundColToBZExt_fundVec, bzDualF_bzCol, fundObj_smul_fundVec, QExtMod.ckmF_smul_basisVec]
  by_cases h : (⟨i.val, by omega⟩ : Fin n) ∈ S.val ∧ (⟨i.val + 1, by omega⟩ : Fin n) ∉ S.val
  · simp only [h.left, h.right, not_false_eq_true, and_self, ↓reduceDIte, ↓reduceIte,
      fundVec_eq_symm, fundColToBZExt_fundVec]
  · simp only [h, ↓reduceDIte, ↓reduceIte, map_zero]

theorem fundColToBZExt_ckmK {q : K} (hq : q - q⁻¹ ≠ 0) {n M : ℕ} {k : ℕ}
    (c : Fin M) (i : Fin (n - 1)) (v : fundObj hq n k) :
    fundColToBZExt hq k c (ckmK q i • v) =
      bzDualK q (ne_zero_of_sub_inv_ne_zero hq) i (fundColToBZExt hq k c v) := by
  have hq0 := ne_zero_of_sub_inv_ne_zero hq
  refine fundObj_induction hq
    (P := fun v ↦ fundColToBZExt hq k c (ckmK q i • v) =
      bzDualK q hq0 i (fundColToBZExt hq k c v))
    (by rw [smul_zero, map_zero, map_zero])
    (fun _ _ hx hy ↦ by rw [smul_add, map_add, map_add, map_add, hx, hy])
    (fun r _ hx ↦ by
      rw [smul_comm (ckmK q i) r, (fundColToBZExt hq k c).map_smul r, hx,
        (fundColToBZExt hq k c).map_smul r, map_smul])
    (fun S ↦ ?_) v
  rw [fundColToBZExt_fundVec, bzDualK_bzCol, fundObj_smul_fundVec, QExtMod.ckmK_smul_basisVec]
  have h1 : (fundObjEquiv hq n k).symm (qExtKWeight q i S.val • QExtMod.basisVec (hq := hq) S) =
      qExtKWeight q i S.val • fundVec (hq := hq) S := by
    have := ((fundObjEquiv hq n k).symm.restrictScalars K).map_smul (qExtKWeight q i S.val)
      (QExtMod.basisVec (hq := hq) S)
    simpa only [LinearEquiv.restrictScalars_apply, fundVec_eq_symm] using this
  rw [h1, map_smul, fundColToBZExt_fundVec]

theorem fundColToBZExt_ckmKInv {q : K} (hq : q - q⁻¹ ≠ 0) {n M : ℕ} {k : ℕ}
    (c : Fin M) (i : Fin (n - 1)) (v : fundObj hq n k) :
    fundColToBZExt hq k c (ckmKInv q i • v) =
      bzDualKInv q (ne_zero_of_sub_inv_ne_zero hq) i (fundColToBZExt hq k c v) := by
  have hq0 := ne_zero_of_sub_inv_ne_zero hq
  refine fundObj_induction hq
    (P := fun v ↦ fundColToBZExt hq k c (ckmKInv q i • v) =
      bzDualKInv q hq0 i (fundColToBZExt hq k c v))
    (by rw [smul_zero, map_zero, map_zero])
    (fun _ _ hx hy ↦ by rw [smul_add, map_add, map_add, map_add, hx, hy])
    (fun r _ hx ↦ by
      rw [smul_comm (ckmKInv q i) r, (fundColToBZExt hq k c).map_smul r, hx,
        (fundColToBZExt hq k c).map_smul r, map_smul])
    (fun S ↦ ?_) v
  rw [fundColToBZExt_fundVec, bzDualKInv_bzCol, fundObj_smul_fundVec,
    QExtMod.ckmKInv_smul_basisVec]
  have h1 : (fundObjEquiv hq n k).symm (qExtKWeight q⁻¹ i S.val • QExtMod.basisVec (hq := hq) S) =
      qExtKWeight q⁻¹ i S.val • fundVec (hq := hq) S := by
    have := ((fundObjEquiv hq n k).symm.restrictScalars K).map_smul (qExtKWeight q⁻¹ i S.val)
      (QExtMod.basisVec (hq := hq) S)
    simpa only [LinearEquiv.restrictScalars_apply, fundVec_eq_symm] using this
  rw [h1, map_smul, fundColToBZExt_fundVec]

/-- Recursive $K$-linear map from `fundTensorObj hq n k` into `BZExtAlg K q n M` placing
factor `j` in column `offset + j`. -/
def fundTensorToBZExt {q : K} (hq : q - q⁻¹ ≠ 0) (n M : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (offset : ℕ) (_ : offset + m ≤ M),
      fundTensorObj hq n k →ₗ[K] BZExtAlg K q n M
  | 0, _, _, _ =>
    LinearMap.smulRight (BialgebraModule.trivialEquiv K (UqSl K q n)).toLinearMap
      (1 : BZExtAlg K q n M)
  | m + 1, k, offset, h =>
    LinearMap.mul' K (BZExtAlg K q n M) ∘ₗ
      TensorProduct.map
        (fundColToBZExt hq (k 0) ⟨offset, by omega⟩)
        (fundTensorToBZExt hq n M (fun j ↦ k j.succ) (offset + 1) (by omega)) ∘ₗ
      (BialgebraModule.tensorEquiv K (UqSl K q n)
        (fundObj hq n (k 0)) (fundTensorObj hq n (fun j ↦ k j.succ))).toLinearMap

private theorem fundTensorToBZExt_succ_tmul {q : K} (hq : q - q⁻¹ ≠ 0) (n M : ℕ)
    {m : ℕ} (k : Fin (m + 1) → ℕ) (offset : ℕ) (h : offset + (m + 1) ≤ M)
    (a : fundObj hq n (k 0)) (b : fundTensorObj hq n (fun j ↦ k j.succ)) :
    fundTensorToBZExt hq n M k offset h (BialgebraModule.tmul K (UqSl K q n) a b) =
      fundColToBZExt hq (k 0) ⟨offset, by omega⟩ a *
        fundTensorToBZExt hq n M (fun j ↦ k j.succ) (offset + 1) (by omega) b := by
  -- Unfold `fundTensorToBZExt` on `m + 1` and expose the `BialgebraModule.Tensor` carrier.
  change LinearMap.mul' K (BZExtAlg K q n M)
      (TensorProduct.map (fundColToBZExt hq (k 0) ⟨offset, by omega⟩)
        (fundTensorToBZExt hq n M (fun j ↦ k j.succ) (offset + 1) (by omega))
        (BialgebraModule.tensorEquiv K (UqSl K q n) _ _
          (BialgebraModule.tmul K (UqSl K q n) a b))) = _
  rw [BialgebraModule.tensorEquiv_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply]

theorem fundTensorToBZExt_basis {q : K} (hq : q - q⁻¹ ≠ 0) (n M : ℕ) :
    ∀ {m : ℕ} {k : Fin m → ℕ} (offset : ℕ) (h : offset + m ≤ M)
      (S : Fin m → Finset (Fin n)) (hS : ∀ j, (S j).card = k j),
      fundTensorToBZExt hq n M k offset h (fundTensorBasis hq n S hS) =
        ((List.finRange m).map fun j ↦ bzCol q (S j) ⟨offset + j.val, by omega⟩).prod
  | 0, _, _, _, _, _ => by
    -- Unfold `fundTensorToBZExt`, `fundTensorBasis`, and `List.prod` at `m = 0` on `Trivial`.
    change LinearMap.smulRight (BialgebraModule.trivialEquiv K (UqSl K q n)).toLinearMap
      (1 : BZExtAlg K q n M) ((BialgebraModule.trivialEquiv K (UqSl K q n)).symm 1) = 1
    simp
  | m + 1, k, offset, h, S, hS => by
    rw [fundTensorBasis, fundTensorToBZExt_succ_tmul, fundColToBZExt_fundVec,
      fundTensorToBZExt_basis hq n M (offset + 1) (by omega)
        (fun j ↦ S j.succ) (fun j ↦ hS j.succ)]
    simp only [List.finRange_succ, List.map_cons, List.prod_cons, Fin.val_zero, add_zero,
      List.map_map]
    congr 1; congr 1; apply List.map_congr_left; intro j _
    simp only [Function.comp_apply, Fin.val_succ]
    congr 1; exact Fin.ext (by dsimp only; omega)

private theorem smul_tmul_add' {q : K} {n : ℕ} {M N : Type u}
    [AddCommGroup M] [Module K M] [Module (UqSl K q n) M] [IsScalarTower K (UqSl K q n) M]
    [AddCommGroup N] [Module K N] [Module (UqSl K q n) N] [IsScalarTower K (UqSl K q n) N]
    {a a₁ b₁ a₂ b₂ : UqSl K q n}
    (h : Coalgebra.comul (R := K) a = a₁ ⊗ₜ[K] b₁ + a₂ ⊗ₜ[K] b₂) (x : M) (y : N) :
    a • BialgebraModule.tmul K (UqSl K q n) x y =
      BialgebraModule.tmul K (UqSl K q n) (a₁ • x) (b₁ • y) +
      BialgebraModule.tmul K (UqSl K q n) (a₂ • x) (b₂ • y) := by
  apply (BialgebraModule.tensorEquiv K (UqSl K q n) M N).injective
  simp [BialgebraModule.tensorAction_apply, h, map_add, BialgebraModule.tensorPairAction_tmul]

private theorem smul_tmul_single' {q : K} {n : ℕ} {M N : Type u}
    [AddCommGroup M] [Module K M] [Module (UqSl K q n) M] [IsScalarTower K (UqSl K q n) M]
    [AddCommGroup N] [Module K N] [Module (UqSl K q n) N] [IsScalarTower K (UqSl K q n) N]
    {a a₁ b₁ : UqSl K q n}
    (h : Coalgebra.comul (R := K) a = a₁ ⊗ₜ[K] b₁) (x : M) (y : N) :
    a • BialgebraModule.tmul K (UqSl K q n) x y =
      BialgebraModule.tmul K (UqSl K q n) (a₁ • x) (b₁ • y) := by
  apply (BialgebraModule.tensorEquiv K (UqSl K q n) M N).injective
  simp [BialgebraModule.tensorAction_apply, h, BialgebraModule.tensorPairAction_tmul]

theorem fundTensorToBZExt_ckmK {q : K} (hq : q - q⁻¹ ≠ 0) (n M : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (offset : ℕ) (h : offset + m ≤ M)
      (i : Fin (n - 1)) (v : fundTensorObj hq n k),
      fundTensorToBZExt hq n M k offset h (ckmK q i • v) =
        bzDualK q (ne_zero_of_sub_inv_ne_zero hq) i (fundTensorToBZExt hq n M k offset h v)
  | 0, _, _, _, i, v => by
    suffices ∀ x : BialgebraModule.Trivial K (UqSl K q n),
        (BialgebraModule.trivialEquiv K (UqSl K q n) (ckmK q i • x)) • (1 : BZExtAlg K q n M) =
        bzDualK q (ne_zero_of_sub_inv_ne_zero hq) i
          ((BialgebraModule.trivialEquiv K (UqSl K q n) x) • (1 : BZExtAlg K q n M)) from this v
    intro x
    rw [BialgebraModule.trivialEquiv_smul, counit_ckmK, one_mul, map_smul, map_one]
  | m + 1, k, offset, h, i, v => by
    let e := BialgebraModule.tensorEquiv K (UqSl K q n)
      (fundObj hq n (k 0)) (fundTensorObj hq n (fun j ↦ k j.succ))
    let f : BialgebraModule.Tensor K (UqSl K q n) (fundObj hq n (k 0))
        (fundTensorObj hq n (fun j ↦ k j.succ)) →ₗ[K] BZExtAlg K q n M :=
      fundTensorToBZExt hq n M k offset h
    suffices ∀ x : BialgebraModule.Tensor K (UqSl K q n) (fundObj hq n (k 0))
        (fundTensorObj hq n (fun j ↦ k j.succ)),
        f (ckmK q i • x) = bzDualK q (ne_zero_of_sub_inv_ne_zero hq) i (f x) from this v
    intro x
    have hx : x = e.symm (e x) := (e.symm_apply_apply x).symm
    rw [hx]
    induction e x using TensorProduct.inductionOn with
    | tmul a b =>
      rw [show e.symm (a ⊗ₜ[K] b) = BialgebraModule.tmul K (UqSl K q n) a b from
        BialgebraModule.tensorEquiv_symm_tmul K (UqSl K q n) a b]
      rw [smul_tmul_single' (comul_ckmK q i)]
      -- Unfold `f` to `fundTensorToBZExt` on `fundTensorObj` for `fundTensorToBZExt_succ_tmul`.
      change fundTensorToBZExt hq n M k offset h (BialgebraModule.tmul K (UqSl K q n) _ _) =
        bzDualK q _ i (fundTensorToBZExt hq n M k offset h
          (BialgebraModule.tmul K (UqSl K q n) a b))
      rw [fundTensorToBZExt_succ_tmul, fundTensorToBZExt_succ_tmul, fundColToBZExt_ckmK,
        fundTensorToBZExt_ckmK hq n M (fun j ↦ k j.succ) (offset + 1) (by omega) i b, map_mul]
    | add x₁ x₂ ihx ihy =>
      rw [map_add, smul_add, map_add, map_add, map_add, ihx, ihy]

theorem fundTensorToBZExt_ckmKInv {q : K} (hq : q - q⁻¹ ≠ 0) (n M : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (offset : ℕ) (h : offset + m ≤ M)
      (i : Fin (n - 1)) (v : fundTensorObj hq n k),
      fundTensorToBZExt hq n M k offset h (ckmKInv q i • v) =
        bzDualKInv q (ne_zero_of_sub_inv_ne_zero hq) i (fundTensorToBZExt hq n M k offset h v)
  | 0, _, _, _, i, v => by
    suffices ∀ x : BialgebraModule.Trivial K (UqSl K q n),
        (BialgebraModule.trivialEquiv K (UqSl K q n) (ckmKInv q i • x)) • (1 : BZExtAlg K q n M) =
        bzDualKInv q (ne_zero_of_sub_inv_ne_zero hq) i
          ((BialgebraModule.trivialEquiv K (UqSl K q n) x) • (1 : BZExtAlg K q n M)) from this v
    intro x
    rw [BialgebraModule.trivialEquiv_smul, counit_ckmKInv, one_mul, map_smul, map_one]
  | m + 1, k, offset, h, i, v => by
    let e := BialgebraModule.tensorEquiv K (UqSl K q n)
      (fundObj hq n (k 0)) (fundTensorObj hq n (fun j ↦ k j.succ))
    let f : BialgebraModule.Tensor K (UqSl K q n) (fundObj hq n (k 0))
        (fundTensorObj hq n (fun j ↦ k j.succ)) →ₗ[K] BZExtAlg K q n M :=
      fundTensorToBZExt hq n M k offset h
    suffices ∀ x : BialgebraModule.Tensor K (UqSl K q n) (fundObj hq n (k 0))
        (fundTensorObj hq n (fun j ↦ k j.succ)),
        f (ckmKInv q i • x) = bzDualKInv q (ne_zero_of_sub_inv_ne_zero hq) i (f x) from this v
    intro x
    have hx : x = e.symm (e x) := (e.symm_apply_apply x).symm
    rw [hx]
    induction e x using TensorProduct.inductionOn with
    | tmul a b =>
      rw [show e.symm (a ⊗ₜ[K] b) = BialgebraModule.tmul K (UqSl K q n) a b from
        BialgebraModule.tensorEquiv_symm_tmul K (UqSl K q n) a b]
      rw [smul_tmul_single' (comul_ckmKInv q i)]
      -- Unfold `f` to `fundTensorToBZExt` on `fundTensorObj` for `fundTensorToBZExt_succ_tmul`.
      change fundTensorToBZExt hq n M k offset h (BialgebraModule.tmul K (UqSl K q n) _ _) =
        bzDualKInv q _ i (fundTensorToBZExt hq n M k offset h
          (BialgebraModule.tmul K (UqSl K q n) a b))
      rw [fundTensorToBZExt_succ_tmul, fundTensorToBZExt_succ_tmul, fundColToBZExt_ckmKInv,
        fundTensorToBZExt_ckmKInv hq n M (fun j ↦ k j.succ) (offset + 1) (by omega) i b, map_mul]
    | add x₁ x₂ ihx ihy =>
      rw [map_add, smul_add, map_add, map_add, map_add, ihx, ihy]

theorem fundTensorToBZExt_ckmE {q : K} (hq : q - q⁻¹ ≠ 0) (n M : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (offset : ℕ) (h : offset + m ≤ M)
      (i : Fin (n - 1)) (v : fundTensorObj hq n k),
      fundTensorToBZExt hq n M k offset h (ckmE q i • v) =
        bzDualE q (ne_zero_of_sub_inv_ne_zero hq) i (fundTensorToBZExt hq n M k offset h v)
  | 0, _, _, _, i, v => by
    suffices ∀ x : BialgebraModule.Trivial K (UqSl K q n),
        (BialgebraModule.trivialEquiv K (UqSl K q n) (ckmE q i • x)) • (1 : BZExtAlg K q n M) =
        bzDualE q (ne_zero_of_sub_inv_ne_zero hq) i
          ((BialgebraModule.trivialEquiv K (UqSl K q n) x) • (1 : BZExtAlg K q n M)) from this v
    intro x
    rw [BialgebraModule.trivialEquiv_smul, counit_ckmE, zero_mul, zero_smul, map_smul,
      bzDualE_one, smul_zero]
  | m + 1, k, offset, h, i, v => by
    let e := BialgebraModule.tensorEquiv K (UqSl K q n)
      (fundObj hq n (k 0)) (fundTensorObj hq n (fun j ↦ k j.succ))
    let f : BialgebraModule.Tensor K (UqSl K q n) (fundObj hq n (k 0))
        (fundTensorObj hq n (fun j ↦ k j.succ)) →ₗ[K] BZExtAlg K q n M :=
      fundTensorToBZExt hq n M k offset h
    suffices ∀ x : BialgebraModule.Tensor K (UqSl K q n) (fundObj hq n (k 0))
        (fundTensorObj hq n (fun j ↦ k j.succ)),
        f (ckmE q i • x) = bzDualE q (ne_zero_of_sub_inv_ne_zero hq) i (f x) from this v
    intro x
    have hx : x = e.symm (e x) := (e.symm_apply_apply x).symm
    rw [hx]
    induction e x using TensorProduct.inductionOn with
    | tmul a b =>
      rw [show e.symm (a ⊗ₜ[K] b) = BialgebraModule.tmul K (UqSl K q n) a b from
        BialgebraModule.tensorEquiv_symm_tmul K (UqSl K q n) a b]
      rw [smul_tmul_add' (comul_ckmE q i), map_add]
      -- Unfold `f` to `fundTensorToBZExt` on `fundTensorObj` for `fundTensorToBZExt_succ_tmul`.
      change fundTensorToBZExt hq n M k offset h (BialgebraModule.tmul K (UqSl K q n) _ _) +
          fundTensorToBZExt hq n M k offset h (BialgebraModule.tmul K (UqSl K q n) _ _) =
        bzDualE q _ i (fundTensorToBZExt hq n M k offset h
          (BialgebraModule.tmul K (UqSl K q n) a b))
      rw [fundTensorToBZExt_succ_tmul, fundTensorToBZExt_succ_tmul, fundTensorToBZExt_succ_tmul,
        one_smul, fundColToBZExt_ckmE,
        fundTensorToBZExt_ckmE hq n M (fun j ↦ k j.succ) (offset + 1) (by omega) i b,
        fundTensorToBZExt_ckmK hq n M (fun j ↦ k j.succ) (offset + 1) (by omega) i b, bzDualE_mul]
    | add x₁ x₂ ihx ihy =>
      rw [map_add, smul_add, map_add, map_add, map_add, ihx, ihy]

theorem fundTensorToBZExt_ckmF {q : K} (hq : q - q⁻¹ ≠ 0) (n M : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (offset : ℕ) (h : offset + m ≤ M)
      (i : Fin (n - 1)) (v : fundTensorObj hq n k),
      fundTensorToBZExt hq n M k offset h (ckmF q i • v) =
        bzDualF q (ne_zero_of_sub_inv_ne_zero hq) i (fundTensorToBZExt hq n M k offset h v)
  | 0, _, _, _, i, v => by
    suffices ∀ x : BialgebraModule.Trivial K (UqSl K q n),
        (BialgebraModule.trivialEquiv K (UqSl K q n) (ckmF q i • x)) • (1 : BZExtAlg K q n M) =
        bzDualF q (ne_zero_of_sub_inv_ne_zero hq) i
          ((BialgebraModule.trivialEquiv K (UqSl K q n) x) • (1 : BZExtAlg K q n M)) from this v
    intro x
    rw [BialgebraModule.trivialEquiv_smul, counit_ckmF, zero_mul, zero_smul, map_smul,
      bzDualF_one, smul_zero]
  | m + 1, k, offset, h, i, v => by
    let e := BialgebraModule.tensorEquiv K (UqSl K q n)
      (fundObj hq n (k 0)) (fundTensorObj hq n (fun j ↦ k j.succ))
    let f : BialgebraModule.Tensor K (UqSl K q n) (fundObj hq n (k 0))
        (fundTensorObj hq n (fun j ↦ k j.succ)) →ₗ[K] BZExtAlg K q n M :=
      fundTensorToBZExt hq n M k offset h
    suffices ∀ x : BialgebraModule.Tensor K (UqSl K q n) (fundObj hq n (k 0))
        (fundTensorObj hq n (fun j ↦ k j.succ)),
        f (ckmF q i • x) = bzDualF q (ne_zero_of_sub_inv_ne_zero hq) i (f x) from this v
    intro x
    have hx : x = e.symm (e x) := (e.symm_apply_apply x).symm
    rw [hx]
    induction e x using TensorProduct.inductionOn with
    | tmul a b =>
      rw [show e.symm (a ⊗ₜ[K] b) = BialgebraModule.tmul K (UqSl K q n) a b from
        BialgebraModule.tensorEquiv_symm_tmul K (UqSl K q n) a b]
      rw [smul_tmul_add' (comul_ckmF q i), map_add]
      -- Unfold `f` to `fundTensorToBZExt` on `fundTensorObj` for `fundTensorToBZExt_succ_tmul`.
      change fundTensorToBZExt hq n M k offset h (BialgebraModule.tmul K (UqSl K q n) _ _) +
          fundTensorToBZExt hq n M k offset h (BialgebraModule.tmul K (UqSl K q n) _ _) =
        bzDualF q _ i (fundTensorToBZExt hq n M k offset h
          (BialgebraModule.tmul K (UqSl K q n) a b))
      rw [fundTensorToBZExt_succ_tmul, fundTensorToBZExt_succ_tmul, fundTensorToBZExt_succ_tmul,
        one_smul, fundColToBZExt_ckmF, fundColToBZExt_ckmKInv,
        fundTensorToBZExt_ckmF hq n M (fun j ↦ k j.succ) (offset + 1) (by omega) i b, bzDualF_mul]
    | add x₁ x₂ ihx ihy =>
      rw [map_add, smul_add, map_add, map_add, map_add, ihx, ihy]

/-- Induction principle on `fundTensorObj hq n k` by basis vectors `fundTensorBasis`. -/
theorem fundTensor_induction {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ {m : ℕ} {k : Fin m → ℕ} {P : fundTensorObj hq n k → Prop},
      P 0 → (∀ x y, P x → P y → P (x + y)) → (∀ (c : K) x, P x → P (c • x)) →
      (∀ (S : Fin m → Finset (Fin n)) (hS : ∀ j, (S j).card = k j),
        P (fundTensorBasis hq n S hS)) →
      ∀ v, P v
  | 0, _, P, _, _, hsmul, hbas, v => by
    let e0 := BialgebraModule.trivialEquiv K (UqSl K q n)
    have hv : (v : BialgebraModule.Trivial K (UqSl K q n)) =
        (e0 v) • (e0.symm 1) := by
      apply e0.injective
      rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    have hbas0 : P (e0.symm 1) := hbas (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j)
    exact hv ▸ hsmul (e0 v) (e0.symm 1) hbas0
  | m + 1, k, P, h0, hadd, hsmul, hbas, v => by
    let e := BialgebraModule.tensorEquiv K (UqSl K q n)
      (fundObj hq n (k 0)) (fundTensorObj hq n (fun j ↦ k j.succ))
    suffices ∀ x : BialgebraModule.Tensor K (UqSl K q n) (fundObj hq n (k 0))
        (fundTensorObj hq n (fun j ↦ k j.succ)), P x from this v
    intro x
    have hx : x = e.symm (e x) := (e.symm_apply_apply x).symm
    rw [hx]
    induction e x using TensorProduct.inductionOn with
    | add x₁ x₂ ihx ihy => rw [map_add]; exact hadd _ _ ihx ihy
    | tmul a b =>
      rw [show e.symm (a ⊗ₜ[K] b) = BialgebraModule.tmul K (UqSl K q n) a b from
        BialgebraModule.tensorEquiv_symm_tmul K (UqSl K q n) a b]
      refine fundObj_induction hq
        (P := fun a ↦ P (BialgebraModule.tmul K (UqSl K q n) a b))
        (by rw [BialgebraModule.zero_tmul]; exact h0)
        (fun _ _ hx hy ↦ by rw [BialgebraModule.add_tmul]; exact hadd _ _ hx hy)
        (fun c (a' : fundObj hq n (k 0)) hx ↦ by
          have hsm : BialgebraModule.tmul K (UqSl K q n) (c • a') b =
              c • BialgebraModule.tmul K (UqSl K q n) a' b := by
            apply (BialgebraModule.tensorEquiv K (UqSl K q n) _ _).injective
            simp [TensorProduct.smul_tmul']
          rw [hsm]; exact hsmul c _ hx)
        (fun S0 ↦ ?_) a
      refine fundTensor_induction hq n
        (P := fun b ↦ P (BialgebraModule.tmul K (UqSl K q n) (fundVec S0) b))
        (by rw [BialgebraModule.tmul_zero]; exact h0)
        (fun _ _ hx hy ↦ by rw [BialgebraModule.tmul_add]; exact hadd _ _ hx hy)
        (fun c _ hx ↦ by rw [BialgebraModule.tmul_smul]; exact hsmul c _ hx)
        (fun Srest hrest ↦ ?_) b
      let S : Fin (m + 1) → Finset (Fin n) := Fin.cons S0.val Srest
      have hS : ∀ j, (S j).card = k j := Fin.cases S0.property hrest
      exact hbas S hS

/-- The canonical $K$-linear embedding of `fundTensorObj hq n k` into `QExtNMDeg K n m K_deg`
(where `K_deg = ∑ j, k j`), sending `fundTensorBasis S ↦ Finsupp.single ⟨S, _⟩ 1`. -/
def fundTensorToQExtNM {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ} (k : Fin m → ℕ)
    {K_deg : ℕ} (_hK : (∑ j : Fin m, k j) = K_deg) :
    fundTensorObj hq n k →ₗ[K] QExtNMDeg K n m K_deg :=
  have hq0 := ne_zero_of_sub_inv_ne_zero hq
  let proj : QExtNM K n m →ₗ[K] QExtNMDeg K n m K_deg :=
    Finsupp.lsum K fun S ↦
      if h : (∑ j : Fin m, (S j).card) = K_deg then Finsupp.lsingle ⟨S, h⟩ else 0
  proj ∘ₗ (bzExtAlgEquiv q hq0 n m).toLinearMap ∘ₗ fundTensorToBZExt hq n m k 0 (by omega)

theorem fundTensorToQExtNM_basis {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ} {k : Fin m → ℕ}
    {K_deg : ℕ} (hK : (∑ j : Fin m, k j) = K_deg)
    (S : Fin m → Finset (Fin n)) (hS : ∀ j, (S j).card = k j) :
    fundTensorToQExtNM hq k hK (fundTensorBasis hq n S hS) =
      Finsupp.single ⟨S, (Finset.sum_congr rfl fun j _ ↦ hS j).trans hK⟩ 1 := by
  have hq0 := ne_zero_of_sub_inv_ne_zero hq
  simp only [fundTensorToQExtNM, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [fundTensorToBZExt_basis hq n m 0 (by omega) S hS]
  have hbt : ((List.finRange m).map fun j ↦ bzCol q (S j) ⟨0 + j.val, by omega⟩).prod =
      bzTuple q S := by
    rw [bzTuple_eq]; congr 1; apply List.map_congr_left; intro j _
    congr 1; exact Fin.ext (zero_add j.val)
  rw [hbt, bzExtAlgEquiv_bzTuple, zTuple_eq]
  have hSsum : (∑ j : Fin m, (S j).card) = K_deg :=
    (Finset.sum_congr rfl fun j _ ↦ hS j).trans hK
  simp only [Finsupp.lsum_single, hSsum, ↓reduceDIte, Finsupp.lsingle_apply]

theorem fundTensorToQExtNM_bzExtAlgDegEquiv {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ} {k : Fin m → ℕ}
    {K_deg : ℕ} (hK : (∑ j : Fin m, k j) = K_deg) (v : fundTensorObj hq n k) :
    ((bzExtAlgDegEquiv q (ne_zero_of_sub_inv_ne_zero hq) n m K_deg).symm
      (fundTensorToQExtNM hq k hK v)).val =
      fundTensorToBZExt hq n m k 0 (by omega) v := by
  refine fundTensor_induction hq n
    (P := fun v ↦ ((bzExtAlgDegEquiv q (ne_zero_of_sub_inv_ne_zero hq) n m K_deg).symm
      (fundTensorToQExtNM hq k hK v)).val = fundTensorToBZExt hq n m k 0 (by omega) v)
    (by simp) (fun _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ hx ↦ by simp [hx])
    (fun S hS ↦ ?_) v
  rw [fundTensorToQExtNM_basis, bzExtAlgDegEquiv_symm_single,
    fundTensorToBZExt_basis hq n m 0 (by omega) S hS, bzTuple_eq]
  congr 1; apply List.map_congr_left; intro j _; congr 1; exact Fin.ext (zero_add j.val).symm

private theorem bzDualK_transpose_symm (q : K) (hq0 : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (x : BZExtAlg K q m n) :
    bzDualK q hq0 i ((bzTransposeEquiv q n m).symm x) =
      (bzTransposeEquiv q n m).symm (bzActK q hq0 i x) := by
  have h : (bzDualK q hq0 i).toAlgHom.comp (bzTransposeEquiv q n m).symm.toAlgHom =
      (bzTransposeEquiv q n m).symm.toAlgHom.comp (bzActK q hq0 i).toAlgHom := by
    apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; funext ⟨a, b⟩
    simp only [Function.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← bzGen_eq,
      bzTransposeEquiv_symm_bzGen, bzDualK_bzGen, bzActK_bzGen, map_smul]
  exact congrArg (fun φ ↦ φ x) h

private theorem bzDualKInv_transpose_symm (q : K) (hq0 : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (x : BZExtAlg K q m n) :
    bzDualKInv q hq0 i ((bzTransposeEquiv q n m).symm x) =
      (bzTransposeEquiv q n m).symm (bzActKInv q hq0 i x) := by
  have h : (bzDualKInv q hq0 i).toAlgHom.comp (bzTransposeEquiv q n m).symm.toAlgHom =
      (bzTransposeEquiv q n m).symm.toAlgHom.comp (bzActKInv q hq0 i).toAlgHom := by
    apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; funext ⟨a, b⟩
    simp only [Function.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← bzGen_eq,
      bzTransposeEquiv_symm_bzGen, bzDualKInv_bzGen, bzActKInv_bzGen, map_smul]
  exact congrArg (fun φ ↦ φ x) h

/-- `fundTensorToQExtNM` is $U_q(\mathfrak{sl}_n)$-equivariant (with the `qExtNMDegUqSlAlgHom`
module structure on `QExtNMDeg K n m K_deg`). -/
theorem fundTensorToQExtNM_smul {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0) {n m : ℕ}
    (k : Fin m → ℕ) {K_deg : ℕ} (hK : (∑ j : Fin m, k j) = K_deg)
    (a : UqSl K (u : K) n) (v : fundTensorObj hq n k) :
    fundTensorToQExtNM hq k hK (a • v) =
      qExtNMDegUqSlAlgHom hq n m K_deg a (fundTensorToQExtNM hq k hK v) := by
  have hq0 : (u : K) ≠ 0 := u.ne_zero
  let _ : Module (UqSl K (u : K) n) (QExtNMDeg K n m K_deg) :=
    Module.compHom _ (qExtNMDegUqSlAlgHom hq n m K_deg).toRingHom
  let _ : IsScalarTower K (UqSl K (u : K) n) (QExtNMDeg K n m K_deg) :=
    ⟨fun c x w ↦ congrArg (· w) (map_smul (qExtNMDegUqSlAlgHom hq n m K_deg) c x)⟩
  let e := bzExtAlgDegEquiv (K := K) (u : K) hq0 n m K_deg
  have hinj : Function.Injective fun w : QExtNMDeg K n m K_deg ↦ (e.symm w).val :=
    fun w₁ w₂ h ↦ e.symm.injective (Subtype.ext h)
  have htr_symm : ∀ S' : {S : Fin n → Finset (Fin m) // (∑ r : Fin n, (S r).card) = K_deg},
      (e.symm ((qExtNMDegTransposeEquiv (u : K) hq0 n m K_deg).symm
        (Finsupp.single S' 1))).val =
      (bzTransposeEquiv (u : K) n m).symm (bzTuple (u : K) S'.val) := by
    intro S'
    apply (bzTransposeEquiv (u : K) n m).injective
    rw [AlgEquiv.apply_symm_apply]
    have h1 := congrArg (bzExtAlgDegEquiv (u : K) hq0 m n K_deg).symm
      (qExtNMDegTransposeEquiv_apply (u : K) hq0 n m K_deg
        ((qExtNMDegTransposeEquiv (u : K) hq0 n m K_deg).symm (Finsupp.single S' 1)))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] at h1
    have h2 := congrArg Subtype.val h1
    rw [bzExtAlgDegEquiv_symm_single, bzTransposeDegEquiv_coe] at h2
    exact h2.symm
  have hK_general : ∀ (i : Fin (n - 1)) (F : BZExtAlg K (u : K) n m →ₗ[K] BZExtAlg K (u : K) n m)
      (c : nBoundedSumFinset n m K_deg → K)
      (hF : ∀ S' : {S : Fin n → Finset (Fin m) // (∑ r : Fin n, (S r).card) = K_deg},
        ∀ hmem : (fun r : Fin n ↦ ((S'.val r).card : ℤ)) ∈ nBoundedSumFinset n m K_deg,
        F ((bzTransposeEquiv (u : K) n m).symm (bzTuple (u : K) S'.val)) =
          c ⟨fun r : Fin n ↦ ((S'.val r).card : ℤ), hmem⟩ •
            (bzTransposeEquiv (u : K) n m).symm (bzTuple (u : K) S'.val))
      (z : QExtNMDeg K n m K_deg),
      F (e.symm z).val =
        ∑ η : nBoundedSumFinset n m K_deg, c η •
          (e.symm (qExtNMDegDualDotAlgRep hq n m K_deg (DotAlgRing.idemp u η) z)).val := by
    intro i F c hF z
    have hz : z = (qExtNMDegTransposeEquiv (u : K) hq0 n m K_deg).symm
        (qExtNMDegTransposeEquiv (u : K) hq0 n m K_deg z) :=
      ((qExtNMDegTransposeEquiv (u : K) hq0 n m K_deg).symm_apply_apply z).symm
    rw [hz]
    induction qExtNMDegTransposeEquiv (u : K) hq0 n m K_deg z using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy => simp only [map_add, Submodule.coe_add, ihx, ihy,
        smul_add, Finset.sum_add_distrib]
    | single S' r =>
      have hr : Finsupp.single S' r = r • Finsupp.single S' (1 : K) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hr]
      simp only [map_smul, Submodule.coe_smul_of_tower]
      have hmem : (fun r : Fin n ↦ ((S'.val r).card : ℤ)) ∈ nBoundedSumFinset n m K_deg := by
        rw [mem_nBoundedSumFinset]
        refine ⟨fun r ↦ ⟨Nat.cast_nonneg _, Int.ofNat_le.mpr
          ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))⟩, ?_⟩
        rw [weightSum, ← Nat.cast_sum, S'.property]
      rw [htr_symm S', hF S' hmem, smul_comm r]
      rw [Finset.sum_eq_single ⟨fun r : Fin n ↦ ((S'.val r).card : ℤ), hmem⟩]
      · rw [qExtNMDegDualDotAlgRep_apply, qExtNMDegDotAlgRep_idemp,
          LinearEquiv.apply_symm_apply, qExtNMWeightProj_single]
        simp only [↓reduceIte, htr_symm S']
      · intro η _ hne
        rw [qExtNMDegDualDotAlgRep_apply, qExtNMDegDotAlgRep_idemp,
          LinearEquiv.apply_symm_apply, qExtNMWeightProj_single]
        have hne' : (fun r : Fin n ↦ ((S'.val r).card : ℤ)) ≠ η.val := fun h ↦
          hne (Subtype.ext h.symm)
        simp [hne']
      · simp
  revert a v
  have hgen := uqSl_linear_of_generators (K := K) (q := (u : K)) (n := n)
    (W := QExtNMDeg K n m K_deg) (fundTensorToQExtNM hq k hK)
  refine fun a v ↦ hgen ?_ ?_ ?_ ?_ a v
  · intro i w
    apply hinj; dsimp only [e]
    rw [fundTensorToQExtNM_bzExtAlgDegEquiv, fundTensorToBZExt_ckmE]
    -- Unfold `Module.compHom` scalar action on the RHS to `qExtNMDegUqSlAlgHom`.
    change _ = (e.symm (qExtNMDegUqSlAlgHom hq n m K_deg (ckmE (u : K) i) _)).val
    rw [qExtNMDegUqSlAlgHom_ckmE, ← bzExtAlgDegEquiv_bzDualE, fundTensorToQExtNM_bzExtAlgDegEquiv]
  · intro i w
    apply hinj; dsimp only [e]
    rw [fundTensorToQExtNM_bzExtAlgDegEquiv, fundTensorToBZExt_ckmF]
    -- Unfold `Module.compHom` scalar action on the RHS to `qExtNMDegUqSlAlgHom`.
    change _ = (e.symm (qExtNMDegUqSlAlgHom hq n m K_deg (ckmF (u : K) i) _)).val
    rw [qExtNMDegUqSlAlgHom_ckmF, ← bzExtAlgDegEquiv_bzDualF, fundTensorToQExtNM_bzExtAlgDegEquiv]
  · intro i w
    apply hinj; dsimp only [e]
    rw [fundTensorToQExtNM_bzExtAlgDegEquiv, fundTensorToBZExt_ckmK]
    -- Unfold `Module.compHom` scalar action on the RHS to `qExtNMDegUqSlAlgHom`.
    change _ = (e.symm (qExtNMDegUqSlAlgHom hq n m K_deg (ckmK (u : K) i) _)).val
    rw [qExtNMDegUqSlAlgHom_ckmK, LinearMap.sum_apply, map_sum,
      ← fundTensorToQExtNM_bzExtAlgDegEquiv hq hK]
    -- View `bzDualK` application via `.toLinearMap` to match `hK_general`.
    change (bzDualK (u : K) hq0 i).toLinearMap (e.symm (fundTensorToQExtNM hq k hK w)).val = _
    rw [hK_general i (bzDualK (u : K) hq0 i).toLinearMap
      (fun η ↦ (u : K) ^ (weightPairing η.val i))
      (fun S' _ ↦ by
        -- Unfold `.toLinearMap` application back to `bzDualK`.
        change bzDualK (u : K) hq0 i _ = _
        rw [bzDualK_transpose_symm, bzActK_bzTuple, map_smul]; rfl)]
    simp [LinearMap.smul_apply]
  · intro i w
    apply hinj; dsimp only [e]
    rw [fundTensorToQExtNM_bzExtAlgDegEquiv, fundTensorToBZExt_ckmKInv]
    -- Unfold `Module.compHom` scalar action on the RHS to `qExtNMDegUqSlAlgHom`.
    change _ = (e.symm (qExtNMDegUqSlAlgHom hq n m K_deg (ckmKInv (u : K) i) _)).val
    rw [qExtNMDegUqSlAlgHom_ckmKInv, LinearMap.sum_apply, map_sum,
      ← fundTensorToQExtNM_bzExtAlgDegEquiv hq hK]
    -- View `bzDualKInv` application via `.toLinearMap` to match `hK_general`.
    change (bzDualKInv (u : K) hq0 i).toLinearMap (e.symm (fundTensorToQExtNM hq k hK w)).val = _
    rw [hK_general i (bzDualKInv (u : K) hq0 i).toLinearMap
      (fun η ↦ (u : K) ^ (-weightPairing η.val i))
      (fun S' _ ↦ by
        -- Unfold `.toLinearMap` application back to `bzDualKInv`.
        change bzDualKInv (u : K) hq0 i _ = _
        rw [bzDualKInv_transpose_symm, bzActKInv_bzTuple, map_smul]; rfl)]
    simp [LinearMap.smul_apply]

/-- Inverse $K$-linear projection from `QExtNMDeg K n m K_deg` onto `fundTensorObj hq n k`. -/
def qExtNMToFundTensor {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ} (k : Fin m → ℕ)
    {K_deg : ℕ} : QExtNMDeg K n m K_deg →ₗ[K] fundTensorObj hq n k :=
  Finsupp.lsum K fun S ↦
    if h : ∀ j : Fin m, (S.val j).card = k j then
      LinearMap.toSpanSingleton K _ (fundTensorBasis hq n S.val h)
    else 0

theorem qExtNMToFundTensor_single {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ} (k : Fin m → ℕ)
    {K_deg : ℕ} (S : {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = K_deg}) :
    qExtNMToFundTensor hq k (Finsupp.single S 1) =
      if h : ∀ j : Fin m, (S.val j).card = k j then fundTensorBasis hq n S.val h else 0 := by
  simp only [qExtNMToFundTensor, Finsupp.lsum_single]
  split_ifs <;> simp

theorem qExtNMToFundTensor_comp_fundTensorToQExtNM {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    (k : Fin m → ℕ) {K_deg : ℕ} (hK : (∑ j : Fin m, k j) = K_deg)
    (v : fundTensorObj hq n k) :
    qExtNMToFundTensor hq k (fundTensorToQExtNM hq k hK v) = v := by
  refine fundTensor_induction hq n
    (P := fun v ↦ qExtNMToFundTensor hq k (fundTensorToQExtNM hq k hK v) = v)
    (by simp) (fun _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ hx ↦ by simp [hx])
    (fun S hS ↦ ?_) v
  rw [fundTensorToQExtNM_basis, qExtNMToFundTensor_single]
  split_ifs
  · rfl
  · exact absurd hS (by assumption)

theorem fundTensorToQExtNM_comp_qExtNMToFundTensor {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    (k : Fin m → ℕ) {K_deg : ℕ} (hK : (∑ j : Fin m, k j) = K_deg)
    (w : QExtNMDeg K n m K_deg) :
    fundTensorToQExtNM hq k hK (qExtNMToFundTensor hq k w) =
      qExtNMWeightProj (fun j : Fin m ↦ (k j : ℤ)) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => simp [ihx, ihy]
  | single S c =>
    have hc : Finsupp.single S c = c • Finsupp.single S (1 : K) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hc, map_smul, map_smul, map_smul, qExtNMToFundTensor_single, qExtNMWeightProj_single]
    by_cases h : ∀ j : Fin m, (S.val j).card = k j
    · have hw : (fun j : Fin m ↦ ((S.val j).card : ℤ)) = fun j : Fin m ↦ (k j : ℤ) := by
        funext j; exact congrArg Nat.cast (h j)
      split_ifs
      exact congrArg (c • ·) (fundTensorToQExtNM_basis hq hK S.val h)
    · have hw : (fun j : Fin m ↦ ((S.val j).card : ℤ)) ≠ fun j : Fin m ↦ (k j : ℤ) := by
        intro heq; apply h; intro j
        exact Nat.cast_injective (congrFun heq j)
      simp [h, hw]

theorem qExtNMToFundTensor_smul {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0) {n m : ℕ}
    (k : Fin m → ℕ) {K_deg : ℕ} (hK : (∑ j : Fin m, k j) = K_deg)
    (a : UqSl K (u : K) n) (w : QExtNMDeg K n m K_deg) :
    qExtNMToFundTensor hq k (qExtNMDegUqSlAlgHom hq n m K_deg a w) =
      a • qExtNMToFundTensor hq k w := by
  have hdisj : ∀ (k' : Fin m → ℕ) (hK' : (∑ j : Fin m, k' j) = K_deg),
      k ≠ k' → ∀ v : fundTensorObj hq n k',
        qExtNMToFundTensor hq k (fundTensorToQExtNM hq k' hK' v) = 0 := by
    intro k' hK' hne v
    refine fundTensor_induction hq n
      (P := fun v ↦ qExtNMToFundTensor hq k (fundTensorToQExtNM hq k' hK' v) = 0)
      (by simp) (fun _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ hx ↦ by simp [hx])
      (fun S hS ↦ ?_) v
    rw [fundTensorToQExtNM_basis, qExtNMToFundTensor_single]
    have hnot : ¬ ∀ j : Fin m, (S j).card = k j := fun h ↦
      hne (funext fun j ↦ (h j).symm.trans (hS j))
    simp [hnot]
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => simp [ihx, ihy]
  | single S c =>
    have hc : Finsupp.single S c = c • Finsupp.single S (1 : K) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hc, map_smul, map_smul, map_smul, smul_comm a c]
    congr 1
    let kS : Fin m → ℕ := fun j ↦ (S.val j).card
    have hKS : (∑ j : Fin m, kS j) = K_deg := S.property
    have hS_eq : Finsupp.single S (1 : K) =
        fundTensorToQExtNM hq kS hKS (fundTensorBasis hq n S.val fun _ ↦ rfl) :=
      (fundTensorToQExtNM_basis hq hKS S.val fun _ ↦ rfl).symm
    rw [hS_eq, ← fundTensorToQExtNM_smul hq kS hKS]
    by_cases hkk : k = kS
    · subst hkk
      rw [qExtNMToFundTensor_comp_fundTensorToQExtNM,
        qExtNMToFundTensor_comp_fundTensorToQExtNM]
    · rw [hdisj kS hKS hkk, hdisj kS hKS hkk, smul_zero]

/-- The $\underline{k}$-weight space of `QExtNMDeg K n m K_deg` as a $K$-submodule. -/
@[expose] def qExtNMWeightSpace (K : Type u) [Field K] (n m : ℕ) (k : Fin m → ℕ)
    {K_deg : ℕ} : Submodule K (QExtNMDeg K n m K_deg) :=
  LinearMap.range (qExtNMWeightProj (K := K) (n := n) (m := m) (K_deg := K_deg)
    (fun j ↦ (k j : ℤ)))

/-- **Theorem 4.2.2(4) (`th:qSkewHowe`, part 4)**: for each $n$-bounded weight $\underline{k}$
with $\sum k_j = K$, there is a $U_q(\mathfrak{sl}_n)$-module isomorphism between
$\bigwedge_q^{k_0} \mathbb{C}_q^n \otimes \cdots \otimes \bigwedge_q^{k_{m-1}} \mathbb{C}_q^n$
and the $\underline{k}$-weight space of $\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$. -/
def qExtTensorWeightEquiv {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0) {n m : ℕ}
    (k : Fin m → ℕ) {K_deg : ℕ} (hK : (∑ j : Fin m, k j) = K_deg) :
    letI : Module (UqSl K (u : K) n) (QExtNMDeg K n m K_deg) :=
      Module.compHom _ (qExtNMDegUqSlAlgHom hq n m K_deg).toRingHom
    let W : Submodule (UqSl K (u : K) n) (QExtNMDeg K n m K_deg) :=
      { carrier := (qExtNMWeightSpace K n m k (K_deg := K_deg) : Set _)
        zero_mem' := Submodule.zero_mem _
        add_mem' := Submodule.add_mem _
        smul_mem' := by
          rintro a _ ⟨w, rfl⟩
          refine ⟨qExtNMDegUqSlAlgHom hq n m K_deg a w, ?_⟩
          -- Unfold `Module.compHom` scalar action `a • _` on the RHS to `qExtNMDegUqSlAlgHom`.
          change qExtNMWeightProj (fun j ↦ (k j : ℤ)) (qExtNMDegUqSlAlgHom hq n m K_deg a w) =
            qExtNMDegUqSlAlgHom hq n m K_deg a (qExtNMWeightProj (fun j ↦ (k j : ℤ)) w)
          rw [← fundTensorToQExtNM_comp_qExtNMToFundTensor hq k hK,
            ← fundTensorToQExtNM_comp_qExtNMToFundTensor hq k hK,
            qExtNMToFundTensor_smul hq k hK, fundTensorToQExtNM_smul hq k hK] }
    fundTensorObj hq n k ≃ₗ[UqSl K (u : K) n] W := by
  letI : Module (UqSl K (u : K) n) (QExtNMDeg K n m K_deg) :=
    Module.compHom _ (qExtNMDegUqSlAlgHom hq n m K_deg).toRingHom
  let W : Submodule (UqSl K (u : K) n) (QExtNMDeg K n m K_deg) :=
    { carrier := (qExtNMWeightSpace K n m k (K_deg := K_deg) : Set _)
      zero_mem' := Submodule.zero_mem _
      add_mem' := Submodule.add_mem _
      smul_mem' := by
        rintro a _ ⟨w, rfl⟩
        refine ⟨qExtNMDegUqSlAlgHom hq n m K_deg a w, ?_⟩
        -- Unfold `Module.compHom` scalar action `a • _` on the RHS to `qExtNMDegUqSlAlgHom`.
        change qExtNMWeightProj (fun j ↦ (k j : ℤ)) (qExtNMDegUqSlAlgHom hq n m K_deg a w) =
          qExtNMDegUqSlAlgHom hq n m K_deg a (qExtNMWeightProj (fun j ↦ (k j : ℤ)) w)
        rw [← fundTensorToQExtNM_comp_qExtNMToFundTensor hq k hK,
          ← fundTensorToQExtNM_comp_qExtNMToFundTensor hq k hK,
          qExtNMToFundTensor_smul hq k hK, fundTensorToQExtNM_smul hq k hK] }
  refine
    { toFun := fun v ↦ ⟨fundTensorToQExtNM hq k hK v, ⟨fundTensorToQExtNM hq k hK v, by
        rw [← fundTensorToQExtNM_comp_qExtNMToFundTensor hq k hK,
          qExtNMToFundTensor_comp_fundTensorToQExtNM]⟩⟩
      invFun := fun w ↦ qExtNMToFundTensor hq k w.val
      left_inv := fun v ↦ qExtNMToFundTensor_comp_fundTensorToQExtNM hq k hK v
      right_inv := by
        rintro ⟨_, ⟨w, rfl⟩⟩
        apply Subtype.ext
        dsimp only
        rw [fundTensorToQExtNM_comp_qExtNMToFundTensor hq k hK]
        have hid : ∀ z : QExtNMDeg K n m K_deg,
            qExtNMWeightProj (fun j ↦ (k j : ℤ))
              (qExtNMWeightProj (fun j ↦ (k j : ℤ)) z) =
              qExtNMWeightProj (fun j ↦ (k j : ℤ)) z := by
          intro z
          induction z using Finsupp.induction_linear with
          | zero => simp
          | add x y ihx ihy => simp [ihx, ihy]
          | single S c =>
            have hc : Finsupp.single S c = c • Finsupp.single S (1 : K) := by
              rw [Finsupp.smul_single, smul_eq_mul, mul_one]
            rw [hc, map_smul, map_smul, qExtNMWeightProj_single]
            by_cases h : (fun j : Fin m ↦ ((S.val j).card : ℤ)) = fun j : Fin m ↦ (k j : ℤ)
            · simp only [h, ↓reduceIte, qExtNMWeightProj_single]
            · simp only [h, ↓reduceIte, map_zero]
        exact hid w
      map_add' := fun x y ↦ Subtype.ext (map_add _ x y)
      map_smul' := fun a v ↦ Subtype.ext (fundTensorToQExtNM_smul hq k hK a v) }


end TensorModel

end Papers.arxiv_1210_6437
