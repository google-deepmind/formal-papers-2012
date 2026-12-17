/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.DotAlgFunctoriality

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Divided Powers in `DotAlgRing`

The divided powers $E_i^{(r)} = E_i^r / [r]_u!$ and $F_i^{(r)} = F_i^r / [r]_u!$ in the
presented algebra `DotAlgRing K u S` over a field `K`, and the relations (4.1), (4.2), (4.4) and
(4.5) of `arXiv:1210.6437v4` among them, derived from the defining relations of `DotAlgRing`
(which only involve $E_i$ and $F_i$):

* `dotAlgEDiv_comm_dotAlgFDiv`, `dotAlgEDiv_comm`, `dotAlgFDiv_comm`: Eqs. (4.2) and (4.4);
* `dotAlgEDiv_mul_dotAlgEDiv`, `dotAlgFDiv_mul_dotAlgFDiv`: Eq. (4.5);
* `dotAlgEDiv_mul_weightIdemp`, `dotAlgFDiv_mul_weightIdemp`: divided powers shift weights,
  $E_i^{(r)} \mathbf{1}_\nu = \mathbf{1}_{\nu + r\alpha_i} E_i^{(r)}$, for every weight $\nu$
  (with $\mathbf{1}_\nu = 0$ for $\nu \notin S$);
* `dotAlgEDiv_mul_dotAlgFDiv_mul_weightIdemp`: Eq. (4.1) on a weight, and
  `dotAlgEDiv_mul_dotAlgFDiv_global`: its sum over all weights.
-/

public noncomputable section

open scoped BigOperators
open Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

variable {K : Type u} [Field K] {u : Kˣ} {m : ℕ} {S : Finset (GlWeight m)}

/-! ### Divided powers -/

section DividedPowers

open DotAlgRing

/-- Divided-power raising element $E_i^{(r)} = \frac{1}{[r]_q!} E_i^r$ in `DotAlgRing K u S`. -/
def dotAlgEDiv (i : Fin (m - 1)) (r : ℕ) : DotAlgRing K u S :=
  (quantumFactorial (u : K) r)⁻¹ • (genE u i ^ r)

/-- Divided-power lowering element $F_i^{(r)} = \frac{1}{[r]_q!} F_i^r$ in `DotAlgRing K u S`. -/
def dotAlgFDiv (i : Fin (m - 1)) (r : ℕ) : DotAlgRing K u S :=
  (quantumFactorial (u : K) r)⁻¹ • (genF u i ^ r)

/-- $E_i^{(0)} = 1$. -/
@[simp]
theorem dotAlgEDiv_zero (i : Fin (m - 1)) : dotAlgEDiv (u := u) (S := S) i 0 = 1 := by
  simp [dotAlgEDiv]

/-- $F_i^{(0)} = 1$. -/
@[simp]
theorem dotAlgFDiv_zero (i : Fin (m - 1)) : dotAlgFDiv (u := u) (S := S) i 0 = 1 := by
  simp [dotAlgFDiv]

/-- $E_i^{(1)} = E_i$. -/
theorem dotAlgEDiv_one (hq : (u : K) - (u : K)⁻¹ ≠ 0) (i : Fin (m - 1)) :
    dotAlgEDiv (u := u) (S := S) i 1 = genE u i := by
  simp [dotAlgEDiv, hq]

/-- $F_i^{(1)} = F_i$. -/
theorem dotAlgFDiv_one (hq : (u : K) - (u : K)⁻¹ ≠ 0) (i : Fin (m - 1)) :
    dotAlgFDiv (u := u) (S := S) i 1 = genF u i := by
  simp [dotAlgFDiv, hq]

/-- $E_i^{(r)} F_j^{(s)} = F_j^{(s)} E_i^{(r)}$ for $i \ne j$, Eq. (4.2) of
`arXiv:1210.6437v4`. -/
theorem dotAlgEDiv_comm_dotAlgFDiv {i j : Fin (m - 1)} (hij : i ≠ j) (r s : ℕ) :
    dotAlgEDiv (u := u) (S := S) i r * dotAlgFDiv j s = dotAlgFDiv j s * dotAlgEDiv i r :=
  -- `Commute a b` unfolds to `a * b = b * a`, which is the statement of `ef_comm_ne`.
  (((show Commute (genE u i) (genF u j) from ef_comm_ne hij).pow_pow r s).smul_left _).smul_right _

/-- $E_i^{(r)} E_j^{(s)} = E_j^{(s)} E_i^{(r)}$ for $|i - j| > 1$, Eq. (4.4) of
`arXiv:1210.6437v4`. -/
theorem dotAlgEDiv_comm {i j : Fin (m - 1)} (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val)
    (r s : ℕ) :
    dotAlgEDiv (u := u) (S := S) i r * dotAlgEDiv j s = dotAlgEDiv j s * dotAlgEDiv i r :=
  -- `Commute a b` unfolds to `a * b = b * a`, which is the statement of `ee_comm`.
  (((show Commute (genE u i) (genE u j) from ee_comm hfar).pow_pow r s).smul_left _).smul_right _

/-- $F_i^{(r)} F_j^{(s)} = F_j^{(s)} F_i^{(r)}$ for $|i - j| > 1$, Eq. (4.4) of
`arXiv:1210.6437v4`. -/
theorem dotAlgFDiv_comm {i j : Fin (m - 1)} (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val)
    (r s : ℕ) :
    dotAlgFDiv (u := u) (S := S) i r * dotAlgFDiv j s = dotAlgFDiv j s * dotAlgFDiv i r :=
  -- `Commute a b` unfolds to `a * b = b * a`, which is the statement of `ff_comm`.
  (((show Commute (genF u i) (genF u j) from ff_comm hfar).pow_pow r s).smul_left _).smul_right _

/-- $\frac{1}{[s]_q!} \cdot \frac{1}{[r]_q!} = \binom{r + s}{r}_q \frac{1}{[r + s]_q!}$. -/
private theorem inv_quantumFactorial_mul_inv_quantumFactorial {q : K}
    (hq : IsGenericQuantumParameter q) (r s : ℕ) :
    (quantumFactorial q s)⁻¹ * (quantumFactorial q r)⁻¹ =
      qBinom q ((r + s : ℕ) : ℤ) r * (quantumFactorial q (r + s))⁻¹ := by
  have hr := quantumFactorial_ne_zero hq r
  have hs := quantumFactorial_ne_zero hq s
  have hrs := quantumFactorial_ne_zero hq (r + s)
  rw [qBinom_natCast_of_ne_zero hq.ne_zero, quantumBinomial_eq_div hrs (Nat.le_add_right r s),
    Nat.add_sub_cancel_left]
  field_simp

/-- $E_i^{(s)} E_i^{(r)} = \binom{r + s}{r}_q E_i^{(r + s)}$, Eq. (4.5) of `arXiv:1210.6437v4`. -/
theorem dotAlgEDiv_mul_dotAlgEDiv (hq : IsGenericQuantumParameter (u : K)) (i : Fin (m - 1))
    (r s : ℕ) :
    dotAlgEDiv (u := u) (S := S) i s * dotAlgEDiv i r =
      qBinom (u : K) ((r + s : ℕ) : ℤ) r • dotAlgEDiv i (r + s) := by
  simp only [dotAlgEDiv]
  rw [smul_mul_smul_comm, smul_smul, ← pow_add, add_comm s r,
    inv_quantumFactorial_mul_inv_quantumFactorial hq]

/-- $F_i^{(s)} F_i^{(r)} = \binom{r + s}{r}_q F_i^{(r + s)}$, Eq. (4.5) of `arXiv:1210.6437v4`. -/
theorem dotAlgFDiv_mul_dotAlgFDiv (hq : IsGenericQuantumParameter (u : K)) (i : Fin (m - 1))
    (r s : ℕ) :
    dotAlgFDiv (u := u) (S := S) i s * dotAlgFDiv i r =
      qBinom (u : K) ((r + s : ℕ) : ℤ) r • dotAlgFDiv i (r + s) := by
  simp only [dotAlgFDiv]
  rw [smul_mul_smul_comm, smul_smul, ← pow_add, add_comm s r,
    inv_quantumFactorial_mul_inv_quantumFactorial hq]

/-- $E_i E_i^{(r)} = [r + 1]_q E_i^{(r + 1)}$. -/
theorem genE_mul_dotAlgEDiv (hq : IsGenericQuantumParameter (u : K)) (i : Fin (m - 1)) (r : ℕ) :
    genE u i * dotAlgEDiv (S := S) i r =
      quantumInteger (u : K) ((r + 1 : ℕ) : ℤ) • dotAlgEDiv i (r + 1) := by
  rw [← dotAlgEDiv_one hq.sub_inv_ne_zero, dotAlgEDiv_mul_dotAlgEDiv hq,
    qBinom_succ_self hq.sub_inv_ne_zero]

/-- $F_i^{(s)} F_i = [s + 1]_q F_i^{(s + 1)}$. -/
theorem dotAlgFDiv_mul_genF (hq : IsGenericQuantumParameter (u : K)) (i : Fin (m - 1)) (s : ℕ) :
    dotAlgFDiv (u := u) (S := S) i s * genF u i =
      quantumInteger (u : K) ((s + 1 : ℕ) : ℤ) • dotAlgFDiv i (s + 1) := by
  rw [← dotAlgFDiv_one hq.sub_inv_ne_zero, dotAlgFDiv_mul_dotAlgFDiv hq, add_comm 1 s,
    qBinom_one_right hq.sub_inv_ne_zero]

/-- $E_i^{(r)} \mathbf{1}_\nu = \mathbf{1}_{\nu + r\alpha_i} E_i^{(r)}$ for every weight $\nu$. -/
theorem dotAlgEDiv_mul_weightIdemp (i : Fin (m - 1)) (r : ℕ) (ν : GlWeight m) :
    dotAlgEDiv (u := u) (S := S) i r * weightIdemp u ν =
      weightIdemp u (ν + r • simpleRoot i) * dotAlgEDiv i r := by
  rw [dotAlgEDiv, smul_mul_assoc, mul_smul_comm]
  congr 1
  induction r generalizing ν with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, mul_assoc, genE_mul_weightIdemp, ← mul_assoc, ih, succ_nsmul', add_assoc,
      mul_assoc]

/-- $F_i^{(r)} \mathbf{1}_\nu = \mathbf{1}_{\nu - r\alpha_i} F_i^{(r)}$ for every weight $\nu$. -/
theorem dotAlgFDiv_mul_weightIdemp (i : Fin (m - 1)) (r : ℕ) (ν : GlWeight m) :
    dotAlgFDiv (u := u) (S := S) i r * weightIdemp u ν =
      weightIdemp u (ν - r • simpleRoot i) * dotAlgFDiv i r := by
  rw [dotAlgFDiv, smul_mul_assoc, mul_smul_comm]
  congr 1
  induction r generalizing ν with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, mul_assoc, genF_mul_weightIdemp, ← mul_assoc, ih, succ_nsmul', sub_sub,
      mul_assoc]

end DividedPowers

/-! ### The commutation relation (4.1) between $E_i^{(r)}$ and $F_i^{(s)}$ -/

section Commutation

open DotAlgRing

/-- $E_i F_i^{(s + 1)} \mathbf{1}_\nu = F_i^{(s + 1)} E_i \mathbf{1}_\nu +
[\langle \nu, \alpha_i \rangle - s]_q F_i^{(s)} \mathbf{1}_\nu$: the case $r = 1$ of Eq. (4.1) of
`arXiv:1210.6437v4`. -/
private theorem genE_mul_dotAlgFDiv_succ_mul_weightIdemp (hq : IsGenericQuantumParameter (u : K))
    (i : Fin (m - 1)) (s : ℕ) (ν : GlWeight m) :
    genE u i * dotAlgFDiv (S := S) i (s + 1) * weightIdemp u ν =
      dotAlgFDiv i (s + 1) * genE u i * weightIdemp u ν +
        quantumInteger (u : K) (weightPairing ν i - s) • (dotAlgFDiv i s * weightIdemp u ν) := by
  have hEF (ν : GlWeight m) := genE_mul_genF_mul_weightIdemp (u := u) (S := S) i ν
  simp only [ringQInt_eq_quantumInteger u hq.sub_inv_ne_zero] at hEF
  induction s generalizing ν with
  | zero => simpa [dotAlgFDiv_one hq.sub_inv_ne_zero] using hEF ν
  | succ s ih =>
    have hF := genF_mul_weightIdemp (u := u) (S := S) i ν
    have ih' := ih (ν - simpleRoot i)
    rw [weightPairing_sub, weightPairing_simpleRoot_self] at ih'
    apply smul_right_injective _
      (quantumInteger_ne_zero hq (r := ((s + 1 + 1 : ℕ) : ℤ)) (by omega))
    dsimp only
    calc quantumInteger (u : K) ((s + 1 + 1 : ℕ) : ℤ) •
          (genE u i * dotAlgFDiv i (s + 1 + 1) * weightIdemp u ν)
        = genE u i * dotAlgFDiv i (s + 1) * weightIdemp u (ν - simpleRoot i) * genF u i := by
          rw [mul_assoc (genE u i * dotAlgFDiv i (s + 1)), ← hF, ← mul_assoc,
            mul_assoc (genE u i) (dotAlgFDiv i (s + 1)), dotAlgFDiv_mul_genF hq, mul_smul_comm,
            smul_mul_assoc]
      _ = dotAlgFDiv i (s + 1) * (genE u i * genF u i * weightIdemp u ν) +
            quantumInteger (u : K) (weightPairing ν i - 2 - s) •
              (dotAlgFDiv i s * genF u i * weightIdemp u ν) := by
          rw [ih', add_mul, smul_mul_assoc]
          simp only [mul_assoc, ← hF]
      _ = _ := by
          rw [hEF, dotAlgFDiv_mul_genF hq, mul_add, ← mul_assoc, ← mul_assoc,
            dotAlgFDiv_mul_genF hq]
          simp only [smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
          rw [add_assoc, ← add_smul]
          congr 2
          have h := quantumInteger_mul_qBinom_succ_succ hq.ne_zero
            (weightPairing ν i - (s + 1) - 1) (s + 1) 0
          simp only [qBinom_one_right hq.sub_inv_ne_zero, qBinom_zero_right, mul_one,
            CharP.cast_eq_zero, sub_zero] at h
          rw [add_comm, mul_comm (quantumInteger _ (_ - 2 - _))]
          convert h using 3 <;> push_cast <;> ring_nf

/-- The divided power $F_i^{(s - t)}$, with the convention that it vanishes for $t > s$. -/
private def fDivSub (i : Fin (m - 1)) (s t : ℕ) : DotAlgRing K u S :=
  if t ≤ s then dotAlgFDiv i (s - t) else 0

/-- $E_i F_i^{(s - t)} \mathbf{1}_\nu = F_i^{(s - t)} E_i \mathbf{1}_\nu +
[\langle \nu, \alpha_i \rangle + 1 - (s - t)]_q F_i^{(s - t - 1)} \mathbf{1}_\nu$, where divided
powers of negative exponent are zero. -/
private theorem genE_mul_fDivSub_mul_weightIdemp (hq : IsGenericQuantumParameter (u : K))
    (i : Fin (m - 1)) (s t : ℕ) (ν : GlWeight m) :
    genE u i * fDivSub (S := S) i s t * weightIdemp u ν =
      fDivSub i s t * genE u i * weightIdemp u ν +
        quantumInteger (u : K) (weightPairing ν i + 1 - (s - t)) •
          (fDivSub i s (t + 1) * weightIdemp u ν) := by
  rcases lt_trichotomy t s with h | rfl | h
  · obtain ⟨d, rfl⟩ : ∃ d, s = t + d + 1 := ⟨s - t - 1, by omega⟩
    have h1 : t + d + 1 - t = d + 1 := by omega
    have h2 : t + d + 1 - (t + 1) = d := by omega
    have h3 : t + 1 ≤ t + d + 1 := by omega
    simp only [fDivSub, h.le, h3, ↓reduceIte, h1, h2]
    rw [genE_mul_dotAlgFDiv_succ_mul_weightIdemp hq]
    congr 3
    push_cast
    ring
  · simp [fDivSub]
  · simp [fDivSub, h.not_ge, show ¬t + 1 ≤ s by omega]

/-- The effect of $E_i$ on a summand of Eq. (4.1) of `arXiv:1210.6437v4`. -/
private theorem genE_mul_fDivSub_mul_dotAlgEDiv (hq : IsGenericQuantumParameter (u : K))
    (i : Fin (m - 1)) (s : ℕ) {r t : ℕ} (ht : t ≤ r) (ν : GlWeight m) :
    genE u i * (fDivSub (S := S) i s t * dotAlgEDiv i (r - t) * weightIdemp u ν) =
      quantumInteger (u : K) (r + 1 - t) •
        (fDivSub i s t * dotAlgEDiv i (r + 1 - t) * weightIdemp u ν) +
      quantumInteger (u : K) (weightPairing ν i + r - s + r + 1 - t) •
        (fDivSub i s (t + 1) * dotAlgEDiv i (r + 1 - (t + 1)) * weightIdemp u ν) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  have h : t + d + 1 - t = d + 1 := by omega
  rw [Nat.add_sub_cancel_left, h, Nat.add_sub_add_right, Nat.add_sub_cancel_left,
    mul_assoc (fDivSub i s t), dotAlgEDiv_mul_weightIdemp, ← mul_assoc, ← mul_assoc,
    genE_mul_fDivSub_mul_weightIdemp hq, add_mul, smul_mul_assoc]
  simp only [mul_assoc, ← dotAlgEDiv_mul_weightIdemp]
  rw [← mul_assoc (genE u i), genE_mul_dotAlgEDiv hq, smul_mul_assoc, mul_smul_comm,
    weightPairing_add, weightPairing_nsmul, weightPairing_simpleRoot_self]
  congr 3 <;> push_cast <;> ring

/-- A sum $\sum_{t \le n} (a_t G_t + b_t G_{t + 1})$ with $a_{n + 1} = 0$ is
$\sum_{t \le n + 1} d_t G_t$, where $d_0 = a_0$ and $d_{t + 1} = a_{t + 1} + b_t$. -/
private theorem sum_range_smul_add_smul_succ {M : Type*} [AddCommMonoid M] [Module K M]
    (a b d : ℕ → K) (G : ℕ → M) (n : ℕ) (h0 : d 0 = a 0) (hs : ∀ t, d (t + 1) = a (t + 1) + b t)
    (hn : a (n + 1) = 0) :
    ∑ t ∈ range (n + 1), (a t • G t + b t • G (t + 1)) = ∑ t ∈ range (n + 2), d t • G t := by
  rw [sum_range_succ' _ (n + 1), h0, sum_add_distrib,
    ← add_zero (∑ t ∈ range (n + 1), a t • G t), ← zero_smul K (G (n + 1)), ← hn,
    ← sum_range_succ (fun t ↦ a t • G t), sum_range_succ', add_right_comm, ← sum_add_distrib]
  simp only [hs, add_smul]

/-- Eq. (4.1) of `arXiv:1210.6437v4` on a weight, summed over all $t \le r$ with the convention
that $F_i^{(s - t)} = 0$ for $t > s$. -/
private theorem dotAlgEDiv_mul_dotAlgFDiv_eq_sum_fDivSub (hq : IsGenericQuantumParameter (u : K))
    (i : Fin (m - 1)) (r s : ℕ) (ν : GlWeight m) :
    dotAlgEDiv (u := u) (S := S) i r * dotAlgFDiv i s * weightIdemp u ν =
      ∑ t ∈ range (r + 1), qBinom (u : K) (weightPairing ν i + r - s) t •
        (fDivSub i s t * dotAlgEDiv i (r - t) * weightIdemp u ν) := by
  induction r with
  | zero => simp [fDivSub]
  | succ r ih =>
    apply smul_right_injective _ (quantumInteger_ne_zero hq (r := ((r + 1 : ℕ) : ℤ)) (by omega))
    dsimp only
    rw [← smul_mul_assoc, ← smul_mul_assoc, ← genE_mul_dotAlgEDiv hq, mul_assoc, mul_assoc,
      ← mul_assoc (dotAlgEDiv i r), ih, mul_sum, smul_sum,
      sum_congr rfl fun t ht ↦ by
        rw [mul_smul_comm, genE_mul_fDivSub_mul_dotAlgEDiv hq i s (mem_range_succ_iff.mp ht),
          smul_add, smul_smul, smul_smul]]
    simp only [smul_smul]
    refine sum_range_smul_add_smul_succ _ _
      (fun t ↦ quantumInteger (u : K) ((r + 1 : ℕ) : ℤ) *
        qBinom (u : K) (weightPairing ν i + ((r + 1 : ℕ) : ℤ) - s) t)
      (fun t ↦ fDivSub i s t * dotAlgEDiv i (r + 1 - t) * weightIdemp u ν) r ?_ (fun t ↦ ?_) ?_
    · simp [mul_comm]
    · rw [mul_comm (qBinom _ _ _), mul_comm (qBinom _ _ _)]
      convert (quantumInteger_mul_qBinom_succ_succ hq.ne_zero
        (weightPairing ν i + r - s) r t).symm using 4 <;> push_cast <;> ring
    · simp

/-- Eq. (4.1) of `arXiv:1210.6437v4` on a weight: for every weight $\nu$,
$E_i^{(r)} F_i^{(s)} \mathbf{1}_\nu = \sum_t \binom{\langle \nu, \alpha_i \rangle + r - s}{t}_q
F_i^{(s - t)} E_i^{(r - t)} \mathbf{1}_\nu$. -/
theorem dotAlgEDiv_mul_dotAlgFDiv_mul_weightIdemp (hq : IsGenericQuantumParameter (u : K))
    (i : Fin (m - 1)) (r s : ℕ) (ν : GlWeight m) :
    dotAlgEDiv (u := u) (S := S) i r * dotAlgFDiv i s * weightIdemp u ν =
      ∑ t ∈ range (min r s + 1), qBinom (u : K) (weightPairing ν i + (r : ℤ) - (s : ℤ)) t •
        (dotAlgFDiv i (s - t) * dotAlgEDiv i (r - t) * weightIdemp u ν) := by
  rw [dotAlgEDiv_mul_dotAlgFDiv_eq_sum_fDivSub hq]
  refine (sum_subset (range_subset_range.mpr (by omega)) fun t ht ht' ↦ ?_).symm.trans
    (sum_congr rfl fun t ht ↦ ?_)
  · have h : ¬t ≤ s := by rw [mem_range] at ht ht'; omega
    simp [fDivSub, h]
  · have h : t ≤ s := by rw [mem_range] at ht; omega
    simp only [fDivSub, h, ↓reduceIte]

/-- Diagonal weight-function element $\sum_{\nu \in S} f(\nu) \mathbf{1}_\nu$ in `DotAlgRing`. -/
def dotAlgDiagSum (f : GlWeight m → K) : DotAlgRing K u S :=
  ∑ ν : S, f ν.val • idemp u ν

/-- Eq. (4.1) of `arXiv:1210.6437v4`, summed over all weights:
$E_i^{(r)} F_i^{(s)} = \sum_t F_i^{(s - t)} E_i^{(r - t)}
\sum_{\nu \in S} \binom{\langle \nu, \alpha_i \rangle + r - s}{t}_q \mathbf{1}_\nu$. -/
theorem dotAlgEDiv_mul_dotAlgFDiv_global (hq : IsGenericQuantumParameter (u : K))
    (i : Fin (m - 1)) (r s : ℕ) :
    dotAlgEDiv (u := u) (S := S) i r * dotAlgFDiv i s =
      ∑ t ∈ range (min r s + 1),
        dotAlgFDiv i (s - t) * dotAlgEDiv i (r - t) *
          dotAlgDiagSum (fun ν ↦ qBinom (u : K) (weightPairing ν i + (r : ℤ) - (s : ℤ)) t) := by
  simp only [dotAlgDiagSum, mul_sum, mul_smul_comm]
  rw [sum_comm, ← mul_one (dotAlgEDiv i r * dotAlgFDiv i s), ← sum_idemp (u := u), mul_sum]
  exact sum_congr rfl fun ν _ ↦ by
    rw [← weightIdemp_coe, dotAlgEDiv_mul_dotAlgFDiv_mul_weightIdemp hq]

end Commutation

end Papers.arxiv_1210_6437
