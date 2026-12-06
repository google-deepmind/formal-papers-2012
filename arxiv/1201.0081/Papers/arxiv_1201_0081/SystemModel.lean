
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Zhang, Yuan Liu, Meixia Tao, "Resource
   Allocation with Subcarrier Pairing in OFDMA Two-Way Relay Networks", arXiv:1201.0081v1,
   https://arxiv.org/abs/1201.0081. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# System Model, AF Two-Way Sum-Rate Concavity, and Primal MINLP Formulation

Formalizes Section II of Hao Zhang, Yuan Liu, and Meixia Tao, *"Resource Allocation with
Subcarrier Pairing in OFDMA Two-Way Relay Networks"* (`arXiv:1201.0081v1`):

1. **OFDMA two-way amplify-and-forward (AF) relay network (`TwoWayRelayNetwork`)**: complex channel
   coefficients `h_{b,k,i}`, `f_{u,k,i}` (MAC phase) and `h_{k,b,j}`, `f_{k,u,j}` (BC phase),
   fixed BS and MS powers `p_{b,k,i}`, `p_{u,k,i}`, relay peak power budgets `P_k`, and user
   priority weights `w_u`, together with physical nonnegativity (`IsPhysicalNetwork`) and TDD
   channel reciprocity (`IsReciprocalNetwork`).
2. **Two-way AF sum-rate and concavity**: received MAC power `macNoisePlusSignal` (`m_{u,k,i}`),
   per-tuple sum-rate `pairSumRate` (`R_{u,k,i,j}(p_{k,u,j})`), exact derivative
   `pairSumRateDeriv`, asymptotic capacity upper bound, and proof that `pairSumRate` is concave
   (and strictly concave whenever at least one end-to-end path gain is positive) in the relay
   power `p_{k,u,j} ≥ 0`.
3. **Mixed-integer nonlinear programming (MINLP) formulation**: binary subcarrier-pairing
   constraints `IsSubcarrierAssignment` (`ρ ∈ T`), compatible relay power allocations
   `IsPowerAllocationFor` (`p ∈ P(ρ)`), per-relay peak power budgets
   `SatisfiesRelayPowerBudget`, weighted sum-rate objective `weightedSumRate`, and global MINLP
   attainment `exists_isPrimalOptimal`.

## Main declarations

- `Papers.arxiv_1201_0081.TwoWayRelayNetwork`, `Papers.arxiv_1201_0081.IsPhysicalNetwork`,
  `Papers.arxiv_1201_0081.IsReciprocalNetwork`.
- `Papers.arxiv_1201_0081.macNoisePlusSignal`, `Papers.arxiv_1201_0081.pairSumRate`,
  `Papers.arxiv_1201_0081.pairSumRateDeriv`,
  `Papers.arxiv_1201_0081.hasDerivAt_pairSumRate`,
  `Papers.arxiv_1201_0081.concaveOn_pairSumRate`,
  `Papers.arxiv_1201_0081.strictConcaveOn_pairSumRate`,
  `Papers.arxiv_1201_0081.pairSumRate_le_asymptotic`.
- `Papers.arxiv_1201_0081.IsSubcarrierAssignment`,
  `Papers.arxiv_1201_0081.IsPowerAllocationFor`,
  `Papers.arxiv_1201_0081.SatisfiesRelayPowerBudget`,
  `Papers.arxiv_1201_0081.IsPrimalFeasible`, `Papers.arxiv_1201_0081.weightedSumRate`,
  `Papers.arxiv_1201_0081.primalOptimalValue`, `Papers.arxiv_1201_0081.IsPrimalOptimal`,
  `Papers.arxiv_1201_0081.exists_isPrimalOptimal`.

## Source correspondence

Corresponds to Section II (`tao_WCL2011-0170.tex:133-229`) and Fig. 1
(`tao_WCL2011-0170.tex:124-131`) of `tao_WCL2011-0170.tex` (`arXiv:1201.0081v1`):
- Eq. (1) (`tao_WCL2011-0170.tex:172-185`): `macNoisePlusSignal`, `pairSumRate`,
  `concaveOn_pairSumRate`, `strictConcaveOn_pairSumRate`.
- Eqs. (2)–(3) (`tao_WCL2011-0170.tex:194-199`): `IsSubcarrierAssignment`.
- Eq. (4) (`tao_WCL2011-0170.tex:206-208`): `SatisfiesRelayPowerBudget`.
- Eq. (5) (`tao_WCL2011-0170.tex:217-228`): `weightedSumRate`, `primalOptimalValue`,
  `IsPrimalOptimal`, `exists_isPrimalOptimal`.

## Formalization notes

None in Section II.
-/

public section

open Filter Set
open scoped Topology BigOperators

namespace Papers.arxiv_1201_0081

/-! ### 1. Network Parameters, Physicality, and TDD Reciprocity -/

/-- Parameters of a single-cell OFDMA two-way amplify-and-forward relay network with `M` mobile
stations, `K` relay stations, and `N` subcarriers. -/
@[ext]
structure TwoWayRelayNetwork (M K N : ℕ) where
  /-- MAC-phase BS-to-RS channel coefficients `h_{b,k,i}`. -/
  hMac : Fin K → Fin N → ℂ
  /-- MAC-phase MS-to-RS channel coefficients `f_{u,k,i}`. -/
  fMac : Fin M → Fin K → Fin N → ℂ
  /-- BC-phase RS-to-BS channel coefficients `h_{k,b,j}`. -/
  hBc : Fin K → Fin N → ℂ
  /-- BC-phase RS-to-MS channel coefficients `f_{k,u,j}`. -/
  fBc : Fin K → Fin M → Fin N → ℂ
  /-- Fixed BS transmit powers `p_{b,k,i}` in the MAC phase. -/
  pBs : Fin K → Fin N → ℝ
  /-- Fixed MS transmit powers `p_{u,k,i}` in the MAC phase. -/
  pMs : Fin M → Fin K → Fin N → ℝ
  /-- Peak relay transmit power budgets `P_k`. -/
  relayPowerBudget : Fin K → ℝ
  /-- Priority weights `w_u` of the mobile stations. -/
  userWeight : Fin M → ℝ

section NetworkPredicates

variable {M K N : ℕ}

/-- Standing physical nonnegativity of fixed BS/MS transmit powers, relay budgets, and weights. -/
@[expose]
def IsPhysicalNetwork (net : TwoWayRelayNetwork M K N) : Prop :=
  (∀ k i, 0 ≤ net.pBs k i) ∧
  (∀ u k i, 0 ≤ net.pMs u k i) ∧
  (∀ k, 0 ≤ net.relayPowerBudget k) ∧
  (∀ u, 0 ≤ net.userWeight u)

lemma isPhysicalNetwork_def (net : TwoWayRelayNetwork M K N) :
    IsPhysicalNetwork net =
      ((∀ k i, 0 ≤ net.pBs k i) ∧ (∀ u k i, 0 ≤ net.pMs u k i) ∧
        (∀ k, 0 ≤ net.relayPowerBudget k) ∧ (∀ u, 0 ≤ net.userWeight u)) :=
  by rfl

lemma isPhysicalNetwork_iff (net : TwoWayRelayNetwork M K N) :
    IsPhysicalNetwork net ↔
      (∀ k i, 0 ≤ net.pBs k i) ∧ (∀ u k i, 0 ≤ net.pMs u k i) ∧
        (∀ k, 0 ≤ net.relayPowerBudget k) ∧ (∀ u, 0 ≤ net.userWeight u) :=
  by rfl

lemma IsPhysicalNetwork.pBs_nonneg {net : TwoWayRelayNetwork M K N}
    (h : IsPhysicalNetwork net) (k : Fin K) (i : Fin N) : 0 ≤ net.pBs k i :=
  h.1 k i

lemma IsPhysicalNetwork.pMs_nonneg {net : TwoWayRelayNetwork M K N}
    (h : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i : Fin N) : 0 ≤ net.pMs u k i :=
  h.2.1 u k i

lemma IsPhysicalNetwork.relayPowerBudget_nonneg {net : TwoWayRelayNetwork M K N}
    (h : IsPhysicalNetwork net) (k : Fin K) : 0 ≤ net.relayPowerBudget k :=
  h.2.2.1 k

lemma IsPhysicalNetwork.userWeight_nonneg {net : TwoWayRelayNetwork M K N}
    (h : IsPhysicalNetwork net) (u : Fin M) : 0 ≤ net.userWeight u :=
  h.2.2.2 u

/-- Time-division duplex (TDD) channel reciprocity between MAC and BC phases. -/
@[expose]
def IsReciprocalNetwork (net : TwoWayRelayNetwork M K N) : Prop :=
  (∀ k j, net.hBc k j = net.hMac k j) ∧
  (∀ u k j, net.fBc k u j = net.fMac u k j)

lemma isReciprocalNetwork_def (net : TwoWayRelayNetwork M K N) :
    IsReciprocalNetwork net =
      ((∀ k j, net.hBc k j = net.hMac k j) ∧ (∀ u k j, net.fBc k u j = net.fMac u k j)) :=
  by rfl

lemma isReciprocalNetwork_iff (net : TwoWayRelayNetwork M K N) :
    IsReciprocalNetwork net ↔
      (∀ k j, net.hBc k j = net.hMac k j) ∧ (∀ u k j, net.fBc k u j = net.fMac u k j) :=
  by rfl

lemma IsReciprocalNetwork.hBc_eq {net : TwoWayRelayNetwork M K N}
    (h : IsReciprocalNetwork net) (k : Fin K) (j : Fin N) : net.hBc k j = net.hMac k j :=
  h.1 k j

lemma IsReciprocalNetwork.fBc_eq {net : TwoWayRelayNetwork M K N}
    (h : IsReciprocalNetwork net) (u : Fin M) (k : Fin K) (j : Fin N) :
    net.fBc k u j = net.fMac u k j :=
  h.2 u k j

end NetworkPredicates

/-! ### 2. Two-Way AF Sum-Rate Formula and Concavity in Relay Power -/

section SumRate

variable {M K N : ℕ}

/-- Received MAC-phase signal-plus-noise power `m_{u,k,i} = 1 + p_{b,k,i}|h_{b,k,i}|^2 +
p_{u,k,i}|f_{u,k,i}|^2` at RS `k` on subcarrier `i`. -/
def macNoisePlusSignal (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K) (i : Fin N) : ℝ :=
  1 + net.pBs k i * Complex.normSq (net.hMac k i) +
    net.pMs u k i * Complex.normSq (net.fMac u k i)

lemma macNoisePlusSignal_def (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K) (i : Fin N) :
    macNoisePlusSignal net u k i =
      1 + net.pBs k i * Complex.normSq (net.hMac k i) +
        net.pMs u k i * Complex.normSq (net.fMac u k i) :=
  by rfl

@[simp, grind =]
lemma macNoisePlusSignal_apply (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i : Fin N) :
    macNoisePlusSignal net u k i =
      1 + net.pBs k i * Complex.normSq (net.hMac k i) +
        net.pMs u k i * Complex.normSq (net.fMac u k i) :=
  by rfl

/-- On any physical network, `1 ≤ m_{u,k,i}`. -/
lemma one_le_macNoisePlusSignal {net : TwoWayRelayNetwork M K N} (hphys : IsPhysicalNetwork net)
    (u : Fin M) (k : Fin K) (i : Fin N) : 1 ≤ macNoisePlusSignal net u k i := by
  rw [macNoisePlusSignal_apply]
  have h1 : 0 ≤ net.pBs k i * Complex.normSq (net.hMac k i) :=
    mul_nonneg (hphys.pBs_nonneg k i) (Complex.normSq_nonneg _)
  have h2 : 0 ≤ net.pMs u k i * Complex.normSq (net.fMac u k i) :=
    mul_nonneg (hphys.pMs_nonneg u k i) (Complex.normSq_nonneg _)
  linarith

/-- On any physical network, `0 < m_{u,k,i}`. -/
lemma macNoisePlusSignal_pos {net : TwoWayRelayNetwork M K N} (hphys : IsPhysicalNetwork net)
    (u : Fin M) (k : Fin K) (i : Fin N) : 0 < macNoisePlusSignal net u k i :=
  lt_of_lt_of_le zero_lt_one (one_le_macNoisePlusSignal hphys u k i)

/-- Uplink-downlink two-way AF sum-rate `R_{u,k,i,j}(p)` (in bits/s/Hz) for MS `u` over subcarrier
pair `(i, j)` assisted by RS `k` with relay transmit power `p = p_{k,u,j}`. -/
noncomputable def pairSumRate (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) (p : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2
    (1 + (net.pMs u k i * Complex.normSq (net.fMac u k i) * (p * Complex.normSq (net.hBc k j))) /
      (p * Complex.normSq (net.hBc k j) + macNoisePlusSignal net u k i)) +
  (1 / 2 : ℝ) * Real.logb 2
    (1 + (net.pBs k i * Complex.normSq (net.hMac k i) * (p * Complex.normSq (net.fBc k u j))) /
      (p * Complex.normSq (net.fBc k u j) + macNoisePlusSignal net u k i))

lemma pairSumRate_def (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K) (i j : Fin N) :
    pairSumRate net u k i j = fun p ↦
      (1 / 2 : ℝ) * Real.logb 2
        (1 + (net.pMs u k i * Complex.normSq (net.fMac u k i) *
          (p * Complex.normSq (net.hBc k j))) /
          (p * Complex.normSq (net.hBc k j) + macNoisePlusSignal net u k i)) +
      (1 / 2 : ℝ) * Real.logb 2
        (1 + (net.pBs k i * Complex.normSq (net.hMac k i) *
          (p * Complex.normSq (net.fBc k u j))) /
          (p * Complex.normSq (net.fBc k u j) + macNoisePlusSignal net u k i)) :=
  by rfl

@[simp, grind =]
lemma pairSumRate_apply (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K) (i j : Fin N)
    (p : ℝ) :
    pairSumRate net u k i j p =
      (1 / 2 : ℝ) * Real.logb 2
        (1 + (net.pMs u k i * Complex.normSq (net.fMac u k i) *
          (p * Complex.normSq (net.hBc k j))) /
          (p * Complex.normSq (net.hBc k j) + macNoisePlusSignal net u k i)) +
      (1 / 2 : ℝ) * Real.logb 2
        (1 + (net.pBs k i * Complex.normSq (net.hMac k i) *
          (p * Complex.normSq (net.fBc k u j))) /
          (p * Complex.normSq (net.fBc k u j) + macNoisePlusSignal net u k i)) :=
  by rfl

/-- At zero relay power `p = 0`, `R_{u,k,i,j}(0) = 0`. -/
lemma pairSumRate_zero (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K) (i j : Fin N) :
    pairSumRate net u k i j 0 = 0 := by
  rw [pairSumRate_apply net]
  simp

/-- Closed-form derivative `dR_{u,k,i,j}/dp` of the two-way AF sum-rate with respect to relay
power `p`. -/
noncomputable def pairSumRateDeriv (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) (p : ℝ) : ℝ :=
  let α := net.pMs u k i * Complex.normSq (net.fMac u k i)
  let β := Complex.normSq (net.hBc k j)
  let γ := net.pBs k i * Complex.normSq (net.hMac k i)
  let δ := Complex.normSq (net.fBc k u j)
  let m := macNoisePlusSignal net u k i
  (1 / (2 * Real.log 2)) *
    ((α * β * m) / (((1 + α) * β * p + m) * (β * p + m)) +
     (γ * δ * m) / (((1 + γ) * δ * p + m) * (δ * p + m)))

lemma pairSumRateDeriv_def (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) :
    pairSumRateDeriv net u k i j = fun p ↦
      let α := net.pMs u k i * Complex.normSq (net.fMac u k i)
      let β := Complex.normSq (net.hBc k j)
      let γ := net.pBs k i * Complex.normSq (net.hMac k i)
      let δ := Complex.normSq (net.fBc k u j)
      let m := macNoisePlusSignal net u k i
      (1 / (2 * Real.log 2)) *
        ((α * β * m) / (((1 + α) * β * p + m) * (β * p + m)) +
         (γ * δ * m) / (((1 + γ) * δ * p + m) * (δ * p + m))) :=
  by rfl

@[simp, grind =]
lemma pairSumRateDeriv_apply (net : TwoWayRelayNetwork M K N) (u : Fin M) (k : Fin K)
    (i j : Fin N) (p : ℝ) :
    pairSumRateDeriv net u k i j p =
      let α := net.pMs u k i * Complex.normSq (net.fMac u k i)
      let β := Complex.normSq (net.hBc k j)
      let γ := net.pBs k i * Complex.normSq (net.hMac k i)
      let δ := Complex.normSq (net.fBc k u j)
      let m := macNoisePlusSignal net u k i
      (1 / (2 * Real.log 2)) *
        ((α * β * m) / (((1 + α) * β * p + m) * (β * p + m)) +
         (γ * δ * m) / (((1 + γ) * δ * p + m) * (δ * p + m))) :=
  by rfl

private lemma hasDerivAt_log_one_add_frac {α β m p : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hm : 0 < m) (hp : 0 ≤ p) :
    HasDerivAt (fun x ↦ Real.log (1 + (α * (x * β)) / (x * β + m)))
      ((α * β * m) / (((1 + α) * β * p + m) * (β * p + m))) p := by
  have hden : p * β + m ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x ↦ α * (x * β)) (α * β) p := by
    simpa [mul_assoc] using ((hasDerivAt_id p).mul_const β).const_mul α
  have h2 : HasDerivAt (fun x ↦ x * β + m) β p := by
    simpa using ((hasDerivAt_id p).mul_const β).add_const m
  have hq : HasDerivAt (fun x ↦ 1 + (α * (x * β)) / (x * β + m))
      (((α * β) * (p * β + m) - (α * (p * β)) * β) / (p * β + m) ^ 2) p :=
    (h1.div h2 hden).const_add 1
  have harg : 1 + (α * (p * β)) / (p * β + m) ≠ 0 := by positivity
  have hlog := hq.log harg
  convert hlog using 1
  have h1a : (1 + α) * β * p + m ≠ 0 := by positivity
  field_simp [hden, h1a]
  ring

private lemma uplinkPathGain_nonneg {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i : Fin N) :
    0 ≤ net.pMs u k i * Complex.normSq (net.fMac u k i) :=
  mul_nonneg (hphys.pMs_nonneg u k i) (Complex.normSq_nonneg _)

private lemma downlinkPathGain_nonneg {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (k : Fin K) (i : Fin N) :
    0 ≤ net.pBs k i * Complex.normSq (net.hMac k i) :=
  mul_nonneg (hphys.pBs_nonneg k i) (Complex.normSq_nonneg _)

/-- Exact derivative of `pairSumRate net u k i j` at any `p ≥ 0` on a physical network. -/
theorem hasDerivAt_pairSumRate {net : TwoWayRelayNetwork M K N} (hphys : IsPhysicalNetwork net)
    (u : Fin M) (k : Fin K) (i j : Fin N) {p : ℝ} (hp : 0 ≤ p) :
    HasDerivAt (pairSumRate net u k i j) (pairSumRateDeriv net u k i j p) p := by
  have hd1 := hasDerivAt_log_one_add_frac (uplinkPathGain_nonneg hphys u k i)
    (Complex.normSq_nonneg (net.hBc k j)) (macNoisePlusSignal_pos hphys u k i) hp
  have hd2 := hasDerivAt_log_one_add_frac (downlinkPathGain_nonneg hphys k i)
    (Complex.normSq_nonneg (net.fBc k u j)) (macNoisePlusSignal_pos hphys u k i) hp
  have hcomb := ((hd1.div_const (Real.log 2)).const_mul (1 / 2 : ℝ)).add
    ((hd2.div_const (Real.log 2)).const_mul (1 / 2 : ℝ))
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hfun :
      (fun x ↦ (1 / 2 : ℝ) * (Real.log (1 + net.pMs u k i * Complex.normSq (net.fMac u k i) *
        (x * Complex.normSq (net.hBc k j)) /
        (x * Complex.normSq (net.hBc k j) + macNoisePlusSignal net u k i)) / Real.log 2)) +
      (fun x ↦ (1 / 2 : ℝ) * (Real.log (1 + net.pBs k i * Complex.normSq (net.hMac k i) *
        (x * Complex.normSq (net.fBc k u j)) /
        (x * Complex.normSq (net.fBc k u j) + macNoisePlusSignal net u k i)) / Real.log 2)) =
      pairSumRate net u k i j := by
    ext x
    simp [pairSumRate_apply, Real.logb]
  rw [hfun] at hcomb
  convert hcomb using 1
  simp only [pairSumRateDeriv_apply]
  ring

/-- Differentiability of `pairSumRate net u k i j` on `Set.Ici 0`. -/
lemma differentiableOn_pairSumRate {net : TwoWayRelayNetwork M K N} (hphys : IsPhysicalNetwork net)
    (u : Fin M) (k : Fin K) (i j : Fin N) :
    DifferentiableOn ℝ (pairSumRate net u k i j) (Set.Ici 0) := fun _ hp ↦
  (hasDerivAt_pairSumRate hphys u k i j hp).differentiableAt.differentiableWithinAt

/-- Continuity of `pairSumRate net u k i j` on `Set.Ici 0`. -/
lemma continuousOn_pairSumRate {net : TwoWayRelayNetwork M K N} (hphys : IsPhysicalNetwork net)
    (u : Fin M) (k : Fin K) (i j : Fin N) :
    ContinuousOn (pairSumRate net u k i j) (Set.Ici 0) :=
  (differentiableOn_pairSumRate hphys u k i j).continuousOn

/-- Nonnegativity of `pairSumRateDeriv` for `p ≥ 0`. -/
lemma pairSumRateDeriv_nonneg {net : TwoWayRelayNetwork M K N} (hphys : IsPhysicalNetwork net)
    (u : Fin M) (k : Fin K) (i j : Fin N) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ pairSumRateDeriv net u k i j p := by
  rw [pairSumRateDeriv_apply]
  have hm := macNoisePlusSignal_pos hphys u k i
  have h1 : 0 ≤ (net.pMs u k i * Complex.normSq (net.fMac u k i) *
      Complex.normSq (net.hBc k j) * macNoisePlusSignal net u k i) /
      (((1 + net.pMs u k i * Complex.normSq (net.fMac u k i)) *
        Complex.normSq (net.hBc k j) * p + macNoisePlusSignal net u k i) *
       (Complex.normSq (net.hBc k j) * p + macNoisePlusSignal net u k i)) :=
    div_nonneg (mul_nonneg (mul_nonneg (uplinkPathGain_nonneg hphys u k i)
      (Complex.normSq_nonneg _)) hm.le)
      (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg
        (add_nonneg zero_le_one (uplinkPathGain_nonneg hphys u k i))
        (Complex.normSq_nonneg _)) hp) hm.le)
        (add_nonneg (mul_nonneg (Complex.normSq_nonneg _) hp) hm.le))
  have h2 : 0 ≤ (net.pBs k i * Complex.normSq (net.hMac k i) *
      Complex.normSq (net.fBc k u j) * macNoisePlusSignal net u k i) /
      (((1 + net.pBs k i * Complex.normSq (net.hMac k i)) *
        Complex.normSq (net.fBc k u j) * p + macNoisePlusSignal net u k i) *
       (Complex.normSq (net.fBc k u j) * p + macNoisePlusSignal net u k i)) :=
    div_nonneg (mul_nonneg (mul_nonneg (downlinkPathGain_nonneg hphys k i)
      (Complex.normSq_nonneg _)) hm.le)
      (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg
        (add_nonneg zero_le_one (downlinkPathGain_nonneg hphys k i))
        (Complex.normSq_nonneg _)) hp) hm.le)
        (add_nonneg (mul_nonneg (Complex.normSq_nonneg _) hp) hm.le))
  exact mul_nonneg (one_div_nonneg.mpr (mul_nonneg zero_le_two (Real.log_pos one_lt_two).le))
    (add_nonneg h1 h2)

/-- Strict positivity of `pairSumRateDeriv` on `p ≥ 0` whenever at least one end-to-end path gain
is strictly positive. -/
lemma pairSumRateDeriv_pos {net : TwoWayRelayNetwork M K N} (hphys : IsPhysicalNetwork net)
    (u : Fin M) (k : Fin K) (i j : Fin N) {p : ℝ} (hp : 0 ≤ p)
    (hgain : 0 < net.pMs u k i * Complex.normSq (net.fMac u k i) * Complex.normSq (net.hBc k j) +
      net.pBs k i * Complex.normSq (net.hMac k i) * Complex.normSq (net.fBc k u j)) :
    0 < pairSumRateDeriv net u k i j p := by
  have hm := macNoisePlusSignal_pos hphys u k i
  have hα := uplinkPathGain_nonneg hphys u k i
  have hγ := downlinkPathGain_nonneg hphys k i
  have hlog2 : 0 < 1 / (2 * Real.log 2) :=
    one_div_pos.mpr (mul_pos two_pos (Real.log_pos one_lt_two))
  rw [pairSumRateDeriv_apply]
  refine mul_pos hlog2 ?_
  have hd1 : 0 < ((1 + net.pMs u k i * Complex.normSq (net.fMac u k i)) *
      Complex.normSq (net.hBc k j) * p + macNoisePlusSignal net u k i) *
      (Complex.normSq (net.hBc k j) * p + macNoisePlusSignal net u k i) :=
    mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (add_nonneg zero_le_one hα)
      (Complex.normSq_nonneg _)) hp) hm)
      (add_pos_of_nonneg_of_pos (mul_nonneg (Complex.normSq_nonneg _) hp) hm)
  have hd2 : 0 < ((1 + net.pBs k i * Complex.normSq (net.hMac k i)) *
      Complex.normSq (net.fBc k u j) * p + macNoisePlusSignal net u k i) *
      (Complex.normSq (net.fBc k u j) * p + macNoisePlusSignal net u k i) :=
    mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (add_nonneg zero_le_one hγ)
      (Complex.normSq_nonneg _)) hp) hm)
      (add_pos_of_nonneg_of_pos (mul_nonneg (Complex.normSq_nonneg _) hp) hm)
  by_cases h1 : 0 < net.pMs u k i * Complex.normSq (net.fMac u k i) *
      Complex.normSq (net.hBc k j)
  · exact add_pos_of_pos_of_nonneg (div_pos (mul_pos h1 hm) hd1)
      (div_nonneg (mul_nonneg (mul_nonneg hγ (Complex.normSq_nonneg _)) hm.le) hd2.le)
  · have h2 : 0 < net.pBs k i * Complex.normSq (net.hMac k i) *
        Complex.normSq (net.fBc k u j) := by linarith
    exact add_pos_of_nonneg_of_pos
      (div_nonneg (mul_nonneg (mul_nonneg hα (Complex.normSq_nonneg _)) hm.le) hd1.le)
      (div_pos (mul_pos h2 hm) hd2)

private lemma term_deriv_antitone {α β m p₁ p₂ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hm : 0 < m) (hp₁ : 0 ≤ p₁) (hp : p₁ ≤ p₂) :
    (α * β * m) / (((1 + α) * β * p₂ + m) * (β * p₂ + m)) ≤
      (α * β * m) / (((1 + α) * β * p₁ + m) * (β * p₁ + m)) := by
  have hnum : 0 ≤ α * β * m := by positivity
  have h1a : 0 ≤ (1 + α) * β := by positivity
  have hd1 : 0 < ((1 + α) * β * p₁ + m) * (β * p₁ + m) := by positivity
  have hp₂ : 0 ≤ p₂ := hp₁.trans hp
  have hle1 : (1 + α) * β * p₁ + m ≤ (1 + α) * β * p₂ + m :=
    add_le_add (mul_le_mul_of_nonneg_left hp h1a) le_rfl
  have hle2 : β * p₁ + m ≤ β * p₂ + m :=
    add_le_add (mul_le_mul_of_nonneg_left hp hβ) le_rfl
  have h2nn : 0 ≤ β * p₁ + m := by positivity
  have h1nn2 : 0 ≤ (1 + α) * β * p₂ + m := by positivity
  have hle : ((1 + α) * β * p₁ + m) * (β * p₁ + m) ≤
      ((1 + α) * β * p₂ + m) * (β * p₂ + m) :=
    mul_le_mul hle1 hle2 h2nn h1nn2
  exact div_le_div_of_nonneg_left hnum hd1 hle

private lemma term_deriv_strictAnti {α β m p₁ p₂ : ℝ}
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hαβ : 0 < α * β) (hm : 0 < m) (hp₁ : 0 ≤ p₁) (hp : p₁ < p₂) :
    (α * β * m) / (((1 + α) * β * p₂ + m) * (β * p₂ + m)) <
      (α * β * m) / (((1 + α) * β * p₁ + m) * (β * p₁ + m)) := by
  have hα : 0 < α := lt_of_le_of_ne hα0 (by rintro rfl; simp at hαβ)
  have hβ : 0 < β := lt_of_le_of_ne hβ0 (by rintro rfl; simp at hαβ)
  have hnum : 0 < α * β * m := by positivity
  have hd1 : 0 < ((1 + α) * β * p₁ + m) * (β * p₁ + m) := by positivity
  have hlt1 : (1 + α) * β * p₁ + m < (1 + α) * β * p₂ + m := by
    have h1a : 0 < (1 + α) * β := by positivity
    linarith [mul_lt_mul_of_pos_left hp h1a]
  have hlt2 : β * p₁ + m < β * p₂ + m := by
    linarith [mul_lt_mul_of_pos_left hp hβ]
  have hlt : ((1 + α) * β * p₁ + m) * (β * p₁ + m) <
      ((1 + α) * β * p₂ + m) * (β * p₂ + m) :=
    mul_lt_mul'' hlt1 hlt2 (by positivity) (by positivity)
  exact div_lt_div_of_pos_left hnum hd1 hlt

/-- The derivative `pairSumRateDeriv net u k i j` is antitone on `Set.Ici 0`. -/
theorem antitoneOn_pairSumRateDeriv {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N) :
    AntitoneOn (pairSumRateDeriv net u k i j) (Set.Ici 0) := by
  intro p₁ hp₁ p₂ hp₂ hp
  have hm := macNoisePlusSignal_pos hphys u k i
  have hlog2 : 0 ≤ 1 / (2 * Real.log 2) := by positivity [Real.log_pos one_lt_two]
  simp only [pairSumRateDeriv_apply]
  exact mul_le_mul_of_nonneg_left
    (add_le_add
      (term_deriv_antitone (uplinkPathGain_nonneg hphys u k i)
        (Complex.normSq_nonneg _) hm hp₁ hp)
      (term_deriv_antitone (downlinkPathGain_nonneg hphys k i)
        (Complex.normSq_nonneg _) hm hp₁ hp))
    hlog2

/-- When at least one end-to-end path gain is positive, `pairSumRateDeriv` is strictly antitone
on `Set.Ici 0`. -/
theorem strictAntiOn_pairSumRateDeriv {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N)
    (hgain : 0 < net.pMs u k i * Complex.normSq (net.fMac u k i) * Complex.normSq (net.hBc k j) +
      net.pBs k i * Complex.normSq (net.hMac k i) * Complex.normSq (net.fBc k u j)) :
    StrictAntiOn (pairSumRateDeriv net u k i j) (Set.Ici 0) := by
  intro p₁ hp₁ p₂ hp₂ hp
  have hm := macNoisePlusSignal_pos hphys u k i
  have hlog2 : 0 < 1 / (2 * Real.log 2) := by positivity [Real.log_pos one_lt_two]
  simp only [pairSumRateDeriv_apply]
  refine mul_lt_mul_of_pos_left ?_ hlog2
  by_cases h1 : 0 < net.pMs u k i * Complex.normSq (net.fMac u k i) *
      Complex.normSq (net.hBc k j)
  · exact add_lt_add_of_lt_of_le
      (term_deriv_strictAnti (uplinkPathGain_nonneg hphys u k i)
        (Complex.normSq_nonneg _) h1 hm hp₁ hp)
      (term_deriv_antitone (downlinkPathGain_nonneg hphys k i)
        (Complex.normSq_nonneg _) hm hp₁ hp.le)
  · have h2 : 0 < net.pBs k i * Complex.normSq (net.hMac k i) *
        Complex.normSq (net.fBc k u j) := by linarith
    exact add_lt_add_of_le_of_lt
      (term_deriv_antitone (uplinkPathGain_nonneg hphys u k i)
        (Complex.normSq_nonneg _) hm hp₁ hp.le)
      (term_deriv_strictAnti (downlinkPathGain_nonneg hphys k i)
        (Complex.normSq_nonneg _) h2 hm hp₁ hp)

/-- **Concavity of two-way AF sum-rate** (Section II): on any physical network, for `(u, k, i, j)`,
`p ↦ R_{u,k,i,j}(p)` is concave on `p ≥ 0`. -/
theorem concaveOn_pairSumRate {net : TwoWayRelayNetwork M K N} (hphys : IsPhysicalNetwork net)
    (u : Fin M) (k : Fin K) (i j : Fin N) :
    ConcaveOn ℝ (Set.Ici 0) (pairSumRate net u k i j) := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) (continuousOn_pairSumRate hphys u k i j)
    ((differentiableOn_pairSumRate hphys u k i j).mono interior_subset) ?_
  rw [interior_Ici]
  intro p₁ hp₁ p₂ hp₂ hp
  rw [(hasDerivAt_pairSumRate hphys u k i j (le_of_lt hp₁)).deriv,
    (hasDerivAt_pairSumRate hphys u k i j (le_of_lt hp₂)).deriv]
  exact antitoneOn_pairSumRateDeriv hphys u k i j (le_of_lt hp₁) (le_of_lt hp₂) hp

/-- Strict concavity of `pairSumRate net u k i j` on `p ≥ 0` when at least one end-to-end path
gain is strictly positive. -/
theorem strictConcaveOn_pairSumRate {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N)
    (hgain : 0 < net.pMs u k i * Complex.normSq (net.fMac u k i) * Complex.normSq (net.hBc k j) +
      net.pBs k i * Complex.normSq (net.hMac k i) * Complex.normSq (net.fBc k u j)) :
    StrictConcaveOn ℝ (Set.Ici 0) (pairSumRate net u k i j) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
    (continuousOn_pairSumRate hphys u k i j) ?_
  rw [interior_Ici]
  intro p₁ hp₁ p₂ hp₂ hp
  rw [(hasDerivAt_pairSumRate hphys u k i j (le_of_lt hp₁)).deriv,
    (hasDerivAt_pairSumRate hphys u k i j (le_of_lt hp₂)).deriv]
  exact strictAntiOn_pairSumRateDeriv hphys u k i j hgain (le_of_lt hp₁) (le_of_lt hp₂) hp

/-- Nonnegativity of `pairSumRate net u k i j p` for `p ≥ 0`. -/
lemma pairSumRate_nonneg {net : TwoWayRelayNetwork M K N} (hphys : IsPhysicalNetwork net)
    (u : Fin M) (k : Fin K) (i j : Fin N) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ pairSumRate net u k i j p := by
  have hfrac1 : 0 ≤ (net.pMs u k i * Complex.normSq (net.fMac u k i) *
      (p * Complex.normSq (net.hBc k j))) /
      (p * Complex.normSq (net.hBc k j) + macNoisePlusSignal net u k i) :=
    div_nonneg (mul_nonneg (uplinkPathGain_nonneg hphys u k i)
      (mul_nonneg hp (Complex.normSq_nonneg _)))
      (add_nonneg (mul_nonneg hp (Complex.normSq_nonneg _))
        (macNoisePlusSignal_pos hphys u k i).le)
  have hfrac2 : 0 ≤ (net.pBs k i * Complex.normSq (net.hMac k i) *
      (p * Complex.normSq (net.fBc k u j))) /
      (p * Complex.normSq (net.fBc k u j) + macNoisePlusSignal net u k i) :=
    div_nonneg (mul_nonneg (downlinkPathGain_nonneg hphys k i)
      (mul_nonneg hp (Complex.normSq_nonneg _)))
      (add_nonneg (mul_nonneg hp (Complex.normSq_nonneg _))
        (macNoisePlusSignal_pos hphys u k i).le)
  rw [pairSumRate_apply]
  have hl1 : 0 ≤ Real.logb 2 (1 + (net.pMs u k i * Complex.normSq (net.fMac u k i) *
      (p * Complex.normSq (net.hBc k j))) /
      (p * Complex.normSq (net.hBc k j) + macNoisePlusSignal net u k i)) :=
    Real.logb_nonneg one_lt_two (by linarith)
  have hl2 : 0 ≤ Real.logb 2 (1 + (net.pBs k i * Complex.normSq (net.hMac k i) *
      (p * Complex.normSq (net.fBc k u j))) /
      (p * Complex.normSq (net.fBc k u j) + macNoisePlusSignal net u k i)) :=
    Real.logb_nonneg one_lt_two (by linarith)
  positivity

/-- Uniform asymptotic upper bound on `pairSumRate net u k i j p` for all `p ≥ 0`. -/
theorem pairSumRate_le_asymptotic {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N)
    {p : ℝ} (hp : 0 ≤ p) :
    pairSumRate net u k i j p ≤
      (1 / 2 : ℝ) * Real.logb 2 (1 + net.pMs u k i * Complex.normSq (net.fMac u k i)) +
      (1 / 2 : ℝ) * Real.logb 2 (1 + net.pBs k i * Complex.normSq (net.hMac k i)) := by
  have hm := macNoisePlusSignal_pos hphys u k i
  have hden1 : 0 < p * Complex.normSq (net.hBc k j) + macNoisePlusSignal net u k i :=
    add_pos_of_nonneg_of_pos (mul_nonneg hp (Complex.normSq_nonneg _)) hm
  have hden2 : 0 < p * Complex.normSq (net.fBc k u j) + macNoisePlusSignal net u k i :=
    add_pos_of_nonneg_of_pos (mul_nonneg hp (Complex.normSq_nonneg _)) hm
  have hterm1 : 1 + (net.pMs u k i * Complex.normSq (net.fMac u k i) *
      (p * Complex.normSq (net.hBc k j))) /
      (p * Complex.normSq (net.hBc k j) + macNoisePlusSignal net u k i) ≤
      1 + net.pMs u k i * Complex.normSq (net.fMac u k i) := by
    rw [add_le_add_iff_left, div_le_iff₀ hden1]
    have hnonneg : 0 ≤ net.pMs u k i * Complex.normSq (net.fMac u k i) *
        macNoisePlusSignal net u k i := mul_nonneg (uplinkPathGain_nonneg hphys u k i) hm.le
    nlinarith
  have hterm2 : 1 + (net.pBs k i * Complex.normSq (net.hMac k i) *
      (p * Complex.normSq (net.fBc k u j))) /
      (p * Complex.normSq (net.fBc k u j) + macNoisePlusSignal net u k i) ≤
      1 + net.pBs k i * Complex.normSq (net.hMac k i) := by
    rw [add_le_add_iff_left, div_le_iff₀ hden2]
    have hnonneg : 0 ≤ net.pBs k i * Complex.normSq (net.hMac k i) *
        macNoisePlusSignal net u k i := mul_nonneg (downlinkPathGain_nonneg hphys k i) hm.le
    nlinarith
  have hpos1 : 0 < 1 + (net.pMs u k i * Complex.normSq (net.fMac u k i) *
      (p * Complex.normSq (net.hBc k j))) /
      (p * Complex.normSq (net.hBc k j) + macNoisePlusSignal net u k i) :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg
      (uplinkPathGain_nonneg hphys u k i) (mul_nonneg hp (Complex.normSq_nonneg _))) hden1.le)
  have hpos2 : 0 < 1 + (net.pBs k i * Complex.normSq (net.hMac k i) *
      (p * Complex.normSq (net.fBc k u j))) /
      (p * Complex.normSq (net.fBc k u j) + macNoisePlusSignal net u k i) :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg
      (downlinkPathGain_nonneg hphys k i) (mul_nonneg hp (Complex.normSq_nonneg _))) hden2.le)
  rw [pairSumRate_apply]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two hpos1 hterm1) (by positivity))
    (mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two hpos2 hterm2) (by positivity))

/-- Derivative `pairSumRateDeriv net u k i j p` tends to `0` as `p → +∞`. -/
theorem tendsto_pairSumRateDeriv_atTop {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) (u : Fin M) (k : Fin K) (i j : Fin N) :
    Tendsto (pairSumRateDeriv net u k i j) atTop (nhds 0) := by
  have hterm : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      Tendsto (fun p : ℝ ↦ (a * b * macNoisePlusSignal net u k i) /
        (((1 + a) * b * p + macNoisePlusSignal net u k i) *
         (b * p + macNoisePlusSignal net u k i))) atTop (nhds 0) := by
    intro a b ha hb
    rcases eq_or_lt_of_le hb with rfl | hbpos
    · simp
    · have hlin : Tendsto (fun p : ℝ ↦ b * p + macNoisePlusSignal net u k i) atTop atTop :=
        (tendsto_id.const_mul_atTop hbpos).atTop_add tendsto_const_nhds
      have hprod : Tendsto (fun p : ℝ ↦
          (((1 + a) * b * p + macNoisePlusSignal net u k i) *
           (b * p + macNoisePlusSignal net u k i))) atTop atTop := by
        refine tendsto_atTop_mono' _ ((eventually_ge_atTop (0 : ℝ)).mono fun p hp ↦ ?_) hlin
        have h1m : 1 ≤ macNoisePlusSignal net u k i := one_le_macNoisePlusSignal hphys u k i
        have h1p : 0 ≤ (1 + a) * b * p := by positivity
        have h1 : 1 ≤ (1 + a) * b * p + macNoisePlusSignal net u k i := by linarith
        have h2 : 0 ≤ b * p + macNoisePlusSignal net u k i := by positivity
        nlinarith
      exact tendsto_const_nhds.div_atTop hprod
  have hsum := (hterm (uplinkPathGain_nonneg hphys u k i) (Complex.normSq_nonneg (net.hBc k j))).add
    (hterm (downlinkPathGain_nonneg hphys k i) (Complex.normSq_nonneg (net.fBc k u j)))
  have hzero : (1 / (2 * Real.log 2)) * (0 + 0 : ℝ) = 0 := by ring
  rw [← hzero]
  exact (hsum.const_mul (1 / (2 * Real.log 2))).congr fun p ↦ by
    simp [pairSumRateDeriv_apply]

end SumRate

/-! ### 3. Primal Mixed-Integer Nonlinear Program (Eqs. (2)–(5)) -/

section PrimalProblem

variable {M K N : ℕ}

/-- Binary subcarrier-pairing and user-relay assignment set `T` (Eqs. (2)–(3)): each MAC subcarrier
`i` and each BC subcarrier `j` is used by at most one tuple `(u, k, i, j)`. -/
@[expose]
def IsSubcarrierAssignment (M K N : ℕ) (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) : Prop :=
  (∀ u k i j, ρ u k i j = 0 ∨ ρ u k i j = 1) ∧
  (∀ i : Fin N, ∑ u : Fin M, ∑ k : Fin K, ∑ j : Fin N, ρ u k i j ≤ 1) ∧
  (∀ j : Fin N, ∑ u : Fin M, ∑ k : Fin K, ∑ i : Fin N, ρ u k i j ≤ 1)

lemma isSubcarrierAssignment_def (M K N : ℕ) (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) :
    IsSubcarrierAssignment M K N ρ =
      ((∀ u k i j, ρ u k i j = 0 ∨ ρ u k i j = 1) ∧
       (∀ i : Fin N, ∑ u : Fin M, ∑ k : Fin K, ∑ j : Fin N, ρ u k i j ≤ 1) ∧
       (∀ j : Fin N, ∑ u : Fin M, ∑ k : Fin K, ∑ i : Fin N, ρ u k i j ≤ 1)) :=
  by rfl

lemma isSubcarrierAssignment_iff (M K N : ℕ) (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) :
    IsSubcarrierAssignment M K N ρ ↔
      (∀ u k i j, ρ u k i j = 0 ∨ ρ u k i j = 1) ∧
      (∀ i : Fin N, ∑ u : Fin M, ∑ k : Fin K, ∑ j : Fin N, ρ u k i j ≤ 1) ∧
      (∀ j : Fin N, ∑ u : Fin M, ∑ k : Fin K, ∑ i : Fin N, ρ u k i j ≤ 1) :=
  by rfl

lemma IsSubcarrierAssignment.nonneg {ρ : Fin M → Fin K → Fin N → Fin N → ℝ}
    (h : IsSubcarrierAssignment M K N ρ) (u : Fin M) (k : Fin K) (i j : Fin N) :
    0 ≤ ρ u k i j := by
  rcases h.1 u k i j with h0 | h0 <;> simp [h0]

lemma IsSubcarrierAssignment.le_one {ρ : Fin M → Fin K → Fin N → Fin N → ℝ}
    (h : IsSubcarrierAssignment M K N ρ) (u : Fin M) (k : Fin K) (i j : Fin N) :
    ρ u k i j ≤ 1 := by
  rcases h.1 u k i j with h0 | h0 <;> simp [h0]

/-- For a fixed `(u, k, j)`, at most one MAC subcarrier `i` is paired with `j` under `ρ ∈ T`. -/
lemma IsSubcarrierAssignment.unique_mac_of_bc {ρ : Fin M → Fin K → Fin N → Fin N → ℝ}
    (h : IsSubcarrierAssignment M K N ρ) {u : Fin M} {k : Fin K} {i₁ i₂ j : Fin N}
    (h₁ : ρ u k i₁ j = 1) (h₂ : ρ u k i₂ j = 1) : i₁ = i₂ := by
  by_contra hne
  have hle : ρ u k i₁ j + ρ u k i₂ j ≤
      ∑ u' : Fin M, ∑ k' : Fin K, ∑ i' : Fin N, ρ u' k' i' j := by
    have hin : ρ u k i₁ j + ρ u k i₂ j ≤ ∑ i' : Fin N, ρ u k i' j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ i₂⟩),
        ← add_assoc]
      exact le_add_of_nonneg_right <|
        Finset.sum_nonneg fun i' _ ↦ h.nonneg u k i' j
    have hk : ∑ i' : Fin N, ρ u k i' j ≤ ∑ k' : Fin K, ∑ i' : Fin N, ρ u k' i' j :=
      Finset.single_le_sum (fun k' _ ↦ Finset.sum_nonneg fun i' _ ↦ h.nonneg u k' i' j)
        (Finset.mem_univ k)
    have hu : ∑ k' : Fin K, ∑ i' : Fin N, ρ u k' i' j ≤
        ∑ u' : Fin M, ∑ k' : Fin K, ∑ i' : Fin N, ρ u' k' i' j :=
      Finset.single_le_sum
        (fun u' _ ↦ Finset.sum_nonneg fun k' _ ↦ Finset.sum_nonneg fun i' _ ↦ h.nonneg u' k' i' j)
        (Finset.mem_univ u)
    linarith
  linarith [h.2.2 j]

/-- For a fixed subcarrier pair `(i, j)`, at most one `(u, k)` pair is active under `ρ ∈ T`. -/
lemma IsSubcarrierAssignment.unique_user_relay_of_pair {ρ : Fin M → Fin K → Fin N → Fin N → ℝ}
    (h : IsSubcarrierAssignment M K N ρ) {u₁ u₂ : Fin M} {k₁ k₂ : Fin K} {i j : Fin N}
    (h₁ : ρ u₁ k₁ i j = 1) (h₂ : ρ u₂ k₂ i j = 1) : u₁ = u₂ ∧ k₁ = k₂ := by
  by_contra hne
  have hne' : (u₁, k₁) ≠ (u₂, k₂) :=
    fun heq ↦ hne ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  have hle : ρ u₁ k₁ i j + ρ u₂ k₂ i j ≤
      ∑ u' : Fin M, ∑ k' : Fin K, ∑ j' : Fin N, ρ u' k' i j' := by
    have hsum : (∑ u' : Fin M, ∑ k' : Fin K, ∑ j' : Fin N, ρ u' k' i j') =
        ∑ p : Fin M × Fin K, ∑ j' : Fin N, ρ p.1 p.2 i j' :=
      (Fintype.sum_prod_type fun p : Fin M × Fin K ↦ ∑ j' : Fin N, ρ p.1 p.2 i j').symm
    rw [hsum]
    have h1le : ρ u₁ k₁ i j ≤ ∑ j' : Fin N, ρ u₁ k₁ i j' :=
      Finset.single_le_sum (fun j' _ ↦ h.nonneg u₁ k₁ i j') (Finset.mem_univ j)
    have h2le : ρ u₂ k₂ i j ≤ ∑ j' : Fin N, ρ u₂ k₂ i j' :=
      Finset.single_le_sum (fun j' _ ↦ h.nonneg u₂ k₂ i j') (Finset.mem_univ j)
    have hpair : (∑ j' : Fin N, ρ u₁ k₁ i j') + (∑ j' : Fin N, ρ u₂ k₂ i j') ≤
        ∑ p : Fin M × Fin K, ∑ j' : Fin N, ρ p.1 p.2 i j' := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (u₁, k₁)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne'.symm, Finset.mem_univ (u₂, k₂)⟩),
        ← add_assoc]
      exact le_add_of_nonneg_right <|
        Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun j' _ ↦ h.nonneg p.1 p.2 i j'
    linarith
  linarith [h.2.1 i]

/-- Compatible relay power allocation set `P(ρ)`: `p_{k,u,j} ≥ 0`, and `p_{k,u,j} = 0` whenever
subcarrier `j` is not paired with any incoming subcarrier for `(u, k)`. -/
@[expose]
def IsPowerAllocationFor (ρ : Fin M → Fin K → Fin N → Fin N → ℝ)
    (p : Fin K → Fin M → Fin N → ℝ) : Prop :=
  (∀ k u j, 0 ≤ p k u j) ∧ (∀ k u j, (∀ i, ρ u k i j = 0) → p k u j = 0)

lemma isPowerAllocationFor_def (ρ : Fin M → Fin K → Fin N → Fin N → ℝ)
    (p : Fin K → Fin M → Fin N → ℝ) :
    IsPowerAllocationFor ρ p =
      ((∀ k u j, 0 ≤ p k u j) ∧ (∀ k u j, (∀ i, ρ u k i j = 0) → p k u j = 0)) :=
  by rfl

lemma isPowerAllocationFor_iff (ρ : Fin M → Fin K → Fin N → Fin N → ℝ)
    (p : Fin K → Fin M → Fin N → ℝ) :
    IsPowerAllocationFor ρ p ↔
      (∀ k u j, 0 ≤ p k u j) ∧ (∀ k u j, (∀ i, ρ u k i j = 0) → p k u j = 0) :=
  by rfl

/-- Per-relay peak transmit power constraint (Eq. (4)): `∑ u, ∑ j, p_{k,u,j} ≤ P_k`. -/
@[expose]
def SatisfiesRelayPowerBudget (net : TwoWayRelayNetwork M K N)
    (p : Fin K → Fin M → Fin N → ℝ) : Prop :=
  ∀ k : Fin K, ∑ u : Fin M, ∑ j : Fin N, p k u j ≤ net.relayPowerBudget k

lemma satisfiesRelayPowerBudget_def (net : TwoWayRelayNetwork M K N)
    (p : Fin K → Fin M → Fin N → ℝ) :
    SatisfiesRelayPowerBudget net p =
      (∀ k : Fin K, ∑ u : Fin M, ∑ j : Fin N, p k u j ≤ net.relayPowerBudget k) :=
  by rfl

lemma satisfiesRelayPowerBudget_iff (net : TwoWayRelayNetwork M K N)
    (p : Fin K → Fin M → Fin N → ℝ) :
    SatisfiesRelayPowerBudget net p ↔
      ∀ k : Fin K, ∑ u : Fin M, ∑ j : Fin N, p k u j ≤ net.relayPowerBudget k :=
  by rfl

/-- Primal feasibility for the joint subcarrier-pairing and relay-power allocation problem (5). -/
@[expose]
def IsPrimalFeasible (net : TwoWayRelayNetwork M K N)
    (p : Fin K → Fin M → Fin N → ℝ) (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) : Prop :=
  IsSubcarrierAssignment M K N ρ ∧ IsPowerAllocationFor ρ p ∧ SatisfiesRelayPowerBudget net p

lemma isPrimalFeasible_def (net : TwoWayRelayNetwork M K N)
    (p : Fin K → Fin M → Fin N → ℝ) (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) :
    IsPrimalFeasible net p ρ =
      (IsSubcarrierAssignment M K N ρ ∧ IsPowerAllocationFor ρ p ∧
        SatisfiesRelayPowerBudget net p) :=
  by rfl

lemma isPrimalFeasible_iff (net : TwoWayRelayNetwork M K N)
    (p : Fin K → Fin M → Fin N → ℝ) (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) :
    IsPrimalFeasible net p ρ ↔
      IsSubcarrierAssignment M K N ρ ∧ IsPowerAllocationFor ρ p ∧ SatisfiesRelayPowerBudget net p :=
  by rfl

/-- Total weighted system throughput objective (Eq. (5)):
`∑ u, w_u ∑ k, ∑ i, ∑ j, ρ_{u,k,i,j} R_{u,k,i,j}(p_{k,u,j})`. -/
noncomputable def weightedSumRate (net : TwoWayRelayNetwork M K N)
    (p : Fin K → Fin M → Fin N → ℝ) (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) : ℝ :=
  ∑ u : Fin M, net.userWeight u *
    ∑ k : Fin K, ∑ i : Fin N, ∑ j : Fin N, ρ u k i j * pairSumRate net u k i j (p k u j)

lemma weightedSumRate_def (net : TwoWayRelayNetwork M K N)
    (p : Fin K → Fin M → Fin N → ℝ) (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) :
    weightedSumRate net p ρ = ∑ u : Fin M, net.userWeight u *
      ∑ k : Fin K, ∑ i : Fin N, ∑ j : Fin N, ρ u k i j * pairSumRate net u k i j (p k u j) :=
  by rfl

@[simp, grind =]
lemma weightedSumRate_apply (net : TwoWayRelayNetwork M K N)
    (p : Fin K → Fin M → Fin N → ℝ) (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) :
    weightedSumRate net p ρ = ∑ u : Fin M, net.userWeight u *
      ∑ k : Fin K, ∑ i : Fin N, ∑ j : Fin N, ρ u k i j * pairSumRate net u k i j (p k u j) :=
  by rfl

/-- Zero assignment and zero power allocation are always primal feasible on a physical network. -/
lemma isPrimalFeasible_zero {net : TwoWayRelayNetwork M K N} (hphys : IsPhysicalNetwork net) :
    IsPrimalFeasible net 0 0 := by
  refine ⟨⟨fun _ _ _ _ ↦ Or.inl rfl, fun _ ↦ by simp, fun _ ↦ by simp⟩,
    ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ rfl⟩, fun k ↦ ?_⟩
  simpa using hphys.relayPowerBudget_nonneg k

/-- Set of achievable primal weighted sum-rate values over all primal feasible `(p, ρ)`. -/
@[expose]
def primalObjectiveSet (net : TwoWayRelayNetwork M K N) : Set ℝ :=
  {r : ℝ | ∃ p ρ, IsPrimalFeasible net p ρ ∧ weightedSumRate net p ρ = r}

lemma primalObjectiveSet_def (net : TwoWayRelayNetwork M K N) :
    primalObjectiveSet net =
      {r : ℝ | ∃ p ρ, IsPrimalFeasible net p ρ ∧ weightedSumRate net p ρ = r} :=
  by rfl

lemma mem_primalObjectiveSet_iff (net : TwoWayRelayNetwork M K N) (r : ℝ) :
    r ∈ primalObjectiveSet net ↔ ∃ p ρ, IsPrimalFeasible net p ρ ∧ weightedSumRate net p ρ = r :=
  by rfl

/-- Primal optimal weighted throughput `sSup (primalObjectiveSet net)` of problem (5). -/
noncomputable def primalOptimalValue (net : TwoWayRelayNetwork M K N) : ℝ :=
  sSup (primalObjectiveSet net)

lemma primalOptimalValue_def (net : TwoWayRelayNetwork M K N) :
    primalOptimalValue net = sSup (primalObjectiveSet net) :=
  by rfl

/-- Global optimality predicate for the primal MINLP problem (5). -/
@[expose]
def IsPrimalOptimal (net : TwoWayRelayNetwork M K N)
    (p : Fin K → Fin M → Fin N → ℝ) (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) : Prop :=
  IsPrimalFeasible net p ρ ∧
    ∀ p' ρ', IsPrimalFeasible net p' ρ' → weightedSumRate net p' ρ' ≤ weightedSumRate net p ρ

lemma isPrimalOptimal_def (net : TwoWayRelayNetwork M K N)
    (p : Fin K → Fin M → Fin N → ℝ) (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) :
    IsPrimalOptimal net p ρ =
      (IsPrimalFeasible net p ρ ∧
        ∀ p' ρ', IsPrimalFeasible net p' ρ' →
          weightedSumRate net p' ρ' ≤ weightedSumRate net p ρ) :=
  by rfl

lemma isPrimalOptimal_iff (net : TwoWayRelayNetwork M K N)
    (p : Fin K → Fin M → Fin N → ℝ) (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) :
    IsPrimalOptimal net p ρ ↔
      IsPrimalFeasible net p ρ ∧
        ∀ p' ρ', IsPrimalFeasible net p' ρ' → weightedSumRate net p' ρ' ≤ weightedSumRate net p ρ :=
  by rfl

/-- Nonemptiness of `primalObjectiveSet net` on any physical network. -/
lemma primalObjectiveSet_nonempty {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) : (primalObjectiveSet net).Nonempty :=
  ⟨0, 0, 0, isPrimalFeasible_zero hphys, by simp [weightedSumRate_apply]⟩

/-- Upper boundedness of `primalObjectiveSet net` on any physical network. -/
theorem bddAbove_primalObjectiveSet {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) : BddAbove (primalObjectiveSet net) := by
  let B : ℝ := ∑ u : Fin M, net.userWeight u * ∑ k : Fin K, ∑ i : Fin N, ∑ _j : Fin N,
    ((1 / 2 : ℝ) * Real.logb 2 (1 + net.pMs u k i * Complex.normSq (net.fMac u k i)) +
     (1 / 2 : ℝ) * Real.logb 2 (1 + net.pBs k i * Complex.normSq (net.hMac k i)))
  refine ⟨B, ?_⟩
  rintro _ ⟨p, ρ, hfeas, rfl⟩
  rw [weightedSumRate_apply]
  refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left ?_ (hphys.userWeight_nonneg u)
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦
    Finset.sum_le_sum fun j _ ↦ ?_
  have hrate := pairSumRate_le_asymptotic hphys u k i j (hfeas.2.1.1 k u j)
  have hrate_nn : 0 ≤ (1 / 2 : ℝ) * Real.logb 2
      (1 + net.pMs u k i * Complex.normSq (net.fMac u k i)) +
      (1 / 2 : ℝ) * Real.logb 2 (1 + net.pBs k i * Complex.normSq (net.hMac k i)) :=
    (pairSumRate_nonneg hphys u k i j (hfeas.2.1.1 k u j)).trans hrate
  calc ρ u k i j * pairSumRate net u k i j (p k u j)
      ≤ ρ u k i j * ((1 / 2 : ℝ) * Real.logb 2
          (1 + net.pMs u k i * Complex.normSq (net.fMac u k i)) +
          (1 / 2 : ℝ) * Real.logb 2 (1 + net.pBs k i * Complex.normSq (net.hMac k i))) :=
        mul_le_mul_of_nonneg_left hrate (hfeas.1.nonneg u k i j)
    _ ≤ 1 * ((1 / 2 : ℝ) * Real.logb 2
          (1 + net.pMs u k i * Complex.normSq (net.fMac u k i)) +
          (1 / 2 : ℝ) * Real.logb 2 (1 + net.pBs k i * Complex.normSq (net.hMac k i))) :=
        mul_le_mul_of_nonneg_right (hfeas.1.le_one u k i j) hrate_nn
    _ = _ := one_mul _

/-- Every primal feasible `(p, ρ)` has weighted sum-rate at most `primalOptimalValue net`. -/
theorem weightedSumRate_le_primalOptimalValue {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) {p : Fin K → Fin M → Fin N → ℝ}
    {ρ : Fin M → Fin K → Fin N → Fin N → ℝ} (hfeas : IsPrimalFeasible net p ρ) :
    weightedSumRate net p ρ ≤ primalOptimalValue net :=
  le_csSup (bddAbove_primalObjectiveSet hphys) ⟨p, ρ, hfeas, rfl⟩

/-- Nonnegativity of `primalOptimalValue net` on any physical network. -/
lemma primalOptimalValue_nonneg {net : TwoWayRelayNetwork M K N}
    (hphys : IsPhysicalNetwork net) : 0 ≤ primalOptimalValue net := by
  have h0 := weightedSumRate_le_primalOptimalValue hphys (isPrimalFeasible_zero hphys)
  simpa [weightedSumRate_apply] using h0

/-- Characterization of `IsPrimalOptimal` via equality with `primalOptimalValue net`. -/
theorem isPrimalOptimal_iff_weightedSumRate_eq_primalOptimalValue
    {net : TwoWayRelayNetwork M K N} (hphys : IsPhysicalNetwork net)
    {p : Fin K → Fin M → Fin N → ℝ} {ρ : Fin M → Fin K → Fin N → Fin N → ℝ} :
    IsPrimalOptimal net p ρ ↔
      IsPrimalFeasible net p ρ ∧ weightedSumRate net p ρ = primalOptimalValue net := by
  refine ⟨fun ⟨hfeas, hmax⟩ ↦ ⟨hfeas, le_antisymm
    (weightedSumRate_le_primalOptimalValue hphys hfeas)
    (csSup_le (primalObjectiveSet_nonempty hphys) fun _ ⟨p', ρ', hp', heq⟩ ↦
      heq ▸ hmax p' ρ' hp')⟩,
    fun ⟨hfeas, heq⟩ ↦ ⟨hfeas, fun p' ρ' hp' ↦
      heq ▸ weightedSumRate_le_primalOptimalValue hphys hp'⟩⟩

private noncomputable def assignmentToBool (ρ : Fin M → Fin K → Fin N → Fin N → ℝ)
    (u : Fin M) (k : Fin K) (i j : Fin N) : Bool :=
  decide (ρ u k i j = 1)

private def boolToAssignment (b : Fin M → Fin K → Fin N → Fin N → Bool)
    (u : Fin M) (k : Fin K) (i j : Fin N) : ℝ :=
  if b u k i j then 1 else 0

private lemma boolToAssignment_assignmentToBool {ρ : Fin M → Fin K → Fin N → Fin N → ℝ}
    (hbin : ∀ u k i j, ρ u k i j = 0 ∨ ρ u k i j = 1) :
    boolToAssignment (assignmentToBool ρ) = ρ := by
  funext u k i j
  rcases hbin u k i j with h0 | h1
  · simp [boolToAssignment, assignmentToBool, h0]
  · simp [boolToAssignment, assignmentToBool, h1]

private lemma continuousOn_sum_finset {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    {f : ι → X → ℝ} {A : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) A) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  rw [← continuousOn_univ]
  exact continuousOn_sum_finset fun i hi ↦ (hf i hi).continuousOn

/-- **Global attainment for the primal MINLP problem (5)**: every physical two-way relay network
admits a globally optimal subcarrier assignment `ρ*` and relay power allocation `p*`. -/
theorem exists_isPrimalOptimal {net : TwoWayRelayNetwork M K N} (hphys : IsPhysicalNetwork net) :
    ∃ p ρ, IsPrimalOptimal net p ρ := by
  classical
  let PBox : Set (Fin K → Fin M → Fin N → ℝ) :=
    Set.pi Set.univ fun k ↦ Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦
      Set.Icc 0 (net.relayPowerBudget k)
  have hPBox_compact : IsCompact PBox :=
    isCompact_univ_pi fun k ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_Icc
  let PSet (ρ : Fin M → Fin K → Fin N → Fin N → ℝ) : Set (Fin K → Fin M → Fin N → ℝ) :=
    {p | IsPowerAllocationFor ρ p ∧ SatisfiesRelayPowerBudget net p}
  have hPSet_sub : ∀ ρ, PSet ρ ⊆ PBox := by
    intro ρ p ⟨⟨hp_nn, _⟩, hp_bud⟩ k _ u _ j _
    refine ⟨hp_nn k u j, ?_⟩
    have hj : p k u j ≤ ∑ j' : Fin N, p k u j' :=
      Finset.single_le_sum (fun j' _ ↦ hp_nn k u j') (Finset.mem_univ j)
    have hu : ∑ j' : Fin N, p k u j' ≤ ∑ u' : Fin M, ∑ j' : Fin N, p k u' j' :=
      Finset.single_le_sum
        (fun u' _ ↦ Finset.sum_nonneg fun j' _ ↦ hp_nn k u' j') (Finset.mem_univ u)
    linarith [hp_bud k]
  have hcoord : ∀ (k : Fin K) (u : Fin M) (j : Fin N),
      Continuous (fun p : Fin K → Fin M → Fin N → ℝ ↦ p k u j) := fun k u j ↦
    (continuous_apply j).comp ((continuous_apply u).comp (continuous_apply k))
  have hPSet_closed : ∀ ρ, IsClosed (PSet ρ) := by
    intro ρ
    have hzero : Continuous (fun _ : Fin K → Fin M → Fin N → ℝ ↦ (0 : ℝ)) := continuous_const
    have h1 : IsClosed {p : Fin K → Fin M → Fin N → ℝ | ∀ k u j, 0 ≤ p k u j} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k ↦ isClosed_iInter fun u ↦ isClosed_iInter fun j ↦
        isClosed_le hzero (hcoord k u j)
    have h2 : IsClosed {p : Fin K → Fin M → Fin N → ℝ |
        ∀ k u j, (∀ i, ρ u k i j = 0) → p k u j = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k ↦ isClosed_iInter fun u ↦ isClosed_iInter fun j ↦
        isClosed_iInter fun _ ↦ isClosed_eq (hcoord k u j) hzero
    have h3 : IsClosed {p : Fin K → Fin M → Fin N → ℝ | SatisfiesRelayPowerBudget net p} := by
      simp only [SatisfiesRelayPowerBudget, Set.ofPred_forall]
      exact isClosed_iInter fun k ↦ isClosed_le
        (continuous_sum_finset fun u _ ↦ continuous_sum_finset fun j _ ↦ hcoord k u j)
        (continuous_const (y := net.relayPowerBudget k))
    have heq : PSet ρ =
        {p : Fin K → Fin M → Fin N → ℝ | ∀ k u j, 0 ≤ p k u j} ∩
          ({p : Fin K → Fin M → Fin N → ℝ | ∀ k u j, (∀ i, ρ u k i j = 0) → p k u j = 0} ∩
            {p : Fin K → Fin M → Fin N → ℝ | SatisfiesRelayPowerBudget net p}) := by
      ext p; simp [PSet, isPowerAllocationFor_iff, and_assoc]
    rw [heq]
    exact h1.inter (h2.inter h3)
  have hPSet_compact : ∀ ρ, IsCompact (PSet ρ) := fun ρ ↦
    hPBox_compact.of_isClosed_subset (hPSet_closed ρ) (hPSet_sub ρ)
  have hcont_obj : ∀ ρ, ContinuousOn (fun p ↦ weightedSumRate net p ρ)
      {p : Fin K → Fin M → Fin N → ℝ | ∀ k u j, 0 ≤ p k u j} := by
    intro ρ
    refine continuousOn_sum_finset fun u _ ↦ ContinuousOn.mul continuousOn_const <|
      continuousOn_sum_finset fun k _ ↦
      continuousOn_sum_finset fun i _ ↦
      continuousOn_sum_finset fun j _ ↦
      ContinuousOn.mul continuousOn_const <|
        (continuousOn_pairSumRate hphys u k i j).comp (hcoord k u j).continuousOn
          fun p hp ↦ hp k u j
  have hex_for_rho : ∀ ρ, ∃ pMax ∈ PSet ρ,
      ∀ p ∈ PSet ρ, weightedSumRate net p ρ ≤ weightedSumRate net pMax ρ := by
    intro ρ
    have hne : (PSet ρ).Nonempty :=
      ⟨0, ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ rfl⟩,
        fun k ↦ by simpa using hphys.relayPowerBudget_nonneg k⟩
    exact (hPSet_compact ρ).exists_isMaxOn hne
      ((hcont_obj ρ).mono fun p hp ↦ hp.1.1)
  choose pBest hpBest_mem hpBest_max using hex_for_rho
  let BSet : Finset (Fin M → Fin K → Fin N → Fin N → Bool) :=
    Finset.univ.filter fun b ↦ IsSubcarrierAssignment M K N (boolToAssignment b)
  have hBSet_ne : BSet.Nonempty := by
    refine ⟨fun _ _ _ _ ↦ false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hzero : boolToAssignment (M := M) (K := K) (N := N) (fun _ _ _ _ ↦ false) = 0 := by
      funext u k i j; rfl
    rw [hzero]
    exact (isPrimalFeasible_zero hphys).1
  obtain ⟨bBest, hbBest_mem, hbBest_max⟩ :=
    Finset.exists_max_image BSet
      (fun b ↦ weightedSumRate net (pBest (boolToAssignment b)) (boolToAssignment b)) hBSet_ne
  let ρStar := boolToAssignment bBest
  let pStar := pBest ρStar
  refine ⟨pStar, ρStar, ⟨(Finset.mem_filter.mp hbBest_mem).2, (hpBest_mem ρStar).1,
    (hpBest_mem ρStar).2⟩, fun p' ρ' ⟨hρ', hp'1, hp'2⟩ ↦ ?_⟩
  let b' := assignmentToBool ρ'
  have hb'_eq : boolToAssignment b' = ρ' := boolToAssignment_assignmentToBool hρ'.1
  have hb'_mem : b' ∈ BSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb'_eq ▸ hρ'⟩
  have h1 : weightedSumRate net p' ρ' ≤ weightedSumRate net (pBest ρ') ρ' :=
    hpBest_max ρ' p' ⟨hp'1, hp'2⟩
  have h2 : weightedSumRate net (pBest (boolToAssignment b')) (boolToAssignment b') ≤
      weightedSumRate net pStar ρStar :=
    hbBest_max b' hb'_mem
  rw [hb'_eq] at h2
  exact h1.trans h2

end PrimalProblem

end Papers.arxiv_1201_0081
