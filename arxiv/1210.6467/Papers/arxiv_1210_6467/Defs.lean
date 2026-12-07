module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Borresen, D. Broomhead, "Desynchronizing
   Networks Using Phase Resetting", arXiv:1210.6467 (v2), https://arxiv.org/abs/1210.6467v2.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Topology.Instances.AddCircle.Real
public import PaperLib.Dynamics.Flow.CoupledOscillator.PhaseConfig
public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage

/-!
# Definitions for Pulse-Coupled Oscillator Network Desynchronization

Core mathematical definitions and definitional API for Borresen and Broomhead,
*"Desynchronizing Networks Using Phase Resetting"* (`arXiv:1210.6467v2`), covering:

1. **Instantaneous pulse-coupling interaction function and two-oscillator dynamics**
   (`Section 2`, Equations (1)–(2)): `interactionFn`, `twoOscFlow`, `twoOscReset`,
   `twoOscHitTime`, `twoOscFirstReturn`, and the phase-difference return map `twoOscDiffMap`.
2. **$N$-oscillator rotating-frame reduction and permutation intertwining** (`Section 2`):
   the $(N-1) \times N$ phase-difference matrix `diffMatrix`, the reset map `resetDiffMap`,
   the induced $(N-1) \times (N-1)$ permutation action `permDiffMatrix`, the cyclic shift
   `cyclicShiftPerm` and `cyclicDiffMatrix`, the rotating-frame step `rotatingStep`,
   the $k$-step un-relabeled evolution `kStepDiffMap`, the ordered simplex `orderedSimplex`,
   and the three-oscillator triangular sectors `sectorA`, `sectorB`, `sectorC`.
3. **Non-identical frequencies and time-delayed shifted-cubic circle maps** (`Sections 3–4`,
   Equation (3)): `overtakingStrip`, the alternating firing return map `altReturnMap`
   (together with the literal equation `literalPaperAltMap` from the source), the shifted-cubic
   Hermite interpolant `delayCubicLift`, the piecewise-smooth interval map `delayInteractionFn`,
   and the continuous circle map `delayCircleMap` on `UnitAddCircle`.
4. **Coherence order parameter** (`Section 5`, Equation (4)): `coherenceOrderParam`, expressed
   directly via `Dynamics.kuramotoOrderParam`.

## Main declarations

- `Papers.arxiv_1210_6467.interactionFn`, `Papers.arxiv_1210_6467.twoOscDiffMap`
- `Papers.arxiv_1210_6467.diffMatrix`, `Papers.arxiv_1210_6467.resetDiffMap`,
  `Papers.arxiv_1210_6467.permDiffMatrix`, `Papers.arxiv_1210_6467.cyclicShiftPerm`,
  `Papers.arxiv_1210_6467.cyclicDiffMatrix`, `Papers.arxiv_1210_6467.rotatingStep`,
  `Papers.arxiv_1210_6467.kStepDiffMap`, `Papers.arxiv_1210_6467.orderedSimplex`,
  `Papers.arxiv_1210_6467.sectorA`, `Papers.arxiv_1210_6467.sectorB`,
  `Papers.arxiv_1210_6467.sectorC`
- `Papers.arxiv_1210_6467.overtakingStrip`, `Papers.arxiv_1210_6467.altReturnMap`,
  `Papers.arxiv_1210_6467.literalPaperAltMap`
- `Papers.arxiv_1210_6467.delayCubicLift`, `Papers.arxiv_1210_6467.delayInteractionFn`,
  `Papers.arxiv_1210_6467.delayCircleMap`
- `Papers.arxiv_1210_6467.coherenceOrderParam`

## Source correspondence

- `PLASub.tex`:
  - `eqn:IntFun` (`PLASub.tex:202-204`): `interactionFn`
  - `eqn:Diff2` (`PLASub.tex:244-251`): `twoOscDiffMap`
  - `sec:basic` (`PLASub.tex:279-351`, `fig:Faces`): `diffMatrix`, `resetDiffMap`,
    `permDiffMatrix`, `cyclicShiftPerm`, `cyclicDiffMatrix`, `rotatingStep`, `kStepDiffMap`,
    `orderedSimplex`, `sectorA`, `sectorB`, `sectorC`
  - `sec:NIF` (`PLASub.tex:380-405`, `fig:Overtake2`): `overtakingStrip`, `altReturnMap`,
    `literalPaperAltMap`
  - `sec:TD` (`PLASub.tex:444-466`, `fig:Delay`): `delayCubicLift`, `delayInteractionFn`,
    `delayCircleMap`
  - `sec:sims` (`PLASub.tex:516-518`): `coherenceOrderParam`

## Formalization Notes

See `README.md#formalization-notes` for details on the reciprocal frequency ratio in the
alternating return map (`PLASub.tex:401`) and the shifted constant term in the delay-compensated
cubic map (`PLASub.tex:449`).
-/

public section

namespace Papers.arxiv_1210_6467

/-! ### Section 2: Interaction function and two-oscillator dynamics -/

/-- The Mirollo–Strogatz-inspired nonlinear phase-resetting interaction function
$f(x) = \frac{1}{4}\bigl(\ln(1 + (e^2 - 1)x) - \ln(1 + (e^{-2} - 1)x)\bigr)$ (`eqn:IntFun`). -/
noncomputable def interactionFn (x : ℝ) : ℝ :=
  (1 / 4 : ℝ) *
    (Real.log (1 + (Real.exp 2 - 1) * x) - Real.log (1 + (Real.exp (-2) - 1) * x))

/-- Definitional unfolding of `interactionFn`. -/
theorem interactionFn_def (x : ℝ) :
    interactionFn x =
      (1 / 4 : ℝ) *
        (Real.log (1 + (Real.exp 2 - 1) * x) - Real.log (1 + (Real.exp (-2) - 1) * x)) := by
  rw [interactionFn]

/-- Uniform diagonal flow $\Phi_t(x_1, x_2) = (x_1 + t, x_2 + t)$ on the unit square prior to
boundary firing. -/
def twoOscFlow (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + t, p.2 + t)

/-- Definitional unfolding of `twoOscFlow`. -/
theorem twoOscFlow_def (t : ℝ) (p : ℝ × ℝ) :
    twoOscFlow t p = (p.1 + t, p.2 + t) := by
  rw [twoOscFlow]

/-- Component evaluation of `twoOscFlow`. -/
@[simp]
theorem twoOscFlow_apply (t : ℝ) (p : ℝ × ℝ) :
    twoOscFlow t p = (p.1 + t, p.2 + t) := by
  rw [twoOscFlow]

/-- Firing-and-reset transition on the boundary of $[0, 1]^2$: whichever oscillator reaches $1$
resets to $0$ and perturbs the other oscillator via `interactionFn`. -/
noncomputable def twoOscReset (p : ℝ × ℝ) : ℝ × ℝ :=
  if p.1 = 1 ∧ p.2 = 1 then (0, 0)
  else if p.1 = 1 then (0, interactionFn p.2)
  else if p.2 = 1 then (interactionFn p.1, 0)
  else p

/-- Definitional unfolding of `twoOscReset`. -/
theorem twoOscReset_def (p : ℝ × ℝ) :
    twoOscReset p =
      if p.1 = 1 ∧ p.2 = 1 then (0, 0)
      else if p.1 = 1 then (0, interactionFn p.2)
      else if p.2 = 1 then (interactionFn p.1, 0)
      else p := by
  rw [twoOscReset]

/-- Time $t_{\mathrm{hit}}(x_1, x_2) = 1 - \max(x_1, x_2)$ until the leading oscillator in
$[0, 1)^2$ reaches the firing threshold $1$. -/
def twoOscHitTime (p : ℝ × ℝ) : ℝ :=
  1 - max p.1 p.2

/-- Definitional unfolding of `twoOscHitTime`. -/
theorem twoOscHitTime_def (p : ℝ × ℝ) :
    twoOscHitTime p = 1 - max p.1 p.2 := by
  rw [twoOscHitTime]

/-- First-firing return map on $[0, 1)^2$ combining uniform diagonal flow to the boundary with
instantaneous pulse-resetting. -/
noncomputable def twoOscFirstReturn (p : ℝ × ℝ) : ℝ × ℝ :=
  twoOscReset (twoOscFlow (twoOscHitTime p) p)

/-- Definitional unfolding of `twoOscFirstReturn`. -/
theorem twoOscFirstReturn_def (p : ℝ × ℝ) :
    twoOscFirstReturn p = twoOscReset (twoOscFlow (twoOscHitTime p) p) := by
  rw [twoOscFirstReturn]

/-- Two-oscillator discrete phase-difference map $F(d)$ (`eqn:Diff2`) in the rotating frame
$d = x_1 - x_2$. -/
noncomputable def twoOscDiffMap (d : ℝ) : ℝ :=
  if d < 0 then interactionFn (d + 1)
  else if d = 0 then 0
  else -interactionFn (1 - d)

/-- Definitional unfolding of `twoOscDiffMap`. -/
theorem twoOscDiffMap_def (d : ℝ) :
    twoOscDiffMap d =
      if d < 0 then interactionFn (d + 1)
      else if d = 0 then 0
      else -interactionFn (1 - d) := by
  rw [twoOscDiffMap]

/-- Fixed point of `twoOscDiffMap` at the synchronous difference $d = 0$. -/
@[simp]
theorem twoOscDiffMap_zero : twoOscDiffMap 0 = 0 := by
  simp [twoOscDiffMap]

/-- Evaluation of `twoOscDiffMap` on negative phase differences $d < 0$. -/
theorem twoOscDiffMap_of_neg {d : ℝ} (hd : d < 0) :
    twoOscDiffMap d = interactionFn (d + 1) := by
  simp [twoOscDiffMap, hd]

/-- Evaluation of `twoOscDiffMap` on positive phase differences $d > 0$. -/
theorem twoOscDiffMap_of_pos {d : ℝ} (hd : 0 < d) :
    twoOscDiffMap d = -interactionFn (1 - d) := by
  simp [twoOscDiffMap, not_lt.mpr hd.le, hd.ne']

/-! ### Section 2: $N$-oscillator matrix reduction and permutation group action -/

/-- The $(n + 1) \times (n + 2)$ phase-difference matrix $M = (\mathbf{e} : -\mathbf{1}_{n+1})$
mapping $(x_0, \dots, x_{n+1})$ to $(x_0 - x_1, \dots, x_0 - x_{n+1})$. -/
def diffMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then 1 else if j = i.succ then -1 else 0

/-- Definitional unfolding of `diffMatrix`. -/
theorem diffMatrix_def (n : ℕ) :
    diffMatrix n =
      Matrix.of fun i j ↦ if j = 0 then 1 else if j = i.succ then -1 else 0 := by
  rw [diffMatrix]

/-- Entrywise evaluation of `diffMatrix`. -/
@[simp]
theorem diffMatrix_apply (n : ℕ) (i : Fin (n + 1)) (j : Fin (n + 2)) :
    diffMatrix n i j = if j = 0 then 1 else if j = i.succ then -1 else 0 := by
  rw [diffMatrix, Matrix.of_apply]

/-- The firing reset map $G_k(\mathbf{d}) = -f(1 - d_k)$ on phase differences in the ordered
rotating frame. -/
noncomputable def resetDiffMap (n : ℕ) (d : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun k ↦ -interactionFn (1 - d k)

/-- Definitional unfolding of `resetDiffMap`. -/
theorem resetDiffMap_def (n : ℕ) (d : Fin (n + 1) → ℝ) :
    resetDiffMap n d = fun k ↦ -interactionFn (1 - d k) := by
  funext k
  rw [resetDiffMap]

/-- Entrywise evaluation of `resetDiffMap`. -/
@[simp]
theorem resetDiffMap_apply (n : ℕ) (d : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    resetDiffMap n d k = -interactionFn (1 - d k) := by
  rw [resetDiffMap]

/-- The $(n + 1) \times (n + 1)$ matrix $T(\sigma) = -M'$ obtained by deleting the first column
of $-M P_\sigma$, satisfying $T(\sigma) M = M P_\sigma$. -/
def permDiffMatrix (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ -(diffMatrix n * σ.permMatrix ℝ) i j.succ

/-- Definitional unfolding of `permDiffMatrix`. -/
theorem permDiffMatrix_def (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) :
    permDiffMatrix n σ = Matrix.of fun i j ↦ -(diffMatrix n * σ.permMatrix ℝ) i j.succ := by
  rw [permDiffMatrix]

/-- Entrywise evaluation of `permDiffMatrix`. -/
@[simp]
theorem permDiffMatrix_apply (n : ℕ) (σ : Equiv.Perm (Fin (n + 2)))
    (i j : Fin (n + 1)) :
    permDiffMatrix n σ i j = -(diffMatrix n * σ.permMatrix ℝ) i j.succ := by
  rw [permDiffMatrix, Matrix.of_apply]

/-- The cyclic permutation $P_\ast(x_1, x_2, \dots, x_N) = (x_2, \dots, x_N, x_1)$ represented
on `Fin (n + 2)` by `finRotate (n + 2)`. -/
def cyclicShiftPerm (n : ℕ) : Equiv.Perm (Fin (n + 2)) :=
  finRotate (n + 2)

/-- Definitional unfolding of `cyclicShiftPerm`. -/
theorem cyclicShiftPerm_def (n : ℕ) :
    cyclicShiftPerm n = finRotate (n + 2) := by
  rw [cyclicShiftPerm]

/-- The reduced cyclic transformation $T_\ast = T(P_\ast)$ satisfying $T_\ast M = M P_\ast$. -/
def cyclicDiffMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  permDiffMatrix n (cyclicShiftPerm n)

/-- Definitional unfolding of `cyclicDiffMatrix`. -/
theorem cyclicDiffMatrix_def (n : ℕ) :
    cyclicDiffMatrix n = permDiffMatrix n (cyclicShiftPerm n) := by
  rw [cyclicDiffMatrix]

/-- Single firing-and-relabeling step $T_\ast \circ G$ in the ordered rotating frame. -/
noncomputable def rotatingStep (n : ℕ) (d : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  (cyclicDiffMatrix n).mulVec (resetDiffMap n d)

/-- Definitional unfolding of `rotatingStep`. -/
theorem rotatingStep_def (n : ℕ) (d : Fin (n + 1) → ℝ) :
    rotatingStep n d = (cyclicDiffMatrix n).mulVec (resetDiffMap n d) := by
  rw [rotatingStep]

/-- Un-relabeled $k$-step phase-difference map $T_\ast^{1-k} \circ G \circ (T_\ast \circ G)^{k-1}$
for $k \ge 1$ (with $T_\ast^{-1} = T(P_\ast^{-1})$). -/
noncomputable def kStepDiffMap (n : ℕ) (k : ℕ) (d : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  ((permDiffMatrix n (cyclicShiftPerm n)⁻¹) ^ (k - 1)).mulVec
    (resetDiffMap n ((rotatingStep n)^[k - 1] d))

/-- Definitional unfolding of `kStepDiffMap`. -/
theorem kStepDiffMap_def (n : ℕ) (k : ℕ) (d : Fin (n + 1) → ℝ) :
    kStepDiffMap n k d =
      ((permDiffMatrix n (cyclicShiftPerm n)⁻¹) ^ (k - 1)).mulVec
        (resetDiffMap n ((rotatingStep n)^[k - 1] d)) := by
  rw [kStepDiffMap]

/-- Ordered phase-difference simplex $\Delta_{n+1} = \{\mathbf{d} : 0 < d_0 < \dots < d_n < 1\}$
corresponding to strictly ordered phases $1 > x_0 > x_1 > \dots > x_{n+1} > 0$. -/
def orderedSimplex (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {d | 0 < d 0 ∧ (∀ i : Fin n, d i.castSucc < d i.succ) ∧ d (Fin.last n) < 1}

/-- Membership characterization for `orderedSimplex`. -/
@[simp]
theorem mem_orderedSimplex_iff (n : ℕ) (d : Fin (n + 1) → ℝ) :
    d ∈ orderedSimplex n ↔
      0 < d 0 ∧ (∀ i : Fin n, d i.castSucc < d i.succ) ∧ d (Fin.last n) < 1 := by
  rw [orderedSimplex]
  rfl

/-- Open triangular sector $\mathbf{A} = \{0 < d_1 < d_2 < 1\}$ in the three-oscillator
projected hexagon (`fig:Faces`). -/
def sectorA : Set (Fin 2 → ℝ) :=
  {d | 0 < d 0 ∧ d 0 < d 1 ∧ d 1 < 1}

/-- Membership characterization for `sectorA`. -/
@[simp]
theorem mem_sectorA_iff (d : Fin 2 → ℝ) :
    d ∈ sectorA ↔ 0 < d 0 ∧ d 0 < d 1 ∧ d 1 < 1 := by
  rw [sectorA]
  rfl

/-- Open triangular sector $\mathbf{B} = \{-1 < d_1 < d_2 < 0\}$ in the three-oscillator
projected hexagon (`fig:Faces`). -/
def sectorB : Set (Fin 2 → ℝ) :=
  {d | -1 < d 0 ∧ d 0 < d 1 ∧ d 1 < 0}

/-- Membership characterization for `sectorB`. -/
@[simp]
theorem mem_sectorB_iff (d : Fin 2 → ℝ) :
    d ∈ sectorB ↔ -1 < d 0 ∧ d 0 < d 1 ∧ d 1 < 0 := by
  rw [sectorB]
  rfl

/-- Open triangular sector $\mathbf{C} = \{d_1 > 0,\, d_2 < 0,\, d_1 - d_2 < 1\}$ in the
three-oscillator projected hexagon (`fig:Faces`). -/
def sectorC : Set (Fin 2 → ℝ) :=
  {d | 0 < d 0 ∧ d 1 < 0 ∧ d 0 - d 1 < 1}

/-- Membership characterization for `sectorC`. -/
@[simp]
theorem mem_sectorC_iff (d : Fin 2 → ℝ) :
    d ∈ sectorC ↔ 0 < d 0 ∧ d 1 < 0 ∧ d 0 - d 1 < 1 := by
  rw [sectorC]
  rfl

/-! ### Section 3: Non-identical frequencies and non-overtaking region -/

/-- The hashed overtaking strip $\{(x_1, x_2) \in [0, 1]^2 : \rho^{-1} x_1 \le x_2 \le
1 - \rho^{-1} + \rho^{-1} x_1\}$ for frequency ratio $\rho = \omega_1 / \omega_2$
(`fig:Overtake2`). -/
def overtakingStrip (ρ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
    (1 / ρ) * p.1 ≤ p.2 ∧ p.2 ≤ 1 - (1 / ρ) + (1 / ρ) * p.1}

/-- Membership characterization for `overtakingStrip`. -/
@[simp]
theorem mem_overtakingStrip_iff (ρ : ℝ) (p : ℝ × ℝ) :
    p ∈ overtakingStrip ρ ↔
      0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
        (1 / ρ) * p.1 ≤ p.2 ∧ p.2 ≤ 1 - (1 / ρ) + (1 / ρ) * p.1 := by
  rw [overtakingStrip]
  rfl

/-- Exact two-oscillator alternating firing return map
$R_\rho(x) = f\bigl(\rho(1 - f(\rho^{-1}(1 - x)))\bigr)$ for frequency ratio
$\rho = \omega_1 / \omega_2$. -/
noncomputable def altReturnMap (ρ x : ℝ) : ℝ :=
  interactionFn (ρ * (1 - interactionFn ((1 / ρ) * (1 - x))))

/-- Definitional unfolding of `altReturnMap`. -/
theorem altReturnMap_def (ρ x : ℝ) :
    altReturnMap ρ x = interactionFn (ρ * (1 - interactionFn ((1 / ρ) * (1 - x)))) := by
  rw [altReturnMap]

/-- Literal return-map formula $x \mapsto f(\rho(1 - f(\rho(1 - x))))$ printed in
`PLASub.tex:401` (used to formalize the source discrepancy for $\rho \neq 1$). -/
noncomputable def literalPaperAltMap (ρ x : ℝ) : ℝ :=
  interactionFn (ρ * (1 - interactionFn (ρ * (1 - x))))

/-- Definitional unfolding of `literalPaperAltMap`. -/
theorem literalPaperAltMap_def (ρ x : ℝ) :
    literalPaperAltMap ρ x = interactionFn (ρ * (1 - interactionFn (ρ * (1 - x)))) := by
  rw [literalPaperAltMap]

/-! ### Section 4: Time-delay shifted-cubic circle map -/

/-- Cubic coefficient $A(\tau, \beta)$ of the Hermite interpolant $g_{\tau,\beta}(u) = A u^3 +
B u^2 + C u$ satisfying $g(0)=0, g(1)=1, g(1/2+\tau)=1/2, g'(1/2+\tau)=\beta$. -/
noncomputable def delayCubicCoeffA (τ β : ℝ) : ℝ :=
  (2 * τ ^ 2 + (1 - β) * (1 / 4 - τ ^ 2)) / (1 / 4 - τ ^ 2) ^ 2

/-- Definitional unfolding of `delayCubicCoeffA`. -/
theorem delayCubicCoeffA_def (τ β : ℝ) :
    delayCubicCoeffA τ β =
      (2 * τ ^ 2 + (1 - β) * (1 / 4 - τ ^ 2)) / (1 / 4 - τ ^ 2) ^ 2 := by
  rw [delayCubicCoeffA]

/-- Quadratic coefficient $B(\tau, \beta)$ of the Hermite interpolant $g_{\tau,\beta}$. -/
noncomputable def delayCubicCoeffB (τ β : ℝ) : ℝ :=
  ((1 / 2 + τ) * (1 - (1 / 2 + τ) ^ 2) * (β - 1) - τ * (3 * (1 / 2 + τ) ^ 2 - 1)) /
    (1 / 4 - τ ^ 2) ^ 2

/-- Definitional unfolding of `delayCubicCoeffB`. -/
theorem delayCubicCoeffB_def (τ β : ℝ) :
    delayCubicCoeffB τ β =
      ((1 / 2 + τ) * (1 - (1 / 2 + τ) ^ 2) * (β - 1) - τ * (3 * (1 / 2 + τ) ^ 2 - 1)) /
        (1 / 4 - τ ^ 2) ^ 2 := by
  rw [delayCubicCoeffB]

/-- Linear coefficient $C(\tau, \beta) = 1 - A(\tau, \beta) - B(\tau, \beta)$ of the Hermite
interpolant $g_{\tau,\beta}$. -/
noncomputable def delayCubicCoeffC (τ β : ℝ) : ℝ :=
  1 - delayCubicCoeffA τ β - delayCubicCoeffB τ β

/-- Definitional unfolding of `delayCubicCoeffC`. -/
theorem delayCubicCoeffC_def (τ β : ℝ) :
    delayCubicCoeffC τ β = 1 - delayCubicCoeffA τ β - delayCubicCoeffB τ β := by
  rw [delayCubicCoeffC]

/-- Cubic polynomial $g_{\tau,\beta}(u) = A(\tau,\beta) u^3 + B(\tau,\beta) u^2 +
C(\tau,\beta) u$ on $[0, 1]$ interpolating $(0,0)$, $(1,1)$, and $(1/2+\tau, 1/2)$ with slope
$\beta$ at $1/2+\tau$. -/
noncomputable def delayCubicLift (τ β u : ℝ) : ℝ :=
  delayCubicCoeffA τ β * u ^ 3 + delayCubicCoeffB τ β * u ^ 2 + delayCubicCoeffC τ β * u

/-- Definitional unfolding of `delayCubicLift`. -/
theorem delayCubicLift_def (τ β u : ℝ) :
    delayCubicLift τ β u =
      delayCubicCoeffA τ β * u ^ 3 +
        delayCubicCoeffB τ β * u ^ 2 + delayCubicCoeffC τ β * u := by
  rw [delayCubicLift]

/-- Shifted-cubic interaction function
$f_{\tau,\beta}(x) = g_{\tau,\beta}(\mathrm{fract}(x + \tau))$ on $[0, 1)$ (`fig:Delay`), having a
stable fixed point at $x = 1/2$ and a jump discontinuity at $x = 1 - \tau$. -/
noncomputable def delayInteractionFn (τ β x : ℝ) : ℝ :=
  delayCubicLift τ β (Int.fract (x + τ))

/-- Definitional unfolding of `delayInteractionFn`. -/
theorem delayInteractionFn_def (τ β x : ℝ) :
    delayInteractionFn τ β x = delayCubicLift τ β (Int.fract (x + τ)) := by
  rw [delayInteractionFn]

/-- Continuous circle map $\tilde{f}_{\tau,\beta} : \mathcal{S}^1 \to \mathcal{S}^1$ on
`UnitAddCircle` induced by `delayCubicLift τ β` composed with phase shift by $\tau$. -/
noncomputable def delayCircleMap (τ β : ℝ) (z : UnitAddCircle) : UnitAddCircle :=
  AddCircle.liftIco (1 : ℝ) 0 (fun u : ℝ ↦ (delayCubicLift τ β u : UnitAddCircle))
    (z + (τ : UnitAddCircle))

/-- Definitional unfolding of `delayCircleMap`. -/
theorem delayCircleMap_def (τ β : ℝ) (z : UnitAddCircle) :
    delayCircleMap τ β z =
      AddCircle.liftIco (1 : ℝ) 0 (fun u : ℝ ↦ (delayCubicLift τ β u : UnitAddCircle))
        (z + (τ : UnitAddCircle)) := by
  rw [delayCircleMap]

/-! ### Section 5: Coherence order parameter -/

/-- Coherence order parameter $P(\mathbf{x}) = \frac{1}{N} \left|\sum_{k=1}^N e^{2\pi i x_k}\right|$
(`PLASub.tex:517`), defined via `Dynamics.kuramotoOrderParam`. -/
noncomputable def coherenceOrderParam (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  Dynamics.kuramotoOrderParam N (fun k ↦ 2 * Real.pi * x k)

/-- Definitional unfolding of `coherenceOrderParam`. -/
theorem coherenceOrderParam_def (N : ℕ) (x : Fin N → ℝ) :
    coherenceOrderParam N x = Dynamics.kuramotoOrderParam N (fun k ↦ 2 * Real.pi * x k) := by
  rw [coherenceOrderParam]

end Papers.arxiv_1210_6467

end
