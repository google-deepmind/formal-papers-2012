module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Önder Gökmen Yıldız, Murat Tosun, Sıddıka
   Özkaldı Karakuş, "A note on inextensible flows of curves in E^n", arXiv:1207.1543 (v1),
   https://arxiv.org/abs/1207.1543. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Data.Matrix.Basic

/-!
# Euclidean $n$-Space, Unit-Speed Curves, and Moving Frenet Frames

This module formalizes the preliminary differential geometry of curves in Euclidean $n$-space
$E^n = \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ n)$ from Section 2 of Yıldız, Tosun,
and Karakuş (`arXiv:1207.1543v1`):

1. **Standard Euclidean inner product and norm**: coordinate sum formulas for `⟪X, Y⟫` and `‖X‖`
   on `EuclideanSpace ℝ (Fin n)`.
2. **Unit-speed curves**: `IsUnitSpeedOn α I` characterizing unit-speed parametrizations
   $\langle \alpha'(s), \alpha'(s) \rangle = 1$ (equivalently $\|\alpha'(s)\| = 1$).
3. **Skew-symmetric Frenet–Serret matrix**: `frenetMatrix n k`, its skew-symmetry
   `(frenetMatrix n k)ᵀ = -frenetMatrix n k`, and row-wise linear combinations.
4. **Moving Frenet frame and non-degenerate curves**: `IsMovingFrenetFrameOn α V k I` and
   `IsNonDegenerateCurveOn k n I`, together with the first, intermediate, and final Frenet
   derivative equations and orthonormal frame expansion.

## Indexing Convention

In the source paper, Frenet frame vectors are indexed $1$-based as $\{V_1, \dots, V_n\}$ and
curvatures as $k_1, \dots, k_{n-1}$. In Lean we index the frame by `i : Fin n` (`0 ≤ i < n`,
corresponding to $V_{i+1}$) and the curvatures by `m : ℕ` (`k m` corresponding to $k_{m+1}$ for
`m + 1 < n`, with `k m = 0` for `n - 1 ≤ m`).

## Main declarations

- `Papers.arxiv_1207_1543.inner_euclidean_eq_sum`,
  `Papers.arxiv_1207_1543.norm_euclidean_eq_sqrt_inner`: Euclidean inner product and norm.
- `Papers.arxiv_1207_1543.IsUnitSpeedOn`,
  `Papers.arxiv_1207_1543.isUnitSpeedOn_iff_norm_eq_one`: unit-speed curve predicate.
- `Papers.arxiv_1207_1543.frenetMatrix`,
  `Papers.arxiv_1207_1543.transpose_frenetMatrix`: skew-symmetric Frenet–Serret matrix.
- `Papers.arxiv_1207_1543.IsMovingFrenetFrameOn`,
  `Papers.arxiv_1207_1543.IsNonDegenerateCurveOn`: moving Frenet frame and non-degeneracy.

## Source correspondence

- `arXiv:1207.1543v1` (`main.tex`), Section 2 (`Preliminary`):
  - Standard inner product and norm: `inner_euclidean_eq_sum`, `norm_euclidean_eq_sqrt_inner`.
  - Unit-speed curve: `IsUnitSpeedOn`, `isUnitSpeedOn_iff_norm_eq_one`.
  - Frenet–Serret matrix and equations: `frenetMatrix`, `transpose_frenetMatrix`,
    `IsMovingFrenetFrameOn`, `IsMovingFrenetFrameOn.deriv_frenet_zero`,
    `IsMovingFrenetFrameOn.deriv_frenet_middle`, `IsMovingFrenetFrameOn.deriv_frenet_last`.
  - Non-degenerate curve: `IsNonDegenerateCurveOn`.

## Formalization notes

No substantive discrepancies in Section 2 (apart from a minor index range slip $k_i\ (i=1,\dots,n)$
instead of $i=1,\dots,n-1$ in prose, where the Frenet matrix itself uses $k_1, \dots, k_{n-1}$, and
$\|X\| = \sqrt{\langle X, Y \rangle}$ for $\sqrt{\langle X, X \rangle}$). See `README.md`
(`## Formalization Notes`).
-/

@[expose] public section

open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_1207_1543

section EuclideanPreliminaries

/-- The standard Euclidean inner product on `EuclideanSpace ℝ (Fin n)` equals the coordinate
product sum $\sum_{i=0}^{n-1} X_i Y_i$. -/
theorem inner_euclidean_eq_sum {n : ℕ} (X Y : EuclideanSpace ℝ (Fin n)) :
    ⟪X, Y⟫ = ∑ i : Fin n, X i * Y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact mul_comm _ _

/-- The Euclidean norm on `EuclideanSpace ℝ (Fin n)` equals $\sqrt{\langle X, X \rangle}$. -/
theorem norm_euclidean_eq_sqrt_inner {n : ℕ} (X : EuclideanSpace ℝ (Fin n)) :
    ‖X‖ = Real.sqrt ⟪X, X⟫ := by
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg X)]

/-- A curve $\alpha : \mathbb{R} \to E^n$ is unit-speed on $I \subseteq \mathbb{R}$ if
$\langle \alpha'(s), \alpha'(s) \rangle = 1$ for every $s \in I$. -/
def IsUnitSpeedOn {n : ℕ} (α : ℝ → EuclideanSpace ℝ (Fin n)) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, ⟪deriv α s, deriv α s⟫ = 1

/-- Definitional unfolding of `IsUnitSpeedOn`. -/
lemma isUnitSpeedOn_def {n : ℕ} (α : ℝ → EuclideanSpace ℝ (Fin n)) (I : Set ℝ) :
    IsUnitSpeedOn α I ↔ ∀ s ∈ I, ⟪deriv α s, deriv α s⟫ = 1 :=
  Iff.rfl

/-- Unit speed $\langle \alpha'(s), \alpha'(s) \rangle = 1$ equates to $\|\alpha'(s)\| = 1$. -/
@[simp, grind =]
theorem isUnitSpeedOn_iff_norm_eq_one {n : ℕ} (α : ℝ → EuclideanSpace ℝ (Fin n))
    (I : Set ℝ) :
    IsUnitSpeedOn α I ↔ ∀ s ∈ I, ‖deriv α s‖ = 1 := by
  refine forall₂_congr fun s _ ↦ ?_
  rw [real_inner_self_eq_norm_sq, sq_eq_one_iff]
  constructor
  · intro h
    rcases h with h1 | hm1
    · exact h1
    · linarith [norm_nonneg (deriv α s)]
  · intro h
    exact Or.inl h

/-- The speed $\|\alpha'(s)\|$ of a unit-speed curve equals $1$ on $I$. -/
theorem IsUnitSpeedOn.norm_deriv_eq_one {n : ℕ} {α : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ}
    (h : IsUnitSpeedOn α I) {s : ℝ} (hs : s ∈ I) : ‖deriv α s‖ = 1 :=
  (isUnitSpeedOn_iff_norm_eq_one α I).mp h s hs

/-- A unit-speed curve has nonvanishing derivative $\alpha'(s) \neq 0$ at every $s \in I$. -/
theorem IsUnitSpeedOn.deriv_ne_zero {n : ℕ} {α : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ}
    (h : IsUnitSpeedOn α I) {s : ℝ} (hs : s ∈ I) : deriv α s ≠ 0 := by
  intro h0
  have hn := h.norm_deriv_eq_one hs
  rw [h0, norm_zero] at hn
  norm_num at hn

end EuclideanPreliminaries

section FrenetMatrix

/-- The $n \times n$ skew-symmetric tridiagonal Frenet–Serret matrix with superdiagonal entries
$k_0, \dots, k_{n-2}$ and subdiagonal entries $-k_0, \dots, -k_{n-2}$. -/
def frenetMatrix (n : ℕ) (k : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if j.val = i.val + 1 then k i.val
    else if i.val = j.val + 1 then -k j.val
    else 0

/-- Definitional unfolding of `frenetMatrix`. -/
lemma frenetMatrix_def (n : ℕ) (k : ℕ → ℝ) :
    frenetMatrix n k = Matrix.of fun i j : Fin n ↦
      if j.val = i.val + 1 then k i.val
      else if i.val = j.val + 1 then -k j.val
      else 0 :=
  rfl

/-- Superdiagonal entry $(i, i+1)$ of `frenetMatrix n k`. -/
@[simp, grind =]
lemma frenetMatrix_apply_succ_right (n : ℕ) (k : ℕ → ℝ) (i j : Fin n) (h : j.val = i.val + 1) :
    frenetMatrix n k i j = k i.val := by
  simp [frenetMatrix_def, h]

/-- Subdiagonal entry $(j+1, j)$ of `frenetMatrix n k`. -/
@[simp, grind =]
lemma frenetMatrix_apply_succ_left (n : ℕ) (k : ℕ → ℝ) (i j : Fin n) (h : i.val = j.val + 1) :
    frenetMatrix n k i j = -k j.val := by
  simp only [frenetMatrix_def, Matrix.of_apply]
  split_ifs with h1
  · omega
  · rfl

/-- Off-tridiagonal entries of `frenetMatrix n k` vanish. -/
@[simp]
lemma frenetMatrix_apply_of_ne (n : ℕ) (k : ℕ → ℝ) (i j : Fin n)
    (h1 : j.val ≠ i.val + 1) (h2 : i.val ≠ j.val + 1) :
    frenetMatrix n k i j = 0 := by
  simp [frenetMatrix_def, h1, h2]

/-- The Frenet–Serret matrix `frenetMatrix n k` is skew-symmetric: $F^\top = -F$. -/
@[simp]
theorem transpose_frenetMatrix (n : ℕ) (k : ℕ → ℝ) :
    (frenetMatrix n k)ᵀ = -frenetMatrix n k := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, frenetMatrix_def, Matrix.of_apply]
  split_ifs <;> first | omega | simp

/-- Row-$0$ action of `frenetMatrix n k` on a vector tuple $V : \mathrm{Fin}\ n \to E$ for
$n \ge 2$: $\sum_j F_{0, j} V_j = k_0 V_1$. -/
theorem frenetMatrix_action_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (h1 : 1 < n) (k : ℕ → ℝ) (V : Fin n → E) :
    ∑ j : Fin n, frenetMatrix n k ⟨0, by omega⟩ j • V j = k 0 • V ⟨1, h1⟩ := by
  rw [Finset.sum_eq_single ⟨1, h1⟩]
  · simp
  · intro j _ hj
    have hjv : j.val ≠ 1 := fun hv ↦ hj (Fin.ext hv)
    have h0 : frenetMatrix n k ⟨0, by omega⟩ j = 0 :=
      frenetMatrix_apply_of_ne n k ⟨0, by omega⟩ j (by dsimp; omega) (by dsimp; omega)
    rw [h0, zero_smul]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Interior row-$i$ action of `frenetMatrix n k` ($0 < i < n - 1$) on a vector tuple
$V : \mathrm{Fin}\ n \to E$: $\sum_j F_{i, j} V_j = -k_{i-1} V_{i-1} + k_i V_{i+1}$. -/
theorem frenetMatrix_action_middle {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (k : ℕ → ℝ) (V : Fin n → E) (i : Fin n) (hi0 : 0 < i.val) (hin : i.val + 1 < n) :
    ∑ j : Fin n, frenetMatrix n k i j • V j =
      (-k (i.val - 1)) • V ⟨i.val - 1, by omega⟩ + k i.val • V ⟨i.val + 1, hin⟩ := by
  let im : Fin n := ⟨i.val - 1, by omega⟩
  let ip : Fin n := ⟨i.val + 1, hin⟩
  have hne : im ≠ ip := by
    intro h
    have hv := congrArg Fin.val h
    simp only [im, ip] at hv
    omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ im),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ ip⟩)]
  have hrem : ∑ j ∈ (Finset.univ.erase im).erase ip, frenetMatrix n k i j • V j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hj
    have hj_ip : j.val ≠ i.val + 1 := fun hv ↦ hj.1 (Fin.ext hv)
    have hj_im : j.val ≠ i.val - 1 := fun hv ↦ hj.2.1 (Fin.ext hv)
    have h0 : frenetMatrix n k i j = 0 :=
      frenetMatrix_apply_of_ne n k i j hj_ip (by omega)
    rw [h0, zero_smul]
  have him : frenetMatrix n k i im = -k (i.val - 1) :=
    frenetMatrix_apply_succ_left n k i im (by simp only [im]; omega)
  have hip : frenetMatrix n k i ip = k i.val :=
    frenetMatrix_apply_succ_right n k i ip (by simp only [ip])
  rw [hrem, add_zero, him, hip]

/-- Final row-$(n-1)$ action of `frenetMatrix n k` ($n \ge 2$) on a vector tuple
$V : \mathrm{Fin}\ n \to E$: $\sum_j F_{n-1, j} V_j = -k_{n-2} V_{n-2}$. -/
theorem frenetMatrix_action_last {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (h2 : 2 ≤ n) (k : ℕ → ℝ) (V : Fin n → E) :
    ∑ j : Fin n, frenetMatrix n k ⟨n - 1, by omega⟩ j • V j =
      (-k (n - 2)) • V ⟨n - 2, by omega⟩ := by
  let il : Fin n := ⟨n - 1, by omega⟩
  let ip : Fin n := ⟨n - 2, by omega⟩
  change ∑ j : Fin n, frenetMatrix n k il j • V j = (-k (n - 2)) • V ip
  rw [Finset.sum_eq_single ip]
  · have hip : frenetMatrix n k il ip = -k (n - 2) :=
      frenetMatrix_apply_succ_left n k il ip (by simp only [il, ip]; omega)
    rw [hip]
  · intro j _ hj
    have hjv : j.val ≠ n - 2 := fun hv ↦ hj (Fin.ext hv)
    have h0 : frenetMatrix n k il j = 0 :=
      frenetMatrix_apply_of_ne n k il j (by simp only [il]; omega) (by simp only [il]; omega)
    rw [h0, zero_smul]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

end FrenetMatrix

section MovingFrenetFrame

/-- A moving Frenet frame $\{V_0, \dots, V_{n-1}\}$ with curvatures $k_0, \dots, k_{n-2}$ along a
unit-speed curve $\alpha : \mathbb{R} \to E^n$ on $I \subseteq \mathbb{R}$:
1. $\{V_0(s), \dots, V_{n-1}(s)\}$ is an orthonormal frame in $E^n$ at every $s \in I$;
2. $V_0(s) = \alpha'(s)$ when $n > 0$;
3. $V_i'(s) = \sum_{j=0}^{n-1} F_{i, j}(s) V_j(s)$ for every $i$ and $s \in I$;
4. $k_m(s) = 0$ for $m \ge n - 1$. -/
def IsMovingFrenetFrameOn {n : ℕ} (α : ℝ → EuclideanSpace ℝ (Fin n))
    (V : Fin n → ℝ → EuclideanSpace ℝ (Fin n)) (k : ℕ → ℝ → ℝ) (I : Set ℝ) : Prop :=
  (∀ s ∈ I, Orthonormal ℝ (fun i : Fin n ↦ V i s)) ∧
  (∀ (h0 : 0 < n), ∀ s ∈ I, V ⟨0, h0⟩ s = deriv α s) ∧
  (∀ (i : Fin n), ∀ s ∈ I,
    HasDerivAt (V i) (∑ j : Fin n, frenetMatrix n (fun m ↦ k m s) i j • V j s) s) ∧
  (∀ (m : ℕ), ∀ s ∈ I, n - 1 ≤ m → k m s = 0)

/-- Definitional unfolding of `IsMovingFrenetFrameOn`. -/
lemma isMovingFrenetFrameOn_def {n : ℕ} (α : ℝ → EuclideanSpace ℝ (Fin n))
    (V : Fin n → ℝ → EuclideanSpace ℝ (Fin n)) (k : ℕ → ℝ → ℝ) (I : Set ℝ) :
    IsMovingFrenetFrameOn α V k I ↔
      (∀ s ∈ I, Orthonormal ℝ (fun i : Fin n ↦ V i s)) ∧
      (∀ (h0 : 0 < n), ∀ s ∈ I, V ⟨0, h0⟩ s = deriv α s) ∧
      (∀ (i : Fin n), ∀ s ∈ I,
        HasDerivAt (V i) (∑ j : Fin n, frenetMatrix n (fun m ↦ k m s) i j • V j s) s) ∧
      (∀ (m : ℕ), ∀ s ∈ I, n - 1 ≤ m → k m s = 0) :=
  Iff.rfl

/-- A curve in $E^n$ ($n \ge 2$) with moving Frenet curvatures $k_m$ is non-degenerate on $I$ if
every curvature $k_m(s)$ ($0 \le m < n - 1$) is nonzero for all $s \in I$. -/
def IsNonDegenerateCurveOn (k : ℕ → ℝ → ℝ) (n : ℕ) (I : Set ℝ) : Prop :=
  ∀ (m : ℕ), m + 1 < n → ∀ s ∈ I, k m s ≠ 0

/-- Definitional unfolding of `IsNonDegenerateCurveOn`. -/
lemma isNonDegenerateCurveOn_def (k : ℕ → ℝ → ℝ) (n : ℕ) (I : Set ℝ) :
    IsNonDegenerateCurveOn k n I ↔ ∀ (m : ℕ), m + 1 < n → ∀ s ∈ I, k m s ≠ 0 :=
  Iff.rfl

namespace IsMovingFrenetFrameOn

variable {n : ℕ} {α : ℝ → EuclideanSpace ℝ (Fin n)}
  {V : Fin n → ℝ → EuclideanSpace ℝ (Fin n)} {k : ℕ → ℝ → ℝ} {I : Set ℝ}

/-- Orthonormality of the moving Frenet frame at any $s \in I$. -/
theorem orthonormal (hF : IsMovingFrenetFrameOn α V k I) {s : ℝ} (hs : s ∈ I) :
    Orthonormal ℝ (fun i : Fin n ↦ V i s) :=
  hF.1 s hs

/-- Each Frenet frame vector has unit norm $\|V_i(s)\| = 1$ for $s \in I$. -/
theorem norm_eq_one (hF : IsMovingFrenetFrameOn α V k I) (i : Fin n) {s : ℝ} (hs : s ∈ I) :
    ‖V i s‖ = 1 :=
  (hF.orthonormal hs).1 i

/-- Self inner product $\langle V_i(s), V_i(s) \rangle = 1$ for $s \in I$. -/
theorem inner_self (hF : IsMovingFrenetFrameOn α V k I) (i : Fin n) {s : ℝ} (hs : s ∈ I) :
    ⟪V i s, V i s⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hF.norm_eq_one i hs, one_pow]

/-- Distinct Frenet frame vectors are orthogonal: $\langle V_i(s), V_j(s) \rangle = 0$ for
$i \neq j$. -/
theorem inner_of_ne (hF : IsMovingFrenetFrameOn α V k I) {i j : Fin n} (hij : i ≠ j)
    {s : ℝ} (hs : s ∈ I) :
    ⟪V i s, V j s⟫ = 0 :=
  (hF.orthonormal hs).2 hij

/-- Kronecker-delta inner product formula $\langle V_i(s), V_j(s) \rangle = \delta_{ij}$. -/
theorem inner_eq_ite (hF : IsMovingFrenetFrameOn α V k I) (i j : Fin n) {s : ℝ} (hs : s ∈ I) :
    ⟪V i s, V j s⟫ = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij; exact hF.inner_self i hs
  · exact hF.inner_of_ne hij hs

/-- For $n > 0$, the first Frenet frame vector $V_0(s)$ equals $\alpha'(s)$ on $I$. -/
theorem frenet_zero_eq_deriv (hF : IsMovingFrenetFrameOn α V k I) (h0 : 0 < n)
    {s : ℝ} (hs : s ∈ I) :
    V ⟨0, h0⟩ s = deriv α s :=
  hF.2.1 h0 s hs

/-- For $n > 0$, a curve admitting a moving Frenet frame on $I$ is unit-speed on $I$. -/
theorem isUnitSpeedOn (hF : IsMovingFrenetFrameOn α V k I) (h0 : 0 < n) :
    IsUnitSpeedOn α I := by
  intro s hs
  rw [← hF.frenet_zero_eq_deriv h0 hs]
  exact hF.inner_self ⟨0, h0⟩ hs

/-- `HasDerivAt` matrix Frenet–Serret equation for $V_i$ at $s \in I$. -/
theorem hasDerivAt_frenet (hF : IsMovingFrenetFrameOn α V k I) (i : Fin n)
    {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (V i) (∑ j : Fin n, frenetMatrix n (fun m ↦ k m s) i j • V j s) s :=
  hF.2.2.1 i s hs

/-- `deriv` matrix Frenet–Serret equation for $V_i$ at $s \in I$. -/
theorem deriv_frenet (hF : IsMovingFrenetFrameOn α V k I) (i : Fin n)
    {s : ℝ} (hs : s ∈ I) :
    deriv (V i) s = ∑ j : Fin n, frenetMatrix n (fun m ↦ k m s) i j • V j s :=
  (hF.hasDerivAt_frenet i hs).deriv

/-- First Frenet–Serret equation ($n \ge 2$): $V_0'(s) = k_0(s) V_1(s)$. -/
theorem deriv_frenet_zero (hF : IsMovingFrenetFrameOn α V k I) (h1 : 1 < n)
    {s : ℝ} (hs : s ∈ I) :
    deriv (V ⟨0, by omega⟩) s = k 0 s • V ⟨1, h1⟩ s := by
  rw [hF.deriv_frenet ⟨0, by omega⟩ hs, frenetMatrix_action_zero h1]

/-- Interior Frenet–Serret equation ($0 < i < n - 1$):
$V_i'(s) = -k_{i-1}(s) V_{i-1}(s) + k_i(s) V_{i+1}(s)$. -/
theorem deriv_frenet_middle (hF : IsMovingFrenetFrameOn α V k I) (i : Fin n)
    (hi0 : 0 < i.val) (hin : i.val + 1 < n) {s : ℝ} (hs : s ∈ I) :
    deriv (V i) s =
      (-k (i.val - 1) s) • V ⟨i.val - 1, by omega⟩ s + k i.val s • V ⟨i.val + 1, hin⟩ s := by
  rw [hF.deriv_frenet i hs, frenetMatrix_action_middle _ _ i hi0 hin]

/-- Final Frenet–Serret equation ($n \ge 2$): $V_{n-1}'(s) = -k_{n-2}(s) V_{n-2}(s)$. -/
theorem deriv_frenet_last (hF : IsMovingFrenetFrameOn α V k I) (h2 : 2 ≤ n)
    {s : ℝ} (hs : s ∈ I) :
    deriv (V ⟨n - 1, by omega⟩) s = (-k (n - 2) s) • V ⟨n - 2, by omega⟩ s := by
  rw [hF.deriv_frenet ⟨n - 1, by omega⟩ hs, frenetMatrix_action_last h2]

/-- Expansion of any vector $x \in E^n$ in the moving Frenet frame at $s \in I$:
$x = \sum_{i=0}^{n-1} \langle V_i(s), x \rangle V_i(s)$. -/
theorem eq_sum_inner_smul (hF : IsMovingFrenetFrameOn α V k I)
    {s : ℝ} (hs : s ∈ I) (x : EuclideanSpace ℝ (Fin n)) :
    x = ∑ i : Fin n, ⟪V i s, x⟫ • V i s := by
  by_cases hn0 : n = 0
  · subst hn0; ext i; exact Fin.elim0 i
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
    let b := basisOfOrthonormalOfCardEqFinrank (hF.orthonormal hs) (by simp)
    have hrepr : x = ∑ i : Fin n, b.repr x i • V i s := by
      have h := b.sum_repr x
      simpa only [b, coe_basisOfOrthonormalOfCardEqFinrank] using h.symm
    refine hrepr.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    congr 1
    conv_rhs => rw [hrepr]
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [real_inner_smul_right, hF.inner_self j hs, mul_one]
    · intro i _ hij
      rw [real_inner_smul_right, hF.inner_of_ne hij.symm hs, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

end IsMovingFrenetFrameOn

end MovingFrenetFrame

end Papers.arxiv_1207_1543
