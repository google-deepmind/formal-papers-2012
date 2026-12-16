/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import PaperLib.Geometry.Euclidean.DescartesCircle.Basic
public import Papers.arxiv_1205_4416.HyperbolicSpace

/-!
# Preliminaries I: The Descartes Form, Apollonian Group, and Unipotent Subgroups

Formalizes Section 2.1–2.2 of Bourgain–Kontorovich (`arXiv:1205.4416v2`):
- The Descartes quadratic form `descartesForm` (and its connection to
  `EuclideanGeometry.descartesQuadForm`),
- The four Apollonian reflections `S₁, S₂, S₃, S₄`, the Apollonian group `apollonianGroup`,
  and its orientation-preserving index-two subgroup `apollonianSO` (`Γ`),
- Unipotent elements `C₁ = S₄ S₃`, `C₂ = S₂ S₃`, the conjugation matrix `J`,
  and the spin homomorphism `spinHom : SL₂(ℝ) → SL₄(ℝ)`,
- Sarnak's shifted binary quadratic form lemma (`lemma_2_1`).
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix

/-- The Descartes quadratic form $F(a,b,c,d) = 2(a^2+b^2+c^2+d^2) - (a+b+c+d)^2$
over $\mathbb{Z}$. -/
@[expose] def descartesForm (v : Fin 4 → ℤ) : ℤ :=
  2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) - (v 0 + v 1 + v 2 + v 3) ^ 2

/-- The Descartes quadratic form over $\mathbb{R}$, equal to `2 * descartesQuadForm 2`. -/
@[expose] def descartesFormR (v : Fin 4 → ℝ) : ℝ :=
  2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) - (v 0 + v 1 + v 2 + v 3) ^ 2

theorem descartesFormR_eq_paperLib (v : Fin 4 → ℝ) :
    descartesFormR v = 2 * EuclideanGeometry.descartesQuadForm 2 v := by
  dsimp only [descartesFormR, EuclideanGeometry.descartesQuadForm]
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  ring

/-- First Apollonian reflection $S_1$. -/
@[expose] def S1 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, 2, 2, 2;
      0, 1, 0, 0;
      0, 0, 1, 0;
      0, 0, 0, 1]

/-- Second Apollonian reflection $S_2$. -/
@[expose] def S2 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0;
     2, -1, 2, 2;
     0, 0, 1, 0;
     0, 0, 0, 1]

/-- Third Apollonian reflection $S_3$. -/
@[expose] def S3 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     2, 2, -1, 2;
     0, 0, 0, 1]

/-- Fourth Apollonian reflection $S_4$. -/
@[expose] def S4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     2, 2, 2, -1]

theorem S1_sq : S1 * S1 = 1 := by decide
theorem S2_sq : S2 * S2 = 1 := by decide
theorem S3_sq : S3 * S3 = 1 := by decide
theorem S4_sq : S4 * S4 = 1 := by decide

theorem S1_det : S1.det = -1 := by decide
theorem S2_det : S2.det = -1 := by decide
theorem S3_det : S3.det = -1 := by decide
theorem S4_det : S4.det = -1 := by decide

private lemma mulVec_S1 (v : Fin 4 → ℤ) :
    (S1 *ᵥ v) 0 = -v 0 + 2 * (v 1 + v 2 + v 3) ∧
    (S1 *ᵥ v) 1 = v 1 ∧ (S1 *ᵥ v) 2 = v 2 ∧ (S1 *ᵥ v) 3 = v 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [S1, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

private lemma mulVec_S2 (v : Fin 4 → ℤ) :
    (S2 *ᵥ v) 0 = v 0 ∧
    (S2 *ᵥ v) 1 = -v 1 + 2 * (v 0 + v 2 + v 3) ∧
    (S2 *ᵥ v) 2 = v 2 ∧ (S2 *ᵥ v) 3 = v 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [S2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

private lemma mulVec_S3 (v : Fin 4 → ℤ) :
    (S3 *ᵥ v) 0 = v 0 ∧ (S3 *ᵥ v) 1 = v 1 ∧
    (S3 *ᵥ v) 2 = -v 2 + 2 * (v 0 + v 1 + v 3) ∧
    (S3 *ᵥ v) 3 = v 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [S3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

private lemma mulVec_S4 (v : Fin 4 → ℤ) :
    (S4 *ᵥ v) 0 = v 0 ∧ (S4 *ᵥ v) 1 = v 1 ∧ (S4 *ᵥ v) 2 = v 2 ∧
    (S4 *ᵥ v) 3 = -v 3 + 2 * (v 0 + v 1 + v 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

theorem S1_preserves_descartesForm (v : Fin 4 → ℤ) :
    descartesForm (S1 *ᵥ v) = descartesForm v := by
  rcases mulVec_S1 v with ⟨h0, h1, h2, h3⟩
  simp only [descartesForm, h0, h1, h2, h3]; ring

theorem S2_preserves_descartesForm (v : Fin 4 → ℤ) :
    descartesForm (S2 *ᵥ v) = descartesForm v := by
  rcases mulVec_S2 v with ⟨h0, h1, h2, h3⟩
  simp only [descartesForm, h0, h1, h2, h3]; ring

theorem S3_preserves_descartesForm (v : Fin 4 → ℤ) :
    descartesForm (S3 *ᵥ v) = descartesForm v := by
  rcases mulVec_S3 v with ⟨h0, h1, h2, h3⟩
  simp only [descartesForm, h0, h1, h2, h3]; ring

theorem S4_preserves_descartesForm (v : Fin 4 → ℤ) :
    descartesForm (S4 *ᵥ v) = descartesForm v := by
  rcases mulVec_S4 v with ⟨h0, h1, h2, h3⟩
  simp only [descartesForm, h0, h1, h2, h3]; ring

/-- Predicate that an integer $4\times 4$ matrix belongs to $\mathrm{O}_F(\mathbb{Z})$:
it is invertible over $\mathbb{Z}$ and preserves `descartesForm`. -/
@[expose] def PreservesDescartes (M : Matrix (Fin 4) (Fin 4) ℤ) : Prop :=
  (M.det = 1 ∨ M.det = -1) ∧ ∀ v : Fin 4 → ℤ, descartesForm (M *ᵥ v) = descartesForm v

/-- The $4\times 4$ integer matrices preserving `descartesForm` as a `Submonoid` of
`Matrix (Fin 4) (Fin 4) ℤ`. -/
@[expose] def apollonianMonoid : Submonoid (Matrix (Fin 4) (Fin 4) ℤ) :=
  Submonoid.closure {S1, S2, S3, S4}

/-- The orientation-preserving Apollonian subgroup
$\Gamma = \langle S_1 S_2, S_2 S_3, S_3 S_4 \rangle$. -/
@[expose] def apollonianSOMonoid : Submonoid (Matrix (Fin 4) (Fin 4) ℤ) :=
  Submonoid.closure {S1 * S2, S2 * S3, S3 * S4, S2 * S1, S3 * S2, S4 * S3}

theorem apollonianSOMonoid_le_apollonianMonoid :
    apollonianSOMonoid ≤ apollonianMonoid := by
  rw [apollonianSOMonoid, Submonoid.closure_le]
  intro M hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Submonoid.mul_mem _ (Submonoid.subset_closure (by simp))
      (Submonoid.subset_closure (by simp))
  · exact Submonoid.mul_mem _ (Submonoid.subset_closure (by simp))
      (Submonoid.subset_closure (by simp))
  · exact Submonoid.mul_mem _ (Submonoid.subset_closure (by simp))
      (Submonoid.subset_closure (by simp))
  · exact Submonoid.mul_mem _ (Submonoid.subset_closure (by simp))
      (Submonoid.subset_closure (by simp))
  · exact Submonoid.mul_mem _ (Submonoid.subset_closure (by simp))
      (Submonoid.subset_closure (by simp))
  · exact Submonoid.mul_mem _ (Submonoid.subset_closure (by simp))
      (Submonoid.subset_closure (by simp))

theorem apollonianMonoid_preserves {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hM : M ∈ apollonianMonoid) : PreservesDescartes M := by
  induction hM using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨Or.inr S1_det, S1_preserves_descartesForm⟩
    · exact ⟨Or.inr S2_det, S2_preserves_descartesForm⟩
    · exact ⟨Or.inr S3_det, S3_preserves_descartesForm⟩
    · exact ⟨Or.inr S4_det, S4_preserves_descartesForm⟩
  | one =>
    exact ⟨Or.inl Matrix.det_one, fun v ↦ by simp⟩
  | mul x y _ _ ihx ihy =>
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [Matrix.det_mul]
      rcases ihx.left with hx | hx <;> rcases ihy.left with hy | hy <;> simp [hx, hy]
    · rw [← Matrix.mulVec_mulVec, ihx.right, ihy.right]

theorem apollonianSOMonoid_det_one {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hM : M ∈ apollonianSOMonoid) : M.det = 1 := by
  induction hM using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Matrix.det_mul, S1_det, S2_det, S3_det, S4_det]
  | one => exact Matrix.det_one
  | mul x y _ _ ihx ihy => rw [Matrix.det_mul, ihx, ihy, mul_one]

/-- The set of curvatures $\mathcal{B}_{\mathcal{G}}$ of a gasket with root quadruple $v_0$. -/
@[expose] def gasketCurvatures (v₀ : Fin 4 → ℤ) : Set ℤ :=
  { b : ℤ | ∃ g ∈ apollonianMonoid, ∃ i : Fin 4, (g *ᵥ v₀) i = b }

/-- Unipotent element $C_1 := S_4 S_3 \in \Gamma$. -/
@[expose] def C1 : Matrix (Fin 4) (Fin 4) ℤ := S4 * S3

/-- Unipotent element $C_2 := S_2 S_3 \in \Gamma$. -/
@[expose] def C2 : Matrix (Fin 4) (Fin 4) ℤ := S2 * S3

theorem C1_mem_apollonianSO : C1 ∈ apollonianSOMonoid :=
  Submonoid.subset_closure (by simp [C1])

theorem C2_mem_apollonianSO : C2 ∈ apollonianSOMonoid :=
  Submonoid.subset_closure (by simp [C2])

/-- Conjugation matrix $J$ over $\mathbb{R}$ diagonalizing the unipotent action. -/
@[expose] def JMat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ 1, 0,  0, 0;
     -1, 1,  0, 0;
     -1, 1, -2, 1;
     -1, 0,  0, 1]

/-- Inverse of `JMat` over $\mathbb{R}$. -/
@[expose] noncomputable def JMatInv : Matrix (Fin 4) (Fin 4) ℝ :=
  !![  1,   0,    0,   0;
       1,   1,    0,   0;
     1/2, 1/2, -1/2, 1/2;
       1,   0,    0,   1]

theorem JMat_mul_inv : JMat * JMatInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [JMat, JMatInv, Matrix.mul_apply, Fin.sum_univ_four]; norm_num

theorem JMatInv_mul : JMatInv * JMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [JMat, JMatInv, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- The spin map $\rho : \mathrm{M}_2(\mathbb{R}) \to \mathrm{M}_4(\mathbb{R})$
from (2.9) of Bourgain–Kontorovich (restricting to an anti-homomorphism
$\mathrm{SL}_2(\mathbb{R}) \to \mathrm{SL}_4(\mathbb{R})$, see `spinHom_mul`). -/
@[expose] def spinHom (g : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, g 0 0 ^ 2, 2 * g 0 0 * g 1 0, g 1 0 ^ 2;
     0, g 0 0 * g 0 1, g 0 0 * g 1 1 + g 0 1 * g 1 0, g 1 0 * g 1 1;
     0, g 0 1 ^ 2, 2 * g 0 1 * g 1 1, g 1 1 ^ 2]

/-- Generator $T_1 = \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}$ of $\Gamma(2)$. -/
@[expose] def T1 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 1]

/-- Generator $T_2 = \begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix}$ of $\Gamma(2)$. -/
@[expose] def T2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 2, 1]

theorem spinHom_T1 :
    JMat * spinHom T1 * JMatInv = C1.map (Int.cast : ℤ → ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [JMat, spinHom, T1, JMatInv, C1, S4, S3, Matrix.mul_apply, Fin.sum_univ_four] <;>
    norm_num

theorem spinHom_T2 :
    JMat * spinHom T2 * JMatInv = C2.map (Int.cast : ℤ → ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [JMat, spinHom, T2, JMatInv, C2, S2, S3, Matrix.mul_apply, Fin.sum_univ_four] <;>
    norm_num

theorem spinHom_mul (g h : Matrix (Fin 2) (Fin 2) ℝ) :
    spinHom (g * h) = spinHom h * spinHom g := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinHom, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four] <;> ring

/-- Explicit integer matrix $\xi_{x,y}$ from (2.11) corresponding to a matrix
$\begin{pmatrix} * & 2x \\ * & y \end{pmatrix} \in \Gamma(2)$ with $\gcd(2x, y) = 1$,
having fourth row $(4x^2+2xy+y^2-1,\; 4x^2+2xy,\; -2xy,\; 2xy+y^2)$. -/
@[expose] def xiMat (a c x y : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0;
     a^2 + a*c + c^2 - 1, a^2 + a*c, -a*c, a*c + c^2;
     a^2 + a*c + c^2 - 4*a*x - a*y - 2*c*x - 2*c*y + 4*x^2 + 2*x*y + y^2 - 1,
       a^2 + a*c - 4*a*x - a*y - 2*c*x + 4*x^2 + 2*x*y,
       -a*c + a*y + 2*c*x - 2*x*y,
       a*c + c^2 - a*y - 2*c*x - 2*c*y + 2*x*y + y^2;
     4*x^2 + 2*x*y + y^2 - 1, 4*x^2 + 2*x*y, -2*x*y, 2*x*y + y^2]

theorem xiMat_eq_conj_spin (a c x y : ℤ) :
    (xiMat a c x y).map (Int.cast : ℤ → ℝ) =
      JMat * spinHom !![(a : ℝ), (2 * x : ℝ); (c : ℝ), (y : ℝ)] * JMatInv := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [xiMat, JMat, spinHom, JMatInv, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma descartesFormR_JMat_mulVec (w : Fin 4 → ℝ) :
    descartesFormR (JMat *ᵥ w) = 4 * (w 0 ^ 2 + w 2 ^ 2 - w 1 * w 3) := by
  dsimp only [descartesFormR, JMat, Matrix.mulVec, dotProduct]
  simp_rw [Fin.sum_univ_four, Matrix.of_apply]
  norm_num
  ring

private lemma spinHom_preserves_cone (g : Matrix (Fin 2) (Fin 2) ℝ) (hg : g.det = 1)
    (w : Fin 4 → ℝ) :
    ((spinHom g *ᵥ w) 0) ^ 2 + ((spinHom g *ᵥ w) 2) ^ 2 -
        (spinHom g *ᵥ w) 1 * (spinHom g *ᵥ w) 3 =
      w 0 ^ 2 + w 2 ^ 2 - w 1 * w 3 := by
  have hg' : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hg
  simp only [spinHom, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.of_apply]
  calc (1 * w 0 + 0 * w 1 + 0 * w 2 + 0 * w 3) ^ 2 +
        (0 * w 0 + g 0 0 * g 0 1 * w 1 + (g 0 0 * g 1 1 + g 0 1 * g 1 0) * w 2 +
          g 1 0 * g 1 1 * w 3) ^ 2 -
        (0 * w 0 + g 0 0 ^ 2 * w 1 + 2 * g 0 0 * g 1 0 * w 2 + g 1 0 ^ 2 * w 3) *
        (0 * w 0 + g 0 1 ^ 2 * w 1 + 2 * g 0 1 * g 1 1 * w 2 + g 1 1 ^ 2 * w 3)
      = w 0 ^ 2 + (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 * (w 2 ^ 2 - w 1 * w 3) := by ring
    _ = w 0 ^ 2 + w 2 ^ 2 - w 1 * w 3 := by rw [hg', one_pow, one_mul]; ring

theorem xiMat_preserves_descartesForm (a c x y : ℤ) (hdet : a * y - 2 * x * c = 1)
    (v : Fin 4 → ℤ) :
    descartesForm (xiMat a c x y *ᵥ v) = descartesForm v := by
  have hreal : descartesFormR (((xiMat a c x y).map (Int.cast : ℤ → ℝ)) *ᵥ
      (fun i ↦ (v i : ℝ))) = descartesFormR (fun i ↦ (v i : ℝ)) := by
    rw [xiMat_eq_conj_spin]
    let g : Matrix (Fin 2) (Fin 2) ℝ := !![(a : ℝ), (2 * x : ℝ); (c : ℝ), (y : ℝ)]
    have hg : g.det = 1 := by
      simp only [g, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact_mod_cast hdet
    have hmul : (JMat * spinHom g * JMatInv) *ᵥ (fun i ↦ (v i : ℝ)) =
        JMat *ᵥ (spinHom g *ᵥ (JMatInv *ᵥ (fun i ↦ (v i : ℝ)))) := by
      simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    have hJJ : JMat *ᵥ (JMatInv *ᵥ fun i ↦ (v i : ℝ)) = fun i ↦ (v i : ℝ) := by
      rw [Matrix.mulVec_mulVec, JMat_mul_inv, Matrix.one_mulVec]
    rw [hmul, descartesFormR_JMat_mulVec, spinHom_preserves_cone g hg,
      ← descartesFormR_JMat_mulVec, hJJ]
  have hcast : ((descartesForm (xiMat a c x y *ᵥ v) : ℤ) : ℝ) = ((descartesForm v : ℤ) : ℝ) := by
    simpa [descartesForm, descartesFormR, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using hreal
  exact_mod_cast hcast

/-- The vector $w_{x,y} = \xi_{x,y}^t e_4 = (4x^2+2xy+y^2-1,\; 4x^2+2xy,\; -2xy,\; 2xy+y^2)^t$. -/
@[expose] def wVec (x y : ℤ) : Fin 4 → ℤ :=
  ![4 * x ^ 2 + 2 * x * y + y ^ 2 - 1, 4 * x ^ 2 + 2 * x * y, -2 * x * y, 2 * x * y + y ^ 2]

/-- Coefficients $(A_v, B_v, C_v)$ of the binary quadratic form associated to a quadruple
$v = (a, b, c, d)^t$ in Lemma 2.1. -/
@[expose] def quadFormCoeffA (v : Fin 4 → ℤ) : ℤ := v 0 + v 1

/-- Linear coefficient $B_v = (v_0 + v_1 - v_2 + v_3)/2$ of the binary quadratic form
associated to $v$ in Lemma 2.1. -/
@[expose] def quadFormCoeffB (v : Fin 4 → ℤ) : ℤ := (v 0 + v 1 - v 2 + v 3) / 2

/-- Constant-quadrant coefficient $C_v = v_0 + v_3$ of the binary quadratic form
associated to $v$ in Lemma 2.1. -/
@[expose] def quadFormCoeffC (v : Fin 4 → ℤ) : ℤ := v 0 + v 3

/-- Parity integrality: if $F(v) = 0$, then $v_0 + v_1 - v_2 + v_3$ is even, so
`quadFormCoeffB v` is exact (without integer division truncation). -/
theorem two_dvd_of_descartesForm_eq_zero {v : Fin 4 → ℤ} (hv : descartesForm v = 0) :
    2 ∣ (v 0 + v 1 - v 2 + v 3) := by
  have hsq : (v 0 + v 1 + v 2 + v 3) ^ 2 = 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
    simp only [descartesForm] at hv; omega
  have hmod := Int.emod_two_eq_zero_or_one (v 0 + v 1 + v 2 + v 3)
  have hdvd : 2 ∣ (v 0 + v 1 + v 2 + v 3) := by
    rcases hmod with h0 | h1
    · exact Int.dvd_of_emod_eq_zero h0
    · exfalso
      have : ((v 0 + v 1 + v 2 + v 3) ^ 2) % 2 = 1 := by
        rw [sq, Int.mul_emod, h1]; norm_num
      omega
  have heq : v 0 + v 1 - v 2 + v 3 = (v 0 + v 1 + v 2 + v 3) - 2 * v 2 := by ring
  rw [heq]
  exact dvd_sub hdvd ⟨v 2, by ring⟩

/-- **Lemma 2.1 (Sarnak / Bourgain–Kontorovich)**:
For any quadruple $v$ with $F(v) = 0$ and any $a, c, x, y \in \mathbb{Z}$,
the fourth coordinate of $\xi_{x,y} v$ equals $\langle w_{x,y}, v \rangle
= 4 A_v x^2 + 4 B_v x y + C_v y^2 - v_0$. -/
theorem lemma_2_1 (a c x y : ℤ) {v : Fin 4 → ℤ} (hv : descartesForm v = 0) :
    (xiMat a c x y *ᵥ v) 3 = dotProduct (wVec x y) v ∧
    dotProduct (wVec x y) v =
      4 * quadFormCoeffA v * x ^ 2 + 4 * quadFormCoeffB v * x * y +
        quadFormCoeffC v * y ^ 2 - v 0 := by
  have h2 : 2 * quadFormCoeffB v = v 0 + v 1 - v 2 + v 3 :=
    Int.mul_ediv_cancel' (two_dvd_of_descartesForm_eq_zero hv)
  refine ⟨?_, ?_⟩
  · simp [xiMat, wVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · simp only [wVec, dotProduct, Fin.sum_univ_four, quadFormCoeffA, quadFormCoeffC]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    have h4B : 4 * quadFormCoeffB v = 2 * (v 0 + v 1 - v 2 + v 3) := by linarith
    calc (4 * x ^ 2 + 2 * x * y + y ^ 2 - 1) * v 0 + (4 * x ^ 2 + 2 * x * y) * v 1 +
          -2 * x * y * v 2 + (2 * x * y + y ^ 2) * v 3
        = 4 * (v 0 + v 1) * x ^ 2 + 2 * (v 0 + v 1 - v 2 + v 3) * x * y +
            (v 0 + v 3) * y ^ 2 - v 0 := by ring
      _ = 4 * (v 0 + v 1) * x ^ 2 + 4 * quadFormCoeffB v * x * y +
            (v 0 + v 3) * y ^ 2 - v 0 := by rw [h4B]

theorem xiMat_mul_C1 (a c x y : ℤ) :
    xiMat (a + 2 * c) c (x + y) y = xiMat a c x y * C1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [xiMat, C1, S4, S3, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem xiMat_mul_C1_inv (a c x y : ℤ) :
    xiMat (a - 2 * c) c (x - y) y = xiMat a c x y * (S3 * S4) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [xiMat, S3, S4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem xiMat_mul_C2 (a c x y : ℤ) :
    xiMat a (c + 2 * a) x (y + 4 * x) = xiMat a c x y * C2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [xiMat, C2, S2, S3, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem xiMat_mul_C2_inv (a c x y : ℤ) :
    xiMat a (c - 2 * a) x (y - 4 * x) = xiMat a c x y * (S3 * S2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [xiMat, S3, S2, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma xiMat_one_zero_zero_one : xiMat 1 0 0 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xiMat]

private lemma xiMat_neg_one_zero_zero_neg_one : xiMat (-1) 0 0 (-1) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xiMat]

private lemma gcd_two_mul_add_right (x y k : ℤ) :
    Int.gcd (2 * (x + k * y)) y = Int.gcd (2 * x) y := by
  have heq : (2 * (x + k * y) : ℤ) = 2 * x + (2 * k) * y := by ring
  rw [heq, Int.gcd_add_mul_right_left]

private lemma gcd_two_mul_add_left (x y k : ℤ) :
    Int.gcd (2 * x) (y + k * (2 * x)) = Int.gcd (2 * x) y := by
  rw [Int.gcd_comm, Int.gcd_add_mul_right_left, Int.gcd_comm]

private lemma natAbs_sub_four_lt {x y : ℤ} (hsign : 0 ≤ x * y) (hlt : 2 * x.natAbs < y.natAbs)
    (hx : x ≠ 0) : (y - 4 * x).natAbs < y.natAbs := by
  zify at hlt ⊢
  rw [abs_lt]
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0 <;> rcases lt_trichotomy y 0 with hy0 | rfl | hy0
  · simp only [abs_of_neg hx0, abs_of_neg hy0] at hlt ⊢; constructor <;> omega
  · simp only [abs_zero] at hlt; have := abs_nonneg x; omega
  · have : x * y < 0 := mul_neg_of_neg_of_pos hx0 hy0; omega
  · exact absurd rfl hx
  · exact absurd rfl hx
  · exact absurd rfl hx
  · have : x * y < 0 := mul_neg_of_pos_of_neg hx0 hy0; omega
  · simp only [abs_zero] at hlt; have := abs_nonneg x; omega
  · simp only [abs_of_pos hx0, abs_of_pos hy0] at hlt ⊢; constructor <;> omega

private lemma natAbs_sub_lt {x y : ℤ} (hsign : 0 ≤ x * y) (hgt : y.natAbs < 2 * x.natAbs)
    (hy : y ≠ 0) : (x - y).natAbs < x.natAbs := by
  zify at hgt ⊢
  rw [abs_lt]
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0 <;> rcases lt_trichotomy y 0 with hy0 | rfl | hy0
  · simp only [abs_of_neg hx0, abs_of_neg hy0] at hgt ⊢; constructor <;> omega
  · exact absurd rfl hy
  · have : x * y < 0 := mul_neg_of_neg_of_pos hx0 hy0; omega
  · simp only [abs_zero] at hgt; have := abs_nonneg y; omega
  · exact absurd rfl hy
  · simp only [abs_zero] at hgt; have := abs_nonneg y; omega
  · have : x * y < 0 := mul_neg_of_pos_of_neg hx0 hy0; omega
  · exact absurd rfl hy
  · simp only [abs_of_pos hx0, abs_of_pos hy0] at hgt ⊢; constructor <;> omega

theorem xiMat_exists_mem_apollonianSO (x y : ℤ) (hcop : Int.gcd (2 * x) y = 1) :
    ∃ a c : ℤ, a * y - 2 * x * c = 1 ∧ xiMat a c x y ∈ apollonianSOMonoid := by
  suffices h : ∀ n : ℕ, ∀ x y : ℤ, x.natAbs + y.natAbs ≤ n →
      Int.gcd (2 * x) y = 1 →
      ∃ a c : ℤ, a * y - 2 * x * c = 1 ∧ xiMat a c x y ∈ apollonianSOMonoid from
    h (x.natAbs + y.natAbs) x y le_rfl hcop
  intro n
  induction n with
  | zero =>
    intro x y hle hgcd
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    subst hx0; subst hy0
    simp at hgcd
  | succ n ih =>
    intro x y hle hgcd
    by_cases hx0 : x = 0
    · subst hx0
      simp only [mul_zero, Int.gcd_zero_left] at hgcd
      rcases Int.natAbs_eq_iff.mp hgcd with h1 | h1 <;> rw [h1]
      · exact ⟨1, 0, by norm_num,
          by norm_num; rw [xiMat_one_zero_zero_one]; exact apollonianSOMonoid.one_mem⟩
      · exact ⟨-1, 0, by norm_num,
          by norm_num; rw [xiMat_neg_one_zero_zero_neg_one]; exact apollonianSOMonoid.one_mem⟩
    · have hy0 : y ≠ 0 := by
        intro hy0
        subst hy0
        simp only [Int.gcd_zero_right] at hgcd
        omega
      have hne : 2 * x.natAbs ≠ y.natAbs := by
        intro heq
        have hdvd : (2 : ℤ) ∣ y := Int.ofNat_dvd_left.mpr ⟨x.natAbs, heq.symm⟩
        have h2 : 2 ∣ Int.gcd (2 * x) y :=
          Nat.dvd_gcd (Int.ofNat_dvd_left.mp ⟨x, rfl⟩) (Int.ofNat_dvd_left.mp hdvd)
        omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · by_cases hsign : 0 ≤ x * y
        · have hlt' := natAbs_sub_four_lt hsign hlt hx0
          have hdec : x.natAbs + (y - 4 * x).natAbs ≤ n := by omega
          have hgcd' : Int.gcd (2 * x) (y - 4 * x) = 1 := by
            have := gcd_two_mul_add_left x y (-2)
            rw [show y + (-2) * (2 * x) = y - 4 * x by ring] at this
            exact this.trans hgcd
          rcases ih x (y - 4 * x) hdec hgcd' with ⟨a, c, hdet, hmem⟩
          refine ⟨a, c + 2 * a, by linarith, ?_⟩
          have heq : xiMat a (c + 2 * a) x y = xiMat a c x (y - 4 * x) * C2 := by
            simpa [sub_add_cancel] using xiMat_mul_C2 a c x (y - 4 * x)
          rw [heq]
          exact apollonianSOMonoid.mul_mem hmem C2_mem_apollonianSO
        · have hsign' : 0 ≤ (-x) * y := by linarith
          have hlt' : (y + 4 * x).natAbs < y.natAbs := by
            simpa [sub_eq_add_neg, mul_neg, neg_neg] using
              natAbs_sub_four_lt hsign' (by simpa using hlt) (neg_ne_zero.mpr hx0)
          have hdec : x.natAbs + (y + 4 * x).natAbs ≤ n := by omega
          have hgcd' : Int.gcd (2 * x) (y + 4 * x) = 1 := by
            have := gcd_two_mul_add_left x y 2
            rw [show y + 2 * (2 * x) = y + 4 * x by ring] at this
            exact this.trans hgcd
          rcases ih x (y + 4 * x) hdec hgcd' with ⟨a, c, hdet, hmem⟩
          refine ⟨a, c - 2 * a, by linarith, ?_⟩
          have heq : xiMat a (c - 2 * a) x y = xiMat a c x (y + 4 * x) * (S3 * S2) := by
            simpa [add_sub_cancel_right] using xiMat_mul_C2_inv a c x (y + 4 * x)
          rw [heq]
          exact apollonianSOMonoid.mul_mem hmem (Submonoid.subset_closure (by simp))
      · by_cases hsign : 0 ≤ x * y
        · have hgt' := natAbs_sub_lt hsign hgt hy0
          have hdec : (x - y).natAbs + y.natAbs ≤ n := by omega
          have hgcd' : Int.gcd (2 * (x - y)) y = 1 := by
            have := gcd_two_mul_add_right x y (-1)
            rw [show x + (-1) * y = x - y by ring] at this
            exact this.trans hgcd
          rcases ih (x - y) y hdec hgcd' with ⟨a, c, hdet, hmem⟩
          refine ⟨a + 2 * c, c, by linarith, ?_⟩
          have heq : xiMat (a + 2 * c) c x y = xiMat a c (x - y) y * C1 := by
            simpa [sub_add_cancel] using xiMat_mul_C1 a c (x - y) y
          rw [heq]
          exact apollonianSOMonoid.mul_mem hmem C1_mem_apollonianSO
        · have hsign' : 0 ≤ x * (-y) := by linarith
          have hgt' : (x + y).natAbs < x.natAbs := by
            simpa [sub_neg_eq_add] using
              natAbs_sub_lt hsign' (by simpa using hgt) (neg_ne_zero.mpr hy0)
          have hdec : (x + y).natAbs + y.natAbs ≤ n := by omega
          have hgcd' : Int.gcd (2 * (x + y)) y = 1 := by
            have := gcd_two_mul_add_right x y 1
            rw [show x + 1 * y = x + y by ring] at this
            exact this.trans hgcd
          rcases ih (x + y) y hdec hgcd' with ⟨a, c, hdet, hmem⟩
          refine ⟨a - 2 * c, c, by linarith, ?_⟩
          have heq : xiMat (a - 2 * c) c x y = xiMat a c (x + y) y * (S3 * S4) := by
            simpa [add_sub_cancel_right] using xiMat_mul_C1_inv a c (x + y) y
          rw [heq]
          exact apollonianSOMonoid.mul_mem hmem (Submonoid.subset_closure (by simp))

/-- **Lemma 2.1 (Full Gasket Membership Corollary, `eq:vgIs`)**:
Given any $\gamma \in \Gamma$ (or $\mathcal{A}$) with $v_\gamma = \gamma v_0$ and $F(v_0) = 0$,
and any $x, y \in \mathbb{Z}$ with $\gcd(2x, y) = 1$, the shifted binary quadratic form value
$4 A_\gamma x^2 + 4 B_\gamma x y + C_\gamma y^2 - (v_\gamma)_0$ belongs to `gasketCurvatures v₀`. -/
theorem lemma_2_1_gasket {v₀ : Fin 4 → ℤ} (hv₀ : descartesForm v₀ = 0)
    {γ : Matrix (Fin 4) (Fin 4) ℤ} (hγ : γ ∈ apollonianMonoid)
    (x y : ℤ) (hcop : Int.gcd (2 * x) y = 1) :
    4 * quadFormCoeffA (γ *ᵥ v₀) * x ^ 2 + 4 * quadFormCoeffB (γ *ᵥ v₀) * x * y +
      quadFormCoeffC (γ *ᵥ v₀) * y ^ 2 - (γ *ᵥ v₀) 0 ∈ gasketCurvatures v₀ := by
  rcases xiMat_exists_mem_apollonianSO x y hcop with ⟨a, c, _, hxi_mem⟩
  have hF : descartesForm (γ *ᵥ v₀) = 0 := by
    rw [(apollonianMonoid_preserves hγ).right v₀, hv₀]
  have h21 := lemma_2_1 a c x y hF
  refine ⟨xiMat a c x y * γ, apollonianMonoid.mul_mem
    (apollonianSOMonoid_le_apollonianMonoid hxi_mem) hγ, 3, ?_⟩
  rw [← Matrix.mulVec_mulVec, h21.left, h21.right]

/-- Root quadruple $v_0 = (-11, 21, 24, 28)^t$ of the gasket in Figure 1. -/
@[expose] def rootQuadrupleFig1 : Fin 4 → ℤ := ![-11, 21, 24, 28]

theorem rootQuadrupleFig1_descartes : descartesForm rootQuadrupleFig1 = 0 := by decide

theorem rootQuadrupleFig1_primitive :
    Int.gcd (rootQuadrupleFig1 0) (Int.gcd (rootQuadrupleFig1 1)
      (Int.gcd (rootQuadrupleFig1 2) (rootQuadrupleFig1 3))) = 1 := by
  decide

/-- Bounds the quadratic form $4x^2 + 2xy + y^2$ of `xiMat a c x y` by $\frac{3}{2}$ times the
Frobenius norm squared of its $\mathrm{SL}_2(\mathbb{C})$ preimage
$\begin{pmatrix} a & 2x \\ c & y \end{pmatrix}$. -/
theorem xiMat_quadForm_le_sl2NormSq (a c x y : ℤ) (hdet : a * y - 2 * x * c = 1) :
    let g : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
      ⟨!![((a : ℝ) : ℂ), ((2 * x : ℝ) : ℂ); ((c : ℝ) : ℂ), ((y : ℝ) : ℂ)], by
        simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
        exact_mod_cast hdet⟩
    4 * (x : ℝ) ^ 2 + 2 * (x : ℝ) * (y : ℝ) + (y : ℝ) ^ 2 ≤ (3 / 2 : ℝ) * sl2NormSq g := by
  intro g
  have hnorm : sl2NormSq g =
      (a : ℝ) ^ 2 + (2 * (x : ℝ)) ^ 2 + (c : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
    simp only [sl2NormSq, g, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val', Matrix.cons_val_fin_one, Complex.normSq_ofReal]
    ring
  rw [hnorm]
  have ha2 : 0 ≤ (a : ℝ) ^ 2 := sq_nonneg _
  have hc2 : 0 ≤ (c : ℝ) ^ 2 := sq_nonneg _
  have hxy : 0 ≤ ((x : ℝ) - (y : ℝ) / 2) ^ 2 := sq_nonneg _
  linarith

/-- Bounds the quadratic form $4x^2 + 2xy + y^2$ of `xiMat a c x y` by $3 \exp(d(g \cdot j, j))$
for its $\mathrm{SL}_2(\mathbb{C})$ preimage $g = \begin{pmatrix} a & 2x \\ c & y \end{pmatrix}$. -/
theorem xiMat_quadForm_le_exp_h3Dist (a c x y : ℤ) (hdet : a * y - 2 * x * c = 1) :
    let g : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
      ⟨!![((a : ℝ) : ℂ), ((2 * x : ℝ) : ℂ); ((c : ℝ) : ℂ), ((y : ℝ) : ℂ)], by
        simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
        exact_mod_cast hdet⟩
    4 * (x : ℝ) ^ 2 + 2 * (x : ℝ) * (y : ℝ) + (y : ℝ) ^ 2 ≤
      3 * Real.exp (h3Dist (h3Act g h3Basepoint) h3Basepoint) := by
  intro g
  have h1 := xiMat_quadForm_le_sl2NormSq a c x y hdet
  have h2 := (exp_h3Dist_basepoint_bounds g).1
  dsimp only at h1
  linarith

/-- Bounds the fourth-coordinate curvature $|(\xi_{x,y} v_0)_3|$ in terms of
$\exp(d(g \cdot j, j))$ for the $\mathrm{SL}_2(\mathbb{C})$ preimage
$g = \begin{pmatrix} a & 2x \\ c & y \end{pmatrix}$. -/
theorem xiMat_curvature_le_exp_h3Dist (a c x y : ℤ) (hdet : a * y - 2 * x * c = 1)
    (v₀ : Fin 4 → ℤ) :
    let g : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
      ⟨!![((a : ℝ) : ℂ), ((2 * x : ℝ) : ℂ); ((c : ℝ) : ℂ), ((y : ℝ) : ℂ)], by
        simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
        exact_mod_cast hdet⟩
    |((xiMat a c x y *ᵥ v₀) 3 : ℝ)| ≤
      (∑ i : Fin 4, |(v₀ i : ℝ)|) *
        (9 * Real.exp (h3Dist (h3Act g h3Basepoint) h3Basepoint) + 1) := by
  intro g
  set Q : ℝ := 4 * (x : ℝ) ^ 2 + 2 * (x : ℝ) * (y : ℝ) + (y : ℝ) ^ 2
  have hQ_exp : Q ≤ 3 * Real.exp (h3Dist (h3Act g h3Basepoint) h3Basepoint) :=
    xiMat_quadForm_le_exp_h3Dist a c x y hdet
  have hx2 : (x : ℝ) ^ 2 ≤ Q := by
    have hsq : 0 ≤ ((x : ℝ) + (y : ℝ)) ^ 2 := sq_nonneg _
    have hx_nn : 0 ≤ (x : ℝ) ^ 2 := sq_nonneg _
    dsimp only [Q]
    linarith
  have hy2 : (y : ℝ) ^ 2 ≤ 2 * Q := by
    have hsq : 0 ≤ (2 * (x : ℝ) + (y : ℝ) / 2) ^ 2 := sq_nonneg _
    have hy_nn : 0 ≤ (y : ℝ) ^ 2 := sq_nonneg _
    dsimp only [Q]
    linarith
  have hQ_nn : 0 ≤ Q := le_trans (sq_nonneg _) hx2
  have h2xy : |2 * (x : ℝ) * (y : ℝ)| ≤ 3 * Q := by
    rw [abs_le]
    have h1 : 0 ≤ ((x : ℝ) - (y : ℝ)) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ((x : ℝ) + (y : ℝ)) ^ 2 := sq_nonneg _
    constructor <;> linarith
  have hr0 : |Q - 1| ≤ 3 * Q + 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hr1 : |4 * (x : ℝ) ^ 2 + 2 * (x : ℝ) * (y : ℝ)| ≤ 3 * Q + 1 := by
    have heq : 4 * (x : ℝ) ^ 2 + 2 * (x : ℝ) * (y : ℝ) = Q - (y : ℝ) ^ 2 := by
      dsimp only [Q]; ring
    rw [heq, abs_le]
    constructor <;> linarith [sq_nonneg (y : ℝ)]
  have hr2 : |-2 * (x : ℝ) * (y : ℝ)| ≤ 3 * Q + 1 := by
    have heq : -2 * (x : ℝ) * (y : ℝ) = -(2 * (x : ℝ) * (y : ℝ)) := by ring
    rw [heq, abs_neg]
    linarith
  have hr3 : |2 * (x : ℝ) * (y : ℝ) + (y : ℝ) ^ 2| ≤ 3 * Q + 1 := by
    have heq : 2 * (x : ℝ) * (y : ℝ) + (y : ℝ) ^ 2 = Q - 4 * (x : ℝ) ^ 2 := by
      dsimp only [Q]; ring
    rw [heq, abs_le]
    constructor <;> linarith [sq_nonneg (x : ℝ)]
  have hmul : ((xiMat a c x y *ᵥ v₀) 3 : ℝ) =
      (Q - 1) * (v₀ 0 : ℝ) + (4 * (x : ℝ) ^ 2 + 2 * (x : ℝ) * (y : ℝ)) * (v₀ 1 : ℝ) +
      (-2 * (x : ℝ) * (y : ℝ)) * (v₀ 2 : ℝ) +
        (2 * (x : ℝ) * (y : ℝ) + (y : ℝ) ^ 2) * (v₀ 3 : ℝ) := by
    dsimp [Matrix.mulVec, dotProduct, xiMat]
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
    push_cast
    dsimp only [Q]
  have hsum4 : ∑ i : Fin 4, |(v₀ i : ℝ)| =
      |(v₀ 0 : ℝ)| + |(v₀ 1 : ℝ)| + |(v₀ 2 : ℝ)| + |(v₀ 3 : ℝ)| := by
    simp [Fin.sum_univ_four, add_assoc]
  rw [hmul, hsum4]
  have htri :
      |(Q - 1) * (v₀ 0 : ℝ) + (4 * (x : ℝ) ^ 2 + 2 * (x : ℝ) * (y : ℝ)) * (v₀ 1 : ℝ) +
          (-2 * (x : ℝ) * (y : ℝ)) * (v₀ 2 : ℝ) +
          (2 * (x : ℝ) * (y : ℝ) + (y : ℝ) ^ 2) * (v₀ 3 : ℝ)| ≤
        |Q - 1| * |(v₀ 0 : ℝ)| + |4 * (x : ℝ) ^ 2 + 2 * (x : ℝ) * (y : ℝ)| * |(v₀ 1 : ℝ)| +
          |-2 * (x : ℝ) * (y : ℝ)| * |(v₀ 2 : ℝ)| +
          |2 * (x : ℝ) * (y : ℝ) + (y : ℝ) ^ 2| * |(v₀ 3 : ℝ)| := by
    refine (abs_add_le _ _).trans ?_
    gcongr
    · refine (abs_add_le _ _).trans ?_
      gcongr
      · refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
      · rw [abs_mul]
    · rw [abs_mul]
  have hbound :
      |Q - 1| * |(v₀ 0 : ℝ)| + |4 * (x : ℝ) ^ 2 + 2 * (x : ℝ) * (y : ℝ)| * |(v₀ 1 : ℝ)| +
          |-2 * (x : ℝ) * (y : ℝ)| * |(v₀ 2 : ℝ)| +
          |2 * (x : ℝ) * (y : ℝ) + (y : ℝ) ^ 2| * |(v₀ 3 : ℝ)| ≤
        (|(v₀ 0 : ℝ)| + |(v₀ 1 : ℝ)| + |(v₀ 2 : ℝ)| + |(v₀ 3 : ℝ)|) * (3 * Q + 1) := by
    have h0 : 0 ≤ |(v₀ 0 : ℝ)| := abs_nonneg _
    have h1' : 0 ≤ |(v₀ 1 : ℝ)| := abs_nonneg _
    have h2' : 0 ≤ |(v₀ 2 : ℝ)| := abs_nonneg _
    have h3 : 0 ≤ |(v₀ 3 : ℝ)| := abs_nonneg _
    nlinarith
  have hQ_exp2 :
      (|(v₀ 0 : ℝ)| + |(v₀ 1 : ℝ)| + |(v₀ 2 : ℝ)| + |(v₀ 3 : ℝ)|) * (3 * Q + 1) ≤
        (|(v₀ 0 : ℝ)| + |(v₀ 1 : ℝ)| + |(v₀ 2 : ℝ)| + |(v₀ 3 : ℝ)|) *
          (9 * Real.exp (h3Dist (h3Act g h3Basepoint) h3Basepoint) + 1) := by
    have hnn : 0 ≤ |(v₀ 0 : ℝ)| + |(v₀ 1 : ℝ)| + |(v₀ 2 : ℝ)| + |(v₀ 3 : ℝ)| := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hnn
  exact htri.trans (hbound.trans hQ_exp2)

/-- Bounds the fourth-coordinate curvature $|(\xi_{x,y} v_0)_3|$ by
$10 \bigl(\sum_i |(v_0)_i|\bigr) \cdot \|g\|_2^2$ for the $\mathrm{SL}_2(\mathbb{C})$ preimage
$g = \begin{pmatrix} a & 2x \\ c & y \end{pmatrix}$. -/
theorem xiMat_curvature_le_sl2NormSq (a c x y : ℤ) (hdet : a * y - 2 * x * c = 1)
    (v₀ : Fin 4 → ℤ) :
    let g : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
      ⟨!![((a : ℝ) : ℂ), ((2 * x : ℝ) : ℂ); ((c : ℝ) : ℂ), ((y : ℝ) : ℂ)], by
        simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
        exact_mod_cast hdet⟩
    |((xiMat a c x y *ᵥ v₀) 3 : ℝ)| ≤ (10 * ∑ i : Fin 4, |(v₀ i : ℝ)|) * sl2NormSq g := by
  intro g
  have h1 := xiMat_curvature_le_exp_h3Dist a c x y hdet v₀
  have h2 := (exp_h3Dist_basepoint_bounds g).2
  have h1_le_exp : 1 ≤ Real.exp (h3Dist (h3Act g h3Basepoint) h3Basepoint) :=
    Real.one_le_exp (h3Dist_nonneg _ _)
  have hsum_nn : 0 ≤ ∑ i : Fin 4, |(v₀ i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  dsimp only at h1
  calc |((xiMat a c x y *ᵥ v₀) 3 : ℝ)|
      ≤ (∑ i : Fin 4, |(v₀ i : ℝ)|) *
          (9 * Real.exp (h3Dist (h3Act g h3Basepoint) h3Basepoint) + 1) := h1
    _ ≤ (∑ i : Fin 4, |(v₀ i : ℝ)|) * (10 * sl2NormSq g) := by
        gcongr
        linarith
    _ = (10 * ∑ i : Fin 4, |(v₀ i : ℝ)|) * sl2NormSq g := by ring

/-- **Spin-Orbit Gasket Curvature Witness & $\mathrm{SL}_2(\mathbb{C})$ Norm Bound**:
given any `γ ∈ apollonianMonoid` and coprime `(2 * x, y)`, there exist `a, c : ℤ` with
`a * y - 2 * x * c = 1` such that `xiMat a c x y * γ ∈ apollonianMonoid`, its 4th
coordinate `((xiMat a c x y * γ) *ᵥ v₀) 3` lies in `gasketCurvatures v₀`, and its
absolute value is bounded by `(10 * ∑ i, |((γ *ᵥ v₀) i : ℝ)|) * sl2NormSq g`. -/
theorem apollonian_spin_orbit_curvature (v₀ : Fin 4 → ℤ)
    {γ : Matrix (Fin 4) (Fin 4) ℤ} (hγ : γ ∈ apollonianMonoid)
    (x y : ℤ) (hcop : Int.gcd (2 * x) y = 1) :
    ∃ a c : ℤ, ∃ hdet : a * y - 2 * x * c = 1,
      xiMat a c x y * γ ∈ apollonianMonoid ∧
      ((xiMat a c x y * γ) *ᵥ v₀) 3 ∈ gasketCurvatures v₀ ∧
      let g : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
        ⟨!![((a : ℝ) : ℂ), ((2 * x : ℝ) : ℂ); ((c : ℝ) : ℂ), ((y : ℝ) : ℂ)], by
          simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
          exact_mod_cast hdet⟩
      |(((xiMat a c x y * γ) *ᵥ v₀) 3 : ℝ)| ≤
        (10 * ∑ i : Fin 4, |((γ *ᵥ v₀) i : ℝ)|) * sl2NormSq g := by
  obtain ⟨a, c, hdet, hmem_so⟩ := xiMat_exists_mem_apollonianSO x y hcop
  have hmem_xi : xiMat a c x y ∈ apollonianMonoid :=
    apollonianSOMonoid_le_apollonianMonoid hmem_so
  have hmem_prod : xiMat a c x y * γ ∈ apollonianMonoid :=
    apollonianMonoid.mul_mem hmem_xi hγ
  refine ⟨a, c, hdet, hmem_prod, ⟨xiMat a c x y * γ, hmem_prod, 3, rfl⟩, ?_⟩
  simpa only [Matrix.mulVec_mulVec] using xiMat_curvature_le_sl2NormSq a c x y hdet (γ *ᵥ v₀)

/-- The 4th-coordinate curvature formula for `xiMat a c x y *ᵥ v` as a quadratic polynomial
in `(b, d) = (2 * x, y)` alone (independent of `a` and `c`). -/
@[expose] def xiMatRow3Val (b d : ℤ) (v : Fin 4 → ℤ) : ℤ :=
  (b ^ 2 + b * d + d ^ 2 - 1) * v 0 + (b ^ 2 + b * d) * v 1 -
    b * d * v 2 + (b * d + d ^ 2) * v 3

theorem xiMat_mulVec_three_eq (a c x y : ℤ) (v : Fin 4 → ℤ) :
    (xiMat a c x y *ᵥ v) 3 = xiMatRow3Val (2 * x) y v := by
  simp [xiMat, xiMatRow3Val, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue]
  ring

theorem xiMatRow3Val_modEq (q : ℕ) {b₁ b₂ d₁ d₂ : ℤ}
    (hb : b₁ ≡ b₂ [ZMOD q]) (hd : d₁ ≡ d₂ [ZMOD q]) (v : Fin 4 → ℤ) :
    xiMatRow3Val b₁ d₁ v ≡ xiMatRow3Val b₂ d₂ v [ZMOD q] := by
  dsimp only [xiMatRow3Val]
  have hb2 : b₁ ^ 2 ≡ b₂ ^ 2 [ZMOD q] := hb.pow 2
  have hd2 : d₁ ^ 2 ≡ d₂ ^ 2 [ZMOD q] := hd.pow 2
  have hbd : b₁ * d₁ ≡ b₂ * d₂ [ZMOD q] := hb.mul hd
  exact (((((hb2.add hbd).add hd2).sub_right 1).mul_right (v 0)).add
    ((hb2.add hbd).mul_right (v 1))).sub (hbd.mul_right (v 2)) |>.add
    ((hbd.add hd2).mul_right (v 3))

end Papers.arxiv_1205_4416
