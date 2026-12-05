module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Zeki Okuyucu, Ö. Gökmen Yıldız, Murat
   Tosun, "Spinor Frenet Equations in Three Dimensional Lie Groups", arXiv:1212.6560,
   https://arxiv.org/abs/1212.6560, DOI: https://doi.org/10.1007/s00006-016-0651-4. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Two-Component Spinor Representation of Orthonormal Triads and Spinor Frenet Equivalence

This module develops the algebraic and differential theory of two-component complex spinors
$\phi \in \mathbb{C}^2$ (`Fin 2 → ℂ`) representing oriented orthogonal triads in Euclidean
$3$-space `EuclideanSpace ℝ (Fin 3)` ($\mathbb{R}^3$), together with the bidirectional equivalence
between three-dimensional Frenet-type moving-frame equations and a single linear spinor
differential equation, following Sections 2 and 3 of O. Zeki Okuyucu, Ö. Gökmen Yıldız, and
Murat Tosun, *Spinor Frenet equations in three dimensional Lie groups* (`arXiv:1212.6560v1`):

1. **Complexification of $\mathbb{R}^3$ (`Papers.«arxiv-1212.6560».complexify3`)**: embeds $(a, b)$
as
   $a + i b \in \mathbb{C}^3$, establishing injectivity, dot-product identities, calculus and $C^m$
   rules, and coefficient extraction along `InnerProductGeometry.IsRightHandedFrame3`.
2. **Spinor mate and $\sigma$-matrices (`Papers.«arxiv-1212.6560».spinorMate`,
   `Papers.«arxiv-1212.6560».spinorSigma`, `Papers.«arxiv-1212.6560».spinorSigmaPairing`)**: defines
   $\widehat{\phi} = (-\overline{\phi_2}, \overline{\phi_1})^\top$, the symmetric matrices
   $\sigma = (\sigma_1, \sigma_2, \sigma_3)$, and the symmetric bilinear pairing
   $\psi^\top \sigma \phi$, proving $\widehat{\widehat{\phi}} = -\phi$, conjugation
   $\overline{\psi^\top \sigma \phi} = -\widehat{\psi}^\top \sigma \widehat{\phi}$, and isotropy.
3. **Triad correspondence (`Papers.«arxiv-1212.6560».spinorNormSq`,
`Papers.«arxiv-1212.6560».spinorVecA`,
   `Papers.«arxiv-1212.6560».spinorVecB`, `Papers.«arxiv-1212.6560».spinorVecC`,
   `Papers.«arxiv-1212.6560».SpinorRepresentsTriad`)**: proves mutual orthogonality, equal norms
   $\|\phi\|^2$, $a \times b = \|\phi\|^2 c$, $[a, b, c] = \|\phi\|^6$, two-to-one uniqueness,
   surjective existence on oriented equal-norm orthogonal triads and cyclic shifts, and unique
   basis expansion in $\{\phi, \widehat{\phi}\}$ for $\phi \neq 0$.
4. **Spinor–Frenet differential equivalence and smooth local lift
   (`Papers.«arxiv-1212.6560».frenet_deriv_iff_spinor_deriv`,
   `Papers.«arxiv-1212.6560».exists_contDiffAt_spinorRepresentsTriad`)**: proves that a
   differentiable
   curve of unit-at-$s$ spinors representing $(N, B, T)$ near $s$ satisfies
   $T' = \kappa N$, $N' = -\kappa T + \omega B$, $B' = -\omega N$ at $s$ if and only if
   $\phi'(s) = -\frac{i \omega}{2} \phi(s) + \frac{\kappa}{2} \widehat{\phi(s)}$, and constructs
   explicit local $C^m$ unit spinor lifts for $C^m$ right-handed frames.

## Main declarations

- `Papers.«arxiv-1212.6560».complexify3`, `Papers.«arxiv-1212.6560».complexify3_eq_iff`,
  `Papers.«arxiv-1212.6560».hasDerivAt_complexify3`, `Papers.«arxiv-1212.6560».deriv_complexify3`,
  `Papers.«arxiv-1212.6560».spinor_coeff_eq_of_frenet_comb`: complexification of
  Euclidean $3$-vectors, calculus rules, and Frenet coefficient extraction.
- `Papers.«arxiv-1212.6560».spinorMate`, `Papers.«arxiv-1212.6560».spinorMate_eq_neg_mulVec_star`,
  `Papers.«arxiv-1212.6560».spinorMate_smul_add`, `Papers.«arxiv-1212.6560».spinorMate_spinorMate`,
  `Papers.«arxiv-1212.6560».hasDerivAt_spinorMate`: conjugate-linear spinor mate $\widehat{\phi}$
  and
  differentiation.
- `Papers.«arxiv-1212.6560».spinorSigma`, `Papers.«arxiv-1212.6560».transpose_spinorSigma`,
  `Papers.«arxiv-1212.6560».spinorSigmaPairing`, `Papers.«arxiv-1212.6560».spinorSigmaPairing_comm`,
  `Papers.«arxiv-1212.6560».star_spinorSigmaPairing`,
  `Papers.«arxiv-1212.6560».dotProduct_spinorSigmaPairing_self`: symmetric $\sigma$-matrices,
  symmetric bilinear pairing, conjugation identity, and isotropy.
- `Papers.«arxiv-1212.6560».spinorNormSq`, `Papers.«arxiv-1212.6560».spinorVecA`,
  `Papers.«arxiv-1212.6560».spinorVecB`, `Papers.«arxiv-1212.6560».spinorVecC`,
  `Papers.«arxiv-1212.6560».cross3_spinorVecA_spinorVecB`,
  `Papers.«arxiv-1212.6560».tripleProduct3_spinorVec`: Hermitian norm-squared and triad geometry.
- `Papers.«arxiv-1212.6560».SpinorRepresentsTriad`,
  `Papers.«arxiv-1212.6560».spinorRepresentsTriad_eq_or_eq_neg`,
  `Papers.«arxiv-1212.6560».exists_spinorRepresentsTriad`,
  `Papers.«arxiv-1212.6560».exists_spinorRepresentsTriad_of_isRightHandedFrame3`,
  `Papers.«arxiv-1212.6560».exists_spinorRepresentsTriad_cyclic`,
  `Papers.«arxiv-1212.6560».linearIndependent_spinor_spinorMate`,
  `Papers.«arxiv-1212.6560».existsUnique_smul_add_smul_spinorMate`: two-to-one triad correspondence,
  existence of spinor lifts, and $\{\phi, \widehat{\phi}\}$ basis expansion.
- `Papers.«arxiv-1212.6560».hasDerivAt_spinorSigmaPairing_self`,
  `Papers.«arxiv-1212.6560».frenet_hasDerivAt_iff_spinor_hasDerivAt`,
  `Papers.«arxiv-1212.6560».frenet_deriv_iff_spinor_deriv`,
  `Papers.«arxiv-1212.6560».exists_contDiffAt_spinorRepresentsTriad`,
  `Papers.«arxiv-1212.6560».not_exists_spinor_pos_mate_of_isRightHandedFrame3`: spinor–Frenet
  differential equivalence, local $C^m$ unit spinor lift, and refutation of the unsigned mate
  equation.

## Source correspondence

- `\label{2-5}`: `Papers.«arxiv-1212.6560».complexify3`, `Papers.«arxiv-1212.6560».spinorMate`,
  `Papers.«arxiv-1212.6560».spinorNormSq`, `Papers.«arxiv-1212.6560».spinorVecA`,
  `Papers.«arxiv-1212.6560».spinorVecB`, `Papers.«arxiv-1212.6560».spinorVecC`,
  `Papers.«arxiv-1212.6560».SpinorRepresentsTriad`,
  `Papers.«arxiv-1212.6560».spinorRepresentsTriad_eq_or_eq_neg`,
  `Papers.«arxiv-1212.6560».exists_spinorRepresentsTriad`,
  `Papers.«arxiv-1212.6560».exists_spinorRepresentsTriad_of_isRightHandedFrame3`,
  `Papers.«arxiv-1212.6560».exists_spinorRepresentsTriad_cyclic`,
  `Papers.«arxiv-1212.6560».linearIndependent_spinor_spinorMate`
- `\label{2-6}`: `Papers.«arxiv-1212.6560».spinorSigma`,
  `Papers.«arxiv-1212.6560».transpose_spinorSigma`, `Papers.«arxiv-1212.6560».spinorSigmaPairing`,
  `Papers.«arxiv-1212.6560».spinorSigmaPairing_comm`,
  `Papers.«arxiv-1212.6560».star_spinorSigmaPairing`,
  `Papers.«arxiv-1212.6560».dotProduct_spinorSigmaPairing_self`
- `\label{3-2}`: `Papers.«arxiv-1212.6560».exists_spinorRepresentsTriad_of_isRightHandedFrame3`,
  `Papers.«arxiv-1212.6560».exists_contDiffAt_spinorRepresentsTriad`,
  `Papers.«arxiv-1212.6560».not_exists_spinor_pos_mate_of_isRightHandedFrame3`
- `\label{3-3}`: `Papers.«arxiv-1212.6560».existsUnique_smul_add_smul_spinorMate`
- `\label{3-4}`: `Papers.«arxiv-1212.6560».hasDerivAt_spinorSigmaPairing_self`,
  `Papers.«arxiv-1212.6560».spinor_coeff_eq_of_frenet_comb`,
  `Papers.«arxiv-1212.6560».frenet_hasDerivAt_iff_spinor_hasDerivAt`,
  `Papers.«arxiv-1212.6560».frenet_deriv_iff_spinor_deriv`
- `\label{teo 3.1}`: `Papers.«arxiv-1212.6560».frenet_deriv_iff_spinor_deriv`

## Formalization notes

- Display equation `(3.2)` (`\label{3-2}`) writes $T = \widehat{\phi^t} \sigma \phi$, omitting the
  minus sign from the triad definition $c = -\widehat{\phi^t} \sigma \phi$ in `(2.5)`
  (`\label{2-5}`). The subsequent calculation in `(3.4)`–`(3.5)` (`2g(N + iB) - 2h(T)`) uses the
  signed convention $T = -\widehat{\phi^t} \sigma \phi$ from `(2.5)`. For every right-handed
  orthonormal frame $(T, N, B)$, the unsigned pair $N + i B = \phi^\top \sigma \phi$ and
  $T = \widehat{\phi}^\top \sigma \phi$ has no solution $\phi \in \mathbb{C}^2$
  (`Papers.«arxiv-1212.6560».not_exists_spinor_pos_mate_of_isRightHandedFrame3`), whereas the
  `(2.5)`
  convention (`Papers.«arxiv-1212.6560».SpinorRepresentsTriad`) admits smooth unit spinor lifts and
  yields the exact spinor Frenet equation
  (`Papers.«arxiv-1212.6560».frenet_deriv_iff_spinor_deriv`).
-/

public section

open InnerProductGeometry Matrix WithLp
open scoped EuclideanSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_1212_6560

section Complexify3

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma inner_eq_sum_ofLp (u v : ℝ³) :
    ⟪u, v⟫ = ∑ k : Fin 3, u.ofLp k * v.ofLp k := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, dotProduct]

private lemma hasDerivAt_euclidean3_iff {f : ℝ → ℝ³} {f' : ℝ³} {s : ℝ} :
    HasDerivAt f f' s ↔ ∀ k : Fin 3, HasDerivAt (fun r ↦ (f r).ofLp k) (f'.ofLp k) s := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  refine forall_congr' fun k ↦ ?_
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) k ∘L
      ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.toSpanSingleton ℝ (f'.ofLp k) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]

/-- Complexification $a + i b \in \mathbb{C}^3$ (`Fin 3 → ℂ`) of a pair of vectors $a, b$ in
`EuclideanSpace ℝ (Fin 3)`. -/
def complexify3 (a b : ℝ³) : Fin 3 → ℂ :=
  fun k ↦ (a.ofLp k : ℂ) + Complex.I * (b.ofLp k : ℂ)

/-- Definitional unfolding of `Papers.«arxiv-1212.6560».complexify3`. -/
lemma complexify3_def (a b : ℝ³) :
    complexify3 a b = fun k ↦ (a.ofLp k : ℂ) + Complex.I * (b.ofLp k : ℂ) := by rfl

@[simp, grind =]
lemma complexify3_apply (a b : ℝ³) (k : Fin 3) :
    complexify3 a b k = (a.ofLp k : ℂ) + Complex.I * (b.ofLp k : ℂ) := by rfl

/-- Real part of the $k$-th coordinate of `Papers.«arxiv-1212.6560».complexify3`. -/
@[grind =]
lemma re_complexify3_apply (a b : ℝ³) (k : Fin 3) :
    (complexify3 a b k).re = a.ofLp k := by simp [complexify3_apply]

/-- Imaginary part of the $k$-th coordinate of `Papers.«arxiv-1212.6560».complexify3`. -/
@[grind =]
lemma im_complexify3_apply (a b : ℝ³) (k : Fin 3) :
    (complexify3 a b k).im = b.ofLp k := by simp [complexify3_apply]

@[simp]
lemma complexify3_zero_zero : complexify3 0 0 = 0 := by ext k; simp

/-- Complex conjugation of `Papers.«arxiv-1212.6560».complexify3` negates the imaginary vector:
$\overline{a + i b} = a - i b$. -/
theorem star_complexify3 (a b : ℝ³) : star (complexify3 a b) = complexify3 a (-b) := by
  ext k; simp [complexify3_apply, mul_neg]

/-- Injectivity of `Papers.«arxiv-1212.6560».complexify3` in both vector arguments:
$a_1 + i b_1 = a_2 + i b_2$ if and only if $a_1 = a_2$ and $b_1 = b_2$. -/
@[simp, grind =]
theorem complexify3_eq_iff {a₁ b₁ a₂ b₂ : ℝ³} :
    complexify3 a₁ b₁ = complexify3 a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩ <;> ext k
  · simpa using congrArg Complex.re (congrFun h k)
  · simpa using congrArg Complex.im (congrFun h k)

/-- Complex bilinear dot product of a real-embedded vector $u$ against $v + i w$:
$u \cdot (v + i w) = \langle u, v \rangle + i \langle u, w \rangle$. -/
theorem dotProduct_complexify3_zero_left (u v w : ℝ³) :
    dotProduct (complexify3 u 0) (complexify3 v w) =
      (⟪u, v⟫ : ℂ) + Complex.I * (⟪u, w⟫ : ℂ) := by
  simp only [dotProduct, complexify3_apply, PiLp.zero_apply, Complex.ofReal_zero, mul_zero,
    add_zero, inner_eq_sum_ofLp, Fin.sum_univ_three, Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-- Complex self dot product of $a + i b \in \mathbb{C}^3$:
$(a + i b) \cdot (a + i b) = (\|a\|^2 - \|b\|^2) + 2 i \langle a, b \rangle$. -/
theorem dotProduct_complexify3_self (a b : ℝ³) :
    dotProduct (complexify3 a b) (complexify3 a b) =
      ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) + (2 : ℂ) * Complex.I * (⟪a, b⟫ : ℂ) := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [dotProduct, complexify3_apply, inner_eq_sum_ofLp, Fin.sum_univ_three,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination
    ((b.ofLp 0 : ℂ) ^ 2 + (b.ofLp 1 : ℂ) ^ 2 + (b.ofLp 2 : ℂ) ^ 2) * Complex.I_sq

/-- Pointwise differentiation (`HasDerivAt`) of `Papers.«arxiv-1212.6560».complexify3`. -/
theorem hasDerivAt_complexify3 {a b : ℝ → ℝ³} {a' b' : ℝ³} {s : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) :
    HasDerivAt (fun r ↦ complexify3 (a r) (b r)) (complexify3 a' b') s := by
  rw [hasDerivAt_pi]
  intro k
  have hak := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_euclidean3_iff.mp ha) k)
  have hbk := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_euclidean3_iff.mp hb) k)
  exact hak.add (hbk.const_mul Complex.I)

/-- Derivative (`deriv`) of `Papers.«arxiv-1212.6560».complexify3` for curves differentiable at $s$.
-/
theorem deriv_complexify3 {a b : ℝ → ℝ³} {s : ℝ}
    (ha : DifferentiableAt ℝ a s) (hb : DifferentiableAt ℝ b s) :
    deriv (fun r ↦ complexify3 (a r) (b r)) s = complexify3 (deriv a s) (deriv b s) :=
  (hasDerivAt_complexify3 ha.hasDerivAt hb.hasDerivAt).deriv

/-- $C^m$ regularity (`ContDiffAt`) of `Papers.«arxiv-1212.6560».complexify3`. -/
theorem contDiffAt_complexify3 {a b : ℝ → ℝ³} {m : WithTop ℕ∞} {s : ℝ}
    (ha : ContDiffAt ℝ m a s) (hb : ContDiffAt ℝ m b s) :
    ContDiffAt ℝ m (fun r ↦ complexify3 (a r) (b r)) s := by
  rw [contDiffAt_pi]
  intro k
  have hak := Complex.ofRealCLM.contDiff.contDiffAt.comp s (contDiffAt_euclidean.mp ha k)
  have hbk := Complex.ofRealCLM.contDiff.contDiffAt.comp s (contDiffAt_euclidean.mp hb k)
  exact hak.add (contDiffAt_const.mul hbk)

/-- In a right-handed orthonormal frame $(t, n, b)$, the complex vectors $n + i b$ and $t$ are
linearly independent over $\mathbb{C}$, so equal $\mathbb{C}$-linear combinations have equal
coefficients. -/
theorem eq_of_smul_complexify3_eq {t n b : ℝ³} {α₁ β₁ α₂ β₂ : ℂ}
    (hf : IsRightHandedFrame3 t n b)
    (h : α₁ • complexify3 n b + β₁ • complexify3 t 0 =
      α₂ • complexify3 n b + β₂ • complexify3 t 0) :
    α₁ = α₂ ∧ β₁ = β₂ := by
  have hdot_n := congrArg (dotProduct (complexify3 n 0)) h
  have hdot_t := congrArg (dotProduct (complexify3 t 0)) h
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_complexify3_zero_left,
    hf.inner_n_n, hf.inner_n_b, hf.inner_n_t, hf.inner_t_n, hf.inner_t_b, hf.inner_t_t,
    inner_zero_right, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, add_zero, zero_add,
    mul_one] at hdot_n hdot_t
  exact ⟨hdot_n, hdot_t⟩

/-- Complex coefficient extraction along a right-handed orthonormal frame $(t, n, b)$: if
$2 g (n + i b) - 2 h t = -\kappa t - i \omega (n + i b)$, then $g = -i (\omega / 2)$ and
$h = \kappa / 2$. -/
theorem spinor_coeff_eq_of_frenet_comb {t n b : ℝ³} {g h : ℂ} {κ ω : ℝ}
    (hf : IsRightHandedFrame3 t n b)
    (hcomb : ((2 : ℂ) * g) • complexify3 n b - ((2 : ℂ) * h) • complexify3 t 0 =
      (-(κ : ℂ)) • complexify3 t 0 - (Complex.I * (ω : ℂ)) • complexify3 n b) :
    g = -(Complex.I * ((ω : ℂ) / 2)) ∧ h = (κ : ℂ) / 2 := by
  have hlin : ((2 : ℂ) * g) • complexify3 n b + (-((2 : ℂ) * h)) • complexify3 t 0 =
      (-(Complex.I * (ω : ℂ))) • complexify3 n b + (-(κ : ℂ)) • complexify3 t 0 := by
    ext k
    have hk := congrFun hcomb k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
    linear_combination hk
  rcases eq_of_smul_complexify3_eq hf hlin with ⟨hg, hh⟩
  exact ⟨by linear_combination hg / 2, by linear_combination -hh / 2⟩

end Complexify3

section SpinorMate

/-- The conjugate-linear mate $\widehat{\phi} = (-\overline{\phi_1}, \overline{\phi_0})^\top$ of a
two-component complex spinor $\phi \in \mathbb{C}^2$ (`Fin 2 → ℂ`). -/
def spinorMate (ϕ : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![-star (ϕ 1), star (ϕ 0)]

/-- Definitional unfolding of `Papers.«arxiv-1212.6560».spinorMate`. -/
lemma spinorMate_def (ϕ : Fin 2 → ℂ) : spinorMate ϕ = ![-star (ϕ 1), star (ϕ 0)] := by rfl

@[simp, grind =]
lemma spinorMate_apply_zero (ϕ : Fin 2 → ℂ) : spinorMate ϕ 0 = -star (ϕ 1) := by rfl

@[simp, grind =]
lemma spinorMate_apply_one (ϕ : Fin 2 → ℂ) : spinorMate ϕ 1 = star (ϕ 0) := by rfl

@[simp]
theorem spinorMate_zero : spinorMate 0 = 0 := by ext i; fin_cases i <;> simp

/-- Matrix representation of the spinor mate:
$\widehat{\phi} = -\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} \overline{\phi}$. -/
theorem spinorMate_eq_neg_mulVec_star (ϕ : Fin 2 → ℂ) :
    spinorMate ϕ = -(Matrix.of ![![(0 : ℂ), 1], ![-1, 0]]).mulVec (star ϕ) := by
  ext i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_two]

/-- Conjugate-linearity of `Papers.«arxiv-1212.6560».spinorMate`:
$\widehat{z \psi + w \phi} = \overline{z} \widehat{\psi} + \overline{w} \widehat{\phi}$. -/
theorem spinorMate_smul_add (z w : ℂ) (ψ ϕ : Fin 2 → ℂ) :
    spinorMate (z • ψ + w • ϕ) = star z • spinorMate ψ + star w • spinorMate ϕ := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, spinorMate_apply_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      star_add, star_mul']
    ring
  · simp only [Fin.mk_one, spinorMate_apply_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      star_add, star_mul']

@[simp]
theorem spinorMate_add (ψ ϕ : Fin 2 → ℂ) :
    spinorMate (ψ + ϕ) = spinorMate ψ + spinorMate ϕ := by
  simpa using spinorMate_smul_add 1 1 ψ ϕ

@[simp]
theorem spinorMate_smul (z : ℂ) (ϕ : Fin 2 → ℂ) :
    spinorMate (z • ϕ) = star z • spinorMate ϕ := by
  simpa using spinorMate_smul_add z 0 ϕ 0

@[simp]
theorem spinorMate_neg (ϕ : Fin 2 → ℂ) : spinorMate (-ϕ) = -spinorMate ϕ := by
  simpa using spinorMate_smul (-1 : ℂ) ϕ

@[simp]
theorem spinorMate_sub (ψ ϕ : Fin 2 → ℂ) :
    spinorMate (ψ - ϕ) = spinorMate ψ - spinorMate ϕ := by
  rw [sub_eq_add_neg, spinorMate_add, spinorMate_neg, sub_eq_add_neg]

/-- Applying `Papers.«arxiv-1212.6560».spinorMate` twice negates the spinor:
$\widehat{\widehat{\phi}} = -\phi$. -/
@[simp]
theorem spinorMate_spinorMate (ϕ : Fin 2 → ℂ) : spinorMate (spinorMate ϕ) = -ϕ := by
  ext i; fin_cases i <;> simp

/-- Real differentiation (`HasDerivAt`) commutes with `Papers.«arxiv-1212.6560».spinorMate`. -/
theorem hasDerivAt_spinorMate {ϕ : ℝ → (Fin 2 → ℂ)} {ϕ' : Fin 2 → ℂ} {s : ℝ}
    (hϕ : HasDerivAt ϕ ϕ' s) :
    HasDerivAt (spinorMate ∘ ϕ) (spinorMate ϕ') s := by
  rw [hasDerivAt_pi] at hϕ ⊢
  intro i
  fin_cases i
  · exact (hϕ 1).star.neg
  · exact (hϕ 0).star

/-- Real derivative (`deriv`) of `Papers.«arxiv-1212.6560».spinorMate` along a differentiable spinor
curve. -/
theorem deriv_spinorMate {ϕ : ℝ → (Fin 2 → ℂ)} {s : ℝ} (hϕ : DifferentiableAt ℝ ϕ s) :
    deriv (spinorMate ∘ ϕ) s = spinorMate (deriv ϕ s) :=
  (hasDerivAt_spinorMate hϕ.hasDerivAt).deriv

end SpinorMate

section SpinorSigmaAndPairing

private lemma star_mul_self_complex (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  apply Complex.ext <;>
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply] <;>
    ring

/-- The vector $\sigma = (\sigma_0, \sigma_1, \sigma_2)$ of symmetric $2 \times 2$ complex matrices
$\sigma_0 = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$,
$\sigma_1 = \begin{pmatrix} i & 0 \\ 0 & i \end{pmatrix}$, and
$\sigma_2 = \begin{pmatrix} 0 & -1 \\ -1 & 0 \end{pmatrix}$ used in the Cartan–Castillo spinor
representation of $\mathbb{R}^3$. -/
def spinorSigma : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![Matrix.of ![![1, 0], ![0, -1]],
    Matrix.of ![![Complex.I, 0], ![0, Complex.I]],
    Matrix.of ![![0, -1], ![-1, 0]]]

/-- Definitional unfolding of `Papers.«arxiv-1212.6560».spinorSigma`. -/
lemma spinorSigma_def :
    spinorSigma =
      ![Matrix.of ![![1, 0], ![0, -1]],
        Matrix.of ![![Complex.I, 0], ![0, Complex.I]],
        Matrix.of ![![0, -1], ![-1, 0]]] := by rfl

@[simp, grind =]
lemma spinorSigma_zero : spinorSigma 0 = Matrix.of ![![1, 0], ![0, -1]] := by rfl

@[simp, grind =]
lemma spinorSigma_one : spinorSigma 1 = Matrix.of ![![Complex.I, 0], ![0, Complex.I]] := by rfl

@[simp, grind =]
lemma spinorSigma_two : spinorSigma 2 = Matrix.of ![![0, -1], ![-1, 0]] := by rfl

/-- Every component matrix of `Papers.«arxiv-1212.6560».spinorSigma` is symmetric:
$(\sigma_k)^\top = \sigma_k$. -/
@[simp]
theorem transpose_spinorSigma (k : Fin 3) : (spinorSigma k)ᵀ = spinorSigma k := by
  ext i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> simp

/-- The $\mathbb{C}^3$-valued complex bilinear pairing $\psi^\top \sigma \phi$ of two-component
spinors $\psi, \phi \in \mathbb{C}^2$. -/
def spinorSigmaPairing (ψ ϕ : Fin 2 → ℂ) : Fin 3 → ℂ :=
  fun k ↦ dotProduct ψ ((spinorSigma k).mulVec ϕ)

/-- Definitional unfolding of `Papers.«arxiv-1212.6560».spinorSigmaPairing`. -/
lemma spinorSigmaPairing_def (ψ ϕ : Fin 2 → ℂ) :
    spinorSigmaPairing ψ ϕ = fun k ↦ dotProduct ψ ((spinorSigma k).mulVec ϕ) := by rfl

@[simp, grind =]
lemma spinorSigmaPairing_apply_zero (ψ ϕ : Fin 2 → ℂ) :
    spinorSigmaPairing ψ ϕ 0 = ψ 0 * ϕ 0 - ψ 1 * ϕ 1 := by
  simp only [spinorSigmaPairing_def, spinorSigma_zero, mulVec, dotProduct, Fin.sum_univ_two,
    of_apply, cons_val_zero, cons_val_one]
  ring

@[simp, grind =]
lemma spinorSigmaPairing_apply_one (ψ ϕ : Fin 2 → ℂ) :
    spinorSigmaPairing ψ ϕ 1 = Complex.I * (ψ 0 * ϕ 0 + ψ 1 * ϕ 1) := by
  simp only [spinorSigmaPairing_def, spinorSigma_one, mulVec, dotProduct, Fin.sum_univ_two,
    of_apply, cons_val_zero, cons_val_one]
  ring

@[simp, grind =]
lemma spinorSigmaPairing_apply_two (ψ ϕ : Fin 2 → ℂ) :
    spinorSigmaPairing ψ ϕ 2 = -(ψ 0 * ϕ 1 + ψ 1 * ϕ 0) := by
  simp only [spinorSigmaPairing_def, spinorSigma_two, mulVec, dotProduct, Fin.sum_univ_two,
    of_apply, cons_val_zero, cons_val_one]
  ring

/-- Symmetry of the spinor $\sigma$-pairing: $\psi^\top \sigma \phi = \phi^\top \sigma \psi$. -/
theorem spinorSigmaPairing_comm (ψ ϕ : Fin 2 → ℂ) :
    spinorSigmaPairing ψ ϕ = spinorSigmaPairing ϕ ψ := by
  ext k
  simp only [spinorSigmaPairing_def]
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_spinorSigma, dotProduct_comm]

@[simp]
theorem spinorSigmaPairing_add_left (ψ₁ ψ₂ ϕ : Fin 2 → ℂ) :
    spinorSigmaPairing (ψ₁ + ψ₂) ϕ = spinorSigmaPairing ψ₁ ϕ + spinorSigmaPairing ψ₂ ϕ := by
  ext k; simp [spinorSigmaPairing_def, add_dotProduct]

@[simp]
theorem spinorSigmaPairing_add_right (ψ ϕ₁ ϕ₂ : Fin 2 → ℂ) :
    spinorSigmaPairing ψ (ϕ₁ + ϕ₂) = spinorSigmaPairing ψ ϕ₁ + spinorSigmaPairing ψ ϕ₂ := by
  ext k; simp [spinorSigmaPairing_def, mulVec_add, dotProduct_add]

@[simp]
theorem spinorSigmaPairing_smul_left (z : ℂ) (ψ ϕ : Fin 2 → ℂ) :
    spinorSigmaPairing (z • ψ) ϕ = z • spinorSigmaPairing ψ ϕ := by
  ext k; simp [spinorSigmaPairing_def, smul_dotProduct]

@[simp]
theorem spinorSigmaPairing_smul_right (z : ℂ) (ψ ϕ : Fin 2 → ℂ) :
    spinorSigmaPairing ψ (z • ϕ) = z • spinorSigmaPairing ψ ϕ := by
  ext k; simp [spinorSigmaPairing_def, mulVec_smul, dotProduct_smul]

@[simp]
theorem spinorSigmaPairing_neg_left (ψ ϕ : Fin 2 → ℂ) :
    spinorSigmaPairing (-ψ) ϕ = -spinorSigmaPairing ψ ϕ := by
  simpa using spinorSigmaPairing_smul_left (-1 : ℂ) ψ ϕ

@[simp]
theorem spinorSigmaPairing_neg_right (ψ ϕ : Fin 2 → ℂ) :
    spinorSigmaPairing ψ (-ϕ) = -spinorSigmaPairing ψ ϕ := by
  simpa using spinorSigmaPairing_smul_right (-1 : ℂ) ψ ϕ

@[simp]
theorem spinorSigmaPairing_zero_left (ϕ : Fin 2 → ℂ) :
    spinorSigmaPairing 0 ϕ = 0 := by
  simpa using spinorSigmaPairing_smul_left (0 : ℂ) 0 ϕ

@[simp]
theorem spinorSigmaPairing_zero_right (ψ : Fin 2 → ℂ) :
    spinorSigmaPairing ψ 0 = 0 := by
  simpa using spinorSigmaPairing_smul_right (0 : ℂ) ψ 0

/-- Complex conjugation law for the spinor $\sigma$-pairing:
$\overline{\psi^\top \sigma \phi} = -\widehat{\psi}^\top \sigma \widehat{\phi}$. -/
theorem star_spinorSigmaPairing (ψ ϕ : Fin 2 → ℂ) :
    star (spinorSigmaPairing ψ ϕ) = -spinorSigmaPairing (spinorMate ψ) (spinorMate ϕ) := by
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, Pi.star_apply, Pi.neg_apply, spinorSigmaPairing_apply_zero,
      spinorMate_apply_zero, spinorMate_apply_one, star_sub, star_mul']
    ring
  · simp only [Fin.mk_one, Pi.star_apply, Pi.neg_apply, spinorSigmaPairing_apply_one,
      spinorMate_apply_zero, spinorMate_apply_one, star_mul', star_add, Complex.star_def,
      Complex.conj_I]
    ring
  · simp only [Fin.reduceFinMk, Pi.star_apply, Pi.neg_apply, spinorSigmaPairing_apply_two,
      spinorMate_apply_zero, spinorMate_apply_one, star_neg, star_add, star_mul']
    ring

/-- Explicit coordinate tuple of $\phi^\top \sigma \phi$:
$(\phi_0^2 - \phi_1^2,\; i(\phi_0^2 + \phi_1^2),\; -2 \phi_0 \phi_1)$. -/
theorem spinorSigmaPairing_self_eq (ϕ : Fin 2 → ℂ) :
    spinorSigmaPairing ϕ ϕ =
      ![ϕ 0 ^ 2 - ϕ 1 ^ 2, Complex.I * (ϕ 0 ^ 2 + ϕ 1 ^ 2), -(2 * ϕ 0 * ϕ 1)] := by
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, spinorSigmaPairing_apply_zero, cons_val_zero]; ring
  · simp only [Fin.mk_one, spinorSigmaPairing_apply_one, cons_val_one, cons_val_zero]; ring
  · simp only [Fin.reduceFinMk, spinorSigmaPairing_apply_two, cons_val_two, tail_cons, head_cons]
    ring

/-- Explicit coordinate tuple of $-\widehat{\phi}^\top \sigma \phi$:
$(\phi_0 \overline{\phi_1} + \overline{\phi_0} \phi_1,\;
i(\overline{\phi_1} \phi_0 - \overline{\phi_0} \phi_1),\;
|\phi_0|^2 - |\phi_1|^2)$. -/
theorem neg_spinorSigmaPairing_spinorMate_self_eq (ϕ : Fin 2 → ℂ) :
    -spinorSigmaPairing (spinorMate ϕ) ϕ =
      ![ϕ 0 * star (ϕ 1) + star (ϕ 0) * ϕ 1,
        Complex.I * (star (ϕ 1) * ϕ 0 - star (ϕ 0) * ϕ 1),
        (Complex.normSq (ϕ 0) : ℂ) - (Complex.normSq (ϕ 1) : ℂ)] := by
  ext k
  fin_cases k
  · simp only [Pi.neg_apply, Fin.zero_eta, spinorSigmaPairing_apply_zero, spinorMate_apply_zero,
      spinorMate_apply_one, cons_val_zero]
    ring
  · simp only [Pi.neg_apply, Fin.mk_one, spinorSigmaPairing_apply_one, spinorMate_apply_zero,
      spinorMate_apply_one, cons_val_one, cons_val_zero]
    ring
  · simp only [Pi.neg_apply, Fin.reduceFinMk, spinorSigmaPairing_apply_two, spinorMate_apply_zero,
      spinorMate_apply_one, cons_val_two, tail_cons, head_cons, neg_neg, neg_mul,
      star_mul_self_complex]
    ring

/-- Isotropy of $\phi^\top \sigma \phi \in \mathbb{C}^3$:
$(\phi^\top \sigma \phi) \cdot (\phi^\top \sigma \phi) = 0$. -/
theorem dotProduct_spinorSigmaPairing_self (ϕ : Fin 2 → ℂ) :
    dotProduct (spinorSigmaPairing ϕ ϕ) (spinorSigmaPairing ϕ ϕ) = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, spinorSigmaPairing_apply_zero,
    spinorSigmaPairing_apply_one, spinorSigmaPairing_apply_two]
  linear_combination (ϕ 0 * ϕ 0 + ϕ 1 * ϕ 1) ^ 2 * Complex.I_sq

private lemma eq_or_eq_neg_of_sq_and_mul {u₀ u₁ v₀ v₁ : ℂ}
    (h0 : u₀ ^ 2 = v₀ ^ 2) (h1 : u₁ ^ 2 = v₁ ^ 2) (hm : u₀ * u₁ = v₀ * v₁) :
    (u₀ = v₀ ∧ u₁ = v₁) ∨ (u₀ = -v₀ ∧ u₁ = -v₁) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h0 with rfl | rfl <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · have hz : (2 : ℂ) * (u₀ * v₁) = 0 := by linear_combination -hm
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left two_ne_zero) with rfl | rfl
    · exact Or.inr ⟨by ring, rfl⟩
    · exact Or.inl ⟨rfl, by ring⟩
  · have hz : (2 : ℂ) * (v₀ * u₁) = 0 := by linear_combination -hm
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left two_ne_zero) with rfl | rfl
    · exact Or.inl ⟨by ring, rfl⟩
    · exact Or.inr ⟨rfl, by ring⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Two spinors $\psi, \phi \in \mathbb{C}^2$ have the same isotropic vector
$\psi^\top \sigma \psi = \phi^\top \sigma \phi$ if and only if $\psi = \phi$ or $\psi = -\phi$. -/
theorem spinorSigmaPairing_self_eq_iff {ψ ϕ : Fin 2 → ℂ} :
    spinorSigmaPairing ψ ψ = spinorSigmaPairing ϕ ϕ ↔ ψ = ϕ ∨ ψ = -ϕ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [spinorSigmaPairing_apply_zero, spinorSigmaPairing_apply_one,
    spinorSigmaPairing_apply_two] at h0 h1 h2
  have hsq0 : ψ 0 ^ 2 = ϕ 0 ^ 2 := by
    linear_combination (h0 - Complex.I * h1) / 2 +
      (ψ 0 ^ 2 + ψ 1 ^ 2 - ϕ 0 ^ 2 - ϕ 1 ^ 2) * Complex.I_sq / 2
  have hsq1 : ψ 1 ^ 2 = ϕ 1 ^ 2 := by
    linear_combination (-h0 - Complex.I * h1) / 2 +
      (ψ 0 ^ 2 + ψ 1 ^ 2 - ϕ 0 ^ 2 - ϕ 1 ^ 2) * Complex.I_sq / 2
  have hmul : ψ 0 * ψ 1 = ϕ 0 * ϕ 1 := by linear_combination -h2 / 2
  rcases eq_or_eq_neg_of_sq_and_mul hsq0 hsq1 hmul with ⟨e0, e1⟩ | ⟨e0, e1⟩
  · left; ext i; fin_cases i <;> assumption
  · right; ext i; fin_cases i <;> simp [e0, e1]

end SpinorSigmaAndPairing

section SpinorNormAndTriad

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Hermitian squared norm $\overline{\phi}^\top \phi = |\phi_0|^2 + |\phi_1|^2$ of a
two-component spinor $\phi \in \mathbb{C}^2$. -/
def spinorNormSq (ϕ : Fin 2 → ℂ) : ℝ :=
  Complex.normSq (ϕ 0) + Complex.normSq (ϕ 1)

/-- Definitional unfolding of `Papers.«arxiv-1212.6560».spinorNormSq`. -/
lemma spinorNormSq_def (ϕ : Fin 2 → ℂ) :
    spinorNormSq ϕ = Complex.normSq (ϕ 0) + Complex.normSq (ϕ 1) := by rfl

/-- Complex coercion of `Papers.«arxiv-1212.6560».spinorNormSq` equals the Hermitian inner product
$\overline{\phi}^\top \phi$. -/
theorem coe_spinorNormSq_eq_dotProduct_star (ϕ : Fin 2 → ℂ) :
    (spinorNormSq ϕ : ℂ) = dotProduct (star ϕ) ϕ := by
  simp only [spinorNormSq_def, dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.ofReal_add,
    star_mul_self_complex]

/-- `Papers.«arxiv-1212.6560».spinorNormSq` is always nonnegative. -/
theorem spinorNormSq_nonneg (ϕ : Fin 2 → ℂ) : 0 ≤ spinorNormSq ϕ :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

/-- `Papers.«arxiv-1212.6560».spinorNormSq` vanishes if and only if the spinor is zero. -/
@[simp, grind =]
theorem spinorNormSq_eq_zero_iff {ϕ : Fin 2 → ℂ} : spinorNormSq ϕ = 0 ↔ ϕ = 0 := by
  rw [spinorNormSq_def, add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _)
    (Complex.normSq_nonneg _), Complex.normSq_eq_zero, Complex.normSq_eq_zero]
  exact ⟨fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption, fun h ↦ by simp [h]⟩

/-- `Papers.«arxiv-1212.6560».spinorNormSq` is strictly positive if and only if $\phi \neq 0$. -/
theorem spinorNormSq_pos_iff {ϕ : Fin 2 → ℂ} : 0 < spinorNormSq ϕ ↔ ϕ ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]; simp [spinorNormSq_nonneg]

@[simp]
theorem spinorNormSq_neg (ϕ : Fin 2 → ℂ) : spinorNormSq (-ϕ) = spinorNormSq ϕ := by
  simp [spinorNormSq_def]

@[simp]
theorem spinorNormSq_spinorMate (ϕ : Fin 2 → ℂ) :
    spinorNormSq (spinorMate ϕ) = spinorNormSq ϕ := by
  simp [spinorNormSq_def, add_comm]

@[simp]
theorem spinorNormSq_smul (z : ℂ) (ϕ : Fin 2 → ℂ) :
    spinorNormSq (z • ϕ) = Complex.normSq z * spinorNormSq ϕ := by
  simp [spinorNormSq_def, mul_add]

/-- First real vector $a = \mathrm{Re}(\phi^\top \sigma \phi) \in \mathbb{R}^3$ extracted from a
two-component spinor $\phi$. -/
def spinorVecA (ϕ : Fin 2 → ℂ) : ℝ³ :=
  toLp 2 fun k ↦ (spinorSigmaPairing ϕ ϕ k).re

/-- Second real vector $b = \mathrm{Im}(\phi^\top \sigma \phi) \in \mathbb{R}^3$ extracted from a
two-component spinor $\phi$. -/
def spinorVecB (ϕ : Fin 2 → ℂ) : ℝ³ :=
  toLp 2 fun k ↦ (spinorSigmaPairing ϕ ϕ k).im

/-- Third real vector $c = \mathrm{Re}(-\widehat{\phi}^\top \sigma \phi) \in \mathbb{R}^3$
extracted from a two-component spinor $\phi$. -/
def spinorVecC (ϕ : Fin 2 → ℂ) : ℝ³ :=
  toLp 2 fun k ↦ (-spinorSigmaPairing (spinorMate ϕ) ϕ k).re

/-- Definitional unfolding of `Papers.«arxiv-1212.6560».spinorVecA`. -/
lemma spinorVecA_def (ϕ : Fin 2 → ℂ) :
    spinorVecA ϕ = toLp 2 fun k ↦ (spinorSigmaPairing ϕ ϕ k).re := by rfl

/-- Definitional unfolding of `Papers.«arxiv-1212.6560».spinorVecB`. -/
lemma spinorVecB_def (ϕ : Fin 2 → ℂ) :
    spinorVecB ϕ = toLp 2 fun k ↦ (spinorSigmaPairing ϕ ϕ k).im := by rfl

/-- Definitional unfolding of `Papers.«arxiv-1212.6560».spinorVecC`. -/
lemma spinorVecC_def (ϕ : Fin 2 → ℂ) :
    spinorVecC ϕ = toLp 2 fun k ↦ (-spinorSigmaPairing (spinorMate ϕ) ϕ k).re := by rfl

@[simp, grind =]
lemma ofLp_spinorVecA (ϕ : Fin 2 → ℂ) (k : Fin 3) :
    (spinorVecA ϕ).ofLp k = (spinorSigmaPairing ϕ ϕ k).re := by rfl

@[simp, grind =]
lemma ofLp_spinorVecB (ϕ : Fin 2 → ℂ) (k : Fin 3) :
    (spinorVecB ϕ).ofLp k = (spinorSigmaPairing ϕ ϕ k).im := by rfl

@[simp, grind =]
lemma ofLp_spinorVecC (ϕ : Fin 2 → ℂ) (k : Fin 3) :
    (spinorVecC ϕ).ofLp k = (-spinorSigmaPairing (spinorMate ϕ) ϕ k).re := by rfl

@[simp]
theorem spinorVecA_neg (ϕ : Fin 2 → ℂ) : spinorVecA (-ϕ) = spinorVecA ϕ := by ext k; simp

@[simp]
theorem spinorVecB_neg (ϕ : Fin 2 → ℂ) : spinorVecB (-ϕ) = spinorVecB ϕ := by ext k; simp

@[simp]
theorem spinorVecC_neg (ϕ : Fin 2 → ℂ) : spinorVecC (-ϕ) = spinorVecC ϕ := by ext k; simp

@[simp]
theorem spinorVecA_zero : spinorVecA 0 = 0 := by ext k; simp

@[simp]
theorem spinorVecB_zero : spinorVecB 0 = 0 := by ext k; simp

@[simp]
theorem spinorVecC_zero : spinorVecC 0 = 0 := by ext k; simp

private lemma im_neg_spinorSigmaPairing_spinorMate_self (ϕ : Fin 2 → ℂ) (k : Fin 3) :
    (-spinorSigmaPairing (spinorMate ϕ) ϕ k).im = 0 := by
  have hconj : star (-spinorSigmaPairing (spinorMate ϕ) ϕ) =
      -spinorSigmaPairing (spinorMate ϕ) ϕ := by
    rw [star_neg, star_spinorSigmaPairing, spinorMate_spinorMate, spinorSigmaPairing_neg_left,
      neg_neg, spinorSigmaPairing_comm]
  have hk := congrArg Complex.im (congrFun hconj k)
  simp only [Pi.star_apply, Pi.neg_apply, Complex.star_def, Complex.conj_im] at hk
  linarith

private lemma spinorVecA_coords (ϕ : Fin 2 → ℂ) :
    ((spinorVecA ϕ).ofLp 0 =
        (ϕ 0).re ^ 2 - (ϕ 0).im ^ 2 - (ϕ 1).re ^ 2 + (ϕ 1).im ^ 2) ∧
      ((spinorVecA ϕ).ofLp 1 = -2 * (ϕ 0).re * (ϕ 0).im - 2 * (ϕ 1).re * (ϕ 1).im) ∧
      ((spinorVecA ϕ).ofLp 2 = -2 * (ϕ 0).re * (ϕ 1).re + 2 * (ϕ 0).im * (ϕ 1).im) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [ofLp_spinorVecA, spinorSigmaPairing_apply_zero, Complex.sub_re, Complex.mul_re]
    ring
  · simp only [ofLp_spinorVecA, spinorSigmaPairing_apply_one, Complex.mul_re, Complex.add_re,
      Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  · simp only [ofLp_spinorVecA, spinorSigmaPairing_apply_two, Complex.neg_re, Complex.add_re,
      Complex.mul_re]
    ring

private lemma spinorVecB_coords (ϕ : Fin 2 → ℂ) :
    ((spinorVecB ϕ).ofLp 0 = 2 * (ϕ 0).re * (ϕ 0).im - 2 * (ϕ 1).re * (ϕ 1).im) ∧
      ((spinorVecB ϕ).ofLp 1 =
        (ϕ 0).re ^ 2 - (ϕ 0).im ^ 2 + (ϕ 1).re ^ 2 - (ϕ 1).im ^ 2) ∧
      ((spinorVecB ϕ).ofLp 2 = -2 * (ϕ 0).re * (ϕ 1).im - 2 * (ϕ 0).im * (ϕ 1).re) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [ofLp_spinorVecB, spinorSigmaPairing_apply_zero, Complex.sub_im, Complex.mul_im]
    ring
  · simp only [ofLp_spinorVecB, spinorSigmaPairing_apply_one, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.I_re, Complex.I_im]
    ring
  · simp only [ofLp_spinorVecB, spinorSigmaPairing_apply_two, Complex.neg_im, Complex.add_im,
      Complex.mul_im]
    ring

private lemma spinorVecC_coords (ϕ : Fin 2 → ℂ) :
    ((spinorVecC ϕ).ofLp 0 = 2 * (ϕ 0).re * (ϕ 1).re + 2 * (ϕ 0).im * (ϕ 1).im) ∧
      ((spinorVecC ϕ).ofLp 1 = 2 * (ϕ 0).re * (ϕ 1).im - 2 * (ϕ 0).im * (ϕ 1).re) ∧
      ((spinorVecC ϕ).ofLp 2 =
        (ϕ 0).re ^ 2 + (ϕ 0).im ^ 2 - (ϕ 1).re ^ 2 - (ϕ 1).im ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [ofLp_spinorVecC, spinorSigmaPairing_apply_zero, spinorMate_apply_zero,
      spinorMate_apply_one, Complex.neg_re, Complex.sub_re, Complex.mul_re, Complex.neg_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  · simp only [ofLp_spinorVecC, spinorSigmaPairing_apply_one, spinorMate_apply_zero,
      spinorMate_apply_one, Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.mul_im, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  · simp only [ofLp_spinorVecC, spinorSigmaPairing_apply_two, spinorMate_apply_zero,
      spinorMate_apply_one, neg_neg, Complex.add_re, Complex.mul_re, Complex.neg_re,
      Complex.neg_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring

private lemma spinorNormSq_coords (ϕ : Fin 2 → ℂ) :
    spinorNormSq ϕ = (ϕ 0).re ^ 2 + (ϕ 0).im ^ 2 + (ϕ 1).re ^ 2 + (ϕ 1).im ^ 2 := by
  simp only [spinorNormSq_def, Complex.normSq_apply]; ring

private lemma norm_eq_of_inner_self_eq_sq {v : ℝ³} {r : ℝ} (hr : 0 ≤ r)
    (hv : ⟪v, v⟫ = r ^ 2) : ‖v‖ = r :=
  (sq_eq_sq₀ (norm_nonneg v) hr).mp (real_inner_self_eq_norm_sq v ▸ hv)

/-- Decomposition $\phi^\top \sigma \phi = a + i b$ into `Papers.«arxiv-1212.6560».spinorVecA` and
`Papers.«arxiv-1212.6560».spinorVecB`. -/
theorem spinorSigmaPairing_self_eq_complexify3 (ϕ : Fin 2 → ℂ) :
    spinorSigmaPairing ϕ ϕ = complexify3 (spinorVecA ϕ) (spinorVecB ϕ) := by
  ext k; apply Complex.ext <;> simp

/-- Real-vector identity $-\widehat{\phi}^\top \sigma \phi = c$ for
`Papers.«arxiv-1212.6560».spinorVecC`. -/
theorem neg_spinorSigmaPairing_spinorMate_self_eq_complexify3 (ϕ : Fin 2 → ℂ) :
    -spinorSigmaPairing (spinorMate ϕ) ϕ = complexify3 (spinorVecC ϕ) 0 := by
  ext k
  apply Complex.ext
  · simp
  · simpa using im_neg_spinorSigmaPairing_spinorMate_self ϕ k

/-- Orthogonality $\langle a, b \rangle = 0$ of the first two spinor triad vectors. -/
@[simp, grind =]
theorem inner_spinorVecA_spinorVecB (ϕ : Fin 2 → ℂ) :
    ⟪spinorVecA ϕ, spinorVecB ϕ⟫ = 0 := by
  rcases spinorVecA_coords ϕ with ⟨ha0, ha1, ha2⟩
  rcases spinorVecB_coords ϕ with ⟨hb0, hb1, hb2⟩
  rw [inner_eq_sum_ofLp, Fin.sum_univ_three, ha0, ha1, ha2, hb0, hb1, hb2]; ring

/-- Orthogonality $\langle a, c \rangle = 0$ of the first and third spinor triad vectors. -/
@[simp, grind =]
theorem inner_spinorVecA_spinorVecC (ϕ : Fin 2 → ℂ) :
    ⟪spinorVecA ϕ, spinorVecC ϕ⟫ = 0 := by
  rcases spinorVecA_coords ϕ with ⟨ha0, ha1, ha2⟩
  rcases spinorVecC_coords ϕ with ⟨hc0, hc1, hc2⟩
  rw [inner_eq_sum_ofLp, Fin.sum_univ_three, ha0, ha1, ha2, hc0, hc1, hc2]; ring

/-- Orthogonality $\langle b, c \rangle = 0$ of the second and third spinor triad vectors. -/
@[simp, grind =]
theorem inner_spinorVecB_spinorVecC (ϕ : Fin 2 → ℂ) :
    ⟪spinorVecB ϕ, spinorVecC ϕ⟫ = 0 := by
  rcases spinorVecB_coords ϕ with ⟨hb0, hb1, hb2⟩
  rcases spinorVecC_coords ϕ with ⟨hc0, hc1, hc2⟩
  rw [inner_eq_sum_ofLp, Fin.sum_univ_three, hb0, hb1, hb2, hc0, hc1, hc2]; ring

/-- The Euclidean norm of `Papers.«arxiv-1212.6560».spinorVecA` equals
`Papers.«arxiv-1212.6560».spinorNormSq`. -/
@[simp, grind =]
theorem norm_spinorVecA (ϕ : Fin 2 → ℂ) : ‖spinorVecA ϕ‖ = spinorNormSq ϕ := by
  refine norm_eq_of_inner_self_eq_sq (spinorNormSq_nonneg ϕ) ?_
  rcases spinorVecA_coords ϕ with ⟨ha0, ha1, ha2⟩
  rw [inner_eq_sum_ofLp, Fin.sum_univ_three, ha0, ha1, ha2, spinorNormSq_coords]; ring

/-- The Euclidean norm of `Papers.«arxiv-1212.6560».spinorVecB` equals
`Papers.«arxiv-1212.6560».spinorNormSq`. -/
@[simp, grind =]
theorem norm_spinorVecB (ϕ : Fin 2 → ℂ) : ‖spinorVecB ϕ‖ = spinorNormSq ϕ := by
  refine norm_eq_of_inner_self_eq_sq (spinorNormSq_nonneg ϕ) ?_
  rcases spinorVecB_coords ϕ with ⟨hb0, hb1, hb2⟩
  rw [inner_eq_sum_ofLp, Fin.sum_univ_three, hb0, hb1, hb2, spinorNormSq_coords]; ring

/-- The Euclidean norm of `Papers.«arxiv-1212.6560».spinorVecC` equals
`Papers.«arxiv-1212.6560».spinorNormSq`. -/
@[simp, grind =]
theorem norm_spinorVecC (ϕ : Fin 2 → ℂ) : ‖spinorVecC ϕ‖ = spinorNormSq ϕ := by
  refine norm_eq_of_inner_self_eq_sq (spinorNormSq_nonneg ϕ) ?_
  rcases spinorVecC_coords ϕ with ⟨hc0, hc1, hc2⟩
  rw [inner_eq_sum_ofLp, Fin.sum_univ_three, hc0, hc1, hc2, spinorNormSq_coords]; ring

/-- Cross-product relation $a \times b = (\overline{\phi}^\top \phi) c$ for the triad vectors of a
spinor $\phi$. -/
theorem cross3_spinorVecA_spinorVecB (ϕ : Fin 2 → ℂ) :
    cross3 (spinorVecA ϕ) (spinorVecB ϕ) = spinorNormSq ϕ • spinorVecC ϕ := by
  rcases spinorVecA_coords ϕ with ⟨ha0, ha1, ha2⟩
  rcases spinorVecB_coords ϕ with ⟨hb0, hb1, hb2⟩
  rcases spinorVecC_coords ϕ with ⟨hc0, hc1, hc2⟩
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, cross3_apply_zero, PiLp.smul_apply, smul_eq_mul, ha1, ha2, hb1, hb2,
      hc0, spinorNormSq_coords]; ring
  · simp only [Fin.mk_one, cross3_apply_one, PiLp.smul_apply, smul_eq_mul, ha0, ha2, hb0, hb2,
      hc1, spinorNormSq_coords]; ring
  · simp only [Fin.reduceFinMk, cross3_apply_two, PiLp.smul_apply, smul_eq_mul, ha0, ha1, hb0, hb1,
      hc2, spinorNormSq_coords]; ring

/-- Scalar triple product $\langle a \times b, c \rangle = (\overline{\phi}^\top \phi)^3$ of the
spinor triad vectors. -/
theorem tripleProduct3_spinorVec (ϕ : Fin 2 → ℂ) :
    tripleProduct3 (spinorVecA ϕ) (spinorVecB ϕ) (spinorVecC ϕ) = spinorNormSq ϕ ^ 3 := by
  rw [tripleProduct3_eq_inner_cross3_left, cross3_spinorVecA_spinorVecB, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_spinorVecC]
  ring

/-- The spinor triad $(a, b, c)$ is positively oriented ($\langle a \times b, c \rangle > 0$) if
and only if $\phi \neq 0$. -/
theorem tripleProduct3_spinorVec_pos_iff {ϕ : Fin 2 → ℂ} :
    0 < tripleProduct3 (spinorVecA ϕ) (spinorVecB ϕ) (spinorVecC ϕ) ↔ ϕ ≠ 0 := by
  rw [tripleProduct3_spinorVec, ← spinorNormSq_pos_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by positivity⟩
  by_contra hle
  push Not at hle
  have h0 : spinorNormSq ϕ = 0 := le_antisymm hle (spinorNormSq_nonneg ϕ)
  simp [h0] at h

/-- A two-component spinor $\phi \in \mathbb{C}^2$ **represents the ordered triad**
$(a, b, c) \in (\mathbb{R}^3)^3$ if $\phi^\top \sigma \phi = a + i b$ and
$-\widehat{\phi}^\top \sigma \phi = c$. -/
def SpinorRepresentsTriad (ϕ : Fin 2 → ℂ) (a b c : ℝ³) : Prop :=
  spinorSigmaPairing ϕ ϕ = complexify3 a b ∧
    -spinorSigmaPairing (spinorMate ϕ) ϕ = complexify3 c 0

/-- Definitional unfolding of `Papers.«arxiv-1212.6560».SpinorRepresentsTriad`. -/
lemma spinorRepresentsTriad_def (ϕ : Fin 2 → ℂ) (a b c : ℝ³) :
    SpinorRepresentsTriad ϕ a b c ↔
      spinorSigmaPairing ϕ ϕ = complexify3 a b ∧
        -spinorSigmaPairing (spinorMate ϕ) ϕ = complexify3 c 0 := by rfl

@[simp, grind =]
theorem spinorRepresentsTriad_iff {ϕ : Fin 2 → ℂ} {a b c : ℝ³} :
    SpinorRepresentsTriad ϕ a b c ↔
      a = spinorVecA ϕ ∧ b = spinorVecB ϕ ∧ c = spinorVecC ϕ := by
  rw [spinorRepresentsTriad_def, spinorSigmaPairing_self_eq_complexify3,
    neg_spinorSigmaPairing_spinorMate_self_eq_complexify3, complexify3_eq_iff, complexify3_eq_iff]
  tauto

/-- Every spinor $\phi$ represents its own extracted triad
`(spinorVecA ϕ, spinorVecB ϕ, spinorVecC ϕ)`. -/
theorem spinorRepresentsTriad_spinorVec (ϕ : Fin 2 → ℂ) :
    SpinorRepresentsTriad ϕ (spinorVecA ϕ) (spinorVecB ϕ) (spinorVecC ϕ) := by simp

/-- Negating a spinor preserves triad representation: $-\phi$ represents $(a, b, c)$ if and only if
$\phi$ represents $(a, b, c)$. -/
theorem spinorRepresentsTriad_neg_iff {ϕ : Fin 2 → ℂ} {a b c : ℝ³} :
    SpinorRepresentsTriad (-ϕ) a b c ↔ SpinorRepresentsTriad ϕ a b c := by
  simp [spinorRepresentsTriad_iff]

/-- If a unit spinor ($\overline{\phi}^\top \phi = 1$) represents $(a, b, c)$, then both $(a, b, c)$
and its cyclic shift $(c, a, b)$ are right-handed orthonormal frames in $\mathbb{R}^3$. -/
theorem SpinorRepresentsTriad.isRightHandedFrame3_of_spinorNormSq_eq_one
    {ϕ : Fin 2 → ℂ} {a b c : ℝ³}
    (h : SpinorRepresentsTriad ϕ a b c) (hunit : spinorNormSq ϕ = 1) :
    IsRightHandedFrame3 a b c ∧ IsRightHandedFrame3 c a b := by
  rcases spinorRepresentsTriad_iff.mp h with ⟨rfl, rfl, rfl⟩
  have habc : IsRightHandedFrame3 (spinorVecA ϕ) (spinorVecB ϕ) (spinorVecC ϕ) :=
    (isRightHandedFrame3_iff _ _ _).mpr ⟨by simp [hunit], by simp [hunit],
      inner_spinorVecA_spinorVecB ϕ, by simp [cross3_spinorVecA_spinorVecB, hunit]⟩
  exact ⟨habc, (isRightHandedFrame3_iff _ _ _).mpr
    ⟨habc.norm_b, habc.norm_t, habc.inner_b_t, habc.cross3_b_t.symm⟩⟩

/-- **Two-to-one uniqueness of the spinor triad representation**: if $\phi$ and $\psi$ represent
the same ordered triad $(a, b, c)$, then $\psi = \phi$ or $\psi = -\phi$. -/
theorem spinorRepresentsTriad_eq_or_eq_neg {ϕ ψ : Fin 2 → ℂ} {a b c : ℝ³}
    (hϕ : SpinorRepresentsTriad ϕ a b c) (hψ : SpinorRepresentsTriad ψ a b c) :
    ψ = ϕ ∨ ψ = -ϕ :=
  spinorSigmaPairing_self_eq_iff.mp (hψ.1.trans hϕ.1.symm)

/-- If $(t, n, b)$ is a right-handed orthonormal frame and $\phi^\top \sigma \phi = n + i b$, then
$\phi$ automatically has unit Hermitian norm and represents $(n, b, t)$. -/
theorem spinorRepresentsTriad_and_normSq_eq_one_of_pairing
    {t n b : ℝ³} {ϕ : Fin 2 → ℂ} (hf : IsRightHandedFrame3 t n b)
    (hNB : spinorSigmaPairing ϕ ϕ = complexify3 n b) :
    SpinorRepresentsTriad ϕ n b t ∧ spinorNormSq ϕ = 1 := by
  have hAB : spinorVecA ϕ = n ∧ spinorVecB ϕ = b :=
    complexify3_eq_iff.mp ((spinorSigmaPairing_self_eq_complexify3 ϕ).symm.trans hNB)
  have hunit : spinorNormSq ϕ = 1 := by rw [← norm_spinorVecA, hAB.1, hf.norm_n]
  have hC : t = spinorVecC ϕ := by
    rw [← hf.cross3_n_b, ← hAB.1, ← hAB.2, cross3_spinorVecA_spinorVecB, hunit, one_smul]
  exact ⟨spinorRepresentsTriad_iff.mpr ⟨hAB.1.symm, hAB.2.symm, hC⟩, hunit⟩

private lemma isotropic_w_identities {z : Fin 3 → ℂ} (hiso : dotProduct z z = 0) :
    let w₁ := (z 0 - Complex.I * z 1) / 2
    let w₂ := (-z 0 - Complex.I * z 1) / 2
    w₁ - w₂ = z 0 ∧ Complex.I * (w₁ + w₂) = z 1 ∧ (4 : ℂ) * w₁ * w₂ = z 2 ^ 2 := by
  have hz : z 0 * z 0 + z 1 * z 1 + z 2 * z 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using hiso
  refine ⟨by ring, by linear_combination -z 1 * Complex.I_sq,
    by linear_combination -hz + z 1 ^ 2 * Complex.I_sq⟩

private lemma w_ne_zero_of_isRightHandedFrame3 {t n b : ℝ³} (hf : IsRightHandedFrame3 t n b) :
    (complexify3 n b 0 - Complex.I * complexify3 n b 1) / 2 ≠ 0 ∨
      (-complexify3 n b 0 - Complex.I * complexify3 n b 1) / 2 ≠ 0 := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hw1, hw2⟩
  have hiso : dotProduct (complexify3 n b) (complexify3 n b) = 0 := by
    simp [dotProduct_complexify3_self, hf.norm_n, hf.norm_b, hf.inner_n_b]
  rcases isotropic_w_identities hiso with ⟨hz0, hz1, hz2⟩
  have e0 : complexify3 n b 0 = 0 := by rw [← hz0, hw1, hw2, sub_zero]
  have e1 : complexify3 n b 1 = 0 := by rw [← hz1, hw1, hw2, add_zero, mul_zero]
  have e2 : complexify3 n b 2 = 0 := sq_eq_zero_iff.mp (by rw [← hz2, hw1]; ring)
  have hz_zero : complexify3 n b = complexify3 0 0 := by
    ext k; fin_cases k
    · simpa using e0
    · simpa using e1
    · simpa using e2
  have hn0 : n = 0 := (complexify3_eq_iff.mp hz_zero).1
  have h1 := hf.norm_n
  simp [hn0] at h1

private lemma pairing_of_sq_and_prod {z : Fin 3 → ℂ} {u v : ℂ}
    (hu : u ^ 2 = (z 0 - Complex.I * z 1) / 2)
    (hv : v ^ 2 = (-z 0 - Complex.I * z 1) / 2) (huv : u * v = -z 2 / 2) :
    spinorSigmaPairing ![u, v] ![u, v] = z := by
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, spinorSigmaPairing_apply_zero, cons_val_zero, cons_val_one]
    linear_combination hu - hv
  · simp only [Fin.mk_one, spinorSigmaPairing_apply_one, cons_val_zero, cons_val_one]
    linear_combination Complex.I * hu + Complex.I * hv - z 1 * Complex.I_sq
  · simp only [Fin.reduceFinMk, spinorSigmaPairing_apply_two, cons_val_zero, cons_val_one]
    linear_combination -2 * huv

private lemma sq_of_four_mul_eq_sq {a b c u : ℂ} (h4 : (4 : ℂ) * a * b = c ^ 2)
    (hu_ne : u ≠ 0) (hu_sq : u ^ 2 = a) : (-c / (2 * u)) ^ 2 = b := by
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (pow_ne_zero 2 hu_ne))
  calc
    (4 : ℂ) * u ^ 2 * (-c / (2 * u)) ^ 2 = ((2 * u) * (-c / (2 * u))) ^ 2 := by ring
    _ = c ^ 2 := by rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hu_ne)]; ring
    _ = (4 : ℂ) * u ^ 2 * b := by linear_combination -h4 + (4 : ℂ) * b * hu_sq.symm

private lemma pairing_of_sq_first {z : Fin 3 → ℂ} {u : ℂ}
    (hiso : dotProduct z z = 0) (hu_ne : u ≠ 0)
    (hu_sq : u ^ 2 = (z 0 - Complex.I * z 1) / 2) :
    spinorSigmaPairing ![u, -z 2 / (2 * u)] ![u, -z 2 / (2 * u)] = z := by
  refine pairing_of_sq_and_prod hu_sq
    (sq_of_four_mul_eq_sq (isotropic_w_identities hiso).2.2 hu_ne hu_sq) ?_
  calc
    u * (-z 2 / (2 * u)) = (2 * u * (-z 2 / (2 * u))) / 2 := by ring
    _ = -z 2 / 2 := by rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hu_ne)]

private lemma pairing_of_sq_second {z : Fin 3 → ℂ} {v : ℂ}
    (hiso : dotProduct z z = 0) (hv_ne : v ≠ 0)
    (hv_sq : v ^ 2 = (-z 0 - Complex.I * z 1) / 2) :
    spinorSigmaPairing ![-z 2 / (2 * v), v] ![-z 2 / (2 * v), v] = z := by
  have h4swap : (4 : ℂ) * ((-z 0 - Complex.I * z 1) / 2) * ((z 0 - Complex.I * z 1) / 2) =
      z 2 ^ 2 := by linear_combination (isotropic_w_identities hiso).2.2
  refine pairing_of_sq_and_prod (sq_of_four_mul_eq_sq h4swap hv_ne hv_sq) hv_sq ?_
  calc
    (-z 2 / (2 * v)) * v = (2 * v * (-z 2 / (2 * v))) / 2 := by ring
    _ = -z 2 / 2 := by rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hv_ne)]

private lemma cexp_half_log_sq {w : ℂ} (hw : w ≠ 0) :
    Complex.exp (Complex.log w / 2) ≠ 0 ∧ Complex.exp (Complex.log w / 2) ^ 2 = w :=
  ⟨Complex.exp_ne_zero _, by rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hw]⟩

/-- Every right-handed orthonormal frame $(t, n, b)$ in $\mathbb{R}^3$ is represented as the triad
$(n, b, t)$ by a unit spinor $\phi \in \mathbb{C}^2$ ($\overline{\phi}^\top \phi = 1$). -/
theorem exists_spinorRepresentsTriad_of_isRightHandedFrame3 {t n b : ℝ³}
    (hf : IsRightHandedFrame3 t n b) :
    ∃ ϕ : Fin 2 → ℂ, SpinorRepresentsTriad ϕ n b t ∧ spinorNormSq ϕ = 1 := by
  have hiso : dotProduct (complexify3 n b) (complexify3 n b) = 0 := by
    simp [dotProduct_complexify3_self, hf.norm_n, hf.norm_b, hf.inner_n_b]
  rcases w_ne_zero_of_isRightHandedFrame3 hf with hw1 | hw2
  · let u := Complex.exp (Complex.log ((complexify3 n b 0 - Complex.I * complexify3 n b 1) / 2) / 2)
    rcases cexp_half_log_sq hw1 with ⟨hu_ne, hu_sq⟩
    exact ⟨![u, -complexify3 n b 2 / (2 * u)],
      spinorRepresentsTriad_and_normSq_eq_one_of_pairing hf (pairing_of_sq_first hiso hu_ne hu_sq)⟩
  · let v :=
      Complex.exp (Complex.log ((-complexify3 n b 0 - Complex.I * complexify3 n b 1) / 2) / 2)
    rcases cexp_half_log_sq hw2 with ⟨hv_ne, hv_sq⟩
    exact ⟨![-complexify3 n b 2 / (2 * v), v],
      spinorRepresentsTriad_and_normSq_eq_one_of_pairing hf (pairing_of_sq_second hiso hv_ne hv_sq)⟩

private lemma isRightHandedFrame3_inv_norm_smul {a b c : ℝ³}
    (hab : ⟪a, b⟫ = 0) (hac : ⟪a, c⟫ = 0) (hbc : ⟪b, c⟫ = 0)
    (hnorm_ab : ‖a‖ = ‖b‖) (hnorm_bc : ‖b‖ = ‖c‖) (hdet : 0 < tripleProduct3 a b c) :
    0 < ‖a‖ ∧ IsRightHandedFrame3 (‖a‖⁻¹ • c) (‖a‖⁻¹ • a) (‖a‖⁻¹ • b) := by
  have ha_ne : a ≠ 0 := by rintro rfl; simp at hdet
  have hr : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  have hnc : ‖c‖ = ‖a‖ := (hnorm_ab.trans hnorm_bc).symm
  have ht_norm : ‖‖a‖⁻¹ • c‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hnc, inv_mul_cancel₀ hr.ne']
  have hn_norm : ‖‖a‖⁻¹ • a‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hm_norm : ‖‖a‖⁻¹ • b‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← hnorm_ab, inv_mul_cancel₀ hr.ne']
  have htn : ⟪‖a‖⁻¹ • c, ‖a‖⁻¹ • a⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, hac, mul_zero, mul_zero]
  have htm : ⟪‖a‖⁻¹ • c, ‖a‖⁻¹ • b⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, hbc, mul_zero, mul_zero]
  have hnm : ⟪‖a‖⁻¹ • a, ‖a‖⁻¹ • b⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, hab, mul_zero, mul_zero]
  have haux : IsRightHandedFrame3 (‖a‖⁻¹ • c) (‖a‖⁻¹ • a)
      (cross3 (‖a‖⁻¹ • c) (‖a‖⁻¹ • a)) :=
    (isRightHandedFrame3_iff _ _ _).mpr ⟨ht_norm, hn_norm, htn, rfl⟩
  have hexp := haux.eq_inner_smul_add (‖a‖⁻¹ • b)
  simp only [htm, hnm, zero_smul, zero_add] at hexp
  have htp_pos : 0 < ⟪cross3 (‖a‖⁻¹ • c) (‖a‖⁻¹ • a), ‖a‖⁻¹ • b⟫ := by
    rw [← tripleProduct3_eq_inner_cross3_left, tripleProduct3_cyclic,
      tripleProduct3_smul_left, tripleProduct3_smul_mid, tripleProduct3_smul_right]
    positivity
  have htp_eq_one : ⟪cross3 (‖a‖⁻¹ • c) (‖a‖⁻¹ • a), ‖a‖⁻¹ • b⟫ = 1 := by
    have hn1 := congrArg norm hexp
    rw [hm_norm, norm_smul, haux.norm_b, mul_one, Real.norm_eq_abs, abs_of_pos htp_pos] at hn1
    exact hn1.symm
  rw [htp_eq_one, one_smul] at hexp
  exact ⟨hr, (isRightHandedFrame3_iff _ _ _).mpr ⟨ht_norm, hn_norm, htn, hexp⟩⟩

/-- **Converse spinor existence**: for any mutually orthogonal vectors $a, b, c \in \mathbb{R}^3$ of
equal magnitude satisfying $\langle a \times b, c \rangle > 0$, there exists a spinor
$\phi \in \mathbb{C}^2$ representing $(a, b, c)$. -/
theorem exists_spinorRepresentsTriad {a b c : ℝ³}
    (hab : ⟪a, b⟫ = 0) (hac : ⟪a, c⟫ = 0) (hbc : ⟪b, c⟫ = 0)
    (hnorm_ab : ‖a‖ = ‖b‖) (hnorm_bc : ‖b‖ = ‖c‖) (hdet : 0 < tripleProduct3 a b c) :
    ∃ ϕ : Fin 2 → ℂ, SpinorRepresentsTriad ϕ a b c := by
  rcases isRightHandedFrame3_inv_norm_smul hab hac hbc hnorm_ab hnorm_bc hdet with ⟨hr, hframe⟩
  rcases exists_spinorRepresentsTriad_of_isRightHandedFrame3 hframe with ⟨ϕ₀, hrep₀, -⟩
  refine ⟨(Real.sqrt ‖a‖ : ℂ) • ϕ₀, ?_⟩
  have hsq : ((Real.sqrt ‖a‖ : ℂ) * (Real.sqrt ‖a‖ : ℂ)) = (‖a‖ : ℂ) := by
    norm_cast; exact Real.mul_self_sqrt hr.le
  have hne : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [spinorRepresentsTriad_def] at hrep₀ ⊢
  constructor
  · rw [spinorSigmaPairing_smul_left, spinorSigmaPairing_smul_right, smul_smul, hsq, hrep₀.1]
    ext k
    simp only [Pi.smul_apply, complexify3_apply, PiLp.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_inv]
    field_simp [hne]
  · rw [spinorMate_smul, Complex.star_def, Complex.conj_ofReal, spinorSigmaPairing_smul_left,
      spinorSigmaPairing_smul_right, smul_smul, hsq, ← smul_neg, hrep₀.2]
    ext k
    simp only [Pi.smul_apply, complexify3_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_zero, mul_zero, add_zero]
    field_simp [hne]

/-- Cyclic permutations $(a, b, c)$, $(b, c, a)$, and $(c, a, b)$ of a positively oriented
equal-norm orthogonal triad admit pairwise distinct spinor representatives. -/
theorem exists_spinorRepresentsTriad_cyclic {a b c : ℝ³}
    (hab : ⟪a, b⟫ = 0) (hac : ⟪a, c⟫ = 0) (hbc : ⟪b, c⟫ = 0)
    (hnorm_ab : ‖a‖ = ‖b‖) (hnorm_bc : ‖b‖ = ‖c‖) (hdet : 0 < tripleProduct3 a b c) :
    ∃ ϕ₁ ϕ₂ ϕ₃ : Fin 2 → ℂ,
      SpinorRepresentsTriad ϕ₁ a b c ∧
      SpinorRepresentsTriad ϕ₂ b c a ∧
      SpinorRepresentsTriad ϕ₃ c a b ∧
      ϕ₁ ≠ ϕ₂ ∧ ϕ₂ ≠ ϕ₃ ∧ ϕ₁ ≠ ϕ₃ := by
  have hba : ⟪b, a⟫ = 0 := by rw [real_inner_comm, hab]
  have hca : ⟪c, a⟫ = 0 := by rw [real_inner_comm, hac]
  have hcb : ⟪c, b⟫ = 0 := by rw [real_inner_comm, hbc]
  have hnorm_ca : ‖c‖ = ‖a‖ := (hnorm_ab.trans hnorm_bc).symm
  have hdet_bca : 0 < tripleProduct3 b c a := by rwa [← tripleProduct3_cyclic]
  have hdet_cab : 0 < tripleProduct3 c a b := by rwa [← tripleProduct3_cyclic]
  rcases exists_spinorRepresentsTriad hab hac hbc hnorm_ab hnorm_bc hdet with ⟨ϕ₁, h₁⟩
  rcases exists_spinorRepresentsTriad hbc hba hca hnorm_bc hnorm_ca hdet_bca with ⟨ϕ₂, h₂⟩
  rcases exists_spinorRepresentsTriad hca hcb hab hnorm_ca hnorm_ab hdet_cab with ⟨ϕ₃, h₃⟩
  have hne : ∀ {u v : ℝ³}, ⟪u, v⟫ = 0 → u ≠ 0 → u ≠ v := by
    intro u v huv hu heq
    rw [← heq, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at huv
    exact hu huv
  have ha0 : a ≠ 0 := by rintro rfl; simp at hdet
  have hb0 : b ≠ 0 := by rintro rfl; simp at hdet
  refine ⟨ϕ₁, ϕ₂, ϕ₃, h₁, h₂, h₃, ?_, ?_, ?_⟩
  · rintro rfl
    exact hne hab ha0
      ((spinorRepresentsTriad_iff.mp h₁).1.trans (spinorRepresentsTriad_iff.mp h₂).1.symm)
  · rintro rfl
    exact hne hbc hb0
      ((spinorRepresentsTriad_iff.mp h₂).1.trans (spinorRepresentsTriad_iff.mp h₃).1.symm)
  · rintro rfl
    exact hne hac ha0
      ((spinorRepresentsTriad_iff.mp h₁).1.trans (spinorRepresentsTriad_iff.mp h₃).1.symm)

private lemma dotProduct_star_spinorMate (ϕ : Fin 2 → ℂ) :
    dotProduct (star ϕ) (spinorMate ϕ) = 0 ∧ dotProduct (star (spinorMate ϕ)) ϕ = 0 := by
  constructor
  · simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, spinorMate_apply_zero,
      spinorMate_apply_one]; ring
  · simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, spinorMate_apply_zero,
      spinorMate_apply_one, star_neg, star_star]; ring

/-- For any nonzero spinor $\phi \in \mathbb{C}^2$, the pair $(\phi, \widehat{\phi})$ is linearly
independent over $\mathbb{C}$. -/
theorem linearIndependent_spinor_spinorMate {ϕ : Fin 2 → ℂ} (hϕ : ϕ ≠ 0) :
    LinearIndependent ℂ ![ϕ, spinorMate ϕ] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  have hr : (spinorNormSq ϕ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (spinorNormSq_pos_iff.mpr hϕ).ne'
  rcases dotProduct_star_spinorMate ϕ with ⟨horth1, horth2⟩
  have hc0 : c 0 = 0 := by
    have h0 := congrArg (dotProduct (star ϕ)) hc
    simp only [cons_val_zero, cons_val_one, dotProduct_add, dotProduct_smul, dotProduct_zero,
      smul_eq_mul, ← coe_spinorNormSq_eq_dotProduct_star, horth1, mul_zero, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right hr
  have hc1 : c 1 = 0 := by
    have h1 := congrArg (dotProduct (star (spinorMate ϕ))) hc
    simp only [cons_val_zero, cons_val_one, dotProduct_add, dotProduct_smul, dotProduct_zero,
      smul_eq_mul, ← coe_spinorNormSq_eq_dotProduct_star, spinorNormSq_spinorMate, horth2,
      mul_zero, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_right hr
  intro i; fin_cases i
  · exact hc0
  · exact hc1

/-- For any nonzero spinor $\phi \in \mathbb{C}^2$, every spinor $\psi \in \mathbb{C}^2$ admits a
unique expansion $\psi = g \phi + h \widehat{\phi}$ with $(g, h) \in \mathbb{C}^2$. -/
theorem existsUnique_smul_add_smul_spinorMate {ϕ : Fin 2 → ℂ} (hϕ : ϕ ≠ 0) (ψ : Fin 2 → ℂ) :
    ∃! gh : ℂ × ℂ, ψ = gh.1 • ϕ + gh.2 • spinorMate ϕ := by
  have hr : (spinorNormSq ϕ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (spinorNormSq_pos_iff.mpr hϕ).ne'
  refine ⟨(dotProduct (star ϕ) ψ / (spinorNormSq ϕ : ℂ),
      dotProduct (star (spinorMate ϕ)) ψ / (spinorNormSq ϕ : ℂ)), ?_, ?_⟩
  · have hrs : star (ϕ 0) * ϕ 0 + star (ϕ 1) * ϕ 1 ≠ 0 := by
      simpa [coe_spinorNormSq_eq_dotProduct_star, dotProduct, Fin.sum_univ_two] using hr
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
        Fin.sum_univ_two, Pi.star_apply, spinorMate_apply_zero, spinorMate_apply_one,
        star_neg, star_star, coe_spinorNormSq_eq_dotProduct_star]
      field_simp [hrs]; ring
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
        Fin.sum_univ_two, Pi.star_apply, spinorMate_apply_zero, spinorMate_apply_one,
        star_neg, star_star, coe_spinorNormSq_eq_dotProduct_star]
      field_simp [hrs]; ring
  · rintro ⟨g, h⟩ hgh
    rcases dotProduct_star_spinorMate ϕ with ⟨horth1, horth2⟩
    have hg : g = dotProduct (star ϕ) ψ / (spinorNormSq ϕ : ℂ) := by
      have h0 := congrArg (dotProduct (star ϕ)) hgh
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul,
        ← coe_spinorNormSq_eq_dotProduct_star, horth1, mul_zero, add_zero] at h0
      rw [h0, mul_div_cancel_right₀ _ hr]
    have hh : h = dotProduct (star (spinorMate ϕ)) ψ / (spinorNormSq ϕ : ℂ) := by
      have h1 := congrArg (dotProduct (star (spinorMate ϕ))) hgh
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul,
        ← coe_spinorNormSq_eq_dotProduct_star, spinorNormSq_spinorMate, horth2,
        mul_zero, zero_add] at h1
      rw [h1, mul_div_cancel_right₀ _ hr]
    exact Prod.ext hg hh

end SpinorNormAndTriad

section SpinorFrenetEquivalence

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma complexify3_re_im (g : Fin 3 → ℂ) :
    complexify3 (toLp 2 fun k ↦ (g k).re) (toLp 2 fun k ↦ (g k).im) = g := by
  ext k; apply Complex.ext <;> simp

private lemma hasDerivAt_complexify3_iff {a b : ℝ → ℝ³} {a' b' : ℝ³} {s : ℝ} :
    HasDerivAt (fun r ↦ complexify3 (a r) (b r)) (complexify3 a' b') s ↔
      HasDerivAt a a' s ∧ HasDerivAt b b' s := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ hasDerivAt_complexify3 ha hb⟩
  have hk := hasDerivAt_pi.mp h
  constructor <;> rw [hasDerivAt_euclidean3_iff] <;> intro k
  · simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hk k)
  · simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hk k)

/-- **Leibniz rule** (`HasDerivAt` form) for the bilinear spinor pairing
`Papers.«arxiv-1212.6560».spinorSigmaPairing`. -/
theorem hasDerivAt_spinorSigmaPairing {ψ ϕ : ℝ → (Fin 2 → ℂ)} {ψ' ϕ' : Fin 2 → ℂ} {s : ℝ}
    (hψ : HasDerivAt ψ ψ' s) (hϕ : HasDerivAt ϕ ϕ' s) :
    HasDerivAt (fun r ↦ spinorSigmaPairing (ψ r) (ϕ r))
      (spinorSigmaPairing ψ' (ϕ s) + spinorSigmaPairing (ψ s) ϕ') s := by
  have hψi := hasDerivAt_pi.mp hψ
  have hϕi := hasDerivAt_pi.mp hϕ
  rw [hasDerivAt_pi]
  intro k
  fin_cases k
  · simp only [Fin.zero_eta, Pi.add_apply, spinorSigmaPairing_apply_zero]
    exact (((hψi 0).mul (hϕi 0)).sub ((hψi 1).mul (hϕi 1))).congr_deriv (by ring)
  · simp only [Fin.mk_one, Pi.add_apply, spinorSigmaPairing_apply_one]
    exact ((((hψi 0).mul (hϕi 0)).add ((hψi 1).mul (hϕi 1))).const_mul Complex.I).congr_deriv
      (by ring)
  · simp only [Fin.reduceFinMk, Pi.add_apply, spinorSigmaPairing_apply_two]
    exact ((((hψi 0).mul (hϕi 1)).add ((hψi 1).mul (hϕi 0))).neg).congr_deriv (by ring)

/-- **Leibniz rule** for the quadratic isotropic map $\phi \mapsto \phi^\top \sigma \phi$:
$\frac{d}{ds}(\phi^\top \sigma \phi) = (\phi')^\top \sigma \phi + \phi^\top \sigma \phi'$. -/
theorem hasDerivAt_spinorSigmaPairing_self {ϕ : ℝ → (Fin 2 → ℂ)} {ϕ' : Fin 2 → ℂ} {s : ℝ}
    (hϕ : HasDerivAt ϕ ϕ' s) :
    HasDerivAt (fun r ↦ spinorSigmaPairing (ϕ r) (ϕ r))
      (spinorSigmaPairing ϕ' (ϕ s) + spinorSigmaPairing (ϕ s) ϕ') s :=
  hasDerivAt_spinorSigmaPairing hϕ hϕ

/-- By symmetry of $\sigma$, $(\phi')^\top \sigma \phi + \phi^\top \sigma \phi' =
2 \phi^\top \sigma \phi'$. -/
theorem spinorSigmaPairing_add_comm_eq_two_smul (ϕ ϕ' : Fin 2 → ℂ) :
    spinorSigmaPairing ϕ' ϕ + spinorSigmaPairing ϕ ϕ' = (2 : ℂ) • spinorSigmaPairing ϕ ϕ' := by
  rw [spinorSigmaPairing_comm ϕ' ϕ, ← two_smul ℂ]

/-- **Leibniz rule** for the real-vector pairing
$r \mapsto -\widehat{\phi(r)}^\top \sigma \phi(r)$. -/
theorem hasDerivAt_neg_spinorSigmaPairing_spinorMate_self
    {ϕ : ℝ → (Fin 2 → ℂ)} {ϕ' : Fin 2 → ℂ} {s : ℝ} (hϕ : HasDerivAt ϕ ϕ' s) :
    HasDerivAt (fun r ↦ -spinorSigmaPairing (spinorMate (ϕ r)) (ϕ r))
      (-spinorSigmaPairing (spinorMate ϕ') (ϕ s) -
        spinorSigmaPairing (spinorMate (ϕ s)) ϕ') s :=
  ((hasDerivAt_spinorSigmaPairing (hasDerivAt_spinorMate hϕ) hϕ).neg).congr_deriv
    (by ext k; simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Function.comp_apply]; ring)

/-- If $\phi$ is differentiable at $s$ and represents the triad $(N, B, T)$ on a neighborhood of
$s$, then $T$, $N$, and $B$ are automatically differentiable at $s$. -/
theorem differentiableAt_triad_of_spinorRepresentsTriad {T N B : ℝ → ℝ³}
    {ϕ : ℝ → (Fin 2 → ℂ)} {s : ℝ}
    (hϕ : DifferentiableAt ℝ ϕ s)
    (hrep : ∀ᶠ r in nhds s, SpinorRepresentsTriad (ϕ r) (N r) (B r) (T r)) :
    DifferentiableAt ℝ T s ∧ DifferentiableAt ℝ N s ∧ DifferentiableAt ℝ B s := by
  have hAB_ev : (fun r ↦ complexify3 (N r) (B r)) =ᶠ[nhds s]
      (fun r ↦ spinorSigmaPairing (ϕ r) (ϕ r)) := hrep.mono fun r hr ↦ hr.1.symm
  have hC_ev : (fun r ↦ complexify3 (T r) 0) =ᶠ[nhds s]
      (fun r ↦ -spinorSigmaPairing (spinorMate (ϕ r)) (ϕ r)) := hrep.mono fun r hr ↦ hr.2.symm
  have hAB := hasDerivAt_complexify3_iff.mp
    (hAB_ev.hasDerivAt_iff.mpr ((hasDerivAt_spinorSigmaPairing_self hϕ.hasDerivAt).congr_deriv
      (complexify3_re_im _).symm))
  have hC := hasDerivAt_complexify3_iff.mp
    (hC_ev.hasDerivAt_iff.mpr
      ((hasDerivAt_neg_spinorSigmaPairing_spinorMate_self hϕ.hasDerivAt).congr_deriv
        (complexify3_re_im _).symm))
  exact ⟨hC.1.differentiableAt, hAB.1.differentiableAt, hAB.2.differentiableAt⟩

private lemma complexify3_frenet_rhs (t n b : ℝ³) (κ ω : ℝ) :
    complexify3 ((-κ) • t + ω • b) ((-ω) • n) =
      (-(κ : ℂ)) • complexify3 t 0 - (Complex.I * (ω : ℂ)) • complexify3 n b := by
  ext k
  simp only [complexify3_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_zero, mul_zero,
    add_zero, Pi.sub_apply, Pi.smul_apply]
  linear_combination (ω : ℂ) * (b.ofLp k : ℂ) * Complex.I_sq

private lemma two_smul_pairing_basis (n b t : ℝ³) (ϕ : Fin 2 → ℂ)
    (hs : SpinorRepresentsTriad ϕ n b t) (g h : ℂ) :
    (2 : ℂ) • spinorSigmaPairing ϕ (g • ϕ + h • spinorMate ϕ) =
      ((2 : ℂ) * g) • complexify3 n b - ((2 : ℂ) * h) • complexify3 t 0 := by
  rw [spinorSigmaPairing_add_right, spinorSigmaPairing_smul_right, spinorSigmaPairing_smul_right,
    spinorSigmaPairing_comm ϕ (spinorMate ϕ), hs.1, smul_add, smul_smul, smul_smul]
  have hT : spinorSigmaPairing (spinorMate ϕ) ϕ = -complexify3 t 0 := by rw [← hs.2, neg_neg]
  rw [hT, smul_neg, sub_eq_add_neg]

private lemma mate_pairing_frenet_rhs (n b t : ℝ³) (ϕ : Fin 2 → ℂ)
    (hs : SpinorRepresentsTriad ϕ n b t) (κ ω : ℝ) :
    -spinorSigmaPairing
        (spinorMate ((-(Complex.I * ((ω : ℂ) / 2))) • ϕ + ((κ : ℂ) / 2) • spinorMate ϕ)) ϕ -
      spinorSigmaPairing (spinorMate ϕ)
        ((-(Complex.I * ((ω : ℂ) / 2))) • ϕ + ((κ : ℂ) / 2) • spinorMate ϕ) =
      complexify3 (κ • n) 0 := by
  have hpair_mm : -spinorSigmaPairing (spinorMate ϕ) (spinorMate ϕ) = complexify3 n (-b) := by
    rw [← star_spinorSigmaPairing, hs.1, star_complexify3]
  simp only [spinorMate_add, spinorMate_smul, spinorMate_spinorMate, smul_neg, star_neg,
    star_mul', star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, map_ofNat,
    neg_mul, neg_neg, spinorSigmaPairing_add_left, spinorSigmaPairing_add_right,
    spinorSigmaPairing_smul_left, spinorSigmaPairing_smul_right, spinorSigmaPairing_neg_left,
    spinorSigmaPairing_comm (spinorMate ϕ) ϕ]
  ext k
  have h1 := congrFun hs.1 k
  have h2 := congrFun hpair_mm k
  simp only [Pi.neg_apply] at h2
  have hneg_mm : spinorSigmaPairing (spinorMate ϕ) (spinorMate ϕ) k = -complexify3 n (-b) k := by
    linear_combination -h2
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, hneg_mm,
    complexify3_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_zero, mul_zero, add_zero]
  ring

/-- **`HasDerivAt` equivalence between the Frenet frame equations and the spinor Frenet equation**:
if $\phi$ has derivative $\phi'$ at $s$, represents $(N, B, T)$ on a neighborhood of $s$, and has
unit Hermitian norm at $s$, then $(T, N, B)$ has derivatives $(\kappa N, -\kappa T + \omega B,
-\omega N)$ at $s$ if and only if $\phi' = -\frac{i \omega}{2} \phi(s) +
\frac{\kappa}{2} \widehat{\phi(s)}$. -/
theorem frenet_hasDerivAt_iff_spinor_hasDerivAt {T N B : ℝ → ℝ³}
    {ϕ : ℝ → (Fin 2 → ℂ)} {ϕ' : Fin 2 → ℂ} {s κ ω : ℝ}
    (hϕ : HasDerivAt ϕ ϕ' s)
    (hrep : ∀ᶠ r in nhds s, SpinorRepresentsTriad (ϕ r) (N r) (B r) (T r))
    (hunit : spinorNormSq (ϕ s) = 1) :
    (HasDerivAt T (κ • N s) s ∧
        HasDerivAt N ((-κ) • T s + ω • B s) s ∧
        HasDerivAt B ((-ω) • N s) s) ↔
      ϕ' = (-(Complex.I * ((ω : ℂ) / 2))) • ϕ s + ((κ : ℂ) / 2) • spinorMate (ϕ s) := by
  have hs : SpinorRepresentsTriad (ϕ s) (N s) (B s) (T s) := hrep.self_of_nhds
  have hframe : IsRightHandedFrame3 (T s) (N s) (B s) :=
    (hs.isRightHandedFrame3_of_spinorNormSq_eq_one hunit).2
  have hϕ_ne : ϕ s ≠ 0 := by
    rintro h0
    rw [h0, spinorNormSq_eq_zero_iff.mpr rfl] at hunit
    norm_num at hunit
  have hAB_ev : (fun r ↦ complexify3 (N r) (B r)) =ᶠ[nhds s]
      (fun r ↦ spinorSigmaPairing (ϕ r) (ϕ r)) := hrep.mono fun r hr ↦ hr.1.symm
  have hC_ev : (fun r ↦ complexify3 (T r) 0) =ᶠ[nhds s]
      (fun r ↦ -spinorSigmaPairing (spinorMate (ϕ r)) (ϕ r)) := hrep.mono fun r hr ↦ hr.2.symm
  have hAB_deriv : HasDerivAt (fun r ↦ complexify3 (N r) (B r))
      ((2 : ℂ) • spinorSigmaPairing (ϕ s) ϕ') s :=
    hAB_ev.hasDerivAt_iff.mpr ((hasDerivAt_spinorSigmaPairing_self hϕ).congr_deriv
      (spinorSigmaPairing_add_comm_eq_two_smul (ϕ s) ϕ'))
  have hC_deriv : HasDerivAt (fun r ↦ complexify3 (T r) 0)
      (-spinorSigmaPairing (spinorMate ϕ') (ϕ s) -
        spinorSigmaPairing (spinorMate (ϕ s)) ϕ') s :=
    hC_ev.hasDerivAt_iff.mpr (hasDerivAt_neg_spinorSigmaPairing_spinorMate_self hϕ)
  constructor
  · intro hfrenet
    have heq_NB : (2 : ℂ) • spinorSigmaPairing (ϕ s) ϕ' =
        complexify3 ((-κ) • T s + ω • B s) ((-ω) • N s) :=
      hAB_deriv.unique (hasDerivAt_complexify3 hfrenet.2.1 hfrenet.2.2)
    rcases (existsUnique_smul_add_smul_spinorMate hϕ_ne ϕ').exists with ⟨⟨g, h⟩, hgh⟩
    rw [hgh, two_smul_pairing_basis (N s) (B s) (T s) (ϕ s) hs g h,
      complexify3_frenet_rhs] at heq_NB
    rcases spinor_coeff_eq_of_frenet_comb hframe heq_NB with ⟨rfl, rfl⟩
    exact hgh
  · intro hϕ'_eq
    have hNB_target : (2 : ℂ) • spinorSigmaPairing (ϕ s) ϕ' =
        complexify3 ((-κ) • T s + ω • B s) ((-ω) • N s) := by
      rw [hϕ'_eq, two_smul_pairing_basis (N s) (B s) (T s) (ϕ s) hs, complexify3_frenet_rhs]
      ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hC_target : -spinorSigmaPairing (spinorMate ϕ') (ϕ s) -
        spinorSigmaPairing (spinorMate (ϕ s)) ϕ' = complexify3 (κ • N s) 0 := by
      rw [hϕ'_eq]; exact mate_pairing_frenet_rhs (N s) (B s) (T s) (ϕ s) hs κ ω
    rw [hNB_target] at hAB_deriv
    rw [hC_target] at hC_deriv
    rcases hasDerivAt_complexify3_iff.mp hAB_deriv with ⟨hN, hB⟩
    rcases hasDerivAt_complexify3_iff.mp hC_deriv with ⟨hT, -⟩
    exact ⟨hT, hN, hB⟩

/-- **Bidirectional Spinor–Frenet differential equivalence** (`deriv` form): for a curve $\phi$ of
two-component spinors differentiable at $s$ that represents the triad $(N, B, T)$ on a neighborhood
of $s$ and satisfies $\overline{\phi(s)}^\top \phi(s) = 1$, the Frenet-type frame system
$T'(s) = \kappa N(s)$, $N'(s) = -\kappa T(s) + \omega B(s)$, $B'(s) = -\omega N(s)$ holds if and
only if $\phi'(s) = -\frac{i \omega}{2} \phi(s) + \frac{\kappa}{2} \widehat{\phi(s)}$. -/
theorem frenet_deriv_iff_spinor_deriv {T N B : ℝ → ℝ³}
    {ϕ : ℝ → (Fin 2 → ℂ)} {s κ ω : ℝ}
    (hϕ : DifferentiableAt ℝ ϕ s)
    (hrep : ∀ᶠ r in nhds s, SpinorRepresentsTriad (ϕ r) (N r) (B r) (T r))
    (hunit : spinorNormSq (ϕ s) = 1) :
    (deriv T s = κ • N s ∧
        deriv N s = (-κ) • T s + ω • B s ∧
        deriv B s = (-ω) • N s) ↔
      deriv ϕ s = (-(Complex.I * ((ω : ℂ) / 2))) • ϕ s + ((κ : ℂ) / 2) • spinorMate (ϕ s) := by
  rcases differentiableAt_triad_of_spinorRepresentsTriad hϕ hrep with ⟨hdT, hdN, hdB⟩
  rw [← frenet_hasDerivAt_iff_spinor_hasDerivAt hϕ.hasDerivAt hrep hunit]
  exact ⟨fun ⟨eT, eN, eB⟩ ↦ ⟨eT ▸ hdT.hasDerivAt, eN ▸ hdN.hasDerivAt, eB ▸ hdB.hasDerivAt⟩,
    fun ⟨hT, hN, hB⟩ ↦ ⟨hT.deriv, hN.deriv, hB.deriv⟩⟩

private lemma exists_contDiffAt_sq_eq {w : ℝ → ℂ} {m : WithTop ℕ∞} {s₀ : ℝ}
    (hw : ContDiffAt ℝ m w s₀) (hw0 : w s₀ ≠ 0) :
    ∃ u : ℝ → ℂ, ContDiffAt ℝ m u s₀ ∧ u s₀ ≠ 0 ∧ ∀ᶠ s in nhds s₀, u s ≠ 0 ∧ u s ^ 2 = w s := by
  let c₀ : ℂ := Complex.exp (Complex.log (w s₀) / 2)
  let q : ℝ → ℂ := fun s ↦ w s * (w s₀)⁻¹
  let u : ℝ → ℂ := fun s ↦ c₀ * Complex.exp ((1 / 2 : ℂ) * Complex.log (q s))
  have hc₀_sq : c₀ ^ 2 = w s₀ := (cexp_half_log_sq hw0).2
  have hq0 : q s₀ = 1 := mul_inv_cancel₀ hw0
  have hq_slit : q s₀ ∈ Complex.slitPlane := hq0.symm ▸ Complex.one_mem_slitPlane
  have hlog_cd : ContDiffAt ℝ m (fun s ↦ Complex.log (q s)) s₀ :=
    ((Complex.contDiffAt_log hq_slit).restrict_scalars ℝ).comp s₀ (hw.mul contDiffAt_const)
  have hu_cd : ContDiffAt ℝ m u s₀ :=
    contDiffAt_const.mul
      ((Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt.comp s₀ (contDiffAt_const.mul hlog_cd))
  have hev : ∀ᶠ s in nhds s₀, u s ≠ 0 ∧ u s ^ 2 = w s := by
    filter_upwards [hw.continuousAt.eventually_ne hw0] with s hws
    have hqs : q s ≠ 0 := mul_ne_zero hws (inv_ne_zero hw0)
    refine ⟨mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _), ?_⟩
    calc
      u s ^ 2 = c₀ ^ 2 * Complex.exp ((1 / 2 : ℂ) * Complex.log (q s) +
          (1 / 2 : ℂ) * Complex.log (q s)) := by
        simp only [u, mul_pow, sq (Complex.exp _), ← Complex.exp_add]
      _ = w s₀ * Complex.exp (Complex.log (q s)) := by rw [hc₀_sq]; congr 2; ring
      _ = w s₀ * (w s * (w s₀)⁻¹) := by rw [Complex.exp_log hqs]
      _ = w s := by rw [mul_comm (w s), ← mul_assoc, mul_inv_cancel₀ hw0, one_mul]
  exact ⟨u, hu_cd, hev.self_of_nhds.1, hev⟩

private lemma contDiffAt_div_two_mul {num u : ℝ → ℂ} {m : WithTop ℕ∞} {s₀ : ℝ}
    (hnum : ContDiffAt ℝ m num s₀) (hu : ContDiffAt ℝ m u s₀) (hu0 : u s₀ ≠ 0) :
    ContDiffAt ℝ m (fun s ↦ num s / (2 * u s)) s₀ := by
  have h2u0 : (2 : ℂ) * u s₀ ≠ 0 := mul_ne_zero two_ne_zero hu0
  have hinv : ContDiffAt ℝ m (fun s ↦ ((2 : ℂ) * u s)⁻¹) s₀ :=
    (contDiffAt_inv ℝ h2u0).comp s₀ (contDiffAt_const.mul hu)
  simpa [div_eq_mul_inv] using hnum.mul hinv

/-- **Local $C^m$ unit spinor lift**: for any $C^m$ moving frame $(T, N, B)$ at $s_0$ that is a
right-handed orthonormal frame on a neighborhood of $s_0$, there exists a $C^m$ spinor curve
$\phi : \mathbb{R} \to \mathbb{C}^2$ at $s_0$ that has unit Hermitian norm and represents
$(N, B, T)$ on a neighborhood of $s_0$. -/
theorem exists_contDiffAt_spinorRepresentsTriad {T N B : ℝ → ℝ³}
    {m : WithTop ℕ∞} {s₀ : ℝ}
    (hN : ContDiffAt ℝ m N s₀) (hB : ContDiffAt ℝ m B s₀)
    (hframe : ∀ᶠ s in nhds s₀, IsRightHandedFrame3 (T s) (N s) (B s)) :
    ∃ ϕ : ℝ → (Fin 2 → ℂ), ContDiffAt ℝ m ϕ s₀ ∧
      ∀ᶠ s in nhds s₀, SpinorRepresentsTriad (ϕ s) (N s) (B s) (T s) ∧ spinorNormSq (ϕ s) = 1 := by
  let z : ℝ → (Fin 3 → ℂ) := fun s ↦ complexify3 (N s) (B s)
  have hz_coord : ∀ k : Fin 3, ContDiffAt ℝ m (fun s ↦ z s k) s₀ :=
    contDiffAt_pi.mp (contDiffAt_complexify3 hN hB)
  rcases w_ne_zero_of_isRightHandedFrame3 hframe.self_of_nhds with hw1_0 | hw2_0
  · have hw1_cd : ContDiffAt ℝ m (fun s ↦ (z s 0 - Complex.I * z s 1) / 2) s₀ := by
      simpa [div_eq_mul_inv] using
        ((hz_coord 0).sub (contDiffAt_const.mul (hz_coord 1))).mul contDiffAt_const
    rcases exists_contDiffAt_sq_eq hw1_cd hw1_0 with ⟨u, hu_cd, hu0, hu_ev⟩
    refine ⟨fun s ↦ ![u s, -z s 2 / (2 * u s)], contDiffAt_pi.mpr fun i ↦ ?_, ?_⟩
    · fin_cases i
      · simpa using hu_cd
      · simpa using contDiffAt_div_two_mul (hz_coord 2).neg hu_cd hu0
    · filter_upwards [hframe, hu_ev] with s hfs ⟨hus_ne, hus_sq⟩
      have hiso : dotProduct (z s) (z s) = 0 := by
        simp [z, dotProduct_complexify3_self, hfs.norm_n, hfs.norm_b, hfs.inner_n_b]
      exact spinorRepresentsTriad_and_normSq_eq_one_of_pairing hfs
        (pairing_of_sq_first hiso hus_ne hus_sq)
  · have hw2_cd : ContDiffAt ℝ m (fun s ↦ (-z s 0 - Complex.I * z s 1) / 2) s₀ := by
      simpa [div_eq_mul_inv] using
        ((hz_coord 0).neg.sub (contDiffAt_const.mul (hz_coord 1))).mul contDiffAt_const
    rcases exists_contDiffAt_sq_eq hw2_cd hw2_0 with ⟨v, hv_cd, hv0, hv_ev⟩
    refine ⟨fun s ↦ ![-z s 2 / (2 * v s), v s], contDiffAt_pi.mpr fun i ↦ ?_, ?_⟩
    · fin_cases i
      · simpa using contDiffAt_div_two_mul (hz_coord 2).neg hv_cd hv0
      · simpa using hv_cd
    · filter_upwards [hframe, hv_ev] with s hfs ⟨hvs_ne, hvs_sq⟩
      have hiso : dotProduct (z s) (z s) = 0 := by
        simp [z, dotProduct_complexify3_self, hfs.norm_n, hfs.norm_b, hfs.inner_n_b]
      exact spinorRepresentsTriad_and_normSq_eq_one_of_pairing hfs
        (pairing_of_sq_second hiso hvs_ne hvs_sq)

/-- Differentiable specialization of
`Papers.«arxiv-1212.6560».exists_contDiffAt_spinorRepresentsTriad`
for $1 \le m$, yielding both `ContDiffAt ℝ m ϕ s₀` and `DifferentiableAt ℝ ϕ s₀`. -/
theorem exists_differentiableAt_spinorRepresentsTriad {T N B : ℝ → ℝ³}
    {m : WithTop ℕ∞} {s₀ : ℝ}
    (hm : 1 ≤ m) (hN : ContDiffAt ℝ m N s₀) (hB : ContDiffAt ℝ m B s₀)
    (hframe : ∀ᶠ s in nhds s₀, IsRightHandedFrame3 (T s) (N s) (B s)) :
    ∃ ϕ : ℝ → (Fin 2 → ℂ), ContDiffAt ℝ m ϕ s₀ ∧ DifferentiableAt ℝ ϕ s₀ ∧
      ∀ᶠ s in nhds s₀, SpinorRepresentsTriad (ϕ s) (N s) (B s) (T s) ∧ spinorNormSq (ϕ s) = 1 := by
  rcases exists_contDiffAt_spinorRepresentsTriad hN hB hframe with ⟨ϕ, hcd, hrep⟩
  exact ⟨ϕ, hcd, hcd.differentiableAt (ne_of_gt (lt_of_lt_of_le zero_lt_one hm)), hrep⟩

/-- **Inconsistency of omitting the minus sign in the spinor mate equation**: for any right-handed
orthonormal frame $(T, N, B)$ in $\mathbb{R}^3$, there is no spinor $\phi \in \mathbb{C}^2$
simultaneously satisfying $\phi^\top \sigma \phi = N + i B$ and
$\widehat{\phi}^\top \sigma \phi = T$. -/
theorem not_exists_spinor_pos_mate_of_isRightHandedFrame3 {T N B : ℝ³}
    (hf : IsRightHandedFrame3 T N B) :
    ¬ ∃ ϕ : Fin 2 → ℂ,
      spinorSigmaPairing ϕ ϕ = complexify3 N B ∧
        spinorSigmaPairing (spinorMate ϕ) ϕ = complexify3 T 0 := by
  rintro ⟨ϕ, hNB, hT_pos⟩
  rcases spinorRepresentsTriad_and_normSq_eq_one_of_pairing hf hNB with ⟨hrep, -⟩
  have h2T : (2 : ℂ) • complexify3 T 0 = 0 := by
    ext k
    have hk1 := congrFun hT_pos k
    have hk2 := congrFun hrep.2 k
    simp only [Pi.neg_apply] at hk2
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    linear_combination -hk1 - hk2
  have hT0_c : complexify3 T 0 = complexify3 0 0 := by
    ext k
    have hk := congrFun h2T k
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_eq_zero, OfNat.ofNat_ne_zero,
      false_or] at hk
    simpa using hk
  have hT0 : T = 0 := (complexify3_eq_iff.mp hT0_c).1
  have hnorm := hf.norm_t
  simp [hT0] at hnorm

end SpinorFrenetEquivalence

end Papers.arxiv_1212_6560
