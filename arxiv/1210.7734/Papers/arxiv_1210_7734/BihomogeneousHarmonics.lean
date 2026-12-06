module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Askour, "Phase deformed magnetic Berezin
   transforms on $\mathbb{C}^{n}$: A formula representing phase deformed magnetic Berezin
   transforms as functions of the magnetic Laplacian on $\mathbb{C}^{n}$", arXiv:1210.7734 (v1),
   https://arxiv.org/abs/1210.7734. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.MvPolynomial.ComplexSphericalHarmonic.SphericalBasis
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import Papers.arxiv_1210_7734.BargmannEigenspace
public import Papers.arxiv_1210_7734.Boundedness

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Bihomogeneous Spherical Harmonics and the `[AIZ:00]` Bargmann Eigenspace Expansion

Formalizes Section 2 (`main.tex` lines 125–176) of N. Askour, *A formula representing phase
deformed magnetic Berezin transforms as functions of the magnetic Laplacian on $\mathbb{C}^n$*
(`arXiv:1210.7734v1`) under standard Lean axioms:

1. Folland's bihomogeneous spherical harmonics $H(p, q)$ on $S^{2n-1} \subset \mathbb{C}^n$, its
   $L^2(S^{2n-1}, d\sigma)$ embedding, the repaired dimension formula `follandBiharmonicDim`, and
   counterexamples to literal eq. (2.1) at $(2, 0, 0)$ and $(3, 0, 0)$.
2. The radial weight `bargmannRadialWeight`, the Kummer–Laguerre identity
   `kummerM_neg_add_eq_genLaguerre`, radial-harmonic modes `bargmannRadialHarmonicMode` /
   `bargmannRadialHarmonicLp`, smoothness, square-integrability, PDE eigenvalue action
   $\widetilde{\Delta} f = m f$, and membership in `generalizedBargmannSubmodule n (m : ℂ)` (the
   polar inner-product formulas, `[AIZ:00]` basis/Parseval characterization, and eq. (2.5)
   counterexamples continue in `BargmannCharacterization.lean`).

## Source correspondence

* `arXiv:1210.7734v1`, Section 2, eq. (2.1) (`main.tex` lines 125–133):
  `biharmonicSphereLpSubmodule`, `follandBiharmonicDim`,
  `finrank_biharmonicSphereSubmodule_eq_follandBiharmonicDim`, `follandBiharmonicDim_of_two_le`,
  `finrank_biharmonicSphereSubmodule_one_of_mul_eq_zero`, `follandBiharmonicDimLiteral`.
* `arXiv:1210.7734v1`, Section 2, eqs. (2.2)–(2.5) (`main.tex` lines 135–175):
  `bargmannRadialWeight`, `kummerM_neg_add_eq_genLaguerre`, `biharmonicPolyEquivSphere`,
  `radialHarmonicExtension`, `laplacian_radialHarmonicExtension`, `bargmannRadialHarmonicMode`,
  `bargmannRadialHarmonicLp`, `magneticLaplacianDiff_bargmannRadialHarmonicMode`,
  `bargmannRadialHarmonicLp_mem_generalizedBargmannSubmodule`.

## Formalization notes

* Eq. (2.1) (`main.tex` line 129) omits factorials on `(p + n - 2)` and `(q + n - 2)` and writes
  `(p + q - 1)` in place of `(p + q + n - 1)`, yielding `0` at `(2, 0, 0)` and `-1/2` at
  `(3, 0, 0)` instead of `1` (`follandBiharmonicDimLiteral_two_zero_zero`,
  `follandBiharmonicDimLiteral_three_zero_zero`).
-/

public section

namespace Papers.arxiv_1210_7734

open MeasureTheory Complex Polynomial InnerProductSpace Filter Metric
open scoped ENNReal NNReal ContDiff RealInnerProductSpace ComplexInnerProductSpace Topology
  Laplacian Gradient MvPolynomial

/-! ### 1. Folland's Bihomogeneous Spherical Harmonics $H(p, q)$ and Dimension Formula -/

section FollandHarmonics

/-- Askour's space $H(p, q)$ of $(p, q)$-bihomogeneous spherical harmonics on $S^{2n-1}$,
embedded into $L^2(S^{2n-1}, \nu.\mathrm{toSphere})$. -/
noncomputable def biharmonicSphereLpSubmodule (n p q : ℕ) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere) :=
  (MvPolynomial.biharmonicSphereSubmodule n p q).map
    (ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere ℂ).toLinearMap

theorem biharmonicSphereLpSubmodule_def (n p q : ℕ) :
    biharmonicSphereLpSubmodule n p q =
      (MvPolynomial.biharmonicSphereSubmodule n p q).map
        (ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere
          ℂ).toLinearMap := by
  rfl

@[simp, grind =]
theorem mem_biharmonicSphereLpSubmodule_iff {n p q : ℕ}
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere} :
    f ∈ biharmonicSphereLpSubmodule n p q ↔
      ∃ h ∈ MvPolynomial.biharmonicSphereSubmodule n p q,
        ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere ℂ h = f := by
  rfl

/-- Linear equivalence between `MvPolynomial.biharmonicSphereSubmodule n p q` and its $L^2$
embedding `biharmonicSphereLpSubmodule n p q`. -/
noncomputable def biharmonicSphereEquivLp (n p q : ℕ) :
    MvPolynomial.biharmonicSphereSubmodule n p q ≃ₗ[ℂ] biharmonicSphereLpSubmodule n p q :=
  Submodule.equivMapOfInjective _ (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) _) _

@[simp]
theorem coe_biharmonicSphereEquivLp {n p q : ℕ} (h : MvPolynomial.biharmonicSphereSubmodule n p q) :
    ((biharmonicSphereEquivLp n p q h : biharmonicSphereLpSubmodule n p q) :
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere) =
      ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere ℂ h.1 := by
  rfl

@[simp]
theorem toLp_coe_biharmonicSphereEquivLp_symm {n p q : ℕ}
    (f : biharmonicSphereLpSubmodule n p q) :
    ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere ℂ
        ((biharmonicSphereEquivLp n p q).symm f).1 =
      f.1 :=
  congrArg Subtype.val ((biharmonicSphereEquivLp n p q).apply_symm_apply f)

private lemma finiteDimensional_biharmonicSphereSubmodule (n p q : ℕ) :
    FiniteDimensional ℂ (MvPolynomial.biharmonicSphereSubmodule n p q) :=
  Module.Finite.map (MvPolynomial.biharmonicSubmodule n p q)
    (MvPolynomial.complexSphereEval n).toLinearMap

instance instFiniteDimensionalBiharmonicSphereLpSubmodule (n p q : ℕ) :
    FiniteDimensional ℂ (biharmonicSphereLpSubmodule n p q) := by
  have := finiteDimensional_biharmonicSphereSubmodule n p q
  exact Module.Finite.equiv (biharmonicSphereEquivLp n p q)

instance instCompleteSpaceBiharmonicSphereLpSubmodule (n p q : ℕ) :
    CompleteSpace (biharmonicSphereLpSubmodule n p q) :=
  FiniteDimensional.completeSpace ℂ _

theorem finrank_biharmonicSphereLpSubmodule (n p q : ℕ) :
    Module.finrank ℂ (biharmonicSphereLpSubmodule n p q) =
      Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule n p q) :=
  (biharmonicSphereEquivLp n p q).symm.finrank_eq

/-- Repaired Folland dimension formula $d(n, p, q) = \dim_{\mathbb{C}} H(p, q)$ on
$S^{2n-1} \subset \mathbb{C}^n$ (`arXiv:1210.7734v1` eq. (2.1) repaired). -/
def follandBiharmonicDim (n p q : ℕ) : ℕ :=
  if n = 1 then (if p * q = 0 then 1 else 0)
  else
    ((p + q + n - 1) * (p + n - 2).factorial * (q + n - 2).factorial) /
      (p.factorial * q.factorial * (n - 1).factorial * (n - 2).factorial)

theorem follandBiharmonicDim_def (n p q : ℕ) :
    follandBiharmonicDim n p q =
      if n = 1 then (if p * q = 0 then 1 else 0)
      else
        ((p + q + n - 1) * (p + n - 2).factorial * (q + n - 2).factorial) /
          (p.factorial * q.factorial * (n - 1).factorial * (n - 2).factorial) := by
  rfl

/-- Exact dimension formula $\dim_{\mathbb{C}} H(p, q) = d(n, p, q)$ for all $n \ge 1$ and
$p, q \in \mathbb{N}$. -/
theorem finrank_biharmonicSphereSubmodule_eq_follandBiharmonicDim {n : ℕ} [NeZero n]
    (p q : ℕ) :
    Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule n p q) =
      follandBiharmonicDim n p q := by
  rw [MvPolynomial.finrank_biharmonicSphereSubmodule, follandBiharmonicDim_def]
  have hn1 : 1 ≤ n := NeZero.one_le
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · simp only [↓reduceIte]
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · rcases eq_or_ne q 0 with rfl | hq
      · simp
      · have hpq : p * q ≠ 0 := Nat.mul_ne_zero hp hq
        simp only [hpq, ↓reduceIte]
        rw [MvPolynomial.finrank_biharmonicSubmodule_of_pos
            (Nat.pos_of_ne_zero hp) (Nat.pos_of_ne_zero hq)]
        simp [show 1 + p - 1 = p by omega, show 1 + q - 1 = q by omega,
          show 1 + p - 2 = p - 1 by omega, show 1 + q - 2 = q - 1 by omega]
  · have hne : n ≠ 1 := by omega
    simp only [hne, ↓reduceIte]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    rw [MvPolynomial.finrank_biharmonicSubmodule_eq_factorial_div hm p q]
    congr 1
    · rw [show p + (m + 1) - 2 = p + m - 1 by omega,
        show q + (m + 1) - 2 = q + m - 1 by omega,
        show p + q + (m + 1) - 1 = m + p + q by omega]
      ring
    · rw [Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega]
      ring

/-- Real-valued Folland dimension formula (`main.tex` eq. (2.1) repaired) for $n \ge 2$. -/
theorem follandBiharmonicDim_of_two_le {n : ℕ} (hn : 2 ≤ n) (p q : ℕ) :
    (Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule n p q) : ℝ) =
      (((p + q + n - 1 : ℝ) * ((p + n - 2).factorial : ℝ) * ((q + n - 2).factorial : ℝ)) /
        ((p.factorial : ℝ) * (q.factorial : ℝ) * ((n - 1).factorial : ℝ) *
          ((n - 2).factorial : ℝ))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hmul := MvPolynomial.finrank_biharmonicSubmodule_mul_factorial hm p q
  rw [MvPolynomial.finrank_biharmonicSphereSubmodule]
  have hcast : (Module.finrank ℂ (MvPolynomial.biharmonicSubmodule (m + 1) p q) : ℝ) *
      ((m.factorial : ℝ) * ((m - 1).factorial : ℝ) * (p.factorial : ℝ) * (q.factorial : ℝ)) =
      (((p + m - 1).factorial : ℝ) * ((q + m - 1).factorial : ℝ) * ((m + p + q : ℕ) : ℝ)) := by
    exact_mod_cast hmul
  have hden : (p.factorial : ℝ) * (q.factorial : ℝ) * (((m + 1) - 1).factorial : ℝ) *
      (((m + 1) - 2).factorial : ℝ) ≠ 0 := by positivity
  refine eq_div_of_mul_eq hden ?_
  have h1 : (p : ℝ) + q + ((m + 1 : ℕ) : ℝ) - 1 = ((m + p + q : ℕ) : ℝ) := by
    push_cast; ring
  have h2 : p + (m + 1) - 2 = p + m - 1 := by omega
  have h3 : q + (m + 1) - 2 = q + m - 1 := by omega
  have h4 : m + 1 - 1 = m := by omega
  have h5 : m + 1 - 2 = m - 1 := by omega
  rw [h1, h2, h3, h4, h5]
  linarith [hcast]

/-- Dimension $d(1, p, q) = 1$ on $S^1 \subset \mathbb{C}$ under $p q = 0$
(`main.tex` line 133). -/
theorem finrank_biharmonicSphereSubmodule_one_of_mul_eq_zero {p q : ℕ} (hpq : p * q = 0) :
    Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule 1 p q) = 1 := by
  rw [finrank_biharmonicSphereSubmodule_eq_follandBiharmonicDim, follandBiharmonicDim_def]
  simp [hpq]

/-- Literal eq. (2.1) formula from `arXiv:1210.7734v1` (`main.tex` line 129), omitting factorials
on `(p + n - 2)`, `(q + n - 2)` and missing `+ n` in `(p + q - 1)`. -/
noncomputable def follandBiharmonicDimLiteral (n p q : ℕ) : ℝ :=
  (((p : ℝ) + q - 1) * (p + n - 2) * (q + n - 2)) /
    ((p.factorial : ℝ) * (q.factorial : ℝ) * ((n - 1).factorial : ℝ) * ((n - 2).factorial : ℝ))

theorem follandBiharmonicDimLiteral_def (n p q : ℕ) :
    follandBiharmonicDimLiteral n p q =
      (((p : ℝ) + q - 1) * (p + n - 2) * (q + n - 2)) /
        ((p.factorial : ℝ) * (q.factorial : ℝ) * ((n - 1).factorial : ℝ) *
          ((n - 2).factorial : ℝ)) := by
  rfl

/-- Counterexample for literal eq. (2.1) at `(n, p, q) = (2, 0, 0)`: actual dimension
is `1`, whereas literal eq. (2.1) evaluates to `0`. -/
theorem follandBiharmonicDimLiteral_two_zero_zero :
    Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule 2 0 0) = 1 ∧
      follandBiharmonicDimLiteral 2 0 0 = 0 ∧
      (Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule 2 0 0) : ℝ) ≠
        follandBiharmonicDimLiteral 2 0 0 := by
  have hfin : Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule 2 0 0) = 1 := by
    rw [MvPolynomial.finrank_biharmonicSphereSubmodule,
      MvPolynomial.finrank_biharmonicSubmodule_zero_zero]
  have hlit : follandBiharmonicDimLiteral 2 0 0 = 0 := by
    simp [follandBiharmonicDimLiteral_def]
  exact ⟨hfin, hlit, by rw [hfin, hlit]; norm_num⟩

/-- Counterexample for literal eq. (2.1) at `(n, p, q) = (3, 0, 0)`: actual dimension
is `1`, whereas literal eq. (2.1) evaluates to `-1 / 2 < 0`. -/
theorem follandBiharmonicDimLiteral_three_zero_zero :
    Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule 3 0 0) = 1 ∧
      follandBiharmonicDimLiteral 3 0 0 = -(1 / 2 : ℝ) ∧
      follandBiharmonicDimLiteral 3 0 0 < 0 := by
  have hfin : Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule 3 0 0) = 1 := by
    rw [MvPolynomial.finrank_biharmonicSphereSubmodule,
      MvPolynomial.finrank_biharmonicSubmodule_zero_zero]
  have hlit : follandBiharmonicDimLiteral 3 0 0 = -(1 / 2 : ℝ) := by
    simp [follandBiharmonicDimLiteral_def]; norm_num
  exact ⟨hfin, hlit, by rw [hlit]; norm_num⟩

end FollandHarmonics

/-! ### 2. Radial-Harmonic Modes, Kummer–Laguerre Bridge, and Polar Inner Products -/

section RadialHarmonicModes

/-- Repaired radial weight $\gamma(n, m; p, q) =
\frac{(m - q)! (p + q + n - 1)!}{2} \frac{\Gamma(n + p + q)}{\Gamma(m + p + n)}$
(`arXiv:1210.7734v1` eq. (2.5) repaired). -/
noncomputable def bargmannRadialWeight (n m p q : ℕ) : ℝ :=
  (((m - q).factorial : ℝ) * ((p + q + n - 1).factorial : ℝ) / 2) *
    (Real.Gamma (n + p + q) / Real.Gamma (m + p + n))

theorem bargmannRadialWeight_def (n m p q : ℕ) :
    bargmannRadialWeight n m p q =
      (((m - q).factorial : ℝ) * ((p + q + n - 1).factorial : ℝ) / 2) *
        (Real.Gamma (n + p + q) / Real.Gamma (m + p + n)) := by
  rfl

/-- Strict positivity $0 < \gamma(n, m; p, q)$ for $n \ge 1$. -/
theorem bargmannRadialWeight_pos {n : ℕ} [NeZero n] (m p q : ℕ) :
    0 < bargmannRadialWeight n m p q := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [bargmannRadialWeight_def]
  positivity

/-- Bridge between Kummer's confluent hypergeometric function ${}_1F_1(-m+q; n+p+q; s)$ and
the generalized Laguerre polynomial $L_{m-q}^{(n+p+q-1)}(s)$ for $n \ge 1$ and $q \le m$. -/
theorem kummerM_neg_add_eq_genLaguerre {n : ℕ} [NeZero n] (m p q : ℕ) (hqm : q ≤ m) (s : ℝ) :
    Complex.kummerM (-(m : ℂ) + q) ((n : ℂ) + p + q) (s : ℂ) =
      ((((m - q).factorial : ℝ) * Real.Gamma (n + p + q) / Real.Gamma (m + p + n) : ℝ) : ℂ) *
        (((Polynomial.genLaguerre ℝ ((n + p + q - 1 : ℕ) : ℝ) (m - q)).eval s : ℝ) : ℂ) := by
  set k : ℕ := m - q
  set d : ℕ := n + p + q - 1
  have hn1 : 1 ≤ n := NeZero.one_le
  have hd1 : d + 1 = n + p + q := by omega
  have hdk1 : d + k + 1 = m + p + n := by omega
  have ha : -(m : ℂ) + q = -(k : ℂ) := by
    have hk : (k : ℂ) = (m : ℂ) - q := by
      rw [show k = m - q from rfl, Nat.cast_sub hqm]
    rw [hk]; ring
  have hb : (n : ℂ) + p + q = ((d : ℂ) + 1) := by exact_mod_cast hd1.symm
  have hGamma1 : Real.Gamma (n + p + q) = (d.factorial : ℝ) := by
    rw [show (n : ℝ) + p + q = (d : ℝ) + 1 by exact_mod_cast hd1.symm]
    exact Real.Gamma_nat_eq_factorial d
  have hGamma2 : Real.Gamma (m + p + n) = ((d + k).factorial : ℝ) := by
    rw [show (m : ℝ) + p + n = ((d + k : ℕ) : ℝ) + 1 by exact_mod_cast hdk1.symm]
    exact Real.Gamma_nat_eq_factorial (d + k)
  rw [ha, hb, Complex.kummerM_def, Polynomial.genLaguerre_def, Polynomial.eval_finsetSum,
    Complex.ofReal_sum, Finset.mul_sum]
  rw [tsum_eq_sum (s := Finset.range (k + 1)) fun j hj ↦ by
    have hlt : k < j := by simp only [Finset.mem_range, not_lt] at hj; exact hj
    rw [ascPochhammer_eval_neg_natCast_of_lt hlt, zero_div, zero_mul]]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hap : (ascPochhammer ℂ j).eval (-(k : ℂ)) =
      (-1 : ℂ) ^ j * (k.descFactorial j : ℂ) := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]
  have hpoch : (d.factorial : ℂ) * (ascPochhammer ℂ j).eval ((d : ℂ) + 1) =
      ((d + j).factorial : ℂ) := factorial_mul_ascPochhammer ℂ d j
  have hdesc_eq : (k.descFactorial j : ℂ) * ((k - j).factorial : ℂ) = (k.factorial : ℂ) := by
    exact_mod_cast (by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (j.factorial),
        Nat.choose_mul_factorial_mul_factorial hjk] :
        k.descFactorial j * (k - j).factorial = k.factorial)
  have hcho_cast : Ring.choose (((d : ℝ) + k : ℝ)) (k - j) =
      ((d + k).choose (k - j) : ℝ) := by
    rw [show (d : ℝ) + k = ((d + k : ℕ) : ℝ) by push_cast; ring, Ring.choose_natCast]
  have hcho_mul : ((d + k).choose (k - j) : ℂ) * ((k - j).factorial : ℂ) *
      ((d + j).factorial : ℂ) = ((d + k).factorial : ℂ) := by
    have hsub : d + k - (k - j) = d + j := by omega
    exact_mod_cast (by
      rw [← hsub]
      exact Nat.choose_mul_factorial_mul_factorial (by omega : k - j ≤ d + k) :
      (d + k).choose (k - j) * (k - j).factorial * (d + j).factorial = (d + k).factorial)
  have hfac_ne1 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hfac_ne2 : ((k - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (k - j).factorial_ne_zero
  have hfac_ne3 : ((d + j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (d + j).factorial_ne_zero
  have hfac_ne4 : ((d + k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (d + k).factorial_ne_zero
  rw [hap, eval_mul, eval_C, eval_pow, eval_X, hcho_cast]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_natCast, hGamma1, hGamma2]
  have hinv_poch : (ascPochhammer ℂ j).eval ((d : ℂ) + 1) =
      ((d + j).factorial : ℂ) / (d.factorial : ℂ) :=
    (eq_div_iff (Nat.cast_ne_zero.mpr d.factorial_ne_zero)).mpr (by rw [mul_comm]; exact hpoch)
  rw [hinv_poch]
  have hdesc_div : (k.descFactorial j : ℂ) = (k.factorial : ℂ) / ((k - j).factorial : ℂ) :=
    (eq_div_iff hfac_ne2).mpr hdesc_eq
  have hcho_div : ((d + k).choose (k - j) : ℂ) =
      ((d + k).factorial : ℂ) / (((k - j).factorial : ℂ) * ((d + j).factorial : ℂ)) :=
    (eq_div_iff (mul_ne_zero hfac_ne2 hfac_ne3)).mpr (by linear_combination hcho_mul)
  rw [hdesc_div, hcho_div]
  field_simp [hfac_ne1, hfac_ne2, hfac_ne3, hfac_ne4,
    (Nat.cast_ne_zero.mpr d.factorial_ne_zero : (d.factorial : ℂ) ≠ 0)]

/-- Linear isomorphism between biharmonic `(p, q)` polynomials `H_{p, q}` and spherical harmonics
`H(p, q)` on $S^{2n-1}$ (`n ≥ 1`). -/
noncomputable def biharmonicPolyEquivSphere (n p q : ℕ) [NeZero n] :
    MvPolynomial.biharmonicSubmodule n p q ≃ₗ[ℂ] MvPolynomial.biharmonicSphereSubmodule n p q :=
  LinearEquiv.ofBijective
    ({ toFun := fun P ↦ ⟨MvPolynomial.complexSphereEval n P.1, Submodule.mem_map_of_mem P.2⟩
       map_add' := fun P Q ↦ Subtype.ext (map_add _ P.1 Q.1)
       map_smul' := fun c P ↦ Subtype.ext (map_smul (MvPolynomial.complexSphereEval n) c P.1) } :
      MvPolynomial.biharmonicSubmodule n p q →ₗ[ℂ] MvPolynomial.biharmonicSphereSubmodule n p q)
    ⟨fun P Q h ↦ Subtype.ext <| sub_eq_zero.mp <| by
        have hmem := Submodule.sub_mem _ P.2 Q.2
        have hhom := (MvPolynomial.mem_biharmonicSubmodule_iff.mp hmem).1.isHomogeneous
        exact hhom.eq_zero_of_complexSphereEval_eq_zero (by
          simpa [map_sub, sub_eq_zero] using congrArg Subtype.val h),
      fun ⟨h, P, hP, hPh⟩ ↦ ⟨⟨P, hP⟩, Subtype.ext hPh⟩⟩

@[simp, grind =]
theorem coe_biharmonicPolyEquivSphere_apply {n p q : ℕ} [NeZero n]
    (P : MvPolynomial.biharmonicSubmodule n p q) :
    (biharmonicPolyEquivSphere n p q P :
      C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) = MvPolynomial.complexSphereEval n P.1 := by
  rfl

@[simp, grind =]
theorem complexSphereEval_biharmonicPolyEquivSphere_symm {n p q : ℕ} [NeZero n]
    (h : MvPolynomial.biharmonicSphereSubmodule n p q) :
    MvPolynomial.complexSphereEval n ((biharmonicPolyEquivSphere n p q).symm h).1 = h.1 := by
  exact congrArg Subtype.val ((biharmonicPolyEquivSphere n p q).apply_symm_apply h)

/-- Unique biharmonic polynomial extension $z \mapsto P_h(z, \overline{z})$ on $\mathbb{C}^n$
of $h \in H(p, q)$, satisfying $P_h(r \zeta) = r^{p+q} h(\zeta)$ for all $r \in \mathbb{R}$,
$\zeta \in S^{2n-1}$. -/
noncomputable def radialHarmonicExtension {n p q : ℕ} [NeZero n]
    (h : MvPolynomial.biharmonicSphereSubmodule n p q) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  MvPolynomial.evalComplexConj z ((biharmonicPolyEquivSphere n p q).symm h).1

theorem radialHarmonicExtension_def {n p q : ℕ} [NeZero n]
    (h : MvPolynomial.biharmonicSphereSubmodule n p q) :
    radialHarmonicExtension h =
      fun z ↦ MvPolynomial.evalComplexConj z ((biharmonicPolyEquivSphere n p q).symm h).1 := by
  rfl

private lemma evalComplexConj_monomial_eval {n : ℕ} (s : (Fin n ⊕ Fin n) →₀ ℕ) (c : ℂ)
    (u : EuclideanSpace ℂ (Fin n)) :
    MvPolynomial.evalComplexConj u (MvPolynomial.monomial s c) =
      c * (∏ x : Fin n, u x ^ s (Sum.inl x)) *
        (∏ x : Fin n, (starRingEnd ℂ (u x)) ^ s (Sum.inr x)) := by
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply, Finsupp.prod, map_prod]
  have hprod : (∏ x ∈ s.support, MvPolynomial.evalComplexConj u (MvPolynomial.X x ^ s x)) =
      s.prod (fun x e ↦ MvPolynomial.evalComplexConj u (MvPolynomial.X x) ^ e) := by
    rw [Finsupp.prod]
    exact Finset.prod_congr rfl fun x _ ↦ map_pow _ _ _
  rw [hprod, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type, mul_assoc]
  congr 1
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun x _ ↦ ?_)
    (Finset.prod_congr rfl fun x _ ↦ ?_)
  · rw [MvPolynomial.evalComplexConj_X_inl]
  · rw [MvPolynomial.evalComplexConj_X_inr, Complex.star_def]

private lemma evalComplexConj_smul_of_isBihomogeneous {n p q : ℕ}
    {P : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hP : MvPolynomial.IsBihomogeneous p q P)
    (w : ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    MvPolynomial.evalComplexConj (w • z) P =
      w ^ p * (starRingEnd ℂ w) ^ q * MvPolynomial.evalComplexConj z P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  obtain ⟨hp, hq⟩ := hP s hs
  rw [evalComplexConj_monomial_eval s (P.coeff s) (w • z),
    evalComplexConj_monomial_eval s (P.coeff s) z]
  simp only [PiLp.smul_apply, smul_eq_mul, map_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have hp' : ∑ x : Fin n, s (Sum.inl x) = p := hp
  have hq' : ∑ x : Fin n, s (Sum.inr x) = q := hq
  rw [hp', hq']
  ring

@[simp, grind =]
theorem radialHarmonicExtension_smul {n p q : ℕ} [NeZero n]
    (h : MvPolynomial.biharmonicSphereSubmodule n p q) (r : ℝ)
    (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    radialHarmonicExtension h (r • ζ.1) = (r : ℂ) ^ (p + q) * h.1 ζ := by
  have hP := ((biharmonicPolyEquivSphere n p q).symm h).2
  have hbi := (MvPolynomial.mem_biharmonicSubmodule_iff.mp hP).1
  rw [radialHarmonicExtension_def]
  change MvPolynomial.evalComplexConj ((r : ℂ) • ζ.1) _ = _
  rw [evalComplexConj_smul_of_isBihomogeneous hbi (r : ℂ) ζ.1, Complex.conj_ofReal, ← pow_add,
    ← MvPolynomial.complexSphereEval_apply, complexSphereEval_biharmonicPolyEquivSphere_symm]

private lemma contDiff_and_poly_growth_evalComplexConj {n : ℕ}
    (Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    ContDiff ℝ ∞ (fun z : EuclideanSpace ℂ (Fin n) ↦ MvPolynomial.evalComplexConj z Q) ∧
      ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ z : EuclideanSpace ℂ (Fin n),
        ‖MvPolynomial.evalComplexConj z Q‖ ≤ C * (1 + ‖z‖ ^ 2) ^ D ∧
          ‖fderiv ℝ (fun w : EuclideanSpace ℂ (Fin n) ↦ MvPolynomial.evalComplexConj w Q) z‖ ≤
            C * (1 + ‖z‖ ^ 2) ^ D := by
  induction Q using MvPolynomial.induction_on with
  | C c => exact ⟨by simpa using contDiff_const, ‖c‖, 0, norm_nonneg _, fun z ↦ by simp⟩
  | add A B hA hB =>
    obtain ⟨hAs, CA, DA, hCA, hAbd⟩ := hA
    obtain ⟨hBs, CB, DB, hCB, hBbd⟩ := hB
    refine ⟨by simpa only [map_add] using hAs.add hBs, CA + CB, max DA DB, by positivity,
      fun z ↦ ?_⟩
    have h1 : (1 : ℝ) ≤ 1 + ‖z‖ ^ 2 := by linarith [sq_nonneg ‖z‖]
    have hDA : (1 + ‖z‖ ^ 2) ^ DA ≤ (1 + ‖z‖ ^ 2) ^ max DA DB :=
      pow_le_pow_right₀ h1 (le_max_left _ _)
    have hDB : (1 + ‖z‖ ^ 2) ^ DB ≤ (1 + ‖z‖ ^ 2) ^ max DA DB :=
      pow_le_pow_right₀ h1 (le_max_right _ _)
    simp only [map_add]
    refine ⟨(norm_add_le _ _).trans ?_, ?_⟩
    · calc _ ≤ CA * (1 + ‖z‖ ^ 2) ^ DA + CB * (1 + ‖z‖ ^ 2) ^ DB :=
              add_le_add (hAbd z).1 (hBbd z).1
        _ ≤ CA * (1 + ‖z‖ ^ 2) ^ max DA DB + CB * (1 + ‖z‖ ^ 2) ^ max DA DB := by gcongr
        _ = (CA + CB) * (1 + ‖z‖ ^ 2) ^ max DA DB := by ring
    · change ‖fderiv ℝ ((fun w ↦ MvPolynomial.evalComplexConj w A) +
          fun w ↦ MvPolynomial.evalComplexConj w B) z‖ ≤ _
      rw [fderiv_add (hAs.differentiable (by simp) z) (hBs.differentiable (by simp) z)]
      refine (ContinuousLinearMap.opNorm_add_le _ _).trans ?_
      calc _ ≤ CA * (1 + ‖z‖ ^ 2) ^ DA + CB * (1 + ‖z‖ ^ 2) ^ DB :=
              add_le_add (hAbd z).2 (hBbd z).2
        _ ≤ CA * (1 + ‖z‖ ^ 2) ^ max DA DB + CB * (1 + ‖z‖ ^ 2) ^ max DA DB := by gcongr
        _ = (CA + CB) * (1 + ‖z‖ ^ 2) ^ max DA DB := by ring
  | mul_X A s hA =>
    obtain ⟨hAs, CA, DA, hCA, hAbd⟩ := hA
    let L : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ := match s with
      | Sum.inl r => (EuclideanSpace.proj r).restrictScalars ℝ
      | Sum.inr r => Complex.conjCLE.toContinuousLinearMap.comp
          ((EuclideanSpace.proj r).restrictScalars ℝ)
    have hX : ∀ z, MvPolynomial.evalComplexConj z (MvPolynomial.X s) = L z := fun z ↦ by
      cases s <;> simp [L]
    have hLnorm : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      cases s <;> simpa [L] using PiLp.norm_apply_le z _
    have heq : (fun z ↦ MvPolynomial.evalComplexConj z (A * MvPolynomial.X s)) =
        (fun z ↦ MvPolynomial.evalComplexConj z A) * ⇑L := by
      ext z; simp [hX z]
    refine ⟨heq ▸ hAs.mul L.contDiff, 2 * CA, DA + 1, by positivity, fun z ↦ ?_⟩
    have h1 : (1 : ℝ) ≤ 1 + ‖z‖ ^ 2 := by linarith [sq_nonneg ‖z‖]
    have hz1 : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1)]
    have hLz : ‖L z‖ ≤ 1 + ‖z‖ ^ 2 := (L.le_opNorm z).trans
      ((mul_le_mul_of_nonneg_right hLnorm (norm_nonneg _)).trans (by simpa using hz1))
    have hDA : (1 + ‖z‖ ^ 2) ^ DA ≤ (1 + ‖z‖ ^ 2) ^ (DA + 1) :=
      pow_le_pow_right₀ h1 (Nat.le_succ DA)
    have hmul := (hAs.differentiable (by simp) z).hasFDerivAt.mul L.hasFDerivAt
    refine ⟨?_, ?_⟩
    · rw [congr_fun heq z, Pi.mul_apply, norm_mul]
      calc ‖MvPolynomial.evalComplexConj z A‖ * ‖L z‖
          ≤ (CA * (1 + ‖z‖ ^ 2) ^ DA) * (1 + ‖z‖ ^ 2) :=
            mul_le_mul (hAbd z).1 hLz (norm_nonneg _) (by positivity)
        _ ≤ (2 * CA) * (1 + ‖z‖ ^ 2) ^ (DA + 1) := by
            rw [mul_assoc, ← pow_succ]
            nlinarith [pow_pos (by linarith : 0 < 1 + ‖z‖ ^ 2) (DA + 1)]
    · rw [heq, hmul.fderiv]
      refine (ContinuousLinearMap.opNorm_add_le _ _).trans ?_
      have hb1 : ‖MvPolynomial.evalComplexConj z A • L‖ ≤ CA * (1 + ‖z‖ ^ 2) ^ (DA + 1) :=
        (norm_smul_le _ _).trans ((mul_le_mul (hAbd z).1 hLnorm (norm_nonneg _)
          (by positivity)).trans (by rw [mul_one]; gcongr))
      have hb2 : ‖L z • fderiv ℝ (fun w ↦ MvPolynomial.evalComplexConj w A) z‖ ≤
          CA * (1 + ‖z‖ ^ 2) ^ (DA + 1) :=
        (norm_smul_le _ _).trans ((mul_le_mul hLz (hAbd z).2 (norm_nonneg _)
          (by positivity)).trans (by rw [mul_left_comm, ← pow_succ']))
      linarith

private lemma memLp_one_add_norm_sq_pow {n : ℕ} [NeZero n] (D : ℕ) :
    MemLp (fun z : EuclideanSpace ℂ (Fin n) ↦ (1 + ‖z‖ ^ 2) ^ D) 2
      (complexGaussianMeasure n) := by
  rw [memLp_two_complexGaussianMeasure_iff]
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
  have hint : Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦
      Real.exp (-‖z‖ ^ 2) * (1 + ‖z‖ ^ 2) ^ (2 * D)) volume := by
    rw [integrable_radial_norm_sq_iff (h := fun s ↦ Real.exp (-s) * (1 + s) ^ (2 * D))]
    have hn : -1 < (n : ℝ) - 1 := by linarith [(Nat.cast_pos (α := ℝ)).mpr (NeZero.pos n)]
    refine (Polynomial.integrableOn_poly_mul_laguerreWeight hn
      ((1 + (Polynomial.X : ℝ[X])) ^ (2 * D))).congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
    ring
  refine hint.congr (Filter.Eventually.of_forall fun z ↦ ?_)
  have hexp : (Real.exp (-‖z‖ ^ 2 / 2)) ^ 2 = Real.exp (-‖z‖ ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  simp only [smul_eq_mul, mul_pow, hexp, ← pow_mul, mul_comm D 2]

private lemma memLp_evalComplexConj {n : ℕ} [NeZero n] (Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    MemLp (fun z : EuclideanSpace ℂ (Fin n) ↦ MvPolynomial.evalComplexConj z Q) 2
      (complexGaussianMeasure n) := by
  obtain ⟨hs, C, D, hC, hbd⟩ := contDiff_and_poly_growth_evalComplexConj Q
  exact (memLp_one_add_norm_sq_pow D).const_mul C |>.mono'
    hs.continuous.aestronglyMeasurable (Eventually.of_forall fun z ↦ by
      simpa [Real.norm_of_nonneg (show 0 ≤ C * (1 + ‖z‖ ^ 2) ^ D by positivity)] using (hbd z).1)

private noncomputable def evalComplexConjLp (n : ℕ) [NeZero n] :
    MvPolynomial (Fin n ⊕ Fin n) ℂ →ₗ[ℂ] Lp ℂ 2 (complexGaussianMeasure n) where
  toFun Q := (memLp_evalComplexConj Q).toLp (fun z ↦ MvPolynomial.evalComplexConj z Q)
  map_add' A B := by
    apply Lp.ext
    filter_upwards [(memLp_evalComplexConj (A + B)).coeFn_toLp,
      Lp.coeFn_add ((memLp_evalComplexConj A).toLp _) ((memLp_evalComplexConj B).toLp _),
      (memLp_evalComplexConj A).coeFn_toLp, (memLp_evalComplexConj B).coeFn_toLp] with
        z h1 h3 hA hB
    rw [h1, h3, Pi.add_apply, hA, hB, map_add]
  map_smul' c A := by
    apply Lp.ext
    filter_upwards [(memLp_evalComplexConj (c • A)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_evalComplexConj A).toLp _),
      (memLp_evalComplexConj A).coeFn_toLp] with z h1 h2 hA
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, hA, smul_eq_mul, map_smul, smul_eq_mul]

private noncomputable def reMvPoly {σ : Type*} (P : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s).re

private noncomputable def imMvPoly {σ : Type*} (P : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s).im

private lemma coeff_reMvPoly {σ : Type*} (P : MvPolynomial σ ℂ) (t : σ →₀ ℕ) :
    (reMvPoly P).coeff t = (P.coeff t).re := by
  classical
  simp only [reMvPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
    MvPolynomial.mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> [rw [h, Complex.zero_re]; rfl]

private lemma coeff_imMvPoly {σ : Type*} (P : MvPolynomial σ ℂ) (t : σ →₀ ℕ) :
    (imMvPoly P).coeff t = (P.coeff t).im := by
  classical
  simp only [imMvPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
    MvPolynomial.mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> [rw [h, Complex.zero_im]; rfl]

private lemma eq_map_reMvPoly_add_I_imMvPoly {σ : Type*} (P : MvPolynomial σ ℂ) :
    P = MvPolynomial.map Complex.ofRealHom (reMvPoly P) +
      MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom (imMvPoly P) := by
  ext s
  have hadd : (MvPolynomial.map Complex.ofRealHom (reMvPoly P) +
      MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom (imMvPoly P)).coeff s =
      (MvPolynomial.map Complex.ofRealHom (reMvPoly P)).coeff s +
        (MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom (imMvPoly P)).coeff s := rfl
  rw [hadd, MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
    coeff_reMvPoly, coeff_imMvPoly]
  change P.coeff s = (P.coeff s).re + Complex.I * (P.coeff s).im
  rw [mul_comm Complex.I, Complex.re_add_im]

private lemma laplacian_evalComplexConj {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    Δ (fun w : EuclideanSpace ℂ (Fin n) ↦ MvPolynomial.evalComplexConj w P) z =
      4 * MvPolynomial.evalComplexConj z (MvPolynomial.complexLaplacian n P) := by
  let Q := MvPolynomial.toRealCoords n P
  let reQ := reMvPoly Q
  let imQ := imMvPoly Q
  have hsplit : (fun x : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦
      MvPolynomial.eval (fun s ↦ (x s : ℂ)) Q) =
      (Complex.ofRealCLM ∘ fun x : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦
        MvPolynomial.eval x reQ) +
      ((Complex.I • Complex.ofRealCLM) ∘ fun x : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦
        MvPolynomial.eval x imQ) := by
    ext x
    conv_lhs => rw [eq_map_reMvPoly_add_I_imMvPoly Q]
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_map, Pi.add_apply,
      Function.comp_apply, Complex.ofRealCLM_apply, smul_apply, smul_eq_mul]
    congr 1
    · exact (MvPolynomial.eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ) x reQ).symm
    · congr 1
      exact (MvPolynomial.eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ) x imQ).symm
  have hcontR (R : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
      ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ MvPolynomial.eval x R) :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin n ⊕ Fin n) ℝ).toContinuousLinearMap R).contDiff
  have hcomp : (fun w : EuclideanSpace ℂ (Fin n) ↦ MvPolynomial.evalComplexConj w P) =
      (fun x : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ MvPolynomial.eval (fun s ↦ (x s : ℂ)) Q) ∘
        MvPolynomial.complexToRealEuclidean n := by
    ext w; exact (MvPolynomial.eval_toRealCoords_complexToRealEuclidean w P).symm
  rw [hcomp,
    TauCeti.laplacian_comp_linearIsometryEquiv_right (MvPolynomial.complexToRealEuclidean n)]
  dsimp only [Function.comp_apply]
  rw [hsplit,
    ((Complex.ofRealCLM.contDiff.contDiffAt (x := _)).comp _ (hcontR reQ).contDiffAt).laplacian_add
      (((Complex.I • Complex.ofRealCLM).contDiff.contDiffAt (x := _)).comp _
        (hcontR imQ).contDiffAt),
    (hcontR reQ).contDiffAt.laplacian_CLM_comp_left,
    (hcontR imQ).contDiffAt.laplacian_CLM_comp_left,
    MvPolynomial.laplacian_eval_euclidean reQ, MvPolynomial.laplacian_eval_euclidean imQ]
  have hlapQ : MvPolynomial.laplacian (MvPolynomial.toRealCoords n P) =
      MvPolynomial.map Complex.ofRealHom (MvPolynomial.laplacian reQ) +
        MvPolynomial.C Complex.I *
          MvPolynomial.map Complex.ofRealHom (MvPolynomial.laplacian imQ) := by
    change MvPolynomial.laplacian Q = _
    rw [MvPolynomial.laplacian_apply]
    conv_lhs => rw [eq_map_reMvPoly_add_I_imMvPoly Q]
    simp only [map_add, MvPolynomial.pderiv_C_mul, Finset.sum_add_distrib]
    simp only [MvPolynomial.laplacian_apply, map_sum, Finset.mul_sum, ← MvPolynomial.pderiv_map]
    rfl
  have h4 := congrArg (MvPolynomial.eval
    (fun s ↦ (MvPolynomial.complexToRealEuclidean n z s : ℂ)))
    ((MvPolynomial.laplacian_toRealCoords P).symm.trans hlapQ)
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_toRealCoords_complexToRealEuclidean, map_add, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_map, MvPolynomial.eval_map] at h4
  rw [h4]
  simp only [Function.comp_apply, Complex.ofRealCLM_apply, smul_apply, smul_eq_mul]
  congr 1
  · exact MvPolynomial.eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ)
      (MvPolynomial.complexToRealEuclidean n z) (MvPolynomial.laplacian reQ)
  · congr 1
    exact MvPolynomial.eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ)
      (MvPolynomial.complexToRealEuclidean n z) (MvPolynomial.laplacian imQ)

/-- Harmonicity $\Delta_{\mathbb{R}} P_h = 0$ on $\mathbb{C}^n$. -/
theorem laplacian_radialHarmonicExtension {n p q : ℕ} [NeZero n]
    (h : MvPolynomial.biharmonicSphereSubmodule n p q) :
    Δ (radialHarmonicExtension h) = 0 := by
  ext z
  have hΔ := (MvPolynomial.mem_biharmonicSubmodule_iff.mp
    ((biharmonicPolyEquivSphere n p q).symm h).2).2
  rw [radialHarmonicExtension_def]
  rw [laplacian_evalComplexConj, hΔ, map_zero, mul_zero, Pi.zero_apply]

/-- Radial-harmonic mode $f(z) = {}_1F_1(-m+q; n+p+q; \|z\|^2) \, P_h(z, \overline{z})$
on $\mathbb{C}^n$ (`arXiv:1210.7734v1` eq. (2.3)). -/
noncomputable def bargmannRadialHarmonicMode {n : ℕ} [NeZero n] (m p q : ℕ)
    (h : MvPolynomial.biharmonicSphereSubmodule n p q) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  Complex.kummerM (-(m : ℂ) + q) ((n : ℂ) + p + q) ((‖z‖ ^ 2 : ℝ) : ℂ) *
    radialHarmonicExtension h z

theorem bargmannRadialHarmonicMode_def {n : ℕ} [NeZero n] (m p q : ℕ)
    (h : MvPolynomial.biharmonicSphereSubmodule n p q) :
    bargmannRadialHarmonicMode m p q h = fun z ↦
      Complex.kummerM (-(m : ℂ) + q) ((n : ℂ) + p + q) ((‖z‖ ^ 2 : ℝ) : ℂ) *
        radialHarmonicExtension h z := by
  rfl

@[simp, grind =]
theorem bargmannRadialHarmonicMode_smul_sphere {n : ℕ} [NeZero n] (m p q : ℕ)
    (h : MvPolynomial.biharmonicSphereSubmodule n p q) (r : ℝ)
    (ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    bargmannRadialHarmonicMode m p q h (r • ζ.1) =
      Complex.kummerM (-(m : ℂ) + q) ((n : ℂ) + p + q) ((r ^ 2 : ℝ) : ℂ) *
        ((r : ℂ) ^ (p + q) * h.1 ζ) := by
  rw [bargmannRadialHarmonicMode_def]
  dsimp only
  have hnorm : ‖r • ζ.1‖ ^ 2 = r ^ 2 := by
    rw [norm_smul, norm_eq_of_mem_sphere ζ, mul_one, Real.norm_eq_abs, sq_abs]
  rw [hnorm, radialHarmonicExtension_smul]

private noncomputable def radialLaguerrePoly (n m p q : ℕ) : ℝ[X] :=
  Polynomial.C (((m - q).factorial : ℝ) * Real.Gamma (n + p + q) / Real.Gamma (m + p + n)) *
    Polynomial.genLaguerre ℝ ((n + p + q - 1 : ℕ) : ℝ) (m - q)

private noncomputable def bargmannRadialHarmonicPoly {n : ℕ} [NeZero n] (m p q : ℕ)
    (h : MvPolynomial.biharmonicSphereSubmodule n p q) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  Polynomial.aeval (MvPolynomial.normSqPoly n)
    ((radialLaguerrePoly n m p q).map Complex.ofRealHom) *
      ((biharmonicPolyEquivSphere n p q).symm h).1

private lemma bargmannRadialHarmonicMode_eq_evalComplexConj {n : ℕ} [NeZero n] (m p q : ℕ)
    (hqm : q ≤ m) (h : MvPolynomial.biharmonicSphereSubmodule n p q)
    (z : EuclideanSpace ℂ (Fin n)) :
    bargmannRadialHarmonicMode m p q h z =
      MvPolynomial.evalComplexConj z (bargmannRadialHarmonicPoly m p q h) := by
  rw [bargmannRadialHarmonicMode_def, radialHarmonicExtension_def]
  dsimp only
  rw [bargmannRadialHarmonicPoly, map_mul,
    kummerM_neg_add_eq_genLaguerre (n := n) m p q hqm (‖z‖ ^ 2)]
  congr 1
  rw [Polynomial.aeval_def, Polynomial.eval₂_map,
    ← AlgHom.coe_toRingHom (MvPolynomial.evalComplexConj z), Polynomial.hom_eval₂]
  have hC : ((MvPolynomial.evalComplexConj z : MvPolynomial (Fin n ⊕ Fin n) ℂ →+* ℂ).comp
      ((algebraMap ℂ (MvPolynomial (Fin n ⊕ Fin n) ℂ)).comp Complex.ofRealHom)) =
      Complex.ofRealHom := by ext x; simp
  rw [hC]
  simp only [RingHom.coe_coe, MvPolynomial.evalComplexConj_normSqPoly, ← Complex.ofReal_pow]
  change _ =
    Polynomial.eval₂ Complex.ofRealHom (Complex.ofRealHom (‖z‖ ^ 2)) (radialLaguerrePoly n m p q)
  rw [Polynomial.eval₂_hom Complex.ofRealHom (‖z‖ ^ 2)]
  simp only [radialLaguerrePoly, Polynomial.eval_mul, Polynomial.eval_C, map_mul]
  rfl

private lemma polynomial_contDiff (P : ℝ[X]) : ContDiff ℝ ∞ (fun s : ℝ ↦ P.eval s) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)

/-- Smoothness (`ContDiff ℝ ∞`) of `bargmannRadialHarmonicMode m p q h` for `q ≤ m`. -/
theorem contDiff_bargmannRadialHarmonicMode {n : ℕ} [NeZero n] (m p q : ℕ) (hqm : q ≤ m)
    (h : MvPolynomial.biharmonicSphereSubmodule n p q) :
    ContDiff ℝ ∞ (bargmannRadialHarmonicMode m p q h) := by
  have heq : bargmannRadialHarmonicMode m p q h =
      fun z ↦ MvPolynomial.evalComplexConj z (bargmannRadialHarmonicPoly m p q h) :=
    funext (bargmannRadialHarmonicMode_eq_evalComplexConj m p q hqm h)
  rw [heq]
  exact (contDiff_and_poly_growth_evalComplexConj _).1

/-- Square-integrability of `bargmannRadialHarmonicMode m p q h` with respect to
`complexGaussianMeasure n` when `q ≤ m`. -/
theorem memLp_bargmannRadialHarmonicMode {n : ℕ} [NeZero n] (m p q : ℕ) (hqm : q ≤ m)
    (h : MvPolynomial.biharmonicSphereSubmodule n p q) :
    MemLp (bargmannRadialHarmonicMode m p q h) 2 (complexGaussianMeasure n) := by
  have heq : bargmannRadialHarmonicMode m p q h =
      fun z ↦ MvPolynomial.evalComplexConj z (bargmannRadialHarmonicPoly m p q h) :=
    funext (bargmannRadialHarmonicMode_eq_evalComplexConj m p q hqm h)
  rw [heq]
  exact memLp_evalComplexConj _

private lemma euler_fderiv_radialHarmonicExtension {n p q : ℕ} [NeZero n]
    (h : MvPolynomial.biharmonicSphereSubmodule n p q) (z : EuclideanSpace ℂ (Fin n)) :
    fderiv ℝ (radialHarmonicExtension h) z z = ((p + q : ℕ) : ℂ) * radialHarmonicExtension h z := by
  have hP := ((biharmonicPolyEquivSphere n p q).symm h).2
  have hbi := (MvPolynomial.mem_biharmonicSubmodule_iff.mp hP).1
  have hs := (contDiff_and_poly_growth_evalComplexConj
    ((biharmonicPolyEquivSphere n p q).symm h).1).1
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • z) z 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add z
  have h1 : HasDerivAt (fun t : ℝ ↦ radialHarmonicExtension h (z + t • z))
      (fderiv ℝ (radialHarmonicExtension h) z z) 0 := by
    have hd : HasFDerivAt (radialHarmonicExtension h)
        (fderiv ℝ (radialHarmonicExtension h) z) (z + (0 : ℝ) • z) := by
      rw [zero_smul, add_zero, radialHarmonicExtension_def]
      exact (hs.differentiable (by simp) z).hasFDerivAt
    exact hd.comp_hasDerivAt 0 hline
  have heq : (fun t : ℝ ↦ radialHarmonicExtension h (z + t • z)) =
      fun t : ℝ ↦ (((1 + t) ^ (p + q) : ℝ) : ℂ) * radialHarmonicExtension h z := by
    ext t
    have hsm : z + t • z = ((1 + t : ℝ) : ℂ) • z := by
      change z + t • z = (1 + t : ℝ) • z
      rw [add_smul, one_smul]
    rw [hsm, radialHarmonicExtension_def]
    dsimp only
    rw [evalComplexConj_smul_of_isBihomogeneous hbi, Complex.conj_ofReal, ← pow_add,
      Complex.ofReal_pow]
  have h2 : HasDerivAt (fun t : ℝ ↦ (((1 + t) ^ (p + q) : ℝ) : ℂ) * radialHarmonicExtension h z)
      (((p + q : ℕ) : ℂ) * radialHarmonicExtension h z) 0 := by
    have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    have hd1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (p + q)) ((p + q : ℕ) : ℝ) 0 :=
      (hadd.pow (p + q)).congr_deriv (by simp)
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hd1).mul_const
      (radialHarmonicExtension h z)
  rw [heq] at h1
  exact h1.unique h2

private lemma conjWirtingerDeriv_radialHarmonicExtension {n p q : ℕ} [NeZero n]
    (h : MvPolynomial.biharmonicSphereSubmodule n p q) (z : EuclideanSpace ℂ (Fin n)) :
    TauCeti.conjWirtingerDeriv (radialHarmonicExtension h) z z =
      (q : ℂ) * radialHarmonicExtension h z := by
  have hP := ((biharmonicPolyEquivSphere n p q).symm h).2
  have hbi := (MvPolynomial.mem_biharmonicSubmodule_iff.mp hP).1
  have hs : ContDiff ℝ ∞ (radialHarmonicExtension h) := by
    rw [radialHarmonicExtension_def]
    exact (contDiff_and_poly_growth_evalComplexConj
      ((biharmonicPolyEquivSphere n p q).symm h).1).1
  rw [TauCeti.conjWirtingerDeriv_apply_eq_conjWirtingerDeriv_line
    (hs.differentiable (by simp) z) z]
  have heq : (fun t : ℂ ↦ radialHarmonicExtension h (z + t • z)) =
      fun t : ℂ ↦ (1 + t) ^ p * (starRingEnd ℂ (1 + t)) ^ q * radialHarmonicExtension h z := by
    ext t
    rw [show z + t • z = (1 + t) • z by rw [add_smul, one_smul], radialHarmonicExtension_def]
    dsimp only
    rw [evalComplexConj_smul_of_isBihomogeneous hbi]
  rw [heq]
  have hf1 : DifferentiableAt ℂ (fun t : ℂ ↦ (1 + t) ^ p) 0 := by fun_prop
  have hc : DifferentiableAt ℝ (fun t : ℂ ↦ starRingEnd ℂ (1 + t)) 0 :=
    Complex.conjCLE.differentiableAt.comp 0 (differentiableAt_id.const_add 1)
  have hf2 : DifferentiableAt ℝ (fun t : ℂ ↦ (starRingEnd ℂ (1 + t)) ^ q) 0 := hc.pow q
  have hcw_c : TauCeti.conjWirtingerDeriv (fun t : ℂ ↦ starRingEnd ℂ (1 + t)) 0 1 = 1 := by
    have hfd : fderiv ℝ (fun t : ℂ ↦ starRingEnd ℂ (1 + t)) 0 =
        Complex.conjCLE.toContinuousLinearMap :=
      (Complex.conjCLE.hasFDerivAt.comp 0 ((hasFDerivAt_id (0 : ℂ)).const_add 1)).fderiv
    rw [TauCeti.conjWirtingerDeriv_apply, hfd]
    simp [smul_eq_mul]; norm_num
  let g : ℂ → ℂ := fun t ↦ (1 + t) ^ p * (starRingEnd ℂ (1 + t)) ^ q
  have hg : DifferentiableAt ℝ g 0 := (hf1.restrictScalars ℝ).mul hf2
  have hprod : TauCeti.conjWirtingerDeriv
      (fun t : ℂ ↦ g t • radialHarmonicExtension h z) 0 1 =
      (q : ℂ) * radialHarmonicExtension h z := by
    rw [TauCeti.conjWirtingerDeriv_smul_apply hg (differentiableAt_const _) 1,
      (differentiableAt_const _).conjWirtingerDeriv_eq_zero,
      zero_apply, smul_zero, zero_add]
    dsimp only [g]
    rw [TauCeti.conjWirtingerDeriv_fun_mul (hf1.restrictScalars ℝ) hf2,
      hf1.conjWirtingerDeriv_eq_zero, smul_zero, add_zero, smul_apply,
      TauCeti.conjWirtingerDeriv_fun_pow hc q, smul_apply, hcw_c]
    simp [smul_eq_mul]
  simpa only [g, smul_eq_mul] using hprod

/-- PDE eigenvalue action $\widetilde{\Delta} f = m f$ everywhere on $\mathbb{C}^n$ for `q ≤ m`. -/
theorem magneticLaplacianDiff_bargmannRadialHarmonicMode {n : ℕ} [NeZero n] (m p q : ℕ)
    (hqm : q ≤ m) (h : MvPolynomial.biharmonicSphereSubmodule n p q) :
    magneticLaplacianDiff (bargmannRadialHarmonicMode m p q h) =
      (m : ℂ) • bargmannRadialHarmonicMode m p q h := by
  let ρ : ℝ → ℝ := fun s ↦ (radialLaguerrePoly n m p q).eval s
  let u : EuclideanSpace ℂ (Fin n) → ℂ := radialHarmonicExtension h
  have hρ_cd : ContDiff ℝ ∞ ρ := polynomial_contDiff (radialLaguerrePoly n m p q)
  have hu_cd : ContDiff ℝ ∞ u := by
    rw [show u = radialHarmonicExtension h from rfl, radialHarmonicExtension_def]
    exact (contDiff_and_poly_growth_evalComplexConj
      ((biharmonicPolyEquivSphere n p q).symm h).1).1
  have hns_cd : ContDiff ℝ ∞ (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2) := by
    have heq : (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2) = fun z ↦ ⟪z, z⟫_ℝ := by
      ext z; exact (real_inner_self_eq_norm_sq z).symm
    rw [heq]; exact contDiff_id.inner ℝ contDiff_id
  have hf_eq : bargmannRadialHarmonicMode m p q h = fun z ↦ ρ (‖z‖ ^ 2) • u z := by
    ext z
    rw [bargmannRadialHarmonicMode_def]
    dsimp only
    rw [kummerM_neg_add_eq_genLaguerre (n := n) m p q hqm (‖z‖ ^ 2), Complex.real_smul]
    simp only [ρ, radialLaguerrePoly, eval_mul, eval_C, Complex.ofReal_mul]
    ring
  have hsm : ContDiff ℝ 2 (fun z : EuclideanSpace ℂ (Fin n) ↦ ρ (‖z‖ ^ 2) • u z) :=
    (hρ_cd.comp hns_cd |>.of_le (by simp)).smul (hu_cd.of_le (by simp))
  ext z
  rw [hf_eq, magneticLaplacianDiff_eq_laplacian hsm]
  have hlap : Δ (fun w : EuclideanSpace ℂ (Fin n) ↦ ρ (‖w‖ ^ 2) • u w) z =
      ρ (‖z‖ ^ 2) • Δ u z +
        (2 : ℝ) • fderiv ℝ u z (∇ (fun w : EuclideanSpace ℂ (Fin n) ↦ ρ (‖w‖ ^ 2)) z) +
        Δ (fun w : EuclideanSpace ℂ (Fin n) ↦ ρ (‖w‖ ^ 2)) z • u z :=
    ((hρ_cd.comp hns_cd).of_le (by simp) |>.contDiffAt).laplacian_fun_smul
      ((hu_cd.of_le (by simp)).contDiffAt)
  have hΔu : Δ u z = 0 := congr_fun (laplacian_radialHarmonicExtension h) z
  have hfd_ns : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦ ρ (‖w‖ ^ 2))
      (deriv ρ (‖z‖ ^ 2) • (2 • innerSL ℝ z)) z := by
    have hd : HasDerivAt ρ (deriv ρ (‖z‖ ^ 2)) (‖z‖ ^ 2) :=
      (hρ_cd.differentiable (by simp) (‖z‖ ^ 2)).hasDerivAt
    exact hd.comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hgrad : ∇ (fun w : EuclideanSpace ℂ (Fin n) ↦ ρ (‖w‖ ^ 2)) z =
      (2 * deriv ρ (‖z‖ ^ 2)) • z := by
    apply ext_inner_right ℝ; intro w
    rw [gradient, hfd_ns.fderiv, toDual_symm_apply]
    simp [inner_smul_left, innerSL_apply_apply]; ring
  have hlap_r : Δ (fun w : EuclideanSpace ℂ (Fin n) ↦ ρ (‖w‖ ^ 2)) z =
      4 * ‖z‖ ^ 2 * deriv (deriv ρ) (‖z‖ ^ 2) + 4 * (n : ℝ) * deriv ρ (‖z‖ ^ 2) := by
    rw [(hρ_cd.of_le (by simp)).laplacian_comp_norm_sq z]
    have hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
      rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
        Complex.finrank_real_complex, finrank_euclideanSpace_fin]
    rw [hdim]; push_cast; ring
  have hcw : TauCeti.conjWirtingerDeriv
      (fun w : EuclideanSpace ℂ (Fin n) ↦ ρ (‖w‖ ^ 2) • u w) z z =
      (ρ (‖z‖ ^ 2) : ℂ) * ((q : ℂ) * u z) + ((‖z‖ ^ 2 * deriv ρ (‖z‖ ^ 2) : ℝ) : ℂ) * u z := by
    let gρ : EuclideanSpace ℂ (Fin n) → ℝ := fun w ↦ ρ (‖w‖ ^ 2)
    have hc_eq : (fun w : EuclideanSpace ℂ (Fin n) ↦ ρ (‖w‖ ^ 2) • u w) =
        fun w ↦ (Complex.ofRealCLM ∘ gρ) w • u w := by
      ext w; simp [gρ, Complex.real_smul]
    rw [hc_eq, TauCeti.conjWirtingerDeriv_smul_apply
      (Complex.ofRealCLM.differentiableAt.comp z hfd_ns.differentiableAt)
      (hu_cd.differentiable (by simp) z) z,
      conjWirtingerDeriv_radialHarmonicExtension h z]
    have hcw_rad : TauCeti.conjWirtingerDeriv (Complex.ofRealCLM ∘ gρ) z z =
        ((‖z‖ ^ 2 * deriv ρ (‖z‖ ^ 2) : ℝ) : ℂ) := by
      have hfd_c : fderiv ℝ (Complex.ofRealCLM ∘ gρ) z =
          Complex.ofRealCLM.comp (deriv ρ (‖z‖ ^ 2) • (2 • innerSL ℝ z)) :=
        (Complex.ofRealCLM.hasFDerivAt.comp z hfd_ns).fderiv
      have hiz : ⟪z, Complex.I • z⟫_ℝ = 0 := by
        rw [PiLp.inner_apply]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [Complex.inner]; ring
      rw [TauCeti.conjWirtingerDeriv_apply, hfd_c]
      simp only [ContinuousLinearMap.comp_apply, smul_apply, nsmul_eq_mul,
        smul_eq_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq, hiz, mul_zero,
        Complex.ofRealCLM_apply, Complex.ofReal_zero, add_zero]
      push_cast; ring
    rw [hcw_rad]
    simp only [Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    rfl
  have hode : ‖z‖ ^ 2 * deriv (deriv ρ) (‖z‖ ^ 2) +
      ((n + p + q : ℝ) - ‖z‖ ^ 2) * deriv ρ (‖z‖ ^ 2) + ((m - q : ℕ) : ℝ) * ρ (‖z‖ ^ 2) = 0 := by
    let c : ℝ := ((m - q).factorial : ℝ) * Real.Gamma (n + p + q) / Real.Gamma (m + p + n)
    have hpoly := congrArg (Polynomial.eval (‖z‖ ^ 2))
      (Polynomial.genLaguerre_ode ℝ ((n + p + q - 1 : ℕ) : ℝ) (m - q))
    have hd1 : deriv ρ = fun t ↦ (radialLaguerrePoly n m p q).derivative.eval t :=
      funext fun t ↦ (Polynomial.hasDerivAt (radialLaguerrePoly n m p q) t).deriv
    have hd2 : deriv (deriv ρ) =
        fun t ↦ (radialLaguerrePoly n m p q).derivative.derivative.eval t :=
      funext fun t ↦ by
        rw [hd1]; exact (Polynomial.hasDerivAt (radialLaguerrePoly n m p q).derivative t).deriv
    have ha1 : ((n + p + q - 1 : ℕ) : ℝ) + 1 = (n : ℝ) + p + q := by
      have := NeZero.one_le (n := n)
      exact_mod_cast (by omega : (n + p + q - 1) + 1 = n + p + q)
    rw [hd2, hd1]
    simp only [ρ, radialLaguerrePoly, derivative_C_mul, eval_mul, eval_C]
    simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_zero, ha1] at hpoly
    linear_combination c * hpoly
  have hode_c : ((‖z‖ ^ 2 * deriv (deriv ρ) (‖z‖ ^ 2) +
      ((n + p + q : ℝ) - ‖z‖ ^ 2) * deriv ρ (‖z‖ ^ 2) + ((m : ℝ) - q) * ρ (‖z‖ ^ 2) : ℝ) : ℂ) =
      0 := by
    rw [← Nat.cast_sub hqm, hode, Complex.ofReal_zero]
  rw [hlap, hΔu, hgrad, hlap_r, map_smul, euler_fderiv_radialHarmonicExtension h z, hcw]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  push_cast at hode_c ⊢
  linear_combination (-u z) * hode_c

/-- Radial-harmonic mode `bargmannRadialHarmonicMode m p q h` as an element of
$L^2(\mathbb{C}^n, d\gamma_n)$ for $q \le m$. -/
noncomputable def bargmannRadialHarmonicLp (n m p q : ℕ) [NeZero n] (hqm : q ≤ m)
    (h : MvPolynomial.biharmonicSphereSubmodule n p q) : Lp ℂ 2 (complexGaussianMeasure n) :=
  (memLp_bargmannRadialHarmonicMode m p q hqm h).toLp (bargmannRadialHarmonicMode m p q h)

theorem bargmannRadialHarmonicLp_def (n m p q : ℕ) [NeZero n] (hqm : q ≤ m)
    (h : MvPolynomial.biharmonicSphereSubmodule n p q) :
    bargmannRadialHarmonicLp n m p q hqm h =
      (memLp_bargmannRadialHarmonicMode m p q hqm h).toLp (bargmannRadialHarmonicMode m p q h) := by
  rfl

theorem coeFn_bargmannRadialHarmonicLp {n m p q : ℕ} [NeZero n] (hqm : q ≤ m)
    (h : MvPolynomial.biharmonicSphereSubmodule n p q) :
    (bargmannRadialHarmonicLp n m p q hqm h : EuclideanSpace ℂ (Fin n) → ℂ)
      =ᵐ[complexGaussianMeasure n] bargmannRadialHarmonicMode m p q h :=
  MemLp.coeFn_toLp _

/-- Every radial-harmonic mode with $q \le m$ belongs to the generalized Bargmann eigenspace
$A_m^2(\mathbb{C}^n)$. -/
theorem bargmannRadialHarmonicLp_mem_generalizedBargmannSubmodule {n : ℕ} [NeZero n]
    (m p q : ℕ) (hqm : q ≤ m) (h : MvPolynomial.biharmonicSphereSubmodule n p q) :
    bargmannRadialHarmonicLp n m p q hqm h ∈ generalizedBargmannSubmodule n (m : ℂ) := by
  rw [mem_generalizedBargmannSubmodule_nat_iff_inner_eq_zero]
  intro αβ hne
  let mode := bargmannRadialHarmonicMode m p q h
  have hmode_eq : mode = fun z ↦
      MvPolynomial.evalComplexConj z (bargmannRadialHarmonicPoly m p q h) :=
    funext (bargmannRadialHarmonicMode_eq_evalComplexConj m p q hqm h)
  obtain ⟨hmode_cd, C, D, hC_nn, hbd⟩ := contDiff_and_poly_growth_evalComplexConj
    (bargmannRadialHarmonicPoly m p q h)
  rw [← hmode_eq] at hmode_cd hbd
  have hbd1 : ∀ z, ‖mode z‖ ≤ C * (1 + ‖z‖ ^ 2) ^ D := fun z ↦ by
    simpa only [congr_fun hmode_eq z] using (hbd z).1
  obtain ⟨Cχ, hχ_ex⟩ := TauCeti.exists_forall_contDiff_cutoff_ball_norm_laplacian_le
    (E := EuclideanSpace ℂ (Fin n))
  choose χ hχ_smooth hχ_cpt hχ_one _ hχ_df hχ_lap hχ_icc using
    fun k : ℕ ↦ hχ_ex ((k : ℝ) + 1) (by positivity)
  let φ : ℕ → EuclideanSpace ℂ (Fin n) → ℂ := fun k z ↦ (χ k z : ℝ) • mode z
  have hφ_smooth : ∀ k : ℕ, ContDiff ℝ ∞ (φ k) := fun k ↦
    (Complex.ofRealCLM.contDiff.comp (hχ_smooth k)).smul hmode_cd
  have hφ_cpt : ∀ k : ℕ, HasCompactSupport (φ k) := fun k ↦
    (hχ_cpt k).comp_left Complex.ofReal_zero |>.smul_right
  have hφ_mem : ∀ k : ℕ, MemLp (φ k) 2 (complexGaussianMeasure n) := fun k ↦
    (hφ_smooth k).continuous.memLp_of_hasCompactSupport (hφ_cpt k)
  let u : ℕ → Lp ℂ 2 (complexGaussianMeasure n) := fun k ↦ (hφ_mem k).toLp (φ k)
  have hu_dom : ∀ k : ℕ, u k ∈ (magneticLaplacianCore n).domain := fun k ↦ by
    rw [magneticLaplacianCore_domain]
    exact (mem_smoothCompactDomain_iff (u k)).mpr
      ⟨φ k, hφ_smooth k, hφ_cpt k, (hφ_mem k).coeFn_toLp⟩
  let e := complexHermiteHilbertBasis n αβ
  let lam_e : ℂ := ((∑ j : Fin n, αβ.2 j : ℕ) : ℂ)
  have hinner_eq : ∀ k : ℕ,
      ⟪e, (magneticLaplacianCore n) ⟨u k, hu_dom k⟩⟫_ℂ = lam_e * ⟪e, u k⟫_ℂ := fun k ↦ by
    have hmem_m := (magneticLaplacianCore_le_magneticLaplacian n).1 (hu_dom k)
    have hcore_m : (magneticLaplacianCore n) ⟨u k, hu_dom k⟩ =
        magneticLaplacian n ⟨u k, hmem_m⟩ := (magneticLaplacianCore_le_magneticLaplacian n).2 rfl
    have hsymm := ((isSelfAdjoint_magneticLaplacian n).isFormalAdjoint
      ⟨e, complexHermiteHilbertBasis_mem_magneticLaplacian_domain αβ⟩ ⟨u k, hmem_m⟩).symm
    rw [hcore_m, hsymm, magneticLaplacian_complexHermiteHilbertBasis αβ, inner_smul_left]
    dsimp only [e, lam_e]; simp
  have h1le : ∀ z : EuclideanSpace ℂ (Fin n),
      (1 + ‖z‖ ^ 2) ^ D ≤ (1 + ‖z‖ ^ 2) ^ (D + 1) := fun z ↦
    pow_le_pow_right₀ (by linarith [sq_nonneg ‖z‖]) (Nat.le_succ D)
  have hz_le : ∀ z : EuclideanSpace ℂ (Fin n),
      ‖z‖ * (1 + ‖z‖ ^ 2) ^ D ≤ (1 + ‖z‖ ^ 2) ^ (D + 1) := fun z ↦ by
    have h1 : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1)]
    calc ‖z‖ * (1 + ‖z‖ ^ 2) ^ D ≤ (1 + ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2) ^ D := by gcongr
      _ = (1 + ‖z‖ ^ 2) ^ (D + 1) := by ring
  let K : ℝ := max Cχ 0 + 1
  let Cbd : ℝ := ((m : ℝ) + 4 * K) * C + 1
  have hK1 : 1 ≤ K := by dsimp [K]; linarith [le_max_right Cχ 0]
  have hK_pos : 0 < K := by linarith
  have hCbd_nn : 0 ≤ Cbd := by positivity
  have hC_le : C ≤ Cbd := by dsimp [Cbd]; nlinarith [Nat.cast_nonneg (α := ℝ) m, hK1, hC_nn]
  have hbd1' : ∀ z, ‖mode z‖ ≤ C * (1 + ‖z‖ ^ 2) ^ (D + 1) := fun z ↦
    (hbd1 z).trans (mul_le_mul_of_nonneg_left (h1le z) hC_nn)
  have hbd2' : ∀ z, ‖fderiv ℝ mode z‖ ≤ C * (1 + ‖z‖ ^ 2) ^ (D + 1) := fun z ↦
    (hbd z).2.trans (mul_le_mul_of_nonneg_left (h1le z) hC_nn)
  let bound : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦
    Cbd * (‖(e : EuclideanSpace ℂ (Fin n) → ℂ) z‖ * (1 + ‖z‖ ^ 2) ^ (D + 1))
  have hbound_int : Integrable bound (complexGaussianMeasure n) :=
    ((Lp.memLp e).norm.integrable_mul (memLp_one_add_norm_sq_pow (D + 1))).const_mul Cbd
  have hL2_inn : ∀ (g : EuclideanSpace ℂ (Fin n) → ℂ) (hg : MemLp g 2 (complexGaussianMeasure n)),
      ⟪e, hg.toLp g⟫_ℂ =
        ∫ z, starRingEnd ℂ ((e : _ → ℂ) z) * g z ∂complexGaussianMeasure n := fun g hg ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with z hz
    rw [hz, RCLike.inner_apply, mul_comm]
  have hu_lim : Tendsto (fun k ↦ ⟪e, u k⟫_ℂ) atTop
      (𝓝 ⟪e, bargmannRadialHarmonicLp n m p q hqm h⟫_ℂ) := by
    have heq_int : ∀ k, ⟪e, u k⟫_ℂ = ∫ z, starRingEnd ℂ ((e : _ → ℂ) z) * φ k z
        ∂complexGaussianMeasure n := fun k ↦ hL2_inn (φ k) (hφ_mem k)
    have hlim_int : ⟪e, bargmannRadialHarmonicLp n m p q hqm h⟫_ℂ =
        ∫ z, starRingEnd ℂ ((e : _ → ℂ) z) * mode z ∂complexGaussianMeasure n :=
      hL2_inn mode (memLp_bargmannRadialHarmonicMode m p q hqm h)
    simp_rw [heq_int, hlim_int]
    refine tendsto_integral_of_dominated_convergence bound
      (fun k ↦ (Lp.memLp e).aestronglyMeasurable.star.mul
        (hφ_smooth k).continuous.aestronglyMeasurable)
      hbound_int (fun k ↦ Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun z ↦ ?_)
    · have hχ1 : |χ k z| ≤ 1 := abs_le.mpr ⟨by linarith [(hχ_icc k z).1], (hχ_icc k z).2⟩
      rw [norm_mul, RingHomIsometric.norm_map]
      dsimp only [φ]
      rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖(e : _ → ℂ) z‖ * (|χ k z| * ‖mode z‖)
          ≤ ‖(e : _ → ℂ) z‖ * (1 * (C * (1 + ‖z‖ ^ 2) ^ (D + 1))) := by gcongr; exact hbd1' z
        _ = C * (‖(e : _ → ℂ) z‖ * (1 + ‖z‖ ^ 2) ^ (D + 1)) := by ring
        _ ≤ Cbd * (‖(e : _ → ℂ) z‖ * (1 + ‖z‖ ^ 2) ^ (D + 1)) := by gcongr
    · obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      have hzlt : ‖z‖ < (k : ℝ) + 1 := by
        have hkR : (N : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      simp [φ, (hχ_one k z hzlt).self_of_nhds]
  have hAu_lim : Tendsto (fun k ↦ ⟪e, (magneticLaplacianCore n) ⟨u k, hu_dom k⟩⟫_ℂ) atTop
      (𝓝 ((m : ℂ) * ⟪e, bargmannRadialHarmonicLp n m p q hqm h⟫_ℂ)) := by
    have heq_int : ∀ k, ⟪e, (magneticLaplacianCore n) ⟨u k, hu_dom k⟩⟫_ℂ =
        ∫ z, starRingEnd ℂ ((e : _ → ℂ) z) * magneticLaplacianDiff (φ k) z
          ∂complexGaussianMeasure n := fun k ↦ by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_magneticLaplacianCore_of_rep ⟨u k, hu_dom k⟩
        (hφ_smooth k) (hφ_cpt k) (hφ_mem k).coeFn_toLp] with z hz
      rw [hz, RCLike.inner_apply, mul_comm]
    have hlim_int : (m : ℂ) * ⟪e, bargmannRadialHarmonicLp n m p q hqm h⟫_ℂ =
        ∫ z, starRingEnd ℂ ((e : _ → ℂ) z) * ((m : ℂ) * mode z)
          ∂complexGaussianMeasure n := by
      rw [bargmannRadialHarmonicLp_def, hL2_inn mode (memLp_bargmannRadialHarmonicMode m p q hqm h),
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); ring
    simp_rw [heq_int, hlim_int]
    refine tendsto_integral_of_dominated_convergence bound
      (fun k ↦ (Lp.memLp e).aestronglyMeasurable.star.mul ?_)
      hbound_int (fun k ↦ Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun z ↦ ?_)
    · have heq_ml : magneticLaplacianDiff (φ k) = fun z ↦
          -(1 / 4 : ℂ) * Δ (φ k) z + TauCeti.conjWirtingerDeriv (φ k) z z :=
        funext (magneticLaplacianDiff_eq_laplacian ((hφ_smooth k).of_le (by simp)))
      rw [heq_ml]
      refine Continuous.aestronglyMeasurable <|
        (continuous_const.mul ((hφ_smooth k).of_le (by simp)).continuous_laplacian).add ?_
      have hD1 : Continuous (fderiv ℝ (φ k)) := (hφ_smooth k).continuous_fderiv (by simp)
      simp_rw [TauCeti.conjWirtingerDeriv_apply]
      exact (continuous_const (y := (2⁻¹ : ℂ))).smul ((hD1.clm_apply continuous_id).add
        ((continuous_const (y := Complex.I)).smul (hD1.clm_apply
          ((continuous_const (y := Complex.I)).smul continuous_id))))
    · have hχ2 : ContDiffAt ℝ 2 (χ k) z := (hχ_smooth k).of_le (by simp) |>.contDiffAt
      have hm2 : ContDiffAt ℝ 2 mode z := (hmode_cd.of_le (by simp)).contDiffAt
      have heig_pt : magneticLaplacianDiff mode z = (m : ℂ) * mode z := by
        simpa [mode] using
          congr_fun (magneticLaplacianDiff_bargmannRadialHarmonicMode m p q hqm h) z
      have hdiff_id : magneticLaplacianDiff (φ k) z =
          ((χ k z : ℝ) : ℂ) * ((m : ℂ) * mode z) -
            (1 / 4 : ℂ) * ((2 : ℝ) • fderiv ℝ mode z (∇ (χ k) z) + Δ (χ k) z • mode z) +
            TauCeti.conjWirtingerDeriv (Complex.ofRealCLM ∘ χ k) z z * mode z := by
        have hlap_smul := hχ2.laplacian_fun_smul hm2
        have hcw_smul := TauCeti.conjWirtingerDeriv_smul_apply
          (Complex.ofRealCLM.differentiableAt.comp z (hχ2.differentiableAt (by norm_num)))
          (hm2.differentiableAt (by norm_num)) z
        have hml1 := magneticLaplacianDiff_eq_laplacian ((hφ_smooth k).of_le (by simp)) z
        have hml2 := magneticLaplacianDiff_eq_laplacian (hmode_cd.of_le (by simp)) z
        change magneticLaplacianDiff (fun y ↦ χ k y • mode y) z = _
        rw [hml1, hlap_smul]
        change -(1 / 4 : ℂ) * (χ k z • Δ mode z + (2 : ℝ) • fderiv ℝ mode z (∇ (χ k) z) +
            Δ (χ k) z • mode z) +
          TauCeti.conjWirtingerDeriv (fun y ↦ (Complex.ofRealCLM ∘ χ k) y • mode y) z z = _
        rw [hcw_smul, Complex.real_smul, Complex.real_smul, Complex.real_smul, ← heig_pt, hml2]
        simp only [Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]; ring
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hKb1 : Cχ / ((k : ℝ) + 1) ≤ K := div_le_of_le_mul₀ (by positivity) hK_pos.le
        (le_mul_of_one_le_right hK_pos.le hk1 |>.trans' (by dsimp [K]; linarith [le_max_left Cχ 0]))
      have hKb2 : Cχ / ((k : ℝ) + 1) ^ 2 ≤ K := div_le_of_le_mul₀ (by positivity) hK_pos.le
        (le_mul_of_one_le_right hK_pos.le (by nlinarith) |>.trans'
          (by dsimp [K]; linarith [le_max_left Cχ 0]))
      have hgrad_le : ‖∇ (χ k) z‖ ≤ K := by
        rw [gradient, LinearIsometryEquiv.norm_map]; exact (hχ_df k z).trans hKb1
      have hlap_le : ‖Δ (χ k) z‖ ≤ K := (hχ_lap k z).trans hKb2
      have hCW_le : ‖TauCeti.conjWirtingerDeriv (Complex.ofRealCLM ∘ χ k) z z‖ ≤ K * ‖z‖ := by
        refine (TauCeti.norm_conjWirtingerDeriv_apply_le _ _ _).trans ?_
        have hfd : fderiv ℝ (Complex.ofRealCLM ∘ χ k) z =
            Complex.ofRealCLM.comp (fderiv ℝ (χ k) z) :=
          (Complex.ofRealCLM.hasFDerivAt.comp z
            ((hχ_smooth k).differentiable (by simp) z).hasFDerivAt).fderiv
        rw [hfd]
        have h1 : ‖Complex.ofRealCLM‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp
        exact mul_le_mul_of_nonneg_right ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul h1 ((hχ_df k z).trans hKb1) (norm_nonneg _) zero_le_one).trans_eq
            (one_mul K))) (norm_nonneg _)
      have hχ1 : |χ k z| ≤ 1 := abs_le.mpr ⟨by linarith [(hχ_icc k z).1], (hχ_icc k z).2⟩
      have hm_le : ‖magneticLaplacianDiff (φ k) z‖ ≤ Cbd * (1 + ‖z‖ ^ 2) ^ (D + 1) := by
        rw [hdiff_id]
        have ht1 : ‖((χ k z : ℝ) : ℂ) * ((m : ℂ) * mode z)‖ ≤
            (m : ℝ) * C * (1 + ‖z‖ ^ 2) ^ (D + 1) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
          calc |χ k z| * ((m : ℝ) * ‖mode z‖)
              ≤ 1 * ((m : ℝ) * (C * (1 + ‖z‖ ^ 2) ^ (D + 1))) := by gcongr; exact hbd1' z
            _ = (m : ℝ) * C * (1 + ‖z‖ ^ 2) ^ (D + 1) := by ring
        have h2a : ‖(2 : ℝ) • fderiv ℝ mode z (∇ (χ k) z)‖ ≤
            2 * K * C * (1 + ‖z‖ ^ 2) ^ (D + 1) := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          calc 2 * ‖fderiv ℝ mode z (∇ (χ k) z)‖
              ≤ 2 * (‖fderiv ℝ mode z‖ * ‖∇ (χ k) z‖) := by
                gcongr; exact (fderiv ℝ mode z).le_opNorm _
            _ ≤ 2 * ((C * (1 + ‖z‖ ^ 2) ^ (D + 1)) * K) := by gcongr; exact hbd2' z
            _ = 2 * K * C * (1 + ‖z‖ ^ 2) ^ (D + 1) := by ring
        have h2b : ‖Δ (χ k) z • mode z‖ ≤ K * C * (1 + ‖z‖ ^ 2) ^ (D + 1) := by
          rw [Complex.real_smul, norm_mul, Complex.norm_real]
          calc ‖Δ (χ k) z‖ * ‖mode z‖
              ≤ K * (C * (1 + ‖z‖ ^ 2) ^ (D + 1)) := by gcongr; exact hbd1' z
            _ = K * C * (1 + ‖z‖ ^ 2) ^ (D + 1) := by ring
        have ht2 : ‖(1 / 4 : ℂ) * ((2 : ℝ) • fderiv ℝ mode z (∇ (χ k) z) +
              Δ (χ k) z • mode z)‖ ≤ 3 * K * C * (1 + ‖z‖ ^ 2) ^ (D + 1) := by
          rw [norm_mul, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
          have hsm : ‖(2 : ℝ) • fderiv ℝ mode z (∇ (χ k) z) + Δ (χ k) z • mode z‖ ≤
              3 * K * C * (1 + ‖z‖ ^ 2) ^ (D + 1) :=
            (norm_add_le _ _).trans ((add_le_add h2a h2b).trans_eq (by ring))
          calc (1 / 4 : ℝ) * ‖_‖ ≤ 1 * (3 * K * C * (1 + ‖z‖ ^ 2) ^ (D + 1)) := by gcongr; norm_num
            _ = 3 * K * C * (1 + ‖z‖ ^ 2) ^ (D + 1) := one_mul _
        have ht3 : ‖TauCeti.conjWirtingerDeriv (Complex.ofRealCLM ∘ χ k) z z * mode z‖ ≤
            K * C * (1 + ‖z‖ ^ 2) ^ (D + 1) := by
          rw [norm_mul]
          calc _ ≤ (K * ‖z‖) * (C * (1 + ‖z‖ ^ 2) ^ D) :=
                mul_le_mul hCW_le (hbd1 z) (norm_nonneg _) (by positivity)
            _ = K * C * (‖z‖ * (1 + ‖z‖ ^ 2) ^ D) := by ring
            _ ≤ K * C * (1 + ‖z‖ ^ 2) ^ (D + 1) := by gcongr; exact hz_le z
        refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
        calc _ ≤ ((m : ℝ) * C + 3 * K * C + K * C) * (1 + ‖z‖ ^ 2) ^ (D + 1) := by linarith
          _ ≤ Cbd * (1 + ‖z‖ ^ 2) ^ (D + 1) := by gcongr; dsimp [Cbd]; linarith
      rw [norm_mul, RingHomIsometric.norm_map]
      calc ‖(e : _ → ℂ) z‖ * ‖magneticLaplacianDiff (φ k) z‖
          ≤ ‖(e : _ → ℂ) z‖ * (Cbd * (1 + ‖z‖ ^ 2) ^ (D + 1)) := by gcongr
        _ = bound z := by dsimp only [bound]; ring
    · obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      have hzlt : ‖z‖ < (k : ℝ) + 1 := by
        have hkR : (N : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have hloc : φ k =ᶠ[𝓝 z] mode := by
        filter_upwards [hχ_one k z hzlt] with y hy; simp [φ, hy]
      have hml1 := magneticLaplacianDiff_eq_laplacian ((hφ_smooth k).of_le (by simp)) z
      have hml2 := magneticLaplacianDiff_eq_laplacian (hmode_cd.of_le (by simp)) z
      have hlap : Δ (φ k) z = Δ mode z := (laplacian_congr_nhds hloc).eq_of_nhds
      have hcw : TauCeti.conjWirtingerDeriv (φ k) z z = TauCeti.conjWirtingerDeriv mode z z := by
        rw [hloc.conjWirtingerDeriv_eq]
      have heig : magneticLaplacianDiff mode z = (m : ℂ) * mode z := by
        simpa [mode] using
          congr_fun (magneticLaplacianDiff_bargmannRadialHarmonicMode m p q hqm h) z
      rw [hml1, hlap, hcw, ← hml2, heig]
  have hAu_lim2 : Tendsto (fun k ↦ ⟪e, (magneticLaplacianCore n) ⟨u k, hu_dom k⟩⟫_ℂ) atTop
      (𝓝 (lam_e * ⟪e, bargmannRadialHarmonicLp n m p q hqm h⟫_ℂ)) := by
    simp_rw [hinner_eq]; exact hu_lim.const_mul lam_e
  have hsub : ((m : ℂ) - lam_e) * ⟪e, bargmannRadialHarmonicLp n m p q hqm h⟫_ℂ = 0 := by
    linear_combination tendsto_nhds_unique hAu_lim hAu_lim2
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (by
    dsimp only [lam_e]; exact_mod_cast hne.symm))

end RadialHarmonicModes

end Papers.arxiv_1210_7734
