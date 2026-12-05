module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasturi Varadarajan, Xin Xiao, "On the
   Sensitivity of Shape Fitting Problems", arXiv:1209.4893, https://arxiv.org/abs/1209.4893.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_1209_4893.Defs
public import Papers.arxiv_1209_4893.DimensionReduction

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import PaperLib.Geometry.Euclidean.AffineFlat
import Papers.arxiv_1209_4893.CoresetSensitivity
import Papers.arxiv_1209_4893.WarrenShattering
import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid

/-!
# Total Sensitivity Bounds for Subspace Approximation (Section 6)

This module formalizes Section 6 of Varadarajan–Xiao (`arXiv:1209.4893`, `main.tex:495-657`):

- **Definition 5** (`lpNorm`, `dualLpNorm`, `IsConditionedBasis`, `main.tex:498-500`):
  $(\alpha, \beta, z)$-conditioned bases of an $n \times m$ matrix $M$ of rank $\rho$ for
  $z \in [1, \infty)$.
- **Lemma 1** (`abs_mulVec_pow_le_of_isConditionedBasis`, `lem:linearalgebraresult`,
  `main.tex:502-506`): $|(Mu)_i|^z \le \|A_{i\cdot}\|_z^z \beta^z \|Mu\|_z^z$.
- **Well-conditioned basis existence (`exists_isConditionedBasis`)**: proved unconditionally under
  standard Lean axioms using John's maximal-volume ellipsoid theorem
  (`TauCeti.Analysis.InnerProductSpace.JohnEllipsoid`) for all $z \in [1, \infty)$ (matching
  Dasgupta–Drineas–Harb–Kumar–Mahoney, SIAM J. Comput. 2009):
  - $((d+1)^{1/z+1/2}, 1, z)$ for $1 \le z < 2$,
  - $((d+1)^{1/2}, 1, 2)$ for $z = 2$,
  - $((d+1)^{1/z+1/2}, (d+1)^{1/2 - 1/z}, z)$ for $z > 2$.
- **Lemma 2** (`multisetTotalSensitivity_hyperplane_*`, `totalSensitivity_hyperplane_*`,
  `lem: tshyperplane`, `main.tex:550-555`): total sensitivity of hyperplane fitting in
  $\mathbb{R}^d$ is at most $(d+1)^{1+z/2}$ ($1 \le z < 2$), $d+1$ ($z = 2$), $(d+1)^z$ ($z > 2$).
- **Corollary 1** (`multisetTotalSensitivity_jFlat_dimDependent_*`, `coro:jsubspace`,
  `main.tex:579-584`): dimension-dependent total sensitivity bounds for $j$-flat fitting.
- **Theorem 10** (`totalSensitivity_jFlat`, `thm:jsubspacetotalsensitivity`,
  `main.tex:648-653`): dimension-independent total sensitivity bounds $O((j+1)^{1+z/2})$
  ($1 \le z < 2$), $O(j+1)$ ($z = 2$), and $O_z((j+1)^z)$ ($z > 2$) for $j$-subspace fitting.
- **Theorem 11** (`exists_epsCoreset_jFlat`, `main.tex:659-661`): $\epsilon$-coresets for
  $j$-subspace fitting of size $O((j+1)^{3+z} d \epsilon^{-2})$ ($1 \le z < 2$),
  $O((j+1)^3 d \epsilon^{-2})$ ($z = 2$), and $O_z((j+1)^{2z+1} d \epsilon^{-2})$ ($z \ge 2$).
-/

namespace Papers.arxiv_1209_4893

public section

open scoped InnerProductSpace Matrix

/-! ### $\ell_z$ Norms, Dual Norms, and $(\alpha, \beta, z)$-Conditioned Bases (Definition 5) -/

section ConditionedBasis

/-- The $\ell_z$ norm $\|v\|_z = (\sum_i |v_i|^z)^{1/z}$ on $\mathbb{R}^n$ for $z > 0$. -/
noncomputable def lpNorm {n : ℕ} (z : ℝ) (v : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, |v i| ^ z) ^ (1 / z)

/-- The dual $\ell_{z'}$ norm on $\mathbb{R}^\rho$ ($1/z + 1/z' = 1$), defined as $\ell_\infty$
when $z = 1$ and as $\ell_{z/(z-1)}$ when $z > 1$. -/
noncomputable def dualLpNorm {ρ : ℕ} (z : ℝ) (u : Fin ρ → ℝ) : ℝ :=
  if z = 1 then
    ((Finset.univ.sup fun j : Fin ρ ↦ ‖u j‖₊ : NNReal) : ℝ)
  else
    (∑ j : Fin ρ, |u j| ^ (z / (z - 1))) ^ (1 - 1 / z)

/-- Nonnegativity of `lpNorm`. -/
lemma lpNorm_nonneg {n : ℕ} (z : ℝ) (v : Fin n → ℝ) : 0 ≤ lpNorm z v :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) z) _

/-- Nonnegativity of `dualLpNorm`. -/
lemma dualLpNorm_nonneg {ρ : ℕ} (z : ℝ) (u : Fin ρ → ℝ) : 0 ≤ dualLpNorm z u := by
  unfold dualLpNorm
  split_ifs
  · exact NNReal.coe_nonneg _
  · exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- Raising `lpNorm z v` to the $z$-th power recovers $\sum_i |v_i|^z$ (for $z > 0$). -/
lemma lpNorm_rpow {n : ℕ} {z : ℝ} (hz : 0 < z) (v : Fin n → ℝ) :
    (lpNorm z v) ^ z = ∑ i : Fin n, |v i| ^ z := by
  unfold lpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) z),
    one_div_mul_cancel hz.ne', Real.rpow_one]

/-- Evaluation of `lpNorm` at $z = 1$. -/
lemma lpNorm_one {n : ℕ} (v : Fin n → ℝ) : lpNorm 1 v = ∑ i : Fin n, |v i| := by
  simp [lpNorm]

/-- Evaluation of `lpNorm` at $z = 2$. -/
lemma lpNorm_two {n : ℕ} (v : Fin n → ℝ) : lpNorm 2 v = ‖WithLp.toLp 2 v‖ := by
  rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]
  unfold lpNorm
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Agreement between `lpNorm z` and the `PiLp (ENNReal.ofReal z)` norm for $1 \le z$. -/
private lemma lpNorm_eq_piLp_norm {n : ℕ} {z : ℝ} (hz : 1 ≤ z) (v : Fin n → ℝ) :
    lpNorm z v = ‖WithLp.toLp (ENNReal.ofReal z) v‖ := by
  have hzpos : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hp0 : ENNReal.ofReal z ≠ 0 := (ENNReal.ofReal_pos.mpr hzpos).ne'
  have hptop : ENNReal.ofReal z ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [PiLp.norm_eq_sum (ENNReal.toReal_pos hp0 hptop)]
  simp only [ENNReal.toReal_ofReal hzpos.le, Real.norm_eq_abs]
  rfl

/-- Discrete Hölder's inequality for `lpNorm` and `dualLpNorm` for all $z \ge 1$. -/
lemma abs_dotProduct_le_lpNorm_mul_dualLpNorm {ρ : ℕ} {z : ℝ} (hz : 1 ≤ z)
    (a u : Fin ρ → ℝ) :
    |∑ j : Fin ρ, a j * u j| ≤ lpNorm z a * dualLpNorm z u := by
  have habs_sum : |∑ j : Fin ρ, a j * u j| ≤ ∑ j : Fin ρ, |a j| * |u j| := by
    calc |∑ j : Fin ρ, a j * u j|
        ≤ ∑ j : Fin ρ, |a j * u j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin ρ, |a j| * |u j| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
  rcases eq_or_lt_of_le hz with rfl | hzgt
  · rw [lpNorm_one, dualLpNorm, ite_eq_left rfl]
    refine habs_sum.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hle : ‖u j‖₊ ≤ Finset.univ.sup fun k : Fin ρ ↦ ‖u k‖₊ :=
      Finset.le_sup (f := fun k : Fin ρ ↦ ‖u k‖₊) (Finset.mem_univ j)
    simpa [Real.norm_eq_abs] using (NNReal.coe_le_coe.mpr hle)
  · have hne1 : z ≠ 1 := hzgt.ne'
    have hconj : z.HolderConjugate (z / (z - 1)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨hzgt, ?_⟩
      have hzm1 : z - 1 ≠ 0 := sub_ne_zero.mpr hne1
      have hz0 : z ≠ 0 := by linarith
      field_simp [hzm1, hz0]
      ring
    have hholder := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin ρ))
      (fun j ↦ |a j|) (fun j ↦ |u j|) hconj
    simp only [abs_abs] at hholder
    have hexp : 1 / (z / (z - 1)) = 1 - 1 / z := by
      have hz0 : z ≠ 0 := by linarith
      have hzm1 : z - 1 ≠ 0 := sub_ne_zero.mpr hne1
      field_simp [hz0, hzm1]
    refine habs_sum.trans ?_
    unfold lpNorm dualLpNorm
    rw [ite_eq_right hne1, ← hexp]
    exact hholder

/-- **Definition 5** (`main.tex:498-500`): An $n \times \rho$ matrix $A$ is an
$(\alpha, \beta, z)$-conditioned basis for an $n \times m$ matrix $M$ of rank $\rho$
($z \in [1, \infty)$, $\alpha, \beta \ge 1$) if the columns of $A$ span the column space of $M$,
$\sum_{i, j} |A_{ij}|^z \le \alpha^z$, and $\|u\|_{z'} \le \beta \|A u\|_z$ for all
$u \in \mathbb{R}^\rho$. -/
structure IsConditionedBasis {n m ρ : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin ρ) ℝ) (α β z : ℝ) : Prop where
  /-- The exponent satisfies $z \ge 1$. -/
  hz : 1 ≤ z
  /-- Condition parameter $\alpha \ge 1$. -/
  hα : 1 ≤ α
  /-- Condition parameter $\beta \ge 1$. -/
  hβ : 1 ≤ β
  /-- The rank of $M$ equals $\rho$. -/
  hrank : Module.finrank ℝ (LinearMap.range M.mulVecLin) = ρ
  /-- The columns of $A$ span the column space of $M$. -/
  hspan : LinearMap.range A.mulVecLin = LinearMap.range M.mulVecLin
  /-- Entrywise $\ell_z$ bound $\sum_{i, j} |A_{ij}|^z \le \alpha^z$. -/
  hnorm_le : ∑ i : Fin n, ∑ j : Fin ρ, |A i j| ^ z ≤ α ^ z
  /-- Lower-isometry bound $\|u\|_{z'} \le \beta \|A u\|_z$. -/
  hdual_le : ∀ u : Fin ρ → ℝ, dualLpNorm z u ≤ β * lpNorm z (A.mulVec u)

/-- **Lemma 1** (`lem:linearalgebraresult`, `main.tex:502-506`):
If $A$ is an $(\alpha, \beta, z)$-conditioned basis for an $n \times m$ matrix $M$ of rank $\rho$
($z \ge 1$), then for every $u \in \mathbb{R}^m$ and every row $i$,
$|(Mu)_i|^z \le (\|A_{i\cdot}\|_z^z \cdot \beta^z) \|Mu\|_z^z$. -/
theorem abs_mulVec_pow_le_of_isConditionedBasis {n m ρ : ℕ} {M : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin n) (Fin ρ) ℝ} {α β z : ℝ} (hA : IsConditionedBasis M A α β z)
    (u : Fin m → ℝ) (i : Fin n) :
    |M.mulVec u i| ^ z ≤ ((lpNorm z (A i)) ^ z * β ^ z) * (lpNorm z (M.mulVec u)) ^ z := by
  have hcol : ∀ k : Fin m, ∃ c : Fin ρ → ℝ, A.mulVec c = M.mulVec (Pi.single k 1) := fun k ↦ by
    have hmem : M.mulVec (Pi.single k 1) ∈ LinearMap.range A.mulVecLin := by
      rw [hA.hspan]
      exact ⟨Pi.single k 1, rfl⟩
    exact hmem
  choose τCol hτCol using hcol
  let τ : Matrix (Fin ρ) (Fin m) ℝ := Matrix.of fun j k ↦ τCol k j
  have hM_eq : M.mulVec u = A.mulVec (τ.mulVec u) := by
    have hu_eq : u = ∑ k : Fin m, u k • Pi.single k (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    have hA_col : ∀ k : Fin m, A.mulVec (τ.mulVec (Pi.single k 1)) = M.mulVec (Pi.single k 1) := by
      intro k
      have hτk : τ.mulVec (Pi.single k 1) = τCol k := by
        ext j
        simp [τ, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hτk, hτCol k]
    calc M.mulVec u = M.mulVecLin (∑ k : Fin m, u k • Pi.single k (1 : ℝ)) := by rw [← hu_eq]; rfl
      _ = ∑ k : Fin m, u k • M.mulVec (Pi.single k 1) := by simp [map_sum, map_smul]
      _ = ∑ k : Fin m, u k • A.mulVec (τ.mulVec (Pi.single k 1)) := by
            refine Finset.sum_congr rfl fun k _ ↦ by rw [hA_col k]
      _ = A.mulVecLin (τ.mulVecLin (∑ k : Fin m, u k • Pi.single k (1 : ℝ))) := by
            simp [map_sum, map_smul]
      _ = A.mulVec (τ.mulVec u) := by rw [← hu_eq]; rfl
  have hstep : |M.mulVec u i| ≤ lpNorm z (A i) * β * lpNorm z (M.mulVec u) := by
    have hrow : M.mulVec u i = ∑ j : Fin ρ, A i j * (τ.mulVec u) j := by
      rw [hM_eq]; rfl
    rw [hrow]
    calc |∑ j : Fin ρ, A i j * (τ.mulVec u) j|
        ≤ lpNorm z (A i) * dualLpNorm z (τ.mulVec u) :=
          abs_dotProduct_le_lpNorm_mul_dualLpNorm hA.hz (A i) (τ.mulVec u)
      _ ≤ lpNorm z (A i) * (β * lpNorm z (A.mulVec (τ.mulVec u))) :=
          mul_le_mul_of_nonneg_left (hA.hdual_le (τ.mulVec u)) (lpNorm_nonneg z (A i))
      _ = lpNorm z (A i) * β * lpNorm z (M.mulVec u) := by rw [← hM_eq]; ring
  have hzpos : 0 < z := lt_of_lt_of_le zero_lt_one hA.hz
  have hβnn : 0 ≤ β := le_trans zero_le_one hA.hβ
  calc |M.mulVec u i| ^ z
      ≤ (lpNorm z (A i) * β * lpNorm z (M.mulVec u)) ^ z :=
        Real.rpow_le_rpow (abs_nonneg _) hstep hzpos.le
    _ = ((lpNorm z (A i)) ^ z * β ^ z) * (lpNorm z (M.mulVec u)) ^ z := by
        rw [Real.mul_rpow (mul_nonneg (lpNorm_nonneg _ _) hβnn) (lpNorm_nonneg _ _),
          Real.mul_rpow (lpNorm_nonneg _ _) hβnn]

/-- Monotonicity of $\ell_q$ norms for $2 \le q$: $\|u\|_q \le \|u\|_2$. -/
private lemma dualLpNorm_le_l2_of_le_two {ρ : ℕ} {z : ℝ} (hz1 : 1 ≤ z) (hz2 : z ≤ 2)
    (u : Fin ρ → ℝ) : dualLpNorm z u ≤ ‖WithLp.toLp 2 u‖ := by
  rcases eq_or_lt_of_le hz1 with rfl | hzgt
  · unfold dualLpNorm
    rw [ite_eq_left rfl]
    have hle_nn : (Finset.univ.sup fun j : Fin ρ ↦ ‖u j‖₊) ≤ ‖WithLp.toLp 2 u‖₊ := by
      refine Finset.sup_le fun j _ ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, PiLp.norm_eq_of_L2]
      have hj : ‖u j‖ ^ 2 ≤ ∑ k : Fin ρ, ‖u k‖ ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin ρ ↦ ‖u k‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ j)
      calc ‖u j‖ = Real.sqrt (‖u j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (∑ k : Fin ρ, ‖u k‖ ^ 2) := Real.sqrt_le_sqrt hj
    exact_mod_cast hle_nn
  · unfold dualLpNorm
    rw [ite_eq_right hzgt.ne']
    by_cases hu0 : ‖WithLp.toLp 2 u‖ = 0
    · have hall0 : ∀ j : Fin ρ, u j = 0 := fun j ↦ by
        have h1 : WithLp.toLp 2 u = 0 := norm_eq_zero.mp hu0
        exact congrFun (congrArg WithLp.ofLp h1) j
      have hz'pos : 0 < z / (z - 1) := div_pos (by linarith) (by linarith)
      have hexp_pos : 0 < 1 - 1 / z := by
        have : 1 / z < 1 := (div_lt_one (by linarith)).mpr hzgt
        linarith
      simp only [hall0, abs_zero, Real.zero_rpow hz'pos.ne', Finset.sum_const_zero,
        Real.zero_rpow hexp_pos.ne']
      exact norm_nonneg _
    · set R := ‖WithLp.toLp 2 u‖
      have hRpos : 0 < R := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
      set q := z / (z - 1)
      have hq_ge2 : 2 ≤ q := by
        dsimp only [q]
        rw [le_div_iff₀ (by linarith)]
        linarith
      have hq_pos : 0 < q := by linarith
      have hexp : 1 - 1 / z = 1 / q := by
        dsimp only [q]
        have hz0 : z ≠ 0 := by linarith
        have hzm1 : z - 1 ≠ 0 := by linarith
        field_simp [hz0, hzm1]
      have hdiv_le1 : ∀ j : Fin ρ, |u j| / R ≤ 1 := fun j ↦ by
        rw [div_le_one hRpos]
        have hj : ‖u j‖ ^ 2 ≤ ∑ k : Fin ρ, ‖u k‖ ^ 2 :=
          Finset.single_le_sum (f := fun k : Fin ρ ↦ ‖u k‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ j)
        rw [← Real.norm_eq_abs]
        calc ‖u j‖ = Real.sqrt (‖u j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (∑ k : Fin ρ, ‖u k‖ ^ 2) := Real.sqrt_le_sqrt hj
          _ = R := by dsimp only [R]; rw [PiLp.norm_eq_of_L2]
      have hsum_le1 : ∑ j : Fin ρ, (|u j| / R) ^ q ≤ 1 := by
        calc ∑ j : Fin ρ, (|u j| / R) ^ q
            ≤ ∑ j : Fin ρ, (|u j| / R) ^ (2 : ℝ) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              exact Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (abs_nonneg _) hRpos.le)
                (hdiv_le1 j) (by norm_num) hq_ge2
          _ = (∑ j : Fin ρ, |u j| ^ 2) / R ^ 2 := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
          _ = 1 := by
              have hRsq : R ^ 2 = ∑ j : Fin ρ, |u j| ^ 2 := by
                dsimp only [R]
                rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
                refine Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs]
              rw [← hRsq, div_self (pow_ne_zero 2 hRpos.ne')]
      have hsum_scaled : ∑ j : Fin ρ, |u j| ^ q ≤ R ^ q := by
        have h1 : (∑ j : Fin ρ, |u j| ^ q) / R ^ q ≤ 1 := by
          rw [Finset.sum_div]
          convert hsum_le1 using 1
          refine Finset.sum_congr rfl fun j _ ↦ (Real.div_rpow (abs_nonneg _) hRpos.le q).symm
        exact (div_le_one (Real.rpow_pos_of_pos hRpos q)).mp h1
      rw [hexp]
      calc (∑ j : Fin ρ, |u j| ^ q) ^ (1 / q)
          ≤ (R ^ q) ^ (1 / q) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
              hsum_scaled (by positivity)
        _ = R := by
            rw [← Real.rpow_mul hRpos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]

/-- Hölder comparison of $\ell_{z'}$ and $\ell_2$ for $z > 2$ ($1 < z' < 2$):
$\|u\|_{z'} \le \rho^{1/2 - 1/z} \|u\|_2$. -/
private lemma dualLpNorm_le_pow_mul_l2_of_gt_two {ρ : ℕ} {z : ℝ} (hz2 : 2 < z)
    (u : Fin ρ → ℝ) :
    dualLpNorm z u ≤ (ρ : ℝ) ^ ((1 / 2 : ℝ) - 1 / z) * ‖WithLp.toLp 2 u‖ := by
  have hz1 : z ≠ 1 := by linarith
  have hz0 : z ≠ 0 := by linarith
  have hzm1 : z - 1 ≠ 0 := by linarith
  unfold dualLpNorm
  rw [ite_eq_right hz1]
  set q := z / (z - 1)
  have hq_gt1 : 1 < q := by dsimp only [q]; rw [one_lt_div (by linarith)]; linarith
  have hq_lt2 : q < 2 := by dsimp only [q]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hq_pos : 0 < q := by linarith
  set p := 2 / q
  set p' := 2 / (2 - q)
  have hp_conj : p.HolderConjugate p' := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · dsimp only [p]; rw [one_lt_div hq_pos]; exact hq_lt2
    · dsimp only [p, p']
      have h2mq : 2 - q ≠ 0 := by linarith
      field_simp [hq_pos.ne', h2mq]
      ring
  have hholder := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin ρ))
    (fun j ↦ |u j| ^ q) (fun _ ↦ (1 : ℝ)) hp_conj
  have hterm_lhs : ∑ j : Fin ρ, |u j| ^ q * 1 = ∑ j : Fin ρ, |u j| ^ q := by simp
  have hterm_a : (∑ j : Fin ρ, (abs (|u j| ^ q)) ^ p) ^ (1 / p) = ‖WithLp.toLp 2 u‖ ^ q := by
    have hinner : ∑ j : Fin ρ, (abs (|u j| ^ q)) ^ p = ∑ j : Fin ρ, |u j| ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q), ← Real.rpow_mul (abs_nonneg _),
        show q * p = (2 : ℝ) by dsimp only [p]; field_simp [hq_pos.ne'],
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hinner, PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hexp : 1 / p = (1 / 2 : ℝ) * q := by dsimp only [p]; field_simp [hq_pos.ne']
    rw [hexp]
    congr 1
  have hterm_b : (∑ _j : Fin ρ, (|(1 : ℝ)|) ^ p') ^ (1 / p') = (ρ : ℝ) ^ (1 - q / 2) := by
    have hp'_pos : 0 < p' := div_pos (by norm_num) (by linarith)
    simp only [abs_one, Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    congr 1
    dsimp only [p']
    have h2mq : 2 - q ≠ 0 := by linarith
    field_simp [h2mq]
  rw [hterm_lhs, hterm_a, hterm_b] at hholder
  have hexp_q : 1 - 1 / z = 1 / q := by dsimp only [q]; field_simp [hz0, hzm1]
  rw [hexp_q]
  calc (∑ j : Fin ρ, |u j| ^ q) ^ (1 / q)
      ≤ (‖WithLp.toLp 2 u‖ ^ q * (ρ : ℝ) ^ (1 - q / 2)) ^ (1 / q) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
          hholder (by positivity)
    _ = (‖WithLp.toLp 2 u‖ ^ q) ^ (1 / q) * ((ρ : ℝ) ^ (1 - q / 2)) ^ (1 / q) :=
        Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) q)
          (Real.rpow_nonneg (Nat.cast_nonneg ρ) _)
    _ = ‖WithLp.toLp 2 u‖ * (ρ : ℝ) ^ ((1 - q / 2) * (1 / q)) := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq_pos.ne', Real.rpow_one,
          ← Real.rpow_mul (Nat.cast_nonneg ρ)]
    _ = (ρ : ℝ) ^ ((1 / 2 : ℝ) - 1 / z) * ‖WithLp.toLp 2 u‖ := by
        rw [mul_comm]
        congr 2
        dsimp only [q]
        field_simp [hz0, hzm1]
        ring

/-- **Existence of well-conditioned bases (Dasgupta–Drineas–Harb–Kumar–Mahoney 2009)**, proved
unconditionally via John's maximal-volume ellipsoid (`TauCeti.exists_isMaxVolumeEllipsoid`):
every $n \times m$ matrix $M$ of rank $\rho$ admits an $(\alpha, \beta, z)$-conditioned basis for
every $z \in [1, \infty)$ with:
- $(\alpha \beta)^z \le \rho^{1 + z / 2}$ for $1 \le z < 2$,
- $(\alpha \beta)^2 \le \rho$ for $z = 2$,
- $(\alpha \beta)^z \le \rho^z$ for $z > 2$. -/
theorem exists_isConditionedBasis {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) {z : ℝ} (hz : 1 ≤ z) :
    let ρ := Module.finrank ℝ (LinearMap.range M.mulVecLin)
    (1 ≤ z ∧ z < 2 → ∃ A : Matrix (Fin n) (Fin ρ) ℝ,
      IsConditionedBasis M A (max (ρ : ℝ) 1 ^ (1 / z + 1 / 2)) 1 z) ∧
    (z = 2 → ∃ A : Matrix (Fin n) (Fin ρ) ℝ,
      IsConditionedBasis M A (max (ρ : ℝ) 1 ^ (1 / 2 : ℝ)) 1 2) ∧
    (2 < z → ∃ A : Matrix (Fin n) (Fin ρ) ℝ,
      IsConditionedBasis M A (max (ρ : ℝ) 1 ^ (1 / z + 1 / 2))
        (max (ρ : ℝ) 1 ^ ((1 / 2 : ℝ) - 1 / z)) z) := by
  intro ρ
  have hzpos : 0 < z := lt_of_lt_of_le zero_lt_one hz
  by_cases hρ0 : ρ = 0
  · have hrange_bot : LinearMap.range M.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hρ0
    have hfin_empty : ∀ j : Fin ρ, False := fun j ↦ Nat.not_lt_zero j.val (hρ0 ▸ j.isLt)
    let A0 : Matrix (Fin n) (Fin ρ) ℝ := fun _ j ↦ False.elim (hfin_empty j)
    have hA0_span : LinearMap.range A0.mulVecLin = LinearMap.range M.mulVecLin := by
      rw [hrange_bot, eq_bot_iff]
      rintro _ ⟨u, rfl⟩
      rw [Submodule.mem_bot]
      ext i
      change ∑ j : Fin ρ, A0 i j * u j = 0
      exact Finset.sum_eq_zero fun j _ ↦ False.elim (hfin_empty j)
    have hA0_norm : ∑ i : Fin n, ∑ j : Fin ρ, |A0 i j| ^ z = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun j _ ↦ False.elim (hfin_empty j)
    have hA0_dual : ∀ u : Fin ρ → ℝ, dualLpNorm z u = 0 := fun u ↦ by
      unfold dualLpNorm
      split_ifs
      · have hsup : (Finset.univ.sup fun j : Fin ρ ↦ ‖u j‖₊) = 0 :=
          le_antisymm (Finset.sup_le fun j _ ↦ False.elim (hfin_empty j)) bot_le
        simp [hsup]
      · have hsum : ∑ j : Fin ρ, |u j| ^ (z / (z - 1)) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ False.elim (hfin_empty j)
        have hexp : 1 - 1 / z ≠ 0 := by
          intro h0
          have h1 : 1 / z = 1 := by linarith
          have hz1 : z = 1 := by field_simp [hzpos.ne'] at h1; linarith
          exact ‹¬ z = 1› hz1
        rw [hsum, Real.zero_rpow hexp]
    have hmax1 : max (ρ : ℝ) 1 = 1 := by rw [hρ0]; norm_num
    refine ⟨fun _ ↦ ⟨A0, ⟨hz, by rw [hmax1, Real.one_rpow], le_rfl, rfl, hA0_span,
        by rw [hA0_norm, hmax1, Real.one_rpow, Real.one_rpow]; exact zero_le_one,
        fun u ↦ by rw [hA0_dual u, one_mul]; exact lpNorm_nonneg z _⟩⟩,
      fun hz2 ↦ ⟨A0, ⟨by norm_num, by rw [hmax1, Real.one_rpow], le_rfl, rfl, hA0_span,
        by rw [hz2] at hA0_norm; rw [hA0_norm, hmax1, Real.one_rpow]; norm_num,
        fun u ↦ by rw [hz2] at hA0_dual; rw [hA0_dual u, one_mul]; exact lpNorm_nonneg 2 _⟩⟩,
      fun _ ↦ ⟨A0, ⟨hz, by rw [hmax1, Real.one_rpow], by rw [hmax1, Real.one_rpow], rfl, hA0_span,
        by rw [hA0_norm, hmax1, Real.one_rpow, Real.one_rpow]; exact zero_le_one,
        fun u ↦ by rw [hA0_dual u, hmax1, Real.one_rpow, one_mul]; exact lpNorm_nonneg z _⟩⟩⟩
  · have hρpos : 1 ≤ ρ := Nat.one_le_iff_ne_zero.mpr hρ0
    have hρ_ge1 : (1 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρpos
    have hρ_pos_r : (0 : ℝ) < (ρ : ℝ) := by positivity
    have hmax_eq : max (ρ : ℝ) 1 = (ρ : ℝ) := max_eq_left hρ_ge1
    -- Construct the John ellipsoid basis in `PiLp (ENNReal.ofReal z)` for any `z ≥ 1`.
    let p : ENNReal := ENNReal.ofReal z
    have hp1 : Fact (1 ≤ p) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hz⟩
    let toLpEquiv : (Fin n → ℝ) ≃ₗ[ℝ] PiLp p (fun _ : Fin n ↦ ℝ) :=
      (WithLp.linearEquiv p ℝ (Fin n → ℝ)).symm
    let Fsub : Submodule ℝ (PiLp p (fun _ : Fin n ↦ ℝ)) :=
      (LinearMap.range M.mulVecLin).map toLpEquiv.toLinearMap
    have hFdim : Module.finrank ℝ Fsub = ρ := by
      have heq := LinearEquiv.finrank_eq
        (toLpEquiv.submoduleMap (LinearMap.range M.mulVecLin))
      exact heq.symm
    have hEdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin ρ)) = Module.finrank ℝ Fsub := by
      rw [finrank_euclideanSpace_fin, hFdim]
    obtain ⟨T, hT⟩ := TauCeti.exists_isMaxVolumeEllipsoid (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin ρ)) (F := Fsub) hEdim
    let A : Matrix (Fin n) (Fin ρ) ℝ := Matrix.of fun i j ↦
      Real.sqrt (ρ : ℝ) * (T (EuclideanSpace.basisFun (Fin ρ) ℝ j)).1.ofLp i
    have hAmul : ∀ u : Fin ρ → ℝ, A.mulVec u = fun i ↦
        Real.sqrt (ρ : ℝ) * (T (WithLp.toLp 2 u)).1.ofLp i := by
      intro u
      have hu_decomp : WithLp.toLp 2 u =
          ∑ j : Fin ρ, u j • EuclideanSpace.basisFun (Fin ρ) ℝ j := by
        ext k
        simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
      let ev : Fsub →ₗ[ℝ] (Fin n → ℝ) :=
        (WithLp.linearEquiv p ℝ (Fin n → ℝ)).toLinearMap.comp Fsub.subtype
      have hval : (T (WithLp.toLp 2 u)).1.ofLp =
          ∑ j : Fin ρ, u j • (T (EuclideanSpace.basisFun (Fin ρ) ℝ j)).1.ofLp := by
        change ev (T (WithLp.toLp 2 u)) = _
        rw [hu_decomp, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, map_smul]; rfl
      ext i
      change ∑ j : Fin ρ, A i j * u j = _
      rw [hval, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [A, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hAspan : LinearMap.range A.mulVecLin = LinearMap.range M.mulVecLin := by
      ext v
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨u, rfl⟩
        rw [hAmul u]
        have hmem : Real.sqrt (ρ : ℝ) • (T (WithLp.toLp 2 u)).1 ∈ Fsub :=
          Fsub.smul_mem _ (T (WithLp.toLp 2 u)).2
        rcases Submodule.mem_map.mp hmem with ⟨w, hwM, hweq⟩
        have hv_eq : (fun i ↦ Real.sqrt (ρ : ℝ) * (T (WithLp.toLp 2 u)).1.ofLp i) = w := by
          ext i
          have hi := congrFun (congrArg WithLp.ofLp hweq) i
          exact hi.symm
        rw [hv_eq]
        exact hwM
      · intro hvM
        let y : Fsub := ⟨toLpEquiv v, Submodule.mem_map_of_mem hvM⟩
        let uvec : EuclideanSpace ℝ (Fin ρ) := (Real.sqrt (ρ : ℝ))⁻¹ • T.symm y
        refine ⟨uvec.ofLp, ?_⟩
        rw [hAmul uvec.ofLp]
        have hto : WithLp.toLp 2 uvec.ofLp = uvec := rfl
        rw [hto, map_smul, T.apply_symm_apply]
        ext i
        have hsq : Real.sqrt (ρ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hρ_pos_r).ne'
        change Real.sqrt (ρ : ℝ) * ((Real.sqrt (ρ : ℝ))⁻¹ * v i) = v i
        field_simp [hsq]
    have hAnorm_le : ∑ i : Fin n, ∑ j : Fin ρ, |A i j| ^ z ≤
        ((ρ : ℝ) ^ (1 / z + 1 / 2)) ^ z := by
      rw [Finset.sum_comm]
      have hcol_le : ∀ j : Fin ρ, ∑ i : Fin n, |A i j| ^ z ≤ (ρ : ℝ) ^ (z / 2) := fun j ↦ by
        have hTle : ‖(T (EuclideanSpace.basisFun (Fin ρ) ℝ j)).1‖ ≤ 1 := by
          have h1 := ContinuousLinearMap.le_opNorm T.toContinuousLinearMap
            (EuclideanSpace.basisFun (Fin ρ) ℝ j)
          have h2 : ‖EuclideanSpace.basisFun (Fin ρ) ℝ j‖ = 1 :=
            (EuclideanSpace.basisFun (Fin ρ) ℝ).orthonormal.1 j
          have h3 : ‖T.toContinuousLinearMap‖ ≤ 1 := hT.norm_le_one
          calc ‖(T (EuclideanSpace.basisFun (Fin ρ) ℝ j)).1‖
              = ‖T.toContinuousLinearMap (EuclideanSpace.basisFun (Fin ρ) ℝ j)‖ := rfl
            _ ≤ ‖T.toContinuousLinearMap‖ * ‖EuclideanSpace.basisFun (Fin ρ) ℝ j‖ := h1
            _ ≤ 1 * 1 := by rw [h2]; linarith
            _ = 1 := one_mul 1
        have hsum_j :
            ∑ i : Fin n, |(T (EuclideanSpace.basisFun (Fin ρ) ℝ j)).1.ofLp i| ^ z ≤ 1 := by
          have hlpeq := lpNorm_eq_piLp_norm hz
            (T (EuclideanSpace.basisFun (Fin ρ) ℝ j)).1.ofLp
          rw [← lpNorm_rpow hzpos, hlpeq]
          exact (Real.rpow_le_rpow (norm_nonneg _) hTle hzpos.le).trans (by rw [Real.one_rpow])
        calc ∑ i : Fin n, |A i j| ^ z
            = ∑ i : Fin n, (Real.sqrt (ρ : ℝ)) ^ z *
                |(T (EuclideanSpace.basisFun (Fin ρ) ℝ j)).1.ofLp i| ^ z := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                dsimp only [A]
                rw [Matrix.of_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
                  Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _)]
          _ = (Real.sqrt (ρ : ℝ)) ^ z *
                ∑ i : Fin n, |(T (EuclideanSpace.basisFun (Fin ρ) ℝ j)).1.ofLp i| ^ z :=
                (Finset.mul_sum _ _ _).symm
          _ ≤ (Real.sqrt (ρ : ℝ)) ^ z * 1 :=
                mul_le_mul_of_nonneg_left hsum_j (Real.rpow_nonneg (Real.sqrt_nonneg _) z)
          _ = (ρ : ℝ) ^ (z / 2) := by
                rw [mul_one, Real.sqrt_eq_rpow, ← Real.rpow_mul hρ_pos_r.le]
                ring_nf
      calc ∑ j : Fin ρ, ∑ i : Fin n, |A i j| ^ z
          ≤ ∑ _j : Fin ρ, (ρ : ℝ) ^ (z / 2) := Finset.sum_le_sum fun j _ ↦ hcol_le j
        _ = (ρ : ℝ) * (ρ : ℝ) ^ (z / 2) := by simp
        _ = ((ρ : ℝ) ^ (1 / z + 1 / 2)) ^ z := by
            rw [← Real.rpow_mul hρ_pos_r.le, ← Real.rpow_one_add' hρ_pos_r.le (by positivity)]
            congr 1
            field_simp [hzpos.ne']
    have hl2_le_A : ∀ u : Fin ρ → ℝ, ‖WithLp.toLp 2 u‖ ≤ lpNorm z (A.mulVec u) := fun u ↦ by
      have hJ := hT.norm_le_sqrt_finrank_mul_norm_apply (WithLp.toLp 2 u)
      rw [finrank_euclideanSpace_fin] at hJ
      have hnormA : lpNorm z (A.mulVec u) = Real.sqrt (ρ : ℝ) * ‖T (WithLp.toLp 2 u)‖ := by
        rw [hAmul u, lpNorm_eq_piLp_norm hz]
        have hsmul : WithLp.toLp p (fun i ↦ Real.sqrt (ρ : ℝ) * (T (WithLp.toLp 2 u)).1.ofLp i) =
            Real.sqrt (ρ : ℝ) • (T (WithLp.toLp 2 u)).1 := by
          ext i; rfl
        rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        rfl
      rw [hnormA]
      exact hJ
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨_, hzlt2⟩
      refine ⟨A, ⟨hz, ?_, le_rfl, rfl, hAspan, ?_, fun u ↦ ?_⟩⟩
      · rw [hmax_eq]
        exact Real.one_le_rpow hρ_ge1 (by positivity)
      · rw [hmax_eq]; exact hAnorm_le
      · rw [one_mul]
        exact (dualLpNorm_le_l2_of_le_two hz hzlt2.le u).trans (hl2_le_A u)
    · -- Case `z = 2`: orthonormal basis of `range M.mulVecLin` in `EuclideanSpace ℝ (Fin n)`.
      intro hz2
      let V2 : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
        (LinearMap.range M.mulVecLin).map (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
      have hV2_dim : Module.finrank ℝ V2 = ρ :=
        (LinearEquiv.finrank_eq ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.submoduleMap
          (LinearMap.range M.mulVecLin))).symm
      let b : OrthonormalBasis (Fin ρ) ℝ V2 :=
        (stdOrthonormalBasis ℝ V2).reindex (finCongr hV2_dim)
      let A2 : Matrix (Fin n) (Fin ρ) ℝ :=
        Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ (Fin n)).ofLp i
      have hA2_mul : ∀ u : Fin ρ → ℝ, A2.mulVec u =
          ((∑ j : Fin ρ, u j • (b j : EuclideanSpace ℝ (Fin n))) :
            EuclideanSpace ℝ (Fin n)).ofLp := by
        intro u; ext i
        simp [A2, Matrix.mulVec, dotProduct, mul_comm]
      have hA2_span : LinearMap.range A2.mulVecLin = LinearMap.range M.mulVecLin := by
        ext v
        simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
        constructor
        · rintro ⟨u, rfl⟩
          rw [hA2_mul u]
          have hmem : (∑ j : Fin ρ, u j • (b j : EuclideanSpace ℝ (Fin n))) ∈ V2 :=
            Submodule.sum_mem _ fun j _ ↦ V2.smul_mem _ (b j).2
          rcases Submodule.mem_map.mp hmem with ⟨w, hwM, hweq⟩
          have : (∑ j : Fin ρ, u j • (b j : EuclideanSpace ℝ (Fin n))).ofLp = w :=
            (congrArg WithLp.ofLp hweq).symm
          rwa [this]
        · intro hvM
          let y : V2 := ⟨WithLp.toLp 2 v, Submodule.mem_map_of_mem hvM⟩
          refine ⟨(b.repr y).ofLp, ?_⟩
          rw [hA2_mul]
          have hsum := b.sum_repr y
          have hval :
              (∑ j : Fin ρ, (b.repr y).ofLp j • (b j : EuclideanSpace ℝ (Fin n))) = y.1 := by
            have h1 := congrArg V2.subtype hsum
            rw [map_sum] at h1
            exact (Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]; rfl).symm.trans h1
          rw [hval]
      refine ⟨A2, ⟨by norm_num, ?_, le_rfl, rfl, hA2_span, ?_, fun u ↦ ?_⟩⟩
      · rw [hmax_eq]; exact Real.one_le_rpow hρ_ge1 (by positivity)
      · rw [hmax_eq, ← Real.rpow_mul hρ_pos_r.le, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
          Real.rpow_one, Finset.sum_comm]
        have hcol : ∀ j : Fin ρ, ∑ i : Fin n, |A2 i j| ^ (2 : ℝ) = 1 := fun j ↦ by
          have hn1 : ‖(b j : EuclideanSpace ℝ (Fin n))‖ = 1 := b.orthonormal.1 j
          have hsq : ‖(b j : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 := by rw [hn1, one_pow]
          rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
          convert hsq using 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          rfl
        rw [Finset.sum_congr rfl fun j _ ↦ hcol j]
        simp
      · rw [one_mul, lpNorm_two, hA2_mul u]
        have hdual2 : dualLpNorm 2 u = ‖WithLp.toLp 2 u‖ := by
          unfold dualLpNorm
          rw [ite_eq_right (by norm_num : (2 : ℝ) ≠ 1),
            show (2 : ℝ) / (2 - 1) = 2 by norm_num,
            show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
          exact lpNorm_two u
        rw [hdual2]
        have horth_norm : ‖∑ j : Fin ρ, u j • (b j : EuclideanSpace ℝ (Fin n))‖ =
            ‖WithLp.toLp 2 u‖ := by
          have hrepr : b.repr (∑ j : Fin ρ, u j • b j) = WithLp.toLp 2 u := by
            ext j
            simp [map_sum, map_smul, Pi.single_apply]
          have h1 : ‖b.repr (∑ j : Fin ρ, u j • b j)‖ = ‖∑ j : Fin ρ, u j • b j‖ :=
            b.repr.norm_map _
          rw [hrepr] at h1
          have hcoe : ((∑ j : Fin ρ, u j • b j : V2) : EuclideanSpace ℝ (Fin n)) =
              ∑ j : Fin ρ, u j • (b j : EuclideanSpace ℝ (Fin n)) := by
            change V2.subtype (∑ j : Fin ρ, u j • b j) = _
            rw [map_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]; rfl
          rw [← hcoe]
          exact h1.symm
        exact le_of_eq horth_norm.symm
    · intro hzgt2
      refine ⟨A, ⟨hz, ?_, ?_, rfl, hAspan, ?_, fun u ↦ ?_⟩⟩
      · rw [hmax_eq]; exact Real.one_le_rpow hρ_ge1 (by positivity)
      · rw [hmax_eq]
        refine Real.one_le_rpow hρ_ge1 ?_
        have : 1 / z < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hzgt2
        linarith
      · rw [hmax_eq]; exact hAnorm_le
      · rw [hmax_eq]
        exact (dualLpNorm_le_pow_mul_l2_of_gt_two hzgt2 u).trans
          (mul_le_mul_of_nonneg_left (hl2_le_A u) (Real.rpow_nonneg hρ_pos_r.le _))

end ConditionedBasis

/-! ### Lemma 2 & Corollary 1: Dimension-Dependent Sensitivity for Hyperplanes and $j$-Flats -/

section DimensionDependent

/-- Euclidean distance from `p` to the hyperplane `{x | ⟪u, x⟫ = c}` (with unit normal `‖u‖ = 1`)
equals `|⟪u, p⟫ - c|`. -/
private lemma infDist_hyperplane_eq_abs {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (c : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    Metric.infDist p {x : EuclideanSpace ℝ (Fin d) | ⟪u, x⟫_ℝ = c} = |⟪u, p⟫_ℝ - c| := by
  let q₀ : EuclideanSpace ℝ (Fin d) := p - (⟪u, p⟫_ℝ - c) • u
  have hq₀_mem : q₀ ∈ {x : EuclideanSpace ℝ (Fin d) | ⟪u, x⟫_ℝ = c} := by
    simp only [Set.mem_ofPred_eq, q₀, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    ring
  apply le_antisymm
  · calc Metric.infDist p _
        ≤ dist p q₀ := Metric.infDist_le_dist_of_mem hq₀_mem
      _ = ‖(⟪u, p⟫_ℝ - c) • u‖ := by rw [dist_eq_norm]; simp [q₀]
      _ = |⟪u, p⟫_ℝ - c| := by rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
  · have : Nonempty ({x : EuclideanSpace ℝ (Fin d) | ⟪u, x⟫_ℝ = c} : Set _) := ⟨⟨q₀, hq₀_mem⟩⟩
    rw [Metric.infDist_eq_iInf]
    refine le_ciInf fun x ↦ ?_
    have hxc : ⟪u, x.1⟫_ℝ = c := x.2
    have hcs := abs_real_inner_le_norm u (p - x.1)
    rw [hu, one_mul, inner_sub_right, hxc, ← dist_eq_norm] at hcs
    exact hcs

private lemma list_map_sum_eq_fin_sum {α : Type*} (L : List α) (f : α → ℝ) :
    (L.map f).sum = ∑ i : Fin L.length, f (L.get i) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      List.get_eq_getElem]
    rw [ih]
    rfl

private lemma multiset_map_sum_le_sum_sa {α : Type*} (P : Multiset α) (f g : α → ℝ)
    (h : ∀ x ∈ P, f x ≤ g x) : (P.map f).sum ≤ (P.map g).sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_le_add (h a (Multiset.mem_cons_self a s))
      (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))

/-- Core hyperplane total-sensitivity bound on multisets using any $(\alpha, \beta, z)$-conditioned
basis of the design matrix $M \in \mathbb{R}^{n \times (d + 1)}$. -/
private lemma multisetTotalSensitivity_hyperplane_le_of_conditioned {d : ℕ} (hd : 1 ≤ d)
    {z : ℝ} (hz : 1 ≤ z) (P : Multiset (EuclideanSpace ℝ (Fin d))) :
    let prob := projectiveClusteringProblem d (d - 1) 1 le_rfl z (lt_of_lt_of_le zero_lt_one hz)
    (1 ≤ z ∧ z < 2 → prob.multisetTotalSensitivity P ≤ ((d + 1 : ℕ) : ℝ) ^ (1 + z / 2)) ∧
    (z = 2 → prob.multisetTotalSensitivity P ≤ ((d + 1 : ℕ) : ℝ)) ∧
    (2 < z → prob.multisetTotalSensitivity P ≤ ((d + 1 : ℕ) : ℝ) ^ z) := by
  intro prob
  have hzpos : 0 < z := lt_of_lt_of_le zero_lt_one hz
  -- Enumerate the multiset `P` as a list `L` so we can form the `n × (d + 1)` matrix `M`.
  obtain ⟨L, rfl⟩ := Quotient.exists_rep P
  let n := L.length
  let M : Matrix (Fin n) (Fin (d + 1)) ℝ := Matrix.of fun i k ↦
    if hk : k.val < d then (L.get i).ofLp ⟨k.val, hk⟩ else 1
  let ρ := Module.finrank ℝ (LinearMap.range M.mulVecLin)
  have hρ_le : ρ ≤ d + 1 := by
    have h1 := LinearMap.finrank_range_le M.mulVecLin
    simpa only [Module.finrank_pi, Fintype.card_fin] using h1
  -- Any `(α, β, z)`-conditioned basis of `M` yields `multisetTotalSensitivity (↑L) ≤ (α * β)^z`.
  have hbound_of_basis : ∀ {α β : ℝ} (A : Matrix (Fin n) (Fin ρ) ℝ),
      IsConditionedBasis M A α β z →
      prob.multisetTotalSensitivity (L : Multiset _) ≤ (α * β) ^ z := by
    intro α β A hA
    -- For each index `i : Fin n`, `multisetSensitivity (↑L) (L.get i) ≤ (lpNorm z (A i))^z * β^z`.
    have hpt : ∀ i : Fin n, prob.multisetSensitivity (L : Multiset _) (L.get i) ≤
        (lpNorm z (A i)) ^ z * β ^ z := fun i ↦ by
      have hnn : 0 ≤ (lpNorm z (A i)) ^ z * β ^ z :=
        mul_nonneg (Real.rpow_nonneg (lpNorm_nonneg _ _) z)
          (Real.rpow_nonneg (le_trans zero_le_one hA.hβ) z)
      refine prob.multisetSensitivity_le hnn fun F hF ↦ ?_
      rw [projectiveClusteringProblem_shapes] at hF
      rcases mem_projectiveShapes_iff.mp hF with ⟨H, hH, rfl⟩
      have hH0_flat : (H 0).IsKFlat (d - 1) := hH 0
      have hH0_hyp : (H 0).IsAffineHyperplane := by
        rw [AffineSubspace.isAffineHyperplane_iff_isKFlat_pred
          (by rw [finrank_euclideanSpace_fin]; exact hd), finrank_euclideanSpace_fin]
        exact hH0_flat
      rcases AffineSubspace.isAffineHyperplane_iff_exists_unit_normal.mp hH0_hyp with
        ⟨a, c, ha1, hH0_eq⟩
      have hUnion_eq : (⋃ r : Fin 1, (H r : Set (EuclideanSpace ℝ (Fin d)))) =
          {x : EuclideanSpace ℝ (Fin d) | ⟪a, x⟫_ℝ = c} := by
        rw [← hH0_eq]
        ext x; simp [Fin.exists_fin_one]
      let u : Fin (d + 1) → ℝ := fun k ↦ if hk : k.val < d then a.ofLp ⟨k.val, hk⟩ else -c
      have hMul_eq : ∀ j : Fin n, M.mulVec u j = ⟪a, L.get j⟫_ℝ - c := fun j ↦ by
        change ∑ k : Fin (d + 1), M j k * u k = ⟪a, L.get j⟫_ℝ - c
        rw [Fin.sum_univ_castSucc]
        have hlast : M j (Fin.last d) * u (Fin.last d) = -c := by
          simp [M, u]
        have hinit : ∑ k : Fin d, M j k.castSucc * u k.castSucc = ⟪a, L.get j⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp only [M, u, Matrix.of_apply, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte,
            dotProduct, star_trivial]
        rw [hinit, hlast, sub_eq_add_neg]
      have hdist_eq : ∀ j : Fin n, prob.pointShapeDist (L.get j)
          (⋃ r : Fin 1, (H r : Set _)) = |M.mulVec u j| ^ z := fun j ↦ by
        rw [pointShapeDist_projectiveClustering_eq le_rfl hzpos _ hF, hUnion_eq,
          infDist_hyperplane_eq_abs ha1 c (L.get j), hMul_eq j]
      have hcost_eq : prob.multisetCost (L : Multiset _) (⋃ r : Fin 1, (H r : Set _)) =
          (lpNorm z (M.mulVec u)) ^ z := by
        rw [prob.multisetCost_eq_sum, lpNorm_rpow hzpos]
        have hlist_sum : (((L : Multiset _).map
            fun q ↦ prob.pointShapeDist q (⋃ r : Fin 1, (H r : Set _))).sum) =
            ∑ j : Fin n, prob.pointShapeDist (L.get j) (⋃ r : Fin 1, (H r : Set _)) := by
          rw [Multiset.map_coe, Multiset.sum_coe]
          exact list_map_sum_eq_fin_sum L _
        rw [hlist_sum]
        exact Finset.sum_congr rfl fun j _ ↦ hdist_eq j
      rw [hdist_eq i, hcost_eq]
      exact abs_mulVec_pow_le_of_isConditionedBasis hA u i
    rw [prob.multisetTotalSensitivity_eq_sum]
    have hlist_sum : (((L : Multiset _).map
        fun q ↦ prob.multisetSensitivity (L : Multiset _) q).sum) =
        ∑ i : Fin n, prob.multisetSensitivity (L : Multiset _) (L.get i) := by
      rw [Multiset.map_coe, Multiset.sum_coe]
      exact list_map_sum_eq_fin_sum L _
    rw [hlist_sum]
    calc ∑ i : Fin n, prob.multisetSensitivity (L : Multiset _) (L.get i)
        ≤ ∑ i : Fin n, (lpNorm z (A i)) ^ z * β ^ z := Finset.sum_le_sum fun i _ ↦ hpt i
      _ = (∑ i : Fin n, ∑ j : Fin ρ, |A i j| ^ z) * β ^ z := by
          rw [← Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ lpNorm_rpow hzpos (A i)
      _ ≤ α ^ z * β ^ z :=
          mul_le_mul_of_nonneg_right hA.hnorm_le
            (Real.rpow_nonneg (le_trans zero_le_one hA.hβ) z)
      _ = (α * β) ^ z :=
          (Real.mul_rpow (le_trans zero_le_one hA.hα) (le_trans zero_le_one hA.hβ)).symm
  have hmax_le : max (ρ : ℝ) 1 ≤ ((d + 1 : ℕ) : ℝ) := by
    refine max_le ?_ (by exact_mod_cast (by omega : 1 ≤ d + 1))
    exact_mod_cast hρ_le
  have hmax_nn : 0 ≤ max (ρ : ℝ) 1 := le_trans zero_le_one (le_max_right _ _)
  obtain ⟨h1, h2, h3⟩ := exists_isConditionedBasis M hz
  refine ⟨fun hlt ↦ ?_, fun hz2 ↦ ?_, fun hgt ↦ ?_⟩
  · obtain ⟨A, hA⟩ := h1 hlt
    calc prob.multisetTotalSensitivity (L : Multiset _)
        ≤ (max (ρ : ℝ) 1 ^ (1 / z + 1 / 2) * 1) ^ z := hbound_of_basis A hA
      _ = max (ρ : ℝ) 1 ^ (1 + z / 2) := by
          rw [mul_one, ← Real.rpow_mul hmax_nn]
          congr 1; field_simp [hzpos.ne']
      _ ≤ ((d + 1 : ℕ) : ℝ) ^ (1 + z / 2) :=
          Real.rpow_le_rpow hmax_nn hmax_le (by positivity)
  · obtain ⟨A, hA⟩ := h2 hz2
    have hA' : IsConditionedBasis M A (max (ρ : ℝ) 1 ^ (1 / 2 : ℝ)) 1 z := by
      rwa [hz2]
    have hbd := hbound_of_basis A hA'
    calc prob.multisetTotalSensitivity (L : Multiset _)
        ≤ (max (ρ : ℝ) 1 ^ (1 / 2 : ℝ) * 1) ^ z := hbd
      _ = max (ρ : ℝ) 1 := by
          rw [hz2, mul_one, ← Real.rpow_mul hmax_nn, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
            Real.rpow_one]
      _ ≤ ((d + 1 : ℕ) : ℝ) := hmax_le
  · obtain ⟨A, hA⟩ := h3 hgt
    calc prob.multisetTotalSensitivity (L : Multiset _)
        ≤ (max (ρ : ℝ) 1 ^ (1 / z + 1 / 2) * max (ρ : ℝ) 1 ^ ((1 / 2 : ℝ) - 1 / z)) ^ z :=
          hbound_of_basis A hA
      _ = max (ρ : ℝ) 1 ^ z := by
          rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one (le_max_right _ _))]
          congr 1
          ring_nf
          exact Real.rpow_one _
      _ ≤ ((d + 1 : ℕ) : ℝ) ^ z := Real.rpow_le_rpow hmax_nn hmax_le hzpos.le

/-- **Lemma 2** (`lem: tshyperplane`, `main.tex:550-555`, multiset form):
For hyperplane fitting in $\mathbb{R}^d$ ($d \ge 1$, $z \ge 1$), the total sensitivity of any
finite multiset $P$ is at most $(d + 1)^{1 + z/2}$ for $1 \le z < 2$, $d + 1$ for $z = 2$, and
$(d + 1)^z$ for $z > 2$. -/
theorem multisetTotalSensitivity_hyperplane {d : ℕ} (hd : 1 ≤ d) {z : ℝ} (hz : 1 ≤ z)
    (P : Multiset (EuclideanSpace ℝ (Fin d))) :
    let prob := projectiveClusteringProblem d (d - 1) 1 le_rfl z (lt_of_lt_of_le zero_lt_one hz)
    (z < 2 → prob.multisetTotalSensitivity P ≤ ((d + 1 : ℕ) : ℝ) ^ (1 + z / 2)) ∧
    (z = 2 → prob.multisetTotalSensitivity P ≤ ((d + 1 : ℕ) : ℝ)) ∧
    (2 < z → prob.multisetTotalSensitivity P ≤ ((d + 1 : ℕ) : ℝ) ^ z) := by
  have h := multisetTotalSensitivity_hyperplane_le_of_conditioned hd hz P
  exact ⟨fun hlt ↦ h.1 ⟨hz, hlt⟩, h.2.1, h.2.2⟩

/-- **Lemma 2** (`lem: tshyperplane`, `main.tex:550-555`, `Finset` form):
total sensitivity of hyperplane fitting on any finite point set $P \subset \mathbb{R}^d$. -/
theorem totalSensitivity_hyperplane {d : ℕ} (hd : 1 ≤ d) {z : ℝ} (hz : 1 ≤ z)
    (P : Finset (EuclideanSpace ℝ (Fin d))) :
    let prob := projectiveClusteringProblem d (d - 1) 1 le_rfl z (lt_of_lt_of_le zero_lt_one hz)
    (z < 2 → prob.totalSensitivity P ≤ ((d + 1 : ℕ) : ℝ) ^ (1 + z / 2)) ∧
    (z = 2 → prob.totalSensitivity P ≤ ((d + 1 : ℕ) : ℝ)) ∧
    (2 < z → prob.totalSensitivity P ≤ ((d + 1 : ℕ) : ℝ) ^ z) := by
  have h := multisetTotalSensitivity_hyperplane hd hz P.val
  simpa only [ShapeFittingProblem.totalSensitivity_eq_multisetTotalSensitivity] using h

/-- Pointwise sensitivity for $j$-flats is bounded above by pointwise sensitivity for hyperplanes
(`coro:jsubspace`, `main.tex:586`). -/
theorem multisetSensitivity_jFlat_le_hyperplane {d j : ℕ} (hd : 1 ≤ d)
    {z : ℝ} (hz : 0 < z) {P : Multiset (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ P) :
    (projectiveClusteringProblem d j 1 le_rfl z hz).multisetSensitivity P p ≤
      (projectiveClusteringProblem d (d - 1) 1 le_rfl z hz).multisetSensitivity P p := by
  set probJ := projectiveClusteringProblem d j 1 le_rfl z hz
  set probH := projectiveClusteringProblem d (d - 1) 1 le_rfl z hz
  refine probJ.multisetSensitivity_le (probH.multisetSensitivity_nonneg P p) fun F hF ↦ ?_
  rw [projectiveClusteringProblem_shapes] at hF
  rcases mem_projectiveShapes_iff.mp hF with ⟨H, hH, rfl⟩
  have hUnionF : (⋃ r : Fin 1, (H r : Set (EuclideanSpace ℝ (Fin d)))) = (H 0 : Set _) := by
    ext x; simp [Fin.exists_fin_one]
  by_cases hpF : p ∈ (H 0 : Set (EuclideanSpace ℝ (Fin d)))
  · have hd0 : probJ.pointShapeDist p (⋃ r : Fin 1, (H r : Set _)) = 0 :=
      probJ.pointShapeDist_eq_zero_of_mem (hUnionF ▸ hpF)
    rw [hd0]
    exact mul_nonneg (probH.multisetSensitivity_nonneg P p) (probJ.multisetCost_nonneg P _)
  · obtain ⟨q₀, hq₀H, _, hq₀_dist⟩ := exists_nearest_powEuclideanDist hz p (hH 0).nonempty
      (AffineSubspace.isClosed_of_finiteDimensional (H 0))
    have hpq_ne : p - q₀ ≠ 0 := sub_ne_zero.mpr fun heq ↦ hpF (heq ▸ hq₀H)
    let u : EuclideanSpace ℝ (Fin d) := ‖p - q₀‖⁻¹ • (p - q₀)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hpq_ne)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hpq_ne)]
    have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
    have horth : ∀ v ∈ (H 0).direction, ⟪p - q₀, v⟫_ℝ = 0 := fun v hv ↦ by
      by_contra hne
      let t := ⟪p - q₀, v⟫_ℝ / ‖v‖ ^ 2
      have hv0 : v ≠ 0 := by intro h0; subst h0; simp at hne
      have hmem : q₀ + t • v ∈ (H 0 : Set _) := by
        have : q₀ + t • v = (t • v) +ᵥ q₀ := by rw [vadd_eq_add, add_comm]
        rw [this]
        exact AffineSubspace.vadd_mem_of_mem_direction ((H 0).direction.smul_mem t hv) hq₀H
      have hle : dist p q₀ ≤ dist p (q₀ + t • v) := by
        rw [hq₀_dist]; exact Metric.infDist_le_dist_of_mem hmem
      rw [dist_eq_norm, dist_eq_norm] at hle
      have hsub_eq : p - (q₀ + t • v) = (p - q₀) - t • v := by abel
      have hsq : ‖(p - q₀) - t • v‖ ^ 2 = ‖p - q₀‖ ^ 2 - ⟪p - q₀, v⟫_ℝ ^ 2 / ‖v‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, mul_pow, sq_abs]
        dsimp only [t]
        have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0)
        field_simp [hv2]
        ring
      have hpos : 0 < ⟪p - q₀, v⟫_ℝ ^ 2 / ‖v‖ ^ 2 :=
        div_pos (sq_pos_of_ne_zero hne) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv0))
      rw [hsub_eq] at hle
      nlinarith [norm_nonneg (p - q₀), norm_nonneg ((p - q₀) - t • v)]
    let hyp : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
      AffineSubspace.hyperplaneOfNormal u ⟪u, q₀⟫_ℝ
    have hhyp_flat : hyp.IsKFlat (d - 1) := by
      have hhyp := AffineSubspace.isAffineHyperplane_hyperplaneOfNormal hu_ne ⟪u, q₀⟫_ℝ
      rw [AffineSubspace.isAffineHyperplane_iff_isKFlat_pred
        (by rw [finrank_euclideanSpace_fin]; exact hd), finrank_euclideanSpace_fin] at hhyp
      exact hhyp
    have hF_sub_hyp : (H 0 : Set (EuclideanSpace ℝ (Fin d))) ⊆ (hyp : Set _) := by
      intro x hx
      rw [AffineSubspace.coe_hyperplaneOfNormal hu_ne, Set.mem_ofPred_eq]
      have hxdir : x - q₀ ∈ (H 0).direction := by
        simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx hq₀H
      have h0 : ⟪u, x - q₀⟫_ℝ = 0 := by
        dsimp only [u]
        rw [inner_smul_left, RCLike.conj_to_real, horth _ hxdir, mul_zero]
      rw [inner_sub_right] at h0
      linarith
    let G : Set (EuclideanSpace ℝ (Fin d)) := ⋃ _ : Fin 1, (hyp : Set _)
    have hG_mem : G ∈ projectiveShapes d (d - 1) 1 :=
      mem_projectiveShapes_iff.mpr ⟨fun _ ↦ hyp, fun _ ↦ hhyp_flat, rfl⟩
    have hG_eq : G = (hyp : Set _) := by ext x; simp [G]
    have hp_eq : probJ.pointShapeDist p (⋃ r : Fin 1, (H r : Set _)) =
        probH.pointShapeDist p G := by
      rw [pointShapeDist_projectiveClustering_eq le_rfl hz p hF,
        pointShapeDist_projectiveClustering_eq le_rfl hz p hG_mem, hUnionF, hG_eq,
        AffineSubspace.coe_hyperplaneOfNormal hu_ne, infDist_hyperplane_eq_abs hu_norm,
        ← hq₀_dist, dist_eq_norm]
      congr 1
      dsimp only [u]
      rw [← inner_sub_right, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        inv_mul_eq_div, sq, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hpq_ne),
        abs_of_nonneg (norm_nonneg _)]
    have hcost_le : probH.multisetCost P G ≤ probJ.multisetCost P (⋃ r : Fin 1, (H r : Set _)) := by
      rw [probH.multisetCost_eq_sum, probJ.multisetCost_eq_sum]
      refine multiset_map_sum_le_sum_sa P _ _ fun q _ ↦ ?_
      rw [pointShapeDist_projectiveClustering_eq le_rfl hz q hG_mem,
        pointShapeDist_projectiveClustering_eq le_rfl hz q hF, hG_eq, hUnionF]
      exact Real.rpow_le_rpow Metric.infDist_nonneg
        (Metric.infDist_le_infDist_of_subset hF_sub_hyp (hH 0).nonempty) hz.le
    calc probJ.pointShapeDist p (⋃ r : Fin 1, (H r : Set _))
        = probH.pointShapeDist p G := hp_eq
      _ ≤ probH.multisetSensitivity P p * probH.multisetCost P G :=
          probH.pointShapeDist_le_multisetSensitivity_mul hp
            (by rw [projectiveClusteringProblem_shapes]; exact hG_mem)
      _ ≤ probH.multisetSensitivity P p * probJ.multisetCost P (⋃ r : Fin 1, (H r : Set _)) :=
          mul_le_mul_of_nonneg_left hcost_le (probH.multisetSensitivity_nonneg P p)

/-- **Corollary 1** (`coro:jsubspace`, `main.tex:579-584`, multiset form):
For $j$-subspace fitting in $\mathbb{R}^d$ ($d \ge 1$, $z \ge 1$), the total sensitivity of any
finite multiset $P$ is at most $(d + 1)^{1 + z/2}$ for $1 \le z < 2$, $d + 1$ for $z = 2$, and
$(d + 1)^z$ for $z > 2$. -/
theorem multisetTotalSensitivity_jFlat_dimDependent {d j : ℕ} (hd : 1 ≤ d) {z : ℝ} (hz : 1 ≤ z)
    (P : Multiset (EuclideanSpace ℝ (Fin d))) :
    let prob := projectiveClusteringProblem d j 1 le_rfl z (lt_of_lt_of_le zero_lt_one hz)
    (z < 2 → prob.multisetTotalSensitivity P ≤ ((d + 1 : ℕ) : ℝ) ^ (1 + z / 2)) ∧
    (z = 2 → prob.multisetTotalSensitivity P ≤ ((d + 1 : ℕ) : ℝ)) ∧
    (2 < z → prob.multisetTotalSensitivity P ≤ ((d + 1 : ℕ) : ℝ) ^ z) := by
  intro prob
  have hzpos : 0 < z := lt_of_lt_of_le zero_lt_one hz
  set probH := projectiveClusteringProblem d (d - 1) 1 le_rfl z hzpos
  have hts_le : prob.multisetTotalSensitivity P ≤ probH.multisetTotalSensitivity P := by
    rw [prob.multisetTotalSensitivity_eq_sum, probH.multisetTotalSensitivity_eq_sum]
    exact multiset_map_sum_le_sum_sa P _ _ fun p hp ↦
      multisetSensitivity_jFlat_le_hyperplane hd hzpos hp
  have hhyp := multisetTotalSensitivity_hyperplane hd hz P
  exact ⟨fun hlt ↦ hts_le.trans (hhyp.1 hlt), fun hz2 ↦ hts_le.trans (hhyp.2.1 hz2),
    fun hgt ↦ hts_le.trans (hhyp.2.2 hgt)⟩

/-- **Corollary 1** (`coro:jsubspace`, `main.tex:579-584`, `Finset` form):
dimension-dependent total sensitivity bounds for $j$-flat fitting on any finite point set $P$. -/
theorem totalSensitivity_jFlat_dimDependent {d j : ℕ} (hd : 1 ≤ d) {z : ℝ} (hz : 1 ≤ z)
    (P : Finset (EuclideanSpace ℝ (Fin d))) :
    let prob := projectiveClusteringProblem d j 1 le_rfl z (lt_of_lt_of_le zero_lt_one hz)
    (z < 2 → prob.totalSensitivity P ≤ ((d + 1 : ℕ) : ℝ) ^ (1 + z / 2)) ∧
    (z = 2 → prob.totalSensitivity P ≤ ((d + 1 : ℕ) : ℝ)) ∧
    (2 < z → prob.totalSensitivity P ≤ ((d + 1 : ℕ) : ℝ) ^ z) := by
  have h := multisetTotalSensitivity_jFlat_dimDependent (j := j) hd hz P.val
  simpa only [ShapeFittingProblem.totalSensitivity_eq_multisetTotalSensitivity] using h

end DimensionDependent

/-! ### Theorem 10: Dimension-Independent Total Sensitivity for $j$-Subspace Fitting -/

section DimensionIndependent

/-- **Theorem 10** (`thm:jsubspacetotalsensitivity`, `main.tex:648-653`, multiset form):
For $j$-subspace fitting in $\mathbb{R}^d$ ($j \le d$, $z \ge 1$), the total sensitivity of any
finite multiset $P$ is dimension-independent:
- $\mathfrak{S}_P \le 2^{2z - 1} (2j + 3)^{1 + z/2} + 2^{z - 1}$ for $1 \le z < 2$
  (in particular $O((j + 1)^{1 + z/2})$ with universal constant),
- $\mathfrak{S}_P \le 8 (2j + 3) + 2 = 16 j + 26$ for $z = 2$,
- $\mathfrak{S}_P \le 2^{2z - 1} (2j + 3)^z + 2^{z - 1}$ for $z > 2$. -/
theorem multisetTotalSensitivity_jFlat {d j : ℕ} (hjd : j ≤ d) {z : ℝ} (hz : 1 ≤ z)
    (P : Multiset (EuclideanSpace ℝ (Fin d))) :
    let prob := projectiveClusteringProblem d j 1 le_rfl z (lt_of_lt_of_le zero_lt_one hz)
    (z < 2 → prob.multisetTotalSensitivity P ≤
      (2 : ℝ) ^ (2 * z - 1) * ((2 * j + 3 : ℕ) : ℝ) ^ (1 + z / 2) + (2 : ℝ) ^ (z - 1)) ∧
    (z = 2 → prob.multisetTotalSensitivity P ≤ 16 * (j : ℝ) + 26) ∧
    (2 < z → prob.multisetTotalSensitivity P ≤
      (2 : ℝ) ^ (2 * z - 1) * ((2 * j + 3 : ℕ) : ℝ) ^ z + (2 : ℝ) ^ (z - 1)) := by
  intro prob
  have hzpos : 0 < z := lt_of_lt_of_le zero_lt_one hz
  by_cases hd0 : d = 0
  · subst hd0
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjd
    subst hj0
    -- In `ℝ^0`, every point equals `0`, so every `0`-flat is `{0}` and all sensitivities are `0`.
    have hts0 : prob.multisetTotalSensitivity P = 0 := by
      rw [prob.multisetTotalSensitivity_eq_sum]
      refine Multiset.sum_eq_zero fun x hx ↦ ?_
      rcases Multiset.mem_map.mp hx with ⟨p, _, rfl⟩
      refine le_antisymm ?_ (prob.multisetSensitivity_nonneg P p)
      refine prob.multisetSensitivity_le le_rfl fun F hF ↦ ?_
      rw [projectiveClusteringProblem_shapes] at hF
      rcases mem_projectiveShapes_iff.mp hF with ⟨H, hH, rfl⟩
      obtain ⟨q, hq⟩ := (hH 0).nonempty
      have hpq : p = q := Subsingleton.elim p q
      have hpmem : p ∈ ⋃ r : Fin 1, (H r : Set (EuclideanSpace ℝ (Fin 0))) :=
        Set.mem_iUnion.mpr ⟨0, hpq ▸ hq⟩
      rw [prob.pointShapeDist_eq_zero_of_mem hpmem, zero_mul]
    rw [hts0]
    refine ⟨fun _ ↦ by positivity, fun _ ↦ by positivity, fun _ ↦ by positivity⟩
  · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    -- Step 1: Project `P` onto an optimal `j`-flat `Fstar` (`exists_optimal_projectiveShape`).
    obtain ⟨Fstar, hFstar_mem, hFstar_opt⟩ := exists_optimal_projectiveShape hjd le_rfl hzpos P
    obtain ⟨proj, hproj⟩ := exists_isProjection_projectiveClustering le_rfl hzpos hFstar_mem
    let P' := ShapeFittingProblem.projectMultiset proj P
    -- Step 2: Apply Theorem 3 with relaxed triangle constant `α = 2^(z - 1)`.
    have htri : prob.SatisfiesRelaxedTriangle ((2 : ℝ) ^ (z - 1)) :=
      powEuclideanDist_relaxedTriangle_one_le le_rfl hz
    have hthm3 := totalSensitivity_le_of_proj prob htri
      (fun F hF ↦ hFstar_opt F (by rwa [projectiveClusteringProblem_shapes] at hF)) hproj
    -- Step 3: `P'` lies in a linear subspace `W` of dimension `≤ j + 1`; apply Theorem 4 with
    -- `m = min (2 * (j + 1)) d` (note `1 ≤ m` and `m ≤ 2 * j + 2`).
    obtain ⟨W, hFstar_sub, hWdim⟩ := exists_subspace_containing_projectiveShape hFstar_mem
    have hP'W : ∀ p' ∈ P', p' ∈ W := fun p' hp' ↦ by
      dsimp only [P'] at hp'
      rw [ShapeFittingProblem.projectMultiset_eq_map] at hp'
      rcases Multiset.mem_map.mp hp' with ⟨p, _, rfl⟩
      exact hFstar_sub ((prob.isProjection_iff.mp hproj p).1)
    obtain ⟨G, b, _, _, hts_eq⟩ :=
      exists_coord_subspace_projective (m₁ := j + 1) (j := j) (k := 1) le_rfl hzpos P' W hP'W
        (by simpa only [one_mul] using hWdim)
    let m : ℕ := min ((j + 1) + 1 * (j + 1)) d
    have hm1 : 1 ≤ m := le_min (by omega) hd1
    have hm_le : m ≤ 2 * j + 2 := (min_le_left _ _).trans (by omega)
    let P'' := P'.map fun x ↦ b.repr (G.orthogonalProjectionOnto x)
    have hP''_bound := multisetTotalSensitivity_jFlat_dimDependent (j := j) hm1 hz P''
    have hm_cast : ((m + 1 : ℕ) : ℝ) ≤ ((2 * j + 3 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m + 1 ≤ 2 * j + 3)
    have htwo_mul : 2 * ((2 : ℝ) ^ (z - 1)) ^ 2 = (2 : ℝ) ^ (2 * z - 1) := by
      have hsq : ((2 : ℝ) ^ (z - 1)) ^ 2 = (2 : ℝ) ^ (2 * (z - 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
      rw [hsq, show (2 : ℝ) * (2 : ℝ) ^ (2 * (z - 1)) =
        (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (2 * (z - 1)) by rw [Real.rpow_one],
        ← Real.rpow_add (by norm_num)]
      congr 1; ring
    refine ⟨fun hlt ↦ ?_, fun hz2 ↦ ?_, fun hgt ↦ ?_⟩
    · have h1 : prob.multisetTotalSensitivity P' ≤ ((2 * j + 3 : ℕ) : ℝ) ^ (1 + z / 2) := by
        rw [hts_eq]
        exact (hP''_bound.1 hlt).trans
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hm_cast (by positivity))
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * ((2 : ℝ) ^ (z - 1)) ^ 2)
      rw [htwo_mul] at h2
      have h3 : prob.multisetTotalSensitivity P ≤
          2 * ((2 : ℝ) ^ (z - 1)) ^ 2 * prob.multisetTotalSensitivity P' + (2 : ℝ) ^ (z - 1) :=
        hthm3
      rw [htwo_mul] at h3
      linarith
    · have h1 : prob.multisetTotalSensitivity P' ≤ ((2 * j + 3 : ℕ) : ℝ) := by
        rw [hts_eq]; exact (hP''_bound.2.1 hz2).trans hm_cast
      have hα2 : (2 : ℝ) ^ (z - 1) = 2 := by rw [hz2]; norm_num
      have h3 : prob.multisetTotalSensitivity P ≤
          8 * prob.multisetTotalSensitivity P' + 2 := by
        rw [hα2] at hthm3; linarith
      have hcast : ((2 * j + 3 : ℕ) : ℝ) = 2 * (j : ℝ) + 3 := by push_cast; ring
      rw [hcast] at h1
      linarith
    · have h1 : prob.multisetTotalSensitivity P' ≤ ((2 * j + 3 : ℕ) : ℝ) ^ z := by
        rw [hts_eq]
        exact (hP''_bound.2.2 hgt).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hm_cast hzpos.le)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * ((2 : ℝ) ^ (z - 1)) ^ 2)
      rw [htwo_mul] at h2
      have h3 : prob.multisetTotalSensitivity P ≤
          2 * ((2 : ℝ) ^ (z - 1)) ^ 2 * prob.multisetTotalSensitivity P' + (2 : ℝ) ^ (z - 1) :=
        hthm3
      rw [htwo_mul] at h3
      linarith

/-- **Theorem 10** (`thm:jsubspacetotalsensitivity`, `main.tex:648-653`, `Finset` form):
dimension-independent total sensitivity bounds for $j$-subspace fitting on any finite set $P$. -/
theorem totalSensitivity_jFlat {d j : ℕ} (hjd : j ≤ d) {z : ℝ} (hz : 1 ≤ z)
    (P : Finset (EuclideanSpace ℝ (Fin d))) :
    let prob := projectiveClusteringProblem d j 1 le_rfl z (lt_of_lt_of_le zero_lt_one hz)
    (z < 2 → prob.totalSensitivity P ≤
      (2 : ℝ) ^ (2 * z - 1) * ((2 * j + 3 : ℕ) : ℝ) ^ (1 + z / 2) + (2 : ℝ) ^ (z - 1)) ∧
    (z = 2 → prob.totalSensitivity P ≤ 16 * (j : ℝ) + 26) ∧
    (2 < z → prob.totalSensitivity P ≤
      (2 : ℝ) ^ (2 * z - 1) * ((2 * j + 3 : ℕ) : ℝ) ^ z + (2 : ℝ) ^ (z - 1)) := by
  have h := multisetTotalSensitivity_jFlat hjd hz P.val
  simpa only [ShapeFittingProblem.totalSensitivity_eq_multisetTotalSensitivity] using h

end DimensionIndependent

/-! ### Theorem 11: $\epsilon$-Coreset for $j$-Subspace Fitting -/

section Theorem11

/-- **Theorem 11** (`main.tex:659-661`, $\epsilon$-coreset for $j$-subspace fitting):
for every $z \ge 1$, $d \ge 1$, $j \le d$, finite set $P \subset \mathbb{R}^d$, and $\epsilon > 0$,
there exists a positively-weighted $\epsilon$-coreset $(S, w)$ of $P$ for $j$-flat fitting with
Euclidean distance raised to the $z$-th power whose size is:
- $O((j + 1)^{3 + z} d \epsilon^{-2})$ for $1 \le z < 2$,
- $O((j + 1)^3 d \epsilon^{-2})$ for $z = 2$,
- $O_z((j + 1)^{2 z + 1} d \epsilon^{-2})$ for $z \ge 2$. -/
theorem exists_epsCoreset_jFlat {z : ℝ} (hz : 1 ≤ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d j : ℕ}, 1 ≤ d → j ≤ d →
      ∀ (P : Finset (EuclideanSpace ℝ (Fin d))) {ε : ℝ}, 0 < ε →
      let prob := projectiveClusteringProblem d j 1 le_rfl z (lt_of_lt_of_le zero_lt_one hz)
      ∃ (S : Finset (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d) → ℝ),
        prob.IsEpsCoreset P ε S w ∧
        (z < 2 → (S.card : ℝ) ≤ C * ((j + 1 : ℕ) : ℝ) ^ (3 + z) * (d : ℝ) / ε ^ 2) ∧
        (z = 2 → (S.card : ℝ) ≤ C * ((j + 1 : ℕ) : ℝ) ^ 3 * (d : ℝ) / ε ^ 2) ∧
        (2 ≤ z → (S.card : ℝ) ≤ C * ((j + 1 : ℕ) : ℝ) ^ (2 * z + 1) * (d : ℝ) / ε ^ 2) := by
  have hzpos : 0 < z := lt_of_lt_of_le zero_lt_one hz
  let A₁ : ℝ := (2 : ℝ) ^ (2 * z - 1) * (3 : ℝ) ^ (1 + z / 2) + (2 : ℝ) ^ (z - 1)
  let A₂ : ℝ := (2 : ℝ) ^ (2 * z - 1) * (3 : ℝ) ^ z + (2 : ℝ) ^ (z - 1)
  let C : ℝ := 671840 * (A₁ ^ 2 + A₂ ^ 2 + 676) + 1
  refine ⟨C, by positivity, fun {d j} hd hjd P {ε} hε ↦ ?_⟩
  intro prob
  have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos j)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  -- Case `1 ≤ ε`: empty coreset has size `0`.
  by_cases hε1 : 1 ≤ ε
  · refine ⟨∅, fun _ ↦ 0, (prob.isEpsCoreset_iff).mpr
      ⟨Finset.empty_subset P, fun _ h ↦ absurd h (Finset.notMem_empty _), fun F _ ↦ ?_⟩,
      fun _ ↦ by simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity,
      fun _ ↦ by simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity,
      fun _ ↦ by simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity⟩
    rw [prob.weightedCost_eq_sum, Finset.sum_empty, sub_zero,
      abs_of_nonneg (prob.setCost_nonneg P F)]
    nlinarith [prob.setCost_nonneg P F]
  have hεlt1 : ε < 1 := not_le.mp hε1
  obtain ⟨S, w, hcore, hScard⟩ := exists_epsCoreset_of_vcDim prob P hε
  have hts_nn : 0 ≤ prob.totalSensitivity P := by
    rw [prob.totalSensitivity_eq_multisetTotalSensitivity]
    exact prob.multisetTotalSensitivity_nonneg P.val
  have hvc : 16384 * (prob.rangeVCDim P : ℝ) + 96 ≤ 671840 * ((j + 1 : ℕ) : ℝ) * (d : ℝ) := by
    have hv := rangeVCDim_singleFlat_le (d := d) (j := j) hzpos P
    have hnat : 16384 * prob.rangeVCDim P + 96 ≤ 671840 * (j + 1) * d := by
      have h1 : 1 ≤ (j + 1) * d := Nat.mul_pos (Nat.succ_pos j) hd
      have h2 : j + 1 ≤ (j + 1) * d := Nat.le_mul_of_pos_right (j + 1) hd
      have h3 : 20 * ((j + 1) * d + j + 1) + 1 ≤ 41 * ((j + 1) * d) := by omega
      have h4 : prob.rangeVCDim P ≤ 41 * ((j + 1) * d) := hv.trans h3
      rw [mul_assoc]
      omega
    have hcast : ((16384 * prob.rangeVCDim P + 96 : ℕ) : ℝ) ≤
        ((671840 * (j + 1) * d : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcast
  refine ⟨S, w, hcore, ?_, ?_, ?_⟩
  · -- Case `1 ≤ z < 2`.
    intro hlt
    have hts := (totalSensitivity_jFlat hjd hz P).1 hlt
    have h2j3 : ((2 * j + 3 : ℕ) : ℝ) ≤ 3 * ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hts_le : prob.totalSensitivity P ≤ A₁ * ((j + 1 : ℕ) : ℝ) ^ (1 + z / 2) := by
      have hpow1 : ((2 * j + 3 : ℕ) : ℝ) ^ (1 + z / 2) ≤
          (3 : ℝ) ^ (1 + z / 2) * ((j + 1 : ℕ) : ℝ) ^ (1 + z / 2) := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) h2j3 (by positivity)
      have hjpow1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ (1 + z / 2) :=
        Real.one_le_rpow hj1 (by positivity)
      have hterm1 : (2 : ℝ) ^ (2 * z - 1) * ((2 * j + 3 : ℕ) : ℝ) ^ (1 + z / 2) ≤
          (2 : ℝ) ^ (2 * z - 1) * (3 : ℝ) ^ (1 + z / 2) * ((j + 1 : ℕ) : ℝ) ^ (1 + z / 2) := by
        have := mul_le_mul_of_nonneg_left hpow1 (by positivity : 0 ≤ (2 : ℝ) ^ (2 * z - 1))
        linarith
      have hterm2 : (2 : ℝ) ^ (z - 1) ≤ (2 : ℝ) ^ (z - 1) * ((j + 1 : ℕ) : ℝ) ^ (1 + z / 2) :=
        le_mul_of_one_le_right (by positivity) hjpow1
      dsimp only [A₁]; linarith
    have hts_sq : (prob.totalSensitivity P / ε) ^ 2 ≤
        A₁ ^ 2 * ((j + 1 : ℕ) : ℝ) ^ (2 + z) / ε ^ 2 := by
      have h1 := pow_le_pow_left₀ (div_nonneg hts_nn hε.le)
        (div_le_div_of_nonneg_right hts_le hε.le) 2
      have hsq : (((j + 1 : ℕ) : ℝ) ^ (1 + z / 2)) ^ 2 = ((j + 1 : ℕ) : ℝ) ^ (2 + z) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      calc (prob.totalSensitivity P / ε) ^ 2
          ≤ (A₁ * ((j + 1 : ℕ) : ℝ) ^ (1 + z / 2) / ε) ^ 2 := h1
        _ = A₁ ^ 2 * (((j + 1 : ℕ) : ℝ) ^ (1 + z / 2)) ^ 2 / ε ^ 2 := by ring
        _ = A₁ ^ 2 * ((j + 1 : ℕ) : ℝ) ^ (2 + z) / ε ^ 2 := by rw [hsq]
    have hj_comb : ((j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ (2 + z) =
        ((j + 1 : ℕ) : ℝ) ^ (3 + z) := by
      conv_lhs => arg 1; rw [← Real.rpow_one ((j + 1 : ℕ) : ℝ)]
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((j + 1 : ℕ) : ℝ))]
      congr 1; ring
    have hone_le : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ (3 + z) * (d : ℝ) / ε ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hε)]
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      have hj3z : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ (3 + z) := Real.one_le_rpow hj1 (by linarith)
      nlinarith
    have hmain : (16384 * (prob.rangeVCDim P : ℝ) + 96) * (prob.totalSensitivity P / ε) ^ 2 ≤
        671840 * A₁ ^ 2 * ((j + 1 : ℕ) : ℝ) ^ (3 + z) * (d : ℝ) / ε ^ 2 := by
      calc (16384 * (prob.rangeVCDim P : ℝ) + 96) * (prob.totalSensitivity P / ε) ^ 2
          ≤ (671840 * ((j + 1 : ℕ) : ℝ) * (d : ℝ)) *
              (A₁ ^ 2 * ((j + 1 : ℕ) : ℝ) ^ (2 + z) / ε ^ 2) :=
            mul_le_mul hvc hts_sq (sq_nonneg _) (by positivity)
        _ = 671840 * A₁ ^ 2 * (((j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ (2 + z)) * (d : ℝ) /
              ε ^ 2 := by ring
        _ = 671840 * A₁ ^ 2 * ((j + 1 : ℕ) : ℝ) ^ (3 + z) * (d : ℝ) / ε ^ 2 := by rw [hj_comb]
    have hCge : 671840 * A₁ ^ 2 + 1 ≤ C := by dsimp only [C]; linarith [sq_nonneg A₂]
    calc (S.card : ℝ)
        ≤ (16384 * (prob.rangeVCDim P : ℝ) + 96) * (prob.totalSensitivity P / ε) ^ 2 + 1 := hScard
      _ ≤ 671840 * A₁ ^ 2 * ((j + 1 : ℕ) : ℝ) ^ (3 + z) * (d : ℝ) / ε ^ 2 +
            ((j + 1 : ℕ) : ℝ) ^ (3 + z) * (d : ℝ) / ε ^ 2 := add_le_add hmain hone_le
      _ = (671840 * A₁ ^ 2 + 1) * (((j + 1 : ℕ) : ℝ) ^ (3 + z) * (d : ℝ) / ε ^ 2) := by ring
      _ ≤ C * (((j + 1 : ℕ) : ℝ) ^ (3 + z) * (d : ℝ) / ε ^ 2) :=
          mul_le_mul_of_nonneg_right hCge (by positivity)
      _ = C * ((j + 1 : ℕ) : ℝ) ^ (3 + z) * (d : ℝ) / ε ^ 2 := by ring
  · -- Case `z = 2`.
    intro hz2
    have hts := (totalSensitivity_jFlat hjd hz P).2.1 hz2
    have hts_le : prob.totalSensitivity P ≤ 26 * ((j + 1 : ℕ) : ℝ) := by
      have h1 : 16 * (j : ℝ) + 26 ≤ 26 * ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    have hts_sq : (prob.totalSensitivity P / ε) ^ 2 ≤
        676 * ((j + 1 : ℕ) : ℝ) ^ 2 / ε ^ 2 := by
      have h1 := pow_le_pow_left₀ (div_nonneg hts_nn hε.le)
        (div_le_div_of_nonneg_right hts_le hε.le) 2
      calc (prob.totalSensitivity P / ε) ^ 2
          ≤ (26 * ((j + 1 : ℕ) : ℝ) / ε) ^ 2 := h1
        _ = 676 * ((j + 1 : ℕ) : ℝ) ^ 2 / ε ^ 2 := by ring
    have hone_le : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 3 * (d : ℝ) / ε ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hε)]
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      have hj3 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 3 := one_le_pow₀ hj1
      nlinarith
    have hmain : (16384 * (prob.rangeVCDim P : ℝ) + 96) * (prob.totalSensitivity P / ε) ^ 2 ≤
        671840 * 676 * ((j + 1 : ℕ) : ℝ) ^ 3 * (d : ℝ) / ε ^ 2 := by
      calc (16384 * (prob.rangeVCDim P : ℝ) + 96) * (prob.totalSensitivity P / ε) ^ 2
          ≤ (671840 * ((j + 1 : ℕ) : ℝ) * (d : ℝ)) * (676 * ((j + 1 : ℕ) : ℝ) ^ 2 / ε ^ 2) :=
            mul_le_mul hvc hts_sq (sq_nonneg _) (by positivity)
        _ = 671840 * 676 * ((j + 1 : ℕ) : ℝ) ^ 3 * (d : ℝ) / ε ^ 2 := by ring
    have hCge : 671840 * 676 + 1 ≤ C := by dsimp only [C]; linarith [sq_nonneg A₁, sq_nonneg A₂]
    calc (S.card : ℝ)
        ≤ (16384 * (prob.rangeVCDim P : ℝ) + 96) * (prob.totalSensitivity P / ε) ^ 2 + 1 := hScard
      _ ≤ 671840 * 676 * ((j + 1 : ℕ) : ℝ) ^ 3 * (d : ℝ) / ε ^ 2 +
            ((j + 1 : ℕ) : ℝ) ^ 3 * (d : ℝ) / ε ^ 2 := add_le_add hmain hone_le
      _ = (671840 * 676 + 1) * (((j + 1 : ℕ) : ℝ) ^ 3 * (d : ℝ) / ε ^ 2) := by ring
      _ ≤ C * (((j + 1 : ℕ) : ℝ) ^ 3 * (d : ℝ) / ε ^ 2) :=
          mul_le_mul_of_nonneg_right hCge (by positivity)
      _ = C * ((j + 1 : ℕ) : ℝ) ^ 3 * (d : ℝ) / ε ^ 2 := by ring
  · -- Case `2 ≤ z`.
    intro hzge
    have hts_le : prob.totalSensitivity P ≤ A₂ * ((j + 1 : ℕ) : ℝ) ^ z := by
      rcases eq_or_lt_of_le hzge with h2z | h2lt
      · have hz2 : z = 2 := h2z.symm
        have hts := (totalSensitivity_jFlat hjd hz P).2.1 hz2
        have hA2_val : A₂ = 74 := by dsimp only [A₂]; rw [hz2]; norm_num
        have hj_sq : ((j + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ z := by
          rw [hz2, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          nlinarith
        have h1 : 16 * (j : ℝ) + 26 ≤ 26 * ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
        rw [hA2_val]
        nlinarith
      · have hts := (totalSensitivity_jFlat hjd hz P).2.2 h2lt
        have h2j3 : ((2 * j + 3 : ℕ) : ℝ) ≤ 3 * ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hpow1 : ((2 * j + 3 : ℕ) : ℝ) ^ z ≤
            (3 : ℝ) ^ z * ((j + 1 : ℕ) : ℝ) ^ z := by
          rw [← Real.mul_rpow (by norm_num) (by positivity)]
          exact Real.rpow_le_rpow (by positivity) h2j3 hzpos.le
        have hjpow1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ z := Real.one_le_rpow hj1 hzpos.le
        have hterm1 : (2 : ℝ) ^ (2 * z - 1) * ((2 * j + 3 : ℕ) : ℝ) ^ z ≤
            (2 : ℝ) ^ (2 * z - 1) * (3 : ℝ) ^ z * ((j + 1 : ℕ) : ℝ) ^ z := by
          have := mul_le_mul_of_nonneg_left hpow1 (by positivity : 0 ≤ (2 : ℝ) ^ (2 * z - 1))
          linarith
        have hterm2 : (2 : ℝ) ^ (z - 1) ≤ (2 : ℝ) ^ (z - 1) * ((j + 1 : ℕ) : ℝ) ^ z :=
          le_mul_of_one_le_right (by positivity) hjpow1
        dsimp only [A₂]; linarith
    have hts_sq : (prob.totalSensitivity P / ε) ^ 2 ≤
        A₂ ^ 2 * ((j + 1 : ℕ) : ℝ) ^ (2 * z) / ε ^ 2 := by
      have h1 := pow_le_pow_left₀ (div_nonneg hts_nn hε.le)
        (div_le_div_of_nonneg_right hts_le hε.le) 2
      have hsq : (((j + 1 : ℕ) : ℝ) ^ z) ^ 2 = ((j + 1 : ℕ) : ℝ) ^ (2 * z) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      calc (prob.totalSensitivity P / ε) ^ 2
          ≤ (A₂ * ((j + 1 : ℕ) : ℝ) ^ z / ε) ^ 2 := h1
        _ = A₂ ^ 2 * (((j + 1 : ℕ) : ℝ) ^ z) ^ 2 / ε ^ 2 := by ring
        _ = A₂ ^ 2 * ((j + 1 : ℕ) : ℝ) ^ (2 * z) / ε ^ 2 := by rw [hsq]
    have hj_comb : ((j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ (2 * z) =
        ((j + 1 : ℕ) : ℝ) ^ (2 * z + 1) := by
      conv_lhs => arg 1; rw [← Real.rpow_one ((j + 1 : ℕ) : ℝ)]
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((j + 1 : ℕ) : ℝ))]
      congr 1; ring
    have hone_le : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ (2 * z + 1) * (d : ℝ) / ε ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hε)]
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      have hj2z : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ (2 * z + 1) := Real.one_le_rpow hj1 (by linarith)
      nlinarith
    have hmain : (16384 * (prob.rangeVCDim P : ℝ) + 96) * (prob.totalSensitivity P / ε) ^ 2 ≤
        671840 * A₂ ^ 2 * ((j + 1 : ℕ) : ℝ) ^ (2 * z + 1) * (d : ℝ) / ε ^ 2 := by
      calc (16384 * (prob.rangeVCDim P : ℝ) + 96) * (prob.totalSensitivity P / ε) ^ 2
          ≤ (671840 * ((j + 1 : ℕ) : ℝ) * (d : ℝ)) *
              (A₂ ^ 2 * ((j + 1 : ℕ) : ℝ) ^ (2 * z) / ε ^ 2) :=
            mul_le_mul hvc hts_sq (sq_nonneg _) (by positivity)
        _ = 671840 * A₂ ^ 2 * (((j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ (2 * z)) * (d : ℝ) /
              ε ^ 2 := by ring
        _ = 671840 * A₂ ^ 2 * ((j + 1 : ℕ) : ℝ) ^ (2 * z + 1) * (d : ℝ) / ε ^ 2 := by rw [hj_comb]
    have hCge : 671840 * A₂ ^ 2 + 1 ≤ C := by dsimp only [C]; linarith [sq_nonneg A₁]
    calc (S.card : ℝ)
        ≤ (16384 * (prob.rangeVCDim P : ℝ) + 96) * (prob.totalSensitivity P / ε) ^ 2 + 1 := hScard
      _ ≤ 671840 * A₂ ^ 2 * ((j + 1 : ℕ) : ℝ) ^ (2 * z + 1) * (d : ℝ) / ε ^ 2 +
            ((j + 1 : ℕ) : ℝ) ^ (2 * z + 1) * (d : ℝ) / ε ^ 2 := add_le_add hmain hone_le
      _ = (671840 * A₂ ^ 2 + 1) * (((j + 1 : ℕ) : ℝ) ^ (2 * z + 1) * (d : ℝ) / ε ^ 2) := by ring
      _ ≤ C * (((j + 1 : ℕ) : ℝ) ^ (2 * z + 1) * (d : ℝ) / ε ^ 2) :=
          mul_le_mul_of_nonneg_right hCge (by positivity)
      _ = C * ((j + 1 : ℕ) : ℝ) ^ (2 * z + 1) * (d : ℝ) / ε ^ 2 := by ring

end Theorem11

end

end Papers.arxiv_1209_4893
