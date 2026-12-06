module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Crowley, "Two New Zeta Constants:
   Fractal String, Continued Fraction, and Hypergeometric Aspects of the Riemann Zeta Function",
   arXiv:1207.1126v1, https://arxiv.org/abs/1207.1126v1. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.GeneralisedGaussKuzmin.GaussMap
public import PaperLib.Algebra.GeneralisedGaussKuzmin.TransferOperator
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.RamanujanSoldner
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.ZetaValues

/-!
# Fractal Strings, the Gauss Map, and Transfer Operators

This module formalizes Sections 2.1–2.2.3 of Stephen Crowley's preprint *Two New Zeta Constants:
Fractal String, Continued Fraction, and Hypergeometric Aspects of the Riemann Zeta Function*
(`arXiv:1207.1126v1`), covering standard fractal strings, the Gauss map $h(x) = \{1/x\}$, the
Gauss–Kuzmin–Wirsing (GKW) transfer operator $U_h$ and shift-difference operator $S_h$, and
piecewise integration and Mellin transforms of $h(x)$.

## Main declarations

- `Papers.arxiv_1207_1126.StandardFractalString`, `Papers.arxiv_1207_1126.gaussFractalString`,
  `Papers.arxiv_1207_1126.gaussInterval`: nonempty standard fractal strings, the Gauss-map
  fractal string on $(0, 1) \setminus \{1 / (n + 1)\}$, and its oblong interval partition.
- `Papers.arxiv_1207_1126.gaussMap_eq_inv_sub_floor`,
  `Papers.arxiv_1207_1126.gaussMap_of_gt_one`,
  `Papers.arxiv_1207_1126.gaussMap_of_lt_neg_one`,
  `Papers.arxiv_1207_1126.tendsto_gaussMap_nhdsLT_one_div_nat`,
  `Papers.arxiv_1207_1126.tendsto_gaussMap_nhdsGT_one_div_nat`: real-line formulas and one-sided
  limits.
- `Papers.arxiv_1207_1126.gkwOp`, `Papers.arxiv_1207_1126.gkwOpComplex`,
  `Papers.arxiv_1207_1126.shiftDiffOp`,
  `Papers.arxiv_1207_1126.gkwOp_id_eq_tsum_inv_cube`,
  `Papers.arxiv_1207_1126.gkwOp_id_eq_neg_polygamma_two_div_two`,
  `Papers.arxiv_1207_1126.gkwOp_id_eq_hypergeometric_4F3`,
  `Papers.arxiv_1207_1126.integral_gkwOp_id`,
  `Papers.arxiv_1207_1126.shiftDiffOp_id_eq_eulerMascheroni_add_digamma`,
  `Papers.arxiv_1207_1126.shiftDiffOp_id_one`,
  `Papers.arxiv_1207_1126.integral_shiftDiffOp_id`,
  `Papers.arxiv_1207_1126.integral_shiftDiffOp_id_ne_one_sub_gamma`,
  `Papers.arxiv_1207_1126.riemannZeta_eq_sub_mul_integral_gkwOp`,
  `Papers.arxiv_1207_1126.riemannZeta_re_eq_sub_mul_integral_gkwOp`: GKW and shift-difference
  operators, polygamma / ${}_4F_3(1)$ identities, unit integrals, and complex/real
  transfer-operator formulas for $\zeta(s)$.
- `Papers.arxiv_1207_1126.heaviside`, `Papers.arxiv_1207_1126.gaussPiece`,
  `Papers.arxiv_1207_1126.partIntegral`,
  `Papers.arxiv_1207_1126.gaussPiece_eq_mul_heaviside_sub`,
  `Papers.arxiv_1207_1126.gaussMap_eq_tsum_gaussPiece`,
  `Papers.arxiv_1207_1126.partIntegral_one`,
  `Papers.arxiv_1207_1126.integral_unit_eq_tsum_part`,
  `Papers.arxiv_1207_1126.hasSum_partIntegral_unit`,
  `Papers.arxiv_1207_1126.hasSum_partIntegral_Ioi_zero`,
  `Papers.arxiv_1207_1126.integral_gaussMap_I_n`,
  `Papers.arxiv_1207_1126.partIntegral_gaussMap`,
  `Papers.arxiv_1207_1126.hasSum_integral_gaussMap_I_n`,
  `Papers.arxiv_1207_1126.integral_gaussMap_unit`,
  `Papers.arxiv_1207_1126.integral_gaussMap_one_to_y`,
  `Papers.arxiv_1207_1126.integral_Ioi_log_div_pow`,
  `Papers.arxiv_1207_1126.hasSum_integral_Ioi_integral_gaussMap_div_pow`,
  `Papers.arxiv_1207_1126.gaussFractalString_carrier`,
  `Papers.arxiv_1207_1126.gaussFractalString_endpoints`,
  `Papers.arxiv_1207_1126.mellin_gaussMap_I_n`,
  `Papers.arxiv_1207_1126.mellin_gaussMap_I_n_complex`,
  `Papers.arxiv_1207_1126.hasSum_mellin_gaussMap`,
  `Papers.arxiv_1207_1126.hasSum_riemannZeta_gaussMap`,
  `Papers.arxiv_1207_1126.riemannZeta_eq_sub_mul_tsum_gaussMap`,
  `Papers.arxiv_1207_1126.hasSum_riemannZeta_re_gaussMap`,
  `Papers.arxiv_1207_1126.riemannZeta_eq_sub_mul_mellin_gaussMap`,
  `Papers.arxiv_1207_1126.riemannZeta_re_eq_sub_mul_mellin_gaussMap`,
  `Papers.arxiv_1207_1126.gaussmap_one_div_sub_one_counterexample`,
  `Papers.arxiv_1207_1126.not_summable_gaussMap_zeta_neg_half`,
  `Papers.arxiv_1207_1126.integral_Ioi_gaussMap_mul_rpow`,
  `Papers.arxiv_1207_1126.tendsto_riemannZeta_sub_one_div_one`,
  `Papers.arxiv_1207_1126.tendsto_riemannZeta_add_integral_Ioi_gaussMap`,
  `Papers.arxiv_1207_1126.tendsto_sub_one_mul_integral_Ioi_gaussMap`,
  `Papers.arxiv_1207_1126.eulerMascheroni_combined_integral_typo_ne`,
  `Papers.arxiv_1207_1126.hasSum_neg_one_div_sub_one_div`: Heaviside step representations,
  partitioned integrals on $(0, \infty)$, complex/real Mellin transforms of $h$, and
  Euler–Mascheroni / residue limits (re-exporting Mathlib's `tendsto_riemannZeta_sub_one_div` as
  `tendsto_riemannZeta_sub_one_div_one`).

## Source correspondence

- `TwoNewZetaConstants.tex` (Sections 2.1–2.2.3):
  - Section 2.1: `StandardFractalString`, `gaussFractalString`, `gaussFractalString_carrier`,
    `gaussFractalString_endpoints`, `gaussInterval`, `pairwiseDisjoint_gaussInterval`,
    `gaussInterval_length`, `iUnion_gaussInterval_eq`, `hasSum_oblong_inv`.
  - Section 2.2: `gaussMap_eq_inv_sub_floor`, `floor_inv_of_gt_one`, `gaussMap_of_gt_one`,
    `floor_inv_of_lt_neg_one`, `gaussMap_of_lt_neg_one`, `tendsto_gaussMap_nhdsLT_one_div_nat`,
    `tendsto_gaussMap_nhdsGT_one_div_nat`.
  - Section 2.2.1, Eqs (38)–(46): `heaviside`, `gkwOp`, `gkwOpComplex`, `shiftDiffOp`,
    `gkwOp_id_eq_tsum_inv_cube`, `gkwOp_id_eq_neg_polygamma_two_div_two`,
    `gkwOp_id_eq_hypergeometric_4F3`, `integral_gkwOp_id`,
    `shiftDiffOp_id_eq_eulerMascheroni_add_digamma`, `shiftDiffOp_id_one`,
    `integral_shiftDiffOp_id`, `integral_shiftDiffOp_id_ne_one_sub_gamma`,
    `riemannZeta_eq_sub_mul_integral_gkwOp`, `riemannZeta_re_eq_sub_mul_integral_gkwOp`,
    `tendsto_riemannZeta_sub_one_div_one`, `tendsto_riemannZeta_add_integral_Ioi_gaussMap`,
    `eulerMascheroni_combined_integral_typo_ne`.
  - Sections 2.2.2–2.2.3, Eqs (48)–(65): `gaussPiece`, `partIntegral`,
    `gaussPiece_eq_mul_heaviside_sub`, `gaussMap_eq_tsum_gaussPiece`, `partIntegral_one`,
    `integral_unit_eq_tsum_part`, `hasSum_partIntegral_unit`, `hasSum_partIntegral_Ioi_zero`,
    `integral_gaussMap_I_n`, `partIntegral_gaussMap`, `hasSum_integral_gaussMap_I_n`,
    `integral_gaussMap_unit`, `integral_gaussMap_one_to_y`, `integral_Ioi_log_div_pow`,
    `hasSum_integral_Ioi_integral_gaussMap_div_pow`, `mellin_gaussMap_I_n`,
    `mellin_gaussMap_I_n_complex`, `hasSum_mellin_gaussMap`, `hasSum_riemannZeta_gaussMap`,
    `riemannZeta_eq_sub_mul_tsum_gaussMap`, `hasSum_riemannZeta_re_gaussMap`,
    `riemannZeta_eq_sub_mul_mellin_gaussMap`, `riemannZeta_re_eq_sub_mul_mellin_gaussMap`,
    `gaussmap_one_div_sub_one_counterexample`, `not_summable_gaussMap_zeta_neg_half`,
    `integral_Ioi_gaussMap_mul_rpow`, `tendsto_sub_one_mul_integral_Ioi_gaussMap`,
    `hasSum_neg_one_div_sub_one_div`.

## Formalization notes

- In Section 2.2.1, Eq (46), and Eq (58) of the area chain for $|\mathcal{L}_h|$, the source writes
  $\int_0^1 [S_h x](x)\,dx = \int_0^1 (\gamma + \psi(x + 1))\,dx = 1 - \gamma$; the exact value
  is $\gamma + \log \Gamma(2) - \log \Gamma(1) = \gamma \neq 1 - \gamma$
  (`integral_shiftDiffOp_id`, `integral_shiftDiffOp_id_ne_one_sub_gamma`).
- In Section 2.2.1, Eq (45), and Section 2.2.3, Eq (65), the leading pole term in
  $\frac{s}{s - 1} - s \int_0^1 h(x) x^{s-1}\,dx$ is written as $\frac{1}{s - 1}$ instead of
  $\frac{s}{s - 1}$. In the combined Euler–Mascheroni limit of Eq (45), the term
  $+\int_1^\infty h(x) x^{s-1}\,dx = -\frac{1}{s-1}$ retains its sign from its defining integral
  and cancels the pole to $(\zeta(s) - 1) - \frac{1}{s-1} \to \gamma - 1$, differing from
  $\zeta(s) - \frac{1}{s-1}$ by $-1$
  (`gaussmap_one_div_sub_one_counterexample`,
  `eulerMascheroni_combined_integral_typo_ne`, `riemannZeta_eq_sub_mul_mellin_gaussMap`).
- In Section 2.2.3, Eq (65), the source states that the Gauss-map
  Mellin transform and series converge whenever $s$ is not a negative integer, $0$, or $1$. Because
  the $n$-th term decays as $\frac{1}{2} n^{-s-1}$, convergence holds on $\mathrm{Re}(s) > 0,
  s \neq 1$, while at $s = -1/2$ the series diverges (`not_summable_gaussMap_zeta_neg_half`).
-/

@[expose] public section

namespace Papers.arxiv_1207_1126

open Filter Function MeasureTheory Set
open scoped Topology

/-! ### 1. Standard Fractal Strings and the Gauss Partition (Section 2.1) -/

/-- A standard fractal string on `ℝ`: a nonempty open subset `carrier` expressed as a countable
pairwise disjoint union of open intervals `(a_j, b_j)` with antitone lengths `ℓ_j = b_j - a_j` and
finite `d`-dimensional length `∑' j, ℓ_j ^ d` for some `d > 0`. -/
@[ext]
structure StandardFractalString where
  /-- The underlying open subset `Ω ⊆ ℝ`. -/
  carrier : Set ℝ
  /-- Proof that `carrier` is open in `ℝ`. -/
  isOpen_carrier : IsOpen carrier
  /-- Proof that `carrier` is nonempty. -/
  carrier_nonempty : carrier.Nonempty
  /-- Endpoint pairs `(a_j, b_j)` for the component open intervals `I_j = (a_j, b_j)`. -/
  endpoints : ℕ → ℝ × ℝ
  /-- Each component interval has `a_j ≤ b_j`. -/
  left_le_right : ∀ j : ℕ, (endpoints j).1 ≤ (endpoints j).2
  /-- The component open intervals `I_j = (a_j, b_j)` are pairwise disjoint. -/
  pairwiseDisjoint : Pairwise (Disjoint on fun j : ℕ ↦ Ioo (endpoints j).1 (endpoints j).2)
  /-- `carrier` is the union of the component open intervals. -/
  carrier_eq_iUnion : carrier = ⋃ j : ℕ, Ioo (endpoints j).1 (endpoints j).2
  /-- The sequence of component lengths `ℓ_j = b_j - a_j` is antitone. -/
  antitone_lengths : Antitone fun j : ℕ ↦ (endpoints j).2 - (endpoints j).1
  /-- There exists a positive dimension `d > 0` for which `∑' j, ℓ_j ^ d` converges. -/
  exists_dim_summable :
    ∃ d : ℝ, 0 < d ∧ Summable fun j : ℕ ↦ ((endpoints j).2 - (endpoints j).1) ^ d

namespace StandardFractalString

/-- The `j`-th component open interval `I_j = (a_j, b_j)` of a standard fractal string. -/
def interval (S : StandardFractalString) (j : ℕ) : Set ℝ :=
  Ioo (S.endpoints j).1 (S.endpoints j).2

/-- Definitional unfolding of `StandardFractalString.interval`. -/
theorem interval_def (S : StandardFractalString) (j : ℕ) :
    S.interval j = Ioo (S.endpoints j).1 (S.endpoints j).2 := rfl

/-- The length `ℓ_j = b_j - a_j` of the `j`-th component interval of a standard fractal string. -/
def length (S : StandardFractalString) (j : ℕ) : ℝ :=
  (S.endpoints j).2 - (S.endpoints j).1

/-- Definitional unfolding of `StandardFractalString.length`. -/
theorem length_def (S : StandardFractalString) (j : ℕ) :
    S.length j = (S.endpoints j).2 - (S.endpoints j).1 := rfl

/-- Every component length of a standard fractal string is nonnegative. -/
theorem length_nonneg (S : StandardFractalString) (j : ℕ) : 0 ≤ S.length j :=
  sub_nonneg.mpr (S.left_le_right j)

/-- The `d`-dimensional length `|Ω|_d = ∑' j, ℓ_j ^ d` of a standard fractal string. -/
noncomputable def dimLength (S : StandardFractalString) (d : ℝ) : ℝ :=
  ∑' j : ℕ, (S.length j) ^ d

/-- Definitional unfolding of `StandardFractalString.dimLength`. -/
theorem dimLength_def (S : StandardFractalString) (d : ℝ) :
    S.dimLength d = ∑' j : ℕ, (S.length j) ^ d := rfl

end StandardFractalString

/-- The `n`-th Gauss partition interval: `I_0 = (1, ∞)` and `I_n = (1 / (n + 1), 1 / n)` for
`n ≥ 1`. -/
noncomputable def gaussInterval (n : ℕ) : Set ℝ :=
  if n = 0 then Ioi (1 : ℝ) else Ioo (1 / ((n : ℝ) + 1)) (1 / (n : ℝ))

/-- Definitional unfolding of `gaussInterval`. -/
theorem gaussInterval_def (n : ℕ) :
    gaussInterval n =
      if n = 0 then Ioi (1 : ℝ) else Ioo (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)) := rfl

/-- The `0`-th Gauss interval is `(1, ∞)`. -/
@[simp, grind =]
theorem gaussInterval_zero : gaussInterval 0 = Ioi (1 : ℝ) := by simp [gaussInterval_def]

/-- For `n ≥ 1`, the `n`-th Gauss interval is `(1 / (n + 1), 1 / n)`. -/
theorem gaussInterval_of_pos {n : ℕ} (hn : 1 ≤ n) :
    gaussInterval n = Ioo (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)) := by
  simp [gaussInterval_def, show n ≠ 0 by omega]

/-- For `n : ℕ`, `gaussInterval (n + 1) = (1 / (n + 2), 1 / (n + 1))`. -/
@[simp, grind =]
theorem gaussInterval_succ (n : ℕ) :
    gaussInterval (n + 1) = Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)) := by
  rw [gaussInterval_of_pos (Nat.succ_le_succ (Nat.zero_le n))]
  push_cast; ring_nf

/-- The Gauss partition intervals `I_n` (`n : ℕ`) are pairwise disjoint. -/
theorem pairwiseDisjoint_gaussInterval : Pairwise (Disjoint on gaussInterval) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Function.onFun, Set.disjoint_iff]
  rintro x ⟨hxi, hxj⟩
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [gaussInterval_zero] at hxi
    rw [gaussInterval_of_pos (by omega : 1 ≤ j)] at hxj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
    have hdiv : 1 / (j : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hj1
    linarith [hxi.out, hxj.2]
  · rw [gaussInterval_of_pos (by omega : 1 ≤ i)] at hxi
    rw [gaussInterval_of_pos (by omega : 1 ≤ j)] at hxj
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hle : 1 / (j : ℝ) ≤ 1 / ((i : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hij'
    linarith [hxi.1, hxj.2]

/-- For `n ≥ 1`, the length of `I_n = (1 / (n + 1), 1 / n)` is `1 / (n * (n + 1))`. -/
theorem gaussInterval_length {n : ℕ} (hn : 1 ≤ n) :
    1 / (n : ℝ) - 1 / ((n : ℝ) + 1) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn0, hn1]; ring

/-- The telescoping sum `∑_{n=0}^∞ 1 / ((n + 1) * (n + 2))` equals `1`. -/
theorem hasSum_oblong_inv :
    HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
  have hterm : ∀ n : ℕ,
      1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
        1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) := fun n ↦ by
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast; rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]; field_simp [h1, h2]; ring
  simp_rw [hterm, Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + 1))]
  have hlim : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using tendsto_const_nhds.sub hlim

/-- The open intervals `I_{n+1} = (1 / (n + 2), 1 / (n + 1))` cover
`(0, 1) \ {1 / (n + 1) : n : ℕ}`. -/
theorem iUnion_gaussInterval_eq :
    (⋃ n : ℕ, gaussInterval (n + 1)) =
      Ioo (0 : ℝ) 1 \ {x : ℝ | ∃ n : ℕ, x = 1 / ((n : ℝ) + 1)} := by
  ext x
  simp only [mem_iUnion, gaussInterval_succ, mem_Ioo, Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, h1, h2⟩
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    refine ⟨⟨lt_trans (one_div_pos.mpr hn2) h1, lt_of_lt_of_le h2 ?_⟩, ?_⟩
    · rw [div_le_one hn1]; linarith [Nat.cast_nonneg (α := ℝ) n]
    · rintro ⟨k, rfl⟩
      rcases lt_trichotomy k n with hkn | rfl | hnk
      · have hle : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hkn.le
        have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (k : ℝ) + 1) hle
        linarith
      · linarith
      · have hle : (n : ℝ) + 2 ≤ (k : ℝ) + 1 := by
          have : n + 2 ≤ k + 1 := by omega
          exact_mod_cast this
        have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 2) hle
        linarith
  · rintro ⟨⟨hx0, hx1⟩, hne⟩
    have hxIoc : x ∈ Ioc (0 : ℝ) 1 := ⟨hx0, hx1.le⟩
    have hU := GenContFract.iUnion_Ioc_genGauss_eq_Ioc (K := ℝ) (N := 1) le_rfl
    have hmem : x ∈ ⋃ j : ℕ,
        Ioc (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + j + 1)) (((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + j)) := by
      rwa [hU]
    rcases mem_iUnion.mp hmem with ⟨j, hj1, hj2⟩
    refine ⟨j, ?_, ?_⟩
    · simpa [show (1 : ℝ) + (j : ℝ) + 1 = (j : ℝ) + 2 by ring] using hj1
    · have hj2' : x ≤ 1 / ((j : ℝ) + 1) := by simpa [add_comm] using hj2
      exact lt_of_le_of_ne hj2' fun heq ↦ hne ⟨j, heq⟩

private lemma gaussInterval_succ_length (k : ℕ) :
    1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) = 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  have hk := gaussInterval_length (n := k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  push_cast at hk; simpa [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring] using hk

/-- The Gauss-map fractal string `Ω_h = ⋃ n : ℕ, (1 / (n + 2), 1 / (n + 1))` as a genuine
`StandardFractalString` with dimension `d = 1` and total length `1`. -/
noncomputable def gaussFractalString : StandardFractalString where
  carrier := ⋃ n : ℕ, Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))
  isOpen_carrier := isOpen_iUnion fun _ ↦ isOpen_Ioo
  carrier_nonempty := ⟨3 / 4, mem_iUnion.mpr ⟨0, by norm_num⟩⟩
  endpoints := fun n ↦ (1 / ((n : ℝ) + 2), 1 / ((n : ℝ) + 1))
  left_le_right := fun n ↦ one_div_le_one_div_of_le (by positivity) (by linarith)
  pairwiseDisjoint := by
    intro i j hij
    simpa only [Function.onFun, gaussInterval_succ] using
      pairwiseDisjoint_gaussInterval (show i + 1 ≠ j + 1 by omega)
  carrier_eq_iUnion := rfl
  antitone_lengths := by
    intro i j hij
    dsimp only
    rw [gaussInterval_succ_length i, gaussInterval_succ_length j]
    have hijR : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
  exists_dim_summable := by
    refine ⟨1, zero_lt_one, hasSum_oblong_inv.summable.congr fun n ↦ ?_⟩
    dsimp only
    rw [Real.rpow_one, gaussInterval_succ_length]

/-- The `1`-dimensional length of the Gauss-map fractal string equals `1`. -/
theorem gaussFractalString_dimLength_one : gaussFractalString.dimLength 1 = 1 := by
  rw [StandardFractalString.dimLength_def]
  refine HasSum.tsum_eq (hasSum_oblong_inv.congr_fun fun n ↦ ?_)
  rw [StandardFractalString.length_def, Real.rpow_one]
  dsimp only [gaussFractalString]
  rw [gaussInterval_succ_length]

/-- The open subset underlying `gaussFractalString` is
`⋃ n : ℕ, Ioo (1 / (n + 2)) (1 / (n + 1))`. -/
@[simp, grind =]
theorem gaussFractalString_carrier :
    gaussFractalString.carrier =
      ⋃ n : ℕ, Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)) :=
  rfl

/-- The `n`-th endpoint pair of `gaussFractalString` is `(1 / (n + 2), 1 / (n + 1))`. -/
@[simp, grind =]
theorem gaussFractalString_endpoints (n : ℕ) :
    gaussFractalString.endpoints n = (1 / ((n : ℝ) + 2), 1 / ((n : ℝ) + 1)) :=
  rfl

/-! ### 2. Real-Line Behavior and One-Sided Limits of the Gauss Map (Section 2.2) -/

/-- Explicit floor-difference formula `GenContFract.gaussMap x = 1 / x - ⌊1 / x⌋` on `ℝ`. -/
theorem gaussMap_eq_inv_sub_floor (x : ℝ) :
    GenContFract.gaussMap x = 1 / x - (⌊1 / x⌋ : ℝ) := by
  rw [GenContFract.gaussMap_def, GenContFract.genGaussMap_def, Int.fract]

/-- For `x > 1`, `⌊1 / x⌋ = 0`. -/
theorem floor_inv_of_gt_one {x : ℝ} (hx : 1 < x) : ⌊1 / x⌋ = 0 := by
  rw [Int.floor_eq_zero_iff]
  exact ⟨by positivity, (div_lt_one (by linarith)).mpr hx⟩

/-- For `x > 1`, the Gauss map reduces to `1 / x`. -/
theorem gaussMap_of_gt_one {x : ℝ} (hx : 1 < x) : GenContFract.gaussMap x = 1 / x := by
  rw [gaussMap_eq_inv_sub_floor, floor_inv_of_gt_one hx, Int.cast_zero, sub_zero]

/-- For `x < -1`, `⌊1 / x⌋ = -1`. -/
theorem floor_inv_of_lt_neg_one {x : ℝ} (hx : x < -1) : ⌊1 / x⌋ = -1 := by
  rw [Int.floor_eq_iff]
  have hxneg : x < 0 := by linarith
  refine ⟨?_, ?_⟩
  · push_cast; rw [le_div_iff_of_neg hxneg]; linarith
  · push_cast; rw [neg_add_cancel]; exact div_neg_of_pos_of_neg zero_lt_one hxneg

/-- For `x < -1`, the Gauss map reduces to `1 / x + 1`. -/
theorem gaussMap_of_lt_neg_one {x : ℝ} (hx : x < -1) : GenContFract.gaussMap x = 1 / x + 1 := by
  rw [gaussMap_eq_inv_sub_floor, floor_inv_of_lt_neg_one hx]; push_cast; ring

/-- Left-hand limit of the Gauss map at `1 / n` (`n ≥ 1`): `lim_{x → (1/n)⁻} h(x) = 0`. -/
theorem tendsto_gaussMap_nhdsLT_one_div_nat {n : ℕ} (hn : 1 ≤ n) :
    Tendsto GenContFract.gaussMap (𝓝[<] (1 / (n : ℝ))) (𝓝 0) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlt : 1 / ((n : ℝ) + 1) < 1 / (n : ℝ) := one_div_lt_one_div_of_lt hn_pos (by linarith)
  have hev : GenContFract.gaussMap =ᶠ[𝓝[<] (1 / (n : ℝ))] fun x ↦ 1 / x - (n : ℝ) := by
    filter_upwards [Ioo_mem_nhdsLT hlt] with x hx
    have h1 := (GenContFract.genGaussMap_eq_on_Ioo (K := ℝ) zero_lt_one
      (k := (n : ℤ)) (by exact_mod_cast hn) (by simpa using hx)).2
    simpa [GenContFract.gaussMap_def] using h1
  have hcont : ContinuousAt (fun x : ℝ ↦ 1 / x - (n : ℝ)) (1 / (n : ℝ)) :=
    (continuousAt_const.div continuousAt_id (one_div_pos.mpr hn_pos).ne').sub continuousAt_const
  simpa [one_div_one_div] using (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-- Right-hand limit of the Gauss map at `1 / n` (`n ≥ 1`): `lim_{x → (1/n)⁺} h(x) = 1`. -/
theorem tendsto_gaussMap_nhdsGT_one_div_nat {n : ℕ} (hn : 1 ≤ n) :
    Tendsto GenContFract.gaussMap (𝓝[>] (1 / (n : ℝ))) (𝓝 1) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rcases eq_or_lt_of_le hn with rfl | hgt
  · have hev : GenContFract.gaussMap =ᶠ[𝓝[>] (1 / ((1 : ℕ) : ℝ))] fun x ↦ 1 / x := by
      filter_upwards [show Ioi (1 : ℝ) ∈ 𝓝[>] (1 / ((1 : ℕ) : ℝ)) by
        simpa using self_mem_nhdsWithin] with x hx
      exact gaussMap_of_gt_one hx
    have hcont : ContinuousAt (fun x : ℝ ↦ 1 / x) (1 / ((1 : ℕ) : ℝ)) :=
      continuousAt_const.div continuousAt_id (by norm_num)
    simpa using (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
  · have hm1 : 1 ≤ n - 1 := by omega
    have hm_pos : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
    have hlt : 1 / (n : ℝ) < 1 / ((n - 1 : ℕ) : ℝ) := by
      rw [← hcast]; exact one_div_lt_one_div_of_lt hm_pos (by linarith)
    have hev : GenContFract.gaussMap =ᶠ[𝓝[>] (1 / (n : ℝ))]
        fun x ↦ 1 / x - ((n - 1 : ℕ) : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT hlt] with x hx
      have hx' : x ∈ Ioo (1 / (((n - 1 : ℕ) : ℤ) + 1 : ℝ)) (1 / (((n - 1 : ℕ) : ℤ) : ℝ)) := by
        simpa [hcast] using hx
      have h1 := (GenContFract.genGaussMap_eq_on_Ioo (K := ℝ) zero_lt_one
        (k := ((n - 1 : ℕ) : ℤ)) (by exact_mod_cast hm1) hx').2
      simpa [GenContFract.gaussMap_def] using h1
    have hcont : ContinuousAt (fun x : ℝ ↦ 1 / x - ((n - 1 : ℕ) : ℝ)) (1 / (n : ℝ)) :=
      (continuousAt_const.div continuousAt_id (one_div_pos.mpr hn_pos).ne').sub continuousAt_const
    convert (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm using 2
    rw [one_div_one_div]; linarith

/-! ### 3. The GKW Transfer Operator `U_h` and Shift-Difference Operator `S_h` (Section 2.2.1) -/

/-- The Gauss–Kuzmin–Wirsing (GKW) Frobenius–Perron transfer operator
`[U_h ρ](x) = ∑_{n=1}^∞ ρ(1 / (n + x)) / (n + x)^2`. -/
noncomputable def gkwOp (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, ρ (1 / ((n + 1 : ℝ) + x)) / ((n + 1 : ℝ) + x) ^ 2

/-- Definitional unfolding of `gkwOp`. -/
theorem gkwOp_def (ρ : ℝ → ℝ) (x : ℝ) :
    gkwOp ρ x = ∑' n : ℕ, ρ (1 / ((n + 1 : ℝ) + x)) / ((n + 1 : ℝ) + x) ^ 2 := rfl

/-- `gkwOp` coincides pointwise with `GenContFract.gaussTransferOp`. -/
theorem gkwOp_eq_gaussTransferOp (ρ : ℝ → ℝ) (x : ℝ) :
    gkwOp ρ x = GenContFract.gaussTransferOp ρ x := by
  rw [gkwOp_def, GenContFract.gaussTransferOp_apply]
  congr 1; ext n
  rw [show (n : ℝ) + 1 + x = 1 + (n : ℝ) + x by ring]; ring

/-- Complex-valued GKW Frobenius–Perron transfer operator
`[U_h ρ](x) = ∑_{n=1}^∞ ρ(1 / (n + x)) / (n + x)^2` for `ρ : ℝ → ℂ`. -/
noncomputable def gkwOpComplex (ρ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, ρ (1 / ((n + 1 : ℝ) + x)) / (((n + 1 : ℝ) + x : ℂ) ^ 2)

/-- Definitional unfolding of `gkwOpComplex`. -/
theorem gkwOpComplex_def (ρ : ℝ → ℂ) (x : ℝ) :
    gkwOpComplex ρ x = ∑' n : ℕ, ρ (1 / ((n + 1 : ℝ) + x)) / (((n + 1 : ℝ) + x : ℂ) ^ 2) := rfl

/-- The shift-difference operator `[S_h ρ](x) = ∑_{n=1}^∞ (ρ(1 / n) - ρ(1 / (n + x)))`. -/
noncomputable def shiftDiffOp (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, (ρ (1 / (n + 1 : ℝ)) - ρ (1 / ((n + 1 : ℝ) + x)))

/-- Definitional unfolding of `shiftDiffOp`. -/
theorem shiftDiffOp_def (ρ : ℝ → ℝ) (x : ℝ) :
    shiftDiffOp ρ x = ∑' n : ℕ, (ρ (1 / (n + 1 : ℝ)) - ρ (1 / ((n + 1 : ℝ) + x))) := rfl

/-- Action of `gkwOp` on the identity function: `[U_h id](x) = ∑_{n=0}^∞ 1 / (n + 1 + x)^3`. -/
theorem gkwOp_id_eq_tsum_inv_cube (x : ℝ) :
    gkwOp id x = ∑' n : ℕ, 1 / ((n + 1 : ℝ) + x) ^ 3 := by
  rw [gkwOp_def]; congr 1; ext n; simp only [id_eq, div_div]; ring

/-- For `x ≥ 0`, `[U_h id](x) = -ψ^{(2)}(x + 1) / 2`. -/
theorem gkwOp_id_eq_neg_polygamma_two_div_two {x : ℝ} (hx : 0 ≤ x) :
    gkwOp id x = -Real.polygamma 2 (x + 1) / 2 := by
  rw [gkwOp_id_eq_tsum_inv_cube]
  have hsum := Real.hasSum_polygamma_of_pos (m := 2) (by omega) (by linarith : 0 < x + 1)
  have hdiv := hsum.div_const (-2 : ℝ)
  rw [div_neg, ← neg_div] at hdiv
  refine HasSum.tsum_eq (hdiv.congr_fun fun n ↦ ?_)
  rw [show x + 1 + (n : ℝ) = (n : ℝ) + 1 + x by ring]
  norm_num [Nat.factorial]; ring

private lemma ascPochhammer_eval_one (k : ℕ) :
    (ascPochhammer ℝ k).eval (1 : ℝ) = (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]; push_cast; ring

private lemma ascPochhammer_eval_ne_zero {a : ℝ} (ha : ∀ j : ℕ, a + (j : ℝ) ≠ 0) (k : ℕ) :
    (ascPochhammer ℝ k).eval a ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_ne_zero ih (ha k)

private lemma ascPochhammer_eval_shift_ratio (a : ℝ) (ha : ∀ j : ℕ, a + (j : ℝ) ≠ 0) (k : ℕ) :
    (ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval (a + 1) = a / (a + k) := by
  induction k with
  | zero => simp [div_self (by simpa using ha 0)]
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have ha1 : ∀ j : ℕ, (a + 1) + (j : ℝ) ≠ 0 := fun j ↦ by
      have h := ha (j + 1); push_cast at h; intro h0; exact h (by linarith)
    have hnum_ne : (ascPochhammer ℝ k).eval (a + 1) ≠ 0 := ascPochhammer_eval_ne_zero ha1 k
    have hak : a + (k : ℝ) ≠ 0 := ha k
    have hak1 : a + 1 + (k : ℝ) ≠ 0 := ha1 k
    have hstep : ((ascPochhammer ℝ k).eval a * (a + k)) /
        ((ascPochhammer ℝ k).eval (a + 1) * (a + 1 + k)) =
        ((ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval (a + 1)) *
        ((a + k) / (a + 1 + k)) := mul_div_mul_comm _ _ _ _
    rw [hstep, ih]
    push_cast
    rw [show a + ((k : ℝ) + 1) = a + 1 + (k : ℝ) by ring]
    field_simp [hak, hak1]

/-- For `x ≥ 0`, `[U_h id](x) = ₄F₃(1, x+1, x+1, x+1; x+2, x+2, x+2; 1) / (x + 1)^3`. -/
theorem gkwOp_id_eq_hypergeometric_4F3 {x : ℝ} (hx : 0 ≤ x) :
    gkwOp id x =
      Hypergeometric.generalized ![1, x + 1, x + 1, x + 1] ![x + 2, x + 2, x + 2] 1 /
        (x + 1) ^ 3 := by
  rw [gkwOp_id_eq_tsum_inv_cube, Hypergeometric.generalized_def, ← tsum_div_const]
  congr 1; ext k
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one, ascPochhammer_eval_one]
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  have ha : ∀ j : ℕ, x + 1 + (j : ℝ) ≠ 0 := fun j ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have ha2 : ∀ j : ℕ, x + 2 + (j : ℝ) ≠ 0 := fun j ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hrat := ascPochhammer_eval_shift_ratio (x + 1) ha k
  rw [show x + 1 + 1 = x + 2 by ring] at hrat
  have hx1 : x + 1 ≠ 0 := by linarith
  have hden : (ascPochhammer ℝ k).eval (x + 2) ≠ 0 := ascPochhammer_eval_ne_zero ha2 k
  have hcube :
      ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval (x + 1) * (ascPochhammer ℝ k).eval (x + 1) *
          (ascPochhammer ℝ k).eval (x + 1)) /
        ((k.factorial : ℝ) * ((ascPochhammer ℝ k).eval (x + 2) * (ascPochhammer ℝ k).eval (x + 2) *
          (ascPochhammer ℝ k).eval (x + 2))) =
      ((ascPochhammer ℝ k).eval (x + 1) / (ascPochhammer ℝ k).eval (x + 2)) ^ 3 := by
    field_simp [hfac, hden]
  rw [hcube, hrat, div_pow, div_div, show x + 1 + (k : ℝ) = (k : ℝ) + 1 + x by ring]
  field_simp [hx1]

/-- The integral of `[U_h id]` over `[0, 1]` equals `1 / 2`. -/
theorem integral_gkwOp_id : ∫ x in (0 : ℝ)..1, gkwOp id x = 1 / 2 := by
  have hcongr : EqOn (gkwOp id) (fun x ↦ -Real.polygamma 2 (x + 1) / 2) (uIcc 0 1) := by
    intro x hx; rw [uIcc_of_le zero_le_one] at hx
    exact gkwOp_id_eq_neg_polygamma_two_div_two hx.1
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ -Real.polygamma 1 (t + 1) / 2) (-Real.polygamma 2 (x + 1) / 2) x := by
    intro x hx; rw [uIcc_of_le zero_le_one] at hx
    have hreg : ∀ k : ℕ, (x + 1) + (k : ℝ) ≠ 0 := fun k ↦ by
      linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
    have hd1 : HasDerivAt (Real.polygamma 1) (Real.polygamma 2 (x + 1)) (x + 1) := by
      rw [Real.polygamma_succ]; exact (Real.differentiableAt_polygamma 1 hreg).hasDerivAt
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.polygamma 1 (t + 1)) (Real.polygamma 2 (x + 1)) x := by
      simpa [Function.comp_def] using hd1.comp x ((hasDerivAt_id' x).add_const (1 : ℝ))
    exact (hd2.neg).div_const 2
  have hcont : ContinuousOn (fun x : ℝ ↦ -Real.polygamma 2 (x + 1) / 2) (uIcc 0 1) := by
    have hsub : MapsTo (fun x : ℝ ↦ x + 1) (uIcc 0 1) (Ioi 0) := fun x hx ↦ by
      rw [uIcc_of_le zero_le_one] at hx; exact show 0 < x + 1 by linarith [hx.1]
    exact (((Real.contDiffOn_polygamma_Ioi 2).continuousOn.comp
      (continuousOn_id.add continuousOn_const) hsub).neg).div_const 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have h2 : Real.polygamma 1 (1 + 1) = Real.polygamma 1 1 - 1 := by
    have h := Real.polygamma_add_one_of_pos (m := 1) le_rfl zero_lt_one
    norm_num [Nat.factorial, Real.polygamma_one_one] at h ⊢; linarith
  rw [zero_add, h2]; ring

/-- For `x ≥ 0`, `[S_h id](x) = γ + ψ(x + 1)`. -/
theorem shiftDiffOp_id_eq_eulerMascheroni_add_digamma {x : ℝ} (hx : 0 ≤ x) :
    shiftDiffOp id x = Real.eulerMascheroniConstant + Real.digamma (x + 1) := by
  have hnonpole : ∀ m : ℕ, ((x + 1 : ℝ) : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hre := congrArg Complex.re (Complex.digamma_eq_gaussSeries hnonpole)
  rw [Complex.digamma_ofReal, Complex.ofReal_re, Complex.add_re, Complex.neg_re,
    Complex.ofReal_re] at hre
  have hsum_re :
      (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (((x + 1 : ℝ) : ℂ) + (n : ℂ)))).re =
        shiftDiffOp id x := by
    rw [Complex.re_tsum (Complex.summable_gaussSeries ((x + 1 : ℝ) : ℂ)), shiftDiffOp_def]
    congr 1; ext n; simp only [id_eq]
    have hcast :
        (1 / ((n : ℂ) + 1) - 1 / (((x + 1 : ℝ) : ℂ) + (n : ℂ))) =
          ((1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + x) : ℝ) : ℂ) := by
      push_cast; congr 2; ring
    rw [hcast, Complex.ofReal_re]
  linarith

/-- At `x = 1`, `[S_h id](1) = 1`. -/
theorem shiftDiffOp_id_one : shiftDiffOp id 1 = 1 := by
  rw [shiftDiffOp_id_eq_eulerMascheroni_add_digamma zero_le_one]
  have hreg : ∀ m : ℕ, (1 : ℝ) ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [Real.digamma_apply_add_one hreg, Real.digamma_one]; ring

/-- The true integral of `[S_h id]` over `[0, 1]` equals `γ` (correcting Section 2.2.1, Eq (46)). -/
theorem integral_shiftDiffOp_id :
    ∫ x in (0 : ℝ)..1, shiftDiffOp id x = Real.eulerMascheroniConstant := by
  have hcongr : EqOn (shiftDiffOp id)
      (fun x ↦ Real.eulerMascheroniConstant + Real.digamma (x + 1)) (uIcc 0 1) := by
    intro x hx; rw [uIcc_of_le zero_le_one] at hx
    exact shiftDiffOp_id_eq_eulerMascheroni_add_digamma hx.1
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.eulerMascheroniConstant * t + Real.log (Real.Gamma (t + 1)))
        (Real.eulerMascheroniConstant + Real.digamma (x + 1)) x := by
    intro x hx; rw [uIcc_of_le zero_le_one] at hx
    have hreg : ∀ m : ℕ, x + 1 ≠ -(m : ℝ) := fun m ↦ by
      linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (Real.Gamma (t + 1))) (Real.digamma (x + 1)) x := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_log_Gamma hreg).comp x ((hasDerivAt_id' x).add_const (1 : ℝ))
    have hd0 : HasDerivAt (fun t : ℝ ↦ Real.eulerMascheroniConstant * t)
        Real.eulerMascheroniConstant x := by
      simpa using (hasDerivAt_id' x).const_mul Real.eulerMascheroniConstant
    exact hd0.add hd2
  have hcont : ContinuousOn
      (fun x : ℝ ↦ Real.eulerMascheroniConstant + Real.digamma (x + 1)) (uIcc 0 1) := by
    have hsub : MapsTo (fun x : ℝ ↦ x + 1) (uIcc 0 1) (Ioi 0) := fun x hx ↦ by
      rw [uIcc_of_le zero_le_one] at hx; exact show 0 < x + 1 by linarith [hx.1]
    have hdig : ContinuousOn Real.digamma (Ioi 0) := by
      simpa [funext Real.polygamma_zero] using (Real.contDiffOn_polygamma_Ioi 0).continuousOn
    exact continuousOn_const.add (hdig.comp (continuousOn_id.add continuousOn_const) hsub)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hG2 : Real.Gamma (1 + 1) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [hG2, zero_add, Real.Gamma_one, Real.log_one]; ring

/-- Counterexample to Section 2.2.1, Eq (46): `∫_0^1 [S_h id](x) dx ≠ 1 - γ` since
`γ > 0.577215 > 1 / 2`. -/
theorem integral_shiftDiffOp_id_ne_one_sub_gamma :
    ∫ x in (0 : ℝ)..1, shiftDiffOp id x ≠ 1 - Real.eulerMascheroniConstant := by
  rw [integral_shiftDiffOp_id]; linarith [Real.eulerMascheroniConstant_gt_d6]

/-! ### 4. Piecewise Integration and Mellin Transform of `h(x)` (Sections 2.2.2–2.2.3) -/

/-- The Heaviside step function `θ(x) = 0` for `x < 0` and `1` for `x ≥ 0`. -/
noncomputable def heaviside (x : ℝ) : ℝ :=
  if x < 0 then 0 else 1

/-- Definitional unfolding of `heaviside`. -/
theorem heaviside_def (x : ℝ) : heaviside x = if x < 0 then 0 else 1 := rfl

/-- `heaviside x = 0` for `x < 0`. -/
@[simp, grind =]
theorem heaviside_of_neg {x : ℝ} (hx : x < 0) : heaviside x = 0 := by simp [heaviside_def, hx]

/-- `heaviside x = 1` for `0 ≤ x`. -/
@[simp, grind =]
theorem heaviside_of_nonneg {x : ℝ} (hx : 0 ≤ x) : heaviside x = 1 := by
  simp [heaviside_def, not_lt.mpr hx]

/-- The `n`-th piecewise component `h_n(x)` of the Gauss map, supported on
`(1 / (n + 1), 1 / n)`. -/
noncomputable def gaussPiece (n : ℕ) (x : ℝ) : ℝ :=
  if 1 / ((n : ℝ) + 1) < x ∧ x < 1 / (n : ℝ) then (1 - x * (n : ℝ)) / x else 0

/-- Definitional unfolding of `gaussPiece`. -/
theorem gaussPiece_def (n : ℕ) (x : ℝ) :
    gaussPiece n x =
      if 1 / ((n : ℝ) + 1) < x ∧ x < 1 / (n : ℝ) then (1 - x * (n : ℝ)) / x else 0 := rfl

/-- Heaviside step-difference representation of `gaussPiece` (Section 2.2.2, Eq (49)): for
`1 ≤ n` and
`x ≠ 1 / (n + 1)`, `h_n(x) = ((1 - x n) / x) * (θ((x n + x - 1) / (n + 1)) - θ((x n - 1) / n))`
(with `x ≠ 1 / (n + 1)` sharp since `θ(0) = 1` at the left endpoint). -/
theorem gaussPiece_eq_mul_heaviside_sub {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ≠ 1 / ((n : ℝ) + 1)) :
    gaussPiece n x =
      ((1 - x * (n : ℝ)) / x) *
        (heaviside ((x * (n : ℝ) + x - 1) / ((n : ℝ) + 1)) -
          heaviside ((x * (n : ℝ) - 1) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [gaussPiece_def]
  rcases lt_trichotomy x (1 / ((n : ℝ) + 1)) with hlt | heq | hgt
  · have h1 : (x * (n : ℝ) + x - 1) / ((n : ℝ) + 1) < 0 :=
      div_neg_of_neg_of_pos (by have := (lt_div_iff₀ hn1_pos).mp hlt; linarith) hn1_pos
    have h2 : (x * (n : ℝ) - 1) / (n : ℝ) < 0 := by
      have hlt' : x < 1 / (n : ℝ) := hlt.trans (one_div_lt_one_div_of_lt hn_pos (by linarith))
      exact div_neg_of_neg_of_pos (by have := (lt_div_iff₀ hn_pos).mp hlt'; linarith) hn_pos
    rw [ite_eq_right (fun h ↦ not_lt_of_gt hlt h.1), heaviside_of_neg h1, heaviside_of_neg h2,
      sub_zero, mul_zero]
  · exact absurd heq hx
  · have h1 : 0 ≤ (x * (n : ℝ) + x - 1) / ((n : ℝ) + 1) :=
      div_nonneg (by have := (div_lt_iff₀ hn1_pos).mp hgt; linarith) hn1_pos.le
    rw [heaviside_of_nonneg h1]
    rcases lt_or_ge x (1 / (n : ℝ)) with hlt2 | hge2
    · have h2 : (x * (n : ℝ) - 1) / (n : ℝ) < 0 :=
        div_neg_of_neg_of_pos (by have := (lt_div_iff₀ hn_pos).mp hlt2; linarith) hn_pos
      rw [ite_eq_left ⟨hgt, hlt2⟩, heaviside_of_neg h2, sub_zero, mul_one]
    · have h2 : 0 ≤ (x * (n : ℝ) - 1) / (n : ℝ) :=
        div_nonneg (by have := (div_le_iff₀ hn_pos).mp hge2; linarith) hn_pos.le
      rw [ite_eq_right (fun h ↦ not_lt_of_ge hge2 h.2), heaviside_of_nonneg h2, sub_self,
        mul_zero]

/-- The partitioned integral operator `[P f](n)` on `(0, ∞)`: `∫_1^∞ f(x) dx` for `n = 0` and
`∫_{1/(n+1)}^{1/n} f(x) dx` for `n ≥ 1`. -/
noncomputable def partIntegral (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then ∫ x in Ioi (1 : ℝ), f x else ∫ x in (1 / ((n : ℝ) + 1))..(1 / (n : ℝ)), f x

/-- Definitional unfolding of `partIntegral`. -/
theorem partIntegral_def (f : ℝ → ℝ) (n : ℕ) :
    partIntegral f n =
      if n = 0 then ∫ x in Ioi (1 : ℝ), f x
      else ∫ x in (1 / ((n : ℝ) + 1))..(1 / (n : ℝ)), f x := rfl

/-- At `n = 0`, `partIntegral f 0 = ∫ x in Ioi 1, f x`. -/
@[simp, grind =]
theorem partIntegral_zero (f : ℝ → ℝ) : partIntegral f 0 = ∫ x in Ioi (1 : ℝ), f x := by
  simp [partIntegral_def]

/-- For `1 ≤ n`, `partIntegral f n = ∫_{1/(n+1)}^{1/n} f(x) dx`. -/
theorem partIntegral_of_pos (f : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    partIntegral f n = ∫ x in (1 / ((n : ℝ) + 1))..(1 / (n : ℝ)), f x := by
  simp [partIntegral_def, show n ≠ 0 by omega]

/-- Simp form of `partIntegral` at `n + 1`. -/
@[simp, grind =]
theorem partIntegral_succ (f : ℝ → ℝ) (n : ℕ) :
    partIntegral f (n + 1) =
      ∫ x in (1 / (((n : ℝ) + 1) + 1))..(1 / ((n : ℝ) + 1)), f x := by
  rw [partIntegral_of_pos f (Nat.succ_le_succ (Nat.zero_le n))]; push_cast; rfl

/-- For `1 ≤ n`, `[P 1](n) = 1 / (n * (n + 1))` (Section 2.2.2, Eq (55)). -/
theorem partIntegral_one {n : ℕ} (hn : 1 ≤ n) :
    partIntegral (fun _ ↦ 1) n = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
  rw [partIntegral_of_pos _ hn, intervalIntegral.integral_const, smul_eq_mul, mul_one,
    gaussInterval_length hn]

/-- On `(0, 1) \ {1 / (n + 1) : n : ℕ}`, the Gauss map equals `∑' n, gaussPiece (n + 1) x`. -/
theorem gaussMap_eq_tsum_gaussPiece {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hne : ∀ n : ℕ, x ≠ 1 / ((n : ℝ) + 1)) :
    GenContFract.gaussMap x = ∑' n : ℕ, gaussPiece (n + 1) x := by
  have hmem : x ∈ ⋃ n : ℕ, gaussInterval (n + 1) := by
    rw [iUnion_gaussInterval_eq]; exact ⟨⟨hx0, hx1⟩, fun ⟨n, hn⟩ ↦ hne n hn⟩
  rcases mem_iUnion.mp hmem with ⟨k, hk⟩
  rw [gaussInterval_succ] at hk
  have hsingle : ∀ n : ℕ, n ≠ k → gaussPiece (n + 1) x = 0 := fun n hnk ↦ by
    rw [gaussPiece_def, ite_eq_right_iff]
    intro hmem_n
    have hdisj := pairwiseDisjoint_gaussInterval (show n + 1 ≠ k + 1 by omega)
    have hxn : x ∈ gaussInterval (n + 1) := by
      rw [gaussInterval_succ]; push_cast at hmem_n
      simpa [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] using hmem_n
    exact absurd hxn (Set.disjoint_right.mp hdisj (by rw [gaussInterval_succ]; exact hk))
  rw [tsum_eq_single k hsingle, gaussPiece_def]
  have hk' : 1 / (((k + 1 : ℕ) : ℝ) + 1) < x ∧ x < 1 / ((k + 1 : ℕ) : ℝ) := by
    push_cast; simpa [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring] using hk
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hk' h]
  have hgauss := (GenContFract.genGaussMap_eq_on_Ioo (K := ℝ) zero_lt_one
    (k := ((k + 1 : ℕ) : ℤ)) (by omega) (by simpa using hk')).2
  rw [GenContFract.gaussMap_def, hgauss]; push_cast; field_simp [hx0.ne']

/-- Piecewise integral of the Gauss map over `I_n = (1 / (n + 1), 1 / n)` for `n ≥ 1`. -/
theorem integral_gaussMap_I_n {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (1 / ((n : ℝ) + 1))..(1 / (n : ℝ)), GenContFract.gaussMap x =
      (Real.log ((n : ℝ) + 1) * (n : ℝ) + Real.log ((n : ℝ) + 1) -
        Real.log (n : ℝ) * (n : ℝ) - Real.log (n : ℝ) - 1) / ((n : ℝ) + 1) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn_pos (by linarith)
  have hcongr : EqOn GenContFract.gaussMap (fun x ↦ x⁻¹ - (n : ℝ))
      (Ioc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ))) := fun x hx ↦ by
    have h := GenContFract.genGaussMap_eq_sub_on_Ioc (K := ℝ) zero_lt_one
      (k := (n : ℤ)) (by exact_mod_cast hn) (by simpa using hx)
    simpa [GenContFract.gaussMap_def, one_div] using h
  rw [intervalIntegral.integral_of_le hle,
    setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le hle]
  have hne0 : ∀ x ∈ uIcc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)), x ≠ 0 := fun x hx ↦ by
    rw [uIcc_of_le hle] at hx
    exact (lt_of_lt_of_le (one_div_pos.mpr hn1_pos) hx.1).ne'
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)) :=
    intervalIntegral.intervalIntegrable_inv hne0 continuousOn_id
  rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const,
    integral_inv_of_pos (one_div_pos.mpr hn1_pos) (one_div_pos.mpr hn_pos),
    intervalIntegral.integral_const, smul_eq_mul]
  have hdiv : (1 / (n : ℝ)) / (1 / ((n : ℝ) + 1)) = ((n : ℝ) + 1) / (n : ℝ) := by
    field_simp [hn_pos.ne', hn1_pos.ne']
  rw [hdiv, Real.log_div hn1_pos.ne' hn_pos.ne']
  field_simp [hn_pos.ne', hn1_pos.ne']; ring

/-- The series of piecewise integrals `∫_{1/(n+2)}^{1/(n+1)} h(x) dx` sums to `1 - γ`. -/
theorem hasSum_integral_gaussMap_I_n :
    HasSum (fun n : ℕ ↦
      ∫ x in (1 / (((n : ℝ) + 1) + 1))..(1 / ((n : ℝ) + 1)), GenContFract.gaussMap x)
      (1 - Real.eulerMascheroniConstant) := by
  have hterm : ∀ n : ℕ,
      (∫ x in (1 / (((n : ℝ) + 1) + 1))..(1 / ((n : ℝ) + 1)), GenContFract.gaussMap x) =
        (Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1)) - 1 / ((n : ℝ) + 2) := fun n ↦ by
    have h := integral_gaussMap_I_n (n := n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    push_cast at h; rw [h]
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]; field_simp [h2]; ring
  have hnonneg : ∀ n : ℕ,
      0 ≤ ∫ x in (1 / (((n : ℝ) + 1) + 1))..(1 / ((n : ℝ) + 1)), GenContFract.gaussMap x := by
    intro n
    exact intervalIntegral.integral_nonneg
      (one_div_le_one_div_of_le (by positivity) (by linarith))
      fun x _ ↦ GenContFract.gaussMap_nonneg x
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hpart : ∀ N : ℕ,
      (∑ n ∈ Finset.range N,
        ∫ x in (1 / (((n : ℝ) + 1) + 1))..(1 / ((n : ℝ) + 1)), GenContFract.gaussMap x) =
        1 - ((harmonic (N + 1) : ℝ) - Real.log ((N + 1 : ℕ) : ℝ)) := fun N ↦ by
    induction N with
    | zero => simp [harmonic_succ, harmonic_zero]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hterm N, harmonic_succ (N + 1), Rat.cast_add, Rat.cast_inv,
        Rat.cast_natCast]
      push_cast
      rw [show (N : ℝ) + 1 + 1 = (N : ℝ) + 2 by ring, one_div]; ring
  simp_rw [hpart]
  have ht : Tendsto (fun N : ℕ ↦ (harmonic (N + 1) : ℝ) - Real.log ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
  exact tendsto_const_nhds.sub ht

private lemma measurable_gaussMap : Measurable (GenContFract.gaussMap (K := ℝ)) := by
  have h : (GenContFract.gaussMap (K := ℝ)) = fun x : ℝ ↦ Int.fract (1 / x) :=
    funext fun x ↦ by rw [GenContFract.gaussMap_def, GenContFract.genGaussMap_def]
  rw [h]; exact measurable_fract.comp (measurable_const.div measurable_id)

private lemma integrableOn_gaussMap_mul_rpow {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ GenContFract.gaussMap x * x ^ (s - 1)) (Ioc 0 1) := by
  have hdom : IntegrableOn (fun x : ℝ ↦ x ^ (s - 1)) (Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  refine hdom.mono'
    (measurable_gaussMap.mul (measurable_id.pow_const (s - 1))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (GenContFract.gaussMap_nonneg x),
    abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hx.1.le _) (GenContFract.gaussMap_lt_one x).le

/-- Partitioned integration over `(0, 1]` into the Gauss-map oblong intervals
`I_{n+1} = (1 / (n + 2), 1 / (n + 1)]` for any normed-space-valued function integrable on `(0, 1]`.
-/
theorem integral_unit_eq_tsum_part {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : IntegrableOn f (Ioc 0 1)) :
    HasSum (fun n : ℕ ↦ ∫ x in (1 / (((n : ℝ) + 1) + 1))..(1 / ((n : ℝ) + 1)), f x)
      (∫ x in (0 : ℝ)..1, f x) := by
  have hU : (⋃ n : ℕ, Ioc (1 / (((n : ℝ) + 1) + 1)) (1 / ((n : ℝ) + 1))) = Ioc (0 : ℝ) 1 := by
    simpa [add_comm (1 : ℝ)] using GenContFract.iUnion_Ioc_genGauss_eq_Ioc (K := ℝ) (N := 1) le_rfl
  have hdisj : Pairwise (Disjoint on fun n : ℕ ↦
      Ioc (1 / (((n : ℝ) + 1) + 1)) (1 / ((n : ℝ) + 1))) := by
    simpa [add_comm (1 : ℝ)] using GenContFract.pairwiseDisjoint_Ioc_genGauss (K := ℝ) 1
  have hsum := MeasureTheory.hasSum_integral_iUnion (μ := volume) (f := f)
    (fun _ ↦ measurableSet_Ioc) hdisj (by rwa [hU])
  rw [hU, ← intervalIntegral.integral_of_le zero_le_one] at hsum
  exact hsum.congr_fun fun n ↦ intervalIntegral.integral_of_le (μ := volume) (f := f)
    (one_div_le_one_div_of_le (by positivity) (by linarith))

/-- Partitioned integration over `(0, 1]`: for `f` integrable on `(0, 1]`,
`∑_{n=0}^∞ [P f](n + 1) = ∫_0^1 f(x) dx`. -/
theorem hasSum_partIntegral_unit {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 1)) :
    HasSum (fun n : ℕ ↦ partIntegral f (n + 1)) (∫ x in (0 : ℝ)..1, f x) := by
  simpa only [partIntegral_succ] using integral_unit_eq_tsum_part hf

/-- Partitioned integration over `(0, ∞)`: for `f` integrable on `(0, ∞)`,
`∑_{n=0}^∞ [P f](n) = ∫_0^∞ f(x) dx`. -/
theorem hasSum_partIntegral_Ioi_zero {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    HasSum (partIntegral f) (∫ x in Ioi (0 : ℝ), f x) := by
  have hf_unit : IntegrableOn f (Ioc 0 1) := hf.mono_set fun _ hx ↦ hx.1
  have hf_top : IntegrableOn f (Ioi 1) := hf.mono_set fun _ hx ↦ zero_lt_one.trans hx
  have hsplit : ∫ x in Ioi (0 : ℝ), f x = partIntegral f 0 + ∫ x in (0 : ℝ)..1, f x := by
    have hU : Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi zero_le_one
    have hd : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) := Ioc_disjoint_Ioi le_rfl
    rw [← hU, setIntegral_union hd measurableSet_Ioi hf_unit hf_top, partIntegral_zero,
      intervalIntegral.integral_of_le zero_le_one, add_comm]
  rw [hsplit, ← hasSum_nat_add_iff' 1]
  simpa only [Finset.sum_range_one, add_sub_cancel_left] using hasSum_partIntegral_unit hf_unit

/-- Explicit evaluation of `partIntegral GenContFract.gaussMap n` for `1 ≤ n`. -/
theorem partIntegral_gaussMap {n : ℕ} (hn : 1 ≤ n) :
    partIntegral GenContFract.gaussMap n =
      (Real.log ((n : ℝ) + 1) * (n : ℝ) + Real.log ((n : ℝ) + 1) -
        Real.log (n : ℝ) * (n : ℝ) - Real.log (n : ℝ) - 1) / ((n : ℝ) + 1) := by
  rw [partIntegral_of_pos _ hn, integral_gaussMap_I_n hn]

/-- The unit integral of the Gauss map equals `1 - γ`. -/
theorem integral_gaussMap_unit :
    ∫ x in (0 : ℝ)..1, GenContFract.gaussMap x = 1 - Real.eulerMascheroniConstant := by
  have hint : IntegrableOn (GenContFract.gaussMap (K := ℝ)) (Ioc (0 : ℝ) 1) := by
    simpa using integrableOn_gaussMap_mul_rpow (s := 1) zero_lt_one
  exact (integral_unit_eq_tsum_part hint).unique hasSum_integral_gaussMap_I_n

/-- For `y ≥ 1`, `∫_1^y h(x) dx = log y`. -/
theorem integral_gaussMap_one_to_y {y : ℝ} (hy : 1 ≤ y) :
    ∫ x in (1 : ℝ)..y, GenContFract.gaussMap x = Real.log y := by
  have hcongr : EqOn GenContFract.gaussMap (fun x ↦ x⁻¹) (Ioo 1 y) := fun x hx ↦ by
    rw [gaussMap_of_gt_one hx.1, one_div]
  rw [intervalIntegral.integral_of_le hy, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hy, integral_inv_of_pos zero_lt_one (by linarith), div_one]

/-- For `n ≥ 2`, `∫_1^∞ (log y / y^n) dy = 1 / (n - 1)^2`. -/
theorem integral_Ioi_log_div_pow {n : ℕ} (hn : 2 ≤ n) :
    ∫ y in Ioi (1 : ℝ), Real.log y / y ^ n = 1 / ((n : ℝ) - 1) ^ 2 := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let F : ℝ → ℝ := fun y ↦ -(((n : ℝ) - 1) * Real.log y + 1) / (((n : ℝ) - 1) ^ 2 * y ^ (n - 1))
  have hderiv : ∀ y ∈ Ici (1 : ℝ), HasDerivAt F (Real.log y / y ^ n) y := by
    intro y hy
    have hypos : (0 : ℝ) < y := lt_of_lt_of_le zero_lt_one hy
    have hnum : HasDerivAt (fun t : ℝ ↦ -(((n : ℝ) - 1) * Real.log t + 1))
        (-(((n : ℝ) - 1) * y⁻¹)) y :=
      (((Real.hasDerivAt_log hypos.ne').const_mul ((n : ℝ) - 1)).add_const 1).neg
    have hden : HasDerivAt (fun t : ℝ ↦ ((n : ℝ) - 1) ^ 2 * t ^ (n - 1))
        (((n : ℝ) - 1) ^ 2 * (((n - 1 : ℕ) : ℝ) * y ^ (n - 1 - 1))) y := by
      simpa using (hasDerivAt_pow (n - 1) y).const_mul (((n : ℝ) - 1) ^ 2)
    have hq := hnum.div hden (by positivity : ((n : ℝ) - 1) ^ 2 * y ^ (n - 1) ≠ 0)
    refine hq.congr_deriv ?_
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hpow1 : y ^ n = y ^ (n - 1) * y := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hpow2 : y ^ (n - 1) = y ^ (n - 1 - 1) * y := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hcast, hpow1, hpow2]; field_simp [hypos.ne', hn1_pos.ne']; ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hlog : Tendsto (fun y : ℝ ↦ Real.log y / y ^ (n - 1)) atTop (𝓝 0) := by
      have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have ho := (isLittleO_log_rpow_atTop hpos).tendsto_div_nhds_zero
      refine ho.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y _
      simp [Real.rpow_natCast]
    have hinv : Tendsto (fun y : ℝ ↦ (1 : ℝ) / y ^ (n - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega : n - 1 ≠ 0))
    have hcomb : Tendsto (fun y : ℝ ↦
        (-1 / ((n : ℝ) - 1)) * (Real.log y / y ^ (n - 1)) +
          (-1 / ((n : ℝ) - 1) ^ 2) * (1 / y ^ (n - 1))) atTop (𝓝 0) := by
      simpa using (hlog.const_mul (-1 / ((n : ℝ) - 1))).add
        (hinv.const_mul (-1 / ((n : ℝ) - 1) ^ 2))
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    dsimp only [F]; field_simp [hn1_pos.ne', hy.ne']; ring
  have hnonneg : ∀ y ∈ Ioi (1 : ℝ), 0 ≤ Real.log y / y ^ n := fun y hy ↦ by
    have hypos : (0 : ℝ) < y := lt_trans zero_lt_one hy
    exact div_nonneg (Real.log_nonneg hy.out.le) (by positivity)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim]
  dsimp only [F]; rw [Real.log_one, one_pow]; field_simp [hn1_pos.ne']; ring

/-- Summing `∫_1^∞ (∫_1^y h(x) dx) / y^(n+2) dy` over `n : ℕ` yields `π² / 6`. -/
theorem hasSum_integral_Ioi_integral_gaussMap_div_pow :
    HasSum (fun n : ℕ ↦
      ∫ y in Ioi (1 : ℝ), (∫ x in (1 : ℝ)..y, GenContFract.gaussMap x) / y ^ (n + 2))
      (Real.pi ^ 2 / 6) := by
  have hz := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), div_zero,
    sub_zero] at hz
  refine hz.congr_fun fun n ↦ ?_
  have hcongr : EqOn (fun y : ℝ ↦ (∫ x in (1 : ℝ)..y, GenContFract.gaussMap x) / y ^ (n + 2))
      (fun y : ℝ ↦ Real.log y / y ^ (n + 2)) (Ioi 1) := fun y hy ↦ by
    dsimp only; rw [integral_gaussMap_one_to_y hy.out.le]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_Ioi_log_div_pow (by omega : 2 ≤ n + 2)]
  push_cast; ring

private lemma mul_cpow_eq_cpow_one_add {a : ℝ} (ha : 0 < a) (p : ℂ) :
    (a : ℂ) * (a : ℂ) ^ p = (a : ℂ) ^ (1 + p) := by
  rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha.ne'), Complex.cpow_one]

private lemma one_div_cpow_of_pos {a : ℝ} (ha : 0 < a) (p : ℂ) :
    ((1 / a : ℝ) : ℂ) ^ p = (a : ℂ) ^ (-p) := by
  rw [one_div, Complex.ofReal_inv, Complex.inv_cpow_eq_ite,
    ite_eq_right (by rw [Complex.arg_ofReal_of_nonneg ha.le]; exact Real.pi_ne_zero.symm),
    ← Complex.cpow_neg]

private lemma integral_gaussMap_mul_cpow_ofReal_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (s : ℝ) :
    (∫ x in a..b, (GenContFract.gaussMap (K := ℝ) x : ℂ) * (x : ℂ) ^ ((s : ℂ) - 1)) =
      (((∫ x in a..b, GenContFract.gaussMap x * x ^ (s - 1)) : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
  rw [show (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (ha.trans hx.1.le), Complex.ofReal_mul]

/-- Complex piecewise Mellin transform of the Gauss map on `I_n = (1 / (n + 1), 1 / n)` for `n ≥ 1`,
`s ≠ 0`, and `s ≠ 1`. -/
theorem mellin_gaussMap_I_n_complex {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    ∫ x in (1 / ((n : ℝ) + 1))..(1 / (n : ℝ)),
        (GenContFract.gaussMap (K := ℝ) x : ℂ) * (x : ℂ) ^ (s - 1) =
      -(((n : ℂ) * ((n : ℂ) + 1) ^ (-s) + s * ((n : ℂ) + 1) ^ (-s) - (n : ℂ) ^ (1 - s)) /
        (s * (s - 1))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn_pos (by linarith)
  have hcongr : EqOn (fun x : ℝ ↦ (GenContFract.gaussMap (K := ℝ) x : ℂ) * (x : ℂ) ^ (s - 1))
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 2) - (n : ℂ) * (x : ℂ) ^ (s - 1))
      (Ioc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ))) := fun x hx ↦ by
    dsimp only
    have hxpos : 0 < x := lt_trans (one_div_pos.mpr hn1_pos) hx.1
    have hg := GenContFract.genGaussMap_eq_sub_on_Ioc (K := ℝ) zero_lt_one
      (k := (n : ℤ)) (by exact_mod_cast hn) (by simpa using hx)
    have hgx : GenContFract.gaussMap x = 1 / x - (n : ℝ) := by
      simpa [GenContFract.gaussMap_def] using hg
    rw [hgx, Complex.ofReal_sub, sub_mul, one_div, Complex.ofReal_inv, ← Complex.cpow_neg_one,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hxpos.ne')]
    push_cast; congr 2; ring
  rw [intervalIntegral.integral_of_le hle,
    setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le hle]
  have hnotmem : (0 : ℝ) ∉ uIcc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)) := by
    rw [uIcc_of_le hle]; intro h0; linarith [one_div_pos.mpr hn1_pos, h0.1]
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) ^ (s - 2)) volume
      (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)) :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr hnotmem)
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ (n : ℂ) * (x : ℂ) ^ (s - 1)) volume
      (1 / ((n : ℝ) + 1)) (1 / (n : ℝ)) :=
    (intervalIntegral.intervalIntegrable_cpow (Or.inr hnotmem)).const_mul (n : ℂ)
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    integral_cpow (Or.inr ⟨fun h ↦ hs1 (by linear_combination h), hnotmem⟩),
    integral_cpow (Or.inr ⟨fun h ↦ hs0 (by linear_combination h), hnotmem⟩),
    show s - 2 + 1 = s - 1 by ring, show s - 1 + 1 = s by ring,
    one_div_cpow_of_pos hn_pos, one_div_cpow_of_pos hn1_pos,
    one_div_cpow_of_pos hn_pos, one_div_cpow_of_pos hn1_pos,
    show -(s - 1) = 1 - s by ring,
    show (((n : ℝ) + 1 : ℝ) : ℂ) = (n : ℂ) + 1 by push_cast; rfl,
    show ((n : ℝ) : ℂ) = (n : ℂ) by rfl]
  have hn_split : (n : ℂ) * (n : ℂ) ^ (-s) = (n : ℂ) ^ (1 - s) := by
    simpa [show (1 : ℂ) + -s = 1 - s by ring] using mul_cpow_eq_cpow_one_add hn_pos (-s)
  have hn1_split : ((n : ℂ) + 1) ^ (1 - s) = ((n : ℂ) + 1) * ((n : ℂ) + 1) ^ (-s) := by
    have h := mul_cpow_eq_cpow_one_add hn1_pos (-s)
    push_cast at h
    simpa [show (1 : ℂ) + -s = 1 - s by ring] using h.symm
  rw [hn1_split]; field_simp [hs0, sub_ne_zero.mpr hs1]
  linear_combination -(s - 1) * hn_split

/-- Piecewise Mellin transform of the Gauss map on `I_n = (1 / (n + 1), 1 / n)` for `n ≥ 1`,
`s ≠ 0`, and `s ≠ 1`. -/
theorem mellin_gaussMap_I_n {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    ∫ x in (1 / ((n : ℝ) + 1))..(1 / (n : ℝ)), GenContFract.gaussMap x * x ^ (s - 1) =
      -(((n : ℝ) * ((n : ℝ) + 1) ^ (-s) + s * ((n : ℝ) + 1) ^ (-s) - (n : ℝ) ^ (1 - s)) /
        (s * (s - 1))) := by
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < n)) (by linarith)
  have hc := congrArg Complex.re
    (mellin_gaussMap_I_n_complex hn (s := (s : ℂ)) (by exact_mod_cast hs0) (by exact_mod_cast hs1))
  have hrhs :
      -(((n : ℂ) * ((n : ℂ) + 1) ^ (-(s : ℂ)) + (s : ℂ) * ((n : ℂ) + 1) ^ (-(s : ℂ)) -
          (n : ℂ) ^ (1 - (s : ℂ))) / ((s : ℂ) * ((s : ℂ) - 1))) =
      (((-(((n : ℝ) * ((n : ℝ) + 1) ^ (-s) + s * ((n : ℝ) + 1) ^ (-s) - (n : ℝ) ^ (1 - s)) /
        (s * (s - 1)))) : ℝ) : ℂ) := by
    rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      show (n : ℂ) = ((n : ℝ) : ℂ) by rfl,
      show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by push_cast; rfl,
      show (1 - (s : ℂ)) = ((1 - s : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_cpow (by positivity)]
    push_cast; rfl
  rw [integral_gaussMap_mul_cpow_ofReal_eq (by positivity) hle s, hrhs,
    Complex.ofReal_re, Complex.ofReal_re] at hc
  exact hc

/-- Complex Gauss-map Mellin representation of `ζ(s)` (Section 2.2.3, Eq (65)): for every
`s : ℂ` with
`0 < s.re` and `s ≠ 1`, `ζ(s) = s / (s - 1) - s * ∫_0^1 h(x) x^{s - 1} dx`. -/
theorem riemannZeta_eq_sub_mul_mellin_gaussMap {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      s / (s - 1) -
        s * ∫ x in (0 : ℝ)..1, (GenContFract.gaussMap (K := ℝ) x : ℂ) * (x : ℂ) ^ (s - 1) := by
  rw [Complex.riemannZeta_eq_sub_integral_fract hs0 hs1]
  congr 2
  have himg : (fun x : ℝ ↦ x⁻¹) '' Ioo (0 : ℝ) 1 = Ioi (1 : ℝ) := by
    ext t; simp only [mem_image, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩; exact (one_lt_inv₀ hx0).mpr hx1
    · intro ht
      exact ⟨t⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans ht), inv_lt_one_of_one_lt₀ ht⟩, inv_inv t⟩
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
    (fun x hx ↦ (hasDerivAt_inv hx.1.ne').hasDerivWithinAt) (fun _ _ _ _ h ↦ inv_injective h)
    (fun t : ℝ ↦ ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
  rw [himg] at hcov
  rw [hcov, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  rw [abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos hx.1), Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_pow, GenContFract.gaussMap_def, GenContFract.genGaussMap_def, one_div,
    Complex.ofReal_inv, Complex.inv_cpow_eq_ite,
    ite_eq_right (by rw [Complex.arg_ofReal_of_nonneg hx.1.le]; exact Real.pi_ne_zero.symm),
    ← Complex.cpow_neg, neg_neg]
  have hpow : (((x : ℂ) ^ 2)⁻¹) * (x : ℂ) ^ (s + 1) = (x : ℂ) ^ (s - 1) := by
    rw [show ((x : ℂ) ^ 2)⁻¹ = (x : ℂ) ^ (-2 : ℂ) by
        rw [← Complex.cpow_natCast, Nat.cast_ofNat, Complex.cpow_neg],
      ← Complex.cpow_add _ _ hx_ne]
    congr 1; ring
  rw [mul_left_comm, hpow]

/-- Repaired Gauss-map Mellin identity for the Riemann zeta function (Section 2.2.3, Eq (65)): for
real `s > 1`, `Re(ζ(s)) = s / (s - 1) - s * ∫_0^1 h(x) x^{s - 1} dx`. -/
theorem riemannZeta_re_eq_sub_mul_mellin_gaussMap {s : ℝ} (hs : 1 < s) :
    (riemannZeta (s : ℂ)).re =
      s / (s - 1) - s * ∫ x in (0 : ℝ)..1, GenContFract.gaussMap x * x ^ (s - 1) := by
  have hc := congrArg Complex.re
    (riemannZeta_eq_sub_mul_mellin_gaussMap (s := (s : ℂ)) (by simp; linarith)
      (by exact_mod_cast hs.ne'))
  have hcast : (s : ℂ) / ((s : ℂ) - 1) - (s : ℂ) *
      (((∫ x in (0 : ℝ)..1, GenContFract.gaussMap x * x ^ (s - 1)) : ℝ) : ℂ) =
      (((s / (s - 1) -
        s * ∫ x in (0 : ℝ)..1, GenContFract.gaussMap x * x ^ (s - 1)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [integral_gaussMap_mul_cpow_ofReal_eq le_rfl zero_le_one s, hcast, Complex.ofReal_re] at hc
  exact hc

private lemma integrableOn_gaussMap_mul_cpow {s : ℂ} (hs0 : 0 < s.re) :
    IntegrableOn
      (fun y : ℝ ↦ (GenContFract.gaussMap (K := ℝ) y : ℂ) * (y : ℂ) ^ (s - 1)) (Ioc 0 1) := by
  have hdom : IntegrableOn (fun y : ℝ ↦ y ^ (s.re - 1)) (Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  refine hdom.mono'
    ((Complex.continuous_ofReal.measurable.comp measurable_gaussMap).mul
      (Complex.continuous_ofReal.measurable.pow_const _)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (GenContFract.gaussMap_nonneg y),
    Complex.norm_cpow_eq_rpow_re_of_pos hy.1, Complex.sub_re, Complex.one_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hy.1.le _) (GenContFract.gaussMap_lt_one y).le

/-- Piecewise Mellin series for `∫_0^1 h(x) x^{s-1} dx` over `I_{n+1}` (`0 < s.re`, `s ≠ 1`). -/
theorem hasSum_mellin_gaussMap {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    HasSum (fun n : ℕ ↦
      -((((n : ℂ) + 1) * ((n : ℂ) + 2) ^ (-s) + s * ((n : ℂ) + 2) ^ (-s) -
          ((n : ℂ) + 1) ^ (1 - s)) / (s * (s - 1))))
      (∫ x in (0 : ℝ)..1, (GenContFract.gaussMap (K := ℝ) x : ℂ) * (x : ℂ) ^ (s - 1)) := by
  refine (integral_unit_eq_tsum_part (integrableOn_gaussMap_mul_cpow hs0)).congr_fun fun n ↦ ?_
  have hm := mellin_gaussMap_I_n_complex (n := n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    (fun h ↦ by simp [h] at hs0) hs1
  push_cast at hm
  simpa [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring,
    show (n : ℂ) + 1 + 1 = (n : ℂ) + 2 by ring] using hm.symm

/-- Complex series identity for `ζ(s) - s / (s - 1)` from the Gauss-map Mellin decomposition
(Section 2.2.3, Eq (65), `0 < s.re`, `s ≠ 1`). -/
theorem hasSum_riemannZeta_gaussMap {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    HasSum (fun n : ℕ ↦
      (((n : ℂ) + 1) * ((n : ℂ) + 2) ^ (-s) + s * ((n : ℂ) + 2) ^ (-s) -
        ((n : ℂ) + 1) ^ (1 - s)) / (s - 1))
      (riemannZeta s - s / (s - 1)) := by
  have hs0_ne : s ≠ 0 := fun h ↦ by simp [h] at hs0
  have hmul := (hasSum_mellin_gaussMap hs0 hs1).mul_left (-s)
  rw [show -s * ∫ x in (0 : ℝ)..1, (GenContFract.gaussMap (K := ℝ) x : ℂ) * (x : ℂ) ^ (s - 1) =
      riemannZeta s - s / (s - 1) by
    rw [riemannZeta_eq_sub_mul_mellin_gaussMap hs0 hs1]; ring] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  field_simp [hs0_ne, sub_ne_zero.mpr hs1]

/-- Combined Gauss-map series representation of `ζ(s)` (Section 2.2.3, Eq (65)): for every `s : ℂ`
with `0 < s.re` and `s ≠ 1`,
`ζ(s) = s / (s - 1) - s * ∑_{n=0}^∞ -((n+1)(n+2)^{-s} + s(n+2)^{-s} - (n+1)^{1-s}) / (s(s-1))`.
-/
theorem riemannZeta_eq_sub_mul_tsum_gaussMap {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      s / (s - 1) -
        s * ∑' n : ℕ, -((((n : ℂ) + 1) * ((n : ℂ) + 2) ^ (-s) + s * ((n : ℂ) + 2) ^ (-s) -
          ((n : ℂ) + 1) ^ (1 - s)) / (s * (s - 1))) := by
  rw [riemannZeta_eq_sub_mul_mellin_gaussMap hs0 hs1, (hasSum_mellin_gaussMap hs0 hs1).tsum_eq]

/-- Series identity for `Re(ζ(s)) - s / (s - 1)` via the Gauss map
(Section 2.2.3, Eq (65), `1 < s`). -/
theorem hasSum_riemannZeta_re_gaussMap {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ ↦
      (((n : ℝ) + 1) * ((n : ℝ) + 2) ^ (-s) + s * ((n : ℝ) + 2) ^ (-s) -
        ((n : ℝ) + 1) ^ (1 - s)) / (s - 1))
      ((riemannZeta (s : ℂ)).re - s / (s - 1)) := by
  have hs0 : 0 < (s : ℂ).re := by simp; linarith
  have hs1 : (s : ℂ) ≠ 1 := by exact_mod_cast hs.ne'
  have hc := Complex.reCLM.hasSum (hasSum_riemannZeta_gaussMap hs0 hs1)
  rw [Complex.reCLM_apply, Complex.sub_re,
    show (s : ℂ) / ((s : ℂ) - 1) = (((s / (s - 1) : ℝ) : ℂ)) by push_cast; rfl,
    Complex.ofReal_re] at hc
  refine hc.congr_fun fun n ↦ ?_
  rw [Complex.reCLM_apply]
  have hcast :
      ((((n : ℂ) + 1) * ((n : ℂ) + 2) ^ (-(s : ℂ)) + (s : ℂ) * ((n : ℂ) + 2) ^ (-(s : ℂ)) -
          ((n : ℂ) + 1) ^ (1 - (s : ℂ))) / ((s : ℂ) - 1)) =
      (((((n : ℝ) + 1) * ((n : ℝ) + 2) ^ (-s) + s * ((n : ℝ) + 2) ^ (-s) -
        ((n : ℝ) + 1) ^ (1 - s)) / (s - 1) : ℝ) : ℂ) := by
    rw [show ((n : ℂ) + 2) = (((n : ℝ) + 2 : ℝ) : ℂ) by push_cast; rfl,
      show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by push_cast; rfl,
      show (1 - (s : ℂ)) = ((1 - s : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_cpow (by positivity)]
    push_cast; rfl
  rw [hcast, Complex.ofReal_re]

/-- Complex transfer-operator formula for `ζ(s)` (Section 2.2.1): for every `s : ℂ` with
`0 < s.re` and `s ≠ 1`, `ζ(s) = s / (s - 1) - s * ∫_0^1 x * [U_h (y ↦ y^(s - 1))](x) dx`. -/
theorem riemannZeta_eq_sub_mul_integral_gkwOp {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      s / (s - 1) -
        s * ∫ x in (0 : ℝ)..1, (x : ℂ) * gkwOpComplex (fun y : ℝ ↦ (y : ℂ) ^ (s - 1)) x := by
  rw [riemannZeta_eq_sub_mul_mellin_gaussMap hs0 hs1]
  congr 2
  -- For `0 < s.re < 1`, `y ^ (s.re - 1)` is unbounded on `[0, 1]`, so
  -- `setIntegral_comp_genGaussMap_mul` (which assumes bounded `f`) cannot be applied directly
  -- when `s.re < 1`; instead use branchwise change of variables `u = 1 / (n + 1 + x)` on `I_{n+1}`.
  have hint_lhs : IntegrableOn
      (fun y : ℝ ↦ (GenContFract.gaussMap (K := ℝ) y : ℂ) * (y : ℂ) ^ (s - 1)) (Ioc 0 1) :=
    integrableOn_gaussMap_mul_cpow hs0
  have hbranch_int : ∀ n : ℕ,
      (∫ y in (1 / (((n : ℝ) + 1) + 1))..(1 / ((n : ℝ) + 1)),
        (GenContFract.gaussMap (K := ℝ) y : ℂ) * (y : ℂ) ^ (s - 1)) =
      ∫ x in (0 : ℝ)..1,
        (x : ℂ) * ((1 / ((n + 1 : ℝ) + x) : ℝ) : ℂ) ^ (s - 1) / (((n + 1 : ℝ) + x : ℂ) ^ 2) := by
    intro n
    let φ : ℝ → ℝ := fun x ↦ 1 / ((n + 1 : ℝ) + x)
    have hφ_img : φ '' Ioo (0 : ℝ) 1 = Ioo (1 / (((n : ℝ) + 1) + 1)) (1 / ((n : ℝ) + 1)) := by
      ext y; simp only [mem_image, mem_Ioo, φ]
      constructor
      · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
        exact ⟨one_div_lt_one_div_of_lt (by positivity) (by linarith),
          one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
      · rintro ⟨hy1, hy2⟩
        have hy_pos : 0 < y := lt_trans (one_div_pos.mpr (by positivity)) hy1
        rw [div_lt_iff₀ (by positivity)] at hy1
        rw [lt_div_iff₀ (by positivity)] at hy2
        refine ⟨1 / y - ((n : ℝ) + 1), ⟨?_, ?_⟩, ?_⟩
        · exact lt_sub_iff_add_lt.mpr (by rw [zero_add, lt_div_iff₀ hy_pos]; linarith)
        · exact sub_lt_iff_lt_add.mpr (by rw [div_lt_iff₀ hy_pos]; linarith)
        · field_simp [hy_pos.ne']; ring
    have hφ_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt φ (-(((n + 1 : ℝ) + x) ^ 2)⁻¹) (Ioo 0 1) x := fun x hx ↦ by
      have hx0 : 0 < x := hx.1
      have hd := (hasDerivAt_inv (by positivity : (n : ℝ) + 1 + x ≠ 0)).comp x
        ((hasDerivAt_id' x).const_add ((n : ℝ) + 1))
      simpa [φ, Function.comp_def, one_div] using (hd.congr_deriv (by simp)).hasDerivWithinAt
    have hφ_inj : InjOn φ (Ioo (0 : ℝ) 1) := fun x₁ hx₁ x₂ hx₂ h ↦ by
      have := (div_eq_div_iff (by linarith [hx₁.1, Nat.cast_nonneg (α := ℝ) n])
        (by linarith [hx₂.1, Nat.cast_nonneg (α := ℝ) n])).mp h; linarith
    have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      hφ_deriv hφ_inj (fun y : ℝ ↦ (GenContFract.gaussMap (K := ℝ) y : ℂ) * (y : ℂ) ^ (s - 1))
    rw [hφ_img] at hcov
    have hle : 1 / (((n : ℝ) + 1) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo, hcov,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    dsimp only [φ]
    have hgm_φ : GenContFract.gaussMap (1 / ((n + 1 : ℝ) + x)) = x := by
      have hx0 : 0 < x := hx.1
      have hmem_φ : 1 / ((n + 1 : ℝ) + x) ∈
          Ioo (1 / ((((n + 1 : ℕ) : ℤ) : ℝ) + 1)) (1 / (((n + 1 : ℕ) : ℤ) : ℝ)) := by
        push_cast
        exact ⟨one_div_lt_one_div_of_lt (by positivity) (by linarith [hx.2]),
          one_div_lt_one_div_of_lt (by positivity) (by linarith [hx.1])⟩
      have hg := (GenContFract.genGaussMap_eq_on_Ioo (K := ℝ) zero_lt_one
        (k := ((n + 1 : ℕ) : ℤ)) (by omega) hmem_φ).2
      rw [GenContFract.gaussMap_def, hg, one_div_one_div]; push_cast; ring
    have hx0 : 0 < x := hx.1
    rw [hgm_φ, abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos (by positivity : 0 < (n + 1 : ℝ) + x)),
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]; push_cast; ring
  have hsum_lhs := (integral_unit_eq_tsum_part hint_lhs).congr_fun fun n ↦ (hbranch_int n).symm
  have hbound : ∀ n : ℕ, ∀ x ∈ Ioc (0 : ℝ) 1,
      ‖(x : ℂ) * ((1 / ((n + 1 : ℝ) + x) : ℝ) : ℂ) ^ (s - 1) / (((n + 1 : ℝ) + x : ℂ) ^ 2)‖ ≤
        ((n + 1 : ℝ)) ^ (-(s.re + 1)) := fun n x hx ↦ by
    have hden_pos : 0 < (n + 1 : ℝ) + x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1,
      Complex.norm_cpow_eq_rpow_re_of_pos (one_div_pos.mpr hden_pos),
      show (((n + 1 : ℝ) + x : ℂ)) = (((n + 1 : ℝ) + x : ℝ) : ℂ) by push_cast; rfl,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_pos, Complex.sub_re,
      Complex.one_re, one_div, Real.inv_rpow hden_pos.le, ← Real.rpow_neg hden_pos.le]
    calc x * ((n + 1 : ℝ) + x) ^ (-(s.re - 1)) / ((n + 1 : ℝ) + x) ^ 2
        ≤ 1 * ((n + 1 : ℝ) + x) ^ (-(s.re - 1)) / ((n + 1 : ℝ) + x) ^ 2 := by gcongr; exact hx.2
      _ = ((n + 1 : ℝ) + x) ^ (-(s.re + 1)) := by
          rw [one_mul, ← Real.rpow_natCast _ 2, ← Real.rpow_sub hden_pos]; congr 1; push_cast; ring
      _ ≤ (n + 1 : ℝ) ^ (-(s.re + 1)) := by
          rw [Real.rpow_neg hden_pos.le, Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
            (Real.rpow_le_rpow (by positivity) (by linarith [hx.1]) (by linarith))
  have hsum_bound : Summable fun n : ℕ ↦ ((n + 1 : ℝ)) ^ (-(s.re + 1)) := by
    have h0 := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < s.re + 1))
    refine h0.congr fun n ↦ ?_
    push_cast; rw [Real.rpow_neg (by positivity), one_div]
  have hint_term : ∀ n : ℕ, IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) * ((1 / ((n + 1 : ℝ) + x) : ℝ) : ℂ) ^ (s - 1) /
        (((n + 1 : ℝ) + x : ℂ) ^ 2)) (Ioc 0 1) := fun n ↦ by
    refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioc_subset_Icc_self
    refine ((Complex.continuous_ofReal.continuousOn.mul ?_).div ?_ fun x hx ↦ ?_)
    · refine ContinuousOn.cpow_const ?_ fun x hx ↦ Or.inl ?_
      · exact Complex.continuous_ofReal.continuousOn.comp
          (continuousOn_const.div (continuousOn_const.add continuousOn_id)
            fun x hx ↦ by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]) (mapsTo_image _ _)
      · exact one_div_pos.mpr (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n])
    · fun_prop
    · exact pow_ne_zero 2 (by
        have : (((n + 1 : ℝ) + x : ℂ)) = (((n + 1 : ℝ) + x : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.ofReal_ne_zero]; linarith [hx.1, Nat.cast_nonneg (α := ℝ) n])
  have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (F := fun (n : ℕ) (x : ℝ) ↦ (x : ℂ) * ((1 / ((n + 1 : ℝ) + x) : ℝ) : ℂ) ^ (s - 1) /
      (((n + 1 : ℝ) + x : ℂ) ^ 2))
    (μ := volume.restrict (Ioc (0 : ℝ) 1)) hint_term ?_
  · have hpt : EqOn (fun x : ℝ ↦ ∑' n : ℕ,
        (x : ℂ) * ((1 / ((n + 1 : ℝ) + x) : ℝ) : ℂ) ^ (s - 1) / (((n + 1 : ℝ) + x : ℂ) ^ 2))
        (fun x : ℝ ↦ (x : ℂ) * gkwOpComplex (fun y : ℝ ↦ (y : ℂ) ^ (s - 1)) x) (Ioc 0 1) :=
      fun x _ ↦ by
        dsimp only [gkwOpComplex_def]; rw [← tsum_mul_left]
        exact tsum_congr fun _ ↦ mul_div_assoc _ _ _
    rw [show (∫ x in (0 : ℝ)..1, (x : ℂ) * gkwOpComplex (fun y : ℝ ↦ (y : ℂ) ^ (s - 1)) x) =
        ∫ x in Ioc (0 : ℝ) 1, ∑' n : ℕ, (x : ℂ) * ((1 / ((n + 1 : ℝ) + x) : ℝ) : ℂ) ^ (s - 1) /
          (((n + 1 : ℝ) + x : ℂ) ^ 2) by
      rw [intervalIntegral.integral_of_le zero_le_one,
        setIntegral_congr_fun measurableSet_Ioc hpt.symm]]
    refine hsum_lhs.unique (hswap.congr_fun fun n ↦ ?_)
    rw [intervalIntegral.integral_of_le zero_le_one]
  · refine hsum_bound.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    calc ∫ x in Ioc (0 : ℝ) 1,
          ‖(x : ℂ) * ((1 / ((n + 1 : ℝ) + x) : ℝ) : ℂ) ^ (s - 1) / (((n + 1 : ℝ) + x : ℂ) ^ 2)‖
        ≤ ∫ _ in Ioc (0 : ℝ) 1, ((n + 1 : ℝ)) ^ (-(s.re + 1)) :=
          setIntegral_mono_on (hint_term n).norm (integrableOn_const (by simp)) measurableSet_Ioc
            (hbound n)
      _ = ((n + 1 : ℝ)) ^ (-(s.re + 1)) := by simp

/-- Transfer-operator formula for the Riemann zeta function (Section 2.2.1): for real `s > 1`,
`Re(ζ(s)) = s / (s - 1) - s * ∫_0^1 x * [U_h (y ↦ y^(s - 1))](x) dx`. -/
theorem riemannZeta_re_eq_sub_mul_integral_gkwOp {s : ℝ} (hs : 1 < s) :
    (riemannZeta (s : ℂ)).re =
      s / (s - 1) - s * ∫ x in (0 : ℝ)..1, x * gkwOp (fun y : ℝ ↦ y ^ (s - 1)) x := by
  rw [riemannZeta_re_eq_sub_mul_mellin_gaussMap hs]
  congr 2
  have hdual := GenContFract.setIntegral_comp_genGaussMap_mul (N := 1) le_rfl
    (f := fun y : ℝ ↦ y ^ (s - 1)) (g := id) (Mf := 1) (Mg := 1)
    ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith : 0 ≤ s - 1)).aestronglyMeasurable
      measurableSet_Icc)
    (fun y hy ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg hy.1 _)]
      exact Real.rpow_le_one hy.1 hy.2 (by linarith))
    measurable_id (fun x hx ↦ by rw [id_eq, abs_of_nonneg hx.1]; exact hx.2)
  rw [show (∫ y in (0 : ℝ)..1, GenContFract.gaussMap y * y ^ (s - 1)) =
      ∫ y in Icc (0 : ℝ) 1, id (GenContFract.genGaussMap (1 : ℝ) y) * y ^ (s - 1) by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    congr 1; ext y; simp [GenContFract.gaussMap_def],
    show (∫ x in (0 : ℝ)..1, x * gkwOp (fun y : ℝ ↦ y ^ (s - 1)) x) =
      ∫ x in Icc (0 : ℝ) 1,
        id x * GenContFract.genGaussTransferOp 1 (fun y : ℝ ↦ y ^ (s - 1)) x by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    congr 1; ext x; rw [id_eq, gkwOp_eq_gaussTransferOp, GenContFract.gaussTransferOp_def]]
  simpa using hdual

/-- Counterexample to the missing `s` numerator in Section 2.2.3, Eq (65): at `s = 2`,
`Re(ζ(2)) ≠ 1 / (2 - 1) - 2 * ∫_0^1 h(x) x^(2 - 1) dx`. -/
theorem gaussmap_one_div_sub_one_counterexample :
    (riemannZeta (2 : ℂ)).re ≠
      1 / ((2 : ℝ) - 1) - 2 * ∫ x in (0 : ℝ)..1, GenContFract.gaussMap x * x ^ ((2 : ℝ) - 1) := by
  have htrue := riemannZeta_re_eq_sub_mul_mellin_gaussMap (s := 2) (by norm_num)
  norm_num at htrue ⊢; linarith

/-- Counterexample to the convergence domain claimed in Section 2.2.3, Eq (65): at
`s = -1 / 2` (not a negative integer, `0`, or `1`), the Gauss-map zeta series diverges. -/
theorem not_summable_gaussMap_zeta_neg_half :
    (∀ k : ℕ, (-1 / 2 : ℝ) ≠ -(k : ℝ)) ∧ (-1 / 2 : ℝ) ≠ 1 ∧
      ¬ Summable (fun n : ℕ ↦
        -((((n : ℝ) + 1) * ((n : ℝ) + 2) ^ (-(-1 / 2 : ℝ)) +
            (-1 / 2 : ℝ) * ((n : ℝ) + 2) ^ (-(-1 / 2 : ℝ)) -
            ((n : ℝ) + 1) ^ (1 - (-1 / 2 : ℝ))) /
          ((-1 / 2 : ℝ) * ((-1 / 2 : ℝ) - 1)))) := by
  refine ⟨fun k hk ↦ ?_, by norm_num, fun hsum ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk1
    · norm_num at hk
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
  · have hge : ∀ n : ℕ, 1 / (6 * ((n : ℝ) + 2)) ≤
        -((((n : ℝ) + 1) * ((n : ℝ) + 2) ^ (-(-1 / 2 : ℝ)) +
            (-1 / 2 : ℝ) * ((n : ℝ) + 2) ^ (-(-1 / 2 : ℝ)) -
            ((n : ℝ) + 1) ^ (1 - (-1 / 2 : ℝ))) /
          ((-1 / 2 : ℝ) * ((-1 / 2 : ℝ) - 1))) := fun n ↦ by
      have ha_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hb_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [show -(-1 / 2 : ℝ) = 1 / 2 by norm_num,
        show (1 : ℝ) - (-1 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha_pos, Real.rpow_one]
      simp_rw [← Real.sqrt_eq_rpow]
      set u := Real.sqrt ((n : ℝ) + 1)
      set v := Real.sqrt ((n : ℝ) + 2)
      have hu2 : u ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt ha_pos.le
      have hv2 : v ^ 2 = (n : ℝ) + 2 := Real.sq_sqrt hb_pos.le
      have hvu : (v - u) * (v + u) = 1 := by nlinarith [hu2, hv2]
      have hid : ((n : ℝ) + 1) * v + (-1 / 2 : ℝ) * v - ((n : ℝ) + 1) * u =
          -(v + 2 * u) / (2 * (v + u) ^ 2) := by
        field_simp [show v + u ≠ 0 by positivity]
        calc (v * (((n : ℝ) + 1) * 2 + -1) - ((n : ℝ) + 1) * 2 * u) * (v + u) ^ 2
            = 2 * u ^ 2 * ((v - u) * (v + u)) * (v + u) - v * (v + u) ^ 2 := by rw [hu2]; ring
          _ = 2 * u ^ 2 * 1 * (v + u) - v * (v + u) ^ 2 := by rw [hvu]
          _ = -(((v - u) * (v + u)) * (v + 2 * u)) := by ring
          _ = -(v + 2 * u) := by rw [hvu, one_mul]
      rw [hid, show (-1 / 2 : ℝ) * ((-1 / 2 : ℝ) - 1) = 3 / 4 by norm_num,
        show -(-(v + 2 * u) / (2 * (v + u) ^ 2) / (3 / 4 : ℝ)) =
          2 * (v + 2 * u) / (3 * (v + u) ^ 2) by
            field_simp [show v + u ≠ 0 by positivity]; ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hvu_sq : (v + u) ^ 2 ≤ 4 * ((n : ℝ) + 2) := by
        nlinarith [hv2, Real.sqrt_le_sqrt (by linarith : (n : ℝ) + 1 ≤ (n : ℝ) + 2)]
      have hlin : 1 ≤ v + 2 * u := by
        have hv1 : 1 ≤ v := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith [Real.sqrt_nonneg ((n : ℝ) + 1)]
      nlinarith [hlin, hvu_sq, hb_pos]
    refine Real.not_summable_natCast_inv ((summable_nat_add_iff 2).mp ?_)
    refine ((hsum.of_nonneg_of_le (fun _ ↦ by positivity) hge).mul_left 6).congr fun n ↦ ?_
    push_cast; field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]

/-- Improper Mellin integral of `h(x)` over `(1, ∞)`: for `s < 1`,
`∫_1^∞ h(x) x^{s - 1} dx = -1 / (s - 1)`. -/
theorem integral_Ioi_gaussMap_mul_rpow {s : ℝ} (hs : s < 1) :
    ∫ x in Ioi (1 : ℝ), GenContFract.gaussMap x * x ^ (s - 1) = -1 / (s - 1) := by
  have hcongr : EqOn (fun x : ℝ ↦ GenContFract.gaussMap x * x ^ (s - 1))
      (fun x : ℝ ↦ x ^ (s - 2)) (Ioi 1) := fun x hx ↦ by
    dsimp only
    have hxpos : 0 < x := lt_trans zero_lt_one hx
    rw [gaussMap_of_gt_one hx, one_div, ← Real.rpow_neg_one, ← Real.rpow_add hxpos]
    congr 1; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_Ioi_rpow_of_lt (by linarith : s - 2 < -1) zero_lt_one, Real.one_rpow,
    show s - 2 + 1 = s - 1 by ring]

/-- Punctured-neighborhood Euler–Mascheroni limit `lim_{s → 1} (ζ(s) - 1 / (s - 1)) = γ`
(Section 2.2.1). -/
theorem tendsto_riemannZeta_sub_one_div_one :
    Tendsto (fun s : ℂ ↦ riemannZeta s - 1 / (s - 1))
      (𝓝[≠] 1) (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
  tendsto_riemannZeta_sub_one_div

/-- Gauss-map improper-integral form of the Euler–Mascheroni limit (Section 2.2.1):
`lim_{s → 1⁻} (Re(ζ(s)) + ∫_1^∞ h(x) x^{s - 1} dx) = γ`. -/
theorem tendsto_riemannZeta_add_integral_Ioi_gaussMap :
    Tendsto (fun s : ℝ ↦
        (riemannZeta (s : ℂ)).re + ∫ x in Ioi (1 : ℝ), GenContFract.gaussMap x * x ^ (s - 1))
      (𝓝[<] 1) (𝓝 Real.eulerMascheroniConstant) := by
  have hmap : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s hs ↦ Complex.ofReal_ne_one.mpr hs.out.ne⟩
  have hre := (Complex.continuous_re.tendsto _).comp (tendsto_riemannZeta_sub_one_div.comp hmap)
  rw [Function.comp_def, Complex.ofReal_re] at hre
  refine hre.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  dsimp only [Function.comp_apply]
  rw [integral_Ioi_gaussMap_mul_rpow hs,
    show 1 / ((s : ℂ) - 1) = (((1 / (s - 1) : ℝ) : ℂ)) by push_cast; rfl,
    Complex.sub_re, Complex.ofReal_re, neg_div, sub_eq_add_neg]

/-- Residue limit `(s - 1) * ∫_1^∞ h(x) x^{s - 1} dx → -1` as `s → 1⁻` (Section 2.2.3). -/
theorem tendsto_sub_one_mul_integral_Ioi_gaussMap :
    Tendsto (fun s : ℝ ↦ (s - 1) * ∫ x in Ioi (1 : ℝ), GenContFract.gaussMap x * x ^ (s - 1))
      (𝓝[<] 1) (𝓝 (-1)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [integral_Ioi_gaussMap_mul_rpow hs, mul_div_cancel₀ _ (sub_ne_zero.mpr hs.out.ne)]

/-- Counterexample to the combined Euler–Mascheroni display in Section 2.2.1, Eq (45), which
omits `s` in `1 / (s - 1)` while retaining `+ ∫_1^∞ h(x) x^{s-1} dx = -1 / (s - 1)` from the
signed integral term,
cancelling the pole to `(Re(ζ(s)) - 1) - 1 / (s - 1) → γ - 1`: at `s = 1 / 2`, the literal LHS
differs from `Re(ζ(1/2)) - 1 / (1/2 - 1)` by `-1 ≠ 0`. -/
theorem eulerMascheroni_combined_integral_typo_ne :
    1 / ((1 / 2 : ℝ) - 1) -
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, GenContFract.gaussMap x * x ^ ((1 / 2 : ℝ) - 1)) +
        (∫ x in Ioi (1 : ℝ), GenContFract.gaussMap x * x ^ ((1 / 2 : ℝ) - 1)) ≠
      (riemannZeta (1 / 2 : ℂ)).re - 1 / ((1 / 2 : ℝ) - 1) := by
  have hz := congrArg Complex.re
    (riemannZeta_eq_sub_mul_mellin_gaussMap (s := (1 / 2 : ℂ)) (by norm_num) (by norm_num))
  have hint := integral_gaussMap_mul_cpow_ofReal_eq le_rfl zero_le_one (1 / 2)
  push_cast at hint
  have hcast : (1 / 2 : ℂ) / ((1 / 2 : ℂ) - 1) - (1 / 2 : ℂ) *
      (((∫ x in (0 : ℝ)..1, GenContFract.gaussMap x * x ^ ((1 / 2 : ℝ) - 1)) : ℝ) : ℂ) =
      (((1 / 2 : ℝ) / ((1 / 2 : ℝ) - 1) - (1 / 2 : ℝ) *
        ∫ x in (0 : ℝ)..1, GenContFract.gaussMap x * x ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ) := by
    push_cast; norm_num
  rw [hint, hcast, Complex.ofReal_re] at hz
  rw [integral_Ioi_gaussMap_mul_rpow (by norm_num : (1 / 2 : ℝ) < 1), hz]
  norm_num

/-- Series identity for the residue `-1` of `∫_1^∞ h(x) x^{s - 1} dx` at `s = 1`:
`∑_{k=0}^∞ -(1 / ((k + 2) - 1)) / (k + 2) = -1`. -/
theorem hasSum_neg_one_div_sub_one_div :
    HasSum (fun k : ℕ ↦ -(1 / (((k : ℝ) + 2) - 1)) / ((k : ℝ) + 2)) (-1) := by
  refine hasSum_oblong_inv.neg.congr_fun fun k ↦ ?_
  rw [show ((k : ℝ) + 2) - 1 = (k : ℝ) + 1 by ring]
  field_simp [show (k : ℝ) + 1 ≠ 0 by positivity, show (k : ℝ) + 2 ≠ 0 by positivity]

end Papers.arxiv_1207_1126

end
