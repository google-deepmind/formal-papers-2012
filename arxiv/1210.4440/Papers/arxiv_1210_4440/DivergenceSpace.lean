module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava, Artur Sahakian, "On the
   convergence of multiple Fourier series of functions of bounded partial generalized
   variation", arXiv:1210.4440v1, https://arxiv.org/abs/1210.4440v1. Original paper copyright (c)
   2012 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_1210_4440.Defs
public import Papers.arxiv_1210_4440.FourierDivergence

/-!
# The Banach Space $C(T^d) \cap PBV_\Lambda$ and Partial-Sum Functionals

This module constructs the Banach space `PBVContSpace d Λ` ($C(T^d) \cap PBV_\Lambda$) equipped
with the norm $\|f\|_{PBV_\Lambda} = \|f\|_C + PV_\Lambda(f)$ (`main.tex`, lines 576–581),
verifies its `NormedAddCommGroup`, `NormedSpace ℝ`, and `CompleteSpace` structures, and defines
the continuous linear functional `partialSumAtZeroCLM` evaluating $S_{N,\ldots,N}(f; 0)$.
-/

public section
noncomputable section

namespace Papers.arxiv_1210_4440

open Set Filter Topology BigOperators Finset MeasureTheory LambdaVariation MultipleFourier
open scoped ENNReal

/-! ### Periodicity Reduction `toTorus` -/

theorem toTorusCoord_mem_Ico (u : ℝ) :
    toTorusCoord u ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [toTorusCoord_def, Set.mem_Ico]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hlo : (Int.floor (u / (2 * Real.pi)) : ℝ) ≤ u / (2 * Real.pi) :=
    Int.floor_le (u / (2 * Real.pi))
  have hhi : u / (2 * Real.pi) < (Int.floor (u / (2 * Real.pi)) : ℝ) + 1 :=
    Int.lt_floor_add_one (u / (2 * Real.pi))
  rw [le_div_iff₀ hpi] at hlo
  rw [div_lt_iff₀ hpi] at hhi
  constructor <;> linarith

private theorem toTorus_mem_torusCube {d : ℕ} (x : Fin d → ℝ) :
    toTorus x ∈ torusCube d := by
  rw [mem_torusCube_iff]
  intro s
  rw [toTorus_def]
  have h := toTorusCoord_mem_Ico (x s)
  exact ⟨h.1, h.2.le⟩

private theorem isCoordPeriodic_shift_nat {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : IsCoordPeriodic f) (i : Fin d) (x : Fin d → ℝ) (n : ℕ) :
    f (Function.update x i (x i + 2 * Real.pi * (n : ℝ))) = f x := by
  change LambdaVariation.IsCoordPeriodic f at hf
  rw [LambdaVariation.isCoordPeriodic_def] at hf
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : x i + 2 * Real.pi * ((n + 1 : ℕ) : ℝ) =
        (x i + 2 * Real.pi * (n : ℝ)) + 2 * Real.pi := by
      push_cast; ring
    rw [hstep]
    have hup : Function.update x i ((x i + 2 * Real.pi * (n : ℝ)) + 2 * Real.pi) =
        Function.update (Function.update x i (x i + 2 * Real.pi * (n : ℝ))) i
          (Function.update x i (x i + 2 * Real.pi * (n : ℝ)) i + 2 * Real.pi) := by
      rw [Function.update_self, Function.update_idem]
    rw [hup, hf i, ih]

private theorem isCoordPeriodic_shift_int {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : IsCoordPeriodic f) (i : Fin d) (x : Fin d → ℝ) (k : ℤ) :
    f (Function.update x i (x i + 2 * Real.pi * (k : ℝ))) = f x := by
  rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk
    exact isCoordPeriodic_shift_nat hf i x k
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨k.natAbs, by omega⟩
    subst hm
    let y : Fin d → ℝ := Function.update x i (x i - 2 * Real.pi * (m : ℝ))
    have h1 : f (Function.update y i (y i + 2 * Real.pi * (m : ℝ))) = f y :=
      isCoordPeriodic_shift_nat hf i y m
    have hy : Function.update y i (y i + 2 * Real.pi * (m : ℝ)) = x := by
      ext s
      by_cases hsi : s = i
      · subst hsi; simp [y]
      · simp [y, Function.update_of_ne hsi]
    have h2 : Function.update x i (x i + 2 * Real.pi * (-(m : ℤ) : ℝ)) = y := by
      ext s
      by_cases hsi : s = i
      · subst hsi; simp [y, sub_eq_add_neg, mul_neg]
      · simp [y, Function.update_of_ne hsi]
    push_cast at h2
    rw [Int.cast_neg, Int.cast_natCast, h2, ← h1, hy]

theorem isCoordPeriodic_eq_toTorus {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : IsCoordPeriodic f) (x : Fin d → ℝ) :
    f (toTorus x) = f x := by
  let mix : ℕ → (Fin d → ℝ) := fun n s ↦ if s.val < n then toTorus x s else x s
  have hmix : ∀ n : ℕ, n ≤ d → f (mix n) = f x := by
    intro n
    induction n with
    | zero =>
      intro _
      have h0 : mix 0 = x := by ext s; simp [mix]
      rw [h0]
    | succ n ih =>
      intro hn
      have hnd : n < d := Nat.lt_of_succ_le hn
      let i : Fin d := ⟨n, hnd⟩
      have hmix_eq : mix (n + 1) = Function.update (mix n) i
          (mix n i + 2 * Real.pi * (-(Int.floor (x i / (2 * Real.pi))) : ℤ)) := by
        ext s
        by_cases hsi : s = i
        · subst hsi
          have hlt : ¬ i.val < n := Nat.lt_irrefl n
          have hlt' : i.val < n + 1 := Nat.lt_succ_self n
          simp only [mix, hlt, hlt', ↓reduceIte, Function.update_self]
          rw [toTorus_def]
          dsimp only
          rw [toTorusCoord_def]
          push_cast
          ring
        · have hne : s.val ≠ n := fun h ↦ hsi (Fin.ext h)
          have hlt_iff : s.val < n + 1 ↔ s.val < n := by omega
          simp only [mix, hlt_iff, Function.update_of_ne hsi]
      rw [hmix_eq, isCoordPeriodic_shift_int hf i (mix n), ih hnd.le]
  have hd : mix d = toTorus x := by
    ext s
    simp [mix, s.isLt]
  rw [← hd]
  exact hmix d le_rfl

/-! ### Algebraic and Norm Properties of `supNormTorus` and `partialVariationIso` -/

private theorem isCompact_torusCube (d : ℕ) : IsCompact (torusCube d) := by
  change IsCompact (LambdaVariation.torusCube d)
  rw [torusCube_def, torusInterval_def]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private theorem supNormTorus_nonneg {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    0 ≤ MultipleFourier.supNormTorus f := by
  rw [MultipleFourier.supNormTorus_def]
  refine Real.sSup_nonneg ?_
  rintro y ⟨x, _, rfl⟩
  exact abs_nonneg _

private theorem bddAbove_abs_image_torusCube {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) :
    BddAbove ((fun x ↦ |f x|) '' torusCube d) :=
  ((isCompact_torusCube d).image (continuous_abs.comp hf)).bddAbove

private theorem abs_le_supNormTorus {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) {x : Fin d → ℝ} (hx : x ∈ torusCube d) :
    |f x| ≤ MultipleFourier.supNormTorus f := by
  rw [MultipleFourier.supNormTorus_def]
  exact le_csSup (bddAbove_abs_image_torusCube hf) ⟨x, hx, rfl⟩

theorem abs_le_supNormTorus_of_periodic {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : IsContinuousPeriodic f) (x : Fin d → ℝ) :
    |f x| ≤ MultipleFourier.supNormTorus f := by
  change MultipleFourier.IsContinuousPeriodic f at hf
  rw [MultipleFourier.isContinuousPeriodic_def] at hf
  rw [← isCoordPeriodic_eq_toTorus hf.2 x]
  exact abs_le_supNormTorus hf.1 (toTorus_mem_torusCube x)

private theorem supNormTorus_add_le {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    MultipleFourier.supNormTorus (f + g) ≤
      MultipleFourier.supNormTorus f + MultipleFourier.supNormTorus g := by
  rw [MultipleFourier.supNormTorus_def]
  refine csSup_le ?_ ?_
  · exact ⟨|f 0 + g 0|, 0, zero_mem_torusCube d, rfl⟩
  · rintro y ⟨x, hx, rfl⟩
    calc
      |(f + g) x| = |f x + g x| := rfl
      _ ≤ |f x| + |g x| := abs_add_le _ _
      _ ≤ MultipleFourier.supNormTorus f + MultipleFourier.supNormTorus g :=
        add_le_add (abs_le_supNormTorus hf hx) (abs_le_supNormTorus hg hx)

private theorem supNormTorus_smul {d : ℕ} (c : ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) :
    MultipleFourier.supNormTorus (c • f) = |c| * MultipleFourier.supNormTorus f := by
  refine le_antisymm ?_ ?_
  · rw [MultipleFourier.supNormTorus_def]
    refine csSup_le ⟨|(c • f) 0|, 0, zero_mem_torusCube d, rfl⟩ ?_
    rintro y ⟨x, hx, rfl⟩
    calc
      |(c • f) x| = |c * f x| := rfl
      _ = |c| * |f x| := abs_mul _ _
      _ ≤ |c| * MultipleFourier.supNormTorus f :=
        mul_le_mul_of_nonneg_left (abs_le_supNormTorus hf hx) (abs_nonneg c)
  · by_cases hc : c = 0
    · subst hc
      simp [supNormTorus_nonneg]
    · have hcpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hcpos]
      rw [MultipleFourier.supNormTorus_def]
      refine csSup_le ⟨|f 0|, 0, zero_mem_torusCube d, rfl⟩ ?_
      rintro y ⟨x, hx, rfl⟩
      rw [le_div_iff₀' hcpos, ← abs_mul]
      exact abs_le_supNormTorus (continuous_const.mul hf) hx

private theorem mixedDiff_add {d : ℕ} (f g : (Fin d → ℝ) → ℝ) (α : Finset (Fin d))
    (a b x : Fin d → ℝ) :
    LambdaVariation.mixedDiff (f + g) α a b x =
      LambdaVariation.mixedDiff f α a b x + LambdaVariation.mixedDiff g α a b x := by
  simp only [mixedDiff_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem mixedDiff_smul {d : ℕ} (c : ℝ) (f : (Fin d → ℝ) → ℝ) (α : Finset (Fin d))
    (a b x : Fin d → ℝ) :
    LambdaVariation.mixedDiff (c • f) α a b x = c * LambdaVariation.mixedDiff f α a b x := by
  simp only [mixedDiff_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  ring

private theorem mixedDiff_zero {d : ℕ} (α : Finset (Fin d)) (a b x : Fin d → ℝ) :
    LambdaVariation.mixedDiff (0 : (Fin d → ℝ) → ℝ) α a b x = 0 := by
  simp [mixedDiff_def]

private theorem partialVariationIso_zero (d : ℕ) (Λ : ℕ → ℝ) :
    LambdaVariation.partialVariationIso d Λ (0 : (Fin d → ℝ) → ℝ) = 0 := by
  rw [LambdaVariation.partialVariationIso_def, partialVariation_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [indexSetVariation_def]
  refine le_antisymm ?_ bot_le
  refine iSup₂_le fun x _ ↦ ?_
  rw [sliceVariation_def]
  refine iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun _ ↦ ?_
  rw [variationFiniteSum_def]
  exact le_of_eq (Finset.sum_eq_zero fun g _ ↦ by simp [mixedDiff_zero])

private theorem indexSetVariation_add_le {d : ℕ} (Λ : Fin d → ℕ → ℝ) (α : Finset (Fin d))
    (f g : (Fin d → ℝ) → ℝ) :
    LambdaVariation.indexSetVariation Λ α (f + g) ≤
      LambdaVariation.indexSetVariation Λ α f + LambdaVariation.indexSetVariation Λ α g := by
  rw [LambdaVariation.indexSetVariation_def]
  refine iSup₂_le fun x hx ↦ ?_
  rw [sliceVariation_def]
  refine iSup_le fun m ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦ ?_
  rw [variationFiniteSum_def]
  have hterm :
      ∑ r ∈ boxIndexFinset α m,
        ENNReal.ofReal
          (|LambdaVariation.mixedDiff (f + g) α (selectEndpoint a r) (selectEndpoint b r) x| /
            ∏ j ∈ α, |Λ j (r j + 1)|) ≤
      variationFiniteSum Λ α f m a b x + variationFiniteSum Λ α g m a b x := by
    change _ ≤ LambdaVariation.variationFiniteSum Λ α f m a b x +
      LambdaVariation.variationFiniteSum Λ α g m a b x
    rw [LambdaVariation.variationFiniteSum_def, LambdaVariation.variationFiniteSum_def,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [mixedDiff_add]
    have hden : 0 ≤ ∏ j ∈ α, |Λ j (r j + 1)| := Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
    have hle :
        |LambdaVariation.mixedDiff f α (selectEndpoint a r) (selectEndpoint b r) x +
            LambdaVariation.mixedDiff g α (selectEndpoint a r) (selectEndpoint b r) x| /
          (∏ j ∈ α, |Λ j (r j + 1)|) ≤
        |LambdaVariation.mixedDiff f α (selectEndpoint a r) (selectEndpoint b r) x| /
            (∏ j ∈ α, |Λ j (r j + 1)|) +
          |LambdaVariation.mixedDiff g α (selectEndpoint a r) (selectEndpoint b r) x| /
            (∏ j ∈ α, |Λ j (r j + 1)|) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) hden
    exact (ENNReal.ofReal_le_ofReal hle).trans ENNReal.ofReal_add_le
  exact hterm.trans (add_le_add
    (variationFiniteSum_le_indexSetVariation Λ α f hab hx)
    (variationFiniteSum_le_indexSetVariation Λ α g hab hx))

private theorem partialVariationIso_add_le {d : ℕ} (Λ : ℕ → ℝ) (f g : (Fin d → ℝ) → ℝ) :
    LambdaVariation.partialVariationIso d Λ (f + g) ≤
      LambdaVariation.partialVariationIso d Λ f + LambdaVariation.partialVariationIso d Λ g := by
  rw [LambdaVariation.partialVariationIso_def, LambdaVariation.partialVariationIso_def,
    LambdaVariation.partialVariationIso_def, partialVariation_def, partialVariation_def,
    partialVariation_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ indexSetVariation_add_le (fun _ ↦ Λ) {i} f g

private theorem indexSetVariation_smul {d : ℕ} (Λ : Fin d → ℕ → ℝ) (α : Finset (Fin d))
    (c : ℝ) (f : (Fin d → ℝ) → ℝ) :
    LambdaVariation.indexSetVariation Λ α (c • f) =
      ENNReal.ofReal |c| * LambdaVariation.indexSetVariation Λ α f := by
  rw [LambdaVariation.indexSetVariation_def, LambdaVariation.indexSetVariation_def,
    ENNReal.mul_iSup]
  refine iSup_congr fun x ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  rw [sliceVariation_def, sliceVariation_def, ENNReal.mul_iSup]
  refine iSup_congr fun m ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun a ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun b ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  rw [variationFiniteSum_def, variationFiniteSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mixedDiff_smul, abs_mul, mul_div_assoc, ENNReal.ofReal_mul (abs_nonneg c)]

private theorem partialVariationIso_smul {d : ℕ} (Λ : ℕ → ℝ) (c : ℝ) (f : (Fin d → ℝ) → ℝ) :
    LambdaVariation.partialVariationIso d Λ (c • f) =
      ENNReal.ofReal |c| * LambdaVariation.partialVariationIso d Λ f := by
  rw [LambdaVariation.partialVariationIso_def, LambdaVariation.partialVariationIso_def,
    partialVariation_def, partialVariation_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ indexSetVariation_smul (fun _ ↦ Λ) {i} c f

private theorem isContinuousPeriodic_zero {d : ℕ} :
    IsContinuousPeriodic (0 : (Fin d → ℝ) → ℝ) := by
  change MultipleFourier.IsContinuousPeriodic (0 : (Fin d → ℝ) → ℝ)
  rw [MultipleFourier.isContinuousPeriodic_def, LambdaVariation.isCoordPeriodic_def]
  exact ⟨continuous_zero, fun _ _ ↦ rfl⟩

private theorem isContinuousPeriodic_add {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : IsContinuousPeriodic f) (hg : IsContinuousPeriodic g) :
    IsContinuousPeriodic (f + g) := by
  change MultipleFourier.IsContinuousPeriodic f at hf
  change MultipleFourier.IsContinuousPeriodic g at hg
  change MultipleFourier.IsContinuousPeriodic (f + g)
  rw [MultipleFourier.isContinuousPeriodic_def, LambdaVariation.isCoordPeriodic_def] at hf hg ⊢
  refine ⟨hf.1.add hg.1, fun i x ↦ ?_⟩
  simp only [Pi.add_apply, hf.2 i x, hg.2 i x]

private theorem isContinuousPeriodic_smul {d : ℕ} (c : ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : IsContinuousPeriodic f) :
    IsContinuousPeriodic (c • f) := by
  change MultipleFourier.IsContinuousPeriodic f at hf
  change MultipleFourier.IsContinuousPeriodic (c • f)
  rw [MultipleFourier.isContinuousPeriodic_def, LambdaVariation.isCoordPeriodic_def] at hf ⊢
  refine ⟨continuous_const.mul hf.1, fun i x ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hf.2 i x]

private theorem mem_pbvLambda_zero {d : ℕ} {Λ : ℕ → ℝ} :
    (0 : (Fin d → ℝ) → ℝ) ∈ PBVLambda d Λ := by
  change (0 : (Fin d → ℝ) → ℝ) ∈ LambdaVariation.PBVLambda d Λ
  rw [mem_pbvLambda_iff, partialVariationIso_zero]
  exact ENNReal.zero_lt_top

private theorem mem_pbvLambda_add {d : ℕ} {Λ : ℕ → ℝ} {f g : (Fin d → ℝ) → ℝ}
    (hf : f ∈ PBVLambda d Λ) (hg : g ∈ PBVLambda d Λ) :
    f + g ∈ PBVLambda d Λ := by
  rw [mem_pbvLambda_iff] at hf hg ⊢
  exact (partialVariationIso_add_le Λ f g).trans_lt (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)

private theorem mem_pbvLambda_smul {d : ℕ} {Λ : ℕ → ℝ} (c : ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : f ∈ PBVLambda d Λ) :
    c • f ∈ PBVLambda d Λ := by
  rw [mem_pbvLambda_iff] at hf ⊢
  rw [partialVariationIso_smul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf

/-! ### The Banach Space `PBVContSpace` ($C(T^d) \cap PBV_\Lambda$) -/

/-- The space $C(T^d) \cap PBV_\Lambda$ of continuous coordinatewise $2\pi$-periodic functions
of bounded partial $\Lambda$-variation on $\mathbb{R}^d$, equipped with the norm
$\|f\|_{PBV_\Lambda} = \|f\|_C + PV_\Lambda(f)$ (`main.tex`, lines 576–581). -/
@[ext]
structure PBVContSpace (d : ℕ) (Λ : ℕ → ℝ) where
  /-- Underlying function $f : \mathbb{R}^d \to \mathbb{R}$. -/
  toFun : (Fin d → ℝ) → ℝ
  /-- Continuity and coordinatewise $2\pi$-periodicity of $f$. -/
  isContinuousPeriodic : IsContinuousPeriodic toFun
  /-- Membership of $f$ in $PBV_\Lambda$. -/
  mem_pbvLambda : toFun ∈ PBVLambda d Λ

instance instCoeFunPBVContSpace (d : ℕ) (Λ : ℕ → ℝ) :
    CoeFun (PBVContSpace d Λ) (fun _ ↦ (Fin d → ℝ) → ℝ) where
  coe := PBVContSpace.toFun

instance instZeroPBVContSpace (d : ℕ) (Λ : ℕ → ℝ) : Zero (PBVContSpace d Λ) where
  zero :=
    { toFun := 0
      isContinuousPeriodic := by exact isContinuousPeriodic_zero
      mem_pbvLambda := by exact mem_pbvLambda_zero }

instance instAddPBVContSpace (d : ℕ) (Λ : ℕ → ℝ) : Add (PBVContSpace d Λ) where
  add f g :=
    { toFun := f.1 + g.1
      isContinuousPeriodic := by exact isContinuousPeriodic_add f.2 g.2
      mem_pbvLambda := by exact mem_pbvLambda_add f.3 g.3 }

instance instNegPBVContSpace (d : ℕ) (Λ : ℕ → ℝ) : Neg (PBVContSpace d Λ) where
  neg f :=
    { toFun := (-1 : ℝ) • f.1
      isContinuousPeriodic := by exact isContinuousPeriodic_smul (-1) f.2
      mem_pbvLambda := by exact mem_pbvLambda_smul (-1) f.3 }

instance instSubPBVContSpace (d : ℕ) (Λ : ℕ → ℝ) : Sub (PBVContSpace d Λ) where
  sub f g :=
    { toFun := f.1 + (-1 : ℝ) • g.1
      isContinuousPeriodic := by
        exact isContinuousPeriodic_add f.2 (isContinuousPeriodic_smul (-1) g.2)
      mem_pbvLambda := by exact mem_pbvLambda_add f.3 (mem_pbvLambda_smul (-1) g.3) }

instance instSMulRealPBVContSpace (d : ℕ) (Λ : ℕ → ℝ) : SMul ℝ (PBVContSpace d Λ) where
  smul c f :=
    { toFun := c • f.1
      isContinuousPeriodic := by exact isContinuousPeriodic_smul c f.2
      mem_pbvLambda := by exact mem_pbvLambda_smul c f.3 }

instance instSMulNatPBVContSpace (d : ℕ) (Λ : ℕ → ℝ) : SMul ℕ (PBVContSpace d Λ) where
  smul n f := (n : ℝ) • f

instance instSMulIntPBVContSpace (d : ℕ) (Λ : ℕ → ℝ) : SMul ℤ (PBVContSpace d Λ) where
  smul z f := (z : ℝ) • f

@[simp]
theorem PBVContSpace.zero_apply {d : ℕ} {Λ : ℕ → ℝ} (x : Fin d → ℝ) :
    (0 : PBVContSpace d Λ).1 x = 0 := rfl

@[simp]
theorem PBVContSpace.add_apply {d : ℕ} {Λ : ℕ → ℝ} (f g : PBVContSpace d Λ)
    (x : Fin d → ℝ) :
    (f + g).1 x = f.1 x + g.1 x := rfl

@[simp]
theorem PBVContSpace.neg_apply {d : ℕ} {Λ : ℕ → ℝ} (f : PBVContSpace d Λ)
    (x : Fin d → ℝ) :
    (-f).1 x = -f.1 x := by
  change ((-1 : ℝ) • f.1) x = -f.1 x
  simp

@[simp]
theorem PBVContSpace.sub_apply {d : ℕ} {Λ : ℕ → ℝ} (f g : PBVContSpace d Λ)
    (x : Fin d → ℝ) :
    (f - g).1 x = f.1 x - g.1 x := by
  change (f.1 + (-1 : ℝ) • g.1) x = f.1 x - g.1 x
  simp [sub_eq_add_neg]

@[simp]
theorem PBVContSpace.smul_apply {d : ℕ} {Λ : ℕ → ℝ} (c : ℝ) (f : PBVContSpace d Λ)
    (x : Fin d → ℝ) :
    (c • f).1 x = c * f.1 x := rfl

private theorem pbvContSpace_toFun_injective (d : ℕ) (Λ : ℕ → ℝ) :
    Function.Injective (PBVContSpace.toFun : PBVContSpace d Λ → (Fin d → ℝ) → ℝ) := by
  intro f g h
  exact PBVContSpace.ext h

instance instAddCommGroupPBVContSpace (d : ℕ) (Λ : ℕ → ℝ) :
    AddCommGroup (PBVContSpace d Λ) :=
  Function.Injective.addCommGroup PBVContSpace.toFun
    (by exact pbvContSpace_toFun_injective d Λ)
    rfl
    (fun _ _ ↦ rfl)
    (fun f ↦ by ext x; simp)
    (fun f g ↦ by ext x; simp [sub_eq_add_neg])
    (fun f n ↦ by ext x; change (n : ℝ) * f.1 x = (n • f.1) x; simp)
    (fun f z ↦ by ext x; change (z : ℝ) * f.1 x = (z • f.1) x; simp)

instance instModuleRealPBVContSpace (d : ℕ) (Λ : ℕ → ℝ) :
    Module ℝ (PBVContSpace d Λ) :=
  Function.Injective.module ℝ
    ({ toFun := PBVContSpace.toFun
       map_zero' := rfl
       map_add' := fun _ _ ↦ rfl } : PBVContSpace d Λ →+ (Fin d → ℝ) → ℝ)
    (by exact pbvContSpace_toFun_injective d Λ)
    (fun _ _ ↦ rfl)

instance instNormPBVContSpace (d : ℕ) (Λ : ℕ → ℝ) : Norm (PBVContSpace d Λ) where
  norm f := pbvNorm Λ f.1

@[simp]
theorem PBVContSpace.norm_def {d : ℕ} {Λ : ℕ → ℝ} (f : PBVContSpace d Λ) :
    ‖f‖ = pbvNorm Λ f.1 := rfl

private theorem pbvNorm_nonneg_of_mem {d : ℕ} {Λ : ℕ → ℝ} (f : (Fin d → ℝ) → ℝ) :
    0 ≤ pbvNorm Λ f := by
  change 0 ≤ MultipleFourier.pbvNorm Λ f
  rw [MultipleFourier.pbvNorm_def]
  exact add_nonneg (supNormTorus_nonneg f) ENNReal.toReal_nonneg

private theorem continuous_of_pbvContSpace {d : ℕ} {Λ : ℕ → ℝ} (f : PBVContSpace d Λ) :
    Continuous f.1 :=
  ((MultipleFourier.isContinuousPeriodic_def f.1).mp f.2).1

private theorem pbvContSpace_norm_smul {d : ℕ} {Λ : ℕ → ℝ} (c : ℝ) (f : PBVContSpace d Λ) :
    pbvNorm Λ (c • f.1) = ‖c‖ * pbvNorm Λ f.1 := by
  rw [Real.norm_eq_abs]
  change MultipleFourier.pbvNorm Λ (c • f.1) = |c| * MultipleFourier.pbvNorm Λ f.1
  rw [MultipleFourier.pbvNorm_def, MultipleFourier.pbvNorm_def,
    supNormTorus_smul c (continuous_of_pbvContSpace f), partialVariationIso_smul Λ c f.1,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c), mul_add]

private theorem pbvContSpace_norm_triangle {d : ℕ} {Λ : ℕ → ℝ} (f g : PBVContSpace d Λ) :
    pbvNorm Λ (f.1 + g.1) ≤ pbvNorm Λ f.1 + pbvNorm Λ g.1 := by
  change MultipleFourier.pbvNorm Λ (f.1 + g.1) ≤
    MultipleFourier.pbvNorm Λ f.1 + MultipleFourier.pbvNorm Λ g.1
  rw [MultipleFourier.pbvNorm_def, MultipleFourier.pbvNorm_def, MultipleFourier.pbvNorm_def]
  have hsup := supNormTorus_add_le (continuous_of_pbvContSpace f) (continuous_of_pbvContSpace g)
  have hf_lt : partialVariationIso d Λ f.1 ≠ ⊤ := (mem_pbvLambda_iff.mp f.3).ne
  have hg_lt : partialVariationIso d Λ g.1 ≠ ⊤ := (mem_pbvLambda_iff.mp g.3).ne
  have hvar : (partialVariationIso d Λ (f.1 + g.1)).toReal ≤
      (partialVariationIso d Λ f.1).toReal + (partialVariationIso d Λ g.1).toReal := by
    rw [← ENNReal.toReal_add hf_lt hg_lt]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf_lt, hg_lt⟩)
      (partialVariationIso_add_le Λ f.1 g.1)
  linarith

private theorem pbvContSpace_norm_eq_zero_iff {d : ℕ} {Λ : ℕ → ℝ} (f : PBVContSpace d Λ) :
    pbvNorm Λ f.1 = 0 ↔ f = 0 := by
  constructor
  · intro h
    change MultipleFourier.pbvNorm Λ f.1 = 0 at h
    rw [MultipleFourier.pbvNorm_def] at h
    have hsup_nonneg : 0 ≤ MultipleFourier.supNormTorus f.1 := supNormTorus_nonneg f.1
    have hvar_nonneg : 0 ≤ (partialVariationIso d Λ f.1).toReal := ENNReal.toReal_nonneg
    have hsup0 : MultipleFourier.supNormTorus f.1 = 0 := by linarith
    ext x
    have hx := abs_le_supNormTorus_of_periodic f.2 x
    rw [hsup0, abs_nonpos_iff] at hx
    simpa [PBVContSpace.zero_apply] using hx
  · intro h
    subst h
    change MultipleFourier.pbvNorm Λ (0 : (Fin d → ℝ) → ℝ) = 0
    rw [MultipleFourier.pbvNorm_def, partialVariationIso_zero, ENNReal.toReal_zero, add_zero]
    refine le_antisymm ?_ (supNormTorus_nonneg 0)
    rw [MultipleFourier.supNormTorus_def]
    refine csSup_le ⟨|(0 : (Fin d → ℝ) → ℝ) 0|, 0, zero_mem_torusCube d, rfl⟩ ?_
    rintro y ⟨x, _, rfl⟩
    simp

instance instNormedAddCommGroupPBVContSpace (d : ℕ) (Λ : ℕ → ℝ) :
    NormedAddCommGroup (PBVContSpace d Λ) :=
  NormedAddCommGroup.ofCore (𝕜 := ℝ)
    { norm_nonneg := fun f ↦ by rw [PBVContSpace.norm_def]; exact pbvNorm_nonneg_of_mem f.1
      norm_smul := fun c f ↦ by
        have h : (c • f).1 = c • f.1 := rfl
        rw [PBVContSpace.norm_def, PBVContSpace.norm_def, h]
        exact pbvContSpace_norm_smul c f
      norm_triangle := fun f g ↦ by
        have h : (f + g).1 = f.1 + g.1 := rfl
        rw [PBVContSpace.norm_def, PBVContSpace.norm_def, PBVContSpace.norm_def, h]
        exact pbvContSpace_norm_triangle f g
      norm_eq_zero_iff := fun f ↦ by
        rw [PBVContSpace.norm_def]
        exact pbvContSpace_norm_eq_zero_iff f }

instance instNormedSpaceRealPBVContSpace (d : ℕ) (Λ : ℕ → ℝ) :
    NormedSpace ℝ (PBVContSpace d Λ) where
  toModule := instModuleRealPBVContSpace d Λ
  norm_smul_le c f := by
    have h : (c • f).1 = c • f.1 := rfl
    rw [PBVContSpace.norm_def, PBVContSpace.norm_def, h]
    exact (pbvContSpace_norm_smul c f).le

private theorem tendsto_finset_sum' {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) (F : ι → ℕ → M) (L : ι → M)
    (hF : ∀ i ∈ s, Tendsto (F i) atTop (𝓝 (L i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, F i n) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private theorem variationFiniteSum_tendsto_of_pointwise {d : ℕ} (Λ : ℕ → ℝ)
    (i : Fin d) (m : Fin d → ℕ) (a b : ∀ j : Fin d, Fin (m j) → ℝ) (x : Fin d → ℝ)
    {u : ℕ → (Fin d → ℝ) → ℝ} {flim : (Fin d → ℝ) → ℝ}
    (hu : ∀ y : Fin d → ℝ, Tendsto (fun k ↦ u k y) atTop (𝓝 (flim y))) :
    Tendsto
      (fun k ↦ variationFiniteSum (fun _ ↦ Λ) {i} (u k) m a b x)
      atTop
      (𝓝 (variationFiniteSum (fun _ ↦ Λ) {i} flim m a b x)) := by
  change Tendsto
    (fun k ↦ LambdaVariation.variationFiniteSum (fun _ ↦ Λ) {i} (u k) m a b x)
    atTop
    (𝓝 (LambdaVariation.variationFiniteSum (fun _ ↦ Λ) {i} flim m a b x))
  simp_rw [LambdaVariation.variationFiniteSum_def]
  refine tendsto_finset_sum' _ _ _ fun g _ ↦ ?_
  refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
  refine Tendsto.div_const ?_ _
  refine (continuous_abs.tendsto _).comp ?_
  rw [LambdaVariation.mixedDiff_def]
  simp_rw [LambdaVariation.mixedDiff_def]
  exact tendsto_finset_sum' _ _ _ fun β _ ↦ tendsto_const_nhds.mul (hu _)

private theorem abs_sub_le_norm_pbvContSpace {d : ℕ} {Λ : ℕ → ℝ}
    (f g : PBVContSpace d Λ) (y : Fin d → ℝ) :
    |f.1 y - g.1 y| ≤ ‖f - g‖ := by
  have h1 : |(f - g).1 y| ≤ MultipleFourier.supNormTorus (f - g).1 :=
    abs_le_supNormTorus_of_periodic (f - g).2 y
  have h2 : MultipleFourier.supNormTorus (f - g).1 ≤ pbvNorm Λ (f - g).1 := by
    change MultipleFourier.supNormTorus (f - g).1 ≤ MultipleFourier.pbvNorm Λ (f - g).1
    rw [MultipleFourier.pbvNorm_def]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  simpa [PBVContSpace.sub_apply] using h1.trans h2

instance instCompleteSpacePBVContSpace (d : ℕ) (Λ : ℕ → ℝ) :
    CompleteSpace (PBVContSpace d Λ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpoint_cauchy : ∀ y : Fin d → ℝ, CauchySeq (fun n ↦ (u n).1 y) := by
    intro y
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist : dist (u m) (u n) < ε := hN m hm n hn
    rw [dist_eq_norm] at hdist
    exact (Real.dist_eq _ _).symm ▸ (abs_sub_le_norm_pbvContSpace (u m) (u n) y).trans_lt hdist
  choose flim hflim using fun y ↦ cauchySeq_tendsto_of_complete (hpoint_cauchy y)
  have hunif_bound : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ y : Fin d → ℝ,
      |(u n).1 y - flim y| ≤ ε := by
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn y ↦ ?_⟩
    have hle_m : ∀ m ≥ N, |(u n).1 y - (u m).1 y| ≤ ε := fun m hm ↦ by
      have hdist : dist (u n) (u m) < ε := hN n hn m hm
      rw [dist_eq_norm] at hdist
      exact ((abs_sub_le_norm_pbvContSpace (u n) (u m) y).trans_lt hdist).le
    have htend : Tendsto (fun m ↦ |(u n).1 y - (u m).1 y|) atTop
        (𝓝 |(u n).1 y - flim y|) :=
      (continuous_abs.tendsto _).comp (tendsto_const_nhds.sub (hflim y))
    exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨N, hle_m⟩)
  have hunif : TendstoUniformly (fun n y ↦ (u n).1 y) flim atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    rcases hunif_bound (ε / 2) (half_pos hε) with ⟨N, hN⟩
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn y ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact (hN n hn y).trans_lt (half_lt_self hε)
  have hper_seq : ∀ n : ℕ, IsCoordPeriodic (u n).1 := fun n ↦
    ((MultipleFourier.isContinuousPeriodic_def (u n).1).mp (u n).2).2
  have hcont : Continuous flim :=
    hunif.continuous
      (Filter.Eventually.of_forall fun n ↦ continuous_of_pbvContSpace (u n)).frequently
  have hper : IsCoordPeriodic flim := by
    change LambdaVariation.IsCoordPeriodic flim
    rw [LambdaVariation.isCoordPeriodic_def]
    intro i x
    have h1 : Tendsto (fun n ↦ (u n).1 (Function.update x i (x i + 2 * Real.pi)))
        atTop (𝓝 (flim (Function.update x i (x i + 2 * Real.pi)))) :=
      hflim _
    have h2 : Tendsto (fun n ↦ (u n).1 (Function.update x i (x i + 2 * Real.pi)))
        atTop (𝓝 (flim x)) := by
      have hEq : (fun n ↦ (u n).1 (Function.update x i (x i + 2 * Real.pi))) =
          fun n ↦ (u n).1 x := funext fun n ↦
        ((LambdaVariation.isCoordPeriodic_def (u n).1).mp (hper_seq n)) i x
      rw [hEq]
      exact hflim x
    exact tendsto_nhds_unique h1 h2
  have hvar_bound : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N,
      partialVariationIso d Λ (fun y ↦ (u m).1 y - flim y) ≤ ENNReal.ofReal (d * ε) := by
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm ↦ ?_⟩
    change LambdaVariation.partialVariationIso d Λ (fun y ↦ (u m).1 y - flim y) ≤
      ENNReal.ofReal (d * ε)
    rw [LambdaVariation.partialVariationIso_def, partialVariation_def]
    have hi : ∀ i : Fin d, indexSetVariation (fun _ ↦ Λ) {i}
        (fun y ↦ (u m).1 y - flim y) ≤ ENNReal.ofReal ε := by
      intro i
      change LambdaVariation.indexSetVariation (fun _ ↦ Λ) {i}
        (fun y ↦ (u m).1 y - flim y) ≤ ENNReal.ofReal ε
      rw [LambdaVariation.indexSetVariation_def]
      refine iSup₂_le fun x hx ↦ ?_
      rw [sliceVariation_def]
      refine iSup_le fun M ↦ iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hab ↦ ?_
      have htend : Tendsto
          (fun k ↦ variationFiniteSum (fun _ ↦ Λ) {i}
            (fun y ↦ (u m).1 y - (u k).1 y) M a b x)
          atTop
          (𝓝 (variationFiniteSum (fun _ ↦ Λ) {i}
            (fun y ↦ (u m).1 y - flim y) M a b x)) :=
        variationFiniteSum_tendsto_of_pointwise Λ i M a b x
          (fun y ↦ tendsto_const_nhds.sub (hflim y))
      refine le_of_tendsto htend ?_
      rw [Filter.eventually_atTop]
      refine ⟨N, fun k hk ↦ ?_⟩
      have hle_pv :
          variationFiniteSum (fun _ ↦ Λ) {i} (fun y ↦ (u m).1 y - (u k).1 y) M a b x ≤
            partialVariationIso d Λ (u m - u k).1 := by
        have h1 : variationFiniteSum (fun _ ↦ Λ) {i}
              (fun y ↦ (u m).1 y - (u k).1 y) M a b x =
            variationFiniteSum (fun _ ↦ Λ) {i} (u m - u k).1 M a b x := by
          congr 1; ext y; simp [PBVContSpace.sub_apply]
        rw [h1]
        have h3 : indexSetVariation (fun _ ↦ Λ) {i} (u m - u k).1 ≤
            partialVariationIso d Λ (u m - u k).1 := by
          change indexSetVariation (fun _ ↦ Λ) {i} (u m - u k).1 ≤
            LambdaVariation.partialVariationIso d Λ (u m - u k).1
          rw [LambdaVariation.partialVariationIso_def, partialVariation_def]
          exact Finset.single_le_sum (f := fun j ↦ indexSetVariation (fun _ ↦ Λ) {j} (u m - u k).1)
            (fun _ _ ↦ bot_le) (Finset.mem_univ i)
        exact (variationFiniteSum_le_indexSetVariation (fun _ : Fin d ↦ Λ) {i}
          (u m - u k).1 hab hx).trans h3
      have hdist : dist (u m) (u k) < ε := hN m hm k hk
      rw [dist_eq_norm] at hdist
      have hvar_le : partialVariationIso d Λ (u m - u k).1 ≤ ENNReal.ofReal ε := by
        have hne : partialVariationIso d Λ (u m - u k).1 ≠ ⊤ :=
          (mem_pbvLambda_iff.mp (u m - u k).3).ne
        have hreal : (partialVariationIso d Λ (u m - u k).1).toReal ≤ ε := by
          have hpbv : (partialVariationIso d Λ (u m - u k).1).toReal ≤ ‖u m - u k‖ := by
            change (partialVariationIso d Λ (u m - u k).1).toReal ≤
              MultipleFourier.pbvNorm Λ (u m - u k).1
            rw [MultipleFourier.pbvNorm_def]
            exact le_add_of_nonneg_left (supNormTorus_nonneg _)
          exact hpbv.trans hdist.le
        rw [← ENNReal.ofReal_toReal hne]
        exact ENNReal.ofReal_le_ofReal hreal
      exact hle_pv.trans hvar_le
    calc
      ∑ i : Fin d, indexSetVariation (fun _ ↦ Λ) {i} (fun y ↦ (u m).1 y - flim y)
        ≤ ∑ _i : Fin d, ENNReal.ofReal ε := Finset.sum_le_sum fun i _ ↦ hi i
      _ = (d : ℝ≥0∞) * ENNReal.ofReal ε := by simp
      _ = ENNReal.ofReal (d : ℝ) * ENNReal.ofReal ε := by simp
      _ = ENNReal.ofReal ((d : ℝ) * ε) := (ENNReal.ofReal_mul (Nat.cast_nonneg d)).symm
  have hflim_pbv : flim ∈ PBVLambda d Λ := by
    rcases hvar_bound 1 zero_lt_one with ⟨N₁, hN₁⟩
    have hdiff : (fun y ↦ (u N₁).1 y - flim y) ∈ PBVLambda d Λ := by
      rw [mem_pbvLambda_iff]
      change partialVariationIso d Λ (fun y ↦ (u N₁).1 y - flim y) < ⊤
      exact (hN₁ N₁ le_rfl).trans_lt ENNReal.ofReal_lt_top
    have hneg : (-1 : ℝ) • (fun y ↦ (u N₁).1 y - flim y) ∈ PBVLambda d Λ :=
      mem_pbvLambda_smul (-1) hdiff
    have heq : flim = (u N₁).1 + (-1 : ℝ) • (fun y ↦ (u N₁).1 y - flim y) := by
      ext y; simp
    rw [heq]
    exact mem_pbvLambda_add (u N₁).3 hneg
  have hflim_cp : IsContinuousPeriodic flim := by
    change MultipleFourier.IsContinuousPeriodic flim
    rw [MultipleFourier.isContinuousPeriodic_def]
    exact ⟨hcont, hper⟩
  let f : PBVContSpace d Λ := ⟨flim, hflim_cp, hflim_pbv⟩
  refine ⟨f, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * ((d : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  rcases hunif_bound δ hδ with ⟨N₁, hN₁⟩
  rcases hvar_bound δ hδ with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, PBVContSpace.norm_def]
  change MultipleFourier.pbvNorm Λ (u n - f).1 < ε
  rw [MultipleFourier.pbvNorm_def]
  have hsup : MultipleFourier.supNormTorus (u n - f).1 ≤ δ := by
    rw [MultipleFourier.supNormTorus_def]
    refine csSup_le ⟨|(u n - f).1 0|, 0, zero_mem_torusCube d, rfl⟩ ?_
    rintro y ⟨x, _, rfl⟩
    simpa [PBVContSpace.sub_apply, f] using hN₁ n ((le_max_left N₁ N₂).trans hn) x
  have hvar : (partialVariationIso d Λ (u n - f).1).toReal ≤ (d : ℝ) * δ := by
    have hle := hN₂ n ((le_max_right N₁ N₂).trans hn)
    have hEq : partialVariationIso d Λ (u n - f).1 =
        partialVariationIso d Λ (fun y ↦ (u n).1 y - flim y) := by
      congr 1
      ext y
      simp [PBVContSpace.sub_apply, f]
    rw [hEq]
    have hle' := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hle
    rwa [ENNReal.toReal_ofReal (by positivity)] at hle'
  have hsum : MultipleFourier.supNormTorus (u n - f).1 +
      (partialVariationIso d Λ (u n - f).1).toReal ≤
      ((d : ℝ) + 1) * δ := by
    linarith
  have hhalf : ((d : ℝ) + 1) * δ = ε / 2 := by
    dsimp [δ]
    have hne : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
  linarith

/-! ### Continuous Linear Functionals `partialSumAtZeroCLM` -/

private theorem volume_torusCube (d : ℕ) :
    (volume : Measure (Fin d → ℝ)) (torusCube d) = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
  change (volume : Measure (Fin d → ℝ)) (LambdaVariation.torusCube d) =
    ENNReal.ofReal ((2 * Real.pi) ^ d)
  rw [torusCube_def, torusInterval_def]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ))
    (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi)) =
    ENNReal.ofReal ((2 * Real.pi) ^ d)
  rw [Measure.pi_pi, Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.ofReal_pow (by positivity)]

private theorem rectFourierPartialSum_zero_integrand_integrable {d : ℕ} {Λ : ℕ → ℝ} (N : ℕ)
    (f : PBVContSpace d Λ) :
    IntegrableOn (fun t ↦ f.1 t * ∏ s : Fin d, dirichletKernel N (t s)) (torusCube d) := by
  refine ContinuousOn.integrableOn_compact (isCompact_torusCube d) ?_
  have hprod_cont : Continuous fun t : Fin d → ℝ ↦ ∏ s : Fin d, dirichletKernel N (t s) := by
    have hstep : ∀ S : Finset (Fin d),
        Continuous fun t : Fin d → ℝ ↦ ∏ s ∈ S, dirichletKernel N (t s) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a S ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact ((continuous_dirichletKernel N).comp (continuous_apply a)).mul ih
    exact hstep Finset.univ
  exact ((continuous_of_pbvContSpace f).mul hprod_cont).continuousOn

/-- The continuous linear functional on `PBVContSpace d Λ` sending $f$ to its cubic Fourier
partial sum at the origin, $S_{N,\ldots,N}(f; 0, \ldots, 0)$. -/
def partialSumAtZeroCLM {d : ℕ} {Λ : ℕ → ℝ} (N : ℕ) : PBVContSpace d Λ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun f : PBVContSpace d Λ ↦ rectFourierPartialSum (fun _ ↦ N) f.1 0
       map_add' := fun f g ↦ by
         have hpi : Real.pi ^ d ≠ 0 := pow_ne_zero d Real.pi_ne_zero
         apply mul_left_cancel₀ hpi
         rw [mul_add, rectFourierPartialSum_zero, rectFourierPartialSum_zero,
           rectFourierPartialSum_zero]
         have hfun : (fun t ↦ (f + g).1 t * ∏ s : Fin d, dirichletKernel N (t s)) =
             (fun t ↦ f.1 t * ∏ s : Fin d, dirichletKernel N (t s) +
               g.1 t * ∏ s : Fin d, dirichletKernel N (t s)) := by
           ext t; simp [PBVContSpace.add_apply, add_mul]
         rw [hfun, MeasureTheory.integral_add
           (rectFourierPartialSum_zero_integrand_integrable N f)
           (rectFourierPartialSum_zero_integrand_integrable N g)]
       map_smul' := fun c f ↦ by
         have hpi : Real.pi ^ d ≠ 0 := pow_ne_zero d Real.pi_ne_zero
         apply mul_left_cancel₀ hpi
         simp only [RingHom.id_apply, smul_eq_mul]
         rw [mul_left_comm, rectFourierPartialSum_zero, rectFourierPartialSum_zero]
         have hfun : (fun t ↦ (c • f).1 t * ∏ s : Fin d, dirichletKernel N (t s)) =
             (fun t ↦ c * (f.1 t * ∏ s : Fin d, dirichletKernel N (t s))) := by
           ext t; simp [PBVContSpace.smul_apply, mul_assoc]
         rw [hfun, MeasureTheory.integral_const_mul] } : PBVContSpace d Λ →ₗ[ℝ] ℝ)
    ((2 * ((N : ℝ) + 1)) ^ d)
    (fun f ↦ by
      rw [Real.norm_eq_abs]
      have hpi_pos : 0 < Real.pi ^ d := pow_pos Real.pi_pos d
      have hcont := continuous_of_pbvContSpace f
      have hbound :
          |∫ t in torusCube d, f.1 t * ∏ s : Fin d, dirichletKernel N (t s)| ≤
            (supNormTorus f.1 * ((N : ℝ) + 1) ^ d) * (2 * Real.pi) ^ d := by
        have hvol_lt : (volume : Measure (Fin d → ℝ)) (torusCube d) < ⊤ := by
          rw [volume_torusCube]
          exact ENNReal.ofReal_lt_top
        have hpt : ∀ t ∈ torusCube d,
            ‖f.1 t * ∏ s : Fin d, dirichletKernel N (t s)‖ ≤
              supNormTorus f.1 * ((N : ℝ) + 1) ^ d := by
          intro t ht
          rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
          refine mul_le_mul (abs_le_supNormTorus hcont ht) ?_ (Finset.prod_nonneg fun _ _ ↦
            abs_nonneg _) (supNormTorus_nonneg f.1)
          calc
            ∏ s : Fin d, |dirichletKernel N (t s)|
              ≤ ∏ _s : Fin d, ((N : ℝ) + 1) := by
                gcongr with s _
                exact abs_dirichletKernel_le N (t s)
            _ = ((N : ℝ) + 1) ^ d := by simp
        have hint := MeasureTheory.norm_setIntegral_le_of_norm_le_const hvol_lt hpt
        have hreal : (volume : Measure (Fin d → ℝ)).real (torusCube d) = (2 * Real.pi) ^ d := by
          rw [Measure.real_def, volume_torusCube, ENNReal.toReal_ofReal (by positivity)]
        simpa [Real.norm_eq_abs, hreal] using hint
      have hdiv :
          |rectFourierPartialSum (fun _ ↦ N) f.1 0| ≤
            (2 * ((N : ℝ) + 1)) ^ d * supNormTorus f.1 := by
        have hmul : Real.pi ^ d * |rectFourierPartialSum (fun _ ↦ N) f.1 0| =
            |∫ t in torusCube d, f.1 t * ∏ s : Fin d, dirichletKernel N (t s)| := by
          rw [← abs_of_pos hpi_pos, ← abs_mul, rectFourierPartialSum_zero]
        calc
          |rectFourierPartialSum (fun _ ↦ N) f.1 0|
            = |∫ t in torusCube d, f.1 t * ∏ s : Fin d, dirichletKernel N (t s)| *
                (Real.pi ^ d)⁻¹ := by
              rw [← hmul]; field_simp [hpi_pos.ne']
          _ ≤ ((supNormTorus f.1 * ((N : ℝ) + 1) ^ d) * (2 * Real.pi) ^ d) *
                (Real.pi ^ d)⁻¹ :=
              mul_le_mul_of_nonneg_right hbound (by positivity)
          _ = (2 * ((N : ℝ) + 1)) ^ d * supNormTorus f.1 := by
              rw [mul_pow (2 : ℝ) ((N : ℝ) + 1) d, mul_pow (2 : ℝ) Real.pi d]
              field_simp [Real.pi_ne_zero]
      have hsup_le : supNormTorus f.1 ≤ ‖f‖ := by
        rw [PBVContSpace.norm_def]
        change MultipleFourier.supNormTorus f.1 ≤ MultipleFourier.pbvNorm Λ f.1
        rw [MultipleFourier.pbvNorm_def]
        exact le_add_of_nonneg_right ENNReal.toReal_nonneg
      exact hdiv.trans (mul_le_mul_of_nonneg_left hsup_le (by positivity)))

@[simp]
theorem partialSumAtZeroCLM_apply {d : ℕ} {Λ : ℕ → ℝ} (N : ℕ) (f : PBVContSpace d Λ) :
    partialSumAtZeroCLM N f = rectFourierPartialSum (fun _ ↦ N) f.1 0 := by
  rw [partialSumAtZeroCLM]
  exact LinearMap.mkContinuous_apply _ _ _ f

end Papers.arxiv_1210_4440

end
end
