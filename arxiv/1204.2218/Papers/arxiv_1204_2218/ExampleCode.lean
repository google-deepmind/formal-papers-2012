module

public import Papers.arxiv_1204_2218.Decoder

import TauCeti.Data.ZMod.Pow

/-!
# Section VII (Parts 1–2): The $((5, d, 3))_d$ Nonadditive CWS Code and Classical Distance

This module formalizes the graph-state construction, nonadditive CWS code definition,
nonadditivity witnesses, and 15-pattern classical Clifford distance proof from Section VII of
*Decoder for Nonbinary CWS Quantum Codes* (`arXiv:1204.2218v1`, lines 309–324):
1. **Graph state & unique stabilization** (`exampleR`, `exampleT`, `exampleSeed`,
   `stabilizedSubspace_exampleGens_eq_span`): the 5-qudit cyclic stabilizer generators
   $g_k = X_k Z_{k+1} Z_{k-1}$ stabilize precisely $\mathbb{C} \cdot |S\rangle$ where
   $|S\rangle = d^{-5/2} \sum_x \omega_d^{\sum_i x_i x_{i+1}} |x\rangle$.
2. **Word operators, $C$, & nonadditivity** (`exampleCode5`, `exampleCode5_classicalCode_iff`,
   `exampleCode5_classicalCode_not_add_closed`, `exampleCode5_wordOp_not_closed`):
   $C = \{v_j \mid j \notin \{2, d-1\}\} \cup \{a, b\}$ is nonadditive for every $d > 3$.
3. **15-pattern $\mathrm{Cl}_S(\mathcal{E})$, classical distance, & weight-1 correction**
   (`exampleCliffordPattern`, `exampleCliffordWeight1Set`, `weight1ErrorSet`,
   `mem_exampleCliffordWeight1Set_iff_cliffordMap`, `exampleCode5_classical_distance`,
   `exampleCode5_corrects_weight1`): $\mathrm{Cl}_S(\mathcal{E})$ matches the 15 cyclic
   patterns, $c_1 - c_2 \ne e_1 + e_2$ for $c_1 \ne c_2$ in $C$, and weight-1 errors correct.

## Main declarations

- `Papers.arxiv_1204_2218.exampleSeed`,
  `Papers.arxiv_1204_2218.stabilizedSubspace_exampleGens_eq_span`: normalized 5-qudit cyclic
  graph state and unique stabilization.
- `Papers.arxiv_1204_2218.exampleCode5`,
  `Papers.arxiv_1204_2218.exampleCode5_classicalCode_iff`,
  `Papers.arxiv_1204_2218.exampleCode5_classicalCode_not_add_closed`,
  `Papers.arxiv_1204_2218.exampleCode5_wordOp_not_closed`: $((5, d, 3))_d$ CWS code family and
  nonadditivity witnesses for all $d > 3$.
- `Papers.arxiv_1204_2218.exampleCliffordWeight1Set`,
  `Papers.arxiv_1204_2218.weight1ErrorSet`,
  `Papers.arxiv_1204_2218.exampleCode5_classical_distance`,
  `Papers.arxiv_1204_2218.exampleCode5_corrects_weight1`: 15-pattern Clifford image and weight-1
  quantum error correction.

## Source correspondence

- `deco5Eng.tex` (`arXiv:1204.2218v1`), Section VII (lines 309–324).

## Formalization notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_1204_2218


section FiveQuditGraphState

/-- $X$-exponent matrix row $r_k = e_k \in (\mathrm{ZMod}\,d)^5$ for the 5-qudit cyclic
stabilizer generators (`deco5Eng.tex` line 312). -/
def exampleR (d : ℕ) (k j : Fin 5) : ZMod d :=
  if j = k then 1 else 0

/-- Unfolding identity for `exampleR`. -/
lemma exampleR_def (d : ℕ) (k : Fin 5) :
    exampleR d k = fun j ↦ if j = k then 1 else 0 := rfl

/-- Coordinate evaluation of `exampleR`. -/
@[simp, grind =]
lemma exampleR_apply (d : ℕ) (k j : Fin 5) :
    exampleR d k j = if j = k then 1 else 0 := rfl

/-- $Z$-exponent matrix row $t_k = e_{k+1} + e_{k-1} \in (\mathrm{ZMod}\,d)^5$ for the 5-qudit
cyclic stabilizer generators (`deco5Eng.tex` line 312). -/
def exampleT (d : ℕ) (k j : Fin 5) : ZMod d :=
  if j = k + 1 ∨ j = k + 4 then 1 else 0

/-- Unfolding identity for `exampleT`. -/
lemma exampleT_def (d : ℕ) (k : Fin 5) :
    exampleT d k = fun j ↦ if j = k + 1 ∨ j = k + 4 then 1 else 0 := rfl

/-- Coordinate evaluation of `exampleT`. -/
@[simp, grind =]
lemma exampleT_apply (d : ℕ) (k j : Fin 5) :
    exampleT d k j = if j = k + 1 ∨ j = k + 4 then 1 else 0 := rfl

/-- Cyclic 5-cycle quadratic phase form $E(x) = \sum_{i \in \mathrm{Fin}\,5} x_i x_{i+1}$ on
$x : \mathrm{Fin}\,5 \to \mathrm{ZMod}\,d$. -/
def exampleGraphPhase {d : ℕ} (x : Fin 5 → ZMod d) : ZMod d :=
  ∑ i : Fin 5, x i * x (i + 1)

/-- Unfolding identity for `exampleGraphPhase`. -/
lemma exampleGraphPhase_def {d : ℕ} (x : Fin 5 → ZMod d) :
    exampleGraphPhase x = ∑ i : Fin 5, x i * x (i + 1) := rfl

private lemma exampleT_sum_mul {d : ℕ} (k : Fin 5) (y : Fin 5 → ZMod d) :
    ∑ l : Fin 5, exampleT d k l * y l = y (k + 1) + y (k + 4) := by
  fin_cases k
  all_goals simp [Fin.sum_univ_five, exampleT_apply]
  all_goals ring

private lemma exampleR_eq_single (d : ℕ) (k : Fin 5) :
    exampleR d k = Pi.single k 1 := by
  ext j
  simp [exampleR_apply, Pi.single_apply]

/-- Change of the cyclic quadratic form under subtracting a single-site vector `Pi.single k r`. -/
lemma exampleGraphPhase_sub_single {d : ℕ} (k : Fin 5) (r : ZMod d)
    (x : Fin 5 → ZMod d) :
    exampleGraphPhase (x - Pi.single k r) =
      exampleGraphPhase x - r * (x (k + 1) + x (k + 4)) := by
  fin_cases k
  all_goals simp [exampleGraphPhase_def, Fin.sum_univ_five]
  all_goals ring

private lemma exampleGraphPhase_sub_r {d : ℕ} (k : Fin 5) (x : Fin 5 → ZMod d) :
    (∑ l : Fin 5, exampleT d k l * (x - exampleR d k) l) +
        exampleGraphPhase (x - exampleR d k) =
      exampleGraphPhase x := by
  rw [exampleR_eq_single, exampleT_sum_mul, exampleGraphPhase_sub_single]
  fin_cases k
  all_goals simp

private lemma exampleGraphPhase_add_r {d : ℕ} (k : Fin 5) (x : Fin 5 → ZMod d) :
    (∑ l : Fin 5, exampleT d k l * x l) - exampleGraphPhase (x + exampleR d k) =
      -exampleGraphPhase x := by
  have hadd : x + exampleR d k = x - Pi.single k (-1 : ZMod d) := by
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, exampleR_apply, Pi.single_apply]
    split_ifs
    all_goals ring
  rw [exampleT_sum_mul, hadd, exampleGraphPhase_sub_single]
  ring

private lemma exampleSeedNormInv_sq (d : ℕ) :
    ‖((Real.sqrt (d : ℝ) ^ 5 : ℝ) : ℂ)⁻¹‖ ^ 2 = ((d : ℝ) ^ 5)⁻¹ := by
  have hd_pos : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hsqrt_nonneg : 0 ≤ Real.sqrt (d : ℝ) ^ 5 := pow_nonneg (Real.sqrt_nonneg _) 5
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt_nonneg, inv_pow, ← pow_mul,
    mul_comm 5 2, pow_mul, Real.sq_sqrt hd_pos]

private lemma exampleSeedNormInv_mul_self (d : ℕ) :
    ((Real.sqrt (d : ℝ) ^ 5 : ℝ) : ℂ)⁻¹ * ((Real.sqrt (d : ℝ) ^ 5 : ℝ) : ℂ)⁻¹ =
      (((d : ℝ) ^ 5 : ℝ) : ℂ)⁻¹ := by
  have hd_pos : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [← mul_inv, ← Complex.ofReal_mul, ← pow_two, ← pow_mul, mul_comm 5 2, pow_mul,
    Real.sq_sqrt hd_pos]

/-- Normalized 5-qudit cyclic graph state
$|S\rangle = d^{-5/2} \sum_{x \in (\mathrm{ZMod}\,d)^5}
\omega_d^{\sum_i x_i x_{i+1}} |x\rangle$ stabilized by $g_k = X_k Z_{k+1} Z_{k-1}$. -/
noncomputable def exampleSeed (d : ℕ) : QuditSpace d 5 :=
  WithLp.toLp 2 (fun x : Fin 5 → ZMod d ↦
    ((Real.sqrt (d : ℝ) ^ 5 : ℝ) : ℂ)⁻¹ * stdPrimitiveRoot d ^ (exampleGraphPhase x).val)

/-- Unfolding identity for `exampleSeed`. -/
lemma exampleSeed_def (d : ℕ) :
    exampleSeed d = WithLp.toLp 2 (fun x : Fin 5 → ZMod d ↦
      ((Real.sqrt (d : ℝ) ^ 5 : ℝ) : ℂ)⁻¹ * stdPrimitiveRoot d ^ (exampleGraphPhase x).val) :=
  rfl

/-- Coordinate evaluation of `exampleSeed`. -/
@[simp, grind =]
lemma exampleSeed_apply (d : ℕ) (x : Fin 5 → ZMod d) :
    (exampleSeed d).ofLp x =
      ((Real.sqrt (d : ℝ) ^ 5 : ℝ) : ℂ)⁻¹ * stdPrimitiveRoot d ^ (exampleGraphPhase x).val :=
  rfl

/-- Unit-norm condition $\||S\rangle\| = 1$ for `exampleSeed`. -/
lemma norm_exampleSeed (d : ℕ) [NeZero d] : ‖exampleSeed d‖ = 1 := by
  have hsq : ‖exampleSeed d‖ ^ 2 = (1 : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : Fin 5 → ZMod d,
        ‖(exampleSeed d).ofLp x‖ ^ 2 = ((d : ℝ) ^ 5)⁻¹ := fun x ↦ by
      rw [exampleSeed_apply, norm_mul, norm_pow, norm_stdPrimitiveRoot, one_pow, mul_one,
        exampleSeedNormInv_sq]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      ZMod.card d, nsmul_eq_mul, Nat.cast_pow]
    exact mul_inv_cancel₀ (pow_ne_zero 5 (Nat.cast_ne_zero.mpr (NeZero.ne d)))
  nlinarith [norm_nonneg (exampleSeed d)]

/-- Each 5-qudit stabilizer generator $g_k = X_k Z_{k+1} Z_{k-1}$ fixes `exampleSeed`. -/
lemma exampleSeed_stabilized (d : ℕ) [NeZero d] (k : Fin 5) :
    (pauliXVec (exampleR d k) * pauliZVec (exampleT d k)) (exampleSeed d) = exampleSeed d := by
  have hω := (isPrimitiveRoot_stdPrimitiveRoot d).pow_eq_one
  ext x
  simp only [mul_apply_eq_comp, pauliXVec_apply, pauliZVec_apply, exampleSeed_apply]
  rw [mul_left_comm, ← TauCeti.pow_val_add hω, exampleGraphPhase_sub_r]

private lemma nsmul_exampleR_apply {d : ℕ} [NeZero d] (k j : Fin 5) (a : ZMod d) :
    (a.val • exampleR d k) j = if j = k then a else 0 := by
  by_cases h : j = k
  · subst h
    simp [exampleR_apply, nsmul_eq_mul]
  · simp [exampleR_apply, h]

/-- Uniqueness of the stabilized subspace: the 5 cyclic generators $g_k = X_k Z_{k+1} Z_{k-1}$
stabilize precisely the 1-dimensional span $\mathbb{C} \cdot |S\rangle$. -/
theorem stabilizedSubspace_exampleGens_eq_span (d : ℕ) [NeZero d] :
    stabilizedSubspace d 5
        (Set.range fun k : Fin 5 ↦ pauliXVec (exampleR d k) * pauliZVec (exampleT d k)) =
      Submodule.span ℂ {exampleSeed d} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro φ hφ
    rw [mem_stabilizedSubspace_iff] at hφ
    let ratio : (Fin 5 → ZMod d) → ℂ :=
      fun x ↦ φ.ofLp x * stdPrimitiveRoot d ^ (-exampleGraphPhase x).val
    have hstep : ∀ (k : Fin 5) (x : Fin 5 → ZMod d), ratio (x + exampleR d k) = ratio x := by
      intro k x
      have hgk := congr_arg (fun ψ : QuditSpace d 5 ↦ ψ.ofLp (x + exampleR d k))
        (hφ _ ⟨k, rfl⟩)
      simp only [mul_apply_eq_comp, pauliXVec_apply, pauliZVec_apply, add_sub_cancel_right] at hgk
      have hω := (isPrimitiveRoot_stdPrimitiveRoot d).pow_eq_one
      dsimp only [ratio]
      rw [← hgk, mul_comm (stdPrimitiveRoot d ^ _), mul_assoc, ← TauCeti.pow_val_add hω,
        ← sub_eq_add_neg, exampleGraphPhase_add_r]
    have hstep_nsmul : ∀ (k : Fin 5) (n : ℕ) (x : Fin 5 → ZMod d),
        ratio (x + n • exampleR d k) = ratio x := by
      intro k n x
      induction n with
      | zero => simp
      | succ n ih => rw [succ_nsmul, ← add_assoc, hstep k, ih]
    have hratio : ∀ x : Fin 5 → ZMod d, ratio x = ratio 0 := by
      intro x
      have hx : x = (((((0 + (x 0).val • exampleR d 0) + (x 1).val • exampleR d 1) +
          (x 2).val • exampleR d 2) + (x 3).val • exampleR d 3) + (x 4).val • exampleR d 4) := by
        ext j
        simp only [Pi.add_apply, Pi.zero_apply, nsmul_exampleR_apply]
        fin_cases j
        all_goals simp
      rw [hx, hstep_nsmul 4, hstep_nsmul 3, hstep_nsmul 2, hstep_nsmul 1, hstep_nsmul 0]
    have hω := (isPrimitiveRoot_stdPrimitiveRoot d).pow_eq_one
    have hmul : ∀ x : Fin 5 → ZMod d,
        φ.ofLp x = ratio 0 * stdPrimitiveRoot d ^ (exampleGraphPhase x).val := by
      intro x
      calc
        φ.ofLp x = φ.ofLp x * (stdPrimitiveRoot d ^ (-exampleGraphPhase x).val *
            stdPrimitiveRoot d ^ (exampleGraphPhase x).val) := by
          rw [← TauCeti.pow_val_add hω, neg_add_cancel, ZMod.val_zero, pow_zero, mul_one]
        _ = ratio x * stdPrimitiveRoot d ^ (exampleGraphPhase x).val := by
          dsimp only [ratio]
          ring
        _ = ratio 0 * stdPrimitiveRoot d ^ (exampleGraphPhase x).val := by rw [hratio x]
    rw [Submodule.mem_span_singleton]
    refine ⟨ratio 0 * ((Real.sqrt (d : ℝ) ^ 5 : ℝ) : ℂ), ?_⟩
    ext x
    simp only [PiLp.smul_apply, smul_eq_mul, exampleSeed_apply]
    have hne : ((Real.sqrt (d : ℝ) ^ 5 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (pow_ne_zero 5 (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos d))))
    rw [hmul x, mul_assoc (ratio 0), ← mul_assoc ((Real.sqrt (d : ℝ) ^ 5 : ℝ) : ℂ),
      mul_inv_cancel₀ hne, one_mul]
  · rintro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    rw [SetLike.mem_coe, mem_stabilizedSubspace_iff]
    rintro _ ⟨k, rfl⟩
    exact exampleSeed_stabilized d k

end FiveQuditGraphState

section ExampleCodeDefinition

/-- Non-constant classical codeword vector $a = (2, -1, -1, 2, -1) \in (\mathrm{ZMod}\,d)^5$
(`deco5Eng.tex` line 313). -/
def exampleWordVecA (d : ℕ) : Fin 5 → ZMod d :=
  fun k ↦ if k = 0 ∨ k = 3 then 2 else -1

/-- Unfolding identity for `exampleWordVecA`. -/
lemma exampleWordVecA_def (d : ℕ) :
    exampleWordVecA d = fun k ↦ if k = 0 ∨ k = 3 then 2 else -1 := rfl

/-- Coordinate evaluation of `exampleWordVecA`. -/
@[simp, grind =]
lemma exampleWordVecA_apply (d : ℕ) (k : Fin 5) :
    exampleWordVecA d k = if k = 0 ∨ k = 3 then 2 else -1 := rfl

/-- Tuple form $a = (2, -1, -1, 2, -1)$ of `exampleWordVecA`. -/
lemma exampleWordVecA_eq_vecCons (d : ℕ) :
    exampleWordVecA d = ![(2 : ZMod d), -1, -1, 2, -1] := by
  ext k
  fin_cases k
  all_goals rfl

/-- Non-constant classical codeword vector $b = (-1, 2, 2, -1, 2) \in (\mathrm{ZMod}\,d)^5$
(`deco5Eng.tex` line 313). -/
def exampleWordVecB (d : ℕ) : Fin 5 → ZMod d :=
  fun k ↦ if k = 0 ∨ k = 3 then -1 else 2

/-- Unfolding identity for `exampleWordVecB`. -/
lemma exampleWordVecB_def (d : ℕ) :
    exampleWordVecB d = fun k ↦ if k = 0 ∨ k = 3 then -1 else 2 := rfl

/-- Coordinate evaluation of `exampleWordVecB`. -/
@[simp, grind =]
lemma exampleWordVecB_apply (d : ℕ) (k : Fin 5) :
    exampleWordVecB d k = if k = 0 ∨ k = 3 then -1 else 2 := rfl

/-- Tuple form $b = (-1, 2, 2, -1, 2)$ of `exampleWordVecB`. -/
lemma exampleWordVecB_eq_vecCons (d : ℕ) :
    exampleWordVecB d = ![(-1 : ZMod d), 2, 2, -1, 2] := by
  ext k
  fin_cases k
  all_goals rfl

/-- Constant vector $v_j = (j, j, j, j, j) \in (\mathrm{ZMod}\,d)^5$ (`deco5Eng.tex`
line 313). -/
def exampleConstVec {d : ℕ} (j : ZMod d) : Fin 5 → ZMod d :=
  fun _ ↦ j

/-- Unfolding identity for `exampleConstVec`. -/
lemma exampleConstVec_def {d : ℕ} (j : ZMod d) :
    exampleConstVec j = fun _ ↦ j := rfl

/-- Coordinate evaluation of `exampleConstVec`. -/
@[simp, grind =]
lemma exampleConstVec_apply {d : ℕ} (j : ZMod d) (k : Fin 5) :
    exampleConstVec j k = j := rfl

/-- Indexed classical codewords $C = \{v_j \mid j \notin \{2, d-1\}\} \cup \{a, b\}$ indexed by
$l \in \mathrm{Fin}\,d$ (`deco5Eng.tex` line 313). -/
def exampleWordZ (d : ℕ) (l : Fin d) : Fin 5 → ZMod d :=
  if l.val = d - 2 then exampleWordVecA d
  else if l.val = d - 1 then exampleWordVecB d
  else if l.val < 2 then exampleConstVec (l.val : ZMod d)
  else exampleConstVec ((l.val + 1 : ℕ) : ZMod d)

/-- Unfolding identity for `exampleWordZ`. -/
lemma exampleWordZ_def (d : ℕ) (l : Fin d) :
    exampleWordZ d l =
      if l.val = d - 2 then exampleWordVecA d
      else if l.val = d - 1 then exampleWordVecB d
      else if l.val < 2 then exampleConstVec (l.val : ZMod d)
      else exampleConstVec ((l.val + 1 : ℕ) : ZMod d) := rfl

private lemma three_ne_zero_zmod {d : ℕ} (hd : 3 < d) : (3 : ZMod d) ≠ 0 := by
  intro h3
  have hle : d ≤ 3 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 d).mp h3)
  omega

private lemma two_ne_neg_one_zmod {d : ℕ} (hd : 3 < d) : (2 : ZMod d) ≠ -1 := by
  intro h
  apply three_ne_zero_zmod hd
  have h3 : (3 : ZMod d) = 2 + 1 := by norm_num
  rw [h3, h, neg_add_cancel]

private lemma zmod_eq_two_iff_val {d : ℕ} (hd : 3 < d) (j : ZMod d) : j = 2 ↔ j.val = 2 := by
  have : NeZero d := ⟨by omega⟩
  have hv : (2 : ZMod d).val = 2 := by rw [ZMod.val_ofNat, Nat.mod_eq_of_lt (by omega : 2 < d)]
  exact ⟨fun h ↦ h ▸ hv, fun h ↦ ZMod.val_injective d (h.trans hv.symm)⟩

private lemma zmod_val_neg_one {d : ℕ} [NeZero d] : (-1 : ZMod d).val = d - 1 := by
  have h : (-1 : ZMod d) = ((d - 1 : ℕ) : ZMod d) := by
    rw [Nat.cast_sub (NeZero.pos d), Nat.cast_one, ZMod.natCast_self, zero_sub]
  rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos d) one_pos)]

private lemma zmod_eq_neg_one_iff_val {d : ℕ} [NeZero d] (j : ZMod d) :
    j = -1 ↔ j.val = d - 1 :=
  ⟨fun h ↦ h ▸ zmod_val_neg_one, fun hv ↦ ZMod.val_injective d (hv.trans zmod_val_neg_one.symm)⟩

private lemma nat_eq_of_zmod_cast_eq {d a b : ℕ} (ha : a < d) (hb : b < d)
    (h : (a : ZMod d) = (b : ZMod d)) : a = b := by
  have : NeZero d := ⟨by omega⟩
  have hv := congr_arg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv

/-- Word $0$ corresponds to the zero exponent vector $v_0 = 0$. -/
lemma exampleWordZ_zero {d : ℕ} [NeZero d] (hd : 3 < d) : exampleWordZ d 0 = 0 := by
  ext k
  simp [exampleWordZ_def, show (0 : ℕ) ≠ d - 2 by omega, show (0 : ℕ) ≠ d - 1 by omega]

private lemma exampleConstVec_ne_A {d : ℕ} (hd : 3 < d) (j : ZMod d) :
    exampleConstVec j ≠ exampleWordVecA d := fun h ↦
  two_ne_neg_one_zmod hd ((congr_fun h 0).symm.trans (congr_fun h 1))

private lemma exampleConstVec_ne_B {d : ℕ} (hd : 3 < d) (j : ZMod d) :
    exampleConstVec j ≠ exampleWordVecB d := fun h ↦
  two_ne_neg_one_zmod hd ((congr_fun h 1).symm.trans (congr_fun h 0))

private lemma exampleWordVecA_ne_B {d : ℕ} (hd : 3 < d) :
    exampleWordVecA d ≠ exampleWordVecB d := fun h ↦
  two_ne_neg_one_zmod hd (congr_fun h 0)

/-- Injectivity of `exampleWordZ d` for all $d > 3$. -/
lemma exampleWordZ_injective {d : ℕ} (hd : 3 < d) : Function.Injective (exampleWordZ d) := by
  intro l₁ l₂ h
  dsimp only [exampleWordZ] at h
  split_ifs at h with h1a h1b h1c h2a h2b h2c h3a h3b h4a h4b
  · exact Fin.ext (by omega)
  · exact absurd h (exampleWordVecA_ne_B hd)
  · exact absurd h.symm (exampleConstVec_ne_A hd _)
  · exact absurd h.symm (exampleConstVec_ne_A hd _)
  · exact absurd h.symm (exampleWordVecA_ne_B hd)
  · exact Fin.ext (by omega)
  · exact absurd h.symm (exampleConstVec_ne_B hd _)
  · exact absurd h.symm (exampleConstVec_ne_B hd _)
  · exact absurd h (exampleConstVec_ne_A hd _)
  · exact absurd h (exampleConstVec_ne_B hd _)
  · exact Fin.ext (nat_eq_of_zmod_cast_eq l₁.isLt l₂.isLt (congr_fun h 0))
  · have heq := nat_eq_of_zmod_cast_eq l₁.isLt (by omega) (congr_fun h 0)
    exact Fin.ext (by omega)
  · exact absurd h (exampleConstVec_ne_A hd _)
  · exact absurd h (exampleConstVec_ne_B hd _)
  · have heq := nat_eq_of_zmod_cast_eq (by omega) l₂.isLt (congr_fun h 0)
    exact Fin.ext (by omega)
  · have heq := nat_eq_of_zmod_cast_eq (by omega) (by omega) (congr_fun h 0)
    exact Fin.ext (by omega)

/-- Exact characterization of the classical code $C = \{v_j \mid j \notin \{2, d-1\}\} \cup
\{a, b\}$ (`deco5Eng.tex` line 313). -/
lemma mem_range_exampleWordZ_iff {d : ℕ} (hd : 3 < d) (c : Fin 5 → ZMod d) :
    c ∈ Set.range (exampleWordZ d) ↔
      c = exampleWordVecA d ∨ c = exampleWordVecB d ∨
        ∃ j : ZMod d, j ≠ 2 ∧ j ≠ -1 ∧ c = exampleConstVec j := by
  have : NeZero d := ⟨by omega⟩
  constructor
  · rintro ⟨l, rfl⟩
    have hl : l.val < d := l.isLt
    dsimp only [exampleWordZ]
    split_ifs with h1 h2 h3
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr ⟨(l.val : ZMod d), ?_, ?_, rfl⟩)
      · rw [ne_eq, zmod_eq_two_iff_val hd, ZMod.val_natCast, Nat.mod_eq_of_lt hl]
        omega
      · rw [ne_eq, zmod_eq_neg_one_iff_val, ZMod.val_natCast, Nat.mod_eq_of_lt hl]
        omega
    · refine Or.inr (Or.inr ⟨((l.val + 1 : ℕ) : ZMod d), ?_, ?_, rfl⟩)
      · rw [ne_eq, zmod_eq_two_iff_val hd, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [ne_eq, zmod_eq_neg_one_iff_val, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        omega
  · rintro (rfl | rfl | ⟨j, hj2, hjNeg, rfl⟩)
    · exact ⟨⟨d - 2, by omega⟩, by simp [exampleWordZ]⟩
    · have hne : d - 1 ≠ d - 2 := by omega
      exact ⟨⟨d - 1, by omega⟩, by simp [exampleWordZ, hne]⟩
    · have hj : j.val < d := ZMod.val_lt j
      have hj2v : j.val ≠ 2 := mt (zmod_eq_two_iff_val hd j).mpr hj2
      have hjNegv : j.val ≠ d - 1 := mt (zmod_eq_neg_one_iff_val j).mpr hjNeg
      by_cases hlt : j.val < 2
      · refine ⟨⟨j.val, hj⟩, ?_⟩
        have h1 : j.val ≠ d - 2 := by omega
        have h2 : j.val ≠ d - 1 := by omega
        simp [exampleWordZ, h1, h2, hlt]
      · refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
        have h1 : j.val - 1 ≠ d - 2 := by omega
        have h2 : j.val - 1 ≠ d - 1 := by omega
        have h3 : ¬ (j.val - 1 < 2) := by omega
        simp only [exampleWordZ, h1, h2, h3, ↓reduceIte]
        rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]

/-- Inner product between any two phase-shifted copies of `exampleSeed`:
$\langle S | Z^{v_1}^\dagger Z^{v_2} | S \rangle = \delta_{v_1, v_2}$. -/
lemma inner_pauliZVec_exampleSeed_eq_ite (d : ℕ) [NeZero d] (v₁ v₂ : Fin 5 → ZMod d) :
    ⟪pauliZVec v₁ (exampleSeed d), pauliZVec v₂ (exampleSeed d)⟫_ℂ =
      if v₁ = v₂ then 1 else 0 := by
  have hω := (isPrimitiveRoot_stdPrimitiveRoot d).pow_eq_one
  have hstar : starRingEnd ℂ (stdPrimitiveRoot d) = (stdPrimitiveRoot d)⁻¹ :=
    (Complex.inv_eq_conj (norm_stdPrimitiveRoot d)).symm
  have hstar_inv : starRingEnd ℂ (((Real.sqrt (d : ℝ) ^ 5 : ℝ) : ℂ)⁻¹) =
      ((Real.sqrt (d : ℝ) ^ 5 : ℝ) : ℂ)⁻¹ := by simp
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have hterm : ∀ x : Fin 5 → ZMod d,
      (pauliZVec v₂ (exampleSeed d)).ofLp x *
          starRingEnd ℂ ((pauliZVec v₁ (exampleSeed d)).ofLp x) =
        (((d : ℝ) ^ 5 : ℝ) : ℂ)⁻¹ *
          stdPrimitiveRoot d ^ (∑ k : Fin 5, (v₂ k - v₁ k) * x k).val := fun x ↦ by
    rw [pauliZVec_apply, pauliZVec_apply, exampleSeed_apply, map_mul, map_mul, map_pow,
      map_pow, hstar_inv, hstar, ← TauCeti.pow_val_neg_one hω, ← TauCeti.pow_val_mul hω,
      ← TauCeti.pow_val_mul hω]
    have hpow : stdPrimitiveRoot d ^ (∑ k : Fin 5, v₂ k * x k).val *
        stdPrimitiveRoot d ^ (exampleGraphPhase x).val *
        (stdPrimitiveRoot d ^ ((-1 : ZMod d) * (∑ k : Fin 5, v₁ k * x k)).val *
          stdPrimitiveRoot d ^ ((-1 : ZMod d) * exampleGraphPhase x).val) =
        stdPrimitiveRoot d ^ (∑ k : Fin 5, (v₂ k - v₁ k) * x k).val := by
      rw [← TauCeti.pow_val_add hω, ← TauCeti.pow_val_add hω, ← TauCeti.pow_val_add hω]
      congr 2
      have hsub : ∑ k : Fin 5, (v₂ k - v₁ k) * x k =
          (∑ k : Fin 5, v₂ k * x k) + (-1 : ZMod d) * (∑ k : Fin 5, v₁ k * x k) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsub]
      ring
    rw [← hpow, ← exampleSeedNormInv_mul_self]
    ring
  change (∑ x : Fin 5 → ZMod d,
      (pauliZVec v₂ (exampleSeed d)).ofLp x *
        starRingEnd ℂ ((pauliZVec v₁ (exampleSeed d)).ofLp x)) = _
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases heq : v₁ = v₂
  · subst heq
    simp only [sub_self, zero_mul, Finset.sum_const_zero, ZMod.val_zero, pow_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card d,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Complex.ofReal_pow, Complex.ofReal_natCast, ↓reduceIte]
    exact inv_mul_cancel₀ (pow_ne_zero 5 (Nat.cast_ne_zero (R := ℂ).mpr (NeZero.ne d)))
  · simp only [heq, ↓reduceIte]
    have hdiff : ∃ k₀ : Fin 5, v₂ k₀ - v₁ k₀ ≠ 0 := by
      by_contra h0
      push Not at h0
      apply heq
      ext k
      exact (sub_eq_zero.mp (h0 k)).symm
    rcases hdiff with ⟨k₀, hk₀⟩
    have hshift : (∑ x : Fin 5 → ZMod d,
          stdPrimitiveRoot d ^ (∑ k : Fin 5, (v₂ k - v₁ k) * x k).val) =
        stdPrimitiveRoot d ^ (v₂ k₀ - v₁ k₀).val *
          (∑ x : Fin 5 → ZMod d,
            stdPrimitiveRoot d ^ (∑ k : Fin 5, (v₂ k - v₁ k) * x k).val) := by
      rw [Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.addRight (Pi.single k₀ (1 : ZMod d))) _ _ fun x ↦ ?_).symm
      dsimp only [Equiv.coe_addRight, Pi.add_apply]
      rw [mul_comm, ← TauCeti.pow_val_add hω]
      congr 2
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro k _ hk
        simp [hk]
      · simp
    have hroot_ne : stdPrimitiveRoot d ^ (v₂ k₀ - v₁ k₀).val ≠ 1 := fun h1 ↦ by
      have hdvd := ((isPrimitiveRoot_stdPrimitiveRoot d).pow_eq_one_iff_dvd _).mp h1
      exact hk₀ (ZMod.val_injective d (by simp [Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _)]))
    have hzero : (1 - stdPrimitiveRoot d ^ (v₂ k₀ - v₁ k₀).val) *
        (∑ x : Fin 5 → ZMod d,
          stdPrimitiveRoot d ^ (∑ k : Fin 5, (v₂ k - v₁ k) * x k).val) = 0 := by
      linear_combination hshift
    rw [(mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hroot_ne.symm), mul_zero]

/-- The $((5, d, 3))_d$ nonadditive CWS quantum code family for $d > 3$ (`deco5Eng.tex`
Section VII, lines 311–314). -/
noncomputable def exampleCode5 (d : ℕ) [NeZero d] (hd : 3 < d) : CWSCode d 5 5 d where
  r := exampleR d
  t := exampleT d
  seed := exampleSeed d
  norm_seed := norm_exampleSeed d
  seed_stabilized := exampleSeed_stabilized d
  wordPhase _ := 0
  wordZ := exampleWordZ d
  wordX _ _ := 0
  orthonormal_codeword := by
    rw [orthonormal_iff_ite]
    intro l₁ l₂
    have h0 : ∀ l : Fin d,
        pauliOp (stdPrimitiveRoot d ^ (0 : ZMod d).val) (exampleWordZ d l)
          (fun _ ↦ (0 : ZMod d)) (exampleSeed d) =
          pauliZVec (exampleWordZ d l) (exampleSeed d) := fun l ↦ by
      rw [show (fun _ : Fin 5 ↦ (0 : ZMod d)) = 0 from rfl, pauliOp_def]
      simp
    rw [h0 l₁, h0 l₂, inner_pauliZVec_exampleSeed_eq_ite]
    by_cases h : l₁ = l₂
    · simp [h]
    · have hne : exampleWordZ d l₁ ≠ exampleWordZ d l₂ :=
        fun heq ↦ h (exampleWordZ_injective hd heq)
      simp [h, hne]

/-- Stabilizer $X$-exponent matrix of `exampleCode5 d hd`. -/
@[simp, grind =] lemma exampleCode5_r (d : ℕ) [NeZero d] (hd : 3 < d) :
    (exampleCode5 d hd).r = exampleR d := rfl

/-- Stabilizer $Z$-exponent matrix of `exampleCode5 d hd`. -/
@[simp, grind =] lemma exampleCode5_t (d : ℕ) [NeZero d] (hd : 3 < d) :
    (exampleCode5 d hd).t = exampleT d := rfl

/-- Graph-state seed of `exampleCode5 d hd`. -/
@[simp, grind =] lemma exampleCode5_seed (d : ℕ) [NeZero d] (hd : 3 < d) :
    (exampleCode5 d hd).seed = exampleSeed d := rfl

/-- Word $Z$-exponent vector of `exampleCode5 d hd`. -/
@[simp, grind =] lemma exampleCode5_wordZ (d : ℕ) [NeZero d] (hd : 3 < d) (l : Fin d) :
    (exampleCode5 d hd).wordZ l = exampleWordZ d l := rfl

/-- Word $X$-exponent vector of `exampleCode5 d hd` vanishes identically. -/
@[simp, grind =] lemma exampleCode5_wordX (d : ℕ) [NeZero d] (hd : 3 < d) (l : Fin d) :
    (exampleCode5 d hd).wordX l = 0 := rfl

/-- Word phase of `exampleCode5 d hd` vanishes identically. -/
@[simp, grind =] lemma exampleCode5_wordPhase (d : ℕ) [NeZero d] (hd : 3 < d) (l : Fin d) :
    (exampleCode5 d hd).wordPhase l = 0 := rfl

/-- Classical codeword $c_l = \mathrm{Cl}_S(w_l)$ of `exampleCode5 d hd` equals
`exampleWordZ d l`. -/
@[simp, grind =]
lemma exampleCode5_classicalWord (d : ℕ) [NeZero d] (hd : 3 < d) (l : Fin d) :
    (exampleCode5 d hd).classicalWord l = exampleWordZ d l := by
  ext k
  simp only [CWSCode.classicalWord_def, cliffordMap_apply, exampleCode5_r, exampleCode5_wordZ,
    exampleCode5_wordX, Pi.zero_apply, zero_mul, sub_zero]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    simp [hik]
  · simp

/-- Word operator $w_l$ of `exampleCode5 d hd` equals $Z^{v_l}$. -/
@[simp]
lemma exampleCode5_wordOp (d : ℕ) [NeZero d] (hd : 3 < d) (l : Fin d) :
    (exampleCode5 d hd).wordOp l = pauliZVec (exampleWordZ d l) := by
  simp [CWSCode.wordOp_def, pauliOp_def]

/-- Word operator $w_0$ of `exampleCode5 d hd` is the identity $I$. -/
lemma exampleCode5_wordOp_zero (d : ℕ) [NeZero d] (hd : 3 < d) :
    (exampleCode5 d hd).wordOp 0 = 1 := by
  simp [exampleWordZ_zero hd]

/-- Code dimension $\dim_{\mathbb{C}} Q = d$ for `exampleCode5 d hd` (`deco5Eng.tex`
line 311). -/
lemma exampleCode5_finrank (d : ℕ) [NeZero d] (hd : 3 < d) :
    Module.finrank ℂ (exampleCode5 d hd).subspace = d :=
  (exampleCode5 d hd).finrank_subspace

/-- The stabilizer group of `exampleCode5 d hd` fixes precisely $\mathrm{span}_{\mathbb{C}}
\{|S\rangle\}$. -/
theorem exampleCode5_stabilizedSubspace_eq_span (d : ℕ) [NeZero d] (hd : 3 < d) :
    stabilizedSubspace d 5 (Set.range (exampleCode5 d hd).stabilizerGen) =
      Submodule.span ℂ {(exampleCode5 d hd).seed} :=
  stabilizedSubspace_exampleGens_eq_span d

/-- Membership characterization for the classical code $C = \{v_j \mid j \notin \{2, d-1\}\} \cup
\{a, b\}$ of `exampleCode5 d hd` (`deco5Eng.tex` lines 313 & 315). -/
theorem exampleCode5_classicalCode_iff (d : ℕ) [NeZero d] (hd : 3 < d) (c : Fin 5 → ZMod d) :
    c ∈ (exampleCode5 d hd).classicalCode ↔
      c = exampleWordVecA d ∨ c = exampleWordVecB d ∨
        ∃ j : ZMod d, j ≠ 2 ∧ j ≠ -1 ∧ c = exampleConstVec j := by
  rw [CWSCode.classicalCode_def]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, exampleCode5_classicalWord]
  exact mem_range_exampleWordZ_iff hd c

/-- **Classical nonadditivity (`deco5Eng.tex` line 311)**: for every $d > 3$, the classical code
$C$ associated with `exampleCode5 d hd` is not closed under addition:
$v_1 = (1, 1, 1, 1, 1) \in C$ satisfies $v_1 + v_1 = (2, 2, 2, 2, 2) \notin C$. -/
theorem exampleCode5_classicalCode_not_add_closed (d : ℕ) [NeZero d] (hd : 3 < d) :
    ∃ c₁ ∈ (exampleCode5 d hd).classicalCode, ∃ c₂ ∈ (exampleCode5 d hd).classicalCode,
      c₁ + c₂ ∉ (exampleCode5 d hd).classicalCode := by
  have hmem1 : exampleConstVec (1 : ZMod d) ∈ (exampleCode5 d hd).classicalCode := by
    rw [exampleCode5_classicalCode_iff]
    refine Or.inr (Or.inr ⟨1, fun h ↦ ?_, fun h ↦ ?_, rfl⟩)
    · have := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 d).mp (by linear_combination -h))
      omega
    · have h2 : (2 : ZMod d) = 0 := by linear_combination h
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 d).mp h2)
      omega
  refine ⟨exampleConstVec (1 : ZMod d), hmem1, exampleConstVec (1 : ZMod d), hmem1, ?_⟩
  have hsum : exampleConstVec (1 : ZMod d) + exampleConstVec (1 : ZMod d) =
      exampleConstVec (2 : ZMod d) := by
    ext k
    simp
    ring
  rw [hsum, exampleCode5_classicalCode_iff]
  rintro (hA | hB | ⟨j, hj2, _, hjEq⟩)
  · exact exampleConstVec_ne_A hd 2 hA
  · exact exampleConstVec_ne_B hd 2 hB
  · exact hj2 (congr_fun hjEq 0).symm

/-- **Quantum nonadditivity (`deco5Eng.tex` line 311)**: for every $d > 3$, the codeword space of
`exampleCode5 d hd` is not preserved by products of word operators: $w_1 |w_1\rangle$ is
orthogonal to the code subspace and therefore lies outside it. -/
theorem exampleCode5_wordOp_not_closed (d : ℕ) [NeZero d] (hd : 3 < d) :
    ∃ l₁ l₂ : Fin d,
      (exampleCode5 d hd).wordOp l₁ ((exampleCode5 d hd).codeword l₂) ∉
        (exampleCode5 d hd).subspace := by
  let Q := exampleCode5 d hd
  let l₁ : Fin d := ⟨1, by omega⟩
  refine ⟨l₁, l₁, ?_⟩
  have hl₁_vec : exampleWordZ d l₁ = exampleConstVec (1 : ZMod d) := by
    simp [exampleWordZ_def, l₁, show (1 : ℕ) ≠ d - 2 by omega, show (1 : ℕ) ≠ d - 1 by omega]
  have hprod : Q.wordOp l₁ (Q.codeword l₁) = pauliZVec (exampleConstVec (2 : ZMod d)) Q.seed := by
    rw [CWSCode.codeword_def]
    change (Q.wordOp l₁ * Q.wordOp l₁) Q.seed = _
    rw [exampleCode5_wordOp, pauliZVec_mul, hl₁_vec]
    congr 2
    ext k
    simp
    ring
  have horth : ∀ φ ∈ Q.subspace, ⟪pauliZVec (exampleConstVec (2 : ZMod d)) Q.seed, φ⟫_ℂ = 0 := by
    intro φ hφ
    rw [CWSCode.subspace_def] at hφ
    induction hφ using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨l, rfl⟩
      rw [CWSCode.codeword_def, exampleCode5_wordOp, exampleCode5_seed,
        inner_pauliZVec_exampleSeed_eq_ite]
      have hne : exampleConstVec (2 : ZMod d) ≠ exampleWordZ d l := by
        intro hEq
        have hmem : exampleConstVec (2 : ZMod d) ∈ Set.range (exampleWordZ d) := ⟨l, hEq.symm⟩
        rw [mem_range_exampleWordZ_iff hd] at hmem
        rcases hmem with hA | hB | ⟨j, hj2, _, hjEq⟩
        · exact exampleConstVec_ne_A hd 2 hA
        · exact exampleConstVec_ne_B hd 2 hB
        · exact hj2 (congr_fun hjEq 0).symm
      simp [hne]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
  intro hmem
  have hself := horth _ (hprod ▸ hmem)
  have hnorm : ⟪pauliZVec (exampleConstVec (2 : ZMod d)) Q.seed,
      pauliZVec (exampleConstVec (2 : ZMod d)) Q.seed⟫_ℂ = 1 := by
    rw [exampleCode5_seed, inner_pauliZVec_exampleSeed_eq_ite]
    simp
  rw [hnorm] at hself
  exact one_ne_zero hself

end ExampleCodeDefinition

section Weight1ErrorCorrection

/-- Canonical weight-1 Clifford vector centered at qudit $i \in \mathrm{Fin}\,5$ with neighbor
shift $r$ and central shift $h$: $(h e_i + r (e_{i+1} + e_{i-1})) \in (\mathrm{ZMod}\,d)^5$. -/
def exampleCliffordPattern {d : ℕ} (i : Fin 5) (r h : ZMod d) : Fin 5 → ZMod d :=
  fun k ↦ (if k = i then h else 0) + (if k = i + 1 ∨ k = i + 4 then r else 0)

/-- Unfolding identity for `exampleCliffordPattern`. -/
lemma exampleCliffordPattern_def {d : ℕ} (i : Fin 5) (r h : ZMod d) :
    exampleCliffordPattern i r h =
      fun k ↦ (if k = i then h else 0) + (if k = i + 1 ∨ k = i + 4 then r else 0) := rfl

/-- Coordinate evaluation of `exampleCliffordPattern`. -/
@[simp, grind =]
lemma exampleCliffordPattern_apply {d : ℕ} (i : Fin 5) (r h : ZMod d) (k : Fin 5) :
    exampleCliffordPattern i r h k =
      (if k = i then h else 0) + (if k = i + 1 ∨ k = i + 4 then r else 0) := rfl

/-- Additivity of `exampleCliffordPattern` in $(r, h)$ at fixed site $i$. -/
lemma add_exampleCliffordPattern {d : ℕ} (i : Fin 5) (r₁ h₁ r₂ h₂ : ZMod d) :
    exampleCliffordPattern i r₁ h₁ + exampleCliffordPattern i r₂ h₂ =
      exampleCliffordPattern i (r₁ + r₂) (h₁ + h₂) := by
  ext k
  simp only [Pi.add_apply, exampleCliffordPattern_apply]
  split_ifs
  all_goals ring

/-- Negation law for `exampleCliffordPattern`. -/
lemma neg_exampleCliffordPattern {d : ℕ} (i : Fin 5) (r h : ZMod d) :
    -exampleCliffordPattern i r h = exampleCliffordPattern i (-r) (-h) := by
  ext k
  simp only [Pi.neg_apply, exampleCliffordPattern_apply]
  split_ifs
  all_goals ring

/-- Scalar multiplication law for `exampleCliffordPattern`. -/
lemma smul_exampleCliffordPattern {d : ℕ} (c : ZMod d) (i : Fin 5) (r h : ZMod d) :
    c • exampleCliffordPattern i r h = exampleCliffordPattern i (c * r) (c * h) := by
  ext k
  simp only [Pi.smul_apply, smul_eq_mul, exampleCliffordPattern_apply]
  split_ifs
  all_goals ring

/-- Symplectic Clifford map $\mathrm{Cl}_S(Z_i^h X_i^r)$ for a weight-1 error on qudit $i$
equals `exampleCliffordPattern i (-r) h`. -/
lemma cliffordMap_example_single (d : ℕ) (i : Fin 5) (h r : ZMod d) :
    cliffordMap (exampleR d) (exampleT d) (Pi.single i h) (Pi.single i r) =
      exampleCliffordPattern i (-r) h := by
  ext k
  fin_cases i
  all_goals fin_cases k
  all_goals
    simp [cliffordMap_apply, Fin.sum_univ_five, exampleR_apply, exampleT_apply,
      exampleCliffordPattern_apply]

private lemma fin5_ne_add_one (i : Fin 5) : i ≠ i + 1 := by
  fin_cases i
  all_goals decide

private lemma fin5_ne_add_four (i : Fin 5) : i ≠ i + 4 := by
  fin_cases i
  all_goals decide

private lemma fin5_add_one_ne (i : Fin 5) : i + 1 ≠ i := by
  fin_cases i
  all_goals decide

/-- Zero characterization for `exampleCliffordPattern`. -/
lemma exampleCliffordPattern_eq_zero_iff {d : ℕ} (i : Fin 5) (r h : ZMod d) :
    exampleCliffordPattern i r h = 0 ↔ r = 0 ∧ h = 0 := by
  constructor
  · intro heq
    have hi := congr_fun heq i
    have hi1 := congr_fun heq (i + 1)
    have hne1 : i ≠ i + 1 := fin5_ne_add_one i
    have hne4 : i ≠ i + 4 := fin5_ne_add_four i
    have hne10 : i + 1 ≠ i := fin5_add_one_ne i
    simp only [exampleCliffordPattern_apply, Pi.zero_apply, ↓reduceIte, hne1, hne4, or_self,
      add_zero, hne10, true_or, zero_add] at hi hi1
    exact ⟨hi1, hi⟩
  · rintro ⟨rfl, rfl⟩
    ext k
    simp

/-- Uniqueness characterization for `exampleCliffordPattern`. -/
lemma exampleCliffordPattern_eq_iff {d : ℕ} {i₁ i₂ : Fin 5} {r₁ h₁ r₂ h₂ : ZMod d}
    (heq : exampleCliffordPattern i₁ r₁ h₁ = exampleCliffordPattern i₂ r₂ h₂) :
    (i₁ = i₂ ∧ r₁ = r₂ ∧ h₁ = h₂) ∨ (r₁ = 0 ∧ h₁ = 0 ∧ r₂ = 0 ∧ h₂ = 0) := by
  by_cases hi : i₁ = i₂
  · subst hi
    left
    have hA := congr_fun heq i₁
    have hB := congr_fun heq (i₁ + 1)
    have hne1 : i₁ ≠ i₁ + 1 := fin5_ne_add_one i₁
    have hne4 : i₁ ≠ i₁ + 4 := fin5_ne_add_four i₁
    have hne10 : i₁ + 1 ≠ i₁ := fin5_add_one_ne i₁
    simp only [exampleCliffordPattern_apply, ↓reduceIte, hne1, hne4, or_self, add_zero, hne10,
      true_or, zero_add] at hA hB
    exact ⟨rfl, hB, hA⟩
  · right
    have hk : ∀ k : Fin 5,
        exampleCliffordPattern i₁ r₁ h₁ k = exampleCliffordPattern i₂ r₂ h₂ k :=
      fun k ↦ congr_fun heq k
    fin_cases i₁
    all_goals fin_cases i₂
    all_goals
      first
      | exact absurd rfl hi
      | (have h0 := hk 0
         have h1 := hk 1
         have h2 := hk 2
         have h3 := hk 3
         have h4 := hk 4
         simp only [Fin.isValue, exampleCliffordPattern_apply] at h0 h1 h2 h3 h4
         simp_all)

/-- The 15-pattern classical Clifford image $\mathrm{Cl}_S(\mathcal{E})$ of all weight-1 errors
(`deco5Eng.tex` lines 316–323). -/
def exampleCliffordWeight1Set (d : ℕ) : Set (Fin 5 → ZMod d) :=
  { v | (∃ r : ZMod d,
          v = ![r, 0, 0, 0, 0] ∨ v = ![0, r, 0, 0, 0] ∨ v = ![0, 0, r, 0, 0] ∨
          v = ![0, 0, 0, r, 0] ∨ v = ![0, 0, 0, 0, r] ∨ v = ![r, 0, 0, r, 0] ∨
          v = ![0, r, 0, 0, r] ∨ v = ![r, 0, r, 0, 0] ∨ v = ![0, r, 0, r, 0] ∨
          v = ![0, 0, r, 0, r]) ∨
        (∃ r h : ZMod d, h ≠ 0 ∧
          (v = ![0, 0, r, h, r] ∨ v = ![r, 0, 0, r, h] ∨ v = ![h, r, 0, 0, r] ∨
           v = ![r, h, r, 0, 0] ∨ v = ![0, r, h, r, 0])) }

/-- Unfolding identity for `exampleCliffordWeight1Set`. -/
lemma exampleCliffordWeight1Set_def (d : ℕ) :
    exampleCliffordWeight1Set d =
      { v | (∃ r : ZMod d,
              v = ![r, 0, 0, 0, 0] ∨ v = ![0, r, 0, 0, 0] ∨ v = ![0, 0, r, 0, 0] ∨
              v = ![0, 0, 0, r, 0] ∨ v = ![0, 0, 0, 0, r] ∨ v = ![r, 0, 0, r, 0] ∨
              v = ![0, r, 0, 0, r] ∨ v = ![r, 0, r, 0, 0] ∨ v = ![0, r, 0, r, 0] ∨
              v = ![0, 0, r, 0, r]) ∨
            (∃ r h : ZMod d, h ≠ 0 ∧
              (v = ![0, 0, r, h, r] ∨ v = ![r, 0, 0, r, h] ∨ v = ![h, r, 0, 0, r] ∨
               v = ![r, h, r, 0, 0] ∨ v = ![0, r, h, r, 0])) } := rfl

private lemma eq_of_fin5_coords {d : ℕ} {v w : Fin 5 → ZMod d}
    (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) (h3 : v 3 = w 3) (h4 : v 4 = w 4) :
    v = w := by
  ext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- Equivalence between the 15-pattern set `exampleCliffordWeight1Set d` and parameterized
weight-1 Clifford vectors `exampleCliffordPattern i r h`. -/
@[simp, grind =]
lemma mem_exampleCliffordWeight1Set_iff (d : ℕ) (v : Fin 5 → ZMod d) :
    v ∈ exampleCliffordWeight1Set d ↔
      ∃ (i : Fin 5) (r h : ZMod d), v = exampleCliffordPattern i r h := by
  constructor
  · rintro (⟨r, h⟩ | ⟨r, h, _, hpat⟩)
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, 0, r, eq_of_fin5_coords (by simp) (by simp) (by simp) (by simp) (by simp)⟩
      · exact ⟨1, 0, r, eq_of_fin5_coords (by simp) (by simp) (by simp) (by simp) (by simp)⟩
      · exact ⟨2, 0, r, eq_of_fin5_coords (by simp) (by simp) (by simp) (by simp) (by simp)⟩
      · exact ⟨3, 0, r, eq_of_fin5_coords (by simp) (by simp) (by simp) (by simp) (by simp)⟩
      · exact ⟨4, 0, r, eq_of_fin5_coords (by simp) (by simp) (by simp) (by simp) (by simp)⟩
      · exact ⟨4, r, 0, eq_of_fin5_coords (by simp) (by simp) (by simp) (by simp) (by simp)⟩
      · exact ⟨0, r, 0, eq_of_fin5_coords (by simp) (by simp) (by simp) (by simp) (by simp)⟩
      · exact ⟨1, r, 0, eq_of_fin5_coords (by simp) (by simp) (by simp) (by simp) (by simp)⟩
      · exact ⟨2, r, 0, eq_of_fin5_coords (by simp) (by simp) (by simp) (by simp) (by simp)⟩
      · exact ⟨3, r, 0, eq_of_fin5_coords (by simp) (by simp) (by simp) (by simp) (by simp)⟩
    · rcases hpat with rfl | rfl | rfl | rfl | rfl
      · exact ⟨3, r, h, eq_of_fin5_coords (by simp) (by simp) (by simp) (by simp) (by simp)⟩
      · exact ⟨4, r, h, eq_of_fin5_coords (by simp) (by simp) (by simp) (by simp) (by simp)⟩
      · exact ⟨0, r, h, eq_of_fin5_coords (by simp) (by simp) (by simp) (by simp) (by simp)⟩
      · exact ⟨1, r, h, eq_of_fin5_coords (by simp) (by simp) (by simp) (by simp) (by simp)⟩
      · exact ⟨2, r, h, eq_of_fin5_coords (by simp) (by simp) (by simp) (by simp) (by simp)⟩
  · rintro ⟨i, r, h, rfl⟩
    by_cases hh : h = 0
    · subst hh
      left
      refine ⟨r, ?_⟩
      fin_cases i
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (eq_of_fin5_coords (by simp) (by simp) (by simp) (by simp) (by simp))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (eq_of_fin5_coords (by simp) (by simp) (by simp) (by simp) (by simp)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (eq_of_fin5_coords (by simp) (by simp) (by simp) (by simp) (by simp))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (eq_of_fin5_coords (by simp) (by simp) (by simp) (by simp) (by simp))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (eq_of_fin5_coords (by simp) (by simp) (by simp) (by simp) (by simp)))))))
    · right
      refine ⟨r, h, hh, ?_⟩
      fin_cases i
      · exact Or.inr (Or.inr (Or.inl
          (eq_of_fin5_coords (by simp) (by simp) (by simp) (by simp) (by simp))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          (eq_of_fin5_coords (by simp) (by simp) (by simp) (by simp) (by simp)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          (eq_of_fin5_coords (by simp) (by simp) (by simp) (by simp) (by simp)))))
      · exact Or.inl
          (eq_of_fin5_coords (by simp) (by simp) (by simp) (by simp) (by simp))
      · exact Or.inr (Or.inl
          (eq_of_fin5_coords (by simp) (by simp) (by simp) (by simp) (by simp)))

/-- Image characterization of `exampleCliffordWeight1Set`: a vector lies in
$\mathrm{Cl}_S(\mathcal{E})$ if and only if it is $\mathrm{Cl}_S(Z_i^h X_i^r)$ for some
weight-1 exponent pair on qudit $i$. -/
theorem mem_exampleCliffordWeight1Set_iff_cliffordMap (d : ℕ) (v : Fin 5 → ZMod d) :
    v ∈ exampleCliffordWeight1Set d ↔
      ∃ (i : Fin 5) (h r : ZMod d),
        v = cliffordMap (exampleR d) (exampleT d) (Pi.single i h) (Pi.single i r) := by
  rw [mem_exampleCliffordWeight1Set_iff]
  exact ⟨fun ⟨i, r, h, heq⟩ ↦ ⟨i, h, -r, heq.trans (by rw [cliffordMap_example_single, neg_neg])⟩,
    fun ⟨i, h, r, heq⟩ ↦ ⟨i, -r, h, heq.trans (cliffordMap_example_single d i h r)⟩⟩

/-- Zero vector belongs to `exampleCliffordWeight1Set`. -/
lemma zero_mem_exampleCliffordWeight1Set (d : ℕ) :
    (0 : Fin 5 → ZMod d) ∈ exampleCliffordWeight1Set d :=
  (mem_exampleCliffordWeight1Set_iff d 0).mpr
    ⟨0, 0, 0, ((exampleCliffordPattern_eq_zero_iff 0 0 0).mpr ⟨rfl, rfl⟩).symm⟩

/-- Closure of `exampleCliffordWeight1Set` under negation. -/
lemma neg_mem_exampleCliffordWeight1Set {d : ℕ} {v : Fin 5 → ZMod d}
    (hv : v ∈ exampleCliffordWeight1Set d) : -v ∈ exampleCliffordWeight1Set d := by
  rw [mem_exampleCliffordWeight1Set_iff] at hv ⊢
  rcases hv with ⟨i, r, h, rfl⟩
  exact ⟨i, -r, -h, neg_exampleCliffordPattern i r h⟩

/-- Weight-1 quantum error set $\mathcal{E}$ on five $d$-ary qudits, consisting of all scaled
Pauli operators $\alpha Z_i^h X_i^r$ acting on at most one qudit $i \in \mathrm{Fin}\,5$
(including $I$ when $h = r = 0$, `deco5Eng.tex` line 313). -/
def weight1ErrorSet (d : ℕ) : Set (QuditSpace d 5 →ₗ[ℂ] QuditSpace d 5) :=
  { E | ∃ (α : ℂ) (i : Fin 5) (h r : ZMod d), E = pauliOp α (Pi.single i h) (Pi.single i r) }

/-- Unfolding identity for `weight1ErrorSet`. -/
lemma weight1ErrorSet_def (d : ℕ) :
    weight1ErrorSet d =
      { E | ∃ (α : ℂ) (i : Fin 5) (h r : ZMod d),
        E = pauliOp α (Pi.single i h) (Pi.single i r) } := rfl

/-- Membership characterization for `weight1ErrorSet`. -/
@[simp, grind =]
lemma mem_weight1ErrorSet_iff (d : ℕ) (E : QuditSpace d 5 →ₗ[ℂ] QuditSpace d 5) :
    E ∈ weight1ErrorSet d ↔
      ∃ (α : ℂ) (i : Fin 5) (h r : ZMod d), E = pauliOp α (Pi.single i h) (Pi.single i r) :=
  Iff.rfl

/-- The identity operator belongs to `weight1ErrorSet d`. -/
lemma one_mem_weight1ErrorSet (d : ℕ) :
    (1 : QuditSpace d 5 →ₗ[ℂ] QuditSpace d 5) ∈ weight1ErrorSet d :=
  ⟨1, 0, 0, 0, by simp⟩

/-- Every single-qudit error $X_i^r Z_i^h$ belongs to `weight1ErrorSet d`. -/
lemma pauliXVec_mul_pauliZVec_single_mem_weight1ErrorSet (d : ℕ) [NeZero d] (i : Fin 5)
    (r h : ZMod d) :
    pauliXVec (Pi.single i r) * pauliZVec (Pi.single i h) ∈ weight1ErrorSet d := by
  rw [pauliXVec_mul_pauliZVec]
  exact ⟨_, i, h, r, rfl⟩

private lemma exists_triple_sum_eq_of_eq_pattern_add {d : ℕ}
    {y : Fin 5 → ZMod d} (hy : ∀ k : Fin 5, y k ≠ 0)
    {i₁ i₂ : Fin 5} {r₁ h₁ r₂ h₂ : ZMod d}
    (heq : y = exampleCliffordPattern i₁ r₁ h₁ + exampleCliffordPattern i₂ r₂ h₂) :
    ∃ p : Fin 5, y (p + 4) + y (p + 3) = y (p + 1) := by
  have hy0 : ∀ k : Fin 5, y k =
      exampleCliffordPattern i₁ r₁ h₁ k + exampleCliffordPattern i₂ r₂ h₂ k :=
    fun k ↦ congr_fun heq k
  fin_cases i₁
  all_goals fin_cases i₂
  all_goals
    first
    | (refine absurd ?_ (hy 0)
       simp [hy0]
       done)
    | (refine absurd ?_ (hy 1)
       simp [hy0]
       done)
    | (refine absurd ?_ (hy 2)
       simp [hy0]
       done)
    | (refine absurd ?_ (hy 3)
       simp [hy0]
       done)
    | (refine absurd ?_ (hy 4)
       simp [hy0]
       done)
    | (refine ⟨0, ?_⟩
       simp [hy0, add_comm]
       done)
    | (refine ⟨1, ?_⟩
       simp [hy0, add_comm]
       done)
    | (refine ⟨2, ?_⟩
       simp [hy0, add_comm]
       done)
    | (refine ⟨3, ?_⟩
       simp [hy0, add_comm]
       done)
    | (refine ⟨4, ?_⟩
       simp [hy0, add_comm])

private lemma fin5_triple_cases {α : Type*} [Add α] (y : Fin 5 → α) (p : Fin 5)
    (h : y (p + 4) + y (p + 3) = y (p + 1)) :
    (y 4 + y 3 = y 1) ∨ (y 0 + y 4 = y 2) ∨ (y 1 + y 0 = y 3) ∨
      (y 2 + y 1 = y 4) ∨ (y 3 + y 2 = y 0) := by
  fin_cases p
  all_goals tauto

private lemma exampleCode5_dist_const_const {d : ℕ} {j₁ j₂ : ZMod d} (hne : j₁ ≠ j₂)
    {i₁ i₂ : Fin 5} {r₁ h₁ r₂ h₂ : ZMod d} :
    exampleConstVec j₁ - exampleConstVec j₂ ≠
      exampleCliffordPattern i₁ r₁ h₁ + exampleCliffordPattern i₂ r₂ h₂ := by
  intro heq
  have hy : ∀ k : Fin 5, (exampleConstVec j₁ - exampleConstVec j₂) k ≠ 0 := fun k hk ↦ by
    simp only [Pi.sub_apply, exampleConstVec_apply] at hk
    exact hne (sub_eq_zero.mp hk)
  rcases exists_triple_sum_eq_of_eq_pattern_add hy heq with ⟨p, hp⟩
  simp only [Pi.sub_apply, exampleConstVec_apply] at hp
  exact hne (sub_eq_zero.mp (by linear_combination hp))

private lemma exampleCode5_dist_a_b {d : ℕ} (hd : 3 < d)
    {i₁ i₂ : Fin 5} {r₁ h₁ r₂ h₂ : ZMod d} :
    exampleWordVecA d - exampleWordVecB d ≠
      exampleCliffordPattern i₁ r₁ h₁ + exampleCliffordPattern i₂ r₂ h₂ := by
  intro heq
  have h3 := three_ne_zero_zmod hd
  have hy : ∀ k : Fin 5, (exampleWordVecA d - exampleWordVecB d) k ≠ 0 := fun k hk ↦ by
    simp only [Pi.sub_apply, exampleWordVecA_apply, exampleWordVecB_apply] at hk
    split_ifs at hk
    · exact h3 (by linear_combination hk)
    · exact h3 (by linear_combination -hk)
  rcases exists_triple_sum_eq_of_eq_pattern_add hy heq with ⟨p, hp⟩
  rcases fin5_triple_cases (exampleWordVecA d - exampleWordVecB d) p hp with
    h | h | h | h | h
  all_goals
    simp only [Pi.sub_apply, exampleWordVecA_apply, exampleWordVecB_apply, Fin.isValue,
      Fin.reduceEq, or_self, or_true, true_or, ite_true, ite_false] at h
  all_goals
    first
    | exact h3 (by linear_combination h)
    | exact h3 (by linear_combination -h)

private lemma exampleCode5_dist_a_const {d : ℕ} {j : ZMod d} (hj2 : j ≠ 2) (hjNeg : j ≠ -1)
    {i₁ i₂ : Fin 5} {r₁ h₁ r₂ h₂ : ZMod d} :
    exampleWordVecA d - exampleConstVec j ≠
      exampleCliffordPattern i₁ r₁ h₁ + exampleCliffordPattern i₂ r₂ h₂ := by
  intro heq
  have h2j : (2 : ZMod d) - j ≠ 0 := fun h ↦ hj2 (sub_eq_zero.mp h).symm
  have hnj : (-1 : ZMod d) - j ≠ 0 := fun h ↦ hjNeg (sub_eq_zero.mp h).symm
  have hy : ∀ k : Fin 5, (exampleWordVecA d - exampleConstVec j) k ≠ 0 := fun k hk ↦ by
    simp only [Pi.sub_apply, exampleWordVecA_apply, exampleConstVec_apply] at hk
    split_ifs at hk
    · exact h2j hk
    · exact hnj hk
  rcases exists_triple_sum_eq_of_eq_pattern_add hy heq with ⟨p, hp⟩
  rcases fin5_triple_cases (exampleWordVecA d - exampleConstVec j) p hp with
    h | h | h | h | h
  all_goals
    simp only [Pi.sub_apply, exampleWordVecA_apply, exampleConstVec_apply, Fin.isValue,
      Fin.reduceEq, or_self, or_true, true_or, ite_true, ite_false] at h
  all_goals
    first
    | exact h2j (by linear_combination h)
    | exact hnj (by linear_combination h)

private lemma neg_eq_pattern_add {d : ℕ} {c₁ c₂ : Fin 5 → ZMod d}
    {i₁ i₂ : Fin 5} {r₁ h₁ r₂ h₂ : ZMod d}
    (h : c₁ - c₂ = exampleCliffordPattern i₁ r₁ h₁ + exampleCliffordPattern i₂ r₂ h₂) :
    c₂ - c₁ = exampleCliffordPattern i₁ (-r₁) (-h₁) + exampleCliffordPattern i₂ (-r₂) (-h₂) := by
  rw [← neg_sub c₁ c₂, h, neg_add, neg_exampleCliffordPattern, neg_exampleCliffordPattern]

private lemma const_sub_b_eq {d : ℕ} (j : ZMod d) :
    exampleConstVec j - exampleWordVecB d = exampleWordVecA d - exampleConstVec (1 - j) := by
  ext k
  simp only [Pi.sub_apply, exampleConstVec_apply, exampleWordVecB_apply, exampleWordVecA_apply]
  split_ifs
  all_goals ring

/-- **Classical distance property (`deco5Eng.tex` line 324)**: for all $d > 3$, distinct
classical codewords $c_1 \ne c_2$ in $C$ satisfy $c_1 - c_2 \ne e_1 + e_2$ for all
$e_1, e_2 \in \mathrm{Cl}_S(\mathcal{E})$. -/
theorem exampleCode5_classical_distance {d : ℕ} [NeZero d] (hd : 3 < d)
    {l₁ l₂ : Fin d} (hne : l₁ ≠ l₂)
    {e₁ e₂ : Fin 5 → ZMod d}
    (he₁ : e₁ ∈ exampleCliffordWeight1Set d) (he₂ : e₂ ∈ exampleCliffordWeight1Set d) :
    (exampleCode5 d hd).classicalWord l₁ - (exampleCode5 d hd).classicalWord l₂ ≠ e₁ + e₂ := by
  rw [mem_exampleCliffordWeight1Set_iff] at he₁ he₂
  rcases he₁ with ⟨i₁, r₁, h₁, rfl⟩
  rcases he₂ with ⟨i₂, r₂, h₂, rfl⟩
  rw [exampleCode5_classicalWord, exampleCode5_classicalWord]
  have hc₁ : exampleWordZ d l₁ ∈ Set.range (exampleWordZ d) := Set.mem_range_self l₁
  have hc₂ : exampleWordZ d l₂ ∈ Set.range (exampleWordZ d) := Set.mem_range_self l₂
  have hcne : exampleWordZ d l₁ ≠ exampleWordZ d l₂ :=
    fun h ↦ hne (exampleWordZ_injective hd h)
  rw [mem_range_exampleWordZ_iff hd] at hc₁ hc₂
  rcases hc₁ with h1A | h1B | ⟨j₁, hj12, hj1N, h1C⟩
  all_goals rcases hc₂ with h2A | h2B | ⟨j₂, hj22, hj2N, h2C⟩
  · exact absurd (h1A.trans h2A.symm) hcne
  · rw [h1A, h2B]
    exact exampleCode5_dist_a_b hd
  · rw [h1A, h2C]
    exact exampleCode5_dist_a_const hj22 hj2N
  · rw [h1B, h2A]
    exact fun h ↦ exampleCode5_dist_a_b hd (neg_eq_pattern_add h)
  · exact absurd (h1B.trans h2B.symm) hcne
  · rw [h1B, h2C]
    intro h
    have h' := neg_eq_pattern_add h
    rw [const_sub_b_eq] at h'
    exact exampleCode5_dist_a_const (fun hEq ↦ hj2N (by linear_combination -hEq))
      (fun hEq ↦ hj22 (by linear_combination -hEq)) h'
  · rw [h1C, h2A]
    exact fun h ↦ exampleCode5_dist_a_const hj12 hj1N (neg_eq_pattern_add h)
  · rw [h1C, h2B, const_sub_b_eq]
    exact exampleCode5_dist_a_const (fun hEq ↦ hj1N (by linear_combination -hEq))
      (fun hEq ↦ hj12 (by linear_combination -hEq))
  · rw [h1C, h2C] at hcne ⊢
    exact exampleCode5_dist_const_const (fun hEq ↦ hcne (congr_arg exampleConstVec hEq))

/-- **Weight-1 quantum error correction (`deco5Eng.tex` lines 313 & 324)**: for all $d > 3$,
the $((5, d, 3))_d$ CWS code `exampleCode5 d hd` corrects all weight-1 quantum errors. -/
theorem exampleCode5_corrects_weight1 (d : ℕ) [NeZero d] (hd : 3 < d) :
    CorrectsErrors (exampleCode5 d hd).subspace (weight1ErrorSet d) := by
  let Q := exampleCode5 d hd
  rintro E₁ hE₁ E₂ hE₂
  rcases hE₁ with ⟨α₁, i₁, h₁, r₁, rfl⟩
  rcases hE₂ with ⟨α₂, i₂, h₂, r₂, rfl⟩
  rw [correctsPair_iff, pauliOp_adjoint, pauliOp_mul]
  set v : Fin 5 → ZMod d := -Pi.single i₁ h₁ + Pi.single i₂ h₂
  set u : Fin 5 → ZMod d := -Pi.single i₁ r₁ + Pi.single i₂ r₂
  by_cases hcl : cliffordMap Q.r Q.t v u = 0
  · have hpat : exampleCliffordPattern i₁ (-r₁) h₁ = exampleCliffordPattern i₂ (-r₂) h₂ := by
      have hv : Pi.single i₂ h₂ - Pi.single i₁ h₁ = v := sub_eq_neg_add _ _
      have hu : Pi.single i₂ r₂ - Pi.single i₁ r₁ = u := sub_eq_neg_add _ _
      have hsub : cliffordMap (exampleR d) (exampleT d) (Pi.single i₂ h₂) (Pi.single i₂ r₂) -
          cliffordMap (exampleR d) (exampleT d) (Pi.single i₁ h₁) (Pi.single i₁ r₁) = 0 := by
        rw [← cliffordMap_sub, hv, hu]
        exact hcl
      rw [cliffordMap_example_single, cliffordMap_example_single, sub_eq_zero] at hsub
      exact hsub.symm
    have huv : v = 0 ∧ u = 0 := by
      rcases exampleCliffordPattern_eq_iff hpat with ⟨rfl, hr, rfl⟩ | ⟨hr1, hh1, hr2, hh2⟩
      · have hr' : r₁ = r₂ := neg_inj.mp hr
        subst hr'
        exact ⟨neg_add_cancel _, neg_add_cancel _⟩
      · have hr1' : r₁ = 0 := neg_eq_zero.mp hr1
        have hr2' : r₂ = 0 := neg_eq_zero.mp hr2
        refine ⟨?_, ?_⟩
        · ext k
          simp [v, hh1, hh2]
        · ext k
          simp [u, hr1', hr2']
    rw [huv.1, huv.2, pauliOp_def, pauliZVec_zero, pauliXVec_zero, mul_one]
    exact ⟨_, fun _ _ ↦ inner_smul_right _ _ _⟩
  · refine Q.detectsError_of_cliffordMap _ v u hcl fun l₁ l₂ hne heq ↦ ?_
    have he1 : cliffordMap (exampleR d) (exampleT d) (Pi.single i₁ (-h₁)) (Pi.single i₁ (-r₁)) ∈
        exampleCliffordWeight1Set d :=
      (mem_exampleCliffordWeight1Set_iff_cliffordMap d _).mpr ⟨i₁, -h₁, -r₁, rfl⟩
    have he2 : cliffordMap (exampleR d) (exampleT d) (Pi.single i₂ h₂) (Pi.single i₂ r₂) ∈
        exampleCliffordWeight1Set d :=
      (mem_exampleCliffordWeight1Set_iff_cliffordMap d _).mpr ⟨i₂, h₂, r₂, rfl⟩
    have hsum : cliffordMap Q.r Q.t v u =
        cliffordMap (exampleR d) (exampleT d) (Pi.single i₁ (-h₁)) (Pi.single i₁ (-r₁)) +
          cliffordMap (exampleR d) (exampleT d) (Pi.single i₂ h₂) (Pi.single i₂ r₂) := by
      have hv : v = Pi.single i₁ (-h₁) + Pi.single i₂ h₂ := by
        ext k
        by_cases hk : k = i₁
        all_goals simp [v, hk]
      have hu : u = Pi.single i₁ (-r₁) + Pi.single i₂ r₂ := by
        ext k
        by_cases hk : k = i₁
        all_goals simp [u, hk]
      change cliffordMap (exampleR d) (exampleT d) v u = _
      rw [hv, hu, cliffordMap_add]
    exact exampleCode5_classical_distance hd hne he1 he2 (heq.trans hsum)

end Weight1ErrorCorrection

end Papers.arxiv_1204_2218
