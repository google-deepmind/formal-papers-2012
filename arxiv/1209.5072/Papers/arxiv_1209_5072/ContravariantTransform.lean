module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "The Real and Complex
   Techniques in Harmonic Analysis from the Point of View of Covariant Transform",
   arXiv:1209.5072v4, https://arxiv.org/abs/1209.5072. Original paper copyright (c) 2012-2014 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1209_5072.BeyondAdmissibility

/-!
# The Contravariant Transform, Invariant Pairings, Maximal Functions, and Atomic Decomposition

This module formalizes Section 5 of Vladimir V. Kisil, *The Real and Complex Techniques in Harmonic
Analysis from the Point of View of Covariant Transform* (`arXiv:1209.5072v4`).

## Main declarations

* `Papers.arxiv_1209_5072.IsLeftInvariantPairing`,
  `Papers.arxiv_1209_5072.contravariantTransform`: left-invariant pairings on function spaces
  over $G$ (Eq. (5.2)) and the contravariant transform $\mathcal{M}_{w_0}^\rho$ (Definition 5.2,
  Eq. (5.3)).
* `Papers.arxiv_1209_5072.haarPairing`, `Papers.arxiv_1209_5072.inverseWaveletBochner`:
  Haar integration pairing and the Bochner wavelet reconstruction integral (Example 5.3,
  Eqs. (5.4)–(5.5)).
* `Papers.arxiv_1209_5072.hardyPairingAff`: boundary Hardy pairing
  $\lim_{a \to 0^+} \int_{\mathbb{R}} f_1(a, b) f_2(a, b)\,\frac{db}{a}$ on `AffGroup` and its
  left-invariance (Example 5.4, Eq. (5.6)).
* `Papers.arxiv_1209_5072.supPairing`, `Papers.arxiv_1209_5072.verticalReconVec`,
  `Papers.arxiv_1209_5072.nontangentialReconVec`, `Papers.arxiv_1209_5072.verticalMaximalAff`,
  `Papers.arxiv_1209_5072.nontangentialMaximalAff`: $L^\infty$ supremum pairing and realization
  of vertical and non-tangential maximal functions as contravariant transforms (Example 5.5,
  Eqs. (5.7)–(5.10)).
* `Papers.arxiv_1209_5072.hardySupPairingAffNN`,
  `Papers.arxiv_1209_5072.hardySupSupportPairingAff`,
  `Papers.arxiv_1209_5072.nontangentialConeFilter`,
  `Papers.arxiv_1209_5072.normalUpperLimitAff`,
  `Papers.arxiv_1209_5072.nontangentialUpperLimitAff`,
  `Papers.arxiv_1209_5072.hardySupPairingAffNN_indicator_eq_hardySupSupportPairingAff`:
  Hardy-infinity upper-limit pairings, normal and non-tangential upper limits, coincidence on
  non-negative functions, and domination by `supPairing` (Example 5.6, Eqs. (5.11)–(5.13)).
* `Papers.arxiv_1209_5072.extendedContravariantTransform`,
  `Papers.arxiv_1209_5072.IsNucleus`, `Papers.arxiv_1209_5072.IsHardyAtom`,
  `Papers.arxiv_1209_5072.atomicDecomposition_summable`: extended contravariant transform over
  reconstructing families, nuclei, Hardy atoms, and atomic series decomposition (Definitions
  5.7–5.8 and Example 5.9).

## Source correspondence

* Section 5 (`epal-real-complex-tech.tex:1399-1779`): Remark 5.1, Definition 5.2, Examples
  5.3–5.6, Definitions 5.7–5.8, and Example 5.9.

See `README.md` (Formalization Notes) for discussion of the non-negative and support-masked
upper-limit pairings in Example 5.6.
-/

public section

noncomputable section

namespace Papers.arxiv_1209_5072

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real FourierTransform ComplexConjugate InnerProductSpace

/-! ### Section 5.1: Left-Invariant Pairings and Definition 5.2 -/

/-- **Left-invariant pairing (`\label{eq:invariance-pairing}`)**: A pairing $P : (G \to U_1) \to
(G \to U_2) \to W$ is invariant under simultaneous left shifts `leftRegularFun g`. -/
def IsLeftInvariantPairing {G U₁ U₂ W : Type*} [Group G]
    (P : (G → U₁) → (G → U₂) → W) : Prop :=
  ∀ (g : G) (f₁ : G → U₁) (f₂ : G → U₂),
    P (leftRegularFun g f₁) (leftRegularFun g f₂) = P f₁ f₂

theorem isLeftInvariantPairing_def {G U₁ U₂ W : Type*} [Group G]
    (P : (G → U₁) → (G → U₂) → W) :
    IsLeftInvariantPairing P ↔
      ∀ (g : G) (f₁ : G → U₁) (f₂ : G → U₂),
        P (leftRegularFun g f₁) (leftRegularFun g f₂) = P f₁ f₂ :=
  Iff.rfl

/-- Remark 5.1(3) (`epal-real-complex-tech.tex:1441-1445`): Any left-invariant functional $l$ on
functions over $G$ induces a left-invariant pairing
$(f_1, f_2) \mapsto l(h \mapsto f_1(h) f_2(h))$. -/
theorem isLeftInvariantPairing_of_invariant_functional {G R W : Type*} [Group G] [Mul R]
    {l : (G → R) → W} (hl : ∀ (g : G) (u : G → R), l (leftRegularFun g u) = l u) :
    IsLeftInvariantPairing (fun f₁ f₂ : G → R ↦ l fun h ↦ f₁ h * f₂ h) := by
  intro g f₁ f₂
  have heq : (fun h : G ↦ leftRegularFun g f₁ h * leftRegularFun g f₂ h) =
      leftRegularFun g (fun h : G ↦ f₁ h * f₂ h) := by
    ext h; simp [leftRegularFun_apply]
  dsimp only
  rw [heq]
  exact hl g fun h ↦ f₁ h * f₂ h

/-- **Definition 5.2 (`\label{de:admissible}`, `\label{eq:inv-cov-trans}`)**: Given a pairing
$P : L \to (G \to V) \to W$, a representation $\rho : G \to V \to V$, and a reconstructing vector
$w_0 \in V$, the **contravariant transform**
$\mathcal{M}_{w_0}^\rho(f) = P(f, g \mapsto \rho(g) w_0)$. -/
def contravariantTransform {G L V W : Type*} (P : L → (G → V) → W) (ρ : G → V → V) (w₀ : V)
    (f : L) : W :=
  P f fun g ↦ ρ g w₀

theorem contravariantTransform_def {G L V W : Type*} (P : L → (G → V) → W) (ρ : G → V → V)
    (w₀ : V) (f : L) :
    contravariantTransform P ρ w₀ f = P f fun g ↦ ρ g w₀ := by rfl

/-! ### Section 5.2: Example 5.3 and Example 5.4 — Haar and Hardy Pairings -/

/-- **Example 5.3 (`\label{ex:Haar-pairing}`, `\label{eq:haar-pairing}`)**: Haar integration pairing
$\langle f_1, f_2 \rangle = \int_G f_1(g) f_2(g)\,d\mu(g)$ with respect to a left Haar measure. -/
def haarPairing {G : Type*} [MeasurableSpace G] (μ : Measure G) (f₁ f₂ : G → ℂ) : ℂ :=
  ∫ g, f₁ g * f₂ g ∂μ

theorem isLeftInvariantPairing_haarPairing {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] :
    IsLeftInvariantPairing (haarPairing μ) := by
  intro g f₁ f₂
  unfold haarPairing
  simp_rw [leftRegularFun_apply]
  exact integral_mul_left_eq_self (fun h : G ↦ f₁ h * f₂ h) g⁻¹

/-- **Wavelet reconstruction formula (`\label{eq:wavelet-reconstruction}`)**: Bochner integral
$\mathcal{M}_{w_0}^\rho f = \int_G f(g) \rho(g) w_0\,d\mu(g)$. -/
def inverseWaveletBochner {G V : Type*} [MeasurableSpace G] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedSpace ℂ V] (μ : Measure G) (ρ : G → V → V) (w₀ : V)
    (f : G → ℂ) : V :=
  ∫ g, f g • ρ g w₀ ∂μ

theorem inverseWaveletBochner_def {G V : Type*} [MeasurableSpace G] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedSpace ℂ V] (μ : Measure G) (ρ : G → V → V) (w₀ : V)
    (f : G → ℂ) :
    inverseWaveletBochner μ ρ w₀ f = ∫ g, f g • ρ g w₀ ∂μ := by rfl

/-- **Example 5.4 (`\label{eq:hardy-pairing}`)**: Boundary Hardy pairing on `AffGroup`,
$\langle f_1, f_2 \rangle_H = \lim_{a \to 0^+} \int_{\mathbb{R}} f_1(a, b) f_2(a, b)\,db / a$. -/
def hardyPairingAff (f₁ f₂ : AffGroup → ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun a : ℝ ↦
    if ha : 0 < a then ∫ b : ℝ, (f₁ ⟨a, ha, b⟩ * f₂ ⟨a, ha, b⟩) / (a : ℂ) else 0

private lemma map_div_scale_nhdsWithin_Ioi (c : ℝ) (hc : 0 < c) :
    Filter.map (fun a : ℝ ↦ a / c) (𝓝[>] (0 : ℝ)) = 𝓝[>] (0 : ℝ) := by
  refine le_antisymm ?_ ?_
  · change Tendsto (fun a : ℝ ↦ a / c) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ))
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Tendsto (fun a : ℝ ↦ a / c) (𝓝 0) (𝓝 (0 / c)) := tendsto_id.div_const c
      simpa using hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact div_pos ha hc
  · have h1 : Tendsto (fun y : ℝ ↦ y * c) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : Tendsto (fun y : ℝ ↦ y * c) (𝓝 0) (𝓝 (0 * c)) :=
          tendsto_id.mul_const c
        simpa using hcont.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact mul_pos hy hc
    intro s hs
    have hpre : (fun y : ℝ ↦ y * c) ⁻¹' ((fun a : ℝ ↦ a / c) ⁻¹' s) ∈ 𝓝[>] (0 : ℝ) :=
      h1 (Filter.mem_map.mp hs)
    refine mem_of_superset hpre fun y hy ↦ ?_
    change (y * c) / c ∈ s at hy
    rwa [mul_div_cancel_right₀ y hc.ne'] at hy

/-- Left-invariance of the boundary Hardy pairing `hardyPairingAff` under `AffGroup`
(Example 5.4, `\label{eq:hardy-pairing}`). -/
theorem isLeftInvariantPairing_hardyPairingAff : IsLeftInvariantPairing hardyPairingAff := by
  intro g₀ f₁ f₂
  unfold hardyPairingAff
  let F : ℝ → ℂ := fun a ↦
    if ha : 0 < a then ∫ b : ℝ, (f₁ ⟨a, ha, b⟩ * f₂ ⟨a, ha, b⟩) / (a : ℂ) else 0
  have hslice : ∀ a : ℝ, ∀ ha : 0 < a,
      (∫ b : ℝ, (leftRegularFun g₀ f₁ ⟨a, ha, b⟩ * leftRegularFun g₀ f₂ ⟨a, ha, b⟩) / (a : ℂ)) =
        F (a / g₀.scale) := by
    intro a ha
    have ha' : 0 < a / g₀.scale := div_pos ha g₀.scale_pos
    dsimp only [F]
    simp only [ha', ↓reduceDIte]
    have hmul_inv : ∀ b : ℝ, g₀⁻¹ * (⟨a, ha, b⟩ : AffGroup) =
        ⟨a / g₀.scale, ha', (b - g₀.shift) / g₀.scale⟩ := fun b ↦ by
      ext
      · simp [div_eq_inv_mul]
      · simp only [AffGroup.mul_shift, AffGroup.inv_scale, AffGroup.inv_shift]
        field_simp [g₀.scale_ne_zero]; ring
    simp_rw [leftRegularFun_apply, hmul_inv]
    let H : ℝ → ℂ := fun y ↦ f₁ ⟨a / g₀.scale, ha', y⟩ * f₂ ⟨a / g₀.scale, ha', y⟩
    have hshift := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
      (fun u : ℝ ↦ H (u / g₀.scale) / (a : ℂ)) g₀.shift
    change (∫ b : ℝ, H ((b - g₀.shift) / g₀.scale) / (a : ℂ)) =
      ∫ y : ℝ, H y / ((a / g₀.scale : ℝ) : ℂ)
    rw [hshift]
    have hdil := Measure.integral_comp_div (fun y : ℝ ↦ H y / (a : ℂ)) g₀.scale
    simp only [abs_of_pos g₀.scale_pos, Complex.real_smul] at hdil
    rw [hdil, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hsc : (g₀.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr g₀.scale_ne_zero
    have hanc : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    push_cast
    field_simp [hsc, hanc]
  have hcomp_eq : (fun a : ℝ ↦
      if ha : 0 < a then
        ∫ b : ℝ, (leftRegularFun g₀ f₁ ⟨a, ha, b⟩ * leftRegularFun g₀ f₂ ⟨a, ha, b⟩) / (a : ℂ)
      else 0) = fun a : ℝ ↦ F (a / g₀.scale) := by
    ext a
    by_cases ha : 0 < a
    · simp only [ha, ↓reduceDIte, hslice a ha]
    · have ha' : ¬ 0 < a / g₀.scale := fun hpos ↦
        ha ((div_pos_iff_of_pos_right g₀.scale_pos).mp hpos)
      simp [F, ha, ha']
  rw [hcomp_eq]
  change Filter.lim (Filter.map F (Filter.map (fun a : ℝ ↦ a / g₀.scale) (𝓝[>] 0))) =
    Filter.lim (Filter.map F (𝓝[>] 0))
  rw [map_div_scale_nhdsWithin_Ioi g₀.scale g₀.scale_pos]

/-- Boundary Cauchy integral representation of `hardyPairingAff` applied to `cauchyWaveletFun`
(`epal-real-complex-tech.tex:1590-1598`): for each fixed $a > 0$, the inner integral equals
$-2 a^{-1/p} [\mathcal{C}(b \mapsto f(a, b))](x + i a)$. -/
theorem hardyPairingAff_slice_cauchyWavelet (p : ℝ) (f : AffGroup → ℂ) {a : ℝ} (ha : 0 < a)
    (x : ℝ) :
    (∫ b : ℝ, (f ⟨a, ha, b⟩ * affQuasiRegFun p ⟨a, ha, b⟩ cauchyWaveletFun x) / (a : ℂ)) =
      -2 * ((a ^ (-(1 / p)) : ℝ) : ℂ) *
        cauchyIntegral (fun b : ℝ ↦ f ⟨a, ha, b⟩) ((x : ℂ) + (a : ℂ) * Complex.I) := by
  rw [cauchyIntegral_def, ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun b ↦ ?_)
  simp only [affQuasiRegFun_def, cauchyWaveletFun_def]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hanc : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hd₁ : Complex.I + (((x - b) / a : ℝ) : ℂ) ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0; simp at him
  have hd₂ : (b : ℂ) - ((x : ℂ) + (a : ℂ) * Complex.I) ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0; simp [ha.ne'] at him
  push_cast
  field_simp [hpi, Complex.I_ne_zero, hanc, hd₁, hd₂]
  rw [show (b : ℂ) - ((x : ℂ) + Complex.I * (a : ℂ)) = -(Complex.I * ↑a + (↑x - ↑b)) by ring,
    div_neg, neg_neg]

/-! ### Section 5.3: Example 5.5 — Maximal Functions -/

/-- **Example 5.5 (`\label{ex:maximal-function-inv-wavelet}`, `\label{eq:sup-functional-Aff}`)**:
Homogeneous left-invariant $L^\infty$ supremum pairing $\langle f_1, f_2 \rangle_\infty =
\sup_{g \in G} \|f_1(g) f_2(g)\|_e \in \mathbb{R}_{\ge 0}^\infty$. -/
def supPairing {G : Type*} (f₁ f₂ : G → ℂ) : ℝ≥0∞ :=
  ⨆ g : G, ‖f₁ g * f₂ g‖ₑ

theorem supPairing_def {G : Type*} (f₁ f₂ : G → ℂ) :
    supPairing f₁ f₂ = ⨆ g : G, ‖f₁ g * f₂ g‖ₑ := by
  rfl

theorem isLeftInvariantPairing_supPairing {G : Type*} [Group G] :
    IsLeftInvariantPairing (supPairing (G := G)) := by
  intro g₀ f₁ f₂
  unfold supPairing
  simp_rw [leftRegularFun_apply]
  exact (Equiv.mulLeft g₀⁻¹).iSup_comp (g := fun h : G ↦ ‖f₁ h * f₂ h‖ₑ)

/-- Vertical reconstructing vector $v_0^+(t) = \mathbf{1}_{\{0\}}(t)$
(Example 5.5, `\label{eq:v-plus-v-star}`). -/
def verticalReconVec : ℝ → ℂ :=
  ({0} : Set ℝ).indicator 1

theorem verticalReconVec_def : verticalReconVec = ({0} : Set ℝ).indicator 1 := by
  rfl

/-- Non-tangential reconstructing vector $v_0^*(t) = \mathbf{1}_{(-1, 1)}(t)$
(Example 5.5, `\label{eq:v-plus-v-star}`). -/
def nontangentialReconVec : ℝ → ℂ :=
  (Ioo (-1 : ℝ) 1).indicator 1

theorem nontangentialReconVec_def : nontangentialReconVec = (Ioo (-1 : ℝ) 1).indicator 1 := by
  rfl

/-- Vertical maximal function $f^+(t) = \sup_{a > 0} \|f(a, t)\|_e$ on `AffGroup`
(Example 5.5, `\label{eq:vert-maximal-function}`). -/
def verticalMaximalAff (f : AffGroup → ℂ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ a : {a : ℝ // 0 < a}, ‖f ⟨a.1, a.2, t⟩‖ₑ

theorem verticalMaximalAff_def (f : AffGroup → ℂ) (t : ℝ) :
    verticalMaximalAff f t = ⨆ a : {a : ℝ // 0 < a}, ‖f ⟨a.1, a.2, t⟩‖ₑ := by
  rfl

/-- Non-tangential maximal function $f^*(t) = \sup_{|b - t| < a} \|f(a, b)\|_e$ on `AffGroup`
(Example 5.5, `\label{eq:nt-maximal-function}`). -/
def nontangentialMaximalAff (f : AffGroup → ℂ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ g : {g : AffGroup // |g.shift - t| < g.scale}, ‖f g.1‖ₑ

theorem nontangentialMaximalAff_def (f : AffGroup → ℂ) (t : ℝ) :
    nontangentialMaximalAff f t = ⨆ g : {g : AffGroup // |g.shift - t| < g.scale}, ‖f g.1‖ₑ := by
  rfl

/-- **Equation (5.9) (`\label{eq:vert-maximal-function}`)**: The contravariant transform of
`verticalReconVec` with respect to `supPairing` and `affQuasiRegInftyFun` is the vertical maximal
function `verticalMaximalAff`. -/
theorem contravariantTransform_supPairing_vertical (f : AffGroup → ℂ) (t : ℝ) :
    supPairing f (fun g ↦ affQuasiRegInftyFun g verticalReconVec t) =
      verticalMaximalAff f t := by
  unfold supPairing verticalMaximalAff verticalReconVec
  simp_rw [affQuasiRegInftyFun_apply]
  refine le_antisymm (iSup_le fun g ↦ ?_) (iSup_le fun a ↦ ?_)
  · by_cases hb : (t - g.shift) / g.scale = 0
    · have hsh : g.shift = t := by
        have h0 := (div_eq_zero_iff.mp hb).resolve_right g.scale_ne_zero
        linarith
      have hmem : (t - g.shift) / g.scale ∈ ({0} : Set ℝ) := hb
      rw [indicator_of_mem hmem, Pi.one_apply, mul_one]
      have hg_eq : g = ⟨g.scale, g.scale_pos, t⟩ := AffGroup.ext rfl hsh
      rw [hg_eq]
      exact le_iSup (fun a : {a : ℝ // 0 < a} ↦ ‖f ⟨a.1, a.2, t⟩‖ₑ) ⟨g.scale, g.scale_pos⟩
    · rw [indicator_of_notMem hb, mul_zero, eNorm_zero]
      exact zero_le
  · let g : AffGroup := ⟨a.1, a.2, t⟩
    have hle := le_iSup (fun h : AffGroup ↦
      ‖f h * ({0} : Set ℝ).indicator 1 ((t - h.shift) / h.scale)‖ₑ) g
    simpa [g] using hle

/-- **Equation (5.10) (`\label{eq:nt-maximal-function}`)**: The contravariant transform of
`nontangentialReconVec` with respect to `supPairing` and `affQuasiRegInftyFun` is the
non-tangential maximal function `nontangentialMaximalAff`. -/
theorem contravariantTransform_supPairing_nontangential (f : AffGroup → ℂ) (t : ℝ) :
    supPairing f (fun g ↦ affQuasiRegInftyFun g nontangentialReconVec t) =
      nontangentialMaximalAff f t := by
  unfold supPairing nontangentialMaximalAff nontangentialReconVec
  simp_rw [affQuasiRegInftyFun_apply]
  have hcone_iff : ∀ g : AffGroup,
      (t - g.shift) / g.scale ∈ Ioo (-1 : ℝ) 1 ↔ |g.shift - t| < g.scale := fun g ↦ by
    simp only [mem_Ioo]
    rw [← abs_lt, abs_div, abs_of_pos g.scale_pos, div_lt_one g.scale_pos, abs_sub_comm]
  refine le_antisymm (iSup_le fun g ↦ ?_) (iSup_le fun p ↦ ?_)
  · by_cases hc : (t - g.shift) / g.scale ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem hc, Pi.one_apply, mul_one]
      exact le_iSup (fun p : {g : AffGroup // |g.shift - t| < g.scale} ↦ ‖f p.1‖ₑ)
        ⟨g, (hcone_iff g).mp hc⟩
    · rw [indicator_of_notMem hc, mul_zero, eNorm_zero]
      exact zero_le
  · have hc : (t - p.1.shift) / p.1.scale ∈ Ioo (-1 : ℝ) 1 := (hcone_iff p.1).mpr p.2
    have hle := le_iSup (fun h : AffGroup ↦
      ‖f h * (Ioo (-1 : ℝ) 1).indicator 1 ((t - h.shift) / h.scale)‖ₑ) p.1
    rwa [indicator_of_mem hc, Pi.one_apply, mul_one] at hle

/-! ### Section 5.4: Example 5.6 — Boundary Upper Limits -/

/-- Non-negative Hardy-infinity upper-limit pairing
$\langle f_1, f_2 \rangle_\infty^H = \varlimsup_{a \to 0^+} \sup_{b \in \mathbb{R}}
(f_1(a, b) f_2(a, b))$ on `AffGroup → ℝ≥0∞`
(Example 5.6, `\label{ex:limit-function-inv-wavelet}`, `\label{eq:hardy-infinity}`). -/
def hardySupPairingAffNN (f₁ f₂ : AffGroup → ℝ≥0∞) : ℝ≥0∞ :=
  Filter.limsup (fun a : ℝ ↦
    if ha : 0 < a then ⨆ b : ℝ, f₁ ⟨a, ha, b⟩ * f₂ ⟨a, ha, b⟩ else 0) (𝓝[>] (0 : ℝ))

theorem isLeftInvariantPairing_hardySupPairingAffNN :
    IsLeftInvariantPairing hardySupPairingAffNN := by
  intro g₀ f₁ f₂
  unfold hardySupPairingAffNN
  let S : ℝ → ℝ≥0∞ := fun a ↦
    if ha : 0 < a then ⨆ b : ℝ, f₁ ⟨a, ha, b⟩ * f₂ ⟨a, ha, b⟩ else 0
  have hslice : ∀ a : ℝ,
      (if ha : 0 < a then
        ⨆ b : ℝ, leftRegularFun g₀ f₁ ⟨a, ha, b⟩ * leftRegularFun g₀ f₂ ⟨a, ha, b⟩
      else 0) = S (a / g₀.scale) := by
    intro a
    by_cases ha : 0 < a
    · have ha' : 0 < a / g₀.scale := div_pos ha g₀.scale_pos
      dsimp only [S]
      simp only [ha, ha', ↓reduceDIte]
      have hmul_inv : ∀ b : ℝ, g₀⁻¹ * (⟨a, ha, b⟩ : AffGroup) =
          ⟨a / g₀.scale, ha', (b - g₀.shift) / g₀.scale⟩ := fun b ↦ by
        ext
        · simp [div_eq_inv_mul]
        · simp only [AffGroup.mul_shift, AffGroup.inv_scale, AffGroup.inv_shift]
          field_simp [g₀.scale_ne_zero]; ring
      simp_rw [leftRegularFun_apply, hmul_inv]
      let e : ℝ ≃ ℝ :=
        { toFun := fun b ↦ (b - g₀.shift) / g₀.scale
          invFun := fun y ↦ g₀.scale * y + g₀.shift
          left_inv := fun b ↦ by field_simp [g₀.scale_ne_zero]; ring
          right_inv := fun y ↦ by field_simp [g₀.scale_ne_zero]; ring }
      exact e.iSup_comp (g := fun y : ℝ ↦ f₁ ⟨a / g₀.scale, ha', y⟩ * f₂ ⟨a / g₀.scale, ha', y⟩)
    · have ha' : ¬ 0 < a / g₀.scale := fun hp ↦
        ha ((div_pos_iff_of_pos_right g₀.scale_pos).mp hp)
      simp [S, ha, ha']
  simp_rw [hslice]
  change Filter.limsup (fun a : ℝ ↦ S (a / g₀.scale)) (𝓝[>] 0) = Filter.limsup S (𝓝[>] 0)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  congr 1; ext c
  change (∀ᶠ y in Filter.map (fun a : ℝ ↦ a / g₀.scale) (𝓝[>] (0 : ℝ)), S y ≤ c) ↔ _
  rw [map_div_scale_nhdsWithin_Ioi g₀.scale g₀.scale_pos]
  rfl

/-- Comparison inequality $\langle f_1, f_2 \rangle_\infty^H \le \langle f_1, f_2 \rangle_\infty$
(`epal-real-complex-tech.tex:1710-1714`). -/
theorem hardySupPairingAffNN_le_supPairing (f₁ f₂ : AffGroup → ℝ≥0∞) :
    hardySupPairingAffNN f₁ f₂ ≤ ⨆ g : AffGroup, f₁ g * f₂ g := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  unfold hardySupPairingAffNN
  refine Filter.limsup_le_of_le ⟨0, fun _ _ ↦ zero_le⟩ ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha_pos : 0 < a := ha
  simp only [ha_pos, ↓reduceDIte]
  exact iSup_le fun b ↦ le_iSup (fun g : AffGroup ↦ f₁ g * f₂ g) ⟨a, ha_pos, b⟩

/-- Non-tangential approach cone filter at $t \in \mathbb{R}$ on `AffGroup`: $a \to 0^+$ within
$\{(a, b) \in \mathrm{Aff} \mid |b - t| < a\}$ (`\label{eq:nt-limit}`). -/
def nontangentialConeFilter (t : ℝ) : Filter AffGroup :=
  Filter.comap AffGroup.scale (𝓝[>] (0 : ℝ)) ⊓
    Filter.principal {g : AffGroup | |g.shift - t| < g.scale}

theorem mem_nontangentialConeFilter_of_lt (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    {g : AffGroup | |g.shift - t| < g.scale} ∩ {g : AffGroup | g.scale < δ} ∈
      nontangentialConeFilter t :=
  Filter.inter_mem (Filter.mem_inf_of_right (Filter.mem_principal_self _))
    (Filter.mem_inf_of_left
      (Filter.preimage_mem_comap (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ))))

theorem nontangentialConeFilter_neBot (t : ℝ) : (nontangentialConeFilter t).NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  have hempty : (∅ : Set AffGroup) ∈ nontangentialConeFilter t := by rw [hbot]; trivial
  rw [nontangentialConeFilter, Filter.mem_inf_principal] at hempty
  obtain ⟨U, hU, hsub⟩ := Filter.mem_comap.mp hempty
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
  have ha_pos : 0 < δ / 2 := half_pos hδ
  let g₀ : AffGroup := ⟨δ / 2, ha_pos, t⟩
  have hmem_ball : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ha_pos]
    linarith
  have hg₀_U : g₀.scale ∈ U := hVU ⟨hball hmem_ball, ha_pos⟩
  have hmem := hsub hg₀_U
  exact hmem (by simp [g₀, ha_pos])

/-- Signed normal upper limit $\varlimsup_{a \to 0^+} u(a, t) \in \overline{\mathbb{R}}$
(Example 5.6, `\label{eq:norm-limit}`). -/
def normalUpperLimitAff (u : AffGroup → ℝ) (t : ℝ) : EReal :=
  Filter.limsup (fun a : ℝ ↦ if ha : 0 < a then (u ⟨a, ha, t⟩ : EReal) else ⊥) (𝓝[>] (0 : ℝ))

/-- Signed non-tangential upper limit
$\varlimsup_{a \to 0^+, |b - t| < a} u(a, b) \in \overline{\mathbb{R}}$
(Example 5.6, `\label{eq:nt-limit}`). -/
def nontangentialUpperLimitAff (u : AffGroup → ℝ) (t : ℝ) : EReal :=
  Filter.limsup (fun g : AffGroup ↦ (u g : EReal)) (nontangentialConeFilter t)

/-- Support-masked Hardy-infinity pairing on signed functions $u : \mathrm{Aff} \to \mathbb{R}$ and
support sets $S : \mathrm{Aff} \to \mathrm{Prop}$, avoiding the negative-value clamping of literal
multiplication by `0` outside the cone
(Example 5.6, `\label{ex:limit-function-inv-wavelet}`, `\label{eq:hardy-infinity}`). -/
def hardySupSupportPairingAff (u : AffGroup → ℝ) (S : AffGroup → Prop) : EReal :=
  Filter.limsup (fun a : ℝ ↦
    if ha : 0 < a then ⨆ b : {b : ℝ // S ⟨a, ha, b⟩}, (u ⟨a, ha, b.1⟩ : EReal) else ⊥)
    (𝓝[>] (0 : ℝ))

theorem hardySupSupportPairingAff_vertical_eq (u : AffGroup → ℝ) (t : ℝ) :
    hardySupSupportPairingAff u (fun g ↦ (t - g.shift) / g.scale = 0) =
      normalUpperLimitAff u t := by
  unfold hardySupSupportPairingAff normalUpperLimitAff
  congr 1; ext a
  by_cases ha : 0 < a
  · simp only [ha, ↓reduceDIte]
    refine le_antisymm (iSup_le fun b ↦ ?_) ?_
    · have hsh : b.1 = t := by
        have h0 := (div_eq_zero_iff.mp b.2).resolve_right ha.ne'
        linarith
      simp [hsh]
    · exact le_iSup (fun b : {b : ℝ // (t - b) / a = 0} ↦ (u ⟨a, ha, b.1⟩ : EReal))
        ⟨t, by simp⟩
  · simp [ha]

/-- **Equation (5.13) (`\label{eq:nt-limit}`)**: The support-masked Hardy-infinity pairing over
the strict cone $|b - t| < a$ equals the non-tangential upper limit `nontangentialUpperLimitAff`. -/
theorem hardySupSupportPairingAff_nontangential_eq (u : AffGroup → ℝ) (t : ℝ) :
    hardySupSupportPairingAff u (fun g ↦ |g.shift - t| < g.scale) =
      nontangentialUpperLimitAff u t := by
  unfold hardySupSupportPairingAff nontangentialUpperLimitAff
  rw [Filter.limsup_eq, Filter.limsup_eq]
  congr 1; ext c
  change (∀ᶠ a in 𝓝[>] (0 : ℝ), (if ha : 0 < a then
    ⨆ b : {b : ℝ // |b - t| < a}, (u ⟨a, ha, b.1⟩ : EReal) else ⊥) ≤ c) ↔
    (∀ᶠ g in nontangentialConeFilter t, (u g : EReal) ≤ c)
  constructor
  · intro hc
    have hc' : {a : ℝ | (if ha : 0 < a then
        ⨆ b : {b : ℝ // |b - t| < a}, (u ⟨a, ha, b.1⟩ : EReal) else ⊥) ≤ c} ∩
          Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
      Filter.inter_mem hc self_mem_nhdsWithin
    have hcomap : AffGroup.scale ⁻¹'
        ({a : ℝ | (if ha : 0 < a then
          ⨆ b : {b : ℝ // |b - t| < a}, (u ⟨a, ha, b.1⟩ : EReal) else ⊥) ≤ c} ∩
            Ioi (0 : ℝ)) ∩
        {g : AffGroup | |g.shift - t| < g.scale} ∈ nontangentialConeFilter t :=
      Filter.inter_mem (Filter.mem_inf_of_left (Filter.preimage_mem_comap hc'))
        (Filter.mem_inf_of_right (Filter.mem_principal_self _))
    refine Filter.mem_of_superset hcomap fun g ⟨⟨hgU, _⟩, hcone⟩ ↦ ?_
    change (if ha : 0 < g.scale then
      ⨆ b : {b : ℝ // |b - t| < g.scale}, (u ⟨g.scale, ha, b.1⟩ : EReal) else ⊥) ≤ c at hgU
    simp only [g.scale_pos, ↓reduceDIte] at hgU
    have hg_eq : (⟨g.scale, g.scale_pos, g.shift⟩ : AffGroup) = g := AffGroup.ext rfl rfl
    have hle := le_iSup
      (fun b : {b : ℝ // |b - t| < g.scale} ↦ (u ⟨g.scale, g.scale_pos, b.1⟩ : EReal))
      ⟨g.shift, hcone⟩
    rw [hg_eq] at hle
    exact le_trans hle hgU
  · intro hc
    change {g : AffGroup | (u g : EReal) ≤ c} ∈
      Filter.comap AffGroup.scale (𝓝[>] (0 : ℝ)) ⊓
        Filter.principal {g : AffGroup | |g.shift - t| < g.scale} at hc
    rw [Filter.mem_inf_principal, Filter.mem_comap] at hc
    obtain ⟨U, hU, hsub⟩ := hc
    filter_upwards [hU, self_mem_nhdsWithin] with a haU ha
    have ha_pos : 0 < a := ha
    simp only [ha_pos, ↓reduceDIte]
    refine iSup_le fun b ↦ ?_
    exact @hsub ⟨a, ha_pos, b.1⟩ haU b.2

/-- On non-negative functions $u : \mathrm{Aff} \to \mathbb{R}_{\ge 0}$ and indicator masks
$S : \mathrm{Aff} \to \mathrm{Prop}$ that are nonempty at every scale $a > 0$, the non-negative
pairing `hardySupPairingAffNN` coincides with `hardySupSupportPairingAff`. -/
theorem hardySupPairingAffNN_indicator_eq_hardySupSupportPairingAff
    {u : AffGroup → ℝ} (hu : ∀ g : AffGroup, 0 ≤ u g) {S : AffGroup → Prop}
    (hS : ∀ (a : ℝ) (ha : 0 < a), ∃ b : ℝ, S ⟨a, ha, b⟩) :
    (hardySupPairingAffNN (fun g ↦ ENNReal.ofReal (u g))
        ({g : AffGroup | S g}.indicator 1) : EReal) =
      hardySupSupportPairingAff u S := by
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hev_nonneg : ∀ {c : EReal},
      (∀ᶠ a in 𝓝[>] (0 : ℝ),
        (if ha : 0 < a then ⨆ b : {b : ℝ // S ⟨a, ha, b⟩}, (u ⟨a, ha, b.1⟩ : EReal) else ⊥) ≤
          c) →
      0 ≤ c := by
    intro c hc
    obtain ⟨a, ha_ev, ha_pos⟩ := (hc.and self_mem_nhdsWithin).exists
    have ha : 0 < a := ha_pos
    simp only [ha, ↓reduceDIte] at ha_ev
    obtain ⟨b, hb⟩ := hS a ha
    exact le_trans (EReal.coe_nonneg.mpr (hu ⟨a, ha, b⟩))
      (le_trans (le_iSup (fun b' : {b' : ℝ // S ⟨a, ha, b'⟩} ↦ (u ⟨a, ha, b'.1⟩ : EReal))
        ⟨b, hb⟩) ha_ev)
  have hRHS_nonneg : 0 ≤ hardySupSupportPairingAff u S := by
    unfold hardySupSupportPairingAff
    rw [Filter.limsup_eq]
    exact le_sInf fun c hc ↦ hev_nonneg hc
  refine le_antisymm ?_ ?_
  · unfold hardySupSupportPairingAff
    rw [Filter.limsup_eq]
    refine le_sInf fun c hc ↦ ?_
    have hc_nn : 0 ≤ c := hev_nonneg hc
    rw [← EReal.coe_toENNReal hc_nn, EReal.coe_ennreal_le_coe_ennreal_iff]
    unfold hardySupPairingAffNN
    rw [Filter.limsup_eq]
    refine sInf_le ?_
    filter_upwards [hc, self_mem_nhdsWithin] with a ha_ev ha_pos
    have ha : 0 < a := ha_pos
    simp only [ha, ↓reduceDIte] at ha_ev ⊢
    refine iSup_le fun b ↦ ?_
    by_cases hb : S ⟨a, ha, b⟩
    · have hmem : (⟨a, ha, b⟩ : AffGroup) ∈ {g : AffGroup | S g} := hb
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, ← EReal.real_coe_toENNReal]
      exact EReal.toENNReal_le_toENNReal
        (le_trans (le_iSup (fun b' : {b' : ℝ // S ⟨a, ha, b'⟩} ↦ (u ⟨a, ha, b'.1⟩ : EReal))
          ⟨b, hb⟩) ha_ev)
    · have hnot : (⟨a, ha, b⟩ : AffGroup) ∉ {g : AffGroup | S g} := hb
      rw [Set.indicator_of_notMem hnot, mul_zero]
      exact zero_le
  · rw [← EReal.coe_toENNReal hRHS_nonneg, EReal.coe_ennreal_le_coe_ennreal_iff]
    unfold hardySupPairingAffNN
    rw [Filter.limsup_eq]
    refine le_sInf fun c hc ↦ ?_
    have hle_c : hardySupSupportPairingAff u S ≤ (c : EReal) := by
      unfold hardySupSupportPairingAff
      rw [Filter.limsup_eq]
      refine sInf_le ?_
      filter_upwards [hc, self_mem_nhdsWithin] with a ha_ev ha_pos
      have ha : 0 < a := ha_pos
      simp only [ha, ↓reduceDIte] at ha_ev ⊢
      refine iSup_le fun b ↦ ?_
      have hmem : (⟨a, ha, b.1⟩ : AffGroup) ∈ {g : AffGroup | S g} := b.2
      have hle_enn : ENNReal.ofReal (u ⟨a, ha, b.1⟩) ≤ c := by
        have h1 : ENNReal.ofReal (u ⟨a, ha, b.1⟩) *
            ({g : AffGroup | S g}.indicator 1 ⟨a, ha, b.1⟩) =
            ENNReal.ofReal (u ⟨a, ha, b.1⟩) := by
          rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
        rw [← h1]
        exact le_trans (le_iSup (fun x : ℝ ↦
          ENNReal.ofReal (u ⟨a, ha, x⟩) * ({g : AffGroup | S g}.indicator 1 ⟨a, ha, x⟩)) b.1)
          ha_ev
      rw [← EReal.coe_toENNReal (EReal.coe_nonneg.mpr (hu ⟨a, ha, b.1⟩)),
        EReal.real_coe_toENNReal, EReal.coe_ennreal_le_coe_ennreal_iff]
      exact hle_enn
    simpa [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal hle_c

/-! ### Section 5.5: Definitions 5.7–5.8 and Example 5.9 — Extended Transform, Nuclei, and Atoms -/

/-- **Definition 5.7 (`\label{eq:extend-inverse-covar-trans}`)**: Extended contravariant transform
$\mathcal{M}_w f = \int_{\mathrm{Aff}} f(g) [\rho_1(g) w(g)]\,dg \in L^1(\mathbb{R})$ for a
reconstructing family $w : \mathrm{Aff} \to L^1(\mathbb{R})$ and
$f : \mathrm{Aff} \to \mathbb{C}$. -/
def extendedContravariantTransform (w : AffGroup → Lp ℂ 1 (volume : Measure ℝ))
    (f : AffGroup → ℂ) : Lp ℂ 1 (volume : Measure ℝ) :=
  ∫ g : AffGroup, f g • affQuasiRegLp 1 g (w g) ∂AffGroup.leftHaar

/-- When $w(g) = w_0$ is constant, `extendedContravariantTransform` reduces to
`inverseWaveletBochner` (`epal-real-complex-tech.tex:1737-1739`). -/
theorem extendedContravariantTransform_const (w₀ : Lp ℂ 1 (volume : Measure ℝ))
    (f : AffGroup → ℂ) :
    extendedContravariantTransform (fun _ ↦ w₀) f =
      inverseWaveletBochner AffGroup.leftHaar (fun g ↦ affQuasiRegLp 1 g) w₀ f := by rfl

/-- **Definition 5.8 (`epal-real-complex-tech.tex:1740-1748`)**: A measurable function
$r : \mathbb{R} \to \mathbb{C}$ is a **nucleus** if (0) $r$ is a.e. strongly measurable, (1) $r$
vanishes outside $[-1, 1]$, (2) $\|r(x)\| < 1/2$ a.e., and (3) $\int_{\mathbb{R}} r = 0$. -/
def IsNucleus (r : ℝ → ℂ) : Prop :=
  AEStronglyMeasurable r volume ∧
    (∀ x : ℝ, x ∉ Icc (-1 : ℝ) 1 → r x = 0) ∧
    (∀ᵐ x : ℝ ∂volume, ‖r x‖ < (1 / 2 : ℝ)) ∧
    ∫ x : ℝ, r x = 0

theorem isNucleus_def (r : ℝ → ℂ) :
    IsNucleus r ↔
      AEStronglyMeasurable r volume ∧
        (∀ x : ℝ, x ∉ Icc (-1 : ℝ) 1 → r x = 0) ∧
        (∀ᵐ x : ℝ ∂volume, ‖r x‖ < (1 / 2 : ℝ)) ∧
        ∫ x : ℝ, r x = 0 := by
  rfl

/-- **Hardy $H^1$ atom** associated to $(a, b) \in \mathrm{Aff}$
(`epal-real-complex-tech.tex:1749-1758`): (0) a.e. strongly measurable, (1) supported in
$[b - a, b + a]$, (2) $\|s(x)\| < \frac{1}{2a}$ a.e., and (3) $\int_{\mathbb{R}} s = 0$. -/
def IsHardyAtom (g : AffGroup) (s : ℝ → ℂ) : Prop :=
  AEStronglyMeasurable s volume ∧
    (∀ x : ℝ, x ∉ Icc (g.shift - g.scale) (g.shift + g.scale) → s x = 0) ∧
    (∀ᵐ x : ℝ ∂volume, ‖s x‖ < (2 * g.scale)⁻¹) ∧
    ∫ x : ℝ, s x = 0

/-- Exact correspondence between nuclei and Hardy atoms under $\rho_1(g)$
(`epal-real-complex-tech.tex:1749-1758`): $s = \rho_1(a, b) r$ is an atom for $g = (a, b)$ if and
only if $r$ is a nucleus. -/
theorem isHardyAtom_affQuasiRegFun_iff_isNucleus (g : AffGroup) (r : ℝ → ℂ) :
    IsHardyAtom g (affQuasiRegFun 1 g r) ↔ IsNucleus r := by
  have hact : ∀ x : ℝ, affQuasiRegFun 1 g r x =
      (g.scale : ℂ)⁻¹ * r ((x - g.shift) / g.scale) := fun x ↦ by
    rw [affQuasiRegFun_def, div_one, Real.rpow_neg_one, Complex.ofReal_inv]
  have hmem_iff : ∀ x : ℝ, x ∈ Icc (g.shift - g.scale) (g.shift + g.scale) ↔
      (x - g.shift) / g.scale ∈ Icc (-1 : ℝ) 1 := fun x ↦ by
    simp only [mem_Icc, le_div_iff₀ g.scale_pos, div_le_iff₀ g.scale_pos]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hqmp_fwd : QuasiMeasurePreserving (fun y : ℝ ↦ g.scale * y + g.shift) volume volume := by
    have heq : (fun y : ℝ ↦ g.scale * y + g.shift) =
        (· + g.shift) ∘ fun y : ℝ ↦ g.scale * y := by ext y; rfl
    rw [heq]
    exact (measurePreserving_add_right volume g.shift).quasiMeasurePreserving.comp
      (quasiMeasurePreserving_scaleMul g.scale g.scale_ne_zero)
  have hint_eq : ∫ x : ℝ, affQuasiRegFun 1 g r x = ∫ y : ℝ, r y := by
    simp_rw [hact]
    rw [integral_const_mul]
    have hsh := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
      (fun u : ℝ ↦ r (u / g.scale)) g.shift
    rw [hsh, Measure.integral_comp_div r g.scale, abs_of_pos g.scale_pos, Complex.real_smul,
      ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr g.scale_ne_zero), one_mul]
  constructor
  · rintro ⟨hmeas, hsupp, hbdd, hmean⟩
    refine ⟨?_, fun y hy ↦ ?_, ?_, by rwa [← hint_eq]⟩
    · have hcomp := (hmeas.comp_quasiMeasurePreserving hqmp_fwd).const_mul (g.scale : ℂ)
      refine hcomp.congr (Eventually.of_forall fun y ↦ ?_)
      change (g.scale : ℂ) * affQuasiRegFun 1 g r (g.scale * y + g.shift) = r y
      rw [hact]
      have hsimpl : (g.scale * y + g.shift - g.shift) / g.scale = y := by
        field_simp [g.scale_ne_zero]; ring
      rw [hsimpl, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr g.scale_ne_zero),
        one_mul]
    · have hx_not : g.scale * y + g.shift ∉ Icc (g.shift - g.scale) (g.shift + g.scale) := by
        intro hx
        have hm := (hmem_iff (g.scale * y + g.shift)).mp hx
        have hsimpl : (g.scale * y + g.shift - g.shift) / g.scale = y := by
          field_simp [g.scale_ne_zero]; ring
        rw [hsimpl] at hm
        exact hy hm
      have hz := hsupp (g.scale * y + g.shift) hx_not
      rw [hact] at hz
      have hsimpl : (g.scale * y + g.shift - g.shift) / g.scale = y := by
        field_simp [g.scale_ne_zero]; ring
      rw [hsimpl] at hz
      exact (mul_eq_zero.mp hz).resolve_left
        (inv_ne_zero (Complex.ofReal_ne_zero.mpr g.scale_ne_zero))
    · filter_upwards [ae_comp_qmp hqmp_fwd hbdd] with y hy
      rw [hact] at hy
      have hsimpl : (g.scale * y + g.shift - g.shift) / g.scale = y := by
        field_simp [g.scale_ne_zero]; ring
      rw [hsimpl, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg g.scale_pos.le] at hy
      have hmul := mul_lt_mul_of_pos_left hy g.scale_pos
      rw [← mul_assoc, mul_inv_cancel₀ g.scale_ne_zero, one_mul] at hmul
      have hrhs : g.scale * (2 * g.scale)⁻¹ = 1 / 2 := by field_simp [g.scale_ne_zero]
      rwa [hrhs] at hmul
  · rintro ⟨hmeas, hsupp, hbdd, hmean⟩
    refine ⟨?_, fun x hx ↦ ?_, ?_, by rwa [hint_eq]⟩
    · have hcomp :=
        (hmeas.comp_quasiMeasurePreserving (quasiMeasurePreserving_affineMap g)).const_mul
          (g.scale : ℂ)⁻¹
      exact hcomp.congr (Eventually.of_forall fun x ↦ (hact x).symm)
    · rw [hact, hsupp _ (mt (hmem_iff x).mpr hx), mul_zero]
    · filter_upwards [ae_comp_qmp (quasiMeasurePreserving_affineMap g) hbdd] with x hx
      rw [hact, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg g.scale_pos.le]
      have hmul := mul_lt_mul_of_pos_left hx (inv_pos.mpr g.scale_pos)
      have hrhs : g.scale⁻¹ * (1 / 2) = (2 * g.scale)⁻¹ := by field_simp [g.scale_ne_zero]
      rwa [hrhs] at hmul

/-- Every nucleus is integrable on $\mathbb{R}$ with $L^1$-norm $\le 1$. -/
theorem norm_l1_le_one_of_isNucleus {r : ℝ → ℂ} (hr : IsNucleus r) :
    Integrable r volume ∧ ∫ x : ℝ, ‖r x‖ ≤ 1 := by
  rcases hr with ⟨hmeas, hsupp, hbdd, _⟩
  let dom : ℝ → ℝ := (Icc (-1 : ℝ) 1).indicator fun _ ↦ (1 / 2 : ℝ)
  have hdom_int : Integrable dom volume :=
    integrable_indicator_iff measurableSet_Icc |>.mpr
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hae_le : ∀ᵐ x : ℝ ∂volume, ‖r x‖ ≤ dom x := by
    filter_upwards [hbdd] with x hx
    dsimp only [dom]
    by_cases hm : x ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem hm]; exact hx.le
    · rw [hsupp x hm, norm_zero, indicator_of_notMem hm]
  have hint : Integrable r volume :=
    hdom_int.mono' hmeas (hae_le.mono fun x hx ↦ hx)
  refine ⟨hint, ?_⟩
  calc
    ∫ x : ℝ, ‖r x‖ ≤ ∫ x : ℝ, dom x :=
      integral_mono_ae hint.norm hdom_int hae_le
    _ = 1 := by
      dsimp only [dom]
      rw [integral_indicator measurableSet_Icc, setIntegral_const,
        Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]
      norm_num

/-- **Example 5.9 (`\label{ex:atomic-decomposition}`, `\label{eq:atomic-decomp-gen}`)**: If
$\sum_j |\lambda_j| < \infty$ and each $w_j \in L^1(\mathbb{R})$ satisfies $\|w_j\|_{L^1} \le 1$
(in particular, if each $w_j$ comes from a nucleus), then the atomic series
$\sum_{j = 0}^\infty \lambda_j \rho_1(g_j) w_j$ converges absolutely in $L^1(\mathbb{R})$ with norm
$\le \sum_j |\lambda_j|$. -/
theorem atomicDecomposition_summable (lam : ℕ → ℂ) (g : ℕ → AffGroup)
    (w : ℕ → Lp ℂ 1 (volume : Measure ℝ)) (hlam : Summable fun j : ℕ ↦ ‖lam j‖)
    (hw : ∀ j : ℕ, ‖w j‖ ≤ 1) :
    Summable (fun j : ℕ ↦ lam j • affQuasiRegLp 1 (g j) (w j)) ∧
      ‖∑' j : ℕ, lam j • affQuasiRegLp 1 (g j) (w j)‖ ≤ ∑' j : ℕ, ‖lam j‖ := by
  have hnorm_le : ∀ j : ℕ, ‖lam j • affQuasiRegLp 1 (g j) (w j)‖ ≤ ‖lam j‖ := fun j ↦ by
    rw [norm_smul, (affQuasiRegLp 1 (g j)).norm_map]
    exact mul_le_of_le_one_right (norm_nonneg _) (hw j)
  have hsum_norm : Summable fun j : ℕ ↦ ‖lam j • affQuasiRegLp 1 (g j) (w j)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hlam
  have hsum : Summable fun j : ℕ ↦ lam j • affQuasiRegLp 1 (g j) (w j) :=
    Summable.of_norm_bounded hlam hnorm_le
  exact ⟨hsum, (norm_tsum_le_tsum_norm hsum_norm).trans
    (Summable.tsum_le_tsum hnorm_le hsum_norm hlam)⟩

end Papers.arxiv_1209_5072
