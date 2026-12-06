module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "The Real and Complex
   Techniques in Harmonic Analysis from the Point of View of Covariant Transform",
   arXiv:1209.5072, https://arxiv.org/abs/1209.5072. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Papers.arxiv_1209_5072.ContravariantTransform

/-!
# Intertwining Properties of Covariant and Contravariant Transforms

This module formalizes Section 6 (`sec:interw-prop-covar`) of Vladimir V. Kisil, *The Real and
Complex Techniques in Harmonic Analysis from the Point of View of Covariant Transform*
(`arXiv:1209.5072`).

## Main declarations

* `Papers.arxiv_1209_5072.covariantTransform_intertwines`,
  `Papers.arxiv_1209_5072.leftRegularFun_mem_range_covariantTransform`: left-regular
  intertwining $\mathcal{W}_F \circ \rho(g) = \Lambda(g) \circ \mathcal{W}_F$ (`pr:inter1`,
  `eq:cov-trans-intertwine`) and left-shift invariance of the image (`co:pi`).
* `Papers.arxiv_1209_5072.relativeConvolution`,
  `Papers.arxiv_1209_5072.groupLeftConvolution`,
  `Papers.arxiv_1209_5072.groupLeftConvolution_covariantTransform`: relative convolutions
  $A_k = \int_G k(g') \rho(g')\,dg'$ and Corollary 6.3 ($K \circ \mathcal{W}_F = \mathcal{W}_F
  \circ A_k$).
* `Papers.arxiv_1209_5072.inverseWaveletBochner_leftRegularFun`,
  `Papers.arxiv_1209_5072.mem_image_inverseWaveletBochner_of_leftInvariant`,
  `Papers.arxiv_1209_5072.pairingContravariant_affQuasiRegInftyFun_intertwines`: contravariant
  intertwining $\mathcal{M}_{w_0} \circ \Lambda(g) = \rho(g) \circ \mathcal{M}_{w_0}$
  (`pr:intertw-inverse-tr`, `co:lambda`, `re:intertw-inverse-ext`).
* `Papers.arxiv_1209_5072.rightRegularFun`, `Papers.arxiv_1209_5072.fiducialAction`,
  `Papers.arxiv_1209_5072.rightRegularFun_covariantTransform`: right-regular intertwining
  $R(g) \circ \mathcal{W}_F = \mathcal{W}_{\rho_B(g) F}$ (`pr:inducer-wave-intertw`,
  `eq:fiducial-action`, `eq:cov-trans-intertw-right`).
* `Papers.arxiv_1209_5072.leftInvariantDeriv`,
  `Papers.arxiv_1209_5072.derivedFiducialAction`,
  `Papers.arxiv_1209_5072.leftInvariantDeriv_covariantTransform`,
  `Papers.arxiv_1209_5072.sum_smul_leftInvariantDeriv_covariantTransform_eq_zero`,
  `Papers.arxiv_1209_5072.sum_conj_smul_leftInvariantDeriv_waveletTransform_eq_zero`,
  `Papers.arxiv_1209_5072.counterexample_literal_conj_cauchyRiemann_fiducial`: infinitesimal
  right-shift annihilation (`co:cauchy-riemann`), proving the unconjugated differential operator
  $D = \sum_j a_j \mathfrak{L}_{X_j}$ for fiducial functionals, the conjugated operator
  $D = \sum_j \bar{a}_j \mathfrak{L}_{X_j}$ for mother wavelets, and a concrete counterexample on
  `AffGroup` and $L^1(\mathbb{R})$ to literal conjugation on fiducial functionals.
* `Papers.arxiv_1209_5072.derived_affQuasiRegFun_one_A`,
  `Papers.arxiv_1209_5072.cauchyRiemann_covariantTransform_cauchyFiducialPosCLM`,
  `Papers.arxiv_1209_5072.poissonKernelFun_null_secondOrder_derived`,
  `Papers.arxiv_1209_5072.laplace_leftInvariantDeriv_eq_planarLaplaceOp`,
  `Papers.arxiv_1209_5072.covariantTransform_modulusAvg_dyadic_sum`: Examples 6.9, 6.10, and
  6.11 (`ex:cauchy-riemann-wav`, `ex:laplace-wavelet`, `ex:dyadic-cubes-wavelet`).

## Source correspondence

* `sec:interw-prop-covar` (`epal-real-complex-tech.tex:1780-1990`): `pr:inter1`,
  `eq:cov-trans-intertwine`, `co:pi`, Corollary 6.3, `pr:intertw-inverse-tr`,
  `eq:inv-transform-intertwine`, `co:lambda`, `re:intertw-inverse-ext`,
  `pr:inducer-wave-intertw`, `eq:fiducial-action`, `eq:cov-trans-intertw-right`,
  `co:cauchy-riemann`, `ex:cauchy-riemann-wav`, `ex:laplace-wavelet`, `ex:dyadic-cubes-wavelet`.

See `Papers/arxiv_1209_5072/README.md` (Formalization Notes) for discussion of the conjugation
convention in Corollary 6.8 and the dyadic subdivision factor in Example 6.11.
-/

public section

noncomputable section

namespace Papers.arxiv_1209_5072

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real FourierTransform ComplexConjugate InnerProductSpace

/-! ### Section 6.1: Theorem 6.1 (`pr:inter1`), Corollary 6.2 (`co:pi`), and Corollary 6.3 -/

/-- **Theorem 6.1 (`pr:inter1`, `eq:cov-trans-intertwine`)**: For any group action $\rho$ of $G$
on $V$ and fiducial operator $F : V \to U$, the covariant transform intertwines $\rho(g)$ with the
left regular shift $\Lambda(g)$: $\mathcal{W}_F(\rho(g) v) = \Lambda(g)(\mathcal{W}_F v)$. -/
theorem covariantTransform_intertwines {G V U : Type*} [Group G] {ρ : G → V → V}
    (hρ : ∀ (g₁ g₂ : G) (v : V), ρ (g₁ * g₂) v = ρ g₁ (ρ g₂ v)) (F : V → U) (g : G) (v : V) :
    covariantTransform ρ F (ρ g v) = leftRegularFun g (covariantTransform ρ F v) := by
  ext h
  rw [covariantTransform_apply, leftRegularFun_apply, covariantTransform_apply,
    mul_inv_rev, inv_inv, hρ]

/-- Specialization of Theorem 6.1 (`pr:inter1`) to a `ContRepresentation`. -/
theorem covariantTransform_contRepresentation_intertwines {𝕜 G V U : Type*} [NormedField 𝕜]
    [Group G] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (ρ : ContRepresentation 𝕜 G V) (F : V → U) (g : G) (v : V) :
    covariantTransform (fun h ↦ ρ h) F (ρ g v) =
      leftRegularFun g (covariantTransform (fun h ↦ ρ h) F v) :=
  covariantTransform_intertwines (fun g₁ g₂ u ↦ by rw [map_mul]; rfl) F g v

/-- **Corollary 6.2 (`co:pi`)**: The image $\mathcal{W}_F(V)$ of the covariant transform is
invariant under left shifts on $G$. -/
theorem leftRegularFun_mem_range_covariantTransform {G V U : Type*} [Group G] {ρ : G → V → V}
    (hρ : ∀ (g₁ g₂ : G) (v : V), ρ (g₁ * g₂) v = ρ g₁ (ρ g₂ v)) (F : V → U) (g : G)
    {u : G → U} (hu : u ∈ range (covariantTransform ρ F)) :
    leftRegularFun g u ∈ range (covariantTransform ρ F) := by
  rcases hu with ⟨v, rfl⟩
  exact ⟨ρ g v, covariantTransform_intertwines hρ F g v⟩

/-- Linear-subspace version of Corollary 6.2 (`co:pi`). -/
theorem leftRegularFun_mem_range_covariantTransformLinear {𝕜 G V U : Type*} [NormedField 𝕜]
    [Group G] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [AddCommMonoid U] [Module 𝕜 U] (ρ : ContRepresentation 𝕜 G V) (F : V →ₗ[𝕜] U) (g : G)
    {u : G → U}
    (hu : u ∈ LinearMap.range (covariantTransformLinear (fun h ↦ (ρ h).toLinearMap) F)) :
    leftRegularFun g u ∈
      LinearMap.range (covariantTransformLinear (fun h ↦ (ρ h).toLinearMap) F) := by
  rcases hu with ⟨v, rfl⟩
  refine ⟨ρ g v, ?_⟩
  ext h
  simp only [covariantTransformLinear_apply, leftRegularFun_apply, mul_inv_rev, inv_inv, map_mul]
  rfl

/-- **Relative convolution (`epal-real-complex-tech.tex:1818-1827`)**: $A_k v =
\int_G k(g') \rho(g') v\,d\mu(g')$. -/
def relativeConvolution {G V : Type*} [MeasurableSpace G] [NormedAddCommGroup V]
    [NormedSpace ℂ V] (μ : Measure G) (ρ : G → V → V) (k : G → ℂ) (v : V) : V :=
  ∫ g', k g' • ρ g' v ∂μ

/-- Inverse Bochner wavelet transform as a relative convolution: $\mathcal{M}_{w_0} f = A_f w_0$
(`epal-real-complex-tech.tex:1825-1827`). -/
theorem inverseWaveletBochner_eq_relativeConvolution {G V : Type*} [MeasurableSpace G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (μ : Measure G) (ρ : G → V → V) (w₀ : V)
    (f : G → ℂ) :
    inverseWaveletBochner μ ρ w₀ f = relativeConvolution μ ρ f w₀ := by
  rw [inverseWaveletBochner_def, relativeConvolution]

/-- Left group convolution operator $(K u)(h) = \int_G k(g') u(g'^{-1} h)\,d\mu(g')$. -/
def groupLeftConvolution {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    (k u : G → ℂ) (h : G) : ℂ :=
  ∫ g', k g' * leftRegularFun g' u h ∂μ

/-- **Corollary 6.3 (`epal-real-complex-tech.tex:1828-1832`)**: A continuous linear covariant
transform $\mathcal{W}_F$ intertwines left group convolution $K$ with relative convolution $A_k$:
$K(\mathcal{W}_F v) = \mathcal{W}_F(A_k v)$. -/
theorem groupLeftConvolution_covariantTransform {G V : Type*} [Group G]
    [MeasurableSpace G] (μ : Measure G) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (ρ : ContRepresentation ℂ G V) (F : V →L[ℂ] ℂ) (k : G → ℂ) (v : V)
    (hint : Integrable (fun g' ↦ k g' • ρ g' v) μ) (h : G) :
    groupLeftConvolution μ k (covariantTransform (fun g ↦ ρ g) F v) h =
      covariantTransform (fun g ↦ ρ g) F (relativeConvolution μ (fun g ↦ ρ g) k v) h := by
  let L : V →L[ℂ] ℂ := F.comp (ρ h⁻¹)
  have hcomm := (L.restrictScalars ℝ).integral_comp_comm hint
  dsimp [L] at hcomm
  rw [covariantTransform_apply, relativeConvolution, ← hcomm, groupLeftConvolution]
  refine integral_congr_ae (Eventually.of_forall fun g' ↦ ?_)
  dsimp only
  rw [map_smul, map_smul, smul_eq_mul, leftRegularFun_apply, covariantTransform_apply,
    mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp]

/-! ### Section 6.2: Proposition 6.4 (`pr:intertw-inverse-tr`), Corollary 6.5, and Remark 6.6 -/

/-- **Proposition 6.4 (`pr:intertw-inverse-tr`, `eq:inv-transform-intertwine`)**: For any left
Haar (left-translation-invariant) measure $\mu$ on $G$, the Bochner inverse wavelet transform
intertwines $\Lambda(g)$ and $\rho(g)$: $\mathcal{M}_{w_0}(\Lambda(g) f) =
\rho(g)(\mathcal{M}_{w_0} f)$. -/
theorem inverseWaveletBochner_leftRegularFun {G V : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (ρ : ContRepresentation ℂ G V) (w₀ : V) (g : G) (f : G → ℂ) :
    inverseWaveletBochner μ (fun h ↦ ρ h) w₀ (leftRegularFun g f) =
      ρ g (inverseWaveletBochner μ (fun h ↦ ρ h) w₀ f) := by
  rw [inverseWaveletBochner_def, inverseWaveletBochner_def]
  simp_rw [leftRegularFun_apply]
  have hcongr : (fun h : G ↦ f (g⁻¹ * h) • ρ h w₀) =
      fun h : G ↦ f (g⁻¹ * h) • ρ (g * (g⁻¹ * h)) w₀ := by
    ext h; rw [mul_inv_cancel_left]
  rw [hcongr, integral_mul_left_eq_self (fun u : G ↦ f u • ρ (g * u) w₀) g⁻¹]
  have hact : (fun u : G ↦ f u • ρ (g * u) w₀) =
      fun u : G ↦ ρ g (f u • ρ u w₀) := by
    ext u
    rw [map_smul, map_mul, mul_apply_eq_comp]
  rw [hact]
  let φ : G → V := fun u ↦ f u • ρ u w₀
  by_cases hint : Integrable φ μ
  · change ∫ u : G, ρ g (φ u) ∂μ = ρ g (∫ u : G, φ u ∂μ)
    exact ((ρ g).restrictScalars ℝ).integral_comp_comm hint
  · have hn : ¬ Integrable (fun u : G ↦ ρ g (φ u)) μ := by
      intro hi
      have hi_inv := ((ρ g⁻¹).restrictScalars ℝ).integrable_comp hi
      refine hint (hi_inv.congr (Eventually.of_forall fun u ↦ ?_))
      change ((ρ g⁻¹) * (ρ g)) (φ u) = φ u
      rw [← map_mul, inv_mul_cancel, map_one, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_apply]
    change ∫ u : G, ρ g (φ u) ∂μ = ρ g (∫ u : G, φ u ∂μ)
    rw [integral_undef hn, integral_undef hint, map_zero]

/-- **Corollary 6.5 (`co:lambda`)**: The image $\mathcal{M}_{w_0}(S) \subseteq V$ of any
left-shift-invariant set $S \subseteq (G \to \mathbb{C})$ under `inverseWaveletBochner` is
invariant under $\rho(g)$. -/
theorem mem_image_inverseWaveletBochner_of_leftInvariant {G V : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] (μ : Measure G)
    [μ.IsMulLeftInvariant] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (ρ : ContRepresentation ℂ G V) (w₀ : V) {S : Set (G → ℂ)}
    (hS : ∀ (g : G), ∀ f ∈ S, leftRegularFun g f ∈ S) (g : G) {v : V}
    (hv : v ∈ inverseWaveletBochner μ (fun h ↦ ρ h) w₀ '' S) :
    ρ g v ∈ inverseWaveletBochner μ (fun h ↦ ρ h) w₀ '' S := by
  rcases hv with ⟨f, hf, rfl⟩
  exact ⟨leftRegularFun g f, hS g f hf,
    inverseWaveletBochner_leftRegularFun μ ρ w₀ g f⟩

/-- **Remark 6.6 (`re:intertw-inverse-ext`)**: Every left-invariant pairing $P$ on `AffGroup`
(linear or nonlinear) intertwines `leftRegularFun g₀` with `affQuasiRegInftyFun g₀` when paired
against a reconstructing profile $w_0$ under `affQuasiRegInftyFun`. -/
theorem pairingContravariant_affQuasiRegInftyFun_intertwines {U₁ U₂ W : Type*}
    {P : (AffGroup → U₁) → (AffGroup → U₂) → W} (hP : IsLeftInvariantPairing P)
    (w₀ : ℝ → U₂) (g₀ : AffGroup) (f : AffGroup → U₁) (x : ℝ) :
    P (leftRegularFun g₀ f) (fun h ↦ w₀ ((x - h.shift) / h.scale)) =
      P f (fun h ↦ w₀ (((x - g₀.shift) / g₀.scale - h.shift) / h.scale)) := by
  rw [isLeftInvariantPairing_def] at hP
  have hinv := hP g₀⁻¹ (leftRegularFun g₀ f) (fun h ↦ w₀ ((x - h.shift) / h.scale))
  have hcancel : leftRegularFun g₀⁻¹ (leftRegularFun g₀ f) = f := by
    ext h; simp [leftRegularFun_apply]
  have hrhs : leftRegularFun g₀⁻¹ (fun h ↦ w₀ ((x - h.shift) / h.scale)) =
      fun h ↦ w₀ (((x - g₀.shift) / g₀.scale - h.shift) / h.scale) := by
    ext h
    simp only [leftRegularFun_apply, inv_inv, AffGroup.mul_scale, AffGroup.mul_shift]
    congr 1
    field_simp [g₀.scale_ne_zero, h.scale_ne_zero]
    ring
  rw [hcancel, hrhs] at hinv
  exact hinv.symm

/-- Specialization of Remark 6.6 (`re:intertw-inverse-ext`) to `hardyPairingAff`. -/
theorem hardyPairingAff_affQuasiRegInftyFun_intertwines (w₀ : ℝ → ℂ) (g₀ : AffGroup)
    (f : AffGroup → ℂ) (x : ℝ) :
    hardyPairingAff (leftRegularFun g₀ f) (fun h ↦ affQuasiRegInftyFun h w₀ x) =
      affQuasiRegInftyFun g₀
        (fun y ↦ hardyPairingAff f (fun h ↦ affQuasiRegInftyFun h w₀ y)) x := by
  simp_rw [affQuasiRegInftyFun_apply]
  exact pairingContravariant_affQuasiRegInftyFun_intertwines isLeftInvariantPairing_hardyPairingAff
    w₀ g₀ f x

/-- Specialization of Remark 6.6 (`re:intertw-inverse-ext`) to `supPairing` and general
`affQuasiRegFun p`. -/
theorem supPairing_affQuasiRegFun_intertwines (p : ℝ) (w₀ : ℝ → ℂ) (g₀ : AffGroup)
    (f : AffGroup → ℂ) (x : ℝ) :
    supPairing (leftRegularFun g₀ f) (fun h ↦ affQuasiRegFun p h w₀ x) =
      ENNReal.ofReal (g₀.scale ^ (-(1 / p))) *
        supPairing f (fun h ↦ affQuasiRegFun p h w₀ ((x - g₀.shift) / g₀.scale)) := by
  have hP := isLeftInvariantPairing_supPairing (G := AffGroup)
  rw [isLeftInvariantPairing_def] at hP
  have hinv := hP g₀⁻¹ (leftRegularFun g₀ f) (fun h ↦ affQuasiRegFun p h w₀ x)
  have hcancel : leftRegularFun g₀⁻¹ (leftRegularFun g₀ f) = f := by
    ext h; simp [leftRegularFun_apply]
  rw [hcancel] at hinv
  rw [← hinv, supPairing_def, supPairing_def, ENNReal.mul_iSup]
  refine iSup_congr fun h ↦ ?_
  have hact : leftRegularFun g₀⁻¹ (fun k ↦ affQuasiRegFun p k w₀ x) h =
      ((g₀.scale ^ (-(1 / p)) : ℝ) : ℂ) *
        affQuasiRegFun p h w₀ ((x - g₀.shift) / g₀.scale) := by
    rw [leftRegularFun_apply, inv_inv, affQuasiRegFun_def, affQuasiRegFun_def, AffGroup.mul_scale,
      AffGroup.mul_shift, Real.mul_rpow g₀.scale_pos.le h.scale_pos.le, Complex.ofReal_mul,
      mul_assoc]
    congr 3
    field_simp [g₀.scale_ne_zero, h.scale_ne_zero]
    ring
  rw [hact, mul_left_comm (f h), eNorm_mul, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg g₀.scale_pos.le _)]

/-- Specialization of Remark 6.6 (`re:intertw-inverse-ext`) to `hardySupPairingAffNN`. -/
theorem hardySupPairingAffNN_affQuasiRegInftyFun_intertwines (w₀ : ℝ → ℝ≥0∞) (g₀ : AffGroup)
    (f : AffGroup → ℝ≥0∞) (x : ℝ) :
    hardySupPairingAffNN (leftRegularFun g₀ f) (fun h ↦ w₀ ((x - h.shift) / h.scale)) =
      hardySupPairingAffNN f
        (fun h ↦ w₀ (((x - g₀.shift) / g₀.scale - h.shift) / h.scale)) :=
  pairingContravariant_affQuasiRegInftyFun_intertwines isLeftInvariantPairing_hardySupPairingAffNN
    w₀ g₀ f x

/-! ### Section 6.3: Proposition 6.7 (`pr:inducer-wave-intertw`) and Corollary 6.8 -/

/-- Right shift action $(R(g) u)(h) = u(h g)$ on functions over a group $G$. -/
def rightRegularFun {G U : Type*} [Mul G] (g : G) (u : G → U) (h : G) : U :=
  u (h * g)

@[simp]
theorem rightRegularFun_apply {G U : Type*} [Mul G] (g : G) (u : G → U) (h : G) :
    rightRegularFun g u h = u (h * g) := by rfl

/-- Associated left action $(\rho_B(g) F)(v) = F(\rho(g^{-1}) v)$ on fiducial operators
(`eq:fiducial-action`). -/
def fiducialAction {G V U : Type*} [Inv G] (ρ : G → V → V) (g : G) (F : V → U) (v : V) : U :=
  F (ρ g⁻¹ v)

@[simp]
theorem fiducialAction_apply {G V U : Type*} [Inv G] (ρ : G → V → V) (g : G) (F : V → U) (v : V) :
    fiducialAction ρ g F v = F (ρ g⁻¹ v) := by rfl

theorem fiducialAction_one {G V U : Type*} [Group G] {ρ : G → V → V}
    (h1 : ∀ v : V, ρ 1 v = v) (F : V → U) :
    fiducialAction ρ 1 F = F := by
  ext v; simp [fiducialAction, h1]

theorem fiducialAction_mul {G V U : Type*} [Group G] {ρ : G → V → V}
    (hρ : ∀ (g₁ g₂ : G) (v : V), ρ (g₁ * g₂) v = ρ g₁ (ρ g₂ v)) (g₁ g₂ : G) (F : V → U) :
    fiducialAction ρ (g₁ * g₂) F = fiducialAction ρ g₁ (fiducialAction ρ g₂ F) := by
  ext v
  simp only [fiducialAction_apply, mul_inv_rev, hρ]

/-- **Proposition 6.7 (`pr:inducer-wave-intertw`, `eq:cov-trans-intertw-right`)**: The covariant
transform intertwines right shifts $R(g)$ on $G$ with `fiducialAction ρ g` on fiducial operators:
$R(g) \circ \mathcal{W}_F = \mathcal{W}_{\rho_B(g) F}$. -/
theorem rightRegularFun_covariantTransform {G V U : Type*} [Group G] {ρ : G → V → V}
    (hρ : ∀ (g₁ g₂ : G) (v : V), ρ (g₁ * g₂) v = ρ g₁ (ρ g₂ v)) (g : G) (F : V → U) (v : V) :
    rightRegularFun g (covariantTransform ρ F v) =
      covariantTransform ρ (fiducialAction ρ g F) v := by
  ext h
  simp only [rightRegularFun_apply, covariantTransform_apply, fiducialAction_apply,
    mul_inv_rev, hρ]

/-- Left-invariant directional derivative $(\mathfrak{L}_\gamma u)(g) =
\left.\frac{d}{dt}\right|_{t=0} u(g \cdot \gamma(t))$ along a curve $\gamma : \mathbb{R} \to G$. -/
def leftInvariantDeriv {G : Type*} [Mul G] (γ : ℝ → G) (u : G → ℂ) (g : G) : ℂ :=
  deriv (fun t : ℝ ↦ u (g * γ t)) 0

/-- Infinitesimal fiducial action $(d\rho_B^\gamma F)(v) = \left.\frac{d}{dt}\right|_{t=0}
(\rho_B(\gamma(t)) F)(v)$ along a curve $\gamma : \mathbb{R} \to G$. -/
def derivedFiducialAction {G V : Type*} [Inv G] (ρ : G → V → V) (γ : ℝ → G) (F : V → ℂ)
    (v : V) : ℂ :=
  deriv (fun t : ℝ ↦ fiducialAction ρ (γ t) F v) 0

/-- Fundamental identity underlying Corollary 6.8 (`co:cauchy-riemann`):
$(\mathfrak{L}_\gamma (\mathcal{W}_F v))(g) = (d\rho_B^\gamma F)(\rho(g^{-1}) v)$. -/
theorem leftInvariantDeriv_covariantTransform {G V : Type*} [Group G] {ρ : G → V → V}
    (hρ : ∀ (g₁ g₂ : G) (v : V), ρ (g₁ * g₂) v = ρ g₁ (ρ g₂ v)) (γ : ℝ → G) (F : V → ℂ)
    (v : V) (g : G) :
    leftInvariantDeriv γ (covariantTransform ρ F v) g =
      derivedFiducialAction ρ γ F (ρ g⁻¹ v) := by
  unfold leftInvariantDeriv derivedFiducialAction
  congr 1
  ext t
  simpa only [rightRegularFun, covariantTransform_apply] using
    congrFun (rightRegularFun_covariantTransform hρ (γ t) F v) g

/-- **Corollary 6.8 — Sharp Fiducial Form (`co:cauchy-riemann`, repaired)**: If a fiducial
functional $F : V \to \mathbb{C}$ satisfies $\sum_{j \in s} a_j (d\rho_B^{\gamma_j} F)(w) = 0$ for
all $w \in V$, then for every $v \in V$ and $g \in G$,
$\sum_{j \in s} a_j (\mathfrak{L}_{\gamma_j} (\mathcal{W}_F v))(g) = 0$ (with unconjugated
$a_j$). -/
theorem sum_smul_leftInvariantDeriv_covariantTransform_eq_zero {ι G V : Type*} [Group G]
    {ρ : G → V → V} (hρ : ∀ (g₁ g₂ : G) (v : V), ρ (g₁ * g₂) v = ρ g₁ (ρ g₂ v))
    (s : Finset ι) (a : ι → ℂ) (γ : ι → ℝ → G) (F : V → ℂ)
    (hnull : ∀ w : V, ∑ j ∈ s, a j * derivedFiducialAction ρ (γ j) F w = 0) (v : V) (g : G) :
    ∑ j ∈ s, a j * leftInvariantDeriv (γ j) (covariantTransform ρ F v) g = 0 := by
  simp_rw [leftInvariantDeriv_covariantTransform hρ _ F v g]
  exact hnull (ρ g⁻¹ v)

/-- **Corollary 6.8 — Mother-Wavelet Conjugate Form (`co:cauchy-riemann` /
`ex:cauchy-riemann-wav`)**: For a unitary representation $\rho$ on a complex inner product space
$H$, if a mother wavelet $v_0 \in H$ has differentiable orbits along $\gamma_j$ at $t = 0$ and
satisfies $\sum_{j \in s} a_j \cdot \left.\frac{d}{dt}\right|_{t=0} (\rho(\gamma_j(t)) v_0) = 0$,
then for every $v \in H$ and $g \in G$,
$\sum_{j \in s} \overline{a_j} (\mathfrak{L}_{\gamma_j} (\mathcal{W}_{v_0}^\rho v))(g) = 0$. -/
theorem sum_conj_smul_leftInvariantDeriv_waveletTransform_eq_zero {ι G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary) (s : Finset ι) (a : ι → ℂ)
    (γ : ι → ℝ → G) (v₀ : H)
    (hdiff : ∀ j ∈ s, DifferentiableAt ℝ (fun t : ℝ ↦ ρ (γ j t) v₀) 0)
    (hnull : ∑ j ∈ s, a j • deriv (fun t : ℝ ↦ ρ (γ j t) v₀) 0 = 0) (v : H) (g : G) :
    ∑ j ∈ s, star (a j) * leftInvariantDeriv (γ j) (waveletTransform ρ v₀ v) g = 0 := by
  let w : H := ρ g⁻¹ v
  let L_lin : H →ₗ[ℝ] ℂ :=
    { toFun := fun u ↦ ⟪u, w⟫_ℂ
      map_add' := fun u₁ u₂ ↦ inner_add_left u₁ u₂ w
      map_smul' := fun r u ↦ by
        change ⟪(r : ℂ) • u, w⟫_ℂ = (r : ℂ) * ⟪u, w⟫_ℂ
        rw [inner_smul_left, Complex.conj_ofReal] }
  let L : H →L[ℝ] ℂ := L_lin.mkContinuous ‖w‖ fun u ↦
    (norm_inner_le_norm u w).trans_eq (mul_comm _ _)
  have hterm : ∀ j ∈ s,
      leftInvariantDeriv (γ j) (waveletTransform ρ v₀ v) g =
        ⟪deriv (fun t : ℝ ↦ ρ (γ j t) v₀) 0, w⟫_ℂ := by
    intro j hj
    unfold leftInvariantDeriv
    have hfun : (fun t : ℝ ↦ waveletTransform ρ v₀ v (g * γ j t)) =
        L ∘ fun t : ℝ ↦ ρ (γ j t) v₀ := by
      ext t
      dsimp only [Function.comp_apply]
      rw [waveletTransform_eq_inner_of_isUnitary hρ]
      let U : H →ₗᵢ[ℂ] H :=
        { toLinearMap := (ρ g⁻¹).toLinearMap
          norm_map' := hρ.norm_map g⁻¹ }
      have h1 := (U.inner_map_map (ρ (g * γ j t) v₀) v).symm
      change ⟪ρ (g * γ j t) v₀, v⟫_ℂ = ⟪((ρ g⁻¹) * (ρ (g * γ j t))) v₀, ρ g⁻¹ v⟫_ℂ at h1
      rw [h1, ← map_mul, inv_mul_cancel_left]
      rfl
    rw [hfun, (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hdiff j hj).hasDerivAt).deriv]
    rfl
  have hsum : ∑ j ∈ s, star (a j) * leftInvariantDeriv (γ j) (waveletTransform ρ v₀ v) g =
      ∑ j ∈ s, ⟪a j • deriv (fun t : ℝ ↦ ρ (γ j t) v₀) 0, w⟫_ℂ := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hterm j hj, inner_smul_left]
    rfl
  rw [hsum, ← sum_inner, hnull, inner_zero_left]

/-! ### Section 6.4: Counterexample to Literal Conjugation on Fiducial Operators and Examples -/

/-- Canonical dilation one-parameter subgroup $A(t) = (e^t, 0)$ of `AffGroup`
(`eq:subgroups-A-N`). -/
def affOneParamA (t : ℝ) : AffGroup :=
  ⟨Real.exp t, Real.exp_pos t, 0⟩

/-- Canonical translation one-parameter subgroup $N(t) = (1, t)$ of `AffGroup`
(`eq:subgroups-A-N`). -/
def affOneParamN (t : ℝ) : AffGroup :=
  ⟨1, one_pos, t⟩

@[simp]
theorem affOneParamA_zero : affOneParamA 0 = 1 := by
  ext <;> simp [affOneParamA]

@[simp]
theorem affOneParamN_zero : affOneParamN 0 = 1 := by
  ext <;> simp [affOneParamN]

theorem affOneParamA_add (s t : ℝ) : affOneParamA (s + t) = affOneParamA s * affOneParamA t := by
  ext <;> simp [affOneParamA, Real.exp_add]

theorem affOneParamN_add (s t : ℝ) : affOneParamN (s + t) = affOneParamN s * affOneParamN t := by
  ext <;> simp [affOneParamN, add_comm]

/-- Representation $\rho_\infty^{L^1}$ of `AffGroup` on $L^1(\mathbb{R})$ acting by
$[\rho_\infty^{L^1}(a, b) f](x) = f((x - b) / a)$. -/
def affQuasiRegInftyOnL1 : ContRepresentation ℂ AffGroup (Lp ℂ 1 (volume : Measure ℝ)) :=
  .ofMonoidHom
    { toFun g := (g.scale : ℂ) • (affQuasiRegLp 1 g).toLinearIsometry.toContinuousLinearMap
      map_one' := by
        ext f : 1
        rw [one_apply_eq_self]
        refine Lp.ext ?_
        filter_upwards [ae_of_ae_eq (Lp.coeFn_smul ((1 : AffGroup).scale : ℂ)
          (affQuasiRegLp 1 1 f)), ae_of_ae_eq (coeFn_affQuasiRegLp 1 f)] with x h1 h2
        change (((1 : AffGroup).scale : ℂ) • affQuasiRegLp 1 1 f : Lp ℂ 1 volume) x = f x
        rw [h1, Pi.smul_apply, AffGroup.one_scale, Complex.ofReal_one, one_smul, h2]
        simp [affQuasiRegFun_def]
      map_mul' g₁ g₂ := by
        ext f : 1
        change ((g₁ * g₂).scale : ℂ) • affQuasiRegLp 1 (g₁ * g₂) f =
          (((g₁.scale : ℂ) • (affQuasiRegLp 1 g₁).toLinearIsometry.toContinuousLinearMap) *
            ((g₂.scale : ℂ) • (affQuasiRegLp 1 g₂).toLinearIsometry.toContinuousLinearMap)) f
        rw [mul_apply_eq_comp, smul_apply, smul_apply, map_smul, AffGroup.mul_scale,
          Complex.ofReal_mul]
        change ((g₁.scale : ℂ) * (g₂.scale : ℂ)) • affQuasiRegLp 1 (g₁ * g₂) f =
          (g₁.scale : ℂ) • (g₂.scale : ℂ) • affQuasiRegLp 1 g₁ (affQuasiRegLp 1 g₂ f)
        rw [smul_smul]
        congr 1
        refine Lp.ext ?_
        let f₂ := affQuasiRegLp 1 g₂ f
        filter_upwards [ae_of_ae_eq (coeFn_affQuasiRegLp (g₁ * g₂) f),
          ae_of_ae_eq (coeFn_affQuasiRegLp g₁ f₂),
          ae_eq_comp_qmp (quasiMeasurePreserving_affineMap g₁)
            (coeFn_affQuasiRegLp g₂ f)] with x h1 h2 h3
        rw [h1, h2, affQuasiRegFun_def, affQuasiRegFun_def, h3]
        simp only [affQuasiRegFun_def, AffGroup.mul_scale, AffGroup.mul_shift, ENNReal.toReal_one,
          div_one, Real.rpow_neg_one, Complex.ofReal_inv, mul_inv_rev]
        have harg : (x - (g₁.scale * g₂.shift + g₁.shift)) / (g₁.scale * g₂.scale) =
            ((x - g₁.shift) / g₁.scale - g₂.shift) / g₂.scale := by
          field_simp [g₁.scale_ne_zero, g₂.scale_ne_zero]; ring
        rw [harg]
        push_cast; ring }

theorem coeFn_affQuasiRegInftyOnL1 (g : AffGroup) (f : Lp ℂ 1 (volume : Measure ℝ)) :
    ⇑(affQuasiRegInftyOnL1 g f) =ᵐ[volume] affQuasiRegInftyFun g f := by
  change ⇑((g.scale : ℂ) • affQuasiRegLp 1 g f) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul (g.scale : ℂ) (affQuasiRegLp 1 g f),
    coeFn_affQuasiRegLp g f] with x h1 h2
  rw [h1, Pi.smul_apply, h2, affQuasiRegFun_def, ENNReal.toReal_one, div_one, Real.rpow_neg_one,
    Complex.ofReal_inv, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr g.scale_ne_zero), one_mul,
    affQuasiRegInftyFun_apply]

private lemma norm_sub_ofReal_ge_im (z : ℂ) (y : ℝ) (hz : 0 < z.im) :
    z.im ≤ ‖z - (y : ℂ)‖ := by
  have him : (z - (y : ℂ)).im = z.im := by simp
  have hle := Complex.abs_im_le_norm (z - (y : ℂ))
  rwa [him, abs_of_pos hz] at hle

private lemma integrable_div_uhp_of_l1 (f : Lp ℂ 1 (volume : Measure ℝ)) {z : ℂ}
    (hz : 0 < z.im) :
    Integrable (fun y : ℝ ↦ f y / (z - (y : ℂ))) volume := by
  have hf : Integrable (f : ℝ → ℂ) volume := L1.integrable_coeFn f
  have hinv_cont : Continuous fun y : ℝ ↦ (z - (y : ℂ))⁻¹ :=
    Continuous.inv₀ (continuous_const.sub Complex.continuous_ofReal) fun y h0 ↦ by
      have him := congrArg Complex.im h0
      simp [hz.ne'] at him
  refine (hf.norm.const_mul z.im⁻¹).mono'
    (hf.aestronglyMeasurable.mul hinv_cont.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
  change ‖f y * (z - (y : ℂ))⁻¹‖ ≤ z.im⁻¹ * ‖f y‖
  rw [norm_mul, norm_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ hz (norm_sub_ofReal_ge_im z y hz)) (norm_nonneg _)

/-- Continuous linear functional $F_+ : L^1(\mathbb{R}) \toL[\mathbb{C}] \mathbb{C}$ realizing
`cauchyFiducialPos` (`eq:cauchy-pm`). -/
def cauchyFiducialPosCLM : Lp ℂ 1 (volume : Measure ℝ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ cauchyFiducialPos f
      map_add' := fun f₁ f₂ ↦ by
        simp only [cauchyFiducialPos_def]
        have hcongr : (fun x : ℝ ↦ (f₁ + f₂) x / (Complex.I - (x : ℂ))) =ᵐ[volume]
            fun x : ℝ ↦ f₁ x / (Complex.I - (x : ℂ)) + f₂ x / (Complex.I - (x : ℂ)) := by
          filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
          rw [hx, Pi.add_apply, add_div]
        rw [integral_congr_ae hcongr,
          integral_add (integrable_div_uhp_of_l1 f₁ (by simp))
            (integrable_div_uhp_of_l1 f₂ (by simp)), mul_add]
      map_smul' := fun c f ↦ by
        simp only [cauchyFiducialPos_def]
        have hcongr : (fun x : ℝ ↦ (c • f) x / (Complex.I - (x : ℂ))) =ᵐ[volume]
            fun x : ℝ ↦ c * (f x / (Complex.I - (x : ℂ))) := by
          filter_upwards [Lp.coeFn_smul c f] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
        rw [RingHom.id_apply, integral_congr_ae hcongr, integral_const_mul, smul_eq_mul]
        ring }
    Real.pi⁻¹ fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, cauchyFiducialPos_def]
      rw [norm_mul, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one, L1.norm_eq_integral_norm]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono (integrable_div_uhp_of_l1 f (by simp)).norm
          (L1.integrable_coeFn f).norm fun x ↦ ?_)
      rw [norm_div]
      exact div_le_self (norm_nonneg _) (by simpa using norm_sub_ofReal_ge_im Complex.I x (by simp))

@[simp]
theorem cauchyFiducialPosCLM_apply (f : Lp ℂ 1 (volume : Measure ℝ)) :
    cauchyFiducialPosCLM f = cauchyFiducialPos f := by rfl

/-- Explicit integral formula for the covariant transform of `cauchyFiducialPosCLM` under
`affQuasiRegInftyOnL1`. -/
theorem covariantTransform_affQuasiRegInftyOnL1_cauchyFiducialPosCLM
    (f : Lp ℂ 1 (volume : Measure ℝ)) (g : AffGroup) :
    covariantTransform (fun h ↦ affQuasiRegInftyOnL1 h) cauchyFiducialPosCLM f g =
      ((Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ y : ℝ, f y / ((g.shift : ℂ) + (g.scale : ℂ) * Complex.I - (y : ℂ)) := by
  rw [covariantTransform_apply, cauchyFiducialPosCLM_apply]
  have hae : cauchyFiducialPos (affQuasiRegInftyOnL1 g⁻¹ f) =
      cauchyFiducialPos (affQuasiRegInftyFun g⁻¹ f) := by
    rw [cauchyFiducialPos_def, cauchyFiducialPos_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [coeFn_affQuasiRegInftyOnL1 g⁻¹ f] with x hx
    rw [hx]
  rw [hae]
  have hin : affQuasiRegInftyFun g⁻¹ f = affQuasiRegFun (1 / 0) g⁻¹ f := by
    ext x
    simp [affQuasiRegInftyFun_apply, affQuasiRegFun_def]
  rw [hin]
  have hc := covariantTransform_cauchyFiducialPos_eq 0 f g
  rw [covariantTransform_apply] at hc
  have hzero : affQuasiRegFun (1 / 0) g⁻¹ f = affQuasiRegFun 0 g⁻¹ f := by
    ext x; simp [affQuasiRegFun_def]
  rw [hzero, hc, div_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, cauchyIntegral_def,
    ← mul_assoc, ← integral_const_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hconst : (-2 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)⁻¹ =
      -(((Real.pi : ℂ) * Complex.I)⁻¹) := by
    field_simp [hpi, Complex.I_ne_zero]
  rw [hconst, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hden₁ : (y : ℂ) - ((g.shift : ℂ) + (g.scale : ℂ) * Complex.I) ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0; simp [g.scale_ne_zero] at him
  have hden₂ : (g.shift : ℂ) + (g.scale : ℂ) * Complex.I - (y : ℂ) ≠ 0 := by
    intro h0; exact hden₁ (by linear_combination -h0)
  field_simp [hpi, Complex.I_ne_zero, hden₁, hden₂]
  rw [← div_neg, neg_sub]

private lemma derivedFiducialAction_cauchyFiducialPosCLM_A (f : Lp ℂ 1 (volume : Measure ℝ)) :
    derivedFiducialAction (fun h ↦ affQuasiRegInftyOnL1 h) affOneParamA cauchyFiducialPosCLM f =
      -(Real.pi : ℂ)⁻¹ * ∫ y : ℝ, f y / (Complex.I - (y : ℂ)) ^ 2 := by
  unfold derivedFiducialAction
  have hfun : (fun t : ℝ ↦ fiducialAction (fun h ↦ affQuasiRegInftyOnL1 h) (affOneParamA t)
        cauchyFiducialPosCLM f) =
      fun t : ℝ ↦ ((Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ y : ℝ, f y / ((Real.exp t : ℂ) * Complex.I - (y : ℂ)) := by
    ext t
    have hc := covariantTransform_affQuasiRegInftyOnL1_cauchyFiducialPosCLM f (affOneParamA t)
    simpa [covariantTransform_apply, fiducialAction, affOneParamA] using hc
  rw [hfun]
  let F : ℝ → ℝ → ℂ := fun t y ↦ f y / ((Real.exp t : ℂ) * Complex.I - (y : ℂ))
  let F' : ℝ → ℝ → ℂ := fun t y ↦
    -(Real.exp t : ℂ) * Complex.I * f y / ((Real.exp t : ℂ) * Complex.I - (y : ℂ)) ^ 2
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let s : Set ℝ := Metric.ball 0 (Real.log 2)
  have hs : s ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hlog_pos
  have hf_int : Integrable (f : ℝ → ℂ) volume := L1.integrable_coeFn f
  have him_exp : ∀ t : ℝ, 0 < ((Real.exp t : ℂ) * Complex.I).im := fun t ↦ by
    rw [Complex.mul_I_im, Complex.ofReal_re]
    exact Real.exp_pos t
  have hF_meas : ∀ᶠ t : ℝ in 𝓝 0, AEStronglyMeasurable (F t) volume :=
    Eventually.of_forall fun t ↦
      (integrable_div_uhp_of_l1 f (z := (Real.exp t : ℂ) * Complex.I)
        (him_exp t)).aestronglyMeasurable
  have hF0_int : Integrable (F 0) volume := by
    simpa [F] using integrable_div_uhp_of_l1 f (z := Complex.I) (by simp)
  have hF'0_meas : AEStronglyMeasurable (F' 0) volume := by
    have hcont : Continuous fun y : ℝ ↦ (Complex.I - (y : ℂ))⁻¹ ^ 2 :=
      (Continuous.inv₀ (continuous_const.sub Complex.continuous_ofReal) fun y h0 ↦ by
        have him := congrArg Complex.im h0; simp at him).pow 2
    have heq : F' 0 = fun y : ℝ ↦ (-Complex.I * f y) * ((Complex.I - (y : ℂ))⁻¹ ^ 2) := by
      ext y; dsimp only [F']; simp [div_eq_mul_inv, inv_pow]
    rw [heq]
    exact (hf_int.const_mul _).aestronglyMeasurable.mul hcont.aestronglyMeasurable
  have h_bound : ∀ᵐ y : ℝ ∂volume, ∀ t ∈ s, ‖F' t y‖ ≤ 8 * ‖f y‖ :=
    Eventually.of_forall fun y t ht ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht
      have hlo : (2⁻¹ : ℝ) < Real.exp t := by
        have h1 : Real.exp (-Real.log 2) < Real.exp t := Real.exp_lt_exp.mpr ht.1
        rwa [Real.exp_neg, Real.exp_log two_pos] at h1
      have hhi : Real.exp t < 2 := by
        have h1 : Real.exp t < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr ht.2
        rwa [Real.exp_log two_pos] at h1
      have hden : (2⁻¹ : ℝ) ≤ ‖(Real.exp t : ℂ) * Complex.I - (y : ℂ)‖ := by
        have hge := norm_sub_ofReal_ge_im ((Real.exp t : ℂ) * Complex.I) y (him_exp t)
        rw [Complex.mul_I_im, Complex.ofReal_re] at hge
        exact hlo.le.trans hge
      dsimp only [F']
      rw [norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg t), Complex.norm_I, mul_one, norm_pow]
      calc
        Real.exp t * ‖f y‖ / ‖(Real.exp t : ℂ) * Complex.I - (y : ℂ)‖ ^ 2
          ≤ (2 * ‖f y‖) / (2⁻¹ : ℝ) ^ 2 := by
            refine div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right hhi.le (norm_nonneg _)) (by positivity)
              (pow_le_pow_left₀ (by positivity) hden 2)
        _ = 8 * ‖f y‖ := by ring
  have h_diff : ∀ᵐ y : ℝ ∂volume, ∀ t ∈ s, HasDerivAt (F · y) (F' t y) t :=
    Eventually.of_forall fun y t _ ↦ by
      have hne : (Real.exp t : ℂ) * Complex.I - (y : ℂ) ≠ 0 := by
        intro h0
        have him := congrArg Complex.im h0
        rw [Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
          Complex.zero_im] at him
        exact (Real.exp_pos t).ne' him
      have hd₁ : HasDerivAt (fun u : ℝ ↦ (Real.exp u : ℂ) * Complex.I - (y : ℂ))
          ((Real.exp t : ℂ) * Complex.I) t := by
        simpa [Complex.real_smul] using
          ((Complex.ofRealCLM.hasDerivAt.scomp t (Real.hasDerivAt_exp t)).mul_const
            Complex.I).sub_const (y : ℂ)
      have hd₂ := (hd₁.inv hne).const_mul (f y)
      convert hd₂ using 1
      · ext u; simp [F, div_eq_mul_inv]
      · dsimp only [F']; field_simp [hne]
  have hint_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF0_int
    hF'0_meas h_bound (hf_int.norm.const_mul 8) h_diff).2
  have htot := hint_deriv.const_mul (((Real.pi : ℂ) * Complex.I)⁻¹)
  rw [htot.deriv]
  dsimp only [F']
  simp only [Real.exp_zero, Complex.ofReal_one, one_mul, neg_one_mul]
  have hpull : (∫ y : ℝ, -Complex.I * f y / (Complex.I - (y : ℂ)) ^ 2) =
      -Complex.I * ∫ y : ℝ, f y / (Complex.I - (y : ℂ)) ^ 2 := by
    simp_rw [mul_div_assoc]
    exact integral_const_mul (-Complex.I) _
  rw [hpull]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi, Complex.I_ne_zero]

private lemma derivedFiducialAction_cauchyFiducialPosCLM_N (f : Lp ℂ 1 (volume : Measure ℝ)) :
    derivedFiducialAction (fun h ↦ affQuasiRegInftyOnL1 h) affOneParamN cauchyFiducialPosCLM f =
      -(((Real.pi : ℂ) * Complex.I)⁻¹) * ∫ y : ℝ, f y / (Complex.I - (y : ℂ)) ^ 2 := by
  unfold derivedFiducialAction
  have hfun : (fun t : ℝ ↦ fiducialAction (fun h ↦ affQuasiRegInftyOnL1 h) (affOneParamN t)
        cauchyFiducialPosCLM f) =
      fun t : ℝ ↦ ((Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ y : ℝ, f y / ((t : ℂ) + Complex.I - (y : ℂ)) := by
    ext t
    have hc := covariantTransform_affQuasiRegInftyOnL1_cauchyFiducialPosCLM f (affOneParamN t)
    simpa [covariantTransform_apply, fiducialAction, affOneParamN] using hc
  rw [hfun]
  let F : ℝ → ℝ → ℂ := fun t y ↦ f y / ((t : ℂ) + Complex.I - (y : ℂ))
  let F' : ℝ → ℝ → ℂ := fun t y ↦ -f y / ((t : ℂ) + Complex.I - (y : ℂ)) ^ 2
  let s : Set ℝ := Metric.ball 0 1
  have hs : s ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
  have hf_int : Integrable (f : ℝ → ℂ) volume := L1.integrable_coeFn f
  have hF_meas : ∀ᶠ t : ℝ in 𝓝 0, AEStronglyMeasurable (F t) volume :=
    Eventually.of_forall fun t ↦
      (integrable_div_uhp_of_l1 f (z := (t : ℂ) + Complex.I) (by simp)).aestronglyMeasurable
  have hF0_int : Integrable (F 0) volume := by
    simpa [F] using integrable_div_uhp_of_l1 f (z := Complex.I) (by simp)
  have hF'0_meas : AEStronglyMeasurable (F' 0) volume := by
    have hcont : Continuous fun y : ℝ ↦ (Complex.I - (y : ℂ))⁻¹ ^ 2 :=
      (Continuous.inv₀ (continuous_const.sub Complex.continuous_ofReal) fun y h0 ↦ by
        have him := congrArg Complex.im h0; simp at him).pow 2
    have heq : F' 0 = fun y : ℝ ↦ (-f y) * ((Complex.I - (y : ℂ))⁻¹ ^ 2) := by
      ext y; dsimp only [F']; simp [div_eq_mul_inv, inv_pow]
    rw [heq]
    exact hf_int.neg.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  have h_bound : ∀ᵐ y : ℝ ∂volume, ∀ t ∈ s, ‖F' t y‖ ≤ ‖f y‖ :=
    Eventually.of_forall fun y t _ ↦ by
      have hden : (1 : ℝ) ≤ ‖(t : ℂ) + Complex.I - (y : ℂ)‖ := by
        simpa using norm_sub_ofReal_ge_im ((t : ℂ) + Complex.I) y (by simp)
      dsimp only [F']
      rw [norm_div, norm_neg, norm_pow]
      exact div_le_self (norm_nonneg _) (one_le_pow₀ hden)
  have h_diff : ∀ᵐ y : ℝ ∂volume, ∀ t ∈ s, HasDerivAt (F · y) (F' t y) t :=
    Eventually.of_forall fun y t _ ↦ by
      have hne : (t : ℂ) + Complex.I - (y : ℂ) ≠ 0 := by
        intro h0; have him := congrArg Complex.im h0; simp at him
      have hd₁ : HasDerivAt (fun u : ℝ ↦ (u : ℂ) + Complex.I - (y : ℂ)) 1 t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t) |>.add_const Complex.I).sub_const
          (y : ℂ)
      have hd₂ := (hd₁.inv hne).const_mul (f y)
      convert hd₂ using 1
      · ext u; simp [F, div_eq_mul_inv]
      · dsimp only [F']; field_simp [hne]
  have hint_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF0_int
    hF'0_meas h_bound hf_int.norm h_diff).2
  have htot := hint_deriv.const_mul (((Real.pi : ℂ) * Complex.I)⁻¹)
  rw [htot.deriv]
  dsimp only [F']
  simp only [Complex.ofReal_zero, zero_add]
  have hpull : (∫ y : ℝ, -f y / (Complex.I - (y : ℂ)) ^ 2) =
      -(∫ y : ℝ, f y / (Complex.I - (y : ℂ)) ^ 2) := by
    simp_rw [neg_div]
    exact integral_neg _
  rw [hpull]
  ring

/-- Universal fiducial annihilation $(-d\rho_B^{\mathsf{A}} + i d\rho_B^{\mathsf{N}}) F_+ = 0$ on
$L^1(\mathbb{R})$. -/
theorem cauchyFiducialPosCLM_null_derived (f : Lp ℂ 1 (volume : Measure ℝ)) :
    (-1 : ℂ) * derivedFiducialAction (fun h ↦ affQuasiRegInftyOnL1 h) affOneParamA
        cauchyFiducialPosCLM f +
      Complex.I * derivedFiducialAction (fun h ↦ affQuasiRegInftyOnL1 h) affOneParamN
        cauchyFiducialPosCLM f = 0 := by
  rw [derivedFiducialAction_cauchyFiducialPosCLM_A, derivedFiducialAction_cauchyFiducialPosCLM_N]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi, Complex.I_ne_zero]
  ring

/-- **Example 6.9 (`ex:cauchy-riemann-wav`)**: For every $f \in L^1(\mathbb{R})$, the Cauchy
covariant transform $\mathcal{W}_{F_+} f$ is annihilated by the Cauchy–Riemann operator
$-\mathfrak{L}_{\mathsf{A}} + i \mathfrak{L}_{\mathsf{N}}$ everywhere on `AffGroup`. -/
theorem cauchyRiemann_covariantTransform_cauchyFiducialPosCLM
    (f : Lp ℂ 1 (volume : Measure ℝ)) (g : AffGroup) :
    (-1 : ℂ) * leftInvariantDeriv affOneParamA
        (covariantTransform (fun h ↦ affQuasiRegInftyOnL1 h) cauchyFiducialPosCLM f) g +
      Complex.I * leftInvariantDeriv affOneParamN
        (covariantTransform (fun h ↦ affQuasiRegInftyOnL1 h) cauchyFiducialPosCLM f) g = 0 := by
  let a : Fin 2 → ℂ := ![-1, Complex.I]
  let γ : Fin 2 → ℝ → AffGroup := ![affOneParamA, affOneParamN]
  have h := sum_smul_leftInvariantDeriv_covariantTransform_eq_zero
    (ρ := fun h ↦ affQuasiRegInftyOnL1 h)
    (fun g₁ g₂ u ↦ by rw [map_mul, mul_apply_eq_comp])
    Finset.univ a γ cauchyFiducialPosCLM
    (fun w ↦ by simpa [Fin.sum_univ_two, a, γ] using cauchyFiducialPosCLM_null_derived w) f g
  simpa [Fin.sum_univ_two, a, γ] using h

/-- **Counterexample & Non-Vacuity for Literal Conjugation in Corollary 6.8
(`co:cauchy-riemann`, `epal-real-complex-tech.tex:1896-1909`)**: On the non-degenerate Banach
representation `affQuasiRegInftyOnL1` of `AffGroup` on $L^1(\mathbb{R})$, the continuous linear
fiducial functional `cauchyFiducialPosCLM` satisfies
$\sum_{j \in \{0, 1\}} a_j d\rho_B^{X_j} F_+ = 0$ on all of $L^1(\mathbb{R})$ with $a_0 = -1$,
$a_1 = i$, and all covariant transforms satisfy $\sum_j a_j \mathfrak{L}_{X_j} (\mathcal{W}_{F_+} f)
= 0$, yet there exists $f_0 \in L^1(\mathbb{R})$ such that the conjugated operator
$\sum_j \overline{a_j} \mathfrak{L}_{X_j} (\mathcal{W}_{F_+} f_0)$ is nonzero at $1 \in
\mathrm{Aff}$ (evaluating to $(-1 + i)/\pi \neq 0$). -/
theorem counterexample_literal_conj_cauchyRiemann_fiducial :
    (∀ w : Lp ℂ 1 (volume : Measure ℝ),
      (-1 : ℂ) * derivedFiducialAction (fun h ↦ affQuasiRegInftyOnL1 h) affOneParamA
          cauchyFiducialPosCLM w +
        Complex.I * derivedFiducialAction (fun h ↦ affQuasiRegInftyOnL1 h) affOneParamN
          cauchyFiducialPosCLM w = 0) ∧
    (∃ f₀ : Lp ℂ 1 (volume : Measure ℝ),
      star (-1 : ℂ) * leftInvariantDeriv affOneParamA
          (covariantTransform (fun h ↦ affQuasiRegInftyOnL1 h) cauchyFiducialPosCLM f₀) 1 +
        star Complex.I * leftInvariantDeriv affOneParamN
          (covariantTransform (fun h ↦ affQuasiRegInftyOnL1 h) cauchyFiducialPosCLM f₀) 1 ≠ 0) := by
  refine ⟨cauchyFiducialPosCLM_null_derived, ?_⟩
  have hm : MemLp ((Icc (0 : ℝ) 1).indicator fun _ : ℝ ↦ (1 : ℂ)) 1 (volume : Measure ℝ) :=
    memLp_indicator_const 1 measurableSet_Icc.nullMeasurableSet (1 : ℂ)
      (Or.inr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  let f₀ : Lp ℂ 1 (volume : Measure ℝ) := hm.toLp ((Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℂ))
  refine ⟨f₀, ?_⟩
  have hact_one : ∀ γ : ℝ → AffGroup,
      leftInvariantDeriv γ
        (covariantTransform (fun h ↦ affQuasiRegInftyOnL1 h) cauchyFiducialPosCLM f₀) 1 =
      derivedFiducialAction (fun h ↦ affQuasiRegInftyOnL1 h) γ cauchyFiducialPosCLM f₀ :=
    fun γ ↦ by
      rw [leftInvariantDeriv_covariantTransform (fun g₁ g₂ u ↦ by rw [map_mul]; rfl),
        inv_one, map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  rw [hact_one affOneParamA, hact_one affOneParamN,
    derivedFiducialAction_cauchyFiducialPosCLM_A, derivedFiducialAction_cauchyFiducialPosCLM_N]
  have hint_val : (∫ y : ℝ, f₀ y / (Complex.I - (y : ℂ)) ^ 2) =
      (-1 + Complex.I) / 2 := by
    have hcongr : (fun y : ℝ ↦ f₀ y / (Complex.I - (y : ℂ)) ^ 2) =ᵐ[volume]
        (Icc (0 : ℝ) 1).indicator fun y : ℝ ↦ (Complex.I - (y : ℂ))⁻¹ ^ 2 := by
      filter_upwards [hm.coeFn_toLp] with y hy
      rw [hy]
      by_cases h : y ∈ Icc (0 : ℝ) 1
      · simp [indicator_of_mem h, div_eq_mul_inv, inv_pow]
      · simp [indicator_of_notMem h]
    rw [integral_congr_ae hcongr, integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ (Complex.I - (u : ℂ))⁻¹)
          ((Complex.I - (y : ℂ))⁻¹ ^ 2) y := fun y _ ↦ by
      have hne : Complex.I - (y : ℂ) ≠ 0 := by
        intro h0; have him := congrArg Complex.im h0; simp at him
      have h1 : HasDerivAt (fun u : ℝ ↦ Complex.I - (u : ℂ)) (-1) y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_sub Complex.I
      convert h1.inv hne using 1
      field_simp [hne]
    have hi : IntervalIntegrable (fun y : ℝ ↦ (Complex.I - (y : ℂ))⁻¹ ^ 2) volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      exact (Continuous.inv₀ (continuous_const.sub Complex.continuous_ofReal) fun y h0 ↦ by
        have him := congrArg Complex.im h0; simp at him).pow 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, sub_zero]
    have hne1 : Complex.I - 1 ≠ 0 := by
      intro h0; have him := congrArg Complex.im h0; simp at him
    field_simp [hne1, Complex.I_ne_zero]
    ring_nf
    simp [pow_three, Complex.I_sq]
  rw [hint_val]
  change starRingEnd ℂ (-1 : ℂ) * _ + starRingEnd ℂ Complex.I * _ ≠ 0
  simp only [map_neg, map_one, Complex.conj_I]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  intro hzero
  have hsimpl : (-1 + Complex.I) / (Real.pi : ℂ) = 0 := by
    calc
      (-1 + Complex.I) / (Real.pi : ℂ)
        = -1 * (-(Real.pi : ℂ)⁻¹ * ((-1 + Complex.I) / 2)) +
            -Complex.I * (-(((Real.pi : ℂ) * Complex.I)⁻¹) * ((-1 + Complex.I) / 2)) := by
            field_simp [hpi, Complex.I_ne_zero]; ring
      _ = 0 := hzero
  have hnum : (-1 : ℂ) + Complex.I = 0 := (div_eq_zero_iff.mp hsimpl).resolve_right hpi
  have him := congrArg Complex.im hnum
  simp at him

/-! ### Section 6.5: Examples 6.9, 6.10, and 6.11 in Explicit Coordinates -/

/-- **Example 6.9 (`ex:cauchy-riemann-wav`, `epal-real-complex-tech.tex:1917`)**: Derived
representation operators $[d\rho_1^{\mathsf{A}} f](x) = -f(x) - x f'(x)$ and
$[d\rho_1^{\mathsf{N}} f](x) = -f'(x)$ at $p = 1$. -/
theorem derived_affQuasiRegFun_one_A {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv (fun t : ℝ ↦ affQuasiRegFun 1 (affOneParamA t) f x) 0 =
      -f x - (x : ℂ) * deriv f x := by
  have hfun : (fun t : ℝ ↦ affQuasiRegFun 1 (affOneParamA t) f x) =
      fun t : ℝ ↦ (Real.exp (-t) : ℂ) * f (x * Real.exp (-t)) := by
    ext t
    simp [affQuasiRegFun_def, affOneParamA, Real.rpow_neg_one, Real.exp_neg, div_eq_mul_inv]
  rw [hfun]
  have hd_exp : HasDerivAt (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) (-1) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg).exp
    simpa using h1.ofReal_comp
  have hd_arg : HasDerivAt (fun t : ℝ ↦ x * Real.exp (-t)) (-x) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).neg).exp).const_mul x
  have hf_at : DifferentiableAt ℝ f (x * Real.exp (-0)) := by simpa using hf
  have hprod : HasDerivAt (fun t : ℝ ↦ (Real.exp (-t) : ℂ) * f (x * Real.exp (-t)))
      ((-1 : ℂ) * f (x * Real.exp (-0)) +
        (Real.exp (-0) : ℂ) * ((-x) • deriv f (x * Real.exp (-0)))) 0 :=
    hd_exp.mul (hf_at.hasDerivAt.scomp (0 : ℝ) hd_arg)
  rw [hprod.deriv]
  simp only [neg_zero, Real.exp_zero, mul_one, Complex.ofReal_one, Complex.real_smul,
    Complex.ofReal_neg]
  ring

theorem derived_affQuasiRegFun_one_N {f : ℝ → ℂ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv (fun t : ℝ ↦ affQuasiRegFun 1 (affOneParamN t) f x) 0 = -deriv f x := by
  have hfun : (fun t : ℝ ↦ affQuasiRegFun 1 (affOneParamN t) f x) =
      fun t : ℝ ↦ f (x - t) := by
    ext t; simp [affQuasiRegFun_def, affOneParamN]
  rw [hfun]
  have hd_arg : HasDerivAt (fun t : ℝ ↦ x - t) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub x
  have hf_at : DifferentiableAt ℝ f (x - 0) := by simpa using hf
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x - t)) ((-1 : ℝ) • deriv f (x - 0)) 0 :=
    hf_at.hasDerivAt.scomp (0 : ℝ) hd_arg
  rw [hcomp.deriv]
  simp

/-- **Example 6.9 (`epal-real-complex-tech.tex:1925-1929`)**: The mother wavelet
$w(x) = (x + i)^{-1}$ satisfies $(-d\rho_1^{\mathsf{A}} - i d\rho_1^{\mathsf{N}}) w = 0$. -/
theorem cauchyKernel_null_derived_affQuasiRegFun (x : ℝ) :
    let w : ℝ → ℂ := fun y ↦ ((y : ℂ) + Complex.I)⁻¹
    (-deriv (fun t : ℝ ↦ affQuasiRegFun 1 (affOneParamA t) w x) 0) -
      Complex.I * deriv (fun t : ℝ ↦ affQuasiRegFun 1 (affOneParamN t) w x) 0 = 0 := by
  intro w
  have hne : (x : ℂ) + Complex.I ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0; simp at him
  have hw_deriv : HasDerivAt w (-(((x : ℂ) + Complex.I) ^ 2)⁻¹) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) + Complex.I) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp.add_const Complex.I
    convert h1.inv hne using 1
    ring
  rw [derived_affQuasiRegFun_one_A hw_deriv.differentiableAt,
    derived_affQuasiRegFun_one_N hw_deriv.differentiableAt, hw_deriv.deriv]
  dsimp only [w]
  field_simp [hne]
  ring

/-- **Example 6.10 (`ex:laplace-wavelet`, `epal-real-complex-tech.tex:1942-1949`)**: The Poisson
kernel `poissonKernelFun` satisfies
$(2 I + 4 x \frac{d}{dx} + (1 + x^2) \frac{d^2}{dx^2}) p = 0$. -/
theorem poissonKernelFun_null_secondOrder_derived (x : ℝ) :
    2 * poissonKernelFun x + 4 * (x : ℂ) * deriv poissonKernelFun x +
      (1 + (x : ℂ) ^ 2) * deriv (deriv poissonKernelFun) x = 0 := by
  have hd₁ : ∀ y : ℝ, HasDerivAt poissonKernelFun
      (((-2 * Real.pi⁻¹ * y / (1 + y ^ 2) ^ 2) : ℝ) : ℂ) y := fun y ↦ by
    have hfn : poissonKernelFun = fun u : ℝ ↦ ((Real.pi⁻¹ * (1 + u ^ 2)⁻¹ : ℝ) : ℂ) :=
      funext poissonKernelFun_def
    rw [hfn]
    have hpos : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add 1
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.pi⁻¹ * (1 + u ^ 2)⁻¹)
        (-2 * Real.pi⁻¹ * y / (1 + y ^ 2) ^ 2) y := by
      convert (h1.inv hpos).const_mul Real.pi⁻¹ using 1
      field_simp [hpos]
    exact h2.ofReal_comp
  have hderiv₁ : deriv poissonKernelFun =
      fun y : ℝ ↦ (((-2 * Real.pi⁻¹ * y / (1 + y ^ 2) ^ 2) : ℝ) : ℂ) :=
    funext fun y ↦ (hd₁ y).deriv
  have hd₂ : HasDerivAt (fun y : ℝ ↦ -2 * Real.pi⁻¹ * y / (1 + y ^ 2) ^ 2)
      ((-2 * Real.pi⁻¹ * (1 + x ^ 2) ^ 2 -
        (-2 * Real.pi⁻¹ * x) * (2 * (1 + x ^ 2) ^ 1 * (2 * x))) / ((1 + x ^ 2) ^ 2) ^ 2) x := by
    have hpos : ((1 : ℝ) + x ^ 2) ^ 2 ≠ 0 := by positivity
    have hnum : HasDerivAt (fun y : ℝ ↦ -2 * Real.pi⁻¹ * y) (-2 * Real.pi⁻¹) x := by
      simpa using (hasDerivAt_id x).const_mul (-2 * Real.pi⁻¹)
    have hbase : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    have hden : HasDerivAt (fun y : ℝ ↦ (1 + y ^ 2) ^ 2) (2 * (1 + x ^ 2) ^ 1 * (2 * x)) x :=
      hbase.pow 2
    exact hnum.div hden hpos
  have hd₂C := hd₂.ofReal_comp
  rw [hderiv₁, hd₂C.deriv, poissonKernelFun_def]
  have hdenC : (1 : ℂ) + (x : ℂ) ^ 2 ≠ 0 := by
    have hp : (0 : ℝ) < 1 + x ^ 2 := by positivity
    exact_mod_cast hp.ne'
  push_cast
  field_simp [hdenC]
  ring

/-- **Example 6.10 (`ex:laplace-wavelet`, `epal-real-complex-tech.tex:1951-1956`)**: In upper
half-plane coordinates $u(a, b) = v(b, a)$ for $v \in C^2(\mathbb{R}^2, \mathbb{C})$, the
left-invariant Casimir/Laplace operator $(\mathfrak{L}_{\mathsf{A}}^2 - \mathfrak{L}_{\mathsf{A}}
+ \mathfrak{L}_{\mathsf{N}}^2) u(a, b)$ equals $a^2 (\Delta v)(b, a)$. -/
theorem laplace_leftInvariantDeriv_eq_planarLaplaceOp {v : ℝ × ℝ → ℂ} (hv : ContDiff ℝ 2 v)
    (g : AffGroup) :
    let u : AffGroup → ℂ := fun h ↦ v (h.shift, h.scale)
    leftInvariantDeriv affOneParamA (leftInvariantDeriv affOneParamA u) g -
      leftInvariantDeriv affOneParamA u g +
      leftInvariantDeriv affOneParamN (leftInvariantDeriv affOneParamN u) g =
      ((g.scale ^ 2 : ℝ) : ℂ) * planarLaplaceOp v (g.shift, g.scale) := by
  intro u
  let v₁ : ℝ → ℝ → ℂ := fun b a ↦ deriv (fun x : ℝ ↦ v (x, a)) b
  let v₂ : ℝ → ℝ → ℂ := fun b a ↦ deriv (fun y : ℝ ↦ v (b, y)) a
  have hL_A : ∀ h : AffGroup, leftInvariantDeriv affOneParamA u h =
      (h.scale : ℂ) * v₂ h.shift h.scale := fun h ↦ by
    unfold leftInvariantDeriv
    let φ : ℝ → ℂ := fun y ↦ v (h.shift, y)
    have hfun : (fun t : ℝ ↦ u (h * affOneParamA t)) = φ ∘ fun t : ℝ ↦ h.scale * Real.exp t := by
      ext t; simp [u, φ, affOneParamA]
    rw [hfun]
    have hd_slice : DifferentiableAt ℝ φ (h.scale * Real.exp 0) :=
      (hv.of_le one_le_two).differentiable_one.differentiableAt.comp _
        (differentiableAt_const _ |>.prodMk differentiableAt_id)
    have hd_arg : HasDerivAt (fun t : ℝ ↦ h.scale * Real.exp t) h.scale 0 := by
      simpa using (Real.hasDerivAt_exp 0).const_mul h.scale
    have hcomp := HasDerivAt.scomp (0 : ℝ) hd_slice.hasDerivAt hd_arg
    rw [hcomp.deriv]
    simp [v₂, φ, Complex.real_smul]
  have hL_N : ∀ h : AffGroup, leftInvariantDeriv affOneParamN u h =
      (h.scale : ℂ) * v₁ h.shift h.scale := fun h ↦ by
    unfold leftInvariantDeriv
    let φ : ℝ → ℂ := fun x ↦ v (x, h.scale)
    have hfun : (fun t : ℝ ↦ u (h * affOneParamN t)) = φ ∘ fun t : ℝ ↦ h.shift + h.scale * t := by
      ext t; simp [u, φ, affOneParamN, add_comm]
    rw [hfun]
    have hd_slice : DifferentiableAt ℝ φ (h.shift + h.scale * 0) :=
      (hv.of_le one_le_two).differentiable_one.differentiableAt.comp _
        (differentiableAt_id.prodMk (differentiableAt_const _))
    have hd_arg : HasDerivAt (fun t : ℝ ↦ h.shift + h.scale * t) h.scale 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul h.scale).const_add h.shift
    have hcomp := HasDerivAt.scomp (0 : ℝ) hd_slice.hasDerivAt hd_arg
    rw [hcomp.deriv]
    simp [v₁, φ, Complex.real_smul]
  have hv₂_diff : Differentiable ℝ fun y : ℝ ↦ v₂ g.shift y :=
    (hv.comp (contDiff_const.prodMk contDiff_id)).differentiable_deriv_two
  have hv₁_diff : Differentiable ℝ fun x : ℝ ↦ v₁ x g.scale :=
    (hv.comp (contDiff_id.prodMk contDiff_const)).differentiable_deriv_two
  have hL_AA : leftInvariantDeriv affOneParamA (leftInvariantDeriv affOneParamA u) g =
      (g.scale : ℂ) * v₂ g.shift g.scale +
        ((g.scale ^ 2 : ℝ) : ℂ) * deriv (fun y : ℝ ↦ v₂ g.shift y) g.scale := by
    rw [funext hL_A]
    unfold leftInvariantDeriv
    let φ : ℝ → ℂ := fun y ↦ v₂ g.shift y
    have hfun : (fun t : ℝ ↦ ((g * affOneParamA t).scale : ℂ) *
          v₂ (g * affOneParamA t).shift (g * affOneParamA t).scale) =
        ((fun t : ℝ ↦ ((g.scale * Real.exp t : ℝ) : ℂ)) *
          (φ ∘ fun t : ℝ ↦ g.scale * Real.exp t)) := by
      ext t; simp [φ, affOneParamA]
    rw [hfun]
    have hd_arg : HasDerivAt (fun t : ℝ ↦ g.scale * Real.exp t) g.scale 0 := by
      simpa using (Real.hasDerivAt_exp 0).const_mul g.scale
    have hd₁ : HasDerivAt (fun t : ℝ ↦ ((g.scale * Real.exp t : ℝ) : ℂ)) g.scale 0 :=
      hd_arg.ofReal_comp
    have hd₂ := HasDerivAt.scomp (0 : ℝ) (hv₂_diff (g.scale * Real.exp 0)).hasDerivAt hd_arg
    have hprod := hd₁.mul hd₂
    rw [hprod.deriv]
    simp only [Function.comp_apply, Real.exp_zero, mul_one, Complex.real_smul]
    push_cast; ring
  have hL_NN : leftInvariantDeriv affOneParamN (leftInvariantDeriv affOneParamN u) g =
      ((g.scale ^ 2 : ℝ) : ℂ) * deriv (fun x : ℝ ↦ v₁ x g.scale) g.shift := by
    rw [funext hL_N]
    unfold leftInvariantDeriv
    let φ : ℝ → ℂ := fun x ↦ v₁ x g.scale
    have hfun : (fun t : ℝ ↦ ((g * affOneParamN t).scale : ℂ) *
          v₁ (g * affOneParamN t).shift (g * affOneParamN t).scale) =
        fun t : ℝ ↦ (g.scale : ℂ) * (φ ∘ fun s : ℝ ↦ g.shift + g.scale * s) t := by
      ext t; simp [φ, affOneParamN, add_comm]
    rw [hfun]
    have hd_arg : HasDerivAt (fun s : ℝ ↦ g.shift + g.scale * s) g.scale 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul g.scale).const_add g.shift
    have hd₂ := (HasDerivAt.scomp (0 : ℝ) (hv₁_diff (g.shift + g.scale * 0)).hasDerivAt
      hd_arg).const_mul (g.scale : ℂ)
    rw [hd₂.deriv]
    simp only [mul_zero, add_zero, Complex.real_smul]
    push_cast; ring
  rw [hL_AA, hL_A g, hL_NN, planarLaplaceOp_def, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_one]
  dsimp only [v₁, v₂]
  push_cast; ring

/-- Dyadic right and left affine elements $(1/2, 1/2)$ and $(1/2, -1/2)$ of Example 6.11
(`ex:dyadic-cubes-wavelet`). -/
def dyadicAffPos : AffGroup :=
  ⟨1 / 2, by positivity, 1 / 2⟩

/-- Left dyadic affine element $(1/2, -1/2) \in \mathrm{Aff}$ (`ex:dyadic-cubes-wavelet`). -/
def dyadicAffNeg : AffGroup :=
  ⟨1 / 2, by positivity, -(1 / 2)⟩

/-- **Example 6.11 (`ex:dyadic-cubes-wavelet`, `epal-real-complex-tech.tex:1960-1965`)**: The
modulus-averaging fiducial functional `modulusAvgFiducial` satisfies the dyadic functional
equation $F_m = \rho_{1,B}(1/2, 1/2) F_m + \rho_{1,B}(1/2, -1/2) F_m$ on integrable functions. -/
theorem modulusAvgFiducial_dyadic_affQuasiRegFun_one {f : ℝ → ℂ}
    (hf : IntegrableOn f (Icc (-1 : ℝ) 1) volume) :
    modulusAvgFiducial f =
      fiducialAction (affQuasiRegFun 1) dyadicAffPos modulusAvgFiducial f +
        fiducialAction (affQuasiRegFun 1) dyadicAffNeg modulusAvgFiducial f := by
  have hp := covariantTransform_modulusAvgFiducial_eq (p := 1) (q := 1 / 0) (by simp) f
    dyadicAffPos
  have hn := covariantTransform_modulusAvgFiducial_eq (p := 1) (q := 1 / 0) (by simp) f
    dyadicAffNeg
  simp only [covariantTransform_apply, div_zero, neg_zero, Real.rpow_zero, one_div] at hp hn
  change modulusAvgFiducial f =
    modulusAvgFiducial (affQuasiRegFun 1 dyadicAffPos⁻¹ f) +
      modulusAvgFiducial (affQuasiRegFun 1 dyadicAffNeg⁻¹ f)
  rw [hp, hn]
  have hp_int : dyadicAffPos.shift - dyadicAffPos.scale = 0 ∧
      dyadicAffPos.shift + dyadicAffPos.scale = 1 := by simp [dyadicAffPos]; norm_num
  have hn_int : dyadicAffNeg.shift - dyadicAffNeg.scale = -1 ∧
      dyadicAffNeg.shift + dyadicAffNeg.scale = 0 := by simp [dyadicAffNeg]; norm_num
  rw [hp_int.1, hp_int.2, hn_int.1, hn_int.2, modulusAvgFiducial_def, ← mul_add, add_comm]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc]
  have h1 : IntegrableOn (fun x : ℝ ↦ ‖f x‖) (Ioc (-1 : ℝ) 0) volume :=
    IntegrableOn.mono_set hf.norm (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right zero_le_one))
  have h2 : IntegrableOn (fun x : ℝ ↦ ‖f x‖) (Ioc (0 : ℝ) 1) volume :=
    IntegrableOn.mono_set hf.norm (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num)))
  have hdisj : Disjoint (Ioc (-1 : ℝ) 0) (Ioc (0 : ℝ) 1) :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ not_lt_of_ge hx₁.2 hx₂.1
  rw [← setIntegral_union hdisj measurableSet_Ioc h1 h2,
    Ioc_union_Ioc_eq_Ioc (by norm_num) zero_le_one]

/-- **Example 6.11 (`ex:dyadic-cubes-wavelet`, `epal-real-complex-tech.tex:1969-1974`)**:
Every function $u = \mathcal{W}_{F_m}^{\rho_1} f$ in the image of the modulus-averaging covariant
transform under $\rho_1$ solves the dyadic subdivision relation
$u(a, b) = u(a/2, b + a/2) + u(a/2, b - a/2)$, while $u_\infty = \mathcal{W}_{F_m}^{\rho_\infty} f$
satisfies $u_\infty(a, b) = \frac{1}{2}(u_\infty(a/2, b + a/2) + u_\infty(a/2, b - a/2))$. -/
theorem covariantTransform_modulusAvg_dyadic_sum {f : ℝ → ℂ} (g : AffGroup)
    (hf : IntegrableOn f (Icc (g.shift - g.scale) (g.shift + g.scale)) volume) :
    let u := covariantTransform (affQuasiRegFun 1) modulusAvgFiducial f
    let u_infty := covariantTransform affQuasiRegInftyFun modulusAvgFiducial f
    u g = u ⟨g.scale / 2, half_pos g.scale_pos, g.shift + g.scale / 2⟩ +
        u ⟨g.scale / 2, half_pos g.scale_pos, g.shift - g.scale / 2⟩ ∧
      u_infty g = 2⁻¹ *
        (u_infty ⟨g.scale / 2, half_pos g.scale_pos, g.shift + g.scale / 2⟩ +
          u_infty ⟨g.scale / 2, half_pos g.scale_pos, g.shift - g.scale / 2⟩) := by
  intro u u_infty
  let g_pos : AffGroup := ⟨g.scale / 2, half_pos g.scale_pos, g.shift + g.scale / 2⟩
  let g_neg : AffGroup := ⟨g.scale / 2, half_pos g.scale_pos, g.shift - g.scale / 2⟩
  have hpos_ends : g_pos.shift - g_pos.scale = g.shift ∧
      g_pos.shift + g_pos.scale = g.shift + g.scale := by
    dsimp [g_pos]; constructor <;> ring
  have hneg_ends : g_neg.shift - g_neg.scale = g.shift - g.scale ∧
      g_neg.shift + g_neg.scale = g.shift := by
    dsimp [g_neg]; constructor <;> ring
  have hint_split : (∫ x in Icc (g.shift - g.scale) (g.shift + g.scale), ‖f x‖) =
      (∫ x in Icc g.shift (g.shift + g.scale), ‖f x‖) +
        ∫ x in Icc (g.shift - g.scale) g.shift, ‖f x‖ := by
    rw [add_comm (∫ x in Icc g.shift (g.shift + g.scale), ‖f x‖),
      integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      integral_Icc_eq_integral_Ioc]
    have h1 : IntegrableOn (fun x : ℝ ↦ ‖f x‖) (Ioc (g.shift - g.scale) g.shift) volume :=
      IntegrableOn.mono_set hf.norm (Ioc_subset_Icc_self.trans
        (Icc_subset_Icc_right (by linarith [g.scale_pos])))
    have h2 : IntegrableOn (fun x : ℝ ↦ ‖f x‖) (Ioc g.shift (g.shift + g.scale)) volume :=
      IntegrableOn.mono_set hf.norm (Ioc_subset_Icc_self.trans
        (Icc_subset_Icc_left (by linarith [g.scale_pos])))
    have hdisj : Disjoint (Ioc (g.shift - g.scale) g.shift) (Ioc g.shift (g.shift + g.scale)) :=
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ not_lt_of_ge hx₁.2 hx₂.1
    rw [← setIntegral_union hdisj measurableSet_Ioc h1 h2,
      Ioc_union_Ioc_eq_Ioc (by linarith [g.scale_pos]) (by linarith [g.scale_pos])]
  have hu_eq : ∀ h : AffGroup, u h =
      2⁻¹ * ∫ x in Icc (h.shift - h.scale) (h.shift + h.scale), ‖f x‖ := fun h ↦ by
    have hc := covariantTransform_modulusAvgFiducial_eq (p := 1) (q := 1 / 0) (by simp) f h
    simpa [u, div_zero, Real.rpow_zero, div_eq_inv_mul] using hc
  have hu_inf_eq : ∀ h : AffGroup, u_infty h =
      (h.scale⁻¹ / 2) * ∫ x in Icc (h.shift - h.scale) (h.shift + h.scale), ‖f x‖ := fun h ↦ by
    have hfun : affQuasiRegInftyFun = affQuasiRegFun 0 := by
      ext k w x; simp [affQuasiRegInftyFun_apply, affQuasiRegFun_def]
    have hc := covariantTransform_modulusAvgFiducial_eq (p := 0) (q := 1) (by simp) f h
    simpa [u_infty, hfun, div_one, Real.rpow_neg_one] using hc
  constructor
  · change u g = u g_pos + u g_neg
    rw [hu_eq g, hu_eq g_pos, hu_eq g_neg, hpos_ends.1, hpos_ends.2, hneg_ends.1, hneg_ends.2,
      hint_split, mul_add]
  · change u_infty g = 2⁻¹ * (u_infty g_pos + u_infty g_neg)
    rw [hu_inf_eq g, hu_inf_eq g_pos, hu_inf_eq g_neg, hpos_ends.1, hpos_ends.2, hneg_ends.1,
      hneg_ends.2, hint_split]
    dsimp [g_pos, g_neg]
    field_simp [g.scale_ne_zero]

end Papers.arxiv_1209_5072
