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

public import PaperLib.Analysis.Fourier.QuantumHarmonic.Basic
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Papers.arxiv_1209_5072.Intertwining

import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Composing the Covariant and Contravariant Transforms: Schur, Duflo–Moore, and Maximal Operators

This module formalizes the first half of Section 7 (Corollary 7.1, Lemma 7.2, Example 7.4,
Corollary 7.5, and Example 7.6) of Vladimir V. Kisil, *The Real and Complex Techniques in
Harmonic Analysis from the Point of View of Covariant Transform* (`arXiv:1209.5072v4`).

## Main declarations

* `Papers.arxiv_1209_5072.contravariant_comp_covariant_commutes`,
  `Papers.arxiv_1209_5072.inverseWaveletBochner_comp_covariantTransform_commutes`: Corollary 7.1
  showing that any composition $\mathcal{M} \circ \mathcal{W}_F$ commutes with $\rho(g)$ (and on
  `AffGroup` with shifts and dilations).
* `Papers.arxiv_1209_5072.schur_lemma_unitary_irreducible`: Lemma 7.2, Topological Schur's Lemma
  for unitary topologically irreducible representations.
* `Papers.arxiv_1209_5072.exists_pos_memLp_waveletTransform_of_admissible`,
  `Papers.arxiv_1209_5072.waveletDufloMooreConst`,
  `Papers.arxiv_1209_5072.waveletTransformCLM`,
  `Papers.arxiv_1209_5072.inverseWaveletL2`,
  `Papers.arxiv_1209_5072.inverseWaveletL2_comp_waveletTransformCLM`: Example 7.4 (Eq. (7.1))
  establishing closed-graph $L^2(G, \mu)$ boundedness of the wavelet transform for admissible
  vectors on arbitrary locally compact groups with left Haar measure and the identity
  $\mathcal{M}_{w_0} \mathcal{W}_{v_0} = k I$ ($k \neq 0$ for $w_0 = v_0$).
* `Papers.arxiv_1209_5072.intertwining_affQuasiRegL2_eq_hardy_antiHardy_smul`,
  `Papers.arxiv_1209_5072.fourier_intertwining_affQuasiRegL2`: Corollary 7.5 decomposing every
  bounded operator on $L^2(\mathbb{R})$ commuting with $\rho_2$ as
  $k_1 P_{H^2} + k_2 P_{(H^2)^\perp}$.
* `Papers.arxiv_1209_5072.uncenteredHLMaximal`,
  `Papers.arxiv_1209_5072.nontangentialMaximal_covariant_modulusAvg_eq`,
  `Papers.arxiv_1209_5072.uncenteredHLMaximal_eq_biSup_Icc`,
  `Papers.arxiv_1209_5072.uncenteredHLMaximal_affQuasiRegFun`: Example 7.6 (Eq. (7.2)) realizing
  the Hardy–Littlewood maximal operator as $\mathcal{M}_{v_0^*} \circ \mathcal{W}_\infty$.

## Source correspondence

* Section 7 (`epal-real-complex-tech.tex:2012-2156`): Corollary 7.1, Lemma 7.2, Example 7.4,
  Corollary 7.5, and Example 7.6.
-/

public section

noncomputable section

namespace Papers.arxiv_1209_5072

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real FourierTransform ComplexConjugate InnerProductSpace

/-! ### Section 7.1: Corollary 7.1 — Commutation of Contravariant-Covariant Compositions -/

/-- **Corollary 7.1 (`epal-real-complex-tech.tex:2017-2026`)**: If $M : (G \to U) \to V$
intertwines the left regular action `leftRegularFun` with a group action $\rho$ on $V$, then its
composition $M \circ \mathcal{W}_F$ with any covariant transform `covariantTransform ρ F` commutes
with $\rho(g)$ for every $g \in G$. -/
theorem contravariant_comp_covariant_commutes {G V U : Type*} [Group G]
    (ρ : G → V → V) (h_mul : ∀ (g₁ g₂ : G) (v : V), ρ (g₁ * g₂) v = ρ g₁ (ρ g₂ v))
    (F : V → U) {M : (G → U) → V}
    (hM : ∀ (g : G) (u : G → U), M (leftRegularFun g u) = ρ g (M u)) (g : G) (v : V) :
    M (covariantTransform ρ F (ρ g v)) = ρ g (M (covariantTransform ρ F v)) := by
  rw [covariantTransform_intertwines h_mul F g v, hM g]

/-- Specialization of Corollary 7.1 to `inverseWaveletBochner` and a continuous linear
representation $\rho$ on a normed complex vector space $V$. -/
theorem inverseWaveletBochner_comp_covariantTransform_commutes {G V : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] (μ : Measure G)
    [μ.IsMulLeftInvariant] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ρ : ContRepresentation ℂ G V) (F : V → ℂ) (w₀ : V) (g : G) (v : V) :
    inverseWaveletBochner μ (fun h ↦ ρ h) w₀ (covariantTransform (fun h ↦ ρ h) F (ρ g v)) =
      ρ g (inverseWaveletBochner μ (fun h ↦ ρ h) w₀ (covariantTransform (fun h ↦ ρ h) F v)) :=
  contravariant_comp_covariant_commutes (fun h ↦ ρ h)
    (fun g₁ g₂ u ↦ by rw [map_mul, mul_apply_eq_comp]) F
    (inverseWaveletBochner_leftRegularFun μ ρ w₀) g v

/-- On `AffGroup`, `inverseWaveletBochner ∘ covariantTransform` commutes with both one-parameter
dilations `affOneParamA t` and shifts `affOneParamN t` (`epal-real-complex-tech.tex:2023-2026`). -/
theorem inverseWaveletBochner_comp_covariantTransform_affOneParam {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ρ : ContRepresentation ℂ AffGroup V) (F : V → ℂ) (w₀ : V) (t : ℝ) (v : V) :
    inverseWaveletBochner AffGroup.leftHaar (fun h ↦ ρ h) w₀
        (covariantTransform (fun h ↦ ρ h) F (ρ (affOneParamA t) v)) =
      ρ (affOneParamA t)
        (inverseWaveletBochner AffGroup.leftHaar (fun h ↦ ρ h) w₀
          (covariantTransform (fun h ↦ ρ h) F v)) ∧
    inverseWaveletBochner AffGroup.leftHaar (fun h ↦ ρ h) w₀
        (covariantTransform (fun h ↦ ρ h) F (ρ (affOneParamN t) v)) =
      ρ (affOneParamN t)
        (inverseWaveletBochner AffGroup.leftHaar (fun h ↦ ρ h) w₀
          (covariantTransform (fun h ↦ ρ h) F v)) :=
  ⟨inverseWaveletBochner_comp_covariantTransform_commutes AffGroup.leftHaar ρ F w₀
      (affOneParamA t) v,
    inverseWaveletBochner_comp_covariantTransform_commutes AffGroup.leftHaar ρ F w₀
      (affOneParamN t) v⟩

/-! ### Section 7.2: Lemma 7.2 and Example 7.4 — Schur's Lemma and Duflo–Moore -/

private lemma unitary_adjoint_eq_inv {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary) (g : G) :
    (ρ g).adjoint = ρ g⁻¹ := by
  ext u
  refine ext_inner_right ℂ fun v ↦ ?_
  let L : H →ₗᵢ[ℂ] H :=
    { toLinearMap := (ρ g⁻¹).toLinearMap
      norm_map' := hρ.norm_map g⁻¹ }
  calc
    ⟪(ρ g).adjoint u, v⟫_ℂ = ⟪u, ρ g v⟫_ℂ := (ρ g).adjoint_inner_left v u
    _ = ⟪L u, L (ρ g v)⟫_ℂ := (L.inner_map_map u (ρ g v)).symm
    _ = ⟪ρ g⁻¹ u, ((ρ g⁻¹) * (ρ g)) v⟫_ℂ := rfl
    _ = ⟪ρ g⁻¹ u, v⟫_ℂ := by
      rw [← map_mul, inv_mul_cancel, map_one, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_apply]

private lemma toIsUnitaryProjectiveRep {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary) :
    QuantumHarmonic.IsUnitaryProjectiveRep (fun g ↦ ρ g) (fun _ _ ↦ 1) where
  unitary_mem g := by
    rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, unitary_adjoint_eq_inv hρ g]
    exact ⟨by rw [← map_mul, inv_mul_cancel, map_one],
      by rw [← map_mul, mul_inv_cancel, map_one]⟩
  map_one := map_one ρ
  map_mul_eq x y := by simp [map_mul]

/-- **Lemma 7.2 (`\label{le:Schur}`, `epal-real-complex-tech.tex:2051-2059`)**: If $\rho$ is a
unitary topologically irreducible representation of $G$ on a complete complex Hilbert space $H$,
then every bounded linear operator $T : H \to_L H$ commuting with $\rho(g)$ for all $g \in G$ is a
unique scalar multiple $k I$ of the identity. -/
theorem schur_lemma_unitary_irreducible {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary) (hirr : ρ.IsTopIrreducible)
    {T : H →L[ℂ] H} (hcomm : ∀ g : G, T.comp (ρ g) = (ρ g).comp T) :
    ∃! k : ℂ, T = k • ContinuousLinearMap.id ℂ H := by
  have hirr' : QuantumHarmonic.IsTopIrreducible (fun g ↦ ρ g) := by
    rw [QuantumHarmonic.isTopIrreducible_iff]
    exact ContRepresentation.isTopIrreducible_iff.mp hirr
  have hcomm' : ∀ g : G, Commute (ρ g) T := fun g ↦
    ContinuousLinearMap.ext fun v ↦ by
      simpa [mul_apply_eq_comp] using DFunLike.congr_fun (hcomm g).symm v
  exact hirr'.existsUnique_eq_smul_id (toIsUnitaryProjectiveRep hρ) hcomm'

private lemma memLp_leftTrans_aux {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (y : G) (f : Lp ℂ 2 μ) :
    MemLp (fun x : G ↦ f (y⁻¹ * x)) 2 μ :=
  (Lp.memLp f).comp_measurePreserving (measurePreserving_mul_left μ y⁻¹)

/-- Isometric left-translation equivalence $\Lambda(y) : L^2(G, \mu) \simeq_{li} L^2(G, \mu)$ on
any measurable group $(G, \mu)$ with left-invariant measure $\mu$. -/
def leftTransLpEquiv {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (y : G) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun f := (memLp_leftTrans_aux μ y f).toLp (fun x ↦ f (y⁻¹ * x))
  invFun f := (memLp_leftTrans_aux μ y⁻¹ f).toLp (fun x ↦ f (y⁻¹⁻¹ * x))
  map_add' f₁ f₂ := Lp.ext <| by
    filter_upwards [ae_of_ae_eq (memLp_leftTrans_aux μ y (f₁ + f₂)).coeFn_toLp,
      ae_of_ae_eq (Lp.coeFn_add ((memLp_leftTrans_aux μ y f₁).toLp _)
        ((memLp_leftTrans_aux μ y f₂).toLp _)),
      ae_of_ae_eq (memLp_leftTrans_aux μ y f₁).coeFn_toLp,
      ae_of_ae_eq (memLp_leftTrans_aux μ y f₂).coeFn_toLp,
      (eventually_mul_left_iff μ y⁻¹).mpr (ae_of_ae_eq (Lp.coeFn_add f₁ f₂))]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
  map_smul' c f := Lp.ext <| by
    filter_upwards [ae_of_ae_eq (memLp_leftTrans_aux μ y (c • f)).coeFn_toLp,
      ae_of_ae_eq (Lp.coeFn_smul c ((memLp_leftTrans_aux μ y f).toLp _)),
      ae_of_ae_eq (memLp_leftTrans_aux μ y f).coeFn_toLp,
      (eventually_mul_left_iff μ y⁻¹).mpr (ae_of_ae_eq (Lp.coeFn_smul c f))]
      with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
  left_inv f := Lp.ext <| by
    let tf := (memLp_leftTrans_aux μ y f).toLp (fun x ↦ f (y⁻¹ * x))
    filter_upwards [ae_of_ae_eq (memLp_leftTrans_aux μ y⁻¹ tf).coeFn_toLp,
      (eventually_mul_left_iff μ y).mpr (ae_of_ae_eq (memLp_leftTrans_aux μ y f).coeFn_toLp)]
      with x h1 h2
    rw [h1, inv_inv, h2, inv_mul_cancel_left]
  right_inv f := Lp.ext <| by
    let tf := (memLp_leftTrans_aux μ y⁻¹ f).toLp (fun x ↦ f (y⁻¹⁻¹ * x))
    filter_upwards [ae_of_ae_eq (memLp_leftTrans_aux μ y tf).coeFn_toLp,
      (eventually_mul_left_iff μ y⁻¹).mpr (ae_of_ae_eq (memLp_leftTrans_aux μ y⁻¹ f).coeFn_toLp)]
      with x h1 h2
    rw [h1, h2, inv_inv, mul_inv_cancel_left]
  norm_map' f := by
    change ‖(memLp_leftTrans_aux μ y f).toLp (fun x ↦ f (y⁻¹ * x))‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae (memLp_leftTrans_aux μ y f).coeFn_toLp, ← Function.comp_def,
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f)
        (measurePreserving_mul_left μ y⁻¹)]

theorem coeFn_leftTransLpEquiv {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (y : G) (f : Lp ℂ 2 μ) :
    ⇑(leftTransLpEquiv μ y f) =ᵐ[μ] fun x ↦ f (y⁻¹ * x) :=
  (memLp_leftTrans_aux μ y f).coeFn_toLp

private def unitaryToLinearIsometryEquiv {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ρ : ContRepresentation ℂ G H}
    (hρ : ρ.IsUnitary) (g : G) : H ≃ₗᵢ[ℂ] H where
  toFun := ρ g
  invFun := ρ g⁻¹
  map_add' := map_add (ρ g)
  map_smul' := map_smul (ρ g)
  left_inv v := by
    change ((ρ g⁻¹) * (ρ g)) v = v
    rw [← map_mul, inv_mul_cancel, map_one, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply]
  right_inv v := by
    change ((ρ g) * (ρ g⁻¹)) v = v
    rw [← map_mul, mul_inv_cancel, map_one, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply]
  norm_map' := hρ.norm_map g

private def prodL2LinearIsometryEquiv {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (e₁ : E₁ ≃ₗᵢ[ℂ] E₂) (e₂ : F₁ ≃ₗᵢ[ℂ] F₂) :
    WithLp 2 (E₁ × F₁) ≃ₗᵢ[ℂ] WithLp 2 (E₂ × F₂) where
  toFun p := WithLp.toLp 2 (e₁ p.fst, e₂ p.snd)
  invFun p := WithLp.toLp 2 (e₁.symm p.fst, e₂.symm p.snd)
  map_add' p q := (WithLp.equiv 2 _).injective (Prod.ext (map_add e₁ _ _) (map_add e₂ _ _))
  map_smul' c p := (WithLp.equiv 2 _).injective (Prod.ext (map_smul e₁ c _) (map_smul e₂ c _))
  left_inv p :=
    (WithLp.equiv 2 _).injective (Prod.ext (e₁.symm_apply_apply _) (e₂.symm_apply_apply _))
  right_inv p :=
    (WithLp.equiv 2 _).injective (Prod.ext (e₁.apply_symm_apply _) (e₂.apply_symm_apply _))
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp

private def waveletGraphSubmodule {G H : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ρ : ContRepresentation ℂ G H) (v₀ : H)
    (μ : Measure G) : Submodule ℂ (WithLp 2 (H × Lp ℂ 2 μ)) where
  carrier := {p | (fun g : G ↦ ⟪ρ g v₀, p.fst⟫_ℂ) =ᵐ[μ] p.snd}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with g hg
    rw [WithLp.zero_fst, inner_zero_right, WithLp.zero_snd, hg, Pi.zero_apply]
  add_mem' {p q} hp hq := by
    filter_upwards [hp, hq, Lp.coeFn_add p.snd q.snd] with g hpg hqg hadd
    rw [WithLp.add_fst, inner_add_right, hpg, hqg, WithLp.add_snd, hadd, Pi.add_apply]
  smul_mem' c {p} hp := by
    filter_upwards [hp, Lp.coeFn_smul c p.snd] with g hpg hsmul
    rw [WithLp.smul_fst, inner_smul_right, hpg, WithLp.smul_snd, hsmul, Pi.smul_apply,
      smul_eq_mul]

private lemma isClosed_waveletGraphSubmodule {G H : Type*} [Group G]
    [MeasurableSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : ContRepresentation ℂ G H) (v₀ : H) (μ : Measure G) :
    IsClosed (waveletGraphSubmodule ρ v₀ μ : Set (WithLp 2 (H × Lp ℂ 2 μ))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u p hu_mem hu_lim
  have h1_lim : Tendsto (fun n ↦ (u n).fst) atTop (𝓝 p.fst) :=
    ((WithLp.fstL 2 ℂ H (Lp ℂ 2 μ)).continuous.tendsto p).comp hu_lim
  have h2_lim : Tendsto (fun n ↦ (u n).snd) atTop (𝓝 p.snd) :=
    ((WithLp.sndL 2 ℂ H (Lp ℂ 2 μ)).continuous.tendsto p).comp hu_lim
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp h2_lim).exists_seq_tendsto_ae
  filter_upwards [hns_ae, ae_all_iff.mpr fun k ↦ hu_mem (ns k)] with g hg_lim hg_eq
  have hg_inner : Tendsto (fun k ↦ ⟪ρ g v₀, (u (ns k)).fst⟫_ℂ) atTop (𝓝 ⟪ρ g v₀, p.fst⟫_ℂ) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp
      (h1_lim.comp hns_mono.tendsto_atTop)
  exact tendsto_nhds_unique (hg_inner.congr hg_eq) hg_lim

theorem norm_toLp_two_sq {G : Type*} [MeasurableSpace G] {μ : Measure G} {f : G → ℂ}
    (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ g, ‖f g‖ ^ 2 ∂μ := by
  have h1 : (‖hf.toLp f‖ : ℂ) ^ 2 = ⟪hf.toLp f, hf.toLp f⟫_ℂ :=
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hf.toLp f)).symm
  rw [L2.inner_def] at h1
  have hcongr : (fun g : G ↦ ⟪(hf.toLp f) g, (hf.toLp f) g⟫_ℂ) =ᵐ[μ]
      fun g : G ↦ ((‖f g‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [hf.coeFn_toLp] with g hg
    rw [hg, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  rw [integral_congr_ae hcongr] at h1
  have hint : Integrable (fun g : G ↦ ‖f g‖ ^ 2) μ := hf.integrable_norm_pow two_ne_zero
  have hcomm := Complex.ofRealCLM.integral_comp_comm hint
  change ∫ g : G, ((‖f g‖ ^ 2 : ℝ) : ℂ) ∂μ = ((∫ g : G, ‖f g‖ ^ 2 ∂μ : ℝ) : ℂ) at hcomm
  rw [hcomm] at h1
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using h1)

private lemma isSelfAdjoint_comp_adjoint
    {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (J : K →L[ℂ] H) :
    IsSelfAdjoint (J.comp J.adjoint) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪J (J.adjoint u), v⟫_ℂ = ⟪u, J (J.adjoint v)⟫_ℂ
  rw [← J.adjoint_inner_right, ← J.adjoint_inner_left]

private lemma commute_comp_adjoint_of_intertwine
    {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : K →L[ℂ] H) (V : K ≃ₗᵢ[ℂ] K) (W : H →L[ℂ] H)
    (hW : ∀ u v : H, ⟪W u, W v⟫_ℂ = ⟪u, v⟫_ℂ) (hJV : ∀ z : K, J (V z) = W (J z)) :
    Commute W (J.comp J.adjoint) := by
  have hJadj (u : H) : J.adjoint (W u) = V (J.adjoint u) := by
    refine ext_inner_right ℂ fun z ↦ ?_
    calc
      ⟪J.adjoint (W u), z⟫_ℂ = ⟪W u, J z⟫_ℂ := J.adjoint_inner_left z (W u)
      _ = ⟪W u, J (V (V.symm z))⟫_ℂ := by rw [V.apply_symm_apply]
      _ = ⟪W u, W (J (V.symm z))⟫_ℂ := by rw [hJV]
      _ = ⟪u, J (V.symm z)⟫_ℂ := hW u (J (V.symm z))
      _ = ⟪J.adjoint u, V.symm z⟫_ℂ := (J.adjoint_inner_left (V.symm z) u).symm
      _ = ⟪V (J.adjoint u), z⟫_ℂ := (V.inner_map_eq_flip (J.adjoint u) z).symm
  ext u
  change W (J (J.adjoint u)) = J (J.adjoint (W u))
  rw [hJadj u, hJV]

private lemma exists_preimage_norm_sq_of_comp_adjoint_eq_smul
    {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : K →L[ℂ] H) {c : ℝ} (hc_pos : 0 < c)
    (hc : J.comp J.adjoint = (c : ℂ) • ContinuousLinearMap.id ℂ H)
    (hnorm_Jadj : ∀ η : H, ‖J.adjoint η‖ ^ 2 = c * ‖η‖ ^ 2) (v : H) :
    ∃ z : K, J z = v ∧ ‖z‖ ^ 2 = c⁻¹ * ‖v‖ ^ 2 := by
  refine ⟨((c⁻¹ : ℝ) : ℂ) • J.adjoint v, ?_, ?_⟩
  · rw [map_smul]
    change ((c⁻¹ : ℝ) : ℂ) • (J.comp J.adjoint) v = v
    rw [hc, smul_apply, ContinuousLinearMap.id_apply, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hc_pos.ne', Complex.ofReal_one, one_smul]
  · rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
      hnorm_Jadj v]
    field_simp [hc_pos.ne']

private lemma prodL2_mem_waveletGraphSubmodule_iff {G H : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ρ : ContRepresentation ℂ G H}
    (hρ : ρ.IsUnitary) (v₀ : H) (y : G) (p : WithLp 2 (H × Lp ℂ 2 μ)) :
    prodL2LinearIsometryEquiv (unitaryToLinearIsometryEquiv hρ y) (leftTransLpEquiv μ y) p ∈
        waveletGraphSubmodule ρ v₀ μ ↔
      p ∈ waveletGraphSubmodule ρ v₀ μ := by
  let diagE := prodL2LinearIsometryEquiv (unitaryToLinearIsometryEquiv hρ y)
    (leftTransLpEquiv μ y)
  have hfst : (diagE p).fst = ρ y p.fst := rfl
  have hsnd : (diagE p).snd = leftTransLpEquiv μ y p.snd := rfl
  change (fun g ↦ ⟪ρ g v₀, (diagE p).fst⟫_ℂ) =ᵐ[μ] (diagE p).snd ↔
    (fun g ↦ ⟪ρ g v₀, p.fst⟫_ℂ) =ᵐ[μ] p.snd
  rw [hfst, hsnd]
  have hinner_shift : ∀ g : G, ⟪ρ g v₀, ρ y p.fst⟫_ℂ = ⟪ρ (y⁻¹ * g) v₀, p.fst⟫_ℂ := fun g ↦ by
    rw [← (unitaryToLinearIsometryEquiv hρ y⁻¹).inner_map_map (ρ g v₀) (ρ y p.fst)]
    change ⟪((ρ y⁻¹) * (ρ g)) v₀, ((ρ y⁻¹) * (ρ y)) p.fst⟫_ℂ = _
    rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply]
  simp_rw [hinner_shift]
  have htrans := coeFn_leftTransLpEquiv μ y p.snd
  refine ⟨fun h ↦ (eventually_mul_left_iff μ y⁻¹).mp ?_, fun h ↦ ?_⟩
  · filter_upwards [ae_of_ae_eq h, ae_of_ae_eq htrans] with g hg1 hg2
    exact hg1.trans hg2
  · filter_upwards [(eventually_mul_left_iff μ y⁻¹).mpr (ae_of_ae_eq h),
      ae_of_ae_eq htrans] with g hg1 hg2
    exact hg1.trans hg2.symm

private def waveletGraphEquiv {G H : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary) (v₀ : H) (y : G) :
    waveletGraphSubmodule ρ v₀ μ ≃ₗᵢ[ℂ] waveletGraphSubmodule ρ v₀ μ :=
  let diagE := prodL2LinearIsometryEquiv (unitaryToLinearIsometryEquiv hρ y)
    (leftTransLpEquiv μ y)
  { toFun := fun z ↦ ⟨diagE z.1, (prodL2_mem_waveletGraphSubmodule_iff hρ v₀ y z.1).mpr z.2⟩
    invFun := fun z ↦ ⟨diagE.symm z.1, by
      have hz := z.2
      rw [← diagE.apply_symm_apply z.1] at hz
      exact (prodL2_mem_waveletGraphSubmodule_iff hρ v₀ y (diagE.symm z.1)).mp hz⟩
    map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add diagE z₁.1 z₂.1)
    map_smul' := fun c z ↦ Subtype.ext (map_smul diagE c z.1)
    left_inv := fun z ↦ Subtype.ext (diagE.symm_apply_apply z.1)
    right_inv := fun z ↦ Subtype.ext (diagE.apply_symm_apply z.1)
    norm_map' := fun z ↦ diagE.norm_map z.1 }

/-- Closed-graph $L^2(G, \mu)$ square-integrability and Duflo–Moore norm identity for any
admissible wavelet $v_0$ of a strongly continuous, topologically irreducible unitary
representation $\rho$ on $(G, \mu)$ (Example 7.4, `\label{ex:duflo-moor}`). -/
theorem exists_pos_memLp_waveletTransform_of_admissible {G H : Type*} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] [MeasurableMul G]
    {μ : Measure G} [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ρ : ContRepresentation ℂ G H}
    (hρ : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) (hirr : ρ.IsTopIrreducible)
    {v₀ : H} (hv₀ : IsAdmissibleWavelet ρ μ v₀) :
    ∃ α : ℝ, 0 < α ∧ ∀ v : H,
      MemLp (waveletTransform ρ v₀ v) 2 μ ∧
        ∫ g, ‖waveletTransform ρ v₀ v g‖ ^ 2 ∂μ = α * ‖v‖ ^ 2 := by
  have hirrQ : QuantumHarmonic.IsTopIrreducible (fun g ↦ ρ g) := by
    rw [QuantumHarmonic.isTopIrreducible_iff]
    exact ContRepresentation.isTopIrreducible_iff.mp hirr
  have hpos_v₀ := (admissibleWavelet_norm_sq_pos_and_integrable hρ hsc hv₀).1
  rcases isAdmissibleWavelet_def ρ μ v₀ |>.mp hv₀ with ⟨hv₀_ne, hv₀_mem⟩
  have hwt_eq : ∀ v : H, waveletTransform ρ v₀ v = fun g : G ↦ ⟪ρ g v₀, v⟫_ℂ :=
    fun v ↦ funext fun g ↦ waveletTransform_eq_inner_of_isUnitary hρ v₀ v g
  have : CompleteSpace (waveletGraphSubmodule ρ v₀ μ) :=
    (isClosed_waveletGraphSubmodule ρ v₀ μ).completeSpace_coe
  let J : waveletGraphSubmodule ρ v₀ μ →L[ℂ] H :=
    (WithLp.fstL 2 ℂ H (Lp ℂ 2 μ)).comp (waveletGraphSubmodule ρ v₀ μ).subtypeL
  let R : H →L[ℂ] H := J.comp J.adjoint
  have hR_sa : IsSelfAdjoint R := isSelfAdjoint_comp_adjoint J
  have hR_comm : ∀ y : G, Commute (ρ y) R := fun y ↦
    commute_comp_adjoint_of_intertwine J (waveletGraphEquiv hρ v₀ y) (ρ y)
      (unitaryToLinearIsometryEquiv hρ y).inner_map_map (fun _ ↦ rfl)
  obtain ⟨c, hc⟩ := hirrQ.exists_real_eq_smul_id_of_isSelfAdjoint hR_sa hR_comm
  have hnorm_Jadj : ∀ η : H, ‖J.adjoint η‖ ^ 2 = c * ‖η‖ ^ 2 := fun η ↦ by
    have h1 : ⟪J.adjoint η, J.adjoint η⟫_ℂ = (c : ℂ) * ⟪η, η⟫_ℂ := by
      calc
        ⟪J.adjoint η, J.adjoint η⟫_ℂ = ⟪η, R η⟫_ℂ := J.adjoint_inner_left (J.adjoint η) η
        _ = ⟪η, (c : ℂ) • η⟫_ℂ := by rw [hc]; rfl
        _ = (c : ℂ) * ⟪η, η⟫_ℂ := inner_smul_right _ _ _
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    refine Complex.ofReal_injective ?_
    calc
      ((‖J.adjoint η‖ ^ 2 : ℝ) : ℂ) = (‖J.adjoint η‖ : ℂ) ^ 2 := by push_cast; ring
      _ = (c : ℂ) * (‖η‖ : ℂ) ^ 2 := h1
      _ = ((c * ‖η‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hc_pos : 0 < c := by
    have hv₀_sq : 0 < ‖v₀‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv₀_ne) 2
    have hc_nonneg : 0 ≤ c := by
      have hnn : 0 ≤ c * ‖v₀‖ ^ 2 := by rw [← hnorm_Jadj v₀]; exact sq_nonneg _
      nlinarith
    refine lt_of_le_of_ne hc_nonneg fun hc0 ↦ ?_
    have hJadj0 : J.adjoint v₀ = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hnorm_Jadj v₀, ← hc0, zero_mul]))
    have hmem_inner : MemLp (fun g : G ↦ ⟪ρ g v₀, v₀⟫_ℂ) 2 μ := by
      rwa [← hwt_eq v₀]
    let z₀ : waveletGraphSubmodule ρ v₀ μ :=
      ⟨WithLp.toLp 2 (v₀, hmem_inner.toLp _), hmem_inner.coeFn_toLp.symm⟩
    have hinner0 : ⟪v₀, v₀⟫_ℂ = 0 := by
      calc
        ⟪v₀, v₀⟫_ℂ = ⟪J z₀, v₀⟫_ℂ := rfl
        _ = ⟪z₀, J.adjoint v₀⟫_ℂ := (J.adjoint_inner_right z₀ v₀).symm
        _ = 0 := by rw [hJadj0, inner_zero_right]
    exact inner_self_ne_zero.mpr hv₀_ne hinner0
  have hmem_and_norm : ∀ v : H,
      MemLp (waveletTransform ρ v₀ v) 2 μ ∧
        ∫ g, ‖waveletTransform ρ v₀ v g‖ ^ 2 ∂μ = (c⁻¹ - 1) * ‖v‖ ^ 2 := fun v ↦ by
    obtain ⟨z, hJz, hz_norm⟩ :=
      exists_preimage_norm_sq_of_comp_adjoint_eq_smul J hc_pos hc hnorm_Jadj v
    have hfst : z.1.fst = v := hJz
    have hae : waveletTransform ρ v₀ v =ᵐ[μ] z.1.snd := by
      rw [hwt_eq v]
      exact hfst ▸ z.2
    have hv_mem : MemLp (waveletTransform ρ v₀ v) 2 μ := (Lp.memLp z.1.snd).ae_eq hae.symm
    have htoLp : hv_mem.toLp (waveletTransform ρ v₀ v) = z.1.snd :=
      Lp.ext (hv_mem.coeFn_toLp.trans hae)
    have hz_norm1 : ‖z.1‖ ^ 2 = ‖v‖ ^ 2 + ∫ g, ‖waveletTransform ρ v₀ v g‖ ^ 2 ∂μ := by
      rw [WithLp.prod_norm_sq_eq_of_L2, hfst, ← htoLp, norm_toLp_two_sq]
    have hz_norm2 : ‖z.1‖ ^ 2 = c⁻¹ * ‖v‖ ^ 2 := hz_norm
    exact ⟨hv_mem, by linarith⟩
  refine ⟨c⁻¹ - 1, ?_, hmem_and_norm⟩
  rw [(hmem_and_norm v₀).2] at hpos_v₀
  have hv₀_sq : 0 < ‖v₀‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv₀_ne) 2
  nlinarith

/-- Positive Duflo–Moore admissibility constant $\alpha(v_0) > 0$ such that
$\|\mathcal{W}_{v_0} v\|_{L^2(G, \mu)}^2 = \alpha(v_0) \|v\|^2$. -/
def waveletDufloMooreConst {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (hirr : ρ.IsTopIrreducible) {v₀ : H} (hv₀ : IsAdmissibleWavelet ρ μ v₀) : ℝ :=
  Classical.choose (exists_pos_memLp_waveletTransform_of_admissible hρ hsc hirr hv₀)

theorem waveletDufloMooreConst_pos {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (hirr : ρ.IsTopIrreducible) {v₀ : H} (hv₀ : IsAdmissibleWavelet ρ μ v₀) :
    0 < waveletDufloMooreConst hρ hsc hirr hv₀ :=
  (Classical.choose_spec (exists_pos_memLp_waveletTransform_of_admissible hρ hsc hirr hv₀)).1

theorem memLp_and_integral_waveletTransform_eq {G H : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableMul G] {μ : Measure G}
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary)
    (hsc : ρ.IsJointlyContinuous) (hirr : ρ.IsTopIrreducible) {v₀ : H}
    (hv₀ : IsAdmissibleWavelet ρ μ v₀) (v : H) :
    MemLp (waveletTransform ρ v₀ v) 2 μ ∧
      ∫ g, ‖waveletTransform ρ v₀ v g‖ ^ 2 ∂μ =
        waveletDufloMooreConst hρ hsc hirr hv₀ * ‖v‖ ^ 2 :=
  (Classical.choose_spec (exists_pos_memLp_waveletTransform_of_admissible hρ hsc hirr hv₀)).2 v

/-- Continuous linear wavelet transform $\mathcal{W}_{v_0} : H \to_L L^2(G, \mu)$ for an
admissible mother wavelet $v_0$ (Example 7.4, `\label{ex:duflo-moor}`). -/
def waveletTransformCLM {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (hirr : ρ.IsTopIrreducible) {v₀ : H} (hv₀ : IsAdmissibleWavelet ρ μ v₀) :
    H →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (memLp_and_integral_waveletTransform_eq hρ hsc hirr hv₀ v).1.toLp
        (waveletTransform ρ v₀ v)
      map_add' := fun v₁ v₂ ↦ Lp.ext <| by
        filter_upwards [
          (memLp_and_integral_waveletTransform_eq hρ hsc hirr hv₀ (v₁ + v₂)).1.coeFn_toLp,
          Lp.coeFn_add
            ((memLp_and_integral_waveletTransform_eq hρ hsc hirr hv₀ v₁).1.toLp _)
            ((memLp_and_integral_waveletTransform_eq hρ hsc hirr hv₀ v₂).1.toLp _),
          (memLp_and_integral_waveletTransform_eq hρ hsc hirr hv₀ v₁).1.coeFn_toLp,
          (memLp_and_integral_waveletTransform_eq hρ hsc hirr hv₀ v₂).1.coeFn_toLp]
          with g h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, waveletTransform_def, waveletTransform_def,
          waveletTransform_def, map_add, inner_add_right]
      map_smul' := fun c v ↦ Lp.ext <| by
        filter_upwards [
          (memLp_and_integral_waveletTransform_eq hρ hsc hirr hv₀ (c • v)).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_and_integral_waveletTransform_eq hρ hsc hirr hv₀ v).1.toLp _),
          (memLp_and_integral_waveletTransform_eq hρ hsc hirr hv₀ v).1.coeFn_toLp]
          with g h1 h2 h3
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, waveletTransform_def, waveletTransform_def,
          map_smul, inner_smul_right, smul_eq_mul] }
    (Real.sqrt (waveletDufloMooreConst hρ hsc hirr hv₀)) fun v ↦ by
      have hpos := waveletDufloMooreConst_pos hρ hsc hirr hv₀
      have hsq : ‖(memLp_and_integral_waveletTransform_eq hρ hsc hirr hv₀ v).1.toLp
          (waveletTransform ρ v₀ v)‖ ^ 2 =
          (Real.sqrt (waveletDufloMooreConst hρ hsc hirr hv₀) * ‖v‖) ^ 2 := by
        rw [norm_toLp_two_sq, (memLp_and_integral_waveletTransform_eq hρ hsc hirr hv₀ v).2,
          mul_pow, Real.sq_sqrt hpos.le]
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq |>.le

theorem coeFn_waveletTransformCLM {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (hirr : ρ.IsTopIrreducible) {v₀ : H} (hv₀ : IsAdmissibleWavelet ρ μ v₀) (v : H) :
    ⇑(waveletTransformCLM hρ hsc hirr hv₀ v) =ᵐ[μ] waveletTransform ρ v₀ v :=
  (memLp_and_integral_waveletTransform_eq hρ hsc hirr hv₀ v).1.coeFn_toLp

theorem norm_waveletTransformCLM_sq {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (hirr : ρ.IsTopIrreducible) {v₀ : H} (hv₀ : IsAdmissibleWavelet ρ μ v₀) (v : H) :
    ‖waveletTransformCLM hρ hsc hirr hv₀ v‖ ^ 2 =
      waveletDufloMooreConst hρ hsc hirr hv₀ * ‖v‖ ^ 2 := by
  change ‖(memLp_and_integral_waveletTransform_eq hρ hsc hirr hv₀ v).1.toLp _‖ ^ 2 = _
  rw [norm_toLp_two_sq, (memLp_and_integral_waveletTransform_eq hρ hsc hirr hv₀ v).2]

theorem waveletTransformCLM_intertwines {G H : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableMul G] {μ : Measure G}
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary)
    (hsc : ρ.IsJointlyContinuous) (hirr : ρ.IsTopIrreducible) {v₀ : H}
    (hv₀ : IsAdmissibleWavelet ρ μ v₀) (g : G) (v : H) :
    waveletTransformCLM hρ hsc hirr hv₀ (ρ g v) =
      leftTransLpEquiv μ g (waveletTransformCLM hρ hsc hirr hv₀ v) := by
  refine Lp.ext ?_
  let fv := waveletTransformCLM hρ hsc hirr hv₀ v
  filter_upwards [ae_of_ae_eq (coeFn_waveletTransformCLM hρ hsc hirr hv₀ (ρ g v)),
    ae_of_ae_eq (coeFn_leftTransLpEquiv μ g fv),
    (eventually_mul_left_iff μ g⁻¹).mpr
      (ae_of_ae_eq (coeFn_waveletTransformCLM hρ hsc hirr hv₀ v))]
    with h h1 h2 h3
  change (waveletTransformCLM hρ hsc hirr hv₀ (ρ g v)) h = (leftTransLpEquiv μ g fv) h
  rw [h1, h2, h3, waveletTransform_def, waveletTransform_def, mul_inv_rev, inv_inv, map_mul,
    mul_apply_eq_comp]

/-- Bounded $L^2(G, \mu)$ inverse wavelet transform $\mathcal{M}_{w_0} = \mathcal{W}_{w_0}^* :
L^2(G, \mu) \to_L H$ for an admissible reconstructing wavelet $w_0$
(Example 7.4, `\label{ex:duflo-moor}`). -/
def inverseWaveletL2 {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (hirr : ρ.IsTopIrreducible) {w₀ : H} (hw₀ : IsAdmissibleWavelet ρ μ w₀) :
    Lp ℂ 2 μ →L[ℂ] H :=
  (waveletTransformCLM hρ hsc hirr hw₀).adjoint

theorem inverseWaveletL2_def {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (hirr : ρ.IsTopIrreducible) {w₀ : H} (hw₀ : IsAdmissibleWavelet ρ μ w₀) :
    inverseWaveletL2 hρ hsc hirr hw₀ = (waveletTransformCLM hρ hsc hirr hw₀).adjoint := by
  rfl

/-- Agreement of `inverseWaveletL2` with the Bochner integral `inverseWaveletBochner`
(Eq. (5.5)) on $L^1(G, \mu) \cap L^2(G, \mu)$. -/
theorem inverseWaveletL2_eq_inverseWaveletBochner {G H : Type*} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
    {μ : Measure G} [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary)
    (hsc : ρ.IsJointlyContinuous) (hirr : ρ.IsTopIrreducible) {w₀ : H}
    (hw₀ : IsAdmissibleWavelet ρ μ w₀) (f : Lp ℂ 2 μ) (hf : Integrable (f : G → ℂ) μ) :
    inverseWaveletL2 hρ hsc hirr hw₀ f = inverseWaveletBochner μ (fun g ↦ ρ g) w₀ f := by
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [inverseWaveletL2, ContinuousLinearMap.adjoint_inner_right, L2.inner_def,
    inverseWaveletBochner_def]
  have hint_vec : Integrable (fun g : G ↦ (f : G → ℂ) g • ρ g w₀) μ := by
    have hcont_w : Continuous fun g : G ↦ ρ g w₀ := hsc.continuous_apply w₀
    refine (hf.norm.mul_const ‖w₀‖).mono'
      (hf.aestronglyMeasurable.smul hcont_w.aestronglyMeasurable)
      (Eventually.of_forall fun g ↦ ?_)
    rw [norm_smul, hρ.norm_map]
  have hpull := ((innerSL ℂ u).restrictScalars ℝ).integral_comp_comm hint_vec
  change (∫ g : G, ⟪u, (f : G → ℂ) g • ρ g w₀⟫_ℂ ∂μ) =
    ⟪u, ∫ g : G, (f : G → ℂ) g • ρ g w₀ ∂μ⟫_ℂ at hpull
  rw [← hpull]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_waveletTransformCLM hρ hsc hirr hw₀ u] with g hg
  rw [hg, waveletTransform_eq_inner_of_isUnitary hρ, RCLike.inner_apply, inner_conj_symm,
    inner_smul_right]

theorem inverseWaveletL2_intertwines {G H : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableMul G] {μ : Measure G}
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary)
    (hsc : ρ.IsJointlyContinuous) (hirr : ρ.IsTopIrreducible) {w₀ : H}
    (hw₀ : IsAdmissibleWavelet ρ μ w₀) (g : G) (f : Lp ℂ 2 μ) :
    inverseWaveletL2 hρ hsc hirr hw₀ (leftTransLpEquiv μ g f) =
      ρ g (inverseWaveletL2 hρ hsc hirr hw₀ f) := by
  refine ext_inner_left ℂ fun u ↦ ?_
  calc
    ⟪u, inverseWaveletL2 hρ hsc hirr hw₀ (leftTransLpEquiv μ g f)⟫_ℂ
      = ⟪waveletTransformCLM hρ hsc hirr hw₀ u, leftTransLpEquiv μ g f⟫_ℂ :=
        (waveletTransformCLM hρ hsc hirr hw₀).adjoint_inner_right u _
    _ = ⟪(leftTransLpEquiv μ g).symm (waveletTransformCLM hρ hsc hirr hw₀ u), f⟫_ℂ :=
        ((leftTransLpEquiv μ g).symm.inner_map_eq_flip _ f).symm
    _ = ⟪leftTransLpEquiv μ g⁻¹ (waveletTransformCLM hρ hsc hirr hw₀ u), f⟫_ℂ := rfl
    _ = ⟪waveletTransformCLM hρ hsc hirr hw₀ (ρ g⁻¹ u), f⟫_ℂ := by
        rw [waveletTransformCLM_intertwines]
    _ = ⟪ρ g⁻¹ u, inverseWaveletL2 hρ hsc hirr hw₀ f⟫_ℂ :=
        ((waveletTransformCLM hρ hsc hirr hw₀).adjoint_inner_right _ f).symm
    _ = ⟪(ρ g).adjoint u, inverseWaveletL2 hρ hsc hirr hw₀ f⟫_ℂ := by
        rw [unitary_adjoint_eq_inv hρ g]
    _ = ⟪u, ρ g (inverseWaveletL2 hρ hsc hirr hw₀ f)⟫_ℂ :=
        (ρ g).adjoint_inner_left _ u

/-- **Example 7.4 (`\label{ex:duflo-moor}`, `\label{eq:wave-trans-inverse-ident}`)**: For any
strongly continuous, topologically irreducible unitary representation $\rho$ and admissible vectors
$v_0, w_0 \in H$, $\mathcal{M}_{w_0} \circ \mathcal{W}_{v_0} = k I$ for a unique scalar
$k \in \mathbb{C}$, and for $w_0 = v_0$ the constant is strictly positive
($k = \alpha(v_0) \neq 0$). -/
theorem inverseWaveletL2_comp_waveletTransformCLM {G H : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableMul G] {μ : Measure G}
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : ContRepresentation ℂ G H} (hρ : ρ.IsUnitary)
    (hsc : ρ.IsJointlyContinuous) (hirr : ρ.IsTopIrreducible) {v₀ w₀ : H}
    (hv₀ : IsAdmissibleWavelet ρ μ v₀) (hw₀ : IsAdmissibleWavelet ρ μ w₀) :
    (∃! k : ℂ,
      (inverseWaveletL2 hρ hsc hirr hw₀).comp (waveletTransformCLM hρ hsc hirr hv₀) =
        k • ContinuousLinearMap.id ℂ H) ∧
    ((inverseWaveletL2 hρ hsc hirr hv₀).comp (waveletTransformCLM hρ hsc hirr hv₀) =
      (waveletDufloMooreConst hρ hsc hirr hv₀ : ℂ) • ContinuousLinearMap.id ℂ H ∧
      (waveletDufloMooreConst hρ hsc hirr hv₀ : ℂ) ≠ 0) := by
  refine ⟨schur_lemma_unitary_irreducible hρ hirr fun g ↦ ?_, ?_, ?_⟩
  · ext v
    simp only [ContinuousLinearMap.comp_apply]
    rw [waveletTransformCLM_intertwines, inverseWaveletL2_intertwines]
  · have hcomm_self : ∀ g : G,
        ((inverseWaveletL2 hρ hsc hirr hv₀).comp (waveletTransformCLM hρ hsc hirr hv₀)).comp
          (ρ g) =
          (ρ g).comp
            ((inverseWaveletL2 hρ hsc hirr hv₀).comp (waveletTransformCLM hρ hsc hirr hv₀)) := by
      intro g
      ext v
      simp only [ContinuousLinearMap.comp_apply]
      rw [waveletTransformCLM_intertwines, inverseWaveletL2_intertwines]
    obtain ⟨k, hk, _⟩ := schur_lemma_unitary_irreducible hρ hirr hcomm_self
    have hv₀_ne : v₀ ≠ 0 := (isAdmissibleWavelet_def ρ μ v₀ |>.mp hv₀).1
    have hinner_eq : k * ⟪v₀, v₀⟫_ℂ =
        (waveletDufloMooreConst hρ hsc hirr hv₀ : ℂ) * ⟪v₀, v₀⟫_ℂ := by
      calc
        k * ⟪v₀, v₀⟫_ℂ
          = ⟪v₀, (k • ContinuousLinearMap.id ℂ H) v₀⟫_ℂ := by
              rw [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]
        _ = ⟪v₀, ((inverseWaveletL2 hρ hsc hirr hv₀).comp
              (waveletTransformCLM hρ hsc hirr hv₀)) v₀⟫_ℂ := by rw [← hk]
        _ = ⟪waveletTransformCLM hρ hsc hirr hv₀ v₀,
              waveletTransformCLM hρ hsc hirr hv₀ v₀⟫_ℂ := by
              rw [ContinuousLinearMap.comp_apply, inverseWaveletL2_def,
                ContinuousLinearMap.adjoint_inner_right]
        _ = (waveletDufloMooreConst hρ hsc hirr hv₀ : ℂ) * ⟪v₀, v₀⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
              have hsq := norm_waveletTransformCLM_sq hρ hsc hirr hv₀ v₀
              simpa [Complex.ofReal_pow, Complex.ofReal_mul] using congrArg Complex.ofReal hsq
    rw [hk, mul_right_cancel₀ (inner_self_ne_zero.mpr hv₀_ne) hinner_eq]
  · exact Complex.ofReal_ne_zero.mpr (waveletDufloMooreConst_pos hρ hsc hirr hv₀).ne'

/-! ### Section 7.3: Corollary 7.5 — Intertwiners of $\rho_2$ -/

/-- Orthogonal Hardy + anti-Hardy projection identity $P_{H^2} + P_{(H^2)^\perp} = I$ on
$L^2(\mathbb{R})$. -/
theorem paleyWienerProj_hardy_add_antiHardy :
    Lp.paleyWienerProj (Ioi (0 : ℝ)) + Lp.paleyWienerProj (Iio (0 : ℝ)) =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ)) := by
  ext f : 1
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  change (𝓕 (Lp.paleyWienerProj (Ioi (0 : ℝ)) f + Lp.paleyWienerProj (Iio (0 : ℝ)) f) :
    Lp ℂ 2 volume) = 𝓕 f
  rw [FourierTransform.fourier_add]
  refine Lp.ext ?_
  have hne0 : ∀ᵐ lam : ℝ ∂volume, lam ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [Lp.coeFn_add (𝓕 (Lp.paleyWienerProj (Ioi (0 : ℝ)) f) : Lp ℂ 2 volume)
      (𝓕 (Lp.paleyWienerProj (Iio (0 : ℝ)) f) : Lp ℂ 2 volume),
    Lp.coeFn_fourier_paleyWienerProj measurableSet_Ioi f,
    Lp.coeFn_fourier_paleyWienerProj measurableSet_Iio f, hne0]
    with lam hadd hpos hneg hne
  rw [hadd, Pi.add_apply, hpos, hneg]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [indicator_of_notMem (not_lt.mpr hlt.le), indicator_of_mem (mem_Iio.mpr hlt), zero_add]
  · rw [indicator_of_mem (mem_Ioi.mpr hgt), indicator_of_notMem (not_lt.mpr hgt.le), add_zero]

theorem paleyWienerProj_commutes_affQuasiRegL2_Ioi (g : AffGroup) :
    (Lp.paleyWienerProj (Ioi (0 : ℝ))).comp (affQuasiRegL2 g) =
      (affQuasiRegL2 g).comp (Lp.paleyWienerProj (Ioi (0 : ℝ))) := by
  ext f : 1
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  change (𝓕 (Lp.paleyWienerProj (Ioi (0 : ℝ)) (affQuasiRegL2 g f)) : Lp ℂ 2 volume) =
    𝓕 (affQuasiRegL2 g (Lp.paleyWienerProj (Ioi (0 : ℝ)) f))
  rw [fourier_affQuasiRegL2]
  have hfour_eq :=
    Lp.coeFn_fourier_paleyWienerProj (Ω := Ioi (0 : ℝ)) measurableSet_Ioi (affQuasiRegL2 g f)
  rw [fourier_affQuasiRegL2 g f] at hfour_eq
  refine Lp.ext ?_
  filter_upwards [hfour_eq,
    coeFn_affCoadjointL2 g (𝓕 f),
    coeFn_affCoadjointL2 g (𝓕 (Lp.paleyWienerProj (Ioi (0 : ℝ)) f)),
    ae_eq_comp_qmp (quasiMeasurePreserving_scaleMul g.scale g.scale_ne_zero)
      (Lp.coeFn_fourier_paleyWienerProj measurableSet_Ioi f)]
    with lam h1 h3 h4 h5
  rw [h1, h4, h5]
  by_cases hpos : 0 < lam
  · have hsc_pos : 0 < g.scale * lam := mul_pos g.scale_pos hpos
    rw [indicator_of_mem (mem_Ioi.mpr hpos), indicator_of_mem (mem_Ioi.mpr hsc_pos), h3]
  · have hnot : lam ∉ Ioi (0 : ℝ) := hpos
    have hsc_not : g.scale * lam ∉ Ioi (0 : ℝ) := fun hm ↦
      hpos ((mul_pos_iff_of_pos_left g.scale_pos).mp hm)
    rw [indicator_of_notMem hnot, indicator_of_notMem hsc_not, mul_zero]

theorem paleyWienerProj_commutes_affQuasiRegL2_Iio (g : AffGroup) :
    (Lp.paleyWienerProj (Iio (0 : ℝ))).comp (affQuasiRegL2 g) =
      (affQuasiRegL2 g).comp (Lp.paleyWienerProj (Iio (0 : ℝ))) := by
  ext f : 1
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  change (𝓕 (Lp.paleyWienerProj (Iio (0 : ℝ)) (affQuasiRegL2 g f)) : Lp ℂ 2 volume) =
    𝓕 (affQuasiRegL2 g (Lp.paleyWienerProj (Iio (0 : ℝ)) f))
  rw [fourier_affQuasiRegL2]
  have hfour_eq :=
    Lp.coeFn_fourier_paleyWienerProj (Ω := Iio (0 : ℝ)) measurableSet_Iio (affQuasiRegL2 g f)
  rw [fourier_affQuasiRegL2 g f] at hfour_eq
  refine Lp.ext ?_
  filter_upwards [hfour_eq,
    coeFn_affCoadjointL2 g (𝓕 f),
    coeFn_affCoadjointL2 g (𝓕 (Lp.paleyWienerProj (Iio (0 : ℝ)) f)),
    ae_eq_comp_qmp (quasiMeasurePreserving_scaleMul g.scale g.scale_ne_zero)
      (Lp.coeFn_fourier_paleyWienerProj measurableSet_Iio f)]
    with lam h1 h3 h4 h5
  rw [h1, h4, h5]
  by_cases hneg : lam < 0
  · have hsc_neg : g.scale * lam < 0 := mul_neg_of_pos_of_neg g.scale_pos hneg
    rw [indicator_of_mem (mem_Iio.mpr hneg), indicator_of_mem (mem_Iio.mpr hsc_neg), h3]
  · have hnot : lam ∉ Iio (0 : ℝ) := hneg
    have hsc_not : g.scale * lam ∉ Iio (0 : ℝ) := fun hm ↦
      hneg (by nlinarith [mem_Iio.mp hm, g.scale_pos])
    rw [indicator_of_notMem hnot, indicator_of_notMem hsc_not, mul_zero]

/-- **Corollary 7.5 (`\label{co:intertwining-L2-H2}`, `epal-real-complex-tech.tex:2102-2111`)**:
A bounded linear operator $T : L^2(\mathbb{R}) \to_L L^2(\mathbb{R})$ commutes with $\rho_2(g)$ for
all $g \in \mathrm{Aff}$ if and only if $T = k_1 P_{H^2} + k_2 P_{(H^2)^\perp}$ for unique scalars
$(k_1, k_2) \in \mathbb{C} \times \mathbb{C}$. -/
theorem intertwining_affQuasiRegL2_eq_hardy_antiHardy_smul
    (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :
    (∀ g : AffGroup, T.comp (affQuasiRegL2 g) = (affQuasiRegL2 g).comp T) ↔
      ∃! k : ℂ × ℂ,
        T = k.1 • Lp.paleyWienerProj (Ioi (0 : ℝ)) + k.2 • Lp.paleyWienerProj (Iio (0 : ℝ)) := by
  constructor
  · intro hcomm
    let Ppos : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] hardySpaceL2 :=
      hardySpaceL2.starProjection.codRestrict hardySpaceL2 hardySpaceL2.starProjection_apply_mem
    let Pneg : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] antiHardySpaceL2 :=
      antiHardySpaceL2.starProjection.codRestrict antiHardySpaceL2
        antiHardySpaceL2.starProjection_apply_mem
    have hPpos_coe : ∀ u : Lp ℂ 2 volume, (Ppos u).1 =
        Lp.paleyWienerProj (Ioi (0 : ℝ)) u := fun u ↦ by
      rw [Lp.paleyWienerProj_def]; rfl
    have hPneg_coe : ∀ u : Lp ℂ 2 volume, (Pneg u).1 =
        Lp.paleyWienerProj (Iio (0 : ℝ)) u := fun u ↦ by
      rw [Lp.paleyWienerProj_def]; rfl
    have hPpos_inter : ∀ (g : AffGroup) (u : Lp ℂ 2 volume),
        Ppos (affQuasiRegL2 g u) = affQuasiRegHardyL2 g (Ppos u) := fun g u ↦ Subtype.ext <| by
      rw [hPpos_coe, coe_affQuasiRegHardyL2_apply, hPpos_coe]
      exact DFunLike.congr_fun (paleyWienerProj_commutes_affQuasiRegL2_Ioi g) u
    have hPneg_inter : ∀ (g : AffGroup) (u : Lp ℂ 2 volume),
        Pneg (affQuasiRegL2 g u) = affQuasiRegAntiHardyL2 g (Pneg u) := fun g u ↦ Subtype.ext <| by
      rw [hPneg_coe, coe_affQuasiRegAntiHardyL2_apply, hPneg_coe]
      exact DFunLike.congr_fun (paleyWienerProj_commutes_affQuasiRegL2_Iio g) u
    let T₁₁ : hardySpaceL2 →L[ℂ] hardySpaceL2 := Ppos.comp (T.comp hardySpaceL2.subtypeL)
    let T₂₁ : hardySpaceL2 →L[ℂ] antiHardySpaceL2 := Pneg.comp (T.comp hardySpaceL2.subtypeL)
    let T₁₂ : antiHardySpaceL2 →L[ℂ] hardySpaceL2 := Ppos.comp (T.comp antiHardySpaceL2.subtypeL)
    let T₂₂ : antiHardySpaceL2 →L[ℂ] antiHardySpaceL2 :=
      Pneg.comp (T.comp antiHardySpaceL2.subtypeL)
    have hT₁₁_comm : ∀ g : AffGroup, T₁₁.comp (affQuasiRegHardyL2 g) =
        (affQuasiRegHardyL2 g).comp T₁₁ := fun g ↦ by
      ext u : 1
      simp only [T₁₁, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        coe_affQuasiRegHardyL2_apply]
      have hc := DFunLike.congr_fun (hcomm g) u.1
      dsimp only [ContinuousLinearMap.comp_apply] at hc
      rw [hc, hPpos_inter]
    have hT₂₂_comm : ∀ g : AffGroup, T₂₂.comp (affQuasiRegAntiHardyL2 g) =
        (affQuasiRegAntiHardyL2 g).comp T₂₂ := fun g ↦ by
      ext u : 1
      simp only [T₂₂, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        coe_affQuasiRegAntiHardyL2_apply]
      have hc := DFunLike.congr_fun (hcomm g) u.1
      dsimp only [ContinuousLinearMap.comp_apply] at hc
      rw [hc, hPneg_inter]
    have hT₂₁_zero : T₂₁ = 0 := intertwiner_hardy_antiHardy_eq_zero T₂₁ fun g u ↦ by
      simp only [T₂₁, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        coe_affQuasiRegHardyL2_apply]
      have hc := DFunLike.congr_fun (hcomm g) u.1
      dsimp only [ContinuousLinearMap.comp_apply] at hc
      rw [hc, hPneg_inter]
    have hT₁₂_adj_zero : T₁₂.adjoint = 0 :=
      intertwiner_hardy_antiHardy_eq_zero T₁₂.adjoint fun g u ↦ by
        refine ext_inner_left ℂ fun v ↦ ?_
        have hT₁₂_inter : T₁₂ (affQuasiRegAntiHardyL2 g⁻¹ v) =
            affQuasiRegHardyL2 g⁻¹ (T₁₂ v) := by
          simp only [T₁₂, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
            coe_affQuasiRegAntiHardyL2_apply]
          have hc := DFunLike.congr_fun (hcomm g⁻¹) v.1
          dsimp only [ContinuousLinearMap.comp_apply] at hc
          rw [hc, hPpos_inter]
        calc
          ⟪v, T₁₂.adjoint (affQuasiRegHardyL2 g u)⟫_ℂ
            = ⟪T₁₂ v, affQuasiRegHardyL2 g u⟫_ℂ := T₁₂.adjoint_inner_right v _
          _ = ⟪(affQuasiRegHardyL2 g).adjoint (T₁₂ v), u⟫_ℂ :=
              ((affQuasiRegHardyL2 g).adjoint_inner_left u (T₁₂ v)).symm
          _ = ⟪affQuasiRegHardyL2 g⁻¹ (T₁₂ v), u⟫_ℂ := by
              rw [unitary_adjoint_eq_inv isUnitary_affQuasiRegHardyL2 g]
          _ = ⟪T₁₂ (affQuasiRegAntiHardyL2 g⁻¹ v), u⟫_ℂ := by rw [hT₁₂_inter]
          _ = ⟪affQuasiRegAntiHardyL2 g⁻¹ v, T₁₂.adjoint u⟫_ℂ :=
              (T₁₂.adjoint_inner_right _ u).symm
          _ = ⟪(affQuasiRegAntiHardyL2 g).adjoint v, T₁₂.adjoint u⟫_ℂ := by
              rw [unitary_adjoint_eq_inv isUnitary_affQuasiRegAntiHardyL2 g]
          _ = ⟪v, affQuasiRegAntiHardyL2 g (T₁₂.adjoint u)⟫_ℂ :=
              (affQuasiRegAntiHardyL2 g).adjoint_inner_left _ v
    have hT₁₂_zero : T₁₂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_adjoint T₁₂, hT₁₂_adj_zero, map_zero]
    obtain ⟨k₁, hk₁, _⟩ :=
      schur_lemma_unitary_irreducible isUnitary_affQuasiRegHardyL2
        isTopIrreducible_affQuasiRegHardyL2 hT₁₁_comm
    obtain ⟨k₂, hk₂, _⟩ :=
      schur_lemma_unitary_irreducible isUnitary_affQuasiRegAntiHardyL2
        isTopIrreducible_affQuasiRegAntiHardyL2 hT₂₂_comm
    refine ⟨(k₁, k₂), ?_, ?_⟩
    · ext f : 1
      have hf_split : f = (Ppos f).1 + (Pneg f).1 := by
        rw [hPpos_coe, hPneg_coe, ← add_apply,
          paleyWienerProj_hardy_add_antiHardy, ContinuousLinearMap.id_apply]
      have hTf_split : T f = (Ppos (T f)).1 + (Pneg (T f)).1 := by
        rw [hPpos_coe, hPneg_coe, ← add_apply,
          paleyWienerProj_hardy_add_antiHardy, ContinuousLinearMap.id_apply]
      rw [hTf_split]
      conv_lhs => rw [hf_split]
      rw [map_add, map_add, map_add, Submodule.coe_add, Submodule.coe_add]
      have hp1 : (Ppos (T (Ppos f).1)).1 = k₁ • (Ppos f).1 := by
        change (T₁₁ (Ppos f)).1 = _
        rw [hk₁]; rfl
      have hp2 : (Ppos (T (Pneg f).1)).1 = 0 := by
        change (T₁₂ (Pneg f)).1 = 0
        rw [hT₁₂_zero]; rfl
      have hn1 : (Pneg (T (Ppos f).1)).1 = 0 := by
        change (T₂₁ (Ppos f)).1 = 0
        rw [hT₂₁_zero]; rfl
      have hn2 : (Pneg (T (Pneg f).1)).1 = k₂ • (Pneg f).1 := by
        change (T₂₂ (Pneg f)).1 = _
        rw [hk₂]; rfl
      rw [hp1, hp2, hn1, hn2, add_zero, zero_add, hPpos_coe, hPneg_coe]
      rfl
    · rintro ⟨c₁, c₂⟩ hc_eq
      have := nontrivial_hardySpaceL2
      have := nontrivial_antiHardySpaceL2
      obtain ⟨u1, hu1_ne⟩ := exists_ne (0 : hardySpaceL2)
      obtain ⟨u2, hu2_ne⟩ := exists_ne (0 : antiHardySpaceL2)
      have hu1_pos : Lp.paleyWienerProj (Ioi (0 : ℝ)) u1.1 = u1.1 :=
        Lp.paleyWienerProj_eq_self_iff.mpr (Lp.mem_paleyWienerSubmodule.mp u1.2)
      have hu1_neg : Lp.paleyWienerProj (Iio (0 : ℝ)) u1.1 = 0 := by
        have horth : u1.1 ∈ antiHardySpaceL2ᗮ := by
          rw [antiHardySpaceL2_eq_hardySpaceL2_orthogonal, Submodule.orthogonal_orthogonal]
          exact u1.2
        rw [Lp.paleyWienerProj_def]
        exact antiHardySpaceL2.starProjection_apply_eq_zero_iff.mpr horth
      have hu2_neg : Lp.paleyWienerProj (Iio (0 : ℝ)) u2.1 = u2.1 :=
        Lp.paleyWienerProj_eq_self_iff.mpr (Lp.mem_paleyWienerSubmodule.mp u2.2)
      have hu2_pos : Lp.paleyWienerProj (Ioi (0 : ℝ)) u2.1 = 0 := by
        have horth : u2.1 ∈ hardySpaceL2ᗮ := by
          rw [← antiHardySpaceL2_eq_hardySpaceL2_orthogonal]
          exact u2.2
        rw [Lp.paleyWienerProj_def]
        exact hardySpaceL2.starProjection_apply_eq_zero_iff.mpr horth
      have heval1 : T u1.1 = k₁ • u1.1 := by
        have hTf : T u1.1 = (T₁₁ u1).1 + (T₂₁ u1).1 := by
          change T u1.1 = (Ppos (T u1.1)).1 + (Pneg (T u1.1)).1
          rw [hPpos_coe, hPneg_coe, ← add_apply,
            paleyWienerProj_hardy_add_antiHardy, ContinuousLinearMap.id_apply]
        rw [hTf, hk₁, hT₂₁_zero]; simp
      have heval1' : T u1.1 = c₁ • u1.1 := by
        rw [hc_eq]; simp [hu1_pos, hu1_neg]
      have hc₁_eq : c₁ = k₁ := smul_left_injective ℂ (fun h0 ↦ hu1_ne (Subtype.ext h0))
        (heval1'.symm.trans heval1)
      have heval2 : T u2.1 = k₂ • u2.1 := by
        have hTf : T u2.1 = (T₁₂ u2).1 + (T₂₂ u2).1 := by
          change T u2.1 = (Ppos (T u2.1)).1 + (Pneg (T u2.1)).1
          rw [hPpos_coe, hPneg_coe, ← add_apply,
            paleyWienerProj_hardy_add_antiHardy, ContinuousLinearMap.id_apply]
        rw [hTf, hT₁₂_zero, hk₂]; simp
      have heval2' : T u2.1 = c₂ • u2.1 := by
        rw [hc_eq]; simp [hu2_pos, hu2_neg]
      have hc₂_eq : c₂ = k₂ := smul_left_injective ℂ (fun h0 ↦ hu2_ne (Subtype.ext h0))
        (heval2'.symm.trans heval2)
      exact Prod.ext hc₁_eq hc₂_eq
  · rintro ⟨⟨k₁, k₂⟩, rfl, _⟩ g
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      paleyWienerProj_commutes_affQuasiRegL2_Ioi, paleyWienerProj_commutes_affQuasiRegL2_Iio]

/-- Fourier multiplier form of Corollary 7.5 (`\label{co:intertwining-L2-H2}`,
`epal-real-complex-tech.tex:2108-2110`): $\widehat{T f}(\lambda) =
(k_1 \chi_{(0, \infty)}(\lambda) + k_2 \chi_{(-\infty, 0)}(\lambda)) \hat{f}(\lambda)$ a.e. -/
theorem fourier_intertwining_affQuasiRegL2 (k₁ k₂ : ℂ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(𝓕 ((k₁ • Lp.paleyWienerProj (Ioi (0 : ℝ)) +
        k₂ • Lp.paleyWienerProj (Iio (0 : ℝ))) f) : Lp ℂ 2 volume) =ᵐ[volume]
      fun lam : ℝ ↦
        ((Ioi (0 : ℝ)).indicator (fun _ ↦ k₁) lam +
          (Iio (0 : ℝ)).indicator (fun _ ↦ k₂) lam) * (𝓕 f : Lp ℂ 2 volume) lam := by
  change ⇑(𝓕 (k₁ • Lp.paleyWienerProj (Ioi (0 : ℝ)) f +
    k₂ • Lp.paleyWienerProj (Iio (0 : ℝ)) f) : Lp ℂ 2 volume) =ᵐ[volume] _
  rw [FourierTransform.fourier_add, FourierTransform.fourier_smul, FourierTransform.fourier_smul]
  filter_upwards [Lp.coeFn_add (k₁ • (𝓕 (Lp.paleyWienerProj (Ioi (0 : ℝ)) f) : Lp ℂ 2 volume))
      (k₂ • (𝓕 (Lp.paleyWienerProj (Iio (0 : ℝ)) f) : Lp ℂ 2 volume)),
    Lp.coeFn_smul k₁ (𝓕 (Lp.paleyWienerProj (Ioi (0 : ℝ)) f) : Lp ℂ 2 volume),
    Lp.coeFn_smul k₂ (𝓕 (Lp.paleyWienerProj (Iio (0 : ℝ)) f) : Lp ℂ 2 volume),
    Lp.coeFn_fourier_paleyWienerProj measurableSet_Ioi f,
    Lp.coeFn_fourier_paleyWienerProj measurableSet_Iio f]
    with lam hadd hs₁ hs₂ hp₁ hp₂
  rw [hadd, Pi.add_apply, hs₁, hs₂, Pi.smul_apply, Pi.smul_apply, hp₁, hp₂, smul_eq_mul,
    smul_eq_mul]
  by_cases hpos : 0 < lam
  · have hnot_neg : lam ∉ Iio (0 : ℝ) := not_lt.mpr hpos.le
    simp [indicator_of_mem (mem_Ioi.mpr hpos), indicator_of_notMem hnot_neg]
  · have hnot_pos : lam ∉ Ioi (0 : ℝ) := hpos
    by_cases hneg : lam < 0
    · simp [indicator_of_notMem hnot_pos, indicator_of_mem (mem_Iio.mpr hneg)]
    · have hnot_neg : lam ∉ Iio (0 : ℝ) := hneg
      simp [indicator_of_notMem hnot_pos, indicator_of_notMem hnot_neg]

/-! ### Section 7.4: Example 7.6 — Hardy–Littlewood Maximal Composition -/

/-- Uncentered Hardy–Littlewood maximal function (Example 7.6, `\label{ex:hardy-littlewood}`,
`\label{eq:hardy-littlewood-comp}`),
$f^M(t) = \sup_{|b - t| < a} \frac{1}{2a} \int_{b - a}^{b + a} \|f(x)\|\,dx$, evaluated via the
Lebesgue integral `∫⁻` so non-integrable intervals contribute $\infty$ rather than $0$. -/
def uncenteredHLMaximal (f : ℝ → ℂ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ g : {g : AffGroup // |g.shift - t| < g.scale},
    ENNReal.ofReal (2 * g.1.scale)⁻¹ *
      ∫⁻ x in Icc (g.1.shift - g.1.scale) (g.1.shift + g.1.scale), ‖f x‖ₑ ∂volume

theorem uncenteredHLMaximal_def (f : ℝ → ℂ) (t : ℝ) :
    uncenteredHLMaximal f t =
      ⨆ g : {g : AffGroup // |g.shift - t| < g.scale},
        ENNReal.ofReal (2 * g.1.scale)⁻¹ *
          ∫⁻ x in Icc (g.1.shift - g.1.scale) (g.1.shift + g.1.scale), ‖f x‖ₑ ∂volume := by
  rfl

/-- **Equation (7.2a) (`\label{eq:hardy-littlewood-comp}`)**: For every locally integrable
$f \in L^1_{\mathrm{loc}}(\mathbb{R})$, composing the non-tangential maximal contravariant
transform `supPairing ... nontangentialReconVec` with the modulus-averaging covariant transform
under `affQuasiRegInftyFun` yields `uncenteredHLMaximal`. -/
theorem nontangentialMaximal_covariant_modulusAvg_eq {f : ℝ → ℂ} (hf : LocallyIntegrable f volume)
    (t : ℝ) :
    supPairing (fun g : AffGroup ↦ ((covariantTransform affQuasiRegInftyFun modulusAvgFiducial f g :
        ℝ) : ℂ))
      (fun g : AffGroup ↦ affQuasiRegInftyFun g nontangentialReconVec t) =
      uncenteredHLMaximal f t := by
  rw [contravariantTransform_supPairing_nontangential, nontangentialMaximalAff_def,
    uncenteredHLMaximal_def]
  refine iSup_congr fun g ↦ ?_
  have hfun : affQuasiRegInftyFun = affQuasiRegFun 0 := by
    ext k w x; simp [affQuasiRegInftyFun_apply, affQuasiRegFun_def]
  have hc := covariantTransform_modulusAvgFiducial_eq (p := 0) (q := 1) (by simp) f g.1
  have hnn : 0 ≤ covariantTransform affQuasiRegInftyFun modulusAvgFiducial f g.1 := by
    rw [covariantTransform_apply, modulusAvgFiducial_def]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hnn, hfun, hc, div_one,
    Real.rpow_neg_one]
  have hrew : g.1.scale⁻¹ / 2 *
      ∫ x in Icc (g.1.shift - g.1.scale) (g.1.shift + g.1.scale), ‖f x‖ =
      (2 * g.1.scale)⁻¹ * ∫ x in Icc (g.1.shift - g.1.scale) (g.1.shift + g.1.scale), ‖f x‖ := by
    ring
  rw [hrew, ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith [g.1.scale_pos])),
    ofReal_integral_norm_eq_lintegral_eNorm (hf.integrableOn_isCompact isCompact_Icc)]

/-- **Equation (7.2b) (`\label{eq:hardy-littlewood-comp}`)**: `uncenteredHLMaximal f t` coincides
with the supremum over all open-containing intervals $b_1 < t < b_2$ of
$\frac{1}{b_2 - b_1} \int_{b_1}^{b_2} \|f(x)\|\,dx$. -/
theorem uncenteredHLMaximal_eq_biSup_Icc (f : ℝ → ℂ) (t : ℝ) :
    uncenteredHLMaximal f t =
      ⨆ (b₁ : {b₁ : ℝ // b₁ < t}) (b₂ : {b₂ : ℝ // t < b₂}),
        ENNReal.ofReal (b₂.1 - b₁.1)⁻¹ * ∫⁻ x in Icc b₁.1 b₂.1, ‖f x‖ₑ ∂volume := by
  rw [uncenteredHLMaximal_def]
  refine le_antisymm (iSup_le fun g ↦ ?_) (iSup₂_le fun b₁ b₂ ↦ ?_)
  · have habs := abs_lt.mp g.2
    let b₁ : {b₁ : ℝ // b₁ < t} := ⟨g.1.shift - g.1.scale, by linarith⟩
    let b₂ : {b₂ : ℝ // t < b₂} := ⟨g.1.shift + g.1.scale, by linarith⟩
    have hdiff : b₂.1 - b₁.1 = 2 * g.1.scale := by dsimp [b₁, b₂]; ring
    have hle := le_iSup₂ (f := fun (u₁ : {b₁ : ℝ // b₁ < t}) (u₂ : {b₂ : ℝ // t < b₂}) ↦
      ENNReal.ofReal (u₂.1 - u₁.1)⁻¹ * ∫⁻ x in Icc u₁.1 u₂.1, ‖f x‖ₑ ∂volume) b₁ b₂
    simpa [b₁, b₂, hdiff] using hle
  · have ha_pos : 0 < (b₂.1 - b₁.1) / 2 := by linarith [b₁.2, b₂.2]
    let g₀ : AffGroup := ⟨(b₂.1 - b₁.1) / 2, ha_pos, (b₁.1 + b₂.1) / 2⟩
    have hcone : |g₀.shift - t| < g₀.scale := by
      rw [abs_lt]
      dsimp [g₀]
      constructor <;> linarith [b₁.2, b₂.2]
    have hlo : g₀.shift - g₀.scale = b₁.1 := by dsimp [g₀]; ring
    have hhi : g₀.shift + g₀.scale = b₂.1 := by dsimp [g₀]; ring
    have h2a : 2 * g₀.scale = b₂.1 - b₁.1 := by dsimp [g₀]; ring
    have hle := le_iSup (fun g : {g : AffGroup // |g.shift - t| < g.scale} ↦
      ENNReal.ofReal (2 * g.1.scale)⁻¹ *
        ∫⁻ x in Icc (g.1.shift - g.1.scale) (g.1.shift + g.1.scale), ‖f x‖ₑ ∂volume) ⟨g₀, hcone⟩
    simpa [hlo, hhi, h2a] using hle

/-- Covariance $\rho_p(g) M = M \rho_p(g)$ of the nonlinear Hardy–Littlewood maximal operator
(Example 7.6, `\label{ex:hardy-littlewood}`, `epal-real-complex-tech.tex:2144-2149`). -/
theorem uncenteredHLMaximal_affQuasiRegFun (p : ℝ) (g₀ : AffGroup) (f : ℝ → ℂ) (t : ℝ) :
    uncenteredHLMaximal (affQuasiRegFun p g₀ f) t =
      ENNReal.ofReal (g₀.scale ^ (-(1 / p))) *
        uncenteredHLMaximal f ((t - g₀.shift) / g₀.scale) := by
  rw [uncenteredHLMaximal_def, uncenteredHLMaximal_def, ENNReal.mul_iSup]
  let e : {g : AffGroup // |g.shift - t| < g.scale} ≃
      {h : AffGroup // |h.shift - (t - g₀.shift) / g₀.scale| < h.scale} :=
    { toFun := fun g ↦ ⟨g₀⁻¹ * g.1, by
        simp only [AffGroup.mul_scale, AffGroup.mul_shift, AffGroup.inv_scale, AffGroup.inv_shift]
        have hrew : g₀.scale⁻¹ * g.1.shift + -(g₀.shift / g₀.scale) -
            (t - g₀.shift) / g₀.scale = (g.1.shift - t) / g₀.scale := by
          field_simp [g₀.scale_ne_zero]; ring
        rw [hrew, abs_div, abs_of_pos g₀.scale_pos, inv_mul_eq_div]
        exact div_lt_div_of_pos_right g.2 g₀.scale_pos⟩
      invFun := fun h ↦ ⟨g₀ * h.1, by
        simp only [AffGroup.mul_scale, AffGroup.mul_shift]
        have hrew : g₀.scale * h.1.shift + g₀.shift - t =
            g₀.scale * (h.1.shift - (t - g₀.shift) / g₀.scale) := by
          field_simp [g₀.scale_ne_zero]; ring
        rw [hrew, abs_mul, abs_of_pos g₀.scale_pos]
        exact mul_lt_mul_of_pos_left h.2 g₀.scale_pos⟩
      left_inv := fun g ↦ Subtype.ext (mul_inv_cancel_left g₀ g.1)
      right_inv := fun h ↦ Subtype.ext (inv_mul_cancel_left g₀ h.1) }
  let T : ℝ ≃ᵐ ℝ :=
    (MeasurableEquiv.mulLeft₀ g₀.scale g₀.scale_ne_zero).trans
      (MeasurableEquiv.addRight g₀.shift)
  have hT_apply : ∀ u : ℝ, T u = g₀.scale * u + g₀.shift := fun _ ↦ rfl
  have hvol_eq : (volume : Measure ℝ) = ENNReal.ofReal g₀.scale • Measure.map T volume := by
    refine Measure.ext fun s hs ↦ ?_
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.map_apply T.measurable hs]
    have hpre : T ⁻¹' s = (fun u : ℝ ↦ g₀.scale * u) ⁻¹' ((fun y : ℝ ↦ y + g₀.shift) ⁻¹' s) :=
      rfl
    rw [hpre, Real.volume_preimage_mul_left g₀.scale_ne_zero,
      (measurePreserving_add_right volume g₀.shift).measure_preimage hs.nullMeasurableSet,
      abs_of_pos (inv_pos.mpr g₀.scale_pos), ← mul_assoc,
      ← ENNReal.ofReal_mul g₀.scale_pos.le, mul_inv_cancel₀ g₀.scale_ne_zero,
      ENNReal.ofReal_one, one_mul]
  rw [← Equiv.iSup_comp e.symm]
  refine iSup_congr fun h ↦ ?_
  have hlo : (e.symm h).1.shift - (e.symm h).1.scale =
      g₀.scale * (h.1.shift - h.1.scale) + g₀.shift := by
    dsimp [e]; simp only [AffGroup.mul_shift, AffGroup.mul_scale]; ring
  have hhi : (e.symm h).1.shift + (e.symm h).1.scale =
      g₀.scale * (h.1.shift + h.1.scale) + g₀.shift := by
    dsimp [e]; simp only [AffGroup.mul_shift, AffGroup.mul_scale]; ring
  have hsc : (e.symm h).1.scale = g₀.scale * h.1.scale := rfl
  let s_img : Set ℝ :=
    Icc (g₀.scale * (h.1.shift - h.1.scale) + g₀.shift)
      (g₀.scale * (h.1.shift + h.1.scale) + g₀.shift)
  let s_dom : Set ℝ := Icc (h.1.shift - h.1.scale) (h.1.shift + h.1.scale)
  have hmem_T : ∀ u : ℝ, T u ∈ s_img ↔ u ∈ s_dom := fun u ↦ by
    simp only [s_img, s_dom, mem_Icc, hT_apply]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> nlinarith [g₀.scale_pos]
  have hlint : ∫⁻ x in s_img, ‖affQuasiRegFun p g₀ f x‖ₑ ∂volume =
      ENNReal.ofReal g₀.scale * ENNReal.ofReal (g₀.scale ^ (-(1 / p))) *
        ∫⁻ u in s_dom, ‖f u‖ₑ ∂volume := by
    have hind : (fun u : ℝ ↦ s_img.indicator (fun x ↦ ‖affQuasiRegFun p g₀ f x‖ₑ) (T u)) =
        fun u : ℝ ↦ ENNReal.ofReal (g₀.scale ^ (-(1 / p))) *
          s_dom.indicator (fun y ↦ ‖f y‖ₑ) u := by
      ext u
      by_cases hu : u ∈ s_dom
      · rw [indicator_of_mem ((hmem_T u).mpr hu), indicator_of_mem hu, affQuasiRegFun_def,
          hT_apply, eNorm_mul, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg g₀.scale_pos.le _)]
        congr 3
        field_simp [g₀.scale_ne_zero]; ring
      · rw [indicator_of_notMem (mt (hmem_T u).mp hu), indicator_of_notMem hu, mul_zero]
    calc
      ∫⁻ x in s_img, ‖affQuasiRegFun p g₀ f x‖ₑ ∂volume
        = ∫⁻ x, s_img.indicator (fun y ↦ ‖affQuasiRegFun p g₀ f y‖ₑ) x ∂volume :=
            (lintegral_indicator measurableSet_Icc _).symm
      _ = ∫⁻ x, s_img.indicator (fun y ↦ ‖affQuasiRegFun p g₀ f y‖ₑ) x
            ∂(ENNReal.ofReal g₀.scale • Measure.map T volume) := by rw [← hvol_eq]
      _ = ENNReal.ofReal g₀.scale *
            ∫⁻ u, s_img.indicator (fun y ↦ ‖affQuasiRegFun p g₀ f y‖ₑ) (T u) ∂volume := by
            rw [lintegral_smul_measure, lintegral_map_equiv _ T, smul_eq_mul]
      _ = ENNReal.ofReal g₀.scale *
            (ENNReal.ofReal (g₀.scale ^ (-(1 / p))) * ∫⁻ u in s_dom, ‖f u‖ₑ ∂volume) := by
            rw [hind, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_indicator measurableSet_Icc]
      _ = ENNReal.ofReal g₀.scale * ENNReal.ofReal (g₀.scale ^ (-(1 / p))) *
            ∫⁻ u in s_dom, ‖f u‖ₑ ∂volume := by ring
  rw [hlo, hhi, hsc]
  change ENNReal.ofReal (2 * (g₀.scale * h.1.scale))⁻¹ *
      ∫⁻ x in s_img, ‖affQuasiRegFun p g₀ f x‖ₑ ∂volume = _
  rw [hlint]
  have hcoeff : ENNReal.ofReal (2 * (g₀.scale * h.1.scale))⁻¹ * ENNReal.ofReal g₀.scale =
      ENNReal.ofReal (2 * h.1.scale)⁻¹ := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (by nlinarith [g₀.scale_pos, h.1.scale_pos]))]
    congr 1
    field_simp [g₀.scale_ne_zero, h.1.scale_ne_zero]
  calc
    ENNReal.ofReal (2 * (g₀.scale * h.1.scale))⁻¹ *
        (ENNReal.ofReal g₀.scale * ENNReal.ofReal (g₀.scale ^ (-(1 / p))) *
          ∫⁻ u in s_dom, ‖f u‖ₑ ∂volume)
      = (ENNReal.ofReal (2 * (g₀.scale * h.1.scale))⁻¹ * ENNReal.ofReal g₀.scale) *
          ENNReal.ofReal (g₀.scale ^ (-(1 / p))) * ∫⁻ u in s_dom, ‖f u‖ₑ ∂volume := by ring
    _ = ENNReal.ofReal (2 * h.1.scale)⁻¹ * ENNReal.ofReal (g₀.scale ^ (-(1 / p))) *
          ∫⁻ u in s_dom, ‖f u‖ₑ ∂volume := by rw [hcoeff]
    _ = ENNReal.ofReal (g₀.scale ^ (-(1 / p))) *
          (ENNReal.ofReal (2 * h.1.scale)⁻¹ * ∫⁻ u in s_dom, ‖f u‖ₑ ∂volume) := by ring

end Papers.arxiv_1209_5072
