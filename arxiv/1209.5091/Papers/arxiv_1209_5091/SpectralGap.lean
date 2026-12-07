module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Steenbergen, Caroline Klivans, Sayan
   Mukherjee, "A Cheeger-Type Inequality on Simplicial Complexes", arXiv:1209.5091,
   https://arxiv.org/abs/1209.5091. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1209_5091.Laplacian

/-!
# Rayleigh Quotients, Simplicial Spectral Gaps, and Eigenvector Attainment

Finite-dimensional orthogonal-complement and coset-minimum Rayleigh quotient theory, the $k$-th
coboundary and boundary spectral gaps $\lambda^k(K)$ and $\lambda_k(K)$, and compact unit-sphere
eigenvector attainment for `arXiv:1209.5091` (*A Cheeger-type inequality on simplicial complexes*
by John Steenbergen, Caroline Klivans, and Sayan Mukherjee).

## Main declarations

- **Abstract finite-dimensional Rayleigh engine** (`Papers.arxiv_1209_5091`):
  `rayleighQuotientSet`, `sInf_rayleighQuotientSet_nonneg`, `sInf_rayleighQuotientSet_le`,
  `ne_top_of_sInf_rayleighQuotientSet_ne_zero`, `sInf_rayleighQuotientSet_le_of_eigenvector`,
  `sInf_rayleighQuotientSet_eq_coset_sInf`, `exists_eigenvector_rayleighQuotientSet`,
  `sInf_rayleighQuotientSet_eq_zero_iff`.
- **Up and down Rayleigh spectral gaps, coset minima, and eigenvector attainment**
  (`Papers.arxiv_1209_5091`):
  `upSpectralGap`, `downSpectralGap`, `upSpectralGap_nonneg`, `downSpectralGap_nonneg`,
  `upSpectralGap_le_rayleigh`, `downSpectralGap_le_rayleigh`, `downSpectralGap_top_le_rayleigh`,
  `upSpectralGap_eq_coset_sInf`, `downSpectralGap_eq_coset_sInf`,
  `exists_eigenvector_upSpectralGap`, `exists_eigenvector_downSpectralGap`,
  `exists_eigenvector_downSpectralGap_top`.

## Source correspondence

- `Comb_Boundary_Cheeger_Inequality.tex` (`arXiv:1209.5091`):
  - Section 2.3 (lines 192–195): orthogonal-complement and coset-minimum Rayleigh quotient
    characterizations of $\lambda^k$ and $\lambda_k$, and compact unit-sphere eigenvector attainment
    on finite complexes.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace

universe u

namespace Papers.arxiv_1209_5091

open AbstractSimplicialComplex

/-! ### 1. Abstract finite-dimensional Rayleigh-quotient engine -/

section RayleighEngineBasic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Set of Rayleigh quotients $\lVert T f \rVert^2 / \lVert f \rVert^2$ over nonzero vectors
$f \in S^\perp$. -/
@[expose] def rayleighQuotientSet (T : E →L[ℝ] F) (S : Submodule ℝ E) : Set ℝ :=
  (fun f : E ↦ ‖T f‖ ^ 2 / ‖f‖ ^ 2) '' {f | f ∈ Sᗮ ∧ f ≠ 0}

/-- Definitional equation for `rayleighQuotientSet`. -/
theorem rayleighQuotientSet_def (T : E →L[ℝ] F) (S : Submodule ℝ E) :
    rayleighQuotientSet T S = (fun f : E ↦ ‖T f‖ ^ 2 / ‖f‖ ^ 2) '' {f | f ∈ Sᗮ ∧ f ≠ 0} :=
  rfl

private theorem bddBelow_rayleighQuotientSet (T : E →L[ℝ] F) (S : Submodule ℝ E) :
    BddBelow (rayleighQuotientSet T S) :=
  ⟨0, by rintro _ ⟨f, -, rfl⟩; positivity⟩

/-- Nonnegativity of `sInf (rayleighQuotientSet T S)`. -/
theorem sInf_rayleighQuotientSet_nonneg (T : E →L[ℝ] F) (S : Submodule ℝ E) :
    0 ≤ sInf (rayleighQuotientSet T S) :=
  Real.sInf_nonneg (by rintro _ ⟨f, -, rfl⟩; positivity)

/-- Rayleigh upper bound on `sInf (rayleighQuotientSet T S)` for any nonzero $f \in S^\perp$. -/
theorem sInf_rayleighQuotientSet_le {T : E →L[ℝ] F} {S : Submodule ℝ E} {f : E}
    (hfS : f ∈ Sᗮ) (hf0 : f ≠ 0) :
    sInf (rayleighQuotientSet T S) ≤ ‖T f‖ ^ 2 / ‖f‖ ^ 2 :=
  csInf_le (bddBelow_rayleighQuotientSet T S) ⟨f, ⟨hfS, hf0⟩, rfl⟩

/-- Nonvanishing of `sInf (rayleighQuotientSet T S)` forces $S \neq \top$. -/
theorem ne_top_of_sInf_rayleighQuotientSet_ne_zero {T : E →L[ℝ] F} {S : Submodule ℝ E}
    (h : sInf (rayleighQuotientSet T S) ≠ 0) : S ≠ ⊤ := by
  rintro rfl
  apply h
  have hemp : {f : E | f ∈ (⊤ : Submodule ℝ E)ᗮ ∧ f ≠ 0} = ∅ := by
    ext f
    simp [Submodule.top_orthogonal_eq_bot]
  rw [rayleighQuotientSet_def, hemp]
  simp

private theorem coset_norm_sq_sInf_eq (S : Submodule ℝ E) [S.HasOrthogonalProjection] (f : E) :
    sInf ((fun g : E ↦ ‖f + g‖ ^ 2) '' (S : Set E)) =
      ‖f - S.starProjection f‖ ^ 2 := by
  let p : E := S.starProjection f
  let q : E := f - p
  have hpS : p ∈ S := S.starProjection_apply_mem f
  have hqO : q ∈ Sᗮ := S.sub_starProjection_mem_orthogonal f
  refine IsLeast.csInf_eq ⟨⟨-p, neg_mem hpS, ?_⟩, ?_⟩
  · dsimp only
    have heq : f + -p = q := sub_eq_add_neg f p ▸ rfl
    rw [heq]
  · rintro _ ⟨g, hgS, rfl⟩
    dsimp only
    have hsplit : f + g = q + (p + g) := by dsimp only [q]; abel
    have horth : ⟪q, p + g⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' S q).mp hqO (p + g) (add_mem hpS hgS)
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
    linarith [sq_nonneg ‖p + g‖]

/-- Any nonzero eigenvector $v$ of $T^* T$ with nonzero eigenvalue $\mu \neq 0$ lies in $S^\perp$
whenever $S \subseteq \ker T$, yielding $\inf(\mathrm{rayleighQuotientSet}\, T\, S) \le \mu$. -/
theorem sInf_rayleighQuotientSet_le_of_eigenvector [CompleteSpace E] [CompleteSpace F]
    {T : E →L[ℝ] F} {S : Submodule ℝ E} (hST : ∀ s ∈ S, T s = 0) {μ : ℝ} (hμ : μ ≠ 0) {v : E}
    (hv : v ≠ 0) (heig : ContinuousLinearMap.adjoint T (T v) = μ • v) :
    sInf (rayleighQuotientSet T S) ≤ μ := by
  have hvO : v ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal']
    intro s hs
    have h0 : μ * ⟪v, s⟫_ℝ = 0 := by
      calc μ * ⟪v, s⟫_ℝ = ⟪μ • v, s⟫_ℝ := (real_inner_smul_left v s μ).symm
        _ = ⟪ContinuousLinearMap.adjoint T (T v), s⟫_ℝ := by rw [heig]
        _ = ⟪T v, T s⟫_ℝ := ContinuousLinearMap.adjoint_inner_left T s (T v)
        _ = 0 := by rw [hST s hs, inner_zero_right]
    exact (mul_eq_zero.mp h0).resolve_left hμ
  have hnorm_sq : ‖T v‖ ^ 2 = μ * ‖v‖ ^ 2 := by
    calc ‖T v‖ ^ 2 = ⟪T v, T v⟫_ℝ := (real_inner_self_eq_norm_sq (T v)).symm
      _ = ⟪ContinuousLinearMap.adjoint T (T v), v⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_left T v (T v)).symm
      _ = ⟪μ • v, v⟫_ℝ := by rw [heig]
      _ = μ * ‖v‖ ^ 2 := by rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hvn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  calc sInf (rayleighQuotientSet T S) ≤ ‖T v‖ ^ 2 / ‖v‖ ^ 2 :=
        sInf_rayleighQuotientSet_le hvO hv
    _ = μ := by rw [hnorm_sq, mul_div_cancel_right₀ μ hvn]

end RayleighEngineBasic

section RayleighEngineCoset

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Equivalence between orthogonal-complement Rayleigh minimization and coset-distance Rayleigh
minimization when $\mathrm{im}\, A \subseteq \ker T$. -/
theorem sInf_rayleighQuotientSet_eq_coset_sInf (T : E →L[ℝ] F) (A : G →L[ℝ] E)
    (hTA : ∀ g ∈ LinearMap.range A.toLinearMap, T g = 0) :
    sInf (rayleighQuotientSet T (LinearMap.range A.toLinearMap)) =
      sInf ((fun f : E ↦ ‖T f‖ ^ 2 / sInf ((fun g : E ↦ ‖f + g‖ ^ 2) '' Set.range A)) ''
        {f | f ∉ LinearMap.range A.toLinearMap}) := by
  let S : Submodule ℝ E := LinearMap.range A.toLinearMap
  have _ : CompleteSpace S := (Submodule.isClosed_of_finiteDimensional S).completeSpace_coe
  have hrange : Set.range A = (S : Set E) := rfl
  rw [hrange]
  congr 1
  ext r
  simp only [rayleighQuotientSet_def, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, ⟨hqO, hq0⟩, rfl⟩
    have hq_not_S : q ∉ S := fun hqS ↦
      hq0 ((Submodule.mem_bot ℝ).mp (Submodule.inf_orthogonal_eq_bot S ▸ ⟨hqS, hqO⟩))
    have hp0 : S.starProjection q = 0 :=
      LinearMap.mem_ker.mp (S.ker_starProjection.symm ▸ hqO)
    refine ⟨q, hq_not_S, ?_⟩
    rw [coset_norm_sq_sInf_eq S q, hp0, sub_zero]
  · rintro ⟨f, hf_not_S, rfl⟩
    let p : E := S.starProjection f
    let q : E := f - p
    have hpS : p ∈ S := S.starProjection_apply_mem f
    have hqO : q ∈ Sᗮ := S.sub_starProjection_mem_orthogonal f
    have hq0 : q ≠ 0 := fun h0 ↦ hf_not_S (sub_eq_zero.mp h0 ▸ hpS)
    have hTq : T q = T f := by
      rw [map_sub, hTA p hpS, sub_zero]
    refine ⟨q, ⟨hqO, hq0⟩, ?_⟩
    rw [coset_norm_sq_sInf_eq S f, hTq]

end RayleighEngineCoset

section RayleighEngineCompact

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private theorem linear_term_eq_zero_of_forall_quad_nonneg {a b : ℝ}
    (h : ∀ t : ℝ, 0 ≤ 2 * t * a + t ^ 2 * b) : a = 0 := by
  by_contra ha
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  by_cases hb : b ≤ 0
  · have h1 := h (-a)
    nlinarith
  · push Not at hb
    have h1 := h (-a / b)
    have hcalc : 2 * (-a / b) * a + (-a / b) ^ 2 * b = -(a ^ 2 / b) := by
      field_simp
      ring
    rw [hcalc] at h1
    linarith [div_pos ha2 hb]

/-- Compact unit-sphere attainment of the minimum Rayleigh quotient on $S^\perp$ by an eigenvector
of $T^* T$. -/
theorem exists_eigenvector_rayleighQuotientSet [CompleteSpace E] {T : E →L[ℝ] F}
    {S : Submodule ℝ E} (hST : ∀ s ∈ S, T s = 0) (hS : S ≠ ⊤) :
    ∃ f : E, f ∈ Sᗮ ∧ f ≠ 0 ∧
      ContinuousLinearMap.adjoint T (T f) = sInf (rayleighQuotientSet T S) • f ∧
        ‖T f‖ ^ 2 / ‖f‖ ^ 2 = sInf (rayleighQuotientSet T S) := by
  have _ : CompleteSpace S := (Submodule.isClosed_of_finiteDimensional S).completeSpace_coe
  have hSorth_ne_bot : Sᗮ ≠ ⊥ := fun hbot ↦
    hS (by rw [← Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := S), hbot, sup_bot_eq])
  obtain ⟨v₀, hv₀S, hv₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSorth_ne_bot
  let u₀ : Sᗮ := ⟨‖v₀‖⁻¹ • v₀, Sᗮ.smul_mem ‖v₀‖⁻¹ hv₀S⟩
  have hu₀_norm : ‖u₀‖ = 1 := by
    change ‖‖v₀‖⁻¹ • v₀‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀0)]
  have hcomp : IsCompact (Metric.sphere (0 : Sᗮ) 1) := isCompact_sphere (0 : Sᗮ) 1
  have hne : (Metric.sphere (0 : Sᗮ) 1).Nonempty := ⟨u₀, by simp [hu₀_norm]⟩
  have hcont : Continuous (fun w : Sᗮ ↦ ‖T w.1‖ ^ 2) :=
    (continuous_pow 2).comp (continuous_norm.comp (T.continuous.comp continuous_subtype_val))
  obtain ⟨u, hu_mem, hu_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hu_norm : ‖u.1‖ = 1 := by simpa using hu_mem
  have hu_ne : u.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  let lam : ℝ := sInf (rayleighQuotientSet T S)
  have hle_all : ∀ g ∈ Sᗮ, g ≠ 0 → ‖T u.1‖ ^ 2 ≤ ‖T g‖ ^ 2 / ‖g‖ ^ 2 := by
    intro g hgS hg0
    let w : Sᗮ := ⟨‖g‖⁻¹ • g, Sᗮ.smul_mem ‖g‖⁻¹ hgS⟩
    have hw_mem : w ∈ Metric.sphere (0 : Sᗮ) 1 := by
      simp only [Metric.mem_sphere, dist_zero_right]
      change ‖‖g‖⁻¹ • g‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg0)]
    have hmin : ‖T u.1‖ ^ 2 ≤ ‖T w.1‖ ^ 2 := hu_min hw_mem
    have hTw : ‖T w.1‖ ^ 2 = ‖T g‖ ^ 2 / ‖g‖ ^ 2 := by
      change ‖T (‖g‖⁻¹ • g)‖ ^ 2 = ‖T g‖ ^ 2 / ‖g‖ ^ 2
      rw [map_smul, norm_smul, norm_inv, norm_norm, mul_pow, inv_pow, div_eq_inv_mul]
    exact hTw ▸ hmin
  have hlam_eq : ‖T u.1‖ ^ 2 = lam := by
    apply le_antisymm
    · refine le_csInf ⟨‖T u.1‖ ^ 2 / ‖u.1‖ ^ 2, ⟨u.1, ⟨u.2, hu_ne⟩, rfl⟩⟩ ?_
      rintro _ ⟨g, ⟨hgS, hg0⟩, rfl⟩
      exact hle_all g hgS hg0
    · simpa [hu_norm] using sInf_rayleighQuotientSet_le u.2 hu_ne
  have hquad_nonneg : ∀ g ∈ Sᗮ, 0 ≤ ‖T g‖ ^ 2 - lam * ‖g‖ ^ 2 := by
    intro g hgS
    by_cases hg0 : g = 0
    · subst hg0; simp
    · have hpos : 0 < ‖g‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hg0)
      have hdiv : lam ≤ ‖T g‖ ^ 2 / ‖g‖ ^ 2 := hlam_eq ▸ hle_all g hgS hg0
      have hmul : lam * ‖g‖ ^ 2 ≤ ‖T g‖ ^ 2 := (le_div_iff₀ hpos).mp hdiv
      linarith
  have horth_res : ∀ h ∈ Sᗮ, ⟪ContinuousLinearMap.adjoint T (T u.1) - lam • u.1, h⟫_ℝ = 0 := by
    intro h hhS
    apply linear_term_eq_zero_of_forall_quad_nonneg (b := ‖T h‖ ^ 2 - lam * ‖h‖ ^ 2)
    intro t
    have hgh : u.1 + t • h ∈ Sᗮ := add_mem u.2 (Sᗮ.smul_mem t hhS)
    have hq := hquad_nonneg (u.1 + t • h) hgh
    have h1 : ‖T (u.1 + t • h)‖ ^ 2 =
        lam + 2 * t * ⟪ContinuousLinearMap.adjoint T (T u.1), h⟫_ℝ + t ^ 2 * ‖T h‖ ^ 2 := by
      rw [map_add, map_smul, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, hlam_eq, ContinuousLinearMap.adjoint_inner_left]
      ring
    have h2 : ‖u.1 + t • h‖ ^ 2 = 1 + 2 * t * ⟪u.1, h⟫_ℝ + t ^ 2 * ‖h‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        hu_norm, one_pow]
      ring
    rw [h1, h2] at hq
    rw [inner_sub_left, real_inner_smul_left]
    linarith
  have hadj_mem : ContinuousLinearMap.adjoint T (T u.1) ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal']
    intro s hs
    rw [ContinuousLinearMap.adjoint_inner_left, hST s hs, inner_zero_right]
  have hres_mem : ContinuousLinearMap.adjoint T (T u.1) - lam • u.1 ∈ Sᗮ :=
    sub_mem hadj_mem (Sᗮ.smul_mem lam u.2)
  have hres_zero : ContinuousLinearMap.adjoint T (T u.1) - lam • u.1 = 0 :=
    inner_self_eq_zero.mp (horth_res _ hres_mem)
  refine ⟨u.1, u.2, hu_ne, sub_eq_zero.mp hres_zero, ?_⟩
  rw [hu_norm, one_pow, div_one, hlam_eq]

/-- Vanishing criterion for `sInf (rayleighQuotientSet T S)` on a finite-dimensional inner product
space with $S \subseteq \ker T$ and $S \neq \top$. -/
theorem sInf_rayleighQuotientSet_eq_zero_iff [CompleteSpace E] {T : E →L[ℝ] F}
    {S : Submodule ℝ E} (hST : ∀ s ∈ S, T s = 0) (hS : S ≠ ⊤) :
    sInf (rayleighQuotientSet T S) = 0 ↔ ∃ f : E, T f = 0 ∧ f ∉ S := by
  have _ : CompleteSpace S := (Submodule.isClosed_of_finiteDimensional S).completeSpace_coe
  constructor
  · intro h0
    obtain ⟨f, hfO, hf0, -, hray⟩ := exists_eigenvector_rayleighQuotientSet hST hS
    rw [h0] at hray
    have hTf0 : T f = 0 := by
      have hsq : ‖T f‖ ^ 2 = 0 := by
        have hfn : ‖f‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hf0)
        exact (div_eq_zero_iff.mp hray).resolve_right hfn
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hf_not_S : f ∉ S := fun hfS ↦
      hf0 ((Submodule.mem_bot ℝ).mp (Submodule.inf_orthogonal_eq_bot S ▸ ⟨hfS, hfO⟩))
    exact ⟨f, hTf0, hf_not_S⟩
  · rintro ⟨x, hTx, hx_not_S⟩
    let p : E := S.starProjection x
    let q : E := x - p
    have hpS : p ∈ S := S.starProjection_apply_mem x
    have hqO : q ∈ Sᗮ := S.sub_starProjection_mem_orthogonal x
    have hq0 : q ≠ 0 := fun h0 ↦ hx_not_S (sub_eq_zero.mp h0 ▸ hpS)
    have hTq : T q = 0 := by rw [map_sub, hTx, hST p hpS, sub_self]
    apply le_antisymm _ (sInf_rayleighQuotientSet_nonneg T S)
    have hle := sInf_rayleighQuotientSet_le (T := T) hqO hq0
    simpa [hTq] using hle

end RayleighEngineCompact

/-! ### 2. Spectral gaps $\lambda^k$ and $\lambda_k$, coset minima, and eigenvector attainment -/

section SpectralGaps

variable {ι : Type u} [LinearOrder ι]

/-- $k$-th coboundary (up) spectral gap $\lambda^k(K)$ of a finite simplicial complex $K$, defined
as the Rayleigh quotient infimum of $\lVert \delta^k f \rVert_2^2 / \lVert f \rVert_2^2$ over
nonzero $f \perp \mathrm{im}\, \delta^{\mathrm{in}}_k$. -/
@[expose] def upSpectralGap (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (k : ℕ) : ℝ :=
  sInf ((fun f : K.HilbertChain k ↦ ‖hilbertCoboundary K k f‖ ^ 2 / ‖f‖ ^ 2) ''
    {f | f ∈ (LinearMap.range (hilbertInCoboundary K k).toLinearMap)ᗮ ∧ f ≠ 0})

/-- Definitional equation for `upSpectralGap`. -/
theorem upSpectralGap_def (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (k : ℕ) :
    upSpectralGap K k =
      sInf ((fun f : K.HilbertChain k ↦ ‖hilbertCoboundary K k f‖ ^ 2 / ‖f‖ ^ 2) ''
        {f | f ∈ (LinearMap.range (hilbertInCoboundary K k).toLinearMap)ᗮ ∧ f ≠ 0}) :=
  rfl

/-- $k$-th boundary (down) spectral gap $\lambda_k(K)$ of a finite simplicial complex $K$, defined
as the Rayleigh quotient infimum of
$\lVert \partial_k^{\mathrm{out}} f \rVert_2^2 / \lVert f \rVert_2^2$ over nonzero
$f \perp \mathrm{im}\, \partial_{k + 1}$. -/
@[expose] def downSpectralGap (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (k : ℕ) : ℝ :=
  sInf ((fun f : K.HilbertChain k ↦
    ‖K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k f‖ ^ 2 /
      ‖f‖ ^ 2) ''
    {f | f ∈ (LinearMap.range
      (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k).toLinearMap)ᗮ ∧
      f ≠ 0})

/-- Definitional equation for `downSpectralGap`. -/
theorem downSpectralGap_def (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (k : ℕ) :
    downSpectralGap K k =
      sInf ((fun f : K.HilbertChain k ↦
        ‖K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k f‖ ^ 2 /
          ‖f‖ ^ 2) ''
        {f | f ∈ (LinearMap.range
          (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k).toLinearMap)ᗮ ∧
          f ≠ 0}) :=
  rfl

/-- Every incoming Hilbert coboundary lies in $\ker \delta^k$. -/
theorem hilbertCoboundary_eq_zero_of_mem_range (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (k : ℕ) :
    ∀ g ∈ LinearMap.range (hilbertInCoboundary K k).toLinearMap, hilbertCoboundary K k g = 0 := by
  rintro _ ⟨u, rfl⟩
  change (hilbertCoboundary K k ∘L hilbertInCoboundary K k) u = 0
  rw [hilbertCoboundary_comp_hilbertInCoboundary, zero_apply]

/-- Every incoming Hilbert boundary lies in $\ker \partial_k^{\mathrm{out}}$. -/
theorem weightedOutBoundary_eq_zero_of_mem_range (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (k : ℕ) :
    ∀ g ∈ LinearMap.range
      (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k).toLinearMap,
      K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k g = 0 := by
  intro g hg
  exact LinearMap.mem_ker.mp (K.range_weightedBoundary_le_ker_weightedOutBoundary
    K.isPositiveSimplicialWeight_unitSimplicialWeight k hg)

/-- `hilbertToCochainEquiv` identifies incoming Hilbert coboundaries with
`LinearMap.range (inCoboundaryMap K ℝ k)`. -/
theorem hilbertToCochainEquiv_mem_range_inCoboundaryMap_iff
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] (k : ℕ)
    (f : K.HilbertChain k) :
    hilbertToCochainEquiv K k f ∈ LinearMap.range (inCoboundaryMap K ℝ k) ↔
      f ∈ LinearMap.range (hilbertInCoboundary K k).toLinearMap := by
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨(prevHilbertToCochainEquiv K k).symm ψ, (hilbertToCochainEquiv K k).injective ?_⟩
    rw [ContinuousLinearMap.coe_coe, hilbertToCochainEquiv_hilbertInCoboundary,
      LinearEquiv.apply_symm_apply, hψ]
  · rintro ⟨g, rfl⟩
    exact ⟨prevHilbertToCochainEquiv K k g, (hilbertToCochainEquiv_hilbertInCoboundary K k g).symm⟩

/-- `hilbertToChainEquiv` identifies incoming Hilbert boundaries with
`LinearMap.range (TauCeti.OrderedSimplicialChain.boundary ℝ k)`. -/
theorem hilbertToChainEquiv_mem_range_boundary_iff
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] (k : ℕ)
    (f : K.HilbertChain k) :
    hilbertToChainEquiv K k f ∈ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary ℝ k) ↔
      f ∈ LinearMap.range
        (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k).toLinearMap := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨(hilbertToChainEquiv K (k + 1)).symm z, (hilbertToChainEquiv K k).injective ?_⟩
    rw [ContinuousLinearMap.coe_coe, hilbertToChainEquiv_weightedBoundary,
      LinearEquiv.apply_symm_apply, hz]
  · rintro ⟨g, rfl⟩
    exact ⟨hilbertToChainEquiv K (k + 1) g, (hilbertToChainEquiv_weightedBoundary K k g).symm⟩

/-- Equivalence of properness of the incoming coboundary range on Hilbert vs algebraic cochains. -/
theorem range_hilbertInCoboundary_ne_top_iff (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (k : ℕ) :
    LinearMap.range (hilbertInCoboundary K k).toLinearMap ≠ ⊤ ↔
      LinearMap.range (inCoboundaryMap K ℝ k) ≠ ⊤ := by
  refine not_congr ⟨fun htop ↦ eq_top_iff.mpr fun φ _ ↦ ?_,
    fun htop ↦ eq_top_iff.mpr fun f _ ↦ ?_⟩
  · have hmem : (hilbertToCochainEquiv K k).symm φ ∈
        LinearMap.range (hilbertInCoboundary K k).toLinearMap := htop ▸ Submodule.mem_top
    simpa using (hilbertToCochainEquiv_mem_range_inCoboundaryMap_iff K k _).mpr hmem
  · exact (hilbertToCochainEquiv_mem_range_inCoboundaryMap_iff K k f).mp (htop ▸ Submodule.mem_top)

/-- Equivalence of properness of the incoming boundary range on Hilbert vs ordered chains. -/
theorem range_weightedBoundary_ne_top_iff (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (k : ℕ) :
    LinearMap.range
        (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k).toLinearMap ≠ ⊤ ↔
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ k) ≠ ⊤ := by
  refine not_congr ⟨fun htop ↦ eq_top_iff.mpr fun z _ ↦ ?_,
    fun htop ↦ eq_top_iff.mpr fun f _ ↦ ?_⟩
  · have hmem : (hilbertToChainEquiv K k).symm z ∈
        LinearMap.range
          (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k).toLinearMap :=
      htop ▸ Submodule.mem_top
    simpa using (hilbertToChainEquiv_mem_range_boundary_iff K k _).mpr hmem
  · exact (hilbertToChainEquiv_mem_range_boundary_iff K k f).mp (htop ▸ Submodule.mem_top)

/-- Nonnegativity of the coboundary spectral gap $\lambda^k(K) \ge 0$. -/
theorem upSpectralGap_nonneg (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (k : ℕ) : 0 ≤ upSpectralGap K k :=
  sInf_rayleighQuotientSet_nonneg (hilbertCoboundary K k)
    (LinearMap.range (hilbertInCoboundary K k).toLinearMap)

/-- Nonnegativity of the boundary spectral gap $\lambda_k(K) \ge 0$. -/
theorem downSpectralGap_nonneg (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (k : ℕ) : 0 ≤ downSpectralGap K k :=
  sInf_rayleighQuotientSet_nonneg
    (K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k)
    (LinearMap.range
      (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k).toLinearMap)

/-- Rayleigh upper bound on $\lambda^k(K)$ for any nonzero $f \perp \mathrm{im}\,
\delta^{\mathrm{in}}_k$. -/
theorem upSpectralGap_le_rayleigh {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {k : ℕ} {f : K.HilbertChain k}
    (hforth : f ∈ (LinearMap.range (hilbertInCoboundary K k).toLinearMap)ᗮ) (hf0 : f ≠ 0) :
    upSpectralGap K k ≤ ‖hilbertCoboundary K k f‖ ^ 2 / ‖f‖ ^ 2 :=
  sInf_rayleighQuotientSet_le hforth hf0

/-- Rayleigh upper bound on $\lambda_k(K)$ for any nonzero $f \perp \mathrm{im}\, \partial_{k+1}$.
-/
theorem downSpectralGap_le_rayleigh {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {k : ℕ} {f : K.HilbertChain k}
    (hforth : f ∈ (LinearMap.range
      (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k).toLinearMap)ᗮ)
    (hf0 : f ≠ 0) :
    downSpectralGap K k ≤
      ‖K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k f‖ ^ 2 /
        ‖f‖ ^ 2 :=
  sInf_rayleighQuotientSet_le hforth hf0

private theorem range_weightedBoundary_top_eq_bot {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ} (hK : IsSimplicialMComplex K m) :
    LinearMap.range
        (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight m).toLinearMap =
      ⊥ := by
  have _ : IsEmpty (K.RealizationCell (m + 1)) := hK.2.2
  rw [eq_bot_iff]
  rintro _ ⟨u, rfl⟩
  have hu0 : u = 0 := by ext c; exact IsEmpty.elim ‹_› c
  rw [hu0, map_zero, Submodule.mem_bot]

private theorem range_boundary_top_ne_top_real {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hK : IsSimplicialMComplex K m) :
    LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ m) ≠ ⊤ := by
  have _ : IsEmpty (K.RealizationCell (m + 1)) := hK.2.2
  obtain ⟨σ⟩ := hK.2.1
  intro htop
  have hmem : Finsupp.single σ (1 : ℝ) ∈
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ m) :=
    htop ▸ Submodule.mem_top
  obtain ⟨u, hu⟩ := hmem
  have hu0 : u = 0 := Finsupp.ext fun c ↦ IsEmpty.elim ‹_› c
  rw [hu0, map_zero] at hu
  have h1 : (1 : ℝ) = 0 := by simpa using congrArg (fun z ↦ z σ) hu.symm
  exact one_ne_zero h1

/-- Top-dimensional Rayleigh upper bound on a simplicial $m$-complex: since $K$ has no
$(m + 1)$-cells, $\lambda_m(K) \le \lVert \partial_m^{\mathrm{out}} f \rVert_2^2 / \lVert f
\rVert_2^2$ for every nonzero $m$-chain $f \in \mathcal{H}_m(K)$. -/
theorem downSpectralGap_top_le_rayleigh {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ} {f : K.HilbertChain m}
    (hK : IsSimplicialMComplex K m) (hf0 : f ≠ 0) :
    downSpectralGap K m ≤
      ‖K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight m f‖ ^ 2 /
        ‖f‖ ^ 2 := by
  refine downSpectralGap_le_rayleigh ?_ hf0
  rw [range_weightedBoundary_top_eq_bot hK, Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

/-- Coset-minimum Rayleigh identity for $\lambda^k(K)$: minimizing over nonzero
$f \perp \mathrm{im}\, \delta^{\mathrm{in}}_k$ coincides with minimizing
$\lVert \delta^k f \rVert_2^2 / \inf_{g \in \mathrm{im}\, \delta^{\mathrm{in}}_k} \lVert f + g
\rVert_2^2$ over $f \notin \mathrm{im}\, \delta^{\mathrm{in}}_k$. -/
theorem upSpectralGap_eq_coset_sInf (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (k : ℕ) :
    upSpectralGap K k =
      sInf ((fun f : K.HilbertChain k ↦
        ‖hilbertCoboundary K k f‖ ^ 2 /
          sInf ((fun g : K.HilbertChain k ↦ ‖f + g‖ ^ 2) ''
            Set.range (hilbertInCoboundary K k))) ''
        {f | f ∉ LinearMap.range (hilbertInCoboundary K k).toLinearMap}) :=
  sInf_rayleighQuotientSet_eq_coset_sInf (hilbertCoboundary K k) (hilbertInCoboundary K k)
    (hilbertCoboundary_eq_zero_of_mem_range K k)

/-- Coset-minimum Rayleigh identity for $\lambda_k(K)$: minimizing over nonzero
$f \perp \mathrm{im}\, \partial_{k + 1}$ coincides with minimizing
$\lVert \partial_k^{\mathrm{out}} f \rVert_2^2 / \inf_{g \in \mathrm{im}\, \partial_{k + 1}}
\lVert f + g \rVert_2^2$ over $f \notin \mathrm{im}\, \partial_{k + 1}$. -/
theorem downSpectralGap_eq_coset_sInf (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (k : ℕ) :
    downSpectralGap K k =
      sInf ((fun f : K.HilbertChain k ↦
        ‖K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k f‖ ^ 2 /
          sInf ((fun g : K.HilbertChain k ↦ ‖f + g‖ ^ 2) ''
            Set.range (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k))) ''
        {f | f ∉ LinearMap.range
          (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k).toLinearMap}) :=
  sInf_rayleighQuotientSet_eq_coset_sInf
    (K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k)
    (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k)
    (weightedOutBoundary_eq_zero_of_mem_range K k)

/-- Eigenvector attainment for $\lambda^k(K)$: whenever $\mathrm{im}\, \delta^{\mathrm{in}}_k \neq
C^k(K; \mathbb{R})$, there exists a nonzero vector $f \perp \mathrm{im}\, \delta^{\mathrm{in}}_k$
satisfying $L_k^{\mathrm{up}} f = \lambda^k(K) f$ and attaining the Rayleigh quotient
$\lambda^k(K)$. -/
theorem exists_eigenvector_upSpectralGap {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {k : ℕ}
    (hrange : LinearMap.range (inCoboundaryMap K ℝ k) ≠ ⊤) :
    ∃ f : K.HilbertChain k,
      f ∈ (LinearMap.range (hilbertInCoboundary K k).toLinearMap)ᗮ ∧
        f ≠ 0 ∧
        upLaplacian K k f = upSpectralGap K k • f ∧
        ‖hilbertCoboundary K k f‖ ^ 2 / ‖f‖ ^ 2 = upSpectralGap K k := by
  have hS : LinearMap.range (hilbertInCoboundary K k).toLinearMap ≠ ⊤ :=
    (range_hilbertInCoboundary_ne_top_iff K k).mpr hrange
  obtain ⟨f, hfO, hf0, heig, hray⟩ := exists_eigenvector_rayleighQuotientSet
    (hilbertCoboundary_eq_zero_of_mem_range K k) hS
  rw [hilbertCoboundary_def, ContinuousLinearMap.adjoint_adjoint, ← hilbertCoboundary_def] at heig
  exact ⟨f, hfO, hf0, heig, hray⟩

/-- Eigenvector attainment for $\lambda_k(K)$: whenever $\mathrm{im}\, \partial_{k + 1} \neq
C_k(K; \mathbb{R})$, there exists a nonzero vector $f \perp \mathrm{im}\, \partial_{k + 1}$
satisfying $L_k^{\mathrm{down}} f = \lambda_k(K) f$ and attaining the Rayleigh quotient
$\lambda_k(K)$. -/
theorem exists_eigenvector_downSpectralGap {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {k : ℕ}
    (hrange : LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ k) ≠ ⊤) :
    ∃ f : K.HilbertChain k,
      f ∈ (LinearMap.range
        (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k).toLinearMap)ᗮ ∧
        f ≠ 0 ∧
        downLaplacian K k f = downSpectralGap K k • f ∧
        ‖K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k f‖ ^ 2 /
          ‖f‖ ^ 2 = downSpectralGap K k := by
  have hS : LinearMap.range
      (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k).toLinearMap ≠ ⊤ :=
    (range_weightedBoundary_ne_top_iff K k).mpr hrange
  exact exists_eigenvector_rayleighQuotientSet (weightedOutBoundary_eq_zero_of_mem_range K k) hS

/-- Top-dimensional eigenvector attainment on any simplicial $m$-complex $K$: without any auxiliary
range hypothesis, $\lambda_m(K)$ is attained by a nonzero eigenvector of $L_m^{\mathrm{down}}$. -/
theorem exists_eigenvector_downSpectralGap_top {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ} (hK : IsSimplicialMComplex K m) :
    ∃ f : K.HilbertChain m,
      f ∈ (LinearMap.range
        (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight m).toLinearMap)ᗮ ∧
        f ≠ 0 ∧
        downLaplacian K m f = downSpectralGap K m • f ∧
        ‖K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight m f‖ ^ 2 /
          ‖f‖ ^ 2 = downSpectralGap K m :=
  exists_eigenvector_downSpectralGap (range_boundary_top_ne_top_real hK)

end SpectralGaps

end Papers.arxiv_1209_5091
