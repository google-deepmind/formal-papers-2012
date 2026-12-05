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

public import Papers.arxiv_1212_6560.BiInvariantFrenet
public import Papers.arxiv_1212_6560.SpinorTriad

/-!
# Spinor Frenet Equations on Three-Dimensional Bi-Invariant Lie Groups

Let $G$ be a three-dimensional smooth real Lie group equipped with a bi-invariant (more generally,
$\mathrm{ad}(\mathfrak{g})$-invariant left-invariant) Riemannian metric and Levi-Civita connection
$D$. Combining `Papers.«arxiv-1212.6560».SpinorTriad` with
`Papers.«arxiv-1212.6560».BiInvariantFrenet`, we formalize Section 3 (general and abelian spinor
Frenet theory) of O. Zeki Okuyucu, Ö. Gökmen Yıldız, and Murat Tosun, *Spinor Frenet equations in
three dimensional Lie groups* (`arXiv:1212.6560v1`):

1. **Spinor representation of Lie-algebra triads
(`Papers.«arxiv-1212.6560».SpinorRepresentsLieTriad`)**:
   coordinate triad representation relative to an orthonormal basis $X$ of $T_1 G$, two-to-one
   uniqueness, pointwise unit-spinor existence, local $C^m$ unit-spinor lifts, and impossibility of
   the unsigned mate equation.
2. **Spinor Frenet equations (`Papers.«arxiv-1212.6560».lie_frenet_iff_spinor_deriv`,
   `Papers.«arxiv-1212.6560».covariant_frenet_iff_spinor_deriv`,
   `Papers.«arxiv-1212.6560».spinor_frenet_of_arcLength_curve`)**: equivalence of the
   left-trivialized and
   ambient covariant Frenet systems with
   $\phi'(s) = -\frac{i (\tau - \tau_G)}{2} \phi(s) + \frac{\kappa}{2} \widehat{\phi(s)}$,
   derivation and local $C^1$ spinor-lift existence along $C^3$ arc-length curves with $\kappa > 0$,
   and constant basis-torsion specialization helpers.
3. **Abelian Lie groups (`Papers.«arxiv-1212.6560».lieGroupTorsion_eq_zero_of_commGroup`,
   `Papers.«arxiv-1212.6560».lie_frenet_iff_spinor_deriv_commGroup`,
   `Papers.«arxiv-1212.6560».covariant_frenet_iff_spinor_deriv_commGroup`,
   `Papers.«arxiv-1212.6560».spinor_frenet_of_arcLength_curve_commGroup`)**: vanishing of $\tau_G$
   on any
   commutative smooth Lie group and reduction to
   $\phi'(s) = -\frac{i \tau}{2} \phi(s) + \frac{\kappa}{2} \widehat{\phi(s)}$.
4. **Concrete circular-helix witness on $\mathbb{R}^3$ (`Papers.«arxiv-1212.6560».euclideanHelix`,
   `Papers.«arxiv-1212.6560».euclideanHelixSpinor`,
   `Papers.«arxiv-1212.6560».not_exists_unsigned_spinor_euclideanHelix`)**: equips
   `Multiplicative (EuclideanSpace ℝ (Fin 3))` with its standard bi-invariant metric, computes
   $\kappa = 3 / 5$, $\tau_G = 0$, and $\tau = 4 / 5$ along a smooth unit-speed circular helix,
   constructs a global smooth unit spinor solution of the spinor Frenet ODE, and refutes the
   unsigned mate equation at every $s \in \mathbb{R}$.

## Main declarations

* `Papers.«arxiv-1212.6560».SpinorRepresentsLieTriad`,
`Papers.«arxiv-1212.6560».spinorRepresentsLieTriad_iff`,
  `Papers.«arxiv-1212.6560».spinorRepresentsLieTriad_eq_or_eq_neg`,
  `Papers.«arxiv-1212.6560».exists_spinorRepresentsLieTriad_of_orthonormal_lieCross`,
  `Papers.«arxiv-1212.6560».exists_contDiffAt_spinorRepresentsLieTriad`,
  `Papers.«arxiv-1212.6560».not_exists_unsigned_spinor_of_orthonormal_lieCross`.
* `Papers.«arxiv-1212.6560».lie_frenet_hasDerivAt_iff_spinor_hasDerivAt`,
  `Papers.«arxiv-1212.6560».lie_frenet_iff_spinor_deriv`,
  `Papers.«arxiv-1212.6560».covariant_frenet_iff_spinor_deriv`,
  `Papers.«arxiv-1212.6560».spinor_frenet_of_arcLength_curve`,
  `Papers.«arxiv-1212.6560».spinor_frenet_of_arcLength_curve_of_contMDiff`,
  `Papers.«arxiv-1212.6560».exists_contDiffAt_spinor_frenet_of_arcLength_curve`,
  `Papers.«arxiv-1212.6560».lie_frenet_iff_spinor_deriv_of_lieGroupTorsion_eq`,
  `Papers.«arxiv-1212.6560».covariant_frenet_iff_spinor_deriv_of_lieGroupTorsion_eq`,
  `Papers.«arxiv-1212.6560».spinor_frenet_of_arcLength_curve_of_lieGroupTorsion_eq`.
* `Papers.«arxiv-1212.6560».lieGroupTorsion_eq_zero_of_commGroup`,
  `Papers.«arxiv-1212.6560».curveLieGroupTorsion_eq_zero_of_commGroup`,
  `Papers.«arxiv-1212.6560».lie_frenet_iff_spinor_deriv_commGroup`,
  `Papers.«arxiv-1212.6560».covariant_frenet_iff_spinor_deriv_commGroup`,
  `Papers.«arxiv-1212.6560».spinor_frenet_of_arcLength_curve_commGroup`,
  `Papers.«arxiv-1212.6560».spinor_frenet_of_arcLength_curve_commGroup_of_contMDiff`.
* `Papers.«arxiv-1212.6560».euclidean3BiInvariantMetric`,
  `Papers.«arxiv-1212.6560».isBiInvariantRiemannianMetric_euclidean3BiInvariantMetric`,
  `Papers.«arxiv-1212.6560».euclidean3Basis`, `Papers.«arxiv-1212.6560».euclideanHelix`,
  `Papers.«arxiv-1212.6560».euclideanHelixSpinor`,
  `Papers.«arxiv-1212.6560».deriv_euclideanHelixSpinor`,
  `Papers.«arxiv-1212.6560».exists_contDiff_spinor_frenet_euclideanHelix`,
  `Papers.«arxiv-1212.6560».not_exists_unsigned_spinor_euclideanHelix`.

## Source correspondence

In `main.tex` (`arXiv:1212.6560v1`):
* `\label{3-2}`: `Papers.«arxiv-1212.6560».SpinorRepresentsLieTriad`,
  `Papers.«arxiv-1212.6560».spinorRepresentsLieTriad_def`,
  `Papers.«arxiv-1212.6560».spinorRepresentsLieTriad_iff`,
  `Papers.«arxiv-1212.6560».spinorRepresentsLieTriad_neg_iff`,
  `Papers.«arxiv-1212.6560».spinorRepresentsLieTriad_eq_or_eq_neg`,
  `Papers.«arxiv-1212.6560».exists_spinorRepresentsLieTriad_of_orthonormal_lieCross`,
  `Papers.«arxiv-1212.6560».exists_contDiffAt_spinorRepresentsLieTriad`,
  `Papers.«arxiv-1212.6560».not_exists_unsigned_spinor_of_orthonormal_lieCross`,
  `Papers.«arxiv-1212.6560».not_exists_unsigned_spinor_euclideanHelix`.
* `\label{teo 3.1}`: `Papers.«arxiv-1212.6560».lie_frenet_hasDerivAt_iff_spinor_hasDerivAt`,
  `Papers.«arxiv-1212.6560».lie_frenet_iff_spinor_deriv`,
  `Papers.«arxiv-1212.6560».covariant_frenet_iff_spinor_deriv`,
  `Papers.«arxiv-1212.6560».covariant_frenet_iff_spinor_deriv_of_isBiInvariantRiemannianMetric`,
  `Papers.«arxiv-1212.6560».spinor_frenet_of_arcLength_curve`,
  `Papers.«arxiv-1212.6560».spinor_frenet_of_arcLength_curve_of_contMDiff`,
  `Papers.«arxiv-1212.6560».spinor_frenet_of_arcLength_curve_of_isBiInvariantRiemannianMetric`,
  `Papers.«arxiv-1212.6560».exists_contDiffAt_spinor_frenet_of_arcLength_curve`,
  `Papers.«arxiv-1212.6560».exists_contDiffAt_spinor_frenet_of_arcLength_curve_of_contMDiff`,
  `Papers.«arxiv-1212.6560».lie_frenet_iff_spinor_deriv_of_lieGroupTorsion_eq`,
  `Papers.«arxiv-1212.6560».covariant_frenet_iff_spinor_deriv_of_lieGroupTorsion_eq`,
  `Papers.«arxiv-1212.6560».spinor_frenet_of_arcLength_curve_of_lieGroupTorsion_eq`,
  `Papers.«arxiv-1212.6560».spinor_frenet_of_arcLength_curve_of_lieGroupTorsion_eq_of_contMDiff`.
* `\label{rem 3.1}`: `Papers.«arxiv-1212.6560».lieGroupTorsion_eq_zero_of_commGroup`,
  `Papers.«arxiv-1212.6560».curveLieGroupTorsion_eq_zero_of_commGroup`.
* `\label{cor 3.1}`: `Papers.«arxiv-1212.6560».lie_frenet_iff_spinor_deriv_commGroup`,
  `Papers.«arxiv-1212.6560».covariant_frenet_iff_spinor_deriv_commGroup`,
  `Papers.«arxiv-1212.6560».spinor_frenet_of_arcLength_curve_commGroup`,
  `Papers.«arxiv-1212.6560».spinor_frenet_of_arcLength_curve_commGroup_of_contMDiff`,
  `Papers.«arxiv-1212.6560».deriv_euclideanHelixSpinor`,
  `Papers.«arxiv-1212.6560».exists_contDiff_spinor_frenet_euclideanHelix`.

## Formalization notes

* Display equation `(3.2)` (`\label{3-2}`, `main.tex` line 342 of `arXiv:1212.6560v1`) writes
  $N + i B = \phi^t \sigma \phi$ and $T = \widehat{\phi^t} \sigma \phi$, omitting the minus sign
  from $c = -\widehat{\phi^t} \sigma \phi$ in `(2.5)` (`\label{2-5}`, line 217); the derivation
  following `(3.2)` uses $T = -\widehat{\phi^t} \sigma \phi$ to obtain $2 g (N + i B) - 2 h T$.
  For every right-handed orthonormal frame $(T, N, B)$ in $T_1 G$, the unsigned system has no
  solution $\phi \in \mathbb{C}^2$
  (`Papers.«arxiv-1212.6560».not_exists_unsigned_spinor_of_orthonormal_lieCross`);
  in particular, along the unit-speed circular helix `Papers.«arxiv-1212.6560».euclideanHelix` on
  `Multiplicative (EuclideanSpace ℝ (Fin 3))`, the unsigned equation admits no spinor at any
  $s \in \mathbb{R}$ (`Papers.«arxiv-1212.6560».not_exists_unsigned_spinor_euclideanHelix`), whereas
  `Papers.«arxiv-1212.6560».SpinorRepresentsLieTriad` admits the global smooth unit spinor lift
  `Papers.«arxiv-1212.6560».euclideanHelixSpinor`.
-/

public section

open Bundle Filter InnerProductGeometry Manifold Set TauCeti.Manifold WithLp
open scoped ContDiff EuclideanSpace Manifold Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_1212_6560

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Spinor Representation of Lie-Algebra Triads and Left-Trivialized Equivalence -/

section SpinorLieTriad

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]

/-- Relative to an orthonormal basis $X$ of $T_1 G$, a two-component spinor $\phi \in \mathbb{C}^2$
represents the ordered triad $(a, b, c)$ in $T_1 G$ if $\phi$ represents the coordinate triad of
$(a, b, c)$ in $\mathbb{R}^3$ under `X.repr`. -/
def SpinorRepresentsLieTriad (X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G)))
    (ϕ : Fin 2 → ℂ) (a b c : TangentSpace I (1 : G)) : Prop :=
  Papers.arxiv_1212_6560.SpinorRepresentsTriad ϕ (X.repr a) (X.repr b) (X.repr c)

/-- Definitional unfolding of `Papers.«arxiv-1212.6560».SpinorRepresentsLieTriad`. -/
theorem spinorRepresentsLieTriad_def (X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G)))
    (ϕ : Fin 2 → ℂ) (a b c : TangentSpace I (1 : G)) :
    SpinorRepresentsLieTriad X ϕ a b c =
      Papers.arxiv_1212_6560.SpinorRepresentsTriad ϕ (X.repr a) (X.repr b) (X.repr c) := by rfl

/-- Characterization of `Papers.«arxiv-1212.6560».SpinorRepresentsLieTriad` via `X.repr`. -/
@[simp, grind =]
theorem spinorRepresentsLieTriad_iff {X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G))}
    {ϕ : Fin 2 → ℂ} {a b c : TangentSpace I (1 : G)} :
    SpinorRepresentsLieTriad X ϕ a b c ↔
      Papers.arxiv_1212_6560.SpinorRepresentsTriad ϕ (X.repr a) (X.repr b) (X.repr c) := by rfl

/-- Negating a spinor preserves `SpinorRepresentsLieTriad`. -/
theorem spinorRepresentsLieTriad_neg_iff {X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G))}
    {ϕ : Fin 2 → ℂ} {a b c : TangentSpace I (1 : G)} :
    SpinorRepresentsLieTriad X (-ϕ) a b c ↔ SpinorRepresentsLieTriad X ϕ a b c := by
  rw [spinorRepresentsLieTriad_iff, spinorRepresentsLieTriad_iff,
    Papers.arxiv_1212_6560.spinorRepresentsTriad_neg_iff]

/-- **Two-to-one uniqueness of `SpinorRepresentsLieTriad`**: if $\phi$ and $\psi$ represent the
same ordered triad $(a, b, c)$ in $T_1 G$ relative to $X$, then $\psi = \phi$ or $\psi = -\phi$. -/
theorem spinorRepresentsLieTriad_eq_or_eq_neg
    {X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G))}
    {ϕ ψ : Fin 2 → ℂ} {a b c : TangentSpace I (1 : G)}
    (hϕ : SpinorRepresentsLieTriad X ϕ a b c) (hψ : SpinorRepresentsLieTriad X ψ a b c) :
    ψ = ϕ ∨ ψ = -ϕ :=
  Papers.arxiv_1212_6560.spinorRepresentsTriad_eq_or_eq_neg
    (spinorRepresentsLieTriad_iff.mp hϕ) (spinorRepresentsLieTriad_iff.mp hψ)

/-- If a unit spinor ($\overline{\phi}^\top \phi = 1$) represents $(n, b, t)$ in $T_1 G$ relative
to $X$, then $(t, n, b)$ is orthonormal and satisfies $b = t \times_X n$. -/
theorem SpinorRepresentsLieTriad.orthonormal_and_eq_lieCross
    {X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G))}
    {ϕ : Fin 2 → ℂ} {n b t : TangentSpace I (1 : G)}
    (h : SpinorRepresentsLieTriad X ϕ n b t)
    (hunit : Papers.arxiv_1212_6560.spinorNormSq ϕ = 1) :
    Orthonormal ℝ ![t, n, b] ∧ b = lieCross X t n :=
  (isRightHandedFrame3_repr_iff X t n b).mp
    ((spinorRepresentsLieTriad_iff.mp h).isRightHandedFrame3_of_spinorNormSq_eq_one hunit).2

/-- If $\phi$ is differentiable at $s$ and represents $(N, B, T)$ on a neighborhood of $s$, then
$T$, $N$, and $B$ are differentiable at $s$. -/
theorem differentiableAt_triad_of_spinorRepresentsLieTriad
    (X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G)))
    {T N B : ℝ → TangentSpace I (1 : G)} {ϕ : ℝ → (Fin 2 → ℂ)} {s : ℝ}
    (hϕ : DifferentiableAt ℝ ϕ s)
    (hrep : ∀ᶠ r in nhds s, SpinorRepresentsLieTriad X (ϕ r) (N r) (B r) (T r)) :
    DifferentiableAt ℝ T s ∧ DifferentiableAt ℝ N s ∧ DifferentiableAt ℝ B s := by
  rcases Papers.arxiv_1212_6560.differentiableAt_triad_of_spinorRepresentsTriad hϕ
    (hrep.mono fun r hr ↦ spinorRepresentsLieTriad_iff.mp hr) with ⟨hdT, hdN, hdB⟩
  have hpull {f : ℝ → TangentSpace I (1 : G)}
      (hf : DifferentiableAt ℝ (fun r ↦ X.repr (f r)) s) : DifferentiableAt ℝ f s := by
    have heq : (fun r ↦ X.repr.symm (X.repr (f r))) = f :=
      funext fun r ↦ X.repr.symm_apply_apply (f r)
    exact heq ▸ X.repr.symm.toContinuousLinearEquiv.differentiableAt.comp s hf
  exact ⟨hpull hdT, hpull hdN, hpull hdB⟩

/-- Every right-handed orthonormal frame $(t, n, b)$ in $T_1 G$ with $b = t \times_X n$ is
represented as $(n, b, t)$ relative to $X$ by a unit spinor $\phi \in \mathbb{C}^2$. -/
theorem exists_spinorRepresentsLieTriad_of_orthonormal_lieCross
    (X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G)))
    {t n b : TangentSpace I (1 : G)}
    (hon : Orthonormal ℝ ![t, n, b]) (hb : b = lieCross X t n) :
    ∃ ϕ : Fin 2 → ℂ,
      SpinorRepresentsLieTriad X ϕ n b t ∧ Papers.arxiv_1212_6560.spinorNormSq ϕ = 1 :=
  exists_spinorRepresentsTriad_of_isRightHandedFrame3
    ((isRightHandedFrame3_repr_iff X t n b).mpr ⟨hon, hb⟩)

/-- **Local $C^m$ unit spinor lift in $T_1 G$**: for any moving frame $(T, N, B)$ with $N, B$ of
class $C^m$ at $s_0$ that is orthonormal with $B = T \times_X N$ near $s_0$, there exists a $C^m$
unit spinor curve $\phi$ at $s_0$ representing $(N, B, T)$ near $s_0$. -/
theorem exists_contDiffAt_spinorRepresentsLieTriad
    (X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G)))
    {T N B : ℝ → TangentSpace I (1 : G)} {m : WithTop ℕ∞} {s₀ : ℝ}
    (hN : ContDiffAt ℝ m N s₀) (hB : ContDiffAt ℝ m B s₀)
    (hframe : ∀ᶠ s in nhds s₀, Orthonormal ℝ ![T s, N s, B s] ∧ B s = lieCross X (T s) (N s)) :
    ∃ ϕ : ℝ → (Fin 2 → ℂ), ContDiffAt ℝ m ϕ s₀ ∧
      ∀ᶠ s in nhds s₀,
        SpinorRepresentsLieTriad X (ϕ s) (N s) (B s) (T s) ∧
          Papers.arxiv_1212_6560.spinorNormSq (ϕ s) = 1 :=
  Papers.arxiv_1212_6560.exists_contDiffAt_spinorRepresentsTriad
    (X.repr.toContinuousLinearEquiv.contDiff.contDiffAt.comp s₀ hN)
    (X.repr.toContinuousLinearEquiv.contDiff.contDiffAt.comp s₀ hB)
    (hframe.mono fun s hs ↦ (isRightHandedFrame3_repr_iff X (T s) (N s) (B s)).mpr hs)

/-- **Impossibility of omitting the minus sign in the spinor mate equation on $T_1 G$**: for any
orthonormal frame $(T, N, B)$ in $T_1 G$ with $B = T \times_X N$, no spinor $\phi \in \mathbb{C}^2$
satisfies $\phi^\top \sigma \phi = N + i B$ and $\widehat{\phi}^\top \sigma \phi = T$ in
$X$-coordinates. -/
theorem not_exists_unsigned_spinor_of_orthonormal_lieCross
    (X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G)))
    {T N B : TangentSpace I (1 : G)}
    (hon : Orthonormal ℝ ![T, N, B]) (hB : B = lieCross X T N) :
    ¬ ∃ ϕ : Fin 2 → ℂ,
      Papers.arxiv_1212_6560.spinorSigmaPairing ϕ ϕ =
        Papers.arxiv_1212_6560.complexify3 (X.repr N) (X.repr B) ∧
      Papers.arxiv_1212_6560.spinorSigmaPairing (Papers.arxiv_1212_6560.spinorMate ϕ) ϕ =
        Papers.arxiv_1212_6560.complexify3 (X.repr T) 0 :=
  Papers.arxiv_1212_6560.not_exists_spinor_pos_mate_of_isRightHandedFrame3
    ((isRightHandedFrame3_repr_iff X T N B).mpr ⟨hon, hB⟩)

private lemma hasDerivAt_repr_iff (X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G)))
    {f : ℝ → TangentSpace I (1 : G)} {v : TangentSpace I (1 : G)} {s : ℝ} :
    HasDerivAt f v s ↔ HasDerivAt (fun r ↦ X.repr (f r)) (X.repr v) s := by
  refine ⟨fun hf ↦
    X.repr.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hf,
    fun hfR ↦ ?_⟩
  have h :=
    X.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hfR
  have hfun : (fun r ↦ X.repr.symm (X.repr (f r))) = f :=
    funext fun r ↦ X.repr.symm_apply_apply (f r)
  have hval : X.repr.symm (X.repr v) = v := X.repr.symm_apply_apply v
  exact hfun ▸ hval ▸ h

/-- **`HasDerivAt` equivalence between the left-trivialized Lie-group Frenet system and the spinor
Frenet equation** for a spinor curve $\phi$ of unit norm at $s$ representing $(N, B, T)$ near
$s$. -/
theorem lie_frenet_hasDerivAt_iff_spinor_hasDerivAt
    (X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G)))
    {T N B : ℝ → TangentSpace I (1 : G)} {ϕ : ℝ → (Fin 2 → ℂ)} {ϕ' : Fin 2 → ℂ} {s κ τ : ℝ}
    (hϕ : HasDerivAt ϕ ϕ' s)
    (hrep : ∀ᶠ r in nhds s, SpinorRepresentsLieTriad X (ϕ r) (N r) (B r) (T r))
    (hunit : Papers.arxiv_1212_6560.spinorNormSq (ϕ s) = 1) :
    (HasDerivAt T (κ • N s) s ∧
        HasDerivAt N ((-κ) • T s + (τ - lieGroupTorsion (T s) (N s) (B s)) • B s) s ∧
        HasDerivAt B ((-(τ - lieGroupTorsion (T s) (N s) (B s))) • N s) s) ↔
      ϕ' =
        (-(Complex.I * (((τ - lieGroupTorsion (T s) (N s) (B s) : ℝ) : ℂ) / 2))) • ϕ s +
          ((κ : ℂ) / 2) • Papers.arxiv_1212_6560.spinorMate (ϕ s) := by
  rw [hasDerivAt_repr_iff X, hasDerivAt_repr_iff X, hasDerivAt_repr_iff X,
    map_smul, map_add, map_smul, map_smul, map_smul]
  exact Papers.arxiv_1212_6560.frenet_hasDerivAt_iff_spinor_hasDerivAt hϕ
    (hrep.mono fun r hr ↦ spinorRepresentsLieTriad_iff.mp hr) hunit

/-- **Left-trivialized Spinor--Frenet equivalence on a Lie group**: for a spinor curve $\phi$
differentiable at $s$ of unit norm at $s$ representing $(N, B, T)$ near $s$, the left-trivialized
Frenet equations with effective torsion $\tau - \tau_G(T(s), N(s), B(s))$ hold at $s$ if and only
if $\phi'(s) = -\frac{i (\tau - \tau_G)}{2} \phi(s) + \frac{\kappa}{2} \widehat{\phi(s)}$. -/
theorem lie_frenet_iff_spinor_deriv
    (X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G)))
    {T N B : ℝ → TangentSpace I (1 : G)} {ϕ : ℝ → (Fin 2 → ℂ)} {s κ τ : ℝ}
    (hϕ : DifferentiableAt ℝ ϕ s)
    (hrep : ∀ᶠ r in nhds s, SpinorRepresentsLieTriad X (ϕ r) (N r) (B r) (T r))
    (hunit : Papers.arxiv_1212_6560.spinorNormSq (ϕ s) = 1) :
    (deriv T s = κ • N s ∧
        deriv N s = (-κ) • T s + (τ - lieGroupTorsion (T s) (N s) (B s)) • B s ∧
        deriv B s = (-(τ - lieGroupTorsion (T s) (N s) (B s))) • N s) ↔
      deriv ϕ s =
        (-(Complex.I * (((τ - lieGroupTorsion (T s) (N s) (B s) : ℝ) : ℂ) / 2))) • ϕ s +
          ((κ : ℂ) / 2) • Papers.arxiv_1212_6560.spinorMate (ϕ s) := by
  rcases differentiableAt_triad_of_spinorRepresentsLieTriad X hϕ hrep with ⟨hdT, hdN, hdB⟩
  rw [← lie_frenet_hasDerivAt_iff_spinor_hasDerivAt X hϕ.hasDerivAt hrep hunit]
  exact ⟨fun ⟨eT, eN, eB⟩ ↦ ⟨eT ▸ hdT.hasDerivAt, eN ▸ hdN.hasDerivAt, eB ▸ hdB.hasDerivAt⟩,
    fun ⟨hT, hN, hB⟩ ↦ ⟨hT.deriv, hN.deriv, hB.deriv⟩⟩

end SpinorLieTriad

/-! ### 2. Ambient Covariant Equivalence, Arc-Length Spinor Frenet, and Constant $\tau_G$ -/

section ConstantTorsionLeftTrivialized

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]

/-- Constant basis-torsion specialization of `lie_frenet_iff_spinor_deriv` when an
$\mathrm{ad}$-invariant inner product on $T_1 G$ satisfies $\tau_G(X_0, X_1, X_2) = c_0$. -/
theorem lie_frenet_iff_spinor_deriv_of_lieGroupTorsion_eq
    (had : LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
      (innerₗ (TangentSpace I (1 : G))))
    (X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G))) {c₀ : ℝ}
    (hc₀ : lieGroupTorsion (X 0) (X 1) (X 2) = c₀)
    {T N B : ℝ → TangentSpace I (1 : G)} {ϕ : ℝ → (Fin 2 → ℂ)} {s κ τ : ℝ}
    (hϕ : DifferentiableAt ℝ ϕ s)
    (hrep : ∀ᶠ r in nhds s, SpinorRepresentsLieTriad X (ϕ r) (N r) (B r) (T r))
    (hunit : Papers.arxiv_1212_6560.spinorNormSq (ϕ s) = 1) :
    (deriv T s = κ • N s ∧
        deriv N s = (-κ) • T s + (τ - c₀) • B s ∧
        deriv B s = (-(τ - c₀)) • N s) ↔
      deriv ϕ s =
        (-(Complex.I * (((τ - c₀ : ℝ) : ℂ) / 2))) • ϕ s +
          ((κ : ℂ) / 2) • Papers.arxiv_1212_6560.spinorMate (ϕ s) := by
  have hf := ((spinorRepresentsLieTriad_iff.mp hrep.self_of_nhds)
    |>.isRightHandedFrame3_of_spinorNormSq_eq_one hunit).2
  have hτG : lieGroupTorsion (T s) (N s) (B s) = c₀ :=
    (lieGroupTorsion_eq_of_isRightHandedFrame3 had X hf).trans hc₀
  simpa only [hτG] using lie_frenet_iff_spinor_deriv X hϕ hrep hunit

end ConstantTorsionLeftTrivialized

section CovariantAndArcLengthSpinorFrenet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x)]
  (hL : ∀ (x : G) (a b : TangentSpace I (1 : G)),
    inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField b x) = inner ℝ a b)
  (had : LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
    (innerₗ (TangentSpace I (1 : G))))
  (X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G)))

include hL had

/-- **Ambient covariant Spinor--Frenet equivalence along a curve**: for $\alpha$ differentiable at
$s$ with $T(s) = d(L_{\alpha(s)^{-1}}) \alpha'(s)$ and $\phi$ differentiable at $s$ of unit norm at
$s$ representing $(N, B, T)$ near $s$, the Levi-Civita covariant Frenet system along $\alpha$ at $s$
holds if and only if $\phi'(s) = -\frac{i (\tau - \tau_G)}{2} \phi(s) + \frac{\kappa}{2}
\widehat{\phi(s)}$. -/
theorem covariant_frenet_iff_spinor_deriv
    {α : ℝ → G} {T N B : ℝ → TangentSpace I (1 : G)} {ϕ : ℝ → (Fin 2 → ℂ)} {s κ τ : ℝ}
    (hα : MDifferentiableAt 𝓘(ℝ, ℝ) I α s) (hTs : T s = lieCurveVelocity I α s)
    (hϕ : DifferentiableAt ℝ ϕ s)
    (hrep : ∀ᶠ r in nhds s, SpinorRepresentsLieTriad X (ϕ r) (N r) (B r) (T r))
    (hunit : Papers.arxiv_1212_6560.spinorNormSq (ϕ s) = 1) :
    (CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
        (fun r ↦ mulInvariantVectorField (T r) (α r)) s =
          κ • mulInvariantVectorField (N s) (α s) ∧
      CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
        (fun r ↦ mulInvariantVectorField (N r) (α r)) s =
          (-κ) • mulInvariantVectorField (T s) (α s) +
            τ • mulInvariantVectorField (B s) (α s) ∧
      CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
        (fun r ↦ mulInvariantVectorField (B r) (α r)) s =
          (-τ) • mulInvariantVectorField (N s) (α s)) ↔
      deriv ϕ s =
        (-(Complex.I * (((τ - lieGroupTorsion (T s) (N s) (B s) : ℝ) : ℂ) / 2))) • ϕ s +
          ((κ : ℂ) / 2) • Papers.arxiv_1212_6560.spinorMate (ϕ s) := by
  rcases differentiableAt_triad_of_spinorRepresentsLieTriad X hϕ hrep with ⟨hT, hN, hB⟩
  have hon := (hrep.self_of_nhds.orthonormal_and_eq_lieCross hunit).1
  exact (covariant_frenet_iff_lie_frenet hL had (finrank_tangentSpace_one_of_orthonormalBasis X)
    hα hT hN hB hTs hon).trans (lie_frenet_iff_spinor_deriv X hϕ hrep hunit)

/-- Constant basis-torsion specialization of `covariant_frenet_iff_spinor_deriv` when
$\tau_G(X_0, X_1, X_2) = c_0$. -/
theorem covariant_frenet_iff_spinor_deriv_of_lieGroupTorsion_eq {c₀ : ℝ}
    (hc₀ : lieGroupTorsion (X 0) (X 1) (X 2) = c₀)
    {α : ℝ → G} {T N B : ℝ → TangentSpace I (1 : G)} {ϕ : ℝ → (Fin 2 → ℂ)} {s κ τ : ℝ}
    (hα : MDifferentiableAt 𝓘(ℝ, ℝ) I α s) (hTs : T s = lieCurveVelocity I α s)
    (hϕ : DifferentiableAt ℝ ϕ s)
    (hrep : ∀ᶠ r in nhds s, SpinorRepresentsLieTriad X (ϕ r) (N r) (B r) (T r))
    (hunit : Papers.arxiv_1212_6560.spinorNormSq (ϕ s) = 1) :
    (CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
        (fun r ↦ mulInvariantVectorField (T r) (α r)) s =
          κ • mulInvariantVectorField (N s) (α s) ∧
      CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
        (fun r ↦ mulInvariantVectorField (N r) (α r)) s =
          (-κ) • mulInvariantVectorField (T s) (α s) +
            τ • mulInvariantVectorField (B s) (α s) ∧
      CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
        (fun r ↦ mulInvariantVectorField (B r) (α r)) s =
          (-τ) • mulInvariantVectorField (N s) (α s)) ↔
      deriv ϕ s =
        (-(Complex.I * (((τ - c₀ : ℝ) : ℂ) / 2))) • ϕ s +
          ((κ : ℂ) / 2) • Papers.arxiv_1212_6560.spinorMate (ϕ s) := by
  have hf := ((spinorRepresentsLieTriad_iff.mp hrep.self_of_nhds)
    |>.isRightHandedFrame3_of_spinorNormSq_eq_one hunit).2
  have hτG : lieGroupTorsion (T s) (N s) (B s) = c₀ :=
    (lieGroupTorsion_eq_of_isRightHandedFrame3 had X hf).trans hc₀
  simpa only [hτG] using covariant_frenet_iff_spinor_deriv hL had X hα hTs hϕ hrep hunit

/-- **Spinor Frenet equation for a $C^3$ arc-length curve on a three-dimensional Lie group**: if
$\alpha$ is $C^3$ and unit-speed on an open neighborhood $U$ of $s$ with $\kappa(s) > 0$, any
differentiable spinor curve $\phi$ representing $(N, B, T)$ near $s$ satisfies
$\phi'(s) = -\frac{i (\tau(s) - \tau_G(s))}{2} \phi(s) + \frac{\kappa(s)}{2} \widehat{\phi(s)}$. -/
theorem spinor_frenet_of_arcLength_curve
    {α : ℝ → G} {U : Set ℝ} {ϕ : ℝ → (Fin 2 → ℂ)} {s : ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 3 α U) (hU : IsOpen U) (hs : s ∈ U)
    (hunit : ∀ r ∈ U, ‖curveVelocity I α r‖ = 1) (hκ : 0 < lieCurvature I α s)
    (hϕ : DifferentiableAt ℝ ϕ s)
    (hrep : ∀ᶠ r in nhds s,
      SpinorRepresentsLieTriad X (ϕ r) (lieNormal I α r) (lieBinormal X α r) (lieTangent I α r)) :
    deriv ϕ s =
      (-(Complex.I * (((lieTorsion X α s - curveLieGroupTorsion X α s : ℝ) : ℂ) / 2))) • ϕ s +
        ((lieCurvature I α s : ℂ) / 2) • Papers.arxiv_1212_6560.spinorMate (ϕ s) := by
  have hf := isRightHandedFrame3_repr_lieFrenet hL had X (hα.of_le (by norm_num)) hU hs hunit hκ
  have hreps := spinorRepresentsLieTriad_iff.mp hrep.self_of_nhds
  have hnorm : Papers.arxiv_1212_6560.spinorNormSq (ϕ s) = 1 := by
    rw [← Papers.arxiv_1212_6560.norm_spinorVecA,
      ← (Papers.arxiv_1212_6560.spinorRepresentsTriad_iff.mp hreps).1, hf.norm_n]
  rw [curveLieGroupTorsion_def]
  exact (lie_frenet_iff_spinor_deriv X hϕ hrep hnorm).mp
    (by simpa only [curveLieGroupTorsion_def] using lie_frenet_equations hL had X hα hU hs hunit hκ)

/-- Global specialization of `spinor_frenet_of_arcLength_curve` for a $C^3$ unit-speed curve. -/
theorem spinor_frenet_of_arcLength_curve_of_contMDiff
    {α : ℝ → G} {ϕ : ℝ → (Fin 2 → ℂ)} {s : ℝ}
    (hα : ContMDiff 𝓘(ℝ, ℝ) I 3 α) (hunit : ∀ r, ‖curveVelocity I α r‖ = 1)
    (hκ : 0 < lieCurvature I α s) (hϕ : DifferentiableAt ℝ ϕ s)
    (hrep : ∀ᶠ r in nhds s,
      SpinorRepresentsLieTriad X (ϕ r) (lieNormal I α r) (lieBinormal X α r) (lieTangent I α r)) :
    deriv ϕ s =
      (-(Complex.I * (((lieTorsion X α s - curveLieGroupTorsion X α s : ℝ) : ℂ) / 2))) • ϕ s +
        ((lieCurvature I α s : ℂ) / 2) • Papers.arxiv_1212_6560.spinorMate (ϕ s) :=
  spinor_frenet_of_arcLength_curve hL had X hα.contMDiffOn isOpen_univ (mem_univ s)
    (fun r _ ↦ hunit r) hκ hϕ hrep

/-- **Existence of a local $C^1$ unit spinor curve satisfying the spinor Frenet equation** along a
$C^3$ unit-speed curve $\alpha$ on $U$ with $\kappa(s) > 0$. -/
theorem exists_contDiffAt_spinor_frenet_of_arcLength_curve
    {α : ℝ → G} {U : Set ℝ} {s : ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 3 α U) (hU : IsOpen U) (hs : s ∈ U)
    (hunit : ∀ r ∈ U, ‖curveVelocity I α r‖ = 1) (hκ : 0 < lieCurvature I α s) :
    ∃ ϕ : ℝ → (Fin 2 → ℂ), ContDiffAt ℝ 1 ϕ s ∧
      (∀ᶠ r in nhds s,
        SpinorRepresentsLieTriad X (ϕ r) (lieNormal I α r) (lieBinormal X α r)
            (lieTangent I α r) ∧
          Papers.arxiv_1212_6560.spinorNormSq (ϕ r) = 1) ∧
      deriv ϕ s =
        (-(Complex.I * (((lieTorsion X α s - curveLieGroupTorsion X α s : ℝ) : ℂ) / 2))) • ϕ s +
          ((lieCurvature I α s : ℂ) / 2) • Papers.arxiv_1212_6560.spinorMate (ϕ s) := by
  have hα2 : ContMDiffOn 𝓘(ℝ, ℝ) I 2 α U := hα.of_le (by norm_num)
  have hκ_ev : ∀ᶠ r in nhds s, r ∈ U ∧ 0 < lieCurvature I α r :=
    Filter.Eventually.and (hU.mem_nhds hs)
      ((contDiffAt_lieCurvature hL had hα hU hs hκ).continuousAt.eventually (lt_mem_nhds hκ))
  have hframe : ∀ᶠ r in nhds s,
      Orthonormal ℝ ![lieTangent I α r, lieNormal I α r, lieBinormal X α r] ∧
        lieBinormal X α r = lieCross X (lieTangent I α r) (lieNormal I α r) :=
    hκ_ev.mono fun r ⟨hrU, hrκ⟩ ↦
      ⟨orthonormal_lieFrenet hL had X hα2 hU hrU hunit hrκ, lieBinormal_def X α r⟩
  rcases exists_contDiffAt_spinorRepresentsLieTriad X (contDiffAt_lieNormal hL had hα hU hs hκ)
    (contDiffAt_lieBinormal hL had X hα hU hs hκ) hframe with ⟨ϕ, hϕ_cd, hϕ_ev⟩
  exact ⟨ϕ, hϕ_cd, hϕ_ev, spinor_frenet_of_arcLength_curve hL had X hα hU hs hunit hκ
    (hϕ_cd.differentiableAt one_ne_zero) (hϕ_ev.mono fun r hr ↦ hr.1)⟩

/-- Global specialization of `exists_contDiffAt_spinor_frenet_of_arcLength_curve` for a $C^3$
unit-speed curve. -/
theorem exists_contDiffAt_spinor_frenet_of_arcLength_curve_of_contMDiff
    {α : ℝ → G} {s : ℝ}
    (hα : ContMDiff 𝓘(ℝ, ℝ) I 3 α) (hunit : ∀ r, ‖curveVelocity I α r‖ = 1)
    (hκ : 0 < lieCurvature I α s) :
    ∃ ϕ : ℝ → (Fin 2 → ℂ), ContDiffAt ℝ 1 ϕ s ∧
      (∀ᶠ r in nhds s,
        SpinorRepresentsLieTriad X (ϕ r) (lieNormal I α r) (lieBinormal X α r)
            (lieTangent I α r) ∧
          Papers.arxiv_1212_6560.spinorNormSq (ϕ r) = 1) ∧
      deriv ϕ s =
        (-(Complex.I * (((lieTorsion X α s - curveLieGroupTorsion X α s : ℝ) : ℂ) / 2))) • ϕ s +
          ((lieCurvature I α s : ℂ) / 2) • Papers.arxiv_1212_6560.spinorMate (ϕ s) :=
  exists_contDiffAt_spinor_frenet_of_arcLength_curve hL had X hα.contMDiffOn isOpen_univ
    (mem_univ s) (fun r _ ↦ hunit r) hκ

/-- Constant basis-torsion specialization of `spinor_frenet_of_arcLength_curve` when
$\tau_G(X_0, X_1, X_2) = c_0$. -/
theorem spinor_frenet_of_arcLength_curve_of_lieGroupTorsion_eq {c₀ : ℝ}
    (hc₀ : lieGroupTorsion (X 0) (X 1) (X 2) = c₀)
    {α : ℝ → G} {U : Set ℝ} {ϕ : ℝ → (Fin 2 → ℂ)} {s : ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 3 α U) (hU : IsOpen U) (hs : s ∈ U)
    (hunit : ∀ r ∈ U, ‖curveVelocity I α r‖ = 1) (hκ : 0 < lieCurvature I α s)
    (hϕ : DifferentiableAt ℝ ϕ s)
    (hrep : ∀ᶠ r in nhds s,
      SpinorRepresentsLieTriad X (ϕ r) (lieNormal I α r) (lieBinormal X α r) (lieTangent I α r)) :
    deriv ϕ s =
      (-(Complex.I * (((lieTorsion X α s - c₀ : ℝ) : ℂ) / 2))) • ϕ s +
        ((lieCurvature I α s : ℂ) / 2) • Papers.arxiv_1212_6560.spinorMate (ϕ s) := by
  have hτG : curveLieGroupTorsion X α s = c₀ :=
    (curveLieGroupTorsion_eq_basis hL had X (hα.of_le (by norm_num)) hU hs hunit hκ).trans hc₀
  simpa only [hτG] using spinor_frenet_of_arcLength_curve hL had X hα hU hs hunit hκ hϕ hrep

/-- Global `ContMDiff` specialization of
`spinor_frenet_of_arcLength_curve_of_lieGroupTorsion_eq`. -/
theorem spinor_frenet_of_arcLength_curve_of_lieGroupTorsion_eq_of_contMDiff {c₀ : ℝ}
    (hc₀ : lieGroupTorsion (X 0) (X 1) (X 2) = c₀)
    {α : ℝ → G} {ϕ : ℝ → (Fin 2 → ℂ)} {s : ℝ}
    (hα : ContMDiff 𝓘(ℝ, ℝ) I 3 α) (hunit : ∀ r, ‖curveVelocity I α r‖ = 1)
    (hκ : 0 < lieCurvature I α s) (hϕ : DifferentiableAt ℝ ϕ s)
    (hrep : ∀ᶠ r in nhds s,
      SpinorRepresentsLieTriad X (ϕ r) (lieNormal I α r) (lieBinormal X α r) (lieTangent I α r)) :
    deriv ϕ s =
      (-(Complex.I * (((lieTorsion X α s - c₀ : ℝ) : ℂ) / 2))) • ϕ s +
        ((lieCurvature I α s : ℂ) / 2) • Papers.arxiv_1212_6560.spinorMate (ϕ s) :=
  spinor_frenet_of_arcLength_curve_of_lieGroupTorsion_eq hL had X hc₀ hα.contMDiffOn isOpen_univ
    (mem_univ s) (fun r _ ↦ hunit r) hκ hϕ hrep

end CovariantAndArcLengthSpinorFrenet

section BiInvariantMetricWrappers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- Specialization of `covariant_frenet_iff_spinor_deriv` directly to a smooth bi-invariant
Riemannian metric `g` (`TauCeti.IsBiInvariantRiemannianMetric g`). -/
theorem covariant_frenet_iff_spinor_deriv_of_isBiInvariantRiemannianMetric
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x)}
    (hg : TauCeti.IsBiInvariantRiemannianMetric g)
    {α : ℝ → G} {T N B : ℝ → TangentSpace I (1 : G)} {ϕ : ℝ → (Fin 2 → ℂ)} {s κ τ : ℝ}
    (hα : MDifferentiableAt 𝓘(ℝ, ℝ) I α s) (hTs : T s = lieCurveVelocity I α s)
    (hϕ : DifferentiableAt ℝ ϕ s)
    (hunit : Papers.arxiv_1212_6560.spinorNormSq (ϕ s) = 1) :
    let _ : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x) :=
      (Bundle.instIsContMDiffRiemannianBundle g).of_le (by simp)
    ∀ (X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G))),
      (∀ᶠ r in nhds s, SpinorRepresentsLieTriad X (ϕ r) (N r) (B r) (T r)) →
      ((CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
          (fun r ↦ mulInvariantVectorField (T r) (α r)) s =
            κ • mulInvariantVectorField (N s) (α s) ∧
        CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
          (fun r ↦ mulInvariantVectorField (N r) (α r)) s =
            (-κ) • mulInvariantVectorField (T s) (α s) +
              τ • mulInvariantVectorField (B s) (α s) ∧
        CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
          (fun r ↦ mulInvariantVectorField (B r) (α r)) s =
            (-τ) • mulInvariantVectorField (N s) (α s)) ↔
        deriv ϕ s =
          (-(Complex.I * (((τ - lieGroupTorsion (T s) (N s) (B s) : ℝ) : ℂ) / 2))) • ϕ s +
            ((κ : ℂ) / 2) • Papers.arxiv_1212_6560.spinorMate (ϕ s)) := by
  dsimp only
  let _ : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x) :=
    (Bundle.instIsContMDiffRiemannianBundle g).of_le (by simp)
  intro X hrep
  exact covariant_frenet_iff_spinor_deriv
    (inner_mulInvariantVectorField_of_isBiInvariantRiemannianMetric hg)
    (lieInvariant_inner_of_isBiInvariantRiemannianMetric hg) X hα hTs hϕ hrep hunit

/-- Specialization of `spinor_frenet_of_arcLength_curve` directly to a smooth bi-invariant
Riemannian metric `g` (`TauCeti.IsBiInvariantRiemannianMetric g`). -/
theorem spinor_frenet_of_arcLength_curve_of_isBiInvariantRiemannianMetric
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x)}
    (hg : TauCeti.IsBiInvariantRiemannianMetric g)
    {α : ℝ → G} {U : Set ℝ} {ϕ : ℝ → (Fin 2 → ℂ)} {s : ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 3 α U) (hU : IsOpen U) (hs : s ∈ U)
    (hϕ : DifferentiableAt ℝ ϕ s) :
    let _ : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x) :=
      (Bundle.instIsContMDiffRiemannianBundle g).of_le (by simp)
    ∀ (X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G))),
      (∀ r ∈ U, ‖curveVelocity I α r‖ = 1) →
      0 < lieCurvature I α s →
      (∀ᶠ r in nhds s,
        SpinorRepresentsLieTriad X (ϕ r) (lieNormal I α r) (lieBinormal X α r)
          (lieTangent I α r)) →
      deriv ϕ s =
        (-(Complex.I * (((lieTorsion X α s - curveLieGroupTorsion X α s : ℝ) : ℂ) / 2))) • ϕ s +
          ((lieCurvature I α s : ℂ) / 2) • Papers.arxiv_1212_6560.spinorMate (ϕ s) := by
  dsimp only
  let _ : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x) :=
    (Bundle.instIsContMDiffRiemannianBundle g).of_le (by simp)
  intro X hunit hκ hrep
  exact spinor_frenet_of_arcLength_curve
    (inner_mulInvariantVectorField_of_isBiInvariantRiemannianMetric hg)
    (lieInvariant_inner_of_isBiInvariantRiemannianMetric hg) X hα hU hs hunit hκ hϕ hrep

end BiInvariantMetricWrappers

/-! ### 3. Abelian Lie Groups: Vanishing Lie-Group Torsion and Spinor Frenet Equations -/

section AbelianLieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]

section FiniteDimAbelian

variable [FiniteDimensional ℝ E]

/-- On any finite-dimensional commutative smooth Lie group $G$, the Lie-group torsion
$\tau_G(T, N, B)$ vanishes identically. -/
@[simp]
theorem lieGroupTorsion_eq_zero_of_commGroup (T N B : TangentSpace I (1 : G)) :
    lieGroupTorsion T N B = 0 := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsLieAbelian (TangentSpace I (1 : G)) :=
    TauCeti.Lie.isLieAbelian_groupLieAlgebra_of_isMulCommutative (I := I) (G := G)
  exact lieGroupTorsion_eq_zero_of_isLieAbelian T N B

/-- On any finite-dimensional commutative smooth Lie group $G$, every inner product on $T_1 G$ is
infinitesimally $\mathrm{ad}$-invariant. -/
theorem lieInvariant_inner_of_commGroup :
    LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
      (innerₗ (TangentSpace I (1 : G))) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsLieAbelian (TangentSpace I (1 : G)) :=
    TauCeti.Lie.isLieAbelian_groupLieAlgebra_of_isMulCommutative (I := I) (G := G)
  intro X Y Z
  simp [LieModule.IsTrivial.trivial]

end FiniteDimAbelian

/-- **Abelian left-trivialized Spinor--Frenet equivalence**: on a commutative smooth Lie group $G$,
for any differentiable spinor curve $\phi$ of unit norm at $s$ representing $(N, B, T)$ near $s$,
the Frenet system $T' = \kappa N$, $N' = -\kappa T + \tau B$, $B' = -\tau N$ holds at $s$ if and
only if $\phi'(s) = -\frac{i \tau}{2} \phi(s) + \frac{\kappa}{2} \widehat{\phi(s)}$. -/
theorem lie_frenet_iff_spinor_deriv_commGroup
    (X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G)))
    {T N B : ℝ → TangentSpace I (1 : G)} {ϕ : ℝ → (Fin 2 → ℂ)} {s κ τ : ℝ}
    (hϕ : DifferentiableAt ℝ ϕ s)
    (hrep : ∀ᶠ r in nhds s, SpinorRepresentsLieTriad X (ϕ r) (N r) (B r) (T r))
    (hunit : Papers.arxiv_1212_6560.spinorNormSq (ϕ s) = 1) :
    (deriv T s = κ • N s ∧
        deriv N s = (-κ) • T s + τ • B s ∧
        deriv B s = (-τ) • N s) ↔
      deriv ϕ s =
        (-(Complex.I * ((τ : ℂ) / 2))) • ϕ s +
          ((κ : ℂ) / 2) • Papers.arxiv_1212_6560.spinorMate (ϕ s) := by
  let _ : FiniteDimensional ℝ (TangentSpace I (1 : G)) := Module.Finite.of_basis X.toBasis
  let _ : FiniteDimensional ℝ E :=
    ((trivializationAt E (TangentSpace I) (1 : G)).continuousLinearEquivAt ℝ (1 : G)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (1 : G))).toLinearEquiv
      |>.finiteDimensional
  simpa only [lieGroupTorsion_eq_zero_of_commGroup, sub_zero] using
    lie_frenet_iff_spinor_deriv X hϕ hrep hunit

section AbelianBundle

variable [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x)]

/-- On any finite-dimensional commutative smooth Lie group $G$, the curve Lie-group torsion
$\tau_G(s)$ vanishes at every parameter $s$. -/
@[simp]
theorem curveLieGroupTorsion_eq_zero_of_commGroup
    (X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G))) (α : ℝ → G) (s : ℝ) :
    curveLieGroupTorsion X α s = 0 := by
  rw [curveLieGroupTorsion_def, lieGroupTorsion_eq_zero_of_commGroup]

variable (hL : ∀ (x : G) (a b : TangentSpace I (1 : G)),
  inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField b x) = inner ℝ a b)
include hL

/-- **Abelian ambient covariant Spinor--Frenet equivalence**: on a commutative smooth Lie group $G$
with a $C^1$ left-invariant Riemannian metric, the Levi-Civita covariant Frenet equations along
$\alpha$ at $s$ hold if and only if
$\phi'(s) = -\frac{i \tau}{2} \phi(s) + \frac{\kappa}{2} \widehat{\phi(s)}$. -/
theorem covariant_frenet_iff_spinor_deriv_commGroup
    (X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G)))
    {α : ℝ → G} {T N B : ℝ → TangentSpace I (1 : G)} {ϕ : ℝ → (Fin 2 → ℂ)} {s κ τ : ℝ}
    (hα : MDifferentiableAt 𝓘(ℝ, ℝ) I α s) (hTs : T s = lieCurveVelocity I α s)
    (hϕ : DifferentiableAt ℝ ϕ s)
    (hrep : ∀ᶠ r in nhds s, SpinorRepresentsLieTriad X (ϕ r) (N r) (B r) (T r))
    (hunit : Papers.arxiv_1212_6560.spinorNormSq (ϕ s) = 1) :
    (CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
        (fun r ↦ mulInvariantVectorField (T r) (α r)) s =
          κ • mulInvariantVectorField (N s) (α s) ∧
      CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
        (fun r ↦ mulInvariantVectorField (N r) (α r)) s =
          (-κ) • mulInvariantVectorField (T s) (α s) +
            τ • mulInvariantVectorField (B s) (α s) ∧
      CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I G) α
        (fun r ↦ mulInvariantVectorField (B r) (α r)) s =
          (-τ) • mulInvariantVectorField (N s) (α s)) ↔
      deriv ϕ s =
        (-(Complex.I * ((τ : ℂ) / 2))) • ϕ s +
          ((κ : ℂ) / 2) • Papers.arxiv_1212_6560.spinorMate (ϕ s) := by
  simpa only [lieGroupTorsion_eq_zero_of_commGroup, sub_zero] using
    covariant_frenet_iff_spinor_deriv hL lieInvariant_inner_of_commGroup X hα hTs hϕ hrep hunit

/-- **Spinor Frenet equation for a $C^3$ arc-length curve on an abelian Lie group**: on a
three-dimensional commutative smooth Lie group $G$ with a $C^1$ left-invariant Riemannian metric,
any differentiable spinor curve $\phi$ representing $(N, B, T)$ near $s$ along a $C^3$ unit-speed
curve $\alpha$ with $\kappa(s) > 0$ satisfies
$\phi'(s) = -\frac{i \tau(s)}{2} \phi(s) + \frac{\kappa(s)}{2} \widehat{\phi(s)}$. -/
theorem spinor_frenet_of_arcLength_curve_commGroup
    (X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G)))
    {α : ℝ → G} {U : Set ℝ} {ϕ : ℝ → (Fin 2 → ℂ)} {s : ℝ}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) I 3 α U) (hU : IsOpen U) (hs : s ∈ U)
    (hunit : ∀ r ∈ U, ‖curveVelocity I α r‖ = 1) (hκ : 0 < lieCurvature I α s)
    (hϕ : DifferentiableAt ℝ ϕ s)
    (hrep : ∀ᶠ r in nhds s,
      SpinorRepresentsLieTriad X (ϕ r) (lieNormal I α r) (lieBinormal X α r) (lieTangent I α r)) :
    deriv ϕ s =
      (-(Complex.I * ((lieTorsion X α s : ℂ) / 2))) • ϕ s +
        ((lieCurvature I α s : ℂ) / 2) • Papers.arxiv_1212_6560.spinorMate (ϕ s) := by
  simpa only [curveLieGroupTorsion_eq_zero_of_commGroup, sub_zero] using
    spinor_frenet_of_arcLength_curve hL lieInvariant_inner_of_commGroup X hα hU hs hunit hκ hϕ hrep

/-- Global `ContMDiff` specialization of `spinor_frenet_of_arcLength_curve_commGroup`. -/
theorem spinor_frenet_of_arcLength_curve_commGroup_of_contMDiff
    (X : OrthonormalBasis (Fin 3) ℝ (TangentSpace I (1 : G)))
    {α : ℝ → G} {ϕ : ℝ → (Fin 2 → ℂ)} {s : ℝ}
    (hα : ContMDiff 𝓘(ℝ, ℝ) I 3 α) (hunit : ∀ r, ‖curveVelocity I α r‖ = 1)
    (hκ : 0 < lieCurvature I α s) (hϕ : DifferentiableAt ℝ ϕ s)
    (hrep : ∀ᶠ r in nhds s,
      SpinorRepresentsLieTriad X (ϕ r) (lieNormal I α r) (lieBinormal X α r) (lieTangent I α r)) :
    deriv ϕ s =
      (-(Complex.I * ((lieTorsion X α s : ℂ) / 2))) • ϕ s +
        ((lieCurvature I α s : ℂ) / 2) • Papers.arxiv_1212_6560.spinorMate (ϕ s) :=
  spinor_frenet_of_arcLength_curve_commGroup hL X hα.contMDiffOn isOpen_univ (mem_univ s)
    (fun r _ ↦ hunit r) hκ hϕ hrep

end AbelianBundle

end AbelianLieGroup

/-! ### 4. Concrete Circular-Helix Witness and Unsigned Spinor Counterexample on $\mathbb{R}^3$ -/

section EuclideanHelix

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "I₃" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
local notation "G₃" => Multiplicative (EuclideanSpace ℝ (Fin 3))

/-- Canonical linear identification
$T_1(\mathrm{Multiplicative}\;\mathbb{R}^3) \simeq_L \mathbb{R}^3$. -/
def euclidean3Cast : TangentSpace I₃ (1 : G₃) ≃L[ℝ] ℝ³ :=
  tangentSpaceCastModel I₃ (1 : G₃)

/-- Standard Euclidean inner product transported to $T_1(\mathrm{Multiplicative}\;\mathbb{R}^3)$. -/
def euclidean3Bilin : TangentSpace I₃ (1 : G₃) →L[ℝ] TangentSpace I₃ (1 : G₃) →L[ℝ] ℝ :=
  (LinearMap.compl₁₂ (innerSL ℝ).toBilinForm
    euclidean3Cast.toLinearMap euclidean3Cast.toLinearMap).toContinuousBilinearMap

private lemma euclidean3Bilin_apply (u v : TangentSpace I₃ (1 : G₃)) :
    euclidean3Bilin u v = inner ℝ (euclidean3Cast u) (euclidean3Cast v) := rfl

/-- Symmetry of `euclidean3Bilin`. -/
theorem euclidean3Bilin_symm (u v : TangentSpace I₃ (1 : G₃)) :
    euclidean3Bilin u v = euclidean3Bilin v u :=
  real_inner_comm (euclidean3Cast v) (euclidean3Cast u)

/-- Positive definiteness of `euclidean3Bilin`. -/
theorem euclidean3Bilin_pos (u : TangentSpace I₃ (1 : G₃)) (hu : u ≠ 0) :
    0 < euclidean3Bilin u u :=
  real_inner_self_pos.mpr (euclidean3Cast.map_ne_zero_iff.mpr hu)

/-- The standard Euclidean smooth bi-invariant Riemannian metric on
`Multiplicative (EuclideanSpace ℝ (Fin 3))`. -/
def euclidean3BiInvariantMetric :
    ContMDiffRiemannianMetric I₃ ∞ ℝ³ (fun x : G₃ ↦ TangentSpace I₃ x) :=
  TauCeti.leftInvariantMetric (I := I₃) (G := G₃) (m := ∞) (n := ∞) (by simp)
    euclidean3Bilin euclidean3Bilin_symm euclidean3Bilin_pos

private lemma adjoint_eq_id_euclidean3 (a : G₃) (u : GroupLieAlgebra I₃ G₃) :
    TauCeti.Lie.adjointContinuousLinearMap (I := I₃) a u = u := by
  rw [TauCeti.Lie.adjointContinuousLinearMap_apply]
  have hfun : (TauCeti.Lie.conjDiffeomorph (I := I₃) (n := 1) a : G₃ → G₃) = id :=
    funext fun y ↦ by
      rw [TauCeti.Lie.conjDiffeomorph_apply, mul_comm a y, mul_inv_cancel_right]; rfl
  have hcong : mfderiv I₃ I₃ (TauCeti.Lie.conjDiffeomorph (I := I₃) (n := 1) a) 1 =
      mfderiv I₃ I₃ id 1 := by rw [hfun]
  exact congrArg (fun L ↦ L u) (hcong.trans mfderiv_id)

/-- `euclidean3BiInvariantMetric` is a smooth bi-invariant Riemannian metric on
`Multiplicative (EuclideanSpace ℝ (Fin 3))`. -/
theorem isBiInvariantRiemannianMetric_euclidean3BiInvariantMetric :
    TauCeti.IsBiInvariantRiemannianMetric euclidean3BiInvariantMetric :=
  (TauCeti.isBiInvariantRiemannianMetric_leftInvariantMetric_iff euclidean3Bilin
    euclidean3Bilin_symm euclidean3Bilin_pos).mpr fun a u v ↦ by
    rw [adjoint_eq_id_euclidean3, adjoint_eq_id_euclidean3]

/-- Riemannian bundle structure on `Multiplicative (EuclideanSpace ℝ (Fin 3))` induced by
`euclidean3BiInvariantMetric`. -/
@[instance_reducible]
def euclidean3RiemannianBundle : RiemannianBundle (fun x : G₃ ↦ TangentSpace I₃ x) :=
  ⟨euclidean3BiInvariantMetric.toRiemannianMetric⟩

attribute [local instance] euclidean3RiemannianBundle

/-- Smooth ($C^1$) Riemannian bundle witness for `euclidean3RiemannianBundle`. -/
theorem euclidean3IsContMDiffRiemannianBundle :
    IsContMDiffRiemannianBundle I₃ 1 ℝ³ (fun x : G₃ ↦ TangentSpace I₃ x) :=
  (Bundle.instIsContMDiffRiemannianBundle euclidean3BiInvariantMetric).of_le (by simp)

attribute [local instance] euclidean3IsContMDiffRiemannianBundle

private lemma inner_one_euclidean3 (u v : TangentSpace I₃ (1 : G₃)) :
    inner ℝ u v = inner ℝ (euclidean3Cast u) (euclidean3Cast v) := by
  change euclidean3BiInvariantMetric.inner 1 u v = _
  simpa only [euclidean3BiInvariantMetric, euclidean3Bilin_apply] using
    DFunLike.congr_fun
      (DFunLike.congr_fun
        (TauCeti.leftInvariantMetric_inner_one (by simp) euclidean3Bilin euclidean3Bilin_symm
          euclidean3Bilin_pos) u) v

private lemma norm_one_euclidean3 (u : TangentSpace I₃ (1 : G₃)) :
    ‖euclidean3Cast u‖ = ‖u‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_one_euclidean3]

private def euclidean3Iso : TangentSpace I₃ (1 : G₃) ≃ₗᵢ[ℝ] ℝ³ :=
  { euclidean3Cast.toLinearEquiv with norm_map' := norm_one_euclidean3 }

/-- Canonical standard orthonormal basis of $T_1(\mathrm{Multiplicative}\;\mathbb{R}^3)$ under
`euclidean3RiemannianBundle`. -/
def euclidean3Basis : OrthonormalBasis (Fin 3) ℝ (TangentSpace I₃ (1 : G₃)) :=
  OrthonormalBasis.ofRepr euclidean3Iso

private lemma euclidean3Basis_repr_apply (u : TangentSpace I₃ (1 : G₃)) :
    euclidean3Basis.repr u = euclidean3Cast u := rfl

private lemma euclidean3Basis_repr_symm_apply (v : ℝ³) :
    euclidean3Basis.repr.symm v = euclidean3Cast.symm v := rfl

private lemma hL_euclidean3 (x : G₃) (a b : TangentSpace I₃ (1 : G₃)) :
    inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField b x) = inner ℝ a b :=
  inner_mulInvariantVectorField_of_isBiInvariantRiemannianMetric
    isBiInvariantRiemannianMetric_euclidean3BiInvariantMetric x a b

private lemma inner_toLp3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    inner ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) (toLp 2 ![b₀, b₁, b₂]) =
      a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ofLp_toLp,
    ofLp_toLp, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]

private lemma norm_sq_toLp3 (a₀ a₁ a₂ : ℝ) :
    ‖(toLp 2 ![a₀, a₁, a₂] : ℝ³)‖ ^ 2 = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp3]; ring

private lemma hasDerivAt_toLp3 {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ s : ℝ}
    (h₀ : HasDerivAt f₀ a₀ s) (h₁ : HasDerivAt f₁ a₁ s) (h₂ : HasDerivAt f₂ a₂ s) :
    HasDerivAt (fun r ↦ (toLp 2 ![f₀ r, f₁ r, f₂ r] : ℝ³)) (toLp 2 ![a₀, a₁, a₂]) s := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

private lemma smul_toLp3 (c a₀ a₁ a₂ : ℝ) :
    c • (toLp 2 ![a₀, a₁, a₂] : ℝ³) = toLp 2 ![c * a₀, c * a₁, c * a₂] := by
  ext i; fin_cases i
  · simp [Fin.zero_eta]
  · simp [Fin.mk_one]
  · simp [Fin.reduceFinMk]

private lemma lieTangent_ofAdd {γ : ℝ → ℝ³} {γ' : ℝ³} {s : ℝ} (hγ : HasDerivAt γ γ' s) :
    lieTangent I₃ (fun r ↦ Multiplicative.ofAdd (γ r)) s = euclidean3Cast.symm γ' := by
  have hofAdd_md : ∀ v : ℝ³, MDifferentiableAt I₃ I₃ Multiplicative.ofAdd v :=
    fun _ ↦ mdifferentiableAt_id
  let v₀ : TangentSpace I₃ (γ s) := (tangentSpaceCastModel I₃ (γ s)).symm γ'
  have hvel : curveVelocity I₃ (Multiplicative.ofAdd ∘ γ) s =
      mfderiv I₃ I₃ Multiplicative.ofAdd (γ s) v₀ :=
    (hofAdd_md (γ s)).curveVelocity_comp_mfderiv hγ
  let αs : G₃ := Multiplicative.ofAdd (γ s)
  have hmul_md : MDifferentiableAt I₃ I₃ (αs⁻¹ * ·) αs :=
    (contMDiff_mul_left (I := I₃) (G := G₃)).mdifferentiable one_ne_zero αs
  have hcomp_eq : lieTangent I₃ (fun r ↦ Multiplicative.ofAdd (γ r)) s =
      mfderiv I₃ I₃ ((αs⁻¹ * ·) ∘ Multiplicative.ofAdd) (γ s) v₀ := by
    rw [lieTangent_def, lieCurveVelocity_def, leftTrivialize_def]
    change mfderiv I₃ I₃ (αs⁻¹ * ·) αs (curveVelocity I₃ (Multiplicative.ofAdd ∘ γ) s) = _
    rw [hvel, ← ContinuousLinearMap.comp_apply, ← mfderiv_comp (γ s) hmul_md (hofAdd_md (γ s))]
  apply euclidean3Cast.injective
  rw [euclidean3Cast.apply_symm_apply, hcomp_eq]
  have hg_md : MDifferentiableAt I₃ I₃ ((αs⁻¹ * ·) ∘ Multiplicative.ofAdd) (γ s) :=
    hmul_md.comp (γ s) (hofAdd_md (γ s))
  have hcast := hg_md.tangentSpaceCastModel_mfderiv_apply v₀
  have hcast_eq : euclidean3Cast (mfderiv I₃ I₃ ((αs⁻¹ * ·) ∘ Multiplicative.ofAdd) (γ s) v₀) =
      tangentSpaceCastModel I₃ (((αs⁻¹ * ·) ∘ Multiplicative.ofAdd) (γ s))
        (mfderiv I₃ I₃ ((αs⁻¹ * ·) ∘ Multiplicative.ofAdd) (γ s) v₀) := rfl
  have hwritten : writtenInExtChartAt I₃ I₃ (γ s) ((αs⁻¹ * ·) ∘ Multiplicative.ofAdd) =
      fun v : ℝ³ ↦ -γ s + v := rfl
  have hv₀ : tangentSpaceCastModel I₃ (γ s) v₀ = γ' :=
    (tangentSpaceCastModel I₃ (γ s)).apply_symm_apply γ'
  have hfderiv : fderiv ℝ (fun v : ℝ³ ↦ -γ s + v) (γ s) γ' = γ' := by
    simpa using DFunLike.congr_fun ((hasFDerivAt_id (γ s)).const_add (-γ s)).fderiv γ'
  rw [hcast_eq, hcast, hv₀, hwritten]
  exact hfderiv

/-- Smooth unit-speed circular helix
$\alpha(s) = \mathrm{ofAdd}(\frac{3}{5}\cos s, \frac{3}{5}\sin s, \frac{4}{5} s)$ in
`Multiplicative (EuclideanSpace ℝ (Fin 3))`. -/
def euclideanHelix (s : ℝ) : G₃ :=
  Multiplicative.ofAdd
    (toLp 2 ![(3 / 5 : ℝ) * Real.cos s, (3 / 5 : ℝ) * Real.sin s, (4 / 5 : ℝ) * s])

/-- Definitional unfolding of `Papers.«arxiv-1212.6560».euclideanHelix`. -/
theorem euclideanHelix_def (s : ℝ) :
    euclideanHelix s =
      Multiplicative.ofAdd
        (toLp 2 ![(3 / 5 : ℝ) * Real.cos s, (3 / 5 : ℝ) * Real.sin s, (4 / 5 : ℝ) * s]) := by rfl

/-- `euclideanHelix` is $C^\infty$ on all of $\mathbb{R}$. -/
theorem contMDiff_euclideanHelix : ContMDiff 𝓘(ℝ, ℝ) I₃ ∞ euclideanHelix := by
  have hvec : ContDiff ℝ ∞
      (fun s : ℝ ↦ (toLp 2 ![(3 / 5 : ℝ) * Real.cos s, (3 / 5 : ℝ) * Real.sin s,
        (4 / 5 : ℝ) * s] : ℝ³)) := by
    refine contDiff_euclidean.mpr fun i ↦ ?_
    fin_cases i
    · exact contDiff_const.mul Real.contDiff_cos
    · exact contDiff_const.mul Real.contDiff_sin
    · exact contDiff_const.mul contDiff_id
  exact (contMDiff_id : ContMDiff I₃ I₃ ∞ Multiplicative.ofAdd).comp
    (contMDiff_iff_contDiff.mpr hvec)

private lemma lieTangent_euclideanHelix (s : ℝ) :
    lieTangent I₃ euclideanHelix s =
      euclidean3Cast.symm
        (toLp 2 ![-(3 / 5 : ℝ) * Real.sin s, (3 / 5 : ℝ) * Real.cos s, 4 / 5]) :=
  lieTangent_ofAdd (hasDerivAt_toLp3
    (((Real.hasDerivAt_cos s).const_mul (3 / 5 : ℝ)).congr_deriv (by ring))
    (((Real.hasDerivAt_sin s).const_mul (3 / 5 : ℝ)).congr_deriv (by ring))
    (((hasDerivAt_id s).const_mul (4 / 5 : ℝ)).congr_deriv (by ring)))

private lemma deriv_lieTangent_euclideanHelix (s : ℝ) :
    deriv (lieTangent I₃ euclideanHelix) s =
      euclidean3Cast.symm
        (toLp 2 ![-(3 / 5 : ℝ) * Real.cos s, -(3 / 5 : ℝ) * Real.sin s, 0]) := by
  rw [funext lieTangent_euclideanHelix]
  have hvec : HasDerivAt
      (fun r ↦ (toLp 2 ![-(3 / 5 : ℝ) * Real.sin r, (3 / 5 : ℝ) * Real.cos r, 4 / 5] : ℝ³))
      (toLp 2 ![-(3 / 5 : ℝ) * Real.cos s, -(3 / 5 : ℝ) * Real.sin s, 0]) s :=
    hasDerivAt_toLp3
      (((Real.hasDerivAt_sin s).const_mul (-(3 / 5 : ℝ))).congr_deriv (by ring))
      (((Real.hasDerivAt_cos s).const_mul (3 / 5 : ℝ)).congr_deriv (by ring))
      (hasDerivAt_const s (4 / 5 : ℝ))
  exact HasDerivAt.deriv
    (euclidean3Cast.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hvec)

/-- `euclideanHelix` has unit speed: $\|\alpha'(s)\| = 1$ for all $s \in \mathbb{R}$. -/
theorem norm_curveVelocity_euclideanHelix (s : ℝ) :
    ‖curveVelocity I₃ euclideanHelix s‖ = 1 := by
  rw [← norm_lieCurveVelocity hL_euclidean3, ← lieTangent_def, lieTangent_euclideanHelix,
    ← norm_one_euclidean3, euclidean3Cast.apply_symm_apply]
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, norm_sq_toLp3]
  linear_combination (9 / 25 : ℝ) * Real.sin_sq_add_cos_sq s

/-- The Riemannian geodesic curvature of `euclideanHelix` is $\kappa(s) = 3 / 5$ at every $s$. -/
theorem lieCurvature_euclideanHelix (s : ℝ) :
    lieCurvature I₃ euclideanHelix s = 3 / 5 := by
  rw [lieCurvature_eq_norm_deriv_lieTangent_of_contMDiff hL_euclidean3
      lieInvariant_inner_of_commGroup (contMDiff_euclideanHelix.of_le (by simp)),
    deriv_lieTangent_euclideanHelix, ← norm_one_euclidean3, euclidean3Cast.apply_symm_apply]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_toLp3]
  linear_combination (9 / 25 : ℝ) * Real.sin_sq_add_cos_sq s

/-- Strict positivity $\kappa(s) > 0$ of the curvature of `euclideanHelix` for all $s$. -/
theorem lieCurvature_euclideanHelix_pos (s : ℝ) :
    0 < lieCurvature I₃ euclideanHelix s := by
  rw [lieCurvature_euclideanHelix]; norm_num

/-- The Lie-group torsion $\tau_G(s)$ along `euclideanHelix` vanishes identically. -/
theorem curveLieGroupTorsion_euclideanHelix (s : ℝ) :
    curveLieGroupTorsion euclidean3Basis euclideanHelix s = 0 :=
  curveLieGroupTorsion_eq_zero_of_commGroup euclidean3Basis euclideanHelix s

private lemma lieNormal_euclideanHelix (s : ℝ) :
    lieNormal I₃ euclideanHelix s =
      euclidean3Cast.symm (toLp 2 ![-Real.cos s, -Real.sin s, 0]) := by
  rw [lieNormal_eq_inv_smul_deriv_lieTangent_of_contMDiff hL_euclidean3
      lieInvariant_inner_of_commGroup (contMDiff_euclideanHelix.of_le (by simp)),
    lieCurvature_euclideanHelix, deriv_lieTangent_euclideanHelix, ← map_smul, smul_toLp3]
  congr 2; ext i; fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]; ring
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring

private lemma lieBinormal_euclideanHelix (s : ℝ) :
    lieBinormal euclidean3Basis euclideanHelix s =
      euclidean3Cast.symm
        (toLp 2 ![(4 / 5 : ℝ) * Real.sin s, -(4 / 5 : ℝ) * Real.cos s, 3 / 5]) := by
  rw [lieBinormal_def, lieCross_def, euclidean3Basis_repr_apply, euclidean3Basis_repr_apply,
    euclidean3Basis_repr_symm_apply, lieTangent_euclideanHelix, lieNormal_euclideanHelix,
    euclidean3Cast.apply_symm_apply, euclidean3Cast.apply_symm_apply]
  congr 1; ext i; fin_cases i
  · simp only [Fin.zero_eta, InnerProductGeometry.cross3_apply_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]; ring
  · simp only [Fin.mk_one, InnerProductGeometry.cross3_apply_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]; ring
  · simp only [Fin.reduceFinMk, InnerProductGeometry.cross3_apply_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    linear_combination (3 / 5 : ℝ) * Real.sin_sq_add_cos_sq s

private lemma deriv_lieBinormal_euclideanHelix (s : ℝ) :
    deriv (lieBinormal euclidean3Basis euclideanHelix) s =
      (-(4 / 5 : ℝ)) • lieNormal I₃ euclideanHelix s := by
  rw [funext lieBinormal_euclideanHelix, lieNormal_euclideanHelix, ← map_smul, smul_toLp3]
  have hvec : HasDerivAt
      (fun r ↦ (toLp 2 ![(4 / 5 : ℝ) * Real.sin r, -(4 / 5 : ℝ) * Real.cos r, 3 / 5] : ℝ³))
      (toLp 2 ![(4 / 5 : ℝ) * Real.cos s, (4 / 5 : ℝ) * Real.sin s, 0]) s :=
    hasDerivAt_toLp3
      (((Real.hasDerivAt_sin s).const_mul (4 / 5 : ℝ)).congr_deriv (by ring))
      (((Real.hasDerivAt_cos s).const_mul (-(4 / 5 : ℝ))).congr_deriv (by ring))
      (hasDerivAt_const s (3 / 5 : ℝ))
  have hd : deriv (fun r ↦ euclidean3Cast.symm
      (toLp 2 ![(4 / 5 : ℝ) * Real.sin r, -(4 / 5 : ℝ) * Real.cos r, 3 / 5])) s =
      euclidean3Cast.symm (toLp 2 ![(4 / 5 : ℝ) * Real.cos s, (4 / 5 : ℝ) * Real.sin s, 0]) :=
    HasDerivAt.deriv (euclidean3Cast.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hvec)
  rw [hd]
  congr 2; ext i; fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]; ring
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring

/-- The Riemannian torsion of `euclideanHelix` is $\tau(s) = 4 / 5$ at every $s \in \mathbb{R}$. -/
theorem lieTorsion_euclideanHelix (s : ℝ) :
    lieTorsion euclidean3Basis euclideanHelix s = 4 / 5 := by
  have hdB := (lie_frenet_equations_of_contMDiff hL_euclidean3 lieInvariant_inner_of_commGroup
    euclidean3Basis (contMDiff_euclideanHelix.of_le (by simp))
    norm_curveVelocity_euclideanHelix (lieCurvature_euclideanHelix_pos s)).2.2
  rw [deriv_lieBinormal_euclideanHelix, curveLieGroupTorsion_euclideanHelix, sub_zero] at hdB
  have hN_ne : lieNormal I₃ euclideanHelix s ≠ 0 := by
    intro h0
    have hf := isRightHandedFrame3_repr_lieFrenet_of_contMDiff hL_euclidean3
      lieInvariant_inner_of_commGroup euclidean3Basis (contMDiff_euclideanHelix.of_le (by simp))
      norm_curveVelocity_euclideanHelix (lieCurvature_euclideanHelix_pos s)
    have hn := hf.norm_n
    rw [h0, map_zero, norm_zero] at hn; norm_num at hn
  exact neg_injective (smul_left_injective ℝ hN_ne hdB.symm)

/-- Explicit global $C^\infty$ unit two-component spinor curve
$\phi(s) = (-\frac{3 i}{\sqrt{10}} e^{-i s / 2}, \frac{1}{\sqrt{10}} e^{i s / 2})^\top$
representing $(N(s), B(s), T(s))$ along `euclideanHelix` at every $s \in \mathbb{R}$. -/
def euclideanHelixSpinor (s : ℝ) : Fin 2 → ℂ :=
  ![-((3 : ℂ) / (Real.sqrt 10 : ℂ)) * Complex.I * Complex.exp (-Complex.I * ((s : ℂ) / 2)),
    ((1 : ℂ) / (Real.sqrt 10 : ℂ)) * Complex.exp (Complex.I * ((s : ℂ) / 2))]

/-- Definitional unfolding of `Papers.«arxiv-1212.6560».euclideanHelixSpinor`. -/
theorem euclideanHelixSpinor_def (s : ℝ) :
    euclideanHelixSpinor s =
      ![-((3 : ℂ) / (Real.sqrt 10 : ℂ)) * Complex.I * Complex.exp (-Complex.I * ((s : ℂ) / 2)),
        ((1 : ℂ) / (Real.sqrt 10 : ℂ)) * Complex.exp (Complex.I * ((s : ℂ) / 2))] := by rfl

/-- `euclideanHelixSpinor` is $C^\infty$ on all of $\mathbb{R}$. -/
theorem contDiff_euclideanHelixSpinor : ContDiff ℝ ∞ euclideanHelixSpinor := by
  rw [contDiff_pi]
  intro i
  have hcast : ContDiff ℝ ∞ (fun s : ℝ ↦ (s : ℂ)) := Complex.ofRealCLM.contDiff
  fin_cases i
  · change ContDiff ℝ ∞
      (fun s : ℝ ↦ -((3 : ℂ) / (Real.sqrt 10 : ℂ)) * Complex.I *
        Complex.exp (-Complex.I * ((s : ℂ) / 2)))
    exact contDiff_const.mul
      ((Complex.contDiff_exp (𝕜 := ℝ)).comp (contDiff_const.mul (hcast.div_const 2)))
  · change ContDiff ℝ ∞
      (fun s : ℝ ↦ ((1 : ℂ) / (Real.sqrt 10 : ℂ)) * Complex.exp (Complex.I * ((s : ℂ) / 2)))
    exact contDiff_const.mul
      ((Complex.contDiff_exp (𝕜 := ℝ)).comp (contDiff_const.mul (hcast.div_const 2)))

/-- At every parameter $s \in \mathbb{R}$, `euclideanHelixSpinor s` has unit Hermitian norm and
represents the Frenet triad $(N(s), B(s), T(s))$ of `euclideanHelix`. -/
theorem spinorRepresentsLieTriad_euclideanHelixSpinor (s : ℝ) :
    SpinorRepresentsLieTriad euclidean3Basis (euclideanHelixSpinor s)
        (lieNormal I₃ euclideanHelix s) (lieBinormal euclidean3Basis euclideanHelix s)
        (lieTangent I₃ euclideanHelix s) ∧
      Papers.arxiv_1212_6560.spinorNormSq (euclideanHelixSpinor s) = 1 := by
  have hf := isRightHandedFrame3_repr_lieFrenet_of_contMDiff hL_euclidean3
    lieInvariant_inner_of_commGroup euclidean3Basis (contMDiff_euclideanHelix.of_le (by simp))
    norm_curveVelocity_euclideanHelix (lieCurvature_euclideanHelix_pos s)
  refine spinorRepresentsTriad_and_normSq_eq_one_of_pairing hf ?_
  rw [euclidean3Basis_repr_apply, euclidean3Basis_repr_apply, lieNormal_euclideanHelix,
    lieBinormal_euclideanHelix, euclidean3Cast.apply_symm_apply, euclidean3Cast.apply_symm_apply]
  have hsq10 : ((Real.sqrt 10 : ℝ) : ℂ) ^ 2 = 10 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  have hs10_ne : ((Real.sqrt 10 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hexp_pos : Complex.exp (Complex.I * ((s : ℂ) / 2)) ^ 2 =
      (Real.cos s : ℂ) + Complex.I * (Real.sin s : ℂ) := by
    rw [sq, ← Complex.exp_add, show Complex.I * ((s : ℂ) / 2) + Complex.I * ((s : ℂ) / 2) =
      (s : ℂ) * Complex.I by ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hexp_neg : Complex.exp (-Complex.I * ((s : ℂ) / 2)) ^ 2 =
      (Real.cos s : ℂ) - Complex.I * (Real.sin s : ℂ) := by
    rw [sq, ← Complex.exp_add, show -Complex.I * ((s : ℂ) / 2) + -Complex.I * ((s : ℂ) / 2) =
      ((-s : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hexp_mul : Complex.exp (-Complex.I * ((s : ℂ) / 2)) *
      Complex.exp (Complex.I * ((s : ℂ) / 2)) = 1 := by
    rw [← Complex.exp_add, show -Complex.I * ((s : ℂ) / 2) + Complex.I * ((s : ℂ) / 2) = 0 by ring,
      Complex.exp_zero]
  have hu2 : (euclideanHelixSpinor s 0) ^ 2 =
      -(9 / 10 : ℂ) * ((Real.cos s : ℂ) - Complex.I * (Real.sin s : ℂ)) := by
    dsimp only [euclideanHelixSpinor, Matrix.cons_val_zero]
    rw [mul_pow, mul_pow, hexp_neg, Complex.I_sq]
    field_simp [hs10_ne]; rw [hsq10]; ring
  have hv2 : (euclideanHelixSpinor s 1) ^ 2 =
      (1 / 10 : ℂ) * ((Real.cos s : ℂ) + Complex.I * (Real.sin s : ℂ)) := by
    dsimp only [euclideanHelixSpinor, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mul_pow, hexp_pos]
    field_simp [hs10_ne]; rw [hsq10]; ring
  have huv : euclideanHelixSpinor s 0 * euclideanHelixSpinor s 1 = -(3 / 10 : ℂ) * Complex.I := by
    dsimp only [euclideanHelixSpinor, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hrearr : -((3 : ℂ) / (Real.sqrt 10 : ℂ)) * Complex.I *
        Complex.exp (-Complex.I * ((s : ℂ) / 2)) *
        (((1 : ℂ) / (Real.sqrt 10 : ℂ)) * Complex.exp (Complex.I * ((s : ℂ) / 2))) =
        (-((3 : ℂ) / (Real.sqrt 10 : ℂ)) * ((1 : ℂ) / (Real.sqrt 10 : ℂ)) * Complex.I) *
        (Complex.exp (-Complex.I * ((s : ℂ) / 2)) *
          Complex.exp (Complex.I * ((s : ℂ) / 2))) := by ring
    rw [hrearr, hexp_mul, mul_one]
    field_simp [hs10_ne]; rw [hsq10]
  ext k; fin_cases k
  · simp only [Fin.zero_eta, Papers.arxiv_1212_6560.spinorSigmaPairing_apply_zero,
      Papers.arxiv_1212_6560.complexify3_apply, Matrix.cons_val_zero]
    rw [← sq, ← sq, hu2, hv2]; push_cast; ring
  · simp only [Fin.mk_one, Papers.arxiv_1212_6560.spinorSigmaPairing_apply_one,
      Papers.arxiv_1212_6560.complexify3_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← sq, ← sq, hu2, hv2]; push_cast
    linear_combination Complex.sin s * Complex.I_sq
  · simp only [Fin.reduceFinMk, Papers.arxiv_1212_6560.spinorSigmaPairing_apply_two,
      Papers.arxiv_1212_6560.complexify3_apply, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [mul_comm (euclideanHelixSpinor s 1) (euclideanHelixSpinor s 0), huv]; push_cast; ring

/-- `euclideanHelixSpinor` satisfies the spinor Frenet differential equation of `euclideanHelix`
at every $s \in \mathbb{R}$, with curvature $\kappa = 3 / 5$ and torsion $\tau = 4 / 5$. -/
theorem deriv_euclideanHelixSpinor (s : ℝ) :
    deriv euclideanHelixSpinor s =
      (-(Complex.I * ((4 / 5 : ℂ) / 2))) • euclideanHelixSpinor s +
        ((3 / 5 : ℂ) / 2) • Papers.arxiv_1212_6560.spinorMate (euclideanHelixSpinor s) := by
  have hode := spinor_frenet_of_arcLength_curve_commGroup_of_contMDiff hL_euclidean3
    euclidean3Basis (contMDiff_euclideanHelix.of_le (by simp)) norm_curveVelocity_euclideanHelix
    (lieCurvature_euclideanHelix_pos s)
    (contDiff_euclideanHelixSpinor.contDiffAt.differentiableAt (by simp))
    (Eventually.of_forall fun r ↦ (spinorRepresentsLieTriad_euclideanHelixSpinor r).1)
  rw [lieTorsion_euclideanHelix, lieCurvature_euclideanHelix] at hode
  simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using hode

/-- **Global non-vacuity witness on `Multiplicative (EuclideanSpace ℝ (Fin 3))`**: along the smooth
unit-speed circular helix `euclideanHelix`, there exists a global $C^\infty$ unit spinor curve
representing $(N, B, T)$ and satisfying the spinor Frenet equation at every $s \in \mathbb{R}$. -/
theorem exists_contDiff_spinor_frenet_euclideanHelix :
    ∃ ϕ : ℝ → (Fin 2 → ℂ), ContDiff ℝ ∞ ϕ ∧
      (∀ s, SpinorRepresentsLieTriad euclidean3Basis (ϕ s)
        (lieNormal I₃ euclideanHelix s) (lieBinormal euclidean3Basis euclideanHelix s)
        (lieTangent I₃ euclideanHelix s) ∧
        Papers.arxiv_1212_6560.spinorNormSq (ϕ s) = 1) ∧
      ∀ s, deriv ϕ s =
        (-(Complex.I * (((lieTorsion euclidean3Basis euclideanHelix s -
          curveLieGroupTorsion euclidean3Basis euclideanHelix s : ℝ) : ℂ) / 2))) • ϕ s +
          ((lieCurvature I₃ euclideanHelix s : ℂ) / 2) • Papers.arxiv_1212_6560.spinorMate (ϕ s)
          :=
  ⟨euclideanHelixSpinor, contDiff_euclideanHelixSpinor,
    spinorRepresentsLieTriad_euclideanHelixSpinor,
    fun s ↦ spinor_frenet_of_arcLength_curve_of_contMDiff hL_euclidean3
      lieInvariant_inner_of_commGroup euclidean3Basis (contMDiff_euclideanHelix.of_le (by simp))
      norm_curveVelocity_euclideanHelix (lieCurvature_euclideanHelix_pos s)
      (contDiff_euclideanHelixSpinor.contDiffAt.differentiableAt (by simp))
      (Eventually.of_forall fun r ↦ (spinorRepresentsLieTriad_euclideanHelixSpinor r).1)⟩

/-- **Concrete curve counterexample to the unsigned mate equation**: at every parameter
$s \in \mathbb{R}$ along the smooth unit-speed circular helix `euclideanHelix` on
`Multiplicative (EuclideanSpace ℝ (Fin 3))`, no spinor $\phi \in \mathbb{C}^2$ satisfies both
$\phi^\top \sigma \phi = N(s) + i B(s)$ and $\widehat{\phi}^\top \sigma \phi = T(s)$. -/
theorem not_exists_unsigned_spinor_euclideanHelix (s : ℝ) :
    ¬ ∃ ϕ : Fin 2 → ℂ,
      Papers.arxiv_1212_6560.spinorSigmaPairing ϕ ϕ =
        Papers.arxiv_1212_6560.complexify3
          (euclidean3Basis.repr (lieNormal I₃ euclideanHelix s))
          (euclidean3Basis.repr (lieBinormal euclidean3Basis euclideanHelix s)) ∧
      Papers.arxiv_1212_6560.spinorSigmaPairing (Papers.arxiv_1212_6560.spinorMate ϕ) ϕ =
        Papers.arxiv_1212_6560.complexify3
          (euclidean3Basis.repr (lieTangent I₃ euclideanHelix s)) 0 :=
  not_exists_unsigned_spinor_of_orthonormal_lieCross euclidean3Basis
    (orthonormal_lieFrenet_of_contMDiff hL_euclidean3 lieInvariant_inner_of_commGroup
      euclidean3Basis (contMDiff_euclideanHelix.of_le (by simp)) norm_curveVelocity_euclideanHelix
      (lieCurvature_euclideanHelix_pos s))
    (lieBinormal_def euclidean3Basis euclideanHelix s)

end EuclideanHelix

end Papers.arxiv_1212_6560

end
