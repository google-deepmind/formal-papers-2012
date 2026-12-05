module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregg M. Gallatin, Ben McMorran,
   "Propagation of Vortex Electron Wave Functions in a Magnetic Field", arXiv:1202.5462 (v1),
   https://arxiv.org/abs/1202.5462v1, DOI: https://doi.org/10.1103/PhysRevA.86.012701. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1202_5462.DiracToSchrodinger
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Nonrelativistic Limit from the Squared Dirac Equation to the Schrodinger Equation

Formalization of Equations `(2.1)`–`(2.2)` (Section 3, lines 209–225) of Gallatin–McMorran
(`arXiv:1202.5462v1`), using standard Lean axioms:

* Equivalence `weakFieldScalarSq4_liftToSpacetime` relating the spinless (`S = 0`) weak-field
  spacetime operator `(1.7)` to the `(t, r)` operator `weakFieldScalar17`;
* Substitution of the oscillatory rest-mass phase ansatz `nrPhase` (`φ = exp(-i m c² t / ħ) ψ`,
  `(2.1)`) and proof that dropping `∂_t² ψ` yields `schrodingerOpRepaired` with the exact
  gyromagnetic coupling `(e / (2m)) B · L` (`nonrelativistic_schrodinger_eq_2_2_repaired`);
* Concrete counterexample `schrodinger_eq_2_2_literal_counterexample` and universal refutation
  `schrodinger_eq_2_2_literal_false` showing the literal printed coefficient `e B · L` in `(2.2)`
  fails under `(1.7)`, `(2.1)`, and `∂_t² ψ = 0`.
-/

public section

open Complex
open scoped Laplacian Topology

namespace Papers.arxiv_1202_5462

/-! ### Nonrelativistic limit and erratum/repair on `(2.2)` -/

/-- Spacetime coordinate `(c * t, r)` in `Fin 4 → ℝ`. -/
noncomputable def spacetimeOf (c t : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ :=
  Fin.cons (c * t) r.ofLp

/-- Applied formula for `spacetimeOf`. -/
@[simp] theorem spacetimeOf_apply (c t : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    spacetimeOf c t r = Fin.cons (c * t) r.ofLp := by rfl

/-- Lift of a time-space wavefunction `φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ` to `Fin 4 → ℝ`. -/
noncomputable def liftToSpacetime (c : ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : Fin 4 → ℝ) : ℂ :=
  φ (x 0 / c) (WithLp.toLp 2 (Fin.tail x))

/-- Applied formula for `liftToSpacetime`. -/
@[simp] theorem liftToSpacetime_apply (c : ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : Fin 4 → ℝ) :
    liftToSpacetime c φ x = φ (x 0 / c) (WithLp.toLp 2 (Fin.tail x)) := by rfl

/-- Spatial orbital angular momentum `L_i f = -i ħ ∑_{j,k} ε_{ijk} r_j ∂_k f` on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def spatialOAM (hbar : ℝ) (i : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (r : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (-I * (hbar : ℂ)) * ∑ j : Fin 3, ∑ k : Fin 3,
    ((leviCivita3 i j k * r j : ℝ) : ℂ) * fderiv ℝ f r (EuclideanSpace.basisFun (Fin 3) ℝ k)

/-- Applied formula for `spatialOAM`. -/
@[simp] theorem spatialOAM_apply (hbar : ℝ) (i : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    spatialOAM hbar i f r = (-I * (hbar : ℂ)) * ∑ j : Fin 3, ∑ k : Fin 3,
      ((leviCivita3 i j k * r j : ℝ) : ℂ) *
        fderiv ℝ f r (EuclideanSpace.basisFun (Fin 3) ℝ k) := by rfl

/-- Spinless (`S = 0`) weak-field spacetime operator on `Fin 4 → ℝ`. -/
noncomputable def weakFieldScalarSq4 (m c hbar e : ℝ) (B_vec : Fin 3 → ℝ)
    (φ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  ((hbar ^ 2 : ℝ) : ℂ) * (secondPartial 0 0 φ x - ∑ i : Fin 3, secondPartial i.succ i.succ φ x) -
    (e : ℂ) * ∑ k : Fin 3, (B_vec k : ℂ) * orbitalAngularMomentum hbar k φ x +
    ((m ^ 2 * c ^ 2 : ℝ) : ℂ) * φ x

/-- Applied formula for `weakFieldScalarSq4`. -/
@[simp] theorem weakFieldScalarSq4_apply (m c hbar e : ℝ) (B_vec : Fin 3 → ℝ)
    (φ : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : weakFieldScalarSq4 m c hbar e B_vec φ x =
      ((hbar ^ 2 : ℝ) : ℂ) * (secondPartial 0 0 φ x -
          ∑ i : Fin 3, secondPartial i.succ i.succ φ x) - (e : ℂ) * ∑ k : Fin 3, (B_vec k : ℂ) *
          orbitalAngularMomentum hbar k φ x + ((m ^ 2 * c ^ 2 : ℝ) : ℂ) * φ x := by rfl

/-- Spinless (`S = 0`) weak-field Klein-Gordon-OAM operator in `(t, r)` variables. -/
noncomputable def weakFieldScalar17 (m c hbar e : ℝ) (B_vec : Fin 3 → ℝ)
    (φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ) (t : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((hbar ^ 2 : ℝ) : ℂ) * (((c ^ 2 : ℝ) : ℂ)⁻¹ * iteratedDeriv 2 (fun s => φ s r) t - Δ (φ t) r) -
    (e : ℂ) * ∑ k : Fin 3, (B_vec k : ℂ) * spatialOAM hbar k (φ t) r +
    ((m ^ 2 * c ^ 2 : ℝ) : ℂ) * φ t r

/-- Applied formula for `weakFieldScalar17`. -/
@[simp] theorem weakFieldScalar17_apply (m c hbar e : ℝ) (B_vec : Fin 3 → ℝ)
    (φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ) (t : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    weakFieldScalar17 m c hbar e B_vec φ t r =
      ((hbar ^ 2 : ℝ) : ℂ) *
          (((c ^ 2 : ℝ) : ℂ)⁻¹ * iteratedDeriv 2 (fun s => φ s r) t - Δ (φ t) r) -
        (e : ℂ) * ∑ k : Fin 3, (B_vec k : ℂ) * spatialOAM hbar k (φ t) r +
        ((m ^ 2 * c ^ 2 : ℝ) : ℂ) * φ t r := by rfl

private noncomputable def spacetimeToTimeSpaceCLE (c : ℝ) (hc : c ≠ 0) :
    (Fin 4 → ℝ) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) where
  toFun x := (x 0 / c, WithLp.toLp 2 (Fin.tail x))
  invFun p := Fin.cons (c * p.1) p.2.ofLp
  map_add' _ _ := by apply Prod.ext <;> [simp [add_div]; (ext i; simp [Fin.tail])]
  map_smul' _ _ := by apply Prod.ext <;> [(simp; ring); (ext i; simp [Fin.tail])]
  left_inv x := by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hc, Fin.tail]
  right_inv p := by apply Prod.ext <;> [simp [mul_div_cancel_left₀ _ hc]; (ext i; simp)]
  continuous_toFun :=
    ((continuous_apply (0 : Fin 4) : Continuous fun x : Fin 4 → ℝ => x 0).div_const c).prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_apply i.succ))
  continuous_invFun := continuous_pi fun i => by
    induction i using Fin.cases with
    | zero => exact continuous_const.mul continuous_fst
    | succ j => exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)

private lemma spacetimeToTimeSpaceCLE_spacetimeOf (c t : ℝ) (hc : c ≠ 0)
    (r : EuclideanSpace ℝ (Fin 3)) :
    spacetimeToTimeSpaceCLE c hc (spacetimeOf c t r) = (t, r) := by
  apply Prod.ext <;> [simp [spacetimeToTimeSpaceCLE, spacetimeOf_apply, mul_div_cancel_left₀ _ hc];
    (ext i; simp [spacetimeToTimeSpaceCLE, spacetimeOf_apply])]

private lemma spacetimeToTimeSpaceCLE_single_zero (c : ℝ) (hc : c ≠ 0) :
    spacetimeToTimeSpaceCLE c hc (Pi.single 0 1) = (c⁻¹, 0) := by
  apply Prod.ext <;> [simp [spacetimeToTimeSpaceCLE, div_eq_mul_inv];
    (ext i; simp [spacetimeToTimeSpaceCLE, Fin.tail])]

private lemma spacetimeToTimeSpaceCLE_single_succ (c : ℝ) (hc : c ≠ 0) (k : Fin 3) :
    spacetimeToTimeSpaceCLE c hc (Pi.single k.succ 1) =
      (0, EuclideanSpace.basisFun (Fin 3) ℝ k) := by
  apply Prod.ext <;> [simp [spacetimeToTimeSpaceCLE]; (ext i; simp [spacetimeToTimeSpaceCLE,
    EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.tail, Pi.single_apply, Fin.succ_inj,
    eq_comm])]

private lemma fderiv_comp_cle {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : F → G) (e : E ≃L[ℝ] F) (y : E) :
    fderiv ℝ (g ∘ e) y = (fderiv ℝ g (e y)).comp (e : E →L[ℝ] F) := by
  by_cases hg : DifferentiableAt ℝ g (e y)
  · exact (hg.hasFDerivAt.comp y e.hasFDerivAt).fderiv
  · have hge : ¬DifferentiableAt ℝ (g ∘ e) y := fun h => hg <| by
      have h' : DifferentiableAt ℝ (g ∘ e) (e.symm (e y)) := by simpa using h
      simpa [Function.comp_def] using h'.comp (e y) e.symm.differentiableAt
    rw [fderiv_zero_of_not_differentiableAt hg, fderiv_zero_of_not_differentiableAt hge,
      ContinuousLinearMap.zero_comp]

private lemma fderiv_prod_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ × EuclideanSpace ℝ (Fin 3) → F} {t : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hg : DifferentiableAt ℝ g (t, r)) :
    fderiv ℝ g (t, r) (1, 0) = deriv (fun s => g (s, r)) t := by
  have hmap : HasFDerivAt (fun s : ℝ => (s, r))
      (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin 3))) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const r t)
  exact ((hg.hasFDerivAt.comp t hmap).hasDerivAt).deriv.symm

private lemma fderiv_prod_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ × EuclideanSpace ℝ (Fin 3) → F} {t : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hg : DifferentiableAt ℝ g (t, r)) (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ g (t, r) (0, v) = fderiv ℝ (fun y => g (t, y)) r v := by
  have hmap : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => (t, y))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3))) r :=
    (hasFDerivAt_const t r).prodMk (hasFDerivAt_id r)
  exact (DFunLike.congr_fun (hg.hasFDerivAt.comp r hmap).fderiv v).symm

private lemma spacetimePartial_liftToSpacetime {c : ℝ} (hc : c ≠ 0)
    (φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ) (μ : Fin 4) (y : Fin 4 → ℝ) :
    spacetimePartial μ (liftToSpacetime c φ) y = fderiv ℝ
      (Function.uncurry φ) (spacetimeToTimeSpaceCLE c hc y)
      (spacetimeToTimeSpaceCLE c hc (Pi.single μ 1)) := by
  rw [spacetimePartial_apply]
  change fderiv ℝ (Function.uncurry φ ∘ spacetimeToTimeSpaceCLE c hc) y (Pi.single μ 1) = _
  rw [fderiv_comp_cle, ContinuousLinearMap.comp_apply]; rfl

private lemma secondPartial_lift_eq {c t : ℝ} (hc : c ≠ 0) (r : EuclideanSpace ℝ (Fin 3))
    {φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ} (μ : Fin 4) (v : ℝ × EuclideanSpace ℝ (Fin 3))
    (hv : spacetimeToTimeSpaceCLE c hc (Pi.single μ 1) = v) :
    secondPartial μ μ (liftToSpacetime c φ) (spacetimeOf c t r) =
      fderiv ℝ (fun p => fderiv ℝ (Function.uncurry φ) p v) (t, r) v := by
  let G : ℝ × EuclideanSpace ℝ (Fin 3) → ℂ := fun p => fderiv ℝ (Function.uncurry φ) p v
  have hev : spacetimePartial μ (liftToSpacetime c φ) = G ∘ spacetimeToTimeSpaceCLE c hc := by
    ext y; rw [spacetimePartial_liftToSpacetime hc φ μ y, hv]; rfl
  rw [secondPartial_apply, hev, spacetimePartial_apply, fderiv_comp_cle,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    spacetimeToTimeSpaceCLE_spacetimeOf, hv]

private lemma secondPartial_zero_lift {c t : ℝ} (hc : c ≠ 0) (r : EuclideanSpace ℝ (Fin 3))
    {φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ} (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (t, r)) :
    secondPartial 0 0 (liftToSpacetime c φ) (spacetimeOf c t r) =
      ((c ^ 2 : ℝ) : ℂ)⁻¹ * iteratedDeriv 2 (fun s => φ s r) t := by
  let G : ℝ × EuclideanSpace ℝ (Fin 3) → ℂ := fun p => fderiv ℝ (Function.uncurry φ) p (c⁻¹, 0)
  have hG_diff : DifferentiableAt ℝ G (t, r) := by
    change DifferentiableAt ℝ
      (ContinuousLinearMap.apply ℝ ℂ (c⁻¹, 0) ∘ fderiv ℝ (Function.uncurry φ)) (t, r)
    exact (ContinuousLinearMap.apply ℝ ℂ (c⁻¹, 0)).differentiableAt.comp (t, r)
      ((hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by simp))
  have hslice_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (Function.uncurry φ) (s, r) :=
    (Continuous.prodMk continuous_id continuous_const).continuousAt.eventually
      ((hφ.of_le (by norm_num)).eventually_differentiableAt le_rfl)
  have hsm : (c⁻¹, (0 : EuclideanSpace ℝ (Fin 3))) =
      c⁻¹ • (1, (0 : EuclideanSpace ℝ (Fin 3))) := by
    ext <;> simp
  have hG_slice : (fun s => G (s, r)) =ᶠ[𝓝 t] fun s => c⁻¹ • deriv (fun u => φ u r) s := by
    filter_upwards [hslice_ev] with s hs
    change fderiv ℝ (Function.uncurry φ) (s, r) (c⁻¹, 0) = _
    rw [hsm, map_smul, fderiv_prod_fst hs]; rfl
  have hψ_t : ContDiffAt ℝ 2 (fun s => φ s r) t :=
    hφ.comp t (contDiff_id.prodMk contDiff_const).contDiffAt
  have hcs : HasDerivAt (fun s => c⁻¹ • deriv (fun u => φ u r) s)
      (c⁻¹ • deriv (fun s => deriv (fun u => φ u r) s) t) t :=
    hψ_t.differentiableAt_deriv_two.hasDerivAt.const_smul c⁻¹
  rw [secondPartial_lift_eq hc r 0 (c⁻¹, 0) (spacetimeToTimeSpaceCLE_single_zero c hc)]
  change fderiv ℝ G (t, r) (c⁻¹, 0) = _
  rw [hsm, map_smul, fderiv_prod_fst hG_diff, hG_slice.deriv_eq, hcs.deriv, iteratedDeriv_succ,
    iteratedDeriv_one]; simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]; ring

private lemma spatial_liftToSpacetime {c t : ℝ} (hc : c ≠ 0) (r : EuclideanSpace ℝ (Fin 3))
    {φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ} (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (t, r)) :
    (∀ k : Fin 3, spacetimePartial k.succ (liftToSpacetime c φ) (spacetimeOf c t r) =
        fderiv ℝ (φ t) r (EuclideanSpace.basisFun (Fin 3) ℝ k)) ∧
      (∑ i : Fin 3, secondPartial i.succ i.succ (liftToSpacetime c φ) (spacetimeOf c t r) =
        Δ (φ t) r) := by
  refine ⟨fun k => ?_, ?_⟩
  · rw [spacetimePartial_liftToSpacetime hc φ k.succ (spacetimeOf c t r),
      spacetimeToTimeSpaceCLE_spacetimeOf, spacetimeToTimeSpaceCLE_single_succ,
      fderiv_prod_snd (hφ.differentiableAt (by simp))]; rfl
  · have h1 := (hφ.of_le (by norm_num)).eventually_differentiableAt le_rfl
    have hfd := (hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by simp)
    have hslice_t : ContDiffAt ℝ 2 (φ t) r :=
      hφ.comp r ((contDiff_const (c := t)).prodMk contDiff_id).contDiffAt
    have hfd_t :=
      (hslice_t.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by simp)
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hfd_t]
    refine Finset.sum_congr rfl fun k _ => ?_
    let v := EuclideanSpace.basisFun (Fin 3) ℝ k
    let G : ℝ × EuclideanSpace ℝ (Fin 3) → ℂ := fun p => fderiv ℝ (Function.uncurry φ) p (0, v)
    have hG_diff : DifferentiableAt ℝ G (t, r) := by
      change DifferentiableAt ℝ
        (ContinuousLinearMap.apply ℝ ℂ (0, v) ∘ fderiv ℝ (Function.uncurry φ)) (t, r)
      exact (ContinuousLinearMap.apply ℝ ℂ (0, v)).differentiableAt.comp (t, r) hfd
    have hslice_ev : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ (Function.uncurry φ) (t, y) :=
      (Continuous.prodMk continuous_const continuous_id).continuousAt.eventually h1
    have hG_slice : (fun y => G (t, y)) =ᶠ[𝓝 r] fun y => fderiv ℝ (φ t) y v := by
      filter_upwards [hslice_ev] with y hy; exact fderiv_prod_snd hy v
    rw [secondPartial_lift_eq hc r k.succ (0, v) (spacetimeToTimeSpaceCLE_single_succ c hc k)]
    change fderiv ℝ G (t, r) (0, v) = _; rw [fderiv_prod_snd hG_diff, hG_slice.fderiv_eq]

/-- Pointwise equivalence between the spinless spacetime operator on `liftToSpacetime c φ` and
the time-space operator `weakFieldScalar17` on `φ`. -/
theorem weakFieldScalarSq4_liftToSpacetime {m c hbar e t : ℝ} (hc : c ≠ 0) (B_vec : Fin 3 → ℝ)
    {φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ} {r : EuclideanSpace ℝ (Fin 3)}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (t, r)) :
    weakFieldScalarSq4 m c hbar e B_vec (liftToSpacetime c φ) (spacetimeOf c t r) =
      weakFieldScalar17 m c hbar e B_vec φ t r := by
  have hs := spatial_liftToSpacetime hc r hφ
  rw [weakFieldScalarSq4_apply, weakFieldScalar17_apply, secondPartial_zero_lift hc r hφ, hs.2]
  have hoam : ∀ k : Fin 3, orbitalAngularMomentum hbar k (liftToSpacetime c φ)
      (spacetimeOf c t r) = spatialOAM hbar k (φ t) r := fun k => by
    simp only [orbitalAngularMomentum_apply, spatialOAM_apply, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m' _ => ?_
    rw [hs.1 m']; simp only [spacetimeOf_apply, Fin.cons_succ]
  simp_rw [hoam]; simp only [liftToSpacetime_apply, spacetimeOf_apply, Fin.cons_zero,
    Fin.tail_cons, mul_div_cancel_left₀ _ hc, WithLp.toLp_ofLp]

/-- Nonrelativistic oscillatory rest-mass phase `exp(-i m c² t / ħ)`. -/
noncomputable def nrPhase (m c hbar t : ℝ) : ℂ :=
  Complex.exp (-I * ((m * c ^ 2 / hbar * t : ℝ) : ℂ))

/-- Applied formula for `nrPhase`. -/
@[simp] theorem nrPhase_apply (m c hbar t : ℝ) :
    nrPhase m c hbar t = Complex.exp (-I * ((m * c ^ 2 / hbar * t : ℝ) : ℂ)) := by rfl

/-- Repaired nonrelativistic Schrodinger operator `(i ħ ∂_t + ħ² / (2m) Δ + e / (2m) B · L) ψ`. -/
noncomputable def schrodingerOpRepaired (m hbar e : ℝ) (B_vec : Fin 3 → ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ) (t : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  I * (hbar : ℂ) * deriv (fun s => ψ s r) t + ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * Δ (ψ t) r +
    ((e / (2 * m) : ℝ) : ℂ) * ∑ k : Fin 3, (B_vec k : ℂ) * spatialOAM hbar k (ψ t) r

/-- Applied formula for `schrodingerOpRepaired`. -/
@[simp] theorem schrodingerOpRepaired_apply (m hbar e : ℝ) (B_vec : Fin 3 → ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ) (t : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    schrodingerOpRepaired m hbar e B_vec ψ t r =
      I * (hbar : ℂ) * deriv (fun s => ψ s r) t + ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * Δ (ψ t) r +
        ((e / (2 * m) : ℝ) : ℂ) * ∑ k : Fin 3, (B_vec k : ℂ) * spatialOAM hbar k (ψ t) r := by
  rfl

/-- Literal source Schrodinger operator `(i ħ ∂_t + ħ² / (2m) Δ + e B · L) ψ` missing `1 / (2m)`. -/
noncomputable def schrodingerOpLiteral (m hbar e : ℝ) (B_vec : Fin 3 → ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ) (t : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  I * (hbar : ℂ) * deriv (fun s => ψ s r) t + ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * Δ (ψ t) r +
    (e : ℂ) * ∑ k : Fin 3, (B_vec k : ℂ) * spatialOAM hbar k (ψ t) r

/-- Applied formula for `schrodingerOpLiteral`. -/
@[simp] theorem schrodingerOpLiteral_apply (m hbar e : ℝ) (B_vec : Fin 3 → ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ) (t : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    schrodingerOpLiteral m hbar e B_vec ψ t r =
      I * (hbar : ℂ) * deriv (fun s => ψ s r) t + ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * Δ (ψ t) r +
        (e : ℂ) * ∑ k : Fin 3, (B_vec k : ℂ) * spatialOAM hbar k (ψ t) r := by rfl

private lemma hasDerivAt_nrPhase (m c hbar s : ℝ) :
    HasDerivAt (nrPhase m c hbar) ((-I * ((m * c ^ 2 / hbar : ℝ) : ℂ)) * nrPhase m c hbar s) s := by
  let k : ℂ := -I * ((m * c ^ 2 / hbar : ℝ) : ℂ)
  rw [show nrPhase m c hbar = fun u : ℝ => Complex.exp (k * (u : ℂ)) from by
    ext u; simp [nrPhase_apply, k, mul_assoc]]
  have hd : HasDerivAt (fun u : ℝ => k * (u : ℂ)) k s := by simpa [Complex.ofRealCLM_apply] using
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)).const_mul k)
  have hce := hd.cexp; convert hce using 1; exact mul_comm _ _

private lemma contDiffAt_nrPhase_mul (m c hbar t : ℝ) (r : EuclideanSpace ℝ (Fin 3))
    {ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ} (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (t, r)) :
    ContDiffAt ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => nrPhase m c hbar p.1 * ψ p.1 p.2)
      (t, r) := by
  have hp := (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst) : ContDiff ℝ 2
    (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => -I * ((m * c ^ 2 / hbar : ℝ) : ℂ) *
      Complex.ofRealCLM p.1)).cexp.contDiffAt.mul hψ
  exact hp.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun p => by
    simp [nrPhase_apply, mul_assoc]; rfl

private lemma iteratedDeriv_nrPhase_mul {m c hbar t : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    {φ ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ} (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (t, r))
    (hans : ∀ᶠ p in 𝓝 (t, r), φ p.1 p.2 = nrPhase m c hbar p.1 * ψ p.1 p.2) :
    iteratedDeriv 2 (fun s => φ s r) t = nrPhase m c hbar t *
      ((-I * ((m * c ^ 2 / hbar : ℝ) : ℂ)) ^ 2 * ψ t r + 2 * (-I * ((m * c ^ 2 / hbar : ℝ) : ℂ)) *
        deriv (fun s => ψ s r) t + iteratedDeriv 2 (fun s => ψ s r) t) := by
  let a : ℂ := -I * ((m * c ^ 2 / hbar : ℝ) : ℂ)
  have hslice_ev : (fun s => φ s r) =ᶠ[𝓝 t] fun s => nrPhase m c hbar s * ψ s r :=
    (Continuous.prodMk continuous_id continuous_const).continuousAt.eventually hans
  have hψ_t : ContDiffAt ℝ 2 (fun s => ψ s r) t :=
    hψ.comp t (contDiff_id.prodMk contDiff_const).contDiffAt
  have hd1 : deriv (fun u => φ u r) =ᶠ[𝓝 t]
      fun s => nrPhase m c hbar s * (a * ψ s r + deriv (fun u => ψ u r) s) := by
    filter_upwards [hslice_ev.eventually_nhds,
      (hψ_t.of_le (by norm_num)).eventually_differentiableAt le_rfl] with
      s (hs : (fun u => φ u r) =ᶠ[𝓝 s] _) hds
    have hm : HasDerivAt (fun u => nrPhase m c hbar u * ψ u r)
        (a * nrPhase m c hbar s * ψ s r + nrPhase m c hbar s * deriv (fun u => ψ u r) s) s :=
      (hasDerivAt_nrPhase m c hbar s).mul hds.hasDerivAt
    rw [hs.deriv_eq, hm.deriv]; ring
  have h2 : HasDerivAt (fun s => nrPhase m c hbar s * (a * ψ s r + deriv (fun u => ψ u r) s))
      ((a * nrPhase m c hbar t) * (a * ψ t r + deriv (fun u => ψ u r) t) + nrPhase m c hbar t *
        (a * deriv (fun u => ψ u r) t + deriv (fun u => deriv (fun v => ψ v r) u) t)) t :=
    (hasDerivAt_nrPhase m c hbar t).mul ((hψ_t.differentiableAt (by simp)).hasDerivAt.const_mul a
      |>.add hψ_t.differentiableAt_deriv_two.hasDerivAt)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq, h2.deriv, iteratedDeriv_succ,
    iteratedDeriv_one]; dsimp only [a]; ring

/-- Exact algebraic identity substituting `φ(t, r) = exp(-i m c² t / ħ) ψ(t, r)` into the
spinless weak-field Klein-Gordon-OAM operator, isolating `schrodingerOpRepaired` and `∂_t² ψ`. -/
theorem weakFieldScalar17_nrPhase_mul {m c hbar e t : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (hh : hbar ≠ 0) (B_vec : Fin 3 → ℝ) {φ ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ}
    {r : EuclideanSpace ℝ (Fin 3)} (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (t, r))
    (hans : ∀ᶠ p in 𝓝 (t, r), φ p.1 p.2 = nrPhase m c hbar p.1 * ψ p.1 p.2) :
    weakFieldScalar17 m c hbar e B_vec φ t r = nrPhase m c hbar t *
      (-((2 * m : ℝ) : ℂ) * schrodingerOpRepaired m hbar e B_vec ψ t r +
        ((hbar ^ 2 / c ^ 2 : ℝ) : ℂ) * iteratedDeriv 2 (fun s => ψ s r) t) := by
  have hans_r : φ t =ᶠ[𝓝 r] fun y => nrPhase m c hbar t * ψ t y :=
    (Continuous.prodMk continuous_const continuous_id).continuousAt.eventually hans
  have hψ_r : ContDiffAt ℝ 2 (ψ t) r :=
    hψ.comp r ((contDiff_const (c := t)).prodMk contDiff_id).contDiffAt
  have hlap : Δ (φ t) r = nrPhase m c hbar t * Δ (ψ t) r := by
    rw [(InnerProductSpace.laplacian_congr_nhds hans_r).eq_of_nhds]
    exact InnerProductSpace.laplacian_smul (nrPhase m c hbar t) hψ_r
  have hoam : ∀ k,
      spatialOAM hbar k (φ t) r = nrPhase m c hbar t * spatialOAM hbar k (ψ t) r := by
    have hfd : fderiv ℝ (fun y => nrPhase m c hbar t * ψ t y) r =
        nrPhase m c hbar t • fderiv ℝ (ψ t) r := by
      rw [show (fun y => nrPhase m c hbar t * ψ t y) = nrPhase m c hbar t • ψ t from rfl]
      exact ((hψ_r.differentiableAt (by simp)).hasFDerivAt.const_smul _).fderiv
    intro k; simp only [spatialOAM_apply, hans_r.fderiv_eq, hfd, smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [weakFieldScalar17_apply, iteratedDeriv_nrPhase_mul hψ hans, hlap, hans_r.eq_of_nhds,
    schrodingerOpRepaired_apply]; simp_rw [hoam, mul_left_comm _ (nrPhase m c hbar t),
    ← Finset.mul_sum]; rw [mul_pow, neg_sq, I_sq]; have hm' : (m : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hm; have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hh' : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh; push_cast; field_simp; ring

/-- Nonrelativistic reduction of the spinless weak-field equation under the oscillatory ansatz
and `∂_t² ψ = 0`, yielding the repaired Schrodinger equation with coefficient `e / (2m)` on
`B · L`. -/
theorem nonrelativistic_schrodinger_eq_2_2_repaired {m c hbar e t : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (hh : hbar ≠ 0) (B_vec : Fin 3 → ℝ) {φ ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ}
    {r : EuclideanSpace ℝ (Fin 3)} (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (t, r))
    (hans : ∀ᶠ p in 𝓝 (t, r), φ p.1 p.2 = nrPhase m c hbar p.1 * ψ p.1 p.2)
    (heq : weakFieldScalarSq4 m c hbar e B_vec (liftToSpacetime c φ) (spacetimeOf c t r) = 0)
    (hdrop : iteratedDeriv 2 (fun s => ψ s r) t = 0) :
    schrodingerOpRepaired m hbar e B_vec ψ t r = 0 := by
  have hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (t, r) :=
    (contDiffAt_nrPhase_mul m c hbar t r hψ).congr_of_eventuallyEq hans
  rw [weakFieldScalarSq4_liftToSpacetime hc B_vec hφ,
    weakFieldScalar17_nrPhase_mul hm hc hh B_vec hψ hans, hdrop] at heq
  simp only [mul_zero, add_zero] at heq; exact (mul_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left
    (Complex.exp_ne_zero _))).resolve_left (by simp [hm])

private noncomputable def ceWitnessPsi (_t : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((r 0 : ℂ) + I * (r 1 : ℂ)) * Complex.exp (I * (r 2 : ℂ))

private lemma ceWitnessPsi_contDiff : ContDiff ℝ 2 (Function.uncurry ceWitnessPsi) := by
  let p (i : Fin 3) : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp
      ((EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))))
  rw [show Function.uncurry ceWitnessPsi = fun x => (p 0 x + I * p 1 x) * Complex.exp (I * p 2 x)
    from by ext x; rfl]
  exact ((p 0).contDiff.add (contDiff_const.mul (p 1).contDiff)).mul
    (contDiff_const.mul (p 2).contDiff).cexp

private lemma ceWitnessPsi_fderiv (t : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    fderiv ℝ (ceWitnessPsi t) r (EuclideanSpace.basisFun (Fin 3) ℝ k) =
      if k = 0 then Complex.exp (I * (r 2 : ℂ))
      else if k = 1 then I * Complex.exp (I * (r 2 : ℂ)) else I * ceWitnessPsi t r := by
  let q (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  have h1 : HasFDerivAt (fun y => q 0 y + I * q 1 y) (q 0 + I • q 1) r :=
    (q 0).hasFDerivAt.add ((q 1).hasFDerivAt.const_smul I)
  have h2 : HasFDerivAt (fun y => Complex.exp (I * q 2 y))
      (Complex.exp (I * q 2 r) • (I • q 2)) r := ((q 2).hasFDerivAt.const_smul I).cexp
  change fderiv ℝ ((fun y => q 0 y + I * q 1 y) * (fun y => Complex.exp (I * q 2 y))) r
    (EuclideanSpace.basisFun (Fin 3) ℝ k) = _
  rw [(h1.mul h2).fderiv]; fin_cases k <;> simp [q, EuclideanSpace.basisFun_apply, ceWitnessPsi] <;>
    ring

private lemma ceWitnessPsi_laplacian (t : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    Δ (ceWitnessPsi t) r = -ceWitnessPsi t r := by
  have hslice : ContDiffAt ℝ 2 (ceWitnessPsi t) r := ceWitnessPsi_contDiff.contDiffAt.comp r
    ((contDiff_const (c := t)).prodMk contDiff_id).contDiffAt
  have hfd := (hslice.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
    (by simp)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hfd,
    Fin.sum_univ_three]
  let q2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj 2)
  have h0 : (fun y => fderiv ℝ (ceWitnessPsi t) y (EuclideanSpace.basisFun (Fin 3) ℝ 0)) =
      fun y => Complex.exp (I * q2 y) := by ext y; rw [ceWitnessPsi_fderiv]; simp [q2]
  have h1 : (fun y => fderiv ℝ (ceWitnessPsi t) y (EuclideanSpace.basisFun (Fin 3) ℝ 1)) =
      I • fun y => Complex.exp (I * q2 y) := by ext y; rw [ceWitnessPsi_fderiv]; simp [q2]
  have h2 : (fun y => fderiv ℝ (ceWitnessPsi t) y (EuclideanSpace.basisFun (Fin 3) ℝ 2)) =
      I • ceWitnessPsi t := by ext y; rw [ceWitnessPsi_fderiv]; simp
  have hd0 : HasFDerivAt (fun y => Complex.exp (I * q2 y))
      (Complex.exp (I * q2 r) • (I • q2)) r := ((q2).hasFDerivAt.const_smul I).cexp
  rw [h0, h1, h2, hd0.fderiv, (hd0.const_smul I).fderiv,
    ((hslice.differentiableAt (by simp)).hasFDerivAt.const_smul I).fderiv]
  simp only [smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, q2,
    ContinuousLinearMap.coe_comp, Function.comp_apply, EuclideanSpace.coe_proj,
    Complex.ofRealCLM_apply, PiLp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    Complex.ofReal_zero, mul_zero, add_zero, zero_add]
  rw [show fderiv ℝ (ceWitnessPsi t) r (PiLp.single 2 2 (1 : ℝ)) = I * ceWitnessPsi t r by
    simpa [EuclideanSpace.basisFun_apply] using ceWitnessPsi_fderiv t r 2]
  linear_combination ceWitnessPsi t r * I_mul_I

private lemma ceWitnessPsi_oam_two (t : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    spatialOAM 1 2 (ceWitnessPsi t) r = ceWitnessPsi t r := by
  simp only [spatialOAM_apply, Fin.sum_univ_three, ceWitnessPsi_fderiv, leviCivita3_201,
    leviCivita3_210, leviCivita3_self_left, leviCivita3_self_mid, leviCivita3_self_right,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, Complex.ofReal_one, Complex.ofReal_zero,
    Complex.ofReal_neg, one_mul, mul_one, zero_mul, neg_mul, ceWitnessPsi]
  linear_combination (-((r 0 : ℂ) * Complex.exp (I * (r 2 : ℂ)))) * I_mul_I

/-- Concrete counterexample showing the literal coefficient `+e B · L` fails under the
weak-field Klein-Gordon-OAM equation, the oscillatory phase ansatz, and `∂_t² ψ = 0`, evaluated
at `m = 1, e = 1, B = (0, 0, 1), ħ = 1, c = 1`. -/
theorem schrodinger_eq_2_2_literal_counterexample :
    ∃ (ψ φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ), ContDiff ℝ 2 (Function.uncurry ψ) ∧
      (∀ t r, φ t r = nrPhase 1 1 1 t * ψ t r) ∧
      (∀ t r, iteratedDeriv 2 (fun s => ψ s r) t = 0) ∧
      (∀ x, weakFieldScalarSq4 1 1 1 1 ![0, 0, 1] (liftToSpacetime 1 φ) x = 0) ∧
      (∀ t r, schrodingerOpRepaired 1 1 1 ![0, 0, 1] ψ t r = 0) ∧
      ∃ t r, schrodingerOpLiteral 1 1 1 ![0, 0, 1] ψ t r ≠ 0 := by
  let φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ := fun t r => nrPhase 1 1 1 t * ceWitnessPsi t r
  have hd0 : ∀ t r, deriv (fun s => ceWitnessPsi s r) t = 0 := fun _ r => by
    rw [show (fun s => ceWitnessPsi s r) = fun _ => ceWitnessPsi 0 r from rfl]; simp
  have hdrop : ∀ t r, iteratedDeriv 2 (fun s => ceWitnessPsi s r) t = 0 := fun t r => by
    rw [show (fun s => ceWitnessPsi s r) = fun _ => ceWitnessPsi 0 r from rfl,
      iteratedDeriv_succ, iteratedDeriv_one]; simp
  have hrep : ∀ t r, schrodingerOpRepaired 1 1 1 ![0, 0, 1] ceWitnessPsi t r = 0 := fun t r => by
    rw [schrodingerOpRepaired_apply, Fin.sum_univ_three]; simp only [Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul,
      hd0, ceWitnessPsi_laplacian, ceWitnessPsi_oam_two]; push_cast; ring
  refine ⟨ceWitnessPsi, φ, ceWitnessPsi_contDiff, fun _ _ => rfl, hdrop, ?_, hrep,
    ⟨0, EuclideanSpace.single 0 1, ?_⟩⟩
  · intro x; let t : ℝ := x 0; let r : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Fin.tail x)
    have hx : x = spacetimeOf 1 t r := by
      ext i; fin_cases i <;> simp [t, r, spacetimeOf_apply, Fin.tail]
    have hψ_at := ceWitnessPsi_contDiff.contDiffAt (x := (t, r))
    have hφ_at : ContDiffAt ℝ 2 (Function.uncurry φ) (t, r) :=
      contDiffAt_nrPhase_mul 1 1 1 t r hψ_at
    rw [hx, weakFieldScalarSq4_liftToSpacetime one_ne_zero ![0, 0, 1] hφ_at,
      weakFieldScalar17_nrPhase_mul one_ne_zero one_ne_zero one_ne_zero ![0, 0, 1] hψ_at
        (Filter.Eventually.of_forall fun _ => rfl), hrep t r, hdrop t r]; simp
  · have hval : ceWitnessPsi 0 (EuclideanSpace.single 0 1) = 1 := by simp [ceWitnessPsi]
    rw [schrodingerOpLiteral_apply, Fin.sum_univ_three]; simp only [Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul,
      hd0, ceWitnessPsi_laplacian, ceWitnessPsi_oam_two, hval]; norm_num

/-- Refutation of the universal literal Schrodinger equation with coefficient `+e B · L`. -/
theorem schrodinger_eq_2_2_literal_false :
    ¬ ∀ (m c hbar e : ℝ) (B_vec : Fin 3 → ℝ) (ψ φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ),
      m ≠ 0 → c ≠ 0 → hbar ≠ 0 → ContDiff ℝ 2 (Function.uncurry ψ) →
      (∀ t r, φ t r = nrPhase m c hbar t * ψ t r) →
      (∀ t r, iteratedDeriv 2 (fun s => ψ s r) t = 0) →
      (∀ x, weakFieldScalarSq4 m c hbar e B_vec (liftToSpacetime c φ) x = 0) →
      ∀ t r, schrodingerOpLiteral m hbar e B_vec ψ t r = 0 := fun h => by
  rcases schrodinger_eq_2_2_literal_counterexample with ⟨ψ, φ, hψ, hans, hdrop, heq, _, t, r, hne⟩
  exact hne (h 1 1 1 1 ![0, 0, 1] ψ φ one_ne_zero one_ne_zero one_ne_zero hψ hans hdrop heq t r)

end Papers.arxiv_1202_5462
