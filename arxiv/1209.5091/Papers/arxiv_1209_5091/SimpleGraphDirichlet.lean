module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Steenbergen, Caroline Klivans, Sayan
   Mukherjee, "A Cheeger-Type Inequality on Simplicial Complexes", arXiv:1209.5091,
   https://arxiv.org/abs/1209.5091. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_1209_5091.SpectralGap
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Unnormalized Dirichlet Graph Cheeger Numbers, Laplacians, and Fan Chung's Inequality

Unnormalized Dirichlet graph Cheeger numbers $h_S(G)$, Dirichlet $0$-cochain spaces $C_S^0(G;
\mathbb{R})$, restricted Dirichlet graph Laplacians $L_0^S$, Dirichlet spectral gaps $\lambda_S(G)$,
smallest-eigenvalue attainment, and the two-sided unnormalized Fan Chung Dirichlet Cheeger
inequality $h_S \ge \lambda_S \ge h_S^2 / (2(m + 1))$ on finite simple graphs with prescribed
boundary vertex set $S$, for Appendix A of `arXiv:1209.5091` (*A Cheeger-type inequality on
simplicial complexes* by John Steenbergen, Caroline Klivans, and Sayan Mukherjee).

## Main declarations

- **Dirichlet edge boundaries and Cheeger numbers** (`Papers.arxiv_1209_5091`):
  `dirichletEdgeBoundary`, `mk_mem_dirichletEdgeBoundary_iff`, `dirichletGraphCheeger`,
  `dirichletGraphCheeger_eq_sInf_zmod2`, `exists_attains_dirichletGraphCheeger`.
- **Dirichlet $0$-cochains, restricted Laplacian $L_0^S$, and spectral gap $\lambda_S$**
  (`Papers.arxiv_1209_5091`):
  `DirichletCochain0`, `dirichletExtend`, `dirichletGraphLaplacian`,
  `inner_single_dirichletGraphLaplacian_single`, `inner_dirichletGraphLaplacian_self`,
  `inner_dirichletGraphLaplacian_self_edgeFinset`, `isPositive_dirichletGraphLaplacian`,
  `isSelfAdjoint_dirichletGraphLaplacian`, `dirichletGraphSpectralGap`,
  `exists_eigenvector_dirichletGraphSpectralGap`, `isLeast_hasEigenvalue_dirichletGraphLaplacian`.
- **Two-sided unnormalized Fan Chung Dirichlet Cheeger inequality** (`Papers.arxiv_1209_5091`):
  `dirichletGraphSpectralGap_le_dirichletGraphCheeger`,
  `dirichletGraphCheeger_sq_div_le_dirichletGraphSpectralGap_of_ncard`,
  `dirichletGraphCheeger_sq_div_le_dirichletGraphSpectralGap`,
  `fan_chung_unnormalized_dirichlet_cheeger`.

## Source correspondence

- `Comb_Boundary_Cheeger_Inequality.tex` (`arXiv:1209.5091`):
  - Appendix A (lines 649–657): unnormalized translation of Theorem 1 of Fan Chung (2007) on a
    graph $G$ with prescribed boundary vertex set $S$, defining $h_S(G)$, $C_S^0(G; \mathbb{R})$,
    $L_0^S$, $\lambda_S(G)$, and proving $h_S \ge \lambda_S \ge h_S^2 / (2(m + 1))$ under maximum
    degree $m + 1$.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace

universe u

namespace Papers.arxiv_1209_5091

/-! ### 1. Dirichlet edge boundaries and Cheeger numbers -/

section DirichletCheeger

variable {V : Type u}

private theorem zmod2_add_ne_zero_iff_ne_zero :
    ∀ a b : ZMod 2, a + b ≠ 0 ↔ (a ≠ 0 ↔ b = 0) := by
  decide

/-- Edge boundary $\partial_G A$ of a vertex subset $A \subseteq V$ in a simple graph $G$,
consisting of all unordered edges $e \in E(G)$ with one endpoint in $A$ and the other outside $A$.
-/
def dirichletEdgeBoundary (G : SimpleGraph V) (A : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∃ u ∈ A, ∃ v ∉ A, e = s(u, v)}

/-- Definitional equation for `dirichletEdgeBoundary`. -/
theorem dirichletEdgeBoundary_def (G : SimpleGraph V) (A : Set V) :
    dirichletEdgeBoundary G A = {e ∈ G.edgeSet | ∃ u ∈ A, ∃ v ∉ A, e = s(u, v)} := by
  rfl

/-- An unordered pair `s(x, y)` lies in `dirichletEdgeBoundary G A` if and only if `x` and `y` are
adjacent in `G` and exactly one of `x, y` belongs to `A`. -/
@[simp, grind =]
theorem mk_mem_dirichletEdgeBoundary_iff {G : SimpleGraph V} {A : Set V} {x y : V} :
    s(x, y) ∈ dirichletEdgeBoundary G A ↔ G.Adj x y ∧ (x ∈ A ↔ y ∉ A) := by
  rw [dirichletEdgeBoundary_def, Set.mem_sep_iff, G.mem_edgeSet]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨u, hu, v, hv, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun _ ↦ hv, fun _ ↦ hu⟩
    · exact ⟨fun hx ↦ (hv hx).elim, fun hy ↦ (hy hu).elim⟩
  · by_cases hx : x ∈ A
    · exact ⟨x, hx, y, h.mp hx, rfl⟩
    · have hy : y ∈ A := by
        by_contra hny
        exact hx (h.mpr hny)
      exact ⟨y, hy, x, hx, Sym2.eq_swap⟩

@[simp, grind =]
theorem dirichletEdgeBoundary_empty (G : SimpleGraph V) :
    dirichletEdgeBoundary G ∅ = ∅ := by
  ext e
  induction e using Sym2.ind with
  | _ x y => simp

@[simp, grind =]
theorem dirichletEdgeBoundary_univ (G : SimpleGraph V) :
    dirichletEdgeBoundary G Set.univ = ∅ := by
  ext e
  induction e using Sym2.ind with
  | _ x y => simp

/-- Unnormalized Dirichlet graph Cheeger number
$h_S(G) = \inf_{\emptyset \neq A \subseteq V \setminus S} \lvert \partial_G A \rvert / \lvert A
\rvert$ of a finite graph $G$ with prescribed boundary vertex set $S \subseteq V$. -/
def dirichletGraphCheeger (G : SimpleGraph V) [Finite V] (S : Set V) : ℝ :=
  sInf ((fun A : Set V ↦
      ((Set.toFinite (dirichletEdgeBoundary G A)).toFinset.card : ℝ) /
        ((Set.toFinite A).toFinset.card : ℝ)) ''
    {A : Set V | A.Nonempty ∧ Disjoint A S})

/-- Definitional equation for `dirichletGraphCheeger`. -/
theorem dirichletGraphCheeger_def (G : SimpleGraph V) [Finite V] (S : Set V) :
    dirichletGraphCheeger G S =
      sInf ((fun A : Set V ↦ ((dirichletEdgeBoundary G A).ncard : ℝ) / (A.ncard : ℝ)) ''
        {A : Set V | A.Nonempty ∧ Disjoint A S}) := by
  simp only [dirichletGraphCheeger, ← Set.ncard_eq_toFinset_card]

/-- Equivalence between the subset-cut definition of `dirichletGraphCheeger G S` and the minimum of
$\lVert \delta \phi \rVert / \lVert \phi \rVert$ over nonzero $\mathbb{Z}_2$-valued $0$-cochains
$\phi : V \to \mathbb{Z}_2$ vanishing on the boundary vertex set $S$. -/
theorem dirichletGraphCheeger_eq_sInf_zmod2 (G : SimpleGraph V) [Finite V] (S : Set V) :
    dirichletGraphCheeger G S =
      sInf ((fun ϕ : V → ZMod 2 ↦
        ({e ∈ G.edgeSet | ∃ u v, e = s(u, v) ∧ ϕ u + ϕ v ≠ 0}.ncard : ℝ) /
          ((Function.support ϕ).ncard : ℝ)) ''
        {ϕ : V → ZMod 2 | ϕ ≠ 0 ∧ ∀ s ∈ S, ϕ s = 0}) := by
  classical
  have hcob : ∀ ϕ : V → ZMod 2,
      {e ∈ G.edgeSet | ∃ u v, e = s(u, v) ∧ ϕ u + ϕ v ≠ 0} =
        dirichletEdgeBoundary G (Function.support ϕ) := fun ϕ ↦ by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [mk_mem_dirichletEdgeBoundary_iff, Set.mem_sep_iff, SimpleGraph.mem_edgeSet]
      refine and_congr_right fun _ ↦ ?_
      simp only [Function.mem_support, not_not, ← zmod2_add_ne_zero_iff_ne_zero]
      refine ⟨fun ⟨u, v, heq, hne⟩ ↦ ?_, fun hne ↦ ⟨x, y, rfl, hne⟩⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · rwa [add_comm]
  rw [dirichletGraphCheeger_def]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A, ⟨hne, hdisj⟩, rfl⟩
    let ϕ : V → ZMod 2 := fun v ↦ if v ∈ A then 1 else 0
    have hsupp : Function.support ϕ = A := by
      ext v
      simp [ϕ]
    have hϕ0 : ϕ ≠ 0 := Function.support_nonempty_iff.mp (hsupp ▸ hne)
    have hϕS : ∀ s ∈ S, ϕ s = 0 := fun s hs ↦ by
      have hsA : s ∉ A := Set.disjoint_right.mp hdisj hs
      simp [ϕ, hsA]
    exact ⟨ϕ, ⟨hϕ0, hϕS⟩, by rw [hcob, hsupp]⟩
  · rintro ⟨ϕ, ⟨hϕ0, hϕS⟩, rfl⟩
    refine ⟨Function.support ϕ, ⟨Function.support_nonempty_iff.mpr hϕ0, ?_⟩, by rw [hcob]⟩
    exact Set.disjoint_left.mpr fun v hv hvS ↦ hv (hϕS v hvS)

/-- Nonnegativity of `dirichletGraphCheeger G S`. -/
theorem dirichletGraphCheeger_nonneg (G : SimpleGraph V) [Finite V] (S : Set V) :
    0 ≤ dirichletGraphCheeger G S := by
  rw [dirichletGraphCheeger_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨_, -, rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Upper bound on `dirichletGraphCheeger G S` by any nonempty vertex subset $A$ disjoint from
$S$. -/
theorem dirichletGraphCheeger_le_div {G : SimpleGraph V} [Finite V] {S A : Set V} (hA : A.Nonempty)
    (hdisj : Disjoint A S) :
    dirichletGraphCheeger G S ≤ ((dirichletEdgeBoundary G A).ncard : ℝ) / (A.ncard : ℝ) := by
  rw [dirichletGraphCheeger_def]
  refine csInf_le ⟨0, ?_⟩ ⟨A, ⟨hA, hdisj⟩, rfl⟩
  rintro _ ⟨_, -, rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Lower-bound criterion for `dirichletGraphCheeger G S` when $V \setminus S$ is nonempty. -/
theorem le_dirichletGraphCheeger {G : SimpleGraph V} [Finite V] {S : Set V} (hS : ∃ v : V, v ∉ S)
    {c : ℝ}
    (hc : ∀ A : Set V, A.Nonempty → Disjoint A S →
      c ≤ ((dirichletEdgeBoundary G A).ncard : ℝ) / (A.ncard : ℝ)) :
    c ≤ dirichletGraphCheeger G S := by
  obtain ⟨v₀, hv₀⟩ := hS
  rw [dirichletGraphCheeger_def]
  refine le_csInf ⟨_, {v₀}, ⟨Set.singleton_nonempty v₀, Set.disjoint_singleton_left.mpr hv₀⟩, rfl⟩
    ?_
  rintro _ ⟨A, ⟨hA, hdisj⟩, rfl⟩
  exact hc A hA hdisj

/-- On a finite vertex set with $V \setminus S \neq \emptyset$, the infimum defining
`dirichletGraphCheeger G S` is attained by a nonempty subset $A \subseteq V \setminus S$. -/
theorem exists_attains_dirichletGraphCheeger (G : SimpleGraph V) [Finite V] (S : Set V)
    (hS : ∃ v : V, v ∉ S) :
    ∃ A : Set V, A.Nonempty ∧ Disjoint A S ∧
      dirichletGraphCheeger G S = ((dirichletEdgeBoundary G A).ncard : ℝ) / (A.ncard : ℝ) := by
  obtain ⟨v₀, hv₀⟩ := hS
  let D : Set (Set V) := {A : Set V | A.Nonempty ∧ Disjoint A S}
  let q : Set V → ℝ := fun A ↦ ((dirichletEdgeBoundary G A).ncard : ℝ) / (A.ncard : ℝ)
  have hne : (q '' D).Nonempty :=
    ⟨q {v₀}, {v₀}, ⟨Set.singleton_nonempty v₀, Set.disjoint_singleton_left.mpr hv₀⟩, rfl⟩
  have hfin : (q '' D).Finite := (Set.toFinite D).image q
  obtain ⟨A, ⟨hA, hdisj⟩, hq⟩ := Set.Nonempty.csInf_mem hne hfin
  exact ⟨A, hA, hdisj, (dirichletGraphCheeger_def G S).trans hq.symm⟩

end DirichletCheeger

/-! ### 2. Dirichlet $0$-cochains, restricted Laplacian $L_0^S$, and spectral gap $\lambda_S$ -/

section DirichletLaplacian

variable {V : Type u}

/-- Euclidean `ℓ²` space $C_S^0(G; \mathbb{R})$ of real $0$-cochains supported on the non-boundary
vertices $V \setminus S$. -/
abbrev DirichletCochain0 (V : Type u) (S : Set V) : Type u :=
  lp (fun _ : {v : V // v ∉ S} ↦ ℝ) 2

private theorem finiteDimensional_lp_real {α : Type*} [Finite α] :
    FiniteDimensional ℝ (lp (fun _ : α ↦ ℝ) 2) := by
  let _ := Fintype.ofFinite α
  let e : lp (fun _ : α ↦ ℝ) 2 ≃ₗ[ℝ] (α → ℝ) :=
    { toFun := fun x i ↦ x i
      invFun := fun f ↦ ⟨f, Memℓp.all f⟩
      left_inv := fun x ↦ by ext i; rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact FiniteDimensional.of_injective e.toLinearMap e.injective

/-- Zero-extension map $C_S^0(G; \mathbb{R}) \to (V \to \mathbb{R})$ extending a Dirichlet
$0$-cochain by $0$ on all boundary vertices $s \in S$. -/
def dirichletExtend (S : Set V) (f : DirichletCochain0 V S) (v : V) : ℝ := by
  classical
  exact if hv : v ∉ S then f ⟨v, hv⟩ else 0

@[simp, grind =]
theorem dirichletExtend_of_notMem {S : Set V} (f : DirichletCochain0 V S) {v : V} (hv : v ∉ S) :
    dirichletExtend S f v = f ⟨v, hv⟩ := by
  simp [dirichletExtend, hv]

@[simp, grind =]
theorem dirichletExtend_of_mem {S : Set V} (f : DirichletCochain0 V S) {v : V} (hv : v ∈ S) :
    dirichletExtend S f v = 0 := by
  simp [dirichletExtend, hv]

/-- Pointwise `dite` formula for `dirichletExtend` under a decidable membership predicate. -/
theorem dirichletExtend_def (S : Set V) [DecidablePred (· ∈ S)] (f : DirichletCochain0 V S)
    (v : V) :
    dirichletExtend S f v = if hv : v ∉ S then f ⟨v, hv⟩ else 0 := by
  by_cases hv : v ∈ S <;> simp [hv]

@[simp, grind =]
theorem dirichletExtend_zero (S : Set V) (v : V) :
    dirichletExtend S (0 : DirichletCochain0 V S) v = 0 := by
  by_cases hv : v ∈ S <;> simp [hv]

@[simp, grind =]
theorem dirichletExtend_add (S : Set V) (f g : DirichletCochain0 V S) (v : V) :
    dirichletExtend S (f + g) v = dirichletExtend S f v + dirichletExtend S g v := by
  by_cases hv : v ∈ S <;> simp [hv]

@[simp, grind =]
theorem dirichletExtend_smul (S : Set V) (r : ℝ) (f : DirichletCochain0 V S) (v : V) :
    dirichletExtend S (r • f) v = r * dirichletExtend S f v := by
  by_cases hv : v ∈ S <;> simp [hv]

private def dirichletLaplacianLinear (G : SimpleGraph V) [Finite V] (S : Set V) :
    DirichletCochain0 V S →ₗ[ℝ] DirichletCochain0 V S where
  toFun f :=
    let _ := Fintype.ofFinite {v : V // v ∉ S}
    ⟨fun u ↦ ∑ v ∈ (Set.toFinite (G.neighborSet u.1)).toFinset, (f u - dirichletExtend S f v),
      Memℓp.all _⟩
  map_add' f g := by
    ext u
    change ∑ v ∈ (Set.toFinite (G.neighborSet u.1)).toFinset,
        ((f + g) u - dirichletExtend S (f + g) v) =
      (∑ v ∈ (Set.toFinite (G.neighborSet u.1)).toFinset, (f u - dirichletExtend S f v)) +
        ∑ v ∈ (Set.toFinite (G.neighborSet u.1)).toFinset, (g u - dirichletExtend S g v)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [lp.coeFn_add, Pi.add_apply, dirichletExtend_add]
    ring
  map_smul' r f := by
    ext u
    change ∑ v ∈ (Set.toFinite (G.neighborSet u.1)).toFinset,
        ((r • f) u - dirichletExtend S (r • f) v) =
      r * ∑ v ∈ (Set.toFinite (G.neighborSet u.1)).toFinset, (f u - dirichletExtend S f v)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, dirichletExtend_smul]
    ring

/-- Restricted Dirichlet graph Laplacian
$L_0^S : C_S^0(G; \mathbb{R}) \to_L C_S^0(G; \mathbb{R})$ on a finite simple graph $G$, obtained by
restricting $L_0$ to the rows and columns indexed by $V \setminus S$. -/
def dirichletGraphLaplacian (G : SimpleGraph V) [Finite V] (S : Set V) :
    DirichletCochain0 V S →L[ℝ] DirichletCochain0 V S :=
  have _ : FiniteDimensional ℝ (DirichletCochain0 V S) := finiteDimensional_lp_real
  (dirichletLaplacianLinear G S).toContinuousLinearMap

/-- Pointwise evaluation of `dirichletGraphLaplacian G S` on a finite vertex type. -/
theorem dirichletGraphLaplacian_apply (G : SimpleGraph V) [Finite V] (S : Set V)
    (f : DirichletCochain0 V S) (u : {v : V // v ∉ S}) :
    dirichletGraphLaplacian G S f u =
      ∑ v ∈ (Set.toFinite (G.neighborSet u.1)).toFinset, (f u - dirichletExtend S f v) := by
  rfl

/-- Pointwise evaluation of `dirichletGraphLaplacian G S` via `G.neighborFinset` when `G` has
decidable adjacency on a `Fintype`. -/
@[simp]
theorem dirichletGraphLaplacian_apply_neighborFinset (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (S : Set V) (f : DirichletCochain0 V S) (u : {v : V // v ∉ S}) :
    dirichletGraphLaplacian G S f u =
      ∑ v ∈ G.neighborFinset u.1, (f u - dirichletExtend S f v) := by
  rw [dirichletGraphLaplacian_apply]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext v
  simp

/-- Submatrix characterization of $L_0^S$: on standard unit basis vectors indexed by
$u, w \in V \setminus S$, the matrix entry $\langle e_u, L_0^S e_w \rangle$ equals $\deg_G(u)$ on
the diagonal ($u = w$), $-1$ when $u \sim_G w$, and $0$ otherwise. -/
theorem inner_single_dirichletGraphLaplacian_single (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (S : Set V) (u w : {v : V // v ∉ S}) :
    ⟪(lp.single 2 u (1 : ℝ) : DirichletCochain0 V S),
      dirichletGraphLaplacian G S (lp.single 2 w 1)⟫_ℝ =
      if u = w then (G.degree u.1 : ℝ) else if G.Adj u.1 w.1 then -1 else 0 := by
  classical
  let _ := Fintype.ofFinite {v : V // v ∉ S}
  have hinner : ∀ x : DirichletCochain0 V S,
      ⟪(lp.single 2 u (1 : ℝ) : DirichletCochain0 V S), x⟫_ℝ = x u := fun x ↦ by
    rw [lp.inner_eq_tsum, tsum_fintype, Finset.sum_eq_single u]
    · simp
    · intro z _ hzu
      simp [Pi.single_eq_of_ne hzu]
    · simp
  rw [hinner, dirichletGraphLaplacian_apply_neighborFinset]
  by_cases huw : u = w
  · subst huw
    simp only [↓reduceIte]
    have hterm : ∀ v ∈ G.neighborFinset u.1,
        (lp.single 2 u (1 : ℝ) : DirichletCochain0 V S) u -
          dirichletExtend S (lp.single 2 u 1) v = 1 := fun v hv ↦ by
      have hne : v ≠ u.1 := (G.ne_of_adj ((G.mem_neighborFinset u.1 v).mp hv)).symm
      by_cases hvS : v ∈ S
      · simp [dirichletExtend_of_mem _ hvS]
      · have hsub_ne : (⟨v, hvS⟩ : {x : V // x ∉ S}) ≠ u := fun h ↦ hne (congrArg Subtype.val h)
        simp [dirichletExtend_of_notMem _ hvS, Pi.single_eq_of_ne hsub_ne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
      SimpleGraph.card_neighborFinset_eq_degree]
  · simp only [huw, ↓reduceIte]
    by_cases hadj : G.Adj u.1 w.1
    · simp only [hadj, ↓reduceIte]
      rw [Finset.sum_eq_single w.1]
      · simp [Pi.single_eq_of_ne huw, dirichletExtend_of_notMem _ w.2]
      · intro v _ hvw
        by_cases hvS : v ∈ S
        · simp [Pi.single_eq_of_ne huw, dirichletExtend_of_mem _ hvS]
        · have hsub_ne : (⟨v, hvS⟩ : {x : V // x ∉ S}) ≠ w := fun h ↦ hvw (congrArg Subtype.val h)
          simp [Pi.single_eq_of_ne huw, dirichletExtend_of_notMem _ hvS,
            Pi.single_eq_of_ne hsub_ne]
      · intro hnot
        exact (hnot ((G.mem_neighborFinset u.1 w.1).mpr hadj)).elim
    · simp only [hadj, ↓reduceIte]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hvw : v ≠ w.1 := fun h ↦ hadj (h ▸ (G.mem_neighborFinset u.1 v).mp hv)
      by_cases hvS : v ∈ S
      · simp [Pi.single_eq_of_ne huw, dirichletExtend_of_mem _ hvS]
      · have hsub_ne : (⟨v, hvS⟩ : {x : V // x ∉ S}) ≠ w := fun h ↦ hvw (congrArg Subtype.val h)
        simp [Pi.single_eq_of_ne huw, dirichletExtend_of_notMem _ hvS,
          Pi.single_eq_of_ne hsub_ne]

private def dirichletDirectedCoboundary (G : SimpleGraph V) [Finite V] (S : Set V) :
    DirichletCochain0 V S →L[ℝ] lp (fun _ : {p : V × V // G.Adj p.1 p.2} ↦ ℝ) 2 :=
  have _ : FiniteDimensional ℝ (DirichletCochain0 V S) := finiteDimensional_lp_real
  LinearMap.toContinuousLinearMap
    { toFun := fun f ↦
        let _ := Fintype.ofFinite {p : V × V // G.Adj p.1 p.2}
        ⟨fun p ↦ (Real.sqrt 2)⁻¹ * (dirichletExtend S f p.1.1 - dirichletExtend S f p.1.2),
          Memℓp.all _⟩
      map_add' := fun f g ↦ by
        ext p
        change (Real.sqrt 2)⁻¹ *
            (dirichletExtend S (f + g) p.1.1 - dirichletExtend S (f + g) p.1.2) =
          (Real.sqrt 2)⁻¹ * (dirichletExtend S f p.1.1 - dirichletExtend S f p.1.2) +
            (Real.sqrt 2)⁻¹ * (dirichletExtend S g p.1.1 - dirichletExtend S g p.1.2)
        simp only [dirichletExtend_add]
        ring
      map_smul' := fun r f ↦ by
        ext p
        change (Real.sqrt 2)⁻¹ *
            (dirichletExtend S (r • f) p.1.1 - dirichletExtend S (r • f) p.1.2) =
          r * ((Real.sqrt 2)⁻¹ * (dirichletExtend S f p.1.1 - dirichletExtend S f p.1.2))
        simp only [dirichletExtend_smul]
        ring }

private theorem sum_neighborFinset_eq_sum_adj_pairs (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (h : V → V → ℝ) :
    (∑ u : V, ∑ v ∈ G.neighborFinset u, h u v) =
      ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2), h p.1 p.2 := by
  symm
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext v
  simp

private theorem two_mul_inner_dirichletGraphLaplacian (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (S : Set V) (g f : DirichletCochain0 V S) :
    2 * ⟪g, dirichletGraphLaplacian G S f⟫_ℝ =
      ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2),
        (dirichletExtend S g p.1 - dirichletExtend S g p.2) *
          (dirichletExtend S f p.1 - dirichletExtend S f p.2) := by
  classical
  let _ : DecidablePred (· ∉ S) := Classical.decPred _
  have h1 : ⟪g, dirichletGraphLaplacian G S f⟫_ℝ =
      ∑ u : V, ∑ v ∈ G.neighborFinset u,
        dirichletExtend S g u * (dirichletExtend S f u - dirichletExtend S f v) := by
    rw [lp.inner_eq_tsum, tsum_fintype]
    symm
    calc ∑ u : V, ∑ v ∈ G.neighborFinset u,
          dirichletExtend S g u * (dirichletExtend S f u - dirichletExtend S f v)
        = ∑ u ∈ Finset.univ.filter (· ∉ S), ∑ v ∈ G.neighborFinset u,
            dirichletExtend S g u * (dirichletExtend S f u - dirichletExtend S f v) := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_).symm
          rw [Finset.mem_filter, not_and] at hu
          have huS : u ∈ S := by_contra fun h ↦ hu (Finset.mem_univ u) h
          simp [dirichletExtend_of_mem g huS]
      _ = ∑ u : {v : V // v ∉ S}, g u * dirichletGraphLaplacian G S f u := by
          refine Finset.sum_bij (fun u hu ↦ ⟨u, (Finset.mem_filter.mp hu).2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun ⟨u, hu⟩ _ ↦ ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩, rfl⟩)
            fun u hu ↦ ?_
          have hu' : u ∉ S := (Finset.mem_filter.mp hu).2
          rw [dirichletGraphLaplacian_apply_neighborFinset, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [dirichletExtend_of_notMem g hu', dirichletExtend_of_notMem f hu']
      _ = ∑ u : {v : V // v ∉ S}, ⟪g u, dirichletGraphLaplacian G S f u⟫_ℝ := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp [mul_comm]
  rw [h1, sum_neighborFinset_eq_sum_adj_pairs]
  set P := Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2)
  have hswap : (∑ p ∈ P, dirichletExtend S g p.1 *
        (dirichletExtend S f p.1 - dirichletExtend S f p.2)) =
      ∑ p ∈ P, dirichletExtend S g p.2 *
        (dirichletExtend S f p.2 - dirichletExtend S f p.1) := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.symm⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
      (fun p hp ↦ ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hp).2.symm⟩, Prod.eta p⟩)
      fun _ _ ↦ rfl
  have h2 : 2 * ∑ p ∈ P, dirichletExtend S g p.1 *
        (dirichletExtend S f p.1 - dirichletExtend S f p.2) =
      (∑ p ∈ P, dirichletExtend S g p.1 * (dirichletExtend S f p.1 - dirichletExtend S f p.2)) +
        ∑ p ∈ P, dirichletExtend S g p.2 * (dirichletExtend S f p.2 - dirichletExtend S f p.1) := by
    linarith [hswap]
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

private theorem sum_adj_pairs_eq_two_mul_sum_edgeFinset (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (F : V → V → ℝ) (hF : ∀ u v, F u v = F v u) :
    (∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2), F p.1 p.2) =
      2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨F, hF⟩ e := by
  classical
  set P := Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2)
  let π : V × V → Sym2 V := fun p ↦ s(p.1, p.2)
  have hmaps : ∀ p ∈ P, π p ∈ G.edgeFinset := fun p hp ↦
    G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr (Finset.mem_filter.mp hp).2)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    have hadj : G.Adj x y := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
    have hne : (x, y) ≠ (y, x) := fun h ↦ G.ne_of_adj hadj (Prod.ext_iff.mp h).1
    have hfib : P.filter (fun p ↦ π p = s(x, y)) = {(x, y), (y, x)} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, P, Finset.mem_univ, true_and, π, Sym2.eq_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hadj.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfib, Finset.sum_pair hne, Sym2.lift_mk, hF y x]
    ring

private theorem dirichletGraphLaplacian_eq_adjoint_comp (G : SimpleGraph V) [Finite V]
    (S : Set V) :
    dirichletGraphLaplacian G S =
      ContinuousLinearMap.adjoint (dirichletDirectedCoboundary G S) ∘L
        dirichletDirectedCoboundary G S := by
  classical
  let _ := Fintype.ofFinite V
  ext f u
  suffices h0 : dirichletGraphLaplacian G S f -
      (ContinuousLinearMap.adjoint (dirichletDirectedCoboundary G S) ∘L
        dirichletDirectedCoboundary G S) f = 0 by
    exact congrArg (fun x : DirichletCochain0 V S ↦ x u) (sub_eq_zero.mp h0)
  refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
  set g := dirichletGraphLaplacian G S f -
    (ContinuousLinearMap.adjoint (dirichletDirectedCoboundary G S) ∘L
      dirichletDirectedCoboundary G S) f
  rw [inner_sub_right, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  have hrhs : 2 * ⟪dirichletDirectedCoboundary G S g, dirichletDirectedCoboundary G S f⟫_ℝ =
      ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2),
        (dirichletExtend S g p.1 - dirichletExtend S g p.2) *
          (dirichletExtend S f p.1 - dirichletExtend S f p.2) := by
    rw [lp.inner_eq_tsum, tsum_fintype, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨p, hp⟩ _ ↦ ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩, rfl⟩)
      fun p _ ↦ ?_
    change (dirichletExtend S g p.1 - dirichletExtend S g p.2) *
        (dirichletExtend S f p.1 - dirichletExtend S f p.2) =
      2 * (((Real.sqrt 2)⁻¹ * (dirichletExtend S f p.1 - dirichletExtend S f p.2)) *
        ((Real.sqrt 2)⁻¹ * (dirichletExtend S g p.1 - dirichletExtend S g p.2)))
    have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    calc (dirichletExtend S g p.1 - dirichletExtend S g p.2) *
          (dirichletExtend S f p.1 - dirichletExtend S f p.2)
        = 2 * ((2 : ℝ)⁻¹ * ((dirichletExtend S f p.1 - dirichletExtend S f p.2) *
            (dirichletExtend S g p.1 - dirichletExtend S g p.2))) := by ring
      _ = 2 * (((Real.sqrt 2)⁻¹ * (dirichletExtend S f p.1 - dirichletExtend S f p.2)) *
            ((Real.sqrt 2)⁻¹ * (dirichletExtend S g p.1 - dirichletExtend S g p.2))) := by
          rw [← hsq]; ring
  linarith [two_mul_inner_dirichletGraphLaplacian G S g f, hrhs]

/-- Quadratic form identity $\langle f, L_0^S f \rangle = \sum_{e = \{u, v\} \in E(G)}
(f_{\mathrm{ext}}(u) - f_{\mathrm{ext}}(v))^2$ on any finite simple graph $G$. -/
theorem inner_dirichletGraphLaplacian_self (G : SimpleGraph V) [Finite V] (S : Set V)
    (f : DirichletCochain0 V S) :
    ⟪f, dirichletGraphLaplacian G S f⟫_ℝ =
      ∑ e ∈ (Set.toFinite G.edgeSet).toFinset,
        Sym2.lift ⟨fun u v ↦ (dirichletExtend S f u - dirichletExtend S f v) ^ 2,
          fun u v ↦ by ring⟩ e := by
  classical
  let _ := Fintype.ofFinite V
  have htwo := two_mul_inner_dirichletGraphLaplacian G S f f
  have hsym := sum_adj_pairs_eq_two_mul_sum_edgeFinset G
    (fun u v ↦ (dirichletExtend S f u - dirichletExtend S f v) ^ 2) (fun u v ↦ by ring)
  have hsq : (∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2),
        (dirichletExtend S f p.1 - dirichletExtend S f p.2) *
          (dirichletExtend S f p.1 - dirichletExtend S f p.2)) =
      ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2),
        (dirichletExtend S f p.1 - dirichletExtend S f p.2) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  have hedge : (Set.toFinite G.edgeSet).toFinset = G.edgeFinset := by
    ext e; simp
  rw [hedge]
  linarith

/-- Quadratic form identity $\langle f, L_0^S f \rangle = \sum_{e \in G.\mathrm{edgeFinset}}
(f_{\mathrm{ext}}(u) - f_{\mathrm{ext}}(v))^2$ via `G.edgeFinset`. -/
theorem inner_dirichletGraphLaplacian_self_edgeFinset (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (S : Set V) (f : DirichletCochain0 V S) :
    ⟪f, dirichletGraphLaplacian G S f⟫_ℝ =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ (dirichletExtend S f u - dirichletExtend S f v) ^ 2,
          fun u v ↦ by ring⟩ e := by
  rw [inner_dirichletGraphLaplacian_self]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e; simp

/-- Positivity of the restricted Dirichlet graph Laplacian $L_0^S$. -/
theorem isPositive_dirichletGraphLaplacian (G : SimpleGraph V) [Finite V] (S : Set V) :
    (dirichletGraphLaplacian G S).IsPositive := by
  rw [dirichletGraphLaplacian_eq_adjoint_comp]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self (dirichletDirectedCoboundary G S)

/-- Self-adjointness of the restricted Dirichlet graph Laplacian $L_0^S$. -/
theorem isSelfAdjoint_dirichletGraphLaplacian (G : SimpleGraph V) [Finite V] (S : Set V) :
    IsSelfAdjoint (dirichletGraphLaplacian G S) :=
  (isPositive_dirichletGraphLaplacian G S).isSelfAdjoint

/-- Unnormalized Dirichlet graph spectral gap $\lambda_S(G) = \inf_{f \in C_S^0(G; \mathbb{R})
\setminus \{0\}} \langle f, L_0^S f \rangle / \lVert f \rVert_2^2$. -/
def dirichletGraphSpectralGap (G : SimpleGraph V) [Finite V] (S : Set V) : ℝ :=
  sInf ((fun f : DirichletCochain0 V S ↦ ⟪f, dirichletGraphLaplacian G S f⟫_ℝ / ‖f‖ ^ 2) ''
    {f | f ≠ 0})

/-- Definitional equation for `dirichletGraphSpectralGap`. -/
theorem dirichletGraphSpectralGap_def (G : SimpleGraph V) [Finite V] (S : Set V) :
    dirichletGraphSpectralGap G S =
      sInf ((fun f : DirichletCochain0 V S ↦ ⟪f, dirichletGraphLaplacian G S f⟫_ℝ / ‖f‖ ^ 2) ''
        {f | f ≠ 0}) := by
  rfl

private theorem dirichletGraphSpectralGap_eq_rayleigh (G : SimpleGraph V) [Finite V] (S : Set V) :
    dirichletGraphSpectralGap G S =
      sInf (rayleighQuotientSet (dirichletDirectedCoboundary G S) ⊥) := by
  rw [dirichletGraphSpectralGap_def, rayleighQuotientSet_def, Submodule.bot_orthogonal_eq_top]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.mem_top, true_and]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  have hnorm : ⟪f, dirichletGraphLaplacian G S f⟫_ℝ =
      ‖dirichletDirectedCoboundary G S f‖ ^ 2 := by
    rw [dirichletGraphLaplacian_eq_adjoint_comp, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  rw [hnorm]

/-- Nonnegativity of `dirichletGraphSpectralGap G S`. -/
theorem dirichletGraphSpectralGap_nonneg (G : SimpleGraph V) [Finite V] (S : Set V) :
    0 ≤ dirichletGraphSpectralGap G S := by
  rw [dirichletGraphSpectralGap_eq_rayleigh]
  exact sInf_rayleighQuotientSet_nonneg _ _

/-- Rayleigh upper bound on `dirichletGraphSpectralGap G S` for any nonzero $f \in C_S^0(G;
\mathbb{R})$. -/
theorem dirichletGraphSpectralGap_le_rayleigh {G : SimpleGraph V} [Finite V] {S : Set V}
    {f : DirichletCochain0 V S} (hf0 : f ≠ 0) :
    dirichletGraphSpectralGap G S ≤ ⟪f, dirichletGraphLaplacian G S f⟫_ℝ / ‖f‖ ^ 2 := by
  rw [dirichletGraphSpectralGap_def]
  refine csInf_le ⟨0, ?_⟩ ⟨f, hf0, rfl⟩
  rintro _ ⟨g, -, rfl⟩
  exact div_nonneg (by
    rw [real_inner_comm]
    exact (isPositive_dirichletGraphLaplacian G S).inner_nonneg_left g) (sq_nonneg _)

/-- Lower-bound criterion for `dirichletGraphSpectralGap G S` when $V \setminus S \neq \emptyset$.
-/
theorem le_dirichletGraphSpectralGap {G : SimpleGraph V} [Finite V] {S : Set V}
    (hS : ∃ v : V, v ∉ S) {c : ℝ}
    (hc : ∀ f : DirichletCochain0 V S, f ≠ 0 →
      c ≤ ⟪f, dirichletGraphLaplacian G S f⟫_ℝ / ‖f‖ ^ 2) :
    c ≤ dirichletGraphSpectralGap G S := by
  classical
  obtain ⟨v₀, hv₀⟩ := hS
  let f₀ : DirichletCochain0 V S := lp.single 2 ⟨v₀, hv₀⟩ 1
  have hf₀ : f₀ ≠ 0 := fun h0 ↦ by
    have h1 : f₀ ⟨v₀, hv₀⟩ = 0 := by rw [h0]; rfl
    simp [f₀] at h1
  rw [dirichletGraphSpectralGap_def]
  refine le_csInf ⟨_, f₀, hf₀, rfl⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  exact hc f hf

/-- Eigenvector attainment for `dirichletGraphSpectralGap G S`: whenever $V \setminus S \neq
\emptyset$, $\lambda_S(G)$ is attained by a nonzero eigenvector of $L_0^S$. -/
theorem exists_eigenvector_dirichletGraphSpectralGap {G : SimpleGraph V} [Finite V] {S : Set V}
    (hS : ∃ v : V, v ∉ S) :
    ∃ f : DirichletCochain0 V S, f ≠ 0 ∧
      dirichletGraphLaplacian G S f = dirichletGraphSpectralGap G S • f ∧
      ⟪f, dirichletGraphLaplacian G S f⟫_ℝ / ‖f‖ ^ 2 = dirichletGraphSpectralGap G S := by
  classical
  have _ : FiniteDimensional ℝ (DirichletCochain0 V S) := finiteDimensional_lp_real
  obtain ⟨v₀, hv₀⟩ := hS
  have hbot_ne_top : (⊥ : Submodule ℝ (DirichletCochain0 V S)) ≠ ⊤ := fun htop ↦ by
    have hmem : (lp.single 2 ⟨v₀, hv₀⟩ (1 : ℝ) : DirichletCochain0 V S) ∈
        (⊥ : Submodule ℝ (DirichletCochain0 V S)) := htop ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hmem
    have h1 : (lp.single 2 ⟨v₀, hv₀⟩ (1 : ℝ) : DirichletCochain0 V S) ⟨v₀, hv₀⟩ = 0 := by
      rw [hmem]; rfl
    simp at h1
  obtain ⟨f, -, hf0, heig, hray⟩ := exists_eigenvector_rayleighQuotientSet
    (T := dirichletDirectedCoboundary G S)
    (S := (⊥ : Submodule ℝ (DirichletCochain0 V S)))
    (fun s hs ↦ by rw [(Submodule.mem_bot ℝ).mp hs, map_zero]) hbot_ne_top
  rw [← ContinuousLinearMap.comp_apply, ← dirichletGraphLaplacian_eq_adjoint_comp,
    ← dirichletGraphSpectralGap_eq_rayleigh] at heig
  rw [← dirichletGraphSpectralGap_eq_rayleigh] at hray
  have hnorm : ⟪f, dirichletGraphLaplacian G S f⟫_ℝ =
      ‖dirichletDirectedCoboundary G S f‖ ^ 2 := by
    rw [dirichletGraphLaplacian_eq_adjoint_comp, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  exact ⟨f, hf0, heig, hnorm ▸ hray⟩

/-- Spectral characterization of $\lambda_S(G)$: whenever $V \setminus S \neq \emptyset$,
`dirichletGraphSpectralGap G S` is the smallest eigenvalue of the restricted Laplacian $L_0^S$. -/
theorem isLeast_hasEigenvalue_dirichletGraphLaplacian {G : SimpleGraph V} [Finite V] {S : Set V}
    (hS : ∃ v : V, v ∉ S) :
    IsLeast {μ : ℝ | Module.End.HasEigenvalue (dirichletGraphLaplacian G S).toLinearMap μ}
      (dirichletGraphSpectralGap G S) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨f, hf0, heig, -⟩ := exists_eigenvector_dirichletGraphSpectralGap (G := G) hS
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr heig, hf0⟩
  · intro μ hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hLv : dirichletGraphLaplacian G S v = μ • v := hv.apply_eq_smul
    have hvn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv.2)
    calc dirichletGraphSpectralGap G S ≤ ⟪v, dirichletGraphLaplacian G S v⟫_ℝ / ‖v‖ ^ 2 :=
          dirichletGraphSpectralGap_le_rayleigh hv.2
      _ = μ := by
          rw [hLv, real_inner_smul_right, real_inner_self_eq_norm_sq, mul_div_cancel_right₀ μ hvn]

end DirichletLaplacian

/-! ### 3. Unnormalized Fan Chung Dirichlet graph Cheeger inequality -/

section FanChungDirichletInequality

variable {V : Type u}

/-- Upper bound $\lambda_S(G) \le h_S(G)$ of the unnormalized Fan Chung Dirichlet Cheeger
inequality, valid on every finite graph $G$ with $V \setminus S \neq \emptyset$. -/
theorem dirichletGraphSpectralGap_le_dirichletGraphCheeger (G : SimpleGraph V) [Finite V]
    {S : Set V} (hS : ∃ v : V, v ∉ S) :
    dirichletGraphSpectralGap G S ≤ dirichletGraphCheeger G S := by
  classical
  let _ := Fintype.ofFinite V
  let _ : DecidablePred (· ∈ S) := Classical.decPred _
  obtain ⟨A, hAne, hdisj, hcheeger⟩ := exists_attains_dirichletGraphCheeger G S hS
  let _ : DecidablePred (· ∈ A) := Classical.decPred _
  let f : DirichletCochain0 V S := ⟨fun u ↦ if u.1 ∈ A then 1 else 0, Memℓp.all _⟩
  have hext : ∀ v : V, dirichletExtend S f v = if v ∈ A then 1 else 0 := fun v ↦ by
    by_cases hvS : v ∉ S
    · simp [dirichletExtend_of_notMem f hvS, f]
    · push Not at hvS
      have hvA : v ∉ A := Set.disjoint_right.mp hdisj hvS
      simp [dirichletExtend_of_mem f hvS, hvA]
  obtain ⟨a₀, ha₀A⟩ := hAne
  have ha₀S : a₀ ∉ S := Set.disjoint_left.mp hdisj ha₀A
  have hf0 : f ≠ 0 := fun h0 ↦ by
    have h1 : f ⟨a₀, ha₀S⟩ = 0 := by rw [h0]; rfl
    simp [f, ha₀A] at h1
  have hnorm : ‖f‖ ^ 2 = (A.ncard : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, tsum_fintype]
    have hsum : (∑ u : {v : V // v ∉ S}, ⟪f u, f u⟫_ℝ) =
        ∑ v : V, (if v ∈ A then (1 : ℝ) else 0) := by
      symm
      calc (∑ v : V, if v ∈ A then (1 : ℝ) else 0)
          = ∑ v ∈ Finset.univ.filter (· ∉ S), (if v ∈ A then (1 : ℝ) else 0) := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_).symm
            rw [Finset.mem_filter, not_and] at hv
            have hvS : v ∈ S := by_contra fun h ↦ hv (Finset.mem_univ v) h
            have hvA : v ∉ A := Set.disjoint_right.mp hdisj hvS
            simp [hvA]
        _ = ∑ u : {v : V // v ∉ S}, ⟪f u, f u⟫_ℝ := by
            refine Finset.sum_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).2⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun ⟨v, hv⟩ _ ↦ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩)
              fun v _ ↦ by
                by_cases hvA : v ∈ A <;> simp [f, hvA]
    rw [hsum, Finset.sum_boole, ← Set.ncard_coe_finset]
    congr 2
    ext v; simp
  have hquad : ⟪f, dirichletGraphLaplacian G S f⟫_ℝ = ((dirichletEdgeBoundary G A).ncard : ℝ) := by
    rw [inner_dirichletGraphLaplacian_self_edgeFinset]
    have hterm : ∀ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ (dirichletExtend S f u - dirichletExtend S f v) ^ 2,
          fun u v ↦ by ring⟩ e =
        if e ∈ dirichletEdgeBoundary G A then (1 : ℝ) else 0 := fun e he ↦ by
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : G.Adj x y := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
        rw [Sym2.lift_mk]
        change (dirichletExtend S f x - dirichletExtend S f y) ^ 2 =
          if s(x, y) ∈ dirichletEdgeBoundary G A then (1 : ℝ) else 0
        rw [hext x, hext y]
        by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
          simp [mk_mem_dirichletEdgeBoundary_iff, hadj, hx, hy]
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole, ← Set.ncard_coe_finset]
    congr 2
    ext e
    simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
  calc dirichletGraphSpectralGap G S ≤ ⟪f, dirichletGraphLaplacian G S f⟫_ℝ / ‖f‖ ^ 2 :=
        dirichletGraphSpectralGap_le_rayleigh hf0
    _ = dirichletGraphCheeger G S := by rw [hquad, hnorm, hcheeger]

private theorem coarea_dirichlet_lower_bound (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {S : Set V} (g : V → ℝ) (hg_S : ∀ s ∈ S, g s = 0) :
    2 * dirichletGraphCheeger G S * (∑ v : V, g v ^ 2) ≤
      ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2), |g p.1 ^ 2 - g p.2 ^ 2| := by
  classical
  set T : Finset ℝ := insert 0 (Finset.univ.image fun v : V ↦ g v ^ 2) with hT_def
  have h0T : (0 : ℝ) ∈ T := Finset.mem_insert_self 0 _
  have hm_pos : 0 < T.card := Finset.card_pos.mpr ⟨0, h0T⟩
  set k := T.card - 1
  have hk : T.card = k + 1 := (Nat.sub_add_cancel hm_pos).symm
  let τ : Fin (k + 1) ≃o T := T.orderIsoOfFin hk
  let t : ℕ → ℝ := fun i ↦ if hi : i < k + 1 then (τ ⟨i, hi⟩ : ℝ) else 0
  have ht0 : t 0 = 0 := by
    have hle_sub : τ ⟨0, Nat.zero_lt_succ k⟩ ≤ ⟨0, h0T⟩ := by
      have h0_le : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) ≤ τ.symm ⟨0, h0T⟩ := Fin.zero_le _
      simpa using τ.monotone h0_le
    have hle_real : (τ ⟨0, Nat.zero_lt_succ k⟩ : ℝ) ≤ 0 := Subtype.mk_le_mk.mp hle_sub
    have hmem0 : (τ ⟨0, Nat.zero_lt_succ k⟩ : ℝ) ∈
        insert (0 : ℝ) (Finset.univ.image fun v : V ↦ g v ^ 2) := by
      rw [← hT_def]; exact (τ ⟨0, Nat.zero_lt_succ k⟩).2
    have hge_real : (0 : ℝ) ≤ (τ ⟨0, Nat.zero_lt_succ k⟩ : ℝ) := by
      rcases Finset.mem_insert.mp hmem0 with h0 | himg
      · linarith
      · obtain ⟨v, -, hv⟩ := Finset.mem_image.mp himg
        rw [← hv]; positivity
    simp only [t, Nat.zero_lt_succ, ↓reduceDIte]
    linarith
  let idx : V → Fin (k + 1) := fun v ↦
    τ.symm ⟨g v ^ 2, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v))⟩
  have ht_idx : ∀ v : V, t (idx v : ℕ) = g v ^ 2 := fun v ↦ by
    simp only [t, (idx v).isLt, ↓reduceDIte, Fin.eta, idx, OrderIso.apply_symm_apply]
  have ht_mono : StrictMonoOn t (Set.Iic k) := fun i hi j hj hij ↦ by
    have hi' : i < k + 1 := Nat.lt_succ_of_le hi
    have hj' : j < k + 1 := Nat.lt_succ_of_le hj
    simp only [t, hi', hj', ↓reduceDIte]
    exact τ.strictMono (Fin.mk_lt_mk.mpr hij)
  let A : ℕ → Set V := fun i ↦ {v : V | t (i + 1) ≤ g v ^ 2}
  have hmemA_iff : ∀ i < k, ∀ v : V, v ∈ A i ↔ i + 1 ≤ (idx v : ℕ) := fun i hi v ↦ by
    have hi1 : i + 1 ≤ k := hi
    have hv_le : (idx v : ℕ) ≤ k := Nat.lt_succ_iff.mp (idx v).isLt
    change t (i + 1) ≤ g v ^ 2 ↔ i + 1 ≤ (idx v : ℕ)
    rw [← ht_idx v]
    exact ⟨fun hle ↦ by_contra fun hnot ↦ not_lt_of_ge hle
        (ht_mono hv_le hi1 (Nat.lt_of_not_ge hnot)),
      fun hle ↦ ht_mono.monotoneOn hi1 hv_le hle⟩
  have hval_sum : (∑ v : V, g v ^ 2) =
      ∑ i ∈ Finset.range k, (t (i + 1) - t i) * ((A i).ncard : ℝ) := by
    have hv_eq : ∀ v ∈ (Finset.univ : Finset V), g v ^ 2 =
        ∑ i ∈ Finset.range k, (t (i + 1) - t i) * (if v ∈ A i then (1 : ℝ) else 0) := fun v _ ↦ by
      symm
      calc ∑ i ∈ Finset.range k, (t (i + 1) - t i) * (if v ∈ A i then (1 : ℝ) else 0)
          = ∑ i ∈ (Finset.range k).filter (fun i ↦ v ∈ A i), (t (i + 1) - t i) := by
            simp only [mul_ite, mul_one, mul_zero, Finset.sum_filter]
        _ = ∑ i ∈ Finset.Ico 0 (idx v : ℕ), (t (i + 1) - t i) := by
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext i
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, zero_le, true_and]
            exact ⟨fun ⟨hik, hvA⟩ ↦ (hmemA_iff i hik v).mp hvA,
              fun hi_lt ↦
                have hik := Nat.lt_of_lt_of_le hi_lt (Nat.lt_succ_iff.mp (idx v).isLt)
                ⟨hik, (hmemA_iff i hik v).mpr hi_lt⟩⟩
        _ = g v ^ 2 := by
            rw [Finset.sum_Ico_sub t (Nat.zero_le _), ht_idx v, ht0, sub_zero]
    rw [Finset.sum_congr rfl hv_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_boole]
    congr 2
    rw [← Set.ncard_coe_finset]
    congr 1; ext v; simp
  set P := Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2)
  have hedge_sum : (∑ p ∈ P, |g p.1 ^ 2 - g p.2 ^ 2|) =
      ∑ i ∈ Finset.range k,
        2 * (t (i + 1) - t i) * ((dirichletEdgeBoundary G (A i)).ncard : ℝ) := by
    have hp_eq : ∀ p ∈ P, |g p.1 ^ 2 - g p.2 ^ 2| =
        ∑ i ∈ Finset.range k,
          (t (i + 1) - t i) *
            (if s(p.1, p.2) ∈ dirichletEdgeBoundary G (A i) then (1 : ℝ) else 0) :=
      fun p hp ↦ by
        have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
        have hhi_le : max (idx p.1 : ℕ) (idx p.2 : ℕ) ≤ k :=
          max_le (Nat.lt_succ_iff.mp (idx p.1).isLt) (Nat.lt_succ_iff.mp (idx p.2).isLt)
        symm
        calc ∑ i ∈ Finset.range k,
              (t (i + 1) - t i) *
                (if s(p.1, p.2) ∈ dirichletEdgeBoundary G (A i) then (1 : ℝ) else 0)
            = ∑ i ∈ (Finset.range k).filter
                (fun i ↦ s(p.1, p.2) ∈ dirichletEdgeBoundary G (A i)), (t (i + 1) - t i) := by
              simp only [mul_ite, mul_one, mul_zero, Finset.sum_filter]
          _ = ∑ i ∈ Finset.Ico (min (idx p.1 : ℕ) (idx p.2 : ℕ))
                (max (idx p.1 : ℕ) (idx p.2 : ℕ)), (t (i + 1) - t i) := by
              refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext i
              simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
                mk_mem_dirichletEdgeBoundary_iff, hadj, true_and]
              refine ⟨fun ⟨hik, hiff⟩ ↦ ?_, fun ⟨hlo_i, hi_hi⟩ ↦ ?_⟩
              · rw [hmemA_iff i hik p.1, hmemA_iff i hik p.2] at hiff
                omega
              · have hik : i < k := lt_of_lt_of_le hi_hi hhi_le
                refine ⟨hik, ?_⟩
                rw [hmemA_iff i hik p.1, hmemA_iff i hik p.2]
                omega
          _ = |g p.1 ^ 2 - g p.2 ^ 2| := by
              rw [Finset.sum_Ico_sub t min_le_max]
              rcases le_total (idx p.1 : ℕ) (idx p.2 : ℕ) with h12 | h21
              · have hgle : g p.1 ^ 2 ≤ g p.2 ^ 2 := by
                  rw [← ht_idx p.1, ← ht_idx p.2]
                  exact ht_mono.monotoneOn (Nat.lt_succ_iff.mp (idx p.1).isLt)
                    (Nat.lt_succ_iff.mp (idx p.2).isLt) h12
                rw [min_eq_left h12, max_eq_right h12, ht_idx, ht_idx, abs_sub_comm,
                  abs_of_nonneg (sub_nonneg.mpr hgle)]
              · have hgle : g p.2 ^ 2 ≤ g p.1 ^ 2 := by
                  rw [← ht_idx p.1, ← ht_idx p.2]
                  exact ht_mono.monotoneOn (Nat.lt_succ_iff.mp (idx p.2).isLt)
                    (Nat.lt_succ_iff.mp (idx p.1).isLt) h21
                rw [min_eq_right h21, max_eq_left h21, ht_idx, ht_idx,
                  abs_of_nonneg (sub_nonneg.mpr hgle)]
    rw [Finset.sum_congr rfl hp_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum]
    have hsymm_fn : ∀ u v : V,
        (if s(u, v) ∈ dirichletEdgeBoundary G (A i) then (1 : ℝ) else 0) =
          if s(v, u) ∈ dirichletEdgeBoundary G (A i) then 1 else 0 :=
      fun u v ↦ by rw [Sym2.eq_swap]
    have hcount : (∑ p ∈ P, if s(p.1, p.2) ∈ dirichletEdgeBoundary G (A i) then (1 : ℝ) else 0) =
        2 * ((dirichletEdgeBoundary G (A i)).ncard : ℝ) := by
      rw [sum_adj_pairs_eq_two_mul_sum_edgeFinset G _ hsymm_fn]
      congr 1
      have hterm : ∀ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ if s(u, v) ∈ dirichletEdgeBoundary G (A i) then (1 : ℝ) else 0,
            hsymm_fn⟩ e =
          if e ∈ dirichletEdgeBoundary G (A i) then (1 : ℝ) else 0 := fun e _ ↦ by
        induction e using Sym2.ind with
        | _ x y => rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_boole, ← Set.ncard_coe_finset]
      congr 2
      ext e
      simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
    rw [hcount]
    ring
  rw [hval_sum, hedge_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hik : i < k := Finset.mem_range.mp hi
  have hti_pos : 0 < t (i + 1) := by
    rw [← ht0]
    exact ht_mono (Nat.zero_le k) hik (Nat.succ_pos i)
  have hdt_nonneg : 0 ≤ t (i + 1) - t i :=
    sub_nonneg.mpr (le_of_lt (ht_mono (Nat.le_of_lt hik) hik (Nat.lt_succ_self i)))
  have hAi_ne : (A i).Nonempty := by
    have hmem : (τ ⟨i + 1, Nat.succ_lt_succ hik⟩ : ℝ) ∈
        insert (0 : ℝ) (Finset.univ.image fun v : V ↦ g v ^ 2) := by
      rw [← hT_def]; exact (τ ⟨i + 1, Nat.succ_lt_succ hik⟩).2
    rcases Finset.mem_insert.mp hmem with h0 | himg
    · exfalso
      have : t (i + 1) = 0 := by simp [t, hik, h0]
      linarith
    · obtain ⟨v, -, hv⟩ := Finset.mem_image.mp himg
      refine ⟨v, ?_⟩
      change t (i + 1) ≤ g v ^ 2
      have : t (i + 1) = g v ^ 2 := by simp [t, hik, hv]
      linarith
  have hAi_disj : Disjoint (A i) S := Set.disjoint_left.mpr fun s hsA hsS ↦ by
    change t (i + 1) ≤ g s ^ 2 at hsA
    rw [hg_S s hsS, sq, mul_zero] at hsA
    linarith
  have hAi_card_pos : (0 : ℝ) < ((A i).ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr hAi_ne)
  have hbound : dirichletGraphCheeger G S * ((A i).ncard : ℝ) ≤
      ((dirichletEdgeBoundary G (A i)).ncard : ℝ) :=
    (le_div_iff₀ hAi_card_pos).mp (dirichletGraphCheeger_le_div hAi_ne hAi_disj)
  have hmul := mul_le_mul_of_nonneg_left hbound hdt_nonneg
  linarith

/-- Lower bound $h_S(G)^2 / (2 d) \le \lambda_S(G)$ of the unnormalized Fan Chung Dirichlet
Cheeger inequality on a finite graph $G$ with $V \setminus S \neq \emptyset$, $0 < d$, and vertex
degrees `(G.neighborSet v).ncard ≤ d`. -/
theorem dirichletGraphCheeger_sq_div_le_dirichletGraphSpectralGap_of_ncard (G : SimpleGraph V)
    [Finite V] {S : Set V} {d : ℕ} (hd : 0 < d) (hS : ∃ v : V, v ∉ S)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ d) :
    dirichletGraphCheeger G S ^ 2 / (2 * (d : ℝ)) ≤ dirichletGraphSpectralGap G S := by
  classical
  let _ := Fintype.ofFinite V
  refine le_dirichletGraphSpectralGap hS fun f hf0 ↦ ?_
  let g : V → ℝ := fun v ↦ |dirichletExtend S f v|
  have hg_nonneg : ∀ v, 0 ≤ g v := fun v ↦ abs_nonneg _
  have hg_S : ∀ s ∈ S, g s = 0 := fun s hs ↦ by simp [g, dirichletExtend_of_mem f hs]
  have hnorm_g : (∑ v : V, g v ^ 2) = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, tsum_fintype]
    calc (∑ v : V, g v ^ 2)
        = ∑ v ∈ Finset.univ.filter (· ∉ S), g v ^ 2 := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_).symm
          rw [Finset.mem_filter, not_and] at hv
          have hvS : v ∈ S := by_contra fun h ↦ hv (Finset.mem_univ v) h
          simp [hg_S v hvS]
      _ = ∑ u : {v : V // v ∉ S}, ⟪f u, f u⟫_ℝ := by
          refine Finset.sum_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun ⟨v, hv⟩ _ ↦ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩)
            fun v hv ↦ by
              have hv' : v ∉ S := (Finset.mem_filter.mp hv).2
              simp [g, dirichletExtend_of_notMem f hv', sq]
  set P := Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2)
  have hcoarea := coarea_dirichlet_lower_bound G g hg_S
  rw [hnorm_g] at hcoarea
  have hcs_eq : (∑ p ∈ P, |g p.1 ^ 2 - g p.2 ^ 2|) =
      ∑ p ∈ P, |g p.1 - g p.2| * (g p.1 + g p.2) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hfac : g p.1 ^ 2 - g p.2 ^ 2 = (g p.1 - g p.2) * (g p.1 + g p.2) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (hg_nonneg p.1) (hg_nonneg p.2))]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq P (fun p ↦ |g p.1 - g p.2|) (fun p ↦ g p.1 + g p.2)
  rw [← hcs_eq] at hcs
  have hdiff_le : (∑ p ∈ P, |g p.1 - g p.2| ^ 2) ≤ 2 * ⟪f, dirichletGraphLaplacian G S f⟫_ℝ := by
    rw [two_mul_inner_dirichletGraphLaplacian]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [← sq, ← sq_abs (dirichletExtend S f p.1 - dirichletExtend S f p.2)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_abs_sub_abs_le (dirichletExtend S f p.1) (dirichletExtend S f p.2)) 2
  have hsum_le : (∑ p ∈ P, (g p.1 + g p.2) ^ 2) ≤ 4 * (d : ℝ) * ‖f‖ ^ 2 := by
    have h2 : (∑ p ∈ P, (g p.1 + g p.2) ^ 2) ≤ ∑ p ∈ P, (2 * g p.1 ^ 2 + 2 * g p.2 ^ 2) :=
      Finset.sum_le_sum fun p _ ↦ by nlinarith [sq_nonneg (g p.1 - g p.2)]
    have hsplit : (∑ p ∈ P, (2 * g p.1 ^ 2 + 2 * g p.2 ^ 2)) =
        4 * ∑ u : V, (G.degree u : ℝ) * g u ^ 2 := by
      have hswap : (∑ p ∈ P, g p.2 ^ 2) = ∑ p ∈ P, g p.1 ^ 2 :=
        Finset.sum_bij (fun p _ ↦ (p.2, p.1))
          (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.symm⟩)
          (fun _ _ _ _ h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
          (fun p hp ↦ ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hp).2.symm⟩, Prod.eta p⟩)
          fun _ _ ↦ rfl
      have hdeg_sum : (∑ p ∈ P, g p.1 ^ 2) = ∑ u : V, (G.degree u : ℝ) * g u ^ 2 := by
        rw [← sum_neighborFinset_eq_sum_adj_pairs G (fun u _ ↦ g u ^ 2)]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hswap, hdeg_sum]
      ring
    have hdeg_le : (∑ u : V, (G.degree u : ℝ) * g u ^ 2) ≤ (d : ℝ) * ‖f‖ ^ 2 := by
      rw [← hnorm_g, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      have hu : G.degree u ≤ d := by simpa using hdeg u
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (sq_nonneg _)
    linarith
  have hcoarea_nonneg : 0 ≤ 2 * dirichletGraphCheeger G S * ‖f‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (dirichletGraphCheeger_nonneg G S)) (sq_nonneg _)
  have hsq_coarea : (2 * dirichletGraphCheeger G S * ‖f‖ ^ 2) ^ 2 ≤
      (∑ p ∈ P, |g p.1 ^ 2 - g p.2 ^ 2|) ^ 2 :=
    pow_le_pow_left₀ hcoarea_nonneg hcoarea 2
  have hsum_nonneg : 0 ≤ ∑ p ∈ P, (g p.1 + g p.2) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hquad_nonneg : 0 ≤ ⟪f, dirichletGraphLaplacian G S f⟫_ℝ := by
    rw [real_inner_comm]
    exact (isPositive_dirichletGraphLaplacian G S).inner_nonneg_left f
  have hprod : (∑ p ∈ P, |g p.1 - g p.2| ^ 2) * (∑ p ∈ P, (g p.1 + g p.2) ^ 2) ≤
      (2 * ⟪f, dirichletGraphLaplacian G S f⟫_ℝ) * (4 * (d : ℝ) * ‖f‖ ^ 2) :=
    mul_le_mul hdiff_le hsum_le hsum_nonneg (mul_nonneg (by positivity) hquad_nonneg)
  have hcomb : 4 * dirichletGraphCheeger G S ^ 2 * (‖f‖ ^ 2) ^ 2 ≤
      8 * (d : ℝ) * ⟪f, dirichletGraphLaplacian G S f⟫_ℝ * ‖f‖ ^ 2 := by
    nlinarith [hsq_coarea, hcs, hprod]
  have hfn_pos : 0 < ‖f‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf0)
  have hd_real_pos : 0 < 2 * (d : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hd)
  rw [div_le_div_iff₀ hd_real_pos hfn_pos]
  nlinarith

/-- Lower bound $h_S(G)^2 / (2 d) \le \lambda_S(G)$ of the unnormalized Fan Chung Dirichlet
Cheeger inequality in terms of `SimpleGraph.degree` ($0 < d$). -/
theorem dirichletGraphCheeger_sq_div_le_dirichletGraphSpectralGap (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {S : Set V} {d : ℕ} (hd : 0 < d) (hS : ∃ v : V, v ∉ S)
    (hdeg : ∀ v : V, G.degree v ≤ d) :
    dirichletGraphCheeger G S ^ 2 / (2 * (d : ℝ)) ≤ dirichletGraphSpectralGap G S :=
  dirichletGraphCheeger_sq_div_le_dirichletGraphSpectralGap_of_ncard G hd hS fun v ↦ by
    simpa using hdeg v

/-- Unnormalized Fan Chung Dirichlet Cheeger theorem under `Set.ncard` neighbor bounds on any
finite vertex type. -/
theorem fan_chung_unnormalized_dirichlet_cheeger_of_ncard (G : SimpleGraph V) [Finite V]
    {S : Set V} {m : ℕ} (hS : ∃ v : V, v ∉ S)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ m + 1) :
    dirichletGraphSpectralGap G S ≤ dirichletGraphCheeger G S ∧
      dirichletGraphCheeger G S ^ 2 / (2 * ((m : ℝ) + 1)) ≤ dirichletGraphSpectralGap G S :=
  ⟨dirichletGraphSpectralGap_le_dirichletGraphCheeger G hS,
    by simpa [Nat.cast_add, Nat.cast_one] using
      dirichletGraphCheeger_sq_div_le_dirichletGraphSpectralGap_of_ncard
        G (Nat.succ_pos m) hS hdeg⟩

/-- Unnormalized Fan Chung Dirichlet Cheeger theorem (Appendix A, lines 655–657): on any finite
simple graph $G$ with prescribed boundary vertex set $S$, $V \setminus S \neq \emptyset$, and
maximum vertex degree bounded above by $m + 1$,
$h_S(G) \ge \lambda_S(G) \ge h_S(G)^2 / (2(m + 1))$. -/
theorem fan_chung_unnormalized_dirichlet_cheeger (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {S : Set V} {m : ℕ} (hS : ∃ v : V, v ∉ S)
    (hdeg : ∀ v : V, G.degree v ≤ m + 1) :
    dirichletGraphSpectralGap G S ≤ dirichletGraphCheeger G S ∧
      dirichletGraphCheeger G S ^ 2 / (2 * ((m : ℝ) + 1)) ≤ dirichletGraphSpectralGap G S :=
  fan_chung_unnormalized_dirichlet_cheeger_of_ncard G hS fun v ↦ by simpa using hdeg v

end FanChungDirichletInequality

end Papers.arxiv_1209_5091
