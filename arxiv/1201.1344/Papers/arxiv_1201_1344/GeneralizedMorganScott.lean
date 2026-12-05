module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxuan Luo, "An Invariant of Algebraic
   Curves from the Pascal Theorem", arXiv:1201.1344 (v1), https://arxiv.org/abs/1201.1344.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1201_1344.MorganScottTriangulation

/-!
# Generalized Morgan-Scott Triangulations $\Delta_{MS}^\mu$: Configurations and Conformality

This module formalizes under standard Lean axioms the generalized Morgan-Scott triangulations
$\Delta_{MS}^\mu$ ($\mu \ge 1$, with $3\mu + 4$ triangles), their triangle indexing, outer-ray
pencil decompositions, pairwise intersection geometry, conformality, and outer-triangle domain
coverage, following Appendix 5.1 of Zhongxuan Luo, *"An Invariant of Algebraic Curves from the
Pascal Theorem"* (`arXiv:1201.1344v1`). The smoothing-cofactor isomorphism, singularity dichotomies
for $S_2^1(\Delta_{MS})$ and $S_{\mu+1}^\mu(\Delta_{MS}^\mu)$, and concrete rational-coordinate
witnesses live in `Papers.arxiv_1201_1344.GeneralizedMorganScottSingularity`.

## Main declarations

- Indexing and configurations: `MSTriIdx`, `MSTriIdx.equivFin`, `instFintypeMSTriIdx`,
  `card_msTriIdx`, `sum_msTriIdx`, `GeneralizedMorganScottConfig`, `rot`, `rotIdx`,
  `ptC`/`ptA`/`ptB`, `lC`/`lA`/`lB`, `aC`/`bC`/`aA`/`bA`/`aB`/`bB`, `lC_eq`/`lA_eq`/`lB_eq`,
  `pairwise_ratio_C`/`pairwise_ratio_A`/`pairwise_ratio_B`.
- Triangulation geometry and coverage: `triangles`, `isConformalTriangulation`, `triDomain_eq`,
  and pairwise triangle intersection theorems used by the cofactor isomorphism.

## Source correspondence

- Generalized triangulation $\Delta_{MS}^\mu$
  (`Invariant_Luo_Final.tex`, lines 912–949):
  `GeneralizedMorganScottConfig`, `triangles`, `isConformalTriangulation`, `triDomain_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1201_1344

open Finset MvPolynomial Set SimplexSpline

private abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Triangle Indexing and Generalized Morgan-Scott Configurations -/

section ConfigAndRays

/-- Index type for the `3 * μ + 4` triangles of the generalized Morgan-Scott triangulation
$\Delta_{MS}^\mu$. -/
inductive MSTriIdx (μ : ℕ) : Type
  /-- Central inner triangle `(a, b, c)`. -/
  | inner
  /-- Corner triangle `(A, c, b)` at outer vertex `A`. -/
  | cornerC
  /-- Corner triangle `(B, a, c)` at outer vertex `B`. -/
  | cornerA
  /-- Corner triangle `(C, b, a)` at outer vertex `C`. -/
  | cornerB
  /-- Sub-triangle `i` of the fan at `c` subdividing `(A, B, c)`. -/
  | fanC (i : Fin μ)
  /-- Sub-triangle `j` of the fan at `a` subdividing `(B, C, a)`. -/
  | fanA (j : Fin μ)
  /-- Sub-triangle `r` of the fan at `b` subdividing `(C, A, b)`. -/
  | fanB (r : Fin μ)
  deriving DecidableEq

/-- Explicit equivalence between `MSTriIdx μ` and `Fin (3 * μ + 4)`. -/
def MSTriIdx.equivFin (μ : ℕ) : MSTriIdx μ ≃ Fin (3 * μ + 4) where
  toFun
    | .inner => ⟨0, by omega⟩ | .cornerC => ⟨1, by omega⟩
    | .cornerA => ⟨2, by omega⟩ | .cornerB => ⟨3, by omega⟩
    | .fanC i => ⟨4 + i.1, by omega⟩ | .fanA j => ⟨4 + μ + j.1, by omega⟩
    | .fanB r => ⟨4 + 2 * μ + r.1, by omega⟩
  invFun k :=
    if h0 : k.1 = 0 then .inner else if h1 : k.1 = 1 then .cornerC
    else if h2 : k.1 = 2 then .cornerA else if h3 : k.1 = 3 then .cornerB
    else if h4 : k.1 < 4 + μ then .fanC ⟨k.1 - 4, by omega⟩
    else if h5 : k.1 < 4 + 2 * μ then .fanA ⟨k.1 - (4 + μ), by omega⟩
    else .fanB ⟨k.1 - (4 + 2 * μ), by omega⟩
  left_inv t := by
    cases t with
    | inner | cornerC | cornerA | cornerB => simp
    | fanC i | fanA i | fanB i =>
      have hi := i.2; dsimp only
      split_ifs <;> first | omega | (congr 1; apply Fin.ext; dsimp only; omega)
  right_inv k := by
    have hk := k.2; dsimp only; split_ifs <;> (apply Fin.ext; dsimp only; omega)

/-- Evaluation of `MSTriIdx.equivFin` on `.inner`. -/
@[simp] theorem MSTriIdx.equivFin_inner (μ : ℕ) :
    MSTriIdx.equivFin μ .inner = ⟨0, by omega⟩ := by rfl
/-- Evaluation of `MSTriIdx.equivFin` on `.cornerC`. -/
@[simp] theorem MSTriIdx.equivFin_cornerC (μ : ℕ) :
    MSTriIdx.equivFin μ .cornerC = ⟨1, by omega⟩ := by rfl
/-- Evaluation of `MSTriIdx.equivFin` on `.cornerA`. -/
@[simp] theorem MSTriIdx.equivFin_cornerA (μ : ℕ) :
    MSTriIdx.equivFin μ .cornerA = ⟨2, by omega⟩ := by rfl
/-- Evaluation of `MSTriIdx.equivFin` on `.cornerB`. -/
@[simp] theorem MSTriIdx.equivFin_cornerB (μ : ℕ) :
    MSTriIdx.equivFin μ .cornerB = ⟨3, by omega⟩ := by rfl
/-- Evaluation of `MSTriIdx.equivFin` on `.fanC i`. -/
@[simp] theorem MSTriIdx.equivFin_fanC (μ : ℕ) (i : Fin μ) :
    MSTriIdx.equivFin μ (.fanC i) = ⟨4 + i.1, by omega⟩ := by rfl
/-- Evaluation of `MSTriIdx.equivFin` on `.fanA j`. -/
@[simp] theorem MSTriIdx.equivFin_fanA (μ : ℕ) (j : Fin μ) :
    MSTriIdx.equivFin μ (.fanA j) = ⟨4 + μ + j.1, by omega⟩ := by rfl
/-- Evaluation of `MSTriIdx.equivFin` on `.fanB r`. -/
@[simp] theorem MSTriIdx.equivFin_fanB (μ : ℕ) (r : Fin μ) :
    MSTriIdx.equivFin μ (.fanB r) = ⟨4 + 2 * μ + r.1, by omega⟩ := by rfl

/-- `Fintype` instance on `MSTriIdx μ` via `MSTriIdx.equivFin μ`. -/
instance instFintypeMSTriIdx (μ : ℕ) : Fintype (MSTriIdx μ) :=
  Fintype.ofEquiv (Fin (3 * μ + 4)) (MSTriIdx.equivFin μ).symm

/-- `MSTriIdx μ` has cardinality `3 * μ + 4`. -/
theorem card_msTriIdx (μ : ℕ) : Fintype.card (MSTriIdx μ) = 3 * μ + 4 := by
  rw [Fintype.card_congr (MSTriIdx.equivFin μ), Fintype.card_fin]

private def msTriIdxEquivSum (μ : ℕ) : MSTriIdx μ ≃ (Fin 4 ⊕ Fin μ) ⊕ (Fin μ ⊕ Fin μ) where
  toFun
    | .inner => .inl (.inl 0) | .cornerC => .inl (.inl 1)
    | .cornerA => .inl (.inl 2) | .cornerB => .inl (.inl 3)
    | .fanC i => .inl (.inr i) | .fanA j => .inr (.inl j) | .fanB r => .inr (.inr r)
  invFun
    | .inl (.inl 0) => .inner | .inl (.inl 1) => .cornerC
    | .inl (.inl 2) => .cornerA | .inl (.inl 3) => .cornerB
    | .inl (.inr i) => .fanC i | .inr (.inl j) => .fanA j | .inr (.inr r) => .fanB r
  left_inv t := by cases t <;> rfl
  right_inv
    | .inl (.inl k) => by fin_cases k <;> rfl
    | .inl (.inr _) | .inr (.inl _) | .inr (.inr _) => rfl

/-- Decomposition of a sum over `MSTriIdx μ` into its four core triangles and three fans. -/
theorem sum_msTriIdx {M : Type*} [AddCommMonoid M] {μ : ℕ} (f : MSTriIdx μ → M) :
    ∑ t : MSTriIdx μ, f t =
      f .inner + f .cornerC + f .cornerA + f .cornerB +
        (∑ i : Fin μ, f (.fanC i)) + (∑ j : Fin μ, f (.fanA j)) + (∑ r : Fin μ, f (.fanB r)) := by
  rw [Fintype.sum_equiv (msTriIdxEquivSum μ) f (fun x ↦ f ((msTriIdxEquivSum μ).symm x))
    (fun t ↦ by simp)]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_four, msTriIdxEquivSum, Equiv.coe_fn_symm_mk,
    add_assoc]

/-- A generalized Morgan-Scott configuration $\Delta_{MS}^\mu$ ($\mu \ge 1$) subdividing each of
the three outer edges `AB`, `BC`, `CA` of a base `MorganScottConfig` into `μ` segments and
connecting the subdivision points to the opposite inner vertices `c`, `a`, `b` in general position.
-/
structure GeneralizedMorganScottConfig (μ : ℕ) where
  /-- Subdivision parameter `μ ≥ 1`. -/
  hμ : 1 ≤ μ
  /-- Underlying 7-triangle Morgan-Scott configuration. -/
  base : MorganScottConfig
  /-- Strictly increasing subdivision parameters along `AB` from `0` to `1`. -/
  tC : Fin (μ + 1) → ℝ
  /-- Strictly increasing subdivision parameters along `BC` from `0` to `1`. -/
  tA : Fin (μ + 1) → ℝ
  /-- Strictly increasing subdivision parameters along `CA` from `0` to `1`. -/
  tB : Fin (μ + 1) → ℝ
  /-- Initial parameter along `AB` is `0`. -/
  htC_zero : tC 0 = 0
  /-- Terminal parameter along `AB` is `1`. -/
  htC_last : tC (Fin.last μ) = 1
  /-- Strict monotonicity of subdivision parameters along `AB`. -/
  htC_mono : StrictMono tC
  /-- Initial parameter along `BC` is `0`. -/
  htA_zero : tA 0 = 0
  /-- Terminal parameter along `BC` is `1`. -/
  htA_last : tA (Fin.last μ) = 1
  /-- Strict monotonicity of subdivision parameters along `BC`. -/
  htA_mono : StrictMono tA
  /-- Initial parameter along `CA` is `0`. -/
  htB_zero : tB 0 = 0
  /-- Terminal parameter along `CA` is `1`. -/
  htB_last : tB (Fin.last μ) = 1
  /-- Strict monotonicity of subdivision parameters along `CA`. -/
  htB_mono : StrictMono tB
  /-- General position: no subdivision point on `AB` lies on extended sideline `ca`. -/
  hC_ca : ∀ i, signedArea base.c ((1 - tC i) • base.A + tC i • base.B) base.a ≠ 0
  /-- General position: no subdivision point on `AB` lies on extended sideline `bc`. -/
  hC_bc : ∀ i, signedArea base.c ((1 - tC i) • base.A + tC i • base.B) base.b ≠ 0
  /-- General position: no subdivision point on `BC` lies on extended sideline `ab`. -/
  hA_ab : ∀ j, signedArea base.a ((1 - tA j) • base.B + tA j • base.C) base.b ≠ 0
  /-- General position: no subdivision point on `BC` lies on extended sideline `ca`. -/
  hA_ca : ∀ j, signedArea base.a ((1 - tA j) • base.B + tA j • base.C) base.c ≠ 0
  /-- General position: no subdivision point on `CA` lies on extended sideline `bc`. -/
  hB_bc : ∀ r, signedArea base.b ((1 - tB r) • base.C + tB r • base.A) base.c ≠ 0
  /-- General position: no subdivision point on `CA` lies on extended sideline `ab`. -/
  hB_ab : ∀ r, signedArea base.b ((1 - tB r) • base.C + tB r • base.A) base.a ≠ 0

namespace GeneralizedMorganScottConfig

variable {μ : ℕ} (G : GeneralizedMorganScottConfig μ)

/-- Cyclic 3-fold rotation of a generalized Morgan-Scott configuration. -/
@[expose] noncomputable def rot : GeneralizedMorganScottConfig μ where
  hμ := G.hμ; base := G.base.rot; tC := G.tA; tA := G.tB; tB := G.tC
  htC_zero := G.htA_zero; htC_last := G.htA_last; htC_mono := G.htA_mono
  htA_zero := G.htB_zero; htA_last := G.htB_last; htA_mono := G.htB_mono
  htB_zero := G.htC_zero; htB_last := G.htC_last; htB_mono := G.htC_mono
  hC_ca := G.hA_ab; hC_bc := G.hA_ca; hA_ab := G.hB_bc
  hA_ca := G.hB_ab; hB_bc := G.hC_ca; hB_ab := G.hC_bc

/-- The `i`-th subdivision point along outer edge `AB` (`ptC 0 = A`, `ptC (Fin.last μ) = B`). -/
noncomputable def ptC (i : Fin (μ + 1)) : EuclideanSpace ℝ (Fin 2) :=
  (1 - G.tC i) • G.base.A + G.tC i • G.base.B
/-- Definitional unfolding of `ptC`. -/
theorem ptC_def (i : Fin (μ + 1)) : G.ptC i = (1 - G.tC i) • G.base.A + G.tC i • G.base.B := by rfl

/-- The `j`-th subdivision point along outer edge `BC` (`ptA 0 = B`, `ptA (Fin.last μ) = C`). -/
noncomputable def ptA (j : Fin (μ + 1)) : EuclideanSpace ℝ (Fin 2) :=
  (1 - G.tA j) • G.base.B + G.tA j • G.base.C
/-- Definitional unfolding of `ptA`. -/
theorem ptA_def (j : Fin (μ + 1)) : G.ptA j = (1 - G.tA j) • G.base.B + G.tA j • G.base.C := by rfl

/-- The `r`-th subdivision point along outer edge `CA` (`ptB 0 = C`, `ptB (Fin.last μ) = A`). -/
noncomputable def ptB (r : Fin (μ + 1)) : EuclideanSpace ℝ (Fin 2) :=
  (1 - G.tB r) • G.base.C + G.tB r • G.base.A
/-- Definitional unfolding of `ptB`. -/
theorem ptB_def (r : Fin (μ + 1)) : G.ptB r = (1 - G.tB r) • G.base.C + G.tB r • G.base.A := by rfl

/-- The initial subdivision point along `AB` is `A`. -/
@[simp] theorem ptC_zero : G.ptC 0 = G.base.A := by simp [ptC_def, G.htC_zero]
/-- The terminal subdivision point along `AB` is `B`. -/
@[simp] theorem ptC_last : G.ptC (Fin.last μ) = G.base.B := by simp [ptC_def, G.htC_last]
/-- The initial subdivision point along `BC` is `B`. -/
@[simp] theorem ptA_zero : G.ptA 0 = G.base.B := by simp [ptA_def, G.htA_zero]
/-- The terminal subdivision point along `BC` is `C`. -/
@[simp] theorem ptA_last : G.ptA (Fin.last μ) = G.base.C := by simp [ptA_def, G.htA_last]
/-- The initial subdivision point along `CA` is `C`. -/
@[simp] theorem ptB_zero : G.ptB 0 = G.base.C := by simp [ptB_def, G.htB_zero]
/-- The terminal subdivision point along `CA` is `A`. -/
@[simp] theorem ptB_last : G.ptB (Fin.last μ) = G.base.A := by simp [ptB_def, G.htB_last]

/-- Outer ray functional `lC i = lineFunctional c (ptC i)` radiating from `c`. -/
noncomputable def lC (i : Fin (μ + 1)) : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  lineFunctional G.base.c (G.ptC i)
/-- Definitional unfolding of `lC`. -/
theorem lC_def (i : Fin (μ + 1)) : G.lC i = lineFunctional G.base.c (G.ptC i) := by rfl

/-- Outer ray functional `lA j = lineFunctional a (ptA j)` radiating from `a`. -/
noncomputable def lA (j : Fin (μ + 1)) : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  lineFunctional G.base.a (G.ptA j)
/-- Definitional unfolding of `lA`. -/
theorem lA_def (j : Fin (μ + 1)) : G.lA j = lineFunctional G.base.a (G.ptA j) := by rfl

/-- Outer ray functional `lB r = lineFunctional b (ptB r)` radiating from `b`. -/
noncomputable def lB (r : Fin (μ + 1)) : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  lineFunctional G.base.b (G.ptB r)
/-- Definitional unfolding of `lB`. -/
theorem lB_def (r : Fin (μ + 1)) : G.lB r = lineFunctional G.base.b (G.ptB r) := by rfl

/-- Pencil coefficient `aC i` in `lC i = aC i • u + bC i • v`. -/
noncomputable def aC (i : Fin (μ + 1)) : ℝ :=
  signedArea G.base.c (G.ptC i) G.base.a / signedArea G.base.a G.base.b G.base.c
/-- Definitional unfolding of `aC`. -/
theorem aC_def (i : Fin (μ + 1)) :
    G.aC i = signedArea G.base.c (G.ptC i) G.base.a / signedArea G.base.a G.base.b G.base.c := by
  rfl

/-- Pencil coefficient `bC i` in `lC i = aC i • u + bC i • v`. -/
noncomputable def bC (i : Fin (μ + 1)) : ℝ :=
  signedArea G.base.c (G.ptC i) G.base.b / signedArea G.base.a G.base.b G.base.c
/-- Definitional unfolding of `bC`. -/
theorem bC_def (i : Fin (μ + 1)) :
    G.bC i = signedArea G.base.c (G.ptC i) G.base.b / signedArea G.base.a G.base.b G.base.c := by
  rfl

/-- Pencil coefficient `aA j` in `lA j = aA j • v + bA j • w`. -/
noncomputable def aA (j : Fin (μ + 1)) : ℝ :=
  signedArea G.base.a (G.ptA j) G.base.b / signedArea G.base.a G.base.b G.base.c
/-- Definitional unfolding of `aA`. -/
theorem aA_def (j : Fin (μ + 1)) :
    G.aA j = signedArea G.base.a (G.ptA j) G.base.b / signedArea G.base.a G.base.b G.base.c := by
  rfl

/-- Pencil coefficient `bA j` in `lA j = aA j • v + bA j • w`. -/
noncomputable def bA (j : Fin (μ + 1)) : ℝ :=
  signedArea G.base.a (G.ptA j) G.base.c / signedArea G.base.a G.base.b G.base.c
/-- Definitional unfolding of `bA`. -/
theorem bA_def (j : Fin (μ + 1)) :
    G.bA j = signedArea G.base.a (G.ptA j) G.base.c / signedArea G.base.a G.base.b G.base.c := by
  rfl

/-- Pencil coefficient `aB r` in `lB r = aB r • w + bB r • u`. -/
noncomputable def aB (r : Fin (μ + 1)) : ℝ :=
  signedArea G.base.b (G.ptB r) G.base.c / signedArea G.base.a G.base.b G.base.c
/-- Definitional unfolding of `aB`. -/
theorem aB_def (r : Fin (μ + 1)) :
    G.aB r = signedArea G.base.b (G.ptB r) G.base.c / signedArea G.base.a G.base.b G.base.c := by
  rfl

/-- Pencil coefficient `bB r` in `lB r = aB r • w + bB r • u`. -/
noncomputable def bB (r : Fin (μ + 1)) : ℝ :=
  signedArea G.base.b (G.ptB r) G.base.a / signedArea G.base.a G.base.b G.base.c
/-- Definitional unfolding of `bB`. -/
theorem bB_def (r : Fin (μ + 1)) :
    G.bB r = signedArea G.base.b (G.ptB r) G.base.a / signedArea G.base.a G.base.b G.base.c := by
  rfl

/-- Cyclic rotation sends the `c`-fan ray `lC i` to the `a`-fan ray `lA i`. -/
theorem rot_lC (i : Fin (μ + 1)) : G.rot.lC i = G.lA i := by
  rw [lC_def, lA_def, ptC_def, ptA_def]; rfl
/-- Double cyclic rotation sends the `c`-fan ray `lC r` to the `b`-fan ray `lB r`. -/
theorem rot2_lC (r : Fin (μ + 1)) : G.rot.rot.lC r = G.lB r := by
  rw [lC_def, lB_def, ptC_def, ptB_def]; rfl
/-- Cyclic rotation sends the `a`-fan ray `lA r` to the `b`-fan ray `lB r`. -/
theorem rot_lA (r : Fin (μ + 1)) : G.rot.lA r = G.lB r := by
  rw [lA_def, lB_def, ptA_def, ptB_def]; rfl
/-- Double cyclic rotation sends the `a`-fan ray `lA i` to the `c`-fan ray `lC i`. -/
theorem rot2_lA (i : Fin (μ + 1)) : G.rot.rot.lA i = G.lC i := by
  rw [lA_def, lC_def, ptA_def, ptC_def]; rfl
/-- Cyclic rotation sends the inner edge functional `u` to `v`. -/
theorem rot_base_u : G.rot.base.u = G.base.v := rfl
/-- Double cyclic rotation sends the inner edge functional `u` to `w`. -/
theorem rot2_base_u : G.rot.rot.base.u = G.base.w := rfl

private lemma rot_aC (j : Fin (μ + 1)) : G.rot.aC j = G.aA j := by
  rw [aC_def, aA_def]; exact congrArg (_ / ·) (signedArea_cycle ..)
private lemma rot_bC (j : Fin (μ + 1)) : G.rot.bC j = G.bA j := by
  rw [bC_def, bA_def]; exact congrArg (_ / ·) (signedArea_cycle ..)
private lemma rot2_aC (r : Fin (μ + 1)) : G.rot.rot.aC r = G.aB r := by
  rw [aC_def, aB_def]
  have h : signedArea G.base.c G.base.a G.base.b = signedArea G.base.a G.base.b G.base.c := by
    rw [signedArea_cycle, signedArea_cycle]
  exact congrArg (_ / ·) h
private lemma rot2_bC (r : Fin (μ + 1)) : G.rot.rot.bC r = G.bB r := by
  rw [bC_def, bB_def]
  have h : signedArea G.base.c G.base.a G.base.b = signedArea G.base.a G.base.b G.base.c := by
    rw [signedArea_cycle, signedArea_cycle]
  exact congrArg (_ / ·) h

private lemma signedArea_ptC_ptC_c (i j : Fin (μ + 1)) :
    signedArea (G.ptC i) (G.ptC j) G.base.c =
      (G.tC j - G.tC i) * signedArea G.base.A G.base.B G.base.c := by
  simp only [ptC_def, signedArea_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma lC_apply_ptC (i j : Fin (μ + 1)) :
    G.lC i (G.ptC j) = (G.tC j - G.tC i) * signedArea G.base.A G.base.B G.base.c := by
  rw [lC_def, lineFunctional_apply, ← signedArea_cycle, G.signedArea_ptC_ptC_c]

/-- Pencil decomposition `lC i = aC i • u + bC i • v` at inner vertex `c`. -/
theorem lC_eq (i : Fin (μ + 1)) : G.lC i = G.aC i • G.base.u + G.bC i • G.base.v := by
  rw [lC_def, aC_def, bC_def]
  exact MorganScottConfig.pencil_decomp_gen G.base.a G.base.b G.base.c (G.ptC i) G.base.habc.ne'
/-- Pencil decomposition `lA j = aA j • v + bA j • w` at inner vertex `a`. -/
theorem lA_eq (j : Fin (μ + 1)) : G.lA j = G.aA j • G.base.v + G.bA j • G.base.w := by
  rw [← G.rot_lC j, ← G.rot_aC j, ← G.rot_bC j]; exact G.rot.lC_eq j
/-- Pencil decomposition `lB r = aB r • w + bB r • u` at inner vertex `b`. -/
theorem lB_eq (r : Fin (μ + 1)) : G.lB r = G.aB r • G.base.w + G.bB r • G.base.u := by
  rw [← G.rot2_lC r, ← G.rot2_aC r, ← G.rot2_bC r]; exact G.rot.rot.lC_eq r

/-- Pencil coefficient `aC i` is nonzero. -/
theorem aC_ne_zero (i : Fin (μ + 1)) : G.aC i ≠ 0 := by
  rw [aC_def, ptC_def]; exact div_ne_zero (G.hC_ca i) G.base.habc.ne'
/-- Pencil coefficient `bC i` is nonzero. -/
theorem bC_ne_zero (i : Fin (μ + 1)) : G.bC i ≠ 0 := by
  rw [bC_def, ptC_def]; exact div_ne_zero (G.hC_bc i) G.base.habc.ne'
/-- Pencil coefficient `aA j` is nonzero. -/
theorem aA_ne_zero (j : Fin (μ + 1)) : G.aA j ≠ 0 := G.rot_aC j ▸ G.rot.aC_ne_zero j
/-- Pencil coefficient `bA j` is nonzero. -/
theorem bA_ne_zero (j : Fin (μ + 1)) : G.bA j ≠ 0 := G.rot_bC j ▸ G.rot.bC_ne_zero j
/-- Pencil coefficient `aB r` is nonzero. -/
theorem aB_ne_zero (r : Fin (μ + 1)) : G.aB r ≠ 0 := G.rot2_aC r ▸ G.rot.rot.aC_ne_zero r
/-- Pencil coefficient `bB r` is nonzero. -/
theorem bB_ne_zero (r : Fin (μ + 1)) : G.bB r ≠ 0 := G.rot2_bC r ▸ G.rot.rot.bC_ne_zero r

/-- The outer rays radiating from `c` have pairwise distinct pencil ratios `bC i / aC i`. -/
theorem pairwise_ratio_C : Pairwise fun i j ↦ G.bC i / G.aC i ≠ G.bC j / G.aC j := fun i j hij ↦ by
  dsimp only; rw [aC_def, bC_def, aC_def, bC_def]
  exact MorganScottConfig.pencil_ratio_ne G.base.habc
    (by rw [G.signedArea_ptC_ptC_c]
        exact mul_ne_zero (sub_ne_zero.mpr (G.htC_mono.injective.ne hij.symm)) G.base.hABc.ne')
    (G.hC_ca i) (G.hC_ca j)

/-- The outer rays radiating from `a` have pairwise distinct pencil ratios `bA j / aA j`. -/
theorem pairwise_ratio_A : Pairwise fun i j ↦ G.bA i / G.aA i ≠ G.bA j / G.aA j := fun i j hij ↦ by
  dsimp only; rw [← G.rot_aC i, ← G.rot_bC i, ← G.rot_aC j, ← G.rot_bC j]
  exact G.rot.pairwise_ratio_C hij

/-- The outer rays radiating from `b` have pairwise distinct pencil ratios `bB r / aB r`. -/
theorem pairwise_ratio_B : Pairwise fun i j ↦ G.bB i / G.aB i ≠ G.bB j / G.aB j := fun i j hij ↦ by
  dsimp only; rw [← G.rot2_aC i, ← G.rot2_bC i, ← G.rot2_aC j, ← G.rot2_bC j]
  exact G.rot.rot.pairwise_ratio_C hij

/-! ### 2. Conformal Triangulation $\Delta_{MS}^\mu$ and Domain Coverage -/

/-- Each fan sub-triangle `(ptC i.castSucc, ptC i.succ, c)` is positively oriented. -/
theorem fanC_pos (i : Fin μ) : 0 < signedArea (G.ptC i.castSucc) (G.ptC i.succ) G.base.c := by
  rw [G.signedArea_ptC_ptC_c]
  exact mul_pos (sub_pos.mpr (G.htC_mono i.castSucc_lt_succ)) G.base.hABc
/-- Each fan sub-triangle `(ptA j.castSucc, ptA j.succ, a)` is positively oriented. -/
theorem fanA_pos (j : Fin μ) : 0 < signedArea (G.ptA j.castSucc) (G.ptA j.succ) G.base.a :=
  G.rot.fanC_pos j
/-- Each fan sub-triangle `(ptB r.castSucc, ptB r.succ, b)` is positively oriented. -/
theorem fanB_pos (r : Fin μ) : 0 < signedArea (G.ptB r.castSucc) (G.ptB r.succ) G.base.b :=
  G.rot.rot.fanC_pos r

/-- The `3 * μ + 4` positively oriented planar triangles of $\Delta_{MS}^\mu$. -/
noncomputable def triangles : MSTriIdx μ → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))
  | .inner => G.base.triangles 0 | .cornerC => G.base.triangles 1
  | .cornerA => G.base.triangles 2 | .cornerB => G.base.triangles 3
  | .fanC i => mkTriangle (G.ptC i.castSucc) (G.ptC i.succ) G.base.c (G.fanC_pos i)
  | .fanA j => mkTriangle (G.ptA j.castSucc) (G.ptA j.succ) G.base.a (G.fanA_pos j)
  | .fanB r => mkTriangle (G.ptB r.castSucc) (G.ptB r.succ) G.base.b (G.fanB_pos r)

/-- Evaluation of `triangles` on `.inner`. -/
theorem triangles_inner : G.triangles .inner = G.base.triangles 0 := by rfl
/-- Evaluation of `triangles` on `.cornerC`. -/
theorem triangles_cornerC : G.triangles .cornerC = G.base.triangles 1 := by rfl
/-- Evaluation of `triangles` on `.cornerA`. -/
theorem triangles_cornerA : G.triangles .cornerA = G.base.triangles 2 := by rfl
/-- Evaluation of `triangles` on `.cornerB`. -/
theorem triangles_cornerB : G.triangles .cornerB = G.base.triangles 3 := by rfl
/-- Evaluation of `triangles` on `.fanC i`. -/
theorem triangles_fanC (i : Fin μ) :
    G.triangles (.fanC i) = mkTriangle (G.ptC i.castSucc) (G.ptC i.succ) G.base.c (G.fanC_pos i) :=
  by rfl
/-- Evaluation of `triangles` on `.fanA j`. -/
theorem triangles_fanA (j : Fin μ) :
    G.triangles (.fanA j) = mkTriangle (G.ptA j.castSucc) (G.ptA j.succ) G.base.a (G.fanA_pos j) :=
  by rfl
/-- Evaluation of `triangles` on `.fanB r`. -/
theorem triangles_fanB (r : Fin μ) :
    G.triangles (.fanB r) = mkTriangle (G.ptB r.castSucc) (G.ptB r.succ) G.base.b (G.fanB_pos r) :=
  by rfl

/-- Cyclic 3-fold permutation of triangle indices in `MSTriIdx μ`. -/
def rotIdx : MSTriIdx μ → MSTriIdx μ
  | .inner => .inner | .cornerC => .cornerA | .cornerA => .cornerB | .cornerB => .cornerC
  | .fanC i => .fanA i | .fanA j => .fanB j | .fanB r => .fanC r

/-- `rotIdx` fixes `.inner`. -/
@[simp] theorem rotIdx_inner : rotIdx (.inner : MSTriIdx μ) = .inner := by rfl
/-- `rotIdx` sends `.cornerC` to `.cornerA`. -/
@[simp] theorem rotIdx_cornerC : rotIdx (.cornerC : MSTriIdx μ) = .cornerA := by rfl
/-- `rotIdx` sends `.cornerA` to `.cornerB`. -/
@[simp] theorem rotIdx_cornerA : rotIdx (.cornerA : MSTriIdx μ) = .cornerB := by rfl
/-- `rotIdx` sends `.cornerB` to `.cornerC`. -/
@[simp] theorem rotIdx_cornerB : rotIdx (.cornerB : MSTriIdx μ) = .cornerC := by rfl
/-- `rotIdx` sends `.fanC i` to `.fanA i`. -/
@[simp] theorem rotIdx_fanC (i : Fin μ) : rotIdx (.fanC i) = .fanA i := by rfl
/-- `rotIdx` sends `.fanA j` to `.fanB j`. -/
@[simp] theorem rotIdx_fanA (j : Fin μ) : rotIdx (.fanA j) = .fanB j := by rfl
/-- `rotIdx` sends `.fanB r` to `.fanC r`. -/
@[simp] theorem rotIdx_fanB (r : Fin μ) : rotIdx (.fanB r) = .fanC r := by rfl

/-- Rotating a configuration permutes the closed simplices of its triangles by `rotIdx`. -/
theorem rot_triangles_closedSimplex (t : MSTriIdx μ) :
    (G.rot.triangles t).closedSimplex = (G.triangles (rotIdx t)).closedSimplex := by
  cases t with
  | inner => exact (mkTriangle_closedSimplex_cycle G.base.habc
      (by rw [signedArea_cycle]; exact G.base.habc)).symm
  | cornerC | cornerA | cornerB | fanC _ | fanA _ | fanB _ => rfl

private lemma rot_triangles_triVertexSet (t : MSTriIdx μ) :
    triVertexSet (G.rot.triangles t) = triVertexSet (G.triangles (rotIdx t)) := by
  cases t with
  | inner =>
    ext x; simp only [triangles_inner, rotIdx_inner, mem_triVertexSet_iff]
    change x = G.base.b ∨ x = G.base.c ∨ x = G.base.a ↔
      x = G.base.a ∨ x = G.base.b ∨ x = G.base.c; tauto
  | cornerC | cornerA | cornerB | fanC _ | fanA _ | fanB _ => rfl

private lemma rot_triangles_triEdgeSet (t : MSTriIdx μ) :
    triEdgeSet (G.rot.triangles t) = triEdgeSet (G.triangles (rotIdx t)) := by
  cases t with
  | inner =>
    ext e; simp only [triangles_inner, rotIdx_inner, mem_triEdgeSet_iff]
    change e = s(G.base.b, G.base.c) ∨ e = s(G.base.c, G.base.a) ∨ e = s(G.base.a, G.base.b) ↔
      e = s(G.base.a, G.base.b) ∨ e = s(G.base.b, G.base.c) ∨ e = s(G.base.c, G.base.a); tauto
  | cornerC | cornerA | cornerB | fanC _ | fanA _ | fanB _ => rfl

private lemma rot_transfer {t₁ t₂ : MSTriIdx μ}
    (h : PairConf G.rot.triangles t₁ t₂) : PairConf G.triangles (rotIdx t₁) (rotIdx t₂) := by
  simpa only [pairConf_def, rot_triangles_closedSimplex, rot_triangles_triVertexSet,
    rot_triangles_triEdgeSet] using h

private lemma fanC_subset_base4 (i : Fin μ) :
    (G.triangles (.fanC i)).closedSimplex ⊆ (G.base.triangles 4).closedSimplex := by
  have hmem (k : Fin (μ + 1)) : G.ptC k ∈ (G.base.triangles 4).closedSimplex := by
    rw [ptC_def]
    exact (G.base.triangles 4).convex_closedSimplex ((G.base.triangles 4).point_mem_closedSimplex 0)
      ((G.base.triangles 4).point_mem_closedSimplex 1)
      (sub_nonneg.mpr (G.htC_last ▸ G.htC_mono.monotone (Fin.le_last k)))
      (G.htC_zero ▸ G.htC_mono.monotone (Fin.zero_le k)) (sub_add_cancel _ _)
  rw [triangles_fanC, Affine.Simplex.closedSimplex_def]
  refine convexHull_min (fun x ⟨k, hk⟩ ↦ hk ▸ ?_) (G.base.triangles 4).convex_closedSimplex
  fin_cases k
  · simpa only [Fin.zero_eta, mkTriangle_points_zero] using hmem i.castSucc
  · simpa only [Fin.mk_one, mkTriangle_points_one] using hmem i.succ
  · exact (G.base.triangles 4).point_mem_closedSimplex 2

private def basePts (Δ : MorganScottConfig) : Fin 6 → Pt := ![Δ.A, Δ.B, Δ.C, Δ.a, Δ.b, Δ.c]

private lemma base_pts_inj (Δ : MorganScottConfig) : Function.Injective (basePts Δ) := by
  have hneL {p q r : Pt} (h : 0 < signedArea p q r) : p ≠ q :=
    fun he ↦ h.ne' (he ▸ signedArea_self_left p r)
  have hneR {p q r : Pt} (h : 0 < signedArea p q r) : q ≠ r :=
    fun he ↦ h.ne' (he ▸ signedArea_self_right p q)
  have hneO {p q r : Pt} (h : 0 < signedArea p q r) : p ≠ r :=
    fun he ↦ h.ne' (he ▸ signedArea_self_outer p q)
  have hAB := hneL Δ.hABC; have hBC := hneR Δ.hABC; have hAC := hneO Δ.hABC
  have hab := hneL Δ.habc; have hbc := hneR Δ.habc; have hac := hneO Δ.habc
  have hAa := hneO Δ.hABa; have hBa := hneR Δ.hABa; have hCa := hneR Δ.hBCa
  have hAb := hneO Δ.hABb; have hBb := hneR Δ.hABb; have hCb := hneR Δ.hBCb
  have hAc := hneO Δ.hABc; have hBc := hneR Δ.hABc; have hCc := hneR Δ.hBCc
  intro i j hij; fin_cases i <;> fin_cases j <;>
    first | rfl | exact absurd hij ‹_› | exact absurd hij.symm ‹_›

private lemma base_common_vtx {T₁ T₂ : Affine.Triangle ℝ Pt} (a₁ b₁ c₁ a₂ b₂ c₂ : Fin 6)
    (h10 : T₁.points 0 = basePts G.base a₁) (h11 : T₁.points 1 = basePts G.base b₁)
    (h12 : T₁.points 2 = basePts G.base c₁) (h20 : T₂.points 0 = basePts G.base a₂)
    (h21 : T₂.points 1 = basePts G.base b₂) (h22 : T₂.points 2 = basePts G.base c₂)
    {P : Fin 6 → Prop} (hP : ∀ i, (i = a₁ ∨ i = b₁ ∨ i = c₁) → (i = a₂ ∨ i = b₂ ∨ i = c₂) → P i)
    {x : Pt} (hx₁ : x ∈ triVertexSet T₁) (hx₂ : x ∈ triVertexSet T₂) :
    ∃ i, x = basePts G.base i ∧ P i := by
  rw [mem_triVertexSet_iff, h10, h11, h12] at hx₁; rw [mem_triVertexSet_iff, h20, h21, h22] at hx₂
  have h1 : ∃ i, (i = a₁ ∨ i = b₁ ∨ i = c₁) ∧ x = basePts G.base i := by
    rcases hx₁ with rfl | rfl | rfl
    · exact ⟨a₁, Or.inl rfl, rfl⟩
    · exact ⟨b₁, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨c₁, Or.inr (Or.inr rfl), rfl⟩
  have h2 : ∃ j, (j = a₂ ∨ j = b₂ ∨ j = c₂) ∧ x = basePts G.base j := by
    rcases hx₂ with rfl | rfl | rfl
    · exact ⟨a₂, Or.inl rfl, rfl⟩
    · exact ⟨b₂, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨c₂, Or.inr (Or.inr rfl), rfl⟩
  obtain ⟨i, hi, rfl⟩ := h1; obtain ⟨j, hj, hij⟩ := h2
  exact ⟨i, rfl, hP i hi ((base_pts_inj G.base hij) ▸ hj)⟩

private lemma base_inter_empty {k₁ k₂ : Fin 7} (hne : k₁ ≠ k₂) (a₁ b₁ c₁ a₂ b₂ c₂ : Fin 6)
    (h10 : (G.base.triangles k₁).points 0 = basePts G.base a₁)
    (h11 : (G.base.triangles k₁).points 1 = basePts G.base b₁)
    (h12 : (G.base.triangles k₁).points 2 = basePts G.base c₁)
    (h20 : (G.base.triangles k₂).points 0 = basePts G.base a₂)
    (h21 : (G.base.triangles k₂).points 1 = basePts G.base b₂)
    (h22 : (G.base.triangles k₂).points 2 = basePts G.base c₂)
    (hP : ∀ i, (i = a₁ ∨ i = b₁ ∨ i = c₁) → (i = a₂ ∨ i = b₂ ∨ i = c₂) → False) :
    (G.base.triangles k₁).closedSimplex ∩ (G.base.triangles k₂).closedSimplex = ∅ := by
  have hd (x : Pt) (hx₁ : x ∈ triVertexSet (G.base.triangles k₁))
      (hx₂ : x ∈ triVertexSet (G.base.triangles k₂)) : False :=
    (G.base_common_vtx a₁ b₁ c₁ a₂ b₂ c₂ h10 h11 h12 h20 h21 h22 hP hx₁ hx₂).elim fun _ h ↦ h.2
  rcases G.base.isConformalTriangulation k₁ k₂ hne with he | ⟨v, hv1, hv2, _⟩ | ⟨p, _, h1, h2, _⟩
  · exact he
  · exact (hd v hv1 hv2).elim
  · exact (hd p (segment_subset_closedSimplex_of_mem_triEdgeSet _ h1).1
      (segment_subset_closedSimplex_of_mem_triEdgeSet _ h2).1).elim

private lemma base_inter_singleton {k₁ k₂ : Fin 7} (hne : k₁ ≠ k₂) {v : Fin 6}
    (a₁ b₁ c₁ a₂ b₂ c₂ : Fin 6)
    (hv : basePts G.base v ∈ (G.base.triangles k₁).closedSimplex ∩
      (G.base.triangles k₂).closedSimplex)
    (h10 : (G.base.triangles k₁).points 0 = basePts G.base a₁)
    (h11 : (G.base.triangles k₁).points 1 = basePts G.base b₁)
    (h12 : (G.base.triangles k₁).points 2 = basePts G.base c₁)
    (h20 : (G.base.triangles k₂).points 0 = basePts G.base a₂)
    (h21 : (G.base.triangles k₂).points 1 = basePts G.base b₂)
    (h22 : (G.base.triangles k₂).points 2 = basePts G.base c₂)
    (hP : ∀ i, (i = a₁ ∨ i = b₁ ∨ i = c₁) → (i = a₂ ∨ i = b₂ ∨ i = c₂) → i = v) :
    (G.base.triangles k₁).closedSimplex ∩ (G.base.triangles k₂).closedSimplex =
      {basePts G.base v} := by
  have hu (x : Pt) (hx₁ : x ∈ triVertexSet (G.base.triangles k₁))
      (hx₂ : x ∈ triVertexSet (G.base.triangles k₂)) : x = basePts G.base v := by
    obtain ⟨i, rfl, rfl⟩ := G.base_common_vtx a₁ b₁ c₁ a₂ b₂ c₂ h10 h11 h12 h20 h21 h22 hP hx₁ hx₂
    rfl
  rcases G.base.isConformalTriangulation k₁ k₂ hne with he | ⟨w, hw1, hw2, hvw⟩ | ⟨p, q, h1, h2, _⟩
  · exact absurd (he ▸ hv) (Set.notMem_empty _)
  · exact hu w hw1 hw2 ▸ hvw
  · have s1 := segment_subset_closedSimplex_of_mem_triEdgeSet _ h1
    have s2 := segment_subset_closedSimplex_of_mem_triEdgeSet _ h2
    exact absurd ((hu p s1.1 s2.1).trans (hu q s1.2.1 s2.2.1).symm) s1.2.2.1

private lemma base_inter_segment {k₁ k₂ : Fin 7} (hne : k₁ ≠ k₂) {p q : Fin 6} (hpq : p ≠ q)
    (a₁ b₁ c₁ a₂ b₂ c₂ : Fin 6)
    (hp : basePts G.base p ∈ (G.base.triangles k₁).closedSimplex ∩
      (G.base.triangles k₂).closedSimplex)
    (hq : basePts G.base q ∈ (G.base.triangles k₁).closedSimplex ∩
      (G.base.triangles k₂).closedSimplex)
    (h10 : (G.base.triangles k₁).points 0 = basePts G.base a₁)
    (h11 : (G.base.triangles k₁).points 1 = basePts G.base b₁)
    (h12 : (G.base.triangles k₁).points 2 = basePts G.base c₁)
    (h20 : (G.base.triangles k₂).points 0 = basePts G.base a₂)
    (h21 : (G.base.triangles k₂).points 1 = basePts G.base b₂)
    (h22 : (G.base.triangles k₂).points 2 = basePts G.base c₂)
    (hP : ∀ i, (i = a₁ ∨ i = b₁ ∨ i = c₁) → (i = a₂ ∨ i = b₂ ∨ i = c₂) → i = p ∨ i = q) :
    (G.base.triangles k₁).closedSimplex ∩ (G.base.triangles k₂).closedSimplex =
      segment ℝ (basePts G.base p) (basePts G.base q) := by
  have hpr (x : Pt) (hx₁ : x ∈ triVertexSet (G.base.triangles k₁))
      (hx₂ : x ∈ triVertexSet (G.base.triangles k₂)) :
      x = basePts G.base p ∨ x = basePts G.base q := by
    obtain ⟨i, rfl, rfl | rfl⟩ :=
      G.base_common_vtx a₁ b₁ c₁ a₂ b₂ c₂ h10 h11 h12 h20 h21 h22 hP hx₁ hx₂
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases G.base.isConformalTriangulation k₁ k₂ hne with he | ⟨w, _, _, hw⟩ | ⟨u, v, h1, h2, hseg⟩
  · exact absurd (he ▸ hp) (Set.notMem_empty _)
  · exact absurd ((Set.mem_singleton_iff.mp (hw ▸ hp)).trans
      (Set.mem_singleton_iff.mp (hw ▸ hq)).symm) ((base_pts_inj G.base).ne hpq)
  · have s1 := segment_subset_closedSimplex_of_mem_triEdgeSet _ h1
    have s2 := segment_subset_closedSimplex_of_mem_triEdgeSet _ h2
    rcases hpr u s1.1 s2.1 with rfl | rfl <;> rcases hpr v s1.2.1 s2.2.1 with rfl | rfl
    · exact absurd rfl s1.2.2.1
    · exact hseg
    · exact hseg.trans (segment_symm ℝ _ _)
    · exact absurd rfl s1.2.2.1

/-- The inner triangle and corner triangle at `A` intersect along the segment `bc`. -/
theorem base_inter_0_1 :
    (G.base.triangles 0).closedSimplex ∩ (G.base.triangles 1).closedSimplex =
      segment ℝ G.base.b G.base.c :=
  G.base_inter_segment (k₁ := 0) (k₂ := 1) (by decide) (p := 4) (q := 5) (by decide) 3 4 5 0 5 4
    ⟨(G.base.triangles 0).point_mem_closedSimplex 1, (G.base.triangles 1).point_mem_closedSimplex 2⟩
    ⟨(G.base.triangles 0).point_mem_closedSimplex 2, (G.base.triangles 1).point_mem_closedSimplex 1⟩
    rfl rfl rfl rfl rfl rfl (by decide)

private lemma base_inter_0_4 :
    (G.base.triangles 0).closedSimplex ∩ (G.base.triangles 4).closedSimplex = {G.base.c} :=
  G.base_inter_singleton (k₁ := 0) (k₂ := 4) (by decide) (v := 5) 3 4 5 0 1 5
    ⟨(G.base.triangles 0).point_mem_closedSimplex 2, (G.base.triangles 4).point_mem_closedSimplex 2⟩
    rfl rfl rfl rfl rfl rfl (by decide)

/-- The corner triangles at `A` and `B` meet only at the inner vertex `c`. -/
theorem base_inter_1_2 :
    (G.base.triangles 1).closedSimplex ∩ (G.base.triangles 2).closedSimplex = {G.base.c} :=
  G.base_inter_singleton (k₁ := 1) (k₂ := 2) (by decide) (v := 5) 0 5 4 1 3 5
    ⟨(G.base.triangles 1).point_mem_closedSimplex 1, (G.base.triangles 2).point_mem_closedSimplex 2⟩
    rfl rfl rfl rfl rfl rfl (by decide)

private lemma base_inter_1_4 :
    (G.base.triangles 1).closedSimplex ∩ (G.base.triangles 4).closedSimplex =
      segment ℝ G.base.A G.base.c :=
  G.base_inter_segment (k₁ := 1) (k₂ := 4) (by decide) (p := 0) (q := 5) (by decide) 0 5 4 0 1 5
    ⟨(G.base.triangles 1).point_mem_closedSimplex 0, (G.base.triangles 4).point_mem_closedSimplex 0⟩
    ⟨(G.base.triangles 1).point_mem_closedSimplex 1, (G.base.triangles 4).point_mem_closedSimplex 2⟩
    rfl rfl rfl rfl rfl rfl (by decide)

private lemma base_inter_2_4 :
    (G.base.triangles 2).closedSimplex ∩ (G.base.triangles 4).closedSimplex =
      segment ℝ G.base.B G.base.c :=
  G.base_inter_segment (k₁ := 2) (k₂ := 4) (by decide) (p := 1) (q := 5) (by decide) 1 3 5 0 1 5
    ⟨(G.base.triangles 2).point_mem_closedSimplex 0, (G.base.triangles 4).point_mem_closedSimplex 1⟩
    ⟨(G.base.triangles 2).point_mem_closedSimplex 2, (G.base.triangles 4).point_mem_closedSimplex 2⟩
    rfl rfl rfl rfl rfl rfl (by decide)

private lemma base_inter_3_4 :
    (G.base.triangles 3).closedSimplex ∩ (G.base.triangles 4).closedSimplex = ∅ :=
  G.base_inter_empty (k₁ := 3) (k₂ := 4) (by decide) 2 4 3 0 1 5 rfl rfl rfl rfl rfl rfl (by decide)

private lemma base_inter_4_5 :
    (G.base.triangles 4).closedSimplex ∩ (G.base.triangles 5).closedSimplex = {G.base.B} :=
  G.base_inter_singleton (k₁ := 4) (k₂ := 5) (by decide) (v := 1) 0 1 5 1 2 3
    ⟨(G.base.triangles 4).point_mem_closedSimplex 1, (G.base.triangles 5).point_mem_closedSimplex 0⟩
    rfl rfl rfl rfl rfl rfl (by decide)

private lemma lC_nonneg_on_fanC {i : Fin μ} {x : Pt}
    (hx : x ∈ (G.triangles (.fanC i)).closedSimplex) : 0 ≤ G.lC i.castSucc x := by
  rw [triangles_fanC, mem_closedSimplex_mkTriangle_iff] at hx
  rw [lC_def, lineFunctional_apply]; exact hx.2.2

private lemma lC_nonpos_on_fanC {i : Fin μ} {x : Pt}
    (hx : x ∈ (G.triangles (.fanC i)).closedSimplex) : G.lC i.succ x ≤ 0 := by
  rw [triangles_fanC, mem_closedSimplex_mkTriangle_iff] at hx
  rw [lC_def, lineFunctional_apply, signedArea_swap_left]; exact neg_nonpos.mpr hx.2.1

/-- Each `c`-fan sub-triangle intersects the inner triangle only at `c`. -/
theorem inter_inner_fanC (i : Fin μ) :
    (G.triangles .inner).closedSimplex ∩ (G.triangles (.fanC i)).closedSimplex = {G.base.c} :=
  Subset.antisymm ((Set.inter_subset_inter_right _ (G.fanC_subset_base4 i)).trans
      G.base_inter_0_4.subset)
    (Set.singleton_subset_iff.mpr ⟨(G.base.triangles 0).point_mem_closedSimplex 2,
      (G.triangles (.fanC i)).point_mem_closedSimplex 2⟩)

/-- The first `c`-fan sub-triangle shares the edge `Ac` with the corner triangle at `A`. -/
theorem pair_cornerC_fanC_zero {i : Fin μ} (hi : i.1 = 0) :
    s(G.base.A, G.base.c) ∈ triEdgeSet (G.triangles .cornerC) ∧
    s(G.base.A, G.base.c) ∈ triEdgeSet (G.triangles (.fanC i)) ∧
    (G.triangles .cornerC).closedSimplex ∩ (G.triangles (.fanC i)).closedSimplex =
      segment ℝ G.base.A G.base.c := by
  have hpt : (G.triangles (.fanC i)).points 0 = G.base.A := by
    rw [triangles_fanC, mkTriangle_points_zero, show i.castSucc = 0 from Fin.ext hi, G.ptC_zero]
  have he1 : s(G.base.A, G.base.c) ∈ triEdgeSet (G.triangles .cornerC) :=
    edge_mem_triEdgeSet_of_ne (G.base.triangles 1) (i := 0) (j := 1) (by decide)
  have he2 : s(G.base.A, G.base.c) ∈ triEdgeSet (G.triangles (.fanC i)) :=
    hpt ▸ edge_mem_triEdgeSet_of_ne (G.triangles (.fanC i)) (i := 0) (j := 2) (by decide)
  exact ⟨he1, he2, Subset.antisymm ((Set.inter_subset_inter_right _ (G.fanC_subset_base4 i)).trans
      G.base_inter_1_4.subset)
    (Set.subset_inter (segment_subset_closedSimplex_of_mem_triEdgeSet _ he1).2.2.2
      (segment_subset_closedSimplex_of_mem_triEdgeSet _ he2).2.2.2)⟩

/-- Any non-initial `c`-fan sub-triangle meets the corner triangle at `A` only at `c`. -/
theorem inter_cornerC_fanC_pos {i : Fin μ} (hi : 0 < i.1) :
    (G.triangles .cornerC).closedSimplex ∩ (G.triangles (.fanC i)).closedSimplex = {G.base.c} := by
  refine Subset.antisymm (fun x ⟨hx1, hxf⟩ ↦ ?_)
    (Set.singleton_subset_iff.mpr ⟨(G.base.triangles 1).point_mem_closedSimplex 1,
      (G.triangles (.fanC i)).point_mem_closedSimplex 2⟩)
  have hx_seg : x ∈ segment ℝ G.base.A G.base.c :=
    G.base_inter_1_4 ▸ ⟨hx1, G.fanC_subset_base4 i hxf⟩
  rw [segment_eq_image] at hx_seg
  obtain ⟨s, ⟨-, hs1⟩, rfl⟩ := hx_seg
  have hge := G.lC_nonneg_on_fanC hxf
  rw [affineMap_apply_convex2 (G.lC i.castSucc) (by ring)] at hge
  have hlA : G.lC i.castSucc G.base.A = -G.tC i.castSucc * signedArea G.base.A G.base.B G.base.c :=
    by simpa only [G.ptC_zero, G.htC_zero, zero_sub, neg_mul] using G.lC_apply_ptC i.castSucc 0
  have hlc : G.lC i.castSucc G.base.c = 0 := by rw [lC_def, lineFunctional_apply]; simp
  have htpos : 0 < G.tC i.castSucc :=
    G.htC_zero ▸ G.htC_mono (show (0 : Fin (μ + 1)) < i.castSucc from hi)
  rw [hlA, hlc, mul_zero, add_zero] at hge
  have hs : s = 1 := by nlinarith [mul_pos htpos G.base.hABc]
  simp [hs]

/-- The final `c`-fan sub-triangle shares the edge `Bc` with the corner triangle at `B`. -/
theorem pair_cornerA_fanC_last {i : Fin μ} (hi : i.1 + 1 = μ) :
    s(G.base.B, G.base.c) ∈ triEdgeSet (G.triangles .cornerA) ∧
    s(G.base.B, G.base.c) ∈ triEdgeSet (G.triangles (.fanC i)) ∧
    (G.triangles .cornerA).closedSimplex ∩ (G.triangles (.fanC i)).closedSimplex =
      segment ℝ G.base.B G.base.c := by
  have hpt : (G.triangles (.fanC i)).points 1 = G.base.B := by
    rw [triangles_fanC, mkTriangle_points_one, show i.succ = Fin.last μ from Fin.ext hi, G.ptC_last]
  have he1 : s(G.base.B, G.base.c) ∈ triEdgeSet (G.triangles .cornerA) :=
    edge_mem_triEdgeSet_of_ne (G.base.triangles 2) (i := 0) (j := 2) (by decide)
  have he2 : s(G.base.B, G.base.c) ∈ triEdgeSet (G.triangles (.fanC i)) :=
    hpt ▸ edge_mem_triEdgeSet_of_ne (G.triangles (.fanC i)) (i := 1) (j := 2) (by decide)
  exact ⟨he1, he2, Subset.antisymm ((Set.inter_subset_inter_right _ (G.fanC_subset_base4 i)).trans
      G.base_inter_2_4.subset)
    (Set.subset_inter (segment_subset_closedSimplex_of_mem_triEdgeSet _ he1).2.2.2
      (segment_subset_closedSimplex_of_mem_triEdgeSet _ he2).2.2.2)⟩

/-- Any non-final `c`-fan sub-triangle meets the corner triangle at `B` only at `c`. -/
theorem inter_cornerA_fanC_lt {i : Fin μ} (hi : i.1 + 1 < μ) :
    (G.triangles .cornerA).closedSimplex ∩ (G.triangles (.fanC i)).closedSimplex = {G.base.c} := by
  refine Subset.antisymm (fun x ⟨hx2, hxf⟩ ↦ ?_)
    (Set.singleton_subset_iff.mpr ⟨(G.base.triangles 2).point_mem_closedSimplex 2,
      (G.triangles (.fanC i)).point_mem_closedSimplex 2⟩)
  have hx_seg : x ∈ segment ℝ G.base.B G.base.c :=
    G.base_inter_2_4 ▸ ⟨hx2, G.fanC_subset_base4 i hxf⟩
  rw [segment_eq_image] at hx_seg
  obtain ⟨s, ⟨-, hs1⟩, rfl⟩ := hx_seg
  have hle := G.lC_nonpos_on_fanC hxf
  rw [affineMap_apply_convex2 (G.lC i.succ) (by ring)] at hle
  have hlB : G.lC i.succ G.base.B = (1 - G.tC i.succ) * signedArea G.base.A G.base.B G.base.c := by
    simpa only [G.ptC_last, G.htC_last] using G.lC_apply_ptC i.succ (Fin.last μ)
  have hlc : G.lC i.succ G.base.c = 0 := by rw [lC_def, lineFunctional_apply]; simp
  have htlt : G.tC i.succ < 1 := G.htC_last ▸ G.htC_mono (show i.succ < Fin.last μ from hi)
  rw [hlB, hlc, mul_zero, add_zero] at hle
  have hs : s = 1 := by nlinarith [mul_pos (sub_pos.mpr htlt) G.base.hABc]
  simp [hs]

/-- Every `c`-fan sub-triangle is disjoint from the opposite corner triangle at `C`. -/
theorem inter_cornerB_fanC (i : Fin μ) :
    (G.triangles .cornerB).closedSimplex ∩ (G.triangles (.fanC i)).closedSimplex = ∅ :=
  Set.subset_empty_iff.mp ((Set.inter_subset_inter_right _ (G.fanC_subset_base4 i)).trans
    G.base_inter_3_4.subset)

/-- Adjacent `c`-fan sub-triangles share their common ray segment from `c`. -/
theorem pair_fanC_fanC_adj {i j : Fin μ} (hij : i.1 + 1 = j.1) :
    s(G.ptC i.succ, G.base.c) ∈ triEdgeSet (G.triangles (.fanC i)) ∧
    s(G.ptC i.succ, G.base.c) ∈ triEdgeSet (G.triangles (.fanC j)) ∧
    (G.triangles (.fanC i)).closedSimplex ∩ (G.triangles (.fanC j)).closedSimplex =
      segment ℝ (G.ptC i.succ) G.base.c := by
  have heq : j.castSucc = i.succ := Fin.ext hij.symm
  refine inter_eq_segment_of_sep (G.lC i.succ)
    (i₀ := 1) (i₁ := 2) (i₂ := 0) (j₀ := 0) (j₁ := 2) (j₂ := 1)
    (by decide) (by decide) rfl rfl
    (by rw [triangles_fanC, mkTriangle_points_zero, heq]) rfl
    (by rw [lC_def, lineFunctional_apply]; simp) (by rw [lC_def, lineFunctional_apply]; simp) ?_ ?_
  · rw [triangles_fanC, mkTriangle_points_zero, G.lC_apply_ptC]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (G.htC_mono i.castSucc_lt_succ)) G.base.hABc
  · rw [triangles_fanC, mkTriangle_points_one, G.lC_apply_ptC]
    exact mul_pos (sub_pos.mpr (G.htC_mono (heq ▸ j.castSucc_lt_succ))) G.base.hABc

/-- Non-adjacent `c`-fan sub-triangles meet only at the apex `c`. -/
theorem pair_fanC_fanC_far {i j : Fin μ} (hij : i.1 + 1 < j.1) :
    G.base.c ∈ triVertexSet (G.triangles (.fanC i)) ∧
    G.base.c ∈ triVertexSet (G.triangles (.fanC j)) ∧
    (G.triangles (.fanC i)).closedSimplex ∩ (G.triangles (.fanC j)).closedSimplex = {G.base.c} := by
  refine inter_eq_singleton_of_sep_right (G.lC i.succ) (i₀ := 2) (j₀ := 2) rfl rfl
    (by rw [lC_def, lineFunctional_apply]; simp) (fun k ↦ ?_) (fun k hk ↦ ?_)
  · fin_cases k
    · rw [triangles_fanC, Fin.zero_eta, mkTriangle_points_zero, G.lC_apply_ptC]
      exact (mul_neg_of_neg_of_pos (sub_neg.mpr (G.htC_mono i.castSucc_lt_succ)) G.base.hABc).le
    · rw [triangles_fanC, Fin.mk_one, mkTriangle_points_one, G.lC_apply_ptC, sub_self, zero_mul]
    · simp only [triangles_fanC, Fin.reduceFinMk, mkTriangle_points_two, lC_def,
        lineFunctional_apply, signedArea_self_outer, le_refl]
  · fin_cases k
    · rw [triangles_fanC, Fin.zero_eta, mkTriangle_points_zero, G.lC_apply_ptC]
      exact mul_pos (sub_pos.mpr (G.htC_mono (show i.succ < j.castSucc from hij))) G.base.hABc
    · rw [triangles_fanC, Fin.mk_one, mkTriangle_points_one, G.lC_apply_ptC]
      exact mul_pos (sub_pos.mpr (G.htC_mono (show i.succ < j.succ by
        change i.1 + 1 < j.1 + 1; omega))) G.base.hABc
    · exact absurd rfl hk

/-- The final `c`-fan sub-triangle and first `a`-fan sub-triangle meet at the outer vertex `B`. -/
theorem pair_fanC_fanA_meet {i j : Fin μ} (hi : i.1 + 1 = μ) (hj : j.1 = 0) :
    G.base.B ∈ triVertexSet (G.triangles (.fanC i)) ∧
    G.base.B ∈ triVertexSet (G.triangles (.fanA j)) ∧
    (G.triangles (.fanC i)).closedSimplex ∩ (G.triangles (.fanA j)).closedSimplex = {G.base.B} := by
  have hp1 : (G.triangles (.fanC i)).points 1 = G.base.B := by
    rw [triangles_fanC, mkTriangle_points_one, show i.succ = Fin.last μ from Fin.ext hi, G.ptC_last]
  have hp2 : (G.triangles (.fanA j)).points 0 = G.base.B := by
    rw [triangles_fanA, mkTriangle_points_zero, show j.castSucc = 0 from Fin.ext hj, G.ptA_zero]
  exact ⟨hp1 ▸ point_mem_triVertexSet _ 1, hp2 ▸ point_mem_triVertexSet _ 0,
    Subset.antisymm ((Set.inter_subset_inter (G.fanC_subset_base4 i)
        (G.rot.fanC_subset_base4 j)).trans G.base_inter_4_5.subset)
      (Set.singleton_subset_iff.mpr ⟨hp1 ▸ (G.triangles (.fanC i)).point_mem_closedSimplex 1,
        hp2 ▸ (G.triangles (.fanA j)).point_mem_closedSimplex 0⟩)⟩

/-- All other pairs of a `c`-fan sub-triangle and an `a`-fan sub-triangle are disjoint. -/
theorem inter_fanC_fanA_disj {i j : Fin μ} (h : ¬ (i.1 + 1 = μ ∧ j.1 = 0)) :
    (G.triangles (.fanC i)).closedSimplex ∩ (G.triangles (.fanA j)).closedSimplex = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx1, hx2⟩ ↦ ?_
  have hxB : x = G.base.B := Set.mem_singleton_iff.mp
    (G.base_inter_4_5 ▸ ⟨G.fanC_subset_base4 i hx1, G.rot.fanC_subset_base4 j hx2⟩)
  subst hxB
  by_cases hi : i.1 + 1 = μ
  · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero fun hj0 ↦ h ⟨hi, hj0⟩
    have hge : 0 ≤ G.rot.lC j.castSucc G.rot.base.A := G.rot.lC_nonneg_on_fanC hx2
    have hl : G.rot.lC j.castSucc G.rot.base.A =
        -G.rot.tC j.castSucc * signedArea G.rot.base.A G.rot.base.B G.rot.base.c := by
      simpa only [G.rot.ptC_zero, G.rot.htC_zero, zero_sub, neg_mul] using
        G.rot.lC_apply_ptC j.castSucc 0
    have htpos : 0 < G.rot.tC j.castSucc :=
      G.rot.htC_zero ▸ G.rot.htC_mono (show (0 : Fin (μ + 1)) < j.castSucc from hjpos)
    linarith [mul_pos htpos G.rot.base.hABc]
  · have hle := G.lC_nonpos_on_fanC hx1
    have hl : G.lC i.succ G.base.B = (1 - G.tC i.succ) * signedArea G.base.A G.base.B G.base.c := by
      simpa only [G.ptC_last, G.htC_last] using G.lC_apply_ptC i.succ (Fin.last μ)
    have htlt : G.tC i.succ < 1 :=
      G.htC_last ▸ G.htC_mono (show i.succ < Fin.last μ from Nat.lt_of_le_of_ne i.2 hi)
    linarith [mul_pos (sub_pos.mpr htlt) G.base.hABc]

/-- Cyclic 3-fold symmetry reduction for proving a symmetric binary relation on all distinct pairs
of triangle indices in `MSTriIdx μ`. -/
theorem msTriIdx_pair_of_rot {Q : Fin 3 → MSTriIdx μ → MSTriIdx μ → Prop}
    (hsymm : ∀ a b, Q 0 a b → Q 0 b a)
    (hr1 : ∀ a b, Q 1 a b → Q 0 (rotIdx a) (rotIdx b))
    (hr2 : ∀ a b, Q 2 a b → Q 0 (rotIdx (rotIdx a)) (rotIdx (rotIdx b)))
    (h1 : ∀ k, Q k .inner .cornerC) (h2 : ∀ k i, Q k .inner (.fanC i))
    (h3 : ∀ k, Q k .cornerC .cornerA) (h4 : ∀ k i, Q k .cornerC (.fanC i))
    (h5 : ∀ k i, Q k .cornerA (.fanC i)) (h6 : ∀ k i, Q k .cornerB (.fanC i))
    (h7 : ∀ k i j, i ≠ j → Q k (.fanC i) (.fanC j)) (h8 : ∀ k i j, Q k (.fanC i) (.fanA j))
    {t₁ t₂ : MSTriIdx μ} (hne : t₁ ≠ t₂) : Q 0 t₁ t₂ := by
  have hlt {a b : MSTriIdx μ} (ho : (MSTriIdx.equivFin μ a).1 < (MSTriIdx.equivFin μ b).1) :
      Q 0 a b := by
    cases a with
    | inner => cases b with
      | inner => exact absurd ho (by simp)
      | cornerC => exact h1 0
      | cornerA => exact hr1 _ _ (h1 1)
      | cornerB => exact hr2 _ _ (h1 2)
      | fanC i => exact h2 0 i
      | fanA j => exact hr1 _ _ (h2 1 j)
      | fanB r => exact hr2 _ _ (h2 2 r)
    | cornerC => cases b with
      | inner | cornerC => exact absurd ho (by simp)
      | cornerA => exact h3 0
      | cornerB => exact hsymm _ _ (hr2 _ _ (h3 2))
      | fanC i => exact h4 0 i
      | fanA j => exact hr1 _ _ (h6 1 j)
      | fanB r => exact hr2 _ _ (h5 2 r)
    | cornerA => cases b with
      | inner | cornerC | cornerA => exact absurd ho (by simp)
      | cornerB => exact hr1 _ _ (h3 1)
      | fanC i => exact h5 0 i
      | fanA j => exact hr1 _ _ (h4 1 j)
      | fanB r => exact hr2 _ _ (h6 2 r)
    | cornerB => cases b with
      | inner | cornerC | cornerA | cornerB => exact absurd ho (by simp)
      | fanC i => exact h6 0 i
      | fanA j => exact hr1 _ _ (h5 1 j)
      | fanB r => exact hr2 _ _ (h4 2 r)
    | fanC i => cases b with
      | inner | cornerC => exact absurd ho (by simp)
      | cornerA | cornerB => exact absurd ho (by simp; omega)
      | fanC j =>
        exact h7 0 i j fun h ↦ by subst h; simp at ho
      | fanA j => exact h8 0 i j
      | fanB r => exact hsymm _ _ (hr2 _ _ (h8 2 r i))
    | fanA j => cases b with
      | inner | cornerC => exact absurd ho (by simp)
      | cornerA | cornerB => exact absurd ho (by simp; omega)
      | fanC i => exact absurd ho (by have := i.2; simp; omega)
      | fanA k =>
        exact hr1 _ _ (h7 1 j k fun h ↦ by subst h; simp at ho)
      | fanB r => exact hr1 _ _ (h8 1 j r)
    | fanB r => cases b with
      | inner | cornerC => exact absurd ho (by simp)
      | cornerA | cornerB => exact absurd ho (by simp; omega)
      | fanC i | fanA i => exact absurd ho (by have := i.2; simp; omega)
      | fanB s =>
        exact hr2 _ _ (h7 2 r s fun h ↦ by subst h; simp at ho)
  have hne' : (MSTriIdx.equivFin μ t₁).1 ≠ (MSTriIdx.equivFin μ t₂).1 :=
    fun h ↦ hne ((MSTriIdx.equivFin μ).injective (Fin.ext h))
  exact (lt_or_gt_of_ne hne').elim hlt fun h ↦ hsymm _ _ (hlt h)

private lemma pairConf_cornerC_fanC (i : Fin μ) : PairConf G.triangles .cornerC (.fanC i) :=
  (Nat.eq_zero_or_pos i.1).elim (fun hi ↦ Or.inr (Or.inr ⟨_, _, G.pair_cornerC_fanC_zero hi⟩))
    (fun hi ↦ Or.inr (Or.inl ⟨G.base.c, point_mem_triVertexSet (G.base.triangles 1) 1,
      point_mem_triVertexSet (G.triangles (.fanC i)) 2, G.inter_cornerC_fanC_pos hi⟩))

private lemma pairConf_cornerA_fanC (i : Fin μ) : PairConf G.triangles .cornerA (.fanC i) := by
  by_cases hi : i.1 + 1 = μ
  · exact Or.inr (Or.inr ⟨_, _, G.pair_cornerA_fanC_last hi⟩)
  · exact Or.inr (Or.inl ⟨G.base.c, point_mem_triVertexSet (G.base.triangles 2) 2,
      point_mem_triVertexSet (G.triangles (.fanC i)) 2,
      G.inter_cornerA_fanC_lt (Nat.lt_of_le_of_ne i.2 hi)⟩)

private lemma pairConf_fanC_fanC {i j : Fin μ} (hij : i ≠ j) :
    PairConf G.triangles (.fanC i) (.fanC j) := by
  have hlt {a b : Fin μ} (hab : a < b) : PairConf G.triangles (.fanC a) (.fanC b) := by
    by_cases hadj : a.1 + 1 = b.1
    · exact Or.inr (Or.inr ⟨G.ptC a.succ, G.base.c, G.pair_fanC_fanC_adj hadj⟩)
    · exact Or.inr (Or.inl ⟨G.base.c, G.pair_fanC_fanC_far (by omega)⟩)
  exact (lt_or_gt_of_ne hij).elim hlt fun h ↦ pairConf_symm (hlt h)

private lemma pairConf_fanC_fanA (i j : Fin μ) : PairConf G.triangles (.fanC i) (.fanA j) := by
  by_cases h : i.1 + 1 = μ ∧ j.1 = 0
  · exact Or.inr (Or.inl ⟨G.base.B, G.pair_fanC_fanA_meet h.1 h.2⟩)
  · exact Or.inl (G.inter_fanC_fanA_disj h)

/-- The `3 * μ + 4` triangles of $\Delta_{MS}^\mu$ form a conformal planar triangulation. -/
theorem isConformalTriangulation : IsConformalTriangulation G.triangles := fun t₁ t₂ hne ↦ by
  let Gs : Fin 3 → GeneralizedMorganScottConfig μ := ![G, G.rot, G.rot.rot]
  exact msTriIdx_pair_of_rot (Q := fun k ↦ PairConf (Gs k).triangles)
    (fun _ _ ↦ pairConf_symm) (fun _ _ ↦ G.rot_transfer)
    (fun _ _ h ↦ G.rot_transfer (G.rot.rot_transfer h))
    (fun k ↦ (Gs k).base.isConformalTriangulation 0 1 (by decide))
    (fun k i ↦ Or.inr (Or.inl ⟨(Gs k).base.c, point_mem_triVertexSet ((Gs k).base.triangles 0) 2,
      point_mem_triVertexSet ((Gs k).triangles (.fanC i)) 2, (Gs k).inter_inner_fanC i⟩))
    (fun k ↦ (Gs k).base.isConformalTriangulation 1 2 (by decide))
    (fun k i ↦ (Gs k).pairConf_cornerC_fanC i) (fun k i ↦ (Gs k).pairConf_cornerA_fanC i)
    (fun k i ↦ Or.inl ((Gs k).inter_cornerB_fanC i))
    (fun k _ _ h ↦ (Gs k).pairConf_fanC_fanC h) (fun k i j ↦ (Gs k).pairConf_fanC_fanA i j) hne

private lemma sum_sub_succ {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep : ∑ x : Fin k, (f x.castSucc.succ - f x.castSucc.castSucc) =
        f (Fin.last k).castSucc - f 0 := by
      simpa only [Fin.succ_castSucc, Fin.castSucc_zero] using ih (fun j ↦ f j.castSucc)
    rw [hstep, Fin.succ_last]; ring

private lemma sum_triArea_fanC :
    (∑ i : Fin μ, triArea ((G.triangles (.fanC i)).points 0)
      ((G.triangles (.fanC i)).points 1) ((G.triangles (.fanC i)).points 2)) =
      signedArea G.base.A G.base.B G.base.c := by
  have hterm (i : Fin μ) : triArea ((G.triangles (.fanC i)).points 0)
      ((G.triangles (.fanC i)).points 1) ((G.triangles (.fanC i)).points 2) =
      (G.tC i.succ - G.tC i.castSucc) * signedArea G.base.A G.base.B G.base.c := by
    rw [triangles_fanC, mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two,
      triArea_def, abs_of_pos (G.fanC_pos i), G.signedArea_ptC_ptC_c]
  simp_rw [hterm, ← Finset.sum_mul, sum_sub_succ, G.htC_last, G.htC_zero]; ring

/-- The union of the `3 * μ + 4` closed triangles of $\Delta_{MS}^\mu$ equals the closed outer
triangle `(A, B, C)`. -/
theorem triDomain_eq : triDomain G.triangles = G.base.outerTriangle.closedSimplex := by
  have hbase_sub (k : Fin 7) :
      (G.base.triangles k).closedSimplex ⊆ G.base.outerTriangle.closedSimplex := by
    rw [← G.base.triDomain_eq]
    exact Set.subset_iUnion (fun t ↦ (G.base.triangles t).closedSimplex) k
  have hsub (t : MSTriIdx μ) :
      (G.triangles t).closedSimplex ⊆ G.base.outerTriangle.closedSimplex := by
    cases t with
    | inner => exact hbase_sub 0 | cornerC => exact hbase_sub 1
    | cornerA => exact hbase_sub 2 | cornerB => exact hbase_sub 3
    | fanC i => exact (G.fanC_subset_base4 i).trans (hbase_sub 4)
    | fanA j => exact (G.rot.fanC_subset_base4 j).trans (hbase_sub 5)
    | fanB r => exact (G.rot.rot.fanC_subset_base4 r).trans (hbase_sub 6)
  refine triDomain_eq_of_sum_triArea_eq G.base.outerTriangle G.triangles
    G.isConformalTriangulation hsub ?_
  have hAf : (∑ j : Fin μ, triArea ((G.triangles (.fanA j)).points 0)
      ((G.triangles (.fanA j)).points 1) ((G.triangles (.fanA j)).points 2)) =
      signedArea G.base.B G.base.C G.base.a := G.rot.sum_triArea_fanC
  have hBf : (∑ r : Fin μ, triArea ((G.triangles (.fanB r)).points 0)
      ((G.triangles (.fanB r)).points 1) ((G.triangles (.fanB r)).points 2)) =
      signedArea G.base.C G.base.A G.base.b := G.rot.rot.sum_triArea_fanC
  rw [sum_msTriIdx, G.sum_triArea_fanC, hAf, hBf]
  change triArea G.base.a G.base.b G.base.c + triArea G.base.A G.base.c G.base.b +
      triArea G.base.B G.base.a G.base.c + triArea G.base.C G.base.b G.base.a +
      signedArea G.base.A G.base.B G.base.c + signedArea G.base.B G.base.C G.base.a +
      signedArea G.base.C G.base.A G.base.b = triArea G.base.A G.base.B G.base.C
  simp only [triArea_def, abs_of_pos G.base.habc, abs_of_pos G.base.hAcb, abs_of_pos G.base.hBac,
    abs_of_pos G.base.hCba, abs_of_pos G.base.hABC]
  simp only [signedArea_def]; ring

end GeneralizedMorganScottConfig

end ConfigAndRays

end Papers.arxiv_1201_1344
