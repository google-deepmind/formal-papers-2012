/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Analysis.Spectral.JacobiOperator.Unbounded
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Papers.arxiv_1211_0308.DeformationAlgebra

import PaperLib.Analysis.QCalculus.Basic

/-!
# $q$-Deformed Fock Space, Ladder Operators, and Position/Momentum `LinearPMap` Realizations

Formalization of the Fock-space operator construction in Section 2a of M. N. Hounkonnou,
D. Ousmane Samary, E. Baloïtcha, and S. Arjika, *$\theta(\hat{x}, \hat{p})$-deformation of the
harmonic oscillator in a $2D$-phase space* (`arXiv:1211.0308v1`,
`main.tex`, lines 346–419).

On `FockSpace := lp (fun _ : ℕ ↦ ℂ) 2` with dense finite-support core
`fockCore := JacobiOperator.finiteSupportSubmodule`, this module defines the orthonormal basis
`fockBasis n`, the ladder operators `annihilCore` and `createCore`, the deformed position and
momentum operators `posOpCore` and `momOpCore`, their densely defined unbounded `LinearPMap` lifts
(`annihilPMap`, `createPMap`, `posPMap`, `momPMap`), and the minimal half-line Jacobi realization
of $\hat{x}$ (`posPMap_eq_minimalHalfLineJacobi`).

## Main declarations

* `Papers.arxiv_1211_0308.FockSpace`, `Papers.arxiv_1211_0308.fockBasis`,
  `Papers.arxiv_1211_0308.orthonormal_fockBasis`, `Papers.arxiv_1211_0308.fockCore`,
  `Papers.arxiv_1211_0308.dense_fockCore`, `Papers.arxiv_1211_0308.fockBasisCore`.
* `Papers.arxiv_1211_0308.annihilCore`, `Papers.arxiv_1211_0308.createCore`,
  `Papers.arxiv_1211_0308.annihilCore_fockBasis_zero`,
  `Papers.arxiv_1211_0308.annihilCore_fockBasis_succ`,
  `Papers.arxiv_1211_0308.createCore_fockBasis`,
  `Papers.arxiv_1211_0308.annihilCore_isFormalAdjoint_createCore`,
  `Papers.arxiv_1211_0308.qHeisenberg_fockCore`.
* `Papers.arxiv_1211_0308.posOpCore`, `Papers.arxiv_1211_0308.momOpCore`,
  `Papers.arxiv_1211_0308.posOpCore_isSymmetric`,
  `Papers.arxiv_1211_0308.momOpCore_isSymmetric`,
  `Papers.arxiv_1211_0308.thetaComm_fockCore`,
  `Papers.arxiv_1211_0308.theta_uncertainty_fockCore`,
  `Papers.arxiv_1211_0308.posOpCore_matrixElement`,
  `Papers.arxiv_1211_0308.momOpCore_matrixElement`.
* `Papers.arxiv_1211_0308.coreToPMap`, `Papers.arxiv_1211_0308.annihilPMap`,
  `Papers.arxiv_1211_0308.createPMap`, `Papers.arxiv_1211_0308.posPMap`,
  `Papers.arxiv_1211_0308.momPMap`, `Papers.arxiv_1211_0308.posJacobiOffDiag`,
  `Papers.arxiv_1211_0308.posPMap_eq_minimalHalfLineJacobi`.

## Source correspondence

Corresponds to `main.tex` (Section 2, lines 346–419):
* `\label{comr}` (lines 346–356): `qHeisenberg_fockCore_end`, `qHeisenberg_fockCore`.
* `\label{Harmonic2b}` (lines 366–374): `FockSpace`, `fockBasis`, `orthonormal_fockBasis`,
  `annihilCore_fockBasis_zero`, `annihilCore_fockBasis_succ`, `createCore_fockBasis`.
* Lines 389–419: `posOpCore_matrixElement`, `momOpCore_matrixElement`,
  `posJacobiOffDiag`, `posPMap_eq_minimalHalfLineJacobi`.

## Formalization Notes

None (the admissible parameter domain $\alpha, \beta > 0, \alpha\beta < 1$ is documented in
`DeformationAlgebra.lean`).
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace LinearPMap

namespace Papers.arxiv_1211_0308

section FockSpaceDef

/-- The $q$-deformed Fock space $\mathcal{F} = \ell^2(\mathbb{N}; \mathbb{C})$. -/
abbrev FockSpace := lp (fun _ : ℕ ↦ ℂ) 2

/-- The $n$-th orthonormal Fock basis vector $|n, q\rangle \in \ell^2(\mathbb{N}; \mathbb{C})$. -/
def fockBasis (n : ℕ) : FockSpace := lp.single 2 n (1 : ℂ)

lemma fockBasis_def (n : ℕ) : fockBasis n = lp.single 2 n (1 : ℂ) := by rfl

@[simp, grind =] lemma fockBasis_apply (n m : ℕ) :
    fockBasis n m = if m = n then (1 : ℂ) else 0 := by
  classical simp [fockBasis_def, lp.single_apply, Pi.single_apply]

@[simp] lemma norm_fockBasis (n : ℕ) : ‖fockBasis n‖ = 1 := by
  rw [fockBasis_def, lp.norm_single]; · simp
  · norm_num

lemma fockBasis_ne_zero (n : ℕ) : fockBasis n ≠ 0 := by
  intro h; have := norm_fockBasis n; rw [h, norm_zero] at this; exact zero_ne_one this

@[simp] lemma inner_fockBasis_left (n : ℕ) (g : FockSpace) : ⟪fockBasis n, g⟫_ℂ = g n := by
  simp [fockBasis_def, lp.inner_single_left]

@[simp] lemma inner_fockBasis_right (f : FockSpace) (n : ℕ) :
    ⟪f, fockBasis n⟫_ℂ = starRingEnd ℂ (f n) := by rw [← inner_conj_symm, inner_fockBasis_left]

@[grind =] lemma inner_fockBasis (m n : ℕ) :
    ⟪fockBasis m, fockBasis n⟫_ℂ = if m = n then (1 : ℂ) else 0 := by
  rw [inner_fockBasis_left, fockBasis_apply]

lemma inner_fockBasis_self (n : ℕ) : ⟪fockBasis n, fockBasis n⟫_ℂ = 1 := by simp

/-- The family `{fockBasis n}` is orthonormal in `FockSpace`. -/
theorem orthonormal_fockBasis : Orthonormal ℂ fockBasis :=
  orthonormal_iff_ite.mpr fun m n ↦ inner_fockBasis m n

/-- The finite-support dense core $\mathcal{D} \subset \mathcal{F}$. -/
def fockCore : Submodule ℂ FockSpace := JacobiOperator.finiteSupportSubmodule

lemma fockCore_def : fockCore = JacobiOperator.finiteSupportSubmodule := by rfl

lemma fockBasis_mem_fockCore (n : ℕ) : fockBasis n ∈ fockCore := by
  exact JacobiOperator.single_mem_finiteSupportSubmodule n

/-- Membership characterization for `fockCore`. -/
theorem mem_fockCore_iff (f : FockSpace) :
    f ∈ fockCore ↔ Set.Finite (Function.support (f : ℕ → ℂ)) :=
  JacobiOperator.mem_finiteSupportSubmodule_iff f

/-- The finite-support Fock core is dense in `FockSpace`. -/
theorem dense_fockCore : Dense (fockCore : Set FockSpace) :=
  JacobiOperator.dense_finiteSupportSubmodule

/-- The $n$-th Fock basis vector viewed as an element of `fockCore`. -/
def fockBasisCore (n : ℕ) : fockCore := ⟨fockBasis n, fockBasis_mem_fockCore n⟩

lemma fockBasisCore_def (n : ℕ) :
    fockBasisCore n = ⟨fockBasis n, fockBasis_mem_fockCore n⟩ := by rfl

@[simp, grind =] lemma coe_fockBasisCore (n : ℕ) : (fockBasisCore n : FockSpace) = fockBasis n := by
  rfl

lemma norm_fockBasisCore (n : ℕ) : ‖fockBasisCore n‖ = 1 := by exact norm_fockBasis n

lemma isNormalizedState_fockBasisCore (n : ℕ) :
    QuantumInformation.IsNormalizedState (fockBasisCore n) := by
  rw [QuantumInformation.isNormalizedState_iff, norm_fockBasisCore]

lemma fockBasisCore_ne_zero (n : ℕ) : fockBasisCore n ≠ 0 := fun h ↦
  fockBasis_ne_zero n (congrArg Subtype.val h)

@[grind =] lemma inner_fockBasisCore (m n : ℕ) :
    ⟪fockBasisCore m, fockBasisCore n⟫_ℂ = if m = n then (1 : ℂ) else 0 := by
  exact inner_fockBasis m n

/-- Closed form $[n]_{q(\alpha, \beta)} = (1 - q(\alpha, \beta)^n) / (1 - q(\alpha, \beta))$. -/
theorem qInt_qParam_eq_one_sub_pow_div {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    (n : ℕ) : QAnalogue.qInt (qParam α β) n = (1 - qParam α β ^ n) / (1 - qParam α β) :=
  QCalculus.qInt_eq_one_sub_pow_div (qParam_ne_one hα hβ hαβ) n

/-- Strict positivity $0 < [n]_{q(\alpha, \beta)}$ for $n > 0$ on $\alpha, \beta > 0$,
$\alpha\beta < 1$. -/
theorem qInt_qParam_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) {n : ℕ}
    (hn : 0 < n) : 0 < QAnalogue.qInt (qParam α β) n :=
  QCalculus.qInt_pos (qParam_pos hα hβ hαβ).le hn

private lemma memℓp_of_finite_support {g : ℕ → ℂ} (hg : Set.Finite (Function.support g)) :
    Memℓp g 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  refine summable_of_ne_finset_zero (s := hg.toFinset) fun n hn ↦ ?_
  have hgn : g n = 0 := by simpa [Set.Finite.mem_toFinset, Function.mem_support] using hn
  simp [hgn]

/-- Formal coordinate action of $\hat{b}$: $(\hat{b} f)_n = \sqrt{[n+1]_q}\, f_{n+1}$. -/
def annihilFormal (q : ℝ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  (Real.sqrt (QAnalogue.qInt q (n + 1)) : ℂ) * f (n + 1)

lemma annihilFormal_def (q : ℝ) (f : ℕ → ℂ) :
    annihilFormal q f = fun n ↦ (Real.sqrt (QAnalogue.qInt q (n + 1)) : ℂ) * f (n + 1) := by rfl

@[simp, grind =] lemma annihilFormal_apply (q : ℝ) (f : ℕ → ℂ) (n : ℕ) :
    annihilFormal q f n = (Real.sqrt (QAnalogue.qInt q (n + 1)) : ℂ) * f (n + 1) := by rfl

/-- Formal coordinate action of $\hat{b}^\dagger$: $(\hat{b}^\dagger f)_0 = 0$ and
$(\hat{b}^\dagger f)_{n+1} = \sqrt{[n+1]_q}\, f_n$. -/
def createFormal (q : ℝ) (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => (Real.sqrt (QAnalogue.qInt q (n + 1)) : ℂ) * f n

@[simp, grind =] lemma createFormal_zero (q : ℝ) (f : ℕ → ℂ) : createFormal q f 0 = 0 := by rfl

@[simp, grind =] lemma createFormal_succ (q : ℝ) (f : ℕ → ℂ) (n : ℕ) :
    createFormal q f (n + 1) = (Real.sqrt (QAnalogue.qInt q (n + 1)) : ℂ) * f n := by rfl

private lemma finite_support_annihilFormal (q : ℝ) {f : ℕ → ℂ}
    (hf : Set.Finite (Function.support f)) :
    Set.Finite (Function.support (annihilFormal q f)) := by
  refine (hf.toFinset.image (· - 1)).finite_toSet.subset fun n hn ↦ ?_
  by_contra hnt
  have h1 : n + 1 ∉ hf.toFinset := fun h ↦
    hnt (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n + 1, h, Nat.add_sub_cancel n 1⟩))
  have hf1 : f (n + 1) = 0 := by simpa [Set.Finite.mem_toFinset, Function.mem_support] using h1
  exact hn (by simp [annihilFormal_apply, hf1])

private lemma finite_support_createFormal (q : ℝ) {f : ℕ → ℂ}
    (hf : Set.Finite (Function.support f)) :
    Set.Finite (Function.support (createFormal q f)) := by
  refine (hf.toFinset.image (· + 1)).finite_toSet.subset fun n hn ↦ ?_
  cases n with
  | zero => exact False.elim (hn (createFormal_zero q f))
  | succ k =>
    by_contra hnt
    have h1 : k ∉ hf.toFinset := fun h ↦
      hnt (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, h, rfl⟩))
    have hfk : f k = 0 := by simpa [Set.Finite.mem_toFinset, Function.mem_support] using h1
    exact hn (by simp [createFormal_succ, hfk])

/-- The $q$-deformed annihilation operator $\hat{b}$ on `fockCore`. -/
def annihilCore (q : ℝ) : fockCore →ₗ[ℂ] fockCore where
  toFun u :=
    let hfin := finite_support_annihilFormal q ((mem_fockCore_iff u.1).mp u.2)
    ⟨⟨annihilFormal q (u : FockSpace), memℓp_of_finite_support hfin⟩,
      (mem_fockCore_iff _).mpr hfin⟩
  map_add' u v := by
    apply Subtype.ext; ext n
    simp only [annihilFormal_apply, Submodule.coe_add, lp.coeFn_add, Pi.add_apply]; ring
  map_smul' c u := by
    apply Subtype.ext; ext n
    simp only [annihilFormal_apply, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]; ring

@[simp, grind =]
lemma annihilCore_apply_coord (q : ℝ) (u : fockCore) (n : ℕ) :
    (annihilCore q u : FockSpace) n = annihilFormal q (u : FockSpace) n := by rfl

/-- The $q$-deformed creation operator $\hat{b}^\dagger$ on `fockCore`. -/
def createCore (q : ℝ) : fockCore →ₗ[ℂ] fockCore where
  toFun u :=
    let hfin := finite_support_createFormal q ((mem_fockCore_iff u.1).mp u.2)
    ⟨⟨createFormal q (u : FockSpace), memℓp_of_finite_support hfin⟩,
      (mem_fockCore_iff _).mpr hfin⟩
  map_add' u v := by
    apply Subtype.ext; ext n
    cases n with
    | zero =>
      change createFormal q ((u + v : fockCore) : FockSpace) 0 =
        createFormal q (u : FockSpace) 0 + createFormal q (v : FockSpace) 0
      rw [createFormal_zero, createFormal_zero, createFormal_zero, add_zero]
    | succ k =>
      simp only [createFormal_succ, Submodule.coe_add, lp.coeFn_add, Pi.add_apply]; ring
  map_smul' c u := by
    apply Subtype.ext; ext n
    cases n with
    | zero =>
      change createFormal q ((c • u : fockCore) : FockSpace) 0 =
        c * createFormal q (u : FockSpace) 0
      rw [createFormal_zero, createFormal_zero, mul_zero]
    | succ k =>
      simp only [createFormal_succ, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply]; ring

@[simp, grind =]
lemma createCore_apply_coord (q : ℝ) (u : fockCore) (n : ℕ) :
    (createCore q u : FockSpace) n = createFormal q (u : FockSpace) n := by rfl

/-- Vacuum annihilation $\hat{b}|0, q\rangle = 0$. -/
@[simp]
theorem annihilCore_fockBasis_zero (q : ℝ) : annihilCore q (fockBasisCore 0) = 0 := by
  apply Subtype.ext; ext n; simp [annihilFormal_apply]

/-- Action of $\hat{b}$ on excited states:
$\hat{b}|n+1, q\rangle = \sqrt{[n+1]_q}|n, q\rangle$. -/
theorem annihilCore_fockBasis_succ (q : ℝ) (n : ℕ) :
    annihilCore q (fockBasisCore (n + 1)) =
      (Real.sqrt (QAnalogue.qInt q (n + 1)) : ℂ) • fockBasisCore n := by
  apply Subtype.ext; ext m
  simp only [annihilCore_apply_coord, annihilFormal_apply, coe_fockBasisCore, fockBasis_apply,
    Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs with h1 h2
  · have hmn : m = n := by omega
    subst hmn; simp
  · omega
  · omega
  · simp

/-- Action of $\hat{b}^\dagger$ on basis states:
$\hat{b}^\dagger |n, q\rangle = \sqrt{[n+1]_q}|n+1, q\rangle$. -/
theorem createCore_fockBasis (q : ℝ) (n : ℕ) :
    createCore q (fockBasisCore n) =
      (Real.sqrt (QAnalogue.qInt q (n + 1)) : ℂ) • fockBasisCore (n + 1) := by
  apply Subtype.ext; ext m
  cases m with
  | zero =>
    simp only [createCore_apply_coord, createFormal_zero, Submodule.coe_smul, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, coe_fockBasisCore, fockBasis_apply, Nat.zero_ne_add_one,
      ↓reduceIte, mul_zero]
  | succ k =>
    simp only [createCore_apply_coord, createFormal_succ, coe_fockBasisCore, fockBasis_apply,
      Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    split_ifs with h1 h2
    · subst h1; simp
    · omega
    · omega
    · simp

/-- Formal adjointness $\langle \hat{b} u, v \rangle = \langle u, \hat{b}^\dagger v \rangle$
on `fockCore`. -/
theorem annihilCore_isFormalAdjoint_createCore (q : ℝ) (u v : fockCore) :
    ⟪annihilCore q u, v⟫_ℂ = ⟪u, createCore q v⟫_ℂ := by
  obtain ⟨x, hx⟩ := u
  have hmem : ∀ y, y ∈ Submodule.span ℂ (Set.range fun n : ℕ ↦ lp.single 2 n (1 : ℂ)) →
      y ∈ fockCore := fun y hy ↦ by rwa [fockCore_def, JacobiOperator.finiteSupportSubmodule_def]
  have hxs : x ∈ Submodule.span ℂ (Set.range fun n : ℕ ↦ lp.single 2 n (1 : ℂ)) := by
    rwa [fockCore_def, JacobiOperator.finiteSupportSubmodule_def] at hx
  refine Submodule.span_induction
    (p := fun y hy ↦ ⟪(annihilCore q ⟨y, hmem y hy⟩ : FockSpace), (v : FockSpace)⟫_ℂ =
      ⟪y, (createCore q v : FockSpace)⟫_ℂ)
    ?_ ?_ ?_ ?_ hxs
  · rintro _ ⟨n, rfl⟩
    cases n with
    | zero =>
      change ⟪(annihilCore q (fockBasisCore 0) : FockSpace), (v : FockSpace)⟫_ℂ =
        ⟪fockBasis 0, (createCore q v : FockSpace)⟫_ℂ
      rw [annihilCore_fockBasis_zero]; simp [createFormal_zero]
    | succ k =>
      change ⟪(annihilCore q (fockBasisCore (k + 1)) : FockSpace), (v : FockSpace)⟫_ℂ =
        ⟪fockBasis (k + 1), (createCore q v : FockSpace)⟫_ℂ
      rw [annihilCore_fockBasis_succ, Submodule.coe_smul, inner_smul_left]; simp [createFormal_succ]
  · change ⟪(annihilCore q 0 : FockSpace), (v : FockSpace)⟫_ℂ = ⟪0, _⟫_ℂ; simp
  · intro x₁ x₂ hx₁ hx₂ ih₁ ih₂
    have hadd := (annihilCore q).map_add ⟨x₁, hmem _ hx₁⟩ ⟨x₂, hmem _ hx₂⟩
    change ⟪(annihilCore q (⟨x₁, hmem _ hx₁⟩ + ⟨x₂, hmem _ hx₂⟩) : FockSpace), _⟫_ℂ = _
    rw [hadd, Submodule.coe_add, inner_add_left, inner_add_left, ih₁, ih₂]
  · intro c x₁ hx₁ ih₁
    have hsmul := (annihilCore q).map_smul c ⟨x₁, hmem _ hx₁⟩
    change ⟪(annihilCore q (c • ⟨x₁, hmem _ hx₁⟩) : FockSpace), _⟫_ℂ = _
    rw [hsmul, Submodule.coe_smul, inner_smul_left, inner_smul_left, ih₁]

/-- Symmetric formal adjointness $\langle \hat{b}^\dagger u, v \rangle =
\langle u, \hat{b} v \rangle$ on `fockCore`. -/
theorem createCore_isFormalAdjoint_annihilCore (q : ℝ) (u v : fockCore) :
    ⟪createCore q u, v⟫_ℂ = ⟪u, annihilCore q v⟫_ℂ := by
  rw [← inner_conj_symm (createCore q u) v, ← annihilCore_isFormalAdjoint_createCore q v u,
    inner_conj_symm]

/-- Coordinatewise action $(\hat{b}\hat{b}^\dagger u)_n = [n+1]_q u_n$ for $q \ge 0$. -/
theorem annihilCore_createCore_apply_coord {q : ℝ} (hq : 0 ≤ q) (u : fockCore) (n : ℕ) :
    (annihilCore q (createCore q u) : FockSpace) n =
      ((QAnalogue.qInt q (n + 1) : ℝ) : ℂ) * (u : FockSpace) n := by
  simp only [annihilCore_apply_coord, annihilFormal_apply, createCore_apply_coord,
    createFormal_succ, ← mul_assoc]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (QCalculus.qInt_pos hq (Nat.succ_pos n)).le]

/-- Coordinatewise action $(\hat{b}^\dagger\hat{b} u)_n = [n]_q u_n$ for $q \ge 0$. -/
theorem createCore_annihilCore_apply_coord {q : ℝ} (hq : 0 ≤ q) (u : fockCore) (n : ℕ) :
    (createCore q (annihilCore q u) : FockSpace) n =
      ((QAnalogue.qInt q n : ℝ) : ℂ) * (u : FockSpace) n := by
  cases n with
  | zero => simp [createFormal_zero]
  | succ k =>
    simp only [createCore_apply_coord, createFormal_succ, annihilCore_apply_coord,
      annihilFormal_apply, ← mul_assoc]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (QCalculus.qInt_pos hq (Nat.succ_pos k)).le]

/-- Eigenvalue equation $\hat{b}\hat{b}^\dagger |n, q\rangle = [n+1]_q |n, q\rangle$. -/
theorem annihilCore_createCore_fockBasis {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    annihilCore q (createCore q (fockBasisCore n)) =
      ((QAnalogue.qInt q (n + 1) : ℝ) : ℂ) • fockBasisCore n := by
  apply Subtype.ext; ext m
  rw [annihilCore_createCore_apply_coord hq, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, coe_fockBasisCore, fockBasis_apply]
  split_ifs with h
  · subst h; simp
  · simp

/-- Eigenvalue equation $\hat{b}^\dagger\hat{b} |n, q\rangle = [n]_q |n, q\rangle$. -/
theorem createCore_annihilCore_fockBasis {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    createCore q (annihilCore q (fockBasisCore n)) =
      ((QAnalogue.qInt q n : ℝ) : ℂ) • fockBasisCore n := by
  apply Subtype.ext; ext m
  rw [createCore_annihilCore_apply_coord hq, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, coe_fockBasisCore, fockBasis_apply]
  split_ifs with h
  · subst h; simp
  · simp

/-- **$q$-Heisenberg relation** in `Module.End ℂ fockCore`:
$\hat{b}\hat{b}^\dagger - q \hat{b}^\dagger\hat{b} = 1$ for every $q \ge 0$. -/
theorem qHeisenberg_fockCore_end {q : ℝ} (hq : 0 ≤ q) :
    annihilCore q * createCore q - (q : ℂ) • (createCore q * annihilCore q) = 1 := by
  ext u n
  change (annihilCore q (createCore q u) : FockSpace) n -
      (q : ℂ) * (createCore q (annihilCore q u) : FockSpace) n = (u : FockSpace) n
  rw [annihilCore_createCore_apply_coord hq, createCore_annihilCore_apply_coord hq, ← mul_assoc,
    ← sub_mul]
  have hrec : ((QAnalogue.qInt q (n + 1) : ℝ) : ℂ) -
      (q : ℂ) * ((QAnalogue.qInt q n : ℝ) : ℂ) = 1 := by
    have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (QAnalogue.qInt_succ' q n)
    push_cast at h; linear_combination h
  rw [hrec, one_mul]

/-- Pointwise **$q$-Heisenberg relation** on `fockCore`. -/
theorem qHeisenberg_fockCore {q : ℝ} (hq : 0 ≤ q) (u : fockCore) :
    annihilCore q (createCore q u) - (q : ℂ) • createCore q (annihilCore q u) = u :=
  LinearMap.congr_fun (qHeisenberg_fockCore_end hq) u

/-- The deformed position operator $\hat{x} = m_\alpha^{-1}(\hat{b}^\dagger + \hat{b})$ on
`fockCore`. -/
def posOpCore (α β : ℝ) : fockCore →ₗ[ℂ] fockCore :=
  xOfB α β (annihilCore (qParam α β)) (createCore (qParam α β))

lemma posOpCore_def (α β : ℝ) :
    posOpCore α β =
      (mAlpha α β : ℂ)⁻¹ • (createCore (qParam α β) + annihilCore (qParam α β)) :=
  xOfB_def α β (annihilCore (qParam α β)) (createCore (qParam α β))

/-- The deformed momentum operator $\hat{p} = i m_\beta^{-1}(\hat{b}^\dagger - \hat{b})$ on
`fockCore`. -/
def momOpCore (α β : ℝ) : fockCore →ₗ[ℂ] fockCore :=
  pOfB α β (annihilCore (qParam α β)) (createCore (qParam α β))

lemma momOpCore_def (α β : ℝ) :
    momOpCore α β =
      (Complex.I * (mBeta α β : ℂ)⁻¹) •
        (createCore (qParam α β) - annihilCore (qParam α β)) :=
  pOfB_def α β (annihilCore (qParam α β)) (createCore (qParam α β))

/-- Symmetry of `posOpCore α β` on `fockCore`. -/
theorem posOpCore_isSymmetric (α β : ℝ) : (posOpCore α β).IsSymmetric := by
  intro u v
  rw [posOpCore_def]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, map_inv₀, Complex.conj_ofReal,
    createCore_isFormalAdjoint_annihilCore, annihilCore_isFormalAdjoint_createCore, add_comm]

/-- Symmetry of `momOpCore α β` on `fockCore`. -/
theorem momOpCore_isSymmetric (α β : ℝ) : (momOpCore α β).IsSymmetric := by
  intro u v
  rw [momOpCore_def]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right, map_mul, Complex.conj_I, map_inv₀, Complex.conj_ofReal,
    createCore_isFormalAdjoint_annihilCore, annihilCore_isFormalAdjoint_createCore]
  ring

/-- **$\theta(\hat{x}, \hat{p})$ commutation relation** in `Module.End ℂ fockCore`. -/
theorem thetaComm_fockCore_end {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) :
    posOpCore α β * momOpCore α β - momOpCore α β * posOpCore α β =
      Complex.I • (1 + (α : ℂ) • posOpCore α β ^ 2 + (β : ℂ) • momOpCore α β ^ 2) :=
  (thetaComm_xOfB_pOfB_iff hα hβ hαβ
    (annihilCore (qParam α β)) (createCore (qParam α β))).mpr
    (qHeisenberg_fockCore_end (qParam_pos hα hβ hαβ).le)

/-- Pointwise **$\theta(\hat{x}, \hat{p})$ commutation relation** on `fockCore`. -/
theorem thetaComm_fockCore {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    (u : fockCore) :
    posOpCore α β (momOpCore α β u) - momOpCore α β (posOpCore α β u) =
      Complex.I • (u + (α : ℂ) • posOpCore α β (posOpCore α β u) +
        (β : ℂ) • momOpCore α β (momOpCore α β u)) := by
  have h := thetaComm_fockCore_end hα hβ hαβ
  rw [sq, sq] at h
  exact LinearMap.congr_fun h u

/-- **Deformed uncertainty inequality** instantiated on `fockCore`. -/
theorem theta_uncertainty_fockCore {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    {ψ : fockCore} (hψ : QuantumInformation.IsNormalizedState ψ) :
    (1 / 2 : ℝ) *
        (1 + α * QuantumInformation.stdDev (posOpCore α β) ψ ^ 2 +
          β * QuantumInformation.stdDev (momOpCore α β) ψ ^ 2) ≤
      QuantumInformation.stdDev (posOpCore α β) ψ *
        QuantumInformation.stdDev (momOpCore α β) ψ :=
  theta_uncertainty hα.le hβ.le (posOpCore_isSymmetric α β) (momOpCore_isSymmetric α β) hψ
    (thetaComm_fockCore hα hβ hαβ ψ)

/-- Minimal position uncertainty on `fockCore`. -/
theorem posOpCore_min_uncertainty {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    {ψ : fockCore} (hψ : QuantumInformation.IsNormalizedState ψ) :
    Real.sqrt (β / (1 - α * β)) ≤ QuantumInformation.stdDev (posOpCore α β) ψ :=
  theta_min_pos_uncertainty hα.le hβ hαβ (posOpCore_isSymmetric α β)
    (momOpCore_isSymmetric α β) hψ (thetaComm_fockCore hα hβ hαβ ψ)

/-- Minimal momentum uncertainty on `fockCore`. -/
theorem momOpCore_min_uncertainty {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    {ψ : fockCore} (hψ : QuantumInformation.IsNormalizedState ψ) :
    Real.sqrt (α / (1 - α * β)) ≤ QuantumInformation.stdDev (momOpCore α β) ψ :=
  theta_min_mom_uncertainty hα hβ.le hαβ (posOpCore_isSymmetric α β)
    (momOpCore_isSymmetric α β) hψ (thetaComm_fockCore hα hβ hαβ ψ)

/-- Action of `posOpCore α β` on $|0, q\rangle$. -/
theorem posOpCore_fockBasis_zero (α β : ℝ) :
    posOpCore α β (fockBasisCore 0) =
      ((mAlpha α β : ℂ)⁻¹ * (Real.sqrt (QAnalogue.qInt (qParam α β) 1) : ℂ)) •
        fockBasisCore 1 := by
  rw [posOpCore_def, LinearMap.smul_apply, LinearMap.add_apply, createCore_fockBasis,
    annihilCore_fockBasis_zero, add_zero, smul_smul]

/-- Action of `posOpCore α β` on $|n+1, q\rangle$. -/
theorem posOpCore_fockBasis_succ (α β : ℝ) (n : ℕ) :
    posOpCore α β (fockBasisCore (n + 1)) =
      ((mAlpha α β : ℂ)⁻¹ * (Real.sqrt (QAnalogue.qInt (qParam α β) (n + 2)) : ℂ)) •
          fockBasisCore (n + 2) +
        ((mAlpha α β : ℂ)⁻¹ * (Real.sqrt (QAnalogue.qInt (qParam α β) (n + 1)) : ℂ)) •
          fockBasisCore n := by
  rw [posOpCore_def, LinearMap.smul_apply, LinearMap.add_apply, createCore_fockBasis,
    annihilCore_fockBasis_succ, smul_add, smul_smul, smul_smul]

/-- Action of `momOpCore α β` on $|0, q\rangle$. -/
theorem momOpCore_fockBasis_zero (α β : ℝ) :
    momOpCore α β (fockBasisCore 0) =
      ((Complex.I * (mBeta α β : ℂ)⁻¹) * (Real.sqrt (QAnalogue.qInt (qParam α β) 1) : ℂ)) •
        fockBasisCore 1 := by
  rw [momOpCore_def, LinearMap.smul_apply, LinearMap.sub_apply, createCore_fockBasis,
    annihilCore_fockBasis_zero, sub_zero, smul_smul]

/-- Action of `momOpCore α β` on $|n+1, q\rangle$. -/
theorem momOpCore_fockBasis_succ (α β : ℝ) (n : ℕ) :
    momOpCore α β (fockBasisCore (n + 1)) =
      ((Complex.I * (mBeta α β : ℂ)⁻¹) *
          (Real.sqrt (QAnalogue.qInt (qParam α β) (n + 2)) : ℂ)) •
          fockBasisCore (n + 2) -
        ((Complex.I * (mBeta α β : ℂ)⁻¹) *
            (Real.sqrt (QAnalogue.qInt (qParam α β) (n + 1)) : ℂ)) •
          fockBasisCore n := by
  rw [momOpCore_def, LinearMap.smul_apply, LinearMap.sub_apply, createCore_fockBasis,
    annihilCore_fockBasis_succ, smul_sub, smul_smul, smul_smul]

/-- Exact Fock-basis matrix elements of $\hat{x}$:
$\langle m, q | \hat{x} | n, q \rangle =
\frac{1}{m_\alpha}\sqrt{[n+1]_q}\,\delta_{m, n+1} +
\frac{1}{m_\alpha}\sqrt{[n]_q}\,\delta_{m+1, n}$. -/
theorem posOpCore_matrixElement (α β : ℝ) (m n : ℕ) :
    ⟪fockBasisCore m, posOpCore α β (fockBasisCore n)⟫_ℂ =
      ((mAlpha α β : ℂ)⁻¹ * (Real.sqrt (QAnalogue.qInt (qParam α β) (n + 1)) : ℂ)) *
          (if m = n + 1 then (1 : ℂ) else 0) +
        ((mAlpha α β : ℂ)⁻¹ * (Real.sqrt (QAnalogue.qInt (qParam α β) n) : ℂ)) *
          (if m + 1 = n then (1 : ℂ) else 0) := by
  cases n with
  | zero => rw [posOpCore_fockBasis_zero, inner_smul_right, inner_fockBasisCore]; simp
  | succ k =>
    rw [posOpCore_fockBasis_succ, inner_add_right, inner_smul_right, inner_smul_right,
      inner_fockBasisCore, inner_fockBasisCore]; simp

/-- Exact Fock-basis matrix elements of $\hat{p}$:
$\langle m, q | \hat{p} | n, q \rangle =
\frac{i}{m_\beta}\sqrt{[n+1]_q}\,\delta_{m, n+1} -
\frac{i}{m_\beta}\sqrt{[n]_q}\,\delta_{m+1, n}$. -/
theorem momOpCore_matrixElement (α β : ℝ) (m n : ℕ) :
    ⟪fockBasisCore m, momOpCore α β (fockBasisCore n)⟫_ℂ =
      ((Complex.I * (mBeta α β : ℂ)⁻¹) * (Real.sqrt (QAnalogue.qInt (qParam α β) (n + 1)) : ℂ)) *
          (if m = n + 1 then (1 : ℂ) else 0) -
        ((Complex.I * (mBeta α β : ℂ)⁻¹) * (Real.sqrt (QAnalogue.qInt (qParam α β) n) : ℂ)) *
          (if m + 1 = n then (1 : ℂ) else 0) := by
  cases n with
  | zero => rw [momOpCore_fockBasis_zero, inner_smul_right, inner_fockBasisCore]; simp
  | succ k =>
    rw [momOpCore_fockBasis_succ, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_fockBasisCore, inner_fockBasisCore]; simp

/-! ### Unbounded `LinearPMap` realizations and minimal Jacobi bridge -/

/-- Lift an endomorphism of `fockCore` to a densely defined partial linear map on `FockSpace`. -/
def coreToPMap (T : fockCore →ₗ[ℂ] fockCore) : FockSpace →ₗ.[ℂ] FockSpace where
  domain := fockCore
  toFun := fockCore.subtype.comp T

@[simp] lemma coreToPMap_domain (T : fockCore →ₗ[ℂ] fockCore) :
    (coreToPMap T).domain = fockCore := by rfl

lemma coreToPMap_apply_mem (T : fockCore →ₗ[ℂ] fockCore) {x : FockSpace}
    (hx : x ∈ (coreToPMap T).domain) :
    coreToPMap T ⟨x, hx⟩ = (T ⟨x, (coreToPMap_domain T) ▸ hx⟩ : FockSpace) := by rfl

lemma coreToPMap_apply (T : fockCore →ₗ[ℂ] fockCore) (u : fockCore)
    (hu : (u : FockSpace) ∈ (coreToPMap T).domain := (coreToPMap_domain T).symm ▸ u.2) :
    coreToPMap T ⟨(u : FockSpace), hu⟩ = (T u : FockSpace) := by rfl

lemma coreToPMap_isFormalAdjoint {S T : fockCore →ₗ[ℂ] fockCore}
    (h : ∀ u v : fockCore, ⟪S u, v⟫_ℂ = ⟪u, T v⟫_ℂ) :
    (coreToPMap S).IsFormalAdjoint (coreToPMap T) := h

lemma coreToPMap_isClosable {S T : fockCore →ₗ[ℂ] fockCore}
    (h : ∀ u v : fockCore, ⟪S u, v⟫_ℂ = ⟪u, T v⟫_ℂ) :
    (coreToPMap S).IsClosable :=
  (coreToPMap_isFormalAdjoint h).isClosable (by rw [coreToPMap_domain]; exact dense_fockCore)

/-- The $q$-deformed annihilation operator as a densely defined `LinearPMap`. -/
def annihilPMap (q : ℝ) : FockSpace →ₗ.[ℂ] FockSpace := coreToPMap (annihilCore q)

lemma annihilPMap_def (q : ℝ) : annihilPMap q = coreToPMap (annihilCore q) := by rfl

/-- The $q$-deformed creation operator as a densely defined `LinearPMap`. -/
def createPMap (q : ℝ) : FockSpace →ₗ.[ℂ] FockSpace := coreToPMap (createCore q)

lemma createPMap_def (q : ℝ) : createPMap q = coreToPMap (createCore q) := by rfl

/-- The deformed position operator as a densely defined `LinearPMap`. -/
def posPMap (α β : ℝ) : FockSpace →ₗ.[ℂ] FockSpace := coreToPMap (posOpCore α β)

lemma posPMap_def (α β : ℝ) : posPMap α β = coreToPMap (posOpCore α β) := by rfl

/-- The deformed momentum operator as a densely defined `LinearPMap`. -/
def momPMap (α β : ℝ) : FockSpace →ₗ.[ℂ] FockSpace := coreToPMap (momOpCore α β)

lemma momPMap_def (α β : ℝ) : momPMap α β = coreToPMap (momOpCore α β) := by rfl

/-- `annihilPMap q` and `createPMap q` are formal adjoints on `FockSpace`. -/
theorem annihilPMap_isFormalAdjoint_createPMap (q : ℝ) :
    (annihilPMap q).IsFormalAdjoint (createPMap q) :=
  coreToPMap_isFormalAdjoint (annihilCore_isFormalAdjoint_createCore q)

/-- `posPMap α β` is symmetric on `FockSpace`. -/
theorem posPMap_isFormalAdjoint (α β : ℝ) :
    (posPMap α β).IsFormalAdjoint (posPMap α β) :=
  coreToPMap_isFormalAdjoint (posOpCore_isSymmetric α β)

/-- `momPMap α β` is symmetric on `FockSpace`. -/
theorem momPMap_isFormalAdjoint (α β : ℝ) :
    (momPMap α β).IsFormalAdjoint (momPMap α β) :=
  coreToPMap_isFormalAdjoint (momOpCore_isSymmetric α β)

/-- `annihilPMap q` is closable on `FockSpace`. -/
theorem annihilPMap_isClosable (q : ℝ) : (annihilPMap q).IsClosable := by
  rw [annihilPMap_def]
  exact coreToPMap_isClosable (annihilCore_isFormalAdjoint_createCore q)

/-- `createPMap q` is closable on `FockSpace`. -/
theorem createPMap_isClosable (q : ℝ) : (createPMap q).IsClosable := by
  rw [createPMap_def]
  exact coreToPMap_isClosable (createCore_isFormalAdjoint_annihilCore q)

/-- `posPMap α β` is closable on `FockSpace`. -/
theorem posPMap_isClosable (α β : ℝ) : (posPMap α β).IsClosable :=
  (posPMap_isFormalAdjoint α β).isClosable
    (by rw [posPMap_def, coreToPMap_domain]; exact dense_fockCore)

/-- `momPMap α β` is closable on `FockSpace`. -/
theorem momPMap_isClosable (α β : ℝ) : (momPMap α β).IsClosable :=
  (momPMap_isFormalAdjoint α β).isClosable
    (by rw [momPMap_def, coreToPMap_domain]; exact dense_fockCore)

/-- The off-diagonal Jacobi sequence $a_n = m_\alpha^{-1}\sqrt{[n+1]_q}$ representing $\hat{x}$. -/
def posJacobiOffDiag (α β : ℝ) (n : ℕ) : ℝ :=
  (mAlpha α β)⁻¹ * Real.sqrt (QAnalogue.qInt (qParam α β) (n + 1))

lemma posJacobiOffDiag_def (α β : ℝ) (n : ℕ) :
    posJacobiOffDiag α β n =
      (mAlpha α β)⁻¹ * Real.sqrt (QAnalogue.qInt (qParam α β) (n + 1)) := by rfl

/-- `posPMap α β` coincides with the minimal half-line Jacobi operator with off-diagonal
sequence `posJacobiOffDiag α β` and zero diagonal. -/
theorem posPMap_eq_minimalHalfLineJacobi (α β : ℝ) :
    posPMap α β = JacobiOperator.minimalHalfLineJacobi (posJacobiOffDiag α β) 0 := by
  have hdom : (posPMap α β).domain =
      (JacobiOperator.minimalHalfLineJacobi (posJacobiOffDiag α β) 0).domain := by
    rw [JacobiOperator.minimalHalfLineJacobi_domain]; rfl
  refine LinearPMap.ext hdom (fun x hx hx' ↦ ?_)
  ext n
  change (posOpCore α β ⟨x, hx⟩ : FockSpace) n =
    JacobiOperator.minimalHalfLineJacobi (posJacobiOffDiag α β) 0 ⟨x, hx'⟩ n
  rw [posOpCore_def, JacobiOperator.minimalHalfLineJacobi_apply]
  cases n <;>
    simp only [LinearMap.smul_apply, LinearMap.add_apply, Submodule.coe_smul, Submodule.coe_add,
      lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      createCore_apply_coord, annihilCore_apply_coord, createFormal_zero, createFormal_succ,
      annihilFormal_apply, zero_add, JacobiOperator.halfLineFormalDiff_zero,
      JacobiOperator.halfLineFormalDiff_succ, Pi.zero_apply, Complex.ofReal_zero, zero_mul,
      add_zero, posJacobiOffDiag_def, Complex.ofReal_mul, Complex.ofReal_inv] <;>
    ring

end FockSpaceDef

end Papers.arxiv_1211_0308

end

end
