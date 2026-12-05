module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas F. G. Santiago, Renato Portugal,
   Nolmar Melo, "Non-Pauli Observables for CWS Codes", arXiv:1206.1566 (v1),
   https://arxiv.org/abs/1206.1566v1. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1206_1566.GraphState

/-!
# Real Stabilizer Algebra $\mathbb{R}[S]$ and Classification of Type-4 Observables

This module establishes the linear-algebraic structure of the real stabilizer group algebra
$\mathbb{R}[S]$ on `QubitSpace n` and proves Proposition 1, the classification
of low-weight type-$i$ observables ($i \le 3$), and Theorem 1 from Sections
2 and 3 of Douglas F. G. Santiago, Renato Portugal, and Nolmar Melo, *"Non-Pauli Observables for
CWS Codes"* (`arXiv:1206.1566v1`):

1. Linear independence of $\{\mathcal{S}^V\}_{V \in \mathbb{F}_2^n}$ over $\mathbb{C}$ and
   $\mathbb{R}$, unique expansion $A = \sum_{V \in \mathbb{F}_2^n} \alpha_V \mathcal{S}^V$ in
   $\mathbb{R}[S]$, and well-definedness of the type index $i$ of a type-$i$ observable.
2. **Proposition 1**: $A = \sum_V \alpha_V \mathcal{S}^V$ satisfies $A^2 = I$
   if and only if $\sum_V \alpha_V^2 = 1$ and $\sum_V \alpha_V \alpha_{V+U} = 0$ for every
   $U \in \mathbb{F}_2^n \setminus \{0\}$.
3. Characterization of type-1 observables as signed Pauli stabilizer elements $\pm \mathcal{S}^V$,
   and non-existence of type-0, type-2, and type-3 observables.
4. **Theorem 1**: $A$ is a type-4 observable if and only if
   $A = \pm \frac{1}{2} \mathcal{S}^V (-I + \mathcal{S}^{V_1} + \mathcal{S}^{V_2} +
   \mathcal{S}^{V_1 + V_2}) = \pm \mathcal{S}^V \mathcal{S}^{(V_1, V_2)}$ for some
   $V_1 \neq V_2 \in \mathbb{F}_2^n \setminus \{0\}$ and $V \in \mathbb{F}_2^n$.

## Main declarations

- `Papers.arxiv_1206_1566.linearIndependent_stabElem`,
  `Papers.arxiv_1206_1566.stabLinComb_injective`,
  `Papers.arxiv_1206_1566.mem_realStabSpan_iff`,
  `Papers.arxiv_1206_1566.existsUnique_stabLinComb_of_mem_realStabSpan`,
  `Papers.arxiv_1206_1566.isTypeObservable_unique_type`: linear independence of
  $\{\mathcal{S}^V\}$, unique coordinates in $\mathbb{R}[S]$, and uniqueness of observable type.
- `Papers.arxiv_1206_1566.stabLinComb_sq_eq_one_iff`: Proposition 1.
- `Papers.arxiv_1206_1566.isTypeObservable_one_iff`,
  `Papers.arxiv_1206_1566.not_isTypeObservable_two`,
  `Papers.arxiv_1206_1566.not_isTypeObservable_three`: type-1 Pauli characterization and absence
  of type-2 and type-3 observables (Section 2, line 153).
- `Papers.arxiv_1206_1566.isTypeObservable_four_iff`: Theorem 1.

## Source correspondence

- `cws-arxiv.tex` (`arXiv:1206.1566v1`):
  - Section 2, lines 136–154: `mem_realStabSpan_iff`,
    `existsUnique_stabLinComb_of_mem_realStabSpan`, `isTypeObservable_one_iff`,
    `not_isTypeObservable_two`, `not_isTypeObservable_three`.
  - Section 3, Proposition 1 (`\label{eqgeral}`, lines 159–181): `stabLinComb_sq_eq_one_iff`.
  - Section 3, Theorem 1 (`\label{teor:type4}`, Eq. (2) `\label{eqAtype4}`, lines 185–220):
    `isTypeObservable_four_iff`, `isTypeObservable_four_iff_eqAtype4`.

## Formalization Notes

None in Section 2 or Section 3 (Proposition 1 and Theorem 1).
-/

public section

namespace Papers.arxiv_1206_1566

open Matrix Finset QuantumInformation
open scoped InnerProductSpace

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

private lemma zmod2_vec_add_self {n : ℕ} (V : Fin n → ZMod 2) : V + V = 0 := by
  ext i
  exact zmod2_add_self (V i)

private lemma zmod2_vec_add_cancel_left {n : ℕ} (V U : Fin n → ZMod 2) : V + (V + U) = U := by
  rw [← add_assoc, zmod2_vec_add_self, zero_add]

private lemma zmod2_vec_add_cancel_right {n : ℕ} (V U : Fin n → ZMod 2) : (V + U) + U = V := by
  rw [add_assoc, zmod2_vec_add_self, add_zero]

private lemma zmod2_vec_add_eq_zero_iff {n : ℕ} {V U : Fin n → ZMod 2} :
    V + U = 0 ↔ V = U := by
  constructor
  · intro h
    calc V = (V + U) + U := (zmod2_vec_add_cancel_right V U).symm
      _ = U := by rw [h, zero_add]
  · rintro rfl
    exact zmod2_vec_add_self V

/-! ### 1. Linear Independence of $\{\mathcal{S}^V\}$ and Unique Coordinates in $\mathbb{R}[S]$ -/

/-- The map $V \mapsto \mathcal{S}^V \in \mathcal{G}_n$ is injective. -/
theorem stabElemPauli_injective {n : ℕ} (G : SimpleGraph (Fin n)) :
    Function.Injective (stabElemPauli G) := by
  intro V₁ V₂ h
  have hx := congr_arg pauliXVec h
  simpa [pauliXVec_stabElemPauli] using hx

/-- The operator map $V \mapsto \mathcal{S}^V$ on `QubitSpace n` is injective. -/
theorem stabElem_injective {n : ℕ} (G : SimpleGraph (Fin n)) :
    Function.Injective (stabElem G) := by
  intro V₁ V₂ h
  rw [stabElem_def, stabElem_def] at h
  exact stabElemPauli_injective G (pauliOp_injective h)

private lemma sum_zmodSign_dotProduct {n : ℕ} (W : Fin n → ZMod 2) :
    (∑ C : Fin n → ZMod 2, zmodSign (C ⬝ᵥ W)) = if W = 0 then (2 : ℝ) ^ n else 0 := by
  split_ifs with hW
  · subst hW
    simp [Finset.card_univ, ZMod.card 2]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hW
    have hWi : W i = 1 := by
      rcases zmod2_cases (W i) with h0 | h1
      · exact absurd h0 hi
      · exact h1
    let e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) := Equiv.addRight (Pi.single i 1)
    have hsum_eq :
        (∑ C : Fin n → ZMod 2, zmodSign (C ⬝ᵥ W)) =
          -(∑ C : Fin n → ZMod 2, zmodSign (C ⬝ᵥ W)) := by
      conv_lhs => rw [← Equiv.sum_comp e (fun C ↦ zmodSign (C ⬝ᵥ W))]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      simp [e, add_dotProduct, single_dotProduct, hWi, zmodSign_add]
    linarith

/-- The $2^n$ stabilizer operators $\{\mathcal{S}^V\}_{V \in \mathbb{F}_2^n}$ are linearly
independent over $\mathbb{C}$ in $\mathrm{End}_{\mathbb{C}}(\mathrm{QubitSpace}(n))$
(Section 2, lines 148–149). -/
theorem linearIndependent_complex_stabElem {n : ℕ} (G : SimpleGraph (Fin n)) :
    LinearIndependent ℂ (stabElem G) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc U
  have happ : ∀ C : Fin n → ZMod 2,
      (∑ V : Fin n → ZMod 2, c V * (zmodSign (C ⬝ᵥ V) : ℂ)) = 0 := by
    intro C
    have h0 := congr_arg (fun f : QubitSpace n →ₗ[ℂ] QubitSpace n ↦
      f (pauliZProd C (graphState G))) hc
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      stabElem_pauliZProd_graphState, smul_smul, ← Finset.sum_smul] at h0
    exact (smul_eq_zero.mp h0).resolve_right (pauliZProd_graphState_ne_zero G C)
  have hsum :
      (∑ C : Fin n → ZMod 2,
        (∑ V : Fin n → ZMod 2, c V * (zmodSign (C ⬝ᵥ V) : ℂ)) *
          (zmodSign (C ⬝ᵥ U) : ℂ)) = 0 := by
    simp [happ]
  have hswap :
      (∑ C : Fin n → ZMod 2,
        (∑ V : Fin n → ZMod 2, c V * (zmodSign (C ⬝ᵥ V) : ℂ)) *
          (zmodSign (C ⬝ᵥ U) : ℂ)) =
        c U * ((2 : ℂ) ^ n) := by
    calc _ = ∑ C : Fin n → ZMod 2, ∑ V : Fin n → ZMod 2,
            c V * (zmodSign (C ⬝ᵥ (V + U)) : ℂ) := by
          refine Finset.sum_congr rfl fun C _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun V _ ↦ ?_
          rw [mul_assoc, ← Complex.ofReal_mul, ← zmodSign_add, dotProduct_add]
      _ = ∑ V : Fin n → ZMod 2,
            c V * (∑ C : Fin n → ZMod 2, (zmodSign (C ⬝ᵥ (V + U)) : ℂ)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun V _ ↦ ?_
          rw [← Finset.mul_sum]
      _ = c U * ((2 : ℂ) ^ n) := by
          rw [Finset.sum_eq_single U]
          · have hs := sum_zmodSign_dotProduct (0 : Fin n → ZMod 2)
            rw [zmod2_vec_add_self, ← Complex.ofReal_sum, hs]
            simp
          · intro V _ hVU
            have hne : V + U ≠ 0 := mt zmod2_vec_add_eq_zero_iff.mp hVU
            have hs := sum_zmodSign_dotProduct (V + U)
            rw [← Complex.ofReal_sum, hs]
            simp [hne]
          · intro hU
            exact absurd (Finset.mem_univ U) hU
  rw [hswap] at hsum
  exact (mul_eq_zero.mp hsum).resolve_right (pow_ne_zero n two_ne_zero)

/-- The stabilizer operators $\{\mathcal{S}^V\}_{V \in \mathbb{F}_2^n}$ are linearly independent
over $\mathbb{R}$. -/
theorem linearIndependent_stabElem {n : ℕ} (G : SimpleGraph (Fin n)) :
    LinearIndependent ℝ (stabElem G) := by
  rw [Fintype.linearIndependent_iff]
  intro α hα V
  have hαC : (∑ U : Fin n → ZMod 2, (α U : ℂ) • stabElem G U) = 0 := by
    simpa [Complex.real_smul] using hα
  exact Complex.ofReal_eq_zero.mp
    (Fintype.linearIndependent_iff.mp (linearIndependent_complex_stabElem G)
      (fun U ↦ (α U : ℂ)) hαC V)

/-- Coordinates in $A = \sum_{V \in \mathbb{F}_2^n} \alpha_V \mathcal{S}^V$ are unique
(Section 2, line 148). -/
theorem stabLinComb_injective {n : ℕ} (G : SimpleGraph (Fin n)) :
    Function.Injective (stabLinComb G) := by
  intro α β h
  rw [stabLinComb_def, stabLinComb_def] at h
  have hsub : ∑ V : Fin n → ZMod 2, (α V - β V) • stabElem G V = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  ext V
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (linearIndependent_stabElem G) _ hsub V)

@[simp]
lemma stabLinComb_single {n : ℕ} (G : SimpleGraph (Fin n)) (V : Fin n → ZMod 2) (r : ℝ) :
    stabLinComb G (Pi.single V r) = r • stabElem G V := by
  rw [stabLinComb_def, Finset.sum_eq_single V]
  · simp
  · intro U _ hUV
    simp [Pi.single_eq_of_ne hUV]
  · intro hV
    exact absurd (Finset.mem_univ V) hV

/-- Group-algebra convolution law for real stabilizer combinations:
$(\sum_V \alpha_V \mathcal{S}^V)(\sum_W \beta_W \mathcal{S}^W) =
\sum_U (\sum_V \alpha_V \beta_{V+U}) \mathcal{S}^U$. -/
theorem stabLinComb_mul {n : ℕ} (G : SimpleGraph (Fin n))
    (α β : (Fin n → ZMod 2) → ℝ) :
    stabLinComb G α * stabLinComb G β =
      stabLinComb G (fun U ↦ ∑ V : Fin n → ZMod 2, α V * β (V + U)) := by
  rw [stabLinComb_def, stabLinComb_def, stabLinComb_def, Finset.sum_mul]
  have hinner : ∀ V : Fin n → ZMod 2,
      (α V • stabElem G V) * (∑ W : Fin n → ZMod 2, β W • stabElem G W) =
        ∑ U : Fin n → ZMod 2, (α V * β (V + U)) • stabElem G U := by
    intro V
    rw [Finset.mul_sum]
    conv_lhs =>
      rw [← Equiv.sum_comp (Equiv.addLeft V)
        (fun W ↦ (α V • stabElem G V) * (β W • stabElem G W))]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    change (α V • stabElem G V) * (β (V + U) • stabElem G (V + U)) = _
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← stabElem_add, zmod2_vec_add_cancel_left]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [Finset.sum_smul]

/-- Every element of `stabLinComb G` belongs to the real stabilizer subalgebra `realStabSpan G`. -/
theorem stabLinComb_mem_realStabSpan {n : ℕ} (G : SimpleGraph (Fin n))
    (α : (Fin n → ZMod 2) → ℝ) :
    stabLinComb G α ∈ realStabSpan G := by
  rw [stabLinComb_def]
  refine sum_mem fun V _ ↦ Subalgebra.smul_mem _ ?_ _
  rw [realStabSpan_def]
  exact Algebra.subset_adjoin
    ⟨stabElemPauli G V, stabElemPauli_mem_stabSubgroup G V, (stabElem_def G V).symm⟩

/-- Exact coordinate characterization of $\mathbb{R}[S]$: an operator belongs to `realStabSpan G`
iff it has the form $\sum_{V \in \mathbb{F}_2^n} \alpha_V \mathcal{S}^V$. -/
theorem mem_realStabSpan_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (A : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    A ∈ realStabSpan G ↔ ∃ α : (Fin n → ZMod 2) → ℝ, A = stabLinComb G α := by
  constructor
  · intro hA
    rw [realStabSpan_def] at hA
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨g, hg, rfl⟩
      obtain ⟨V, rfl⟩ := (mem_stabSubgroup_iff G g).mp hg
      exact ⟨Pi.single V 1, by simp [stabElem_def]⟩
    · intro r
      refine ⟨Pi.single 0 r, ?_⟩
      rw [stabLinComb_single, stabElem_zero, Algebra.algebraMap_eq_smul_one]
    · rintro x y _ _ ⟨α, rfl⟩ ⟨β, rfl⟩
      exact ⟨α + β, (stabLinComb_add G α β).symm⟩
    · rintro x y _ _ ⟨α, rfl⟩ ⟨β, rfl⟩
      exact ⟨fun U ↦ ∑ V, α V * β (V + U), stabLinComb_mul G α β⟩
  · rintro ⟨α, rfl⟩
    exact stabLinComb_mem_realStabSpan G α

/-- Unique expansion theorem for $\mathbb{R}[S]$ (Section 2, lines 137–149): every
$A \in \mathbb{R}[S]$ admits a unique real coefficient vector $\alpha : \mathbb{F}_2^n \to
\mathbb{R}$ such that $A = \sum_V \alpha_V \mathcal{S}^V$. -/
theorem existsUnique_stabLinComb_of_mem_realStabSpan {n : ℕ} (G : SimpleGraph (Fin n))
    {A : QubitSpace n →ₗ[ℂ] QubitSpace n} (hA : A ∈ realStabSpan G) :
    ∃! α : (Fin n → ZMod 2) → ℝ, A = stabLinComb G α := by
  obtain ⟨α, rfl⟩ := (mem_realStabSpan_iff G A).mp hA
  exact ⟨α, rfl, fun β hβ ↦ (stabLinComb_injective G hβ).symm⟩

/-- Equivalent coordinate characterization of `IsTypeObservable G i A` via `stabLinComb G α` and
support cardinality `#{V | α V ≠ 0} = i`. -/
theorem isTypeObservable_iff_stabLinComb {n : ℕ} (G : SimpleGraph (Fin n)) (i : ℕ)
    (A : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    IsTypeObservable G i A ↔
      ∃ α : (Fin n → ZMod 2) → ℝ,
        A = stabLinComb G α ∧ A ^ 2 = 1 ∧
          (Finset.univ.filter fun V ↦ α V ≠ 0).card = i := by
  classical
  rw [isTypeObservable_def]
  constructor
  · rintro ⟨_, hsq, T, hT, hcard, c, hc, rfl⟩
    let α : (Fin n → ZMod 2) → ℝ :=
      fun V ↦ if stabElemPauli G V ∈ T then c (stabElemPauli G V) else 0
    have hmap : Finset.image (stabElemPauli G) (Finset.univ.filter fun V ↦ α V ≠ 0) = T := by
      ext g
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, α]
      constructor
      · rintro ⟨V, hV, rfl⟩
        by_contra hnT
        simp [hnT] at hV
      · intro hgT
        obtain ⟨V, rfl⟩ := (mem_stabSubgroup_iff G g).mp (hT hgT)
        exact ⟨V, by simp [hgT, hc _ hgT], rfl⟩
    have hA_eq : (∑ g ∈ T, c g • pauliOp g) = stabLinComb G α := by
      rw [← hmap, Finset.sum_image (fun x _ y _ hxy ↦ stabElemPauli_injective G hxy),
        stabLinComb_def]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun V ↦ α V ≠ 0))]
      · refine Finset.sum_congr rfl fun V hV ↦ ?_
        rw [Finset.mem_filter] at hV
        have hVT : stabElemPauli G V ∈ T := by
          by_contra hnT
          exact hV.2 (by simp [α, hnT])
        simp [α, hVT, stabElem_def]
      · intro V _ hV
        rw [Finset.mem_filter, not_and, not_not] at hV
        simp [hV (Finset.mem_univ V)]
    have hcard_α : (Finset.univ.filter fun V ↦ α V ≠ 0).card = i := by
      rw [← Finset.card_image_of_injective _ (stabElemPauli_injective G), hmap, hcard]
    exact ⟨α, hA_eq, hsq, hcard_α⟩
  · rintro ⟨α, rfl, hsq, hcard⟩
    let S₀ := Finset.univ.filter fun V ↦ α V ≠ 0
    let T := S₀.image (stabElemPauli G)
    let c : pauliQubitGroup n → ℝ :=
      fun g ↦ if h : ∃ V, stabElemPauli G V = g then α h.choose else 0
    have hc_apply : ∀ V : Fin n → ZMod 2, c (stabElemPauli G V) = α V := by
      intro V
      have hex : ∃ U, stabElemPauli G U = stabElemPauli G V := ⟨V, rfl⟩
      simp only [c, hex, ↓reduceDIte]
      exact congr_arg α (stabElemPauli_injective G hex.choose_spec)
    refine ⟨stabLinComb_mem_realStabSpan G α, hsq, T, ?_, ?_, c, ?_, ?_⟩
    · intro g hg
      rw [Finset.mem_coe, Finset.mem_image] at hg
      obtain ⟨V, _, rfl⟩ := hg
      exact stabElemPauli_mem_stabSubgroup G V
    · rw [Finset.card_image_of_injective _ (stabElemPauli_injective G)]
      exact hcard
    · intro g hg
      rw [Finset.mem_image] at hg
      obtain ⟨V, hV, rfl⟩ := hg
      rw [hc_apply]
      exact (Finset.mem_filter.mp hV).2
    · rw [Finset.sum_image (fun x _ y _ hxy ↦ stabElemPauli_injective G hxy), stabLinComb_def,
        ← Finset.sum_subset (Finset.subset_univ S₀)]
      · refine Finset.sum_congr rfl fun V _ ↦ ?_
        rw [hc_apply, stabElem_def]
      · intro V _ hV
        have h0 : α V = 0 := by
          by_contra hne
          exact hV (Finset.mem_filter.mpr ⟨Finset.mem_univ V, hne⟩)
        simp [h0]

/-- The type index $i$ of any type-$i$ observable $A \in \mathbb{R}[S]$ is uniquely determined by
$A$ (Section 2, lines 148–149). -/
theorem isTypeObservable_unique_type {n : ℕ} (G : SimpleGraph (Fin n)) {i j : ℕ}
    {A : QubitSpace n →ₗ[ℂ] QubitSpace n}
    (hi : IsTypeObservable G i A) (hj : IsTypeObservable G j A) : i = j := by
  obtain ⟨α, hα, _, hci⟩ := (isTypeObservable_iff_stabLinComb G i A).mp hi
  obtain ⟨β, hβ, _, hcj⟩ := (isTypeObservable_iff_stabLinComb G j A).mp hj
  have hab : α = β := stabLinComb_injective G (hα.symm.trans hβ)
  subst hab
  exact hci.symm.trans hcj

/-! ### 2. Proposition 1 and Type-1, Type-2, Type-3 Classification -/

/-- **Proposition 1** (`\label{eqgeral}`, lines 159–165): For
$A = \sum_{V \in \mathbb{F}_2^n} \alpha_V \mathcal{S}^V \in \mathbb{R}[S]$, $A^2 = I$ holds if and
only if $\sum_{V \in \mathbb{F}_2^n} \alpha_V^2 = 1$ and
$\sum_{V \in \mathbb{F}_2^n} \alpha_V \alpha_{V + U} = 0$ for all $U \in \mathbb{F}_2^n \setminus
\{0\}$. -/
theorem stabLinComb_sq_eq_one_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (α : (Fin n → ZMod 2) → ℝ) :
    stabLinComb G α ^ 2 = 1 ↔
      (∑ V : Fin n → ZMod 2, α V ^ 2) = 1 ∧
        ∀ U : Fin n → ZMod 2, U ≠ 0 → (∑ V : Fin n → ZMod 2, α V * α (V + U)) = 0 := by
  have h1 : (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) = stabLinComb G (Pi.single 0 1) := by
    simp
  rw [sq, stabLinComb_mul, h1, (stabLinComb_injective G).eq_iff, funext_iff]
  constructor
  · intro h
    refine ⟨?_, fun U hU ↦ ?_⟩
    · simpa [sq] using h 0
    · simpa [Pi.single_eq_of_ne hU] using h U
  · rintro ⟨h0, hne⟩ U
    by_cases hU : U = 0
    · subst hU
      simpa [sq] using h0
    · simpa [Pi.single_eq_of_ne hU] using hne U hU

/-- There are no type-0 observables on `QubitSpace n`. -/
theorem not_isTypeObservable_zero {n : ℕ} (G : SimpleGraph (Fin n))
    (A : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    ¬ IsTypeObservable G 0 A := by
  rw [isTypeObservable_iff_stabLinComb]
  rintro ⟨α, rfl, hsq, hcard⟩
  obtain ⟨hsum, _⟩ := (stabLinComb_sq_eq_one_iff G α).mp hsq
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
  have h0 : ∀ V : Fin n → ZMod 2, α V = 0 := fun V ↦ not_not.mp (hcard (Finset.mem_univ V))
  simp [h0] at hsum

theorem isTypeObservable_neg {n : ℕ} (G : SimpleGraph (Fin n)) {i : ℕ}
    {A : QubitSpace n →ₗ[ℂ] QubitSpace n} (hA : IsTypeObservable G i A) :
    IsTypeObservable G i (-A) := by
  rw [isTypeObservable_iff_stabLinComb] at hA ⊢
  obtain ⟨α, rfl, hsq, hcard⟩ := hA
  refine ⟨-α, ?_, by rw [neg_sq, hsq], ?_⟩
  · simp [stabLinComb_def, Finset.sum_neg_distrib]
  · simpa [neg_ne_zero] using hcard

/-- Section 2 (line 153): Type-1 observables in $\mathbb{R}[S]$ are precisely the signed Pauli
stabilizer elements $\pm \mathcal{S}^V$ ($V \in \mathbb{F}_2^n$). -/
theorem isTypeObservable_one_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (A : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    IsTypeObservable G 1 A ↔
      ∃ V : Fin n → ZMod 2, A = stabElem G V ∨ A = -stabElem G V := by
  have hpos : ∀ V : Fin n → ZMod 2, IsTypeObservable G 1 (stabElem G V) := fun V ↦ by
    rw [isTypeObservable_iff_stabLinComb]
    refine ⟨Pi.single V 1, by simp, stabElem_sq G V, ?_⟩
    have hflt : (Finset.univ.filter fun U : Fin n → ZMod 2 ↦
        (Pi.single V (1 : ℝ) : (Fin n → ZMod 2) → ℝ) U ≠ 0) = {V} := by
      ext U; by_cases hUV : U = V <;> simp [hUV]
    rw [hflt, Finset.card_singleton]
  constructor
  · intro hA
    rw [isTypeObservable_iff_stabLinComb] at hA
    obtain ⟨α, rfl, hsq, hcard⟩ := hA
    obtain ⟨V, hS₀⟩ := Finset.card_eq_one.mp hcard
    have hα_zero : ∀ U : Fin n → ZMod 2, U ≠ V → α U = 0 := fun U hUV ↦ by
      by_contra hne
      exact hUV (Finset.mem_singleton.mp (hS₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ U, hne⟩))
    obtain ⟨hsum, _⟩ := (stabLinComb_sq_eq_one_iff G α).mp hsq
    rw [Finset.sum_eq_single V (fun U _ hUV ↦ by simp [hα_zero U hUV])
      (fun hV ↦ absurd (Finset.mem_univ V) hV)] at hsum
    have hlin : stabLinComb G α = α V • stabElem G V := by
      rw [stabLinComb_def, Finset.sum_eq_single V (fun U _ hUV ↦ by simp [hα_zero U hUV])
        (fun hV ↦ absurd (Finset.mem_univ V) hV)]
    rcases sq_eq_one_iff.mp hsum with h1 | hneg1
    · exact ⟨V, Or.inl (by rw [hlin, h1, one_smul])⟩
    · exact ⟨V, Or.inr (by rw [hlin, hneg1, neg_one_smul])⟩
  · rintro ⟨V, rfl | rfl⟩
    · exact hpos V
    · exact isTypeObservable_neg G (hpos V)

private lemma sum_corr_over_support {n : ℕ} {α : (Fin n → ZMod 2) → ℝ}
    {S₀ : Finset (Fin n → ZMod 2)} (hS₀ : ∀ V, α V ≠ 0 → V ∈ S₀) (W : Fin n → ZMod 2) :
    (∑ V : Fin n → ZMod 2, α V * α (V + W)) = ∑ V ∈ S₀, α V * α (V + W) := by
  symm
  refine Finset.sum_subset (Finset.subset_univ S₀) fun V _ hV ↦ ?_
  simp [not_imp_comm.mp (hS₀ V) hV]

/-- Section 2 (line 153): There are no type-2 observables in $\mathbb{R}[S]$. -/
theorem not_isTypeObservable_two {n : ℕ} (G : SimpleGraph (Fin n))
    (A : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    ¬ IsTypeObservable G 2 A := by
  rw [isTypeObservable_iff_stabLinComb]
  rintro ⟨α, rfl, hsq, hcard⟩
  obtain ⟨U₁, t₁, hU₁, ht₁, hc₁⟩ := Finset.card_eq_succ.mp hcard
  obtain ⟨U₂, t₂, _, ht₂, hc₂⟩ := Finset.card_eq_succ.mp hc₁
  rw [Finset.card_eq_zero] at hc₂; subst hc₂
  have hmem_iff : ∀ V, V ∈ Finset.univ.filter (fun V ↦ α V ≠ 0) ↔ V = U₁ ∨ V = U₂ := by
    intro V; rw [← ht₁, ← ht₂]; simp
  have hU₁₂ : U₁ ≠ U₂ := by rw [← ht₂] at hU₁; simpa using hU₁
  have ha₁ : α U₁ ≠ 0 := (Finset.mem_filter.mp ((hmem_iff U₁).mpr (Or.inl rfl))).2
  have ha₂ : α U₂ ≠ 0 := (Finset.mem_filter.mp ((hmem_iff U₂).mpr (Or.inr rfl))).2
  obtain ⟨_, hcorr⟩ := (stabLinComb_sq_eq_one_iff G α).mp hsq
  have h0 := hcorr (U₁ + U₂) (mt zmod2_vec_add_eq_zero_iff.mp hU₁₂)
  rw [sum_corr_over_support (S₀ := insert U₁ {U₂})
    (fun V hV ↦ by simpa using (hmem_iff V).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ V, hV⟩)),
    Finset.sum_insert (by simpa using hU₁₂), Finset.sum_singleton,
    zmod2_vec_add_cancel_left, add_comm U₁ U₂, zmod2_vec_add_cancel_left] at h0
  exact ha₁ ((mul_eq_zero.mp (by linarith : α U₁ * α U₂ = 0)).resolve_right ha₂)

/-- Section 2 (line 153): There are no type-3 observables in $\mathbb{R}[S]$. -/
theorem not_isTypeObservable_three {n : ℕ} (G : SimpleGraph (Fin n))
    (A : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    ¬ IsTypeObservable G 3 A := by
  rw [isTypeObservable_iff_stabLinComb]
  rintro ⟨α, rfl, hsq, hcard⟩
  obtain ⟨U₁, t₁, hU₁, ht₁, hc₁⟩ := Finset.card_eq_succ.mp hcard
  obtain ⟨U₂, t₂, hU₂, ht₂, hc₂⟩ := Finset.card_eq_succ.mp hc₁
  obtain ⟨U₃, t₃, _, ht₃, hc₃⟩ := Finset.card_eq_succ.mp hc₂
  rw [Finset.card_eq_zero] at hc₃; subst hc₃
  have hmem_iff : ∀ V, V ∈ Finset.univ.filter (fun V ↦ α V ≠ 0) ↔
      V = U₁ ∨ V = U₂ ∨ V = U₃ := by
    intro V; rw [← ht₁, ← ht₂, ← ht₃]; simp
  have hU₂₃ : U₂ ≠ U₃ := by rw [← ht₃] at hU₂; simpa using hU₂
  have hU₁_not : U₁ ≠ U₂ ∧ U₁ ≠ U₃ := by rw [← ht₂, ← ht₃] at hU₁; simpa using hU₁
  have ha₁ : α U₁ ≠ 0 := (Finset.mem_filter.mp ((hmem_iff U₁).mpr (Or.inl rfl))).2
  have ha₂ : α U₂ ≠ 0 := (Finset.mem_filter.mp ((hmem_iff U₂).mpr (Or.inr (Or.inl rfl)))).2
  have ha₃_shift : α (U₃ + (U₁ + U₂)) = 0 := by
    by_contra hne
    rcases (hmem_iff _).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩) with h1 | h2 | h3
    · exact hU₂₃.symm ((zmod2_vec_add_cancel_right U₃ (U₁ + U₂)).symm.trans
        (by rw [h1, zmod2_vec_add_cancel_left]))
    · exact hU₁_not.2.symm ((zmod2_vec_add_cancel_right U₃ (U₁ + U₂)).symm.trans
        (by rw [h2, add_comm U₁ U₂, zmod2_vec_add_cancel_left]))
    · exact hU₁_not.1 (zmod2_vec_add_eq_zero_iff.mp (add_left_cancel (h3.trans (add_zero U₃).symm)))
  obtain ⟨_, hcorr⟩ := (stabLinComb_sq_eq_one_iff G α).mp hsq
  have h0 := hcorr (U₁ + U₂) (mt zmod2_vec_add_eq_zero_iff.mp hU₁_not.1)
  rw [sum_corr_over_support (S₀ := insert U₁ (insert U₂ {U₃}))
    (fun V hV ↦ by simpa using (hmem_iff V).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ V, hV⟩)),
    Finset.sum_insert (by simp [hU₁_not.1, hU₁_not.2]),
    Finset.sum_insert (by simpa using hU₂₃), Finset.sum_singleton,
    zmod2_vec_add_cancel_left, ha₃_shift, mul_zero, add_zero] at h0
  rw [show U₂ + (U₁ + U₂) = U₁ by rw [add_comm U₁ U₂, zmod2_vec_add_cancel_left]] at h0
  exact ha₁ ((mul_eq_zero.mp (by linarith : α U₁ * α U₂ = 0)).resolve_right ha₂)

/-! ### 3. $\mathcal{S}^{(V_1, V_2)}$ Involution and Theorem 1 -/

/-- Every stabilizer operator $\mathcal{S}^V$ commutes with $\mathcal{S}^{(V_1, V_2)}$. -/
theorem commute_stabElem_pairStabOp {n : ℕ} (G : SimpleGraph (Fin n))
    (V V₁ V₂ : Fin n → ZMod 2) :
    Commute (stabElem G V) (pairStabOp G V₁ V₂) := by
  change stabElem G V * pairStabOp G V₁ V₂ = pairStabOp G V₁ V₂ * stabElem G V
  rw [pairStabOp_def, mul_smul_comm, smul_mul_assoc]
  congr 1
  simp only [mul_add, add_mul, mul_neg, neg_mul, mul_one, one_mul,
    (commute_stabElem G V V₁).eq, (commute_stabElem G V V₂).eq,
    (commute_stabElem G V (V₁ + V₂)).eq]

/-- $\mathcal{S}^{(V_1, V_2)}$ is an involution for all $V_1, V_2 \in \mathbb{F}_2^n$. -/
@[simp]
theorem pairStabOp_mul_self {n : ℕ} (G : SimpleGraph (Fin n)) (V₁ V₂ : Fin n → ZMod 2) :
    pairStabOp G V₁ V₂ * pairStabOp G V₁ V₂ = 1 := by
  rw [pairStabOp_def, mul_smul_comm, smul_mul_assoc, smul_smul, stabElem_add]
  set x := stabElem G V₁
  set y := stabElem G V₂
  have hxy : x * y = y * x := commute_stabElem G V₁ V₂
  have hx2 : x * x = 1 := stabElem_mul_self G V₁
  have hy2 : y * y = 1 := stabElem_mul_self G V₂
  have hexpand : (-1 + x + y + x * y) * (-1 + x + y + x * y) = (4 : ℝ) • 1 := by
    have hx_xy : x * (x * y) = y := by rw [← mul_assoc, hx2, one_mul]
    have hy_xy : y * (x * y) = x := by rw [← mul_assoc, ← hxy, mul_assoc, hy2, mul_one]
    have hxy_x : (x * y) * x = y := by rw [hxy, mul_assoc, hx2, mul_one]
    have hxy_y : (x * y) * y = x := by rw [mul_assoc, hy2, mul_one]
    have hxy2 : (x * y) * (x * y) = 1 := by
      rw [mul_assoc, ← mul_assoc y x y, ← hxy, mul_assoc x y y, hy2, mul_one, hx2]
    simp only [mul_add, add_mul, neg_mul, mul_neg, one_mul, mul_one, hx2, hy2,
      hx_xy, hy_xy, hxy_x, hxy_y, hxy2, ← hxy]
    module
  rw [hexpand, smul_smul]
  norm_num

@[simp]
theorem pairStabOp_sq {n : ℕ} (G : SimpleGraph (Fin n)) (V₁ V₂ : Fin n → ZMod 2) :
    pairStabOp G V₁ V₂ ^ 2 = 1 := by
  rw [sq, pairStabOp_mul_self]

/-- Explicit expansion of $\mathcal{S}^V \mathcal{S}^{(V_1, V_2)}$ matching Eq. (2)
(`\label{eqAtype4}`, line 188). -/
theorem stabElem_mul_pairStabOp_eq {n : ℕ} (G : SimpleGraph (Fin n))
    (V V₁ V₂ : Fin n → ZMod 2) :
    stabElem G V * pairStabOp G V₁ V₂ =
      (2⁻¹ : ℝ) • (-stabElem G V + stabElem G (V + V₁) + stabElem G (V + V₂) +
        stabElem G (V + (V₁ + V₂))) := by
  rw [pairStabOp_def, mul_smul_comm]
  congr 1
  simp only [mul_add, mul_neg, mul_one, ← stabElem_add]

@[simp]
theorem stabElem_mul_pairStabOp_sq {n : ℕ} (G : SimpleGraph (Fin n))
    (V V₁ V₂ : Fin n → ZMod 2) :
    (stabElem G V * pairStabOp G V₁ V₂) ^ 2 = 1 := by
  rw [(commute_stabElem_pairStabOp G V V₁ V₂).mul_pow, stabElem_sq, pairStabOp_sq, one_mul]

/-- If $V_1 \neq 0$, $V_2 \neq 0$, and $V_1 \neq V_2$, then $\mathcal{S}^V
\mathcal{S}^{(V_1, V_2)}$ is a type-4 observable. -/
theorem isTypeObservable_four_mul_pairStabOp {n : ℕ} (G : SimpleGraph (Fin n))
    (V : Fin n → ZMod 2) {V₁ V₂ : Fin n → ZMod 2}
    (hV₁ : V₁ ≠ 0) (hV₂ : V₂ ≠ 0) (hV₁₂ : V₁ ≠ V₂) :
    IsTypeObservable G 4 (stabElem G V * pairStabOp G V₁ V₂) := by
  classical
  rw [isTypeObservable_iff_stabLinComb]
  let α : (Fin n → ZMod 2) → ℝ := fun U ↦
    if U = V then -2⁻¹
    else if U = V + V₁ ∨ U = V + V₂ ∨ U = V + (V₁ + V₂) then 2⁻¹
    else 0
  have hd01 : V ≠ V + V₁ := fun h ↦ hV₁ (by simpa using congr_arg (V + ·) h.symm)
  have hd02 : V ≠ V + V₂ := fun h ↦ hV₂ (by simpa using congr_arg (V + ·) h.symm)
  have hd03 : V ≠ V + (V₁ + V₂) := fun h ↦
    hV₁₂ (zmod2_vec_add_eq_zero_iff.mp (by simpa using congr_arg (V + ·) h.symm))
  have hd12 : V + V₁ ≠ V + V₂ := fun h ↦ hV₁₂ (add_left_cancel h)
  have hd13 : V + V₁ ≠ V + (V₁ + V₂) := fun h ↦
    hV₂ (by simpa [← add_assoc] using add_left_cancel h.symm)
  have hd23 : V + V₂ ≠ V + (V₁ + V₂) := fun h ↦
    hV₁ (by simpa [add_comm V₁ V₂, ← add_assoc] using add_left_cancel h.symm)
  let S₀ : Finset (Fin n → ZMod 2) := {V, V + V₁, V + V₂, V + (V₁ + V₂)}
  have hflt : (Finset.univ.filter fun U ↦ α U ≠ 0) = S₀ := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₀, Finset.mem_insert,
      Finset.mem_singleton, α]
    by_cases h0 : U = V
    · subst h0; norm_num
    · by_cases h1 : U = V + V₁
      · subst h1; simp [hd01.symm]
      · by_cases h2 : U = V + V₂
        · subst h2; simp [hd02.symm, hd12.symm]
        · by_cases h3 : U = V + (V₁ + V₂)
          · subst h3; simp [hd03.symm, hd13.symm, hd23.symm]
          · simp [h0, h1, h2, h3]
  have hcard : S₀.card = 4 := by simp [S₀, hd01, hd02, hd03, hd12, hd13, hd23]
  have hlin : stabElem G V * pairStabOp G V₁ V₂ = stabLinComb G α := by
    rw [stabLinComb_def, ← Finset.sum_subset (Finset.subset_univ S₀)]
    · simp only [S₀]
      rw [Finset.sum_insert (by simp [hd01, hd02, hd03]),
        Finset.sum_insert (by simp [hd12, hd13]),
        Finset.sum_insert (by simpa using hd23), Finset.sum_singleton]
      simp only [α, ↓reduceIte, hd01.symm, hd02.symm, hd03.symm, true_or, or_true,
        stabElem_mul_pairStabOp_eq, smul_add, smul_neg]
      module
    · intro U _ hU
      have h0 : α U = 0 := by
        by_contra hne
        exact hU (hflt ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ U, hne⟩)
      simp [h0]
  exact ⟨α, hlin, stabElem_mul_pairStabOp_sq G V V₁ V₂, by rw [hflt, hcard]⟩

private lemma four_coeff_orthogonality_solution {a₁ a₂ a₃ a₄ : ℝ}
    (h1 : a₁ ≠ 0) (h2 : a₂ ≠ 0)
    (hsq : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 = 1)
    (hc1 : a₁ * a₂ + a₃ * a₄ = 0)
    (hc2 : a₁ * a₃ + a₂ * a₄ = 0)
    (hc3 : a₁ * a₄ + a₂ * a₃ = 0) :
    (a₁ = -2⁻¹ ∧ a₂ = 2⁻¹ ∧ a₃ = 2⁻¹ ∧ a₄ = 2⁻¹) ∨
    (a₁ = 2⁻¹ ∧ a₂ = -2⁻¹ ∧ a₃ = -2⁻¹ ∧ a₄ = -2⁻¹) ∨
    (a₁ = 2⁻¹ ∧ a₂ = -2⁻¹ ∧ a₃ = 2⁻¹ ∧ a₄ = 2⁻¹) ∨
    (a₁ = -2⁻¹ ∧ a₂ = 2⁻¹ ∧ a₃ = -2⁻¹ ∧ a₄ = -2⁻¹) ∨
    (a₁ = 2⁻¹ ∧ a₂ = 2⁻¹ ∧ a₃ = -2⁻¹ ∧ a₄ = 2⁻¹) ∨
    (a₁ = -2⁻¹ ∧ a₂ = -2⁻¹ ∧ a₃ = 2⁻¹ ∧ a₄ = -2⁻¹) ∨
    (a₁ = 2⁻¹ ∧ a₂ = 2⁻¹ ∧ a₃ = 2⁻¹ ∧ a₄ = -2⁻¹) ∨
    (a₁ = -2⁻¹ ∧ a₂ = -2⁻¹ ∧ a₃ = -2⁻¹ ∧ a₄ = 2⁻¹) := by
  have heq23 : a₂ ^ 2 = a₃ ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp
    (by linear_combination a₂ * hc1 - a₃ * hc2 : a₁ * (a₂ ^ 2 - a₃ ^ 2) = 0)).resolve_left h1)
  have heq24 : a₂ ^ 2 = a₄ ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp
    (by linear_combination a₂ * hc1 - a₄ * hc3 : a₁ * (a₂ ^ 2 - a₄ ^ 2) = 0)).resolve_left h1)
  have heq13 : a₁ ^ 2 = a₃ ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp
    (by linear_combination a₁ * hc1 - a₃ * hc3 : a₂ * (a₁ ^ 2 - a₃ ^ 2) = 0)).resolve_left h2)
  have ha1_sq : a₁ ^ 2 = (2⁻¹ : ℝ) ^ 2 := by linarith
  have ha2_sq : a₂ ^ 2 = (2⁻¹ : ℝ) ^ 2 := by linarith
  have ha3_sq : a₃ ^ 2 = (2⁻¹ : ℝ) ^ 2 := by linarith
  have ha4_sq : a₄ ^ 2 = (2⁻¹ : ℝ) ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha1_sq with rfl | rfl <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha2_sq with rfl | rfl <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha3_sq with rfl | rfl <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha4_sq with rfl | rfl <;>
    norm_num at hc1 <;> norm_num

/-- **Theorem 1** (`\label{teor:type4}`, lines 185–191): An operator $A$ on `QubitSpace n` is a
type-4 observable in $\mathbb{R}[S]$ if and only if
$A = \pm \mathcal{S}^V \mathcal{S}^{(V_1, V_2)}$ for some $V \in \mathbb{F}_2^n$ and
$V_1 \neq V_2 \in \mathbb{F}_2^n \setminus \{0\}$. -/
theorem isTypeObservable_four_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (A : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    IsTypeObservable G 4 A ↔
      ∃ V V₁ V₂ : Fin n → ZMod 2,
        V₁ ≠ 0 ∧ V₂ ≠ 0 ∧ V₁ ≠ V₂ ∧
          (A = stabElem G V * pairStabOp G V₁ V₂ ∨
            A = -(stabElem G V * pairStabOp G V₁ V₂)) := by
  constructor
  · intro hA
    rw [isTypeObservable_iff_stabLinComb] at hA
    obtain ⟨α, rfl, hsq, hcard⟩ := hA
    obtain ⟨U₁, t₁, hU₁, ht₁, hc₁⟩ := Finset.card_eq_succ.mp hcard
    obtain ⟨U₂, t₂, hU₂, ht₂, hc₂⟩ := Finset.card_eq_succ.mp hc₁
    obtain ⟨U₃, t₃, hU₃, ht₃, hc₃⟩ := Finset.card_eq_succ.mp hc₂
    obtain ⟨U₄, t₄, _, ht₄, hc₄⟩ := Finset.card_eq_succ.mp hc₃
    rw [Finset.card_eq_zero] at hc₄
    subst hc₄
    have hmem_iff : ∀ V, V ∈ Finset.univ.filter (fun V ↦ α V ≠ 0) ↔
        V = U₁ ∨ V = U₂ ∨ V = U₃ ∨ V = U₄ := by
      intro V; rw [← ht₁, ← ht₂, ← ht₃, ← ht₄]; simp
    have hU₃₄ : U₃ ≠ U₄ := by rw [← ht₄] at hU₃; simpa using hU₃
    have hU₂_not : U₂ ≠ U₃ ∧ U₂ ≠ U₄ := by rw [← ht₃, ← ht₄] at hU₂; simpa using hU₂
    have hU₁_not : U₁ ≠ U₂ ∧ U₁ ≠ U₃ ∧ U₁ ≠ U₄ := by
      rw [← ht₂, ← ht₃, ← ht₄] at hU₁; simpa using hU₁
    have ha₁ : α U₁ ≠ 0 := (Finset.mem_filter.mp ((hmem_iff U₁).mpr (Or.inl rfl))).2
    have ha₂ : α U₂ ≠ 0 := (Finset.mem_filter.mp ((hmem_iff U₂).mpr (Or.inr (Or.inl rfl)))).2
    let S₀ : Finset (Fin n → ZMod 2) := insert U₁ (insert U₂ (insert U₃ {U₄}))
    have hzero : ∀ V, V ∉ S₀ → α V = 0 := fun V hV ↦
      not_imp_comm.mp (fun hne ↦ by
        simpa [S₀] using (hmem_iff V).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ V, hne⟩)) hV
    have hsum_R : ∀ f : (Fin n → ZMod 2) → ℝ, (∀ V, V ∉ S₀ → f V = 0) →
        (∑ V : Fin n → ZMod 2, f V) = f U₁ + (f U₂ + (f U₃ + f U₄)) := by
      intro f hf
      rw [← Finset.sum_subset (Finset.subset_univ S₀) (fun V _ hV ↦ hf V hV)]
      simp only [S₀]
      rw [Finset.sum_insert (by simp [hU₁_not]), Finset.sum_insert (by simp [hU₂_not]),
        Finset.sum_insert (by simpa using hU₃₄), Finset.sum_singleton]
    obtain ⟨hsum_sq, hcorr⟩ := (stabLinComb_sq_eq_one_iff G α).mp hsq
    let W₁ := U₁ + U₂
    let W₂ := U₁ + U₃
    have hW₁ : W₁ ≠ 0 := mt zmod2_vec_add_eq_zero_iff.mp hU₁_not.1
    have hW₂ : W₂ ≠ 0 := mt zmod2_vec_add_eq_zero_iff.mp hU₁_not.2.1
    have hW₁₂ : W₁ ≠ W₂ := fun h ↦ hU₂_not.1 (add_left_cancel h)
    have h1W : U₁ + W₁ = U₂ := zmod2_vec_add_cancel_left U₁ U₂
    have h2W : U₂ + W₁ = U₁ := by dsimp only [W₁]; rw [add_comm U₁ U₂, zmod2_vec_add_cancel_left]
    -- Step 1: deduce U₄ = U₁ + (W₁ + W₂) = U₁ + U₂ + U₃ from Proposition 1 at U = W₁
    have hU₄_eq : U₄ = U₁ + (W₁ + W₂) := by
      have h0 := hcorr W₁ hW₁
      rw [hsum_R (fun V ↦ α V * α (V + W₁)) (fun V hV ↦ by simp [hzero V hV]), h1W, h2W] at h0
      have hnot_both : ¬ (α (U₃ + W₁) = 0 ∧ α (U₄ + W₁) = 0) := by
        rintro ⟨hz3, hz4⟩; rw [hz3, hz4] at h0
        exact ha₁ ((mul_eq_zero.mp (by linarith : α U₁ * α U₂ = 0)).resolve_right ha₂)
      have hsumW : U₁ + (W₁ + W₂) = U₃ + W₁ := by
        dsimp only [W₁, W₂]
        calc U₁ + ((U₁ + U₂) + (U₁ + U₃)) = (U₁ + U₁) + (U₁ + U₂ + U₃) := by abel
          _ = U₃ + (U₁ + U₂) := by rw [zmod2_vec_add_self]; abel
      rw [hsumW]
      by_cases hz3 : α (U₃ + W₁) ≠ 0
      · rcases (hmem_iff _).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz3⟩) with
          h1 | h2 | h3 | h4
        · exfalso; exact hU₂_not.1.symm
            ((zmod2_vec_add_cancel_right U₃ W₁).symm.trans (h1.symm ▸ h1W))
        · exfalso; exact hU₁_not.2.1.symm
            ((zmod2_vec_add_cancel_right U₃ W₁).symm.trans (h2.symm ▸ h2W))
        · exfalso; exact hW₁ (by simpa using add_left_cancel (h3.trans (add_zero U₃).symm))
        · exact h4.symm
      · rw [not_ne_iff] at hz3
        have hz4 : α (U₄ + W₁) ≠ 0 := fun h ↦ hnot_both ⟨hz3, h⟩
        rcases (hmem_iff _).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz4⟩) with
          h1 | h2 | h3 | h4
        · exfalso; exact hU₂_not.2.symm
            ((zmod2_vec_add_cancel_right U₄ W₁).symm.trans (h1.symm ▸ h1W))
        · exfalso; exact hU₁_not.2.2.symm
            ((zmod2_vec_add_cancel_right U₄ W₁).symm.trans (h2.symm ▸ h2W))
        · exact (zmod2_vec_add_cancel_right U₄ W₁).symm.trans (by rw [h3])
        · exfalso; exact hW₁ (by simpa using add_left_cancel (h4.trans (add_zero U₄).symm))
    have hU₂_eq : U₂ = U₁ + W₁ := h1W.symm
    have hU₃_eq : U₃ = U₁ + W₂ := (zmod2_vec_add_cancel_left U₁ U₃).symm
    have h22 : U₂ + W₂ = U₄ := by rw [hU₂_eq, hU₄_eq]; abel
    have h23 : U₂ + (W₁ + W₂) = U₃ := by
      rw [hU₂_eq, hU₃_eq, ← add_assoc, zmod2_vec_add_cancel_right]
    have h31 : U₃ + W₁ = U₄ := by rw [hU₃_eq, hU₄_eq]; abel
    have h32 : U₃ + W₂ = U₁ := by rw [hU₃_eq, zmod2_vec_add_cancel_right]
    have h33 : U₃ + (W₁ + W₂) = U₂ := by rw [← h23, zmod2_vec_add_cancel_right]
    have h41 : U₄ + W₁ = U₃ := by rw [← h31, zmod2_vec_add_cancel_right]
    have h42 : U₄ + W₂ = U₂ := by rw [← h22, zmod2_vec_add_cancel_right]
    have h43 : U₄ + (W₁ + W₂) = U₁ := by rw [hU₄_eq, zmod2_vec_add_cancel_right]
    -- Step 2: evaluate the 4 polynomial equations from Proposition 1
    have hlin_expand : stabLinComb G α =
        α U₁ • stabElem G U₁ + α U₂ • stabElem G U₂ +
          α U₃ • stabElem G U₃ + α U₄ • stabElem G U₄ := by
      rw [stabLinComb_def, ← Finset.sum_subset (Finset.subset_univ S₀)
        (fun V _ hV ↦ by simp [hzero V hV])]
      simp only [S₀]
      rw [Finset.sum_insert (by simp [hU₁_not]), Finset.sum_insert (by simp [hU₂_not]),
        Finset.sum_insert (by simpa using hU₃₄), Finset.sum_singleton]
      abel
    have hsq_4 : α U₁ ^ 2 + α U₂ ^ 2 + α U₃ ^ 2 + α U₄ ^ 2 = 1 := by
      rw [hsum_R (fun V ↦ α V ^ 2) (fun V hV ↦ by simp [hzero V hV])] at hsum_sq; linarith
    have hc_W₁ : α U₁ * α U₂ + α U₃ * α U₄ = 0 := by
      have h0 := hcorr W₁ hW₁
      rw [hsum_R (fun V ↦ α V * α (V + W₁)) (fun V hV ↦ by simp [hzero V hV]),
        h1W, h2W, h31, h41] at h0
      linarith
    have hc_W₂ : α U₁ * α U₃ + α U₂ * α U₄ = 0 := by
      have h0 := hcorr W₂ hW₂
      rw [hsum_R (fun V ↦ α V * α (V + W₂)) (fun V hV ↦ by simp [hzero V hV]),
        ← hU₃_eq, h22, h32, h42] at h0
      linarith
    have hc_W₁₂ : α U₁ * α U₄ + α U₂ * α U₃ = 0 := by
      have h0 := hcorr (W₁ + W₂) (mt zmod2_vec_add_eq_zero_iff.mp hW₁₂)
      rw [hsum_R (fun V ↦ α V * α (V + (W₁ + W₂))) (fun V hV ↦ by simp [hzero V hV]),
        ← hU₄_eq, h23, h33, h43] at h0
      linarith
    -- Step 3: absorb the minus sign into S^V in each of the 8 Hadamard solutions
    rcases four_coeff_orthogonality_solution ha₁ ha₂ hsq_4 hc_W₁ hc_W₂ hc_W₁₂ with
      ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ |
      ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
    · exact ⟨U₁, W₁, W₂, hW₁, hW₂, hW₁₂, Or.inl (by
        rw [hlin_expand, c1, c2, c3, c4, stabElem_mul_pairStabOp_eq, ← hU₂_eq, ← hU₃_eq, ← hU₄_eq]
        module)⟩
    · exact ⟨U₁, W₁, W₂, hW₁, hW₂, hW₁₂, Or.inr (by
        rw [hlin_expand, c1, c2, c3, c4, stabElem_mul_pairStabOp_eq, ← hU₂_eq, ← hU₃_eq, ← hU₄_eq]
        module)⟩
    · exact ⟨U₂, W₁, W₂, hW₁, hW₂, hW₁₂, Or.inl (by
        rw [hlin_expand, c1, c2, c3, c4, stabElem_mul_pairStabOp_eq, h2W, h22, h23]; module)⟩
    · exact ⟨U₂, W₁, W₂, hW₁, hW₂, hW₁₂, Or.inr (by
        rw [hlin_expand, c1, c2, c3, c4, stabElem_mul_pairStabOp_eq, h2W, h22, h23]; module)⟩
    · exact ⟨U₃, W₁, W₂, hW₁, hW₂, hW₁₂, Or.inl (by
        rw [hlin_expand, c1, c2, c3, c4, stabElem_mul_pairStabOp_eq, h31, h32, h33]; module)⟩
    · exact ⟨U₃, W₁, W₂, hW₁, hW₂, hW₁₂, Or.inr (by
        rw [hlin_expand, c1, c2, c3, c4, stabElem_mul_pairStabOp_eq, h31, h32, h33]; module)⟩
    · exact ⟨U₄, W₁, W₂, hW₁, hW₂, hW₁₂, Or.inl (by
        rw [hlin_expand, c1, c2, c3, c4, stabElem_mul_pairStabOp_eq, h41, h42, h43]; module)⟩
    · exact ⟨U₄, W₁, W₂, hW₁, hW₂, hW₁₂, Or.inr (by
        rw [hlin_expand, c1, c2, c3, c4, stabElem_mul_pairStabOp_eq, h41, h42, h43]; module)⟩
  · rintro ⟨V, V₁, V₂, hV₁, hV₂, hV₁₂, rfl | rfl⟩
    · exact isTypeObservable_four_mul_pairStabOp G V hV₁ hV₂ hV₁₂
    · exact isTypeObservable_neg G (isTypeObservable_four_mul_pairStabOp G V hV₁ hV₂ hV₁₂)

/-- Theorem 1 written literally in the expanded form of Eq. (2)
(`\label{eqAtype4}`, line 188):
$A = \pm \frac{1}{2} \mathcal{S}^V (-I + \mathcal{S}^{V_1} + \mathcal{S}^{V_2} +
\mathcal{S}^{V_1 + V_2})$. -/
theorem isTypeObservable_four_iff_eqAtype4 {n : ℕ} (G : SimpleGraph (Fin n))
    (A : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    IsTypeObservable G 4 A ↔
      ∃ V V₁ V₂ : Fin n → ZMod 2,
        V₁ ≠ 0 ∧ V₂ ≠ 0 ∧ V₁ ≠ V₂ ∧
          (A = (2⁻¹ : ℝ) • (stabElem G V *
              (-1 + stabElem G V₁ + stabElem G V₂ + stabElem G (V₁ + V₂))) ∨
            A = -((2⁻¹ : ℝ) • (stabElem G V *
              (-1 + stabElem G V₁ + stabElem G V₂ + stabElem G (V₁ + V₂))))) := by
  simp_rw [isTypeObservable_four_iff, pairStabOp_def, mul_smul_comm]

end Papers.arxiv_1206_1566
