/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Mathlib.Data.Int.ModEq
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinite-Volume Counting Lemmas (Section 5.1)

- **Claim (`eq:wStar`)** (`Apoll19.tex:1928-2045`): lifting a modular linear condition
  $\langle e_1, \gamma v \rangle \equiv r \pmod q$ on a set $S$ of matrices with
  $\|\gamma\|_\infty \le T_1$ and $q > 120 T_1^4$ to an exact integral equality
  $\langle e_1, \gamma v_* \rangle = z_*$ with $v_* \in \mathbb{Z}^4 \setminus \{0\}$.
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix

private lemma det_bound_row3_unit (M : Matrix (Fin 5) (Fin 5) ℤ) (T₁ : ℕ)
    (hbound : ∀ i j : Fin 5, (M i j).natAbs ≤ T₁)
    (hrow3 : ∀ j : Fin 5, (M 3 j).natAbs ≤ 1) :
    M.det.natAbs ≤ 120 * T₁ ^ 4 := by
  rw [Matrix.det_apply']
  have hterm : ∀ σ : Equiv.Perm (Fin 5),
      ((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin 5, M (σ i) i).natAbs ≤ T₁ ^ 4 := by
    intro σ
    rw [Int.natAbs_mul, Int.natAbs_prod]
    have hsign : ((Equiv.Perm.sign σ : ℤ)).natAbs = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul]
    let j0 : Fin 5 := σ⁻¹ 3
    have hsplit : (∏ i : Fin 5, (M (σ i) i).natAbs) =
        (M (σ j0) j0).natAbs * ∏ i ∈ Finset.univ.erase j0, (M (σ i) i).natAbs :=
      (Finset.mul_prod_erase Finset.univ (fun i ↦ (M (σ i) i).natAbs) (Finset.mem_univ j0)).symm
    rw [hsplit]
    have hj0 : (M (σ j0) j0).natAbs ≤ 1 := by
      have h3 : σ j0 = 3 := Equiv.apply_symm_apply σ 3
      rw [h3]
      exact hrow3 j0
    have hrest : ∏ i ∈ Finset.univ.erase j0, (M (σ i) i).natAbs ≤ T₁ ^ 4 := by
      calc ∏ i ∈ Finset.univ.erase j0, (M (σ i) i).natAbs
          ≤ ∏ _i ∈ Finset.univ.erase j0, T₁ :=
            Finset.prod_le_prod (fun i _ ↦ hbound (σ i) i)
        _ = T₁ ^ (Finset.univ.erase j0).card := Finset.prod_const _
        _ = T₁ ^ 4 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ,
              Fintype.card_fin]
    calc (M (σ j0) j0).natAbs * ∏ i ∈ Finset.univ.erase j0, (M (σ i) i).natAbs
        ≤ 1 * T₁ ^ 4 := Nat.mul_le_mul hj0 hrest
      _ = T₁ ^ 4 := one_mul _
  calc (∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin 5, M (σ i) i).natAbs
      ≤ ∑ σ : Equiv.Perm (Fin 5),
          ((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin 5, M (σ i) i).natAbs :=
        Int.natAbs_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin 5), T₁ ^ 4 := Finset.sum_le_sum (fun σ _ ↦ hterm σ)
    _ = 120 * T₁ ^ 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          smul_eq_mul, show Nat.factorial 5 = 120 by decide]

private lemma exists_std_basis_extension (B : Finset (Fin 5 → ℚ))
    (hB : LinearIndependent ℚ (Subtype.val : B → Fin 5 → ℚ)) :
    ∃ K : Finset (Fin 5 → ℚ), B ⊆ K ∧ K.card = 5 ∧
      (∀ k ∈ K, k ∈ B ∨ ∃ j : Fin 5, k = Pi.single j 1) ∧
      LinearIndependent ℚ (Subtype.val : K → Fin 5 → ℚ) := by
  have hle : B.card ≤ 5 := by
    have h := hB.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_fin] at h
    simpa using h
  suffices h : ∀ d : ℕ, ∀ B : Finset (Fin 5 → ℚ),
      B.card ≤ 5 → 5 - B.card = d →
      LinearIndependent ℚ (Subtype.val : B → Fin 5 → ℚ) →
      ∃ K : Finset (Fin 5 → ℚ), B ⊆ K ∧ K.card = 5 ∧
        (∀ k ∈ K, k ∈ B ∨ ∃ j : Fin 5, k = Pi.single j 1) ∧
        LinearIndependent ℚ (Subtype.val : K → Fin 5 → ℚ) from
    h (5 - B.card) B hle rfl hB
  intro d
  induction d with
  | zero =>
    intro B hle hd hB
    exact ⟨B, Finset.Subset.rfl, by omega, fun k hk ↦ Or.inl hk, hB⟩
  | succ d ih =>
    intro B hle hd hB
    have hlt : B.card < 5 := by omega
    have hnot_top : Submodule.span ℚ (B : Set (Fin 5 → ℚ)) ≠ ⊤ := by
      intro htop
      let bB : Module.Basis B ℚ (Fin 5 → ℚ) :=
        Module.Basis.mk hB (by simpa [Set.range_eq_iff] using htop.ge)
      have hcard := Module.finrank_eq_card_basis bB
      rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at hcard
      omega
    have hex : ∃ j : Fin 5, Pi.single j (1 : ℚ) ∉ Submodule.span ℚ (B : Set (Fin 5 → ℚ)) := by
      by_contra hall
      push Not at hall
      apply hnot_top
      rw [eq_top_iff]
      have hsp := (Pi.basisFun ℚ (Fin 5)).span_eq
      rw [← hsp, Submodule.span_le]
      rintro x ⟨j, rfl⟩
      simpa [Pi.basisFun_apply] using hall j
    rcases hex with ⟨j, hj⟩
    let B' := insert (Pi.single j (1 : ℚ)) B
    have hjB : Pi.single j (1 : ℚ) ∉ B := fun hmem ↦ hj (Submodule.subset_span hmem)
    have hB' : LinearIndependent ℚ (Subtype.val : B' → Fin 5 → ℚ) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsplit : ∑ x : B', c x • (x : Fin 5 → ℚ) =
          c ⟨Pi.single j 1, Finset.mem_insert_self _ _⟩ • Pi.single j 1 +
            ∑ x : B, c ⟨x.val, Finset.mem_insert_of_mem x.property⟩ • (x : Fin 5 → ℚ) := by
        let g : (Fin 5 → ℚ) → (Fin 5 → ℚ) := fun x ↦
          if h : x ∈ B' then c ⟨x, h⟩ • x else 0
        have hL : (∑ x : B', c x • (x : Fin 5 → ℚ)) = ∑ x ∈ B', g x := by
          rw [← Finset.sum_coe_sort B' g]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          dsimp only [g]
          split_ifs with hmem
          · rfl
          · exact False.elim (hmem x.property)
        have hR : (∑ x : B, c ⟨x.val, Finset.mem_insert_of_mem x.property⟩ • (x : Fin 5 → ℚ)) =
            ∑ x ∈ B, g x := by
          rw [← Finset.sum_coe_sort B g]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          dsimp only [g]
          split_ifs with hmem
          · rfl
          · exact False.elim (hmem (Finset.mem_insert_of_mem x.property))
        rw [hL, hR]
        change ∑ x ∈ insert (Pi.single j 1) B, g x = _
        rw [Finset.sum_insert hjB]
        dsimp only [g]
        split_ifs with hmem
        · rfl
        · exact False.elim (hmem (Finset.mem_insert_self _ _))
      rw [hsplit] at hc
      have hc0 : c ⟨Pi.single j 1, Finset.mem_insert_self _ _⟩ = 0 := by
        by_contra hne
        apply hj
        have heq : Pi.single j (1 : ℚ) =
            ∑ x : B, (-(c ⟨x.val, Finset.mem_insert_of_mem x.property⟩) /
              c ⟨Pi.single j 1, Finset.mem_insert_self _ _⟩) • (x : Fin 5 → ℚ) := by
          have h1 : c ⟨Pi.single j 1, Finset.mem_insert_self _ _⟩ • Pi.single j (1 : ℚ) =
              - ∑ x : B, c ⟨x.val, Finset.mem_insert_of_mem x.property⟩ • (x : Fin 5 → ℚ) :=
            eq_neg_of_add_eq_zero_left hc
          calc Pi.single j (1 : ℚ)
              = (c ⟨Pi.single j 1, Finset.mem_insert_self _ _⟩)⁻¹ •
                  (c ⟨Pi.single j 1, Finset.mem_insert_self _ _⟩ • Pi.single j 1) := by
                rw [inv_smul_smul₀ hne]
            _ = _ := by
                rw [h1, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [smul_smul, ← neg_smul]; congr 1; ring
        rw [heq]
        exact Submodule.sum_smul_mem _ _ (fun x _ ↦ Submodule.subset_span x.property)
      rw [hc0, zero_smul, zero_add] at hc
      have hcB := Fintype.linearIndependent_iff.mp hB
        (fun x : B ↦ c ⟨x.val, Finset.mem_insert_of_mem x.property⟩) hc
      intro x
      rcases Finset.mem_insert.mp x.property with hx | hx
      · have : x = ⟨Pi.single j 1, Finset.mem_insert_self _ _⟩ := Subtype.ext hx
        rw [this, hc0]
      · exact hcB ⟨x.val, hx⟩
    have hcard' : B'.card = B.card + 1 := Finset.card_insert_of_notMem hjB
    rcases ih B' (by omega) (by omega) hB' with ⟨K, hsub, hK5, hmem, hKli⟩
    refine ⟨K, (Finset.subset_insert _ _).trans hsub, hK5, fun k hk ↦ ?_, hKli⟩
    rcases hmem k hk with hkB' | hstd
    · rcases Finset.mem_insert.mp hkB' with rfl | hkB
      · exact Or.inr ⟨j, rfl⟩
      · exact Or.inl hkB
    · exact Or.inr hstd

/-- **Claim (`eq:wStar`)** (`Apoll19.tex:1928-2045`): if every $\gamma \in S$ has entries
bounded by $T_1 \ge 1$ and satisfies $\langle \gamma, v \rangle \equiv r \pmod q$ with
$(v_0, q) = 1$ and $120 T_1^4 < q$, then the modular condition lifts to an exact integral
equality $\langle \gamma, v_* \rangle = z_*$ for some $v_* \in \mathbb{Z}^4 \setminus \{0\}$
and $z_* \in \mathbb{Z}$. -/
theorem claim_wStar (S : Finset (Fin 4 → ℤ)) (v : Fin 4 → ℤ) (r : ℤ) (q T₁ : ℕ)
    (hT₁ : 1 ≤ T₁) (hq : 120 * T₁ ^ 4 < q) (hcop : IsCoprime (v 0) (q : ℤ))
    (hbound : ∀ γ ∈ S, ∀ j : Fin 4, (γ j).natAbs ≤ T₁)
    (hcong : ∀ γ ∈ S, (∑ j : Fin 4, γ j * v j) ≡ r [ZMOD q]) :
    ∃ vStar : Fin 4 → ℤ, vStar ≠ 0 ∧ ∃ zStar : ℤ,
      ∀ γ ∈ S, ∑ j : Fin 4, γ j * vStar j = zStar := by
  classical
  let row5 : (Fin 4 → ℤ) → (Fin 5 → ℤ) := fun γ ↦ ![γ 1, γ 2, γ 3, -1, γ 0]
  let row5Q : (Fin 4 → ℤ) → (Fin 5 → ℚ) := fun γ ↦ fun j ↦ (row5 γ j : ℚ)
  let e5 : Fin 5 → ℚ := Pi.single 4 1
  let W : Submodule ℚ (Fin 5 → ℚ) := Submodule.span ℚ (row5Q '' (S : Set (Fin 4 → ℤ)))
  by_cases he5 : e5 ∈ W
  · exfalso
    have hW_basis : ∃ B : Finset (Fin 5 → ℚ),
        (B : Set (Fin 5 → ℚ)) ⊆ row5Q '' (S : Set (Fin 4 → ℤ)) ∧
        LinearIndependent ℚ (Subtype.val : B → Fin 5 → ℚ) ∧
        e5 ∈ Submodule.span ℚ (B : Set (Fin 5 → ℚ)) := by
      rcases exists_linearIndependent ℚ (row5Q '' (S : Set (Fin 4 → ℤ))) with
        ⟨s, hs_sub, hs_span, hs_li⟩
      have hs_fin : s.Finite := (S.finite_toSet.image row5Q).subset hs_sub
      refine ⟨hs_fin.toFinset, ?_, ?_, ?_⟩
      · simpa using hs_sub
      · exact hs_li.comp
          (fun x : hs_fin.toFinset ↦ (⟨x.val, hs_fin.mem_toFinset.mp x.property⟩ : s))
          (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : s → Fin 5 → ℚ) h))
      · simpa [W, hs_span] using he5
    rcases hW_basis with ⟨B, hB_sub, hB_li, he5_B⟩
    rcases exists_std_basis_extension B hB_li with
      ⟨K_fin, hB_sub_K, hK_card, hK_mem, hK_li⟩
    let equivK : Fin 5 ≃ K_fin := (Fintype.equivFinOfCardEq (by simp [hK_card])).symm
    let colZ : Fin 5 → (Fin 5 → ℤ) := fun j ↦
      if h : (equivK j : Fin 5 → ℚ) ∈ B then
        row5 (Classical.choose (hB_sub h))
      else
        let hStd : ∃ i : Fin 5, (equivK j : Fin 5 → ℚ) = Pi.single i 1 :=
          (hK_mem _ (equivK j).property).resolve_left h
        Pi.single (Classical.choose hStd) (1 : ℤ)
    let M : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of (fun i j ↦ colZ j i)
    have hMQ_col : ∀ j : Fin 5, (fun i ↦ (M i j : ℚ)) = (equivK j : Fin 5 → ℚ) := by
      intro j
      dsimp only [M, Matrix.of_apply, colZ]
      split_ifs with h
      · exact (Classical.choose_spec (hB_sub h)).2
      · have hStd : ∃ i : Fin 5, (equivK j : Fin 5 → ℚ) = Pi.single i 1 :=
          (hK_mem _ (equivK j).property).resolve_left h
        have hspec := Classical.choose_spec hStd
        ext i
        conv_rhs => rw [hspec]
        by_cases hi : i = Classical.choose hStd <;> simp [hi]
    have hMQ_det_ne : (M.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
      intro hdet0
      rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨x, hx0, hxmul⟩
      have hlin : ∑ j : Fin 5, x j • (equivK j : Fin 5 → ℚ) = 0 := by
        ext i
        have hi := congrFun hxmul i
        simpa [Matrix.mulVec, dotProduct, Matrix.map_apply,
          congrFun (hMQ_col _) i, mul_comm] using hi
      have hK_li' : LinearIndependent ℚ (fun j : Fin 5 ↦ (equivK j : Fin 5 → ℚ)) :=
        hK_li.comp equivK equivK.injective
      have hx_eq : x = 0 := by
        ext j
        exact (Fintype.linearIndependent_iff.mp hK_li' x hlin) j
      exact hx0 hx_eq
    have hM_det_ne : M.det ≠ 0 := by
      intro h0
      apply hMQ_det_ne
      change ((Int.castRingHom ℚ).mapMatrix M).det = 0
      rw [← RingHom.map_det, h0, map_zero]
    have hM_bound : ∀ i j : Fin 5, (M i j).natAbs ≤ T₁ := by
      intro i j
      dsimp only [M, Matrix.of_apply, colZ]
      split_ifs with h
      · let γ := Classical.choose (hB_sub h)
        have hγ : γ ∈ S := (Classical.choose_spec (hB_sub h)).1
        fin_cases i
        · exact hbound γ hγ 1
        · exact hbound γ hγ 2
        · exact hbound γ hγ 3
        · simpa [row5] using hT₁
        · exact hbound γ hγ 0
      · by_cases hi : i = Classical.choose ((hK_mem _ (equivK j).property).resolve_left h) <;>
          simp [hi, hT₁]
    have hM_row3 : ∀ j : Fin 5, (M 3 j).natAbs ≤ 1 := by
      intro j
      dsimp only [M, Matrix.of_apply, colZ]
      split_ifs with h
      · simp [row5]
      · by_cases hi : (3 : Fin 5) =
            Classical.choose ((hK_mem _ (equivK j).property).resolve_left h) <;>
          simp [hi]
    have hM_det_le : M.det.natAbs ≤ 120 * T₁ ^ 4 :=
      det_bound_row3_unit M T₁ hM_bound hM_row3
    have he5_repr : ∃ c : Fin 5 → ℚ,
        (M.map (Int.cast : ℤ → ℚ)) *ᵥ c = e5 ∧
        ∀ j : Fin 5, (equivK j : Fin 5 → ℚ) ∉ B → c j = 0 := by
      rw [Finsupp.mem_span_iff_linearCombination] at he5_B
      rcases he5_B with ⟨f, hf⟩
      let c : Fin 5 → ℚ := fun j ↦
        if h : (equivK j : Fin 5 → ℚ) ∈ B then f ⟨(equivK j : Fin 5 → ℚ), h⟩ else 0
      refine ⟨c, ?_, fun j hj ↦ ?_⟩
      · ext i
        rw [Matrix.mulVec, dotProduct]
        have hsum_eq : ∑ j : Fin 5, (M.map (Int.cast : ℤ → ℚ) i j) * c j =
            ∑ b : B, f b * (b : Fin 5 → ℚ) i := by
          have h1 : ∑ j : Fin 5, (M.map (Int.cast : ℤ → ℚ) i j) * c j =
              ∑ k : K_fin, (k : Fin 5 → ℚ) i *
                (if h : (k : Fin 5 → ℚ) ∈ B then f ⟨k, h⟩ else 0) := by
            refine Fintype.sum_equiv equivK _ _ fun j ↦ ?_
            simp only [Matrix.map_apply, congrFun (hMQ_col j) i, c]
          rw [h1]
          have h2 : (∑ k : K_fin, (k : Fin 5 → ℚ) i *
                (if h : (k : Fin 5 → ℚ) ∈ B then f ⟨k, h⟩ else 0)) =
              ∑ k ∈ K_fin, k i * (if h : k ∈ B then f ⟨k, h⟩ else 0) := by
            rw [← Finset.sum_coe_sort K_fin]
          rw [h2, ← Finset.sum_subset hB_sub_K]
          · rw [← Finset.sum_coe_sort B]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            split_ifs with hb
            · rw [mul_comm]; rfl
            · exact False.elim (hb b.property)
          · intro x _ hxB
            by_cases hx : x ∈ B
            · exact False.elim (hxB hx)
            · simp [hx]
        rw [hsum_eq]
        have hfi := congrFun hf i
        simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hfi
      · dsimp only [c]
        by_cases h : (equivK j : Fin 5 → ℚ) ∈ B
        · exact False.elim (hj h)
        · simp [h]
    rcases he5_repr with ⟨c, hc_mul, hc_zero⟩
    let lam : Fin 5 → ℤ := M.adjugate *ᵥ (Pi.single 4 1)
    have hM_lam : M *ᵥ lam = M.det • (Pi.single 4 (1 : ℤ)) := by
      dsimp only [lam]
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hlam_zero : ∀ j : Fin 5, (equivK j : Fin 5 → ℚ) ∉ B → lam j = 0 := by
      intro j hj
      have hQ1 : (M.map (Int.cast : ℤ → ℚ)) *ᵥ (fun k ↦ (lam k : ℚ)) =
          (M.det : ℚ) • e5 := by
        ext i
        have hi := congrFun hM_lam i
        have hiQ := congrArg (Int.cast : ℤ → ℚ) hi
        have hsing : (((Pi.single 4 (1 : ℤ) : Fin 5 → ℤ) i : ℤ) : ℚ) = e5 i := by
          by_cases h4 : i = 4 <;> simp [e5, h4]
        simpa [Matrix.mulVec, dotProduct, hsing] using hiQ
      have hQ2 : (M.map (Int.cast : ℤ → ℚ)) *ᵥ ((M.det : ℚ) • c) =
          (M.det : ℚ) • e5 := by
        rw [Matrix.mulVec_smul, hc_mul]
      have hdiff : (M.map (Int.cast : ℤ → ℚ)) *ᵥ
          ((fun k ↦ (lam k : ℚ)) - (M.det : ℚ) • c) = 0 := by
        rw [Matrix.mulVec_sub, hQ1, hQ2, sub_self]
      have hinj : (fun k ↦ (lam k : ℚ)) - (M.det : ℚ) • c = 0 :=
        Matrix.eq_zero_of_mulVec_eq_zero hMQ_det_ne hdiff
      have hkj := congrFun hinj j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at hkj
      rw [hc_zero j hj, mul_zero] at hkj
      exact Int.cast_injective hkj
    rcases hcop with ⟨v0bar, bq, hbez⟩
    let w : Fin 5 → ℤ := ![v 1 * v0bar, v 2 * v0bar, v 3 * v0bar, r * v0bar, 1]
    have hcol_cong : ∀ j : Fin 5, (equivK j : Fin 5 → ℚ) ∈ B →
        (q : ℤ) ∣ dotProduct (fun i ↦ M i j) w := by
      intro j hj
      let γ := Classical.choose (hB_sub hj)
      have hγ : γ ∈ S := (Classical.choose_spec (hB_sub hj)).1
      have hcol_eq : (fun i ↦ M i j) = row5 γ := by
        ext i
        simp [M, colZ, hj, γ]
      rw [hcol_eq]
      have hcg := hcong γ hγ
      rw [Int.modEq_iff_dvd] at hcg
      rcases hcg with ⟨k, hk⟩
      have hdot : dotProduct (row5 γ) w =
          (∑ t : Fin 4, γ t * v t - r) * v0bar + γ 0 * (1 - v0bar * v 0) := by
        have hr0 : row5 γ 0 = γ 1 := rfl
        have hr1 : row5 γ 1 = γ 2 := rfl
        have hr2 : row5 γ 2 = γ 3 := rfl
        have hr3 : row5 γ 3 = -1 := rfl
        have hr4 : row5 γ 4 = γ 0 := rfl
        have hw0 : w 0 = v 1 * v0bar := rfl
        have hw1 : w 1 = v 2 * v0bar := rfl
        have hw2 : w 2 = v 3 * v0bar := rfl
        have hw3 : w 3 = r * v0bar := rfl
        have hw4 : w 4 = 1 := rfl
        rw [dotProduct, Fin.sum_univ_five, Fin.sum_univ_four,
          hr0, hr1, hr2, hr3, hr4, hw0, hw1, hw2, hw3, hw4]
        ring
      rw [hdot]
      have h1 : (q : ℤ) ∣ ∑ t : Fin 4, γ t * v t - r := by
        exact ⟨-k, by linear_combination -hk⟩
      have h2 : (q : ℤ) ∣ 1 - v0bar * v 0 := by
        exact ⟨bq, by linear_combination -hbez⟩
      exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)
    have hdvd_det : (q : ℤ) ∣ M.det := by
      have hdot_eq :
          dotProduct (M *ᵥ lam) w = ∑ j : Fin 5, lam j * dotProduct (fun i ↦ M i j) w := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      have hrhs : dotProduct (M *ᵥ lam) w = M.det := by
        rw [hM_lam]
        have hw4 : w 4 = 1 := rfl
        simp [dotProduct, Fin.sum_univ_five, hw4]
      rw [← hrhs, hdot_eq]
      refine Finset.dvd_sum fun j _ ↦ ?_
      by_cases hj : (equivK j : Fin 5 → ℚ) ∈ B
      · exact dvd_mul_of_dvd_right (hcol_cong j hj) _
      · rw [hlam_zero j hj, zero_mul]
        exact dvd_zero _
    have hnat_dvd : q ∣ M.det.natAbs := Int.natCast_dvd.mp hdvd_det
    have hdet_pos : 0 < M.det.natAbs := Int.natAbs_pos.mpr hM_det_ne
    have hle_q := Nat.le_of_dvd hdet_pos hnat_dvd
    omega
  · let S_e5 : Submodule ℚ (Fin 5 → ℚ) := Submodule.span ℚ {e5}
    let W₁ : Submodule ℚ (Fin 5 → ℚ) := W ⊔ S_e5
    rcases Submodule.exists_isCompl W₁ with ⟨W₂, hW₁₂⟩
    have hdisj_W_e5 : Disjoint W S_e5 :=
      Submodule.disjoint_span_singleton.mpr (fun hmem ↦ False.elim (he5 hmem))
    have hcompl : IsCompl S_e5 (W ⊔ W₂) := by
      refine ⟨?_, ?_⟩
      · rw [disjoint_iff]
        ext x
        simp only [Submodule.mem_inf, Submodule.mem_bot]
        constructor
        · rintro ⟨hxS, hxWW₂⟩
          rw [Submodule.mem_sup] at hxWW₂
          rcases hxWW₂ with ⟨w, hw, w₂, hw₂, hsum⟩
          have hw₂_in_W₁ : w₂ ∈ W₁ := by
            have hx_W₁ : x ∈ W₁ := Submodule.mem_sup_right hxS
            have hw_W₁ : w ∈ W₁ := Submodule.mem_sup_left hw
            have heq : w₂ = x - w := by rw [← hsum]; abel
            rw [heq]
            exact W₁.sub_mem hx_W₁ hw_W₁
          have hw₂_0 : w₂ = 0 := by
            have hmem : w₂ ∈ W₁ ⊓ W₂ := ⟨hw₂_in_W₁, hw₂⟩
            rwa [hW₁₂.disjoint.eq_bot, Submodule.mem_bot] at hmem
          rw [hw₂_0, add_zero] at hsum
          have hx_in_W : x ∈ W := hsum ▸ hw
          have hmem : x ∈ W ⊓ S_e5 := ⟨hx_in_W, hxS⟩
          rwa [hdisj_W_e5.eq_bot, Submodule.mem_bot] at hmem
        · intro hx0; subst hx0; exact ⟨S_e5.zero_mem, (W ⊔ W₂).zero_mem⟩
      · rw [codisjoint_iff]
        calc S_e5 ⊔ (W ⊔ W₂) = (W ⊔ S_e5) ⊔ W₂ := by ac_rfl
          _ = W₁ ⊔ W₂ := rfl
          _ = ⊤ := hW₁₂.codisjoint.eq_top
    let proj := S_e5.projectionOnto (W ⊔ W₂) hcompl
    let φ : (Fin 5 → ℚ) →ₗ[ℚ] ℚ := (LinearMap.proj 4).comp (S_e5.subtype.comp proj)
    have hφ_W : ∀ w ∈ W, φ w = 0 := by
      intro w hw
      have hw' : w ∈ W ⊔ W₂ := Submodule.mem_sup_left hw
      simp only [φ, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_subtype,
        proj, Submodule.projectionOnto_apply_right hcompl ⟨w, hw'⟩, Submodule.coe_zero,
        Pi.zero_apply]
    have hφ_e5 : φ e5 = 1 := by
      have he5' : e5 ∈ S_e5 := Submodule.subset_span (Set.mem_singleton e5)
      have hleft : proj e5 = ⟨e5, he5'⟩ := Submodule.projectionOnto_apply_left hcompl ⟨e5, he5'⟩
      simp [φ, hleft, e5]
    let x0 : ℚ := φ (Pi.single 0 1)
    let x1 : ℚ := φ (Pi.single 1 1)
    let x2 : ℚ := φ (Pi.single 2 1)
    let x3 : ℚ := φ (Pi.single 3 1)
    let D : ℕ := x0.den * x1.den * x2.den * x3.den
    have hD_pos : 0 < D := by positivity
    let vStar : Fin 4 → ℤ := ![(D : ℤ), (D * x0).num, (D * x1).num, (D * x2).num]
    let zStar : ℤ := (D * x3).num
    refine ⟨vStar, ?_, zStar, ?_⟩
    · intro h0
      have hv0 := congrFun h0 0
      simp only [vStar, Matrix.cons_val_zero, Pi.zero_apply] at hv0
      omega
    · intro γ hγ
      have hrow_W : row5Q γ ∈ W := Submodule.subset_span ⟨γ, hγ, rfl⟩
      have hφ_row : φ (row5Q γ) = 0 := hφ_W _ hrow_W
      have hdecomp : row5Q γ =
          (γ 1 : ℚ) • Pi.single 0 1 + (γ 2 : ℚ) • Pi.single 1 1 +
          (γ 3 : ℚ) • Pi.single 2 1 + (-1 : ℚ) • Pi.single 3 1 +
          (γ 0 : ℚ) • e5 := by
        ext j
        fin_cases j <;> simp [row5Q, row5, e5]
      rw [hdecomp, map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul,
        map_smul, map_smul, hφ_e5] at hφ_row
      have hmul_den : ∀ (q_val : ℚ), q_val.den ∣ D → ((D : ℚ) * q_val) = ((D * q_val).num : ℚ) := by
        intro q_val hdiv
        have hden1 : (D * q_val).den = 1 := by
          have hdnz : (q_val.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q_val.den_nz
          have hq_eq : (D : ℚ) * q_val = (((D / q_val.den : ℕ) : ℤ) * q_val.num : ℤ) := by
            have h1 : (D : ℚ) = ((D / q_val.den : ℕ) : ℚ) * (q_val.den : ℚ) := by
              exact_mod_cast (Nat.div_mul_cancel hdiv).symm
            have h2 : q_val = (q_val.num : ℚ) / (q_val.den : ℚ) := (Rat.num_div_den q_val).symm
            calc (D : ℚ) * q_val
                = ((D / q_val.den : ℕ) : ℚ) * (q_val.den : ℚ) *
                    ((q_val.num : ℚ) / (q_val.den : ℚ)) := by
                  conv_lhs => rw [h1]; rhs; rw [h2]
              _ = ((D / q_val.den : ℕ) : ℚ) * (q_val.num : ℚ) := by
                  rw [mul_assoc, mul_div_cancel₀ _ hdnz]
              _ = (((D / q_val.den : ℕ) : ℤ) * q_val.num : ℤ) := by
                  rw [Int.cast_mul, Int.cast_natCast]
          rw [hq_eq, Rat.den_intCast]
        exact (Rat.intCast_num_of_den_eq_one hden1).symm
      have hx0_int : (D : ℚ) * x0 = ((D * x0).num : ℚ) :=
        hmul_den x0 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
      have hx1_int : (D : ℚ) * x1 = ((D * x1).num : ℚ) :=
        hmul_den x1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
      have hx2_int : (D : ℚ) * x2 = ((D * x2).num : ℚ) :=
        hmul_den x2 (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      have hx3_int : (D : ℚ) * x3 = ((D * x3).num : ℚ) := hmul_den x3 (dvd_mul_left _ _)
      have hQ : ((∑ j : Fin 4, γ j * vStar j : ℤ) : ℚ) = (zStar : ℚ) := by
        have hv0 : vStar 0 = (D : ℤ) := rfl
        have hv1 : vStar 1 = (D * x0).num := rfl
        have hv2 : vStar 2 = (D * x1).num := rfl
        have hv3 : vStar 3 = (D * x2).num := rfl
        rw [Fin.sum_univ_four, hv0, hv1, hv2, hv3]
        push_cast
        rw [← hx0_int, ← hx1_int, ← hx2_int, ← hx3_int]
        have hlin : (γ 1 : ℚ) * x0 + (γ 2 : ℚ) * x1 + (γ 3 : ℚ) * x2 +
            (-1 : ℚ) * x3 + (γ 0 : ℚ) * 1 = 0 := by
          simpa [x0, x1, x2, x3, smul_eq_mul] using hφ_row
        linear_combination (D : ℚ) * hlin
      exact Int.cast_injective hQ

/-- **Affine-Hyperplane Lattice-Point Bound in $[-T_1, T_1]^4$**:
any finite subset $S \subseteq [-T_1, T_1]^4 \cap \mathbb{Z}^4$ lying in a proper affine
hyperplane $\langle \gamma, v_* \rangle = z_*$ ($v_* \neq 0$) has cardinality at most
$(2 T_1 + 1)^3$. -/
theorem affineHyperplane_card_le (S : Finset (Fin 4 → ℤ)) (T₁ : ℕ)
    (vStar : Fin 4 → ℤ) (hv : vStar ≠ 0) (zStar : ℤ)
    (hbound : ∀ γ ∈ S, ∀ j : Fin 4, (γ j).natAbs ≤ T₁)
    (hplane : ∀ γ ∈ S, ∑ j : Fin 4, γ j * vStar j = zStar) :
    S.card ≤ (2 * T₁ + 1) ^ 3 := by
  classical
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
  let proj : (Fin 4 → ℤ) → (Fin 3 → ℕ) :=
    fun γ k ↦ (γ (j₀.succAbove k) + (T₁ : ℤ)).toNat
  let box : Finset (Fin 3 → ℕ) :=
    Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * T₁ + 1)
  have hmaps : ∀ γ ∈ S, proj γ ∈ box := by
    intro γ hγ
    simp only [box, Fintype.mem_piFinset, Finset.mem_range, proj]
    intro k
    have hb := hbound γ hγ (j₀.succAbove k)
    omega
  have hinj : Set.InjOn proj (S : Set (Fin 4 → ℤ)) := by
    intro γ₁ hγ₁ γ₂ hγ₂ hproj
    have hother : ∀ j : Fin 4, j ≠ j₀ → γ₁ j = γ₂ j := by
      intro j hj
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      have hk_eq := congrFun hproj k
      have hb1 := hbound γ₁ hγ₁ (j₀.succAbove k)
      have hb2 := hbound γ₂ hγ₂ (j₀.succAbove k)
      dsimp only [proj] at hk_eq
      omega
    have hsum1 : ∑ j : Fin 4, γ₁ j * vStar j =
        γ₁ j₀ * vStar j₀ + ∑ j ∈ Finset.univ.erase j₀, γ₁ j * vStar j :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ γ₁ j * vStar j) (Finset.mem_univ j₀)).symm
    have hsum2 : ∑ j : Fin 4, γ₂ j * vStar j =
        γ₂ j₀ * vStar j₀ + ∑ j ∈ Finset.univ.erase j₀, γ₂ j * vStar j :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ γ₂ j * vStar j) (Finset.mem_univ j₀)).symm
    have hrest_eq : ∑ j ∈ Finset.univ.erase j₀, γ₁ j * vStar j =
        ∑ j ∈ Finset.univ.erase j₀, γ₂ j * vStar j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hother j (Finset.ne_of_mem_erase hj)]
    have hz1 := hplane γ₁ hγ₁
    have hz2 := hplane γ₂ hγ₂
    have hj0_mul : (γ₁ j₀ - γ₂ j₀) * vStar j₀ = 0 := by linarith
    have hj0_eq : γ₁ j₀ = γ₂ j₀ := sub_eq_zero.mp ((mul_eq_zero.mp hj0_mul).resolve_right hj₀)
    ext j
    by_cases hj : j = j₀
    · subst hj; exact hj0_eq
    · exact hother j hj
  have hcard_le : S.card ≤ box.card := Finset.card_le_card_of_injOn proj hmaps hinj
  have hbox_card : box.card = (2 * T₁ + 1) ^ 3 := by
    dsimp only [box]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_range]
  omega

/-- **Section 5.1 Congruence-Fiber Counting Bound**:
for $q > 120 T_1^4$ and $\gcd(v_0, q) = 1$, any finite subset $S \subseteq [-T_1, T_1]^4$
satisfying the modular linear condition $\langle \gamma, v \rangle \equiv r \pmod q$ has
cardinality at most $(2 T_1 + 1)^3$. -/
theorem claim_wStar_fiber_card_le (S : Finset (Fin 4 → ℤ)) (v : Fin 4 → ℤ) (r : ℤ) (q T₁ : ℕ)
    (hT₁ : 1 ≤ T₁) (hq : 120 * T₁ ^ 4 < q) (hcop : IsCoprime (v 0) (q : ℤ))
    (hbound : ∀ γ ∈ S, ∀ j : Fin 4, (γ j).natAbs ≤ T₁)
    (hcong : ∀ γ ∈ S, (∑ j : Fin 4, γ j * v j) ≡ r [ZMOD q]) :
    S.card ≤ (2 * T₁ + 1) ^ 3 := by
  obtain ⟨vStar, hvStar, zStar, hplane⟩ :=
    claim_wStar S v r q T₁ hT₁ hq hcop hbound hcong
  exact affineHyperplane_card_le S T₁ vStar hvStar zStar hbound hplane

/-- **Section 5.1 Matrix Curvature-Fiber Multiplicity Bound (`M_a`)**:
for a finite set `F ⊆ M₄(ℤ)` whose 0-th rows lie in `[-T₁, T₁]^4` and have multiplicity at
most `M_row`, and a vector `v : Fin 4 → ℤ` with `IsCoprime (v 0) (q : ℤ)` for some
`q > 120 * T₁^4`, the number of `γ ∈ F` with `(γ *ᵥ v) 0 = a₀` is at most
`M_row * (2 * T₁ + 1)^3`. -/
theorem matrix_curv_fiber_card_le (F : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (v : Fin 4 → ℤ)
    (q T₁ M_row : ℕ) (hT₁ : 1 ≤ T₁) (hq : 120 * T₁ ^ 4 < q)
    (hcop : IsCoprime (v 0) (q : ℤ))
    (hbound : ∀ γ ∈ F, ∀ j : Fin 4, (γ 0 j).natAbs ≤ T₁)
    (hrow : ∀ w : Fin 4 → ℤ, (F.filter (fun γ ↦ γ 0 = w)).card ≤ M_row)
    (a₀ : ℤ) :
    (F.filter (fun γ ↦ (γ *ᵥ v) 0 = a₀)).card ≤ M_row * (2 * T₁ + 1) ^ 3 := by
  let F_a := F.filter (fun γ ↦ (γ *ᵥ v) 0 = a₀)
  let S := F_a.image (fun γ ↦ γ 0)
  have hcard_Fa : F_a.card ≤ S.card * M_row := by
    have hfib : F_a.card = ∑ w ∈ S, (F_a.filter (fun γ ↦ γ 0 = w)).card :=
      Finset.card_eq_sum_card_fiberwise (fun γ hγ ↦ Finset.mem_image_of_mem _ hγ)
    rw [hfib]
    calc ∑ w ∈ S, (F_a.filter (fun γ ↦ γ 0 = w)).card
        ≤ ∑ _w ∈ S, M_row := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          have hsub : F_a.filter (fun γ ↦ γ 0 = w) ⊆ F.filter (fun γ ↦ γ 0 = w) := by
            intro γ hγ
            simp only [Finset.mem_filter, F_a] at hγ ⊢
            exact ⟨hγ.1.1, hγ.2⟩
          exact (Finset.card_le_card hsub).trans (hrow w)
      _ = S.card * M_row := by simp [Finset.sum_const]
  have hS_bd : S.card ≤ (2 * T₁ + 1) ^ 3 := by
    refine claim_wStar_fiber_card_le S v a₀ q T₁ hT₁ hq hcop ?_ ?_
    · intro w hw j
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hw
      exact hbound γ (Finset.filter_subset _ _ hγ) j
    · intro w hw
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hw
      have hγ_eq : (γ *ᵥ v) 0 = a₀ := (Finset.mem_filter.mp hγ).2
      have hdot : (∑ j : Fin 4, γ 0 j * v j) = a₀ := by
        simpa [Matrix.mulVec, dotProduct] using hγ_eq
      rw [hdot]
  calc F_a.card ≤ S.card * M_row := hcard_Fa
    _ ≤ (2 * T₁ + 1) ^ 3 * M_row := Nat.mul_le_mul_right M_row hS_bd
    _ = M_row * (2 * T₁ + 1) ^ 3 := Nat.mul_comm _ _

end Papers.arxiv_1205_4416
