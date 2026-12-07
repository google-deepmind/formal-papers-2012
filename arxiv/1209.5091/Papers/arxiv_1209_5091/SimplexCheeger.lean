module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Steenbergen, Caroline Klivans, Sayan
   Mukherjee, "A Cheeger-Type Inequality on Simplicial Complexes", arXiv:1209.5091,
   https://arxiv.org/abs/1209.5091. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1209_5091.DiameterRadius

/-!
# Coboundary and Boundary Cheeger Bounds on Standard Simplices

Cheeger-type lower bounds on the standard simplex $\Sigma^{m - 1}$ (`standardSimplex (m - 1)`) via
Meshulam–Wallach vertex contraction on cochains and dual vertex coning on ordered chains over
$\mathbb{Z}_2$, together with reduced degree-$0$ bounds and unreduced degree-$0$ counterexamples.

## Main declarations

- **Standard simplex coboundary Cheeger bounds** (`Papers.arxiv_1209_5091`):
  `reducedCoboundaryCheeger_standardSimplex_zero_ge`, `coboundaryCheeger_standardSimplex_ge`,
  `reducedCoboundaryCheeger_standardSimplex_ge`, `coboundaryCheeger_standardSimplex_pred_ge`,
  `reducedCoboundaryCheeger_standardSimplex_pred_ge`.
- **Standard simplex boundary Cheeger bounds** (`Papers.arxiv_1209_5091`):
  `reducedBoundaryCheeger_standardSimplex_zero_eq_one`, `boundaryCheeger_standardSimplex_ge`,
  `reducedBoundaryCheeger_standardSimplex_ge`, `boundaryCheeger_standardSimplex_pred_ge`,
  `reducedBoundaryCheeger_standardSimplex_pred_ge`.
- **Unreduced degree-$0$ counterexamples** (`Papers.arxiv_1209_5091`):
  `coboundaryCheeger_standardSimplex_zero_eq_zero`,
  `boundaryCheeger_standardSimplex_zero_eq_zero`,
  `not_coboundaryCheeger_standardSimplex_one_zero_ge`,
  `not_boundaryCheeger_standardSimplex_one_zero_ge`.

## Source correspondence

- `Comb_Boundary_Cheeger_Inequality.tex` (`arXiv:1209.5091`),
  *A Cheeger-type inequality on simplicial complexes* by John Steenbergen, Caroline Klivans, and
  Sayan Mukherjee:
  - Section 2.5, Lemma 2.6 (lines 301–308): $h^k(\Sigma^{m - 1}) \ge m / (k + 2)$ and
    $h_k(\Sigma^{m - 1}) \ge m / (m - k)$.

## Formalization Notes

- In Section 2.5, Lemma 2.6 (lines 302–307 of `arXiv:1209.5091`), the inequalities
  $h^k(\Sigma^{m - 1}) \ge m / (k + 2)$ and $h_k(\Sigma^{m - 1}) \ge m / (m - k)$ are stated "for
  all $k$" within the valid degree ranges $0 \le k < m - 1$ (coboundary) and $0 \le k \le m - 1$
  (boundary). Under the unreduced Definitions 2.1–2.2 at $k = 0$, however,
  $H^0(\Sigma^{m - 1}; \mathbb{Z}_2) \neq 0$ and $H_0(\Sigma^{m - 1}; \mathbb{Z}_2) \neq 0$ force
  $h^0(\Sigma^{m - 1}) = 0$ and $h_0(\Sigma^{m - 1}) = 0$, as witnessed on $\Sigma^1$
  (`standardSimplex 1`, $m = 2$, $k = 0$) by `not_coboundaryCheeger_standardSimplex_one_zero_ge`
  and `not_boundaryCheeger_standardSimplex_one_zero_ge`. Both inequalities hold in full generality
  for $1 \le k$ under the unreduced definitions (`coboundaryCheeger_standardSimplex_pred_ge`,
  `boundaryCheeger_standardSimplex_pred_ge`) and for all $k \ge 0$ under the reduced degree-$0$
  conventions of Section 2.4 (`reducedCoboundaryCheeger_standardSimplex_pred_ge`,
  `reducedBoundaryCheeger_standardSimplex_pred_ge`).
-/

public section

noncomputable section

namespace Papers.arxiv_1209_5091

open AbstractSimplicialComplex

/-! ### 1. Standard simplex cells, vertex contraction, and dual coning -/

section ContractionAndConing

private theorem zmod2_add_self : ∀ a : ZMod 2, a + a = 0 := by decide
private theorem zmod2_add_add_cancel : ∀ a b : ZMod 2, a + (b + a) = b := by decide
private theorem zmod2_self_add_add : ∀ a b : ZMod 2, a + (a + b) = b := by decide
private theorem zmod2_add_eq_of_add_eq : ∀ a b c : ZMod 2, a + b = c → c + a = b := by decide
private theorem zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
private theorem zmod2_ne_zero_iff : ∀ a : ZMod 2, a ≠ 0 ↔ a = 1 := by decide

private def mkSimplexCell {n k : ℕ} (s : Finset (Fin (n + 1))) (hs : s.card = k + 1) :
    (standardSimplex n).RealizationCell k :=
  ⟨⟨s, mem_standardSimplex_iff.mpr (Finset.card_pos.mp (by omega))⟩, hs⟩

private theorem mkSimplexCell_val {n k : ℕ} (s : Finset (Fin (n + 1))) (hs : s.card = k + 1) :
    (mkSimplexCell s hs).1.1 = s :=
  rfl

private def evalErase {n r : ℕ} (φ : SimplicialCochain (standardSimplex n) (ZMod 2) r)
    (s : Finset (Fin (n + 1))) (w : Fin (n + 1)) : ZMod 2 :=
  if h : (s.erase w).card = r + 1 then φ (mkSimplexCell (s.erase w) h) else 0

private theorem evalErase_eq_of_val_eq {n r : ℕ}
    (φ : SimplicialCochain (standardSimplex n) (ZMod 2) r)
    {s : Finset (Fin (n + 1))} {w : Fin (n + 1)} {c : (standardSimplex n).RealizationCell r}
    (hc : c.1.1 = s.erase w) :
    evalErase φ s w = φ c := by
  have hcard : (s.erase w).card = r + 1 := hc ▸ c.2
  simp only [evalErase, hcard, ↓reduceDIte]
  exact congrArg φ (RealizationCell.ext hc.symm)

private theorem coboundaryMap_standardSimplex_apply {n r : ℕ}
    (φ : SimplicialCochain (standardSimplex n) (ZMod 2) r)
    (τ : (standardSimplex n).RealizationCell (r + 1)) :
    coboundaryMap (standardSimplex n) (ZMod 2) r φ τ =
      ∑ w ∈ τ.1.1, evalErase φ τ.1.1 w := by
  rw [coboundaryMap_zmod2_apply]
  have h1 : (∑ j : Fin (r + 2), φ (τ.face j)) =
      ∑ j : Fin (r + 2), evalErase φ τ.1.1 (τ.vertexEmbedding j) :=
    Finset.sum_congr rfl fun j _ ↦ (evalErase_eq_of_val_eq φ (τ.face_val j)).symm
  rw [h1, ← Finset.sum_image (fun _ _ _ _ h ↦ τ.vertexEmbedding.injective h),
    τ.image_vertexEmbedding]

private def contractCochain (n r : ℕ) (v : Fin (n + 1)) :
    SimplicialCochain (standardSimplex n) (ZMod 2) (r + 1) →ₗ[ZMod 2]
      SimplicialCochain (standardSimplex n) (ZMod 2) r where
  toFun ψ ρ :=
    if hv : v ∉ ρ.1.1 then
      ψ (mkSimplexCell (insert v ρ.1.1) (by rw [Finset.card_insert_of_notMem hv, ρ.2]))
    else 0
  map_add' ψ₁ ψ₂ := by ext ρ; dsimp; split_ifs <;> simp
  map_smul' a ψ := by ext ρ; dsimp; split_ifs <;> simp

private theorem contractCochain_apply_of_notMem {n r : ℕ} {v : Fin (n + 1)}
    (ψ : SimplicialCochain (standardSimplex n) (ZMod 2) (r + 1))
    {ρ : (standardSimplex n).RealizationCell r} (hv : v ∉ ρ.1.1) :
    contractCochain n r v ψ ρ =
      ψ (mkSimplexCell (insert v ρ.1.1) (by rw [Finset.card_insert_of_notMem hv, ρ.2])) := by
  change (if h : v ∉ ρ.1.1 then _ else 0) = _
  split_ifs; rfl

private theorem contractCochain_apply_of_mem {n r : ℕ} {v : Fin (n + 1)}
    (ψ : SimplicialCochain (standardSimplex n) (ZMod 2) (r + 1))
    {ρ : (standardSimplex n).RealizationCell r} (hv : v ∈ ρ.1.1) :
    contractCochain n r v ψ ρ = 0 := by
  change (if h : v ∉ ρ.1.1 then _ else 0) = 0
  simp only [hv, not_true_eq_false, ↓reduceDIte]

private theorem coboundaryMap_contractCochain_add_contractCochain_coboundaryMap
    (n q : ℕ) (v : Fin (n + 1)) (ϕ : SimplicialCochain (standardSimplex n) (ZMod 2) (q + 1)) :
    coboundaryMap (standardSimplex n) (ZMod 2) q (contractCochain n q v ϕ) +
      contractCochain n (q + 1) v (coboundaryMap (standardSimplex n) (ZMod 2) (q + 1) ϕ) = ϕ := by
  ext σ
  rw [Pi.add_apply, coboundaryMap_standardSimplex_apply]
  by_cases hv : v ∈ σ.1.1
  · rw [contractCochain_apply_of_mem _ hv, add_zero, Finset.sum_eq_single v]
    · have hcard : (σ.1.1.erase v).card = q + 1 := by
        rw [Finset.card_erase_of_mem hv, σ.2]; rfl
      rw [evalErase_eq_of_val_eq _ (mkSimplexCell_val (σ.1.1.erase v) hcard),
        contractCochain_apply_of_notMem _ (Finset.notMem_erase v σ.1.1)]
      exact congrArg ϕ (RealizationCell.ext (Finset.insert_erase hv))
    · intro w hw hwv
      have hcard : (σ.1.1.erase w).card = q + 1 := by
        rw [Finset.card_erase_of_mem hw, σ.2]; rfl
      rw [evalErase_eq_of_val_eq _ (mkSimplexCell_val (σ.1.1.erase w) hcard)]
      exact contractCochain_apply_of_mem ϕ (Finset.mem_erase.mpr ⟨hwv.symm, hv⟩)
    · intro hnot; exact (hnot hv).elim
  · rw [contractCochain_apply_of_notMem _ hv, coboundaryMap_standardSimplex_apply]
    dsimp only [mkSimplexCell_val]
    rw [Finset.sum_insert hv]
    have herase_v : evalErase ϕ (insert v σ.1.1) v = ϕ σ :=
      evalErase_eq_of_val_eq ϕ (Finset.erase_insert hv).symm
    have hsum_eq : (∑ w ∈ σ.1.1, evalErase (contractCochain n q v ϕ) σ.1.1 w) =
        ∑ w ∈ σ.1.1, evalErase ϕ (insert v σ.1.1) w := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hvw : v ≠ w := fun heq ↦ hv (heq ▸ hw)
      have hcard_er : (σ.1.1.erase w).card = q + 1 := by
        rw [Finset.card_erase_of_mem hw, σ.2]; rfl
      have hnot_er : v ∉ σ.1.1.erase w := fun hm ↦ hv (Finset.mem_of_mem_erase hm)
      rw [evalErase_eq_of_val_eq _ (mkSimplexCell_val (σ.1.1.erase w) hcard_er),
        contractCochain_apply_of_notMem ϕ hnot_er]
      symm
      exact evalErase_eq_of_val_eq ϕ (Finset.erase_insert_of_ne hvw).symm
    rw [herase_v, hsum_eq]
    exact zmod2_add_add_cancel _ _

private theorem sum_cochainHammingNorm_contractCochain (n r : ℕ)
    (ψ : SimplicialCochain (standardSimplex n) (ZMod 2) (r + 1)) :
    (∑ v : Fin (n + 1), cochainHammingNorm (contractCochain n r v ψ)) =
      (r + 2) * cochainHammingNorm ψ := by
  have hfin := (isSimplicialMComplex_standardSimplex n).finite_face
  let _ := Fintype.ofFinite ((standardSimplex n).RealizationCell r)
  let _ := Fintype.ofFinite ((standardSimplex n).RealizationCell (r + 1))
  have hnorm_card : ∀ (k : ℕ) [Fintype ((standardSimplex n).RealizationCell k)]
      (f : SimplicialCochain (standardSimplex n) (ZMod 2) k),
      cochainHammingNorm f = (Finset.univ.filter fun c ↦ f c ≠ 0).card := fun k _ f ↦ by
    rw [cochainHammingNorm_def, ← Set.ncard_coe_finset (Finset.univ.filter fun c ↦ f c ≠ 0)]
    congr 1; ext c; simp [Function.mem_support]
  have hbij : ∀ v : Fin (n + 1),
      cochainHammingNorm (contractCochain n r v ψ) =
        (Finset.univ.filter fun τ : (standardSimplex n).RealizationCell (r + 1) ↦
          ψ τ ≠ 0 ∧ v ∈ τ.1.1).card := fun v ↦ by
    rw [hnorm_card]
    refine Finset.card_bij
      (fun ρ hρ ↦
        have hv : v ∉ ρ.1.1 := fun hm ↦
          (Finset.mem_filter.mp hρ).2 (contractCochain_apply_of_mem ψ hm)
        mkSimplexCell (insert v ρ.1.1) (by rw [Finset.card_insert_of_notMem hv, ρ.2]))
      (fun ρ hρ ↦ ?_) (fun ρ₁ hρ₁ ρ₂ hρ₂ heq ↦ ?_) (fun τ hτ ↦ ?_)
    · dsimp only
      have hne := (Finset.mem_filter.mp hρ).2
      have hv : v ∉ ρ.1.1 := fun hm ↦ hne (contractCochain_apply_of_mem ψ hm)
      rw [contractCochain_apply_of_notMem ψ hv] at hne
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, Finset.mem_insert_self v ρ.1.1⟩
    · dsimp only at heq
      have hv₁ : v ∉ ρ₁.1.1 := fun hm ↦
        (Finset.mem_filter.mp hρ₁).2 (contractCochain_apply_of_mem ψ hm)
      have hv₂ : v ∉ ρ₂.1.1 := fun hm ↦
        (Finset.mem_filter.mp hρ₂).2 (contractCochain_apply_of_mem ψ hm)
      have hval : insert v ρ₁.1.1 = insert v ρ₂.1.1 := congrArg (fun c ↦ c.1.1) heq
      refine RealizationCell.ext ?_
      rw [← Finset.erase_insert hv₁, hval, Finset.erase_insert hv₂]
    · obtain ⟨-, hψτ, hvτ⟩ := Finset.mem_filter.mp hτ
      have hcard : (τ.1.1.erase v).card = r + 1 := by
        rw [Finset.card_erase_of_mem hvτ, τ.2]; rfl
      let ρ := mkSimplexCell (τ.1.1.erase v) hcard
      have hvρ : v ∉ ρ.1.1 := Finset.notMem_erase v τ.1.1
      have hins : mkSimplexCell (insert v ρ.1.1)
          (by rw [Finset.card_insert_of_notMem hvρ, ρ.2]) = τ :=
        RealizationCell.ext (Finset.insert_erase hvτ)
      refine ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hins⟩
      rw [contractCochain_apply_of_notMem ψ hvρ, hins]
      exact hψτ
  simp_rw [hbij, hnorm_card (r + 1) ψ]
  have hswap : (∑ v : Fin (n + 1),
        (Finset.univ.filter fun τ : (standardSimplex n).RealizationCell (r + 1) ↦
          ψ τ ≠ 0 ∧ v ∈ τ.1.1).card) =
      ∑ τ ∈ Finset.univ.filter (fun τ ↦ ψ τ ≠ 0),
        (Finset.univ.filter fun v : Fin (n + 1) ↦ v ∈ τ.1.1).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases hψ : ψ τ ≠ 0 <;> simp [hψ]
  have hconst : (∑ τ ∈ Finset.univ.filter (fun τ ↦ ψ τ ≠ 0),
        (Finset.univ.filter fun v : Fin (n + 1) ↦ v ∈ τ.1.1).card) =
      ∑ _ ∈ Finset.univ.filter (fun τ ↦ ψ τ ≠ 0), (r + 2) :=
    Finset.sum_congr rfl fun τ _ ↦ by
      have hf : (Finset.univ.filter fun v : Fin (n + 1) ↦ v ∈ τ.1.1) = τ.1.1 := by ext v; simp
      rw [hf, τ.2]
  rw [hswap, hconst, Finset.sum_const, smul_eq_mul, mul_comm]

private def coneChain (n r : ℕ) (v : Fin (n + 1)) :
    TauCeti.OrderedSimplicialChain (standardSimplex n) (ZMod 2) r →ₗ[ZMod 2]
      TauCeti.OrderedSimplicialChain (standardSimplex n) (ZMod 2) (r + 1) :=
  Finsupp.linearCombination (ZMod 2) fun ρ ↦
    if hv : v ∉ ρ.1.1 then
      Finsupp.single (mkSimplexCell (insert v ρ.1.1)
        (by rw [Finset.card_insert_of_notMem hv, ρ.2])) 1
    else 0

private theorem cochainDualEquiv_contractCochain (n r : ℕ) (v : Fin (n + 1))
    (ψ : SimplicialCochain (standardSimplex n) (ZMod 2) (r + 1)) :
    cochainDualEquiv (standardSimplex n) (ZMod 2) r (contractCochain n r v ψ) =
      (cochainDualEquiv (standardSimplex n) (ZMod 2) (r + 1) ψ).comp (coneChain n r v) := by
  refine Finsupp.lhom_ext' fun ρ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    cochainDualEquiv_apply_single, one_mul, coneChain, Finsupp.linearCombination_single, one_smul]
  split_ifs with hv
  · rw [contractCochain_apply_of_mem ψ hv, map_zero]
  · rw [contractCochain_apply_of_notMem ψ hv, cochainDualEquiv_apply_single, one_mul]

private theorem cochainDualEquiv_pi_single_one {n k : ℕ}
    (σ : (standardSimplex n).RealizationCell k)
    (c : TauCeti.OrderedSimplicialChain (standardSimplex n) (ZMod 2) k) :
    cochainDualEquiv (standardSimplex n) (ZMod 2) k (Pi.single σ 1) c = c σ := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single ρ a =>
    rw [cochainDualEquiv_apply_single]
    by_cases h : ρ = σ
    · subst h; simp
    · simp [h]

private theorem boundary_coneChain_add_coneChain_boundary (n q : ℕ) (v : Fin (n + 1))
    (c : TauCeti.OrderedSimplicialChain (standardSimplex n) (ZMod 2) (q + 1)) :
    TauCeti.OrderedSimplicialChain.boundary (ZMod 2) (q + 1) (coneChain n (q + 1) v c) +
      coneChain n q v (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) q c) = c := by
  ext σ
  let ϕ : SimplicialCochain (standardSimplex n) (ZMod 2) (q + 1) := Pi.single σ 1
  rw [← cochainDualEquiv_pi_single_one σ, ← cochainDualEquiv_pi_single_one σ c]
  change cochainDualEquiv (standardSimplex n) (ZMod 2) (q + 1) ϕ _ =
    cochainDualEquiv (standardSimplex n) (ZMod 2) (q + 1) ϕ c
  rw [map_add]
  have h1 : cochainDualEquiv (standardSimplex n) (ZMod 2) (q + 1) ϕ
      (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) (q + 1) (coneChain n (q + 1) v c)) =
      cochainDualEquiv (standardSimplex n) (ZMod 2) (q + 1)
        (contractCochain n (q + 1) v
          (coboundaryMap (standardSimplex n) (ZMod 2) (q + 1) ϕ)) c := by
    rw [cochainDualEquiv_contractCochain, LinearMap.comp_apply, cochainDualEquiv_coboundaryMap,
      LinearMap.comp_apply]
  have h2 : cochainDualEquiv (standardSimplex n) (ZMod 2) (q + 1) ϕ
      (coneChain n q v (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) q c)) =
      cochainDualEquiv (standardSimplex n) (ZMod 2) (q + 1)
        (coboundaryMap (standardSimplex n) (ZMod 2) q (contractCochain n q v ϕ)) c := by
    rw [cochainDualEquiv_coboundaryMap, LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← cochainDualEquiv_contractCochain]
  rw [h1, h2, ← LinearMap.add_apply, ← map_add, add_comm (contractCochain _ _ _ _),
    coboundaryMap_contractCochain_add_contractCochain_coboundaryMap]

private theorem coneChain_apply_eq_of_mem {n r : ℕ} {v : Fin (n + 1)}
    (d : TauCeti.OrderedSimplicialChain (standardSimplex n) (ZMod 2) r)
    {τ : (standardSimplex n).RealizationCell (r + 1)} (hv : v ∈ τ.1.1) :
    coneChain n r v d τ =
      d (mkSimplexCell (τ.1.1.erase v) (by rw [Finset.card_erase_of_mem hv, τ.2]; rfl)) := by
  let ρ₀ := mkSimplexCell (τ.1.1.erase v) (by rw [Finset.card_erase_of_mem hv, τ.2]; rfl)
  rw [← cochainDualEquiv_pi_single_one τ, ← LinearMap.comp_apply,
    ← cochainDualEquiv_contractCochain]
  have hcon : contractCochain n r v (Pi.single τ 1) = Pi.single ρ₀ 1 := by
    ext ρ
    by_cases hρ : ρ = ρ₀
    · subst hρ
      have hvρ : v ∉ ρ₀.1.1 := Finset.notMem_erase v τ.1.1
      rw [contractCochain_apply_of_notMem _ hvρ]
      have hins : mkSimplexCell (insert v ρ₀.1.1)
          (by rw [Finset.card_insert_of_notMem hvρ, ρ₀.2]) = τ :=
        RealizationCell.ext (Finset.insert_erase hv)
      simp [hins]
    · rw [Pi.single_eq_of_ne hρ]
      by_cases hvρ : v ∉ ρ.1.1
      · rw [contractCochain_apply_of_notMem _ hvρ]
        have hne_τ : mkSimplexCell (insert v ρ.1.1)
            (by rw [Finset.card_insert_of_notMem hvρ, ρ.2]) ≠ τ := fun heq ↦ hρ <| by
          refine RealizationCell.ext ?_
          have hval : insert v ρ.1.1 = τ.1.1 := congrArg (fun c ↦ c.1.1) heq
          rw [← Finset.erase_insert hvρ, hval]; rfl
        exact Pi.single_eq_of_ne hne_τ _
      · exact contractCochain_apply_of_mem _ (not_not.mp hvρ)
  rw [hcon, cochainDualEquiv_pi_single_one]

private theorem coneChain_apply_eq_zero_of_notMem {n r : ℕ} {v : Fin (n + 1)}
    (d : TauCeti.OrderedSimplicialChain (standardSimplex n) (ZMod 2) r)
    {τ : (standardSimplex n).RealizationCell (r + 1)} (hv : v ∉ τ.1.1) :
    coneChain n r v d τ = 0 := by
  rw [← cochainDualEquiv_pi_single_one τ, ← LinearMap.comp_apply,
    ← cochainDualEquiv_contractCochain]
  have hcon : contractCochain n r v (Pi.single τ 1) = 0 := by
    ext ρ
    by_cases hvρ : v ∉ ρ.1.1
    · rw [contractCochain_apply_of_notMem _ hvρ]
      have hne_τ : mkSimplexCell (insert v ρ.1.1)
          (by rw [Finset.card_insert_of_notMem hvρ, ρ.2]) ≠ τ := fun heq ↦
        hv ((congrArg (fun c ↦ c.1.1) heq) ▸ Finset.mem_insert_self v ρ.1.1)
      exact Pi.single_eq_of_ne hne_τ _
    · exact contractCochain_apply_of_mem _ (not_not.mp hvρ)
  rw [hcon, map_zero, LinearMap.zero_apply]

private theorem sum_chainHammingNorm_coneChain (n r : ℕ)
    (d : TauCeti.OrderedSimplicialChain (standardSimplex n) (ZMod 2) r) :
    (∑ v : Fin (n + 1), chainHammingNorm (coneChain n r v d)) =
      (n + 1 - (r + 1)) * chainHammingNorm d := by
  have hbij : ∀ v : Fin (n + 1),
      chainHammingNorm (coneChain n r v d) =
        (d.support.filter fun ρ ↦ v ∉ ρ.1.1).card := fun v ↦ by
    rw [chainHammingNorm_def]
    symm
    refine Finset.card_bij
      (fun ρ hρ ↦
        have hv : v ∉ ρ.1.1 := (Finset.mem_filter.mp hρ).2
        mkSimplexCell (insert v ρ.1.1) (by rw [Finset.card_insert_of_notMem hv, ρ.2]))
      (fun ρ hρ ↦ ?_) (fun ρ₁ hρ₁ ρ₂ hρ₂ heq ↦ ?_) (fun τ hτ ↦ ?_)
    · dsimp only
      obtain ⟨hsupp, hv⟩ := Finset.mem_filter.mp hρ
      let τ := mkSimplexCell (insert v ρ.1.1) (by rw [Finset.card_insert_of_notMem hv, ρ.2])
      have hvτ : v ∈ τ.1.1 := Finset.mem_insert_self v ρ.1.1
      rw [Finsupp.mem_support_iff, coneChain_apply_eq_of_mem d hvτ]
      have her : mkSimplexCell (τ.1.1.erase v)
          (by rw [Finset.card_erase_of_mem hvτ, τ.2]; rfl) = ρ :=
        RealizationCell.ext (Finset.erase_insert hv)
      rw [her]
      exact Finsupp.mem_support_iff.mp hsupp
    · dsimp only at heq
      have hv₁ : v ∉ ρ₁.1.1 := (Finset.mem_filter.mp hρ₁).2
      have hv₂ : v ∉ ρ₂.1.1 := (Finset.mem_filter.mp hρ₂).2
      have hval : insert v ρ₁.1.1 = insert v ρ₂.1.1 := congrArg (fun c ↦ c.1.1) heq
      refine RealizationCell.ext ?_
      rw [← Finset.erase_insert hv₁, hval, Finset.erase_insert hv₂]
    · have hne := Finsupp.mem_support_iff.mp hτ
      have hvτ : v ∈ τ.1.1 := by
        by_contra hnot; exact hne (coneChain_apply_eq_zero_of_notMem d hnot)
      let ρ := mkSimplexCell (τ.1.1.erase v) (by rw [Finset.card_erase_of_mem hvτ, τ.2]; rfl)
      have hvρ : v ∉ ρ.1.1 := Finset.notMem_erase v τ.1.1
      rw [coneChain_apply_eq_of_mem d hvτ] at hne
      exact ⟨ρ, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, hvρ⟩,
        RealizationCell.ext (Finset.insert_erase hvτ)⟩
  simp_rw [hbij, Finset.card_filter]
  rw [Finset.sum_comm]
  have hconst : (∑ ρ ∈ d.support, ∑ v : Fin (n + 1), (if v ∉ ρ.1.1 then 1 else 0)) =
      ∑ _ ∈ d.support, (n + 1 - (r + 1)) :=
    Finset.sum_congr rfl fun ρ _ ↦ by
      rw [← Finset.card_filter]
      have hcompl : (Finset.univ.filter fun v : Fin (n + 1) ↦ v ∉ ρ.1.1) = ρ.1.1ᶜ := by
        ext v; simp
      rw [hcompl, Finset.card_compl, Fintype.card_fin, ρ.2]
  rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, chainHammingNorm_def]

end ContractionAndConing

/-! ### 2. Coboundary Cheeger bounds on `standardSimplex` -/

section CoboundarySimplexBounds

/-- On the standard $n$-simplex $\Sigma^n$ with $1 \le n$, the reduced $0$-th coboundary Cheeger
number satisfies $\widetilde{h}^0(\Sigma^n) \ge (n + 1) / 2$. -/
theorem reducedCoboundaryCheeger_standardSimplex_zero_ge {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℝ) / 2) ≤ reducedCoboundaryCheeger (standardSimplex n) 0 := by
  have _ := (isSimplicialMComplex_standardSimplex n).finite_face
  let _ := Fintype.ofFinite ((standardSimplex n).RealizationCell 1)
  rw [reducedCoboundaryCheeger_zero_eq_graphCut]
  let A : Set (Finset (Fin (n + 1))) := {S | S.Nonempty ∧ S ≠ Finset.univ}
  have hAne : A.Nonempty := by
    refine ⟨{0}, Finset.singleton_nonempty 0, fun heq ↦ ?_⟩
    have hmem : (⟨1, by omega⟩ : Fin (n + 1)) ∈ ({0} : Finset (Fin (n + 1))) :=
      heq.symm ▸ Finset.mem_univ _
    simp at hmem
  refine le_csInf (hAne.image _) ?_
  rintro _ ⟨S, ⟨hSne, hSuniv⟩, rfl⟩
  dsimp only
  have hcut : {e : (standardSimplex n).RealizationCell 1 | (e.1.1 ∩ S).card = 1}.ncard =
      S.card * (n + 1 - S.card) := by
    have hset : {e : (standardSimplex n).RealizationCell 1 | (e.1.1 ∩ S).card = 1}.ncard =
        (Finset.univ.filter fun e : (standardSimplex n).RealizationCell 1 ↦
          (e.1.1 ∩ S).card = 1).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
    have hcompl_card : (Sᶜ : Finset (Fin (n + 1))).card = n + 1 - S.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    rw [hset, ← hcompl_card, ← Finset.card_product]
    symm
    refine Finset.card_bij
      (fun p hp ↦
        have huv : p.1 ≠ p.2 := fun heq ↦
          Finset.mem_compl.mp (Finset.mem_product.mp hp).2 (heq ▸ (Finset.mem_product.mp hp).1)
        mkSimplexCell {p.1, p.2} (Finset.card_pair huv))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun e he ↦ ?_)
    · dsimp only
      obtain ⟨hu, hw⟩ := Finset.mem_product.mp hp
      have hw' : p.2 ∉ S := Finset.mem_compl.mp hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [mkSimplexCell_val]
      simp [Finset.insert_inter_of_mem hu, Finset.singleton_inter_of_notMem hw']
    · dsimp only at heq
      have hval : ({p₁.1, p₁.2} : Finset (Fin (n + 1))) = {p₂.1, p₂.2} :=
        congrArg (fun c ↦ c.1.1) heq
      obtain ⟨hu₁, hw₁⟩ := Finset.mem_product.mp hp₁
      obtain ⟨hu₂, hw₂⟩ := Finset.mem_product.mp hp₂
      have hint₁ : ({p₁.1, p₁.2} ∩ S : Finset (Fin (n + 1))) = {p₁.1} := by
        simp [Finset.insert_inter_of_mem hu₁,
          Finset.singleton_inter_of_notMem (Finset.mem_compl.mp hw₁)]
      have hint₂ : ({p₂.1, p₂.2} ∩ S : Finset (Fin (n + 1))) = {p₂.1} := by
        simp [Finset.insert_inter_of_mem hu₂,
          Finset.singleton_inter_of_notMem (Finset.mem_compl.mp hw₂)]
      have hp1 : p₁.1 = p₂.1 :=
        Finset.singleton_injective (hint₁.symm.trans ((congrArg (· ∩ S) hval).trans hint₂))
      have hc₁ : ({p₁.1, p₁.2} ∩ Sᶜ : Finset (Fin (n + 1))) = {p₁.2} := by
        rw [Finset.insert_inter_of_notMem (by simp [hu₁]), Finset.singleton_inter_of_mem hw₁]
      have hc₂ : ({p₂.1, p₂.2} ∩ Sᶜ : Finset (Fin (n + 1))) = {p₂.2} := by
        rw [Finset.insert_inter_of_notMem (by simp [hu₂]), Finset.singleton_inter_of_mem hw₂]
      have hp2 : p₁.2 = p₂.2 :=
        Finset.singleton_injective (hc₁.symm.trans ((congrArg (· ∩ Sᶜ) hval).trans hc₂))
      exact Prod.ext hp1 hp2
    · obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp he).2
      have hu_mem : u ∈ e.1.1 ∩ S := hu_eq ▸ Finset.mem_singleton_self u
      obtain ⟨hue, huS⟩ := Finset.mem_inter.mp hu_mem
      have hcard_er : (e.1.1.erase u).card = 1 := by
        rw [Finset.card_erase_of_mem hue, e.2]
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard_er
      have hwe_er : w ∈ e.1.1.erase u := hw_eq ▸ Finset.mem_singleton_self w
      obtain ⟨hwu, hwe⟩ := Finset.mem_erase.mp hwe_er
      have hwS : w ∉ S := fun hm ↦
        hwu (Finset.mem_singleton.mp (hu_eq ▸ Finset.mem_inter.mpr ⟨hwe, hm⟩))
      refine ⟨(u, w), Finset.mem_product.mpr ⟨huS, Finset.mem_compl.mpr hwS⟩, ?_⟩
      refine RealizationCell.ext ?_
      dsimp only [mkSimplexCell_val]
      rw [← hw_eq, Finset.insert_erase hue]
  rw [hcut, Fintype.card_fin]
  set a := S.card
  set b := n + 1 - a
  have ha_pos : 1 ≤ a := Finset.card_pos.mpr hSne
  have ha_lt : a < n + 1 := by
    have hle := Finset.card_le_univ S
    rw [Fintype.card_fin] at hle
    exact lt_of_le_of_ne hle fun heq ↦
      hSuniv (Finset.eq_univ_of_card S (heq.trans (Fintype.card_fin (n + 1)).symm))
  have hb_pos : 1 ≤ b := by omega
  have hab : a + b = n + 1 := by omega
  have hb_real : ((n + 1 : ℕ) : ℝ) - (a : ℝ) = (b : ℝ) :=
    (Nat.cast_sub (by omega : a ≤ n + 1)).symm
  rw [hb_real]
  rcases le_total a b with hab_le | hba_le
  · have hle_real : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab_le
    rw [min_eq_left hle_real, Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity)]
    have hsum : (n + 1 : ℝ) = (a : ℝ) + (b : ℝ) := by exact_mod_cast hab.symm
    linarith
  · have hle_real : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba_le
    rw [min_eq_right hle_real, Nat.cast_mul, mul_div_cancel_right₀ _ (by positivity)]
    have hsum : (n + 1 : ℝ) = (a : ℝ) + (b : ℝ) := by exact_mod_cast hab.symm
    linarith

/-- Meshulam–Wallach coboundary Cheeger lower bound on the standard $n$-simplex $\Sigma^n$: for
every $1 \le k < n$, $h^k(\Sigma^n) \ge (n + 1) / (k + 2)$. -/
theorem coboundaryCheeger_standardSimplex_ge {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ((n + 1 : ℝ) / (k + 2 : ℝ)) ≤ coboundaryCheeger (standardSimplex n) k := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_eq_add_one]
  have hne : LinearMap.range (inCoboundaryMap (standardSimplex n) (ZMod 2) (q + 1)) ≠ ⊤ := by
    obtain ⟨s, -, hscard⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (n + 1))))
        (n := q + 3) (by rw [Finset.card_fin]; omega)
    let τ : (standardSimplex n).RealizationCell (q + 2) := mkSimplexCell s hscard
    intro htop
    have hmem : (Pi.single (τ.face 0) (1 : ZMod 2) :
        SimplicialCochain (standardSimplex n) (ZMod 2) (q + 1)) ∈
        LinearMap.range (inCoboundaryMap (standardSimplex n) (ZMod 2) (q + 1)) := by
      rw [htop]; exact Submodule.mem_top
    have hker : coboundaryMap (standardSimplex n) (ZMod 2) (q + 1) (Pi.single (τ.face 0) 1) = 0 :=
      LinearMap.mem_ker.mp
        (range_inCoboundaryMap_le_ker_coboundaryMap (standardSimplex n) (ZMod 2) (q + 1) hmem)
    have hval := congrFun hker τ
    rw [coboundaryMap_zmod2_apply, Pi.zero_apply, Finset.sum_eq_single 0] at hval
    · simp at hval
    · intro j _ hj0
      have hne_face : τ.face j ≠ τ.face 0 := fun h ↦ hj0 (τ.face_injective h)
      simp [hne_face]
    · simp
  refine le_coboundaryCheeger hne fun ϕ hϕ ↦ ?_
  have hcos_le : ∀ v : Fin (n + 1),
      cochainCosetDist (standardSimplex n) (q + 1) ϕ ≤
        cochainHammingNorm
          (contractCochain n (q + 1) v
            (coboundaryMap (standardSimplex n) (ZMod 2) (q + 1) ϕ)) := fun v ↦ by
    have hhom := coboundaryMap_contractCochain_add_contractCochain_coboundaryMap n q v ϕ
    have heq : ϕ + coboundaryMap (standardSimplex n) (ZMod 2) q (contractCochain n q v ϕ) =
        contractCochain n (q + 1) v (coboundaryMap (standardSimplex n) (ZMod 2) (q + 1) ϕ) :=
      funext fun σ ↦ zmod2_add_eq_of_add_eq _ _ _ (congrFun hhom σ)
    rw [← heq]
    exact cochainCosetDist_le_add_of_mem ϕ ⟨contractCochain n q v ϕ, rfl⟩
  have hsum_le : (n + 1) * cochainCosetDist (standardSimplex n) (q + 1) ϕ ≤
      (q + 1 + 2) *
        cochainHammingNorm (coboundaryMap (standardSimplex n) (ZMod 2) (q + 1) ϕ) := by
    calc (n + 1) * cochainCosetDist (standardSimplex n) (q + 1) ϕ
        = ∑ _ : Fin (n + 1), cochainCosetDist (standardSimplex n) (q + 1) ϕ := by simp
      _ ≤ ∑ v : Fin (n + 1), cochainHammingNorm
            (contractCochain n (q + 1) v
              (coboundaryMap (standardSimplex n) (ZMod 2) (q + 1) ϕ)) :=
          Finset.sum_le_sum fun v _ ↦ hcos_le v
      _ = (q + 1 + 2) *
            cochainHammingNorm (coboundaryMap (standardSimplex n) (ZMod 2) (q + 1) ϕ) :=
          sum_cochainHammingNorm_contractCochain n (q + 1) _
  have hpos_cos : 0 < cochainCosetDist (standardSimplex n) (q + 1) ϕ :=
    (cochainCosetDist_pos_iff (standardSimplex n) (q + 1) ϕ).mpr hϕ
  have hreal : ((n + 1 : ℝ) * (cochainCosetDist (standardSimplex n) (q + 1) ϕ : ℝ)) ≤
      (((q + 1 : ℕ) + 2 : ℝ) *
        (cochainHammingNorm (coboundaryMap (standardSimplex n) (ZMod 2) (q + 1) ϕ) : ℝ)) := by
    exact_mod_cast hsum_le
  rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hpos_cos)]
  linarith

/-- Reduced coboundary Cheeger lower bound on the standard $n$-simplex $\Sigma^n$ for all degrees
$0 \le k < n$: $\widetilde{h}^k(\Sigma^n) \ge (n + 1) / (k + 2)$. -/
theorem reducedCoboundaryCheeger_standardSimplex_ge {n k : ℕ} (hkn : k < n) :
    ((n + 1 : ℝ) / (k + 2 : ℝ)) ≤ reducedCoboundaryCheeger (standardSimplex n) k := by
  rcases k with _ | q
  · simpa using reducedCoboundaryCheeger_standardSimplex_zero_ge (by omega)
  · rw [reducedCoboundaryCheeger_succ]
    exact coboundaryCheeger_standardSimplex_ge (by omega) hkn

/-- **Lemma 2.6(1)** (`Comb_Boundary_Cheeger_Inequality.tex`, lines 302–307): coboundary Cheeger
lower bound $h^k(\Sigma^{m - 1}) \ge m / (k + 2)$ for $1 \le k$ and $k + 1 < m$. -/
theorem coboundaryCheeger_standardSimplex_pred_ge {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k + 1 < m) :
    (m : ℝ) / (k + 2 : ℝ) ≤ coboundaryCheeger (standardSimplex (m - 1)) k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simpa using coboundaryCheeger_standardSimplex_ge hk1 (by omega : k < n)

/-- Reduced coboundary Cheeger lower bound $\widetilde{h}^k(\Sigma^{m - 1}) \ge m / (k + 2)$ for
all degrees $0 \le k < m - 1$. -/
theorem reducedCoboundaryCheeger_standardSimplex_pred_ge {m k : ℕ} (hkm : k + 1 < m) :
    (m : ℝ) / (k + 2 : ℝ) ≤ reducedCoboundaryCheeger (standardSimplex (m - 1)) k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simpa using reducedCoboundaryCheeger_standardSimplex_ge (by omega : k < n)

end CoboundarySimplexBounds

/-! ### 3. Boundary Cheeger bounds on `standardSimplex` -/

section BoundarySimplexBounds

/-- On the standard $n$-simplex $\Sigma^n$, the reduced $0$-th boundary Cheeger number equals $1$.
-/
theorem reducedBoundaryCheeger_standardSimplex_zero_eq_one (n : ℕ) :
    reducedBoundaryCheeger (standardSimplex n) 0 = 1 := by
  let K := standardSimplex n
  let v₀ : K.RealizationCell 0 := mkSimplexCell {0} (Finset.card_singleton 0)
  have hv₀_val : v₀.1.1 = {0} := rfl
  have hcone0 : ∀ ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 0,
      TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 (coneChain n 0 0 ϕ) =
        ϕ + (augmentationMap K (ZMod 2) ϕ) • Finsupp.single v₀ 1 := fun ϕ ↦ by
    induction ϕ using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, add_smul, hx, hy]; abel
    | single v a =>
      rcases zmod2_eq_zero_or_one a with rfl | rfl
      · simp
      · rw [augmentationMap_single, one_smul]
        by_cases hv : (0 : Fin (n + 1)) ∈ v.1.1
        · have hv_eq : v = v₀ := by
            refine RealizationCell.ext ?_
            obtain ⟨u, hu⟩ := Finset.card_eq_one.mp v.2
            have hu0 : u = 0 := (Finset.mem_singleton.mp (hu ▸ hv)).symm
            rw [hu, hu0, hv₀_val]
          subst hv_eq
          have hc0 : coneChain n 0 0 (Finsupp.single v₀ 1) = 0 := by
            simp only [coneChain, Finsupp.linearCombination_single, one_smul, hv,
              not_true_eq_false, ↓reduceDIte]
          rw [hc0, map_zero]
          ext w; simp [zmod2_add_self]
        · let e := mkSimplexCell (insert 0 v.1.1) (by rw [Finset.card_insert_of_notMem hv, v.2])
          have hc1 : coneChain n 0 0 (Finsupp.single v 1) = Finsupp.single e 1 := by
            simp only [coneChain, Finsupp.linearCombination_single, one_smul, hv,
              not_false_eq_true, ↓reduceDIte, e]
          have hbd : TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 (Finsupp.single e 1) =
              Finsupp.single (e.face 0) 1 + Finsupp.single (e.face 1) 1 := by
            rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two]
            have hneg : (-1 : ZMod 2) = 1 := by decide
            simp [hneg]
          rw [hc1, hbd]
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp v.2
          have h0u : (0 : Fin (n + 1)) ≠ u := fun h ↦ hv (hu ▸ Finset.mem_singleton.mpr h)
          have heval : e.1.1 = {0, u} := by change insert 0 v.1.1 = {0, u}; rw [hu]
          have hface_zero : ∀ j : Fin 2, e.vertexEmbedding j = 0 → e.face j = v := fun j hj ↦ by
            refine RealizationCell.ext ?_
            rw [e.face_val j, hj, heval, Finset.erase_insert (Finset.notMem_singleton.mpr h0u), hu]
          have hface_u : ∀ j : Fin 2, e.vertexEmbedding j = u → e.face j = v₀ := fun j hj ↦ by
            refine RealizationCell.ext ?_
            rw [e.face_val j, hj, heval, Finset.erase_insert_of_ne h0u, Finset.erase_singleton]
            rfl
          have hmem0 : e.vertexEmbedding 0 ∈ ({0, u} : Finset (Fin (n + 1))) :=
            heval ▸ e.image_vertexEmbedding ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 0)
          have hmem1 : e.vertexEmbedding 1 ∈ ({0, u} : Finset (Fin (n + 1))) :=
            heval ▸ e.image_vertexEmbedding ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 1)
          have hne01 : e.vertexEmbedding 0 ≠ e.vertexEmbedding 1 := fun h ↦
            (by decide : (0 : Fin 2) ≠ 1) (e.vertexEmbedding.injective h)
          rcases Finset.mem_insert.mp hmem0 with h0 | h0 <;>
            rcases Finset.mem_insert.mp hmem1 with h1 | h1
          · exact (hne01 (h0.trans h1.symm)).elim
          · rw [hface_zero 0 h0, hface_u 1 (Finset.mem_singleton.mp h1)]
          · rw [hface_u 0 (Finset.mem_singleton.mp h0), hface_zero 1 h1]
            exact add_comm _ _
          · exact (hne01 ((Finset.mem_singleton.mp h0).trans
              (Finset.mem_singleton.mp h1).symm)).elim
  rw [reducedBoundaryCheeger_zero]
  have hset : ((fun ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 0 ↦
      ((if augmentationMap K (ZMod 2) ϕ = 0 then (0 : ℕ) else 1 : ℕ) : ℝ) /
        (chainCosetDist K 0 ϕ : ℝ)) ''
      {ϕ | ϕ ∉ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0)}) = {1} := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun hr ↦ ?_⟩
    · rintro ⟨ϕ, hϕ, rfl⟩
      have haug_ne : augmentationMap K (ZMod 2) ϕ ≠ 0 := fun h0 ↦ hϕ <| by
        refine ⟨coneChain n 0 0 ϕ, ?_⟩
        rw [hcone0 ϕ, h0, zero_smul, add_zero]
      have haug1 : augmentationMap K (ZMod 2) ϕ = 1 := (zmod2_ne_zero_iff _).mp haug_ne
      have hcos_le : chainCosetDist K 0 ϕ ≤ 1 := by
        have hle := chainCosetDist_le_add_of_mem ϕ ⟨coneChain n 0 0 ϕ, rfl⟩
        have hsum_single : ϕ +
            TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 (coneChain n 0 0 ϕ) =
            Finsupp.single v₀ 1 := by
          rw [hcone0 ϕ, haug1, one_smul]
          ext w; simp only [Finsupp.add_apply]; exact zmod2_self_add_add _ _
        rw [hsum_single, chainHammingNorm_single_one] at hle
        exact hle
      have hcos_pos : 1 ≤ chainCosetDist K 0 ϕ := (chainCosetDist_pos_iff K 0 ϕ).mpr hϕ
      have hcos1 : chainCosetDist K 0 ϕ = 1 := le_antisymm hcos_le hcos_pos
      simp [haug_ne, hcos1]
    · subst hr
      have hv₀_not : Finsupp.single v₀ (1 : ZMod 2) ∉
          LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0) := fun hmem ↦ by
        have hker :=
          LinearMap.mem_ker.mp (range_boundary_zero_le_ker_augmentationMap K (ZMod 2) hmem)
        rw [augmentationMap_single] at hker
        exact one_ne_zero hker
      refine ⟨Finsupp.single v₀ 1, hv₀_not, ?_⟩
      have hcos_le : chainCosetDist K 0 (Finsupp.single v₀ 1) ≤ 1 := by
        simpa [chainHammingNorm_single_one] using chainCosetDist_le_self K 0 (Finsupp.single v₀ 1)
      have hcos1 : chainCosetDist K 0 (Finsupp.single v₀ 1) = 1 :=
        le_antisymm hcos_le ((chainCosetDist_pos_iff K 0 _).mpr hv₀_not)
      simp [augmentationMap_single, hcos1]
  rw [hset, csInf_singleton]

/-- Boundary Cheeger lower bound on the standard $n$-simplex $\Sigma^n$: for every $1 \le k \le n$,
$h_k(\Sigma^n) \ge (n + 1) / (n + 1 - k)$. -/
theorem boundaryCheeger_standardSimplex_ge {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((n + 1 : ℝ) / (n + 1 - k : ℝ)) ≤ boundaryCheeger (standardSimplex n) k := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_eq_add_one]
  have hne : LinearMap.range
      (TauCeti.OrderedSimplicialChain.boundary (K := standardSimplex n) (ZMod 2) (q + 1)) ≠ ⊤ := by
    obtain ⟨s, -, hscard⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (n + 1))))
        (n := q + 2) (by rw [Finset.card_fin]; omega)
    let σ : (standardSimplex n).RealizationCell (q + 1) := mkSimplexCell s hscard
    intro htop
    have hmem : Finsupp.single σ (1 : ZMod 2) ∈
        LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) (q + 1)) := by
      rw [htop]; exact Submodule.mem_top
    have hker : TauCeti.OrderedSimplicialChain.boundary (ZMod 2) q (Finsupp.single σ 1) = 0 :=
      LinearMap.mem_ker.mp
        ((standardSimplex n).boundary_le_ker_orderedOutBoundary (ZMod 2) (q + 1) hmem)
    have hval := congrArg (fun c ↦ c (σ.face 0)) hker
    rw [TauCeti.OrderedSimplicialChain.boundary_single, Finsupp.finsetSum_apply,
      Finsupp.zero_apply, Finset.sum_eq_single 0] at hval
    · simp at hval
    · intro j _ hj0
      have hne_face : σ.face j ≠ σ.face 0 := fun h ↦ hj0 (σ.face_injective h)
      simp [hne_face]
    · simp
  refine le_boundaryCheeger hne fun c hc ↦ ?_
  have hcos_le : ∀ v : Fin (n + 1),
      chainCosetDist (standardSimplex n) (q + 1) c ≤
        chainHammingNorm
          (coneChain n q v (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) q c)) := fun v ↦ by
    have hhom := boundary_coneChain_add_coneChain_boundary n q v c
    have heq : c + TauCeti.OrderedSimplicialChain.boundary (ZMod 2) (q + 1)
          (coneChain n (q + 1) v c) =
        coneChain n q v (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) q c) :=
      Finsupp.ext fun σ ↦ zmod2_add_eq_of_add_eq _ _ _ (congrArg (fun x ↦ x σ) hhom)
    rw [← heq]
    exact chainCosetDist_le_add_of_mem c ⟨coneChain n (q + 1) v c, rfl⟩
  have hsum_le : (n + 1) * chainCosetDist (standardSimplex n) (q + 1) c ≤
      (n + 1 - (q + 1)) *
        chainHammingNorm (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) q c) := by
    calc (n + 1) * chainCosetDist (standardSimplex n) (q + 1) c
        = ∑ _ : Fin (n + 1), chainCosetDist (standardSimplex n) (q + 1) c := by simp
      _ ≤ ∑ v : Fin (n + 1), chainHammingNorm
            (coneChain n q v (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) q c)) :=
          Finset.sum_le_sum fun v _ ↦ hcos_le v
      _ = (n + 1 - (q + 1)) *
            chainHammingNorm (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) q c) :=
          sum_chainHammingNorm_coneChain n q _
  have hpos_cos : 0 < chainCosetDist (standardSimplex n) (q + 1) c :=
    (chainCosetDist_pos_iff (standardSimplex n) (q + 1) c).mpr hc
  have hout : prevChainHammingNorm ((standardSimplex n).orderedOutBoundary (ZMod 2) (q + 1) c) =
      chainHammingNorm (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) q c) := rfl
  rw [hout]
  have hsub_cast : (n + 1 : ℝ) - ((q + 1 : ℕ) : ℝ) = ((n + 1 - (q + 1) : ℕ) : ℝ) := by
    have hle : q + 1 ≤ n + 1 := by omega
    rw [← Nat.cast_add_one (n := n), Nat.cast_sub hle]
  have hden_pos : 0 < (n + 1 : ℝ) - ((q + 1 : ℕ) : ℝ) := by
    have hkn_real : ((q + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    linarith
  have hreal : ((n + 1 : ℝ) * (chainCosetDist (standardSimplex n) (q + 1) c : ℝ)) ≤
      ((n + 1 : ℝ) - ((q + 1 : ℕ) : ℝ)) *
        (chainHammingNorm (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) q c) : ℝ) := by
    rw [hsub_cast]
    exact_mod_cast hsum_le
  rw [div_le_div_iff₀ hden_pos (Nat.cast_pos.mpr hpos_cos)]
  linarith

/-- Reduced boundary Cheeger lower bound on the standard $n$-simplex $\Sigma^n$ for all degrees
$0 \le k \le n$: $\widetilde{h}_k(\Sigma^n) \ge (n + 1) / (n + 1 - k)$. -/
theorem reducedBoundaryCheeger_standardSimplex_ge {n k : ℕ} (hkn : k ≤ n) :
    ((n + 1 : ℝ) / (n + 1 - k : ℝ)) ≤ reducedBoundaryCheeger (standardSimplex n) k := by
  rcases k with _ | q
  · rw [reducedBoundaryCheeger_standardSimplex_zero_eq_one, Nat.cast_zero, sub_zero,
      div_self (by positivity)]
  · rw [reducedBoundaryCheeger_succ]
    exact boundaryCheeger_standardSimplex_ge (by omega) hkn

/-- **Lemma 2.6(2)** (`Comb_Boundary_Cheeger_Inequality.tex`, lines 302–307): boundary Cheeger
lower bound $h_k(\Sigma^{m - 1}) \ge m / (m - k)$ for $1 \le k < m$. -/
theorem boundaryCheeger_standardSimplex_pred_ge {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    (m : ℝ) / ((m - k : ℕ) : ℝ) ≤ boundaryCheeger (standardSimplex (m - 1)) k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hle : k ≤ n + 1 := by omega
  simpa [Nat.cast_sub hle] using boundaryCheeger_standardSimplex_ge hk1 (by omega : k ≤ n)

/-- Reduced boundary Cheeger lower bound $\widetilde{h}_k(\Sigma^{m - 1}) \ge m / (m - k)$ for all
degrees $0 \le k < m$. -/
theorem reducedBoundaryCheeger_standardSimplex_pred_ge {m k : ℕ} (hkm : k < m) :
    (m : ℝ) / ((m - k : ℕ) : ℝ) ≤ reducedBoundaryCheeger (standardSimplex (m - 1)) k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hle : k ≤ n + 1 := by omega
  simpa [Nat.cast_sub hle] using reducedBoundaryCheeger_standardSimplex_ge (by omega : k ≤ n)

end BoundarySimplexBounds

/-! ### 4. Unreduced degree-$0$ counterexamples on `standardSimplex` -/

section DegreeZeroCounterexamples

/-- Under the unreduced definition, the $0$-th coboundary Cheeger number of `standardSimplex n`
vanishes for every $n$, witnessed by the nonzero constant $0$-cochain. -/
theorem coboundaryCheeger_standardSimplex_zero_eq_zero (n : ℕ) :
    coboundaryCheeger (standardSimplex n) 0 = 0 := by
  let K := standardSimplex n
  let ϕ : SimplicialCochain K (ZMod 2) 0 := constantCochainMap K (ZMod 2) 1
  have hnot : ϕ ∉ LinearMap.range (inCoboundaryMap K (ZMod 2) 0) := by
    rw [inCoboundaryMap_zero, LinearMap.range_zero, Submodule.mem_bot]
    intro h0
    have hval := congrFun h0 (RealizationCell.vertex K 0)
    simp [ϕ] at hval
  have hδ0 : coboundaryMap K (ZMod 2) 0 ϕ = 0 := by
    ext e
    rw [coboundaryMap_zmod2_apply, Fin.sum_univ_two, Pi.zero_apply]
    simp [ϕ, zmod2_add_self]
  have hle := coboundaryCheeger_le_quotient hnot
  rw [hδ0, cochainHammingNorm_zero, Nat.cast_zero, zero_div] at hle
  exact le_antisymm hle (coboundaryCheeger_nonneg K 0)

/-- Under the unreduced definition, the $0$-th boundary Cheeger number of `standardSimplex n`
vanishes for every $n$, witnessed by a single $0$-cell chain. -/
theorem boundaryCheeger_standardSimplex_zero_eq_zero (n : ℕ) :
    boundaryCheeger (standardSimplex n) 0 = 0 := by
  let K := standardSimplex n
  let c : TauCeti.OrderedSimplicialChain K (ZMod 2) 0 :=
    Finsupp.single (RealizationCell.vertex K 0) 1
  have hnot : c ∉ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0) :=
    fun hmem ↦ by
      have hker :=
        LinearMap.mem_ker.mp (range_boundary_zero_le_ker_augmentationMap K (ZMod 2) hmem)
      rw [augmentationMap_single] at hker
      exact one_ne_zero hker
  have hle := boundaryCheeger_le_quotient hnot
  rw [K.orderedOutBoundary_zero, LinearMap.zero_apply, prevChainHammingNorm_zero, Nat.cast_zero,
    zero_div] at hle
  exact le_antisymm hle (boundaryCheeger_nonneg K 0)

/-- Counterexample on $\Sigma^1$ (`standardSimplex 1`, $m = 2$, $k = 0$): the unreduced $0$-th
coboundary Cheeger number fails the bound $m / (k + 2) = 2 / 2 = 1$. -/
theorem not_coboundaryCheeger_standardSimplex_one_zero_ge :
    ¬ ((2 : ℝ) / (0 + 2 : ℝ) ≤ coboundaryCheeger (standardSimplex 1) 0) := by
  rw [coboundaryCheeger_standardSimplex_zero_eq_zero]
  norm_num

/-- Counterexample on $\Sigma^1$ (`standardSimplex 1`, $m = 2$, $k = 0$): the unreduced $0$-th
boundary Cheeger number fails the bound $m / (m - k) = 2 / 2 = 1$. -/
theorem not_boundaryCheeger_standardSimplex_one_zero_ge :
    ¬ ((2 : ℝ) / (2 - 0 : ℝ) ≤ boundaryCheeger (standardSimplex 1) 0) := by
  rw [boundaryCheeger_standardSimplex_zero_eq_zero]
  norm_num

end DegreeZeroCounterexamples

end Papers.arxiv_1209_5091
