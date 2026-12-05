module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava, Artur Sahakian, "On the
   convergence of multiple Fourier series of functions of bounded partial generalized
   variation", arXiv:1210.4440v1, https://arxiv.org/abs/1210.4440v1. Original paper copyright (c)
   2012 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_1210_4440.Defs

/-!
# Mean Harmonic Weight Sequence $\mu_m$ and Slice Rearrangement on $T^d$

This module defines the mean harmonic weight sequence $\mu_m = m / \sum_{s=1}^m \lambda_s^{-1}$
associated with a proper weight sequence $\Lambda = \{\lambda_n\}_{n=1}^\infty$ and establishes
its monotonicity properties together with the rearrangement and Abel summation inequality on 1D
slices of $T^d$ for U. Goginava and A. Sahakian, *"On the convergence of multiple Fourier series
of functions of bounded partial generalized variation"* (`arXiv:1210.4440v1`).
-/

public section
noncomputable section

namespace Papers.arxiv_1210_4440

open Set Filter Topology BigOperators Finset LambdaVariation
open scoped ENNReal

/-! ## Mean Harmonic Weight Sequence $\mu_m$ -/

/-- The mean harmonic weight $\mu_m := m / \sum_{s=1}^m \lambda_s^{-1}$ associated with a weight
sequence $\Lambda = \{\lambda_n\}_{n=1}^\infty$. -/
def meanHarmonicWeight (Λ : ℕ → ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) / ∑ s ∈ Finset.Icc 1 m, 1 / Λ s

theorem meanHarmonicWeight_def (Λ : ℕ → ℝ) (m : ℕ) :
    meanHarmonicWeight Λ m = (m : ℝ) / ∑ s ∈ Finset.Icc 1 m, 1 / Λ s := by
  rfl

@[simp]
theorem meanHarmonicWeight_zero (Λ : ℕ → ℝ) : meanHarmonicWeight Λ 0 = 0 := by
  simp [meanHarmonicWeight]

@[simp]
theorem meanHarmonicWeight_one (Λ : ℕ → ℝ) : meanHarmonicWeight Λ 1 = Λ 1 := by
  simp [meanHarmonicWeight]

theorem inv_sum_pos {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ) {m : ℕ} (hm : 1 ≤ m) :
    0 < ∑ s ∈ Finset.Icc 1 m, 1 / Λ s := by
  have h1 : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
  refine lt_of_lt_of_le (one_div_pos.mpr (hΛ.pos le_rfl)) ?_
  exact Finset.single_le_sum
    (fun s hs ↦ one_div_nonneg.mpr (hΛ.pos (Finset.mem_Icc.mp hs).1).le) h1

theorem meanHarmonicWeight_pos {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ) {m : ℕ} (hm : 1 ≤ m) :
    0 < meanHarmonicWeight Λ m :=
  div_pos (by positivity) (inv_sum_pos hΛ hm)

theorem meanHarmonicWeight_le {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ) {m : ℕ} (hm : 1 ≤ m) :
    meanHarmonicWeight Λ m ≤ Λ m := by
  have hsum_pos := inv_sum_pos hΛ hm
  have hΛm_pos := hΛ.pos hm
  have hmono : MonotoneOn Λ (Set.Ici 1) := (isProperLambdaSeq_iff Λ).mp hΛ |>.2.1
  have hterm : (m : ℝ) / Λ m ≤ ∑ s ∈ Finset.Icc 1 m, 1 / Λ s := by
    have hconst : (m : ℝ) / Λ m = ∑ _s ∈ Finset.Icc 1 m, 1 / Λ m := by
      simp [div_eq_mul_inv]
    rw [hconst]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hsm : s ≤ m := (Finset.mem_Icc.mp hs).2
    exact one_div_le_one_div_of_le (hΛ.pos hs1)
      (hmono (Set.mem_Ici.mpr hs1) (Set.mem_Ici.mpr hm) hsm)
  rw [meanHarmonicWeight_def, div_le_iff₀ hsum_pos]
  rw [div_le_iff₀ hΛm_pos] at hterm
  linarith

theorem meanHarmonicWeight_div_antitone {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ) :
    AntitoneOn (fun m : ℕ ↦ meanHarmonicWeight Λ m / (m : ℝ)) (Set.Ici 1) := by
  have hstep : ∀ k : ℕ,
      meanHarmonicWeight Λ (k + 2) / ((k + 2 : ℕ) : ℝ) ≤
        meanHarmonicWeight Λ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
    intro k
    have hm_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hS_pos := inv_sum_pos hΛ (by omega : 1 ≤ k + 1)
    rw [meanHarmonicWeight_def, meanHarmonicWeight_def,
      div_div, div_mul_cancel_right₀ hm1_pos.ne',
      div_div, div_mul_cancel_right₀ hm_pos.ne']
    exact inv_anti₀ hS_pos
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (Nat.le_succ (k + 1)))
        (fun s hs _ ↦ one_div_nonneg.mpr (hΛ.pos (Finset.mem_Icc.mp hs).1).le))
  intro m hm n hn hmn
  have hm_pos : 1 ≤ m := Set.mem_Ici.mp hm
  have hn_pos : 1 ≤ n := Set.mem_Ici.mp hn
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact antitone_nat_of_succ_le
    (f := fun r : ℕ ↦ meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ))
    hstep (by omega : a ≤ b)

/-! ## Step A: Rearrangement and Abel Summation on 1D Slices -/

theorem isTorusIntervalFamily_comp_equiv {m n : ℕ} (e : Fin n ≃ Fin m)
    {a b : Fin m → ℝ} (hab : IsTorusIntervalFamily m a b) :
    IsTorusIntervalFamily n (a ∘ e) (b ∘ e) := by
  change LambdaVariation.IsTorusIntervalFamily n (a ∘ e) (b ∘ e)
  change LambdaVariation.IsTorusIntervalFamily m a b at hab
  rw [LambdaVariation.isTorusIntervalFamily_iff] at hab ⊢
  exact ⟨fun k ↦ hab.1 (e k), fun i j hij ↦ hab.2 (e.injective.ne hij)⟩

private theorem singleton_variation_perm_sum_le {d : ℕ} {Λ : ℕ → ℝ}
    (f : (Fin d → ℝ) → ℝ) (k : Fin d) {y : Fin d → ℝ} (hy : y ∈ torusCube d)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : indexSetVariation (fun _ ↦ Λ) {k} f ≤ ENNReal.ofReal M)
    {m : ℕ} {a b : Fin m → ℝ} (hab : IsTorusIntervalFamily m a b)
    (σ : Equiv.Perm (Fin m)) :
    ∑ r : Fin m,
      |mixedDiff f {k} (fun _ ↦ a (σ r)) (fun _ ↦ b (σ r)) y| / |Λ (r.val + 1)| ≤ M := by
  let mVec : Fin d → ℕ := fun j ↦ if j = k then m else 0
  let aVec : ∀ j : Fin d, Fin (mVec j) → ℝ := fun j s ↦
    if h : j = k then a (σ (Fin.cast (by simp [mVec, h]) s)) else 0
  let bVec : ∀ j : Fin d, Fin (mVec j) → ℝ := fun j s ↦
    if h : j = k then b (σ (Fin.cast (by simp [mVec, h]) s)) else 0
  have habVec : ∀ j : Fin d, IsTorusIntervalFamily (mVec j) (aVec j) (bVec j) := by
    intro j
    by_cases hjk : j = k
    · subst hjk
      have hfam : LambdaVariation.IsTorusIntervalFamily m (a ∘ σ) (b ∘ σ) :=
        isTorusIntervalFamily_comp_equiv σ hab
      rw [LambdaVariation.isTorusIntervalFamily_iff] at hfam
      change LambdaVariation.IsTorusIntervalFamily (mVec j) (aVec j) (bVec j)
      rw [LambdaVariation.isTorusIntervalFamily_iff]
      refine ⟨fun s ↦ ?_, fun i₁ i₂ hi ↦ ?_⟩
      · simp only [aVec, bVec, ↓reduceDIte]
        exact hfam.1 _
      · simp only [aVec, bVec, ↓reduceDIte]
        refine hfam.2 (fun h ↦ hi (Fin.ext ?_))
        simpa using congrArg Fin.val h
    · have hm0 : mVec j = 0 := by simp [mVec, hjk]
      change LambdaVariation.IsTorusIntervalFamily (mVec j) (aVec j) (bVec j)
      rw [LambdaVariation.isTorusIntervalFamily_iff]
      refine ⟨fun s ↦ Fin.elim0 (Fin.cast hm0 s), fun i ↦ Fin.elim0 (Fin.cast hm0 i)⟩
  let emb : Fin m → (Fin d → ℕ) := fun r j ↦ if j = k then r.val else 0
  have hemb_inj : Function.Injective emb := fun r₁ r₂ h ↦ by
    ext; simpa [emb] using congrFun h k
  have hbox : boxIndexFinset ({k} : Finset (Fin d)) mVec = Finset.univ.image emb := by
    ext g
    simp only [mem_boxIndexFinset_iff, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      have hlt : g k < m := by simpa [mVec] using h1 k rfl
      refine ⟨⟨g k, hlt⟩, ?_⟩
      ext j
      by_cases hjk : j = k
      · subst hjk; simp [emb]
      · simp [emb, hjk, h2 j hjk]
    · rintro ⟨r, rfl⟩
      exact ⟨fun j hj ↦ by subst hj; simp [emb, mVec, r.isLt],
        fun j hj ↦ by simp [emb, hj]⟩
  have hterm_eq : ∀ r : Fin m,
      ENNReal.ofReal
        (|mixedDiff f {k} (fun _ ↦ a (σ r)) (fun _ ↦ b (σ r)) y| / |Λ (r.val + 1)|) =
      ENNReal.ofReal
        (|mixedDiff f {k} (selectEndpoint aVec (emb r)) (selectEndpoint bVec (emb r)) y| /
          ∏ j ∈ ({k} : Finset (Fin d)), |Λ (emb r j + 1)|) := by
    intro r
    rw [Finset.prod_singleton]
    have hlt : emb r k < mVec k := by simp [emb, mVec, r.isLt]
    have ha_eq : selectEndpoint aVec (emb r) k = a (σ r) := by
      change LambdaVariation.selectEndpoint aVec (emb r) k = a (σ r)
      rw [LambdaVariation.selectEndpoint_apply_of_lt aVec (emb r) hlt]
      simp [aVec, emb]
    have hb_eq : selectEndpoint bVec (emb r) k = b (σ r) := by
      change LambdaVariation.selectEndpoint bVec (emb r) k = b (σ r)
      rw [LambdaVariation.selectEndpoint_apply_of_lt bVec (emb r) hlt]
      simp [bVec, emb]
    simp only [mixedDiff_singleton, ha_eq, hb_eq, emb, ↓reduceIte]
  have hsum_enn :
      ENNReal.ofReal
        (∑ r : Fin m,
          |mixedDiff f {k} (fun _ ↦ a (σ r)) (fun _ ↦ b (σ r)) y| / |Λ (r.val + 1)|) ≤
      ENNReal.ofReal M := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    calc
      ∑ r : Fin m, ENNReal.ofReal
          (|mixedDiff f {k} (fun _ ↦ a (σ r)) (fun _ ↦ b (σ r)) y| / |Λ (r.val + 1)|)
        = ∑ g ∈ Finset.univ.image emb,
            ENNReal.ofReal
              (|mixedDiff f {k} (selectEndpoint aVec g) (selectEndpoint bVec g) y| /
                ∏ j ∈ ({k} : Finset (Fin d)), |Λ (g j + 1)|) := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
          exact Finset.sum_congr rfl fun r _ ↦ hterm_eq r
      _ = LambdaVariation.variationFiniteSum (fun _ ↦ Λ) {k} f mVec aVec bVec y := by
          rw [LambdaVariation.variationFiniteSum_def, ← hbox]
      _ ≤ indexSetVariation (fun _ ↦ Λ) {k} f :=
          variationFiniteSum_le_indexSetVariation _ {k} f habVec hy
      _ ≤ ENNReal.ofReal M := hM
  exact (ENNReal.ofReal_le_ofReal_iff hM_nn).mp hsum_enn

private theorem antitone_comp_perm_eq {m : ℕ} {f : Fin m → ℝ}
    (hf : Antitone f) (π : Equiv.Perm (Fin m)) (hfπ : Antitone (f ∘ π)) (r : Fin m) :
    f (π r) = f r := by
  have hle : ∀ r : Fin m, f (π r) ≤ f r := by
    intro r
    let A : Finset (Fin m) := Finset.univ.filter (fun i ↦ i ≤ r)
    have hcard : A.card ≤ (A.image π).card := by
      rw [Finset.card_image_of_injective A π.injective]
    have hnot : ¬ (∀ i ∈ A, π i < r) := by
      intro hlt
      have hsub : A.image π ⊆ Finset.univ.filter (fun j ↦ j < r) := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt i hi⟩
      have hc1 : A.card = r.val + 1 := by
        dsimp [A]
        have hbij : Finset.univ.filter (fun i : Fin m ↦ i ≤ r) =
            (Finset.range (r.val + 1)).attach.map
              ⟨fun x ↦ ⟨x.1, by have := Finset.mem_range.mp x.2; have := r.isLt; omega⟩,
               fun x y h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hir; exact ⟨i.val, Nat.lt_succ_of_le hir, Fin.ext rfl⟩
          · rintro ⟨v, hvr, rfl⟩; exact Nat.lt_succ_iff.mp hvr
        rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
      have hc2 : (Finset.univ.filter (fun j : Fin m ↦ j < r)).card = r.val := by
        have hbij : Finset.univ.filter (fun j : Fin m ↦ j < r) =
            (Finset.range r.val).attach.map
              ⟨fun x ↦ ⟨x.1, by have := Finset.mem_range.mp x.2; have := r.isLt; omega⟩,
               fun x y h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hjr; exact ⟨j.val, hjr, Fin.ext rfl⟩
          · rintro ⟨v, hjr, rfl⟩; exact hjr
        rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
      have hle_card : A.card ≤ (Finset.univ.filter (fun j : Fin m ↦ j < r)).card :=
        hcard.trans (Finset.card_le_card hsub)
      omega
    push Not at hnot
    rcases hnot with ⟨i, hi, hri⟩
    have hir : i ≤ r := (Finset.mem_filter.mp hi).2
    have h1 : f (π r) ≤ f (π i) := hfπ hir
    have h2 : f (π i) ≤ f r := hf hri
    exact h1.trans h2
  have hsum : ∑ i : Fin m, (f i - f (π i)) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp π f, sub_self]
  by_contra hne
  have hlt : f (π r) < f r := lt_of_le_of_ne (hle r) hne
  have hpos : 0 < ∑ i : Fin m, (f i - f (π i)) :=
    Finset.sum_pos' (fun i _ ↦ sub_nonneg.mpr (hle i)) ⟨r, Finset.mem_univ r, sub_pos.mpr hlt⟩
  linarith

theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    (g : ι → ℕ → ℝ) (a : ι → ℝ) (hg : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 (a i))) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, g i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hg x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

theorem exists_perm_antitone_rearrangement {m : ℕ} (u : Fin m → ℝ) :
    ∃ σ : Equiv.Perm (Fin m),
      Antitone (fun r : Fin m ↦ u (σ r)) ∧
      ∀ (w : Fin m → ℝ), Antitone w → (∀ r, 0 ≤ w r) →
        ∑ r : Fin m, u r * w r ≤ ∑ r : Fin m, u (σ r) * w r := by
  by_cases hm : m = 0
  · subst hm
    exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i, fun _ _ _ ↦ le_rfl⟩
  have h_ne : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
  let S : Finset (Equiv.Perm (Fin m)) := Finset.univ
  have hS : S.Nonempty := Finset.univ_nonempty
  have h_exists_opt : ∀ (w : Fin m → ℝ),
      ∃ σ : Equiv.Perm (Fin m),
        (∀ τ : Equiv.Perm (Fin m), ∑ r : Fin m, u (τ r) * w r ≤ ∑ r : Fin m, u (σ r) * w r) ∧
        (StrictAnti w → Antitone (fun r : Fin m ↦ u (σ r))) := by
    intro w
    obtain ⟨σ, _, hσ⟩ := Finset.exists_max_image S (fun τ ↦ ∑ r : Fin m, u (τ r) * w r) hS
    refine ⟨σ, fun τ ↦ hσ τ (Finset.mem_univ τ), fun hw_strict i j hij ↦ ?_⟩
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hle := hσ (σ * Equiv.swap i j) (Finset.mem_univ _)
      have hswap :
          ∑ r : Fin m, u ((σ * Equiv.swap i j) r) * w r - ∑ r : Fin m, u (σ r) * w r =
            (u (σ i) - u (σ j)) * (w j - w i) := by
        have hij_ne : i ≠ j := Fin.ne_of_lt hlt
        rw [← Finset.sum_sub_distrib]
        have hsplit :
            ∑ r : Fin m, (u (σ (Equiv.swap i j r)) * w r - u (σ r) * w r) =
              (u (σ j) * w i - u (σ i) * w i) + (u (σ i) * w j - u (σ j) * w j) := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
            ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩)]
          have hrest :
              ∑ r ∈ (Finset.univ.erase i).erase j,
                (u (σ (Equiv.swap i j r)) * w r - u (σ r) * w r) = 0 :=
            Finset.sum_eq_zero fun r hr ↦ by
              have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
              have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
              simp [Equiv.swap_apply_of_ne_of_ne hri hrj]
          rw [hrest, zero_add]
          simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
          ring
        change ∑ r : Fin m, (u (σ (Equiv.swap i j r)) * w r - u (σ r) * w r) =
          (u (σ i) - u (σ j)) * (w j - w i)
        rw [hsplit]
        ring
      have hprod_le : (u (σ i) - u (σ j)) * (w j - w i) ≤ 0 := by linarith
      have hw_neg : w j - w i < 0 := sub_neg.mpr (hw_strict hlt)
      by_contra hnot; push Not at hnot
      have hu_pos : 0 < u (σ j) - u (σ i) := sub_pos.mpr hnot
      have hneg : (u (σ j) - u (σ i)) * (w j - w i) < 0 := mul_neg_of_pos_of_neg hu_pos hw_neg
      linarith
  let w₀ : Fin m → ℝ := fun r ↦ (m : ℝ) - (r.val : ℝ)
  have hw₀_strict : StrictAnti w₀ := fun i j hij ↦ by
    dsimp [w₀]
    have : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    linarith
  obtain ⟨σ, _, hσ_anti⟩ := h_exists_opt w₀
  have hσ_anti' : Antitone (fun r : Fin m ↦ u (σ r)) := hσ_anti hw₀_strict
  refine ⟨σ, hσ_anti', fun w hw_anti _ ↦ ?_⟩
  have h_eps : ∀ q : ℕ,
      ∑ r : Fin m, u r * (w r + w₀ r / ((q + 1 : ℕ) : ℝ)) ≤
        ∑ r : Fin m, u (σ r) * (w r + w₀ r / ((q + 1 : ℕ) : ℝ)) := by
    intro q
    let wq : Fin m → ℝ := fun r ↦ w r + w₀ r / ((q + 1 : ℕ) : ℝ)
    have hwq_strict : StrictAnti wq := fun i j hij ↦
      add_lt_add_of_le_of_lt (hw_anti hij.le)
        (div_lt_div_of_pos_right (hw₀_strict hij) (by positivity))
    obtain ⟨σq, hσq_max, hσq_anti⟩ := h_exists_opt wq
    have hσq_anti' : Antitone (fun r : Fin m ↦ u (σq r)) := hσq_anti hwq_strict
    have hsum_eq : ∑ r : Fin m, u (σq r) * wq r = ∑ r : Fin m, u (σ r) * wq r := by
      have hperm_eq : ∀ r : Fin m, u (σq r) = u (σ r) := by
        let π : Equiv.Perm (Fin m) := σ.symm * σq
        have hcomp : Antitone ((fun r : Fin m ↦ u (σ r)) ∘ π) := by
          intro i j hij
          simpa [π] using hσq_anti' hij
        intro r
        have heq := antitone_comp_perm_eq hσ_anti' π hcomp r
        simpa [π] using heq
      exact Finset.sum_congr rfl fun r _ ↦ by rw [hperm_eq r]
    exact (hσq_max (Equiv.refl _)).trans_eq hsum_eq
  have htend_lhs :
      Tendsto (fun q : ℕ ↦ ∑ r : Fin m, u r * (w r + w₀ r / ((q + 1 : ℕ) : ℝ)))
        atTop (𝓝 (∑ r : Fin m, u r * w r)) := by
    refine tendsto_finset_sum_real Finset.univ
      (fun r q ↦ u r * (w r + w₀ r / ((q + 1 : ℕ) : ℝ))) (fun r ↦ u r * w r) fun r _ ↦ ?_
    have hq0 : Tendsto (fun q : ℕ ↦ w₀ r / ((q + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.add hq0)
  have htend_rhs :
      Tendsto (fun q : ℕ ↦ ∑ r : Fin m, u (σ r) * (w r + w₀ r / ((q + 1 : ℕ) : ℝ)))
        atTop (𝓝 (∑ r : Fin m, u (σ r) * w r)) := by
    refine tendsto_finset_sum_real Finset.univ
      (fun r q ↦ u (σ r) * (w r + w₀ r / ((q + 1 : ℕ) : ℝ))) (fun r ↦ u (σ r) * w r) fun r _ ↦ ?_
    have hq0 : Tendsto (fun q : ℕ ↦ w₀ r / ((q + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.add hq0)
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Filter.Eventually.of_forall h_eps)

private theorem abel_sum_antitone_le {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    {k : ℕ} {u w : ℕ → ℝ}
    (hu_nn : ∀ r ≤ k, 0 ≤ u r)
    (hu_anti : ∀ r s, r ≤ s → s ≤ k → u s ≤ u r)
    (hw_nn : ∀ r ≤ k, 0 ≤ w r)
    (hw_anti : ∀ r s, r ≤ s → s ≤ k → w s ≤ w r)
    {V : ℝ} (hV : ∀ j ≤ k, ∑ r ∈ Finset.range (j + 1), u r / Λ (r + 1) ≤ V) :
    ∑ r ∈ Finset.range (k + 1), u r * w r ≤
      V * ∑ r ∈ Finset.range (k + 1),
        (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) * w r := by
  have hV_nn : 0 ≤ V := by
    have h0 := hV 0 (Nat.zero_le k)
    have h0' : 0 ≤ ∑ r ∈ Finset.range 1, u r / Λ (r + 1) :=
      Finset.sum_nonneg fun r hr ↦
        div_nonneg (hu_nn r (by rw [Finset.mem_range] at hr; omega)) (hΛ.pos (Nat.succ_pos r)).le
    linarith
  let c : ℕ → ℝ := fun r ↦ meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)
  have hc_pos : ∀ r : ℕ, 0 < c r := fun r ↦
    div_pos (meanHarmonicWeight_pos hΛ (Nat.succ_pos r)) (by positivity)
  have hc_anti : Antitone c := fun a b hab ↦
    meanHarmonicWeight_div_antitone hΛ (Set.mem_Ici.mpr (Nat.succ_pos a))
      (Set.mem_Ici.mpr (Nat.succ_pos b)) (Nat.succ_le_succ hab)
  let S : ℕ → ℝ := fun j ↦ ∑ r ∈ Finset.range (j + 1), u r
  have hS_bound : ∀ j ≤ k, S j ≤ V * ((j + 1 : ℕ) : ℝ) * c j := by
    intro j hj
    have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hsum_inv :
        ∑ r ∈ Finset.range (j + 1), 1 / Λ (r + 1) =
          ((j + 1 : ℕ) : ℝ) / meanHarmonicWeight Λ (j + 1) := by
      have hIcc : ∑ r ∈ Finset.range (j + 1), 1 / Λ (r + 1) =
          ∑ s ∈ Finset.Icc 1 (j + 1), 1 / Λ s :=
        Finset.sum_bij (fun r _ ↦ r + 1)
          (fun r hr ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos r, by rw [Finset.mem_range] at hr; omega⟩)
          (fun _ _ _ _ h ↦ Nat.succ.inj h)
          (fun s hs ↦ ⟨s - 1, Finset.mem_range.mpr (by
            have := (Finset.mem_Icc.mp hs).1; have := (Finset.mem_Icc.mp hs).2; omega),
            by have := (Finset.mem_Icc.mp hs).1; omega⟩)
          (fun _ _ ↦ rfl)
      have hS_pos := inv_sum_pos hΛ (Nat.succ_pos j)
      rw [hIcc, meanHarmonicWeight_def]
      field_simp [hj1_pos.ne', hS_pos.ne']
    have h_id : (1 : ℝ) / c j = ∑ r ∈ Finset.range (j + 1), 1 / Λ (r + 1) := by
      dsimp [c]
      rw [hsum_inv, one_div_div]
    have hcheb :
        S j * ∑ r ∈ Finset.range (j + 1), 1 / Λ (r + 1) ≤
          ((j + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.range (j + 1), u r * (1 / Λ (r + 1)) := by
      have hanti_u : AntitoneOn u ↑(Finset.range (j + 1)) := by
        intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_range] at hx hy
        exact hu_anti x y hxy ((Nat.lt_succ_iff.mp hy).trans hj)
      have hmonoΛ : MonotoneOn Λ (Set.Ici 1) := (isProperLambdaSeq_iff Λ).mp hΛ |>.2.1
      have hanti_inv : AntitoneOn (fun r : ℕ ↦ 1 / Λ (r + 1)) ↑(Finset.range (j + 1)) := by
        intro x _ y _ hxy
        exact one_div_le_one_div_of_le (hΛ.pos (Nat.succ_pos x))
          (hmonoΛ (Set.mem_Ici.mpr (Nat.succ_pos x)) (Set.mem_Ici.mpr (Nat.succ_pos y))
            (Nat.succ_le_succ hxy))
      have hmono_var := hanti_u.monovaryOn hanti_inv
      simpa [S, Finset.card_range] using hmono_var.sum_mul_sum_le_card_mul_sum
    have h_div_cj : S j / c j ≤ V * ((j + 1 : ℕ) : ℝ) := by
      calc
        S j / c j = S j * (1 / c j) := by ring
        _ = S j * ∑ r ∈ Finset.range (j + 1), 1 / Λ (r + 1) := by rw [h_id]
        _ ≤ ((j + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.range (j + 1), u r * (1 / Λ (r + 1)) := hcheb
        _ = ((j + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.range (j + 1), u r / Λ (r + 1) := by
            congr 1; exact Finset.sum_congr rfl fun r _ ↦ by ring
        _ ≤ ((j + 1 : ℕ) : ℝ) * V := mul_le_mul_of_nonneg_left (hV j hj) hj1_pos.le
        _ = V * ((j + 1 : ℕ) : ℝ) := by ring
    exact (div_le_iff₀ (hc_pos j)).mp h_div_cj
  have habp :
      ∑ r ∈ Finset.range (k + 1), u r * w r =
        w k * S k + ∑ j ∈ Finset.range k, (w j - w (j + 1)) * S j := by
    have h := Finset.sum_range_by_parts w u (k + 1)
    simp only [Nat.add_sub_cancel, smul_eq_mul] at h
    have hcomm : ∑ r ∈ Finset.range (k + 1), u r * w r = ∑ r ∈ Finset.range (k + 1), w r * u r :=
      Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hcomm, h, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [S]
    ring
  have h_diff_nn : ∀ j ∈ Finset.range k, 0 ≤ w j - w (j + 1) := fun j hj ↦ by
    have hjk : j < k := Finset.mem_range.mp hj
    exact sub_nonneg.mpr (hw_anti j (j + 1) (Nat.le_succ j) (by omega))
  let d_seq : ℕ → ℝ := fun r ↦ match r with
    | 0 => c 0
    | j + 1 => ((j + 2 : ℕ) : ℝ) * c (j + 1) - ((j + 1 : ℕ) : ℝ) * c j
  have hd_prefix : ∀ j : ℕ, ∑ r ∈ Finset.range (j + 1), d_seq r = ((j + 1 : ℕ) : ℝ) * c j := by
    intro j
    induction j with
    | zero => simp [d_seq]
    | succ j ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [d_seq]
      ring
  have hd_le : ∀ r : ℕ, d_seq r ≤ c r := by
    intro r
    cases r with
    | zero => simp [d_seq]
    | succ j =>
      have hc_step : c (j + 1) ≤ c j := hc_anti (Nat.le_succ j)
      have h_eq : d_seq (j + 1) =
          c (j + 1) - ((j + 1 : ℕ) : ℝ) * (c j - c (j + 1)) := by
        dsimp [d_seq]; push_cast; ring
      have h_sub_nn : 0 ≤ ((j + 1 : ℕ) : ℝ) * (c j - c (j + 1)) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hc_step)
      linarith
  have habp_d :
      w k * (((k + 1 : ℕ) : ℝ) * c k) +
          ∑ j ∈ Finset.range k, (w j - w (j + 1)) * (((j + 1 : ℕ) : ℝ) * c j) =
        ∑ r ∈ Finset.range (k + 1), d_seq r * w r := by
    have h := Finset.sum_range_by_parts w d_seq (k + 1)
    simp only [Nat.add_sub_cancel, smul_eq_mul] at h
    have hcomm : ∑ r ∈ Finset.range (k + 1), d_seq r * w r =
        ∑ r ∈ Finset.range (k + 1), w r * d_seq r :=
      Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hcomm, h, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · rw [hd_prefix k]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hd_prefix j]
      ring
  calc
    ∑ r ∈ Finset.range (k + 1), u r * w r
      = w k * S k + ∑ j ∈ Finset.range k, (w j - w (j + 1)) * S j := habp
    _ ≤ w k * (V * ((k + 1 : ℕ) : ℝ) * c k) +
          ∑ j ∈ Finset.range k, (w j - w (j + 1)) * (V * ((j + 1 : ℕ) : ℝ) * c j) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (hS_bound k le_rfl) (hw_nn k le_rfl))
          (Finset.sum_le_sum fun j hj ↦ ?_)
        have hjk : j < k := Finset.mem_range.mp hj
        exact mul_le_mul_of_nonneg_left (hS_bound j hjk.le) (h_diff_nn j hj)
    _ = V * (w k * (((k + 1 : ℕ) : ℝ) * c k) +
          ∑ j ∈ Finset.range k, (w j - w (j + 1)) * (((j + 1 : ℕ) : ℝ) * c j)) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = V * ∑ r ∈ Finset.range (k + 1), d_seq r * w r := by rw [habp_d]
    _ ≤ V * ∑ r ∈ Finset.range (k + 1), c r * w r := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr ↦ ?_) hV_nn
        exact mul_le_mul_of_nonneg_right (hd_le r)
          (hw_nn r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))

theorem slice_weighted_sum_le {d : ℕ} {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    (f : (Fin d → ℝ) → ℝ) (k : Fin d) {y : Fin d → ℝ} (hy : y ∈ torusCube d)
    {V : ℝ} (hV_nn : 0 ≤ V)
    (hV : indexSetVariation (fun _ ↦ Λ) {k} f ≤ ENNReal.ofReal V)
    {m : ℕ} {a b : Fin m → ℝ} (hab : IsTorusIntervalFamily m a b)
    (w : ℕ → ℝ) (hw_anti : ∀ r s, r ≤ s → s < m → w s ≤ w r) (hw_nn : ∀ r < m, 0 ≤ w r) :
    ∑ r : Fin m, |mixedDiff f {k} (fun _ ↦ a r) (fun _ ↦ b r) y| * w r.val ≤
      V * ∑ r ∈ Finset.range m, (meanHarmonicWeight Λ (r + 1) / ((r + 1 : ℕ) : ℝ)) * w r := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  obtain ⟨k₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  let u₀ : Fin (k₀ + 1) → ℝ := fun r ↦ |mixedDiff f {k} (fun _ ↦ a r) (fun _ ↦ b r) y|
  obtain ⟨σ, hσ_anti, hσ_rearr⟩ := exists_perm_antitone_rearrangement u₀
  let u : ℕ → ℝ := fun r ↦ if h : r < k₀ + 1 then u₀ (σ ⟨r, h⟩) else 0
  let w' : Fin (k₀ + 1) → ℝ := fun r ↦ w r.val
  have hw'_anti : Antitone w' := fun i j hij ↦ hw_anti i.val j.val hij j.isLt
  have hw'_nn : ∀ r : Fin (k₀ + 1), 0 ≤ w' r := fun r ↦ hw_nn r.val r.isLt
  have hrearr : ∑ r : Fin (k₀ + 1), u₀ r * w r.val ≤ ∑ r ∈ Finset.range (k₀ + 1), u r * w r := by
    have h1 := hσ_rearr w' hw'_anti hw'_nn
    have h2 : ∑ r : Fin (k₀ + 1), u₀ (σ r) * w r.val = ∑ r ∈ Finset.range (k₀ + 1), u r * w r := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change u₀ (σ r) * w r.val =
        (if h : r.val < k₀ + 1 then u₀ (σ ⟨r.val, h⟩) else 0) * w r.val
      simp [r.isLt]
    exact h1.trans_eq h2
  have hu_nn : ∀ r ≤ k₀, 0 ≤ u r := fun r hr ↦ by
    have hlt : r < k₀ + 1 := Nat.lt_succ_of_le hr
    simp only [u, hlt, ↓reduceDIte, u₀]
    exact abs_nonneg _
  have hu_anti : ∀ r s, r ≤ s → s ≤ k₀ → u s ≤ u r := fun r s hrs hs ↦ by
    have hr_lt : r < k₀ + 1 := Nat.lt_succ_of_le (hrs.trans hs)
    have hs_lt : s < k₀ + 1 := Nat.lt_succ_of_le hs
    simp only [u, hr_lt, hs_lt, ↓reduceDIte]
    exact hσ_anti (Fin.mk_le_mk.mpr hrs)
  have hV_prefix : ∀ j ≤ k₀, ∑ r ∈ Finset.range (j + 1), u r / Λ (r + 1) ≤ V := by
    intro j hj
    have hperm_le := singleton_variation_perm_sum_le f k hy hV_nn hV hab σ
    have hsum_nonneg : ∀ r : Fin (k₀ + 1), 0 ≤ u₀ (σ r) / |Λ (r.val + 1)| := fun r ↦ by positivity
    have hpart :
        ∑ r ∈ Finset.range (j + 1), u r / Λ (r + 1) ≤
          ∑ r : Fin (k₀ + 1), u₀ (σ r) / |Λ (r.val + 1)| := by
      have h_sub :
          ∑ r ∈ Finset.range (j + 1), u r / Λ (r + 1) =
            ∑ r ∈ (Finset.univ : Finset (Fin (k₀ + 1))).filter (fun r ↦ r.val < j + 1),
              u₀ (σ r) / |Λ (r.val + 1)| := by
        refine Finset.sum_bij
          (fun r hr ↦ ⟨r, (Finset.mem_range.mp hr).trans_le (Nat.succ_le_succ hj)⟩)
          (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩)
          (fun _ _ _ _ h ↦ Fin.mk.inj h)
          (fun r hr ↦ ⟨r.val, Finset.mem_range.mpr (Finset.mem_filter.mp hr).2, Fin.ext rfl⟩)
          (fun r hr ↦ ?_)
        have hlt : r < k₀ + 1 := (Finset.mem_range.mp hr).trans_le (Nat.succ_le_succ hj)
        have hΛ_pos := hΛ.pos (Nat.succ_pos r)
        change (if h : r < k₀ + 1 then u₀ (σ ⟨r, h⟩) else 0) / Λ (r + 1) =
          u₀ (σ ⟨r, hlt⟩) / |Λ (r + 1)|
        simp [hlt, abs_of_pos hΛ_pos]
      rw [h_sub]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun r _ _ ↦ hsum_nonneg r)
    exact hpart.trans hperm_le
  have h_abel := abel_sum_antitone_le hΛ hu_nn hu_anti
    (fun r hr ↦ hw_nn r (Nat.lt_succ_of_le hr))
    (fun r s hrs hs ↦ hw_anti r s hrs (Nat.lt_succ_of_le hs)) hV_prefix
  exact hrearr.trans h_abel

end Papers.arxiv_1210_4440

end
end
