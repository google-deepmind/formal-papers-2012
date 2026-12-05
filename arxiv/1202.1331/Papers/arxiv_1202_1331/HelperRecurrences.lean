module

public import Papers.arxiv_1202_1331.Basic

/-!
# Helper Recurrence Relations for Integer Subsets with High Volume and Low Perimeter

Lean 4 (`v4.36.0-rc2`, standard Lean axioms) formalization of the auxiliary helper functions and
first recurrence relations from Section 4 of Patrick Devlin, *"Integer Subsets with High Volume and
Low Perimeter"*, `arXiv:1202.1331` (`2012-02-06`, unversioned source metadata, Public Domain;
`Integer_Subsets_with_High_Volume_and_Low_Perimeter.tex`,
lines 180–269).

## Main declarations

* **Stabilization and recurrence for $p(n; k)$ and $P(n)$**:
  `Papers.arxiv_1202_1331.boundedMinPer_eq_minPer_of_le`,
  `Papers.arxiv_1202_1331.minPer_eq_iInf_boundedMinPer`,
  `Papers.arxiv_1202_1331.minPer_eq_boundedMinPer_self`,
  `Papers.arxiv_1202_1331.boundedMinPer_zero_left`,
  `Papers.arxiv_1202_1331.boundedMinPer_eq_top_of_neg`,
  `Papers.arxiv_1202_1331.boundedMinPer_eq_top_of_nonpos_of_pos`,
  `Papers.arxiv_1202_1331.boundedMinPer_rec`, and
  `Papers.arxiv_1202_1331.minPer_eq_min_boundedMinPer`.
* **Stabilization and reduction for $q(n; k)$ and $Q(n)$**:
  `Papers.arxiv_1202_1331.boundedMinComplPer_eq_minComplPer_of_le`,
  `Papers.arxiv_1202_1331.minComplPer_eq_boundedMinComplPer_self`,
  `Papers.arxiv_1202_1331.boundedMinComplPer_eq_iInf_max`, and
  `Papers.arxiv_1202_1331.minComplPer_eq_iInf_max`.
* **Boundary conditions, discrepancy witness, and recurrence for $\sigma(n; k)$**:
  `Papers.arxiv_1202_1331.boundedMinComplPerMax_zero_zero`,
  `Papers.arxiv_1202_1331.boundedMinComplPerMax_zero_zero_ne_zero`,
  `Papers.arxiv_1202_1331.boundedMinComplPerMax_diag`,
  `Papers.arxiv_1202_1331.boundedMinComplPerMax_eq_top_of_neg`,
  `Papers.arxiv_1202_1331.boundedMinComplPerMax_eq_top_of_k_neg`,
  `Papers.arxiv_1202_1331.boundedMinComplPerMax_eq_top_of_k_le_one`,
  `Papers.arxiv_1202_1331.boundedMinComplPerMax_eq_top_of_lt`,
  `Papers.arxiv_1202_1331.le_boundedMinComplPerMax_of_pos`, and
  `Papers.arxiv_1202_1331.boundedMinComplPerMax_rec`.

## Source correspondence

Anchored strictly to compiled text before `\end{document}` in Section 4 of
`Integer_Subsets_with_High_Volume_and_Low_Perimeter.tex`
(`arXiv:1202.1331`, lines 180–269):

* Stabilization and `\eqref{PRecHelp}` (lines 184–194): `boundedMinPer_eq_minPer_of_le`,
  `minPer_eq_iInf_boundedMinPer`, `minPer_eq_boundedMinPer_self`.
* Partition recurrence `\eqref{pHelpRec}` and boundary conditions (lines 196–219):
  `boundedMinPer_zero_left`, `boundedMinPer_eq_top_of_neg`,
  `boundedMinPer_eq_top_of_nonpos_of_pos`, `boundedMinPer_rec`.
* Compact recurrence for $P(n)$ (line 222): `minPer_eq_min_boundedMinPer`.
* Stabilization and `\eqref{QRecHelp1}`, `\eqref{qRec}`, `\eqref{QRecHelp2}` (lines 233–252):
  `boundedMinComplPer_eq_minComplPer_of_le`, `minComplPer_eq_boundedMinComplPer_self`,
  `boundedMinComplPer_eq_iInf_max`, `minComplPer_eq_iInf_max`.
* Boundary conditions and recurrence for $\sigma(n; k)$ (lines 253–268):
  `boundedMinComplPerMax_zero_zero`, `boundedMinComplPerMax_zero_zero_ne_zero`,
  `boundedMinComplPerMax_diag`, `boundedMinComplPerMax_eq_top_of_neg`,
  `boundedMinComplPerMax_eq_top_of_k_neg`, `boundedMinComplPerMax_eq_top_of_k_le_one`,
  `boundedMinComplPerMax_eq_top_of_lt`, `le_boundedMinComplPerMax_of_pos`,
  `boundedMinComplPerMax_rec`.

## Formalization Notes

* **Boundary value $\sigma(0; 0)$ (`arXiv:1202.1331`, line 262)**: the boundary-condition display
  on line 262 lists $\sigma(0; 0) = 0$. Under the defining formula on lines 124 and 242, any
  subset $A \subseteq \{0\}$ with $0 \in A$ and $\mathrm{vol}(A) = 0$ must be $A = \{0\}$, whose
  complement $\{0\}^c = \{1, 2, \dots\}$ has boundary $\{1\}$ and $\mathrm{per}(\{0\}^c) = 1$.
  Thus $\sigma(0; 0) = 1 \ne 0$, witnessed by `boundedMinComplPerMax_zero_zero` and
  `boundedMinComplPerMax_zero_zero_ne_zero`. Because $n \ge 2$ and $k < n$ ensure $n - k \ge 1$
  in the main recurrence on lines 264–266, $\sigma(0; 0)$ is not invoked there.
* **Typographical variable name (`arXiv:1202.1331`, line 266)**: the displayed recurrence on
  line 266 writes $q(n - k; t - 3)$ instead of $q(n - k; k - 3)$, matching line 255.
-/

namespace Papers.arxiv_1202_1331

public section

/-! ### Private `ℕ∞`, Finite-Set, and Boundary Helpers -/

private lemma enat_natCast_add_iInf {ι : Sort*} (a : ℕ) (f : ι → ℕ∞) :
    (a : ℕ∞) + ⨅ i, f i = ⨅ i, ((a : ℕ∞) + f i) := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀, hi₀⟩ := ENat.exists_eq_iInf f
    refine le_antisymm (le_iInf fun i ↦ add_le_add_right (iInf_le f i) (a : ℕ∞)) ?_
    rw [← hi₀]
    exact iInf_le (fun i ↦ (a : ℕ∞) + f i) i₀
  · rw [not_nonempty_iff] at hne
    simp

private lemma enat_natCast_add_min (a : ℕ) (x y : ℕ∞) :
    (a : ℕ∞) + min x y = min ((a : ℕ∞) + x) ((a : ℕ∞) + y) := by
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, min_eq_left (add_le_add_right hxy (a : ℕ∞))]
  · rw [min_eq_right hyx, min_eq_right (add_le_add_right hyx (a : ℕ∞))]

private lemma enat_add_tsub_cancel_of_le {a : ℕ} {x : ℕ∞} (h : (a : ℕ∞) ≤ x) :
    (a : ℕ∞) + (x - (a : ℕ∞)) = x := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · simp
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hx
    have hm : a ≤ m := Nat.cast_le.mp h
    exact_mod_cast Nat.add_sub_of_le hm

private lemma enat_le_sub_of_add_le {a : ℕ} {x y : ℕ∞} (h : (a : ℕ∞) + y ≤ x) :
    y ≤ x - (a : ℕ∞) := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · simp
  · obtain ⟨mx, rfl⟩ := ENat.ne_top_iff_exists.mp hx
    rcases eq_or_ne y ⊤ with rfl | hy
    · exfalso
      have htop : (⊤ : ℕ∞) ≤ (mx : ℕ∞) := by
        simp at h
      exact (ENat.natCast_lt_top mx).not_ge htop
    · obtain ⟨my, rfl⟩ := ENat.ne_top_iff_exists.mp hy
      have hnat : a + my ≤ mx := by exact_mod_cast h
      exact_mod_cast (by omega : my ≤ mx - a)

private lemma finite_of_le_int {A : Set ℕ} {k : ℤ} (hle : ∀ z ∈ A, (z : ℤ) ≤ k) :
    A.Finite := by
  rcases le_or_gt 0 k with hk | hk
  · refine (Finset.finite_toSet (Finset.range (k.toNat + 1))).subset fun z hz ↦ ?_
    have hzk := hle z hz
    simp only [Finset.mem_coe, Finset.mem_range]
    omega
  · have hA : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
      have := hle z hz
      omega
    rw [hA]
    exact Set.finite_empty

private lemma vol_insert_of_not_mem {S : Set ℕ} (hfin : S.Finite) {x : ℕ} (hx : x ∉ S) :
    vol (insert x S) = (x : ℕ∞) + vol S := by
  rw [← hfin.coe_toFinset, ← Finset.coe_insert, vol_coe_finset,
    Finset.sum_insert (by simpa [hfin.mem_toFinset] using hx), Nat.cast_add, vol_coe_finset]

private lemma vol_eq_natCast_of_finite {S : Set ℕ} (hfin : S.Finite) :
    vol S = ((∑ z ∈ hfin.toFinset, z : ℕ) : ℕ∞) := by
  simpa [hfin.coe_toFinset] using vol_coe_finset hfin.toFinset

private lemma volEqInt_insert_iff {B : Set ℕ} (hfin : B.Finite) {k : ℕ} (hk : k ∉ B) (n : ℕ) :
    volEqInt (insert k B) n ↔ volEqInt B ((n : ℤ) - k) := by
  set v : ℕ := ∑ z ∈ hfin.toFinset, z
  have hv : vol B = (v : ℕ∞) := vol_eq_natCast_of_finite hfin
  rw [volEqInt_natCast, vol_insert_of_not_mem hfin hk, hv, volEqInt_def]
  constructor
  · intro hsum
    have hnat : k + v = n := Nat.cast_injective (by simpa [Nat.cast_add] using hsum)
    exact ⟨v, by omega, hv⟩
  · rintro ⟨m, hm, hvol⟩
    have hm_eq : v = m := Nat.cast_injective (hv.symm.trans hvol)
    have hnat : k + v = n := by omega
    exact_mod_cast hnat

private lemma two_mul_sum_Icc_int {l k : ℕ} (hlk : l ≤ k) :
    2 * ((∑ z ∈ Finset.Icc l k, z : ℕ) : ℤ) = (k : ℤ) * (k + 1) - (l : ℤ) * ((l : ℤ) - 1) := by
  induction k, hlk using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    ring
  | succ k hlk ih =>
    have hnot : k + 1 ∉ Finset.Icc l k := by simp
    have hIcc : Finset.Icc l (k + 1) = insert (k + 1) (Finset.Icc l k) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert hnot, Nat.cast_add, mul_add, ih, Nat.cast_add, Nat.cast_one]
    ring

private lemma sum_Icc_eq_int_div {l k : ℕ} (hlk : l ≤ k) :
    ((∑ z ∈ Finset.Icc l k, z : ℕ) : ℤ) =
      ((k : ℤ) * (k + 1) - (l : ℤ) * (l - 1)) / 2 := by
  have h2 := two_mul_sum_Icc_int hlk
  omega

private lemma vol_union_Icc_of_le {B : Set ℕ} {l k : ℕ}
    (hle : ∀ z ∈ B, (z : ℤ) ≤ (l : ℤ) - 2) :
    vol (B ∪ (Finset.Icc l k : Set ℕ)) =
      vol B + ((∑ z ∈ Finset.Icc l k, z : ℕ) : ℕ∞) := by
  have hBfin : B.Finite := finite_of_le_int hle
  have hdisj : Disjoint hBfin.toFinset (Finset.Icc l k) := by
    rw [Finset.disjoint_left]
    intro z hzB hzIcc
    have hz1 := hle z (hBfin.mem_toFinset.mp hzB)
    have hz2 := (Finset.mem_Icc.mp hzIcc).1
    omega
  rw [← hBfin.coe_toFinset, ← Finset.coe_union, vol_coe_finset,
    Finset.sum_union hdisj, Nat.cast_add, vol_coe_finset]

private lemma volEqInt_union_Icc_iff {B : Set ℕ} {l k : ℕ}
    (hle : ∀ z ∈ B, (z : ℤ) ≤ (l : ℤ) - 2) (hlk : l ≤ k) (n : ℕ) :
    volEqInt (B ∪ (Finset.Icc l k : Set ℕ)) n ↔
      volEqInt B ((n : ℤ) - (((k : ℤ) * (k + 1) - (l : ℤ) * (l - 1)) / 2)) := by
  have hBfin : B.Finite := finite_of_le_int hle
  set v : ℕ := ∑ z ∈ hBfin.toFinset, z
  have hv : vol B = (v : ℕ∞) := vol_eq_natCast_of_finite hBfin
  let s : ℕ := ∑ z ∈ Finset.Icc l k, z
  have hs : (s : ℤ) = ((k : ℤ) * (k + 1) - (l : ℤ) * (l - 1)) / 2 := sum_Icc_eq_int_div hlk
  rw [volEqInt_natCast, vol_union_Icc_of_le hle, hv, volEqInt_def]
  constructor
  · intro hsum
    change ((v : ℕ∞) + (s : ℕ∞)) = (n : ℕ∞) at hsum
    rw [← Nat.cast_add] at hsum
    have hnat : v + s = n := Nat.cast_injective hsum
    exact ⟨v, by omega, hv⟩
  · rintro ⟨m, hm, hvol⟩
    have hm_eq : v = m := Nat.cast_injective (hv.symm.trans hvol)
    have hnat : v + s = n := by omega
    exact_mod_cast hnat

/-! ### 1. Stabilization and First Recurrence for `p(n; k)` and `P(n)` -/

/-- For `k ≥ n`, the bounded minimum perimeter `p(n; k)` stabilizes at `P(n)`. -/
theorem boundedMinPer_eq_minPer_of_le {n : ℕ} {k : ℤ} (hk : (n : ℤ) ≤ k) :
    boundedMinPer n k = minPer n := by
  refine le_antisymm ?_ (minPer_le_boundedMinPer n k)
  obtain ⟨A, hvol, hper⟩ := exists_vol_eq_per_eq n
  have hle : ∀ z ∈ A, (z : ℤ) ≤ k := fun z hz ↦
    (Int.ofNat_le.mpr (mem_le_of_vol_eq hvol hz)).trans hk
  rw [boundedMinPer_def, ← hper]
  exact iInf_le_of_le A (iInf_le_of_le hle (iInf_le_of_le ((volEqInt_natCast A n).mpr hvol) le_rfl))

/-- Unbounded `P(n)` equals the infimum of `p(n; k)` over `k : ℕ`. -/
theorem minPer_eq_iInf_boundedMinPer (n : ℕ) :
    (minPer n : ℕ∞) = ⨅ k : ℕ, boundedMinPer n k := by
  refine le_antisymm (le_iInf fun k ↦ minPer_le_boundedMinPer n k) ?_
  calc
    ⨅ k : ℕ, boundedMinPer n k ≤ boundedMinPer n n := iInf_le (fun k : ℕ ↦ boundedMinPer n k) n
    _ = minPer n := boundedMinPer_eq_minPer_of_le le_rfl

/-- Stabilization identity $P(n) = p(n; n)$ for all `n : ℕ`. -/
theorem minPer_eq_boundedMinPer_self (n : ℕ) :
    (minPer n : ℕ∞) = boundedMinPer n n :=
  (boundedMinPer_eq_minPer_of_le le_rfl).symm

/-- Boundary value `p(0; k) = 0` for every `k : ℤ`. -/
@[simp]
theorem boundedMinPer_zero_left (k : ℤ) : boundedMinPer 0 k = 0 := by
  refine le_antisymm ?_ bot_le
  rw [boundedMinPer_def, ← per_empty]
  exact iInf_le_of_le ∅
    (iInf_le_of_le (fun _ hz ↦ absurd hz (Set.notMem_empty _))
      (iInf_le_of_le ((volEqInt_natCast ∅ 0).mpr vol_empty) le_rfl))

/-- Boundary value `p(n; k) = ⊤` whenever `n < 0`. -/
theorem boundedMinPer_eq_top_of_neg {n k : ℤ} (hn : n < 0) :
    boundedMinPer n k = ⊤ := by
  rw [boundedMinPer_def, eq_top_iff]
  exact le_iInf₂ fun _ _ ↦ le_iInf fun hvol ↦ absurd hvol (not_volEqInt_of_neg hn)

/-- Boundary value `p(n; k) = ⊤` whenever `k ≤ 0 < n`. -/
theorem boundedMinPer_eq_top_of_nonpos_of_pos {n k : ℤ} (hk : k ≤ 0) (hn : 0 < n) :
    boundedMinPer n k = ⊤ := by
  rw [boundedMinPer_def, eq_top_iff]
  refine le_iInf₂ fun A hle ↦ le_iInf fun hvol ↦ ?_
  exfalso
  have hsub : A ⊆ {0} := by
    intro z hz
    have := hle z hz
    simp only [Set.mem_singleton_iff]
    omega
  have hle0 : vol A ≤ 0 := by simpa [vol_singleton] using vol_mono hsub
  obtain ⟨m, hm_eq, hm_vol⟩ := (volEqInt_def A n).mp hvol
  rw [hm_vol] at hle0
  have hm0 : m = 0 := Nat.eq_zero_of_le_zero (Nat.cast_le.mp hle0)
  omega

private lemma boundary_insert_of_le_sub_two {B : Set ℕ} {k : ℕ}
    (hle : ∀ z ∈ B, (z : ℤ) ≤ (k : ℤ) - 2) :
    boundary (insert k B) = insert k (boundary B) := by
  ext z
  simp only [mem_boundary_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨hzk | hzB, hbd⟩
    · exact Or.inl hzk
    · right
      have hzk : z + 2 ≤ k := by have := hle z hzB; omega
      refine ⟨hzB, ?_⟩
      rcases hbd with rfl | hpred | hsucc
      · exact Or.inl rfl
      · exact Or.inr (Or.inl fun h ↦ hpred (Or.inr h))
      · exact Or.inr (Or.inr fun h ↦ hsucc (Or.inr h))
  · rintro (hzk | ⟨hzB, hbd⟩)
    · subst z
      refine ⟨Or.inl rfl, Or.inr (Or.inr ?_)⟩
      rintro (hk1 | hk1B)
      · omega
      · have := hle (k + 1) hk1B
        omega
    · have hzk : z + 2 ≤ k := by have := hle z hzB; omega
      refine ⟨Or.inr hzB, ?_⟩
      rcases hbd with rfl | hpred | hsucc
      · exact Or.inl rfl
      · refine Or.inr (Or.inl ?_)
        rintro (h | h) <;> [omega; exact hpred h]
      · refine Or.inr (Or.inr ?_)
        rintro (h | h) <;> [omega; exact hsucc h]

private lemma per_insert_of_le_sub_two {B : Set ℕ} {k : ℕ}
    (hle : ∀ z ∈ B, (z : ℤ) ≤ (k : ℤ) - 2) :
    per (insert k B) = (k : ℕ∞) + per B := by
  have hBfin : B.Finite := finite_of_le_int hle
  have hk_not : k ∉ boundary B := by
    intro hkB
    have := hle k (boundary_subset B hkB)
    omega
  rw [per_def, boundary_insert_of_le_sub_two hle,
    vol_insert_of_not_mem (hBfin.subset (boundary_subset B)) hk_not, ← per_def]

private lemma boundary_union_Icc_of_le {B : Set ℕ} {l k : ℕ} (hlk : l < k)
    (hle : ∀ z ∈ B, (z : ℤ) ≤ (l : ℤ) - 2) :
    boundary (B ∪ (Finset.Icc l k : Set ℕ)) = insert k (insert l (boundary B)) := by
  ext z
  simp only [mem_boundary_iff, Set.mem_union, Finset.mem_coe, Finset.mem_Icc,
    Set.mem_insert_iff]
  constructor
  · rintro ⟨hzB | ⟨hzl, hzk⟩, hbd⟩
    · right; right
      have hz2 : z + 2 ≤ l := by have := hle z hzB; omega
      refine ⟨hzB, ?_⟩
      rcases hbd with rfl | hpred | hsucc
      · exact Or.inl rfl
      · exact Or.inr (Or.inl fun h ↦ hpred (Or.inl h))
      · exact Or.inr (Or.inr fun h ↦ hsucc (Or.inl h))
    · rcases eq_or_lt_of_le hzk with hzk_eq | hzk_lt
      · exact Or.inl hzk_eq
      · rcases eq_or_lt_of_le hzl with hzl_eq | hzl_gt
        · exact Or.inr (Or.inl hzl_eq.symm)
        · exfalso
          rcases hbd with rfl | hpred | hsucc
          · omega
          · exact hpred (Or.inr ⟨by omega, by omega⟩)
          · exact hsucc (Or.inr ⟨by omega, by omega⟩)
  · rintro (hzk | hzl | ⟨hzB, hbd⟩)
    · subst z
      refine ⟨Or.inr ⟨hlk.le, le_rfl⟩, Or.inr (Or.inr ?_)⟩
      rintro (hk1B | ⟨_, hk1⟩)
      · have := hle (k + 1) hk1B; omega
      · omega
    · subst z
      refine ⟨Or.inr ⟨le_rfl, hlk.le⟩, ?_⟩
      rcases eq_or_ne l 0 with rfl | hl0
      · exact Or.inl rfl
      · refine Or.inr (Or.inl ?_)
        rintro (hl1B | ⟨hl1, _⟩)
        · have := hle (l - 1) hl1B; omega
        · omega
    · have hz2 : z + 2 ≤ l := by have := hle z hzB; omega
      refine ⟨Or.inl hzB, ?_⟩
      rcases hbd with rfl | hpred | hsucc
      · exact Or.inl rfl
      · refine Or.inr (Or.inl ?_)
        rintro (h | ⟨h1, _⟩) <;> [exact hpred h; omega]
      · refine Or.inr (Or.inr ?_)
        rintro (h | ⟨h1, _⟩) <;> [exact hsucc h; omega]

private lemma per_union_Icc_of_le {B : Set ℕ} {l k : ℕ} (hlk : l < k)
    (hle : ∀ z ∈ B, (z : ℤ) ≤ (l : ℤ) - 2) :
    per (B ∪ (Finset.Icc l k : Set ℕ)) = (k : ℕ∞) + ((l : ℕ∞) + per B) := by
  have hBfin : B.Finite := finite_of_le_int hle
  have hl_not : l ∉ boundary B := by
    intro hlB
    have := hle l (boundary_subset B hlB)
    omega
  have hk_not : k ∉ insert l (boundary B) := by
    rintro (rfl | hkB)
    · omega
    · have := hle k (boundary_subset B hkB)
      omega
  rw [per_def, boundary_union_Icc_of_le hlk hle,
    vol_insert_of_not_mem ((hBfin.subset (boundary_subset B)).insert l) hk_not,
    vol_insert_of_not_mem (hBfin.subset (boundary_subset B)) hl_not, ← per_def]

private lemma partition_subset_Iic {A : Set ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hle : ∀ z ∈ A, (z : ℤ) ≤ k) (hkA : k ∈ A) :
    (k - 1 ∉ A ∧ ∃ B : Set ℕ, (∀ z ∈ B, (z : ℤ) ≤ (k : ℤ) - 2) ∧ A = insert k B) ∨
    (∃ l ∈ Finset.range k, ∃ B : Set ℕ,
      (∀ z ∈ B, (z : ℤ) ≤ (l : ℤ) - 2) ∧ A = B ∪ (Finset.Icc l k : Set ℕ)) := by
  classical
  by_cases hk1 : k - 1 ∈ A
  · right
    let S := (Finset.range k).filter (fun z ↦ z ∉ A)
    by_cases hS : S.Nonempty
    · let m := S.max' hS
      have hm_mem : m ∈ S := Finset.max'_mem S hS
      have hm_lt : m < k := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
      have hm_not : m ∉ A := (Finset.mem_filter.mp hm_mem).2
      have hm_ne : m ≠ k - 1 := fun heq ↦ hm_not (heq ▸ hk1)
      have hmlt' : m + 1 < k := by omega
      have hIcc : ∀ z, m + 1 ≤ z → z ≤ k → z ∈ A := by
        intro z hz1 hz2
        rcases eq_or_lt_of_le hz2 with rfl | hzk
        · exact hkA
        · by_contra hzA
          have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hzk, hzA⟩
          have := Finset.le_max' S z hzS
          omega
      refine ⟨m + 1, Finset.mem_range.mpr hmlt', A \ (Finset.Icc (m + 1) k : Set ℕ), ?_, ?_⟩
      · intro z ⟨hzA, hznot⟩
        have hzk : z ≤ k := by have := hle z hzA; omega
        simp only [Finset.mem_coe, Finset.mem_Icc, not_and, not_le] at hznot
        have hz_le_m : z ≤ m := by
          by_contra hgt
          exact absurd (hznot (by omega)) (not_lt.mpr hzk)
        have hz_ne_m : z ≠ m := fun h ↦ hm_not (h ▸ hzA)
        omega
      · ext z
        simp only [Set.mem_union, Set.mem_sdiff, Finset.mem_coe, Finset.mem_Icc]
        constructor
        · intro hzA
          by_cases h : m + 1 ≤ z ∧ z ≤ k
          · exact Or.inr h
          · exact Or.inl ⟨hzA, h⟩
        · rintro (⟨hzA, _⟩ | ⟨hz1, hz2⟩)
          · exact hzA
          · exact hIcc z hz1 hz2
    · refine ⟨0, Finset.mem_range.mpr hk, ∅, fun _ h ↦ absurd h (Set.notMem_empty _), ?_⟩
      ext z
      simp only [Set.empty_union, Finset.mem_coe, Finset.mem_Icc, Nat.zero_le, true_and]
      constructor
      · intro hzA
        have := hle z hzA
        omega
      · intro hzk
        rcases eq_or_lt_of_le hzk with rfl | hlt
        · exact hkA
        · by_contra hzA
          exact hS ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hzA⟩⟩
  · left
    refine ⟨hk1, A \ {k}, ?_, ?_⟩
    · intro z ⟨hzA, hzk⟩
      have h1 := hle z hzA
      have hne : z ≠ k := hzk
      have hne1 : z ≠ k - 1 := fun h ↦ hk1 (h ▸ hzA)
      omega
    · ext z
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      by_cases h : z = k <;> simp [h, hkA]

private lemma boundedMinPer_rec_aux {n k : ℕ} (hk : 1 ≤ k) :
    boundedMinPer n k =
      min (boundedMinPer n ((k : ℤ) - 1))
        (min ((k : ℕ∞) + boundedMinPer ((n : ℤ) - k) ((k : ℤ) - 2))
          ((k : ℕ∞) + ⨅ l ∈ Finset.range k,
            ((l : ℕ∞) + boundedMinPer
              ((n : ℤ) - (((k : ℤ) * (k + 1) - (l : ℤ) * (l - 1)) / 2))
              ((l : ℤ) - 2)))) := by
  refine le_antisymm ?_ ?_
  · refine le_min ?_ (le_min ?_ ?_)
    · exact boundedMinPer_antitone n (by omega)
    · rw [boundedMinPer_def ((n : ℤ) - k), enat_natCast_add_iInf]
      refine le_iInf fun B ↦ ?_
      rw [enat_natCast_add_iInf]
      refine le_iInf fun hle ↦ ?_
      rw [enat_natCast_add_iInf]
      refine le_iInf fun hvol ↦ ?_
      have hBfin : B.Finite := finite_of_le_int hle
      have hkB : k ∉ B := fun h ↦ by have := hle k h; omega
      have hAle : ∀ z ∈ insert k B, (z : ℤ) ≤ k := by
        rintro z (rfl | hzB)
        · exact le_rfl
        · exact (hle z hzB).trans (by omega)
      have hAvol : volEqInt (insert k B) n := (volEqInt_insert_iff hBfin hkB n).mpr hvol
      rw [← per_insert_of_le_sub_two hle, boundedMinPer_def]
      exact iInf_le_of_le (insert k B) (iInf_le_of_le hAle (iInf_le_of_le hAvol le_rfl))
    · rw [enat_natCast_add_iInf]
      refine le_iInf fun l ↦ ?_
      rw [enat_natCast_add_iInf]
      refine le_iInf fun hl ↦ ?_
      have hlk : l < k := Finset.mem_range.mp hl
      rw [← add_assoc, ← Nat.cast_add, boundedMinPer_def ((n : ℤ) - _), enat_natCast_add_iInf]
      refine le_iInf fun B ↦ ?_
      rw [enat_natCast_add_iInf]
      refine le_iInf fun hle ↦ ?_
      rw [enat_natCast_add_iInf]
      refine le_iInf fun hvol ↦ ?_
      have hAle : ∀ z ∈ B ∪ (Finset.Icc l k : Set ℕ), (z : ℤ) ≤ k := by
        rintro z (hzB | hzIcc)
        · have := hle z hzB
          omega
        · exact Int.ofNat_le.mpr (Finset.mem_Icc.mp (Finset.mem_coe.mp hzIcc)).2
      have hAvol : volEqInt (B ∪ (Finset.Icc l k : Set ℕ)) n :=
        (volEqInt_union_Icc_iff hle hlk.le n).mpr hvol
      rw [Nat.cast_add, add_assoc, ← per_union_Icc_of_le hlk hle, boundedMinPer_def]
      exact iInf_le_of_le (B ∪ (Finset.Icc l k : Set ℕ))
        (iInf_le_of_le hAle (iInf_le_of_le hAvol le_rfl))
  · rw [boundedMinPer_def]
    refine le_iInf₂ fun A hle ↦ le_iInf fun hvol ↦ ?_
    by_cases hkA : k ∈ A
    · rcases partition_subset_Iic hk hle hkA with
        ⟨_, B, hBle, rfl⟩ | ⟨l, hl, B, hBle, rfl⟩
      · have hkB : k ∉ B := fun h ↦ by have := hle k (Or.inr h); have := hBle k h; omega
        have hBfin : B.Finite := finite_of_le_int hBle
        have hBvol : volEqInt B ((n : ℤ) - k) :=
          (volEqInt_insert_iff hBfin hkB n).mp hvol
        rw [per_insert_of_le_sub_two hBle]
        refine min_le_of_right_le (min_le_of_left_le ?_)
        refine add_le_add_right ?_ (k : ℕ∞)
        rw [boundedMinPer_def]
        exact iInf_le_of_le B (iInf_le_of_le hBle (iInf_le_of_le hBvol le_rfl))
      · have hlk : l < k := Finset.mem_range.mp hl
        have hBvol : volEqInt B
            ((n : ℤ) - (((k : ℤ) * (k + 1) - (l : ℤ) * (l - 1)) / 2)) :=
          (volEqInt_union_Icc_iff hBle hlk.le n).mp hvol
        rw [per_union_Icc_of_le hlk hBle]
        refine min_le_of_right_le (min_le_of_right_le ?_)
        refine add_le_add_right ?_ (k : ℕ∞)
        refine iInf₂_le_of_le l hl ?_
        refine add_le_add_right ?_ (l : ℕ∞)
        rw [boundedMinPer_def]
        exact iInf_le_of_le B (iInf_le_of_le hBle (iInf_le_of_le hBvol le_rfl))
    · refine min_le_of_left_le ?_
      have hAle : ∀ z ∈ A, (z : ℤ) ≤ (k : ℤ) - 1 := by
        intro z hzA
        have h1 := hle z hzA
        have hne : z ≠ k := fun h ↦ hkA (h ▸ hzA)
        omega
      exact iInf_le_of_le A (iInf_le_of_le hAle (iInf_le_of_le hvol le_rfl))

/-- First recurrence relation for `p(n; k)` valid for `n ≥ 1` and `k ≥ 1`. -/
theorem boundedMinPer_rec {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    boundedMinPer n k =
      min (boundedMinPer n ((k : ℤ) - 1))
        (min ((k : ℕ∞) + boundedMinPer ((n : ℤ) - k) ((k : ℤ) - 2))
          ((k : ℕ∞) + ⨅ l ∈ Finset.range k,
            ((l : ℕ∞) + boundedMinPer
              ((n : ℤ) - (((k : ℤ) * (k + 1) - (l : ℤ) * (l - 1)) / 2))
              ((l : ℤ) - 2)))) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have htop : boundedMinPer (n : ℤ) ((1 : ℤ) - 1) = ⊤ := by
      simpa using boundedMinPer_eq_top_of_nonpos_of_pos (n := (n : ℤ)) (k := 0) le_rfl
        (Int.natCast_pos.mpr hn)
    have haux := boundedMinPer_rec_aux (n := n) (k := 1) le_rfl
    simpa [htop] using haux
  · exact boundedMinPer_rec_aux (Nat.le_of_lt hk2)

/-- Compact representation $P(n) = \min \{ p(n; n - 1), n \}$ for all `n : ℕ`. -/
theorem minPer_eq_min_boundedMinPer (n : ℕ) :
    (minPer n : ℕ∞) = min (boundedMinPer n ((n : ℤ) - 1)) (n : ℕ∞) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    rw [minPer_eq_boundedMinPer_self n, boundedMinPer_rec hn1 hn1]
    have hterm2 : (n : ℕ∞) + boundedMinPer ((n : ℤ) - n) ((n : ℤ) - 2) = (n : ℕ∞) := by
      simp
    have hterm3 : (n : ℕ∞) ≤ (n : ℕ∞) + ⨅ l ∈ Finset.range n,
        ((l : ℕ∞) + boundedMinPer
          ((n : ℤ) - (((n : ℤ) * (n + 1) - (l : ℤ) * (l - 1)) / 2))
          ((l : ℤ) - 2)) :=
      le_self_add
    rw [hterm2, min_eq_left hterm3]

/-! ### 2. Stabilization and Reduction of `q(n; k)` and `Q(n)` to `σ(n; k)` -/

/-- For `k ≥ n`, the bounded minimum complement perimeter `q(n; k)` stabilizes at `Q(n)`. -/
theorem boundedMinComplPer_eq_minComplPer_of_le {n : ℕ} {k : ℤ} (hk : (n : ℤ) ≤ k) :
    boundedMinComplPer n k = minComplPer n := by
  refine le_antisymm ?_ (minComplPer_le_boundedMinComplPer n k)
  obtain ⟨A, hvol, hper⟩ := exists_vol_eq_per_compl_eq n
  have hle : ∀ z ∈ A, (z : ℤ) ≤ k := fun z hz ↦
    (Int.ofNat_le.mpr (mem_le_of_vol_eq hvol hz)).trans hk
  rw [boundedMinComplPer_def, ← hper]
  exact iInf_le_of_le A
    (iInf_le_of_le hle (iInf_le_of_le ((volEqInt_natCast A n).mpr hvol) le_rfl))

/-- Stabilization identity $Q(n) = q(n; n)$ for all `n : ℕ`. -/
theorem minComplPer_eq_boundedMinComplPer_self (n : ℕ) :
    (minComplPer n : ℕ∞) = boundedMinComplPer n n :=
  (boundedMinComplPer_eq_minComplPer_of_le le_rfl).symm

/-- Expresses `q(n; k)` as the infimum of `σ(n; l)` for `1 ≤ l ≤ k`, valid for `n ≥ 1`. -/
theorem boundedMinComplPer_eq_iInf_max {n k : ℕ} (hn : 1 ≤ n) :
    boundedMinComplPer n k = ⨅ l ∈ Finset.Icc 1 k, boundedMinComplPerMax n l := by
  classical
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun l hl ↦ ?_
    have hlk : (l : ℤ) ≤ k := Int.ofNat_le.mpr (Finset.mem_Icc.mp hl).2
    exact (boundedMinComplPer_antitone n hlk).trans
      (boundedMinComplPer_le_boundedMinComplPerMax n l)
  · rw [boundedMinComplPer_def]
    refine le_iInf₂ fun A hle ↦ le_iInf fun hvol ↦ ?_
    have hAfin : A.Finite := finite_of_le_int hle
    have hvol_nat : vol A = n := (volEqInt_natCast A n).mp hvol
    have hpos_elem : ∃ z ∈ A, 1 ≤ z := by
      by_contra hnone
      push Not at hnone
      have hsub : A ⊆ {0} := fun z hz ↦ by
        have := hnone z hz
        simp only [Set.mem_singleton_iff]
        omega
      have hle0 : vol A ≤ 0 := by simpa [vol_singleton] using vol_mono hsub
      rw [hvol_nat] at hle0
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero (Nat.cast_le.mp hle0)
      omega
    obtain ⟨z₀, hz₀A, hz₀_pos⟩ := hpos_elem
    have hs_ne : hAfin.toFinset.Nonempty := ⟨z₀, hAfin.mem_toFinset.mpr hz₀A⟩
    let l := hAfin.toFinset.max' hs_ne
    have hl_mem : l ∈ A := hAfin.mem_toFinset.mp (Finset.max'_mem _ hs_ne)
    have hl_max : ∀ z ∈ A, (z : ℤ) ≤ l := fun z hz ↦
      Int.ofNat_le.mpr (Finset.le_max' _ z (hAfin.mem_toFinset.mpr hz))
    have hl1 : 1 ≤ l :=
      hz₀_pos.trans (Finset.le_max' _ z₀ (hAfin.mem_toFinset.mpr hz₀A))
    have hlk : l ≤ k := Int.ofNat_le.mp (hle l hl_mem)
    have hl_Icc : l ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hl1, hlk⟩
    have hl_img : (l : ℤ) ∈ ((↑) : ℕ → ℤ) '' A := ⟨l, hl_mem, rfl⟩
    refine iInf₂_le_of_le l hl_Icc ?_
    rw [boundedMinComplPerMax_def]
    exact iInf_le_of_le A (iInf_le_of_le hl_max (iInf_le_of_le hl_img (iInf_le_of_le hvol le_rfl)))

/-- Expresses $Q(n)$ as the infimum of $\sigma(n; l)$ for $1 \le l \le n$, valid for `n ≥ 1`. -/
theorem minComplPer_eq_iInf_max {n : ℕ} (hn : 1 ≤ n) :
    (minComplPer n : ℕ∞) = ⨅ l ∈ Finset.Icc 1 n, boundedMinComplPerMax n l := by
  rw [minComplPer_eq_boundedMinComplPer_self n, boundedMinComplPer_eq_iInf_max hn]

/-! ### 3. Boundary Conditions and Recurrence for `σ(n; k)` -/

/-- Exact evaluation $\sigma(0; 0) = 1$, forced by the unique admissible set $A = \{0\}$ having
$\partial(\{0\}^c) = \{1\}$. -/
theorem boundedMinComplPerMax_zero_zero : boundedMinComplPerMax 0 0 = 1 := by
  have hper_zero : per ({0} : Set ℕ)ᶜ = 1 := by
    have hcoe : (({0} : Finset ℕ) : Set ℕ) = ({0} : Set ℕ) := Finset.coe_singleton 0
    have hm : ∀ z ∈ ({0} : Finset ℕ), z ≤ 0 := by decide
    rw [← hcoe, per_compl_coe_finset hm]
    decide
  refine le_antisymm ?_ ?_
  · rw [boundedMinComplPerMax_def, ← hper_zero]
    refine iInf_le_of_le ({0} : Set ℕ)
      (iInf_le_of_le ?_ (iInf_le_of_le ?_ (iInf_le_of_le ?_ le_rfl)))
    · intro z hz
      simp only [Set.mem_singleton_iff] at hz
      subst hz
      exact le_rfl
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨0, rfl, vol_singleton 0⟩
  · rw [boundedMinComplPerMax_def]
    refine le_iInf₂ fun A hle ↦ le_iInf₂ fun h0 hvol ↦ ?_
    have h0A : 0 ∈ A := by
      rcases h0 with ⟨a, ha, ha0⟩
      have : a = 0 := by omega
      rwa [← this]
    have hA_eq : A = {0} := by
      ext z
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hz
        have := hle z hz
        omega
      · rintro rfl
        exact h0A
    rw [hA_eq, hper_zero]

/-- Witness that `boundedMinComplPerMax 0 0 ≠ 0` (in fact `boundedMinComplPerMax 0 0 = 1`). -/
theorem boundedMinComplPerMax_zero_zero_ne_zero : boundedMinComplPerMax 0 0 ≠ 0 := by
  rw [boundedMinComplPerMax_zero_zero]
  exact one_ne_zero

/-- Diagonal boundary value $\sigma(n; n) = 2n$ for all `n ≥ 1`. -/
theorem boundedMinComplPerMax_diag {n : ℕ} (hn : 1 ≤ n) :
    boundedMinComplPerMax n n = (2 * n : ℕ) := by
  have hper_sing : per ({n} : Set ℕ)ᶜ = ((2 * n : ℕ) : ℕ∞) := by
    have hcoe : (({n} : Finset ℕ) : Set ℕ) = ({n} : Set ℕ) := Finset.coe_singleton n
    have hm : ∀ z ∈ ({n} : Finset ℕ), z ≤ n := fun z hz ↦ by
      rw [Finset.mem_singleton] at hz
      exact hz.le
    rw [← hcoe, per_compl_coe_finset hm, Nat.cast_inj]
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have hf : (Finset.range (1 + 2)).filter
          (fun z ↦ z ∉ ({1} : Finset ℕ) ∧ (z = 0 ∨ z - 1 ∈ ({1} : Finset ℕ) ∨
            z + 1 ∈ ({1} : Finset ℕ))) = {0, 2} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Finset.mem_insert]
        omega
      rw [hf]
      decide
    · have hf : (Finset.range (n + 2)).filter
          (fun z ↦ z ∉ ({n} : Finset ℕ) ∧ (z = 0 ∨ z - 1 ∈ ({n} : Finset ℕ) ∨
            z + 1 ∈ ({n} : Finset ℕ))) = {0, n - 1, n + 1} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Finset.mem_insert]
        omega
      rw [hf, Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
      omega
  refine le_antisymm ?_ ?_
  · rw [boundedMinComplPerMax_def, ← hper_sing]
    refine iInf_le_of_le ({n} : Set ℕ)
      (iInf_le_of_le ?_ (iInf_le_of_le ?_ (iInf_le_of_le ?_ le_rfl)))
    · intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact le_rfl
    · exact ⟨n, rfl, rfl⟩
    · exact (volEqInt_natCast _ n).mpr (vol_singleton n)
  · rw [boundedMinComplPerMax_def]
    refine le_iInf₂ fun A hle ↦ le_iInf₂ fun hnA hvol ↦ ?_
    have hn_mem : n ∈ A := by
      rcases hnA with ⟨a, ha, han⟩
      have : a = n := by omega
      rwa [← this]
    have hvol_nat : vol A = n := (volEqInt_natCast A n).mp hvol
    have hsub : A ⊆ {0, n} := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      by_contra hneither
      push Not at hneither
      have hpair : ({z, n} : Set ℕ) ⊆ A := by
        rintro w (rfl | rfl) <;> assumption
      have hcoe_pair : (({z, n} : Finset ℕ) : Set ℕ) = {z, n} := by simp
      have hsum_le : vol ({z, n} : Set ℕ) ≤ vol A := vol_mono hpair
      rw [← hcoe_pair, vol_coe_finset, Finset.sum_pair hneither.2, hvol_nat, Nat.cast_le] at hsum_le
      omega
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have h2_bd : ({2} : Set ℕ) ⊆ boundary Aᶜ := by
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        subst hz
        refine ⟨fun h2A ↦ ?_, Or.inr (Or.inl ?_)⟩
        · have := hsub h2A
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
          omega
        · simpa [Set.mem_compl_iff] using hn_mem
      calc
        ((2 * 1 : ℕ) : ℕ∞) = vol {2} := (vol_singleton 2).symm
        _ ≤ per Aᶜ := vol_mono h2_bd
    · have hpair_bd : ({n - 1, n + 1} : Set ℕ) ⊆ boundary Aᶜ := by
        rintro z (rfl | rfl)
        · refine ⟨fun hmem ↦ ?_, Or.inr (Or.inr ?_)⟩
          · have := hsub hmem
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
            omega
          · simp only [Set.mem_compl_iff, not_not]
            rwa [Nat.sub_add_cancel hn]
        · refine ⟨fun hmem ↦ ?_, Or.inr (Or.inl ?_)⟩
          · have := hsub hmem
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
            omega
          · simpa [Set.mem_compl_iff] using hn_mem
      have hcoe_pair : (({n - 1, n + 1} : Finset ℕ) : Set ℕ) = {n - 1, n + 1} := by simp
      calc
        ((2 * n : ℕ) : ℕ∞) = ((∑ z ∈ ({n - 1, n + 1} : Finset ℕ), z : ℕ) : ℕ∞) := by
          rw [Finset.sum_pair (by omega), Nat.cast_inj]
          omega
        _ = vol ({n - 1, n + 1} : Set ℕ) := by rw [← hcoe_pair, vol_coe_finset]
        _ ≤ per Aᶜ := vol_mono hpair_bd

/-- Boundary value `σ(n; k) = ⊤` whenever `n < 0`. -/
theorem boundedMinComplPerMax_eq_top_of_neg {n k : ℤ} (hn : n < 0) :
    boundedMinComplPerMax n k = ⊤ := by
  rw [boundedMinComplPerMax_def, eq_top_iff]
  exact le_iInf₂ fun _ _ ↦ le_iInf₂ fun _ hvol ↦ absurd hvol (not_volEqInt_of_neg hn)

/-- Boundary value `σ(n; k) = ⊤` whenever `k < 0`. -/
theorem boundedMinComplPerMax_eq_top_of_k_neg {n k : ℤ} (hk : k < 0) :
    boundedMinComplPerMax n k = ⊤ := by
  rw [boundedMinComplPerMax_def, eq_top_iff]
  refine le_iInf₂ fun _ _ ↦ le_iInf₂ fun hkA _ ↦ ?_
  exfalso
  rcases hkA with ⟨a, _, ha⟩
  omega

/-- Boundary value `σ(n; k) = ⊤` whenever `k ∈ {0, 1}` and `k < n`. -/
theorem boundedMinComplPerMax_eq_top_of_k_le_one {n k : ℤ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (hkn : k < n) : boundedMinComplPerMax n k = ⊤ := by
  rw [boundedMinComplPerMax_def, eq_top_iff]
  refine le_iInf₂ fun A hle ↦ le_iInf₂ fun _ hvol ↦ ?_
  exfalso
  have hsub : A ⊆ ((Finset.Icc 0 k.toNat : Finset ℕ) : Set ℕ) := by
    intro z hz
    simp only [Finset.mem_coe, Finset.mem_Icc]
    have := hle z hz
    omega
  have hvol_le : vol A ≤ ((∑ z ∈ Finset.Icc 0 k.toNat, z : ℕ) : ℕ∞) := by
    calc
      vol A ≤ vol ((Finset.Icc 0 k.toNat : Finset ℕ) : Set ℕ) := vol_mono hsub
      _ = ((∑ z ∈ Finset.Icc 0 k.toNat, z : ℕ) : ℕ∞) := vol_coe_finset _
  have hsum_le : ∑ z ∈ Finset.Icc 0 k.toNat, z ≤ k.toNat := by
    rcases eq_or_lt_of_le hk0 with rfl | hkpos
    · simp
    · have hk1' : k.toNat = 1 := by omega
      rw [hk1']
      decide
  obtain ⟨m, hm_eq, hm_vol⟩ := (volEqInt_def A n).mp hvol
  rw [hm_vol, Nat.cast_le] at hvol_le
  have := hvol_le.trans hsum_le
  omega

/-- Boundary value `σ(n; k) = ⊤` whenever `0 ≤ n < k`. -/
theorem boundedMinComplPerMax_eq_top_of_lt {n k : ℤ} (hn : 0 ≤ n) (hnk : n < k) :
    boundedMinComplPerMax n k = ⊤ := by
  have hk_pos : 0 < k := lt_of_le_of_lt hn hnk
  rw [boundedMinComplPerMax_def, eq_top_iff]
  refine le_iInf₂ fun A _ ↦ le_iInf₂ fun hkA hvol ↦ ?_
  exfalso
  obtain ⟨a, ha, hak⟩ := hkA
  have hsing : vol ({a} : Set ℕ) ≤ vol A := vol_mono (Set.singleton_subset_iff.mpr ha)
  obtain ⟨m, hm_eq, hm_vol⟩ := (volEqInt_def A n).mp hvol
  rw [vol_singleton, hm_vol, Nat.cast_le] at hsing
  have ha_eq : a = k.toNat := by omega
  have htoNat : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk_pos.le
  omega

/-- Lower bound `k + 1 ≤ σ(n; k)` for all `n ≥ 1` and `k ≥ 1`. -/
theorem le_boundedMinComplPerMax_of_pos {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (k + 1 : ℕ∞) ≤ boundedMinComplPerMax n k := by
  by_cases hkn : k = n
  · subst hkn
    rw [boundedMinComplPerMax_diag hn]
    exact_mod_cast (Nat.add_le_add_left hk k).trans_eq (two_mul k).symm
  · rw [boundedMinComplPerMax_def]
    refine le_iInf₂ fun A hle ↦ le_iInf₂ fun hkA _ ↦ ?_
    have hk_mem : k ∈ A := by
      rcases hkA with ⟨a, ha, hak⟩
      have : a = k := by omega
      rwa [← this]
    exact max_add_one_le_per_compl ⟨hk_mem, fun z hz ↦ Int.ofNat_le.mp (hle z hz)⟩

private lemma mem_boundary_compl_insert_of_lt {B : Set ℕ} {k z : ℕ}
    (hle : ∀ w ∈ B, (w : ℤ) ≤ (k : ℤ) - 1) (hz : z + 1 < k) :
    z ∈ boundary (insert k B)ᶜ ↔ z ∈ boundary Bᶜ := by
  have hk_not : k ∉ B := fun h ↦ by have := hle k h; omega
  simp only [mem_boundary_iff, Set.mem_compl_iff, Set.mem_insert_iff]
  have hzk : z ≠ k := by omega
  have hz1 : z + 1 ≠ k := by omega
  have hzm : z - 1 ≠ k := by omega
  simp [hzk, hz1, hzm]

private lemma not_mem_boundary_compl_insert_of_gt {B : Set ℕ} {k z : ℕ}
    (hle : ∀ w ∈ B, (w : ℤ) ≤ (k : ℤ) - 1) (hz : k + 1 < z) :
    z ∉ boundary (insert k B)ᶜ ∧ z ∉ boundary Bᶜ := by
  simp only [mem_boundary_iff, Set.mem_compl_iff, Set.mem_insert_iff, not_and, not_not]
  constructor
  · intro _ hbd
    rcases hbd with rfl | hpred | hsucc
    · omega
    · rcases hpred with hpk | hmem <;> [omega; exact absurd (hle (z - 1) hmem) (by omega)]
    · rcases hsucc with hsk | hmem <;> [omega; exact absurd (hle (z + 1) hmem) (by omega)]
  · intro _ hbd
    rcases hbd with rfl | hpred | hsucc
    · omega
    · exact absurd (hle (z - 1) hpred) (by omega)
    · exact absurd (hle (z + 1) hsucc) (by omega)

private lemma boundary_compl_insert_pred_mem {B : Set ℕ} {k : ℕ} (hk2 : 2 ≤ k)
    (hle : ∀ z ∈ B, (z : ℤ) ≤ (k : ℤ) - 1) (hk1 : k - 1 ∈ B) :
    boundary (insert k B)ᶜ = insert (k + 1) (boundary Bᶜ \ {k}) ∧ k ∈ boundary Bᶜ := by
  have hk_not_B : k ∉ B := fun h ↦ by have := hle k h; omega
  have hk_bd : k ∈ boundary Bᶜ := by
    refine ⟨fun h ↦ hk_not_B h, Or.inr (Or.inl ?_)⟩
    simpa [Set.mem_compl_iff] using hk1
  refine ⟨?_, hk_bd⟩
  ext z
  rcases lt_trichotomy z (k - 1) with hz_lt | rfl | hz_gt
  · have hiff := mem_boundary_compl_insert_of_lt hle (z := z) (by omega)
    have hzk : z ≠ k := by omega
    have hzk1 : z ≠ k + 1 := by omega
    simp [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, hzk, hzk1, hiff]
  · simp [mem_boundary_iff, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff, hk1, show k - 1 ≠ k + 1 by omega, show k - 1 ≠ k by omega]
  · have hkz : k ≤ z := by omega
    rcases eq_or_lt_of_le hkz with rfl | hz_gt'
    · simp [mem_boundary_iff, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff]
    · have hk1z : k + 1 ≤ z := by omega
      rcases eq_or_lt_of_le hk1z with rfl | hz_gt2
      · have hk1_not_B : k + 1 ∉ B := fun h ↦ by have := hle (k + 1) h; omega
        simp [mem_boundary_iff, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_sdiff,
          Set.mem_singleton_iff, hk1_not_B, show k + 1 - 1 = k by omega]
      · have ⟨h1, h2⟩ := not_mem_boundary_compl_insert_of_gt hle hz_gt2
        have hne : z ≠ k + 1 := by omega
        simp [Set.mem_insert_iff, Set.mem_sdiff, h1, h2, hne]

private lemma per_compl_insert_pred_mem {B : Set ℕ} {k : ℕ} (hk2 : 2 ≤ k)
    (hle : ∀ z ∈ B, (z : ℤ) ≤ (k : ℤ) - 1) (hk1 : k - 1 ∈ B) :
    per (insert k B)ᶜ = 1 + per Bᶜ := by
  have hBfin : B.Finite := finite_of_le_int hle
  have hBcompl_fin : (boundary Bᶜ).Finite := boundary_compl_finite_of_finite hBfin
  obtain ⟨hbd_eq, hk_bd⟩ := boundary_compl_insert_pred_mem hk2 hle hk1
  let S : Set ℕ := boundary Bᶜ \ {k}
  have hSfin : S.Finite := hBcompl_fin.subset Set.sdiff_subset
  have hk_not_S : k ∉ S := fun h ↦ h.2 rfl
  have hk1_not_S : k + 1 ∉ S := by
    rintro ⟨⟨_, hbd⟩, _⟩
    rcases hbd with h0 | hpred | hsucc
    · omega
    · simp only [Set.mem_compl_iff, not_not] at hpred
      have := hle k (by simpa using hpred)
      omega
    · simp only [Set.mem_compl_iff, not_not] at hsucc
      have := hle (k + 2) (by simpa using hsucc)
      omega
  have hB_eq : insert k S = boundary Bᶜ :=
    Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hk_bd)
  have hperB : per Bᶜ = (k : ℕ∞) + vol S := by
    rw [per_def, ← hB_eq, vol_insert_of_not_mem hSfin hk_not_S]
  have hperA : per (insert k B)ᶜ = 1 + ((k : ℕ∞) + vol S) := by
    rw [per_def, hbd_eq, vol_insert_of_not_mem hSfin hk1_not_S, Nat.cast_add, Nat.cast_one]
    ac_rfl
  rw [hperA, hperB]

private lemma boundary_compl_insert_pred_not_mem {B : Set ℕ} {k : ℕ} (hk2 : 2 ≤ k)
    (hle : ∀ z ∈ B, (z : ℤ) ≤ (k : ℤ) - 2) (hk2_mem : k - 2 ∈ B) :
    boundary (insert k B)ᶜ = insert (k + 1) (boundary Bᶜ) ∧ k + 1 ∉ boundary Bᶜ := by
  have hle1 : ∀ w ∈ B, (w : ℤ) ≤ (k : ℤ) - 1 := fun w hw ↦ (hle w hw).trans (by omega)
  have hk1_not_B : k - 1 ∉ B := fun h ↦ by have := hle (k - 1) h; omega
  have hk_not_B : k ∉ B := fun h ↦ by have := hle k h; omega
  have hk1_not_B' : k + 1 ∉ B := fun h ↦ by have := hle (k + 1) h; omega
  have hk2_not_B : k + 2 ∉ B := fun h ↦ by have := hle (k + 2) h; omega
  have hk1_not_bd : k + 1 ∉ boundary Bᶜ := by
    simp [mem_boundary_iff, Set.mem_compl_iff, hk_not_B, hk2_not_B]
  refine ⟨?_, hk1_not_bd⟩
  ext z
  rcases lt_trichotomy z (k - 1) with hz_lt | rfl | hz_gt
  · have hiff := mem_boundary_compl_insert_of_lt hle1 (z := z) (by omega)
    have hzk1 : z ≠ k + 1 := by omega
    simp [Set.mem_insert_iff, hzk1, hiff]
  · have hsub : k - 1 - 1 = k - 2 := by omega
    have hadd : k - 1 + 1 = k := by omega
    simp [mem_boundary_iff, Set.mem_compl_iff, Set.mem_insert_iff,
      hk1_not_B, hk2_mem, hsub, hadd, show k - 1 ≠ k by omega, show k - 1 ≠ k + 1 by omega]
  · have hkz : k ≤ z := by omega
    rcases eq_or_lt_of_le hkz with rfl | hz_gt'
    · simp [mem_boundary_iff, Set.mem_compl_iff, Set.mem_insert_iff,
        hk_not_B, hk1_not_B, hk1_not_B', show k ≠ 0 by omega]
    · have hk1z : k + 1 ≤ z := by omega
      rcases eq_or_lt_of_le hk1z with rfl | hz_gt2
      · simp [mem_boundary_iff, Set.mem_compl_iff, Set.mem_insert_iff,
          hk1_not_B', show k + 1 - 1 = k by omega]
      · have ⟨h1, h2⟩ := not_mem_boundary_compl_insert_of_gt hle1 hz_gt2
        have hne : z ≠ k + 1 := by omega
        simp [Set.mem_insert_iff, h1, h2, hne]

private lemma per_compl_insert_pred_not_mem {B : Set ℕ} {k : ℕ} (hk2 : 2 ≤ k)
    (hle : ∀ z ∈ B, (z : ℤ) ≤ (k : ℤ) - 2) (hk2_mem : k - 2 ∈ B) :
    per (insert k B)ᶜ = (k + 1 : ℕ∞) + per Bᶜ := by
  have hBfin : B.Finite := finite_of_le_int hle
  have hBcompl_fin : (boundary Bᶜ).Finite := boundary_compl_finite_of_finite hBfin
  obtain ⟨hbd_eq, hk1_not⟩ := boundary_compl_insert_pred_not_mem hk2 hle hk2_mem
  rw [per_def, hbd_eq]
  simpa [Nat.cast_add, per_def] using vol_insert_of_not_mem hBcompl_fin hk1_not

private lemma boundary_compl_insert_neither {B : Set ℕ} {k : ℕ} (hk2 : 2 ≤ k)
    (hle : ∀ z ∈ B, (z : ℤ) ≤ (k : ℤ) - 3) :
    boundary (insert k B)ᶜ = insert (k + 1) (insert (k - 1) (boundary Bᶜ)) ∧
      k - 1 ∉ boundary Bᶜ ∧ k + 1 ∉ insert (k - 1) (boundary Bᶜ) := by
  have hle1 : ∀ w ∈ B, (w : ℤ) ≤ (k : ℤ) - 1 := fun w hw ↦ (hle w hw).trans (by omega)
  have hk2_not_B : k - 2 ∉ B := fun h ↦ by have := hle (k - 2) h; omega
  have hk1_not_B : k - 1 ∉ B := fun h ↦ by have := hle (k - 1) h; omega
  have hk_not_B : k ∉ B := fun h ↦ by have := hle k h; omega
  have hk1_not_B' : k + 1 ∉ B := fun h ↦ by have := hle (k + 1) h; omega
  have hk2p_not_B : k + 2 ∉ B := fun h ↦ by have := hle (k + 2) h; omega
  have hsub : k - 1 - 1 = k - 2 := by omega
  have hadd : k - 1 + 1 = k := by omega
  have hk1m_not_bd : k - 1 ∉ boundary Bᶜ := by
    simp [mem_boundary_iff, Set.mem_compl_iff, hk2_not_B, hk_not_B, hsub, hadd,
      show k - 1 ≠ 0 by omega]
  have hk1p_not_bd : k + 1 ∉ insert (k - 1) (boundary Bᶜ) := by
    simp [Set.mem_insert_iff, mem_boundary_iff, Set.mem_compl_iff, hk_not_B, hk2p_not_B,
      show k + 1 ≠ k - 1 by omega]
  refine ⟨?_, hk1m_not_bd, hk1p_not_bd⟩
  ext z
  rcases lt_trichotomy z (k - 1) with hz_lt | rfl | hz_gt
  · have hiff := mem_boundary_compl_insert_of_lt hle1 (z := z) (by omega)
    have hzk1 : z ≠ k + 1 := by omega
    have hzkm1 : z ≠ k - 1 := by omega
    simp [Set.mem_insert_iff, hzk1, hzkm1, hiff]
  · simp [mem_boundary_iff, Set.mem_compl_iff, Set.mem_insert_iff,
      hk1_not_B, hadd, show k - 1 ≠ k by omega, show k - 1 ≠ k + 1 by omega]
  · have hkz : k ≤ z := by omega
    rcases eq_or_lt_of_le hkz with rfl | hz_gt'
    · simp [mem_boundary_iff, Set.mem_compl_iff, Set.mem_insert_iff,
        hk_not_B, hk1_not_B, hk1_not_B', show k ≠ k - 1 by omega, show k ≠ 0 by omega]
    · have hk1z : k + 1 ≤ z := by omega
      rcases eq_or_lt_of_le hk1z with rfl | hz_gt2
      · simp [mem_boundary_iff, Set.mem_compl_iff, Set.mem_insert_iff,
          hk1_not_B', show k + 1 - 1 = k by omega]
      · have ⟨h1, h2⟩ := not_mem_boundary_compl_insert_of_gt hle1 hz_gt2
        have hne1 : z ≠ k + 1 := by omega
        have hne2 : z ≠ k - 1 := by omega
        simp [Set.mem_insert_iff, h1, h2, hne1, hne2]

private lemma per_compl_insert_neither {B : Set ℕ} {k : ℕ} (hk2 : 2 ≤ k)
    (hle : ∀ z ∈ B, (z : ℤ) ≤ (k : ℤ) - 3) :
    per (insert k B)ᶜ = (k + 1 : ℕ∞) + ((k - 1 : ℕ∞) + per Bᶜ) := by
  have hBfin : B.Finite := finite_of_le_int hle
  have hBcompl_fin : (boundary Bᶜ).Finite := boundary_compl_finite_of_finite hBfin
  obtain ⟨hbd_eq, hm_not, hp_not⟩ := boundary_compl_insert_neither hk2 hle
  have hsub : ((k - 1 : ℕ) : ℕ∞) = (k : ℕ∞) - 1 := by
    cases k with
    | zero => omega
    | succ m => simp
  rw [per_def, hbd_eq, vol_insert_of_not_mem (hBcompl_fin.insert (k - 1)) hp_not,
    vol_insert_of_not_mem hBcompl_fin hm_not, hsub, ← per_def]
  push_cast
  rfl

private lemma partition_sigma_insert {A : Set ℕ} {k : ℕ} (hk2 : 2 ≤ k)
    (hle : ∀ z ∈ A, (z : ℤ) ≤ k) (hkA : k ∈ A) :
    let B := A \ {k}
    (∀ z ∈ B, (z : ℤ) ≤ (k : ℤ) - 1) ∧ A = insert k B ∧ k ∉ B ∧
    ((k - 1 ∈ B) ∨ (k - 1 ∉ B ∧ k - 2 ∈ B) ∨ (∀ z ∈ B, (z : ℤ) ≤ (k : ℤ) - 3)) := by
  intro B
  have hBle : ∀ z ∈ B, (z : ℤ) ≤ (k : ℤ) - 1 := fun z ⟨hzA, hzk⟩ ↦ by
    have := hle z hzA
    have hne : z ≠ k := fun h ↦ hzk (Set.mem_singleton_iff.mpr h)
    omega
  have hA_eq : A = insert k B := by
    ext z
    simp only [B, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    by_cases h : z = k <;> simp [h, hkA]
  refine ⟨hBle, hA_eq, fun hkB ↦ hkB.2 rfl, ?_⟩
  by_cases hk1 : k - 1 ∈ B
  · exact Or.inl hk1
  · by_cases hk2m : k - 2 ∈ B
    · exact Or.inr (Or.inl ⟨hk1, hk2m⟩)
    · right; right
      intro z hzB
      have hz1 := hBle z hzB
      have hne1 : z ≠ k - 1 := fun h ↦ hk1 (h ▸ hzB)
      have hne2 : z ≠ k - 2 := fun h ↦ hk2m (h ▸ hzB)
      omega

private lemma boundedMinComplPerMax_rec_sub {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    boundedMinComplPerMax n k - ((k + 1 : ℕ) : ℕ∞) =
      min ((k - 1 : ℕ∞) + boundedMinComplPer ((n : ℤ) - k) ((k : ℤ) - 3))
        (min (boundedMinComplPerMax ((n : ℤ) - k) ((k : ℤ) - 2))
          (boundedMinComplPerMax ((n : ℤ) - k) ((k : ℤ) - 1) - (k : ℕ∞))) := by
  have hk_cast1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have hk_cast2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
  have hnk_cast : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by omega
  have hsub_cast : ((k - 1 : ℕ) : ℕ∞) = (k : ℕ∞) - 1 := by
    cases k with
    | zero => omega
    | succ m => simp
  have hk_add : ((k - 1 : ℕ) + 1 : ℕ∞) = (k : ℕ∞) := by
    exact_mod_cast Nat.sub_add_cancel (le_trans (Nat.le_succ 1) hk2)
  have h_k_le : (k : ℕ∞) ≤ boundedMinComplPerMax ((n : ℤ) - k) ((k : ℤ) - 1) := by
    have hpos := le_boundedMinComplPerMax_of_pos (Nat.sub_pos_of_lt hkn)
      (show 1 ≤ k - 1 by omega)
    rw [← hnk_cast, ← hk_cast1, ← hk_add]
    exact hpos
  refine le_antisymm ?_ ?_
  · rw [tsub_le_iff_left, enat_natCast_add_min, enat_natCast_add_min]
    refine le_min ?_ (le_min ?_ ?_)
    · rw [← add_assoc, boundedMinComplPer_def]
      have hsub_lhs : ((k + 1 : ℕ) : ℕ∞) + (k - 1 : ℕ∞) = ((2 * k : ℕ) : ℕ∞) := by
        rw [← hsub_cast, ← Nat.cast_add]
        exact_mod_cast (by omega : k + 1 + (k - 1) = 2 * k)
      rw [hsub_lhs, enat_natCast_add_iInf]
      refine le_iInf fun B ↦ ?_
      rw [enat_natCast_add_iInf]
      refine le_iInf fun hle ↦ ?_
      rw [enat_natCast_add_iInf]
      refine le_iInf fun hvol ↦ ?_
      have hBfin : B.Finite := finite_of_le_int hle
      have hkB : k ∉ B := fun h ↦ by have := hle k h; omega
      have hAle : ∀ z ∈ insert k B, (z : ℤ) ≤ k := by
        rintro z (rfl | hzB)
        · exact le_rfl
        · exact (hle z hzB).trans (by omega)
      have hkA : (k : ℤ) ∈ ((↑) : ℕ → ℤ) '' insert k B := ⟨k, Or.inl rfl, rfl⟩
      have hAvol : volEqInt (insert k B) n := (volEqInt_insert_iff hBfin hkB n).mpr hvol
      have hper : per (insert k B)ᶜ = ((k + 1 : ℕ) : ℕ∞) + ((k - 1 : ℕ∞) + per Bᶜ) := by
        simpa [Nat.cast_add] using per_compl_insert_neither hk2 hle
      rw [← add_assoc, hsub_lhs] at hper
      rw [← hper, boundedMinComplPerMax_def]
      exact iInf_le_of_le (insert k B)
        (iInf_le_of_le hAle (iInf_le_of_le hkA (iInf_le_of_le hAvol le_rfl)))
    · rw [boundedMinComplPerMax_def ((n : ℤ) - k), enat_natCast_add_iInf]
      refine le_iInf fun B ↦ ?_
      rw [enat_natCast_add_iInf]
      refine le_iInf fun hle ↦ ?_
      rw [enat_natCast_add_iInf]
      refine le_iInf fun hk2B ↦ ?_
      rw [enat_natCast_add_iInf]
      refine le_iInf fun hvol ↦ ?_
      have hk2_mem : k - 2 ∈ B := by
        rcases hk2B with ⟨a, ha, ha2⟩
        have : a = k - 2 := by omega
        rwa [← this]
      have hBfin : B.Finite := finite_of_le_int hle
      have hkB : k ∉ B := fun h ↦ by have := hle k h; omega
      have hAle : ∀ z ∈ insert k B, (z : ℤ) ≤ k := by
        rintro z (rfl | hzB)
        · exact le_rfl
        · exact (hle z hzB).trans (by omega)
      have hkA : (k : ℤ) ∈ ((↑) : ℕ → ℤ) '' insert k B := ⟨k, Or.inl rfl, rfl⟩
      have hAvol : volEqInt (insert k B) n := (volEqInt_insert_iff hBfin hkB n).mpr hvol
      have hper : per (insert k B)ᶜ = ((k + 1 : ℕ) : ℕ∞) + per Bᶜ := by
        simpa [Nat.cast_add] using per_compl_insert_pred_not_mem hk2 hle hk2_mem
      rw [← hper, boundedMinComplPerMax_def]
      exact iInf_le_of_le (insert k B)
        (iInf_le_of_le hAle (iInf_le_of_le hkA (iInf_le_of_le hAvol le_rfl)))
    · have hcancel_k :
          ((k + 1 : ℕ) : ℕ∞) + (boundedMinComplPerMax ((n : ℤ) - k) ((k : ℤ) - 1) - (k : ℕ∞)) =
            ((1 : ℕ) : ℕ∞) + boundedMinComplPerMax ((n : ℤ) - k) ((k : ℤ) - 1) := by
        calc
          ((k + 1 : ℕ) : ℕ∞) +
              (boundedMinComplPerMax ((n : ℤ) - k) ((k : ℤ) - 1) - (k : ℕ∞))
            = 1 + ((k : ℕ∞) + (boundedMinComplPerMax ((n : ℤ) - k) ((k : ℤ) - 1) - (k : ℕ∞))) := by
              rw [Nat.cast_add, Nat.cast_one]
              ac_rfl
          _ = ((1 : ℕ) : ℕ∞) + boundedMinComplPerMax ((n : ℤ) - k) ((k : ℤ) - 1) := by
              rw [enat_add_tsub_cancel_of_le h_k_le, Nat.cast_one]
      rw [hcancel_k, boundedMinComplPerMax_def ((n : ℤ) - k), enat_natCast_add_iInf (a := 1)]
      refine le_iInf fun B ↦ ?_
      rw [enat_natCast_add_iInf (a := 1)]
      refine le_iInf fun hle ↦ ?_
      rw [enat_natCast_add_iInf (a := 1)]
      refine le_iInf fun hk1B ↦ ?_
      rw [enat_natCast_add_iInf (a := 1)]
      refine le_iInf fun hvol ↦ ?_
      have hk1_mem : k - 1 ∈ B := by
        rcases hk1B with ⟨a, ha, ha1⟩
        have : a = k - 1 := by omega
        rwa [← this]
      have hBfin : B.Finite := finite_of_le_int hle
      have hkB : k ∉ B := fun h ↦ by have := hle k h; omega
      have hAle : ∀ z ∈ insert k B, (z : ℤ) ≤ k := by
        rintro z (rfl | hzB)
        · exact le_rfl
        · exact (hle z hzB).trans (by omega)
      have hkA : (k : ℤ) ∈ ((↑) : ℕ → ℤ) '' insert k B := ⟨k, Or.inl rfl, rfl⟩
      have hAvol : volEqInt (insert k B) n := (volEqInt_insert_iff hBfin hkB n).mpr hvol
      have hper : per (insert k B)ᶜ = ((1 : ℕ) : ℕ∞) + per Bᶜ := by
        simpa [Nat.cast_one] using per_compl_insert_pred_mem hk2 hle hk1_mem
      rw [← hper, boundedMinComplPerMax_def]
      exact iInf_le_of_le (insert k B)
        (iInf_le_of_le hAle (iInf_le_of_le hkA (iInf_le_of_le hAvol le_rfl)))
  · rw [boundedMinComplPerMax_def]
    refine enat_le_sub_of_add_le ?_
    refine le_iInf₂ fun A hle ↦ le_iInf₂ fun hkA hvol ↦ ?_
    have hk_mem : k ∈ A := by
      rcases hkA with ⟨a, ha, hak⟩
      have : a = k := by omega
      rwa [← this]
    obtain ⟨hBle, hA_eq, hk_not_B, hcases⟩ := partition_sigma_insert hk2 hle hk_mem
    set B := A \ {k}
    have hBfin : B.Finite := finite_of_le_int hBle
    have hBvol : volEqInt B ((n : ℤ) - k) := by
      rw [← volEqInt_insert_iff hBfin hk_not_B n, ← hA_eq]
      exact hvol
    rw [hA_eq]
    rcases hcases with hk1B | ⟨hk1_not, hk2B⟩ | hB3
    · have hright : boundedMinComplPerMax ((n : ℤ) - k) ((k : ℤ) - 1) ≤ per Bᶜ := by
        rw [boundedMinComplPerMax_def]
        exact iInf_le_of_le B
          (iInf_le_of_le hBle
            (iInf_le_of_le ⟨k - 1, hk1B, hk_cast1⟩ (iInf_le_of_le hBvol le_rfl)))
      have hcancel_k : ((k + 1 : ℕ) : ℕ∞) +
          (boundedMinComplPerMax ((n : ℤ) - k) ((k : ℤ) - 1) - (k : ℕ∞)) =
          1 + boundedMinComplPerMax ((n : ℤ) - k) ((k : ℤ) - 1) := by
        calc
          ((k + 1 : ℕ) : ℕ∞) +
              (boundedMinComplPerMax ((n : ℤ) - k) ((k : ℤ) - 1) - (k : ℕ∞))
            = 1 + ((k : ℕ∞) +
                (boundedMinComplPerMax ((n : ℤ) - k) ((k : ℤ) - 1) - (k : ℕ∞))) := by
              rw [Nat.cast_add, Nat.cast_one]
              ac_rfl
          _ = 1 + boundedMinComplPerMax ((n : ℤ) - k) ((k : ℤ) - 1) := by
              rw [enat_add_tsub_cancel_of_le h_k_le]
      rw [per_compl_insert_pred_mem hk2 hBle hk1B]
      calc
        ((k + 1 : ℕ) : ℕ∞) + min ((k - 1 : ℕ∞) + boundedMinComplPer ((n : ℤ) - k) ((k : ℤ) - 3))
            (min (boundedMinComplPerMax ((n : ℤ) - k) ((k : ℤ) - 2))
              (boundedMinComplPerMax ((n : ℤ) - k) ((k : ℤ) - 1) - (k : ℕ∞)))
          ≤ ((k + 1 : ℕ) : ℕ∞) +
              (boundedMinComplPerMax ((n : ℤ) - k) ((k : ℤ) - 1) - (k : ℕ∞)) :=
            add_le_add_right (min_le_of_right_le (min_le_of_right_le le_rfl)) _
        _ = 1 + boundedMinComplPerMax ((n : ℤ) - k) ((k : ℤ) - 1) := hcancel_k
        _ ≤ 1 + per Bᶜ := add_le_add_right hright 1
    · have hBle2 : ∀ z ∈ B, (z : ℤ) ≤ (k : ℤ) - 2 := fun z hz ↦ by
        have := hBle z hz
        have hne : z ≠ k - 1 := fun h ↦ hk1_not (h ▸ hz)
        omega
      have hmid : boundedMinComplPerMax ((n : ℤ) - k) ((k : ℤ) - 2) ≤ per Bᶜ := by
        rw [boundedMinComplPerMax_def]
        exact iInf_le_of_le B
          (iInf_le_of_le hBle2
            (iInf_le_of_le ⟨k - 2, hk2B, hk_cast2⟩ (iInf_le_of_le hBvol le_rfl)))
      rw [per_compl_insert_pred_not_mem hk2 hBle2 hk2B,
        show (k + 1 : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) from by push_cast; rfl]
      exact add_le_add_right (min_le_of_right_le (min_le_of_left_le hmid)) _
    · have hleft : boundedMinComplPer ((n : ℤ) - k) ((k : ℤ) - 3) ≤ per Bᶜ := by
        rw [boundedMinComplPer_def]
        exact iInf_le_of_le B (iInf_le_of_le hB3 (iInf_le_of_le hBvol le_rfl))
      rw [per_compl_insert_neither hk2 hB3,
        show (k + 1 : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) from by push_cast; rfl]
      exact add_le_add_right (min_le_of_left_le (add_le_add_right hleft (k - 1 : ℕ∞))) _

/-- Recurrence relation for `σ(n; k)` valid for `n ≥ 2` and `2 ≤ k < n`. -/
theorem boundedMinComplPerMax_rec {n k : ℕ} (hn : 2 ≤ n) (hk2 : 2 ≤ k) (hkn : k < n) :
    boundedMinComplPerMax n k =
      (k + 1 : ℕ∞) + min ((k - 1 : ℕ∞) + boundedMinComplPer ((n : ℤ) - k) ((k : ℤ) - 3))
        (min (boundedMinComplPerMax ((n : ℤ) - k) ((k : ℤ) - 2))
          (boundedMinComplPerMax ((n : ℤ) - k) ((k : ℤ) - 1) - (k : ℕ∞))) := by
  have h1n : 1 ≤ n := le_trans (Nat.le_succ 1) hn
  have h1k : 1 ≤ k := le_trans (Nat.le_succ 1) hk2
  have h_lb : ((k + 1 : ℕ) : ℕ∞) ≤ boundedMinComplPerMax n k := by
    simpa [Nat.cast_add] using le_boundedMinComplPerMax_of_pos h1n h1k
  have hsub := boundedMinComplPerMax_rec_sub hk2 hkn
  have hcancel : ((k + 1 : ℕ) : ℕ∞) + (boundedMinComplPerMax n k - ((k + 1 : ℕ) : ℕ∞)) =
      boundedMinComplPerMax n k :=
    enat_add_tsub_cancel_of_le h_lb
  have hcast : ((k + 1 : ℕ) : ℕ∞) = (k + 1 : ℕ∞) := by push_cast; rfl
  rw [← hcancel, hsub, hcast]

/-- Counterexample witness at `n = 5`, `k = 4`, `t = 3` (`2 ≤ n`, `2 ≤ k < n`, `t ≠ k`) showing
that replacing `k - 3` by `t - 3` in the recurrence for `σ(n; k)` evaluates to `⊤`, whereas
`boundedMinComplPerMax 5 4 = 10`. -/
theorem boundedMinComplPerMax_rec_literal_t_counterexample :
    boundedMinComplPerMax 5 4 = (10 : ℕ∞) ∧
      boundedMinComplPerMax 5 4 ≠
        ((4 : ℕ) + 1 : ℕ∞) +
          min (((4 : ℕ) - 1 : ℕ∞) + boundedMinComplPer ((5 : ℤ) - 4) ((3 : ℤ) - 3))
            (min (boundedMinComplPerMax ((5 : ℤ) - 4) ((4 : ℤ) - 2))
              (boundedMinComplPerMax ((5 : ℤ) - 4) ((4 : ℤ) - 1) - ((4 : ℕ) : ℕ∞))) := by
  have h12 : boundedMinComplPerMax 1 2 = ⊤ :=
    boundedMinComplPerMax_eq_top_of_lt (n := 1) (k := 2) (by omega) (by omega)
  have h13 : boundedMinComplPerMax 1 3 = ⊤ :=
    boundedMinComplPerMax_eq_top_of_lt (n := 1) (k := 3) (by omega) (by omega)
  have h11 : boundedMinComplPer 1 1 = (2 : ℕ∞) := by
    have h := boundedMinComplPer_eq_minComplPer_of_le (n := 1) (k := 1) le_rfl
    simpa [minComplPer_one] using h
  have h10 : boundedMinComplPer 1 0 = ⊤ := by
    rw [boundedMinComplPer_def]
    refine le_antisymm le_top (le_iInf₂ fun A hle ↦ le_iInf fun hvol ↦ ?_)
    have hsub : A ⊆ ({0} : Set ℕ) := fun z hz ↦ by
      have := hle z hz
      simp only [Set.mem_singleton_iff]
      omega
    have hv0 : vol A ≤ 0 := by simpa [vol_singleton] using vol_mono hsub
    rcases hvol with ⟨m, hm, hvm⟩
    have hm1 : m = 1 := by omega
    subst hm1
    rw [hvm] at hv0
    exact absurd hv0 (by decide)
  have hrec := boundedMinComplPerMax_rec (n := 5) (k := 4) (by omega) (by omega) (by omega)
  norm_num [h11, h12, h13] at hrec
  refine ⟨hrec, ?_⟩
  norm_num [hrec, h10, h12, h13]

end

end Papers.arxiv_1202_1331
