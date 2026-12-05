module

public import Papers.arxiv_1202_1331.Basic
public import Papers.arxiv_1202_1331.Triangular

/-!
# Direct Recurrences and Bounded Lower Estimates

Lean 4 (`v4.36.0-rc2`, standard Lean axioms) formalization of the direct recurrences relating $P(n)$
and $Q(n)$, the triangular-ceiling crude lower bounds, and the bounded helper lower estimates from
Patrick Devlin, *"Integer Subsets with High Volume and Low Perimeter"*, `arXiv:1202.1331`
(`2012-02-06`, unversioned source metadata, Public Domain;
`Integer_Subsets_with_High_Volume_and_Low_Perimeter.tex`, Sections 5,
6, and 7).

## Main declarations

* **Section 5 direct recurrences**:
  `Papers.arxiv_1202_1331.minPer_eq_iInf_goodRec` and
  `Papers.arxiv_1202_1331.minComplPer_eq_iInf_goodRec`.
* **Section 6 crude triangular lower bounds**:
  `Papers.arxiv_1202_1331.triCeil_le_minPer` and
  `Papers.arxiv_1202_1331.triCeil_add_one_le_minComplPer`.
* **Section 7 bounded helper infeasibility and lower bounds**:
  `Papers.arxiv_1202_1331.boundedMinPer_eq_top_of_lt_triCeil`,
  `Papers.arxiv_1202_1331.boundedMinComplPer_eq_top_of_lt_triCeil`,
  `Papers.arxiv_1202_1331.boundedMinComplPerMax_eq_top_of_lt_triCeil`,
  `Papers.arxiv_1202_1331.helperBound_p_nat`,
  `Papers.arxiv_1202_1331.helperBound_q_nat`,
  `Papers.arxiv_1202_1331.helperBound_p`,
  `Papers.arxiv_1202_1331.helperBound_q`,
  `Papers.arxiv_1202_1331.piBound`, and
  `Papers.arxiv_1202_1331.piBound_real`.

## Source correspondence

Anchored strictly to compiled text before `\end{document}` in
`Integer_Subsets_with_High_Volume_and_Low_Perimeter.tex`
(`arXiv:1202.1331`):

* Section 5, equations `\eqref{PGoodRec}` and `\eqref{QGoodRec}` (lines 270–288):
  `minPer_eq_iInf_goodRec`, `minComplPer_eq_iInf_goodRec`.
* Section 6, Corollary `\ref{crudeLowerBounds}` (lines 303–308):
  `triCeil_le_minPer`, `triCeil_add_one_le_minComplPer`.
* Section 7, Lemma `\ref{infinityBound}` (lines 392–397):
  `boundedMinPer_eq_top_of_lt_triCeil`, `boundedMinComplPer_eq_top_of_lt_triCeil`,
  `boundedMinComplPerMax_eq_top_of_lt_triCeil`.
* Section 7, Lemma `\ref{helperBound}` (lines 399–414):
  `helperBound_p_nat`, `helperBound_q_nat`, `helperBound_p`, `helperBound_q`.
* Section 7, Lemma `\ref{piBound}` (lines 416–437):
  `piBound`, `piBound_real`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_1202_1331

public section

/-! ### 1. Complement Bijection and Boundary Identities on `{0, ..., m}` -/

private lemma vol_le_of_forall_pos_mem {S T : Set ℕ}
    (h : ∀ z : ℕ, 1 ≤ z → z ∈ S → z ∈ T) : vol S ≤ vol T := by
  classical
  rw [vol_def, vol_def]
  refine iSup₂_le fun s hs ↦ ?_
  have hs' : ((s.erase 0 : Finset ℕ) : Set ℕ) ⊆ T := by
    intro z hz
    rw [Finset.mem_coe, Finset.mem_erase] at hz
    exact h z (Nat.pos_of_ne_zero hz.1) (hs hz.2)
  have hsum : ∑ z ∈ s, z = ∑ z ∈ s.erase 0, z := by
    by_cases h0 : 0 ∈ s
    · rw [← Finset.add_sum_erase s (fun z ↦ z) h0, zero_add]
    · rw [Finset.erase_eq_self.mpr h0]
  rw [hsum]
  exact le_iSup₂_of_le (s.erase 0) hs' le_rfl

private lemma vol_eq_of_forall_pos_mem_iff {S T : Set ℕ}
    (h : ∀ z : ℕ, 1 ≤ z → (z ∈ S ↔ z ∈ T)) : vol S = vol T :=
  le_antisymm
    (vol_le_of_forall_pos_mem fun z hz ↦ (h z hz).mp)
    (vol_le_of_forall_pos_mem fun z hz ↦ (h z hz).mpr)

private lemma vol_insert_eq_add_of_not_mem {S : Set ℕ} (hfin : S.Finite) {a : ℕ}
    (ha : a ∉ S) : vol (insert a S) = (a : ℕ∞) + vol S := by
  classical
  let s := hfin.toFinset
  have has : a ∉ s := fun h ↦ ha (hfin.mem_toFinset.mp h)
  have hcoe_ins : ((insert a s : Finset ℕ) : Set ℕ) = insert a S := by
    rw [Finset.coe_insert, hfin.coe_toFinset]
  rw [← hcoe_ins, vol_coe_finset, ← hfin.coe_toFinset, vol_coe_finset, Finset.sum_insert has]
  push_cast
  rfl

private lemma isGreatest_of_vol_eq {A : Set ℕ} {n : ℕ} (hn : 1 ≤ n) (hvol : vol A = n) :
    ∃ m : ℕ, IsGreatest A m := by
  classical
  have hfin : A.Finite :=
    vol_lt_top_iff_finite.mp (by rw [hvol]; exact ENat.natCast_lt_top n)
  have hne : A.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, vol_empty] at hvol
    have hn0 : 0 = n := Nat.cast_injective hvol
    omega
  let s := hfin.toFinset
  have hsne : s.Nonempty := hfin.toFinset_nonempty.mpr hne
  exact ⟨s.max' hsne, hfin.mem_toFinset.mp (Finset.max'_mem s hsne),
    fun z hz ↦ Finset.le_max' s z (hfin.mem_toFinset.mpr hz)⟩

private lemma two_le_max_of_vol_eq {A : Set ℕ} {n m : ℕ} (hn : 2 ≤ n) (hvol : vol A = n)
    (hm : IsGreatest A m) : 2 ≤ m := by
  have htri := (max_le_per_le_vol_le_triangular hm).2.2
  rw [hvol, Nat.cast_le] at htri
  rcases m with _ | _ | k
  · simp at htri; omega
  · simp at htri; omega
  · omega

private lemma triangular_natCast (m : ℕ) :
    ((m * (m + 1) / 2 : ℕ) : ℤ) = (m * (m + 1) / 2 : ℤ) := by
  have h2 : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact Nat.mul_div_cancel' ⟨k * (k + k + 1), by ring⟩
    · exact Nat.mul_div_cancel' ⟨(2 * k + 1) * (k + 1), by ring⟩
  have hz : (2 : ℤ) * ((m * (m + 1) / 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
    exact_mod_cast h2
  omega

private lemma two_le_of_volEqInt_sub {m n : ℕ} {B : Set ℕ} (hn : 2 ≤ n)
    (hvol : volEqInt B ((m * (m + 1) / 2 : ℤ) - n)) : 2 ≤ m := by
  rw [volEqInt_def, ← triangular_natCast m] at hvol
  obtain ⟨r, hr, -⟩ := hvol
  have htri : 2 ≤ m * (m + 1) / 2 := by omega
  rcases m with _ | _ | k
  · simp at htri
  · simp at htri
  · omega

private lemma finite_of_le {m : ℕ} {B : Set ℕ} (hB : ∀ z ∈ B, z ≤ m) : B.Finite :=
  (Finset.finite_toSet (Finset.range (m + 1))).subset fun z hz ↦ by
    simpa [Finset.mem_range, Nat.lt_succ_iff] using hB z hz

private lemma vol_sdiff_Iic_add {m : ℕ} {B : Set ℕ} (hB : ∀ z ∈ B, z ≤ m) :
    vol {z : ℕ | z ≤ m ∧ z ∉ B} + vol B = (m * (m + 1) / 2 : ℕ) := by
  classical
  have hfin : B.Finite := finite_of_le hB
  let sB := hfin.toFinset
  have hsB_sub : sB ⊆ Finset.range (m + 1) := fun z hz ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact hB z (hfin.mem_toFinset.mp hz)
  have hsA_coe : ((Finset.range (m + 1) \ sB : Finset ℕ) : Set ℕ) =
      {z : ℕ | z ≤ m ∧ z ∉ B} := by
    ext z
    simp [sB]
  rw [← hsA_coe, vol_coe_finset, ← hfin.coe_toFinset, vol_coe_finset]
  have hsum : ∑ z ∈ Finset.range (m + 1) \ sB, z + ∑ z ∈ sB, z =
      m * (m + 1) / 2 := by
    rw [Finset.sum_sdiff hsB_sub, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
  exact_mod_cast hsum

private lemma vol_sdiff_Iic_eq {m n : ℕ} {B : Set ℕ} (hB : ∀ z ∈ B, z ≤ m)
    (hvol : volEqInt B ((m * (m + 1) / 2 : ℤ) - n)) :
    vol {z : ℕ | z ≤ m ∧ z ∉ B} = n := by
  rw [volEqInt_def, ← triangular_natCast m] at hvol
  obtain ⟨r, hr, hvolB⟩ := hvol
  have hsum := vol_sdiff_Iic_add hB
  have hfinA : ({z : ℕ | z ≤ m ∧ z ∉ B} : Set ℕ).Finite :=
    finite_of_le fun _ hz ↦ hz.1
  rw [← hfinA.coe_toFinset, vol_coe_finset, hvolB] at hsum
  have hsum_nat : ∑ z ∈ hfinA.toFinset, z + r = m * (m + 1) / 2 := by
    exact_mod_cast hsum
  have hA_eq : ∑ z ∈ hfinA.toFinset, z = n := by omega
  rw [← hfinA.coe_toFinset, vol_coe_finset, hA_eq]

private lemma volEqInt_sdiff_Iic {m n : ℕ} {A : Set ℕ} (hm : IsGreatest A m)
    (hvol : vol A = n) :
    volEqInt {z : ℕ | z ≤ m ∧ z ∉ A} ((m * (m + 1) / 2 : ℤ) - n) := by
  let B : Set ℕ := {z : ℕ | z ≤ m ∧ z ∉ A}
  have hB : ∀ z ∈ B, z ≤ m := fun _ hz ↦ hz.1
  have hA_eq : {z : ℕ | z ≤ m ∧ z ∉ B} = A := by
    ext z
    simp only [B, Set.mem_ofPred_eq, not_and, not_not]
    exact ⟨fun ⟨hzm, hz⟩ ↦ hz hzm, fun hz ↦ ⟨hm.2 hz, fun _ ↦ hz⟩⟩
  have hsum := vol_sdiff_Iic_add hB
  rw [hA_eq, hvol] at hsum
  have hfinB : B.Finite := finite_of_le hB
  have hvolB : vol B = ((∑ z ∈ hfinB.toFinset, z : ℕ) : ℕ∞) := by
    calc
      vol B = vol (hfinB.toFinset : Set ℕ) := by rw [hfinB.coe_toFinset]
      _ = ((∑ z ∈ hfinB.toFinset, z : ℕ) : ℕ∞) := vol_coe_finset _
  rw [hvolB] at hsum
  have hsum_nat : n + ∑ z ∈ hfinB.toFinset, z = m * (m + 1) / 2 := by
    exact_mod_cast hsum
  rw [volEqInt_def, ← triangular_natCast m]
  exact ⟨∑ z ∈ hfinB.toFinset, z, by omega, hvolB⟩

private lemma per_compl_sdiff_Iic {m : ℕ} (hm : 2 ≤ m) {B : Set ℕ}
    (hB : ∀ z ∈ B, z ≤ m - 1) :
    per ({z : ℕ | z ≤ m ∧ z ∉ B}ᶜ) = 1 + ((m : ℕ∞) + per B) := by
  let A : Set ℕ := {z : ℕ | z ≤ m ∧ z ∉ B}
  have hbd_eq : ∀ z : ℕ, 1 ≤ z →
      (z ∈ boundary Aᶜ ↔ z ∈ insert (m + 1) (boundary B)) := by
    intro z hz
    have hmem_compl : ∀ w : ℕ, w ∈ Aᶜ ↔ m < w ∨ w ∈ B := by
      intro w
      simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_not]
      exact ⟨fun h ↦ lt_or_ge m w |>.imp_right (fun hw ↦ h hw),
        fun h hw ↦ h.elim (fun hlt ↦ absurd hw (not_le_of_gt hlt)) id⟩
    rw [mem_boundary_iff, Set.mem_insert_iff, mem_boundary_iff]
    by_cases hgt : m + 1 < z
    · have hz1 : m < z := by omega
      have hz0 : m < z - 1 := by omega
      have hz2 : m < z + 1 := by omega
      have hnotB : z ∉ B := fun h ↦ by have := hB z h; omega
      simp [hmem_compl, hz1, hz0, hz2, hnotB]
      omega
    · by_cases hzm1 : z = m + 1
      · have hm_notB : m ∉ B := fun h ↦ by have := hB m h; omega
        have hm2_notB : m + 2 ∉ B := fun h ↦ by have := hB (m + 2) h; omega
        have hm1_notB : m + 1 ∉ B := fun h ↦ by have := hB (m + 1) h; omega
        rw [hzm1]
        simp [hmem_compl, hm_notB, hm2_notB, hm1_notB]
      · by_cases hzm : z = m
        · have hm_notB : m ∉ B := fun h ↦ by have := hB m h; omega
          rw [hzm]
          simp [hmem_compl, hm_notB]
        · have hz_le : z ≤ m - 1 := by omega
          have hz_lt1 : ¬ m < z := by omega
          have hz_lt0 : ¬ m < z - 1 := by omega
          have hz_lt2 : ¬ m < z + 1 := by omega
          have hz_ne0 : z ≠ 0 := by omega
          have hz_ne_m1 : z ≠ m + 1 := by omega
          simp [hmem_compl, hz_lt1, hz_lt0, hz_lt2, hz_ne0, hz_ne_m1]
  have hm1_not : m + 1 ∉ boundary B := by
    intro hmem
    have := hB (m + 1) (boundary_subset B hmem)
    omega
  have hfin_bd : (boundary B).Finite :=
    (finite_of_le hB).subset (boundary_subset B)
  rw [per_def, vol_eq_of_forall_pos_mem_iff hbd_eq,
    vol_insert_eq_add_of_not_mem hfin_bd hm1_not, ← per_def]
  rw [show ((m + 1 : ℕ) : ℕ∞) = 1 + (m : ℕ∞) by push_cast; ring, add_assoc]

private lemma per_sdiff_Iic_of_mem_pred {m : ℕ} (hm : 2 ≤ m) {B : Set ℕ}
    (hB : ∀ z ∈ B, z ≤ m - 1) (hm1 : m - 1 ∈ B) :
    per {z : ℕ | z ≤ m ∧ z ∉ B} = per Bᶜ := by
  let A : Set ℕ := {z : ℕ | z ≤ m ∧ z ∉ B}
  have hbd_eq : ∀ z : ℕ, 1 ≤ z → (z ∈ boundary A ↔ z ∈ boundary Bᶜ) := by
    intro z hz
    have hmem_A : ∀ w : ℕ, w ≤ m → (w ∈ A ↔ w ∈ Bᶜ) := by
      intro w hw
      simp [A, Set.mem_compl_iff, hw]
    rw [mem_boundary_iff, mem_boundary_iff]
    by_cases hgt : m < z
    · have hz_notA : z ∉ A := fun h ↦ by have := h.1; omega
      have h1 : z - 1 ∈ Bᶜ := fun h ↦ by have := hB (z - 1) h; omega
      have h2 : z + 1 ∈ Bᶜ := fun h ↦ by have := hB (z + 1) h; omega
      have hz0 : z ≠ 0 := by omega
      simp [hz_notA, hz0, h1, h2]
    · by_cases hzm : z = m
      · have hm_notB : m ∉ B := fun h ↦ by have := hB m h; omega
        have hm_A : m ∈ A := ⟨le_rfl, hm_notB⟩
        have hm1_notA : m + 1 ∉ A := fun h ↦ by have := h.1; omega
        have hm_Bc : m ∈ Bᶜ := hm_notB
        have hm1_notBc : m - 1 ∉ Bᶜ := by simpa [Set.mem_compl_iff] using hm1
        rw [hzm]
        simp [hm_A, hm1_notA, hm_Bc, hm1_notBc]
      · have hz_ne0 : z ≠ 0 := by omega
        have hz_le : z ≤ m := by omega
        have hz0_le : z - 1 ≤ m := by omega
        have hz2_le : z + 1 ≤ m := by omega
        simp [hmem_A z hz_le, hmem_A (z - 1) hz0_le, hmem_A (z + 1) hz2_le, hz_ne0]
  rw [per_def, per_def, vol_eq_of_forall_pos_mem_iff hbd_eq]

private lemma per_sdiff_Iic_of_le_sub_two {m : ℕ} (hm : 2 ≤ m) {B : Set ℕ}
    (hB : ∀ z ∈ B, z ≤ m - 2) :
    per {z : ℕ | z ≤ m ∧ z ∉ B} = (m : ℕ∞) + per Bᶜ := by
  let A : Set ℕ := {z : ℕ | z ≤ m ∧ z ∉ B}
  have hbd_eq : ∀ z : ℕ, 1 ≤ z →
      (z ∈ boundary A ↔ z ∈ insert m (boundary Bᶜ)) := by
    intro z hz
    have hmem_A : ∀ w : ℕ, w ≤ m → (w ∈ A ↔ w ∈ Bᶜ) := by
      intro w hw
      simp [A, Set.mem_compl_iff, hw]
    rw [mem_boundary_iff, Set.mem_insert_iff, mem_boundary_iff]
    by_cases hgt : m < z
    · have hz_notA : z ∉ A := fun h ↦ by have := h.1; omega
      have hz_nem : z ≠ m := by omega
      have hz0 : z ≠ 0 := by omega
      have h1 : z - 1 ∈ Bᶜ := fun h ↦ by have := hB (z - 1) h; omega
      have h2 : z + 1 ∈ Bᶜ := fun h ↦ by have := hB (z + 1) h; omega
      simp [hz_notA, hz_nem, hz0, h1, h2]
    · by_cases hzm : z = m
      · have hm_notB : m ∉ B := fun h ↦ by have := hB m h; omega
        have hm_A : m ∈ A := ⟨le_rfl, hm_notB⟩
        have hm1_notA : m + 1 ∉ A := fun h ↦ by have := h.1; omega
        rw [hzm]
        simp [hm_A, hm1_notA]
      · have hz_ne0 : z ≠ 0 := by omega
        have hz_le : z ≤ m := by omega
        have hz0_le : z - 1 ≤ m := by omega
        have hz2_le : z + 1 ≤ m := by omega
        simp [hmem_A z hz_le, hmem_A (z - 1) hz0_le, hmem_A (z + 1) hz2_le, hz_ne0, hzm]
  have hm_not : m ∉ boundary Bᶜ := by
    rw [mem_boundary_iff]
    rintro ⟨-, rfl | h1 | h2⟩
    · omega
    · exact h1 (fun h ↦ by have := hB (m - 1) h; omega)
    · exact h2 (fun h ↦ by have := hB (m + 1) h; omega)
  have hfin_Bc : (boundary Bᶜ).Finite :=
    boundary_compl_finite_of_finite (finite_of_le hB)
  rw [per_def, vol_eq_of_forall_pos_mem_iff hbd_eq,
    vol_insert_eq_add_of_not_mem hfin_Bc hm_not, ← per_def]

/-! ### 2. Section 5 Direct Recurrences -/

/-- Direct recurrence expressing `P(n)` for `n ≥ 2` in terms of `q(m(m+1)/2 - n; m - 2)` and
`σ(m(m+1)/2 - n; m - 1)` over `m ≥ 1`. -/
theorem minPer_eq_iInf_goodRec {n : ℕ} (hn : 2 ≤ n) :
    (minPer n : ℕ∞) =
      ⨅ (m : ℕ) (_ : 1 ≤ m),
        min ((m : ℕ∞) + boundedMinComplPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 2))
          (boundedMinComplPerMax ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 1)) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun m _ ↦ le_min ?_ ?_
    · let S := {B : Set ℕ //
        (∀ z ∈ B, (z : ℤ) ≤ (m : ℤ) - 2) ∧ volEqInt B ((m * (m + 1) / 2 : ℤ) - n)}
      by_cases hne : Nonempty S
      · obtain ⟨⟨B, hB_le, hB_vol⟩, hmin⟩ :=
          ENat.exists_eq_iInf (fun B : S ↦ per B.1ᶜ)
        have hinf_eq :
            boundedMinComplPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 2) = per Bᶜ := by
          rw [boundedMinComplPer_def]
          refine le_antisymm ?_ ?_
          · exact iInf_le_of_le B (iInf_le_of_le hB_le (iInf_le_of_le hB_vol le_rfl))
          · refine le_iInf₂ fun C hC ↦ le_iInf fun hCvol ↦ ?_
            exact hmin ▸ iInf_le (fun X : S ↦ per X.1ᶜ) ⟨C, hC, hCvol⟩
        have hm2 : 2 ≤ m := two_le_of_volEqInt_sub hn hB_vol
        have hB_nat : ∀ z ∈ B, z ≤ m - 2 := fun z hz ↦ by
          have := hB_le z hz
          omega
        have hA_vol : vol {z : ℕ | z ≤ m ∧ z ∉ B} = n :=
          vol_sdiff_Iic_eq (fun z hz ↦ by have := hB_nat z hz; omega) hB_vol
        rw [hinf_eq, ← per_sdiff_Iic_of_le_sub_two hm2 hB_nat]
        exact minPer_le_per hA_vol
      · have htop :
            boundedMinComplPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 2) = ⊤ := by
          rw [boundedMinComplPer_def]
          refine le_antisymm le_top (le_iInf₂ fun B hB ↦ le_iInf fun hvol ↦ ?_)
          exact absurd ⟨⟨B, hB, hvol⟩⟩ hne
        rw [htop, add_top]
        exact le_top
    · rw [boundedMinComplPerMax_def]
      refine le_iInf₂ fun B hB_le ↦ le_iInf₂ fun hm1 hB_vol ↦ ?_
      have hm2 : 2 ≤ m := two_le_of_volEqInt_sub hn hB_vol
      have hB_nat : ∀ z ∈ B, z ≤ m - 1 := fun z hz ↦ by
        have := hB_le z hz
        omega
      have hm1_nat : m - 1 ∈ B := by
        have hcast : ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) := by omega
        rw [hcast] at hm1
        exact Nat.cast_injective.mem_set_image.mp hm1
      have hA_vol : vol {z : ℕ | z ≤ m ∧ z ∉ B} = n :=
        vol_sdiff_Iic_eq (fun z hz ↦ by have := hB_nat z hz; omega) hB_vol
      rw [← per_sdiff_Iic_of_mem_pred hm2 hB_nat hm1_nat]
      exact minPer_le_per hA_vol
  · obtain ⟨A, hvol, hper⟩ := exists_vol_eq_per_eq n
    obtain ⟨m, hm⟩ := isGreatest_of_vol_eq (by omega) hvol
    have hm2 : 2 ≤ m := two_le_max_of_vol_eq hn hvol hm
    have hm1 : 1 ≤ m := by omega
    let B : Set ℕ := {z : ℕ | z ≤ m ∧ z ∉ A}
    have hB_vol : volEqInt B ((m * (m + 1) / 2 : ℤ) - n) :=
      volEqInt_sdiff_Iic hm hvol
    have hB_le1 : ∀ z ∈ B, z ≤ m - 1 := by
      intro z hz
      rcases eq_or_ne z m with rfl | hne
      · exact absurd hm.1 hz.2
      · have := hz.1
        omega
    have hA_eq : {z : ℕ | z ≤ m ∧ z ∉ B} = A := by
      ext z
      simp only [B, Set.mem_ofPred_eq, not_and, not_not]
      exact ⟨fun ⟨hzm, hz⟩ ↦ hz hzm, fun hz ↦ ⟨hm.2 hz, fun _ ↦ hz⟩⟩
    refine iInf₂_le_of_le m hm1 ?_
    by_cases hm1_B : m - 1 ∈ B
    · refine min_le_of_right_le ?_
      rw [boundedMinComplPerMax_def]
      have hB_int : ∀ z ∈ B, (z : ℤ) ≤ (m : ℤ) - 1 := fun z hz ↦ by
        have := hB_le1 z hz
        omega
      have hm1_img : ((m : ℤ) - 1) ∈ ((↑) : ℕ → ℤ) '' B := by
        have hcast : ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) := by omega
        rw [hcast]
        exact Nat.cast_injective.mem_set_image.mpr hm1_B
      refine iInf_le_of_le B (iInf_le_of_le hB_int (iInf_le_of_le hm1_img
        (iInf_le_of_le hB_vol ?_)))
      rw [← per_sdiff_Iic_of_mem_pred hm2 hB_le1 hm1_B, hA_eq, hper]
    · refine min_le_of_left_le ?_
      rw [boundedMinComplPer_def]
      have hB_nat2 : ∀ z ∈ B, z ≤ m - 2 := fun z hz ↦ by
        have := hB_le1 z hz
        rcases eq_or_ne z (m - 1) with rfl | hne
        · exact absurd hz hm1_B
        · omega
      have hB_int2 : ∀ z ∈ B, (z : ℤ) ≤ (m : ℤ) - 2 := fun z hz ↦ by
        have := hB_nat2 z hz
        omega
      have hle_B :
          ⨅ (C : Set ℕ) (_ : ∀ z ∈ C, (z : ℤ) ≤ (m : ℤ) - 2)
            (_ : volEqInt C ((m * (m + 1) / 2 : ℤ) - n)), per Cᶜ ≤ per Bᶜ :=
        iInf_le_of_le B (iInf_le_of_le hB_int2 (iInf_le_of_le hB_vol le_rfl))
      calc
        (m : ℕ∞) +
            ⨅ (C : Set ℕ) (_ : ∀ z ∈ C, (z : ℤ) ≤ (m : ℤ) - 2)
              (_ : volEqInt C ((m * (m + 1) / 2 : ℤ) - n)), per Cᶜ
          ≤ (m : ℕ∞) + per Bᶜ := by gcongr
        _ = (minPer n : ℕ∞) := by
          rw [← per_sdiff_Iic_of_le_sub_two hm2 hB_nat2, hA_eq, hper]

/-- Direct recurrence expressing `Q(n)` for `n ≥ 2` in terms of `p(m(m+1)/2 - n; m - 1)` over
`m ≥ 1`. -/
theorem minComplPer_eq_iInf_goodRec {n : ℕ} (hn : 2 ≤ n) :
    (minComplPer n : ℕ∞) =
      1 + ⨅ (m : ℕ) (_ : 1 ≤ m),
        ((m : ℕ∞) + boundedMinPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 1)) := by
  refine le_antisymm ?_ ?_
  · let M := {m : ℕ // 1 ≤ m}
    have hM : Nonempty M := ⟨⟨1, le_rfl⟩⟩
    obtain ⟨⟨m, hm1⟩, hm_eq⟩ := ENat.exists_eq_iInf (fun m : M ↦
      ((m.1 : ℕ∞) + boundedMinPer ((m.1 * (m.1 + 1) / 2 : ℤ) - n) ((m.1 : ℤ) - 1)))
    have houter : (⨅ (m : ℕ) (_ : 1 ≤ m),
        ((m : ℕ∞) + boundedMinPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 1))) =
        (m : ℕ∞) + boundedMinPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 1) := by
      refine le_antisymm ?_ ?_
      · exact iInf₂_le m hm1
      · refine le_iInf₂ fun k hk ↦ ?_
        exact hm_eq ▸ iInf_le (fun x : M ↦
          ((x.1 : ℕ∞) + boundedMinPer ((x.1 * (x.1 + 1) / 2 : ℤ) - n) ((x.1 : ℤ) - 1))) ⟨k, hk⟩
    rw [houter]
    let S := {B : Set ℕ //
      (∀ z ∈ B, (z : ℤ) ≤ (m : ℤ) - 1) ∧ volEqInt B ((m * (m + 1) / 2 : ℤ) - n)}
    by_cases hne : Nonempty S
    · obtain ⟨⟨B, hB_le, hB_vol⟩, hmin⟩ :=
        ENat.exists_eq_iInf (fun B : S ↦ per B.1)
      have hinf_eq :
          boundedMinPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 1) = per B := by
        rw [boundedMinPer_def]
        refine le_antisymm ?_ ?_
        · exact iInf_le_of_le B (iInf_le_of_le hB_le (iInf_le_of_le hB_vol le_rfl))
        · refine le_iInf₂ fun C hC ↦ le_iInf fun hCvol ↦ ?_
          exact hmin ▸ iInf_le (fun X : S ↦ per X.1) ⟨C, hC, hCvol⟩
      have hm2 : 2 ≤ m := two_le_of_volEqInt_sub hn hB_vol
      have hB_nat : ∀ z ∈ B, z ≤ m - 1 := fun z hz ↦ by
        have := hB_le z hz
        omega
      have hA_vol : vol {z : ℕ | z ≤ m ∧ z ∉ B} = n :=
        vol_sdiff_Iic_eq (fun z hz ↦ by have := hB_nat z hz; omega) hB_vol
      rw [hinf_eq, ← per_compl_sdiff_Iic hm2 hB_nat]
      exact minComplPer_le_per_compl hA_vol
    · have htop :
          boundedMinPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 1) = ⊤ := by
        rw [boundedMinPer_def]
        refine le_antisymm le_top (le_iInf₂ fun B hB ↦ le_iInf fun hvol ↦ ?_)
        exact absurd ⟨⟨B, hB, hvol⟩⟩ hne
      rw [htop, add_top, add_top]
      exact le_top
  · obtain ⟨A, hvol, hper⟩ := exists_vol_eq_per_compl_eq n
    obtain ⟨m, hm⟩ := isGreatest_of_vol_eq (by omega) hvol
    have hm2 : 2 ≤ m := two_le_max_of_vol_eq hn hvol hm
    have hm1 : 1 ≤ m := by omega
    let B : Set ℕ := {z : ℕ | z ≤ m ∧ z ∉ A}
    have hB_vol : volEqInt B ((m * (m + 1) / 2 : ℤ) - n) :=
      volEqInt_sdiff_Iic hm hvol
    have hB_nat : ∀ z ∈ B, z ≤ m - 1 := by
      intro z hz
      rcases eq_or_ne z m with rfl | hne
      · exact absurd hm.1 hz.2
      · have := hz.1
        omega
    have hB_int : ∀ z ∈ B, (z : ℤ) ≤ (m : ℤ) - 1 := fun z hz ↦ by
      have := hB_nat z hz
      omega
    have hA_eq : {z : ℕ | z ≤ m ∧ z ∉ B} = A := by
      ext z
      simp only [B, Set.mem_ofPred_eq, not_and, not_not]
      exact ⟨fun ⟨hzm, hz⟩ ↦ hz hzm, fun hz ↦ ⟨hm.2 hz, fun _ ↦ hz⟩⟩
    have hle_B :
        boundedMinPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 1) ≤ per B := by
      rw [boundedMinPer_def]
      exact iInf_le_of_le B (iInf_le_of_le hB_int (iInf_le_of_le hB_vol le_rfl))
    have hinner :
        (⨅ (k : ℕ) (_ : 1 ≤ k),
          ((k : ℕ∞) + boundedMinPer ((k * (k + 1) / 2 : ℤ) - n) ((k : ℤ) - 1))) ≤
          (m : ℕ∞) + per B := by
      refine iInf₂_le_of_le m hm1 ?_
      gcongr
    calc
      1 + ⨅ (k : ℕ) (_ : 1 ≤ k),
          ((k : ℕ∞) + boundedMinPer ((k * (k + 1) / 2 : ℤ) - n) ((k : ℤ) - 1))
        ≤ 1 + ((m : ℕ∞) + per B) := by gcongr
      _ = per Aᶜ := by rw [← per_compl_sdiff_Iic hm2 hB_nat, hA_eq]
      _ = (minComplPer n : ℕ∞) := hper

/-! ### 3. Section 6 Crude Triangular Lower Bounds -/

/-- Crude triangular lower bound `triCeil n ≤ minPer n` for all `n ≥ 1`. -/
theorem triCeil_le_minPer {n : ℕ} (hn : 1 ≤ n) : triCeil n ≤ minPer n := by
  obtain ⟨A, hvol, hper⟩ := exists_vol_eq_per_eq n
  obtain ⟨m, hm⟩ := isGreatest_of_vol_eq hn hvol
  obtain ⟨hm_per, -, hvol_tri⟩ := max_le_per_le_vol_le_triangular hm
  have hm_le_per : m ≤ minPer n := by
    rw [hper, Nat.cast_le] at hm_per
    exact hm_per
  have hn_le_tri : n ≤ m * (m + 1) / 2 := by
    rw [hvol, Nat.cast_le] at hvol_tri
    exact hvol_tri
  exact (triCeil_le_iff.mpr hn_le_tri).trans hm_le_per

/-- Crude triangular lower bound `triCeil n + 1 ≤ minComplPer n` for all `n ≥ 1`. -/
theorem triCeil_add_one_le_minComplPer {n : ℕ} (hn : 1 ≤ n) :
    triCeil n + 1 ≤ minComplPer n := by
  obtain ⟨A, hvol, hper⟩ := exists_vol_eq_per_compl_eq n
  obtain ⟨m, hm⟩ := isGreatest_of_vol_eq hn hvol
  have hm1_le := max_add_one_le_per_compl hm
  have hvol_tri := (max_le_per_le_vol_le_triangular hm).2.2
  have hm1_le_nat : m + 1 ≤ minComplPer n := by
    rw [hper] at hm1_le
    exact_mod_cast hm1_le
  have hn_le_tri : n ≤ m * (m + 1) / 2 := by
    rw [hvol, Nat.cast_le] at hvol_tri
    exact hvol_tri
  exact (Nat.add_le_add_right (triCeil_le_iff.mpr hn_le_tri) 1).trans hm1_le_nat

/-! ### 4. Section 7 Helper Bounds and `σ` Lower Bound -/

private lemma not_exists_subset_le_vol_eq_of_lt_triCeil {n k : ℕ} (hn : 1 ≤ n)
    (hk : k < triCeil n) :
    ¬ ∃ A : Set ℕ, (∀ z ∈ A, (z : ℤ) ≤ k) ∧ volEqInt A n := by
  rintro ⟨A, hle, hvol⟩
  rw [volEqInt_natCast] at hvol
  obtain ⟨m, hm⟩ := isGreatest_of_vol_eq hn hvol
  have hm_le_k : m ≤ k := by
    have := hle m hm.1
    omega
  have hvol_tri := (max_le_per_le_vol_le_triangular hm).2.2
  rw [hvol, Nat.cast_le] at hvol_tri
  have hn_le_k : n ≤ k * (k + 1) / 2 :=
    hvol_tri.trans (Nat.div_le_div_right (Nat.mul_le_mul hm_le_k (Nat.add_le_add_right hm_le_k 1)))
  have htri_le : triCeil n ≤ k := triCeil_le_iff.mpr hn_le_k
  omega

/-- When `1 ≤ n` and `k < triCeil n`, no subset of `{0, ..., k}` has volume `n`, so
`boundedMinPer n k = ⊤`. -/
theorem boundedMinPer_eq_top_of_lt_triCeil {n k : ℕ} (hn : 1 ≤ n) (hk : k < triCeil n) :
    boundedMinPer (n : ℤ) (k : ℤ) = ⊤ := by
  rw [boundedMinPer_def]
  refine le_antisymm le_top (le_iInf₂ fun A hle ↦ le_iInf fun hvol ↦ ?_)
  exact absurd ⟨A, hle, hvol⟩ (not_exists_subset_le_vol_eq_of_lt_triCeil hn hk)

/-- When `1 ≤ n` and `k < triCeil n`, no subset of `{0, ..., k}` has volume `n`, so
`boundedMinComplPer n k = ⊤`. -/
theorem boundedMinComplPer_eq_top_of_lt_triCeil {n k : ℕ} (hn : 1 ≤ n) (hk : k < triCeil n) :
    boundedMinComplPer (n : ℤ) (k : ℤ) = ⊤ := by
  rw [boundedMinComplPer_def]
  refine le_antisymm le_top (le_iInf₂ fun A hle ↦ le_iInf fun hvol ↦ ?_)
  exact absurd ⟨A, hle, hvol⟩ (not_exists_subset_le_vol_eq_of_lt_triCeil hn hk)

/-- When `1 ≤ n` and `k < triCeil n`, no subset of `{0, ..., k}` containing `k` has volume `n`,
so `boundedMinComplPerMax n k = ⊤`. -/
theorem boundedMinComplPerMax_eq_top_of_lt_triCeil {n k : ℕ} (hn : 1 ≤ n)
    (hk : k < triCeil n) : boundedMinComplPerMax (n : ℤ) (k : ℤ) = ⊤ := by
  rw [boundedMinComplPerMax_def]
  refine le_antisymm le_top (le_iInf₂ fun A hle ↦ le_iInf₂ fun _ hvol ↦ ?_)
  exact absurd ⟨A, hle, hvol⟩ (not_exists_subset_le_vol_eq_of_lt_triCeil hn hk)

private lemma triangular_mono {a b : ℕ} (h : a ≤ b) :
    a * (a + 1) / 2 ≤ b * (b + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1))

private lemma triCeil_succ_triangular (k : ℕ) :
    k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
  have h := Finset.sum_range_succ (fun i ↦ i) (k + 1)
  rw [Finset.sum_range_id, Finset.sum_range_id] at h
  simpa [Nat.add_sub_cancel, mul_comm] using h.symm

private lemma triDeficit_add_triCeil_add_one_le {n m : ℕ} (hm : triCeil n < m) :
    triDeficit n + triCeil n + 1 ≤ m * (m + 1) / 2 - n := by
  have h1 : n + (triDeficit n + triCeil n + 1) = (triCeil n + 1) * (triCeil n + 2) / 2 := by
    calc
      n + (triDeficit n + triCeil n + 1)
        = (n + triDeficit n) + (triCeil n + 1) := by ring
      _ = triCeil n * (triCeil n + 1) / 2 + (triCeil n + 1) := by rw [add_triDeficit n]
      _ = (triCeil n + 1) * (triCeil n + 2) / 2 := triCeil_succ_triangular (triCeil n)
  have h2 : (triCeil n + 1) * (triCeil n + 2) / 2 ≤ m * (m + 1) / 2 :=
    triangular_mono hm
  omega

private lemma one_le_sub_triangular_of_lt {n m : ℕ} (hn : 1 ≤ n) (hm : triCeil n < m) :
    1 ≤ m * (m + 1) / 2 - n := by
  have hpos : 1 ≤ triCeil n := triCeil_pos hn
  have hle : triCeil n ≤ triDeficit n + triCeil n + 1 := by omega
  exact hpos.trans (hle.trans (triDeficit_add_triCeil_add_one_le hm))

private lemma sub_triangular_cast {n m : ℕ} (hm : triCeil n ≤ m) :
    ((m * (m + 1) / 2 - n : ℕ) : ℤ) = (m * (m + 1) / 2 : ℤ) - n := by
  have hn_le : n ≤ m * (m + 1) / 2 :=
    (le_triangular_triCeil n).trans (triangular_mono hm)
  rw [← triangular_natCast m]
  omega

/-- Pure `ℕ∞` lower bound on `m + p(m(m+1)/2 - n; m - 1)` when `1 ≤ n` and `triCeil n < m`. -/
theorem helperBound_p_nat {n m : ℕ} (hn : 1 ≤ n) (hm : triCeil n < m) :
    ((m + triCeil (m * (m + 1) / 2 - n) : ℕ) : ℕ∞) ≤
      (m : ℕ∞) + boundedMinPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 1) := by
  set r := m * (m + 1) / 2 - n
  have hr1 : 1 ≤ r := one_le_sub_triangular_of_lt hn hm
  have hcr : triCeil r ≤ minPer r := triCeil_le_minPer hr1
  have hmin : (minPer r : ℕ∞) ≤
      boundedMinPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 1) := by
    rw [← sub_triangular_cast hm.le]
    exact minPer_le_boundedMinPer r ((m : ℤ) - 1)
  have htri : ((triCeil r : ℕ) : ℕ∞) ≤
      boundedMinPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 1) :=
    (Nat.cast_le.mpr hcr).trans hmin
  push_cast
  gcongr

/-- Pure `ℕ∞` lower bound on `m + q(m(m+1)/2 - n; m - 2)` when `1 ≤ n` and `triCeil n < m`. -/
theorem helperBound_q_nat {n m : ℕ} (hn : 1 ≤ n) (hm : triCeil n < m) :
    ((m + triCeil (m * (m + 1) / 2 - n) + 1 : ℕ) : ℕ∞) ≤
      (m : ℕ∞) + boundedMinComplPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 2) := by
  set r := m * (m + 1) / 2 - n
  have hr1 : 1 ≤ r := one_le_sub_triangular_of_lt hn hm
  have hcr : triCeil r + 1 ≤ minComplPer r := triCeil_add_one_le_minComplPer hr1
  have hmin : (minComplPer r : ℕ∞) ≤
      boundedMinComplPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 2) := by
    rw [← sub_triangular_cast hm.le]
    exact minComplPer_le_boundedMinComplPer r ((m : ℤ) - 2)
  have htri : ((triCeil r + 1 : ℕ) : ℕ∞) ≤
      boundedMinComplPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 2) :=
    (Nat.cast_le.mpr hcr).trans hmin
  calc
    ((m + triCeil r + 1 : ℕ) : ℕ∞) = (m : ℕ∞) + ((triCeil r + 1 : ℕ) : ℕ∞) := by
      push_cast; ring
    _ ≤ (m : ℕ∞) + boundedMinComplPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 2) := by
      gcongr

/-- Real lower bound on `m + p(m(m+1)/2 - n; m - 1)` when finite, for `1 ≤ n` and
`triCeil n < m`. -/
theorem helperBound_p {n m : ℕ} (hn : 1 ≤ n) (hm : triCeil n < m) {v : ℕ}
    (hv : boundedMinPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 1) = v) :
    (triCeil n : ℝ) + Real.sqrt (2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ)) + 1 / 2 ≤
      (m + v : ℝ) := by
  set r := m * (m + 1) / 2 - n
  have hr1 : 1 ≤ r := one_le_sub_triangular_of_lt hn hm
  have hr_ge : triDeficit n + triCeil n + 1 ≤ r := triDeficit_add_triCeil_add_one_le hm
  have hmin_le_v : minPer r ≤ v := by
    have h1 := minPer_le_boundedMinPer r ((m : ℤ) - 1)
    rw [sub_triangular_cast hm.le, hv, Nat.cast_le] at h1
    exact h1
  have hlow := lowerBoundForP_le hr1
  rw [← Real.sqrt_eq_rpow (r : ℝ), ← Real.sqrt_mul' 2 (Nat.cast_pos.mpr hr1).le] at hlow
  have hsqrt_mono :
      Real.sqrt (2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ)) ≤ Real.sqrt (2 * (r : ℝ)) := by
    gcongr
  have hm_real : (triCeil n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hv_real : (minPer r : ℝ) ≤ (v : ℝ) := by exact_mod_cast hmin_le_v
  linarith

/-- Real lower bound on `m + q(m(m+1)/2 - n; m - 2)` when finite, for `1 ≤ n` and
`triCeil n < m`. -/
theorem helperBound_q {n m : ℕ} (hn : 1 ≤ n) (hm : triCeil n < m) {v : ℕ}
    (hv : boundedMinComplPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 2) = v) :
    (triCeil n : ℝ) + Real.sqrt (2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ)) + 3 / 2 ≤
      (m + v : ℝ) := by
  set r := m * (m + 1) / 2 - n
  have hr1 : 1 ≤ r := one_le_sub_triangular_of_lt hn hm
  have hr_ge : triDeficit n + triCeil n + 1 ≤ r := triDeficit_add_triCeil_add_one_le hm
  have hmin_le_v : minComplPer r ≤ v := by
    have h1 := minComplPer_le_boundedMinComplPer r ((m : ℤ) - 2)
    rw [sub_triangular_cast hm.le, hv, Nat.cast_le] at h1
    exact h1
  have hlow := lowerBoundForQ_le hr1
  rw [← Real.sqrt_eq_rpow (r : ℝ), ← Real.sqrt_mul' 2 (Nat.cast_pos.mpr hr1).le] at hlow
  have hsqrt_mono :
      Real.sqrt (2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ)) ≤ Real.sqrt (2 * (r : ℝ)) := by
    gcongr
  have hm_real : (triCeil n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hv_real : (minComplPer r : ℝ) ≤ (v : ℝ) := by exact_mod_cast hmin_le_v
  linarith

private lemma sub_triangular_lt_sum_Ico {n m : ℕ} (hn : 1 ≤ n) (hm : triCeil n ≤ m) :
    m * (m + 1) / 2 - n < ∑ i ∈ Finset.Ico (triCeil n) (m + 1), i := by
  have hadd := Finset.sum_range_add_sum_Ico (fun i ↦ i) (m := triCeil n) (n := m + 1)
    (hm.trans (Nat.le_succ m))
  rw [Finset.sum_range_id, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm (m + 1) m,
    mul_comm (triCeil n) (triCeil n - 1)] at hadd
  have hpred := triangular_pred_lt hn
  have htri_le : n ≤ m * (m + 1) / 2 := (le_triangular_triCeil n).trans (triangular_mono hm)
  omega

/-- Lower bound `2 * triCeil n - 2 ≤ σ(m(m+1)/2 - n; m - 1)` for `1 ≤ n` and `triCeil n ≤ m`. -/
theorem piBound {n m : ℕ} (hn : 1 ≤ n) (hm : triCeil n ≤ m) :
    ((2 * triCeil n - 2 : ℕ) : ℕ∞) ≤
      boundedMinComplPerMax ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 1) := by
  classical
  have hf_pos : 1 ≤ triCeil n := triCeil_pos hn
  rcases eq_or_lt_of_le hf_pos with hf1 | hf2
  · rw [← hf1]
    simp
  · rw [boundedMinComplPerMax_def]
    refine le_iInf₂ fun A hle ↦ le_iInf₂ fun hm1 hvol ↦ ?_
    have hm1_nat : m - 1 ∈ A := by
      have hcast : ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) := by omega
      rw [hcast] at hm1
      exact Nat.cast_injective.mem_set_image.mp hm1
    have hA_le : ∀ z ∈ A, z ≤ m - 1 := fun z hz ↦ by
      have := hle z hz
      omega
    have hmax : IsGreatest A (m - 1) := ⟨hm1_nat, hA_le⟩
    have hm_per : (m : ℕ∞) ≤ per Aᶜ := by
      have h := max_add_one_le_per_compl hmax
      have hm_cast : ((m - 1 : ℕ) : ℕ∞) + 1 = (m : ℕ∞) := by
        have hm_nat : m - 1 + 1 = m := by omega
        exact_mod_cast hm_nat
      rwa [hm_cast] at h
    by_cases hm_big : 2 * triCeil n - 2 ≤ m
    · exact (Nat.cast_le.mpr hm_big).trans hm_per
    · have hm_lt : m ≤ 2 * triCeil n - 3 := by omega
      have hf3 : 3 ≤ triCeil n := by omega
      have hvol_nat : vol A = ((m * (m + 1) / 2 - n : ℕ) : ℕ∞) := by
        rw [← sub_triangular_cast hm] at hvol
        exact (volEqInt_natCast A _).mp hvol
      have hlt_Ico : m * (m + 1) / 2 - n < ∑ i ∈ Finset.Ico (triCeil n) (m + 1), i :=
        sub_triangular_lt_sum_Ico hn hm
      have hIco_split :
          ∑ i ∈ Finset.Ico (triCeil n) (m + 1), i =
            ∑ i ∈ Finset.Ico (triCeil n) m, i + m :=
        Finset.sum_Ico_succ_top hm (fun i ↦ i)
      have hIco_pre :
          ∑ i ∈ Finset.Ico (triCeil n - 2) (triCeil n), i = (triCeil n - 2) + (triCeil n - 1) := by
        have h1 := Finset.sum_Ico_succ_top (by omega : triCeil n - 2 ≤ triCeil n - 1) (fun i ↦ i)
        have h2 := Finset.sum_Ico_succ_top (le_refl (triCeil n - 2)) (fun i ↦ i)
        simp only [Finset.Ico_self, Finset.sum_empty, zero_add] at h2
        rw [show triCeil n - 1 + 1 = triCeil n by omega] at h1
        rw [show triCeil n - 2 + 1 = triCeil n - 1 by omega] at h2
        rw [h1, h2]
      have hIco_join :
          ∑ i ∈ Finset.Ico (triCeil n - 2) (triCeil n), i +
              ∑ i ∈ Finset.Ico (triCeil n) m, i =
            ∑ i ∈ Finset.Ico (triCeil n - 2) m, i :=
        Finset.sum_Ico_consecutive (fun i ↦ i) (by omega) hm
      have hlt_sum : m * (m + 1) / 2 - n < ∑ i ∈ Finset.Ico (triCeil n - 2) m, i := by
        calc
          m * (m + 1) / 2 - n < ∑ i ∈ Finset.Ico (triCeil n) (m + 1), i := hlt_Ico
          _ = ∑ i ∈ Finset.Ico (triCeil n) m, i + m := hIco_split
          _ ≤ ∑ i ∈ Finset.Ico (triCeil n) m, i + ((triCeil n - 2) + (triCeil n - 1)) := by
            omega
          _ = ∑ i ∈ Finset.Ico (triCeil n - 2) (triCeil n), i +
              ∑ i ∈ Finset.Ico (triCeil n) m, i := by rw [hIco_pre]; ring
          _ = ∑ i ∈ Finset.Ico (triCeil n - 2) m, i := hIco_join
      have hnot_sub : ¬ ((Finset.Ico (triCeil n - 2) m : Finset ℕ) : Set ℕ) ⊆ A := by
        intro hsub
        have hle_vol := vol_mono hsub
        rw [vol_coe_finset, hvol_nat, Nat.cast_le] at hle_vol
        omega
      rw [Set.not_subset] at hnot_sub
      let T := (Finset.Ico (triCeil n - 2) (m - 1)).filter (fun z ↦ z ∉ A)
      have hT : T.Nonempty := by
        obtain ⟨z, hzIco, hznot⟩ := hnot_sub
        rw [Finset.mem_coe, Finset.mem_Ico] at hzIco
        have hz_ne : z ≠ m - 1 := fun h ↦ hznot (h ▸ hm1_nat)
        exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hzIco.1, by omega⟩, hznot⟩⟩
      let l := T.max' hT
      have hl_mem : l ∈ T := Finset.max'_mem T hT
      have hl_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hl_mem).1
      have hl_notA : l ∉ A := (Finset.mem_filter.mp hl_mem).2
      have hl1_A : l + 1 ∈ A := by
        by_cases hlm : l + 1 = m - 1
        · exact hlm ▸ hm1_nat
        · by_contra hl1_notA
          have hl1_Ico : l + 1 ∈ Finset.Ico (triCeil n - 2) (m - 1) := by
            rw [Finset.mem_Ico]
            omega
          have hl1_T : l + 1 ∈ T := Finset.mem_filter.mpr ⟨hl1_Ico, hl1_notA⟩
          have := Finset.le_max' T (l + 1) hl1_T
          omega
      have hl_bd : l ∈ boundary Aᶜ := by
        rw [mem_boundary_iff]
        exact ⟨hl_notA, Or.inr (Or.inr (by simpa [Set.mem_compl_iff] using hl1_A))⟩
      have hm_notA : m ∉ A := fun h ↦ by have := hA_le m h; omega
      have hm_bd : m ∈ boundary Aᶜ := by
        rw [mem_boundary_iff]
        exact ⟨hm_notA, Or.inr (Or.inl (by simpa [Set.mem_compl_iff] using hm1_nat))⟩
      have hl_ne_m : l ≠ m := by omega
      have hpair_sub : (({l, m} : Finset ℕ) : Set ℕ) ⊆ boundary Aᶜ := by
        intro z hz
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hpair_le : ((∑ z ∈ ({l, m} : Finset ℕ), z : ℕ) : ℕ∞) ≤ per Aᶜ := by
        calc
          ((∑ z ∈ ({l, m} : Finset ℕ), z : ℕ) : ℕ∞) = vol (({l, m} : Finset ℕ) : Set ℕ) :=
            (vol_coe_finset _).symm
          _ ≤ per Aᶜ := vol_mono hpair_sub
      have hsum_pair : ∑ z ∈ ({l, m} : Finset ℕ), z = l + m := Finset.sum_pair hl_ne_m
      have hlow : 2 * triCeil n - 2 ≤ l + m := by omega
      rw [hsum_pair] at hpair_le
      exact (Nat.cast_le.mpr hlow).trans hpair_le

/-- Real lower bound `2 * triCeil n - 2 ≤ v` when `σ(m(m+1)/2 - n; m - 1) = v`, for `1 ≤ n`
and `triCeil n ≤ m`. -/
theorem piBound_real {n m : ℕ} (hn : 1 ≤ n) (hm : triCeil n ≤ m) {v : ℕ}
    (hv : boundedMinComplPerMax ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 1) = v) :
    2 * (triCeil n : ℝ) - 2 ≤ (v : ℝ) := by
  have h := piBound hn hm
  rw [hv, Nat.cast_le] at h
  have hf_pos : 1 ≤ triCeil n := triCeil_pos hn
  have hreal : ((2 * triCeil n - 2 : ℕ) : ℝ) ≤ (v : ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub (by omega)] at hreal
  push_cast at hreal
  linarith

end

end Papers.arxiv_1202_1331
