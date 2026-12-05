module

public import Papers.arxiv_1204_2218.UnionProjectors

import TauCeti.Data.ZMod.Pow

/-!
# Section V: Nondegenerate Complements and Union/USt Error-Detection Theorems

This module formalizes Section V of *Decoder for Nonbinary CWS Quantum Codes*
(`arXiv:1204.2218v1`, lines 210–290, Eq. (10), Theorems V.1, V.2, and repaired Theorem V.3):
1. **Nondegenerate complement identity** (`nondegenerateComplement_eq_sdiff`, Eq. (10)):
   $\mathcal{E}_{\overline{D}} = \mathcal{E} \setminus D$ when $\mathcal{E}$ is nondegenerate
   on $V \ne \bot$ and $D \subseteq \mathcal{E}$ consists of unitary errors.
2. **Theorem V.1**: for a CWS code $Q$ whose stabilizer generators uniquely
   stabilize $\mathbb{C}|S\rangle$ and a finite commutative Pauli group $D$ of correctable errors,
   the base orbit $Q_0 = D(|S\rangle)$ is the nontrivial stabilizer code of the abelian Pauli
   subgroup `cwsBaseStabilizer Q D`, the word operators $\{w_i\}$ lie in pairwise distinct cosets
   of the centralizer of `cwsBaseStabilizer Q D`, $Q_D = D(Q)$ is the Union-Stabilizer (USt) code
   $\bigoplus_{i=1}^K w_i Q_0$, and Section IV's USt measurement formula Eq. (8) holds for
   $M_{D(Q)}$ (`cwsBaseStabilizer`, `cwsBaseOrbit_eq_stabilizedSubspace`,
   `ustCodeOfAbelianPauliSubgroup`, `detecta0_ust_decomposition`,
   `measurementOp_errorOrbitSubspace_eq_iterSymmDiff`).
3. **Theorem V.2**: for a finite commutative Pauli group $D \subseteq
   \mathcal{E}$ of correctable errors on $V$, $D(V)$ detects every scaled Pauli error
   $E \in \mathcal{E}_{\overline{D}}$ (`detecta_ust_detects`).
4. **Repaired Theorem V.3**: sharp repaired versions under
   $0 < k_i < \mathrm{orderOf}(d_{l_i})$ (`detecta2_repaired_lt_order`) and under the
   full-order condition $\forall i,\;\mathrm{orderOf}(d_{l_i}) = d$
   (`detecta2_repaired_order_eq`); counterexamples reside in
   `Papers/arxiv-1204.2218/UnionDetectionCounterexample.lean`.

## Main declarations

- `Papers.arxiv_1204_2218.nondegenerateComplement_eq_sdiff`
- `Papers.arxiv_1204_2218.seedStabilizerSubgroup`,
  `Papers.arxiv_1204_2218.cwsBaseStabilizer`,
  `Papers.arxiv_1204_2218.cwsBaseOrbit_eq_stabilizedSubspace`,
  `Papers.arxiv_1204_2218.isStabilizerCode_cwsBaseOrbit`,
  `Papers.arxiv_1204_2218.isStabilizerCode_errorOrbit_codeword`,
  `Papers.arxiv_1204_2218.wordOp_not_mem_centralizer_cwsBaseStabilizer`
- `Papers.arxiv_1204_2218.ustCodeOfAbelianPauliSubgroup`,
  `Papers.arxiv_1204_2218.detecta0_ust_decomposition`,
  `Papers.arxiv_1204_2218.measurementOp_errorOrbitSubspace_eq_iterSymmDiff`
- `Papers.arxiv_1204_2218.detecta_ust_detects`
- `Papers.arxiv_1204_2218.detecta2_repaired_lt_order`,
  `Papers.arxiv_1204_2218.detecta2_repaired_order_eq`

## Source correspondence

- `deco5Eng.tex` (`arXiv:1204.2218v1`), Section V (lines 210–290,
  Eq. (10), Theorems V.1–V.3).

## Formalization notes

Theorem V.3 (`deco5Eng.tex` lines 279–290) bounds exponents by $0 < k_i < d$ without requiring
$\mathrm{orderOf}(d_{l_i}) = d$ or $0 < k_i < \mathrm{orderOf}(d_{l_i})$. Either condition
restores validity; see `Papers/arxiv-1204.2218/UnionDetectionCounterexample.lean` and
`Papers/arxiv-1204.2218/README.md`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_1204_2218


section NondegenerateComplement

/-- When $\mathcal{E}$ is a nondegenerate set of unitary errors on a nontrivial code subspace
$V \ne \bot$, the nondegenerate complement $\mathcal{E}_{\overline{D}}$ equals
$\mathcal{E} \setminus D$ for every subset $D \subseteq \mathcal{E}$ (`deco5Eng.tex`
Eq. (10) & line 216). -/
theorem nondegenerateComplement_eq_sdiff {d n : ℕ} [NeZero d]
    (V : Submodule ℂ (QuditSpace d n)) (hV : V ≠ ⊥)
    (Eset D : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    (hDE : D ⊆ Eset)
    (hunit : ∀ E ∈ D, E ∈ unitary (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    (hnondeg : ∀ E ∈ Eset, ∀ F ∈ Eset, E ≠ F →
      IsNondegenerateError V (LinearMap.adjoint E * F)) :
    nondegenerateComplement d n V Eset D = Eset \ D := by
  ext E
  simp only [mem_nondegenerateComplement_iff, Set.mem_sdiff]
  refine ⟨fun ⟨hE, horth⟩ ↦ ⟨hE, fun hED ↦ ?_⟩, fun ⟨hE, hnD⟩ ↦ ⟨hE, fun F hFD ↦ ?_⟩⟩
  · obtain ⟨ψ, hψV, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
    have hadj : LinearMap.adjoint E * E = 1 := (Unitary.mem_iff.mp (hunit E hED)).1
    have hinner := horth E hED ⟨ψ, hψV⟩ ⟨ψ, hψV⟩
    dsimp only at hinner
    rw [hadj] at hinner
    exact hψ0 (inner_self_eq_zero.mp hinner)
  · exact hnondeg E hE F (hDE hFD) (fun hEF ↦ hnD (hEF ▸ hFD))

end NondegenerateComplement

section TheoremDetectaZero

/-- Full abelian Pauli stabilizer subgroup $S = \{s \in G_d^n \mid s|S\rangle = |S\rangle\}$
of the CWS seed state $|S\rangle$ (`deco5Eng.tex` Section II, line 98). -/
noncomputable def seedStabilizerSubgroup {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K) : AbelianPauliSubgroup d n := by
  classical
  exact
    { ops := (pauliGroupFinset d n).filter fun s ↦ s Q.seed = Q.seed
      one_mem := Finset.mem_filter.mpr
        ⟨(mem_pauliGroupFinset_iff 1).mpr (isPauliOp_one d n), rfl⟩
      mul_mem := fun {a b} ha hb ↦ by
        rcases Finset.mem_filter.mp ha with ⟨haP, haS⟩
        rcases Finset.mem_filter.mp hb with ⟨hbP, hbS⟩
        refine Finset.mem_filter.mpr ⟨(mem_pauliGroupFinset_iff _).mpr
          (((mem_pauliGroupFinset_iff a).mp haP).mul
            ((mem_pauliGroupFinset_iff b).mp hbP)), ?_⟩
        rw [mul_apply_eq_comp, hbS, haS]
      adjoint_mem := fun {a} ha ↦ by
        rcases Finset.mem_filter.mp ha with ⟨haP, haS⟩
        have haPauli : IsPauliOp a := (mem_pauliGroupFinset_iff a).mp haP
        have hadj1 : LinearMap.adjoint a * a = 1 :=
          (Unitary.mem_iff.mp haPauli.mem_unitary).1
        refine Finset.mem_filter.mpr
          ⟨(mem_pauliGroupFinset_iff _).mpr haPauli.adjoint, ?_⟩
        calc
          LinearMap.adjoint a Q.seed
            = LinearMap.adjoint a (a Q.seed) := by rw [haS]
          _ = (LinearMap.adjoint a * a) Q.seed := rfl
          _ = Q.seed := by
            rw [hadj1]
            rfl
      isPauliOp_mem := fun {a} ha ↦
        (mem_pauliGroupFinset_iff a).mp (Finset.mem_filter.mp ha).1
      commute_mem := fun {a b} ha hb ↦ by
        rcases Finset.mem_filter.mp ha with ⟨haP, haS⟩
        rcases Finset.mem_filter.mp hb with ⟨hbP, hbS⟩
        exact commute_of_isPauliOp_apply_eq_self Q.seed_ne_zero
          ((mem_pauliGroupFinset_iff a).mp haP)
          ((mem_pauliGroupFinset_iff b).mp hbP) haS hbS }

/-- Membership characterization for `seedStabilizerSubgroup`. -/
lemma mem_seedStabilizerSubgroup_iff {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K) (s : QuditSpace d n →ₗ[ℂ] QuditSpace d n) :
    s ∈ seedStabilizerSubgroup Q ↔ IsPauliOp s ∧ s Q.seed = Q.seed := by
  classical
  change s ∈ (seedStabilizerSubgroup Q).ops ↔ _
  simp only [seedStabilizerSubgroup, Finset.mem_filter, mem_pauliGroupFinset_iff]

/-- Abelian Pauli stabilizer subgroup
$S' = \{s \in G_d^n \mid s|S\rangle = |S\rangle \wedge \forall h \in D,\; sh = hs\}$
stabilizing the base orbit code $Q_0 = D(|S\rangle)$ (`deco5Eng.tex` Theorem V.1, lines 239 &
245). -/
noncomputable def cwsBaseStabilizer {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K) (D : AbelianPauliSubgroup d n) :
    AbelianPauliSubgroup d n := by
  classical
  exact
    { ops := (seedStabilizerSubgroup Q).ops.filter fun s ↦ ∀ h ∈ D, s * h = h * s
      one_mem := Finset.mem_filter.mpr
        ⟨(seedStabilizerSubgroup Q).one_mem, fun h _ ↦ by rw [one_mul, mul_one]⟩
      mul_mem := fun {a b} ha hb ↦ by
        rcases Finset.mem_filter.mp ha with ⟨haS, haC⟩
        rcases Finset.mem_filter.mp hb with ⟨hbS, hbC⟩
        refine Finset.mem_filter.mpr
          ⟨(seedStabilizerSubgroup Q).mul_mem haS hbS, fun h hh ↦ ?_⟩
        rw [mul_assoc, hbC h hh, ← mul_assoc, haC h hh, mul_assoc]
      adjoint_mem := fun {a} ha ↦ by
        rcases Finset.mem_filter.mp ha with ⟨haS, haC⟩
        refine Finset.mem_filter.mpr
          ⟨(seedStabilizerSubgroup Q).adjoint_mem haS, fun h hh ↦ ?_⟩
        have hadj := congr_arg LinearMap.adjoint (haC (LinearMap.adjoint h) (D.adjoint_mem hh))
        change star (a * star h) = star (star h * a) at hadj
        rw [star_mul, star_mul, star_star] at hadj
        exact hadj.symm
      isPauliOp_mem := fun {a} ha ↦
        (seedStabilizerSubgroup Q).isPauliOp_mem (Finset.mem_filter.mp ha).1
      commute_mem := fun {a b} ha hb ↦
        (seedStabilizerSubgroup Q).commute_mem
          (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 }

/-- Membership characterization for `cwsBaseStabilizer`. -/
lemma mem_cwsBaseStabilizer_iff {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K) (D : AbelianPauliSubgroup d n)
    (s : QuditSpace d n →ₗ[ℂ] QuditSpace d n) :
    s ∈ cwsBaseStabilizer Q D ↔
      IsPauliOp s ∧ s Q.seed = Q.seed ∧ ∀ h ∈ D, s * h = h * s := by
  classical
  change s ∈ (cwsBaseStabilizer Q D).ops ↔ _
  simp only [cwsBaseStabilizer, Finset.mem_filter]
  rw [← AbelianPauliSubgroup.mem_iff, mem_seedStabilizerSubgroup_iff, and_assoc]

private lemma sum_abelianPauliSubgroup_mul_left {d n : ℕ} [NeZero d] {M : Type*}
    [AddCommMonoid M] (G : AbelianPauliSubgroup d n)
    {a : QuditSpace d n →ₗ[ℂ] QuditSpace d n} (ha : a ∈ G)
    (F : (QuditSpace d n →ₗ[ℂ] QuditSpace d n) → M) :
    ∑ x ∈ G.ops, F (a * x) = ∑ x ∈ G.ops, F x := by
  classical
  have hadj1 : LinearMap.adjoint a * a = 1 := (Unitary.mem_iff.mp (G.mem_unitary ha)).1
  have hadj2 : a * LinearMap.adjoint a = 1 := (Unitary.mem_iff.mp (G.mem_unitary ha)).2
  let e : G.ops ≃ G.ops :=
    { toFun := fun x ↦ ⟨a * x.1, G.mul_mem ha x.2⟩
      invFun := fun x ↦ ⟨LinearMap.adjoint a * x.1, G.mul_mem (G.adjoint_mem ha) x.2⟩
      left_inv := fun x ↦ Subtype.ext (by
        change LinearMap.adjoint a * (a * x.1) = x.1
        rw [← mul_assoc, hadj1, one_mul])
      right_inv := fun x ↦ Subtype.ext (by
        change a * (LinearMap.adjoint a * x.1) = x.1
        rw [← mul_assoc, hadj2, one_mul]) }
  rw [← G.ops.sum_attach, ← G.ops.sum_attach]
  exact Fintype.sum_equiv e (fun x ↦ F (a * x.1)) (fun y ↦ F y.1) fun _ ↦ rfl

/-- Base subspace $Q_0 = D(|S\rangle) = \mathrm{span}_{\mathbb{C}}\{h |S\rangle \mid h \in D\}$
associated to a CWS code $Q$ and finite commutative Pauli subgroup $D$ (`deco5Eng.tex`
line 245). -/
noncomputable def cwsBaseOrbit {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K) (D : AbelianPauliSubgroup d n) :
    Submodule ℂ (QuditSpace d n) :=
  errorOrbitSubspace d n D.carrier (Submodule.span ℂ {Q.seed})

/-- Unfolding identity for `cwsBaseOrbit`. -/
lemma cwsBaseOrbit_def {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K) (D : AbelianPauliSubgroup d n) :
    cwsBaseOrbit Q D = errorOrbitSubspace d n D.carrier (Submodule.span ℂ {Q.seed}) :=
  rfl

/-- The seed state $|S\rangle$ belongs to `cwsBaseOrbit Q D`. -/
lemma seed_mem_cwsBaseOrbit {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K) (D : AbelianPauliSubgroup d n) :
    Q.seed ∈ cwsBaseOrbit Q D := by
  have hmem := apply_mem_errorOrbitSubspace (D := D.carrier)
    (Q := Submodule.span ℂ {Q.seed}) D.one_mem (Submodule.subset_span (Set.mem_singleton Q.seed))
  simpa [cwsBaseOrbit_def] using hmem

/-- The base orbit subspace $Q_0 = D(|S\rangle)$ is nontrivial ($Q_0 \ne \bot$). -/
lemma cwsBaseOrbit_ne_bot {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K) (D : AbelianPauliSubgroup d n) :
    cwsBaseOrbit Q D ≠ ⊥ :=
  (Submodule.ne_bot_iff _).mpr ⟨Q.seed, seed_mem_cwsBaseOrbit Q D, Q.seed_ne_zero⟩

/-- **Base Orbit Stabilizer Theorem (`deco5Eng.tex` Theorem V.1, lines 239 & 245)**:
when the stabilizer generators of $Q$ uniquely stabilize $\mathbb{C}|S\rangle$, the base orbit
code $Q_0 = D(|S\rangle)$ equals the simultaneous $+1$-eigenspace of the abelian Pauli subgroup
`cwsBaseStabilizer Q D`. -/
theorem cwsBaseOrbit_eq_stabilizedSubspace {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K)
    (hS : stabilizedSubspace d n (Set.range Q.stabilizerGen) = Submodule.span ℂ {Q.seed})
    (D : AbelianPauliSubgroup d n) :
    cwsBaseOrbit Q D = stabilizedSubspace d n (cwsBaseStabilizer Q D).carrier := by
  classical
  let S := seedStabilizerSubgroup Q
  let S' := cwsBaseStabilizer Q D
  refine le_antisymm ?_ ?_
  · rw [cwsBaseOrbit_def, errorOrbitSubspace_def]
    refine Submodule.span_le.mpr ?_
    rintro y ⟨h, hh, ψ, hψ, rfl⟩
    rcases Submodule.mem_span_singleton.mp hψ with ⟨c, rfl⟩
    rw [SetLike.mem_coe, mem_stabilizedSubspace_iff]
    intro s hs
    rcases (mem_cwsBaseStabilizer_iff Q D s).mp hs with ⟨_, hsSeed, hsComm⟩
    calc
      s (h (c • Q.seed))
        = c • (s * h) Q.seed := by
            rw [map_smul, map_smul]
            rfl
      _ = c • (h * s) Q.seed := by rw [hsComm h hh]
      _ = c • h (s Q.seed) := rfl
      _ = h (c • Q.seed) := by rw [hsSeed, map_smul]
  · intro ψ hψ
    let avgS : QuditSpace d n →ₗ[ℂ] QuditSpace d n := ∑ s ∈ S.ops, s
    have havgS_mem : ∀ φ : QuditSpace d n, avgS φ ∈ Submodule.span ℂ {Q.seed} := by
      intro φ
      rw [← hS, mem_stabilizedSubspace_iff]
      rintro _ ⟨k, rfl⟩
      have hkS : Q.stabilizerGen k ∈ S :=
        (mem_seedStabilizerSubgroup_iff Q (Q.stabilizerGen k)).mpr
          ⟨Q.isPauliOp_stabilizerGen k, Q.stabilizerGen_seed k⟩
      calc
        Q.stabilizerGen k (avgS φ)
          = ∑ s ∈ S.ops, (Q.stabilizerGen k * s) φ := by
              simp only [avgS, LinearMap.sum_apply, map_sum, mul_apply_eq_comp]
        _ = ∑ s ∈ S.ops, s φ :=
              sum_abelianPauliSubgroup_mul_left S hkS (fun s ↦ s φ)
        _ = avgS φ := by simp only [avgS, LinearMap.sum_apply]
    have hsum_mem : (∑ h ∈ D.ops, h (avgS (LinearMap.adjoint h ψ))) ∈ cwsBaseOrbit Q D := by
      rw [cwsBaseOrbit_def]
      refine Submodule.sum_mem _ fun h hh ↦ ?_
      exact apply_mem_errorOrbitSubspace hh (havgS_mem (LinearMap.adjoint h ψ))
    have hchar : ∀ s ∈ S.ops,
        ∑ h ∈ D.ops, h * s * LinearMap.adjoint h =
          if ∀ h ∈ D, s * h = h * s then (D.ops.card : ℂ) • s else 0 := by
      intro s hs
      split_ifs with hcomm
      · have hterm : ∀ h ∈ D.ops, h * s * LinearMap.adjoint h = s := by
          intro h hh
          have hadj2 : h * LinearMap.adjoint h = 1 := (Unitary.mem_iff.mp (D.mem_unitary hh)).2
          calc
            h * s * LinearMap.adjoint h
              = s * h * LinearMap.adjoint h := by rw [hcomm h hh]
            _ = s * (h * LinearMap.adjoint h) := mul_assoc _ _ _
            _ = s := by rw [hadj2, mul_one]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.cast_smul_eq_nsmul]
      · push Not at hcomm
        rcases hcomm with ⟨h₀, hh₀, hne⟩
        rcases exists_commute_phase_of_isScaledPauliOp
          (D.isPauliOp hh₀).isScaledPauliOp (S.isPauliOp hs).isScaledPauliOp with ⟨k, hk⟩
        set α₀ : ℂ := stdPrimitiveRoot d ^ k.val
        have hα₀_ne : α₀ ≠ 1 := by
          intro h1
          apply hne
          rw [hk, h1, one_smul]
        have hh₀_conj : h₀ * s * LinearMap.adjoint h₀ = α₀ • s := by
          have hadj2 : h₀ * LinearMap.adjoint h₀ = 1 :=
            (Unitary.mem_iff.mp (D.mem_unitary hh₀)).2
          calc
            h₀ * s * LinearMap.adjoint h₀
              = (α₀ • (s * h₀)) * LinearMap.adjoint h₀ := by rw [hk]
            _ = α₀ • (s * (h₀ * LinearMap.adjoint h₀)) := by
                  rw [smul_mul_assoc, mul_assoc]
            _ = α₀ • s := by rw [hadj2, mul_one]
        have hstep : ∀ h ∈ D.ops,
            (h₀ * h) * s * LinearMap.adjoint (h₀ * h) = α₀ • (h * s * LinearMap.adjoint h) := by
          intro h hh
          have hcomm_h : h₀ * h = h * h₀ := D.commute_mem hh₀ hh
          have hcomm_adj : LinearMap.adjoint h * LinearMap.adjoint h₀ =
              LinearMap.adjoint h₀ * LinearMap.adjoint h :=
            D.commute_mem (D.adjoint_mem hh) (D.adjoint_mem hh₀)
          have hadj_mul : LinearMap.adjoint (h₀ * h) =
              LinearMap.adjoint h₀ * LinearMap.adjoint h := by
            change star (h₀ * h) = LinearMap.adjoint h₀ * LinearMap.adjoint h
            rw [star_mul]
            exact hcomm_adj
          calc
            (h₀ * h) * s * LinearMap.adjoint (h₀ * h)
              = (h * h₀) * s * (LinearMap.adjoint h₀ * LinearMap.adjoint h) := by
                  rw [hadj_mul, hcomm_h]
            _ = h * (h₀ * s * LinearMap.adjoint h₀) * LinearMap.adjoint h := by
                  simp only [mul_assoc]
            _ = h * (α₀ • s) * LinearMap.adjoint h := by rw [hh₀_conj]
            _ = α₀ • (h * s * LinearMap.adjoint h) := by
                  rw [mul_smul_comm, smul_mul_assoc]
        have hsum_eq : (∑ h ∈ D.ops, h * s * LinearMap.adjoint h) =
            α₀ • ∑ h ∈ D.ops, h * s * LinearMap.adjoint h := by
          calc
            ∑ h ∈ D.ops, h * s * LinearMap.adjoint h
              = ∑ h ∈ D.ops, (h₀ * h) * s * LinearMap.adjoint (h₀ * h) :=
                  (sum_abelianPauliSubgroup_mul_left D hh₀
                    (fun h ↦ h * s * LinearMap.adjoint h)).symm
            _ = ∑ h ∈ D.ops, α₀ • (h * s * LinearMap.adjoint h) :=
                  Finset.sum_congr rfl hstep
            _ = α₀ • ∑ h ∈ D.ops, h * s * LinearMap.adjoint h :=
                  (Finset.smul_sum).symm
        have hzero : ((1 : ℂ) - α₀) • ∑ h ∈ D.ops, h * s * LinearMap.adjoint h = 0 := by
          rw [sub_smul, one_smul, ← hsum_eq, sub_self]
        exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hα₀_ne.symm)
    have heval : ∑ h ∈ D.ops, h (avgS (LinearMap.adjoint h ψ)) =
        ((S'.ops.card : ℂ) * (D.ops.card : ℂ)) • ψ := by
      have hexpand : ∑ h ∈ D.ops, h (avgS (LinearMap.adjoint h ψ)) =
          ∑ s ∈ S.ops, (∑ h ∈ D.ops, h * s * LinearMap.adjoint h) ψ := by
        simp only [avgS, LinearMap.sum_apply, map_sum, mul_apply_eq_comp]
        exact Finset.sum_comm
      rw [hexpand]
      have htermS : ∀ s ∈ S.ops,
          (∑ h ∈ D.ops, h * s * LinearMap.adjoint h) ψ =
            if ∀ h ∈ D, s * h = h * s then (D.ops.card : ℂ) • ψ else 0 := by
        intro s hs
        rw [hchar s hs]
        split_ifs with hc
        · have hs' : s ∈ S' := by
            change s ∈ S'.ops
            exact Finset.mem_filter.mpr ⟨hs, hc⟩
          rw [LinearMap.smul_apply, (mem_stabilizedSubspace_iff d n S'.carrier ψ).mp hψ s hs']
        · rfl
      rw [Finset.sum_congr rfl htermS, ← Finset.sum_filter]
      change (∑ _ ∈ S'.ops, (D.ops.card : ℂ) • ψ) = _
      rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    rw [heval] at hsum_mem
    have hS'_pos : 0 < S'.ops.card := Finset.card_pos.mpr ⟨1, S'.one_mem⟩
    have hD_pos : 0 < D.ops.card := Finset.card_pos.mpr ⟨1, D.one_mem⟩
    have hcard_ne : ((S'.ops.card : ℂ) * (D.ops.card : ℂ)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hS'_pos.ne') (Nat.cast_ne_zero.mpr hD_pos.ne')
    have hinv := Submodule.smul_mem (cwsBaseOrbit Q D)
      ((S'.ops.card : ℂ) * (D.ops.card : ℂ))⁻¹ hsum_mem
    rwa [smul_smul, inv_mul_cancel₀ hcard_ne, one_smul] at hinv

/-- Under unique seed stabilization `hS`, the base orbit $Q_0 = D(|S\rangle)$ is a nontrivial
stabilizer code (`deco5Eng.tex` Theorem V.1, line 245). -/
theorem isStabilizerCode_cwsBaseOrbit {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K)
    (hS : stabilizedSubspace d n (Set.range Q.stabilizerGen) = Submodule.span ℂ {Q.seed})
    (D : AbelianPauliSubgroup d n) :
    IsStabilizerCode (cwsBaseOrbit Q D) :=
  (isStabilizerCode_iff _).mpr
    ⟨cwsBaseOrbit_ne_bot Q D, cwsBaseStabilizer Q D, cwsBaseOrbit_eq_stabilizedSubspace Q hS D⟩

/-- Conjugated abelian Pauli subgroup $w S w^\dagger$ for any Pauli operator $w \in G_d^n$. -/
noncomputable def conjugatedPauliSubgroup {d n : ℕ} [NeZero d]
    (S : AbelianPauliSubgroup d n)
    {w : QuditSpace d n →ₗ[ℂ] QuditSpace d n} (hw : IsPauliOp w) :
    AbelianPauliSubgroup d n := by
  classical
  have hw_adj1 : LinearMap.adjoint w * w = 1 := (Unitary.mem_iff.mp hw.mem_unitary).1
  have hw_adj2 : w * LinearMap.adjoint w = 1 := (Unitary.mem_iff.mp hw.mem_unitary).2
  exact
    { ops := S.ops.image fun s ↦ w * s * LinearMap.adjoint w
      one_mem := Finset.mem_image.mpr ⟨1, S.one_mem, by rw [mul_one, hw_adj2]⟩
      mul_mem := fun {a b} ha hb ↦ by
        rcases Finset.mem_image.mp ha with ⟨s₁, hs₁, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨s₂, hs₂, rfl⟩
        refine Finset.mem_image.mpr ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, ?_⟩
        calc
          w * (s₁ * s₂) * LinearMap.adjoint w
            = w * s₁ * (LinearMap.adjoint w * w) * s₂ * LinearMap.adjoint w := by
                rw [hw_adj1, mul_one, mul_assoc w s₁ s₂]
          _ = (w * s₁ * LinearMap.adjoint w) * (w * s₂ * LinearMap.adjoint w) := by
                simp only [mul_assoc]
      adjoint_mem := fun {a} ha ↦ by
        rcases Finset.mem_image.mp ha with ⟨s, hs, rfl⟩
        refine Finset.mem_image.mpr ⟨LinearMap.adjoint s, S.adjoint_mem hs, ?_⟩
        change w * star s * star w = star (w * s * star w)
        rw [star_mul, star_mul, star_star, mul_assoc]
      isPauliOp_mem := fun {a} ha ↦ by
        rcases Finset.mem_image.mp ha with ⟨s, hs, rfl⟩
        exact (hw.mul (S.isPauliOp hs)).mul hw.adjoint
      commute_mem := fun {a b} ha hb ↦ by
        rcases Finset.mem_image.mp ha with ⟨s₁, hs₁, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨s₂, hs₂, rfl⟩
        calc
          (w * s₁ * LinearMap.adjoint w) * (w * s₂ * LinearMap.adjoint w)
            = w * s₁ * (LinearMap.adjoint w * w) * s₂ * LinearMap.adjoint w := by
                simp only [mul_assoc]
          _ = w * (s₁ * s₂) * LinearMap.adjoint w := by rw [hw_adj1, mul_one, mul_assoc w s₁ s₂]
          _ = w * (s₂ * s₁) * LinearMap.adjoint w := by rw [S.commute_mem hs₁ hs₂]
          _ = w * s₂ * (LinearMap.adjoint w * w) * s₁ * LinearMap.adjoint w := by
                rw [hw_adj1, mul_one, mul_assoc w s₂ s₁]
          _ = (w * s₂ * LinearMap.adjoint w) * (w * s₁ * LinearMap.adjoint w) := by
                simp only [mul_assoc] }

/-- Mapping a stabilizer subspace $P(S)$ by a Pauli operator $w \in G_d^n$ yields the stabilizer
subspace $P(w S w^\dagger)$. -/
lemma map_stabilizedSubspace_eq_conjugated {d n : ℕ} [NeZero d]
    (S : AbelianPauliSubgroup d n)
    {w : QuditSpace d n →ₗ[ℂ] QuditSpace d n} (hw : IsPauliOp w) :
    (stabilizedSubspace d n S.carrier).map w =
      stabilizedSubspace d n (conjugatedPauliSubgroup S hw).carrier := by
  classical
  have hw_adj1 : LinearMap.adjoint w * w = 1 := (Unitary.mem_iff.mp hw.mem_unitary).1
  have hw_adj2 : w * LinearMap.adjoint w = 1 := (Unitary.mem_iff.mp hw.mem_unitary).2
  refine le_antisymm ?_ ?_
  · rintro y hy
    rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
    rw [mem_stabilizedSubspace_iff]
    intro g hg
    change g ∈ (conjugatedPauliSubgroup S hw).ops at hg
    simp only [conjugatedPauliSubgroup, Finset.mem_image] at hg
    rcases hg with ⟨s, hs, rfl⟩
    have hxS : s x = x := (mem_stabilizedSubspace_iff d n S.carrier x).mp hx s hs
    calc
      (w * s * LinearMap.adjoint w) (w x)
        = w (s ((LinearMap.adjoint w * w) x)) := rfl
      _ = w (s x) := by
            rw [hw_adj1]
            rfl
      _ = w x := by rw [hxS]
  · intro y hy
    refine Submodule.mem_map.mpr ⟨LinearMap.adjoint w y, ?_, ?_⟩
    · rw [mem_stabilizedSubspace_iff]
      intro s hs
      have hg : w * s * LinearMap.adjoint w ∈ (conjugatedPauliSubgroup S hw).carrier := by
        change w * s * LinearMap.adjoint w ∈ (conjugatedPauliSubgroup S hw).ops
        exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
      have hy_fix := (mem_stabilizedSubspace_iff d n _ y).mp hy _ hg
      calc
        s (LinearMap.adjoint w y)
          = (LinearMap.adjoint w * w) (s (LinearMap.adjoint w y)) := by
              rw [hw_adj1]
              rfl
        _ = LinearMap.adjoint w ((w * s * LinearMap.adjoint w) y) := rfl
        _ = LinearMap.adjoint w y := by rw [hy_fix]
    · calc
        w (LinearMap.adjoint w y) = (w * LinearMap.adjoint w) y := rfl
        _ = y := by
            rw [hw_adj2]
            rfl

/-- For every codeword index $l \in \mathrm{Fin}\,K$, the shifted base code $w_l Q_0$ equals
the $D$-orbit $D(|w_l\rangle)$ of codeword $|w_l\rangle = w_l |S\rangle$ (`deco5Eng.tex`
lines 243–244). -/
lemma map_wordOp_cwsBaseOrbit {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K) (D : AbelianPauliSubgroup d n) (l : Fin K) :
    (cwsBaseOrbit Q D).map (Q.wordOp l) =
      errorOrbitSubspace d n D.carrier (Submodule.span ℂ {Q.codeword l}) := by
  refine le_antisymm ?_ ?_
  · rintro y hy
    rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
    clear hy
    rw [cwsBaseOrbit_def, errorOrbitSubspace_def] at hx
    induction hx using Submodule.span_induction with
    | mem _ hz =>
      rcases hz with ⟨h, hh, ψ, hψ, rfl⟩
      rcases Submodule.mem_span_singleton.mp hψ with ⟨c, rfl⟩
      rcases exists_commute_phase_of_isScaledPauliOp
        (Q.isPauliOp_wordOp l).isScaledPauliOp (D.isPauliOp hh).isScaledPauliOp with ⟨k, hk⟩
      have heq : Q.wordOp l (h (c • Q.seed)) =
          (c * stdPrimitiveRoot d ^ k.val) • h (Q.codeword l) := by
        calc Q.wordOp l (h (c • Q.seed))
            = c • (Q.wordOp l * h) Q.seed := by
                rw [map_smul, map_smul]
                rfl
          _ = c • ((stdPrimitiveRoot d ^ k.val) • (h * Q.wordOp l)) Q.seed := by rw [hk]
          _ = (c * stdPrimitiveRoot d ^ k.val) • h (Q.codeword l) := by
                rw [LinearMap.smul_apply, smul_smul, CWSCode.codeword_def]
                rfl
      rw [heq]
      exact Submodule.smul_mem _ _
        (apply_mem_errorOrbitSubspace hh (Submodule.subset_span (Set.mem_singleton _)))
    | zero => simp
    | add _ _ _ _ hx₁ hx₂ =>
      rw [map_add]
      exact Submodule.add_mem _ hx₁ hx₂
    | smul a _ _ hx₁ =>
      rw [map_smul]
      exact Submodule.smul_mem _ a hx₁
  · rw [errorOrbitSubspace_def]
    refine Submodule.span_le.mpr ?_
    rintro z ⟨h, hh, ψ, hψ, rfl⟩
    rcases Submodule.mem_span_singleton.mp hψ with ⟨c, rfl⟩
    rcases exists_commute_phase_of_isScaledPauliOp
      (D.isPauliOp hh).isScaledPauliOp (Q.isPauliOp_wordOp l).isScaledPauliOp with ⟨k, hk⟩
    have heq : h (c • Q.codeword l) =
        Q.wordOp l ((c * stdPrimitiveRoot d ^ k.val) • h Q.seed) := by
      calc h (c • Q.codeword l)
          = c • (h * Q.wordOp l) Q.seed := by
              rw [map_smul, CWSCode.codeword_def]
              rfl
        _ = c • ((stdPrimitiveRoot d ^ k.val) • (Q.wordOp l * h)) Q.seed := by rw [hk]
        _ = Q.wordOp l ((c * stdPrimitiveRoot d ^ k.val) • h Q.seed) := by
              rw [LinearMap.smul_apply, map_smul, smul_smul]
              rfl
    rw [heq]
    exact Submodule.mem_map_of_mem (Submodule.smul_mem _ _
      (apply_mem_errorOrbitSubspace hh (Submodule.subset_span (Set.mem_singleton _))))

/-- Each codeword orbit $D(|w_l\rangle)$ ($l \in \mathrm{Fin}\,K$) is a nontrivial stabilizer code
(`deco5Eng.tex` Theorem V.1 proof, line 239). -/
theorem isStabilizerCode_errorOrbit_codeword {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K)
    (hS : stabilizedSubspace d n (Set.range Q.stabilizerGen) = Submodule.span ℂ {Q.seed})
    (D : AbelianPauliSubgroup d n) (l : Fin K) :
    IsStabilizerCode (errorOrbitSubspace d n D.carrier (Submodule.span ℂ {Q.codeword l})) := by
  rw [← map_wordOp_cwsBaseOrbit Q D l, cwsBaseOrbit_eq_stabilizedSubspace Q hS D,
    map_stabilizedSubspace_eq_conjugated (cwsBaseStabilizer Q D) (Q.isPauliOp_wordOp l),
    isStabilizerCode_iff]
  refine ⟨?_, conjugatedPauliSubgroup (cwsBaseStabilizer Q D) (Q.isPauliOp_wordOp l), rfl⟩
  rw [← map_stabilizedSubspace_eq_conjugated (cwsBaseStabilizer Q D) (Q.isPauliOp_wordOp l),
    ← cwsBaseOrbit_eq_stabilizedSubspace Q hS D, Submodule.ne_bot_iff]
  refine ⟨Q.codeword l, Submodule.mem_map_of_mem (seed_mem_cwsBaseOrbit Q D), ?_⟩
  intro h0
  have hnorm : ‖Q.codeword l‖ = 1 := Q.orthonormal_codewords.1 l
  rw [h0, norm_zero] at hnorm
  exact zero_ne_one hnorm

private lemma inner_errorOrbitSubspace_eq_zero_of {d n : ℕ} [NeZero d]
    {D₁ D₂ : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n)}
    {V₁ V₂ : Submodule ℂ (QuditSpace d n)} (E : QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (h : ∀ α₁ ∈ D₁, ∀ α₂ ∈ D₂, ∀ w₁ ∈ V₁, ∀ w₂ ∈ V₂, ⟪α₁ w₁, E (α₂ w₂)⟫_ℂ = 0)
    {u v : QuditSpace d n} (hu : u ∈ errorOrbitSubspace d n D₁ V₁)
    (hv : v ∈ errorOrbitSubspace d n D₂ V₂) :
    ⟪u, E v⟫_ℂ = 0 := by
  rw [errorOrbitSubspace_def] at hu hv
  induction hu using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨α₁, hα₁, w₁, hw₁, rfl⟩
    induction hv using Submodule.span_induction with
    | mem _ hy =>
      rcases hy with ⟨α₂, hα₂, w₂, hw₂, rfl⟩
      exact h α₁ hα₁ α₂ hα₂ w₁ hw₁ w₂ hw₂
    | zero => simp
    | add _ _ _ _ hy₁ hy₂ => rw [map_add, inner_add_right, hy₁, hy₂, add_zero]
    | smul _ _ _ hy₁ => rw [map_smul, inner_smul_right, hy₁, mul_zero]
  | zero => simp
  | add _ _ _ _ hx₁ hx₂ => rw [inner_add_left, hx₁, hx₂, add_zero]
  | smul _ _ _ hx₁ => rw [inner_smul_left, hx₁, mul_zero]

/-- Pairwise orthogonality $w_i Q_0 \perp w_j Q_0$ for distinct codeword indices $i \ne j$ when
$D$ is a group of correctable errors on $Q$ (`deco5Eng.tex` line 241). -/
lemma pairwise_orthogonal_wordOp_cwsBaseOrbit {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K) (D : AbelianPauliSubgroup d n)
    (hcorr : CorrectsErrors Q.subspace D.carrier) :
    Pairwise fun i j : Fin K ↦
      (cwsBaseOrbit Q D).map (Q.wordOp i) ⟂ (cwsBaseOrbit Q D).map (Q.wordOp j) := by
  intro i j hij
  rw [map_wordOp_cwsBaseOrbit Q D i, map_wordOp_cwsBaseOrbit Q D j,
    Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  refine inner_errorOrbitSubspace_eq_zero_of 1 (fun h₁ hh₁ h₂ hh₂ ψ₁ hψ₁ ψ₂ hψ₂ ↦ ?_) hu hv
  rcases Submodule.mem_span_singleton.mp hψ₁ with ⟨c₁, rfl⟩
  rcases Submodule.mem_span_singleton.mp hψ₂ with ⟨c₂, rfl⟩
  rcases hcorr h₁ hh₁ h₂ hh₂ with ⟨c, hc⟩
  have hinner := hc ⟨Q.codeword i, Q.codeword_mem_subspace i⟩
    ⟨Q.codeword j, Q.codeword_mem_subspace j⟩
  dsimp only at hinner
  rw [Q.inner_codeword_eq_ite i j, ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
    mul_zero] at hinner
  change ⟪h₁ (c₁ • Q.codeword i), h₂ (c₂ • Q.codeword j)⟫_ℂ = 0
  calc ⟪h₁ (c₁ • Q.codeword i), h₂ (c₂ • Q.codeword j)⟫_ℂ
      = starRingEnd ℂ c₁ * c₂ * ⟪h₁ (Q.codeword i), h₂ (Q.codeword j)⟫_ℂ := by
          rw [map_smul, map_smul, inner_smul_left, inner_smul_right]
          ring
    _ = starRingEnd ℂ c₁ * c₂ *
          ⟪Q.codeword i, (LinearMap.adjoint h₁ * h₂) (Q.codeword j)⟫_ℂ := by
        rw [← LinearMap.adjoint_inner_right h₁ (Q.codeword i) (h₂ (Q.codeword j))]
        rfl
    _ = 0 := by rw [hinner, mul_zero]

/-- Distinct word operators $w_i, w_j$ ($i \ne j$) lie in distinct cosets of the centralizer of
`cwsBaseStabilizer Q D` (`deco5Eng.tex` Section III line 130 & Theorem V.1). -/
theorem wordOp_not_mem_centralizer_cwsBaseStabilizer {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K)
    (hS : stabilizedSubspace d n (Set.range Q.stabilizerGen) = Submodule.span ℂ {Q.seed})
    (D : AbelianPauliSubgroup d n)
    (hcorr : CorrectsErrors Q.subspace D.carrier) :
    Pairwise fun i j : Fin K ↦
      ∃ s ∈ cwsBaseStabilizer Q D,
        s * (LinearMap.adjoint (Q.wordOp i) * Q.wordOp j) ≠
          (LinearMap.adjoint (Q.wordOp i) * Q.wordOp j) * s := by
  intro i j hij
  by_contra hcent
  push Not at hcent
  let U := LinearMap.adjoint (Q.wordOp i) * Q.wordOp j
  have hU_mem : U Q.seed ∈ cwsBaseOrbit Q D := by
    rw [cwsBaseOrbit_eq_stabilizedSubspace Q hS D, mem_stabilizedSubspace_iff]
    intro s hs
    have hsSeed : s Q.seed = Q.seed := ((mem_cwsBaseStabilizer_iff Q D s).mp hs).2.1
    calc
      s (U Q.seed) = (s * U) Q.seed := rfl
      _ = (U * s) Q.seed := by rw [hcent s hs]
      _ = U (s Q.seed) := rfl
      _ = U Q.seed := by rw [hsSeed]
  have hmem_i : Q.codeword j ∈ (cwsBaseOrbit Q D).map (Q.wordOp i) := by
    have hmap := Submodule.mem_map_of_mem (f := Q.wordOp i) hU_mem
    have heq : Q.wordOp i (U Q.seed) = Q.codeword j := by
      calc
        Q.wordOp i (U Q.seed)
          = (Q.wordOp i * LinearMap.adjoint (Q.wordOp i)) (Q.wordOp j Q.seed) := rfl
        _ = Q.codeword j := by
              rw [Q.wordOp_mul_adjoint i]
              rfl
    rwa [heq] at hmap
  have hmem_j : Q.codeword j ∈ (cwsBaseOrbit Q D).map (Q.wordOp j) :=
    Submodule.mem_map_of_mem (seed_mem_cwsBaseOrbit Q D)
  have hinner0 : ⟪Q.codeword j, Q.codeword j⟫_ℂ = 0 :=
    (pairwise_orthogonal_wordOp_cwsBaseOrbit Q D hcorr hij).inner_eq hmem_i hmem_j
  have hinner1 : ⟪Q.codeword j, Q.codeword j⟫_ℂ = 1 := by
    rw [Q.inner_codeword_eq_ite j j, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  exact one_ne_zero (hinner1.symm.trans hinner0)

/-- Explicit USt union code $\bigoplus_{i \in \mathrm{Fin}\,K} w_i Q_0$ constructing
Theorem V.1 (`deco5Eng.tex` Theorem V.1). -/
noncomputable def ustCodeOfAbelianPauliSubgroup {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K) (D : AbelianPauliSubgroup d n)
    (hcorr : CorrectsErrors Q.subspace D.carrier) :
    UnionCode d n (Fin K) :=
  ustUnionCode Q.wordOp (cwsBaseOrbit Q D) (pairwise_orthogonal_wordOp_cwsBaseOrbit Q D hcorr)

/-- Unfolding identity for `ustCodeOfAbelianPauliSubgroup`. -/
lemma ustCodeOfAbelianPauliSubgroup_def {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K) (D : AbelianPauliSubgroup d n)
    (hcorr : CorrectsErrors Q.subspace D.carrier) :
    ustCodeOfAbelianPauliSubgroup Q D hcorr =
      ustUnionCode Q.wordOp (cwsBaseOrbit Q D)
        (pairwise_orthogonal_wordOp_cwsBaseOrbit Q D hcorr) :=
  rfl

/-- Direct-sum subspace identity $D(Q) = \bigoplus_{i=1}^K w_i Q_0$ for
`ustCodeOfAbelianPauliSubgroup` (`deco5Eng.tex` line 247). -/
lemma ustCodeOfAbelianPauliSubgroup_subspace_eq {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K) (D : AbelianPauliSubgroup d n)
    (hcorr : CorrectsErrors Q.subspace D.carrier) :
    (ustCodeOfAbelianPauliSubgroup Q D hcorr).subspace =
      errorOrbitSubspace d n D.carrier Q.subspace := by
  rw [ustCodeOfAbelianPauliSubgroup_def, UnionCode.subspace_def]
  simp only [ustUnionCode_component]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun i ↦ ?_
    rw [map_wordOp_cwsBaseOrbit Q D i, errorOrbitSubspace_def]
    refine Submodule.span_le.mpr ?_
    rintro y ⟨h, hh, ψ, hψ, rfl⟩
    rcases Submodule.mem_span_singleton.mp hψ with ⟨c, rfl⟩
    exact apply_mem_errorOrbitSubspace hh (Submodule.smul_mem _ c (Q.codeword_mem_subspace i))
  · rw [errorOrbitSubspace_def]
    refine Submodule.span_le.mpr ?_
    rintro y ⟨h, hh, ψ, hψ, rfl⟩
    rw [CWSCode.subspace_def] at hψ
    induction hψ using Submodule.span_induction with
    | mem _ hz =>
      rcases hz with ⟨i, rfl⟩
      refine le_iSup (fun l : Fin K ↦ (cwsBaseOrbit Q D).map (Q.wordOp l)) i ?_
      rw [map_wordOp_cwsBaseOrbit Q D i]
      exact apply_mem_errorOrbitSubspace hh (Submodule.subset_span (Set.mem_singleton _))
    | zero => simp
    | add _ _ _ _ hx₁ hx₂ =>
      rw [map_add]
      exact Submodule.add_mem _ hx₁ hx₂
    | smul a _ _ hx₁ =>
      rw [map_smul]
      exact Submodule.smul_mem _ a hx₁

/-- **Theorem V.1 (`deco5Eng.tex` lines 235–250)**: for any CWS code $Q$
whose stabilizer generators uniquely stabilize $\mathbb{C}|S\rangle$ and any finite commutative
Pauli group $D$ of correctable errors on $Q$, the base code $Q_0 = D(|S\rangle)$ is the
nontrivial stabilizer code of `cwsBaseStabilizer Q D`, the word operators $\{w_i\}$ lie in
pairwise distinct cosets of the centralizer of `cwsBaseStabilizer Q D` with
$w_i Q_0 \perp w_j Q_0$ ($i \ne j$), and $Q_D = D(Q)$ is the Union-Stabilizer (USt) code
$\bigoplus_{i=1}^K w_i Q_0$. -/
theorem detecta0_ust_decomposition {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K)
    (hS : stabilizedSubspace d n (Set.range Q.stabilizerGen) = Submodule.span ℂ {Q.seed})
    (D : AbelianPauliSubgroup d n)
    (hcorr : CorrectsErrors Q.subspace D.carrier) :
    (ustCodeOfAbelianPauliSubgroup Q D hcorr).subspace =
        errorOrbitSubspace d n D.carrier Q.subspace ∧
      cwsBaseOrbit Q D = stabilizedSubspace d n (cwsBaseStabilizer Q D).carrier ∧
      IsStabilizerCode (cwsBaseOrbit Q D) ∧
      IsUStDecomposition (cwsBaseStabilizer Q D) Q.wordOp
        (errorOrbitSubspace d n D.carrier Q.subspace) ∧
      IsUStCode (errorOrbitSubspace d n D.carrier Q.subspace) := by
  have hsub := ustCodeOfAbelianPauliSubgroup_subspace_eq Q D hcorr
  have hbase := cwsBaseOrbit_eq_stabilizedSubspace Q hS D
  have hstab := isStabilizerCode_cwsBaseOrbit Q hS D
  have hdecomp : IsUStDecomposition (cwsBaseStabilizer Q D) Q.wordOp
      (errorOrbitSubspace d n D.carrier Q.subspace) := by
    rw [isUStDecomposition_iff]
    refine ⟨?_, Q.isPauliOp_wordOp, wordOp_not_mem_centralizer_cwsBaseStabilizer Q hS D hcorr,
      ?_, ?_⟩
    · rw [← hbase]
      exact cwsBaseOrbit_ne_bot Q D
    · rw [← hbase]
      exact pairwise_orthogonal_wordOp_cwsBaseOrbit Q D hcorr
    · rw [← hbase, ← hsub, ustCodeOfAbelianPauliSubgroup_def, UnionCode.subspace_def]
      rfl
  exact ⟨hsub, hbase, hstab, hdecomp, hdecomp.isUStCode⟩

/-- **USt Measurement Operator Formula for $Q_D = D(Q)$ (`deco5Eng.tex` Eq. (8) & Theorem V.1)**:
for any CWS code $Q$ with unique seed stabilization `hS`, any finite commutative Pauli subgroup
$D$ of correctable errors on $Q$, and any stabilizer generator family
$G : \mathrm{Fin}\,k \to (\mathcal{H}_{d,n} \to_{\mathbb{C}} \mathcal{H}_{d,n})$ in
`cwsBaseStabilizer Q D` cutting out $P(\mathrm{cwsBaseStabilizer}\,Q\,D)$, the binary measurement
operator of the USt code $D(Q)$ satisfies Section IV's iterated symmetric-difference and
conjunction formula
$M_{D(Q)} = \boxplus_{l=0}^{K-1} \bigwedge_{i=0}^{k-1} w_l M_{\{G_i\}} w_l^\dagger$. -/
theorem measurementOp_errorOrbitSubspace_eq_iterSymmDiff {d n m K k : ℕ} [NeZero d]
    (Q : CWSCode d n m K)
    (hS : stabilizedSubspace d n (Set.range Q.stabilizerGen) = Submodule.span ℂ {Q.seed})
    (D : AbelianPauliSubgroup d n)
    (hcorr : CorrectsErrors Q.subspace D.carrier)
    (G : Fin k → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hG_mem : ∀ i : Fin k, G i ∈ cwsBaseStabilizer Q D)
    (hG_span : (⨅ i : Fin k, stabilizedSubspace d n {G i}) =
      stabilizedSubspace d n (cwsBaseStabilizer Q D).carrier) :
    measurementOp (errorOrbitSubspace d n D.carrier Q.subspace) =
      iterSymmDiffMeas (fun l : Fin K ↦ iterConjMeas fun i : Fin k ↦
        (Q.wordOpLinearIsometryEquiv l).toContinuousLinearMap *
          measurementOp (stabilizedSubspace d n {G i}) *
          (Q.wordOpLinearIsometryEquiv l).symm.toContinuousLinearMap) := by
  let S_sub : Fin k → Submodule ℂ (QuditSpace d n) := fun i ↦ stabilizedSubspace d n {G i}
  have hmap_inf : ∀ l : Fin K,
      (⨅ i : Fin k, (S_sub i).map (Q.wordOpLinearIsometryEquiv l).toLinearMap) =
        (cwsBaseOrbit Q D).map (Q.wordOp l) := by
    intro l
    have htoLin : (Q.wordOpLinearIsometryEquiv l).toLinearMap = Q.wordOp l := rfl
    rw [htoLin, cwsBaseOrbit_eq_stabilizedSubspace Q hS D, ← hG_span]
    refine le_antisymm ?_ ?_
    · intro y hy
      have hadj1 : LinearMap.adjoint (Q.wordOp l) * Q.wordOp l = 1 := Q.adjoint_mul_wordOp l
      have hadj2 : Q.wordOp l * LinearMap.adjoint (Q.wordOp l) = 1 := Q.wordOp_mul_adjoint l
      refine Submodule.mem_map.mpr ⟨LinearMap.adjoint (Q.wordOp l) y, ?_, ?_⟩
      · rw [Submodule.mem_iInf] at hy ⊢
        intro i
        rcases Submodule.mem_map.mp (hy i) with ⟨x, hx, rfl⟩
        have hxEq : LinearMap.adjoint (Q.wordOp l) (Q.wordOp l x) = x := by
          change (LinearMap.adjoint (Q.wordOp l) * Q.wordOp l) x = x
          rw [hadj1]
          rfl
        rwa [hxEq]
      · change (Q.wordOp l * LinearMap.adjoint (Q.wordOp l)) y = y
        rw [hadj2]
        rfl
    · exact le_iInf fun i ↦ Submodule.map_mono (iInf_le S_sub i)
  have hcomm : ∀ l : Fin K, ∀ i j : Fin k,
      Commute (projectorOfSubspace ((S_sub i).map (Q.wordOpLinearIsometryEquiv l).toLinearMap))
        (projectorOfSubspace ((S_sub j).map (Q.wordOpLinearIsometryEquiv l).toLinearMap)) := by
    intro l i j
    have htoLin : (Q.wordOpLinearIsometryEquiv l).toLinearMap = Q.wordOp l := rfl
    rw [htoLin,
      map_stabilizedSubspace_singleton_unitary (Q.wordOp_mem_unitary l) (G i),
      map_stabilizedSubspace_singleton_unitary (Q.wordOp_mem_unitary l) (G j)]
    have hwP : IsPauliOp (Q.wordOp l) := Q.isPauliOp_wordOp l
    have hGiP : IsPauliOp (G i) := (cwsBaseStabilizer Q D).isPauliOp (hG_mem i)
    have hGjP : IsPauliOp (G j) := (cwsBaseStabilizer Q D).isPauliOp (hG_mem j)
    refine commute_projectorOfSubspace_stabilizedSubspace_singleton
      ((hwP.mul hGiP).mul hwP.adjoint) ((hwP.mul hGjP).mul hwP.adjoint) ?_
    have hadj1 : LinearMap.adjoint (Q.wordOp l) * Q.wordOp l = 1 := Q.adjoint_mul_wordOp l
    calc
      (Q.wordOp l * G i * LinearMap.adjoint (Q.wordOp l)) *
          (Q.wordOp l * G j * LinearMap.adjoint (Q.wordOp l))
        = Q.wordOp l * G i * (LinearMap.adjoint (Q.wordOp l) * Q.wordOp l) *
            G j * LinearMap.adjoint (Q.wordOp l) := by simp only [mul_assoc]
      _ = Q.wordOp l * (G i * G j) * LinearMap.adjoint (Q.wordOp l) := by
            rw [hadj1, mul_one, mul_assoc (Q.wordOp l) (G i) (G j)]
      _ = Q.wordOp l * (G j * G i) * LinearMap.adjoint (Q.wordOp l) := by
            rw [(cwsBaseStabilizer Q D).commute_mem (hG_mem i) (hG_mem j)]
      _ = Q.wordOp l * G j * (LinearMap.adjoint (Q.wordOp l) * Q.wordOp l) *
            G i * LinearMap.adjoint (Q.wordOp l) := by
            rw [hadj1, mul_one, mul_assoc (Q.wordOp l) (G j) (G i)]
      _ = (Q.wordOp l * G j * LinearMap.adjoint (Q.wordOp l)) *
            (Q.wordOp l * G i * LinearMap.adjoint (Q.wordOp l)) := by simp only [mul_assoc]
  have horth : Pairwise fun l₁ l₂ : Fin K ↦
      (⨅ i : Fin k, (S_sub i).map (Q.wordOpLinearIsometryEquiv l₁).toLinearMap) ⟂
        (⨅ i : Fin k, (S_sub i).map (Q.wordOpLinearIsometryEquiv l₂).toLinearMap) := by
    intro l₁ l₂ hne
    rw [hmap_inf l₁, hmap_inf l₂]
    exact pairwise_orthogonal_wordOp_cwsBaseOrbit Q D hcorr hne
  have hsup : (⨆ l : Fin K, ⨅ i : Fin k,
      (S_sub i).map (Q.wordOpLinearIsometryEquiv l).toLinearMap) =
      errorOrbitSubspace d n D.carrier Q.subspace := by
    have hcongr : (fun l : Fin K ↦
        ⨅ i : Fin k, (S_sub i).map (Q.wordOpLinearIsometryEquiv l).toLinearMap) =
        fun l : Fin K ↦ (cwsBaseOrbit Q D).map (Q.wordOp l) :=
      funext hmap_inf
    rw [hcongr, ← ustCodeOfAbelianPauliSubgroup_subspace_eq Q D hcorr,
      ustCodeOfAbelianPauliSubgroup_def, UnionCode.subspace_def]
    rfl
  rw [← hsup]
  exact measurementOp_ustUnionCode_eq_iterSymmDiff Q.wordOpLinearIsometryEquiv S_sub hcomm horth

end TheoremDetectaZero

section TheoremDetecta

/-- **Theorem V.2 (`deco5Eng.tex` lines 254–263)**: let
$V \le \mathcal{H}_{d,n}$ be a code subspace, $\mathcal{E}$ a set of operators on
$\mathcal{H}_{d,n}$, and $D$ a finite commutative group of Pauli operators with $D \subseteq
\mathcal{E}$. Then $Q_D = D(V)$ detects every scaled Pauli error
$E \in \mathcal{E}_{\overline{D}}$ (every such $E$ is nondegenerate on $D(V)$). -/
theorem detecta_ust_detects {d n : ℕ} [NeZero d]
    (V : Submodule ℂ (QuditSpace d n))
    (D : AbelianPauliSubgroup d n)
    (Eset : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    {E : QuditSpace d n →ₗ[ℂ] QuditSpace d n}
    (hE_pauli : IsScaledPauliOp E)
    (hE_mem : E ∈ nondegenerateComplement d n V Eset D.carrier) :
    IsNondegenerateError (errorOrbitSubspace d n D.carrier V) E ∧
      DetectsError (errorOrbitSubspace d n D.carrier V) E := by
  have hnondeg : IsNondegenerateError (errorOrbitSubspace d n D.carrier V) E := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    refine inner_errorOrbitSubspace_eq_zero_of E (fun α₁ hα₁ α₂ hα₂ wᵢ hwᵢ wⱼ hwⱼ ↦ ?_) hu hv
    rcases exists_commute_phase_of_isScaledPauliOp
      hE_pauli (D.isPauliOp hα₂).isScaledPauliOp with ⟨k, hk⟩
    let F : QuditSpace d n →ₗ[ℂ] QuditSpace d n := LinearMap.adjoint α₂ * α₁
    have hFD : F ∈ D.carrier := D.mul_mem (D.adjoint_mem hα₂) hα₁
    have hadj_F : LinearMap.adjoint F = LinearMap.adjoint α₁ * α₂ := by
      change star (star α₂ * α₁) = star α₁ * α₂
      rw [star_mul, star_star]
    have hFE_zero : ⟪wᵢ, (LinearMap.adjoint F * E) wⱼ⟫_ℂ = 0 := by
      have hEF := hE_mem.2 F hFD ⟨wⱼ, hwⱼ⟩ ⟨wᵢ, hwᵢ⟩
      dsimp only at hEF
      calc ⟪wᵢ, (LinearMap.adjoint F * E) wⱼ⟫_ℂ
          = ⟪F wᵢ, E wⱼ⟫_ℂ := by
              rw [← LinearMap.adjoint_inner_right F wᵢ (E wⱼ)]
              rfl
        _ = starRingEnd ℂ ⟪E wⱼ, F wᵢ⟫_ℂ := (inner_conj_symm _ _).symm
        _ = starRingEnd ℂ ⟪wⱼ, (LinearMap.adjoint E * F) wᵢ⟫_ℂ := by
              rw [← LinearMap.adjoint_inner_right E wⱼ (F wᵢ)]
              rfl
        _ = 0 := by rw [hEF, map_zero]
    rw [hadj_F] at hFE_zero
    calc ⟪α₁ wᵢ, E (α₂ wⱼ)⟫_ℂ
        = ⟪α₁ wᵢ, ((stdPrimitiveRoot d ^ k.val) • (α₂ * E)) wⱼ⟫_ℂ := by
            change ⟪α₁ wᵢ, (E * α₂) wⱼ⟫_ℂ = _
            rw [hk]
      _ = (stdPrimitiveRoot d ^ k.val) * ⟪α₁ wᵢ, α₂ (E wⱼ)⟫_ℂ := by
            rw [LinearMap.smul_apply, inner_smul_right]
            rfl
      _ = (stdPrimitiveRoot d ^ k.val) * ⟪wᵢ, (LinearMap.adjoint α₁ * α₂ * E) wⱼ⟫_ℂ := by
            rw [← LinearMap.adjoint_inner_right α₁ wᵢ (α₂ (E wⱼ))]
            rfl
      _ = 0 := by rw [hFE_zero, mul_zero]
  exact ⟨hnondeg, hnondeg.detectsError⟩

end TheoremDetecta

section TheoremDetectaSecond

/-- Powers of elements in an `AbelianPauliSubgroup` belong to the subgroup. -/
lemma pow_mem_abelianPauliSubgroup {d n : ℕ} [NeZero d]
    (D : AbelianPauliSubgroup d n) {g : QuditSpace d n →ₗ[ℂ] QuditSpace d n}
    (hg : g ∈ D) : ∀ k : ℕ, g ^ k ∈ D
  | 0 => by simpa using D.one_mem
  | m + 1 => by
    rw [pow_succ]
    exact D.mul_mem (pow_mem_abelianPauliSubgroup D hg m) hg

/-- Ordered product $f_0 f_1 \cdots f_{t-1}$ of an indexed family in any monoid. -/
def orderedProd {H : Type*} [Monoid H] : ∀ {t : ℕ}, (Fin t → H) → H
  | 0, _ => 1
  | _ + 1, f => f 0 * orderedProd (fun i ↦ f i.succ)

/-- Unfolding identity for `orderedProd` at zero arity. -/
@[simp, grind =]
lemma orderedProd_zero {H : Type*} [Monoid H] (f : Fin 0 → H) :
    orderedProd f = 1 :=
  rfl

/-- Unfolding identity for `orderedProd` at successor arity. -/
@[simp]
lemma orderedProd_succ {H : Type*} [Monoid H] {t : ℕ} (f : Fin (t + 1) → H) :
    orderedProd f = f 0 * orderedProd (fun i ↦ f i.succ) :=
  rfl

/-- Congruence law for `orderedProd` under pointwise equality of factors. -/
lemma orderedProd_congr {H : Type*} [Monoid H] :
    ∀ {t : ℕ} {f g : Fin t → H}, (∀ i : Fin t, f i = g i) → orderedProd f = orderedProd g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    rw [orderedProd_succ, orderedProd_succ, h 0, orderedProd_congr (fun i ↦ h i.succ)]

/-- Commutation of `orderedProd f` with any element $c$ commuting with every factor $f_i$. -/
lemma orderedProd_commute_right {H : Type*} [Monoid H] :
    ∀ {t : ℕ} (f : Fin t → H) (c : H),
      (∀ i : Fin t, Commute (f i) c) → Commute (orderedProd f) c
  | 0, _, _, _ => Commute.one_left _
  | _ + 1, f, c, h =>
    (h 0).mul_left (orderedProd_commute_right (fun i ↦ f i.succ) c (fun i ↦ h i.succ))

/-- Multiplication law for two `orderedProd` expressions whose factors pairwise commute. -/
lemma orderedProd_mul_of_commute {H : Type*} [Monoid H] :
    ∀ {t : ℕ} (f g : Fin t → H),
      (∀ i j : Fin t, Commute (f i) (g j)) →
      orderedProd f * orderedProd g = orderedProd (fun i ↦ f i * g i)
  | 0, _, _, _ => mul_one 1
  | _ + 1, f, g, hcomm => by
    have ih := orderedProd_mul_of_commute (fun i ↦ f i.succ) (fun i ↦ g i.succ)
      (fun i j ↦ hcomm i.succ j.succ)
    have hcomm0 : Commute (orderedProd (fun i ↦ f i.succ)) (g 0) :=
      orderedProd_commute_right _ _ (fun i ↦ hcomm i.succ 0)
    rw [orderedProd_succ, orderedProd_succ, orderedProd_succ, ← ih]
    rw [mul_assoc (f 0), ← mul_assoc (orderedProd (fun i ↦ f i.succ)) (g 0), hcomm0.eq,
      mul_assoc (g 0), ← mul_assoc (f 0) (g 0)]

/-- Adjoint of an `orderedProd` of pairwise commuting linear operators. -/
lemma orderedProd_adjoint_of_commute {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] :
    ∀ {t : ℕ} (f : Fin t → H →ₗ[ℂ] H),
      (∀ i j : Fin t, Commute (f i) (f j)) →
      LinearMap.adjoint (orderedProd f) = orderedProd (fun i ↦ LinearMap.adjoint (f i))
  | 0, _, _ => LinearMap.adjoint_one
  | _ + 1, f, hcomm => by
    have ih : star (orderedProd fun i ↦ f i.succ) = orderedProd fun i ↦ star (f i.succ) :=
      orderedProd_adjoint_of_commute (fun i ↦ f i.succ) (fun i j ↦ hcomm i.succ j.succ)
    have hcomm0 : orderedProd (fun i ↦ star (f i.succ)) * star (f 0) =
        star (f 0) * orderedProd (fun i ↦ star (f i.succ)) :=
      (orderedProd_commute_right _ _ fun i ↦ by
        change star (f i.succ) * star (f 0) = star (f 0) * star (f i.succ)
        rw [← star_mul, ← star_mul, (hcomm 0 i.succ).eq]).eq
    change star (f 0 * orderedProd fun i ↦ f i.succ) =
      star (f 0) * orderedProd fun i ↦ star (f i.succ)
    rw [star_mul, ih, hcomm0]

/-- Membership of an `orderedProd` of elements of $D$ in $D$. -/
lemma orderedProd_mem_abelianPauliSubgroup {d n : ℕ} [NeZero d]
    (D : AbelianPauliSubgroup d n) :
    ∀ {t : ℕ} (f : Fin t → QuditSpace d n →ₗ[ℂ] QuditSpace d n),
      (∀ i : Fin t, f i ∈ D) → orderedProd f ∈ D
  | 0, _, _ => D.one_mem
  | _ + 1, f, hf =>
    D.mul_mem (hf 0)
      (orderedProd_mem_abelianPauliSubgroup D (fun i ↦ f i.succ) (fun i ↦ hf i.succ))

/-- Adjoint of a finite-order unitary operator $g$ expressed as $g^{\mathrm{orderOf}(g) - 1}$. -/
lemma adjoint_pow_orderOf_sub_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {g : H →ₗ[ℂ] H}
    (hg_unit : g ∈ unitary (H →ₗ[ℂ] H)) (hord_pos : 0 < orderOf g) :
    LinearMap.adjoint g = g ^ (orderOf g - 1) := by
  have hadj : LinearMap.adjoint g * g = 1 := (Unitary.mem_iff.mp hg_unit).1
  have hpow' : g * g ^ (orderOf g - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hord_pos, pow_orderOf_eq_one]
  calc LinearMap.adjoint g
      = LinearMap.adjoint g * (g * g ^ (orderOf g - 1)) := by rw [hpow', mul_one]
    _ = (LinearMap.adjoint g * g) * g ^ (orderOf g - 1) := (mul_assoc _ _ _).symm
    _ = g ^ (orderOf g - 1) := by rw [hadj, one_mul]

/-- Adjoint of $g^k$ for a finite-order unitary operator $g$ expressed as
$g^{(\mathrm{orderOf}(g) - 1) k}$. -/
lemma adjoint_pow_orderOf_sub_one_mul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {g : H →ₗ[ℂ] H}
    (hg_unit : g ∈ unitary (H →ₗ[ℂ] H)) (hord_pos : 0 < orderOf g) :
    ∀ k : ℕ, LinearMap.adjoint (g ^ k) = g ^ ((orderOf g - 1) * k)
  | 0 => by simp
  | m + 1 => by
    change star (g ^ m * g) = g ^ ((orderOf g - 1) * (m + 1))
    rw [star_mul]
    change LinearMap.adjoint g * LinearMap.adjoint (g ^ m) = g ^ ((orderOf g - 1) * (m + 1))
    rw [adjoint_pow_orderOf_sub_one hg_unit hord_pos,
      adjoint_pow_orderOf_sub_one_mul hg_unit hord_pos m, ← pow_add, mul_add, mul_one, add_comm]

/-- Normal form for $(\prod_i d_i^{a_i})^\dagger (\prod_i d_i^{b_i}) (\prod_i d_i^{e_i})$ for
pairwise commuting finite-order unitary operators. -/
lemma orderedProd_adjoint_pow_mul_pow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {t : ℕ}
    (dGen : Fin t → H →ₗ[ℂ] H)
    (hcomm : ∀ i j : Fin t, Commute (dGen i) (dGen j))
    (hunit : ∀ i : Fin t, dGen i ∈ unitary (H →ₗ[ℂ] H))
    (hpos : ∀ i : Fin t, 0 < orderOf (dGen i))
    (a b e : Fin t → ℕ) :
    LinearMap.adjoint (orderedProd fun i : Fin t ↦ dGen i ^ a i) *
        (orderedProd fun i : Fin t ↦ dGen i ^ b i) *
        (orderedProd fun i : Fin t ↦ dGen i ^ e i) =
      orderedProd fun i : Fin t ↦ dGen i ^ ((orderOf (dGen i) - 1) * a i + b i + e i) := by
  have hcomm_pow : ∀ i j : Fin t, ∀ m n : ℕ, Commute (dGen i ^ m) (dGen j ^ n) :=
    fun i j m n ↦ (hcomm i j).pow_left m |>.pow_right n
  have hadj : LinearMap.adjoint (orderedProd fun i : Fin t ↦ dGen i ^ a i) =
      orderedProd fun i : Fin t ↦ dGen i ^ ((orderOf (dGen i) - 1) * a i) := by
    rw [orderedProd_adjoint_of_commute _ fun i j ↦ hcomm_pow i j _ _]
    exact orderedProd_congr fun i ↦ adjoint_pow_orderOf_sub_one_mul (hunit i) (hpos i) (a i)
  rw [hadj, mul_assoc, orderedProd_mul_of_commute _ _ (fun i j ↦ hcomm_pow i j _ _),
    orderedProd_mul_of_commute (fun i ↦ dGen i ^ ((orderOf (dGen i) - 1) * a i))
      (fun i ↦ dGen i ^ b i * dGen i ^ e i)
      (fun i j ↦ (hcomm_pow i j _ _).mul_right (hcomm_pow i j _ _))]
  exact orderedProd_congr fun i ↦ by rw [← pow_add, ← pow_add, add_assoc]

/-- Generator subset $D_l = \{ d_{l_0}^{k_0} \cdots d_{l_{t-1}}^{k_{t-1}} \mid \forall i,\;
0 < k_i < M_i \}$ for upper bounds $M_i \in \mathbb{N}$ (`deco5Eng.tex` Theorem V.3). -/
def generatorBoundedSet {H : Type*} [Monoid H] {t : ℕ}
    (dGen : Fin t → H) (bound : Fin t → ℕ) : Set H :=
  { x | ∃ k : Fin t → ℕ, (∀ i, 0 < k i ∧ k i < bound i) ∧
    x = orderedProd fun i : Fin t ↦ dGen i ^ k i }

/-- Membership characterization for `generatorBoundedSet`. -/
@[simp, grind =]
lemma mem_generatorBoundedSet_iff {H : Type*} [Monoid H] {t : ℕ}
    (dGen : Fin t → H) (bound : Fin t → ℕ) (x : H) :
    x ∈ generatorBoundedSet dGen bound ↔
      ∃ k : Fin t → ℕ, (∀ i, 0 < k i ∧ k i < bound i) ∧
        x = orderedProd fun i : Fin t ↦ dGen i ^ k i :=
  Iff.rfl

/-- Fixed-coordinate subset $\{ d_{l_0}^{k_0} \cdots d_{l_s}^r \cdots d_{l_{t-1}}^{k_{t-1}} \mid
\forall i,\; 0 < k_i < M_i \}$ (`deco5Eng.tex` Theorem V.3). -/
def generatorFixedCoordSet {H : Type*} [Monoid H] {t : ℕ}
    (dGen : Fin t → H) (bound : Fin t → ℕ) (s : Fin t) (r : ℕ) : Set H :=
  { x | ∃ k : Fin t → ℕ,
    k s = r ∧ (∀ i, 0 < k i ∧ k i < bound i) ∧
      x = orderedProd fun i : Fin t ↦ dGen i ^ k i }

/-- Membership characterization for `generatorFixedCoordSet`. -/
@[simp, grind =]
lemma mem_generatorFixedCoordSet_iff {H : Type*} [Monoid H] {t : ℕ}
    (dGen : Fin t → H) (bound : Fin t → ℕ) (s : Fin t) (r : ℕ) (x : H) :
    x ∈ generatorFixedCoordSet dGen bound s r ↔
      ∃ k : Fin t → ℕ,
        k s = r ∧ (∀ i, 0 < k i ∧ k i < bound i) ∧
          x = orderedProd fun i : Fin t ↦ dGen i ^ k i :=
  Iff.rfl

/-- Punctured set $D_{l_s}^r = D_l \setminus \{d_{l_1}^{k_1}\cdots d_{l_s}^r \cdots
d_{l_t}^{k_t}\}$ (`deco5Eng.tex` Theorem V.3). -/
def generatorPuncturedSet {H : Type*} [Monoid H] {t : ℕ}
    (dGen : Fin t → H) (bound : Fin t → ℕ) (s : Fin t) (r : ℕ) : Set H :=
  generatorBoundedSet dGen bound \ generatorFixedCoordSet dGen bound s r

/-- Unfolding identity for `generatorPuncturedSet`. -/
lemma generatorPuncturedSet_def {H : Type*} [Monoid H] {t : ℕ}
    (dGen : Fin t → H) (bound : Fin t → ℕ) (s : Fin t) (r : ℕ) :
    generatorPuncturedSet dGen bound s r =
      generatorBoundedSet dGen bound \ generatorFixedCoordSet dGen bound s r :=
  rfl

/-- Membership characterization for `generatorPuncturedSet`. -/
@[simp, grind =]
lemma mem_generatorPuncturedSet_iff {H : Type*} [Monoid H] {t : ℕ}
    (dGen : Fin t → H) (bound : Fin t → ℕ) (s : Fin t) (r : ℕ) (x : H) :
    x ∈ generatorPuncturedSet dGen bound s r ↔
      x ∈ generatorBoundedSet dGen bound ∧ x ∉ generatorFixedCoordSet dGen bound s r :=
  Iff.rfl

/-- Complement $\mathbb{D} = D_l \setminus D_{l_s}^r$ used in Theorem V.3
(`deco5Eng.tex` line 280). -/
def generatorSliceSet {H : Type*} [Monoid H] {t : ℕ}
    (dGen : Fin t → H) (bound : Fin t → ℕ) (s : Fin t) (r : ℕ) : Set H :=
  generatorBoundedSet dGen bound \ generatorPuncturedSet dGen bound s r

/-- Unfolding identity for `generatorSliceSet`. -/
lemma generatorSliceSet_def {H : Type*} [Monoid H] {t : ℕ}
    (dGen : Fin t → H) (bound : Fin t → ℕ) (s : Fin t) (r : ℕ) :
    generatorSliceSet dGen bound s r =
      generatorBoundedSet dGen bound \ generatorPuncturedSet dGen bound s r :=
  rfl

/-- Membership characterization for `generatorSliceSet`. -/
@[simp, grind =]
lemma mem_generatorSliceSet_iff {H : Type*} [Monoid H] {t : ℕ}
    (dGen : Fin t → H) (bound : Fin t → ℕ) (s : Fin t) (r : ℕ) (x : H) :
    x ∈ generatorSliceSet dGen bound s r ↔
      x ∈ generatorBoundedSet dGen bound ∧ x ∉ generatorPuncturedSet dGen bound s r :=
  Iff.rfl

/-- Every element of `generatorFixedCoordSet dGen bound s r` belongs to
`generatorSliceSet dGen bound s r`. -/
lemma generatorFixedCoordSet_subset_slice {H : Type*} [Monoid H] {t : ℕ}
    (dGen : Fin t → H) (bound : Fin t → ℕ) (s : Fin t) (r : ℕ) :
    generatorFixedCoordSet dGen bound s r ⊆ generatorSliceSet dGen bound s r := by
  intro x hx
  exact ⟨⟨hx.choose, hx.choose_spec.2.1, hx.choose_spec.2.2⟩, fun hnot ↦ hnot.2 hx⟩

/-- **Sharp Repaired Theorem V.3 (Order-Bounded Version, `deco5Eng.tex` Theorem V.3)**: let $Q$
be a CWS code and $D$ an abelian Pauli subgroup whose nontrivial
elements $D \setminus \{I\}$ are nondegenerate on $Q$. For independent generators
$d_{l_0}, \dots, d_{l_{t-1}}$ of $D$ of positive orders $o_i = \mathrm{orderOf}(d_{l_i}) > 0$,
$\mathbb{D}(Q)$ detects every error $E \in D_{l_s}^r$. -/
theorem detecta2_repaired_lt_order {d n m K t : ℕ} [NeZero d]
    (Q : CWSCode d n m K) (D : AbelianPauliSubgroup d n)
    (hnondeg : ∀ F ∈ D, F ≠ 1 → IsNondegenerateError Q.subspace F)
    (dGen : Fin t → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hdMem : ∀ i : Fin t, dGen i ∈ D)
    (hdPos : ∀ i : Fin t, 0 < orderOf (dGen i))
    (hdIndep : ∀ k : Fin t → ℕ, (orderedProd fun i : Fin t ↦ dGen i ^ k i) = 1 →
      ∀ i : Fin t, orderOf (dGen i) ∣ k i)
    (s : Fin t) (r : ℕ) :
    DetectsErrors
      (errorOrbitSubspace d n
        (generatorSliceSet dGen (fun i ↦ orderOf (dGen i)) s r) Q.subspace)
      (generatorPuncturedSet dGen (fun i ↦ orderOf (dGen i)) s r) := by
  let bound : Fin t → ℕ := fun i ↦ orderOf (dGen i)
  have hcomm : ∀ i j : Fin t, Commute (dGen i) (dGen j) :=
    fun i j ↦ D.commute_mem (hdMem i) (hdMem j)
  have hunit : ∀ i : Fin t, dGen i ∈ unitary (QuditSpace d n →ₗ[ℂ] QuditSpace d n) :=
    fun i ↦ D.mem_unitary (hdMem i)
  intro E ⟨⟨e, he_bnd, hE⟩, _⟩
  subst hE
  have hnondeg_E : IsNondegenerateError
      (errorOrbitSubspace d n (generatorSliceSet dGen bound s r) Q.subspace)
      (orderedProd fun i : Fin t ↦ dGen i ^ e i) := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    refine inner_errorOrbitSubspace_eq_zero_of _ (fun α₁ hα₁ α₂ hα₂ wᵢ hwᵢ wⱼ hwⱼ ↦ ?_) hu hv
    rcases hα₁ with ⟨⟨a, ha_bnd, rfl⟩, haNot⟩
    rcases hα₂ with ⟨⟨b, hb_bnd, rfl⟩, hbNot⟩
    have haF : (orderedProd fun i : Fin t ↦ dGen i ^ a i) ∈
        generatorFixedCoordSet dGen bound s r :=
      Classical.byContradiction fun hnot ↦ haNot ⟨⟨a, ha_bnd, rfl⟩, hnot⟩
    have hbF : (orderedProd fun i : Fin t ↦ dGen i ^ b i) ∈
        generatorFixedCoordSet dGen bound s r :=
      Classical.byContradiction fun hnot ↦ hbNot ⟨⟨b, hb_bnd, rfl⟩, hnot⟩
    rcases haF with ⟨a', ha'_s, _, ha'_eq⟩
    rcases hbF with ⟨b', hb'_s, _, hb'_eq⟩
    rw [ha'_eq, hb'_eq]
    have hmul_comm :
        (orderedProd fun i : Fin t ↦ dGen i ^ e i) *
          (orderedProd fun i : Fin t ↦ dGen i ^ b' i) =
        (orderedProd fun i : Fin t ↦ dGen i ^ b' i) *
          (orderedProd fun i : Fin t ↦ dGen i ^ e i) := by
      rw [orderedProd_mul_of_commute _ _ (fun i j ↦ (hcomm i j).pow_left _ |>.pow_right _),
        orderedProd_mul_of_commute _ _ (fun i j ↦ (hcomm i j).pow_left _ |>.pow_right _)]
      exact orderedProd_congr fun i ↦ ((hcomm i i).pow_left _ |>.pow_right _).eq
    let f : Fin t → ℕ :=
      Function.update (fun i ↦ (bound i - 1) * a' i + b' i + e i) s (e s)
    have hpow_eq : ∀ i : Fin t,
        dGen i ^ ((bound i - 1) * a' i + b' i + e i) = dGen i ^ f i := fun i ↦ by
      by_cases his : i = s
      · subst his
        simp only [f, Function.update_self, ha'_s, hb'_s]
        have h1 : 1 ≤ bound i := hdPos i
        have hexp : (bound i - 1) * r + r + e i = bound i * r + e i := by
          zify [h1]
          ring
        rw [hexp, pow_add, pow_mul]
        simp [bound]
      · simp only [f, Function.update_of_ne his]
    have hprod_eq : LinearMap.adjoint (orderedProd fun i : Fin t ↦ dGen i ^ a' i) *
          (orderedProd fun i : Fin t ↦ dGen i ^ b' i) *
          (orderedProd fun i : Fin t ↦ dGen i ^ e i) =
        orderedProd fun i : Fin t ↦ dGen i ^ f i := by
      rw [orderedProd_adjoint_pow_mul_pow dGen hcomm hunit hdPos a' b' e]
      exact orderedProd_congr hpow_eq
    have hfMem : (orderedProd fun i : Fin t ↦ dGen i ^ f i) ∈ D :=
      orderedProd_mem_abelianPauliSubgroup D _ fun i ↦
        pow_mem_abelianPauliSubgroup D (hdMem i) (f i)
    have hfNeOne : (orderedProd fun i : Fin t ↦ dGen i ^ f i) ≠ 1 := by
      intro h1
      have hdvd : bound s ∣ f s := hdIndep f h1 s
      simp only [f, Function.update_self] at hdvd
      exact (he_bnd s).1.ne' (Nat.eq_zero_of_dvd_of_lt hdvd (he_bnd s).2)
    have hnondegF := hnondeg _ hfMem hfNeOne ⟨wᵢ, hwᵢ⟩ ⟨wⱼ, hwⱼ⟩
    dsimp only at hnondegF
    calc ⟪(orderedProd fun i : Fin t ↦ dGen i ^ a' i) wᵢ,
          (orderedProd fun i : Fin t ↦ dGen i ^ e i)
            ((orderedProd fun i : Fin t ↦ dGen i ^ b' i) wⱼ)⟫_ℂ
        = ⟪(orderedProd fun i : Fin t ↦ dGen i ^ a' i) wᵢ,
            ((orderedProd fun i : Fin t ↦ dGen i ^ b' i) *
              (orderedProd fun i : Fin t ↦ dGen i ^ e i)) wⱼ⟫_ℂ := by
              change ⟪_, ((orderedProd fun i ↦ dGen i ^ e i) *
                (orderedProd fun i ↦ dGen i ^ b' i)) wⱼ⟫_ℂ = _
              rw [hmul_comm]
      _ = ⟪wᵢ, (LinearMap.adjoint (orderedProd fun i : Fin t ↦ dGen i ^ a' i) *
            (orderedProd fun i : Fin t ↦ dGen i ^ b' i) *
            (orderedProd fun i : Fin t ↦ dGen i ^ e i)) wⱼ⟫_ℂ := by
              rw [← LinearMap.adjoint_inner_right
                (orderedProd fun i : Fin t ↦ dGen i ^ a' i) wᵢ _]
              rfl
      _ = ⟪wᵢ, (orderedProd fun i : Fin t ↦ dGen i ^ f i) wⱼ⟫_ℂ := by rw [hprod_eq]
      _ = 0 := hnondegF
  exact hnondeg_E.detectsError

/-- **Sharp Repaired Theorem V.3 (Full-Order Version, `deco5Eng.tex` Theorem V.3)**: when every
generator $d_{l_i}$ has full order
$\mathrm{orderOf}(d_{l_i}) = d$, the original index range $0 < k_i < d$ coincides with
$0 < k_i < \mathrm{orderOf}(d_{l_i})$ and $\mathbb{D}(Q)$ detects every error
$E \in D_{l_s}^r$. -/
theorem detecta2_repaired_order_eq {d n m K t : ℕ} [NeZero d]
    (Q : CWSCode d n m K) (D : AbelianPauliSubgroup d n)
    (hnondeg : ∀ F ∈ D, F ≠ 1 → IsNondegenerateError Q.subspace F)
    (dGen : Fin t → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hdMem : ∀ i : Fin t, dGen i ∈ D)
    (hdOrd : ∀ i : Fin t, orderOf (dGen i) = d)
    (hdIndep : ∀ k : Fin t → ℕ, (orderedProd fun i : Fin t ↦ dGen i ^ k i) = 1 →
      ∀ i : Fin t, d ∣ k i)
    (s : Fin t) (r : ℕ) :
    DetectsErrors
      (errorOrbitSubspace d n
        (generatorSliceSet dGen (fun _ ↦ d) s r) Q.subspace)
      (generatorPuncturedSet dGen (fun _ ↦ d) s r) := by
  have hpos : ∀ i : Fin t, 0 < orderOf (dGen i) := fun i ↦ by
    rw [hdOrd i]
    exact NeZero.pos d
  have hindep : ∀ k : Fin t → ℕ, (orderedProd fun i : Fin t ↦ dGen i ^ k i) = 1 →
      ∀ i : Fin t, orderOf (dGen i) ∣ k i := fun k hk i ↦ by
    rw [hdOrd i]
    exact hdIndep k hk i
  rw [show (fun _ : Fin t ↦ d) = (fun i : Fin t ↦ orderOf (dGen i)) from
    funext fun i ↦ (hdOrd i).symm]
  exact detecta2_repaired_lt_order Q D hnondeg dGen hdMem hpos hindep s r

end TheoremDetectaSecond

end Papers.arxiv_1204_2218
