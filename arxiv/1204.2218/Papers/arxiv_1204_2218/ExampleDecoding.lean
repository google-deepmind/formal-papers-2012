module

public import Papers.arxiv_1204_2218.ExampleCode

import TauCeti.Data.ZMod.Pow

/-!
# Section VII (Part 3): Two-Step Phase-Flip Decoding of the $((5, d, 3))_d$ CWS Code

This module formalizes the two-step phase-flip decoding construction from Section VII of
*Decoder for Nonbinary CWS Quantum Codes* (`arXiv:1204.2218v1`, lines 346–348) for all $d > 3$:
1. **Decoding phase-flip subgroups** (`exampleDecoderGen`, `exampleDecoderSubgroup`): constructs
   $D_i = \langle Z^{\mathrm{Cl}_S(X_i)}, Z^{\mathrm{Cl}_S(Z_i)} \rangle$ for
   $i \in \mathrm{Fin}\,5$, verifies generator orders $\mathrm{orderOf}(d_{i,b}) = d$,
   generation, and independence modulo $d$.
2. **Error correction & pairwise nondegenerate complements**
   (`exampleCode5_corrects_decoderSubgroups`, `exampleDecoderSubgroup_nondeg`,
   `exampleDecoderSubgroup_mem_nondegenerateComplement`): proves
   $D_j \setminus \{1\} \subseteq \mathcal{E}_{\overline{D_i}}$ for $i \ne j$.
3. **Weight-1 phase reduction, exact recovery, & measurement cost bound**
   (`exampleCode5_decoder_recovers`, `exampleCode5_decoder_recovers_weight1`,
   `exampleCode5_decoder_measurementCount_le`): every nonzero weight-1 error
   $E = \alpha Z_{i_0}^h X_{i_0}^r$ acting on $|\psi\rangle \in Q$ reduces to
   $Z^{\mathrm{Cl}_S(E)} |\psi'\rangle$ for $|\psi'\rangle \in Q$, and the two-step decoder
   identifies $Z^{\mathrm{Cl}_S(E)} \in D_{i_0}$ in at most $(5 - 1) + 2d = 4 + 2d$ projective
   measurements.

## Main declarations

- `Papers.arxiv_1204_2218.exampleDecoderGen`,
  `Papers.arxiv_1204_2218.exampleDecoderSubgroup`: phase-flip subgroups
  $D_i = \langle Z^{\mathrm{Cl}_S(X_i)}, Z^{\mathrm{Cl}_S(Z_i)} \rangle$.
- `Papers.arxiv_1204_2218.exampleCode5_corrects_decoderSubgroups`,
  `Papers.arxiv_1204_2218.exampleDecoderSubgroup_isUStCode`,
  `Papers.arxiv_1204_2218.exampleDecoderSubgroup_nondeg`,
  `Papers.arxiv_1204_2218.exampleDecoderSubgroup_mem_nondegenerateComplement`:
  correctability, Theorem V.1 USt decomposition, and pairwise nondegenerate complement
  conditions.
- `Papers.arxiv_1204_2218.exampleCode5_decoder_recovers`,
  `Papers.arxiv_1204_2218.exampleCode5_decoder_recovers_weight1`,
  `Papers.arxiv_1204_2218.exampleCode5_decoder_measurementCount_le`: exact two-step decoding
  recovery and $4 + 2d$ measurement bound.

## Source correspondence

- `deco5Eng.tex` (`arXiv:1204.2218v1`), Section VII (lines 346–348).

## Formalization notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_1204_2218


section ExampleCodeDecoding

private lemma pauliZVec_pow {d n : ℕ} [NeZero d] (v : Fin n → ZMod d) :
    ∀ k : ℕ, pauliZVec v ^ k = pauliZVec ((k : ZMod d) • v)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pauliZVec_pow v k, pauliZVec_mul]
    congr 1
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_succ]
    ring

private lemma pauliZVec_eq_one_iff {d n : ℕ} [NeZero d] (v : Fin n → ZMod d) :
    pauliZVec v = 1 ↔ v = 0 := by
  refine ⟨fun h ↦ (pauliOp_inj (v₁ := v) (u₁ := 0) (v₂ := 0) (u₂ := 0)
    one_ne_zero one_ne_zero ?_).1, fun h ↦ h ▸ pauliZVec_zero d n⟩
  rw [pauliOp_def, pauliOp_def, one_smul, one_smul, pauliXVec_zero, mul_one, mul_one, h,
    pauliZVec_zero]

private lemma adjoint_pauliZVec {d n : ℕ} [NeZero d] (v : Fin n → ZMod d) :
    LinearMap.adjoint (pauliZVec v) = pauliZVec (-v) := by
  have h1 : pauliZVec v = pauliOp (1 : ℂ) v 0 := by simp [pauliOp_def]
  rw [h1, pauliOp_adjoint]
  simp [pauliOp_def]

private lemma cliffordMap_example_pauliZVec (d : ℕ) (v : Fin 5 → ZMod d) :
    cliffordMap (exampleR d) (exampleT d) v 0 = v := by
  ext k
  simp only [cliffordMap_apply, exampleR_apply, Pi.zero_apply, zero_mul, sub_zero]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    simp [hik]
  · simp

private lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  all_goals simp

/-- Generators $\{Z^{\mathrm{Cl}_S(X_i)}, Z^{\mathrm{Cl}_S(Z_i)}\}$ of the $i$-th decoding
phase-flip subgroup $D_i$ for `exampleCode5 d hd` (`deco5Eng.tex` line 348). -/
noncomputable def exampleDecoderGen (d : ℕ) (i : Fin 5) (b : Fin 2) :
    QuditSpace d 5 →ₗ[ℂ] QuditSpace d 5 :=
  if b = 0 then pauliZVec (cliffordMap (exampleR d) (exampleT d) 0 (Pi.single i 1))
  else pauliZVec (cliffordMap (exampleR d) (exampleT d) (Pi.single i 1) 0)

/-- Unfolding identity for `exampleDecoderGen`. -/
lemma exampleDecoderGen_def (d : ℕ) (i : Fin 5) (b : Fin 2) :
    exampleDecoderGen d i b =
      if b = 0 then pauliZVec (cliffordMap (exampleR d) (exampleT d) 0 (Pi.single i 1))
      else pauliZVec (cliffordMap (exampleR d) (exampleT d) (Pi.single i 1) 0) := rfl

/-- Evaluation of the first generator $Z^{\mathrm{Cl}_S(X_i)}$ of $D_i$. -/
@[simp]
lemma exampleDecoderGen_zero (d : ℕ) (i : Fin 5) :
    exampleDecoderGen d i 0 = pauliZVec (exampleCliffordPattern i (-1) 0) := by
  rw [exampleDecoderGen_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    show (0 : Fin 5 → ZMod d) = Pi.single i 0 by simp, cliffordMap_example_single]

/-- Evaluation of the second generator $Z^{\mathrm{Cl}_S(Z_i)}$ of $D_i$. -/
@[simp]
lemma exampleDecoderGen_one (d : ℕ) (i : Fin 5) :
    exampleDecoderGen d i 1 = pauliZVec (exampleCliffordPattern i 0 1) := by
  rw [exampleDecoderGen_def, ite_eq_right_iff.mpr (fun h ↦ by cases h),
    show (0 : Fin 5 → ZMod d) = Pi.single i 0 by simp, cliffordMap_example_single, neg_zero]

private lemma orderedProd_exampleDecoderGen (d : ℕ) [NeZero d] (i : Fin 5) (k : Fin 2 → ℕ) :
    (orderedProd fun b : Fin 2 ↦ exampleDecoderGen d i b ^ k b) =
      pauliZVec (exampleCliffordPattern i (-(k 0 : ZMod d)) (k 1 : ZMod d)) := by
  rw [orderedProd_succ, orderedProd_succ, orderedProd_zero, mul_one]
  change exampleDecoderGen d i 0 ^ k 0 * exampleDecoderGen d i 1 ^ k 1 = _
  rw [exampleDecoderGen_zero, exampleDecoderGen_one, pauliZVec_pow, pauliZVec_pow,
    smul_exampleCliffordPattern, smul_exampleCliffordPattern, pauliZVec_mul,
    add_exampleCliffordPattern]
  simp

/-- Commutative Pauli phase-flip subgroup $D_i = \langle Z^{\mathrm{Cl}_S(X_i)},
Z^{\mathrm{Cl}_S(Z_i)} \rangle$ associated to qudit $i \in \mathrm{Fin}\,5$ (`deco5Eng.tex`
line 348). -/
noncomputable def exampleDecoderSubgroup (d : ℕ) [NeZero d] (i : Fin 5) :
    AbelianPauliSubgroup d 5 := by
  classical
  exact
    { ops := (Finset.univ : Finset (ZMod d × ZMod d)).image fun p ↦
        pauliZVec (exampleCliffordPattern i p.1 p.2)
      one_mem := Finset.mem_image.mpr ⟨(0, 0), Finset.mem_univ _, by
        simp [(exampleCliffordPattern_eq_zero_iff i 0 0).mpr ⟨rfl, rfl⟩]⟩
      mul_mem := by
        rintro _ _ hx hy
        rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨q, _, rfl⟩
        exact Finset.mem_image.mpr ⟨(p.1 + q.1, p.2 + q.2), Finset.mem_univ _, by
          rw [pauliZVec_mul, add_exampleCliffordPattern]⟩
      adjoint_mem := by
        rintro _ hx
        rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
        exact Finset.mem_image.mpr ⟨(-p.1, -p.2), Finset.mem_univ _, by
          rw [adjoint_pauliZVec, neg_exampleCliffordPattern]⟩
      isPauliOp_mem := by
        rintro _ hx
        rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
        exact isPauliOp_pauliZVec _
      commute_mem := by
        rintro _ _ hx hy
        rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨q, _, rfl⟩
        rw [pauliZVec_mul, pauliZVec_mul, add_comm] }

/-- Membership characterization for `exampleDecoderSubgroup`. -/
lemma mem_exampleDecoderSubgroup_iff (d : ℕ) [NeZero d] (i : Fin 5)
    (E : QuditSpace d 5 →ₗ[ℂ] QuditSpace d 5) :
    E ∈ exampleDecoderSubgroup d i ↔
      ∃ r h : ZMod d, E = pauliZVec (exampleCliffordPattern i r h) := by
  classical
  change E ∈ (exampleDecoderSubgroup d i).ops ↔ _
  simp only [exampleDecoderSubgroup, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨r, h, heq⟩ ↦ ⟨r, h, heq.symm⟩, fun ⟨r, h, heq⟩ ↦ ⟨r, h, heq.symm⟩⟩

/-- Each generator `exampleDecoderGen d i b` belongs to `exampleDecoderSubgroup d i`. -/
lemma exampleDecoderGen_mem (d : ℕ) [NeZero d] (i : Fin 5) (b : Fin 2) :
    exampleDecoderGen d i b ∈ exampleDecoderSubgroup d i := by
  rcases fin2_cases b with rfl | rfl
  · rw [exampleDecoderGen_zero, mem_exampleDecoderSubgroup_iff]
    exact ⟨-1, 0, rfl⟩
  · rw [exampleDecoderGen_one, mem_exampleDecoderSubgroup_iff]
    exact ⟨0, 1, rfl⟩

/-- Every generator `exampleDecoderGen d i b` has exact order $d$. -/
lemma exampleDecoderGen_orderOf (d : ℕ) [NeZero d] (i : Fin 5) (b : Fin 2) :
    orderOf (exampleDecoderGen d i b) = d := by
  have hdvd1 : orderOf (exampleDecoderGen d i b) ∣ d := by
    refine orderOf_dvd_of_pow_eq_one ?_
    rcases fin2_cases b with rfl | rfl
    all_goals simp [pauliZVec_pow]
  have hdvd2 : d ∣ orderOf (exampleDecoderGen d i b) := by
    have hpow := pow_orderOf_eq_one (exampleDecoderGen d i b)
    rw [← ZMod.natCast_eq_zero_iff]
    rcases fin2_cases b with rfl | rfl
    · rw [exampleDecoderGen_zero, pauliZVec_pow, smul_exampleCliffordPattern,
        pauliZVec_eq_one_iff, exampleCliffordPattern_eq_zero_iff] at hpow
      simpa using hpow.1
    · rw [exampleDecoderGen_one, pauliZVec_pow, smul_exampleCliffordPattern,
        pauliZVec_eq_one_iff, exampleCliffordPattern_eq_zero_iff] at hpow
      simpa using hpow.2
  exact Nat.dvd_antisymm hdvd1 hdvd2

/-- Every element of `exampleDecoderSubgroup d i` is an ordered product of powers of
`exampleDecoderGen d i` with exponents `< d`. -/
lemma exampleDecoderGen_generates (d : ℕ) [NeZero d] (i : Fin 5)
    {F : QuditSpace d 5 →ₗ[ℂ] QuditSpace d 5} (hF : F ∈ exampleDecoderSubgroup d i) :
    ∃ e : Fin 2 → ℕ, (∀ b : Fin 2, e b < d) ∧
      F = orderedProd fun b : Fin 2 ↦ exampleDecoderGen d i b ^ e b := by
  rcases (mem_exampleDecoderSubgroup_iff d i F).mp hF with ⟨r, h, rfl⟩
  refine ⟨![(-r).val, h.val], fun b ↦ ?_, ?_⟩
  · fin_cases b
    all_goals exact ZMod.val_lt _
  · rw [orderedProd_exampleDecoderGen]
    simp

/-- Independence of the generators `exampleDecoderGen d i 0` and `exampleDecoderGen d i 1`
modulo $d$. -/
lemma exampleDecoderGen_indep (d : ℕ) [NeZero d] (i : Fin 5) (k : Fin 2 → ℕ)
    (hk : (orderedProd fun b : Fin 2 ↦ exampleDecoderGen d i b ^ k b) = 1) :
    ∀ b : Fin 2, d ∣ k b := by
  rw [orderedProd_exampleDecoderGen, pauliZVec_eq_one_iff,
    exampleCliffordPattern_eq_zero_iff, neg_eq_zero, ZMod.natCast_eq_zero_iff,
    ZMod.natCast_eq_zero_iff] at hk
  intro b
  rcases fin2_cases b with rfl | rfl
  · exact hk.1
  · exact hk.2

/-- The union of the five phase-flip subgroups $\bigcup_{i=0}^4 D_i$ is correctable on
`exampleCode5 d hd`. -/
theorem exampleCode5_corrects_decoderSubgroups (d : ℕ) [NeZero d] (hd : 3 < d) :
    CorrectsErrors (exampleCode5 d hd).subspace
      (⋃ i : Fin 5, (exampleDecoderSubgroup d i).carrier) := by
  let Q := exampleCode5 d hd
  rintro E₁ hE₁ E₂ hE₂
  rcases Set.mem_iUnion.mp hE₁ with ⟨i₁, hi₁⟩
  rcases Set.mem_iUnion.mp hE₂ with ⟨i₂, hi₂⟩
  rcases (mem_exampleDecoderSubgroup_iff d i₁ E₁).mp hi₁ with ⟨r₁, h₁, rfl⟩
  rcases (mem_exampleDecoderSubgroup_iff d i₂ E₂).mp hi₂ with ⟨r₂, h₂, rfl⟩
  rw [correctsPair_iff, adjoint_pauliZVec, pauliZVec_mul]
  set v : Fin 5 → ZMod d := -exampleCliffordPattern i₁ r₁ h₁ + exampleCliffordPattern i₂ r₂ h₂
  by_cases hv : v = 0
  · rw [hv, pauliZVec_zero]
    exact ⟨1, fun ψ φ ↦ by simp⟩
  · have hcl : cliffordMap Q.r Q.t v 0 ≠ 0 := by
      change cliffordMap (exampleR d) (exampleT d) v 0 ≠ 0
      rwa [cliffordMap_example_pauliZVec]
    have hpauli : pauliZVec v = pauliOp (1 : ℂ) v 0 := by simp [pauliOp_def]
    rw [hpauli]
    refine Q.detectsError_of_cliffordMap 1 v 0 hcl fun l₁ l₂ hne heq ↦ ?_
    have he1 : -exampleCliffordPattern i₁ r₁ h₁ ∈ exampleCliffordWeight1Set d :=
      neg_mem_exampleCliffordWeight1Set
        ((mem_exampleCliffordWeight1Set_iff d _).mpr ⟨i₁, r₁, h₁, rfl⟩)
    have he2 : exampleCliffordPattern i₂ r₂ h₂ ∈ exampleCliffordWeight1Set d :=
      (mem_exampleCliffordWeight1Set_iff d _).mpr ⟨i₂, r₂, h₂, rfl⟩
    have hclv : cliffordMap Q.r Q.t v 0 = v := cliffordMap_example_pauliZVec d v
    rw [hclv] at heq
    exact exampleCode5_classical_distance hd hne he1 he2 heq

/-- Each Section VII phase-flip subgroup $D_i$ ($i \in \mathrm{Fin}\,5$) satisfies Theorem V.1
(`detecta0_ust_decomposition`), making $D_i(Q)$ a genuine Union-Stabilizer (USt) code for all
$d > 3$ (`deco5Eng.tex` line 348). -/
theorem exampleDecoderSubgroup_isUStCode (d : ℕ) [NeZero d] (hd : 3 < d) (i : Fin 5) :
    IsUStDecomposition
        (cwsBaseStabilizer (exampleCode5 d hd) (exampleDecoderSubgroup d i))
        (exampleCode5 d hd).wordOp
        (errorOrbitSubspace d 5 (exampleDecoderSubgroup d i).carrier
          (exampleCode5 d hd).subspace) ∧
      IsUStCode
        (errorOrbitSubspace d 5 (exampleDecoderSubgroup d i).carrier
          (exampleCode5 d hd).subspace) := by
  have hcorr : CorrectsErrors (exampleCode5 d hd).subspace
      (exampleDecoderSubgroup d i).carrier := fun E₁ hE₁ E₂ hE₂ ↦
    exampleCode5_corrects_decoderSubgroups d hd E₁ (Set.mem_iUnion.mpr ⟨i, hE₁⟩) E₂
      (Set.mem_iUnion.mpr ⟨i, hE₂⟩)
  have hdet := detecta0_ust_decomposition (exampleCode5 d hd)
    (exampleCode5_stabilizedSubspace_eq_span d hd) (exampleDecoderSubgroup d i) hcorr
  exact ⟨hdet.2.2.2.1, hdet.2.2.2.2⟩

/-- Every nontrivial operator $F \in D_i \setminus \{1\}$ is nondegenerate on
`exampleCode5 d hd`. -/
lemma exampleDecoderSubgroup_nondeg (d : ℕ) [NeZero d] (hd : 3 < d) (i : Fin 5)
    {F : QuditSpace d 5 →ₗ[ℂ] QuditSpace d 5} (hF : F ∈ exampleDecoderSubgroup d i)
    (hF1 : F ≠ 1) :
    IsNondegenerateError (exampleCode5 d hd).subspace F := by
  rcases (mem_exampleDecoderSubgroup_iff d i F).mp hF with ⟨r, h, rfl⟩
  have hne0 : exampleCliffordPattern i r h ≠ 0 := fun hz ↦ hF1 (by rw [hz, pauliZVec_zero])
  have hpauli : pauliZVec (exampleCliffordPattern i r h) =
      pauliOp (1 : ℂ) (exampleCliffordPattern i r h) 0 := by simp [pauliOp_def]
  rw [hpauli]
  refine (exampleCode5 d hd).isNondegenerateError_of_cliffordMap 1 _ 0 ?_ fun l₁ l₂ hne heq ↦ ?_
  · change cliffordMap (exampleR d) (exampleT d) (exampleCliffordPattern i r h) 0 ≠ 0
    rwa [cliffordMap_example_pauliZVec]
  · simp only [exampleCode5_r, exampleCode5_t, cliffordMap_example_pauliZVec] at heq
    exact exampleCode5_classical_distance hd hne
      ((mem_exampleCliffordWeight1Set_iff d _).mpr ⟨i, r, h, rfl⟩)
      (zero_mem_exampleCliffordWeight1Set d) (by simpa using heq)

/-- Pairwise nondegenerate complement property $D_j \setminus \{1\} \subseteq
\mathcal{E}_{\overline{D_i}}$ ($i \ne j$) for the five subgroups `exampleDecoderSubgroup d`. -/
theorem exampleDecoderSubgroup_mem_nondegenerateComplement (d : ℕ) [NeZero d] (hd : 3 < d) :
    ∀ i j : Fin 5, i ≠ j → ∀ F ∈ exampleDecoderSubgroup d j, F ≠ 1 →
      F ∈ nondegenerateComplement d 5 (exampleCode5 d hd).subspace
        (⋃ k : Fin 5, (exampleDecoderSubgroup d k).carrier)
        (exampleDecoderSubgroup d i).carrier := by
  let Q := exampleCode5 d hd
  refine Q.nondegenerateComplement_of_cliffordMap_disjoint (exampleDecoderSubgroup d)
    (⋃ k : Fin 5, (exampleDecoderSubgroup d k).carrier)
    (fun k E hE ↦ Set.mem_iUnion.mpr ⟨k, hE⟩)
    (exampleCode5_corrects_decoderSubgroups d hd) ?_ ?_
  · intro j α v u hα hmem hne
    rcases (mem_exampleDecoderSubgroup_iff d j _).mp hmem with ⟨r, h, heq⟩
    have heq' : pauliOp α v u = pauliOp (1 : ℂ) (exampleCliffordPattern j r h) 0 := by
      simpa [pauliOp_def] using heq
    rcases pauliOp_inj hα one_ne_zero heq' with ⟨rfl, rfl⟩
    have hpat0 : exampleCliffordPattern j r h ≠ 0 := fun hz ↦
      hne (by rw [heq, hz, pauliZVec_zero])
    change cliffordMap (exampleR d) (exampleT d) (exampleCliffordPattern j r h) 0 ≠ 0
    rwa [cliffordMap_example_pauliZVec]
  · intro i j hij α₁ α₂ v₁ u₁ v₂ u₂ hα₁ hα₂ hmem₁ hmem₂ hcl
    rcases (mem_exampleDecoderSubgroup_iff d j _).mp hmem₁ with ⟨r₁, h₁, heq₁⟩
    rcases (mem_exampleDecoderSubgroup_iff d i _).mp hmem₂ with ⟨r₂, h₂, heq₂⟩
    have heq₁' : pauliOp α₁ v₁ u₁ = pauliOp (1 : ℂ) (exampleCliffordPattern j r₁ h₁) 0 := by
      simpa [pauliOp_def] using heq₁
    have heq₂' : pauliOp α₂ v₂ u₂ = pauliOp (1 : ℂ) (exampleCliffordPattern i r₂ h₂) 0 := by
      simpa [pauliOp_def] using heq₂
    rcases pauliOp_inj hα₁ one_ne_zero heq₁' with ⟨rfl, rfl⟩
    rcases pauliOp_inj hα₂ one_ne_zero heq₂' with ⟨rfl, rfl⟩
    change cliffordMap (exampleR d) (exampleT d) (exampleCliffordPattern j r₁ h₁) 0 =
        cliffordMap (exampleR d) (exampleT d) (exampleCliffordPattern i r₂ h₂) 0 at hcl
    rw [cliffordMap_example_pauliZVec, cliffordMap_example_pauliZVec] at hcl
    change cliffordMap (exampleR d) (exampleT d) (exampleCliffordPattern j r₁ h₁) 0 = 0
    rw [cliffordMap_example_pauliZVec]
    rcases exampleCliffordPattern_eq_iff hcl with ⟨hji, _, _⟩ | ⟨hr1, hh1, _, _⟩
    · exact absurd hji.symm hij
    · exact (exampleCliffordPattern_eq_zero_iff j r₁ h₁).mpr ⟨hr1, hh1⟩

/-- **Two-step decoding recovery on `((5, d, 3))_d` (`deco5Eng.tex` line 348)**: for every
qudit index $i_0 \in \mathrm{Fin}\,5$, every error $E \in D_{i_0}$, and every nonzero codeword
$|\psi\rangle \in Q$, `twoStepDecodeOp` recovers $\widehat{E} = E$ and `twoStepDecodeState`
recovers $|\psi\rangle$. -/
theorem exampleCode5_decoder_recovers (d : ℕ) [NeZero d] (hd : 3 < d) (i₀ : Fin 5)
    {E : QuditSpace d 5 →ₗ[ℂ] QuditSpace d 5} (hE : E ∈ exampleDecoderSubgroup d i₀)
    {ψ : QuditSpace d 5} (hψ : ψ ∈ (exampleCode5 d hd).subspace) (hψ0 : ψ ≠ 0) :
    twoStepDecodeOp (by decide : 0 < 5) (exampleCode5 d hd).subspace
        (exampleDecoderSubgroup d) (fun _ ↦ 2) (exampleDecoderGen d)
        (exampleDecoderGen_mem d)
        (fun i b ↦ (exampleDecoderGen_orderOf d i b).symm ▸ NeZero.pos d) (E ψ) = E ∧
      twoStepDecodeState (by decide : 0 < 5) (exampleCode5 d hd).subspace
        (exampleDecoderSubgroup d) (fun _ ↦ 2) (exampleDecoderGen d)
        (exampleDecoderGen_mem d)
        (fun i b ↦ (exampleDecoderGen_orderOf d i b).symm ▸ NeZero.pos d) (E ψ) = ψ :=
  twoStepDecoder_recovers_error_from_orders_eq (by decide : 0 < 5) (exampleCode5 d hd).subspace
    (exampleDecoderSubgroup d) (⋃ k : Fin 5, (exampleDecoderSubgroup d k).carrier)
    (fun i _ hF hF1 ↦ exampleDecoderSubgroup_nondeg d hd i hF hF1)
    (exampleDecoderSubgroup_mem_nondegenerateComplement d hd)
    (fun _ ↦ 2) (exampleDecoderGen d) (exampleDecoderGen_mem d)
    (exampleDecoderGen_orderOf d) (exampleDecoderGen_generates d)
    (exampleDecoderGen_indep d) i₀ hE hψ hψ0

private lemma pauliXVec_single_exampleSeed (d : ℕ) [NeZero d] (i₀ : Fin 5) (r : ZMod d) :
    pauliXVec (Pi.single i₀ r) (exampleSeed d) =
      pauliZVec (exampleCliffordPattern i₀ (-r) 0) (exampleSeed d) := by
  have hω := (isPrimitiveRoot_stdPrimitiveRoot d).pow_eq_one
  ext x
  simp only [pauliXVec_apply, pauliZVec_apply, exampleSeed_apply]
  rw [mul_left_comm, ← TauCeti.pow_val_add hω]
  congr 2
  rw [exampleGraphPhase_sub_single]
  have hsum : ∑ l : Fin 5, exampleCliffordPattern i₀ (-r) 0 l * x l =
      -r * (x (i₀ + 1) + x (i₀ + 4)) := by
    fin_cases i₀
    all_goals simp [Fin.sum_univ_five, exampleCliffordPattern_apply]
    all_goals ring
  rw [hsum]
  exact congr_arg ZMod.val (by ring)

private lemma exampleCode5_pauliOp_weight1_codeword (d : ℕ) [NeZero d] (hd : 3 < d)
    (α : ℂ) (i₀ : Fin 5) (h r : ZMod d) (l : Fin d) :
    pauliOp α (Pi.single i₀ h) (Pi.single i₀ r) ((exampleCode5 d hd).codeword l) =
      (α * stdPrimitiveRoot d ^ (-(r * exampleWordZ d l i₀)).val) •
        pauliZVec (cliffordMap (exampleCode5 d hd).r (exampleCode5 d hd).t
          (Pi.single i₀ h) (Pi.single i₀ r)) ((exampleCode5 d hd).codeword l) := by
  have hcomm : pauliXVec (Pi.single i₀ r) * pauliZVec (exampleWordZ d l) =
      (stdPrimitiveRoot d ^ (-(r * exampleWordZ d l i₀)).val) •
        (pauliZVec (exampleWordZ d l) * pauliXVec (Pi.single i₀ r)) := by
    have h1 : pauliXVec (Pi.single i₀ r) = pauliOp (1 : ℂ) 0 (Pi.single i₀ r) := by
      simp [pauliOp_def]
    have h2 : pauliZVec (exampleWordZ d l) = pauliOp (1 : ℂ) (exampleWordZ d l) 0 := by
      simp [pauliOp_def]
    rw [h1, h2, pauliOp_comm]
    congr 2
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  have hcl : cliffordMap (exampleCode5 d hd).r (exampleCode5 d hd).t
      (Pi.single i₀ h) (Pi.single i₀ r) = exampleCliffordPattern i₀ (-r) h := by
    change cliffordMap (exampleR d) (exampleT d) (Pi.single i₀ h) (Pi.single i₀ r) = _
    exact cliffordMap_example_single d i₀ h r
  simp only [hcl, CWSCode.codeword_def, exampleCode5_wordOp, exampleCode5_seed]
  change (α • (pauliZVec (Pi.single i₀ h) * pauliXVec (Pi.single i₀ r)))
      (pauliZVec (exampleWordZ d l) (exampleSeed d)) = _
  have hadd : Pi.single i₀ h + exampleCliffordPattern i₀ (-r) 0 =
      exampleCliffordPattern i₀ (-r) h := by
    ext k
    simp only [Pi.add_apply, Pi.single_apply, exampleCliffordPattern_apply]
    split_ifs
    all_goals ring
  rw [LinearMap.smul_apply, mul_apply_eq_comp, ← mul_apply_eq_comp (pauliXVec _), hcomm,
    LinearMap.smul_apply, map_smul, smul_smul, mul_apply_eq_comp, pauliXVec_single_exampleSeed,
    ← mul_apply_eq_comp (pauliZVec (exampleWordZ d l)), pauliZVec_mul,
    add_comm (exampleWordZ d l), ← mul_apply_eq_comp (pauliZVec (Pi.single i₀ h)),
    pauliZVec_mul, ← add_assoc, hadd,
    ← mul_apply_eq_comp (pauliZVec (exampleCliffordPattern i₀ (-r) h)), pauliZVec_mul]

private lemma exampleCode5_subspace_repr {d : ℕ} [NeZero d] (hd : 3 < d)
    {ψ : QuditSpace d 5} (hψ : ψ ∈ (exampleCode5 d hd).subspace) :
    ψ = ∑ l : Fin d, ⟪(exampleCode5 d hd).codeword l, ψ⟫_ℂ • (exampleCode5 d hd).codeword l := by
  rw [CWSCode.subspace_def] at hψ
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨l₀, rfl⟩
    simp only [CWSCode.inner_codeword_eq_ite]
    rw [Finset.sum_eq_single l₀]
    · simp
    · intro l _ hl
      simp [hl]
    · simp
  | zero => simp
  | add x y _ _ hx hy =>
    simp_rw [inner_add_right, add_smul, Finset.sum_add_distrib]
    conv_lhs => rw [hx, hy]
  | smul c x _ hx =>
    simp_rw [inner_smul_right, ← smul_smul, ← Finset.smul_sum]
    conv_lhs => rw [hx]

/-- **Weight-1 phase reduction and two-step decoding recovery (`deco5Eng.tex` line 346 & 348)**:
every nonzero weight-1 error $E = \alpha Z_{i_0}^h X_{i_0}^r$ acting on a nonzero codeword
$|\psi\rangle \in Q$ equals $Z^{\mathrm{Cl}_S(E)} |\psi'\rangle$ for a nonzero codeword
$|\psi'\rangle \in Q$, and `twoStepDecodeOp` recovers the phase-equivalent syndrome operator
$Z^{\mathrm{Cl}_S(E)} \in D_{i_0}$. -/
theorem exampleCode5_decoder_recovers_weight1 (d : ℕ) [NeZero d] (hd : 3 < d)
    {α : ℂ} (hα : α ≠ 0) (i₀ : Fin 5) (h r : ZMod d)
    {ψ : QuditSpace d 5} (hψ : ψ ∈ (exampleCode5 d hd).subspace) (hψ0 : ψ ≠ 0) :
    twoStepDecodeOp (by decide : 0 < 5) (exampleCode5 d hd).subspace
        (exampleDecoderSubgroup d) (fun _ ↦ 2) (exampleDecoderGen d)
        (exampleDecoderGen_mem d)
        (fun i b ↦ (exampleDecoderGen_orderOf d i b).symm ▸ NeZero.pos d)
        (pauliOp α (Pi.single i₀ h) (Pi.single i₀ r) ψ) =
      pauliZVec (cliffordMap (exampleCode5 d hd).r (exampleCode5 d hd).t
        (Pi.single i₀ h) (Pi.single i₀ r)) := by
  let Q := exampleCode5 d hd
  let E := pauliOp α (Pi.single i₀ h) (Pi.single i₀ r)
  let Zcl := pauliZVec (cliffordMap Q.r Q.t (Pi.single i₀ h) (Pi.single i₀ r))
  let c : Fin d → ℂ := fun l ↦ α * stdPrimitiveRoot d ^ (-(r * exampleWordZ d l i₀)).val
  let ψ' : QuditSpace d 5 := ∑ l : Fin d, (c l * ⟪Q.codeword l, ψ⟫_ℂ) • Q.codeword l
  have hψ'Mem : ψ' ∈ Q.subspace :=
    Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Q.codeword_mem_subspace l)
  have hψ'Ne : ψ' ≠ 0 := by
    intro hzero
    apply hψ0
    rw [exampleCode5_subspace_repr hd hψ]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hinner := congr_arg (fun u : QuditSpace d 5 ↦ ⟪Q.codeword l, u⟫_ℂ) hzero
    simp only [ψ', inner_sum, inner_smul_right, CWSCode.inner_codeword_eq_ite, inner_zero_right]
      at hinner
    rw [Finset.sum_eq_single l] at hinner
    · simp only [↓reduceIte, mul_one] at hinner
      have hcNe : c l ≠ 0 := mul_ne_zero hα
        (pow_ne_zero _ ((isPrimitiveRoot_stdPrimitiveRoot d).ne_zero (NeZero.ne d)))
      rw [(mul_eq_zero.mp hinner).resolve_left hcNe, zero_smul]
    · intro l' _ hl'
      simp [hl'.symm]
    · simp
  have hEq : E ψ = Zcl ψ' := by
    conv_lhs => rw [exampleCode5_subspace_repr hd hψ]
    simp only [E, map_sum, map_smul, exampleCode5_pauliOp_weight1_codeword, smul_smul,
      Zcl, ψ']
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    simp only [c]
    ring
  have hZclMem : Zcl ∈ exampleDecoderSubgroup d i₀ := by
    rw [mem_exampleDecoderSubgroup_iff]
    refine ⟨-r, h, ?_⟩
    change pauliZVec (cliffordMap (exampleR d) (exampleT d) (Pi.single i₀ h) (Pi.single i₀ r)) = _
    rw [cliffordMap_example_single]
  rw [hEq]
  exact (exampleCode5_decoder_recovers d hd i₀ hZclMem hψ'Mem hψ'Ne).1

/-- **Two-step decoding measurement bound (`deco5Eng.tex` line 348)**: the decoder locates and
identifies any error on `((5, d, 3))_d` using at most $(5 - 1) + 2d = 4 + 2d$ projective
measurements. -/
theorem exampleCode5_decoder_measurementCount_le (d : ℕ) [NeZero d] (hd : 3 < d)
    (φ : QuditSpace d 5) :
    twoStepDecoderMeasurementCount (by decide : 0 < 5) (exampleCode5 d hd).subspace
        (exampleDecoderSubgroup d) (fun _ ↦ 2) (exampleDecoderGen d)
        (exampleDecoderGen_mem d)
        (fun i b ↦ (exampleDecoderGen_orderOf d i b).symm ▸ NeZero.pos d) φ ≤
      4 + 2 * d :=
  twoStepDecoder_measurementCount_le_of_order_eq (by decide : 0 < 5) (exampleCode5 d hd).subspace
    (exampleDecoderSubgroup d) (fun _ ↦ 2) (fun _ ↦ le_rfl) (exampleDecoderGen d)
    (exampleDecoderGen_mem d) (exampleDecoderGen_orderOf d) φ

end ExampleCodeDecoding

end Papers.arxiv_1204_2218
