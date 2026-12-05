module

public import Papers.arxiv_1204_2218.SubgroupProjectors

/-!
# Section VI: General Two-Step Quantum Decoder for Nonbinary CWS Codes

This module formalizes Section VI of *Decoder for Nonbinary CWS Quantum Codes*
(`arXiv:1204.2218v1`, lines 296–308, Eq. (11)):
- **Step 1a** (`twoStepDecoder_step1a`): given $\{D_j\}_{j \in \iota}$ with
  $D_{j'} \setminus \{1\} \subseteq \mathcal{E}_{\overline{D_j}}$ ($j \ne j'$), projective
  measurements onto $D_j(V)$ identify a subgroup $D_j$ containing the error $E$.
- **Step 1b** (`twoStepDecoder_step1b_iff`): $m$ projective measurements onto the punctured USt
  codes $D_j^l(V)$ identify the active support $S = \{l \mid k_l \ne 0\}$ and express $E$ in the
  reduced form $d_{i_0}^{k_0} \cdots d_{i_{t-1}}^{k_{t-1}}$ (Eq. (11),
  $0 < k_s < \mathrm{orderOf}(d_{i_s})$).
- **Step 2** (`twoStepDecoder_step2_iff`): projective measurements onto the union codes
  $\mathbb{D}_s^r(V)$ (via repaired Theorem V.3, `detecta2_repaired_lt_order`) uniquely recover
  each exponent $k_s$.
- **Exact recovery & cost bounds** (`twoStepDecoder_recovers_error`,
  `twoStepDecoder_recovers_error_from_orders_eq`, `twoStepDecoder_measurementCount_le`,
  `twoStepDecoder_measurementCount_le_of_order_eq`): $\widehat{E} = E$ and
  $\widehat{E}^\dagger (E|\psi\rangle) = |\psi\rangle$ in at most $(K - 1) + m d$ measurements.

## Main declarations

- `Papers.arxiv_1204_2218.twoStepDecoder_step1a`, `twoStepDecoder_step1b_iff`,
  `twoStepDecoder_step2_iff`: projective detection equivalences for Steps 1a, 1b, and 2.
- `Papers.arxiv_1204_2218.twoStepDecodeGroup`, `twoStepDecodeSupport`,
  `twoStepDecodeExponent`, `twoStepDecodeOp`, `twoStepDecodeState`: two-step decoder maps.
- `Papers.arxiv_1204_2218.twoStepDecoder_recovers_error`,
  `twoStepDecoder_recovers_error_from_orders_eq`: exact operator and state recovery theorems.
- `Papers.arxiv_1204_2218.twoStepDecoderMeasurementCount`, `twoStepDecoder_measurementCount_le`,
  `twoStepDecoder_measurementCount_le_of_order_eq`: projective measurement cost bounds.

## Source correspondence

- `deco5Eng.tex` (`arXiv:1204.2218v1`), Section VI (lines 296–308,
  Eq. (11)).

## Formalization notes

- Step 2 uses $0 < k_s < \mathrm{orderOf}(d_{i_s})$ from `detecta2_repaired_lt_order`,
  coinciding with $0 < k_s < d$ when $\mathrm{orderOf}(d_{i_s}) = d$
  (`twoStepDecoder_recovers_error_from_orders_eq`); see `Papers/arxiv-1204.2218/README.md`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_1204_2218


section TwoStepDecoder

private lemma orderedProd_eq_orderEmbOfFin {H : Type*} [Monoid H] :
    ∀ {m k : ℕ} (f : Fin m → H) (S : Finset (Fin m)) (hk : S.card = k),
      (∀ i : Fin m, i ∉ S → f i = 1) →
      orderedProd f = orderedProd (fun s : Fin k ↦ f (S.orderEmbOfFin hk s))
  | 0, k, _, S, hk, _ => by
    have hk0 : k = 0 := by
      have hsub : S = ∅ := Finset.eq_empty_of_forall_notMem fun x ↦ x.elim0
      rw [← hk, hsub, Finset.card_empty]
    subst hk0
    rfl
  | m + 1, k, f, S, hk, hS => by
    classical
    let succEmb : Fin m ↪o Fin (m + 1) :=
      { toFun := Fin.succ
        inj' := fun _ _ h ↦ Fin.succ_inj.mp h
        map_rel_iff' := Fin.succ_le_succ_iff }
    let S' : Finset (Fin m) := S.preimage Fin.succ (fun _ _ _ _ h ↦ Fin.succ_inj.mp h)
    have hsucc : ∀ x : Fin m, succEmb.toEmbedding x = x.succ := fun _ ↦ rfl
    have ih := orderedProd_eq_orderEmbOfFin (fun i : Fin m ↦ f i.succ) S' rfl
      fun i hi ↦ hS i.succ fun hmem ↦ hi (Finset.mem_preimage.mpr hmem)
    have hmemSucc : ∀ i : Fin m, i.succ ∈ S ↔ i ∈ S' := fun _ ↦ Finset.mem_preimage.symm
    by_cases h0 : (0 : Fin (m + 1)) ∈ S
    · have hset : S = insert (0 : Fin (m + 1)) (S'.map succEmb.toEmbedding) := by
        ext x
        induction x using Fin.cases with
        | zero => simp [h0]
        | succ i =>
          simp only [Finset.mem_insert, Fin.succ_ne_zero, Finset.mem_map, hsucc,
            Fin.succ_inj, exists_eq_right, false_or]
          exact hmemSucc i
      have hkSucc : k = S'.card + 1 := by
        rw [← hk, hset, Finset.card_insert_of_notMem (by simp [hsucc]), Finset.card_map]
      subst hkSucc
      let gFun : Fin (S'.card + 1) → Fin (m + 1) :=
        Fin.cases 0 fun s ↦ (S'.orderEmbOfFin rfl s).succ
      have hgStrict : StrictMono gFun := fun a b hab ↦ by
        induction a using Fin.cases with
        | zero =>
          induction b using Fin.cases with
          | zero => exact absurd hab (lt_irrefl _)
          | succ _ => exact Fin.succ_pos _
        | succ _ =>
          induction b using Fin.cases with
          | zero => exact absurd hab (not_lt_of_gt (Fin.succ_pos _))
          | succ _ =>
            simp only [gFun, Fin.cases_succ, Fin.succ_lt_succ_iff] at hab ⊢
            exact (S'.orderEmbOfFin rfl).strictMono hab
      let g : Fin (S'.card + 1) ↪o Fin (m + 1) := OrderEmbedding.ofStrictMono gFun hgStrict
      have hgMem : ∀ s : Fin (S'.card + 1), g s ∈ S := fun s ↦ by
        induction s using Fin.cases with
        | zero => exact h0
        | succ s => exact (hmemSucc _).mpr (Finset.orderEmbOfFin_mem S' rfl s)
      have hgEq : g = S.orderEmbOfFin hk := Finset.orderEmbOfFin_unique' hk hgMem
      have hpt0 : S.orderEmbOfFin hk 0 = 0 := by
        rw [← hgEq]
        rfl
      have hptSucc : ∀ s : Fin S'.card,
          S.orderEmbOfFin hk s.succ = (S'.orderEmbOfFin rfl s).succ := fun s ↦ by
        rw [← hgEq]
        rfl
      rw [orderedProd_succ, ih]
      conv_rhs => rw [orderedProd_succ, hpt0]
      congr 1
      exact orderedProd_congr fun s ↦ congr_arg f (hptSucc s).symm
    · have hset : S = S'.map succEmb.toEmbedding := by
        ext x
        induction x using Fin.cases with
        | zero => simp [h0, hsucc]
        | succ i =>
          simp only [Finset.mem_map, hsucc, Fin.succ_inj, exists_eq_right]
          exact hmemSucc i
      have hkEq : k = S'.card := by rw [← hk, hset, Finset.card_map]
      subst hkEq
      let g : Fin S'.card ↪o Fin (m + 1) := (S'.orderEmbOfFin rfl).trans succEmb
      have hgMem : ∀ s : Fin S'.card, g s ∈ S :=
        fun s ↦ (hmemSucc _).mpr (Finset.orderEmbOfFin_mem S' rfl s)
      have hgEq : g = S.orderEmbOfFin hk := Finset.orderEmbOfFin_unique' hk hgMem
      have hpt : ∀ s : Fin S'.card, S.orderEmbOfFin hk s = (S'.orderEmbOfFin rfl s).succ :=
        fun s ↦ by
          rw [← hgEq]
          rfl
      rw [orderedProd_succ, hS 0 h0, one_mul, ih]
      exact orderedProd_congr fun s ↦ congr_arg f (hpt s).symm

/-- **Step 1a Criterion (`deco5Eng.tex` line 300)**: given a family $\{D_j\}_{j \in \iota}$ of
abelian Pauli subgroups with $D_{j'} \setminus \{1\} \subseteq \mathcal{E}_{\overline{D_j}}$
for $j \ne j'$, for any $E \in D_{j^*}$ and any nonzero codeword $|\psi\rangle \in V$:
- at $j = j^*$, $P_{D_{j^*}(V)}(E|\psi\rangle) = E|\psi\rangle \ne 0$;
- at $j \ne j^*$ (when $E \ne 1$), $P_{D_j(V)}(E|\psi\rangle) = 0$ (and $D_j(V)$ detects $E$ by
  Theorem V.2 `detecta_ust_detects`). -/
theorem twoStepDecoder_step1a {d n : ℕ} {ι : Type*} [NeZero d]
    (V : Submodule ℂ (QuditSpace d n)) (D : ι → AbelianPauliSubgroup d n)
    (Eset : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    (hdisj : ∀ j j' : ι, j ≠ j' → ∀ F ∈ D j', F ≠ 1 →
      F ∈ nondegenerateComplement d n V Eset (D j).carrier)
    {j₀ : ι} {E : QuditSpace d n →ₗ[ℂ] QuditSpace d n} (hE : E ∈ D j₀)
    {ψ : QuditSpace d n} (hψ : ψ ∈ V) (hψ0 : ψ ≠ 0) :
    projectorOfSubspace (errorOrbitSubspace d n (D j₀).carrier V) (E ψ) ≠ 0 ∧
      (E ≠ 1 → ∀ j : ι, j ≠ j₀ →
        projectorOfSubspace (errorOrbitSubspace d n (D j).carrier V) (E ψ) = 0) := by
  refine ⟨?_, fun hEne j hjj₀ ↦ ?_⟩
  · exact projectorOfSubspace_errorOrbitSubspace_ne_zero_of_unitary V (D j₀).carrier
      hE ((D j₀).mem_unitary hE) hψ hψ0
  · exact projectorOfSubspace_ust_eq_zero_of_nondegenerateComplement V (D j) Eset
      (hdisj j j₀ hjj₀ E hE hEne) hψ

/-- **Step 1b Criterion (`deco5Eng.tex` lines 300–304)**: for an error
$E = \prod_{i=0}^{m-1} d_i^{e_i} \in D_j$ ($0 \le e_i < \mathrm{orderOf}(d_i)$) expressed in
independent generators $d_0, \dots, d_{m-1}$ of $D_j$, measurement on the punctured USt code
$D_j^l(V)$ satisfies
$P_{D_j^l(V)}(E|\psi\rangle) = 0 \iff e_l \ne 0 \iff 0 < e_l < \mathrm{orderOf}(d_l)$. -/
theorem twoStepDecoder_step1b_iff {d n m : ℕ} [NeZero d]
    (V : Submodule ℂ (QuditSpace d n)) (D : AbelianPauliSubgroup d n)
    (hnondeg : ∀ F ∈ D, F ≠ 1 → IsNondegenerateError V F)
    (dGen : Fin m → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hdMem : ∀ i : Fin m, dGen i ∈ D) (hdPos : ∀ i : Fin m, 0 < orderOf (dGen i))
    (hdIndep : ∀ k : Fin m → ℕ, (orderedProd fun i : Fin m ↦ dGen i ^ k i) = 1 →
      ∀ i : Fin m, orderOf (dGen i) ∣ k i)
    (e : Fin m → ℕ) (he : ∀ i : Fin m, e i < orderOf (dGen i))
    {ψ : QuditSpace d n} (hψ : ψ ∈ V) (hψ0 : ψ ≠ 0) (l : Fin m) :
    projectorOfSubspace
        (errorOrbitSubspace d n (puncturedSubgroup D dGen hdMem hdPos l).carrier V)
        ((orderedProd fun i : Fin m ↦ dGen i ^ e i) ψ) = 0 ↔
      e l ≠ 0 := by
  set E : QuditSpace d n →ₗ[ℂ] QuditSpace d n := orderedProd fun i : Fin m ↦ dGen i ^ e i
  set P : AbelianPauliSubgroup d n := puncturedSubgroup D dGen hdMem hdPos l
  constructor
  · intro hzero hel0
    have hmemP : E ∈ P :=
      (mem_puncturedSubgroup_iff D dGen hdMem hdPos l E).mpr ⟨e, hel0, he, rfl⟩
    exact projectorOfSubspace_errorOrbitSubspace_ne_zero_of_unitary V P.carrier
      hmemP (P.mem_unitary hmemP) hψ hψ0 hzero
  · intro helNe
    refine projectorOfSubspace_errorOrbitSubspace_eq_zero_of_nondegenerate V P.carrier ?_ hψ
    intro a ha
    rcases (mem_puncturedSubgroup_iff D dGen hdMem hdPos l a).mp ha with ⟨a', ha'l, _, rfl⟩
    have hcomm : ∀ i j : Fin m, Commute (dGen i) (dGen j) :=
      fun i j ↦ D.commute_mem (hdMem i) (hdMem j)
    have hunit : ∀ i : Fin m, dGen i ∈ unitary (QuditSpace d n →ₗ[ℂ] QuditSpace d n) :=
      fun i ↦ D.mem_unitary (hdMem i)
    let f : Fin m → ℕ := fun i ↦ (orderOf (dGen i) - 1) * a' i + e i + 0
    have hprod : LinearMap.adjoint (orderedProd fun i : Fin m ↦ dGen i ^ a' i) * E =
        orderedProd fun i : Fin m ↦ dGen i ^ f i := by
      have h1 := orderedProd_adjoint_pow_mul_pow dGen hcomm hunit hdPos a' e (fun _ ↦ 0)
      simpa [E, f] using h1
    rw [hprod]
    refine hnondeg _ (orderedProd_pow_mem_subgroup D dGen hdMem f) ?_
    intro h1
    have hdvd : orderOf (dGen l) ∣ f l := hdIndep f h1 l
    have hfl : f l = e l := by simp [f, ha'l]
    rw [hfl] at hdvd
    exact helNe (Nat.eq_zero_of_dvd_of_lt hdvd (he l))

/-- **Step 2 Criterion (`deco5Eng.tex` line 306 & Theorem V.3)**: given
active generators $d_{\mathrm{active}} : \mathrm{Fin}\,t \to (H \to_{\mathbb{C}} H)$ of orders
$o_s = \mathrm{orderOf}(d_{\mathrm{active}, s})$ and an error
$E = \prod_{s=0}^{t-1} d_{\mathrm{active}, s}^{k_s}$ with $0 < k_s < o_s$, for any
$s \in \mathrm{Fin}\,t$ and any candidate exponent $0 < r < o_s$, projective measurement onto the
union code $\mathbb{D}_s^r(V)$ satisfies
$P_{\mathbb{D}_s^r(V)}(E|\psi\rangle) \ne 0 \iff r = k_s$. -/
theorem twoStepDecoder_step2_iff {d n t : ℕ} [NeZero d]
    (V : Submodule ℂ (QuditSpace d n)) (D : AbelianPauliSubgroup d n)
    (hnondeg : ∀ F ∈ D, F ≠ 1 → IsNondegenerateError V F)
    (dActive : Fin t → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hdMem : ∀ s : Fin t, dActive s ∈ D) (hdPos : ∀ s : Fin t, 0 < orderOf (dActive s))
    (hdIndep : ∀ k : Fin t → ℕ, (orderedProd fun s : Fin t ↦ dActive s ^ k s) = 1 →
      ∀ s : Fin t, orderOf (dActive s) ∣ k s)
    (k : Fin t → ℕ) (hk : ∀ s : Fin t, 0 < k s ∧ k s < orderOf (dActive s))
    {ψ : QuditSpace d n} (hψ : ψ ∈ V) (hψ0 : ψ ≠ 0)
    (s : Fin t) (r : ℕ) (hr : 0 < r ∧ r < orderOf (dActive s)) :
    projectorOfSubspace
        (errorOrbitSubspace d n
          (generatorSliceSet dActive (fun i ↦ orderOf (dActive i)) s r) V)
        ((orderedProd fun i : Fin t ↦ dActive i ^ k i) ψ) ≠ 0 ↔
      r = k s := by
  let bound : Fin t → ℕ := fun i ↦ orderOf (dActive i)
  let E : QuditSpace d n →ₗ[ℂ] QuditSpace d n := orderedProd fun i : Fin t ↦ dActive i ^ k i
  have hEunit : E ∈ unitary (QuditSpace d n →ₗ[ℂ] QuditSpace d n) :=
    D.mem_unitary (orderedProd_pow_mem_subgroup D dActive hdMem k)
  constructor
  · intro hne
    by_contra hrk
    refine hne (projectorOfSubspace_errorOrbitSubspace_eq_zero_of_nondegenerate V
      (generatorSliceSet dActive bound s r) ?_ hψ)
    intro a ha
    rcases (mem_generatorSliceSet_iff dActive bound s r a).mp ha with ⟨⟨a', _, rfl⟩, haNot⟩
    have haF : (orderedProd fun i : Fin t ↦ dActive i ^ a' i) ∈
        generatorFixedCoordSet dActive bound s r := by
      by_contra hnot
      exact haNot ⟨⟨a', ‹_›, rfl⟩, hnot⟩
    rcases haF with ⟨b, hbs, _, hbEq⟩
    rw [hbEq]
    have hcomm : ∀ i j : Fin t, Commute (dActive i) (dActive j) :=
      fun i j ↦ D.commute_mem (hdMem i) (hdMem j)
    have hunit : ∀ i : Fin t, dActive i ∈ unitary (QuditSpace d n →ₗ[ℂ] QuditSpace d n) :=
      fun i ↦ D.mem_unitary (hdMem i)
    let f : Fin t → ℕ := fun i ↦ (bound i - 1) * b i + k i + 0
    have hprod : LinearMap.adjoint (orderedProd fun i : Fin t ↦ dActive i ^ b i) * E =
        orderedProd fun i : Fin t ↦ dActive i ^ f i := by
      have h1 := orderedProd_adjoint_pow_mul_pow dActive hcomm hunit hdPos b k (fun _ ↦ 0)
      simpa [E, bound, f] using h1
    rw [hprod]
    refine hnondeg _ (orderedProd_pow_mem_subgroup D dActive hdMem f) ?_
    intro h1
    have hdvd : bound s ∣ f s := hdIndep f h1 s
    have hfs : f s = (bound s - 1) * r + k s := by simp [f, hbs]
    rw [hfs] at hdvd
    have h1bs : 1 ≤ bound s := hdPos s
    have hrs : r < bound s := hr.2
    have hks : k s < bound s := (hk s).2
    rcases le_total r (k s) with hrle | hker
    · have heq : (bound s - 1) * r + k s = bound s * r + (k s - r) := by
        zify [h1bs, hrle]
        ring
      rw [heq] at hdvd
      have hdvd' : bound s ∣ k s - r := (Nat.dvd_add_right (dvd_mul_right _ _)).mp hdvd
      have h0 : k s - r = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
      exact hrk (by omega)
    · have heq : ((bound s - 1) * r + k s) + (r - k s) = bound s * r := by
        zify [h1bs, hker]
        ring
      have hdvd_sum : bound s ∣ ((bound s - 1) * r + k s) + (r - k s) := by
        rw [heq]
        exact dvd_mul_right _ _
      have hdvd' : bound s ∣ r - k s := (Nat.dvd_add_right hdvd).mp hdvd_sum
      have h0 : r - k s = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
      exact hrk (by omega)
  · rintro rfl
    have hE_slice : E ∈ generatorSliceSet dActive bound s (k s) :=
      generatorFixedCoordSet_subset_slice dActive bound s (k s) ⟨k, rfl, hk, rfl⟩
    exact projectorOfSubspace_errorOrbitSubspace_ne_zero_of_unitary V
      (generatorSliceSet dActive bound s (k s)) hE_slice hEunit hψ hψ0

/-- Step 1a subgroup selection function (`deco5Eng.tex` line 300): inspects at most
`numGroups - 1` subgroups $D_0, \dots, D_{\mathrm{numGroups}-2}$ and returns the first $j$ with
$P_{D_j(V)}(\varphi) \ne 0$, defaulting to $\mathrm{numGroups} - 1$ if all preceding projections
vanish. -/
noncomputable def twoStepDecodeGroup {d n numGroups : ℕ} [NeZero d] (hNum : 0 < numGroups)
    (V : Submodule ℂ (QuditSpace d n)) (D : Fin numGroups → AbelianPauliSubgroup d n)
    (φ : QuditSpace d n) : Fin numGroups := by
  classical
  let pred : Fin (numGroups - 1) → Prop := fun j ↦
    projectorOfSubspace (errorOrbitSubspace d n
      (D ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le _ _)⟩).carrier V) φ ≠ 0
  by_cases hEx : ∃ j : Fin (numGroups - 1), pred j
  · exact ⟨((Finset.univ.filter pred).min' ⟨hEx.choose, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hEx.choose_spec⟩⟩).val,
      lt_of_lt_of_le (Fin.isLt _) (Nat.sub_le _ _)⟩
  · exact ⟨numGroups - 1, Nat.sub_lt hNum one_pos⟩

/-- Unfolding identity for `twoStepDecodeGroup`. -/
lemma twoStepDecodeGroup_def {d n numGroups : ℕ} [NeZero d] (hNum : 0 < numGroups)
    (V : Submodule ℂ (QuditSpace d n)) (D : Fin numGroups → AbelianPauliSubgroup d n)
    (φ : QuditSpace d n) :
    twoStepDecodeGroup hNum V D φ = by
      classical
      let pred : Fin (numGroups - 1) → Prop := fun j ↦
        projectorOfSubspace (errorOrbitSubspace d n
          (D ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le _ _)⟩).carrier V) φ ≠ 0
      exact if hEx : ∃ j : Fin (numGroups - 1), pred j then
        ⟨((Finset.univ.filter pred).min' ⟨hEx.choose, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hEx.choose_spec⟩⟩).val,
          lt_of_lt_of_le (Fin.isLt _) (Nat.sub_le _ _)⟩
      else ⟨numGroups - 1, Nat.sub_lt hNum one_pos⟩ := by
  classical
  rfl

/-- Step 1b active generator support (`deco5Eng.tex` line 300): performs $m$ projective
measurements onto $D_j^l(V)$ ($l \in \mathrm{Fin}\,m$) and collects all generator indices $l$
whose projection vanishes. -/
noncomputable def twoStepDecodeSupport {d n m : ℕ} [NeZero d]
    (V : Submodule ℂ (QuditSpace d n)) (D : AbelianPauliSubgroup d n)
    (dGen : Fin m → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hdMem : ∀ i : Fin m, dGen i ∈ D) (hdPos : ∀ i : Fin m, 0 < orderOf (dGen i))
    (φ : QuditSpace d n) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun l : Fin m ↦
    projectorOfSubspace
      (errorOrbitSubspace d n (puncturedSubgroup D dGen hdMem hdPos l).carrier V) φ = 0

/-- Unfolding identity for `twoStepDecodeSupport`. -/
lemma twoStepDecodeSupport_def {d n m : ℕ} [NeZero d]
    (V : Submodule ℂ (QuditSpace d n)) (D : AbelianPauliSubgroup d n)
    (dGen : Fin m → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hdMem : ∀ i : Fin m, dGen i ∈ D) (hdPos : ∀ i : Fin m, 0 < orderOf (dGen i))
    (φ : QuditSpace d n) :
    twoStepDecodeSupport V D dGen hdMem hdPos φ = by
      classical
      exact Finset.univ.filter fun l : Fin m ↦
        projectorOfSubspace
          (errorOrbitSubspace d n
            (puncturedSubgroup D dGen hdMem hdPos l).carrier V) φ = 0 := by
  classical
  rfl

/-- Step 2 exponent recovery function (`deco5Eng.tex` line 306): for active generator index
$s \in \mathrm{Fin}\,t$, tests candidate exponents $0 < r < \mathrm{orderOf}(d_s)$ on union codes
$\mathbb{D}_s^r(V)$ and returns the matching exponent $r$. -/
noncomputable def twoStepDecodeExponent {d n t : ℕ} [NeZero d]
    (V : Submodule ℂ (QuditSpace d n))
    (dActive : Fin t → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (φ : QuditSpace d n) (s : Fin t) : ℕ := by
  classical
  let pred : ℕ → Prop := fun r ↦
    projectorOfSubspace
      (errorOrbitSubspace d n
        (generatorSliceSet dActive (fun i ↦ orderOf (dActive i)) s r) V) φ ≠ 0
  let cands : Finset ℕ := (Finset.Ico 1 (orderOf (dActive s))).filter pred
  exact if hne : cands.Nonempty then cands.min' hne else 1

/-- Unfolding identity for `twoStepDecodeExponent`. -/
lemma twoStepDecodeExponent_def {d n t : ℕ} [NeZero d]
    (V : Submodule ℂ (QuditSpace d n))
    (dActive : Fin t → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (φ : QuditSpace d n) (s : Fin t) :
    twoStepDecodeExponent V dActive φ s = by
      classical
      let pred : ℕ → Prop := fun r ↦
        projectorOfSubspace
          (errorOrbitSubspace d n
            (generatorSliceSet dActive (fun i ↦ orderOf (dActive i)) s r) V) φ ≠ 0
      let cands : Finset ℕ := (Finset.Ico 1 (orderOf (dActive s))).filter pred
      exact if hne : cands.Nonempty then cands.min' hne else 1 := by
  classical
  rfl

/-- Reconstructed error operator $\widehat{E} = d_{i_0}^{k_0} \cdots d_{i_{t-1}}^{k_{t-1}}$
produced by the two-step decoder (`deco5Eng.tex` lines 300–307, Eq. (11)). -/
noncomputable def twoStepDecodeOp {d n numGroups : ℕ} [NeZero d] (hNum : 0 < numGroups)
    (V : Submodule ℂ (QuditSpace d n)) (D : Fin numGroups → AbelianPauliSubgroup d n)
    (numGens : Fin numGroups → ℕ)
    (gens : ∀ j : Fin numGroups, Fin (numGens j) → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hgensMem : ∀ j, ∀ i, gens j i ∈ D j) (hgensPos : ∀ j, ∀ i, 0 < orderOf (gens j i))
    (φ : QuditSpace d n) : QuditSpace d n →ₗ[ℂ] QuditSpace d n :=
  let j := twoStepDecodeGroup hNum V D φ
  let S := twoStepDecodeSupport V (D j) (gens j) (hgensMem j) (hgensPos j) φ
  let dActive := fun s : Fin S.card ↦ gens j (S.orderEmbOfFin rfl s)
  orderedProd fun s : Fin S.card ↦ dActive s ^ twoStepDecodeExponent V dActive φ s

/-- Unfolding identity for `twoStepDecodeOp`. -/
lemma twoStepDecodeOp_def {d n numGroups : ℕ} [NeZero d] (hNum : 0 < numGroups)
    (V : Submodule ℂ (QuditSpace d n)) (D : Fin numGroups → AbelianPauliSubgroup d n)
    (numGens : Fin numGroups → ℕ)
    (gens : ∀ j : Fin numGroups, Fin (numGens j) → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hgensMem : ∀ j, ∀ i, gens j i ∈ D j) (hgensPos : ∀ j, ∀ i, 0 < orderOf (gens j i))
    (φ : QuditSpace d n) :
    twoStepDecodeOp hNum V D numGens gens hgensMem hgensPos φ =
      let j := twoStepDecodeGroup hNum V D φ
      let S := twoStepDecodeSupport V (D j) (gens j) (hgensMem j) (hgensPos j) φ
      let dActive := fun s : Fin S.card ↦ gens j (S.orderEmbOfFin rfl s)
      orderedProd fun s : Fin S.card ↦ dActive s ^ twoStepDecodeExponent V dActive φ s :=
  rfl

/-- Recovered quantum state $\widehat{E}^\dagger \varphi$ returned by the two-step decoder. -/
noncomputable def twoStepDecodeState {d n numGroups : ℕ} [NeZero d] (hNum : 0 < numGroups)
    (V : Submodule ℂ (QuditSpace d n)) (D : Fin numGroups → AbelianPauliSubgroup d n)
    (numGens : Fin numGroups → ℕ)
    (gens : ∀ j : Fin numGroups, Fin (numGens j) → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hgensMem : ∀ j, ∀ i, gens j i ∈ D j) (hgensPos : ∀ j, ∀ i, 0 < orderOf (gens j i))
    (φ : QuditSpace d n) : QuditSpace d n :=
  LinearMap.adjoint (twoStepDecodeOp hNum V D numGens gens hgensMem hgensPos φ) φ

/-- Unfolding identity for `twoStepDecodeState`. -/
lemma twoStepDecodeState_def {d n numGroups : ℕ} [NeZero d] (hNum : 0 < numGroups)
    (V : Submodule ℂ (QuditSpace d n)) (D : Fin numGroups → AbelianPauliSubgroup d n)
    (numGens : Fin numGroups → ℕ)
    (gens : ∀ j : Fin numGroups, Fin (numGens j) → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hgensMem : ∀ j, ∀ i, gens j i ∈ D j) (hgensPos : ∀ j, ∀ i, 0 < orderOf (gens j i))
    (φ : QuditSpace d n) :
    twoStepDecodeState hNum V D numGens gens hgensMem hgensPos φ =
      LinearMap.adjoint (twoStepDecodeOp hNum V D numGens gens hgensMem hgensPos φ) φ :=
  rfl

/-- Total number of projective measurements performed by the two-step decoder on corrupted state
$\varphi$: at most $(\mathrm{numGroups} - 1) + \mathrm{numGens}(j) +
\sum_{s=0}^{t-1} (\mathrm{orderOf}(d_{i_s}) - 1)$ (`deco5Eng.tex` lines 300–307 & 348). -/
noncomputable def twoStepDecoderMeasurementCount {d n numGroups : ℕ} [NeZero d]
    (hNum : 0 < numGroups) (V : Submodule ℂ (QuditSpace d n))
    (D : Fin numGroups → AbelianPauliSubgroup d n) (numGens : Fin numGroups → ℕ)
    (gens : ∀ j : Fin numGroups, Fin (numGens j) → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hgensMem : ∀ j, ∀ i, gens j i ∈ D j) (hgensPos : ∀ j, ∀ i, 0 < orderOf (gens j i))
    (φ : QuditSpace d n) : ℕ :=
  let j := twoStepDecodeGroup hNum V D φ
  let S := twoStepDecodeSupport V (D j) (gens j) (hgensMem j) (hgensPos j) φ
  (numGroups - 1) + numGens j +
    ∑ s : Fin S.card, (orderOf (gens j (S.orderEmbOfFin rfl s)) - 1)

/-- Unfolding identity for `twoStepDecoderMeasurementCount`. -/
lemma twoStepDecoderMeasurementCount_def {d n numGroups : ℕ} [NeZero d]
    (hNum : 0 < numGroups) (V : Submodule ℂ (QuditSpace d n))
    (D : Fin numGroups → AbelianPauliSubgroup d n) (numGens : Fin numGroups → ℕ)
    (gens : ∀ j : Fin numGroups, Fin (numGens j) → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hgensMem : ∀ j, ∀ i, gens j i ∈ D j) (hgensPos : ∀ j, ∀ i, 0 < orderOf (gens j i))
    (φ : QuditSpace d n) :
    twoStepDecoderMeasurementCount hNum V D numGens gens hgensMem hgensPos φ =
      let j := twoStepDecodeGroup hNum V D φ
      let S := twoStepDecodeSupport V (D j) (gens j) (hgensMem j) (hgensPos j) φ
      (numGroups - 1) + numGens j +
        ∑ s : Fin S.card, (orderOf (gens j (S.orderEmbOfFin rfl s)) - 1) :=
  rfl

/-- **Two-Step Decoder Recovery Theorem (`deco5Eng.tex` Section VI, lines 296–308, Eq. (11))**:
for a code $V \le \mathcal{H}_{d,n}$ and a family $\{D_j\}_{j \in \mathrm{Fin}\,K}$ ($K > 0$) of
abelian Pauli subgroups with pairwise nondegenerate complements
$D_{j'} \setminus \{1\} \subseteq \mathcal{E}_{\overline{D_j}}$ ($j \ne j'$), each generated by
independent elements $d_{j,0}, \dots, d_{j,m_j-1}$ of positive orders with $D_j \setminus \{1\}$
nondegenerate on $V$, `twoStepDecodeOp` recovers $\widehat{E} = E$ and `twoStepDecodeState`
recovers $\widehat{E}^\dagger (E|\psi\rangle) = |\psi\rangle$ for every $E \in D_{j_0}$ and
nonzero $|\psi\rangle \in V$. -/
theorem twoStepDecoder_recovers_error {d n numGroups : ℕ} [NeZero d] (hNum : 0 < numGroups)
    (V : Submodule ℂ (QuditSpace d n)) (D : Fin numGroups → AbelianPauliSubgroup d n)
    (Eset : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    (hnondeg : ∀ j : Fin numGroups, ∀ F ∈ D j, F ≠ 1 → IsNondegenerateError V F)
    (hdisj : ∀ j j' : Fin numGroups, j ≠ j' → ∀ F ∈ D j', F ≠ 1 →
      F ∈ nondegenerateComplement d n V Eset (D j).carrier)
    (numGens : Fin numGroups → ℕ)
    (gens : ∀ j : Fin numGroups, Fin (numGens j) → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hgensMem : ∀ j, ∀ i, gens j i ∈ D j) (hgensPos : ∀ j, ∀ i, 0 < orderOf (gens j i))
    (hgensGen : ∀ j : Fin numGroups, ∀ F ∈ D j,
      ∃ e : Fin (numGens j) → ℕ, (∀ i, e i < orderOf (gens j i)) ∧
        F = orderedProd fun i ↦ gens j i ^ e i)
    (hgensIndep : ∀ j : Fin numGroups, ∀ k : Fin (numGens j) → ℕ,
      (orderedProd fun i ↦ gens j i ^ k i) = 1 → ∀ i, orderOf (gens j i) ∣ k i)
    (j₀ : Fin numGroups) {E : QuditSpace d n →ₗ[ℂ] QuditSpace d n} (hE : E ∈ D j₀)
    {ψ : QuditSpace d n} (hψ : ψ ∈ V) (hψ0 : ψ ≠ 0) :
    twoStepDecodeOp hNum V D numGens gens hgensMem hgensPos (E ψ) = E ∧
      twoStepDecodeState hNum V D numGens gens hgensMem hgensPos (E ψ) = ψ := by
  classical
  set φ : QuditSpace d n := E ψ
  set j : Fin numGroups := twoStepDecodeGroup hNum V D φ
  have hjMem : E ∈ D j := by
    dsimp only [j, twoStepDecodeGroup]
    split_ifs with hEx
    · let pred : Fin (numGroups - 1) → Prop := fun j' ↦
        projectorOfSubspace (errorOrbitSubspace d n
          (D ⟨j'.val, lt_of_lt_of_le j'.isLt (Nat.sub_le _ _)⟩).carrier V) φ ≠ 0
      let s : Finset (Fin (numGroups - 1)) := Finset.univ.filter pred
      have hsne : s.Nonempty :=
        ⟨hEx.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEx.choose_spec⟩⟩
      have hpred : projectorOfSubspace (errorOrbitSubspace d n
          (D ⟨(s.min' hsne).val, lt_of_lt_of_le (Fin.isLt _) (Nat.sub_le _ _)⟩).carrier V)
          (E ψ) ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem s hsne)).2
      by_cases hE1 : E = 1
      · rw [hE1]
        exact (D _).one_mem
      · by_cases hjEq : (⟨(s.min' hsne).val,
            lt_of_lt_of_le (Fin.isLt _) (Nat.sub_le _ _)⟩ : Fin numGroups) = j₀
        · rwa [hjEq]
        · exact absurd ((twoStepDecoder_step1a V D Eset hdisj hE hψ hψ0).2 hE1
            ⟨(s.min' hsne).val, lt_of_lt_of_le (Fin.isLt _) (Nat.sub_le _ _)⟩ hjEq) hpred
    · push Not at hEx
      by_cases hj₀_lt : j₀.val < numGroups - 1
      · exact absurd (hEx ⟨j₀.val, hj₀_lt⟩) (twoStepDecoder_step1a V D Eset hdisj hE hψ hψ0).1
      · have hj₀_eq : j₀ = ⟨numGroups - 1, Nat.sub_lt hNum one_pos⟩ := by
          ext
          simp only
          omega
        rwa [← hj₀_eq]
  rcases hgensGen j E hjMem with ⟨e, heBnd, hEprod⟩
  set S : Finset (Fin (numGens j)) :=
    twoStepDecodeSupport V (D j) (gens j) (hgensMem j) (hgensPos j) φ
  have hSmem : ∀ i : Fin (numGens j), i ∈ S ↔ e i ≠ 0 := fun i ↦ by
    dsimp only [S, twoStepDecodeSupport, φ]
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ i), hEprod]
    exact twoStepDecoder_step1b_iff V (D j) (hnondeg j) (gens j) (hgensMem j) (hgensPos j)
      (hgensIndep j) e heBnd hψ hψ0 i
  set emb : Fin S.card ↪o Fin (numGens j) := S.orderEmbOfFin rfl
  set dActive : Fin S.card → QuditSpace d n →ₗ[ℂ] QuditSpace d n := fun s ↦ gens j (emb s)
  have hdActiveMem : ∀ s : Fin S.card, dActive s ∈ D j := fun s ↦ hgensMem j (emb s)
  have hdActivePos : ∀ s : Fin S.card, 0 < orderOf (dActive s) := fun s ↦ hgensPos j (emb s)
  have hdActiveIndep : ∀ k : Fin S.card → ℕ,
      (orderedProd fun s : Fin S.card ↦ dActive s ^ k s) = 1 →
      ∀ s : Fin S.card, orderOf (dActive s) ∣ k s := by
    intro k hk1 s
    let kFull : Fin (numGens j) → ℕ := fun i ↦
      if hi : i ∈ S then k ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) else 0
    have hprodFull : (orderedProd fun i : Fin (numGens j) ↦ gens j i ^ kFull i) = 1 := by
      have hSfull : ∀ i : Fin (numGens j), i ∉ S → gens j i ^ kFull i = 1 :=
        fun i hi ↦ by simp [kFull, hi]
      rw [orderedProd_eq_orderEmbOfFin (fun i ↦ gens j i ^ kFull i) S rfl hSfull]
      have hcongr : (orderedProd fun s' : Fin S.card ↦ gens j (S.orderEmbOfFin rfl s') ^
          kFull (S.orderEmbOfFin rfl s')) =
          orderedProd fun s' : Fin S.card ↦ dActive s' ^ k s' := by
        refine orderedProd_congr fun s' ↦ ?_
        have hs'Mem : S.orderEmbOfFin rfl s' ∈ S := Finset.orderEmbOfFin_mem S rfl s'
        have hsymm : (S.orderIsoOfFin rfl).symm ⟨S.orderEmbOfFin rfl s', hs'Mem⟩ = s' :=
          (S.orderIsoOfFin rfl).symm_apply_apply s'
        simp [kFull, hs'Mem, hsymm, dActive, emb]
      rw [hcongr, hk1]
    have hdvd := hgensIndep j kFull hprodFull (emb s)
    have hsMem : emb s ∈ S := Finset.orderEmbOfFin_mem S rfl s
    have hsymm : (S.orderIsoOfFin rfl).symm ⟨emb s, hsMem⟩ = s :=
      (S.orderIsoOfFin rfl).symm_apply_apply s
    have hkEq : kFull (emb s) = k s := by simp [kFull, hsMem, hsymm]
    rwa [hkEq] at hdvd
  have hEActive : E = orderedProd fun s : Fin S.card ↦ dActive s ^ e (emb s) := by
    rw [hEprod]
    refine orderedProd_eq_orderEmbOfFin (fun i ↦ gens j i ^ e i) S rfl fun i hi ↦ ?_
    have hei0 : e i = 0 := by
      by_contra hne
      exact hi ((hSmem i).mpr hne)
    rw [hei0, pow_zero]
  have heActiveBnd : ∀ s : Fin S.card, 0 < e (emb s) ∧ e (emb s) < orderOf (dActive s) :=
    fun s ↦ ⟨Nat.pos_of_ne_zero ((hSmem (emb s)).mp (Finset.orderEmbOfFin_mem S rfl s)),
      heBnd (emb s)⟩
  have hkHat : ∀ s : Fin S.card, twoStepDecodeExponent V dActive φ s = e (emb s) := by
    intro s
    dsimp only [twoStepDecodeExponent]
    let pred : ℕ → Prop := fun r ↦ projectorOfSubspace (errorOrbitSubspace d n
      (generatorSliceSet dActive (fun i ↦ orderOf (dActive i)) s r) V) φ ≠ 0
    let cands : Finset ℕ := (Finset.Ico 1 (orderOf (dActive s))).filter pred
    have hmemTarget : e (emb s) ∈ cands := by
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨(heActiveBnd s).1, (heActiveBnd s).2⟩, ?_⟩
      change projectorOfSubspace (errorOrbitSubspace d n
        (generatorSliceSet dActive (fun i ↦ orderOf (dActive i)) s (e (emb s))) V) (E ψ) ≠ 0
      rw [hEActive]
      exact (twoStepDecoder_step2_iff V (D j) (hnondeg j) dActive hdActiveMem hdActivePos
        hdActiveIndep (fun i ↦ e (emb i)) heActiveBnd hψ hψ0 s (e (emb s))
        (heActiveBnd s)).mpr rfl
    have hne : cands.Nonempty := ⟨e (emb s), hmemTarget⟩
    split_ifs with hne'
    · have hminMem := Finset.min'_mem cands hne'
      rw [Finset.mem_filter, Finset.mem_Ico] at hminMem
      have hpredMin : projectorOfSubspace (errorOrbitSubspace d n
          (generatorSliceSet dActive (fun i ↦ orderOf (dActive i)) s (cands.min' hne')) V)
          (E ψ) ≠ 0 := hminMem.2
      rw [hEActive] at hpredMin
      exact (twoStepDecoder_step2_iff V (D j) (hnondeg j) dActive hdActiveMem hdActivePos
        hdActiveIndep (fun i ↦ e (emb i)) heActiveBnd hψ hψ0 s (cands.min' hne')
        hminMem.1).mp hpredMin
    · exact absurd hne hne'
  have hOp : twoStepDecodeOp hNum V D numGens gens hgensMem hgensPos φ = E := by
    rw [twoStepDecodeOp_def]
    exact (orderedProd_congr fun s ↦ congr_arg (dActive s ^ ·) (hkHat s)).trans hEActive.symm
  refine ⟨hOp, ?_⟩
  rw [twoStepDecodeState_def, hOp]
  have hadj : LinearMap.adjoint E * E = 1 := (Unitary.mem_iff.mp ((D j₀).mem_unitary hE)).1
  change (LinearMap.adjoint E * E) ψ = ψ
  rw [hadj]
  rfl

/-- Full-order specialization of `twoStepDecoder_recovers_error` (`deco5Eng.tex` lines 300–308):
when every generator $d_{j,i}$ has order exactly $d$ and exponents satisfy $0 \le e_i < d$, the
two-step decoder recovers both $E$ and $|\psi\rangle$. -/
theorem twoStepDecoder_recovers_error_from_orders_eq {d n numGroups : ℕ} [NeZero d]
    (hNum : 0 < numGroups) (V : Submodule ℂ (QuditSpace d n))
    (D : Fin numGroups → AbelianPauliSubgroup d n)
    (Eset : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n))
    (hnondeg : ∀ j : Fin numGroups, ∀ F ∈ D j, F ≠ 1 → IsNondegenerateError V F)
    (hdisj : ∀ j j' : Fin numGroups, j ≠ j' → ∀ F ∈ D j', F ≠ 1 →
      F ∈ nondegenerateComplement d n V Eset (D j).carrier)
    (numGens : Fin numGroups → ℕ)
    (gens : ∀ j : Fin numGroups, Fin (numGens j) → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hgensMem : ∀ j, ∀ i, gens j i ∈ D j) (hgensOrd : ∀ j, ∀ i, orderOf (gens j i) = d)
    (hgensGen : ∀ j : Fin numGroups, ∀ F ∈ D j,
      ∃ e : Fin (numGens j) → ℕ, (∀ i, e i < d) ∧ F = orderedProd fun i ↦ gens j i ^ e i)
    (hgensIndep : ∀ j : Fin numGroups, ∀ k : Fin (numGens j) → ℕ,
      (orderedProd fun i ↦ gens j i ^ k i) = 1 → ∀ i, d ∣ k i)
    (j₀ : Fin numGroups) {E : QuditSpace d n →ₗ[ℂ] QuditSpace d n} (hE : E ∈ D j₀)
    {ψ : QuditSpace d n} (hψ : ψ ∈ V) (hψ0 : ψ ≠ 0) :
    twoStepDecodeOp hNum V D numGens gens hgensMem
        (fun j i ↦ (hgensOrd j i).symm ▸ NeZero.pos d) (E ψ) = E ∧
      twoStepDecodeState hNum V D numGens gens hgensMem
        (fun j i ↦ (hgensOrd j i).symm ▸ NeZero.pos d) (E ψ) = ψ :=
  twoStepDecoder_recovers_error hNum V D Eset hnondeg hdisj numGens gens hgensMem
    (fun j i ↦ (hgensOrd j i).symm ▸ NeZero.pos d)
    (fun j F hF ↦ by
      rcases hgensGen j F hF with ⟨e, he, rfl⟩
      exact ⟨e, fun i ↦ (hgensOrd j i).symm ▸ he i, rfl⟩)
    (fun j k hk i ↦ (hgensOrd j i).symm ▸ hgensIndep j k hk i)
    j₀ hE hψ hψ0

/-- Projective measurement cost bound (`deco5Eng.tex` lines 300–308 & 348): when every generator
$d_{j,i}$ has order at most $d$, the total number of projective measurements performed by the
two-step decoder is at most $(\mathrm{numGroups} - 1) + m \cdot d$. -/
theorem twoStepDecoder_measurementCount_le {d n numGroups m : ℕ} [NeZero d]
    (hNum : 0 < numGroups) (V : Submodule ℂ (QuditSpace d n))
    (D : Fin numGroups → AbelianPauliSubgroup d n) (numGens : Fin numGroups → ℕ)
    (hm : ∀ j : Fin numGroups, numGens j ≤ m)
    (gens : ∀ j : Fin numGroups, Fin (numGens j) → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hgensMem : ∀ j, ∀ i, gens j i ∈ D j) (hgensPos : ∀ j, ∀ i, 0 < orderOf (gens j i))
    (hgensOrd : ∀ j, ∀ i, orderOf (gens j i) ≤ d) (φ : QuditSpace d n) :
    twoStepDecoderMeasurementCount hNum V D numGens gens hgensMem hgensPos φ ≤
      (numGroups - 1) + m * d := by
  let j := twoStepDecodeGroup hNum V D φ
  let S := twoStepDecodeSupport V (D j) (gens j) (hgensMem j) (hgensPos j) φ
  let emb := S.orderEmbOfFin rfl
  have hScard : S.card ≤ m := (Finset.card_le_univ S).trans (by simpa using hm j)
  have hsum : (∑ s : Fin S.card, (orderOf (gens j (emb s)) - 1)) ≤ m * (d - 1) :=
    (Finset.sum_le_sum fun s _ ↦ Nat.sub_le_sub_right (hgensOrd j (emb s)) 1).trans
      (by simpa using Nat.mul_le_mul_right (d - 1) hScard)
  have hmj : numGens j ≤ m := hm j
  have hdPos : 1 ≤ d := NeZero.pos d
  calc
    twoStepDecoderMeasurementCount hNum V D numGens gens hgensMem hgensPos φ
      = (numGroups - 1) + numGens j + ∑ s : Fin S.card, (orderOf (gens j (emb s)) - 1) := rfl
    _ ≤ (numGroups - 1) + m + m * (d - 1) := by gcongr
    _ = (numGroups - 1) + m * d := by
      zify [hdPos]
      ring

/-- Projective measurement cost bound specialized to order-$d$ generators (`deco5Eng.tex` line
348). -/
theorem twoStepDecoder_measurementCount_le_of_order_eq {d n numGroups m : ℕ} [NeZero d]
    (hNum : 0 < numGroups) (V : Submodule ℂ (QuditSpace d n))
    (D : Fin numGroups → AbelianPauliSubgroup d n) (numGens : Fin numGroups → ℕ)
    (hm : ∀ j : Fin numGroups, numGens j ≤ m)
    (gens : ∀ j : Fin numGroups, Fin (numGens j) → QuditSpace d n →ₗ[ℂ] QuditSpace d n)
    (hgensMem : ∀ j, ∀ i, gens j i ∈ D j) (hgensOrd : ∀ j, ∀ i, orderOf (gens j i) = d)
    (φ : QuditSpace d n) :
    twoStepDecoderMeasurementCount hNum V D numGens gens hgensMem
        (fun j i ↦ (hgensOrd j i).symm ▸ NeZero.pos d) φ ≤
      (numGroups - 1) + m * d :=
  twoStepDecoder_measurementCount_le hNum V D numGens hm gens hgensMem _
    (fun j i ↦ (hgensOrd j i).le) φ

end TwoStepDecoder

end Papers.arxiv_1204_2218
