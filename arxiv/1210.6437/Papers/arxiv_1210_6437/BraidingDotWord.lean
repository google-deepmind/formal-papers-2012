/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.BraidingBlockWord
public import Papers.arxiv_1210_6437.BraidingDotMonoidal
public import TauCeti.GroupTheory.Coxeter.Matsumoto

/-!
# Words in the Generators $T_i$ in $\dot{U}^n(\mathfrak{gl}_\bullet)$

§6.1 of Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`)
defines the braiding of $\dot{U}^n(\mathfrak{gl}_\bullet)$ as
$\beta_{\underline{k}, \underline{l}} = T_w \mathbf{1}_{\underline{k}\,\underline{l}}$, where $T_w$
is a product of the generators $T_i$ along a reduced word of a permutation $w$. This file
provides the vocabulary for such products.

- `dotShiftFunctor_map_lusztigT''`, `dotTruncWhiskerLeft_map_braidGenT`,
  `dotTruncWhiskerRight_map_braidGenT`: the whiskering functors of $\dot{U}^n(\mathfrak{gl}_m)$
  send $T_i \mathbf{1}_{\underline{k}}$ to the generator with shifted index.
- `DotUqGlBullet.braidT v i X Y`: the generator $T_{i+1} \mathbf{1}_X : X \to Y$ (`braidGenT`) as
  a morphism of $\dot{U}^n(\mathfrak{gl}_\bullet)$ between an arbitrary pair of objects, with
  indices counted from zero.
- `DotUqGlBullet.whiskerLeft_braidT`, `DotUqGlBullet.braidT_whiskerRight`:
  $X \lhd T_i \mathbf{1}_Y = T_{|X| + i} \mathbf{1}_{X \otimes Y}$ and
  $T_i \mathbf{1}_X \rhd Y = T_i \mathbf{1}_{X \otimes Y}$.
- `DotUqGlBullet.swap`, `DotUqGlBullet.swapWord`: the action of the simple reflections, and of
  a word in them, on objects.
- `DotUqGlBullet.braidTWord v w X Y`: the product of the generators $T_i$ along the word $w$, as
  a morphism $X \to Y$, with its compatibility with concatenation of words
  (`DotUqGlBullet.braidTWord_append`) and with whiskering
  (`DotUqGlBullet.whiskerLeft_braidTWord`, `DotUqGlBullet.braidTWord_whiskerRight`).
- `DotUqGlBullet.braidTWord_eq_of_isReduced`: for a Coxeter system of type $A_{m-1}$, the
  product along a reduced word depends only on the element the word represents, so that
  $T_w \mathbf{1}_X$ is well defined. This is Matsumoto's theorem
  (`TauCeti.braidEquivalent_of_isReduced_wordProd_eq`) applied to the braid and commutation
  relations of Lemma 6.1.2 (`DotUqGlBullet.braidT_braid_rel`, `DotUqGlBullet.braidT_comm`).

The braiding of $\dot{U}^n(\mathfrak{gl}_\bullet)$ in Theorem 6.1.4, and hence the statement of
Theorem 6.2.1, is phrased in terms of $T_w$; `BraidingDot` identifies its recursively defined
braiding with `braidTWord` along the standard reduced word `DotUqGlBullet.blockWord` of the block
permutation (`BraidingBlockWord`), and hence along every reduced word of it.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

variable {K : Type u} [Field K]

/-! ### Whiskering the generators $T_i$ in $\dot{U}^n(\mathfrak{gl}_m)$ -/

section Trunc

open DotUqGlTrunc

/-- A contiguous shift embedding sends Lusztig's element
$T''_{i,-1} \mathbf{1}_{\underline{k}} : \underline{k} \to \underline{l}$ to the element with
shifted index between the embedded weights. -/
theorem dotShiftFunctor_map_lusztigT'' (q : K) {m M n : ℕ} (S : DotShiftSpec m M n)
    (i : Fin (m - 1)) (k l : GlWeight m) :
    (dotShiftFunctor (K := K) q S).map (lusztigT'' (q := q) (n := n) i k l) =
      lusztigT'' ⟨S.shift + i.val, by have := S.hshift; omega⟩ (S.embed k) (S.embed l) := by
  simp only [lusztigT''_def, Functor.map_sum, Functor.map_smul, Functor.map_comp,
    dotShiftFunctor_map_divE, dotShiftFunctor_map_divF, S.embed_pairing]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ ?_
  have key : ∀ {w₁ w₁' w₂ w₂' : GlWeight M}, w₁ = w₁' → w₂ = w₂' →
      ((-1 : K) ^ b * q ^ ((a : ℤ) * (c : ℤ) - (b : ℤ))) •
          (divE (q := q) (n := n) ⟨S.shift + i.val, by have := S.hshift; omega⟩ c (S.embed k) w₁ ≫
            divF ⟨S.shift + i.val, by have := S.hshift; omega⟩ b w₁ w₂ ≫
            divE ⟨S.shift + i.val, by have := S.hshift; omega⟩ a w₂ (S.embed l)) =
        ((-1 : K) ^ b * q ^ ((a : ℤ) * (c : ℤ) - (b : ℤ))) •
          (divE ⟨S.shift + i.val, by have := S.hshift; omega⟩ c (S.embed k) w₁' ≫
            divF ⟨S.shift + i.val, by have := S.hshift; omega⟩ b w₁' w₂' ≫
            divE ⟨S.shift + i.val, by have := S.hshift; omega⟩ a w₂' (S.embed l)) := by
    rintro _ _ _ _ rfl rfl
    rfl
  exact key (S.embed_add k i c) (by rw [S.embed_sub, S.embed_add])

/-- A contiguous shift embedding that preserves the entries $k_i$ and $k_{i+1}$ sends the
generator $T_i \mathbf{1}_{\underline{k}} : \underline{k} \to \underline{l}$ to the generator with
shifted index between the embedded weights: the scalar in the definition of
$T_i \mathbf{1}_{\underline{k}}$ depends only on $k_i$ and $k_{i+1}$. -/
theorem dotShiftFunctor_map_braidGenT (q : K) (v : Kˣ) {m M n : ℕ} (S : DotShiftSpec m M n)
    (i : Fin (m - 1)) (k l : GlWeight m)
    (h₀ : S.embed k ⟨S.shift + i.val, by have := S.hshift; omega⟩ = k ⟨i.val, by omega⟩)
    (h₁ : S.embed k ⟨S.shift + i.val + 1, by have := S.hshift; omega⟩ =
      k ⟨i.val + 1, by omega⟩) :
    (dotShiftFunctor (K := K) q S).map (braidGenT (q := q) v (n := n) i k l) =
      braidGenT v ⟨S.shift + i.val, by have := S.hshift; omega⟩ (S.embed k) (S.embed l) := by
  rw [braidGenT_def, braidGenT_def, Functor.map_smul, dotShiftFunctor_map_lusztigT'']
  simp only [h₀, h₁]
  rfl

/-- Left whiskering by $\underline{k}$ sends $T_i \mathbf{1}_{\underline{l}}$ to
$T_{m_1 + i} \mathbf{1}_{\underline{k}\,\underline{l}}$. -/
theorem dotTruncWhiskerLeft_map_braidGenT (q : K) (v : Kˣ) {m₁ m₂ n : ℕ} (k : GlWeight m₁)
    (i : Fin (m₂ - 1)) (l l' : GlWeight m₂) :
    (dotTruncWhiskerLeft (K := K) q n k).map (braidGenT (q := q) v (n := n) i l l') =
      braidGenT v ⟨m₁ + i.val, by omega⟩ (glPrepend k l) (glPrepend k l') :=
  dotShiftFunctor_map_braidGenT q v (dotWhiskerLeftSpec n k) i l l'
    ((glPrepend_apply_ge k l ⟨m₁ + i.val, by omega⟩ (Nat.le_add_right _ _)).trans
      (congrArg l (Fin.ext (Nat.add_sub_cancel_left ..))))
    ((glPrepend_apply_ge k l ⟨m₁ + i.val + 1, by omega⟩ (by dsimp only; omega)).trans
      (congrArg l (Fin.ext (by dsimp only; omega))))

/-- Right whiskering by $\underline{l}$ sends $T_i \mathbf{1}_{\underline{k}}$ to
$T_i \mathbf{1}_{\underline{k}\,\underline{l}}$. -/
theorem dotTruncWhiskerRight_map_braidGenT (q : K) (v : Kˣ) {m₁ m₂ n : ℕ} (l : GlWeight m₂)
    (i : Fin (m₁ - 1)) (k k' : GlWeight m₁) :
    (dotTruncWhiskerRight (K := K) q n l).map (braidGenT (q := q) v (n := n) i k k') =
      braidGenT v ⟨i.val, by omega⟩ (glPrepend k l) (glPrepend k' l) := by
  refine (dotShiftFunctor_map_braidGenT q v (dotWhiskerRightSpec (m₁ := m₁) n l) i k k'
    ((congrArg (glPrepend k l) (Fin.ext (Nat.zero_add _))).trans
      (glPrepend_apply_lt k l ⟨i.val, by omega⟩ (by dsimp only; omega)))
    ((congrArg (glPrepend k l) (Fin.ext (by dsimp only [dotWhiskerRightSpec]; omega))).trans
      (glPrepend_apply_lt k l ⟨i.val + 1, by omega⟩ (by dsimp only; omega)))).trans ?_
  exact congrArg (braidGenT v · (glPrepend k l) (glPrepend k' l)) (Fin.ext (Nat.zero_add _))

/-- The simple reflection $s_{m_1 + i}$ of a concatenation $\underline{k}\,\underline{l}$ is the
concatenation of $\underline{k}$ and $s_i(\underline{l})$. -/
theorem swapWeight_glPrepend_right {m₁ m₂ : ℕ} (k : GlWeight m₁) (l : GlWeight m₂)
    (i : Fin (m₂ - 1)) :
    swapWeight ⟨m₁ + i.val, by omega⟩ (glPrepend k l) = glPrepend k (swapWeight i l) := by
  funext ⟨j, hjm⟩
  by_cases hj : j < m₁
  · rw [swapWeight_apply_other _ _ _ (by dsimp only; omega) (by dsimp only; omega),
      glPrepend_apply_lt _ _ _ hj, glPrepend_apply_lt _ _ _ hj]
  · have hj' : m₁ ≤ j := not_lt.mp hj
    rw [glPrepend_apply_ge _ _ ⟨j, hjm⟩ hj']
    by_cases h0 : j = m₁ + i.val
    · subst h0
      rw [swapWeight_apply_left, glPrepend_apply_ge _ _ _ (by dsimp only; omega)]
      exact (congrArg l (Fin.ext (by dsimp only; omega))).trans
        ((swapWeight_apply_left i l).symm.trans
          (congrArg (swapWeight i l) (Fin.ext (by dsimp only; omega))))
    · by_cases h1 : j = m₁ + i.val + 1
      · subst h1
        rw [swapWeight_apply_right, glPrepend_apply_ge _ _ _ (by dsimp only; omega)]
        exact (congrArg l (Fin.ext (by dsimp only; omega))).trans
          ((swapWeight_apply_right i l).symm.trans
            (congrArg (swapWeight i l) (Fin.ext (by dsimp only; omega))))
      · rw [swapWeight_apply_other _ _ _ h0 h1, glPrepend_apply_ge _ _ ⟨j, hjm⟩ hj',
          swapWeight_apply_other _ _ _ (by dsimp only; omega) (by dsimp only; omega)]

/-- The simple reflection $s_i$ of a concatenation $\underline{k}\,\underline{l}$, for $i$ an
index of $\underline{k}$, is the concatenation of $s_i(\underline{k})$ and $\underline{l}$. -/
theorem swapWeight_glPrepend_left {m₁ m₂ : ℕ} (k : GlWeight m₁) (l : GlWeight m₂)
    (i : Fin (m₁ - 1)) :
    swapWeight ⟨i.val, by omega⟩ (glPrepend k l) = glPrepend (swapWeight i k) l := by
  funext ⟨j, hjm⟩
  by_cases hj : j < m₁
  · rw [glPrepend_apply_lt _ _ ⟨j, hjm⟩ hj]
    by_cases h0 : j = i.val
    · subst h0
      rw [swapWeight_apply_left, glPrepend_apply_lt _ _ _ (by dsimp only; omega)]
      exact (swapWeight_apply_left i k).symm
    · by_cases h1 : j = i.val + 1
      · subst h1
        rw [swapWeight_apply_right, glPrepend_apply_lt _ _ _ (by dsimp only; omega)]
        exact (swapWeight_apply_right i k).symm
      · rw [swapWeight_apply_other _ _ _ h0 h1, glPrepend_apply_lt _ _ ⟨j, hjm⟩ hj,
          swapWeight_apply_other _ _ _ h0 h1]
  · have hj' : m₁ ≤ j := not_lt.mp hj
    rw [swapWeight_apply_other _ _ _ (by dsimp only; omega) (by dsimp only; omega),
      glPrepend_apply_ge _ _ ⟨j, hjm⟩ hj', glPrepend_apply_ge _ _ ⟨j, hjm⟩ hj']

/-- The braid relation $s_i s_j s_i = s_j s_i s_j$ for adjacent simple reflections of a weight. -/
theorem swapWeight_braid {m : ℕ} {i j : Fin (m - 1)} (hij : i.val + 1 = j.val) (k : GlWeight m) :
    swapWeight i (swapWeight j (swapWeight i k)) =
      swapWeight j (swapWeight i (swapWeight j k)) := by
  funext x
  obtain ⟨x, hx⟩ := x
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  obtain rfl : j = i + 1 := hij.symm
  simp only [swapWeight]
  split_ifs <;> first | rfl | omega

/-- Distant simple reflections of a weight commute. -/
theorem swapWeight_comm {m : ℕ} {i j : Fin (m - 1)} (hij : i.val + 2 ≤ j.val) (k : GlWeight m) :
    swapWeight j (swapWeight i k) = swapWeight i (swapWeight j k) := by
  funext x
  obtain ⟨x, hx⟩ := x
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  replace hij : i + 2 ≤ j := hij
  simp only [swapWeight]
  split_ifs <;> first | rfl | omega

end Trunc

namespace DotUqGlBullet

variable {q : K} {n : ℕ}

/-! ### The generators $T_i$ in $\dot{U}^n(\mathfrak{gl}_\bullet)$ -/

/-- The generator $T_{i+1} \mathbf{1}_X : X \to Y$ of §6.1 of `arXiv:1210.6437v4` as a morphism
of $\dot{U}^n(\mathfrak{gl}_\bullet)$, for any $i \in \mathbb{N}$ (counted from zero) and any pair
of objects. Between two weights of the same length $m$ with $i + 1 < m$ it is `braidGenT`
(`DotUqGlBullet.braidT_of`); otherwise it is zero. -/
def braidT (v : Kˣ) (i : ℕ) (X Y : DotUqGlBullet K q n) : X ⟶ Y :=
  Hom.ofFamily
    (fun {m} k l ↦ if h : i + 1 < m then braidGenT v ⟨i, by omega⟩ k l else 0) X Y

/-- Between two weights of the same length $m$ and for $i + 1 < m$, the generator
$T_i \mathbf{1}_X$ of $\dot{U}^n(\mathfrak{gl}_\bullet)$ is the generator `braidGenT` of
$\dot{U}^n(\mathfrak{gl}_m)$. -/
theorem braidT_of (v : Kˣ) {i m : ℕ} (hi : i + 1 < m) {k l : GlWeight m} (hk : IsNBounded n k)
    (hl : IsNBounded n l) :
    braidT (q := q) v i ⟨m, k, hk⟩ ⟨m, l, hl⟩ =
      homOf hk hl (braidGenT v ⟨i, by omega⟩ k l) := by
  rw [braidT, Hom.ofFamily_of, dite_eq_left hi]

/-- The generators $T_i$ absorb an identification of the source. -/
@[reassoc (attr := simp)]
theorem isoOfEq_hom_comp_braidT (v : Kˣ) (i : ℕ) {X X' : DotUqGlBullet K q n} (h : X = X')
    (Y : DotUqGlBullet K q n) : (isoOfEq h).hom ≫ braidT v i X' Y = braidT v i X Y := by
  subst h
  rw [isoOfEq_refl, Iso.refl_hom, Category.id_comp]

/-- The generators $T_i$ absorb an identification of the target. -/
@[reassoc (attr := simp)]
theorem braidT_comp_isoOfEq_hom (v : Kˣ) (i : ℕ) (X : DotUqGlBullet K q n)
    {Y Y' : DotUqGlBullet K q n} (h : Y = Y') :
    braidT v i X Y ≫ (isoOfEq h).hom = braidT v i X Y' := by
  subst h
  rw [isoOfEq_refl, Iso.refl_hom, Category.comp_id]

/-- $X \lhd T_i \mathbf{1}_Y = T_{|X| + i} \mathbf{1}_{X \otimes Y}$. -/
theorem whiskerLeft_braidT (v : Kˣ) (X : DotUqGlBullet K q n) {i : ℕ}
    {Y : DotUqGlBullet K q n} (Y' : DotUqGlBullet K q n) (hi : i + 1 < Y.len) :
    X ◁ braidT v i Y Y' = braidT v (X.len + i) (X ⊗ Y) (X ⊗ Y') := by
  by_cases h : Y.len = Y'.len
  · obtain ⟨m, k, hk⟩ := Y
    obtain ⟨m', l, hl⟩ := Y'
    obtain rfl : m = m' := h
    have hi₀ : i + 1 < m := hi
    rw [braidT_of v hi₀]
    exact (congrArg (homOf (isNBounded_glPrepend X.isNBounded hk)
      (isNBounded_glPrepend X.isNBounded hl))
      (dotTruncWhiskerLeft_map_braidGenT q v X.weight ⟨i, by omega⟩ k l)).trans
      (braidT_of v (by omega) _ _).symm
  · rw [eq_zero_of_len_ne h (braidT v i Y Y')]
    exact ((whiskerLeftFunctor X).map_zero _ _).trans
      (eq_zero_of_len_ne (fun h' ↦ h (Nat.add_right_cancel h')) _).symm

/-- $T_i \mathbf{1}_X \rhd Y = T_i \mathbf{1}_{X \otimes Y}$. -/
theorem braidT_whiskerRight (v : Kˣ) {i : ℕ} {X : DotUqGlBullet K q n}
    (X' : DotUqGlBullet K q n) (Y : DotUqGlBullet K q n) (hi : i + 1 < X.len) :
    braidT v i X X' ▷ Y = braidT v i (X ⊗ Y) (X' ⊗ Y) := by
  by_cases h : X.len = X'.len
  · obtain ⟨m, k, hk⟩ := X
    obtain ⟨m', l, hl⟩ := X'
    obtain rfl : m = m' := h
    have hi₀ : i + 1 < m := hi
    rw [braidT_of v hi₀]
    exact (congrArg (homOf (isNBounded_glPrepend hk Y.isNBounded)
      (isNBounded_glPrepend hl Y.isNBounded))
      (dotTruncWhiskerRight_map_braidGenT q v Y.weight ⟨i, by omega⟩ k l)).trans
      (braidT_of v (by omega) _ _).symm
  · rw [eq_zero_of_len_ne h (braidT v i X X')]
    exact ((whiskerRightFunctor Y).map_zero _ _).trans
      (eq_zero_of_len_ne (fun h' ↦ h (Nat.add_left_cancel h')) _).symm

/-! ### Simple reflections of objects -/

/-- The simple reflection $s_{i+1}$ of an object of $\dot{U}^n(\mathfrak{gl}_\bullet)$: it
exchanges the entries in positions $i$ and $i + 1$ (counted from zero), and fixes objects of
length at most $i + 1$. -/
@[expose] def swap (i : ℕ) (X : DotUqGlBullet K q n) : DotUqGlBullet K q n :=
  if h : i + 1 < X.len then
    ⟨X.len, swapWeight ⟨i, by omega⟩ X.weight, (isNBounded_swapWeight _ _).mpr X.isNBounded⟩
  else X

/-- The simple reflection $s_i$ of a weight of length $m$ with $i + 1 < m$. -/
theorem swap_of {i m : ℕ} (hi : i + 1 < m) {k : GlWeight m} (hk : IsNBounded n k) :
    swap i (⟨m, k, hk⟩ : DotUqGlBullet K q n) =
      ⟨m, swapWeight ⟨i, by omega⟩ k, (isNBounded_swapWeight _ _).mpr hk⟩ := by
  rw [swap, dite_eq_left hi]

/-- $s_{|X| + i}(X \otimes Y) = X \otimes s_i(Y)$. -/
theorem swap_tensor_right (X : DotUqGlBullet K q n) (i : ℕ) (Y : DotUqGlBullet K q n) :
    swap (X.len + i) (X ⊗ Y) = X ⊗ swap i Y := by
  by_cases hi : i + 1 < Y.len
  · have hi' : X.len + i + 1 < (X ⊗ Y).len := by rw [tensor_len]; omega
    rw [swap, swap, dite_eq_left hi, dite_eq_left hi']
    exact ext_of_apply rfl fun j ↦
      congrFun (swapWeight_glPrepend_right X.weight Y.weight ⟨i, by omega⟩) j
  · have hi' : ¬ X.len + i + 1 < (X ⊗ Y).len := by rw [tensor_len]; omega
    rw [swap, swap, dite_eq_right hi, dite_eq_right hi']

/-- $s_i(X \otimes Y) = s_i(X) \otimes Y$ for $i$ an index of $X$. -/
theorem swap_tensor_left {i : ℕ} {X : DotUqGlBullet K q n} (hi : i + 1 < X.len)
    (Y : DotUqGlBullet K q n) : swap i (X ⊗ Y) = swap i X ⊗ Y := by
  have hi' : i + 1 < (X ⊗ Y).len := by rw [tensor_len]; omega
  rw [swap, swap, dite_eq_left hi, dite_eq_left hi']
  exact ext_of_apply rfl fun j ↦
    congrFun (swapWeight_glPrepend_left X.weight Y.weight ⟨i, by omega⟩) j

/-- The action on an object of the product of the simple reflections along a word, the first
letter acting first. -/
@[expose] def swapWord : List ℕ → DotUqGlBullet K q n → DotUqGlBullet K q n
  | [], X => X
  | i :: w, X => swapWord w (swap i X)

/-- The action of a concatenation of words. -/
theorem swapWord_append (w w' : List ℕ) (X : DotUqGlBullet K q n) :
    swapWord (w ++ w') X = swapWord w' (swapWord w X) := by
  induction w generalizing X with
  | nil => rfl
  | cons i w ih => exact ih (swap i X)

/-- The action of a word on $X \otimes Y$ through the indices of $Y$. -/
theorem swapWord_tensor_right (X : DotUqGlBullet K q n) (w : List ℕ)
    (Y : DotUqGlBullet K q n) : swapWord (w.map (X.len + ·)) (X ⊗ Y) = X ⊗ swapWord w Y := by
  induction w generalizing Y with
  | nil => rfl
  | cons i w ih =>
    rw [List.map_cons, swapWord, swap_tensor_right, ih]
    rfl

/-- The length of an object is unchanged by a simple reflection. -/
@[simp]
theorem swap_len (i : ℕ) (X : DotUqGlBullet K q n) : (swap i X).len = X.len := by
  rw [swap]
  split <;> rfl

/-- The action of a word on $X \otimes Y$ through the indices of $X$. -/
theorem swapWord_tensor_left {w : List ℕ} {X : DotUqGlBullet K q n}
    (hw : ∀ i ∈ w, i + 1 < X.len) (Y : DotUqGlBullet K q n) :
    swapWord w (X ⊗ Y) = swapWord w X ⊗ Y := by
  induction w generalizing X with
  | nil => rfl
  | cons i w ih =>
    rw [swapWord, swap_tensor_left (hw i List.mem_cons_self),
      ih fun j hj ↦ (swap_len i X).symm ▸ hw j (List.mem_cons_of_mem i hj)]
    rfl

/-! ### Products of the generators $T_i$ along a word -/

open Classical in
/-- The product $T_w \mathbf{1}_X : X \to Y$ of the generators $T_i$ of §6.1 of
`arXiv:1210.6437v4` along a word $w = (i_1, \dots, i_r)$ of indices counted from zero:
the composite of $T_{i_1} \mathbf{1}_X$, then $T_{i_2} \mathbf{1}_{s_{i_1} X}$, and so on, as a
morphism between an arbitrary pair of objects. The empty product is the identification of $X$
with $Y$ when they are equal, and zero otherwise. For reduced words the product depends only on
the permutation $w$ (`DotUqGlBullet.braidTWord_eq_of_isReduced`). -/
def braidTWord (v : Kˣ) : List ℕ → ∀ X Y : DotUqGlBullet K q n, (X ⟶ Y)
  | [], X, Y => if h : X = Y then (isoOfEq h).hom else 0
  | i :: w, X, Y => braidT v i X (swap i X) ≫ braidTWord v w (swap i X) Y

/-- The empty product of generators $T_i$ is the identity. -/
@[simp]
theorem braidTWord_nil (v : Kˣ) (X : DotUqGlBullet K q n) : braidTWord v [] X X = 𝟙 X := by
  rw [braidTWord, dite_eq_left rfl, isoOfEq_refl, Iso.refl_hom]

/-- The empty product of generators $T_i$ between two equal objects is their identification. -/
theorem braidTWord_nil_of_eq (v : Kˣ) {X Y : DotUqGlBullet K q n} (h : X = Y) :
    braidTWord v [] X Y = (isoOfEq h).hom := by
  rw [braidTWord, dite_eq_left h]

/-- $T_{(i, w)} \mathbf{1}_X = T_w \mathbf{1}_{s_i X} \circ T_i \mathbf{1}_X$. -/
theorem braidTWord_cons (v : Kˣ) (i : ℕ) (w : List ℕ) {X Z : DotUqGlBullet K q n}
    (Y : DotUqGlBullet K q n) (h : Z = swap i X) :
    braidTWord v (i :: w) X Y = braidT v i X Z ≫ braidTWord v w Z Y := by
  subst h
  rw [braidTWord]

/-- The products of generators $T_i$ absorb an identification of the source. -/
@[reassoc (attr := simp)]
theorem isoOfEq_hom_comp_braidTWord (v : Kˣ) (w : List ℕ) {X X' : DotUqGlBullet K q n}
    (h : X = X') (Y : DotUqGlBullet K q n) :
    (isoOfEq h).hom ≫ braidTWord v w X' Y = braidTWord v w X Y := by
  subst h
  rw [isoOfEq_refl, Iso.refl_hom, Category.id_comp]

/-- The products of generators $T_i$ absorb an identification of the target. -/
@[reassoc (attr := simp)]
theorem braidTWord_comp_isoOfEq_hom (v : Kˣ) (w : List ℕ) (X : DotUqGlBullet K q n)
    {Y Y' : DotUqGlBullet K q n} (h : Y = Y') :
    braidTWord v w X Y ≫ (isoOfEq h).hom = braidTWord v w X Y' := by
  subst h
  rw [isoOfEq_refl, Iso.refl_hom, Category.comp_id]

/-- The product along a concatenation of words is the composite of the products:
$T_{w w'} \mathbf{1}_X = T_{w'} \mathbf{1}_{w X} \circ T_w \mathbf{1}_X$. -/
theorem braidTWord_append (v : Kˣ) (w w' : List ℕ) {X Z : DotUqGlBullet K q n}
    (Y : DotUqGlBullet K q n) (h : Z = swapWord w X) :
    braidTWord v (w ++ w') X Y = braidTWord v w X Z ≫ braidTWord v w' Z Y := by
  subst h
  induction w generalizing X with
  | nil => rw [List.nil_append, swapWord, braidTWord_nil, Category.id_comp]
  | cons i w ih => rw [List.cons_append, braidTWord, braidTWord, swapWord, Category.assoc, ih]

/-- $X \lhd T_w \mathbf{1}_Y = T_{|X| + w} \mathbf{1}_{X \otimes Y}$ for a word $w$ in the
indices of $Y$, where $|X| + w$ is the word $w$ with every letter shifted by the length of $X$. -/
theorem whiskerLeft_braidTWord (v : Kˣ) (X : DotUqGlBullet K q n) {w : List ℕ}
    {Y Y' : DotUqGlBullet K q n} (hw : ∀ i ∈ w, i + 1 < Y.len) (hY : Y' = swapWord w Y) :
    X ◁ braidTWord v w Y Y' = braidTWord v (w.map (X.len + ·)) (X ⊗ Y) (X ⊗ Y') := by
  subst hY
  induction w generalizing Y with
  | nil =>
    rw [List.map_nil, swapWord, braidTWord_nil, braidTWord_nil]
    exact (whiskerLeftFunctor X).map_id Y
  | cons i w ih =>
    rw [List.map_cons, swapWord, braidTWord,
      braidTWord_cons v _ _ _ (swap_tensor_right X i Y).symm,
      ← ih fun j hj ↦ (swap_len i Y).symm ▸ hw j (List.mem_cons_of_mem i hj),
      ← whiskerLeft_braidT v X _ (hw i List.mem_cons_self)]
    exact (whiskerLeftFunctor X).map_comp _ _

/-- $T_w \mathbf{1}_X \rhd Y = T_w \mathbf{1}_{X \otimes Y}$ for a word $w$ in the indices of
$X$. -/
theorem braidTWord_whiskerRight (v : Kˣ) {w : List ℕ} {X X' : DotUqGlBullet K q n}
    (Y : DotUqGlBullet K q n) (hw : ∀ i ∈ w, i + 1 < X.len) (hX : X' = swapWord w X) :
    braidTWord v w X X' ▷ Y = braidTWord v w (X ⊗ Y) (X' ⊗ Y) := by
  subst hX
  induction w generalizing X with
  | nil =>
    rw [swapWord, braidTWord_nil, braidTWord_nil]
    exact (whiskerRightFunctor Y).map_id X
  | cons i w ih =>
    rw [swapWord, braidTWord,
      braidTWord_cons v _ _ _ (swap_tensor_left (hw i List.mem_cons_self) Y).symm,
      ← ih fun j hj ↦ (swap_len i X).symm ▸ hw j (List.mem_cons_of_mem i hj),
      ← braidT_whiskerRight v _ Y (hw i List.mem_cons_self)]
    exact (whiskerRightFunctor Y).map_comp _ _

/-! ### Independence of the reduced word -/

/-- The generator $T_i \mathbf{1}_X : X \to Y$ vanishes unless $Y = s_i(X)$. -/
theorem braidT_eq_zero (v : Kˣ) {i : ℕ} {X Y : DotUqGlBullet K q n} (h : Y ≠ swap i X) :
    braidT v i X Y = 0 := by
  by_cases hlen : X.len = Y.len
  · obtain ⟨m, k, hk⟩ := X
    obtain ⟨m', l, hl⟩ := Y
    obtain rfl : m = m' := hlen
    by_cases hi : i + 1 < m
    · rw [braidT_of v hi, braidGenT_eq_zero, homOf_zero]
      rintro rfl
      exact h (swap_of hi hk).symm
    · rw [braidT, Hom.ofFamily_of]
      simp only [hi, ↓reduceDIte]
      exact Hom.of_zero hk hl
  · exact eq_zero_of_len_ne hlen _

/-- The product along a one-letter word is the generator, between any pair of objects. -/
theorem braidTWord_singleton (v : Kˣ) (i : ℕ) (X Y : DotUqGlBullet K q n) :
    braidTWord v [i] X Y = braidT v i X Y := by
  by_cases h : Y = swap i X
  · subst h
    rw [braidTWord, braidTWord_nil, Category.comp_id]
  · rw [braidT_eq_zero v h, braidTWord, braidTWord]
    simp only [Ne.symm h, ↓reduceDIte, Limits.comp_zero]

/-- The length of an object is unchanged by the action of a word. -/
@[simp]
theorem swapWord_len (w : List ℕ) (X : DotUqGlBullet K q n) : (swapWord w X).len = X.len := by
  induction w generalizing X with
  | nil => rfl
  | cons i w ih => rw [swapWord, ih, swap_len]

/-- The braid relation $T_i T_{i+1} T_i \mathbf{1}_X = T_{i+1} T_i T_{i+1} \mathbf{1}_X$ of
Lemma 6.1.2 (`le:braid`) in $\dot{U}^n(\mathfrak{gl}_\bullet)$, as morphisms from $X$ to an
arbitrary object $Y$. -/
theorem braidT_braid_rel [CharZero K] (hq : Transcendental ℚ q) {v : Kˣ} (hv : (v : K) ^ n = q)
    {i : ℕ} {X A B C D : DotUqGlBullet K q n} (Y : DotUqGlBullet K q n) (hi : i + 2 < X.len)
    (hA : A = swap i X) (hB : B = swap (i + 1) A) (hC : C = swap (i + 1) X)
    (hD : D = swap i C) :
    braidT v i X A ≫ braidT v (i + 1) A B ≫ braidT v i B Y =
      braidT v (i + 1) X C ≫ braidT v i C D ≫ braidT v (i + 1) D Y := by
  obtain ⟨m, k, hk⟩ := X
  replace hi : i + 2 < m := hi
  have hi₀ : i + 1 < m := by omega
  rw [swap_of hi₀ hk] at hA
  rw [swap_of hi hk] at hC
  subst hA hC
  rw [swap_of hi] at hB
  rw [swap_of hi₀] at hD
  subst hB hD
  by_cases hlen : m = Y.len
  swap
  · rw [eq_zero_of_len_ne hlen (braidT v i _ Y), eq_zero_of_len_ne hlen (braidT v (i + 1) _ Y)]
    simp only [Limits.comp_zero]
  obtain ⟨m', l, hl⟩ := Y
  obtain rfl : m = m' := hlen
  simp only [braidT_of v hi₀, braidT_of v hi, ← homOf_comp]
  exact congrArg (homOf hk hl) (braidGenT_braid_rel hq hv (i := ⟨i, by omega⟩)
    (j := ⟨i + 1, by omega⟩) rfl l rfl rfl rfl rfl)

/-- The distant commutation relation $T_j T_i \mathbf{1}_X = T_i T_j \mathbf{1}_X$, $i + 2 \le j$,
of Lemma 6.1.2 (`le:braid`) in $\dot{U}^n(\mathfrak{gl}_\bullet)$, as morphisms from $X$ to an
arbitrary object $Y$. -/
theorem braidT_comm [CharZero K] (hq : Transcendental ℚ q) (v : Kˣ)
    {i j : ℕ} {X A B : DotUqGlBullet K q n} (Y : DotUqGlBullet K q n) (hij : i + 2 ≤ j)
    (hj : j + 1 < X.len) (hA : A = swap i X) (hB : B = swap j X) :
    braidT v i X A ≫ braidT v j A Y = braidT v j X B ≫ braidT v i B Y := by
  obtain ⟨m, k, hk⟩ := X
  replace hj : j + 1 < m := hj
  have hi : i + 1 < m := by omega
  rw [swap_of hi hk] at hA
  rw [swap_of hj hk] at hB
  subst hA hB
  by_cases hlen : m = Y.len
  swap
  · rw [eq_zero_of_len_ne hlen (braidT v i _ Y), eq_zero_of_len_ne hlen (braidT v j _ Y)]
    simp only [Limits.comp_zero]
  obtain ⟨m', l, hl⟩ := Y
  obtain rfl : m = m' := hlen
  simp only [braidT_of v hi, braidT_of v hj, ← homOf_comp]
  exact congrArg (homOf hk hl) (braidGenT_comm hq v (i := ⟨i, by omega⟩)
    (j := ⟨j, by omega⟩) hij l rfl rfl)

/-- The braid relation $s_i s_{i+1} s_i = s_{i+1} s_i s_{i+1}$ for the simple reflections of an
object. -/
theorem swap_braid {i : ℕ} {X : DotUqGlBullet K q n} (hi : i + 2 < X.len) :
    swap i (swap (i + 1) (swap i X)) = swap (i + 1) (swap i (swap (i + 1) X)) := by
  obtain ⟨m, k, hk⟩ := X
  replace hi : i + 2 < m := hi
  have hi₀ : i + 1 < m := by omega
  simp only [swap_of hi₀, swap_of hi, mk.injEq, heq_eq_eq, true_and]
  exact swapWeight_braid (i := ⟨i, by omega⟩) (j := ⟨i + 1, by omega⟩) rfl k

/-- Distant simple reflections of an object commute. -/
theorem swap_comm {i j : ℕ} {X : DotUqGlBullet K q n} (hij : i + 2 ≤ j) (hj : j + 1 < X.len) :
    swap j (swap i X) = swap i (swap j X) := by
  obtain ⟨m, k, hk⟩ := X
  replace hj : j + 1 < m := hj
  have hi : i + 1 < m := by omega
  simp only [swap_of hi, swap_of hj, mk.injEq, heq_eq_eq, true_and]
  exact swapWeight_comm (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) hij k

open CoxeterSystem in
/-- The two sides of each braid relation of the Coxeter matrix of type $A_{m-1}$ act in the same
way on objects of length $m$ and give the same product of generators $T_i$: this is trivial for
$i = j$, the braid relation for $|i - j| = 1$ and the commutation relation otherwise. -/
private theorem braidTWord_braidWord [CharZero K] (hq : Transcendental ℚ q) {v : Kˣ}
    (hv : (v : K) ^ n = q)
    {m : ℕ} (i j : Fin (m - 1)) {X : DotUqGlBullet K q n} (hX : X.len = m) :
    swapWord ((braidWord (CoxeterMatrix.A (m - 1)) i j).map Fin.val) X =
        swapWord ((braidWord (CoxeterMatrix.A (m - 1)) j i).map Fin.val) X ∧
      ∀ Y, braidTWord v ((braidWord (CoxeterMatrix.A (m - 1)) i j).map Fin.val) X Y =
        braidTWord v ((braidWord (CoxeterMatrix.A (m - 1)) j i).map Fin.val) X Y := by
  subst hX
  have hi := i.isLt
  have hj := j.isLt
  have h3 : ∀ a : ℕ, a + 2 < X.len →
      swapWord [a, a + 1, a] X = swapWord [a + 1, a, a + 1] X ∧
        ∀ Y, braidTWord v [a, a + 1, a] X Y = braidTWord v [a + 1, a, a + 1] X Y := fun a ha ↦
    ⟨swap_braid ha, fun Y ↦ by
      rw [braidTWord_cons v a [a + 1, a] (X := X) Y rfl, braidTWord_cons v (a + 1) [a] Y rfl,
        braidTWord_singleton, braidTWord_cons v (a + 1) [a, a + 1] (X := X) Y rfl,
        braidTWord_cons v a [a + 1] Y rfl, braidTWord_singleton]
      exact braidT_braid_rel hq hv Y ha rfl rfl rfl rfl⟩
  have h2 : ∀ a b : ℕ, a + 2 ≤ b → b + 1 < X.len →
      swapWord [a, b] X = swapWord [b, a] X ∧
        ∀ Y, braidTWord v [a, b] X Y = braidTWord v [b, a] X Y := fun a b hab hb ↦
    ⟨swap_comm hab hb, fun Y ↦ by
      rw [braidTWord_cons v a [b] (X := X) Y rfl, braidTWord_singleton,
        braidTWord_cons v b [a] (X := X) Y rfl, braidTWord_singleton]
      exact braidT_comm hq v Y hab hb rfl rfl⟩
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · by_cases hadj : i.val + 1 = j.val
    · have hM : CoxeterMatrix.A (X.len - 1) i j = 3 := by
        simp [CoxeterMatrix.A, Fin.ext_iff, hlt.ne, hadj]
      have hM' : CoxeterMatrix.A (X.len - 1) j i = 3 := by
        simp [CoxeterMatrix.A, Fin.ext_iff, hlt.ne', hadj]
      simp only [braidWord, hM, hM', alternatingWord, List.concat_eq_append, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, ← hadj]
      obtain ⟨e₁, e₂⟩ := h3 i.val (by omega)
      exact ⟨e₁.symm, fun Y ↦ (e₂ Y).symm⟩
    · have hM : CoxeterMatrix.A (X.len - 1) i j = 2 := by
        simp [CoxeterMatrix.A, Fin.ext_iff, hlt.ne, hadj]; omega
      have hM' : CoxeterMatrix.A (X.len - 1) j i = 2 := by
        simp [CoxeterMatrix.A, Fin.ext_iff, hlt.ne', hadj]; omega
      simp only [braidWord, hM, hM', alternatingWord, List.concat_eq_append, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil]
      exact h2 i.val j.val (by omega) (by omega)
  · obtain rfl : i = j := Fin.ext heq
    exact ⟨rfl, fun _ ↦ rfl⟩
  · by_cases hadj : j.val + 1 = i.val
    · have hM : CoxeterMatrix.A (X.len - 1) i j = 3 := by
        simp [CoxeterMatrix.A, Fin.ext_iff, hgt.ne', hadj]
      have hM' : CoxeterMatrix.A (X.len - 1) j i = 3 := by
        simp [CoxeterMatrix.A, Fin.ext_iff, hgt.ne, hadj]
      simp only [braidWord, hM, hM', alternatingWord, List.concat_eq_append, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, ← hadj]
      exact h3 j.val (by omega)
    · have hM : CoxeterMatrix.A (X.len - 1) i j = 2 := by
        simp [CoxeterMatrix.A, Fin.ext_iff, hgt.ne', hadj]; omega
      have hM' : CoxeterMatrix.A (X.len - 1) j i = 2 := by
        simp [CoxeterMatrix.A, Fin.ext_iff, hgt.ne, hadj]; omega
      simp only [braidWord, hM, hM', alternatingWord, List.concat_eq_append, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil]
      obtain ⟨e₁, e₂⟩ := h2 j.val i.val (by omega) (by omega)
      exact ⟨e₁.symm, fun Y ↦ (e₂ Y).symm⟩

/-- Braid-equivalent words in the simple reflections of type $A_{m-1}$ act in the same way on
objects of length $m$ and give the same product of generators $T_i$. -/
theorem braidTWord_eq_of_braidEquivalent [CharZero K] (hq : Transcendental ℚ q) {v : Kˣ}
    (hv : (v : K) ^ n = q) {m : ℕ} {ω ω' : List (Fin (m - 1))}
    (h : CoxeterSystem.BraidEquivalent (CoxeterMatrix.A (m - 1)) ω ω') :
    ∀ X : DotUqGlBullet K q n, X.len = m →
      swapWord (ω.map Fin.val) X = swapWord (ω'.map Fin.val) X ∧
        ∀ Y, braidTWord v (ω.map Fin.val) X Y = braidTWord v (ω'.map Fin.val) X Y := by
  refine h.induction_on (P := fun ω ω' ↦ ∀ X : DotUqGlBullet K q n, X.len = m →
    swapWord (ω.map Fin.val) X = swapWord (ω'.map Fin.val) X ∧
      ∀ Y, braidTWord v (ω.map Fin.val) X Y = braidTWord v (ω'.map Fin.val) X Y)
    ?_ (fun _ _ _ ↦ ⟨rfl, fun _ ↦ rfl⟩)
    (fun h X hX ↦ ⟨(h X hX).left.symm, fun Y ↦ ((h X hX).right Y).symm⟩)
    (fun h h' X hX ↦ ⟨(h X hX).left.trans (h' X hX).left,
      fun Y ↦ ((h X hX).right Y).trans ((h' X hX).right Y)⟩)
  rintro _ _ ⟨pre, suf, i, j⟩ X hX
  obtain ⟨h₁, h₂⟩ := braidTWord_braidWord hq hv i j (X := swapWord (pre.map Fin.val) X)
    ((swapWord_len _ _).trans hX)
  simp only [List.map_append, List.append_assoc]
  refine ⟨by simp only [swapWord_append, h₁], fun Y ↦ ?_⟩
  rw [braidTWord_append v (pre.map Fin.val) _ Y rfl,
    braidTWord_append v (pre.map Fin.val) _ Y rfl,
    braidTWord_append v _ (suf.map Fin.val) Y rfl, braidTWord_append v _ (suf.map Fin.val) Y h₁,
    h₂]

/-- **Independence of the reduced word.** For a Coxeter system `cs` of type $A_{m-1}$, for
instance the symmetric group `TauCeti.permCoxeterSystem m`, two reduced words $\omega, \omega'$ of
the same element $w$ give the same product $T_w \mathbf{1}_X : X \to Y$ of the generators of §6.1
of `arXiv:1210.6437v4`, for every object $X$ of length $m$. This is Matsumoto's theorem
(`TauCeti.braidEquivalent_of_isReduced_wordProd_eq`) applied to the relations of Lemma 6.1.2
(`le:braid`). -/
theorem braidTWord_eq_of_isReduced [CharZero K] (hq : Transcendental ℚ q) {v : Kˣ}
    (hv : (v : K) ^ n = q) {m : ℕ} {W : Type*} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.A (m - 1)) W) {ω ω' : List (Fin (m - 1))}
    (hω : cs.IsReduced ω) (hω' : cs.IsReduced ω') (h : cs.wordProd ω = cs.wordProd ω')
    {X : DotUqGlBullet K q n} (hX : X.len = m) (Y : DotUqGlBullet K q n) :
    braidTWord v (ω.map Fin.val) X Y = braidTWord v (ω'.map Fin.val) X Y :=
  (braidTWord_eq_of_braidEquivalent hq hv
    (TauCeti.braidEquivalent_of_isReduced_wordProd_eq cs hω hω' h) X hX).right Y

end DotUqGlBullet

end Papers.arxiv_1210_6437
