module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, Ayhan Esi, "A
   note on the q-Dedekind-type Daehee-Changhee sums with weight alpha arising from modified
   q-Genocchi polynomials with weight alpha", arXiv:1211.2350, https://arxiv.org/abs/1211.2350.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1211_2350.WeightedDistribution

/-!
# Teichmüller Character on `ℤ_[p]` and the $p$-adic $q$-Angle Bracket

For a prime $p$, a complete ultrametric normed field extension $K / \mathbb{Q}_p$, and $u \in K$
with $\lVert u - 1 \rVert < 1$, this module formalizes the Teichmüller character on all of
$\mathbb{Z}_p$ and the $p$-adic $q$-angle bracket from Section 2 (lines 283-315) of Serkan Araci,
Mehmet Acikgoz, and Ayhan Esi, *"A note on the $q$-Dedekind-type Daehee-Changhee sums with weight
$\alpha$ arising from modified $q$-Genocchi polynomials with weight $\alpha$"*,
`arXiv:1211.2350v1`, under standard Lean axioms:

1. **Full Teichmüller character on $\mathbb{Z}_p$**: extending `PadicInt.teichmullerUnit` by $0$ on
   $p \mathbb{Z}_p$ yields `teichmullerChar`, the unique solution of $w(x)^p = w(x)$ with
   $w(x) \equiv x \pmod p$, realized as $\lim_{n \to \infty} x^{p^n}$ for every
   $x \in \mathbb{Z}_p$.
2. **$p$-adic $q$-angle bracket $\langle x : u \rangle$ and continuous $s$-powers**: for
   $\lVert u - 1 \rVert < 1$ and $x \in \mathbb{Z}_p^\times$, $\langle x : u \rangle = w(x)^{-1}
   [x]_u$ satisfies $\lVert \langle x : u \rangle - 1 \rVert < 1$, so `padicQAnglePow` defines the
   continuous map $s \mapsto \langle x : u \rangle^s$ in $C(\mathbb{Z}_p, K)$ and satisfies
   $w(x)^{-1} \langle x : u \rangle^m = [x]_u^m$ whenever $(p - 1) \mid (m + 1)$.

## Main declarations

* `Papers.arxiv_1211_2350.teichmullerChar`,
  `Papers.arxiv_1211_2350.teichmullerChar_pow_prime`,
  `Papers.arxiv_1211_2350.toZMod_teichmullerChar`,
  `Papers.arxiv_1211_2350.eq_teichmullerChar_iff`,
  `Papers.arxiv_1211_2350.tendsto_pow_pow_prime_teichmullerChar`: Teichmüller character on
  $\mathbb{Z}_p$, its unique root characterization, and its prime-power limit formula.
* `Papers.arxiv_1211_2350.padicQAngle`, `Papers.arxiv_1211_2350.padicQAngle_natUnit_eq_div`,
  `Papers.arxiv_1211_2350.norm_padicQAngle_sub_one_lt_one`,
  `Papers.arxiv_1211_2350.padicQAnglePow`,
  `Papers.arxiv_1211_2350.teichmullerUnit_inv_mul_padicQAnglePow_of_dvd`: the $p$-adic $q$-angle
  bracket $\langle x : u \rangle$, its continuous $p$-adic power $\langle x : u \rangle^s$, and
  its Fermat-Teichmüller specialization at $(p - 1) \mid (m + 1)$.

## Source correspondence

- `main.tex` (`arXiv:1211.2350v1`, Section 2, lines 283-315):
  - Teichmüller character on $\mathbb{Z}_p$ (`lines 283-288`): `teichmullerChar`,
    `teichmullerChar_def`, `teichmullerChar_units`, `teichmullerChar_of_dvd`,
    `teichmullerChar_zero`, `teichmullerChar_one`, `teichmullerChar_mul`,
    `teichmullerChar_pow_prime`, `toZMod_teichmullerChar`, `eq_teichmullerChar_iff`,
    `tendsto_pow_pow_prime_teichmullerChar`.
  - $p$-adic $q$-angle bracket $\langle x : u \rangle$ and its powers (`lines 296-315`):
    `padicQAngle`, `padicQAngle_def`, `padicQAngle_one_right`, `padicQAngle_one_left`,
    `padicQAngle_natUnit`, `padicQAngle_natUnit_eq_div`, `norm_padicQAngle_sub_one_lt_one`,
    `norm_padicQAngle_eq_one`, `padicQAnglePow`, `padicQAnglePow_def`, `padicQAnglePow_apply`,
    `padicQAnglePow_natCast`, `padicQAnglePow_zero`, `padicQAnglePow_one`, `padicQAnglePow_add`,
    `teichmullerUnit_inv_mul_padicQAnglePow_of_dvd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1211_2350

open Filter Topology
open PadicInt

/-! ### 1. Full Teichmüller character on `ℤ_[p]` -/

section TeichmullerChar

/-- **Teichmüller character on `ℤ_[p]`**: extends `PadicInt.teichmullerUnit` from `ℤ_[p]ˣ` to all
of `ℤ_[p]` by sending nonunits `p ℤ_[p]` to `0`. -/
noncomputable def teichmullerChar (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) : ℤ_[p] := by
  classical
  exact if hx : IsUnit x then (teichmullerUnit p hx.unit : ℤ_[p]) else 0

/-- Definitional unfolding of `teichmullerChar`. -/
theorem teichmullerChar_def (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    teichmullerChar p x = by
      classical
      exact if hx : IsUnit x then (teichmullerUnit p hx.unit : ℤ_[p]) else 0 := rfl

section TeichmullerCharAPI
variable {p : ℕ} [hp : Fact p.Prime]

/-- On units `u : ℤ_[p]ˣ`, `teichmullerChar` coincides with `PadicInt.teichmullerUnit`. -/
@[simp, grind =]
theorem teichmullerChar_units (u : ℤ_[p]ˣ) :
    teichmullerChar p (u : ℤ_[p]) = (teichmullerUnit p u : ℤ_[p]) := by
  classical
  rw [teichmullerChar_def]
  split_ifs with hx
  · congr 2
    exact Units.ext hx.unit_spec
  · exact absurd u.isUnit hx

/-- On multiples of `p` in `ℤ_[p]`, `teichmullerChar` vanishes. -/
theorem teichmullerChar_of_dvd {x : ℤ_[p]} (hx : (p : ℤ_[p]) ∣ x) :
    teichmullerChar p x = 0 := by
  classical
  rw [teichmullerChar_def]
  split_ifs with h
  · exact absurd h (PadicInt.not_isUnit_iff_dvd.mpr hx)
  · rfl

/-- Base value `teichmullerChar p 0 = 0`. -/
@[simp, grind =]
theorem teichmullerChar_zero : teichmullerChar p 0 = 0 :=
  teichmullerChar_of_dvd (dvd_zero _)

/-- Unit value `teichmullerChar p 1 = 1`. -/
@[simp, grind =]
theorem teichmullerChar_one : teichmullerChar p 1 = 1 := by
  simpa only [Units.val_one, map_one] using teichmullerChar_units (p := p) 1

/-- Multiplicativity of `teichmullerChar` on all of `ℤ_[p]`. -/
theorem teichmullerChar_mul (x y : ℤ_[p]) :
    teichmullerChar p (x * y) = teichmullerChar p x * teichmullerChar p y := by
  by_cases hx : IsUnit x
  · by_cases hy : IsUnit y
    · obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      rw [← Units.val_mul, teichmullerChar_units, teichmullerChar_units, teichmullerChar_units,
        map_mul, Units.val_mul]
    · have hpy : (p : ℤ_[p]) ∣ y := PadicInt.not_isUnit_iff_dvd.mp hy
      rw [teichmullerChar_of_dvd (dvd_mul_of_dvd_right hpy x), teichmullerChar_of_dvd hpy,
        mul_zero]
  · have hpx : (p : ℤ_[p]) ∣ x := PadicInt.not_isUnit_iff_dvd.mp hx
    rw [teichmullerChar_of_dvd (dvd_mul_of_dvd_left hpx y), teichmullerChar_of_dvd hpx, zero_mul]

/-- Every value of `teichmullerChar` satisfies the Frobenius fixed-point equation
`w(x)^p = w(x)`. -/
@[simp, grind =]
theorem teichmullerChar_pow_prime (x : ℤ_[p]) :
    teichmullerChar p x ^ p = teichmullerChar p x := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.pos
    rw [teichmullerChar_units]
    have hpow : (teichmullerUnit p u : ℤ_[p]) ^ (p - 1 + 1) =
        (teichmullerUnit p u : ℤ_[p]) ^ (p - 1) * (teichmullerUnit p u : ℤ_[p]) :=
      pow_succ _ _
    rw [hp1] at hpow
    rw [hpow, ← Units.val_pow_eq_pow_val, teichmullerUnit_pow, Units.val_one, one_mul]
  · rw [teichmullerChar_of_dvd (PadicInt.not_isUnit_iff_dvd.mp hx), zero_pow hp.out.ne_zero]

/-- Reducing `teichmullerChar p x` modulo `p` recovers `toZMod x` for every `x : ℤ_[p]`. -/
@[simp, grind =]
theorem toZMod_teichmullerChar (x : ℤ_[p]) :
    toZMod (teichmullerChar p x) = toZMod x := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    rw [teichmullerChar_units, toZMod_teichmullerUnit]
  · have hpx : (p : ℤ_[p]) ∣ x := PadicInt.not_isUnit_iff_dvd.mp hx
    have hmod : toZMod x = 0 := by
      rcases hpx with ⟨k, rfl⟩
      rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    rw [teichmullerChar_of_dvd hpx, map_zero, hmod]

/-- **Unique characterization of `teichmullerChar` on `ℤ_[p]`**: `y = teichmullerChar p x` if and
only if `y ^ p = y` and `toZMod y = toZMod x`. -/
theorem eq_teichmullerChar_iff {x y : ℤ_[p]} :
    y ^ p = y ∧ toZMod y = toZMod x ↔ y = teichmullerChar p x := by
  refine ⟨fun ⟨hpow, hmod⟩ ↦ ?_, fun h ↦ h ▸ ⟨teichmullerChar_pow_prime x,
    toZMod_teichmullerChar x⟩⟩
  by_cases hy : IsUnit y
  · obtain ⟨ζ, rfl⟩ := hy
    have hζ_pow : ζ ^ (p - 1) = 1 := by
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.pos
      apply Units.ext
      apply mul_right_cancel₀ ζ.ne_zero
      rw [← Units.val_mul, ← pow_succ, hp1, Units.val_pow_eq_pow_val, hpow, Units.val_one, one_mul]
    have hx : IsUnit x := by
      by_contra hnx
      have hpx : (p : ℤ_[p]) ∣ x := PadicInt.not_isUnit_iff_dvd.mp hnx
      have hx0 : toZMod x = 0 := by
        rcases hpx with ⟨k, rfl⟩
        rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
      have hζ0 : toZMod (ζ : ℤ_[p]) = 0 := hmod.trans hx0
      have hpζ : (p : ℤ_[p]) ∣ (ζ : ℤ_[p]) := by
        rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
          ← PadicInt.ker_toZMod, RingHom.mem_ker]
        exact hζ0
      exact PadicInt.not_isUnit_iff_dvd.mpr hpζ ζ.isUnit
    obtain ⟨u, rfl⟩ := hx
    rw [teichmullerChar_units]
    exact congrArg Units.val ((teichmullerUnit_eq_iff.mpr ⟨hζ_pow, hmod⟩).symm)
  · have hpy : (p : ℤ_[p]) ∣ y := PadicInt.not_isUnit_iff_dvd.mp hy
    have hy0 : y = 0 := by
      by_contra hne
      have hnorm_lt : ‖y‖ < 1 := (PadicInt.norm_lt_one_iff_dvd y).mpr hpy
      have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hne
      have hnorm_eq : ‖y‖ ^ p = ‖y‖ := by rw [← norm_pow, hpow]
      have hlt : ‖y‖ ^ p < ‖y‖ := by
        have hp1 : 1 < p := hp.out.one_lt
        have hp_sub : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.pos).symm
        calc ‖y‖ ^ p = ‖y‖ ^ ((p - 1) + 1) := by rw [← hp_sub]
          _ = ‖y‖ ^ (p - 1) * ‖y‖ := pow_succ ‖y‖ (p - 1)
          _ < 1 * ‖y‖ := mul_lt_mul_of_pos_right
              (pow_lt_one₀ (norm_nonneg y) hnorm_lt (Nat.sub_ne_zero_of_lt hp1)) hnorm_pos
          _ = ‖y‖ := one_mul _
      exact hlt.ne hnorm_eq
    have hx_dvd : (p : ℤ_[p]) ∣ x := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
        ← PadicInt.ker_toZMod, RingHom.mem_ker, ← hmod, hy0, map_zero]
    rw [hy0, teichmullerChar_of_dvd hx_dvd]

/-- **Prime-power limit characterization of `teichmullerChar`**: for every `x : ℤ_[p]`,
`x ^ (p ^ n) → teichmullerChar p x` as `n → ∞`. -/
theorem tendsto_pow_pow_prime_teichmullerChar (x : ℤ_[p]) :
    Tendsto (fun n : ℕ ↦ x ^ (p ^ n)) atTop (𝓝 (teichmullerChar p x)) := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    rw [teichmullerChar_units]
    exact tendsto_pow_pow_prime_teichmullerUnit u
  · have hpx : (p : ℤ_[p]) ∣ x := PadicInt.not_isUnit_iff_dvd.mp hx
    rw [teichmullerChar_of_dvd hpx, tendsto_zero_iff_norm_tendsto_zero]
    have hlt : ‖x‖ < 1 := (PadicInt.norm_lt_one_iff_dvd x).mpr hpx
    have hpow : Tendsto (fun m : ℕ ↦ ‖x‖ ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg x) hlt
    have hexp : Tendsto (fun n : ℕ ↦ p ^ n) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by
        have hbn : b ≤ 2 ^ n := le_trans (Nat.lt_pow_self (by decide : 1 < 2)).le
          (Nat.pow_le_pow_right (by decide) hn)
        exact hbn.trans (Nat.pow_le_pow_left hp.out.two_le n)⟩
    simpa only [Function.comp_def, norm_pow] using hpow.comp hexp

end TeichmullerCharAPI

end TeichmullerChar

/-! ### 2. The $p$-adic $q$-angle bracket `⟨x : u⟩` and continuous $s$-powers -/

section PadicQAngle

/-- **The $p$-adic $q$-angle bracket** `⟨x : u⟩ = w(x)⁻¹ * [x]_u` for `‖u - 1‖ < 1` and
`x : ℤ_[p]ˣ`, defined division-free via `PadicInt.padicQBracket`. -/
noncomputable def padicQAngle (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (u : K) (hu : ‖u - 1‖ < 1)
    (x : ℤ_[p]ˣ) : K :=
  TauCeti.padicIntAlgebraMap p K ((teichmullerUnit p x)⁻¹ : ℤ_[p]ˣ) *
    padicQBracket p u hu (x : ℤ_[p])

/-- Definitional unfolding of `padicQAngle`. -/
theorem padicQAngle_def (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (u : K) (hu : ‖u - 1‖ < 1) (x : ℤ_[p]ˣ) :
    padicQAngle p u hu x =
      TauCeti.padicIntAlgebraMap p K ((teichmullerUnit p x)⁻¹ : ℤ_[p]ˣ) *
        padicQBracket p u hu (x : ℤ_[p]) := rfl

section PadicQAngleAPI
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
  [CompleteSpace K]

/-- Evaluation at `x = 1`: `padicQAngle p u hu 1 = 1`. -/
@[simp, grind =]
theorem padicQAngle_one_right (u : K) (hu : ‖u - 1‖ < 1) :
    padicQAngle p u hu 1 = 1 := by
  simp [padicQAngle_def]

/-- Specialization at `u = 1`: `padicQAngle p 1 hu x = w(x)⁻¹ * x` in `K`. -/
@[simp, grind =]
theorem padicQAngle_one_left {hu : ‖(1 : K) - 1‖ < 1} (x : ℤ_[p]ˣ) :
    padicQAngle p (1 : K) hu x =
      TauCeti.padicIntAlgebraMap p K (((teichmullerUnit p x)⁻¹ * x : ℤ_[p]ˣ) : ℤ_[p]) := by
  rw [padicQAngle_def, padicQBracket_one_left, Units.val_mul, map_mul]

/-- Evaluation on a coprime natural unit `a`: `⟨a : u⟩ = w(a)⁻¹ * [a]_u`. -/
@[simp, grind =]
theorem padicQAngle_natUnit (u : K) (hu : ‖u - 1‖ < 1) (a : ℕ) (ha : ¬ p ∣ a) :
    padicQAngle p u hu (natUnitOfNotDvd p a ha) =
      TauCeti.padicIntAlgebraMap p K ((teichmullerUnit p (natUnitOfNotDvd p a ha))⁻¹ : ℤ_[p]ˣ) *
        QAnalogue.qInt u a := by
  rw [padicQAngle_def, val_natUnitOfNotDvd, padicQBracket_natCast]

/-- Rational quotient form of `padicQAngle` when `u ≠ 1`:
`⟨a : u⟩ = w(a)⁻¹ * ((1 - u ^ a) / (1 - u))`. -/
theorem padicQAngle_natUnit_eq_div {u : K} (hu : ‖u - 1‖ < 1) (hu1 : u ≠ 1) (a : ℕ)
    (ha : ¬ p ∣ a) :
    padicQAngle p u hu (natUnitOfNotDvd p a ha) =
      TauCeti.padicIntAlgebraMap p K ((teichmullerUnit p (natUnitOfNotDvd p a ha))⁻¹ : ℤ_[p]ˣ) *
        ((1 - u ^ a) / (1 - u)) := by
  rw [padicQAngle_natUnit]
  congr 1
  exact (eq_div_iff (sub_ne_zero.mpr hu1.symm)).mpr <| by
    rw [mul_comm, QAnalogue.one_sub_mul_qInt]

variable [IsUltrametricDist K]

/-- Every $p$-adic $q$-angle bracket lies strictly inside the open unit ball around `1`. -/
@[simp]
theorem norm_padicQAngle_sub_one_lt_one (u : K) (hu : ‖u - 1‖ < 1) (x : ℤ_[p]ˣ) :
    ‖padicQAngle p u hu x - 1‖ < 1 := by
  rw [padicQAngle_def]
  exact norm_teichmullerUnit_inv_mul_padicQBracket_sub_one_lt_one hu x

/-- Every $p$-adic $q$-angle bracket has norm `1`. -/
@[simp]
theorem norm_padicQAngle_eq_one (u : K) (hu : ‖u - 1‖ < 1) (x : ℤ_[p]ˣ) :
    ‖padicQAngle p u hu x‖ = 1 :=
  norm_eq_one_of_norm_sub_one_lt_one (norm_padicQAngle_sub_one_lt_one u hu x)

end PadicQAngleAPI

/-- Continuous $p$-adic power `s ↦ ⟨x : u⟩^s` in `C(ℤ_[p], K)`, obtained by feeding the
$q$-angle bracket `padicQAngle p u hu x` into `PadicInt.padicQPow`. -/
noncomputable def padicQAnglePow (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (u : K) (hu : ‖u - 1‖ < 1)
    (x : ℤ_[p]ˣ) : C(ℤ_[p], K) :=
  padicQPow p (padicQAngle p u hu x) (norm_padicQAngle_sub_one_lt_one u hu x)

/-- Definitional unfolding of `padicQAnglePow`. -/
theorem padicQAnglePow_def (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (u : K) (hu : ‖u - 1‖ < 1)
    (x : ℤ_[p]ˣ) :
    padicQAnglePow p u hu x =
      padicQPow p (padicQAngle p u hu x) (norm_padicQAngle_sub_one_lt_one u hu x) := rfl

section PadicQAnglePowAPI
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Pointwise evaluation of `padicQAnglePow`. -/
theorem padicQAnglePow_apply (u : K) (hu : ‖u - 1‖ < 1) (x : ℤ_[p]ˣ) (s : ℤ_[p]) :
    padicQAnglePow p u hu x s =
      padicQPow p (padicQAngle p u hu x) (norm_padicQAngle_sub_one_lt_one u hu x) s := rfl

/-- Specialization of `padicQAnglePow` at a natural number `m : ℕ` equals `⟨x : u⟩ ^ m`. -/
@[simp, grind =]
theorem padicQAnglePow_natCast (u : K) (hu : ‖u - 1‖ < 1) (x : ℤ_[p]ˣ) (m : ℕ) :
    padicQAnglePow p u hu x (m : ℤ_[p]) = padicQAngle p u hu x ^ m :=
  padicQPow_natCast _ _ m

/-- Base value `padicQAnglePow p u hu x 0 = 1`. -/
@[simp, grind =]
theorem padicQAnglePow_zero (u : K) (hu : ‖u - 1‖ < 1) (x : ℤ_[p]ˣ) :
    padicQAnglePow p u hu x 0 = 1 :=
  padicQPow_zero _ _

/-- Value at `1`: `padicQAnglePow p u hu x 1 = padicQAngle p u hu x`. -/
@[simp, grind =]
theorem padicQAnglePow_one (u : K) (hu : ‖u - 1‖ < 1) (x : ℤ_[p]ˣ) :
    padicQAnglePow p u hu x 1 = padicQAngle p u hu x :=
  padicQPow_one_right _ _

/-- Additive-to-multiplicative law for `padicQAnglePow`. -/
theorem padicQAnglePow_add (u : K) (hu : ‖u - 1‖ < 1) (x : ℤ_[p]ˣ) (s t : ℤ_[p]) :
    padicQAnglePow p u hu x (s + t) = padicQAnglePow p u hu x s * padicQAnglePow p u hu x t :=
  padicQPow_add _ _ s t

/-- **Fermat-Teichmüller specialization**: whenever `(p - 1) ∣ (m + 1)`, the Teichmüller
prefactor cancels, yielding `w(x)⁻¹ * ⟨x : u⟩ ^ m = [x]_u ^ m`. -/
theorem teichmullerUnit_inv_mul_padicQAnglePow_of_dvd (u : K) (hu : ‖u - 1‖ < 1) (x : ℤ_[p]ˣ)
    {m : ℕ} (hm : p - 1 ∣ m + 1) :
    TauCeti.padicIntAlgebraMap p K ((teichmullerUnit p x)⁻¹ : ℤ_[p]ˣ) *
        padicQAnglePow p u hu x (m : ℤ_[p]) =
      padicQBracket p u hu (x : ℤ_[p]) ^ m := by
  obtain ⟨k, hk⟩ := hm
  have hω_inv_pow : ((teichmullerUnit p x)⁻¹ : ℤ_[p]ˣ) ^ (m + 1) = 1 := by
    rw [hk, pow_mul, inv_pow, teichmullerUnit_pow, inv_one, one_pow]
  rw [padicQAnglePow_natCast, padicQAngle_def, mul_pow, ← mul_assoc, ← pow_succ', ← map_pow,
    ← Units.val_pow_eq_pow_val, hω_inv_pow, Units.val_one, map_one, one_mul]

end PadicQAnglePowAPI

end PadicQAngle

end Papers.arxiv_1211_2350
