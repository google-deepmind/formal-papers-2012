module

/- Source paper attribution (adapted work):
   Adapted from: Serkan Araci, Mehmet Acikgoz, Kyoung-Ho Park, and Hassan Jolany,
   "A unification of the multiple twisted Euler and Genocchi numbers and polynomials
   associated with p-adic q-integral on Z_p at q=-1", arXiv:1201.1315 (v1),
   https://arxiv.org/abs/1201.1315 (Bull. Malays. Math. Sci. Soc. 37(2) (2014) 543-554).
   Copyright (c) 2012 the authors, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/,
   https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties
   (Sections 5-6, Disclaimer of Warranties and Limitation on Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_1201_1315.FermionicCore
public import Papers.arxiv_1201_1315.OzdenSeries
public import Papers.arxiv_1201_1315.PolylogZeta

import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Sym.Card
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Multiple Twisted Ozden Zeta Function and Negative-Integer Interpolation

Formalizes Section 3 of `main.tex` (`arXiv:1201.1315v1`):
`multiIndexCountPoly`, `multiTwistedOzdenZeta`, multi-index Dirichlet series, negative-integer
interpolation of `multiTwistedOzdenNumber`, classical bridges, formalization-note witnesses, and a
torsion witness.

## Source correspondence (`main.tex`, `arXiv:1201.1315v1`)
- `Eqs. (3.1)–(3.2)` (`lines 1210–1242`):
  `multiIndexCountPoly`, `card_piAntidiag_univ_fin`,
  `multiTwistedOzdenNumber_eq_tsum_of_norm_lt_one`,
  `multiTwistedOzdenNumber_zero_shift_eq_tsum_of_norm_lt_one`.
- Zeta construction (`lines 1244–1259`): `multiTwistedOzdenZeta`, `multiTwistedOzdenZetaRealPow`,
  `differentiable_multiTwistedOzdenZeta`, `hasSum_multiTwistedOzdenZeta_of_norm_lt_one`,
  `multiTwistedOzdenZeta_eq_tsum_of_norm_lt_one`, `multiTwistedOzdenZeta_eq_tsum_of_re_gt`.
- `Theorem 12` (`lines 1263–1285`): `multiTwistedOzdenZeta_neg_nat`,
  `multiTwistedOzdenZetaRealPow_neg_nat`, `multiTwistedOzdenZetaRealPow_neg_nat_of_cond`,
  `multiTwistedOzdenZetaRealPow_neg_nat_torsion`, and Euler, Genocchi, and Bernoulli bridges.

## Formalization notes
- **Omitted $a^{-h b}$ factor (`lines 1223, 1237, 1247`)**: $(w \beta^b e^t - a^b)^{-1} =
  -a^{-b} (1 - w (\beta / a)^b e^t)^{-1}$ yields $a^{-h b} = A^{-h}$
  (`multiTwistedOzdenZeta_missing_a_pow_counterexample`), with $2^{h(1-k)}$ guarded in `ℤ`.
- **Analytic continuation outside $\lVert w (\beta / a)^b \rVert \le 1$ (`lines 1247–1254`)**:
  `not_summable_multiTwistedOzdenZeta_series_of_one_lt_norm` and
  `multiTwistedOzdenZeta_outside_disk_counterexample`; continued globally via `polylogZeta`.
- **Sharpness of $n \ge 1$ (`lines 1239, 1280`)**: At $n = 0$ the $f = 0$ tuple adds $+ 1$
  (`multiTwistedOzdenNumber_zero_shift_eq_tsum_of_norm_lt_one`,
  `multiTwistedOzdenZeta_zero_nat_ne_number`).
-/

public section

namespace Papers.arxiv_1201_1315

open Complex Filter Finset Set
open PaperLib.DirichletEta
open PowerSeries (C X coeff constantCoeff exp mk)
open scoped Polynomial PowerSeries Topology

/-- Stars-and-bars polynomial $P_h(X) = \frac{1}{(h - 1)!} \prod_{j=0}^{h-2} (X + j + 1)$ for
$h \ge 1$ (and $0$ at $h = 0$), counting $h$-tuples in $\mathbb{N}^h$ with prescribed sum. -/
@[expose] noncomputable def multiIndexCountPoly (h : ℕ) : Polynomial ℂ :=
  if h = 0 then 0 else Polynomial.C (((h - 1).factorial : ℂ)⁻¹) *
    ∏ j ∈ Finset.range (h - 1), (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℂ))
/-- Explicit conditional formula for `multiIndexCountPoly`. -/
theorem multiIndexCountPoly_def (h : ℕ) : multiIndexCountPoly h = if h = 0 then 0 else
    Polynomial.C (((h - 1).factorial : ℂ)⁻¹) *
      ∏ j ∈ Finset.range (h - 1), (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℂ)) := rfl
/-- Evaluation of `multiIndexCountPoly` at order $0$. -/
@[simp, grind =] theorem multiIndexCountPoly_zero : multiIndexCountPoly 0 = 0 := rfl
/-- Evaluation of `multiIndexCountPoly` at order $1$. -/
@[simp, grind =] theorem multiIndexCountPoly_one : multiIndexCountPoly 1 = 1 := by
  rw [multiIndexCountPoly_def, ite_eq_right one_ne_zero]; simp

/-- Step recurrence $P_{h+1}(X) = h^{-1} (X + h) P_h(X)$ for $1 \le h$. -/
theorem multiIndexCountPoly_succ {h : ℕ} (hh : 1 ≤ h) : multiIndexCountPoly (h + 1) =
    Polynomial.C ((h : ℂ)⁻¹) * (Polynomial.X + Polynomial.C (h : ℂ)) * multiIndexCountPoly h := by
  rw [multiIndexCountPoly_def, ite_eq_right (Nat.succ_ne_zero h),
    multiIndexCountPoly_def, ite_eq_right (by omega : h ≠ 0), Nat.add_sub_cancel]
  have hsub : h = h - 1 + 1 := (Nat.sub_add_cancel hh).symm
  conv_lhs => rw [hsub, Finset.prod_range_succ, Nat.factorial_succ]
  rw [← hsub]; push_cast; rw [mul_inv, Polynomial.C_mul]; ring

/-- Degree bound $\deg P_h \le h - 1$ for all $h \in \mathbb{N}$. -/
theorem natDegree_multiIndexCountPoly_le (h : ℕ) : (multiIndexCountPoly h).natDegree ≤ h - 1 := by
  rcases eq_or_ne h 0 with rfl | hh0; · simp
  rw [multiIndexCountPoly_def, ite_eq_right hh0]; refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]; exact (Polynomial.natDegree_prod_le _ _).trans
    ((Finset.sum_congr rfl fun _ _ ↦ Polynomial.natDegree_X_add_C _).trans (by simp)).le

/-- Value of `multiIndexCountPoly h` ($1 \le h$) at $m \in \mathbb{N}$ is $\binom{m+h-1}{h-1}$. -/
theorem eval_multiIndexCountPoly_nat {h : ℕ} (hh : 1 ≤ h) (m : ℕ) :
    (multiIndexCountPoly h).eval (m : ℂ) = (((m + h - 1).choose (h - 1) : ℕ) : ℂ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hh; induction d with
  | zero => simp
  | succ d ih =>
    have hd1 : 1 ≤ d + 1 := Nat.succ_pos d
    rw [multiIndexCountPoly_succ hd1, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, ih hd1, Nat.add_sub_cancel,
      Nat.add_sub_cancel, show m + (d + 1) - 1 = m + d by omega,
      show m + (d + 1 + 1) - 1 = m + d + 1 by omega,
      show (m : ℂ) + ((d + 1 : ℕ) : ℂ) = ((m + d + 1 : ℕ) : ℂ) by push_cast; ring, mul_assoc,
      (mod_cast Nat.add_one_mul_choose_eq (m + d) d : ((m + d + 1 : ℕ) : ℂ) *
        (((m + d).choose d : ℕ) : ℂ) = (((m + d + 1).choose (d + 1) : ℕ) : ℂ) * ((d + 1 : ℕ) : ℂ))]
    field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)]

/-- Cardinality of `Finset.piAntidiag Finset.univ m` on `Fin h` ($1 \le h$). -/
theorem card_piAntidiag_univ_fin (h m : ℕ) (hh : 1 ≤ h) :
    (Finset.piAntidiag (Finset.univ : Finset (Fin h)) m).card = (m + h - 1).choose (h - 1) := by
  rw [← Finset.map_sym_eq_piAntidiag, Finset.card_map, Finset.sym_univ, Finset.card_univ,
    Sym.card_sym_eq_choose, Fintype.card_fin, show h + m - 1 = m + (h - 1) by omega,
    show m + h - 1 = m + (h - 1) by omega, Nat.choose_symm_add]
/-- Cast of `(Finset.piAntidiag Finset.univ m).card` equals `(multiIndexCountPoly h).eval m`. -/
theorem card_piAntidiag_eq_eval_multiIndexCountPoly {h : ℕ} (hh : 1 ≤ h) (m : ℕ) :
    ((Finset.piAntidiag (Finset.univ : Finset (Fin h)) m).card : ℂ) =
      (multiIndexCountPoly h).eval (m : ℂ) := by
  rw [card_piAntidiag_univ_fin h m hh, eval_multiIndexCountPoly_nat hh m]
private lemma sum_coeff_multiIndexCountPoly_succ {h : ℕ} (hh : 1 ≤ h) (g : ℕ → ℂ) :
    ∑ r ∈ Finset.range (h + 1), (multiIndexCountPoly (h + 1)).coeff r * g r = (h : ℂ)⁻¹ *
      ((∑ r ∈ Finset.range h, (multiIndexCountPoly h).coeff r * g (r + 1)) +
        (h : ℂ) * ∑ r ∈ Finset.range h, (multiIndexCountPoly h).coeff r * g r) := by
  have hPh : (multiIndexCountPoly h).coeff h = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
    ((natDegree_multiIndexCountPoly_le h).trans_lt (by omega))
  have step : ∀ r, (multiIndexCountPoly (h + 1)).coeff r * g r = (h : ℂ)⁻¹ *
      ((Polynomial.X * multiIndexCountPoly h).coeff r * g r +
        (h : ℂ) * ((multiIndexCountPoly h).coeff r * g r)) := fun r ↦ by
    rw [multiIndexCountPoly_succ hh, mul_assoc, add_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_add, Polynomial.coeff_C_mul]; ring
  simp_rw [step, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1; congr 1
  · rw [Finset.sum_range_succ', Polynomial.coeff_X_mul_zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Polynomial.coeff_X_mul]
  · rw [Finset.sum_range_succ, hPh, zero_mul, add_zero]

/-- Globally analytically continued multiple twisted Ozden zeta function of order $h$:
$2^{h(1-k)} (-1)^h A^{-h} \sum_{r=0}^{h-1} [X^r]P_h(X)\,\mathrm{polylogZeta}(w(B/A), s-r)$. -/
@[expose] noncomputable def multiTwistedOzdenZeta (h : ℕ) (w s : ℂ) (k : ℕ) (A B : ℂ) : ℂ :=
  if h = 0 then 0 else (2 : ℂ) ^ ((h : ℤ) * (1 - (k : ℤ))) * (-1 : ℂ) ^ h * A⁻¹ ^ h *
    ∑ r ∈ Finset.range h, (multiIndexCountPoly h).coeff r * polylogZeta (w * (B / A)) (s - (r : ℂ))
/-- Definitional formula for `multiTwistedOzdenZeta`. -/
theorem multiTwistedOzdenZeta_def (h : ℕ) (w s : ℂ) (k : ℕ) (A B : ℂ) :
    multiTwistedOzdenZeta h w s k A B = if h = 0 then 0 else
      (2 : ℂ) ^ ((h : ℤ) * (1 - (k : ℤ))) * (-1 : ℂ) ^ h * A⁻¹ ^ h * ∑ r ∈ Finset.range h,
        (multiIndexCountPoly h).coeff r * polylogZeta (w * (B / A)) (s - (r : ℂ)) := rfl
/-- Evaluation of `multiTwistedOzdenZeta` at order $0$. -/
@[simp, grind =] theorem multiTwistedOzdenZeta_zero (w s : ℂ) (k : ℕ) (A B : ℂ) :
    multiTwistedOzdenZeta 0 w s k A B = 0 := rfl
private lemma multiTwistedOzdenZeta_of_pos {h : ℕ} (hh : 1 ≤ h) (w s : ℂ) (k : ℕ) (A B : ℂ) :
    multiTwistedOzdenZeta h w s k A B = (2 : ℂ) ^ ((h : ℤ) * (1 - (k : ℤ))) * (-1 : ℂ) ^ h *
      A⁻¹ ^ h * ∑ r ∈ Finset.range h,
        (multiIndexCountPoly h).coeff r * polylogZeta (w * (B / A)) (s - (r : ℂ)) := by
  rw [multiTwistedOzdenZeta_def, ite_eq_right (by omega)]
/-- Order-$1$ specialization of `multiTwistedOzdenZeta` via `polylogZeta`. -/
theorem multiTwistedOzdenZeta_one_h (w s : ℂ) (k : ℕ) (A B : ℂ) :
    multiTwistedOzdenZeta 1 w s k A B =
      -(2 : ℂ) ^ (1 - (k : ℤ)) * A⁻¹ * polylogZeta (w * (B / A)) s := by
  rw [multiTwistedOzdenZeta_of_pos le_rfl, Finset.sum_range_one, multiIndexCountPoly_one,
    Polynomial.coeff_one, ite_eq_left rfl]
  simp only [one_mul, pow_one, Nat.cast_zero, sub_zero]; ring
/-- Real-power wrapper specializing $A = (a^b : \mathbb{C})$ and $B = \beta^b$. -/
@[expose]
noncomputable def multiTwistedOzdenZetaRealPow (h : ℕ) (w s : ℂ) (k : ℕ) (a b : ℝ) (β : ℂ) : ℂ :=
  multiTwistedOzdenZeta h w s k ((a ^ b : ℝ) : ℂ) (β ^ (b : ℂ))
/-- Definitional formula for `multiTwistedOzdenZetaRealPow`. -/
theorem multiTwistedOzdenZetaRealPow_def (h : ℕ) (w s : ℂ) (k : ℕ) (a b : ℝ) (β : ℂ) :
    multiTwistedOzdenZetaRealPow h w s k a b β =
      multiTwistedOzdenZeta h w s k ((a ^ b : ℝ) : ℂ) (β ^ (b : ℂ)) := rfl

/-- Entire holomorphy of `s ↦ multiTwistedOzdenZeta h w s k A B` when $w (B / A) \ne 1$. -/
theorem differentiable_multiTwistedOzdenZeta (h : ℕ) {w : ℂ} (k : ℕ) {A B : ℂ}
    (hz : w * (B / A) ≠ 1) : Differentiable ℂ (fun s ↦ multiTwistedOzdenZeta h w s k A B) := by
  rcases eq_or_ne h 0 with rfl | hh0; · simp
  rw [funext fun s ↦ multiTwistedOzdenZeta_of_pos (Nat.pos_of_ne_zero hh0) w s k A B]
  refine Differentiable.const_mul (Differentiable.fun_sum fun r _ ↦ ?_) _
  exact ((differentiable_polylogZeta hz).comp (differentiable_id.sub_const (r : ℂ))).const_mul _

private def multiIndexSigmaEquiv (h : ℕ) :
    (Σ m : ℕ, {f : Fin h → ℕ // f ∈ Finset.piAntidiag Finset.univ (m + 1)}) ≃
      {f : Fin h → ℕ // ∑ i, f i ≠ 0} where
  toFun p := ⟨p.2.1, by change Finset.univ.sum p.2.1 ≠ 0; rw [(Finset.mem_piAntidiag.mp p.2.2).1]
                        exact Nat.succ_ne_zero _⟩
  invFun f := ⟨∑ i, f.1 i - 1, ⟨f.1, Finset.mem_piAntidiag.mpr
    ⟨by change ∑ i, f.1 i = _; have := f.2; omega, fun _ _ ↦ Finset.mem_univ _⟩⟩⟩
  left_inv p := by rcases p with ⟨m, ⟨f, hf⟩⟩; ext <;> simp [(Finset.mem_piAntidiag.mp hf).1]
  right_inv f := by ext; rfl
private lemma hasSum_multiIndex_core {h : ℕ} (hh : 1 ≤ h) (w s : ℂ) {A B : ℂ}
    (hnorm : ∀ r ∈ Finset.range h, Summable fun m : ℕ ↦
      ‖(w * (B / A)) ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-(s - (r : ℂ)))‖)
    (hsum : ∀ r ∈ Finset.range h, HasSum (fun m : ℕ ↦
      (w * (B / A)) ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-(s - (r : ℂ))))
      (polylogZeta (w * (B / A)) (s - (r : ℂ)))) :
    HasSum (fun f : {f : Fin h → ℕ // ∑ i, f i ≠ 0} ↦ w ^ (∑ i, f.1 i) * (B / A) ^ (∑ i, f.1 i) /
      ((∑ i, f.1 i : ℕ) : ℂ) ^ s) (∑ r ∈ Finset.range h,
        (multiIndexCountPoly h).coeff r * polylogZeta (w * (B / A)) (s - (r : ℂ))) := by
  set z : ℂ := w * (B / A)
  let G : (Σ m : ℕ, {f : Fin h → ℕ // f ∈ Finset.piAntidiag Finset.univ (m + 1)}) → ℂ :=
    (fun f : {f : Fin h → ℕ // ∑ i, f i ≠ 0} ↦ w ^ (∑ i, f.1 i) * (B / A) ^ (∑ i, f.1 i) /
      ((∑ i, f.1 i : ℕ) : ℂ) ^ s) ∘ multiIndexSigmaEquiv h
  have hsh : ∀ m r : ℕ, ((m + 1 : ℕ) : ℂ) ^ r * (z ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-s)) =
      z ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-(s - (r : ℂ))) := fun m r ↦ by
    rw [show -(s - (r : ℂ)) = (r : ℂ) + (-s) by ring,
      cpow_add _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), cpow_natCast]; ring
  have hG : ∀ p, G p = z ^ (p.1 + 1) * ((p.1 + 1 : ℕ) : ℂ) ^ (-s) := by
    rintro ⟨m, ⟨f, hf⟩⟩; change w ^ (∑ i, f i) * (B / A) ^ (∑ i, f i) / ((∑ i, f i : ℕ) : ℂ) ^ s = _
    have hsf : ∑ i, f i = m + 1 := (Finset.mem_piAntidiag.mp hf).1
    rw [hsf, ← mul_pow, div_eq_mul_inv, cpow_neg]
  have hcard : ∀ m : ℕ, (((Finset.piAntidiag (Finset.univ : Finset (Fin h)) (m + 1)).card : ℕ) :
      ℂ) = ∑ r ∈ Finset.range h, (multiIndexCountPoly h).coeff r * ((m + 1 : ℕ) : ℂ) ^ r := by
    intro m; have hd : _ < h := (natDegree_multiIndexCountPoly_le h).trans_lt (by omega)
    rw [card_piAntidiag_eq_eval_multiIndexCountPoly hh (m + 1), Polynomial.eval_eq_sum_range' hd]
  have hfiber : ∀ m : ℕ, HasSum (fun y ↦ G ⟨m, y⟩) (∑ r ∈ Finset.range h,
      (multiIndexCountPoly h).coeff r * (z ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-(s - (r : ℂ))))) :=
    fun m ↦ (show (∑ y : {f : Fin h → ℕ // f ∈ Finset.piAntidiag Finset.univ (m + 1)}, G ⟨m, y⟩) =
        ∑ r ∈ Finset.range h, (multiIndexCountPoly h).coeff r *
          (z ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-(s - (r : ℂ)))) by
      simp_rw [hG]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        hcard m, Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_assoc, hsh]) ▸
      hasSum_fintype _
  have hG_norm : Summable (fun p ↦ ‖G p‖) := by
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun m ↦ (hasSum_fintype _).summable, Summable.of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (summable_sum fun r hr ↦ (hnorm r hr).mul_left ‖(multiIndexCountPoly h).coeff r‖)⟩
    rw [tsum_fintype]; simp_rw [hG]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul, ← Complex.norm_natCast, hcard m, ← norm_mul, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ by rw [mul_assoc, hsh, norm_mul])
  exact (multiIndexSigmaEquiv h).hasSum_iff.mp (HasSum.sigma_of_hasSum
    (hasSum_sum fun r hr ↦ (hsum r hr).mul_left _) hfiber (Summable.of_norm hG_norm))
private lemma summable_norm_polylog_shift {z : ℂ} (hz : ‖z‖ < 1) (w : ℂ) :
    Summable (fun m : ℕ ↦ ‖z ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-w)‖) := by
  let K : ℕ := Nat.ceil (-w.re)
  have hmaj : Summable (fun m : ℕ ↦ ((m + 1 : ℝ) ^ K) * ‖z‖ ^ (m + 1)) :=
    ((summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one K (r := ‖z‖)
      (by simpa using hz))).congr fun m ↦ by simp only [Nat.cast_add, Nat.cast_one]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hmaj
  rw [norm_mul, norm_pow, show ((m + 1 : ℕ) : ℂ) = ((m + 1 : ℝ) : ℂ) by push_cast; rfl,
    norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re, mul_comm (((m + 1 : ℝ) ^ K))]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) _); rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) m]) (Nat.le_ceil _)

/-- Multi-index `HasSum` for `multiTwistedOzdenZeta` ($1 \le h$, $\lVert w (B / A) \rVert < 1$). -/
theorem hasSum_multiTwistedOzdenZeta_of_norm_lt_one {h : ℕ} (hh : 1 ≤ h) {w : ℂ} (s : ℂ) (k : ℕ)
    {A B : ℂ} (hz : ‖w * (B / A)‖ < 1) :
    HasSum (fun f : {f : Fin h → ℕ // ∑ i, f i ≠ 0} ↦ (2 : ℂ) ^ ((h : ℤ) * (1 - (k : ℤ))) *
      (-1 : ℂ) ^ h * A⁻¹ ^ h * (w ^ (∑ i, f.1 i) * (B / A) ^ (∑ i, f.1 i) /
        ((∑ i, f.1 i : ℕ) : ℂ) ^ s)) (multiTwistedOzdenZeta h w s k A B) := by
  rw [multiTwistedOzdenZeta_of_pos hh]
  exact (hasSum_multiIndex_core hh w s (fun r _ ↦ summable_norm_polylog_shift hz (s - (r : ℂ)))
    (fun r _ ↦ hasSum_polylogZeta_of_norm_lt_one hz (s - (r : ℂ)))).mul_left _
/-- Multi-index `tsum` for `multiTwistedOzdenZeta` ($1 \le h$, $\lVert w (B / A) \rVert < 1$). -/
theorem multiTwistedOzdenZeta_eq_tsum_of_norm_lt_one {h : ℕ} (hh : 1 ≤ h) {w : ℂ} (s : ℂ) (k : ℕ)
    {A B : ℂ} (hz : ‖w * (B / A)‖ < 1) :
    multiTwistedOzdenZeta h w s k A B = (2 : ℂ) ^ ((h : ℤ) * (1 - (k : ℤ))) * (-1 : ℂ) ^ h *
      A⁻¹ ^ h * ∑' f : {f : Fin h → ℕ // ∑ i, f i ≠ 0},
        w ^ (∑ i, f.1 i) * (B / A) ^ (∑ i, f.1 i) / ((∑ i, f.1 i : ℕ) : ℂ) ^ s := by
  rw [← (hasSum_multiTwistedOzdenZeta_of_norm_lt_one hh s k hz).tsum_eq, tsum_mul_left]
/-- Multi-index `tsum` when $1 \le h$, $\lVert w (B / A) \rVert \le 1$, and $\mathrm{Re}(s) > h$. -/
theorem multiTwistedOzdenZeta_eq_tsum_of_re_gt {h : ℕ} (hh : 1 ≤ h) {w s : ℂ} (k : ℕ) {A B : ℂ}
    (hz : ‖w * (B / A)‖ ≤ 1) (hs : (h : ℝ) < s.re) :
    multiTwistedOzdenZeta h w s k A B = (2 : ℂ) ^ ((h : ℤ) * (1 - (k : ℤ))) * (-1 : ℂ) ^ h *
      A⁻¹ ^ h * ∑' f : {f : Fin h → ℕ // ∑ i, f i ≠ 0},
        w ^ (∑ i, f.1 i) * (B / A) ^ (∑ i, f.1 i) / ((∑ i, f.1 i : ℕ) : ℂ) ^ s := by
  have hnorm_r : ∀ r ∈ Finset.range h, Summable (fun m : ℕ ↦
      ‖(w * (B / A)) ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-(s - (r : ℂ)))‖) := fun r hr ↦ by
    have hr_lt : (r : ℝ) + 1 ≤ (h : ℝ) := mod_cast Finset.mem_range.mp hr
    have hp := Real.summable_nat_rpow.mpr (by simp [sub_re]; linarith : -(s - (r : ℂ)).re < -1)
    rw [← summable_nat_add_iff 1] at hp
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (hp.congr fun m ↦ by push_cast; rfl : Summable fun m : ℕ ↦ (m + 1 : ℝ) ^ (-(s - (r : ℂ)).re))
    rw [norm_mul, norm_pow, show ((m + 1 : ℕ) : ℂ) = ((m + 1 : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _)
      (pow_le_one₀ (norm_nonneg _) hz)
  have hc := hasSum_multiIndex_core hh w s hnorm_r fun r hr ↦ by
    have hr_lt : (r : ℝ) + 1 ≤ (h : ℝ) := mod_cast Finset.mem_range.mp hr
    rw [polylogZeta_eq_tsum_of_one_lt_re hz (by simp only [sub_re, natCast_re]; linarith)]
    exact (Summable.of_norm (hnorm_r r hr)).hasSum
  rw [multiTwistedOzdenZeta_of_pos hh, ← hc.tsum_eq]

private noncomputable def polylogGenSeries (z : ℂ) (hz : z ≠ 1) : ℂ⟦X⟧ :=
  (1 - C z * exp ℂ).invOfUnit (Units.mk0 (1 - z) (sub_ne_zero.mpr hz.symm))
private lemma mul_polylogGenSeries {z : ℂ} (hz : z ≠ 1) :
    (1 - C z * exp ℂ) * polylogGenSeries z hz = 1 := PowerSeries.mul_invOfUnit _ _ (by simp)
private lemma polylogGenSeries_mul {z : ℂ} (hz : z ≠ 1) :
    polylogGenSeries z hz * (1 - C z * exp ℂ) = 1 := PowerSeries.invOfUnit_mul _ _ (by simp)
private lemma two_zpow_h_one_sub (h k : ℕ) :
    (2 : ℂ) ^ ((h : ℤ) * (1 - (k : ℤ))) = (2 * (2 : ℂ)⁻¹ ^ k) ^ h := by
  rw [mul_comm (h : ℤ), zpow_mul, zpow_natCast, zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast,
    div_eq_mul_inv, inv_pow]
private lemma coeff_ozdenFactorSeries_pow_of_ne (h n : ℕ) {w : ℂ} (k : ℕ) {A : ℂ} (hA : A ≠ 0)
    {B : ℂ} (hne : w * B ≠ A) (hz1 : w * (B / A) ≠ 1) :
    coeff (n + k * h) (ozdenFactorSeries w k A B ^ h) = (2 : ℂ) ^ ((h : ℤ) * (1 - (k : ℤ))) *
      (-1 : ℂ) ^ h * A⁻¹ ^ h * coeff n (polylogGenSeries (w * (B / A)) hz1 ^ h) := by
  have hfac : ozdenFactorSeries w k A B =
      C (2 * (2 : ℂ)⁻¹ ^ k * (-1) * A⁻¹) * X ^ k * polylogGenSeries (w * (B / A)) hz1 := by
    symm; refine eq_ozdenFactorSeries_of_mul_eq (Or.inl hne) ?_
    have hden : C (w * B) * exp ℂ - C A = C (-A) * (1 - C (w * (B / A)) * exp ℂ) := by
      have hwB : -A * (w * (B / A)) = -(w * B) := by field_simp [hA]
      rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, hwB, map_neg, map_neg]; ring
    rw [hden, show C (-A) * (1 - C (w * (B / A)) * exp ℂ) *
        (C (2 * (2 : ℂ)⁻¹ ^ k * (-1) * A⁻¹) * X ^ k * polylogGenSeries (w * (B / A)) hz1) =
        (C (-A) * C (-A⁻¹)) * (C (2 * (2 : ℂ)⁻¹ ^ k) * X ^ k) *
          ((1 - C (w * (B / A)) * exp ℂ) * polylogGenSeries (w * (B / A)) hz1) by
        rw [show C (2 * (2 : ℂ)⁻¹ ^ k * (-1) * A⁻¹) = C (-A⁻¹) * C (2 * (2 : ℂ)⁻¹ ^ k) by
          rw [← map_mul]; congr 1; ring]; ring,
      ← map_mul, neg_mul_neg, mul_inv_cancel₀ hA, map_one, one_mul, mul_polylogGenSeries hz1,
      mul_one]
  have hpow : ozdenFactorSeries w k A B ^ h = C ((2 * (2 : ℂ)⁻¹ ^ k) ^ h * (-1 : ℂ) ^ h * A⁻¹ ^ h) *
      (X ^ (k * h) * polylogGenSeries (w * (B / A)) hz1 ^ h) := by
    rw [hfac, mul_pow, mul_pow, ← pow_mul, ← map_pow, mul_pow, mul_pow, mul_assoc]
  rw [hpow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul, two_zpow_h_one_sub]
private lemma polylogGenSeries_pow_succ {z : ℂ} (hz : z ≠ 1) {h : ℕ} (hh : 1 ≤ h) :
    polylogGenSeries z hz ^ (h + 1) = C ((h : ℂ)⁻¹) *
      (PowerSeries.derivative (polylogGenSeries z hz ^ h) +
        C (h : ℂ) * polylogGenSeries z hz ^ h) := by
  have h1 := congr_arg (PowerSeries.derivative (R := ℂ)) (mul_polylogGenSeries hz)
  rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, zero_sub, Derivation.leibniz] at h1
  simp only [PowerSeries.derivative_C, PowerSeries.derivative_exp, smul_eq_mul, mul_zero,
    add_zero] at h1; set V := polylogGenSeries z hz
  change (1 - C z * exp ℂ) * PowerSeries.derivative V + V * -(C z * exp ℂ) = 0 at h1
  have hdV : PowerSeries.derivative V = V ^ 2 - V := by
    linear_combination V * h1 - (PowerSeries.derivative V + V) * polylogGenSeries_mul hz
  have hh0 : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1 : V ^ (h - 1) * V = V ^ h := by rw [← pow_succ, Nat.sub_add_cancel hh]
  have hd : PowerSeries.derivative (V ^ h) = C (h : ℂ) * (V ^ (h + 1) - V ^ h) := by
    rw [Derivation.leibniz_pow, hdV, smul_eq_mul, nsmul_eq_mul, ← map_natCast C h, mul_sub, sq,
      ← mul_assoc, hp1, ← pow_succ]
  rw [hd, ← mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hh0, map_one, one_mul]; ring
private lemma fact_coeff_polylogGenSeries_one {z : ℂ} (hz : z ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℂ) * coeff n (polylogGenSeries z hz) = polylogZeta z (-(n : ℂ)) := by
  let g : ℂ → ℂ := fun t ↦ 1 - z * Complex.exp t; let f : ℂ → ℂ := fun t ↦ (g t)⁻¹
  have hg0 : g 0 ≠ 0 := by simpa [g] using sub_ne_zero.mpr hz.symm
  have hcf : ContDiffAt ℂ ⊤ f 0 := ContDiffAt.inv (by fun_prop) hg0
  have hcg : ContDiffAt ℂ ⊤ g 0 := by fun_prop
  let T : ℂ⟦X⟧ := mk fun m ↦ iteratedDeriv m f 0 / (m.factorial : ℂ)
  have hmulT : (1 - C z * exp ℂ) * T = 1 := by
    ext m; rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_one]
    have hev : (fun t ↦ g t * f t) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
      filter_upwards [(Continuous.continuousAt (by fun_prop : Continuous g)).eventually_ne hg0]
        with t ht using mul_inv_cancel₀ ht
    have hid := congr_arg (· / (m.factorial : ℂ)) (hev.iteratedDeriv_eq m)
    have hconst : iteratedDeriv m (fun _ : ℂ ↦ (1 : ℂ)) 0 = if m = 0 then 1 else 0 := by
      cases m with | zero => simp | succ k => rw [iteratedDeriv_succ', deriv_const']; simp
    rw [hconst, iteratedDeriv_fun_mul (hcg.of_le le_top) (hcf.of_le le_top), Finset.sum_div,
      show (if m = 0 then (1 : ℂ) else 0) / (m.factorial : ℂ) = if m = 0 then 1 else 0 by
        split_ifs with hm <;> simp [hm]] at hid
    rw [← hid]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hgi : iteratedDeriv i g 0 = (i.factorial : ℂ) * coeff i (1 - C z * exp ℂ) := by
      rw [show g = fun t ↦ (1 : ℂ) - z * Complex.exp t from rfl,
        iteratedDeriv_fun_sub contDiffAt_const (by fun_prop), iteratedDeriv_const_mul_field,
        show iteratedDeriv i Complex.exp 0 = 1 by
          rw [iteratedDeriv_eq_iterate, Complex.iter_deriv_exp, Complex.exp_zero],
        mul_one, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_exp]
      cases i with
      | zero => simp
      | succ j =>
        rw [iteratedDeriv_succ', deriv_const']; simp only [iteratedDeriv_const, ite_self, zero_sub,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, one_div, map_inv₀, map_natCast]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + 1))]
    rw [PowerSeries.coeff_mk, hgi]
    have hch : (m.choose i : ℂ) * (i.factorial : ℂ) * ((m - i).factorial : ℂ) = (m.factorial : ℂ) :=
      mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - i))]; rw [← hch]; ring
  have hTV : T = polylogGenSeries z hz := by
    rw [← one_mul T, ← polylogGenSeries_mul hz, mul_assoc, hmulT, mul_one]
  rw [← hTV, PowerSeries.coeff_mk,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  have hev_k : f =ᶠ[𝓝 (0 : ℂ)] fun t ↦ 1 + ozdenMellinKernel z (-t) := by
    filter_upwards [(Continuous.continuousAt (by fun_prop : Continuous g)).eventually_ne hg0] with
      t ht; dsimp only [f, g]; rw [ozdenMellinKernel_def, neg_neg]
    field_simp [show 1 - z * Complex.exp t ≠ 0 from ht]; ring
  have hck : ContDiffAt ℂ ⊤ (fun t ↦ ozdenMellinKernel z (-t)) 0 :=
    ContDiffAt.div (by fun_prop) (by fun_prop) (by simpa [g] using hg0)
  rw [hev_k.iteratedDeriv_eq n, iteratedDeriv_fun_add contDiffAt_const (hck.of_le le_top)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [iteratedDeriv_succ', deriv_const', iteratedDeriv_const, ite_self, zero_add,
    iteratedDeriv_comp_neg, neg_zero, smul_eq_mul, polylogZeta_eq_mellinPolylogPart hz
      (by simp; linarith : -((m + 1 + 1 : ℕ) : ℝ) < (-((m + 1 : ℕ) : ℂ)).re),
    mellinPolylogPart_neg_nat_eq_iteratedDeriv z (m + 1) (lt_add_one (m + 1))]
private lemma fact_coeff_polylogGenSeries_pow {z : ℂ} (hz : z ≠ 1) {h : ℕ} (hh : 1 ≤ h) (n : ℕ) :
    (n.factorial : ℂ) * coeff n (polylogGenSeries z hz ^ h) = (if n = 0 then 1 else 0) +
      ∑ r ∈ Finset.range h,
        (multiIndexCountPoly h).coeff r * polylogZeta z (-((n + r : ℕ) : ℂ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hh; revert n; induction d with
  | zero =>
    intro n; rcases eq_or_ne n 0 with rfl | hn0
    · have hm := congr_arg constantCoeff (mul_polylogGenSeries hz)
      simp only [map_mul, map_sub, map_one, PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_exp, mul_one] at hm
      rw [Nat.factorial_zero, Nat.cast_one, one_mul, pow_one,
        PowerSeries.coeff_zero_eq_constantCoeff, eq_inv_of_mul_eq_one_right hm, ite_eq_left rfl,
        Finset.sum_range_one, multiIndexCountPoly_one, Polynomial.coeff_one, ite_eq_left rfl,
        one_mul, zero_add, Nat.cast_zero, neg_zero, polylogZeta_zero_weight hz]
      field_simp [sub_ne_zero.mpr hz.symm]; ring
    · rw [pow_one, ite_eq_right hn0, zero_add, Finset.sum_range_one, multiIndexCountPoly_one,
        Polynomial.coeff_one, ite_eq_left rfl, one_mul, add_zero,
        fact_coeff_polylogGenSeries_one hz (Nat.pos_of_ne_zero hn0)]
  | succ d ih =>
    intro n; have hd1 : 1 ≤ d + 1 := Nat.succ_pos d
    rw [polylogGenSeries_pow_succ hz hd1, PowerSeries.coeff_C_mul, map_add,
      PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul]
    have hder : (n.factorial : ℂ) *
        (coeff (n + 1) (polylogGenSeries z hz ^ (d + 1)) * ((n : ℂ) + 1)) =
        ((n + 1).factorial : ℂ) * coeff (n + 1) (polylogGenSeries z hz ^ (d + 1)) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]; ring
    have hs := sum_coeff_multiIndexCountPoly_succ hd1 (fun r ↦ polylogZeta z (-((n + r : ℕ) : ℂ)))
    rw [Finset.sum_congr rfl fun r (_ : r ∈ Finset.range (d + 1)) ↦
      show (multiIndexCountPoly (d + 1)).coeff r * polylogZeta z (-((n + (r + 1) : ℕ) : ℂ)) =
        (multiIndexCountPoly (d + 1)).coeff r * polylogZeta z (-((n + 1 + r : ℕ) : ℂ)) by
        rw [show n + (r + 1) = n + 1 + r by omega]] at hs
    calc (n.factorial : ℂ) * (((d + 1 : ℕ) : ℂ)⁻¹ *
          (coeff (n + 1) (polylogGenSeries z hz ^ (d + 1)) * ((n : ℂ) + 1) +
            ((d + 1 : ℕ) : ℂ) * coeff n (polylogGenSeries z hz ^ (d + 1))))
        = ((d + 1 : ℕ) : ℂ)⁻¹ * ((n.factorial : ℂ) *
            (coeff (n + 1) (polylogGenSeries z hz ^ (d + 1)) * ((n : ℂ) + 1)) + ((d + 1 : ℕ) : ℂ) *
              ((n.factorial : ℂ) * coeff n (polylogGenSeries z hz ^ (d + 1)))) := by ring
      _ = _ := by
        rw [hder, ih hd1 (n + 1), ite_eq_right (Nat.succ_ne_zero n), zero_add, ih hd1 n, hs]
        linear_combination (if n = 0 then (1 : ℂ) else 0) *
          inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℂ)).mpr (Nat.succ_ne_zero d))
private lemma fact_coeff_bernoulliPowerSeries_pow {h : ℕ} (hh : 1 ≤ h) :
    ∀ {n : ℕ}, 1 ≤ n → (n.factorial : ℂ) * coeff (n + h) (bernoulliPowerSeries ℂ ^ h) =
      (-1 : ℂ) ^ h * ∑ r ∈ Finset.range h,
        (multiIndexCountPoly h).coeff r * riemannZeta (-((n + r : ℕ) : ℂ)) := by
  have hstep : ∀ {m : ℕ}, 1 ≤ m → bernoulliPowerSeries ℂ ^ (m + 1) =
      (1 - X) * bernoulliPowerSeries ℂ ^ m -
        C ((m : ℂ)⁻¹) * (X * PowerSeries.derivative (bernoulliPowerSeries ℂ ^ m)) := fun {m} hm ↦ by
    set U := bernoulliPowerSeries ℂ; have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 := bernoulliPowerSeries_mul_exp_sub_one ℂ
    have hdU := congr_arg (PowerSeries.derivative (R := ℂ)) h1
    rw [Derivation.leibniz, map_sub, PowerSeries.derivative_exp, Derivation.map_one_eq_zero,
      sub_zero, PowerSeries.derivative_X] at hdU; simp only [smul_eq_mul] at hdU
    have hsq : U ^ 2 = (1 - X) * U - X * PowerSeries.derivative U := by
      linear_combination U * hdU - (PowerSeries.derivative U + U) * h1
    have hd : PowerSeries.derivative (U ^ m) = C (m : ℂ) * U ^ (m - 1) * PowerSeries.derivative U :=
      by rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, ← map_natCast C m, mul_assoc]
    have hp1 : U ^ (m - 1) * U = U ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
    have hc : C ((m : ℂ)⁻¹) * C (m : ℂ) = 1 := by rw [← map_mul, inv_mul_cancel₀ hm0, map_one]
    linear_combination U ^ (m - 1) * hsq + (1 - X - U) * hp1 +
      C ((m : ℂ)⁻¹) * X * hd + X * U ^ (m - 1) * PowerSeries.derivative U * hc
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hh; induction d with
  | zero =>
    intro n hn; rw [pow_one, Finset.sum_range_one, multiIndexCountPoly_one,
      Polynomial.coeff_one, ite_eq_left rfl, one_mul, add_zero, pow_one, bernoulliPowerSeries,
      PowerSeries.coeff_mk, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div,
      Rat.cast_natCast, riemannZeta_neg_nat_eq_bernoulli',
      ← bernoulli_eq_bernoulli'_of_ne_one (by omega : n + 1 ≠ 1), Nat.factorial_succ]
    push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
      Nat.cast_add_one_ne_zero n]
  | succ d ih =>
    intro n hn; have hd1 : 1 ≤ d + 1 := Nat.succ_pos d; set U := bernoulliPowerSeries ℂ
    rw [show n + (d + 1 + 1) = (n + (d + 1)) + 1 by omega, hstep hd1, sub_mul, one_mul, map_sub,
      map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative]
    have halg : (n.factorial : ℂ) * (coeff (n + (d + 1) + 1) (U ^ (d + 1)) -
        coeff (n + (d + 1)) (U ^ (d + 1)) - ((d + 1 : ℕ) : ℂ)⁻¹ *
          (coeff (n + (d + 1) + 1) (U ^ (d + 1)) * (((n + (d + 1) : ℕ) : ℂ) + 1))) =
        -(((d + 1 : ℕ) : ℂ)⁻¹ * (((n + 1).factorial : ℂ) * coeff (n + 1 + (d + 1)) (U ^ (d + 1)) +
          ((d + 1 : ℕ) : ℂ) * ((n.factorial : ℂ) * coeff (n + (d + 1)) (U ^ (d + 1))))) := by
      rw [show n + (d + 1) + 1 = n + 1 + (d + 1) by omega, Nat.factorial_succ]; push_cast
      field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)]; ring
    have hs := sum_coeff_multiIndexCountPoly_succ hd1 (fun r ↦ riemannZeta (-((n + r : ℕ) : ℂ)))
    rw [Finset.sum_congr rfl fun r (_ : r ∈ Finset.range (d + 1)) ↦
      show (multiIndexCountPoly (d + 1)).coeff r * riemannZeta (-((n + (r + 1) : ℕ) : ℂ)) =
        (multiIndexCountPoly (d + 1)).coeff r * riemannZeta (-((n + 1 + r : ℕ) : ℂ)) by
        rw [show n + (r + 1) = n + 1 + r by omega]] at hs
    rw [halg, ih hd1 (Nat.succ_pos n), ih hd1 hn, pow_succ (-1 : ℂ) (d + 1), hs]; ring

/-- Negative-integer interpolation of `multiTwistedOzdenZeta` by `multiTwistedOzdenNumber` for
$1 \le h$, $1 \le n$, $A \ne 0$, and $w B \ne A \lor 1 \le k$ (Theorem 12, `main.tex:1263–1285`). -/
theorem multiTwistedOzdenZeta_neg_nat {h n : ℕ} (hh : 1 ≤ h) (hn : 1 ≤ n) (w : ℂ) (k : ℕ)
    {A : ℂ} (hA : A ≠ 0) (B : ℂ) (hcond : w * B ≠ A ∨ 1 ≤ k) :
    multiTwistedOzdenZeta h w (-(n : ℂ)) k A B = multiTwistedOzdenNumber (n + k * h) h w k A B /
      (((k * h).factorial : ℂ) * ((n + k * h).choose (k * h) : ℂ)) := by
  rw [multiTwistedOzdenNumber_def, multiTwistedOzdenPolyVal_def, multiTwistedOzdenGenSeries_zero_x,
    mul_div_right_comm, fact_div_fact_mul_choose, multiTwistedOzdenZeta_of_pos hh]
  simp_rw [show ∀ r : ℕ, -(n : ℂ) - (r : ℂ) = -((n + r : ℕ) : ℂ) from fun _ ↦ by push_cast; ring]
  by_cases hne : w * B ≠ A
  · have hz1 : w * (B / A) ≠ 1 := fun hz ↦ hne (by
      have hm := congr_arg (· * A) hz; rwa [mul_assoc, div_mul_cancel₀ _ hA, one_mul] at hm)
    have hc := fact_coeff_polylogGenSeries_pow hz1 hh n
    rw [ite_eq_right (by omega : n ≠ 0), zero_add] at hc
    rw [coeff_ozdenFactorSeries_pow_of_ne h n k hA hne hz1, ← hc]; ring
  · push Not at hne; have hk : 1 ≤ k := hcond.resolve_left (not_not.mpr hne)
    rw [show w * (B / A) = 1 by rw [← mul_div_assoc, hne, div_self hA]]; simp_rw [polylogZeta_one]
    have hpow : ozdenFactorSeries w k A B ^ h = C ((A⁻¹ * 2 * (2 : ℂ)⁻¹ ^ k) ^ h) *
        (X ^ ((k - 1) * h) * bernoulliPowerSeries ℂ ^ h) := by
      rw [ozdenFactorSeries_of_eq hne hk, ozdenReducedSeries_of_eq k hne,
        invOfUnit_bernoulliDenomSeries_eq_bernoulliPowerSeries,
        show X ^ (k - 1) * (C (A⁻¹ * 2 * (2 : ℂ)⁻¹ ^ k) * bernoulliPowerSeries ℂ) =
          C (A⁻¹ * 2 * (2 : ℂ)⁻¹ ^ k) * (X ^ (k - 1) * bernoulliPowerSeries ℂ) by ring,
        mul_pow, mul_pow, ← pow_mul, ← map_pow]
    have hidx : n + k * h = (n + h) + (k - 1) * h := by
      rw [Nat.sub_mul, one_mul]; have := Nat.mul_le_mul_right h hk; omega
    rw [hpow, PowerSeries.coeff_C_mul, hidx, PowerSeries.coeff_X_pow_mul, two_zpow_h_one_sub,
      show (n.factorial : ℂ) * ((A⁻¹ * 2 * (2 : ℂ)⁻¹ ^ k) ^ h *
        coeff (n + h) (bernoulliPowerSeries ℂ ^ h)) = (A⁻¹ * 2 * (2 : ℂ)⁻¹ ^ k) ^ h *
          ((n.factorial : ℂ) * coeff (n + h) (bernoulliPowerSeries ℂ ^ h)) by ring,
      fact_coeff_bernoulliPowerSeries_pow hh hn]; ring

/-- Real-power negative-integer interpolation for $1 \le h, n, k$ and $0 < a$
(Theorem 12, `main.tex:1263–1285`). -/
theorem multiTwistedOzdenZetaRealPow_neg_nat {h n k : ℕ} (hh : 1 ≤ h) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (w : ℂ) {a : ℝ} (ha : 0 < a) (b : ℝ) (β : ℂ) :
    multiTwistedOzdenZetaRealPow h w (-(n : ℂ)) k a b β =
      multiTwistedOzdenNumber (n + k * h) h w k ((a ^ b : ℝ) : ℂ) (β ^ (b : ℂ)) /
        (((k * h).factorial : ℂ) * ((n + k * h).choose (k * h) : ℂ)) :=
  multiTwistedOzdenZeta_neg_nat hh hn w k
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ha b).ne') (β ^ (b : ℂ)) (Or.inr hk)
/-- Real-power interpolation for $1 \le h, n$, $0 < a$, and $w \beta^b \ne a^b \lor 1 \le k$. -/
theorem multiTwistedOzdenZetaRealPow_neg_nat_of_cond {h n : ℕ} (hh : 1 ≤ h) (hn : 1 ≤ n) (w : ℂ)
    (k : ℕ) {a : ℝ} (ha : 0 < a) (b : ℝ) (β : ℂ)
    (hcond : w * β ^ (b : ℂ) ≠ ((a ^ b : ℝ) : ℂ) ∨ 1 ≤ k) :
    multiTwistedOzdenZetaRealPow h w (-(n : ℂ)) k a b β =
      multiTwistedOzdenNumber (n + k * h) h w k ((a ^ b : ℝ) : ℂ) (β ^ (b : ℂ)) /
        (((k * h).factorial : ℂ) * ((n + k * h).choose (k * h) : ℂ)) :=
  multiTwistedOzdenZeta_neg_nat hh hn w k
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ha b).ne') (β ^ (b : ℂ)) hcond
/-- Torsion-root interpolation for prime $p$, `IsPPowerRoot p w`, $1 \le h, n, k$, and $0 < a$. -/
theorem multiTwistedOzdenZetaRealPow_neg_nat_torsion {p : ℕ} [Fact p.Prime] {w : ℂ}
    (hw : IsPPowerRoot p w) {h n k : ℕ} (hh : 1 ≤ h) (hn : 1 ≤ n) (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a)
    (b : ℝ) (β : ℂ) : ‖w‖ = 1 ∧ multiTwistedOzdenZetaRealPow h w (-(n : ℂ)) k a b β =
      multiTwistedOzdenNumber (n + k * h) h w k ((a ^ b : ℝ) : ℂ) (β ^ (b : ℂ)) /
        (((k * h).factorial : ℂ) * ((n + k * h).choose (k * h) : ℂ)) :=
  ⟨hw.norm_eq_one, multiTwistedOzdenZetaRealPow_neg_nat hh hn hk w ha b β⟩

/-- Power-sum of `multiTwistedOzdenNumber` ($1 \le h, n$, $A \ne 0$, $\lVert w(B/A)\rVert < 1$). -/
theorem multiTwistedOzdenNumber_eq_tsum_of_norm_lt_one {h n : ℕ} (hh : 1 ≤ h) (hn : 1 ≤ n)
    {w : ℂ} (k : ℕ) {A : ℂ} (hA : A ≠ 0) {B : ℂ} (hz : ‖w * (B / A)‖ < 1) :
    multiTwistedOzdenNumber (n + k * h) h w k A B /
      (((k * h).factorial : ℂ) * ((n + k * h).choose (k * h) : ℂ)) =
        (2 : ℂ) ^ ((h : ℤ) * (1 - (k : ℤ))) * (-1 : ℂ) ^ h * A⁻¹ ^ h *
          ∑' f : {f : Fin h → ℕ // ∑ i, f i ≠ 0},
            w ^ (∑ i, f.1 i) * (B / A) ^ (∑ i, f.1 i) * ((∑ i, f.1 i : ℕ) : ℂ) ^ n := by
  have hne : w * B ≠ A := fun heq ↦ lt_irrefl (1 : ℝ)
    (by rwa [← mul_div_assoc, heq, div_self hA, norm_one] at hz)
  rw [← multiTwistedOzdenZeta_neg_nat hh hn w k hA B (Or.inl hne),
    multiTwistedOzdenZeta_eq_tsum_of_norm_lt_one hh (-(n : ℂ)) k hz]
  exact congr_arg _ (tsum_congr fun f ↦ by rw [div_eq_mul_inv, cpow_neg, inv_inv, cpow_natCast])
/-- Companion $n = 0$ identity ($1 \le h$, $A \ne 0$, $\lVert w (B / A) \rVert < 1$) with $+ 1$. -/
theorem multiTwistedOzdenNumber_zero_shift_eq_tsum_of_norm_lt_one {h : ℕ} (hh : 1 ≤ h) {w : ℂ}
    (k : ℕ) {A : ℂ} (hA : A ≠ 0) {B : ℂ} (hz : ‖w * (B / A)‖ < 1) :
    multiTwistedOzdenNumber (k * h) h w k A B /
      (((k * h).factorial : ℂ) * ((k * h).choose (k * h) : ℂ)) =
        (2 : ℂ) ^ ((h : ℤ) * (1 - (k : ℤ))) * (-1 : ℂ) ^ h * A⁻¹ ^ h * (1 +
          ∑' f : {f : Fin h → ℕ // ∑ i, f i ≠ 0}, w ^ (∑ i, f.1 i) * (B / A) ^ (∑ i, f.1 i)) := by
  have hne : w * B ≠ A := fun heq ↦ lt_irrefl (1 : ℝ)
    (by rwa [← mul_div_assoc, heq, div_self hA, norm_one] at hz)
  have hz1 : w * (B / A) ≠ 1 := fun h1 ↦ by simp [h1] at hz
  rw [multiTwistedOzdenNumber_def, multiTwistedOzdenPolyVal_def, multiTwistedOzdenGenSeries_zero_x,
    Nat.choose_self, Nat.cast_one, mul_one,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k * h)))]
  have hc0 := fact_coeff_polylogGenSeries_pow hz1 hh 0
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul, ↓reduceIte, zero_add] at hc0
  have h0 := multiTwistedOzdenZeta_eq_tsum_of_norm_lt_one hh (0 : ℂ) k hz
  rw [multiTwistedOzdenZeta_of_pos hh] at h0; simp only [zero_sub, cpow_zero, div_one] at h0
  rw [← zero_add (k * h), coeff_ozdenFactorSeries_pow_of_ne h 0 k hA hne hz1, hc0, mul_add,
    mul_one, h0]; ring

/-- Classical Euler specialization ($h = 1, w = 1, k = 0, A = 1, B = -1$) via `dirichletEta`. -/
theorem multiTwistedOzdenZeta_euler (s : ℂ) :
    multiTwistedOzdenZeta 1 1 s 0 1 (-1) = 2 * dirichletEta s := by
  rw [multiTwistedOzdenZeta_one_h, show (1 : ℂ) * (-1 / 1) = -1 by norm_num,
    polylogZeta_neg_one_eq_neg_dirichletEta]; norm_num
/-- Negative-integer Euler bridge for $1 \le n$ via `Polynomial.euler`. -/
theorem multiTwistedOzdenZeta_euler_neg_nat {n : ℕ} (hn : 1 ≤ n) :
    2 * dirichletEta (-(n : ℂ)) = -Polynomial.aeval (0 : ℂ) (Polynomial.euler n) := by
  rw [← multiTwistedOzdenZeta_euler, multiTwistedOzdenZeta_neg_nat le_rfl hn 1 0 one_ne_zero (-1)
    (Or.inl (by norm_num)), multiTwistedOzdenNumber_one_h_one_w, ozdenNumber_euler]; simp
/-- Classical Genocchi specialization ($h = 1, w = 1, k = 1, A = 1, B = -1$) via `dirichletEta`. -/
theorem multiTwistedOzdenZeta_genocchi (s : ℂ) :
    multiTwistedOzdenZeta 1 1 s 1 1 (-1) = dirichletEta s := by
  rw [multiTwistedOzdenZeta_one_h, show (1 : ℂ) * (-1 / 1) = -1 by norm_num,
    polylogZeta_neg_one_eq_neg_dirichletEta]; norm_num
/-- Negative-integer Genocchi bridge for $1 \le n$ via `genocchiNumber`. -/
theorem multiTwistedOzdenZeta_genocchi_neg_nat {n : ℕ} (hn : 1 ≤ n) :
    dirichletEta (-(n : ℂ)) = -(genocchiNumber (n + 1) : ℂ) / (2 * ((n : ℂ) + 1)) := by
  rw [← multiTwistedOzdenZeta_genocchi, multiTwistedOzdenZeta_neg_nat le_rfl hn 1 1 one_ne_zero (-1)
    (Or.inr le_rfl), multiTwistedOzdenNumber_one_h_one_w, ozdenNumber_genocchi]
  simp only [mul_one, Nat.factorial_one, Nat.cast_one, one_mul, Nat.choose_one_right,
    Nat.cast_add, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast]
  field_simp [Nat.cast_add_one_ne_zero n]
/-- Classical Bernoulli specialization ($h = 1, w = 1, k = 1, A = 1, B = 1$) via `riemannZeta`. -/
theorem multiTwistedOzdenZeta_bernoulli (s : ℂ) :
    multiTwistedOzdenZeta 1 1 s 1 1 1 = -riemannZeta s := by rw [multiTwistedOzdenZeta_one_h]; simp
/-- Negative-integer Bernoulli bridge for $1 \le n$ via the $w B = A$ case of interpolation. -/
theorem multiTwistedOzdenZeta_bernoulli_neg_nat {n : ℕ} (hn : 1 ≤ n) :
    riemannZeta (-(n : ℂ)) = -(bernoulli (n + 1) : ℂ) / ((n : ℂ) + 1) := by
  have h := multiTwistedOzdenZeta_neg_nat le_rfl hn 1 1 one_ne_zero 1 (Or.inr le_rfl)
  rw [multiTwistedOzdenZeta_bernoulli, multiTwistedOzdenNumber_one_h_one_w, ozdenNumber_bernoulli]
    at h; simp only [mul_one, Nat.factorial_one, Nat.cast_one, one_mul, Nat.choose_one_right,
    Nat.cast_add, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast] at h; linear_combination -h

private lemma rpow_one_ofReal (x : ℝ) : ((x ^ (1 : ℝ) : ℝ) : ℂ) = x := by rw [Real.rpow_one]
private lemma cpow_ofReal_one (z : ℂ) : z ^ ((1 : ℝ) : ℂ) = z := by rw [ofReal_one, cpow_one]

/-- Counterexample to omitting $a^{-h b}$ at $(p, h, k, n, w, a, b, \beta) = (3, 1, 1, 1, 1, 2, 1,
1)$: `multiTwistedOzdenZetaRealPow` and Ozden number equal $-1$, vs $-2$ without $a^{-h b}$. -/
theorem multiTwistedOzdenZeta_missing_a_pow_counterexample :
    let A : ℂ := (((2 : ℝ) ^ (1 : ℝ) : ℝ) : ℂ); let B : ℂ := (1 : ℂ) ^ ((1 : ℝ) : ℂ)
    IsPPowerRoot 3 (1 : ℂ) ∧ 0 < (2 : ℝ) ∧ 0 < (1 : ℝ) ∧ ‖(1 : ℂ) * (B / A)‖ < 1 ∧
      multiTwistedOzdenNumber (1 + 1 * 1) 1 1 1 A B /
        (((1 * 1).factorial : ℂ) * ((1 + 1 * 1).choose (1 * 1) : ℂ)) = -1 ∧
      multiTwistedOzdenZetaRealPow 1 1 (-1 : ℂ) 1 2 1 1 = -1 ∧
      HasSum (fun f : {f : Fin 1 → ℕ // ∑ i, f i ≠ 0} ↦ (2 : ℂ) ^ ((1 : ℤ) * (1 - (1 : ℤ))) *
        (-1 : ℂ) ^ 1 * ((1 : ℂ) ^ (∑ i, f.1 i) * (B / A) ^ (∑ i, f.1 i) /
          ((∑ i, f.1 i : ℕ) : ℂ) ^ (-1 : ℂ))) (-2 : ℂ) ∧ (-2 : ℂ) ≠ -1 := by
  dsimp only; have hnorm : ‖(1 : ℂ) * ((1 : ℂ) ^ ((1 : ℝ) : ℂ) / (((2 : ℝ) ^ (1 : ℝ) : ℝ) : ℂ))‖ <
      1 := by rw [rpow_one_ofReal, cpow_ofReal_one]; norm_num
  have hzeta : multiTwistedOzdenZetaRealPow 1 1 (-1 : ℂ) 1 2 1 1 = -1 := by
    rw [multiTwistedOzdenZetaRealPow_def, rpow_one_ofReal, cpow_ofReal_one, ofReal_ofNat,
      multiTwistedOzdenZeta_one_h, show (1 : ℂ) * (1 / 2) = 1 / 2 by norm_num,
      polylogZeta_neg_one (by norm_num)]; norm_num
  have hs := (hasSum_multiTwistedOzdenZeta_of_norm_lt_one (h := 1) le_rfl (-1 : ℂ) 1 hnorm).mul_left
    (2 : ℂ)
  rw [← multiTwistedOzdenZetaRealPow_def, hzeta, show (2 : ℂ) * (-1) = -2 by norm_num] at hs
  exact ⟨IsPPowerRoot.one 3, two_pos, one_pos, hnorm, by simpa only [Nat.cast_one, hzeta] using
    (multiTwistedOzdenZetaRealPow_neg_nat (h := 1) (n := 1) (k := 1) le_rfl le_rfl le_rfl 1
      two_pos 1 1).symm, hzeta, hs.congr_fun fun f ↦ by
      rw [rpow_one_ofReal, cpow_ofReal_one, ofReal_ofNat]; ring, by norm_num⟩
/-- For $1 \le h$, $A \ne 0$, $s \in \mathbb{C}$, and $\lVert w (B / A) \rVert > 1$, the raw
multi-index Dirichlet series fails to be summable. -/
theorem not_summable_multiTwistedOzdenZeta_series_of_one_lt_norm {h : ℕ} (hh : 1 ≤ h) {w : ℂ}
    (s : ℂ) (k : ℕ) {A : ℂ} (hA : A ≠ 0) {B : ℂ} (hz : 1 < ‖w * (B / A)‖) :
    ¬ Summable (fun f : {f : Fin h → ℕ // ∑ i, f i ≠ 0} ↦ (2 : ℂ) ^ ((h : ℤ) * (1 - (k : ℤ))) *
      (-1 : ℂ) ^ h * A⁻¹ ^ h * (w ^ (∑ i, f.1 i) * (B / A) ^ (∑ i, f.1 i) /
        ((∑ i, f.1 i : ℕ) : ℂ) ^ s)) := by
  intro hsum; set z : ℂ := w * (B / A); have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  have hinv : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  let i₀ : Fin h := ⟨0, hh⟩
  let ι : ℕ → {f : Fin h → ℕ // ∑ i, f i ≠ 0} := fun m ↦ ⟨Pi.single i₀ (m + 1), by simp [i₀]⟩
  have hι : Function.Injective ι := fun _ _ hm ↦ by
    simpa [ι] using congr_arg (fun x : {f : Fin h → ℕ // ∑ i, f i ≠ 0} ↦ x.1 i₀) hm
  have hprod := (hsum.comp_injective hι).tendsto_atTop_zero.mul
    (Summable.of_norm (summable_norm_polylog_shift hinv (-s))).tendsto_atTop_zero
  rw [mul_zero] at hprod; set c₀ : ℂ := (2 : ℂ) ^ ((h : ℤ) * (1 - (k : ℤ))) * (-1 : ℂ) ^ h * A⁻¹ ^ h
  have hc₀ : c₀ ≠ 0 := mul_ne_zero (mul_ne_zero (zpow_ne_zero _ two_ne_zero)
    (pow_ne_zero _ (by norm_num))) (pow_ne_zero _ (inv_ne_zero hA))
  refine hc₀ (tendsto_nhds_unique tendsto_const_nhds (hprod.congr fun m ↦ ?_))
  have hsm : ∑ i : Fin h, (Pi.single i₀ (m + 1) : Fin h → ℕ) i = m + 1 := by simp
  dsimp only [Function.comp_apply, ι]; rw [hsm, ← mul_pow, div_eq_mul_inv, ← cpow_neg]
  calc c₀ * (z ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-s)) *
        (z⁻¹ ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-(-s)))
      = c₀ * (z ^ (m + 1) * z⁻¹ ^ (m + 1)) *
          (((m + 1 : ℕ) : ℂ) ^ (-s) * ((m + 1 : ℕ) : ℂ) ^ s) := by rw [neg_neg]; ring
    _ = c₀ := by rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow, ← cpow_add _ _
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), neg_add_cancel, cpow_zero, mul_one, mul_one]
/-- Outside-the-disk witness at $(p, h, k, w, a, b, \beta) = (3, 1, 1, 1, 1, 1, 2)$: raw series
diverges for all $s \in \mathbb{C}$, while `multiTwistedOzdenZetaRealPow` and number equal $-2$. -/
theorem multiTwistedOzdenZeta_outside_disk_counterexample :
    let A : ℂ := (((1 : ℝ) ^ (1 : ℝ) : ℝ) : ℂ); let B : ℂ := (2 : ℂ) ^ ((1 : ℝ) : ℂ)
    IsPPowerRoot 3 (1 : ℂ) ∧ 0 < (1 : ℝ) ∧
      (∀ s : ℂ, ¬ Summable (fun f : {f : Fin 1 → ℕ // ∑ i, f i ≠ 0} ↦
        (2 : ℂ) ^ ((1 : ℤ) * (1 - (1 : ℤ))) * (-1 : ℂ) ^ 1 * A⁻¹ ^ 1 *
          ((1 : ℂ) ^ (∑ i, f.1 i) * (B / A) ^ (∑ i, f.1 i) / ((∑ i, f.1 i : ℕ) : ℂ) ^ s))) ∧
      multiTwistedOzdenZetaRealPow 1 1 (-1 : ℂ) 1 1 1 2 = -2 ∧
      multiTwistedOzdenNumber (1 + 1 * 1) 1 1 1 A B /
        (((1 * 1).factorial : ℂ) * ((1 + 1 * 1).choose (1 * 1) : ℂ)) = -2 := by
  dsimp only; have hzeta : multiTwistedOzdenZetaRealPow 1 1 (-1 : ℂ) 1 1 1 2 = -2 := by
    rw [multiTwistedOzdenZetaRealPow_def, rpow_one_ofReal, cpow_ofReal_one, ofReal_one,
      multiTwistedOzdenZeta_one_h, show (1 : ℂ) * (2 / 1) = 2 by norm_num,
      polylogZeta_neg_one (by norm_num)]; norm_num
  exact ⟨IsPPowerRoot.one 3, one_pos, fun s ↦
    not_summable_multiTwistedOzdenZeta_series_of_one_lt_norm le_rfl s 1
      (by rw [rpow_one_ofReal, ofReal_one]; exact one_ne_zero)
      (by rw [rpow_one_ofReal, cpow_ofReal_one, ofReal_one]; norm_num), hzeta,
    by simpa only [Nat.cast_one, hzeta] using (multiTwistedOzdenZetaRealPow_neg_nat
      (h := 1) (n := 1) (k := 1) le_rfl le_rfl le_rfl 1 one_pos 1 2).symm⟩
/-- Boundary sharpness counterexample at $n = 0$ with $(p, h, k, n, w, a, b, \beta) =
(3, 1, 1, 0, 1, 1, 1, 1 / 2)$: `multiTwistedOzdenZetaRealPow` is $-1$ vs Ozden number $-2$. -/
theorem multiTwistedOzdenZeta_zero_nat_ne_number :
    let A : ℂ := (((1 : ℝ) ^ (1 : ℝ) : ℝ) : ℂ); let B : ℂ := (1 / 2 : ℂ) ^ ((1 : ℝ) : ℂ)
    IsPPowerRoot 3 (1 : ℂ) ∧ 0 < (1 : ℝ) ∧ ‖(1 : ℂ) * (B / A)‖ < 1 ∧
      multiTwistedOzdenZetaRealPow 1 1 0 1 1 1 (1 / 2) = -1 ∧
      multiTwistedOzdenNumber (0 + 1 * 1) 1 1 1 A B /
        (((1 * 1).factorial : ℂ) * ((0 + 1 * 1).choose (1 * 1) : ℂ)) = -2 ∧
      multiTwistedOzdenZetaRealPow 1 1 0 1 1 1 (1 / 2) ≠ multiTwistedOzdenNumber (0 + 1 * 1) 1 1 1
        A B / (((1 * 1).factorial : ℂ) * ((0 + 1 * 1).choose (1 * 1) : ℂ)) := by
  dsimp only; have hzeta : multiTwistedOzdenZetaRealPow 1 1 0 1 1 1 (1 / 2) = -1 := by
    rw [multiTwistedOzdenZetaRealPow_def, rpow_one_ofReal, cpow_ofReal_one, ofReal_one,
      multiTwistedOzdenZeta_one_h, show (1 : ℂ) * (1 / 2 / 1) = 1 / 2 by norm_num,
      polylogZeta_zero_weight (by norm_num)]; norm_num
  have hnum : multiTwistedOzdenNumber (0 + 1 * 1) 1 1 1 (((1 : ℝ) ^ (1 : ℝ) : ℝ) : ℂ)
      ((1 / 2 : ℂ) ^ ((1 : ℝ) : ℂ)) /
      (((1 * 1).factorial : ℂ) * ((0 + 1 * 1).choose (1 * 1) : ℂ)) = -2 := by
    rw [rpow_one_ofReal, cpow_ofReal_one, ofReal_one, zero_add, mul_one,
      multiTwistedOzdenNumber_def, multiTwistedOzdenPolyVal_mul_self 1 0 1 (by norm_num)]; norm_num
  exact ⟨IsPPowerRoot.one 3, one_pos, by rw [rpow_one_ofReal, cpow_ofReal_one]; norm_num,
    hzeta, hnum, by rw [hzeta, hnum]; norm_num⟩

/-- Joint intended-domain non-vacuity witness at $w = e^{2\pi i / 3} \in T_3(\mathbb{C}) \setminus
\{1\}$ with $h = 2, k = 1, n = 1, a = 2, b = 1, \beta = 1$: the multi-index `HasSum` and
negative-integer interpolation hold simultaneously and evaluate to $2 w / (2 - w)^3 \ne 0$. -/
theorem exists_multiTwistedOzdenZeta_torsion_witness :
    let w : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3); let val : ℂ := 2 * w / (2 - w) ^ 3
    let A : ℂ := (((2 : ℝ) ^ (1 : ℝ) : ℝ) : ℂ); let B : ℂ := (1 : ℂ) ^ ((1 : ℝ) : ℂ)
    IsPPowerRoot 3 w ∧ w ≠ 1 ∧ ‖w * (B / A)‖ < 1 ∧ val ≠ 0 ∧
      HasSum (fun f : {f : Fin 2 → ℕ // ∑ i, f i ≠ 0} ↦ (2 : ℂ) ^ ((2 : ℤ) * (1 - (1 : ℤ))) *
        (-1 : ℂ) ^ 2 * A⁻¹ ^ 2 * (w ^ (∑ i, f.1 i) * (B / A) ^ (∑ i, f.1 i) /
          ((∑ i, f.1 i : ℕ) : ℂ) ^ (-1 : ℂ))) val ∧
      multiTwistedOzdenZetaRealPow 2 w (-1 : ℂ) 1 2 1 1 = val ∧
      multiTwistedOzdenNumber (1 + 1 * 2) 2 w 1 A B /
        (((1 * 2).factorial : ℂ) * ((1 + 1 * 2).choose (1 * 2) : ℂ)) = val := by
  dsimp only; set w : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hw_root : IsPPowerRoot 3 w := ⟨1, by
    dsimp only [w]; rw [pow_one, ← Complex.exp_nat_mul]; push_cast
    rw [show (3 : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I]⟩
  have hw_ne : w ≠ 1 := fun h0 ↦ by
    have him := congr_arg Complex.im h0; dsimp only [w] at him
    rw [show (2 * (Real.pi : ℂ) * Complex.I / 3) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne' him
  have hw_norm : ‖w‖ = 1 := by have : Fact (Nat.Prime 3) := ⟨by decide⟩; exact hw_root.norm_eq_one
  have hnorm : ‖w * ((1 : ℂ) ^ ((1 : ℝ) : ℂ) / (((2 : ℝ) ^ (1 : ℝ) : ℝ) : ℂ))‖ < 1 := by
    rw [rpow_one_ofReal, cpow_ofReal_one, ofReal_ofNat, norm_mul, hw_norm]; norm_num
  have h2w_ne : 2 - w ≠ 0 := fun h0 ↦ by
    rw [show w = 2 by linear_combination -h0] at hw_norm; norm_num at hw_norm
  have hnum_val : multiTwistedOzdenNumber (1 + 1 * 2) 2 w 1
      (((2 : ℝ) ^ (1 : ℝ) : ℝ) : ℂ) ((1 : ℂ) ^ ((1 : ℝ) : ℂ)) /
      (((1 * 2).factorial : ℂ) * ((1 + 1 * 2).choose (1 * 2) : ℂ)) = 2 * w / (2 - w) ^ 3 := by
    rw [rpow_one_ofReal, cpow_ofReal_one, ofReal_ofNat]; set z : ℂ := w * (1 / 2)
    have hne_w : w * 1 ≠ (2 : ℂ) := fun h0 ↦ h2w_ne (by linear_combination -h0)
    have hz1 : z ≠ 1 := fun hz ↦ hne_w (by dsimp only [z] at hz; linear_combination 2 * hz)
    have hc0 : coeff 0 (polylogGenSeries z hz1) = 1 + z / (1 - z) := by
      simpa [polylogZeta_zero_weight hz1] using fact_coeff_polylogGenSeries_pow hz1 le_rfl 0
    have hc1 : coeff 1 (polylogGenSeries z hz1) = z / (1 - z) ^ 2 := by
      simpa [polylogZeta_neg_one hz1] using fact_coeff_polylogGenSeries_pow hz1 le_rfl 1
    have hcsq : coeff 1 (polylogGenSeries z hz1 ^ 2) = 2 * z / (1 - z) ^ 3 := by
      rw [sq, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.sub_zero, Nat.sub_self, hc0, hc1]; field_simp [sub_ne_zero.mpr hz1.symm]; ring
    rw [multiTwistedOzdenNumber_def, multiTwistedOzdenPolyVal_def,
      multiTwistedOzdenGenSeries_zero_x, mul_div_right_comm, fact_div_fact_mul_choose 1 (1 * 2),
      Nat.factorial_one, Nat.cast_one, one_mul,
      coeff_ozdenFactorSeries_pow_of_ne 2 1 1 two_ne_zero hne_w hz1, hcsq]
    norm_num [z]; field_simp [h2w_ne]; ring
  have hzeta_val : multiTwistedOzdenZetaRealPow 2 w (-1 : ℂ) 1 2 1 1 = 2 * w / (2 - w) ^ 3 := by
    simpa only [Nat.cast_one, hnum_val] using multiTwistedOzdenZetaRealPow_neg_nat
      (h := 2) (n := 1) (k := 1) (by decide) le_rfl le_rfl w two_pos 1 1
  exact ⟨hw_root, hw_ne, hnorm, div_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _))
    (pow_ne_zero 3 h2w_ne), by rw [← hzeta_val, multiTwistedOzdenZetaRealPow_def]; exact
      hasSum_multiTwistedOzdenZeta_of_norm_lt_one (by decide) (-1 : ℂ) 1 hnorm, hzeta_val, hnum_val⟩

end Papers.arxiv_1201_1315
