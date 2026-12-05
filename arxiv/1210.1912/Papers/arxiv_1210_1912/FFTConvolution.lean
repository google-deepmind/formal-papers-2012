module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. C. Yen, R. E. Taam, Ken H. C. Yeh, K. C.
   Chang (compiled TeX: K. C. Jea), "Self-gravitational force calculation of infinitesimally thin
   gaseous disks", arXiv:1210.1912 (v1), https://arxiv.org/abs/1210.1912, DOI:
   https://doi.org/10.1016/j.jcp.2012.08.003. Original paper copyright (c) 2012 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode, Sections 5-6).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import Mathlib.Analysis.Fourier.ZMod

/-!
# Centered DFT, Zero-Padded Linear-to-Circular Convolution, and FFT Operation Counts

Formalization of the centered 1D discrete Fourier transform, 1D and 2D zero-padded
linear-to-circular convolution theorems, Appendix B zeroing counterexample, and exact radix-2 FFT
operation-count bounds from C. C. Yen, R. E. Taam, K. H. C. Yeh, and K. C. Jea,
"Self-gravitational force calculation of infinitesimally thin gaseous disks" (`arXiv:1210.1912v1`).

## Main declarations

* Centered 1D DFT & `ZMod (2 * N)` bridge: `centeredRep`, `centeredRep_mem_Ico`,
  `intCast_centeredRep`, `centeredRep_intCast`, `centeredDFT`, `centeredInvDFT`,
  `centeredDFT_eq_zmod_dft`, `centeredInvDFT_eq_zmod_invDFT`, `centeredInvDFT_centeredDFT`,
  `centeredDFT_centeredInvDFT` (with `_def` and `@[simp, grind =]` `_apply` APIs).
* 1D zero-padded convolution & Appendix B witnesses: `linearConv1D`, `zeroPad1D`,
  `periodicExtend1D`, `periodicExtend1D_periodic`, `periodicExtend1D_eq_of_mem`,
  `periodicExtend1D_neg_self`, `circConv1D`, `centeredDFT_circConv1D`,
  `circConv1D_zeroPad_eq_linearConv1D`, `centeredInvDFT_mul_centeredDFT_eq_linearConv1D`,
  `appendixB_linearConv1D_zero_ne_zero`, `appendixB_zeroNeg_dft_ne_product`.
* 2D zero-padded convolution via `Matrix.circConv2D` and `Matrix.unitaryDFT2D`: `linearConv2D`,
  `zeroPad2D`, `periodicKernel2D`, `circConv2D_zeroPad_eq_linearConv2D`,
  `unitaryDFT2D_recover_linearConv2D`, `sum_Icc_zeroPad_eq_sum_Icc`,
  `sum_Icc_zeroPad_eq_linearConv2D`.
* Exact FFT complexity bounds: `directConv2DOps`, `radix2FFT1DOps`, `radix2FFT1DOps_eq`,
  `fft2DOps`, `fft2DOps_eq`, `fftConv2DOps`, `fftConv2DOps_le_nlogn`, `fftConv2DOps_le_nlogn_sq`,
  `fftConv2DOps_lt_directConv2DOps`, `fftConv2DOpsWithKernel`,
  `fftConv2DOpsWithKernel_le_nlogn`, `fftConv2DOpsWithKernel_lt_directConv2DOps`.

## Source correspondence

* `manuscriptR2T2.tex`:
  - Appendix B (lines 1525–1532): `centeredDFT`, `centeredInvDFT`, `centeredDFT_eq_zmod_dft`,
    `centeredInvDFT_eq_zmod_invDFT`, `centeredInvDFT_centeredDFT`, `centeredDFT_centeredInvDFT`.
  - Appendix B (lines 1533–1550): `linearConv1D`, `zeroPad1D`, `periodicExtend1D`, `circConv1D`,
    `centeredDFT_circConv1D`, `circConv1D_zeroPad_eq_linearConv1D`,
    `centeredInvDFT_mul_centeredDFT_eq_linearConv1D`, `appendixB_linearConv1D_zero_ne_zero`,
    `appendixB_zeroNeg_dft_ne_product`.
  - Section 6 (lines 1345–1353, `\label{Fx0ji}`, `\label{K0iijj}`): `linearConv2D`, `zeroPad2D`,
    `periodicKernel2D`, `circConv2D_zeroPad_eq_linearConv2D`, `unitaryDFT2D_recover_linearConv2D`,
    `sum_Icc_zeroPad_eq_sum_Icc`, `sum_Icc_zeroPad_eq_linearConv2D`.
  - Abstract (lines 78–80), Section 2 (lines 231–238), Section 3 (lines 419–426):
    `directConv2DOps`, `radix2FFT1DOps`, `radix2FFT1DOps_eq`, `fft2DOps`, `fftConv2DOps`,
    `fftConv2DOps_le_nlogn`, `fftConv2DOps_le_nlogn_sq`, `fftConv2DOps_lt_directConv2DOps`,
    `fftConv2DOpsWithKernel`, `fftConv2DOpsWithKernel_le_nlogn`,
    `fftConv2DOpsWithKernel_lt_directConv2DOps`.

## Formalization notes

* Appendix B (line 1538) writes $w_k = 0$ for $k = -N, \ldots, 0$ before stating
  $\hat{w}_m = \hat{u}_m \hat{v}_m$. First, $k = 0$ lies in the target range $0 \le k < N$ where
  $w_0$ need not vanish (`appendixB_linearConv1D_zero_ne_zero`, giving $w_0 = 2$). Second, even
  zeroing only $k < 0$ breaks $\hat{w}_m = \hat{u}_m \hat{v}_m$ (`appendixB_zeroNeg_dft_ne_product`,
  giving $4 \neq 6$ at $m = 0$). The valid identity holds for the full circular convolution
  `circConv1D N (zeroPad1D N u) (periodicExtend1D N v)`, whose non-negative entries recover
  `linearConv1D N u v`.
* Abstract (line 79), Section 2 (line 236), and Section 3 (line 425) state $O(N^2 (\log_2 N)^2)$
  complexity; separable 2D radix-2 FFT yields the sharper bound $O(N^2 \log_2 N)$
  (`fftConv2DOps_le_nlogn`), which implies $O(N^2 (\log_2 N)^2)$ (`fftConv2DOps_le_nlogn_sq`).
-/

public section

open scoped BigOperators Matrix ZMod

namespace Papers.arxiv_1210_1912

/-! ### Centered 1D Discrete Fourier Transform and `ZMod (2 * N)` Bridge -/

section CenteredDFT1D

/-- Canonical centered integer representative in `[-N, N - 1]` for a residue class in
`ZMod (2 * N)`. -/
def centeredRep (N : ℕ) (x : ZMod (2 * N)) : ℤ :=
  if x.val < N then (x.val : ℤ) else (x.val : ℤ) - 2 * N

theorem centeredRep_def (N : ℕ) :
    centeredRep N = fun x ↦ if x.val < N then (x.val : ℤ) else (x.val : ℤ) - 2 * N := by rfl
@[simp, grind =] theorem centeredRep_apply (N : ℕ) (x : ZMod (2 * N)) :
    centeredRep N x = if x.val < N then (x.val : ℤ) else (x.val : ℤ) - 2 * N := by rfl

/-- For `N ≠ 0`, `centeredRep N x` lies in `Finset.Ico (-(N : ℤ)) N`. -/
theorem centeredRep_mem_Ico {N : ℕ} [NeZero N] (x : ZMod (2 * N)) :
    centeredRep N x ∈ Finset.Ico (-(N : ℤ)) N := by
  have hlt : x.val < 2 * N := x.val_lt
  have hpos : 0 < N := NeZero.pos N
  rw [centeredRep_apply, Finset.mem_Ico]
  split_ifs with h <;> omega

private lemma intCast_two_mul_zmod (N : ℕ) : ((2 * (N : ℤ) : ℤ) : ZMod (2 * N)) = 0 := by
  exact_mod_cast ZMod.natCast_self (2 * N)

/-- Reducing `centeredRep N x` modulo `2 * N` recovers `x`. -/
theorem intCast_centeredRep {N : ℕ} [NeZero N] (x : ZMod (2 * N)) :
    (centeredRep N x : ZMod (2 * N)) = x := by
  rw [centeredRep_apply]
  split_ifs with h
  · simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, intCast_two_mul_zmod, sub_zero]

/-- For every integer `n ∈ [-N, N - 1]`, taking the centered representative of `(n : ZMod (2 * N))`
recovers `n`. -/
theorem centeredRep_intCast {N : ℕ} {n : ℤ} (hn : n ∈ Finset.Ico (-(N : ℤ)) N) :
    centeredRep N (n : ZMod (2 * N)) = n := by
  rw [Finset.mem_Ico] at hn
  rw [centeredRep_apply]
  by_cases h0 : 0 ≤ n
  · set m : ℕ := n.toNat
    have hm_eq : (m : ℤ) = n := Int.toNat_of_nonneg h0
    have hm_lt : m < N := by omega
    have hval : ((n : ZMod (2 * N))).val = m := by
      rw [← hm_eq, Int.cast_natCast, ZMod.val_natCast_of_lt (by omega : m < 2 * N)]
    rw [hval, ite_eq_left hm_lt, hm_eq]
  · set m : ℕ := (n + 2 * N).toNat
    have hm_eq : (m : ℤ) = n + 2 * N := Int.toNat_of_nonneg (by omega)
    have hcast : (n : ZMod (2 * N)) = (m : ZMod (2 * N)) := by
      have h1 : (m : ZMod (2 * N)) = ((n + 2 * (N : ℤ) : ℤ) : ZMod (2 * N)) := by
        rw [← hm_eq, Int.cast_natCast]
      rw [h1, Int.cast_add, intCast_two_mul_zmod, add_zero]
    have hval : ((n : ZMod (2 * N))).val = m := by
      rw [hcast, ZMod.val_natCast_of_lt (by omega : m < 2 * N)]
    rw [hval, ite_eq_right (by omega : ¬ m < N), hm_eq]
    omega

private lemma sum_Ico_eq_sum_zmod {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ n ∈ Finset.Ico (-(N : ℤ)) N, f n = ∑ x : ZMod (2 * N), f (centeredRep N x) := by
  refine (Finset.sum_bij (fun (x : ZMod (2 * N)) _ ↦ centeredRep N x) ?_ ?_ ?_ ?_).symm
  · intro x _; exact centeredRep_mem_Ico x
  · intro x₁ _ x₂ _ h
    have hc := congrArg (fun z : ℤ ↦ (z : ZMod (2 * N))) h
    rwa [intCast_centeredRep, intCast_centeredRep] at hc
  · intro n hn
    exact ⟨(n : ZMod (2 * N)), Finset.mem_univ _, centeredRep_intCast hn⟩
  · intro _ _; rfl

private lemma exp_neg_eq_stdAddChar {N : ℕ} [NeZero N] (k n : ℤ) :
    Complex.exp (-Complex.I * 2 * Real.pi * k * n / (2 * N)) =
      ZMod.stdAddChar (-((n : ZMod (2 * N)) * (k : ZMod (2 * N)))) := by
  have hcast : -((n : ZMod (2 * N)) * (k : ZMod (2 * N))) = ((-(n * k) : ℤ) : ZMod (2 * N)) := by
    push_cast; ring
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

private lemma exp_pos_eq_stdAddChar {N : ℕ} [NeZero N] (k n : ℤ) :
    Complex.exp (Complex.I * 2 * Real.pi * k * n / (2 * N)) =
      ZMod.stdAddChar ((k : ZMod (2 * N)) * (n : ZMod (2 * N))) := by
  have hcast : (k : ZMod (2 * N)) * (n : ZMod (2 * N)) = ((k * n : ℤ) : ZMod (2 * N)) := by
    push_cast; rfl
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- Centered $2N$-point 1D discrete Fourier transform over the symmetric index range
$n = -N, \ldots, N - 1$:
$$\hat{u}_k = \sum_{n=-N}^{N-1} u_n \exp(-i 2\pi k n / (2N)).$$ -/
noncomputable def centeredDFT (N : ℕ) (u : ℤ → ℂ) (k : ℤ) : ℂ :=
  ∑ n ∈ Finset.Ico (-(N : ℤ)) N,
    u n * Complex.exp (-Complex.I * 2 * Real.pi * k * n / (2 * N))

theorem centeredDFT_def (N : ℕ) (u : ℤ → ℂ) :
    centeredDFT N u = fun k : ℤ ↦
      ∑ n ∈ Finset.Ico (-(N : ℤ)) N,
        u n * Complex.exp (-Complex.I * 2 * Real.pi * k * n / (2 * N)) := by rfl
@[simp, grind =] theorem centeredDFT_apply (N : ℕ) (u : ℤ → ℂ) (k : ℤ) :
    centeredDFT N u k =
      ∑ n ∈ Finset.Ico (-(N : ℤ)) N,
        u n * Complex.exp (-Complex.I * 2 * Real.pi * k * n / (2 * N)) := by rfl

/-- Centered $2N$-point 1D inverse discrete Fourier transform over $k = -N, \ldots, N - 1$:
$$u_n = \frac{1}{2N} \sum_{k=-N}^{N-1} \hat{u}_k \exp(i 2\pi k n / (2N)).$$ -/
noncomputable def centeredInvDFT (N : ℕ) (uHat : ℤ → ℂ) (n : ℤ) : ℂ :=
  (2 * (N : ℂ))⁻¹ *
    ∑ k ∈ Finset.Ico (-(N : ℤ)) N,
      uHat k * Complex.exp (Complex.I * 2 * Real.pi * k * n / (2 * N))
theorem centeredInvDFT_def (N : ℕ) (uHat : ℤ → ℂ) :
    centeredInvDFT N uHat = fun n : ℤ ↦
      (2 * (N : ℂ))⁻¹ *
        ∑ k ∈ Finset.Ico (-(N : ℤ)) N,
          uHat k * Complex.exp (Complex.I * 2 * Real.pi * k * n / (2 * N)) := by rfl
@[simp, grind =] theorem centeredInvDFT_apply (N : ℕ) (uHat : ℤ → ℂ) (n : ℤ) :
    centeredInvDFT N uHat n =
      (2 * (N : ℂ))⁻¹ *
        ∑ k ∈ Finset.Ico (-(N : ℤ)) N,
          uHat k * Complex.exp (Complex.I * 2 * Real.pi * k * n / (2 * N)) := by rfl

/-- Bridge from `centeredDFT` to `ZMod.dft` (`𝓕`) on `ZMod (2 * N)`. -/
theorem centeredDFT_eq_zmod_dft {N : ℕ} [NeZero N] (u : ℤ → ℂ) (k : ℤ) :
    centeredDFT N u k = 𝓕 (fun x : ZMod (2 * N) ↦ u (centeredRep N x)) (k : ZMod (2 * N)) := by
  rw [centeredDFT_apply, sum_Ico_eq_sum_zmod, ZMod.dft_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [exp_neg_eq_stdAddChar, intCast_centeredRep, smul_eq_mul, mul_comm]

/-- Bridge from `centeredInvDFT` to `ZMod.dft.symm` (`𝓕⁻`) on `ZMod (2 * N)`. -/
theorem centeredInvDFT_eq_zmod_invDFT {N : ℕ} [NeZero N] (uHat : ℤ → ℂ) (n : ℤ) :
    centeredInvDFT N uHat n =
      𝓕⁻ (fun q : ZMod (2 * N) ↦ uHat (centeredRep N q)) (n : ZMod (2 * N)) := by
  rw [centeredInvDFT_apply, sum_Ico_eq_sum_zmod, ZMod.invDFT_apply, smul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [exp_pos_eq_stdAddChar, intCast_centeredRep, smul_eq_mul, mul_comm]

/-- Left inversion for the centered 1D DFT: `centeredInvDFT N (centeredDFT N u) n = u n` for
every index `n ∈ [-N, N - 1]`. -/
theorem centeredInvDFT_centeredDFT {N : ℕ} [NeZero N] (u : ℤ → ℂ) {n : ℤ}
    (hn : n ∈ Finset.Ico (-(N : ℤ)) N) :
    centeredInvDFT N (centeredDFT N u) n = u n := by
  rw [centeredInvDFT_eq_zmod_invDFT]
  have hfun : (fun q : ZMod (2 * N) ↦ centeredDFT N u (centeredRep N q)) =
      𝓕 (fun x : ZMod (2 * N) ↦ u (centeredRep N x)) := by
    ext q
    rw [centeredDFT_eq_zmod_dft, intCast_centeredRep]
  rw [hfun, ZMod.dft.symm_apply_apply, centeredRep_intCast hn]

/-- Right inversion for the centered 1D DFT: `centeredDFT N (centeredInvDFT N uHat) k = uHat k`
for every frequency `k ∈ [-N, N - 1]`. -/
theorem centeredDFT_centeredInvDFT {N : ℕ} [NeZero N] (uHat : ℤ → ℂ) {k : ℤ}
    (hk : k ∈ Finset.Ico (-(N : ℤ)) N) :
    centeredDFT N (centeredInvDFT N uHat) k = uHat k := by
  rw [centeredDFT_eq_zmod_dft]
  have hfun : (fun x : ZMod (2 * N) ↦ centeredInvDFT N uHat (centeredRep N x)) =
      𝓕⁻ (fun q : ZMod (2 * N) ↦ uHat (centeredRep N q)) := by
    ext x
    rw [centeredInvDFT_eq_zmod_invDFT, intCast_centeredRep]
  rw [hfun, ZMod.dft.apply_symm_apply, centeredRep_intCast hk]

end CenteredDFT1D

/-! ### 1D Zero-Padded Linear-to-Circular Convolution Theorem -/

section Convolution1D

/-- Finite 1D linear convolution `∑_{n=0}^{N-1} u n * v (k - n)`. -/
def linearConv1D (N : ℕ) (u v : ℤ → ℂ) (k : ℤ) : ℂ :=
  ∑ n ∈ Finset.range N, u n * v (k - n)

/-- Function-level definitional formula for `linearConv1D`. -/
theorem linearConv1D_def (N : ℕ) (u v : ℤ → ℂ) :
    linearConv1D N u v = fun k ↦ ∑ n ∈ Finset.range N, u n * v (k - n) := by rfl

/-- Pointwise evaluation formula for `linearConv1D`. -/
@[simp, grind =]
theorem linearConv1D_apply (N : ℕ) (u v : ℤ → ℂ) (k : ℤ) :
    linearConv1D N u v k = ∑ n ∈ Finset.range N, u n * v (k - n) := by rfl

/-- Zero-padding of `u : ℤ → ℂ` outside `[0, N - 1]`. -/
def zeroPad1D (N : ℕ) (u : ℤ → ℂ) (n : ℤ) : ℂ :=
  if 0 ≤ n ∧ n < N then u n else 0

/-- Function-level definitional formula for `zeroPad1D`. -/
theorem zeroPad1D_def (N : ℕ) (u : ℤ → ℂ) :
    zeroPad1D N u = fun n : ℤ ↦ if 0 ≤ n ∧ n < N then u n else 0 := by rfl

/-- Pointwise evaluation formula for `zeroPad1D`. -/
@[simp, grind =]
theorem zeroPad1D_apply (N : ℕ) (u : ℤ → ℂ) (n : ℤ) :
    zeroPad1D N u n = if 0 ≤ n ∧ n < N then u n else 0 := by rfl

/-- The $2N$-periodic extension of `v : ℤ → ℂ` agreeing with `v` on `[-N + 1, N - 1]` and
vanishing at `-N` modulo `2 * N` (identically zero when `N = 0`). -/
def periodicExtend1D (N : ℕ) (v : ℤ → ℂ) (n : ℤ) : ℂ :=
  if N = 0 then 0
  else if centeredRep N (n : ZMod (2 * N)) = -(N : ℤ) then 0
  else v (centeredRep N (n : ZMod (2 * N)))

theorem periodicExtend1D_def (N : ℕ) (v : ℤ → ℂ) :
    periodicExtend1D N v = fun n : ℤ ↦
      if N = 0 then 0
      else if centeredRep N (n : ZMod (2 * N)) = -(N : ℤ) then 0
      else v (centeredRep N (n : ZMod (2 * N))) := by rfl
@[simp, grind =] theorem periodicExtend1D_apply (N : ℕ) (v : ℤ → ℂ) (n : ℤ) :
    periodicExtend1D N v n =
      if N = 0 then 0
      else if centeredRep N (n : ZMod (2 * N)) = -(N : ℤ) then 0
      else v (centeredRep N (n : ZMod (2 * N))) := by rfl

/-- `periodicExtend1D N v` is `2 * N`-periodic on `ℤ`. -/
theorem periodicExtend1D_periodic (N : ℕ) (v : ℤ → ℂ) :
    Function.Periodic (periodicExtend1D N v) (2 * (N : ℤ)) := by
  intro n
  rw [periodicExtend1D_apply, periodicExtend1D_apply]
  have hmod : ((n + 2 * (N : ℤ) : ℤ) : ZMod (2 * N)) = (n : ZMod (2 * N)) := by
    rw [Int.cast_add, intCast_two_mul_zmod, add_zero]
  rw [hmod]

/-- `periodicExtend1D N v` agrees with `v` on `[-N + 1, N - 1]`. -/
theorem periodicExtend1D_eq_of_mem {N : ℕ} (v : ℤ → ℂ) {n : ℤ} (hlo : -(N : ℤ) < n)
    (hhi : n < N) : periodicExtend1D N v n = v n := by
  have hN : N ≠ 0 := by omega
  have : NeZero N := ⟨hN⟩
  have hmem : n ∈ Finset.Ico (-(N : ℤ)) N := Finset.mem_Ico.mpr ⟨by omega, hhi⟩
  rw [periodicExtend1D_apply, ite_eq_right hN, centeredRep_intCast hmem, ite_eq_right (by omega)]

/-- `periodicExtend1D N v` vanishes at `-N`. -/
theorem periodicExtend1D_neg_self (N : ℕ) (v : ℤ → ℂ) :
    periodicExtend1D N v (-(N : ℤ)) = 0 := by
  by_cases hN : N = 0
  · simp [periodicExtend1D_apply, hN]
  · have : NeZero N := ⟨hN⟩
    have hmem : -(N : ℤ) ∈ Finset.Ico (-(N : ℤ)) N := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    rw [periodicExtend1D_apply, ite_eq_right hN, centeredRep_intCast hmem, ite_eq_left rfl]

/-- Centered $2N$-point 1D circular convolution sum over `[-N, N - 1]`. -/
def circConv1D (N : ℕ) (u v : ℤ → ℂ) (k : ℤ) : ℂ :=
  ∑ n ∈ Finset.Ico (-(N : ℤ)) N, u n * v (k - n)

theorem circConv1D_def (N : ℕ) (u v : ℤ → ℂ) :
    circConv1D N u v = fun k ↦ ∑ n ∈ Finset.Ico (-(N : ℤ)) N, u n * v (k - n) := by rfl
@[simp, grind =] theorem circConv1D_apply (N : ℕ) (u v : ℤ → ℂ) (k : ℤ) :
    circConv1D N u v k = ∑ n ∈ Finset.Ico (-(N : ℤ)) N, u n * v (k - n) := by rfl

private lemma periodic_eq_of_zmod_eq {N : ℕ} {v : ℤ → ℂ}
    (hv : Function.Periodic v (2 * (N : ℤ))) {a b : ℤ}
    (hab : (a : ZMod (2 * N)) = (b : ZMod (2 * N))) : v a = v b := by
  have hsub : ((a - b : ℤ) : ZMod (2 * N)) = 0 := by rw [Int.cast_sub, hab, sub_self]
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) (2 * N)).mp hsub
  have ha : a = b + q * (2 * (N : ℤ)) := by push_cast at hq; linarith
  simpa only [ha, Int.cast_id] using hv.int_mul q b

/-- **1D Centered Circular Convolution Theorem**: when `v` is `2 * N`-periodic, the centered DFT of
`circConv1D N u v` equals the pointwise product of the centered DFTs of `u` and `v`. -/
theorem centeredDFT_circConv1D {N : ℕ} [NeZero N] (u v : ℤ → ℂ)
    (hv : Function.Periodic v (2 * (N : ℤ))) (m : ℤ) :
    centeredDFT N (circConv1D N u v) m = centeredDFT N u m * centeredDFT N v m := by
  rw [centeredDFT_apply]
  simp_rw [circConv1D_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner (n : ℤ) :
      ∑ k ∈ Finset.Ico (-(N : ℤ)) N,
          u n * v (k - n) * Complex.exp (-Complex.I * 2 * Real.pi * m * k / (2 * N)) =
        (u n * Complex.exp (-Complex.I * 2 * Real.pi * m * n / (2 * N))) *
          centeredDFT N v m := by
    have hfactor :
        ∑ k ∈ Finset.Ico (-(N : ℤ)) N,
            u n * v (k - n) * Complex.exp (-Complex.I * 2 * Real.pi * m * k / (2 * N)) =
          (u n * Complex.exp (-Complex.I * 2 * Real.pi * m * n / (2 * N))) *
            ∑ k ∈ Finset.Ico (-(N : ℤ)) N,
              v (k - n) * Complex.exp (-Complex.I * 2 * Real.pi * m * (k - n) / (2 * N)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hexp : Complex.exp (-Complex.I * 2 * Real.pi * m * k / (2 * N)) =
          Complex.exp (-Complex.I * 2 * Real.pi * m * n / (2 * N)) *
            Complex.exp (-Complex.I * 2 * Real.pi * m * (k - n) / (2 * N)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [hfactor]
    congr 1
    rw [sum_Ico_eq_sum_zmod, centeredDFT_apply, sum_Ico_eq_sum_zmod]
    have hshift :
        ∑ x : ZMod (2 * N),
            v (centeredRep N x - n) *
              Complex.exp (-Complex.I * 2 * Real.pi * m * (centeredRep N x - n) / (2 * N)) =
          ∑ x : ZMod (2 * N),
            v (centeredRep N (x - (n : ZMod (2 * N)))) *
              Complex.exp
                (-Complex.I * 2 * Real.pi * m * centeredRep N (x - (n : ZMod (2 * N))) /
                  (2 * N)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hmod : ((centeredRep N x - n : ℤ) : ZMod (2 * N)) =
          (centeredRep N (x - (n : ZMod (2 * N))) : ZMod (2 * N)) := by
        rw [Int.cast_sub, intCast_centeredRep, intCast_centeredRep]
      rw [periodic_eq_of_zmod_eq hv hmod, ← Int.cast_sub, exp_neg_eq_stdAddChar,
        exp_neg_eq_stdAddChar, hmod]
    rw [hshift]
    exact Fintype.sum_equiv (Equiv.subRight (n : ZMod (2 * N))) _ _ fun _ ↦ rfl
  simp_rw [hinner, ← Finset.sum_mul]
  rfl

/-- Zero-padding `u` on `[0, N - 1]` and `2 * N`-periodically extending `v` from `[-N + 1, N - 1]`
turns the 1D linear convolution on `[0, N - 1]` into a `2 * N`-point circular convolution. -/
theorem circConv1D_zeroPad_eq_linearConv1D {N : ℕ} (u v : ℤ → ℂ) {k : ℤ}
    (hk0 : 0 ≤ k) (hkN : k < N) :
    circConv1D N (zeroPad1D N u) (periodicExtend1D N v) k = linearConv1D N u v k := by
  rw [circConv1D_apply, linearConv1D_apply]
  have hsub :
      ∑ n ∈ Finset.Ico (-(N : ℤ)) N,
          zeroPad1D N u n * periodicExtend1D N v (k - n) =
        ∑ n ∈ Finset.Ico (0 : ℤ) N,
          zeroPad1D N u n * periodicExtend1D N v (k - n) := by
    refine (Finset.sum_subset (Finset.Ico_subset_Ico_left (by omega)) ?_).symm
    intro n hn hnot
    rw [Finset.mem_Ico] at hn hnot
    rw [zeroPad1D_apply, ite_eq_right (by omega), zero_mul]
  rw [hsub]
  refine (Finset.sum_bij (fun (n : ℕ) _ ↦ (n : ℤ)) ?_ ?_ ?_ ?_).symm
  · intro n hn; rw [Finset.mem_range] at hn; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro _ _ _ _ h; exact Int.ofNat.inj h
  · intro n hn
    rw [Finset.mem_Ico] at hn
    exact ⟨n.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hn.1⟩
  · intro n hn
    rw [Finset.mem_range] at hn
    rw [zeroPad1D_apply, ite_eq_left ⟨by omega, by omega⟩,
      periodicExtend1D_eq_of_mem v (by omega) (by omega)]

/-- Exact FFT recovery of the 1D linear convolution on `0 ≤ k < N` via the centered DFT and
inverse DFT of `zeroPad1D N u` and `periodicExtend1D N v`. -/
theorem centeredInvDFT_mul_centeredDFT_eq_linearConv1D {N : ℕ} (u v : ℤ → ℂ) {k : ℤ}
    (hk0 : 0 ≤ k) (hkN : k < N) :
    centeredInvDFT N
        (fun m ↦ centeredDFT N (zeroPad1D N u) m * centeredDFT N (periodicExtend1D N v) m) k =
      linearConv1D N u v k := by
  have : NeZero N := ⟨by omega⟩
  have hprod :
      (fun m ↦ centeredDFT N (zeroPad1D N u) m * centeredDFT N (periodicExtend1D N v) m) =
        centeredDFT N (circConv1D N (zeroPad1D N u) (periodicExtend1D N v)) := by
    ext m
    exact (centeredDFT_circConv1D (zeroPad1D N u) (periodicExtend1D N v)
      (periodicExtend1D_periodic N v) m).symm
  rw [hprod, centeredInvDFT_centeredDFT _ (Finset.mem_Ico.mpr ⟨by omega, hkN⟩),
    circConv1D_zeroPad_eq_linearConv1D u v hk0 hkN]

/-- Concrete witness for `N = 2` and constant unit vectors showing that `linearConv1D 2 u v 0 = 2`
is nonzero, disproving the zeroing condition `w_k = 0` at `k = 0`. -/
theorem appendixB_linearConv1D_zero_ne_zero :
    linearConv1D 2 (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) 0 = 2 ∧
      linearConv1D 2 (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) 0 ≠ 0 := by
  have hval : linearConv1D 2 (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) 0 = 2 := by
    simp [linearConv1D_apply]
  exact ⟨hval, by rw [hval]; norm_num⟩

private lemma sum_Ico_neg_two_two (f : ℤ → ℂ) :
    ∑ n ∈ Finset.Ico (-(2 : ℕ) : ℤ) (2 : ℕ), f n = f (-2) + f (-1) + f 0 + f 1 := by
  have hIco : Finset.Ico (-(2 : ℕ) : ℤ) (2 : ℕ) = {-2, -1, 0, 1} := by decide
  rw [hIco]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Int.reduceNeg, OfNat.ofNat_ne_zero, one_ne_zero, OfNat.ofNat_ne_one, neg_inj, or_self,
    not_false_eq_true, neg_eq_zero, Int.reduceEq, show (-1 : ℤ) ≠ 1 by decide]
  ring

/-- Concrete witness for `N = 2` and constant unit vectors showing that zeroing negative indices
`k < 0` in `w_k` gives `centeredDFT 2 wZeroNeg 0 = 4`, whereas the product of the zero-padded and
periodically extended centered DFTs at frequency `0` equals `6 ≠ 4`. -/
theorem appendixB_zeroNeg_dft_ne_product :
    centeredDFT 2 (fun k ↦ if 0 ≤ k then linearConv1D 2 (fun _ ↦ 1) (fun _ ↦ 1) k else 0) 0 = 4 ∧
      centeredDFT 2 (zeroPad1D 2 (fun _ ↦ 1)) 0 *
        centeredDFT 2 (periodicExtend1D 2 (fun _ ↦ 1)) 0 = 6 ∧
      centeredDFT 2 (fun k ↦ if 0 ≤ k then linearConv1D 2 (fun _ ↦ 1) (fun _ ↦ 1) k else 0) 0 ≠
        centeredDFT 2 (zeroPad1D 2 (fun _ ↦ 1)) 0 *
          centeredDFT 2 (periodicExtend1D 2 (fun _ ↦ 1)) 0 := by
  have hexp0 (n : ℤ) :
      Complex.exp (-Complex.I * 2 * Real.pi * ((0 : ℤ) : ℂ) * n / (2 * ((2 : ℕ) : ℂ))) = 1 := by
    simp
  have hw :
      centeredDFT 2 (fun k ↦ if 0 ≤ k then linearConv1D 2 (fun _ ↦ 1) (fun _ ↦ 1) k else 0) 0 =
        4 := by
    rw [centeredDFT_apply, sum_Ico_neg_two_two]
    simp only [linearConv1D_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_ofNat, mul_one]
    norm_num
  have hu : centeredDFT 2 (zeroPad1D 2 (fun _ ↦ 1)) 0 = 2 := by
    rw [centeredDFT_apply, sum_Ico_neg_two_two]
    simp only [hexp0, mul_one, zeroPad1D_apply]
    norm_num
  have hv : centeredDFT 2 (periodicExtend1D 2 (fun _ ↦ 1)) 0 = 3 := by
    rw [centeredDFT_apply, sum_Ico_neg_two_two]
    have hm2 : periodicExtend1D 2 (fun _ ↦ (1 : ℂ)) (-2) = 0 :=
      periodicExtend1D_neg_self 2 (fun _ ↦ 1)
    have hm1 : periodicExtend1D 2 (fun _ ↦ (1 : ℂ)) (-1) = 1 :=
      periodicExtend1D_eq_of_mem (N := 2) (fun _ ↦ 1) (by omega) (by omega)
    have h0 : periodicExtend1D 2 (fun _ ↦ (1 : ℂ)) 0 = 1 :=
      periodicExtend1D_eq_of_mem (N := 2) (fun _ ↦ 1) (by omega) (by omega)
    have h1 : periodicExtend1D 2 (fun _ ↦ (1 : ℂ)) 1 = 1 :=
      periodicExtend1D_eq_of_mem (N := 2) (fun _ ↦ 1) (by omega) (by omega)
    simp only [hexp0, mul_one, hm2, hm1, h0, h1]
    norm_num
  have hprod : centeredDFT 2 (zeroPad1D 2 (fun _ ↦ 1)) 0 *
      centeredDFT 2 (periodicExtend1D 2 (fun _ ↦ 1)) 0 = 6 := by
    rw [hu, hv]; norm_num
  exact ⟨hw, hprod, by rw [hw, hprod]; norm_num⟩

end Convolution1D

/-! ### 2D Zero-Padded Periodic-Extension Convolution Theorem -/

section Convolution2D

/-- Two-dimensional finite linear convolution on an `N × N` grid:
`(linearConv2D N σ K) i j = ∑ i' j', σ i' j' * K (i - i') (j - j')`. -/
def linearConv2D (N : ℕ) (σ : Fin N → Fin N → ℝ) (K : ℤ → ℤ → ℝ) (i j : Fin N) : ℝ :=
  ∑ i' : Fin N, ∑ j' : Fin N, σ i' j' * K ((i.val : ℤ) - i'.val) ((j.val : ℤ) - j'.val)

theorem linearConv2D_def (N : ℕ) (σ : Fin N → Fin N → ℝ) (K : ℤ → ℤ → ℝ) :
    linearConv2D N σ K = fun i j ↦
      ∑ i' : Fin N, ∑ j' : Fin N, σ i' j' * K ((i.val : ℤ) - i'.val) ((j.val : ℤ) - j'.val) := by
  rfl
@[simp, grind =]
theorem linearConv2D_apply (N : ℕ) (σ : Fin N → Fin N → ℝ) (K : ℤ → ℤ → ℝ) (i j : Fin N) :
    linearConv2D N σ K i j =
      ∑ i' : Fin N, ∑ j' : Fin N, σ i' j' * K ((i.val : ℤ) - i'.val) ((j.val : ℤ) - j'.val) := by
  rfl

/-- Zero-padding of an `N × N` real array `σ` onto the `2N × 2N` complex grid
`Fin (2 * N) × Fin (2 * N)`. -/
def zeroPad2D (N : ℕ) (σ : Fin N → Fin N → ℝ) (p : Fin (2 * N) × Fin (2 * N)) : ℂ :=
  if h1 : p.1.val < N then
    if h2 : p.2.val < N then (σ ⟨p.1.val, h1⟩ ⟨p.2.val, h2⟩ : ℂ) else 0
  else 0
theorem zeroPad2D_def (N : ℕ) (σ : Fin N → Fin N → ℝ) :
    zeroPad2D N σ = fun p ↦
      if h1 : p.1.val < N then
        if h2 : p.2.val < N then (σ ⟨p.1.val, h1⟩ ⟨p.2.val, h2⟩ : ℂ) else 0
      else 0 := by rfl
@[simp, grind =]
theorem zeroPad2D_apply (N : ℕ) (σ : Fin N → Fin N → ℝ) (p : Fin (2 * N) × Fin (2 * N)) :
    zeroPad2D N σ p =
      if h1 : p.1.val < N then
        if h2 : p.2.val < N then (σ ⟨p.1.val, h1⟩ ⟨p.2.val, h2⟩ : ℂ) else 0
      else 0 := by rfl

/-- Periodic wrapped Green's-function kernel on `Fin (2 * N) × Fin (2 * N)`, agreeing with `K`
on integer lags in `[-N + 1, N]` in each coordinate. -/
def periodicKernel2D (N : ℕ) (K : ℤ → ℤ → ℝ) (p : Fin (2 * N) × Fin (2 * N)) : ℂ :=
  (K (if p.1.val ≤ N then (p.1.val : ℤ) else (p.1.val : ℤ) - 2 * N)
     (if p.2.val ≤ N then (p.2.val : ℤ) else (p.2.val : ℤ) - 2 * N) : ℂ)
theorem periodicKernel2D_def (N : ℕ) (K : ℤ → ℤ → ℝ) :
    periodicKernel2D N K = fun p ↦
      (K (if p.1.val ≤ N then (p.1.val : ℤ) else (p.1.val : ℤ) - 2 * N)
         (if p.2.val ≤ N then (p.2.val : ℤ) else (p.2.val : ℤ) - 2 * N) : ℂ) := by rfl
@[simp, grind =]
theorem periodicKernel2D_apply (N : ℕ) (K : ℤ → ℤ → ℝ) (p : Fin (2 * N) × Fin (2 * N)) :
    periodicKernel2D N K p =
      (K (if p.1.val ≤ N then (p.1.val : ℤ) else (p.1.val : ℤ) - 2 * N)
         (if p.2.val ≤ N then (p.2.val : ℤ) else (p.2.val : ℤ) - 2 * N) : ℂ) := by rfl

private lemma sum_fin_two_mul_of_eq_zero {N : ℕ} {f : Fin (2 * N) → ℂ}
    (hf : ∀ q : Fin (2 * N), N ≤ q.val → f q = 0) :
    ∑ q : Fin (2 * N), f q =
      ∑ i : Fin N, f (Fin.castLE (Nat.le_mul_of_pos_left N Nat.zero_lt_two) i) := by
  let emb : Fin N → Fin (2 * N) := Fin.castLE (Nat.le_mul_of_pos_left N Nat.zero_lt_two)
  have hemb_inj : Function.Injective emb := Fin.castLE_injective _
  rw [← Finset.sum_image (f := f) (g := emb) (fun _ _ _ _ h ↦ hemb_inj h)]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro q _ hnot
  refine hf q ?_
  by_contra hlt
  push Not at hlt
  exact hnot (Finset.mem_image.mpr ⟨⟨q.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)

private lemma wrapIdx_sub_castLE {N : ℕ} (a b : Fin N) :
    let d : Fin (2 * N) :=
      Fin.castLE (Nat.le_mul_of_pos_left N Nat.zero_lt_two) a -
        Fin.castLE (Nat.le_mul_of_pos_left N Nat.zero_lt_two) b
    (if d.val ≤ N then (d.val : ℤ) else (d.val : ℤ) - 2 * N) = (a.val : ℤ) - b.val := by
  intro d
  have ha : a.val < N := a.isLt
  have hb : b.val < N := b.isLt
  have hd_val : d.val = (2 * N - b.val + a.val) % (2 * N) := by
    simp [d, Fin.sub_def]
  by_cases hba : b.val ≤ a.val
  · have hmod : d.val = a.val - b.val := by
      rw [hd_val, show 2 * N - b.val + a.val = 2 * N + (a.val - b.val) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_left (by omega : d.val ≤ N), hmod]
    omega
  · have hmod : d.val = 2 * N - b.val + a.val := by
      rw [hd_val, Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_right (by omega : ¬ d.val ≤ N), hmod]
    omega

/-- **2D Zero-Padded Linear-to-Circular Convolution Identity**: on the lower-left `N × N`
subgrid of `Fin (2 * N) × Fin (2 * N)`, the 2D circular convolution `Matrix.circConv2D` of
`zeroPad2D N σ` and `periodicKernel2D N K` reproduces `linearConv2D N σ K`. -/
theorem circConv2D_zeroPad_eq_linearConv2D {N : ℕ} (σ : Fin N → Fin N → ℝ) (K : ℤ → ℤ → ℝ)
    (i j : Fin N) :
    Matrix.circConv2D (zeroPad2D N σ) (periodicKernel2D N K)
        (Fin.castLE (Nat.le_mul_of_pos_left N Nat.zero_lt_two) i,
         Fin.castLE (Nat.le_mul_of_pos_left N Nat.zero_lt_two) j) =
      (linearConv2D N σ K i j : ℂ) := by
  rw [Matrix.circConv2D_apply, Fintype.sum_prod_type]
  rw [sum_fin_two_mul_of_eq_zero (fun q1 hq1 ↦
    Finset.sum_eq_zero fun q2 _ ↦ by
      rw [zeroPad2D_apply]; dsimp only; rw [dite_eq_right (by omega), zero_mul])]
  rw [linearConv2D_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [sum_fin_two_mul_of_eq_zero (fun q2 hq2 ↦ by
    rw [zeroPad2D_apply]; dsimp only
    rw [dite_eq_left (by simp), dite_eq_right (by omega), zero_mul]),
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [zeroPad2D_apply]; dsimp only
  rw [dite_eq_left (by simp), dite_eq_left (by simp), periodicKernel2D_apply,
    wrapIdx_sub_castLE i i', wrapIdx_sub_castLE j j', Complex.ofReal_mul]
  rfl

/-- **2D Unitary-DFT Convolution Recovery Theorem**: applying `Matrix.unitaryDFT2D (2 * N) (2 * N)`
to `zeroPad2D N σ` and `periodicKernel2D N K`, multiplying pointwise with scale factor `2 * N`,
and applying the adjoint `(Matrix.unitaryDFT2D (2 * N) (2 * N))ᴴ` recovers `linearConv2D N σ K`
on the `N × N` physical subgrid. -/
theorem unitaryDFT2D_recover_linearConv2D {N : ℕ} (σ : Fin N → Fin N → ℝ) (K : ℤ → ℤ → ℝ)
    (i j : Fin N) :
    ((Matrix.unitaryDFT2D (2 * N) (2 * N))ᴴ *ᵥ
      fun k ↦ (2 * (N : ℂ)) *
        ((Matrix.unitaryDFT2D (2 * N) (2 * N) *ᵥ zeroPad2D N σ) k *
          (Matrix.unitaryDFT2D (2 * N) (2 * N) *ᵥ periodicKernel2D N K) k))
      (Fin.castLE (Nat.le_mul_of_pos_left N Nat.zero_lt_two) i,
       Fin.castLE (Nat.le_mul_of_pos_left N Nat.zero_lt_two) j) =
      (linearConv2D N σ K i j : ℂ) := by
  have : NeZero (2 * N) := ⟨by have := i.pos; omega⟩
  have hsqrt : (Real.sqrt (((2 * N) * (2 * N) : ℕ) : ℝ) : ℂ) = 2 * (N : ℂ) := by
    rw [Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg _)]
    push_cast
    rfl
  have hconv :
      (fun k ↦ (2 * (N : ℂ)) *
        ((Matrix.unitaryDFT2D (2 * N) (2 * N) *ᵥ zeroPad2D N σ) k *
          (Matrix.unitaryDFT2D (2 * N) (2 * N) *ᵥ periodicKernel2D N K) k)) =
        Matrix.unitaryDFT2D (2 * N) (2 * N) *ᵥ
          Matrix.circConv2D (zeroPad2D N σ) (periodicKernel2D N K) := by
    rw [Matrix.unitaryDFT2D_mulVec_circConv2D]
    ext k
    rw [Complex.real_smul, hsqrt]
  rw [hconv, Matrix.mulVec_mulVec, Matrix.conjTranspose_mul_unitaryDFT2D, Matrix.one_mulVec,
    circConv2D_zeroPad_eq_linearConv2D]

/-- Extending an integer-indexed 2D density array `σExt` by zero on `[-N + 1, 0]` in either index
leaves every 2D convolution sum over `[1, N] × [1, N]` invariant when summed over
`[-N + 1, N] × [-N + 1, N]`. -/
theorem sum_Icc_zeroPad_eq_sum_Icc {N : ℕ} (σExt : ℤ → ℤ → ℝ) (K : ℤ → ℤ → ℝ)
    (hzero : ∀ i' j' : ℤ,
      ((-(N : ℤ) + 1 ≤ i' ∧ i' ≤ 0) ∨ (-(N : ℤ) + 1 ≤ j' ∧ j' ≤ 0)) → σExt i' j' = 0)
    (i j : ℤ) :
    ∑ i' ∈ Finset.Icc (-(N : ℤ) + 1) N, ∑ j' ∈ Finset.Icc (-(N : ℤ) + 1) N,
        σExt i' j' * K (i - i') (j - j') =
      ∑ i' ∈ Finset.Icc (1 : ℤ) N, ∑ j' ∈ Finset.Icc (1 : ℤ) N,
        σExt i' j' * K (i - i') (j - j') := by
  have hsub : Finset.Icc (1 : ℤ) N ⊆ Finset.Icc (-(N : ℤ) + 1) N :=
    Finset.Icc_subset_Icc_left (by omega)
  have houter :
      ∑ i' ∈ Finset.Icc (-(N : ℤ) + 1) N, ∑ j' ∈ Finset.Icc (-(N : ℤ) + 1) N,
          σExt i' j' * K (i - i') (j - j') =
        ∑ i' ∈ Finset.Icc (1 : ℤ) N, ∑ j' ∈ Finset.Icc (-(N : ℤ) + 1) N,
          σExt i' j' * K (i - i') (j - j') := by
    refine (Finset.sum_subset hsub ?_).symm
    intro i' hi' hnot
    rw [Finset.mem_Icc] at hi' hnot
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    rw [hzero i' j' (Or.inl ⟨hi'.1, by omega⟩), zero_mul]
  rw [houter]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  refine (Finset.sum_subset hsub ?_).symm
  intro j' hj' hnot
  rw [Finset.mem_Icc] at hj' hnot
  rw [hzero i' j' (Or.inr ⟨hj'.1, by omega⟩), zero_mul]

/-- Extending `σ : Fin N → Fin N → ℝ` (indexed 1-based on `[1, N] × [1, N]`) by zero on
`[-N + 1, 0]` in either coordinate does not alter any `linearConv2D N σ K i j` sum. -/
theorem sum_Icc_zeroPad_eq_linearConv2D {N : ℕ} (σ : Fin N → Fin N → ℝ)
    (σExt : ℤ → ℤ → ℝ) (K : ℤ → ℤ → ℝ)
    (hagree : ∀ i' j' : Fin N, σExt ((i'.val : ℤ) + 1) ((j'.val : ℤ) + 1) = σ i' j')
    (hzero : ∀ i' j' : ℤ,
      ((-(N : ℤ) + 1 ≤ i' ∧ i' ≤ 0) ∨ (-(N : ℤ) + 1 ≤ j' ∧ j' ≤ 0)) → σExt i' j' = 0)
    (i j : Fin N) :
    ∑ i' ∈ Finset.Icc (-(N : ℤ) + 1) N, ∑ j' ∈ Finset.Icc (-(N : ℤ) + 1) N,
        σExt i' j' * K (((i.val : ℤ) + 1) - i') (((j.val : ℤ) + 1) - j') =
      linearConv2D N σ K i j := by
  rw [sum_Icc_zeroPad_eq_sum_Icc σExt K hzero, linearConv2D_apply]
  refine (Finset.sum_bij (fun (i' : Fin N) _ ↦ (i'.val : ℤ) + 1) ?_ ?_ ?_ ?_).symm
  · intro i' _; exact Finset.mem_Icc.mpr ⟨by omega, by have := i'.isLt; omega⟩
  · intro i₁ _ i₂ _ h; exact Fin.ext (by omega)
  · intro z hz
    rw [Finset.mem_Icc] at hz
    refine ⟨⟨(z - 1).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only; omega
  · intro i' _
    refine Finset.sum_bij (fun (j' : Fin N) _ ↦ (j'.val : ℤ) + 1) ?_ ?_ ?_ ?_
    · intro j' _; exact Finset.mem_Icc.mpr ⟨by omega, by have := j'.isLt; omega⟩
    · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
    · intro z hz
      rw [Finset.mem_Icc] at hz
      refine ⟨⟨(z - 1).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only; omega
    · intro j' _
      rw [hagree i' j',
        show ((i.val : ℤ) + 1) - ((i'.val : ℤ) + 1) = (i.val : ℤ) - i'.val by ring,
        show ((j.val : ℤ) + 1) - ((j'.val : ℤ) + 1) = (j.val : ℤ) - j'.val by ring]

end Convolution2D

/-! ### Exact Operation-Count Complexity Bounds -/

section ComplexityBounds

/-- Operation count for direct summation of an `N × N` 2D convolution (`N^2` outputs × `N^2`
terms per output). -/
def directConv2DOps (N : ℕ) : ℕ := N ^ 4
theorem directConv2DOps_def : directConv2DOps = fun N ↦ N ^ 4 := by rfl
@[simp, grind =] theorem directConv2DOps_apply (N : ℕ) : directConv2DOps N = N ^ 4 := by rfl

/-- Operation count for a 1D radix-2 Cooley–Tukey FFT of length `2 ^ k` (two length-`2 ^ (k - 1)`
sub-transforms plus `2 ^ (k - 1)` butterflies at 3 complex operations per butterfly). -/
def radix2FFT1DOps : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * radix2FFT1DOps k + 3 * 2 ^ k
@[simp, grind =] theorem radix2FFT1DOps_zero : radix2FFT1DOps 0 = 0 := by rfl
@[simp, grind =] theorem radix2FFT1DOps_succ (k : ℕ) :
    radix2FFT1DOps (k + 1) = 2 * radix2FFT1DOps k + 3 * 2 ^ k := by rfl

/-- Exact closed form for the 1D radix-2 FFT operation count:
`radix2FFT1DOps k = 3 * k * 2 ^ (k - 1)` for `1 ≤ k`. -/
theorem radix2FFT1DOps_eq {k : ℕ} (hk : 1 ≤ k) :
    radix2FFT1DOps k = 3 * k * 2 ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ r =>
      have hr : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
      rw [radix2FFT1DOps_succ, ih hr, Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ]
      ring

/-- Operation count for a separable 2D radix-2 FFT on a `2 ^ k × 2 ^ k` grid (`2 ^ k` row FFTs
and `2 ^ k` column FFTs). -/
def fft2DOps (k : ℕ) : ℕ := 2 * 2 ^ k * radix2FFT1DOps k
theorem fft2DOps_def : fft2DOps = fun k ↦ 2 * 2 ^ k * radix2FFT1DOps k := by rfl
@[simp, grind =] theorem fft2DOps_apply (k : ℕ) :
    fft2DOps k = 2 * 2 ^ k * radix2FFT1DOps k := by rfl

/-- Exact closed form for `fft2DOps (k + 1)` on a `2N × 2N` grid (`N = 2 ^ k`):
`fft2DOps (k + 1) = 12 * (k + 1) * (2 ^ k) ^ 2`. -/
theorem fft2DOps_eq (k : ℕ) : fft2DOps (k + 1) = 12 * (k + 1) * (2 ^ k) ^ 2 := by
  rw [fft2DOps_apply, radix2FFT1DOps_eq (by omega : 1 ≤ k + 1), Nat.add_sub_cancel, pow_succ]
  ring

/-- Operation count for a 2D FFT-based linear convolution on an `N × N` grid (`N = 2 ^ k`) via
zero-padding to `2N × 2N` with a precomputed kernel transform: one forward 2D FFT of the density,
`(2N)^2` pointwise frequency-domain multiplications, one inverse 2D FFT, and `(2N)^2` inverse
normalization multiplications. -/
def fftConv2DOps (k : ℕ) : ℕ :=
  2 * fft2DOps (k + 1) + 2 * (2 ^ (k + 1)) ^ 2
theorem fftConv2DOps_def :
    fftConv2DOps = fun k ↦ 2 * fft2DOps (k + 1) + 2 * (2 ^ (k + 1)) ^ 2 := by rfl
@[simp, grind =] theorem fftConv2DOps_apply (k : ℕ) :
    fftConv2DOps k = 2 * fft2DOps (k + 1) + 2 * (2 ^ (k + 1)) ^ 2 := by rfl

/-- Operation count for a standalone 2D FFT convolution on an `N × N` grid (`N = 2 ^ k`) including
the forward 2D FFT of the periodic kernel (two forward 2D FFTs, one inverse 2D FFT, `(2N)^2`
pointwise multiplications, and `(2N)^2` normalization multiplications). -/
def fftConv2DOpsWithKernel (k : ℕ) : ℕ :=
  3 * fft2DOps (k + 1) + 2 * (2 ^ (k + 1)) ^ 2
theorem fftConv2DOpsWithKernel_def :
    fftConv2DOpsWithKernel = fun k ↦ 3 * fft2DOps (k + 1) + 2 * (2 ^ (k + 1)) ^ 2 := by rfl
@[simp, grind =] theorem fftConv2DOpsWithKernel_apply (k : ℕ) :
    fftConv2DOpsWithKernel k = 3 * fft2DOps (k + 1) + 2 * (2 ^ (k + 1)) ^ 2 := by rfl

/-- Exact `O(N^2 \log_2 N)` upper bound on `fftConv2DOps` for `N = 2 ^ k`:
`fftConv2DOps k ≤ 36 * (k + 1) * (2 ^ k) ^ 2`. -/
theorem fftConv2DOps_le_nlogn (k : ℕ) :
    fftConv2DOps k ≤ 36 * (k + 1) * (2 ^ k) ^ 2 := by
  rw [fftConv2DOps_apply, fft2DOps_eq, pow_succ 2 k]
  have h1 : 2 * (12 * (k + 1) * (2 ^ k) ^ 2) + 2 * (2 ^ k * 2) ^ 2 =
      (24 * (k + 1) + 8) * (2 ^ k) ^ 2 := by ring
  rw [h1]
  exact Nat.mul_le_mul_right _ (by omega)

/-- Consequent `O(N^2 (\log_2 N)^2)` upper bound on `fftConv2DOps` for `N = 2 ^ k`:
`fftConv2DOps k ≤ 36 * (2 ^ k) ^ 2 * (k + 1) ^ 2`. -/
theorem fftConv2DOps_le_nlogn_sq (k : ℕ) :
    fftConv2DOps k ≤ 36 * (2 ^ k) ^ 2 * (k + 1) ^ 2 := by
  have h1 : k + 1 ≤ (k + 1) ^ 2 := by nlinarith
  calc fftConv2DOps k
      ≤ 36 * (k + 1) * (2 ^ k) ^ 2 := fftConv2DOps_le_nlogn k
    _ = 36 * (2 ^ k) ^ 2 * (k + 1) := by ring
    _ ≤ 36 * (2 ^ k) ^ 2 * (k + 1) ^ 2 := Nat.mul_le_mul_left _ h1

/-- Exact `O(N^2 \log_2 N)` upper bound for standalone 2D FFT convolution including the forward
kernel transform: `fftConv2DOpsWithKernel k ≤ 44 * (k + 1) * (2 ^ k) ^ 2`. -/
theorem fftConv2DOpsWithKernel_le_nlogn (k : ℕ) :
    fftConv2DOpsWithKernel k ≤ 44 * (k + 1) * (2 ^ k) ^ 2 := by
  rw [fftConv2DOpsWithKernel_apply, fft2DOps_eq, pow_succ 2 k]
  have h1 : 3 * (12 * (k + 1) * (2 ^ k) ^ 2) + 2 * (2 ^ k * 2) ^ 2 =
      (36 * (k + 1) + 8) * (2 ^ k) ^ 2 := by ring
  rw [h1]
  exact Nat.mul_le_mul_right _ (by omega)

private lemma mul_linear_lt_pow_sq {c k : ℕ} (hc : c ≤ 44) (hk : 5 ≤ k) :
    c * (k + 1) < (2 ^ k) ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have : c * (5 + 1) ≤ 44 * 6 := Nat.mul_le_mul_right 6 hc
    omega
  | succ m hm ih =>
    have hstep : c * (m + 1 + 1) ≤ 2 * (c * (m + 1)) := by
      rw [show 2 * (c * (m + 1)) = c * (2 * (m + 1)) by ring]
      exact Nat.mul_le_mul_left c (by omega)
    have hpow : (2 ^ (m + 1)) ^ 2 = 4 * (2 ^ m) ^ 2 := by rw [pow_succ]; ring
    rw [hpow]
    omega

/-- For every `k ≥ 5` (grid size `N = 2 ^ k ≥ 32`), the 2D FFT convolution operation count is
strictly smaller than direct `O(N^4)` summation. -/
theorem fftConv2DOps_lt_directConv2DOps {k : ℕ} (hk : 5 ≤ k) :
    fftConv2DOps k < directConv2DOps (2 ^ k) := by
  have hpos : 0 < (2 ^ k) ^ 2 := by positivity
  have hlt : 36 * (k + 1) < (2 ^ k) ^ 2 := mul_linear_lt_pow_sq (by omega) hk
  calc fftConv2DOps k
      ≤ 36 * (k + 1) * (2 ^ k) ^ 2 := fftConv2DOps_le_nlogn k
    _ < (2 ^ k) ^ 2 * (2 ^ k) ^ 2 := Nat.mul_lt_mul_of_pos_right hlt hpos
    _ = directConv2DOps (2 ^ k) := by rw [directConv2DOps_apply]; ring

/-- For every `k ≥ 5` (grid size `N = 2 ^ k ≥ 32`), even the standalone 2D FFT convolution
including the forward kernel transform uses strictly fewer operations than direct `O(N^4)`
summation. -/
theorem fftConv2DOpsWithKernel_lt_directConv2DOps {k : ℕ} (hk : 5 ≤ k) :
    fftConv2DOpsWithKernel k < directConv2DOps (2 ^ k) := by
  have hpos : 0 < (2 ^ k) ^ 2 := by positivity
  have hlt : 44 * (k + 1) < (2 ^ k) ^ 2 := mul_linear_lt_pow_sq le_rfl hk
  calc fftConv2DOpsWithKernel k
      ≤ 44 * (k + 1) * (2 ^ k) ^ 2 := fftConv2DOpsWithKernel_le_nlogn k
    _ < (2 ^ k) ^ 2 * (2 ^ k) ^ 2 := Nat.mul_lt_mul_of_pos_right hlt hpos
    _ = directConv2DOps (2 ^ k) := by rw [directConv2DOps_apply]; ring

end ComplexityBounds

end Papers.arxiv_1210_1912
