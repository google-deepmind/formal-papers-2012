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

public import PaperLib.Analysis.BoundedVariation.LambdaVariation.Basic

/-!
# Definitions for Bounded Generalized and Partial Variation on $T^d$

This module recalls the canonical definitions of multidimensional generalized variation from
`LambdaVariation` (`PaperLib.Analysis.BoundedVariation.LambdaVariation.Basic`) inside
`namespace Papers.arxiv_1210_4440` for Section 1 and Section 2 of U. Goginava and A. Sahakian,
*"On the convergence of multiple Fourier series of functions of bounded partial generalized
variation"* (`arXiv:1210.4440v1`):

* The fundamental cube $T^d = [0, 2\pi]^d$ (`torusInterval`, `torusCube`) and coordinatewise
  $2\pi$-periodicity (`IsCoordPeriodic`, `IsTorusFunction`, `torusClass`).
* Nonoverlapping interval families (`IsTorusIntervalFamily`) and mixed differences
  (`cornerPoint`, `mixedDiff`, `main.tex`, lines 85–95).
* **Definition 1** (`totalVariation`, `BVMulti`, `BVLambda`, `BVH`, `BVHardy`, `main.tex`,
  lines 138–147).
* **Definition 2** (`shiftSeq`, `shiftedIndexSetVariation`, `CVMulti`, `CVLambda`, `CVH`,
  `main.tex`, lines 149–160).
* **Definition 3** (`coordVariation`, `partialVariation`, `PBVMulti`, `PBVLambda`, `PBVH`,
  `PBVHardy`, `main.tex`, lines 162–170).
* **Remark 1** (`card_nonemptyIndexSets_eq`, `card_singleton_indexSets_eq`, `main.tex`,
  lines 207–209).
* **Definition 4** (`partialModulusOfVariation`, `main.tex`, lines 317–325).
-/

public section
noncomputable section

namespace Papers.arxiv_1210_4440

/-- The fundamental one-dimensional torus interval $T = [0, 2\pi]$. -/
public abbrev torusInterval := LambdaVariation.torusInterval
/-- The $d$-dimensional fundamental cube $T^d = [0, 2\pi]^d$. -/
public abbrev torusCube := @LambdaVariation.torusCube
/-- Coordinatewise $2\pi$-periodicity of a function on $\mathbb{R}^d$. -/
public abbrev IsCoordPeriodic := @LambdaVariation.IsCoordPeriodic
/-- Measurability and coordinatewise $2\pi$-periodicity on $\mathbb{R}^d$. -/
public abbrev IsTorusFunction := @LambdaVariation.IsTorusFunction
/-- Restriction of a function class to measurable coordinatewise $2\pi$-periodic functions. -/
public abbrev torusClass := @LambdaVariation.torusClass
/-- A finite family of nonoverlapping open subintervals of $T = [0, 2\pi]$. -/
public abbrev IsTorusIntervalFamily := LambdaVariation.IsTorusIntervalFamily
/-- Corner point of a $d$-dimensional box indexed by $\alpha, \beta \subseteq \mathrm{Fin}\, d$. -/
public abbrev cornerPoint := @LambdaVariation.cornerPoint
/-- Mixed difference $f(J^{j_1} \times \cdots \times J^{j_p}, x^{\widetilde{\alpha}})$
(`main.tex`, L85–95). -/
public abbrev mixedDiff := @LambdaVariation.mixedDiff
/-- Multi-index grid $\prod_{j \in \alpha} \{0, \ldots, m_j - 1\}$ with zeros outside $\alpha$. -/
public abbrev boxIndexFinset := @LambdaVariation.boxIndexFinset
/-- Endpoint selector mapping a multi-index $g$ to the corresponding interval endpoints. -/
public abbrev selectEndpoint := @LambdaVariation.selectEndpoint
/-- Finite weighted variation sum over a nonoverlapping box family (`main.tex`, L107–111). -/
public abbrev variationFiniteSum := @LambdaVariation.variationFiniteSum
/-- Slice $(\Lambda^{j_1}, \ldots, \Lambda^{j_p})$-variation at fixed complementary coordinates. -/
public abbrev sliceVariation := @LambdaVariation.sliceVariation
/-- Variation $V^{\alpha}_{\Lambda^{j_1}, \ldots, \Lambda^{j_p}}(f)$ for index set $\alpha$. -/
public abbrev indexSetVariation := @LambdaVariation.indexSetVariation
/-- Finset of all nonempty coordinate index subsets $\alpha \subseteq \{1, \ldots, d\}$. -/
public abbrev nonemptyIndexSets := LambdaVariation.nonemptyIndexSets
/-- Total $(\Lambda^1, \ldots, \Lambda^d)$-variation
(Definition 1, `main.tex:138-147`). -/
public abbrev totalVariation := @LambdaVariation.totalVariation
/-- Class $BV_{\Lambda^1, \ldots, \Lambda^d}$ of bounded total variation
(Definition 1, `main.tex:138-147`). -/
public abbrev BVMulti := @LambdaVariation.BVMulti
/-- Shifted weight sequence $\Lambda_n = \{\lambda_{n+s-1}\}_{s \ge 1}$
(Definition 2, `main.tex:149-160`). -/
public abbrev shiftSeq := LambdaVariation.shiftSeq
/-- Shifted index-set variation with coordinate $k$ shifted by $n$
(Definition 2, `main.tex:149-160`). -/
public abbrev shiftedIndexSetVariation := @LambdaVariation.shiftedIndexSetVariation
/-- Class $CV_{\Lambda^1, \ldots, \Lambda^d}$ continuous in variation
(Definition 2, `main.tex:149-160`). -/
public abbrev CVMulti := @LambdaVariation.CVMulti
/-- Coordinatewise $\Lambda$-variation $V^{\{i\}}_\Lambda(f)$ in coordinate $i$
(Definition 3, `main.tex:162-170`). -/
public abbrev coordVariation := @LambdaVariation.coordVariation
/-- Partial $(\Lambda^1, \ldots, \Lambda^d)$-variation
(Definition 3, `main.tex:162-170`). -/
public abbrev partialVariation := @LambdaVariation.partialVariation
/-- Class $PBV_{\Lambda^1, \ldots, \Lambda^d}$ of bounded partial variation
(Definition 3, `main.tex:162-170`). -/
public abbrev PBVMulti := @LambdaVariation.PBVMulti
/-- Isotropic total $\Lambda$-variation $V_\Lambda(f)$ on $T^d$. -/
public abbrev totalVariationIso := LambdaVariation.totalVariationIso
/-- Isotropic partial $\Lambda$-variation $PV_\Lambda(f)$ on $T^d$. -/
public abbrev partialVariationIso := LambdaVariation.partialVariationIso
/-- Isotropic class $BV_\Lambda$ on $T^d$
(Definition 1, `main.tex:138-147`). -/
public abbrev BVLambda := LambdaVariation.BVLambda
/-- Isotropic class $CV_\Lambda$ on $T^d$
(Definition 2, `main.tex:149-160`). -/
public abbrev CVLambda := LambdaVariation.CVLambda
/-- Isotropic class $PBV_\Lambda$ on $T^d$
(Definition 3, `main.tex:162-170`). -/
public abbrev PBVLambda := LambdaVariation.PBVLambda
/-- Standing weight condition $1 < \lambda_1 \le \lambda_2 \le \cdots \to \infty$
(Eq. (1), `main.tex:190-193`). -/
public abbrev IsProperLambdaSeq := LambdaVariation.IsProperLambdaSeq
/-- Harmonic weight sequence $\lambda_n = n$. -/
public abbrev harmonicSeq := LambdaVariation.harmonicSeq
/-- Constant Hardy weight sequence $\lambda_n = 1$. -/
public abbrev hardySeq := LambdaVariation.hardySeq
/-- Class $BV_H$ of bounded harmonic variation on $T^d$. -/
public abbrev BVH := LambdaVariation.BVH
/-- Class $CV_H$ of functions continuous in harmonic variation on $T^d$. -/
public abbrev CVH := LambdaVariation.CVH
/-- Class $PBV_H$ of bounded partial harmonic variation on $T^d$. -/
public abbrev PBVH := LambdaVariation.PBVH
/-- Hardy class $BV$ of bounded total variation on $T^d$. -/
public abbrev BVHardy := LambdaVariation.BVHardy
/-- Hardy class $PBV$ of bounded partial variation on $T^d$. -/
public abbrev PBVHardy := LambdaVariation.PBVHardy
/-- Partial modulus of variation $v_i(n, f)$ in the $i$-th coordinate
(Definition 4, `main.tex:317-325`). -/
public abbrev partialModulusOfVariation := @LambdaVariation.partialModulusOfVariation

end Papers.arxiv_1210_4440

end
end
