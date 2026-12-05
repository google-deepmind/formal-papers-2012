module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afonso S. Bandeira, Edgar Dobriban, Dustin
   G. Mixon, William F. Sawin, "Certifying the restricted isometry property is hard",
   arXiv:1204.1580 (v2), https://arxiv.org/abs/1204.1580, DOI:
   https://doi.org/10.1109/TIT.2013.2248414. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import «Papers».arxiv_1204_1580.BinaryArithPolyTime
public import «Papers».arxiv_1204_1580.BinaryGcdPolyTime
public import «Papers».arxiv_1204_1580.BinaryListPolyTime
public import «Papers».arxiv_1204_1580.Defs
public import «Papers».arxiv_1204_1580.DyadicRationalPolyTime
public import «Papers».arxiv_1204_1580.OneInThreeSATSpark
public import «Papers».arxiv_1204_1580.PolyTimeReduction
public import «Papers».arxiv_1204_1580.SparkHardness
public import «Papers».arxiv_1204_1580.SpectralBound
public import «Papers».arxiv_1204_1580.VandermondeSpark

/-!
# Main Entrypoint for Bandeira–Dobriban–Mixon–Sawin (`arXiv:1204.1580v2`)

Aggregates and exposes the main results of Afonso S. Bandeira, Edgar Dobriban, Dustin G. Mixon,
and William F. Sawin, *Certifying the Restricted Isometry Property is Hard* (`arXiv:1204.1580v2`,
`rip_np_hard.tex`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **`Definition 1`**: `HasPaperRIP` and `hasPaperRIP_iff_isRestrictedIsometry`.
- **`Problem 2`**: `RIPInstance` and `ripLanguage`.
- **`Problem 3`**: `SparkInstance`, `sparkLanguage`,
  `mem_sparkLanguage_iff_spark_le`, `boundedSparkLanguage`, `sparkLanguage_isNPHard`, and
  `boundedSparkLanguage_isNPHard`.
- **`Theorem 4`**: `sparkToRIP`, `sparkToRIP_mem_iff`,
  `computableInPolyTime_sparkToRIP`, `polyTimeManyOneReducible_boundedSpark_rip_compl`, and
  `ripLanguage_compl_isNPHard`.

## Main declarations

- `Papers.arxiv_1204_1580.main_theorem`

## Source correspondence

- `rip_np_hard.tex`:
  - `\label{defn.rip}` (`Definition 1`), `\label{prob.rip}` (`Problem 2`),
    `\label{prob.spark}` (`Problem 3`), `\label{thm.rip}` (`Theorem 4`).
-/

@[expose] public section

namespace Papers.arxiv_1204_1580

open Computability

/-- Summary theorem combining the main results of Bandeira, Dobriban, Mixon, and Sawin
(`arXiv:1204.1580v2`, `Definition 1`, `Problem 2`, `Problem 3`, and `Theorem 4`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. For every polynomial `p : Polynomial ℕ`, `sparkToRIP p` gives a deterministic polynomial-time
   Karp reduction from `boundedSparkLanguage p` (`Problem 3`) to `(ripLanguage)ᶜ` (`Problem 2`).
2. `boundedSparkLanguage Polynomial.X` and `sparkLanguage` (`Problem 3`) are $\mathrm{NP}$-hard.
3. `(ripLanguage)ᶜ` (`Problem 2`, `Theorem 4`) is $\mathrm{NP}$-hard.
4. Both `boundedSparkLanguage Polynomial.X` and `(ripLanguage)ᶜ` admit concrete yes- and
   no-instances. -/
theorem main_theorem :
    (∀ p : Polynomial ℕ,
      PolyTimeManyOneReducible encodeSparkInstance encodeRIPInstance
        (boundedSparkLanguage p) (ripLanguage)ᶜ) ∧
    IsNPHard encodeSparkInstance (boundedSparkLanguage Polynomial.X) ∧
    IsNPHard encodeSparkInstance sparkLanguage ∧
    IsNPHard encodeRIPInstance (ripLanguage)ᶜ ∧
    ((yesSparkInstance ∈ boundedSparkLanguage Polynomial.X ∧
        noSparkInstance ∉ boundedSparkLanguage Polynomial.X) ∧
      (sparkToRIP Polynomial.X yesSparkInstance ∈ (ripLanguage)ᶜ ∧
        sparkToRIP Polynomial.X noSparkInstance ∉ (ripLanguage)ᶜ)) :=
  ⟨polyTimeManyOneReducible_boundedSpark_rip_compl,
   boundedSparkLanguage_isNPHard (fun x ↦ by simp),
   sparkLanguage_isNPHard,
   ripLanguage_compl_isNPHard,
   boundedSpark_rip_witness_separation⟩

end Papers.arxiv_1204_1580
