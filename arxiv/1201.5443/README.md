# Dynamic Session Key Exchange Method Using Two S-Boxes (`arXiv:1201.5443`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Dynamic Session Key Exchange Method using Two S-Boxes*
- **Author(s)**: Sohail Abid, Shahid Abid
- **Copyright**: Copyright © 2012 Sohail Abid, Shahid Abid (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1201.5443 (`arXiv:1201.5443v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the algebraic constructions, worked example, protocol correctness, and
mathematical security analysis of Sohail Abid and Shahid Abid, *Dynamic Session Key Exchange
Method Using Two S-Boxes* (`arXiv:1201.5443`), proved
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and building on
canonical `Mathlib` and `Cslib` cryptographic interfaces
(`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, `PerfectlySecret`, `perfectlySecret_keySpace_ge`).

Every sound definition, algebraic property, worked-example calculation, and operational
correctness claim in Sections 1–3 is formalized and proved. In addition, the formalization
establishes exact counterexamples and refutations for the Section 3 security claims (Cases I–III)
and documents two arithmetic discrepancies in the Section 2 worked-example table; see
`## Section 3 Security Refutations` and `## Formalization Notes` below. Sections 4–5 consist of prose
discussion of network application areas and conclusions with no additional mathematical claims.

## Section 3 Security Refutations

- **Claim 3.2** (`arXiv:1201.5443`, Section 3.2, Case II): disproved by `Papers.arxiv_1201_5443.not_perfectlySecret_caseII` (non-existence of perfect secrecy for every `2 ≤ k ≤ 6` and every Layer-3 distribution, with Shannon key-space proof `Papers.arxiv_1201_5443.not_perfectlySecret_caseII_shannon` for `k ∈ {4, 5}` and non-vacuity witness `Papers.arxiv_1201_5443.caseII_refutation_nonvacuous`), `Papers.arxiv_1201_5443.caseII_corner_unique_recovery` (single-ciphertext full recovery on all four `S2` corners), `Papers.arxiv_1201_5443.caseII_compatibleOffsets_card_eq` (exact candidate counts: `≤ 9/16` for `k = 4`, `≤ 4/25` for `k = 5`, `4/9` for `0x3b`, `6/9` for `0x4c`), and `Papers.arxiv_1201_5443.caseII_two_ciphertext_total_break` (two-ciphertext total break on every `k × k` subbox); see `## Formalization Notes`.
- **Claim 3.1** (`arXiv:1201.5443`, Section 3.1, Case I): disproved for long-term parameter isolation by `Papers.arxiv_1201_5443.caseI_recover_p_and_n_mod_q` (exact recovery of `(p mod q, n mod q)` from any single `k × k` subbox over any odd modulus `q`), `Papers.arxiv_1201_5443.caseI_recovers_all_linear_rows`, `Papers.arxiv_1201_5443.caseI_recovers_full_s1Box`, `Papers.arxiv_1201_5443.caseI_wraparound_recovers_modulus`, and `Papers.arxiv_1201_5443.paperExample_caseI_recovers_p_q_n` (recovering `P = 5, Q = 29, n = 3` from the paper's `3 × 3` subbox); see `## Formalization Notes`.
- **Claim 3.3** (`arXiv:1201.5443`, Section 3.3, Case III & zero-layer secrecy): refuted by `Papers.arxiv_1201_5443.two_ciphertexts_reveal_displacement`, `Papers.arxiv_1201_5443.not_perfectlySecret_twoMessage_of_pure`, `Papers.arxiv_1201_5443.zero_layer_spanning_recovers_layer3`, `Papers.arxiv_1201_5443.caseIII_layer3_reveals_exact_coords`, and `Papers.arxiv_1201_5443.caseIII_layer1_bounds_keyspace`; see `## Formalization Notes`.
Downstream results not formalized (depend on refuted Section 3 security claims): None (Sections 4–5 contain prose application discussion and conclusions without further mathematical claims).

## Formalization Notes

1. **Section 2 worked-example arithmetic discrepancies (`arXiv:1201.5443`, Section 2, Figure 2)**:
   - In Section 2, the source evaluates `S133 = P × 5 - n mod Q` for `P = 5, Q = 29, n = 3` as `21`, and carries `21` into Figure 2, the `3 × 3` subbox, and the Section 3.1 example. Under the stated formula, `5 * 5 - 3 = 22 (mod 29)`, verified together with `22 ≠ 21` in `ZMod 29` by `Papers.arxiv_1201_5443.paperExample_s133_eq_22_ne_21`.
   - In Section 2, the source correctly reduces `S135 = 5 × 7 - 3 mod 29 = 32 = 3`, but prints the unreduced integer `32` in Figure 2 and the `3 × 3` subbox. `Papers.arxiv_1201_5443.paperExample_s135_eq_3` confirms `s1Box 5 29 3 3 5 = (3 : ZMod 29)`. Using the corrected values `22` and `3`, the paper's chosen `3 × 3` subbox `[[17, 20, 23], [22, 27, 3], [7, 8, 9]]` remains duplicate-free (`Papers.arxiv_1201_5443.paperExample_s1Subbox_injective`), and the Section 3.1 exchange maps `22 ↔ 0x4c` (`paperExample_encode_22`, `paperExample_decode_4c`).
2. **Repeated entries in `S1` for large primes (`arXiv:1201.5443`, Section 2)**:
   - Section 2 observes that Figure 2 (`Q = 29`) has repeated numbers and notes that taking large primes `P, Q` reduces repetitions. Formally, any `Q < 36` forces collisions by Pigeonhole (`Papers.arxiv_1201_5443.s1Box_not_injective_of_lt_36`). Moreover, for every `n ≤ 7` and arbitrary `P, Q` (however large), the full `6 × 6` box `S1(P, Q, n)` always repeats `S1(0, 0) = P mod Q` (at `(1, 0)` for `n = 0`, at `(0, 1)` for `n = 1`, and at `(4, n - 2)` for `2 ≤ n ≤ 7`), proved by `Papers.arxiv_1201_5443.s1Box_not_injective_of_le_seven`. This threshold is sharp: at `n = 8` with primes `P = 17, Q = 89`, all 36 entries of `S1(17, 89, 8)` are pairwise distinct (`Papers.arxiv_1201_5443.s1Box_17_89_8_injective`).
3. **Section 3 security analysis discrepancies (`arXiv:1201.5443`, Section 3)**:
   - The protocol's operational correctness (`decode (encode m) = m`) holds unconditionally whenever the chosen `S1` subbox is duplicate-free (`Papers.arxiv_1201_5443.dskeDecrypt_dskeEncrypt`, `Papers.arxiv_1201_5443.dskeExecution_correct`), relying on the injectivity of the public box `S2` (`Papers.arxiv_1201_5443.s2Box_injective`).
   - However, because `S2` is public and injective and contiguous `k × k` subboxes have only `(7 - k) ^ 2` possible offsets, Case II cannot achieve information-theoretic perfect secrecy under any distribution on the `S2` subbox (`not_perfectlySecret_caseII`), admits single-ciphertext full key recovery at all four corners of `S2` (`caseII_corner_unique_recovery`), and admits two-ciphertext total recovery on every `k × k` subbox (`caseII_two_ciphertext_total_break`). As a sharp positive counterpart for `k = 3`, the central byte `0x5c = S2(2, 2)` is consistent with all 9 local positions across compatible `3 × 3` subboxes (`Papers.arxiv_1201_5443.caseII_interior_5c_full_ambiguity`).
   - Under Case I, the linear structure of Rows 1–5 of `S1` allows algebraic extraction of `(P mod Q, n mod Q)` from any single `k × k` (`3 ≤ k ≤ 6`) subbox (`caseI_recover_p_and_n_mod_q`), and modular wrap-around recovers `Q` itself (`caseI_wraparound_recovers_modulus`, `paperExample_caseI_recovers_p_q_n`), so the long-term parameters `(P, Q, n)` are not isolated from a compromised session subbox.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-1201.5443/Defs.lean` | `ValidBoxSize`, `SubboxOffset`, `s2Box`, `s1Box`, `s1Subbox`, `s2Subbox`, `SessionConfig`, `KeyAlphabet`, `SessionOutcome`, `decodeS2GlobalPos?`, `decodeS2Pos?`, `encodeKey?`, `decodeKey?` |
| `Papers/arxiv-1201.5443/BoxStructure.lean` | `S2` injectivity, row-wise injectivity of `S1` Rows 1–5, Pigeonhole & `n ≤ 7` collision bounds, `n = 8` duplicate-free prime witness, `SessionConfig` non-vacuity for `k ∈ {3, 4, 5}` |
| `Papers/arxiv-1201.5443/WorkedExample.lean` | Entry-by-entry verification of `S1(5, 29, 3)`, arithmetic discrepancy proofs (`S133`, `S135`), `paperExampleConfig`, and exchanges `17 ↔ 0x3b`, `22 ↔ 0x4c` |
| `Papers/arxiv-1201.5443/Protocol.lean` | `keyAlphabetPosEquiv`, total `dskeEncrypt`/`dskeDecrypt`, `dskeCaseIIScheme` (`Cslib` `EncScheme`), `twoMessageScheme`, and `dskeExecution_correct` |
| `Papers/arxiv-1201.5443/SecurityAnalysis.lean` | Zero-layer displacement & spanning recovery, Case II perfect-secrecy & candidate-count refutations + sharpness, Case I algebraic parameter & modulus recovery, Case III bounds |
| `Papers/arxiv-1201.5443.lean` | Public umbrella re-exporting all five modules |

## Main Results

| Source reference | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Section 1, Fig. 1a–1c | `s2Box`, `s2Box_injective`, `s2Subbox_injective` | Proved |
| Section 2, Fig. 2 | `s1Box`, `s1Box_row1_injective`–`s1Box_row5_injective`, `paperExample_row0`–`paperExample_row5` | Proved (with notes on `S133`, `S135`) |
| Section 2, `S133` & `S135` | `paperExample_s133_eq_22_ne_21`, `paperExample_s135_eq_3` | Discrepancy proved |
| Section 2, collisions | `s1Box_not_injective_of_lt_36`, `s1Box_not_injective_of_le_seven`, `s1Box_17_89_8_injective`, `exists_sessionConfig_of_validBoxSize` | Proved |
| Section 2–3, protocol correctness | `decodeKey?_of_encodeKey?_eq_some`, `encodeKey?_of_decodeKey?_eq_some`, `dskeDecrypt_dskeEncrypt`, `dskeCaseIIScheme`, `dskeExecution_correct`, `paperExample_encode_17`, `paperExample_decode_3b` | Proved |
| Section 3.1, Case I | `caseI_recover_p_and_n_mod_q`, `caseI_recovers_all_linear_rows`, `caseI_recovers_full_s1Box`, `caseI_wraparound_recovers_modulus`, `paperExample_caseI_recovers_p_q_n` | Refuted / analyzed |
| Section 3.2, Case II | `not_perfectlySecret_caseII`, `not_perfectlySecret_caseII_shannon`, `caseII_corner_unique_recovery`, `caseII_compatibleOffsets_card_eq`, `caseII_two_ciphertext_total_break`, `caseII_interior_5c_full_ambiguity`, `caseII_refutation_nonvacuous` | Refuted (sharp) |
| Section 3.3, Case III & 0-layer | `two_ciphertexts_reveal_displacement`, `zero_layer_spanning_recovers_layer3`, `not_perfectlySecret_twoMessage_of_pure`, `caseIII_layer3_reveals_exact_coords`, `caseIII_layer1_bounds_keyspace` | Refuted / analyzed |
