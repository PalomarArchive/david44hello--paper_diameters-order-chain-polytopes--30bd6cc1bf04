<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; no custom axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | the proof assistant's own kernel checked every proof | passed |
| nanoda | an independent proof checker checked the exported proofs | passed |
| Comparator | the 20 selected solution theorem statements match their counterparts in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_diameters-order-chain-polytopes/
<!-- LIVE-LINKS-END -->

# Diameters of the order and chain polytopes of a connected poset

Theorem numbers as in version 2.10 of the paper.

Edition: version 2.10 (November 4, 2026; Zenodo DOI `10.5281/zenodo.23968824`).

The paper's links are on the [front page of this repository](https://github.com/david44hello/paper_diameters-order-chain-polytopes).

Lean 4 source: https://github.com/david44hello/paper_diameters-order-chain-polytopes/tree/main/lean (20 statements compared in `RegistryChallenge.lean` with `lake comparator` using `nanoda` 0.4.32).

This minimal package contains **20 compared statements** in `RegistryChallenge.lean` (checked with `lake comparator` using `nanoda` 0.4.32). Of these 20 statements — covering the disproof of Lee's conjecture in both directions (`Conjecture 1.1`), Theorems 1.3, 1.4, and 1.5, Proposition 2.3, Lemmas 2.2, 2.4, 3.1, 3.2, 4.14, 5.1, and 6.2(v), Theorems 3.3, 4.1, 6.7, and 6.13, and Stanley's vertex characterizations — **8 are proved without cited external inputs** from Lean's standard axioms, and **12 take explicit typed inputs** encoding the two halves of the paper's cited edge-adjacency criterion (Theorem 2.1: `OrderEdgeCriterion` and `ChainEdgeCriterion`, taken from the cited literature rather than proved here), with **no custom axioms** and **no new mathematical result of this paper assumed**. The Lean footnote in the frozen version 2.10 paper points to an earlier archive that takes Theorem 2.1 as given; this separate minimal 20-statement package expresses both cited edge criteria as explicit theorem inputs.

## What is proved and what is assumed

This minimal package formalizes and proves **20 compared statements** in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`), covering every main theorem and core structural result of version 2.10 of the paper, with **no custom axioms**, **no new mathematical result of this paper assumed**, and **no proof holes** in the library or solution. The compared theorem proofs use no axioms outside Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`; `lem_4_14` uses only `propext` and `Quot.sound`).

- **8 statements take no cited external inputs**: `sec1_order_vertices`, `sec1_chain_vertices`, `sec1_same_vertices`, `lem_2_2`, `lem_3_1_pairs`, `lem_3_2`, `lem_4_14`, and `lem_6_2_v` (combining Lemma 6.2(v) and the cardinality formula `2n² + 5n + 1` following Definition 6.1, proved for all `n : ℕ`, extending the paper's `n ≥ 2`).
- **12 statements take explicit typed inputs** encoding the two halves of Theorem 2.1 of the paper (explicitly formulated in `LeeDiam/Defs/All.lean` and passed as theorem parameters rather than declared as Lean axioms; their validity is taken from the cited refereed literature and is not proved in this package):
  1. **`OrderEdgeCriterion P`** (`LeeDiam/Defs/All.lean`): for a finite poset `P`, two distinct ideals `I ≠ J` give an edge of the order polytope `O(P)` if and only if, up to swapping, `I ⊆ J` and `J \ I` is connected in the comparability graph of `P` (Ikebe and Tamura 1995; Hibi and Li 2019; restated in Hibi, Li, Sahara, and Shikama 2017, Lemma 1.1(a), and Lee 2026, Theorem 4).
  2. **`ChainEdgeCriterion P`** (`LeeDiam/Defs/All.lean`): for a finite poset `P`, two distinct antichains `A ≠ B` give an edge of the chain polytope `C(P)` if and only if `A △ B` is connected in the comparability graph of `P` (Chvátal 1975 for stable-set polytopes together with Stanley 1986; restated in Hibi, Li, Sahara, and Shikama 2017, Lemma 1.1(b), and Lee 2026, Theorem 4).

See `RegistryChallenge.lean`, [WHAT_TO_READ.md](WHAT_TO_READ.md), and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the full parameter hypotheses and mapping to version 2.10.

| Lean declaration | Paper result (version 2.10) | Cited external inputs |
|---|---|---|
| `LeeDiam.sec1_order_vertices` | Section 1 (for finite `P`, vertices of `O(P)` are indicator vectors of ideals; Stanley 1986) | none |
| `LeeDiam.sec1_chain_vertices` | Section 1 (for finite `P`, vertices of `C(P)` are indicator vectors of antichains; Stanley 1986) | none |
| `LeeDiam.sec1_same_vertices` | Section 1 / Abstract (for finite `P`, `O(P)` and `C(P)` have the same finite vertex count) | none |
| `LeeDiam.lem_2_2` | Lemma 2.2 (Components: for ideals `J ⊆ I` and a union `C` of components of `I \ J`, both `J ∪ C` and `I \ C` are ideals) | none |
| `LeeDiam.lem_3_1_pairs` | Lemma 3.1 (comparable-pair characterization in `B_k`) | none |
| `LeeDiam.lem_3_2` | Lemma 3.2 (Interval lemma: for connected convex `D ⊆ B_k`, `{i : b_i ∈ D}` is empty or an interval) | none |
| `LeeDiam.lem_4_14` | Lemma 4.14 (arithmetic inequalities and initial values `g(0)=0, g(1)=1` for `g(k) = ⌊3(k+1)/4⌋`) | none |
| `LeeDiam.lem_6_2_v` | Definition 6.1 (count) and Lemma 6.2(v) (for all `n : ℕ`, `P_n` is connected and `card(P_n) = 2n² + 5n + 1`) | none |
| `LeeDiam.thm_3_3` | Theorem 3.3 (`diam O(B_k) = k` for `k ≥ 1`) | `OrderEdgeCriterion (Band k)` |
| `LeeDiam.lem_5_1` | Lemma 5.1 (Pair lemma: for finite `P` with `diam O(P) ≤ 2` and three distinct pairwise incomparable `p, q, r`, `p, q` share a lower or upper bound) | `OrderEdgeCriterion P` |
| `LeeDiam.thm_6_7` | Theorem 6.7 (`diam O(P_n) = 2` for `n ≥ 2`) | `OrderEdgeCriterion (Pn n)` |
| `LeeDiam.lem_2_4` | Lemma 2.4 (Splits: for finite `P`, chain distances reduce to splits with `A ⊆ X, B ⊆ Y` and `diam C(P)` is the supremum over splits) | `ChainEdgeCriterion P` |
| `LeeDiam.thm_4_1` | Theorem 4.1 (`diam C(B_k) ≤ ⌊3(k+1)/4⌋` for `k ≥ 1`) | `ChainEdgeCriterion (Band k)` |
| `LeeDiam.thm_6_13` | Theorem 6.13 (for `n ≥ 4`, target antichains `A, B` of Def. 6.1 satisfy `d_C(A, B) = 4` and `diam C(P_n) = 4`) | `OrderEdgeCriterion (Pn n)`, `ChainEdgeCriterion (Pn n)` |
| `LeeDiam.prop_2_3` | Proposition 2.3 (for finite `P`, component distance bounds, component-exchange walks, and `diam O(P), diam C(P) ≤ w(P)`) | `OrderEdgeCriterion P`, `ChainEdgeCriterion P` |
| `LeeDiam.thm_1_3` | Theorem 1.3 (for `k ≥ 1`, `B_k` is connected, has `3k` elements, `diam O = k`, `diam C ≤ ⌊3(k+1)/4⌋`) | `OrderEdgeCriterion (Band k)`, `ChainEdgeCriterion (Band k)` |
| `LeeDiam.thm_1_3_consequence` | Theorem 1.3 consequence (for `k ≥ 1`, `diam O(B_k) - diam C(B_k) ≥ ⌈(k-3)/4⌉`, unbounded along connected `B_k`; `B_8` is connected, 24 elements, gap `≥ 2`) | `∀ k, OrderEdgeCriterion (Band k)`, `∀ k, ChainEdgeCriterion (Band k)` |
| `LeeDiam.thm_1_4` | Theorem 1.4 (for `n ≥ 4`, `P_n` is connected, `2n² + 5n + 1` elements, `diam O = 2`, `diam C = 4`; `P_4` is connected, 53 elements, gap `2`) | `∀ n, OrderEdgeCriterion (Pn n)`, `∀ n, ChainEdgeCriterion (Pn n)` |
| `LeeDiam.thm_1_5` | Theorem 1.5 (for finite `P`, `diam O(P) ≤ 2 → diam C(P) ≤ 4`) | `OrderEdgeCriterion P`, `ChainEdgeCriterion P` |
| `LeeDiam.lee_conjecture_fails` | Section 1 / Conjecture 1.1 (disproof of Lee's conjecture in both directions on connected posets) | `OrderEdgeCriterion` & `ChainEdgeCriterion` on `Band 8` and `Pn 4` |

**Scope of library coverage and comparison:** Other background facts from the paper (such as Lee's computer search, disjoint-union remarks, equality of edge counts, and the expanded-version bound `⌊2k/3⌋ + 1`), the two open questions of Section 7, and illustrative figure/remark captions are outside the 20 compared statements. The library `LeeDiam/` also contains Lean proofs of the intermediate results of Sections 4 and 6 (Lemmas 4.2–4.5, 4.8–4.9, and 4.11–4.12, Corollaries 4.6 and 4.10, Definition 4.7, Proposition 4.13, Lemmas 6.2–6.5 and 6.8–6.10, and Propositions 6.6 and 6.11) with zero proof holes. The Lake build checks the entire library; Comparator compares the 20 selected theorem statements in `RegistryChallenge.lean`, and `nanoda` checks the exported proofs of those 20 theorems and their dependencies.

## How to verify

1. Install Lean's toolchain manager `elan` (<https://lean-lang.org/install/>), Git, and `lake comparator`.
2. In this `lean/` directory, run:

       lake --no-cache build && lake env lean PrintAxioms.lean && lake comparator --config=comparator.json

   Expected output: `lake build` succeeds with zero errors, `PrintAxioms.lean` reports no axioms outside Lean's three standard axioms for all 20 compared statements, and `lake comparator` finishes with `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
