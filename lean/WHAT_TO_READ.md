# What to read first

The comments above the compared theorems name all cited external hypotheses and principal mathematical conditions. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

Start with **`RegistryChallenge.lean`** (and the matching definitions block in **`LeeDiam/Defs/All.lean`**): it states all 20 compared results of version 2.10 of the paper using Mathlib's `PartialOrder`, `SimpleGraph`, `IsExposed`, and `segment`, together with the package's definitions of `orderPolytope`, `chainPolytope`, `Band k`, and `Pn n`, with the two cited edge criteria of Theorem 2.1 (`OrderEdgeCriterion` and `ChainEdgeCriterion`) passed explicitly as typed hypotheses rather than Lean axioms.

## Reading order for an audit

1. **`RegistryChallenge.lean` & `LeeDiam/Defs/All.lean`** — verify every mathematical definition (`orderPolytope`, `chainPolytope`, `polyGraph`, `orderDiam`, `chainDiam`, `width`, `LeeConjecture`, `OrderEdgeCriterion`, `ChainEdgeCriterion`, `Band`, `Pn`) and all 20 compared theorem statements against version 2.10 of the paper (`10.5281/zenodo.23968824`).
2. **`LeeDiam/Bridge/Graphs.lean`, `LeeDiam/Bridge/PolytopeHull.lean`, `LeeDiam/Sec1/Vertices.lean`, & `LeeDiam/Sec1/VertexFinite.lean`** — verifies the zero-one convex-hull representations, Stanley's vertex characterizations `order_vertex_iff_ideal` and `chain_vertex_iff_antichain`, equal finite vertex counts, and the graph isomorphisms `idealGraph P ≃g polyGraph (orderPolytope P)` (using `OrderEdgeCriterion P`) and `antichainGraph P ≃g polyGraph (chainPolytope P)` (using `ChainEdgeCriterion P`).
3. **`LeeDiam/Sec2/` (`ComponentPaths.lean`, `Projections.lean`, `Walks.lean`)** — proofs of Lemma 2.2, Proposition 2.3, and Lemma 2.4 (Splits).
4. **`LeeDiam/Sec3/Band.lean`** — proofs of Lemma 3.1, Lemma 3.2 (Interval lemma), and Theorem 3.3 (`diam O(B_k) = k` for `k ≥ 1`).
5. **`LeeDiam/Sec4/` (`Words.lean`, `WalkOps.lean`, `Chain.lean`, `ChainWalks.lean`, `FullWord.lean`, `Tame.lean`, `Junction.lean`, `HalfJunction.lean`, `Comb.lean`, `Merge.lean`)** — proofs of Lemmas 4.2–4.5, 4.8–4.9, and 4.11–4.12, Corollaries 4.6 and 4.10, Definition 4.7, Proposition 4.13, Lemma 4.14, and Theorem 4.1 (`diam C(B_k) ≤ ⌊3(k+1)/4⌋` for `k ≥ 1`).
6. **`LeeDiam/Sec5/Upper.lean`** — proofs of Lemma 5.1 (Pair lemma) and Theorem 1.5 (`diam O(P) ≤ 2 → diam C(P) ≤ 4`).
7. **`LeeDiam/Sec6/` (`Structure.lean`, `Order.lean`, `ChainHelp.lean`, `ChainNbr.lean`, `ChainProp.lean`, `Chain.lean`)** — proofs of Lemmas 6.2–6.5 and 6.8–6.10, Propositions 6.6 and 6.11, Theorem 6.7 (`diam O(P_n) = 2` for `n ≥ 2`), and Theorem 6.13 (for `n ≥ 4`, target antichains `A, B` of Definition 6.1 satisfy `d_C(A, B) = 4` and `diam C(P_n) = 4`).
8. **`LeeDiam/Sec1/Main.lean` & `LeeDiam/Paper/Statements.lean`** — assembly of Theorems 1.3, 1.4, 1.5, and the two-sided disproof of Conjecture 1.1 (`lee_conjecture_fails`).
9. **`PrintAxioms.lean` & `comparator.json`** — prints the axiom dependencies of all 20 compared theorems (none outside `propext`, `Classical.choice`, and `Quot.sound`; `lem_4_14` uses only `propext` and `Quot.sound`) and configures `lake comparator` with `nanoda` (`0.4.32`).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
