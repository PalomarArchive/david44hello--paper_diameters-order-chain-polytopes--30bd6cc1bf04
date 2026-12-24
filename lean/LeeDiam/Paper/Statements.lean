/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import LeeDiam.Defs.All
public import LeeDiam.Sec1.Main

@[expose] public section

namespace LeeDiam

/-- Section 1 (and Stanley 1986): for a finite poset `P`, the vertices of `O(P)` are the indicator vectors of the
ideals. -/
theorem sec1_order_vertices (P : Type) [Fintype P] [PartialOrder P] (v : P → ℝ) :
    HibiLi.IsFace (orderPolytope P) {v} ↔ ∃ I : Set P, IsIdeal I ∧ v = HibiLi.setVector I :=
  sec1_order_vertices_proved P v

/-- Section 1 (and Stanley 1986): for a finite poset `P`, the vertices of `C(P)` are the indicator vectors of the
antichains. -/
theorem sec1_chain_vertices (P : Type) [Fintype P] [PartialOrder P] (v : P → ℝ) :
    HibiLi.IsFace (chainPolytope P) {v} ↔ ∃ A : Set P, IsAntichainSet A ∧ v = HibiLi.setVector A :=
  sec1_chain_vertices_proved P v

/-- Section 1 (and abstract): for a finite poset `P`, `O(P)` and `C(P)` have the same finite number of vertices. -/
theorem sec1_same_vertices (P : Type) [Fintype P] [PartialOrder P] :
    Finite {v : P → ℝ // HibiLi.IsFace (orderPolytope P) {v}} ∧
    Finite {v : P → ℝ // HibiLi.IsFace (chainPolytope P) {v}} ∧
    Nat.card {v : P → ℝ // HibiLi.IsFace (orderPolytope P) {v}} =
      Nat.card {v : P → ℝ // HibiLi.IsFace (chainPolytope P) {v}} :=
  ⟨(sec1_vertices_finite_proved P).1, (sec1_vertices_finite_proved P).2, sec1_same_vertices_proved P⟩

/-- Lemma 2.2 (Components): for ideals `J ⊆ I` and a union `C` of components of `I \ J`, the sets `J ∪ C` and `I \ C`
are ideals. -/
theorem lem_2_2 {P : Type} [PartialOrder P] (I J C : Set P) (hI : IsIdeal I) (hJ : IsIdeal J) (hJI : J ⊆ I)
    (hC : IsCompUnion C (I \ J)) : IsIdeal (J ∪ C) ∧ IsIdeal (I \ C) :=
  lem_2_2_proved I J C hI hJ hJI hC

/-- Lemma 3.1 (comparable-pair characterization): exact characterization of comparable pairs in the band `B_k`. -/
theorem lem_3_1_pairs (k : ℕ) (x y : Band k) :
    x < y ↔
      (x.2 = 0 ∧ y.2 = 1 ∧ (y.1 = x.1 ∨ y.1.val = x.1.val + 1)) ∨
      (x.2 = 1 ∧ y.2 = 2 ∧ (y.1 = x.1 ∨ y.1.val + 1 = x.1.val)) ∨
      (x.2 = 0 ∧ y.2 = 2 ∧ (y.1.val + 1 = x.1.val ∨ y.1 = x.1 ∨ y.1.val = x.1.val + 1)) :=
  lem_3_1_pairs_proved k x y

/-- Lemma 3.2 (Interval lemma): for a connected convex subset `D` of `B_k`, `{i : b_i ∈ D}` is empty or an
interval. -/
theorem lem_3_2 (k : ℕ) (D : Set (Band k)) (hD : IsConnSet D) (hconv : IsConvexSet D) :
    ∀ i j l : Fin k, Band.b i ∈ D → Band.b j ∈ D → i ≤ l → l ≤ j → Band.b l ∈ D :=
  lem_3_2_proved k D hD hconv

/-- Lemma 4.14: arithmetic inequalities and initial values (`g(0) = 0`, `g(1) = 1`) for `g(k) = ⌊3(k+1)/4⌋`. -/
theorem lem_4_14 :
    (∀ p q : ℕ, 3 * (p + 1) / 4 + 3 * (q + 1) / 4 ≤ 3 * (p + q + 1 + 1) / 4) ∧
      (∀ k : ℕ, 2 ≤ k → (k + 1) / 2 + 1 ≤ 3 * (k + 1) / 4) ∧ 3 * (0 + 1) / 4 = 0 ∧ 3 * (1 + 1) / 4 = 1 :=
  lem_4_14_proved

/-- Definition 6.1 (cardinality count) and Lemma 6.2(v): for every `n : ℕ` (extending the paper's `n ≥ 2`), `P_n` is
connected and has `2n² + 5n + 1` elements. -/
theorem lem_6_2_v (n : ℕ) : IsConnPoset (Pn n) ∧ Fintype.card (Pn n) = 2 * n ^ 2 + 5 * n + 1 :=
  ⟨lem_6_2_v_proved n, def_6_1_count_proved n⟩

/-- Theorem 3.3: for every `k ≥ 1`, `diam O(B_k) = k` (conditional on `OrderEdgeCriterion (Band k)`). -/
theorem thm_3_3 (k : ℕ) (hk : 1 ≤ k) (hO : OrderEdgeCriterion (Band k)) : orderDiam (Band k) = k :=
  thm_3_3_proved k hk hO

/-- Lemma 5.1 (Pair lemma): for a finite poset `P`, if `diam O(P) ≤ 2` and `p, q, r` are three distinct pairwise
incomparable elements, then `p, q` have a common lower bound or a common upper bound (conditional on
`OrderEdgeCriterion P`). -/
theorem lem_5_1 (P : Type) [Fintype P] [PartialOrder P] (hO : OrderEdgeCriterion P)
    (h : orderDiam P ≤ 2) (p q r : P) (hpq : p ≠ q)
    (hpq' : ¬ Comp p q) (hrp : r ≠ p) (hrq : r ≠ q) (hr1 : ¬ Comp r p) (hr2 : ¬ Comp r q) :
    (∃ c, c ≤ p ∧ c ≤ q) ∨ (∃ c, p ≤ c ∧ q ≤ c) :=
  lem_5_1_proved P hO h p q r hpq hpq' hrp hrq hr1 hr2

/-- Theorem 6.7: for every `n ≥ 2`, `diam O(P_n) = 2` (conditional on `OrderEdgeCriterion (Pn n)`). -/
theorem thm_6_7 (n : ℕ) (hn : 2 ≤ n) (hO : OrderEdgeCriterion (Pn n)) : orderDiam (Pn n) = 2 :=
  thm_6_7_proved n hn hO

/-- Lemma 2.4 (Splits): for a finite poset `P`, chain distances reduce to splits (with `A ⊆ X`, `B ⊆ Y`) and
`diam C(P)` equals the supremum of split distances (conditional on `ChainEdgeCriterion P`). -/
theorem lem_2_4 (P : Type) [Fintype P] [PartialOrder P] (hC : ChainEdgeCriterion P) :
    (∀ (X Y : Set P) (hX : IsAntichainSet X) (hY : IsAntichainSet Y), ∃ (A B : Set P) (hA : IsAntichainSet A)
      (hB : IsAntichainSet B), A ⊆ X ∧ B ⊆ Y ∧ IsSplit A B (A ∪ B) ∧ dC X Y hX hY ≤ dC A B hA hB) ∧
    chainDiam P = sSup {d | ∃ (A B : Set P) (hA : IsAntichainSet A) (hB : IsAntichainSet B),
      IsSplit A B (A ∪ B) ∧ d = dC A B hA hB} :=
  lem_2_4_proved P hC

/-- Theorem 4.1: for every `k ≥ 1`, `diam C(B_k) ≤ ⌊3(k+1)/4⌋` (conditional on `ChainEdgeCriterion (Band k)`). -/
theorem thm_4_1 (k : ℕ) (hk : 1 ≤ k) (hC : ChainEdgeCriterion (Band k)) :
    chainDiam (Band k) ≤ ((3 * (k + 1) / 4 : ℕ) : ℕ∞) :=
  thm_4_1_proved k hk hC

/-- Theorem 6.13: for every `n ≥ 4`, the target antichains `A, B` of Definition 6.1 satisfy `d_C(A, B) = 4` and
`diam C(P_n) = 4` (conditional on `OrderEdgeCriterion (Pn n)` and `ChainEdgeCriterion (Pn n)`). -/
theorem thm_6_13 (n : ℕ) (hn : 4 ≤ n) (hO : OrderEdgeCriterion (Pn n)) (hC : ChainEdgeCriterion (Pn n)) :
    (∀ (hA : IsAntichainSet (PnSets.tgtA n)) (hB : IsAntichainSet (PnSets.tgtB n)),
      dC (PnSets.tgtA n) (PnSets.tgtB n) hA hB = 4) ∧
      chainDiam (Pn n) = 4 :=
  thm_6_13_proved n hn hO hC

/-- Proposition 2.3 (Components): for a finite poset `P`, distances are bounded by the number of components of the
symmetric difference, exchanging components of `A △ B` in any order gives a walk, and both diameters are at most the
width `w(P)` (conditional on `OrderEdgeCriterion P` and `ChainEdgeCriterion P`). -/
theorem prop_2_3 (P : Type) [Fintype P] [PartialOrder P]
    (hO : OrderEdgeCriterion P) (hC : ChainEdgeCriterion P) :
    (∀ (I J : Set P) (hI : IsIdeal I) (hJ : IsIdeal J), dO I J hI hJ ≤ numComp (symmDiff I J)) ∧
    (∀ (A B : Set P), IsAntichainSet A → IsAntichainSet B → ∀ L : List (Set P), L.Nodup →
      (∀ C, C ∈ L ↔ IsComponent C (symmDiff A B)) → IsWalkFromTo (L.scanl symmDiff A) A B) ∧
    (∀ (A B : Set P) (hA : IsAntichainSet A) (hB : IsAntichainSet B), dC A B hA hB ≤ numComp (symmDiff A B)) ∧
    orderDiam P ≤ width P ∧ chainDiam P ≤ width P :=
  prop_2_3_proved P hO hC

/-- Theorem 1.3: for every `k ≥ 1`, `B_k` is connected, has `3k` elements, `diam O(B_k) = k`, and
`diam C(B_k) ≤ ⌊3(k+1)/4⌋` (conditional on `OrderEdgeCriterion (Band k)` and `ChainEdgeCriterion (Band k)`). -/
theorem thm_1_3 (k : ℕ) (hk : 1 ≤ k) (hO : OrderEdgeCriterion (Band k)) (hC : ChainEdgeCriterion (Band k)) :
    IsConnPoset (Band k) ∧ Fintype.card (Band k) = 3 * k ∧ orderDiam (Band k) = k ∧
      chainDiam (Band k) ≤ ((3 * (k + 1) / 4 : ℕ) : ℕ∞) :=
  thm_1_3_proved k hk hO hC

/-- Theorem 1.3 consequence: assuming `OrderEdgeCriterion (Band k)` and `ChainEdgeCriterion (Band k)` for every
`k : ℕ`, for every `k ≥ 1` the gap satisfies `diam O(B_k) - diam C(B_k) ≥ ⌈(k-3)/4⌉`, the gaps are unbounded along
the connected bands `B_k`, and in particular `B_8` is connected, has 24 elements, and has gap at least 2. -/
theorem thm_1_3_consequence
    (hO : ∀ k : ℕ, OrderEdgeCriterion (Band k)) (hC : ∀ k : ℕ, ChainEdgeCriterion (Band k)) :
    (∀ k : ℕ, 1 ≤ k → ∃ dO dC : ℕ, orderDiam (Band k) = dO ∧ chainDiam (Band k) = dC ∧
      ⌈((k : ℝ) - 3) / 4⌉ ≤ (dO : ℤ) - dC) ∧
    (∀ M : ℕ, ∃ k, 1 ≤ k ∧ IsConnPoset (Band k) ∧
      ∃ dO dC : ℕ, orderDiam (Band k) = dO ∧ chainDiam (Band k) = dC ∧ dC + M ≤ dO) ∧
    (Fintype.card (Band 8) = 24 ∧ IsConnPoset (Band 8) ∧
      ∃ dO dC : ℕ, orderDiam (Band 8) = dO ∧ chainDiam (Band 8) = dC ∧ dC + 2 ≤ dO) :=
  thm_1_3_consequence_proved hO hC

/-- Theorem 1.4: assuming `OrderEdgeCriterion (Pn n)` and `ChainEdgeCriterion (Pn n)` for every `n : ℕ`, for every
`n ≥ 4`, `P_n` is connected, has `2n² + 5n + 1` elements, `diam O(P_n) = 2`, and `diam C(P_n) = 4`; in particular
`P_4` is connected, has 53 elements, and has `diam C(P_4) = diam O(P_4) + 2`. -/
theorem thm_1_4
    (hO : ∀ n : ℕ, OrderEdgeCriterion (Pn n)) (hC : ∀ n : ℕ, ChainEdgeCriterion (Pn n)) :
    (∀ n : ℕ, 4 ≤ n → IsConnPoset (Pn n) ∧ Fintype.card (Pn n) = 2 * n ^ 2 + 5 * n + 1 ∧
      orderDiam (Pn n) = 2 ∧ chainDiam (Pn n) = 4) ∧
    Fintype.card (Pn 4) = 53 ∧ chainDiam (Pn 4) = orderDiam (Pn 4) + 2 :=
  thm_1_4_proved hO hC

/-- Theorem 1.5: for every finite poset `P`, if `diam O(P) ≤ 2` then `diam C(P) ≤ 4`
(conditional on `OrderEdgeCriterion P` and `ChainEdgeCriterion P`). -/
theorem thm_1_5 (P : Type) [Fintype P] [PartialOrder P]
    (hO : OrderEdgeCriterion P) (hC : ChainEdgeCriterion P)
    (h : orderDiam P ≤ 2) : chainDiam P ≤ 4 :=
  thm_1_5_proved P hO hC h

/-- Section 1 (disproof of Conjecture 1.1 in both directions on connected posets): conditional on
`OrderEdgeCriterion` and `ChainEdgeCriterion` for the two finite witnesses `Band 8` and `Pn 4`. -/
theorem lee_conjecture_fails
    (hOB8 : OrderEdgeCriterion (Band 8)) (hCB8 : ChainEdgeCriterion (Band 8))
    (hOP4 : OrderEdgeCriterion (Pn 4)) (hCP4 : ChainEdgeCriterion (Pn 4)) :
    ¬ LeeConjecture ∧
    (∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P) (dO dC : ℕ),
      IsConnPoset P ∧ orderDiam P = dO ∧ chainDiam P = dC ∧ dC + 1 < dO) ∧
    (∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P) (dO dC : ℕ),
      IsConnPoset P ∧ orderDiam P = dO ∧ chainDiam P = dC ∧ dO + 1 < dC) :=
  lee_conjecture_fails_proved hOB8 hCB8 hOP4 hCP4

end LeeDiam
