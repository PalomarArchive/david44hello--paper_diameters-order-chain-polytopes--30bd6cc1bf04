/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import LeeDiam.Defs.All
public import LeeDiam.Sec1.VertexFinite
public import LeeDiam.Sec1.Vertices
public import LeeDiam.Sec2.Walks
public import LeeDiam.Sec3.Band
public import LeeDiam.Sec4.Chain
public import LeeDiam.Sec5.Upper
public import LeeDiam.Sec6.Structure
public import LeeDiam.Sec6.Order
public import LeeDiam.Sec6.Chain

@[expose] public section

namespace LeeDiam

open Finset

theorem S1.band_card (k : ℕ) : Fintype.card (Band k) = 3 * k := by
  show Fintype.card (Fin k × Fin 3) = 3 * k
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

theorem S1.band_chain_nat (k : ℕ) (hk : 1 ≤ k) (hC : ChainEdgeCriterion (Band k)) :
    ∃ d : ℕ, chainDiam (Band k) = d ∧ 4 * d ≤ 3 * (k + 1) := by
  have h := thm_4_1_proved k hk hC
  have hne : chainDiam (Band k) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) h
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.1 hne
  refine ⟨d, hd.symm, ?_⟩
  rw [← hd] at h
  have hdm : d ≤ 3 * (k + 1) / 4 := ENat.natCast_le_natCast.1 h
  omega

theorem S1.band_gap (k : ℕ) (hk : 1 ≤ k)
    (hO : OrderEdgeCriterion (Band k)) (hC : ChainEdgeCriterion (Band k)) :
    ∃ dO dC : ℕ, orderDiam (Band k) = dO ∧ chainDiam (Band k) = dC ∧
      ⌈((k : ℝ) - 3) / 4⌉ ≤ (dO : ℤ) - dC := by
  obtain ⟨d, hd, h4⟩ := S1.band_chain_nat k hk hC
  refine ⟨k, d, thm_3_3_proved k hk hO, hd, ?_⟩
  rw [Int.ceil_le]
  have h4' : (4 * d : ℝ) ≤ 3 * (k + 1) := by exact_mod_cast h4
  push_cast
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  linarith

theorem sec1_vertices_finite_proved (P : Type) [Fintype P] [PartialOrder P] :
    Finite {v : P → ℝ // HibiLi.IsFace (orderPolytope P) {v}} ∧
      Finite {v : P → ℝ // HibiLi.IsFace (chainPolytope P) {v}} :=
  polytope_vertices_finite P

theorem thm_1_3_proved (k : ℕ) (hk : 1 ≤ k)
    (hO : OrderEdgeCriterion (Band k)) (hC : ChainEdgeCriterion (Band k)) :
    IsConnPoset (Band k) ∧ Fintype.card (Band k) = 3 * k ∧ orderDiam (Band k) = k ∧
      chainDiam (Band k) ≤ ((3 * (k + 1) / 4 : ℕ) : ℕ∞) :=
  ⟨(lem_3_1_consequences_proved k).2.2.1 hk, S1.band_card k, thm_3_3_proved k hk hO, thm_4_1_proved k hk hC⟩

theorem thm_1_3_consequence_proved
    (hO : ∀ k : ℕ, OrderEdgeCriterion (Band k)) (hC : ∀ k : ℕ, ChainEdgeCriterion (Band k)) :
    (∀ k : ℕ, 1 ≤ k → ∃ dO dC : ℕ, orderDiam (Band k) = dO ∧ chainDiam (Band k) = dC ∧
      ⌈((k : ℝ) - 3) / 4⌉ ≤ (dO : ℤ) - dC) ∧
    (∀ M : ℕ, ∃ k, 1 ≤ k ∧ IsConnPoset (Band k) ∧
      ∃ dO dC : ℕ, orderDiam (Band k) = dO ∧ chainDiam (Band k) = dC ∧ dC + M ≤ dO) ∧
    (Fintype.card (Band 8) = 24 ∧ IsConnPoset (Band 8) ∧
      ∃ dO dC : ℕ, orderDiam (Band 8) = dO ∧ chainDiam (Band 8) = dC ∧ dC + 2 ≤ dO) := by
  refine ⟨fun k hk => S1.band_gap k hk (hO k) (hC k), fun M => ?_, ?_⟩
  · obtain ⟨d, hd, h4⟩ := S1.band_chain_nat (4 * M + 4) (by omega) (hC (4 * M + 4))
    exact ⟨4 * M + 4, by omega, (lem_3_1_consequences_proved _).2.2.1 (by omega), 4 * M + 4, d,
      thm_3_3_proved _ (by omega) (hO _), hd, by omega⟩
  · obtain ⟨d, hd, h4⟩ := S1.band_chain_nat 8 (by norm_num) (hC 8)
    exact ⟨(S1.band_card 8).trans (by norm_num), (lem_3_1_consequences_proved 8).2.2.1 (by norm_num), 8, d,
      thm_3_3_proved 8 (by norm_num) (hO 8), hd, by omega⟩

theorem thm_1_4_proved
    (hO : ∀ n : ℕ, OrderEdgeCriterion (Pn n)) (hC : ∀ n : ℕ, ChainEdgeCriterion (Pn n)) :
    (∀ n : ℕ, 4 ≤ n → IsConnPoset (Pn n) ∧ Fintype.card (Pn n) = 2 * n ^ 2 + 5 * n + 1 ∧
      orderDiam (Pn n) = 2 ∧ chainDiam (Pn n) = 4) ∧
    Fintype.card (Pn 4) = 53 ∧ chainDiam (Pn 4) = orderDiam (Pn 4) + 2 := by
  refine ⟨fun n hn => ⟨lem_6_2_v_proved n, def_6_1_count_proved n, thm_6_7_proved n (by omega) (hO n),
    (thm_6_13_proved n hn (hO n) (hC n)).2⟩, (def_6_1_count_proved 4).trans (by norm_num), ?_⟩
  rw [thm_6_7_proved 4 (by norm_num) (hO 4), (thm_6_13_proved 4 le_rfl (hO 4) (hC 4)).2]
  norm_num

theorem lee_conjecture_fails_proved
    (hOB8 : OrderEdgeCriterion (Band 8)) (hCB8 : ChainEdgeCriterion (Band 8))
    (hOP4 : OrderEdgeCriterion (Pn 4)) (hCP4 : ChainEdgeCriterion (Pn 4)) :
    ¬ LeeConjecture ∧
    (∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P) (dO dC : ℕ),
      IsConnPoset P ∧ orderDiam P = dO ∧ chainDiam P = dC ∧ dC + 1 < dO) ∧
    (∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P) (dO dC : ℕ),
      IsConnPoset P ∧ orderDiam P = dO ∧ chainDiam P = dC ∧ dO + 1 < dC) := by
  obtain ⟨d, hd, h4⟩ := S1.band_chain_nat 8 (by norm_num) hCB8
  have hB8 : orderDiam (Band 8) = ((8 : ℕ) : ℕ∞) := thm_3_3_proved 8 (by norm_num) hOB8
  have hcB := (lem_3_1_consequences_proved 8).2.2.1 (by norm_num)
  refine ⟨fun hLee => ?_, ⟨Band 8, inferInstance, inferInstance, 8, d, hcB, hB8, hd, by omega⟩,
    ⟨Pn 4, inferInstance, inferInstance, 2, 4, lem_6_2_v_proved 4,
      by simpa using thm_6_7_proved 4 (by norm_num) hOP4,
      by simpa using (thm_6_13_proved 4 le_rfl hOP4 hCP4).2, by norm_num⟩⟩
  have h1 := (hLee (Band 8) hcB).1
  rw [hB8, hd] at h1
  have h1' : 8 ≤ d + 1 := by exact_mod_cast h1
  omega

end LeeDiam
