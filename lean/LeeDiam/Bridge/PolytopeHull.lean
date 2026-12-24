/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import LeeDiam.Defs.All

/-
LeeDiam/Bridge/PolytopeHull.lean — convex-hull representation of `orderPolytope` and `chainPolytope`
by their zero-one vectors, plus the upper-set / antichain bijection used in Section 1.
Author: Dave Goel.
Copyright (C) Dave Goel 2026--now.
-/

@[expose] public section

namespace HibiLi

open MeasureTheory Set

section Convexity

/-- Order-preserving order polytope `{v ∈ [0,1]^P : v_p ≤ v_q whenever p ≤ q}`. -/
def orderPolytope (P : Type*) [PartialOrder P] : Set (P → ℝ) :=
  {v | (∀ p, 0 ≤ v p ∧ v p ≤ 1) ∧ ∀ p q, p ≤ q → v p ≤ v q}

theorem orderPolytope_convex (P : Type*) [Fintype P] [PartialOrder P] :
    Convex ℝ (orderPolytope P) := by
  intro x hx y hy aa bb haa hbb hab
  constructor
  · intro pp
    change 0 ≤ aa * x pp + bb * y pp ∧ aa * x pp + bb * y pp ≤ 1
    constructor
    · exact add_nonneg (mul_nonneg haa (hx.1 pp).1) (mul_nonneg hbb (hy.1 pp).1)
    · nlinarith [(hx.1 pp).2, (hy.1 pp).2]
  · intro pp qq hpq
    change aa * x pp + bb * y pp ≤ aa * x qq + bb * y qq
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 pp qq hpq) haa)
      (mul_le_mul_of_nonneg_left (hy.2 pp qq hpq) hbb)

theorem chainPolytope_convex (P : Type*) [Fintype P] [PartialOrder P] :
    Convex ℝ (chainPolytope P) := by
  intro x hx y hy aa bb haa hbb hab
  constructor
  · intro pp
    exact add_nonneg (mul_nonneg haa (hx.1 pp)) (mul_nonneg hbb (hy.1 pp))
  · intro K hK
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    nlinarith [hx.2 K hK, hy.2 K hK]

end Convexity

section IntervalDecomposition

noncomputable def intervalVector {P : Type*} (start finish : P → ℝ) (time : ℝ) : P → ℝ :=
  fun pp => (Ioc (start pp) (finish pp)).indicator (fun _ => (1 : ℝ)) time

theorem intervalVector_zero_one {P : Type*} (start finish : P → ℝ) (time : ℝ) (pp : P) :
    intervalVector start finish time pp = 0 ∨ intervalVector start finish time pp = 1 := by
  classical
  by_cases hh : time ∈ Ioc (start pp) (finish pp) <;> simp [intervalVector, hh]

theorem intervalVector_mem_zeroOne {P : Type*} (start finish : P → ℝ) (time : ℝ) :
    intervalVector start finish time ∈ zeroOneVectors P :=
  intervalVector_zero_one start finish time

theorem zeroOneVectors_finite (P : Type*) [Fintype P] : (zeroOneVectors P).Finite := by
  classical
  apply (Set.finite_range (fun bits : P → Bool => fun pp => if bits pp then (1 : ℝ) else 0)).subset
  intro v hv
  refine ⟨fun pp => decide (v pp = 1), ?_⟩
  ext pp
  rcases hv pp with hz | ho
  · simp [hz]
  · simp [ho]

theorem intervalVector_convexHull {P : Type*} [Fintype P]
    (start finish : P → ℝ) (hstart : ∀ pp, 0 ≤ start pp)
    (horder : ∀ pp, start pp ≤ finish pp) (hfinish : ∀ pp, finish pp ≤ 1)
    {vertices : Set (P → ℝ)} (hfinite : vertices.Finite)
    (hvertices : ∀ time ∈ Ioc (0 : ℝ) 1, intervalVector start finish time ∈ vertices) :
    (fun pp => finish pp - start pp) ∈ convexHull ℝ vertices := by
  let measure : Measure ℝ := volume.restrict (Ioc 0 1)
  let : IsProbabilityMeasure measure := ⟨by simp [measure, Real.volume_Ioc]⟩
  have hintegrable (pp : P) : Integrable (fun time => intervalVector start finish time pp) measure :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
  have haverage : (∫ time, intervalVector start finish time ∂measure) =
      (fun pp => finish pp - start pp) := by
    ext pp
    rw [eval_integral hintegrable pp]
    change (∫ time, (Ioc (start pp) (finish pp)).indicator (fun _ => (1 : ℝ)) time ∂measure) = _
    rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, mul_one]
    change (volume.restrict (Ioc (0 : ℝ) 1)).real (Ioc (start pp) (finish pp)) = _
    rw [measureReal_restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc (hstart pp) (hfinish pp)),
      Real.volume_real_Ioc_of_le (horder pp)]
  rw [← haverage]
  apply (convex_convexHull ℝ vertices).integral_mem (hfinite.isClosed_convexHull ℝ)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with time htime
    exact subset_convexHull ℝ vertices (hvertices time htime)
  · exact integrable_pi_iff.mpr hintegrable

end IntervalDecomposition

section OrderHull

theorem orderPolytope_eq_convexHull_zeroOne (P : Type*) [Fintype P] [PartialOrder P] :
    orderPolytope P = convexHull ℝ (orderPolytope P ∩ zeroOneVectors P) := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    have hh := intervalVector_convexHull (fun _ : P => 0) x (fun _ => le_refl 0)
      (fun pp => (hx.1 pp).1) (fun pp => (hx.1 pp).2)
      ((zeroOneVectors_finite P).inter_of_right (orderPolytope P))
    simp only [sub_zero] at hh
    apply hh
    intro time htime
    refine ⟨?_, intervalVector_mem_zeroOne _ _ _⟩
    constructor
    · intro pp
      rcases intervalVector_zero_one (fun _ : P => 0) x time pp with hz | ho
      · rw [hz]; norm_num
      · rw [ho]; norm_num
    · intro pp qq hpq
      have hmono := hx.2 pp qq hpq
      by_cases hp : time ≤ x pp
      · have hq := hp.trans hmono
        simp [intervalVector, Set.mem_Ioc, htime.1, hp, hq]
      · simp [intervalVector, Set.mem_Ioc, hp]
        by_cases hq : time ∈ Set.Ioc 0 (x qq) <;> simp [hq]
  · exact convexHull_min Set.inter_subset_left (orderPolytope_convex P)

end OrderHull

section ChainHull

variable {P : Type*} [Fintype P] [PartialOrder P]

noncomputable def lowerChains (pp : P) : Finset (Finset P) := by
  classical
  exact Finset.univ.filter fun K => IsChainSet P K ∧ ∀ qq ∈ K, qq < pp

theorem lowerChains_nonempty (pp : P) : (lowerChains pp).Nonempty := by
  classical
  refine ⟨∅, ?_⟩
  simp only [lowerChains, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨by simpa only [IsChainSet, Finset.coe_empty] using (IsChain.empty (r := (· ≤ ·))), by simp⟩

noncomputable def chainStart (x : P → ℝ) (pp : P) : ℝ :=
  (lowerChains pp).sup' (lowerChains_nonempty pp) (fun K => ∑ qq ∈ K, x qq)

noncomputable def chainFinish (x : P → ℝ) (pp : P) : ℝ := chainStart x pp + x pp

theorem chainStart_attained (x : P → ℝ) (pp : P) :
    ∃ K : Finset P, IsChainSet P K ∧ (∀ qq ∈ K, qq < pp) ∧ chainStart x pp = ∑ qq ∈ K, x qq := by
  classical
  obtain ⟨K, hK, hsum⟩ := Finset.exists_mem_eq_sup' (lowerChains_nonempty pp)
    (fun K => ∑ qq ∈ K, x qq)
  have hconditions : IsChainSet P K ∧ ∀ qq ∈ K, qq < pp := by
    simpa [lowerChains] using hK
  exact ⟨K, hconditions.1, hconditions.2, hsum⟩

theorem chainStart_nonneg (x : P → ℝ) (pp : P) : 0 ≤ chainStart x pp := by
  classical
  have hempty : (∅ : Finset P) ∈ lowerChains pp := by
    simp only [lowerChains, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by simpa only [IsChainSet, Finset.coe_empty] using (IsChain.empty (r := (· ≤ ·))), by simp⟩
  calc
    0 = ∑ qq ∈ (∅ : Finset P), x qq := by simp
    _ ≤ chainStart x pp := Finset.le_sup' (fun K : Finset P => ∑ qq ∈ K, x qq) hempty

omit [Fintype P] in
theorem lowerChain_insert [DecidableEq P] {K : Finset P} {pp : P} (hchain : IsChainSet P K)
    (hlower : ∀ qq ∈ K, qq < pp) : IsChainSet P (insert pp K) := by
  classical
  change IsChain (· ≤ ·) ((insert pp K : Finset P) : Set P)
  rw [Finset.coe_insert]
  exact hchain.insert (fun qq hq _ => Or.inr (hlower qq hq).le)

theorem chainFinish_le_one {x : P → ℝ} (hx : x ∈ chainPolytope P) (pp : P) :
    chainFinish x pp ≤ 1 := by
  classical
  obtain ⟨K, hchain, hlower, hsum⟩ := chainStart_attained x pp
  have hn : pp ∉ K := fun hp => (hlower pp hp).false
  have hh := hx.2 (insert pp K) (lowerChain_insert hchain hlower)
  simpa [Finset.sum_insert hn, chainFinish, hsum, add_comm] using hh

theorem chainFinish_le_chainStart {x : P → ℝ} {pp qq : P} (hpq : pp < qq) :
    chainFinish x pp ≤ chainStart x qq := by
  classical
  obtain ⟨K, hchain, hlower, hsum⟩ := chainStart_attained x pp
  have hn : pp ∉ K := fun hp => (hlower pp hp).false
  have hK : insert pp K ∈ lowerChains qq := by
    simp only [lowerChains, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨lowerChain_insert hchain hlower, ?_⟩
    intro rr hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hpq
    · exact (hlower rr hr).trans hpq
  calc
    chainFinish x pp = ∑ rr ∈ insert pp K, x rr := by
      rw [chainFinish, hsum, Finset.sum_insert hn]
      ring
    _ ≤ chainStart x qq := Finset.le_sup' (fun K : Finset P => ∑ rr ∈ K, x rr) hK

omit [Fintype P] in
theorem zeroOne_antichain_mem_chainPolytope {v : P → ℝ} (hv : v ∈ zeroOneVectors P)
    (hanti : IsAntichain (· ≤ ·) {pp | v pp = 1}) : v ∈ chainPolytope P := by
  classical
  constructor
  · intro pp
    rcases hv pp with hz | ho
    · rw [hz]
    · rw [ho]; norm_num
  · intro K hK
    have hcard : (K.filter fun pp => v pp = 1).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro pp hp qq hq
      rcases Finset.mem_filter.mp hp with ⟨hpK, hpv⟩
      rcases Finset.mem_filter.mp hq with ⟨hqK, hqv⟩
      rcases hK.total hpK hqK with hpq | hqp
      · exact hanti.eq hpv hqv hpq
      · exact (hanti.eq hqv hpv hqp).symm
    calc
      ∑ pp ∈ K, v pp = ∑ pp ∈ K, if v pp = 1 then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro pp _
        rcases hv pp with hz | ho
        · simp [hz]
        · simp [ho]
      _ = ((K.filter fun pp => v pp = 1).card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hcard

theorem chainInterval_antichain (x : P → ℝ) (time : ℝ) :
    IsAntichain (· ≤ ·) {pp | intervalVector (chainStart x) (chainFinish x) time pp = 1} := by
  classical
  intro pp hp qq hq hpq hle
  have hlt : pp < qq := lt_of_le_of_ne hle hpq
  have hp' : time ∈ Set.Ioc (chainStart x pp) (chainFinish x pp) := by
    simpa [intervalVector] using hp
  have hq' : time ∈ Set.Ioc (chainStart x qq) (chainFinish x qq) := by
    simpa [intervalVector] using hq
  have hsep := chainFinish_le_chainStart (x := x) hlt
  exact (not_lt_of_ge (hp'.2.trans hsep)) hq'.1

theorem chainPolytope_eq_convexHull_zeroOne (P : Type*) [Fintype P] [PartialOrder P] :
    chainPolytope P = convexHull ℝ (chainPolytope P ∩ zeroOneVectors P) := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    have hh := intervalVector_convexHull (chainStart x) (chainFinish x)
      (chainStart_nonneg x) (fun pp => le_add_of_nonneg_right (hx.1 pp))
      (chainFinish_le_one hx) ((zeroOneVectors_finite P).inter_of_right (chainPolytope P))
      (fun time _ => ⟨zeroOne_antichain_mem_chainPolytope (intervalVector_mem_zeroOne _ _ _)
        (chainInterval_antichain x time), intervalVector_mem_zeroOne _ _ _⟩)
    simpa only [chainFinish, add_sub_cancel_left] using hh
  · exact convexHull_min Set.inter_subset_left (chainPolytope_convex P)

end ChainHull

section VertexBijection

variable {P : Type*} [Fintype P] [PartialOrder P]

omit [Fintype P] [PartialOrder P] in
theorem setVector_support {v : P → ℝ} (hv : v ∈ zeroOneVectors P) :
    setVector {pp | v pp = 1} = v := by
  classical
  ext pp
  rcases hv pp with hz | ho
  · simp [setVector, hz]
  · simp [setVector, ho]

omit [Fintype P] in
theorem support_antichain {v : P → ℝ} (hv : v ∈ chainPolytope P) :
    IsAntichain (· ≤ ·) {pp | v pp = 1} := by
  classical
  intro pp hp qq hq hne hle
  have hchain : IsChainSet P {pp, qq} := by
    simp only [IsChainSet, Finset.coe_insert, Finset.coe_singleton]
    exact (IsChain.singleton (r := (· ≤ ·)) (a := qq)).insert
      (fun rr hr _ => by rcases Set.mem_singleton_iff.mp hr with rfl; exact Or.inl hle)
  have hh := hv.2 {pp, qq} hchain
  change v pp = 1 at hp
  change v qq = 1 at hq
  norm_num [hne, hp, hq] at hh

noncomputable def upperAntichainEquiv :
    {S : Set P // IsUpperSet S} ≃ {S : Set P // IsAntichain (· ≤ ·) S} where
  toFun S := ⟨{pp | Minimal (· ∈ S.1) pp}, setOfPred_minimal_antichain _⟩
  invFun S := ⟨(upperClosure S.1 : Set P), (upperClosure S.1).upper⟩
  left_inv S := by
    apply Subtype.ext
    ext pp
    constructor
    · rintro ⟨qq, hq, hqp⟩
      exact S.2 hqp hq.prop
    · intro hp
      obtain ⟨qq, hqp, hq⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ S.1) pp hp
      exact ⟨qq, hq, hqp⟩
  right_inv S := by
    apply Subtype.ext
    ext pp
    exact S.2.minimal_mem_upperClosure_iff_mem

end VertexBijection

end HibiLi
