/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib

@[expose] public section

namespace HibiLi

open Finset

section Faces

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- `F` is a nonempty face of `Q`: nonempty and exposed (cut out by maximizing a continuous linear functional). -/
def IsFace (Q F : Set V) : Prop := F.Nonempty ∧ IsExposed ℝ Q F

end Faces

section Posets

variable (P : Type*) [Fintype P] [PartialOrder P]

/-- A chain of `P`: a finite totally ordered subset (the empty set counts). -/
def IsChainSet (K : Finset P) : Prop := IsChain (· ≤ ·) (K : Set P)

/-- Chain polytope: `{x ∈ ℝ_{≥0}^P : Σ_{p∈K} x_p ≤ 1 for every chain K}`. -/
def chainPolytope : Set (P → ℝ) :=
  {x | (∀ p, 0 ≤ x p) ∧ ∀ K : Finset P, IsChainSet P K → ∑ p ∈ K, x p ≤ 1}

end Posets

section ZeroOne

variable {P : Type*}

/-- Zero-one vectors in `P → ℝ`. -/
def zeroOneVectors (P : Type*) : Set (P → ℝ) := {v | ∀ pp, v pp = 0 ∨ v pp = 1}

/-- The indicator vector `ρ(S) ∈ ℝ^P` of a subset `S ⊆ P`. -/
noncomputable def setVector (S : Set P) : P → ℝ := S.indicator (fun _ => 1)

@[simp] theorem setVector_eq_one (S : Set P) (pp : P) : setVector S pp = 1 ↔ pp ∈ S := by
  classical
  by_cases hp : pp ∈ S <;> simp [setVector, hp]

theorem setVector_zeroOne (S : Set P) : setVector S ∈ zeroOneVectors P := by
  classical
  intro pp
  by_cases hp : pp ∈ S <;> simp [setVector, hp]

theorem setVector_antichain_mem [Fintype P] [PartialOrder P] {S : Set P} (hS : IsAntichain (· ≤ ·) S) :
    setVector S ∈ chainPolytope P := by
  classical
  refine ⟨fun pp => ?_, fun K hK => ?_⟩
  · by_cases hp : pp ∈ S <;> simp [setVector, hp]
  · have hsub : (K.filter (· ∈ S)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      by_contra hne
      rcases hK ha.1 hb.1 hne with hle | hle
      · exact hS ha.2 hb.2 hne hle
      · exact hS hb.2 ha.2 (Ne.symm hne) hle
    have hsum : ∑ p ∈ K, setVector S p = ((K.filter (· ∈ S)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p ∈ S <;> simp [setVector, hp]
    rw [hsum]
    exact_mod_cast hsub

noncomputable def cubeFunctional [Fintype P] (v : P → ℝ) : (P → ℝ) →L[ℝ] ℝ :=
  ∑ pp, (2 * v pp - 1) • ContinuousLinearMap.proj pp

theorem cubeFunctional_apply [Fintype P] (v w : P → ℝ) :
    cubeFunctional v w = ∑ pp, (2 * v pp - 1) * w pp := by
  simp [cubeFunctional, smul_eq_mul]

theorem cubeFunctional_term_le {v w : P → ℝ} (hv : v ∈ zeroOneVectors P)
    (hw : ∀ pp, 0 ≤ w pp ∧ w pp ≤ 1) (pp : P) :
    (2 * v pp - 1) * w pp ≤ (2 * v pp - 1) * v pp := by
  rcases hv pp with hz | ho
  · rw [hz]; nlinarith [(hw pp).1]
  · rw [ho]; nlinarith [(hw pp).2]

theorem cubeFunctional_le [Fintype P] {v w : P → ℝ} (hv : v ∈ zeroOneVectors P)
    (hw : ∀ pp, 0 ≤ w pp ∧ w pp ≤ 1) : cubeFunctional v w ≤ cubeFunctional v v := by
  simp only [cubeFunctional_apply]
  exact Finset.sum_le_sum fun pp _ => cubeFunctional_term_le hv hw pp

theorem cubeFunctional_eq_iff [Fintype P] {v w : P → ℝ} (hv : v ∈ zeroOneVectors P)
    (hw : ∀ pp, 0 ≤ w pp ∧ w pp ≤ 1) : cubeFunctional v w = cubeFunctional v v ↔ w = v := by
  constructor
  · intro hh
    simp only [cubeFunctional_apply] at hh
    have hterms := (Finset.sum_eq_sum_iff_of_le
      (fun pp (_ : pp ∈ (Finset.univ : Finset P)) => cubeFunctional_term_le hv hw pp)).mp hh
    ext pp
    have hp := hterms pp (Finset.mem_univ pp)
    rcases hv pp with hz | ho
    · rw [hz] at hp ⊢; linarith
    · rw [ho] at hp ⊢; linarith
  · rintro rfl
    rfl

theorem zeroOne_isFace_singleton [Fintype P] {Q : Set (P → ℝ)} {v : P → ℝ}
    (hQ : ∀ w ∈ Q, ∀ pp, 0 ≤ w pp ∧ w pp ≤ 1)
    (hv : v ∈ Q) (hzero : v ∈ zeroOneVectors P) : IsFace Q {v} := by
  refine ⟨Set.singleton_nonempty _, fun _ => ⟨cubeFunctional v, ?_⟩⟩
  ext w
  constructor
  · rintro rfl
    exact ⟨hv, fun other hother => cubeFunctional_le hzero (hQ other hother)⟩
  · intro hw
    have heq := le_antisymm (cubeFunctional_le hzero (hQ w hw.1)) (hw.2 v hv)
    exact (cubeFunctional_eq_iff hzero (hQ w hw.1)).mp heq

end ZeroOne

end HibiLi

namespace LeeDiam

section Order

variable {P : Type} [PartialOrder P]

/-- Two elements are comparable: one is smaller than the other (comparable elements are distinct). -/
def Comp (p q : P) : Prop := p < q ∨ q < p

variable (P) in
/-- The comparability graph of `P`: two elements are joined when one is smaller than the other. -/
def compGraph : SimpleGraph P where
  Adj := Comp
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (lt_irrefl _) (lt_irrefl _)⟩

/-- A connected set: nonempty, and the comparability graph induces a connected graph on it. -/
def IsConnSet (D : Set P) : Prop := ((compGraph P).induce D).Connected

/-- An ideal (lower set): a subset that contains, with each of its elements, every smaller element. -/
abbrev IsIdeal (I : Set P) : Prop := IsLowerSet I

/-- An antichain: a set of pairwise incomparable elements. -/
abbrev IsAntichainSet (A : Set P) : Prop := IsAntichain (· ≤ ·) A

variable (P) in
/-- `P` is connected: its comparability graph is connected (so `P` is nonempty). -/
def IsConnPoset : Prop := (compGraph P).Connected

end Order

section Polytopes

variable (P : Type) [Fintype P] [PartialOrder P]

/-- The order polytope `O(P)`: `{x ∈ [0,1]^P : x_q ≤ x_p whenever p ≤ q}`, whose vertices are the indicator vectors of
the ideals. -/
def orderPolytope : Set (P → ℝ) := {x | (∀ p, 0 ≤ x p ∧ x p ≤ 1) ∧ ∀ p q, p ≤ q → x q ≤ x p}

/-- The chain polytope `C(P)`: `{x ≥ 0 : Σ_{p ∈ K} x_p ≤ 1 for every chain K}`. -/
abbrev chainPolytope : Set (P → ℝ) := HibiLi.chainPolytope P

variable {P} in
/-- The graph of a polytope `Q`: its vertices are the points `v` with `{v}` a face; two distinct vertices are adjacent
when the segment between them is a face (an edge) of `Q`. -/
def polyGraph (Q : Set (P → ℝ)) : SimpleGraph {v : P → ℝ // HibiLi.IsFace Q {v}} where
  Adj u v := u ≠ v ∧ HibiLi.IsFace Q (segment ℝ u.1 v.1)
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [segment_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The order diameter `diam O(P)`: the diameter of the graph of `O(P)` (`⊤` if disconnected). -/
noncomputable def orderDiam : ℕ∞ := (polyGraph (orderPolytope P)).ediam

/-- The chain diameter `diam C(P)`: the diameter of the graph of `C(P)` (`⊤` if disconnected). -/
noncomputable def chainDiam : ℕ∞ := (polyGraph (chainPolytope P)).ediam

/-- The width `w(P)`: the largest size of an antichain of `P` (intended for finite posets). -/
noncomputable def width : ℕ := sSup {n | ∃ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) ∧ A.card = n}

end Polytopes

/-- The Lee (2026) conjecture (Conjecture 1.1, disproved in this paper): for every connected finite poset `P`,
`|diam O(P) - diam C(P)| ≤ 1`. -/
def LeeConjecture : Prop :=
  ∀ (P : Type) [Fintype P] [PartialOrder P], IsConnPoset P →
    orderDiam P ≤ chainDiam P + 1 ∧ chainDiam P ≤ orderDiam P + 1

section CitedInputs

/-- Theorem 2.1, part 1 (Ikebe and Tamura 1995; Hibi and Li 2019; restated in Hibi, Li, Sahara, and Shikama 2017,
Lemma 1.1(a)): for a finite poset `P`, two distinct ideals `I ≠ J` give an edge of `O(P)` iff, up to swapping,
`I ⊆ J` and `J \ I` is connected in the comparability graph of `P`. -/
def OrderEdgeCriterion (P : Type) [Fintype P] [PartialOrder P] : Prop :=
  ∀ I J : Set P, IsIdeal I → IsIdeal J → I ≠ J →
    (HibiLi.IsFace (orderPolytope P) (segment ℝ (HibiLi.setVector I) (HibiLi.setVector J)) ↔
      (I ⊆ J ∧ IsConnSet (J \ I)) ∨ (J ⊆ I ∧ IsConnSet (I \ J)))

/-- Theorem 2.1, part 2 (Chvátal 1975 for stable-set polytopes with Stanley 1986; restated in Hibi, Li, Sahara, and
Shikama 2017, Lemma 1.1(b)): for a finite poset `P`, two distinct antichains `A ≠ B` give an edge of `C(P)` iff
`A △ B` is connected in the comparability graph of `P`. -/
def ChainEdgeCriterion (P : Type) [Fintype P] [PartialOrder P] : Prop :=
  ∀ A B : Set P, IsAntichainSet A → IsAntichainSet B → A ≠ B →
    (HibiLi.IsFace (chainPolytope P) (segment ℝ (HibiLi.setVector A) (HibiLi.setVector B)) ↔
      IsConnSet (symmDiff A B))

end CitedInputs

section Vertices

variable {P : Type} [Fintype P] [PartialOrder P]

omit [Fintype P] in
theorem orderPolytope_cube {x : P → ℝ} (hx : x ∈ orderPolytope P) (p : P) : 0 ≤ x p ∧ x p ≤ 1 := hx.1 p

omit [Fintype P] in
theorem chainPolytope_cube {x : P → ℝ} (hx : x ∈ chainPolytope P) (p : P) : 0 ≤ x p ∧ x p ≤ 1 := by
  refine ⟨hx.1 p, ?_⟩
  have h := hx.2 {p} (by simp [HibiLi.IsChainSet])
  simpa using h

/-- The indicator vector of an ideal is a vertex of `O(P)`. -/
theorem isFace_ideal (I : Set P) (hI : IsIdeal I) :
    HibiLi.IsFace (orderPolytope P) {HibiLi.setVector I} := by
  classical
  refine HibiLi.zeroOne_isFace_singleton (fun _ hw => orderPolytope_cube hw) ?_ (HibiLi.setVector_zeroOne I)
  refine ⟨fun p => ?_, fun p q hpq => ?_⟩
  · by_cases hp : p ∈ I <;> simp [HibiLi.setVector, hp]
  · by_cases hq : q ∈ I
    · have hp : p ∈ I := hI hpq hq
      simp [HibiLi.setVector, hp, hq]
    · by_cases hp : p ∈ I <;> simp [HibiLi.setVector, hp, hq]

/-- The indicator vector of an antichain is a vertex of `C(P)`. -/
theorem isFace_antichain (A : Set P) (hA : IsAntichainSet A) :
    HibiLi.IsFace (chainPolytope P) {HibiLi.setVector A} :=
  HibiLi.zeroOne_isFace_singleton (fun _ hw => chainPolytope_cube hw) (HibiLi.setVector_antichain_mem hA)
    (HibiLi.setVector_zeroOne A)

/-- The vertex of `O(P)` corresponding to an ideal `I`. -/
noncomputable def oVtx (I : Set P) (hI : IsIdeal I) : {v : P → ℝ // HibiLi.IsFace (orderPolytope P) {v}} :=
  ⟨HibiLi.setVector I, isFace_ideal I hI⟩

/-- The vertex of `C(P)` corresponding to an antichain `A`. -/
noncomputable def cVtx (A : Set P) (hA : IsAntichainSet A) : {v : P → ℝ // HibiLi.IsFace (chainPolytope P) {v}} :=
  ⟨HibiLi.setVector A, isFace_antichain A hA⟩

/-- `d_O(I, J)`: the distance between two ideals in the graph of `O(P)`. -/
noncomputable def dO (I J : Set P) (hI : IsIdeal I) (hJ : IsIdeal J) : ℕ∞ :=
  (polyGraph (orderPolytope P)).edist (oVtx I hI) (oVtx J hJ)

/-- `d_C(A, B)`: the distance between two antichains in the graph of `C(P)`. -/
noncomputable def dC (A B : Set P) (hA : IsAntichainSet A) (hB : IsAntichainSet B) : ℕ∞ :=
  (polyGraph (chainPolytope P)).edist (cVtx A hA) (cVtx B hB)

end Vertices

section Walks

variable {P : Type} [PartialOrder P]

/-- A convex subset of `P`: `x < y < z` and `x, z ∈ D` imply `y ∈ D`. -/
def IsConvexSet (D : Set P) : Prop := ∀ x y z, x < y → y < z → x ∈ D → z ∈ D → y ∈ D

/-- The open neighbourhood `N(S)` in the comparability graph. -/
def nbhd (S : Set P) : Set P := {x | ∃ z ∈ S, Comp x z}

/-- `π_R(S) = S ∪ (R \ N(S))` (Lemma 2.4). -/
def proj (R S : Set P) : Set P := S ∪ (R \ nbhd S)

/-- A component of `D`: a maximal connected subset of `D`. -/
def IsComponent (C D : Set P) : Prop :=
  IsConnSet C ∧ C ⊆ D ∧ ∀ C' : Set P, IsConnSet C' → C ⊆ C' → C' ⊆ D → C' = C

/-- `C` is a union of components of `D` (subset of `D` closed under comparability inside `D`). -/
def IsCompUnion (C D : Set P) : Prop := C ⊆ D ∧ ∀ x ∈ C, ∀ y ∈ D, Comp x y → y ∈ C

/-- The natural-number count of components of `D` in the comparability graph (intended for finite posets). -/
noncomputable def numComp (D : Set P) : ℕ := Nat.card ((compGraph P).induce D).ConnectedComponent

/-- A combinatorial walk: a nonempty list of antichains with connected consecutive symmetric differences.
Under `ChainEdgeCriterion P`, consecutive states are adjacent vertices of `C(P)`. -/
def IsWalk (W : List (Set P)) : Prop :=
  W ≠ [] ∧ (∀ X ∈ W, IsAntichainSet X) ∧ W.IsChain (fun X Y => IsConnSet (symmDiff X Y))

/-- `W` is a walk from `X` to `Y`. -/
def IsWalkFromTo (W : List (Set P)) (X Y : Set P) : Prop := IsWalk W ∧ W.head? = some X ∧ W.getLast? = some Y

/-- A split of `U`: a pair `(A, B)` of disjoint sets whose union `U` is an antichain. -/
def IsSplit (A B U : Set P) : Prop := Disjoint A B ∧ A ∪ B = U ∧ IsAntichainSet U

end Walks

section BandDef

/-- The generating relations of the band `B_k` (Definition 1.2):
`a_i < b_i < c_i (1 ≤ i ≤ k)` and `a_i < b_{i+1} < c_i (1 ≤ i ≤ k - 1)`. -/
def bandRel (k : ℕ) (x y : Fin k × Fin 3) : Prop :=
  (x.1 = y.1 ∧ x.2 = 0 ∧ y.2 = 1) ∨
  (x.1 = y.1 ∧ x.2 = 1 ∧ y.2 = 2) ∨
  (y.1.val = x.1.val + 1 ∧ x.2 = 0 ∧ y.2 = 1) ∨
  (x.1.val = y.1.val + 1 ∧ x.2 = 1 ∧ y.2 = 2)

theorem bandRel_row {k : ℕ} {x y : Fin k × Fin 3} (h : bandRel k x y) : x.2.val + 1 = y.2.val := by
  rcases h with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> simp [h1, h2]

theorem bandRel_rtc_row {k : ℕ} {x y : Fin k × Fin 3} (h : Relation.ReflTransGen (bandRel k) x y) :
    x = y ∨ x.2.val < y.2.val := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hyz ih =>
    have hstep := Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (bandRel_row hyz)
    rcases ih with rfl | hlt
    · exact Or.inr hstep
    · exact Or.inr (Nat.lt_trans hlt hstep)

/-- The band `B_k` of Definition 1.2 as a type (`Fin k × Fin 3`, 0-based column indices). -/
def Band (k : ℕ) : Type := Fin k × Fin 3

instance (k : ℕ) : Fintype (Band k) := inferInstanceAs (Fintype (Fin k × Fin 3))
instance (k : ℕ) : DecidableEq (Band k) := inferInstanceAs (DecidableEq (Fin k × Fin 3))

/-- The partial order of `B_k`, generated by `bandRel k`. -/
instance (k : ℕ) : PartialOrder (Band k) where
  le := Relation.ReflTransGen (bandRel k)
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm x y hxy hyx :=
    match bandRel_rtc_row hxy with
    | Or.inl h => h
    | Or.inr h =>
      match bandRel_rtc_row hyx with
      | Or.inl h' => h'.symm
      | Or.inr h' => absurd (Nat.lt_trans h h') (Nat.lt_irrefl _)

namespace Band

variable {k : ℕ}

def a (i : Fin k) : Band k := (i, 0)
def b (i : Fin k) : Band k := (i, 1)
def c (i : Fin k) : Band k := (i, 2)
def col (x : Band k) : Fin k := Prod.fst (α := Fin k) (β := Fin 3) x

end Band

end BandDef

section PnDef

/-- The 2-element subsets of `[n]`. -/
abbrev Pair (n : ℕ) : Type := {E : Finset (Fin n) // E.card = 2}

/-- The elements of the poset `P_n` (Definition 6.1). -/
inductive PnElem (n : ℕ) where
  | a : Fin n → PnElem n
  | b : Fin n → PnElem n
  | m : Pair n → PnElem n
  | m' : Pair n → PnElem n
  | y : Fin n → PnElem n
  | y' : Fin n → PnElem n
  | h : PnElem n
  | w : Fin n → PnElem n
  | w' : Fin n → PnElem n
  | t : Fin n → Fin n → PnElem n

namespace PnElem

variable {n : ℕ}

/-- Encoding of `PnElem n` as a nested sum of its ten constructors. -/
def toSum : PnElem n → Fin n ⊕ Fin n ⊕ Pair n ⊕ Pair n ⊕ Fin n ⊕ Fin n ⊕ Unit ⊕ Fin n ⊕ Fin n ⊕ (Fin n × Fin n)
  | .a i => .inl i
  | .b j => .inr (.inl j)
  | .m E => .inr (.inr (.inl E))
  | .m' E => .inr (.inr (.inr (.inl E)))
  | .y i => .inr (.inr (.inr (.inr (.inl i))))
  | .y' j => .inr (.inr (.inr (.inr (.inr (.inl j)))))
  | .h => .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))
  | .w i => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))))
  | .w' j => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))))
  | .t i j => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (i, j)))))))))

/-- Decoding of `PnElem n` from its nested sum representation. -/
def ofSum : Fin n ⊕ Fin n ⊕ Pair n ⊕ Pair n ⊕ Fin n ⊕ Fin n ⊕ Unit ⊕ Fin n ⊕ Fin n ⊕ (Fin n × Fin n) → PnElem n
  | .inl i => .a i
  | .inr (.inl j) => .b j
  | .inr (.inr (.inl E)) => .m E
  | .inr (.inr (.inr (.inl E))) => .m' E
  | .inr (.inr (.inr (.inr (.inl i)))) => .y i
  | .inr (.inr (.inr (.inr (.inr (.inl j))))) => .y' j
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))) => .h
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))) => .w i
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j)))))))) => .w' j
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (i, j))))))))) => .t i j

/-- Equivalence between `PnElem n` and the nested sum of its ten constructor families. -/
def equivSum : PnElem n ≃ Fin n ⊕ Fin n ⊕ Pair n ⊕ Pair n ⊕ Fin n ⊕ Fin n ⊕ Unit ⊕ Fin n ⊕ Fin n ⊕ (Fin n × Fin n) where
  toFun := toSum
  invFun := ofSum
  left_inv x := by cases x <;> rfl
  right_inv s := by rcases s with i | j | E | E | i | j | u | i | j | ⟨i, j⟩ <;> rfl

/-- The generating relations of Definition 6.1. -/
inductive Rel : PnElem n → PnElem n → Prop
  | m_y (E : Pair n) (i : Fin n) (hi : i ∈ E.1) : Rel (m E) (y i)
  | y_a (i : Fin n) : Rel (y i) (a i)
  | y_h (i : Fin n) : Rel (y i) h
  | m'_y' (E : Pair n) (j : Fin n) (hj : j ∈ E.1) : Rel (m' E) (y' j)
  | y'_b (j : Fin n) : Rel (y' j) (b j)
  | y'_h (j : Fin n) : Rel (y' j) h
  | a_w (i : Fin n) : Rel (a i) (w i)
  | h_w (i : Fin n) : Rel h (w i)
  | b_w' (j : Fin n) : Rel (b j) (w' j)
  | h_w' (j : Fin n) : Rel h (w' j)
  | w_t (i j : Fin n) : Rel (w i) (t i j)
  | w'_t (i j : Fin n) : Rel (w' j) (t i j)

/-- The rank function used for antisymmetry. -/
def level : PnElem n → ℕ
  | m _ | m' _ => 0
  | y _ | y' _ => 1
  | a _ | b _ | h => 2
  | w _ | w' _ => 3
  | t _ _ => 4

theorem level_lt_of_rel {x z : PnElem n} (hr : Rel x z) : level x < level z := by
  cases hr <;> simp [level]

theorem rtc_level {x z : PnElem n} (hr : Relation.ReflTransGen Rel x z) : x = z ∨ level x < level z := by
  induction hr with
  | refl => exact Or.inl rfl
  | tail _ hyz ih =>
    have hstep := level_lt_of_rel hyz
    rcases ih with rfl | hlt
    · exact Or.inr hstep
    · exact Or.inr (Nat.lt_trans hlt hstep)

end PnElem

instance (n : ℕ) : DecidableEq (PnElem n) := (PnElem.equivSum (n := n)).decidableEq
instance (n : ℕ) : Fintype (PnElem n) := Fintype.ofEquiv _ (PnElem.equivSum (n := n)).symm

/-- The poset `P_n` (Definition 6.1). -/
abbrev Pn (n : ℕ) : Type := PnElem n

instance (n : ℕ) : Fintype (Pn n) := inferInstanceAs (Fintype (PnElem n))
instance (n : ℕ) : DecidableEq (Pn n) := inferInstanceAs (DecidableEq (PnElem n))

/-- The partial order of `P_n`, generated by `PnElem.Rel`. -/
instance (n : ℕ) : PartialOrder (Pn n) where
  le := Relation.ReflTransGen (PnElem.Rel (n := n))
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm x z hxz hzx :=
    match PnElem.rtc_level hxz with
    | Or.inl hh => hh
    | Or.inr hh =>
      match PnElem.rtc_level hzx with
      | Or.inl hh' => hh'.symm
      | Or.inr hh' => absurd (Nat.lt_trans hh hh') (Nat.lt_irrefl _)

namespace PnSets

/-- `A = {a_1, …, a_n}` (Definition 6.1). -/
def tgtA (n : ℕ) : Set (Pn n) := {x | ∃ i, x = PnElem.a i}

/-- `B = {b_1, …, b_n}` (Definition 6.1). -/
def tgtB (n : ℕ) : Set (Pn n) := {x | ∃ j, x = PnElem.b j}

end PnSets

end PnDef

end LeeDiam

namespace LeeDiam

/-- Section 1 (and Stanley 1986): for a finite poset `P`, the vertices of `O(P)` are the indicator vectors of the
ideals. -/
theorem sec1_order_vertices (P : Type) [Fintype P] [PartialOrder P] (v : P → ℝ) :
    HibiLi.IsFace (orderPolytope P) {v} ↔ ∃ I : Set P, IsIdeal I ∧ v = HibiLi.setVector I := by
  sorry

/-- Section 1 (and Stanley 1986): for a finite poset `P`, the vertices of `C(P)` are the indicator vectors of the
antichains. -/
theorem sec1_chain_vertices (P : Type) [Fintype P] [PartialOrder P] (v : P → ℝ) :
    HibiLi.IsFace (chainPolytope P) {v} ↔ ∃ A : Set P, IsAntichainSet A ∧ v = HibiLi.setVector A := by
  sorry

/-- Section 1 (and abstract): for a finite poset `P`, `O(P)` and `C(P)` have the same finite number of vertices. -/
theorem sec1_same_vertices (P : Type) [Fintype P] [PartialOrder P] :
    Finite {v : P → ℝ // HibiLi.IsFace (orderPolytope P) {v}} ∧
    Finite {v : P → ℝ // HibiLi.IsFace (chainPolytope P) {v}} ∧
    Nat.card {v : P → ℝ // HibiLi.IsFace (orderPolytope P) {v}} =
      Nat.card {v : P → ℝ // HibiLi.IsFace (chainPolytope P) {v}} := by
  sorry

/-- Lemma 2.2 (Components): for ideals `J ⊆ I` and a union `C` of components of `I \ J`, the sets `J ∪ C` and `I \ C`
are ideals. -/
theorem lem_2_2 {P : Type} [PartialOrder P] (I J C : Set P) (hI : IsIdeal I) (hJ : IsIdeal J) (hJI : J ⊆ I)
    (hC : IsCompUnion C (I \ J)) : IsIdeal (J ∪ C) ∧ IsIdeal (I \ C) := by
  sorry

/-- Lemma 3.1 (comparable-pair characterization): exact characterization of comparable pairs in the band `B_k`. -/
theorem lem_3_1_pairs (k : ℕ) (x y : Band k) :
    x < y ↔
      (x.2 = 0 ∧ y.2 = 1 ∧ (y.1 = x.1 ∨ y.1.val = x.1.val + 1)) ∨
      (x.2 = 1 ∧ y.2 = 2 ∧ (y.1 = x.1 ∨ y.1.val + 1 = x.1.val)) ∨
      (x.2 = 0 ∧ y.2 = 2 ∧ (y.1.val + 1 = x.1.val ∨ y.1 = x.1 ∨ y.1.val = x.1.val + 1)) := by
  sorry

/-- Lemma 3.2 (Interval lemma): for a connected convex subset `D` of `B_k`, `{i : b_i ∈ D}` is empty or an
interval. -/
theorem lem_3_2 (k : ℕ) (D : Set (Band k)) (hD : IsConnSet D) (hconv : IsConvexSet D) :
    ∀ i j l : Fin k, Band.b i ∈ D → Band.b j ∈ D → i ≤ l → l ≤ j → Band.b l ∈ D := by
  sorry

/-- Lemma 4.14: arithmetic inequalities and initial values (`g(0) = 0`, `g(1) = 1`) for `g(k) = ⌊3(k+1)/4⌋`. -/
theorem lem_4_14 :
    (∀ p q : ℕ, 3 * (p + 1) / 4 + 3 * (q + 1) / 4 ≤ 3 * (p + q + 1 + 1) / 4) ∧
      (∀ k : ℕ, 2 ≤ k → (k + 1) / 2 + 1 ≤ 3 * (k + 1) / 4) ∧ 3 * (0 + 1) / 4 = 0 ∧ 3 * (1 + 1) / 4 = 1 := by
  sorry

/-- Definition 6.1 (cardinality count) and Lemma 6.2(v): for every `n : ℕ` (extending the paper's `n ≥ 2`), `P_n` is
connected and has `2n² + 5n + 1` elements. -/
theorem lem_6_2_v (n : ℕ) : IsConnPoset (Pn n) ∧ Fintype.card (Pn n) = 2 * n ^ 2 + 5 * n + 1 := by
  sorry

/-- Theorem 3.3: for every `k ≥ 1`, `diam O(B_k) = k` (conditional on `OrderEdgeCriterion (Band k)`). -/
theorem thm_3_3 (k : ℕ) (hk : 1 ≤ k) (hO : OrderEdgeCriterion (Band k)) : orderDiam (Band k) = k := by
  sorry

/-- Lemma 5.1 (Pair lemma): for a finite poset `P`, if `diam O(P) ≤ 2` and `p, q, r` are three distinct pairwise
incomparable elements, then `p, q` have a common lower bound or a common upper bound (conditional on
`OrderEdgeCriterion P`). -/
theorem lem_5_1 (P : Type) [Fintype P] [PartialOrder P] (hO : OrderEdgeCriterion P)
    (h : orderDiam P ≤ 2) (p q r : P) (hpq : p ≠ q)
    (hpq' : ¬ Comp p q) (hrp : r ≠ p) (hrq : r ≠ q) (hr1 : ¬ Comp r p) (hr2 : ¬ Comp r q) :
    (∃ c, c ≤ p ∧ c ≤ q) ∨ (∃ c, p ≤ c ∧ q ≤ c) := by
  sorry

/-- Theorem 6.7: for every `n ≥ 2`, `diam O(P_n) = 2` (conditional on `OrderEdgeCriterion (Pn n)`). -/
theorem thm_6_7 (n : ℕ) (hn : 2 ≤ n) (hO : OrderEdgeCriterion (Pn n)) : orderDiam (Pn n) = 2 := by
  sorry

/-- Lemma 2.4 (Splits): for a finite poset `P`, chain distances reduce to splits (with `A ⊆ X`, `B ⊆ Y`) and
`diam C(P)` equals the supremum of split distances (conditional on `ChainEdgeCriterion P`). -/
theorem lem_2_4 (P : Type) [Fintype P] [PartialOrder P] (hC : ChainEdgeCriterion P) :
    (∀ (X Y : Set P) (hX : IsAntichainSet X) (hY : IsAntichainSet Y), ∃ (A B : Set P) (hA : IsAntichainSet A)
      (hB : IsAntichainSet B), A ⊆ X ∧ B ⊆ Y ∧ IsSplit A B (A ∪ B) ∧ dC X Y hX hY ≤ dC A B hA hB) ∧
    chainDiam P = sSup {d | ∃ (A B : Set P) (hA : IsAntichainSet A) (hB : IsAntichainSet B),
      IsSplit A B (A ∪ B) ∧ d = dC A B hA hB} := by
  sorry

/-- Theorem 4.1: for every `k ≥ 1`, `diam C(B_k) ≤ ⌊3(k+1)/4⌋` (conditional on `ChainEdgeCriterion (Band k)`). -/
theorem thm_4_1 (k : ℕ) (hk : 1 ≤ k) (hC : ChainEdgeCriterion (Band k)) :
    chainDiam (Band k) ≤ ((3 * (k + 1) / 4 : ℕ) : ℕ∞) := by
  sorry

/-- Theorem 6.13: for every `n ≥ 4`, the target antichains `A, B` of Definition 6.1 satisfy `d_C(A, B) = 4` and
`diam C(P_n) = 4` (conditional on `OrderEdgeCriterion (Pn n)` and `ChainEdgeCriterion (Pn n)`). -/
theorem thm_6_13 (n : ℕ) (hn : 4 ≤ n) (hO : OrderEdgeCriterion (Pn n)) (hC : ChainEdgeCriterion (Pn n)) :
    (∀ (hA : IsAntichainSet (PnSets.tgtA n)) (hB : IsAntichainSet (PnSets.tgtB n)),
      dC (PnSets.tgtA n) (PnSets.tgtB n) hA hB = 4) ∧
      chainDiam (Pn n) = 4 := by
  sorry

/-- Proposition 2.3 (Components): for a finite poset `P`, distances are bounded by the number of components of the
symmetric difference, exchanging components of `A △ B` in any order gives a walk, and both diameters are at most the
width `w(P)` (conditional on `OrderEdgeCriterion P` and `ChainEdgeCriterion P`). -/
theorem prop_2_3 (P : Type) [Fintype P] [PartialOrder P]
    (hO : OrderEdgeCriterion P) (hC : ChainEdgeCriterion P) :
    (∀ (I J : Set P) (hI : IsIdeal I) (hJ : IsIdeal J), dO I J hI hJ ≤ numComp (symmDiff I J)) ∧
    (∀ (A B : Set P), IsAntichainSet A → IsAntichainSet B → ∀ L : List (Set P), L.Nodup →
      (∀ C, C ∈ L ↔ IsComponent C (symmDiff A B)) → IsWalkFromTo (L.scanl symmDiff A) A B) ∧
    (∀ (A B : Set P) (hA : IsAntichainSet A) (hB : IsAntichainSet B), dC A B hA hB ≤ numComp (symmDiff A B)) ∧
    orderDiam P ≤ width P ∧ chainDiam P ≤ width P := by
  sorry

/-- Theorem 1.3: for every `k ≥ 1`, `B_k` is connected, has `3k` elements, `diam O(B_k) = k`, and
`diam C(B_k) ≤ ⌊3(k+1)/4⌋` (conditional on `OrderEdgeCriterion (Band k)` and `ChainEdgeCriterion (Band k)`). -/
theorem thm_1_3 (k : ℕ) (hk : 1 ≤ k) (hO : OrderEdgeCriterion (Band k)) (hC : ChainEdgeCriterion (Band k)) :
    IsConnPoset (Band k) ∧ Fintype.card (Band k) = 3 * k ∧ orderDiam (Band k) = k ∧
      chainDiam (Band k) ≤ ((3 * (k + 1) / 4 : ℕ) : ℕ∞) := by
  sorry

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
      ∃ dO dC : ℕ, orderDiam (Band 8) = dO ∧ chainDiam (Band 8) = dC ∧ dC + 2 ≤ dO) := by
  sorry

/-- Theorem 1.4: assuming `OrderEdgeCriterion (Pn n)` and `ChainEdgeCriterion (Pn n)` for every `n : ℕ`, for every
`n ≥ 4`, `P_n` is connected, has `2n² + 5n + 1` elements, `diam O(P_n) = 2`, and `diam C(P_n) = 4`; in particular
`P_4` is connected, has 53 elements, and has `diam C(P_4) = diam O(P_4) + 2`. -/
theorem thm_1_4
    (hO : ∀ n : ℕ, OrderEdgeCriterion (Pn n)) (hC : ∀ n : ℕ, ChainEdgeCriterion (Pn n)) :
    (∀ n : ℕ, 4 ≤ n → IsConnPoset (Pn n) ∧ Fintype.card (Pn n) = 2 * n ^ 2 + 5 * n + 1 ∧
      orderDiam (Pn n) = 2 ∧ chainDiam (Pn n) = 4) ∧
    Fintype.card (Pn 4) = 53 ∧ chainDiam (Pn 4) = orderDiam (Pn 4) + 2 := by
  sorry

/-- Theorem 1.5: for every finite poset `P`, if `diam O(P) ≤ 2` then `diam C(P) ≤ 4`
(conditional on `OrderEdgeCriterion P` and `ChainEdgeCriterion P`). -/
theorem thm_1_5 (P : Type) [Fintype P] [PartialOrder P]
    (hO : OrderEdgeCriterion P) (hC : ChainEdgeCriterion P)
    (h : orderDiam P ≤ 2) : chainDiam P ≤ 4 := by
  sorry

/-- Section 1 (disproof of Conjecture 1.1 in both directions on connected posets): conditional on
`OrderEdgeCriterion` and `ChainEdgeCriterion` for the two finite witnesses `Band 8` and `Pn 4`. -/
theorem lee_conjecture_fails
    (hOB8 : OrderEdgeCriterion (Band 8)) (hCB8 : ChainEdgeCriterion (Band 8))
    (hOP4 : OrderEdgeCriterion (Pn 4)) (hCP4 : ChainEdgeCriterion (Pn 4)) :
    ¬ LeeConjecture ∧
    (∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P) (dO dC : ℕ),
      IsConnPoset P ∧ orderDiam P = dO ∧ chainDiam P = dC ∧ dC + 1 < dO) ∧
    (∃ (P : Type) (_ : Fintype P) (_ : PartialOrder P) (dO dC : ℕ),
      IsConnPoset P ∧ orderDiam P = dO ∧ chainDiam P = dC ∧ dO + 1 < dC) := by
  sorry

end LeeDiam
