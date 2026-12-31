module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

@[expose] public section

-- Avoidance
section
open Finset
namespace MaximumTransversals

section Avoidance

variable {V Ω : Type*} [Fintype V] [Fintype Ω]

/-- Successful realizations against a specified set of pinned vertices. -/
def Realizes (G : SimpleGraph V) (size : ℕ) (pins : Finset V) : Prop :=
  ∃ I : Finset V, G.IsIndepSet (↑I : Set V) ∧ I.card = size ∧ Disjoint I pins

/-- All independent sets of maximum cardinality are meant. -/
def HitsMax (G : SimpleGraph V) (pins : Finset V) : Prop :=
  ∀ I : Finset V, G.IsIndepSet (↑I : Set V) → I.card = G.indepNum → ¬ Disjoint I pins

end Avoidance
end MaximumTransversals
end

-- Endpoint
section
/-
Expansion of every nonempty independent set bounds the transversal
number. Taking a maximum independent set as input gives the bound
max(1, n - 2α + 2), including the exact transition at half the order.
-/
open Finset
namespace MaximumTransversals.Endpoint

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V)

noncomputable def nb (S : Finset V) : Finset V := by
  classical
  exact univ.filter (fun v => ∃ u ∈ S, G.Adj u v)

omit [DecidableEq V] in
lemma mem_nb (S : Finset V) (x : V) :
    x ∈ nb G S ↔ ∃ u ∈ S, G.Adj u x := by
  classical
  simp [nb]

omit [DecidableEq V] in
lemma avoid_nb {S : Finset V} (hs : G.IsIndepSet (S : Set V)) : Disjoint S (nb G S) := by
  apply disjoint_left.mpr
  intro x hx hn
  obtain ⟨y,hy,h⟩ := (mem_nb G S x).mp hn
  exact hs hy hx h.ne h

lemma exchange {S I : Finset V} (hs : G.IsIndepSet (S : Set V))
    (hi : G.IsIndepSet (I : Set V)) (hc : I.card = G.indepNum) :
    S.card ≤ (S ∩ I).card + (nb G S ∩ I).card := by
  let J := I \ nb G S
  have ok : G.IsIndepSet (↑(S ∪ J) : Set V) := by
    intro x hx y hy ne h
    rcases mem_union.mp hx with sx|jx <;> rcases mem_union.mp hy with sy|jy
    · exact hs sx sy ne h
    · exact (mem_sdiff.mp jy).2 ((mem_nb G S _).mpr ⟨x,sx,h⟩)
    · exact (mem_sdiff.mp jx).2 ((mem_nb G S _).mpr ⟨y,sy,h.symm⟩)
    · exact hi (mem_sdiff.mp jx).1 (mem_sdiff.mp jy).1 ne h
  have a : (S ∪ J).card ≤ I.card := hc.symm ▸ ok.card_le_indepNum
  have b : (S ∩ J).card ≤ (S ∩ I).card :=
    card_le_card (inter_subset_inter (Subset.refl _) sdiff_subset)
  have c := card_sdiff_add_card_inter I (nb G S)
  rw [inter_comm I] at c
  have d := card_union_add_card_inter S J
  change J.card + _ = _ at c
  omega

lemma inherit {S I : Finset V} (hs : G.IsIndepSet (S : Set V))
    (hi : G.IsIndepSet (I : Set V)) (hc : I.card = G.indepNum)
    {d : ℕ} (h : (nb G S).card < S.card + d) :
    (nb G (S ∩ I)).card < (S ∩ I).card + d := by
  have sub : nb G (S ∩ I) ⊆ nb G S \ I := by
    intro v hv
    obtain ⟨u,hu,uv⟩ := (mem_nb G _ _).mp hv
    obtain ⟨us,ui⟩ := mem_inter.mp hu
    exact mem_sdiff.mpr ⟨(mem_nb G _ _).mpr ⟨u,us,uv⟩,fun vi => hi ui vi uv.ne uv⟩
  have := card_le_card sub
  have a := exchange G hs hi hc
  have b := card_sdiff_add_card_inter (nb G S) I
  omega

/-- If some independent set has fewer than |S| + d neighbours, a
single vertex and at most d other vertices hit all maximum sets. -/
theorem local_bound {J : Finset V} (hne : J.Nonempty)
    (hiJ : G.IsIndepSet (J : Set V)) (d : ℕ)
    (gap : (nb G J).card < J.card + d) :
    ∃ P : Finset V, HitsMax G P ∧ P.card ≤ d+1 := by
  classical
  let nice (S : Finset V) := S.Nonempty ∧ G.IsIndepSet (S : Set V) ∧
      (nb G S).card < S.card + d
  let L := univ.filter nice
  have memL (T : Finset V) : T ∈ L ↔ nice T := by simp [L]
  obtain ⟨S,hS,minS⟩ := exists_min_image L card
    ⟨J,(memL _).mpr ⟨hne,hiJ,gap⟩⟩
  obtain ⟨ne,hs,df⟩ := (memL S).mp hS
  have pos := card_pos.mpr ne
  obtain ⟨u,hu⟩ := ne
  obtain ⟨B,hB,nB⟩ := exists_subset_card_eq (min_le_right d (nb G S).card)
  refine ⟨insert u B,?_,by have := card_insert_le u B; omega⟩
  intro I hi hc dis
  have empty : S ∩ I = ∅ := by
    by_contra! h
    have hsi : G.IsIndepSet (↑(S ∩ I) : Set V) :=
      fun _ hx _ hy hn => hs (mem_inter.mp hx).1 (mem_inter.mp hy).1 hn
    have ha := minS (S ∩ I) ((memL _).mpr
      ⟨h,hsi,inherit G hs hi hc df⟩)
    have eq := eq_of_subset_of_card_le inter_subset_left ha
    exact disjoint_left.mp dis ((inter_eq_left.mp eq) hu) (mem_insert_self _ _)
  have e := exchange G hs hi hc
  rw [empty,card_empty,zero_add] at e
  have sub : B ⊆ nb G S \ I := by
    intro x hx
    exact mem_sdiff.mpr ⟨hB hx,fun xi => disjoint_left.mp dis xi (mem_insert_of_mem hx)⟩
  have b := card_le_card sub
  have a := card_sdiff_add_card_inter (nb G S) I
  omega

theorem endpoint [Nonempty V] :
    ∃ P : Finset V, HitsMax G P ∧
      P.card ≤ (Fintype.card V + 1 - 2 * G.indepNum) + 1 := by
  obtain ⟨J,hJ⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := G)
  have pos : 0 < Fintype.card V := Fintype.card_pos
  have a := hJ.card_eq
  have b := card_le_univ (J ∪ nb G J)
  rw [card_union_of_disjoint (avoid_nb G hJ.isIndepSet)] at b
  have nJ : J.Nonempty := by
    obtain ⟨u⟩ := ‹Nonempty V›
    have hu : G.IsIndepSet (↑({u} : Finset V) : Set V) := by
      intro x hx y hy ne
      simp only [mem_coe,mem_singleton] at hx hy
      exact False.elim (ne (hx.trans hy.symm))
    have h1 := hu.card_le_indepNum
    rw [card_singleton] at h1
    exact card_pos.mp (by omega)
  exact local_bound G nJ hJ.isIndepSet _ (by omega)

end MaximumTransversals.Endpoint
end

-- Copies
section
/-
Complete joins and exact padding. A lower bound proportional to
the order at a single graph of each optimum k suffices for all
larger orders, losing at most a factor two.
-/

open Finset
namespace MaximumTransversals.Copies

variable {V : Type} [Fintype V] [DecidableEq V]
abbrev W (V : Type) (t r : ℕ) := (Fin t × V) ⊕ Fin r
variable (G : SimpleGraph V) (t r : ℕ)

def relation : W V t r → W V t r → Prop
  | .inl (i,x), .inl (j,y) => i ≠ j ∨ G.Adj x y
  | _, _ => True

def graph : SimpleGraph (W V t r) where
  Adj v w := v ≠ w ∧ relation G t r v w
  symm := by
    constructor
    intro v w h
    refine ⟨Ne.symm h.1,?_⟩
    obtain (⟨i,x⟩|u) := v <;> obtain (⟨j,y⟩|z) := w
    · exact h.2.imp Ne.symm SimpleGraph.Adj.symm
    all_goals trivial
  loopless := ⟨fun _ h => h.1 rfl⟩

def inc (i : Fin t) : V ↪ W V t r := ⟨fun x => .inl (i,x), by
    intro x y he
    simpa using he⟩
omit [DecidableEq V] in
lemma order : Fintype.card (W V t r) = t * Fintype.card V + r := by
  simp [W,Fintype.card_prod,Fintype.card_sum]

def part (S : Finset (W V t r)) (i : Fin t) : Finset V :=
  univ.filter (fun x => Sum.inl (i,x) ∈ S)

omit [Fintype V] [DecidableEq V] in
lemma lift (i : Fin t) {S : Finset V} (hs : G.IsIndepSet (S : Set V)) :
    (graph G t r).IsIndepSet (↑(S.map (inc t r i)) : Set (W V t r)) := by
  intro u hu v hv ne h
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
  rcases h.2 with he|adj
  · exact he rfl
  · exact hs hx hy adj.ne adj

lemma restrict (i : Fin t) {S : Finset (W V t r)}
    (hs : (graph G t r).IsIndepSet (S : Set (W V t r))) :
    G.IsIndepSet (↑(part t r S i) : Set V) := by
  intro x hx y hy ne adj
  have n : (Sum.inl (i,x) : W V t r) ≠ .inl (i,y) := by simp [ne]
  exact hs (mem_filter.mp hx).2 (mem_filter.mp hy).2 n ⟨n,Or.inr adj⟩

lemma cap (k : 1 ≤ G.indepNum) {S : Finset (W V t r)}
    (hs : (graph G t r).IsIndepSet (S : Set (W V t r))) :
    S.card ≤ G.indepNum := by
  by_cases ne : S.Nonempty
  · obtain ⟨(⟨i,x⟩|u),hx⟩ := ne
    · have sub : S ⊆ (part t r S i).map (inc t r i) := by
        rintro (⟨j,y⟩|v) hy
        · have eq : i = j := by
            by_contra ng
            have nn : (Sum.inl (i,x) : W V t r) ≠ .inl (j,y) := by simp [ng]
            exact hs hx hy nn ⟨nn,Or.inl ng⟩
          subst j
          exact mem_map.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩
        · exact False.elim (hs hx hy (by simp) ⟨by simp,True.intro⟩)
      refine (card_le_card sub).trans ?_
      rw [card_map]
      exact (restrict G t r i hs).card_le_indepNum
    · have sub : S ⊆ {Sum.inr u} := by
        intro w hw
        apply mem_singleton.mpr
        by_contra n
        apply hs hx hw (Ne.symm n)
        exact ⟨Ne.symm n,by cases w <;> trivial⟩
      exact (card_le_card sub).trans (by simpa using k)
  · simp [not_nonempty_iff_eq_empty.mp ne]

theorem number (tc : 0 < t) (k : 1 ≤ G.indepNum) :
    (graph G t r).indepNum = G.indepNum := by
  obtain ⟨S,hs⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := graph G t r)
  apply le_antisymm
  · rw [← hs.card_eq]
    exact cap G t r k hs.isIndepSet
  obtain ⟨J,hj⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := G)
  have a := (lift G t r ⟨0,tc⟩ hj.isIndepSet).card_le_indepNum
  rwa [card_map,hj.card_eq] at a

lemma part_hits (tc : 0 < t) (k : 1 ≤ G.indepNum)
    {D : Finset (W V t r)} (hd : HitsMax (graph G t r) D) (i : Fin t) :
    HitsMax G (part t r D i) := by
  intro I hi hc dis
  apply hd (I.map (inc t r i)) (lift G t r i hi)
  · rw [card_map,hc,number G t r tc k]
  apply disjoint_left.mpr
  intro w hw h
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hw
  exact disjoint_left.mp dis hx (mem_filter.mpr ⟨mem_univ _,h⟩)

lemma part_sum (D : Finset (W V t r)) :
    ∑ i : Fin t, (part t r D i).card ≤ D.card := by
  let L (i : Fin t) := (part t r D i).map (inc t r i)
  have sep : (↑(univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint L := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro w wi wj
    obtain ⟨x,_,rfl⟩ := mem_map.mp wi
    obtain ⟨y,_,eq⟩ := mem_map.mp wj
    change (Sum.inl (j,y) : W V t r) = Sum.inl (i,x) at eq
    exact ne (congrArg Prod.fst (Sum.inl.inj eq.symm))
  have sub : univ.biUnion L ⊆ D := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hi
    exact (mem_filter.mp hv).2
  have b := card_le_card sub
  rw [card_biUnion sep] at b
  simpa [L] using b

theorem hits (tc : 0 < t) (k : 1 ≤ G.indepNum) (b : ℝ)
    (strong : ∀ F, HitsMax G F → b * Fintype.card V ≤ (F.card : ℝ))
    {D : Finset (W V t r)} (hd : HitsMax (graph G t r) D) :
    b * (t * (Fintype.card V : ℝ)) ≤ D.card := by
  calc
    _ = ∑ _i : Fin t, b * Fintype.card V := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    _ ≤ ∑ i : Fin t, ((part t r D i).card : ℝ) :=
      sum_le_sum (fun i _ => strong _ (part_hits G t r tc k hd i))
    _ ≤ D.card := by exact_mod_cast part_sum t r D

/-- The order can be prescribed arbitrarily above the original order. -/
theorem extend_order [Nonempty V] (k : 1 ≤ G.indepNum)
    (N : ℕ) (fits : Fintype.card V ≤ N) (b : ℝ) (bp : 0 ≤ b)
    (strong : ∀ F, HitsMax G F → b * Fintype.card V ≤ (F.card : ℝ)) :
    ∃ (U : Type) (_ : Fintype U) (H : SimpleGraph U),
      Fintype.card U = N ∧ H.indepNum = G.indepNum ∧
        ∀ F, HitsMax H F → b/2 * N ≤ (F.card : ℝ) := by
  let n := Fintype.card V
  let a := N / n
  let z := N % n
  have pos : 0 < n := Fintype.card_pos
  have ap : 1 ≤ a := (Nat.le_div_iff_mul_le pos).mpr (by simpa using fits)
  have eq : a * n + z = N := by
    rw [mul_comm]
    exact Nat.div_add_mod _ _
  have half : N ≤ 2 * (a * n) := by
    have low : n ≤ a * n := by simpa using Nat.mul_le_mul_right n ap
    have small : z < n := Nat.mod_lt _ pos
    omega
  refine ⟨W V a z,inferInstance,graph G a z,(order a z).trans eq,number G a z ap k,?_⟩
  intro F hf
  have h : (N : ℝ) ≤ 2 * (a * (Fintype.card V : ℝ)) := by exact_mod_cast half
  apply le_trans _ (hits G a z ap k b strong hf)
  linarith [mul_le_mul_of_nonneg_left h bp]

end MaximumTransversals.Copies
end

-- NestTransfer
section
/-
Transfer from any eventual family of the prescribed exact targets to all
positive targets and every larger order. The only graph construction
imported here is the complete join with padding.
-/

open Finset
open scoped Classical
namespace Nested
open MaximumTransversals

/-- A graph with enough density and a uniform hitting fraction. -/
def Unpadded (c β : ℝ) (k : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    c * Fintype.card V ≤ k ∧ G.indepNum = k ∧
      ∀ P, HitsMax G P → β * Fintype.card V ≤ (P.card : ℝ)

/-- The target statement for a prescribed order N and optimum k. -/
def Exact (δ : ℝ) (N k : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    Fintype.card V = N ∧ G.indepNum = k ∧ ∀ P, HitsMax G P → δ*N ≤ P.card

variable {c β δ : ℝ} {k N : ℕ}

theorem Unpadded.pad (a : Unpadded c β k) (hc : 0 < c) (hb : 0 ≤ β)
    (hk : 1 ≤ k) (room : (k : ℝ) ≤ c*N) : Exact (β/2) N k := by
  obtain ⟨V,fi,G,low,rfl,strong⟩ := a
  obtain ⟨J,hJ⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := G)
  have size := hJ.card_eq
  have inhabited : Nonempty V :=
    Fintype.card_pos_iff.mp (by have := card_le_univ J; omega)
  have fit : Fintype.card V ≤ N := by
    exact_mod_cast le_of_mul_le_mul_left (low.trans room) hc
  exact Copies.extend_order G hk N fit β hb strong

theorem Unpadded.lower (a : Unpadded c β k) (small : δ ≤ β) : Unpadded c δ k := by
  obtain ⟨V,fi,G,low,eq,strong⟩ := a
  exact ⟨V,fi,G,low,eq,fun P hp =>
    (mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)).trans (strong P hp)⟩

/-- The edgeless k-vertex graph handles each bounded optimum. -/
theorem small_graph (hc : c ≤ 1) (tiny : β*k ≤ 1) : Unpadded c β k := by
  let G : SimpleGraph (Fin k) := ⊥
  have full : G.IsIndepSet (↑(univ : Finset (Fin k)) : Set (Fin k)) :=
    fun _ _ _ _ _ e => e
  have order : (univ : Finset (Fin k)).card = k := by simp
  have value : G.indepNum = k := by
    obtain ⟨I,hI⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := G)
    exact le_antisymm (hI.card_eq.symm.le.trans ((card_le_univ I).trans (Fintype.card_fin k).le))
      (order.symm.le.trans full.card_le_indepNum)
  refine ⟨Fin k,inferInstance,G,?_,value,?_⟩
  · rw [Fintype.card_fin]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hc
  · intro P hit
    rw [Fintype.card_fin]
    have ne : P ≠ ∅ := by
      intro eq
      exact hit _ full (order.trans value.symm) (by simp [eq])
    exact tiny.trans (by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr ne))

/-- The only input here is an unpadded family for every sufficiently
large integer k, with the same two positive fractions throughout. -/
theorem all_orders {k₀ : ℕ} (hc : 0 < c) (hc' : c ≤ 1) (hb : 0 < β)
    (eventual : ∀ k ≥ k₀, Unpadded c β k) :
    ∃ b : ℝ, 0 < b ∧ ∀ N k : ℕ, 1 ≤ k → (k : ℝ) ≤ c*N → Exact b N k := by
  let u := min β (1/((k₀:ℝ)+1))
  have pos : 0 < u := lt_min hb (by positivity)
  refine ⟨u/2, by positivity, ?_⟩
  intro N k hk fit
  apply Unpadded.pad _ hc pos.le hk fit
  by_cases large : k₀ ≤ k
  · exact (eventual k large).lower (min_le_left _ _)
  · apply small_graph hc'
    apply le_trans (mul_le_mul_of_nonneg_right
      (show u ≤ 1 / ((k₀:ℝ)+1) from min_le_right _ _) (Nat.cast_nonneg _))
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),one_mul]
    have : (k : ℝ) ≤ k₀ := by exact_mod_cast (Nat.le_of_not_ge large)
    linarith

/-- The order and hitting estimates can use the copy count instead
of the vertex count. All constants here precede the choice of k. -/
theorem by_copy_count {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (bound : (Fintype.card V : ℝ) ≤ a*n) (value : G.indepNum = k)
    (target : c * (a*n) ≤ k) (strong : ∀ P, HitsMax G P → b*n ≤ P.card) :
    Unpadded c (b/a) k := by
  refine ⟨V,inferInstance,G,(mul_le_mul_of_nonneg_left bound hc).trans target,value,?_⟩
  intro P hit
  apply le_trans _ (strong P hit)
  apply le_trans (mul_le_mul_of_nonneg_left bound (div_pos hb ha).le)
  rw [← mul_assoc, div_mul_cancel₀ _ ha.ne']

/-- The counting inequalities of the seed allow any fixed slope below 1/2. -/
theorem seed_density (hc : 0 < c) (hc' : c < 1/2) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ q s : ℕ, 2^d*q ≤ 2*(2^d+3)*s → c*q ≤ s := by
  have pos : 0 < 1-2*c := by linarith
  obtain ⟨t,ht⟩ := exists_nat_gt (6*c/(1-2*c))
  refine ⟨t,fun d hd q s close => ?_⟩
  have lo : (t : ℝ) ≤ 2^d := by exact_mod_cast hd.trans (Nat.lt_two_pow_self.le)
  have base : c * (2*(2^d+3)) ≤ 2^d := by
    have := (div_lt_iff₀ pos).mp ht
    nlinarith
  have near : (2:ℝ)^d*q ≤ 2*(2^d+3)*s := by exact_mod_cast close
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^d by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left near hc.le,
    mul_le_mul_of_nonneg_right base (Nat.cast_nonneg s : (0:ℝ) ≤ s)]

/-- A direct conditional reduction to a uniform large-k result. -/
theorem exact_reduction
    (input : ∀ c : ℝ, 0 < c → c < 1/2 → ∃ β : ℝ, 0 < β ∧
      ∃ k₀ : ℕ, ∀ k ≥ k₀, Unpadded c β k) :
    ∀ c : ℝ, 0 < c → c < 1/2 → ∃ b : ℝ, 0 < b ∧
      ∀ N k : ℕ, 1 ≤ k → (k : ℝ) ≤ c*N →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        Fintype.card V = N ∧ G.indepNum = k ∧ ∀ P, HitsMax G P → b*N ≤ P.card := by
  intro c hc hc'
  obtain ⟨β,hb,_,h⟩ := input c hc hc'
  exact all_orders hc (by linarith) hb h

end Nested
end
