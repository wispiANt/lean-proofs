module

public import AlonThree.Trials

@[expose] public section

/-! Padding and relabelling. The old vertices may sit anywhere in the
target type. Every new vertex is joined to all vertices of other colors. -/

namespace AlonThree
open Finset

variable {V W : Type} [Nonempty V]
  (G : SimpleGraph V) (e : V ↪ W) (c : W → Fin 3)

noncomputable def pad : SimpleGraph W where
  Adj x y := c x ≠ c y ∧
    ((x ∈ Set.range e ∧ y ∈ Set.range e) → G.Adj (Function.invFun e x) (Function.invFun e y))
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hy => (h.2 hy.symm).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem pad_colorable : (pad G e c).Colorable 3 :=
  ⟨SimpleGraph.Coloring.mk c fun h => h.1⟩

theorem pad_lift {I : Finset V} (hi : G.IsIndepSet I) :
    (pad G e c).IsIndepSet (I.map e) := by
  intro x hx y hy ne adj
  obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
  have h := adj.2 ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
  rw [Function.leftInverse_invFun e.injective u, Function.leftInverse_invFun e.injective v] at h
  exact hi hu hv h.ne h

variable [Fintype V] [Fintype W] [DecidableEq W]
  (proper : ∀ ⦃x y⦄, G.Adj x y → c (e x) ≠ c (e y))
  (small : ∀ i, (univ.filter fun x => c x = i).card < G.indepNum)

include proper small in
theorem pad_rigid {J : Finset W} (hj : (pad G e c).IsIndepSet J)
    (hl : G.indepNum ≤ J.card) :
    ∃ I : Finset V, G.IsNIndepSet G.indepNum I ∧ J = I.map e := by
  classical
  have old : ∀ x ∈ J, x ∈ Set.range e := by
    intro x hx
    by_contra hn
    have sub : J ⊆ univ.filter fun y => c y = c x := by
      intro y hy
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra hne
      exact hj hy hx (fun he => hne (congrArg c he)) ⟨hne, fun h => (hn h.2).elim⟩
    exact (small (c x)).not_ge (hl.trans (card_le_card sub))
  let I := univ.filter fun x => e x ∈ J
  have he : J = I.map e := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, rfl⟩ := old x hx
      exact mem_map.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp hy).2
  have hi : G.IsIndepSet I := by
    intro x hx y hy ne adj
    apply hj (mem_filter.mp hx).2 (mem_filter.mp hy).2 (e.injective.ne ne)
    refine ⟨proper adj, fun _ => ?_⟩
    rwa [Function.leftInverse_invFun e.injective x, Function.leftInverse_invFun e.injective y]
  rw [he, card_map] at hl
  exact ⟨I, ⟨hi, le_antisymm hi.card_le_indepNum hl⟩, he⟩

include proper small in
theorem pad_indepNum : (pad G e c).indepNum = G.indepNum := by
  obtain ⟨I, hi⟩ := G.exists_isNIndepSet_indepNum
  have hl := (pad_lift G e c hi.isIndepSet).card_le_indepNum
  rw [card_map, hi.card_eq] at hl
  obtain ⟨J, hj⟩ := (pad G e c).exists_isNIndepSet_indepNum
  obtain ⟨K, hk, h⟩ := pad_rigid G e c proper small hj.isIndepSet (hj.card_eq.symm ▸ hl)
  rw [← hj.card_eq, h, card_map, hk.card_eq]

variable [DecidableEq V]
include proper small in
/-- As long as the padded size is at most twice the old size, half the
original exponent per vertex suffices. New vertices can share an arbitrary
old erasure object since the lifted witnesses never use them. -/
theorem pad_erasure {p a : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (ha : 0 ≤ a)
    (size : Fintype.card W ≤ 2 * Fintype.card V) (b : ErasureBound G p a) :
    Nonempty (ErasureBound (pad G e c) p (a / 2)) := by
  refine of_object_trials hp hp' (Function.invFun e) id b.weight b.nonneg b.cover b.failure ?_ ?_
  · apply b.small.trans
    apply Real.exp_le_exp.mpr
    have h : (Fintype.card W : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by exact_mod_cast size
    linarith [mul_le_mul_of_nonneg_left h ha]
  · intro E hn
    obtain ⟨I, hi, hd⟩ := b.survive E hn
    refine ⟨I.map e, ⟨pad_lift G e c hi.isIndepSet, ?_⟩, ?_⟩
    · rw [card_map, hi.card_eq, pad_indepNum G e c proper small]
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      rw [Function.leftInverse_invFun e.injective y]
      exact fun hm => disjoint_left.mp hd hm hy

end AlonThree
