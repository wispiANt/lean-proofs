module

public import Spanning.SevenLow
public import Spanning.SmallFlip
public import Spanning.Middle
public import Spanning.FiveSmall

@[expose] public section
namespace Spanning
variable {n k a : Nat} {T D : Digraph n} {X Y : List (Fin n)}

/-- Local input needed for a sweep preserving degree optimality. -/
def SmallHit (n k a : Nat) : Prop :=
  ∀ {D T : Digraph n} {X Y L : List (Fin n)}, Semicomplete D → Strong D (2*k-1) →
    Minimum T D → Bad k T X Y → X.length = a → 3 ≤ X.length → X.length ≤ 4 →
    2*k ≤ Y.length → L.Nodup → L ⊆ X → 2 ≤ L.length → (X.length = 3 → 3 ≤ L.length) →
    (∀ x ∈ L, indeg T x = k) → (∀ x ∈ L, entries T X x = 1) →
    ∃ x ∈ L, ∃ y ∈ Y, D y x ∧ 2 ≤ entries T Y y ∧ indeg T y = k+1

private theorem sweep_move (hk : 1 ≤ k) (hn : 3*k+3 ≤ n) (hit : SmallHit n k a) (d : Semicomplete D) (h : Strong D (2*k-1))
    (m : Minimum T D) (b : Bad k T X Y) (f : Floor k X.length T)
    (lo : 3 ≤ X.length) (hi : X.length ≤ 4) (eq : X.length = a) :
    ∃ V : Digraph n, Minimum V D ∧ ¬ Bad k V X Y ∧
      ∀ P Q, Bad k V P Q → min P.length Q.length ≤ X.length → Bad k T P Q := by
  have deg := minimum_indeg (k := k) (by omega) (by omega) d h m
  have big : 2*k ≤ Y.length := by have := b.size; omega
  obtain ⟨L,nl,sub,ll,tri,low⟩ := seven_low m.1 deg b f lo hi
  obtain ⟨x,hx,y,hy,e,q,dy⟩ := hit d h m b eq lo hi big nl sub ll tri
    (fun i hi => (low i hi).1) (fun i hi => (low i hi).2.1)
  have arc : Flex T D x y := ⟨b.cross x (sub hx) y hy,e⟩
  obtain ⟨t,s,tr,_⟩ := flip_spec m.1 m.2.1 arc
  have cost := transfer_potential tr
  have dx := (low x hx).1
  have best : Minimum (flip T x y) D := by
    refine ⟨t,s,?_⟩
    intro U tu su
    have := m.2.2 U tu su
    omega
  exact ⟨_,best,fun c => t.2 x y (c.cross x (sub hx) y hy) (.inl ⟨rfl,rfl⟩),
    fun _ _ => small_flip m.1 b f hi big nl ll sub (fun i hi => (low i hi).2.2) hx hy q dy⟩

theorem sweep_step (hk : 1 ≤ k) (hn : 3*k+3 ≤ n) (hit : SmallHit n k a) (d : Semicomplete D) (h : Strong D (2*k-1))
    (m : Minimum T D) (f : Floor k a T) (lo : 3 ≤ a) (hi : a ≤ 4) :
    ∃ V : Digraph n, Minimum V D ∧ Floor k (a+1) V := by
  suffices ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ Minimum V D ∧ Floor k (a+1) V by
    obtain ⟨V,_,_,mv,fv⟩ := this
    exact ⟨V,mv,fv⟩
  apply raise_floor_with (G := fun U => Minimum U D) m m.1 m.2.1 f
  intro U P Q _ _ mu fu b eq
  by_cases pq : P.length ≤ Q.length
  · rw [Nat.min_eq_left pq] at eq
    rw [← eq] at fu ⊢
    obtain ⟨V,mv,gone,safe⟩ := sweep_move hk hn hit d h mu b fu (by omega) (by omega) eq
    exact ⟨V,mv.1,mv.2.1,mv,gone,safe⟩
  rw [Nat.min_eq_right (by omega)] at eq
  rw [← eq] at fu ⊢
  have dr : Semicomplete (rev D) := ⟨d.1,fun x y ne => (d.2 x y ne).symm⟩
  obtain ⟨V,mv,gone,safe⟩ := sweep_move hk hn hit dr (rev_strong h) (rev_minimum mu) b.dual fu.dual (by omega) (by omega) eq
  refine ⟨rev V,rev_tournament mv.1,rev_subgraph mv.2.1,rev_minimum mv,fun c => gone c.dual,?_⟩
  intro A B c bound
  exact (safe B A c.dual (by rwa [Nat.min_comm])).dual

end Spanning
