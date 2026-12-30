module

public import Spanning.ShortBaseEdge
public import Spanning.ShortBaseFifty

@[expose] public section
namespace Spanning.Short
open PairTwo PairMore
variable {n k a : Nat} {D T : Digraph n} {X Y : List (Fin n)} {M : Fin n → Nat} {d : Nat}

def Protected (d : Nat) (T : Digraph n) (k : Nat) (M : Fin n → Nat) : Prop :=
  (∀ i, k + M i ≤ indeg T i ∧ k + M i ≤ indeg (rev T) i) ∧
    Cap T k ((n+1-k)/2) (limit d) ∧ Cap (rev T) k ((n+1-k)/2) (limit d)

theorem Protected.dual (p : Protected d T k M) : Protected d (rev T) k M :=
  ⟨fun i => (p.1 i).symm,p.2.2,p.2.1⟩

private theorem move (hd : 9 ≤ d ∧ d ≤ 12) (hk : k = 2*d) (hn : n = 5*d)
    (bound : ∀ i, M i ≤ 3) (total : Limit M (allowance d))
    (triple : d = 10 → ∀ L : List (Fin n), L.Nodup → L.length = 3 → (L.map M).sum ≤ 8)
    (t : Tournament T) (sub : Subgraph T D) (h : Strong D (2*k-1)) (pr : Protected d T k M)
    (b : Bad k T X Y) (f : Floor k X.length T) (large : d+1 ≤ X.length) (fifty : d = 10 → 12 ≤ X.length) :
    ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ Protected d V k M ∧ ¬ Bad k V X Y ∧
      ∀ P Q, Bad k V P Q → min P.length Q.length ≤ X.length → Bad k T P Q := by
  obtain ⟨x,hx,y,hy,e,p,q⟩ := edge hd hk hn bound total triple t h b f large fifty pr.2.1
  obtain ⟨tw,sw,tr,_⟩ := flip_spec t sub (x := x) (y := y) ⟨b.cross x hx y hy,e⟩
  have side := (f _ _ b).2
  have cl : limit d ≤ d := by unfold limit; omega
  have size := full_size b f (by omega)
  have safe := fun U V (c : Bad k (flip T x y) U V) =>
    safe_all t b f hx hy (by omega) (by omega) (by omega) c
  have := (pr.1 y).2
  refine ⟨_,tw,sw,⟨?_,keep_caps t b f hx hy (by omega) (by omega) (by omega) (by omega)
    (by omega) pr.2.1 pr.2.2 safe⟩,fun c => tw.2 x y (c.cross x hx y hy) (.inl ⟨rfl,rfl⟩),
      fun U V c _ => safe U V c⟩
  intro i
  obtain ⟨left,right⟩ := pr.1 i
  have := indeg_add_rev tw i
  have := indeg_add_rev t i
  have := i.isLt
  by_cases ix : i = x
  · subst i
    have := six_wins_bound t b.nx b.ny (b.disjoint t) x (b.cross x hx)
    have := tr.2.1
    omega
  by_cases iy : i = y
  · subst i
    have bound := six_wins_bound (rev_tournament t) b.ny b.nx
      (b.dual.disjoint (rev_tournament t)) y (b.dual.cross y hy)
    change entries T Y y + X.length + indeg (rev T) y < n at bound
    have := tr.2.2.1
    omega
  have := tr.2.2.2 i ix iy
  omega

theorem finish (hd : 9 ≤ d ∧ d ≤ 12) (hk : k = 2*d) (hn : n = 5*d)
    (bound : ∀ i, M i ≤ 3) (total : Limit M (allowance d))
    (triple : d = 10 → ∀ L : List (Fin n), L.Nodup → L.length = 3 → (L.map M).sum ≤ 8) (h : Strong D (2*k-1))
    (t : Tournament T) (sub : Subgraph T D) (deg : ∀ i, k+((d-1)/2) ≤ indeg T i ∧ k+((d-1)/2) ≤ indeg (rev T) i)
    (f : Floor k a T) (large : d+1 ≤ a) (fifty : d = 10 → 12 ≤ a) :
    ∃ V, Tournament V ∧ Subgraph V D ∧ Strong V k ∧ ∀ z, Mark V (k+M z-1) z := by
  have cap (W : Digraph n) (tw : Tournament W) (dw : ∀ i, k+((d-1)/2) ≤ indeg W i) :
      Cap W k ((n+1-k)/2) (limit d) := by
    intro U V c _ i hi
    have := six_wins_bound tw c.nx c.ny (c.disjoint tw) i (c.cross i hi)
    have := dw i
    have := c.size
    unfold limit
    omega
  have protectedT : Protected d T k M :=
    ⟨fun i => by have := deg i; have := bound i; omega,
     cap T t (fun i => (deg i).1),cap _ (rev_tournament t) (fun i => (deg i).2)⟩
  have step (j : Nat) :
      ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ Protected d V k M ∧ Floor k (a+j) V := by
    induction j with
    | zero => exact ⟨T,t,sub,protectedT,f⟩
    | succ j ih =>
      obtain ⟨W,tw,sw,mw,fw⟩ := ih
      apply raise_floor_with (G := fun U => Protected d U k M) mw tw sw fw
      intro U X Y tu su mu fu b eq
      by_cases xy : X.length ≤ Y.length
      · rw [Nat.min_eq_left xy] at eq
        rw [← eq] at fu ⊢
        exact move hd hk hn bound total triple tu su h mu b fu (by omega) (by omega)
      rw [Nat.min_eq_right (by omega)] at eq
      rw [← eq] at fu ⊢
      obtain ⟨V,tv,sv,mv,gone,safe⟩ := move hd hk hn bound total triple (rev_tournament tu)
        (rev_subgraph su) (rev_strong h) mu.dual b.dual fu.dual (by omega) (by omega)
      refine ⟨rev V,rev_tournament tv,rev_subgraph sv,mv.dual,fun c => gone c.dual,?_⟩
      intro P Q c bound
      exact (safe Q P c.dual (by rwa [Nat.min_comm])).dual
  obtain ⟨V,tv,sv,mv,fv⟩ := step (n+1)
  refine ⟨V,tv,sv,strong_of_floor tv (by omega) ?_,?_⟩
  · intro P Q b
    obtain ⟨l,r⟩ := fv P Q b
    omega
  intro z
  obtain ⟨l,r⟩ := mv.1 z
  exact mark_of_degree (by omega) (by omega)

theorem base_marked (hd : 9 ≤ d ∧ d ≤ 12) (hk : k = 2*d) (hn : n = 5*d)
    (bound : ∀ i, M i ≤ 3) (total : Limit M (if d=10 then 10 else 8))
    (triple : d = 10 → ∀ L : List (Fin n), L.Nodup → L.length = 3 → (L.map M).sum ≤ 8)
    (sc : Semicomplete D) (h : Strong D (2*k-1)) :
    ∃ T, Tournament T ∧ Subgraph T D ∧ Strong T k ∧ ∀ i, Mark T (k+M i-1) i := by
  by_cases ten : d = 10
  · subst d k
    obtain ⟨T,t,sub,bal,f⟩ := Fifty.twelve_floor hn sc h
    exact finish hd rfl hn bound total triple h t sub bal f (by decide) (by omega)
  obtain ⟨T,m⟩ := exists_minimum sc
  have deg := extended_degree (k := k) (l := (d-1)/2) (by omega) (by omega) (by omega) sc h m
  exact finish hd hk hn bound total triple h m.1 m.2.1 deg (floor_of_degree m.1 deg)
    (by omega) (by omega)

end Spanning.Short
