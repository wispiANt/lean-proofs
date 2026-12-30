module

public import Spanning.Order22
public import Spanning.NineHit
public import Spanning.OddCentre
public import Spanning.SmallSweep

@[expose] public section
namespace Spanning
variable {n a : Nat} {T D : Digraph n}

private theorem nine_step (hn : 32 ≤ n) (d : Semicomplete D) (h : Strong D 17)
    (m : Minimum T D) (f : Floor 9 a T) (lo : 3 ≤ a) (hi : a ≤ 4) :
    ∃ V : Digraph n, Minimum V D ∧ Floor 9 (a+1) V := by
  apply sweep_step (k := 9) (by decide) (by omega) _ d h m f lo hi
  intro D T X Y L d h m b _ lo hi big nl sub ll tri low one
  exact nine_hit hn d h m b lo hi big nl sub ll tri low one

/-- At moderate orders the enhanced degree estimate gives the required
floor directly. At larger orders remove the two smaller side sizes in turn. -/
private theorem nine_floor (hn : 23 ≤ n) (d : Semicomplete D) (h : Strong D 17) :
    ∃ T : Digraph n, Minimum T D ∧ Floor 9 5 T := by
  obtain ⟨T,m,deg⟩ := exists_semidegree (k := 9) (by decide) (by omega) d h
  by_cases mid : n ≤ 31
  · have bound := extended_degree (k := 9) (l := 1) (by decide) (by omega) (by omega) d h m
    exact ⟨T,m,floor_of_degree (k := 9) (l := 1) m.1 bound⟩
  have start := floor_of_degree (k := 9) (l := 0) m.1 deg
  obtain ⟨U,mu,fu⟩ := nine_step (by omega) d h m start (by decide) (by decide)
  exact nine_step (by omega) d h mu fu (by decide) (by decide)

theorem bangJensenJordan_nine (hn : 19 ≤ n) (d : Semicomplete D) (h : Strong D 17) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T 9 := by
  by_cases short : n ≤ 21
  · exact three_orders (k := 9) (by decide) hn short d h
  by_cases special : n = 22
  · subst n
    exact bangJensenJordan_order22 d h
  obtain ⟨T,m,f⟩ := nine_floor (by omega) d h
  have six : ∃ V : Digraph n, Tournament V ∧ Subgraph V D ∧ Floor 9 6 V := by
    apply raise_floor m.1 m.2.1 f
    intro U X Y tu su fu b eq
    have size := b.size
    by_cases five : X.length = 5
    · exact odd_centre tu su h fu b five (by omega)
    obtain ⟨V,tv,sv,gone,safe⟩ := odd_centre (rev_tournament tu) (rev_subgraph su)
      (rev_strong h) fu.dual b.dual (by omega) (by omega)
    exact ⟨rev V,rev_tournament tv,rev_subgraph sv,fun c => gone c.dual,
      fun P Q c small => (safe Q P c.dual (by rwa [Nat.min_comm])).dual⟩
  obtain ⟨V,tv,sv,fv⟩ := six
  exact finish_floor h (by omega) (by omega) tv sv fv (by decide)

end Spanning
