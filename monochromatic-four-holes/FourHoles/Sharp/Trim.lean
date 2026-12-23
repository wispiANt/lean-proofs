module
public import FourHoles.Sharp.Above
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {n : Nat} {H L : Finset Point} {x : Span H} {y : Span L} {d : Drawing n}

theorem overlapSizes (eq : H ∪ L = d.R ∪ d.B) (s : Siblings H L)
    (lo : Bottom d) (hs : 7 ≤ H.card) (ls : 7 ≤ L.card) :
    (middle H y).card ≤ 10 ∧ (middle L x).card ≤ 10 := by
  have a := d.separate eq s.dis
  have b := (Finset.union_comm L H).trans eq
  rcases lt_or_gt_of_ne (a _ x.left _ y.right) with l|l
  · rcases lt_or_gt_of_ne (a _ x.right _ y.left) with r|r
    · have u : middle H y = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro p hp
        obtain ⟨ph,g,_⟩ := Finset.mem_filter.mp hp
        exact lt_asymm g (((x.bounds _ ph).2).trans_lt r)
      have v : middle L x = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro p hp
        obtain ⟨pl,_,g⟩ := Finset.mem_filter.mp hp
        exact lt_asymm g (r.trans_le (y.bounds _ pl).1)
      simp [u,v]
    rcases overlap s a x y l r with high|high
    · have w := middleBound high eq s lo hs ls
      have t := countGap d high eq s.dis lo
      omega
    · have w := middleBound high b s.symm lo ls hs
      have t := countGap d high b s.dis.symm lo
      omega
  · have u : middle H y = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨ph,_,g⟩ := Finset.mem_filter.mp hp
      exact lt_asymm g (l.trans_le (x.bounds _ ph).1)
    have v : middle L x = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨pl,g,_⟩ := Finset.mem_filter.mp hp
      exact lt_asymm g ((y.bounds _ pl).2.trans_lt l)
    simp [u,v]

theorem farOrder (eq : H ∪ L = d.R ∪ d.B) (s : Siblings H L)
    (lo : Bottom d) (hs : 22 ≤ H.card) (ls : 22 ≤ L.card)
    (left : x.lo 0 < y.lo 0) : x.hi 0 < y.hi 0 := by
  rcases lt_or_gt_of_ne (d.separate eq s.dis _ x.right _ y.right) with r|r
  · exact r
  have sub : L ⊆ middle L x := by
    intro p hp
    obtain ⟨a,b⟩ := y.bounds _ hp
    exact Finset.mem_filter.mpr ⟨hp,left.trans_le a,b.trans_lt r⟩
  have t := (overlapSizes (x := x) (y := y) eq s lo (by omega) (by omega)).2
  have g := Finset.card_le_card sub
  omega
end FourHoles.CornerGeometry
