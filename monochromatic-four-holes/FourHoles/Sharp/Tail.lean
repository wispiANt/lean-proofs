module
public import FourHoles.Sharp.Cut
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {n : Nat} {H L T : Finset Point} {x : Span H} {y : Span L} {p : Drawing n}

structure Tail (H L T : Finset Point) (y : Span L) : Prop where
  sub : T ⊆ H
  con : Consecutive H T
  omitted : ∀ r ∈ H, r ∉ T → r ∈ middle H y
  side : Before T L ∨ Before L T

theorem Tail.arc (tail : Tail H L T y) (high : Higher x y) {z : Point} (hz : z ∈ L) :
    Arc H T z := by
  intro a ha b hb r hr u v
  by_contra miss
  obtain ⟨_,l,g⟩ := Finset.mem_filter.mp (tail.omitted _ hr miss)
  rcases tail.side with left|right
  · have z := high.1 _ (tail.sub hb) r hr ((left _ hb _ y.left).trans l)
      ((left _ hb _ y.left).trans y.width) l _ hz
    apply z
    unfold precedes at v
    rw [reverseArea,neg_lt_zero] at v
    exact v
  · have z := high.1 r hr _ (tail.sub ha) (g.trans (right _ y.right _ ha)) g
      (y.width.trans (right _ y.right _ ha)) _ hz
    apply z
    unfold precedes at u
    rw [reverseArea,neg_lt_zero] at u
    exact u

theorem Tail.lower (tail : Tail H L T y) (high : Higher x y) :
    LowerClosed (H ∪ L) (T ∪ L) := by
  intro a ha b hb r hr ar rb t
  rcases Finset.mem_union.mp hr with h|h
  · apply Finset.mem_union.mpr
    by_contra bad
    obtain ⟨_,l,g⟩ := Finset.mem_filter.mp (tail.omitted _ h (fun m => bad (.inl m)))
    rcases Finset.mem_union.mp ha with u|u <;> rcases Finset.mem_union.mp hb with v|v
    · exact bad (.inl (tail.con _ u _ v _ h ar rb))
    · exact high.1 _ (tail.sub u) r h ar (ar.trans g) l _ v t
    · have q := high.1 r h _ (tail.sub v) rb g (l.trans rb) _ u
      apply q
      unfold Turn
      rw [rotate]
      exact t
    · have q := high.2 _ u _ v (ar.trans rb) (ar.trans_le (x.bounds _ h).2)
        ((x.bounds _ h).1.trans_lt rb) _ h
      unfold Turn at t
      rw [swapLast,neg_pos] at t
      exact lt_asymm q t
  exact Finset.mem_union_right _ h

theorem Tail.size (tail : Tail H L T y) (b : (middle H y).card ≤ 10) :
    H.card ≤ T.card + 10 := by
  have sub : H ⊆ T ∪ middle H y := by
    intro r hr
    by_cases t : r ∈ T
    · exact Finset.mem_union_left _ t
    exact Finset.mem_union_right _ (tail.omitted _ hr t)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left b _))

theorem rightTail (diff : SeparateX H L) (l : y.lo 0 < x.lo 0) (r : y.hi 0 < x.hi 0) :
    ∃ T, Tail H L T y ∧ x.hi ∈ T ∧ Before L T := by
  let T := H.filter fun q => y.hi 0 < q 0
  have ord : Before L T := fun a ha b hb => (y.bounds a ha).2.trans_lt (Finset.mem_filter.mp hb).2
  refine ⟨T,⟨Finset.filter_subset _ _,?_,?_,.inr ord⟩,Finset.mem_filter.mpr ⟨x.right,r⟩,ord⟩
  · intro a ha b hb p hp u _
    exact Finset.mem_filter.mpr ⟨hp,(Finset.mem_filter.mp ha).2.trans u⟩
  · intro p hp miss
    exact Finset.mem_filter.mpr ⟨hp,l.trans_le (x.bounds _ hp).1,
      lt_of_le_of_ne (le_of_not_gt (fun h => miss (Finset.mem_filter.mpr ⟨hp,h⟩))) (diff _ hp _ y.right)⟩

theorem leftTail (diff : SeparateX H L) (l : x.lo 0 < y.lo 0) (r : x.hi 0 < y.hi 0) :
    ∃ T, Tail H L T y ∧ x.lo ∈ T ∧ Before T L := by
  let T := H.filter fun q => q 0 < y.lo 0
  have ord : Before T L := fun a ha b hb => (Finset.mem_filter.mp ha).2.trans_le (y.bounds b hb).1
  refine ⟨T,⟨Finset.filter_subset _ _,?_,?_,.inl ord⟩,Finset.mem_filter.mpr ⟨x.left,l⟩,ord⟩
  · intro a ha b hb p hp _ v
    exact Finset.mem_filter.mpr ⟨hp,v.trans (Finset.mem_filter.mp hb).2⟩
  · intro p hp miss
    exact Finset.mem_filter.mpr ⟨hp,lt_of_le_of_ne (le_of_not_gt (fun h =>
      miss (Finset.mem_filter.mpr ⟨hp,h⟩))) (diff _ hp _ y.left).symm,(x.bounds _ hp).2.trans_lt r⟩
end FourHoles.CornerGeometry
