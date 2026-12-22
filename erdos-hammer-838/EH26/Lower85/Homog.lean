module

public import EH26.ProductProject

/-! Signs of a marked type are homogeneous. Seen from the middle letter y, the
sign of x < y < z depends only on the block of x and the block of z, where two
letters are in one block for y if they separate from each other strictly below
the stage at which they separate from y. This is the only geometric input of the
lower bound 3/8. -/

@[expose] public section
namespace Connect
open EH25.Opt EH26.Geo EH26.Geo.Words EH26.Geo.Words.Game EH26.Geo.RealPlane Erdos838.Geometry

structure Homog (a : Code) : Prop where
  left : ∀ x x' y z, x < y → x' < y → y < z → z ≤ a.last →
    a.edge (min x x') (max x x') < a.edge x y → a.sign x y z = a.sign x' y z
  right : ∀ x y z z', x < y → y < z → y < z' → z ≤ a.last → z' ≤ a.last →
    a.edge (min z z') (max z z') < a.edge y z → a.sign x y z = a.sign x y z'

theorem sign_clash {p q r : Pt} (u : Sign .cup p q r) (v : Sign .cap p q r) : False := by
  obtain ⟨n,h⟩ := (u.strict.and v.strict).some
  simp only [Erdos838.Extraction.Plane.signed] at h
  grind

theorem test_unique {s s' : Bool} {U V W : Triangle}
    (h : Test (dir s) U V W) (h' : Test (dir s') U V W) : s = s' := by
  have a := (h _ _ _ U.nonempty V.nonempty W.nonempty).2.2
  have b := (h' _ _ _ U.nonempty V.nonempty W.nonempty).2.2
  cases s <;> cases s'
  · rfl
  · exact (sign_clash b a).elim
  · exact (sign_clash a b).elim
  · rfl

section
variable {k c r : Nat} {A : Nat → Code}

/-- Letters in one block below the separation stage from y answer alike there. -/
theorem same_time (g : Arena k c A) (hr : r < c) {x x' y : Nat} (hx : x ≤ (A r).last)
    (hx' : x' ≤ (A r).last) (hy : y ≤ (A r).last)
    (ne : x ≠ y) (ne' : x' ≠ y)
    (h : (A r).edge (min x x') (max x x') < (A r).edge (min x y) (max x y))
    (h' : (A r).edge (min x x') (max x x') < (A r).edge (min x' y) (max x' y)) :
    g.time r x y = g.time r x' y ∧
      g.tree r (g.time r x y) x = g.tree r (g.time r x y) x' := by
  have a := g.refine r hr
  have lvl {u : Nat} (hu : u ≤ (A r).last) (n : u ≠ y) :
      g.level (g.time r u y) = (A r).edge (min u y) (max u y) ∧
      g.tree r (g.time r u y) u ≠ g.tree r (g.time r u y) y := by
    rcases Nat.lt_or_gt_of_ne n with l|l
    · have s := g.split hr l hy
      rw [Nat.min_eq_left (Nat.le_of_lt l),Nat.max_eq_right (Nat.le_of_lt l)]
      exact ⟨s.2.2.2,Nat.ne_of_lt s.2.2.1⟩
    · have s := g.split hr l hu
      rw [Nat.min_eq_right (Nat.le_of_lt l),Nat.max_eq_left (Nat.le_of_lt l)]
      unfold Arena.time
      rw [symmetric]
      exact ⟨s.2.2.2,Nat.ne_of_gt s.2.2.1⟩
  have agree (t : Nat) (ht : (A r).edge (min x x') (max x x') < g.level t) :
      g.tree r t x = g.tree r t x' := by
    have le : min x x' ≤ max x x' := by omega
    have e := (a.partition _ _ le (by omega) _).mp (((A r).same_block le _).mpr (Nat.le_refl _)) t ht
    rcases Nat.le_total x x' with l|l
    · rwa [Nat.min_eq_left l,Nat.max_eq_right l] at e
    · rw [Nat.min_eq_right l,Nat.max_eq_left l] at e
      exact e.symm
  have first {u v : Nat} (d : g.tree r (g.time r v y) u ≠ g.tree r (g.time r v y) y) :
      g.time r u y ≤ g.time r v y := by
    apply Nat.le_of_not_lt
    intro lt
    exact d ((first_answer (q:=g.tree r) (x:=u) (y:=y) ⟨_,d⟩).2 _ lt)
  obtain ⟨l1,d1⟩ := lvl hx ne
  obtain ⟨l2,d2⟩ := lvl hx' ne'
  have e1 := agree _ (l1 ▸ h)
  have e2 := agree _ (l2 ▸ h')
  exact ⟨Nat.le_antisymm (first (e2 ▸ d2)) (first (e1 ▸ d1)),e1⟩
end

/-- The stage tree is an ultrametric. -/
theorem edge_split (a : Code) {x y z : Nat} (h : x ≤ y) (h' : y ≤ z) :
    a.edge x z = max (a.edge x y) (a.edge y z) := by
  have all (j : Nat) : a.edge x z ≤ j ↔ max (a.edge x y) (a.edge y z) ≤ j := by
    rw [Nat.max_le,a.edge_le h,a.edge_le h',a.edge_le (Nat.le_trans h h')]
    constructor
    · intro f
      exact ⟨fun i l u => f i l (by omega),fun i l u => f i (by omega) u⟩
    · rintro ⟨f,g⟩ i l u
      by_cases p : i < y
      · exact f i l p
      · exact g i (by omega) u
  exact Nat.le_antisymm ((all _).mpr (Nat.le_refl _)) ((all _).mp (Nat.le_refl _))

theorem sibling_left (a : Code) {x x' y : Nat} (hx : x < y) (hx' : x' < y)
    (h : a.edge (min x x') (max x x') < a.edge x y) : a.edge x' y = a.edge x y := by
  rcases Nat.le_total x x' with l|l
  · rw [Nat.min_eq_left l,Nat.max_eq_right l] at h
    have := edge_split a l (Nat.le_of_lt hx')
    omega
  · rw [Nat.min_eq_right l,Nat.max_eq_left l] at h
    have := edge_split a l (Nat.le_of_lt hx)
    omega

theorem sibling_right (a : Code) {y z z' : Nat} (hz : y < z) (hz' : y < z')
    (h : a.edge (min z z') (max z z') < a.edge y z) : a.edge y z' = a.edge y z := by
  rcases Nat.le_total z z' with l|l
  · rw [Nat.min_eq_left l,Nat.max_eq_right l] at h
    have := edge_split a (Nat.le_of_lt hz) l
    omega
  · rw [Nat.min_eq_right l,Nat.max_eq_left l] at h
    have := edge_split a (Nat.le_of_lt hz') l
    omega

section
variable {k c r : Nat} {A : Nat → Code}

theorem Win.homog (g : Win k c A) (hr : r < c) : Homog (A r) := by
  have play (y : Nat) (hy : y ≤ (A r).last) :
      ∃ M p I, LegalPlay (A r) (g.arena.tree r) y M p I := by
    let w : Word := fun s => if s = r then Code.letter y else none
    have hw : Spells c A w := by
      intro s _
      unfold key w
      split
      · next e => rw [e,Code.rank_letter]; exact hy
      · exact Nat.zero_le _
    have e : key w r = y := by simp only [key,w,if_pos,Code.rank_letter]
    exact ⟨_,_,_,e ▸ g.plays w hw r hr⟩
  constructor
  · intro x x' y z xy xy' yz hz h
    obtain ⟨M,p,I,P⟩ := play y (by omega)
    have t := g.arena.projected hr P xy yz hz
    have t' := g.arena.projected hr P xy' yz hz
    obtain ⟨e,f⟩ := same_time g.arena hr (x:=x) (x':=x') (y:=y) (by omega) (by omega) (by omega)
      (by omega) (by omega)
      (by rw [Nat.min_eq_left (Nat.le_of_lt xy),Nat.max_eq_right (Nat.le_of_lt xy)]; exact h)
      (by rw [Nat.min_eq_left (Nat.le_of_lt xy'),Nat.max_eq_right (Nat.le_of_lt xy'),
            sibling_left (A r) xy xy' h]; exact h)
    dsimp only at t t'
    rw [← e,← f] at t'
    exact test_unique t t'
  · intro x y z z' xy yz yz' hz hz' h
    obtain ⟨M,p,I,P⟩ := play y (by omega)
    have t := g.arena.projected hr P xy yz hz
    have t' := g.arena.projected hr P xy yz' hz'
    obtain ⟨e,f⟩ := same_time g.arena hr (x:=z) (x':=z') (y:=y) hz hz' (by omega)
      (by omega) (by omega)
      (by rw [Nat.min_eq_right (Nat.le_of_lt yz),Nat.max_eq_left (Nat.le_of_lt yz)]; exact h)
      (by rw [Nat.min_eq_right (Nat.le_of_lt yz'),Nat.max_eq_left (Nat.le_of_lt yz'),
            sibling_right (A r) yz yz' h]; exact h)
    unfold Arena.time at e f
    rw [symmetric _ z,symmetric _ z'] at e
    rw [symmetric _ z] at f
    dsimp only [Arena.time] at t t'
    rw [← e,← f] at t'
    exact test_unique t t'
end

theorem marked_homog {u : Family} (m : Marked u) : ∀ a ∈ u.types, Homog a := by
  intro a ha
  obtain ⟨c,A,p,⟨g⟩⟩ := m 1 (by decide)
  have h : a ∈ (List.range c).map A := p.symm.subset (by simpa using ha)
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  exact Win.homog g (List.mem_range.mp hr)

end Connect
