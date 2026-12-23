module
public import FourHoles.Sharp.Boundary
@[expose] public section
namespace FourHoles.CornerGeometry.Window
variable {n o l i j : Nat} {m : Mode} {d : Drawing n}
theorem topCovered (w : Window n o l) (mode : m = .same ∨ m = .different)
    (b : j < l) (p : covered d m (o+i) (o+j)) : covered (view d w) m i j := by
  obtain ⟨k,_,_,_,g⟩ := p
  have t : o+i < k ∧ k < o+j ∧ ¬d.up (o+i) k (o+j) := by rcases mode with rfl|rfl <;> exact g
  refine ⟨k-o,by omega,by omega,by omega,?_⟩
  have h : i < k-o ∧ k-o < j ∧ ¬(view d w).up i (k-o) j := by
    refine ⟨by omega,by omega,?_⟩
    change ¬d.up (o+i) (o+(k-o)) (o+j)
    rw [show o+(k-o) = k by omega]
    exact t.2.2
  rcases mode with rfl|rfl <;> exact h

theorem topView (w : Window n o l) (mode : m = .same ∨ m = .different)
    (hi : Top d m) : Top (view d w) m := by
  constructor
  · intro i j a b p q
    exact topCovered w mode b (hi.pair _ _ (by omega) (w.index b)
      ((fcView d m w (a.trans b)).mp p) ((fcView d m w b).mp q))
  · intro i j k a b c p q r t
    exact (hi.cup (o+i) (o+j) (o+k) (by omega) (by omega) (w.index c)
      (mt (fcView d m w (by omega : i < l)).mpr p) (mt (fcView d m w (b.trans c)).mpr q)
      (mt (fcView d m w c).mpr r) t).imp (topCovered w mode (b.trans c)) (topCovered w mode c)

theorem atMostNine (lo : Bottom d) (mode : m = .same ∨ m = .different)
    (hi : Top d m) : n ≤ 9 := by
  by_contra h
  have w : Window n 0 10 := ⟨by decide,by omega⟩
  have t := topView w mode hi
  apply twoSidedBound _ (bottomView d w lo)
  rcases mode with rfl|rfl
  · exact .inl t
  · exact .inr t
end FourHoles.CornerGeometry.Window
