module
public import FourHoles.Sharp.Interval
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {n o l i j k : Nat} (d : Drawing n) (m : Mode)

theorem rightOutside (a : i < k) (b : j < k) (c : k < n)
    (ab : i ≠ j) (p : d.below i k) (q : d.below k j) : ¬d.up i j k := by
  rcases lt_or_gt_of_ne ab with h|h
  · have s := (heights _ _ _ (d.sorted h (b.trans c)) (d.sorted b c)).2.1
    exact (s.resolve_left (not_not.mpr (lt_trans p q))).resolve_left (not_lt.mpr (le_of_lt q))
  · have s := (heights _ _ _ (d.sorted h (a.trans c)) (d.sorted a c)).2.2
    have t := (s.resolve_left (not_lt.mpr (le_of_lt (lt_trans p q)))).resolve_left (not_not.mpr p)
    unfold Drawing.up Turn
    rw [reverseArea]
    exact not_lt.mpr (neg_nonpos.mpr t.le)

theorem leftOutside (a : k < i) (b : k < j) (c : i < n) (e : j < n)
    (ab : i ≠ j) (p : d.below i k) (q : d.below k j) : d.up i j k := by
  unfold Drawing.up Turn
  rw [rotate (d.p k) (d.p i) (d.p j)]
  rcases lt_or_gt_of_ne ab with h|h
  · have s := (heights _ _ _ (d.sorted a c) (d.sorted h e)).2.2
    exact (s.resolve_left (not_lt.mpr (le_of_lt p))).resolve_left (not_not.mpr (lt_trans p q))
  · have s := (heights _ _ _ (d.sorted b e) (d.sorted h c)).2.1
    have t := (s.resolve_left (not_not.mpr q)).resolve_left (not_lt.mpr (le_of_lt (lt_trans p q)))
    rw [swapLast,neg_pos]
    exact lt_of_le_of_ne (le_of_not_gt t) (d.nz b h c)

namespace Window
def outer (n o l : Nat) := (m = .first ∧ o = 0) ∨ (m = .corner ∧ o+l = n)

theorem coveredView (w : Window n o l) (edge : outer m n o l) (a : i < l) (b : j < l)
    (p : covered d m (o+i) (o+j)) : covered (view d w) m i j := by
  obtain ⟨k,c,u,v,g⟩ := p
  have t : o ≤ k ∧ k < o+l := by
    rcases edge with ⟨rfl,rfl⟩|⟨rfl,h⟩
    · change d.below _ k ∧ d.below k _ ∧ d.up _ _ k at g
      have ne : 0+i ≠ 0+j := by
        intro e
        exact (lt_asymm (show d.below (0+i) k from g.1) (show d.below k (0+i) by rw [e]; exact g.2.1))
      by_contra bad
      exact rightOutside d (by omega : 0+i < k) (by omega : 0+j < k) c ne g.1 g.2.1 g.2.2
    · change d.below _ k ∧ d.below k _ ∧ ¬d.up _ _ k at g
      have ne : o+i ≠ o+j := by
        intro e
        exact (lt_asymm (show d.below (o+i) k from g.1) (show d.below k (o+i) by rw [e]; exact g.2.1))
      by_contra bad
      exact g.2.2 (leftOutside d (by omega) (by omega) (w.index a) (w.index b) ne g.1 g.2.1)
  refine ⟨k-o,by omega,by omega,by omega,?_⟩
  have eq : o+(k-o) = k := by omega
  rcases edge with ⟨rfl,_⟩|⟨rfl,_⟩ <;>
    simp only [supports,Drawing.up,Drawing.below,view,eq] at g ⊢ <;> exact g

theorem fcView (w : Window n o l) (a : i < l) :
    forbiddenColor (view d w) m i ↔ forbiddenColor d m (o+i) := by
  unfold forbiddenColor
  split <;> simp [redView d w a]

theorem sideView (w : Window n o l) (edge : outer m n o l) (s : Side d m) :
    Side (view d w) m := by
  have eq : o + lowIndex m l = lowIndex m n := by
    have := w.pos
    rcases edge with ⟨rfl,h⟩|⟨rfl,h⟩ <;> simp [lowIndex] <;> omega
  refine ⟨s.mode,?_,?_,?_,?_,?_⟩
  · intro a b ha hb hab
    exact s.hy _ _ (w.index ha) (w.index hb) (by omega)
  · intro a b ha hb ab p q
    exact coveredView d m w edge ha hb (s.pair _ _ (w.index ha) (w.index hb) ab
      ((fcView d m w ha).mp p) ((fcView d m w hb).mp q))
  · intro a b c ha hb hc ab bc p q r u
    have f : ¬facing d m (o+a) (o+b) (o+c) := by
      exact u
    exact (s.cap _ _ _ (w.index ha) (w.index hb) (w.index hc) ab bc
      (mt (fcView d m w ha).mpr p) (mt (fcView d m w hb).mpr q)
      (mt (fcView d m w hc).mpr r) f).imp (coveredView d m w edge ha hb)
        (coveredView d m w edge hb hc)
  · intro a ha ne
    change d.below (o + lowIndex m l) (o+a)
    rw [eq]
    exact s.low _ (w.index ha) (by omega)
  · intro e
    subst m
    have := w.pos
    simp [lowIndex] at eq
    rw [redView d w (by omega : l-1 < l),eq]
    exact s.blue rfl
end Window
end FourHoles.CornerGeometry
