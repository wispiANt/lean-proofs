module

public import PositiveLeaf

@[expose] public section

namespace TwoColours.Reduced.Fr

def Tree.positive (m : ℕ) (l r f K d : Fr) (B : Bounds) : Tree → Bool
  | .base => B.corner m r f K
  | .leaf => B.shifted m l r f K (ratio m (nat 1) B.tr B.sr) d &&
             B.shifted m l r f K (ratio m (nat 1) B.tl B.sl) d
  | .s x p q => positive m l r f K d {B with sr := x} p && positive m l r f K d {B with sl := x} q
  | .t x p q => positive m l r f K d {B with tr := x} p && positive m l r f K d {B with tl := x} q

variable {m : ℕ} {l r f K d : Fr} (hm : 0 < m) (hl : 0 < l.val) (hr : 0 < r.val)
  (hf : 0 < f.val) (hd : d.val^2 ≤ f.val)
include hm hl hr hf hd

theorem Tree.positive_sound {B : Bounds} {T : Tree} (p : T.positive m l r f K d B) :
    B.box.Valid m l.val r.val f.val K.val := by
  induction T generalizing B with
  | base => exact Partition.sound hm hl hr K.nn (B.corner_ok _ _ _ _ _ hf p)
  | leaf =>
    simp only [positive,Bool.and_eq_true] at p
    apply Partition.sound (P := .ordinary d.val) hm hl hr K.nn
    refine ⟨B.sl.nn,B.tl.nn,hd,?_,?_⟩
    · simpa only [vratio,vnat,Nat.cast_one,Bounds.box] using Bounds.shifted_ok _ _ _ _ _ _ _ _ p.1
    · simpa only [vratio,vnat,Nat.cast_one,Bounds.box] using Bounds.shifted_ok _ _ _ _ _ _ _ _ p.2
  | s x _ _ ha hb =>
    simp only [positive,Bool.and_eq_true] at p
    exact Box.Valid.split_s (c := x.val) (ha p.1) (hb p.2)
  | t x _ _ ha hb =>
    simp only [positive,Bool.and_eq_true] at p
    exact Box.Valid.split_t (c := x.val) (ha p.1) (hb p.2)

theorem positive_bound {T : Tree} (p : T.positive m l r f K d (root l)) :
    ∀ x ∈ Set.Icc l.val r.val, FreeBound m x f.val K.val := by
  apply (Tree.positive_sound hm hl hr hf hd p).root hl <;> simp [root,Bounds.box,one_div]

end TwoColours.Reduced.Fr
