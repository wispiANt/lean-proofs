module

public import Leaf

@[expose] public section

namespace TwoColours.Reduced.Fr
def frac (n d : ℕ) := (nat n).div (nat d)

inductive Tree where
  | base
  | leaf
  | s (x : Fr) (p q : Tree)
  | t (x : Fr) (p q : Tree)

def Tree.check (m : ℕ) (l r K δ : Fr) (B : Bounds) : Tree → Bool
  | .base => B.sr.le δ && B.tr.le δ
  | .leaf => B.ordinary m l r K
  | .s x p q => check m l r K δ {B with sr := x} p && check m l r K δ {B with sl := x} q
  | .t x p q => check m l r K δ {B with tr := x} p && check m l r K δ {B with tl := x} q

theorem Tree.sound {m : ℕ} {l r K δ : Fr} (hm : 0 < m) (hl : 0 < l.val) (hr : 0 < r.val)
    (base : Box.Valid ⟨0,δ.val,0,δ.val⟩ m l.val r.val 0 K.val)
    {B : Bounds} {T : Tree} (p : T.check m l r K δ B) :
    B.box.Valid m l.val r.val 0 K.val := by
  induction T generalizing B with
  | base =>
    simp only [check,Bool.and_eq_true,vle] at p
    intro ρ hρ s t hst hs hs' ht hu
    exact base ρ hρ s t ⟨hs.le,hst.2.1.trans p.1,ht.le,hst.2.2.2.trans p.2⟩ hs hs' ht hu
  | leaf => exact Partition.sound hm hl hr K.nn (B.ordinary_ok _ _ _ _ p)
  | s x _ _ ha hb =>
    simp only [check,Bool.and_eq_true] at p
    exact Box.Valid.split_s (c := x.val) (ha p.1) (hb p.2)
  | t x _ _ ha hb =>
    simp only [check,Bool.and_eq_true] at p
    exact Box.Valid.split_t (c := x.val) (ha p.1) (hb p.2)

def root (l : Fr) : Bounds := ⟨nat 0,nat 1,nat 0,l.inv⟩

theorem complete {m : ℕ} {l r K δ : Fr} (hm : 0 < m) (hl : 0 < l.val) (hr : 0 < r.val)
    (base : Box.Valid ⟨0,δ.val,0,δ.val⟩ m l.val r.val 0 K.val)
    {T : Tree} (p : T.check m l r K δ (root l)) :
    ∀ x ∈ Set.Icc l.val r.val, FreeBound m x 0 K.val := by
  apply (Tree.sound hm hl hr base p).root hl <;> simp [root,Bounds.box,one_div]

end TwoColours.Reduced.Fr
