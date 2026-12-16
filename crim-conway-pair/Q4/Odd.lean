module

public import Q4.Boxes
public import Q4.Filter
public import Q4.Second

@[expose] public section

namespace Crim.Bridge
open FA FA.Data

theorem sMove {w v} (l : Live w) (m : Next w v) (p : S v) : ps w :=
  introPre (X := strong) l m (es.symm ▸ p)

theorem candidate {n w} (ih : Earlier n) (lt : w.length < n)
    (l : Live w) (o : w.length % 2 ≠ 0) (p : One w) : cand w := by
  refine ⟨oddEq.mpr ⟨l,o⟩,?_⟩
  intro h
  obtain ⟨_,v,m,s⟩ := pre.mp (show Pre strong w from h)
  rw [es] at s
  obtain ⟨r,e⟩ := sEven s
  exact excludes l m p ((ih v (Nat.lt_trans (shorter m) lt) r e).1.mpr s)

theorem fromCand {n w} (ih : Earlier n) (lt : w.length < n) (a : cand w)
    (h : ∀ v, Live v → Next w v → v.length % 2 ≠ 0 → ¬ One v) : One w := by
  obtain ⟨l,o⟩ := oddEq.mp a.1
  apply makeOne l (oddWin l o)
  intro v r m p
  by_cases e : v.length % 2 = 0
  · exact a.2 (sMove l m ((ih v (Nat.lt_trans (shorter m) lt) r e).1.mp p))
  exact h v r m e p

theorem sureOne {n w} (ih : Earlier n) (lt : w.length < n) (h : sure w) : One w := by
  apply fromCand ih lt h.1
  intro v r m o p
  exact h.2 (introPre (X := cand) (oddEq.mp h.1.1).1 m
    (candidate ih (Nat.lt_trans (shorter m) lt) r o p))

theorem poss {n w} (ih : Earlier n) (lt : w.length < n) (l : Live w)
    (o : w.length % 2 ≠ 0) (p : One w) : possible w := by
  refine ⟨candidate ih lt l o p,?_⟩
  intro h
  obtain ⟨_,v,m,b⟩ := pre.mp (show Pre sure w from h)
  exact excludes l m p (sureOne ih (Nat.lt_trans (shorter m) lt) b)

theorem sOne {w} (ih : Earlier w.length) (s : S w) : One w := by
  have l := (sEven s).1
  apply makeOne l (sWin s)
  rw [← es] at s
  intro v r m p
  apply independent w
  refine ⟨s,?_⟩
  by_cases e : v.length % 2 = 0
  · exact .inl (sMove l m ((ih v (shorter m) r e).1.mp p))
  exact .inr (introPre (X := cand) l m (candidate ih (shorter m) r e p))
