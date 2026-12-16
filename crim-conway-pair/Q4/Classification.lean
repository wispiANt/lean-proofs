module

public import Q4.Odd
public import Q4.Fourth

@[expose] public section

namespace Crim
namespace Bridge
open FA FA.Data

theorem witnessOne {n w} (ih : Earlier n) (lt : w.length < n) (h : witness w) : One w := by
  apply fromCand ih lt h.1
  intro v r m o p
  exact h.2 (introPre (X := possible) (oddEq.mp h.1.1).1 m
    (poss ih (Nat.lt_trans (shorter m) lt) r o p))

theorem findWitness {w} (ih : Earlier w.length) (l : Live w) (e : w.length % 2 = 0)
    (p : ¬ P w) (s : ¬ S w) : Witness w := by
  by_cases h : pps w
  · have d : pd w := by
      apply Classical.byContradiction
      intro z
      exact cover w ⟨⟨⟨⟨evenEq.mpr ⟨l,e⟩,h⟩,fun a => s (es ▸ (show strong w from a))⟩,z⟩,
        fun a => p ((normalEq (.inr l)).mp a)⟩
    obtain ⟨_,v,c,a⟩ := pre.mp (show Pre witness w from d)
    obtain ⟨r,o⟩ := oddEq.mp a.1.1
    exact ⟨v,r,c,o,witnessOne ih (shorter c) a⟩
  apply outside ih l e p s
  intro x y r m c a
  exact h (introPre (X := ps) l m (sMove r c a))

theorem earlier (n) : Earlier n := by
  induction n with
  | zero => intro w lt; omega
  | succ n ih =>
    intro w lt l e
    have prev : Earlier w.length :=
      fun u h => ih u (by omega)
    have h := findWitness prev l e
    refine ⟨⟨?_,sOne prev⟩,h⟩
    intro p
    apply Classical.byContradiction
    intro s
    have win : ¬ P w := fun z => by
      have g := (normal_zero _).mpr z
      unfold One at p
      omega
    obtain ⟨v,_,m,_,q⟩ := h win s
    exact excludes l m p q

end Bridge
open Bridge

theorem even_word {w} (v : Valid w) (e : w.length % 2 = 0) : One w ↔ S w := by
  rcases v with rfl|l
  · constructor
    · simp [One,rows]
    intro s; obtain ⟨_,z⟩ := (sEven s).1; contradiction
  exact (earlier (w.length+1) w (by omega) l e).1

theorem question_four_word {w} (v : Valid w) :
    (One w ∧ grundy 1 (rows w) = 0) ↔ C w := by
  rw [← misereEq v,Bridge.filter]
  exact ⟨fun h => ⟨(even_word v (mEven h.2)).mp h.1,h.2⟩,
    fun h => ⟨(even_word v (mEven h.2)).mpr h.1,h.2⟩⟩

theorem even_one {p : Shape} (hp : Partition p) (he : (boundary p).length % 2 = 0) :
    grundy 0 p = 1 ↔ S (boundary p) := by
  have h := even_word (encode hp).1 he
  unfold One at h
  rwa [(encode hp).2.1] at h

/-- Bašić–Gottlieb–Krnc, Question 4, including the empty partition. -/
theorem question_four {p : Shape} (hp : Partition p) :
    (grundy 0 p = 1 ∧ grundy 1 p = 0) ↔ C (boundary p) := by
  have h := question_four_word (encode hp).1
  unfold One at h
  rwa [(encode hp).2.1] at h
