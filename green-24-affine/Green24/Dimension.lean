module

public import Green24.Faces

@[expose] public section

namespace Green24.Cone

def Determines (F S : List Ray) :=
  ∀ q, vanish F q → vanish S q → q = zero

def RankBound (F : List Ray) (n : Nat) :=
  ∃ S, S.length = n ∧ Determines F S

theorem vanish_cons {v q : Ray} {F : List Ray} :
    vanish (v::F) q ↔ dot v q = 0 ∧ vanish F q := by
  simp [vanish]

/-- Exchange an auxiliary equation for a new independent constraint.
If the head equation cannot be removed, its counterexample lets us
eliminate the head coordinate of the pivot. -/
theorem exchange (S : List Ray) {F : List Ray} {p v : Ray}
    (h : Determines F S) (hp : vanish F p) (hv : dot v p ≠ 0) :
    RankBound (v::F) (S.length-1) := by
  induction S generalizing F p with
  | nil =>
    rw [h _ hp (by simp [vanish])] at hv
    simp [dot,zero] at hv
  | cons s S ih =>
    by_cases cut : Determines (v::F) S
    · exact ⟨S,rfl,cut⟩
    have ex : ∃ q, vanish (v::F) q ∧ vanish S q ∧ q ≠ zero := by
      apply Classical.byContradiction
      intro bad
      exact cut fun q a b => Classical.byContradiction fun ne => bad ⟨q,a,b,ne⟩
    obtain ⟨q,hq,hs,ne⟩ := ex
    obtain ⟨vq,fq⟩ := vanish_cons.mp hq
    have sq : dot s q ≠ 0 := fun e => ne (h q fq (vanish_cons.mpr ⟨e,hs⟩))
    let r := residual q p (dot s q) (dot s p)
    have sr : vanish (s::F) r := by
      rw [vanish_cons]
      constructor
      · unfold r; rw [dot_residual,Int.mul_comm]; omega
      intro w hw
      unfold r; rw [dot_residual,hp w hw,fq w hw]; simp
    have vr : dot v r ≠ 0 := by
      unfold r; rw [dot_residual,vq,Int.mul_zero,Int.sub_zero]
      exact Int.mul_ne_zero sq hv
    have det : Determines (s::F) S := by
      intro x hx ht
      obtain ⟨sx,fx⟩ := vanish_cons.mp hx
      exact h x fx (vanish_cons.mpr ⟨sx,ht⟩)
    have pos : 0 < S.length := by
      cases S with
      | nil =>
        rw [det _ sr (by simp [vanish])] at vr
        simp [dot,zero] at vr
      | cons => simp
    obtain ⟨T,ht,dt⟩ := ih det sr vr
    refine ⟨s::T,by simp; omega,?_⟩
    intro x hx tx
    obtain ⟨vx,fx⟩ := vanish_cons.mp hx
    obtain ⟨sx,xt⟩ := vanish_cons.mp tx
    exact dt _ (vanish_cons.mpr ⟨vx,vanish_cons.mpr ⟨sx,fx⟩⟩) xt

theorem RankBound.cut {F : List Ray} {n : Nat} {p v : Ray}
    (h : RankBound F (n+1)) (hp : vanish F p) (hv : 0 < dot v p) :
    RankBound (v::F) n := by
  obtain ⟨S,hs,det⟩ := h
  simpa [hs] using exchange S det hp (Int.ne_of_gt hv)

theorem RankBound.done {F : List Ray} {q : Ray} (h : RankBound F 0)
    (hq : vanish F q) : q = zero := by
  obtain ⟨S,hs,det⟩ := h
  exact det q hq (by simp [List.eq_nil_of_length_eq_zero hs,vanish])

theorem rank_seven : RankBound [] 7 := by
  refine ⟨[⟨1,0,0,0,0,0,0⟩,⟨0,1,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0⟩,⟨0,0,0,1,0,0,0⟩,
    ⟨0,0,0,0,1,0,0⟩,⟨0,0,0,0,0,1,0⟩,⟨0,0,0,0,0,0,1⟩],rfl,?_⟩
  intro q _ h
  cases q
  simp [dot,vanish,zero] at *
  exact h

end Green24.Cone
