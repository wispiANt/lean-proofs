module
public import RadoSquare.Triple
public section
noncomputable section
namespace SquareSelection
open MeasureTheory Metric
variable {ι : Type} {c : ι → Pt} {r : ι → ℝ} {s : Finset ι}
  {F : Frame} {t a b d e w : ℝ}

@[expose] def nearSet (c : ι → Pt) (r : ι → ℝ) (s : Finset ι) : Set Pt :=
  {z | ∃ i ∈ s, dist (c i) 0 ≤ 1 + r i ∧ z ∈ closedBall (c i) (r i)}

structure Reach (c : ι → Pt) (r : ι → ℝ) (s : Finset ι) (F : Frame) (t a : ℝ) : Prop where
  lo : 0 ≤ a
  hi : a ≤ 1
  pick : a < 1 → ∃ i, Pick c r s F t a i
  cap : ∀ z ∈ nearSet c r s, 1+t < F.y z → F.x z ≤ 3-a

theorem reach (H : Setup c r s) (F : Frame) (t : ℝ) : ∃ a, Reach c r s F t a := by
  classical
  let T := s.filter fun i => dist (c i) 0 ≤ 1+r i ∧ 2 < F.x (c i)+r i ∧ 1+t < F.y (c i)+r i
  have aux (z : Pt) (hz : z ∈ nearSet c r s) (hy : 1+t < F.y z) (hx : 2 < F.x z) :
      ∃ i ∈ T, F.x z ≤ F.x (c i)+r i := by
    obtain ⟨i,hi,hn,hz⟩ := hz
    obtain ⟨⟨_,x⟩,_,y⟩ := F.bounds hz
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,hn,by linarith,by linarith⟩,by linarith⟩
  by_cases h : T.Nonempty
  · obtain ⟨i,hi,hm⟩ := T.exists_max_image (fun i => F.x (c i)+r i) h
    obtain ⟨hi',hn,hx,hy⟩ := Finset.mem_filter.mp hi
    have h0 := hn
    rw [F.metric,F.zero.1,sub_zero,max_le_iff,abs_le] at h0
    refine ⟨3-(F.x (c i)+r i),by linarith [h0.1.2,H.small i hi'],by linarith,
      fun _ => ⟨i,hi',hn,by linarith,hy⟩,?_⟩
    intro z hz y
    by_cases x : 2 < F.x z
    · obtain ⟨j,hj,v⟩ := aux z hz y x
      linarith [hm j hj]
    linarith
  refine ⟨1,by norm_num,le_rfl,fun l => (lt_irrefl _ l).elim,?_⟩
  intro z hz y
  by_contra! x
  obtain ⟨j,hj,_⟩ := aux z hz y (by linarith)
  exact h ⟨j,hj⟩

theorem pay (H : Setup c r s) (no : ¬Progress c r s)
    (p : Reach c r s F t a) (q : Reach c r s F.turn t b)
    (u : Reach c r s F.turn.turn t d) (v : Reach c r s F.turn.turn.turn t e)
    (_ht : 0 ≤ t) (hm : t ≤ 1) (w1 : w ≤ 2*t) (w2 : w ≤ t+0.24) (w3 : w ≤ 1.05) :
    w ≤ a+b+d+e := by
  by_contra! low
  have drop {G : Frame} {x y z : ℝ} (A : Reach c r s G t x) (B : Reach c r s G.turn t y)
      (C : Reach c r s G.turn.turn t z) (h : x+y+z < w-t) : False := by
    have h0 := A.lo
    have h1 := B.lo
    have h2 := C.lo
    obtain ⟨i,pi⟩ := A.pick (by linarith)
    obtain ⟨j,pj⟩ := B.pick (by linarith)
    obtain ⟨k,pk⟩ := C.pick (by linarith)
    exact no (triple H pi pj pk (g := x+y+z) (by linarith) (by linarith)
      (Or.inl (by linarith)) hm (by linarith) (by linarith) (by linarith) le_rfl)
  have p' : Reach c r s F.turn.turn.turn.turn t a := by rw [cycle]; exact p
  have q' : Reach c r s F.turn.turn.turn.turn.turn t b := by rw [cycle]; exact q
  have ha : a < t := by by_contra! h; exact drop q u v (by linarith)
  have hb : b < t := by by_contra! h; exact drop u v p' (by linarith)
  have hd : d < t := by by_contra! h; exact drop v p' q' (by linarith)
  have he : e < t := by by_contra! h; exact drop p q u (by linarith)
  obtain ⟨i,pi⟩ := p.pick (ha.trans_le hm)
  obtain ⟨j,pj⟩ := q.pick (hb.trans_le hm)
  obtain ⟨k,pk⟩ := u.pick (hd.trans_le hm)
  obtain ⟨l,pl⟩ := v.pick (he.trans_le hm)
  exact no (quad H pi pj pk pl hm ha hb hd he (by linarith))
end SquareSelection
