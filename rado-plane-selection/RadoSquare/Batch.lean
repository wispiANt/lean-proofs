module
public import RadoSquare.Geometry
public section
noncomputable section
namespace SquareSelection
open MeasureTheory Metric
variable {ι : Type} {c : ι → Pt} {r : ι → ℝ} {s : Finset ι}
  {F : Frame} {t a b d e : ℝ} {i j k l : ι}

structure Setup (c : ι → Pt) (r : ι → ℝ) (s : Finset ι) : Prop where
  pos : ∀ i ∈ s, 0 < r i
  small : ∀ i ∈ s, r i ≤ 1

structure Pick (c : ι → Pt) (r : ι → ℝ) (s : Finset ι) (F : Frame) (t a : ℝ) (i : ι) : Prop where
  mem : i ∈ s
  near : dist (c i) 0 ≤ 1 + r i
  X : 3 - a ≤ F.x (c i) + r i
  Y : 1 + t < F.y (c i) + r i

theorem cycle (F : Frame) : F.turn.turn.turn.turn = F := by
  cases F
  simp [Frame.turn]

theorem Pick.size (p : Pick c r s F t a i) : 2-a ≤ 2*r i := by
  have h := p.near
  rw [F.metric,F.zero.1,sub_zero,max_le_iff,abs_le] at h
  linarith [h.1.2,p.X]

theorem Pick.inside (p : Pick c r s F t a i) (H : Setup c r s) :
    closedBall (c i) (2+r i) ⊆ closedBall (0 : Pt) 5 := by
  intro z hz
  rw [mem_closedBall] at hz ⊢
  linarith [p.near,H.small i p.mem,dist_triangle z (c i) 0]

theorem Pick.adj (p : Pick c r s F t a i) (q : Pick c r s F.turn t b j)
    (H : Setup c r s) (ha : a ≤ t) : Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j)) := by
  by_contra h
  have m := close_centers h
  rw [F.metric,max_le_iff,abs_le] at m
  have y : 1+t < -F.x (c j) + r j := q.Y
  linarith [m.1.2,p.X,H.small i p.mem,H.small j q.mem]

theorem Pick.opp (p : Pick c r s F t a i) (q : Pick c r s F.turn.turn t b j)
    (H : Setup c r s) (ha : a < 1) (hb : b < 1) :
    Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j)) := by
  by_contra h
  have m := close_centers h
  rw [F.metric,max_le_iff,abs_le] at m
  have x : 3-b ≤ -F.x (c j) + r j := q.X
  linarith [m.1.2,p.X,H.small i p.mem,H.small j q.mem]

theorem separate {A B : Set Pt} (h : Disjoint A B) (z : Pt) (x : z ∈ A) (y : z ∈ B) :
    False := Set.disjoint_left.mp h x y

theorem Earn.total {E : Set Pt} (h : Earn E a) (k : IsCompact E) : a ≤ volume.real E := by
  obtain ⟨T,u,_,_,v⟩ := h
  exact v.trans (measureReal_mono u k.measure_lt_top.ne)

theorem area3 (H : Setup c r s) (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s)
    (ij : Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j)))
    (ik : Disjoint (closedBall (c i) (r i)) (closedBall (c k) (r k)))
    (jk : Disjoint (closedBall (c j) (r j)) (closedBall (c k) (r k))) :
    volume.real (closedBall (c i) (r i) ∪ (closedBall (c j) (r j) ∪ closedBall (c k) (r k))) =
      4*r i^2 + (4*r j^2 + 4*r k^2) := by
  rw [measureReal_union (Set.disjoint_union_right.mpr ⟨ij,ik⟩)
    (measurableSet_closedBall.union measurableSet_closedBall)
    (isCompact_closedBall _ _).measure_lt_top.ne
    ((isCompact_closedBall _ _).union (isCompact_closedBall _ _)).measure_lt_top.ne,
    measureReal_union jk measurableSet_closedBall
    (isCompact_closedBall _ _).measure_lt_top.ne (isCompact_closedBall _ _).measure_lt_top.ne,
    area _ (H.pos i hi).le, area _ (H.pos j hj).le, area _ (H.pos k hk).le]

theorem quad (H : Setup c r s) (p : Pick c r s F t a i) (q : Pick c r s F.turn t b j)
    (u : Pick c r s F.turn.turn t d k) (v : Pick c r s F.turn.turn.turn t e l)
    (ht : t ≤ 1) (ha : a < t) (hb : b < t) (hd : d < t) (he : e < t)
    (hs : a+b+d+e ≤ 1.05) : Progress c r s := by
  classical
  have ij := p.adj q H ha.le
  have jk := q.adj u H hb.le
  have kl := u.adj v H hd.le
  have il := (v.adj (by rw [cycle]; exact p : Pick c r s F.turn.turn.turn.turn t a i) H he.le).symm
  have ik := p.opp u H (ha.trans_le ht) (hd.trans_le ht)
  have jl := q.opp v H (hb.trans_le ht) (he.trans_le ht)
  let A : Finset ι := {i,j,k,l}
  have sub : A ⊆ s := Finset.insert_subset p.mem (Finset.insert_subset q.mem
    (Finset.insert_subset u.mem (Finset.singleton_subset_iff.mpr v.mem)))
  refine discard (E := closedBall (0 : Pt) 5) sub ⟨i,by simp [A]⟩ H.pos ?_
    (isCompact_closedBall _ _) ?_ ?_
  · simp only [A,Finset.coe_insert,Finset.coe_singleton,Set.pairwiseDisjoint_insert]
    refine ⟨⟨⟨Set.pairwiseDisjoint_singleton _ _,?_⟩,?_⟩,?_⟩
    · simpa using fun _ : k ≠ l => kl
    · intro m hm _
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm
      rcases hm with rfl|rfl
      · exact jk
      · exact jl
    · intro m hm _
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm
      rcases hm with rfl|rfl|rfl
      · exact ij
      · exact ik
      · exact il
  · intro m hm n hn h
    apply (halo_cover (H.small n hn) h).trans
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · exact p.inside H
    · exact q.inside H
    · exact u.inside H
    · exact v.inside H
  · simp only [squares,A,Finset.set_biUnion_insert,Finset.set_biUnion_singleton]
    rw [area _ (by norm_num),measureReal_union
      (Set.disjoint_union_right.mpr ⟨ij,Set.disjoint_union_right.mpr ⟨ik,il⟩⟩)
      (measurableSet_closedBall.union (measurableSet_closedBall.union measurableSet_closedBall))
      (isCompact_closedBall _ _).measure_lt_top.ne
      ((isCompact_closedBall _ _).union ((isCompact_closedBall _ _).union
        (isCompact_closedBall _ _))).measure_lt_top.ne,
      area3 H q.mem u.mem v.mem jk jl kl,area _ (H.pos i p.mem).le]
    linarith only [hs,p.size,q.size,u.size,v.size,sq_nonneg (r i - 0.869),
      sq_nonneg (r j - 0.869),sq_nonneg (r k - 0.869),sq_nonneg (r l - 0.869)]
end SquareSelection
