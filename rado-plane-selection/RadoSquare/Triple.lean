module
public import RadoSquare.Batch
public section
noncomputable section
namespace SquareSelection
open MeasureTheory Metric
variable {ι : Type} {c : ι → Pt} {r : ι → ℝ} {s : Finset ι}
  {F : Frame} {t a b d g : ℝ} {i j k : ι}

theorem triple (H : Setup c r s) (p : Pick c r s F t a i) (q : Pick c r s F.turn t b j)
    (u : Pick c r s F.turn.turn t d k)
    (hg : 0 ≤ g) (gt : g ≤ t) (gm : g ≤ 0.24 ∨ (t = 1 ∧ g ≤ 0.32)) (tm : t ≤ 1)
    (ha : a ≤ g) (hb : b ≤ g) (hd : d ≤ g) (hs : a+b+d ≤ g) : Progress c r s := by
  classical
  have gg : g ≤ 0.32 := by rcases gm with h|h <;> linarith
  have ij := p.adj q H (ha.trans gt)
  have jk := q.adj u H (hb.trans gt)
  have ik := p.opp u H (by linarith) (by linarith)
  let A : Finset ι := {i,j,k}
  let E := closedBall (c i) (2+r i) ∪ (closedBall (c j) (2+r j) ∪ closedBall (c k) (2+r k))
  have sub : A ⊆ s := Finset.insert_subset p.mem (Finset.insert_subset q.mem
    (Finset.singleton_subset_iff.mpr u.mem))
  have hc : IsCompact E := (isCompact_closedBall _ _).union ((isCompact_closedBall _ _).union
    (isCompact_closedBall _ _))
  refine discard (E := E) sub ⟨i,by simp [A]⟩ H.pos ?_ hc ?_ ?_
  · simp only [A,Finset.coe_insert,Finset.coe_singleton,Set.pairwiseDisjoint_insert]
    refine ⟨⟨Set.pairwiseDisjoint_singleton _ _,?_⟩,?_⟩
    · simpa using fun _ : j ≠ k => jk
    · intro m hm _
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm
      rcases hm with rfl|rfl
      · exact ij
      · exact ik
  · intro m hm n hn h z hz
    have h' := halo_cover (H.small n hn) h hz
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')
  · have hE : Earn E (volume.real E) := ⟨E,Set.Subset.rfl,hc.measurableSet,hc.measure_lt_top.ne,le_rfl⟩
    have cut := F.box (1+g) 5 (-5) (t-3) (by linarith) (by linarith)
    have hin : E ⊆ closedBall (0 : Pt) 5 :=
      Set.union_subset (p.inside H) (Set.union_subset (q.inside H) (u.inside H))
    have h := hE.add cut hin (by
      intro z hz
      obtain ⟨h1,h2,h3,h4⟩ := hz
      rw [F.origin]
      exact ⟨⟨by linarith,h2.le⟩,h3.le,by linarith⟩) (by
      intro z hz he
      obtain ⟨x,_,_,y⟩ := he
      rcases hz with hi|hj|hk
      · linarith only [gt,y,p.Y,(F.bounds hi).2.1,H.small i p.mem]
      · have jx : 3-b ≤ F.y (c j)+r j := q.X
        linarith only [hb,gg,tm,y,jx,(F.bounds hj).2.1,H.small j q.mem]
      · have kx : 3-d ≤ -F.x (c k)+r k := u.X
        linarith only [hd,x,kx,(F.bounds hk).1.2,H.small k u.mem])
    have m := h.total (isCompact_closedBall _ _)
    rw [area _ (by norm_num)] at m
    simp only [squares,A,Finset.set_biUnion_insert,Finset.set_biUnion_singleton]
    rw [area3 H p.mem q.mem u.mem ij ik jk]
    rcases gm with small | ⟨eq,large⟩
    · have prod := mul_nonneg (show 0 ≤ 4-g by linarith) (sub_nonneg.mpr gt)
      linarith only [m,hs,small,prod,mul_nonneg hg (sub_nonneg.mpr small),p.size,q.size,u.size,
        sq_nonneg (r i - 0.96),sq_nonneg (r j - 0.96),sq_nonneg (r k - 0.96)]
    · rw [eq] at m
      linarith only [m,hs,large,p.size,q.size,u.size,
      sq_nonneg (r i - 0.947),sq_nonneg (r j - 0.947),sq_nonneg (r k - 0.947)]
end SquareSelection
