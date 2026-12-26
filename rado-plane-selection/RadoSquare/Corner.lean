module
public import RadoSquare.Concentration
public import RadoSquare.Sum
public section
noncomputable section
namespace SquareSelection
open MeasureTheory Metric
variable {ι : Type} {c : ι → Pt} {r : ι → ℝ} {s : Finset ι}
  {F : Frame} {a b : ℝ}

theorem twoEdges (p : Reach c r s F 1 a) (q : Reach c r s F.flip 1 b) :
    Earn (cell (nearSet c r s) F 1 2) ((loss a + loss b)/2) := by
  have right := F.box (3-a) 3 2 3 (by linarith [p.lo]) (by norm_num)
  have u := F.box 2 (3-a) (3-b) 3 (by linarith [p.hi]) (by linarith [q.lo])
  refine (right.add u (G := cell (nearSet c r s) F 1 2) ?_ ?_ ?_).mono Set.Subset.rfl ?_
  · rintro z ⟨x,y,l,h⟩
    exact ⟨by linarith [p.hi],y,by linarith,by linarith,
      fun n => (p.cap z n (by linarith)).not_gt x⟩
  · rintro z ⟨x,y,l,h⟩
    refine ⟨x,by linarith [p.lo],by linarith [q.hi],by linarith,fun n => ?_⟩
    exact (q.cap z n (show 1+1 < F.x z by linarith)).not_gt l
  · exact fun _ h k => h.1.not_ge k.2.1.le
  · unfold loss
    linarith only [sq_nonneg (a-b)]

theorem corners (H : Setup c r s) (no : ¬Progress c r s) (F : Frame) :
    Earn (wheel (nearSet c r s) F 1 2) 1.4647 := by
  obtain ⟨a,p⟩ := reach H F 1
  obtain ⟨b,q⟩ := reach H F.turn 1
  obtain ⟨d,u⟩ := reach H F.turn.turn 1
  obtain ⟨e,v⟩ := reach H F.turn.turn.turn 1
  obtain ⟨a',p'⟩ := reach H F.flip 1
  obtain ⟨b',q'⟩ := reach H F.flip.turn 1
  obtain ⟨d',u'⟩ := reach H F.flip.turn.turn 1
  obtain ⟨e',v'⟩ := reach H F.flip.turn.turn.turn 1
  have hx := corner_loss H no p q u v
  have hy := corner_loss H no p' q' u' v'
  have i := twoEdges p p'
  have j := twoEdges q (b := e') (by
    rw [show F.turn.flip = F.flip.turn.turn.turn by cases F; simp [Frame.turn,Frame.flip]]
    exact v')
  have k := twoEdges u (b := d') (by
    rw [show F.turn.turn.flip = F.flip.turn.turn by cases F; simp [Frame.turn,Frame.flip]]
    exact u')
  have l := twoEdges v (b := b') (by
    rw [show F.turn.turn.turn.flip = F.flip.turn by cases F; simp [Frame.turn,Frame.flip]]
    exact q')
  have h := k.join l (by
    simp only [cell,Set.mem_ofPred_eq,Frame.turn,neg_neg]
    rintro m ⟨m1,_,m2,_⟩ ⟨m3,_,m4,_⟩
    linarith)
  have h' := j.join h (by
    simp only [cell,Set.mem_ofPred_eq,Frame.turn,neg_neg,Set.mem_union]
    rintro m ⟨m1,_,m2,_⟩ (⟨m3,_,m4,_⟩|⟨m3,_,m4,_⟩) <;> linarith)
  refine (i.join h' ?_).mono Set.Subset.rfl (by linarith only [hx,hy])
  simp only [cell,Set.mem_ofPred_eq,Frame.turn,neg_neg,Set.mem_union]
  rintro m ⟨m1,_,m2,_⟩ (⟨m3,_,m4,_⟩|⟨m3,_,m4,_⟩|⟨m3,_,m4,_⟩) <;> linarith

theorem missing (H : Setup c r s) (no : ¬Progress c r s) :
    Earn (closedBall (0 : Pt) 3 \ nearSet c r s) 2.8405 := by
  have cover (F : Frame) (b : ℝ) (hb : b ≤ 2) :
      wheel (nearSet c r s) F 0 b ⊆ closedBall (0 : Pt) 3 \ nearSet c r s := by
    have aux (G : Frame) : cell (nearSet c r s) G 0 b ⊆
        closedBall (0 : Pt) 3 \ nearSet c r s := by
      rintro z ⟨x,y,u,v,n⟩
      rw [Set.mem_sdiff,G.origin]
      exact ⟨⟨⟨by linarith,y.le⟩,by linarith,v.le.trans (by linarith)⟩,n⟩
    exact Set.union_subset (aux _) (Set.union_subset (aux _) (Set.union_subset (aux _) (aux _)))
  have corners := corners H no std
  have all := sew (side H no std) corners le_rfl (by norm_num) le_rfl (by norm_num)
  refine (all.add (side H no std.flip) (cover std 2 le_rfl)
    (cover std.flip 1 (by norm_num)) ?_).mono Set.Subset.rfl (by norm_num)
  intro z x y
  simp only [wheel,cell,Set.mem_union,Set.mem_ofPred_eq,Frame.turn,Frame.flip,neg_neg] at x y
  rcases x with ⟨x1,_,x2,_⟩|⟨x1,_,x2,_⟩|⟨x1,_,x2,_⟩|⟨x1,_,x2,_⟩ <;>
    rcases y with ⟨y1,_,y2,y3,_⟩|⟨y1,_,y2,y3,_⟩|⟨y1,_,y2,y3,_⟩|⟨y1,_,y2,y3,_⟩ <;> linarith

end SquareSelection
