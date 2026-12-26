module
public import RadoSquare.Reach
public section
noncomputable section
namespace SquareSelection
open MeasureTheory Metric
variable {ι : Type} {c : ι → Pt} {r : ι → ℝ} {s : Finset ι}
  {F : Frame} {t a b d e w : ℝ} {N : Set Pt}

theorem Earn.join {E G : Set Pt} (h : Earn E a) (k : Earn G b)
    (hd : ∀ z ∈ E, z ∈ G → False) : Earn (E ∪ G) (a+b) :=
  h.add k Set.subset_union_left Set.subset_union_right hd

@[expose] def cell (N : Set Pt) (F : Frame) (t b : ℝ) :=
  {z | 2 < F.x z ∧ F.x z < 3 ∧ 1+t < F.y z ∧ F.y z < 1+b ∧ z ∉ N}

@[expose] def wheel (N : Set Pt) (F : Frame) (t b : ℝ) :=
  cell N F t b ∪ (cell N F.turn t b ∪
    (cell N F.turn.turn t b ∪ cell N F.turn.turn.turn t b))

theorem Reach.earn (p : Reach c r s F t a) (h : t ≤ b) :
    Earn (cell (nearSet c r s) F t b) (a*(b-t)) := by
  apply (F.box (3-a) 3 (1+t) (1+b) (by linarith [p.lo]) (by linarith)).mono
  · intro z hz
    obtain ⟨x,y,l,u⟩ := hz
    exact ⟨by linarith [p.hi],y,l,u,fun hn => (p.cap z hn l).not_gt x⟩
  exact le_of_eq (by ring)

theorem band (H : Setup c r s) (no : ¬Progress c r s) (F : Frame)
    (ht : 0 ≤ t) (hm : t ≤ 1) (hb : t ≤ b)
    (w1 : w ≤ 2*t) (w2 : w ≤ t+0.24) (w3 : w ≤ 1.05) :
    Earn (wheel (nearSet c r s) F t b) (w*(b-t)) := by
  obtain ⟨x,p⟩ := reach H F t
  obtain ⟨y,q⟩ := reach H F.turn t
  obtain ⟨z,u⟩ := reach H F.turn.turn t
  obtain ⟨v,k⟩ := reach H F.turn.turn.turn t
  have cost := mul_le_mul_of_nonneg_right (pay H no p q u k ht hm w1 w2 w3) (sub_nonneg.mpr hb)
  have h := (u.earn hb).join (k.earn hb) (by
    simp only [cell,Set.mem_ofPred_eq,Frame.turn,neg_neg]
    rintro m ⟨m1,_,m2,_⟩ ⟨m3,_,m4,_⟩
    linarith)
  have h' := (q.earn hb).join h (by
    simp only [cell,Set.mem_ofPred_eq,Frame.turn,neg_neg,Set.mem_union]
    rintro m ⟨m1,_,m2,_⟩ (⟨m3,_,m4,_⟩|⟨m3,_,m4,_⟩) <;> linarith)
  refine ((p.earn hb).join h' ?_).mono Set.Subset.rfl (by linarith only [cost])
  simp only [cell,Set.mem_ofPred_eq,Frame.turn,neg_neg,Set.mem_union]
  rintro m ⟨m1,_,m2,_⟩ (⟨m3,_,m4,_⟩|⟨m3,_,m4,_⟩|⟨m3,_,m4,_⟩) <;> linarith

theorem wheel_mono (h : a ≤ t) (k : b ≤ d) : wheel N F t b ⊆ wheel N F a d := by
  have aux (G : Frame) : cell N G t b ⊆ cell N G a d := by
    rintro z ⟨x,y,l,u,n⟩
    exact ⟨x,y,by linarith,by linarith,n⟩
  exact Set.union_subset_union (aux _) (Set.union_subset_union (aux _)
    (Set.union_subset_union (aux _) (aux _)))

theorem wheel_sep (ha : 0 ≤ a) (hb : b ≤ 1) (z : Pt) (x : z ∈ wheel N F a b)
    (y : z ∈ wheel N F b d) : False := by
  simp only [wheel,cell,Set.mem_union,Set.mem_ofPred_eq,Frame.turn,neg_neg] at x y
  rcases x with ⟨x1,_,x2,x3,_⟩|⟨x1,_,x2,x3,_⟩|⟨x1,_,x2,x3,_⟩|⟨x1,_,x2,x3,_⟩ <;>
    rcases y with ⟨y1,_,y2,_⟩|⟨y1,_,y2,_⟩|⟨y1,_,y2,_⟩|⟨y1,_,y2,_⟩ <;> linarith

theorem sew (h : Earn (wheel N F a b) t) (k : Earn (wheel N F b d) e)
    (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ 1) (hd : b ≤ d) :
    Earn (wheel N F a d) (t+e) :=
  h.add k (wheel_mono le_rfl hd) (wheel_mono hb le_rfl) (wheel_sep ha hc)

end SquareSelection
