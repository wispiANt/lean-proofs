module

public import Green24.Digits

@[expose] public section

namespace Green24

/-- One peeled chain for each first-coordinate parity. This form
retains a unit of slack if a target is below the minimum sum. -/
theorem chain_loss {A B W : List Int} {P : List Copy}
    (na : 0 < A.length) (nb : 0 < B.length)
    (nd : P.Nodup) (ok : ∀ q ∈ P, q.1 ∈ A ∧ q.2 ∈ B ∧ weight q ∈ W) :
    P.length + A.length + B.length ≤ A.length*B.length + W.length + 1 := by
  have h := chains _ _ _ _ nd ok 1 na nb
  have e : (A.length-1)*(B.length-1) + A.length + B.length = A.length*B.length + 1 := by
    have : A.length = (A.length-1)+1 := by omega
    have : B.length = (B.length-1)+1 := by omega
    grind
  rw [Nat.one_mul] at h
  omega

def Both (p : Int) (A : List Int) :=
  0 < (major p A).length ∧ 0 < (minor p A).length

theorem Both.pos {p : Int} {A : List Int} (a : Both p A) : 0 < A.length := by
  have := List.length_filter_le (parity p) A
  have := a.1
  unfold major at *
  omega

theorem double_loss {A B W : List Int} {P : List Copy} {p : Int}
    (na : Both p A) (nb : 0 < B.length)
    (nd : P.Nodup) (ok : ∀ q ∈ P, q.1 ∈ A ∧ q.2 ∈ B ∧ weight q ∈ W) :
    P.length + A.length + 2*B.length ≤ A.length*B.length + W.length + 2 := by
  let f (q : Copy) := parity p q.1
  have eq (q : Copy) : parity p (weight q) = f q := by simp [parity,weight,f]
  have a := chain_loss (W := major p W) na.1 nb (nd.filter f) (by
    intro q h
    obtain ⟨a,e⟩ := List.mem_filter.mp h
    obtain ⟨x,y,w⟩ := ok q a
    exact ⟨List.mem_filter.mpr ⟨x,e⟩,y,List.mem_filter.mpr ⟨w,by rw [eq,e]⟩⟩)
  have b := chain_loss (W := minor p W) na.2 nb (nd.filter (fun q => !f q)) (by
    intro q h
    obtain ⟨a,e⟩ := List.mem_filter.mp h
    obtain ⟨x,y,w⟩ := ok q a
    exact ⟨List.mem_filter.mpr ⟨x,e⟩,y,List.mem_filter.mpr ⟨w,by rw [eq]; exact e⟩⟩)
  have u : (major p A).length + (minor p A).length = A.length := cut_length _ _
  have v : (major p W).length + (minor p W).length = W.length := cut_length _ _
  have := cut_length P f
  rw [← u,Nat.add_mul]
  omega

abbrev least (A : List Int) (h : 0 < A.length) := A.min (List.ne_nil_of_length_pos h)

theorem saturated_min {A B W : List Int} {P : List Copy} {p : Int}
    (na : Both p A) (nb : 0 < B.length) (nw : 0 < W.length)
    (nd : P.Nodup) (ok : ∀ q ∈ P, q.1 ∈ A ∧ q.2 ∈ B ∧ weight q ∈ W)
    (full : P.length = A.length*B.length)
    (tight : A.length + 2*B.length = W.length + 2) :
    least A na.pos + 2 * least B nb = least W nw := by
  let a := least A na.pos
  let b := least B nb
  let w := least W nw
  have pair : (a,b) ∈ P := by
    by_cases mem : (a,b) ∈ P
    · exact mem
    have h := lengthBound (Q := (rect A B).erase (a,b)) nd (by
      intro q hq
      apply (List.mem_erase_of_ne (show q ≠ (a,b) from fun e => mem (e ▸ hq))).mpr
      exact mem_rect.mpr ⟨(ok q hq).1,(ok q hq).2.1⟩)
    have e : (a,b) ∈ rect A B := mem_rect.mpr ⟨List.min_mem _,List.min_mem _⟩
    rw [List.length_erase_of_mem e,len_rect,full] at h
    have := Nat.mul_pos na.pos nb
    omega
  have lo : w ≤ a+2*b := List.min_le_of_mem (ok _ pair).2.2
  change a+2*b = w
  by_cases eq : a+2*b = w
  · exact eq
  have h := double_loss (W := W.erase w) na nb nd (by
    intro q hq
    obtain ⟨x,y,z⟩ := ok _ hq
    have : a ≤ q.1 := List.min_le_of_mem x
    have : b ≤ q.2 := List.min_le_of_mem y
    exact ⟨x,y,(List.mem_erase_of_ne (show weight q ≠ w by unfold weight; omega)).mpr z⟩)
  rw [List.length_erase_of_mem (show w ∈ W from List.min_mem _)] at h
  omega

theorem cycle_loss {A B C W : List Int} {P Q R : List Copy} {p : Int}
    (a : Both p A) (b : Both p B) (c : Both p C)
    (disj : ∀ x ∈ A, x ∉ B)
    (n₁ : P.Nodup) (n₂ : Q.Nodup) (n₃ : R.Nodup)
    (h₁ : ∀ q ∈ P, q.1 ∈ B ∧ q.2 ∈ A ∧ weight q ∈ W)
    (h₂ : ∀ q ∈ Q, q.1 ∈ C ∧ q.2 ∈ B ∧ weight q ∈ W)
    (h₃ : ∀ q ∈ R, q.1 ∈ A ∧ q.2 ∈ C ∧ weight q ∈ W)
    (width : W.length+2 = A.length+B.length+C.length) :
    P.length+Q.length+R.length < Z A.length B.length C.length := by
  have cap {L : List Copy} {X Y : List Int} (n : L.Nodup)
      (h : ∀ q ∈ L, q.1 ∈ X ∧ q.2 ∈ Y ∧ weight q ∈ W) : L.length ≤ X.length*Y.length := by
    rw [← len_rect]
    exact lengthBound n (fun q hq => mem_rect.mpr ⟨(h q hq).1,(h q hq).2.1⟩)
  have cp := cap n₁ h₁
  have cq := cap n₂ h₂
  have cr := cap n₃ h₃
  have := double_loss b a.pos n₁ h₁
  have := double_loss c b.pos n₂ h₂
  have := double_loss a c.pos n₃ h₃
  unfold Z
  rw [Nat.mul_comm A.length B.length,Nat.mul_comm B.length C.length,Nat.mul_comm C.length A.length]
  apply Classical.byContradiction
  intro no
  have w : 0 < W.length := by have := a.pos; have := b.pos; have := c.pos; omega
  have := saturated_min b a.pos w n₁ h₁ (by omega) (by omega)
  have := saturated_min c b.pos w n₂ h₂ (by omega) (by omega)
  have := saturated_min a c.pos w n₃ h₃ (by omega) (by omega)
  have eq : least A a.pos = least B b.pos := by omega
  apply disj _ (show least A a.pos ∈ A from List.min_mem _)
  rw [eq]
  exact List.min_mem _


def Profile.full (h : Profile) : Prop :=
  0 < h.a.c ∧ 0 < h.a.d ∧ 0 < h.b.c ∧ 0 < h.b.d ∧ 0 < h.c.c ∧ 0 < h.c.d

instance (h : Profile) : Decidable h.full := by unfold Profile.full; infer_instance

def Profile.total (h : Profile) := Z h.a.mass h.b.mass h.c.mass

theorem profile_total (p : Int) (B : List Int) : (profile p B).total = Total B := by
  simp [Profile.total,profile,Total,size]

theorem Data.strict {B U V W : List Int} {P : List Copy} (D : Data B U V P)
    {p e : Int} (full : (profile p B).full) (he : e=1 ∨ e=2)
    (toW : ∀ q ∈ Slice P e, weight q ∈ W) (width : W.length+2 = B.length) :
    cnt P e < Total B := by
  have a : Both p (row id 0 B) := ⟨by rw [← cell_c]; exact full.1, full.2.1⟩
  have b : Both p (row id 1 B) := ⟨by rw [← cell_c]; exact full.2.2.1,full.2.2.2.1⟩
  have c : Both p (row id 2 B) := ⟨by rw [← cell_c]; exact full.2.2.2.2.1,full.2.2.2.2.2⟩
  have nd (j : Int) : (slot P e j).Nodup := (D.np.filter _).filter _
  have hit (i j : Int) (ij : i=(j+e)%3) :
      ∀ q ∈ slot P e j, q.1 ∈ row id i B ∧ q.2 ∈ row id j B ∧ weight q ∈ W := by
    intro q h
    exact ⟨(slot_mem D ij h).1,(slot_mem D ij h).2,toW _ (in_row.mp h).1⟩
  have dis (i j : Int) (ne : i ≠ j) : ∀ x ∈ row id i B, x ∉ row id j B :=
    fun _ h g => ne ((in_row.mp h).2.symm.trans (in_row.mp g).2)
  have r := rows id B
  unfold cnt Total size
  rw [← rows Prod.snd (Slice P e)]
  rcases he with rfl|rfl
  · exact cycle_loss a b c (dis 0 1 (by decide)) (nd 0) (nd 1) (nd 2)
      (hit 1 0 rfl) (hit 2 1 rfl) (hit 0 2 rfl) (by omega)
  · have t := cycle_loss a c b (dis 0 2 (by decide)) (nd 0) (nd 2) (nd 1)
      (hit 2 0 rfl) (hit 1 2 rfl) (hit 0 1 rfl) (by omega)
    rw [Nat.add_right_comm]
    exact Nat.lt_of_lt_of_eq t (by unfold Z; grind)

end Green24
