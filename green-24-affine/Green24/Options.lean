module

public import Green24.Cross
public import Green24.Saturation

@[expose] public section

namespace Green24

def Cell.main (a : Cell) : Cell := ⟨a.x,a.y,0⟩
def Cell.other (a : Cell) : Cell := ⟨0,0,a.d⟩

theorem cell_main (p : Int) (A : List Int) :
    cell p (major p A) = (cell p A).main := by
  have eq : major p (major p A) = major p A := by simp [major]
  have e : minor p (major p A) = [] := by
    simp [minor,major,List.filter_filter]
  simp only [cell,low,high,eq,e,Cell.main,List.length_nil]

theorem cell_other (p : Int) (A : List Int) :
    cell p (minor p A) = (cell p A).other := by
  have eq : minor p (minor p A) = minor p A := by simp [minor]
  have e : major p (minor p A) = [] := by
    simp [minor,major,List.filter_filter]
  simp only [cell,low,high,eq,e,Cell.other,List.length_nil,List.filter_nil]

def mix (P : List Copy) (p e : Int) :=
  (Slice P e).filter fun q => !parity p q.1

def crossCap (i j w : Cell) := joint i.main j.other w
def minorCap (i j w : Cell) := kernel i.d j.mass w.d

variable {B U V W : List Int} {P : List Copy}

theorem outside_slot (D : Data B U V P) {e i j : Int} (p : Int) (ij : i=(j+e)%3)
    (toW : ∀ q ∈ Slice P e, weight q ∈ W) :
    let a := cell p (row id i B)
    let b := cell p (row id j B)
    let w := cell p (negs W)
    (row Prod.snd j (block p e true false P)).length ≤ crossCap a b w ∧
    (row Prod.snd j (mix P p e)).length ≤ minorCap a b w := by
  dsimp only
  constructor
  · unfold crossCap
    rw [← cell_main,← cell_other]
    apply digit_bound p ((block_nd D _ _ _ _).filter _)
    intro q h
    obtain ⟨hq,r⟩ := in_row.mp h
    obtain ⟨x,y,t⟩ := block_mem D hq
    obtain ⟨a,b⟩ := slot_mem D ij (in_row.mpr ⟨t,r⟩)
    rw [col_true] at x
    rw [col_false] at y
    exact ⟨List.mem_filter.mpr ⟨a,(List.mem_filter.mp x).2⟩,
      List.mem_filter.mpr ⟨b,(List.mem_filter.mp y).2⟩,List.mem_map.mpr ⟨_,toW _ t,rfl⟩⟩
  · unfold minorCap
    rw [cell_mass]
    have d : (cell p (negs W)).d = (minor p W).length := by
      have eq : ((fun x => !parity p x) ∘ (fun x => -x)) = (fun x => !parity p x) := by
        funext x
        simp [parity]
      simp [cell,minor,negs,List.filter_map,eq]
    rw [d]
    apply kernel_cap (((D.np.filter _).filter _).filter _)
    intro q h
    obtain ⟨hq,r⟩ := in_row.mp h
    obtain ⟨u,v⟩ := List.mem_filter.mp hq
    obtain ⟨a,b⟩ := slot_mem D ij (in_row.mpr ⟨u,r⟩)
    have eq : parity p (weight q) = parity p q.1 := by simp [weight,parity]
    exact ⟨List.mem_filter.mpr ⟨a,v⟩,b,List.mem_filter.mpr ⟨toW _ u,by rw [eq]; exact v⟩⟩

def Profile.cycle (h : Profile) (e : Int) (f : Cell → Cell → Nat) : Nat :=
  if e = 1 then f h.b h.a + f h.c h.b + f h.a h.c
  else f h.c h.a + f h.a h.b + f h.b h.c

def Profile.direct (h : Profile) (e : Int) (w : Cell) :=
  let cap := if h.full ∧ w.mass+2=h.sum.mass then h.total-1 else h.total
  min cap (h.cycle e fun i j => joint i j w)

def Profile.adjusted (h : Profile) (e : Int) (w : Cell) :=
  min (h.direct e w)
    (h.cycle e (fun i j => crossCap i j w + minorCap i j w) +
      allowance h.sum.c w.c)

theorem outside_split (p e : Int) (P : List Copy) :
    cnt P e = (block p e true true P).length + (block p e true false P).length +
      (mix P p e).length := by
  have x := cut_length (Slice P e) (fun q => parity p q.1)
  have y := cut_length ((Slice P e).filter fun q => parity p q.1) (fun q => parity p q.2)
  simp [cnt,block,mix]
  simpa [mix] using (show (Slice P e).length = _ from x.symm.trans
    (congrArg (fun n => n + (mix P p e).length) y.symm))

def Profile.otherCap (h : Profile) (e : Int) (w : Cell) :=
  h.cycle e (fun i j => crossCap i j w + minorCap i j w)

theorem Data.other_cap (D : Data B U V P) (p : Int) {e : Int} (he : e=1 ∨ e=2)
    (toW : ∀ q ∈ Slice P e, weight q ∈ W) :
    (block p e true false P).length + (mix P p e).length ≤
      (profile p B).otherCap e (cell p (negs W)) := by
  let h := profile p B
  let w := cell p (negs W)
  let L := block p e true false P
  let R := mix P p e
  have other : L.length+R.length ≤ h.cycle e (fun i j => crossCap i j w + minorCap i j w) := by
    have aux (i j : Int) (ij : i=(j+e)%3) :=
      Nat.add_le_add (outside_slot D p ij toW).1 (outside_slot D p ij toW).2
    rw [← rows Prod.snd L,← rows Prod.snd R]
    rw [show ∀ a b c d f g : Nat, a+b+c+(d+f+g)=a+d+(b+f)+(c+g) by intros; omega]
    rcases he with rfl|rfl
    · exact Nat.add_le_add (Nat.add_le_add (aux 1 0 rfl) (aux 2 1 rfl)) (aux 0 2 rfl)
    · exact Nat.add_le_add (Nat.add_le_add (aux 2 0 rfl) (aux 0 1 rfl)) (aux 1 2 rfl)
  exact other

theorem Data.options (D : Data B U V P) (p : Int) {e : Int} (he : e=1 ∨ e=2)
    (toW : ∀ q ∈ Slice P e, weight q ∈ W) :
    let h := profile p B
    let w := cell p (negs W)
    cnt P e ≤ h.direct e w ∧
    cnt P e ≤ h.adjusted e w + penalty P p e B W := by
  let h := profile p B
  let w := cell p (negs W)
  have mass : w.mass = W.length := by simp [w,negs]
  have cw : w.c = (major p W).length := by
    have eq : (parity p ∘ (fun x => -x)) = parity p := by funext x; simp [parity]
    simp [w,major,negs,List.filter_map,eq]
  have c : h.sum.c = (major p B).length := by simp [h,profile_sum]
  have cap : cnt P e ≤ h.direct e w := by
    apply Nat.le_min.mpr
    constructor
    · rw [show h.total = Total B from profile_total p B]
      split
      · rename_i a
        have s : h.sum.mass = B.length := by simp [h,profile_sum]
        have := D.strict a.1 he toW (by omega)
        omega
      · exact (D.outside_cap he toW).1
    · have aux (i j : Int) (ij : i=(j+e)%3) :
          (slot P e j).length ≤ joint (cell p (row id i B)) (cell p (row id j B)) w := by
        apply digit_bound p ((D.np.filter _).filter _)
        intro q hq
        obtain ⟨x,y⟩ := slot_mem D ij hq
        exact ⟨x,y,List.mem_map.mpr ⟨_,toW _ (in_row.mp hq).1,rfl⟩⟩
      rw [cnt,← rows Prod.snd (Slice P e)]
      rcases he with rfl|rfl
      · exact Nat.add_le_add (Nat.add_le_add (aux 1 0 rfl) (aux 2 1 rfl)) (aux 0 2 rfl)
      · exact Nat.add_le_add (Nat.add_le_add (aux 2 0 rfl) (aux 0 1 rfl)) (aux 1 2 rfl)
  refine ⟨cap,?_⟩
  let L := block p e true false P
  let R := mix P p e
  have other : L.length + R.length ≤ h.cycle e (fun i j => crossCap i j w + minorCap i j w) :=
    D.other_cap p he toW
  have eq : cnt P e = (block p e true true P).length + L.length + R.length := outside_split _ _ _
  change cnt P e ≤ h.adjusted e w + penalty P p e B W
  unfold Profile.adjusted penalty
  rw [cw,c]
  omega

end Green24
