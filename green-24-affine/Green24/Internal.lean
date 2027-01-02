module

public import Green24.Bounds
public import Green24.Support

@[expose] public section

namespace Green24

variable {B U V : List Int} {P : List Copy}

/-- The majority-minority internal block needs opposite second digits. -/
def Profile.opposite (h : Profile) :=
  outerSlot h.a h.a h.sum + outerSlot h.b h.b h.sum + outerSlot h.c h.c h.sum

theorem Data.opposite (D : Data B U V P) (p : Int) :
    (block p 0 true false P).length ≤ (profile p B).opposite := by
  have aux (j : Int) (eq : j=(j+0)%3) :
      (row Prod.snd j (block p 0 true false P)).length ≤
      outerSlot (cell p (row id j B)) (cell p (row id j B)) (cell p B) := by
    rw [← outer_eq,crossCap,← cell_main,← cell_other,← triple_cell p B]
    apply digit_bound p ((block_nd D _ _ _ _).filter _)
    intro q h
    obtain ⟨hq,r⟩ := in_row.mp h
    obtain ⟨x,y,t⟩ := block_mem D hq
    obtain ⟨a,b⟩ := slot_mem D eq (in_row.mpr ⟨t,r⟩)
    rw [col_true] at x
    rw [col_false] at y
    obtain ⟨z,hz,e⟩ := D.inside t
    exact ⟨List.mem_filter.mpr ⟨a,(List.mem_filter.mp x).2⟩,
      List.mem_filter.mpr ⟨b,(List.mem_filter.mp y).2⟩,List.mem_map.mpr ⟨z,hz,by rw [e]⟩⟩
  rw [Profile.opposite,profile_sum,← rows Prod.snd (block p 0 true false P)]
  exact Nat.add_le_add (Nat.add_le_add (aux 0 rfl) (aux 1 rfl)) (aux 2 rfl)

def Profile.cSquares (h : Profile) := h.a.c*h.a.c+h.b.c*h.b.c+h.c.c*h.c.c
def Profile.dSquares (h : Profile) := h.a.d*h.a.d+h.b.d*h.b.d+h.c.d*h.c.d
def Profile.dCost (h : Profile) := min (K h.sum.d) h.dSquares + h.opposite + h.sum.d*h.sum.d/2
def Profile.sameCap (h : Profile) := min (K h.sum.c) h.cSquares + h.dCost
def Profile.paidCap (h : Profile) := K h.sum.c + h.dCost

theorem Data.costs (D : Data B U V P) (st : StrengthenedBelow B.length)
    (p : Int) (cp : 0 < (major p B).length) (dp : 0 < (minor p B).length) :
    cnt P 0 ≤ (profile p B).sameCap ∧
    cnt P 0 + penalty P p 1 B U + penalty P p 2 B V ≤ (profile p B).paidCap := by
  have s : (major p B).length + (minor p B).length = B.length := cut_length _ _
  have cs : StrengthenedBelow ((col p true B).length+1) :=
    shorter (by rw [col_true]; omega) st
  have ds : StrengthenedBelow (col p false B).length :=
    shorter (by rw [col_false]; omega) st
  have t := branch_gain cs (D.nb.filter _) (by simpa using cp)
    (block_nd D p 0 true true) (fun _ h => block_inside D h)
    (block_external D p D.nu D.ru (fun _ => D.first))
    (block_external D p D.nv D.rv (fun _ => D.second))
  have q := bound_internal ds (D.nb.filter _) (by simpa using dp)
    (block_nd D p 0 false false) (fun _ h => block_inside D h)
  have a := D.opposite p
  have b := cross_digits D p
  have u := cross_rows D p true true
  have v := cross_rows D p false false
  simp only [col_true,col_false] at t q b u v
  have commute (i : Int) (f : Int → Bool) : row id i (B.filter f) = (row id i B).filter f := by
    simp only [row,List.filter_filter]
    exact List.filter_congr fun _ _ => Bool.and_comm _ _
  have e : (profile p B).cSquares=dot (major p B) (major p B) := by
    simp only [Profile.cSquares,profile,cell_c,dot,size,major,commute]
  have f : (profile p B).dSquares=dot (minor p B) (minor p B) := by
    simp only [Profile.dSquares,profile,cell,dot,size,minor,commute]
  unfold Profile.sameCap Profile.paidCap Profile.dCost penalty
  rw [e,f,profile_sum,cell_c,blocks P p 0]
  change _ ≤ _ + (min (K (minor p B).length) _ + _ + (minor p B).length*(minor p B).length/2) ∧
    _ ≤ _ + (min (K (minor p B).length) _ + _ + (minor p B).length*(minor p B).length/2)
  omega

end Green24
