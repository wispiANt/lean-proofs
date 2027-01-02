module

public import Green24.Allocation
public import Green24.Model

@[expose] public section

namespace Green24

def Profile.shift (h : Profile) (e : Int) := h.cycle e (fun i j => i.c*j.d)

theorem profile_shift (p e : Int) (B : List Int) (he : e=1 ∨ e=2) :
    (profile p B).shift e = shifted p e B := by
  have commute (i : Int) (f : Int → Bool) : row id i (B.filter f) = (row id i B).filter f := by
    simp only [row,List.filter_filter]
    exact List.filter_congr fun _ _ => Bool.and_comm _ _
  unfold Profile.shift Profile.cycle shifted
  rcases he with rfl|rfl <;>
    simp only [profile,cell_c,if_pos,Int.reduceEq,major,minor,size,commute] <;> rfl

/-- A numerical formulation of the remaining large-size inequalities.
The worst excess is achieved at the direct cap and the least possible
internal contribution consistent with the cross and minority caps. -/
def Allocation (h : Profile) (e : Int) (w : Cell) (both : Bool) : Prop :=
  let c := h.sum.c
  let d := h.sum.d
  let x := h.direct e w
  Charge h.sum.mass c d h.dot (h.shift e) (h.shift (3-e)) w.mass x
    (over c w.c (x-h.otherCap e w)) both

def LargeEstimates : Prop :=
  ∀ (h : Profile) (e : Int) (w : Cell), (e=1 ∨ e=2) →
    0 < h.sum.d → h.sum.d ≤ h.sum.c → Large h.sum.c h.sum.d →
    Critical h.sum.mass h.total w.mass (h.direct e w) →
    ∀ both, Allocation h e w both

theorem Charge.weaken {m c d l f g w x i x' i' : Nat} {both : Bool}
    (charge : Charge m c d l f g w x i both)
    (le : 3*x' + i ≤ 3*x + i') : Charge m c d l f g w x' i' both := by
  unfold Charge at *
  split at charge <;> split <;> first | contradiction | omega

variable {B U V W : List Int} {P : List Copy}

theorem Data.allocated (D : Data B U V P) (p : Int) {e : Int} (he : e=1 ∨ e=2)
    (toW : ∀ q ∈ Slice P e, weight q ∈ W) (both : Bool)
    (h : Allocation (profile p B) e (cell p (negs W)) both) :
    Paid B W P p e both := by
  have neg : (cell p (negs W)).c = (major p W).length := by
    have eq : (parity p ∘ (fun x => -x)) = parity p := by funext x; simp [parity]
    simp [major,negs,List.filter_map,eq]
  unfold Allocation at h
  dsimp only at h
  rw [profile_sum,cell_mass,cell_c,profile_dot, profile_shift _ _ _ he,
    profile_shift _ _ _ (show 3-e=1 ∨ 3-e=2 by omega),cell_mass,
    show (negs W).length = W.length by simp [negs],neg] at h
  apply Charge.weaken h
  have low := D.other_cap p he toW
  have cap := (D.options p he toW).1
  have := outside_split p e P
  unfold excess over
  omega

theorem Data.large (D : Data B U V P) (st : StrengthenedBelow B.length)
    (p : Int) (dp : 0 < (minor p B).length) (ord : (minor p B).length ≤ (major p B).length)
    (reg : Large (major p B).length (minor p B).length)
    (est : LargeEstimates) : Budget B.length U.length V.length P.length := by
  have pay (e : Int) (he : e=1 ∨ e=2) (W : List Int)
      (toW : ∀ q ∈ Slice P e, weight q ∈ W)
      (crit : Critical B.length (Total B) W.length (cnt P e))
      (both : Bool) : Paid B W P p e both := by
    apply D.allocated p he toW
    apply est _ _ _ he
    · rw [profile_sum]; exact dp
    · rw [profile_sum,cell_c]; exact ord
    · rw [profile_sum,cell_c]; exact reg
    · rw [profile_sum,cell_mass,profile_total,cell_mass,
        show (negs W).length = W.length by simp [negs]]
      exact crit.mono (D.options p he toW).1
  exact D.of_paid st p dp ord reg (pay 1 (.inl rfl) U (fun _ => D.first))
    (pay 2 (.inr rfl) V (fun _ => D.second))

end Green24
