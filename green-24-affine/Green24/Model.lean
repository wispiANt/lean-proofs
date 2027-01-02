module

public import Green24.Options
public import Green24.Finite

@[expose] public section

namespace Green24

def Profile.dot (h : Profile) := h.a.c*h.a.d + h.b.c*h.b.d + h.c.c*h.c.d

def Profile.branchLimit (h : Profile) :=
  K h.sum.c + K h.sum.d + h.dot + h.sum.d*h.sum.d/2

def Profile.directLimit (h : Profile) :=
  min (min (K h.sum.mass) h.inner) (h.sum.mass*h.sum.mass - 2*h.total)

def Passes (h : Profile) (u v : Cell) : Prop :=
  let m := h.sum.mass
  Budget m u.mass v.mass (h.directLimit + h.direct 1 u + h.direct 2 v) ∨
  Budget m u.mass v.mass (h.branchLimit + h.adjusted 1 u + h.adjusted 2 v)

theorem profile_dot (p : Int) (B : List Int) :
    (profile p B).dot = dot (major p B) (minor p B) := by
  have commute (i : Int) (f : Int → Bool) : row id i (B.filter f) = (row id i B).filter f := by
    simp only [row,List.filter_filter]
    exact List.filter_congr fun _ _ => Bool.and_comm _ _
  simp only [Profile.dot,profile,dot,size,cell_c]
  unfold major minor
  simp only [commute]
  rfl

theorem Budget.weaken {m u v t k : Nat} (h : Budget m u v t) (le : k ≤ t) :
    Budget m u v k := by unfold Budget at *; omega

theorem Data.of_passes {B U V : List Int} {P : List Copy}
    (D : Data B U V P) (st : StrengthenedBelow B.length) (p : Int)
    (cp : 0 < (major p B).length) (dp : 0 < (minor p B).length)
    (h : Passes (profile p B) (cell p (negs U)) (cell p (negs V))) :
    Budget B.length U.length V.length P.length := by
  have r : cnt P 0 + cnt P 1 + cnt P 2 = P.length := rows weight P
  have x := D.options p (.inl rfl) (W := U) (fun _ => D.first)
  have y := D.options p (.inr rfl) (W := V) (fun _ => D.second)
  unfold Passes at h
  simp only [profile_sum,cell_mass,negs,List.length_map] at h
  rcases h with a|b
  · apply a.weaken
    have t := (D.profile_caps p).1
    have bound : cnt P 0 ≤ (profile p B).directLimit := by
      unfold Profile.directLimit
      rw [profile_total,profile_sum,cell_mass]
      exact Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨D.internal st,t⟩,by have := D.inside_cap; omega⟩
    rw [← r]
    exact Nat.add_le_add (Nat.add_le_add bound x.1) y.1
  · apply b.weaken
    have bound : cnt P 0 + penalty P p 1 B U + penalty P p 2 B V ≤ (profile p B).branchLimit := by
      unfold Profile.branchLimit
      rw [profile_sum,profile_dot,cell_c]
      exact D.branch st p cp dp
    have a := x.2
    have b := y.2
    unfold negs at a b
    omega

/-- A sufficient numerical test for a *particular* size. The two
targets use the same profile, including its second binary digits. -/
def NumericStep (m : Nat) : Prop :=
  ∀ h : Profile, h.sum.mass = m → 0 < h.sum.d → h.sum.d ≤ h.sum.c →
    0 < h.total → ∀ u v : Cell, 0 < u.mass + v.mass →
    (m = 7 ∨ Critical m h.total u.mass (h.direct 1 u) ∨
      Critical m h.total v.mass (h.direct 2 v)) → Passes h u v

theorem Critical.mono {m z w x y : Nat} (hx : Critical m z w x) (xy : x ≤ y) :
    Critical m z w y := by unfold Critical at *; omega

theorem split_of_numeric {m : Nat} (test : NumericStep m) : SplitStep m := by
  intro st B U V P D len split pos critical
  obtain ⟨p,ne,le⟩ := choose_parity split
  have dp : 0 < (minor p B).length := Nat.pos_of_ne_zero ne
  have cp : 0 < (major p B).length := by rw [← cell_c]; exact Nat.lt_of_lt_of_le dp le
  rw [← len]
  apply D.of_passes (by rw [len]; exact st) p cp dp
  apply test
  · rw [profile_sum,cell_mass,len]
  · rw [profile_sum]; exact dp
  · rw [profile_sum]; exact le
  · rw [profile_total]; exact pos
  · simpa [negs] using D.nonempty
  rw [profile_total,cell_mass,cell_mass]
  rcases critical with h|h|h
  · exact .inl h
  · rw [show (negs U).length = U.length by simp [negs]]
    exact .inr (.inl (h.mono (D.options p (.inl rfl) (W := U) (fun _ => D.first)).1))
  · rw [show (negs V).length = V.length by simp [negs]]
    exact .inr (.inr (h.mono (D.options p (.inr rfl) (W := V) (fun _ => D.second)).1))

end Green24
