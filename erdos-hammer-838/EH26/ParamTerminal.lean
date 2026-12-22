module

public import EH26.ParamGroups

/-! Rational terminal intervals at every point, chosen before the
uniform band is sampled. Empty groups use the same placement theorem. -/

@[expose] public section
namespace EH26.Param
open Band Geo.Words.Game.Marker Erdos838.Geometry EH25.Geo.Separation

variable {k d G : Nat} (F : Frame k d)

def incident (G : Nat) (u : Point) (j : Nat) :=
  (F.pts.filter fun v => decide (u.x ≠ v.x ∧ group F.q G (F.edge u v) = j)).map (Erdos838.Geometry.slope u)

theorem earlier {i j : Nat} {u : Point} (hu : u ∈ F.pts) (h : i < j) :
    Earlier (incident F G u i) (incident F G u j) := by
  intro a ha b hb
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
  simp only [List.mem_filter,decide_eq_true_eq] at hv hz
  have lt := group_order (show group F.q G (F.edge u v) < group F.q G (F.edge u z) by
    rwa [hv.2.2,hz.2.2])
  exact F.slopes u hu z hz.1 v hv.1 hz.2.1 hv.2.1 lt

theorem pair {u v : Point} (hu : u ∈ F.pts) (hv : v ∈ F.pts) (h : u.x < v.x)
    {i : Nat} (same : group F.q G (F.edge u v) = i) :
    Erdos838.Geometry.slope u v ∈ incident F G u i ∧ Erdos838.Geometry.slope u v ∈ incident F G v i := by
  constructor
  · exact List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨hv,decide_eq_true ⟨Rat.ne_of_lt h,same⟩⟩,rfl⟩
  · have e := (congrArg (group F.q G) (F.symm v u)).trans same
    exact List.mem_map.mpr ⟨u,List.mem_filter.mpr
      ⟨hu,decide_eq_true ⟨(Rat.ne_of_lt h).symm,e⟩⟩,slope_symm v u⟩

theorem terminal (G : Nat) (bad : List Rat) :
    ∃ Y : Point → Terminal G, (∀ u, (Y u).point = u) ∧
      ∀ u ∈ F.pts, ∀ j < G, Fits bad (incident F G u j) ((Y u).band j) := by
  classical
  let f := fun u => if u ∈ F.pts then incident F G u else fun _ => []
  have eq (u) (hu : u ∈ F.pts) : f u = incident F G u := if_pos hu
  have a (u) : ∃ z : Terminal G, z.point = u ∧ ∀ j < G, Fits bad (f u j) (z.band j) := by
    apply Terminal.place
    intro i j h _
    by_cases hu : u ∈ F.pts
    · rw [eq u hu]; exact earlier F hu h
    · simp [f,hu,Earlier]
  exact ⟨fun u => (a u).choose,fun u => (a u).choose_spec.1,fun u hu => by
    rw [← eq u hu]; exact (a u).choose_spec.2⟩

end EH26.Param
