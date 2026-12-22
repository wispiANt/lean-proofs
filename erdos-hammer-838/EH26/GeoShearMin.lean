module

public import EH26.GeoSort

/-! The original convex-count minimum with no restriction on abscissae. -/

@[expose] public section
namespace EH26.Geo.RealPlane

def RawRealized (n k : Nat) := ∃ xs, Raw xs ∧ xs.length = n ∧ convexCount xs = k

open Classical in
noncomputable def rawF (n : Nat) :=
  if h : ∃ k, RawRealized n k ∧ ∀ j, RawRealized n j → k ≤ j then h.choose else 0

theorem Valid.raw {xs : List Pt} (v : Valid xs) : Raw xs := by
  refine ⟨?_,?_,v.general⟩
  · refine List.Pairwise.imp ?_ v.order
    intro p q h e
    obtain ⟨i,t⟩ := (Pos.strict h).some
    subst q
    grind
  · intro a ha b hb ne
    rcases v.order.compare ha hb ne with l|l
    · exact .inl l
    · exact .inr (.inl l)

theorem raw_iff (n k : Nat) : RawRealized n k ↔ RealizedF n k := by
  constructor
  · rintro ⟨xs,h,e,c⟩
    obtain ⟨ys,v,l,t⟩ := normalize h
    exact ⟨ys,v,l.trans e,t.trans c⟩
  · rintro ⟨xs,h,e,c⟩
    exact ⟨xs,h.raw,e,c⟩

theorem rawF_eq (n : Nat) : rawF n = Geo.f n := by
  have eq : RawRealized = RealizedF := funext fun i => funext fun k => propext (raw_iff i k)
  rw [← f_eq]
  unfold rawF f
  rw [eq]

theorem rawF_spec (n : Nat) :
    (∃ xs, Raw xs ∧ xs.length = n ∧ convexCount xs = rawF n) ∧
    ∀ xs, Raw xs → xs.length = n → rawF n ≤ convexCount xs := by
  rw [rawF_eq]
  have e := Geo.f_spec n
  refine ⟨(raw_iff _ _).mpr ((realizedF _ _).mpr e.1),?_⟩
  intro xs h l
  obtain ⟨ys,v,a,b⟩ := (realizedF _ _).mp ((raw_iff _ _).mp
    (show RawRealized n (convexCount xs) from ⟨xs,h,l,rfl⟩))
  exact b ▸ e.2 ys v a

end EH26.Geo.RealPlane
