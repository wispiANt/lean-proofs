module

public import EH26.RenderSchedule

/-! Enumerate only one copy's answers per time. The other copies
skip, and a proposed nonempty column already splits and respects
the leaf order before we check the full calendar. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Render
open EH25.Opt

abbrev Column := Nat → Nat → Nat
def skip : Column := fun _ _ => 0
def single (r : Nat) (f : Nat → Nat) : Column := fun i x => if i = r then f x else 0

def orderedSplit (m : Nat) (f : Nat → Nat) :=
  (∃ x ≤ m, ∃ y ≤ m, 0 < f x ∧ 0 < f y ∧ f x ≠ f y) ∧
    ∀ y ≤ m, ∀ x < y, 0 < f x → 0 < f y → f x ≤ f y

instance (m : Nat) (f : Nat → Nat) : Decidable (orderedSplit m f) := by
  unfold orderedSplit
  infer_instance

def columns (c : Nat) (A : Nat → Code) :=
  skip :: (List.range c).flatMap fun r =>
    let m := (A r).last
    ((tables 0 (fun _ => List.range (m+2)) (List.range (m+1))).filter fun f =>
      decide (orderedSplit m f)).map (single r)

variable {k c : Nat} {A : Nat → Code}

def column (a : Arena k c A) (t : Nat) : Column := fun r x =>
  if r < c ∧ x ≤ (A r).last then a.tree r t x else 0

theorem column_mem (a : Arena k c A) (h : Small a) (t : Nat) :
    column a t ∈ columns c A := by
  by_cases active : a.Active t
  · obtain ⟨r,hr,x,hx,px⟩ := active
    obtain ⟨y,hy,py,ne⟩ := (a.refine r hr).splits _ _ hx px
    have e (z) (hz : z ≤ (A r).last) : column a t r z = a.tree r t z := if_pos ⟨hr,hz⟩
    have split : orderedSplit (A r).last (column a t r) := by
      refine ⟨⟨x,hx,y,hy,?_⟩,?_⟩
      · rw [e x hx,e y hy]
        exact ⟨px,py,ne⟩
      · intro j hj i ij
        rw [e i (by omega),e j hj]
        exact (a.refine r hr).order t i j ij hj
    have m := (tables_iff 0 (fun _ => List.range ((A r).last+2))
      (List.range ((A r).last+1)) List.nodup_range (column a t r)).mpr (by
        simp only [List.mem_range,Nat.lt_succ_iff]
        exact ⟨fun i hi => by rw [e i hi]; exact h.children r hr t i,
          fun i hi => if_neg (fun v => hi v.2)⟩)
    refine List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨r,List.mem_range.mpr hr,
      List.mem_map.mpr ⟨column a t r,List.mem_filter.mpr ⟨m,decide_eq_true split⟩,?_⟩⟩))
    funext i z
    by_cases eq : i = r
    · simp [single,eq]
    rw [single,if_neg eq,column]
    split
    · next u =>
      exact Eq.symm (Nat.eq_zero_of_not_pos fun p =>
        eq (a.owner i u.1 r hr t z x u.2 hx p px))
    · rfl
  · have zero : column a t = skip := by
      funext r x
      rw [column,skip]
      split
      · next u => exact Nat.eq_zero_of_not_pos fun p => active ⟨r,u.1,x,u.2,p⟩
      · rfl
    rw [zero]
    exact List.mem_cons_self

end EH26.Geo.Words.Game.Render
