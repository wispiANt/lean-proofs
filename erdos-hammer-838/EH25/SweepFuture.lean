module

public import EH25.SweepCanonical

/-! Finite palettes and a uniform bound for the preliminary future
thinnings in the sweep-to-sweep step. -/

@[expose] public section
namespace EH25.SweepOnline
variable {C X I : Type}

def maps [DecidableEq I] [Inhabited C] (palette : List C) : List I → List (I → C)
  | [] => [fun _ => default]
  | i::is => palette.flatMap fun c =>
      (maps palette is).map fun g x => if x = i then c else g x

theorem maps_mem [DecidableEq I] [Inhabited C] (palette : List C)
    (full : ∀ c, c ∈ palette) (is : List I) (f : I → C) :
    ∃ g ∈ maps palette is, ∀ i ∈ is, g i = f i := by
  induction is with
  | nil => exact ⟨fun _ => default,by simp [maps]⟩
  | cons i is ih =>
    obtain ⟨g,hg,e⟩ := ih
    refine ⟨_,List.mem_flatMap.mpr ⟨f i,full _,List.mem_map.mpr ⟨g,hg,rfl⟩⟩,?_⟩
    intro x hx
    split
    next h => rw [h]
    next h => exact e x ((List.mem_cons.mp hx).resolve_left h)

abbrev Track (C : Type) (d : Nat) := Fin (d+1) → C

def tracks [Inhabited C] (palette : List C) (d : Nat) : List (Track C d) :=
  maps palette (List.finRange (d+1))

theorem tracks_full [Inhabited C] (palette : List C) (full : ∀ c, c ∈ palette)
    (d : Nat) (f : Track C d) : f ∈ tracks palette d := by
  obtain ⟨g,hg,e⟩ := maps_mem palette full (List.finRange (d+1)) f
  have eq : g = f := by
    funext i
    apply e
    exact List.mem_iff_getElem.mpr ⟨i.val,by simp,by simp⟩
  exact eq ▸ hg

theorem subwords_length (xs : List X) : (subwords xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => simp [subwords]
  | cons x xs ih => simp [subwords,ih,Nat.pow_succ,Nat.mul_two]

def preliminary (r d k : Nat) : Nat → Nat
  | 0 => k
  | m+1 => multiNeed r id (preliminary r d k m) (List.range (d+1))

theorem many_tracks (palette : List C) (full : ∀ c, c ∈ palette)
    (d k : Nat) (is : List I) (f : I → List X → C) (xs : List X)
    (size : preliminary palette.length d k is.length ≤ xs.length) :
    ∃ ys : List X, ys.Sublist xs ∧ k ≤ ys.length ∧
      ∀ i ∈ is, ∀ j, j ≤ d → MonoAt j (f i) ys := by
  induction is generalizing xs with
  | nil => exact ⟨xs,List.Sublist.refl _,size,by simp⟩
  | cons i is ih =>
    obtain ⟨zs,sz,lz,stable⟩ := all_arities palette full id
      (preliminary palette.length d k is.length) (List.range (d+1)) (fun _ => f i) xs size
    obtain ⟨ys,sy,ly,h⟩ := ih zs lz
    refine ⟨ys,sy.trans sz,ly,?_⟩
    intro j hj a ha
    rcases List.mem_cons.mp hj with rfl | hj
    · obtain ⟨c,hc⟩ := stable a (List.mem_range.mpr (by omega))
      exact ⟨c,fun ps sub => hc ps (sub.trans sy)⟩
    exact h j hj a ha

/-- The function returned is defined on every prefix and track. Only
actual earlier sublists and realizable future tuples constrain it. -/
theorem future [Inhabited C] (palette : List C) (full : ∀ c, c ∈ palette)
    (d k : Nat) (past : List I) (f : List I → List X → C) (xs : List X)
    (size : preliminary palette.length d k (2 ^ past.length) ≤ xs.length) :
    ∃ (ys : List X) (report : List I → Track C d), ys.Sublist xs ∧ k ≤ ys.length ∧
      ∀ ps : List I, ps.Sublist past → ∀ zs : List X, zs.Sublist ys →
        ∀ j : Fin (d+1), zs.length = j.val → report ps j = f ps zs := by
  rw [← subwords_length past] at size
  obtain ⟨ys,sy,ly,h⟩ := many_tracks palette full d k (subwords past) f xs size
  classical
  have value (ps : List I) (j : Fin (d+1)) : ∃ c : C, ps.Sublist past →
      ∀ zs : List X, zs.Sublist ys → zs.length = j.val → c = f ps zs := by
    by_cases e : ps.Sublist past
    · obtain ⟨c,hc⟩ := h ps (subwords_mem e) j.val (by omega)
      exact ⟨c,fun _ zs sz len => (hc zs sz len).symm⟩
    exact ⟨default,fun p => False.elim (e p)⟩
  exact ⟨ys,fun ps j => (value ps j).choose,sy,ly,
    fun ps p zs sz j len => (value ps j).choose_spec p zs sz len⟩

end EH25.SweepOnline
