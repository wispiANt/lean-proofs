module

public import BM.Input

@[expose] public section

/-! An independent statement using strict increasing index lists twice. -/
namespace BM
variable {X : Type}

theorem indices (xs ys : List X) (n : Nat) :
    ys.Sublist xs ∧ ys.length = n ↔
      ∃ is : List (Fin xs.length), is.Pairwise (· < ·) ∧ is.length = n ∧
        ys = is.map xs.get := by
  constructor
  · rintro ⟨h,rfl⟩
    obtain ⟨is,rfl,hi⟩ := List.sublist_eq_map_getElem h
    exact ⟨is,hi,by simp,rfl⟩
  · rintro ⟨is,hi,rfl,rfl⟩
    exact ⟨List.map_getElem_sublist hi,by simp⟩

def Original (a : Input) :=
  ∀ n : Nat, ∃ N : Nat, ∀ xs : List (Point a.dim), xs.length = N →
    ∃ is : List (Fin xs.length), is.Pairwise (· < ·) ∧ is.length = n ∧
      ∃ p ∈ a.family, ∀ js : List (Fin (is.map xs.get).length),
        js.Pairwise (· < ·) → js.length = p.arity →
          p.holds (js.map (is.map xs.get).get)

theorem original_iff (a : Input) : Original a ↔ a.isES := by
  constructor
  · intro h n
    obtain ⟨N,H⟩ := h n
    refine ⟨N,?_⟩
    intro xs l
    obtain ⟨is,s,k,p,hp,t⟩ := H xs l
    obtain ⟨sub,len⟩ := (indices xs (is.map xs.get) n).mpr ⟨is,s,k,rfl⟩
    refine ⟨_,sub,len,p,hp,?_⟩
    intro ys u v
    obtain ⟨js,j,b,rfl⟩ := (indices _ _ _).mp ⟨u,v⟩
    exact t js j b
  · intro h n
    obtain ⟨N,H⟩ := h n
    refine ⟨N,?_⟩
    intro xs l
    obtain ⟨ys,u,v,p,hp,t⟩ := H xs l
    obtain ⟨is,s,k,rfl⟩ := (indices _ _ _).mp ⟨u,v⟩
    refine ⟨is,s,k,p,hp,?_⟩
    intro js j b
    exact t _ (List.map_getElem_sublist j) (by simpa using b)
end BM
