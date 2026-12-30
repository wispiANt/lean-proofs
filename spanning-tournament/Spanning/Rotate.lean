module

public import Spanning.Triangle

@[expose] public section
namespace Spanning
variable {n : Nat} {T : Digraph n} {A B : List (Fin n)} {x : Fin n}

theorem split_three (nd : A.Nodup) (len : A.length = 3) (hx : x ∈ A) :
    ∃ u v, [x,u,v].Nodup ∧ ∀ z, z ∈ [x,u,v] ↔ z ∈ A := by
  have l := List.length_erase_of_mem hx
  rw [len] at l
  obtain ⟨u,v,eq⟩ : ∃ u v, A.erase x = [u,v] := by
    generalize A.erase x = L at *
    match L with
    | [u,v] => exact ⟨u,v,rfl⟩
    | [] | [_] | _::_::_::_ => simp at l
  have rest := nd.erase x
  rw [eq] at rest
  have mem (z) : z ∈ [u,v] ↔ z ≠ x ∧ z ∈ A := by rw [← eq,nd.mem_erase_iff]
  refine ⟨u,v,List.nodup_cons.mpr ⟨by simp [mem],rest⟩,?_⟩
  intro z
  rw [List.mem_cons,mem]
  grind

/-- In a regular tournament of order nine, a block of three beating
another block of three is cyclic. Start its enumeration at any vertex. -/
theorem rotate_block (t : Tournament T) (reg : ∀ v, indeg (rev T) v = 4)
    (na : A.Nodup) (nb : B.Nodup) (la : A.length = 3) (lb : B.length = 3)
    (ab : ∀ i ∈ A, ∀ j ∈ B, T i j) (hx : x ∈ A) :
    ∃ u ∈ A, ∃ v ∈ A, T x u ∧ T u v ∧ T v x := by
  classical
  obtain ⟨u,v,nd,mem⟩ := split_three na la hx
  have hu := (mem u).mp (by simp)
  have hv := (mem v).mp (by simp)
  have uniq (i) (hi : i ∈ A) (j) (hj : j ∈ A) (l) (hl : l ∈ A)
      (ij : T i j) (il : T i l) : j = l := by
    apply Classical.byContradiction
    intro ne
    have fresh (a) (ha : a ∈ A) : a ∉ B := fun m => t.1.1 a (ab a ha a m)
    have nd' : (j::l::B).Nodup :=
      List.nodup_cons.mpr ⟨by simp [ne,fresh j hj],List.nodup_cons.mpr ⟨fresh l hl,nb⟩⟩
    have sub : j::l::B ⊆ (List.finRange n).filter (fun a => decide (rev T a i)) := by
      intro a ma
      refine List.mem_filter.mpr ⟨List.mem_finRange a,decide_eq_true ?_⟩
      simp only [List.mem_cons] at ma
      rcases ma with rfl|rfl|ha
      · exact ij
      · exact il
      · exact ab i hi a ha
    have := nd'.length_le_of_subset sub
    rw [← indeg_eq_filter,reg,List.length_cons,List.length_cons,lb] at this
    omega
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  obtain ⟨⟨xu,xv⟩,uv,_⟩ := nd
  have a := t.1.2 x u xu
  have b := t.1.2 x v xv
  have c := t.1.2 u v uv
  have d := uniq x hx u hu v hv
  have e := uniq u hu x hx v hv
  have f := uniq v hv x hx u hu
  rcases a with a|a
  · exact ⟨u,hu,v,hv,a,by grind⟩
  · exact ⟨v,hv,u,hu,by grind⟩

end Spanning
