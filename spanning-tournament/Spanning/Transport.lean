module

public import Spanning.Cuts

@[expose] public section
namespace Spanning
variable {n k : Nat} {D M : Digraph n}

private theorem map_distinct (f : Fin n → Fin n) (inj : ∀ a b, f a = f b → a = b)
    (l : List (Fin n)) (nd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih tail⟩
    intro mem
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp mem
    exact fresh (inj b a eq ▸ hb)

/-- A homomorphism from a tournament into a loopless host of the same
order is a bijection. Transfer strength using the preimage of each cut. -/
theorem transport_model (d : Semicomplete D) (t : Tournament M) (h : Strong M k)
    (f : Fin n → Fin n) (arcs : ∀ a b, M a b → D (f a) (f b)) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T k := by
  have inj (a b) (eq : f a = f b) : a = b := by
    apply Classical.byContradiction
    intro ne
    rcases t.1.2 a b ne with e|e
    · exact d.1 (f b) (eq ▸ arcs a b e)
    · exact d.1 (f b) (eq ▸ arcs b a e)
  have onto (x) : ∃ a, f a = x := by
    apply Classical.byContradiction
    intro no
    have fresh : x ∉ (List.finRange n).map f := by
      intro mem
      obtain ⟨a,_,eq⟩ := List.mem_map.mp mem
      exact no ⟨a,eq⟩
    have nd := List.nodup_cons.mpr ⟨fresh,map_distinct f inj _ (List.nodup_finRange n)⟩
    have := nd.length_le_of_subset (l₂ := List.finRange n) (fun a _ => List.mem_finRange a)
    simp at this
    omega
  let g (x) := Classical.choose (onto x)
  have fg (x) : f (g x) = x := Classical.choose_spec (onto x)
  have gf (a) : g (f a) = a := inj _ _ (fg _)
  let T : Digraph n := fun x y => M (g x) (g y)
  refine ⟨T,⟨⟨fun x => t.1.1 _,?_⟩,fun x y => t.2 _ _⟩,?_,strong_iff_cuts.mpr ⟨h.1,?_⟩⟩
  · intro x y ne
    exact t.1.2 _ _ (fun eq => ne (by rw [← fg x,← fg y,eq]))
  · intro x y e
    simpa only [fg] using arcs (g x) (g y) e
  · intro s nd sz A x y hx hy ax ay
    have gi (a b) (eq : g a = g b) : a = b := by rw [← fg a,← fg b,eq]
    have mem (a) : a ∈ s.map g ↔ f a ∈ s := by
      constructor
      · intro ma
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ma
        rwa [fg]
      · intro ma
        exact List.mem_map.mpr ⟨f a,ma,gf a⟩
    obtain ⟨u,v,hu,hv,au,av,e⟩ := (strong_iff_cuts.mp h).2 (s.map g)
      (map_distinct g gi s nd) (by simpa using sz) (fun a => A (f a)) (g x) (g y)
      (by rwa [mem,fg]) (by rwa [mem,fg]) (by rwa [fg]) (by rwa [fg])
    exact ⟨f u,f v,fun m => hu ((mem u).mpr m),fun m => hv ((mem v).mpr m),
      au,av,by simpa only [T,gf] using e⟩

end Spanning
