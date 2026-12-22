module

public import EH26.RenderArenas

/-! Enumerate the slope orders without comparing two codes for
equality. In particular signs outside the alphabet need no test. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Render
open EH25.Opt

/-- Select one distinct remaining label and remove one occurrence.
The recursion uses the number of labels still to take. -/
def permutations : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, xs => (unique xs).flatMap fun i =>
    (permutations n (xs.erase i)).map (i :: ·)

theorem permutations_iff {xs ys : List Nat} {n : Nat} (h : xs.length = n) :
    ys ∈ permutations n xs ↔ ys.Perm xs := by
  induction n generalizing xs ys with
  | zero =>
    rw [List.length_eq_zero_iff.mp h]
    simp [permutations]
  | succ n ih =>
    have bound {x} (m : x ∈ xs) : (xs.erase x).length = n := by
      rw [List.length_erase_of_mem m,h,Nat.add_sub_cancel]
    simp only [permutations,List.mem_flatMap,List.mem_map,(distinct _).2]
    constructor
    · rintro ⟨x,m,z,k,rfl⟩
      exact (((ih (bound m)).mp k).cons x).trans (List.perm_cons_erase m).symm
    · intro p
      cases ys with
      | nil => have := p.length_eq; simp at this; omega
      | cons y ys =>
        have m := p.subset List.mem_cons_self
        exact ⟨y,m,ys,(ih (bound m)).mpr ((p.trans (List.perm_cons_erase m)).cons_inv),rfl⟩

/-- Lift a permutation of values to a permutation of their labels. -/
private theorem relabel {α : Type} (f : Nat → α) {xs : List Nat} {ys : List α}
    (h : ys.Perm (xs.map f)) : ∃ zs : List Nat, zs.Perm xs ∧ zs.map f = ys := by
  induction ys generalizing xs with
  | nil =>
    have v : xs = [] := by simpa using h.length_eq.symm
    exact ⟨xs,.rfl,by rw [v]; rfl⟩
  | cons y ys ih =>
    obtain ⟨i,m,e⟩ := List.mem_map.mp (h.subset List.mem_cons_self)
    have p := h.trans ((List.perm_cons_erase m).map f)
    rw [List.map_cons,e] at p
    obtain ⟨l,w,u⟩ := ih p.cons_inv
    exact ⟨i::l,(w.cons i).trans (List.perm_cons_erase m).symm,by rw [List.map_cons,e,u]⟩

def readCode (xs : List Code) (i : Nat) : Code :=
  xs.getD i ⟨0,fun _ => 0,fun _ _ _ => false⟩

theorem read_order (xs : List Code) : (List.range xs.length).map (readCode xs) = xs := by
  apply List.ext_getElem
  · simp
  · intro i _ hi
    rw [List.getElem_map,List.getElem_range,readCode,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi]
    rfl

def orders (xs : List Code) (n : Nat) : List (List Code) :=
  let ids := (List.replicate n (List.range xs.length)).flatten
  (permutations ids.length ids).map (List.map (readCode xs))

theorem orders_iff {xs ys : List Code} {n : Nat} :
    ys ∈ orders xs n ↔ ys.Perm (List.replicate n xs).flatten := by
  have eq : ((List.replicate n (List.range xs.length)).flatten.map (readCode xs)) =
      (List.replicate n xs).flatten := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.replicate_succ,List.flatten_cons,List.flatten_cons,
        List.map_append,read_order,ih]
  rw [← eq,orders,List.mem_map]
  simp only [permutations_iff rfl]
  exact ⟨fun ⟨l,p,e⟩ => e ▸ p.map _,relabel _⟩

theorem keep {k c : Nat} {A : Nat → Code} (g : Win k c A) :
    Nonempty (Win k ((List.range c).map A).length (readCode ((List.range c).map A))) := by
  rw [List.length_map,List.length_range]
  refine ⟨g.restrict ⟨id,fun _ h => h,fun _ _ h _ => h,?_⟩⟩
  intro r hr
  have b : r < ((List.range c).map A).length := by simpa using hr
  rw [readCode,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem b,
    List.getElem_map,List.getElem_range]
  rfl

def feasible (k : Nat) (xs : List Code) :=
  ∃ c : Nat, ∃ A : Nat → Code, ((List.range c).map A).Perm xs ∧ Nonempty (Win k c A)

theorem feasible_iff (k : Nat) (xs : List Code) (n : Nat) :
    feasible k (List.replicate n xs).flatten ↔ ∃ l ∈ orders xs n, ∃ a ∈ arenas k l.length (readCode l), a.Won := by
  simp only [arenas_iff,orders_iff]
  constructor
  · rintro ⟨c,A,p,⟨g⟩⟩
    exact ⟨_,p,keep g⟩
  · rintro ⟨l,p,w⟩
    exact ⟨l.length,readCode l,by rwa [read_order],w⟩

end EH26.Geo.Words.Game.Render
