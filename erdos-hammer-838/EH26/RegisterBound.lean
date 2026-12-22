module

public import EH26.BandTransfer
public import EH26.RegisterPaths

/-! The leaf cap used in pruning follows from the geometric chain
budgets applied to each actual generated tree. -/

@[expose] public section
namespace EH26.Registers.Process
open Erdos838.Extraction Erdos838.Geometry EH26.Geo
variable {X : Type} {k d : Nat} {F : Band.Frame k d}

def Across (F : Band.Frame k d) (label : X → Point) (band : X → Nat) (x y : X) :=
  (label x).x < (label y).x ∧ band x = band y ∧ F.edge (label x) (label y) = band x

private theorem all_pairs {xs : List Point} {i : Nat}
    (pairs : xs.Pairwise (fun x y => x.x < y.x ∧ F.edge x y = i)) :
    Ordered xs ∧ Band.InBand F.edge i xs := by
  refine ⟨pairs.imp (fun h => h.1),?_⟩
  intro x hx y hy e
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    obtain ⟨h,t⟩ := List.pairwise_cons.mp pairs
    rcases List.mem_cons.mp hx with rfl|a <;> rcases List.mem_cons.mp hy with rfl|b
    · exact False.elim (Rat.lt_irrefl e)
    · exact (h _ b).2
    · have := (h _ a).1; grind
    · exact ih t a b

theorem bounded {P : Process X} {T : Law X} (label : X → Point) (band : X → Nat)
    (valid : ∀ x, Occurs P.path x → label x ∈ F.pts ∧ band x < F.q)
    (edge : P.AtSplits (Separates (Across F label band))) (ht : Occurs P.trees T) :
    T.atoms.length ≤ EH25.Opt.cap k := by
  have ne : T.atoms ≠ [] := by
    intro h
    have v := T.normal
    rw [h,sumOn] at v
    contradiction
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ ne
  have p : Occurs T z.1 := ⟨_,hz⟩
  have h := edge.imp (R:=Separates (fun x y => band x = band y))
    (fun _ _ e x hx y hy => (e x hx y hy).2.1)
  let xs := T.atoms.map (fun t => label t.1)
  have pairs : xs.Pairwise (fun x y => x.x < y.x ∧ F.edge x y = band z.1) := by
    apply List.pairwise_map.mpr
    apply (show List.Pairwise _ _ from tagged edge ht).imp_of_mem
    intro x y hx _ e
    exact ⟨e.1,e.2.2.trans (common band h ht ⟨_,hx⟩ p)⟩
  obtain ⟨o,s⟩ := all_pairs pairs
  have sub : xs ⊆ F.pts := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact (valid _ (leaves ht ⟨_,ha⟩)).1
  have b := F.bounded (ordered_sublist F.valid.order o sub) (valid _ (leaves ht p)).2 s
  simpa only [xs,List.length_map] using b

end EH26.Registers.Process
