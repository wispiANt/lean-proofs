module

public import EH26.MarkerStrategy

/-! Common data suffice for a finite winning strategy. The input list
can arrive in arbitrary order, and code labels need not be distinct. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open EH25.Opt

def Common (k : Nat) (types : List Code) :=
  ∃ (D : Type) (C : Calendar) (S : System D) (d : D) (xs : List Copy),
    (xs.map Copy.code).Perm types ∧ xs.Pairwise (Compatible C) ∧
    ∀ x ∈ xs, x.Valid C S k ∧ x.Ready C S d

variable {k : Nat} {types : List Code} {C : Calendar}

theorem Compatible.symm {a b : Copy} (h : Compatible C a b) : Compatible C b a :=
  ⟨Ne.symm h.1,fun s y x => h.2 s x y⟩

private theorem sort {xs : List Copy} (h : xs.Pairwise (Compatible C)) :
    ∃ ys : List Copy, ys.Perm xs ∧ ys.Pairwise (Compatible C) ∧
      ys.Pairwise (fun x y => x.group < y.group) := by
  let le (a b : Copy) := decide (a.group ≤ b.group)
  have tr : ∀ x y z, le x y → le y z → le x z := by
    simp only [le,decide_eq_true_eq]
    intros; omega
  have tot : ∀ x y, (le x y || le y x) = true := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    intros; omega
  have p := List.mergeSort_perm xs le
  have c := h.perm p.symm Compatible.symm
  refine ⟨_,p,c,((List.pairwise_mergeSort tr tot xs).and c).imp ?_⟩
  intro a b hab
  exact Nat.lt_of_le_of_ne (of_decide_eq_true hab.1) hab.2.1

private def rowAt (xs : List Copy) (r : Nat) :=
  xs.getD r ⟨⟨0,fun _ => 0,fun _ _ _ => false⟩,fun _ _ => 0,0⟩

private theorem row_eq {xs : List Copy} {r : Nat} (h : r < xs.length) : rowAt xs r = xs[r] := by
  rw [rowAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  rfl

theorem Common.win (h : Common k types) :
    ∃ c : Nat, ∃ A : Nat → Code,
      ((List.range c).map A).Perm types ∧ Nonempty (Win k c A) := by
  obtain ⟨D,C,S,d,xs,p,compat,ready⟩ := h
  obtain ⟨ys,perm,pair,ord⟩ := sort compat
  have each (r : Nat) (hr : r < ys.length) : (rowAt ys r).Valid C S k ∧
      (rowAt ys r).Ready C S d := by
    rw [row_eq hr]
    exact ready _ (perm.subset (List.getElem_mem hr))
  have distinct (i j : Nat) (lt : i < j) (hj : j < ys.length) :
      Compatible C (rowAt ys i) (rowAt ys j) ∧ (rowAt ys i).group < (rowAt ys j).group := by
    have hi := Nat.lt_trans lt hj
    rw [row_eq hi,row_eq hj]
    exact List.pairwise_iff_getElem.mp (pair.and ord) i j hi hj lt
  let T : Table k C S :=
    { count := ys.length
      row := rowAt ys
      valid := fun r hr => (each r hr).1
      sorted := fun i j l hj => (distinct i j l hj).2
      unique := by
        intro i hi j hj s u v
        rcases Nat.lt_trichotomy i j with l|l|l
        · exact False.elim ((distinct i j l hj).1.2 s u v)
        · exact l
        · exact False.elim ((distinct j i l hi).1.2 s v u) }
  refine ⟨ys.length,T.labels,?_,T.win d (fun r hr => (each r hr).2)⟩
  have eq : (List.range ys.length).map (rowAt ys) = ys := by
    apply List.ext_getElem
    · simp
    · intro r _ hr
      rw [List.getElem_map,List.getElem_range,row_eq hr]
  change ((List.range ys.length).map (Copy.code ∘ rowAt ys)).Perm types
  rw [← List.map_map,eq]
  exact (perm.map _).trans p

end EH26.Geo.Words.Game.Marker
