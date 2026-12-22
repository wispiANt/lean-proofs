module

public import EH26.Earlier54

/-! All initial and predecessor choices and all earlier protection
tuples are realized in increasing physical selections. The predecessor
may occur again in the tuple. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Rank54
open Std Trajectory Place49 Cert50 Natural Valued
open Valued.Indexed hiding Index Source

def previous (back : Bool) (xs : List Index) (pred : Bool) (z : Nat → Fin xs.length) :=
  if pred then some (atRank back xs (z 0)) else none

def protect (back : Bool) (xs : List Index) (n : Nat) (z : Nat → Fin xs.length) :=
  (List.range n).map (fun j => atRank back xs (z (j+1)))

theorem legal_iff (back pred : Bool) {xs : List Index} (inc : Increasing xs) (n : Nat)
    (i : Fin xs.length) (z : Nat → Fin xs.length) :
    legal back pred n i z ↔ Incoming (atRank back xs i) (previous back xs pred z) ∧
      ∀ h ∈ protect back xs n z, h < atRank back xs i := by
  cases pred <;> simp [legal,earlier back inc,previous,Incoming,protect]

theorem represent (back : Bool) (i : Index) (k : Option Index) (hs : List Index) :
    ∃ xs : List Index, Increasing xs ∧ ∃ (r : Fin xs.length) (pred : Bool) (z : Nat → Fin xs.length),
      atRank back xs r = i ∧ previous back xs pred z = k ∧ protect back xs hs.length z = hs := by
  let j := k.getD i
  let items := i::j::hs
  obtain ⟨xs,inc,h⟩ := Trajectory.sorted (items.map (direction back))
  have get (u : {x // x ∈ items}) : ∃ a : Fin xs.length, atRank back xs a = u.val := by
    obtain ⟨a,ha⟩ := List.get_of_mem (h (List.mem_map.mpr ⟨_,u.property,rfl⟩))
    exact ⟨a,by rw [atRank,ha,Profile50.involution]⟩
  obtain ⟨idx,eq⟩ := Classical.axiomOfChoice get
  let r := idx ⟨i,.head _⟩
  let prev := idx ⟨j,.tail _ (.head _)⟩
  let ranks := hs.attach.map (fun u => idx ⟨u.val,.tail _ (.tail _ u.property)⟩)
  obtain ⟨f,hf⟩ := Indexed.realizes ranks (fun _ => r)
  let z : Nat → Fin xs.length := fun m => match m with | 0 => prev | a+1 => f a
  refine ⟨xs,inc,r,k.isSome,z,eq _,?_,?_⟩
  · have e : atRank back xs (z 0) = j := eq _
    rw [previous,e]
    cases k <;> rfl
  · have len : ranks.length = hs.length := by simp [ranks]
    rw [len] at hf
    change (List.range hs.length).map (atRank back xs ∘ f) = _
    rw [← List.map_map,show (List.range hs.length).map f = ranks from hf]
    simp [ranks,Function.comp_def,eq]

variable {F A C Z Y : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  (D : Scheme F A C (Group F) Z Y) (back : Bool) (v : Index → Tape F)
  (a : Entries (Group F)) (p : Bool → Nat → Program C)

def programs :=
  moves back (bound D.dim D.colors) p

/-- Only the body for one legal set of free ranks needs a translation. -/
def Local :=
  ∀ (xs : List Index), Increasing xs → ∀ (i : Fin xs.length) pred n, n ≤ bound D.dim D.colors →
    ∀ z, legal back pred n i z →
      ((p pred n).holds (Natural.value F) (world (Word53.data xs v a))
        (guards ((D.color ∘ direction back) ∘ xs.get)) (stack (n+1) z (fun _ => i)) ↔
      ∀ y, D.cell (previous back xs pred z) y → D.readQ y = D.q →
        D.Move (Natural.value F) (atRank back xs i) y (protect back xs n z))

theorem bounded_iff (law : Laws (Natural.value F)) (h : Local D back v a p)
    (T : Tests) (sub : Word53.lower (programs D back p) ⊆ T) :
    Checked T (D.color ∘ direction back) v a (word T (programs D back p)) ↔
      D.Bounded (Natural.value F) := by
  have reduce (xs : List Index) := word_iff T (D.color ∘ direction back) v a xs law (programs D back p) sub
  simp only [Checked,reduce]
  simp only [holds,programs,moves_iff]
  constructor
  · intro check i k earlier y cell q hs ok len
    obtain ⟨xs,inc,r,pred,z,e,f,g⟩ := represent back i k hs
    have l := (legal_iff back pred inc hs.length r z).mpr (by rw [e,f,g]; exact ⟨earlier,ok⟩)
    have m := (h xs inc r pred _ len z l).mp (check xs inc r pred _ len z l)
    rw [e,f,g] at m
    exact m y cell q
  · intro b xs inc r pred n len z l
    apply (h xs inc r pred n len z l).mpr
    obtain ⟨e,k⟩ := (legal_iff back pred inc n r z).mp l
    exact fun y cell q => b _ _ e y cell q _ k (by simpa [protect] using len)

end EH26.Frame.Rank54
