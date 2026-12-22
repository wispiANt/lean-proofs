module

public import EH26.Truth66

@[expose] public section
namespace EH26.Frame.Truth66
open Std Lean.Grind Cert50 Word53 Valued.Indexed Valued.Indexed.Flat
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open Sweep.Scalar.Field (Tree Sign)
open Truth64 Describe60
variable {C G : Type} [IntModule G] [LT G] {n : Nat}
local instance : DecidableEq Term := fun p q =>
  decidable_of_iff (Tree.same p q = true) (Tree.same_iff p q)

theorem observe (w : Slate C G) (T : Tests) (f : Label n → Sign × G)
    (test : w.tests = (labels T n).map f)
    (z : ∀ p, (f p).1 = .zero → (f p).2 = 0)
    (p : Label n) (sub : p.1 ∈ parts (List.finRange n)) :
    deref w.vector (Word53.address T w.report p) =
      if (p.1.length,p.2) ∈ T then f p else (.zero,0) := by
  have good : ∀ a ∈ w.tests, a.1 = .zero → a.2 = 0 := by
    rw [test]
    exact List.forall_mem_map.mpr fun p _ => z p
  have q : (offsets 0 w.report.signs).map (deref w.vector) = (labels T n).map f := by
    rw [← test]
    simpa only [List.length_nil,List.nil_append,Slate.vector,List.append_assoc] using!
      offsets_ok [] (w.common ++ w.sites.flatMap Prod.snd) w.tests good
  have e : p ∈ labels T n ↔ (p.1.length,p.2) ∈ T := by
    constructor
    · intro m
      obtain ⟨js,_,hm⟩ := List.mem_flatMap.mp m
      obtain ⟨⟨k,t⟩,hk,rfl⟩ := List.mem_map.mp hm
      obtain ⟨h,he⟩ := List.mem_filter.mp hk
      change (k == js.length) = true at he
      simpa only [eq_of_beq he] using h
    · exact fun m => List.mem_flatMap.mpr ⟨_,sub,List.mem_map.mpr
        ⟨_,List.mem_filter.mpr ⟨m,beq_self_eq_true _⟩,rfl⟩⟩
  have eq := congrArg (fun u => u[@List.idxOf _ instBEqOfDecidableEq p (labels T n)]?) q
  simp only [List.getElem?_map] at eq
  unfold Word53.address
  split
  next h =>
    rw [Word53.lookup (e.mpr h),Option.map_some] at eq
    cases a : (offsets 0 w.report.signs)[@List.idxOf _ instBEqOfDecidableEq p (labels T n)]? <;> rw [a] at eq
    · contradiction
    · exact Option.some.inj eq
  next h =>
    have no : p ∉ labels T n := mt e.mp h
    letI : BEq (Label n) := instBEqOfDecidableEq
    have idx : @List.idxOf _ instBEqOfDecidableEq p (labels T n) = (labels T n).length := List.idxOf_eq_length no
    rw [idx,List.getElem?_eq_none (l:=labels T n) (Nat.le_refl _)] at eq
    rw [idx]
    cases a : (offsets 0 w.report.signs)[(labels T n).length]?
    · rfl
    · rw [a] at eq; contradiction

def atSite {D : Type} (common : List D) (site : C → List D) (zero : D) :
    Valued.Indexed.Key Unit → List C → Nat → D
  | .base _,cs => fun i => ((common ++ cs.flatMap site)[i]?).getD zero
  | .pair k u v,cs => Valued.Indexed.zip (atSite common site zero u (cs.take k))
      (atSite common site zero v (cs.drop k))

variable {k d : Nat} {J : Type} (l : Block k d) (x : Matrix R k d)
  (h : Independent x l) (js : List J)
variable (common : List (Column (J:=J) l)) (site : C → List (Column (J:=J) l)) (mark : List C → Term → Sign × Column (J:=J) l)
  (T : Tests)

def colors (b : Pattern C) (xs : List (Fin b.r)) := xs.filterMap fun i => b.colors[i.val]?

end EH26.Frame.Truth66
