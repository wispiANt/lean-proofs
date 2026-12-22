module

public import EH26.Det48Exterior
public import EH26.Det48Inverse
public import EH26.Gap45Ramsey

/-! The determinant frame and simultaneous exterior samples for
all colors. The common window is fixed before the dimensions are chosen. -/

@[expose] public section
namespace EH26.Frame.Det48
open Lean.Grind Std Trajectory Gap45

variable {C : Type} (color : Index → C)

abbrev Color (b : C) := { i : Index // color i = b }
abbrev Inside (J : Window) (b : C) := { i : Index // J.In i ∧ color i = b }
def embed (J : Window) (b : C) (i : Inside color J b) : Color color b := ⟨i.val,i.property.2⟩

variable (paint : Index.painted color)
include paint

theorem choose_one (J : Window) (b : C) (d : Nat) :
    ∃ xs : List (Color color b), xs.length = d ∧ xs.Pairwise (· < ·) ∧
      ∀ x ∈ xs, J.In x.val := by
  induction d generalizing J with
  | zero => exact ⟨[],by simp⟩
  | succ d ih =>
    obtain ⟨x,l,r,h⟩ := paint.1 J.a J.b J.lt b
    obtain ⟨xs,len,inc,mem⟩ := ih ⟨x,J.b,r⟩
    refine ⟨⟨x,h⟩::xs,by simp [len],List.pairwise_cons.mpr ⟨fun y hy => (mem y hy).1,inc⟩,?_⟩
    exact List.forall_mem_cons.mpr ⟨⟨l,r⟩,fun y hy =>
      ⟨Preorder.lt_trans l (mem y hy).1,(mem y hy).2⟩⟩

theorem choose_all (colors : List C) (full : ∀ b, b ∈ colors) (dim : C → Nat) (J : Window) :
    ∃ ys : List Index, J.On ys ∧
      ∀ b, ∃ xs : List (Color color b), xs.length = dim b ∧ xs.Pairwise (· < ·) ∧
        ∀ x ∈ xs, x.val ∈ ys := by
  let xs (b : C) := (choose_one color paint J b (dim b)).choose
  let zs := colors.flatMap (fun b => (xs b).map Subtype.val)
  obtain ⟨ys,on,mem⟩ := Gap45.collect J zs
  refine ⟨ys,on,fun b => ?_⟩
  obtain ⟨len,inc,pos⟩ := (choose_one color paint J b (dim b)).choose_spec
  refine ⟨xs b,len,inc,fun x hx => mem x.val ?_ (pos _ hx)⟩
  exact List.mem_flatMap.mpr ⟨b,full b,List.mem_map.mpr ⟨x,hx,rfl⟩⟩

/-- One pair of increasing exterior lists contains all rank-dependent
left samples and all exchanged right samples. Color lists can repeat. -/
theorem exterior (colors : List C) (full : ∀ b, b ∈ colors) (dim : C → Nat) (J : Window) :
    ∃ l r : List Index, (∀ ys, J.On ys → Increasing (l ++ (ys ++ r))) ∧
      ∀ b, ∃ L R : List (Color color b), Exterior (embed color J b) (dim b) L R ∧
        (∀ x ∈ L, x.val ∈ l) ∧ ∀ x ∈ R, x.val ∈ r := by
  obtain ⟨a,_,lt,_,_,_⟩ := paint.2 J.a (color J.a)
  obtain ⟨_,b,_,gt,_,_⟩ := paint.2 J.b (color J.b)
  obtain ⟨l,lo,left⟩ := choose_all color paint colors full dim ⟨a,J.a,lt⟩
  obtain ⟨r,ro,right⟩ := choose_all color paint colors full (fun c => dim c-1) ⟨J.b,b,gt⟩
  have sep (x) (hx : x ∈ l) (y) (hy : y ∈ r) : x < y :=
    Preorder.lt_trans (lo.2 x hx).2 (Preorder.lt_trans J.lt (ro.2 y hy).1)
  refine ⟨l,r,?_,?_⟩
  · intro ys h
    refine List.pairwise_append.mpr ⟨lo.1,List.pairwise_append.mpr ⟨h.1,ro.1,?_⟩,?_⟩
    · exact fun x hx y hy => Preorder.lt_trans (h.2 x hx).2 (ro.2 y hy).1
    intro x hx y hy
    rcases List.mem_append.mp hy with z | z
    · exact Preorder.lt_trans (lo.2 x hx).2 (h.2 y z).1
    exact sep _ hx _ z
  intro c
  obtain ⟨L,len,inc,ml⟩ := left c
  obtain ⟨R,len',inc',mr⟩ := right c
  refine ⟨L,R,⟨len,len',inc,inc',fun x hx y hy => sep _ (ml x hx) _ (mr y hy),?_,?_⟩,ml,mr⟩
  · exact fun x hx i => show x.val < i.val from Preorder.lt_trans (lo.2 _ (ml _ hx)).2 i.property.1.1
  exact fun y hy i => show i.val < y.val from Preorder.lt_trans i.property.1.2 (ro.2 _ (mr _ hy)).1

end EH26.Frame.Det48
