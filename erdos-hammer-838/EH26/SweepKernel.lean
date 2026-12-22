module

public import EH26.SweepPairs

/-! Exact rational elimination. Columns hold every coefficient
of a signed combination on both sides. Lists of columns generate rational
subspaces and need not be independent. -/

@[expose] public section
namespace EH26.Sweep.Flags
variable {L I : Type}
abbrev Coef (I : Type) := I → Rat
abbrev Col (L I : Type) := L → Coef I

def plus (x y : Coef I) : Coef I := fun i => x i + y i
def times (r : Rat) (x : Coef I) : Coef I := fun i => r * x i
def add (x y : Col L I) : Col L I := fun l => plus (x l) (y l)
def mul (r : Rat) (x : Col L I) : Col L I := fun l => times r (x l)
def zero (L I : Type) : Col L I := fun _ _ => 0

inductive Span (gs : List (Col L I)) : Col L I → Prop
  | nil : Span gs (zero L I)
  | gen {x} (hx : x ∈ gs) : Span gs x
  | sum {x y} (hx : Span gs x) (hy : Span gs y) : Span gs (add x y)
  | scale (r : Rat) {x} (hx : Span gs x) : Span gs (mul r x)

variable (l : L) (i : I) (gs : List (Col L I))

def clearAt (p x : Col L I) := add x (mul (-(x l i / p l i)) p)

theorem clears (p x : Col L I) (h : p l i ≠ 0) : clearAt l i p x l i = 0 := by
  simp only [clearAt,add,plus,mul,times,Rat.neg_mul,Rat.div_mul_cancel h]
  grind

theorem fixes (p x : Col L I) (h : x l i = 0) : clearAt l i p x = x := by
  funext j k
  simp [clearAt,add,plus,mul,times,h,Rat.div_def]; grind

theorem clear_add (p x y : Col L I) :
    clearAt l i p (add x y) = add (clearAt l i p x) (clearAt l i p y) := by
  funext j k
  simp only [clearAt,add,plus,mul,times,Rat.div_def]
  grind

theorem clear_mul (p x : Col L I) (r : Rat) :
    clearAt l i p (mul r x) = mul r (clearAt l i p x) := by
  funext j k
  simp only [clearAt,add,plus,mul,times,Rat.div_def]
  grind

def cut :=
  match gs.find? (fun x => decide (x l i ≠ 0)) with
  | none => gs
  | some p => gs.map (clearAt l i p)

theorem generated {x : Col L I} (h : Span gs x) {q : Col L I → Prop}
    (hz : q (zero L I)) (hg : ∀ x ∈ gs, q x)
    (ha : ∀ x y, q x → q y → q (add x y)) (hm : ∀ r x, q x → q (mul r x)) : q x := by
  induction h with
  | nil => exact hz
  | gen h => exact hg _ h
  | sum _ _ x y => exact ha _ _ x y
  | scale r _ x => exact hm r _ x

theorem vanish {x : Col L I} (h : Span gs x) (e : ∀ y ∈ gs, y l i = 0) :
    x l i = 0 := by
  apply generated gs h (q := fun y => y l i = 0) rfl e
  · intro y z a b
    simp [add,plus,a,b]; grind
  · intro r y a
    simp [mul,times,a]

theorem cut_iff (x : Col L I) : Span (cut l i gs) x ↔ Span gs x ∧ x l i = 0 := by
  unfold cut
  cases h : gs.find? (fun y => decide (y l i ≠ 0)) with
  | none =>
    have e : ∀ y ∈ gs, y l i = 0 := by simpa using List.find?_eq_none.mp h
    exact ⟨fun a => ⟨a,vanish l i gs a e⟩,fun a => a.1⟩
  | some p =>
    have pivot := List.find?_some h
    have hp : p l i ≠ 0 := of_decide_eq_true pivot
    have mem : p ∈ gs := List.mem_of_find?_eq_some h
    constructor
    · intro a
      constructor
      · apply generated _ a (q := Span gs) .nil _ (fun _ _ => Span.sum) (fun r _ => Span.scale r)
        intro y hy
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
        exact .sum (.gen hz) (.scale _ (.gen mem))
      · apply vanish l i _ a
        intro y hy
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
        exact clears l i _ _ hp
    · rintro ⟨a,e⟩
      rw [← fixes l i p x e]
      apply generated gs a (q := fun y => Span (gs.map (clearAt l i p)) (clearAt l i p y))
      · rw [fixes _ _ _ _ rfl]
        exact .nil
      · exact fun _ hy => .gen (List.mem_map_of_mem hy)
      · intro _ _ b c
        rw [clear_add]
        exact .sum b c
      · intro r _ b
        rw [clear_mul]
        exact .scale r b

def kernel (cs : List I) (gs : List (Col L I)) :=
  cs.foldl (fun hs j => cut l j hs) gs

theorem kernel_iff (cs : List I) (x : Col L I) :
    Span (kernel l cs gs) x ↔ Span gs x ∧ ∀ j ∈ cs, x l j = 0 := by
  induction cs generalizing gs with
  | nil => simp [kernel]
  | cons j cs ih =>
    change Span (kernel l cs (cut l j gs)) x ↔ _
    rw [ih,cut_iff,List.forall_mem_cons,and_assoc]

end EH26.Sweep.Flags
