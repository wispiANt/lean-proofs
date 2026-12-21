module

public import Std

@[expose] public section

/-! A fine ultrafilter over finite lists of requirements.
The fixed point argument uses the closure under successor and unions. -/
namespace EH26.Trajectory
open scoped Classical

namespace Tower
variable {X : Type}
abbrev Part (X : Type) := X → Prop
def Sub (a b : Part X) := ∀ i, a i → b i
variable {a b c : Part X}

theorem Sub.trans (h : Sub a b) (k : Sub b c) : Sub a c :=
  fun i m => k i (h i m)

def sup (S : Part (Part X)) : Part X := fun i => ∃ a, S a ∧ a i

inductive Built (f : Part X → Part X) : Part X → Prop where
  | next {a : Part X} : Built f a → Built f (f a)
  | union {S} : (∀ a, S a → Built f a) → Built f (sup S)

variable {f : Part X → Part X} (inc : ∀ a, Sub a (f a))

def ClosedBelow (f : Part X → Part X) (a : Part X) :=
  ∀ b, Built f b → Sub b a → ¬Sub a b → Sub (f b) a

include inc in
theorem cut (h : ClosedBelow f a) (k : Built f b) : Sub b a ∨ Sub (f a) b := by
  induction k with
  | @next b built ih =>
    rcases ih with s|s
    · by_cases t : Sub a b
      · have e : a = b := funext fun i => propext ⟨t i,s i⟩
        exact .inr (by rw [e]; exact fun _ m => m)
      exact .inl (h b built s t)
    exact .inr (s.trans (inc b))
  | @union S _ ih =>
    by_cases t : ∀ b, S b → Sub b a
    · exact .inl (fun i ⟨b,hb,m⟩ => t b hb i m)
    obtain ⟨b,hb⟩ := Classical.not_forall.mp t
    have p : S b := Classical.byContradiction (fun z => hb (fun m => False.elim (z m)))
    exact .inr (fun i m => ⟨b,p,((ih b p).resolve_left (fun h => hb (fun _ => h))) i m⟩)

include inc in
theorem regular (h : Built f a) : ClosedBelow f a := by
  induction h with
  | @next a _ ih =>
    intro b hb _ ne
    have t := (cut inc ih hb).resolve_right ne
    by_cases s : Sub a b
    · have e : a = b := funext fun i => propext ⟨s i,t i⟩
      rw [e]; exact fun _ m => m
    exact (ih b hb t s).trans (inc a)
  | @union S _ ih =>
    intro b hb _ ne
    have t : ¬∀ a, S a → Sub a b :=
      fun z => ne (fun i ⟨a,u,m⟩ => z a u i m)
    obtain ⟨a,ha⟩ := Classical.not_forall.mp t
    have p : S a := Classical.byContradiction (fun z => ha (fun m => False.elim (z m)))
    have s := (cut inc (ih a p) hb).resolve_right (fun q => ha (fun _ => (inc a).trans q))
    exact fun i m => ⟨a,p,ih a p b hb s (fun h => ha (fun _ => h)) i m⟩

include inc in
theorem compare (h : Built f a) (k : Built f b) : Sub b a ∨ Sub a b :=
  (cut inc (regular inc h) k).imp_right (fun s => (inc a).trans s)

theorem maximal (good : Part X → Prop)
    (limit : ∀ S, (∀ a, S a → good a) →
      (∀ a, S a → ∀ b, S b → Sub a b ∨ Sub b a) → good (sup S)) :
    ∃ a, good a ∧ ∀ b, good b → Sub a b → Sub b a := by
  let grows (a b : Part X) := good b ∧ Sub a b ∧ ¬ Sub b a
  let f (a : Part X) := if h : ∃ b, grows a b then h.choose else a
  have inc : ∀ a, Sub a (f a) := by
    intro a
    unfold f
    split
    · rename_i h; exact h.choose_spec.2.1
    exact fun _ m => m
  have keep (a : Part X) (ha : Built f a) : good a := by
    induction ha with
    | @next a _ ih =>
      unfold f
      split
      · rename_i h; exact h.choose_spec.1
      exact ih
    | @union S built ih =>
      exact limit S ih (fun a ha b hb => compare inc (built b hb) (built a ha))
  let u := sup (Built f)
  have h : Built f u := .union (fun _ b => b)
  have fixed : Sub (f u) u := fun _ m => ⟨_,.next h,m⟩
  refine ⟨u,keep _ h,fun b k s => ?_⟩
  apply Classical.byContradiction
  intro bad
  have z : ∃ c, grows u c := ⟨b,k,s,bad⟩
  have e : f u = z.choose := dite_eq_left z
  exact z.choose_spec.2.2 (e ▸ fixed)

end Tower

open Tower
structure Ultra (I : Type) where
  large : (I → Prop) → Prop
  all : ∀ {p}, (∀ i, p i) → large p
  mono : ∀ {p q}, large p → (∀ i, p i → q i) → large q
  both : ∀ {p q}, large p → large q → large (fun i => p i ∧ q i)
  neg : ∀ p, large (fun i => ¬p i) ↔ ¬large p

namespace Ultra
variable {I : Type}
def Good (u : Part (Part (List I))) :=
  ∀ (d : List I) (l : List (Part (List I))), (∀ p ∈ l, u p) →
    ∃ s : List I, d ⊆ s ∧ ∀ p ∈ l, p s

private theorem cover {X : Type} {S : Part (Part X)}
    (total : ∀ a, S a → ∀ b, S b → Sub a b ∨ Sub b a)
    (l : List X) (h : ∀ p ∈ l, sup S p) :
    l = [] ∨ ∃ a, S a ∧ ∀ p ∈ l, a p := by
  induction l with
  | nil => exact .inl rfl
  | cons x l ih =>
    obtain ⟨a,ha,t⟩ := h x (by simp)
    right
    rcases ih (fun p m => h p (by simp [m])) with rfl|⟨b,hb,u⟩
    · exact ⟨a,ha,by simpa⟩
    rcases total a ha b hb with s|s
    · exact ⟨b,hb,List.forall_mem_cons.mpr ⟨s x t,u⟩⟩
    exact ⟨a,ha,List.forall_mem_cons.mpr ⟨t,fun p m => s p (u p m)⟩⟩

private theorem maximal_good (I : Type) :
    ∃ u : Part (Part (List I)), Good u ∧ ∀ b, Good b → Sub u b → Sub b u := by
  apply maximal
  intro S k t d l h
  rcases cover t l h with rfl|⟨a,ha,p⟩
  · exact ⟨d,by simp⟩
  exact k a ha d l p

theorem fine (I : Type) : ∃ U : Ultra (List I), ∀ i : I, U.large (fun s => i ∈ s) := by
  obtain ⟨u,h,m⟩ := maximal_good I
  have insert (p : Part (List I)) (t : ∀ (d : List I) (l : List (Part (List I))), (∀ b ∈ l, u b) →
      ∃ s : List I, d ⊆ s ∧ (∀ b ∈ l, b s) ∧ p s) : u p := by
    apply m (fun b => u b ∨ b = p) _ (fun _ y => .inl y) p (.inr rfl)
    intro d l hl
    obtain ⟨s,k,z,v⟩ := t d (l.filter (fun b => decide (u b)))
      (by simp)
    refine ⟨s,k,fun b hb => ?_⟩
    rcases hl b hb with r|rfl
    · exact z b (by simp [r,hb])
    exact v
  have all {p : Part (List I)} (w : ∀ s, p s) : u p := by
    apply insert
    intro d l t
    obtain ⟨s,k,z⟩ := h d l t
    exact ⟨s,k,z,w s⟩
  have mono {p q : Part (List I)} (a : u p) (e : ∀ i, p i → q i) : u q := by
    apply insert
    intro d l t
    obtain ⟨s,k,z⟩ := h d (p::l) (List.forall_mem_cons.mpr ⟨a,t⟩)
    exact ⟨s,k,(List.forall_mem_cons.mp z).2,e s (z p (by simp))⟩
  have both {p q} (a : u p) (b : u q) : u (fun i => p i ∧ q i) := by
    apply insert
    intro d l t
    obtain ⟨s,k,z⟩ := h d (p::q::l) (by simp [a,b]; exact t)
    exact ⟨s,k,fun i v => z i (by simp [v]),z p (by simp),z q (by simp)⟩
  have neg (p : Part (List I)) : u (fun i => ¬p i) ↔ ¬u p := by
    constructor
    · intro a b
      obtain ⟨s,_,k⟩ := h [] [p,fun i => ¬p i] (by simp [a,b])
      exact k (fun i => ¬p i) (by simp) (k p (by simp))
    intro a
    apply insert
    intro d l t
    apply Classical.byContradiction
    intro bad
    apply a
    apply insert
    intro e r v
    obtain ⟨s,k,z⟩ := h (d ++ e) (l ++ r) (fun p j => (List.mem_append.mp j).elim (t p) (v p))
    refine ⟨s,fun _ w => k (List.mem_append_right _ w),fun _ w =>
      z _ (List.mem_append_right _ w),Classical.byContradiction (fun w => ?_)⟩
    exact bad ⟨s,fun _ m' => k (List.mem_append_left _ m'),
      fun _ b => z _ (List.mem_append_left _ b),w⟩
  refine ⟨⟨u,all,mono,both,neg⟩,fun i => ?_⟩
  apply insert
  intro d l t
  obtain ⟨s,k,z⟩ := h (i::d) l t
  exact ⟨s,fun _ w => k (List.mem_cons_of_mem _ w),z,k (by simp)⟩

end Ultra
end EH26.Trajectory
