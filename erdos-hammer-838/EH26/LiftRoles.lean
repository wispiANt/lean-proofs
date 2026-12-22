module

public import EH26.TranslateInterpreter
public import EH26.ValuedDecision

/-! Effective enumeration of sorted roles, including coincidences,
missing colors, empty lookups and arbitrary argument order. -/

@[expose] public section
namespace EH26.Valued.Indexed.Flat
open EH26.Trajectory (Increasing)
open EH26.Geo.Words.Game.Translate.Script
variable {L : Type} {n : Nat}

structure Pattern (L : Type) where
  r : Nat
  colors : List L
  order : List (Fin r)

def patterns (cs : Sweep.Enum L) (k : Nat) :=
  (List.range (k+1)).flatMap fun r =>
    (vectors cs.list r).flatMap fun w =>
      (vectors (List.finRange r) k).map fun f => Pattern.mk r w f

theorem mem_patterns (cs : Sweep.Enum L) (k : Nat) (p : Pattern L) :
    p ∈ patterns cs k ↔ p.r ≤ k ∧ p.colors.length = p.r ∧ p.order.length = k := by
  cases p with
  | mk r w f =>
    simp only [patterns,List.mem_flatMap,List.mem_map,List.mem_range,Nat.lt_succ_iff,
      vectors_iff _ cs.all,vectors_iff _ fin_mem]
    constructor
    · rintro ⟨s,le,y,l,g,m,h⟩
      cases h; exact ⟨le,l,m⟩
    rintro ⟨le,l,m⟩; exact ⟨r,le,w,l,f,m,rfl⟩

def Occurs (p : Pattern L) (c : Fin n → L) (xs : List (Fin n)) :=
  ∃ y : Nat → Fin n, Increasing (args p.r y) ∧
    (args p.r y).map c = p.colors ∧ p.order.map (fun i => y i.val) = xs

theorem insert (a : Fin n) (xs : List (Fin n)) (h : Increasing xs) :
    ∃ ys : List (Fin n), Increasing ys ∧ ys.length ≤ xs.length + 1 ∧ a ∈ ys ∧ xs ⊆ ys := by
  induction xs with
  | nil => exact ⟨[a],by simp [Increasing]⟩
  | cons x xs ih =>
    obtain ⟨k,t⟩ := List.pairwise_cons.mp h
    by_cases e : a = x
    · exact ⟨_,h,Nat.le_succ _,by simp [e],List.Subset.refl _⟩
    by_cases p : a < x
    · refine ⟨a::x::xs,List.pairwise_cons.mpr ⟨?_,h⟩,Nat.le_refl _,.head _,
        fun _ m => .tail _ m⟩
      intro z m
      rcases List.mem_cons.mp m with rfl|u
      · exact p
      exact Fin.lt_trans p (k _ u)
    -- Preserve the lower bound by inserting in the tail and discarding
    -- everything else the induction may have added.
    obtain ⟨ys,g,len,u,v⟩ := ih t
    let zs := ys.filter (x < ·)
    have sub : xs ⊆ zs := fun z m => List.mem_filter.mpr ⟨v m,decide_eq_true (k z m)⟩
    have q : a ∈ zs := List.mem_filter.mpr ⟨u,decide_eq_true (by omega)⟩
    refine ⟨x::zs,List.pairwise_cons.mpr ⟨?_,List.Pairwise.sublist (List.filter_sublist) g⟩,
      Nat.succ_le_succ (Nat.le_trans (List.length_filter_le _ _) len),.tail _ q,?_⟩
    · exact fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
    intro z m
    rcases List.mem_cons.mp m with rfl|m
    · exact .head _
    exact .tail _ (sub m)

theorem sorted (xs : List (Fin n)) :
    ∃ ys, Increasing ys ∧ ys.length ≤ xs.length ∧ xs ⊆ ys := by
  induction xs with
  | nil => exact ⟨[],by simp [Increasing]⟩
  | cons x xs ih =>
    obtain ⟨ys,k,l,e⟩ := ih
    obtain ⟨zs,h,m,b,f⟩ := insert x ys k
    refine ⟨zs,h,Nat.le_trans m (Nat.succ_le_succ l),?_⟩
    intro z p
    rcases List.mem_cons.mp p with rfl|p
    · exact b
    exact f (e p)

theorem locate (r : Nat) (y : Nat → Fin n) (xs : List (Fin n)) (sub : xs ⊆ args r y) :
    ∃ f : List (Fin r), f.map (fun j => y j.val) = xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨f,e⟩ := ih (fun _ m => sub (.tail _ m))
    obtain ⟨a,m,q⟩ := List.mem_map.mp (sub (.head _))
    exact ⟨⟨a,List.mem_range.mp m⟩::f,by simp [q,e]⟩

theorem covers (cs : Sweep.Enum L) (c : Fin n → L) (xs : List (Fin n)) (σ : Nat → Fin n) :
    ∃ p ∈ patterns cs xs.length, Occurs p c xs := by
  obtain ⟨ys,h,l,sub⟩ := sorted xs
  obtain ⟨y,e⟩ := realizes ys σ
  obtain ⟨f,a⟩ := locate ys.length y xs (by rw [e]; exact sub)
  have b := congrArg List.length a
  rw [List.length_map] at b
  refine ⟨⟨ys.length,ys.map c,f⟩,(mem_patterns ..).mpr ⟨l,List.length_map _,b⟩,y,?_⟩
  simp only [e,h,a,and_self]

end EH26.Valued.Indexed.Flat
