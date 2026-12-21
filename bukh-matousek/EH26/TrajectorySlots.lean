module

public import EH26.TrajectoryFinite

@[expose] public section

/-! Realize simultaneously any finite set of increasing selections and
test fragments on a colored linear order. -/
noncomputable section
namespace EH26.Trajectory
open Std Lean.Grind.Preorder
open scoped Classical
variable {I A F : Type} [LE I] [LT I] [LawfulOrderLT I] [IsLinearOrder I]

def Increasing (xs : List I) := xs.Pairwise (· < ·)

theorem embed {xs ys : List I} (x : Increasing xs) (y : Increasing ys) (s : xs ⊆ ys) :
    xs.Sublist ys := by
  induction ys generalizing xs with
  | nil => simpa using s
  | cons b ys ih =>
    obtain ⟨first,sorted⟩ := List.pairwise_cons.mp y
    cases xs with
    | nil => exact List.nil_sublist _
    | cons a xs =>
      obtain ⟨t,u⟩ := List.pairwise_cons.mp x
      by_cases e : a = b
      · subst a
        apply List.Sublist.cons_cons
        apply ih u sorted
        intro z hz
        exact (List.mem_cons.mp (s (by simp [hz]))).resolve_left
          (ne_of_gt (t z hz))
      apply List.Sublist.cons
      apply ih x sorted
      intro z hz
      apply (List.mem_cons.mp (s hz)).resolve_left
      intro eq
      have h := first a ((List.mem_cons.mp (s (by simp))).resolve_left e)
      rcases List.mem_cons.mp hz with rfl|hz
      · exact e eq
      subst z
      exact Lean.Grind.Preorder.not_gt_of_lt h (t b hz)

theorem insert_sorted (a : I) (xs : List I) (h : Increasing xs) :
    ∃ ys : List I, Increasing ys ∧ ∀ z, z ∈ ys ↔ z = a ∨ z ∈ xs := by
  induction xs with
  | nil => exact ⟨[a],by simp [Increasing]⟩
  | cons x xs ih =>
    obtain ⟨k,t⟩ := List.pairwise_cons.mp h
    by_cases eq : a = x
    · exact ⟨_,h,by intro z; simp [eq]⟩
    by_cases e : a < x
    · refine ⟨a::x::xs,List.pairwise_cons.mpr ⟨?_,h⟩,fun _ => List.mem_cons⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact e
      exact Lean.Grind.Preorder.lt_trans e (k y hy)
    obtain ⟨ys,u,m⟩ := ih t
    refine ⟨x::ys,List.pairwise_cons.mpr ⟨?_,u⟩,fun z => ?_⟩
    · intro y hy
      rcases (m y).mp hy with rfl|hy
      · exact ((Lean.Grind.LinearOrder.trichotomy _ _).resolve_left e).resolve_left eq
      exact k y hy
    simp [m,or_left_comm]

theorem sorted (xs : List I) : ∃ ys : List I, Increasing ys ∧ xs ⊆ ys := by
  induction xs with
  | nil => exact ⟨[],by simp [Increasing]⟩
  | cons a xs ih =>
    obtain ⟨ys,t,u⟩ := ih
    obtain ⟨zs,k,m⟩ := insert_sorted a ys t
    exact ⟨_,k,fun z h => (m z).mpr ((List.mem_cons.mp h).imp_right fun p => u p)⟩

variable [Lean.Grind.Field F] [LT F]

omit [LT F] [IsLinearOrder I] in
theorem arrays (c : I → A) {ys : List I} (h : Increasing ys)
    (xs : List (LogEntry A F)) (m : xs.map Prod.fst = ys.map c) :
    ∃ v : I → Tape F, xs = ys.map (logged c v) := by
  induction ys generalizing xs with
  | nil => exact ⟨fun _ _ _ => 0,by simpa using m⟩
  | cons y ys ih =>
    obtain ⟨k,t⟩ := List.pairwise_cons.mp h
    obtain ⟨x,xs,rfl,e,w⟩ := List.map_eq_cons_iff.mp m
    obtain ⟨v,rfl⟩ := ih t xs w
    let z (p : I) := if p = y then x.2 else v p
    refine ⟨z,?_⟩
    rw [List.map_cons,List.cons.injEq]
    constructor
    · exact Prod.ext e (by simp [logged,z])
    apply List.map_congr_left
    intro p hp
    have ne : p ≠ y := ne_of_gt (k p hp)
    simp [logged,z,ne]

structure Task (I : Type) where
  positions : List I
  tests : Fragment

def Meets (c : I → A) (s : Schedule A) (T : EndTest A) (v : I → Tape F) (t : Task I) :=
  Increasing t.positions →
    Coherent t.tests s (t.positions.map (logged c v)) ∧
    Accept T (t.positions.map (logged c v)) ∧
    ∀ x ∈ t.positions, Typed s (v x)

omit [LE I] [LT I] [LawfulOrderLT I] [IsLinearOrder I] in
theorem aggregate (ts : List (Task I)) :
    ∃ D : Fragment, ∀ t ∈ ts, t.tests.arity ≤ D.arity ∧ t.tests.formulas ⊆ D.formulas := by
  induction ts with
  | nil => exact ⟨⟨0,[]⟩,by simp⟩
  | cons t ts ih =>
    obtain ⟨d,m⟩ := ih
    refine ⟨⟨max t.tests.arity d.arity,t.tests.formulas ++ d.formulas⟩,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨Nat.le_max_left ..,fun _ p => List.mem_append_left _ p⟩
    exact ⟨Nat.le_trans (m _ ha).1 (Nat.le_max_right ..),
      fun _ p => List.mem_append_right _ ((m _ ha).2 p)⟩

theorem Coherent.weaken {s : Schedule A} {D E : Fragment} {xs : List (LogEntry A F)}
    (h : Coherent D s xs) (a : E.arity ≤ D.arity) (m : E.formulas ⊆ D.formulas) :
    Coherent E s xs := by
  induction s with
  | start => trivial
  | play s l ih =>
    obtain ⟨p,k⟩ := h
    exact ⟨ih p,fun _ _ _ _ _ _ u v b d t q e =>
      k _ _ _ _ _ _ u v (Nat.le_trans b a) (Nat.le_trans d a) t q (m e)⟩

theorem simultaneous (c : I → A) {s : Schedule A} {T : EndTest A}
    (h : Unbounded s F T) (ts : List (Task I)) :
    ∃ v : I → Tape F, ∀ t ∈ ts, Meets c s T v t := by
  obtain ⟨D,m⟩ := aggregate ts
  obtain ⟨ys,y,k⟩ := sorted (ts.flatMap Task.positions)
  obtain ⟨xs,e,z,w,b⟩ := fragments h (ys.map c) D
  obtain ⟨v,rfl⟩ := arrays c y xs e
  refine ⟨v,fun t ht inc => ?_⟩
  have u : t.positions ⊆ ys :=
    fun _ i => k (List.mem_flatMap.mpr ⟨_,ht,i⟩)
  have sub := (embed inc y u).map (logged c v)
  exact ⟨(z.restrict sub).weaken (m t ht).1 (m t ht).2,
    fun ps r => w ps (r.trans sub),fun x hx => b _ (List.mem_map.mpr ⟨x,u hx,rfl⟩)⟩

end EH26.Trajectory
