module

public import BM.FramePair

@[expose] public section

/-! Graphs on a fixed open cut between two lists of exterior rows. -/
namespace BM.Pivot
open EH26 EH26.Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Std Deterministic Lean.Grind
variable {a : Input} {U : Ultra Trials} {v : Index → Tape (U.Power R)}
    {ws : List (Lift.Word a.dim)} {l r : List Index} {X : Type} {xs : X → List Index}

def InGap (l r : List Index) (t : Index) :=
  (∀ i ∈ l, i < t) ∧ (∀ j ∈ r, t < j)

theorem placed (inc : Increasing (l ++ r)) {ys : List Index} (ord : Increasing ys)
    (inside : ∀ i ∈ ys, InGap l r i) : Increasing (l ++ ys ++ r) := by
  simp only [Increasing,List.pairwise_append] at inc ⊢
  refine ⟨⟨inc.1,ord,fun i h j k => (inside j k).1 i h⟩,inc.2.1,?_⟩
  intro i m j k
  rcases List.mem_append.mp m with h|h
  · exact inc.2.2 i h j k
  exact (inside i h).2 j k

noncomputable def tab (v : Index → Tape (U.Power R)) (l r : List Index) (xs : X → List Index) :=
  fun x => Trajectory.read ((l ++ xs x ++ r).map v)

theorem tab_uniform (h : Model a U v) (inc : Increasing (l ++ r))
    (ord : ∀ x, Increasing (xs x)) (inside : ∀ x i, i ∈ xs x → InGap l r i)
    {k : Nat} (len : ∀ x, (xs x).length = k) : Uniform (tab v l r xs) :=
  fun x y => h.same (placed inc (ord x) (inside x)) (placed inc (ord y) (inside y))
    (by simp [len])

def Named {I F : Type} [Lean.Grind.Field F] (fs : List (Row I F)) (is : List I)
    (f : Row I F) : Prop := Built fs is f ∨ ∃ p, Built fs is p ∧ f = fun i => 0 - p i

theorem Named.span {I F : Type} [Lean.Grind.Field F] {fs : List (Row I F)} {is : List I}
    {f : Row I F} (b : Named fs is f) : Span fs f := by
  rcases b with h|⟨p,h,rfl⟩
  · exact h.span
  exact Span.zero.sub h.span

theorem exterior {k : Nat} (len : ∀ x, (xs x).length = k)
    (i : Index) (m : i ∈ l ++ r) (g : Row Index (U.Power R)) (mg : g ∈ rows v ws) :
    Graph (tab v l r xs) (fun _ => g i) := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp mg
  rcases List.mem_append.mp m with h|h
  · obtain ⟨n,b,rfl⟩ := List.getElem_of_mem h
    apply Graph.column v _ (fun _ => l[n]) n
    intro x; simp [b,len,Nat.lt_add_right _ b]
  · obtain ⟨n,b,rfl⟩ := List.getElem_of_mem h
    apply Graph.column v _ (fun _ => r[n]) (l.length+k+n)
    intro x
    rw [List.getElem?_append_right (by simp [len])]
    simp [len,b]

theorem Named.graph {k : Nat} (len : ∀ x, (xs x).length = k)
    {f : Row Index (U.Power R)} (b : Named (rows v ws) (l ++ r) f)
    (q : X → Index) (n : Nat) (hq : ∀ x, (xs x)[n]? = some (q x)) :
    Graph (tab v l r xs) (fun x => f (q x)) := by
  have t (g : Row Index (U.Power R)) (mg : g ∈ rows v ws) :
      Graph (tab v l r xs) (fun x => g (q x)) := by
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp mg
    apply Graph.column v _ q (l.length+n)
    intro x
    have lt := (List.getElem?_eq_some_iff.mp (hq x)).choose
    rw [List.getElem?_append_left (by simp [lt]),List.getElem?_append_right (by omega)]
    simpa using hq x
  rcases b with h|⟨p,h,rfl⟩
  · exact h.graph q t (exterior len)
  exact (Graph.zero _).sub (h.graph q t (exterior len))

theorem positive_same {F : Type} [Lean.Grind.Field F] [LT F]
    {e : X → Env F} {f : X → F} (h : Graph e f) (k : Uniform e) (x y : X) :
    0 < f x ↔ 0 < f y := by
  have q := h.preserve k x y (.less (.int 0) (.var 0 0 0))
  simpa only [Sentence.holds,Term.eval,adj_eval,ops,Lean.Grind.Ring.intCast_zero] using q

theorem oriented (h : Model a U v) (inc : Increasing (l ++ r)) {i : Index}
    (hi : InGap l r i) {n : Nat} (rk : Rank (rows v ws) n) (len : (l ++ r).length+1 = n) :
    ∃ f, Named (rows v ws) (l ++ r) f ∧ (∀ j ∈ l ++ r, f j = 0) ∧
      ∀ j, InGap l r j → 0 < f j := by
  have nd : (i :: (l ++ r)).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,inc.imp (fun h => Preorder.ne_of_lt h)⟩
    intro m
    rcases List.mem_append.mp m with u|u
    · exact Preorder.ne_of_lt (hi.1 _ u) rfl
    exact Preorder.ne_of_lt (hi.2 _ u) rfl
  obtain ⟨p,b,z,nz⟩ := (rk.free _ nd len).witness
  have ex : ∃ f, Named (rows v ws) (l ++ r) f ∧ (∀ j ∈ l ++ r, f j = 0) ∧ 0 < f i := by
    by_cases pos : 0 < p i
    · exact ⟨p,.inl b,z,pos⟩
    exact ⟨_,.inr ⟨p,b,rfl⟩,fun j m => by have := z j m; grind,by grind⟩
  obtain ⟨f,nf,zf,pos⟩ := ex
  refine ⟨f,nf,zf,fun j ij => ?_⟩
  let q : {i // InGap l r i} → Index := Subtype.val
  let xs := fun x => [q x]
  have len : ∀ x, (xs x).length = 1 := fun _ => rfl
  have u := tab_uniform h inc (by simp [xs,Increasing])
    (by simp [xs,q]) len
  exact (positive_same (nf.graph len q 0 (fun _ => rfl)) u ⟨i,hi⟩ ⟨j,ij⟩).mp pos
end BM.Pivot
