module

public import BM.FrameGraph

@[expose] public section

namespace BM.Pivot
open EH26 EH26.Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Std Deterministic Lean.Grind
variable {a : Input} {U : Ultra Trials} {v : Index → Tape (U.Power R)}
    {ws : List (Lift.Word a.dim)} {l r : List Index} {X : Type} {xs : X → List Index}

theorem bracket_graph {k : Nat} (len : ∀ x, (xs x).length = k)
    {p q : Row Index (U.Power R)} (bp : Built (rows v ws) (l ++ r) p)
    (bq : Built (rows v ws) (l ++ r) q)
    (s t : X → Index) (i j : Nat) (hs : ∀ x, (xs x)[i]? = some (s x))
    (ht : ∀ x, (xs x)[j]? = some (t x)) :
    Graph (tab v l r xs) (fun x => bracket p q (s x) (t x)) :=
  (((Named.graph len (.inl bp) s i hs).mul (Named.graph len (.inl bq) t j ht))).sub
    ((Named.graph len (.inl bp) t j ht).mul (Named.graph len (.inl bq) s i hs))

theorem bracket_pos (h : Model a U v) (inc : Increasing (l ++ r))
    {p q : Row Index (U.Power R)} (bp : Built (rows v ws) (l ++ r) p)
    (bq : Built (rows v ws) (l ++ r) q)
    {s t : Index} (gs : InGap l r s) (gt : InGap l r t) (st : s < t)
    (pos : 0 < bracket p q s t)
    (i j : Index) (gi : InGap l r i) (gj : InGap l r j) (ij : i < j) :
    0 < bracket p q i j := by
  let x := At s i
  let y := At t j
  let xs := fun b => [x b,y b]
  have len : ∀ b, (xs b).length = 2 := fun _ => rfl
  have ord : ∀ b, Increasing (xs b) := by
    intro b; cases b <;> simp [xs,x,y,At,Increasing,ij,st]
  have ins : ∀ b i, i ∈ xs b → InGap l r i := by
    intro b; cases b <;> simp [xs,x,y,At,gi,gj,gs,gt]
  exact (positive_same (bracket_graph len bp bq x y 0 1 (fun _ => rfl) (fun _ => rfl))
    (tab_uniform h inc ord ins len) true false).mp pos

theorem bracket_bound (h : Model a U v) (inc : Increasing (l ++ r))
    {p q : Row Index (U.Power R)} (bp : Built (rows v ws) (l ++ r) p)
    (bq : Built (rows v ws) (l ++ r) q) (s t u w : Index)
    (ord : Increasing [s,t,u,w]) (ins : ∀ i ∈ [s,t,u,w], InGap l r i)
    (n : Nat) (b : bracket p q s u * bracket p q t w ≤ n • (bracket p q s t * bracket p q u w))
    (i j k m : Index) (ord' : Increasing [i,j,k,m]) (ins' : ∀ z ∈ [i,j,k,m], InGap l r z) :
    bracket p q i k * bracket p q j m ≤ n • (bracket p q i j * bracket p q k m) := by
  let xs := fun b => [At s i b,At t j b,At u k b,At w m b]
  have len : ∀ b, (xs b).length = 4 := fun _ => rfl
  have e := tab_uniform h inc (xs:=xs) (by intro b; cases b; exact ord'; exact ord)
    (by intro b; cases b; exact ins'; exact ins) len
  exact (e.factor
    ((bracket_graph len bp bq (At s i) (At u k) 0 2 (fun _ => rfl) (fun _ => rfl)).mul
     (bracket_graph len bp bq (At t j) (At w m) 1 3 (fun _ => rfl) (fun _ => rfl)))
    ((bracket_graph len bp bq (At s i) (At t j) 0 1 (fun _ => rfl) (fun _ => rfl)).mul
     (bracket_graph len bp bq (At u k) (At w m) 2 3 (fun _ => rfl) (fun _ => rfl)))
    true false n).mp b

abbrev Interval (s t : Index) := {i : Index // s < i ∧ i < t}
variable {s t : Index}

theorem dense_between : Frame.Dense (Interval s t) := by
  intro x y lt
  obtain ⟨p,h⟩ := Index.cone x.val.path y.val.path lt
  let z : Index := ⟨p ++ []⟩
  have a : x.val < z := (h []).1
  have b : z < y.val := (h []).2
  exact ⟨⟨z,Preorder.lt_trans x.property.1 a,Preorder.lt_trans b y.property.2⟩,a,b⟩

theorem four {i j k m : Index} (a : i < j) (b : j < k) (c : k < m) :
    Increasing [i,j,k,m] := by
  have d := Preorder.lt_trans a b
  simp [Increasing,a,b,c,d,Preorder.lt_trans d c,Preorder.lt_trans b c]

theorem bracket_grows (h : Model a U v) (inc : Increasing (l ++ r))
    {p q : Row Index (U.Power R)} (bp : Built (rows v ws) (l ++ r) p)
    (bq : Built (rows v ws) (l ++ r) q)
    (gs : InGap l r s) (gt : InGap l r t) (pos : 0 < bracket p q s t)
    {i j : Index} (si : s < i) (ij : i < j) (jt : j < t) :
    Frame.Tiny (bracket p q s i * bracket p q j t) (bracket p q s j * bracket p q i t) := by
  let f : Interval s t → Index := Subtype.val
  have inside (x : Interval s t) : InGap l r (f x) :=
    ⟨fun z m => Preorder.lt_trans (gs.1 z m) x.property.1,
     fun z m => Preorder.lt_trans x.property.2 (gt.2 z m)⟩
  have positive := bracket_pos h inc bp bq gs gt (Preorder.lt_trans si (Preorder.lt_trans ij jt)) pos
  have chart : Frame.Chart (bracket p q) f s t :=
    ⟨Frame.det2 p q,pos,fun x => positive _ _ (inside x) gt x.property.2,
      fun x y xy => positive _ _ (inside x) (inside y) xy⟩
  let x : Interval s t := ⟨i,si,Preorder.lt_trans ij jt⟩
  let y : Interval s t := ⟨j,Preorder.lt_trans si ij,jt⟩
  apply chart.grows dense_between (x:=x) (y:=y) ij
  intro n z a b c e ab bc ce
  apply bracket_bound h inc bp bq s i j t (four si ij jt) _ n z
    (f a) (f b) (f c) (f e) (four ab bc ce)
  · simp only [List.forall_mem_cons]
    exact ⟨inside a,inside b,inside c,inside e,by simp⟩
  · simp only [List.forall_mem_cons]
    exact ⟨gs,inside x,inside y,gt,by simp⟩

end BM.Pivot
