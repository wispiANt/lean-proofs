module

public import BM.Uniform

@[expose] public section

/-! Integer cone indiscernibility in an ordered group ultrapower. -/
namespace BM.Scale
open Std Lean.Grind EH26 EH26.Frame.Linear EH26.Trajectory
open scoped Classical
variable {G J : Type} [IntModule G] [LT G] {d k : Nat} {ts : List Test}

structure Homogeneous (s : Sample G) (d k : Nat) (ts : List Test) : Prop where
  width : s.y.length = d
  repeated : ∀ i, (s.x i).length = k
  tests : ∀ is, s.Good ts is
  uniform : ∀ is js : List Index, Increasing is → Increasing js → is.length = js.length →
    cone (s.y ++ (is.map s.x).flatten) = cone (s.y ++ (js.map s.x).flatten)

omit [LT G] in
theorem columns (v : J → List G) (h : ∀ j, (v j).length = d) :
    ∃ xs : List (J → G), xs.length = d ∧ ∀ j, xs.map (fun f => f j) = v j := by
  let xs := (List.range d).map fun i j => (v j)[i]?.getD 0
  refine ⟨xs,by simp [xs],fun j => ?_⟩
  apply List.ext_getElem
  · simp [xs,h]
  intro i _ hi
  simp [xs,List.getElem?_eq_getElem hi]

omit [LT G] in
theorem packed_dot (U : Ultra J) (r : Row) (xs : List (J → G)) :
    dot r (xs.map (Extension.pack U)) =
      Extension.pack U (fun j => dot r (xs.map (fun f => f j))) := by
  induction r generalizing xs with
  | nil => rfl
  | cons a r ih =>
    cases xs with
    | nil => rfl
    | cons x xs => rw [List.map_cons,dot,ih]; rfl

omit [LT G] in
theorem packed_val (U : Ultra J) (t : Test) (ys : List (J → G)) (zs : List (List (J → G))) :
    t.val (ys.map (Extension.pack U)) (zs.map (List.map (Extension.pack U))) =
      Extension.pack U (fun j => t.val (ys.map (fun f => f j)) (zs.map (List.map (fun f => f j)))) := by
  have eq (rs : List Row) (as : List (List (J → G))) :
      (rs.zipWith dot (as.map (List.map (Extension.pack U)))).sum =
        Extension.pack U (fun j => (rs.zipWith dot (as.map (List.map (fun f => f j)))).sum) := by
    induction rs generalizing as with
    | nil => rfl
    | cons r rs ih =>
      cases as with
      | nil => rfl
      | cons a as =>
        rw [List.map_cons,List.zipWith_cons_cons,List.sum_cons,packed_dot,ih]
        rfl
  rw [Test.val,packed_dot,eq]
  rfl

theorem pack_sign (U : Ultra J) (v : J → G) (s : Sweep.Scalar.Field.Sign)
    (h : U.large fun i => sgn (v i) = s) : sgn (Extension.pack U v) = s := by
  have lt : Extension.pack U v < 0 ↔ U.large (fun j => v j < 0) := Iff.rfl
  have eq : Extension.pack U v = 0 ↔ U.large (fun j => v j = 0) := Extension.eq
  unfold sgn
  simp only [lt,eq]
  split
  · next a =>
      obtain ⟨i,hi,si⟩ := U.hits (U.both a h)
      simpa [sgn,hi] using si
  next a =>
    have b := U.both ((U.neg _).mpr a) h
    split
    · next c =>
        obtain ⟨i,ci,hi,si⟩ := U.hits (U.both c b)
        simpa only [sgn,ite_eq_right hi,ite_eq_left ci] using si
    next c =>
      obtain ⟨i,ci,hi,si⟩ := U.hits (U.both ((U.neg _).mpr c) b)
      simpa only [sgn,ite_eq_right hi,ite_eq_right ci] using si

theorem homogeneous (h : ∀ n, Feasible G d k ts n) (U : Ultra (List Request))
    (fine : ∀ q, U.large (fun qs => q ∈ qs)) :
    ∃ s : Sample (Extension U G), Homogeneous s d k ts := by
  obtain ⟨v,hv⟩ := Classical.axiomOfChoice (simultaneous_rows h)
  obtain ⟨ys,ly,hy⟩ := columns (fun j => (v j).y) (fun j => (hv j).1)
  obtain ⟨xs,hx⟩ := Classical.axiomOfChoice fun i =>
    columns (fun j => (v j).x i) (fun j => (hv j).2.1 i)
  let s : Sample (Extension U G) :=
    ⟨ys.map (Extension.pack U),fun i => (xs i).map (Extension.pack U)⟩
  have read (is : List Index) (j : List Request) :
      (is.map xs).map (List.map (fun f => f j)) = is.map (v j).x := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => (hx i).2 j
  have transfer (is : List Index) (r : Row) :
      s.answer is r ↔ U.large (fun j => (v j).answer is r) := by
    have a := packed_dot U r (ys ++ (is.map xs).flatten)
    simp only [List.map_append,List.map_flatten,read,hy] at a
    have b : (is.map xs).map (List.map (Extension.pack U)) = is.map s.x := List.map_map
    rw [b] at a
    unfold Sample.answer
    change dot r (ys.map (Extension.pack U) ++ (is.map s.x).flatten) < 0 ↔ _
    rw [a]
    rfl
  refine ⟨s,by simp [s,ly],fun i => by simp [s,(hx i).1],?_,?_⟩
  · intro is inc t mt len
    unfold Test.ok
    have a := packed_val U t ys (is.map xs)
    simp only [read,hy] at a
    rw [show is.map s.x = (is.map xs).map (List.map (Extension.pack U)) by rw [List.map_map]; rfl]
    rw [show s.y = ys.map (Extension.pack U) from rfl,a]
    exact pack_sign U _ _ (U.mono (fine ⟨is,[],[]⟩) fun j m =>
      ((hv j).2.2 _ m).1 inc t mt len)
  · intro is js a b l
    funext r
    apply propext
    exact (transfer is r).trans ((U.congr (U.mono (fine ⟨is,js,r⟩)
      fun j m => ((hv j).2.2 _ m).2 a b l)).trans (transfer js r).symm)

theorem dense_index : Frame.Dense Index := by
  intro x y lt
  obtain ⟨p,h⟩ := Index.cone x.path y.path lt
  exact ⟨⟨p ++ []⟩,h []⟩

end BM.Scale
