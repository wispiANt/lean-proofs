module

public import BM.CompileRows
public import BM.ScaleRealize
public import BM.Finite

@[expose] public section

/-! Flatten a finite witness and all of its tested subwords, then use
ordered group projection once for the entire collection. -/
namespace BM.Compile
open Std Lean.Grind EH26.Frame.Linear BM.Scale
variable {M G : Type} [IntModule M] [IntModule G]

abbrev Key := Nat × Nat
def slots (i n : Nat) := (List.range n).map fun j => (i,j)

def combine (ks : List Key) : List (List Key) → List Row → Row
  | [], _ => []
  | _, [] => []
  | x::xs, r::rs => sum (row ks x r) (combine ks xs rs)

private theorem combine_eq (ks : List Key) (xs : List (List Key)) (rs : List Row)
    (z : List M) : dot (combine ks xs rs) z =
    (rs.zipWith dot (xs.map (fun x => x.map (get ks z)))).sum := by
  induction xs generalizing rs with
  | nil => cases rs <;> rfl
  | cons x xs ih =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      rw [combine,dot_sum,dot_row,ih,List.map_cons,List.zipWith_cons_cons,List.sum_cons]

def flatten (ks ys : List Key) (xs : List (List Key)) (p : Test) :=
  sum (row ks ys p.common) (combine ks xs p.each)

private theorem flatten_eq (ks ys : List Key) (xs : List (List Key)) (p : Test) (z : List M) :
    dot (flatten ks ys xs p) z =
      p.val (ys.map (get ks z)) (xs.map (fun x => x.map (get ks z))) := by
  rw [flatten,dot_sum,dot_row,combine_eq]; rfl

private theorem slots_read (ys : List M) (i n : Nat) (len : ys.length = n)
    (f : Key → M) (h : ∀ j, f (i,j) = EH26.Valued.coordinate ys j) :
    (slots i n).map f = ys := by
  rw [slots,List.map_map]
  exact (List.map_congr_left (fun j _ => h j)).trans (read_range ys n len)

variable [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]

theorem transfer {k : Nat} {ts : List Test} (R : Scale.Comparison M)
    (d : Divisible G) (nz : Nonzero G) (e : Divisible M) (y : List M) (xs : List (List M))
    (width : ∀ x ∈ xs, x.length = k)
    (h : ∀ p ∈ ts, ∀ zs, zs.Sublist xs → zs.length = p.each.length → R.sign (p.val y zs) = p.sign) :
    Feasible G y.length k ts xs.length := by
  let ys := slots 0 y.length
  let ws := (List.range xs.length).map fun i => slots (i+1) k
  let ks := ys ++ ws.flatten
  let f := fun z : Key => match z.1 with
    | 0 => EH26.Valued.coordinate y z.2
    | i+1 => EH26.Valued.coordinate (xs[i]?.getD []) z.2
  let src := ks.map f
  have first : ys.map (get ks src) = y := by
    rw [List.map_congr_left (g:=f) (fun a ha =>
      get_map ks f a (List.mem_append_left _ ha))]
    exact slots_read y _ _ rfl f (fun _ => rfl)
  have rest : ws.map (fun x => x.map (get ks src)) = xs := by
    apply List.ext_getElem
    · simp [ws]
    intro i _ hi
    simp only [List.getElem_map,ws,List.getElem_range]
    rw [List.map_congr_left (g:=f) (fun a ha => get_map ks f a (List.mem_append_right _
      (List.mem_flatten.mpr ⟨slots (i+1) k,List.mem_map.mpr
        ⟨i,List.mem_range.mpr hi,rfl⟩,ha⟩)))]
    refine slots_read _ _ _ (width _ (List.getElem_mem hi)) f ?_
    intro j
    simp [f,hi]
  let rs := ts.flatMap fun p => (tuples ws).map fun zs => flatten ks ys zs p
  obtain ⟨z,_,same⟩ := R.signs d nz e src rs
  refine ⟨ys.map (get ks z),ws.map (fun x => x.map (get ks z)),
    by simp [ys,slots],by simp [ws],?_,?_⟩
  · intro x hx
    obtain ⟨w,m,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    simp [slots]
  intro p hp zs sub len
  obtain ⟨ws',u,rfl⟩ := List.sublist_map_iff.mp sub
  have q := same _ (List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr
    ⟨ws',(mem_tuples _ _).mpr u,rfl⟩⟩)
  rw [flatten_eq,flatten_eq,first] at q
  exact q.trans (h p hp _ (rest ▸ u.map _) (by simpa using len))

end BM.Compile
