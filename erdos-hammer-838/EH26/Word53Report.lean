module

public import EH26.Word53Patterns

/-! Decode a selected report. An absent address denotes zero, including
when the sign of an observation suppresses its group coordinate. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Word53
open Std Lean.Grind Linear Natural Trajectory Cert50 Valued
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Valued.Indexed hiding Index Source
open scoped Classical
variable {F C : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

open EH26.Sweep.Scalar.Field (Sign Tree)
variable {G : Type} [IntModule G] {n : Nat}

abbrev Addr := Option Nat

def fetch (w : List G) : Addr → G
  | none => 0
  | some i => coordinate w i

def combine : List Addr → Row → Row
  | [], _ | _, [] => []
  | none::is, _::r => combine is r
  | some i::is, a::r => Linear.sum (times a (Valued.unit i)) (combine is r)

theorem combined (w : List G) (is : List Addr) (r : Row) :
    dot (combine is r) w = dot r (is.map (fetch w)) := by
  induction is generalizing r with
  | nil => cases r <;> rfl
  | cons i is ih =>
    cases r with
    | nil => cases i <;> rfl
    | cons a r =>
      cases i with
      | none => simp [combine,ih,fetch,dot,IntModule.zsmul_zero,AddCommMonoid.zero_add]
      | some i => rw [combine,dot_sum,dot_times,unit_dot,ih];rfl

def ranges : Nat → List Nat → List (List Addr)
  | _,[] => []
  | k,n::ns => ((List.range n).map (fun i => some (k+i))) :: ranges (k+n) ns

theorem ranges_ok (pre : List G) (xss : List (List G)) :
    (ranges pre.length (xss.map List.length)).map
      (List.map (fetch (pre ++ xss.flatten))) = xss := by
  induction xss generalizing pre with
  | nil => rfl
  | cons xs xss ih =>
    simp only [List.map_cons,ranges,List.flatten_cons,List.cons.injEq]
    constructor
    · apply List.ext_getElem
      · simp
      · intro i h j
        simp only [List.getElem_map,List.getElem_range,fetch,Valued.suffix]
        simp only [coordinate,
          List.getElem?_append_left j,List.getElem?_eq_getElem j,Option.getD_some]
    · simpa only [List.length_append,List.append_assoc] using ih (pre ++ xs)

def offsets : Nat → List Sign → List (Sign × Addr)
  | _,[] => []
  | k,s::ss => if s = .zero then (s,none) :: offsets k ss
    else (s,some k) :: offsets (k+1) ss

def deref (w : List G) (s : Sign × Addr) := (s.1,fetch w s.2)

theorem offsets_ok (pre post : List G) (ms : Marks G)
    (good : ∀ a ∈ ms, a.1 = .zero → a.2 = 0) :
    (offsets pre.length (ms.map Prod.fst)).map (deref (pre ++ Cert50.nonzero ms ++ post)) = ms := by
  induction ms generalizing pre with
  | nil => rfl
  | cons a ms ih =>
    have k (pr) := ih pr (fun b m => good b (.tail _ m))
    by_cases z : a.1 = .zero
    · have e : Cert50.nonzero (a::ms) = Cert50.nonzero ms := by simp [Cert50.nonzero,z]
      rw [e,List.map_cons,offsets,if_pos z,List.map_cons,k]
      exact congrArg (· :: ms) (Prod.ext rfl (good a (.head _) z).symm)
    · have e : Cert50.nonzero (a::ms) = a.2 :: Cert50.nonzero ms := by simp [Cert50.nonzero,z]
      rw [e,List.map_cons,offsets,if_neg z,List.map_cons,List.cons.injEq]
      constructor
      · refine Prod.ext rfl ?_
        change coordinate ((pre ++ a.2 :: Cert50.nonzero ms) ++ post) pre.length = a.2
        simp [coordinate,List.append_assoc]
      · simpa only [List.length_append,List.length_singleton,List.append_assoc,
          List.singleton_append] using k (pre ++ [a.2])

def countNZ (ss : List Sign) := (ss.filter (· != .zero)).length

omit [IntModule G] in
theorem count_ok (ms : Marks G) : countNZ (ms.map Prod.fst) = (Cert50.nonzero ms).length := by
  induction ms with
  | nil => rfl
  | cons a ms ih =>
    by_cases h : a.1 = .zero <;> simp [countNZ,Cert50.nonzero,h] at ih ⊢ <;> exact ih

local instance : DecidableEq Term := fun p q =>
  decidable_of_iff (Tree.same p q = true) (Tree.same_iff p q)

abbrev Label (n : Nat) := List (Fin n) × Term

def labels (T : Tests) (n : Nat) : List (Label n) :=
  (parts (List.finRange n)).flatMap fun js =>
    (T.filter (fun p => p.1 == js.length)).map fun p => (js,p.2)

def mark (xs : List Index) (v : Index → Tape F) (l : Label xs.length) :=
  let x := l.2.eval (ops F) (read ((l.1.map xs.get).map v))
  (sign x,Valued.value (Natural.value F) x)

variable (T : Tests) (c : Index → C) (v : Index → Tape F) (b : Entries (Group F))
  (xs : List Index)

theorem all_marks :
    (selected T c v b xs).tests = (labels T xs.length).map (mark xs v) := by
  have e : (List.finRange xs.length).map xs.get = xs := by
    apply List.ext_getElem <;> simp
  change (parts xs).flatMap (actual T v) = _
  conv => lhs; arg 2; rw [← e,parts_map]
  simp only [List.flatMap_map,labels,List.map_flatMap,List.map_map,Function.comp_def,
    actual,List.length_map,mark]

def address (T : Tests) (r : Report C) (l : Label n) :=
  ((offsets 0 r.signs)[@List.idxOf _ instBEqOfDecidableEq l (labels T n)]?).getD (.zero,none)

theorem address_ok (l : Label xs.length) (h : l ∈ labels T xs.length) :
    deref (selected T c v b xs).vector (address T (selected T c v b xs).report l) = mark xs v l := by
  let w := selected T c v b xs
  have k : ∀ a ∈ w.tests, a.1 = .zero → a.2 = 0 := by
    rw [show w.tests = _ from all_marks T c v b xs]
    intro a ha
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
    simp only [mark,Valued.sign_zero,Valued.value]
    intro z;rw [if_pos z]
  have q : (offsets 0 w.report.signs).map (deref w.vector) = (labels T xs.length).map (mark xs v) := by
    rw [← all_marks T c v b xs]
    simpa only [List.length_nil,List.nil_append,Slate.vector,List.append_assoc] using!
      offsets_ok [] (w.common ++ w.sites.flatMap Prod.snd) w.tests k
  have t := congrArg (fun u => u[@List.idxOf _ instBEqOfDecidableEq l (labels T xs.length)]?) q
  simp only [List.getElem?_map,lookup h,Option.map_some] at t
  unfold address
  change deref w.vector (((offsets 0 w.report.signs)[@List.idxOf _ instBEqOfDecidableEq l (labels T xs.length)]?).getD (.zero,none)) = _
  cases z : (offsets 0 w.report.signs)[@List.idxOf _ instBEqOfDecidableEq l (labels T xs.length)]? <;> rw [z] at t
  · contradiction
  · exact Option.some.inj t

end EH26.Frame.Word53
