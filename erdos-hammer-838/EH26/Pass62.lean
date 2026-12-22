module

public import EH26.Round61

/-! Reuse the same physical positions through arbitrary changes of traversal
direction. Template checks on a word do not depend on the current tape. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Pass62
open Std Lean.Grind Trajectory Linear Cert50 Syntax60 Rank54
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni

def site (i : Nat) : Index := ⟨List.replicate i true⟩
def ix (x : Index) := x.path.length
@[simp] theorem index (i : Nat) : ix (site i) = i := by simp [ix,site]
def sites (n : Nat) := (List.range n).map site
@[simp] theorem count (n : Nat) : (sites n).length = n := by simp [sites]
@[simp] theorem positions (n : Nat) : (sites n).map ix = List.range n := by
  simp [sites,List.map_map,Function.comp_def]

theorem unique {n : Nat} {x : Index} (hx : x ∈ sites n) : site (ix x) = x := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  simp

def pos (back : Bool) (n i : Nat) := if back then n-1-i else i

theorem inv (b : Bool) {i n : Nat} (h : i < n) : pos b n (pos b n i) = i := by
  cases b <;> simp [pos] <;> omega

variable {A B I M : Type} (C : Cert A B) (U : Ultra I)
structure WordData (B M : Type) where
  entries : (Nat → B) → Entries M
  marks : (Nat → B) → Marks M

variable {n : Nat} (hn : 0 < n) (a : Nat → A) (d : WordData B M)

def input (hn : 0 < n) (a : Nat → A) (d : WordData B M)
    (t : Index → Tape (Scalar U)) : Input C U M where
  xs := sites n
  nd := Geo.map_nd (fun i j e => by simpa using congrArg ix e) List.nodup_range
  pos := by simpa using hn
  loc i := site (pos C.l.back n i)
  rank x := pos C.l.back n (ix x)
  inv i h := by rw [index,inv C.l.back (by simpa using h)]
  rankPos := pos C.l.back n
  order i hi j hj := by
    rw [count] at hi
    cases C.l.back <;> simp [before,pos] <;> omega
  get i h := by
    rw [count] at h
    refine ⟨by rw [count]; cases C.l.back <;> simp [pos] <;> omega,?_⟩
    simp [sites]
  old := a ∘ pos C.l.back n
  tape := t
  entries := d.entries
  marks := d.marks
  goal _ := True

def seed (n : Nat) (a : Nat → A) := C.l.extend ∘ a ∘ pos C.l.back n


variable [DecidableEq B] [IntModule M] [LT M] [LE M] [LawfulOrderLT M] [IsLinearOrder M]
    [OrderedAdd M] (div : Divisible M)
local notation "dry" => input C U hn a d (fun _ _ _ => 0)
local notation "gm" => game C U (fun _ => 0) M (dry)

def Checked := Family C U M (dry) ∧ Direct59.Pairs (gm)

def output (f : Nat → B) := (C.recipe.back div
  (Value55.template (f ∘ pos C.l.back n ∘ ix) (sites n) (d.entries f) (d.marks f))).tests

def Replies (f : Nat → B) := ∀ i, i < n → C.l.prior (f i) = a (pos C.l.back n i)

def After : Goal B (Scalar U) := fun r t =>
  ∃ f, Replies C (n:=n) a f ∧ Boundary60.State U (.play C.s C.l) C.priorTests
    (sites n) ix (f ∘ pos C.l.back n ∘ ix) (output C (n:=n) d div f) r t

def Local (width : Nat) (extra : Word53.Source B) (prog : Rank54.Program B) :=
  ∀ t base, let p := input C U hn a d t
    (∀ i : Fin p.xs.length, Start61.Common C U (read [p.tape (p.xs.get i)]) base) →
    Start61.Response C U M p base width extra prog ∧ Finish61.Fill C U M p base

variable {cap : I → Nat} (tall : Tall U cap)

include tall in
theorem advance
    {width : Nat} {extra : Word53.Source B} {prog : Rank54.Program B}
    (shape : Start61.Shape C width extra prog) (checks : Checked C U hn a d)
    (localSteps : Local C U hn a d width extra prog)
    (r : Nat → A) (v : Nat → Tape (Scalar U)) (t : Index → Tape (Scalar U))
    (old : ∀ x ∈ sites n, r (ix x) = a (ix x))
    (typed : ∀ x ∈ sites n, Typed C.s (v (ix x)))
    (tape : ∀ x ∈ sites n, Trajectory.tail (t x) = v (ix x))
    (matchSeed : Boundary60.Agree
      ((parts (sites n)).flatMap (Value55.actual (valuation U) C.tests t))
      (d.marks (seed C n a))) :
    C.l.predecessor (List.range n) (After C U (n:=n) a d div) r v := by
  let p := input C U hn a d t
  have inj : ∀ x ∈ sites n, ∀ y ∈ sites n, ix x = ix y → x = y :=
    fun x hx y hy e => (unique hx).symm.trans ((congrArg site e).trans (unique hy))
  have records (i : Nat) (hi : i < p.xs.length) : p.old i = r (ix (p.loc i)) := by
    obtain ⟨k,h⟩ := p.get i hi
    have mem : p.loc i ∈ sites n := h ▸ List.get_mem p.xs ⟨p.rankPos i,k⟩
    rw [old _ mem]
    exact congrArg a (index _).symm
  have fam : Family C U M p := by
    obtain ⟨names,lengths,w,stable,check,sub⟩ := checks.1
    exact ⟨names,lengths,w,stable,check,sub⟩
  have pair : Direct59.Pairs (game C U (fun _ => 0) M p) := checks.2
  have allowed : Allowed C U M p (seed C n a) := fun i _ => C.l.legal _
  have pass := Round61.sweep C U p tall div fam pair _ allowed matchSeed.1 matchSeed.2
    shape (localSteps t) ix r v inj records tape typed
  rw [← positions n]
  obtain ⟨pol,play⟩ := pass
  refine ⟨pol,fun ts h => ?_⟩
  obtain ⟨_,f,ok,state⟩ := play ts h
  exact ⟨f,fun i hi => ok i (by change i < (sites n).length; simpa using hi),state⟩

end EH26.Frame.Pass62
