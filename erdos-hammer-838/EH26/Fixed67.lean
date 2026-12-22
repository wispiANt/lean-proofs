module

public import EH26.Chain65
public import EH26.Table66Check

/-! Shared matrix entries determine every coefficient, including those
for absent patterns. At a site Trajectory.read the positive coordinates using D and
check that B reconstructs the monomial column. -/

@[expose] public section
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
namespace EH26.Frame.Fixed67
open Std Trajectory Linear Cert50 Cell48 Place49 Syntax60
open Sweep.Scalar Sweep.Scalar.Field.Uni
open Fill62 (Code evalCode)
open Matrix54 (slot slot_ok)
variable {A B : Type} (C : Cert A B)

def supported (s : Schedule A) : Term → Bool
  | .int _ => true
  | .var d _ j => decide ((d,j) ∈ cells s)
  | .add t u | .mul t u => supported s t && supported s u

def safe := C.priorTests.all fun p => supported (.play C.s C.l) p.2

def clip {F : Type} [Zero F] (s : Schedule A) (v : Tape F) : Tape F :=
  fun d j => if (d,j) ∈ cells s then v d j else 0

def coeff (p : Code C) :=
  Subst.term (fun d i j => let z := p.1 d i j
                           slot (C.layout.B z.b z.i z.j)) p.2

def pin (t : Term) (k : Nat) : Valued.Formula :=
  .both (.neg (.cmp (.val t) (.var k))) (.neg (.cmp (.var k) (.val t)))

def every (n : Nat) (f : Fin n → Valued.Formula) : Valued.Formula :=
  (List.finRange n).foldr (fun i q => .both (f i) q) (.pure (.truth true))

def common :=
  every C.polys.length fun i =>
    let p := C.polys.get i
    .both (.pure (Valued.require (coeff C p) (C.target p)))
      (pin (coeff C p) (C.recipe.oldCommon + (C.terms.length + i.val)))

def raw : Env Term := fun d _ k =>
  if d = 0 then
    match (cells C.s)[k]? with
    | none => .int 0
    | some (r,j) => .var (C.l.width + (C.m + r)) 0 j
  else if k < C.l.width then .var k 0 0 else .int 0

def col (i : Fin C.n) := Subst.term (raw C) (C.layout.terms i)
def mat (j : Fin C.m) := Term.var (C.l.width + j.val) 0 0
def coord (b : B) (j : Fin (C.layout.dim b)) :=
  Seed48.dot (fun i => mat C (C.layout.D b j i)) (col C)

def siteTest (b : B) : Valued.Formula :=
  .both
    (.pure (Seed48.every C.n fun i =>
      .equal (Seed48.dot (fun j => mat C (C.layout.B b i j)) (coord C b)) (col C i)))
    (every (C.layout.dim b) fun j =>
      .both (.pure (.less (.int 0) (coord C b j))) (pin (coord C b j) (C.offset+j.val)))

def plan : Det53.Plan B :=
  ⟨C.m,common C,C.l.new.map fun b => (b,C.l.width,siteTest C b)⟩

theorem listed (b : B) : (b,C.l.width,siteTest C b) ∈ (plan C).sites :=
  List.mem_map.mpr ⟨_,C.l.allB b,rfl⟩

noncomputable section
variable (U : Ultra Trials)
local notation "K" => Scalar U
local notation "G" => Gamma U
local notation "V" => valuation U

theorem typed (s : Schedule A) (v : Tape K) : Typed s (clip s v) := by
  induction s generalizing v with
  | start => simp [Typed,clip,cells]
  | play s l ih =>
    have eq : tail (clip (.play s l) v) = clip s (tail v) := by
      funext d j
      simp [tail,clip,cells]
    rw [Typed,eq]
    exact ⟨ih _,fun j hj => by simp [clip,cells,Nat.not_lt.mpr hj]⟩

theorem eval_clip (s : Schedule A) (vs : List (Tape K)) (t : Term)
    (h : supported s t = true) :
    t.eval (ops K) (Trajectory.read (vs.map (clip s))) = t.eval (ops K) (Trajectory.read vs) := by
  induction t with
  | int => rfl
  | var d i j =>
    simp only [supported,decide_eq_true_eq] at h
    simp only [Term.eval,Trajectory.read,List.getElem?_map]
    cases vs[i]? <;> simp [clip,h]
  | add a b ha hb | mul a b ha hb =>
    simp only [supported,Bool.and_eq_true] at h
    simp only [Term.eval,ha h.1,hb h.2]

variable (t : Fin C.m → (Scalar U)) (v : Tape (Scalar U)) (z : Vec (Scalar U) C.l.width)
def entry (p : Coeff50.Entry C.layout) : K := t (C.layout.B p.b p.i p.j)
def tape : Tape K := clip (.play C.s C.l) (push (pad z) v)
def env : Env K := binders (binders (Trajectory.read [v]) (List.ofFn t)) (List.ofFn z)

theorem raw_ok : Subst.Realizes (raw C) (env C U t v z) (Place49.row C.s (tape C U v z)) := by
  intro d i k
  unfold raw Place49.row
  split
  · unfold flat
    cases e : (cells C.s)[k]? with
    | none => exact Subst.zero
    | some x =>
      obtain ⟨r,j⟩ := x
      have mem : (r+1,j) ∈ cells (.play C.s C.l) :=
        List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_of_getElem? e,rfl⟩)
      have h := Move55.skip_ok (binders (Trajectory.read [v]) (List.ofFn t)) (List.ofFn z)
        (List.length_ofFn) (C.m+r) 0 j
      have g := Move55.skip_ok (Trajectory.read [v]) (List.ofFn t) (List.length_ofFn) r 0 j
      simpa [env,tape,clip,mem,push,Trajectory.read] using! h.trans g
  · split
    next h =>
      have mem : (0,k) ∈ cells (.play C.s C.l) :=
        List.mem_append_left _ (List.mem_map.mpr ⟨k,List.mem_range.mpr h,rfl⟩)
      simpa [env,tape,clip,mem,push,pad,h,slot] using
        slot_ok (binders (Trajectory.read [v]) (List.ofFn t)) z ⟨k,h⟩
    next h =>
      simp [tape,clip,push,pad,h,Term.eval,Subst.zero]

theorem mat_ok (j : Fin C.m) : (mat C j).eval (ops K) (env C U t v z) = t j :=
  (Move55.skip_ok (binders (Trajectory.read [v]) (List.ofFn t)) (List.ofFn z)
    (List.length_ofFn) j.val 0 0).trans (slot_ok _ t j)

theorem every_ok (e : Env K) (u : Nat → G) (n : Nat) (f : Fin n → Valued.Formula) :
    (every n f).holds V e u ↔ ∀ i, (f i).holds V e u := by
  have aux (l : List (Fin n)) :
      (l.foldr (fun i q => Valued.Formula.both (f i) q) (.pure (.truth true))).holds V e u ↔
        ∀ i ∈ l, (f i).holds V e u := by
    induction l <;> simp_all [Valued.Formula.holds,Sentence.holds]
  exact (aux _).trans (by simp [List.finRange])

theorem pin_ok (e : Env K) (u : Nat → G) (q : Term) (i : Nat)
    (h : (pin q i).holds V e u) :
    u i = Valued.value V (q.eval (ops K) e) := by
  simp only [pin,Valued.Formula.holds,Valued.Lin.eval] at h
  grind

theorem common_ok (q : List G) (i : Fin C.polys.length)
    (h : (common C).holds V (binders (Trajectory.read []) (List.ofFn t)) (Valued.coordinate q)) :
    let p := C.polys.get i
    sign (evalCode C (entry C U t) p) = C.target p ∧
    Valued.coordinate q (C.recipe.oldCommon + (C.terms.length+i.val)) =
      Valued.value V (evalCode C (entry C U t) p) := by
  let p := C.polys.get i
  have k := (every_ok U _ _ _ _).mp h i
  have eq : (coeff C p).eval (ops K) (binders (Trajectory.read []) (List.ofFn t)) =
      evalCode C (entry C U t) p := Subst.eval (fun _ _ _ => slot_ok _ t _) _
  exact ⟨eq ▸ (Valued.require_iff _ _ _).mp k.1,by rw [← eq]; exact pin_ok U _ _ _ _ k.2⟩

end
end EH26.Frame.Fixed67
