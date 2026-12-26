module

public import CancellativeFive.Light

@[expose] public section

/-! Endpoint tests from the light-vertex box method. Q clears the denominators of
the variance, cubic loss and both candidate endpoints. -/
namespace CancellativeFive.Light

def Q := 5400*D^3
def scaled (a : Nat) := a*(5400*D^2)
def s (x : Box) := (D-x.2.y)^2*(5400*D)
def p (x : Box) := (D-x.2.y)^3*5400
def up (a : Nat) := Nat.sqrt (a*Q)+1
def safe (a : Nat) := decide (a*Q ≤ up a ^ 2)

def extra (w : Nat) (x : Box) :=
  let v := w-s x
  let d := scaled (D-x.1.y)
  8400*scaled (max x.1.c x.2.c)*v*Q +
    scaled x.1.b*(15*Q^2+2800*d*Q+600*d^2+784*v*up v+170*v^2)

def endpoint (xs : List Box) (S P w : Nat) : Bool :=
  let r := w-S
  safe r && safe w && (xs.all fun x => safe (w-s x)) &&
    decide (46*Q^3+50*r*up r*Q+30*w^2*up w+(xs.map (extra w)).sum <
      700*w*Q^2+50*P*Q^2+300*w*Q*(xs.map fun x => scaled x.1.b).sum)

def cost (xs : List Box) : Bool :=
  let S := (xs.map s).sum
  let P := (xs.map p).sum
  let lo := max (78*Q/100) S
  let hi := min (5*Q/2) ((135*Q-10*P-16*S)/54)
  decide (hi < lo) || (endpoint xs S P lo && endpoint xs S P hi)

def split : List Box → List (List Box)
  | [] => []
  | x::xs =>
    if (xs.all fun y => decide (width y ≤ width x)) then
      (halves x).map fun y => y::xs
    else (split xs).map fun ys => x::ys

def tree : Nat → List Box → Bool
  | 0, xs => cost xs
  | n+1, xs => cost xs || (!(split xs).isEmpty && (split xs).all (tree n))

def enumerate : Nat → List Box → List Box → Bool
  | 0, _, xs => tree 24 xs
  | n+1, g, xs => g.all fun x =>
    enumerate n (g.filter fun y => x.1.y ≤ y.1.y) (x::xs)

def verifyCost (n : Nat) := enumerate n (pieces.take 6) []

set_option maxRecDepth 4096
set_option maxHeartbeats 10000000
theorem cost0 : verifyCost 0 = true := by decide +kernel
theorem cost1 : verifyCost 1 = true := by decide +kernel
theorem cost2 : verifyCost 2 = true := by decide +kernel
theorem cost3 : verifyCost 3 = true := by decide +kernel
theorem cost4 : verifyCost 4 = true := by decide +kernel
theorem cost5 : verifyCost 5 = true := by decide +kernel
end CancellativeFive.Light

namespace CancellativeFive.Light

/-- Extract a successful leaf for any point predicate preserved by splitting. -/
theorem leaf {R : List Box → Prop}
    (cover : ∀ xs, R xs → (split xs).isEmpty = false → ∃ ys ∈ split xs, R ys)
    {n : Nat} {xs : List Box} (h : tree n xs = true) (hx : R xs) :
    ∃ ys, R ys ∧ cost ys = true := by
  induction n generalizing xs with
  | zero => exact ⟨xs,hx,h⟩
  | succ n ih =>
    simp only [tree, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      List.all_eq_true] at h
    rcases h with h | ⟨hne, hall⟩
    · exact ⟨xs,hx,h⟩
    obtain ⟨ys,hy,hr⟩ := cover xs hx hne
    exact ih (hall ys hy) hr

inductive Fits {α : Type} (R : Box → α → Prop) : List Box → List α → Prop where
  | nil : Fits R [] []
  | cons {x a xs as} : R x a → Fits R xs as → Fits R (x::xs) (a::as)

theorem splitCover {α : Type} (R : Box → α → Prop)
    (step : ∀ x a, R x a → ∃ y ∈ halves x, R y a)
    (xs : List Box) (as : List α) (h : Fits R xs as)
    (hne : (split xs).isEmpty = false) :
    ∃ ys ∈ split xs, Fits R ys as := by
  induction h with
  | nil => simp [split] at hne
  | @cons x a xs as h ht ih =>
    rw [split] at hne ⊢
    split at hne
    · rename_i hc
      rw [ite_eq_left hc]
      obtain ⟨y,hy,hr⟩ := step x a h
      exact ⟨y::xs,List.mem_map.mpr ⟨y,hy,rfl⟩,.cons hr ht⟩
    · rename_i hc
      rw [ite_eq_right hc]
      obtain ⟨ys,hy,hr⟩ := ih (by simpa using hne)
      exact ⟨x::ys,List.mem_map.mpr ⟨ys,hy,rfl⟩,.cons h hr⟩

end CancellativeFive.Light
