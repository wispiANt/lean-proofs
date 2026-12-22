module

public import EH26.EnumEvaluate

/-! One candidate per natural number. This avoids constructing the
Cartesian product of all bounded descriptions before the first trial. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind


namespace Code
/-- Interleave binary digits. -/
def join (a b : Nat) : Nat :=
  if a = 0 ∧ b = 0 then 0 else a%2 + 2*(b%2) + 4*join (a/2) (b/2)
termination_by a+b
decreasing_by omega

def split (n : Nat) : Nat × Nat :=
  if n = 0 then (0,0) else
    let r := split (n/4)
    (n%2 + 2*r.1, (n/2)%2 + 2*r.2)
termination_by n
decreasing_by omega

theorem split_join (a b : Nat) : split (join a b) = (a,b) := by
  induction h : a+b using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    rw [join]
    split
    · rename_i k; obtain ⟨rfl,rfl⟩ := k; rw [split,if_pos rfl]
    · rename_i k
      let v := join (a/2) (b/2)
      have e := ih _ (show a/2+b/2 < n by omega) (a/2) (b/2) rfl
      change split v = _ at e
      by_cases z : a%2 + 2*(b%2) + 4*v = 0
      · have zv : v = 0 := by omega
        rw [zv,split,if_pos rfl] at e
        simp only [Prod.mk.injEq] at e
        omega
      · change split (a%2 + 2*(b%2) + 4*v) = _
        rw [split,if_neg z,show (a%2+2*(b%2)+4*v)/4=v by omega,e]
        apply Prod.ext <;> dsimp only <;> omega

theorem onto (a b : Nat) : ∃ n, split n = (a,b) := ⟨join a b,split_join ..⟩

structure Codec (α : Type) where
  atIndex : Nat → α
  full : ∀ a, ∃ n, atIndex n = a

namespace Codec
variable {α β : Type} {γ : α → Type}

def image (s : Codec α) (f : α → β) (h : ∀ b, ∃ a, f a = b) : Codec β where
  atIndex n := f (s.atIndex n)
  full b := by
    obtain ⟨a,rfl⟩ := h b
    obtain ⟨n,rfl⟩ := s.full a
    exact ⟨_,rfl⟩

def pair (s : Codec α) (t : Codec β) : Codec (α × β) where
  atIndex n := (s.atIndex (split n).1,t.atIndex (split n).2)
  full := by
    rintro ⟨a,b⟩
    obtain ⟨i,rfl⟩ := s.full a
    obtain ⟨j,rfl⟩ := t.full b
    obtain ⟨n,e⟩ := onto i j
    exact ⟨n,by rw [e]⟩

def dep (s : Codec α) (t : ∀ a, Codec (γ a)) : Codec ((a : α) × γ a) where
  atIndex n :=
    let a := s.atIndex (split n).1
    ⟨a,(t a).atIndex (split n).2⟩
  full := by
    rintro ⟨a,b⟩
    obtain ⟨i,rfl⟩ := s.full a
    obtain ⟨j,rfl⟩ := (t _).full b
    obtain ⟨n,e⟩ := onto i j
    exact ⟨n,by rw [e]⟩

def vec (s : Codec α) : (n : Nat) → Codec (Fin n → α)
  | 0 => ⟨fun _ i => Fin.elim0 i,fun _ => ⟨0,funext (fun i => Fin.elim0 i)⟩⟩
  | n+1 => (s.pair (s.vec n)).image (fun p => Fin.cases p.1 p.2)
      (fun v => ⟨(v 0,fun i => v i.succ),by funext i; cases i using Fin.cases <;> simp⟩)

def nat : Codec Nat := ⟨id,fun n => ⟨n,rfl⟩⟩

def lists (s : Codec α) : Codec (List α) :=
  (nat.dep s.vec).image (fun z => List.ofFn z.2)
    (fun l => ⟨⟨l.length,l.get⟩,by apply List.ext_getElem <;> simp⟩)

def integer : Codec Int :=
  nat.image (fun n => if n%2 = 0 then Int.ofNat (n/2) else Int.negSucc (n/2)) (by
    intro z
    cases z with
    | ofNat k => exact ⟨2*k,by rw [if_pos (by omega),show 2*k/2=k by omega]⟩
    | negSucc k => exact ⟨2*k+1,by rw [if_neg (by omega),show (2*k+1)/2=k by omega]⟩)

def rational : Codec Rat :=
  (integer.pair nat).image (fun p => Rat.divInt p.1 (p.2+1 : Nat))
    (fun q => ⟨(q.num,q.den-1),by
      simp only [Nat.sub_add_cancel q.den_pos]; exact q.num_divInt_den⟩)

def generators : Codec Generator :=
  (integer.lists.pair (rational.pair (rational.pair integer))).image
    (fun z => ⟨⟨z.1,z.2.1,z.2.2.1⟩,z.2.2.2⟩)
    (fun g => ⟨(g.iso.coeff,g.iso.lower,g.iso.upper,g.offset),rfl⟩)

def descriptions (k d : Nat) : Codec (Description k d) :=
  generators.dep fun g => ((rational.vec g.dim).vec d).vec k

end Codec

variable {k d : Nat}
def trial (p : Sentence) (ls : List (Block k d)) (n : Nat) :=
  let z := (Codec.descriptions k d).atIndex n
  evaluate p ls z.1 z.2

theorem trial_eq (p : Sentence) (ls : List (Block k d)) (n : Nat) :
    trial p ls n = let z := (Codec.descriptions k d).atIndex n; probe p ls z.1 z.2 :=
  evaluate_eq p ls _ _

theorem trial_iff (p : Sentence) (ls : List (Block k d)) :
    (∃ n, trial p ls n = true) ↔ ∃ m, Meets p ls m := by
  rw [← search_iff,yes_iff,← feasible]
  constructor
  · rintro ⟨n,h⟩; rw [trial_eq] at h; exact ⟨_,_,h⟩
  · rintro ⟨g,v,t⟩
    obtain ⟨n,r⟩ := (Codec.descriptions k d).full ⟨g,v⟩
    exact ⟨n,by rw [trial_eq,r]; exact t⟩

end Code

end EH26.Sweep.Scalar.Field.Uni.R.Enum
