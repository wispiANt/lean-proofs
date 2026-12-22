module

public import EH26.LawsSampling

/-! Bounded register strings. Use positional coding with the same
slot widths as the recursive construction. -/

@[expose] public section
namespace EH26.Laws
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers
open Geo.Words.Game.Marker Cells
variable {X : Type} {k d K B S : Nat}

def scale (K B S d : Nat) := Scale.scale K B S d
def widths (K B S d : Nat) := Scale.width K B (scale K B S d)

structure Letters (X : Type) (K B S d : Nat) where
  letter : X → Nat → Nat
  small : ∀ x, ∀ t < S, letter x t < widths K B S d t

namespace Letters
variable (l : Letters X K B S d)

def pool (K B S d n : Nat) := tuples (fun t => List.range (widths K B S d t)) n
def word (n : Nat) (x : X) := (pool K B S d n).idxOf (encode (l.letter x) n)

theorem member {n : Nat} (hn : n ≤ S) (x : X) : encode (l.letter x) n ∈ pool K B S d n :=
  encode_mem fun i hi => List.mem_range.mpr (l.small _ i (by omega))

theorem bound {n : Nat} (hn : n ≤ S) (x : X) : l.word n x < volume (widths K B S d) n := by
  have t := List.idxOf_lt_length_of_mem (l.member hn x)
  simpa only [pool,length_tuples,List.length_range] using! t

theorem read {n : Nat} (hn : n ≤ S) {x y : X} (e : l.word n x = l.word n y) :
    ∀ t < n, l.letter x t = l.letter y t := by
  apply encode_eq
  have lookup {a : List Nat} {as : List (List Nat)} (h : a ∈ as) : as[as.idxOf a]? = some a := by
    induction as with
    | nil => contradiction
    | cons b as ih =>
      by_cases u : b = a
      · subst b; simp
      · simp [List.idxOf_cons,cond_eq_if,u,ih ((List.mem_cons.mp h).resolve_left (Ne.symm u))]
  have h := lookup (l.member hn x)
  unfold word at e
  rw [e,lookup (l.member hn y)] at h
  exact (Option.some.inj h).symm

theorem shrink {m n : Nat} (hm : m ≤ n) (hn : n ≤ S) {x y : X} (e : l.word n x = l.word n y) :
    l.word m x = l.word m y := by
  have u := l.read hn e
  suffices encode (l.letter x) m = encode (l.letter y) m from
    congrArg ((pool K B S d m).idxOf ·) this
  induction m with
  | zero => rfl
  | succ m ih => rw [encode,encode,u m hm,ih (by omega)]

theorem full {d : Nat} (l : Letters X K B S d) (hd : 0 < d) (x : X) : l.word S x < d := by
  have h := Scale.budget K B S d hd
  have p : 0 < volume (widths K B S d) S :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) (l.bound (Nat.le_refl _) x)
  have b := Nat.pow_le_pow_right p (show 1 ≤ 100*(B+1) by omega)
  rw [Nat.pow_one] at b
  exact Nat.lt_of_lt_of_le (l.bound (Nat.le_refl _) x) (Nat.le_trans b h)

variable {C : Calendar} {G : Nat} {Z : Scheme C k G} {P : Type}

noncomputable def of_plan (J : Cells.Plan Z P X)
    (ready : 0 < scale Z.K B C.slots d)
    (bits : J.bits = Scale.bits Z.K B (scale Z.K B C.slots d)) :
    Letters X Z.K B C.slots d where
  letter x t := J.register.theta C.slots t x
  small := by
    intro x t ht
    have h := J.small ht x
    unfold Cells.Plan.size at h
    rw [bits] at h
    exact Nat.lt_of_lt_of_le h (Scale.covers Z.K B ready t)

end Letters
end EH26.Laws
