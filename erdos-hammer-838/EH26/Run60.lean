module

public import EH26.Baseline
public import EH26.Search57Decoder

/-! A bounded evaluator for the estimator. The runtime path takes a parser,
a precision and a budget per comparison. No proof of coverage is required. -/

@[expose] public section
namespace EH26.Run60
open EH25.Opt EH26.Cofinal Tail Joint
open EH26.Geo.Words.Game EH26.Sweep.Scalar.Field.Uni
open Frame.Search57
open R (rat)

def search (p : Nat → Bool) (i : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 => if p i then some i else search p (i+1) n

def Runs {α : Type} (f : Nat → Option α) (x : α) : Prop :=
  (∀ n, f n = none ∨ f n = some x) ∧ ∃ N, ∀ n ≥ N, f n = some x

theorem Runs.bind {α β : Type} {f : Nat → Option α} {x : α}
    {g : α → Nat → Option β} {y : β} (hf : Runs f x) (hg : Runs (g x) y) :
    Runs (fun n => (f n).bind fun z => g z n) y := by
  constructor
  · intro n
    dsimp only
    rcases hf.1 n with h|h
    · left; rw [h]; rfl
    · rw [h]; exact hg.1 n
  obtain ⟨i,hi⟩ := hf.2
  obtain ⟨j,hj⟩ := hg.2
  refine ⟨max i j,fun n hn => ?_⟩
  dsimp only
  rw [hi n (by omega)]
  exact hj n (by omega)

theorem pureRuns {α : Type} (x : α) : Runs (fun _ => some x) x :=
  ⟨fun _ => .inr rfl,0,fun _ _ => rfl⟩

theorem scan (p : Nat → Bool) (h : ∃ n, p n = true)
    (i : Nat) (hi : i ≤ h.choose) :
    Runs (search p i) (Side.scan p h i hi).val := by
  suffices ∀ n, search p i n = if h.choose < i+n then some (Side.scan p h i hi).val
      else search p i n from by
    have spec (n : Nat) : search p i n = none ∨ search p i n = some (Side.scan p h i hi).val := by
      clear this
      induction n generalizing i with
      | zero => exact .inl rfl
      | succ n ih =>
        rw [search,Side.scan]
        split
        · next hp => right; simp
        · next hp =>
          have ne : i ≠ h.choose := fun e => hp (e.symm ▸ h.choose_spec)
          simpa [hp] using ih (i+1) (by omega)
    exact ⟨spec,h.choose+1,fun n hn => by rw [this n,if_pos (by omega)]⟩
  intro n
  split
  · next hn =>
    induction n generalizing i with
    | zero => omega
    | succ n ih =>
      rw [search,Side.scan]
      split
      · next hp => simp
      · next hp =>
        have ne : i ≠ h.choose := fun e => hp (e.symm ▸ h.choose_spec)
        simpa [hp] using ih (i+1) (by omega) (by omega)
  · rfl

variable (t : Test)
def step (b : Box) (fuel : Nat) : Option Box :=
  if lo b < hi b then
    (search (trial t (lo b) (hi b)) 0 fuel).bind fun n =>
      some (if probe t (hi b) n then (b.1, hi b) else (lo b,b.2))
  else some b

def run : Nat → Nat → Option Box
  | 0, _ => some (1/8,1/2)
  | k+1, n => ((run k n).bind fun b => step t b n).bind fun c => step t c n

theorem step_runs (a : Access t) (b : Box) : Runs (step t b) (Joint.next t a b) := by
  unfold step Joint.next
  by_cases h : lo b < hi b
  · simp only [if_pos h,dif_pos h]
    exact Runs.bind (g:=fun n _ => some (if probe t (hi b) n then (b.1, hi b) else (lo b,b.2)))
      (scan _ (gap a h) 0 (Nat.zero_le _)) (pureRuns _)
  · simp only [if_neg h,dif_neg h]
    exact pureRuns _

theorem run_runs (a : Access t) (k : Nat) : Runs (run t k) (rounds t a k) := by
  induction k with
  | zero => exact pureRuns _
  | succ k ih =>
    exact Runs.bind (g:=step t) (Runs.bind (g:=step t) ih (step_runs t a _)) (step_runs t a _)

open Translate.Script EH26.Trajectory

variable {B : Type} (parse : Parser B)

/-- The parser is the sole algorithmic input besides precision and budget.
A timeout is inconclusive. -/
def estimate (k fuel : Nat) : Option Rat :=
  (run (Assemble.yes (decoder parse)) (bits (unitAt k)) fuel).bind fun b => some (mid b)

end EH26.Run60
