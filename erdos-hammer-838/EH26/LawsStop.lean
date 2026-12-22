module

public import EH26.LawsStrings

/-! Stop a register at its first small posterior on the erased script.
Testing every binary prefix is harmless by the first-hit argument. -/

@[expose] public section
namespace EH26.Laws
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process
open Geo.Words.Game.Marker Cells
variable {X : Type} {k d K S : Nat}

def transcript (xs : List X) (ts : List (Test X)) :=
  code xs fun x => ts.map (fun t => t.take x)

theorem transcript_eq {xs : List X} {x y : X} (hx : x ∈ xs) (hy : y ∈ xs)
    (ts : List (Test X)) :
    transcript xs ts y = transcript xs ts x ↔ Process.agrees ts x y = true := by
  simp only [transcript,code_eq _ _ hy hx,List.map_inj_left,Process.agrees,
    List.all_eq_true,beq_iff_eq]
  exact ⟨fun u t h => (u _ h).symm,fun u t h => (u _ h).symm⟩

def prefixes (xs : List X) (ts : List (Test X)) :=
  (List.range (ts.length+1)).map fun i => transcript xs (ts.take i)

theorem nested (xs : List X) (ts : List (Test X)) :
    (prefixes xs ts).Pairwise fun h g =>
      ∀ x ∈ xs, ∀ y ∈ xs, g x = g y → h x = h y := by
  apply List.pairwise_map.mpr
  apply (List.pairwise_lt_range (n:=ts.length+1)).imp
  intro i j lt x hx y hy e
  rw [transcript_eq hy hx] at e ⊢
  apply List.all_eq_true.mpr
  intro t ht
  have u := List.take_subset_take_left (l:=ts) (Nat.le_of_lt lt)
  exact List.all_eq_true.mp e t (u ht)

theorem listed (xs : List X) (ts us : List (Test X)) :
    transcript xs ts ∈ prefixes xs (ts++us) := by
  apply List.mem_map.mpr
  exact ⟨ts.length,List.mem_range.mpr (by simp; omega),by simp⟩

namespace Source
variable (s : Source X k d) (w : s.Sample)

abbrev Tape (X : Type) (k d K S : Nat) := Letters X K (EH25.Opt.cap k) S d

structure Spelling (l : Tape X k d K S) : Prop where
  first : ∀ x, Occurs s.L x → s.first x = l.letter x 0
  reg : ∀ t ∈ s.slots, ∀ i ∈ s.inst t, ∀ x, Occurs s.L x → s.reg i x = l.word (t+1) x
  full : ∀ x, Occurs s.L x → s.full x = l.word S x

variable (l : Tape X k d K S)

def width (a : s.Spelling l) (hd : 0 < d) : s.Width where
  names := List.range d
  nd := List.nodup_range
  short := by simp
  cover x hx := List.mem_range.mpr (by rw [a.full x hx]; exact l.full hd x)

abbrev Grid (X : Type) := Path X × Nat

def segment (t : Nat) : Segment (Grid X) where
  reg z := l.word (t+1) z.1.1
  names := List.range (volume (widths K (EH25.Opt.cap k) S d) (t+1))
  steps := prefixes (s.mixed w).ys (s.questions w (s.mixed w) false)
  δ := precision (2*Scale.cost K (EH25.Opt.cap k) (scale K (EH25.Opt.cap k) S d) (t+1))
  nn := (precision_range _).1

theorem segment_bound :
    total ((List.range S).map (s.segment w l)) (fun u => (u.names.length:Rat)*u.δ) ≤
      (S:Rat)*Geo.Words.Game.Marker.precision (scale K (EH25.Opt.cap k) S d) := by
  rw [mapped]
  have e := total_le (List.range S)
    (fun t => ((s.segment w l t).names.length:Rat)*(s.segment w l t).δ)
    (fun _ => precision (scale K (EH25.Opt.cap k) S d)) (by
      intro t _
      simp only [segment,List.length_range]
      exact Scale.stop ..)
  rwa [total_const,List.length_range] at e

end Source
end EH26.Laws
