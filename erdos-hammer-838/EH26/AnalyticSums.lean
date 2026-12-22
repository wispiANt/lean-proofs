module

public import EH26.AnalyticVariation
public import EH26.LayoutRestriction

/-! Finite sums for real interval laws. -/

@[expose] public section
noncomputable section
namespace EH26.Analytic
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe Slack
open Geo.RealPlane Sweep.Scalar.Field.Uni
open Lean.Grind.OrderedRing
open scoped Classical
open Slack.Construction (snil scons sadd smul sright swap srat snn item restricted seq_sum szero)

variable {X Y : Type} {l : List X} {f g : X → R}

theorem leSum (h : ∀ x ∈ l, f x ≤ g x) : sumR l f ≤ sumR l g := by
  induction l with
  | nil => rw [snil,snil]; grind
  | cons x l ih =>
    have := h _ List.mem_cons_self
    have := ih fun _ m => h _ (List.mem_cons_of_mem _ m)
    rw [scons,scons]; grind

theorem subSum (l : List X) (f g : X → R) :
    sumR l (fun x => f x - g x) = sumR l f - sumR l g := by
  induction l with
  | nil => rw [snil,snil,snil]; grind
  | cons x l ih => rw [scons,scons,scons,ih]; grind

theorem constSum (l : List X) (c : R) :
    sumR l (fun _ => c) = R.rat (l.length:Rat)*c := by
  induction l with
  | nil => rw [snil,List.length_nil,Rat.natCast_ofNat]; change (0:R) = 0*c; grind
  | cons x l ih =>
    rw [scons,ih,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat,← R.add_rat]
    change c + _ = (R.rat (l.length:Rat)+1)*c; grind

theorem mapSum (l : List X) (f : X → Y) (g : Y → R) :
    sumR (l.map f) g = sumR l (fun x => g (f x)) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons,scons,scons,ih]

theorem tilesSum {a b : R} (h : Tiles f g l a b) :
    sumR l (fun x => g x-f x) = b-a := by
  induction l generalizing a with
  | nil => rw [Tiles] at h; rw [snil,h]; grind
  | cons x l ih => obtain ⟨rfl,t⟩ := h; rw [scons,ih t]; grind

theorem pairLe {x y : X} (a : x ∈ l) (b : y ∈ l) (e : x ≠ y)
    (h : ∀ x ∈ l, 0 ≤ f x) : f x + f y ≤ sumR l f := by
  induction l with
  | nil => contradiction
  | cons z l ih =>
    have n := h z List.mem_cons_self
    have t := fun w hw => h w (List.mem_cons_of_mem z hw)
    rw [scons]
    rcases List.mem_cons.mp a with rfl|u <;> rcases List.mem_cons.mp b with rfl|v
    · contradiction
    · have := item t v; grind
    · have := item t u; grind
    have := ih u v t; grind

end EH26.Analytic
