module

public import EH26.ObserveSlice
public import EH26.ObserveThresholds

/-! The public sample is an endpoint atom paired with a bounded supplement.
No auxiliary chain appears in the ordinary answer. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}

open EH25.Opt (cap)
variable {i t : Nat}

structure Dense (P : Posterior F) (t i : Nat) extends Chains P t i where
  p : Point → Rat
  labels : Intervals P.xs (P.Separated t i) p

namespace Dense
variable (A : Dense P t i)

def cuts := P.xs.flatMap fun x =>
  [A.intervals.start x,A.intervals.start x + A.u (P.square t i x),
   A.labels.start x,A.labels.start x + A.p x]

def samples := (thresholds A.cuts).choose

theorem width {x} (hx : x ∈ P.xs) :
    A.samples.mean (fun y => bit (A.intervals.sees x y)) = A.u (P.square t i x) := by
  have b := A.intervals.pos x hx
  have e := (thresholds A.cuts).choose_spec.2 (A.intervals.start x)
    (List.mem_flatMap.mpr ⟨_,hx,by simp⟩)
    (A.intervals.start x + A.u (P.square t i x)) (List.mem_flatMap.mpr ⟨_,hx,by simp⟩)
    (A.intervals.lower x hx) (by grind) (A.intervals.upper x hx)
  simp only [Intervals.sees,decide_eq_true_eq,samples]
  rw [e]; grind

def extra (x : Point) (y : Rat) := P.supplement i A.labels.sees x y

theorem range {x} (hx : x ∈ P.xs) (y : Rat) : A.extra x y ∈ List.range (cap k + 1) := by
  have := P.track_bound hx A.active
  unfold extra Posterior.supplement
  rw [List.mem_range]
  split <;> omega

abbrev Answer := (Rat × Rat) × Nat

def allowed (x : Point) (z : Answer) :=
  A.intervals.sees x z.1.1 ∧ A.extra x z.1.1 = z.2

def channel : Channel P Answer where
  options := grid A.samples.atoms (List.range (cap k+1)) Prod.mk
  base z := z.1.2
  nonneg := by
    intro z hz
    obtain ⟨a,ha,m⟩ := List.mem_flatMap.mp hz
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
    exact Rat.le_of_lt (A.samples.positive a ha)
  sees := A.allowed
  width x := A.u (P.square t i x)
  pos := A.intervals.pos
  unit := fun _ hx => A.window hx
  covers := by
    intro x hx
    rw [grid_sum,← A.width hx,Law.mean,sum_total]
    apply total_eq
    intro a _
    dsimp only [allowed]
    rw [total_mul]
    by_cases e : A.intervals.sees x a.1
    · simp only [e,true_and,single List.nodup_range (A.range hx a.1),bit_yes trivial]
    · simp [e,bit,total_const]
  thin := by
    intro a _
    apply Rat.le_trans _ (A.slice a.1.1)
    apply total_le
    intro x hx
    split
    · rename_i e
      rw [if_pos e.1]; exact Rat.le_refl
    split
    · exact Rat.le_of_lt (div_pos (P.pos _ hx) (A.intervals.pos _ hx))
    exact Rat.le_refl

theorem same {a : Answer} (h : Occurs A.channel.publicLaw a) {x y}
    (hx : x ∈ (A.channel.update a).xs) (hy : y ∈ (A.channel.update a).xs)
    (e : F.edge x y = i) : P.square t i x = P.square t i y := by
  obtain ⟨x₀,_,u⟩ := (A.channel.mem h).mp hx
  obtain ⟨y₀,_,v⟩ := (A.channel.mem h).mp hy
  by_cases b : x = y
  · rw [b]
  exact P.support (J:=A.labels.sees) (a:=a.1.1) x₀ y₀ A.active
    (fun _ hz _ hw r => A.labels.exclude hz hw r _)
    (u.trans v.symm) b e

end Dense
end EH26.Observe
