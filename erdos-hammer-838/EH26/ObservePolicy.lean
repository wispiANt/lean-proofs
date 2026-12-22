module

public import EH26.ObserveDebits

/-! Priority rules conditional on a local dense-grid construction. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}

open EH25.Opt (cap)
def limit (k d : Nat) := Param.heavy (cap k) d
def Light (P : Posterior F) := ∀ x ∈ P.xs, P.μ x ≤ limit k d
def Rich (P : Posterior F) (i : Nat) := i < F.q ∧ Param.density d ≤ P.density i

structure Choice (P : Posterior F) (i : Nat) where
  t : Nat
  fine : 8 ≤ (t:Rat)*Param.density d
  plan : Dense P t i

inductive Rule (P : Posterior F) where
  | pad (stop : ¬1 < P.xs.length)
  | find (go : 1 < P.xs.length) (x : Point) (hx : x ∈ P.xs) (h : limit k d < P.μ x)
  | split (go : 1 < P.xs.length) (light : Light P) (i : Nat) (high : Rich P i)
      (c : Choice P i)
  | scan (go : 1 < P.xs.length) (light : Light P) (rare : ∀ i < F.q, P.density i ≤ Param.density d)

namespace Rule

def test : Rule P → Stage P
  | .pad _ => Stage.plain P fun _ => ()
  | .find _ x _ _ => heavy P x
  | .split _ _ _ _ c => Stage.observe c.plan
  | .scan _ _ _ => sparse P

def findCost : Rule P → Rat
  | .find .. => 1
  | _ => 0

def splitCost : Rule P → Rat
  | .split .. => 1
  | _ => 0

def scanCost : Rule P → Rat
  | .scan .. => 1
  | _ => 0

variable (r : Rule P)

theorem total_cost : r.findCost + r.splitCost + r.scanCost = live P := by
  cases r with
  | pad z => simp [findCost,splitCost,scanCost,live,bit_no z] <;> grind
  | find g _ _ _ | split g _ _ _ _ | scan g _ _ =>
    simp [findCost,splitCost,scanCost,live,bit_yes g] <;> grind

theorem proper : r.test.Proper := by
  cases r with
  | split _ _ _ _ c => exact Stage.active_charge _
  | _ => exact Stage.ordinary _ _

theorem find_bound :
    limit k d*r.findCost + r.test.law.mean (fun j => live (r.test.after j)) ≤ live P := by
  have h := mean_live r.test
  cases r with
  | find g x hx p =>
    have h := heavy_cost hx g
    simp only [findCost,test,Rat.mul_one]
    grind
  | _ => simpa only [findCost,Rat.mul_zero,Rat.zero_add] using h

theorem split_bound :
    Param.density d*r.splitCost + 4*r.test.law.mean (fun j => energy (r.test.after j)) ≤
      4*energy P := by
  have h := Rat.mul_le_mul_of_nonneg_left (energy_le r.test) (show (0:Rat) ≤ 4 by decide)
  cases r with
  | split _ _ _ p c =>
    rw [splitCost,Rat.mul_one]
    exact c.plan.debit c.fine p.2
  | _ => simpa only [splitCost,Rat.mul_zero,Rat.zero_add] using h

theorem scan_bound :
    r.scanCost + 4*Param.slope d*r.test.law.mean (fun j => cone (r.test.after j)) ≤
      4*Param.slope d*cone P := by
  have h := Rat.mul_le_mul_of_nonneg_left (mean_cone r.test)
    (Rat.mul_nonneg (show (0:Rat) ≤ 4 by decide) (Rat.le_of_lt (Param.slope_pos d)))
  cases r with
  | scan _ l q =>
    exact sparse_cost (fun x hx => Rat.le_trans (l x hx) (Param.heavy_bounds (cap k) d).2.1) q
  | _ => simpa only [scanCost,Rat.zero_add] using h

end Rule
end EH26.Observe
