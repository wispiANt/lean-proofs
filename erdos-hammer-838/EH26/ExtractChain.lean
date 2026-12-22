module

public import EH26.ExtractBits
public import EH26.ExtractIntervals

/-! A constructor for Register from per-tree prefix entropies on the
slot clock. The increments telescope at finite precision. -/

@[expose] public section
namespace EH26.Extract
open Erdos838.Core EH25.Opt

variable {k m : Nat} {P : Population k}

def load (P : Population k) (H : Nat → P.T → Rat) (s : Nat) :=
  P.scale * P.c.law.mean (fun t => H (s+1) t - H s t)

theorem mean_sub {X : Type} (L : Erdos838.Extraction.Law X) (f g : X → Rat) :
    L.mean (fun t => f t - g t) = L.mean f - L.mean g := by
  have e : (fun t => f t - g t) = fun t => f t + (-1)*g t := by funext t; grind
  rw [e,L.add,L.scale]
  grind

structure Clock (h : History P m) where
  windows : Intervals k
  H : Nat → P.T → Rat
  boundary : ∀ j < k, ∀ t, h.pre j t = H windows.stop t - H (windows.start j) t

namespace Clock
variable {h : History P m} (c : Clock h)

theorem chain {j : Nat} (hj : j < k) :
    h.initial j = total (c.windows.suffix j) (load P c.H) := by
  let V := fun i => P.scale * P.c.law.mean (c.H i)
  have e : load P c.H = increment V := by
    funext s
    rw [load,mean_sub,increment]
    unfold V
    grind
  rw [e,c.windows.sum,History.initial,
    show h.pre j = _ from funext (c.boundary j hj),mean_sub]
  unfold V
  grind

/-- The normalization of one slot when the two observed partitions
come from the same equiprobable census as the history. -/
theorem slot_load {s N : Nat}
    (w : Slot P.c.trees P.c.rows (P.c.history s) (P.c.branch s) N)
    (pre : ∀ t, c.H s t = Log.H (P.c.rows t) w.as (P.c.history s t) m)
    (post : ∀ t, c.H (s+1) t = Log.H (P.c.rows t) w.bs (P.c.branch s t) m) :
    load P c.H s = P.scale * P.c.law.mean (w.units m) := by
  rw [load]
  apply congrArg (P.scale * ·)
  apply congrArg P.c.law.mean
  funext t
  rw [pre,post]
  rfl

def register {n d : Nat} {ε : Rat} (hk : 8 ≤ k) (b : Bands P d)
    (baseline slope : Rat) (tol : ε ≤ c.windows.width) (positive : 0 ≤ slope)
    (cal : ∃ s ∈ List.range c.windows.stop, P.c.rate ≤ baseline + slope * load P c.H s)
    (rare : 2*(n:Rat)*n*((P.c.width:Rat)*(baseline + slope*(2*c.windows.width))) ≤ 1) :
    Register k n m d ε where
  P := P
  bands := b
  history := h
  slots := List.range c.windows.stop
  length := increment c.windows.used
  load := load P c.H
  ceiling := c.windows.width
  baseline := baseline
  slope := slope
  suffix := c.windows.suffix
  contained j _ := c.windows.sub j
  chain _ hj := c.chain hj
  full := c.windows.full hk
  partialLength _ hj lj := c.windows.partial_sum hj lj
  top s _ := c.windows.step hk s
  tolerance := tol
  positive := positive
  calibrate := cal
  rare := rare

end Clock
end EH26.Extract
