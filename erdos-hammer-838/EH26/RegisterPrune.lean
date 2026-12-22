module

public import EH26.RegisterStop

/-! Pruning. A discard is charged as unit mass. The old and
new small-leaf terms are charged in their respective tree laws.
The register stopping term uses only the number of possible strings,
regardless of the number of histories in a segment. -/

@[expose] public section
namespace EH26.Registers
open Erdos838.Core Erdos838.Extraction EH25.Geo
open Process
variable {X : Type}

/-- Exceptional path tests may be heterogeneous. Put a bound on the
probability of each under the single-path experiment. -/
structure Tests (X : Type) where
  labels : List Nat
  bad : Nat → X → Bool
  cost : Nat → Rat

namespace Tests
def budget (t : Tests X) := total t.labels t.cost
def Valid (t : Tests X) (L : Law X) :=
  ∀ i ∈ t.labels, L.mean (fun x => flag (t.bad i x)) ≤ t.cost i

theorem bound (t : Tests X) (L : Law X) (h : t.Valid L) :
    L.mean (fun x => flag (t.labels.any fun i => t.bad i x)) ≤ t.budget :=
  union_mean L t.labels t.bad _ (fun _ _ e => List.any_eq_true.mp e) _ h
end Tests

structure Pruning (X : Type) where
  xs : List X
  pos : 0 < xs.length
  old : List (Test X)
  fresh : List (Test X)
  B : Nat
  fewOld : ∀ T, Occurs (compile old xs pos).trees T → T.atoms.length ≤ B
  fewFresh : ∀ T, Occurs (compile fresh xs pos).trees T → T.atoms.length ≤ B
  ρ : Rat
  δ : Rat
  new_nn : 0 ≤ ρ
  old_nn : 0 ≤ δ
  segments : List (Segment X)
  chronological : ∀ u ∈ segments, u.Nested xs
  covered : ∀ u ∈ segments, ∀ x ∈ xs, u.reg x ∈ u.names
  paths : Tests X
  single : paths.Valid (empirical xs pos)
  discard : Tests (Law X)
  failures : discard.Valid (compile fresh xs pos).trees

namespace Pruning
variable (p : Pruning X)

def oldSmall (x : X) := decide (odds p.old p.xs p.pos x < p.δ)
def newSmall (x : X) := decide (odds p.fresh p.xs p.pos x < p.ρ)
def stopped (x : X) := p.segments.any fun u => u.drop p.xs x
def fail (x : X) := p.paths.labels.any fun i => p.paths.bad i x
def erase (x : X) := p.oldSmall x || p.newSmall x || p.stopped x || p.fail x
def reject (T : Law X) := p.discard.labels.any fun i => p.discard.bad i T
def removed (T : Law X) := if p.reject T then 1 else T.mean (fun x => flag (p.erase x))
def stopping := total p.segments fun u => (u.names.length:Rat)*u.δ
def extra := (p.B:Rat)*p.δ + p.stopping + p.paths.budget + p.discard.budget

theorem stop_bound : (empirical p.xs p.pos).mean (fun x => flag (p.stopped x)) ≤ p.stopping :=
  union_mean _ p.segments (fun u => u.drop p.xs) _ (fun _ _ e => List.any_eq_true.mp e)
    _ (fun u hu => u.bound p.xs p.pos (p.chronological u hu) (p.covered u hu))

private theorem either (b c : Bool) : flag (b || c) ≤ flag b + flag c := by
  cases b <;> cases c <;> decide +kernel

theorem path_bound :
    (compile p.fresh p.xs p.pos).trees.mean (fun T => T.mean (fun x => flag (p.erase x))) ≤
    (p.B:Rat)*p.δ + p.B*p.ρ + p.stopping + p.paths.budget := by
  rw [marginal,compiled]
  let L := empirical p.xs p.pos
  have h := mono L (f:=fun x => flag (p.erase x))
    (g:=fun x => flag (p.oldSmall x)+flag (p.newSmall x)+flag (p.stopped x)+flag (p.fail x))
    (fun x _ => by
      unfold erase
      have := either (p.oldSmall x) (p.newSmall x)
      have := either (p.oldSmall x || p.newSmall x) (p.stopped x)
      have := either (p.oldSmall x || p.newSmall x || p.stopped x) (p.fail x)
      grind)
  rw [L.add,L.add,L.add] at h
  have o : L.mean (fun x => flag (p.oldSmall x)) ≤ (p.B:Rat)*p.δ :=
    small_leaves _ _ _ p.fewOld p.old_nn
  have n : L.mean (fun x => flag (p.newSmall x)) ≤ (p.B:Rat)*p.ρ :=
    small_leaves _ _ _ p.fewFresh p.new_nn
  have t : L.mean (fun x => flag (p.fail x)) ≤ p.paths.budget := p.paths.bound _ p.single
  have s : L.mean (fun x => flag (p.stopped x)) ≤ p.stopping := p.stop_bound
  exact Rat.le_trans h (by grind)

theorem bound :
    (compile p.fresh p.xs p.pos).trees.mean p.removed ≤ (p.B:Rat)*p.ρ + p.extra := by
  let L := (compile p.fresh p.xs p.pos).trees
  have h := mono L (f:=p.removed) (g:=fun T =>
    T.mean (fun x => flag (p.erase x)) + flag (p.reject T)) (by
      intro T _
      have z := mono T (f:=fun _ => 0) (g:=fun x => flag (p.erase x))
        (fun x _ => flag_nonneg _)
      rw [T.constant] at z
      exact (show ∀ (b : Bool) (x : Rat), 0 ≤ x → (if b then 1 else x) ≤ x+flag b from by
        intro b x hx
        cases b <;> simp [flag] <;> grind) _ _ z)
  rw [L.add] at h
  have b : L.mean (fun T => flag (p.reject T)) ≤ p.discard.budget := p.discard.bound _ p.failures
  unfold extra
  have := p.path_bound
  unfold L at *
  grind

end Pruning
end EH26.Registers
