module

public import EH26.LawsSurvive

/-! The old and new distributions at each boundary, on one alphabet.
A rejected tree uses a deterministic surviving observation. -/

@[expose] public section
namespace EH26.Laws
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process
open EH25.Opt.Log
variable {X : Type} {k d : Nat}

theorem sums (xs : List X) (a : X → Nat) (pos : 0 < xs.length) (n : Nat)
    (h : ∀ x ∈ xs, a x < n) : total (List.range n) (law xs a) = 1 := by
  unfold law
  simp only [Rat.div_def,total_right]
  have e : total (List.range n) (freq xs a) = xs.length := by
    unfold freq
    rw [merge_total _ _ _ _ List.nodup_range
      (fun x hx => List.mem_range.mpr (h x hx)),total_const,Rat.mul_one]
  rw [e,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr pos))]

def changed {T : Law X} {xs : List X} (h : Counted T xs id) (p : Pruning X)
    (a : X → Nat) (n : Nat) (u : ∀ x ∈ xs, a x < n) : Extract.Pruning (p.removed T) where
  blocks := List.range n
  old := law xs a
  new := law (reported p T xs) a
  old_range j _ := law_range _ _ h.positive j
  new_range j _ := law_range _ _ (report_pos h p) j
  old_sum := sums _ _ h.positive n u
  new_sum := sums _ _ (report_pos h p) n (fun x hx => u x ((report_sub p T xs).subset hx))
  survive j _ := report_law h p a j

namespace Source.Cohort
variable {s : Source X k d} {w : s.Sample} (z : s.Cohort w) (i : s.Class w)

def oldH (m a : Nat) (t : z.u.T i) :=
  H (z.rows i t) (List.range (EH25.Opt.cap k)) (z.name i a t) m

def newH (p : Pruning (Grid X)) (m a : Nat) (t : z.u.T i) :=
  H (reported p (z.tree i t) (z.rows i t)) (List.range (EH25.Opt.cap k)) (z.name i a t) m

theorem change (p : Pruning (Grid X)) (m a b : Nat) (t : z.u.T i) :
    ∃ A B : Extract.Pruning (p.removed (z.tree i t)),
      A.blocks.length ≤ EH25.Opt.cap k ∧ B.blocks.length ≤ EH25.Opt.cap k ∧
      z.newH i p m a t - z.newH i p m b t - (z.oldH i m a t - z.oldH i m b t) =
      A.change m - B.change m := by
  let c (j) := changed (z.counted i t) p _ _ (z.small i j t)
  refine ⟨c a,c b,by simp [c,changed],by simp [c,changed],?_⟩
  change _ = (z.newH i p m a t - z.oldH i m a t) - (z.newH i p m b t - z.oldH i m b t)
  grind

end Source.Cohort
end EH26.Laws
