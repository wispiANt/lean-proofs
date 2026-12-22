module

public import EH26.SlackCounts

/-! Multiply all side fees before extracting bits, including
the label-dependent component of inactive channel widths. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}

open Potential
variable {X : Type} {C : Nat}

namespace Ledger
variable (M : Machine F X)
def rest (s : State F X) (x : Point) : List Nat → Rat
  | [] => 1
  | j::js => rest (M.step s j) x js * tax (M.turn s) j x

def U (s : State F X) (z : Trace) := rest M s z.2 z.1

def g (s : State F X) (z : Trace) := bits (U M s z)

theorem range {s : State F X} {n z} (h : Occurs (M.run s n) z) :
    0 < U M s z ∧ U M s z ≤ 1 := by
  induction n generalizing s z with
  | zero => rw [U,(M.leaf h).1,rest]; exact ⟨by decide,Rat.le_refl⟩
  | succ n ih =>
    obtain ⟨j,hj,w,hw,rfl⟩ := M.decomp h
    obtain ⟨p,r⟩ := ih hw
    obtain ⟨a,b⟩ := tax_range (M.turn s) hj (M.valid hw).2
    exact ⟨Rat.mul_pos p a,by simpa only [Rat.one_mul] using! mul_le r b (Rat.le_of_lt a) (by decide)⟩

theorem encloses {s : State F X} {n z} (h : Occurs (M.run s n) z) :
    Box (U M s z) (g M s z) 2 := (box (range M h).1 (range M h).2).1

theorem estimate (s : State F X) (n : Nat) :
    (M.run s n).mean (fun z => value (U M s z)) ≤
      2*M.meter s (fun b => due (M.turn b)) n := by
  induction n generalizing s with
  | zero =>
    rw [Machine.meter,Rat.mul_zero,← (M.run s 0).constant 0]
    apply Registers.mono
    intro z hz
    rw [U,(M.leaf hz).1,rest,short (by decide) Rat.le_refl (by grind)]
    grind
  | succ n ih =>
    rw [M.fold,Machine.meter,due,← Law.add,← Law.scale]
    apply Registers.mono
    intro j hj
    let L := M.run (M.step s j) n
    let p := tax (M.turn s) j
    have v : L.mean (fun z => value (U M s (Machine.cons j z))) ≤
        L.mean (fun z => value (U M (M.step s j) z) + 2*value (p z.2)) := by
      apply Registers.mono
      intro z hz
      have u := range M hz
      have b := tax_range (M.turn s) hj (M.valid hz).2
      exact (product u.1 u.2 b.1 b.2).2
    unfold L at v
    rw [Law.add,Law.scale,M.marginal _ _ (fun x => value (p x))] at v
    have := ih (M.step s j)
    change 2 * ((M.step s j).1.avg (fun x => value (p x)) + _) ≥ _
    unfold p at v ⊢
    grind

theorem bound (s : State F X) (n : Nat) :
    (M.run s n).mean (fun z => (g M s z:Rat)) ≤ 2*M.meter s (fun b => due (M.turn b)) n :=
  Rat.le_trans (Registers.mono _ fun _ hz => (box (range M hz).1 (range M hz).2).2)
    (estimate M s n)

theorem formula (s : State F X) (x : Point) (l : List Nat) :
    rest M s x l = prod (List.range l.length)
      (fun i => tax (M.turn (M.follow s (l.take i))) (l[i]?.getD 0) x) := by
  induction l generalizing s with
  | nil => rfl
  | cons j l ih =>
    rw [rest,ih,List.length_cons,List.range_succ_eq_map,prod,prod_map,Rat.mul_comm]
    rfl

end Ledger
end EH26.Slack
