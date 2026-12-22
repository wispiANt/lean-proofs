module

public import EH26.ExtractClasses

/-! Relative mass after pruning bounds total variation for each fixed
partition. The finite series precision can be chosen before the mass
cutoff, independently of how many slots will be used. -/

@[expose] public section
namespace EH26.Extract
open Erdos838.Core EH25.Opt

/-- Laws of corresponding blocks. Zero coordinates can be padded out.
For a full discard take δ = 1 and a deterministic new observation. -/
structure Pruning (δ : Rat) where
  blocks : List Nat
  old : Nat → Rat
  new : Nat → Rat
  old_range : ∀ i ∈ blocks, 0 ≤ old i ∧ old i ≤ 1
  new_range : ∀ i ∈ blocks, 0 ≤ new i ∧ new i ≤ 1
  old_sum : total blocks old = 1
  new_sum : total blocks new = 1
  survive : ∀ i ∈ blocks, (1-δ)*new i ≤ old i

namespace Pruning
variable {δ : Rat} (p : Pruning δ)

theorem tv (h : 0 ≤ δ) :
    TV p.blocks p.old p.new ≤ δ ∧ TV p.blocks p.new p.old ≤ δ := by
  have a := total_le p.blocks (fun i => pos (p.new i - p.old i)) (fun i => δ*p.new i) (by
    intro i hi
    have := p.survive i hi
    have := Rat.mul_nonneg h (p.new_range i hi).1
    dsimp only [pos]; split <;> grind)
  rw [total_mul,p.new_sum,Rat.mul_one] at a
  have b := total_le p.blocks (fun i => pos (p.old i - p.new i))
      (fun i => p.old i - p.new i + pos (p.new i - p.old i)) (by
    intro i _
    dsimp only [pos]
    split <;> split <;> grind)
  rw [total_add,total_sub,p.new_sum,p.old_sum] at b
  exact ⟨a,Rat.le_trans b (by grind)⟩

def change (m : Nat) :=
  entropy p.blocks (atom m) p.new - entropy p.blocks (atom m) p.old

theorem loss (h : 0 ≤ δ) {m : Nat} (hm : 0 < m) :
    - (δ*(4*(m:Rat)+2)) ≤ p.change m ∧ p.change m ≤ δ*(4*(m:Rat)+2) := by
  have bound := atom_bound m hm _ Rat.le_refl
  have pos : 0 ≤ 4*(m:Rat) := Rat.mul_nonneg (by decide) Rat.natCast_nonneg
  have aux : (p.blocks.length:Rat) * 0 ≤ 2*δ := by grind
  have a := entropy_change _ _ _ bound pos p.old_range p.new_range
    (p.old_sum.trans p.new_sum.symm) (p.tv h).1 aux
  have b := entropy_change _ _ _ bound pos p.new_range p.old_range
    (p.new_sum.trans p.old_sum.symm) (p.tv h).2 aux
  unfold change
  grind
end Pruning

def penalty (m : Nat) : Rat := 2*(4*(m:Rat)+2)

theorem penalty_pos (m : Nat) : 0 ≤ penalty m := by
  have := Rat.natCast_nonneg (a:=m)
  unfold penalty; grind

/-- For each suffix use the two boundary partitions, regardless of
how many interior slot boundaries there are. -/
structure History {k : Nat} (P : Population k) (m : Nat) where
  removed : P.T → Rat
  nonneg : ∀ t, 0 ≤ removed t
  pre : Nat → P.T → Rat
  boundaries : ∀ j < k, ∀ t, ∃ a b : Pruning (removed t),
    a.blocks.length ≤ cap k ∧ b.blocks.length ≤ cap k ∧
    P.mask (stat k m j) t - pre j t = a.change m - b.change m

namespace History
variable {k m : Nat} {P : Population k} (h : History P m)

def initial (j : Nat) := P.scale * P.c.law.mean (h.pre j)
def risk (p : Nat) := penalty p * P.c.law.mean h.removed

theorem risk_nn (p : Nat) : 0 ≤ h.risk p := by
  apply Rat.mul_nonneg (penalty_pos p)
  have e : P.c.law.mean (fun _ => 0) ≤ P.c.law.mean h.removed :=
    EH25.Geo.empirical_mono _ _ _ _ (fun t _ => h.nonneg t)
  rwa [P.c.law.constant] at e

end History
end EH26.Extract
