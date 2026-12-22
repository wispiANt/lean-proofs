module

public import EH26.RegisterEnumerate
public import EH26.RegisterPaths

/-! Disintegrating an empirical law by a finite class tag. The type of
a tree in a class contains exactly its support, and the list may still
contain repeated occurrences. -/

@[expose] public section
namespace EH26.Registers
open Erdos838.Core Erdos838.Extraction EH25.Geo
variable {I Y : Type} [DecidableEq I]

structure Partition (I Y : Type) [DecidableEq I] (L : Law I) where
  ts : List Y
  pos : 0 < ts.length
  tag : Y → I
  mass : ∀ f : I → Rat, (empirical ts pos).mean (f ∘ tag) = L.mean f
  full : ∀ i, 0 < L.mean (fun j => if j = i then 1 else 0)

namespace Partition
variable {L : Law I} (u : Partition I Y L)

def fiber (i : I) := part u.ts u.tag i

def T (i : I) := { t : Y // t ∈ u.fiber i }

def trees (i : I) : List (u.T i) := (u.fiber i).attach

theorem support (i : I) (t : u.T i) : t ∈ u.trees i := List.mem_attach _ _

theorem positive (i : I) : 0 < (u.trees i).length := by
  have h := u.full i
  rw [← u.mass,empirical_mean] at h
  change 0 < (u.ts.length:Rat)⁻¹ * freq u.ts u.tag i at h
  rw [freq_len] at h
  unfold trees fiber
  erw [List.length_attach]
  by_cases e : (part u.ts u.tag i).length = 0
  · rw [e,Rat.natCast_ofNat,Rat.mul_zero] at h
    exact False.elim (Rat.lt_irrefl h)
  · omega

def law (i : I) := empirical (u.trees i) (u.positive i)

theorem conditional (f : Y → Rat) (i : I) :
    freq u.ts u.tag i * (u.law i).mean (fun t => f t.val) = total (u.fiber i) f := by
  have e : freq u.ts u.tag i = (u.trees i).length := by
    erw [freq_len,trees,List.length_attach]
    rfl
  have w : (u.trees i).map Subtype.val = u.fiber i := by simp [trees]
  rw [law,empirical_mean,e,← Rat.mul_assoc,Rat.mul_inv_cancel _
    (Rat.ne_of_gt (Rat.natCast_pos.mpr (u.positive i))),Rat.one_mul]
  erw [← mapped (u.trees i) Subtype.val f,w]

theorem mixture (f : Y → Rat) :
    L.mean (fun i => (u.law i).mean (fun t => f t.val)) = (empirical u.ts u.pos).mean f := by
  obtain ⟨is,nd,cover⟩ := alphabet u.ts u.tag
  rw [← u.mass,empirical_mean,empirical_mean]
  unfold Function.comp
  rw [EH25.Opt.Log.group u.ts is u.tag nd cover (fun i => (u.law i).mean (fun t => f t.val))]
  simp only [u.conditional,fiber]
  rw [total_part u.ts is u.tag nd cover]

end Partition

namespace Account
variable {X : Type} (a : Account X I)

theorem full (positive : ∀ i, 0 < a.weight i) (i : I) :
    0 < a.law.mean (fun j => if j = i then 1 else 0) := by
  rw [law,empirical_mean,mapped,List.length_map]
  exact Rat.mul_pos (Rat.inv_pos.mpr (Rat.natCast_pos.mpr a.pos)) (positive i)

end Account

end EH26.Registers
