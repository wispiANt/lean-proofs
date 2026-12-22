module

public import EH26.ObserveControl

/-! Uniform start on the retained minimizer. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}

open EH25.Opt (cap mBase)

theorem positive (F : Frame k d) : 0 < F.pts.length := by
  have m : 256 ≤ mBase k := Nat.le_max_left ..
  have a := F.small
  have b := F.large
  have c : 1 ≤ F.q*mBase k*mBase k := Nat.mul_pos (Nat.mul_pos F.many (by omega)) (by omega)
  have e := Nat.mul_le_mul_left d m
  by_cases t : F.pts.length = 0
  · rw [t,show (0:Nat).log2 = 0 by decide,Nat.zero_mul] at b
    omega
  omega

def uniform (F : Frame k d) : Posterior F where
  xs := F.pts
  sub := List.Sublist.refl _
  μ _ := (F.pts.length:Rat)⁻¹
  pos _ _ := Rat.inv_pos.mpr (Rat.natCast_pos.mpr (positive F))
  normal := by
    rw [total_const,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (positive F)))]

theorem energy_start (S : Source k d) : energy (uniform S.F) ≤ d := by
  apply Posterior.bound
  intro x hx
  apply Potential.upper ((uniform S.F).pos x hx)
  have p := Rat.natCast_pos.mpr (positive S.F)
  have a : S.F.pts.length ≤ 2^d := by have := S.labels; omega
  have b := Rat.natCast_le_natCast.mpr a
  rw [Rat.natCast_pow,Rat.natCast_ofNat] at b
  have e := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt (Rat.inv_pos.mpr p))
  rwa [Rat.mul_inv_cancel _ (Rat.ne_of_gt p)] at e

theorem determined (P : Posterior F) {j} (h : Occurs (Stage.plain P id).law j) :
    ((Stage.plain P id).after j).xs.length ≤ 1 := by
  obtain ⟨a,m,rfl⟩ := (in_image ..).mp h
  rw [Stage.next _ m]
  apply Geo.cover (F.valid.sub ((ask P id).update a).sub).order.nd (ys:=[a])
  intro y hy
  exact List.mem_singleton.mpr ((((ask P id).mem m).mp hy).2)

end EH26.Observe
