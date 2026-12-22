module

public import EH26.ParamGroups

/-! Fix collision slack, groups and slot widths independently of the
dyadic exponent. The source geometry supplies the needed scale bound. -/

@[expose] public section
namespace EH26.Param
open EH25.Opt Extract

def inverseScale (k : Nat) := 16*mBase k*mBase k

variable {k n B G Z d A m q : Nat} {ρ e : Rat}

theorem source_bounds (S : Band.Source k d) :
    d ≤ S.F.q * inverseScale k ∧ S.F.q ≤ d := by
  have a := S.linear
  have b := S.F.small
  have c := Nat.le_max_left 256 (4*k)
  change 256 ≤ mBase k at c
  have u := Nat.mul_le_mul_left S.F.q (show 2 ≤ mBase k by omega)
  have v := Nat.le_mul_of_pos_right (S.F.q*mBase k) (show 0 < mBase k by omega)
  unfold inverseScale
  exact ⟨by grind,by omega⟩

theorem source_large (k G : Nat) :
    Eventually fun d => ∀ S : Band.Source k d, G ≤ S.F.q := by
  refine ⟨G*inverseScale k,fun d hd S => ?_⟩
  have p : 0 < mBase k := by unfold mBase; omega
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hd (source_bounds S).1)
    (Nat.mul_pos (Nat.mul_pos (by decide) p) p)

theorem source_scale (S : Band.Source k d) {x : Rat}
    (pd : 0 < d) (eq : x*d = S.F.q) : 1 ≤ x*inverseScale k := by
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr pd)
  have a := Rat.natCast_le_natCast.mpr (source_bounds S).1
  rw [Rat.natCast_mul,← eq] at a
  grind

structure Choice (k n B : Nat) (ρ e : Rat) (G Z : Nat) : Prop where
  pos : 0 < e
  groups : 0 < G
  slots : 0 < Z
  rate : 2*(n:Rat)*n*((B:Rat)*(4*e)) ≤ 1
  spread : 2 ≤ (G:Rat)*e
  thin : 2*(unit k/(Z:Rat))*inverseScale k ≤ ρ*e

theorem choose (k n B : Nat) (h : 0 < ρ) :
    ∃ e : Rat, ∃ G Z : Nat, Choice k n B ρ e G Z := by
  obtain ⟨t,u⟩ := Cells.small_precision (2*(n:Rat)*n*B*4) 1 (by decide)
  let e := Geo.Words.Game.Marker.precision t
  have p : 0 < e := Rat.inv_pos.mpr (Cells.Scale.pos t)
  obtain ⟨G,_,pg,g⟩ := Log.huge e 2 p 0
  obtain ⟨Z,_,pz,z⟩ := Log.huge _ (2*unit k*inverseScale k) (Rat.mul_pos h p) 0
  refine ⟨e,G,Z,p,pg,pz,?_,Rat.le_of_lt g,?_⟩
  · unfold e; grind
  · apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr pz)
    have u := Rat.div_mul_cancel (a:=unit k) (Rat.ne_of_gt (Rat.natCast_pos.mpr pz))
    have v := congrArg (fun x : Rat => 2*x*inverseScale k) u
    grind

theorem choose_tolerance (hk : 8 ≤ k) (hZ : 0 < Z) :
    ∃ ε : Rat, 0 < ε ∧ ε ≤ tol k ∧ ε ≤ unit k/(Z:Rat) := by
  have a := tol_pos hk
  have b := quotient_pos (unit_bounds hk).1 (Rat.natCast_pos.mpr hZ)
  by_cases h : tol k ≤ unit k/(Z:Rat)
  · exact ⟨_,a,Rat.le_refl,h⟩
  · exact ⟨_,b,Rat.le_of_lt (Rat.not_le.mp h),Rat.le_refl⟩

theorem series_choice (A : Nat) (h : 0 < ρ) (p : 0 < e) :
    Eventually fun m => (A:Rat)*radius m ≤ ρ*e := by
  obtain ⟨N,_,_,t⟩ := Log.huge _ ((A:Rat)*10) (Rat.mul_pos h p) 0
  refine ⟨N,fun m hm => ?_⟩
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (Nat.succ_pos m))
  dsimp only [radius]
  rw [Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt
    (Rat.natCast_pos.mpr (Nat.succ_pos m))),Rat.mul_comm (ρ*e)]
  exact Rat.le_trans (Rat.le_of_lt t)
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (show N ≤ m+1 by omega))
      (Rat.le_of_lt (Rat.mul_pos h p)))

end EH26.Param
