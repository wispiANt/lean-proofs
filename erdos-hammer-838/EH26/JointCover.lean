module

public import EH26.JointGrid

/-! A completeness condition only on the lower envelope of
large-k products having entropy tending to one.  The proof uses the
existing coverage criteria as sufficient special cases. -/

@[expose] public section
namespace EH26.Joint
open EH25.Opt Erdos838.Core EH26.Geo.Words.Game EH26.Cofinal

def step (k : Nat) : Rat := 4/(k:Rat)
def scale (k : Nat) : Rat := 1 - 5*step k

theorem step_pos {k : Nat} (hk : 100 ≤ k) : 0 < step k :=
  Rat.mul_pos (by decide) (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega)))

theorem scale_floor {k : Nat} (hk : 100 ≤ k) : 4/5 ≤ scale k := by
  have h := Rat.natCast_le_natCast.mpr hk
  have p : 0 < (k:Rat) := Rat.natCast_pos.mpr (by omega)
  have a := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (step_pos hk))
  have e : step k * k = 4 := Rat.div_mul_cancel (Rat.ne_of_gt p)
  rw [Rat.natCast_ofNat] at a
  unfold scale
  grind

def Full (z : Rat) :=
  Tail.Eventually fun k => ∃ a ∈ Family.all k, Marked a ∧ Price a z (scale k)

/-- Only upper prices above a common, eventually feasible strict price
need ever have a certificate. No family has to be reproduced. -/
def Access (test : Test) :=
  ∀ y, y ≤ 1/2 → (∃ z, 0 < z ∧ z < y ∧ Full z) → Bound (Found test) y

variable {test : Test} {x y z : Rat}

theorem increase {a : Family} {s : Rat} (price : Price a z s) (hs : 0 ≤ s) (h : z ≤ y) :
    Price a y s := by
  obtain ⟨p,d,l,i,j,hi,v,b⟩ := price
  have c := Rat.mul_le_mul_of_nonneg_right h (Rat.pow_nonneg (n:=2)
    hs)
  have u := Rat.mul_le_mul_of_nonneg_right c (Rat.natCast_nonneg (a:=i))
  have w := Rat.mul_le_mul_of_nonneg_right u (Rat.natCast_nonneg (a:=(a.menu.exactN p).d))
  exact ⟨p,d,l,i,j,hi,by grind,b⟩

theorem of_frequent (h : Frequent test) : Access test := by
  rintro y capY ⟨z,pz,lt,K,event⟩
  obtain ⟨k,hk,accept⟩ := h (K+100)
  obtain ⟨a,m,w,price⟩ := event k (by omega)
  have s := scale_floor (k:=k) (by omega)
  have sp : 0 < scale k := by grind
  have check (b : Family) (hb : b ∈ Speed.families Speed.screened k)
      (win : Marked b) (pay : Price b z (scale k)) : Found test b :=
    ⟨by rw [(Speed.families_iff.mp hb).1]; exact hb,
     accept _ hb win ⟨z,_,pz,by grind,s,pay⟩⟩
  obtain ⟨b,bm,bw,q⟩ := screened (by omega) sp check m w price
  obtain ⟨p,hp,l,u⟩ := increase q (Rat.le_of_lt sp) (Rat.le_of_lt lt)
  exact ⟨by grind,k,by omega,b,bm,bw,p,hp,_,sp,l,u⟩

end EH26.Joint
