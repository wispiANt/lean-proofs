module

public import EH25.OptDovetail
public import EH26.Growth
public import EH26.Iteration

/-! Transfer the enclosure for g to the original rational planar convex count f. -/

@[expose] public section
namespace EH26.Splice
open EH26.Geo EH26.Tail EH25.Opt Erdos838 Erdos838.Core

theorem scaled {n k : Nat} (pn : 2 ≤ n) (hk : 2 ≤ k)
    (dk : k ≤ n.log2) (hd : 9 ≤ n.log2) (step : Step k n.log2)
    {ε : Rat} (he : 16 < (k:Rat)*ε) :
    normalized f n ≤ Geo.scale n ∧ Geo.scale n < normalized f n + ε := by
  have u := Rat.natCast_le_natCast.mpr (discrete hk dk pn hd step)
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_pow] at u
  have v := Rat.natCast_le_natCast.mpr (log_mono (f_le_g n))
  have p : 0 < (n.log2:Rat)^2 := Rat.pow_pos (log_pos pn)
  have pk : 0 < (k:Rat) := Rat.natCast_pos.mpr (by omega)
  have a : normalized f n * (n.log2:Rat)^2 = ((f n).log2:Rat) :=
    Rat.div_mul_cancel (Rat.ne_of_gt p)
  have b : Geo.scale n * (n.log2:Rat)^2 = ((g n).log2:Rat) :=
    Rat.div_mul_cancel (Rat.ne_of_gt p)
  refine ⟨Rat.le_of_mul_le_mul_right (by rw [a,b]; exact v) p,?_⟩
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt p)
  rw [b,Rat.add_mul,a]
  have m := Rat.mul_lt_mul_of_pos_right he p
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt pk)
  grind

theorem gap (s : Local) {ε : Rat} (p : 0 < ε) :
    Eventually (fun n => normalized f n ≤ Geo.scale n ∧ Geo.scale n < normalized f n + ε) := by
  obtain ⟨k,hk,_,he⟩ := EH25.Opt.Log.huge ε 16 p 2
  obtain ⟨D,h⟩ := s k hk
  refine ⟨2^(D+k+9),fun n hn => ?_⟩
  have t := log_large hn
  have u := Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ D+k+9 by omega)
  exact scaled (Nat.le_trans u hn) hk (by omega) (by omega) (h _ (by omega)) he

end EH26.Splice
