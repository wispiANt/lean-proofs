module

public import EH26.CellsGrowth

/-! The loss from fixing the ordinary vector leaves arbitrarily many
bits of decay, even at the integer grid sizes of CellsGrowth. -/

@[expose] public section
namespace EH26.Cells.Grid
open Geo Geo.Words.Game.Marker

theorem margin (K b n B t : Nat) : ∃ L₀, ∀ L ≥ L₀,
    t + coefficient B*(loglog L)^10 ≤ Scale.scale K b n L := by
  let d := Scale.divisor K b n
  let a := (t+coefficient B)*d
  refine ⟨2^(2^(2^(a+40))),fun L h => ?_⟩
  have p : 2^(2^(a+40)) ≤ L.log2 := log_large h
  have z := polynomial a _ p
  have big : 2 ≤ L.log2 := Nat.le_trans
    (show 2^1 ≤ 2^(2^(a+40)) from Nat.pow_le_pow_right (by decide) (Nat.pow_pos (by decide))) p
  have u := Nat.mul_le_mul_left a (Nat.pow_le_pow_left (loglog_le L big) 10)
  apply (Nat.le_div_iff_mul_le (show 0 < d by unfold d Scale.divisor; omega)).mpr
  apply Nat.le_trans _ (Nat.le_trans u z)
  have hl : 1 ≤ (loglog L)^10 := Nat.pow_pos (by unfold loglog; omega)
  have v := Nat.mul_le_mul_left t hl
  unfold a
  rw [Nat.mul_right_comm (t+coefficient B),Nat.add_mul t (coefficient B)]
  exact Nat.mul_le_mul_right d (Nat.add_le_add_right (by omega) _)

theorem decay (K b n B t : Nat) :
    ∃ L₀, ∀ L ≥ L₀, ∀ N ≤ vectors B L,
      (N:Rat)*precision (Scale.scale K b n L) ≤ precision t := by
  obtain ⟨L₀,h⟩ := margin K b n B t
  refine ⟨L₀,fun L big N small => ?_⟩
  have u := Rat.natCast_le_natCast.mpr (Nat.le_trans small (vector_bound B L))
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right u (precision_range _).1)
    (Scale.discount (h L big))

theorem eventual (K b n B t : Nat) :
    ∃ L₀, ∀ L ≥ L₀,
      0 < L ∧ 0 < Scale.scale K b n L ∧ K ≤ Scale.scale K b n L ∧
      (volume (Scale.width K b (Scale.scale K b n L)) n)^(100*(b+1)) ≤ L ∧
      precision (Scale.scale K b n L) ≤ precision t ∧
      ∀ N ≤ vectors B L, (N:Rat)*precision (Scale.scale K b n L) ≤ precision t := by
  obtain ⟨L₀,h⟩ := decay K b n B t
  refine ⟨L₀+2^((K+t+1)*Scale.divisor K b n),fun L big => ?_⟩
  have p := Nat.pow_pos (n:=(K+t+1)*Scale.divisor K b n) (show 0 < 2 by decide)
  have u := Scale.large K b n (K+t+1) L (by omega)
  exact ⟨by omega,by omega,by omega,Scale.budget _ _ _ _ (by omega),
    Scale.antitone (by omega),h L (by omega)⟩

end EH26.Cells.Grid
