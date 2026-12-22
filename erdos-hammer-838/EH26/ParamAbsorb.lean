module

public import EH26.ParamGain

/-! Rescale all ordinary charges by a fixed constant and absorb the
two-bit enclosure by changing only the supplement and clock constant. -/

@[expose] public section
namespace EH26.Param
open Cells.Grid EH25.Geo

theorem log_square : Eventually fun d => (loglog d:Rat)^2 ≤ logL d := by
  have a (x : Nat) (h : 6 ≤ x) : (x+2)^2 ≤ 2^x := by
    induction h with
    | refl => decide
    | @step x hx ih =>
      have u := Nat.mul_le_mul_right x hx
      rw [Nat.pow_succ 2]
      rw [Nat.pow_two] at ih ⊢
      grind
  apply (grows (2^6)).map
  intro d h
  rw [← Rat.natCast_pow,Rat.natCast_le_natCast]
  exact Nat.le_trans (a _ (Geo.log_large h.2.1))
    (Nat.log2_self_le (by unfold logL; omega))

theorem grid_product (B : Nat) :
    Eventually fun d => (largest B d:Rat)^2*logL d ≤ d := by
  obtain ⟨D,h⟩ := margin 0 0 0 B 0
  refine ⟨D+1,fun d hd => ?_⟩
  have e := h d (by omega)
  rw [Nat.zero_add] at e
  have s : Cells.Scale.scale 0 0 0 d ≤ d.log2 := Nat.div_le_self ..
  have b := Nat.le_trans (vector_bound B d)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_trans e s))
      (Nat.log2_self_le (by omega)))
  have p : logL d ≤ active d := by
    simpa only [Nat.pow_one] using! Nat.pow_le_pow_right
      (show 0 < logL d by unfold logL; omega) (show 1 ≤ 9 by decide)
  have a := Nat.mul_le_mul_right (largest B d) p
  have u := Nat.mul_le_mul_right (largest B d) (show 1 ≤ logL d by unfold logL; omega)
  rw [Nat.one_mul] at u
  have l : logL d*largest B d ≤ 2*active d*largest B d+1 := by rw [Nat.mul_assoc]; omega
  dsimp only
  rw [← Rat.natCast_pow,← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_trans (by
    rw [vectors,Nat.pow_two,Nat.pow_two,Nat.mul_comm _ (logL d),← Nat.mul_assoc]
    exact Nat.mul_le_mul l (Nat.le_trans u l)) b)

theorem absorb (B C : Nat) : ∃ C' ≥ C, ∃ D : Nat, ∀ d ≥ D, ∀ q ≤ d,
    10*gain B C q d + 2 ≤ gain B C' q d := by
  let V := 1+256*B+multiplier B
  refine ⟨10*(V+C)+2,by omega,?_⟩
  apply (((grid_ready B).and log_square).and (grid_product B)).map
  intro d t q h
  obtain ⟨⟨⟨pd,g⟩,l⟩,w⟩ := t
  have p := Rat.pow_pos (n:=2) (vpos d)
  have o : (largest B d:Rat)^2 ≤ (d:Rat)/logL d := by
    apply Rat.le_of_mul_le_mul_right _ (lpos d)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (lpos d))]
    exact w
  have c := sparse_gain B h
  have a := Rat.mul_le_mul_of_nonneg_left (trunc_bound B pd h g) (Rat.natCast_nonneg (a:=d))
  let y := (d:Rat)/logL d
  have b : 1/heavy B d + sparse B q d*letter q + (d:Rat)*trunc B q d ≤ (V:Rat)*y := by
    rw [heavy_count]
    unfold V y
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat,Rat.div_def] at c a o ⊢
    grind
  have n : 0 ≤ 1/heavy B d + sparse B q d*letter q + (d:Rat)*trunc B q d := by
    have v := Rat.mul_nonneg (sparse_nn B q d) (Rat.natCast_nonneg (a:=letter q))
    have x := div_nn (show (0:Rat) ≤ 1 by decide) (heavy_bounds B d).1
    have j := div_nn (Rat.mul_nonneg (show (0:Rat) ≤ 4 by decide)
      (Rat.natCast_nonneg (a:=d))) (density_pos d)
    exact Rat.add_nonneg (Rat.add_nonneg x v) (Rat.mul_nonneg Rat.natCast_nonneg
      (div_nn (Rat.add_nonneg (Rat.add_nonneg x (sparse_nn B q d)) j)
        (Rat.natCast_pos.mpr (cutoff_pos pd))))
  have v : y*(loglog d:Rat)^2 ≤ d := by
    have f := Rat.mul_le_mul_of_nonneg_left l
      (div_nn (Rat.natCast_nonneg (a:=d)) (lpos d))
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt (lpos d))] at f
  have r := Rat.mul_le_mul_of_nonneg_left v (Rat.natCast_nonneg (a:=V))
  have z : 1 ≤ (logL d:Rat) := Rat.natCast_le_natCast.mpr (show 1 ≤ logL d by unfold logL; omega)
  have nn := Rat.mul_nonneg (Rat.natCast_nonneg (a:=V)) (Rat.natCast_nonneg (a:=logL d))
  have hy : (V:Rat)*y ≤ (V:Rat)*d/(loglog d:Rat)^2 := by
    apply Rat.le_of_mul_le_mul_right _ p
    rw [Rat.div_mul_cancel (Rat.ne_of_gt p),Rat.mul_assoc]
    exact r
  have f := div_nn (Rat.natCast_nonneg (a:=d)) p
  rw [gain,gain]
  simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat,Rat.div_def] at hy f ⊢
  grind

end EH26.Param
