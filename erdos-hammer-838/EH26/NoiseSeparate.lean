module

public import EH26.NoiseOrder

/-! An earlier disagreement has a selected witness in a different band.
Same-band disagreements are excluded by the original support property. -/

@[expose] public section
noncomputable section
namespace EH26.Noise.Run
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe Param
open scoped Classical
variable {X : Type} {k d T : Nat} {F : Frame k d} (R : Run F X T)

theorem separates {a : List Nat} {i} (hi : i ∈ R.S.chosen a)
    {x y} (hx : x ∈ R.xs) (hy : y ∈ R.xs) (h : (R.event a i).base y = (R.event a i).base x)
    (lt : (R.event a i).cell y < (R.event a i).cell x)
    (ne : R.earlier a i x ≠ R.earlier a i y) :
    ∃ j ∈ List.range R.bits.count, 1 ≤ R.signed a i j x - R.signed a i j y := by
  obtain ⟨m,hit⟩ := List.mem_filter.mp hi
  have choose : ∃ t ∈ R.S.prev i (Laws.pick a), R.S.cell t x.1 ≠ R.S.cell t y.1 := by
    apply Classical.byContradiction
    intro e
    apply ne
    apply List.map_congr_left
    intro t ht
    exact Classical.byContradiction fun n => e ⟨t,ht,n⟩
  obtain ⟨t,ht,nt⟩ := choose
  obtain ⟨tm,tl,tp⟩ := R.S.prev_mem.mp ht
  have diff : R.S.band t ≠ R.S.band i := by
    intro b
    exact nt (R.S.same_cells R.w m hx hy ((R.S.base_eq R.w hx hy _ _).mp h.symm)
      (Ne.symm (Nat.ne_of_lt lt)) (R.S.prev_mem.mpr ⟨tm,tl,decide_eq_true b⟩))
  have e := (R.same hx hy h.symm).1
  have le : t/F.q ≤ i/F.q := Nat.div_le_div_right (Nat.le_of_lt tl)
  have f := Machine.shrink (z:=x.1) (w:=y.1) le e
  have ai : i%F.q = R.active (i/F.q) x := R.active_of_diff e (Ne.symm (Nat.ne_of_lt lt))
  have at' : t%F.q = R.active (t/F.q) x := R.active_of_diff f nt
  obtain ⟨j,hj,s,v⟩ := R.detect (R.time tm) hx hy f nt
  refine ⟨_,hj,(R.jump m hx hy h lt j).2 (by rw [s]; exact le) ?_ v⟩
  unfold pay
  rw [s,← ai,← at']
  have valid : t%F.q < F.q ∧ i%F.q < F.q ∧ t%F.q ≠ i%F.q :=
    ⟨R.S.valid _ tm,R.S.valid _ m,diff⟩
  change (decide _ && (decide _ && (Laws.pick a (R.S.band t) && Laws.pick a (R.S.band i)))) = true
  rw [tp,hit,decide_eq_true valid]; simp

theorem local_bound {a : List Nat} {i} (hi : i ∈ R.S.chosen a)
    {m : Nat} (size : (T+1)^2 ≤ m) :
    total R.xs (variation R.xs (R.event a i) m) ≤
      6 * total (List.range R.bits.count) (fun j => total R.xs (R.debit a i j)) := by
  have e := (List.mem_filter.mp hi).1
  apply Rat.le_trans (Noise.union R.xs (R.event a i) (R.earlier a i)
    (fun x hx => Nat.lt_of_lt_of_le (R.small a i x hx) size) (fun _ hx => R.erase a e hx)
    (List.range R.bits.count) (R.signed a i)
    (fun _ hx _ hy h l j _ => (R.jump e hx hy h l j).1)
    (fun _ hx _ hy h l => R.separates hi hx hy h l))
  have t := total_le (List.range R.bits.count) _ _ (fun j _ => R.cost a e j)
  rw [total_mul] at t
  have := Rat.mul_le_mul_of_nonneg_left t (show (0:Rat) ≤ 2 by decide)
  apply Rat.le_trans this
  rw [← Rat.mul_assoc,show (2:Rat)*3 = 6 by decide +kernel]
  exact Rat.le_refl

end EH26.Noise.Run
