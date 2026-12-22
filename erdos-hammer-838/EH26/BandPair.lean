module

public import EH26.BandIncident

/-! Charge every ordered pair to equality, a bin tie, one
high-degree product, or the drop at a low-degree endpoint. -/

@[expose] public section
namespace EH26.Band.Posterior
open Erdos838.Geometry Erdos838.Core

variable {k d : Nat} {F : Frame k d} (P : Posterior F)
variable {t : Nat} {x y : Point}

noncomputable def low (ht : 0 < t) (s : Rat) (x y : Point) (i : Nat) :=
  if P.degree x i ≤ s then P.drop ht x i * hit F x y i else 0

noncomputable def high (γ : Rat) (x y : Point) (i : Nat) :=
  γ * (P.degree x i * P.degree y i)

noncomputable def tiesCost (t : Nat) (x y : Point) :=
  total (List.range (F.q+1)) (fun i => P.tie t i x y)
noncomputable def highCost (γ : Rat) (x y : Point) := total (List.range F.q) (P.high γ x y)
noncomputable def lowCost (ht : 0 < t) (s : Rat) (x y : Point) :=
  total (List.range F.q) (P.low ht s x y)

theorem low_nn (ht : 0 < t) (s : Rat) (x y : Point) (i : Nat) :
    0 ≤ P.low ht s x y i := by
  unfold low
  split
  · exact Rat.mul_nonneg (P.drop_nn ht x i) (bit_nn _)
  exact Rat.le_refl

theorem low_hit (ht : 0 < t) (s : Rat) (hx : x ∈ P.xs) (hy : y ∈ P.xs)
    (ne : x ≠ y) (dif : P.Apart t x y) (small : P.degree x (F.edge x y) ≤ s) :
    1 ≤ P.lowCost ht s x y := by
  have a := EH25.Geo.Cutting.item_le (w:=P.low ht s x y) (fun i _ => P.low_nn ht s x y i)
    (List.mem_range.mpr (P.band hx hy ne))
  rw [low,if_pos small,hit,bit_yes ⟨ne,rfl⟩,Rat.mul_one] at a
  exact Rat.le_trans (P.incident ht hx hy ne dif) a

theorem split_pair (ht : 0 < t) {s γ : Rat} (ps : 0 ≤ s) (pg : 0 ≤ γ)
    (big : 1 ≤ γ*(s*s)) (hx : x ∈ P.xs) (hy : y ∈ P.xs) :
    1 ≤ bit (x = y) + P.tiesCost t x y + P.highCost γ x y +
      P.lowCost ht s x y + P.lowCost ht s y x := by
  have a := bit_nn (x = y)
  have b : 0 ≤ P.tiesCost t x y := EH25.Geo.total_nonneg _ _ (fun i _ => P.tie_nn _ i _ _)
  have nonneg (i) : 0 ≤ P.high γ x y i :=
    Rat.mul_nonneg pg (Rat.mul_nonneg (P.degree_nn ..) (P.degree_nn ..))
  have c : 0 ≤ P.highCost γ x y := EH25.Geo.total_nonneg _ _ (fun i _ => nonneg i)
  have d' : 0 ≤ P.lowCost ht s x y := EH25.Geo.total_nonneg _ _ (fun i _ => P.low_nn ..)
  have e : 0 ≤ P.lowCost ht s y x := EH25.Geo.total_nonneg _ _ (fun i _ => P.low_nn ..)
  by_cases ne : x = y
  · rw [bit_yes ne]; grind
  by_cases dif : P.Apart t x y
  · by_cases l : P.degree x (F.edge x y) ≤ s
    · have := P.low_hit ht s hx hy ne dif l
      grind
    by_cases r : P.degree y (F.edge y x) ≤ s
    · have := P.low_hit ht s hy hx (Ne.symm ne) (fun i hi => Ne.symm (dif i hi)) r
      grind
    rw [F.symm y x] at r
    have u := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt (Rat.not_le.mp l)) ps
    have v := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt (Rat.not_le.mp r))
      (P.degree_nn x (F.edge x y))
    have bound : s*s ≤ P.degree x (F.edge x y) * P.degree y (F.edge x y) := by grind
    have paid : 1 ≤ P.highCost γ x y :=
      Rat.le_trans (Rat.le_trans big (Rat.mul_le_mul_of_nonneg_left bound pg))
        (EH25.Geo.Cutting.item_le (w:=P.high γ x y) (fun i _ => nonneg i)
          (List.mem_range.mpr (P.band hx hy ne)))
    grind
  have bad : ∃ i ≤ F.q, P.bin t i x = P.bin t i y := by
    apply Classical.byContradiction
    exact fun no => dif fun i hi eq => no ⟨i,hi,eq⟩
  obtain ⟨i,hi,eq⟩ := bad
  have paid : P.tie t i x y ≤ P.tiesCost t x y :=
    EH25.Geo.Cutting.item_le (w:=fun j => P.tie t j x y) (fun j _ => P.tie_nn t j x y)
      (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  rw [tie,bit_yes ⟨ne,eq⟩] at paid
  grind

end EH26.Band.Posterior
