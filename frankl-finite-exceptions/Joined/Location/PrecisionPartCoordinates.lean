module

public import Joined.Location.PrecisionDiscrepancy
public import Joined.Location.PrecisionSecondClipData

@[expose] public section

namespace Window.Location

open Finset

/-- The prefix and suffix coordinates of a score written with explicit
part lengths. -/
def precisionInside {m N : ℕ} (v : Fin (m+N) → ℝ) : Fin m → ℝ :=
  fun x => v (x.castAdd N)

def precisionOutside {m N : ℕ} (v : Fin (m+N) → ℝ) : Fin N → ℝ :=
  fun y => v (y.natAdd m)

theorem prefix_complement_map {m N : ℕ} :
    (univ : Row N).map (Fin.natAddEmb m) = (initialSegment (m+N) m)ᶜ := by
  ext x
  refine Fin.addCases (fun i => ?_) (fun i => ?_) x
  · rw [mem_compl,mem_initialSegment,not_lt]
    have hi : (i.castAdd N).val < m := i.isLt
    constructor
    · intro h
      obtain ⟨y,_,he⟩ := mem_map.mp h
      have he' := congrArg Fin.val he
      change m+y.val = i.val at he'
      omega
    · exact fun h => (not_lt_of_ge h hi).elim
  · have h₁ : (i.natAdd m).val ≥ m := Nat.le_add_right _ _
    rw [mem_compl,mem_initialSegment,not_lt]
    exact ⟨fun _ => h₁,fun _ => mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩

theorem prefix_segment_map {m N : ℕ} :
    (univ : Row m).map (Fin.castAddEmb N) = initialSegment (m+N) m := by
  ext x
  refine Fin.addCases (fun i => ?_) (fun i => ?_) x
  · exact ⟨fun _ => mem_initialSegment.mpr i.isLt,fun _ => mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
  · rw [mem_initialSegment]
    constructor
    · intro h
      obtain ⟨y,_,he⟩ := mem_map.mp h
      have he' := congrArg Fin.val he
      change y.val = m+i.val at he'
      have := y.isLt
      omega
    · exact fun h => (not_lt_of_ge (Nat.le_add_right m i.val) h).elim

theorem part_means_coordinates {m N : ℕ} (v : Fin (m+N) → ℝ) :
    partMean (initialSegment (m+N) m) v = partMean univ (precisionInside v) ∧
    partMean (initialSegment (m+N) m)ᶜ v = partMean univ (precisionOutside v) := by
  constructor
  · rw [← prefix_segment_map (m := m) (N := N)]
    unfold partMean precisionInside
    rw [sum_map,card_map]
    rfl
  · rw [← prefix_complement_map (m := m) (N := N)]
    unfold partMean precisionOutside
    rw [sum_map,card_map]
    rfl

theorem part_variances_coordinates {m N : ℕ} (v : Fin (m+N) → ℝ) (r : ℝ) :
    precisionPartVariance m r v =
      ((∑ x : Fin m, (precisionInside v x-partMean univ (precisionInside v))^2)+
        (∑ y : Fin N, (precisionOutside v y-partMean univ (precisionOutside v))^2))/r := by
  unfold precisionPartVariance
  simp only [part_means_coordinates v]
  rw [← prefix_complement_map (m := m) (N := N),← prefix_segment_map (m := m) (N := N)]
  simp only [sum_map,precisionInside,precisionOutside]
  rfl

private theorem abs_part_mean_bound {L : ℕ} (I : Row L) (v : Fin L → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hV : ∀ x, |v x| ≤ B) : |partMean I v| ≤ B := by
  by_cases hI : (0:ℝ) < I.card
  · unfold partMean
    rw [abs_div,abs_of_pos hI,div_le_iff₀ hI]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hV x).trans_eq (by simp [mul_comm]))
  · have h : (I.card:ℝ) = 0 := le_antisymm (le_of_not_gt hI) (Nat.cast_nonneg _)
    unfold partMean
    rw [h,div_zero,abs_zero]
    exact hB

/-- A coordinate version of the conditional sign estimate with the
part variance supplied in the global normalization. -/
theorem precision_rank_disagreement_of_variance {m N k l : ℕ}
    (hm : 0 < m) (hN : 0 < N) (hk : k ≤ m) (hl : l ≤ N)
    (v : Fin (m+N) → ℝ) (hv : ∑ x,v x = 0)
    (r P D B R h₀ : ℝ) (hr : 0 < r) (hP : 0 < P) (hD : 0 < D) (hB : 0 < B)
    (hR : 0 < R) (K : ℕ) (hMean : ((k:ℝ)+l)/((m+N:ℕ):ℝ)*m = (K:ℝ)+h₀)
    (hSlope : D/P ≤ precisionPartSlope m v)
    (hMax : ∀ x, |v x| ≤ B/P)
    (hRates : (k:ℝ)/m ≤ 4/r ∧ (l:ℝ)/N ≤ 4/r)
    (hVar : 4*precisionPartVariance m r v ≤ R)
    (hJ : 0 < |(k:ℝ)-K|) (hSep : 2*|h₀| ≤ |(k:ℝ)-K|) :
    let j : ℤ := (k:ℤ)-K
    let c := min (D^2/64) (D/(16*(2*B)))
    expectation (naturalRank (m+N) (k+l) m k)
      (fun X => |halfspaceScore v X-(if j ≤ 0 then 1 else 0)|) ≤
      4*Real.exp (-c*min ((|(j:ℝ)|)^2/(P^2*R)) |(j:ℝ)|) := by
  intro j c
  let u := precisionInside v
  let w := precisionOutside v
  let U := ∑ x,(u x-partMean (univ : Row m) u)^2
  let W := ∑ x,(w x-partMean (univ : Row N) w)^2
  have hVar' : 4*((U+W)/r) ≤ R := by rw [← part_variances_coordinates]; exact hVar
  have hM : |partMean (univ : Row m) u| ≤ B/P :=
    abs_part_mean_bound _ _ (B/P) (div_nonneg hB.le hP.le) (fun x => hMax (x.castAdd N))
  have hN' : |partMean (univ : Row N) w| ≤ B/P :=
    abs_part_mean_bound _ _ (B/P) (div_nonneg hB.le hP.le) (fun x => hMax (x.natAdd m))
  have hUw x : |u x-partMean (univ : Row m) u| ≤ (2*B)/P :=
    (abs_sub _ _).trans ((add_le_add (hMax (x.castAdd N)) hM).trans_eq (by ring))
  have hWw y : |w y-partMean (univ : Row N) w| ≤ (2*B)/P :=
    (abs_sub _ _).trans ((add_le_add (hMax (y.natAdd m)) hN').trans_eq (by ring))
  have hU : (k:ℝ)/m*U ≤ R := by
    have h := mul_le_mul_of_nonneg_right hRates.1 (show 0 ≤ U by unfold U; positivity)
    have h₂ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (show 0 ≤ W by unfold W; positivity) : U ≤ U+W)
      (show 0 ≤ (4:ℝ)/r by positivity)
    exact (h.trans h₂).trans (hVar'.trans_eq' (by ring))
  have hW : (l:ℝ)/N*W ≤ R := by
    have h := mul_le_mul_of_nonneg_right hRates.2 (show 0 ≤ W by unfold W; positivity)
    have h₂ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (show 0 ≤ U by unfold U; positivity) : W ≤ U+W)
      (show 0 ≤ (4:ℝ)/r by positivity)
    exact (h.trans h₂).trans (hVar'.trans_eq' (by ring))
  have hSl : D/P ≤ partMean (univ : Row N) w-partMean (univ : Row m) u := by
    change D/P ≤ partMean (initialSegment (m+N) m)ᶜ v-
      partMean (initialSegment (m+N) m) v at hSlope
    rw [(part_means_coordinates v).1,(part_means_coordinates v).2] at hSlope
    exact hSlope
  exact precision_conditional_discrepancy hm hN hk hl v hv P D (2*B) R h₀ hP hD
    (by positivity) hR K hMean hSl hUw hWw hU hW hJ hSep

end Window.Location
