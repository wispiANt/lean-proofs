module

public import Joined.Recover.CellTail

@[expose] public section

open Finset Classical

namespace Window.Recover

set_option maxHeartbeats 1050000 in
/-- Sum all integral height layers between the lower cutoff and the
exceptional region. The latter can be bounded separately. -/
theorem height_layers_count {Ω : Type*} (S : Finset Ω) (Y : Ω → ℝ)
    (H : ℕ) {W A c : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (hBound : ∀ i : ℕ, H ≤ i → (i : ℝ) ≤ W →
      ((S.filter (fun X => (i : ℝ) ≤ Y X ∧ Y X < (i : ℝ)+1)).card : ℝ) ≤
        A*((i : ℝ)+2)*Real.exp (-c*i)) :
    ((S.filter (fun X => (H : ℝ) ≤ Y X ∧ Y X < W)).card : ℝ) ≤
      A*((2+2/c)/(1-Real.exp (-c/2)))*Real.exp (-(c/2)*H) := by
  classical
  let R := S.filter (fun X => (H : ℝ) ≤ Y X ∧ Y X < W)
  let N := ⌈W⌉₊+1
  let f (X : Ω) := ⌊Y X⌋₊
  have hMap (X : Ω) (hX : X ∈ R) : f X ∈ range N := by
    obtain ⟨_,hh,hw⟩ := mem_filter.mp hX
    have hY : 0 ≤ Y X := (Nat.cast_nonneg H).trans hh
    have h₁ : (f X : ℝ) ≤ Y X := Nat.floor_le hY
    have h₂ : W ≤ (⌈W⌉₊ : ℝ) := Nat.le_ceil _
    apply mem_range.mpr
    have h₃ : f X ≤ ⌈W⌉₊ := by exact_mod_cast h₁.trans (hw.le.trans h₂)
    dsimp [N]
    omega
  have hCount : ∑ i ∈ range N, ((R.filter (fun X => f X=i)).card : ℝ) = R.card := by
    have h := sum_fiberwise_of_maps_to hMap (fun _ => (1 : ℝ))
    simpa only [sum_const,nsmul_eq_mul,mul_one] using h
  have hLayer (i : ℕ) (_ : i ∈ range N) :
      ((R.filter (fun X => f X=i)).card : ℝ) ≤
        A*(if H ≤ i then ((i : ℝ)+2)*Real.exp (-c*i) else 0) := by
    rcases (R.filter (fun X => f X=i)).eq_empty_or_nonempty with hempty | hn
    · rw [hempty,card_empty,Nat.cast_zero]
      split_ifs <;> positivity
    · obtain ⟨X,hX⟩ := hn
      obtain ⟨hX₀,hXi⟩ := mem_filter.mp hX
      obtain ⟨_,hXH,hXW⟩ := mem_filter.mp hX₀
      have hX₀' : 0 ≤ Y X := (Nat.cast_nonneg H).trans hXH
      have hH : H ≤ i := by
        have hh := (Nat.le_floor_iff hX₀').mpr hXH
        exact hh.trans_eq hXi
      have hiW : (i : ℝ) ≤ W := by
        rw [← hXi]
        exact (Nat.floor_le hX₀').trans hXW.le
      rw [ite_eq_left hH]
      have hSub : R.filter (fun X => f X=i) ⊆
          S.filter (fun X => (i : ℝ) ≤ Y X ∧ Y X < (i : ℝ)+1) := by
        intro Z hZ
        obtain ⟨hZ₀,hZi⟩ := mem_filter.mp hZ
        obtain ⟨hZS,hZH,_⟩ := mem_filter.mp hZ₀
        have hZ₀' : 0 ≤ Y Z := (Nat.cast_nonneg H).trans hZH
        exact mem_filter.mpr ⟨hZS,by rw [← hZi]; exact ⟨Nat.floor_le hZ₀',Nat.lt_floor_add_one _⟩⟩
      have hh := (Nat.cast_le.mpr (card_le_card hSub)).trans (hBound i hH hiW)
      exact hh.trans_eq (by ring)
  have hh := sum_le_sum hLayer
  rw [hCount,← mul_sum] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (cell_height_tail hc H N) hA).trans_eq (by ring))

end Window.Recover
