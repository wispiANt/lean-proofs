module

public import Joined.Location.CellPartition
public import Joined.Window.Basic

@[expose] public section

namespace Window.Location

open Finset

/-- Rounding either cut down to the nearest cell boundary retains the
stated end-strip length and makes the cut constant on each cell. -/
theorem choose_end_cell_intervals {L q T : ℕ} (hq : 0 < q) (hqL : q ≤ L)
    (hT : T < L) (hT₀ : 2*q < T) :
    ∃ b c : ℕ, b ≤ T ∧ T-b < 2*q ∧ T ≤ L-c ∧ L-c < T+2*q ∧
      0 < b ∧ c < L ∧
      (∀ x y : Fin L, cellIndex q x = cellIndex q y →
        (x ∈ initialSegment L b ↔ y ∈ initialSegment L b)) ∧
      (∀ x y : Fin L, cellIndex q x = cellIndex q y →
        (x ∈ (initialSegment L c)ᶜ ↔ y ∈ (initialSegment L c)ᶜ)) := by
  have hL : L-T < L := by omega
  obtain ⟨b,hb,hbQ,hbPerm⟩ := cut_at_cell_boundary hq hqL hT
  obtain ⟨c,hc,hcQ,hcPerm⟩ := cut_at_cell_boundary hq hqL hL
  have hSwap (x y : Fin L) (he : cellIndex q x = cellIndex q y) (z : Fin L) :
      cellIndex q (Equiv.swap x y z) = cellIndex q z := by
    simp only [Equiv.swap_apply_def]
    split_ifs with h₁ h₂
    · rw [h₁,he]
    · rw [h₂,he]
    · rfl
  refine ⟨b,c,hb,hbQ,by omega,by omega,by omega,by omega,?_,?_⟩
  · intro x y he
    simp only [mem_initialSegment]
    have h := hbPerm (Equiv.swap x y) (hSwap x y he) x
    rw [Equiv.swap_apply_left] at h
    exact h.symm
  · intro x y he
    simp only [mem_compl,mem_initialSegment]
    have h := hcPerm (Equiv.swap x y) (hSwap x y he) x
    rw [Equiv.swap_apply_left] at h
    exact not_congr h.symm

end Window.Location

namespace Window.Location

open Finset Filter
open scoped Topology

/-- A growing strip of negligible relative width may be rounded to
cell boundaries at both ends while keeping its scale. -/
theorem choose_growing_end_intervals {r d q : ℕ → ℕ} {t : ℕ → ℝ}
    (hT : Tendsto t atTop atTop) (hSmall : Tendsto (fun i => t i/(d i:ℝ)) atTop (𝓝 0))
    (hSize : ∀ᶠ i in atTop, 0 < r i ∧ 0 < d i ∧ 0 < q i ∧ q i ≤ r i) :
    ∃ b c : ℕ → ℕ, ∀ᶠ i in atTop, let L := r i*d i
      0 < b i ∧ b i < L ∧ 0 < c i ∧ c i < L ∧
      t i/2 ≤ (b i:ℝ)/r i ∧ (b i:ℝ)/r i ≤ 2*t i ∧
      t i/2 ≤ ((L-c i:ℕ):ℝ)/r i ∧ ((L-c i:ℕ):ℝ)/r i ≤ 2*t i ∧
      (∀ x y : Fin L, cellIndex (q i) x = cellIndex (q i) y →
        (x ∈ initialSegment L (b i) ↔ y ∈ initialSegment L (b i))) ∧
      (∀ x y : Fin L, cellIndex (q i) x = cellIndex (q i) y →
        (x ∈ initialSegment L (c i) ↔ y ∈ initialSegment L (c i))) := by
  classical
  let L i := r i*d i
  let P (i : ℕ) (b c : ℕ) :=
    0 < b ∧ b < L i ∧ 0 < c ∧ c < L i ∧
      t i/2 ≤ (b:ℝ)/r i ∧ (b:ℝ)/r i ≤ 2*t i ∧
      t i/2 ≤ ((L i-c:ℕ):ℝ)/r i ∧ ((L i-c:ℕ):ℝ)/r i ≤ 2*t i ∧
      (∀ x y : Fin (L i), cellIndex (q i) x = cellIndex (q i) y →
        (x ∈ initialSegment (L i) b ↔ y ∈ initialSegment (L i) b)) ∧
      (∀ x y : Fin (L i), cellIndex (q i) x = cellIndex (q i) y →
        (x ∈ initialSegment (L i) c ↔ y ∈ initialSegment (L i) c))
  have hEx : ∀ᶠ i in atTop, ∃ z : ℕ×ℕ, P i z.1 z.2 := by
    filter_upwards [hT.eventually_ge_atTop 8,hSmall.eventually (gt_mem_nhds
      (by norm_num : (0:ℝ)<1/4)),hSize] with i ht hs hsize
    have hr : (0:ℝ) < r i := by exact_mod_cast hsize.1
    have hr₁ : (1:ℝ) ≤ r i := by exact_mod_cast hsize.1
    have hd : (0:ℝ) < d i := by exact_mod_cast hsize.2.1
    have hq : (q i:ℝ) ≤ r i := by exact_mod_cast hsize.2.2.2
    have ht₀ : 0 < t i := by linarith only [ht]
    let k := ⌊(r i:ℝ)*t i⌋₊
    have hk : (k:ℝ) ≤ r i*t i := Nat.floor_le (by positivity)
    have hk' : (r i:ℝ)*t i < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have hk2 : 2*q i < k := by
      have h : (8:ℝ)*(r i:ℝ) ≤ (r i:ℝ)*t i := by nlinarith only [mul_le_mul_of_nonneg_right ht hr.le]
      exact_mod_cast (show (2:ℝ)*q i < k by nlinarith only [h,hk',hq,hr₁])
    have hD : t i < (d i:ℝ)/4 := by
      have hh : t i/(d i:ℝ) < 1/4 := hs
      exact ((div_lt_iff₀ hd).1 hh).trans_eq (by ring)
    have hL : (L i:ℝ) = (r i:ℝ)*d i := by unfold L; push_cast; rfl
    have hkL : k < L i := by
      have hh : (k:ℝ) < (L i:ℝ) := by
        rw [hL]
        exact hk.trans_lt (mul_lt_mul_of_pos_left (hD.trans (by linarith only [hd])) hr)
      exact_mod_cast hh
    have hqL : q i ≤ L i := hsize.2.2.2.trans (Nat.le_mul_of_pos_right _ hsize.2.1)
    obtain ⟨b,c,hb,hbq,hc,hcq,hb₀,hcL,hbC,hcC⟩ :=
      choose_end_cell_intervals hsize.2.2.1 hqL hkL hk2
    have hB : (b:ℝ) ≤ k := by exact_mod_cast hb
    have hFromB : (k:ℝ) ≤ b+2*q i := by
      exact_mod_cast (show k ≤ b+2*q i by omega)
    have hC : (k:ℝ) ≤ ((L i-c:ℕ):ℝ) := by exact_mod_cast hc
    have hToC : ((L i-c:ℕ):ℝ) ≤ k+2*q i := by exact_mod_cast hcq.le
    have hCpositive : 0 < c := by
      by_contra! hc
      have hc₀ : c = 0 := by omega
      rw [hc₀,Nat.sub_zero,hL] at hToC
      have hLt := mul_lt_mul_of_pos_left hD hr
      nlinarith only [hToC,hLt,hq,hk,mul_le_mul_of_nonneg_right ht hr.le]
    have htHalf : (r i:ℝ)*(t i/2) ≤ (r i:ℝ)*t i-2*q i-1 := by
      nlinarith only [mul_le_mul_of_nonneg_right ht hr.le,hq,hr₁]
    have hWBound : (k:ℝ)+2*q i ≤ (r i:ℝ)*(2*t i) := by
      nlinarith only [hk,hq,mul_le_mul_of_nonneg_right ht hr.le,hr₁]
    refine ⟨(b,c),hb₀,hb.trans_lt hkL,hCpositive,hcL,?_,?_,?_,?_,hbC,
      fun x y h => by simpa only [mem_compl,not_not] using not_congr (hcC x y h)⟩
    · exact (le_div_iff₀ hr).2 (by nlinarith only [hFromB,hk',htHalf])
    · exact (div_le_iff₀ hr).2 (by nlinarith only [hB,hk,ht₀,mul_nonneg hr.le ht₀.le])
    · exact (le_div_iff₀ hr).2 (by nlinarith only [hC,hk',htHalf,show (0:ℝ) ≤ q i by positivity])
    · exact (div_le_iff₀ hr).2 (by nlinarith only [hToC,hWBound])
  let E (i : ℕ) := ∃ z : ℕ×ℕ, P i z.1 z.2
  let F (i : ℕ) : ℕ×ℕ := if h : E i then Classical.choose h else (0,0)
  refine ⟨fun i => (F i).1,fun i => (F i).2,?_⟩
  filter_upwards [hEx] with i hi
  have he : E i := hi
  have h := Classical.choose_spec he
  change P i (F i).1 (F i).2
  simp only [F,dite_eq_left he]
  exact h

end Window.Location
