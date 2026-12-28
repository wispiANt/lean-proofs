module

public import Joined.Recover.WidthTwoTails

@[expose] public section

open Finset

namespace Window.Recover

set_option maxHeartbeats 1000000 in
/-- Locate the two reference widths and bound the distant mass by the
geometric contraction over the intervening pure-width indices. -/
theorem width_reference_bound (a : Parameters) (ha : a.Valid)
    (hn : a.n ≤ a.r*a.d) (hnr : 16*a.r ≤ a.n)
    (hw : a.w ≤ (a.n : ℝ)/2)
    (ρ q : ℝ) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/8) (hW : 2 ≤ ρ*a.W)
    (hθ : 0 < a.ϑ) (hθ' : a.ϑ ≤ 1/2)
    (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hleft : ∀ j, j < a.d → (width a (j+1) : ℝ) ≤ (1-ρ)*a.w →
      feasibleAtom a j ≤ q*feasibleAtom a (j+1))
    (hright : ∀ j, j < a.d → (1+ρ)*a.w ≤ (width a j : ℝ) →
      feasibleAtom a (j+1) ≤ q*feasibleAtom a j) :
    distantAtomMass a ρ ≤ 2*q^(⌊ρ*a.W⌋₊)*peakAtom a/(1-q) ∧
      ρ*a.W/2 ≤ (⌊ρ*a.W⌋₊ : ℕ) := by
  classical
  let ξ := a.W-a.lam
  let A := ρ*a.W
  let I := ⌊ξ-A⌋₊
  let J := ⌈ξ+A⌉₊
  let D := ⌊A⌋₊
  have hr : (0 : ℝ) < a.r := by exact_mod_cast (by have := ha.1; omega : 0 < a.r)
  have ht : (0 : ℝ) < a.t := by exact_mod_cast (by have := ha.2.1; omega : 0 < a.t)
  have hl : 0 < a.lam := by unfold Parameters.lam; positivity
  have hWpos : 0 < a.W := by unfold Parameters.W; positivity
  have hξ : a.lam = a.ϑ*a.W := by
    change _ = a.ϑ*(a.lam/a.ϑ)
    rw [mul_div_cancel₀ _ hθ.ne']
  have hξA : 0 ≤ ξ-A := by
    dsimp [ξ,A]
    nlinarith only [hξ,hWpos,mul_le_mul_of_nonneg_right hθ' hWpos.le,
      mul_le_mul_of_nonneg_right hρ' hWpos.le]
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hIlo : (I : ℝ) ≤ ξ-A := Nat.floor_le hξA
  have hJhi : (J : ℝ) < ξ+A+1 := Nat.ceil_lt_add_one (by linarith only [hξA,hA])
  have hJlo : ξ+A ≤ (J : ℝ) := Nat.le_ceil _
  have hDlo : (D : ℝ) ≤ A := Nat.floor_le hA
  have hDhi : A < (D : ℝ)+1 := Nat.lt_floor_add_one _
  have hIJ : I ≤ J := by exact_mod_cast (show (I : ℝ) ≤ J by linarith only [hIlo,hJlo,hA])
  have hwidth (j : ℕ) : (width a j : ℝ) = a.w + a.r*((j : ℝ)-ξ) := by
    unfold width Parameters.w
    dsimp [ξ,Parameters.lam]
    push_cast
    field_simp [hr.ne']
    ring
  have hjw : (width a J : ℝ) ≤ (1+ρ)*a.w+a.r := by
    rw [hwidth]
    have hh := mul_le_mul_of_nonneg_left hJhi.le hr.le
    change (a.r : ℝ)*a.W + a.r*((J : ℝ)-ξ) ≤ (1+ρ)*((a.r : ℝ)*a.W)+a.r
    dsimp [A] at hh
    nlinarith only [hh]
  have hnr' : (16 : ℝ)*a.r ≤ a.n := by exact_mod_cast hnr
  have hwpos : 0 ≤ a.w := by unfold Parameters.w; positivity
  have hjnR : (width a J : ℝ) ≤ a.n := by
    have hh := mul_le_mul_of_nonneg_right hρ' hwpos
    nlinarith only [hh,hw,hjw,hnr']
  have hjn : width a J ≤ a.n := by exact_mod_cast hjnR
  have hjd : J < a.d := by
    by_contra! h
    have h' := Nat.mul_le_mul_left a.r h
    have ht' := ha.2.1
    unfold width at hjn
    omega
  have hiw : width a I ≤ a.n := by
    unfold width at *
    have := Nat.mul_le_mul_left a.r hIJ
    omega
  have hfI : I ∈ feasibleWidths a :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),hiw⟩
  have hfJ : J ∈ feasibleWidths a :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),hjn⟩
  refine ⟨width_distant_bound a ρ q hq₀ hq₁ I J D hfI hfJ ?_ ?_ ?_,?_⟩
  · intro j hj
    have hh : ((j+1 : ℕ) : ℝ) ≤ I := by exact_mod_cast (by omega : j+1 ≤ I)
    apply hleft j (by omega)
    rw [hwidth]
    have h₂ := mul_le_mul_of_nonneg_left (hh.trans hIlo) hr.le
    dsimp [A] at h₂
    change _ ≤ (1-ρ)*((a.r : ℝ)*a.W)
    change (a.r : ℝ)*a.W + (a.r : ℝ)*(((j+1 : ℕ) : ℝ)-ξ) ≤ _
    nlinarith only [h₂]
  · intro j hj hj'
    apply hright j hj'
    rw [hwidth]
    have hjR : (J : ℝ) ≤ j := by exact_mod_cast hj
    have hh := mul_le_mul_of_nonneg_left (hJlo.trans hjR) hr.le
    dsimp [A] at hh
    change (1+ρ)*((a.r : ℝ)*a.W) ≤ (a.r : ℝ)*a.W+(a.r : ℝ)*((j : ℝ)-ξ)
    nlinarith only [hh]
  · intro j hj
    have hh := (mem_filter.mp hj).2
    rw [hwidth,add_sub_cancel_left,abs_mul,abs_of_pos hr] at hh
    have hEq : ((2 : ℕ) : ℝ)*ρ*a.w = (a.r : ℝ)*(2*A) := by dsimp [A,Parameters.w]; ring
    rw [hEq,mul_lt_mul_iff_of_pos_left hr] at hh
    rcases lt_abs.mp hh with hh | hh
    · right
      have hdj : D ≤ j := by exact_mod_cast (show (D : ℝ) ≤ j by linarith only [hDlo,hξA,hA,hh])
      have h' : ξ+A ≤ (j-D : ℕ) := by rw [Nat.cast_sub hdj]; linarith only [hh,hDlo]
      have h'' : J ≤ j-D := Nat.ceil_le.mpr h'
      omega
    · left
      have : ((j+D : ℕ) : ℝ) ≤ ξ-A := by push_cast; linarith only [hh,hDlo]
      exact Nat.le_floor this
  · change A/2 ≤ (D : ℝ)
    change 2 ≤ A at hW
    linarith only [hW,hDhi]

end Window.Recover
