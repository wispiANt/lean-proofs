module

public import Joined.Recover.BarrierDeviation
public import Joined.Recover.PrefixReversal

@[expose] public section

open Finset

namespace Window.Recover

/-- A zero prefix within half of either local population forces a
centered-count fluctuation of at least half the positive rank offset. -/
theorem nearby_zero_noise (a : Parameters) (X : Row a.n) (J v : ℕ)
    (hr : 0 < a.r) (hm : 0 < width a J) (hn : width a J < a.n) (hJ : J ≤ a.d)
    (hα : 0 ≤ (Split.pure a J).α) (hβ : 0 ≤ (Split.pure a J).β)
    (hl : 0 ≤ (prefixCount (width a J) X : ℝ)-J)
    (hleft : width a J ≤ 2*v)
    (hright : 2*(v-width a J) ≤ a.n-width a J)
    (hz : centeredAtWidth a X v = 0) :
    prefixNoise a X J v ≤ -((prefixCount (width a J) X : ℝ)-J)/2 := by
  let m := width a J
  let l := (prefixCount m X : ℝ)-J
  let R := (a.r : ℝ)
  have hR : 0 < R := by dsimp [R]; exact_mod_cast hr
  change 0 ≤ l at hl
  change prefixNoise a X J v ≤ -l/2
  by_cases hvm : v ≤ m
  · have hvR : (v : ℝ) ≤ m := by exact_mod_cast hvm
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hLin : l/2 ≤ l*v/m := by
      have hh : (m : ℝ) ≤ 2*v := by exact_mod_cast hleft
      have h : 1/2 ≤ (v : ℝ)/m := (le_div_iff₀ hmR).mpr (by linarith)
      have he := mul_le_mul_of_nonneg_left h hl
      nlinarith only [he,show l*v/m=l*((v : ℝ)/m) by ring]
    have hDrift : 0 ≤ (Split.pure a J).α*((m : ℝ)-v)/R :=
      div_nonneg (mul_nonneg hα (sub_nonneg.mpr hvR)) hR.le
    have he := prefix_drift_left a X J v hr hm
    dsimp only at he
    have hNoise : prefixNoise a X J v =
        (prefixCount v X : ℝ)-(prefixCount m X : ℝ)*v/m := by
      unfold prefixNoise
      rw [ite_eq_left hvm]
    rw [← hNoise] at he
    change centeredAtWidth a X v = l*v/m+(Split.pure a J).α*((m : ℝ)-v)/R+prefixNoise a X J v at he
    rw [hz] at he
    rw [neg_div]
    linarith only [he,hLin,hDrift]
  · have hmv : m ≤ v := by omega
    have hvR : (m : ℝ) ≤ v := by exact_mod_cast hmv
    let N : ℝ := (a.n-m : ℕ)
    have hNp : 0 < N := by dsimp [N,m]; exact_mod_cast (Nat.sub_pos_of_lt hn)
    have hcoef : 1/2 ≤ 1-((v : ℝ)-m)/N := by
      have he : (2 : ℝ)*(v-m : ℕ) ≤ N := by dsimp [N,m]; exact_mod_cast hright
      rw [Nat.cast_sub hmv] at he
      have hh : ((v : ℝ)-m)/N ≤ 1/2 := (div_le_iff₀ hNp).mpr (by linarith)
      linarith only [hh]
    have hLin : l/2 ≤ l*(1-((v : ℝ)-m)/N) := by
      simpa only [div_eq_mul_inv,one_div,mul_one,one_mul] using mul_le_mul_of_nonneg_left hcoef hl
    have hDrift : 0 ≤ (Split.pure a J).β*((v : ℝ)-m)/R :=
      div_nonneg (mul_nonneg hβ (sub_nonneg.mpr hvR)) hR.le
    have he := prefix_drift_right a X J v hr hn hJ
    dsimp only at he
    have hNoise : prefixNoise a X J v =
        (prefixCount v X : ℝ)-prefixCount m X-((a.d : ℝ)-prefixCount m X)*((v : ℝ)-m)/N := by
      unfold prefixNoise
      rw [ite_eq_right hvm]
    rw [← hNoise] at he
    change centeredAtWidth a X v = l*(1-((v : ℝ)-m)/N)+(Split.pure a J).β*((v : ℝ)-m)/R+
      prefixNoise a X J v at he
    rw [hz] at he
    rw [neg_div]
    linarith only [he,hLin,hDrift]

/-- Convert a nearby pure-width zero to a zero prefix within a given
number of labels of the reference width. -/
theorem nearby_zero_prefix (a : Parameters) (X : Row a.n) (J Y : ℕ) (b : ℝ)
    (hr : 0 < a.r) (h : nearbyClass a b J X) (hY : (a.r : ℝ)*(b/a.ϑ^2) ≤ Y) :
    ∃ v ≤ a.n, |(v : ℝ)-width a J| ≤ Y ∧ centeredAtWidth a X v = 0 := by
  obtain ⟨j,hj,hdist,he⟩ := h
  have hjn := (mem_filter.mp hj).2
  refine ⟨width a j,hjn,?_,centeredAtWidth_zero a X j hr he⟩
  rw [show (width a j : ℝ)-width a J = (a.r : ℝ)*((j : ℝ)-J) by simp [width]; ring,
    abs_mul,abs_of_nonneg (Nat.cast_nonneg a.r)]
  exact (mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg a.r)).trans hY

end Window.Recover
