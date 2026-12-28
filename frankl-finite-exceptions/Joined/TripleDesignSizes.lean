module

public import Joined.TripleGroupSizes
public import Joined.TripleMarginBand

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def TripleDesignSizes (n x y z : ℕ) (l h : ℤ) (r t P C : ℝ) : Prop :=
  (n:ℝ) = r*t ∧ (↑(16:ℕ) : ℝ) ≤ r ∧ 1 ≤ C ∧ (↑(16:ℕ) : ℝ)*C ≤ P ∧ P ≤ t ∧ P^2 ≤ C*t ∧
  |(x:ℝ)-t| ≤ C/P*t ∧ |(y:ℝ)-t| ≤ C/P*t ∧ |(z:ℝ)-t| ≤ C/P*t ∧
  |(l:ℝ)| ≤ t/(↑(64:ℕ) : ℝ) ∧ |(h:ℝ)| ≤ t/(↑(64:ℕ) : ℝ)

theorem triple_design_sizes (n x y z : ℕ) (l h : ℤ) (r t P C : ℝ)
    (hs : TripleDesignSizes n x y z l h r t P C) :
    TripleGroupSize n x y r t P (2*C) 1 ∧ TripleGroupSize n (x+y) z r t P (2*C) 2 ∧
    (∀ i ∈ Icc ((l+l)+(l+l)) ((h+h)+(h+h)), |(i:ℝ)| ≤ t/4) ∧
    ((((x+y:ℕ):ℤ)+(h+h)).toNat:ℝ) ≤ 4*t ∧
    ((((x+y+z:ℕ):ℤ)+((h+h)+(h+h))).toNat:ℝ) ≤ 4*t ∧
    ∃ m : ℕ, TripleMargins n m x y l h (1/(2*C)) P ∧
      TripleMargins n m (x+y) z (l+l) (h+h) (1/(2*C)) P := by
  simp only [TripleDesignSizes,Nat.cast_ofNat] at hs
  obtain ⟨hn,hr,hC,hp,hpt,hpt',hx,hy,hz,hl,hh⟩ := hs
  have hP : 0 < P := by linarith
  have ht : 0 < t := by linarith
  have hc : 0 < C := by linarith
  have hδ : C/P*t ≤ t/16 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hP]
    nlinarith
  have hδ' : 2*C/P*t = 2*(C/P*t) := by ring
  have hδ₀ : 0 ≤ C/P*t := by positivity
  have hN : 16*t ≤ (n:ℝ) := by rw [hn]; gcongr
  simp only [abs_le] at hx hy hz hl hh
  have h₁ : TripleGroupSize n x y r t P (2*C) 1 := by
    simp only [TripleGroupSize,Nat.cast_ofNat,abs_le,one_mul]
    exact ⟨hn,by linarith,by linarith,by linarith,hpt,by nlinarith,by constructor <;> linarith,
      by constructor <;> linarith⟩
  have h₂ : TripleGroupSize n (x+y) z r t P (2*C) 2 := by
    simp only [TripleGroupSize,Nat.cast_ofNat,Nat.cast_add,abs_le]
    exact ⟨hn,by linarith,by linarith,by linarith,hpt,by nlinarith,by constructor <;> linarith,
      by constructor <;> linarith⟩
  refine ⟨h₁,h₂,?_,?_,?_,?_⟩
  · intro i hi
    rw [mem_Icc] at hi
    rify at hi
    rw [abs_le]
    constructor <;> linarith
  · have he : (0:ℤ) ≤ ((x+y:ℕ):ℤ)+(h+h) := by rify; linarith
    rw [← Int.cast_natCast,Int.toNat_of_nonneg he]
    push_cast
    linarith
  · have he : (0:ℤ) ≤ ((x+y+z:ℕ):ℤ)+((h+h)+(h+h)) := by rify; linarith
    rw [← Int.cast_natCast,Int.toNat_of_nonneg he]
    push_cast
    linarith
  · let m := ⌊3*t/4⌋₊
    have hm : (m:ℝ) ≤ 3*t/4 := Nat.floor_le (by positivity)
    have hm' : 3*t/4 < (m:ℝ)+1 := Nat.lt_floor_add_one _
    have hm₀ : 0 < m := by rify; linarith
    have hm₁ : 16*m ≤ n := by rify; linarith
    have hm₂ : (1/(2*C)*P)^2 ≤ (m:ℝ) := by
      rw [div_mul_eq_mul_div,div_pow,div_le_iff₀ (by positivity)]
      have hcm : t ≤ 4*C*m := by nlinarith [show t/2 ≤ (m:ℝ) by linarith]
      nlinarith [mul_le_mul_of_nonneg_left hcm hc.le]
    refine ⟨m,⟨hm₀,hm₁,hm₂,?_,?_,?_,?_⟩,⟨hm₀,hm₁,hm₂,?_,?_,?_,?_⟩⟩ <;>
      rify <;> linarith

end Window.Pairs
