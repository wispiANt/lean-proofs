module

public import Joined.TrialMarginBand
public import Joined.TrialSampledComponent

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def PairDesignSizes (n k j : ℕ) (l h : ℤ) (r t P J ε : ℝ) : Prop :=
  (n:ℝ) = r*t ∧ (↑(16:ℕ) : ℝ) ≤ r ∧ 1 ≤ J ∧ (↑(16:ℕ) : ℝ)*J ≤ P ∧ P ≤ t ∧ P^2 ≤ J*t ∧
  0 ≤ ε ∧ (↑(16:ℕ) : ℝ)*J*ε ≤ 1 ∧
  |(k:ℝ)-t| ≤ J*ε*t ∧ |(j:ℝ)-t| ≤ J*ε*t ∧
  (↑(64:ℕ) : ℝ)*J*|(l:ℝ)| ≤ P^2 ∧ (↑(64:ℕ) : ℝ)*J*|(h:ℝ)| ≤ P^2

theorem pair_design_sizes {α : Type*} [Fintype α] (k j : ℕ) (l h : ℤ)
    (r t P J ε S L : ℝ) (c : α → ℝ) (hs : PairDesignSizes (Fintype.card α) k j l h r t P J ε)
    (hS : S ≤ P) (hc : ∀ x, |c x| ≤ L) (hv : ∑ x, c x^2 ≤ r*S^2) :
    let ρ (i : ℤ) := J*(ε+(1+i.natAbs)/P^2)
    ∃ m : ℕ, TrialMargins (Fintype.card α) m k j l h (1/(2*J)) P ∧
      ∀ i ∈ Icc (l+l) (h+h), ρ i ≤ 1/2 ∧
        TrialSampling c k ((j:ℤ)+i).toNat r (ρ i) P L S (2*J) := by
  intro ρ
  simp only [PairDesignSizes,Nat.cast_ofNat] at hs
  obtain ⟨hn,hr,hJ,hp,hpt,hpt',hε,hε',hx,hy,hl,hh⟩ := hs
  have hP : 0 < P := by linarith
  have ht : 0 < t := by linarith
  have hc' : 0 < J := by linarith
  have hR : 0 < r := by linarith
  have hδ : J*ε*t ≤ t/16 := by nlinarith [mul_le_mul_of_nonneg_right hε' ht.le]
  have hN : 16*t ≤ (Fintype.card α:ℝ) := by rw [hn]; gcongr
  have h₁ : |(l:ℝ)| ≤ t/64 := by apply le_of_mul_le_mul_left _ hc'; linarith
  have h₂ : |(h:ℝ)| ≤ t/64 := by apply le_of_mul_le_mul_left _ hc'; linarith
  simp only [abs_le] at h₁ h₂ hx hy
  let m := ⌊3*t/4⌋₊
  have hm : (m:ℝ) ≤ 3*t/4 := Nat.floor_le (by positivity)
  have hm' : 3*t/4 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hm₀ : 0 < m := by rify; linarith
  have hm₁ : 8*m ≤ Fintype.card α := by rify; linarith
  have hm₂ : (1/(2*J)*P)^2 ≤ (m:ℝ) := by
    rw [div_mul_eq_mul_div,div_pow,div_le_iff₀ (by positivity)]
    have hjm : t ≤ 4*J*m := by nlinarith [show t/2 ≤ (m:ℝ) by linarith]
    nlinarith [mul_le_mul_of_nonneg_left hjm hc'.le]
  refine ⟨m,?_,?_⟩
  · refine ⟨hm₀,hm₁,hm₂,?_,?_,?_,?_⟩ <;> rify <;> linarith
  intro i hi
  rw [mem_Icc] at hi
  rify at hi
  have hi' : |(i:ℝ)| ≤ t/32 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hiJ : 32*J*|(i:ℝ)| ≤ P^2 := by
    rcases le_total 0 (i:ℝ) with pos|neg
    · rw [abs_of_nonneg pos]
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (h:ℝ)) hc'.le]
    · rw [abs_of_nonpos neg]
      nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (l:ℝ)) hc'.le]
  have hρ : ρ i = J*ε+J*(1+|(i:ℝ)|)/P^2 := by
    unfold ρ
    rw [Nat.cast_natAbs,Int.cast_abs,mul_add,← mul_div_assoc]
  have hρ' : ρ i ≤ 1/2 := by
    rw [hρ,← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hε' (sq_nonneg P)]
  have hi₀ := abs_le.mp hi'
  have hj : (0:ℤ) ≤ (j:ℤ)+i := by rify; linarith
  have he : (((j:ℤ)+i).toNat:ℝ) = j+(i:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj
  have hs₀ : |(i:ℝ)| ≤ J*(1+|(i:ℝ)|)/P^2*t := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hpt' (abs_nonneg (i:ℝ)),mul_pos hc' ht]
  have hn' : (Fintype.card α:ℝ)/r = t := by rw [hn]; field_simp
  refine ⟨hρ',?_,?_,hc,?_,?_,hv,?_,?_⟩
  · rify; linarith
  · rify; linarith
  · rw [hn',hρ,add_mul,abs_le]
    constructor <;> linarith [abs_nonneg (i:ℝ)]
  · rw [hn',he,hρ,add_mul,abs_le]
    constructor <;> linarith [le_abs_self (i:ℝ),neg_le_abs (i:ℝ)]
  · rw [Nat.cast_add,he]; linarith
  · rw [Nat.cast_add,he,div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show t ≤ 2*((k:ℝ)+(j+i)-1) by linarith) hc'.le]

end Window.Pairs
