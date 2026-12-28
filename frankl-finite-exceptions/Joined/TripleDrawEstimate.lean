module

public import Joined.TripleDrawRatios

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def TripleDrawSize (n D k : ℕ) (t P m y ρ : ℝ) : Prop :=
  k ≤ D ∧ D ≤ n ∧ (↑(2:ℕ) : ℝ) ≤ P ∧ P ≤ t ∧ t ≤ D ∧ k ≤ (↑(3:ℕ) : ℝ)*t ∧
  ((D:ℝ) ≤ (↑(4:ℕ) : ℝ)*t ∨ (n:ℝ)-D ≤ (↑(4:ℕ) : ℝ)*t) ∧ |(k:ℝ)-m*t| ≤ ρ*t ∧ |(k:ℝ)-y*D| ≤ (↑(4:ℕ) : ℝ)*ρ*t

theorem triple_draw_estimate {α : Type*} (M : Finset α) (c : α → ℝ) (D k : ℕ)
    (t P m y ρ a B : ℝ) (hs : TripleDrawSize M.card D k t P m y ρ)
    (hm : 0 ≤ m) (hm' : m ≤ 2) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hr : 1/P ≤ ρ) (ha : |a| ≤ 2) (hB : 1 ≤ B) :
    let W := t/M.card * (∑ x ∈ M, c x^2)/P^2
    W ≤ B →
    tripleNominal M D k c a P ≤ 24*B ∧
    |tripleNominal M D k c a P - m*(1-y)*a^2*W| ≤ 60*B*ρ ∧
    tripleBiasCost M D k c a (a*y) P ≤ 512*B*ρ^2 := by
  intro W hw
  simp only [TripleDrawSize,Nat.cast_ofNat] at hs
  obtain ⟨hk,hd,hp,hpt,ht,hk₃,hsmall,hx,hz⟩ := hs
  have hD : 2 ≤ (D:ℝ) := by linarith
  have hn : (D:ℝ) ≤ M.card := by exact_mod_cast hd
  have hN : 0 < (M.card:ℝ)-1 := by linarith
  have hd' : 0 < (D:ℝ)-1 := by linarith
  have ht' : 0 < t := by linarith
  have hP : 0 < P := by linarith
  have hr' : 0 ≤ ρ := le_trans (by positivity) hr
  have hw' : 0 ≤ W := by unfold W; positivity
  have hB' : 0 < B := by linarith
  let u := (k/t)*(1-(k:ℝ)/D)*((D:ℝ)/(D-1))
  obtain ⟨hu,he,hb⟩ := triple_draw_ratios D k t P m y ρ ht' ht hp (hpt.trans ht)
    (by positivity) (by exact_mod_cast hk) hk₃ hm hm' hy hy' hr hx hz
  have ha' : a^2 ≤ 4 := by nlinarith [sq_abs a,abs_nonneg a]
  have hn' : tripleNominal M D k c a P = u*a^2*W := by
    have hD' : 0 < (D:ℝ) := by linarith
    unfold tripleNominal W u
    field_simp
    <;> ring
  rw [hn']
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ 6 * 4 * B := by unfold u; gcongr
      _ = _ := by ring
  · rw [← sub_mul,← sub_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg a),abs_of_nonneg hw']
    calc
      _ ≤ (15*ρ)*4*B := by gcongr
      _ = _ := by ring
  · have hm₀ : (D:ℝ)*(M.card-D) ≤ 4*t*M.card := by
      rcases hsmall with h|h
      · exact mul_le_mul h (by linarith) (by linarith) (by positivity)
      · rw [mul_comm (D:ℝ)]
        exact mul_le_mul h hn (by positivity) (by positivity)
    let q := (D:ℝ)*(M.card-D)/(((M.card:ℝ)-1)*t)
    have hq : q ≤ 8 := by
      unfold q
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ M.card by linarith) ht'.le]
    have hq' : 0 ≤ q := div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
    have hb' : ((k:ℝ)/D-y)^2 ≤ (4*ρ)^2 := by
      rw [← sq_abs]; gcongr
    calc
      _ = a^2*((k:ℝ)/D-y)^2*q*W := by
        have hD' : 0 < (D:ℝ) := by linarith
        have hM : 0 < (M.card:ℝ) := by linarith
        unfold tripleBiasCost q W
        field_simp
        <;> ring
      _ ≤ 4*(4*ρ)^2*8*B := by gcongr
      _ = _ := by ring

end Window.Pairs
