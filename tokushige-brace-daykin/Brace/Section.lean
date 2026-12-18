module

public import Brace.Core
public import EF.Optimizers
public import EF.Biased
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! EF diagonal star bound on the earlier sections and assembly of the
largest-hole estimate. -/
open Finset EF
namespace Brace
variable {n r : ℕ} {p : ℝ} {A : Family n}

theorem triple_two (hn : 2 ≤ n) (hp : 0 < p) (hu : p ≤ 1/2)
    (h : Cross 2 (fun _ : Fin 3 => A)) : μ p A ≤ p^2 := by
  have h0 : single (odds p) 3 n 2 0 = best ((n-2)/3) (single (odds p) 3 n 2) := by
    by_cases k : 3 ≤ n-2
    · have th : ((2:ℕ):ℝ) ≤ threshold p 3 := by
        have hw := odds_ge_one hp hu
        rw [threshold,le_sub_iff_add_le,le_div_iff₀ (by linarith : 0 < odds p)]
        norm_num
        nlinarith [sq_nonneg (odds p),pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hw 3]
      exact (mem_filter.mp (((optimizers 3 n 2 (by decide) (by decide) hn p hp hu).2.2.2 k).2.1.mpr th)).2
    · rw [show (n-2)/3 = 0 by omega,best]
      simp
  apply ((biased_theorem 3 n 2 (by decide) (by decide) hn p hp hu).2 A h).1.trans
  rw [← h0,single,show 1 + odds p = p⁻¹ by unfold odds; field_simp; ring]
  simp [S,inv_pow]
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),← pow_add,Nat.add_sub_of_le hn]

theorem mass_mono (hp : 0 < p) (hu : p ≤ 1/2) {B : Family n} (hab : A ⊆ B) :
    μ p A ≤ μ p B := by
  have hq : 0 ≤ 1-p := by linarith
  exact sum_le_sum_of_subset_of_nonneg hab fun _ _ _ => by positivity

theorem section_estimate (hr : 3 ≤ r) (hn : r+1 ≤ n) (hp : 0 < p) (hu : p ≤ 1/2)
    (h : Feasible r A) (up : Up A) (hs : Leftward A)
    (ex : ∃ X ∈ A, ∃ Y ∈ A, (X ∩ Y).card = r-1)
    (reflect : ∀ H : Family n, Up H → (∀ X ∈ H, ∀ Y ∈ H, 2 ≤ (X ∩ Y).card) →
      odds p ^ 2 * μ p H ≤ μ (1-p) H) :
    ∃ x : ℝ, μ p A / p^(r-1) ≤ 1 + (odds p - odds p ^ 2)*x +
      ((r-2:ℕ):ℝ)*odds p*min x (p^2) := by
  obtain ⟨C,hc,init,he⟩ := tight_core hs ex
  have hc' : 0 < C.card := by omega
  let j := C.max' (card_pos.mp hc')
  have hj : j ∈ C := max'_mem _ _
  let D := cyl A C C
  let B (i) := cyl A C (C.erase i)
  refine ⟨μ p (B j),?_⟩
  have hf := reflect (B j) (cyl_up up _ _) (hole_pair hr (by omega) h up hs hc init hj)
  have dis : Disjoint D (dual (B j)) := by
    apply disjoint_left.mpr
    intro X hx hd
    obtain ⟨a,ha⟩ := meet hr (by omega) h hc hj hx (mem_dual.mp hd)
    simp at ha
  have d : μ p D ≤ 1 - odds p^2 * μ p (B j) := by
    have e : μ p D + μ (1-p) (B j) ≤ 1 := by
      rw [← dual_mass,μ,μ,← sum_union dis]
      exact (mass_mono hp hu (subset_univ _)).trans_eq (mass_one n p)
    linarith
  have earlier (i) (hi : i ∈ C.erase j) : μ p (B i) ≤ min (μ p (B j)) (p^2) := by
    obtain ⟨ne,hi⟩ := mem_erase.mp hi
    have lt : i < j := lt_of_le_of_ne (le_max' _ _ hi) ne
    exact le_min (mass_mono hp hu (nested hs hi hj lt)) (triple_two (by omega) hp hu
      (hole_triple hr (by omega) h hs hc init hi hj lt))
  have sum : ∑ i ∈ C.erase j, μ p (B i) ≤ ((r-2:ℕ):ℝ)*min (μ p (B j)) (p^2) := by
    have e : (C.erase j).card = r-2 := by rw [card_erase_of_mem hj,hc]; omega
    simpa only [sum_const,nsmul_eq_mul,e] using sum_le_sum earlier
  have w := odds_ge_one hp hu
  rw [← hc,split_mass hc' (tight_rows hr (by omega) h hc he) hp,← add_sum_erase _ _ hj]
  change μ p D + odds p * (μ p (B j) + ∑ i ∈ C.erase j, μ p (B i)) ≤ _
  apply (add_le_add d (mul_le_mul_of_nonneg_left (add_le_add_right sum _) (by linarith : 0 ≤ odds p))).trans
  exact le_of_eq (by ring)

end Brace
