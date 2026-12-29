module

public import GeneralPosition.Seeds
public import GeneralPosition.FarTail

@[expose] public section

open Finset
namespace Cascade.Failure
open Far
noncomputable section
variable {d r k : ℕ} (f : Failure d r k)

-- Starting estimate for the two-group descent.
def Tree :=
  ∀ c : ℕ, 7 ≤ c → 10^36*c^8 < transverse f.X f.x →
    ∀ t : ℝ, 0 ≤ t → (transverse f.X f.x:ℝ) ≤ 64*(c:ℝ)^2*t →
      f.Credit c t (2*(transverse f.X f.x:ℝ)/c) (c*t/16384*t)

theorem far_test (h : f.Tree) : f.FarTest := by
  intro c hc J hj ht _ hcost
  let D := transverse f.X f.x
  let t : ℝ := tau c*D
  have hn : 0 ≤ t := by unfold t tau; have := root_nn c; positivity
  have hl : ∑ i ∈ J, (f.rank i+1) ≤ D := by unfold D; omega
  have hr (i) (hi : i ∈ J) : c ≤ f.rank i := (mem_filter.mp (hj hi)).2
  have hjc : c*J.card ≤ D := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact (sum_le_sum fun i hi => (hr i hi).trans (Nat.le_succ _)).trans hl
  have hne : J.Nonempty := card_pos.mp (by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero] at ht
    unfold t D at hn
    linarith)
  obtain ⟨i,hi⟩ := hne
  obtain ⟨L,hL,hM⟩ := f.initial J (hl.trans (Nat.le_succ _))
  have hf := f.ground_floor J ((hr i hi).trans (Nat.sub_le _ _)) hr
  have hu := f.certified_start.1
  have hm : 1.51*(D:ℝ) ≤ (spare J (f.ground J) L).card := by
    have he : 151*D ≤ 100*(spare J (f.ground J) L).card := by unfold D; omega
    have hh : 151*(D:ℝ) ≤ 100*(spare J (f.ground J) L).card := by exact_mod_cast he
    linarith
  have hD : 0 ≤ (D:ℝ) := Nat.cast_nonneg _
  change 12+t ≤ (J.card:ℝ) at ht
  by_cases hs : D ≤ 10^36*c^8
  · have hsmall : t ≤ (D:ℝ) := by
      have ht' : J.card ≤ D := (Nat.le_mul_of_pos_left _ (by omega : 0 < c)).trans hjc
      linarith [(Nat.cast_le.mpr ht' : (J.card:ℝ) ≤ D)]
    have ha : f.Credit c t (D/200 : ℝ) (1/200*t) := raw f c t (by linarith)
    apply amplify hc (t := t) rfl hn hL (f.ground_sub J) hf hjc 12 (by decide)
      le_rfl ha (by norm_num) _ _ (raw_growth hc hs)
    · push_cast
      linarith
    push_cast
    unfold D at *
    linarith
  have he : (D:ℝ) ≤ 64*(c:ℝ)^2*t := by
    have hl := mul_le_mul_of_nonneg_right (tau_lower hc) hD
    unfold t
    linarith
  have ha : f.Credit c t (2*(D:ℝ)/c) (c*t/16384*t) :=
    h c (by omega) (lt_of_not_ge hs) t hn he
  apply amplify hc (t := t) rfl hn hL (f.ground_sub J) hf hjc 10 (by decide)
    le_rfl ha (by positivity) _ _ (tree_growth hc D)
  · push_cast
    linarith
  have hc' : (24:ℝ) ≤ c := by exact_mod_cast hc
  have hw := div_le_div_of_nonneg_left (show 0 ≤ 2*(D:ℝ) by positivity) (by norm_num) hc'
  push_cast
  unfold D at *
  linarith

theorem far_exit (hd : 400000 ≤ transverse f.X f.x) (h : f.Tree) :
    100*f.tail 23 ≤ 8*transverse f.X f.x ∧
    2999*transverse f.X f.x ≤ 1000*∑ j, f.rank j ∧
    1999*transverse f.X f.x ≤ 1000*f.U.ncard := by
  have ht := f.far_tail hd (f.far_test h)
  have hsum : ∑ j ∈ f.above 24, f.rank j ≤ 24*f.tail 23 := by
    unfold tail
    rw [mul_sum]
    apply (sum_le_sum (g := fun i => 24*(f.rank i-23)) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))
    intro i hi
    have : 24 ≤ f.rank i := (mem_filter.mp hi).2
    omega
  have hu := f.exit_supply (c := 24) le_rfl (by omega)
  refine ⟨ht,?_,by omega⟩
  rw [f.count] at hu
  unfold rank
  omega

end
end Cascade.Failure
