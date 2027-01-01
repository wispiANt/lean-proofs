module
public import ExtentGap.Aggregate
noncomputable section
@[expose] public section
open Classical Finset
namespace ExtentGap

private theorem overwhelm {N k m r : ℕ} (hr : 1 ≤ r) (hk' : k ≤ r^2) (hm : 1 ≤ m)
    (hn : 2^((k+10^80*r)*m) ≤ N)
    (hc : N ≤ 2^(k*m) + (k+1)*(N/2^(5*r) + 3*2^(k*m))) : False := by
  have hw := width_cost hr hk'
  have h₁ := (Nat.mul_le_mul_right (N/2^(5*r)) hw).trans (Nat.mul_div_le N (2^(5*r)))
  have h₂ : 2*(4*(k+1))*2^(k*m) ≤ N := by
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hw)).trans
    rw [← pow_succ',← pow_add]
    apply le_trans _ hn
    apply Nat.pow_le_pow_right (by decide)
    nlinarith [Nat.mul_le_mul_left r hm]
  have hn' : 0 < N := lt_of_lt_of_le (by positivity) hn
  nlinarith

set_option maxHeartbeats 800000 in
theorem large_envelope {k m r : ℕ} (hr : 1 ≤ r) (hk : 10^80*r ≤ k) (hk' : k ≤ r^2)
    (hm : m = (k+1)*r) :
    momentCount k m ≤ 2^((k+10^80*r)*m) := by
  by_contra! hn
  let ι := Fin m ⊕ Fin m
  have ht : Fintype.card ι = 2*m := by simp [ι,two_mul]
  let a := k-2*(k/8)
  let b := k-k/8
  let p := m/10^9
  let d := m/(10^9*(k+1))
  let u := m/10^13
  let S := tests ι k
  let U := fun j => S.filter fun X => ¬ Regular m p d u (pref j X)
  let I := Icc a b
  let G := S.filter fun X => ∀ j ∈ I, Regular m p d u (pref j X)
  have hg : G.card ≤ 2^(k*m) := by
    apply good_count (a := a) (b := b) ht hr hk hm (by omega) (by omega) (by omega)
      (p := p) (d := d) (u := u) rfl rfl rfl
    · exact fun _ h => (mem_filter.mp (mem_filter.mp h).1).2
    · exact fun _ h j ha hb => (mem_filter.mp h).2 j (mem_Icc.mpr ⟨ha,hb⟩)
  have hsub : S ⊆ G ∪ I.biUnion U := by
    intro X hx
    by_cases h : ∀ j ∈ I, Regular m p d u (pref j X)
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    push Not at h
    obtain ⟨j,hj,he⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hx,he⟩⟩)
  have hc : ∀ j ∈ I, (U j).card ≤ momentCount k m / 2^(5*r) + 3*2^(k*m) := by
    intro j hj
    obtain ⟨ha,hb⟩ := mem_Icc.mp hj
    exact bad_count ht hr hk hk' hm (by omega) (by omega) rfl rfl rfl hn.le
  apply overwhelm hr hk' (by rw [hm]; exact Nat.mul_pos (by omega) hr) hn.le
  have he : S.card = momentCount k m := tests_card k m
  rw [← he] at hc ⊢
  apply ((card_le_card hsub).trans (card_union_le _ _)).trans
  apply Nat.add_le_add hg
  apply (card_biUnion_le.trans (sum_le_sum hc)).trans
  rw [sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  unfold I
  rw [Nat.card_Icc]
  omega

theorem moment_envelope {k r : ℕ} (hr : 1 ≤ r) (hk : k ≤ r^2) :
    momentCount k ((k+1)*r) ≤ 2^((k+10^80*r)*((k+1)*r)) := by
  by_cases h : 10^80*r ≤ k
  · exact large_envelope hr h hk rfl
  apply le_trans (show momentCount k ((k+1)*r) ≤ 2^(k*(2*((k+1)*r))) from by
    apply (card_le_univ _).trans
    simp [Bits,pow_mul,two_mul])
  apply Nat.pow_le_pow_right (by decide)
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)
end ExtentGap
