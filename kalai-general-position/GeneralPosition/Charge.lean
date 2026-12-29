module

public import GeneralPosition.Scalar
public import GeneralPosition.Statements

@[expose] public section

namespace Cascade.Scalar
noncomputable section

theorem up_le_mul {n d : ℕ} (hd : 0 < d) : n ≤ up n d * d := by
  unfold up
  rw [mul_comm]
  have := Nat.div_add_mod (n+d-1) d
  have := Nat.mod_lt (n+d-1) hd
  omega

def Slope (H : ℕ → ℝ) (m c j z : ℕ) :=
  ∀ t, z ≤ t → t ≤ m → H t + ((t:ℝ)-z) / (↑(c+2-j) : ℝ) ≤ H z

def Schedule (H : ℕ → ℝ) (m c L i k v : ℕ) :=
  ∀ z, v ≤ z → z ≤ m → 0 ≤ H z ∧
    ∃ j, i ≤ j ∧ j ≤ k ∧ Slope H m c j z ∧ (j = k ∨ z*(z+1) < j*(j-1)*L)

theorem piece_cost {u v d w : ℕ} (h : up (1000000*(u-v)) d ≤ w)
    (hd : 0 < d) (hv : v ≤ u) : 1000000 * (((u:ℝ)-v) / (d:ℝ)) ≤ w := by
  have he := (up_le_mul hd).trans (Nat.mul_le_mul_right d h)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),← Nat.cast_sub hv]
  exact_mod_cast he

theorem charge_sound {b c L : ℕ} (us : List ℕ) {i v w : ℕ} (hi : 2 ≤ i)
    (hv : c ≤ v) (h : charge b c L us i v w = true) :
    i+us.length ≤ c+1 ∧ v ≤ b-c ∧
    ∃ H : ℕ → ℝ, 1000000 * H v ≤ w ∧ Schedule H (b-c) c L i (i+us.length) v := by
  induction us generalizing i v w with
  | nil =>
    simp only [charge,decide_eq_true_eq] at h
    obtain ⟨hic,hv',hw⟩ := h
    let H := fun z : ℕ => ((↑(b-c) : ℝ)-z) / (↑(c+2-i) : ℝ)
    refine ⟨hic,hv',H,piece_cost hw (by omega) hv',fun z hz hzm => ?_⟩
    refine ⟨div_nonneg (sub_nonneg.mpr (by exact_mod_cast hzm)) (by positivity),
      i,le_rfl,le_rfl,?_,Or.inl rfl⟩
    intro t _ _
    unfold H
    rw [← add_div,sub_add_sub_cancel]
  | cons u us ih =>
    simp only [charge,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hic,hvu,hu,ht,hw⟩,hh⟩ := h
    let a := up (1000000*(u-v)) (c+2-i)
    obtain ⟨hk,_,H,hH,hs⟩ := ih (by omega) (hv.trans hvu) hh
    let G := fun z : ℕ => if z < u then H u + ((u:ℝ)-z) / (↑(c+2-i) : ℝ) else H z
    have hg (z) (hz : u ≤ z) : G z = H z := ite_eq_right (not_lt.mpr hz)
    have hg' (z) (hz : z ≤ u) : G z = H u + ((u:ℝ)-z) / (↑(c+2-i) : ℝ) := by
      rcases hz.eq_or_lt with rfl|h
      · simp [G]
      exact ite_eq_left h
    have hl : i+(u::us).length = i+1+us.length := by simp; omega
    rw [hl]
    refine ⟨hk,hvu.trans hu,G,?_,?_⟩
    · rw [hg' v hvu,mul_add]
      have ht := piece_cost (le_refl a) (show 0 < c+2-i by omega) hvu
      change 1000000 * H u ≤ (↑(w-a) : ℝ) at hH
      rw [Nat.cast_sub hw] at hH
      linarith
    intro z hz hzm
    by_cases hzu : u ≤ z
    · obtain ⟨hn,j,hj,hj',hd,he⟩ := hs z hzu hzm
      refine ⟨by rwa [hg z hzu],j,by omega,hj',?_,he⟩
      intro t ht hm
      rw [hg z hzu,hg t (hzu.trans ht)]
      exact hd t ht hm
    have hz' : z < u := by omega
    obtain ⟨hn,j,hj,hj',hd,_⟩ := hs u le_rfl hu
    refine ⟨?_,i,le_rfl,by omega,?_,Or.inr ?_⟩
    · rw [hg' z hz'.le]
      exact add_nonneg hn (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hz'.le)) (by positivity))
    · intro t hzt htm
      rw [hg' z hz'.le]
      by_cases htu : t ≤ u
      · rw [hg' t htu,add_assoc,← add_div,sub_add_sub_cancel]
      rw [hg t (by omega),show (t:ℝ)-z = (t-u)+(u-z) by ring,add_div,← add_assoc]
      apply add_le_add_left
      apply le_trans _ (hd t (by omega) htm)
      apply add_le_add_right
      apply div_le_div_of_nonneg_left
      · exact sub_nonneg.mpr (by exact_mod_cast (show u ≤ t by omega))
      · exact_mod_cast (show 0 < c+2-j by omega)
      exact_mod_cast (show c+2-j ≤ c+2-i by omega)
    rcases ht with h|h
    · omega
    exact lt_of_le_of_lt (by rw [mul_comm z]; exact Nat.mul_le_mul hz' (by omega)) h

end
end Cascade.Scalar
