module
public import OneEighth.Near
public import OneEighth.Products

@[expose] public section
/-! The four alternatives for a down-closed family of density one eighth. -/
namespace FangHuang
open Finset
variable {n : ℕ}

/-- The four alternatives, in terms of `W₁ = w`, `W₃ = v`, `W_n = p` and the parity sum `τ`. -/
def Alt (n : ℕ) (w v p τ : ℝ) : Prop :=
  w ≤ 13/5 ∨
  (w ≤ 73/25 ∧ w + τ/2 ≤ 3 ∧ 2*w + τ/2 ≤ 146/25) ∨
  (w ≤ 47/16 ∧ w + τ/2 ≤ 3 ∧ p * (n-3) ≤ 11/50 ∧ 1 - v ≤ 11/50 + (3-w)) ∨
  (w + τ/2 ≤ 3 ∧ 1 - v ≤ 6 * (3-w) ∧ p ≤ 3/10 * (3-w))

theorem top_level (F : Finset (Vertex n)) (hd : DownClosed F) (Q : Finset (Fin n)) :
    coe F univ ^ 2 * (Qᶜ).card ≤ ∑ i ∈ Qᶜ, coe F {i}^2 := by
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i _ => ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_coe_le F hd univ i (mem_univ i)) 2

theorem top_le (F : Finset (Vertex n)) (hd : DownClosed F) : lev F n * n ≤ lev F 1 := by
  have := top_level F hd ∅
  simpa [lev_top, lev_one] using this

theorem first_le_three (F : Finset (Vertex n)) (hF : (2 : ℝ)^n = 8 * F.card) (hd : DownClosed F) :
    lev F 1 ≤ 3 := by
  by_contra hcon
  push Not at hcon
  rw [lev_one] at hcon
  set W := ∑ i, coe F {i}^2 with hW
  have hW0 : 0 < W := by linarith
  let l := √(3/W)
  have l0 : 0 ≤ l := Real.sqrt_nonneg _
  have l2 : l^2 * W = 3 := by rw [Real.sq_sqrt (by positivity)]; field_simp
  have l1 : l ≤ 1 := Real.sqrt_le_one.mpr (by rw [div_le_one hW0]; exact hcon.le)
  let b : Fin n → ℝ := fun i => l * coe F {i}
  have hb : ∑ i, b i^2 = 3 := by
    rw [← l2, hW, mul_sum]; exact sum_congr rfl fun i _ => by simp only [b]; ring
  have h := first_level F hF b
  have e : ∑ i, b i * coe F {i} = l * W := by
    rw [hW, mul_sum]; exact sum_congr rfl fun i _ => by simp only [b]; ring
  have g := (products b (fun i => mul_nonneg l0 (coe_nonneg F hd i))
    (fun i => (mul_le_of_le_one_left (coe_nonneg F hd i) l1).trans (coe_le_one F {i})) 3 _ hb.symm
    (by norm_num) le_rfl rfl).1
  unfold prodA prodB at g
  rw [e, hb] at h
  have t := tau_nonneg F hF
  have : l * W ≤ 3 := by linarith
  have : (l*W)^2 = 3 * W := by rw [← l2]; ring
  nlinarith [mul_nonneg l0 hW0.le]

theorem four_cases (F : Finset (Vertex n)) (hn : 4 ≤ n) (hF : (2 : ℝ)^n = 8 * F.card)
    (hd : DownClosed F) : Alt n (lev F 1) (lev F 3) (lev F n) (tau F) := by
  have h3 := first_le_three F hF hd
  have t0 := tau_nonneg F hF
  unfold Alt
  by_cases h26 : lev F 1 ≤ 13/5
  · exact Or.inl h26
  right
  push Not at h26
  let a : Fin n → ℝ := fun i => coe F {i}
  have a0 : ∀ i, 0 ≤ a i := coe_nonneg F hd
  have a1 : ∀ i, a i ≤ 1 := fun i => coe_le_one F {i}
  have hW : lev F 1 = ∑ i, a i^2 := lev_one F
  have h := first_level F hF a
  obtain ⟨G, hG⟩ : ∃ G, G = 27/200 * (1 + prodB a) - 4/Real.pi * prodA a := ⟨_, rfl⟩
  have hg : lev F 1 ≤ 3 - tau F/2 - G := by
    have e : ∑ i, a i * coe F {i} = lev F 1 := by
      rw [hW]; exact sum_congr rfl fun i _ => by simp only [a]; ring
    rw [e, ← hW] at h
    change _ ≤ 2 - tau F/4 + 1/2 * (lev F 1 - 1 + 4/Real.pi * prodA a - 27/200 * (1 + prodB a)) at h
    rw [hG]; linarith
  obtain ⟨g0, g⟩ := products a a0 a1 _ G hW h26.le h3 hG
  rcases g with g | g | ⟨hQ, hu, g⟩
  · exact Or.inl ⟨by linarith, by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith, by linarith⟩
  right
  set Q := big a
  have hoff := off_eq a
  rw [← hW, hQ] at hoff
  push_cast at hoff
  have hsplit : ∑ i ∈ Q, a i^2 + ∑ i ∈ Qᶜ, a i^2 = lev F 1 := by
    rw [hW]; exact sum_add_sum_compl Q _
  have hTu : ∑ i ∈ Qᶜ, a i^2 ≤ off a := by
    calc _ = ∑ i ∈ Qᶜ, (a i - near a i)^2 := by
          refine sum_congr rfl fun i hi => ?_
          have : ¬ (1/2 < a i) := by simpa [Q, big] using hi
          rw [near, ite_eq_right this, sub_zero]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have hcard : ((Qᶜ).card : ℝ) = n - 3 := by
    rw [card_compl, Fintype.card_fin, hQ, Nat.cast_sub (by omega)]; norm_num
  obtain ⟨i, j, k, hij, hik, hjk, hQe⟩ := card_eq_three.mp hQ
  have htri := triple_ge F hF Q hQ i j k hij hik hjk hQe
  obtain ⟨s, hs⟩ : ∃ s, s = 3 - ∑ i ∈ Q, a i := ⟨_, rfl⟩
  change ∑ i ∈ Q, a i - 2 ≤ coe F Q at htri
  have hs0 : 0 ≤ s := by
    have : ∑ i ∈ Q, a i ≤ ∑ _i ∈ Q, (1:ℝ) := sum_le_sum fun i _ => a1 i
    simp [hQ] at this; linarith
  have hv : 1 - 2 * s ≤ lev F 3 := by
    have : coe F Q ^ 2 ≤ lev F 3 := by
      unfold lev
      exact single_le_sum (f := fun s => coe F s ^ 2) (fun _ _ => sq_nonneg _)
        (mem_filter.mpr ⟨mem_univ _, hQ⟩)
    have h1 : 1 - s ≤ coe F Q := by linarith
    have h2 : 0 ≤ 1 - s := by linarith
    have := pow_le_pow_left₀ h2 h1 2
    nlinarith
  by_cases hs1 : s ≤ 1/10
  · right
    have hs1' := hs1
    rw [hs] at hs1'
    have T := tail_bound F hF Q hQ hs1'
    change ∑ i ∈ Qᶜ, a i^2 ≤ 31/20 * (3 - ∑ i ∈ Q, a i) at T
    rw [← hs] at T
    have hsq : ∑ i ∈ Q, a i^2 ≤ 3 - 2*s + s^2 := by
      have sum3 (f : Fin n → ℝ) : ∑ i ∈ Q, f i = f i + (f j + f k) := by
        rw [hQe, sum_insert (by simp [hij, hik]), sum_pair hjk]
      rw [hs, sum3, sum3]
      have p1 := mul_nonneg (sub_nonneg.mpr (a1 i)) (sub_nonneg.mpr (a1 j))
      have p2 := mul_nonneg (sub_nonneg.mpr (a1 i)) (sub_nonneg.mpr (a1 k))
      have p3 := mul_nonneg (sub_nonneg.mpr (a1 j)) (sub_nonneg.mpr (a1 k))
      nlinarith
    have hdel : 35/100 * s ≤ 3 - lev F 1 := by nlinarith
    have hp : lev F n ≤ s^2 := by
      rw [lev_top, ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have := abs_coe_near F hF Q hQ univ (fun h => by
        have := card_le_card h
        rw [card_univ, Fintype.card_fin, hQ] at this; omega)
      rw [hs]; exact this
    exact ⟨by linarith, by linarith, by nlinarith⟩
  · left
    have hw : lev F 1 ≤ 47/16 := by
      rcases g with g | g | g
      · exact absurd (hs ▸ g) hs1
      · linarith
      · linarith
    refine ⟨hw, by linarith, ?_, by linarith⟩
    rw [lev_top, ← hcard]
    exact ((top_level F hd Q).trans hTu).trans hu

end FangHuang
