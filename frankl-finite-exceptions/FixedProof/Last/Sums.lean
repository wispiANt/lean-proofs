module

public import FixedProof.Last.ChargeB

@[expose] public section

/-! Sums of weights over offsets: `U(s)` and `Λ(s)` by offsets, closeness to the block. -/
open Finset
open scoped BigOperators

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

/-- the summand of `U` at offset `j` -/
noncomputable def up (m d K : ℕ) (F : Finset (Finset (Fin n))) (j : ℕ) : ℝ := weight n d m (K + j) * acc m d F (K + j)
/-- the summand of `Λ` at offset `-l` -/
noncomputable def dn (m d K : ℕ) (F : Finset (Finset (Fin n))) (l : ℕ) : ℝ := weight n d m (K - l) * (1 - acc m d F (K - l))

theorem up_nonneg (j : ℕ) : 0 ≤ up m d K F j := mul_nonneg (weight_nonneg _ _ _ _) (acc_nonneg _ _)
theorem dn_nonneg (l : ℕ) : 0 ≤ dn m d K F l :=
  mul_nonneg (weight_nonneg _ _ _ _) (by linarith [acc_le_one (m := m) (d := d) F (K - l)])

theorem upper_sum (hK : K ≤ d) (s : ℕ) : upper m d K F s = ∑ j ∈ Ioc s (d - K), up m d K F j := by
  unfold upper up
  refine sum_nbij' (fun a => a - K) (fun j => K + j) ?_ ?_ ?_ ?_ ?_
  · intro a ha; simp only [mem_filter, mem_range, mem_Ioc] at ha ⊢; omega
  · intro a ha; simp only [mem_filter, mem_range, mem_Ioc] at ha ⊢; omega
  · intro a ha; simp only [mem_filter, mem_range] at ha; omega
  · intro a ha; simp only [mem_Ioc] at ha; omega
  · intro a ha; simp only [mem_filter, mem_range] at ha; rw [show K + (a - K) = a by omega]

theorem lower_sum (hK : K ≤ d) (s : ℕ) : lower m d K F s = ∑ l ∈ Ico s (K + 1), dn m d K F l := by
  unfold lower dn
  refine sum_nbij' (fun a => K - a) (fun j => K - j) ?_ ?_ ?_ ?_ ?_
  · intro a ha; simp only [mem_filter, mem_range, mem_Ico] at ha ⊢; omega
  · intro a ha; simp only [mem_filter, mem_range, mem_Ico] at ha ⊢; omega
  · intro a ha; simp only [mem_filter, mem_range] at ha; omega
  · intro a ha; simp only [mem_Ico] at ha; omega
  · intro a ha; simp only [mem_filter, mem_range] at ha; rw [show K - (K - a) = a by omega]

theorem lower_ge_sum (hK : K ≤ d) {s L : ℕ} (hL : L ≤ K + 1) : ∑ l ∈ Ico s L, dn m d K F l ≤ lower m d K F s := by
  rw [lower_sum hK]
  exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right hL) fun _ _ _ => dn_nonneg _

theorem lower_nonneg (hK : K ≤ d) (s : ℕ) : 0 ≤ lower m d K F s := by
  rw [lower_sum hK]; exact sum_nonneg fun _ _ => dn_nonneg _
theorem upper_nonneg (hK : K ≤ d) (s : ℕ) : 0 ≤ upper m d K F s := by
  rw [upper_sum hK]; exact sum_nonneg fun _ _ => up_nonneg _

theorem upper_anti (hK : K ≤ d) {s s' : ℕ} (h : s ≤ s') : upper m d K F s' ≤ upper m d K F s := by
  rw [upper_sum hK, upper_sum hK]
  exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left h) fun _ _ _ => up_nonneg _
theorem lower_anti (hK : K ≤ d) {s s' : ℕ} (h : s ≤ s') : lower m d K F s' ≤ lower m d K F s := by
  rw [lower_sum hK, lower_sum hK]
  exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left h) fun _ _ _ => dn_nonneg _

/-- every `l` belongs to `b` offsets `b l + 1, …, b l + b` -/
theorem sum_blocks {b s L : ℕ} (hb : 0 < b) (hsL : s ≤ L) (f g : ℕ → ℝ)
    (h : ∀ l, s ≤ l → l < L → ∀ i, 1 ≤ i → i ≤ b → f (b * l + i) ≤ g l) :
    ∑ j ∈ Ioc (b * s) (b * L), f j ≤ b * ∑ l ∈ Ico s L, g l := by
  induction L, hsL using Nat.le_induction with
  | base => simp
  | succ L hL ih =>
    have h1 := ih fun l a1 a2 => h l a1 (by omega)
    rw [← sum_Ioc_consecutive f (Nat.mul_le_mul_left b hL) (Nat.mul_le_mul_left b (Nat.le_succ L)), sum_Ico_succ_top hL, mul_add]
    refine add_le_add h1 ?_
    have h2 : (Ioc (b * L) (b * (L + 1))).card = b := by rw [Nat.card_Ioc, mul_add, mul_one]; omega
    calc _ ≤ (Ioc (b * L) (b * (L + 1))).card • g L := sum_le_card_nsmul _ _ _ fun j hj => by
          rw [mem_Ioc, mul_add, mul_one] at hj
          have := h L hL (by omega) (j - b * L) (by omega) (by omega)
          rwa [show b * L + (j - b * L) = j by omega] at this
      _ = _ := by rw [h2, nsmul_eq_mul]

theorem below_count (hm : m ≤ n) (hK : K ≤ d) : below n d m K = ((block n d m K).card : ℝ) / n.choose d := by
  unfold below
  rw [sum_congr rfl fun a ha => show weight n d m a = ((slice n m d a).card : ℝ) / n.choose d by
    rw [mem_range] at ha; rw [weight, ite_eq_left (by omega), card_slice hm (by omega)], ← sum_div]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := fun X => (X ∩ inside n m).card) (t := range (K + 1)) (fun X hX => by
      simp only [block, ball, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and, coe_range, Set.mem_Iio] at hX ⊢; omega)]
  push_cast
  refine sum_congr rfl fun a ha => ?_
  congr 2; ext X; simp only [block, ball, mem_filter, mem_slice, mem_univ, true_and, mem_range] at ha ⊢
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩

namespace Cut
variable (c : Cut r n t u d m K h η F)
include c

theorem acc_anti : Antitone (acc m d F) := Last.acc_anti c.sized c.shifted c.hdm c.hd0

/-- closeness in terms of `Λ` and `U` -/
theorem close_lower : lower m d K F 0 ≤ η * below n d m K := by
  classical
  have hc := c.close
  rw [lower_eq c.sized c.hdm c.hd0, below_count c.mn c.hKd, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (le_trans ?_ hc) (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (card_le_card fun X hX => ?_)
  simp only [mem_filter, mem_univ, true_and, add_zero] at hX
  rw [mem_symmDiff]; right
  exact ⟨by simp only [block, ball, mem_filter, mem_univ, true_and]; exact ⟨hX.1, hX.2.1⟩, hX.2.2⟩

theorem close_upper : upper m d K F 0 ≤ η * below n d m K := by
  classical
  have hc := c.close
  rw [upper_eq c.sized c.hdm c.hd0, below_count c.mn c.hKd, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (le_trans ?_ hc) (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (card_le_card fun X hX => ?_)
  simp only [mem_filter, add_zero] at hX
  rw [mem_symmDiff]; left
  exact ⟨hX.1, by simp only [block, ball, mem_filter, mem_univ, true_and, not_and]; omega⟩

/-- `Λ(s)` controls `d_l` for `l ≥ s` in the near range -/
theorem lower_dl {A : ℝ} (hA : 1 ≤ A) (hηA : 32 * r * A * η ≤ 1) {s l : ℕ} (hsl : s ≤ l) (hl : l * HH h m ≤ A) :
    ((l : ℝ) + 1 - s) * (Real.exp (-(2000 * r ^ 2 * A ^ 2)) * weight n d m K * (1 - acc m d F (K - l))) ≤ lower m d K F s := by
  have H0 := c.HH0
  have hlK := (c.log_near hA hηA hl).2.2.1
  have hd0 : 0 ≤ 1 - acc m d F (K - l) := by linarith [acc_le_one (m := m) (d := d) F (K - l)]
  refine le_trans ?_ (lower_ge_sum c.hKd (s := s) (L := l + 1) (by omega))
  have h1 : ((Ico s (l + 1)).card : ℝ) = (l : ℝ) + 1 - s := by rw [Nat.card_Ico, Nat.cast_sub (by omega)]; push_cast; ring
  rw [← h1, ← nsmul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun i hi => ?_
  rw [mem_Ico] at hi
  have h2 := (c.weight_near hA hηA (j := i) (le_trans (by gcongr; omega) hl) (.inr rfl)).1
  have h3 : acc m d F (K - i) ≤ acc m d F (K - l) := c.acc_anti (by omega)
  exact mul_le_mul h2 (by linarith) hd0 (weight_nonneg _ _ _ _)

end Cut
end Last
