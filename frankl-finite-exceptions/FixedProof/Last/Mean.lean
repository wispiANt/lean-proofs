module

public import FixedProof.Last.Moments
public import FixedProof.Last.DesignC

@[expose] public section

/-! Lemma 30, step (1): `E T ≥ - C H S² - U(L) / W₀`. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

theorem sum_Ioc_int (b L : ℕ) (f : ℤ → ℝ) : ∑ j ∈ Ioc (-(b : ℤ)) L, f j = ∑ l ∈ range b, f (-(l : ℤ)) + ∑ j ∈ range L, f ((j + 1 : ℕ) : ℤ) := by
  have e1 : Ioc (-(b : ℤ)) L = Ioc (-(b : ℤ)) 0 ∪ Ioc 0 (L : ℤ) := (Ioc_union_Ioc_eq_Ioc (by omega) (by omega)).symm
  rw [e1, sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  congr 1
  · refine sum_nbij' (fun j => (-j).toNat) (fun l => -(l : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_Ioc] at hj; rw [mem_range]; omega
    · intro l hl; rw [mem_range] at hl; rw [mem_Ioc]; omega
    · intro j hj; rw [mem_Ioc] at hj; omega
    · intro l _; omega
    · intro j hj; rw [mem_Ioc] at hj; congr 1; omega
  · refine sum_nbij' (fun j => (j - 1).toNat) (fun l => ((l + 1 : ℕ) : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_Ioc] at hj; rw [mem_range]; omega
    · intro l hl; rw [mem_range] at hl; rw [mem_Ioc]; omega
    · intro j hj; rw [mem_Ioc] at hj; omega
    · intro l _; omega
    · intro j hj; rw [mem_Ioc] at hj; congr 1; omega

/-- `E T = Σ_{0 < j ≤ L} p_j - Σ_{l < b L} d_l` -/
theorem mean_eq (L : ℕ) : avg n m (fun σ => (cutoff r m d K L F σ : ℝ)) =
    ∑ j ∈ range L, acc m d F (K + (j + 1)) - ∑ l ∈ range ((r - 1) * L), (1 - acc m d F (K - l)) := by
  have hb : -((r - 1 : ℕ) * L : ℤ) = -(((r - 1) * L : ℕ) : ℤ) := by push_cast; ring
  have e : ∀ σ : Equiv.Perm (Fin n), (cutoff r m d K L F σ : ℝ) = ∑ j ∈ range L, ind F (chain m d σ (K + (j + 1))) -
      ∑ l ∈ range ((r - 1) * L), (1 - ind F (chain m d σ (K - l))) := fun σ => by
    rw [cutoff_eq, hb, sum_Ioc_int, sum_sub_distrib]
    have a1 : ∑ l ∈ range ((r - 1) * L), ind F (chain m d σ (rank K (-(l : ℤ)))) = ∑ l ∈ range ((r - 1) * L), ind F (chain m d σ (K - l)) :=
      sum_congr rfl fun l _ => by rw [rank_neg]
    have a2 : ∑ j ∈ range L, ind F (chain m d σ (rank K ((j + 1 : ℕ) : ℤ))) = ∑ j ∈ range L, ind F (chain m d σ (K + (j + 1))) :=
      sum_congr rfl fun j _ => by rw [rank_nat]
    rw [a1, a2, sum_const, card_range, nsmul_eq_mul]
    rw [mul_one, Nat.cast_mul]
    ring
  have b1 : ∀ j ∈ range L, acc m d F (K + (j + 1)) = avg n m fun σ => ind F (chain m d σ (K + (j + 1))) := fun j _ => by rw [acc_avg]
  have b2 : ∀ l ∈ range ((r - 1) * L), 1 - acc m d F (K - l) = avg n m fun σ => 1 - ind F (chain m d σ (K - l)) := fun l _ => by
    rw [avg_sub, avg_const, acc_avg]
  rw [avg_congr fun σ _ => e σ, avg_sub, avg_sum, avg_sum, sum_congr rfl b1, sum_congr rfl b2]

namespace Cut

/-- Lemma 30, step (1) -/
theorem mean_ge (c : Cut r n t u d m K h η F) (hs : 1000000 * r * η ≤ 1) {S C : ℝ} (hS : 1 ≤ S) (hC : 0 ≤ C) {L : ℕ}
    (hLH : (((r - 1) * L : ℕ) : ℝ) * HH h m ≤ 1)
    (hf : ∀ y < (r - 1) * L, (acc m d F (K + (y + 1)) + (1 - acc m d F (K - y))) * (1 + y / S) ^ 3 ≤ C) :
    -(upper m d K F L / weight n d m K + 8000 * r ^ 2 * Real.exp (2000 * r ^ 2) * HH h m * C * S ^ 2) ≤
      avg n m fun σ => (cutoff r m d K L F σ : ℝ) := by
  have hr := c.hr; have r3 := c.r3; have w0 := c.W0; have H0 := c.HH0; have hKd := c.hKd
  have hbL : L ≤ (r - 1) * L := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨b, hb⟩ : ∃ b, b = (r - 1) * L := ⟨_, rfl⟩
  rw [mean_eq]
  rw [← hb] at hLH hf hbL ⊢
  obtain ⟨e₀, he₀⟩ : ∃ e₀, e₀ = 2000 * (r : ℝ) ^ 2 * Real.exp (2000 * r ^ 2) := ⟨_, rfl⟩
  have e0 : 0 ≤ e₀ := by rw [he₀]; positivity
  have near : ∀ {y a : ℕ}, y ≤ b → (a = K + y ∨ a = K - y) →
      |weight n d m a - weight n d m K| ≤ e₀ * HH h m * weight n d m K * y := fun {y a} hy ha => by
    have := (c.weight_near le_rfl (c.near_hη hs) (j := y) (le_trans (by gcongr) hLH) ha).2.2
    refine this.trans (le_of_eq ?_)
    rw [he₀]; norm_num; ring
  have bK : b ≤ K := (c.log_near le_rfl (c.near_hη hs) hLH).2.2.1
  have Ld : K + L ≤ d := (c.log_near le_rfl (c.near_hη hs) (j := L) (le_trans (by gcongr) hLH)).2.1
  -- the size of `F`
  have h0 := c.charge 0
  rw [mul_zero] at h0
  have h1 : ∑ l ∈ range b, dn m d K F l ≤ lower m d K F 0 := by
    have := lower_ge_sum (F := F) (m := m) hKd (s := 0) (L := b) (by omega); rwa [← range_eq_Ico] at this
  have h2 : upper m d K F 0 = ∑ j ∈ range L, up m d K F (j + 1) + upper m d K F L := by
    rw [upper_sum hKd, upper_sum hKd, ← sum_Ioc_consecutive _ (Nat.zero_le L) (by omega : L ≤ d - K)]
    congr 1
    rw [← Finset.Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]; simp [add_comm]
  have pu : ∀ j ∈ range L, up m d K F (j + 1) ≤ weight n d m K * acc m d F (K + (j + 1)) + e₀ * HH h m * weight n d m K * ((j + 1 : ℕ) * acc m d F (K + (j + 1))) := fun j hj => by
    have p0 := acc_nonneg (m := m) (d := d) F (K + (j + 1))
    have := (abs_le.mp (near (by have := mem_range.mp hj; omega : j + 1 ≤ b) (.inl rfl))).2
    unfold up
    calc _ ≤ (weight n d m K + e₀ * HH h m * weight n d m K * (j + 1 : ℕ)) * acc m d F (K + (j + 1)) := by gcongr; linarith
      _ = _ := by ring
  have pl : ∀ l ∈ range b, weight n d m K * (1 - acc m d F (K - l)) - e₀ * HH h m * weight n d m K * (l * (1 - acc m d F (K - l))) ≤ dn m d K F l := fun l hl => by
    have p0 : 0 ≤ 1 - acc m d F (K - l) := by linarith [acc_le_one (m := m) (d := d) F (K - l)]
    have := (abs_le.mp (near (mem_range.mp hl).le (.inr rfl))).1
    unfold dn
    calc _ = (weight n d m K - e₀ * HH h m * weight n d m K * l) * (1 - acc m d F (K - l)) := by ring
      _ ≤ _ := by gcongr; linarith
  have s1 := sum_le_sum pu
  have s2 := sum_le_sum pl
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at s1
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at s2
  have s3 : ∑ j ∈ range L, ((j + 1 : ℕ) : ℝ) * acc m d F (K + (j + 1)) + ∑ l ∈ range b, (l : ℝ) * (1 - acc m d F (K - l)) ≤ 4 * C * S ^ 2 := by
    have t1 := sum_tail hS hC 1 b (fun y => acc m d F (K + (y + 1)) + (1 - acc m d F (K - y))) hf
    refine le_trans ?_ (t1.trans (le_of_eq (by push_cast; ring)))
    have t2 : ∑ j ∈ range L, ((j + 1 : ℕ) : ℝ) * acc m d F (K + (j + 1)) ≤ ∑ j ∈ range b, ((j + 1 : ℕ) : ℝ) * acc m d F (K + (j + 1)) :=
      sum_le_sum_of_subset_of_nonneg (range_mono hbL) fun j _ _ => mul_nonneg (by positivity) (acc_nonneg _ _)
    refine (add_le_add_left t2 _).trans ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    have p0 := acc_nonneg (m := m) (d := d) F (K + (y + 1))
    have p1 : 0 ≤ 1 - acc m d F (K - y) := by linarith [acc_le_one (m := m) (d := d) F (K - y)]
    have y0 : (0 : ℝ) ≤ y := by positivity
    push_cast; nlinarith [mul_nonneg y0 p0, mul_nonneg y0 p1]
  have key : -(upper m d K F L) - e₀ * HH h m * weight n d m K * (4 * C * S ^ 2) ≤ weight n d m K *
      (∑ j ∈ range L, acc m d F (K + (j + 1)) - ∑ l ∈ range b, (1 - acc m d F (K - l))) := by
    have := mul_le_mul_of_nonneg_left s3 (by positivity : 0 ≤ e₀ * HH h m * weight n d m K)
    rw [mul_add] at this; rw [mul_sub]; linarith
  have e : -(upper m d K F L / weight n d m K + 8000 * r ^ 2 * Real.exp (2000 * r ^ 2) * HH h m * C * S ^ 2) =
      (-(upper m d K F L) - e₀ * HH h m * weight n d m K * (4 * C * S ^ 2)) / weight n d m K := by
    rw [he₀]; field_simp; ring
  rw [e, div_le_iff₀ w0]; linarith only [key]

end Cut
end Last
