module

public import Chet.Root

@[expose] public section

namespace Chet
noncomputable section
open PowerSeries Finset

variable {G H : Series} {m : ℕ} {r : ℝ}

theorem pos_H (h0 : 0 < coeff 0 H) (g0 : coeff 0 G = 1)
    (hg : Through (m-1) (H*G) (C r))
    (gn : ∀ k, 0 < k → k < m → coeff k G < 0) :
    ∀ k < m, 0 < coeff k H := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases z : k = 0
    · rwa [z]
    have e := hg k (by omega)
    rw [convolution,sum_range_succ,Nat.sub_self,g0,mul_one,coeff_C,ite_eq_right z] at e
    have n : (∑ j ∈ range k, coeff j H * coeff (k-j) G) < 0 := by
      apply sum_neg
      · intro j hj
        have jlt := mem_range.mp hj
        exact mul_neg_of_pos_of_neg (ih j jlt (by omega)) (gn _ (by omega) (by omega))
      · exact ⟨0, mem_range.mpr (by omega)⟩
    linarith

theorem coeff_pow_nonneg (h : ∀ k ≤ m, 0 ≤ coeff k H) (n : ℕ) :
    ∀ k ≤ m, 0 ≤ coeff k (H^n) := by
  induction n with
  | zero =>
    intro i _
    rw [pow_zero,coeff_one]
    split <;> simp
  | succ n ih =>
    intro k hk
    rw [pow_succ, convolution]
    exact sum_nonneg fun j hj =>
      mul_nonneg (ih j (by simp at hj; omega)) (h _ (by omega))

theorem coeff_pow_pos (h : ∀ k < m, 0 < coeff k H) (n : ℕ) (hn : 0 < n) :
    ∀ k < m, 0 < coeff k (H^n) := by
  obtain _|n := n
  · omega
  intro k hk
  rw [pow_succ, convolution]
  have hh : ∀ i ≤ k, 0 ≤ coeff i H := fun i hi => (h i (by omega)).le
  apply sum_pos'
  · exact fun j hj => mul_nonneg (Chet.coeff_pow_nonneg hh n j (by simp at hj; omega)) (hh _ (by omega))
  · refine ⟨0,mem_range.mpr (by omega),?_⟩
    rw [coeff0_pow,Nat.sub_zero]
    exact mul_pos (_root_.pow_pos (h _ (by omega)) _) (h k hk)

def geom : Series := PowerSeries.mk fun _ => 1

theorem weight_geom : weight * (1-X) = geom := by
  ext k
  rw [mul_sub,mul_one,map_sub]
  cases k with
  | zero => rw [coeff_zero_mul_X]; simp [weight,geom]
  | succ k => rw [shift]; simp [weight,geom]

theorem geom_coeff (F : Series) (i : ℕ) :
    coeff i (F*geom) = ∑ j ∈ range (i+1), coeff j F := by
  rw [convolution]
  simp only [geom,coeff_mk,mul_one]

def W (a : ℝ) (G : Series) : Series := C a * (G*geom) - geom

theorem coeff_W (a : ℝ) (G : Series) (k : ℕ) :
    coeff k (W a G) = a * (∑ j ∈ range (k+1), coeff j G) - 1 := by
  rw [W,map_sub,coeff_C_mul,geom_coeff,geom,coeff_mk]

variable {S : Series} {a : ℝ}

theorem W_last (hm : 0 < m) (h : Identity m m a S G) :
    (m:ℝ) * coeff (m-1) (W a G) = coeff (m-1) S := by
  unfold Identity at h
  obtain _|n := m
  · omega
  have e := h.mul (1-X) (n+1) le_rfl
  have f : (weight - C a * (G*weight*X))*(1-X) = geom - C a * (G*geom) * X := by
    rw [← weight_geom]
    ring
  rw [mul_assoc (C _),f,mul_sub _ 1,mul_one,map_sub,shift,
      map_sub, map_sub, coeff_C_mul, coeff_D, coeff_C_mul, coeff_D,
      coeff_C_mul,map_sub,shift,geom,coeff_mk] at e
  rw [Nat.add_sub_cancel,W,map_sub,geom,coeff_mk]
  push_cast at e ⊢
  linarith

theorem W_pos (hm : 0 < m) (ha : 0 < a) (h : Identity m m a S G)
    (sp : 0 < coeff (m-1) S) (gn : ∀ k, 0 < k → k < m → coeff k G < 0) :
    ∀ i < m, 0 < coeff i (W a G) := by
  have last : 0 < coeff (m-1) (W a G) := by
    apply pos_of_mul_pos_right _ (Nat.cast_nonneg m)
    rwa [W_last hm h]
  intro i hi
  have il : i ≤ m-1 := by omega
  clear hi
  induction il using Nat.decreasingInduction with
  | self => exact last
  | of_succ i him ih =>
    have p := ih
    rw [coeff_W,sum_range_succ] at p
    rw [coeff_W]
    linarith [mul_neg_of_pos_of_neg ha (gn (i+1) (by omega) (by omega))]

theorem border_eq (hg : Through (m-1) (H*G) (C r)) (ra : r*a = 1) (i : ℕ) (hi : i < m) :
    coeff i (H*W a G) = 1 - ∑ j ∈ range (i+1), coeff j H := by
  have e := (hg.mul (C a)).mul geom
  rw [← map_mul,ra,map_one,one_mul] at e
  rw [W,mul_sub,map_sub,geom_coeff,
    show H*(C a*(G*geom)) = H*G*C a*geom by ring,e i (by omega), geom,coeff_mk]

end
end Chet
