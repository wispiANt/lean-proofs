module
public import CrossMany.Induction
@[expose] public section
noncomputable section
open EF EF.Weighted Finset EMC Unequal
open ThreeWise (degree count)
namespace CrossMany

def missing {n : ℕ} (E : Family n) (w : ℝ) (k : ℕ) :=
  (ThreeWise.bin n k - count E k)*w^k

theorem missing_nonneg {n : ℕ} (E : Family n) {w : ℝ} (hw : 0 < w) (k : ℕ) :
    0 ≤ missing E w k := mul_nonneg (sub_nonneg.mpr (ThreeWise.count_le _ _)) (pow_pos hw _).le

-- Strengthen Unequal.rate_shadow by retaining the missing mass at the cap.
variable {n : ℕ} {E : Family n} {p : Fin n} {c : ℝ}
theorem shadow {w ρ : ℝ} {k : ℕ} (hw : 0 < w) (hr : Right E)
    (hp : ∀ i, i ≤ p) (cap : ∀ X ∈ E, Thin c X → X.card ≤ k) (hn : 0 < n)
    (hk : (k:ℝ) ≤ c*n) (hf : deg w E p ≤ ρ*EF.weight w E) :
    EF.weight w E*(c-ρ) + missing E w k*(c-k/n) ≤ EF.S w n k*(c-z w n k) := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have h1 (i : ℕ) (_hi : i ≤ k) :
      (n:ℝ)*(c*count E i - degree (layer i univ ∩ E) p) ≤ (count E i:ℝ) * (c*n-i) := by
    have h := ThreeWise.total_degree (ThreeWise.layer_right hr i) hp
    rw [sum_const_nat (m := i) (fun X hx => (mem_powersetCard.mp (mem_inter.mp hx).1).2)] at h
    have h0 : (count E i:ℝ)*i ≤ (n:ℝ)*degree (layer i univ ∩ E) p := by exact_mod_cast h
    linarith only [h0]
  have h2 (i : ℕ) (hi : k < i) : c*count E i - degree (layer i univ ∩ E) p ≤ 0 := by
    apply sub_nonpos.mpr
    exact rate_degree (ThreeWise.layer_right hr i) hp fun X hx hs => by
      obtain ⟨h,hx⟩ := mem_inter.mp hx
      have := cap X hx hs
      rw [(mem_powersetCard.mp h).2] at this
      omega
  have hh : (n:ℝ)*(c*EF.weight w E - deg w E p) ≤
      c*n*EF.S w n k - moment w n k 1 - missing E w k*(c*n-k) := by
    rw [layers w E (show n ≤ k+n by omega),deg_layers w E p (show n ≤ k+n by omega),
      mul_sum,← sum_sub_distrib,mul_sum,show range (k+n+1) = range (k+1+n) by congr 1; omega,
      sum_range_add]
    refine add_le_of_le_of_nonpos ?_ (sum_nonpos fun i _ => by
      rw [← mul_assoc c,← sub_mul]
      exact mul_nonpos_of_nonneg_of_nonpos np.le
        (mul_nonpos_of_nonpos_of_nonneg (h2 _ (by omega)) (by positivity)))
    unfold EF.S moment
    rw [mul_sum,← sum_sub_distrib]
    rw [sum_range_succ, sum_range_succ,add_sub_assoc]
    apply add_le_add
    · refine sum_le_sum fun i hi => ?_
      have le : i ≤ k := (mem_range.mp hi).le
      have b := mul_le_mul_of_nonneg_right (h1 i le) (pow_pos hw i).le
      have h2 : 0 ≤ c*n-i := sub_nonneg.mpr (le_trans (by exact_mod_cast le) hk)
      have d := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (ThreeWise.count_le E i) h2) (pow_pos hw i).le
      unfold ThreeWise.bin at d
      linarith only [b,d]
    · have b := mul_le_mul_of_nonneg_right (h1 k le_rfl) (pow_pos hw k).le
      unfold missing ThreeWise.bin
      linarith only [b]
  have ez : z w n k*(n*EF.S w n k) = moment w n k 1 :=
    div_mul_cancel₀ _ (mul_pos np (S_pos hw _ _)).ne'
  apply le_of_mul_le_mul_left _ np
  rw [← ez] at hh
  rw [mul_add,mul_left_comm _ (missing E w k),mul_sub (n:ℝ) c,mul_div_cancel₀ _ np.ne']
  linarith only [hh,mul_le_mul_of_nonneg_left hf np.le]

end CrossMany
