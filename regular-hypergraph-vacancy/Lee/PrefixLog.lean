module

public import Lee.Product
public import Lee.Partition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Lee
open Real Finset
variable {α : Type} [DecidableEq α] {V : Finset α} {H : Finset (Finset α)}
  {q d m : ℕ} {z Z₀ x : ℝ}

noncomputable def stageCost (q : ℕ) (Z₀ D : ℝ) :=
  (2*density q*√(cutoff q) + Z₀ + log D + 10)/√D

lemma stage_charge {N D : ℝ} (q : ℕ) (hd : 1 ≤ D) (hdn : D ≤ N) (hz : 0 ≤ Z₀) :
    2*N*slack q D + Z₀ + log D + 2*log N + 3 + log 2 ≤ N*stageCost q Z₀ D := by
  have hn := hd.trans hdn
  have hd' : 0 < D := by linarith
  have hn' : 0 < N := by linarith
  have ha : √N ≤ N/√D := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hdn) (sqrt_nonneg _)).trans_eq
      (by rw [← sq,sq_sqrt hn'.le])
  have hb : 1 ≤ √N := by simpa using sqrt_le_sqrt hn
  have hc := log_le_rpow_div hn'.le (by norm_num : (0 : ℝ) < 1/2)
  rw [← sqrt_eq_rpow] at hc
  have he := le_mul_of_one_le_right (show 0 ≤ Z₀+log D by exact add_nonneg hz (log_nonneg hd))
    (hb.trans ha)
  have hf := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  unfold stageCost slack
  simp only [div_eq_mul_inv] at *
  linarith only [ha,hb,hc,he,hf]

lemma log_prefix_weight {F : Finset (Finset (Finset α))} (hf : F ⊆ matchings H)
    (hne : F.Nonempty) (hm : ∀ P ∈ F, P.card = m)
    (hz : 0 < z) {w b : ℝ} (hw : 0 < w)
    (hl : ∀ P ∈ F, b ≤ log (Z (residual H P) w)) :
    log F.card + m * log z + b ≤ log (Z H (z+w)) := by
  have hc : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  rw [le_log_iff_exp_le (Z_pos (add_pos hz hw)),exp_add,exp_add,exp_log hc,exp_nat_mul,exp_log hz,
    mul_assoc,← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum ?_) (prefix_weight hf hz.le hw.le)
  intro P hp
  rw [hm P hp]
  exact mul_le_mul_of_nonneg_left ((le_log_iff_exp_le (Z_pos hw)).mp (hl P hp)) (by positivity)

omit [DecidableEq α] in
lemma log_prefix_alone {F : Finset (Finset (Finset α))} (hf : F ⊆ matchings H)
    (hne : F.Nonempty) (hm : ∀ P ∈ F, P.card = m) (hz : 0 < z) :
    log F.card + m * log z ≤ log (Z H z) := by
  have hc : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  rw [le_log_iff_exp_le (Z_pos hz),exp_add,exp_log hc,exp_nat_mul,exp_log hz,
    ← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hf (f := fun M => z^M.card)
    (fun _ _ _ => by positivity))
  exact sum_le_sum fun P h => by rw [hm P h]

theorem prefix_log (g : Regular V H (q+1) d) (hq : 1 ≤ q) (hd : 0 < d) (hv : V.Nonempty)
    (hs : slack q d ≤ 1/2) (hz : 0 < z) (hz' : z ≤ Z₀) (hx : 1/2 ≤ x) (hx' : x < 1)
    (hm : (m : ℝ) ≤ V.card*(1-x)/(q+1 : ℝ)) (hm' : V.card*(1-x)/(q+1 : ℝ) ≤ m+1) :
    (good q d V H m).Nonempty ∧
    V.card*(potential q d z x - stageCost q Z₀ d) ≤
      log (good q d V H m).card + m*log z := by
  have hn : (1 : ℝ) ≤ V.card := by exact_mod_cast card_pos.mpr hv
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdn : (d : ℝ) ≤ V.card := by exact_mod_cast order_ge (by omega) g hv
  have hm₁ := (le_div_iff₀ (by positivity)).mp hm
  have hm₂ : ((q : ℝ)+1)*m ≤ V.card/2 := by nlinarith
  obtain ⟨ha,hb⟩ := good_count g hq hd hv hs hm₂
  have hc := mul_pos (by norm_num : (0 : ℝ) < 1/2) hb
  have he := log_le_log hc ha
  rw [log_mul (by norm_num) hb.ne',log_div (by norm_num) (by norm_num),log_one] at he
  refine ⟨card_pos.mp (by exact_mod_cast hc.trans_le ha),?_⟩
  linarith only [round_product hn hd' hz hz' hx hx' hs hm hm',
    stage_charge q hd' hdn (hz.trans_le hz').le,he]

theorem terminal (g : Regular V H (q+1) d) (hq : 1 ≤ q) (hd : 0 < d) (hv : V.Nonempty)
    (hs : slack q d ≤ 1/2) (hz : 0 < z) (hz' : z ≤ Z₀) (hx : 1/2 ≤ x) (hx' : x < 1) :
    V.card*(potential q d z x - stageCost q Z₀ d) ≤ log (Z H z) := by
  have hu : 0 ≤ V.card*(1-x)/(q+1 : ℝ) := by have := sub_pos.mpr hx'; positivity
  obtain ⟨ha,hb⟩ := prefix_log g hq hd hv hs hz hz' hx hx' (Nat.floor_le hu)
    (Nat.lt_floor_add_one _).le
  exact hb.trans (log_prefix_alone (filter_subset _ _) ha (fun P h => (mem_filter.mp h).2.1) hz)

end Lee
