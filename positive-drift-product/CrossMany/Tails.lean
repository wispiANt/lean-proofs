module
public import CrossMany.Statements
public import Many.WeightedBall
@[expose] public section
noncomputable section
open EF EF.Weighted Finset
namespace CrossMany
variable {s a : ℕ} {p θ : ℝ}

theorem odds_pos (hp : 0 < p ∧ p < 1) : 0 < odds p := div_pos (sub_pos.mpr hp.2) hp.1

theorem mean_z (hp : 0 < p ∧ p < 1) (hs : 0 < s) (a : ℕ) :
    mean p s a = z (odds p) s a * s := by
  have nn : (0:ℝ) < s := by exact_mod_cast hs
  have e := S_pos (odds_pos hp) s a
  unfold mean z
  rw [div_mul_eq_mul_div, mul_comm (s:ℝ), mul_div_mul_right _ _ nn.ne']
  unfold moment
  simp only [pow_one]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem full_z (hp : 0 < p ∧ p < 1) (hs : 0 < s) : z (odds p) s s = 1-p := by
  have h := z_identity (odds_pos hp) hs s
  have e : S (odds p) s (s+1) = S (odds p) s s := by simp [S_succ]
  have m : moment (odds p) s (s+1) 1 = moment (odds p) s s 1 := by
    simp [moment,sum_range_succ _ (s+1)]
  have f : z (odds p) s (s+1) = z (odds p) s s := by unfold z; rw [m,e]
  rw [e,f,← mul_assoc] at h
  have u := mul_right_cancel₀ (S_pos (odds_pos hp) s s).ne' h
  have := hp.1
  unfold odds at u ⊢
  field_simp at u
  linarith

theorem rate_range (hp : 0 < p ∧ p < 1) (ht : 0 < θ ∧ θ < 1) :
    0 < rate p θ ∧ rate p θ < 1-p := by
  have h := mul_pos (sub_pos.mpr hp.2) ht.1
  refine ⟨div_pos h (add_pos hp.1 h), (div_lt_iff₀ (add_pos hp.1 h)).mpr ?_⟩
  linarith [mul_pos (mul_pos (sub_pos.mpr hp.2) hp.1) (sub_pos.mpr ht.2)]

theorem backward (hp : 0 < p ∧ p < 1) (ht : 0 < θ ∧ θ < 1) (hs : 0 < s)
    (h : z (odds p) s (a+1) ≤ rate p θ) :
    S (odds p) s a ≤ θ * S (odds p) s (a+1) := by
  have w := odds_pos hp
  have m := (z_mono w hs (Nat.le_succ a)).trans h
  have b := (rate_range hp ht).2
  have hh : 0 < odds p * (1-rate p θ) := mul_pos w (by linarith [hp.1])
  have id : odds p * (1-rate p θ) * θ = rate p θ := by
    have := hp.1
    have := add_pos hp.1 (mul_pos (sub_pos.mpr hp.2) ht.1)
    unfold odds rate
    field_simp
    ring
  apply le_of_mul_le_mul_left _ hh
  rw [← mul_assoc _ θ,id]
  have g := z_identity w hs a
  linarith only [g, mul_le_mul_of_nonneg_right h (S_pos w s (a+1)).le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m (S_pos w s a).le) w.le]

theorem deficit_sum (w : ℝ) (s a : ℕ) :
    ∑ j ∈ range a, S w s j = a * S w s a - moment w s a 1 := by
  induction a with
  | zero => simp [moment]
  | succ a ih =>
    rw [sum_range_succ, ih, S_succ, show moment w s (a+1) 1 =
      moment w s a 1 + (s.choose (a+1) : ℝ)*w^(a+1)*((a:ℝ)+1) by
        unfold moment; rw [sum_range_succ]; simp]
    push_cast
    ring

theorem overshoot (hp : 0 < p ∧ p < 1) (ht : 0 < θ ∧ θ < 1) (hs : 0 < s)
    (h : z (odds p) s a ≤ rate p θ) :
    (a:ℝ)+1 ≤ s * rate p θ + 1/(1-θ) := by
  have w := odds_pos hp
  have d : (1-θ)*(∑ j ∈ range a, S (odds p) s j) ≤ θ*S (odds p) s a := by
    induction a with
    | zero => simpa using (mul_pos ht.1 (S_pos w s 0)).le
    | succ a ih =>
      rw [sum_range_succ]
      linarith only [ih ((z_mono w hs (Nat.le_succ a)).trans h), backward hp ht hs h]
  rw [deficit_sum] at d
  have u := S_pos w s a
  have v : (0:ℝ) < s := by exact_mod_cast hs
  have m := (div_le_iff₀ (mul_pos v u)).mp h
  rw [← sub_le_iff_le_add',le_div_iff₀ (sub_pos.mpr ht.2)]
  apply le_of_mul_le_mul_right _ u
  linarith only [d,mul_le_mul_of_nonneg_left m (sub_nonneg.mpr ht.2.le)]

theorem first_crossing (hp : 0 < p ∧ p < 1) (ht : 0 < θ ∧ θ < 1) (hs : 0 < s) :
    ∃ k : ℕ, (1 ≤ k ∧ k ≤ s ∧ IsLeast {j | s * rate p θ < mean p s j} k) ∧
      (k : ℝ) ≤ s * rate p θ + 1/(1-θ) := by
  have sn : (0:ℝ) < s := by exact_mod_cast hs
  have rr := rate_range hp ht
  have ex : ∃ k, rate p θ < z (odds p) s k := ⟨s, by rw [full_z hp hs]; exact rr.2⟩
  classical
  let k := Nat.find ex
  have hk : rate p θ < z (odds p) s k := Nat.find_spec ex
  have kp : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h => by rw [h,z_zero] at hk; linarith [rr.1]
  have ks : k ≤ s := Nat.find_min' ex (by rw [full_z hp hs]; exact rr.2)
  have hm (j) : s * rate p θ < mean p s j ↔ rate p θ < z (odds p) s j := by
    rw [mean_z hp hs, mul_comm (s:ℝ),mul_lt_mul_iff_left₀ sn]
  refine ⟨k,⟨kp,ks,(hm k).mpr hk,fun j hj => Nat.find_min' ex ((hm j).mp hj)⟩,?_⟩
  have o := overshoot hp ht hs (a := k-1) (le_of_not_gt (Nat.find_min ex (show k-1 < k by omega)))
  rw [← Nat.cast_add_one, Nat.sub_add_cancel kp] at o
  exact o
end CrossMany
