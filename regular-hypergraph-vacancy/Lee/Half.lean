module

public import Lee.PrefixLog
public import Lee.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Lee
open Real Finset
variable {α : Type} [DecidableEq α] {V : Finset α} {H P : Finset (Finset α)}
  {q d m : ℕ} {z Z₀ x : ℝ}

noncomputable def nextD (q d : ℕ) := ⌈(d : ℝ)/2^q⌉₊
noncomputable def extraCost (q : ℕ) (Z₀ D : ℝ) :=
  ((q : ℝ)+2)*(√(cutoff q)+1)*q*2^q*(log D + Z₀ + 1)/√D

lemma next_bounds (q : ℕ) (hd : 0 < d) :
    (d : ℝ)/2^q ≤ nextD q d ∧ (nextD q d : ℝ) ≤ d ∧
      (nextD q d : ℝ) ≤ (d : ℝ)/2^q + 1 ∧ 0 < nextD q d := by
  unfold nextD
  exact ⟨Nat.le_ceil _, by exact_mod_cast (Nat.ceil_le.mpr
    (div_le_self (Nat.cast_nonneg d) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))),
    (Nat.ceil_lt_add_one (by positivity)).le, Nat.ceil_pos.mpr (by positivity)⟩

lemma residual_deviation (hd : 0 < d) (hp : P ∈ good q d V H m)
    (hm : ((q : ℝ)+1)*m = V.card/2) (hv : V.Nonempty) :
    ∑ v ∈ live V P, |(deg (residual H P) v : ℝ) - nextD q d| ≤
      V.card*(√(cutoff q)+1)*√d := by
  have hn : (0 : ℝ) < V.card := by exact_mod_cast card_pos.mpr hv
  have hd' : (0 : ℝ) < d := by positivity
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨-,hc,he⟩ := mem_filter.mp hp
  unfold shifted at he
  rw [hc,frac,hm,show (V.card : ℝ)/2/V.card = 1/2 by field_simp,
    show (1:ℝ)-1/2 = 1/2 by norm_num,div_pow,one_pow,← div_eq_mul_one_div] at he
  have hl : ((live V P).card : ℝ) ≤ V.card := by
    exact_mod_cast card_le_card (show live V P ⊆ V from sdiff_subset)
  have ha := deviation_bound hn hd' hl ((le_add_of_nonneg_right
    (by positivity : (0 : ℝ) ≤ V.card*d)).trans he)
  have hb : |(d : ℝ)/2^q - nextD q d| ≤ 1 := by
    obtain ⟨h,_,h',_⟩ := next_bounds q hd
    exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
  have ht := sum_le_sum (s := live V P) fun v _ =>
    (abs_sub_le ((deg (residual H P) v : ℝ)) ((d : ℝ)/2^q) (nextD q d)).trans
      (add_le_add le_rfl hb)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at ht
  have hs : 1 ≤ √(d : ℝ) := by simpa using sqrt_le_sqrt hd₁
  linarith only [ha,hl,ht,le_mul_of_one_le_right hn.le hs]

lemma extra_charge {N D R F : ℝ} (q : ℕ) (hd : 1 ≤ D) (hn : 0 ≤ N)
    (hr : D/2^q ≤ R) (hr' : R ≤ D) (_hf : 0 ≤ F)
    (h : F ≤ ((q : ℝ)+2)*(N*(√(cutoff q)+1)*√D)) (hz : 0 < z) (hz' : z ≤ Z₀) :
    F*q/R*log (1+R*z) ≤ N*extraCost q Z₀ D := by
  have hd' : 0 < D := by linarith
  have hr₀ : 0 < R := lt_of_lt_of_le (by positivity) hr
  have hz₀ := hz.trans_le hz'
  have hl : log (1+R*z) ≤ log D + Z₀ + 1 := by
    have h₁ : 1+R*z ≤ D*(1+Z₀) := by nlinarith [mul_le_mul hr' hz' hz.le hd'.le]
    have h₂ := log_le_log (by positivity) h₁
    rw [log_mul hd'.ne' (by positivity)] at h₂
    linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+Z₀)]
  have h₃ := log_nonneg hd
  have h₄ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (Nat.cast_nonneg (α := ℝ) q)) hr₀.le).trans (div_le_div_of_nonneg_left
      (by positivity) (by positivity) hr)
  refine le_trans (mul_le_mul h₄ hl (log_nonneg (by nlinarith)) (by positivity)) ?_
  unfold extraCost
  apply le_of_eq
  field_simp
  rw [sq_sqrt hd'.le]

def LowerAt (q d : ℕ) (z b : ℝ) : Prop :=
  ∀ {β : Type} [DecidableEq β] (W : Finset β) (K : Finset (Finset β)),
    Regular W K (q+1) d → 2*(q+1) ∣ W.card → W.card * b ≤ log (Z K z)

lemma continue_half (g : Regular V H (q+1) d) (hq : 1 ≤ q) (hd : 0 < d) (hv : V.Nonempty)
    (hp : P ∈ good q d V H m) (hm : ((q : ℝ)+1)*m = V.card/2)
    (hz : 0 < z) (hz' : z ≤ Z₀) {b : ℝ} (ih : LowerAt q (nextD q d) z b) :
    V.card*(b/2-extraCost q Z₀ d) ≤ log (Z (residual H P) z) := by
  obtain ⟨ha,hb,_,hr⟩ := next_bounds q hd
  obtain ⟨K,hK,cap,hf⟩ := prune (live_linear g P) (nextD q d)
  have h := transfer (by positivity : 0 < 2*(q+1)) hq hr ((live_linear g P).sub hK)
    cap hz ih
  have hl : ((live V P).card : ℝ) = V.card/2 := by
    unfold live
    rw [uncovered g (mem_filter.mp hp).1,(mem_filter.mp hp).2.1]
    push_cast
    linarith
  rw [hl] at h
  have hc := extra_charge (N := V.card) q (by exact_mod_cast hd) (by positivity) ha hb
    (Nat.cast_nonneg (α := ℝ) (deficit (live V P) K (nextD q d)))
    (by push_cast at hf; rw [show (q : ℝ)+2 = q+1+1 by ring]
        exact hf.trans (mul_le_mul_of_nonneg_left (residual_deviation hd hp hm hv) (by positivity)))
    hz hz'
  linarith only [h,hc,log_le_log (Z_pos hz) (Z_mono hz.le hK)]

noncomputable def firstZ (z x : ℝ) := z / (2*(1-x))
noncomputable def nextZ (z x : ℝ) := z * (1-2*x) / (2*(1-x))

lemma split_z (hz : 0 < z) (hx : x < 1/2) :
    0 < firstZ z x ∧ 0 < nextZ z x ∧ firstZ z x + nextZ z x = z := by
  have ha : 0 < 1-x := by linarith
  have hb : 0 < 1-2*x := by linarith
  unfold firstZ nextZ
  exact ⟨by positivity, by positivity, by field_simp; ring⟩

lemma split_potential (q : ℕ) (hd : 0 < d) (hz : 0 < z) (hx : 0 < x) (hx' : x < 1/2) :
    potential q d z x ≤ potential q d (firstZ z x) (1/2) +
      potential q (nextD q d) (nextZ z x) (2*x)/2 := by
  have hd' : (0 : ℝ) < d := by positivity
  have ha : 0 < 1-x := by linarith
  have hb : 0 < 1-2*x := by linarith
  have h := log_le_log (by positivity) (next_bounds q hd).1
  rw [log_div hd'.ne' (by positivity),log_pow] at h
  unfold potential entropy firstZ nextZ
  rw [show (1 : ℝ)-1/2 = 1/2 by norm_num,log_div hz.ne' (by positivity),
    log_div (mul_pos hz hb).ne' (by positivity),log_mul hz.ne' hb.ne',
    log_mul (by norm_num) ha.ne',log_mul (by norm_num) hx.ne',
    log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num),log_one]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h hb.le]

lemma half_step (g : Regular V H (q+1) d) (hq : 1 ≤ q) (hd : 0 < d) (hv : V.Nonempty)
    (hdiv : 2*(q+1) ∣ V.card) (hs : slack q d ≤ 1/2) (hz : 0 < z) (hz' : z ≤ Z₀)
    (hx : 0 < x) (hx' : x < 1/2) {E : ℝ}
    (ih : LowerAt q (nextD q d) (nextZ z x)
      (potential q (nextD q d) (nextZ z x) (2*x) - E)) :
    V.card*(potential q d z x - (stageCost q Z₀ d + extraCost q Z₀ d + E/2)) ≤
      log (Z H z) := by
  obtain ⟨m,hm⟩ := hdiv
  have hm' : ((q : ℝ)+1)*m = V.card/2 := by rw [hm]; push_cast; ring
  have he : V.card*(1-1/2)/(q+1 : ℝ) = m := by
    rw [div_eq_iff (by positivity)]; linarith
  obtain ⟨ha,hb,hc⟩ := split_z hz hx'
  obtain ⟨hne,hlog⟩ := prefix_log g hq hd hv hs ha (by linarith : firstZ z x ≤ Z₀)
    (le_refl _) (by norm_num) he.ge (by linarith)
  have hl := log_prefix_weight (filter_subset _ _) hne
    (m := m) (fun P h => (mem_filter.mp h).2.1) ha hb
    (fun P h => continue_half g hq hd hv h hm' hb (by linarith : nextZ z x ≤ Z₀) ih)
  rw [hc] at hl
  unfold good at hlog
  linarith only [hl,hlog,mul_le_mul_of_nonneg_left (split_potential q hd hz hx hx')
    (Nat.cast_nonneg (α := ℝ) V.card)]

end Lee
