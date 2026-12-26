module
public import CrossMany.Marginal
@[expose] public section
noncomputable section
open Finset EF Unequal
namespace CrossMany
variable {r m t n : ℕ} {p : Fin r → ℝ} {θ ε : ℝ}

theorem cutoff_gaps (hr : 2 ≤ r) (hp : Valid p) (hx : Root p θ) (he : 0 < ε)
    (hd : ε ≤ drift p) :
    (r:ℝ) ≤ H r ε ∧ 1/(1-θ) ≤ H r ε ∧ 1/(1-B p θ) ≤ H r ε := by
  have d := he.trans_le hd
  have h := lt_min he (one_pos : (0:ℝ) < 1)
  have ra : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have rh : (r:ℝ) ≤ (r:ℝ)^5 := le_self_pow₀ ra (by decide)
  have a : 1 ≤ 1/min ε 1 := (one_le_div h).mpr (min_le_right _ _)
  have u : 100*(r:ℝ)^5*(1/min ε 1)^2 ≤ H r ε := by
    rw [div_pow,one_pow,mul_one_div]; exact Nat.le_ceil _
  have f := mul_le_mul_of_nonneg_left (show 1/min ε 1 ≤ (1/min ε 1)^2 from
    le_self_pow₀ a (by decide)) (by positivity : 0 ≤ 100*(r:ℝ)^5)
  have g := mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 100*(r:ℝ)^5)
  have z := mul_le_mul_of_nonneg_right (ra.trans rh) (show 0 ≤ 1/min ε 1 by positivity)
  have b : 1+1/drift p ≤ H r ε := by
    linarith [one_div_le_one_div_of_le h ((min_le_left ε 1).trans hd)]
  refine ⟨by linarith, (root_gap hp hx d).trans ?_,?_⟩
  · exact le_trans (add_le_add_right (one_div_le_one_div_of_le d (by linarith : drift p ≤ 2*drift p)) _) b
  have hb := (actual_upper hp hx d 1).1
  have e : 1/(1-B p θ) ≤ (1+drift p)/drift p := by
    rw [div_le_div_iff₀ (sub_pos.mpr hb) d]; linarith [B_bound hp hx]
  rw [add_div,div_self d.ne'] at e
  linarith

theorem length_window (hr : 2 ≤ r) (hp : Valid p) (he : 0 < ε) (hd : ε ≤ drift p)
    (hx : Root p θ) (ht : 1 ≤ t) (hm : t ≤ m) (hn : m ≤ n)
    {a : Fin r → ℕ} (ha : ∑ i, a i = m-t) (hw : Wins p n t m a) :
    (m:ℝ) ≤ t/(1-B p θ)+(H r ε:ℝ)^6 ∧
    (m = n ∨ t/(1-B p θ)-(H r ε:ℝ)^6 ≤ m) := by
  obtain ⟨rh,xh,bh⟩ := cutoff_gaps hr hp hx he hd
  have d := he.trans_le hd
  have hb := (actual_upper hp hx d t).1
  have bp := sub_pos.mpr hb
  have h1 : (1:ℝ) ≤ H r ε := le_trans (by exact_mod_cast (show 1 ≤ r by omega)) rh
  have h2 : (H r ε:ℝ)^3 ≤ (H r ε:ℝ)^6 := pow_le_pow_right₀ h1 (by decide)
  have h3 : 1 ≤ (H r ε:ℝ)*(1-B p θ) := (div_le_iff₀ bp).mp bh
  have h4 : (r:ℝ)*(H r ε:ℝ) ≤ (H r ε:ℝ)^6 * (1-B p θ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right h2 bp.le)
    linarith only [mul_le_mul_of_nonneg_right rh (Nat.cast_nonneg (H r ε) : (0:ℝ) ≤ H r ε),
      mul_le_mul_of_nonneg_right h3 (sq_nonneg (H r ε:ℝ))]
  constructor
  · have le (i) : (a i:ℝ)+1 ≤ m * rate (p i) θ + 1/(1-θ) :=
      overshoot (hp i) ⟨hx.1,hx.2.1⟩ (ht.trans hm) (block_posterior hp hx ht hm hn ha hw i)
    have b := sum_le_sum (s := univ) fun i _ => le i
    rw [sum_add_distrib,sum_add_distrib,← Nat.cast_sum,ha,Nat.cast_sub hm,← mul_sum,
      sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at b
    rw [← sub_le_iff_le_add,le_div_iff₀ bp]
    unfold B at *
    linarith [mul_le_mul_of_nonneg_left xh (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  rcases hn.eq_or_lt with e|e
  · exact Or.inl e
  right
  have u := block_lower_step hp d hx ht hm e ha hw
  have b0 : 0 ≤ B p θ := sum_nonneg fun i _ => (rate_range (hp i) ⟨hx.1,hx.2.1⟩).1.le
  have y : (r:ℝ) ≤ (H r ε:ℝ)^6 * (1-B p θ)*(1-B p θ) := by
    linarith only [mul_le_mul_of_nonneg_right h4 bp.le,
      mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  rw [sub_le_iff_le_add,div_le_iff₀ bp]
  apply le_of_mul_le_mul_right _ bp
  linarith only [u,y,mul_nonneg b0 bp.le]
end CrossMany
