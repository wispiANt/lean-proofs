module

public import Lee.Stage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Lee
open Finset Real

variable {α : Type} [DecidableEq α] {V : Finset α} {H P : Finset (Finset α)}
  {q d m : ℕ}

noncomputable def shifted (q : ℕ) (D : ℝ) (V : Finset α) (H P : Finset (Finset α)) :=
  energy (live V P) (residual H P) (D * frac q V.card P.card ^ q) + V.card*D

noncomputable def good (q : ℕ) (D : ℝ) (V : Finset α) (H : Finset (Finset α)) (m : ℕ) :=
  (matchings H).filter fun M => M.card = m ∧ shifted q D V H M ≤ cutoff q * V.card * D

noncomputable def steps (q : ℕ) (N D : ℝ) (m r : ℕ) := floorEdges q N D (m-r)

lemma frac_bounds {N : ℝ} (hn : 0 < N) (hm : ((q : ℝ)+1)*m ≤ N/2)
    {i : ℕ} (hi : i ≤ m) : 1/2 ≤ frac q N i ∧ frac q N i ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left (show (i : ℝ) ≤ m by exact_mod_cast hi)
    (show 0 ≤ (q : ℝ)+1 by positivity)
  unfold frac
  constructor
  · rw [le_sub_comm,div_le_iff₀ hn]; linarith
  exact sub_le_self _ (by positivity)

lemma frac_next (q : ℕ) (N : ℝ) (i : ℕ) :
    frac q N (i+1) = frac q N i - ((q : ℝ)+1)/N := by
  unfold frac; push_cast; ring

lemma stage_step (g : Regular V H (q+1) d) (hq : 1 ≤ q) (hd : 0 < d) (hv : V.Nonempty)
    (hs : slack q d ≤ 1/2) (hm : ((q : ℝ)+1)*m ≤ V.card/2)
    (hp : P ∈ matchings H) (r : ℕ) (hr : P.card + (r+1) = m)
    (hx : shifted q d V H P < cutoff q*V.card*d) :
    steps q V.card d m (r+1) ≤ (residual H P).card ∧
    ∑ e ∈ residual H P, shifted q d V H (insert e P) ≤
      (residual H P).card * ((1+drift q/V.card)*shifted q d V H P) := by
  have hn : (0 : ℝ) < V.card := by exact_mod_cast card_pos.mpr hv
  have hd' : (0 : ℝ) < d := by positivity
  have hdn : (d : ℝ) ≤ V.card := by exact_mod_cast order_ge (by omega) g hv
  have h := frac_bounds hn hm (show P.card ≤ m by omega)
  have hc := frac_bounds hn hm (show P.card+1 ≤ m by omega)
  rw [frac_next] at hc
  have he : ((live V P).card : ℝ) = V.card * frac q V.card P.card := by
    unfold live frac
    rw [uncovered g hp,Nat.cast_add,Nat.cast_one,mul_sub,mul_div_cancel₀ _ hn.ne',mul_one]
  have hE := (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ V.card*d)).trans hx.le
  have gl := live_linear g P
  constructor
  · unfold steps floorEdges
    rw [show m-(r+1) = P.card by omega]
    exact (edge_bounds hn hd' h.1 h.2 hs gl he hE).1
  refine le_trans (le_of_eq ?_) (drift_sum hn hd' hdn h.1 h.2 hs gl he (live_cap g P) hE
    (by linarith [hc.1]))
  apply sum_congr rfl
  intro e he'
  unfold shifted
  rw [live_next,residual_next g he',(next_matching hp he').2,frac_next]

lemma shifted_start (g : Regular V H (q+1) d) :
    shifted q d V H ∅ = V.card * (d : ℝ) := by
  have he : residual H ∅ = H := by ext; simp [residual]
  unfold shifted
  rw [he]
  simp only [live,biUnion_empty,sdiff_empty,frac,card_empty,Nat.cast_zero,mul_zero,
    zero_div,sub_zero,one_pow,mul_one,energy]
  rw [sum_eq_zero (fun v hv => by simp [deg,g.degree v hv]),zero_add]

theorem good_count (g : Regular V H (q+1) d) (hq : 1 ≤ q) (hd : 0 < d) (hv : V.Nonempty)
    (hs : slack q d ≤ 1/2) (hm : ((q : ℝ)+1)*m ≤ V.card/2) :
    1/2 * factor (steps q V.card d m) m ≤ (good q d V H m).card ∧
    0 < factor (steps q V.card d m) m := by
  have hn : (0 : ℝ) < V.card := by exact_mod_cast card_pos.mpr hv
  have hd' : (0 : ℝ) < d := by positivity
  have ht : 0 < cutoff q * V.card * d := by unfold cutoff; positivity
  have ha := drift_pos q
  have hL (j : ℕ) : 0 < steps q V.card d m j := by
    have hp : 0 < frac q V.card (m-j) :=
      lt_of_lt_of_le (by norm_num) (frac_bounds hn hm (Nat.sub_le _ _)).1
    unfold steps floorEdges
    have : 0 < 1-slack q d := by linarith
    positivity
  have hf : 0 < factor (steps q V.card d m) m :=
    prod_pos fun j _ => div_pos (hL _) (by positivity)
  refine ⟨?_,hf⟩
  have h := endpoint_bound (shifted q d V H) (steps q V.card d m) m
    (show 1 ≤ 1+drift q/V.card by exact le_add_of_nonneg_right (by positivity)) ht
    (fun P _ => add_nonneg (energy_nonneg _ _ _) (by positivity)) (fun j => (hL j).le)
    (fun P hp => stage_step g hq hd hv hs hm hp) m
    (P := ∅) (mem_matchings.mpr (by simp)) (by simp)
  simp only [shifted_start g, above, empty_subset, filter_true] at h
  refine (mul_le_mul_of_nonneg_right ?_ hf.le).trans h
  have hmn : (m : ℝ) ≤ V.card := by
    nlinarith [Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) q]
  have hb : (1+drift q/V.card)^m ≤ exp (drift q) := by
    have h' := pow_le_pow_left₀ (by positivity) (add_one_le_exp (drift q/V.card)) m
    rw [add_comm,← exp_nat_mul] at h'
    refine h'.trans (exp_le_exp.mpr ?_)
    rw [← mul_div_assoc,div_le_iff₀ hn,mul_comm]
    gcongr
  rw [le_sub_comm,div_le_iff₀ ht]
  unfold cutoff
  linarith only [mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ V.card*d)]

end Lee
