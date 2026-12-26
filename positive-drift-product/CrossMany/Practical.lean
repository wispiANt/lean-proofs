module
public import CrossMany.Comparison
public import CrossMany.Covariance
@[expose] public section
noncomputable section
open Finset EF
namespace CrossMany

theorem proposition14 : Proposition14 := by
  intro r n t hr ht hn p hp hd
  refine ⟨root_unique hr hp hd, ?_⟩
  intro θ hx
  obtain ⟨hb,hu⟩ := actual_upper hp hx hd t
  refine ⟨hb, ?_⟩
  intro F hf
  let s := (support F).card
  have hs : t ≤ s := support_ge hr hp hn hf
  have sp : 0 < s := ht.trans hs
  choose k hk hle using fun i => first_crossing (hp i) ⟨hx.1,hx.2.1⟩ sp
  have h := crossing_budget hr hp hn hf hx sp k (fun i => (hk i).2.2.1)
  refine ⟨?_,hu,k,h,hk⟩
  have e : ((s-t:ℕ):ℝ) < ∑ i, (k i:ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub hs] at e
  have b := e.trans_le (sum_le_sum (s := univ) fun i _ => hle i)
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one_div] at b
  change (s:ℝ) < _
  rw [lt_div_iff₀ (sub_pos.mpr hb)]
  unfold B
  linarith

theorem support_actual {r n t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    {p : Fin r → ℝ} (hp : Valid p) (hd : 0 < drift p)
    {F : Fin r → Family n} (hf : Best p t F) :
    ((support F).card : ℝ) < (1+drift p)/drift p*(t+r*(1+1/(2*drift p))) := by
  obtain ⟨⟨θ,hθ,_⟩,h⟩ := proposition14 r n t hr ht hn p hp hd
  obtain ⟨a,b,_⟩ := (h θ hθ).2 F hf
  exact a.trans_le b

/-- Proposition 14 gives the first assertion of Theorem 1. -/
theorem support_lt_Ht {r n t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    {ε : ℝ} (he : 0 < ε) {p : Fin r → ℝ} (hp : Valid p) (hd : ε ≤ drift p)
    {F : Fin r → Family n} (hf : Best p t F) :
    (support F).card < H r ε * t := by
  have d := he.trans_le hd
  let a := 1/min ε 1
  have hmin : 0 < min ε 1 := lt_min he one_pos
  have ha : 1 ≤ a := (one_le_div hmin).mpr (min_le_right _ _)
  have ra : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have ta : (1:ℝ) ≤ t := by exact_mod_cast ht
  have ha' : 0 < a := by linarith
  have h1 : (1+drift p)/drift p ≤ 2*a := by
    rw [add_div,div_self d.ne']
    linarith [one_div_le_one_div_of_le hmin ((min_le_left ε 1).trans hd)]
  have h2 : 1+1/(2*drift p) ≤ 2*a := by
    have e : 1/(2*drift p) ≤ a :=
      one_div_le_one_div_of_le hmin ((min_le_left ε 1).trans (by linarith))
    linarith
  have hH : 100*(r:ℝ)^5*a^2 ≤ H r ε := by
    unfold H a
    rw [div_pow,one_pow,mul_one_div]
    exact Nat.le_ceil _
  have rh : (r:ℝ) ≤ (r:ℝ)^5 := le_self_pow₀ ra (by decide)
  have u : (r:ℝ)*a ≤ r*a*t := le_mul_of_one_le_right (by positivity) ta
  have v : (t:ℝ) ≤ r*a*t := le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le ra ha)
  have b : (t:ℝ)+r*(1+1/(2*drift p)) ≤ 3*r*a*t := by
    linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg r)]
  have bound : 6*(r:ℝ)*a^2 ≤ H r ε :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith : 6*(r:ℝ) ≤ 100*r^5) (sq_nonneg a)) hH
  have z : ((support F).card:ℝ) < H r ε * (t:ℝ) := calc
    _ < _ := support_actual hr ht hn hp d hf
    _ ≤ 2*a*(3*r*a*t) := mul_le_mul h1 b (by positivity) (by positivity)
    _ = 6*r*a^2*t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right bound (by positivity)
  exact_mod_cast z

theorem support_bound {r n t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    {ε : ℝ} (he : 0 < ε) {p : Fin r → ℝ} (hp : Valid p) (hd : ε ≤ drift p)
    {F : Fin r → Family n} (hf : Best p t F) :
    (support F).card ≤ H r ε * max (H r ε ^ 5) (H r ε * t) := by
  have h := support_lt_Ht hr ht hn he hp hd hf
  have h0 : 1 ≤ H r ε := Nat.pos_of_ne_zero (fun e => by simp [e] at h)
  exact h.le.trans (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ h0).trans (le_max_right _ _)))
end CrossMany
