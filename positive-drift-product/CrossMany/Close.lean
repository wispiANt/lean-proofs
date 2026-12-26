module
public import CrossMany.Crude
@[expose] public section
noncomputable section
open EF EF.Weighted Finset Unequal Real
namespace CrossMany
variable {r n t : ℕ} {G : Fin r → Family (n+1)} {p : Fin r → ℝ} {θ ε : ℝ}
    {a : Fin r → ℕ}

theorem prod_small {f : Fin r → ℝ} (f0 : ∀ i, 0 < f i) (lo : 1 ≤ ∏ i, f i)
    {b : ℝ} (b0 : 0 ≤ b) (u : ∀ i, f i ≤ 1+b) (s : r*b ≤ 1/2) :
    (∏ i, f i) ≤ 1+2*r*b ∧ ∀ i, 1-2*r*b ≤ f i := by
  have nn : 0 ≤ r*b := by positivity
  have e : exp (r*b) ≤ 1+2*r*b := by
    have h := add_one_le_exp (-(r*b))
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at h
    apply le_of_mul_le_mul_right _ (by linarith : 0 < 1-r*b)
    nlinarith [mul_nonneg nn (sub_nonneg.mpr s)]
  have bnd (J : Finset (Fin r)) : ∏ j ∈ J, f j ≤ 1+2*r*b := by
    apply le_trans _ e
    rw [exp_nat_mul]
    have a := prod_le_prod₀ (s := J) (fun j _ => (f0 j).le)
      (fun j _ => (u j).trans (by linarith [add_one_le_exp b] : 1+b ≤ exp b))
    rw [prod_const] at a
    exact a.trans (pow_le_pow_right₀ (one_le_exp b0) (card_finset_fin_le J))
  refine ⟨bnd univ,fun i => ?_⟩
  rw [← mul_prod_erase _ _ (mem_univ i)] at lo
  have a := lo.trans (mul_le_mul_of_nonneg_left (bnd (univ.erase i)) (f0 i).le)
  apply le_of_mul_le_mul_right _ (by linarith : 0 < 1+2*r*b)
  nlinarith [sq_nonneg (r*b)]

theorem Obstruction.approx (h : Obstruction p t n G) (hr : 2 ≤ r) (hp : Valid p)
    (hx : Root p θ) (he : 0 < ε) (hd : ε ≤ drift p) (c : Caps p θ ε t G a)
    (hm : H r ε ^ 5 ≤ n+1) (i : Fin r) :
    (n+1:ℕ)*(alpha p G i - freq p (n+1) a i) ≤ (H r ε:ℝ)^5 := by
  obtain ⟨slack,cr⟩ := h.crude hr hp hx he hd c hm
  let K := (H r ε:ℝ)
  have hk : 3200 ≤ K := by unfold K; exact_mod_cast (H_large hr he).1
  have k1 : 1 ≤ K := by linarith
  have rk : (r:ℝ) ≤ K := (cutoff_gaps hr hp hx he hd).1
  have sz := h.size
  have sl : ((n+1:ℕ):ℝ)-t < (∑ j, (a j:ℝ))+K^3 := by
    rw [← Nat.cast_sub (by omega : t ≤ n+1),← Nat.cast_sum]
    unfold K
    exact_mod_cast slack
  have al := h.marginal hr hp hx he hd
  have l (j) : (a j:ℝ) ≤ (n+1:ℕ)*alpha p G j+2*K^3 := by
    simpa only [K,Nat.cast_pow] using (cr j).2
  have u := sum_le_sum (s := univ.erase i) fun j _ => l j
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,
    Fintype.card_fin,sum_erase_eq_sub (mem_univ i),sum_erase_eq_sub (mem_univ i)] at u
  have e : (a i:ℝ)-(n+1:ℕ)*freq p (n+1) a i ≤ 2*K^3 := by
    simpa only [K,freq,oddsVec,shortfall,Nat.cast_pow] using (cr i).1
  have ru : ((r-1:ℕ):ℝ) ≤ K := le_trans (by exact_mod_cast Nat.sub_le r 1) rk
  have t1 : (r:ℝ)*K ≤ K^4 :=
    (mul_le_mul_of_nonneg_right rk (by linarith : 0 ≤ K)).trans (by
      rw [← pow_two]; exact pow_le_pow_right₀ k1 (by decide))
  have t2 : ((r-1:ℕ):ℝ)*K^3 ≤ K^4 := by
    rw [pow_succ' K 3]; exact mul_le_mul_of_nonneg_right ru (by positivity)
  have t3 := pow_le_pow_right₀ k1 (by decide : 3 ≤ 4)
  have t4 := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ K^4)
  change (∑ i, alpha p G i)*((n:ℝ)+1) ≤ _ - _ + r*K at al
  change _ ≤ K^5
  push_cast at sl u al e ⊢
  linarith only [sl,u,al,e,t1,t2,t3,t4,show 0 ≤ K^4 by positivity]

theorem small_power {K m : ℝ} (hk : 3200 ≤ K) (hm : K^20 ≤ m)
    {j : ℕ} (hj : j ≤ 19) : 3200*K^j ≤ m := by
  have k1 : 1 ≤ K := by linarith
  calc
    _ ≤ K*K^j := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = K^(j+1) := (pow_succ' _ _).symm
    _ ≤ _ := (pow_le_pow_right₀ k1 (by omega : j+1 ≤ 20)).trans hm

theorem Obstruction.close (h : Obstruction p t n G) (hr : 2 ≤ r) (hp : Valid p)
    (hx : Root p θ) (he : 0 < ε) (hd : ε ≤ drift p) (c : Caps p θ ε t G a)
    (hm : H r ε ^ 20 ≤ n+1) :
    (∏ i, R p G a i) ≤ 1+2*(H r ε:ℝ)^7/(n+1:ℕ) ∧
    ∀ i, 1-2*(H r ε:ℝ)^7/(n+1:ℕ) ≤ R p G a i ∧
      R p G a i ≤ 1+(H r ε:ℝ)^6/(n+1:ℕ) := by
  let K := (H r ε:ℝ)
  let m := ((n+1:ℕ):ℝ)
  have hk : 3200 ≤ K := by unfold K; exact_mod_cast (H_large hr he).1
  have k0 : 0 < K := by linarith
  have m0 : 0 < m := by unfold m; positivity
  have km : K^20 ≤ m := by unfold K m; exact_mod_cast hm
  have m5 : H r ε ^ 5 ≤ n+1 := (Nat.pow_le_pow_right (by have := (H_large hr he).1; omega)
    (by decide : 5 ≤ 20)).trans hm
  have up (i) : R p G a i ≤ 1 + K^6/m := by
    have gap : 1/K ≤ line p θ ε i - alpha p G i := by
      change 1/K ≤ rates p θ i + 1/K - _
      linarith [h.last_le hr hp hx i]
    have z := mul_nonneg (div_nonneg (missing_nonneg (G i) (odds_pos (hp i)) (a i))
      (S_pos (odds_pos (hp i)) (n+1) (a i)).le) (sub_nonneg.mpr
        ((div_le_iff₀ (by positivity : (0:ℝ) < (n+1:ℕ))).mpr (c.rank i).le))
    have mass := c.mass i
    unfold oddsVec at mass
    have diff : (R p G a i-1)*(line p θ ε i-alpha p G i) ≤ K^5/m := by
      have e : alpha p G i - freq p (n+1) a i ≤ K^5/m :=
        (le_div_iff₀' m0).mpr (h.approx hr hp hx he hd c m5 i)
      linarith only [mass,z,e]
    rcases le_total (R p G a i) 1 with u|u
    · exact u.trans (le_add_of_nonneg_right (by positivity))
    have v := (mul_le_mul_of_nonneg_left gap (sub_nonneg.mpr u)).trans diff
    rw [mul_one_div,div_le_iff₀ k0,div_mul_eq_mul_div,← pow_succ] at v
    linarith
  have rk : (r:ℝ) ≤ K := (cutoff_gaps hr hp hx he hd).1
  have q : r*(K^6/m) ≤ K^7/m := by
    rw [← mul_div_assoc,pow_succ' K 6]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right rk (by positivity)) m0.le
  have s : K^7/m ≤ 1/2 := (div_le_div_iff₀ m0 (by norm_num)).mpr
    (by linarith [small_power hk km (by decide : 7 ≤ 19),pow_pos k0 7])
  obtain ⟨a1,a2⟩ := prod_small c.pos c.prod (by positivity) up (q.trans s)
  change _ ≤ 1+2*K^7/m ∧ ∀ i, 1-2*K^7/m ≤ _ ∧ _
  rw [mul_div_assoc]
  exact ⟨by linarith,fun i => ⟨by linarith [a2 i],up i⟩⟩
end CrossMany
