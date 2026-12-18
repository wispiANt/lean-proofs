module

public import EF.Shadow

@[expose] public section

open Finset
namespace ThreeWise.General
variable {n r t : ℕ} {G : Fin r → Family n} {K : Fin r → ℕ}

theorem balls_dom (hr : 0 < r) (hs : ∑ i, K i ≤ n-t) :
    (∏ i, S n (K i)) ≤ EF.M r n t := by
  let j : Fin r := ⟨0,hr⟩
  let A := Function.update K j (n-t - ∑ i ∈ univ.erase j, K i)
  have eq : (∑ i, K i) = K j + ∑ i ∈ univ.erase j, K i :=
    (add_sum_erase _ _ (mem_univ _)).symm
  have ha : (∑ i, A i) = n-t-0 := by
    have he : (∑ i ∈ univ.erase j, A i) = ∑ i ∈ univ.erase j, K i :=
      sum_congr rfl fun i hi => Function.update_of_ne (mem_erase.mp hi).1 _ _
    rw [← add_sum_erase _ A (mem_univ j),he]
    simp only [A,Function.update_self]
    omega
  have hh := (EF.balance_score (t := t) (n := n) (l := 0) hr (by omega) A ha).1
  simp only [pow_zero,one_mul,Nat.sub_zero,EF.volume_eq] at hh
  apply le_trans _ hh
  apply prod_le_prod
  intro i _
  apply S_mono
  by_cases hi : i = j
  · subst i
    simp only [A,Function.update_self]
    omega
  simp [A,hi]

theorem budget_increment (hr : 0 < r) (hs : ∑ i, K i < n-t)
    (hb : EF.M r n t ≤ ∏ i, (G i).card) (j : Fin r) :
    1-z n (K j) ≤ z n (K j+1) * ∏ i, relative (G i) (K i) := by
  let A := Function.update K j (K j+1)
  have eq {R : Type} [CommMonoid R] (f : ℕ → R) :
      (∏ i, f (A i)) = f (K j+1) * ∏ i ∈ univ.erase j, f (K i) := by
    rw [← mul_prod_erase _ (fun i => f (A i)) (mem_univ j)]
    congr 1
    · simp [A]
    exact prod_congr rfl fun i hi => by simp [A,(mem_erase.mp hi).1]
  have ha : ∑ i, A i ≤ n-t := by
    have he : (∑ i ∈ univ.erase j, A i) = ∑ i ∈ univ.erase j, K i :=
      sum_congr rfl fun i hi => Function.update_of_ne (mem_erase.mp hi).1 _ _
    rw [← add_sum_erase _ A (mem_univ j),he]
    rw [← add_sum_erase _ K (mem_univ j)] at hs
    simp only [A,Function.update_self]
    omega
  have h : (∏ i, (S n (A i):ℝ)) ≤ ∏ i, ((G i).card:ℝ) := by
    exact_mod_cast (balls_dom hr ha).trans hb
  have hp : 0 < ∏ i, (S n (K i):ℝ) := prod_pos fun _ _ => S_pos _ _
  unfold relative
  rw [prod_div_distrib,← mul_div_assoc,le_div_iff₀ hp]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (z_nonneg _ _))
  rw [eq (fun a => (S n a : ℝ)),← mul_prod_erase _ (fun i => (S n (K i):ℝ)) (mem_univ j),
    ← mul_assoc,← mul_assoc, z_identity (by omega)]

private theorem positive_scalar (hr : 4 ≤ r) {x y : ℝ} (hx : 0 ≤ x)
    (hb : 0 ≤ 1-(width r:ℝ)*x) (hstep : y ≤ 2*x) :
    y * (1-(width r:ℝ)*x)^r < (1-x)*base r^r := by
  have hw : 6 ≤ (width r:ℝ) := by exact_mod_cast (show 6 ≤ width r by unfold width; omega)
  have hwx := mul_le_mul_of_nonneg_right hw hx
  have h1 : 0 ≤ 1-6*x := by linarith
  have h2 : (1-(width r:ℝ)*x)^(r-1) ≤ (1-6*x)^3 :=
    (pow_le_pow_of_le_one hb (by nlinarith) (by omega : 3 ≤ r-1)).trans
      (pow_le_pow_left₀ hb (by linarith) _)
  have h3 : 2*x*(1-6*x)^3 ≤ 9/256 := by
    have hh : 0 ≤ (1-24*x)^2*(192*x^2-80*x+9) :=
      mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (24*x-5)])
    linarith
  have h4 : y*(1-(width r:ℝ)*x)^(r-1) ≤ 9/256 :=
    (mul_le_mul hstep h2 (pow_nonneg hb _) (by linarith)).trans h3
  have he : (1-(width r:ℝ)*x)^r =
      (1-(width r:ℝ)*x)^(r-1)*(1-(width r:ℝ)*x) := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [he,← mul_assoc]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right h4 hb)
  exact lt_of_lt_of_le (by linarith) (mul_le_mul_of_nonneg_left (base_pow hr)
    (by linarith : 0 ≤ 1-x))

theorem budget_numeric (hr : 4 ≤ r) (hs : ∑ i, K i ≤ n-t)
    (R : Fin r → ℝ) (nn : ∀ i, 0 ≤ R i)
    (inc : ∑ i, K i < n-t → ∀ j, 1-z n (K j) ≤ z n (K j+1) * ∏ i, R i)
    (bound : ∀ i, base r * R i ≤ 1 - (width r:ℝ)*z n (K i))
    (zero : ∀ i, K i = 0 → R i ≤ 1) :
    (∑ i, K i) = n-t := by
  by_contra! hn
  have lt : ∑ i, K i < n-t := lt_of_le_of_ne hs hn
  have np : 0 < n := by omega
  obtain ⟨j,_,hj⟩ := exists_min_image univ K ⟨⟨0,by omega⟩,mem_univ _⟩
  have gap := inc lt j
  have bp : 0 < base r := by linarith [base_ge hr]
  have yr := z_nonneg n (K j+1)
  let P := fun i => base r * R i
  have pn (i) : 0 ≤ P i := mul_nonneg bp.le (nn i)
  have prod : (1-z n (K j))*base r^r ≤ z n (K j+1)*(∏ i, P i) := by
    unfold P
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_left_comm,
      mul_comm (1-_)]
    exact mul_le_mul_of_nonneg_left gap (pow_nonneg bp.le _)
  have pos (i) : 0 ≤ 1-(width r:ℝ)*z n (K i) := (pn i).trans (bound i)
  have le (i) : P i ≤ 1 := (bound i).trans
    (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (z_nonneg _ _)))
  by_cases hz : K j = 0
  · rw [hz,z_zero,sub_zero,one_mul] at prod
    by_cases h : ∀ i, K i = 0
    · have h1 : ∏ i, R i ≤ 1 := prod_le_one₀ (fun i _ => nn i)
        (fun i _ => zero i (h i))
      rw [hz,z_zero,sub_zero] at gap
      have ht : z n (0+1) < 1 := by
        have hs := z_identity np 0
        rw [z_zero,sub_zero,one_mul] at hs
        have hlt : (S n 0:ℝ) < S n (0+1) := by
          rw [S_succ,Nat.cast_add]
          exact lt_add_of_pos_right _ (by exact_mod_cast Nat.choose_pos np)
        exact lt_of_mul_lt_mul_right (by rw [hs,one_mul];exact hlt) (S_pos _ _).le
      linarith [mul_le_mul_of_nonneg_left h1 (z_nonneg n (0+1))]
    push Not at h
    obtain ⟨k,hk⟩ := h
    have h1 : (∏ i, P i) ≤ 1-(width r:ℝ)*z n 1 := by
      rw [← mul_prod_erase _ P (mem_univ k)]
      apply le_trans (mul_le_of_le_one_right (pn k) (prod_le_one₀ (fun i _ => pn i) (fun i _ => le i)))
      exact (bound k).trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
        (z_mono np (show 1 ≤ K k by omega)) (Nat.cast_nonneg _)) _)
    have h2 := prod.trans (mul_le_mul_of_nonneg_left h1 (z_nonneg _ _))
    have hw : 6 ≤ (width r:ℝ) := by exact_mod_cast (show 6 ≤ width r by unfold width;omega)
    norm_num at h2
    nlinarith [base_pow hr,sq_nonneg (12*z n 1-1),
      mul_le_mul_of_nonneg_right hw (sq_nonneg (z n 1))]
  have h1 : (∏ i, P i) ≤ (1-(width r:ℝ)*z n (K j))^r := by
    have hh := prod_le_prod₀ (s := univ) (f := P) (g := fun _ => 1-(width r:ℝ)*z n (K j))
      (fun i _ => pn i) (fun i hi => (bound i).trans (sub_le_sub_left
        (mul_le_mul_of_nonneg_left (z_mono np (hj i hi)) (Nat.cast_nonneg _)) _))
    simpa using hh
  have hlt : K j < n := by
    have := single_le_sum (f := K) (fun _ _ => Nat.zero_le _) (mem_univ j)
    omega
  have step : z n (K j+1) ≤ 2*z n (K j) := by
    have hk : (1:ℝ) ≤ K j := by exact_mod_cast (show 1 ≤ K j by omega)
    apply le_of_mul_le_mul_right _ (by linarith : (0:ℝ) < K j)
    nlinarith [z_step np hlt,mul_le_mul_of_nonneg_left hk (z_nonneg n (K j))]
  exact (positive_scalar hr (z_nonneg _ _) (pos j) step).not_ge
    (prod.trans (mul_le_mul_of_nonneg_left h1 yr))

theorem budget_exhaust (hr : 4 ≤ r) (hs : ∑ i, K i ≤ n-t)
    (hb : EF.M r n t ≤ ∏ i, (G i).card)
    (bound : ∀ i, base r * relative (G i) (K i) ≤ 1 - (width r:ℝ)*z n (K i))
    (zero : ∀ i, K i = 0 → relative (G i) (K i) ≤ 1) :
    (∑ i, K i) = n-t := by
  exact budget_numeric hr hs (fun i => relative (G i) (K i)) (fun _ => relative_nn _ _)
    (fun lt j => budget_increment (by omega) lt hb j) bound zero

theorem small_exhaust (hr : 4 ≤ r) {G : Fin r → Family (n+1)}
    (hu : EF.UnionBound (n+1-t) G) (hs : ∀ i, EF.Right (G i))
    (hb : EF.M r (n+1) t ≤ ∏ i, (G i).card)
    (hf : ∀ i, scale r * EF.freq (G i) < 1)
    (hn : ∀ i, (G i).Nonempty) (hk : ∀ i, Peak (G i) (width r) (K i)) :
    (∑ i, K i) = n+1-t := by
  have hw : r ≤ width r := by unfold width;omega
  choose X hx hc hsp using fun i => (hk i).attained
  have le := EF.sparse_budget (b := width r) hs hu X hx hw (by omega) hsp
  simp_rw [hc] at le
  have deg (i) : scale r * (degree (G i) (Fin.last n):ℝ) < (G i).card := by
    have h := hf i
    have pos : 0 < ((G i).card:ℝ) := by exact_mod_cast card_pos.mpr (hn i)
    unfold EF.freq at h
    rw [← mul_div_assoc,div_lt_iff₀ pos,one_mul] at h
    rw [← upper_card]
    exact h
  have bound (i) : base r * relative (G i) (K i) ≤ 1-(width r:ℝ)*z (n+1) (K i) := by
    have h : (degree (G i) (Fin.last n):ℝ) ≤ 1/scale r * (G i).card := by
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (scale_pos _),mul_comm]
      exact (deg i).le
    have hk' : width r * K i < n+1 := by
      rw [← hc]
      exact sparse_rank (by omega) (hsp i)
    simpa [base,div_eq_mul_inv] using shadow_bound (hs i) Fin.le_last (hk i).cap hk' h
  apply budget_exhaust hr le hb bound
  intro i hi
  have h := bound i
  rw [hi,z_zero,mul_zero,sub_zero] at h
  have hl : relative (G i) 0 ≤ 2 := by nlinarith [base_ge hr,relative_nn (G i) 0]
  have he : ((G i).card:ℝ) ≤ 2 := by simpa [relative,S] using hl
  have hl' : 6 ≤ (width r:ℝ) := by exact_mod_cast (show 6 ≤ width r by unfold width;omega)
  have hdeg : degree (G i) (Fin.last n) = 0 := by
    by_contra! hne
    have hh : (1:ℝ) ≤ degree (G i) (Fin.last n) := by exact_mod_cast (show 1 ≤ _ by omega)
    nlinarith [scale_bound hr,deg i,scale_pos r]
  have sub : G i ⊆ {∅} := by
    intro A ha
    have hh := total_degree (E := G i) (hs i) Fin.le_last
    rw [hdeg,mul_zero] at hh
    rw [mem_singleton,← card_eq_zero]
    exact Nat.eq_zero_of_le_zero ((single_le_sum (f := Finset.card)
      (fun _ _ => Nat.zero_le _) ha).trans hh)
  have hc1 : (G i).card ≤ 1 := (card_le_card sub).trans_eq (card_singleton _)
  simpa [hi,relative,S] using (show ((G i).card:ℝ) ≤ 1 by exact_mod_cast hc1)
end ThreeWise.General
