module
public import KSUlocalTilt
@[expose] public section
namespace ULocal
open KS KSRandom Finset KSAttachment
noncomputable section
variable {n : ℕ} {c g δ η κ ρ : ℝ}

theorem large_wt {X : ℝ} (hx : Real.exp g ≤ X) (hg : 0 ≤ g)
    (W : Finset (Fin n)) (s : Board n) (hd : 0 < δ) (he : 0 < η)
    (enough : X^W.card ≤ Real.exp W.card * X^(internal W ∩ s).card)
    (bad : ¬ tame δ η W (U.net s)) :
    ∃ H ⊆ W, (H.card:ℝ) ≤ η*W.card ∧
      X^W.card * Real.exp (δ * W.card * g) ≤ Real.exp W.card * wt X g (incident W H) (internal W ∩ s) := by
  have h1 := (Real.one_le_exp hg).trans hx
  unfold tame at bad
  rw [not_and_or] at bad
  rcases bad with big | fail
  · refine ⟨∅,empty_subset _,by simp; positivity,?_⟩
    rw [inner_eq] at big
    let J := internal W ∩ s
    have a : (1+δ)*W.card ≤ (J.card:ℝ) := le_of_not_ge big
    have b : W.card ≤ J.card := Nat.cast_le.mp (by nlinarith [mul_nonneg hd.le (Nat.cast_nonneg W.card : (0:ℝ) ≤ W.card)] : (W.card:ℝ) ≤ J.card)
    have d : δ*W.card ≤ ((J.card - W.card : ℕ):ℝ) := by
      rw [Nat.cast_sub b]
      linarith
    have u : Real.exp (δ * W.card * g) ≤ X^(J.card-W.card) := by
      refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right d hg)).trans ?_
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by positivity) hx _
    unfold wt
    refine (mul_le_mul_of_nonneg_left u (pow_nonneg (zero_le_one.trans h1) _)).trans ?_
    rw [← pow_add,Nat.add_sub_of_le b]
    refine le_trans ?_ (le_mul_of_one_le_left (mul_nonneg (pow_nonneg (zero_le_one.trans h1) _) (Real.exp_pos _).le) (Real.one_le_exp (Nat.cast_nonneg _)))
    exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans h1) _) (Real.one_le_exp (by positivity))
  · push Not at fail
    obtain ⟨H,sub,small,large⟩ := fail
    rw [incident_eq] at large
    refine ⟨H,sub,small,?_⟩
    rw [wt,← mul_assoc]
    exact mul_le_mul enough (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right large.le hg))
      (by positivity) (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans h1) _))

theorem lose_one {X : ℝ} (hx : 1 ≤ X) (hx2 : X ≤ 1/κ) (hκ : 0 < κ)
    {k m : ℕ} (h : (1-κ)*k ≤ (m:ℝ)) :
    X^k ≤ Real.exp k * X^m := by
  have xn := zero_le_one.trans hx
  rcases le_total k m with l | l
  · exact (pow_le_pow_right₀ hx l).trans (le_mul_of_one_le_left (pow_nonneg xn _)
      (Real.one_le_exp (by positivity)))
  have z : ((k-m : ℕ):ℝ) * (1/κ) ≤ k := by
    rw [Nat.cast_sub l,← mul_div_assoc,div_le_iff₀ hκ]
    linarith
  have b : X ≤ Real.exp (1/κ) :=
    hx2.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have a := pow_le_pow_left₀ xn b (k-m)
  rw [← Real.exp_natCast_mul] at a
  exact le_trans (le_of_eq (by rw [← pow_add,Nat.sub_add_cancel l]))
    (mul_le_mul_of_nonneg_right (a.trans (Real.exp_le_exp.mpr z)) (pow_nonneg xn _))

def manyEdges (W : Finset (Fin n)) (κ : ℝ) (s : Board n) :=
  (1-κ)*W.card ≤ ((inside W (U.net s)).card:ℝ)

theorem mass_minimum (W : Finset (Fin n)) (hc : 0 < c) (hn : 0 < (n:ℝ))
    (hp : c/n < 1) (hκ : 0 < κ) (low : κ*n ≤ W.card)
    (hnw : 1 ≤ (n:ℝ)/W.card) :
    ((n:ℝ)/W.card)^W.card * mass (c/n) (manyEdges W κ) ≤
      Real.exp ((1+3*c)*W.card) := by
  have hw := (mul_pos hκ hn).trans_le low
  have hx : (n:ℝ)/W.card ≤ 1/κ := by rw [div_le_div_iff₀ hw hκ]; linarith
  rw [← avg_ind, ← avg_mul,add_mul,one_mul,Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tilted (g:=0) (η:=0) W ∅ hc hn hp
    (by simp) (by simp) hw) (Real.exp_pos _).le)
  rw [← avg_mul]
  apply avg_mono (div_nonneg hc.le hn.le) hp.le
  intro s
  by_cases h : manyEdges W κ s
  · unfold manyEdges at h
    rw [inner_eq] at h
    rw [ind_yes (show manyEdges W κ s from by unfold manyEdges; rwa [inner_eq]),mul_one,
      wt,mul_zero,Real.exp_zero,mul_one]
    exact lose_one hnw hx hκ h
  rw [ind_no h,mul_zero]
  unfold wt
  positivity

theorem mass_untame (W : Finset (Fin n)) (hc : 0 < c) (hn : 0 < (n:ℝ))
    (hp : c/n < 1) (hκ : 0 < κ) (low : κ*n ≤ W.card)
    (hx : Real.exp g ≤ (n:ℝ)/W.card) (hg : 0 ≤ g)
    (hd : 0 < δ) (he : 0 < η) (small : η * Real.exp g ≤ 1) :
    ((n:ℝ)/W.card)^W.card * mass (c/n) (fun s =>
      manyEdges W κ s ∧ ¬ tame δ η W (U.net s)) ≤
      Real.exp ((2+3*c - δ*g)*W.card) := by
  have hw := (mul_pos hκ hn).trans_le low
  have hx2 : (n:ℝ)/W.card ≤ 1/κ := by rw [div_le_div_iff₀ hw hκ]; linarith
  let J := W.powerset.filter fun H => (H.card:ℝ) ≤ η*W.card
  let X := (n:ℝ)/W.card
  let f (H : Finset (Fin n)) (s : Board n) :=
    Real.exp W.card * wt X g (incident W H) (internal W ∩ s)
  have nn (H s) : 0 ≤ f H s := by unfold f wt X; positivity
  rw [← mul_le_mul_iff_left₀ (Real.exp_pos (δ * W.card * g)),← avg_ind,← avg_mul,← avg_mul_right]
  refine le_trans (b := avg (c/n) (fun s => ∑ H ∈ J, f H s)) ?_ ?_
  · apply avg_mono (div_nonneg hc.le hn.le) hp.le
    intro s
    by_cases h : manyEdges W κ s ∧ ¬ tame δ η W (U.net s)
    · rw [ind_yes h,mul_one]
      have b := h.1
      rw [manyEdges,inner_eq] at b
      obtain ⟨H,u,v,w⟩ := large_wt hx hg W s hd he
        (lose_one ((Real.one_le_exp hg).trans hx) hx2 hκ b) h.2
      exact w.trans (single_le_sum (f:=fun H => f H s) (fun H _ => nn H s)
        (mem_filter.mpr ⟨mem_powerset.mpr u,v⟩ : H ∈ J))
    rw [ind_no h,mul_zero,zero_mul]
    exact sum_nonneg fun H _ => nn H s
  rw [avg_sum]
  have cost : (J.card : ℝ) ≤ Real.exp W.card := by
    have b := card_filter_le W.powerset (fun H => (H.card:ℝ) ≤ η*W.card)
    rw [card_powerset] at b
    refine (Nat.cast_le.mpr b).trans ?_
    rw [Nat.cast_pow,Nat.cast_ofNat]
    simpa only [Nat.cast_ofNat,one_mul,mul_one,← Real.exp_natCast_mul] using
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith [Real.add_one_le_exp 1] : (2:ℝ) ≤ Real.exp 1) W.card
  have each (H) (h : H ∈ J) : avg (c/n) (f H) ≤ Real.exp W.card * Real.exp (3*c*W.card) := by
    unfold f
    rw [avg_mul]
    exact mul_le_mul_of_nonneg_left (tilted W H hc hn hp (mem_filter.mp h).2 small hw)
      (Real.exp_pos _).le
  refine (sum_le_sum each).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right cost (by positivity)).trans ?_
  simp only [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

end
end ULocal
