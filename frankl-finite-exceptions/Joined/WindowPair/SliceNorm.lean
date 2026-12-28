module

public import Joined.Last.LevelsD

@[expose] public section

namespace WindowPair

open Finset Last.Lev
open scoped BigOperators InnerProductSpace

universe u
variable {α : Type u} [DecidableEq α] {I : Finset α} {A B : ℕ}

/-- The squared norm of the average over a disjoint `B`-set on degree one. -/
noncomputable def disRate (M A B : ℕ) : ℝ := (A:ℝ)/(M-B:ℕ)*((B:ℝ)/(M-A:ℕ))

theorem disRate_nonneg (M A B : ℕ) : 0 ≤ disRate M A B := by unfold disRate; positivity

theorem tsq_le {M j : ℕ} (hAB : A+B ≤ M) (hA : A < M) (hB : B < M) :
    tsq B A M j ≤ disRate M A B^j := by
  unfold tsq disRate
  rw [mul_pow]
  exact mul_le_mul (cf_le (by omega) hB) (cf_le hAB hA) (cf_nonneg _ _ _ _) (by positivity)

theorem disRate_le_one {M : ℕ} (hAB : A+B ≤ M) (hA : A < M) (hB : B < M) :
    disRate M A B ≤ 1 := by
  have h₁ : (A:ℝ)/(M-B:ℕ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : A ≤ M-B))
    (Nat.cast_nonneg _)
  have h₂ : (B:ℝ)/(M-A:ℕ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : B ≤ M-A))
    (Nat.cast_nonneg _)
  exact (mul_le_mul h₁ h₂ (by positivity) zero_le_one).trans_eq (one_mul 1)

theorem mem_V_one {x : E I B} (hx : x ∈ V I B 1) : ∃ c : ℝ, ∀ X, x X = c := by
  refine Submodule.span_induction (p := fun y _ => ∃ c : ℝ, ∀ X, y X = c) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨J,⟨-,hJ⟩,rfl⟩
    have : J = ∅ := card_eq_zero.mp (by omega)
    subst this
    exact ⟨1,fun X => by change Last.Lev.sub ∅ X.1 = 1; simp [Last.Lev.sub]⟩
  · exact ⟨0,fun X => rfl⟩
  · rintro x y - - ⟨c,hc⟩ ⟨c',hc'⟩
    exact ⟨c+c',fun X => by change x X+y X = _; rw [hc,hc']⟩
  · rintro a x - ⟨c,hc⟩
    exact ⟨a*c,fun X => by change a*x X = _; rw [hc]⟩

/-- Functions of degree at most one are linear statistics. -/
theorem mem_V_two (hB : 0 < B) {x : E I B} (hx : x ∈ V I B 2) :
    ∃ w : α → ℝ, ∀ X, x X = ∑ a ∈ X.1, w a := by
  refine Submodule.span_induction (p := fun y _ => ∃ w : α → ℝ, ∀ X, y X = ∑ a ∈ X.1, w a)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨J,⟨-,hJ⟩,rfl⟩
    rcases (by omega : J.card = 0 ∨ J.card = 1) with h|h
    · have : J = ∅ := card_eq_zero.mp h
      subst this
      refine ⟨fun _ => 1/B,fun X => ?_⟩
      have hB' : (B:ℝ) ≠ 0 := by positivity
      change Last.Lev.sub ∅ X.1 = _
      rw [sum_const,(mem_powersetCard.mp X.2).2]
      simp [Last.Lev.sub,hB']
    · obtain ⟨a,rfl⟩ := card_eq_one.mp h
      refine ⟨fun b => if b = a then 1 else 0,fun X => ?_⟩
      change Last.Lev.sub {a} X.1 = _
      simp [Last.Lev.sub]
  · exact ⟨fun _ => 0,fun X => by simp⟩
  · rintro x y - - ⟨w,hw⟩ ⟨w',hw'⟩
    exact ⟨fun a => w a+w' a,fun X => by
      change x X+y X = _; rw [hw,hw',sum_add_distrib]⟩
  · rintro c x - ⟨w,hw⟩
    exact ⟨fun a => c*w a,fun X => by change c*x X = _; rw [hw,mul_sum]⟩

/-- `‖E[h(Y)|X]‖² ≤ ρ‖h‖²` for centred `h` and a disjoint pair `X`, `Y`. -/
theorem dis_centred (hAB : A+B ≤ I.card) (hA : A < I.card) (hB : B < I.card)
    {h : Finset α → ℝ} (h₀ : ∑ X ∈ powersetCard B I, h X = 0) :
    ms I A (dis I B h) ≤ disRate I.card A B*ms I B h := by
  rw [ms_dis hAB,ms_split,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · have hp : pr I B 0 (res I B h) = 0 := by
      have hm := pr_mem (j := 0) (res I B h)
      obtain ⟨c,hc⟩ := mem_V_one hm.1
      have h₁ : ⟪pr I B 0 (res I B h),pr I B 0 (res I B h)⟫_ℝ =
          ⟪res I B h,pr I B 0 (res I B h)⟫_ℝ := by
        rw [pr_symm,pr_of_mem hm,ite_eq_left rfl]
      have h₂ : pr I B 0 (res I B h) = res I B (fun _ => c) := by ext X; exact hc X
      rw [h₂] at h₁
      rw [inner_res h,← sum_mul,h₀,zero_mul] at h₁
      rw [h₂]
      exact inner_self_eq_zero.mp h₁
    rw [hp]; simp
  · refine mul_le_mul_of_nonneg_right ((tsq_le hAB hA hB).trans ?_) (sq_nonneg _)
    calc _ ≤ disRate I.card A B^1 :=
          pow_le_pow_of_le_one (disRate_nonneg _ _ _) (disRate_le_one hAB hA hB) hj
      _ = _ := pow_one _

/-- `‖E[h(Y)|X]‖² ≤ ‖Π_{≤1}h‖²+ρ²‖h‖²`, the projection bounded by correlations. -/
theorem dis_linear (hAB : A+B ≤ I.card) (hA : A < I.card) (hB : B < I.card) (hB₀ : 0 < B)
    {h : Finset α → ℝ} {q : ℝ} (hq : ∀ w : α → ℝ,
      (𝔼 X ∈ powersetCard B I, h X*∑ a ∈ X, w a)^2 ≤
        q*𝔼 X ∈ powersetCard B I, (∑ a ∈ X, w a)^2) (hq₀ : 0 ≤ q) :
    ms I A (dis I B h) ≤ q+disRate I.card A B^2*ms I B h := by
  set K : ℝ := ((I.card.choose B : ℕ) : ℝ) with hK
  have hK₀ : 0 < K := by rw [hK]; exact_mod_cast Nat.choose_pos hB.le
  set x := res I B h with hx
  -- the linear part
  let y := (V I B 2).starProjection x
  have hy : y ∈ V I B 2 := Submodule.starProjection_apply_mem _ _
  obtain ⟨w,hw⟩ := mem_V_two hB₀ hy
  have hyw : y = res I B (fun X => ∑ a ∈ X, w a) := by ext X; exact hw X
  have hyy : ⟪x,y⟫_ℝ = ‖y‖^2 := by
    have := Submodule.inner_starProjection_left_eq_right (V I B 2) x y
    rw [Submodule.starProjection_eq_self_iff.mpr hy] at this
    rw [← this,real_inner_self_eq_norm_sq]
  have hyq : ‖y‖^2 ≤ q*K := by
    have h₁ := hq w
    rw [expect_eq_sum_div_card,expect_eq_sum_div_card,card_powersetCard,← hK] at h₁
    have h₂ : ∑ X ∈ powersetCard B I, h X*∑ a ∈ X, w a = ‖y‖^2 := by
      rw [← hyy,hyw,hx,inner_res]
    have h₃ : ∑ X ∈ powersetCard B I, (∑ a ∈ X, w a)^2 = ‖y‖^2 := by
      rw [← real_inner_self_eq_norm_sq]
      conv_rhs => rw [hyw,inner_res]
      simp only [sq]
    rw [h₂,h₃,div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) hK₀] at h₁
    rcases (sq_nonneg ‖y‖).eq_or_lt with h₄|h₄
    · rw [← h₄]; positivity
    · have h₅ : ‖y‖^2*(‖y‖^2*K) ≤ ‖y‖^2*(q*K*K) := by nlinarith
      have := le_of_mul_le_mul_left h₅ h₄
      exact le_of_mul_le_mul_right this hK₀
  have hlow : ‖pr I B 0 x‖^2+‖pr I B 1 x‖^2 = ‖y‖^2 := by
    have h₁ : pr I B 0 x+pr I B 1 x = y := by
      rw [pr_apply,pr_apply,V_zero]; simp [y]
    have h₂ := L_orth zero_ne_one (pr_mem (j := 0) x) (pr_mem (j := 1) x)
    rw [← h₁,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_add_right,
      real_inner_comm (pr I B 0 x) (pr I B 1 x),h₂]
    ring
  have hr₀ := disRate_nonneg I.card A B
  have hr₁ := disRate_le_one hAB hA hB
  rw [ms_dis hAB,ms_split,← hK,← hx,← mul_div_assoc,← sub_nonneg]
  have hs : ∀ j ∈ range (B+1), tsq B A I.card j*‖pr I B j x‖^2 ≤
      (if j < 2 then ‖pr I B j x‖^2 else 0)+
        disRate I.card A B^2*‖pr I B j x‖^2 := by
    intro j _
    have ht := tsq_le (j := j) hAB hA hB
    split_ifs with hj
    · have : tsq B A I.card j ≤ 1 := ht.trans (pow_le_one₀ hr₀ hr₁)
      have h₁ := mul_le_mul_of_nonneg_right this (sq_nonneg ‖pr I B j x‖)
      have : 0 ≤ disRate I.card A B^2*‖pr I B j x‖^2 := by positivity
      linarith
    · rw [zero_add]
      exact mul_le_mul_of_nonneg_right (ht.trans
        (pow_le_pow_of_le_one hr₀ hr₁ (by omega))) (sq_nonneg _)
  have h₁ := sum_le_sum hs
  rw [sum_add_distrib,← mul_sum] at h₁
  have h₂ : ∑ j ∈ range (B+1), (if j < 2 then ‖pr I B j x‖^2 else 0) = ‖y‖^2 := by
    rw [← sum_filter,← hlow]
    have : (range (B+1)).filter (· < 2) = {0,1} := by ext j; simp; omega
    rw [this,sum_pair zero_ne_one]
  rw [h₂] at h₁
  have h₃ : (∑ j ∈ range (B+1), tsq B A I.card j*‖pr I B j x‖^2)/K ≤
      (q*K+disRate I.card A B^2*∑ j ∈ range (B+1), ‖pr I B j x‖^2)/K :=
    div_le_div_of_nonneg_right (h₁.trans (by linarith)) hK₀.le
  rw [add_div,mul_div_cancel_right₀ _ hK₀.ne'] at h₃
  linarith

end WindowPair
