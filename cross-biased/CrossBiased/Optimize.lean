module

public import CrossBiased.Reduce

@[expose] public section
open Filter Topology Real
namespace CrossBiased
variable {U : Ultrafilter ℕ} {l r s : ℕ → ℕ} {t : ℕ} {z : ℝ}
theorem eventually_choose₂ {F : Filter ℕ} {P : ℕ → ℕ → ℕ → Prop}
    (h : ∀ᶠ m in F, ∃ i j, P m i j) : ∃ i j : ℕ → ℕ, ∀ᶠ m in F, P m (i m) (j m) := by
  classical
  have e (m) : ∃ i j, (∃ a b, P m a b) → P m i j := by
    by_cases u : ∃ a b, P m a b
    · obtain ⟨i,j,v⟩ := u; exact ⟨i,j,fun _ => v⟩
    exact ⟨0,0,fun a => (u a).elim⟩
  choose i j hij using e
  exact ⟨i,j,h.mono hij⟩


theorem fix_split (hm : Tendsto id (U : Filter ℕ) atTop)
    (hz : Tendsto (ratio l) U (𝓝 z)) (he : ∀ᶠ m in U, Eligible t l r s m) (ht : 2 ≤ t) :
    ∃ (i j : ℕ → ℕ) (d : ℤ), ∀ᶠ m in U, i m ≤ l m ∧ j m ≤ l m ∧
      i m+j m = l m+t ∧ (i m:ℝ)-j m = d ∧ prodAt t l r s m ≤ prodAt t l i j m := by
  obtain ⟨K,hK⟩ := exists_nat_gt (4*(z^2+1))
  have hk : 1 ≤ K := by exact_mod_cast (show (1:ℝ) ≤ K by nlinarith)
  have hb : Tendsto (leftBias t) U (𝓝 (1/2)) := (bias_tendsto (t := t) 1).comp hm
  have h : ∀ᶠ m in U, ∃ i j : ℕ, i ≤ l m ∧ j ≤ l m ∧ i+j = l m+t ∧ i ≤ j+K ∧ j ≤ i+K ∧
      prodAt t l r s m ≤ tail (l m) (leftBias t m) i*tail (l m) (rightBias t m) j := by
    filter_upwards [he,hb.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/4 < 1/2)),
      (hz.pow 2).eventually (gt_mem_nhds (show z^2 < z^2+1 by linarith)),
      hm.eventually (eventually_ge_atTop t)] with m e a b c
    obtain ⟨hr,hs,h,_⟩ := e
    obtain ⟨_,v,w⟩ := bias_order ht c
    have u : (rightBias t m-leftBias t m)*l m ≤ (K:ℝ)/8 := by
      rw [show (rightBias t m-leftBias t m)*l m = ratio l m^2/2 by
        rw [ratio_sq]; unfold leftBias rightBias bias; rw [←div_div,←div_div]; ring]
      linarith
    rw [←h]
    exact adjust K hk a.le w.le v.le u hr hs
  obtain ⟨i,j,hij⟩ := eventually_choose₂ h
  obtain ⟨D,hD⟩ := select_nat (K := 2*K) (f := fun m => i m+K-j m)
    (hij.mono fun m h => by obtain ⟨_,_,_,a,_,_⟩ := h; change i m+K-j m ≤ 2*K; omega)
  refine ⟨i,j,(D:ℤ)-K,?_⟩
  filter_upwards [hij,hD] with m h a
  obtain ⟨u,v,w,_,b,c⟩ := h
  refine ⟨u,v,w,?_,c⟩
  have e : (i m:ℝ)+K = D+j m := by exact_mod_cast (show i m+K = D+j m by omega)
  push_cast; linarith

theorem length_match (ht : 2 ≤ t) (hm : Tendsto id (U : Filter ℕ) atTop)
    (hp : ∀ᶠ m in U, m%2 = (t-1)%2)
    (hl : Tendsto l U atTop) (hz : Tendsto (ratio l) U (𝓝 z))
    {P : ℕ → ℝ} {a : ℝ}
    (hb : ∀ᶠ m in U, benchmark t m ≤ P m)
    (h : Tendsto (fun m => (l m:ℝ)*(P m-1/4)+
      √(l m:ℝ)*(coeff t*(1+ratio l m^2))) U (𝓝 a)) : z = 1 := by
  have e := first_of_second hl
    (((tendsto_const_nhds (x := (1:ℝ))).add (hz.pow 2)).const_mul (coeff t)) h
  have g : z * -(2*coeff t) ≤ -(coeff t*(1+z^2)) := by
    apply le_of_tendsto_of_tendsto (hz.mul (matched_first ht hm hp)) e
    filter_upwards [hb,hm.eventually (eventually_gt_atTop 0)] with m u v
    simp only [id_eq] at v
    rw [ratio,←mul_assoc,div_mul_cancel₀ _ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg _)
  have a : (2:ℝ) ≤ t := by exact_mod_cast ht
  have b : 0 < coeff t := div_pos (mul_pos cpos (by linarith)) (by norm_num)
  by_contra hn
  linarith only [g,mul_pos b (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))]

theorem second_bound (t : ℕ) (d : ℤ) : second t d 1 ≤ second t (-1) 1 := by
  have h : (1:ℝ)/4 ≤ ((d:ℝ)+1/2)^2 := by
    rcases le_or_gt 0 d with a|a
    · have : (0:ℝ) ≤ d := by exact_mod_cast a
      nlinarith
    · have : (d:ℝ) ≤ -1 := by exact_mod_cast (show d ≤ -1 by omega)
      nlinarith
  unfold second
  norm_num
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg c₀)]

theorem optimal_limit (ht : 2 ≤ t) (hm : Tendsto id (U : Filter ℕ) atTop)
    (hp : ∀ᶠ m in U, m%2 = (t-1)%2) (he : ∀ᶠ m in U, Eligible t l r s m) :
    Tendsto (fun m : ℕ => (m:ℝ)*(prodAt t l r s m-benchmark t m)) U (𝓝 0) := by
  have hl := length_top ht hm hp he
  obtain ⟨z,hz⟩ := length_ratio ht hm hp he hl
  obtain ⟨i,j,d,hij⟩ := fix_split hm hz he ht
  have h := product_limit (d := (d:ℝ)) (r := i) (s := j) ht hm hl hz
    (hij.mono fun _ a => ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1⟩)
  have h1 := length_match ht hm hp hl hz ((he.and hij).mono fun _ a =>
    a.1.2.2.2.trans a.2.2.2.2.2) h
  subst z
  have e := h.sub ((hz.pow 2).mul (matched_limit ht hm hp))
  have a : (2:ℝ) ≤ t := by exact_mod_cast ht
  have b : 0 < coeff t := div_pos (mul_pos cpos (by linarith)) (by norm_num)
  have f : Tendsto (fun m => (l m:ℝ)*(prodAt t l r s m-benchmark t m)) U (𝓝 0) := by
    have e₀ := e.sub (tendsto_const_nhds (x := second t d 1 - 1^2*second t (-1) 1))
    rw [sub_self] at e₀
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e₀
    · exact he.mono fun m w => mul_nonneg (by positivity) (sub_nonneg.mpr w.2.2.2)
    filter_upwards [hij,hm.eventually (eventually_gt_atTop 0)] with m u v
    simp only [id_eq] at v
    have hsq : ratio l m ^2*(m:ℝ) = l m := by rw [ratio_sq,div_mul_cancel₀ _ (by positivity)]
    have hrt : ratio l m * √(m:ℝ) = √(l m:ℝ) := by rw [ratio,div_mul_cancel₀ _ (by positivity)]
    have hv := mul_nonneg (mul_nonneg (sqrt_nonneg (l m:ℝ)) b.le) (sq_nonneg (1-ratio l m))
    have hw := mul_le_mul_of_nonneg_left u.2.2.2.2 (Nat.cast_nonneg (α := ℝ) (l m))
    linarith only [hw,hv,second_bound t d,
      congrArg (fun w : ℝ => w*(benchmark t m-1/4)) hsq,
      congrArg (fun w : ℝ => 2*w*ratio l m*coeff t) hrt]
  have g := f.div (hz.pow 2) (by norm_num)
  rw [zero_div] at g
  refine g.congr' ?_
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with m u
  rw [Pi.div_apply,ratio_sq,div_div_eq_mul_div]
  field_simp
end CrossBiased
