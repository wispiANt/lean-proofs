module

public import EntropyTest

@[expose] public section

/-! Hand estimate for the multiple intersections in the large-rank argument.
There is slack to use weaker bounds than the single-intersection test.
We choose c = h/v throughout, with a Bernoulli estimate below 3/8. -/
open Set Real
noncomputable section
namespace TwoColours.Tail
variable {r : ℕ} {C : Clock r} {L p : ℝ}

lemma small_ratio (hr : 29929 ≤ r) (hl : 173 ≤ L) (he : L^2 = r)
    (hp : p ∈ Ioo (0:ℝ) 1) (hx : p < 3/8) (ht : 1/2 ≤ C.τ p) :
    ratio C p ≤ p/L := by
  have h0 : 0 < L := by linarith
  have hp0 := hp.1
  have hq := sub_pos.mpr hp.2
  have ha : 4*p*(1-p) ≤ 15/16 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.le) (show 0 ≤ 5/8-p by linarith)]
  have hb : 8*L ≤ (16/15:ℝ)^(r-1) := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/15 by norm_num) (r-1)
    rw [Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one,show (1:ℝ)+1/15=16/15 by norm_num] at h
    nlinarith [mul_nonneg h0.le (sub_nonneg.mpr hl)]
  have hc : (15/16:ℝ)^(r-1) ≤ 1/(8*L) := by
    rw [show (15/16:ℝ) = (16/15)⁻¹ by norm_num,inv_pow,← one_div]
    exact one_div_le_one_div_of_le (by positivity) hb
  have hd := (pow_le_pow_left₀ (show 0 ≤ 4*p*(1-p) by positivity) ha (r-1)).trans hc
  have ht0 : 0 < C.τ p := by linarith
  unfold ratio
  rw [div_le_iff₀ ht0,show (4*p*(1-p))^r = (4*p*(1-p))^(r-1)*(4*p*(1-p)) by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  calc
    _ ≤ 1/(8*L)*(4*p) := mul_le_mul hd (by nlinarith) (by positivity) (by positivity)
    _ = p/L*(1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)

lemma ratio_sq (hr : 29929 ≤ r) (hp : p ∈ Ioo (0:ℝ) 1)
    (budget : (4*p*(1-p))^r ≤ C.τ p) (ht : p < 1/2 → 1/2 ≤ C.τ p) :
    ratio C p / C.h p ^ 2 ≤ 32 := by
  have hh := C.hpos (Ioo_subset_Icc_self hp)
  have hg := C.above _ hp
  have ht0 := (C.budget p hp).1
  have h0 := hp.1
  have h1 := sub_pos.mpr hp.2
  rw [div_le_iff₀ (sq_pos_of_pos hh)]
  by_cases hl : p < 1/2
  · have ha : 4*p*(1-p) ≤ 1 := by nlinarith [sq_nonneg (2*p-1)]
    have hb := pow_le_pow_of_le_one (show 0 ≤ 4*p*(1-p) by positivity) ha (show 2 ≤ r by omega)
    unfold ratio
    rw [div_le_iff₀ ht0]
    calc
      _ ≤ (4*p*(1-p))^2 := hb
      _ ≤ (4*C.h p)^2 := pow_le_pow_left₀ (by positivity) (by nlinarith) _
      _ = 32*C.h p^2*(1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (ht hl) (by positivity)
  · have ha := (div_le_one ht0).mpr budget
    unfold ratio
    nlinarith

lemma scale_cancel (m : ℝ → ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
    scaleB C m 2 p * (C.h p/p) = ratio C p / (C.h p * ((1-p)*m p)) := by
  have := hp.1
  have := C.hpos (Ioo_subset_Icc_self hp)
  unfold scaleB
  field_simp

lemma theta_cancel (hp : p ∈ Ioo (0:ℝ) 1) :
    (1-theta C p)*(C.h p/p) = 1-eta C p := by
  have := hp.1
  have := sub_pos.mpr hp.2
  have := C.hpos (Ioo_subset_Icc_self hp)
  unfold theta eta
  field_simp
  ring

/-- A weaker collection of inequalities than the ones used for single
intersections. At the join 1/2 take the derivative from the right. -/
structure ManyData (C : Clock r) (R dh m : ℝ → ℝ) (L : ℝ) : Prop where
  size : 173 ≤ L
  rank : L^2 = r
  budget : ∀ p ∈ Ioo (0:ℝ) 1, (4*p*(1-p))^r ≤ C.τ p
  leftBudget : ∀ p ∈ Ioo (0:ℝ) (1/2), 1/2 ≤ C.τ p
  growthLow : ∀ p ∈ Ioo (0:ℝ) (3/8), 1 ≤ m p
  growthLeft : ∀ p ∈ Ico (3/8:ℝ) (1/2), L ≤ m p
  growthRight : ∀ p ∈ Ico (1/2:ℝ) 1, 1 ≤ (1-p)*m p
  cap : ∀ p ∈ Ioo (0:ℝ) 1, eta C p ≤ 1/(2*L)
  capRight : ∀ p ∈ Ico (1/2:ℝ) 1, eta C p ≤ 1/(r:ℝ)
  slope : ∀ p ∈ Ioo (0:ℝ) 1, dh p ≤ 1
  price : ∀ p ∈ Ioo (0:ℝ) 1, R p * eta C p ≤ 1/L
  nonneg : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ R p

variable {R dh dy m : ℝ → ℝ}

lemma ManyData.left (h : ManyData C R dh m L) (hr : 29929 ≤ r) (hp : p ∈ Ioo (0:ℝ) 1)
    (hx : p < 1/2) : scaleB C m 2 p * (C.h p/p) ≤ 8/L := by
  rw [scale_cancel m hp]
  have h0 : 0 < L := lt_of_lt_of_le (by norm_num) h.size
  have hh := C.hpos (Ioo_subset_Icc_self hp)
  have hg := C.above _ hp
  have ht0 := (C.budget p hp).1
  have hq : 1/2 ≤ 1-p := by linarith
  have hq' := sub_pos.mpr hp.2
  rcases lt_or_ge p (3/8) with ht|ht
  · have hm := h.growthLow p ⟨hp.1,ht⟩
    have hm0 : 0 < m p := by linarith
    have ha := small_ratio hr h.size h.rank hp ht (h.leftBudget p ⟨hp.1,hx⟩)
    have hb : 1/2 ≤ (1-p)*m p := hq.trans (le_mul_of_one_le_right hq'.le hm)
    rw [div_le_div_iff₀ (by positivity) h0]
    have hc := (le_div_iff₀ h0).mp ha
    nlinarith [mul_le_mul_of_nonneg_left hb hh.le]
  · have hm := h.growthLeft p ⟨ht,hx⟩
    have hm0 := h0.trans_le hm
    have ha : ratio C p ≤ 1 := (div_le_one ht0).mpr (h.budget p hp)
    have hb := mul_le_mul (ht.trans hg) (mul_le_mul hq hm h0.le hq'.le)
      (by positivity) hh.le
    rw [div_le_div_iff₀ (by positivity) h0]
    nlinarith [mul_le_mul_of_nonneg_right ha h0.le]

lemma ManyData.right (h : ManyData C R dh m L) (hp : p ∈ Ioo (0:ℝ) 1)
    (hx : 1/2 ≤ p) : scaleB C m 2 p * (C.h p/p) ≤ 2 := by
  rw [scale_cancel m hp]
  have hh := C.hpos (Ioo_subset_Icc_self hp)
  have hg := C.above _ hp
  have ht0 := (C.budget p hp).1
  have ha : ratio C p ≤ 1 := (div_le_one ht0).mpr (h.budget p hp)
  have hm := h.growthRight p ⟨hx,hp.2⟩
  have hb := le_mul_of_one_le_right hh.le hm
  rw [div_le_iff₀ (hh.trans_le hb)]
  linarith

lemma ManyData.total (h : ManyData C R dh m L) :
    (1+Real.sqrt (((r-1-2:ℕ):ℝ)*(1/(2*L))/(1-1/(2*L)))) * (6/L + 32/(r:ℝ)) ≤ 127/128 := by
  have hl := h.size
  have h0 : 0 < L := by linarith
  have ha : 1/(2*L) ≤ 1/2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hb : ((r-1-2:ℕ):ℝ) ≤ L^2 := by rw [h.rank]; exact_mod_cast (show r-1-2 ≤ r by omega)
  have hc : ((r-1-2:ℕ):ℝ)*(1/(2*L))/(1-1/(2*L)) ≤ L := by
    rw [div_le_iff₀ (by linarith)]
    calc
      _ ≤ L^2*(1/(2*L)) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = L*(1-1/2) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h0.le
  have hd := (Real.sqrt_le_sqrt hc).trans (show √L ≤ L/13 by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_right hl h0.le]⟩)
  have he : 6/L+32/(r:ℝ) ≤ 7/L := by
    rw [← h.rank]
    field_simp
    linarith
  calc
    _ ≤ L/10 * (7/L) := mul_le_mul (by linarith) he (by positivity) (by positivity)
    _ = 7/10 := by field_simp
    _ ≤ _ := by norm_num


lemma ManyData.early (h : ManyData C R dh m L) (hr : 29929 ≤ r)
    (s : SmoothClock C dh dy m) (hp : p ∈ Ioo (0:ℝ) 1) :
    2 * scaleB C m 2 p * (C.h p/p) *
      (eta C p*(1-eta C p+r*eta C p/2)+dh p*(1/L)) ≤ 6/L := by
  have hl := h.size
  have h0 : 0 < L := by linarith
  have hy := eta_nn C hp
  have hy' := h.cap p hp
  have hdh := mul_le_mul_of_nonneg_right (h.slope p hp) (show 0 ≤ 1/L by positivity)
  have hs := s.scale_nn 2 hp
  have hc := div_nonneg (C.hpos (Ioo_subset_Icc_self hp)).le hp.1.le
  rw [mul_assoc 2 (scaleB C m 2 p)]
  by_cases hx : p < 1/2
  · have he : (r:ℝ)*eta C p^2 ≤ 1/4 := by
      rw [← h.rank]
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hy' 2) (sq_nonneg _)).trans ?_
      field_simp
      norm_num
    have he' : 1/L ≤ 1/173 := one_div_le_one_div_of_le (by norm_num) hl
    have he'' : 1/(2*L) ≤ 1/173 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hb : eta C p*(1-eta C p+r*eta C p/2)+dh p*(1/L) ≤ 1/4 := by
      nlinarith only [hy',he,he',he'',hdh,sq_nonneg (eta C p)]
    calc
      _ ≤ 2*(8/L)*(1/4) := (mul_le_mul_of_nonneg_left hb (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.left hr hp hx) (by norm_num)) (by norm_num))
      _ ≤ _ := by field_simp; linarith
  · have hr0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have ht := h.capRight p ⟨le_of_not_gt hx,hp.2⟩
    have he : (r:ℝ)*eta C p ≤ 1 := by linarith [(le_div_iff₀ hr0).mp ht]
    have hm : eta C p ≤ 1/(3*L) := ht.trans (one_div_le_one_div_of_le (by positivity)
      (by rw [← h.rank]; nlinarith [mul_le_mul_of_nonneg_right hl h0.le]))
    have hw : 3*eta C p ≤ 1/L := by
      rw [le_div_iff₀ h0]
      linarith [(le_div_iff₀ (by positivity : 0 < 3*L)).mp hm]
    have hb : eta C p*(1-eta C p+r*eta C p/2)+dh p*(1/L) ≤ 3/2*(1/L) := by
      nlinarith only [mul_le_mul_of_nonneg_right he hy,hw,hdh,sq_nonneg (eta C p)]
    calc
      _ ≤ 2*2*(3/2*(1/L)) := (mul_le_mul_of_nonneg_left hb (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.right hp (le_of_not_gt hx)) (by norm_num)) (by positivity))
      _ = _ := by ring

lemma ManyData.late (h : ManyData C R dh m L) (hr : 29929 ≤ r)
    (hp : p ∈ Ioo (0:ℝ) 1) :
    ratio C p*R p*theta C p^2 ≤ 32/(r:ℝ) := by
  have ht := ratio_sq hr hp (h.budget p hp) (fun hx => h.leftBudget p ⟨hp.1,hx⟩)
  have h0 : 0 < L := lt_of_lt_of_le (by norm_num) h.size
  have hn := h.nonneg p hp
  have hy := eta_nn C hp
  calc
    _ = ratio C p / C.h p^2 * (R p*eta C p*eta C p) := by unfold theta; ring
    _ ≤ 32*(1/L*(1/(2*L))) := mul_le_mul ht
      (mul_le_mul (h.price p hp) (h.cap p hp) hy (by positivity))
      (by positivity) (by norm_num)
    _ ≤ _ := by rw [← h.rank]; field_simp; norm_num

theorem ManyData.test (h : ManyData C R dh m L) (hr : 29929 ≤ r)
    (s : SmoothClock C dh dy m) {z : Prices}
    (hz : ∀ k ≥ 2, ∀ p ∈ Ioo (0:ℝ) 1, z k p = 1-C.h p) :
    ManyTest C R z dh m (1/(2*L)) (6/L) (32/(r:ℝ)) := by
  have hl := h.size
  have h0 : 0 < L := by linarith
  refine ⟨⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩,
    h.cap,by positivity,by positivity,?_,?_,h.total⟩
  · intro v hv q hq hvq
    refine ⟨1/L,C.h v/v,?_,(one_le_div hv.1).mpr (C.above _ hv),?_,h.early hr s hv⟩
    · have ht := (div_le_one (sub_pos.mpr hv.2)).mpr (sub_le_sub_left hvq 1)
      have ht' := div_nonneg (sub_pos.mpr hq.2).le (sub_pos.mpr hv.2).le
      exact (mul_le_of_le_one_right (mul_nonneg (h.nonneg q hq) (eta_nn C hq))
        (pow_le_one₀ ht' ht)).trans (h.price q hq)
    · rw [mul_assoc,theta_cancel hv]
      have ha : 1/(2*L) ≤ 1/2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith [h.cap v hv]
  · intro k hk _ v hv
    have he : widen C z k v = 1 := by
      rw [widen,hz k hk v hv,eta,← add_div,div_eq_iff (sub_pos.mpr hv.2).ne']
      ring
    rw [he,one_pow,mul_one]
    exact h.late hr hv

end TwoColours.Tail
