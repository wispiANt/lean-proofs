module

public import Width.Chords

@[expose] public section

/-! Interpolation of the projection inequality with an arbitrary endpoint.
The parameter v is a/z, the reciprocal relative density at the cap. -/
noncomputable section
open scoped Classical
open Finset Real FT
namespace Width

def loss (a l v : ℝ) := l*(v/a-1)
def gain (a l v : ℝ) := (1-loss a l v)/(1-loss a l 1)

structure Cap (m a l s θ v : ℝ) : Prop where
  above : 1 < v
  small : l*(v/a) < 1/2
  radius : (m+2)*(l*(v/a)) ≤ 2
  positive : 0 < gain a l v
  endpoint : -(1-θ)*log v < m*log (gain a l v) ∨
    (v ≤ a/s ∧ -(1-θ)*log (a/s) < m*log (gain a l v))

private lemma segment {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1) (x : ℝ) :
    exp (r*x) ≤ r*exp x + (1-r) := by
  have H (y : ℝ) : (y-r*x+1) * exp (r*x) ≤ exp y := by
    have ht := mul_le_mul_of_nonneg_right (add_one_le_exp (y-r*x)) (exp_pos (r*x)).le
    rwa [← exp_add, sub_add_cancel] at ht
  have h0 := H 0
  rw [exp_zero] at h0
  linarith only [mul_le_mul_of_nonneg_left (H x) hr,
    mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hs)]

variable {m a l s θ v : ℝ}

lemma interpolate (ha : 0 < a) (hl : 0 < l) (hb : loss a l 1 < 1)
    (hm : 0 < m) (hs : 0 < s) (hsa : s < a) (ht : θ < 1)
    (C : Cap m a l s θ v) :
    -(1-θ)*log (a/s) < m*log (gain a l (min (a/s) v)) := by
  rcases C.endpoint with h|⟨h,e⟩
  · have hy := (one_lt_div hs).mpr hsa
    have hv := C.above
    let u := min (a/s) v
    have hu : 1 < u := lt_min hy hv
    have hu' : 0 < u := by linarith
    let r := log u / log v
    have hr : 0 < r := div_pos (log_pos hu) (log_pos hv)
    have hr' : r ≤ 1 := (div_le_one (log_pos hv)).mpr (log_le_log hu' (min_le_right _ _))
    have er : r*log v = log u := div_mul_cancel₀ _ (log_pos hv).ne'
    have he := segment hr.le hr' (log v)
    rw [er,exp_log hu',exp_log (by linarith : 0 < v)] at he
    have gt : r*gain a l v+(1-r) ≤ gain a l u := by
      have hp := sub_pos.mpr hb
      unfold gain
      rw [le_div_iff₀ hp,add_mul,mul_assoc,div_mul_cancel₀ _ hp.ne']
      unfold loss
      field_simp
      linarith only [mul_le_mul_of_nonneg_left he hl.le]
    have g := segment hr.le hr' (log (gain a l v))
    rw [exp_log C.positive] at g
    have gg := log_le_log (exp_pos _) (g.trans gt)
    rw [log_exp] at gg
    have hu'' := log_le_log hu' (show u ≤ a/s from min_le_left _ _)
    have hh := mul_lt_mul_of_pos_left h hr
    rw [show r * (-(1-θ)*log v) = -(1-θ)*log u by rw [← er]; ring] at hh
    change _ < m*log (gain a l u)
    linarith only [hh,mul_le_mul_of_nonneg_left gg hm.le,
      mul_le_mul_of_nonpos_left hu'' (show -(1-θ) ≤ 0 by linarith)]
  · rwa [min_eq_right h]

variable {ι : Type} {I : Finset ι} {δ : ι → ℝ}

structure Witness (I : Finset ι) (s b : ℝ) (δ : ι → ℝ) (l : ℝ) : Prop where
  exists_loss : ∃ L : ℝ, (0 ≤ L ∧ L < 1) ∧
    L / ((1-s)*(1-L)) < 1 ∧ ↑I.card * (L / ((1-s)*(1-L))) ≤ 2 ∧
    (∀ i ∈ I, l*l*(δ i*(1-δ i)) ≤ (δ i*L)^2*s/(1-s)) ∧
    b^I.card < ∏ i ∈ I, δ i * (1-L)

private lemma geometric {x y u : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hu : 1 ≤ u)
    (hp : x*y ≤ u^2) : (x-1)*(y-1) ≤ (u-1)^2 := by
  rcases le_total (2*u) (x+y) with h|h
  · linarith
  · nlinarith [sq_nonneg (x-y),mul_nonneg (show 0 ≤ 2*u-(x+y) by linarith)
      (show 0 ≤ 2*u+x+y-4 by linarith)]

lemma witness {b : ℝ} (ha : 0 < a) (ha' : a < 1) (hl : 0 < l)
    (hb : 0 < b) (he : b = a*(1-loss a l 1))
    (hm : 0 < (I.card:ℝ)) (hs : 0 < s) (hsa : s < a)
    (hd : ∀ i ∈ I, s ≤ δ i ∧ δ i ≤ 1)
    (ht : θ < 1) (C : Cap I.card a l s θ v)
    (hp : 2*(log a-log v) ≤ log s + ∑ i ∈ I, log (δ i))
    (hh : (1-θ)*(log a-log s) ≤ ∑ i ∈ I, (log (δ i)-log a)) :
    Witness I s b δ l := by
  let u := min (a/s) v
  let L := loss a l u
  have hu : 1 < u := lt_min ((one_lt_div hs).mpr hsa) C.above
  have hv : 0 < v := by linarith [C.above]
  have hs' := sub_pos.mpr (hsa.trans ha')
  have hu' : 1 ≤ u/a := (one_le_div ha).mpr (by linarith)
  have hL : 0 ≤ L := mul_nonneg hl.le (sub_nonneg.mpr hu')
  have h1 : L + l = l*(u/a) := by unfold L loss; ring
  have h2 : l*(u/a) ≤ l*(v/a) := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (min_le_right _ _) ha.le) hl.le
  have h3 : L < 1/2 := by linarith [C.small]
  have h4 : s*(u/a) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one ha,mul_comm]
    exact (le_div_iff₀ hs).mp (min_le_left _ _)
  have h5 : L ≤ l*(v/a)*(1-s) := by
    have h6 := mul_le_mul_of_nonneg_right h2 hs'.le
    linarith only [h1,h6,mul_le_mul_of_nonneg_left h4 hl.le]
  have h6 : (1-s)*(1-L) > 0 := mul_pos hs' (by linarith)
  refine ⟨L,⟨hL,by linarith⟩, (div_lt_one h6).mpr ?_,?_,?_,?_⟩
  · linarith only [h5,mul_lt_mul_of_pos_right C.small hs',mul_lt_mul_of_pos_left h3 hs']
  · rw [← mul_div_assoc,div_le_iff₀ h6]
    linarith only [mul_le_mul_of_nonneg_left h5 hm.le,
      mul_le_mul_of_nonneg_right C.radius hs'.le,
      mul_le_mul_of_nonneg_right (show L ≤ l*(v/a) by linarith) hs'.le]
  · intro i hi
    obtain ⟨hdi,hdi'⟩ := hd i hi
    have pi := hs.trans_le hdi
    have hz : (a/v)^2 ≤ s*δ i := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_pow,log_div ha.ne' hv.ne',log_mul hs.ne' pi.ne']
      have hsum : ∑ j ∈ I, log (δ j) ≤ log (δ i) := by
        rw [← add_sum_erase _ _ hi]
        exact add_le_of_nonpos_right (sum_nonpos fun j hj =>
          log_nonpos (hs.trans_le (hd j (mem_erase.mp hj).2).1).le (hd j (mem_erase.mp hj).2).2)
      push_cast
      linarith
    have ht' : 1/s*(1/δ i) ≤ (u/a)^2 := by
      rw [one_div,one_div,← mul_inv]
      have hw : a/u ≤ s ∨ u = v := by
        unfold u
        cases le_total (a/s) v with
        | inl h => left; rw [min_eq_left h,div_div_cancel₀ ha.ne']
        | inr h => exact Or.inr (min_eq_right h)
      have hpu : 0 < u := by linarith
      rw [← inv_div,inv_pow]
      apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
      rcases hw with h|h
      · rw [sq]; exact mul_le_mul h (h.trans hdi) (by positivity) hs.le
      · rwa [h]
    have hg := geometric ((one_le_div hs).mpr (by linarith))
      ((one_le_div pi).mpr hdi') hu' ht'
    rw [le_div_iff₀ hs']
    unfold L loss
    field_simp at hg ⊢
    exact hg
  · have hp' := sub_pos.mpr (show L < 1 by linarith)
    have hb' : 0 < 1-loss a l 1 := pos_of_mul_pos_right (he ▸ hb) ha.le
    have hi := interpolate ha hl (by linarith) hm hs hsa ht C
    change _ < _ * log ((1-L)/(1-loss a l 1)) at hi
    rw [log_div ha.ne' hs.ne',log_div hp'.ne' hb'.ne'] at hi
    have hpos i (h : i ∈ I) := mul_pos (hs.trans_le (hd i h).1) hp'
    apply (log_lt_log_iff (by positivity) (prod_pos hpos)).mp
    rw [log_pow,he,log_mul ha.ne' hb'.ne',log_prod (fun i h => (hpos i h).ne')]
    rw [sum_congr rfl (fun i h => log_mul (hs.trans_le (hd i h).1).ne' hp'.ne'),
      sum_add_distrib,sum_const,nsmul_eq_mul]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hh
    linarith only [hh,hi]

end Width
