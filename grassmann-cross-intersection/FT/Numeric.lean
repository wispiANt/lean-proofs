module

public import FT.NumericChord
public import FT.Basic

@[expose] public section

/-! informal-proof.md §8, including the H = 2 adjustment. -/

noncomputable section
namespace FT.Numeric
open Real Finset

/-- Slot data after scaling the shadows. -/
structure Slot (q u y : ℝ) (H h : ℕ) (x v L l : ℝ) : Prop where
  hmin : 2 ≤ h
  pos : 0 < v
  lt : v < 1
  xmin : 1/y ≤ x
  dens_le : v*x ≤ 1
  pair : y/x ≤ qnum q h
  low : x ≤ 1 → v = u ∧ h = H
  Lnn : 0 ≤ L
  lnn : 0 ≤ l
  llt : l < 1
  rel : l * (q^h-1) ≤ (1-l)*(1-u)
  sq : L^2*(1-u)*(1-v) = l^2*(y-u)*(1/x-v)

def eta (h : ℕ) (x : ℝ) := if x ≤ 1 then slope h else slope h / 2

private theorem geom {y z u w : ℝ} (hu : 0 ≤ u) (hy : u ≤ y) (hz : u ≤ z)
    (hw : u ≤ w) (hp : y*z ≤ w^2) : (y-u)*(z-u) ≤ (w-u)^2 := by
  rcases le_total (2*w) (y+z) with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h hu]
  · nlinarith [sq_nonneg (y-z), mul_nonneg (show 0 ≤ 2*w-(y+z) by linarith)
      (show 0 ≤ 2*w + y + z - 4*u by linarith)]

private theorem loss_cap {y z u v B : ℝ} (hy : 1 ≤ y) (hu : 0 < u) (hu' : u < 1)
    (hv : 0 < v) (hv' : v < 1) (hz : v ≤ z) (hz' : z ≤ y) (hB : 2 ≤ B)
    (hp : y*z ≤ B^2) (hl : 1 ≤ z → v = u) :
    (1-u)*(y-u)*(z-v) ≤ (1-v)*((min (if 1 ≤ z then y else √y) B)-u)^2 := by
  have hsy : 1 ≤ √y := Real.one_le_sqrt.mpr hy
  by_cases h : 1 ≤ z
  · rw [ite_eq_left h, hl h, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply geom hu.le (by linarith) (by linarith) (le_min (by linarith) (by linarith))
    rcases le_total y B with h' | h'
    · rw [min_eq_left h']; nlinarith
    · rw [min_eq_right h']; exact hp
  · rw [ite_eq_right h]
    have he : z-v ≤ (1-v)*z := by nlinarith
    have hmid : (1-u)*(y-u)*z ≤ (min √y B-u)^2 := by
      rcases le_total (√y) B with h' | h'
      · rw [min_eq_left h']
        have h0 := mul_le_mul_of_nonneg_left (lt_of_not_ge h).le
          (mul_nonneg (show 0 ≤ 1-u by linarith) (show 0 ≤ y-u by linarith))
        rw [mul_one] at h0
        apply h0.trans
        exact geom hu.le (by linarith) (by linarith) (by linarith)
          (by rw [sq_sqrt (by linarith : 0 ≤ y), one_mul])
      · rw [min_eq_right h']
        have h1 : (y-u)*z ≤ B^2 := by nlinarith
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1-u by linarith)
        rw [← mul_assoc] at h2
        exact h2.trans (by nlinarith [mul_nonneg hu.le (show 0 ≤ B^2-2*B by nlinarith)])
    linarith only [mul_le_mul_of_nonneg_left he
      (mul_nonneg (show 0 ≤ 1-u by linarith) (show 0 ≤ y-u by linarith)),
      mul_le_mul_of_nonneg_left hmid (show 0 ≤ 1-v by linarith)]

private theorem Slot.log_bound {q u y x v L l : ℝ} {H h : ℕ}
    (A : Slot q u y H h x v L l) (hq : 2 ≤ q) (hu : 0 < u) (hu' : u < 1)
    (hy : 1 < y) :
    0 < (1-L)/(1-l) ∧ -eta h x * log y ≤ log ((1-L)/(1-l)) := by
  let z := 1/x
  let B := max 2 √(q^h-1)
  let Y := if x ≤ 1 then y else √y
  let w := min Y B
  have hy' : 0 < y := by linarith
  have hx := lt_of_lt_of_le (one_div_pos.mpr hy') A.xmin
  have hz : v ≤ z := (le_div_iff₀ hx).mpr A.dens_le
  have hz' : z ≤ y := (div_le_iff₀' hx).mpr ((div_le_iff₀ hy').mp A.xmin)
  have he : 1 ≤ z ↔ x ≤ 1 := one_le_div hx
  have hY : 1 ≤ Y := by unfold Y; split <;> first | exact hy.le | exact one_le_sqrt.mpr hy.le
  have hB : 2 ≤ B := le_max_left _ _
  have hw : 1 ≤ w := le_min hY (by linarith)
  have hb : 0 ≤ q^h-1 := sub_nonneg.mpr (one_le_pow₀ (by linarith : 1 ≤ q))
  have hp : y*z ≤ B^2 := by
    rw [show y*z = y/x by unfold z; ring]
    apply A.pair.trans
    apply le_trans (b := q^h-1)
    · unfold qnum
      exact div_le_self hb (by linarith)
    · have ht : √(q^h-1) ≤ B := le_max_right _ _
      nlinarith [sq_sqrt hb, sqrt_nonneg (q^h-1)]
  have hc := loss_cap hy.le hu hu' A.pos A.lt hz hz' hB hp (fun he' => (A.low (he.mp he')).1)
  simp only [he] at hc
  change (1-u)*(y-u)*(z-v) ≤ (1-v)*(w-u)^2 at hc
  have h1 : L*(1-u) ≤ l*(w-u) := by
    have h2 : (L*(1-u))^2*(1-v) ≤ (l*(w-u))^2*(1-v) := by
      have hs : L^2*(1-u)*(1-v) = l^2*(y-u)*(z-v) := A.sq
      linarith only [congrArg (· * (1-u)) hs, mul_le_mul_of_nonneg_left hc (sq_nonneg l)]
    have h3 := le_of_mul_le_mul_right h2 (sub_pos.mpr A.lt)
    exact le_of_sq_le_sq h3 (mul_nonneg A.lnn (by linarith))
  have h4 : (1-(1-L)/(1-l))*(q^h-1) ≤ w-1 := by
    rw [one_sub_div (sub_pos.mpr A.llt).ne']
    rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr A.llt)]
    apply le_of_mul_le_mul_right _ (show 0 < 1-u by linarith)
    linarith only [mul_le_mul_of_nonneg_right h1 hb, mul_le_mul_of_nonneg_right A.rel
      (sub_nonneg.mpr hw)]
  obtain ⟨h5,h6⟩ := relative_log hq A.hmin hY h4
  refine ⟨h5, ?_⟩
  unfold eta
  unfold Y at h6
  split
  next h => rwa [ite_eq_left h] at h6
  next h =>
    rw [ite_eq_right h, log_sqrt hy'.le] at h6
    linarith

private theorem slope_three {h : ℕ} (hh : 3 ≤ h) : slope h ≤ 3/10 := by
  unfold slope
  rw [ite_eq_right (by omega)]
  split
  · exact le_rfl
  · linarith [pow_le_one₀ (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) (n := h-4)]

private theorem eta_le {h H : ℕ} {x : ℝ} (hh : 2 ≤ h) (hc : x ≤ 1 → h = H) :
    eta h x ≤ 3/5 ∧ (3 ≤ H ∨ 1 < x → eta h x ≤ 3/10) := by
  have h1 : slope h ≤ 3/5 := by
    rcases hh.eq_or_lt with hh | hh
    · subst h; norm_num [slope]
    · linarith [slope_three hh]
  unfold eta
  split
  next hle =>
    exact ⟨h1, fun ho => slope_three (by rw [hc hle]; rcases ho with h | h <;> first | assumption | linarith)⟩
  next hlt => constructor <;> intros <;> linarith

private theorem eta_large {m h H : ℕ} {x : ℝ} (hm : 4 ≤ m) (hh : m ≤ h+1)
    (hH : m ≤ H) (hc : x ≤ 1 → h = H) : eta h x ≤ (1/5)*(3/4)^(m-4) := by
  by_cases he : m ≤ h
  · apply le_trans (b := slope h)
    · unfold eta; split <;> linarith [slope_pos h]
    rw [slope, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)
  have hne : ¬ x ≤ 1 := by intro h'; specialize hc h'; omega
  rw [eta, ite_eq_right hne]
  by_cases he3 : h = 3
  · have h4 : m = 4 := by omega
    norm_num [he3, h4, slope]
  rw [slope, ite_eq_right (by omega), ite_eq_right he3, show m-4 = h-4+1 by omega, pow_succ]
  linarith [show 0 < (3/4:ℝ)^(h-4) by positivity]

theorem decay (m : ℕ) (hm : 4 ≤ m) :
    ((m-1 : ℕ) : ℝ)*(3/4)^(m-4) ≤ 3 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
    rw [show m+1-4 = m-4+1 by omega, pow_succ, Nat.add_sub_cancel]
    rw [Nat.cast_sub (by omega), Nat.cast_one] at ih
    linarith only [ih, mul_nonneg (sub_nonneg.mpr hm') (show 0 ≤ (3/4:ℝ)^(m-4) by positivity)]

variable {ι : Type*}

theorem sum_const_le (S : Finset ι) (f : ι → ℝ) (b : ℝ)
    (h : ∀ i ∈ S, f i ≤ b) : ∑ i ∈ S, f i ≤ S.card * b := by
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum h

theorem sum_except_le (S : Finset ι) (f : ι → ℝ) (i : ι) (hi : i ∈ S)
    {a b : ℝ} (h : f i ≤ a) (h' : ∀ j ∈ S, j ≠ i → f j ≤ b) :
    ∑ j ∈ S, f j ≤ a + ((S.card-1 : ℕ) : ℝ) * b := by
  classical
  rw [← add_sum_erase S f hi, ← card_erase_of_mem hi]
  exact add_le_add h (sum_const_le _ f b fun j hj => h' j (mem_erase.mp hj).2 (mem_erase.mp hj).1)

theorem sum_eta (S : Finset ι) (h : ι → ℕ) (x : ι → ℝ) {H : ℕ}
    (hH : 2 ≤ H) (hm : 2*S.card ≤ H+3)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → H < h i + h j)
    (hex : ∃ i ∈ S, 1 < x i) (hs : ∀ i ∈ S, 2 ≤ h i ∧ (x i ≤ 1 → h i = H)) :
    ∑ i ∈ S, eta (h i) (x i) < 1 := by
  let f := fun i => eta (h i) (x i)
  change ∑ i ∈ S, f i < 1
  obtain ⟨e,he,hx⟩ := hex
  have hc (i) (hi : i ∈ S) := eta_le (hs i hi).1 (hs i hi).2
  by_cases hH2 : H = 2
  · have hsmall : ((S.card - 1 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : S.card-1 ≤ 1)
    exact lt_of_le_of_lt
      (sum_except_le S f e he ((hc e he).2 (.inr hx)) (b := 3/5) fun j hj _ => (hc j hj).1)
      (by linarith)
  have hmax (i) (hi : i ∈ S) : f i ≤ 3/10 := (hc i hi).2 (.inl (by omega))
  by_cases hm3 : S.card ≤ 3
  · have hc3 : (S.card : ℝ) ≤ 3 := by exact_mod_cast hm3
    exact lt_of_le_of_lt (sum_const_le S f _ hmax) (by linarith)
  obtain ⟨i,hi,hmin⟩ := exists_min_image S h ⟨e,he⟩
  apply lt_of_le_of_lt (sum_except_le S f i hi (hmax i hi)
    (b := 1/5 * (3/4)^(S.card-4)) ?_)
  · linarith only [decay _ (show 4 ≤ S.card by omega)]
  · intro j hj hji
    have h1 := hmin j hj
    have h2 := hp j hj i hi hji
    exact eta_large (by omega) (by omega) (by omega) (hs j hj).2

theorem finalComparison (S : Finset ι) (h : ι → ℕ) (x v L l : ι → ℝ)
    {q u y : ℝ} {H : ℕ} (hq : 2 ≤ q) (hu : 0 < u) (hu' : u < 1) (hy : 1 < y)
    (hH : 2 ≤ H) (hm : 2*S.card ≤ H+3)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → H < h i + h j)
    (hex : ∃ i ∈ S, 1 < x i)
    (hs : ∀ i ∈ S, Slot q u y H (h i) (x i) (v i) (L i) (l i)) :
    1 < y * ∏ i ∈ S, ((1-L i)/(1-l i)) := by
  have hsum := sum_eta S h x hH hm hp hex (fun i hi => ⟨(hs i hi).hmin, fun hx => ((hs i hi).low hx).2⟩)
  have hlog (i) (hi : i ∈ S) := (hs i hi).log_bound hq hu hu' hy
  have hy0 := zero_lt_one.trans hy
  have hpos := prod_pos (s := S) (f := fun i => (1-L i)/(1-l i)) (fun i hi => (hlog i hi).1)
  apply (log_lt_log_iff zero_lt_one (mul_pos hy0 hpos)).mp
  rw [log_one, log_mul hy0.ne' hpos.ne', log_prod (fun i hi => (hlog i hi).1.ne')]
  have he := sum_le_sum (s := S) (fun i hi => (hlog i hi).2)
  rw [← sum_mul, sum_neg_distrib] at he
  linarith only [he, mul_pos (sub_pos.mpr hsum) (log_pos hy)]

end FT.Numeric
