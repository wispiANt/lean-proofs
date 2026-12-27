module

public import Pivot
public import Weighted

@[expose] public section

open Finset Function
noncomputable section
namespace TwoColours
variable {V : Type} [DecidableEq V]

def term (r : ℕ) (w : Finset V → ℝ) (x : V → ℝ) (p : ℝ) (S : Finset V) :=
  2^r * (w S * ((∏ i ∈ S, x i) * p^(r-S.card)))

def base (r : ℕ) (w : Finset V → ℝ) (x : V → ℝ) (p : ℝ) (i : V) (S : Finset V) :=
  if i ∈ S then 0 else term r w x p S

def inc (r : ℕ) (w : Finset V → ℝ) (x : V → ℝ) (p : ℝ) (i : V) (S : Finset V) :=
  if i ∈ S then 2^r * (w S * ((∏ k ∈ S.erase i, x k) * p^(r-S.card))) else 0

def cov (r : ℕ) (T : Family V) (w z : Finset V → ℝ) (x : V → ℝ) (p : ℝ) :=
  ∑ S ∈ T, ∑ U ∈ T, if Disjoint S U then 0 else
    term r w x p S * term r z (blue x) (1-p) U

variable {r : ℕ} {T : Family V} {w z : Finset V → ℝ} {x : V → ℝ} {p : ℝ}

omit [DecidableEq V] in
lemma term_nn (hw : ∀ S ∈ T, 0 ≤ w S) (hx : valid x) (hp : 0 ≤ p) :
    ∀ S ∈ T, 0 ≤ term r w x p S := by
  intro S h
  exact mul_nonneg (by positivity) (mul_nonneg (hw S h)
    (mul_nonneg (prod_nonneg fun k _ => (hx k).1) (by positivity)))

lemma inc_nn (i : V) (hw : ∀ S ∈ T, 0 ≤ w S) (hx : valid x) (hp : 0 ≤ p) :
    ∀ S ∈ T, 0 ≤ inc r w x p i S := by
  intro S h
  unfold inc
  split
  · exact mul_nonneg (by positivity) (mul_nonneg (hw S h)
      (mul_nonneg (prod_nonneg fun k _ => (hx k).1) (by positivity)))
  · exact le_rfl

lemma base_nn (i : V) (hw : ∀ S ∈ T, 0 ≤ w S) (hx : valid x) (hp : 0 ≤ p) :
    ∀ S ∈ T, 0 ≤ base r w x p i S := by
  intro S h
  unfold base
  split
  · exact le_rfl
  · exact term_nn hw hx hp S h

lemma term_split (i : V) (S : Finset V) :
    term r w x p S = base r w x p i S + x i * inc r w x p i S := by
  by_cases hi : i ∈ S
  · simp only [term, base, inc, hi, ↓reduceIte, zero_add]
    rw [← mul_prod_erase S x hi]
    ring
  · simp [base,inc,hi]

lemma load_split (i : V) :
    2^r * traceLoad r T w x p =
      ∑ S ∈ T, base r w x p i S + x i * ∑ S ∈ T, inc r w x p i S := by
  rw [traceLoad, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun S _ => term_split i S

lemma cov_ge (i : V) (hw : ∀ S ∈ T, 0 ≤ w S) (hz : ∀ S ∈ T, 0 ≤ z S)
    (hx : valid x) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    x i * (1-x i) * (∑ S ∈ T, inc r w x p i S) *
      (∑ U ∈ T, inc r z (blue x) (1-p) i U) ≤ cov r T w z x p := by
  have hq := sub_nonneg.mpr hp.2
  rw [mul_sum (a := x i * (1-x i)), sum_mul]
  refine sum_le_sum fun S hS => ?_
  rw [mul_sum]
  refine sum_le_sum fun U hU => ?_
  have nn : 0 ≤ if Disjoint S U then 0 else
      term r w x p S * term r z (blue x) (1-p) U := by
    split
    · exact le_rfl
    · exact mul_nonneg (term_nn hw hx hp.1 S hS) (term_nn hz (flip_valid hx) hq U hU)
  by_cases hs : i ∈ S
  · by_cases hu : i ∈ U
    · have hd : ¬ Disjoint S U := not_disjoint_iff.mpr ⟨i,hs,hu⟩
      rw [ite_eq_right hd, term_split i S, term_split i U]
      simp only [base,hs,hu,↓reduceIte,zero_add,blue]
      exact le_of_eq (by ring)
    · rw [show inc r z (blue x) (1-p) i U = 0 by simp [inc,hu], mul_zero]
      exact nn
  · rw [show inc r w x p i S = 0 by simp [inc,hs], mul_zero, zero_mul]
    exact nn

lemma load_scale (i : V) (ht : ∀ S ∈ T, S.card < r) (t d : ℝ) :
    2^r * traceLoad r T w (update x i t) (p*d) =
      poly T (base r w x p i) (fun S => r-S.card-1) d +
      t * poly T (inc r w x p i) (fun S => r-S.card-1) d := by
  unfold traceLoad poly
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  rw [show r-S.card-1+1 = r-S.card by have := ht S hS; omega, mul_pow]
  by_cases hi : i ∈ S
  · rw [← mul_prod_erase S _ hi, update_self]
    rw [prod_congr (s₁ := S.erase i) (f := update x i t) rfl
      (fun k hk => update_of_ne (mem_erase.mp hk).1 _ _)]
    simp only [base,inc,hi,↓reduceIte]
    ring
  · rw [prod_congr (s₁ := S) (f := update x i t) rfl
      (fun k hk => update_of_ne (show k ≠ i by rintro rfl; contradiction) _ _)]
    simp only [base,inc,hi,↓reduceIte,term]
    ring

lemma blue_update (x : V → ℝ) (i : V) (t : ℝ) :
    blue (update x i t) = update (blue x) i (1-t) := by
  funext k
  by_cases h : k = i <;> simp [blue,h]

/-- Fix a specified fractional hub, changing the common probability.
When this is the last fractional hub the resulting colouring is integral. -/
theorem one_hub (i : V) {n : ℕ} (hn : 0 < n) (hr : r ≤ n+1)
    (ht : ∀ S ∈ T, S.card < r) (hw : ∀ S ∈ T, 0 ≤ w S) (hz : ∀ S ∈ T, 0 ≤ z S)
    (hx : valid x) (hi : x i ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) 1)
    {f g K : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hF : 2^r * traceLoad r T w x p = 1-f)
    (hG : 2^r * traceLoad r T z (blue x) (1-p) = 1-g)
    (hk : 0 ≤ K) (hK : Ceiling n (p/(1-p)) f K) (hc : K * cov r T w z x p ≤ g) :
    ∃ (t q : ℝ), (t = 0 ∨ t = 1) ∧ q ∈ Set.Icc (0:ℝ) 1 ∧
      2^r * traceLoad r T w (update x i t) q ≤ 1 ∧
      2^r * traceLoad r T z (blue (update x i t)) (1-q) ≤ 1 := by
  have hp0 := hp.1
  have hq := sub_pos.mpr hp.2
  let ρ := p/(1-p)
  have hρ : 0 < ρ := div_pos hp0 hq
  have hρ' : (1-p)*ρ = p := by unfold ρ; field_simp
  have hcalc (s : ℝ) : 1-p*(1-s) = (1-p)*(1+ρ*s) := by
    linarith only [congrArg (· * s) hρ']
  have hcalc' (t : ℝ) : 1-p*(1+t) = (1-p)*(1-ρ*t) := by
    linarith only [congrArg (· * t) hρ']
  rw [load_split i] at hF hG
  have hinc := inc_nn (r := r) i hw hx hp0.le
  have hinc' := inc_nn (r := r) i hz (flip_valid hx) hq.le
  have pay := (mul_le_mul_of_nonneg_left (cov_ge (r := r) i hw hz hx
    (show p ∈ Set.Icc (0:ℝ) 1 from ⟨hp0.le,hp.2.le⟩)) hk).trans hc
  let j := fun S : Finset V => r-S.card-1
  have hj (S : Finset V) (_ : S ∈ T) : j S ≤ n := by unfold j; omega
  rcases pivot T _ _ j hn hj (base_nn i hw hx hp0.le) (base_nn i hz (flip_valid hx) hq.le)
    hρ hi.1 hi.2 (sum_nonneg hinc) (sum_nonneg hinc') hf hg hF hG hK pay with
    ⟨s,hs,ha,hb⟩ | ⟨t,ht',ha,hb⟩
  · refine ⟨1,p*(1-s),Or.inr rfl,⟨mul_nonneg hp0.le (sub_nonneg.mpr hs.2),
      (mul_le_of_le_one_right hp0.le (sub_le_self _ hs.1)).trans hp.2.le⟩,?_,?_⟩
    · rw [load_scale i ht, one_mul]
      exact (add_le_add le_rfl (poly_shrink T _ j hinc
        ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩)).trans ha
    · rw [blue_update, hcalc, load_scale i ht, sub_self, zero_mul, add_zero]
      exact hb
  · have hu : 1-ρ*t ∈ Set.Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr ((le_div_iff₀' hρ).mp ht'.2), sub_le_self _ (mul_nonneg hρ.le ht'.1)⟩
    refine ⟨0,p*(1+t),Or.inl rfl,⟨mul_nonneg hp0.le (add_nonneg zero_le_one ht'.1),
      sub_nonneg.mp ((hcalc' t).symm ▸ mul_nonneg hq.le hu.1)⟩,?_,?_⟩
    · rw [load_scale i ht, zero_mul, add_zero]
      exact ha
    · rw [blue_update, hcalc', load_scale i ht, sub_zero, one_mul]
      exact (add_le_add le_rfl (poly_shrink T _ j hinc' hu)).trans hb

end TwoColours
