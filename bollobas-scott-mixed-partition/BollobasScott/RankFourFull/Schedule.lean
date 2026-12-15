module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Finite pair and triple estimates for the score-dependent rates and biases.
Use d = c/v as the raw score, x = d/(8/5) as the scaled score.
The parameter changes must be used together in the finite law.
No construction of a stationary fixed point is assumed globally or proved here. -/

namespace BollobasScott.RankFour.FiniteSchedule
noncomputable section

def excess (x : ℝ) := max 0 (x - 1)
def h (x : ℝ) := 1 + 2 * excess x
def inc (x : ℝ) := min (excess x) 1
def bias (d : ℝ) := 1 + inc (d / (8/5))
def rate (d : ℝ) := 1 / h (d / (8/5))

lemma bounds (d : ℝ) : 0 < rate d ∧ rate d ≤ 1 ∧ 1 ≤ bias d ∧ bias d ≤ 2 := by
  have n : 0 ≤ excess (d / (8/5)) := le_max_left _ _
  have a : 1 ≤ h (d / (8/5)) := by unfold h; linarith
  have b : 0 ≤ inc (d / (8/5)) := le_min n (by norm_num)
  have c : inc (d / (8/5)) ≤ 1 := min_le_right _ _
  unfold rate bias
  exact ⟨one_div_pos.mpr (by linarith),one_div_le_one_div_of_le (by norm_num) a |>.trans
    (by norm_num),by linarith,by linarith⟩

lemma unit {d : ℝ} (hd : d ≤ 8/5) : rate d = 1 ∧ bias d = 1 := by
  have a : excess (d / (8/5)) = 0 := max_eq_left (by linarith)
  norm_num [rate,h,bias,inc,a]

lemma bias_mono : Monotone bias := by
  intro a b ab
  unfold bias inc excess
  exact add_le_add le_rfl (min_le_min (max_le_max le_rfl (by linarith)) le_rfl)

/-- Normalized pair moment. Multiply both rates by their common denominator. -/
def pair (x y : ℝ) :=
  -(h x * (1 + inc y) * x + h y * (1 + inc x) * y) / (h x + h y)

private lemma pos (x y : ℝ) : 0 < h x + h y := by
  have a : 0 ≤ excess x := le_max_left _ _
  have b : 0 ≤ excess y := le_max_left _ _
  unfold h
  linarith

/-- The loss against the mean of the scores pays half the bias increment
at the larger score. Both bounds hold for arbitrary real scores. -/
theorem pair_estimate {x y : ℝ} (ord : y ≤ x) :
    pair x y + (x+y)/2 ≤ -inc x/2 ∧ pair x y + x + y ≤ 2 := by
  have p := pos x y
  unfold pair
  rw [← le_sub_iff_add_le,← le_sub_iff_add_le,← le_sub_iff_add_le,
      div_le_iff₀ p,div_le_iff₀ p]
  by_cases lo : x ≤ 1
  · have a : excess x = 0 := max_eq_left (by linarith)
    have b : excess y = 0 := max_eq_left (by linarith)
    norm_num [h,inc,a,b]
    all_goals linarith
  have a : excess x = x - 1 := max_eq_right (by linarith)
  have b : 0 ≤ inc x := le_min (le_max_left _ _) (by norm_num)
  have ub : inc x ≤ x - 1 := (min_le_left _ _).trans_eq a
  by_cases low : y ≤ 1
  · have c : excess y = 0 := max_eq_left (by linarith)
    have m : inc y = 0 := by norm_num [inc,c]
    unfold h
    rw [a,c,m]
    constructor
    · linarith only [mul_nonneg (sub_nonneg.mpr ub) (sub_nonneg.mpr ord)]
    · linarith only [lo,low,b,mul_nonneg (show 0 ≤ 1+2*(x-1)-inc x by linarith)
        (sub_nonneg.mpr low)]
  have c : excess y = y - 1 := max_eq_right (by linarith)
  have d : y-1 ≤ (1+2*(x-1))*inc y := by
    unfold inc
    rw [c]
    rcases le_total (y-1) 1 with l|l
    · rw [min_eq_left l]
      nlinarith
    rw [min_eq_right l]
    linarith
  unfold h
  rw [a,c]
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr ub) (sub_nonneg.mpr ord),
      mul_le_mul_of_nonneg_right d (show 0 ≤ x by linarith),
      mul_nonneg (show 0 ≤ y-1 by linarith) (show 0 ≤ y by linarith),
      mul_nonneg (show 0 ≤ y-1 by linarith)
        (mul_nonneg b (show 0 ≤ 2*y-1 by linarith))]
  by_cases high : 2 ≤ y
  · have m : inc y = 1 := by unfold inc; rw [c,min_eq_right (by linarith)]
    have n : inc x = 1 := by unfold inc; rw [a,min_eq_right (by linarith)]
    rw [m,n]
    linarith only [sq_nonneg (x-y),high,ord]
  have m : inc y = y-1 := by unfold inc; rw [c,min_eq_left (by linarith)]
  rw [m]
  linarith only [lo,low,mul_nonneg (show 0 ≤ 2-y by linarith) (show 0 ≤ x-1 by linarith),
    mul_nonneg (show 0 ≤ 1+2*(y-1) by linarith) (mul_nonneg b (show 0 ≤ y by linarith)),
    mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ y-1 by linarith)]

theorem continuous_schedule : Continuous rate ∧ Continuous bias := by
  have p : Continuous (fun d : ℝ => excess (d/(8/5))) :=
    continuous_const.max ((continuous_id.div_const _).sub continuous_const)
  have a : Continuous (fun d : ℝ => h (d/(8/5))) :=
    continuous_const.add (continuous_const.mul p)
  refine ⟨continuous_const.div a (fun d => ?_), continuous_const.add (p.min continuous_const)⟩
  have b : 0 ≤ excess (d/(8/5)) := le_max_left _ _
  unfold h
  linarith

/-- Raw scores i,j are c_i/v and c_j/v. q is the unscaled pair moment.
This equality is the only law input to the finite pair and triple bounds. -/
def PairEq (v i j q : ℝ) : Prop :=
  (rate i + rate j) * q = -(rate j * bias j * (i*v) + rate i * bias i * (j*v))

theorem score_floor {d : ℝ} (a : -bias d ≤ d) : -1 ≤ d := by
  by_cases h : d ≤ 8/5
  · rw [(unit h).2] at a
    exact a
  linarith

lemma PairEq.value {i j q v : ℝ} (e : PairEq v i j q) :
    q = (8/5*v) * pair (i/(8/5)) (j/(8/5)) := by
  have l (x : ℝ) : 0 < h x := by
    have : 0 ≤ excess x := le_max_left _ _
    unfold h
    linarith
  have li := l (i/(8/5))
  have lj := l (j/(8/5))
  have ll := pos (i/(8/5)) (j/(8/5))
  unfold PairEq rate bias at e
  unfold pair
  rw [← mul_div_assoc,eq_div_iff ll.ne']
  have aux (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
      (he : (1/a+1/b)*q = -(1/b*(1+d)*(i*v)+1/a*(1+c)*(j*v))) :
      q*(a+b) = 8/5*v * -(a*(1+d)*(i/(8/5)) + b*(1+c)*(j/(8/5))) := by
    field_simp at he
    linarith only [he]
  exact aux _ _ _ _ li lj e

theorem PairEq.pay {i j q v : ℝ} (e : PairEq v i j q) (hv : 0 ≤ v) (o : j ≤ i) :
    q + (i+j)*v/2 ≤ -(4/5)*(bias i - 1)*v ∧ q + (i+j)*v ≤ 16/5*v := by
  rw [e.value]
  obtain ⟨a,b⟩ := pair_estimate (x := i/(8/5)) (y := j/(8/5)) (by linarith)
  unfold bias
  constructor
  · linarith only [mul_le_mul_of_nonneg_right a hv]
  · linarith only [mul_le_mul_of_nonneg_right b hv]

/-- The pair upper bound for the mixed moment lemma follows immediately
once the single-spin resolvent gives the two score floors. -/
theorem PairEq.upper {i j q v : ℝ} (e : PairEq v i j q) (hv : 0 ≤ v)
    (o : j ≤ i) (fj : -1 ≤ j) : q ≤ v := by
  have hb := (bounds i).2.2.1
  linarith only [(e.pay hv o).1,mul_le_mul_of_nonneg_right hb hv,
    mul_le_mul_of_nonneg_right fj hv,mul_le_mul_of_nonneg_right o hv]

/-- A triple bound for a single finite self-consistent law. The same
coefficient 8/5 appears in the mixed singleton/cubic estimate. -/
theorem triple {i j k qij qik qjk v : ℝ} (hv : 0 ≤ v) (ij : j ≤ i) (jk : k ≤ j)
    (a : PairEq v i j qij) (b : PairEq v i k qik) (c : PairEq v j k qjk) :
    qij + qik + qjk + (i+j+k)*v + 8/5*bias i*v ≤ 8/5*v := by
  linarith only [(a.pay hv ij).1,(b.pay hv (jk.trans ij)).1,(c.pay hv jk).1,
    mul_le_mul_of_nonneg_right (bounds j).2.2.1 hv]

/-- A stationarity identity written in raw moments, before division by v. -/
def Moments (v c d q : ℝ) : Prop :=
  (rate (c/v) + rate (d/v))*q =
    -(rate (c/v)*bias (c/v)*d + rate (d/v)*bias (d/v)*c)

variable {v c d e q r s : ℝ}

lemma Moments.toPair (h : Moments v c d q) (hv : 0 < v) :
    PairEq v (c/v) (d/v) q := by
  unfold PairEq
  rw [div_mul_cancel₀ _ hv.ne', div_mul_cancel₀ _ hv.ne']
  unfold Moments at h
  linarith only [h]

lemma raw_floor (hv : 0 < v) (hc : -bias (c/v)*v ≤ c) : -v ≤ c := by
  have h := score_floor ((le_div_iff₀ hv).mpr hc)
  linarith only [(le_div_iff₀ hv).mp h]

lemma Moments.double (h : Moments v c d q) (hv : 0 < v)
    (o : d ≤ c) (hd : -v ≤ d) (hb : 16/5*v ≤ e) :
    q ≤ v ∧ q + c + d ≤ e := by
  have p := h.toPair hv
  have ord := div_le_div_of_nonneg_right o hv.le
  refine ⟨p.upper hv.le ord ((le_div_iff₀ hv).mpr (by linarith)), ?_⟩
  have h' := (p.pay hv.le ord).2
  rw [add_mul, div_mul_cancel₀ _ hv.ne', div_mul_cancel₀ _ hv.ne'] at h'
  linarith

lemma Moments.cubic (h : Moments v c d q) (j : Moments v c e r)
    (k : Moments v d e s) (hv : 0 < v) (o : d ≤ c) (p : e ≤ d) :
    q+r+s + (c+d+e) + 8/5 * max (bias (c/v)) (max (bias (d/v)) (bias (e/v))) * v ≤
      8/5 * v := by
  have a := div_le_div_of_nonneg_right o hv.le
  have b := div_le_div_of_nonneg_right p hv.le
  have z := triple hv.le a b (h.toPair hv) (j.toPair hv) (k.toPair hv)
  rw [max_eq_left (bias_mono b), max_eq_left (bias_mono a)]
  rw [add_mul, add_mul, div_mul_cancel₀ _ hv.ne', div_mul_cancel₀ _ hv.ne',
    div_mul_cancel₀ _ hv.ne'] at z
  exact z

lemma Moments.energy (h : Moments v c d q) (hv : 0 < v)
    (hc : c < 0) (hd : d < 0) :
    rate (c/v) = 1 ∧ bias (c/v) = 1 ∧ rate (d/v) = 1 ∧ bias (d/v) = 1 ∧
    q = -(c+d)/2 := by
  obtain ⟨a,b⟩ := unit (d := c/v) ((div_le_iff₀ hv).mpr (by linarith))
  obtain ⟨i,j⟩ := unit (d := d/v) ((div_le_iff₀ hv).mpr (by linarith))
  unfold Moments at h
  rw [a,b,i,j] at h
  exact ⟨a,b,i,j,by linarith⟩

end
end BollobasScott.RankFour.FiniteSchedule
