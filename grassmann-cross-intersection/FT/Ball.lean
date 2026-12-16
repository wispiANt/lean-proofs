module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! The weighted ball estimate in §5, including its equality case. -/

namespace FT
namespace Ball

private def factor (a x : ℝ) : ℝ := 1 - a * (x - 1)

private lemma factor_pos {a x : ℝ} (ha : 0 ≤ a) (hx : a * x^2 ≤ 2) :
    0 < factor a x := by
  unfold factor
  by_contra! h
  have : (1+a)^2 ≤ (a*x)^2 := by
    apply pow_le_pow_left₀ (by linarith) (by linarith)
  nlinarith only [this, mul_le_mul_of_nonneg_left hx ha, sq_nonneg a]

/-- A rational parametrization of a rotation on the ellipse
`a*x² + b*y² = const`. -/
private noncomputable def turn (a b x y t : ℝ) : ℝ :=
  (x * (1 - a*b*t^2) + 2*b*y*t) / (1 + a*b*t^2)

@[simp] private lemma turn_zero (a b x y : ℝ) : turn a b x y 0 = x := by
  simp [turn]

private lemma turn_norm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y t : ℝ) :
    a * (turn a b x y t)^2 + b * (turn b a y x (-t))^2 = a*x^2 + b*y^2 := by
  unfold turn
  rw [mul_comm b a, neg_sq]
  have hd : 0 < 1 + a*b*t^2 := by positivity
  field_simp
  ring

private lemma turn_deriv (a b x y : ℝ) :
    HasDerivAt (turn a b x y) (2*b*y) 0 := by
  have ht := hasDerivAt_id' (0 : ℝ)
  have hq := (ht.pow 2).const_mul (a*b)
  simpa [turn] using! ((((hq.const_sub 1).const_mul x).add (ht.const_mul (2*b*y))).div
    (hq.const_add 1) (by norm_num))

private lemma stationary {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hmin : ∀ u v : ℝ, a*u^2 + b*v^2 = a*x^2 + b*y^2 →
      factor a x * factor b y ≤ factor a u * factor b v) :
    x * factor a x = y * factor b y := by
  let g := fun t : ℝ => factor a (turn a b x y t) * factor b (turn b a y x (-t))
  have hm : IsLocalMin g 0 := by
    apply IsMinOn.isLocalMin (s := Set.univ) _ Filter.univ_mem
    intro t _
    simpa [g] using hmin _ _ (turn_norm ha hb x y t)
  have hd₁ := turn_deriv a b x y
  have hd₂ := (show HasDerivAt (turn b a y x) (2*a*x) (-(0:ℝ)) by
    simpa using turn_deriv b a y x).comp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg
  have hd := (((hd₁.sub_const 1).const_mul a).const_sub 1).mul
    (((hd₂.sub_const 1).const_mul b).const_sub 1)
  have hzero := hm.hasDerivAt_eq_zero hd
  apply mul_left_cancel₀ (show 2*a*b ≠ 0 by positivity)
  unfold factor
  simp only [Function.comp_apply, neg_zero, turn_zero] at hzero
  linarith only [hzero]

variable {α : Type*} {I : Finset α} {c w : α → ℝ}

private def cost (I : Finset α) (c w : α → ℝ) : ℝ := ∑ i ∈ I, c i * (w i)^2

private def obj (I : Finset α) (c w : α → ℝ) : ℝ :=
  ∏ i ∈ I, factor (c i) (w i)

private lemma cost_single (hc : ∀ i ∈ I, 0 ≤ c i ∧ c i < 1)
    (hw : cost I c w ≤ 2) {i : α} (hi : i ∈ I) : c i * (w i)^2 ≤ 2 :=
  le_trans (Finset.single_le_sum (f := fun j => c j * (w j)^2)
    (fun j hj => mul_nonneg (hc j hj).1 (sq_nonneg _)) hi) hw

private lemma stationarity (hc : ∀ i ∈ I, 0 < c i ∧ c i < 1)
    (hK : ∑ i ∈ I, c i ≤ 2) (hw : cost I c w ≤ ∑ i ∈ I, c i)
    (hmin : ∀ v, cost I c v ≤ ∑ i ∈ I, c i → obj I c w ≤ obj I c v)
    {i j : α} (hi : i ∈ I) (hj : j ∈ I) :
    w i * factor (c i) (w i) = w j * factor (c j) (w j) := by
  classical
  by_cases hij : i = j
  · subst i
    rfl
  have hj' : j ∈ I.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
  let J := (I.erase i).erase j
  have hcost (v : α → ℝ) :
      cost I c v = c i * (v i)^2 + c j * (v j)^2 + cost J c v := by
    unfold cost J
    rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj', add_assoc]
  have hobj (v : α → ℝ) : obj I c v =
      factor (c i) (v i) * factor (c j) (v j) * obj J c v := by
    unfold obj J
    rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hj', mul_assoc]
  apply stationary (hc i hi).1 (hc j hj).1
  intro u v huv
  let f := fun k => if k = i then u else if k = j then v else w k
  have hfi : f i = u := by simp [f]
  have hfj : f j = v := by simp [f, Ne.symm hij]
  have hfk (k) (hk : k ∈ J) : f k = w k := by
    simp only [J, Finset.mem_erase] at hk
    simp [f, hk.1, hk.2.1]
  have hfc : cost J c f = cost J c w :=
    Finset.sum_congr rfl (fun k hk => by rw [hfk k hk])
  have hfo : obj J c f = obj J c w :=
    Finset.prod_congr rfl (fun k hk => by rw [hfk k hk])
  have hcosteq : cost I c f = cost I c w := by
    rw [hcost f, hcost w, hfi, hfj, huv, hfc]
  have hpos : 0 < obj J c w := by
    apply Finset.prod_pos
    intro k hk
    have hk' : k ∈ I := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
    apply factor_pos (hc k hk').1.le
    exact cost_single (fun l hl => ⟨(hc l hl).1.le, (hc l hl).2⟩) (hw.trans hK) hk'
  have h := hmin f (hcosteq.le.trans hw)
  rw [hobj w, hobj f, hfi, hfj, hfo] at h
  exact (mul_le_mul_iff_left₀ hpos).mp h

private lemma deficit {a x b y z : ℝ} (ha' : a < 1)
    (hb : b < 1) (hy : 0 < y) (hz : 0 < z) (he : a*z = a*x - 1)
    (heq : x * factor a x = y * factor b y) :
    1 - y^2 ≤ 2*z + 1 - a := by
  by_cases hy' : 1 ≤ y
  · nlinarith
  have h₁ : (1-y)^2 ≤ 1 - y * factor b y := by
    unfold factor
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hb.le) hy.le)
      (sub_nonneg.mpr (le_of_not_ge hy'))]
  have h₂ : 1 - x * factor a x = (1-a)*z + a*z^2 := by
    unfold factor
    linear_combination (1 - x - z) * he
  have h₃ : (1-a)*z + a*z^2 ≤ (z+(1-a)/2)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha'.le) (sq_nonneg z), sq_nonneg (1-a)]
  have h₄ : 1 - y ≤ z + (1-a)/2 := by
    rw [← heq, h₂] at h₁
    nlinarith only [h₁.trans h₃, hz, ha']
  nlinarith only [h₄, sq_nonneg (1-y)]

private lemma gain {a x z : ℝ} (ha : 0 < a) (ha' : a < 1) (he : a*z = a*x - 1) :
    (2-a)*(2*z+1-a) < a*x^2-a := by
  apply lt_of_mul_lt_mul_left _ ha.le
  have e : a * (a*x^2-a) - a*((2-a)*(2*z+1-a)) =
      (a*z-(1-a))^2+a^2*(1-a) := by
    linear_combination -(a*x + a*z + 1) * he
  have h : 0 < a^2*(1-a) := mul_pos (by positivity) (sub_pos.mpr ha')
  linarith only [h, e, sq_nonneg (a*z-(1-a))]

private lemma min_one (hc : ∀ i ∈ I, 0 < c i ∧ c i < 1)
    (hK : ∑ i ∈ I, c i ≤ 2) (hw : cost I c w ≤ ∑ i ∈ I, c i)
    (hmin : ∀ v, cost I c v ≤ ∑ i ∈ I, c i → obj I c w ≤ obj I c v) :
    ∀ i ∈ I, w i = 1 := by
  classical
  have hpos (i) (hi : i ∈ I) : 0 < factor (c i) (w i) :=
    factor_pos (hc i hi).1.le (cost_single
      (fun l hl => ⟨(hc l hl).1.le, (hc l hl).2⟩) (hw.trans hK) hi)
  have hle : ∀ i ∈ I, w i ≤ 1 := by
    intro i hi
    by_contra! hlong
    obtain ⟨a, a'⟩ := hc i hi
    obtain ⟨j, hj, hshort⟩ : ∃ j ∈ I, w j < 1 := by
      by_contra! h
      apply not_lt_of_ge hw
      apply Finset.sum_lt_sum
      · intro j hj
        simpa using mul_le_mul_of_nonneg_left (show 1 ≤ (w j)^2 by nlinarith [h j hj])
          (hc j hj).1.le
      · refine ⟨i, hi, ?_⟩
        simpa using mul_lt_mul_of_pos_left (show 1 < (w i)^2 by nlinarith) a
    have hD : w i * factor (c i) (w i) < 1 := by
      rw [stationarity hc hK hw hmin hi hj]
      have hy : 0 < 1 - c j * w j := by nlinarith [(hc j hj).1, (hc j hj).2]
      unfold factor
      linarith only [mul_pos (sub_pos.mpr hshort) hy]
    have hz' : 1 < c i * w i := by
      by_contra! h
      unfold factor at hD
      linarith only [hD, mul_nonneg (sub_nonneg.mpr hlong.le) (sub_nonneg.mpr h)]
    let z := (c i * w i - 1) / c i
    have hz : 0 < z := div_pos (sub_pos.mpr hz') a
    have he : c i * z = c i * w i - 1 := by unfold z; field_simp
    have hsum : ∑ k ∈ I.erase i, (c k - c k * (w k)^2) ≤
        (2-c i)*(2*z+1-c i) := by
      calc
        _ ≤ ∑ k ∈ I.erase i, c k * (2*z+1-c i) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk' := Finset.mem_of_mem_erase hk
          have heq := stationarity hc hK hw hmin hi hk'
          have hposk : 0 < w k := by
            apply pos_of_mul_pos_left _ (hpos k hk').le
            rw [← heq]
            exact mul_pos (by linarith) (hpos i hi)
          simpa [mul_sub] using mul_le_mul_of_nonneg_left
            (deficit a' (hc k hk').2 hposk hz he heq) (hc k hk').1.le
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          rw [← Finset.add_sum_erase _ _ hi] at hK
          linarith
    unfold cost at hw
    rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase I c hi] at hw
    rw [Finset.sum_sub_distrib] at hsum
    linarith only [hw, hsum, gain a a' he]
  have hobj : obj I c w ≤ 1 := by
    have hu : cost I c (fun _ => 1) ≤ ∑ i ∈ I, c i := by simp [cost]
    simpa [obj, factor] using hmin _ hu
  intro i hi
  by_contra hn
  have hlt : 1 < obj I c w := by
    have hpi (k) (hk : k ∈ I) : 1 ≤ factor (c k) (w k) := by
      unfold factor
      nlinarith [(hc k hk).1, hle k hk]
    unfold obj
    rw [← Finset.mul_prod_erase _ _ hi]
    have h₁ : 1 < factor (c i) (w i) := by
      unfold factor
      nlinarith [(hc i hi).1, lt_of_le_of_ne (hle i hi) hn]
    exact one_lt_mul_of_lt_of_le h₁
      (Finset.one_le_prod₀ fun k hk => hpi k (Finset.mem_of_mem_erase hk))
  exact hlt.not_ge hobj

private lemma exists_min (hc : ∀ i ∈ I, 0 < c i ∧ c i < 1) (hK : ∑ i ∈ I, c i ≤ 2) :
    ∃ u, cost I c u ≤ ∑ i ∈ I, c i ∧
      ∀ v, cost I c v ≤ ∑ i ∈ I, c i → obj I c u ≤ obj I c v := by
  classical
  let r (i : α) := 2 / |c i| + 1
  let B := Set.univ.pi fun i => Set.Icc (-r i) (r i)
  let C := {w : α → ℝ | cost I c w ≤ ∑ i ∈ I, c i}
  have hB : IsCompact B := isCompact_univ_pi (fun i => isCompact_Icc)
  have hC : IsClosed C := isClosed_le
    (show Continuous (cost I c) by unfold cost; fun_prop) continuous_const
  have hn : (B ∩ C).Nonempty := by
    refine ⟨fun _ => 0, fun i _ => ?_, ?_⟩
    · have hr : 0 < r i := by unfold r; positivity
      exact ⟨neg_nonpos.mpr hr.le, hr.le⟩
    · change cost I c (fun _ => 0) ≤ _
      simpa [cost] using Finset.sum_nonneg (s := I) (f := c) (fun i hi => (hc i hi).1.le)
  obtain ⟨u, hu, hmin⟩ := (hB.inter_right hC).exists_isMinOn hn
    (show Continuous (obj I c) by unfold obj factor; fun_prop).continuousOn
  refine ⟨u, hu.2, ?_⟩
  intro v hv
  let f := fun i => if i ∈ I then v i else 0
  have he (i) (hi : i ∈ I) : f i = v i := ite_eq_left hi
  have hfo : obj I c f = obj I c v :=
    Finset.prod_congr rfl (fun i hi => by rw [he i hi])
  have hfc : cost I c f = cost I c v :=
    Finset.sum_congr rfl (fun i hi => by rw [he i hi])
  rw [← hfo]
  apply hmin
  refine ⟨?_, hfc.le.trans hv⟩
  intro i _
  by_cases hi : i ∈ I
  · have ha := (hc i hi).1
    have hcost := cost_single (fun j hj => ⟨(hc j hj).1.le, (hc j hj).2⟩)
      (hv.trans hK) hi
    have hsq := (le_div_iff₀' ha).mpr hcost
    rw [he i hi]
    simp only [r, abs_of_pos ha, Set.mem_Icc]
    constructor <;> nlinarith [sq_nonneg (v i - 1/2), sq_nonneg (v i + 1/2)]
  · have hr : 0 < r i := by unfold r; positivity
    rw [show f i = 0 by simp [f, hi]]
    exact ⟨neg_nonpos.mpr hr.le, hr.le⟩

private lemma positive_ball (hc : ∀ i ∈ I, 0 < c i ∧ c i < 1) (hK : ∑ i ∈ I, c i ≤ 2) :
    ∀ w, cost I c w ≤ ∑ i ∈ I, c i → 1 ≤ obj I c w := by
  obtain ⟨u, hu, hmin⟩ := exists_min hc hK
  have h := min_one hc hK hu hmin
  have hone : obj I c u = 1 :=
    Finset.prod_eq_one (fun i hi => by simp [factor, h i hi])
  exact fun w hw => hone.ge.trans (hmin w hw)

end Ball

open Ball in
/-- The weighted ball inequality. Zero weights can be retained as unit factors. -/
theorem weighted_ball {α : Type*} (I : Finset α) (c w : α → ℝ)
    (hc : ∀ i ∈ I, 0 ≤ c i ∧ c i < 1)
    (hK : ∑ i ∈ I, c i ≤ 2) (hw : ∑ i ∈ I, c i * (w i)^2 ≤ ∑ i ∈ I, c i) :
    (∀ i ∈ I, 0 < 1 - c i * (w i - 1)) ∧
    1 ≤ ∏ i ∈ I, (1 - c i * (w i - 1)) ∧
    ((∏ i ∈ I, (1 - c i * (w i - 1))) ≤ 1 → ∀ i ∈ I, 0 < c i → w i = 1) := by
  classical
  let J := I.filter fun i => 0 < c i
  have hsub : J ⊆ I := Finset.filter_subset _ _
  have hz (i) (hi : i ∈ I) (hj : i ∉ J) : c i = 0 :=
    (hc i hi).1.eq_or_lt.resolve_right (fun h => hj (Finset.mem_filter.mpr ⟨hi, h⟩)) |>.symm
  have hj : ∀ i ∈ J, 0 < c i ∧ c i < 1 :=
    fun i hi => ⟨(Finset.mem_filter.mp hi).2, (hc i (hsub hi)).2⟩
  have hsum : ∑ i ∈ J, c i = ∑ i ∈ I, c i := Finset.sum_subset hsub hz
  have hcost : cost J c w = ∑ i ∈ I, c i * (w i)^2 :=
    Finset.sum_subset hsub (fun i hi hn => by simp [hz i hi hn])
  have hobj : obj J c w = ∏ i ∈ I, (1 - c i * (w i - 1)) :=
    Finset.prod_subset hsub (fun i hi hn => by simp [factor, hz i hi hn])
  have hK' := hsum.le.trans hK
  have hw' := (hcost.le.trans hw).trans hsum.ge
  rw [← hobj]
  refine ⟨fun i hi => factor_pos (hc i hi).1 (cost_single hc (hw.trans hK) hi),
    positive_ball hj hK' w hw', ?_⟩
  intro h i hi hci
  exact min_one hj hK' hw' (fun v hv => h.trans (positive_ball hj hK' v hv)) i
    (Finset.mem_filter.mpr ⟨hi, hci⟩)

end FT
