module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic

@[expose] public section

/-! Scalar estimates (1) and (2) for arbitrary row omission
probabilities `q i` with `5/2 ≤ ∑ q i`. No common-bias hypothesis. -/

open Finset Real
namespace Unequal

/-! ### The concentration inequality (2) -/

theorem quad_exp {z : ℝ} (hz : 0 ≤ z) : 0 ≤ (z-2)*exp z + z + 2 := by
  have h1 : ∀ x ∈ Set.Ici (0:ℝ), 0 ≤ (x-1)*exp x + 1 := by
    intro x _
    have := add_one_le_exp (-x)
    have e : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos x]
  have d (x : ℝ) : HasDerivAt (fun z => (z-2)*exp z + z + 2) ((x-1)*exp x + 1) x := by
    exact ((((hasDerivAt_id x).sub_const 2).mul (Real.hasDerivAt_exp x)).add
      (hasDerivAt_id x)).add_const 2 |>.congr_deriv (by simp only [id]; ring)
  have m : MonotoneOn (fun z : ℝ => (z-2)*exp z + z + 2) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (d x).continuousAt.continuousWithinAt
    · exact fun x _ => (d x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(d x).deriv]
      exact h1 x (interior_subset hx)
  have := m (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz) hz
  simp at this
  linarith

noncomputable def lo (z : ℝ) := z - 1 + exp (-z)
noncomputable def hi (z : ℝ) := exp z - 1 - z

theorem lo_deriv (x : ℝ) : HasDerivAt lo (1 - exp (-x)) x := by
  exact (((hasDerivAt_id x).sub_const 1).add ((hasDerivAt_neg x).exp)).congr_deriv (by ring)

theorem hi_deriv (x : ℝ) : HasDerivAt hi (exp x - 1) x := by
  exact ((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)

theorem lo_strict : StrictMonoOn lo (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · exact fun x _ => (lo_deriv x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [(lo_deriv x).deriv, sub_pos, exp_lt_one_iff]
    linarith

theorem lo_zero : lo 0 = 0 := by simp [lo]
theorem lo_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ lo z := by
  rw [← lo_zero]; exact lo_strict.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz) hz

/-- `hi / lo` is increasing. -/
theorem hi_lo {z w : ℝ} (hz : 0 ≤ z) (h : z ≤ w) : hi z * lo w ≤ hi w * lo z := by
  rcases hz.eq_or_lt with rfl | hz
  · simp [lo_zero, hi]
  have hw := hz.trans_le h
  have pos {x : ℝ} (hx : 0 < x) : 0 < lo x := by
    rw [← lo_zero]; exact lo_strict (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  have m : MonotoneOn (fun x => hi x / lo x) (Set.Ioi 0) := by
    have d (x : ℝ) (hx : 0 < x) := (hi_deriv x).div (lo_deriv x) (pos hx).ne'
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun x hx => (d x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun x hx => (d x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro x hx
      have hx' : 0 < x := hx
      have e := (d x hx').deriv
      change 0 ≤ deriv (hi / lo) x
      rw [e]
      apply div_nonneg _ (sq_nonneg _)
      have ee : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
      have k : (exp x - 1) * lo x - hi x * (1 - exp (-x)) =
          (1 - exp (-x)) * ((x-2)*exp x + x + 2) := by
        unfold lo hi
        linear_combination x * ee
      rw [k]
      exact mul_nonneg (by rw [sub_nonneg, exp_le_one_iff]; linarith) (quad_exp hx'.le)
  have := m hz hw h
  dsimp only at this
  rwa [div_le_div_iff₀ (pos hz) (pos hw)] at this


/-- Row weights `z j` with bounded total loss `∑ lo (z j)` behave as one atom `w` plus a
diffuse remainder: the convex total `∑ hi (z j)` is at most `hi w`. -/
theorem atom {ι : Type*} (J : Finset ι) (z : ι → ℝ) (hz : ∀ j ∈ J, 0 ≤ z j) {b : ℝ}
    (hb : 0 ≤ b) (h : ∑ j ∈ J, lo (z j) ≤ lo b) :
    ∃ w, 0 ≤ w ∧ w ≤ b ∧ lo w = ∑ j ∈ J, lo (z j) ∧ ∑ j ∈ J, hi (z j) ≤ hi w := by
  have s0 : 0 ≤ ∑ j ∈ J, lo (z j) := sum_nonneg fun j hj => lo_nonneg (hz j hj)
  have c : ContinuousOn lo (Set.Icc 0 b) := fun x _ =>
    (lo_deriv x).continuousAt.continuousWithinAt
  obtain ⟨w, ⟨hw, hwb⟩, e⟩ := intermediate_value_Icc hb c ⟨by rwa [lo_zero], h⟩
  refine ⟨w, hw, hwb, e, ?_⟩
  have le (j) (hj : j ∈ J) : z j ≤ w := by
    by_contra! lt
    have h1 := lo_strict (Set.mem_Ici.mpr hw) (Set.mem_Ici.mpr (hz j hj)) lt
    have h2 := single_le_sum (f := fun j => lo (z j)) (fun j hj => lo_nonneg (hz j hj)) hj
    linarith
  rcases hw.eq_or_lt with rfl | hw
  · apply le_of_eq
    rw [sum_eq_zero fun j hj => by
      rw [le_antisymm (le j hj) (hz j hj)]; simp [hi]]
    simp [hi]
  have lp : 0 < lo w := by
    rw [← lo_zero]; exact lo_strict (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw.le) hw
  apply le_of_mul_le_mul_right _ lp
  rw [sum_mul]
  exact (sum_le_sum fun j hj => hi_lo (hz j hj) (le j hj)).trans_eq (by rw [← mul_sum, ← e])

/-- Inequality (2). `P` is the product over the retained rows, `f` the size of the atom. -/
theorem concentration {ι : Type*} (J : Finset ι) (q : ι → ℝ) {y m : ℝ}
    (hy : 0 < y) (hy' : y < 1) (h0 : ∀ j ∈ J, 0 < q j) (h1 : ∀ j ∈ J, q j < 1)
    (hm : 1 ≤ m) (hs : m ≤ ∑ j ∈ J, q j) (hP : 1-y ≤ ∏ j ∈ J, (1-y*q j)) :
    ∃ f, 0 ≤ f ∧ f ≤ 1 ∧ ∏ j ∈ J, (1-y*q j) = (1-y*f)*exp (-(y*(m-f))) ∧
      (∏ j ∈ J, (1-y*q j)) * ∑ j ∈ J, q j/(1-y*q j) ≤
        exp (-(y*(m-f)))*(f+(m-f)*(1-y*f)) := by
  have up (j) (hj : j ∈ J) : 0 < 1-y*q j := by nlinarith [h0 j hj, h1 j hj]
  let z := fun j => -log (1-y*q j)
  have ez (j) (hj : j ∈ J) : exp (-z j) = 1-y*q j := by simp [z, exp_log (up j hj)]
  have ez' (j) (hj : j ∈ J) : exp (z j) = (1-y*q j)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← ez j hj, ← exp_add, add_neg_cancel, exp_zero]
  have zn (j) (hj : j ∈ J) : 0 ≤ z j := by
    unfold z
    rw [neg_nonneg]
    exact log_nonpos (up j hj).le (by nlinarith [h0 j hj])
  let P := ∏ j ∈ J, (1-y*q j)
  let L := ∑ j ∈ J, z j
  have eP : exp (-L) = P := by
    unfold L P
    rw [← sum_neg_distrib, exp_sum]
    exact prod_congr rfl ez
  have Pp : 0 < P := prod_pos up
  have sl : ∑ j ∈ J, lo (z j) = L - y*∑ j ∈ J, q j := by
    unfold L
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j hj => by unfold lo; rw [ez j hj]; ring
  let b := -log (1-y)
  have by1 : exp (-b) = 1-y := by simp [b, exp_log (by linarith : 0 < 1-y)]
  have bn : 0 ≤ b := by unfold b; rw [neg_nonneg]; exact log_nonpos (by linarith) (by linarith)
  have Lb : L ≤ b := by
    rw [← neg_le_neg_iff, ← exp_le_exp, by1, eP]
    exact hP
  -- enlarge the diffuse part: solve at the value `L - y*m`
  have s0 : 0 ≤ L - y*m := by
    have : 0 ≤ ∑ j ∈ J, lo (z j) := sum_nonneg fun j hj => lo_nonneg (zn j hj)
    nlinarith
  have hb : L - y*m ≤ lo b := by unfold lo; rw [by1]; nlinarith
  have c : ContinuousOn lo (Set.Icc 0 b) := fun x _ =>
    (lo_deriv x).continuousAt.continuousWithinAt
  obtain ⟨w, ⟨hw, hwb⟩, e⟩ := intermediate_value_Icc bn c ⟨by rwa [lo_zero], hb⟩
  have le : ∑ j ∈ J, lo (z j) ≤ lo w := by rw [e, sl]; nlinarith
  obtain ⟨v, hv, hvw, _, hh⟩ := atom J z zn hw le
  have him : hi v ≤ hi w := by
    unfold hi
    have a := add_one_le_exp (w-v)
    have b' := add_one_le_exp v
    have e1 : exp w = exp v * exp (w-v) := by rw [← exp_add]; congr 1; ring
    have c' : exp v * (w-v) ≤ exp w - exp v := by rw [e1]; nlinarith [exp_pos v]
    nlinarith
  let f := (1-exp (-w))/y
  have yf : y*f = 1-exp (-w) := mul_div_cancel₀ _ hy.ne'
  have fw : exp (-w) = 1-y*f := by linarith
  have key : L = w + y*(m-f) := by unfold lo at e; linarith
  have PE : P = (1-y*f)*exp (-(y*(m-f))) := by
    rw [← eP, key, ← fw, ← exp_add]; congr 1; ring
  refine ⟨f, ?_, ?_, PE, ?_⟩
  · exact div_nonneg (by rw [sub_nonneg, exp_le_one_iff]; linarith) hy.le
  · unfold f
    rw [div_le_one hy]
    have : exp (-b) ≤ exp (-w) := exp_le_exp.mpr (by linarith)
    linarith
  change P * _ ≤ _
  apply le_of_mul_le_mul_left _ hy
  have t : y*(P*∑ j ∈ J, q j/(1-y*q j)) = P*(∑ j ∈ J, hi (z j) + L) := by
    unfold L
    rw [← sum_add_distrib, mul_left_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    unfold hi
    rw [ez' j hj]
    field_simp [(up j hj).ne']
    ring
  rw [t]
  apply (mul_le_mul_of_nonneg_left (add_le_add_left (hh.trans him) L) Pp.le).trans_eq
  unfold hi
  rw [key]
  have : P*exp w = exp (-(y*(m-f))) := by rw [← eP, key, ← exp_add]; congr 1; ring
  linear_combination this - PE + y*(m-f)*PE

/-! ### Rational certificate -/

/-- Upper bound for `exp (-z)` at `0 ≤ z`: reciprocal of a Taylor sum. -/
def decay (z : ℚ) : ℚ := 1/(∑ i ∈ range 11, z^i/(i.factorial : ℚ))

theorem decay_le {z : ℚ} (hz : 0 ≤ z) : exp (-(z:ℝ)) ≤ (decay z : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ z by exact_mod_cast hz) 11
  have p : (0:ℝ) < ∑ i ∈ range 11, (z:ℝ)^i/(i.factorial : ℝ) := by
    rw [sum_range_succ']
    have : (0:ℝ) ≤ ∑ i ∈ range 10, (z:ℝ)^(i+1)/((i+1).factorial : ℝ) :=
      sum_nonneg fun i _ => by have : (0:ℝ) ≤ z := by exact_mod_cast hz
                               positivity
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    linarith
  rw [exp_neg]
  unfold decay
  push_cast
  rw [one_div]
  exact inv_anti₀ p h

def bump (Y q f : ℚ) : ℚ :=
  max Y ((⌊(1 - (1-Y*q)*(1-Y*f)*decay (Y*(5/2-q-f)))*10000⌋ : ℚ)/10000)

/-- The bound for the right side of (2) on the box `[q,1] × [f,f']`, given `Y ≤ y`. -/
def cap (Y q f f' : ℚ) : ℚ :=
  (1-Y*q)*decay (Y*(5/2-q-f'))*max (f+(5/2-q-f)*(1-Y*f)) (f'+(5/2-q-f')*(1-Y*f'))

def box (q b f f' : ℚ) : Bool :=
  let Y := bump (bump (bump (223/250) q f) q f) q f
  decide (cap Y q f f' < b)

def grid (q b : ℚ) (n : ℕ) : Bool := (List.range n).all fun i => box q b (i/n) ((i+1)/n)

theorem one_sub_exp {a b : ℝ} (h : a ≤ b) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    (1-b)*exp b ≤ (1-a)*exp a := by
  have e : exp b * exp (a-b) = exp a := by rw [← exp_add]; congr 1; ring
  have t := add_one_le_exp (a-b)
  have : 1-b ≤ (1-a)*exp (a-b) := by nlinarith
  rw [← e]
  nlinarith [mul_le_mul_of_nonneg_right this (exp_pos b).le]

section box
variable {y q f : ℝ} {Y Q F F' : ℚ}

/-- One bootstrap step for `y`. -/
theorem bump_le (hy : y ≤ 1) (hY : (Y:ℝ) ≤ y) (Y0 : 0 ≤ Y) (hq : (Q:ℝ) ≤ q) (Q0 : 0 ≤ Q)
    (q1 : q ≤ 1) (hf : (F:ℝ) ≤ f) (F0 : 0 ≤ F) (f1 : f ≤ 1)
    (h : 1-y ≤ (1-y*q)*(1-y*f)*exp (-(y*(5/2-q-f)))) :
    ((bump Y Q F : ℚ) : ℝ) ≤ y ∧ 0 ≤ bump Y Q F := by
  have Y0' : (0:ℝ) ≤ Y := by exact_mod_cast Y0
  have Q0' : (0:ℝ) ≤ Q := by exact_mod_cast Q0
  have F0' : (0:ℝ) ≤ F := by exact_mod_cast F0
  refine ⟨?_, Y0.trans (le_max_left _ _)⟩
  unfold bump
  push_cast
  apply max_le hY
  have m0 : (0:ℚ) ≤ Y*(5/2-Q-F) := by
    have : Q ≤ 1 := by exact_mod_cast hq.trans q1
    have : F ≤ 1 := by exact_mod_cast hf.trans f1
    apply mul_nonneg Y0; linarith
  have d := decay_le m0
  push_cast at d
  have Yq : (Y:ℝ)*Q ≤ 1 := by nlinarith
  have Yf : (Y:ℝ)*F ≤ 1 := by nlinarith
  have s1 : (1-y*q)*(1-y*f)*exp (-(y*(5/2-q-f))) ≤ (1-Y*q)*(1-Y*f)*exp (-(Y*(5/2-q-f))) := by
    have a1 : 0 ≤ 1-y*q := by nlinarith
    have a2 : 0 ≤ 1-y*f := by nlinarith
    have b1 : 1-y*q ≤ 1-Y*q := by nlinarith
    have b2 : 1-y*f ≤ 1-Y*f := by nlinarith
    have b3 : exp (-(y*(5/2-q-f))) ≤ exp (-(Y*(5/2-q-f))) := exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul (mul_le_mul b1 b2 a2 (a1.trans b1)) b3 (exp_pos _).le
      (mul_nonneg (a1.trans b1) (a2.trans b2))
  have s2 : (1-Y*q)*(1-Y*f)*exp (-(Y*(5/2-q-f))) ≤ (1-Y*Q)*(1-Y*F)*exp (-(Y*(5/2-Q-F))) := by
    have e (u v : ℝ) : (1-Y*u)*(1-Y*v)*exp (-(Y*(5/2-u-v))) =
        exp (-(Y*(5/2)))*(((1-Y*u)*exp (Y*u))*((1-Y*v)*exp (Y*v))) := by
      rw [show -(Y*(5/2-u-v)) = -((Y:ℝ)*(5/2)) + Y*u + Y*v by ring, exp_add, exp_add]; ring
    rw [e, e]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact mul_le_mul (one_sub_exp (mul_le_mul_of_nonneg_left hq Y0') (by positivity) Yq)
      (one_sub_exp (mul_le_mul_of_nonneg_left hf Y0') (by positivity) Yf)
      (mul_nonneg (by nlinarith) (exp_pos _).le) (mul_nonneg (by linarith) (exp_pos _).le)
  have s3 := mul_le_mul_of_nonneg_left d
    (mul_nonneg (sub_nonneg.mpr Yq) (sub_nonneg.mpr Yf))
  have fl := Int.floor_le ((1 - (1-Y*Q)*(1-Y*F)*decay (Y*(5/2-Q-F)))*10000 : ℚ)
  have fl' : ((⌊(1 - (1-Y*Q)*(1-Y*F)*decay (Y*(5/2-Q-F)))*10000⌋ : ℤ) : ℝ) ≤
      (1 - (1-Y*Q)*(1-Y*F)*decay (Y*(5/2-Q-F)))*10000 := by exact_mod_cast fl
  rw [div_le_iff₀ (by norm_num)]
  linarith

theorem cap_ge (hy : y ≤ 1) (hY : (Y:ℝ) ≤ y) (Y0 : 0 ≤ Y) (hq : (Q:ℝ) ≤ q) (Q0 : 0 ≤ Q)
    (q1 : q ≤ 1) (hf : (F:ℝ) ≤ f) (F0 : 0 ≤ F) (hf' : f ≤ F') (f1 : F' ≤ 1) :
    (1-y*q)*exp (-(y*(5/2-q-f)))*(f+(5/2-q-f)*(1-y*f)) ≤ (cap Y Q F F' : ℚ) := by
  have Y0' : (0:ℝ) ≤ Y := by exact_mod_cast Y0
  have Q0' : (0:ℝ) ≤ Q := by exact_mod_cast Q0
  have F0' : (0:ℝ) ≤ F := by exact_mod_cast F0
  have f1' : (F':ℝ) ≤ 1 := by exact_mod_cast f1
  have Y1 : (Y:ℝ) ≤ 1 := hY.trans hy
  have m0 : (0:ℚ) ≤ Y*(5/2-Q-F') := by
    have : Q ≤ 1 := by exact_mod_cast hq.trans q1
    apply mul_nonneg Y0; linarith
  have d := decay_le m0
  push_cast at d
  have Yq : (Y:ℝ)*Q ≤ 1 := by nlinarith
  let R := fun v : ℝ => v+(5/2-Q-v)*(1-Y*v)
  have a1 : 0 ≤ 1-y*q := by nlinarith
  have a2 : 0 ≤ 1-y*f := by nlinarith
  have b1 : 1-y*q ≤ 1-Y*q := by nlinarith
  have b2 : 1-y*f ≤ 1-Y*f := by nlinarith
  have b3 : exp (-(y*(5/2-q-f))) ≤ exp (-(Y*(5/2-q-f))) := exp_le_exp.mpr (by nlinarith)
  have r0 : 0 ≤ f+(5/2-q-f)*(1-y*f) := by
    have := mul_nonneg (show 0 ≤ 5/2-q-f by linarith) a2; linarith
  have r1 : f+(5/2-q-f)*(1-y*f) ≤ R f := by
    have := mul_le_mul (show 5/2-q-f ≤ 5/2-Q-f by linarith) b2 a2 (by linarith)
    unfold R; linarith
  -- `R` is convex, hence at most its larger endpoint value
  have r2 : R f ≤ max (R F) (R F') := by
    have hFF : (F:ℝ) ≤ F' := hf.trans hf'
    rcases hFF.eq_or_lt with e | lt
    · rw [show f = F by linarith]; exact le_max_left _ _
    have c : (F'-F)*R f ≤ (F'-f)*R F + (f-F)*R F' := by
      have : 0 ≤ (Y:ℝ)*((F'-F)*((f-F)*(F'-f))) :=
        mul_nonneg Y0' (mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
      unfold R; linarith
    have c1 := mul_le_mul_of_nonneg_left (le_max_left (R F) (R F')) (show 0 ≤ F'-f by linarith)
    have c2 := mul_le_mul_of_nonneg_left (le_max_right (R F) (R F')) (show 0 ≤ f-F by linarith)
    apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
    linarith
  have e (u v : ℝ) : (1-Y*u)*exp (-(Y*(5/2-u-v))) =
      exp (-(Y*(5/2-v)))*((1-Y*u)*exp (Y*u)) := by
    rw [show -(Y*(5/2-u-v)) = -((Y:ℝ)*(5/2-v)) + Y*u by ring, exp_add]; ring
  have t : (1-Y*q)*exp (-(Y*(5/2-q-f))) ≤ (1-Y*Q)*decay (Y*(5/2-Q-F')) := by
    rw [e]
    apply (mul_le_mul_of_nonneg_left (one_sub_exp (mul_le_mul_of_nonneg_left hq Y0')
      (by positivity) Yq) (exp_pos _).le).trans
    rw [← e]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact (exp_le_exp.mpr (by nlinarith)).trans d
  have dp : 0 ≤ (1-Y*Q)*(decay (Y*(5/2-Q-F')) : ℝ) :=
    (mul_nonneg (a1.trans b1) (exp_pos _).le).trans t
  have u := (mul_le_mul b1 b3 (exp_pos _).le (a1.trans b1)).trans t
  have res := mul_le_mul u (r1.trans r2) r0 dp
  apply res.trans_eq
  unfold cap R
  push_cast
  rfl

theorem box_sound {b : ℚ} (hb : box Q b F F' = true) (hy : y ≤ 1) (hY : 223/250 ≤ y)
    (hq : (Q:ℝ) ≤ q) (Q0 : 0 ≤ Q) (q1 : q ≤ 1) (hf : (F:ℝ) ≤ f) (F0 : 0 ≤ F) (hf' : f ≤ F')
    (f1 : F' ≤ 1) (h : 1-y ≤ (1-y*q)*(1-y*f)*exp (-(y*(5/2-q-f)))) :
    (1-y*q)*exp (-(y*(5/2-q-f)))*(f+(5/2-q-f)*(1-y*f)) < b := by
  have f1' : f ≤ 1 := hf'.trans (by exact_mod_cast f1)
  have s0 : ((223/250 : ℚ):ℝ) ≤ y := by push_cast; linarith
  obtain ⟨s1,p1⟩ := bump_le hy s0 (by norm_num) hq Q0 q1 hf F0 f1' h
  obtain ⟨s2,p2⟩ := bump_le hy s1 p1 hq Q0 q1 hf F0 f1' h
  obtain ⟨s3,p3⟩ := bump_le hy s2 p2 hq Q0 q1 hf F0 f1' h
  exact (cap_ge hy s3 p3 hq Q0 q1 hf F0 hf' f1).trans_lt (by exact_mod_cast of_decide_eq_true hb)

theorem grid_sound {b : ℚ} {n : ℕ} (hn : 0 < n) (hb : grid Q b n = true) (hy : y ≤ 1)
    (hY : 223/250 ≤ y) (hq : (Q:ℝ) ≤ q) (Q0 : 0 ≤ Q) (q1 : q ≤ 1) (f0 : 0 ≤ f) (f1 : f ≤ 1)
    (h : 1-y ≤ (1-y*q)*(1-y*f)*exp (-(y*(5/2-q-f)))) :
    (1-y*q)*exp (-(y*(5/2-q-f)))*(f+(5/2-q-f)*(1-y*f)) < b := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have np' : (0:ℚ) < n := by exact_mod_cast hn
  have ex : ∃ i < n, (i:ℝ)/n ≤ f ∧ f ≤ ((i:ℝ)+1)/n := by
    rcases f1.eq_or_lt with rfl | lt
    · refine ⟨n-1, by omega, ?_, ?_⟩ <;> rw [Nat.cast_sub hn] <;> push_cast
      · rw [div_le_one np]; linarith
      · rw [le_div_iff₀ np]; linarith
    refine ⟨⌊f*n⌋₊, (Nat.floor_lt (by positivity)).mpr (by nlinarith), ?_, ?_⟩
    · rw [div_le_iff₀ np]; exact Nat.floor_le (by positivity)
    · rw [le_div_iff₀ np]; exact (Nat.lt_floor_add_one _).le
  obtain ⟨i, hi, l, u⟩ := ex
  have c := (List.all_eq_true.mp hb) i (List.mem_range.mpr hi)
  refine box_sound c hy hY hq Q0 q1 (by push_cast; exact l) (by positivity)
    (by push_cast; exact u) ?_ h
  rw [div_le_one np']
  exact_mod_cast hi
end box

theorem grid_total : grid 0 (27/100) 200 = true := by decide +kernel
theorem grid_one : grid (13/23) (54/300) 40 = true := by decide +kernel
theorem grid_two : grid (26/36) (54/400) 40 = true := by decide +kernel
theorem grid_three : grid (39/49) (54/500) 40 = true := by decide +kernel
theorem grid_four : grid (52/62) (54/600) 40 = true := by decide +kernel
theorem grid_five : grid (65/75) (54/700) 40 = true := by decide +kernel

end Unequal
