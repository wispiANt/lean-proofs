module

public import Joined.WindowMerge.MeasuredCappedRecursion
public import Joined.WindowMerge.MergeSizeLevels

@[expose] public section

namespace WindowMerge

theorem growing_loss_step (x y B L : ℝ) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hxy : x ≤ y+1) (hyx : y ≤ x+1) (hL : 0 ≤ L) (hB : 302*L ≤ B) :
    (3/2)*(B*x*(x-1)^(3/5:ℝ)+B*y*(y-1)^(3/5:ℝ))+L*(x+y)^(8/5:ℝ) ≤
      B*(x+y)*(x+y-1)^(3/5:ℝ) := by
  have hb : 0 ≤ B := by linarith
  have hx₀ : 0 ≤ x := by linarith
  have hy₀ : 0 ≤ y := by linarith
  have hm : 0 ≤ x+y-1 := by linarith
  have htwo : (151/100 : ℝ) ≤ (2 : ℝ)^(3/5 : ℝ) := by
    apply (Real.rpow_le_rpow_iff (by norm_num : (0:ℝ) ≤ 151/100)
      (by positivity : 0 ≤ (2:ℝ)^(3/5:ℝ)) (by norm_num : (0:ℝ) < 5)).mp
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num [show (3/5:ℝ)*5=3 by norm_num, Real.rpow_natCast]
  have hhalf (z : ℝ) (hz : 2 ≤ z) (hz' : 2*(z-1) ≤ x+y-1) :
      (151/100)*(B*z*(z-1)^(3/5:ℝ)) ≤ B*z*(x+y-1)^(3/5:ℝ) := by
    have hz₀ : 0 ≤ z-1 := by linarith
    have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ 2*(z-1)) hz' (by norm_num : (0:ℝ) ≤ 3/5)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hz₀] at hpow
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hz₀ _)).trans hpow)
      (mul_nonneg hb (by linarith))
  have h₁ := hhalf x hx (by linarith)
  have h₂ := hhalf y hy (by linarith)
  have h₃ : (x+y)^(3/5:ℝ) ≤ 2*(x+y-1)^(3/5:ℝ) := by
    have hpow := Real.rpow_le_rpow (add_nonneg hx₀ hy₀)
      (by linarith : x+y ≤ 2*(x+y-1)) (by norm_num : (0:ℝ) ≤ 3/5)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hm] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (3/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)) (Real.rpow_nonneg hm _))
  rw [show (8/5:ℝ)=1+3/5 by norm_num, Real.rpow_add (by linarith : 0 < x+y), Real.rpow_one]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hL (add_nonneg hx₀ hy₀))
  have h₅ := mul_le_mul_of_nonneg_right hB
    (mul_nonneg (add_nonneg hx₀ hy₀) (Real.rpow_nonneg hm (3/5:ℝ)))
  nlinarith only [h₁,h₂,h₄,h₅]

/-- The strict inequality 3/2 < 2^(3/5) leaves room for a loss of order
m^(8/5) at every size. Using m-1 in the induction handles odd splits. -/
theorem balanced_tree_growing_loss (A : ℕ) (hA : 2 ≤ A) (tree : MergeShape)
    (hbal : tree.IsBalanced A) (base R L : ℝ) (hb : 0 ≤ base) (hR : 1 ≤ R) (hL : 0 ≤ L)
    (moment : MergeShape → ℝ) (exc : MergeShape → Bool)
    (hU : ∀ t, 0 ≤ moment t)
    (hleaf : ∀ extra, moment (.leaf extra) ≤ base * (.leaf extra : MergeShape).rows)
    (hstep : ∀ x y, moment (.split x y) ≤
      (3/2)*R^(if exc (.split x y) then 1 else 0 : ℕ)*(moment x+moment y)+
      L*((MergeShape.split x y).rows : ℝ)^(8/5 : ℝ)) :
    moment tree ≤ R^(tree.exceptionalDepth exc) *
      ((base+302*L)*(tree.rows : ℝ)^(8/5 : ℝ)) := by
  let loss (t : MergeShape) := L*(t.rows : ℝ)^(8/5 : ℝ)
  let V (t : MergeShape) := moment t / R^(t.exceptionalDepth exc)
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hVleaf (extra : ℕ) : V (.leaf extra) ≤ base * (.leaf extra : MergeShape).rows := by
    simpa [V, MergeShape.exceptionalDepth] using hleaf extra
  have hVstep (x y : MergeShape) : V (.split x y) ≤ (3/2)*(V x+V y)+loss (.split x y) := by
    let j := max (x.exceptionalDepth exc) (y.exceptionalDepth exc)
    let k : ℕ := if exc (.split x y) then 1 else 0
    have hden : 0 < R^(j+k) := pow_pos hRp _
    have hx : R^(x.exceptionalDepth exc) ≤ R^j := pow_le_pow_right₀ hR (le_max_left _ _)
    have hy : R^(y.exceptionalDepth exc) ≤ R^j := pow_le_pow_right₀ hR (le_max_right _ _)
    have hl : loss (.split x y) / R^(j+k) ≤ loss (.split x y) := by
      exact div_le_self (by unfold loss; positivity) (one_le_pow₀ hR)
    have hx' := div_le_div_of_nonneg_left (hU x) (pow_pos hRp _) hx
    have hy' := div_le_div_of_nonneg_left (hU y) (pow_pos hRp _) hy
    change moment (.split x y) / R^(j+k) ≤ _
    calc
      _ ≤ ((3/2)*R^k*(moment x+moment y)+loss (.split x y))/R^(j+k) :=
        div_le_div_of_nonneg_right (hstep x y) hden.le
      _ = (3/2)*(moment x/R^j+moment y/R^j)+loss (.split x y)/R^(j+k) := by
        rw [add_div, pow_add]
        field_simp
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (add_le_add hx' hy') (by norm_num)) hl
  have aux (t : MergeShape) (ht : t.IsBalanced A) :
      2 ≤ (t.rows : ℝ) ∧ V t ≤ (base+302*L)*t.rows*((t.rows : ℝ)-1)^(3/5:ℝ) := by
    induction t with
    | leaf e =>
      have he : 2 ≤ ((MergeShape.leaf e).rows : ℝ) := by
        exact_mod_cast (show 2 ≤ (MergeShape.leaf e).rows from hA.trans ht)
      refine ⟨he, (hVleaf e).trans ?_⟩
      have hp := Real.one_le_rpow (by linarith : 1 ≤ ((MergeShape.leaf e).rows : ℝ)-1)
        (by norm_num : (0:ℝ) ≤ 3/5)
      exact (mul_le_mul_of_nonneg_right (by linarith : base ≤ base+302*L) (Nat.cast_nonneg _)).trans
        (le_mul_of_one_le_right (by positivity) hp)
    | split x y ihx ihy =>
      obtain ⟨hxy,hyx,hx,hy⟩ := ht
      obtain ⟨hx',h₁⟩ := ihx hx
      obtain ⟨hy',h₂⟩ := ihy hy
      have he : ((MergeShape.split x y).rows : ℝ) = (x.rows : ℝ)+y.rows := Nat.cast_add _ _
      refine ⟨by rw [he]; linarith, (hVstep x y).trans ?_⟩
      unfold loss
      rw [he]
      exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0:ℝ) ≤ 3/2))
        le_rfl).trans (growing_loss_step _ _ _ _ hx' hy' (by exact_mod_cast hxy)
          (by exact_mod_cast hyx) hL (by linarith))
  obtain ⟨ht,hv⟩ := aux tree hbal
  have hw : V tree ≤ (base+302*L)*(tree.rows : ℝ)^(8/5:ℝ) := by
    rw [show (8/5:ℝ)=1+3/5 by norm_num, Real.rpow_add (by linarith : 0 < (tree.rows : ℝ)),
      Real.rpow_one, ← mul_assoc]
    exact hv.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith)
      (sub_le_self _ zero_le_one) (by norm_num)) (by positivity))
  exact ((div_le_iff₀ (pow_pos hRp _)).mp hw).trans_eq (mul_comm _ _)


open MeasureTheory Set
open scoped Interval

/-- The uncentered cap cost from §14.3 gives a size-dependent
centered loss under the mean estimate used in §18.7. -/
theorem cap_discrepancy_growth (lo hi m n h : ℝ)
    (hlohi : lo ≤ hi) (hn : 1 ≤ n) (hm : |m| ≤ n) (hh : 2 ≤ h) (hu : h ≤ 13/5)
    (gain err : ℝ → ℝ) (hg : IntervalIntegrable gain volume lo hi)
    (he : IntervalIntegrable err volume lo hi)
    (hgain : ∀ z ∈ Icc lo hi, 0 ≤ gain z) (herr : ∀ z ∈ Icc lo hi, 0 ≤ err z)
    (hcost : (∫ z in lo..hi, (1+|z|)^h*(gain z+err z)) ≤ 1) :
    |∫ z in lo..hi, gain z-err z| ≤ 1 ∧
    (∫ z in lo..hi, 2*|z-m| *(gain z+err z)) ≤ 2*n^(8/5:ℝ) ∧
    |∫ z in lo..hi, h*|z-m|^(h-1)*(gain z+err z)|^(2/h) ≤ 3*n^(8/5:ℝ) := by
  let F (z : ℝ) := gain z+err z
  let G (z : ℝ) := (1+|z|)^h*F z
  have hn₀ : 0 < n := by linarith
  have hh₀ : 0 < h := by linarith
  have hF : IntervalIntegrable F volume lo hi := hg.add he
  have hf z (hz : z ∈ Icc lo hi) : 0 ≤ F z := add_nonneg (hgain z hz) (herr z hz)
  have hcont : Continuous (fun z : ℝ => (1+|z|)^h) :=
    (Real.continuous_rpow_const hh₀.le).comp (continuous_const.add continuous_abs)
  have hG : IntervalIntegrable G volume lo hi := hF.continuousOn_mul hcont.continuousOn
  have hmass : (∫ z in lo..hi, F z) ≤ 1 := by
    refine (intervalIntegral.integral_mono_on hlohi hF hG ?_).trans hcost
    intro z hz
    exact le_mul_of_one_le_left (hf z hz)
      (Real.one_le_rpow (le_add_of_nonneg_right (abs_nonneg _)) hh₀.le)
  have haux (u : ℝ) (hu₀ : 2 ≤ u) (hu₁ : u ≤ h) :
      (∫ z in lo..hi, u*|z-m|^(u-1)*F z) ≤ u*n^(8/5:ℝ) := by
    have hu' : 0 ≤ u-1 := by linarith
    have hupos : 0 ≤ u := by linarith
    have hc : Continuous (fun z : ℝ => u*|z-m|^(u-1)) :=
      continuous_const.mul ((Real.continuous_rpow_const hu').comp
        (continuous_id.sub continuous_const).abs)
    have hi' : IntervalIntegrable (fun z => u*|z-m|^(u-1)*F z) volume lo hi :=
      hF.continuousOn_mul hc.continuousOn
    have hb : (∫ z in lo..hi, u*|z-m|^(u-1)*F z) ≤
        ∫ z in lo..hi, u*n^(8/5:ℝ)*G z := by
      refine intervalIntegral.integral_mono_on hlohi hi' (hG.const_mul _) ?_
      intro z hz
      have hd : |z-m| ≤ n*(1+|z|) := by
        have hnm := mul_le_mul_of_nonneg_right hn (abs_nonneg z)
        linarith only [abs_sub z m,hm,hnm]
      have hp := Real.rpow_le_rpow (abs_nonneg _) hd hu'
      rw [Real.mul_rpow hn₀.le (by positivity : 0 ≤ 1+|z|)] at hp
      have hr := hp.trans (mul_le_mul
        (Real.rpow_le_rpow_of_exponent_le hn (by linarith : u-1 ≤ 8/5))
        (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg z))
          (by linarith : u-1 ≤ h)) (by positivity) (by positivity))
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hupos)
        (hf z hz)).trans_eq (by unfold G; ring)
    rw [intervalIntegral.integral_const_mul] at hb
    exact hb.trans (mul_le_of_le_one_right (by positivity) hcost)
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]
    have hi₁ := intervalIntegral.integral_mono_on hlohi (hg.sub he) hF
      (fun z hz => by unfold F; linarith [herr z hz])
    have hi₂ := intervalIntegral.integral_mono_on hlohi hF.neg (hg.sub he)
      (fun z hz => by dsimp [F]; linarith [hgain z hz])
    simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hi₂
    exact ⟨(neg_le_neg hmass).trans hi₂,hi₁.trans hmass⟩
  · simpa only [show (2:ℝ)-1=1 by norm_num,Real.rpow_one] using haux 2 le_rfl hh
  · have hz : 0 ≤ ∫ z in lo..hi, h*|z-m|^(h-1)*F z := by
      apply intervalIntegral.integral_nonneg hlohi
      intro z hz
      exact mul_nonneg (by positivity) (hf z hz)
    change |∫ z in lo..hi, h*|z-m|^(h-1)*F z|^(2/h) ≤ _
    rw [abs_of_nonneg hz]
    have ht : 1 ≤ 3*n^(8/5:ℝ) := one_le_mul_of_one_le_of_one_le (by norm_num)
      (Real.one_le_rpow hn (by norm_num))
    exact (Real.rpow_le_rpow hz ((haux h hh le_rfl).trans
      (mul_le_mul_of_nonneg_right (by linarith : h ≤ 3) (by positivity))) (by positivity : 0 ≤ 2/h)).trans
      ((Real.rpow_le_rpow_of_exponent_le ht ((div_le_one hh₀).2 hh)).trans_eq (Real.rpow_one _))


/-- Choose the fixed higher-moment weight 1/100. B is zero at a
regular level and bounds the excess covariance cost elsewhere. -/
theorem cap_local_weighted_bound (h n V H v s α η e L B δ E D : ℝ)
    (hh : 2 ≤ h) (hn : 1 ≤ n) (hV : 0 ≤ V) (hH : 0 ≤ H)
    (hB : 0 ≤ B) (hα : 0 ≤ α) (ha : α ≤ 1/16+B)
    (hη : η ∈ Icc (0:ℝ) (1/16)) (he : e ∈ Icc (0:ℝ) (1/16))
    (hL : L ∈ Icc (0:ℝ) 1)
    (hδ : |δ| ≤ 1) (hE : E ≤ 2*n^(8/5:ℝ)) (hD : |D|^(2/h) ≤ 3*n^(8/5:ℝ))
    (hv : v ≤ (1+α)*V+L+E)
    (hs : s ≤ 9/8*((1+e)*((1+η)*(1+α+η)*H+(1+η)*24^(2/h)*V+(1+η)*L^(2/h))
          +e+e^2+|D|^(2/h))+9*δ^2) :
    v+s/100 ≤ (3/2)*(1+B)*(V+H/100)+4*n^(8/5:ℝ) := by
  have hp : 0 < h := by linarith
  have hu : 2/h ≤ 1 := (div_le_one hp).2 hh
  have h24 : (24:ℝ)^(2/h) ≤ 24 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 24) hu).trans_eq (Real.rpow_one _)
  have hl := Real.rpow_le_one hL.1 hL.2 (by positivity : 0 ≤ 2/h)
  have hη₀ := hη.1
  have he₀ := he.1
  have hL₀ := hL.1
  have hη' : 1+η ≤ 1+1/16 := add_le_add le_rfl hη.2
  have he' : 1+e ≤ 1+1/16 := add_le_add le_rfl he.2
  have hα' : 1+α+η ≤ 1+(1/16+B)+1/16 := add_le_add (add_le_add le_rfl ha) hη.2
  have hv' := hv.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl ha) hV) hL.2) hE)
  have hδ₂ : δ^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg δ) hδ 2
  have he₂ := pow_le_pow_left₀ he₀ he.2 2
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul hη' hα' (by positivity) (by norm_num)) hH
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul hη' h24 (by positivity) (by norm_num)) hV
  have h₃ := mul_le_mul hη' hl (by positivity) (by norm_num)
  have h₄ := mul_le_mul he' (add_le_add (add_le_add h₁ h₂) h₃) (by positivity) (by norm_num)
  have h₅ := add_le_add (add_le_add (add_le_add h₄ he.2) he₂) hD
  have hs' := hs.trans (add_le_add (mul_le_mul_of_nonneg_left h₅ (by norm_num : (0:ℝ) ≤ 9/8))
    (mul_le_mul_of_nonneg_left hδ₂ (by norm_num : (0:ℝ) ≤ 9)))
  have hn' := Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 8/5)
  nlinarith only [hv',hs',hn',hV,hH,mul_nonneg hB hV,mul_nonneg hB hH]


/-- Propagate the measured cap estimates with size-dependent losses
through all unequal levels and bound the number of large levels. -/
theorem balanced_cap_tree (A threshold depth r : ℕ) (tree : MergeShape)
    (hA : 2 ≤ A) (hbal : tree.IsBalanced A) (hrows : tree.rows ≤ r)
    (hstop : r < 2^depth*(threshold-1)+1)
    (base B h : ℝ) (hbase : 0 ≤ base) (hB : 0 ≤ B) (hh : 2 ≤ h)
    (variance power : MergeShape → ℝ)
    (hv : ∀ t, 0 ≤ variance t) (hp : ∀ t, 0 ≤ power t)
    (hleaf : ∀ e, variance (.leaf e)+power (.leaf e)/100 ≤ base*(.leaf e : MergeShape).rows)
    (hnode : ∀ x y : MergeShape,
      let t := MergeShape.split x y
      let n : ℝ := t.rows
      let V := variance x+variance y
      let H := power x+power y
      ∃ α η e L δ E D : ℝ,
        0 ≤ α ∧ α ≤ 1/16+(if threshold ≤ t.rows then B else 0) ∧
        η ∈ Icc (0:ℝ) (1/16) ∧ e ∈ Icc (0:ℝ) (1/16) ∧ L ∈ Icc (0:ℝ) 1 ∧
        |δ| ≤ 1 ∧ E ≤ 2*n^(8/5:ℝ) ∧ |D|^(2/h) ≤ 3*n^(8/5:ℝ) ∧
        variance t ≤ (1+α)*V+L+E ∧
        power t ≤ 9/8*((1+e)*((1+η)*(1+α+η)*H+(1+η)*24^(2/h)*V+(1+η)*L^(2/h))
          +e+e^2+|D|^(2/h))+9*δ^2) :
    variance tree+power tree/100 ≤ (1+B)^depth*
      ((base+1208)*(tree.rows : ℝ)^(8/5:ℝ)) := by
  let U (t : MergeShape) := variance t+power t/100
  let exc (t : MergeShape) := decide (threshold ≤ t.rows)
  have hR : 1 ≤ 1+B := by linarith
  have hU t : 0 ≤ U t := add_nonneg (hv t) (div_nonneg (hp t) (by norm_num))
  have hs (x y : MergeShape) : U (.split x y) ≤
      (3/2)*(1+B)^(if exc (.split x y) then 1 else 0 : ℕ)*(U x+U y)+
      4*((MergeShape.split x y).rows : ℝ)^(8/5:ℝ) := by
    let t := MergeShape.split x y
    let b := if threshold ≤ t.rows then B else 0
    have hb : 0 ≤ b := by unfold b; split <;> simp [hB]
    have hn : 1 ≤ (t.rows : ℝ) := by exact_mod_cast t.rows_pos
    obtain ⟨α,η,e,L,δ,E,D,hα,ha,hη,he,hL,hδ,hE,hD,hv',hs'⟩ := hnode x y
    have heq : (1+B)^(if exc (.split x y) then 1 else 0 : ℕ) = 1+b := by
      by_cases hz : threshold ≤ t.rows <;> simp [exc,b,show MergeShape.split x y = t from rfl,hz]
    rw [heq]
    refine (cap_local_weighted_bound h t.rows _ _ _ _ α η e L b δ E D hh hn
      (add_nonneg (hv x) (hv y)) (add_nonneg (hp x) (hp y)) hb hα ha hη he hL hδ hE hD hv' hs').trans_eq ?_
    unfold U t
    ring
  have hm := balanced_tree_growing_loss A hA tree hbal base (1+B) 4 hbase hR
    (by norm_num) U exc hU hleaf hs
  have hd : tree.exceptionalDepth exc ≤ depth := balanced_exceptional_depth_le tree hbal hrows hstop
  norm_num at hm
  exact hm.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR hd) (by positivity))


/-- The cap cost uses the original uncentered weight. The
mean bound is the one supplied in the application in §18.7. -/
theorem balanced_cap_tree_integral (A threshold depth r : ℕ) (tree : MergeShape)
    (hA : 2 ≤ A) (hbal : tree.IsBalanced A) (hrows : tree.rows ≤ r)
    (hstop : r < 2^depth*(threshold-1)+1)
    (base B h : ℝ) (hbase : 0 ≤ base) (hB : 0 ≤ B) (hh : 2 ≤ h) (hu : h ≤ 13/5)
    (variance power : MergeShape → ℝ)
    (hv : ∀ t, 0 ≤ variance t) (hp : ∀ t, 0 ≤ power t)
    (hleaf : ∀ e, variance (.leaf e)+power (.leaf e)/100 ≤ base*(.leaf e : MergeShape).rows)
    (hnode : ∀ x y : MergeShape,
      let t := MergeShape.split x y
      let n : ℝ := t.rows
      let V := variance x+variance y
      let H := power x+power y
      ∃ (α η e L lo hi m : ℝ) (gain err : ℝ → ℝ),
        lo ≤ hi ∧ |m| ≤ n ∧
        IntervalIntegrable gain volume lo hi ∧ IntervalIntegrable err volume lo hi ∧
        (∀ z ∈ Icc lo hi, 0 ≤ gain z) ∧ (∀ z ∈ Icc lo hi, 0 ≤ err z) ∧
        (∫ z in lo..hi, (1+|z|)^h*(gain z+err z)) ≤ 1 ∧
        0 ≤ α ∧ α ≤ 1/16+(if threshold ≤ t.rows then B else 0) ∧
        η ∈ Icc (0:ℝ) (1/16) ∧ e ∈ Icc (0:ℝ) (1/16) ∧ L ∈ Icc (0:ℝ) 1 ∧
        variance t ≤ (1+α)*V+L+(∫ z in lo..hi, 2*|z-m| *(gain z+err z)) ∧
        power t ≤ 9/8*((1+e)*((1+η)*(1+α+η)*H+(1+η)*24^(2/h)*V+(1+η)*L^(2/h))
          +e+e^2+|∫ z in lo..hi, h*|z-m|^(h-1)*(gain z+err z)|^(2/h))
          +9*(∫ z in lo..hi, gain z-err z)^2) :
    variance tree+power tree/100 ≤ (1+B)^depth*
      ((base+1208)*(tree.rows : ℝ)^(8/5:ℝ)) := by
  refine balanced_cap_tree A threshold depth r tree hA hbal hrows hstop base B h hbase hB hh
    variance power hv hp hleaf ?_
  intro x y
  obtain ⟨α,η,e,L,lo,hi,m,gain,err,hl,hm,hg,he,hg₀,he₀,hcost,hα,ha,hη,he',hL,hv',hp'⟩ :=
    hnode x y
  have hn : 1 ≤ ((MergeShape.split x y).rows : ℝ) := by
    exact_mod_cast (MergeShape.split x y).rows_pos
  obtain ⟨hδ,hE,hD⟩ :=
    cap_discrepancy_growth lo hi m _ h hl hn hm hh hu gain err hg he hg₀ he₀ hcost
  exact ⟨α,η,e,L,_,_,_,hα,ha,hη,he',hL,hδ,hE,hD,hv',hp'⟩

end WindowMerge
