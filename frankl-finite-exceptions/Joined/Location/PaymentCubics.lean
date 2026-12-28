module

public import Joined.Location.LocationFirstClipUpper
public import Joined.Location.Payment

@[expose] public section

namespace Window.Location

open Finset Filter Asymptotics
open scoped Topology

noncomputable def paymentCubic {L : ℕ} (r : ℝ) (v : Fin L → ℝ) : ℝ :=
    (∑ x,∑ y with x < y,|v x-v y|^3)/(r*L)/2-(∑ x,(v x)^3)/r/6

/-- The normalized marginal payment is the cubic expression in the
unrenormalized unit score. -/
theorem normalized_endpoint_payment {L : ℕ} (v : Fin L → ℝ) (r : ℝ)
    (hr : 0 < r) (hL : 0 < L) (hV : ∑ x,v x = 0) (hv : Monotone v) :
    let a x := _root_.Location.lowerMarginal v x/(r*L)
    let b x := _root_.Location.upperMarginal v x/(r*L)
    (∑ x,v x*(b x/3-2*a x/3)) = paymentCubic r v := by
  intro a b
  have h₀ : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have h := _root_.Location.endpoint_payment v hv hV
  have hEq (x : Fin L) :
      v x*(b x/3-2*a x/3) = (v x*(_root_.Location.upperMarginal v x/3-
        2*_root_.Location.lowerMarginal v x/3))/(r*L) := by unfold a b; ring
  simp only [hEq,← sum_div,h,paymentCubic]
  field_simp

/-- The cubic expression is uniformly bounded by the coefficient
maximum for a centered score of unit energy. -/
theorem payment_cubic_abs_le {L : ℕ} (v : Fin L → ℝ) (r b : ℝ)
    (hr : 0 < r) (hL : 0 < L) (_hb : 0 ≤ b) (hV : ∑ x,v x = 0)
    (hv : ∀ x, |v x| ≤ b) (hNorm : ∑ x,(v x)^2 = r) :
    |paymentCubic r v| ≤ (7/6)*b := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hPair : (∑ x,∑ y with x < y,|v x-v y|^3) ≤ (2*b)*(r*L) := by
    have he (x y : Fin L) : |v x-v y| ≤ 2*b := by
      have h := abs_sub_le (v x) 0 (v y)
      rw [sub_zero,zero_sub,abs_neg] at h
      linarith only [h,hv x,hv y]
    calc
      _ ≤ ∑ x,∑ y with x < y,(2*b)*(v x-v y)^2 := by
        exact sum_le_sum fun x _ => sum_le_sum fun y _ => by
          rw [← sq_abs (v x-v y),pow_succ' _ 2]
          exact mul_le_mul_of_nonneg_right (he x y) (sq_nonneg _)
      _ = _ := by
        simp only [← mul_sum,_root_.Location.payment_mass v hV,hNorm]
        ring
  have hCubic : |∑ x,(v x)^3| ≤ b*r := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ x,b*(v x)^2 := by
        apply sum_le_sum
        intro x _
        rw [abs_pow,pow_succ' _ 2,sq_abs]
        exact mul_le_mul_of_nonneg_right (hv x) (sq_nonneg _)
      _ = _ := by rw [← mul_sum,hNorm]
  have hrL : 0 < r*(L:ℝ) := mul_pos hr hL'
  have hh : 0 ≤ (∑ x,∑ y with x < y,|v x-v y|^3) := by
    exact sum_nonneg fun x _ => sum_nonneg fun y _ => pow_nonneg (abs_nonneg _) _
  unfold paymentCubic
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),
    abs_of_nonneg (div_nonneg hh hrL.le),abs_div,abs_div,abs_of_pos hr,
    abs_of_nonneg (show (0:ℝ) ≤ 6 by norm_num)]
  have h₁ := (div_le_iff₀ hrL).2 hPair
  have h₂ := (div_le_iff₀ hr).2 hCubic
  linarith only [h₁,h₂]

/-- The exact normalization in H multiplies both cubics by the
same factor. -/
theorem clipped_cubic_normalization {s : Sequence} (hs : s.Base) (ε : ℝ)
    (v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ) (i : ℕ) :
    let S := locationClipped hs ε v
    let c := √(((S.N i-1:ℕ):ℝ)/(S.N i:ℝ))
    S.pairCubic i/2-S.cubic i/6 = c^3*paymentCubic (S.r i) (v i) := by
  intro S c
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hC : S.coeff i = fun x => c*v i x := rfl
  unfold HomogeneousSequence.pairCubic HomogeneousSequence.cubic paymentCubic
  rw [hC]
  have h₁ (x y : Fin (S.N i)) : |c*v i x-c*v i y|^3 = c^3*|v i x-v i y|^3 := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hc,mul_pow]
  simp only [h₁,mul_pow,← mul_sum]
  let P := ∑ x,∑ y with x < y,|v i x-v i y|^3
  let Q := ∑ x,(v i x)^3
  change (c^3*P)/((S.r i:ℝ)*(S.N i:ℝ))/2-(c^3*Q)/(S.r i:ℝ)/6 =
    c^3*(P/((S.r i:ℝ)*(S.N i:ℝ))/2-Q/(S.r i:ℝ)/6)
  ring

end Window.Location

namespace Window.Location

open Finset Filter
open scoped Topology

/-- The normalization from the paper's unit energy to H changes the
cubic payment by little-o of the scale controlling the maximum score. -/
theorem clipped_cubic_normalization_error {s : Sequence} (hs : s.Base) (ε : ℝ)
    (v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ) (B : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (hV : ∀ᶠ i in atTop, (∑ x,v i x) = 0 ∧ (∑ x,(v i x)^2) = (s.params i).r ∧
      maxAbs (v i) ≤ C*B i) (hB : ∀ᶠ i in atTop, 0 < B i) :
    let S := locationClipped hs ε v
    LittleO (fun i => S.pairCubic i/2-S.cubic i/6-paymentCubic (S.r i) (v i)) B := by
  intro S δ hδ
  have hR : Tendsto (fun i => ((s.params i).r:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.1
  filter_upwards [hV,hB,hR.eventually_ge_atTop (7*C/δ),
    hs.2.1.eventually_ge_atTop 2,(parameter_growth hs).2.eventually_gt_atTop 0] with i hi hb hR hr hd
  let L := S.N i
  let r := S.r i
  let c := √(((L-1:ℕ):ℝ)/(L:ℝ))
  have hL : 1 < L := lt_of_lt_of_le (show 1 < r from hr) (Nat.le_mul_of_pos_right _ hd)
  have hr' : (0:ℝ) < r := by
    have h : 2 ≤ r := hr
    exact_mod_cast (show 0 < r by omega)
  have hL' : (0:ℝ) < L := by exact_mod_cast (zero_lt_one.trans hL)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc₁ : c ≤ 1 := (Real.sqrt_le_sqrt
    (div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le L 1) hL'.le)).trans_eq Real.sqrt_one
  have hC₂ : 1-c^2 = 1/(L:ℝ) := by
    unfold c
    rw [Real.sq_sqrt (by positivity),Nat.cast_sub (show 1 ≤ L from hL.le),Nat.cast_one]
    field_simp
    ring
  have hC₃ : 1-c^3 ≤ 3/(L:ℝ) := by
    have h₀ : 1-c ≤ 1/(L:ℝ) := by rw [← hC₂]; nlinarith only [mul_nonneg hc (sub_nonneg.mpr hc₁)]
    have h₁ : c^2+c+1 ≤ 3 := by nlinarith only [hc₁,mul_nonneg hc (sub_nonneg.mpr hc₁)]
    have h₂ := mul_le_mul h₀ h₁ (by positivity : 0 ≤ c^2+c+1) (by positivity : 0 ≤ 1/(L:ℝ))
    calc
      _ = (1-c)*(c^2+c+1) := by ring
      _ ≤ _ := h₂.trans_eq (by ring)
  have hC₄ : |c^3-1| ≤ 3/(L:ℝ) := by
    rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ hc hc₁)),neg_sub]
    exact hC₃
  have hMax (x : Fin L) : |v i x| ≤ C*B i := by
    have hh := le_sup (f := fun y => (|v i y|).toNNReal) (mem_univ x)
    have hx : |v i x| ≤ maxAbs (v i) := by
      unfold maxAbs
      rw [← Real.coe_toNNReal _ (abs_nonneg (v i x))]
      exact NNReal.coe_le_coe.mpr hh
    exact hx.trans hi.2.2
  have hPay := payment_cubic_abs_le (v i) (r:ℝ) (C*B i) hr' (zero_lt_one.trans hL)
    (mul_nonneg hC.le hb.le) hi.1 hMax hi.2.1
  have hLr : (r:ℝ) ≤ L := by exact_mod_cast Nat.le_mul_of_pos_right r hd
  have hRate : (7*C)/δ ≤ L := (show 7*C/δ ≤ (r:ℝ) from hR).trans hLr
  have hδ' : (3:ℝ)/(L:ℝ)*((7/6)*(C*B i)) ≤ δ*B i := by
    have h := (div_le_iff₀ hδ).1 hRate
    have h' : ((3:ℝ)/(L:ℝ))*(7/6)*C ≤ δ := by
      rw [show (3:ℝ)/(L:ℝ)*(7/6)*C = ((7/2)*C)/(L:ℝ) by ring]
      apply (div_le_iff₀ hL').2
      nlinarith only [h,hC.le]
    have h'' := mul_le_mul_of_nonneg_right h' hb.le
    exact h''.trans_eq' (by ring)
  rw [abs_of_pos hb,clipped_cubic_normalization hs ε v i]
  change |c^3*paymentCubic (r:ℝ) (v i)-paymentCubic (r:ℝ) (v i)| ≤ _
  rw [← sub_one_mul,abs_mul]
  exact (mul_le_mul hC₄ hPay (abs_nonneg _) (by positivity)).trans hδ'

end Window.Location

namespace Window.Location

open Filter Finset

/-- The first-clip upper bound expressed as the marginal payment of
the paper's original, unit-energy coefficient vector. -/
theorem location_first_clip_payment_upper {s : Sequence} (hs : s.Base)
    (hCase : LocationCase s) (hf : DiffuseClose s (fun i => familyTest (s.family i)))
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1/1000)
    (v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ) (C : ℝ) (hC : 0 < C)
    (hV : ∀ᶠ i in atTop, (∑ x,v i x) = 0 ∧ (∑ x,(v i x)^2) = (s.params i).r ∧
      maxAbs (v i) ≤ C*firstClipBudget hs ε i)
    (hB : ∀ᶠ i in atTop, 0 < firstClipBudget hs ε i)
    (hSmall : LittleO (locationClipped hs ε v).deficit (firstClipBudget hs ε)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      √(2*Real.pi)*((expectation (slice (s.params i).n (s.params i).d)
        (familyTest (s.family i))-1/2)+locationGain hs ε i) ≤
      paymentCubic (s.params i).r (v i)+δ*firstClipBudget hs ε i := by
  intro δ hδ
  obtain ⟨e,he,hUpper⟩ := location_first_clip_upper hs hCase hf ε hε hε₁ v hSmall
  have hRate := clipped_cubic_normalization_error hs ε v (firstClipBudget hs ε) C hC hV hB
  filter_upwards [he (δ/2) (by positivity),hRate (δ/2) (by positivity),hB,hUpper] with i hi hn hb hu
  rw [abs_of_pos hb] at hi hn
  have h₁ := (le_abs_self (e i)).trans hi
  have h₂ := (le_abs_self _).trans hn
  change (locationClipped hs ε v).pairCubic i/2-(locationClipped hs ε v).cubic i/6-
    paymentCubic (s.params i).r (v i) ≤ δ/2*firstClipBudget hs ε i at h₂
  linarith only [h₁,h₂,hu]

end Window.Location
