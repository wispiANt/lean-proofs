module

public import CrossBiased.Center

@[expose] public section
open Filter Topology Real
namespace CrossBiased
noncomputable section
variable {F : Filter ℕ} {L r s : ℕ → ℕ} {t : ℕ} {z d : ℝ}

def ratio (L : ℕ → ℕ) (m : ℕ) := √(L m:ℝ)/√(m:ℝ)
def coeff (t : ℕ) := c₀*((t:ℝ)-1)/2
def second (t : ℕ) (d z : ℝ) :=
  (coeff t)^2*(1+z^2)^2 - c₀^2/4*(d+z^2/2)^2
def prodAt (t : ℕ) (L r s : ℕ → ℕ) (m : ℕ) :=
  tail (L m) (leftBias t m) (r m)*tail (L m) (rightBias t m) (s m)

theorem ratio_sq (L : ℕ → ℕ) (m : ℕ) : ratio L m ^ 2 = (L m:ℝ)/m := by
  rw [ratio,div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]

theorem root_top (hl : Tendsto L F atTop) :
    Tendsto (fun m => √(L m:ℝ)) F atTop :=
  tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hl)

theorem first_of_second {P b : ℕ → ℝ} {a β : ℝ}
    (hl : Tendsto L F atTop) (hb : Tendsto b F (𝓝 β))
    (h : Tendsto (fun m => (L m:ℝ)*P m+√(L m:ℝ)*b m) F (𝓝 a)) :
    Tendsto (fun m => √(L m:ℝ)*P m) F (𝓝 (-β)) := by
  have e := (h.div_atTop (root_top hl)).sub hb
  rw [zero_sub] at e
  refine e.congr' ?_
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with m hm
  have hp : 0 < √(L m:ℝ) := by positivity
  rw [div_sub' hp.ne',div_eq_iff hp.ne']
  nlinarith only [congrArg (fun v : ℝ => v*P m) (Real.sq_sqrt (Nat.cast_nonneg (L m)))]

def offset (a D z : ℝ) := ((D-1)/2+z^2*a)*c₀

theorem tail_limit {a D : ℝ} (ha : 0 < a) (hm : Tendsto id F atTop)
    (hl : Tendsto L F atTop) (hz : Tendsto (ratio L) F (𝓝 z))
    (hr : ∀ᶠ m in F, 1 ≤ r m ∧ r m ≤ L m ∧ 2*(r m:ℝ)-L m = D) :
    Tendsto (fun m => (L m:ℝ)*(tail (L m) (1/2-a/m) (r m)-1/2) +
      √(L m:ℝ)*offset a D (ratio L m)) F (𝓝 0) := by
  let K := max |D| ((z^2+1)*(2*a))
  have h := (root_top hl).const_div_atTop (err K)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ h
  have he := (hz.pow 2).eventually (gt_mem_nhds (show z^2 < z^2+1 by linarith))
  have hu := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hm).eventually
    (eventually_ge_atTop (4*a))
  filter_upwards [hr,he,hu,((tendsto_natCast_atTop_atTop (R := ℝ)).comp hl).eventually
    (eventually_ge_atTop (2*K^2))] with m h₁ h₂ h₃ h₄
  change 4*a ≤ (m:ℝ) at h₃
  change 2*K^2 ≤ (L m:ℝ) at h₄
  have mp : 0 < (m:ℝ) := by linarith
  have lp : 0 < L m := h₁.1.trans h₁.2.1
  have ux : (L m:ℝ)*(1-2*(1/2-a/m)) ≤ K := by
    apply le_trans _ (le_max_right ..)
    rw [show (L m:ℝ)*(1-2*(1/2-a/m)) = ratio L m ^2*(2*a) by rw [ratio_sq]; ring]
    exact mul_le_mul_of_nonneg_right h₂.le (by positivity)
  have u := expansion h₁.2.1 h₁.1 (show |2*(r m:ℝ)-L m| ≤ K by
    rw [h₁.2.2]; exact le_max_left ..) (by field_simp; linarith)
    (show 1/2-a/m < 1/2 by linarith [show 0 < a/(m:ℝ) by positivity]) ux h₄
  rw [h₁.2.2] at u
  simp only [offset,ratio_sq]
  rw [le_div_iff₀ (by positivity),←abs_of_nonneg (sqrt_nonneg (L m:ℝ)),←abs_mul]
  -- normalize the two copies of the square root
  simp only [abs_of_nonneg (sqrt_nonneg _)]
  rw [←abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (L m)),←abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (L m))] at u
  convert u using 2
  linear_combination (((D-1)/2+(L m:ℝ)/m*a)*c₀)*Real.sq_sqrt (Nat.cast_nonneg (L m))

theorem offset_lim (a D : ℝ) (hz : Tendsto (ratio L) F (𝓝 z)) :
    Tendsto (fun m => offset a D (ratio L m)) F (𝓝 (offset a D z)) :=
  ((tendsto_const_nhds.add ((hz.pow 2).mul_const a))).mul_const _

theorem product_limit (ht : 2 ≤ t) (hm : Tendsto id F atTop)
    (hl : Tendsto L F atTop) (hz : Tendsto (ratio L) F (𝓝 z))
    (hr : ∀ᶠ m in F, r m ≤ L m ∧ s m ≤ L m ∧ r m+s m = L m+t ∧ (r m:ℝ)-s m = d) :
    Tendsto (fun m => (L m:ℝ)*(prodAt t L r s m-1/4)+
      √(L m:ℝ)*(coeff t*(1+ratio L m^2))) F (𝓝 (second t d z)) := by
  let a := (2*((t:ℝ)-1)+1)/4
  let b := (2*((t:ℝ)-1)-1)/4
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have u := tail_limit (L := L) (r := r) (D := t+d)
    (show 0 < a by unfold a; linarith) hm hl hz (by
      filter_upwards [hr] with m e
      obtain ⟨i,j,k,w⟩ := e
      have h : (r m:ℝ)+s m = L m+t := by exact_mod_cast k
      exact ⟨by omega,i,by linarith⟩)
  have v := tail_limit (L := L) (r := s) (D := t-d)
    (show 0 < b by unfold b; linarith) hm hl hz (by
      filter_upwards [hr] with m e
      obtain ⟨i,j,k,w⟩ := e
      have h : (r m:ℝ)+s m = L m+t := by exact_mod_cast k
      exact ⟨by omega,j,by linarith⟩)
  have up := first_of_second hl (offset_lim a (t+d) hz) u
  have vp := first_of_second hl (offset_lim b (t-d) hz) v
  have h := ((u.add v).div_const 2).add (up.mul vp)
  rw [show (0+0)/2 + -offset a (t+d) z * -offset b (t-d) z = second t d z by
    unfold a b second offset coeff; ring] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  simp only [prodAt,leftBias,rightBias,bias,←div_div,←sub_eq_add_neg,a,b,coeff,offset]
  generalize tail (L m) _ (r m) = P
  generalize tail (L m) _ (s m) = Q
  linear_combination (P-1/2)*(Q-1/2)*Real.sq_sqrt (Nat.cast_nonneg (L m))
end
end CrossBiased
