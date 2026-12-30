module
public import SignBounds.TailEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Two-cell comparison. No trigonometry is needed for the upper bound
on the fraction of energy contributed by the largest cell. -/
@[expose] public noncomputable section
namespace QuadraticSigns.Tail
open Finset
variable {n : ℕ}

/-- The angle estimate for (B) expressed as a tangent inequality on the circle. -/
theorem share_max {x d r : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hxd : x+d ≤ 1)
    (hc : √(1-d) ≤ √(x*r) + √((1-x)*(1-r))) :
    r ≤ share x d := by
  have hx' : 0 ≤ 1-x := by linarith
  have hd' : 0 ≤ 1-d := by linarith
  let L := √x*√r + √(1-x)*√(1-r)
  let T := √(1-x)*√r - √x*√(1-r)
  have hnorm : L^2+T^2 = 1 := by
    unfold L T
    rw [show ∀ a b u v : ℝ, (a*u+b*v)^2 + (b*u-a*v)^2 = (a^2+b^2)*(u^2+v^2)
      by intros; ring, Real.sq_sqrt hx, Real.sq_sqrt hx', Real.sq_sqrt hr,
      Real.sq_sqrt (sub_nonneg.mpr hr')]
    ring
  have hdot : √x*L + √(1-x)*T = √r := by
    unfold L T
    linear_combination √r * Real.sq_sqrt hx + √r * Real.sq_sqrt hx'
  rw [Real.sqrt_mul hx, Real.sqrt_mul hx'] at hc
  change √(1-d) ≤ L at hc
  have ht : T ≤ √d := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hc 2
    rw [Real.sq_sqrt hd'] at h
    by_cases h0 : 0 ≤ T
    · exact (Real.le_sqrt h0 hd).mpr (by linarith)
    · exact le_trans (le_of_not_ge h0) (Real.sqrt_nonneg _)
  have h1 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (show x ≤ 1-d by linarith))
    (sub_nonneg.mpr hc)
  have h2 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (show d ≤ 1-x by linarith))
    (sub_nonneg.mpr ht)
  have h3 : √r ≤ √x*√(1-d)+√(1-x)*√d := by
    linarith only [h1,h2,hdot,hnorm,sq_nonneg (L-√(1-d)),sq_nonneg (T-√d),
      Real.sq_sqrt hd',Real.sq_sqrt hd]
  unfold share
  rw [Real.sqrt_mul hx, Real.sqrt_mul hx', ← Real.sq_sqrt hr] -- only r on the left
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2

theorem cs_ratio {m w q M W Q x d r : ℝ}
    (hq : 0 < Q) (hw : 0 < W) (hx : 0 ≤ x) (hr : 0 ≤ r)
    (hxd : x+d ≤ 1) (hd : 0 ≤ d) (hr' : r ≤ 1)
    (hm : m^2 ≤ q*w) (hm' : (M-m)^2 ≤ (Q-q)*(W-w))
    (h1 : q = x*Q) (h2 : w = r*W) (h3 : M^2 = (1-d)*(Q*W)) :
    r ≤ share x d := by
  have hQW := mul_pos hq hw
  have hQW' := Real.sqrt_pos.mpr hQW
  have hnx : 0 ≤ 1-x := by linarith
  have hnd : 0 ≤ 1-d := by linarith
  have hnr := sub_nonneg.mpr hr'
  have ha : |m| ≤ √(x*r)*√(Q*W) := by
    rw [← Real.sqrt_mul (mul_nonneg hx hr), ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    rw [h1,h2] at hm
    linarith only [hm]
  have hb : |M-m| ≤ √((1-x)*(1-r))*√(Q*W) := by
    rw [← Real.sqrt_mul (mul_nonneg hnx hnr), ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    rw [h1,h2] at hm'
    linarith only [hm']
  apply share_max hx hd hr hr' hxd
  apply le_of_mul_le_mul_right _ hQW'
  rw [← Real.sqrt_mul hnd, ← h3, Real.sqrt_sq_eq_abs, add_mul]
  have hc := abs_add_le m (M-m)
  rw [show m + (M-m) = M by ring] at hc
  exact hc.trans (add_le_add ha hb)

def occup (g : Cube n → ℝ) := avg (fun x => nz (g x))
def energy (g : Cube n → ℝ) := ∑ i, avg (fun x => diff i g x^2)
def mass2 (g : Cube n → ℝ) := avg (fun x => g x^2)

theorem mass2_nonneg (g : Cube n → ℝ) : 0 ≤ mass2 g :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem occup_nonneg (g : Cube n → ℝ) : 0 ≤ occup g := by
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro i _
  unfold nz
  split <;> norm_num

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem cs_rest (g : ι → Cube n → ℝ) (i : ι) :
    ((∑ j, avg (g j))-avg (g i))^2 ≤
      ((∑ j, occup (g j))-occup (g i))*((∑ j, mass2 (g j))-mass2 (g i)) := by
  rw [← sum_erase_eq_sub (mem_univ i), ← sum_erase_eq_sub (mem_univ i),
      ← sum_erase_eq_sub (mem_univ i)]
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => occup_nonneg _)
    (fun _ _ => mass2_nonneg _) (fun _ _ => cs_support _)

/-- Version of (B) for any finite family of equally sized tail cubes.
The energy is divided by the sum of all second moments. -/
theorem compare_cells (g : ι → Cube n → ℝ) (i j : ι)
    (hg : ∀ k x, 0 ≤ g k x)
    (htop : occup (g j) ≤ occup (g i))
    (hrest : ∀ k, k ≠ i → occup (g k) ≤ occup (g j))
    {Q W x d : ℝ}
    (hq : ∑ k, occup (g k) = Q) (hw : ∑ k, mass2 (g k) = W)
    (hQ : 0 < Q) (hW : 0 < W)
    (hd : 0 ≤ d) (hxd : x+d ≤ 1)
    (hx : occup (g i) = x*Q)
    (hm : (∑ k, avg (g k))^2 = (1-d)*(Q*W)) :
    share x d*rate (occup (g i)) + (1-share x d)*rate (occup (g j)) ≤
      (∑ k, energy (g k))/W := by
  let r := mass2 (g i)/W
  have hr : mass2 (g i) = r*W := (div_mul_cancel₀ _ hW.ne').symm
  have hr0 : 0 ≤ r := div_nonneg (mass2_nonneg _) hW.le
  have hri : r ≤ 1 := by
    apply (div_le_iff₀ hW).mpr
    rw [one_mul, ← hw]
    exact single_le_sum (f := fun k => mass2 (g k)) (fun _ _ => mass2_nonneg _) (mem_univ i)
  have hx0 : 0 ≤ x := by
    apply nonneg_of_mul_nonneg_left _ hQ
    rw [← hx]
    exact occup_nonneg _
  have hc := cs_rest g i
  rw [hq,hw] at hc
  have hs := cs_ratio hQ hW hx0 hr0 hxd hd hri (cs_support (g i)) hc hx hr hm
  have ha : rate (occup (g i)) ≤ rate (occup (g j)) :=
    rate_anti htop (support_le _)
  have hb : ∑ k ∈ univ.erase i, rate (occup (g j))*mass2 (g k) ≤
      ∑ k ∈ univ.erase i, energy (g k) := by
    apply sum_le_sum
    intro k hk
    exact (mul_le_mul_of_nonneg_right
      (rate_anti (hrest k (mem_erase.mp hk).1) (support_le _)) (mass2_nonneg _)).trans
      (tail_energy _ (hg k))
  rw [← mul_sum, sum_erase_eq_sub (mem_univ i), sum_erase_eq_sub (mem_univ i), hw, hr] at hb
  have hi : rate (occup (g i))*mass2 (g i) ≤ energy (g i) := tail_energy _ (hg i)
  rw [hr] at hi
  apply (le_div_iff₀ hW).mpr
  linarith only [hb,hi,mul_nonneg (mul_nonneg (sub_nonneg.mpr hs)
    (sub_nonneg.mpr ha)) hW.le]

end QuadraticSigns.Tail
