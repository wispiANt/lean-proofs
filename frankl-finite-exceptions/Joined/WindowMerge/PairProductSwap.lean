module

public import Mathlib.Data.Fintype.Perm
public import Joined.WindowMerge.TiltProduct

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

private theorem hit_sum {ι α : Type*} [DecidableEq α] (T : Finset ι)
    (a : ι → α) (ha : Function.Injective a) (i : α) :
    (∑ z ∈ T, if a z = i then (1:ℝ) else 0) = if i ∈ T.image a then 1 else 0 := by
  rw [← Finset.sum_ite_eq' (T.image a) i (fun _ => (1:ℝ)), Finset.sum_image ha.injOn]

/-- Transpose any two labels of a disjoint list of ordered pairs.
The cross-list estimate counts the two endpoints even for a reversal. -/
theorem pair_product_label_swap {ι α : Type*} [DecidableEq α]
    (T : Finset ι) (a b : ι → α) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ x y, a x ≠ b y) (v : α → ℝ) (c u : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ 1/64) (hclip : ∀ i j, |c*(v i-v j)| ≤ u) (i j : α) :
    let f (g : α → α) := ∏ z ∈ T, (1+c*(v (g (a z))-v (g (b z))))
    let q := c*(v i-v j)
    let A := T.image a
    let B := T.image b
    let m := (if i ∈ A then (1:ℝ) else 0)+(if j ∈ B then (1:ℝ) else 0)
    (1-8*u)*f id ≤ f (Equiv.swap i j) ∧ f (Equiv.swap i j) ≤ (1+8*u)*f id ∧
      (j ∉ A → i ∉ B →
        |f (Equiv.swap i j)-f id*(1-q*m)| ≤ f id*(10*u*|q|)*m) := by
  intro f q A B m
  let hit (x y : α) : ℝ := if x=y then 1 else 0
  let H (x : α) := if x ∈ A then (1:ℝ) else 0
  let G (x : α) := if x ∈ B then (1:ℝ) else 0
  have hsum (x : α) : H x+G x ≤ 1 := by
    unfold H G
    split_ifs with hx hy
    · obtain ⟨z,_,hz⟩ := Finset.mem_image.mp hx
      obtain ⟨w,_,hw⟩ := Finset.mem_image.mp hy
      exact (hab z w (hz.trans hw.symm)).elim
    all_goals norm_num
  have hA x : (∑ z ∈ T, hit (a z) x) = H x := hit_sum T a ha x
  have hB x : (∑ z ∈ T, hit (b z) x) = G x := hit_sum T b hb x
  let x z := c*(v (a z)-v (b z))
  let d z := q*((hit (a z) i-hit (a z) j)-(hit (b z) i-hit (b z) j))
  let D := ∑ z ∈ T, |d z|
  have hd₀ : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hh (y : α) : c*v (Equiv.swap i j y) = c*v y-q*(hit y i-hit y j) := by
    by_cases hy : y = i
    · subst y
      by_cases he : i = j
      · subst j; simp [q]
      · simp [hit,he,q]; ring
    by_cases hz : y = j
    · subst y
      simp [hit,hy,q]
      ring
    simp [Equiv.swap_apply_of_ne_of_ne hy hz,hit,hy,hz]
  have hnew : (∏ z ∈ T, (1+x z-d z)) = f (Equiv.swap i j) := by
    refine Finset.prod_congr rfl fun z _ => ?_
    rw [mul_sub,hh,hh]
    unfold x d
    ring
  have hq : |q| ≤ u := hclip _ _
  have hD : D ≤ 2*|q| := by
    calc
      _ ≤ ∑ z ∈ T, |q| *((hit (a z) i+hit (a z) j)+(hit (b z) i+hit (b z) j)) := by
        refine Finset.sum_le_sum fun z _ => ?_
        unfold d
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have he (p r : α) : 0 ≤ hit p r := by unfold hit; split <;> norm_num
        rw [abs_le]
        constructor <;> linarith [he (a z) i,he (a z) j,he (b z) i,he (b z) j]
      _ ≤ _ := by
        simp only [← Finset.mul_sum,Finset.sum_add_distrib,hA,hB]
        rw [mul_comm (2:ℝ)]
        exact mul_le_mul_of_nonneg_left (by linarith [hsum i,hsum j]) (abs_nonneg _)
  have hpos : 0 < f id := by
    refine Finset.prod_pos fun z _ => ?_
    change 0 < 1+x z
    linarith [(abs_le.mp (show |x z| ≤ u from hclip _ _)).1]
  have hsmall : D ≤ 1/4 := by linarith
  obtain ⟨h₁,h₂⟩ := tilt_product_expansion T x d u hu (by linarith) (fun z _ => hclip _ _) hsmall
  rw [hnew] at h₁ h₂
  change |f (Equiv.swap i j)/f id-1| ≤ 4*D at h₁
  have hr := abs_le.mp (h₁.trans (by linarith : 4*D ≤ 8*u))
  refine ⟨(le_div_iff₀ hpos).mp (by linarith only [hr]),
    (div_le_iff₀ hpos).mp (by linarith only [hr]), ?_⟩
  intro hj hi
  have hd z (hz : z ∈ T) : d z = q*(hit (a z) i+hit (b z) j) := by
    have ha' : a z ≠ j := fun eq => hj (Finset.mem_image.mpr ⟨z,hz,eq⟩)
    have hb' : b z ≠ i := fun eq => hi (Finset.mem_image.mpr ⟨z,hz,eq⟩)
    simp [d,hit,ha',hb',sub_neg_eq_add]
  have hds : (∑ z ∈ T, d z) = q*m := by
    rw [Finset.sum_congr rfl hd,← Finset.mul_sum,Finset.sum_add_distrib,hA,hB]
  have hdabs : D = |q| *m := by
    have he z (hz : z ∈ T) : |d z| = |q| *(hit (a z) i+hit (b z) j) := by
      rw [hd z hz,abs_mul,abs_of_nonneg (a := hit (a z) i+hit (b z) j)]
      unfold hit
      split_ifs <;> norm_num
    unfold D
    rw [Finset.sum_congr rfl he,← Finset.mul_sum,Finset.sum_add_distrib,hA,hB]
  rw [hds] at h₂
  have hbd : |f (Equiv.swap i j)/f id-(1-q*m)| ≤ 10*u*D := by
    refine h₂.trans ?_
    change 2*u*D+4*D^2 ≤ _
    nlinarith only [mul_le_mul_of_nonneg_right (by linarith : D ≤ 2*u) hd₀]
  rw [div_sub' hpos.ne', abs_div,abs_of_pos hpos] at hbd
  rw [hdabs] at hbd
  exact ((div_le_iff₀ hpos).mp hbd).trans_eq (by ring)

end
end WindowMerge
