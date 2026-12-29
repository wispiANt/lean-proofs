module

public import GeneralPosition.Mass

@[expose] public section

open Finset
namespace Cascade.Two
noncomputable section

-- The coefficient 7 includes the seven units charged to each rank ≥ 8.
def bonus (u v : ℝ) := 16*u^2+24*v^2

structure Roots (l x : ℕ → ℝ) (u v : ℝ) : Prop where
  nn : ∀ i, 0 ≤ x i
  own : ∀ i : ℕ, 1 ≤ i → i ≤ 6 → (i:ℝ)*l i ≤ x i
  eq : ∀ i, 1 ≤ i → i ≤ 6 →
    x i ^2 = i * (bonus u v + ∑ j ∈ Icc i 6, l j*x j)

variable {l x : ℕ → ℝ} {u v V : ℝ}

theorem split_sum (w : ℕ → ℝ) {i : ℕ} (hi : i ≤ 6) :
    ∑ j ∈ Icc i 6, w j = w i + ∑ j ∈ Icc (i+1) 6, w j := by
  have he : Icc i 6 = insert i (Icc (i+1) 6) := by ext; simp; omega
  rw [he,sum_insert (by simp)]

theorem roots (hl : ∀ i, 0 ≤ l i) (u v : ℝ) : ∃ x, Roots l x u v := by
  classical
  let P := fun m : ℕ => ∃ x : ℕ → ℝ, (∀ i, 0 ≤ x i) ∧
    ∀ i, m ≤ i → i ≤ 6 → (i:ℝ)*l i ≤ x i ∧
      x i^2 = i*(bonus u v + ∑ j ∈ Icc i 6, l j*x j)
  suffices P 1 by
    obtain ⟨x,h,hx⟩ := this
    exact ⟨x,h,fun i hi hj => (hx i hi hj).1,fun i hi hj => (hx i hi hj).2⟩
  apply Nat.decreasingInduction' (motive := P) (n := 7) _ (by omega)
  · exact ⟨fun _ => 0,fun _ => le_rfl,by intro i hi hj; omega⟩
  intro i hi _ ih
  obtain ⟨x,hn,hx⟩ := ih
  let a := (i:ℝ)*l i
  let b := (i:ℝ)*(bonus u v + ∑ j ∈ Icc (i+1) 6, l j*x j)
  have ha : 0 ≤ a := mul_nonneg (by positivity) (hl i)
  have hb : 0 ≤ b := mul_nonneg (by positivity) (add_nonneg (by unfold bonus; positivity)
    (sum_nonneg fun j _ => mul_nonneg (hl j) (hn j)))
  let y := (a + Real.sqrt (a^2+4*b))/2
  have hy : a ≤ y := by
    have h := Real.sqrt_le_sqrt (show a^2 ≤ a^2+4*b by linarith)
    rw [Real.sqrt_sq ha] at h
    unfold y
    linarith
  let w := Function.update x i y
  have hw {j} (hj : i < j) : ∑ t ∈ Icc j 6, l t*w t = ∑ t ∈ Icc j 6, l t*x t := by
    apply sum_congr rfl
    intro t ht
    rw [show w t = x t from Function.update_of_ne
      (ne_of_gt (hj.trans_le (mem_Icc.mp ht).1)) _ _]
  refine ⟨w,?_,?_⟩
  · intro j
    by_cases h : j = i <;> simp [w,h,hn,ha.trans hy]
  intro j hj hj'
  rcases hj.eq_or_lt with rfl|hj
  · rw [split_sum _ hj',hw (Nat.lt_succ_self _),show w i = y from Function.update_self ..]
    refine ⟨hy,?_⟩
    have he : y^2 = a*y+b := by
      unfold y
      nlinarith [Real.sq_sqrt (show 0 ≤ a^2+4*b by positivity)]
    rw [he]
    unfold a b
    ring
  rw [hw hj,show w j = x j from Function.update_of_ne hj.ne' _ _]
  exact hx j hj hj'

def Bound (l x : ℕ → ℝ) (u v V : ℝ) (i : ℕ) (a b : ℝ) :=
  (∑ j ∈ Icc i 6, (j:ℝ)*l j) + 7*(u+v) ≤ a*x i+b*V

theorem base (h : Roots l x u v) : Bound l x u v V 6 (1+49/24*(1/16+1/24)) 0 := by
  have he := h.eq 6 (by decide) le_rfl
  have ho := h.own 6 (by decide) le_rfl
  have hn := h.nn 6
  simp [Bound,bonus] at he ho ⊢
  by_cases hz : x 6 = 0
  · rw [hz] at he
    have hu : u = 0 := by nlinarith [sq_nonneg v]
    have hv : v = 0 := by nlinarith [sq_nonneg u]
    rw [hu,hv]
    linarith
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hn (Ne.symm hz))
  linarith only [he,sq_nonneg (192*u-7*x 6),sq_nonneg (288*v-7*x 6)]

theorem step {a b A B : ℝ} {i : ℕ} (h : Roots l x u v)
    (hm : ∀ j, 1 ≤ j → j ≤ 6 → x j ≤ V)
    (hh : Bound l x u v V (i+1) a b) (hi : 1 ≤ i) (hq : i+1 ≤ 6) (hB : b ≤ B)
    (hs : (a+b-B)^2 ≤ 4*((i:ℝ)/(i+1))*(A-1)) : Bound l x u v V i A B := by
  let e : ℝ := (i:ℝ)/(i+1)
  have he : 0 < e := by unfold e; positivity
  have hl := mul_le_mul_of_nonneg_left (hm (i+1) (by omega) hq) (sub_nonneg.mpr hB)
  have hb : (i:ℝ)*l i + (a+b-B)*x (i+1) ≤ A*x i := by
    have hz : x i^2 = (i:ℝ)*l i*x i + e*x (i+1)^2 := by
      rw [h.eq i hi (by omega),split_sum _ (by omega),h.eq (i+1) (by omega) hq]
      push_cast
      unfold e
      field_simp
      ring
    by_cases h0 : x i = 0
    · rw [h0] at hz
      have h1 : x (i+1) = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp
        (show e * x (i+1)^2 = 0 by linarith)).resolve_left he.ne')
      rw [h1,h0]
      simpa [h0] using h.own i hi (by omega)
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (h.nn _) (Ne.symm h0))
    apply le_of_mul_le_mul_left _ (show 0 < 4*e by positivity)
    have ht := mul_le_mul_of_nonneg_right hs (sq_nonneg (x i))
    change _ ≤ 4 * e * _ * _ at ht
    linarith only [ht,congrArg (fun z => (4*e)*z) hz,
      sq_nonneg ((a+b-B)*x i-2*e*x (i+1))]
  unfold Bound at hh ⊢
  rw [split_sum _ (by omega)]
  linarith only [hh,hl,hb]

theorem mass (h : Roots l x u v) (hm : ∀ j, 1 ≤ j → j ≤ 6 → x j ≤ V) :
    (∑ j ∈ Icc (1 : ℕ) 6, (j:ℝ)*l j) + 7*(u+v) ≤ 2.733*V := by
  have h5 : Bound l x u v V 5 1.4412 0 := by
    apply step (i := 5) h hm (base h) <;> norm_num
  have h4 : Bound l x u v V 4 1.6492 0 := by
    apply step (i := 4) h hm h5 <;> norm_num
  have h3 : Bound l x u v V 3 1.75 0.1492 := by
    apply step (i := 3) h hm h4 <;> norm_num
  have h2 : Bound l x u v V 2 (5/3) 0.566 := by
    apply step (i := 2) h hm h3 <;> norm_num
  have h1 : Bound l x u v V 1 1.5 1.233 := by
    apply step (i := 1) h hm h2 <;> norm_num
  unfold Bound at h1
  linarith only [h1,hm 1 le_rfl (by decide)]

end
end Cascade.Two
