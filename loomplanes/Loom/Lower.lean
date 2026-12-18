module
public import Loom.Defs

public section
namespace Loom
open Finset

/-- Lower bound (3) for the ordered pair moment. The equality statement allows
isolated points in the ambient type. -/
theorem lower_moment {V : Type} [Fintype V] {r m D : ℝ} (a : V → ℝ) (M : V → V → ℝ)
    (hr : 0 < r) (hm : 0 ≤ m) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, a x ≤ 1)
    (hs : ∑ x, a x = r^2-r+1) (hd : ∑ x, a x*(1-a x) = D)
    (hn : ∀ x y, 0 ≤ M x y) (hsym : ∀ x y, M x y = M y x)
    (hdiag : ∀ x, M x x = 0) (hrow : ∀ x, ∑ y, M x y = m*(r-1)*a x) :
    let K := m^2*(r-1+1/r)*(r-1)
    let E := ∑ x, ∑ y, M x y ^ 2
    K-m^2*(2-2/r+(1+D)/r^2)*D ≤ E ∧
      (D=0 → E ≤ K → ∀ x y, x ≠ y → M x y = m/r*a x*a y) := by
  classical
  intro K E
  let N := r^2-r+1
  let c := m/r
  have hc : 0 ≤ c := div_nonneg hm hr.le
  have h2 : ∑ x, a x ^ 2 = N-D := by
    simp only [mul_sub, mul_one, ← sq, sum_sub_distrib, hs] at hd
    unfold N
    linarith only [hd]
  have h4 : N - 3*D ≤ ∑ x, a x ^ 4 := by
    rw [← hd, show N = ∑ x, a x from hs.symm, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun x _ => ?_
    have h := mul_nonneg (ha x) (sq_nonneg (1-a x))
    linarith only [mul_nonneg h (show 0 ≤ 2+a x by linarith [ha x])]
  have rows : ∑ x, ∑ y, M x y * a x = m*(r-1)*(N-D) := by
    rw [← h2, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul, hrow]
    ring
  have cols : ∑ x, ∑ y, M x y * a y = m*(r-1)*(N-D) := by
    rw [sum_comm]
    simpa only [hsym] using rows
  have tot : ∑ x, ∑ y, M x y = m*(r-1)*N := by
    simp_rw [hrow]
    rw [← mul_sum, hs]
  let R (x y : V) := if x = y then (0 : ℝ) else (M x y - c*a x*a y)^2
  have pos : ∀ x y, 0 ≤ R x y := by
    intro x y
    unfold R
    split <;> positivity
  have pt (x y : V) :
      R x y ≤ M x y ^ 2 - 2*c*(M x y*a x + M x y*a y - M x y) +
        c^2*(a x^2*a y^2 - if x = y then a y^4 else 0) := by
    by_cases h : x = y
    · subst y
      simp [R, hdiag]
      exact le_of_eq (by ring)
    simp only [R, ite_eq_right h, sub_zero]
    linarith only [mul_nonneg (mul_nonneg hc (hn x y))
      (mul_nonneg (sub_nonneg.mpr (hb x)) (sub_nonneg.mpr (hb y)))]
  have agg := sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := univ) fun y _ => pt x y
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ,
    ite_true] at agg
  have upper : ∑ x, ∑ y, R x y ≤ E - (K-m^2*(2-2/r+(1+D)/r^2)*D) := by
    refine agg.trans ?_
    rw [rows, cols, tot, ← sum_mul, h2]
    unfold E K
    have h4' := mul_le_mul_of_nonneg_left h4 (sq_nonneg c)
    unfold c N at h4' ⊢
    field_simp at h4' ⊢
    linarith only [h4']
  have lower : 0 ≤ ∑ x, ∑ y, R x y := sum_nonneg fun x _ => sum_nonneg fun y _ => pos x y
  refine ⟨sub_nonneg.mp (lower.trans upper), ?_⟩
  intro hz he x y hxy
  have eq : ∑ x, ∑ y, R x y = 0 := le_antisymm (upper.trans (by simpa [hz] using sub_nonpos.mpr he)) lower
  have ex := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => pos i j).mp eq x (mem_univ _)
  have ey := (sum_eq_zero_iff_of_nonneg fun j _ => pos x j).mp ex y (mem_univ _)
  simpa [R, hxy, c, sub_eq_zero] using ey

/-- Pairwise lower bounds on the scalar products control the defect of the mean
load even when the loads of the individual families differ. -/
theorem mean_defect {V : Type} [Fintype V] {m : ℕ} {t r : ℝ}
    (x : Fin m → V → ℝ) (a : V → ℝ) (hm : 2 ≤ m)
    (hmean : ∀ v, ∑ i, x i v = m * a v)
    (htotal : ∑ v, a v = r * t)
    (hcross : ∀ i j, i ≠ j → t^2 ≤ ∑ v, x i v*x j v) :
    ∑ v, a v*(1-a v) ≤ t*(r-t) := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast show 1 < m by omega
  have row (i : Fin m) :
      m*t^2 + (∑ v, x i v^2) - t^2 ≤ ∑ v, x i v * (m*a v) := by
    have aux (j : Fin m) :
        t^2 + (if i = j then (∑ v, x i v^2) - t^2 else 0) ≤ ∑ v, x i v*x j v := by
      by_cases h : i = j
      · subst j
        simp [← sq]
      simpa [h] using hcross i j h
    have b := sum_le_sum (s := univ) fun j _ => aux j
    rw [sum_add_distrib, sum_ite_eq, sum_comm] at b
    simpa [← mul_sum, hmean, ← add_sub_assoc] using b
  have diag (v : V) : m*a v^2 ≤ ∑ i, x i v^2 := by
    have b := sum_nonneg (s := univ) fun i _ => sq_nonneg (x i v - a v)
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hmean,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at b
    linarith only [b]
  have d := sum_le_sum (s := univ) fun v _ => diag v
  rw [← mul_sum, sum_comm] at d
  have b := sum_le_sum (s := univ) fun i _ => row i
  rw [sum_sub_distrib, sum_add_distrib, sum_comm (f := fun i v => x i v * (m*a v))] at b
  simp only [← sum_mul, hmean, ← sq, mul_pow, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at b
  have sqbound : t^2 ≤ ∑ v, a v ^ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ)*(m-1) from
      mul_pos (by linarith) (sub_pos.mpr hm'))
    linarith only [d,b]
  simp only [mul_sub, mul_one, ← sq, sum_sub_distrib, htotal]
  linarith only [sqbound]

/-- The two exact-edge estimates (2). Here b is the load of the exact
edges and B is their weight multiplied by the common opposite deficit. -/
theorem exact_defect {V : Type} [Fintype V] {m : ℕ} {r : ℝ}
    (x b : Fin m → V → ℝ) (a : V → ℝ) (B : Fin m → ℝ) (hr : 2 ≤ r)
    (hmean : ∀ v, ∑ i, x i v = m * a v)
    (hlo : ∀ v, (∀ i, 1 ≤ r*x i v) ∨ (∀ i, x i v = 0)) (hhi : ∀ i v, x i v ≤ 1)
    (hb : ∀ i v, 0 ≤ b i v) (hle : ∀ i v, b i v ≤ x i v)
    (hstar : ∀ v, ∑ i, b i v ≤ r-2)
    (hex : ∀ i j, i ≠ j → ∑ v, b i v*(1-x j v) = B i) :
    let S := ∑ i, ∑ v, x i v*(1-x i v)
    let D := ∑ v, a v*(1-a v)
    ((m : ℝ)-1)*(∑ i, B i) ≤ (m : ℝ)^2*D-S ∧
    ((m : ℝ)-1)*(∑ i, B i) ≤ r*(r-2)*S := by
  intro S D
  let C (v : V) (i j : Fin m) := if i = j then 0 else b i v*(1-x j v)
  have wt : ((m : ℝ)-1)*(∑ i, B i) = ∑ v, ∑ i, ∑ j, C v i j := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    have pair (j : Fin m) : ∑ v, C v i j = B i - if i = j then B i else 0 := by
      by_cases h : i = j
      · simp [C, h]
      simp [C,h,hex i j h]
    simp_rw [pair]
    rw [sum_sub_distrib, sum_ite_eq]
    simp [sub_mul]
  have first (v : V) : ∑ i, ∑ j, C v i j ≤
      (m : ℝ)^2*(a v*(1-a v)) - ∑ i, x i v*(1-x i v) := by
    have pair (i j : Fin m) :
        C v i j ≤ x i v*(1-x j v) - if i = j then x i v*(1-x i v) else 0 := by
      by_cases h : i = j
      · simp [C,h]
      simpa [C,h] using mul_le_mul_of_nonneg_right (hle i v) (sub_nonneg.mpr (hhi j v))
    have aux := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => pair i j
    simp only [sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum,
      ← sum_mul, hmean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at aux
    linarith only [aux]
  have second (v : V) : ∑ i, ∑ j, C v i j ≤
      r*(r-2)*∑ j, x j v*(1-x j v) := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rcases hlo v with hv | hv
    case inr =>
      have hz (i : Fin m) : b i v = 0 := le_antisymm ((hle i v).trans_eq (hv i)) (hb i v)
      simp [C, hz, hv]
    have h := sub_nonneg.mpr (hhi j v)
    calc
      ∑ i, C v i j ≤ ∑ i, b i v*(1-x j v) := by
        refine sum_le_sum fun i _ => ?_
        unfold C
        split
        · exact mul_nonneg (hb i v) h
        exact le_rfl
      _ = (∑ i, b i v)*(1-x j v) := (sum_mul _ _ _).symm
      _ ≤ (r-2)*(1-x j v) := mul_le_mul_of_nonneg_right (hstar v) h
      _ ≤ r*(r-2)*(x j v*(1-x j v)) := by
        linarith only [mul_le_mul_of_nonneg_right (hv j)
          (mul_nonneg (sub_nonneg.mpr hr) h)]
  unfold S D
  rw [wt, sum_comm (f := fun i v => x i v*(1-x i v)), mul_sum, ← sum_sub_distrib, mul_sum]
  exact ⟨sum_le_sum fun v _ => first v, sum_le_sum fun v _ => second v⟩

end Loom
