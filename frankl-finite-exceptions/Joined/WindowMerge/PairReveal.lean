module

public import Mathlib.Tactic.FieldSimp
public import Joined.WindowMerge.DisjointPairMoment
public import Joined.WindowMerge.OrientationExponential

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- The mean of an ordered distinct pair in a finite population. The pair
kernel is taken to vanish on the diagonal. -/
def pairPopulationMean {α : Type*} (U : Finset α) (f : α → α → ℝ) : ℝ :=
  (∑ i ∈ U, ∑ j ∈ U, f i j) / ((U.card : ℝ)*((U.card : ℝ)-1))

private theorem pair_mean_after_removal {α : Type*} [DecidableEq α]
    (U : Finset α) (f : α → α → ℝ) (hf : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 0)
    {x y : α} (hx : x ∈ U) (hy : y ∈ U.erase x) :
    pairPopulationMean ((U.erase x).erase y) f =
    let n := (U.card : ℝ)
    (n*(n-1)*pairPopulationMean U f - 2*(∑ z ∈ U, f x z) -
      2*(∑ z ∈ U, f y z) + 2*f x y) / ((n-2)*(n-3)) := by
  have hsym := hf y x
  have hcard := Finset.card_erase_add_one hx
  have hcard' := Finset.card_erase_add_one hy
  have hn : 2 ≤ U.card := by omega
  have hn' : (2 : ℝ) ≤ U.card := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (U.card : ℝ)*((U.card : ℝ)-1) := mul_pos (by linarith) (by linarith)
  have hb : (((U.erase x).erase y).card : ℝ) = (U.card : ℝ)-2 := by
    have h : (((U.erase x).erase y).card : ℝ)+1 = (U.erase x).card := by exact_mod_cast hcard'
    have h' : ((U.erase x).card : ℝ)+1 = U.card := by exact_mod_cast hcard
    linarith
  have hrow := Finset.sum_erase_add U (f y) hx
  dsimp only [pairPopulationMean]
  rw [pair_sum_erase f hf hd _ hy, pair_sum_erase f hf hd _ hx, hb]
  congr 1
  · rw [← mul_div_assoc, mul_div_cancel_left₀ _ hpos.ne']
    linarith
  · ring

set_option maxHeartbeats 600000 in
/-- One increment of the conditional expected total of a sample of
disjoint pairs is controlled by the revealed entry and its two row means. -/
theorem pair_reveal_absolute_bound {α : Type*} [DecidableEq α]
    (U : Finset α) (f : α → α → ℝ) (hf : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 0)
    (hU : 6 ≤ U.card) (m : ℝ) (hm : 0 ≤ m) (hm' : 2*m ≤ U.card)
    (hpos : ∀ i j, 0 ≤ f i j) {x y : α} (hx : x ∈ U) (hy : y ∈ U.erase x) :
    let q := pairPopulationMean U f
    let n := (U.card : ℝ)
    |f x y - q + m*(pairPopulationMean ((U.erase x).erase y) f - q)| ≤
      2*f x y + 7*q + 3*((∑ z ∈ U, f x z)+(∑ z ∈ U, f y z))/n := by
  dsimp only
  let n : ℝ := U.card
  let q := pairPopulationMean U f
  let X := ∑ z ∈ U, f x z
  let Y := ∑ z ∈ U, f y z
  let g := f x y
  let D := (n-2)*(n-3)
  change |g-q+m*(pairPopulationMean ((U.erase x).erase y) f-q)| ≤
    2*g+7*q+3*(X+Y)/n
  have hn : 6 ≤ n := by
    dsimp [n]
    exact_mod_cast hU
  have hn0 : 0 < n := by linarith
  have hD : 0 < D := mul_pos (by linarith) (by linarith)
  have hq : 0 ≤ q := div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hpos i j)
    (mul_nonneg hn0.le (by linarith))
  have hX : 0 ≤ X := Finset.sum_nonneg fun i _ => hpos x i
  have hY : 0 ≤ Y := Finset.sum_nonneg fun i _ => hpos y i
  have hg : 0 ≤ g := hpos x y
  have hratio : m/D ≤ 3/(2*n) := by
    apply (div_le_div_iff₀ hD (by positivity)).mpr
    have hquad : n^2 ≤ 3*D := by
      dsimp [D]
      nlinarith [mul_nonneg (show 0 ≤ n-6 by linarith) (show 0 ≤ 2*n-3 by linarith)]
    have hmain := mul_le_mul_of_nonneg_right (show 2*m ≤ n from hm') hn0.le
    nlinarith
  have hexact : pairPopulationMean ((U.erase x).erase y) f-q =
      ((4*n-6)*q-2*(X+Y)+2*g)/D := by
    rw [pair_mean_after_removal U f hf hd hx hy]
    change (n*(n-1)*q - 2*X - 2*Y + 2*g)/D - q = _
    dsimp only [D]
    field_simp [show n-2 ≠ 0 by linarith, show n-3 ≠ 0 by linarith]
    <;> ring
  have ht : |(4*n-6)*q - 2*(X+Y)+2*g| ≤ 4*n*q + 2*(X+Y)+2*g := by
    have h4 : 0 ≤ (4*n-6)*q := mul_nonneg (by linarith) hq
    have hR : 0 ≤ 2*(X+Y) := by positivity
    have hG : 0 ≤ 2*g := by positivity
    have ht' : |(4*n-6)*q-2*(X+Y)| ≤ |(4*n-6)*q| + |2*(X+Y)| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le ((4*n-6)*q) (-(2*(X+Y)))
    have h := (abs_add_le ((4*n-6)*q - 2*(X+Y)) (2*g)).trans
      (add_le_add ht' (le_refl |2*g|))
    rw [abs_of_nonneg h4, abs_of_nonneg hR, abs_of_nonneg hG] at h
    refine h.trans ?_
    linarith only [mul_nonneg (show (0 : ℝ) ≤ 6 by norm_num) hq]

  have hfirst : |g-q| ≤ g+q := by
    simpa only [sub_eq_add_neg, abs_neg, abs_of_nonneg hg, abs_of_nonneg hq] using abs_add_le g (-q)
  rw [hexact, ← mul_div_assoc, mul_div_right_comm]
  calc
    _ ≤ |g-q| + |(m/D)*((4*n-6)*q-2*(X+Y)+2*g)| := abs_add_le _ _
    _ ≤ (g+q)+(3/(2*n))*(4*n*q+2*(X+Y)+2*g) := by
      apply add_le_add hfirst
      rw [abs_mul, abs_of_nonneg (div_nonneg hm hD.le)]
      exact mul_le_mul hratio ht (abs_nonneg _) (by positivity)
    _ = g+7*q+3*(X+Y)/n+(3/n)*g := by field_simp; ring
    _ ≤ _ := by
      have h : 3/n ≤ 1 := (div_le_iff₀ hn0).2 (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right h hg]

private theorem sum_distinct_pairs_comm {α : Type*} [DecidableEq α]
    (U : Finset α) (g : α → α → ℝ) :
    (∑ i ∈ U, ∑ j ∈ U.erase i, g i j) = ∑ i ∈ U, ∑ j ∈ U.erase i, g j i := by
  have herase (i : α) (f : α → ℝ) :
      (∑ j ∈ U.erase i, f j) = ∑ j ∈ U, if j = i then 0 else f j := by
    have h : U.erase i = U.filter (fun j => j ≠ i) := by ext j; simp [and_comm]
    rw [h, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i <;> simp [hj]
  simp_rw [herase]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    by_cases h : i = j
    · subst j; rfl
    · simp [h, Ne.symm h]

private theorem sum_pair_row {α : Type*} [DecidableEq α]
    (U : Finset α) (f : α → α → ℝ) :
    (∑ i ∈ U, ∑ _j ∈ U.erase i, ∑ z ∈ U, f i z) =
      ((U.card : ℝ)-1)*(∑ i ∈ U, ∑ z ∈ U, f i z) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  have h : ((U.erase i).card : ℝ)+1 = U.card := by exact_mod_cast Finset.card_erase_add_one hi
  linarith

/-- The pair reveal increment has mean zero when the next pair is chosen
uniformly from the ordered distinct pairs in the remaining population. -/
theorem pair_reveal_sum_zero {α : Type*} [DecidableEq α]
    (U : Finset α) (f : α → α → ℝ) (hf : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 0)
    (hU : 4 ≤ U.card) (m : ℝ) :
    let q := pairPopulationMean U f
    (∑ i ∈ U, ∑ j ∈ U.erase i,
      (f i j-q + m*(pairPopulationMean ((U.erase i).erase j) f-q))) = 0 := by
  dsimp only
  let H := ∑ i ∈ U, ∑ j ∈ U, f i j
  let n : ℝ := U.card
  let q := pairPopulationMean U f
  let row (i : α) := ∑ j ∈ U, f i j
  have hn : 4 ≤ n := by dsimp [n]; exact_mod_cast hU
  have hnn : 0 < n*(n-1) := mul_pos (by linarith) (by linarith)
  have hnn' : 0 < (n-2)*(n-3) := mul_pos (by linarith) (by linarith)
  have hq : n*(n-1)*q = H := by
    dsimp only [q, H, pairPopulationMean]
    change n*(n-1)*(_/(n*(n-1))) = _
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hnn.ne']
  have hf' : (∑ i ∈ U, ∑ j ∈ U.erase i, f i j) = H := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_erase_add U (f i) hi, hd, add_zero]
  have hconst (c : ℝ) : (∑ i ∈ U, ∑ _j ∈ U.erase i, c) = n*(n-1)*c := by
    have h (i : α) (hi : i ∈ U) : ((U.erase i).card : ℝ) = n-1 := by
      have h' : ((U.erase i).card : ℝ)+1 = n := by
        dsimp [n]
        exact_mod_cast Finset.card_erase_add_one hi
      linarith
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun i hi => by rw [h i hi])]
    simp [n, mul_assoc]
  have hrow : (∑ i ∈ U, ∑ _j ∈ U.erase i, row i) = (n-1)*H := sum_pair_row U f
  have hcol : (∑ i ∈ U, ∑ j ∈ U.erase i, row j) = (n-1)*H := by
    rw [sum_distinct_pairs_comm U (fun _ j => row j), hrow]
  have hnext : (∑ i ∈ U, ∑ j ∈ U.erase i,
      pairPopulationMean ((U.erase i).erase j) f) = H := by
    calc
      _ = (∑ i ∈ U, ∑ j ∈ U.erase i,
          (H - 2*row i - 2*row j + 2*f i j))/((n-2)*(n-3)) := by
        simp only [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        rw [pair_mean_after_removal U f hf hd hi hj]
        change (n*(n-1)*q - 2*row i - 2*row j + 2*f i j)/_ = _
        rw [hq]
      _ = H := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hconst, hrow, hcol, hf']
        apply (div_eq_iff hnn'.ne').2
        ring
  change (∑ i ∈ U, ∑ j ∈ U.erase i,
      (f i j-q + m*(pairPopulationMean ((U.erase i).erase j) f-q))) = 0
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hf', hconst, hnext, hq]
  ring

/-- The conditional MGF of a reveal increment. The linear term vanishes
and the quadratic term pays the current mean of the pair kernel. -/
theorem pair_reveal_exp_bound {α : Type*} [DecidableEq α]
    (U : Finset α) (f : α → α → ℝ) (hf : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 0)
    (hU : 6 ≤ U.card) (m B θ : ℝ) (hm : 0 ≤ m) (hm' : 2*m ≤ U.card)
    (hfB : ∀ i j, 0 ≤ f i j ∧ f i j ≤ B) (hθ : |θ| *(15*B) ≤ 1) :
    let q := pairPopulationMean U f
    let n : ℝ := U.card
    (∑ i ∈ U, ∑ j ∈ U.erase i,
      Real.exp (θ*(f i j-q+m*(pairPopulationMean ((U.erase i).erase j) f-q)))) /
      (n*(n-1)) ≤ Real.exp (225*θ^2*B*q) := by
  dsimp only
  let n : ℝ := U.card
  let c := n*(n-1)
  let q := pairPopulationMean U f
  let row (i : α) := ∑ j ∈ U, f i j
  let D (i j : α) := f i j-q+m*(pairPopulationMean ((U.erase i).erase j) f-q)
  let A (i j : α) := 2*f i j+7*q+3*(row i+row j)/n
  have hn : 6 ≤ n := by dsimp [n]; exact_mod_cast hU
  have hn0 : 0 < n := by linarith
  have hc : 0 < c := mul_pos hn0 (by linarith)
  have hq0 : 0 ≤ q := div_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => (hfB i j).1) hc.le
  have hf' : (∑ i ∈ U, ∑ j ∈ U.erase i, f i j) = c*q := by
    rw [show c*q = ∑ i ∈ U, ∑ j ∈ U, f i j by
      change c*((∑ i ∈ U, ∑ j ∈ U, f i j)/c) = _
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hc.ne']]
    exact Finset.sum_congr rfl fun i hi => by
      rw [← Finset.sum_erase_add U (f i) hi, hd, add_zero]
  have hconst (b : ℝ) : (∑ i ∈ U, ∑ _j ∈ U.erase i, b) = c*b := by
    have h (i : α) (hi : i ∈ U) : ((U.erase i).card : ℝ) = n-1 := by
      have h' : ((U.erase i).card : ℝ)+1 = n := by
        dsimp [n]
        exact_mod_cast Finset.card_erase_add_one hi
      linarith
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun i hi => by rw [h i hi])]
    simp [c, n, mul_assoc]
  have hqB : q ≤ B := by
    apply le_of_mul_le_mul_left _ hc
    rw [← hf', ← hconst]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hfB i j).2
  have hrowB (i : α) : row i ≤ n*B := by
    calc
      _ ≤ ∑ _j ∈ U, B := Finset.sum_le_sum fun j _ => (hfB i j).2
      _ = _ := by simp [n, nsmul_eq_mul]
  have hA (i j : α) : A i j ≤ 15*B := by
    have hrow : 3*(row i+row j)/n ≤ 6*B := by
      apply (div_le_iff₀ hn0).2
      linarith only [hrowB i, hrowB j]
    linarith only [show f i j ≤ B from (hfB i j).2, hqB, hrow, show A i j = _ from rfl]
  have habs (i : α) (hi : i ∈ U) (j : α) (hj : j ∈ U.erase i) :
      |D i j| ≤ A i j := pair_reveal_absolute_bound U f hf hd hU m hm hm'
        (fun u v => (hfB u v).1) hi hj
  have hstep (i : α) (hi : i ∈ U) (j : α) (hj : j ∈ U.erase i) :
      Real.exp (θ*D i j) ≤ 1 + θ*D i j + θ^2*(15*B)*A i j := by
    have hz := habs i hi j hj
    have hclip' : |θ * D i j| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hz.trans (hA i j)) (abs_nonneg θ)).trans hθ
    have hs : (θ*D i j)^2 ≤ θ^2*(15*B)*A i j := by
      have hp := mul_le_mul (hz.trans (hA i j)) hz (abs_nonneg _)
        ((abs_nonneg _).trans (hz.trans (hA i j)))
      calc
        _ = θ^2*(|D i j| *|D i j|) := by rw [mul_pow, ← pow_two |D i j|, sq_abs]
        _ ≤ θ^2*((15*B)*A i j) := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
        _ = _ := by ring
    have h := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hclip')
    linarith only [h, hs]
  have hrow : (∑ i ∈ U, ∑ _j ∈ U.erase i, row i) = (n-1)*(c*q) := by
    rw [sum_pair_row, ← hf', show (∑ i ∈ U, ∑ j ∈ U.erase i, f i j) =
      ∑ i ∈ U, ∑ j ∈ U, f i j from Finset.sum_congr rfl fun i hi => by
        rw [← Finset.sum_erase_add U (f i) hi, hd, add_zero]]
  have hcol : (∑ i ∈ U, ∑ j ∈ U.erase i, row j) = (n-1)*(c*q) := by
    rw [sum_distinct_pairs_comm U (fun _ j => row j), hrow]
  have hAavg : (∑ i ∈ U, ∑ j ∈ U.erase i, A i j) ≤ c*(15*q) := by
    dsimp only [A]
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    rw [hf', hconst, hrow, hcol]
    have hr : 3*((n-1)*(c*q)+(n-1)*(c*q))/n ≤ 6*(c*q) := by
      apply (div_le_iff₀ hn0).2
      nlinarith only [mul_nonneg hc.le hq0]
    linarith only [hr]
  change (∑ i ∈ U, ∑ j ∈ U.erase i, Real.exp (θ*D i j))/c ≤ _
  have hsum := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hstep i hi j hj
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hzero : (∑ i ∈ U, ∑ j ∈ U.erase i, D i j) = 0 :=
    pair_reveal_sum_zero U f hf hd (by omega) m
  rw [hzero, hconst, mul_zero, add_zero] at hsum
  have hB : 0 ≤ B := hq0.trans hqB
  apply (div_le_iff₀ hc).2
  refine hsum.trans ((add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hAavg (by positivity))).trans ?_)
  calc
    _ = c*(1+225*θ^2*B*q) := by ring
    _ ≤ _ := by
      rw [mul_comm (Real.exp _) c]
      apply mul_le_mul_of_nonneg_left _ hc.le
      simpa [add_comm] using Real.add_one_le_exp (225*θ^2*B*q)

end
end WindowMerge
