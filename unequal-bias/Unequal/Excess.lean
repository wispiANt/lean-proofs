module

public import Unequal.Numbers
public import Unequal.Budget
public import Unequal.Tuples
public import Unequal.Transfer
public import Many.Moments
public import Many.Deficit
public import Mathlib.Tactic

@[expose] public section

/-! The rank bound, the sampling factor `3/20`, and the comparison of a shifted family with its
balls once the sparse ranks exhaust the union budget.
The final comparison adapts Many.Deficit (Apache-2.0) to a gain coefficient per row. -/

open Finset EMC
namespace Unequal
open EF (Right Family PointSet UnionBound Downward weight)
open EF.Weighted
open ThreeWise (bin bin_pos odds count missing missing_nonneg)
open ThreeWise.General (others)
open ThreeWise.Weighted (gain top_le top_lower loss means)
noncomputable section
variable {n r : ℕ}

/-- The state of a shifted family after the union budget has been exhausted. -/
structure State (G : Fin r → Family n) (K a : Fin r → ℕ) (w A h q : Fin r → ℝ) (x : ℝ)
    (p : Fin n) : Prop where
  two : 2 ≤ r
  last : ∀ i, i ≤ p
  right : ∀ i, Right (G i)
  down : ∀ i, Downward (G i)
  ne : ∀ i, (G i).Nonempty
  union : UnionBound (∑ i, K i) G
  wit : ∀ i, ∃ X ∈ G i, Thin (h i) X ∧ X.card = K i
  w0 : ∀ i, 0 < w i
  wq : ∀ i, w i = q i/(1-q i)
  x1 : x < 27/250
  A0 : ∀ i, 0 < A i
  A1 : ∀ i, A i < 28/125
  eA : ∀ i, A i = x*w i*(1-A i)
  sum : ∑ i, A i < 27/100
  eh : ∀ i, h i = min (A i/(27/50)) (3/10)
  row : ∀ i, Row (∑ i, A i) (A i) (q i) (a i)
  freq : ∀ i, deg (w i) (G i) p ≤ A i*weight (w i) (G i)
  dom : ∏ i, EF.S (w i) n (K i) ≤ ∏ i, weight (w i) (G i)

variable {G : Fin r → Family n} {K a : Fin r → ℕ} {w A h q : Fin r → ℝ} {x : ℝ} {p : Fin n}
namespace State
variable (st : State G K a w A h q x p)
include st

omit st in
theorem dim_pos (p : Fin n) : 0 < n := by have := p.isLt; omega

theorem kn (i) : (K i:ℝ) < h i*n := by
  obtain ⟨X,_,t,e⟩ := st.wit i
  have hall : EF.suffix n n = univ := by ext y; rw [EF.mem_suffix]; simp
  have := t n (dim_pos p) le_rfl
  rwa [hall, inter_univ, e] at this

theorem num (i) : K i < n ∧ odds n (K i) ≤ 10/7*h i ∧ odds n (K i) ≤ 6/25*w i ∧
    w i*odds n (K i)^a i ≤ 31/100 ∧ A i ≤ 27/100*a i/(a i+2) := row_numbers (st.w0 i) (st.wq i) st.x1 (st.A0 i) (st.A1 i) (st.eA i) (st.eh i)
  st.sum (st.row i) (st.kn i)

theorem h_le (i) : h i ≤ A i/(27/50) := (st.eh i).trans_le (min_le_left _ _)

theorem reflect (i) {s : ℕ} (hs : 0 < s) :
    (a i*s < K i → count (G i) (K i+s) ≤ n.choose (K i-a i*s-1)) ∧
    (K i ≤ a i*s → count (G i) (K i+s) = 0) := by
  choose W hW tW cW using st.wit
  refine long_reflection st.two st.right st.union W hW cW h tW i (st.row i).one ?_ hs
  have e := add_sum_erase univ A (mem_univ i)
  have b : ∑ j ∈ univ.erase i, h j ≤ (∑ j, A j - A i)/(27/50) := by
    rw [← e, add_sub_cancel_left, sum_div]
    exact sum_le_sum fun j _ => st.h_le j
  have := mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ (a i:ℝ)+1 by positivity)
  have := (st.row i).low
  linarith

/-- Normalized number of members of rank `K i+j+1`. -/
def ex (_ : State G K a w A h q x p) (i : Fin r) (j : ℕ) : ℝ :=
  (count (G i) (K i+(j+1)):ℝ)/bin n (K i)*(w i)^(j+1)

theorem gain_eq (i) :
    gain (w i) (G i) (K i) = (∑ j ∈ range n, st.ex i j)*(bin n (K i)*(w i)^K i) := by
  have bp := bin_pos (st.num i).1.le
  unfold gain ex
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_add]; field_simp

theorem ex_reflect (i) (j : ℕ) :
    st.ex i j ≤ odds n (K i)*(w i*odds n (K i)^a i)^(j+1) := by
  have lt := (st.num i).1
  have bp := bin_pos lt.le
  have o0 := odds_nonneg lt
  have w0 := st.w0 i
  obtain ⟨u,v⟩ := st.reflect i (show 0 < j+1 by omega)
  unfold ex
  by_cases hk : a i*(j+1) < K i
  · have c : (count (G i) (K i+(j+1)):ℝ) ≤ bin n (K i-(a i*(j+1)+1)) := by
      have := u hk
      rw [Nat.sub_sub] at this
      unfold bin; exact_mod_cast this
    have d := c.trans (ThreeWise.downward lt (show a i*(j+1)+1 ≤ K i by omega))
    have e : (count (G i) (K i+(j+1)):ℝ)/bin n (K i) ≤ odds n (K i)^(a i*(j+1)+1) :=
      (div_le_iff₀ bp).mpr (by linarith)
    apply (mul_le_mul_of_nonneg_right e (pow_nonneg w0.le _)).trans_eq
    rw [mul_pow, ← pow_mul, pow_succ]; ring
  · rw [v (by omega), Nat.cast_zero, zero_div, zero_mul]; positivity

theorem ex_nonneg (i) (j : ℕ) : 0 ≤ st.ex i j := by
  have := bin_pos (st.num i).1.le
  have := st.w0 i
  unfold ex; positivity

theorem rel_le (i) : rel (w i) (G i) (K i) ≤ Real.exp (31/69*odds n (K i)) := by
  obtain ⟨lt,_,_,y1,_⟩ := st.num i
  have o0 := odds_nonneg lt
  have w0 := st.w0 i
  have Sp := S_pos w0 n (K i)
  let y := w i*odds n (K i)^a i
  have y0 : 0 ≤ y := by unfold y; positivity
  have geo (m : ℕ) : (1-y)*∑ j ∈ range m, y^(j+1) ≤ y := by
    have : (1-y)*∑ j ∈ range m, y^(j+1) = y-y^(m+1) := by
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, mul_add, ih]; ring
    rw [this]; linarith [pow_nonneg y0 (m+1)]
  have T : ∑ j ∈ range n, st.ex i j ≤ 31/69*odds n (K i) := by
    apply (sum_le_sum fun j _ => st.ex_reflect i j).trans
    rw [← mul_sum, mul_comm]
    apply mul_le_mul_of_nonneg_right _ o0
    have := geo n
    have nn : 0 ≤ ∑ j ∈ range n, y^(j+1) := sum_nonneg fun j _ => by positivity
    have := mul_le_mul_of_nonneg_right (show 69/100 ≤ 1-y by unfold y; linarith) nn
    change _ ≤ _ at y1
    change ∑ j ∈ range n, y^(j+1) ≤ _
    have : y ≤ 31/100 := y1
    linarith
  have l := loss (w := 0) w0 (G i) lt.le (by
    rw [zero_mul]; exact mul_nonneg (bin_pos lt.le).le (by positivity))
  rw [st.gain_eq i] at l
  rw [rel, div_le_iff₀ Sp]
  have t := top_le w0 n (K i)
  have T0 : 0 ≤ ∑ j ∈ range n, st.ex i j := sum_nonneg fun j _ => st.ex_nonneg i j
  have m1 := mul_le_mul_of_nonneg_left t T0
  have m2 := mul_le_mul_of_nonneg_right T Sp.le
  have m3 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (31/69*odds n (K i))) Sp.le
  linarith

theorem prod_rel (i) : ∏ j ∈ univ.erase i, rel (w j) (G j) (K j) ≤ 69/50 := by
  have b := prod_le_prod₀ (s := univ.erase i) (fun j _ => rel_nn (st.w0 j) (G j) (K j))
    fun j _ => st.rel_le j
  rw [← Real.exp_sum, ← mul_sum] at b
  apply b.trans (le_trans (Real.exp_le_exp.mpr ?_) exp_product)
  have h1 : ∑ j ∈ univ.erase i, odds n (K j) ≤ ∑ j, odds n (K j) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => odds_nonneg (st.num j).1
  have h2 : ∑ j, odds n (K j) ≤ ∑ j, 10/7*(A j/(27/50)) := sum_le_sum fun j _ => by
    have := (st.num j).2.1
    have := st.h_le j
    linarith
  rw [← mul_sum, ← sum_div] at h2
  have := st.sum
  linarith

theorem no_extra (i) (hk : K i ≤ 1) (j : ℕ) : count (G i) (K i+(j+1)) = 0 := by
  apply (st.reflect i (show 0 < j+1 by omega)).2
  have := (st.row i).one
  nlinarith

theorem rank (i) : (K i:ℝ) ≤ 32/25*A i*n := by
  obtain ⟨lt,_,Qw,_,_⟩ := st.num i
  have w0 := st.w0 i
  have A0 := st.A0 i
  have np : (0:ℝ) < n := by exact_mod_cast (dim_pos p)
  have dk : 0 < (n:ℝ)-K i := sub_pos.mpr (by exact_mod_cast lt)
  have wp := positive w0 (st.ne i)
  have k0 : (0:ℝ) ≤ K i := Nat.cast_nonneg _
  rcases Nat.lt_or_ge (K i) 2 with hk | hk
  · obtain hz | ho : K i = 0 ∨ K i = 1 := by omega
    · rw [hz, Nat.cast_zero]; positivity
    -- the last singleton
    obtain ⟨X,hX,_,cX⟩ := st.wit i
    rw [ho] at cX
    obtain ⟨y,rfl⟩ := card_eq_one.mp cX
    have hp : {p} ∈ G i := by
      rcases (st.last y).eq_or_lt with e | e
      · rwa [e] at hX
      simpa using st.right i _ hX y (mem_singleton_self y) p e (by simp [e.ne'])
    have dl : w i ≤ deg (w i) (G i) p := by
      simpa [deg,weight] using single_le_sum (f := fun B : PointSet n => (w i)^B.card)
        (s := (G i).filter fun B => p ∈ B) (fun _ _ => by positivity)
        (mem_filter.mpr ⟨hp,by simp⟩)
    have l := loss (w := 0) w0 (G i) lt.le (by
      rw [zero_mul]; exact mul_nonneg (bin_pos lt.le).le (by positivity))
    have g0 : gain (w i) (G i) (K i) = 0 := sum_eq_zero fun j _ => by
      rw [st.no_extra i (by omega) j]; simp
    have S1 : EF.S (w i) n 1 = 1+n*w i := by simp [EF.S, sum_range_succ]
    rw [g0, ho, S1] at l
    have f := dl.trans ((st.freq i).trans (mul_le_mul_of_nonneg_left l A0.le))
    have Aw : A i ≤ 27/250*w i := by
      have := st.eA i
      have := st.A1 i
      have := mul_lt_mul_of_pos_right st.x1 (mul_pos w0 (show 0 < 1-A i by linarith))
      nlinarith [mul_pos w0 A0]
    rw [ho, Nat.cast_one]
    apply le_of_mul_le_mul_left _ w0
    have := mul_pos w0 (mul_pos A0 np)
    linarith
  have k2 : (2:ℝ) ≤ K i := by exact_mod_cast hk
  have d1 := mean_deficit (k := K i) w0 (st.right i) st.last lt.le
  have d2 := deficit_bound (k := K i) w0 lt.le
  have pos : (K i:ℝ)*(19/6) ≤ w i*((n:ℝ)-K i)-K i := by
    have := (div_le_iff₀ dk).mp Qw
    linarith
  have one : EF.S (w i) n (K i) ≤ 69/50*weight (w i) (G i) := by
    have h2 : 1 ≤ ∏ j, rel (w j) (G j) (K j) := by
      unfold rel
      rw [prod_div_distrib, le_div_iff₀ (prod_pos fun j _ => S_pos (st.w0 j) _ _), one_mul]
      exact st.dom
    rw [← mul_prod_erase _ _ (mem_univ i), rel, div_mul_eq_mul_div,
      le_div_iff₀ (S_pos w0 _ _), one_mul] at h2
    have := mul_le_mul_of_nonneg_left (st.prod_rel i) wp.le
    linarith
  by_contra! hlt
  have f := mul_le_mul_of_nonneg_left (st.freq i) np.le
  have d3 : ((K i:ℝ)-n*A i)*weight (w i) (G i) ≤ deficit (w i) n (K i) := by linarith
  have c0 : 7/32*(K i:ℝ) ≤ K i-n*A i := by linarith
  have e1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c0 wp.le)
    (show 0 ≤ (K i:ℝ)*(19/6) by positivity)
  have e2 := mul_le_mul_of_nonneg_right d3 (show 0 ≤ (K i:ℝ)*(19/6) by positivity)
  have def0 : 0 ≤ deficit (w i) n (K i) := le_trans
    (mul_nonneg (by linarith) wp.le) d3
  have e3 := mul_le_mul_of_nonneg_left pos def0
  have e4 := mul_le_mul_of_nonneg_left one k0
  have e5 := mul_pos (show (0:ℝ) < K i by linarith) wp
  have e6 := mul_le_mul_of_nonneg_right k2 e5.le
  linarith

/-- Four disjoint tuples control the first layer above the cap. -/
theorem sample (i) (hk : 2 ≤ K i) :
    K i+1 ≤ n ∧ (count (G i) (K i+1):ℝ)/bin n (K i+1) ≤ (others G K i)^4/(3/20) := by
  have np : (0:ℝ) < n := by exact_mod_cast (dim_pos p)
  have k2 : (2:ℝ) ≤ K i := by exact_mod_cast hk
  have rk := st.rank i
  have A1 := st.A1 i
  have A0 := st.A0 i
  let R : ℝ := ((K i+1:ℕ):ℝ)/n
  let S : ℝ := (∑ j ∈ univ.erase i, (K j:ℝ))/n
  have hR : R ≤ 48/25*A i := by
    unfold R; rw [div_le_iff₀ np]; push_cast; linarith
  have R1 : R < 1 := by linarith
  have hS : S ≤ 32/25*(27/100-A i) := by
    unfold S; rw [div_le_iff₀ np]
    have s1 : ∑ j ∈ univ.erase i, (K j:ℝ) ≤ ∑ j ∈ univ.erase i, 32/25*A j*n :=
      sum_le_sum fun j _ => st.rank j
    rw [← sum_mul, ← mul_sum] at s1
    have e := add_sum_erase univ A (mem_univ i)
    have := st.sum
    apply s1.trans
    exact mul_le_mul_of_nonneg_right (by linarith) np.le
  have l1 : K i+1 ≤ n := by
    have : ((K i+1:ℕ):ℝ) < 1*n := (div_lt_iff₀ np).mp R1
    rw [one_mul] at this
    exact_mod_cast this.le
  have S1 : S ≤ 1 := by linarith
  have l2 : ∑ j ∈ univ.erase i, K j ≤ n := by
    have := (div_le_iff₀ np).mp S1
    rw [one_mul] at this
    exact_mod_cast this
  refine ⟨l1, ?_⟩
  have T := row_transfer i 1 one_pos l1 l2 st.union
  change ((1-S)^4-R)*((count (G i) (K i+1):ℝ)/bin n (K i+1)) ≤ (1-R)*(others G K i)^4 at T
  have tangent (z : ℝ) : 2401/10000+343/250*(z-7/10) ≤ z^4 := by
    nlinarith [mul_nonneg (sq_nonneg (z-7/10)) (show 0 ≤ (z+7/10)^2+2*(7/10)^2 by positivity)]
  have factor : 3/20*(1-R) ≤ (1-S)^4-R := by
    have := tangent (1-S)
    linarith
  have d0 : 0 ≤ (count (G i) (K i+1):ℝ)/bin n (K i+1) :=
    div_nonneg (Nat.cast_nonneg _) (bin_pos l1).le
  rw [le_div_iff₀ (by norm_num)]
  apply le_of_mul_le_mul_left _ (show 0 < 1-R by linarith)
  have := mul_le_mul_of_nonneg_right factor d0
  linarith

theorem others_nonneg (i) : 0 ≤ others G K i :=
  sum_nonneg fun j _ => missing_nonneg _ (st.num j).1.le

theorem gain_le (i) :
    gain (w i) (G i) (K i) ≤ 11/5*A i*others G K i*EF.S (w i) n (K i) := by
  obtain ⟨lt,_,_,_,A2⟩ := st.num i
  have w0 := st.w0 i
  have A0 := st.A0 i
  have D0 := st.others_nonneg i
  have Sp := S_pos w0 n (K i)
  rcases Nat.lt_or_ge (K i) 2 with hk | hk
  · have g0 : gain (w i) (G i) (K i) = 0 := sum_eq_zero fun j _ => by
      rw [st.no_extra i (by omega) j]; simp
    rw [g0]; positivity
  have dk : 0 < (n:ℝ)-K i := sub_pos.mpr (by exact_mod_cast lt)
  have Q0 : 0 < odds n (K i) := ThreeWise.odds_pos lt (by omega)
  have bp := bin_pos lt.le
  obtain ⟨l1,sm⟩ := st.sample i hk
  have ra := (st.row i)
  have small := ra.small
  have large := ra.large
  rw [← st.wq i] at small large
  have Qb : odds n (K i) ≤ 32/25*A i/(1-32/25*A i) := by
    have := st.A1 i
    have dp : 0 < 1-32/25*A i := by linarith
    apply odds_mul lt
    rw [div_mul_eq_mul_div, le_div_iff₀ dp]
    linarith [st.rank i]
  have e := envelope ra.one w0 Q0 A0 (st.A1 i).le A2 D0 small large Qb (st.ex i)
    (st.ex_reflect i) (fun j => ?_) n
  · rw [st.gain_eq i]
    exact mul_le_mul e (top_le w0 _ _) (by positivity) (by positivity)
  · unfold ex
    by_cases hj : K i+(j+1) ≤ n
    · have d1 := (density_le (k := K i+1) (s := j) (st.down i) (by omega)).trans sm
      rw [show K i+1+j = K i+(j+1) by omega, div_le_iff₀ (bin_pos hj)] at d1
      have u := up lt hj
      have pq := pow_pos Q0 (j+1)
      have c0 : 0 ≤ (others G K i)^4/(3/20) := by positivity
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ pq]
      have m1 := mul_le_mul_of_nonneg_right d1 pq.le
      rw [mul_assoc] at m1
      have m2 := m1.trans (mul_le_mul_of_nonneg_left u c0)
      have m3 : (count (G i) (K i+(j+1)):ℝ)/bin n (K i)*odds n (K i)^(j+1)
          ≤ (others G K i)^4/(3/20) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ bp]; exact m2
      have := mul_le_mul_of_nonneg_right m3 (pow_pos w0 (j+1)).le
      linarith
    · have : count (G i) (K i+(j+1)) = 0 := by
        unfold ThreeWise.count
        apply card_eq_zero.mpr
        apply eq_empty_of_forall_notMem
        intro X hX
        have := (mem_powersetCard.mp (mem_inter.mp hX).1).2
        have := card_finset_fin_le X
        omega
      rw [this, Nat.cast_zero, zero_div, zero_mul]; positivity

/-- Every row lies in its ball. -/
theorem cover : ∀ i, G i ⊆ EF.ball univ (K i) := by
  let f := fun i => rel (w i) (G i) (K i)
  let d := fun i => missing (G i) (K i)
  let D := ∑ i, d i
  have dn (i) : 0 ≤ d i := missing_nonneg _ (st.num i).1.le
  have D0 : 0 ≤ D := sum_nonneg fun i _ => dn i
  have prod : 1 ≤ ∏ i, f i := by
    unfold f rel
    rw [prod_div_distrib, le_div_iff₀ (prod_pos fun i _ => S_pos (st.w0 i) _ _), one_mul]
    exact st.dom
  have lower := means univ f (fun i => rel_nn (st.w0 i) _ _) prod
  rw [card_univ, Fintype.card_fin] at lower
  have le (i) (_ : i ∈ univ) : f i ≤ 1 - 19/25*d i + 11/5*A i*D := by
    obtain ⟨lt,_,Qw,_,_⟩ := st.num i
    have w0 := st.w0 i
    have dk : 0 < (n:ℝ)-K i := sub_pos.mpr (by exact_mod_cast lt)
    have Sp := S_pos w0 n (K i)
    have eq : others G K i = D - d i := by
      unfold D
      rw [← add_sum_erase _ d (mem_univ i), add_sub_cancel_left]
      rfl
    have top : 19/25*EF.S (w i) n (K i) ≤ bin n (K i)*(w i)^K i := by
      apply le_trans _ (top_lower w0 lt (odds_nonneg lt) (div_mul_cancel₀ _ dk.ne').ge)
      apply mul_le_mul_of_nonneg_right _ Sp.le
      have := (div_le_iff₀ w0).mpr Qw
      linarith
    have g := st.gain_le i
    rw [eq] at g
    have l := loss w0 (G i) lt.le top
    unfold f rel
    rw [div_le_iff₀ Sp]
    have := mul_nonneg (mul_nonneg (st.A0 i).le (dn i)) Sp.le
    change _ ≤ (1-19/25*missing (G i) (K i)+11/5*A i*D)*_
    change 0 ≤ A i*missing (G i) (K i)*_ at this
    change _ ≤ 11/5*A i*(D-missing (G i) (K i))*_ at g
    linarith
  have hh := lower.trans (sum_le_sum le)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_fin, mul_one] at hh
  change (r:ℝ) ≤ r-19/25*D+11/5*(∑ i, A i)*D at hh
  have nonpos : D ≤ 0 := by
    by_contra! pos
    have := mul_lt_mul_of_pos_right st.sum pos
    linarith
  have he : ∀ i, missing (G i) (K i) = 0 := fun i =>
    le_antisymm ((single_le_sum (f := d) (fun j _ => dn j) (mem_univ i)).trans nonpos) (dn i)
  intro i X hx
  rw [EF.mem_ball, inter_univ]
  by_contra! ht'
  let s := X.card - K i - 1
  have hi : X.card = K i+(s+1) := by unfold s; omega
  have h1 : 0 < count (G i) (K i+(s+1)) := card_pos.mpr
    ⟨X,mem_inter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hi⟩,hx⟩⟩
  have h2 := st.gain_le i
  simp only [others,he,sum_const_zero,mul_zero,zero_mul] at h2
  have w0 := st.w0 i
  exact h2.not_gt (sum_pos' (fun _ _ => by positivity)
    ⟨s,mem_range.mpr (by have := card_finset_fin_le X; omega),by positivity⟩)

end State
end
end Unequal
