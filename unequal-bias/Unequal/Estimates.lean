module

public import Unequal.Section
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-! Existence of the small section root and the two displayed lines of (1), for arbitrary unequal omission probabilities. -/

open Finset Real
namespace Unequal

theorem exp_small : exp (-(223/100:ℝ)) < 27/250 := by
  have h := decay_le (z := 223/100) (by norm_num)
  have c : decay (223/100) < 27/250 := by decide +kernel
  have c := (Rat.cast_lt (K := ℝ)).mpr c
  push_cast at h c
  exact h.trans_lt c
theorem exp_mid : exp (-(669/500:ℝ)) < 263/1000 := by
  have h := decay_le (z := 669/500) (by norm_num)
  have c : decay (669/500) < 263/1000 := by decide +kernel
  have c := (Rat.cast_lt (K := ℝ)).mpr c
  push_cast at h c
  exact h.trans_lt c
theorem exp_row : exp (-(3/2:ℝ)) < 28/125 := by
  have h := decay_le (z := 3/2) (by norm_num)
  have c : decay (3/2) < 28/125 := by decide +kernel
  have c := (Rat.cast_lt (K := ℝ)).mpr c
  push_cast at h c
  exact h.trans_lt c

section
variable {ι : Type*} {J : Finset ι} {q : ι → ℝ} {y : ℝ}

theorem prod_exp (hy : 0 ≤ y) (hy' : y ≤ 1) (h1 : ∀ j ∈ J, q j < 1) :
    ∏ j ∈ J, (1-y*q j) ≤ exp (-(y*∑ j ∈ J, q j)) := by
  rw [mul_sum, ← sum_neg_distrib, exp_sum]
  exact prod_le_prod₀ (fun j hj => by nlinarith [h1 j hj])
    fun j _ => one_sub_le_exp_neg _

theorem prod_bounds (hy : 0 < y) (hy' : y < 1) (h0 : ∀ j ∈ J, 0 < q j) (h1 : ∀ j ∈ J, q j < 1) :
    0 < ∏ j ∈ J, (1-y*q j) ∧ ∏ j ∈ J, (1-y*q j) ≤ 1 :=
  ⟨prod_pos fun j hj => by nlinarith [h0 j hj, h1 j hj],
    (prod_le_prod₀ (g := fun _ => (1:ℝ)) (fun j hj => by nlinarith [h0 j hj, h1 j hj])
      fun j hj => by nlinarith [h0 j hj]).trans_eq prod_const_one⟩

/-- Chord inequality for the section polynomial. -/
theorem chord {θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ ≤ 1) (hy : 0 < y) (hy' : y < 1)
    (h0 : ∀ j ∈ J, 0 < q j) (h1 : ∀ j ∈ J, q j < 1) :
    ∏ j ∈ J, (1-θ*y*q j) ≤ 1-θ+θ*∏ j ∈ J, (1-y*q j) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    rw [prod_insert hi, prod_insert hi]
    have ih := ih (fun j hj => h0 j (mem_insert_of_mem hj)) (fun j hj => h1 j (mem_insert_of_mem hj))
    obtain ⟨P0, P1⟩ := prod_bounds (J := J) hy hy' (fun j hj => h0 j (mem_insert_of_mem hj))
      (fun j hj => h1 j (mem_insert_of_mem hj))
    have a := h0 i (mem_insert_self _ _)
    have b := h1 i (mem_insert_self _ _)
    have ya : y*q i ≤ 1 := by nlinarith
    have u := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1-θ*y*q i by nlinarith [mul_pos hy a])
    apply u.trans
    have : 0 ≤ θ*(y*q i)*(1-θ)*(1-∏ j ∈ J, (1-y*q j)) :=
      mul_nonneg (mul_nonneg (mul_nonneg t0 (mul_pos hy a).le) (by linarith)) (by linarith)
    linarith

/-- The chance of exactly one success is at most one. -/
theorem exactly_one (hy : 0 < y) (hy' : y < 1) (h0 : ∀ j ∈ J, 0 < q j) (h1 : ∀ j ∈ J, q j < 1) :
    y*((∏ j ∈ J, (1-y*q j))*∑ j ∈ J, q j/(1-y*q j)) ≤ 1 := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have ih := ih (fun j hj => h0 j (mem_insert_of_mem hj)) (fun j hj => h1 j (mem_insert_of_mem hj))
    obtain ⟨P0, P1⟩ := prod_bounds (J := J) hy hy' (fun j hj => h0 j (mem_insert_of_mem hj))
      (fun j hj => h1 j (mem_insert_of_mem hj))
    have a := h0 i (mem_insert_self _ _)
    have b := h1 i (mem_insert_self _ _)
    have u : 0 < 1-y*q i := by nlinarith
    have e : (1-y*q i)*(q i/(1-y*q i)) = q i := mul_div_cancel₀ _ u.ne'
    have v := mul_le_mul_of_nonneg_left ih u.le
    have w := mul_le_mul_of_nonneg_left P1 (mul_pos hy a).le
    calc _ = (1-y*q i)*(y*((∏ j ∈ J, (1-y*q j))*∑ j ∈ J, q j/(1-y*q j)))
          + y*((1-y*q i)*(q i/(1-y*q i)))*∏ j ∈ J, (1-y*q j) := by ring
      _ ≤ 1 := by rw [e]; linarith
end

/-- Everything the combinatorial argument uses about the section root. Here `A i` is the
frequency cap of row `i` and `a` its reflection length. -/
structure Row (B A q : ℝ) (a : ℕ) : Prop where
  one : 1 ≤ a
  low : ((a:ℝ)+1)*(B-A) ≤ 27/50
  high : 27/50 < ((a:ℝ)+2)*(B-A)
  small : a ≤ 5 → q/(1-q) ≤ 13/10*a
  large : q/(1-q) ≤ 3*((a:ℝ)+2)

theorem section_root {r : ℕ} (hr : 3 ≤ r) (q : Fin r → ℝ) (h0 : ∀ i, 0 < q i)
    (h1 : ∀ i, q i < 1) (hs : 5/2 ≤ ∑ i, q i) :
    ∃ x, 0 < x ∧ x < 27/250 ∧ ∏ i, (1-(1-x)*q i) = x ∧
      ∀ z, z < 1 → z ≤ ∏ i, (1-(1-z)*q i) → z ≤ x := by
  let G := fun x : ℝ => x - ∏ i, (1-(1-x)*q i)
  have c : ContinuousOn G (Set.Icc 0 (27/250)) := by unfold G; fun_prop
  have g0 : G 0 < 0 := by
    have : 0 < ∏ i, (1-(1-(0:ℝ))*q i) := prod_pos fun i _ => by linarith [h1 i]
    unfold G; linarith
  have g1 : 0 < G (27/250) := by
    have a := prod_exp (J := univ) (q := q) (y := 1-27/250) (by norm_num) (by norm_num)
      (fun i _ => h1 i)
    have b : exp (-((1-27/250)*∑ i, q i)) ≤ exp (-(223/100:ℝ)) := exp_le_exp.mpr (by linarith)
    have := exp_small
    unfold G; linarith
  obtain ⟨x, ⟨x0,x1⟩, hx⟩ := intermediate_value_Ioo (by norm_num) c ⟨g0,g1⟩
  have ex : ∏ i, (1-(1-x)*q i) = x := by unfold G at hx; linarith
  refine ⟨x, x0, x1, ex, fun z z1 hz => ?_⟩
  by_contra! lt
  have hy : 0 < 1-x := by linarith
  have hy' : 1-x < 1 := by linarith
  let θ := (1-z)/(1-x)
  have t0 : 0 < θ := div_pos (by linarith) hy
  have t1 : θ < 1 := (div_lt_one hy).mpr (by linarith)
  have te : θ*(1-x) = 1-z := div_mul_cancel₀ _ hy.ne'
  let i : Fin r := ⟨0, by omega⟩
  let J := (univ : Finset (Fin r)).erase i
  let Q := ∏ j ∈ J, (1-(1-x)*q j)
  have ch := chord (J := J) (q := q) t0.le t1.le hy hy' (fun j _ => h0 j) (fun j _ => h1 j)
  rw [te] at ch
  change _ ≤ 1-θ+θ*Q at ch
  have eQ : (1-(1-x)*q i)*Q = x := by
    exact (mul_prod_erase univ (fun j => 1-(1-x)*q j) (mem_univ i)).trans ex
  have Q1 : Q < 1 := by
    have jm : (⟨1, by omega⟩ : Fin r) ∈ J := mem_erase.mpr ⟨by simp [i, Fin.ext_iff], mem_univ _⟩
    have : Q < ∏ _j ∈ J, (1:ℝ) := prod_lt_prod₀ (fun j _ => by nlinarith [h0 j, h1 j])
      (fun j _ => by nlinarith [h0 j]) ⟨_, jm, by nlinarith [h0 ⟨1, by omega⟩]⟩
    simpa using this
  rw [← mul_prod_erase univ (fun j => 1-(1-z)*q j) (mem_univ i)] at hz
  have ap := mul_pos hy (h0 i)
  have u := mul_le_mul_of_nonneg_left ch (show 0 ≤ 1-(1-z)*q i by nlinarith [h0 i, h1 i])
  have e : (1-z)*q i = θ*((1-x)*q i) := by rw [← te]; ring
  have p : 0 < θ*((1-x)*q i)*(1-θ)*(1-Q) :=
    mul_pos (mul_pos (mul_pos t0 ap) (by linarith)) (by linarith)
  have hz' := hz.trans u
  rw [e] at hz'
  have ez : z = 1-θ+θ*x := by linarith
  have := congrArg (θ*·) eQ
  linarith

set_option maxHeartbeats 800000 in
theorem section_estimates {r : ℕ} (hr : 3 ≤ r) (q : Fin r → ℝ) (h0 : ∀ i, 0 < q i)
    (h1 : ∀ i, q i < 1) (hs : 5/2 ≤ ∑ i, q i) {x : ℝ} (x0 : 0 < x) (x1 : x < 27/250)
    (ex : ∏ i, (1-(1-x)*q i) = x) :
    let A := fun i => x*q i/(1-(1-x)*q i)
    ∑ i, A i < 27/100 ∧ ∀ i, 0 < A i ∧ A i < 28/125 ∧ ∃ a, Row (∑ i, A i) (A i) (q i) a := by
  intro A
  have hy : 0 < 1-x := by linarith
  have hy' : 1-x < 1 := by linarith
  have Y : 223/250 ≤ 1-x := by linarith
  have up (i) : 0 < 1-(1-x)*q i := by nlinarith [h0 i, h1 i]
  have eA (J : Finset (Fin r)) : ∑ i ∈ J, A i = x*∑ i ∈ J, q i/(1-(1-x)*q i) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => mul_div_assoc _ _ _
  have total : ∑ i, A i < 27/100 := by
    obtain ⟨f, f0, f1, e, b⟩ := concentration univ q hy hy' (fun i _ => h0 i) (fun i _ => h1 i)
      (by norm_num : (1:ℝ) ≤ 5/2) hs (by rw [ex]; linarith)
    rw [ex] at e b
    rw [eA]
    have g := grid_sound (q := 0) (f := f) (y := 1-x) (by norm_num) grid_total hy'.le Y
      (by simp) le_rfl zero_le_one f0 f1 (by simp only [mul_zero, sub_zero]; linarith)
    simp only [mul_zero, sub_zero, one_mul] at g
    push_cast at g
    exact b.trans_lt g
  refine ⟨total, fun i => ⟨div_pos (mul_pos x0 (h0 i)) (up i), ?_, ?_⟩⟩
  all_goals
    let J := (univ : Finset (Fin r)).erase i
    let P := ∏ j ∈ J, (1-(1-x)*q j)
    have eP : (1-(1-x)*q i)*P = x := by
      exact (mul_prod_erase univ (fun j => 1-(1-x)*q j) (mem_univ i)).trans ex
    have sJ : 3/2 < ∑ j ∈ J, q j := by
      have := add_sum_erase univ q (mem_univ i)
      have := h1 i
      change 3/2 < ∑ j ∈ univ.erase i, q j
      linarith
    have Pp : 0 < P := prod_pos fun j _ => up j
    have Pe : P ≤ exp (-((1-x)*(3/2))) := (prod_exp (J := J) (q := q) hy.le hy'.le
      (fun j _ => h1 j)).trans (exp_le_exp.mpr (by nlinarith))
  · have c := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-(3/2:ℝ))) x0.le hy.le (by ring)
    simp only [smul_eq_mul, mul_zero, exp_zero, mul_one, zero_add] at c
    rw [show (1-x)*(-(3/2)) = -((1-x)*(3/2)) by ring] at c
    have e : (1-x)*A i = P-x := by
      have : A i = q i*P := by
        change x*q i/(1-(1-x)*q i) = _
        rw [div_eq_iff (up i).ne']; linear_combination (-q i)*eP
      rw [this]; linear_combination (-1:ℝ)*eP
    have := exp_row
    apply lt_of_mul_lt_mul_left _ hy.le
    rw [e]
    nlinarith
  · let C := ∑ i, A i - A i
    have eC : C = x*∑ j ∈ J, q j/(1-(1-x)*q j) := by
      rw [← eA]
      have := add_sum_erase univ A (mem_univ i)
      change ∑ i, A i - A i = ∑ j ∈ univ.erase i, A j
      linarith
    have Jn : J.Nonempty := by
      by_contra! e
      rw [e, sum_empty] at sJ; linarith
    have Cp : 0 < C := by
      rw [eC]; exact mul_pos x0 (sum_pos (fun j _ => div_pos (h0 j) (up j)) Jn)
    have Cb : C < 27/100 := by
      have := div_pos (mul_pos x0 (h0 i)) (up i)
      change _ - x*q i/(1-(1-x)*q i) < _
      linarith
    -- grid bounds for the deleted row
    obtain ⟨f, f0, f1, e, b⟩ := concentration J q (m := 5/2-q i) hy hy' (fun i _ => h0 i)
      (fun i _ => h1 i) (by linarith [h1 i]) (by
        have := add_sum_erase univ q (mem_univ i)
        change _ ≤ ∑ j ∈ univ.erase i, q j
        linarith) (by
        change _ ≤ P
        have := mul_pos (mul_pos hy (h0 i)) Pp
        linarith)
    change P = _ at e
    change P*_ ≤ _ at b
    have b' := mul_le_mul_of_nonneg_left b (up i).le
    rw [← mul_assoc, eP, ← eC] at b'
    have hx : 1-(1-x) ≤ (1-(1-x)*q i)*(1-(1-x)*f)*exp (-((1-x)*(5/2-q i-f))) := by
      rw [e] at eP; linarith
    have use {Q b : ℚ} (g : grid Q b 40 = true) (Q0 : 0 ≤ Q) (hq : (Q:ℝ) ≤ q i) : C < b := by
      have := grid_sound (by norm_num) g hy'.le Y hq Q0 (h1 i).le f0 f1 hx
      linarith
    let k := ⌊27/50/C⌋₊
    have k2 : 2 ≤ k := Nat.le_floor (by rw [le_div_iff₀ Cp]; push_cast; linarith)
    have kl : (k:ℝ)*C ≤ 27/50 := (le_div_iff₀ Cp).mp (Nat.floor_le (by positivity))
    have ku : 27/50 < ((k:ℝ)+1)*C := (div_lt_iff₀ Cp).mp (Nat.lt_floor_add_one _)
    obtain ⟨a, ha⟩ : ∃ a, k = a+1 := ⟨k-1, by omega⟩
    rw [ha] at kl ku k2
    push_cast at kl ku
    have qp : 0 < 1-q i := by linarith [h1 i]
    refine ⟨a, by omega, kl, by change _ < _*C; linarith, ?_, ?_⟩
    · intro ha5
      by_contra! lt
      rw [lt_div_iff₀ qp] at lt
      have a1 : 1 ≤ a := by omega
      interval_cases a
      · have := use grid_one (by norm_num) (by push_cast; push_cast at lt; linarith)
        push_cast at this ku; linarith
      · have := use grid_two (by norm_num) (by push_cast; push_cast at lt; linarith)
        push_cast at this ku; linarith
      · have := use grid_three (by norm_num) (by push_cast; push_cast at lt; linarith)
        push_cast at this ku; linarith
      · have := use grid_four (by norm_num) (by push_cast; push_cast at lt; linarith)
        push_cast at this ku; linarith
      · have := use grid_five (by norm_num) (by push_cast; push_cast at lt; linarith)
        push_cast at this ku; linarith
    · have o := exactly_one (J := J) (q := q) hy hy' (fun i _ => h0 i) (fun i _ => h1 i)
      change (1-x)*(P*_) ≤ 1 at o
      have o' := mul_le_mul_of_nonneg_left o (up i).le
      have e1 : (1-(1-x)*q i)*((1-x)*(P*∑ j ∈ J, q j/(1-(1-x)*q j))) = (1-x)*C := by

        rw [eC]
        linear_combination (1-x)*(∑ j ∈ J, q j/(1-(1-x)*q j))*eP
      rw [e1, mul_one] at o'
      have P2 : P < 263/1000 := by
        have : exp (-((1-x)*(3/2))) ≤ exp (-(669/500:ℝ)) := exp_le_exp.mpr (by linarith)
        linarith [exp_mid]
      have w : 1-(1-x)*q i ≤ (1-q i)+263/1000*(1-(1-x)*q i) := by
        have : x*q i ≤ 263/1000*(1-(1-x)*q i) := by
          have := mul_lt_mul_of_pos_left P2 (up i)
          nlinarith [h0 i, h1 i]
        linarith
      have Cq : 223/250*C ≤ (1-q i)*(1000/737) := by nlinarith
      rw [div_le_iff₀ qp]
      have := mul_le_mul_of_nonneg_left Cq (show (0:ℝ) ≤ (a:ℝ)+2 by positivity)
      have := h1 i
      linarith

end Unequal
