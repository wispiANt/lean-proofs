module

public import StarProof.Sel.Num
public import StarProof.Sel.Joint

@[expose] public section

open Finset
namespace Sel
open StarProofLastStretch
open Slices
variable {ι : Type*} [DecidableEq ι] {S R : Finset ι} {D : ι → Finset ℕ → Prop} {d c s l v : ℕ} {U0 : Finset ℕ}

/-- total missing share away from the last point, with weight `1 - 1/l` -/
noncomputable def XR (D : ι → Finset ℕ → Prop) (R : Finset ι) (d l : ℕ) (C : Finset ℕ) : ℝ :=
  ((l:ℝ)-1)/l * ∑ i ∈ R, avg C d (ms D i)
/-- total allowed share through the last point `v` -/
noncomputable def AR (D : ι → Finset ℕ → Prop) (R : Finset ι) (d v : ℕ) (C : Finset ℕ) : ℝ :=
  ∑ i ∈ R, (1 - avg C (d-1) (fun A => ms D i (insert v A)))

/-- the properties of a good rest `C` -/
def GoodC (D : ι → Finset ℕ → Prop) (R : Finset ι) (d l v : ℕ) (C : Finset ℕ) : Prop :=
  20 * (XR D R d l C + 1 - AR D R d v C / l) ≤ AR D R d v C ∧ XR D R d l C + 1 - AR D R d v C / l ≤ 0.02 * l + 0.24 ∧
    ∀ j ∈ R, avg C d (ms D j) ≤ 0.594

/-- the numbers after the removal, (2) -/
structure SelNum (r s l ρ U Y A lam θ : ℝ) : Prop where
  hr : 200 ≤ r
  hsl : s + l = r
  hs0 : 0 ≤ s
  hU : 0.51 * s ≤ U
  hb : U + Y ≤ ρ * (s + A)
  hY : 0 ≤ Y
  hA1 : A ≤ l
  hA : 62 ≤ A
  hρ0 : 0 ≤ ρ
  hρ : ρ ≤ 0.0136848
  row : Row ρ l lam θ

namespace SelNum
variable {r s l ρ U Y A lam θ : ℝ} (n : SelNum r s l ρ U Y A lam θ)
include n
theorem U_le : U ≤ ρ * r := by
  have := mul_le_mul_of_nonneg_left (by linarith [n.hA1, n.hsl] : s + A ≤ r) n.hρ0
  linarith [n.hb, n.hY]
theorem l_big : 0.973 * r ≤ l := by
  have h1 := n.U_le
  have h2 := mul_le_mul_of_nonneg_right n.hρ (by linarith [n.hr] : 0 ≤ r)
  have := n.hU; have := n.hsl; have := n.hr
  norm_num at *; linarith
theorem l194 : 194 ≤ l := by have := n.l_big; have := n.hr; norm_num at *; linarith
theorem Y_le : Y ≤ ρ * A - (1 - ρ/0.51) * U := by
  have := mul_le_mul_of_nonneg_left n.hU (div_nonneg n.hρ0 (by norm_num : (0:ℝ) ≤ 0.51))
  have e : ρ/0.51 * (0.51 * s) = ρ * s := by field_simp
  rw [e] at this
  linarith [n.hb]
end SelNum

/-- one family with mean at most `.4` rarely exceeds `.594` -/
theorem tail_one {U C : Finset ℕ} {F : Finset ℕ → ℝ} {n : ℕ} (bounds : UnitBounds F) (hinc : Inc U F)
    (hcU : c ≤ U.card) (hn : n * d ≤ c) (hd : d ≤ U.card) (hx : avg U d F ≤ 0.4) :
    avg U c (fun C => ind (0.594 < avg C d F)) ≤ Real.exp (-(0.07608 * n)) := by
  have h := moment bounds hinc hcU hn hd (θ := 0.786) (by norm_num)
  have h0 : 0 ≤ avg U d F := avg_nonneg fun A _ _ => bounds.lo A
  have he : 0 ≤ Real.exp 0.786 - 1 := by have := Real.add_one_le_exp (0.786:ℝ); linarith
  have hnum : 1 + (Real.exp 0.786 - 1) * 0.4 ≤ Real.exp 0.3908 := by
    have h3 := Real.exp_bound' (x := 0.786) (by norm_num) (by norm_num) (n := 8) (by norm_num)
    have h4 := Real.sum_le_exp_of_nonneg (x := 0.3908) (by norm_num) 8
    norm_num [sum_range_succ, Nat.factorial] at h3 h4
    norm_num at *; linarith
  have h1 : 1 + (Real.exp 0.786 - 1) * avg U d F ≤ Real.exp 0.3908 := by
    have := mul_le_mul_of_nonneg_left hx he
    linarith
  have h2 := h.trans (pow_le_pow_left₀ (by positivity) h1 n)
  refine (markov (y := 0.466884 * n) (fun C hC => ?_) h2).trans ?_
  · have := mul_le_mul_of_nonneg_left hC.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    norm_num at *; linarith
  · rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    norm_num at *; linarith

set_option maxHeartbeats 1000000 in
/-- a good rest exists: the failures have total probability below that of the event -/
theorem choose_blocks (hd : 1 ≤ d) (hc : c + 1 = l * d) (hsz : s * d + c = U0.card) (hSs : S.card = s) (hRl : R.card = l)
    (hinc : ∀ i ∈ R, Inc U0 (ms D i)) (hinc' : ∀ i ∈ R, Inc U0 (fun A => ms D i (insert v A)))
    {x : ι → ℝ} (hx : ∀ i ∈ R, avg U0 d (ms D i) ≤ x i) (hR : ∀ i ∈ R, x i ≤ 0.4)
    {rr ρ U A lam θ : ℝ} (n : SelNum rr s l ρ U (∑ i ∈ R, x i) A lam θ) (hA : A = AR D R d v U0)
    (hT : Real.exp (-(lam*U)) ≤ pr (fun _ => 1) (fun _ => d) (fun i A => 1 - ms D i A) S.toList U0) :
    0 < pr (fun C => ind (GoodC D R d l v C)) (fun _ => d) (fun i A => 1 - ms D i A) S.toList U0 := by
  have hl194R := n.l194
  have hl194 : 194 ≤ l := by exact_mod_cast hl194R
  have hdl : 2 * d ≤ l * d := Nat.mul_le_mul_right _ (by omega)
  set g : ι → Finset ℕ → ℝ := fun i A => 1 - ms D i A with hg
  have hg0 : ∀ i A, 0 ≤ g i A := fun i A => by simp only [hg]; linarith [ms_le (D := D) i A]
  have hg1 : ∀ i A, g i A ≤ 1 := fun i A => by simp only [hg]; linarith [ms_nonneg (D := D) i A]
  have hszS : sz (fun _ : ι => d) S.toList = s * d := by rw [sz_const, length_toList, hSs]
  have hsz1 : sz (fun _ : ι => d) S.toList ≤ U0.card := by rw [hszS]; omega
  have hsz2 : U0.card - sz (fun _ : ι => d) S.toList = c := by rw [hszS]; omega
  set π := pr (fun _ => 1) (fun _ => d) g S.toList U0 with hπ
  have hπ0 : 0 < π := (Real.exp_pos _).trans_le hT
  have hcU : c ≤ U0.card := by omega
  have hdU : d ≤ U0.card := by omega
  have hl1 : (l - 1) * d ≤ c := by rw [Nat.sub_mul, one_mul]; omega
  have hlR : ((l-1:ℕ):ℝ) = l - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hl0 : (0:ℝ) < l := by linarith
  have w := n.row
  have hθ0 : 0 ≤ θ := by have := w.θ0; norm_num at *; linarith
  have hT0 : 0 ≤ Real.exp θ - 1 := by linarith [Real.add_one_le_exp θ]
  -- (3)
  have three : ∀ φ : ℝ, 0 ≤ φ → pr (fun C => Real.exp (θ * XR D R d l C - φ * AR D R d v C)) (fun _ => d) g S.toList U0 ≤
      Real.exp (((Real.exp θ - 1) * ρ - (1 - Real.exp (-φ))) * A) * π := by
    intro φ hφ
    refine (pr_le_avg (fun _ => (Real.exp_pos _).le) hg0 hg1 hsz1 hsz2).trans ?_
    have h1 := joint (U := U0) (R := R) (l := l) (c := c) (d := d) (f := ms D) (h := fun i A => ms D i (insert v A))
      (by omega) hRl hd hc hcU ms_nonneg ms_le (fun i _ => ms_nonneg i _) (fun i _ => ms_le i _) hinc hinc' hθ0 hφ
    refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hT (Real.exp_pos _).le))
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h2 : ∑ i ∈ R, avg U0 d (ms D i) ≤ ∑ i ∈ R, x i := sum_le_sum hx
    have h3 := mul_le_mul_of_nonneg_left (h2.trans n.Y_le) hT0
    have hU0 : 0 ≤ U := le_trans (mul_nonneg (by norm_num) n.hs0) n.hU
    have h4 := mul_le_mul_of_nonneg_right w.hT hU0
    have h5 : ∑ i ∈ R, (1 - avg U0 (d-1) (fun A => ms D i (insert v A))) = A := hA.symm
    rw [h5]
    linarith
  have hA0 : 0 ≤ A := by linarith [n.hA]
  -- the first test
  have t1 : pr (fun C => ind (AR D R d v C < 20 * (XR D R d l C + 1 - AR D R d v C / l))) (fun _ => d) g S.toList U0 ≤
      Real.exp (θ + ((Real.exp θ - 1) * ρ - (1 - Real.exp (-(θ/20)))) * A) * π := by
    have hφ : 0 ≤ θ/20 + θ/l := by positivity
    have h1 := three _ hφ
    have h2 : pr (fun C => ind (AR D R d v C < 20 * (XR D R d l C + 1 - AR D R d v C / l))) (fun _ => d) g S.toList U0 ≤
        pr (fun C => Real.exp θ * Real.exp (θ * XR D R d l C - (θ/20 + θ/l) * AR D R d v C)) (fun _ => d) g S.toList U0 := by
      refine pr_mono (fun _ => ind_nonneg _) (fun C => ?_) (fun i _ => hg0 i) (fun i _ A => le_rfl) U0
      by_cases q : AR D R d v C < 20 * (XR D R d l C + 1 - AR D R d v C / l)
      · rw [ind_of q, ← Real.exp_add]
        refine Real.one_le_exp ?_
        have := mul_le_mul_of_nonneg_left q.le hθ0
        have e : θ + (θ * XR D R d l C - (θ/20 + θ/l) * AR D R d v C) =
          (θ * (20 * (XR D R d l C + 1 - AR D R d v C / l)) - θ * AR D R d v C)/20 := by ring
        rw [e]; linarith
      · rw [ind_not q]; positivity
    rw [pr_mul_left] at h2
    refine h2.trans ((mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_)
    rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hπ0.le
    have : Real.exp (-(θ/20 + θ/l)) ≤ Real.exp (-(θ/20)) := Real.exp_le_exp.mpr (by have : 0 ≤ θ/l := by positivity
                                                                                    linarith)
    have := mul_le_mul_of_nonneg_right this hA0
    linarith
  -- the second test
  have t2 : pr (fun C => ind (0.02 * l + 0.24 < XR D R d l C + 1 - AR D R d v C / l)) (fun _ => d) g S.toList U0 ≤
      Real.exp (0.76*θ - 0.02*θ*l + (Real.exp θ - 1) * ρ * A - 0.99*θ*A/l) * π := by
    have hφ : 0 ≤ θ/l := by positivity
    have h1 := three _ hφ
    have h2 : pr (fun C => ind (0.02 * l + 0.24 < XR D R d l C + 1 - AR D R d v C / l)) (fun _ => d) g S.toList U0 ≤
        pr (fun C => Real.exp (0.76*θ - 0.02*θ*l) * Real.exp (θ * XR D R d l C - (θ/l) * AR D R d v C)) (fun _ => d) g S.toList U0 := by
      refine pr_mono (fun _ => ind_nonneg _) (fun C => ?_) (fun i _ => hg0 i) (fun i _ A => le_rfl) U0
      by_cases q : 0.02 * l + 0.24 < XR D R d l C + 1 - AR D R d v C / l
      · rw [ind_of q, ← Real.exp_add]
        refine Real.one_le_exp ?_
        have := mul_le_mul_of_nonneg_left q.le hθ0
        have e : 0.76*θ - 0.02*θ*l + (θ * XR D R d l C - (θ/l) * AR D R d v C) =
          θ * (XR D R d l C + 1 - AR D R d v C / l) - θ * (0.02 * l + 0.24) := by ring
        rw [e]; linarith
      · rw [ind_not q]; positivity
    rw [pr_mul_left] at h2
    refine h2.trans ((mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_)
    rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hπ0.le
    have h3 : 0.99 * (θ/l) ≤ 1 - Real.exp (-(θ/l)) := one_sub_exp hφ (by
      rw [div_le_iff₀ hl0]
      exact w.θ1.trans (le_trans (by norm_num : (1.2:ℝ) ≤ 0.01 * 194) (mul_le_mul_of_nonneg_left hl194R (by norm_num))))
    have := mul_le_mul_of_nonneg_right h3 hA0
    have e : 0.99*θ*A/l = 0.99 * (θ/l) * A := by ring
    rw [e]; linarith
  -- the individual tails
  have t3 : pr (fun C => ∑ j ∈ R, ind (0.594 < avg C d (ms D j))) (fun _ => d) g S.toList U0 ≤ 0.01 * π := by
    refine (pr_le_avg (fun _ => sum_nonneg fun _ _ => ind_nonneg _) hg0 hg1 hsz1 hsz2).trans ?_
    rw [avg_sum]
    refine (sum_le_sum fun j hj => tail_one (C := U0) (F := ms D j) (ms_bounds j) (hinc j hj) hcU hl1 hdU
      ((hx j hj).trans (hR j hj))).trans ?_
    rw [sum_const, hRl, nsmul_eq_mul, hlR]
    exact (tail_num n.hr n.l_big (by linarith [n.hsl, n.hs0]) n.U_le w.lam0 w.hlam).trans
      (mul_le_mul_of_nonneg_left hT (by norm_num))
  -- together
  have hall : π ≤ pr (fun C => ind (GoodC D R d l v C) + (ind (AR D R d v C < 20 * (XR D R d l C + 1 - AR D R d v C / l)) +
      (ind (0.02 * l + 0.24 < XR D R d l C + 1 - AR D R d v C / l) + ∑ j ∈ R, ind (0.594 < avg C d (ms D j)))))
      (fun _ => d) g S.toList U0 := by
    refine pr_mono (fun _ => zero_le_one) (fun C => ?_) (fun i _ => hg0 i) (fun i _ A => le_rfl) U0
    have n1 := ind_nonneg (GoodC D R d l v C)
    have n2 := ind_nonneg (AR D R d v C < 20 * (XR D R d l C + 1 - AR D R d v C / l))
    have n3 := ind_nonneg (0.02 * l + 0.24 < XR D R d l C + 1 - AR D R d v C / l)
    have n4' : ∀ j ∈ R, 0 ≤ ind (0.594 < avg C d (ms D j)) := fun _ _ => ind_nonneg _
    have n4 := sum_nonneg n4'
    by_cases q1 : AR D R d v C < 20 * (XR D R d l C + 1 - AR D R d v C / l)
    · rw [ind_of q1]; linarith
    by_cases q2 : 0.02 * l + 0.24 < XR D R d l C + 1 - AR D R d v C / l
    · rw [ind_of q2]; linarith
    by_cases q3 : ∃ j ∈ R, 0.594 < avg C d (ms D j)
    · obtain ⟨j, hj, q3⟩ := q3
      have := single_le_sum (f := fun j => ind (0.594 < avg C d (ms D j))) n4' hj
      rw [ind_of q3] at this
      linarith
    · push Not at q3
      rw [ind_of (show GoodC D R d l v C from ⟨not_lt.mp q1, not_lt.mp q2, q3⟩)]; linarith
  rw [pr_add, pr_add, pr_add] at hall
  have h5 := mul_le_mul_of_nonneg_right (w.fail n.hA n.hA1 hl194R) hπ0.le
  rw [add_mul] at h5
  norm_num at *; linarith

end Sel
