module

public import KochNarayan.Columns

@[expose] public section

namespace KN.Net
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] (M : Net V)

def slack (c : Bool) (x : V) :=
  M.L c + ∑ w ∈ M.X c, (M.k c x - M.k c w)

def cap (c : Bool) :=
  if M.r (!c) = 0 then (0:ℤ) else if M.a c = 2 then 1 else 2

variable {M} {c : Bool} {x j : V}

/-- The gap from the largest k pays for half the private misses of each
eligible witness. A witness with two center neighbors and z ≥ 2 has
gap at least z−1. -/
lemma fee_bound (hx : x ∈ M.X c) (pos : 1 ≤ M.k c x)
    (top : ∀ w ∈ M.X c, M.k c w ≤ M.k c x) :
    (∑ j ∈ M.A (!c), M.rescue c x j) ≤ 2*M.slack c x := by
  have h : ∀ j, M.pot c j false + M.pot c j true =
      ∑ w ∈ M.X c, ∑ v ∈ M.pool j, M.fee c w v := by
    intro j
    unfold pot
    rw [sum_filter,sum_filter,← sum_add_distrib]
    exact sum_congr rfl fun w _ => by by_cases e : M.wired w j <;> simp [e]
  unfold rescue slack
  simp_rw [add_assoc,h]
  rw [sum_add_distrib,← mul_sum,sum_comm (s:=M.A (!c)) (t:=M.I x),
    sum_comm (s:=M.A (!c)) (t:=M.X c),mul_add,mul_sum (s:=M.X c)]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (inside (mx.mp hx).1) (fun i hi _ => sum_nonneg fun j hj => loss_nn hi hj)) (by decide)
  apply sum_le_sum
  intro w hw
  by_cases e : M.d w = 2 ∧ 2 ≤ M.z c w
  · have h : (∑ j ∈ M.A (!c), ∑ v ∈ M.pool j, M.fee c w v) = M.z c w := by
      simp only [fee,e.1,e.2,true_and]; rfl
    rw [h]
    have := M.z_le c w
    unfold k at *
    omega
  have f : ∀ v, M.fee c w v = 0 := fun v => no (fun h => e ⟨h.1,h.2.1⟩)
  simp only [f,sum_const_zero]
  have := top w hw
  omega

/-- Charge each column a multiple u of its misses from x. For total z of
1, 2, 3, or at least 4 use respectively 4, 2, 1, or 0 doubled units per
miss. When a = 2 the first rate drops to 2, which gives strictness. -/
lemma deficit (hx : x ∈ M.X c) (pos : 1 ≤ M.k c x)
    (top : ∀ w ∈ M.X c, M.k c w ≤ M.k c x) :
    M.k c x * M.alpha (!c) ≤ M.slack c x + M.cap c := by
  let z := M.z c x
  let u : ℤ := if z ≥ 4 then 0 else if z = 3 then 1 else if z = 2 then 2
    else if M.a c = 2 then 2 else 4
  have cost : z ≤ M.d x - M.k c x := by unfold k; have := M.z_le c x; unfold z; omega
  have da' := da hx
  have nn : 0 ≤ u := by unfold u; split_ifs <;> omega
  have per : ∀ j ∈ M.A (!c),
      2*(M.k c x*M.excess j) ≤ M.rescue c x j + u*M.miss x j := by
    intro j hj
    have ne := ex_nn hj
    have m := M.miss_nn x j
    have mz : M.miss x j ≤ z := pay hj (fun _ _ => M.miss_nn _ _)
    have free := rescueNN hx hj
    have nu := mul_nonneg nn m
    by_cases e : M.excess j = 0
    · rw [e]; linarith
    by_cases f : M.miss x j = 0
    · have := zeroMiss hx hj f
      nlinarith [mul_le_mul_of_nonneg_right (M.kd c x) ne]
    have b := column hx hj
    have diff := mul_nonneg (show 0 ≤ M.d x-1-M.k c x by omega)
      (show 0 ≤ M.excess j-1 by omega)
    have d : 2*(M.k c x*M.excess j) ≤ M.rescue c x j +
        2*(4-z-bit (M.miss x j = 1)) := by linarith
    by_cases h : z = 1 ∧ M.a c = 2
    · have t := twoColumn hx hj h.2 (by omega)
      have ku : M.k c x = 1 := by omega
      have uu : u = 2 := by simp [u,h.1,h.2]
      rw [ku,uu]; linarith [show 1 ≤ M.miss x j by omega]
    apply d.trans; apply (add_le_add_iff_left _).mpr
    by_cases me : M.miss x j = 1
    · rw [yes me,me,mul_one]
      unfold u; split_ifs <;> omega
    rw [no me]
    unfold u; split_ifs <;> omega
  have s := sum_le_sum per
  rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum] at s
  have total : u*z ≤ 2*M.cap c ∨ M.r (!c) = 0 := by
    by_cases h : M.r (!c) = 0
    · exact .inr h
    left
    have : 0 ≤ z := M.z_nn c x
    rw [cap,if_neg h]
    unfold u; split_ifs <;> omega
  have fees := fee_bound hx pos top
  change 2*(M.k c x*M.alpha (!c)) ≤ _ + u*z at s
  rcases total with t|t
  · omega
  have h : M.alpha (!c) = 0 := by
    have := M.alpha_nn (!c); unfold r at t; omega
  have p := sum_nonneg (s:=M.A (!c)) (fun j hj => rescueNN hx hj)
  rw [h,mul_zero,cap,if_pos t]
  omega

end
end KN.Net
