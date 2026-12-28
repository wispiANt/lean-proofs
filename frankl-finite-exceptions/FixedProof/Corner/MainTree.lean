module

public import FixedProof.Corner.MainEnv

@[expose] public section

/-! Signs and sizes in the tree of the descent. -/
set_option maxRecDepth 4000
open Finset
namespace Corner
open LargeT
variable {r : ℕ} {δ C κ : ℝ} {P : Dat r}

namespace Env
variable (E : Env δ C P)
include E

theorem rh : r * P.h ≤ 1 / 1000 := by
  have : r * P.h ≤ r * (C * δ) := by
    have h1 : 1 * δ ≤ C * δ := mul_le_mul_of_nonneg_right E.K.C1 E.N.d0.le
    exact mul_le_mul_of_nonneg_left (by linarith [E.N.hle]) P.r0.le
  linarith [E.rCd]

theorem Ce0 : C * P.et ≤ 1 / 3000 := E.Ce'

theorem Cchi' : C * P.chi ≤ 1 / 3000 := E.Cchi.trans E.Cd

variable {x : Nd r} (hx : P.Ok x)
include hx

theorem ll_mem (i : Fin r) : 0 ≤ P.ll x i ∧ P.ll x i ≤ 1 + C * P.chi := by
  obtain ⟨s, hs⟩ : ∃ s, x.m = s + 1 := ⟨x.m - 1, by have := hx.m1; omega⟩
  have := E.K.row (E.node hx hs i).1
  exact ⟨this.1, this.2.1⟩

theorem pp_eq : P.pp x = (∑ i, P.ll x i) / r :=
  max_eq_right (div_nonneg (sum_nonneg fun i _ => (E.ll_mem hx i).1) P.r0.le)

theorem avg_le {f : Fin r → ℝ} {M : ℝ} (h : ∀ i, f i ≤ M) : (∑ i, f i) / r ≤ M := by
  rw [div_le_iff₀ P.r0]
  refine (sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

theorem le_avg {f : Fin r → ℝ} {M : ℝ} (h : ∀ i, M ≤ f i) : M ≤ (∑ i, f i) / r := by
  rw [le_div_iff₀ P.r0]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => h i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

theorem pp_mem : 0 ≤ P.pp x ∧ P.pp x ≤ 1 + C * P.chi :=
  ⟨le_max_left _ _, by rw [E.pp_eq hx]; exact E.avg_le hx fun i => (E.ll_mem hx i).2⟩

theorem pp2 : P.pp x ≤ 2 := by linarith [(E.pp_mem hx).2, E.Cchi']

omit hx in
theorem E0_eq : P.E0 x = max 0 (1 - (∑ i, P.ll x i) / r) := by
  unfold Dat.E0
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sub_div, div_self P.r0.ne']

omit hx in
theorem E0_nonneg : 0 ≤ P.E0 x := le_max_left _ _

/-- `1 - l_i ≤ r E₀ + small` -/
theorem e_le (i : Fin r) : 1 - P.ll x i ≤ r * P.E0 x + r * (C * P.chi) := by
  have h1 : 1 - (∑ l, P.ll x l) / r ≤ P.E0 x := by rw [E.E0_eq]; exact le_max_right _ _
  have hr := P.r0
  have h2 := mul_le_mul_of_nonneg_left h1 hr.le
  have h3 : ∑ l, (1 + C * P.chi - P.ll x l) = r * (1 + C * P.chi) - ∑ l, P.ll x l := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h4 := single_le_sum (f := fun l => 1 + C * P.chi - P.ll x l) (fun l _ => sub_nonneg.mpr (E.ll_mem hx l).2) (mem_univ i)
  rw [h3] at h4
  have h5 : (r:ℝ) * (1 - (∑ l, P.ll x l) / r) = r - ∑ l, P.ll x l := by field_simp
  rw [h5] at h2
  have : 0 ≤ C * P.chi := mul_nonneg E.C0.le E.N.chi0.le
  linarith

theorem rk_z (i : Fin r) : P.Rk (x.m - 1) (P.zz x i) := by
  obtain ⟨s, hs⟩ : ∃ s, x.m = s + 1 := ⟨x.m - 1, by have := hx.m1; omega⟩
  have := (E.node hx hs i).1.rz
  rwa [hs, Nat.add_sub_cancel]

theorem win_pred : P.Win (x.m - 1) x.D := by
  obtain ⟨s, hs⟩ : ∃ s, x.m = s + 1 := ⟨x.m - 1, by have := hx.m1; omega⟩
  have := (E.win_ok hx hs).1
  rwa [hs, Nat.add_sub_cancel]

theorem win_self : P.Win x.m x.D := by
  obtain ⟨s, hs⟩ : ∃ s, x.m = s + 1 := ⟨x.m - 1, by have := hx.m1; omega⟩
  have := (E.win_ok hx hs).2
  rwa [hs]

theorem pr_near (i : Fin r) : |P.pr x i - 1 / r| ≤ P.h / 10 := by
  have hh := E.N.h0
  have hH : ∀ l, |P.H (x.m - 1) x.D (P.zz x l) - 1 / r| ≤ 1 / 3000 * P.h := fun l =>
    (E.K.H1 (E.win_pred hx) (E.rk_z hx l)).trans (mul_le_mul_of_nonneg_right E.Ce' hh.le)
  have a1 := E.avg_le hx fun l => (show P.H (x.m - 1) x.D (P.zz x l) ≤ 1 / r + 1 / 3000 * P.h by linarith [(abs_le.mp (hH l)).2])
  have a2 := E.le_avg hx fun l => (show 1 / r - 1 / 3000 * P.h ≤ P.H (x.m - 1) x.D (P.zz x l) by linarith [(abs_le.mp (hH l)).1])
  have hc := E.Cchi'
  have b1 := E.avg_le hx fun l => (show 1 - P.ll x l ≤ 1 by linarith [(E.ll_mem hx l).1])
  have b2 := E.le_avg hx fun l => (show -(1 / 3000) ≤ 1 - P.ll x l by linarith [(E.ll_mem hx l).2])
  have c1 := abs_le.mp (hH i)
  have c2 := E.ll_mem hx i
  unfold Dat.pr
  obtain ⟨u, hu⟩ : ∃ u, u = (1 - P.ll x i) - (∑ l, (1 - P.ll x l)) / r := ⟨_, rfl⟩
  rw [← hu]
  have u1 := mul_le_mul_of_nonneg_left (show u ≤ 1.1 by rw [hu]; linarith) hh.le
  have u2 := mul_le_mul_of_nonneg_left (show -1.1 ≤ u by rw [hu]; linarith) hh.le
  exact abs_le.mpr ⟨by linarith [c1.1], by linarith [c1.2]⟩

theorem pr_ge (i : Fin r) : 1 / (2 * r) ≤ P.pr x i := by
  have h1 := (abs_le.mp (E.pr_near hx i)).1
  have h2 := E.rh
  have hr := P.r0
  have h3 : P.h ≤ 1 / (2 * r) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h4 : 1 / (r:ℝ) = 2 * (1 / (2 * r)) := by field_simp
  linarith [E.N.h0]

theorem pr_nonneg (i : Fin r) : 0 ≤ P.pr x i :=
  le_trans (by have := P.r0; positivity) (E.pr_ge hx i)

theorem gam_ge : P.h * P.pp x * P.E0 x ≤ P.gam x ∧ P.E0 x * max 0 (P.g (x.m - 1) x.D) ≤ P.gam x ∧
    P.pp x * max 0 (P.G (x.m - 1) x.D) ≤ P.gam x ∧ 0 ≤ P.gam x := by
  have h1 : 0 ≤ P.h * P.pp x * P.E0 x := mul_nonneg (mul_nonneg E.N.h0.le (E.pp_mem hx).1) E.E0_nonneg
  have h2 : 0 ≤ P.E0 x * max 0 (P.g (x.m - 1) x.D) := mul_nonneg E.E0_nonneg (le_max_left _ _)
  have h3 : 0 ≤ P.pp x * max 0 (P.G (x.m - 1) x.D) := mul_nonneg (E.pp_mem hx).1 (le_max_left _ _)
  unfold Dat.gam
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

omit hx in
theorem cost_nonneg (κ : ℝ) (k : ℕ) (x : Nd r) : 0 ≤ P.cost κ k x := by
  induction k generalizing x with
  | zero => exact le_rfl
  | succ k ih =>
    unfold Dat.cost
    split
    · rename_i hx
      exact add_nonneg (E.gam_ge hx).2.2.2 (sum_nonneg fun i _ => mul_nonneg (E.pr_nonneg hx i) (ih _))
    · exact le_rfl

omit hx in
theorem bad_nonneg (κ : ℝ) (k : ℕ) (x : Nd r) : 0 ≤ P.bad κ k x := by
  induction k generalizing x with
  | zero => unfold Dat.bad; split <;> norm_num
  | succ k ih =>
    unfold Dat.bad
    split
    · rename_i hx
      exact sum_nonneg fun i _ => mul_nonneg (E.pr_nonneg hx i) (ih _)
    · norm_num

end Env

theorem ok_of_bad {k : ℕ} {x : Nd r} (h : P.bad κ k x < 1) : P.Ok x := by
  by_contra hx
  cases k <;> · unfold Dat.bad at h; rw [if_neg hx] at h; exact absurd h (lt_irrefl _)

theorem cost_succ {k : ℕ} {x : Nd r} (hx : P.Ok x) : P.cost κ (k + 1) x = P.gam x + ∑ i, P.pr x i * P.cost κ k (P.child κ x i) := by
  conv_lhs => unfold Dat.cost
  rw [if_pos hx]

theorem bad_succ {k : ℕ} {x : Nd r} (hx : P.Ok x) : P.bad κ (k + 1) x = ∑ i, P.pr x i * P.bad κ k (P.child κ x i) := by
  conv_lhs => unfold Dat.bad
  rw [if_pos hx]

end Corner
