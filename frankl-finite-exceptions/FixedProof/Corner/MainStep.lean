module

public import FixedProof.Corner.MainTree

@[expose] public section

/-! One step of the descent: radii at a node and at its children. Cheap paths. -/
set_option maxRecDepth 4000
open Finset
namespace Corner
open LargeT
variable {r : ℕ} {δ C κ : ℝ} {P : Dat r}

namespace Env
variable (E : Env δ C P)
include E

variable {x : Nd r} (hx : P.Ok x)
include hx

theorem abs_e (i : Fin r) : |1 - P.ll x i| ≤ 1 := by
  have := E.ll_mem hx i
  have := E.Cchi'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- radius of a row against the radius of its section -/
theorem X_z (i : Fin r) : |P.XX x i - P.zz x i - (1 - P.ll x i) * P.H (x.m - 1) x.D (P.zz x i)| ≤
    C * P.h * min (P.ll x i) |1 - P.ll x i| + C * P.chi := by
  obtain ⟨s, hs⟩ : ∃ s, x.m = s + 1 := ⟨x.m - 1, by have := hx.m1; omega⟩
  obtain ⟨h1, h2⟩ := E.node hx hs i
  have := (E.K.row h1).2.2.2.1 _ h2
  rwa [hs, Nat.add_sub_cancel]

theorem Hz (i : Fin r) : 0 ≤ P.H (x.m - 1) x.D (P.zz x i) ∧ P.H (x.m - 1) x.D (P.zz x i) ≤ 1 / 2 := by
  have h1 := abs_le.mp ((E.K.H1 (E.win_pred hx) (E.rk_z hx i)).trans (mul_le_mul_of_nonneg_right E.Ce' E.N.h0.le))
  have h2 := P.r_inv
  have h3 := E.N.hle
  have h4 := E.N.d1
  have h5 : P.h ≤ 1 / r := by rw [le_div_iff₀ P.r0]; linarith [E.rh]
  constructor <;> linarith

theorem X_z' (i : Fin r) : |P.XX x i - P.zz x i| ≤ |1 - P.ll x i| + C * P.chi := by
  have h1 := E.X_z hx i
  obtain ⟨h2, h3⟩ := E.Hz hx i
  have h4 : |(1 - P.ll x i) * P.H (x.m - 1) x.D (P.zz x i)| ≤ |1 - P.ll x i| * (1 / 2) := by
    rw [abs_mul, abs_of_nonneg h2]; gcongr
  have h5 : C * P.h * min (P.ll x i) |1 - P.ll x i| ≤ 1 / 2 * |1 - P.ll x i| := by
    have h6 : C * P.h ≤ 1 / 2 := by have := mul_le_mul_of_nonneg_left E.N.hle E.C0.le; linarith [E.Cd]
    have h7 := min_le_right (P.ll x i) |1 - P.ll x i|
    have h8 : 0 ≤ min (P.ll x i) |1 - P.ll x i| := le_min (E.ll_mem hx i).1 (abs_nonneg _)
    calc _ ≤ 1 / 2 * min (P.ll x i) |1 - P.ll x i| := by gcongr
      _ ≤ _ := by gcongr
  have h6 := abs_add_le (P.XX x i - P.zz x i - (1 - P.ll x i) * P.H (x.m - 1) x.D (P.zz x i)) ((1 - P.ll x i) * P.H (x.m - 1) x.D (P.zz x i))
  rw [sub_add_cancel] at h6
  linarith

theorem child_D (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2) (i : Fin r) : x.D ≤ (P.child κ x i).D ∧ (P.child κ x i).D ≤ x.D + P.h ∧
    P.Win (x.m - 1) (P.child κ x i).D := by
  have h0 := E.N.h0
  obtain ⟨p0, -⟩ := E.pp_mem hx
  have p2 := E.pp2 hx
  have h1 : 0 ≤ κ * P.h * P.pp x := by positivity
  have h2 : κ * P.h * P.pp x ≤ 1 / 2 * P.h * 2 := by gcongr
  have hD : (P.child κ x i).D = x.D + κ * P.h * P.pp x := rfl
  have hw := E.win_pred hx
  have := E.ett
  have := hx.D1
  have := E.N.hle; have := E.N.d1
  rw [hD]
  exact ⟨by linarith, by linarith, hw.1, by linarith [hw.2.1], by linarith⟩

/-- the radii at a child -/
theorem child_X (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2) (i l : Fin r) :
    |P.XX (P.child κ x i) l - (if l = i then P.zz x l - P.ll x l else P.zz x l)| ≤ C * (κ * P.h * P.pp x) * |1 - P.ll x l| + C * P.chi ∧
    P.Rk (x.m - 1) (P.XX (P.child κ x i) l) ∧
    P.F (x.m - 1) (P.child κ x i).D (P.XX (P.child κ x i) l) = P.mass (x.m - 1) (P.child κ x i).D ((P.child κ x i).S l) := by
  obtain ⟨s, hs⟩ : ∃ s, x.m = s + 1 := ⟨x.m - 1, by have := hx.m1; omega⟩
  have hs1 : x.m - 1 = s := by omega
  obtain ⟨d1, d2, hw⟩ := E.child_D hx hκ hκ1 i
  have hD : (P.child κ x i).D - x.D = κ * P.h * P.pp x := by change x.D + κ * P.h * P.pp x - x.D = _; ring
  obtain ⟨a1, a2⟩ := (E.K.row (E.node hx hs l).1).2.2.2.2.1 _ d1 d2
  rw [hD] at a1 a2
  have hXz := E.X_z' hx l
  have he := E.abs_e hx l
  have hc := E.Cchi'
  have hl := E.ll_mem hx l
  have hX := abs_le.mp (hx.rX l)
  have ett := E.ett
  have hq := P.r_inv
  have hxs : P.x x.m = P.x s + 1 / r := by rw [hs, P.x_succ]
  have small : C * (κ * P.h * P.pp x) * |1 - P.ll x l| ≤ 1 := by
    have h1 : κ * P.h * P.pp x ≤ P.h := by linarith
    have h2 : C * P.h ≤ 1 := by have := mul_le_mul_of_nonneg_left E.N.hle E.C0.le; linarith [E.Cd]
    have h0 : 0 ≤ κ * P.h * P.pp x := by have := E.N.h0; have := (E.pp_mem hx).1; positivity
    have := E.C0
    have := E.N.h0
    calc _ ≤ C * P.h * 1 := by gcongr
      _ ≤ _ := by linarith
  have mrs := hx.tm.sub l
  rw [hs] at mrs
  rw [hs1] at hw ⊢
  have key : ∀ T : Finset (Finset ℕ), T ⊆ (range s).powerset → ∀ z₀ z' : ℝ, |z₀ - P.zz x l| ≤ 1.1 →
      |z' - z₀| ≤ C * (κ * P.h * P.pp x) * |1 - P.ll x l| + C * P.chi →
      P.F s (P.child κ x i).D z' = ∑ j ∈ range (s + 1), P.W s (P.child κ x i).D j * prop s T j →
      |P.rad s (P.child κ x i).D (P.mass s (P.child κ x i).D T) - z₀| ≤ C * (κ * P.h * P.pp x) * |1 - P.ll x l| + C * P.chi ∧
      P.Rk s (P.rad s (P.child κ x i).D (P.mass s (P.child κ x i).D T)) ∧
      P.F s (P.child κ x i).D (P.rad s (P.child κ x i).D (P.mass s (P.child κ x i).D T)) = P.mass s (P.child κ x i).D T := by
    intro T hT z₀ z' h1 h2 h3
    rw [← mass_eq P s _ hT] at h3
    have hR : P.Rk s z' := by
      have b1 := abs_le.mp h1; have b2 := abs_le.mp h2; have b3 := abs_le.mp hXz
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [E.rad_eq hw hR h3]
    exact ⟨h2, hR, h3⟩
  have hS : (P.child κ x i).S l = if l = i then plus s (x.S l) else minus s (x.S l) := by
    change (if l = i then plus (x.m - 1) (x.S l) else minus (x.m - 1) (x.S l)) = _
    rw [hs1]
  have hXX : P.XX (P.child κ x i) l = P.rad s (P.child κ x i).D (P.mass s (P.child κ x i).D ((P.child κ x i).S l)) := by
    change P.rad (x.m - 1) _ (P.mass (x.m - 1) _ _) = _; rw [hs1]
  rw [hXX, hS]
  by_cases hli : l = i
  · rw [if_pos hli, if_pos hli]
    obtain ⟨y', h1, h2⟩ := a2
    refine key _ (plus_sub _ _) _ y' ?_ h1 h2
    rw [show P.zz x l - P.ll x l - P.zz x l = -P.ll x l by ring, abs_neg, abs_of_nonneg hl.1]; linarith
  · rw [if_neg hli, if_neg hli]
    obtain ⟨z', h1, h2⟩ := a1
    refine key _ (minus_sub _ _) _ z' ?_ h1 h2
    rw [sub_self, abs_zero]; norm_num

omit hx in
/-- a path of small cost -/
theorem path {V : ℝ} (hV : 0 < V) (k : ℕ) (x : Nd r) (h : P.cost κ k x + V * P.bad κ k x < V) :
    ∃ y : ℕ → Nd r, y 0 = x ∧ (∀ j ≤ k, P.Ok (y j) ∧
      ∑ i ∈ range j, P.gam (y i) + (P.cost κ (k - j) (y j) + V * P.bad κ (k - j) (y j)) ≤ P.cost κ k x + V * P.bad κ k x) ∧
      ∀ j < k, ∃ i, y (j + 1) = P.child κ (y j) i := by
  induction k generalizing x with
  | zero =>
    have hx : P.Ok x := ok_of_bad (k := 0) (κ := κ) (by
      have := E.cost_nonneg κ 0 x
      by_contra hcon; push Not at hcon
      have := mul_le_mul_of_nonneg_left hcon hV.le
      linarith)
    refine ⟨fun _ => x, rfl, fun j hj => ⟨hx, ?_⟩, fun j hj => absurd hj (by omega)⟩
    obtain rfl : j = 0 := by omega
    simp
  | succ k ih =>
    have hx : P.Ok x := ok_of_bad (k := k + 1) (κ := κ) (by
      have := E.cost_nonneg κ (k + 1) x
      by_contra hcon; push Not at hcon
      have := mul_le_mul_of_nonneg_left hcon hV.le
      linarith)
    have e : P.cost κ (k + 1) x + V * P.bad κ (k + 1) x =
        ∑ i, P.pr x i * (P.gam x + (P.cost κ k (P.child κ x i) + V * P.bad κ k (P.child κ x i))) := by
      rw [cost_succ hx, bad_succ hx]
      simp only [mul_add, sum_add_distrib]
      rw [← sum_mul, pr_sum, one_mul, mul_sum, add_assoc]
      congr 2; exact sum_congr rfl fun i _ => by ring
    obtain ⟨i, hi⟩ : ∃ i, P.gam x + (P.cost κ k (P.child κ x i) + V * P.bad κ k (P.child κ x i)) ≤
        P.cost κ (k + 1) x + V * P.bad κ (k + 1) x := by
      by_contra hcon; push Not at hcon
      have hne : (univ : Finset (Fin r)).Nonempty := ⟨⟨0, by have := P.r3; omega⟩, mem_univ _⟩
      have h1 : ∑ i, P.pr x i * (P.cost κ (k + 1) x + V * P.bad κ (k + 1) x) <
          ∑ i, P.pr x i * (P.gam x + (P.cost κ k (P.child κ x i) + V * P.bad κ k (P.child κ x i))) :=
        sum_lt_sum_of_nonempty hne fun i _ => mul_lt_mul_of_pos_left (hcon i)
          (lt_of_lt_of_le (by have := P.r0; positivity) (E.pr_ge hx i))
      rw [← sum_mul, pr_sum, one_mul, ← e] at h1
      exact absurd h1 (lt_irrefl _)
    have g0 := (E.gam_ge hx).2.2.2
    obtain ⟨y, y0, y1, y2⟩ := ih (P.child κ x i) (by linarith)
    refine ⟨fun j => Nat.casesOn j x y, rfl, fun j hj => ?_, fun j hj => ?_⟩
    · cases j with
      | zero => refine ⟨hx, ?_⟩; simp
      | succ j =>
        obtain ⟨h1, h2⟩ := y1 j (by omega)
        refine ⟨h1, ?_⟩
        rw [sum_range_succ', Nat.add_sub_add_right]
        change ∑ i ∈ range j, P.gam (y i) + P.gam x + _ ≤ _
        linarith
    · cases j with
      | zero => exact ⟨i, y0⟩
      | succ j => exact y2 j (by omega)

end Env
end Corner
