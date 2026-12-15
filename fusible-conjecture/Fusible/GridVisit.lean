module

public import Fusible.CellGrade

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-- If a lower fusible base is on the current precision grid, the next
cell cannot skip it. The next cell has weakly greater precision. -/
private theorem step_toward {a y : ℚ} (fa : IsFusible a) (fy : IsFusible y)
    (ha : 0 ≤ a) (lt : a < y) (n : ℕ) (ga : EnxLimit.Grid a (hmax y+n+1)) :
    ∃ b m, IsFusible b ∧ a ≤ b ∧ b < y ∧ T (cellR y n) = cellR b m ∧
      hmax y+n+1 ≤ hmax b+m+1 := by
  by_cases hs : IsSucc y
  · obtain ⟨b,fb,he⟩ := hs
    have hb : hmax y = hmax b+1 := he ▸ hmax_succ fb
    refine ⟨b,n+1,fb,?_,by linarith [gapOf_pos b],?_,by omega⟩
    · by_contra! h
      exact (succ_eq fb).2 a fa ⟨h,by change a < b+gapOf b; rwa [← he]⟩
    · rw [T_cellR fy, SE1.gap_half hb, he]; unfold cellR; ring
  · let M := hmax y+n+1
    have gy : EnxLimit.Grid y M := Splits.gridF fy (by dsimp [M]; omega)
    have fb := limit_sub_grid fy (by linarith) hs gy
    have lb := gStep ga gy lt
    exact ⟨_, 0, fb, by linarith, sub_lt_self _ (by positivity),
      by rw [T_cellR fy]; unfold cellR M gapOf; ring,
      by have := sub_grid_unit_height fy n fb; dsimp [M] at *; omega⟩

/-- A pure path visits every lower fusible base on its starting precision
grid. The elapsed time is positive for a strictly lower base. -/
theorem pure_grid_visit {a y : ℚ} (fa : IsFusible a) (fy : IsFusible y) (ha : 0 ≤ a)
    (le : a ≤ y) (n : ℕ) (ga : EnxLimit.Grid a (hmax y+n+1)) :
    ∃ d m, T^[d] (cellR y n) = cellR a m ∧ hmax y+n+1 ≤ hmax a+m+1 ∧ (a < y → 0 < d) := by
  suffices aux : ∀ s : {z : ℚ // IsFusible z}, a ≤ s.val → ∀ n,
      EnxLimit.Grid a (hmax s.val+n+1) →
      ∃ d m, T^[d] (cellR s.val n) = cellR a m ∧ hmax s.val+n+1 ≤ hmax a+m+1 ∧
        (a < s.val → 0 < d) from aux ⟨y,fy⟩ le n ga
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    intro lo n grid
    rcases lo.eq_or_lt with eq | lt
    · exact ⟨0,n,by rw [eq]; rfl,by rw [eq],by intro h; linarith⟩
    · obtain ⟨b,m,fb,hb,hlt,step,prec⟩ := step_toward fa s.property ha lt n grid
      obtain ⟨d,j,atCell,score,-⟩ := rec ⟨b,fb⟩ hlt hb m (gUp grid prec)
      exact ⟨d+1,j,by rw [Function.iterate_succ_apply,step]; exact atCell,prec.trans score,by omega⟩

/-- The same visit with a height account. All decreasing points lie
strictly below the induction parent, so each transition costs one. -/
theorem pure_grid_visit_price {P a y : ℚ} (ih : IH P) (fa : IsFusible a) (fy : IsFusible y)
    (ha : 0 < a) (le : a ≤ y) (n : ℕ) (ga : EnxLimit.Grid a (hmax y+n+1))
    (hp : cellR y n < P) :
    ∃ m, hmax y+n+1 ≤ hmax a+m+1 ∧ cellR a m < P ∧
      hmax (cellR a m) ≤ hmax (cellR y n) ∧ (a < y → hmax (cellR a m) < hmax (cellR y n)) := by
  suffices aux : ∀ s : {z : ℚ // IsFusible z}, a ≤ s.val → ∀ n,
      EnxLimit.Grid a (hmax s.val+n+1) → cellR s.val n < P →
      ∃ m, hmax s.val+n+1 ≤ hmax a+m+1 ∧ cellR a m < P ∧
        hmax (cellR a m) ≤ hmax (cellR s.val n) ∧
        (a < s.val → hmax (cellR a m) < hmax (cellR s.val n)) from aux ⟨y,fy⟩ le n ga hp
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    intro lo n grid hp
    rcases lo.eq_or_lt with eq | lt
    · exact ⟨n,by rw [eq],by rwa [eq],by rw [eq],by intro h; linarith⟩
    · obtain ⟨b,m,fb,hb,hlt,step,prec⟩ := step_toward fa s.property ha.le lt n grid
      have fcell : IsFusible (cellR s.val n) := (Theorem6.edge_limit s.property (by linarith) n).1
      have dsmall : gapOf s.val / 2^n ≤ gapOf s.val := div_le_self (gapOf_pos _).le (one_le_pow₀ (by norm_num))
      have h1 : 1 ≤ cellR s.val n := by unfold cellR; linarith
      have hs := (ih _ fcell hp _ _ _ (strip_spec h1)).2
      change hmax (cellR s.val n) = hmax (T (cellR s.val n))+1 at hs
      have less := T_lt h1
      rw [step] at less hs
      obtain ⟨j,score,hp',price,-⟩ := rec ⟨b,fb⟩ hlt hb m (gUp grid prec) (less.trans hp)
      change hmax (cellR a j) ≤ hmax (cellR b m) at price
      exact ⟨j,prec.trans score,hp',by omega,by omega⟩
end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.pure_grid_visit
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.pure_grid_visit_price
