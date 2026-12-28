module

public import Joined.Recover.LocalTiltPenalty
public import Joined.Recover.TiltSelection

@[expose] public section

open Finset

namespace Window.Recover

noncomputable def TiltSelection.volume {a : Parameters} {D : Family a.n} {J : ℕ} {H s ε η : ℝ}
    (sel : TiltSelection a D J H s ε η) : ℝ :=
  (∑ x, sel.leftWeight x)+(∑ x, sel.rightWeight x)

theorem TiltSelection.volume_nonneg {a : Parameters} {D : Family a.n} {J : ℕ} {H s ε η : ℝ}
    (sel : TiltSelection a D J H s ε η) : 0 ≤ sel.volume :=
  add_nonneg (sum_nonneg fun x _ => (sel.leftBounds x).1)
    (sum_nonneg fun x _ => (sel.rightBounds x).1)

set_option maxHeartbeats 1200000 in
/-- The price moment loses a fixed multiple of the total weight. The
only correction is for the at most `r` exceptional right weights. -/
theorem tilt_selection_penalty {a : Parameters} {D : Family a.n} {J Y : ℕ} {H s ε η : ℝ}
    (sel : TiltSelection a D J H s ε η) (hs : LocalRankSetup a J Y)
    (hr : 0 < a.r)
    (hC₁ : let b := Split.pure a J; let L := centeredRankSlope b
      3*a.ϑ^2 ≤ (1-b.α)*L^2*Real.exp (min 0 L))
    (hC₂ : let b := Split.pure a J; let L := centeredRankSlope b
      3*a.ϑ^2 ≤ (1+b.β)*(-L)^2*Real.exp (min 0 (-L)))
    (hE₁ : let b := Split.pure a J
      tiltIncrement (1-b.α) (centeredRankSlope b) 1 ≤ 3*a.ϑ^2/8)
    (hE₂ : let b := Split.pure a J
      tiltIncrement (1+b.β) (-centeredRankSlope b) 1 ≤ 3*a.ϑ^2/8) :
    let b := Split.pure a J
    expectation (b.rank 0) (fun X => Real.exp (-centeredRankSlope b*sel.noise X)) ≤
      Real.exp ((3/4 : ℝ)*a.ϑ^2-(3/8 : ℝ)*a.ϑ^2*sel.volume/(a.r : ℝ)) := by
  classical
  dsimp only
  let b := Split.pure a J
  let L := centeredRankSlope b
  let v := a.ϑ
  let φ := sel.leftWeight
  let ψ := sel.rightWeight
  have hr' : (0 : ℝ) < a.r := by exact_mod_cast hr
  have hNp : 0 < b.N := Nat.sub_pos_of_lt hs.cut_lt
  have hA : 0 ≤ 1-b.α := by
    have hh : 0 ≤ (a.r : ℝ)*b.K/b.m := by positivity
    change 0 ≤ 1-(1-(a.r : ℝ)*(b.K/b.m : ℝ))
    have he : (a.r : ℝ)*b.K/b.m=(a.r : ℝ)*(b.K/b.m : ℝ) := by ring
    rw [he] at hh
    linarith only [hh]
  have hB : 0 ≤ 1+b.β := by
    change 0 ≤ 1+((a.r : ℝ)*(b.g/b.N : ℝ)-1)
    have hh : 0 ≤ (a.r : ℝ)*(b.g/b.N : ℝ) := by positivity
    linarith only [hh]
  have hLeft : ((univ : Finset (Fin b.m)).filter (fun x => 1/2 < φ x)).card ≤ 0 := by
    have he : ((univ : Finset (Fin b.m)).filter (fun x => 1/2 < φ x))=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact ((mem_filter.mp hx).2).not_ge (sel.leftBounds x).2
    rw [he,card_empty]
  have h₁ := tilt_penalty_on_labels (univ : Finset (Fin b.m)) φ
    (fun x _ => ⟨(sel.leftBounds x).1,(sel.leftBounds x).2.trans (by norm_num)⟩)
    hA (by positivity : 0 ≤ 3*v^2) hC₁ hE₁ 0 hLeft
  have h₂ := tilt_penalty_on_labels (univ : Finset (Fin (a.n-width a J))) ψ
    (fun x _ => sel.rightBounds x) hB (by positivity : 0 ≤ 3*v^2) hC₂ hE₂ a.r sel.rightExceptions
  have he := rank_tilt_profile b hs.cut_lt.le hs.cut_pos hNp hs.inside_le hs.inside_lt.le
    hs.outside_lt.le hr φ ψ L sel.noise (sel.splitNoise _)
  refine he.trans (Real.exp_le_exp.mpr ?_)
  rw [div_le_iff₀ hr']
  have hSum := add_le_add h₁ h₂
  have hh : (∑ i, tiltIncrement (1-b.α) L (φ i))+
      (∑ i, tiltIncrement (1+b.β) (-L) (ψ i)) ≤
        (3/4 : ℝ)*v^2*(a.r : ℝ)-(3/8 : ℝ)*v^2*((∑ x, φ x)+(∑ x, ψ x)) := by
    refine hSum.trans_eq ?_
    rw [Nat.cast_zero]
    simp only [φ,ψ,b,Split.pure,Split.N]
    ring_nf <;> ac_rfl
  refine hh.trans_eq ?_
  change _ = ((3/4 : ℝ)*v^2-(3/8 : ℝ)*v^2*((∑ x, φ x)+(∑ x, ψ x))/(a.r : ℝ))*(a.r : ℝ)
  field_simp [hr'.ne'] <;> ring

end Window.Recover
