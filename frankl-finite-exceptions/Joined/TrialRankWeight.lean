module

public import Joined.TrialAllowedStep

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def trialPartScore {α β : Type*} (c : α → ℝ) (d : β → ℝ) (P : ℝ)
    (X : Finset α) (U : Finset β) : ℝ := ((∑ x ∈ X, c x) + ∑ y ∈ U, d y)/P

noncomputable def trialRankWeight {α β : Type*} (c : α → ℝ) (d : β → ℝ) (P : ℝ)
    (weight : ℝ → ℝ → ℝ) (z : ℤ) (X Y : Finset α) (U V : Finset β) : ℝ :=
  let x := trialPartScore c d P X U
  let y := trialPartScore c d P Y V
  P * (weight (x-y) (z/P-x-y) - weight (x-y) (z/P-x-y-1/P))

theorem trial_shift_at_boundary {α β : Type*} [DecidableEq α] [DecidableEq β]
    (c : α → ℝ) (d : β → ℝ) (P : ℝ) (X : Finset α) (U : Finset β)
    (p : α) (r : β) (hp : p ∈ X) (hr : r ∉ U) :
    trialPartScore c d P (X.erase p) (insert r U) =
      trialPartScore c d P X U + (d r-c p)/P := by
  unfold trialPartScore
  rw [sum_erase_eq_sub hp,sum_insert hr]
  ring

theorem trial_rank_eval {α β : Type*} (c : α → ℝ) (d : β → ℝ) (P : ℝ)
    (weight : ℝ → ℝ → ℝ) (z : ℤ) (X Y X' : Finset α) (U V U' : Finset β) (s : ℝ)
    (hs : trialPartScore c d P X' U' = trialPartScore c d P X U + s) :
    let x := trialPartScore c d P X U
    let y := trialPartScore c d P Y V
    let w := (x,(z : ℝ)/P-x) + (-y,-y) + s • ((1,-1) : ℝ × ℝ)
    P * (weight w.1 w.2 - weight w.1 (w.2 - 1/P)) =
      trialRankWeight c d P weight z X' Y U' V := by
  simp only [trialRankWeight,hs,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul]
  congr 3 <;> ring

end Window.Pairs
