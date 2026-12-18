module

public import EF.WeightedGap

@[expose] public section
-- Four draws. Adapted from ThreeWise.Sampling.

open Finset EMC
noncomputable section
namespace ThreeWise.Four

variable {α : Type*} [DecidableEq α] {s U : Finset α} {k l : ℕ}

private theorem avg_swap {β : Type*} (A : Finset β) (f : β → β → ℝ) :
    avg A (fun X => avg A (f X)) = avg A (fun Y => avg A fun X => f X Y) := by
  simp only [avg, ← sum_div]
  rw [sum_comm]

def experiment (U : Finset α) (k l : ℕ)
    (f : Finset α → Finset α → Finset α → Finset α → Finset α → ℝ) :=
  avg (layer k U) fun X => avg (layer k U) fun Y => avg (layer k U) fun Z =>
    avg (layer k U) fun T => avg (layer l ((((U \ X) \ Y) \ Z) \ T)) (f X Y Z T)

private theorem swap12 (U : Finset α) (k l : ℕ)
    (f : Finset α → Finset α → Finset α → Finset α → Finset α → ℝ) :
    experiment U k l f = experiment U k l (fun X Y Z => f Y X Z) := by
  unfold experiment
  rw [avg_swap]
  refine avg_congr fun X _ => avg_congr fun Y _ => avg_congr fun Z _ => ?_
  rw [show (U \ Y) \ X = (U \ X) \ Y by ext; simp [and_assoc,and_left_comm,and_comm]]

private theorem swap23 (U : Finset α) (k l : ℕ)
    (f : Finset α → Finset α → Finset α → Finset α → Finset α → ℝ) :
    experiment U k l f = experiment U k l (fun X Y Z => f X Z Y) := by
  refine avg_congr fun X _ => ?_
  rw [avg_swap]
  refine avg_congr fun Y _ => avg_congr fun Z _ => ?_
  rw [show ((U \ X) \ Z) \ Y = ((U \ X) \ Y) \ Z by ext; simp [and_assoc,and_left_comm,and_comm]]

private theorem swap34 (U : Finset α) (k l : ℕ)
    (f : Finset α → Finset α → Finset α → Finset α → Finset α → ℝ) :
    experiment U k l f = experiment U k l (fun X Y Z T => f X Y T Z) := by
  refine avg_congr fun X _ => avg_congr fun Y _ => ?_
  rw [avg_swap]
  refine avg_congr fun Z _ => avg_congr fun T _ => ?_
  rw [show (((U \ X) \ Y) \ T) \ Z = (((U \ X) \ Y) \ Z) \ T by
    ext; simp [and_assoc,and_left_comm,and_comm]]

private theorem remaining (V X : Finset α) : V.card ≤ (V \ X).card + X.card := by
  have := card_le_card (show V ⊆ (V \ X) ∪ X by
    intro x hx
    by_cases h : x ∈ X <;> simp [h,hx])
  exact this.trans (card_union_le _ _)

/-- Joint marginal for the first draw and the final outside draw. -/
theorem experiment_first (h : 4*k+l ≤ U.card) (f : Finset α → Finset α → ℝ) :
    experiment U k l (fun X _ _ _ H => f X H) =
      avg (layer l U) fun H => avg (layer k (U \ H)) fun X => f X H := by
  rw [← avg_disj_comm U k l f]
  refine avg_congr fun X hx => ?_
  have hc := (mem_powersetCard.mp hx).2
  have hr := remaining U X
  refine Eq.trans ?_ (avoid_marginal (k := k) (l := l)
    (show U \ X ⊆ U from sdiff_subset) (by omega) (f X))
  refine avg_congr fun Y hy => ?_
  have hd := (mem_powersetCard.mp hy).2
  have hr' := remaining (U \ X) Y
  refine Eq.trans ?_ (avoid_marginal (k := k) (l := l) (U := U) (s := (U \ X) \ Y)
    (sdiff_subset.trans sdiff_subset) (by omega) (f X))
  refine avg_congr fun Z hz => ?_
  have hd' := (mem_powersetCard.mp hz).2
  have hr'' := remaining ((U \ X) \ Y) Z
  exact avoid_marginal (k := k) (l := l) (U := U) (s := ((U \ X) \ Y) \ Z)
    (sdiff_subset.trans (sdiff_subset.trans sdiff_subset)) (by omega) (f X)

private theorem exp_sub (U : Finset α) (k l : ℕ)
    (f g : Finset α → Finset α → Finset α → Finset α → Finset α → ℝ) :
    experiment U k l (fun X Y Z T H => f X Y Z T H - g X Y Z T H) =
    experiment U k l f - experiment U k l g := by
  simp only [experiment, avg_sub]

/-- Finite union bound with a test selecting exactly the extra sets where
the restricted density is below one quarter. -/
theorem missing_fourth (h : 4*k+l ≤ U.card) (F E : Finset (Finset α)) :
    avg (layer l U) (fun H => ind E H * max (1-4*K k U (ind F) H) 0) ≤
      (1 - avg (layer k U) (ind F))^4 := by
  let w := fun H => if 0 < 1-4*K k U (ind F) H then ind E H else 0
  let e := fun (X : Finset α) (H : Finset α) => w H * ind F X
  let c := fun (_ _ _ _ : Finset α) (H : Finset α) => w H
  let d := fun X => 1 - ind F X
  have ha : (layer k U).Nonempty := powersetCard_nonempty.mpr (by omega)
  have hm (H) (hh : H ∈ layer l U) : (layer k (U \ H)).Nonempty := by
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hh
    apply powersetCard_nonempty.mpr
    rw [card_sdiff_of_subset hs,hc]
    omega
  have h1 : experiment U k l c = avg (layer l U) w := by
    rw [show c = (fun (_ _ _ _ : Finset α) H => w H) from rfl,
      experiment_first h (fun _ H => w H)]
    exact avg_congr fun H hh => avg_const (hm _ hh) _
  have h2 : experiment U k l (fun X _ _ _ => e X) =
      avg (layer l U) (fun H => w H * K k U (ind F) H) := by
    rw [experiment_first h e]
    exact avg_congr fun H _ => avg_mul_left _ _ _
  have h3 : experiment U k l (fun _ Y _ _ => e Y) =
      avg (layer l U) (fun H => w H * K k U (ind F) H) := by
    rw [swap12]
    exact h2
  have h4 : experiment U k l (fun _ _ Z _ => e Z) =
      avg (layer l U) (fun H => w H * K k U (ind F) H) := by
    rw [swap23]
    exact h3
  have h5 : experiment U k l (fun _ _ _ T => e T) =
      avg (layer l U) (fun H => w H * K k U (ind F) H) := by
    rw [swap34]
    exact h4
  let g := fun X Y Z T H => c X Y Z T H - e X H - e Y H - e Z H - e T H
  have he : avg (layer l U) (fun H => ind E H * max (1-4*K k U (ind F) H) 0) =
      experiment U k l g := by
    unfold g
    rw [exp_sub _ _ _ _ (fun _ _ _ T => e T),exp_sub _ _ _ _ (fun _ _ Z _ => e Z), exp_sub _ _ _ _ (fun _ Y _ _ => e Y),
        exp_sub _ _ _ c (fun X _ _ _ => e X),h1,h2,h3,h4,h5]
    rw [← avg_sub, ← avg_sub, ← avg_sub, ← avg_sub]
    refine avg_congr fun H _ => ?_
    unfold w
    split
    · next h => rw [max_eq_left h.le]; ring
    · next h => rw [max_eq_right (le_of_not_gt h)]; ring
  rw [he]
  have hd : avg (layer k U) d = 1 - avg (layer k U) (ind F) := by
    unfold d
    rw [avg_sub,avg_const ha]
  have eq : (avg (layer k U) fun X => avg (layer k U) fun Y =>
      avg (layer k U) fun Z => avg (layer k U) fun T => d X * d Y * d Z * d T) = (1-avg (layer k U) (ind F))^4 := by
    simp only [avg_mul_left,avg_mul_right,hd]
    ring
  rw [← eq]
  refine avg_mono fun X hx => avg_mono fun Y hy => avg_mono fun Z hz => avg_mono fun T ht => ?_
  have hn : (layer l ((((U \ X) \ Y) \ Z) \ T)).Nonempty := by
    have := (mem_powersetCard.mp hx).2
    have := (mem_powersetCard.mp hy).2
    have := (mem_powersetCard.mp hz).2
    have := (mem_powersetCard.mp ht).2
    have := remaining (((U \ X) \ Y) \ Z) T
    have := remaining U X
    have := remaining (U \ X) Y
    have := remaining ((U \ X) \ Y) Z
    apply powersetCard_nonempty.mpr
    omega
  refine (avg_mono ?_).trans (avg_const hn (d X * d Y * d Z * d T)).le
  intro H _
  have hw : w H = 0 ∨ w H = 1 := by unfold w ind; split_ifs <;> simp
  unfold g c e d
  rcases hw with hw|hw <;> rw [hw] <;> simp only [ind] <;> split_ifs <;> norm_num

end ThreeWise.Four
