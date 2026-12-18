module

public import ThreeWise.Slice
public import ThreeWise.Sampling

@[expose] public section

open Finset EMC
noncomputable section
namespace ThreeWise

/-- Truncation and the rational constant 11/5 in the two-layer argument. -/
theorem truncated_gap {p q x r : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hr : 0 ≤ r) (hr' : r * (3-x) ≤ 1)
    (hs : p*q ≤ r^2*(1-p)*(1-q)) :
    (1-x)*(5/11) ≤ max (1-3*p) 0 + max (1-3*q) 0 := by
  let F := min p (1/3)
  let G := min q (1/3)
  have hf : 0 ≤ F := le_min hp (by norm_num)
  have hg : 0 ≤ G := le_min hq (by norm_num)
  have fp : F ≤ p := min_le_left _ _
  have gq : G ≤ q := min_le_left _ _
  have fb : F ≤ 1/3 := min_le_right _ _
  have gb : G ≤ 1/3 := min_le_right _ _
  have hs' : F*G ≤ r^2*(1-F)*(1-G) :=
    (mul_le_mul fp gq hg hp).trans (hs.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_left fp 1) (sq_nonneg r))
        (sub_le_sub_left gq 1) (sub_nonneg.mpr hq')
        (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (fp.trans hp')))))
  have rr : r ≤ 1/2 := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hx')]
  have b : 0 ≤ 1-r^2 := by nlinarith
  have t := mul_nonneg (show 0 ≤ 1-3*F by linarith) (show 0 ≤ 1-3*G by linarith)
  have step : 1-4*r^2 ≤ (1+2*r^2)*(2-3*(F+G)) := by
    linarith only [mul_nonneg b t,hs']
  have bound : (1+2*r^2)*((1-x)*(5/11)) ≤ 1-4*r^2 := by
    have aux : 0 ≤ 1-(r*(3-x))^2 := by
      have := mul_nonneg hr (show 0 ≤ 3-x by linarith)
      nlinarith
    apply le_of_mul_le_mul_left _ (show 0 < (3-x)^2 by
      exact sq_pos_of_pos (by linarith))
    linarith only [mul_nonneg (show 0 ≤ 54-10*x by linarith) aux,
      mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hx')) (show 0 ≤ 19-5*x by linarith)]
  have hh := le_of_mul_le_mul_left (bound.trans step) (by positivity)
  have ef : 1-3*F ≤ max (1-3*p) 0 := by
    unfold F
    rcases le_total p (1/3) with h|h
    · rw [min_eq_left h]; exact le_max_left _ _
    · rw [min_eq_right h]; exact le_trans (by norm_num) (le_max_right _ _)
  have eg : 1-3*G ≤ max (1-3*q) 0 := by
    unfold G
    rcases le_total q (1/3) with h|h
    · rw [min_eq_left h]; exact le_max_left _ _
    · rw [min_eq_right h]; exact le_trans (by norm_num) (le_max_right _ _)
  linarith only [hh,ef,eg]

variable {α : Type*} [DecidableEq α] {U : Finset α} {k j a l : ℕ}

theorem density_bounds (U : Finset α) (k : ℕ) (F : Finset (Finset α)) (h : k ≤ U.card) :
    0 ≤ avg (layer k U) (ind F) ∧ avg (layer k U) (ind F) ≤ 1 := by
  have hn : (layer k U).Nonempty := powersetCard_nonempty.mpr h
  constructor
  · exact (avg_const hn 0).symm.le.trans (avg_mono fun X _ => by
      unfold ind; split <;> norm_num)
  · exact (avg_mono fun X _ => show ind F X ≤ 1 by
      unfold ind; split <;> norm_num).trans (avg_const hn 1).le

/-- The joint inequality after the two experiments. Here l is the extra rank,
k and j are the two witness ranks, and x is the excess divided by the third cap. -/
theorem transfer (hk : k ≤ a) (hj : j ≤ a) (h : 3*a+l < U.card)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hr : (a:ℝ) / (U.card-l-a : ℕ) * (3-x) ≤ 1)
    (E F G : Finset (Finset α))
    (hc : ∀ H ∈ layer l U, H ∈ E →
      ∀ X ∈ layer k (U \ H), X ∈ F → ∀ Y ∈ layer j (U \ H), Y ∈ G → ¬ Disjoint X Y) :
    avg (layer l U) (ind E) * ((1-x)*(5/11)) ≤
      (1-avg (layer k U) (ind F))^3 + (1-avg (layer j U) (ind G))^3 := by
  refine le_trans ?_ (add_le_add
    (missing_cube (k := k) (l := l) (U := U) (by omega) F E)
    (missing_cube (k := j) (l := l) (U := U) (by omega) G E))
  rw [← avg_mul_right,← avg_add]
  refine avg_mono fun H hh => ?_
  by_cases he : H ∈ E
  · have hd : (U \ H).card = U.card-l := by
      rw [card_sdiff_of_subset (mem_powersetCard.mp hh).1,(mem_powersetCard.mp hh).2]
    have hs := restricted_density hk hj (s := U \ H) (by omega) F G (hc H hh he)
    dsimp only at hs
    rw [hd] at hs
    obtain ⟨hp,hp'⟩ := density_bounds (U \ H) k F (by omega)
    obtain ⟨hq,hq'⟩ := density_bounds (U \ H) j G (by omega)
    rw [show ind E H = 1 from if_pos he,one_mul,one_mul,one_mul]
    exact truncated_gap hp hp' hq hq' hx hx' (by positivity) hr hs
  · simp [ind,he]

end ThreeWise
