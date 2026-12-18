module

public import EF.FourDraw

@[expose] public section
-- Spectral restricted-density estimate from ThreeWise.Slice.
open Finset EMC
noncomputable section
namespace ThreeWise.Four

theorem truncated_gap {p q r : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 5/19)
    (hs : p*q ≤ r^2*(1-p)*(1-q)) :
    1/4 ≤ max (1-4*p) 0 + max (1-4*q) 0 := by
  let F := min p (1/4)
  let G := min q (1/4)
  have hf : 0 ≤ F := le_min hp (by norm_num)
  have hg : 0 ≤ G := le_min hq (by norm_num)
  have fp : F ≤ p := min_le_left _ _
  have gq : G ≤ q := min_le_left _ _
  have fb : F ≤ 1/4 := min_le_right _ _
  have gb : G ≤ 1/4 := min_le_right _ _
  have hs' : F*G ≤ r^2*(1-F)*(1-G) :=
    (mul_le_mul fp gq hg hp).trans (hs.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_left fp 1) (sq_nonneg r))
        (sub_le_sub_left gq 1) (sub_nonneg.mpr hq')
        (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (fp.trans hp')))))
  have b : 0 ≤ 1-r^2 := by nlinarith
  have t := mul_nonneg (show 0 ≤ 1-4*F by linarith) (show 0 ≤ 1-4*G by linarith)
  have step : 1-9*r^2 ≤ (1+3*r^2)*(2-4*(F+G)) := by
    linarith only [mul_nonneg b t,hs']
  have bound : (1+3*r^2)*(1/4) ≤ 1-9*r^2 := by nlinarith
  have hh := le_of_mul_le_mul_left (bound.trans step) (by positivity)
  have ef : 1-4*F ≤ max (1-4*p) 0 := by
    unfold F
    rcases le_total p (1/4) with h|h
    · rw [min_eq_left h]; exact le_max_left _ _
    · rw [min_eq_right h]; exact le_trans (by norm_num) (le_max_right _ _)
  have eg : 1-4*G ≤ max (1-4*q) 0 := by
    unfold G
    rcases le_total q (1/4) with h|h
    · rw [min_eq_left h]; exact le_max_left _ _
    · rw [min_eq_right h]; exact le_trans (by norm_num) (le_max_right _ _)
  linarith only [hh,ef,eg]

variable {α : Type*} [DecidableEq α] {U : Finset α} {k j a l : ℕ}

theorem transfer (hk : k ≤ a) (hj : j ≤ a) (h : 4*a+l < U.card)
    (hr : (a:ℝ) / (U.card-l-a : ℕ) ≤ 5/19)
    (E F G : Finset (Finset α))
    (hc : ∀ H ∈ layer l U, H ∈ E →
      ∀ X ∈ layer k (U \ H), X ∈ F → ∀ Y ∈ layer j (U \ H), Y ∈ G → ¬ Disjoint X Y) :
    avg (layer l U) (ind E) * (1/4) ≤
      (1-avg (layer k U) (ind F))^4 + (1-avg (layer j U) (ind G))^4 := by
  refine le_trans ?_ (add_le_add
    (missing_fourth (k := k) (l := l) (U := U) (by omega) F E)
    (missing_fourth (k := j) (l := l) (U := U) (by omega) G E))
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
    exact truncated_gap hp hp' hq hq' (by positivity) hr hs
  · simp [ind,he]


variable {n s b : ℕ}

theorem extra_layer (E F G : Family n) (hc : Cross (k+j+b) E F G)
    (hk : 34*k ≤ 5*n) (hj : 34*j ≤ 5*n) (hb : 34*b ≤ 5*n) (hp : 0 < s) (hs : s < k) :
    (count E (k+s) : ℝ) / n.choose (k+s) * (1/4) ≤
      missing F j ^ 4 + missing G b ^ 4 := by
  unfold missing
  rw [← layer_density,← layer_density,← layer_density]
  have hn : 34*max j b ≤ 5*n := by omega
  refine transfer (le_max_left j b) (le_max_right j b) (by rw [card_fin]; omega) ?_ E F G ?_
  · rw [card_fin,div_le_div_iff₀ (by exact_mod_cast (show 0 < n-(k+s)-max j b by omega)) (by norm_num)]
    exact_mod_cast (show max j b * 19 ≤ 5*(n-(k+s)-max j b) by omega)
  intro H hh he X hx hf Y hy hg hd
  obtain ⟨_,h1⟩ := mem_powersetCard.mp hh
  obtain ⟨h2,h3⟩ := mem_powersetCard.mp hx
  obtain ⟨h4,h5⟩ := mem_powersetCard.mp hy
  have hu := hc H he X hf Y hg
  have d1 := (subset_sdiff.mp h2).2.symm
  have d2 := (subset_sdiff.mp h4).2.symm
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d2,hd⟩),
    card_union_of_disjoint d1,h1,h3,h5] at hu
  omega

end ThreeWise.Four
