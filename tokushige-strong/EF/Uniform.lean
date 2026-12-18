module

public import EF.Deficit

@[expose] public section

open Finset ThreeWise.General
namespace EF

theorem shifted_small : SmallCase := by
  intro r n t hr ht hn G hu he hd hs hb hf
  have empty (i) : ∅ ∈ G i := by
    obtain ⟨X,hx⟩ := he i
    exact hd i _ hx _ (empty_subset _)
  choose K hk using fun i => ThreeWise.peak_exists (empty i) (width r)
  have sum := small_exhaust hr hu hs hb hf he hk
  have prod := (balls_dom (by omega) sum.le).trans hb
  rw [← sum] at hu
  have ref := ThreeWise.General.reflect (by omega) hu hs hk rfl
  obtain ⟨i,_,hi⟩ := exists_max_image univ K ⟨⟨0,by omega⟩,mem_univ _⟩
  have rank : width r * K i < n+1 := by
    obtain ⟨X,_,hx,hsp⟩ := (hk i).attained
    rw [← hx]
    exact ThreeWise.sparse_rank (by omega) hsp
  have hl : (∑ X ∈ G i, (X.card:ℝ)) < (((n+1:ℕ):ℝ)/scale r)*(G i).card := by
    have h := hf i
    change scale r * freq (G i) < 1 at h
    have pos : 0 < ((G i).card:ℝ) := by exact_mod_cast card_pos.mpr (he i)
    unfold freq at h
    rw [← mul_div_assoc,div_lt_iff₀ pos,one_mul] at h
    have h1 : (∑ X ∈ G i, (X.card:ℝ)) ≤ ((n+1:ℕ):ℝ)*ThreeWise.degree (G i) (Fin.last n) :=
      by exact_mod_cast ThreeWise.total_degree (E := G i) (hs i) Fin.le_last
    rw [← ThreeWise.upper_card] at h1
    refine h1.trans_lt ?_
    rw [div_mul_eq_mul_div,lt_div_iff₀ (scale_pos _)]
    change _ * ((present (G i)).card:ℝ) * _ < _
    linarith only [mul_lt_mul_of_pos_left h (by positivity : (0:ℝ) < (n+1:ℕ))]
  have h1 := rank_bound hr i rank (fun j => hi j (mem_univ _)) ref prod hl
  have hK (j) : (scale r-1)*K j ≤ ((n+1:ℕ):ℝ) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hi j (mem_univ _)))
      (by linarith [scale_twelve hr])).trans h1
  exact ⟨0,by omega,univ,by simp,K,by omega,covered_by_balls hr hu hs hK ref prod⟩

/-- Sharp r-family product and all equality cases. -/
theorem product_theorem : ProductTheorem := product_of_small shifted_small

/-- Sharp VC product bound for symmetric differences, with union-side attainment. -/
theorem vc_theorem : VCTheorem := vc_of_product product_theorem
end EF
