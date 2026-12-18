module

public import EF.PriceFour
public import EF.PriceHigh
public import EF.PriceLow

@[expose] public section

open Finset
namespace EF.Weighted
open ThreeWise.General (width)
open ThreeWise.Weighted (Prices price_four price_low price_high)

theorem shifted_small : SmallCase := by
  intro q hw r n t hr ht hn G hu he hd hs hb hf
  have hq : 0 < q := by linarith
  have empty (i) : ∅ ∈ G i := by
    obtain ⟨X,hx⟩ := he i
    exact hd i _ hx _ (empty_subset _)
  choose K hk using fun i => ThreeWise.peak_exists (empty i) (width r)
  have sum := exhaust q hw hr ht hn hu hs hb hf he hd hk
  have prod := (balls_dom hq (by omega) sum.le).trans hb
  rw [← sum] at hu
  have ref := ThreeWise.General.reflect hr hu hs hk rfl
  refine ⟨0,by omega,univ,by simp,K,by omega,?_⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ K ⟨⟨0,by omega⟩,mem_univ _⟩
  have hm (j) := hi j (mem_univ _)
  by_cases hc : 2 ≤ K i
  · have H := rank_data hw hr hs he prod ref hf hk i hm hc
    have pr : Prices q G K := by
      rcases hr.eq_or_lt with e|e
      · subst r
        rcases le_total q 1.5 with h|h
        · exact price_low H h hu hm ref
        exact price_high H h hu hm ref
      exact price_four H e hu hs hm ref
    have le (j) : K j ≤ n+1 := by
      obtain ⟨X,_,hx,_⟩ := (hk j).attained
      rw [← hx]
      exact card_finset_fin_le X
    exact ThreeWise.Weighted.cover hq le prod pr
  intro j X hx
  rw [mem_ball,inter_univ]
  by_contra! lt
  let s := X.card-K j
  have hp : 0 < s := by unfold s;omega
  have eq : X.card = K j+s := by unfold s;omega
  have h1 : 0 < ThreeWise.count (G j) (K j+s) := card_pos.mpr
    ⟨X,mem_inter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,eq⟩,hx⟩⟩
  exact h1.ne' ((ref j s hp).2 (by have := hm j;omega))

end EF.Weighted
namespace EF

/-- Sharp common-bias product and single-family bounds with all equality cases. -/
theorem biased_theorem : BiasedTheorem :=
  Weighted.biased_of_small Weighted.shifted_small

end EF
