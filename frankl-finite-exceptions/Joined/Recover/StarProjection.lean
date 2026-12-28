module

public import Joined.Recover.StarMarkedChoice

@[expose] public section

open Finset LastStretch

namespace Window.Recover

/-- Project a marked candidate to the unmarked population. A projected
candidate has at most one preimage for each possible set of its marked points. -/
theorem star_projection_count {U H : Finset ℕ}
    (k z : ℕ) (G : Finset ℕ → Prop)
    [DecidablePred G] [DecidablePred (fun A : Finset ℕ =>
      ∃ J ∈ H.powersetCard z, G (A ∪ J))] :
    let S := ((U ∪ H).powersetCard k).filter (fun X => G X ∧ (X ∩ H).card = z)
    let T := (U.powersetCard (k-z)).filter (fun A => ∃ J ∈ H.powersetCard z, G (A ∪ J))
    S.card ≤ T.card * H.card.choose z := by
  classical
  dsimp only
  let S := ((U ∪ H).powersetCard k).filter (fun X => G X ∧ (X ∩ H).card = z)
  let T := (U.powersetCard (k-z)).filter (fun A => ∃ J ∈ H.powersetCard z, G (A ∪ J))
  change S.card ≤ _
  have hSplit (X : Finset ℕ) : (X \ H) ∪ (X ∩ H) = X := sdiff_union_inter _ _
  rw [← card_powersetCard, ← card_product]
  apply card_le_card_of_injOn (fun X => (X \ H, X ∩ H))
  · intro X hX
    obtain ⟨hX, hG, hz⟩ := mem_filter.mp hX
    obtain ⟨hsub,hk⟩ := mem_powersetCard.mp hX
    have hH : X ∩ H ∈ H.powersetCard z := mem_powersetCard.mpr ⟨inter_subset_right,hz⟩
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩,hH⟩
    · intro x hx
      obtain ⟨hxX,hxH⟩ := mem_sdiff.mp hx
      exact (mem_union.mp (hsub hxX)).resolve_right hxH
    · change (X \ H).card = k-z
      have hh := card_sdiff_add_card_inter X H
      omega
    · exact ⟨X ∩ H,hH,by rwa [hSplit]⟩
  · intro X _ Y _ h
    have hleft := congrArg Prod.fst h
    have hright := congrArg Prod.snd h
    change X \ H = Y \ H at hleft
    change X ∩ H = Y ∩ H at hright
    rw [← hSplit X, ← hSplit Y, hleft,hright]

/-- Convert a joint passing mass at a fixed mark count to a density among
the projected candidates, using the size of that rank as the normalization. -/
theorem star_projection_density {V U H : Finset ℕ} (hUV : U ∪ H ⊆ V)
    (k z : ℕ) (hk : k ≤ V.card) (hU : k-z ≤ U.card) (hH : z ≤ H.card)
    (G : Finset ℕ → Prop) (q γ : ℝ) (hq : 0 < q) (hγ : 0 ≤ γ)
    (hrank : (U.card.choose (k-z) : ℝ) * H.card.choose z ≤ q * V.card.choose k)
    (hmass : γ ≤ avg V k (passRow (fun X => G X ∧ X ⊆ U ∪ H ∧ (X ∩ H).card = z))) :
    γ/q ≤ avg U (k-z) (passRow (fun A => ∃ J ∈ H.powersetCard z, G (A ∪ J))) := by
  classical
  let S := ((U ∪ H).powersetCard k).filter (fun X => G X ∧ (X ∩ H).card = z)
  let T := (U.powersetCard (k-z)).filter (fun A => ∃ J ∈ H.powersetCard z, G (A ∪ J))
  have hEq : (V.powersetCard k).filter
      (fun X => G X ∧ X ⊆ U ∪ H ∧ (X ∩ H).card = z) = S := by
    ext X
    simp only [S, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨_,hk'⟩,hg,hs,hz⟩
      exact ⟨⟨hs,hk'⟩,hg,hz⟩
    · rintro ⟨⟨hs,hk'⟩,hg,hz⟩
      exact ⟨⟨hs.trans hUV,hk'⟩,hg,hs,hz⟩
  rw [avg_passRow, hEq, le_div_iff₀ (choose_pos' hk)] at hmass
  have hST : (S.card : ℝ) ≤ T.card * H.card.choose z := by
    exact_mod_cast star_projection_count (U := U) (H := H) k z G
  have hUp := choose_pos' hU
  have hHp := choose_pos' hH
  rw [avg_passRow, div_le_iff₀ hq, div_mul_eq_mul_div, le_div_iff₀ hUp]
  apply (mul_le_mul_iff_of_pos_right hHp).mp
  have htotal : γ * ((U.card.choose (k-z) : ℝ) * H.card.choose z) ≤
      q * (T.card * H.card.choose z) := by
    calc
      _ ≤ γ * (q * V.card.choose k) := mul_le_mul_of_nonneg_left hrank hγ
      _ = q * (γ * V.card.choose k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmass.trans hST) hq.le
  change _ ≤ (T.card : ℝ) * q * H.card.choose z
  nlinarith only [htotal]

/-- Restrict a passing link of a shifted family to disjoint unmarked and
marked pools. The projected family remains closed under downward exchanges
inside the unmarked pool. -/
theorem star_projection_shift {U H : Finset ℕ} (hUH : Disjoint U H)
    (z : ℕ) (G : Finset ℕ → Prop)
    (hshift : ∀ A ⊆ U ∪ H, G A → ∀ x ∈ A, ∀ y ∈ U ∪ H, y < x → y ∉ A →
      G (insert y (A.erase x))) :
    ∀ A ⊆ U, (∃ J ∈ H.powersetCard z, G (A ∪ J)) →
      ∀ x ∈ A, ∀ y ∈ U, y < x → y ∉ A →
        ∃ J ∈ H.powersetCard z, G (insert y (A.erase x) ∪ J) := by
  classical
  intro A hAU hG x hx y hy hxy hyA
  obtain ⟨J,hJ,hG⟩ := hG
  have hJH := (mem_powersetCard.mp hJ).1
  have hxJ : x ∉ J := fun h => disjoint_left.mp hUH (hAU hx) (hJH h)
  have hyJ : y ∉ J := fun h => disjoint_left.mp hUH hy (hJH h)
  have hh := hshift _ (union_subset_union hAU hJH) hG x (mem_union_left _ hx)
    y (mem_union_left _ hy) hxy (by simp [hyA,hyJ])
  refine ⟨J,hJ,?_⟩
  rw [erase_union_distrib, erase_eq_of_notMem hxJ, ← insert_union] at hh
  exact hh

end Window.Recover
