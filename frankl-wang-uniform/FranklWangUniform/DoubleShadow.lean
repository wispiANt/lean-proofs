module

public import FranklWangUniform.IntersectionShadow
public import FranklWangUniform.SurplusFinal

@[expose] public section

namespace FranklWangUniform
open Finset
noncomputable section
variable {p : EndpointParameters}

namespace TailData
variable (T : TailData p) {c : Finset (Fin p.n)}

theorem legal_right (D : Finset (Fin p.n)) (hs : D ⊆ T.tail) :
    Shadow.Right D T.legal p.d := by
  intro A ha x hx y hy lt hn
  obtain ⟨hl,hm⟩ := mem_inter.mp ha
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp hm
  have h : A ∈ T.tail.powersetCard p.d ∩ T.legal :=
    mem_inter.mpr ⟨mem_powersetCard.mpr ⟨sa.trans hs,ca⟩,hl⟩
  rw [T.pure_legal_section] at h
  have e := T.shifted A (mem_inter.mp h).1 x y lt hx hn
  exact T.mem_legal_iff.mpr ⟨_,e,insert_subset (hs hy) ((erase_subset _ _).trans (sa.trans hs)),
    mem_layer.mp (T.uniform e),Subset.rfl⟩

theorem legal_intersection (hc : c ∈ T.double) :
    PairwiseIntersecting (p.d-p.l+1) (Shadow.rank (T.tail \ c) T.legal p.d) := by
  let D := T.tail \ c
  have he : D.card = p.q+1 := T.double_card hc
  have h (A) (ha : A ∈ Shadow.rank D T.legal p.d) :
      D \ A ∈ T.legalComplements D := by
    obtain ⟨hl,hm⟩ := mem_inter.mp ha
    exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,by
      rwa [Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hm).1]⟩
  intro A ha B hb
  have b := T.double_intersection hc _ (h A ha) _ (h B hb)
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp (mem_inter.mp ha).2
  obtain ⟨sb,cb⟩ := mem_powersetCard.mp (mem_inter.mp hb).2
  change 2 ≤ (D \ A ∩ (D \ B)).card at b
  rw [← Finset.sdiff_union_distrib,card_sdiff_of_subset (union_subset sa sb),he,card_union,ca,cb] at b
  unfold EndpointParameters.q at b
  have := p.l_lt_d
  omega

theorem density_legal (D : Finset (Fin p.n)) (j : ℕ) (hj : j ≤ D.card) :
    density D j (T.legalComplements D) =
      (Shadow.rank D T.legal (D.card-j)).card / (D.card.choose (D.card-j) : ℚ) := by
  rw [density,Nat.choose_symm hj]
  congr 2
  refine card_bij' (fun A _ => D \ A) (fun B _ => D \ B) ?_ ?_ ?_ ?_
  · intro A h
    obtain ⟨ha,hb⟩ := mem_inter.mp h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hb
    exact mem_inter.mpr ⟨(mem_filter.mp ha).2,mem_powersetCard.mpr ⟨sdiff_subset, by
      rw [card_sdiff_of_subset hs,hc]⟩⟩
  · intro B h
    obtain ⟨hl,hb⟩ := mem_inter.mp h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hb
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,by
      rwa [Finset.sdiff_sdiff_eq_self hs]⟩,mem_powersetCard.mpr ⟨sdiff_subset,by
      rw [card_sdiff_of_subset hs,hc]; omega⟩⟩
  all_goals
    intro A h
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp (mem_inter.mp h).2).1

end TailData

theorem two_step_choose {q a : ℕ} (ha : a < q) :
    (q-1).choose a * (q*(q+1)) = (q+1).choose a * ((q-a)*(q+1-a)) := by
  have e := Nat.choose_mul_succ_eq (q-1) a
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at e
  rw [← mul_assoc,e,mul_right_comm,Nat.choose_mul_succ_eq]
  ring

theorem doubleShadow : DoubleShadow := by
  intro p T c hc j hj
  let D := T.tail \ c
  let s := p.q-j
  have hd := p.two_le_d
  have hl := p.one_le_l
  have hld := p.l_lt_d
  have hq : p.q = p.d+p.l := rfl
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
  have he : D.card = p.q+1 := T.double_card hc
  have hsd : s ≤ p.d := by unfold s; omega
  have h := Shadow.katona (s := s) (fun _ ha _ hb => T.legal_down ha hb)
    (T.legal_right D sdiff_subset) (T.legal_intersection hc) (by omega) (by omega)
    (by omega) (by unfold s; omega) hsd
  rw [show 2*p.d-(p.d-p.l+1) = p.q-1 by omega] at h
  change T.alpha D * _ ≤ density D (j+1) (T.legalComplements D)
  rw [TailData.alpha,T.density_legal _ _ (by omega),T.density_legal _ _ (by omega),
    he,show p.q+1-(p.l+1) = p.d by omega,show p.q+1-(j+1) = s by unfold s; omega]
  have u := two_step_choose (show p.d < p.q by omega)
  have v := two_step_choose (show s < p.q by omega)
  rw [show p.q-p.d = p.l by omega,show p.q+1-p.d = p.l+1 by omega] at u
  rw [show p.q-s = j by unfold s; omega,show p.q+1-s = j+1 by unfold s; omega] at v
  have m := Nat.mul_le_mul_right (p.q*(p.q+1)) h
  rw [mul_assoc, mul_assoc (Shadow.rank D T.legal s).card, v,u] at m
  have h₃ : (0 : ℚ) < (p.q+1).choose p.d := by
    exact_mod_cast Nat.choose_pos (by omega : p.d ≤ p.q+1)
  have h₄ : (0 : ℚ) < (p.q+1).choose s := by
    exact_mod_cast Nat.choose_pos (by omega : s ≤ p.q+1)
  have lp : (0 : ℚ) < p.l := by exact_mod_cast hl
  field_simp
  exact_mod_cast (by convert m using 1 <;> ring)

end
end FranklWangUniform
