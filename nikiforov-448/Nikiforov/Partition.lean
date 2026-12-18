module

public import Nikiforov.Graph

@[expose] public section
open SimpleGraph Finset
open scoped Classical
namespace Nikiforov
variable {n r : ℕ} {p : ℝ} {G : SimpleGraph (Fin n)}

def complete (c : Fin n → Fin r) : SimpleGraph (Fin n) :=
  (completeGraph (Fin r)).comap c

theorem complete_parts (c : Fin n → Fin r) : CompleteParts (complete c) := by
  change Equivalence (fun i j => ¬ c i ≠ c j)
  simp only [not_not]
  exact ⟨fun _ => rfl, fun h => h.symm, fun h g => h.trans g⟩

theorem complete_free (c : Fin n → Fin r) : (complete c).CliqueFree (r+1) := by
  have hc : (complete c).Colorable r := ⟨Coloring.mk c (fun h => h)⟩
  exact hc.cliqueFree (Nat.lt_succ_self r)

/-- Refine a coloring until every class is occupied. -/
theorem refine_coloring (hn : r ≤ n) (h : G.Colorable r) :
    ∃ c : Fin n → Fin r, G ≤ complete c ∧ Function.Surjective c := by
  let S := univ.filter (fun c : Fin n → Fin r => G ≤ complete c)
  obtain ⟨c₀⟩ := h
  have h₀ : (⇑c₀) ∈ S := mem_filter.mpr ⟨mem_univ _, fun _ _ h => c₀.valid h⟩
  obtain ⟨c,hc,hm⟩ := exists_max_image S (fun f => (univ.image f).card) ⟨_,h₀⟩
  have hle := (mem_filter.mp hc).2
  refine ⟨c,hle,?_⟩
  intro y
  by_contra hy
  have miss : y ∉ univ.image c := fun h => hy (by simpa using h)
  have small : (univ.image c).card < r := by
    simpa using card_lt_card (show univ.image c ⊂ univ from
      ⟨subset_univ _, fun h => miss (h (mem_univ _))⟩)
  have dup : ¬ Function.Injective c := by
    intro hi
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at small
    omega
  unfold Function.Injective at dup
  push Not at dup
  obtain ⟨i,j,he,hij⟩ := dup
  let d := Function.update c i y
  have hd : d ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro a b hab
    change d a ≠ d b
    have hab' : c a ≠ c b := hle hab
    have hne := G.ne_of_adj hab
    by_cases ha : a = i
    · subst a
      simpa [d,hne.symm] using (show y ≠ c b from fun he => hy ⟨b,he.symm⟩)
    by_cases hb : b = i
    · subst b
      simpa [d,ha] using (show c a ≠ y from fun he => hy ⟨a,he⟩)
    simpa [d,ha,hb] using hab'
  apply (hm d hd).not_gt
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨k,_,rfl⟩ := mem_image.mp hz
    by_cases hk : k = i
    · exact mem_image.mpr ⟨j,mem_univ _,by simp [d,hij.symm,hk,he]⟩
    exact mem_image.mpr ⟨k,mem_univ _,by simp [d,hk]⟩
  · exact fun h => miss (h (mem_image.mpr ⟨i,mem_univ _,by simp [d]⟩))

/-- Only required for 2 < p < 3 and r ≥ 3. -/
def CompletionStep (n r : ℕ) (p : ℝ) :=
  ∀ (G : SimpleGraph (Fin n)) (c : Fin n → Fin r), Function.Surjective c →
    G < complete c → energy p (turanGraph n r) ≤ energy p G →
    energy p G < energy p (complete c)

theorem colorable_of_completion (hp : 0 < p) (hn : r ≤ n)
    (bal : BalancedBound n r p) (step : CompletionStep n r p) (hG : G.Colorable r) :
    UniqueMaximum (schatten p) r G := by
  obtain ⟨c,hle,hs⟩ := refine_coloring hn hG
  have hb := bal _ (complete_free c) (complete_parts c)
  rcases hle.eq_or_lt with h | h
  · rw [norm_iff_energy hp, h]
    exact hb
  apply from_strict hp
  intro _
  exact lt_of_not_ge fun he => (step G c hs h he).not_ge (hb.1.trans he)

end Nikiforov
