module
public import HY.IncidenceBase

@[expose] public section
noncomputable section
namespace HenningYeo.Prices
open Finset Classical

variable {α : Type*} [DecidableEq α] {V T e : Finset α} {E : Finset (Finset α)} {x : α}

theorem marked_label (m : Marked E T e) :
    mult T e = 2 ∧ red E T e = 2 ∧ e ∩ T ⊆ lamps E T := by
  obtain ⟨u,v,A,B,z,d,a,b,_,_⟩ := m
  have pair : e ∩ T = {u,v} := by
    ext w
    rw [mem_inter,mem_insert,mem_singleton]
    constructor
    · exact fun h => d.2.2.2.2.2 w h.2 h.1
    · rintro (rfl|rfl)
      · exact ⟨d.1,a.1⟩
      · exact ⟨d.2.1,b.1⟩
  have sub : e ∩ T ⊆ lamps E T := by
    rw [pair]
    exact insert_subset (mem_lamps.mpr ⟨A,a⟩) (singleton_subset_iff.mpr (mem_lamps.mpr ⟨B,b⟩))
  have p : mult T e = 2 := by rw [mult,pair,card_pair d.2.2.1]
  exact ⟨p,le_antisymm (red_le.trans p.le)
    (p.ge.trans (card_le_card (subset_inter inter_subset_left sub))),sub⟩

theorem light_feeders (S : State V E T) (he : e ∈ E) (xe : x ∈ e) (xt : x ∈ T)
    (lit : light (profile E T x) = 1) (j : mult T e = 1) :
    (feeders E T e).card ≤ freq (profile E T x) 2 := by
  obtain ⟨A,a⟩ := mem_lamps.mp ((S.lit xt).mp lit)
  have p : e ∈ priv E T x := mem_filter.mpr ⟨mem_filter.mpr ⟨he,xe⟩,j⟩
  rw [(light_iff S.opt xt).mp a,mem_singleton] at p
  subst A
  rw [marked_card S.five S.lin S.opt a,(S.spec (S.opt.1 xt)).2.2 _ (by decide)]
  apply card_le_card
  intro f hf
  obtain ⟨fe,xf,m⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨fe,xf⟩,(marked_label m).1⟩

theorem light_red (S : State V E T) (_he : e ∈ E) (xe : x ∈ e) (xt : x ∈ T) :
    light (profile E T x) ≤ red E T e ∧ red E T e < mult T e + light (profile E T x) := by
  by_cases lit : light (profile E T x) = 1
  · rw [lit]
    exact ⟨card_pos.mpr ⟨x,mem_inter.mpr ⟨xe,(S.lit xt).mp lit⟩⟩,
      Nat.lt_succ_of_le red_le⟩
  · have zero : light (profile E T x) = 0 := by unfold light at *; split <;> grind
    rw [zero,add_zero]
    refine ⟨Nat.zero_le _,card_lt_card ⟨inter_subset_inter (Subset.refl _) lamps_sub,?_⟩⟩
    exact fun h => lit ((S.lit xt).mpr (mem_inter.mp (h (mem_inter.mpr ⟨xe,xt⟩))).2)

theorem incidence_nonneg (S : State V E T) (he : e ∈ E) (xe : x ∈ e) :
    0 ≤ localCost E T x e := by
  have hx := (S.five e he).1 xe
  have ad := S.adm hx
  have prof := (S.spec hx).1
  have j := active_at S he xe
  have r : red E T e ∈ List.range (mult T e + 1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le red_le)
  have a := feeders_range S he
  unfold localCost
  dsimp only
  by_cases xt : x ∈ T
  · rw [ite_eq_left xt] at ad ⊢
    obtain ⟨lr,rr⟩ := light_red S he xe xt
    have ok := inside_check _ prof ad _ j _ r lr rr _ a (light_feeders S he xe xt)
    by_cases m : Marked E T e
    · rw [ite_eq_left m]
      obtain ⟨jj,rr',sub⟩ := marked_label m
      exact ok.2 ((S.lit xt).mpr (sub (mem_inter.mpr ⟨xe,xt⟩))) jj rr'
    · rw [ite_eq_right m,add_zero]
      exact ok.1
  · rw [ite_eq_right xt] at ad ⊢
    obtain ⟨lo,hi⟩ := feeders_at S he xe xt
    exact outside_check _ prof ad _
      (List.mem_range.mpr (Nat.lt_succ_of_le (incoming_le S hx xt))) _ j _ r
      (incoming_lt S he xe xt) (owner_le_incoming S he xe xt) _ a lo hi

end HenningYeo.Prices
