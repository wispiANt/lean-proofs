module

public import CrossUniform.Basic

@[expose] public section

/- Seed and seed_connected adapted from the author’s weighted-family proof.
The uniform fibers have two coordinates and require disjointness in both. -/
open Finset
namespace CrossUniform
variable {n k l : ℕ} {J K a b : Finset (Fin n)}
def Seed (J : Finset (Fin n)) (k : ℕ) (a : Finset (Fin n)) : Prop := a ⊆ J ∧ a.card = k

theorem seed_exists (hk : k ≤ J.card) : ∃ a, Seed J k a := by
  obtain ⟨a,_,h₁,h₂⟩ := exists_subsuperset_card_eq (empty_subset J)
    (by simp) hk
  exact ⟨a,h₁,h₂⟩
theorem seed_connected (P : Finset (Fin n) → Prop)
    (step : ∀ a b, Seed J k a → Seed J k b → (a \ b).card ≤ 1 → P a → P b)
    (ha : Seed J k a) (hb : Seed J k b) (h : P a) : P b := by
  suffices ∀ d : ℕ, ∀ c, Seed J k c → (c \ b).card ≤ d → P c → P b from
    this _ a ha le_rfl h
  intro d
  induction d with
  | zero =>
    intro c hc hd hp
    have sub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (show (c \ b).card = 0 by omega))
    rwa [← eq_of_subset_of_card_le sub (hc.2.trans hb.2.symm).ge]
  | succ d ih =>
    intro c hc hd hp
    by_cases sub : c ⊆ b
    · rwa [← eq_of_subset_of_card_le sub (hc.2.trans hb.2.symm).ge]
    obtain ⟨i,hi,hib⟩ := not_subset.mp sub
    have hns : ¬ b ⊆ c := fun h => sub (eq_of_subset_of_card_le h
      (hc.2.trans hb.2.symm).le).symm.subset
    obtain ⟨j,hj,hjc⟩ := not_subset.mp hns
    let u := (insert j c).erase i
    have hu : Seed J k u := by
      refine ⟨(erase_subset _ _).trans (insert_subset (hb.1 hj) hc.1),?_⟩
      unfold u
      rw [card_erase_of_mem (mem_insert_of_mem hi),card_insert_of_notMem hjc,hc.2]
      omega
    apply ih u hu
    · have eq : u \ b = (c \ b).erase i := by
        ext x
        by_cases e : x = j
        · subst x; simp [u,hj]
        · simp [u,e,and_assoc]
      rw [eq,card_erase_of_mem (mem_sdiff.mpr ⟨hi,hib⟩)]
      omega
    · apply step c u hc hu _ hp
      have sub' : c \ u ⊆ {i} := by
        intro x hx
        obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
        exact mem_singleton.mpr (by by_contra e; exact hn (mem_erase.mpr ⟨e,mem_insert_of_mem hx⟩))
      simpa using card_le_card sub'


theorem neighbor (hj : k = 0 ∨ 2*k < J.card) (ha : Seed J k a) (hb : Seed J k b)
    (hd : (a \ b).card ≤ 1) :
    ∃ c, Seed J k c ∧ Disjoint a c ∧ Disjoint b c := by
  have he : k ≤ (J \ (a ∪ b)).card := by
    rw [card_sdiff_of_subset (union_subset ha.1 hb.1)]
    have := card_sdiff_add_card a b
    have := hb.2
    omega
  obtain ⟨c,hc,hcc⟩ := exists_subset_card_eq he
  refine ⟨c,⟨fun _ h => (mem_sdiff.mp (hc h)).1,hcc⟩,?_,?_⟩
  · exact disjoint_left.mpr fun _ h h' =>
      (mem_sdiff.mp (hc h')).2 (mem_union_left _ h)
  · exact disjoint_left.mpr fun _ h h' =>
      (mem_sdiff.mp (hc h')).2 (mem_union_right _ h)

/-- Agreement across the disjoint edges forces a single common value on
both copies of the product of layers, including either rank zero. -/
theorem choices_constant {α : Type} (f g : Finset (Fin n) → Finset (Fin n) → α)
    (hj : k = 0 ∨ 2*k < J.card) (hk : l = 0 ∨ 2*l < K.card)
    (edge : ∀ a b c d, Seed J k a → Seed K l b → Seed J k c → Seed K l d →
      Disjoint a c → Disjoint b d → f a b = g c d) :
    ∃ v, ∀ a b, Seed J k a → Seed K l b → f a b = v ∧ g a b = v := by
  obtain ⟨x,hx⟩ := seed_exists (show k ≤ J.card by omega)
  obtain ⟨y,hy⟩ := seed_exists (show l ≤ K.card by omega)
  have step (a b c d) (ha : Seed J k a) (hb : Seed K l b)
      (hc : Seed J k c) (hd : Seed K l d) (hac : (a \ c).card ≤ 1)
      (hbd : (b \ d).card ≤ 1) : f a b = f c d := by
    obtain ⟨u,hu,au,cu⟩ := neighbor hj ha hc hac
    obtain ⟨v,hv,bv,dv⟩ := neighbor hk hb hd hbd
    exact (edge _ _ _ _ ha hb hu hv au bv).trans (edge _ _ _ _ hc hd hu hv cu dv).symm
  have fixed (a b) (ha : Seed J k a) (hb : Seed K l b) : f a b = f x y := by
    apply seed_connected (fun d => f a d = f x y) _ hy hb
    · apply seed_connected (fun c => f c y = f x y) _ hx ha rfl
      intro c d hc hd hcd he
      exact (step c y d y hc hy hd hy hcd (by simp)).symm.trans he
    · intro c d hc hd hcd he
      exact (step a c a d ha hc ha hd (by simp) hcd).symm.trans he
  refine ⟨f x y, fun a b ha hb => ⟨fixed _ _ ha hb,?_⟩⟩
  obtain ⟨u,hu,au,_⟩ := neighbor hj ha ha (by simp)
  obtain ⟨v,hv,bv,_⟩ := neighbor hk hb hb (by simp)
  exact (edge _ _ _ _ hu hv ha hb au.symm bv.symm).symm.trans (fixed _ _ hu hv)

/-- Equality test for the random-order comparison. If the two section indicators agree on
every inclusion edge, all indicators on the upper rank agree. -/
theorem section_constant (P Q : Finset (Fin n) → Prop)
    (agree : ∀ F G, Seed J k F → Seed J (k+1) G → F ⊆ G → (P F ↔ Q G))
    (ha : Seed J (k+1) a) (hb : Seed J (k+1) b) (h : Q a) : Q b := by
  apply seed_connected Q _ ha hb h
  intro F G hf hg hd hq
  have hi : k ≤ (F ∩ G).card := by
    have := card_sdiff_add_card_inter F G
    have := hf.2
    omega
  obtain ⟨S,hs,he⟩ := exists_subset_card_eq hi
  have hsf := hs.trans inter_subset_left
  have hsg := hs.trans inter_subset_right
  have seed : Seed J k S := ⟨hsf.trans hf.1,he⟩
  exact (agree S G seed hg hsg).mp ((agree S F seed hf hsf).mpr hq)

end CrossUniform
