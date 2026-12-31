module

public import AlonThree.Placement

@[expose] public section

/-!
# Combining successful children

Fix a single schedule. The exterior and slot witnesses for its retained
units are mapped into the shared frame by two injections. Separation of
foreign copies is needed for independence and for the contact budgets.
-/

namespace AlonThree.Placement.Layout
open Finset

variable {S C K X P V : Type} (A : Layout S C K X P)

/-- Exterior addresses are distinct across all units of one schedule. -/
def exteriorEmbedding (σ : S) : (Σ _ : C, X) ↪ K × X where
  toFun z := A.put σ z.1 z.2
  inj' := by
    rintro ⟨c,x⟩ ⟨d,y⟩ e
    obtain ⟨rfl,rfl⟩ := A.same_copy (show A.put σ c x = A.put σ d y from e)
    rfl

/-- A slot retains its unit index under the permutation. -/
def slotEmbedding (σ : S) : (Σ _ : C, P) ↪ C × P where
  toFun z := (z.1, A.slot σ z.1 z.2)
  inj' := by
    rintro ⟨c,x⟩ ⟨d,y⟩ e
    change (c,A.slot σ c x) = (d,A.slot σ d y) at e
    obtain rfl : c = d := congrArg Prod.fst e
    obtain rfl : x = y := (A.slot σ c).injective (congrArg Prod.snd e)
    rfl

variable [Fintype X] [Fintype P] [DecidableEq K] [DecidableEq X]
    [DecidableEq C] [DecidableEq P] {s L k : ℕ}

theorem shared_success (F : Frame X P V)
    (h : ∀ ⦃x y⦄, F.exterior.Adj x y → A.color x ≠ A.color y)
    (E : Finset (K × X)) (lost : Finset (C × P)) (σ : S) (J : Finset C)
    (ok : ∀ c ∈ J, A.geo.allowed σ c)
    (succ : ∀ c ∈ J, F.Success s L k (univ.filter fun x => A.put σ c x ∈ E)
      (univ.filter fun p => (c,A.slot σ c p) ∈ lost)) :
    (A.shared F).Success s L (J.card * k) E lost := by
  unfold Frame.Success at succ
  choose! I R B hw using succ
  let Y := (J.sigma I).map (A.exteriorEmbedding σ)
  let Q := (J.sigma R).map (A.slotEmbedding σ)
  let marks := fun z : C × P => B z.1 ((A.slot σ z.1).symm z.2)
  have ymem {z} (hz : z ∈ Y) : ∃ c ∈ J, ∃ x ∈ I c, A.put σ c x = z := by
    obtain ⟨⟨c,x⟩,hx,rfl⟩ := mem_map.mp hz
    exact ⟨c,(mem_sigma.mp hx).1,x,(mem_sigma.mp hx).2,rfl⟩
  have qmem {z} (hz : z ∈ Q) : ∃ c ∈ J, ∃ p ∈ R c, (c,A.slot σ c p) = z := by
    obtain ⟨⟨c,p⟩,hp,rfl⟩ := mem_map.mp hz
    exact ⟨c,(mem_sigma.mp hp).1,p,(mem_sigma.mp hp).2,rfl⟩
  refine ⟨Y,Q,marks,?_,disjoint_left.mpr ?_,disjoint_left.mpr ?_,?_,?_⟩
  · intro z hz w hw' _ edge
    obtain ⟨c,hc,x,hx,rfl⟩ := ymem hz
    obtain ⟨d,_,y,hy,rfl⟩ := ymem hw'
    obtain ⟨rfl,adj⟩ := (A.adj_iff F h σ c d x y).mp edge
    exact (hw c hc).1 hx hy adj.ne adj
  · intro z hz he
    obtain ⟨c,hc,x,hx,rfl⟩ := ymem hz
    exact disjoint_left.mp (hw c hc).2.1 hx (mem_filter.mpr ⟨mem_univ _,he⟩)
  · intro z hz he
    obtain ⟨c,hc,p,hp,rfl⟩ := qmem hz
    exact disjoint_left.mp (hw c hc).2.2.1 hp (mem_filter.mpr ⟨mem_univ _,he⟩)
  · unfold Y Q
    rw [card_map,card_map,card_sigma,card_sigma,mul_sum,← sum_add_distrib]
    exact (sum_congr rfl (fun c hc => (hw c hc).2.2.2.1)).trans (by simp)
  · intro z hz
    obtain ⟨c,hc,p,hp,rfl⟩ := qmem hz
    have hm := (hw c hc).2.2.2.2 p hp
    change (B c ((A.slot σ c).symm (A.slot σ c p))).card ≤ L ∧ _
    simp only [marks, Equiv.symm_apply_apply]
    refine ⟨hm.1,?_⟩
    intro w hw' v contact
    obtain ⟨d,_,x,hx,rfl⟩ := ymem hw'
    obtain ⟨rfl,edge⟩ := (A.contact_iff F σ d c x p v (ok c hc)).mp contact
    exact hm.2 x hx v edge

end AlonThree.Placement.Layout
