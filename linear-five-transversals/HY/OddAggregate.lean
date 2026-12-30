module
public import HY.OddExcess

@[expose] public section
namespace HenningYeo.Odd
open Finset
variable {α : Type*} [DecidableEq α] {V : Finset α} {F G : Finset (Finset α)}

def Lone (e : Finset α) (F : Finset (Finset α)) :=
  ∀ f ∈ F, f ≠ e → Disjoint e f

def Bulk (V : Finset α) (F : Finset (Finset α)) :=
  let n := (support F).card
  let m := F.card
  let t := tau V F
  t ≤ m ∧ 6*n+12*m ≥ 42*t ∧
    (m = t → ∃ e ∈ F, Lone e F) ∧
    (t < m → 6*n+12*m ≥ 42*t+24) ∧
    (t < m → 2*t ≥ m+2 → 6*n+12*m = 42*t+24 → ∃ e ∈ F, Lone e F)

theorem join_lone (d : Disjoint (support F) (support G))
    (w : ∃ e ∈ F, Lone e F) : ∃ e ∈ F ∪ G, Lone e (F ∪ G) := by
  obtain ⟨e,ef,lone⟩ := w
  refine ⟨e,mem_union_left _ ef,fun f hf ne => ?_⟩
  rcases mem_union.mp hf with a | a
  · exact lone f a ne
  exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp d (sp ef hx) (sp a hy)

theorem families_disjoint (h : Five V (F ∪ G)) (dis : Disjoint (support F) (support G)) :
    Disjoint F G := by
  refine disjoint_left.mpr fun e ef eg => ?_
  have sz := (h e (mem_union_left _ ef)).2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by omega)
  exact disjoint_left.mp dis (sp ef hx) (sp eg hx)

theorem bulk_union (h : Five V (F ∪ G)) (dis : Disjoint (support F) (support G))
    (a : Bulk V F) (b : Bulk V G) : Bulk V (F ∪ G) := by
  have eq : support (F ∪ G) = support F ∪ support G := by
    unfold support
    rw [union_biUnion]
  have d := families_disjoint h dis
  unfold Bulk at *
  dsimp only at *
  rw [tau_union h dis, eq, card_union_of_disjoint dis, card_union_of_disjoint d]
  obtain ⟨f1,f2,f3,f4,_⟩ := a
  obtain ⟨g1,g2,g3,g4,_⟩ := b
  have lone : 6*((support F).card+(support G).card)+12*(F.card+G.card) <
      42*(tau V F+tau V G)+48 → ∃ e ∈ F ∪ G, Lone e (F ∪ G) := by
    intro lt
    by_cases fe : F.card = tau V F
    · exact join_lone dis (f3 fe)
    rw [union_comm]
    exact join_lone dis.symm (g3 (by omega))
  refine ⟨by omega,by omega,?_,by omega,?_⟩
  · exact fun _ => join_lone dis (f3 (by omega))
  · exact fun _ _ _ => lone (by omega)

theorem aggregate (st : Stehlik α) (h : Five V F) (cf : Critical V F)
    (pos : F.Nonempty)
    (exc : ∀ J, Apart J F → J.Nonempty → J.card < 2*tau V J)
    (ind : ∀ J : Finset (Finset α), J ⊆ F → Critical V J → Connected J →
      2*tau V J = J.card+1 → 2 ≤ J.card → 45 + 9*J.card ≤ 6*(support J).card) :
    Bulk V F := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases con : Connected F
    · obtain ⟨e,he⟩ := pos
      have upper := (st V F h cf con e he).1
      have lower := exc F ⟨Subset.refl _,by simp [support]⟩ ⟨e,he⟩
      have pc := card_pos.mpr (show F.Nonempty from ⟨e,he⟩)
      unfold Bulk
      dsimp only
      by_cases one : F.card = 1
      · have eq : F = {e} := (card_eq_one.mp one).elim fun f hf => by
          rw [hf] at he
          exact hf.trans (congrArg singleton (mem_singleton.mp he).symm)
        have sn : (support F).card = 5 := by simpa [support,eq] using (h e he).2
        refine ⟨by omega,by omega,fun _ => ⟨e,he,?_⟩,by omega,by omega⟩
        intro f hf ne
        rw [eq] at hf
        exact (ne (mem_singleton.mp hf)).elim
      have := ind F (Subset.refl _) cf con (by omega) (by omega)
      exact ⟨by omega,by omega,by omega,by omega,by omega⟩
    unfold Connected at con
    push Not at con
    obtain ⟨J,K,pj,pk,rfl,dis⟩ := con
    have dj := families_disjoint h dis
    have sz := card_union_of_disjoint dj
    have := card_pos.mpr pj
    have := card_pos.mpr pk
    have part : ∀ L, Apart L (J ∪ K) → L.Nonempty → L.card < (J ∪ K).card → Bulk V L := by
      intro L a p lt
      exact ih L ⟨a.1,fun rev => (Nat.not_le.mpr lt) (card_le_card rev)⟩
        (fun e he => h e (a.1 he)) (a.crit h cf) p
        (fun M b => exc M (b.trans a)) (fun M s => ind M (Subset.trans s a.1))
    apply bulk_union h dis
    · have diff : (J ∪ K) \ J = K := by
        ext e
        have d : e ∈ J → e ∈ K → False := fun h1 h2 => disjoint_left.mp dj h1 h2
        simp only [mem_sdiff,mem_union]
        grind
      exact part J ⟨subset_union_left,by rw [diff]; exact dis⟩ pj (by omega)
    · have diff : (J ∪ K) \ K = J := by
        ext e
        have d : e ∈ J → e ∈ K → False := fun h1 h2 => disjoint_left.mp dj h1 h2
        simp only [mem_sdiff,mem_union]
        grind
      exact part K ⟨subset_union_right,by rw [diff]; exact dis.symm⟩ pk (by omega)

end HenningYeo.Odd
