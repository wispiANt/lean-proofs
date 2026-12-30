module

public import HY.Critical

@[expose] public section
namespace HenningYeo
open Finset
variable {α : Type*} [DecidableEq α]

def support (E : Finset (Finset α)) := E.biUnion id

/-- No partition of the edge set into two inhabited families on disjoint supports. -/
def Connected (E : Finset (Finset α)) :=
  ∀ F G : Finset (Finset α), F.Nonempty → G.Nonempty → F ∪ G = E →
    ¬ Disjoint (support F) (support G)

theorem supported {V : Finset α} {E : Finset (Finset α)} (h : Five V E) :
    support E ⊆ V ∧ Five (support E) E := by
  constructor
  · intro x hx
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    exact (h e he).1 hx
  · exact fun e he => ⟨fun _ hx => mem_biUnion.mpr ⟨e,he,hx⟩,(h e he).2⟩

theorem restrict_tau {V W : Finset α} {E : Finset (Finset α)}
    (h : Five W E) (sub : W ⊆ V) : tau W E = tau V E := by
  obtain ⟨T,ht,hc,hs⟩ := optimum h
  have upper := tau_le (Subset.trans ht sub) hc
  obtain ⟨U,_,hu,us⟩ := optimum (E := E) (V := V)
    (fun e he => ⟨Subset.trans (h e he).1 sub,(h e he).2⟩)
  have hit : Hits E (U ∩ W) := by
    intro e he
    obtain ⟨v,hv,ve⟩ := hu e he
    exact ⟨v,mem_inter.mpr ⟨hv,(h e he).1 ve⟩,ve⟩
  have := tau_le inter_subset_right hit
  have := card_le_card (inter_subset_left (s₁ := U) (s₂ := W))
  omega

def CoreGoal (α : Type*) [DecidableEq α] :=
  ∀ (V : Finset α) (E : Finset (Finset α)), Five V E → Linear E → 2 ≤ E.card →
    Bounded V E 3 → Critical V E → Connected E → support E = V →
    3520 * tau V E < 580 * V.card + 735 * E.card

theorem low_of_core (core : CoreGoal α) : LowGoal α := by
  intro V E h l hm bd
  suffices result : 3520 * tau V E < 580 * V.card + 735 * E.card from fun _ => result
  induction E using Finset.strongInductionOn generalizing V with
  | _ E ih =>
    by_cases one : E.card = 1
    · exact single_edge h one
    obtain ⟨sub,hs⟩ := supported h
    have eq := restrict_tau hs sub
    by_cases crit : Critical V E
    swap
    · unfold Critical at crit
      push Not at crit
      obtain ⟨e,he,ht⟩ := crit
      have s := erase_subset e E
      have := card_erase_add_one he
      have := ih _ (erase_ssubset he) (V := V) (fun f hf => h f (s hf))
        (fun f hf g hg => l f (s hf) g (s hg)) (by omega)
        (fun x hx => (card_le_card (filter_subset_filter _ s)).trans (bd x hx))
      omega
    by_cases con : Connected E
    · have c : Critical (support E) E := by
        intro e he
        rw [restrict_tau (V := V) (E := E.erase e)
          (fun f hf => hs f (mem_erase.mp hf).2) sub, eq]
        exact crit e he
      have := core _ E hs l (by omega) (fun x hx => bd x (sub hx)) c con rfl
      have := card_le_card sub
      omega
    unfold Connected at con
    push Not at con
    obtain ⟨F,G,hf,hg,rfl,dis⟩ := con
    have split : Disjoint F G := by
      refine disjoint_left.mpr fun e ef eg => ?_
      have he := (h e (mem_union_left G ef)).2
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by omega)
      exact disjoint_left.mp dis (mem_biUnion.mpr ⟨e,ef,hx⟩) (mem_biUnion.mpr ⟨e,eg,hx⟩)
    have sum := card_union_of_disjoint split
    have pf := card_pos.mpr hf
    have pg := card_pos.mpr hg
    have part : ∀ J : Finset (Finset α), J ⊆ F ∪ G → 0 < J.card → J.card < (F ∪ G).card →
        3520 * tau (support J) J < 580 * (support J).card + 735 * J.card := by
      intro J sj pj lt
      have hj : Five V J := fun e he => h e (sj he)
      obtain ⟨sv,jh⟩ := supported hj
      have jl : Linear J := fun e he f hf' => l e (sj he) f (sj hf')
      have jb : Bounded (support J) J 3 := fun x hx =>
        (card_le_card (filter_subset_filter _ sj)).trans (bd x (sv hx))
      exact ih J ⟨sj,fun back => (Nat.not_le.mpr lt) (card_le_card back)⟩ (support J) jh jl pj jb
    have a := part F subset_union_left pf (by omega)
    have b := part G subset_union_right pg (by omega)
    have sf := supported (E := F) (V := V) (fun e he => h e (mem_union_left G he))
    have sg := supported (E := G) (V := V) (fun e he => h e (mem_union_right F he))
    have vs := card_le_card (union_subset sf.1 sg.1)
    rw [card_union_of_disjoint dis] at vs
    obtain ⟨T,ts,th,tc⟩ := optimum sf.2
    obtain ⟨U,us,uh,uc⟩ := optimum sg.2
    have hit : Hits (F ∪ G) (T ∪ U) := by
      intro e he
      rcases mem_union.mp he with ef|eg
      · obtain ⟨v,hv,ve⟩ := th e ef
        exact ⟨v,mem_union_left _ hv,ve⟩
      · obtain ⟨v,hv,ve⟩ := uh e eg
        exact ⟨v,mem_union_right _ hv,ve⟩
    have := tau_le (union_subset (Subset.trans ts sf.1) (Subset.trans us sg.1)) hit
    have := card_union_le T U
    omega

end HenningYeo
