module
public import HY.Connected

@[expose] public section
namespace HenningYeo.Odd
open Finset
variable {α : Type*} [DecidableEq α] {V : Finset α} {E F G J : Finset (Finset α)}

def Stehlik (α : Type*) [DecidableEq α] :=
  ∀ (W : Finset α) (F : Finset (Finset α)), Five W F → Critical W F → Connected F →
    ∀ e ∈ F, 2 * tau W F ≤ F.card + 1 ∧ (2 * tau W F = F.card + 1 → Stars W F e 2)

theorem sp {e : Finset α} {x} (he : e ∈ F) (hx : x ∈ e) : x ∈ support F :=
  mem_biUnion.mpr ⟨e,he,hx⟩

omit [DecidableEq α] in
theorem tau_mono (h : Five V E) (sub : F ⊆ E) : tau V F ≤ tau V E := by
  obtain ⟨T,ts,th,tc⟩ := optimum h
  rw [← tc]
  exact tau_le ts fun e he => th e (sub he)

theorem hit_union {T U : Finset α} (ht : Hits F T) (hu : Hits G U) :
    Hits (F ∪ G) (T ∪ U) := by
  intro e he
  rcases mem_union.mp he with a|a
  · obtain ⟨x,hx,xe⟩ := ht e a
    exact ⟨x,mem_union_left _ hx,xe⟩
  obtain ⟨x,hx,xe⟩ := hu e a
  exact ⟨x,mem_union_right _ hx,xe⟩

theorem tau_union_le (hf : Five V F) (hg : Five V G) :
    tau V (F ∪ G) ≤ tau V F + tau V G := by
  obtain ⟨T,ts,th,tc⟩ := optimum hf
  obtain ⟨U,us,uh,uc⟩ := optimum hg
  rw [← tc, ← uc]
  exact (tau_le (union_subset ts us) (hit_union th uh)).trans (card_union_le _ _)

theorem tau_union (h : Five V (F ∪ G)) (dis : Disjoint (support F) (support G)) :
    tau V (F ∪ G) = tau V F + tau V G := by
  refine le_antisymm (tau_union_le (fun e he => h e (mem_union_left _ he))
    (fun e he => h e (mem_union_right _ he))) ?_
  obtain ⟨T,ts,th,tc⟩ := optimum h
  have a : Hits F (T ∩ support F) := by
    intro e he
    obtain ⟨x,hx,xe⟩ := th e (mem_union_left _ he)
    exact ⟨x,mem_inter.mpr ⟨hx,sp he xe⟩,xe⟩
  have b : Hits G (T \ support F) := by
    intro e he
    obtain ⟨x,hx,xe⟩ := th e (mem_union_right _ he)
    exact ⟨x,mem_sdiff.mpr ⟨hx,fun mem => disjoint_left.mp dis mem (sp he xe)⟩,xe⟩
  have := tau_le (Subset.trans inter_subset_left ts) a
  have := tau_le (Subset.trans sdiff_subset ts) b
  have := card_inter_add_card_sdiff T (support F)
  omega

theorem crit_left (h : Five V (F ∪ G)) (dis : Disjoint (support F) (support G))
    (c : Critical V (F ∪ G)) : Critical V F := by
  intro e he
  have ne : e ∉ G := by
    have sz := (h e (mem_union_left _ he)).2
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by omega)
    exact fun eg => disjoint_left.mp dis (sp he hx) (sp eg hx)
  have eq : (F ∪ G).erase e = F.erase e ∪ G := by
    ext y
    simp only [mem_erase, mem_union]
    grind
  have sub : support (F.erase e) ⊆ support F := by
    intro x hx
    obtain ⟨f,hf,hx⟩ := mem_biUnion.mp hx
    exact sp (mem_erase.mp hf).2 hx
  have h' : Five V (F.erase e ∪ G) := by
    rw [←eq]
    exact fun f hf => h f (mem_erase.mp hf).2
  have drop := c e (mem_union_left _ he)
  rw [tau_union h dis, eq, tau_union h' (Disjoint.mono_left sub dis)] at drop
  omega

theorem core (h : Five V E) : ∃ F ⊆ E, Critical V F ∧ tau V F = tau V E := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases c : Critical V E
    · exact ⟨E,Subset.refl _,c,rfl⟩
    unfold Critical at c
    push Not at c
    obtain ⟨e,he,ht⟩ := c
    obtain ⟨F,s,a,b⟩ := ih _ (erase_ssubset he) (fun f hf => h f (mem_erase.mp hf).2)
    exact ⟨F,Subset.trans s (erase_subset _ _),a,b.trans
      (le_antisymm (tau_mono h (erase_subset _ _)) ht)⟩

theorem split_triple (h : Five V E) (c : Critical V E) {x} (hx : x ∈ V)
    (big : 3 ≤ (E.filter fun e => x ∈ e).card) :
    ∃ F ⊆ E, Critical V F ∧ tau V F + 1 = tau V E ∧ F.card + 3 ≤ E.card ∧ x ∉ support F := by
  let H := E.filter fun e => x ∉ e
  have hs : H ⊆ E := filter_subset _ _
  have hf : Five V H := fun e he => h e (hs he)
  obtain ⟨F,sub,crit,eq⟩ := core hf
  have sz : (E.filter fun e => x ∈ e).card + H.card = E.card :=
    card_filter_add_card_filter_not _
  refine ⟨F,Subset.trans sub hs,crit,?_,by have := card_le_card sub; omega,?_⟩
  · obtain ⟨e,he⟩ := card_pos.mp (show 0 < (E.filter fun e => x ∈ e).card by omega)
    obtain ⟨mem,xe⟩ := mem_filter.mp he
    have he' : H ⊆ E.erase e := by
      intro f hf'
      obtain ⟨mem',xf⟩ := mem_filter.mp hf'
      exact mem_erase.mpr ⟨fun eq' => xf (eq'.symm ▸ xe),mem'⟩
    have upper := tau_mono (V := V) (fun f hf' => h f (mem_erase.mp hf').2) he'
    have := c e mem
    obtain ⟨T,ts,th,tc⟩ := optimum hf
    have hit : Hits E (insert x T) := by
      intro f ff
      by_cases xf : x ∈ f
      · exact ⟨x,mem_insert_self _ _,xf⟩
      obtain ⟨y,hy,yf⟩ := th f (mem_filter.mpr ⟨ff,xf⟩)
      exact ⟨y,mem_insert_of_mem hy,yf⟩
    have := tau_le (insert_subset hx ts) hit
    have := card_insert_le x T
    omega
  · intro mem
    obtain ⟨e,he,xe⟩ := mem_biUnion.mp mem
    exact (mem_filter.mp (sub he)).2 xe

end HenningYeo.Odd
