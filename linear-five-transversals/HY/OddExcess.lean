module
public import HY.OddSplit

@[expose] public section
namespace HenningYeo.Odd
open Finset
variable {α : Type*} [DecidableEq α] {V : Finset α} {E F G J : Finset (Finset α)}

/-- A subfamily of the retained edges whose support is disjoint from that of the rest. -/
def Apart (J F : Finset (Finset α)) :=
  J ⊆ F ∧ Disjoint (support J) (support (F \ J))

theorem Apart.trans (a : Apart J G) (b : Apart G F) : Apart J F := by
  refine ⟨Subset.trans a.1 b.1,disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨e,he,xe⟩ := mem_biUnion.mp hy
  obtain ⟨ef,ej⟩ := mem_sdiff.mp he
  by_cases eg : e ∈ G
  · exact disjoint_left.mp a.2 hx (sp (mem_sdiff.mpr ⟨eg,ej⟩) xe)
  obtain ⟨f,hf,xf⟩ := mem_biUnion.mp hx
  exact disjoint_left.mp b.2 (sp (a.1 hf) xf) (sp (mem_sdiff.mpr ⟨ef,eg⟩) xe)

theorem Apart.crit (a : Apart J F) (hf : Five V F) (cf : Critical V F) : Critical V J := by
  apply crit_left (G := F \ J) _ a.2
  · rwa [union_sdiff_of_subset a.1]
  · rwa [union_sdiff_of_subset a.1]

theorem Apart.cost (a : Apart J F) (hf : Five V F) {T : Finset α}
    (ts : T ⊆ V) (th : Hits F T) (tc : T.card = tau V F) :
    (T ∩ support J).card = tau V J := by
  have hu : Five V (J ∪ (F \ J)) := by rwa [union_sdiff_of_subset a.1]
  have eq := tau_union hu a.2
  rw [union_sdiff_of_subset a.1] at eq
  have hit : Hits J (T ∩ support J) := by
    intro e he
    obtain ⟨x,hx,xe⟩ := th e (a.1 he)
    exact ⟨x,mem_inter.mpr ⟨hx,sp he xe⟩,xe⟩
  have other : Hits (F \ J) (T \ support J) := by
    intro e he
    obtain ⟨x,hx,xe⟩ := th e (mem_sdiff.mp he).1
    exact ⟨x,mem_sdiff.mpr ⟨hx,fun h => disjoint_left.mp a.2 h (sp he xe)⟩,xe⟩
  have := tau_le (Subset.trans inter_subset_left ts) hit
  have := tau_le (Subset.trans sdiff_subset ts) other
  have := card_inter_add_card_sdiff T (support J)
  omega

theorem Apart.positive (a : Apart J F) (st : Stehlik α) (h : Five V E)
    (c : Critical V E) (con : Connected E) (tight : 2*tau V E = E.card+1)
    (sub : F ⊆ E) (cf : Critical V F) (cost : tau V F + 1 = tau V E)
    (lt : F.card < E.card) (pos : J.Nonempty) : J.card < 2*tau V J := by
  have hj : Five V J := fun e he => h e (sub (a.1 he))
  have hf : Five V F := fun e he => h e (sub he)
  have je := Subset.trans a.1 sub
  have sz := card_le_card a.1
  have rem : (E \ J).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset je]; omega)
  have together := con J (E \ J) pos rem (union_sdiff_of_subset je)
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp together
  obtain ⟨j,jj,xj⟩ := mem_biUnion.mp hx
  obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx'
  obtain ⟨ee,ej⟩ := mem_sdiff.mp he
  have ef : e ∉ F := fun yes =>
    disjoint_left.mp a.2 (sp jj xj) (sp (mem_sdiff.mpr ⟨yes,ej⟩) xe)
  obtain ⟨T,P,ts,tc,cover,pd,hit,big⟩ := (st V E h c con e ee).2 tight
  have incl : F ⊆ E.erase e :=
    fun f ff => mem_erase.mpr ⟨fun eq => ef (eq ▸ ff),sub ff⟩
  have through : ∀ f ∈ E.erase e, ∃ y ∈ T, f ∈ P y := by
    intro f hfe
    rw [← cover] at hfe
    exact mem_biUnion.mp hfe
  have th : Hits F T := by
    intro f ff
    obtain ⟨y,yt,fy⟩ := through f (incl ff)
    exact ⟨y,yt,hit y yt f fy⟩
  have tj := a.cost hf ts th (by omega)
  by_contra! bad
  have count : (∑ y ∈ T, (P y).card) = (E.erase e).card := by
    rw [←card_biUnion pd,cover]
  have pair : ∀ y ∈ T, (P y).card = 2 := by
    intro y yt
    have lower : (∑ _z ∈ T.erase y, 2) ≤ ∑ z ∈ T.erase y, (P z).card :=
      sum_le_sum fun z hz => big z (mem_erase.mp hz).2
    simp at lower
    rw [←add_sum_erase _ _ yt] at count
    have := card_erase_add_one ee
    have := card_erase_add_one yt
    have := big y yt
    omega
  have inside : (T ∩ support J).biUnion P = J := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro f fj
      obtain ⟨y,yt,fy⟩ := through f (incl (a.1 fj))
      exact mem_biUnion.mpr ⟨y,mem_inter.mpr ⟨yt,sp fj (hit y yt f fy)⟩,fy⟩
    · refine card_biUnion_le.trans ?_
      rw [sum_congr rfl (g := fun _ => 2) (fun y hy => pair y (mem_inter.mp hy).1)]
      simp [tj]
      omega
  obtain ⟨U,us,uh,uc⟩ := optimum (V := V) (E := J.erase j)
    (fun f ff => hj f (mem_erase.mp ff).2)
  have cj := a.crit hf cf j jj
  have xv := (hj j jj).1 xj
  have hitAll : Hits E (insert x (U ∪ (T \ support J))) := by
    intro f ff
    by_cases xf : x ∈ f
    · exact ⟨x,mem_insert_self _ _,xf⟩
    by_cases fj : f ∈ J
    · obtain ⟨y,yu,yf⟩ := uh f (mem_erase.mpr ⟨fun eq => xf (eq.symm ▸ xj),fj⟩)
      exact ⟨y,mem_insert_of_mem (mem_union_left _ yu),yf⟩
    obtain ⟨y,yt,fy⟩ := through f (mem_erase.mpr ⟨fun eq => xf (eq.symm ▸ xe),ff⟩)
    have out : y ∉ support J := by
      intro ys
      apply fj
      rw [←inside]
      exact mem_biUnion.mpr ⟨y,mem_inter.mpr ⟨yt,ys⟩,fy⟩
    exact ⟨y,mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨yt,out⟩)),hit y yt f fy⟩
  have := tau_le (insert_subset xv (union_subset us (Subset.trans sdiff_subset ts))) hitAll
  have := card_insert_le x (U ∪ (T \ support J))
  have := card_union_le U (T \ support J)
  have := card_inter_add_card_sdiff T (support J)
  omega

end HenningYeo.Odd
