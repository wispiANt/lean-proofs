module

public import HY.Connected

@[expose] public section
namespace HenningYeo.Stehlik
open Finset
variable {α : Type*} [DecidableEq α] {V : Finset α}
  {E F G : Finset (Finset α)} {e : Finset α}

omit [DecidableEq α] in
theorem five_sub (h : Five V E) (s : F ⊆ E) : Five V F := fun a ha => h a (s ha)

theorem in_support (he : e ∈ E) : e ⊆ support E :=
  fun _ hx => mem_biUnion.mpr ⟨e,he,hx⟩

theorem support_sub (s : F ⊆ E) : support F ⊆ support E := by
  intro x hx
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
  exact in_support (s he) hx

omit [DecidableEq α] in
theorem mono (h : Five V E) (s : F ⊆ E) : tau V F ≤ tau V E := by
  obtain ⟨T,ts,th,tc⟩ := optimum h
  exact (tau_le ts (E := F) (fun e he => th e (s he))).trans tc.le

theorem union_le (hf : Five V F) (hg : Five V G) :
    tau V (F ∪ G) ≤ tau V F + tau V G := by
  obtain ⟨T,ts,th,tc⟩ := optimum hf
  obtain ⟨U,us,uh,uc⟩ := optimum hg
  have hit : Hits (F ∪ G) (T ∪ U) := by
    intro e he
    rcases mem_union.mp he with ef|eg
    · obtain ⟨v,hv,ve⟩ := th e ef
      exact ⟨v,mem_union_left _ hv,ve⟩
    · obtain ⟨v,hv,ve⟩ := uh e eg
      exact ⟨v,mem_union_right _ hv,ve⟩
  exact (tau_le (union_subset ts us) hit).trans ((card_union_le _ _).trans (by rw [tc,uc]))

theorem union_eq (h : Five V (F ∪ G)) (d : Disjoint (support F) (support G)) :
    tau V (F ∪ G) = tau V F + tau V G := by
  refine Nat.le_antisymm (union_le (five_sub h subset_union_left)
    (five_sub h subset_union_right)) ?_
  obtain ⟨T,ts,th,tc⟩ := optimum h
  have lower : ∀ L ⊆ F ∪ G, tau V L ≤ (T ∩ support L).card := by
    intro L sl
    apply tau_le (Subset.trans inter_subset_left ts)
    intro e he
    obtain ⟨x,hx,xe⟩ := th e (sl he)
    exact ⟨x,mem_inter.mpr ⟨hx,in_support he xe⟩,xe⟩
  have dis : Disjoint (T ∩ support F) (T ∩ support G) :=
    d.mono inter_subset_right inter_subset_right
  have le := card_le_card (show (T ∩ support F) ∪ (T ∩ support G) ⊆ T from
    union_subset inter_subset_left inter_subset_left)
  rw [card_union_of_disjoint dis,tc] at le
  exact (Nat.add_le_add (lower _ subset_union_left) (lower _ subset_union_right)).trans le

theorem sep (h : Five V F) (d : Disjoint (support F) (support G)) : Disjoint F G := by
  refine disjoint_left.mpr fun e ef eg => ?_
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by rw [(h e ef).2]; decide)
  exact disjoint_left.mp d (in_support ef hx) (in_support eg hx)

theorem crit_sub (h : Five V (F ∪ G)) (c : Critical V (F ∪ G))
    (d : Disjoint (support F) (support G)) : Critical V F := by
  intro e he
  have ne : e ∉ G := fun eg => disjoint_left.mp (sep (five_sub h subset_union_left) d) he eg
  have dr := c e (mem_union_left _ he)
  have eq : (F ∪ G).erase e = F.erase e ∪ G := by
    ext x
    simp only [mem_erase,mem_union]
    by_cases xe : x = e
    · subst x; simp [ne]
    · simp [xe]
  rw [union_eq h d,eq] at dr
  have ds : Disjoint (support (F.erase e)) (support G) :=
    d.mono_left (support_sub (erase_subset _ _))
  have h' := five_sub h (erase_subset e (F ∪ G))
  rw [eq] at h'
  rw [union_eq h' ds] at dr
  omega

theorem core (h : Five V E) :
    ∃ F ⊆ E, Critical V F ∧ tau V F = tau V E := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases c : Critical V E
    · exact ⟨E,Subset.refl _,c,rfl⟩
    unfold Critical at c
    push Not at c
    obtain ⟨e,he,le⟩ := c
    obtain ⟨F,s,crit,eq⟩ := ih _ (erase_ssubset he) (five_sub h (erase_subset _ _))
    exact ⟨F,Subset.trans s (erase_subset _ _),crit,
      eq.trans (Nat.le_antisymm (mono h (erase_subset _ _)) le)⟩

abbrev Family (α : Type*) := Finset (Finset (Finset α))

structure Pieces (V : Finset α) (C : Family α) : Prop where
  nonempty : ∀ K ∈ C, K.Nonempty
  connected : ∀ K ∈ C, Connected K
  crit : ∀ K ∈ C, Critical V K
  five : ∀ K ∈ C, Five V K
  sep : ∀ K ∈ C, ∀ L ∈ C, K ≠ L → Disjoint (support K) (support L)

variable {C D : Family α}

theorem Pieces.sub (p : Pieces V C) (s : D ⊆ C) : Pieces V D :=
  ⟨fun K k => p.nonempty K (s k), fun K k => p.connected K (s k),
   fun K k => p.crit K (s k), fun K k => p.five K (s k),
   fun K k L l => p.sep K (s k) L (s l)⟩

theorem part_sub (k : E ∈ C) : E ⊆ C.biUnion id :=
  fun _ h => mem_biUnion.mpr ⟨E,k,h⟩

theorem pieces (h : Five V E) (c : Critical V E) :
    ∃ C : Family α, Pieces V C ∧ C.biUnion id = E := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases nz : E.Nonempty
    case neg =>
      have emp := not_nonempty_iff_eq_empty.mp nz
      exact ⟨∅,⟨by simp,by simp,by simp,by simp,by simp⟩,by simp [emp]⟩
    by_cases con : Connected E
    · exact ⟨{E},⟨by simpa using nz,by simpa using con,by simpa using c,
        by simpa using h,by simp⟩,by simp⟩
    unfold Connected at con
    push Not at con
    obtain ⟨F,G,hf,hg,rfl,d⟩ := con
    have dis := sep (five_sub h subset_union_left) d
    have sizes := card_union_of_disjoint dis
    have pf := card_pos.mpr hf
    have pg := card_pos.mpr hg
    obtain ⟨C,p,eq⟩ := ih F ⟨subset_union_left,fun s => by have := card_le_card s; omega⟩
      (five_sub h subset_union_left) (crit_sub h c d)
    obtain ⟨D,q,eq'⟩ := ih G ⟨subset_union_right,fun s => by have := card_le_card s; omega⟩
      (five_sub h subset_union_right)
      (crit_sub (by rwa [union_comm]) (by rwa [union_comm]) d.symm)
    have cross : ∀ K ∈ C, ∀ L ∈ D, Disjoint (support K) (support L) := by
      intro K k L l
      rw [← eq,← eq'] at d
      exact d.mono (support_sub (part_sub k)) (support_sub (part_sub l))
    refine ⟨C ∪ D,⟨?_,?_,?_,?_,?_⟩,by rw [union_biUnion,eq,eq']⟩
    · intro K k; exact (mem_union.mp k).elim (p.nonempty K) (q.nonempty K)
    · intro K k; exact (mem_union.mp k).elim (p.connected K) (q.connected K)
    · intro K k; exact (mem_union.mp k).elim (p.crit K) (q.crit K)
    · intro K k; exact (mem_union.mp k).elim (p.five K) (q.five K)
    · intro K k L l ne
      rcases mem_union.mp k with k|k <;> rcases mem_union.mp l with l|l
      · exact p.sep K k L l ne
      · exact cross K k L l
      · exact (cross L l K k).symm
      · exact q.sep K k L l ne

theorem Pieces.five_union (p : Pieces V C) : Five V (C.biUnion id) := by
  intro e he
  obtain ⟨K,k,he⟩ := mem_biUnion.mp he
  exact p.five K k e he

theorem Pieces.add (p : Pieces V C) :
    tau V (C.biUnion id) = ∑ K ∈ C, tau V K := by
  induction C using Finset.induction_on with
  | empty => simp [tau_empty]
  | @insert K C out ih =>
    have d : Disjoint (support K) (support (C.biUnion id)) := by
      refine disjoint_left.mpr fun x hx hy => ?_
      obtain ⟨e,he,xe⟩ := mem_biUnion.mp hy
      obtain ⟨L,l,el⟩ := mem_biUnion.mp he
      have ne : K ≠ L := fun eq => out (eq.symm ▸ l)
      exact disjoint_left.mp (p.sep K (mem_insert_self _ _) L (mem_insert_of_mem l) ne)
        hx (in_support el xe)
    have h := p.five_union
    rw [biUnion_insert] at h
    rw [biUnion_insert,sum_insert out,union_eq h d,ih (p.sub (subset_insert _ _))]
    rfl

theorem Pieces.size (p : Pieces V C) :
    (C.biUnion id).card = ∑ K ∈ C, K.card := by
  exact card_biUnion (fun K k L l ne => Stehlik.sep (p.five K k) (p.sep K k L l ne))

end HenningYeo.Stehlik
