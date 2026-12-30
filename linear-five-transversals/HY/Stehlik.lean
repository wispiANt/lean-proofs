module

public import HY.StehlikHall

@[expose] public section
namespace HenningYeo
open Finset
variable {α : Type*} [DecidableEq α] {V : Finset α}
  {E F G : Finset (Finset α)} {e : Finset α}

namespace Stehlik

/-- An incidence assignment with no singleton fibers. -/
def Joined (E : Finset (Finset α)) : Prop :=
  ∃ f : Finset α → α, ∀ a ∈ E, f a ∈ a ∧ ∃ b ∈ E, a ≠ b ∧ f a = f b

theorem Joined.union (left : Joined F) (right : Joined G) (d : Disjoint F G) :
    Joined (F ∪ G) := by
  obtain ⟨f,hf⟩ := left
  obtain ⟨g,hg⟩ := right
  refine ⟨fun a => if a ∈ F then f a else g a,fun a ha => ?_⟩
  rcases mem_union.mp ha with af|ag
  · obtain ⟨fa,b,bf,ne,eq⟩ := hf a af
    exact ⟨by simpa [af] using fa,b,mem_union_left _ bf,ne,by simpa [af,bf] using eq⟩
  · obtain ⟨ga,b,bg,ne,eq⟩ := hg a ag
    have na := disjoint_left.mp d.symm ag
    have nb := disjoint_left.mp d.symm bg
    exact ⟨by simpa [na] using ga,b,mem_union_right _ bg,ne,by simpa [na,nb] using eq⟩

theorem join_pair {a b : Finset α} {x} (xa : x ∈ a) (xb : x ∈ b) (ne : a ≠ b)
    (out : b ∉ F) (af : a ∈ F) (j : Joined (F.erase a)) : Joined (insert b F) := by
  have pair : Joined ({a,b} : Finset (Finset α)) := by
    refine ⟨fun _ => x,fun v hv => ?_⟩
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨xa,b,by simp,ne,rfl⟩
    · exact ⟨xb,a,by simp,ne.symm,rfl⟩
  have dis : Disjoint ({a,b} : Finset (Finset α)) (F.erase a) := by
    refine disjoint_left.mpr fun v hv ve => ?_
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact notMem_erase _ _ ve
    · exact out (mem_erase.mp ve).2
  have eq : ({a,b} : Finset (Finset α)) ∪ F.erase a = insert b F := by
    rw [Finset.pair_comm,insert_union,singleton_union,insert_erase af]
  exact eq ▸ pair.union j dis

theorem join_matched [Nonempty α] {C : Family α} (p : Pieces V C)
    (f : Finset (Finset α) → Finset α) (inj : Set.InjOn f C)
    (dis : Disjoint (C.biUnion id) (C.image f))
    (localJoin : ∀ K ∈ C, Joined (insert (f K) K)) :
    Joined (C.biUnion id ∪ C.image f) := by
  induction C using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary α,by simp⟩
  | @insert K C out ih =>
    have k : K ∈ insert K C := mem_insert_self _ _
    have j := localJoin K k
    have rest : Joined (C.biUnion id ∪ C.image f) := by
      refine ih (p.sub (subset_insert _ _)) (inj.mono (by simp)) ?_
        (fun L l => localJoin L (mem_insert_of_mem l))
      exact dis.mono (biUnion_subset_biUnion_of_subset_left id (subset_insert _ _))
        (image_mono f (subset_insert _ _))
    have eq : (insert K C).biUnion id ∪ (insert K C).image f =
        insert (f K) K ∪ (C.biUnion id ∪ C.image f) := by
      ext x
      simp only [biUnion_insert,id_eq,image_insert,mem_union,mem_insert]
      tauto
    rw [eq]
    refine j.union rest (disjoint_left.mpr ?_)
    intro x hx hy
    rcases mem_insert.mp hx with rfl | xk <;> rcases mem_union.mp hy with hu | hi
    · exact disjoint_left.mp dis
        (biUnion_subset_biUnion_of_subset_left id (subset_insert _ _) hu) (mem_image_of_mem _ k)
    · obtain ⟨L,l,eq⟩ := mem_image.mp hi
      have lk : L = K := inj (mem_insert_of_mem l) k eq
      exact out (lk ▸ l)
    · obtain ⟨L,l,xl⟩ := mem_biUnion.mp hu
      have kl : K ≠ L := fun eq => out (eq ▸ l)
      exact disjoint_left.mp (sep (p.five K k)
        (p.sep K k L (mem_insert_of_mem l) kl)) xk xl
    · exact disjoint_left.mp dis (part_sub k xk) (image_mono f (subset_insert _ _) hi)

theorem join_stars (h : Five V E) (he : e ∈ E) (c : Critical V E)
    (tight : 2 * tau V E = E.card + 1) (j : Joined (E.erase e)) : Stars V E e 2 := by
  obtain ⟨f,hf⟩ := j
  let S := E.erase e
  let T := S.image f
  let P := fun x => S.filter fun a => f a = x
  have ts : T ⊆ V := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact (h a (mem_erase.mp ha).2).1 (hf a ha).1
  have hit : Hits S T := fun a ha => ⟨f a,mem_image_of_mem _ ha,(hf a ha).1⟩
  have union : T.biUnion P = S := by
    ext a
    exact ⟨fun ha => by
      obtain ⟨x,_,hx⟩ := mem_biUnion.mp ha
      exact (mem_filter.mp hx).1,
      fun ha => mem_biUnion.mpr ⟨f a,mem_image_of_mem _ ha,mem_filter.mpr ⟨ha,rfl⟩⟩⟩
  have dis : (T : Set α).PairwiseDisjoint P := by
    intro x _ y _ ne
    exact disjoint_left.mpr fun a ax ay =>
      ne ((mem_filter.mp ax).2.symm.trans (mem_filter.mp ay).2)
  have big : ∀ x ∈ T, 2 ≤ (P x).card := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨_,b,hb,ne,eq⟩ := hf a ha
    exact one_lt_card.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩,b,mem_filter.mpr ⟨hb,eq.symm⟩,ne⟩
  refine ⟨T,P,ts,?_,union,dis,?_,big⟩
  · have lower := tau_le ts hit
    have drop : tau V S + 1 = tau V E := critical_drop h c he
    have size : S.card + 1 = E.card := card_erase_add_one he
    have count : (∑ x ∈ T, (P x).card) = S.card := by rw [← card_biUnion dis,union]
    have upper : (∑ _x ∈ T, 2) ≤ ∑ x ∈ T, (P x).card := sum_le_sum big
    simp only [count,sum_const] at upper
    change T.card * 2 ≤ S.card at upper
    omega
  · intro x _ a ha
    obtain ⟨ha₁,rfl⟩ := mem_filter.mp ha
    exact (hf a ha₁).1

/-- Delete an edge and prune the remainder to a critical core of the same transversal number.
Each component requires one distinct neighbor outside the core in the
remaining system, by strict Hall. Equality leaves exactly these neighbors. -/
theorem induction_step [Nonempty α] (h : Five V E) (c : Critical V E)
    (con : Connected E) {e} (he : e ∈ E) :
    2 * tau V E ≤ E.card + 1 ∧ (2 * tau V E = E.card + 1 → Joined (E.erase e)) := by
  induction E using Finset.strongInductionOn generalizing e with
  | _ E ih =>
    obtain ⟨F,s,fc,cost⟩ := core (five_sub h (erase_subset e E))
    obtain ⟨C,p,rfl⟩ := pieces (five_sub (five_sub h (erase_subset _ _)) s) fc
    obtain ⟨f,inj,adj,sub,dis⟩ := matching h c con p s he
    have recK : ∀ K ∈ C, ∀ a ∈ K, 2 * tau V K ≤ K.card + 1 ∧
        (2 * tau V K = K.card + 1 → Joined (K.erase a)) := by
      intro K k a ha
      have ks : K ⊆ E.erase e := Subset.trans (part_sub k) s
      exact ih K ⟨Subset.trans ks (erase_subset _ _),
        fun rev => notMem_erase _ _ (ks (rev he))⟩ (p.five K k)
        (p.crit K k) (p.connected K k) ha
    have localBound : ∀ K ∈ C, 2 * tau V K ≤ K.card + 1 := by
      intro K k
      obtain ⟨a,ha⟩ := p.nonempty K k
      exact (recK K k a ha).1
    have sumBound : (∑ K ∈ C, 2 * tau V K) ≤ ∑ K ∈ C, (K.card + 1) :=
      sum_le_sum localBound
    have totals : (∑ K ∈ C, 2 * tau V K) = 2 * tau V (E.erase e) := by
      rw [← Finset.mul_sum,← p.add,cost]
    have sizes : (∑ K ∈ C, (K.card + 1)) = (C.biUnion id ∪ C.image f).card := by
      rw [sum_add_distrib,card_union_of_disjoint dis,card_image_of_injOn inj,← p.size]
      simp
    have inc := union_subset s sub
    have card := card_le_card inc
    have drop := critical_drop h c he
    have es := card_erase_add_one he
    refine ⟨by omega,fun tight => ?_⟩
    have full := eq_of_subset_of_card_le inc (by omega)
    rw [← full]
    refine join_matched p f inj dis ?_
    intro K k
    have eq : 2 * tau V K = K.card + 1 := by
      by_contra ne
      have strict : (∑ K ∈ C, 2 * tau V K) < ∑ K ∈ C, (K.card + 1) :=
        sum_lt_sum localBound ⟨K,k,lt_of_le_of_ne (localBound K k) ne⟩
      omega
    obtain ⟨_,out,meet⟩ := mem_filter.mp (adj K k)
    obtain ⟨x,xf,hx⟩ := not_disjoint_iff.mp meet
    obtain ⟨a,ha,xa⟩ := mem_biUnion.mp hx
    exact join_pair xa xf (fun ae => out (ae ▸ ha)) out ha ((recK K k a ha).2 eq)

end Stehlik

/-- The connected critical bound and the tight factor-critical case,
corresponding to Stehlík (EuroComb 2005), Corollaries 2 and 3.
This proof uses strict Hall on the critical remainder after a deletion. -/
theorem stehlik (h : Five V E) (c : Critical V E) (con : Connected E) {e} (he : e ∈ E) :
    2 * tau V E ≤ E.card + 1 ∧ (2 * tau V E = E.card + 1 → Stars V E e 2) := by
  obtain ⟨x,_⟩ := card_pos.mp (show 0 < e.card by rw [(h e he).2]; decide)
  have : Nonempty α := ⟨x⟩
  obtain ⟨bound,tight⟩ := Stehlik.induction_step h c con he
  exact ⟨bound,fun eq => Stehlik.join_stars h he c eq (tight eq)⟩

end HenningYeo
