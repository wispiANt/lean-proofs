module

public import HY.StehlikCore
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section
namespace HenningYeo.Stehlik
open Finset
variable {α : Type*} [DecidableEq α] {V : Finset α}
  {E F G : Finset (Finset α)} {e : Finset α} {C D : Family α}

def nbr (E K : Finset (Finset α)) :=
  E.filter fun a => a ∉ K ∧ ¬Disjoint a (support K)

theorem nbr_nonempty (con : Connected E) (s : F ⊆ E) (nf : F.Nonempty)
    (out : e ∈ E) (ne : e ∉ F) : (nbr E F).Nonempty := by
  have dis := con F (E \ F) nf ⟨e,mem_sdiff.mpr ⟨out,ne⟩⟩ (union_sdiff_of_subset s)
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp dis
  obtain ⟨a,ha,xa⟩ := mem_biUnion.mp hy
  exact ⟨a,mem_filter.mpr ⟨(mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2,
    not_disjoint_iff.mpr ⟨x,xa,hx⟩⟩⟩

theorem nbr_absorb (h : Five V E) (s : F ⊆ E) (c : Critical V F) (he : e ∈ nbr E F) :
    tau V (insert e F) ≤ tau V F := by
  obtain ⟨he,_,hit⟩ := mem_filter.mp he
  obtain ⟨x,xe,hx⟩ := not_disjoint_iff.mp hit
  obtain ⟨a,ha,xa⟩ := mem_biUnion.mp hx
  obtain ⟨T,ts,th,tc⟩ := optimum (five_sub (five_sub h s) (erase_subset a F))
  have covers : Hits (insert e F) (insert x T) := by
    intro b hb
    rcases mem_insert.mp hb with rfl | bf
    · exact ⟨x,mem_insert_self _ _,xe⟩
    by_cases eq : b = a
    · subst b; exact ⟨x,mem_insert_self _ _,xa⟩
    obtain ⟨y,yt,yb⟩ := th b (mem_erase.mpr ⟨eq,bf⟩)
    exact ⟨y,mem_insert_of_mem yt,yb⟩
  have := tau_le (insert_subset ((h e he).1 xe) ts) covers
  have := card_insert_le x T
  have := c a ha
  omega

theorem union_sum (C : Family α) (f : Finset (Finset α) → Finset (Finset α))
    (h : ∀ K ∈ C, Five V (f K)) : tau V (C.biUnion f) ≤ ∑ K ∈ C, tau V (f K) := by
  induction C using Finset.induction_on with
  | empty => simp [tau_empty]
  | @insert K C out ih =>
    have hm : ∀ L ∈ C, Five V (f L) := fun L l => h L (mem_insert_of_mem l)
    have hu : Five V (C.biUnion f) := by
      intro a ha
      obtain ⟨L,l,ha⟩ := mem_biUnion.mp ha
      exact hm L l a ha
    rw [biUnion_insert,sum_insert out]
    exact (union_le (h K (mem_insert_self _ _)) hu).trans (Nat.add_le_add_left (ih hm) _)

theorem absorption (h : Five V E) (p : Pieces V C) (s : C.biUnion id ⊆ E)
    (f : Finset (Finset α) → Finset α) (adj : ∀ K ∈ C, f K ∈ nbr E K) :
    tau V (C.biUnion id ∪ C.image f) ≤ tau V (C.biUnion id) := by
  let g := fun K => insert (f K) K
  have gs : ∀ K ∈ C, g K ⊆ E := fun K k =>
    insert_subset (mem_filter.mp (adj K k)).1 (Subset.trans (part_sub k) s)
  have ug : C.biUnion g = C.biUnion id ∪ C.image f := by
    ext e
    simp only [g,mem_biUnion,mem_insert,mem_union,mem_image,id_eq]
    constructor
    · rintro ⟨K,k,eq|he⟩
      · exact Or.inr ⟨K,k,eq.symm⟩
      · exact Or.inl ⟨K,k,he⟩
    · rintro (⟨K,k,he⟩|⟨K,k,eq⟩)
      · exact ⟨K,k,Or.inr he⟩
      · exact ⟨K,k,Or.inl eq.symm⟩
  rw [← ug,p.add]
  refine (union_sum C g (fun K k => five_sub h (gs K k))).trans (sum_le_sum ?_)
  intro K k
  exact nbr_absorb h (Subset.trans (part_sub k) s) (p.crit K k) (adj K k)

/-- Every outside edge meeting this union must occur among its neighbors. -/
theorem boundary_disjoint :
    Disjoint (support (C.biUnion id)) (support (E \ (C.biUnion id ∪ C.biUnion (nbr E)))) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨a,ha,xa⟩ := mem_biUnion.mp hx
  obtain ⟨K,k,ak⟩ := mem_biUnion.mp ha
  obtain ⟨b,hb,xb⟩ := mem_biUnion.mp hy
  obtain ⟨be,out⟩ := mem_sdiff.mp hb
  have bk : b ∉ K := fun h => out (mem_union_left _ (part_sub k h))
  exact out (mem_union_right _ (mem_biUnion.mpr ⟨K,k,mem_filter.mpr
    ⟨be,bk,not_disjoint_iff.mpr ⟨x,xb,in_support ak xa⟩⟩⟩))

theorem outside (p : Pieces V C) (a : e ∈ C.biUnion (nbr E)) :
    e ∈ E ∧ e ∉ C.biUnion id := by
  obtain ⟨K,k,he⟩ := mem_biUnion.mp a
  obtain ⟨he,ne,meet⟩ := mem_filter.mp he
  refine ⟨he,fun hy => ?_⟩
  obtain ⟨L,l,el⟩ := mem_biUnion.mp hy
  have lk : L ≠ K := fun eq => ne (eq ▸ (show e ∈ L from el))
  exact meet ((p.sep L l K k lk).mono_left (in_support el))

theorem no_saturation (h : Five V E) (c : Critical V E) (p : Pieces V C)
    (s : C.biUnion id ⊆ E) (f : Finset (Finset α) → Finset α)
    (adj : ∀ K ∈ C, f K ∈ nbr E K) (non : C.Nonempty)
    (sat : C.image f = C.biUnion (nbr E)) : False := by
  let F := C.biUnion id
  let N := C.biUnion (nbr E)
  let G := E \ (F ∪ N)
  have fn : F ∪ N ⊆ E := union_subset s (fun _ a => (outside p a).1)
  have full : (F ∪ N) ∪ G = E := union_sdiff_of_subset fn
  have absorb : tau V (F ∪ N) ≤ tau V F := by
    unfold N
    rw [← sat]
    exact absorption h p s f adj
  have ub := union_le (five_sub h fn) (five_sub h (show G ⊆ E from sdiff_subset))
  rw [full] at ub
  obtain ⟨K,k⟩ := non
  have mem : f K ∈ N := mem_biUnion.mpr ⟨K,k,adj K k⟩
  obtain ⟨fe,nf⟩ := outside p mem
  have sub : F ∪ G ⊆ E.erase (f K) := by
    refine union_subset ?_ ?_
    · exact fun a ha => mem_erase.mpr ⟨fun eq => nf (eq ▸ ha),s ha⟩
    · intro a ha
      obtain ⟨ae,out⟩ := mem_sdiff.mp ha
      exact mem_erase.mpr ⟨fun eq => out (mem_union_right _ (eq.symm ▸ mem)),ae⟩
  have h' := five_sub h (erase_subset (f K) E)
  have lb := mono h' sub
  rw [union_eq (five_sub h' sub) boundary_disjoint] at lb
  have := c (f K) fe
  omega

theorem hall {ι β : Type*} [DecidableEq β] [Inhabited β] (S : Finset ι)
    (t : ι → Finset β) (h : ∀ D ⊆ S, D.card ≤ (D.biUnion t).card) :
    ∃ f : ι → β, Set.InjOn f S ∧ ∀ x ∈ S, f x ∈ t x := by
  classical
  have condition : ∀ D : Finset S, D.card ≤ (D.biUnion fun x => t x).card := by
    intro D
    have s : D.image Subtype.val ⊆ S := by
      intro x hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      exact y.property
    have := h _ s
    rw [card_image_of_injective _ Subtype.val_injective,image_biUnion] at this
    exact this
  obtain ⟨g,inj,adj⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (fun x : S => t x)).mp condition
  let f := fun x => if hx : x ∈ S then g ⟨x,hx⟩ else default
  refine ⟨f,?_,fun x hx => by simpa [f,hx] using adj ⟨x,hx⟩⟩
  intro x hx y hy eq
  have eq' : g ⟨x,hx⟩ = g ⟨y,hy⟩ := by simpa [f,show x ∈ S from hx,show y ∈ S from hy] using eq
  exact congrArg Subtype.val (inj eq')

/-- In a connected critical system, a nonempty collection of connected critical pieces
with disjoint supports that leaves an edge outside has more outside neighbors than pieces.
Induct on the collection to deduce ordinary Hall from the strict inequalities
for proper subcollections. Equality would allow absorbing the entire boundary
into the components, making each boundary edge redundant. -/
theorem strict_hall (h : Five V E) (c : Critical V E) (con : Connected E)
    (p : Pieces V C) (s : C.biUnion id ⊆ E) (out : e ∈ E) (ne : e ∉ C.biUnion id)
    (non : C.Nonempty) : C.card < (C.biUnion (nbr E)).card := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    have proper : ∀ D : Family α, D ⊂ C → D.Nonempty → D.card < (D.biUnion (nbr E)).card := by
      intro D dc dn
      have sub := biUnion_subset_biUnion_of_subset_left id dc.1
      exact ih D dc (p.sub dc.1) (Subset.trans sub s) (fun h => ne (sub h)) dn
    have weak : C.card ≤ (C.biUnion (nbr E)).card := by
      obtain ⟨K,k⟩ := non
      have sz := card_erase_add_one k
      by_cases rem : (C.erase K).Nonempty
      · have := proper _ (erase_ssubset k) rem
        have := card_le_card (biUnion_subset_biUnion_of_subset_left (nbr E) (erase_subset K C))
        omega
      · have := not_nonempty_iff_eq_empty.mp rem
        rw [this,card_empty] at sz
        have pos := card_pos.mpr (nbr_nonempty con (Subset.trans (part_sub k) s)
          (p.nonempty _ k) out (fun a => ne (part_sub k a)))
        have := card_le_card (subset_biUnion_of_mem (nbr E) k)
        omega
    have cond : ∀ D ⊆ C, D.card ≤ (D.biUnion (nbr E)).card := by
      intro D sub
      by_cases eq : D = C
      · subst D; exact weak
      by_cases dn : D.Nonempty
      · exact (proper D (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩) dn).le
      · simp [not_nonempty_iff_eq_empty.mp dn]
    obtain ⟨f,inj,adj⟩ := hall C (nbr E) cond
    have sub : C.image f ⊆ C.biUnion (nbr E) := by
      intro a ha
      obtain ⟨K,k,rfl⟩ := mem_image.mp ha
      exact mem_biUnion.mpr ⟨K,k,adj K k⟩
    by_contra! le
    exact no_saturation h c p s f adj non
      (eq_of_subset_of_card_le sub (by rw [card_image_of_injOn inj]; exact le))

/-- Match the pieces to distinct outside neighbors while excluding
one specified edge outside their union. -/
theorem matching (h : Five V E) (c : Critical V E) (con : Connected E)
    (p : Pieces V C) (s : C.biUnion id ⊆ E.erase e) (he : e ∈ E) :
    ∃ f : Finset (Finset α) → Finset α, Set.InjOn f C ∧
      (∀ K ∈ C, f K ∈ nbr E K) ∧ C.image f ⊆ E.erase e ∧
      Disjoint (C.biUnion id) (C.image f) := by
  let t := fun K => (nbr E K).erase e
  have cond : ∀ D ⊆ C, D.card ≤ (D.biUnion t).card := by
    intro D dc
    by_cases dn : D.Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp dn]
    have sub := Subset.trans (biUnion_subset_biUnion_of_subset_left id dc) s
    have strict := strict_hall h c con (p.sub dc) (Subset.trans sub (erase_subset _ _)) he
      (fun he' => notMem_erase _ _ (sub he')) dn
    have incl : D.biUnion (nbr E) ⊆ insert e (D.biUnion t) := by
      intro a ha
      obtain ⟨K,k,ha⟩ := mem_biUnion.mp ha
      by_cases ae : a = e
      · exact mem_insert.mpr (Or.inl ae)
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨K,k,mem_erase.mpr ⟨ae,ha⟩⟩)
    have := card_le_card incl
    have := card_insert_le e (D.biUnion t)
    omega
  obtain ⟨f,inj,adj⟩ := hall C t cond
  have a : ∀ K ∈ C, f K ∈ nbr E K := fun K k => (mem_erase.mp (adj K k)).2
  refine ⟨f,inj,a,?_,?_⟩
  · intro x hx
    obtain ⟨K,k,rfl⟩ := mem_image.mp hx
    exact mem_erase.mpr ⟨(mem_erase.mp (adj K k)).1,(mem_filter.mp (a K k)).1⟩
  · refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨K,k,rfl⟩ := mem_image.mp hy
    exact (outside p (E := E) (mem_biUnion.mpr ⟨K,k,a K k⟩)).2 hx

end HenningYeo.Stehlik
