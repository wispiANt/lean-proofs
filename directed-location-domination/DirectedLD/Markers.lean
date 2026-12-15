module

public import DirectedLD.Exchange

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace DirectedLD
variable {V : Type*} [Fintype V] (L : V → Set V)

theorem union_bound {α β : Type*} [DecidableEq β] (s : Finset α)
    (A : α → Finset β) (n : ℕ) (h : ∀ a ∈ s, (A a).card ≤ n) :
    (s.biUnion A).card ≤ s.card * n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [biUnion_insert,card_insert_of_notMem ha,Nat.add_mul,one_mul]
    exact (card_union_le _ _).trans (by
      rw [Nat.add_comm _ n]
      exact Nat.add_le_add (h a (mem_insert_self ..))
        (ih fun b hb => h b (mem_insert_of_mem hb)))

variable {D : Finset V} {z : V}

/-- Retain a family of new patterns separating all but at most one R-row.
The permanent empty pattern can never be discarded. -/
theorem retain (o : Optimal L D) (hz : z ∈ X L D) :
    ∃ U : Finset (Finset V), ∅ ∈ U ∧ Set.InjOn (fun p => p ∩ D) ↑U ∧
      ((R L D).filter fun x => tr L (insert z D) x ∉ U).card ≤ 1 := by
  have out (v) (hv : v ∈ R L D) : v ∉ insert z D := by
    have ne : v ≠ z := fun e => (mem_sdiff.mp hv).2 (e.symm ▸ hz)
    simp [ne,((mem_R L).mp hv).1]
  rcases drop_one L o hz with ⟨a,n,i⟩ | i
  · refine ⟨(P L (insert z D)).erase a,mem_erase.mpr ⟨fun e => n (e ▸ zeroQ L),zeroP L⟩,i,?_⟩
    apply card_le_one.mpr
    have hit (v) (hv : v ∈ (R L D).filter fun x =>
        tr L (insert z D) x ∉ (P L (insert z D)).erase a) :
        v ∉ insert z D ∧ tr L (insert z D) v = a := by
      obtain ⟨r,t⟩ := mem_filter.mp hv
      exact ⟨out v r,by
        by_contra ne
        exact t (mem_erase.mpr ⟨ne,row L (out v r)⟩)⟩
    intro x hx y hy
    obtain ⟨xo,xe⟩ := hit x hx
    obtain ⟨yo,ye⟩ := hit y hy
    by_contra ne
    exact n ((mem_Q L).mpr (.inr ⟨x,xo,y,yo,ne,xe,ye⟩))
  · refine ⟨_,zeroP L,i,card_le_one.mpr ?_⟩
    intro x hx
    exact ((mem_filter.mp hx).2 (row L (out x (mem_filter.mp hx).1))).elim

/-- Unmarked R-rows are simultaneously controlled for all outside columns. -/
theorem markers (o : Optimal L D) :
    ∃ M : Finset V, M ⊆ R L D ∧ M.card ≤ (X L D).card ∧
      ∀ z ∉ D, ∃ U : Finset (Finset V), ∅ ∈ U ∧
        Set.InjOn (fun p => p ∩ D) ↑U ∧
        ∀ x ∈ R L D \ M, x ≠ z → tr L (insert z D) x ∈ U := by
  have ex (v : V) : ∃ U : Finset (Finset V), v ∈ X L D →
      ∅ ∈ U ∧ Set.InjOn (fun p => p ∩ D) ↑U ∧
      ((R L D).filter fun x => tr L (insert v D) x ∉ U).card ≤ 1 := by
    by_cases h : v ∈ X L D
    · obtain ⟨U,u⟩ := retain L o h
      exact ⟨U,fun _ => u⟩
    exact ⟨∅,fun g => (h g).elim⟩
  choose U hu using ex
  let A := fun v => (R L D).filter fun x => tr L (insert v D) x ∉ U v
  let M := (X L D).biUnion A
  have sub : M ⊆ R L D := by
    intro x hx
    obtain ⟨v,_,e⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp e).1
  have sz := union_bound (X L D) A 1 (fun v h => (hu v h).2.2)
  refine ⟨M,sub,by simpa using sz,?_⟩
  intro v hv
  by_cases h : v ∈ X L D
  · refine ⟨U v,(hu v h).1,(hu v h).2.1,?_⟩
    intro x hx _
    by_contra e
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr
      ⟨v,h,mem_filter.mpr ⟨(mem_sdiff.mp hx).1,e⟩⟩)
  · have r : v ∈ R L D := mem_sdiff.mpr ⟨mem_out.mpr hv,h⟩
    refine ⟨_,zeroP L,no_split L o r,?_⟩
    intro x hx ne
    have xd := ((mem_R L).mp (mem_sdiff.mp hx).1).1
    exact row L (by simp [ne,xd])

theorem unmarked (o : Optimal L D) (loopless : ∀ v, v ∉ L v) :
    ∃ W : Finset V, (R L D).card ≤ W.card + (X L D).card ∧
      (∀ x ∈ W, tr L D x ∈ (Q L D).erase ∅) ∧
      ∀ x ∈ W, ∀ y ∈ W, tr L D x = tr L D y →
        ∀ z, x ≠ z → y ≠ z → (z ∈ L x ↔ z ∈ L y) := by
  obtain ⟨M,sub,sz,h⟩ := markers L o
  have c := card_sdiff_add_card_eq_card sub
  refine ⟨R L D \ M,by omega,?_,?_⟩
  · intro x hx
    have r := (mem_R L).mp (mem_sdiff.mp hx).1
    refine mem_erase.mpr ⟨?_,r.2⟩
    intro e
    have ns : L x ≠ ∅ := fun a => r.1 (o.src ((mem_src L).mpr a))
    obtain ⟨v,hv⟩ := Set.nonempty_iff_ne_empty.mpr ns
    have vd : v ∉ D := by
      intro d
      have t := (mem_tr L).mpr (show v ∈ D ∧ v ∈ L x from ⟨d,hv⟩)
      rw [e] at t
      exact notMem_empty _ t
    obtain ⟨U,u,i,m⟩ := h v vd
    have ne : x ≠ v := fun a => loopless x (a.symm ▸ hv)
    have eq : tr L (insert v D) x = ∅ :=
      i (m x hx ne) u (((restrict_tr L (subset_insert v D) x).trans e).trans
        (empty_inter D).symm)
    have t : v ∈ tr L (insert v D) x := (mem_tr L).mpr ⟨mem_insert_self ..,hv⟩
    simp [eq] at t
  · intro x hx y hy e v xv yv
    by_cases vd : v ∈ D
    · simpa [vd] using (show v ∈ tr L D x ↔ v ∈ tr L D y from e ▸ Iff.rfl)
    obtain ⟨U,_,i,m⟩ := h v vd
    have eq : tr L (insert v D) x = tr L (insert v D) y :=
      i (m x hx xv) (m y hy yv) (by simp only [restrict_tr L (subset_insert v D),e])
    simpa using (show v ∈ tr L (insert v D) x ↔ v ∈ tr L (insert v D) y from
      eq ▸ Iff.rfl)
end DirectedLD
