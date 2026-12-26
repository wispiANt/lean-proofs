module
public import KSUrectContact
public import KSUordWords
@[expose] public section
namespace URect
open Finset KS KSWarning KSLocal U ULocal
noncomputable section
variable {V : Type} [Fintype V] [LinearOrder V]
variable {E : V → V → Prop} {P W I : Finset V} {K u t R L : ℕ} {a : Clock E P}

omit [Fintype V] in
theorem boundary (a : Clock E P) (u R : ℕ) (hr : 0 < R) (W : Finset V) :
    ∃ j, u+1 ≤ j ∧ j ≤ u+R ∧ (W.filter (fun v => a.rank v = j+1)).card * R ≤ W.card := by
  let B := fun i => W.filter fun v => a.rank v = u+1+i+1
  have d : ∀ i ∈ range R, ∀ j ∈ range R, i ≠ j → Disjoint (B i) (B j) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro x hi hj
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    omega
  have sub : (range R).biUnion B ⊆ W := by
    intro x hx
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp h).1
  obtain ⟨j,hj,mi⟩ := exists_min_image (range R) (fun i => (B i).card)
    ⟨0,mem_range.mpr hr⟩
  have e := card_le_card sub
  rw [card_biUnion (by exact fun _ hi _ hj ne => d _ hi _ hj ne)] at e
  have h := mem_range.mp hj
  refine ⟨u+1+j,by omega,by omega,?_⟩
  simpa [mul_comm] using (sum_le_sum mi).trans e

def span (a : Clock E P) (I : Finset V) := I ∪ I.image a.activator

omit [Fintype V] in
theorem span_active (h : closed a t I) (sym : rev E = E)
    {w : V} (hw : w ∈ span a I) (pos : 0 < a.rank w) :
    a.activator w ∈ span a I := by
  rcases mem_union.mp hw with i | x
  · exact mem_union_right _ (mem_image_of_mem _ i)
  obtain ⟨v,hv,rfl⟩ := mem_image.mp x
  rw [a.reverse sym (Nat.zero_lt_of_lt (h.1 _ hv)) pos rfl]
  exact mem_union_left _ hv

omit [Fintype V] in
theorem span_np (h : closed a t I) {w : V} (hw : w ∈ span a I) : w ∉ P := by
  rcases mem_union.mp hw with i | x
  · exact (a.step _ (Nat.zero_lt_of_lt (h.1 _ i))).2.1
  obtain ⟨v,hv,rfl⟩ := mem_image.mp x
  exact (a.step _ (Nat.zero_lt_of_lt (h.1 _ hv))).2.2.1

theorem augment (h : closed a t I) {j : ℕ} (jt : j ≤ t) :
    ∃ B ⊆ span a I, I ⊆ B ∧ (∀ v ∈ B, j < a.rank v) ∧
      (∀ v ∈ B, ∀ w, a.dep v w → (t < a.rank w → w ∈ I) ∧
        (w ∈ span a I → j < a.rank w → w ∈ B)) ∧
      (∀ w ∈ B, w ∉ I → ∃ v ∈ B, a.dep v w) := by
  classical
  let W := span a I
  let ok := fun B : Finset V => I ⊆ B ∧ (∀ v ∈ B, j < a.rank v) ∧
      (∀ v ∈ B, ∀ w, a.dep v w → (t < a.rank w → w ∈ I) ∧
        (w ∈ W → j < a.rank w → w ∈ B))
  let C := I ∪ W.filter (fun x => j < a.rank x ∧ a.rank x ≤ t)
  have cw : C ⊆ W := union_subset subset_union_left (filter_subset _ _)
  have good : ok C := by
    have jc : ∀ v ∈ C, j < a.rank v := by
      intro v hv
      exact (mem_union.mp hv).elim (fun a => jt.trans_lt (h.1 v a))
        (fun b => (mem_filter.mp b).2.1)
    refine ⟨subset_union_left,jc,?_⟩
    intro v hv w d
    have g : t < a.rank w → w ∈ I := by
      intro tw
      rcases mem_union.mp hv with m | b
      · exact h.2 v m w tw d
      have hi := (mem_filter.mp b).2.2
      have f := (a.step v (Nat.zero_lt_of_lt (jc _ hv))).2.2.2 w d.1 d.2.1 d.2.2
      omega
    refine ⟨g,?_⟩
    intro ww jw
    rcases lt_or_ge t (a.rank w) with b | b
    · exact mem_union_left _ (g b)
    exact mem_union_right _ (mem_filter.mpr ⟨ww,jw,b⟩)
  obtain ⟨B,hb,mi⟩ := exists_min_image (W.powerset.filter ok) Finset.card
    ⟨C,mem_filter.mpr ⟨mem_powerset.mpr cw,good⟩⟩
  obtain ⟨bw,sub,rank,cl⟩ := mem_filter.mp hb
  refine ⟨B,mem_powerset.mp bw,sub,rank,cl,?_⟩
  intro w hw wi
  by_contra! no
  apply (card_erase_lt_of_mem hw).not_ge
  apply mi
  refine mem_filter.mpr ⟨mem_powerset.mpr
    ((erase_subset _ _).trans (mem_powerset.mp bw)),?_,?_,?_⟩
  · intro i hi
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,sub hi⟩
  · exact fun _ hi => rank _ (mem_of_mem_erase hi)
  intro i hi y d
  have c := cl _ (mem_of_mem_erase hi) _ d
  exact ⟨c.1,fun yw jy => mem_erase.mpr
    ⟨by rintro rfl; exact no _ (mem_of_mem_erase hi) d,c.2 yw jy⟩⟩
end
end URect
