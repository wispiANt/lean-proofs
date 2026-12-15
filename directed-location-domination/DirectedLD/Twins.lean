module

public import DirectedLD.Markers

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace DirectedLD
variable {V : Type*} [Fintype V] (L : V → Set V)

variable (loopless : ∀ v, v ∉ L v) (op : Function.Injective L)
  (cl : Function.Injective (fun v => insert v (L v)))

include loopless op cl in
omit [Fintype V] in
/-- Two rows indistinguishable by third vertices must have exactly one
arc between them. Otherwise one of the twin exclusions fails. -/
theorem asymmetric {x y : V} (ne : x ≠ y)
    (h : ∀ z, x ≠ z → y ≠ z → (z ∈ L x ↔ z ∈ L y)) :
    ¬ (x ∈ L y ↔ y ∈ L x) := by
  intro same
  apply ne
  by_cases a : x ∈ L y
  · apply cl
    ext z
    by_cases e : x = z
    · subst z; simp [a]
    by_cases f : y = z
    · subst z; simp [same.mp a]
    simp [Ne.symm e,Ne.symm f,h z e f]
  · apply op
    ext z
    by_cases e : x = z
    · subst z; simp [a,loopless]
    by_cases f : y = z
    · subst z; simp [mt same.mpr a,loopless]
    exact h z e f

include loopless op cl in
omit [Fintype V] in
theorem no_triple (A : Finset V)
    (h : ∀ x ∈ A, ∀ y ∈ A, ∀ z, x ≠ z → y ≠ z → (z ∈ L x ↔ z ∈ L y)) :
    A.card ≤ 2 := by
  by_contra! big
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp big
  have nab := asymmetric L loopless op cl ab (h a ha b hb)
  have nac := asymmetric L loopless op cl ac (h a ha c hc)
  have nbc := asymmetric L loopless op cl bc (h b hb c hc)
  have u := h b hb c hc a ab.symm ac.symm
  have v := h a ha c hc b ab bc.symm
  have w := h a ha b hb c ac bc
  tauto

include loopless op cl in
theorem remainder {D : Finset V} (o : Optimal L D) :
    (R L D).card ≤ (X L D).card + 2 * ((Q L D).erase ∅).card := by
  obtain ⟨W,w,q,h⟩ := unmarked L o loopless
  let A := fun p => W.filter fun v => tr L D v = p
  have sub : W ⊆ ((Q L D).erase ∅).biUnion A := by
    intro x hx
    exact mem_biUnion.mpr ⟨_,q x hx,mem_filter.mpr ⟨hx,rfl⟩⟩
  have small (p : Finset V) : (A p).card ≤ 2 := by
    apply no_triple L loopless op cl
    intro x hx y hy
    obtain ⟨wx,tx⟩ := mem_filter.mp hx
    obtain ⟨wy,ty⟩ := mem_filter.mp hy
    exact h x wx y wy (tx.trans ty.symm)
  have le := (card_le_card sub).trans
    (union_bound _ A 2 (fun p _ => small p))
  omega
end DirectedLD
