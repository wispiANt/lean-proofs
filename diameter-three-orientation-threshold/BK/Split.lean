module

public import BK.Density

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace BK
variable {n : ℕ} {G : Graph n} {a p : V n} {H X I O : Finset (V n)}

def Dominates (G : Graph n) (H I : Finset (V n)) :=
  ∀ z ∈ H, z ∉ I → ∃ i ∈ I, G.adj z i

lemma sees (sub : I ⊆ H) (out : a ∉ I) (lt : (miss G H a).card < I.card) :
    ∃ i ∈ I, G.adj a i := by
  obtain ⟨i,hi,hm⟩ := pick lt
  by_contra no
  exact hm (mem_miss.mpr ⟨sub hi,by grind,fun h => no ⟨i,hi,h⟩⟩)

lemma partSum (G : Graph n) (sub : X ⊆ H) :
    (∑ z ∈ X, (miss G H z).card) ≤ cost G H :=
  sum_le_sum_of_subset sub

lemma leaves (sub : X ⊆ H)
    (pos : ∀ z ∈ X, 1 ≤ (miss G H z).card) :
    2*X.card ≤ cost G H + (X.filter fun z => (miss G H z).card = 1).card := by
  have h : (∑ _z ∈ X, 2 : ℕ) ≤ ∑ z ∈ X,
      ((miss G H z).card + if (miss G H z).card = 1 then 1 else 0) := by
    apply sum_le_sum
    intro z hz
    have := pos z hz
    split <;> omega
  rw [sum_add_distrib,sum_boole,Nat.cast_id,sum_const,nsmul_eq_mul,Nat.cast_id] at h
  have := partSum G sub
  omega

/-- Find two dominating classes in X. Use a universal singleton if available,
otherwise two vertices of missing degree one with different missing partners. -/
lemma splitExists (sub : X ⊆ H) (budget : cost G H + 4 ≤ 2*X.card) :
    ∃ I ⊆ X, I.Nonempty ∧ (X \ I).Nonempty ∧
      Dominates G H I ∧ Dominates G H (X \ I) := by
  by_cases zero : ∃ a ∈ X, (miss G H a).card = 0
  · obtain ⟨a,ha,h⟩ := zero
    have e : X \ {a} = X.erase a := by ext; simp; grind
    have k : (X \ {a}).card + 1 = X.card := by rw [e,card_erase_add_one ha]
    refine ⟨{a},singleton_subset_iff.mpr ha,singleton_nonempty _,card_pos.mp (by omega),?_,?_⟩
    · intro z hz nz
      have m := sees (G := G) (H := H) (I := {z}) (singleton_subset_iff.mpr hz)
        (a := a) (by simp at nz; simp [Ne.symm nz]) (by simp [h])
      simp [show G.adj z a from G.sym (by simpa using m)]
    · intro z hz nz
      apply sees (sdiff_subset.trans sub) nz
      have := one G hz
      omega
  push Not at zero
  have pos : ∀ z ∈ X, 1 ≤ (miss G H z).card := fun z hz => Nat.pos_of_ne_zero (zero z hz)
  let L := X.filter fun z => (miss G H z).card = 1
  have many : 4 ≤ L.card := by have := leaves sub pos; unfold L; omega
  have four : 4 ≤ X.card := many.trans (card_le_card (filter_subset _ _))
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨ha,da⟩ := mem_filter.mp ha
  obtain ⟨p,hp⟩ := card_eq_one.mp da
  have mp : p ∈ miss G H a := by simp [hp]
  obtain ⟨ph,pa,ap⟩ := mem_miss.mp mp
  let U := X.erase p
  have us : U ⊆ H := (erase_subset p X).trans sub
  have lim : (∑ z ∈ U, (miss G H z).card) + (miss G H p).card ≤ cost G H := by
    have h := partSum G (insert_subset ph us)
    rw [sum_insert (by simp [U]), add_comm] at h
    exact h
  let M := U.filter fun z => (miss G H z).card = 1
  have ml : (miss G H p).card < M.card := by
    have k : (∑ _z ∈ U, 2 : ℕ) ≤ ∑ z ∈ U,
        ((miss G H z).card + if (miss G H z).card = 1 then 1 else 0) := by
      apply sum_le_sum
      intro z hz
      have := pos z (erase_subset p X hz)
      split <;> omega
    rw [sum_add_distrib,sum_boole,Nat.cast_id,sum_const,nsmul_eq_mul,Nat.cast_id] at k
    have e : X.card ≤ U.card+1 := by unfold U; rw [card_erase_eq_ite]; split <;> omega
    unfold M
    omega
  obtain ⟨c,hc,cm⟩ := pick ml
  obtain ⟨hc,dc⟩ := mem_filter.mp hc
  obtain ⟨cp,cx⟩ := mem_erase.mp hc
  have pc : G.adj p c := by
    by_contra no
    exact cm (mem_miss.mpr ⟨sub cx,cp,no⟩)
  have ac : a ≠ c := by grind [Graph.sym]
  let I : Finset (V n) := {a,c}
  have si : I ⊆ X := by simp [I,insert_subset_iff,ha,cx]
  have eq : (X \ I).card + 2 = X.card := by
    rw [card_sdiff_of_subset si]
    simp [I,ac]
    omega
  refine ⟨I,si,⟨a,by simp [I]⟩,card_pos.mp (by omega),?_,?_⟩
  · intro z hz nz
    by_cases g : G.adj a z
    · exact ⟨a,by simp [I],G.sym g⟩
    have mz : z ∈ miss G H a := mem_miss.mpr ⟨hz,by simp [I] at nz; exact nz.1,g⟩
    rw [hp,mem_singleton] at mz
    subst z
    exact ⟨c,by simp [I],pc⟩
  · intro z hz nz
    by_cases zi : z ∈ I
    · apply sees (sdiff_subset.trans sub) nz
      simp [I] at zi
      rcases zi with rfl|rfl <;> omega
    have za : z ≠ a := by simp [I] at zi; exact zi.1
    have s : X \ I ⊆ H.erase a := by
      intro j hj
      simp [I] at hj
      exact mem_erase.mpr ⟨hj.2.1,sub hj.1⟩
    apply sees s nz
    have := del G (sub ha)
    have := one G (mem_erase.mpr ⟨za,hz⟩ : z ∈ H.erase a)
    omega

lemma splitAt (sub : X ⊆ H) (budget : cost G H + 4 ≤ 2*X.card) (b : V n) :
    ∃ I O : Finset (V n), (∀ z, z ∈ X ↔ z ∈ I ∨ z ∈ O) ∧
      (∀ z, z ∈ I → z ∉ O) ∧ b ∉ I ∧ I.Nonempty ∧ O.Nonempty ∧
      Dominates G H I ∧ Dominates G H O := by
  obtain ⟨I,si,hi,ho,di,doo⟩ := splitExists sub budget
  by_cases h : b ∈ I
  · refine ⟨X \ I,I,?_,?_,by simp [h],ho,hi,doo,di⟩ <;> simp; grind
  refine ⟨I,X \ I,?_,?_,h,hi,ho,di,doo⟩ <;> simp <;> grind
