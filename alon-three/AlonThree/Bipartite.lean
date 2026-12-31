module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

@[expose] public section

/-!
# The half-density obstruction

Hajnal's inequality gives a transversal of size at most two whenever the
independence number is at least half the order. In particular, linear hitting
number eventually rules out a proper coloring with two colors.
-/

namespace AlonThree

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Hajnal's inequality for a nonempty family of maximum independent sets.
The witnesses are the union and intersection. Only one inclusion for each
witness is needed for the transversal bound. -/
theorem hajnal_bound (F : Finset (Finset V)) (hne : F.Nonempty)
    (hmax : ∀ J ∈ F, G.IsIndepSet (J : Set V) ∧ J.card = G.indepNum) :
    ∃ U I : Finset V, (∀ v ∈ U, ∃ J ∈ F, v ∈ J) ∧
      (∀ v ∈ I, ∀ J ∈ F, v ∈ J) ∧ 2 * G.indepNum ≤ U.card + I.card := by
  induction F using Finset.induction_on with
  | empty => simp at hne
  | @insert J F _ ih =>
    obtain ⟨hJ, hcard⟩ := hmax J (mem_insert_self _ _)
    by_cases hF : F.Nonempty
    · have hprev : ∀ K ∈ F, G.IsIndepSet (K : Set V) ∧ K.card = G.indepNum :=
        fun K hK => hmax K (mem_insert_of_mem hK)
      obtain ⟨U, I, hU, hI, hbound⟩ := ih hF hprev
      refine ⟨U ∪ J, I ∩ J, ?_, ?_, ?_⟩
      · intro v hv
        rcases mem_union.mp hv with hu | hj
        · obtain ⟨K, hK, hvK⟩ := hU v hu
          exact ⟨K, mem_insert_of_mem hK, hvK⟩
        · exact ⟨J, mem_insert_self _ _, hj⟩
      · intro v hv K hK
        rcases mem_insert.mp hK with rfl | hk
        · exact (mem_inter.mp hv).2
        · exact hI v (mem_inter.mp hv).1 K hk
      · -- Every point of I is compatible with every point of U.
        have hcross : ∀ x ∈ I, ∀ y ∈ U, x ≠ y → ¬G.Adj x y := by
          intro x hx y hy hxy
          obtain ⟨K, hK, hyK⟩ := hU y hy
          exact (hprev K hK).1 (hI x hx K hK) hyK hxy
        have hind : G.IsIndepSet (↑(I ∪ (U ∩ J)) : Set V) := by
          intro x hx y hy hxy
          rcases mem_union.mp hx with hxi | hxj <;> rcases mem_union.mp hy with hyi | hyj
          · obtain ⟨K, hK⟩ := hF
            exact (hprev K hK).1 (hI x hxi K hK) (hI y hyi K hK) hxy
          · exact hcross x hxi y (mem_inter.mp hyj).1 hxy
          · exact fun h => hcross y hyi x (mem_inter.mp hxj).1 (Ne.symm hxy) h.symm
          · exact hJ (mem_inter.mp hxj).2 (mem_inter.mp hyj).2 hxy
        have hsmall := hind.card_le_indepNum
        have hsub : I ∩ (U ∩ J) ⊆ I ∩ J :=
          fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1, (mem_inter.mp (mem_inter.mp h).2).2⟩
        have := card_le_card hsub
        have h₁ := card_union_add_card_inter I (U ∩ J)
        have h₂ := card_union_add_card_inter U J
        omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF]
      refine ⟨J, J, fun v hv => ⟨J, mem_insert_self _ _, hv⟩, ?_, by omega⟩
      intro v hv K hK
      simpa [show K = J by simpa using hK] using hv

variable [Nonempty V]

/-- At independence density at least one half, two points suffice. -/
theorem half_hits (h : Fintype.card V ≤ 2 * G.indepNum) :
    ∃ P : Finset V, P.card ≤ 2 ∧ ∀ I : Finset V, G.IsIndepSet (I : Set V) →
      I.card = G.indepNum → (P ∩ I).Nonempty := by
  classical
  obtain ⟨x⟩ := ‹Nonempty V›
  let F := univ.filter fun J : Finset V =>
    G.IsIndepSet (J : Set V) ∧ J.card = G.indepNum ∧ x ∉ J
  have hF : ∀ J, J ∈ F ↔ G.IsIndepSet (J : Set V) ∧ J.card = G.indepNum ∧ x ∉ J :=
    fun J => by simp [F]
  by_cases hne : F.Nonempty
  · obtain ⟨U, I, hU, hI, hb⟩ := hajnal_bound G F hne fun J hj =>
      ⟨((hF J).mp hj).1, ((hF J).mp hj).2.1⟩
    have hx : x ∉ U := by
      intro hx
      obtain ⟨J, hj, hxj⟩ := hU x hx
      exact ((hF J).mp hj).2.2 hxj
    have hlt : U.card < Fintype.card V := by
      have hle := card_le_univ (insert x U)
      rw [card_insert_of_notMem hx] at hle
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
    refine ⟨{x, y}, ?_, ?_⟩
    · have := card_insert_le x ({y} : Finset V)
      simpa using this
    · intro J hj hc
      by_cases hxj : x ∈ J
      · exact ⟨x, mem_inter.mpr ⟨by simp, hxj⟩⟩
      · exact ⟨y, mem_inter.mpr ⟨by simp, hI y hy J ((hF J).mpr ⟨hj, hc, hxj⟩)⟩⟩
  · refine ⟨{x}, by simp, ?_⟩
    intro J hj hc
    have hx : x ∈ J := by
      by_contra hx
      exact hne ⟨J, (hF J).mpr ⟨hj, hc, hx⟩⟩
    exact ⟨x, mem_inter.mpr ⟨by simp, hx⟩⟩

/-- Every nonempty two-colorable graph has a two-point transversal. -/
theorem bipartite_hits (h : G.Colorable 2) :
    ∃ P : Finset V, P.card ≤ 2 ∧ ∀ I : Finset V, G.IsIndepSet (I : Set V) →
      I.card = G.indepNum → (P ∩ I).Nonempty := by
  obtain ⟨C⟩ := h
  apply half_hits G
  have h₀ : G.IsIndepSet (↑(univ.filter fun v => C v = 0) : Set V) := by
    intro x hx y hy _ hxy
    exact C.valid hxy (((mem_filter.mp hx).2).trans ((mem_filter.mp hy).2).symm)
  have h₁ : G.IsIndepSet (↑(univ.filter fun v => ¬C v = 0) : Set V) := by
    intro x hx y hy _ hxy
    have := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    apply C.valid hxy
    omega
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => C v = 0)
  rw [card_univ] at hsum
  have ha := h₀.card_le_indepNum
  have hb := h₁.card_le_indepNum
  omega

end AlonThree
