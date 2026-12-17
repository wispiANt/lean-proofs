module
public import TruncatedKatona.Endpoint

@[expose] public section
open Finset
namespace TruncatedKatona

theorem shifted_max (n t k : ℕ) :
    ∃ F : Family n, Admissible t k F ∧
    (∀ G : Family n, Admissible t k G → G.card ≤ F.card) ∧
    (∀ A ∈ F, ∀ a b : Fin n, a < b → b ∈ A → a ∉ A → insert a (A.erase b) ∈ F) := by
  classical
  let S := (univ : Finset (Family n)).filter (Admissible t k)
  have hm : ∀ F : Family n, F ∈ S ↔ Admissible t k F := by simp [S]
  obtain ⟨M,hM,hmax⟩ := exists_max_image S card
    ⟨∅, (hm _).mpr (by simp [Admissible])⟩
  obtain ⟨F,hF,hmin⟩ := exists_min_image (S.filter fun F => F.card = M.card)
    coordWeight ⟨M, mem_filter.mpr ⟨hM, rfl⟩⟩
  obtain ⟨hf,he⟩ := mem_filter.mp hF
  have ha := (hm F).mp hf
  refine ⟨F, ha, fun G hg => (hmax G ((hm G).mpr hg)).trans_eq he.symm, ?_⟩
  intro A hA i j hij hj hi
  have hc : Admissible t k (coordShift i j F) := by
    have ht : (F : Set (Finset (Fin n))).IsTIntersecting t :=
      fun X hx Y hy => ha.2 X hx Y hy
    refine ⟨?_, fun _ hx _ hy => ht.coordShift hij.ne hx hy⟩
    intro B hb
    rcases mem_coordShift.mp hb with h|⟨_,hi',hj',h⟩
    · exact ha.1 B h.1
    have H := ha.1 _ h
    rw [card_insert_of_notMem (mt mem_of_mem_erase hj'), card_erase_of_mem hi'] at H
    omega
  have eq : coordShift i j F = F := by
    by_contra hn
    exact (coordWeight_coordShift_lt hij hn).not_ge
      (hmin _ (mem_filter.mpr ⟨(hm _).mpr hc, (card_coordShift i j F).trans he⟩))
  have h := mem_coordShift.mp (show A ∈ coordShift i j F by rwa [eq])
  exact (h.resolve_right fun hh => hh.1 hA).2 hi hj
end TruncatedKatona
