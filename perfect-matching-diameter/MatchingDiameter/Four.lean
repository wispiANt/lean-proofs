module

public import MatchingDiameter.Blocks

@[expose] public section
open Equiv Equiv.Perm
namespace MatchingDiameter
variable {n : ℕ} {μ : Nat.Partition n}

lemma free_support {α : Type} [Fintype α] [DecidableEq α] {p : Perm α}
    (h : ∀ x, p x ≠ x) : p.support.card = Fintype.card α := by
  rw [Finset.eq_univ_iff_forall.mpr (fun x => mem_support.mpr (h x)),Finset.card_univ]

lemma four_rel {μ : Nat.Partition 4} (ht : μ.parts = Multiset.replicate 2 2)
    (A B : Vertex 4) (h : ∀ x, A.p (B.p (A.p (B.p x))) = x ∧ A.p (B.p x) ≠ x) :
    Related μ A B := by
  rw [related_iff (by simp),ht,← Multiset.replicate_add]
  have he : (A.p*B.p)^2 = 1 := (sq _).trans (Equiv.ext fun x => (h x).1)
  have hf := free_support (p := A.p*B.p) (fun x => (h x).2)
  have hc := involution_count he
  simp at hf
  rw [parts_partition,hf,cycleType_of_pow_prime_eq_one he,
    show (A.p*B.p).cycleType.card = 4 by omega]
  simp

private abbrev F := Fin 4
private def q₁ : Perm F := swap 0 1 * swap 2 3
private def q₂ : Perm F := swap 0 2 * swap 1 3
private def q₃ : Perm F := swap 0 3 * swap 1 2
private def U : Vertex 4 where
  p := Perm.sumCongr q₁ q₁
  twice := by unfold Function.Involutive; decide
  free := by decide
private def W : Vertex 4 where
  p := Perm.sumCongr q₂ q₃
  twice := by unfold Function.Involutive; decide
  free := by decide
private def triple : Perm F := swap 0 1 * swap 0 2

lemma four_triple {μ : Nat.Partition 4} (hm : μ.parts ≠ identityType 4)
    (ht : μ.parts = Multiset.replicate 2 2) (s : Perm (Fin 4)) (hs : s.cycleType = {3}) :
    Cost μ s 3 := by
  have hc : triple.cycleType = {3} :=
    (isThreeCycle_swap_mul_swap_same (a := (0:F)) (b := 1) (c := 2)
      (by decide) (by decide) (by decide)).cycleType
  apply Cost.conj (s := triple) _ (hc.trans hs.symm)
  have h1 := four_rel ht (cross 1) U (by decide)
  have h2 := four_rel ht U W (by decide)
  have h3 := four_rel ht W (cross triple) (by decide)
  rintro _ _ ⟨e,rfl,rfl⟩
  have edge {A B : Vertex 4} (h : Related μ A B) :
      (X μ).edist (A.relabel e) (B.relabel e) = 1 :=
    SimpleGraph.edist_eq_one_iff_adj.mpr ((adj_iff hm _ _).mpr (h.map e))
  apply (SimpleGraph.edist_triangle (v := U.relabel e)).trans
  apply (add_le_add le_rfl (SimpleGraph.edist_triangle (v := W.relabel e))).trans
  rw [edge h1,edge h2,edge h3]
  decide
end MatchingDiameter
