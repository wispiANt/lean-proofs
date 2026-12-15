module

public import MatchingDiameter.Batch

@[expose] public section
open Equiv Equiv.Perm
namespace MatchingDiameter
variable {α V : Type} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
    {A B : Matching V} {s : Perm α}

theorem Chart.product_type (h : Chart A B s) :
    (A.p * B.p).cycleType = s.cycleType + s.cycleType := by
  classical
  obtain ⟨e,rfl,rfl⟩ := h
  let L := fun x : α => e (.inl x)
  let R := fun x : α => e (.inr x)
  let l := Equiv.ofInjective L (e.injective.comp Sum.inl_injective)
  let r := Equiv.ofInjective R (e.injective.comp Sum.inr_injective)
  let a := s.extendDomain l
  let b := (s⁻¹).extendDomain r
  have al (x) : a (L x) = L (s x) := extendDomain_apply_image s l x
  have br (x) : b (R x) = R (s⁻¹ x) := extendDomain_apply_image _ r x
  have ar (x) : a (R x) = R x :=
    extendDomain_apply_not_subtype _ l (by rintro ⟨y,h⟩; simp [L,R] at h)
  have bl (x) : b (L x) = L x :=
    extendDomain_apply_not_subtype _ r (by rintro ⟨y,h⟩; simp [L,R] at h)
  have d : a.Disjoint b := by
    intro z
    obtain ⟨x|x,rfl⟩ := e.surjective z
    · exact .inr (bl x)
    · exact .inl (ar x)
  have he : ((cross 1).relabel e).p * ((cross s).relabel e).p = a*b := by
    ext z
    obtain ⟨x|x,rfl⟩ := e.surjective z
    · simp only [mul_apply,relabel_apply,cross_l,cross_r, inv_one,one_apply]
      exact ((congrArg a (bl x)).trans (al x)).symm
    · simp only [mul_apply,relabel_apply,cross_l,cross_r,one_apply]
      exact ((congrArg a (br x)).trans (ar _)).symm
  rw [he,d.cycleType_mul,cycleType_extendDomain,cycleType_extendDomain,cycleType_inv]

theorem Chart.doubled (h : Chart A B s) :
    (A.p * B.p).partition.parts = s.partition.parts + s.partition.parts := by
  have hc : Fintype.card V = Fintype.card α + Fintype.card α := by
    obtain ⟨e,_⟩ := h
    rw [← Fintype.card_congr e, Fintype.card_sum]
  simp only [parts_partition,← sum_cycleType,h.product_type,Multiset.sum_add,hc]
  rw [show Fintype.card α + Fintype.card α - (s.cycleType.sum + s.cycleType.sum) =
    (Fintype.card α - s.cycleType.sum) + (Fintype.card α - s.cycleType.sum) by omega,
    Multiset.replicate_add]
  ac_rfl

variable {n : ℕ}
theorem related_iff (hn : Fintype.card V = 2*n) (μ : Nat.Partition n) :
    Related μ A B ↔ (A.p * B.p).partition.parts = μ.parts + μ.parts := by
  constructor
  · rintro ⟨s,hs,h⟩
    rw [h.doubled,hs]
  intro he
  obtain ⟨t,h⟩ := chart_exists A B hn
  refine ⟨t,?_,h⟩
  rw [h.doubled] at he
  ext i
  have := congrArg (Multiset.count i) he
  simp only [Multiset.count_add] at this
  omega

abbrev Vertex (n : ℕ) := Matching (Fin n ⊕ Fin n)
def identityType (n : ℕ) := (1 : Perm (Fin n)).partition.parts

def X (μ : Nat.Partition n) : SimpleGraph (Vertex n) where
  Adj A B := A ≠ B ∧ Related μ A B
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem adj_iff {μ : Nat.Partition n} (hm : μ.parts ≠ identityType n) (a b : Vertex n) :
    (X μ).Adj a b ↔ Related μ a b := by
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rintro rfl
  obtain ⟨s,hs,e,ha,hb⟩ := h
  have he := ha.trans hb.symm
  have es : s = 1 := by
    apply Equiv.ext; intro x
    have hx := congrArg (fun M : Vertex n => M.p (e (.inl x))) he
    simpa using hx.symm
  exact hm (hs.symm.trans (by rw [es]; rfl))
end MatchingDiameter
