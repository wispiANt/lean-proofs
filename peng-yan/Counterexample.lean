module

public import Papers.arxiv_2602_23801.Conjectures
public import Mathlib.Data.ZMod.Basic

public section

/-! The standard elementary abelian two-group obstruction to the
minimum-degree speculation following Peng and Yan, Conjecture 5.5. -/
namespace Obstruction
open SimpleGraph Papers.arxiv_2602_23801 Finset

variable {V : Type} [AddCommGroup V]

def label : (⊤ : SimpleGraph V).EdgeLabeling V :=
  fun e => Sym2.lift ⟨(· + ·), add_comm⟩ e.val

lemma proper : (⊤ : SimpleGraph V).IsProperEdgeColoring label := by
  rw [isProperEdgeColoring_iff_forall_adj]
  intro v a b _ _ h
  exact add_left_cancel (show v + a = v + b from h)

lemma telescopes (two : ∀ x : V, x + x = 0) {u v : V}
    (p : (⊤ : SimpleGraph V).Walk u v) :
    (p.edgeList.map (fun e => label e)).sum = u + v := by
  induction p with
  | nil => simp [two]
  | @cons x y z h p ih =>
    rw [Walk.edgeList_cons,List.map_cons,List.sum_cons,ih]
    change x + y + (y + z) = x + z
    rw [add_assoc,← add_assoc y,two,zero_add]

variable [Fintype V] [DecidableEq V]

lemma obstruction (two : ∀ x : V, x + x = 0) (total : ∑ x : V, x = 0)
    {u : V} (p : (⊤ : SimpleGraph V).Walk u u) (hp : p.IsHamiltonianCycle) :
    walkColorCount p label < (⊤ : SimpleGraph V).minDegree := by
  let L : Multiset V := ↑(p.edgeList.map (fun e => label e))
  let S := (univ : Finset V).erase 0
  have len : L.card = Fintype.card V := by simp [L,hp.length_eq]
  have sum : L.sum = 0 := (Multiset.sum_coe _).trans ((telescopes two p).trans (two _))
  have hn : (0 : V) ∉ L := by
    intro h
    obtain ⟨⟨e,he⟩,_,eq⟩ := List.mem_map.mp h
    induction e using Sym2.ind with
    | _ x y =>
      change x + y = 0 at eq
      exact (show x ≠ y from he) (add_left_cancel (eq.trans (two x).symm)).symm
  have eq : walkColorSet p label = ↑L.toFinset := by
    ext c
    simp [L]
  rw [walkColorCount_def,eq,Set.ncard_coe_finset,minDegree_top]
  have card : #S = Fintype.card V - 1 := by simp [S]
  by_contra! h
  have hs : L.toFinset = S := by
    apply eq_of_subset_of_card_le _ (by omega)
    intro x hx
    exact mem_erase.mpr ⟨by rintro rfl; exact hn (Multiset.mem_toFinset.mp hx),mem_univ _⟩
  have sub : S.val ≤ L := by rw [← hs,Multiset.toFinset_val]; exact Multiset.dedup_le _
  have one : (L - S.val).card = 1 := by
    rw [Multiset.card_sub sub,len,← Finset.card_def]
    have := Fintype.card_pos (α := V)
    omega
  obtain ⟨x,hx⟩ := Multiset.card_eq_one.mp one
  have dec := Multiset.sub_add_cancel sub
  rw [hx] at dec
  have hS : S.val.sum = 0 := by
    rw [sum_val,sum_erase_eq_sub (mem_univ _)]
    simpa using total
  rw [← dec,Multiset.sum_add,Multiset.sum_singleton,hS,add_zero] at sum
  apply hn
  rw [← dec,sum]
  simp

abbrev Space (r : ℕ) := (ZMod 2 × ZMod 2) × (Fin r → ZMod 2)

lemma twice (r : ℕ) (x : Space r) : x + x = 0 := by
  have h : ∀ a : ZMod 2, a + a = 0 := by decide
  ext <;> simp [h]

lemma totalZero (r : ℕ) : ∑ x : Space r, x = 0 := by
  rw [Fintype.sum_prod_type_right]
  apply sum_eq_zero
  intro f _
  rw [Fintype.sum_prod_type]
  change (∑ x : Fin 2, ∑ y : Fin 2, ((x,y),f) : Space r) = 0
  rw [Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two]
  have h : ∀ a : ZMod 2, a + a = 0 := by decide
  ext <;> simp [h]; decide

theorem counterexampleCore (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V),
      N ≤ Fintype.card V ∧ 3 ≤ Fintype.card V ∧
      (∀ v, Fintype.card V ≤ 2 * (⊤ : SimpleGraph V).degree v) ∧
      ∃ χ : (⊤ : SimpleGraph V).EdgeLabeling V, (⊤ : SimpleGraph V).IsProperEdgeColoring χ ∧
        ∀ u (p : (⊤ : SimpleGraph V).Walk u u), p.IsHamiltonianCycle →
          walkColorCount p χ < (⊤ : SimpleGraph V).minDegree := by
  have h : Fintype.card (Space N) = 4 * 2^N := by
    simp [Space,ZMod.card]
  have := Nat.lt_two_pow_self (n := N)
  refine ⟨Space N,inferInstance,inferInstance,by omega,by omega,?_,label,proper,
    fun _ p hp => obstruction (twice N) (totalZero N) p hp⟩
  intro v
  have hh := (⊤ : SimpleGraph (Space N)).minDegree_le_degree v
  rw [minDegree_top] at hh
  omega

end Obstruction
