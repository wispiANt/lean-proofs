module

public import BollobasScott.RankFourFull.GraphCost

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
open Finset Reserve Hub
attribute [local instance] Block.fin
set_option maxHeartbeats 3200000
variable {V : Type} [DecidableEq V]

variable {P : Law V} {U L A : Finset V} {t : ℝ}

theorem ordinary_mass (neg : Neg P) (i : Bool)
    (marg : ∀ v, mass P i {v} = if v ∈ U then (1-fast t)/2 else (1-slow t)/2)
    (L : Finset V) :
    mass P i L ≤ 1/(2:ℝ)^L.card * ordinaryCost L.card (L ∩ U).card t := by
  refine (neg.bound i L).trans ?_
  simp_rw [marg]
  rw [prod_ite (p:=fun v => v ∈ U) (fun _ => (1-fast t)/2) (fun _ => (1-slow t)/2),
    filter_mem_eq_inter,show L.filter (fun v => v ∉ U) = L \ U by ext; simp,
    prod_const,prod_const]
  have h := card_sdiff_add_card_inter L U
  rw [ordinaryCost,show L.card - (L ∩ U).card = (L \ U).card by omega,← h,
    pow_add,div_pow,div_pow]
  exact le_of_eq (by ring)

theorem marked_mass (neg : Neg P) (i : Bool) (ht : |t| ≤ 1)
    (marg : ∀ v, mass P i {v} = if v ∈ U then (1-fast t)/2 else (1-slow t)/2)
    (pair : ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ mass P i {x,y} = max (-slow t) 0) :
    mass P i L ≤ 1/(2:ℝ)^L.card * markedCost L.card t := by
  obtain ⟨x,hx,y,hy,xy,eq⟩ := pair
  have sub : ({x,y} : Finset V) ⊆ L := insert_subset hx (singleton_subset_iff.mpr hy)
  let T := L \ {x,y}
  have size : T.card + 2 = L.card := by simpa [xy,T] using card_sdiff_add_card_eq_card sub
  have bound := neg i {x,y} T disjoint_sdiff_self_right
  rw [show {x,y} ∪ T = L from union_sdiff_of_subset sub,eq] at bound
  refine bound.trans ?_
  rcases le_total 0 t with a|a
  · have h := (shift_bounds ⟨a,(abs_le.mp ht).2⟩).1
    simp [markedCost,max_eq_right (neg_nonpos.mpr h)]
  have b := (shift_bounds (t := -t) ⟨by linarith,by linarith [(abs_le.mp ht).1]⟩).2.1
  rw [fast_neg,slow_neg] at b
  have ub : mass P i T ≤ ((1-fast t)/2)^T.card := by
    refine (neg.bound i T).trans ?_
    rw [← prod_const]
    refine prod_le_prod₀ (fun _ _ => mass_nn _ _ _) fun v _ => ?_
    rw [marg]; split <;> linarith
  refine (mul_le_mul_of_nonneg_left ub (le_max_right _ _)).trans ?_
  rw [markedCost,← size,Nat.add_sub_cancel,pow_add,div_pow]
  exact le_of_eq (by ring)

def code (i : Bool) : Fin 2 := if i then 0 else 1

lemma code_inj : Function.Injective code := by
  intro i j; cases i <;> cases j <;> decide

omit [DecidableEq V] in
lemma solid_hub (s : State V) (i : Bool) (e : Finset V) :
    solid (code i) e s =
      1/(2:ℝ)^e.card * hubFactor e (if i then s else reverse s) := by
  have id (v) : 1 + spin v (if i then s else reverse s) =
      if s v = code i then (2:ℝ) else 0 := by
    have h : s v = 0 ∨ s v = 1 := by omega
    rcases h with h|h <;> cases i <;> norm_num [spin,reverse,code,h]
  unfold solid hubFactor
  split
  next h =>
    simp only [id]
    rw [prod_congr rfl (g := fun _ => (2:ℝ)) (fun v hv => ite_eq_left (h v hv)),
      prod_const,div_mul_cancel₀ _ (by positivity)]
  next h =>
    push Not at h
    obtain ⟨v,hv,ne⟩ := h
    rw [prod_eq_zero hv (by rw [id,ite_eq_right ne]),mul_zero]

lemma avg_load [Fintype V] (R : List (Block V 2)) (s : State V) (F : Hypergraph V)
    (i : Fin 2) :
    avg R s (load F i) = ∑ e ∈ F, avg R s (solid i e) := by
  induction R generalizing s with
  | nil =>
    simp only [avg,load,internal,← sum_boole]
    exact sum_congr rfl fun e _ => by simp [solid,subset_iff]
  | cons B R ih =>
    simp only [avg,ih,mul_sum]
    rw [sum_comm]

end
end BollobasScott.RankFour.Full
