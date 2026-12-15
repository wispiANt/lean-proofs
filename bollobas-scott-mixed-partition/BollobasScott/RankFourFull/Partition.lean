module

public import BollobasScott.RankFourFull.FastLeaves

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
open Finset
set_option maxHeartbeats 3200000
variable {V : Type} [DecidableEq V]

variable [Fintype V] {u μ x : State V → ℝ} {a : Finset V}

variable {F M : Hypergraph V} {A U e : Finset V}

def leavesOf (F M : Hypergraph V) (A U : Finset V) :=
  (F \ M).filter fun e => (e ∩ A).card = 1 ∧ ((e ∩ A) ∩ U).card = 0

def edgeBill (M : Hypergraph V) (A U : Finset V) (x μ : State V → ℝ) (e : Finset V) :=
  (1:ℝ)/(2:ℕ)^e.card * (mean μ (priced x (e \ A) (factors M A U e)) -
    (1+mean μ (fun s => premium (x s))))

omit [Fintype V] in
lemma Layout.sizes (d : Layout F M A U) (he : e ∈ F) :
    (e ∩ A).card + (e \ A).card ≤ 4 := by
  rw [add_comm,card_sdiff_add_card_inter]
  exact d.rank _ he

omit [Fintype V] in
lemma Failure.odd_feedback (d : Failure F M A U x) (s : State V) :
    tilt (x (reverse s)) = -tilt (x s) := by rw [d.odd,tilt_neg]

omit [Fintype V] in
lemma leaf_price (d : Failure F M A U x) (he : e ∈ leavesOf F M A U) :
    priced x (e \ A) (factors M A U e) =
      fun s => hubFactor (e \ A) s * (1+tilt (x s)) := by
  obtain ⟨h,one,zero⟩ := mem_filter.mp he
  funext s
  rw [priced,factors,ite_eq_right (mem_sdiff.mp h).2,one,zero,ordinaryCost,
    Nat.sub_zero,pow_one,pow_zero,mul_one,mul_left_comm,price_slow (d.interior s)]

theorem Failure.leaf_payment (d : Failure F M A U x) (cert : ScalarChecks)
    (h : Fixed (fun s => tilt (x s)) μ) (sym : ∀ s, μ (reverse s) = μ s) :
    (∑ e ∈ leavesOf F M A U, edgeBill M A U x μ e) +
      (∑ e ∈ M, edgeBill M A U x μ e) ≤ 0 := by
  let L := leavesOf F M A U
  have leaf (e) (he : e ∈ L) : (e ∩ A).card = 1 ∧ e ∩ A ⊆ A \ U := by
    obtain ⟨_,one,zero⟩ := mem_filter.mp he
    refine ⟨one,fun i hi => mem_sdiff.mpr ⟨(mem_inter.mp hi).2,?_⟩⟩
    intro m
    have z := card_eq_zero.mp zero
    exact notMem_empty i (z ▸ (mem_inter.mpr ⟨hi,m⟩ : i ∈ (e ∩ A) ∩ U))
  have two (e) (he : e ∈ M) : (e \ A).card ≤ 2 := by
    have := d.sizes (d.sub he)
    have := d.two e he
    omega
  let cost := fun e => priced x (e \ A) (factors M A U e)
  have pt (e) (he : e ∈ M) (s : State V) :
      saving (tilt (x s)^2) (premium (x s)) ≤
        1+premium (x s) - (cost e s + cost e (reverse s))/2 +
          witnessCorrection (e \ A) (fun t => tilt (x t)) s := by
    unfold cost
    rw [priced_row d.odd (two e he)]
    have f : factors M A U e = markedCost (e ∩ A).card := by
      funext t; rw [factors,ite_eq_left he]
    rw [f]
    exact cert.witness _ _ _ _ (small_core (two e he) s).1 (d.two e he)
      (d.sizes (d.sub he)) (d.interior s)
  have pay := h.pay_leaves_and_witnesses sym d.odd_feedback d.mono leaf d.endpoints
    (fun e he => d.rank _ (d.sub he))
    (fun e he => d.rank _ (mem_sdiff.mp (mem_filter.mp he).1).1)
    two (b := fun s => premium (x s)) (cost := cost)
    (fun s => cert.low _ (d.interior s)) pt
  apply le_trans _ pay
  apply add_le_add _ le_rfl
  exact sum_le_sum fun e he => by rw [edgeBill,leaf_price d he,leafExcess]

theorem Failure.rest_payment (d : Failure F M A U x) (cert : ScalarChecks)
    (h : Fixed (fun s => tilt (x s)) μ) (sym : ∀ s, μ (reverse s) = μ s)
    (he : e ∈ (F \ M) \ leavesOf F M A U) :
    edgeBill M A U x μ e ≤ 0 := by
  obtain ⟨hm,hn⟩ := mem_sdiff.mp he
  obtain ⟨hf,m⟩ := mem_sdiff.mp hm
  have ord := d.ord e hf
  have size := d.sizes hf
  have sep := d.sep e hm
  have f : factors M A U e = ordinaryCost (e ∩ A).card ((e ∩ A) ∩ U).card := by
    funext t; rw [factors,ite_eq_right m]
  rw [edgeBill,f]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  apply sub_nonpos.mpr
  by_cases one : (e ∩ A).card = 1
  · have fast : ((e ∩ A) ∩ U).card = 1 := by
      by_contra ne
      exact hn (mem_filter.mpr ⟨hm,one,by omega⟩)
    rw [one,fast]
    exact h.pay_fast sym d.mono d.interior cert (by omega)
  exact h.pay_multi sym d.odd d.mono d.interior cert (by omega) size sep

theorem Failure.payment (d : Failure F M A U x) (cert : ScalarChecks)
    (h : Fixed (fun s => tilt (x s)) μ) (sym : ∀ s, μ (reverse s) = μ s) :
    ∑ e ∈ F, edgeBill M A U x μ e ≤ 0 := by
  have sub : leavesOf F M A U ⊆ F \ M := filter_subset _ _
  rw [← sum_sdiff d.sub,← sum_sdiff sub,add_assoc]
  exact add_nonpos (sum_nonpos fun _ he => d.rest_payment cert h sym he)
    (d.leaf_payment cert h sym)

end
end BollobasScott.RankFour.Full
