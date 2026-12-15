module

public import BollobasScott.RankFourFull.Shifts

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
open Finset Reserve Hub
attribute [local instance] Block.fin
set_option maxHeartbeats 3200000
variable {V : Type} [DecidableEq V]

def ordinaryCost (j k : ℕ) (t : ℝ) := (1-slow t)^(j-k)*(1-fast t)^k
def markedCost (j : ℕ) (t : ℝ) := 4 * max (-slow t) 0 * (1-fast t)^(j-2)

def factors (M : Hypergraph V) (A U e : Finset V) (t : ℝ) :=
  if e ∈ M then markedCost (e ∩ A).card t
  else ordinaryCost (e ∩ A).card ((e ∩ A) ∩ U).card t

def red (F M : Hypergraph V) (A U : Finset V) (s : State V) (t : ℝ) :=
  ∑ e ∈ F, (1:ℝ)/(2:ℕ)^e.card * (hubFactor (e \ A) s * factors M A U e t)

variable {F M : Hypergraph V} {A U e : Finset V}

omit [DecidableEq V] in
lemma hub_nonneg (e : Finset V) (s : State V) : 0 ≤ hubFactor e s := by
  refine prod_nonneg fun i _ => ?_
  unfold spin
  split <;> norm_num

lemma factors_nonneg (M : Hypergraph V) (A U e : Finset V) {t : ℝ} (ht : |t| ≤ 1) :
    0 ≤ factors M A U e t := by
  obtain ⟨a,b⟩ := shift_abs ht
  have : 0 ≤ 1-slow t := sub_nonneg.mpr (abs_le.mp a).2
  have : 0 ≤ 1-fast t := sub_nonneg.mpr (abs_le.mp b).2
  unfold factors markedCost ordinaryCost
  split <;> positivity

theorem red_ct (F M : Hypergraph V) (A U : Finset V) (s : State V) :
    ContinuousOn (red F M A U s) (Set.Icc (-1:ℝ) 1) := by
  unfold red
  apply continuousOn_finsetSum
  intro e _
  apply continuousOn_const.mul
  apply continuousOn_const.mul
  change ContinuousOn (fun t => factors M A U e t) _
  have cf : ContinuousOn (fun x => 1-fast x) (Set.Icc (-1:ℝ) 1) :=
    continuousOn_const.sub fast_ct
  by_cases h : e ∈ M
  · simp only [factors,ite_eq_left h,markedCost]
    exact (continuous_const.mul (slow_ct.neg.max continuous_const)).continuousOn.mul
      (cf.pow _)
  simp only [factors,ite_eq_right h,ordinaryCost]
  exact ((continuous_const.sub slow_ct).pow _).continuousOn.mul (cf.pow _)

theorem red_endpoint (M : Hypergraph V) (U : Finset V)
    (ord : ∀ e ∈ F, 1 ≤ (e ∩ A).card) (s : State V) : red F M A U s 1 ≤ target 2 F := by
  refine sum_le_sum fun e he => ?_
  have z : factors M A U e 1 = 0 := by
    unfold factors
    split
    · norm_num [markedCost]
    have pos := ord e he
    by_cases h : ((e ∩ A) ∩ U).card = 0
    · rw [ordinaryCost,h,Nat.sub_zero,slow_one,sub_self,zero_pow (by omega : (e ∩ A).card ≠ 0),zero_mul]
    · rw [ordinaryCost,fast_endpoint,sub_self,zero_pow h,mul_zero]
  rw [z,mul_zero,mul_zero]
  positivity

theorem red_inc (F M : Hypergraph V) (A U : Finset V) (i : V) (s : State V)
    (hi : s i = 0) (t : ℝ) (ht : |t| ≤ 1) :
    red F M A U (flip i s) t ≤ red F M A U s t := by
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ?_ (factors_nonneg _ _ _ _ ht)) (by positivity)
  apply prod_le_prod₀
  · intro v _
    unfold spin; split <;> norm_num
  intro v _
  by_cases hv : v = i
  · subst v
    rw [flip_spin]
    norm_num [spin,hi]
  rw [other hv]

theorem red_fair [Fintype V] (F M : Hypergraph V) (A U : Finset V) :
    ∃ s, red F M A U s 0 ≤ target 2 F := by
  apply fair_state F A (fun e s => hubFactor (e \ A) s * factors M A U e 0)
  intro e _ s
  by_cases m : e ∈ M
  · simpa [factors,m,markedCost] using hub_nonneg (e \ A) s
  simp [factors,m,ordinaryCost]

end
end BollobasScott.RankFour.Full
