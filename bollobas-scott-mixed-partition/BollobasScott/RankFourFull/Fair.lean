module

public import BollobasScott.RankFourFull.LeafCost
public import BollobasScott.RankFourFull.Pricing
public import BollobasScott.Basic

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
open Finset
set_option maxHeartbeats 3200000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {μ u : State ι → ℝ}

/-- Fair signs integrate each hub factor to one, even if there are
no vertices. Work with sums so there is no normalization hypothesis. -/
theorem fair_hubs (a : Finset ι) :
    (∑ s, hubFactor a s) = ∑ _s : State ι, (1:ℝ) := by
  induction a using Finset.induction_on with
  | empty => simp [hubFactor]
  | @insert i a hi ih =>
    let eq : Equiv (State ι) (State ι) := ⟨flip i,flip i,flip_twice i,flip_twice i⟩
    have sum : ∑ s, hubFactor (insert i a) (flip i s) =
        ∑ s, hubFactor (insert i a) s := Equiv.sum_comp eq _
    have pair (s : State ι) :
        hubFactor (insert i a) s + hubFactor (insert i a) (flip i s) =
        2 * hubFactor a s := by
      have same : hubFactor a (flip i s) = hubFactor a s :=
        prod_congr rfl fun j hj => by rw [other (show j ≠ i from fun e => hi (e ▸ hj))]
      have expand (t) : hubFactor (insert i a) t = (1+spin i t)*hubFactor a t :=
        prod_insert hi
      rw [expand,expand,same,flip_spin]
      ring
    have id := sum_congr (s₁ := univ) rfl (fun s _ => pair s)
    rw [sum_add_distrib,sum,← mul_sum,ih] at id
    linarith

/-- At identically zero feedback the crossing costs are bounded by bare
hub factors. A strict failure in every state is then impossible. -/
theorem fair_state (F : Hypergraph ι) (A : Finset ι)
    (cost : Finset ι → State ι → ℝ)
    (bare : ∀ e ∈ F, ∀ s, cost e s ≤ hubFactor (e \ A) s) :
    ∃ s, (∑ e ∈ F, (1:ℝ)/(2:ℕ)^e.card * cost e s) ≤ target 2 F := by
  by_contra! bad
  have strict := sum_lt_sum_of_nonempty (univ_nonempty (α := State ι)) (fun s _ => bad s)
  apply strict.not_ge
  unfold target
  rw [sum_comm,sum_comm (s := univ)]
  refine sum_le_sum fun e he => ?_
  rw [← mul_sum]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum (fun s _ => bare e he s)) (by positivity)
    _ = _ := by rw [fair_hubs,mul_sum]; simp only [mul_one]

end
end BollobasScott.RankFour.Full
