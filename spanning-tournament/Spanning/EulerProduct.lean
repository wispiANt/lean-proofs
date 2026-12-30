module

public import Init

@[expose] public section
namespace Spanning.Euler
namespace ProductBound
variable {a g d : Nat}

private def term (a s : Nat) := 2^s + (2^a-1)

private theorem at_zero (a : Nat) : term a 0 = 2^a := by
  have := Nat.pow_pos (n := a) (show 0 < 2 by decide)
  unfold term
  rw [Nat.pow_zero]
  omega

/-- For two group sizes with fixed sum, pushing one towards zero and
the other towards the cap cannot decrease their product. -/
private theorem spread {i j r b : Nat} (total : i+j=b+r) (ri : r ≤ i) (rj : r ≤ j) :
    term a i * term a j ≤ term a b * term a r := by
  have base (x y : Nat) : 2^x + 2^y ≤ 2^(x+y) + 1 := by
    have hx := Nat.pow_pos (n := x) (show 0 < 2 by decide)
    have hy := Nat.pow_pos (n := y) (show 0 < 2 by decide)
    have := Nat.mul_le_mul_right (2^y-1) (show 1 ≤ 2^x by omega)
    rw [Nat.one_mul,Nat.mul_sub,Nat.mul_one] at this
    have prod := Nat.mul_le_mul_left (2^x) (show 1 ≤ 2^y by omega)
    rw [Nat.mul_one] at prod
    rw [Nat.pow_add]
    omega
  have sum := Nat.mul_le_mul_left (2^r) (base (i-r) (j-r))
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add,
      show r+(i-r) = i by omega,show r+(j-r) = j by omega,
      show r+(i-r+(j-r)) = b by omega] at sum
  have le := Nat.mul_le_mul_right (2^a-1) sum
  rw [Nat.add_mul,Nat.add_mul] at le
  have same : 2^i * 2^j = 2^b * 2^r := by rw [← Nat.pow_add,total,Nat.pow_add]
  unfold term
  simp only [Nat.add_mul,Nat.mul_add,same]
  rw [Nat.mul_comm (2^a-1) (2^j),Nat.mul_comm (2^a-1) (2^r)]
  omega

/-- Process a list with one partially filled group in hand. Each step
finishes either an empty group or a group of size a. -/
private theorem pack (S : List Nat) (size : ∀ i ∈ S, i ≤ a) (c : Nat) (lt : c < a) :
    ∃ q r : Nat, S.sum+c = a*q+r ∧ r < a ∧
      (S.map (term a)).prod * term a c ≤ (2^a)^S.length * 2^q * term a r := by
  induction S generalizing c with
  | nil => exact ⟨0,c,by simp,lt,by simp⟩
  | cons i S ih =>
    have ia := size i (List.mem_cons_self ..)
    have recs := ih (fun _ h => size _ (List.mem_cons_of_mem _ h))
    simp only [List.sum_cons,List.map_cons,List.prod_cons,List.length_cons]
    rw [Nat.mul_comm (term a i),Nat.mul_assoc]
    by_cases small : i+c < a
    · obtain ⟨q,r,eq,hr,bound⟩ := recs (i+c) small
      refine ⟨q,r,by omega,hr,?_⟩
      have le := spread (a := a) (i := i) (j := c) (r := 0) (b := i+c)
        (by omega) (by omega) (by omega)
      rw [at_zero] at le
      apply Nat.le_trans (Nat.mul_le_mul_left _ le)
      rw [← Nat.mul_assoc,Nat.pow_succ]
      apply Nat.le_trans (Nat.mul_le_mul_right _ bound)
      exact Nat.le_of_eq (by ac_rfl)
    obtain ⟨q,r,eq,hr,bound⟩ := recs (i+c-a) (by omega)
    refine ⟨q+1,r,by rw [Nat.mul_succ]; omega,hr,?_⟩
    have le := spread (a := a) (i := i) (j := c) (r := i+c-a) (b := a)
      (by omega) (by omega) (by omega)
    have full : term a a ≤ 2^a*2 := by unfold term; omega
    apply Nat.le_trans (Nat.mul_le_mul_left _ le)
    rw [Nat.mul_comm (term a a),← Nat.mul_assoc,Nat.pow_succ,Nat.pow_succ]
    apply Nat.le_trans (Nat.mul_le_mul bound full)
    exact Nat.le_of_eq (by ac_rfl)

private def extra (d : Nat) := if d = 0 then 0 else 1

private theorem compare {q r : Nat} (lt : d < a) (total : a*g+d ≤ a*q+r) :
    q + extra r + a*g + d ≤ a*q + r + g + extra d := by
  have er : extra r ≤ r := by unfold extra; split <;> omega
  have ed : d ≤ extra d + (a-1) := by unfold extra; split <;> omega
  by_cases le : q ≤ g
  · by_cases eq : q = g
    · subst q
      unfold extra
      split <;> split <;> omega
    have : extra r ≤ 1 := by unfold extra; split <;> omega
    omega
  have := Nat.mul_le_mul_right (q-g-1) (show 1 ≤ a by omega)
  rw [Nat.one_mul,Nat.mul_sub,Nat.mul_sub,Nat.mul_one] at this
  have := Nat.mul_le_mul_left a (show g+1 ≤ q by omega)
  rw [Nat.mul_succ] at this
  omega

end ProductBound

open ProductBound

/-- For a fixed lower bound on the total size, the product of weighted
hit factors is bounded by filling g groups and one possible remainder. -/
theorem hits_arithmetic {a g d : Nat} (S : List Nat)
    (size : ∀ i ∈ S, i ≤ a) (total : a*g+d ≤ S.sum) (lt : d < a) :
    (S.map (fun s => 2^s + (2^a-1))).prod * (2^a)^g * 2^d ≤
      2^S.sum * (2^a)^S.length * 2^g * (if d = 0 then 1 else 2) := by
  obtain ⟨q,r,len,hr,bound⟩ := pack S size 0 (by omega)
  rw [Nat.add_zero] at len
  rw [at_zero] at bound
  have last : term a r ≤ 2^a * 2^extra r := by
    by_cases eq : r = 0
    · simp [eq,at_zero,extra]
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.le_of_lt hr)
    rw [show extra r = 1 by simp [extra,eq],Nat.pow_one]
    unfold term
    omega
  have upper : (S.map (term a)).prod ≤ (2^a)^S.length * 2^(q+extra r) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (show 0 < 2 by decide) (n := a))
    apply Nat.le_trans bound
    apply Nat.le_trans (Nat.mul_le_mul_left _ last)
    rw [Nat.pow_add]
    exact Nat.le_of_eq (by ac_rfl)
  have exponent := ProductBound.compare (g := g) lt (q := q) (r := r) (by omega)
  have comp : 2^(q+extra r) * (2^a)^g * 2^d ≤
      2^S.sum * 2^g * (if d = 0 then 1 else 2) := by
    rw [show (if d = 0 then 1 else 2) = 2^extra d by unfold extra; split <;> decide,
      ← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ upper))
  rw [Nat.mul_assoc ((2^a)^S.length) _ ((2^a)^g),Nat.mul_assoc ((2^a)^S.length)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ comp)
  exact Nat.le_of_eq (by ac_rfl)

end Spanning.Euler
