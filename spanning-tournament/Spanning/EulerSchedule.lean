module

public import Spanning.EulerBase

@[expose] public section
namespace Spanning.Euler

private def costAt (m a : Nat) : Nat :=
  if a ≤ 9 then allocation a * 2^m else 10 * 2^(m+10-a)

/-- The unused part of the geometric tail after the term indexed by j. -/
private theorem cost_sum (m j : Nat) (lo : 9 ≤ j) (hi : j ≤ m) :
    ((List.range (j+1)).map (costAt m)).sum + 20 * 2^(m+9-j) = 843 * 2^m := by
  induction lo with
  | refl =>
    rw [show m+9-9=m by omega]
    simp [List.range_succ,costAt,allocation]
    omega
  | @step j le ih =>
    change 9 ≤ j at le
    rw [Nat.succ_eq_add_one j]
    specialize ih (by omega)
    rw [List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    have eq : costAt m (j+1) = 10 * 2^(m+9-j) := by
      rw [costAt,ite_eq_right (by omega),show m+10-(j+1) = m+9-j by omega]
    rw [eq]
    have pow : (2 : Nat)^(m+9-j) = 2^(m+9-(j+1))*2 := by
      rw [← Nat.pow_succ,show (m+9-(j+1)).succ = m+9-j by omega]
    omega

private theorem carry {D C k a l b r : Nat} (p : D * top k a ≤ C * bottom k a)
    (step : r * top l b * bottom k a ≤ top k a * bottom l b) :
    D * r * top l b ≤ C * bottom l b := by
  have pos : 0 < bottom k a :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (central_pos _))
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = D * (r * top l b * bottom k a) := by simp only [Nat.mul_assoc]
    _ ≤ D * (top k a * bottom l b) := Nat.mul_le_mul_left _ step
    _ = D * top k a * bottom l b := by rw [Nat.mul_assoc]
    _ ≤ C * bottom k a * bottom l b := Nat.mul_le_mul_right _ p
    _ = _ := by rw [Nat.mul_right_comm]

private theorem extend (step : ∀ k a, 18 ≤ k → 3 ≤ a → a ≤ (k+1)/2 →
    top (k+1) a * bottom k a ≤ top k a * bottom (k+1) a)
    {k l a D C : Nat} (hk : 18 ≤ k) (ha : 3 ≤ a) (lim : a ≤ (k+1)/2)
    (base : D * top k a ≤ C * bottom k a) (le : k ≤ l) :
    D * top l a ≤ C * bottom l a := by
  induction le with
  | refl => exact base
  | @step j hj ih =>
    change k ≤ j at hj
    simpa using carry (r := 1) (l := j+1) (b := a) ih
      (by simpa using step j a (by omega) ha (by omega))

private theorem tail_bound (diagonal : ∀ a, 10 ≤ a →
    2 * top (2*(a+1)-1) (a+1) * bottom (2*a-1) a ≤
    top (2*a-1) a * bottom (2*(a+1)-1) (a+1))
    {a : Nat} (lo : 10 ≤ a) :
    1000 * 2^(a-10) * top (2*a-1) a ≤ 10 * bottom (2*a-1) a := by
  induction lo with
  | refl => simpa using budget_ten
  | @step a ha ih =>
    change 10 ≤ a at ha
    rw [show a+1-10 = (a-10)+1 by omega,Nat.pow_succ,← Nat.mul_assoc]
    exact carry ih (diagonal a ha)

theorem budget_schedule (step : ∀ k a, 18 ≤ k → 3 ≤ a → a ≤ (k+1)/2 →
    top (k+1) a * bottom k a ≤ top k a * bottom (k+1) a)
    (diagonal : ∀ a, 10 ≤ a →
      2 * top (2*(a+1)-1) (a+1) * bottom (2*a-1) a ≤
      top (2*a-1) a * bottom (2*(a+1)-1) (a+1))
    {k : Nat} (hk : 18 ≤ k) : Budget k := by
  let m := (k+1)/2
  have hm : 9 ≤ m := by unfold m; omega
  have pos : 0 < (2 : Nat)^m := Nat.pow_pos (by decide)
  refine ⟨1000 * 2^m,costAt m,Nat.mul_pos (by decide) pos,?_,?_⟩
  · change ((List.range (m+1)).map (costAt m)).sum < 1000 * 2^m
    have := cost_sum m m hm (Nat.le_refl _)
    omega
  intro a lo hi
  change a ≤ m at hi
  unfold costAt
  split
  next small =>
    have base := extend step (Nat.le_refl 18) lo (by omega) (budget_base lo small) hk
    rw [Nat.mul_right_comm 1000,Nat.mul_right_comm (allocation a)]
    exact Nat.mul_le_mul_right _ base
  next large =>
    have base := extend step (k := 2*a-1) (by omega) lo (by omega)
      (tail_bound diagonal (by omega)) (l := k) (by unfold m at hi; omega)
    have mul := Nat.mul_le_mul_right (2^(m+10-a)) base
    rw [Nat.mul_right_comm (1000 * _),Nat.mul_right_comm 10,Nat.mul_assoc 1000,
      ← Nat.pow_add,show a-10+(m+10-a) = m by omega] at mul
    exact mul

end Spanning.Euler
