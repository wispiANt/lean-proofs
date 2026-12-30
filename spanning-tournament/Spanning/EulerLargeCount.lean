module

public import Spanning.EulerHits
public import Spanning.EulerForestCount

@[expose] public section
namespace Spanning.Euler
variable {α β γ δ : Type}

private theorem weighted_sum (E : List (α × α)) {f g : List α → Nat} {m n : Nat}
    (le : ∀ s, f s * m ≤ g s * n) : pairSum E f * m ≤ pairSum E g * n := by
  induction E generalizing f g with
  | nil => exact le []
  | cons e E ih =>
    obtain ⟨x,y⟩ := e
    rw [pairSum,pairSum,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (ih (fun s => le (x :: s))) (ih (fun s => le (y :: s)))

private theorem witness (E : List (α × α)) {f : List α → Nat}
    (positive : 0 < pairSum E f) : ∃ s, 0 < f s := by
  induction E generalizing f with
  | nil => exact ⟨[],positive⟩
  | cons e E ih =>
    obtain ⟨x,y⟩ := e
    rw [pairSum] at positive
    by_cases h : 0 < pairSum E (fun s => f (x :: s))
    · obtain ⟨s,p⟩ := ih h
      exact ⟨x :: s,p⟩
    obtain ⟨s,p⟩ := ih (f := fun s => f (y :: s)) (by omega)
    exact ⟨y :: s,p⟩

/-- Pay for the internal deficit either by a star or by a full extra
external block. A complete extra block pays a−1 bits on its own. -/
private theorem savings {a k L u m : Nat} (four : 4 ≤ a) (ak : a ≤ k) (lk : L ≤ k-1)
    (missing : a*(a-1) ≤ 2*(m+u)) :
    ∃ g d r : Nat, a*g+d ≤ a*(2*k-1-a-L)+u ∧ d < a ∧
      (r = 0 ∨ (r-1)*a < 2*m) ∧
      a*(k-a)+a-1 + (g+a*(k-1-L)+(if d=0 then 0 else 1)) ≤
        2*k-1-a + (r+a*g+d) := by
  let b := 2*k-1-a-L
  have split : a*b = a*(k-a) + a*(k-1-L) := by
    rw [← Nat.mul_add,show b = (k-a)+(k-1-L) by unfold b; omega]
  have bound : b ≤ 2*k-1-a := by unfold b; omega
  change ∃ g d r : Nat, a*g+d ≤ a*b+u ∧ _
  by_cases many : a ≤ u
  · refine ⟨b+1,0,0,by rw [Nat.mul_succ]; omega,by omega,.inl rfl,?_⟩
    rw [Nat.mul_succ a b]
    simp only [ite_true]
    omega
  by_cases zero : u = 0
  · subst u
    refine ⟨b,0,a-1,by omega,by omega,.inr ?_,?_⟩
    · have lt := Nat.mul_lt_mul_of_pos_left (show a-1-1 < a-1 by omega) (show 0 < a by omega)
      rw [Nat.mul_comm _ a]
      omega
    simp only [ite_true]
    omega
  refine ⟨b,u,a-u,by omega,by omega,.inr ?_,?_⟩
  · have prod := Nat.mul_lt_mul_of_pos_right (show 2 < a by omega) (show 0 < u by omega)
    have eq : (a-u-1)*a + a*u = a*(a-1) := by
      rw [Nat.mul_comm _ a,← Nat.mul_add,show a-u-1+u = a-1 by omega]
    omega
  simp only [zero,ite_false]
  omega

private theorem combine {N M a g d i j t z w c : Nat}
    (inner : N * 2^i ≤ M * 2^j)
    (outer : M * (2^a)^g * 2^d ≤ 2^t * 2^g * 2^w * (if d = 0 then 1 else 2))
    (le : z + (g+w+(if d=0 then 0 else 1)) ≤ c + (i+a*g+d)) :
    N * 2^z ≤ 2^(t+j) * 2^c := by
  have cost := Nat.mul_le_mul_right ((2^a)^g * 2^d) inner
  have ext := Nat.mul_le_mul_left (2^j) outer
  rw [Nat.mul_comm M (2^j),Nat.mul_assoc (2^j),← Nat.mul_assoc M] at cost
  have both := Nat.le_trans cost ext
  rw [show (if d = 0 then 1 else 2 : Nat) = 2^(if d = 0 then 0 else 1) by split <;> decide] at both
  simp only [Nat.mul_assoc,← Nat.pow_mul,← Nat.pow_add] at both
  have pos : 0 < 2^(g+w+(if d=0 then 0 else 1)) := Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_right _ pos
  simp only [Nat.mul_assoc,← Nat.pow_add]
  have extended := Nat.mul_le_mul_right (2^c) both
  rw [Nat.mul_assoc,← Nat.pow_add,← Nat.pow_add] at extended
  apply Nat.le_trans _ (Nat.le_trans extended (Nat.pow_le_pow_right (by decide) (by omega)))
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

/-- After each external selection the internal indegrees are fixed.
A missing internal pair adds an external endpoint, so the combined
bound always saves all a−1 bits in addition to the main exponent. -/
theorem large_count {a k L u : Nat} (E : List (α × α)) (I : List (γ × γ))
    {X : List β} {loc : γ → β} (len : X.length = a)
    (four : 4 ≤ a) (ak : a ≤ k) (lk : L ≤ k-1)
    (missing : a*(a-1) ≤ 2*(I.length+u)) (si : SimpleInternal loc X I) (nx : X.Nodup)
    (belongs : δ → α → Bool) (groups : List δ) (nd : groups.Nodup)
    (apart : ∀ i ∈ groups, ∀ j ∈ groups, i ≠ j → ∀ x,
      belongs i x = true → belongs j x = true → False)
    (size : ∀ i ∈ groups, ((ends E).filter (belongs i)).length ≤ a)
    (total : a*(2*k-1-a-L)+u ≤ (hitSizes belongs groups E).sum)
    {f : List α → List γ → Nat} (small : ∀ s t, f s t ≤ 1)
    (fixed : ∀ s, FixedCounts loc X (f s))
    (few : ∀ s t, 0 < f s t → hits belongs groups s ≤ k-1-L) :
    pairSum E (fun s => pairSum I (f s)) * 2^(a*(k-a)+a-1) ≤
      2^(E.length+I.length) * 2^(2*k-1-a) := by
  obtain ⟨g,d,r,cost,lt,avg,exponents⟩ := savings four ak lk missing
  let alive (s : List α) : Nat := if 0 < pairSum I (f s) then 1 else 0
  have outer := hit_bound (r := k-1-L) E belongs groups nd apart size
    (Nat.le_trans cost total) lt (f := alive) (by intro s; unfold alive; split <;> omega) (by
      intro s hs
      have pos : 0 < pairSum I (f s) := by unfold alive at hs; split at hs <;> omega
      obtain ⟨t,ht⟩ := witness I pos
      exact few s t ht)
  apply combine (i := r) _ outer exponents
  apply weighted_sum
  intro s
  have inner := si.average_bound (r := r) nx (small s) (fixed s) (by rwa [len])
  unfold alive
  split
  · rwa [Nat.one_mul]
  rename_i no
  simp [Nat.eq_zero_of_not_pos no]

end Spanning.Euler
