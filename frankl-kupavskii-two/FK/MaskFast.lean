module
public import FK.Enumerate
@[expose] public section
namespace FK.Finite

def width (n k : ℕ) := n.factorial / (k.factorial * (n-k).factorial)

/-- Among the next `n` labels, choose `k` with strictly fewer than `r` in the first `t`.
The two early exits replace whole constant columns by one packed integer. -/
def fastMask : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, k, _, r => if k = 0 ∧ 0 < r then 1 else 0
  | _+1, 0, _, r => if 0 < r then 1 else 0
  | n+1, k+1, t, r =>
    if n < k ∨ r = 0 ∨ n+1+r ≤ t+k+1 then 0
    else if k+1 < r ∨ t = 0 then (1 <<< width (n+1) (k+1)) - 1
    else join 1 (width n k) (fastMask n k (t-1) (r-1)) (fastMask n (k+1) (t-1) r)

private theorem full_join (u v : ℕ) :
    join 1 u ((1 <<< u)-1) ((1 <<< v)-1) = (1 <<< (u+v))-1 := by
  simp only [join,one_mul,Nat.shiftLeft_eq,pow_add]
  have hu : 0 < (2:ℕ)^u := by positivity
  have hv : 0 < (2:ℕ)^v := by positivity
  rw [Nat.mod_eq_of_lt (by omega), Nat.sub_mul, one_mul, mul_comm (2^v)]
  have : 2^u ≤ (2:ℕ)^u * 2^v := by simpa using Nat.mul_le_mul_left (2^u) hv
  omega

private def mc (t d n k a b : ℕ) :=
  column 1 (fun i => if i ≤ t then 1 else 0) (fun j => if j ≤ d then 1 else 0) n k a b

private theorem mc_zero {t d n k a b : ℕ} (ht : t < a+n)
    (h : n < k ∨ d < b ∨ n + d < t+1-a+k+b) : mc t d n k a b = 0 := by
  induction n generalizing k a b with
  | zero =>
    cases k <;> simp [mc,column]; omega
  | succ n ih =>
    cases k with
    | zero => simp [mc,column]; omega
    | succ k =>
      have hl := ih (k := k) (a := a+1) (b := b+if a ≤ t then 1 else 0)
        (by omega) (by split <;> omega)
      have hr := ih (k := k+1) (a := a+1) (b := b) (by omega) (by omega)
      unfold mc at *
      rw [column,hl,hr]
      simp [join]

private theorem mc_full {t d n k a b : ℕ} (h : b ≤ d) (he : k+b ≤ d ∨ t < a) :
    mc t d n k a b = (1 <<< count n k) - 1 := by
  induction n generalizing k a b with
  | zero => cases k <;> simp [mc,column,count,h]
  | succ n ih =>
    cases k with
    | zero => simp [mc,column,count,h]
    | succ k =>
      have hl := ih (k := k) (a := a+1) (b := b+if a ≤ t then 1 else 0)
        (by split <;> omega) (by split <;> omega)
      have hr := ih (k := k+1) (a := a+1) (b := b) h (by omega)
      unfold mc at *
      rw [column,hl,hr,count,full_join]

private theorem width_count {n k : ℕ} (h : k ≤ n) : width n k = count n k := by
  rw [count_eq,Nat.choose_eq_factorial_div_factorial h]
  rfl

private theorem correct {t d n k a b : ℕ} (ht : t < a+n) :
    mc t d n k a b = fastMask n k (t+1-a) (d+1-b) := by
  induction n generalizing k a b with
  | zero => cases k <;> simp [mc,column,fastMask]
  | succ n ih =>
    cases k with
    | zero => simp [mc,column,fastMask]
    | succ k =>
      rw [fastMask]
      split
      · apply mc_zero ht
        omega
      · rename_i h
        have hk : k ≤ n := by omega
        split
        · rw [width_count (by omega)]
          exact mc_full (by omega) (by omega)
        · rename_i e
          have ha : a ≤ t := by omega
          have hl := ih (k := k) (a := a+1) (b := b+1) (by omega)
          have hr := ih (k := k+1) (a := a+1) (b := b) (by omega)
          unfold mc at *
          rw [column,ite_eq_left ha,hl,hr,width_count hk,Nat.sub_sub,Nat.sub_sub]

theorem verify_masks {n k : ℕ} {m : ℕ → ℕ → ℕ}
    (h : ∀ t : Fin n, ∀ d : Fin (k+1), fastMask n k (t.val+1) (d.val+1) = m t d) :
    ∀ t < n, ∀ d ≤ k, masks n k t d = m t d := by
  intro t ht d hd
  exact (correct (a := 0) (b := 0) (d := d) (k := k) (t := t) (n := n)
    (by omega)).trans (h ⟨t,ht⟩ ⟨d,by omega⟩)

end FK.Finite
