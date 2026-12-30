module

public import Spanning.ShortNumeric
public import Spanning.ShortRatio

@[expose] public section
namespace Spanning.Euler
namespace Short

variable {k a b : Nat}

private theorem transfer {r s : Nat} (hk : 26 ≤ k) (old : Good k a)
    (bn : binom (N k+10) b ≤ 2^r * binom (N k) a)
    (mid : (4^(H k+5))^(b-1) * central (H k)^(a-1) ≤
      2^s * ((4^(H k))^(a-1) * central (H k+5)^(b-1)))
    (gap : 1+r+s+loss (k+4) b + saving k a ≤ saving (k+4) b + loss k a) :
    Good (k+4) b := by
  have dd : D (k+4) ≤ 2^1 * D k := by unfold D M N; omega
  have nn : N (k+4) = N k+10 := by unfold N; omega
  have hh : H (k+4) = H k+5 := by unfold H N; omega
  have pow : 2^1 * 2^r * 2^s * 2^loss (k+4) b * 2^saving k a ≤
      2^saving (k+4) b * 2^loss k a := by
    simp only [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) gap
  unfold Good at *
  rw [nn,hh]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos
    (Nat.pow_pos (by decide : 0 < 2) (n := saving k a))
    (Nat.pow_pos (central_pos (H k)) (n := a-1)))
  calc
    _ = (D (k+4) * binom (N k+10) b * ((4^(H k+5))^(b-1) * central (H k)^(a-1))) *
        (2^loss (k+4) b * 2^saving k a) := by ac_rfl
    _ ≤ ((2^1*D k) * (2^r * binom (N k) a) *
        (2^s * ((4^(H k))^(a-1) * central (H k+5)^(b-1)))) *
        (2^loss (k+4) b * 2^saving k a) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul dd bn) mid)
    _ = (2^1 * 2^r * 2^s * 2^loss (k+4) b * 2^saving k a) *
        (D k * binom (N k) a * (4^(H k))^(a-1) * central (H k+5)^(b-1)) := by ac_rfl
    _ ≤ (2^saving (k+4) b * 2^loss k a) *
        (D k * binom (N k) a * (4^(H k))^(a-1) * central (H k+5)^(b-1)) :=
      Nat.mul_le_mul_right _ pow
    _ = (2^saving (k+4) b * central (H k+5)^(b-1)) *
      (D k * (binom (N k) a * (2^loss k a * (4^(H k))^(a-1)))) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ old

private theorem same (hk : 26 ≤ k) (lo : 3 ≤ a) (hi : a ≤ M k) (old : Good k a) :
    Good (k+4) a := by
  unfold M N at hi
  by_cases small : a ≤ 4
  · apply transfer (r := 2) (s := 2) hk old (bn_small (by unfold N; omega))
      (mid_small (by unfold H N; omega))
    have cases : a = 3 ∨ a = 4 := by omega
    rcases cases with rfl|rfl <;> simp [loss,saving] <;> omega
  apply transfer (r := 6) (s := 5) hk old (bn_large (by unfold N; omega))
    (mid_large (by unfold H N; omega))
  simp only [loss,saving,ite_eq_right (by omega : a ≠ 3)]
  rw [show k+4-a = (k-a)+4 by omega,Nat.mul_add a]
  omega

private theorem diag (hk : 26 ≤ k) (lo : M k < a+3) (hi : a ≤ M k) (old : Good k a) :
    Good (k+4) (a+3) := by
  unfold M N at lo hi
  apply transfer (r := 13) (s := k+1) hk old
    (bn_diag (by unfold N; omega) (by unfold N; omega))
  · rw [show a+3-1 = a-1+3 by omega]
    exact mid_diag hk (by unfold H N; omega) (by unfold H N; omega)
  simp only [loss,saving,ite_eq_right (by omega : a ≠ 3),ite_eq_right (by omega : a+3 ≠ 3)]
  rw [show k+4-(a+3) = (k-a)+1 by omega,Nat.add_mul (a) 3,Nat.mul_succ a]
  omega

theorem good (hk : 26 ≤ k) (lo : 3 ≤ a) (hi : a ≤ M k) : Good k a := by
  induction k using Nat.strongRecOn generalizing a with
  | ind k ih =>
    by_cases small : k ≤ 29
    · exact base hk small lo hi
    have ha : a ≤ M (k-4)+3 := by unfold M N at *; omega
    have prev {b : Nat} := ih (k-4) (by omega) (a := b) (by omega)
    rw [show k = k-4+4 by omega]
    by_cases h : a ≤ M (k-4)
    · exact same (by omega) lo h (prev lo h)
    have le : a-3 ≤ M (k-4) := by omega
    have al : 3 ≤ a-3 := by unfold M N at h; omega
    have t := diag (by omega) (by omega) le (prev al le)
    rwa [show a-3+3 = a by omega] at t

end Short

open Short in
theorem short_budget {k n : Nat} (hk : 26 ≤ k) (lo : 2*k+9 ≤ n) (hi : 2*n < 5*k) :
    ∃ (d : Nat) (cost : Nat → Nat), 0 < d ∧
      2*((List.range ((n-k+1)/2+1)).map cost).sum < d ∧
      ∀ a, 3 ≤ a → a ≤ (n-k+1)/2 →
        d * (binom n a * (2^loss k a * (4^((n+1)/2))^(a-1))) ≤
          cost a * (2^saving k a * central ((n+1)/2)^(a-1)) := by
  have hn : n ≤ N k := by unfold N; omega
  have hm : (n-k+1)/2 ≤ M k := by unfold M; omega
  refine ⟨D k,fun _ => 1,by unfold D; omega,?_,?_⟩
  · have ones (i : Nat) : ((List.range i).map (fun _ => 1)).sum = i := by
      induction i with
      | zero => rfl
      | succ i ih => simp [List.range_succ,ih]
    rw [ones]
    unfold D
    omega
  intro a min max
  rw [Nat.one_mul]
  have base := good hk min (Nat.le_trans max hm)
  unfold Good at base
  have cmp := Nat.pow_le_pow_left
    (central_ratio (j := (n+1)/2) (h := H k) (by unfold H; omega)) (a-1)
  rw [Nat.mul_pow,Nat.mul_pow] at cmp
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (central_pos (H k)) (n := a-1))
  calc
    _ = D k * 2^loss k a * (binom n a * (central (H k)^(a-1) * (4^((n+1)/2))^(a-1))) := by ac_rfl
    _ ≤ D k * 2^loss k a * (binom (N k) a * (central ((n+1)/2)^(a-1) * (4^(H k))^(a-1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (binom_mono hn a) cmp)
    _ = D k * (binom (N k) a * (2^loss k a * (4^(H k))^(a-1))) * central ((n+1)/2)^(a-1) := by ac_rfl
    _ ≤ 2^saving k a * central (H k)^(a-1) * central ((n+1)/2)^(a-1) := Nat.mul_le_mul_right _ base
    _ = _ := by ac_rfl

end Spanning.Euler
