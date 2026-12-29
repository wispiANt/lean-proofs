module

public import Myers.Scan

@[expose] public section

open Finset
namespace Myers
variable {n : ℕ} (π : Equiv.Perm (Fin n))

private theorem at_vertex (u : ℕ) (hu : u = n/2) (v : Fin n) :
    spanAt n v.val + spanAt n (π v).val + 2 * bonus u (a π v) (b π v) ≤
    2 * ((a π v : ℤ)*c π v + (b π v : ℤ)*d π v) +
      ((u:ℤ)*(n-1-u) + (2 - (n%2 : ℕ) : ℤ) *
        (edgeDist n v.val + edgeDist n (π v).val - (n-1-u))) := by
  obtain ⟨hi, hj, hy, _⟩ := ranks π v
  have hs : a π v + b π v + c π v + d π v + 1 = n := by omega
  have hp := penalty n u _ _ _ _ hs hu
  rw [← hi, ← hy]
  have eq : spanAt n (a π v + b π v) + spanAt n (a π v + d π v) =
      2 * ((a π v : ℤ)*c π v + (b π v : ℤ)*d π v) +
      ((b π v : ℤ) + d π v)*(a π v + (c π v : ℤ)) := by
    have hn : (n:ℤ) = a π v + (b π v : ℤ) + c π v + d π v + 1 := by omega
    unfold spanAt; rw [hn]; push_cast; ring
  rw [eq, add_assoc]
  exact add_le_add_right hp _

private theorem sum_bound (u : ℕ) (hu : u = n/2) :
    2 * (∑ i : Fin n, spanAt n i.val) + 2 * (∑ v, bonus u (a π v) (b π v) : ℕ) ≤
    2 * (monoCount π 3 : ℤ) +
      ((n:ℤ)*(u*(n-1-(u:ℤ))) + (2 - (n%2 : ℕ) : ℤ) *
        (2 * (∑ i : Fin n, edgeDist n i.val) - n*(n-1-(u:ℤ)))) := by
  have h := sum_le_sum (s := univ) (fun v _ => at_vertex π u hu v)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  rw [Equiv.sum_comp π (fun v => spanAt n v.val),
      Equiv.sum_comp π (fun v => edgeDist n v.val)] at h
  rw [triples]
  push_cast at h ⊢
  rw [sum_add_distrib]
  linarith

theorem scan_bound :
    F 2 n + ∑ v, bonus (n/2) (a π v) (b π v) ≤ monoCount π 3 := by
  let u := n/2
  have h := sum_bound π u rfl
  have e := sum_span n
  have h0 := choose_three_int u
  have h1 := choose_three_int (u+1)
  push_cast at h1
  rcases Nat.mod_two_eq_zero_or_one n with hm|hm
  · have he : n = 2*u := by unfold u; omega
    have hd : ∑ i : Fin n, edgeDist n i.val = (u:ℤ)*(u-1) := by
      conv_lhs => rw [he]
      exact sum_dist_even u
    rw [hm, hd] at h
    have he' : (n:ℤ) = 2*u := by omega
    rw [he'] at h e
    simp [F, hm]
    zify
    push_cast at *
    linarith
  · have he : n = 2*u+1 := by unfold u; omega
    have hd : ∑ i : Fin n, edgeDist n i.val = (u:ℤ)^2 := by
      conv_lhs => rw [he]
      exact sum_dist_odd u
    rw [hm, hd] at h
    have he' : (n:ℤ) = 2*u+1 := by omega
    rw [he'] at h e
    simp [F, hm]
    zify
    push_cast at *
    linarith

theorem lower_two : Lower 2 := by
  intro n π
  exact (Nat.le_add_right _ _).trans (scan_bound π)
end Myers
