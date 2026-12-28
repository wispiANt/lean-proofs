module

-- Adapted from erdos-frankl-cross EF.Caps (Apache-2.0). Local imports and reduced scope.
public import FixedProof.Many.Defs

@[expose] public section

open Finset
namespace MEF
variable {r s : ℕ}

private theorem cap_sum (H : Finset (Fin r)) (k : ℕ) :
    (∑ i : Fin r, if i ∈ H then k+1 else k) = r*k + H.card := by
  simp_rw [show ∀ i, (if i ∈ H then k+1 else k) = k + (if i ∈ H then 1 else 0)
    from fun i => by split <;> simp]
  rw [sum_add_distrib, ← sum_filter]
  simp

theorem balanced_exists (hr : 0 < r) (s : ℕ) : ∃ a : Fin r → ℕ, Balanced s a := by
  obtain ⟨H,_,hc⟩ := exists_subset_card_eq
    (show s%r ≤ #(@univ (Fin r) _) by simpa using (Nat.mod_lt s hr).le)
  refine ⟨fun i => if i ∈ H then s/r+1 else s/r, ?_, ?_⟩
  · rw [cap_sum,hc,Nat.div_add_mod]
  · intro i j
    dsimp only
    split <;> split <;> omega

theorem Balanced.describe {a : Fin r → ℕ} (h : Balanced s a) (hr : 0 < r) :
    ∃ H : Finset (Fin r), H.card = s%r ∧ ∀ i, a i = if i ∈ H then s/r+1 else s/r := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ a ⟨⟨0,hr⟩,mem_univ _⟩
  let H := univ.filter fun j => a i < a j
  have hc : H.card < r := by
    have lt : H ⊂ univ := ⟨subset_univ _,fun hsub => by
      have : i ∈ H := hsub (mem_univ i)
      simp [H] at this⟩
    simpa using card_lt_card lt
  have ha (j) : a j = if j ∈ H then a i+1 else a i := by
    have hupper := h.2 j i
    have := hi j (mem_univ j)
    simp only [H,mem_filter,mem_univ,true_and]
    split <;> omega
  have hs : s = r*a i + H.card := by
    rw [← h.1, ← cap_sum]
    exact sum_congr rfl fun j _ => ha j
  have hd : s/r = a i := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]; omega
    · rw [Nat.add_mul,one_mul,Nat.mul_comm]; omega
  refine ⟨H,?_,by rw [hd]; exact ha⟩
  rw [Nat.mod_eq_sub_mul_div,hd]
  omega

theorem Balanced.prod {a : Fin r → ℕ} (h : Balanced s a) (hr : 0 < r)
    {R : Type} [CommMonoid R] (f : ℕ → R) :
    (∏ i, f (a i)) = f (s/r)^(r-s%r) * f (s/r+1)^(s%r) := by
  obtain ⟨H,hc,ha⟩ := h.describe hr
  rw [← prod_mul_prod_compl H (fun i => f (a i)), mul_comm]
  have he : Hᶜ.card = r-s%r := by rw [card_compl,Fintype.card_fin,hc]
  congr 1
  · rw [← he, ← prod_const]
    exact prod_congr rfl fun i hi => by rw [ha,if_neg (mem_compl.mp hi)]
  · rw [← hc, ← prod_const]
    exact prod_congr rfl fun i hi => by rw [ha,if_pos hi]
end MEF
