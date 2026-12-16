module
public import FK.Enumerate
@[expose] public section
open Finset
namespace FK.Finite

theorem row_low {i m w a b : ℕ} (hi : i < m) :
    row w (join w m a b) i = row w a i := by
  have e : 2^(w*i)*2^w ∣ (2:ℕ)^(w*m) := by
    rw [← pow_add, ← Nat.mul_succ]
    exact pow_dvd_pow _ (Nat.mul_le_mul_left _ hi)
  simp only [row, join, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self a,
    ← Nat.mod_mod_of_dvd _ e, Nat.add_mul_mod_self_right, Nat.mod_mod,
    Nat.mod_mod_of_dvd _ e]

theorem row_high (i m w a b : ℕ) :
    row w (join w m a b) (m+i) = row w b i := by
  simp only [row, join, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
  rw [Nat.mul_add, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), zero_add]

theorem column_index {N : ℕ} (X : Finset (Fin N)) (n k a : ℕ)
    (hc : X.card = k) (hx : ∀ x ∈ X, a ≤ x.val ∧ x.val < a+n) :
    ∃ i < n.choose k, ∀ (w : ℕ) (f g : ℕ → ℕ) (b : ℕ),
      row w (column w f g n k a b) i = g (b + ∑ x ∈ X, f x.val) % 2^w := by
  induction n generalizing X k a with
  | zero =>
    have he : X = ∅ := eq_empty_iff_forall_notMem.mpr fun x h => by have := hx x h; omega
    subst X
    simp at hc
    subst k
    exact ⟨0,by simp,by simp [row,column]⟩
  | succ n ih =>
    cases k with
    | zero =>
      rw [card_eq_zero.mp hc]
      exact ⟨0,by simp,by simp [row,column]⟩
    | succ k =>
      by_cases h : ∃ x ∈ X, x.val = a
      · obtain ⟨x,hm,rfl⟩ := h
        obtain ⟨i,hi,he⟩ := ih (X.erase x) k (x.val+1) (by rw [card_erase_of_mem hm,hc];omega)
          (by
            intro y hy
            obtain ⟨hne,hmem⟩ := mem_erase.mp hy
            have := hx y hmem
            have : y.val ≠ x.val := fun eq => hne (Fin.ext eq)
            omega)
        refine ⟨i,by rw [Nat.choose];omega,?_⟩
        intro w f g b
        rw [column,count_eq,row_low hi,he,add_assoc,add_sum_erase _ (fun y => f y.val) hm]
      · push Not at h
        obtain ⟨i,hi,he⟩ := ih X (k+1) (a+1) hc (by
          intro y hy
          have := hx y hy
          have := h y hy
          omega)
        refine ⟨n.choose k+i,by rw [Nat.choose];omega,?_⟩
        intro w f g b
        rw [column,count_eq,row_high,he]

end FK.Finite
