module

public import CrossBiased.FlatRange

@[expose] public section

open Finset
noncomputable section
namespace CrossBiased
variable {d L k : ℕ} {p : ℝ}

def jump (L : ℕ) (p : ℝ) (k : ℤ) := H L p k - H L p (k-1)

theorem jump_eq (hk : k ≤ L) : jump L p k = (L.choose k : ℝ) * (p^(L-k)*(1-p)^k) := by
  unfold jump H
  rw [← sum_sub_distrib,sum_eq_single_of_mem (L-k) (mem_range.mpr (by omega))]
  · rw [if_pos (by omega),if_neg (by omega),sub_zero,Nat.choose_symm hk,atom,Nat.sub_sub_self hk]
  · intro i hi hne
    split <;> split <;> first | omega | simp

theorem jump_pos (hp : 0 < p) (hp' : p < 1/2) (hk : k ≤ L) :
    0 < jump L p k := by
  rw [jump_eq hk]
  have := Nat.choose_pos hk
  have : 0 < 1-p := by linarith
  positivity

theorem jump_step (p : ℝ) (hk : k < L) :
    p*((k : ℝ)+1) * jump L p ((k : ℤ)+1) =
      (1-p)*((L : ℝ)-k) * jump L p k := by
  rw [← Nat.cast_add_one (R := ℤ), jump_eq hk, jump_eq hk.le]
  have h : (L.choose (k+1) : ℝ) * ((k : ℝ)+1) =
      (L.choose k : ℝ) * ((L : ℝ)-k) := by
    simpa [Nat.cast_sub hk.le] using congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq L k)
  rw [show L-k = L-(k+1)+1 by omega,pow_succ p, pow_succ (1-p)]
  linear_combination (p^(L-(k+1))*(1-p)^k*p*(1-p)) * h

theorem atom_step (D : Family d) (a : Fin d) (hD : ∀ X ∈ D, a ∉ X) (p : ℝ) :
    (1-p) * mu p (D.image (insert a)) = p * mu p D := by
  unfold mu
  rw [sum_image, mul_sum,mul_sum]
  · apply sum_congr rfl
    intro X hx
    have h := card_finset_fin_le (insert a X)
    rw [card_insert_of_notMem (hD _ hx)] at h
    rw [card_insert_of_notMem (hD _ hx)]
    unfold atom
    rw [show d-X.card = d-(X.card+1)+1 by omega,pow_succ p,pow_succ (1-p)]
    ring
  · exact fun _ hx _ hy he => erase_unique (hD _ hx) (hD _ hy) he

def weighted (L : ℕ) (p z : ℝ) (f : Heights d) := ∑ X, atom d p X.card * H L z (f X)

def weightSum (L : ℕ) (p : ℝ) (f : Heights d) := weighted L p p f

theorem sum_change (L : ℕ) (p z : ℝ) (f g : Heights d) (D : Family d) (k : ℤ)
    (hin : ∀ X ∈ D, f X = k ∧ g X = k-1)
    (hout : ∀ X ∉ D, f X = g X) :
    weighted L p z f - weighted L p z g = mu p D * jump L z k := by
  unfold weighted mu
  rw [← sum_sub_distrib,sum_mul]
  symm
  apply sum_congr_of_eq_on_inter
  · exact fun X _ h => (h (mem_univ _)).elim
  · intro X _ h
    rw [hout _ h,sub_self]
  · intro X hx _
    obtain ⟨h₁,h₂⟩ := hin X hx
    rw [h₁,h₂,jump,mul_sub]

theorem raise_iff {a : Fin d} {D : Family d} (hD : ∀ X ∈ D, a ∉ X) (X : Point d) :
    (a ∈ X ∧ X.erase a ∈ D) ↔ X ∈ D.image (insert a) := by
  constructor
  · rintro ⟨h,h'⟩
    exact mem_image.mpr ⟨_,h',insert_erase h⟩
  · intro h
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp h
    exact ⟨mem_insert_self _ _,by rwa [erase_insert (hD _ hy)]⟩
end CrossBiased
