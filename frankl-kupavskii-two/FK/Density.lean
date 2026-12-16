module
public import FK.Scalar
public import EMC.Complement

@[expose] public section
open Finset EMC
namespace FK

variable {k n : ℕ}

theorem avg_density (_hk : 7 ≤ k) (hn : n = 3*k+1) {F : Finset (Finset (Fin n))}
    (hu : ∀ X ∈ F, X.card = k) (hcard : F.card = hmSize n k + 1) :
    avg (layer k univ) (ind F) = density k := by
  have he : (layer k univ).filter (· ∈ F) = F := by
    ext X
    exact mem_filter.trans (and_iff_right_of_imp (fun hx =>
      mem_powersetCard.mpr ⟨subset_univ _,hu X hx⟩))
  unfold avg ind
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, he, card_powersetCard,
    card_univ,Fintype.card_fin,hcard,hn,Nat.cast_add,Nat.cast_one]
  rfl

private theorem gap_growth (hk : 20 ≤ k) :
    (2*(k+1)-1).choose (k+1-1) ≤ 4*(2*k-1).choose (k-1) := by
  have h := Nat.add_one_mul_choose_eq (2*k-1) (k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*k), Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
  have e : (2*k).choose k = 2*(2*k-1).choose (k-1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < k by omega)
    linear_combination (norm := ring) h.symm
  have a := Nat.choose_mul_succ_eq (2*k) k
  rw [show 2*k+1-k=k+1 by omega] at a
  rw [show 2*(k+1)-1=2*k+1 by omega,Nat.add_sub_cancel,show 4=2*2 by decide,mul_assoc,← e]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < k+1 by omega)
  rw [← a]
  nlinarith

private theorem grow_layer (hk : 20 ≤ k) :
    4*(3*k-1).choose k ≤ (3*(k+1)-1).choose (k+1) := by
  have h := Nat.add_one_mul_choose_eq (3*k-1) k
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 3*k)] at h
  have a := Nat.choose_mul_succ_eq (3*k) (k+1)
  rw [show 3*k+1-(k+1)=2*k by omega] at a
  refine le_trans ?_ (Nat.choose_le_choose (k+1) (show 3*k+1 ≤ 3*(k+1)-1 by omega))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*k by omega)
  rw [← a]
  have he := Nat.mul_le_mul_left ((3*k).choose (k+1)) (show 3*(k+1) ≤ 3*k+3 by omega)
  have hb : (3*k).choose (k+1) ≤ 3*(3*k-1).choose k := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k+1 by omega)
    rw [← h]
    nlinarith
  nlinarith [Nat.mul_le_mul_right ((3*k-1).choose k) hk]

theorem small_loss (hk : 20 ≤ k) :
    40000 * (2*k-1).choose (k-1) < (3*k-1).choose k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have := gap_growth hk
    have := grow_layer hk
    omega

theorem twice_outside (hk : 2 ≤ k) :
    2*(3*k-1).choose k ≤ (3*k+1).choose k := by
  have h := Nat.choose_mul_succ_eq (3*k-1) k
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 3*k),show 3*k-k=2*k by omega] at h
  have e : (3*k-1).choose k * 3 = (3*k).choose k * 2 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < k by omega)
    linear_combination (norm := ring) h
  have a := Nat.choose_mul_succ_eq (3*k) k
  rw [show 3*k+1-k=2*k+1 by omega] at a
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*k+1 by omega)
  rw [← a]
  nlinarith [Nat.mul_le_mul_right ((3*k-1).choose k) hk,congrArg (· * k) e]

theorem density_loss (hk : 20 ≤ k) :
    0 ≤ EMC.Cert.a k - density k ∧ EMC.Cert.a k - density k < 1/80000 := by
  have ht := twice_outside (by omega : 2 ≤ k)
  have hl := small_loss hk
  have hp := Nat.choose_pos (show k ≤ 3*k+1 by omega)
  have h₂ : 2 ≤ (2*k-1).choose (k-1) := by
    have e := Nat.choose_le_choose (k-1) (show (k-1)+1 ≤ 2*k-1 by omega)
    rw [Nat.choose_succ_self_right] at e
    omega
  rw [← pair_density (by omega : 0 < k),density,← sub_div,← Nat.cast_add_one,
    show 3*k+1-2=3*k-1 by omega,hmSize,show 3*k+1-2=3*k-1 by omega,
    show 3*k-1-k=2*k-1 by omega]
  have p : (0:ℝ) < (3*k+1).choose k := by exact_mod_cast hp
  rw [← Nat.cast_sub (by omega), div_lt_div_iff₀ p (by norm_num)]
  constructor
  · positivity
  · norm_cast
    omega

end FK
