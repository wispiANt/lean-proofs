module

public import Joined.WindowMerge.ResetOrientationCubic

@[expose] public section

open Finset
open scoped BigOperators
namespace WindowMerge

theorem triple_count_ratio (N : ℕ) (hN : 6 ≤ N) :
    (N:ℝ)*(3*((N:ℝ)-2)/((N-3).choose 3:ℝ)) ≤ 72 := by
  have hpos : 0 < ((N-3).choose 3:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 3 ≤ N-3)
  have he : ((N:ℝ)-5)*(N-4)*(N-3) = 6*((N-3).choose 3:ℝ) := by
    have ht := congrArg (fun x : ℕ => (x:ℝ)) (Nat.descFactorial_eq_factorial_mul_choose (N-3) 3)
    norm_num [Nat.descFactorial_succ,Nat.factorial,Nat.cast_sub (by omega : 3 ≤ N),
      Nat.cast_sub (by omega : 2 ≤ N-3),Nat.cast_sub (by omega : 1 ≤ N-3)] at ht
    linear_combination ht
  rw [← mul_div_assoc,div_le_iff₀ hpos]
  have h : 0 ≤ (N:ℝ)-6 := sub_nonneg.mpr (by exact_mod_cast hN)
  have h₁ : 0 ≤ 12*((N:ℝ)-6)^3+69*((N:ℝ)-6)^2+102*((N:ℝ)-6) := by positivity
  linear_combination h₁ + 12*he

theorem reset_stat_scaled_error {P Λ : Type*} [Fintype P] [Fintype Λ]
    [DecidableEq P] [DecidableEq Λ] [Nonempty (P ≃ Λ)]
    (v : Λ → ℝ) (d l c m B : ℝ) (hd : 0 < d) (hc₀ : 0 < c) (hl : c*d ≤ l)
    (hB : 0 ≤ B) (hN : 6 ≤ Fintype.card Λ)
    (F : (Fin 3 → ℝ) → ℝ) (G : (Fin 3 → Λ) → ℝ)
    (heq : ∀ x : Fin 3 → Λ, (𝔼 e : StartLetters, G (x ∘ e)) = F (v ∘ x))
    (hstat : ∀ t : Fin 3 ↪ P, (𝔼 p : P ≃ Λ, F (fun i => v (p (t i)))) = m ∧
      (𝔼 p : P ≃ Λ, (F (fun i => v (p (t i))))^2) ≤ B/d)
    (s : ∀ n : Fin (⌊l+l⌋₊+1), Fin n.val × Fin 3 ↪ P) :
    (∑ n, resetCountMass l n*(𝔼 p : P ≃ Λ,
      (d/l*(∑ i, F (fun j => v (p (s n (i,j)))))-d*m)^2)) ≤
      (291/c)*B := by
  let N := Fintype.card Λ
  let V := B/d
  let q := 3*((N:ℝ)-2)/((N-3).choose 3:ℝ)
  have hl₀ : 0 < l := (mul_pos hc₀ hd).trans_le hl
  have hcard : Fintype.card P = N := Fintype.card_congr (Classical.choice inferInstance : P ≃ Λ)
  have hNL : l ≤ N := by
    have he := Fintype.card_le_of_embedding (s (Fin.last ⌊l+l⌋₊))
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fin.val_last,hcard] at he
    have hh : (⌊l+l⌋₊:ℝ) ≤ N := by exact_mod_cast (show ⌊l+l⌋₊ ≤ N by omega)
    have h₁ : 6 ≤ (N:ℝ) := by exact_mod_cast hN
    linarith [Nat.lt_floor_add_one (l+l)]
  obtain ⟨a⟩ : Nonempty (Fin 3 ↪ P) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin,hcard]; unfold N; omega)
  have ha := hstat a
  have hm : (m)^2 ≤ V := by
    rw [← ha.1]
    exact (average_square_bound _).trans ha.2
  have hq : 0 ≤ q := by
    have h : 2 ≤ (N:ℝ) := by exact_mod_cast (show 2 ≤ N by unfold N; omega)
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h)) (by positivity)
  have hV : 0 ≤ V := by unfold V; positivity
  have h₁ : l*q ≤ 72 := (mul_le_mul_of_nonneg_right hNL hq).trans (triple_count_ratio N hN)
  have h₂ := reset_orientation_stat_error v l (d/l) m V hl₀.le hV hN F G heq hstat s
  dsimp only at h₂
  rw [div_mul_cancel₀ _ hl₀.ne'] at h₂
  refine h₂.trans ?_
  calc
    _ ≤ (d/l)^2*(291*l*V) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      change 2*l*V+4*l^2*(q*V)+l*m^2 ≤ _
      nlinarith only [mul_le_mul_of_nonneg_left hm hl₀.le,
        mul_le_mul_of_nonneg_left h₁ (mul_nonneg hl₀.le hV)]
    _ = (d/l)*(291*B) := by unfold V; field_simp
    _ ≤ _ := by
      have hh : d/l ≤ 1/c := (div_le_div_iff₀ hl₀ hc₀).mpr (by linarith)
      exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 291*B)).trans_eq (by ring)

theorem reset_cubic_fourth_order {P Λ : Type*} [Fintype P] [Fintype Λ]
    [DecidableEq P] [DecidableEq Λ] [Nonempty (P ≃ Λ)]
    (v : Λ → ℝ) (τ d l c : ℝ) (hτ : 0 ≤ τ) (hd : 0 < d) (hc₀ : 0 < c) (hl : c*d ≤ l)
    (hv : ∀ i, |v i| ≤ τ) (hc : ∑ i, v i = 0)
    (hn : d * (∑ i, (v i)^2) = (Fintype.card Λ : ℝ)-1) (hN : 6 ≤ Fintype.card Λ)
    (s : ∀ n : Fin (⌊l+l⌋₊+1), Fin n.val × Fin 3 ↪ P) :
    (∑ n, resetCountMass l n*(𝔼 p : P ≃ Λ,
      (d/l*(∑ i, orientationCubic (fun j => v (p (s n (i,j)))))-d*tripleMean v)^2)) ≤
      (9312/c)*τ^4 := by
  have hstat (t : Fin 3 ↪ P) := orientation_cubic_moments t v τ d hτ hd hv hc hn
  exact (reset_stat_scaled_error v d l c (tripleMean v) (32*τ^4) hd hc₀ hl (by positivity)
    hN orientationCubic (fun x => cubicMergeTerm (v (x 0)) (v (x 1)) (v (x 2))) (fun _ => rfl)
    (fun t => ⟨(hstat t).1,(hstat t).2.2⟩) s).trans_eq (by ring)

end WindowMerge
