module

public import Joined.WindowMerge.MergeCoefficientConditional
public import Joined.WindowMerge.OrderedCubicCovariance

@[expose] public section

open Finset
open scoped BigOperators
namespace WindowMerge

theorem reset_orientation_stat_error {P Λ : Type*} [Fintype P] [Fintype Λ]
    [DecidableEq P] [DecidableEq Λ] [Nonempty (P ≃ Λ)]
    (v : Λ → ℝ) (l κ m V : ℝ) (hl : 0 ≤ l) (hV : 0 ≤ V) (hN : 6 ≤ Fintype.card Λ)
    (F : (Fin 3 → ℝ) → ℝ) (G : (Fin 3 → Λ) → ℝ)
    (heq : ∀ x : Fin 3 → Λ, (𝔼 e : StartLetters, G (x ∘ e)) = F (v ∘ x))
    (hstat : ∀ t : Fin 3 ↪ P, (𝔼 p : P ≃ Λ, F (fun i => v (p (t i)))) = m ∧
      (𝔼 p : P ≃ Λ, (F (fun i => v (p (t i))))^2) ≤ V)
    (s : ∀ n : Fin (⌊l+l⌋₊+1), Fin n.val × Fin 3 ↪ P) :
    let C := (3*((Fintype.card Λ:ℝ)-2)/((Fintype.card Λ-3).choose 3:ℝ))*V
    (∑ n, resetCountMass l n*(𝔼 p : P ≃ Λ,
      (κ*(∑ i, F (fun j => v (p (s n (i,j)))))-κ*l*m)^2)) ≤
      κ^2*(2*l*V+4*l^2*C+l*(m)^2) := by
  intro C
  have hN' : 2 ≤ (Fintype.card Λ : ℝ) := by exact_mod_cast (show 2 ≤ Fintype.card Λ by omega)
  have hq : 0 ≤ 3*((Fintype.card Λ:ℝ)-2)/((Fintype.card Λ-3).choose 3:ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hN')) (by positivity)
  refine reset_merge_coefficient_variance l κ (m) V C hl hV
    (mul_nonneg hq hV) _ ?_
  intro n
  let w : (P ≃ Λ) → ℝ := fun _ => (Fintype.card (P ≃ Λ) : ℝ)⁻¹
  let a (i : Fin n.val) : Fin 3 ↪ P := ⟨fun j => s n (i,j),fun _ _ h =>
    congrArg Prod.snd ((s n).injective h)⟩
  let H (i : Fin n.val) (p : P ≃ Λ) := F (fun j => v (p (a i j)))
  have hu (F : (P ≃ Λ) → ℝ) : (∑ p, w p * F p) = 𝔼 p, F p := by
    rw [Fintype.expect_eq_sum_div_card,div_eq_inv_mul,mul_sum]
  have hw : ∑ p, w p = 1 := by simpa using hu (fun _ => 1)
  have hm (i) : (𝔼 p, H i p) = m :=
    (hstat (a i)).1
  have hs (i) : (𝔼 p, (H i p-m)^2) ≤ V :=
    (centered_average_square (H i) (m) (hm i)).trans
      (hstat (a i)).2
  change (𝔼 p, (κ*(∑ i, H i p)-κ*l*m)^2) ≤ _
  rw [← hu]
  refine conditional_cubic_coefficient_second_moment w n.val H κ l (m) V C
    (fun _ => by unfold w; positivity) hw (fun i => (hu (H i)).trans (hm i))
    (fun i => by rw [hu]; exact hs i) ?_
  intro i j hij
  have hst (x y) : a i x ≠ a j y := fun h => hij (congrArg Prod.fst ((s n).injective h))
  simp_rw [mul_assoc,hu]
  exact (orientation_stat_covariance (a i) (a j) hst v hN F m G heq (hm i)).trans
    (mul_le_mul_of_nonneg_left (hs i) hq)

theorem reset_orientation_cubic_error {P Λ : Type*} [Fintype P] [Fintype Λ]
    [DecidableEq P] [DecidableEq Λ] [Nonempty (P ≃ Λ)]
    (v : Λ → ℝ) (τ d l κ : ℝ) (hτ : 0 ≤ τ) (hd : 0 < d) (hl : 0 ≤ l)
    (hv : ∀ i, |v i| ≤ τ) (hc : ∑ i, v i = 0)
    (hn : d * (∑ i, (v i)^2) = (Fintype.card Λ : ℝ)-1) (hN : 6 ≤ Fintype.card Λ)
    (s : ∀ n : Fin (⌊l+l⌋₊+1), Fin n.val × Fin 3 ↪ P) :
    let V := 32*τ^4/d
    let C := (3*((Fintype.card Λ:ℝ)-2)/((Fintype.card Λ-3).choose 3:ℝ))*V
    (∑ n, resetCountMass l n*(𝔼 p : P ≃ Λ,
      (κ*(∑ i, orientationCubic (fun j => v (p (s n (i,j)))))-κ*l*tripleMean v)^2)) ≤
      κ^2*(2*l*V+4*l^2*C+l*(tripleMean v)^2) := by
  refine reset_orientation_stat_error v l κ (tripleMean v) (32*τ^4/d) hl (by positivity)
    hN orientationCubic (fun x => cubicMergeTerm (v (x 0)) (v (x 1)) (v (x 2))) (fun _ => rfl) ?_ s
  intro t
  have h := orientation_cubic_moments t v τ d hτ hd hv hc hn
  exact ⟨h.1,h.2.2⟩

end WindowMerge
