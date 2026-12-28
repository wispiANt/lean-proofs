module

public import Mathlib.Tactic.Positivity
public import Joined.WindowMerge.FixedCountForward
public import Joined.WindowMerge.ResetSecondMoment

@[expose] public section

open scoped BigOperators
namespace WindowMerge

noncomputable section

variable {K : ℕ} {I O α : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    [Fintype α] [DecidableEq α] [Nonempty (PoolPositions K I O ≃ α)]

/-- After averaging over the reset-Poisson marks, the forward squared error
is controlled by the mark variance, the variance of the conditional mean,
and the variance of the reset mark count. -/
theorem poisson_forward_energy (v g : α → ℝ) (s d l τ : ℝ)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (hl : 0 < l) (hτ : 0 ≤ τ)
    (hclip : 2*(s*d/l)*τ ≤ 1) (hK : ⌊l+l⌋₊ ≤ K)
    (hv : ∀ x, |v x| ≤ τ) (hg : ∑ i, g i = 0) (hN : 4 ≤ Fintype.card α) :
    let c := s*d/l
    let N := (Fintype.card α : ℝ)
    let κ := d*(∑ i, v i*g i)/(N-1)
    let Q := (∑ i, (g i)^2)/(N-1)
    (∑ n : Fin (⌊l+l⌋₊+1), resetCountMass l n *
      forwardPoolEnergy (I := I) (O := O) (slotSet K (Finset.range n.val)) v g c (s*κ)) ≤
      4*l*(4*c*τ+6*c^2*τ^2)*Q + 2*(s*κ)^2/l := by
  intro c N κ Q
  let μ := 2*(∑ i, v i*g i)/(N-1)
  let F (n : Fin (⌊l+l⌋₊+1)) :=
    forwardPoolEnergy (I := I) (O := O) (slotSet K (Finset.range n.val)) v g c (s*κ)
  let A := 4*l*(4*c*τ+6*c^2*τ^2)*Q
  let B := 2*(s*κ/l)^2
  have hc : 0 ≤ c := div_nonneg (mul_nonneg hs hd) hl.le
  have hn : 4 ≤ N := by dsimp [N]; exact_mod_cast hN
  have hQ : 0 ≤ Q :=
    div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (g i)) (by linarith)
  have hF (n : Fin (⌊l+l⌋₊+1)) :
      F n ≤ A+B*((n.val : ℝ)-l)^2 := by
    let S := slotSet K (Finset.range n.val)
    have hncap : n.val ≤ ⌊l+l⌋₊ := Nat.le_of_lt_succ n.isLt
    have hnK : n.val ≤ K := hncap.trans hK
    have hnreal : (n.val : ℝ) ≤ 2*l := by
      rw [two_mul, ← Nat.le_floor_iff (add_nonneg hl.le hl.le)]
      exact hncap
    have hS : S.card = n.val := by
      rw [← Finset.card_map (f := ⟨Fin.val, Fin.val_injective⟩),
        show S.map ⟨Fin.val, Fin.val_injective⟩ = Finset.range n.val from
          slotSet_map (Finset.range_subset_range.mpr hnK), Finset.card_range]
    have h := fixed_count_forward_mean_square (I := I) (O := O) S v g c τ hc hτ hclip hv hg hN
    have he : c*S.card*μ/2-s*κ = (s*κ/l)*((n.val : ℝ)-l) := by
      rw [hS]
      dsimp only [c, μ, κ]
      have h0 : N-1 ≠ 0 := by linarith
      field_simp [hl.ne', h0]
    calc
      F n ≤ 2*forwardPoolEnergy (I := I) (O := O) S v g c (c*S.card*μ/2) +
        2*(c*S.card*μ/2-s*κ)^2 := forward_pool_energy_recenter S v g c _ _
      _ ≤ 2*((4*c*τ+6*c^2*τ^2)*S.card*Q)+2*(c*S.card*μ/2-s*κ)^2 :=
        add_le_add_left (mul_le_mul_of_nonneg_left h (by norm_num)) _
      _ ≤ 2*((4*c*τ+6*c^2*τ^2)*(2*l)*Q)+2*(c*S.card*μ/2-s*κ)^2 := by
        have hcoeff : 0 ≤ 4*c*τ+6*c^2*τ^2 := by positivity
        exact add_le_add_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (by simpa only [hS] using hnreal) hcoeff) hQ) (by norm_num)) _
      _ = _ := by rw [he]; unfold A B; ring
  change (∑ n, resetCountMass l n*F n) ≤ A+2*(s*κ)^2/l
  refine (reset_count_average_quadratic l A B hl.le (by positivity) F hF).trans_eq ?_
  dsimp only [B]
  field_simp [hl.ne']

end
end WindowMerge
