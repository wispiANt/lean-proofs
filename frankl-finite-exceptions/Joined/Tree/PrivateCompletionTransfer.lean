module

public import Joined.Tree.PrivateProductFramePairLaw
public import Joined.Tree.PrivateReshuffleCutoff

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- Indicator of inequality, used to compare different continuations
of the same ordered central rows. -/
noncomputable def cutoffMismatch (a b : ℤ) : ℝ := if a ≠ b then 1 else 0

theorem cutoff_mismatch_triangle (a b c : ℤ) :
    cutoffMismatch a c ≤ cutoffMismatch a b+cutoffMismatch b c := by
  by_cases h₁ : a = b
  · subst b
    simp [cutoffMismatch]
  by_cases h₂ : b = c
  · subst c
    simp [cutoffMismatch]
  have h₄ : c ≠ b := Ne.symm h₂
  by_cases h₃ : a = c <;> norm_num [cutoffMismatch,h₁,h₂,h₃,h₄]

private theorem mismatch_add_bound (a b c d : ℤ) :
    cutoffMismatch (a+b) (c+d) ≤ cutoffMismatch a c + cutoffMismatch b d := by
  by_cases h₁ : a = c
  · subst c
    by_cases h₂ : b = d
    · subst d
      simp [cutoffMismatch]
    by_cases h₃ : a+b = a+d <;> norm_num [cutoffMismatch,h₂,h₃]
  by_cases h₂ : b = d <;> by_cases h₃ : a+b = c+d <;> norm_num [cutoffMismatch,h₁,h₂,h₃]

set_option maxHeartbeats 550000 in
/-- Independent unread-order replacements in both trials add only
their marginal cutoff disagreement costs. The central-union
reshuffle is kept in the exact original coupling. -/
theorem private_completion_transfer {G : Type*} [Group G] [Fintype G]
    (R S T : Finset G) (hR : R.Nonempty) (hS : S.Nonempty) (hT : T.Nonempty)
    (X Y : G → ℤ) (e₁ e₂ : ℝ)
    (hX : ∀ s ∈ S, (𝔼 p : G, cutoffMismatch (X p) (X (p*s))) ≤ e₁)
    (hY : ∀ t ∈ T, (𝔼 p : G, cutoffMismatch (Y p) (Y (p*t))) ≤ e₂) :
    (𝔼 p : G, 𝔼 r ∈ R, 𝔼 s ∈ S, 𝔼 t ∈ T, 𝔼 s' ∈ S, 𝔼 t' ∈ T,
      cutoffMismatch (X (p*s)+Y (p*t)) (X (p*r*s')+Y (p*r*t'))) ≤
      (𝔼 p : G, 𝔼 r ∈ R, cutoffMismatch (X p+Y p) (X (p*r)+Y (p*r)))+2*(e₁+e₂) := by
  classical
  let W (p : G) := X p+Y p
  let F (p r s t s' t' : G) :=
    cutoffMismatch (X (p*s)+Y (p*t)) (X (p*r*s')+Y (p*r*t'))
  have hpoint (p r s t s' t' : G) : F p r s t s' t' ≤
      cutoffMismatch (W p) (W (p*r))+
        (cutoffMismatch (X p) (X (p*s))+cutoffMismatch (Y p) (Y (p*t)))+
        (cutoffMismatch (X (p*r)) (X (p*r*s'))+cutoffMismatch (Y (p*r)) (Y (p*r*t'))) := by
    have hcomm (a b : ℤ) : cutoffMismatch a b = cutoffMismatch b a := by
      unfold cutoffMismatch
      by_cases h : a = b
      · simp [h]
      · simp [h,Ne.symm h]
    have h₁ := cutoff_mismatch_triangle (X (p*s)+Y (p*t)) (W p) (X (p*r*s')+Y (p*r*t'))
    rw [hcomm (X (p*s)+Y (p*t)) (W p)] at h₁
    have h₂ := cutoff_mismatch_triangle (W p) (W (p*r)) (X (p*r*s')+Y (p*r*t'))
    have h₃ := mismatch_add_bound (X p) (Y p) (X (p*s)) (Y (p*t))
    have h₄ := mismatch_add_bound (X (p*r)) (Y (p*r)) (X (p*r*s')) (Y (p*r*t'))
    change F p r s t s' t' ≤ _
    dsimp only [F,W] at *
    linarith only [h₁,h₂,h₃,h₄]
  have havg (φ : G → G → ℝ) (E : Finset G) (hE : E.Nonempty)
      (e : ℝ) (h : ∀ q ∈ E, (𝔼 p : G, φ p q) ≤ e) :
      (𝔼 p : G, 𝔼 q ∈ E, φ p q) ≤ e := by
    rw [expect_comm,← expect_const hE e]
    exact expect_le_expect h
  have havg' (φ : G → G → ℝ) (E : Finset G) (hE : E.Nonempty)
      (e : ℝ) (h : ∀ q ∈ E, (𝔼 p : G, φ p q) ≤ e) :
      (𝔼 p : G, 𝔼 r ∈ R, 𝔼 q ∈ E, φ (p*r) q) ≤ e := by
    rw [expect_comm,← expect_const hR e]
    refine expect_le_expect fun r _ => ?_
    have he := Fintype.expect_equiv (Equiv.mulRight r)
      (fun p => 𝔼 q ∈ E, φ (p*r) q) (fun p => 𝔼 q ∈ E, φ p q) (fun _ => rfl)
    exact he.trans_le (havg φ E hE e h)
  refine (expect_le_expect fun p _ => expect_le_expect fun r _ => expect_le_expect fun s _ =>
    expect_le_expect fun t _ => expect_le_expect fun s' _ => expect_le_expect fun t' _ =>
      hpoint p r s t s' t').trans ?_
  simp only [expect_add_distrib,expect_const hS,expect_const hT,expect_const hR]
  have hp := havg (fun p s => cutoffMismatch (X p) (X (p*s))) S hS e₁ hX
  have hq := havg (fun p t => cutoffMismatch (Y p) (Y (p*t))) T hT e₂ hY
  have hp' := havg' (fun p s => cutoffMismatch (X p) (X (p*s))) S hS e₁ hX
  have hq' := havg' (fun p t => cutoffMismatch (Y p) (Y (p*t))) T hT e₂ hY
  linarith only [hp,hq,hp',hq']

end WindowTree
