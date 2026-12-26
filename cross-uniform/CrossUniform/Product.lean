module

public import CrossUniform.Sums

@[expose] public section

open Finset
namespace CrossUniform
open Orders

/-- Cleared local cost inequality with its required strictness.
For the parameter α = a/C the slope here is C(ρ+κα). -/
def LocalCost (H : ℤ → ℚ) (R C : ℚ) : Prop :=
  ∀ a : ℚ, 0 < a → a ≤ C → ∃ σ : ℚ, 0 < σ ∧ ∀ i : ℤ,
    σ * (H i - a) ≤ R^i*C^2 - a*(R^i*H (-i)) ∧
    (σ * (H i - a) = R^i*C^2 - a*(R^i*H (-i)) → a = C ∧ -1 ≤ i ∧ i ≤ 1)

variable {M N : ℕ} {A B C R : ℚ} {H : ℤ → ℚ} {I : Code M → Code N → ℤ}

theorem mean_pos {f : Code M → ℚ} (h : ∀ i, 0 < f i) : 0 < mean M f := by
  apply div_pos _ (space_pos _)
  apply sum_pos (fun i _ => h i)
  exact card_pos.mp (by rw [space_size];exact Nat.factorial_pos _)

theorem joint_left (a : ℚ) (f : Code M → Code N → ℚ) :
    joint M N (fun i j => a*f i j) = a * joint M N f := by simp only [joint,mean_mul]

theorem cost_average (cost : LocalCost H R C) (hr : 0 < R) (hc : 0 < C)
    (ha : 0 < A) (hab : A ≤ B) (hA : joint M N (fun o p => H (I o p)) = A)
    (hB : B * joint M N (fun o p => R^(I o p)) ≤
        joint M N (fun o p => R^(I o p)*H (-(I o p)))) :
    A*B ≤ C^2 ∧ (A*B = C^2 → A = C ∧ B = C ∧
      B * joint M N (fun o p => R^(I o p)) =
        joint M N (fun o p => R^(I o p)*H (-(I o p))) ∧
      ∀ o ∈ space M, ∀ p ∈ space N, -1 ≤ I o p ∧ I o p ≤ 1) := by
  let a := min C A
  have hp : 0 < a := lt_min hc ha
  have hle : a ≤ A := min_le_right _ _
  obtain ⟨σ,hs,h⟩ := cost a hp (min_le_left _ _)
  let z (o : Code M) (p : Code N) := R^(I o p)
  let Z := joint M N z
  let Y := joint M N (fun o p => z o p*H (-(I o p)))
  have hz : 0 < Z := mean_pos fun _ => mean_pos fun _ => zpow_pos hr _
  let f (o : Code M) (p : Code N) := σ*(H (I o p)-a)
  let g (o : Code M) (p : Code N) := z o p*C^2-a*(z o p*H (-(I o p)))
  have hfg (o : Code M) (_ : o ∈ space M) (p : Code N) (_ : p ∈ space N) :
      f o p ≤ g o p := (h _).1
  have hf : joint M N f = σ*(A-a) := by
    unfold f
    rw [joint_left,joint_sub,hA]
    simp only [joint,mean_const]
  have hg : joint M N g = Z*C^2 - a*Y := by
    unfold g
    rw [joint_sub,joint_scale,joint_left]
  have hav : joint M N f ≤ joint M N g := mean_le fun o ho => mean_le (hfg o ho)
  have hpos : 0 ≤ joint M N f := (mul_nonneg hs.le (sub_nonneg.mpr hle)).trans hf.ge
  change B * Z ≤ Y at hB
  have hbound : a*B ≤ C^2 := by
    apply le_of_mul_le_mul_right _ hz
    linarith only [hpos,hav,hg,mul_le_mul_of_nonneg_left hB hp.le]
  have haC : A ≤ C := by
    by_contra! he
    have eq : a = C := min_eq_left he.le
    rw [eq,sq] at hbound
    exact he.not_ge (hab.trans (le_of_mul_le_mul_left hbound hc))
  have eq : a = A := min_eq_right haC
  refine ⟨eq ▸ hbound,fun he => ?_⟩
  have he' : a*B = C^2 := by rwa [eq]
  have hzero : joint M N g ≤ 0 := by
    linarith only [hg,mul_le_mul_of_nonneg_left hB hp.le,congrArg (fun x => x*Z) he']
  have heq := le_antisymm hav (hzero.trans hpos)
  have tight (o) (ho : o ∈ space M) (p) (hp : p ∈ space N) :=
    (h (I o p)).2 (mean_eq (hfg o ho) (mean_eq (fun i hi => mean_le (hfg i hi)) heq o ho) p hp)
  obtain ⟨o,ho⟩ := card_pos.mp (show 0 < (space M).card by rw [space_size];exact Nat.factorial_pos _)
  obtain ⟨p,hp'⟩ := card_pos.mp (show 0 < (space N).card by rw [space_size];exact Nat.factorial_pos _)
  have ea := eq.symm.trans (tight o ho p hp').1
  have eb : B = C := mul_left_cancel₀ hc.ne' (by rw [← ea,he,ea,sq])
  refine ⟨ea,eb,le_antisymm hB ?_,fun i hi j hj => (tight i hi j hj).2⟩
  apply le_of_mul_le_mul_left _ hp
  linarith only [hg,hpos,hav,congrArg (fun x => x*Z) he']

end CrossUniform
