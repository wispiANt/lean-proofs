module
public import AsymmetricCovering.ProposalStates
public import AsymmetricCovering.StreamModel
public import AsymmetricCovering.BudgetLoss
import Mathlib.Tactic.Ring
set_option synthInstance.maxSize 4096

/-! First and second assignment losses with a shared seed. -/
@[expose] public section
namespace AsymmetricCovering.Stream
open Finset Geometry Geometry.Tower
open scoped Classical
noncomputable section
variable {F I K U Ω : Type} [Field F] [Field I] [Field K] [DecidableEq I] [Fintype I]
  [Fintype Iˣ] [Fintype Fˣ] [Fintype U] [Fintype K] [Fintype Ω]
variable (T : Tower F I K) {W W₀ : Finset K} {s₀ s₁ : ℕ}
  {p ρ ξ Q : ℝ} {q : Ω → ℝ} {g : Ω → Exclusions F I K U}

def rejects₀ (j : I) (x : Seed I U W W₀ s₀ s₁) : Finset (State I K U) :=
  T.firstReject W₀ W j U x.1 (List.ofFn x.2.1)

def rejects₁ (x : Seed I U W W₀ s₀ s₁) (B : Exclusions F I K U) : Finset (State I K U) :=
  T.secondReject W (asDraw x.1 B) (List.ofFn x.2.2)

omit [Fintype Fˣ] in
theorem first_mean [Nonempty U] (hw : W.Nonempty)
    (hs : ∑ y, q y = 1) (p ρ : ℝ) (s₀ s₁ : ℕ)
    (f : First.Draw I K → Hist₀ I W₀ → ℝ) :
    ∑ z : Model I U Ω W W₀ s₀ s₁, pmf p ρ q z * f z.1.1 (List.ofFn z.1.2.1) =
      ∑ x, First.law (fun _ => trial p) (trial (1-ρ)) x *
        Board.mean univ (s₀*Fintype.card (First.Pt I K)) (f x) := by
  let _ : Nonempty W := hw.to_subtype
  let _ : Nonempty (E₁ I U W) := ⟨Sum.inl (Classical.arbitrary _)⟩
  have h := first_expect (E₀ I W₀) (E₁ I U W)
    (s₀*Fintype.card (First.Pt I K)) (s₁*Fintype.card (Point I K U))
    (First.law (fun _ => trial p) (trial (1-ρ))) q (fun x _ => f x)
  simp only [← sum_mul,hs,one_mul] at h
  exact h

theorem first_bound [Nonempty U] (j : I) (hw : W.Nonempty)
    (hs : ∑ y, q y = 1) (hp : p ∈ Set.Icc (0:ℝ) 1) (hl : 1-ρ ∈ Set.Icc (0:ℝ) 1)
    (h : Facts T W W₀ s₀ s₁ p ρ ξ Q q g) :
    ∑ z : Model I U Ω W W₀ s₀ s₁, pmf p ρ q z * ((rejects₀ T j z.1).card:ℝ) ≤
      Fintype.card (State I K U) * (ξ + Fintype.card Fˣ*p +
        Fintype.card (Dir F I)*p*(1-(W.card:ℝ)/Fintype.card K)) := by
  have hc := first_mean (U := U) hw hs p ρ s₀ s₁ (fun x =>
    (First.offers T.frame W₀ x).unmatched (First.live T.frame W₀ x) (fun _ => ()))
  apply le_trans (first_mean (U := U) hw hs p ρ s₀ s₁
    (fun x es => ((T.firstReject W₀ W j U x es).card:ℝ))).le
  exact T.first_reject_bound W₀ W j U s₀ p (1-ρ) ξ hp hl (hc.symm.le.trans h.first)

theorem second_bound_states (h : Facts T W W₀ s₀ s₁ p ρ ξ Q q g) :
    ∑ z : Model I U Ω W W₀ s₀ s₁, pmf p ρ q z * ((rejects₁ T z.1 (g z.2)).card:ℝ) ≤
      Fintype.card (State I K U) * ξ := by
  refine le_trans ?_ (h.second.trans (le_of_eq ?_))
  · apply sum_le_sum
    intro z _
    exact mul_le_mul_of_nonneg_left
      (T.second_reject_count W (asDraw z.1.1 (g z.2)) (List.ofFn z.1.2.2)) (h.nonneg z)
  · simp only [Point,State,Fintype.card_prod,Nat.cast_mul]
    ring

/-- The action index can use either ordering of the long coordinates.
The translation and incoming row are deterministic for each action. -/
theorem discarded_arrivals [Nonempty U] {A : Type} [Fintype A] [DecidableEq A]
    (hw : W.Nonempty) (hs : ∑ y, q y = 1)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hl : 1-ρ ∈ Set.Icc (0:ℝ) 1)
    (h : Facts T W W₀ s₀ s₁ p ρ ξ Q q g)
    (P : Model I U Ω W W₀ s₀ s₁ → Finset A)
    (R : Model I U Ω W W₀ s₀ s₁ → State I K U → Finset A)
    (shift : A → Equiv.Perm (State I K U)) (row : A → I)
    (hr : ∀ z x a, a ∈ P z →
      T.keeps W₀ W z.1.1 (List.ofFn z.1.2.1) (List.ofFn z.1.2.2) (shift a x) (g z.2) (row a) →
      a ∈ R z x) :
    ∑ z : Model I U Ω W W₀ s₀ s₁, pmf p ρ q z * ∑ x, ((P z \ R z x).card:ℝ) ≤
      Fintype.card (State I K U) * (Fintype.card A:ℝ) * (ξ + Fintype.card Fˣ*p +
        Fintype.card (Dir F I)*p*(1-(W.card:ℝ)/Fintype.card K) + ξ) := by
  refine Labeling.discard_sum _ h.nonneg P R shift (fun z a => rejects₀ T (row a) z.1)
    (fun z _ => rejects₁ T z.1 (g z.2)) _ ξ ?_ (fun a => first_bound T (row a) hw hs hp hl h)
    (fun _ => second_bound_states T h)
  intro z x a ha hn
  exact T.reject_cover W₀ W (row a) z.1.1 (List.ofFn z.1.2.1) (List.ofFn z.1.2.2)
    (g z.2) (shift a x) (fun he => hn (hr z x a ha he))

end
end AsymmetricCovering.Stream
