module
public import AsymmetricCovering.StreamBoth
public import AsymmetricCovering.ThinProduct
set_option synthInstance.maxSize 4096

/-! Marginals of the finite color seed and the experiment producing tables. -/
@[expose] public section
namespace AsymmetricCovering.Stream
open Finset Geometry Geometry.Tower Cells
open scoped Classical
noncomputable section
variable {F I K U Ω : Type} [Field F] [Field I] [Field K] [DecidableEq I] [Fintype I]
  [Fintype Iˣ] [Fintype Fˣ] [Fintype U] [Fintype K] [Fintype Ω]
variable {W W₀ : Finset K} {s₀ s₁ : ℕ} {p β ρ ξ Q τ : ℝ}

def inner (p ρ : ℝ) (z : Seed I U W W₀ s₀ s₁) :=
  internal (First.law (fun _ => trial p) (trial (1-ρ))) z

omit [Field K] in
theorem factor (p ρ : ℝ) (q : Ω → ℝ) (f : Model I U Ω W W₀ s₀ s₁ → ℝ) :
    (∑ z, pmf p ρ q z * f z) = ∑ x, inner p ρ x * ∑ y, q y * f (x,y) := by
  rw [Fintype.sum_prod_type]
  simp only [pmf,joint,inner,mul_assoc,mul_sum]

namespace Facts
variable {T : Tower F I K} {q : Ω → ℝ} {g : Ω → Exclusions F I K U}
  (h : Facts T W W₀ s₀ s₁ p ρ ξ Q q g)
  (hs : ∑ x, q x = 1)

include hs in
omit [Field K] in
theorem internal_expect (f : Seed I U W W₀ s₀ s₁ → ℝ) :
    (∑ z : Model I U Ω W W₀ s₀ s₁, pmf p ρ q z * f z.1) =
      ∑ x, inner p ρ x * f x := by
  rw [factor p ρ q (fun z : Model I U Ω W W₀ s₀ s₁ => f z.1)]
  simp only [← sum_mul,hs,one_mul]

include h hs in
theorem inner_nonneg (x : Seed I U W W₀ s₀ s₁) : 0 ≤ inner p ρ x := by
  have hu : 0 ≤ ∑ y, inner p ρ x * q y := sum_nonneg fun y _ => h.nonneg (x,y)
  rwa [← mul_sum,hs,mul_one] at hu

include h hs in
theorem inner_sum : (∑ x : Seed I U W W₀ s₀ s₁, inner p ρ x) = 1 := by
  have he := internal_expect (p := p) (ρ := ρ) hs (fun _ : Seed I U W W₀ s₀ s₁ => (1:ℝ))
  simp only [mul_one] at he
  exact he.symm.trans h.total

include h hs in
theorem inner_queries (v : Nodes F I K U (Choice I W)) :
    (∑ x : Seed I U W W₀ s₀ s₁, inner p ρ x * (request T x v).card) ≤ Q := by
  exact (internal_expect hs (fun x : Seed I U W W₀ s₀ s₁ =>
    ((request T x v).card : ℝ))).symm.le.trans (h.queries v)

include h hs in
theorem all_queries {Y : Type} [Fintype Y] (v : Y → Nodes F I K U (Choice I W)) :
    (∑ x : Seed I U W W₀ s₀ s₁, inner p ρ x *
      ∑ y, ((request T x (v y)).card:ℝ)) ≤ Fintype.card Y * Q := by
  simp only [mul_sum]
  rw [sum_comm]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum
    (s := univ) (fun y _ => h.inner_queries hs (v y))

include h hs in
theorem external_expect (f : Ω → ℝ) :
    (∑ z : Model I U Ω W W₀ s₀ s₁, pmf p ρ q z * f z.2) = ∑ y, q y * f y := by
  rw [factor p ρ q (fun z : Model I U Ω W W₀ s₀ s₁ => f z.2)]
  dsimp only
  rw [← sum_mul,h.inner_sum hs,one_mul]

end Facts
end
end AsymmetricCovering.Stream
