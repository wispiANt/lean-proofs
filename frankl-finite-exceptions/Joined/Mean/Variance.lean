module

public import Joined.Mean.DeltaMoment
public import Joined.Mean.FreeRow
public import Joined.NodeVariance

@[expose] public section

/-! The variance `v` of the free labels of a design against `v₀ = (1-1/r)S²/P²` (33.2).
The difference is nonnegative and its mean over the designs is `O(U/P²)`, with `U` the
number of `GroupBounds`. The removed squares and the recentring are the two parts. -/

open Finset Window WindowTree Window.Pairs
open scoped BigOperators Pointwise

namespace WindowMean

/-- Centering removes the square of the sum. -/
theorem sum_centered_sq {k n : ℕ} (s : Fin k ↪ Fin n) (c : Fin n → ℝ) :
    ∑ x, nodeCentered s c x^2 = (∑ x ∈ univ.map s, c x^2) - (∑ x ∈ univ.map s, c x)^2/k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk' : (k:ℝ) ≠ 0 := by positivity
  unfold nodeCentered labelAverage
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,sum_map,
    nsmul_eq_mul,card_univ,Fintype.card_fin,Function.comp]
  field_simp
  ring

variable {a : Parameters} {b : Split a}

/-- One side of the split: the sum of squares lost on the free labels. -/
theorem free_squares {n k : ℕ} (π : Equiv.Perm (Fin n)) (φ : Fin n ↪ Fin a.n) (Y : Row n)
    (s : Fin k ↪ Fin a.n) (hs : univ.map s = (π • Yᶜ).map φ) (c : Fin a.n → ℝ)
    (h : ∑ x ∈ univ.map φ, c x = 0) :
    ∑ x, nodeCentered s c x^2 = (∑ x ∈ univ.map φ, c x^2) - (∑ y ∈ Y, c (φ (π y))^2) -
      (∑ y ∈ Y, c (φ (π y)))^2/k := by
  rw [sum_centered_sq,hs,sum_free π φ Y c h,neg_sq,sum_coe_sort Y fun y => c (φ (π y))]
  congr 1
  have h₁ : ∑ x ∈ (π • Y)ᶜ.map φ, c x^2 = ∑ x ∈ (π • Yᶜ).map φ, c x^2 := by
    rw [show (π • Y)ᶜ = π • Yᶜ by
      rw [compl_eq_univ_sdiff,compl_eq_univ_sdiff,smul_finset_sdiff,smul_finset_univ]]
  have h₂ : ∑ x ∈ π • Y, c (φ x)^2 = ∑ y ∈ Y, c (φ (π y))^2 := by
    rw [← image_smul]; exact sum_image fun x _ y _ h => π.injective h
  rw [← h₁,sum_map,sum_map,← sum_add_sum_compl (π • Y) fun x => c (φ x)^2,h₂]
  ring

/-- The variance of all labels. -/
noncomputable def fullVariance (a : Parameters) (S P : ℝ) : ℝ := (1-1/a.r)*S^2/P^2

/-- The number of squares which the free labels of one outcome miss, over `P²r/(1-1/r)`. -/
theorem variance_gap (D : Design b) (X : Parts b) (c : Fin a.n → ℝ) (S P : ℝ) (hr : 1 ≤ a.r)
    (hP : 0 < P) (hin : ∑ x ∈ initialSegment a.n b.m, c x = 0)
    (hout : ∑ x ∈ (initialSegment a.n b.m)ᶜ, c x = 0) (hs : ∑ x, c x^2 = a.r*S^2)
    (x : D.Outcome) (σ : Fin (D.Aᶜ.card) ↪ Fin a.n)
    (τ : Fin ((univ.map D.label)ᶜ.card) ↪ Fin a.n)
    (hσ : univ.map σ = (x.1 • D.Aᶜ).map X.φ)
    (hτ : univ.map τ = (x.2 • (univ.map D.label)ᶜ).map X.ψ) :
    fullVariance a S P - (nodeVariance σ τ c a.r P:ℝ) = (1-1/a.r)/(a.r*P^2)*
      ((∑ y ∈ D.A, c (X.φ (x.1 y))^2) + (∑ y ∈ D.A, c (X.φ (x.1 y)))^2/D.Aᶜ.card +
       (∑ y ∈ univ.map D.label, c (X.ψ (x.2 y))^2) +
       (∑ y ∈ univ.map D.label, c (X.ψ (x.2 y)))^2/(univ.map D.label)ᶜ.card) := by
  have hr' : (1:ℝ) ≤ a.r := by exact_mod_cast hr
  have h₀ : 0 ≤ 1-1/(a.r:ℝ) := by
    rw [sub_nonneg,div_le_one (by linarith)]; exact hr'
  have hv : (nodeVariance σ τ c a.r P:ℝ) =
      (1-1/a.r)*((∑ x, nodeCentered σ c x^2)+(∑ y, nodeCentered τ c y^2))/(a.r*P^2) :=
    Real.coe_toNNReal _ (by positivity)
  have hall : (∑ x ∈ univ.map X.φ, c x^2)+(∑ x ∈ univ.map X.ψ, c x^2) = a.r*S^2 := by
    rw [X.map_φ,X.map_ψ,sum_add_sum_compl,hs]
  rw [hv,free_squares x.1 X.φ D.A σ hσ c (X.map_φ ▸ hin),
    free_squares x.2 X.ψ (univ.map D.label) τ hτ c (X.map_ψ ▸ hout),fullVariance]
  have e : S^2 = ((∑ x ∈ univ.map X.φ, c x^2)+(∑ x ∈ univ.map X.ψ, c x^2))/a.r := by
    rw [hall]; field_simp
  rw [e]
  have : (a.r:ℝ) ≠ 0 := by linarith
  generalize ∑ x ∈ univ.map X.φ, c x^2 = p₁
  generalize ∑ x ∈ univ.map X.ψ, c x^2 = p₂
  generalize ∑ y ∈ D.A, c (X.φ (x.1 y))^2 = p₃
  generalize (∑ y ∈ D.A, c (X.φ (x.1 y)))^2/(D.Aᶜ.card:ℝ) = p₄
  generalize ∑ y ∈ univ.map D.label, c (X.ψ (x.2 y))^2 = p₅
  generalize (∑ y ∈ univ.map D.label, c (X.ψ (x.2 y)))^2/((univ.map D.label)ᶜ.card:ℝ) = p₆
  generalize 1-1/(a.r:ℝ) = p₇
  field_simp
  ring

theorem variance_le (D : Design b) (X : Parts b) (c : Fin a.n → ℝ) (S P : ℝ) (hr : 1 ≤ a.r)
    (hP : 0 < P) (hin : ∑ x ∈ initialSegment a.n b.m, c x = 0)
    (hout : ∑ x ∈ (initialSegment a.n b.m)ᶜ, c x = 0) (hs : ∑ x, c x^2 = a.r*S^2)
    (x : D.Outcome) (σ : Fin (D.Aᶜ.card) ↪ Fin a.n)
    (τ : Fin ((univ.map D.label)ᶜ.card) ↪ Fin a.n)
    (hσ : univ.map σ = (x.1 • D.Aᶜ).map X.φ)
    (hτ : univ.map τ = (x.2 • (univ.map D.label)ᶜ).map X.ψ) :
    (nodeVariance σ τ c a.r P:ℝ) ≤ fullVariance a S P := by
  have hr' : (1:ℝ) ≤ a.r := by exact_mod_cast hr
  have h₀ : 0 ≤ 1-1/(a.r:ℝ) := by
    rw [sub_nonneg,div_le_one (by linarith)]; exact hr'
  rw [← sub_nonneg,variance_gap D X c S P hr hP hin hout hs x σ τ hσ hτ]
  have h₁ := sum_nonneg fun y (_ : y ∈ D.A) => sq_nonneg (c (X.φ (x.1 y)))
  have h₂ := sum_nonneg fun y (_ : y ∈ univ.map D.label) => sq_nonneg (c (X.ψ (x.2 y)))
  positivity

/-- **`v` against `v₀`.** The mean of `v₀-v` over the designs is at most `10U/P²`. -/
theorem variance_mean (D : Design b) (X : Parts b) (c : Fin a.n → ℝ) (S P U : ℝ) (hr : 1 ≤ a.r)
    (hP : 0 < P) (hin : ∑ x ∈ initialSegment a.n b.m, c x = 0)
    (hout : ∑ x ∈ (initialSegment a.n b.m)ᶜ, c x = 0) (hs : ∑ x, c x^2 = a.r*S^2)
    (hU : GroupBounds D X c U)
    (h₁ : a.r*b.K ≤ 2*D.Aᶜ.card) (h₂ : a.r*b.g ≤ 2*(univ.map D.label)ᶜ.card)
    (hK : U ≤ b.K) (hg : U ≤ 3*b.g)
    (σ : Equiv.Perm (Fin b.m) → Fin (D.Aᶜ.card) ↪ Fin a.n)
    (τ : Equiv.Perm (Fin b.N) → Fin ((univ.map D.label)ᶜ.card) ↪ Fin a.n)
    (hσ : ∀ π, univ.map (σ π) = (π • D.Aᶜ).map X.φ)
    (hτ : ∀ ρ, univ.map (τ ρ) = (ρ • (univ.map D.label)ᶜ).map X.ψ) :
    ∑ x : D.Outcome, D.mass x*(fullVariance a S P - (nodeVariance (σ x.1) (τ x.2) c a.r P:ℝ)) ≤
      10*U/P^2 := by
  have hr' : (1:ℝ) ≤ a.r := by exact_mod_cast hr
  have hr₀ : (0:ℝ) < a.r := by linarith
  have hU₁ := hU.pos
  have hU₀ : 0 < U := by linarith
  have h₀ : 0 ≤ 1-1/(a.r:ℝ) := by
    rw [sub_nonneg,div_le_one hr₀]; exact hr'
  have frac (q k : ℕ) (w : ℝ) (hw : 0 < w) (hq : U ≤ w*k) (h : a.r*k ≤ 2*q) (Z : ℝ)
      (hZ : Z ≤ (a.r*U)^2) : Z/q ≤ 2*w*(a.r*U) := by
    have hk : (0:ℝ) < k := by
      by_contra hn
      have : (k:ℝ) = 0 := le_antisymm (not_lt.mp hn) (Nat.cast_nonneg _)
      rw [this] at hq; linarith
    have hR : (a.r:ℝ)*k ≤ 2*q := by exact_mod_cast h
    have hq₀ : (0:ℝ) < q := by nlinarith [mul_pos hr₀ hk]
    rw [div_le_iff₀ hq₀]
    have := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (a.r:ℝ)^2*U)
    have := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ w*(a.r*U))
    nlinarith
  have f₁ := frac D.Aᶜ.card b.K 1 one_pos (by linarith) h₁ _ hU.holes
  have f₂ := frac (univ.map D.label)ᶜ.card b.g 3 (by norm_num) hg h₂ _ hU.slots
  set M₁ : D.Outcome → ℝ := fun x => ∑ y ∈ D.A, c (X.φ (x.1 y))^2
  set M₂ : D.Outcome → ℝ := fun x => (∑ y ∈ D.A, c (X.φ (x.1 y)))^2
  set M₃ : D.Outcome → ℝ := fun x => ∑ y ∈ univ.map D.label, c (X.ψ (x.2 y))^2
  set M₄ : D.Outcome → ℝ := fun x => (∑ y ∈ univ.map D.label, c (X.ψ (x.2 y)))^2
  have e : ∑ x : D.Outcome, D.mass x*
      (fullVariance a S P - (nodeVariance (σ x.1) (τ x.2) c a.r P:ℝ)) =
      (1-1/a.r)/(a.r*P^2)*((∑ x, D.mass x*M₁ x)+(∑ x, D.mass x*M₂ x)/D.Aᶜ.card+
        (∑ x, D.mass x*M₃ x)+(∑ x, D.mass x*M₄ x)/(univ.map D.label)ᶜ.card) := by
    rw [sum_div,sum_div,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [variance_gap D X c S P hr hP hin hout hs x _ _ (hσ _) (hτ _)]
    simp only [M₁,M₂,M₃,M₄]
    ring
  rw [e]
  have hsum : (∑ x, D.mass x*M₁ x)+(∑ x, D.mass x*M₂ x)/D.Aᶜ.card+
      (∑ x, D.mass x*M₃ x)+(∑ x, D.mass x*M₄ x)/(univ.map D.label)ᶜ.card ≤ 10*(a.r*U) := by
    linarith [hU.holes_sq,hU.slots_sq]
  calc _ ≤ (1-1/a.r)/(a.r*P^2)*(10*(a.r*U)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1-1/a.r)*(10*U/P^2) := by field_simp
    _ ≤ 1*(10*U/P^2) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith [show 0 ≤ 1/(a.r:ℝ) by positivity]
    _ = _ := one_mul _

end WindowMean
