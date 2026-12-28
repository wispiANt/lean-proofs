module

public import Joined.WindowRepairs.Dense

@[expose] public section

/-! Lemma 18.2: pools with a high score are repaired by few exchanges. -/

namespace WindowRepairs

open Finset Window WindowHomogeneous
open scoped BigOperators

variable {N : ℕ}

/-- The rows outside `A` with score at least `x`. -/
noncomputable def failing (A : Family N) (v : Fin N → ℝ) (d : ℕ) (x : ℝ) : Family N :=
  open Classical in (slice N d).filter fun X => X ∉ A ∧ x ≤ score v X

theorem mem_failing {A : Family N} {v : Fin N → ℝ} {d : ℕ} {x : ℝ} {X : Row N} :
    X ∈ failing A v d x ↔ X.card = d ∧ X ∉ A ∧ x ≤ score v X := by
  classical
  unfold failing
  rw [mem_filter]
  exact and_congr ⟨fun h => (mem_powersetCard.mp h).2,
    fun h => mem_powersetCard.mpr ⟨subset_univ _,h⟩⟩ Iff.rfl

theorem failing_subset (A : Family N) (v : Fin N → ℝ) (d : ℕ) (x : ℝ) :
    failing A v d x ⊆ slice N d := by
  intro X hX
  exact mem_powersetCard.mpr ⟨subset_univ _,(mem_failing.mp hX).1⟩

/-- `A` is closed under right shifts of rows of size `d`. -/
def ClosedOn (d : ℕ) (A : Family N) : Prop :=
  ∀ X ∈ slice N d, X ∈ A → ∀ x ∈ X, ∀ y ∉ X, x < y → rightShift X x y ∈ A

/-- Lemma 18.2 with `m/q` exchanges; `q` stands for a multiple of `1/ε`. -/
theorem high_score (q : ℕ) (hq : 2 ≤ q) : ∃ κ C₁ : ℝ, 0 < κ ∧ 0 < C₁ ∧
    ∀ {N r d m : ℕ} {v : Fin N → ℝ} {τ : ℝ}, Scores r d v τ → 8 ≤ m → m ≤ r → 2 ≤ N →
      ∀ (A : Family N), ClosedOn d A → ∀ (C₀ δ : ℝ), C₁ ≤ C₀ → δ ≤ 1 →
        rowAvg (m*d) univ (fun U : Row N =>
          ind (C₀*m/6 ≤ score v U ∧ ¬Repairable A d m U (m/q))) ≤
          2*Real.exp (-(1/16*(m/τ^2)))+((2:ℝ)^(κ⁻¹)*dens d (failing A v d δ))^(κ*m) := by
  obtain ⟨κ,hκ,hrep⟩ := repair_of_small_density q hq
  let t : ℝ := 4/κ+1
  have ht₀ : 0 < t := by positivity
  have ht : 4/κ ≤ t^2 := by
    have : 0 < 4/κ := by positivity
    simp only [t]; nlinarith
  refine ⟨κ/2,6*(1+t),by positivity,by positivity,?_⟩
  intro N r d m v τ h hm hmr hN A hA C₀ δ hC₀ hδ
  classical
  have hm₀ : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h₁ := sq_tail h (by omega) hmr one_pos le_rfl (by rw [one_mul]; exact_mod_cast hN)
  have hmN : m*d ≤ N := by rw [h.card]; exact Nat.mul_le_mul_right _ hmr
  have h₂ := pool_entropy h.d_pos (by omega) hmN (failing_subset A v d δ) (half_pos hκ)
  rw [one_pow] at h₁
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← rowAvg_add]
  refine rowAvg_mono fun U _ hU => ?_
  by_cases hE : C₀*m/6 ≤ score v U ∧ ¬Repairable A d m U (m/q)
  swap
  · rw [ind_false hE]; exact add_nonneg (ind_nonneg _) (ind_nonneg _)
  rw [ind_true hE]
  by_cases hs : 1*(m:ℝ) < |sq v U-m|
  · rw [ind_true hs]; linarith [ind_nonneg (κ/2 ≤ rowAvg d U fun X => ind (X ∈ failing A v d δ))]
  by_cases hf : κ/2 ≤ rowAvg d U fun X => ind (X ∈ failing A v d δ)
  · rw [ind_true hf]; linarith [ind_nonneg (1*(m:ℝ) < |sq v U-m|)]
  exfalso
  refine hE.2 (hrep h.d_pos hm A hA U hU ?_)
  have hsq : sq v U/m ≤ 2 := by
    rw [div_le_iff₀ hm₀]
    have := (abs_le.mp (not_lt.mp hs)).2
    linarith
  let μ := score v U/m
  have hμ : 1+t ≤ μ := by
    simp only [μ]; rw [le_div_iff₀ hm₀]
    nlinarith [hE.1,mul_le_mul_of_nonneg_right hC₀ hm₀.le]
  have hvar := (row_variance (v := v) (by omega) h.d_pos hU).trans hsq
  have hp : rowAvg d U (fun X => ind (X ∉ A)) ≤
      rowAvg d U (fun X => ind (X ∈ failing A v d δ)+κ/4*(score v X-μ)^2) := by
    refine rowAvg_mono fun X _ hX => ?_
    have h₀ : 0 ≤ κ/4*(score v X-μ)^2 := by positivity
    by_cases hXA : X ∈ A
    · rw [ind_false (not_not.mpr hXA)]
      exact add_nonneg (ind_nonneg _) h₀
    rw [ind_true hXA]
    by_cases hV : δ ≤ score v X
    · rw [ind_true (mem_failing.mpr ⟨hX,hXA,hV⟩)]; linarith
    · have h₃ : t^2 ≤ (score v X-μ)^2 := by
        have : t ≤ μ-score v X := by linarith [not_le.mp hV]
        nlinarith
      have h₄ : 1 ≤ κ/4*(score v X-μ)^2 := by
        calc
          1 = κ/4*(4/κ) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (ht.trans h₃) (by positivity)
      linarith [ind_nonneg (X ∈ failing A v d δ)]
  rw [rowAvg_add,rowAvg_mul] at hp
  have h₅ := mul_le_mul_of_nonneg_left hvar (by positivity : 0 ≤ κ/4)
  have h₆ := not_le.mp hf
  change _ ≤ _+κ/4*rowAvg d U (fun X => (score v X-score v U/m)^2) at hp
  linarith

end WindowRepairs
