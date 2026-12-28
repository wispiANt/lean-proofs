module

public import Mathlib.Tactic
public import Joined.Location.Homogeneous
public import Joined.Window.Basic

@[expose] public section

/-! Finite averages on a slice, and the leaf test of §§16 and 18.1. -/

namespace WindowHomogeneous

open Filter Finset Window Window.Location
open scoped BigOperators Topology

theorem avg_mono {Ω : Type*} {S : Finset Ω} {f g : Ω → ℝ} (h : ∀ x ∈ S, f x ≤ g x) :
    expectation S f ≤ expectation S g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem avg_congr {Ω : Type*} {S : Finset Ω} {f g : Ω → ℝ} (h : ∀ x ∈ S, f x = g x) :
    expectation S f = expectation S g := by
  unfold expectation; rw [sum_congr rfl h]

theorem avg_nonneg {Ω : Type*} {S : Finset Ω} {f : Ω → ℝ} (h : ∀ x ∈ S, 0 ≤ f x) :
    0 ≤ expectation S f := div_nonneg (sum_nonneg h) (Nat.cast_nonneg _)

theorem avg_add {Ω : Type*} (S : Finset Ω) (f g : Ω → ℝ) :
    expectation S (fun x => f x+g x) = expectation S f+expectation S g := by
  unfold expectation; rw [sum_add_distrib,add_div]

theorem avg_sub {Ω : Type*} (S : Finset Ω) (f g : Ω → ℝ) :
    expectation S (fun x => f x-g x) = expectation S f-expectation S g := by
  unfold expectation; rw [sum_sub_distrib,sub_div]

theorem avg_mul {Ω : Type*} (S : Finset Ω) (c : ℝ) (f : Ω → ℝ) :
    expectation S (fun x => c*f x) = c*expectation S f := by
  unfold expectation; rw [← mul_sum,mul_div_assoc]

theorem avg_const {Ω : Type*} {S : Finset Ω} (hS : S.Nonempty) (c : ℝ) :
    expectation S (fun _ => c) = c := by
  unfold expectation
  rw [sum_const,nsmul_eq_mul]
  exact mul_div_cancel_left₀ c (by exact_mod_cast hS.card_pos.ne')

theorem avg_abs_le {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ) :
    |expectation S f| ≤ expectation S (fun x => |f x|) := by
  unfold expectation
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) S.card)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem avg_cauchy {Ω : Type*} (S : Finset Ω) (f g : Ω → ℝ) :
    (expectation S (fun x => f x*g x))^2 ≤
      expectation S (fun x => (f x)^2)*expectation S (fun x => (g x)^2) := by
  unfold expectation
  rw [div_pow,div_mul_div_comm,← pow_two]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq S f g) (sq_nonneg _)

/-- §18.1, leaves: `f` between `-η` and `δ`, zero below and one above. -/
noncomputable def leaf (s : HomogeneousSequence) (η δ : ℝ) (i : ℕ) : Test (s.N i) :=
  fun X => if s.V i X < -η then 0 else if δ < s.V i X then 1 else s.test i X

noncomputable def leafMean (s : HomogeneousSequence) (η δ : ℝ) (i : ℕ) : ℝ :=
  s.average i (leaf s η δ i)-1/2

/-- `𝖣₀ = E|f₀-H||V|`. -/
noncomputable def leafDiscrepancy (s : HomogeneousSequence) (η δ : ℝ) (i : ℕ) : ℝ :=
  s.average i fun X => |leaf s η δ i X-s.threshold i X| * |s.V i X|

/-- `𝖯₁`, the squared norm of the projection of `f₀-H` on all linear statistics.
Constants are included because every row has the same size. -/
noncomputable def leafProjection (s : HomogeneousSequence) (η δ : ℝ) (i : ℕ) : ℝ :=
  sSup {a | ∃ w : Fin (s.N i) → ℝ, s.average i (fun X => (score w X)^2) ≤ 1 ∧
    a = (s.average i fun X => (leaf s η δ i X-s.threshold i X)*score w X)^2}

/-- `𝗁 = E[(1-f)1{V>δ}]`. -/
noncomputable def missing (s : HomogeneousSequence) (δ : ℝ) (i : ℕ) : ℝ :=
  s.average i fun X => if δ < s.V i X then 1-s.test i X else 0

/-- What the eventual hypotheses of Theorem H say at one index. -/
structure Good (s : HomogeneousSequence) (i : ℕ) : Prop where
  shifted : ShiftedTest (d := s.d i) (s.test i)
  scores : HomogeneousScores (s.N i) (s.d i) (s.coeff i)
  two_le : 2 ≤ s.r i
  d_pos : 0 < s.d i

theorem Good.nonempty {s : HomogeneousSequence} {i : ℕ} (h : Good s i) :
    (slice (s.N i) (s.d i)).Nonempty := by
  unfold slice
  apply powersetCard_nonempty.mpr
  rw [card_univ,Fintype.card_fin]
  exact Nat.le_mul_of_pos_left _ (by have := h.two_le; omega)

theorem Good.test_mem {s : HomogeneousSequence} {i : ℕ} (h : Good s i)
    {X : Row (s.N i)} (hX : X ∈ slice (s.N i) (s.d i)) : 0 ≤ s.test i X ∧ s.test i X ≤ 1 :=
  h.shifted.1 X hX

theorem eventually_good {s : HomogeneousSequence} {ε : ℝ} (hs : s.Valid ε) :
    ∀ᶠ i in atTop, Good s i := by
  filter_upwards [hs.2.2.1,hs.1.eventually_ge_atTop 2,hs.2.1.eventually_gt_atTop 0]
    with i h hr hd
  exact ⟨h.1,h.2.2,hr,hd⟩

section Pointwise
variable {s : HomogeneousSequence} {i : ℕ} {η δ : ℝ}

theorem leaf_mem (h : Good s i) {X : Row (s.N i)} (hX : X ∈ slice (s.N i) (s.d i)) :
    0 ≤ leaf s η δ i X ∧ leaf s η δ i X ≤ 1 := by
  have := h.test_mem hX
  unfold leaf
  split_ifs <;> simp [this]

theorem threshold_mem (X : Row (s.N i)) : 0 ≤ s.threshold i X ∧ s.threshold i X ≤ 1 := by
  unfold HomogeneousSequence.threshold
  split_ifs <;> norm_num

/-- `Ef₀ = Ef+𝗁-E[f1{V<-η}]`. -/
theorem leafMean_eq (hη : 0 < η) (hδ : 0 < δ) :
    leafMean s η δ i = s.mu i+missing s δ i-s.tail η i := by
  have he : s.average i (leaf s η δ i) =
      s.average i (s.test i)+missing s δ i-s.tail η i := by
    unfold HomogeneousSequence.average missing HomogeneousSequence.tail HomogeneousSequence.average
    rw [← avg_add,← avg_sub]
    apply avg_congr
    intro X _
    unfold leaf
    split_ifs <;> first | (exfalso; linarith) | ring
  unfold leafMean HomogeneousSequence.mu
  rw [he]; ring

theorem tail_nonneg (h : Good s i) (b : ℝ) : 0 ≤ s.tail b i := by
  apply avg_nonneg
  intro X hX
  split_ifs
  exacts [(h.test_mem hX).1,le_rfl]

theorem tail_anti (h : Good s i) {b c : ℝ} (hbc : b ≤ c) : s.tail c i ≤ s.tail b i := by
  apply avg_mono
  intro X hX
  have := (h.test_mem hX).1
  split_ifs <;> linarith

theorem missing_nonneg (h : Good s i) : 0 ≤ missing s δ i := by
  apply avg_nonneg
  intro X hX
  have := (h.test_mem hX).2
  split_ifs <;> linarith

theorem discrepancy_nonneg : 0 ≤ s.discrepancy i :=
  avg_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (le_min zero_le_one (abs_nonneg _))

theorem leafDiscrepancy_nonneg : 0 ≤ leafDiscrepancy s η δ i :=
  avg_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)

/-- `𝖣₀ ≤ 𝖣`, as `f₀ = H` where `|V|` exceeds `δ < 1`. -/
theorem leafDiscrepancy_le (hη : 0 < η) (hηδ : η ≤ δ) (hδ : δ ≤ 1) :
    leafDiscrepancy s η δ i ≤ s.discrepancy i := by
  apply avg_mono
  intro X _
  unfold leaf HomogeneousSequence.threshold
  by_cases h₁ : s.V i X < -η
  · rw [ite_eq_left h₁,ite_eq_right (by linarith : ¬ 0 ≤ s.V i X)]
    simp only [sub_self,abs_zero,zero_mul]
    exact mul_nonneg (abs_nonneg _) (le_min zero_le_one (abs_nonneg _))
  · by_cases h₂ : δ < s.V i X
    · rw [ite_eq_right h₁,ite_eq_left h₂,ite_eq_left (by linarith : 0 ≤ s.V i X)]
      simp only [sub_self,abs_zero,zero_mul]
      exact mul_nonneg (abs_nonneg _) (le_min zero_le_one (abs_nonneg _))
    · rw [ite_eq_right h₁,ite_eq_right h₂]
      have : |s.V i X| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
      rw [min_eq_right this]

/-- `𝖣 ≤ 𝖣₀+𝗁+E[f1{V<-η}]`. -/
theorem discrepancy_le (h : Good s i) (hη : 0 < η) (hδ : 0 < δ) :
    s.discrepancy i ≤ leafDiscrepancy s η δ i+missing s δ i+s.tail η i := by
  unfold HomogeneousSequence.discrepancy leafDiscrepancy missing HomogeneousSequence.tail
    HomogeneousSequence.average
  rw [← avg_add,← avg_add]
  apply avg_mono
  intro X hX
  have hf := h.test_mem hX
  have hm₀ : 0 ≤ min 1 |s.V i X| := le_min zero_le_one (abs_nonneg _)
  have hm₁ : min 1 |s.V i X| ≤ 1 := min_le_left _ _
  have hm₂ : min 1 |s.V i X| ≤ |s.V i X| := min_le_right _ _
  unfold leaf HomogeneousSequence.threshold
  by_cases h₁ : s.V i X < -η
  · rw [ite_eq_left h₁,ite_eq_right (by linarith : ¬ 0 ≤ s.V i X),ite_eq_right (by linarith : ¬ δ < s.V i X),
      ite_eq_left h₁,sub_zero,abs_of_nonneg hf.1]
    simp only [sub_self,abs_zero,zero_mul,zero_add]
    nlinarith
  · by_cases h₂ : δ < s.V i X
    · rw [ite_eq_right h₁,ite_eq_left h₂,ite_eq_left (by linarith : 0 ≤ s.V i X),ite_eq_left h₂,ite_eq_right h₁,
        abs_of_nonpos (by linarith : s.test i X-1 ≤ 0)]
      simp only [sub_self,abs_zero,zero_mul,zero_add,add_zero]
      nlinarith
    · rw [ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₂,ite_eq_right h₁]
      simp only [add_zero]
      exact mul_le_mul_of_nonneg_left hm₂ (abs_nonneg _)

theorem tail_le_discrepancy (h : Good s i) (hη : 0 < η) (hη₁ : η ≤ 1) :
    η*s.tail η i ≤ s.discrepancy i := by
  unfold HomogeneousSequence.tail HomogeneousSequence.average
  rw [← avg_mul]
  apply avg_mono
  intro X hX
  have hf := h.test_mem hX
  have hm : 0 ≤ min 1 |s.V i X| := le_min zero_le_one (abs_nonneg _)
  split_ifs with h₁
  · have hH : s.threshold i X = 0 := by
      unfold HomogeneousSequence.threshold; exact ite_eq_right (by linarith)
    rw [hH,sub_zero,abs_of_nonneg hf.1,mul_comm]
    exact mul_le_mul_of_nonneg_left
      (le_min hη₁ (by rw [abs_of_neg (by linarith)]; linarith)) hf.1
  · rw [mul_zero]; exact mul_nonneg (abs_nonneg _) hm

theorem missing_le_discrepancy (h : Good s i) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    δ*missing s δ i ≤ s.discrepancy i := by
  unfold missing HomogeneousSequence.average
  rw [← avg_mul]
  apply avg_mono
  intro X hX
  have hf := h.test_mem hX
  have hm : 0 ≤ min 1 |s.V i X| := le_min zero_le_one (abs_nonneg _)
  split_ifs with h₁
  · have hH : s.threshold i X = 1 := by
      unfold HomogeneousSequence.threshold; exact ite_eq_left (by linarith)
    rw [hH,abs_of_nonpos (by linarith : s.test i X-1 ≤ 0),neg_sub,mul_comm]
    exact mul_le_mul_of_nonneg_left
      (le_min hδ₁ (by rw [abs_of_pos (by linarith)]; linarith)) (by linarith)
  · rw [mul_zero]; exact mul_nonneg (abs_nonneg _) hm

end Pointwise
end WindowHomogeneous
