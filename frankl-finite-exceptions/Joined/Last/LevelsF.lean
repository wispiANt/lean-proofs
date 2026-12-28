module

public import Joined.Last.LevelsE

@[expose] public section

universe u v w

/-! Lemma 24 in terms of functions of sets, without operators. -/
open Finset
open scoped BigOperators InnerProductSpace

namespace Last
variable {α : Type u} {β : Type v} [decAlpha : DecidableEq α] [decBeta : DecidableEq β]

/-- `g` lies in the level `𝓛_j` of the functions on the `A`-subsets of `I`: it is a combination of the functions `X ↦ 1_{J ⊆ X}` with
`|J| ≤ j`, and it is orthogonal to those with `|J| < j` -/
def Level (I : Finset α) (A j : ℕ) (g : Finset α → ℝ) : Prop :=
  (∃ w : Finset α → ℝ, ∀ X ∈ powersetCard A I, g X = ∑ J ∈ I.powerset.filter (fun J => J.card ≤ j), w J * if J ⊆ X then 1 else 0) ∧
  ∀ J ⊆ I, J.card < j → ∑ X ∈ (powersetCard A I).filter (fun X => J ⊆ X), g X = 0

/-- `(D g)(X)`: the mean of `g(Y)` over the `B`-subsets `Y` of `I` that are disjoint from `X` -/
noncomputable def disMean (I : Finset α) (B : ℕ) (g : Finset α → ℝ) (X : Finset α) : ℝ :=
  (∑ Y ∈ powersetCard B (I \ X), g Y) / (powersetCard B (I \ X)).card

/-- `(I₁ g)(X)`: the mean of `g(Y)` over the `B`-subsets `Y` of `I` that meet `X` in exactly one label -/
noncomputable def oneMean (I : Finset α) (B : ℕ) (g : Finset α → ℝ) (X : Finset α) : ℝ :=
  (∑ Y ∈ (powersetCard B I).filter (fun Y => (X ∩ Y).card = 1), g Y) / ((powersetCard B I).filter fun Y => (X ∩ Y).card = 1).card

/-- `(𝒳 g)(X)`: a random selected label is replaced by a random unselected one -/
noncomputable def exchMean (I : Finset α) (g : Finset α → ℝ) (X : Finset α) : ℝ :=
  (∑ x ∈ X, ∑ y ∈ I \ X, g (insert y (X.erase x))) / (X.card * (I \ X).card)

/-- the ratio of falling factorials `(B)_j / (M - A)_j` -/
noncomputable def fall (M A B j : ℕ) : ℝ := (B.descFactorial j : ℝ) / (M - A).descFactorial j

theorem disMean_eq (I : Finset α) (B : ℕ) (g : Finset α → ℝ) : disMean I B g = Lev.dis I B g := by
  funext X; exact (expect_eq_sum_div_card _ _).symm
theorem oneMean_eq (I : Finset α) (B : ℕ) (g : Finset α → ℝ) : oneMean I B g = Lev.one I B g := by
  funext X; exact (expect_eq_sum_div_card _ _).symm
theorem exchMean_eq (I : Finset α) (g : Finset α → ℝ) : exchMean I g = Lev.exc I g := by
  funext X
  rw [Lev.exc_apply, expect_eq_sum_div_card, sum_congr rfl fun x _ => expect_eq_sum_div_card _ _, ← sum_div, div_div, mul_comm]; rfl

namespace Lev

theorem level_mem {I : Finset α} {A j : ℕ} {g : Finset α → ℝ} (h : Level I A j g) : res I A g ∈ L I A j := by
  obtain ⟨⟨w, hw⟩, ho⟩ := h
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  · have e : res I A g = ∑ J ∈ I.powerset.filter (fun J => J.card ≤ j), w J • res I A (sub J) := by
      have e1 : res I A g = res I A (∑ J ∈ I.powerset.filter (fun J => J.card ≤ j), w J • sub J) :=
        res_congr fun X hX => by rw [hw X hX, Finset.sum_apply]; rfl
      rw [e1, map_sum]; exact sum_congr rfl fun J _ => map_smul _ _ _
    rw [e]
    refine Submodule.sum_mem _ fun J hJ => Submodule.smul_mem _ _ ?_
    rw [mem_filter, mem_powerset] at hJ
    exact sub_mem hJ.1 (by omega)
  · unfold V; rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨J, ⟨h1, h2⟩, rfl⟩ := hu
      change ⟪res I A (sub J), res I A g⟫_ℝ = 0
      rw [inner_res, ← ho J h1 h2, sum_filter]
      exact sum_congr rfl fun X _ => by unfold sub; split <;> simp
    | zero => simp
    | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul c u _ hu => rw [inner_smul_left, hu, mul_zero]

theorem mem_level {I : Finset α} {A j : ℕ} {x : E I A} (h : x ∈ L I A j) : Level I A j (ext I A x) := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp h
  constructor
  · clear h h2
    unfold V at h1
    induction h1 using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨J, ⟨a1, a2⟩, rfl⟩ := hu
      refine ⟨fun J' => if J' = J then 1 else 0, fun X hX => ?_⟩
      change ext I A (res I A (sub J)) X = _
      rw [ext_res _ hX, sum_eq_single J]
      · simp [sub]
      · intro b _ hb; simp [hb]
      · intro hn; exact absurd (mem_filter.mpr ⟨mem_powerset.mpr a1, by omega⟩) hn
    | zero => exact ⟨0, fun X _ => by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨w, hw⟩ := hu; obtain ⟨w', hw'⟩ := hv
      refine ⟨w + w', fun X hX => ?_⟩
      rw [map_add, Pi.add_apply, hw X hX, hw' X hX, ← sum_add_distrib]
      exact sum_congr rfl fun J _ => by rw [Pi.add_apply, add_mul]
    | smul c u _ hu =>
      obtain ⟨w, hw⟩ := hu
      refine ⟨c • w, fun X hX => ?_⟩
      rw [map_smul, Pi.smul_apply, hw X hX, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun J _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  · intro J hJ hj
    have := (Submodule.mem_orthogonal _ _).mp h2 _ (sub_mem hJ hj)
    rw [← res_ext x, inner_res] at this
    rw [← this, sum_filter]
    exact sum_congr rfl fun X _ => by unfold sub; split <;> simp

end Lev

theorem level_a {I : Finset α} {A B j : ℕ} (hAB : A + B ≤ I.card) {g : Finset α → ℝ} (hg : Level I A j g) :
    ∀ X ∈ powersetCard A I, disMean I B (disMean I A g) X = fall I.card A B j * fall I.card B A j * g X := by
  intro X hX; rw [disMean_eq, disMean_eq]
  have h := Lev.DD_scalar hAB (Lev.level_mem hg)
  rw [Lev.D_res, Lev.D_res] at h
  exact congrArg (fun z : Lev.E I A => z ⟨X, hX⟩) h

theorem level_a_same {I : Finset α} {A j : ℕ} (hA : A + A ≤ I.card) {g : Finset α → ℝ} (hg : Level I A j g) :
    ∀ X ∈ powersetCard A I, disMean I A g X = (-1) ^ j * fall I.card A A j * g X := by
  intro X hX; rw [disMean_eq]
  have h := Lev.D_scalar hA (Lev.level_mem hg)
  rw [Lev.D_res] at h
  exact congrArg (fun z : Lev.E I A => z ⟨X, hX⟩) h

theorem level_sum (I : Finset α) (A : ℕ) (g : Finset α → ℝ) :
    ∃ G : ℕ → Finset α → ℝ, (∀ j, Level I A j (G j)) ∧ ∀ X ∈ powersetCard A I, g X = ∑ j ∈ range (A + 1), G j X := by
  refine ⟨fun j => Lev.ext I A (Lev.pr I A j (Lev.res I A g)), fun j => Lev.mem_level (Lev.pr_mem _), fun X hX => ?_⟩
  have h := congrArg (fun z : Lev.E I A => z ⟨X, hX⟩) (Lev.pr_sum (Lev.res I A g))
  simp only [WithLp.ofLp_sum, Finset.sum_apply] at h
  rw [sum_congr rfl fun j _ => Lev.ext_apply _ hX]
  exact h.symm

theorem level_b {I : Finset α} {A j : ℕ} (h0 : 0 < A) (h1 : A < I.card) {g : Finset α → ℝ} (hg : Level I A j g) :
    ∀ X ∈ powersetCard A I, exchMean I g X = (1 - j * (I.card - j + 1) / (A * (I.card - A))) * g X := by
  intro X hX; rw [exchMean_eq]
  have h := Lev.Ex_scalar h0 h1 (Lev.level_mem hg)
  rw [Lev.Ex_res] at h
  exact congrArg (fun z : Lev.E I A => z ⟨X, hX⟩) h

/-- (e): on the product of two label sets the scalars multiply -/
theorem level_e {I : Finset α} {I' : Finset β} {A A' i l : ℕ} (hA : A + A ≤ I.card) (hA' : A' + A' ≤ I'.card)
    {F : Finset α → Finset β → ℝ} (h1 : ∀ X' ∈ powersetCard A' I', Level I A i fun X => F X X') (h2 : ∀ X ∈ powersetCard A I, Level I' A' l (F X)) :
    ∀ X ∈ powersetCard A I, ∀ X' ∈ powersetCard A' I', 𝔼 Y ∈ powersetCard A (I \ X), 𝔼 Y' ∈ powersetCard A' (I' \ X'), F Y Y' =
      (-1) ^ i * fall I.card A A i * ((-1) ^ l * fall I'.card A' A' l) * F X X' := by
  intro X hX X' hX'
  have e : ∀ Y ∈ powersetCard A (I \ X), 𝔼 Y' ∈ powersetCard A' (I' \ X'), F Y Y' = (-1) ^ l * fall I'.card A' A' l * F Y X' := fun Y hY => by
    rw [mem_powersetCard] at hY
    have := level_a_same hA' (h2 Y (mem_powersetCard.mpr ⟨hY.1.trans sdiff_subset, hY.2⟩)) X' hX'
    rwa [disMean_eq, Lev.dis_apply] at this
  have := level_a_same hA (h1 X' hX') X hX
  rw [disMean_eq, Lev.dis_apply] at this
  rw [expect_congr rfl e, ← mul_expect, this]; ring

end Last
