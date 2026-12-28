module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Joined.LastTools.Moments

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace WindowTree

/-- Conditioning a finite experiment on survival changes the mean
of a test in [0,1] by at most the dropped probability. -/
theorem conditioned_test_expectation {Ω : Type*} [DecidableEq Ω] (S T : Finset Ω)
    (hTS : T ⊆ S) (hT : T.Nonempty) (f : Ω → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1) :
    |(𝔼 x ∈ S, f x)-(𝔼 x ∈ T, f x)| ≤ ((S \ T).card : ℝ)/(S.card : ℝ) := by
  let c := 𝔼 x ∈ T, f x
  let g (x : Ω) := f x-c
  have hS : S.Nonempty := hT.mono hTS
  have hc : 0 ≤ c ∧ c ≤ 1 := by
    refine ⟨expect_nonneg (fun X hX => (hf X (hTS hX)).1),?_⟩
    rw [← expect_const hT (1 : ℝ)]
    exact expect_le_expect fun X hX => (hf X (hTS hX)).2
  have hcenter : (𝔼 X ∈ T, g X) = 0 := by
    rw [expect_sub_distrib,expect_const hT]
    exact sub_self _
  have hs : (∑ X ∈ T, g X) = 0 := by
    rw [expect_eq_sum_div_card,div_eq_zero_iff] at hcenter
    exact hcenter.resolve_right (by exact_mod_cast (card_pos.mpr hT).ne')
  have heq : (𝔼 X ∈ S, f X)-c = (∑ X ∈ S \ T, g X)/(S.card : ℝ) := by
    rw [← expect_const hS c,← expect_sub_distrib,expect_eq_sum_div_card,
      ← sum_sdiff hTS (f := g),hs,add_zero]
  have hlo : |(𝔼 X ∈ S, f X)-c| ≤ ((S \ T).card : ℝ)/(S.card : ℝ) := by
    rw [heq,abs_div,abs_of_nonneg (show (0 : ℝ) ≤ S.card from Nat.cast_nonneg _)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ X ∈ S \ T, (1 : ℝ) := by
        refine sum_le_sum fun X hX => abs_le.mpr ?_
        obtain ⟨hl,hu⟩ := hf X (mem_sdiff.mp hX).1
        change -1 ≤ f X-c ∧ f X-c ≤ 1
        exact ⟨by linarith only [hc.2,hl],by linarith only [hc.1,hu]⟩
      _ = _ := by simp
  exact hlo

set_option maxHeartbeats 600000 in
/-- Requiring a private sample of k new labels to avoid an occupied
set changes the expectation of any bounded test by at most the
probability of hitting one of the occupied labels. -/
theorem private_extension_avoidance {α : Type*} [DecidableEq α]
    (M D : Finset α) (hD : D ⊆ M) (k : ℕ) (hk : k ≤ (M \ D).card)
    (f : Finset α → ℝ) (hf : ∀ X ∈ M.powersetCard k, 0 ≤ f X ∧ f X ≤ 1) :
    |smean M k f-smean (M \ D) k f| ≤ (k : ℝ)*D.card/M.card := by
  classical
  let S := M.powersetCard k
  let T := (M \ D).powersetCard k
  let c := smean (M \ D) k f
  have hT : T.Nonempty := powersetCard_nonempty.mpr hk
  have hTS : T ⊆ S := by
    intro X hX
    obtain ⟨hX,hcard⟩ := mem_powersetCard.mp hX
    exact mem_powersetCard.mpr ⟨hX.trans sdiff_subset,hcard⟩
  let bad (X : Finset α) : ℝ := if X ∈ T then 0 else 1
  have hbad : (𝔼 X ∈ S, bad X) = ((S \ T).card : ℝ)/(S.card : ℝ) := by
    rw [expect_eq_sum_div_card,← sum_sdiff hTS (f := bad)]
    have h₀ : (∑ X ∈ T, bad X) = 0 := sum_eq_zero (fun X hX => by simp [bad,hX])
    have h₁ : (∑ X ∈ S \ T, bad X) = ((S \ T).card : ℝ) := by
      rw [sum_congr rfl (g := fun _ => (1 : ℝ))]
      · simp
      · exact fun X hX => by simp [bad,(mem_sdiff.mp hX).2]
    rw [h₀,h₁,add_zero]
  have hlo : |smean M k f-c| ≤ 𝔼 X ∈ S, bad X := by
    rw [hbad]
    exact conditioned_test_expectation S T hTS hT f hf
  refine hlo.trans ?_
  have hpoint (X : Finset α) (hX : X ∈ S) :
      bad X ≤ ∑ x ∈ D, if x ∈ X then (1 : ℝ) else 0 := by
    by_cases hXT : X ∈ T
    · simp only [bad,hXT,ite_true]
      exact sum_nonneg fun _ _ => by split <;> norm_num
    · have h := mem_powersetCard.mp hX
      have hhit : ∃ x ∈ D, x ∈ X := by
        by_contra! hn
        apply hXT
        exact mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr ⟨h.1 hx,fun hy => hn x hy hx⟩,h.2⟩
      obtain ⟨x,hx,hx'⟩ := hhit
      have h₁ := single_le_sum (f := fun x => if x ∈ X then (1 : ℝ) else 0)
        (fun _ _ => by split <;> norm_num) hx
      simpa only [bad,hXT,hx',ite_false,ite_true] using h₁
  apply (expect_le_expect hpoint).trans
  rw [expect_sum_comm]
  have hkM : k ≤ M.card := hk.trans (card_le_card sdiff_subset)
  have hmem (x : α) (hx : x ∈ D) :
      (𝔼 X ∈ S, if x ∈ X then (1 : ℝ) else 0) = (k : ℝ)/M.card :=
    smean_mem hkM (hD hx)
  rw [sum_congr rfl hmem,sum_const,nsmul_eq_mul]
  apply le_of_eq
  ring

end WindowTree
