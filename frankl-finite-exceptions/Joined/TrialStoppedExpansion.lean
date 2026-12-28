module

public import Joined.TrialTerminal

@[expose] public section

open Finset
open scoped BigOperators
namespace Window.Pairs
set_option maxHeartbeats 2500000

theorem trial_stopped_expansion {Γ Ω : Type*}
    (Z I J : Finset ℤ) (hI : I ⊆ Z) (hJ : J ⊆ Z)
    (aggregates : ℤ → Finset Γ) (orders : ℤ → Γ → Finset Ω)
    (T : ℤ → Γ → Ω → ℤ) (g : ℤ → Γ → Ω → ℤ → Bool)
    (d : ℤ → Γ → Ω → ℤ → ℝ)
    (hT : ∀ z ∈ Z, ∀ a ∈ aggregates z, ∀ x ∈ orders z a, cutoffSupport (T z a x) ⊆ I)
    (hg : ∀ z ∈ Z, ∀ a ∈ aggregates z, ∀ x ∈ orders z a, ∀ j ∉ J,
      centeredSurvival (g z a x) j = 0) :
    let E (z : ℤ) (F : Γ → Ω → ℝ) := 𝔼 a ∈ aggregates z, 𝔼 x ∈ orders z a, F a x
    let A (z i : ℤ) (a : Γ) (x : Ω) := cutoffDifference (T z a x) i
    let B (z j : ℤ) (a : Γ) (x : Ω) := centeredSurvival (g z a x) j
    let X (i : ℤ) := E i (fun a x => A i i a x * d i a x i)
    let Y (j : ℤ) := E j (fun a x => d j a x 0 * B j j a x)
    let W (z i j : ℤ) := E z (fun a x => A z i a x * (d z a x i * B z j a x))
    let V (z i j : ℤ) := E z (fun a x => A z i a x * (d z a x (i-1) * B z j a x))
    let R (z i : ℤ) := E z (fun a x => A z i a x * (d z a x i - d z a x (i-1)))
    (∑ z ∈ Z, E z (fun a x => d z a x (T z a x) *
      ((if g z a x (z-T z a x) then 1 else 0) - baseline z))) =
      (∑ i ∈ I, X i) + (∑ j ∈ J, Y j) +
      ((∑ z ∈ Z, ∑ i ∈ I.filter (fun i => z-i ∈ J), W z i (z-i)) -
       (∑ z ∈ Z, ∑ i ∈ I.filter (fun i => z-i+1 ∈ J), V z i (z-i+1))) +
      ∑ z ∈ Z, ∑ i ∈ I, (baseline (z-i+1) - baseline z) * R z i := by
  intro E A B X Y W V R
  have one (z : ℤ) (hz : z ∈ Z) :
      E z (fun a x => d z a x (T z a x) *
        ((if g z a x (z-T z a x) then 1 else 0) - baseline z)) =
      (if z ∈ I then X z else 0) + (if z ∈ J then Y z else 0) +
      ((∑ i ∈ I.filter (fun i => z-i ∈ J), W z i (z-i)) -
       (∑ i ∈ I.filter (fun i => z-i+1 ∈ J), V z i (z-i+1))) +
      ∑ i ∈ I, (baseline (z-i+1) - baseline z) * R z i := by
    have y : (if z ∈ J then Y z else 0) = Y z := by
      split
      · rfl
      · rename_i h
        unfold Y E
        symm
        apply expect_eq_zero
        intro a ha
        apply expect_eq_zero
        intro x hx
        change d z a x 0 * B z z a x = 0
        rw [show B z z a x = 0 from hg z hz a ha x hx z h, mul_zero]
    have x : (if z ∈ I then X z else 0) =
        ∑ i ∈ I, (if z = i then (1 : ℝ) else 0) * E z (fun a x => A z i a x * d z a x i) := by
      simp [ite_mul, X]
    rw [x,y]
    unfold Y W V R E
    simp only [mul_expect, ← expect_sum_comm, ← expect_add_distrib, ← expect_sub_distrib]
    refine expect_congr rfl fun a ha => expect_congr rfl fun x hx => ?_
    have t := telescope (T z a x) z (fun _ => d z a x) (g z a x)
    rw [t, sum_subset (hT z hz a ha x hx) (f := fun i =>
      cutoffDifference (T z a x) i * trialIncrement (fun _ => d z a x) (g z a x) z i) (by
        intro i _ hi
        have e : cutoffDifference (T z a x) i = 0 := by
          simp only [cutoffSupport, mem_Ioc] at hi
          unfold cutoffDifference baseline
          split_ifs <;> first | omega | norm_num
        rw [e, zero_mul])]
    rw [sum_filter, sum_filter]
    rw [add_comm _ (d z a x 0 * B z z a x), add_assoc (d z a x 0 * B z z a x), add_assoc (d z a x 0 * B z z a x)]
    congr 1
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have b (j : ℤ) (v : ℝ) :
        (if j ∈ J then A z i a x * (v * B z j a x) else 0) = A z i a x * (v * B z j a x) := by
      split
      · rfl
      · rename_i hj
        rw [show B z j a x = 0 from hg z hz a ha x hx j hj, mul_zero, mul_zero]
    rw [b, b]
    unfold trialIncrement A B
    ring
  rw [sum_congr rfl one]
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_filter,
    filter_mem_eq_inter, inter_eq_right.mpr hI, inter_eq_right.mpr hJ]

end Window.Pairs
