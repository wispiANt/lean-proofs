module

public import EK.Basic
public import EK.OperatorTest

@[expose] public section


open Finset EMC
namespace EK.Operator

variable {α : Type*} [DecidableEq α] {s : Finset α} {k : ℕ}

theorem triple_avg (hs : 3*k ≤ s.card) (g : Finset α → ℝ)
    (hp : ∀ A ∈ layer k s, ∀ B ∈ layer k (s \ A), ∀ C ∈ layer k ((s \ A) \ B),
      1 ≤ g A + g B + g C) : 1/3 ≤ avg (layer k s) g := by
  have ha : (layer k s).Nonempty := powersetCard_nonempty.mpr (by omega)
  have h : avg (layer k s) (fun _ => 1) ≤
      avg (layer k s) (fun A => g A + 2 * avg (layer k (s \ A)) g) := by
    apply avg_mono
    intro A hA
    obtain ⟨hAs, hAc⟩ := mem_powersetCard.mp hA
    have h2 : 2*k ≤ (s \ A).card := by rw [card_sdiff_of_subset hAs, hAc]; omega
    have hb : (layer k (s \ A)).Nonempty := powersetCard_nonempty.mpr (by omega)
    have hi : avg (layer k (s \ A)) (fun _ => 1) ≤
        avg (layer k (s \ A)) (fun B => g A + g B + avg (layer k ((s \ A) \ B)) g) := by
      apply avg_mono
      intro B hB
      obtain ⟨hBs, hBc⟩ := mem_powersetCard.mp hB
      have hc : (layer k ((s \ A) \ B)).Nonempty := by
        apply powersetCard_nonempty.mpr
        rw [card_sdiff_of_subset hBs, hBc]
        omega
      have hi := avg_mono (A := layer k ((s \ A) \ B)) (f := fun _ => 1)
        (g := fun C => g A + g B + g C) (hp A hA B hB)
      rwa [avg_const hc, avg_add, avg_const hc] at hi
    rw [avg_const hb, avg_add, avg_add, avg_const hb,
      avg_disj_marginal (s \ A) k k (by omega)] at hi
    linarith
  rw [avg_const ha, avg_add, avg_mul_left, avg_disj_marginal s k k (by omega)] at h
  linarith

private theorem apart {A B : Finset α} (hb : B ⊆ s \ A) : Disjoint A B := by
  exact disjoint_left.mpr fun _ ha h => (mem_sdiff.mp (hb h)).2 ha

omit [DecidableEq α] in
private theorem apart_ne {A B : Finset α} (h : Disjoint A B) (ha : 0 < A.card) :
    A ≠ B := by
  rintro rfl
  obtain ⟨x, hx⟩ := card_pos.mp ha
  exact disjoint_left.mp h hx hx

theorem missing_third (hk : 3 ≤ k) {F : Family k} (hf : NoFour F)
    {X : Finset (Point k)} (hx : X ∈ layer (k-2) univ) (hxf : X ∈ F) :
    1/3 ≤ avg (layer (k+1) (univ \ X)) (ind (univ \ F)) := by
  obtain ⟨hxs, hxc⟩ := mem_powersetCard.mp hx
  apply triple_avg
  · rw [card_sdiff_of_subset hxs, hxc, card_univ, Fintype.card_fin]
    omega
  intro A hA B hB C hC
  obtain ⟨has, hac⟩ := mem_powersetCard.mp hA
  obtain ⟨hbs, hbc⟩ := mem_powersetCard.mp hB
  obtain ⟨hcs, hcc⟩ := mem_powersetCard.mp hC
  have xa := apart has
  have xb := apart (hbs.trans sdiff_subset)
  have xc := apart ((hcs.trans sdiff_subset).trans sdiff_subset)
  have ab := apart hbs
  have ac := apart (hcs.trans sdiff_subset)
  have bc := apart hcs
  have bad (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F) :=
    hf X hxf A ha B hb C hc (apart_ne xa (by omega)) (apart_ne xb (by omega))
      (apart_ne xc (by omega)) (apart_ne ab (by omega)) (apart_ne ac (by omega))
      (apart_ne bc (by omega)) xa xb xc ab ac bc
  simp only [ind, mem_sdiff, mem_univ, true_and]
  split_ifs <;> first | norm_num; done | tauto

theorem noFour_test (hk : 4 ≤ k) {F : Family k} (hf : NoFour F) {h b : ℝ}
    (hh : avg (layer (k-2) univ) (ind F) = h)
    (hb : avg (layer (k+1) univ) (ind (univ \ F)) = b) :
    h * (1/3 - 7/6*b) ≤ 2/9 * Real.sqrt (h*b) :=
  gap_three_test hk (by simp [Point]) F (univ \ F) hh hb
    (fun _ hx hxf => missing_third (by omega) hf hx hxf)

theorem noFour_density (hk : 4 ≤ k) {F : Family k} (hf : NoFour F) {h b : ℝ}
    (hh : avg (layer (k-2) univ) (ind F) = h)
    (hb : avg (layer (k+1) univ) (ind (univ \ F)) = b) :
    (b ≤ 1/20 → h ≤ 67/100*b) ∧ (b ≤ 62/1000 → h ≤ 3/4*b) := by
  have h₀ : 0 ≤ h := by rw [← hh, ← ind_dot]; apply Spec.nonneg
  have b₀ : 0 ≤ b := by rw [← hb, ← ind_dot]; apply Spec.nonneg
  have ht := noFour_test hk hf hh hb
  constructor
  · intro hc
    rcases MixedScalar.density_large h₀ b₀ hc ht with he | he <;> linarith
  · intro hc
    rcases MixedScalar.density_aux h₀ b₀ hc ht with he | he <;> linarith

end EK.Operator
