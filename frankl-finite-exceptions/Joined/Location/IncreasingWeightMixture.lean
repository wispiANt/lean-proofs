module

public import Joined.Location.SuffixWeightPayment

@[expose] public section

namespace Window.Location

open Finset

/-- An increasing probability on a finite mesh is a mixture of uniform
suffix weights. A constant extreme interval rules out shorter suffixes. -/
theorem suffix_weight_mixture {M : ℕ} (w : Fin M → ℝ) (hW : Monotone w)
    (hN : ∀ x, 0 ≤ w x) (hMass : ∑ x,w x = 1) (q : ℕ)
    (hFlat : ∀ x y : Fin M, M-q ≤ x.val → M-q ≤ y.val → w x = w y) :
    ∃ mass : ℕ → ℝ,
      (∀ k ∈ range M, 0 ≤ mass k) ∧ (∑ k ∈ range M,mass k = 1) ∧
      (∀ k ∈ range M, k+1 < q → k+1 < M → mass k = 0) ∧
      (∀ x : Fin M, w x = ∑ k ∈ range M,
        if x ∈ (initialSegment M (M-(k+1)))ᶜ then mass k/(k+1:ℝ) else 0) := by
  let A (j : ℕ) : ℝ := if h : j < M then w (Fin.rev ⟨j,h⟩) else 0
  have hA : Antitone A := by
    intro i j hij
    by_cases hj : j < M
    · have hi : i < M := hij.trans_lt hj
      simp only [A,dite_eq_left hi,dite_eq_left hj]
      exact hW (Fin.rev_le_rev.mpr hij)
    · by_cases hi : i < M
      · simp only [A,dite_eq_left hi,dite_eq_right hj]
        exact hN _
      · simp only [A,dite_eq_right hi,dite_eq_right hj,le_refl]
  have hA₀ : A M = 0 := by unfold A; simp
  have hA₁ : ∑ j ∈ range M,A j = 1 := by
    rw [← Fin.sum_univ_eq_sum_range]
    change (∑ j : Fin M,A j.val) = 1
    simp only [A,Fin.isLt,dite_true,Fin.eta]
    exact (Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin M)) _ _ (fun x => rfl)).trans hMass
  obtain ⟨hMass₀,hMass₁,hRep⟩ := _root_.Location.prefix_weight_mixture M A hA hA₀ hA₁
  let mass (k : ℕ) : ℝ := ((k:ℝ)+1)*(A k-A (k+1))
  refine ⟨mass,hMass₀,hMass₁,?_,?_⟩
  · intro k hk hq hM
    have hK : k < M := mem_range.mp hk
    have hEq : A k = A (k+1) := by
      simp only [A,dite_eq_left hK,dite_eq_left hM]
      apply hFlat
      · simp only [Fin.val_rev]
        omega
      · simp only [Fin.val_rev]
        omega
    simp only [mass,hEq,sub_self,mul_zero]
  · intro x
    have hRev : (x.rev : ℕ) < M := x.rev.isLt
    have he : A x.rev.val = w x := by
      simp only [A,dite_eq_left hRev,Fin.eta,Fin.rev_rev]
    rw [← he,hRep _ (mem_range.mpr hRev)]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    have hI : x.rev.val ≤ k ↔ x ∈ (initialSegment M (M-(k+1)))ᶜ := by
      simp only [mem_compl,mem_initialSegment,not_lt]
      simp only [Fin.val_rev]
      have := x.isLt
      omega
    by_cases hx : x.rev.val ≤ k
    · simp only [ite_eq_left hx,ite_eq_left (hI.mp hx),mass]
    · simp only [ite_eq_right hx,ite_eq_right (fun h => hx (hI.mpr h)),mass]

/-- The mixture pairing is exactly the pairing in coordinate weights. -/
theorem suffix_mixture_pairing {M : ℕ} (w v : Fin M → ℝ) (mass : ℕ → ℝ)
    (h : ∀ x : Fin M, w x = ∑ k ∈ range M,
        if x ∈ (initialSegment M (M-(k+1)))ᶜ then mass k/(k+1:ℝ) else 0) :
    (∑ x,w x*v x) =
      ∑ k ∈ range M,mass k/(k+1:ℝ)*(∑ x ∈ (initialSegment M (M-(k+1)))ᶜ,v x) := by
  classical
  simp only [h,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [mul_sum]
  simp only [ite_mul,zero_mul]
  rw [← sum_filter]
  congr 1
  ext x
  simp

end Window.Location
