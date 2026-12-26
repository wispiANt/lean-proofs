module

public import ChanPak.Interfaces

@[expose] public section


/-! Boundedness, convexity and compactness for all nonnegative scales. -/
open Set
open scoped Classical
namespace ChanPak

theorem card_rest (P : Marked) : Fintype.card (Rest P) = size P - 1 := by
  rw [show Fintype.card (Rest P) = _ from Fintype.card_subtype_compl (fun i => i = P.mark),
    Fintype.card_subtype_eq]
  rfl

theorem card_idx (P Q : Marked) (m : ℕ) (hm : 2 ≤ m) (hp : size P = m) (hq : size Q = m) :
    Fintype.card (Idx P Q) = 2*m := by
  rw [Fintype.card_sum, Fintype.card_sum, card_rest, card_rest, Fintype.card_bool, hp, hq]
  omega

namespace Systems
variable {ι : Type}

private def Good (p : (ι → ℝ) → Prop) : Prop :=
  IsClosed {f | p f} ∧ Convex ℝ {f | p f}

private theorem good_and {p q : (ι → ℝ) → Prop} (hp : Good p) (hq : Good q) :
    Good (fun f => p f ∧ q f) := ⟨hp.1.inter hq.1, hp.2.inter hq.2⟩

private theorem good_all {α : Sort*} {p : (ι → ℝ) → α → Prop}
    (hp : ∀ a, Good (fun f => p f a)) : Good (fun f => ∀ a, p f a) := by
  unfold Good
  rw [ofPred_forall]
  exact ⟨isClosed_iInter fun a => (hp a).1, convex_iInter fun a => (hp a).2⟩

private theorem good_le (i j : ι) : Good (fun f => f i ≤ f j) := by
  exact ⟨isClosed_le (continuous_apply i) (continuous_apply j), by
    intro x hx y hy a b ha hb _
    exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)⟩

private theorem good_sub (i j : ι) (t : ℝ) : Good (fun f => f i - f j ≤ t) := by
  let L : (ι → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj j : (ι → ℝ) →ₗ[ℝ] ℝ)
  exact ⟨isClosed_le ((continuous_apply i).sub (continuous_apply j)) continuous_const,
    convex_halfSpace_le L.isLinear t⟩

private theorem good_box (i : ι) (t : ℝ) : Good (fun f => f i ∈ Icc 0 t) := by
  let L : (ι → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  exact ⟨isClosed_Icc.preimage (continuous_apply i), (convex_Icc _ _).linear_preimage L⟩

theorem closed_convex (P Q : Marked) (p q d : ℝ) :
    IsClosed (region P Q p q d) ∧ Convex ℝ (region P Q p q d) := by
  unfold region
  change Good _
  refine good_and (good_all fun _ => good_box _ _) ?_
  refine good_and (good_all fun _ => good_box _ _) ?_
  refine good_and ?_ (good_and ?_ (good_and (good_box _ _) ?_))
  · exact good_all fun _ => good_all fun _ => good_all fun _ => good_le _ _
  · exact good_all fun _ => good_all fun _ => good_all fun _ => good_le _ _
  refine good_and (good_all fun _ => good_all fun _ => good_le _ _) ?_
  exact good_and (good_all fun _ => good_all fun _ => good_sub _ _ _) (good_box _ _)

end Systems

theorem region_properties (P Q : Marked) {p q d : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : 0 ≤ d) :
    0 ∈ region P Q p q d ∧ IsCompact (region P Q p q d) ∧ Convex ℝ (region P Q p q d) := by
  obtain ⟨closed, cv⟩ := Systems.closed_convex P Q p q d
  refine ⟨?_, ?_, cv⟩
  · simp [region, hp, hq, hd, add_nonneg hp hq, Antitone, Monotone]
  apply (isCompact_Icc (a := 0) (b := fun _ => p + q + d)).of_isClosed_subset closed
  rintro f ⟨hu, hv, _, _, hw, _, _, hz⟩
  have bounds : ∀ i : Idx P Q, f i ∈ Icc 0 (p+q+d) := by
    rintro ((i|j)|(_|_))
    · exact ⟨(hu i).1, (hu i).2.trans ((le_add_of_nonneg_right hq).trans (le_add_of_nonneg_right hd))⟩
    · exact ⟨(hv j).1, (hv j).2.trans ((le_add_of_nonneg_left hp).trans (le_add_of_nonneg_right hd))⟩
    · exact ⟨hw.1, hw.2.trans (le_add_of_nonneg_right hd)⟩
    · exact ⟨hz.1, hz.2.trans (le_add_of_nonneg_left (add_nonneg hp hq))⟩
  exact ⟨fun i => (bounds i).1, fun i => (bounds i).2⟩

end ChanPak
