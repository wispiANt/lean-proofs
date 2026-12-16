module

public import EK.MarksCoeff
public import EK.Outside
public import EK.Slope

@[expose] public section


open Finset EMC EK.Counting
namespace EK.Marks

/-- The two-mark alternative at any lower endpoint of a finite table row.
The first case includes all equality families with zero outside density.
The second gives the hypotheses used by the centered moment reduction. -/
theorem finite (k : ℕ) (hk : 4 ≤ k) (hz : k ≤ 63) {F : Family k}
    (hf : NoFour F) (hu : Up F) (he : ∅ ∉ F) (hs : EK.Shifted F)
    (big : target k ≤ F.card) (hy : ∀ X ∈ layer k univ, 0 ≤ Slope.Y F X)
    (y : Rat) (hy₀ : 0 ≤ y) (hyt : (y:ℝ)*density (univ \ F) (k+1) ≤ three (tri F)) :
    (∃ M : Finset (Point k), M.card = 2 ∧ F = EK.marked k M) ∨
    ∃ (i : Point k) (x : ℝ), let c := coeff k (ind F)
                            let Z := (Finite.g k y : ℝ) - 13/5*x
                            0 ≤ x ∧ x ≤ 1/4 ∧ 0 ≤ c i ∧ c i ≤ 3*k/(4*(k:ℝ)+1) ∧
                            c i ≤ Z+4*x ∧ (∀ a, a ≠ i → c a ≤ Z) := by
  let i : Point k := ⟨0,by omega⟩
  let j : Point k := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  have ha := Slope.finite_bound hk hz hf hu big hy y hy₀ hyt
  have ho : 0 ≤ outside F i j := avg_nonneg' _ (ind_nn _)
  rcases ho.eq_or_lt with h | h
  · have hm := card_pair hij
    exact Or.inl ⟨_,hm,recover_outside_avg (by omega) hm hf he big
      (coeffs k hk hz y).2.2.2.2.2.2.1 ha h.symm⟩
  · obtain ⟨h₀,hp,hi,hh,hx,hx'⟩ := coeffs_finite hk hz hf hs
      (i:=i) (j:=j) rfl rfl y ha h
    exact Or.inr ⟨i,x F i j,hx,hx',h₀,hp,hi,hh⟩

end EK.Marks
