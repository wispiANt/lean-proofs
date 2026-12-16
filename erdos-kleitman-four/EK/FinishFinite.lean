module

public import EK.FinishFiniteRow
public import EK.MarksFinite
public import EK.Sharp

@[expose] public section


open Finset EMC
namespace EK
open EK.Refined EK.Finite EK.Finite.Box EK.GlobalSpec EK.Counting

/-- Finite ranks: the only remaining input to the shifted classification
is the pointwise nonnegativity on the successful residual families. -/
theorem finite_classify {k : ℕ} (hk : 4 ≤ k) (hz : k ≤ 63) {F : Family k}
    (hf : NoFour F) (he : ∅ ∉ F) (hu : Up F) (hs : Shifted F)
    (big : target k ≤ F.card) (hy : ∀ X ∈ layer k univ, 0 ≤ Slope.Y F X) :
    ∃ M : Finset (Point k), M.card = 2 ∧ F = marked k M := by
  let b := density (univ \ F) (k+1)
  let t := three (tri F)
  let y := start k (t/b)
  have ht : 0 ≤ t := (Cap.count hk hf hu).1
  have hb : 0 ≤ b := density_nonneg _ _
  have hy₀ : 0 ≤ y := by unfold y start; split <;> norm_num
  have hyt : (y:ℝ)*b ≤ t := by
    unfold y start
    split
    · next h =>
        rcases hb.eq_or_lt with e|e
        · rw [← e,mul_zero]; exact ht
        simpa using (le_div_iff₀ e).mp h.2
    · simpa
  rcases Marks.finite k hk hz hf hu he hs big hy y hy₀ hyt with H|⟨i,x,hx,hx',h0,hp,h1,h2⟩
  · exact H
  obtain ⟨v,hv,_,_,hsig,hneg⟩ := select_negative hk hz hf hu big hy
  have hg : 0 ≤ g k y := by unfold g; split_ifs <;> norm_num
  have hn := FinishFinite.raw_negative hk hg hsig i x hx h0 hp h1 h2 (hneg x ⟨hx,hx'⟩)
  exact (not_lt_of_ge (FinishFinite.raw_nonneg hk hf hs hy hv hsig) hn).elim

theorem sharp_finite_of_nonneg {k : ℕ} (hk : 4 ≤ k) (hz : k ≤ 63)
    (hy : ∀ F : Family k, NoFour F → ∅ ∉ F → Up F → Shifted F →
      target k ≤ F.card → ∀ X ∈ layer k univ, 0 ≤ Slope.Y F X) :
    Sharp k := by
  apply sharp_of_shifted (by omega)
  intro F hf he hu hs big
  exact finite_classify hk hz hf he hu hs big (hy F hf he hu hs big)

end EK
