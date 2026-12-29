module

public import Myers.SparseSmall
public import Myers.SparseEven
public import Myers.SparseOdd
public import Myers.SparseHigh

@[expose] public section

namespace Myers.K7
open Spr

/-- The comparison on the required sparse range. -/
theorem sparse : Sparse := by
  intro o s h hs hm hbig
  let m := h/2
  have c : Conditions s h m := ⟨hs,hm,hbig,by unfold m; omega,by unfold m; omega⟩
  intro a b hb hab ham
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le' hab
  rw [Nat.cast_add]
  by_cases hsmall : v+b < R s (m-1)
  · apply small_win o s h (small c o) (by positivity) (by linarith)
    · exact_mod_cast hb.trans hab
    · exact_mod_cast hsmall
  have ht := large_tail o s h (by omega) (by omega)
  by_cases he : R s m ≤ v ∨ (W s m : ℚ) + T s h (W s m) ≤ b
  · apply tail_win o s h c.s1 ht hb ham
    exact he.imp_right Or.inl
  obtain ⟨hv,hb'⟩ := not_or.mp he
  have hw := Wpos s m
  have hv' : (v:ℚ) ≤ W s m := by
    unfold W B
    exact_mod_cast (lt_of_not_ge hv).le
  have hb2 : (b:ℚ) ≤ 2 * W s m := by
    have e := T_top c
    split at e <;> linarith
  let x : ℚ := ((v:ℚ)+b)/W s m
  let y : ℚ := b/W s m
  have hx : x*W s m = (v:ℚ)+b := div_mul_cancel₀ _ hw.ne'
  have hy : y*W s m = (b:ℚ) := div_mul_cancel₀ _ hw.ne'
  have h1 : 0 < y := by unfold y; positivity
  have h2 : y ≤ x := by
    apply le_of_mul_le_mul_right _ hw
    rw [hx,hy]
    linarith
  have h3 : x ≤ y+1 := by
    apply le_of_mul_le_mul_right _ hw
    rw [hx,add_mul,hy]
    linarith
  have h4 : B s (m-1) ≤ x*W s m := by
    rw [hx,B]
    exact_mod_cast le_of_not_gt hsmall
  rw [← hx,← hy]
  rcases le_total 1 y with e|e
  · apply high c o e _ h2 h3
    exact le_of_mul_le_mul_right (by rw [hy]; exact hb2) hw
  rcases show h=2*m ∨ h=2*m+1 by unfold m; omega with hh|hh
  · exact even_win c o hh h1 e h2 h3 h4
  · exact odd_win c o hh h1 e h2 h3 h4

end Myers.K7
