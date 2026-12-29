module

public import Myers.LimitBox
public import Myers.LimitRectAPI
public import Myers.LimitTail

@[expose] public section

namespace Myers.K7.Limit

theorem assemble_limit (o : Bool) (s h : ℕ) (hs : 2 ≤ s) (hs' : s ≤ 28)
    (hh : cutoff o s - s ≤ h) (H : Bounds o s h)
    (early : ∀ {a b : ℚ}, 1 ≤ b → b ≤ a →
      (a ≤ X o s h * alpha o s ∨ b ≤ X o s h * beta o s ∧
        a ≤ X o s h * (kappa o s + beta o s)) → Good o s h a b)
    (four : L4 o s) (five : L5 o s) : Bounded o s h := by
  intro a b hb hba ha
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' hba
  rw [Nat.cast_add]
  have hu : (0:ℚ) ≤ u := by positivity
  have hb' : (1:ℚ) ≤ b := by exact_mod_cast hb
  have hb0 : (0:ℚ) < b := by linarith
  have hx : 0 < X o s h := by unfold X N;positivity
  have hx' : (0:ℝ) < X o s h := by exact_mod_cast hx
  by_cases ht : 3*X o s h ≤ u ∨ 3*X o s h + T s h (3*X o s h) ≤ b ∨
      T s h b ≤ u ∨ T s h u ≤ b
  · exact tail o s h hs hs' hh hb ha ht
  push Not at ht
  have hz : normX o s h u ≤ 3 := by
    rw [normX,div_le_iff₀ hx']
    exact_mod_cast ht.1.le
  by_cases hl : (u:ℚ)+b ≤ X o s h * alpha o s
  · exact early hb' (by linarith) (.inl hl)
  by_cases hβ : (b:ℚ) ≤ X o s h * beta o s
  · by_cases he : (u:ℚ) ≤ X o s h * kappa o s
    · exact early hb' (by linarith) (.inr ⟨hβ,by linarith⟩)
    apply H.short hu hb0 (n:=beta o s)
    · rw [normX,div_le_iff₀ hx',mul_comm]
      exact_mod_cast hβ
    apply four _ _ hz
    rw [normX,le_div_iff₀ hx',mul_comm]
    exact_mod_cast le_of_not_ge he
  have h₁ : (beta o s : ℝ) ≤ normX o s h b := by
    rw [normX,le_div_iff₀ hx',mul_comm]
    exact_mod_cast le_of_not_ge hβ
  have h₂ : (alpha o s : ℝ) ≤ normX o s h b + normX o s h u := by
    rw [normX,normX,← add_div,le_div_iff₀ hx',mul_comm,add_comm]
    exact_mod_cast le_of_not_ge hl
  have h₃ : 0 ≤ normX o s h u := by unfold normX; positivity
  rcases five _ _ h₃ hz h₁ h₂ (box_height hs hh ht.2.1)
    (box_sum hs hh hu hb0.le ht.2.2.2) with ⟨n,hn,htest⟩|⟨q,hq,hq',htest⟩
  · exact H.short hu hb0 hn htest
  · exact H.chord hu hb0.le hq hq' htest

end Myers.K7.Limit
