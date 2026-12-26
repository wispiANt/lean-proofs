module

public import CrossBiased.Strip

@[expose] public section

namespace CrossBiased
variable {n t : ℕ} {p q : ℝ} {A B : Family n}

theorem bias_block (hd : Domain n t p q) (ht : 2 ≤ t)
    (hs : min p q ≤ 2/5 ∨ p+q ≤ 7/8) (ha : Shifted A) (hb : Shifted B)
    (hw : Wins t p q (A,B)) : Block t (A,B) := by
  by_contra hn
  obtain ⟨r⟩ := represent_nonblock hd hw ha hb hn
  have hδ : 1/10 ≤ 1-p-q := by
    rcases hs with h|h
    · rcases min_le_iff.mp h with h|h <;> linarith [hd.2.2.2.1,hd.2.2.2.2.2]
    · linarith
  have he := (strip_dimension hd ht hw r hδ).1
  subst t
  by_cases h : p ≤ 2/5
  · exact strip_small hd hw r h
  by_cases g : q ≤ 2/5
  · have hnb : ¬ Block 2 (B,A) := by
      rintro ⟨S,i,j,hS,he⟩
      exact hn ⟨S,j,i,by omega,Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)⟩
    obtain ⟨r'⟩ := represent_nonblock hd.symm (wins_symm hw) hb ha hnb
    exact strip_small hd.symm (wins_symm hw) r' g
  exact strip_middle hd hw r (hs.resolve_left (mt min_le_iff.mp (not_or.mpr ⟨h,g⟩)))
    (lt_of_not_ge h) (lt_of_not_ge g)

theorem block_theorem : BlockTheorem := by
  intro n t p q hd hr
  by_cases h : t = 1
  · subst t
    exact ⟨_,star_maximum hd⟩
  have ht : 2 ≤ t := by have := hd.1; omega
  rcases hr with h'|h'|h'|h'
  · contradiction
  · exact block_of_shifted hd ht (fun _ ha hb hw => bias_block hd ht (.inl h') ha hb hw)
  · exact block_of_shifted hd ht (fun _ ha hb hw => bias_block hd ht (.inr h') ha hb hw)
  · exact large_t_block hd h'

end CrossBiased
