module

public import Myers.PaymentDirection

@[expose] public section

/-! The seven searches needed by complete_of_cases. The h=1 check
is used inside searched_of_cases and is therefore absent here. -/
namespace Myers.Payment

theorem dispatch
    (h2 : Word.search 2 2 (Word.maxSize 2) 2 (terminal 2) = true)
    (h3 : Word.search 3 2 (Word.maxSize 3) 3 (terminal 3) = true)
    (h4 : Word.search 4 8 (Word.maxSize 4) 4 (terminal 4) = true)
    (h5 : Word.search 5 14 (Word.maxSize 5) 5 (terminal 5) = true)
    (h6 : Word.search 6 8 (Word.maxSize 6) 6 (terminal 6) = true)
    (h7 : Word.search 7 3 (Word.maxSize 7) 7 (terminal 7) = true)
    (h9 : Word.search 9 11 (Word.maxSize 9) 9 (terminal 9) = true) :
    ∀ h B, (h,B) ∈ Word.cases5 → h ≠ 1 →
      Word.search h B (Word.maxSize h) h (terminal h) = true := by
  intro h B hmem hn
  simp only [Word.cases5, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    hn, false_and, false_or] at hmem
  rcases hmem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h9

end Myers.Payment
