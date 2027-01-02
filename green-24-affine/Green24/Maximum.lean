module

public import Green24.Cover
public import Green24.Batch21Part0

@[expose] public section

namespace Green24

namespace Run

theorem coverage : Coverage :=
  cover batch2 batch3 batch4 batch5 batch6 batch7 batch8 batch9 batch10
      batch11 batch12 batch13 batch14 batch15 batch16 batch17 batch18 batch19 batch20 batch21

end Run

/-- Green Problem 24. Both signs of the nonzero step count.
The target is floor(n²/3) + 1 - n, plus one more when n = 7. -/
theorem exact_maximum (n : Nat) (hn : 1 ≤ n) : Maximum n (target n) :=
  maximum_of_pending (Run.pending Run.coverage) n hn

/-- The explicit witness is optimal for the executable enumeration. -/
theorem witness_optimal (n : Nat) (hn : 1 ≤ n) :
    (witness n).Nodup ∧ (witness n).length = n ∧
    (copies (witness n)).length = target n ∧
    ∀ A : List Int, A.Nodup → A.length = n →
      (copies A).length ≤ (copies (witness n)).length := by
  obtain ⟨nd,len,cnt⟩ := attainment n hn
  have value := (counts_iff _ nd _).mp cnt
  refine ⟨nd,len,value,?_⟩
  intro A ha size
  rw [value]
  exact (exact_maximum n hn).1 A ha size _ ((counts_iff _ ha _).mpr rfl)

end Green24
