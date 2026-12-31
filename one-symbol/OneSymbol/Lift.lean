module
public import OneSymbol.Labels

@[expose] public noncomputable section
namespace OneSymbol
open Finset
variable {n k l : ℕ} {F : Finset (Fin n → Fin k)}

theorem outside_zero (e : Letters k l) (d : ℕ) (A V : Finset (Fin n))
    (u : Fin n → Fin l) (w : F → RF n l) (h : Before e d A.card w)
    (hv : V.card = d) (ha : ¬ A ⊆ V) : moment w V (test e A u) = 0 := by
  obtain ⟨i,hi,hn⟩ := not_subset.mp ha
  have he := h V (A.erase i) u (.inr ⟨hv,card_erase_lt_of_mem hi⟩)
  refine (moment_ext w V ?_).trans he
  intro j hj
  have hji : j ≠ i := by rintro rfl; contradiction
  simp [test,marked,hji]

/-- The first nonvanishing differentiated block is the undifferentiated
block of another vector in the same filtration level. -/
theorem labelled_lift [NeZero l] (e : Letters k l) (d : ℕ) (A : Finset (Fin n))
    (u : Fin n → Fin l) (w : F → RF n l) (h : Before e d A.card w) :
    ∃ y : F → RF n l, Low d y ∧ ∀ V : Finset (Fin n), V.card = d →
      moment w V (test e A u) = moment y V (generic e) := by
  induction A using Finset.induction_on generalizing w with
  | empty =>
    refine ⟨w,before_low e h,fun V _ => moment_ext _ _ ?_⟩
    intro i _
    simp [test,marked]
  | @insert i A hi ih =>
    have h' := h
    rw [card_insert_of_notMem hi] at h'
    obtain ⟨y,hy,ey⟩ := ih _ (before_diff e h' i (u i))
    refine ⟨-y, ?_, ?_⟩
    · intro V hv v
      simpa [moment] using congrArg Neg.neg (hy V hv v)
    intro V hv
    have hm := test_step e A V u w i (u i) (h' V A u (.inr ⟨hv,by omega⟩))
    rw [ey V hv, Function.update_eq_self] at hm
    have neg : moment (-y) V (generic e) = -moment y V (generic e) := by simp [moment]
    rw [neg,hm]
    by_cases hin : i ∈ V
    · simp [hin, hi]
    · rw [outside_zero e d _ _ _ _ h hv (fun hs => hin (hs (mem_insert_self _ _)))]
      simp [hin]

end OneSymbol
