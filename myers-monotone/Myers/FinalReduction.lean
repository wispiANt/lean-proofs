module

public import Myers.Dense
public import Myers.Sparse

@[expose] public section

/-! After the two unbounded s families, the outstanding analytical
obligation is restricted to 2 ≤ s ≤ 28. -/
namespace Myers
open K7 Payment

theorem final_reduction (three : Lower 3)
    (charges : ∀ h, 3 ≤ h → h ≤ 12 → Certificate h)
    (payments : ∀ h B, (h,B) ∈ Word.cases5 → h ≠ 1 →
      Word.search h B (Word.maxSize h) h (terminal h) = true)
    (rect : Rectangles) (lim : Asymptotic) : Statement := by
  obtain ⟨he,ho⟩ := kernels dense sparse lim rect
  exact complete_of_cases three (fun h hl hu => local_of_cert hu (charges h hl hu)) payments he ho

end Myers
