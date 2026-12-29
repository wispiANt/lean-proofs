module

public import Myers.Continuum
public import Myers.LimitJoin
public import Myers.LimitRect

@[expose] public section

namespace Myers.K7.Limit

theorem asymptotic : Asymptotic := by
  intro o s h hs hs' hh
  obtain ⟨four,five⟩ := rectangles o s hs hs'
  exact from_estimates o s h hs hs' hh (A_bound o s h hs) four five

end Myers.K7.Limit
