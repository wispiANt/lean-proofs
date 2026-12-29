module

public import Myers.SamplingCheckPSD
public import Myers.SamplingElim

@[expose] public section

namespace Myers.Sampling
open Myers.Psd

theorem join72 {m : Packed 72} {u v : List (List ℤ)} {p : ℤ}
    (hs : ∀ i j, m.entry i j = m.entry j i)
    (hu : upper m.entry = u) (ha : advance 16 1 u = some (p,v))
    (hp : psd 56 p v = true) : m.ok = true := by
  rw [Packed.ok, Bool.and_eq_true, decide_eq_true_eq, hu]
  exact ⟨hs, advance_sound (k := 56) ha hp⟩

end Myers.Sampling
