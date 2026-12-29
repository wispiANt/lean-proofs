module

public import Myers.SamplingFlags

@[expose] public section

namespace Myers.Sampling

def Packed.ok {n : ℕ} (m : Packed n) : Bool :=
  decide (∀ i j, m.entry i j = m.entry j i) && Myers.Psd.psd n 1 (upper m.entry)

theorem Packed.ok_sound {n : ℕ} {m : Packed n} (h : m.ok) : Checked m.entry := by
  rw [Packed.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1,h.2⟩

end Myers.Sampling
