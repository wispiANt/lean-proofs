module
public import Kiraly.Lower
public import Kiraly.Cover

public section
namespace Kiraly

theorem lower {n : ℕ} {f : L n → R n → C n} (hf : Agrees f) :
    ∀ T, Covers f T → 2*n + 2 ≤ T.card :=
  transfer f left right hf obstruction

theorem exactOrdered {n : ℕ} {f : L n → R n → C n} (hf : Agrees f) :
    Minimum f (2*n + 2) := by
  obtain ⟨T,ht,hc⟩ := upper hf
  exact ⟨lower hf,T,ht,hc.antisymm (lower hf T ht)⟩

end Kiraly
