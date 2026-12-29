module

public import Myers.Reflection
public import Myers.Deletion
public import Myers.Small

@[expose] public section

namespace Myers.Three
open Finset

theorem lower
    (triangles : ∀ {n : ℕ} (π : Equiv.Perm (Fin n)), 37 ≤ n → First π →
      tot (Blue π) 2 univ ≤ tot (Blue π) 3 univ + triangleCap (n/3) (n%3))
    (rows : ∀ {n : ℕ} (π : Equiv.Perm (Fin n)), 37 ≤ n → Certified π) :
    Lower 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro π
    by_cases hs : n ≤ 36
    · exact Small.small π hs
    have hn : 37 ≤ n := by omega
    obtain ⟨σ,he,hm⟩ := orient π
    rw [← hm]
    by_contra! hf
    have h : First σ := ⟨hf, ih⟩
    exact hf.not_ge (exclude_large σ hn (h.nonzero σ (by omega)) he
      (triangles σ hn h) (rows σ hn))
end Myers.Three
