module
public import Core
@[expose] public section
namespace Stiebitz
variable {V : Type} {n : ℕ}

def stripe (a b : V) (i : ℕ) : V := if i % 2 = 0 then a else b

def domain (z a b : V) (i : Fin (n+1)) (t : V) :=
  t = z ∨ (t = stripe a b i ∧ i.val ≠ n) ∨ (t = stripe b a i ∧ i.val ≠ 0)

def line (z a b : V) (s i : Fin (n+1)) :=
  if i = s then z else if i < s then stripe a b i else stripe b a i

theorem inLine (z a b : V) (s i : Fin (n+1)) : domain z a b i (line z a b s i) := by
  unfold line domain
  split_ifs <;> grind

theorem onLine (z a b : V) (ha : a ≠ z) (hb : b ≠ z)
    (s i : Fin (n+1)) : line z a b s i = z ↔ i = s := by
  unfold line stripe
  split_ifs <;> grind

theorem stepLine (z a b : V) (ha : a ≠ z) (hb : b ≠ z) (hab : a ≠ b)
    (s i j : Fin (n+1)) (h : i.val + 1 = j.val) :
    line z a b s i ≠ line z a b s j := by
  unfold line stripe
  grind

theorem hit (z a b : V) (w : Fin (n+1) → V)
    (hw : ∀ i, domain z a b i (w i))
    (hs : ∀ i j : Fin (n+1), i.val + 1 = j.val → w i ≠ w j) :
    ∃ i, w i = z := by
  by_contra! hn
  have aux (l : ℕ) (hl : l ≤ n) : w ⟨l,by omega⟩ = stripe a b l ∧ l ≠ n := by
    induction l with
    | zero => simpa [domain, hn] using hw ⟨0,by omega⟩
    | succ l ih =>
      have h := hw ⟨l+1,by omega⟩
      have ne := hs ⟨l,by omega⟩ ⟨l+1,by omega⟩ rfl
      have eq : stripe b a (l+1) = stripe a b l := by unfold stripe; split_ifs <;> first | rfl | omega
      rw [(ih (by omega)).1] at ne
      rcases h with h|h|h
      · exact (hn _ h).elim
      · exact h
      · exact (ne (eq.symm.trans h.1.symm)).elim
  exact (aux n le_rfl).2 rfl
end Stiebitz
