module
public import Kiraly.Defs

@[expose] public section
namespace Kiraly
variable {n : ℕ}

theorem starPair {h i : C n} (hi : h ≠ i) :
    ∃ p : Equiv.Perm (C n), p one = h ∧ p two = i := by
  let q := Equiv.swap (one : C n) h
  refine ⟨q.trans (Equiv.swap (q two) i), ?_, Equiv.swap_apply_left _ _⟩
  have he : q one = h := Equiv.swap_apply_left _ _
  have hn : q one ≠ q two := q.injective.ne (by simp [one,two])
  rw [he] at hn
  exact (congrArg (Equiv.swap (q two) i) he).trans (Equiv.swap_apply_of_ne_of_ne hn hi)

variable (f : L n → R n → C n)

def lc (h i : C n) (z : Z n) :=
  (mono f h).connectedComponentMk (.inl (.inr (i,z)))

def rc (h : C n) (y : R n) :=
  (mono f h).connectedComponentMk (.inr y)

/-- C(h,i) in the proof. Its use requires distinct coordinates. -/
def star (h i : C n) := lc f h i 0

variable {f} (hf : Agrees f)

theorem edgeEq {i h : C n} {z : Z n} {y : R n} (e : f (.inr (i,z)) y = h) :
    lc f h i z = rc f h y :=
  SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    (show (mono f h).Adj (.inl (.inr (i,z))) (.inr y) from e)

include hf

/-- Without a matching auxiliary entry the chosen color is a surviving star. -/
theorem choices (i : C n) (z : Z n) (p : Equiv.Perm (C n)) (w : Z n)
    (miss : i ≠ p none ∨ z ≠ w) :
    let h := f (.inr (i,z)) (p,w)
    h ≠ i ∧ (h = p one ∨ h = p two) := by
  obtain ⟨j,hj⟩ := p.surjective (f (.inr (i,z)) (p,w))
  have eq := hf (.inr (i,z)) (p,w)
  rw [← hj] at eq ⊢
  simp only [right, Equiv.symm_apply_apply, left] at eq
  split at eq
  · rename_i e
    rcases j with _ | (_ | (_ | a)) <;> simp [symbol] at eq
    exact (miss.elim (fun g => g e) (fun g => g eq)).elim
  · rename_i e
    refine ⟨Ne.symm e, ?_⟩
    rcases j with _ | (_ | (_ | a)) <;> simp [symbol, one, two] at eq ⊢

theorem forced (p : Equiv.Perm (C n)) (w z : Z n) :
    lc f (p one) (p two) z = rc f (p one) (p,w) ∧
    lc f (p two) (p one) z = rc f (p two) (p,w) := by
  have a := choices hf (p two) z p w (.inl (p.injective.ne (by simp [two])))
  have b := choices hf (p one) z p w (.inl (p.injective.ne (by simp [one])))
  exact ⟨edgeEq (a.2.resolve_right a.1), edgeEq (b.2.resolve_left b.1)⟩

theorem inStar {h i : C n} (hi : h ≠ i) (z : Z n) : lc f h i z = star f h i := by
  obtain ⟨p,rfl,rfl⟩ := starPair hi
  exact (forced hf p 0 z).1.trans (forced hf p 0 0).1.symm

theorem triple {h i j : C n} (hi : h ≠ i) (hj : h ≠ j) (ij : i ≠ j) :
    star f h i = star f h j ∨ star f i h = star f i j := by
  obtain ⟨p,rfl,rfl⟩ := starPair hi
  have a := choices hf j 0 p 1 (.inr (by simp))
  have b := forced hf p 1 0
  rcases a.2 with e | e
  · exact .inl (b.1.trans (edgeEq e).symm)
  · exact .inr (b.2.trans (edgeEq e).symm)

end Kiraly
