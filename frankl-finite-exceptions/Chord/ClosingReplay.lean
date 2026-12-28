module

public import Chord.ClosingArithmetic

@[expose] public section

/-! A kernel replay of the same exact rational checker. Evaluating the
integer parts before continuing avoids repeatedly reducing the endpoints
of a box through every ancestor of the subdivision. -/

namespace Chord.RationalBounds

def withNat {T : Type} (n : ℕ) (k : ℕ → T) : T :=
  match n with
  | 0 => k 0
  | i + 1 => k (i + 1)

private theorem withNat_eq {T : Type} (n : ℕ) (k : ℕ → T) : withNat n k = k n := by
  cases n <;> rfl

def withInt {T : Type} (n : ℤ) (k : ℤ → T) : T :=
  match n with
  | .ofNat m => withNat m (fun m => k (.ofNat m))
  | .negSucc m => withNat m (fun m => k (.negSucc m))

private theorem withInt_eq {T : Type} (n : ℤ) (k : ℤ → T) : withInt n k = k n := by
  cases n <;> simp [withInt, withNat_eq]

def withRat {T : Type} (q : ℚ) (k : ℚ → T) : T :=
  withInt q.num fun n => withNat q.den fun d => k (mkRat n d)

private theorem withRat_eq {T : Type} (q : ℚ) (k : ℚ → T) : withRat q k = k q := by
  simp [withRat, withInt_eq, withNat_eq, Rat.mkRat_self]

def withInterval {T : Type} (a : Interval) (k : Interval → T) : T :=
  withRat a.lo fun lo =>
    withRat a.hi fun hi =>
      if a.valid then k ⟨lo, hi, true⟩ else k ⟨lo, hi, false⟩

private theorem withInterval_eq {T : Type} (a : Interval) (k : Interval → T) :
    withInterval a k = k a := by
  rcases a with ⟨lo, hi, valid⟩
  cases valid <;> simp [withInterval, withRat_eq]

def withBox {T : Type} (b : Box) (k : Box → T) : T :=
  withInterval (b 0) fun x => withInterval (b 1) fun y => withInterval (b 2) fun z => k ![x, y, z]

private theorem withBox_eq {T : Type} (b : Box) (k : Box → T) : withBox b k = k b := by
  simp only [withBox, withInterval_eq]
  congr
  funext i
  have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 := by omega
  rcases hi with h | h | h
  · have he : i = 0 := Fin.ext h
    rw [he]
    rfl
  · have he : i = 1 := Fin.ext h
    rw [he]
    rfl
  · have he : i = 2 := Fin.ext h
    rw [he]
    rfl

end Chord.RationalBounds

namespace Chord.RationalBounds

/-- Select the disjunction branches recorded by a certificate. The low bit
chooses the branch and the remaining bits guide any further disjunctions. -/
def Claim.checkChoice (b : Box) (path : ℕ) : Claim → Bool
  | .lt a c => (a.bound b).lt (c.bound b)
  | .le a c => (a.bound b).le (c.bound b)
  | .both a c => a.checkChoice b path && c.checkChoice b path
  | .either a c => if path.testBit 0 then c.checkChoice b (path / 2) else a.checkChoice b (path / 2)

theorem Claim.soundChoice {b : Box} {v : Fin 3 → ℝ} (hv : ∀ i, Holds (b i) (v i))
    (c : Claim) {path : ℕ} (h : c.checkChoice b path = true) : c.eval v := by
  induction c generalizing path with
  | lt a b => exact (a.sound hv).lt (b.sound hv) h
  | le a b => exact (a.sound hv).le (b.sound hv) h
  | both _ _ ha hb =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨ha h₁, hb h₂⟩
  | either _ _ ha hb =>
    rw [Claim.checkChoice] at h
    split at h
    · exact Or.inr (hb h)
    · exact Or.inl (ha h)

inductive Tree
  | leaf (path : ℕ)
  | split (axis : Fin 3) (left right : Tree)

def Tree.check (c : Claim) (b : Box) : Tree → Bool
  | .leaf path => c.checkChoice b path
  | .split i l r => withBox b fun b => l.check c (half b i false) && r.check c (half b i true)

theorem Tree.check_split {c : Claim} {b : Box} {i : Fin 3} {l r : Tree}
    (hl : l.check c (half b i false) = true) (hr : r.check c (half b i true) = true) :
    (Tree.split i l r).check c b = true := by
  simp [Tree.check, withBox_eq, hl, hr]

theorem Tree.sound {c : Claim} {b : Box} {v : Fin 3 → ℝ} (t : Tree)
    (h : t.check c b = true) (hv : inside b v) : c.eval v := by
  induction t generalizing b with
  | leaf path => exact c.soundChoice (fun i _ => hv i) h
  | split i l r ihl ihr =>
    simp only [Tree.check, withBox_eq, Bool.and_eq_true] at h
    rcases inside_half hv i with h₁ | h₂
    · exact ihl h.1 h₁
    · exact ihr h.2 h₂

end Chord.RationalBounds
