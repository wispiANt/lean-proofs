module

public import Shen.Board
public import Shen.Structure.Staircase.Splits
public import Mathlib.Algebra.Order.Ring.Int

/-! Crossing triples and double normalization of an arbitrary sign board. -/

@[expose] public section

namespace BrualdiShen.Staircase

variable {R C : Type*} {A : R → C → ℤ}

def Cross (A : R → C → ℤ) (x y z : C) : Prop :=
  ∀ u v : ℤ, IsSign u → IsSign v → ∃ i, A i x * A i y = u ∧ A i x * A i z = v

def cuts (A : R → C → ℤ) (x : C) : Set R := {i | A i x = -1}

theorem mulSign {a b : ℤ} (ha : IsSign a) (hb : IsSign b) : IsSign (a*b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> unfold IsSign <;> decide

theorem sqSign {a : ℤ} (ha : IsSign a) : a * a = 1 := by
  rcases ha with rfl | rfl <;> decide

theorem Cross.unflip {x y z : C} {r : R → ℤ} {c : C → ℤ}
    (hr : ∀ i, IsSign (r i)) (hc : ∀ w, IsSign (c w))
    (h : Cross (fun i w => r i * A i w * c w) x y z) : Cross A x y z := by
  intro u v hu hv
  obtain ⟨i, h₁, h₂⟩ := h (u * (c x * c y)) (v * (c x * c z))
    (mulSign hu (mulSign (hc _) (hc _))) (mulSign hv (mulSign (hc _) (hc _)))
  have aux (w : C) (a : ℤ)
      (e : r i * A i x * c x * (r i * A i w * c w) = a * (c x * c w)) :
      A i x * A i w = a := by
    have eq : A i x * A i w * (c x * c w) = a * (c x * c w) := by
      rw [← e]
      calc
        _ = (r i * r i) * (A i x * A i w * (c x * c w)) := by rw [sqSign (hr i), one_mul]
        _ = _ := by ac_rfl
    rcases mulSign (hc x) (hc w) with d | d <;> simpa [d] using eq
  exact ⟨i, aux y u h₁, aux z v h₂⟩

theorem word_sign (hs : ∀ i x, IsSign (A i x)) {x y z : C}
    (h : SingletonWord (cuts A x) (cuts A y) (cuts A z)) :
    ∃ i, A i y = -A i x ∧ A i z = -A i x := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, ?_⟩
  simp only [cuts, Set.mem_ofPred_eq] at hi
  have a := hs i x
  have b := hs i y
  have c := hs i z
  unfold IsSign at a b c
  omega

theorem rooted_of_noCross (hs : ∀ i x, IsSign (A i x))
    (hr : ∃ a, ∀ i, A i a = 1) (hb : ∃ b, ∀ x, A b x = 1)
    (hn : ∀ x y z, ¬ Cross A x y z) : Rooted (cuts A) := by
  obtain ⟨a, ha⟩ := hr
  obtain ⟨b, hb⟩ := hb
  refine ⟨⟨a, by ext i; simp [cuts, ha]⟩, ⟨b, by intro x; simp [cuts, hb]⟩, ?_⟩
  intro x y z hx hy hz
  apply hn x y z
  intro u v hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact ⟨b, by simp [hb]⟩
  · obtain ⟨i, e, f⟩ := word_sign hs hz
    exact ⟨i, by simp [e, f, sqSign (hs i z)]⟩
  · obtain ⟨i, e, f⟩ := word_sign hs hy
    exact ⟨i, by simp [e, f, sqSign (hs i y)]⟩
  · obtain ⟨i, e, f⟩ := word_sign hs hx
    exact ⟨i, by simp [e, f, sqSign (hs i x)]⟩

theorem normalize (hs : ∀ i x, IsSign (A i x)) (b : R) (a : C)
    (hn : ∀ x y z, ¬ Cross A x y z) :
    ∃ (r : R → ℤ) (c : C → ℤ), (∀ i, IsSign (r i)) ∧ (∀ x, IsSign (c x)) ∧
      Rooted (cuts (fun i x => r i * A i x * c x)) := by
  let r := fun i => A i a
  let c := fun x => r b * A b x
  have hr (i) : IsSign (r i) := hs i a
  have hc (x) : IsSign (c x) := mulSign (hr b) (hs b x)
  refine ⟨r, c, hr, hc, rooted_of_noCross (fun i x =>
    mulSign (mulSign (hr i) (hs i x)) (hc x)) ⟨a, ?_⟩ ⟨b, ?_⟩ ?_⟩
  · intro i
    simp [r, c, sqSign (hs i a), sqSign (hs b a)]
  · intro x
    exact sqSign (hc x)
  exact fun x y z h => hn x y z (h.unflip hr hc)

variable {m n : ℕ} {B : Board m n}

theorem staircase_of_orientable (hs : ∀ i x, IsSign (B i x))
    {r : Fin m → ℤ} {c : Fin n → ℤ} (hr : ∀ i, IsSign (r i)) (hc : ∀ x, IsSign (c x))
    (ho : Orientable (cuts (fun i x => r i * B i x * c x))) : SignedStaircase B := by
  classical
  let s := cuts (fun i x => r i * B i x * c x)
  obtain ⟨t, ht, hchain⟩ := ho
  let d := fun x => if t x = s x then c x else -c x
  have hd (x) : IsSign (d x) := by
    dsimp [d]
    split
    · exact hc x
    rcases hc x with h | h <;> simp [IsSign, h]
  have eq (x) : {i | r i * B i x * d x = -1} = t x := by
    by_cases h : t x = s x
    · simp [d, h, s, cuts]
    have h' : t x = (s x)ᶜ := (ht x).resolve_left h
    ext i
    simp only [d, ite_eq_right h, Set.mem_ofPred_eq, mul_neg]
    rw [h']
    change -(r i * B i x * c x) = -1 ↔ ¬ r i * B i x * c x = -1
    rcases mulSign (mulSign (hr i) (hs i x)) (hc x) with e | e <;> omega
  exact ⟨r, d, hr, hd, fun x y => by dsimp only; rw [eq, eq]; exact hchain x y⟩

/-- A three-by-four pattern up to row and column signs. -/
def Exceptional (A : R → C → ℤ) : Prop :=
  ∃ (r : R → ℤ) (c : C → ℤ), (∀ i, IsSign (r i)) ∧ (∀ x, IsSign (c x)) ∧
    let s := cuts (fun i x => r i * A i x * c x)
    Rooted s ∧ ∃ x y z, Fork s x y z

theorem classify (hs : ∀ i x, IsSign (B i x)) (b : Fin m) (a : Fin n)
    (hn : ∀ x y z, ¬ Cross B x y z) :
    SignedStaircase B ∨ Exceptional B := by
  obtain ⟨r, c, hr, hc, h⟩ := normalize hs b a hn
  rcases h.classify with ho | ⟨x, y, z, f, _⟩
  · exact .inl (staircase_of_orientable hs hr hc ho)
  exact .inr ⟨r, c, hr, hc, h, x, y, z, f⟩

end BrualdiShen.Staircase
