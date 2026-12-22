module

public import EH26.Lower85.Square

/-! Leaf paths as ideals, block masks as interval hulls of the actual leaf ideals,
and the forced square of a common test. -/

@[expose] public section
namespace Count
open scoped Classical

structure Walk (A B : Nat) (y : Nat → Nat) : Prop where
  start : y 0 = 0
  stop : y (A+B) = A
  step : ∀ t < A+B, y t ≤ y (t+1) ∧ y (t+1) ≤ y t + 1

variable {A B : Nat} {y : Nat → Nat}

theorem Walk.gap (h : Walk A B y) {t t' : Nat} (a : t ≤ t') (b : t' ≤ A+B) :
    y t ≤ y t' ∧ y t' + t ≤ y t + t' := by
  induction a with
  | refl => omega
  | @step c hc ih =>
    have := h.step c (by omega); have := ih (by omega)
    show y t ≤ y (c+1) ∧ y (c+1) + t ≤ y t + (c+1)
    omega

/-- The cells below the path, extended by all cells with i ≤ 0 or k ≤ 0. -/
def ideal (A B : Nat) (y : Nat → Nat) : Rel := fun i k =>
  i ≤ 0 ∨ k ≤ 0 ∨ (inside A i ∧ inside B k ∧ i ≤ (y ((B:Int) + i - k).toNat : Nat))

theorem ideal_down (h : Walk A B y) {i k i' k' : Int} (a : i' ≤ i) (b : k' ≤ k)
    (t : ideal A B y i k) : ideal A B y i' k' := by
  unfold ideal inside at *
  by_cases p : i' ≤ 0
  · exact .inl p
  by_cases q : k' ≤ 0
  · exact .inr (.inl q)
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c⟩ := (t.resolve_left (by omega)).resolve_left (by omega)
  refine .inr (.inr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩)
  -- lower i first, then lower k
  have u := h.gap (t := ((B:Int)+i'-k).toNat) (t' := ((B:Int)+i-k).toNat)
  have v := h.gap (t := ((B:Int)+i'-k).toNat) (t' := ((B:Int)+i'-k').toNat) (by omega) (by omega)
  by_cases s : 0 ≤ (B:Int)+i'-k
  · have := u (by omega) (by omega); omega
  · omega

section Hull
variable {ι β : Type} (A B) (is : List ι) (w : ι → Rat) (g : ι → β) (y : ι → Nat → Nat)

def lower (b : β) : Rel := fun i k => ∀ z ∈ is, 0 < w z → g z = b → ideal A B (y z) i k
def upper (b : β) : Rel := fun i k => ∃ z ∈ is, 0 < w z ∧ g z = b ∧ ideal A B (y z) i k

variable {A B is w g y} (h : ∀ z ∈ is, 0 < w z → Walk A B (y z))
include h

theorem hull_mask {b : β} (ne : ∃ z ∈ is, 0 < w z ∧ g z = b) :
    Mask (lower A B is w g y b) (upper A B is w g y b) where
  sub := fun t => let ⟨z, a, p, e⟩ := ne; ⟨z, a, p, e, t z a p e⟩
  dlo := fun a b t z hz p e => ideal_down (h z hz p) a b (t z hz p e)
  dhi := fun a b ⟨z, hz, p, e, t⟩ => ⟨z, hz, p, e, ideal_down (h z hz p) a b t⟩

omit h in
theorem hull_framed (b : β) : Framed A B (lower A B is w g y b) (upper A B is w g y b) := by
  rintro i k o ⟨z, _, _, _, t⟩ z' _ _ _
  unfold ideal at *
  rcases t with t | t | t
  · exact .inl t
  · exact .inr (.inl t)
  · rcases o with o | o
    · exact absurd t.1 o
    · exact absurd t.2.1 o

/-- A common test of difference j is seen by every grid of spacing r ≤ j. -/
theorem seen {c d : β} (nc : ∃ z ∈ is, 0 < w z ∧ g z = c) (nd : ∃ z ∈ is, 0 < w z ∧ g z = d)
    {t X j : Nat} (ht : t ≤ A+B)
    (low : ∀ z ∈ is, 0 < w z → g z = c → y z t ≤ X)
    (high : ∀ z ∈ is, 0 < w z → g z = d → X + j ≤ y z t)
    {r s u : Nat} (hr : r ≤ j) (hs : s < r) (hu : u < r) :
    ∃ i ∈ cols A r s, ∃ k ∈ rows B r u,
      ¬ upper A B is w g y c i k ∧ lower A B is w g y d i k := by
  obtain ⟨p, hp, wp, ep⟩ := nc
  obtain ⟨q, hq, wq, eq⟩ := nd
  have p1 := (h p hp wp).gap (t := t) (t' := A+B) ht (Nat.le_refl _)
  have p2 := (h p hp wp).stop
  have p3 := low p hp wp ep
  have q1 := (h q hq wq).gap (t := t) (t' := A+B) ht (Nat.le_refl _)
  have q2 := (h q hq wq).stop
  have q3 := high q hq wq eq
  have q4 := (h q hq wq).gap (t := 0) (t' := t) (Nat.zero_le _) ht
  have q5 := (h q hq wq).start
  obtain ⟨Z, hZ⟩ : ∃ Z, Z + t = B + X := ⟨B + X - t, by omega⟩
  obtain ⟨i, hi, i1, i2⟩ := cols_hit (X := X) (A := A) hs hr (by omega)
  obtain ⟨k, hk, k1, k2⟩ := rows_hit (Z := Z) (B := B) hu hr (by omega)
  refine ⟨i, hi, k, hk, ?_, ?_⟩
  · rintro ⟨z, hz, wz, ez, m⟩
    unfold ideal inside at m
    have l := low z hz wz ez
    have m := ((m.resolve_left (by omega)).resolve_left (by omega)).2.2
    rcases Nat.le_total t ((B:Int)+i-k).toNat with o | o
    · have := (h z hz wz).gap o (by omega); omega
    · have := (h z hz wz).gap o ht; omega
  · intro z hz wz ez
    have l := high z hz wz ez
    refine .inr (.inr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩)
    rcases Nat.le_total t ((B:Int)+i-k).toNat with o | o
    · have := (h z hz wz).gap o (by omega); omega
    · have := (h z hz wz).gap o ht; omega
end Hull

end Count
