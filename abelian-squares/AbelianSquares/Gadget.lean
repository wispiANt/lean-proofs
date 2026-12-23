module

public import AbelianSquares.Nesting

@[expose] public section

/-! An explicit gadget. Pairs `(a, b)` of numbers below `3 ^ m` whose base-3 digits differ in every
place. The digit pairs `(ξ, η)` for the digits 0, 1, 2 are `(0,0), (1,0), (2,1)`. Their six
differences are distinct modulo 3, so all `6 ^ m` pairs give distinct differences. This adapts Katz and
Tao’s example (arXiv:math/9906097v3, pp. 2–3), a variant of an example of Ruzsa. -/

namespace AbelianSquares

/-- The second coordinate of a point: digits 0, 1, 2 become 0, 0, 1. -/
def hgt : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, n => 3 * hgt m (n / 3) + if n % 3 = 2 then 1 else 0

/-- The second coordinate of a sum of two points: digit sums 1, 2, 3 become 0, 1, 1. -/
def mid : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, n => 3 * mid m ((n - 1) / 3) + if (n - 1) % 3 = 0 then 0 else 1

/-- Pairs of distinct digits. -/
def digitPairs : Finset (ℕ × ℕ) := {(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)}

/-- Pairs below `3 ^ m` whose digits differ in every place. -/
def pairs : ℕ → Finset (ℕ × ℕ)
  | 0 => {(0, 0)}
  | m + 1 => (pairs m ×ˢ digitPairs).image fun x => (3 * x.1.1 + x.2.1, 3 * x.1.2 + x.2.2)

lemma mem_digitPairs {x : ℕ × ℕ} (h : x ∈ digitPairs) :
    (x.1 = 0 ∧ x.2 = 1) ∨ (x.1 = 0 ∧ x.2 = 2) ∨ (x.1 = 1 ∧ x.2 = 0) ∨ (x.1 = 1 ∧ x.2 = 2) ∨
    (x.1 = 2 ∧ x.2 = 0) ∨ (x.1 = 2 ∧ x.2 = 1) := by
  simpa [digitPairs, Prod.ext_iff] using h

lemma hgt_lt (m n : ℕ) : hgt m n < 3 ^ m := by
  induction m generalizing n with
  | zero => simp [hgt]
  | succ m ih => have := ih (n / 3); rw [hgt, pow_succ]; split <;> omega

lemma mid_lt (m n : ℕ) : mid m n < 3 ^ m := by
  induction m generalizing n with
  | zero => simp [mid]
  | succ m ih => have := ih ((n - 1) / 3); rw [mid, pow_succ]; split <;> omega

lemma hgt_digit (m a α : ℕ) (hα : α < 3) :
    hgt (m + 1) (3 * a + α) = 3 * hgt m a + if α = 2 then 1 else 0 := by
  rw [hgt, show (3 * a + α) / 3 = a by omega, show (3 * a + α) % 3 = α by omega]

lemma pairs_spec (m : ℕ) : ∀ x ∈ pairs m, x.1 < 3 ^ m ∧ x.2 < 3 ^ m ∧
    mid m (x.1 + x.2) = hgt m x.1 + hgt m x.2 := by
  induction m with
  | zero => intro x hx; rw [pairs, Finset.mem_singleton] at hx; subst hx; simp [mid, hgt]
  | succ m ih =>
    intro x hx
    obtain ⟨⟨⟨a, b⟩, ⟨α, β⟩⟩, h, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_product] at h
    obtain ⟨h1, h2, h3⟩ := ih _ h.1
    have hd := mem_digitPairs h.2
    simp only at h1 h2 h3 hd ⊢
    refine ⟨by rw [pow_succ]; omega, by rw [pow_succ]; omega, ?_⟩
    rw [hgt_digit _ _ _ (by omega), hgt_digit _ _ _ (by omega), mid,
      show (3 * a + α + (3 * b + β) - 1) / 3 = a + b by omega,
      show (3 * a + α + (3 * b + β) - 1) % 3 = α + β - 1 by omega, h3]
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp <;> ring

/-- All pairs have distinct differences. -/
lemma pairs_inj (m : ℕ) : ∀ x ∈ pairs m, ∀ y ∈ pairs m, (x.2 : ℤ) - x.1 = y.2 - y.1 →
    (hgt m x.2 : ℤ) - hgt m x.1 = hgt m y.2 - hgt m y.1 → x = y := by
  induction m with
  | zero => intro x hx y hy _ _; rw [pairs, Finset.mem_singleton] at hx hy; rw [hx, hy]
  | succ m ih =>
    intro x hx y hy
    obtain ⟨⟨⟨a, b⟩, ⟨α, β⟩⟩, h, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨⟨⟨a', b'⟩, ⟨α', β'⟩⟩, h', rfl⟩ := Finset.mem_image.1 hy
    rw [Finset.mem_product] at h h'
    have hd := mem_digitPairs h.2
    have hd' := mem_digitPairs h'.2
    have IH := ih _ h.1 _ h'.1
    simp only at hd hd' IH ⊢
    rw [hgt_digit _ _ _ (by omega), hgt_digit _ _ _ (by omega), hgt_digit _ _ _ (by omega),
      hgt_digit _ _ _ (by omega)]
    intro e1 e2
    push_cast at e1 e2
    have key : α = α' ∧ β = β' ∧ (b : ℤ) - a = b' - a' ∧
        (hgt m b : ℤ) - hgt m a = hgt m b' - hgt m a' := by
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hd' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp at e1 e2 ⊢ <;> omega
    obtain ⟨rfl, rfl, k1, k2⟩ := key
    have := IH k1 k2
    simp only [Prod.mk.injEq] at this
    rw [this.1, this.2]

lemma pairs_card (m : ℕ) : (pairs m).card = 6 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pairs, Finset.card_image_of_injOn, Finset.card_product, ih, pow_succ]; · rfl
    rintro ⟨⟨a, b⟩, ⟨α, β⟩⟩ h ⟨⟨a', b'⟩, ⟨α', β'⟩⟩ h' e
    rw [Finset.mem_coe, Finset.mem_product] at h h'
    have hd := mem_digitPairs h.2
    have hd' := mem_digitPairs h'.2
    simp only [Prod.mk.injEq] at hd hd' e ⊢
    omega

/-- The gadget function: three stretches of length `2 * 3 ^ m`, holding the points `2a`, `a + b`
and `2b`. -/
def gad (m t : ℕ) : ℤ :=
  if t < 2 * 3 ^ m then 2 * hgt m (t / 2)
  else if t < 4 * 3 ^ m then mid m (t - 2 * 3 ^ m)
  else if t < 6 * 3 ^ m then 2 * hgt m ((t - 4 * 3 ^ m) / 2)
  else 0

/-- The realised pairs of the gadget. -/
def gadPairs (m : ℕ) : Finset (ℕ × ℤ) :=
  (pairs m).image fun x => (x.2 + 2 * 3 ^ m - x.1, (hgt m x.2 : ℤ) - hgt m x.1)

lemma gad_range (m t : ℕ) : 0 ≤ gad m t ∧ gad m t ≤ 2 * 3 ^ m := by
  have h1 := hgt_lt m (t / 2)
  have h2 := mid_lt m (t - 2 * 3 ^ m)
  have h3 := hgt_lt m ((t - 4 * 3 ^ m) / 2)
  zify at h1 h2 h3
  unfold gad
  split_ifs <;> constructor <;> omega

lemma gadPairs_card (m : ℕ) : (gadPairs m).card = 6 ^ m := by
  rw [gadPairs, Finset.card_image_of_injOn, pairs_card]
  intro x hx y hy e
  have h1 := pairs_spec m x hx
  have h2 := pairs_spec m y hy
  simp only [Prod.mk.injEq] at e
  exact pairs_inj m x hx y hy (by omega) e.2

theorem gadget (m : ℕ) : Gadget (gad m) (6 * 3 ^ m) (2 * 3 ^ m) (2 * 3 ^ m) (gadPairs m) := by
  have hN : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · intro i
    have h1 := gad_range m i
    have h2 := gad_range m (i + 1)
    push_cast
    rw [abs_le]; constructor <;> linarith
  · intro s hs
    obtain ⟨⟨a, b⟩, hx, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨h1, h2, h3⟩ := pairs_spec m _ hx
    simp only at h1 h2 h3 ⊢
    refine ⟨by omega, 2 * a, by omega, ?_, ?_⟩
    · rw [show 2 * a + (b + 2 * 3 ^ m - a) = a + b + 2 * 3 ^ m by omega, gad, gad,
        ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
        show a + b + 2 * 3 ^ m - 2 * 3 ^ m = a + b by omega, h3, show 2 * a / 2 = a by omega]
      push_cast; ring
    · rw [show 2 * a + 2 * (b + 2 * 3 ^ m - a) = 2 * b + 4 * 3 ^ m by omega, gad, gad,
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        ite_eq_left (by omega),
        show (2 * b + 4 * 3 ^ m - 4 * 3 ^ m) / 2 = b by omega, show 2 * a / 2 = a by omega]
      ring
  · intro s hs s' hs' _
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hs'
    have h1 := hgt_lt m x.2
    have h2 := hgt_lt m y.1
    zify at h1 h2
    push_cast
    omega

/-- Explicit lengths: a binary word of length `4 * 3 ^ m * (6 * 3 ^ m) ^ (j + 1)` can have at least
`6 ^ (m * j)` nonequivalent abelian squares. -/
theorem explicit_bound (m j : ℕ) (hj : 1 ≤ j) :
    6 ^ (m * j) ≤ SQ (4 * 3 ^ m * (6 * 3 ^ m) ^ (j + 1)) 2 := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h := nesting (gadget m) j
  rw [gadPairs_card, ← pow_mul] at h
  convert h using 2
  ring

end AbelianSquares
