module

public import Tuza32.FiniteDesign

@[expose] public section

open Finset

namespace Tuza32.Finite

variable {n : ℕ}

/-- The anchor has class zero; the bit mask selects the other labels of class one. -/
def maskLabels (n anchor mask : ℕ) (v : Fin n) : Fin 3 :=
  if v.val = anchor then 0 else if mask.testBit v.val then 1 else 2

open scoped Classical
noncomputable section

variable {adj : Fin n → Fin n → Prop}

/-- From a verified block list and loss certificate to the integer packing target. -/
theorem loss_case (hT : IsTournament adj) {x : Fin n} {a : ℕ} (hx : outdeg adj x = a)
    (bs : List (Block n)) (hbs : edgeCheck bs = true) (lab : Fin n → Fin 3)
    (hlab : ∀ c, (univ.filter fun v => lab v = c).card = ![1, a, n - 1 - a] c)
    (hcanon : ∀ c, (univ.filter fun v => labels n a v = c).card = ![1, a, n - 1 - a] c)
    (hp : profilesOK lab (bs.map verts) = true)
    {C v target s lam : ℕ} {w : Fin 6 → ℕ}
    (hw : ∀ j, weight lab (bs.map verts) j = w j)
    (hy : (v : ℚ) * ∑ j : Fin 4, (yA adj x j : ℚ) ≤ C)
    (hcert : LossCert (fun j : Fin 4 => NA n a j) w C v target s lam) :
    ∃ P, IsPacking adj P ∧ target + 1 ≤ P.card := by
  obtain ⟨P, hP, hW⟩ := weighted_bound hT hx lab hlab hcanon (bs.map verts) (edgeCheck_sound hbs) hp
  simp only [hw] at hW
  rw [weighted_sub_loss] at hW
  have h := (lossCert_sound hcert hy).trans_le hW
  have h' : target < P.card := by exact_mod_cast h
  exact ⟨P, hP, by omega⟩

/-- A positive integer-weighted combination of two colorings proves the
packing target when its scaled mean is above `target`. -/
theorem two_loss_case (hT : IsTournament adj) {x : Fin n} {a : ℕ} (hx : outdeg adj x = a)
    (bs : List (Block n)) (hbs : edgeCheck bs = true) (lab₀ lab₁ : Fin n → Fin 3)
    (hlab₀ : ∀ c, (univ.filter fun v => lab₀ v = c).card = ![1, a, n - 1 - a] c)
    (hlab₁ : ∀ c, (univ.filter fun v => lab₁ v = c).card = ![1, a, n - 1 - a] c)
    (hcanon : ∀ c, (univ.filter fun v => labels n a v = c).card = ![1, a, n - 1 - a] c)
    (hp₀ : profilesOK lab₀ (bs.map verts) = true) (hp₁ : profilesOK lab₁ (bs.map verts) = true)
    {C v target s lam k₀ k₁ : ℕ} {w : Fin 6 → ℕ}
    (hw : ∀ j, k₀ * weight lab₀ (bs.map verts) j + k₁ * weight lab₁ (bs.map verts) j = w j)
    (hy : (v : ℚ) * ∑ j : Fin 4, (yA adj x j : ℚ) ≤ C)
    (hcert : LossCert (fun j : Fin 4 => NA n a j) w C v ((k₀ + k₁) * target) s lam) :
    ∃ P, IsPacking adj P ∧ target + 1 ≤ P.card := by
  obtain ⟨P₀, hP₀, hW₀⟩ := weighted_bound hT hx lab₀ hlab₀ hcanon (bs.map verts) (edgeCheck_sound hbs) hp₀
  obtain ⟨P₁, hP₁, hW₁⟩ := weighted_bound hT hx lab₁ hlab₁ hcanon (bs.map verts) (edgeCheck_sound hbs) hp₁
  have e : ∑ j, (w j : ℚ) * lbc adj x n a j =
      (k₀ : ℚ) * (∑ j, (weight lab₀ (bs.map verts) j : ℚ) * lbc adj x n a j) +
      (k₁ : ℚ) * (∑ j, (weight lab₁ (bs.map verts) j : ℚ) * lbc adj x n a j) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← hw, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    ring
  have hl := lossCert_sound hcert hy
  rw [← weighted_sub_loss] at hl
  rw [e, Nat.cast_mul, Nat.cast_add] at hl
  by_cases h₀ : target + 1 ≤ P₀.card
  · exact ⟨P₀, hP₀, h₀⟩
  by_cases h₁ : target + 1 ≤ P₁.card
  · exact ⟨P₁, hP₁, h₁⟩
  have hp0 : (P₀.card : ℚ) ≤ target := by exact_mod_cast (show P₀.card ≤ target by omega)
  have hp1 : (P₁.card : ℚ) ≤ target := by exact_mod_cast (show P₁.card ≤ target by omega)
  have hi0 := mul_le_mul_of_nonneg_left (hW₀.trans hp0) (Nat.cast_nonneg k₀ : (0 : ℚ) ≤ k₀)
  have hi1 := mul_le_mul_of_nonneg_left (hW₁.trans hp1) (Nat.cast_nonneg k₁ : (0 : ℚ) ≤ k₁)
  exfalso
  linarith

/-- The older small even cases select an anchor in the most cycles. -/
theorem maxCycle_reduce (n g : ℕ) (hn : 0 < n) (he : n % 2 = 0)
    (h : ∀ (adj : Fin n → Fin n → Prop), IsTournament adj → ∀ x,
      (∀ z, (cycAt adj z).card ≤ (cycAt adj x).card) → n / 2 ≤ outdeg adj x →
      ∃ P, IsPacking adj P ∧ g ≤ P.card) : NuLB n g := by
  intro adj hT
  have hn' : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  obtain ⟨x, -, hx⟩ := exists_max_image univ (fun z => (cycAt adj z).card) hn'
  by_cases ha : n / 2 ≤ outdeg adj x
  · exact h adj hT x (fun z => hx z (mem_univ _)) ha
  · have hr := outdeg_rev hT x
    obtain ⟨P, hp, hc⟩ := h (rev adj) hT.rev x (fun z => by simpa only [cycAt_rev] using hx z (mem_univ _)) (by omega)
    obtain ⟨hp', hc'⟩ := packing_of_rev hp
    exact ⟨_, hp', by omega⟩

end
end Tuza32.Finite
