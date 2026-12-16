module

public import FT
public import Width

@[expose] public section

open Module Finset
open scoped Classical
namespace FT
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {r : ℕ} {k : Fin r → ℕ}

local notation "n" => finrank K V

variable (F : ∀ i, Finset (Gr K V (k i)))

/-- Frankl–Tokushige (2016), Conjecture 8.1. -/
theorem mixed_bound (hr : 2 ≤ r)
    (hrank : ∀ i, 1 ≤ k i ∧ k i < n)
    (hdim : ∀ i, r * k i ≤ (r-1) * n)
    (hc : CrossIntersecting F) :
    (∏ i, (F i).card) ≤ ∏ i, gaussian K (n-1) (k i-1) :=
  (frankl_tokushige F hr hrank hdim hc).1

/-- Classification at the sharp mixed-rank bound. -/
theorem mixed_equality (hr : 2 ≤ r)
    (hrank : ∀ i, 1 ≤ k i ∧ k i < n)
    (hdim : ∀ i, r * k i ≤ (r-1) * n)
    (hc : CrossIntersecting F) :
    (∏ i, (F i).card) = (∏ i, gaussian K (n-1) (k i-1)) ↔ Extremal F :=
  (frankl_tokushige F hr hrank hdim hc).2

/-- Every line supplies an extremizer, for any admissible rank vector. -/
theorem star_attains (k : Fin r → ℕ) (P : Gr K V 1) (hr : 2 ≤ r)
    (hrank : ∀ i, 1 ≤ k i ∧ k i < n)
    (hdim : ∀ i, r * k i ≤ (r-1) * n) :
    CrossIntersecting (k := k) (fun i => star (k i) P.val) ∧
    (∏ i, (star (k i) P.val).card) = ∏ i, gaussian K (n-1) (k i-1) := by
  have he : Extremal (k := k) (fun i => star (k i) P.val) := .inl ⟨P, fun _ => rfl⟩
  have hc := extremal_cross _ he
  exact ⟨hc, (mixed_equality _ hr hrank hdim hc).mpr he⟩

variable {a : ℕ}

/-- Both slots can use the entire level inside any fixed hyperplane at half rank. -/
theorem hyperplane_attains (D : Submodule K V) (hD : finrank K D + 1 = n)
    (ha : 1 ≤ a) (hh : 2 * a = n) :
    CrossIntersecting (k := fun _ : Fin 2 => a) (fun _ => inside a D) ∧
    (inside a D).card ^ 2 = gaussian K (n-1) (a-1) ^ 2 := by
  have he : Extremal (k := fun _ : Fin 2 => a) (fun _ => inside a D) :=
    .inr ⟨rfl, D, hD, fun _ => ⟨hh, rfl⟩⟩
  have hc := extremal_cross _ he
  refine ⟨hc, ?_⟩
  simpa using (mixed_equality _ (by decide) (fun _ => ⟨ha, by omega⟩)
    (fun _ => by omega) hc).mpr he

variable (G : Fin r → Finset (Gr K V a))

/-- Shimizu–Tokushige Conjecture 2, specializing only the ranks. -/
theorem shimizu_tokushige (hr : 2 ≤ r) (ha : 1 ≤ a) (han : a < n)
    (hdim : r * a ≤ (r-1) * n) (hc : CrossIntersecting (k := fun _ => a) G) :
    (∏ i, (G i).card) ≤ gaussian K (n-1) (a-1) ^ r := by
  simpa using mixed_bound (k := fun _ => a) G hr (fun _ => ⟨ha, han⟩) (fun _ => hdim) hc

/-- The common hyperplane alternative survives precisely at the two-slot boundary. -/
theorem shimizu_tokushige_equality (hr : 2 ≤ r) (ha : 1 ≤ a) (han : a < n)
    (hdim : r * a ≤ (r-1) * n) (hc : CrossIntersecting (k := fun _ => a) G) :
    (∏ i, (G i).card) = gaussian K (n-1) (a-1) ^ r ↔
      (∃ P : Gr K V 1, ∀ i, G i = star a P.val) ∨
      (r = 2 ∧ 2 * a = n ∧ ∃ D : Submodule K V, finrank K D + 1 = n ∧
        ∀ i, G i = inside a D) := by
  have h := mixed_equality (k := fun _ => a) G hr (fun _ => ⟨ha, han⟩) (fun _ => hdim) hc
  simp only [prod_const, card_univ, Fintype.card_fin, Extremal] at h
  rw [h]
  apply or_congr_right
  constructor
  · rintro ⟨hr', D, hD, hG⟩
    exact ⟨hr', (hG ⟨0, by omega⟩).1, D, hD, fun i => (hG i).2⟩
  · rintro ⟨hr', hh, D, hD, hG⟩
    exact ⟨hr', D, hD, fun i => ⟨hh, hG i⟩⟩

end FT
