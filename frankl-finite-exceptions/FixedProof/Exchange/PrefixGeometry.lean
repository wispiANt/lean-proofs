module

public import FixedProof.Exchange.Model
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-! Size bounds and existence of disjoint partner orders throughout the rectangle. -/

open Finset
open scoped BigOperators Classical

namespace Exchange

theorem card_orderPrefix {M : ℕ} (w : Equiv.Perm (Fin M)) {a : ℤ}
    (ha : 0 ≤ a) (hM : a ≤ M) : ((orderPrefix w a).card : ℤ) = a := by
  have hn (n : ℕ) (hnM : n ≤ M) : (orderPrefix w n).card = n := by
    induction n with
    | zero => simp [orderPrefix]
    | succ n ih =>
      let i : Fin M := ⟨n, by omega⟩
      have e : orderPrefix w (↑(n + 1) : ℤ) = insert (w i) (orderPrefix w n) := by
        simpa only [Nat.cast_add, Nat.cast_one] using orderPrefix_insert w i
      rw [e, card_insert_of_notMem (orderPrefix_notMem w i), ih (by omega)]
  have eq := hn a.toNat (by omega)
  simpa only [Int.toNat_of_nonneg ha] using congrArg (fun n : ℕ => (n : ℤ)) eq

theorem exists_perm_image {α : Type*} [Fintype α] [DecidableEq α]
    {P Q : Finset α} (h : P.card = Q.card) : ∃ s : Equiv.Perm α, P.image s = Q := by
  classical
  let t : P ≃ Q := P.equivOfCardEq h
  let f : α → α := fun x => if hx : x ∈ P then (t ⟨x, hx⟩).val else x
  have hInj : Set.InjOn f P := by
    intro x hx y hy ex
    apply congrArg Subtype.val (t.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) ?_)
    apply Subtype.ext
    change x ∈ P at hx
    change y ∈ P at hy
    dsimp [f] at ex
    rwa [dite_eq_left hx, dite_eq_left hy] at ex
  obtain ⟨s, hs⟩ := Finset.exists_equiv_extend_of_card_eq (t := (univ : Finset α))
    (by simp) (s := P) (f := f) (subset_univ _) hInj
  refine ⟨s.trans (Equiv.subtypeUnivEquiv (fun x : α => mem_univ x)), ?_⟩
  ext y
  rw [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (s x : α) ∈ Q
    rw [hs x hx]
    simp [f, hx]
  · intro hy
    let x := t.symm ⟨y, hy⟩
    refine ⟨x, x.property, ?_⟩
    change (s x : α) = y
    rw [hs x x.property]
    rw [show f (x : α) = (t x : α) by simp only [f, x.property, dite_true]]
    exact congrArg Subtype.val (t.apply_symm_apply ⟨y, hy⟩)

/-- Uniform bounds on every size used in both prefix coordinates. -/
theorem Geometry.rectangle_sizes {r m N L : ℕ} {K E : ℤ} {h : ℝ}
    (geom : Geometry r m N L K E h) :
    let B := ((r - 1) * L : ℕ)
    ∀ {a b : ℤ}, K - B ≤ a → a ≤ K + L → E - L ≤ b → b ≤ E + B →
      (m : ℝ) ≤ 4 * r * (a : ℝ) ∧ (a : ℝ) ≤ 9 * m / 20 ∧
        (N : ℝ) ≤ 4 * r * (b : ℝ) ∧ (b : ℝ) ≤ 9 * N / 20 := by
  dsimp only
  intro a b ha ha' hb hb'
  let B := ((r - 1) * L : ℕ)
  have r1 : 1 ≤ r := by have := geom.r_ge; omega
  have rr : (3 : ℝ) ≤ r := by exact_mod_cast geom.r_ge
  have l0 : 0 ≤ (L : ℝ) := by positivity
  have wB : (B : ℝ) ≤ (r : ℝ) * L := by
    dsimp [B]
    push_cast [Nat.cast_sub r1]
    nlinarith
  have wL : (L : ℝ) ≤ (r : ℝ) * L := by nlinarith
  have hm : (99 / 100 : ℝ) * m ≤ m := by
    have := Nat.cast_nonneg (α := ℝ) m
    linarith
  obtain ⟨hm1, hm2⟩ := width_bounds geom.r_ge hm geom.L_pos geom.room
  obtain ⟨hn1, hn2⟩ := width_bounds geom.r_ge geom.outside_ge geom.L_pos geom.room
  obtain ⟨hk1, hk2⟩ := row_bounds geom.r_ge geom.K_bounds geom.small_h geom.ratio_inside
  obtain ⟨he1, he2⟩ := row_bounds geom.r_ge geom.E_bounds geom.small_h geom.ratio_outside
  have ha0 : (K : ℝ) - B ≤ a := by
    change K - (B : ℤ) ≤ a at ha
    exact_mod_cast ha
  have ha1 : (a : ℝ) ≤ K + L := by exact_mod_cast ha'
  have hb0 : (E : ℝ) - L ≤ b := by exact_mod_cast hb
  have hb1 : (b : ℝ) ≤ E + B := by
    change b ≤ E + (B : ℤ) at hb'
    exact_mod_cast hb'
  have mulA := mul_le_mul_of_nonneg_left (ha0.trans' (by linarith : (K : ℝ) - r * L ≤ K - B))
    (show 0 ≤ 4 * (r : ℝ) by positivity)
  have mulB := mul_le_mul_of_nonneg_left (hb0.trans' (by linarith : (E : ℝ) - r * L ≤ E - L))
    (show 0 ≤ 4 * (r : ℝ) by positivity)
  exact ⟨by nlinarith, by linarith, by nlinarith, by linarith⟩

end Exchange
