module
public import AsymmetricCovering.Directions
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Positivity

/-! Choose nested extension degrees. This lets the row space itself
be a subfield without affecting the order of parameter choices. -/
public section
namespace AsymmetricCovering.Geometry

theorem tower_exists {f i k : ℕ} (hf : 0 < f) (hi : 0 < i) (hik : i < k)
    (hfi : f ∣ i) (hd : i ∣ k) :
    Nonempty (Tower (GaloisField 2 f) (GaloisField 2 i) (GaloisField 2 k)) := by
  have hk := hi.trans hik
  obtain ⟨a⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (F := ZMod 2) (K := GaloisField 2 f) (L := GaloisField 2 i)
    (by rw [GaloisField.finrank 2 hf.ne',GaloisField.finrank 2 hi.ne']; exact hfi)
  obtain ⟨b⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (F := ZMod 2) (K := GaloisField 2 i) (L := GaloisField 2 k)
    (by rw [GaloisField.finrank 2 hi.ne',GaloisField.finrank 2 hk.ne']; exact hd)
  have hns : ¬ Function.Surjective b := by
    intro hs
    have he := Nat.card_le_card_of_surjective b hs
    rw [GaloisField.card 2 _ hk.ne', GaloisField.card 2 _ hi.ne'] at he
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hik).not_ge he
  unfold Function.Surjective at hns
  push Not at hns
  obtain ⟨ζ,hζ⟩ := hns
  refine ⟨⟨a.toRingHom,b.toRingHom,ζ,fun x => (hζ x).symm,?_⟩⟩
  intro x
  have hc : (2 : GaloisField 2 i) = 0 := by
    exact_mod_cast CharP.cast_eq_zero (GaloisField 2 i) 2
  rw [← two_mul,hc,zero_mul]

theorem arbitrarily_large_tower {f : ℕ} (hf : 0 < f) (m₀ : ℕ) :
    ∃ i : ℕ, m₀ < Nat.card (GaloisField 2 i) ∧
      ∀ M₀ : ℕ, ∃ k : ℕ, M₀ < Nat.card (GaloisField 2 k) ∧
      Nonempty (Tower (GaloisField 2 f) (GaloisField 2 i) (GaloisField 2 k)) := by
  let i := f*(m₀+1)
  have hi : m₀ < i := Nat.lt_of_succ_le (Nat.le_mul_of_pos_left _ hf)
  have hi' : 0 < i := by omega
  refine ⟨i,?_,?_⟩
  · rw [GaloisField.card 2 _ hi'.ne']
    exact hi.trans (Nat.lt_two_pow_self)
  intro M₀
  let k := i*(i+M₀+1)
  have hk : i+M₀ < k := Nat.lt_of_succ_le (Nat.le_mul_of_pos_left _ hi')
  have hk' : 0 < k := by omega
  refine ⟨k,?_,tower_exists hf hi' (by omega) (dvd_mul_right _ _) (dvd_mul_right _ _)⟩
  rw [GaloisField.card 2 _ hk'.ne']
  exact lt_trans (by omega : M₀ < k) Nat.lt_two_pow_self

end AsymmetricCovering.Geometry
