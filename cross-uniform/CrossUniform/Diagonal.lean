module

public import CrossUniform.Basic

@[expose] public section

open Finset
namespace CrossUniform
variable {n k : ℕ} {S : Finset (Fin n)}

theorem diagonal_model (hs : S.card = k) : model k k 0 S = {S} := by
  ext F
  rw [model, mem_filter, mem_layer, mem_singleton]
  constructor
  · rintro ⟨hf,h⟩
    have he : F ∩ S = F := eq_of_subset_of_card_le inter_subset_left
      (by omega)
    have he' : F ∩ S = S := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact he.symm.trans he'
  · rintro rfl
    simp [hs]

theorem diagonal_C (hk : k ≤ n) : C n k k = 1 := by
  apply le_antisymm _ (C_pos le_rfl hk)
  apply C_le
  intro j hj S hs
  obtain rfl : j = 0 := by omega
  simp [diagonal_model (show S.card = k by omega)]

theorem diagonal_pair {A B : Family n} (hc : admissible k k A B)
    (ha : A.Nonempty) (hb : B.Nonempty) :
    ∃ S : Finset (Fin n), S.card = k ∧ A = {S} ∧ B = {S} := by
  obtain ⟨S,hs⟩ := ha
  obtain ⟨T,ht⟩ := hb
  have eq (X) (hx : X ∈ A) (Y) (hy : Y ∈ B) : X = Y := by
    have he : X ∈ model k k 0 Y := mem_filter.mpr ⟨hc.1 hx,hc.2.2 X hx Y hy⟩
    rwa [diagonal_model (mem_layer.mp (hc.2.1 hy)), mem_singleton] at he
  refine ⟨S,mem_layer.mp (hc.1 hs),?_,?_⟩
  · ext X
    rw [mem_singleton]
    exact ⟨fun hx => (eq X hx T ht).trans (eq S hs T ht).symm, fun h => h.symm ▸ hs⟩
  · ext Y
    rw [mem_singleton]
    exact ⟨fun hy => (eq S hs Y hy).symm, fun h => (h.trans (eq S hs T ht)).symm ▸ ht⟩

theorem diagonal (hk : k ≤ n) (hd : 2*k < n+k)
    (hx : ¬ (k = 1 ∧ n = 2*k)) (A B : Family n) :
    (admissible k k A B → A.card * B.card ≤ C n k k ^ 2) ∧
    ((admissible k k A B ∧ A.card * B.card = C n k k ^ 2) ↔ extremal k k A B) := by
  rw [diagonal_C hk, one_pow, extremal, ite_eq_right hd.not_ge, ite_eq_right hx]
  constructor
  · intro h
    by_cases hp : 0 < A.card * B.card
    · have ha := Nat.pos_of_mul_pos_right hp
      have hb := Nat.pos_of_mul_pos_left hp
      obtain ⟨S,_,rfl,rfl⟩ := diagonal_pair h (card_pos.mp ha) (card_pos.mp hb)
      simp
    · omega
  constructor
  · rintro ⟨h,he⟩
    have hp : 0 < A.card * B.card := by omega
    obtain ⟨S,hs,rfl,rfl⟩ := diagonal_pair h
      (card_pos.mp (Nat.pos_of_mul_pos_right hp)) (card_pos.mp (Nat.pos_of_mul_pos_left hp))
    refine ⟨0,S,?_,by simpa, (diagonal_model hs).symm, (diagonal_model hs).symm⟩
    simp [optimal]
    omega
  · rintro ⟨j,S,hj,hs,rfl,rfl⟩
    refine ⟨model_admissible hs,?_⟩
    have : j ≤ k-k := hj.1
    obtain rfl : j = 0 := by omega
    simp [diagonal_model (show S.card = k by omega)]

end CrossUniform
