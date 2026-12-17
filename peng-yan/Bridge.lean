module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith

public section

namespace PengYanBridge
open Finset

/-- Telescoping the reachable-colour counts, then paying for at most t repairs. -/
theorem all_t {t D m H : ℕ} (d : ℕ → ℕ) (hd : d 0 = 0) (hm : d t ≤ m)
    (hs : ∀ i < t, D + d i ≤ d (i+1) + t + m) (hl : m ≤ H+t) :
    t*D ≤ (t+1)*H + 2*t^2 + t := by
  have aux : ∀ i ≤ t, i*D ≤ d i + i*(t+m) := by
    intro i
    induction i with
    | zero => simp [hd]
    | succ i ih =>
      intro hi
      specialize ih (by omega)
      have h := hs i hi
      rw [Nat.succ_mul, Nat.succ_mul]
      omega
  have h := aux t le_rfl
  have h' := Nat.mul_le_mul_left t hl
  nlinarith

/-- If M pairs x with a non-neighbour y, put A = N(y), B = N(x).
The resulting pair z, M z permits swapping the two partners. -/
theorem matchingWitness {L R : Type*} [Fintype R] (M : L ≃ R)
    (x : L) (A : Finset L) (B : Finset R) (hx : x ∉ A) (hy : M x ∉ B)
    (hA : Fintype.card R ≤ 2 * A.card) (hB : Fintype.card R ≤ 2 * B.card) :
    ∃ z, z ≠ x ∧ z ∈ A ∧ M z ∈ B := by
  classical
  have hmiss : M x ∉ A.image M ∪ B := by
    intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨z,hz,he⟩ := mem_image.mp h
      exact hx ((M.injective he) ▸ hz)
    · exact hy h
  have h := card_le_univ (insert (M x) (A.image M ∪ B))
  rw [card_insert_of_notMem hmiss] at h
  have hc := card_union_add_card_inter (A.image M) B
  rw [card_image_of_injective _ M.injective] at hc
  have hi : 0 < (A.image M ∩ B).card := by omega
  obtain ⟨y,hy'⟩ := card_pos.mp hi
  obtain ⟨ha,hb⟩ := mem_inter.mp hy'
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  exact ⟨z,fun e => hx (e ▸ hz),hz,hb⟩

end PengYanBridge
