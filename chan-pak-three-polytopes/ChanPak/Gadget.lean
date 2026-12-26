module

public import ChanPak.GadgetBounds

@[expose] public section


/-! Size-controlled verification and the product of the ratios along minimal deletions. -/
namespace ChanPak
open Order
open scoped Classical

theorem count_bits (P : Marked) : Nat.size (count P) ≤ size P ^ 2 := by
  have h : count P ≤ (size P).factorial := by
    simpa [size, count, Nat.card_eq_fintype_card] using linearExtensionCount_le_factorial P.carrier
  rw [Nat.size_le, sq, pow_mul]
  exact lt_of_le_of_lt (h.trans (Nat.factorial_le_pow _))
    (Nat.pow_lt_pow_left Nat.lt_two_pow_self (Gadget.size_pos P).ne')

def witnessBound (d : ℕ) := 2 * (d + 1) * (1 + d^2)^2

theorem certificate_poly (P : Marked) :
    ∃ H J : Marked, size H + size J ≤ witnessBound (size P) ∧ ratio J / ratio H = ratio P := by
  obtain ⟨H,J,h,heq⟩ := certificate P
  exact ⟨H,J,h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_left (count_bits P) _) _)),heq⟩

/-- Each successive mark is minimal in the induced poset after the preceding deletion.
The last mark leaves the empty poset. -/
inductive Deletions : Marked → List Marked → Prop
  | last (P : Marked) (he : IsEmpty (Rest P)) : Deletions P []
  | step (P Q : Marked) (e : Rest P ≃o Q.carrier) {l} (hl : Deletions Q l) :
      Deletions P (Q :: l)

theorem deletions_exist (P : Marked) : ∃ l, Deletions P l := by
  cases isEmpty_or_nonempty (Rest P) with
  | inl he => exact ⟨[],.last P he⟩
  | inr hn =>
    obtain ⟨a,ha⟩ := Finset.exists_minimal (Finset.univ_nonempty (α := Rest P))
    let Q : Marked := ⟨Rest P, a, by simpa using ha⟩
    have hq : size Q < size P := by
      change Fintype.card (Rest P) < _
      rw [card_rest]
      exact Nat.sub_lt (Gadget.size_pos _) Nat.one_pos
    obtain ⟨l,hl⟩ := deletions_exist Q
    exact ⟨Q :: l, .step P Q (OrderIso.refl _) hl⟩
termination_by size P

theorem Deletions.telescope {P : Marked} {l : List Marked} (h : Deletions P l) :
    (P :: l).length = size P ∧ ((P :: l).map ratio).prod = (count P : ℚ) := by
  induction h with
  | last P he =>
    have hs : size P = 1 := by
      have h₁ := card_rest P
      rw [Fintype.card_eq_zero_iff.mpr he] at h₁
      have := Gadget.size_pos P
      omega
    have hd : deleted P = 1 := linearExtensionCount_of_isEmpty (Rest P)
    simp [hs,ratio,hd]
  | step P Q e _ ih =>
    obtain ⟨hl, hp⟩ := ih
    have hcount : count Q = deleted P := e.linearExtensionCount_eq.symm
    have hs : size Q = size P - 1 := (Fintype.card_congr e.symm.toEquiv).trans (card_rest P)
    have hd : (deleted P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (linearExtensionCount_pos (Rest P)).ne'
    constructor
    · rw [List.length_cons,hl,hs]
      have := Gadget.size_pos P
      omega
    · rw [List.map_cons,List.prod_cons,hp,hcount,ratio,div_mul_cancel₀ _ hd]

end ChanPak
