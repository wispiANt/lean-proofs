module

public import AlonThree.RiseFrameSize

@[expose] public section

/-! # Physical size and exterior counts under descent -/

namespace AlonThree.Descent

/-- Order and exterior bounds in natural arithmetic, with a rounded-up half exponent.
The child has order n and x exterior sites. Of the a sites in an opened
slot, y are exterior. The bound does not require a lower bound on n. -/
theorem size_bounds {v r T K P D a y n x n₀ x₀ : ℕ}
    (hv : 4 ≤ v) (hr : v ≤ r)
    (copies : K = T * 2^(2*r)) (senders : P * 2^(10*v) = T)
    (child : n = D*a + x) (small : x * 2^(50*r) ≤ n) (fraction : y * 2^v = a)
    (total : n₀ = T*D*a + K*x)
    (outer : x₀ = K*x + P*D*a + (T-P)*D*y) :
    T*n ≤ n₀ ∧ n₀ * 2^(25*r) ≤ T*n * (2^(25*r)+1) ∧
    n₀ ≤ x₀ * 2^(2*v) ∧ x₀ * 2^((v+1)/2) ≤ n₀ := by
  have tk : T ≤ K := by rw [copies]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have pt : P ≤ T := by rw [← senders]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have lo : T*n ≤ n₀ := by
    rw [child, mul_add, ← mul_assoc, total]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ tk) _
  have shared : K*x * 2^(25*r) ≤ T*n := by
    rw [copies, mul_assoc T, mul_assoc T, mul_comm _ x, mul_assoc x, ← pow_add]
    refine Nat.mul_le_mul_left _ (le_trans ?_ small)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have base : T*D*a ≤ T*n := by
    rw [child, mul_add, ← mul_assoc]
    exact Nat.le_add_right _ _
  have pieces : T*D*a = P*D*a + (T-P)*D*a := by
    rw [← add_mul, ← add_mul, Nat.add_sub_of_le pt]
  have rest : (T-P)*D*y * 2^v = (T-P)*D*a := by rw [mul_assoc, fraction]
  refine ⟨lo, ?_, ?_, ?_⟩
  · rw [total, add_mul, mul_add, mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ base) shared
  · have low : n₀ ≤ x₀ * 2^v := by
      rw [outer, add_mul, rest]
      have h := Nat.le_mul_of_pos_right (K*x + P*D*a) (by positivity : 0 < (2:ℕ)^v)
      omega
    exact low.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  · have h₁ : K*x * 2^v ≤ n₀ :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : v ≤ 25*r))).trans
        (shared.trans lo)
    have h₂ : P*D*a * 2^v ≤ T*D*a := by
      rw [mul_right_comm _ a, mul_right_comm P D]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_left P (Nat.pow_le_pow_right (by decide) (by omega : v ≤ 10*v))).trans_eq
          senders))
    have upper : x₀ * 2^v ≤ 3*n₀ := by
      rw [outer, add_mul, add_mul, rest]
      omega
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 3)
    rw [mul_assoc, mul_comm n₀]
    refine (Nat.mul_le_mul_left _ ?_).trans upper
    refine (Nat.mul_le_mul_left _ (by decide : 3 ≤ 2^2)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

open Finset

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Shared lists, promoted units and the exterior sites of opened slots. -/
abbrev Exterior (K X : Type) (S : Finset C) (D : ℕ) (V Y : Type) :=
  (K × X) ⊕ (Rise.Outer S D V ⊕ (Rise.Slot S D × Y))

/-- Every slot left by the outer operation opens into a copy of the inner frame. -/
abbrev OpenedSlots (S : Finset C) (D : ℕ) (Q : Type) := Rise.Slot S D × Q

variable (K X : Type) [Fintype K] [Fintype X] (S : Finset C) (D : ℕ)
    (V Y Q W : Type) [Fintype V] [Fintype Y] [Fintype Q] [Fintype W]

theorem exterior_card :
    Fintype.card (Exterior K X S D V Y) =
      Fintype.card K * Fintype.card X + S.card * D * Fintype.card V +
        (Fintype.card C - S.card) * D * Fintype.card Y := by
  unfold Exterior
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Rise.outer_card,
    Fintype.card_prod, Rise.slot_card, add_assoc]

theorem opened_card :
    Fintype.card (OpenedSlots S D Q) =
      (Fintype.card C - S.card) * D * Fintype.card Q := by
  unfold OpenedSlots
  rw [Fintype.card_prod, Rise.slot_card]

/-- Opening a slot does not change the number of physical sites. -/
theorem physical_card (split : Fintype.card V = Fintype.card Y + Fintype.card Q * Fintype.card W) :
    Fintype.card (Frame.Site (Exterior K X S D V Y) (OpenedSlots S D Q) W) =
      Fintype.card C * D * Fintype.card V + Fintype.card K * Fintype.card X := by
  unfold Frame.Site
  rw [Fintype.card_sum, exterior_card, Fintype.card_sigma, sum_const,
    smul_eq_mul, card_univ, opened_card]
  have h : S.card + (Fintype.card C - S.card) = Fintype.card C :=
    Nat.add_sub_of_le (card_le_univ S)
  rw [split]
  have e := congrArg (fun t => t * D * (Fintype.card Y + Fintype.card Q * Fintype.card W)) h
  rw [← e]
  ring

/-- Each color occurs equally often, independently in all three summands. -/
def Balanced {Z : Type} [Fintype Z] (col : Z → Fin 3) : Prop :=
  ∀ i j, (univ.filter fun z => col z = i).card = (univ.filter fun z => col z = j).card

variable {K X S D V Y}
theorem balanced_sum {α β : Type} [Fintype α] [Fintype β] {a : α → Fin 3} {b : β → Fin 3}
    (ha : Balanced a) (hb : Balanced b) : Balanced (Sum.elim a b) := by
  intro i j
  simp only [card_filter, Fintype.sum_sum_type]
  have h := congrArg₂ Nat.add (ha i j) (hb i j)
  simp only [card_filter] at h
  exact h

theorem balanced_prod {α β : Type} [Fintype α] [Fintype β] {b : β → Fin 3}
    (hb : Balanced b) : Balanced (fun z : α × β => b z.2) := by
  intro i j
  simp only [card_filter, Fintype.sum_prod_type]
  simp only [← card_filter, hb i j]

theorem exterior_balanced {s L loss : ℕ} {G : SimpleGraph V} (B : Block V G s L loss)
    {cx : X → Fin 3} {cy : Y → Fin 3} (hx : Balanced cx) (hy : Balanced cy) :
    Balanced (fun u : Exterior K X S D V Y =>
      Sum.elim (fun x => cx x.2) (Sum.elim (fun a => B.color a.val.2.2) (fun y => cy y.2)) u) := by
  exact balanced_sum (balanced_prod hx)
    (balanced_sum (Rise.outer_balanced B S D) (balanced_prod hy))

end AlonThree.Descent
