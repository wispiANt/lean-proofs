module

public import StarProof.LastStretch.Avg

@[expose] public section

open Finset
namespace StarProofLastStretch
variable {V : Finset ℕ} {a b m : ℕ} {f g : Finset ℕ → ℝ}

def up (f : Finset ℕ → ℝ) (S : Finset ℕ) : ℝ := ∑ x ∈ S, f (S.erase x)
def dn (V : Finset ℕ) (f : Finset ℕ → ℝ) (C : Finset ℕ) : ℝ := ∑ x ∈ V \ C, f (insert x C)

theorem adjoint (V : Finset ℕ) (a : ℕ) (f g : Finset ℕ → ℝ) :
    ∑ S ∈ V.powersetCard (a+1), g S * up f S = ∑ A ∈ V.powersetCard a, f A * dn V g A := by
  have h := sum_pair V a (fun A x => g (insert x A) * f A)
  calc _ = ∑ S ∈ V.powersetCard (a+1), ∑ x ∈ S, g (insert x (S.erase x)) * f (S.erase x) := by
        refine sum_congr rfl fun S _ => ?_
        rw [up, mul_sum]
        exact sum_congr rfl fun x hx => by rw [insert_erase hx]
    _ = _ := by
        rw [h]
        refine sum_congr rfl fun A _ => ?_
        rw [dn, mul_sum]
        exact sum_congr rfl fun x _ => mul_comm _ _

theorem sum_up (V : Finset ℕ) (a : ℕ) (f : Finset ℕ → ℝ) :
    ∑ S ∈ V.powersetCard (a+1), up f S = (V.card - a : ℝ) * ∑ A ∈ V.powersetCard a, f A := by
  have h := sum_pair V a (fun A _ => f A)
  unfold up
  rw [h, mul_sum]
  refine sum_congr rfl fun A hA => ?_
  obtain ⟨h1, h2⟩ := mem_powersetCard.mp hA
  rw [sum_const, card_sdiff_of_subset h1, h2, nsmul_eq_mul, Nat.cast_sub (h2 ▸ card_le_card h1)]

theorem sum_dn (V : Finset ℕ) (a : ℕ) (f : Finset ℕ → ℝ) :
    ∑ C ∈ V.powersetCard a, dn V f C = (a+1 : ℝ) * ∑ A ∈ V.powersetCard (a+1), f A := by
  have h := adjoint V a (fun _ => 1) f
  simp only [one_mul] at h
  rw [← h, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  simp [up, (mem_powersetCard.mp hS).2, mul_comm]

/-- the common "neighbour" term -/
def nb (V : Finset ℕ) (b : ℕ) (f : Finset ℕ → ℝ) : ℝ :=
  ∑ C ∈ V.powersetCard b, ∑ y ∈ V \ C, ∑ x ∈ (V \ C).erase y, f (insert y C) * f (insert x C)

theorem sq_dn (V : Finset ℕ) (b : ℕ) (f : Finset ℕ → ℝ) :
    ∑ C ∈ V.powersetCard b, dn V f C ^ 2 =
      (b+1 : ℝ) * ∑ A ∈ V.powersetCard (b+1), f A ^ 2 + nb V b f := by
  have h := sum_dn V b (fun A => f A ^ 2)
  rw [← h, nb, ← sum_add_distrib]
  refine sum_congr rfl fun C _ => ?_
  rw [pow_two, dn, sum_mul_sum, dn, ← sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  rw [← add_sum_erase _ _ hy, pow_two]

theorem sq_up (V : Finset ℕ) (b : ℕ) (f : Finset ℕ → ℝ) :
    ∑ S ∈ V.powersetCard (b+2), up f S ^ 2 =
      (V.card - (b+1) : ℝ) * ∑ A ∈ V.powersetCard (b+1), f A ^ 2 + nb V b f := by
  have h1 : ∑ S ∈ V.powersetCard (b+1+1), up f S ^ 2 = ∑ S ∈ V.powersetCard (b+1+1), ∑ x ∈ S,
      (fun A x => f A ^ 2 + ∑ y ∈ A, f A * f ((insert x A).erase y)) (S.erase x) x := by
    refine sum_congr rfl fun S _ => ?_
    rw [pow_two, up, sum_mul_sum]
    refine sum_congr rfl fun x hx => ?_
    simp only [insert_erase hx]
    rw [← add_sum_erase _ _ hx, pow_two]
  rw [h1, sum_pair V (b+1) (fun A x => f A ^ 2 + ∑ y ∈ A, f A * f ((insert x A).erase y))]
  simp only [sum_add_distrib]
  congr 1
  · have h := sum_up V (b+1) (fun A => f A ^ 2)
    push_cast at h
    rw [← h]
    exact (sum_pair V (b+1) (fun A _ => f A ^ 2)).symm
  · have h2 := sum_pair V b (fun C y => ∑ x ∈ (V \ C).erase y, f (insert y C) * f (insert x C))
    rw [nb, ← h2]
    refine sum_congr rfl fun A hA => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y hy => ?_
    have hAV := (mem_powersetCard.mp hA).1
    have e : (V \ A.erase y).erase y = V \ A := by
      ext z; simp only [mem_erase, mem_sdiff]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, fun h => h3 ⟨h1, h⟩⟩
      · rintro ⟨h1, h2⟩; exact ⟨fun h => h2 (h ▸ hy), h1, fun h => h2 h.2⟩
    rw [e, insert_erase hy]
    refine sum_congr rfl fun x hx => ?_
    rw [erase_insert_of_ne]
    rintro rfl; exact (mem_sdiff.mp hx).2 hy

/-- one step of the recursion for the norms -/
theorem norm_step {l : ℝ} (hl : 0 ≤ l)
    (h : ∑ S ∈ V.powersetCard (b+1), up (dn V f) S ^ 2 ≤ l * ∑ C ∈ V.powersetCard b, dn V f C ^ 2) :
    ∑ S ∈ V.powersetCard (b+2), up f S ^ 2 ≤
      (l + V.card - 2 * (b+1)) * ∑ A ∈ V.powersetCard (b+1), f A ^ 2 := by
  set X := ∑ C ∈ V.powersetCard b, dn V f C ^ 2 with hX
  set Y := ∑ A ∈ V.powersetCard (b+1), f A ^ 2 with hY
  have hX0 : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  have hY0 : 0 ≤ Y := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : X = ∑ S ∈ V.powersetCard (b+1), f S * up (dn V f) S := by
    rw [adjoint]; exact sum_congr rfl fun _ _ => pow_two _
  have h2 : X ^ 2 ≤ Y * (l * X) := by
    have h3 := sum_mul_sq_le_sq_mul_sq (V.powersetCard (b+1)) f (up (dn V f))
    rw [← h1, ← hY] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left h hY0)
  have h3 : X ≤ l * Y := by
    rcases hX0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · refine le_of_mul_le_mul_right ?_ h0
      linarith
  have h4 := sq_dn V b f
  have h5 := sq_up V b f
  rw [← hX, ← hY] at h4
  rw [← hY] at h5
  rw [h5]
  linarith

/-- mean zero -/
def Null1 (V : Finset ℕ) (a : ℕ) (f : Finset ℕ → ℝ) : Prop := ∑ A ∈ V.powersetCard a, f A = 0
/-- orthogonal to the linear functions -/
def Null2 (V : Finset ℕ) (a : ℕ) (f : Finset ℕ → ℝ) : Prop :=
  Null1 V a f ∧ ∀ i ∈ V, ∑ A ∈ V.powersetCard a with i ∈ A, f A = 0

theorem Null1.dn (h : Null1 V (a+1) f) : Null1 V a (dn V f) := by
  unfold Null1 at *; rw [sum_dn, h, mul_zero]

theorem Null1.up (h : Null1 V a f) : Null1 V (a+1) (up f) := by
  unfold Null1 at *; rw [sum_up, h, mul_zero]

theorem sum_dn_mem {i : ℕ} (hi : i ∈ V) (a : ℕ) (f : Finset ℕ → ℝ) :
    ∑ C ∈ V.powersetCard a with i ∈ C, StarProofLastStretch.dn V f C =
      (a : ℝ) * ∑ A ∈ V.powersetCard (a+1) with i ∈ A, f A := by
  have h := adjoint V a (fun C => if i ∈ C then 1 else 0) f
  simp only [ite_mul, one_mul, zero_mul] at h
  rw [sum_filter, ← h, sum_filter, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hc := (mem_powersetCard.mp hS).2
  by_cases hiS : i ∈ S
  · have : StarProofLastStretch.up (fun C => if i ∈ C then (1:ℝ) else 0) S = a := by
      unfold StarProofLastStretch.up
      rw [← add_sum_erase _ _ hiS]
      have : ∑ x ∈ S.erase i, (if i ∈ S.erase x then (1:ℝ) else 0) = ∑ x ∈ S.erase i, 1 := by
        refine sum_congr rfl fun x hx => ite_eq_left ?_
        exact mem_erase.mpr ⟨fun e => (mem_erase.mp hx).1 e.symm, hiS⟩
      rw [this]
      simp [card_erase_of_mem hiS, hc]
    rw [this, ite_eq_left hiS, mul_comm]
  · have : StarProofLastStretch.up (fun C => if i ∈ C then (1:ℝ) else 0) S = 0 :=
      sum_eq_zero fun x _ => ite_eq_right fun h => hiS (mem_erase.mp h).2
    rw [this, ite_eq_right hiS]; ring

theorem Null2.dn (h : Null2 V (a+1) f) : Null2 V a (dn V f) := by
  refine ⟨h.1.dn, fun i hi => ?_⟩
  rw [sum_dn_mem hi, h.2 i hi, mul_zero]

theorem Null2.up (h : Null2 V a f) : Null2 V (a+1) (up f) := by
  refine ⟨h.1.up, fun i hi => ?_⟩
  have h1 := adjoint V a f (fun S => if i ∈ S then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at h1
  rw [sum_filter, h1]
  have h2 : ∀ A ∈ V.powersetCard a, f A * StarProofLastStretch.dn V (fun S => if i ∈ S then 1 else 0) A =
      f A + ((V.card:ℝ) - a - 1) * (if i ∈ A then f A else 0) := by
    intro A hA
    obtain ⟨hAV, hAc⟩ := mem_powersetCard.mp hA
    unfold StarProofLastStretch.dn
    by_cases hiA : i ∈ A
    · have : ∑ x ∈ V \ A, (if i ∈ insert x A then (1:ℝ) else 0) = V.card - a := by
        rw [sum_congr rfl fun x _ => ite_eq_left (mem_insert_of_mem hiA)]
        rw [sum_const, card_sdiff_of_subset hAV, hAc, nsmul_eq_mul,
          Nat.cast_sub (hAc ▸ card_le_card hAV)]
        ring
      rw [this, ite_eq_left hiA]; ring
    · have : ∑ x ∈ V \ A, (if i ∈ insert x A then (1:ℝ) else 0) = 1 := by
        rw [sum_eq_single_of_mem i (mem_sdiff.mpr ⟨hi, hiA⟩)]
        · simp
        · intro x _ hx
          exact ite_eq_right fun h => (mem_insert.mp h).elim (fun e => hx e.symm) hiA
      rw [this, ite_eq_right hiA]; ring
  rw [sum_congr rfl h2, sum_add_distrib, ← mul_sum, ← sum_filter, h.2 i hi, h.1]
  ring

theorem norm_up1 : ∀ (a : ℕ) (f : Finset ℕ → ℝ), a + 1 ≤ V.card → Null1 V a f →
    ∑ S ∈ V.powersetCard (a+1), up f S ^ 2 ≤
      (a * (V.card - a - 1) : ℝ) * ∑ A ∈ V.powersetCard a, f A ^ 2 := by
  intro a
  induction a with
  | zero =>
    intro f _ h
    have h0 : f ∅ = 0 := by simpa [Null1] using h
    simp only [Nat.cast_zero, zero_mul]
    refine (sum_eq_zero fun S hS => ?_).le
    obtain ⟨x, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hS).2
    simp [up, h0]
  | succ b ih =>
    intro f hb h
    have hb' : (b:ℝ) + 2 ≤ V.card := by exact_mod_cast hb
    have h1 := norm_step (l := b * (V.card - b - 1))
      (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (ih (dn V f) (by omega) h.dn)
    refine h1.trans_eq ?_
    push_cast; ring

theorem norm_up2 : ∀ (b : ℕ) (f : Finset ℕ → ℝ), b + 2 ≤ V.card → Null2 V (b+1) f →
    ∑ S ∈ V.powersetCard (b+2), up f S ^ 2 ≤
      (b * (V.card - b - 3) : ℝ) * ∑ A ∈ V.powersetCard (b+1), f A ^ 2 := by
  intro b
  induction b with
  | zero =>
    intro f _ h
    have h0 : ∀ i ∈ V, f {i} = 0 := by
      intro i hi
      have h1 := h.2 i hi
      rw [sum_eq_single_of_mem {i}] at h1
      · exact h1
      · simp [hi]
      · intro A hA hne
        obtain ⟨hA, hiA⟩ := mem_filter.mp hA
        obtain ⟨x, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hA).2
        rw [mem_singleton.mp hiA] at hne
        exact absurd rfl hne
    simp only [Nat.cast_zero, zero_mul]
    refine (sum_eq_zero fun S hS => ?_).le
    obtain ⟨hSV, hSc⟩ := mem_powersetCard.mp hS
    have : up f S = 0 := by
      refine sum_eq_zero fun x hx => ?_
      obtain ⟨y, hy⟩ := card_eq_one.mp (show (S.erase x).card = 1 by
        rw [card_erase_of_mem hx, hSc])
      rw [hy]
      refine h0 y (hSV (mem_of_mem_erase (a := x) ?_))
      rw [hy]; exact mem_singleton_self _
    rw [this]; ring
  | succ b ih =>
    intro f hb h
    have hb' : (b:ℝ) + 3 ≤ V.card := by exact_mod_cast hb
    have h1 := norm_step (l := b * (V.card - b - 3))
      (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (ih (dn V f) (by omega) h.dn)
    refine h1.trans_eq ?_
    push_cast; ring

end StarProofLastStretch
