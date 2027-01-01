module
public import ExtentGap.Phase

noncomputable section
@[expose] public section
open Classical Finset
namespace ExtentGap
variable {n : ℕ}

abbrev TestBit (n : ℕ) := {f : Bits n → Bool // AffineBit f}

instance : Inhabited (TestBit n) := ⟨⟨fun _ => false, fun _ _ _ => rfl⟩⟩

def flipTest (j : Fin n) (f : TestBit n) : TestBit n :=
  ⟨xorF f.1 (fun x => x j), f.2.xor (by intro _ _ _; rfl)⟩

theorem sign_corr (x y : Bits n) :
    ∑ f : TestBit n, sign (f.1 x) * sign (f.1 y) =
      if x = y then (Fintype.card (TestBit n) : ℤ) else 0 := by
  split
  · subst y
    have he (b) : sign b * sign b = 1 := by cases b <;> rfl
    simp [he]
  · next h =>
    obtain ⟨j,hj⟩ : ∃ j, x j ≠ y j := by
      by_contra! hh
      exact h (funext hh)
    have inv : Function.Involutive (flipTest j) := by
      intro f
      apply Subtype.ext
      funext i
      simp [flipTest,xorF]
    let E : Equiv.Perm (TestBit n) := ⟨_,_,inv,inv⟩
    have he (f : TestBit n) : sign ((E f).1 x) * sign ((E f).1 y) =
        -(sign (f.1 x) * sign (f.1 y)) := by
      change sign (f.1 x ^^ x j) * sign (f.1 y ^^ y j) = _
      revert hj
      cases x j <;> cases y j <;> cases f.1 x <;> cases f.1 y <;> decide
    have hh := Equiv.sum_comp E (fun f => sign (f.1 x) * sign (f.1 y))
    simp only [he,sum_neg_distrib] at hh
    omega

theorem bisect (A : Finset (Bits n)) (ha : 4 ≤ A.card) :
    ∃ f : TestBit n, A.card ≤ 4 * (A.filter (fun x => f.1 x = false)).card ∧
      A.card ≤ 4 * (A.filter (fun x => f.1 x = true)).card := by
  have hsum : ∑ f : TestBit n, (∑ x ∈ A, sign (f.1 x))^2 =
      (Fintype.card (TestBit n) : ℤ) * A.card := by
    simp_rw [sq,sum_mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ _x ∈ A, (Fintype.card (TestBit n) : ℤ) := by
        apply sum_congr rfl
        intro x hx
        rw [sum_comm]
        simp [sign_corr,hx]
      _ = _ := by simp [mul_comm]
  obtain ⟨f,hf⟩ : ∃ f : TestBit n, (∑ x ∈ A, sign (f.1 x))^2 ≤ (A.card:ℤ) := by
    by_contra! h
    have hh := sum_lt_sum_of_nonempty univ_nonempty (fun f _ => h f)
    rw [hsum] at hh
    simp at hh
  let X := A.filter fun x => f.1 x = false
  let Y := A.filter fun x => f.1 x = true
  have hc : X.card + Y.card = A.card := by
    simpa [X,Y,add_comm] using card_filter_add_card_filter_not (s := A) (fun x => f.1 x = true)
  have he : ∑ x ∈ A, sign (f.1 x) = (X.card:ℤ) - Y.card := by
    have h (b : Bool) : sign b = (if b = false then 1 else 0) - (if b then 1 else 0) :=
      by cases b <;> rfl
    simp_rw [h,sum_sub_distrib]
    simp [X,Y]
  rw [he] at hf
  have hl : (4:ℤ) ≤ A.card := by omega
  have hs : (X.card:ℤ) + Y.card = A.card := by omega
  refine ⟨f,?_,?_⟩
  · change A.card ≤ 4 * X.card
    zify
    nlinarith
  · change A.card ≤ 4 * Y.card
    zify
    nlinarith

end ExtentGap
