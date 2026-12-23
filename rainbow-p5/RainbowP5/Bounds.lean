module

public import RainbowP5.Incidence
public import RainbowP5.Figure
public import RainbowP5.Aggregate

@[expose] public section

namespace RainbowP5.Incidence
variable {V : Type}

theorem covariance (c i : Color) (x y : Label) :
    M (other c i) x y = M i (turn c x) (turn c y) := by
  have h : equivariant c x y := by
    have four : ∀ j : Color, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases four c with rfl|rfl|rfl|rfl
    · exact cov0 x y
    · exact cov1 x y
    · exact cov2 x y
    · exact cov3 x y
  exact of_decide_eq_true h i

theorem matrix (l : List V) (t : V → Label) (c : Color) :
    capacity l t c = square l (fun x y => M c (t x) (t y)) := by
  unfold capacity
  congr 1
  funext x y
  change flag ((M c (t x) (t y) == 1) = true) = _
  have h : M c (t x) (t y) ≤ 1 := Nat.and_le_right
  by_cases e : M c (t x) (t y) = 1
  · simp [flag,e]
  · have : M c (t x) (t y) = 0 := by omega
    simp [flag,this]

def mass (l : List V) (t : V → Label) (f : Label → Nat) :=
  tally l fun x => f (t x)

theorem primaryBound (l : List V) (t : V → Label) :
    capacity l t 0 + 2 * (mass l t (a 1)*mass l t (v 1) +
      mass l t (a 2)*mass l t (v 2) + mass l t (a 3)*mass l t (v 3)) ≤
      mass l t A ^ 2 := by
  have h : square l (fun x y => M 0 (t x) (t y) + lost (t x) (t y) + lost (t y) (t x))
      ≤ square l (fun x y => A (t x) * A (t y)) :=
    tally_le l fun x => tally_le l fun y => primary _ _
  rw [square_add,square_add] at h
  have flip : square l (fun x y => lost (t x) (t y)) =
      square l (fun x y => lost (t y) (t x)) :=
    exchange l l (fun x y => lost (t x) (t y))
  rw [← flip] at h
  simp only [lost,square_add,rectangle] at h
  rw [matrix]
  unfold mass
  simp only [Nat.pow_two]
  omega

theorem secondaryBoundSum (l : List V) (t : V → Label) (i : Color) (hi : i ≠ 0) :
    capacity l t i + 2*mass l t B*mass l t (m i) + 2*mass l t (a i)*mass l t (u i) ≤
    mass l t outside ^ 2 + mass l t (z i) ^ 2 + mass l t S ^ 2 := by
  have h : square l (fun x y => M i (t x) (t y) + B (t x)*m i (t y) + B (t y)*m i (t x) +
          a i (t x)*u i (t y) + a i (t y)*u i (t x)) ≤
      square l (fun x y => outside (t x)*outside (t y) + z i (t x)*z i (t y) + S (t x)*S (t y)) := by
    apply tally_le; intro x; apply tally_le; intro y
    exact Nat.ble_eq.mp (secondary i hi (t x) (t y))
  have flip (p q : Label → Nat) : square l (fun x y => p (t y)*q (t x)) =
      square l (fun x y => p (t x)*q (t y)) := (exchange l l (fun x y => p (t x)*q (t y))).symm
  simp only [square_add,flip B (m i),flip (a i) (u i),rectangle] at h
  rw [matrix]
  simp only [mass,Nat.pow_two,Nat.mul_assoc]
  omega

open Aggregate

theorem sumDiff (l : List V) (f : V → Nat) (k n : Int) :
    sum l (fun x => k - n * (f x : Int)) = l.length*k - n * (tally l f : Int) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [cons,tally_cons,ih,List.length_cons]
    simp only [Int.natCast_add,Int.natCast_one]
    grind

theorem tests (l : List V) (t : V → Label) (c : Color)
    (hd : 264935*l.length^2 ≤ 1000000*capacity l t c)
    (hp : 514718*l.length ≤ 1000000*mass l (turn c ∘ t) A)
    (hq : 1000000*mass l (turn c ∘ t) (fun x => bit core x) ≤ 948530*l.length) :
    Tests l (fun x => image (relabel c) (t x)) := by
  rw [matrix] at hd
  refine ⟨?_,?_,?_⟩
  · change sum l (fun x => sum l (fun y => 264935 - 1000000 * (M c (t x) (t y) : Int))) ≤ 0
    simp only [sumDiff]
    simp only [square] at hd
    rw [Nat.pow_two] at hd
    rw [← Int.mul_assoc, ← Int.natCast_mul]
    omega
  · change sum l (fun x => 514718 - 1000000 * (A (turn c (t x)) : Int)) ≤ 0
    rw [sumDiff]
    simp only [mass, Function.comp_apply] at hp
    omega
  · let f := fun x => bit core (turn c (t x))
    have eq : sum l (fun x => Q (image (relabel c) (t x))) =
        1000000*(tally l f : Int) - 948530*l.length := by
      clear hd hp hq
      induction l with
      | nil => simp
      | cons x l ih =>
        rw [cons,tally_cons,ih,List.length_cons]
        change Q (image (relabel c) (t x)) + _ = _
        have : Q (image (relabel c) (t x)) = 1000000*(f x : Int) - 948530 := rfl
        omega
    rw [eq]
    change 1000000*tally l f ≤ 948530*l.length at hq
    omega

theorem rotated (l : List V) (t : V → Label) (c i : Color) :
    capacity l (turn c ∘ t) i = capacity l t (other c i) := by
  rw [matrix,matrix]
  simp only [covariance, Function.comp_apply]

theorem palette (l : List V) (t : V → Label) (c : Color)
    (h : 264935*l.length^2 ≤ 1000000*capacity l t c) :
    514718*l.length ≤ 1000000*mass l (turn c ∘ t) A := by
  have h1 := primaryBound l (turn c ∘ t)
  rw [rotated,show other c 0 = c by simp [other]] at h1
  have h2 : capacity l t c ≤ mass l (turn c ∘ t) A ^ 2 := by omega
  have h3 := Nat.le_trans h (Nat.mul_le_mul_left 1000000 h2)
  by_cases hh : 514718*l.length ≤ 1000000*mass l (turn c ∘ t) A
  · exact hh
  have hm := Nat.mul_self_lt_mul_self (Nat.lt_of_not_ge hh)
  simp only [Nat.pow_two] at h3
  generalize l.length = n, mass l (turn c ∘ t) A = p at h3 hm
  grind

theorem concentration (l : List V) (hl : l ≠ []) (t : V → Label)
    (h : ∀ c, 264935*l.length^2 ≤ 1000000*capacity l t c)
    (pos : ∀ a b c d : Label, 0 < coeff a b c d) :
    ∃ c, 1000000 * mass l (turn c ∘ t) S < 51470 * l.length := by
  apply Classical.byContradiction
  intro hn
  apply obstruction l hl t _ pos
  intro c
  apply tests l t c (h c) (palette l t c (h c))
  have eq : mass l (turn c ∘ t) S + mass l (turn c ∘ t) (fun x => bit core x) =
      l.length := by
    unfold mass
    rw [← tally_add]
    have unit : ∀ x : Label, S x + bit core x = 1 := by decide +kernel
    simp only [unit,tally_const,Nat.mul_one]
  have := Nat.le_of_not_gt (fun lt => hn ⟨c,lt⟩)
  omega

end RainbowP5.Incidence
