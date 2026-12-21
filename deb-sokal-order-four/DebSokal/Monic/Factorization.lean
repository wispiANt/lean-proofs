module

public import DebSokal.Monic.Recurrence

/-!
# Linear factors for normalized rows

The normalization contributes a positive reciprocal factor to the polynomial update. The
signs at the previous roots therefore still alternate, and the next monic row splits into
distinct factors with positive constant terms.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three.Gen
open Triangles Peel Translate Translate.Root Finset
variable {s : Data} {n : ℕ}

def F (s : Data) (n : ℕ) (x : ℝ) := move (family s) x n 0
def jetAt (s : Data) (n j : ℕ) (x : ℝ) := move (family s) x n j

lemma jet (s : Data) (n j : ℕ) (x : ℝ) :
    Root.D (jetAt s n j) x (((j:ℝ)+1)*jetAt s n (j+1) x) := by
  apply Root.D.of_slope
  simpa only [one_mul,mul_one] using! row_slope (family s) x 1 n j

lemma jet_zero (s : Data) (n : ℕ) (x : ℝ) : Root.D (F s n) x (jetAt s n 1 x) := by
  simpa only [Nat.cast_zero,zero_add,one_mul] using! jet s n 0 x

lemma basic (s : Data) (n : ℕ) (x : ℝ) :
    F s n x = ∑ j ∈ range (n+1), family s n j * x^j := by
  simp [F,move]

lemma firstJet (s : Data) (n : ℕ) (x : ℝ) :
    x*jetAt s n 1 x = ∑ j ∈ range (n+1), family s n j * j * x^j := by
  rw [jetAt,move,mul_sum]
  apply sum_congr rfl
  intro j _
  cases j with
  | zero => simp
  | succ j => rw [Nat.choose_one_right,Nat.add_sub_cancel,pow_succ]; ring

lemma monic_row (s : Data) (n : ℕ) : Monic n (F s n) := by
  rw [funext (basic s n)]
  exact monic_sum _ _ (diag _ _)

def v (x : ℝ) := x*(1-x)
def u (s : Data) (n : ℕ) (x : ℝ) := s.a n+((n:ℝ)+s.p n)*x

theorem recurrence (s : Data) (n : ℕ) (x : ℝ) :
    F s (n+1) x = (s.p n)⁻¹ * (u s n x*F s n x + v x*jetAt s n 1 x) := by
  let A := family s
  let G := fun j : ℕ => (s.a n + (j:ℝ))*A n j * x^j
  let H := fun j : ℕ => ((n:ℝ)+s.p n-j)*A n j * x^(j+1)
  have a (j) : A (n+1) (j+1)*x^(j+1) = (s.p n)⁻¹ * (G (j+1) + H j) := by
    simp only [A,G,H,family,Nat.cast_succ];ring
  have b : A (n+1) 0*x^0 = (s.p n)⁻¹ * G 0 := by simp [A,G,family]
  have z : G (n+1) = 0 := by simp [G,A,(lower s).2 n (n+1) (by omega)]
  have t : F s (n+1) x = (s.p n)⁻¹ * ((∑ j ∈ range (n+1), G j) + ∑ j ∈ range (n+1), H j) := by
    rw [basic,sum_range_succ']
    change (∑ j ∈ range (n+1), A (n+1) (j+1)*x^(j+1)) + A (n+1) 0*x^0 = _
    simp only [a,b,← mul_sum,sum_add_distrib,← mul_add]
    rw [add_right_comm,← sum_range_succ' G,sum_range_succ G (n+1),z,add_zero]
  rw [t]
  congr 1
  rw [basic,v,mul_comm x (1-x),mul_assoc,firstJet,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [G,H,A,u,pow_succ]
  ring

def Simple (s : Data) (n : ℕ) (l : List ℝ) :=
  l.length=n ∧ Root.ordered 0 l ∧ F s n = Root.prod l

lemma next_alternates {s : Data} {n : ℕ} {l : List ℝ} (h : Simple s n l) :
    alternating l (F s (n+1)) := by
  obtain ⟨_,o,t⟩ := h
  apply transfer (derivative_alternates o)
  intro a ha
  have p := o.all _ ha
  have e := jet_zero s n (-a)
  rw [t] at e
  have := s.hp n
  refine ⟨(s.p n)⁻¹*(a*(1+a)),by positivity,?_⟩
  rw [recurrence,t,product_zero ha,e.unique (product_d _ _),v]; ring

theorem roots (s : Data) (n : ℕ) : ∃ l, Simple s n l := by
  induction n with
  | zero =>
    refine ⟨[],rfl,trivial,?_⟩
    funext x
    simp [basic,Root.prod,diag]
  | succ n ih =>
    obtain ⟨l,h⟩ := ih
    have a := next_alternates h
    obtain ⟨rfl,o,_⟩ := h
    have p : 0 < F s (l.length+1) (-0) := by
      rw [F,neg_zero,move_zero (lower s)]
      exact filled s _ _ (Nat.zero_le _)
    exact split_roots (monic_row _ _) p o a


end DebSokal.Three.Gen
