module

public import EH26.ParamSchedule

/-! Integer dense scales and a finite growth contradiction. Costs can
be rational enclosures, provided the adjacent comparison includes all
one-sided errors. -/

@[expose] public section
namespace EH26.Param
open Cells.Grid EH25.Geo

def ratio (d : Nat) := 2^(40*loglog d)
def steps (d : Nat) := (loglog d)^9
def mesh (B d i : Nat) := 2^(8*loglog d+40*loglog d*(B+1)*i)
def relative (d : Nat) := 1 / ((loglog d:Rat)^6)

theorem nested (B d i : Nat) : mesh B d (i+1) = mesh B d i * ratio d^(B+1) := by
  unfold mesh ratio
  rw [Nat.mul_succ (40*loglog d*(B+1)) i, ← Nat.add_assoc,Nat.pow_add (n:=40*loglog d*(B+1)),Nat.pow_mul]

theorem finest (B d : Nat) : mesh B d (steps d) = largest B d := rfl

theorem u_bound (d : Nat) : logL d ≤ 2^loglog d :=
  Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
    (Nat.pow_le_pow_right (by decide) (by unfold loglog; omega))

theorem wide (d : Nat) : 4 ≤ ratio d := Nat.pow_le_pow_right (n:=2) (by decide)
    (show 2 ≤ 40*loglog d by unfold loglog; omega)

theorem mesh_bounds (B d : Nat) {i : Nat} (h : i ≤ steps d) :
    8*logL d^4 ≤ mesh B d i ∧ mesh B d i ≤ largest B d := by
  have e := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (u_bound d) 4)
  rw [← Nat.pow_mul,show (8:Nat) = 2^3 by decide,← Nat.pow_add] at e
  constructor
  · apply Nat.le_trans e
    apply Nat.pow_le_pow_right (by decide)
    have : 2 ≤ loglog d := by unfold loglog; omega
    omega
  · rw [← finest]
    exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)

theorem doubling {h : Nat → Rat} {M N : Nat} (p : 0 < M) (h₀ : 0 ≤ h 0)
    (rise : ∀ j < M*N, (1+1/(M:Rat))*h j ≤ h (j+1)) :
    (2:Rat)^N * h 0 ≤ h (M*N) := by
  let t : Rat := 1/(M:Rat)
  have a : 0 < t := quotient_pos (by decide) (Rat.natCast_pos.mpr p)
  have u : t*M = 1 := Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr p))
  have b : 2 ≤ (1+t)^M := by
    have v := bernoulli M (-t) (by grind)
    rw [show 1- -t = 1+t by grind] at v
    apply Rat.le_trans _ v
    clear rise
    grind
  have l (i : Nat) (hi : i ≤ M*N) : (1+t)^i * h 0 ≤ h i := by
    induction i with
    | zero => rw [Rat.pow_zero,Rat.one_mul]; exact Rat.le_refl
    | succ i ih =>
      apply Rat.le_trans _ (rise i hi)
      rw [Rat.pow_succ,Rat.mul_comm ((1+t)^i),Rat.mul_assoc]
      exact Rat.mul_le_mul_of_nonneg_left (ih (by omega)) (by grind)
  have c := Rat.mul_le_mul_of_nonneg_right (pow_mono (by decide) b N) h₀
  rw [← pow_exp] at c
  exact Rat.le_trans c (l _ (Nat.le_refl _))

theorem scale_selection {h f : Nat → Rat} {E : Rat} {B M N J : Nat}
    (p : 0 < M) (room : M*N ≤ J) (ceiling : ∀ i ≤ J, h i ≤ B)
    (lower : 0 ≤ h 0) (escape : (B:Rat) < (2:Rat)^N * h 0)
    (paid : ∀ i < J, (M:Rat)*E ≤ h i) (step : ∀ i < J, f i ≤ h (i+1)+E) :
    ∃ i < J, f i ≤ (1+2/(M:Rat))*h i := by
  apply Classical.byContradiction
  intro no
  apply Rat.not_le.mpr escape
  apply Rat.le_trans _ (ceiling _ room)
  apply doubling p lower
  intro i hi
  have m := Nat.lt_of_lt_of_le hi room
  have a := paid i m
  have b := step i m
  have g := Rat.not_le.mp (show ¬f i ≤ (1+2/(M:Rat))*h i from fun v => no ⟨i,m,v⟩)
  have v := Rat.natCast_pos.mpr p
  have t := Rat.mul_lt_mul_of_pos_left g v
  have w := Rat.mul_le_mul_of_nonneg_left b (Rat.le_of_lt v)
  apply Rat.le_of_mul_le_mul_left _ v
  have e := congrArg (fun x : Rat => x*h i) (Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt v))
  have r := congrArg (fun x : Rat => x*h i) (Rat.div_mul_cancel (a:=2) (Rat.ne_of_gt v))
  grind

end EH26.Param
