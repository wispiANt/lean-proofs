module

public import Green24.Minority

@[expose] public section

namespace Green24.Column

theorem one_column {p q l r s v u c d : Nat}
    (hr : q ≤ r) (hs : l ≤ s) (hv : p ≤ v)
    (sum : p+q+l=c) (total : r+s+v=c+d) (ord : d ≤ c) :
    3*(G4 p r u+G4 q s u+G4 l v u)+4*(c*d) ≤ 4*(c*c)+12*(d*u) := by
  have arg := column (p := 18*p) (q := 18*q) (l := 18*l) (r := 18*r)
    (s := 18*s) (v := 18*v) (u := 18*u) (h := 6*c) (d := 18*d)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  simp only [J,scaledG] at arg
  have eq : 4*(6*(c:Int))*(3*(6*c)-18*d)+4*(18*(d:Int))*(18*u) =
      108*(4*((c:Int)*c)-4*((c:Int)*d)+12*((d:Int)*u)) := by grind
  rw [eq] at arg
  omega

end Green24.Column
namespace Green24

theorem one_column_profile (h : Profile) (e : Int) (u : Nat) (ord : h.sum.d ≤ h.sum.c) :
    let c := h.sum.c
    let d := h.sum.d
    3*(h.cycle e fun i j => G4 i.c j.mass u)+4*(c*d) ≤ 4*(c*c)+12*(d*u) := by
  have s : h.a.c+h.b.c+h.c.c=h.sum.c := by simp only [Profile.sum,Cell.c]; omega
  have t : h.a.mass+h.b.mass+h.c.mass=h.sum.c+h.sum.d := by
    simp only [Profile.sum,Cell.mass,Cell.c]; omega
  have a : h.a.c ≤ h.a.mass := Nat.le_add_right _ _
  have b : h.b.c ≤ h.b.mass := Nat.le_add_right _ _
  have c : h.c.c ≤ h.c.mass := Nat.le_add_right _ _
  simp only [Profile.cycle]
  split
  · have := Column.one_column (u := u) a c b (by omega : h.b.c+h.a.c+h.c.c=h.sum.c)
      (by omega) ord
    omega
  · have := Column.one_column (u := u) a b c (by omega : h.c.c+h.a.c+h.b.c=h.sum.c) t ord
    omega

private theorem near_limit {c d u : Nat} (le : 2*u+d ≤ 2*c)
    (h : 4*((c+d)*(c+d))+4*(c*d) ≤ 4*(c*c)+12*(d*u)+9+4*((c+d-u)*(c+d-u))) :
    u+d ≤ c ∨ (d ≤ 3 ∧ u+d ≤ c+1) := by
  have bound : 4*((c:Int)-u)*((u:Int)+d-c) ≤ 9 := by
    have e := Int.ofNat_le.mpr h
    simp only [Int.natCast_add,Int.natCast_mul,Int.ofNat_sub (show u ≤ c+d by omega)] at e
    grind
  by_cases g : u+d ≤ c
  · exact .inl g
  have a := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ (u:Int)+d-c by omega)
    (show 0 ≤ (c:Int)-u by omega)
  rw [Int.mul_assoc] at bound
  by_cases f : u+d ≤ c+1
  · rw [Int.mul_one] at a
    omega
  have z := Int.mul_le_mul_of_nonneg_left (show (2:Int) ≤ (u:Int)+d-c by omega)
    (show 0 ≤ (c:Int)-u by omega)
  omega

theorem profile_range (h : Profile) (e : Int) (u : Nat) (ord : h.sum.d ≤ h.sum.c)
    (large : 720 ≤ h.sum.c*h.sum.d)
    (le : 2*u+h.sum.d ≤ 2*h.sum.c)
    (sl : 3*(h.cycle e fun i j => min i.c j.mass) + u ≥ 2*h.sum.mass)
    (cap : 3*(h.cycle e fun i j => G4 i.c j.mass u)+9+4*((h.sum.mass-u)*(h.sum.mass-u)) ≥
      4*(h.sum.mass*h.sum.mass)) :
    3*h.sum.d ≤ 2*h.sum.c ∧ (u+h.sum.d ≤ h.sum.c ∨ (h.sum.d ≤ 3 ∧ u+h.sum.d ≤ h.sum.c+1)) := by
  have sc : h.cycle e (fun i j => min i.c j.mass) ≤ h.sum.c := by
    have : h.sum.c=h.a.c+h.b.c+h.c.c := by simp only [Profile.sum,Cell.c]; omega
    unfold Profile.cycle
    split <;> dsimp only <;> omega
  rw [show h.sum.mass = h.sum.c+h.sum.d from rfl] at sl cap
  have col := one_column_profile h e u ord
  dsimp only at col
  have near := near_limit le (by omega)
  have lo : 5 ≤ h.sum.c := by
    by_cases h' : h.sum.c ≤ 4
    · have := Nat.mul_le_mul h' (show h.sum.d ≤ 4 by omega)
      omega
    omega
  exact ⟨by omega,near⟩

def rawCharge (m c d l f g u : Nat) (two : Bool) : Int :=
  let r : Int := if two then 394*(c:Int)-300*d else 794*(c:Int)-600*d
  400*((m:Int)*m-((m:Int)-u)*(m-u)) + 1800 + r*d +
    (if two then 150*((f:Int)-g)-600*l else -1200*(l:Int))

theorem charge_iff {m c d l f g u M i : Nat} (small : c < 100*d) (le : u ≤ m) (two : Bool) :
    Charge m c d l f g u M i two ↔ 1200*(M:Int) ≤ rawCharge m c d l f g u two + 400*i := by
  unfold Charge rounding saving rawCharge
  cases two <;> simp only [small,if_true,if_false,Bool.false_eq_true]
  all_goals
    rw [← Int.ofNat_le]
    simp only [Int.natCast_add,Int.natCast_mul,Int.ofNat_sub le]
    grind
