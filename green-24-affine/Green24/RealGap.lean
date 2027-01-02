module

public import Green24.Interpolation

@[expose] public section

namespace Green24.Column

theorem scaledG (p q w : Nat) :
    G (18*p) (18*q) (18*w) = 324*(G4 p q w : Int) := by
  unfold G4 G
  by_cases a : q+w ≤ p
  · rw [if_pos a,if_pos (show (18:Int)*q+18*w ≤ 18*p by omega)]
    simp; grind
  rw [if_neg a,if_neg (show ¬ (18:Int)*q+18*w ≤ 18*p by omega)]
  by_cases b : p+w ≤ q
  · rw [if_pos b,if_pos (show (18:Int)*p+18*w ≤ 18*q by omega)]
    simp; grind
  rw [if_neg b,if_neg (show ¬ (18:Int)*p+18*w ≤ 18*q by omega)]
  by_cases c : p+q ≤ w
  · rw [if_pos (show (18:Int)*p+18*q ≤ 18*w by omega),Nat.sub_eq_zero_of_le c]
    simp; grind
  have t := Nat.mul_le_mul (show p+q-w ≤ 2*p by omega) (show p+q-w ≤ 2*q by omega)
  rw [show 2*p*(2*q)=4*(p*q) by grind] at t
  rw [if_neg (show ¬ (18:Int)*p+18*q ≤ 18*w by omega),Int.ofNat_sub t]
  simp [Int.ofNat_sub (show w ≤ p+q by omega)]
  grind

/-- Scale lengths by 18. A third of the desired price is 4k.
The interpolation endpoint is integral even if it is set by a width. -/
theorem scaled_ineq {p q l P Q L r s v w z m k : Nat}
    (hr : q+Q=r) (hs : l+L=s) (hv : p+P=v)
    (total : r+s+v=m) (width : k+w+z=m)
    (ord : P+Q+L ≤ p+q+l) (near : 2*k ≤ 3*(P+Q+L)) :
    let A := J (18*p) (18*q) (18*l) (18*r) (18*s) (18*v) (18*w)
    let D := J (18*P) (18*Q) (18*L) (18*r) (18*s) (18*v) (18*z)
    3*(A+D) ≤ 1296*(m:Int)*m - 1440*(k:Int)*k := by
  let a := 4*(k:Int)
  let b := min (6*((P:Int)+Q+L)-a) (min (9*(w:Int)) (9*(z:Int)))
  let h := 6*(m:Int)-a-b
  have hp : 0 ≤ 18*(p:Int) := by omega
  have hq : 0 ≤ 18*(q:Int) := by omega
  have hl : 0 ≤ 18*(l:Int) := by omega
  have hP : 0 ≤ 18*(P:Int) := by omega
  have hQ : 0 ≤ 18*(Q:Int) := by omega
  have hL : 0 ≤ 18*(L:Int) := by omega
  have r' : 18*(q:Int)+18*Q=18*r := by omega
  have s' : 18*(l:Int)+18*L=18*s := by omega
  have v' : 18*(p:Int)+18*P=18*v := by omega
  have M : 18*(r:Int)+18*s+18*v=18*m := by omega
  have ha : 0 ≤ a := by unfold a; omega
  have hb : 0 ≤ b := by unfold b a; omega
  dsimp only
  by_cases pos : 0 < a+b
  · have arg := interpolate hp hq hl hP hQ hL r' s' v'
      (by unfold b; omega : 2*b ≤ 18*(w:Int)) (by unfold b; omega : 2*b ≤ 18*(z:Int))
      ha hb pos (h := h) (by unfold h; omega) (by unfold b; omega) (by unfold b; omega)
      (by unfold b; omega)
    dsimp only at arg
    rw [M,show 18*(m:Int)-18*w-18*z=18*k by omega] at arg
    unfold a at arg
    grind
  · have arg := start hp hq hl hP hQ hL r' s' v' (by omega : 0 ≤ 18*(w:Int)) (by omega : 0 ≤ 18*(z:Int))
    rw [M] at arg
    have e : k=0 := by unfold a at *; omega
    rw [e]
    grind

theorem cyclic {p q l P Q L r s v w z m k : Nat}
    (hr : q+Q=r) (hs : l+L=s) (hv : p+P=v)
    (total : r+s+v=m) (width : k+w+z=m)
    (ord : P+Q+L ≤ p+q+l) (near : 2*k ≤ 3*(P+Q+L)) :
    27*(G4 p r w+G4 q s w+G4 l v w+G4 P r z+G4 Q s z+G4 L v z)+40*(k*k) ≤ 36*(m*m) := by
  have arg := scaled_ineq hr hs hv total width ord near
  simp only [J,scaledG] at arg
  rw [show 1296*(m:Int)*m = 1296*((m:Int)*m) by grind,
    show 1440*(k:Int)*k = 1440*((k:Int)*k) by grind] at arg
  omega

end Green24.Column

namespace Green24

theorem realGap : RealGap := by
  intro h w e he
  dsimp only
  intro width ord near
  have s : h.a.mass+h.b.mass+h.c.mass = h.sum.mass := by
    simp only [Profile.sum,Cell.mass,Cell.c]; omega
  have wd : h.sum.mass-w.mass+w.c+w.d = h.sum.mass := by unfold Cell.mass at *; omega
  have a : h.a.c+h.a.d=h.a.mass := rfl
  have b : h.b.c+h.b.d=h.b.mass := rfl
  have c : h.c.c+h.c.d=h.c.mass := rfl
  simp only [Profile.sum,Cell.c] at ord
  change 2*(h.sum.mass-w.mass) ≤ 3*(h.a.d+h.b.d+h.c.d) at near
  have co : h.a.d+h.b.d+h.c.d ≤ h.a.c+h.b.c+h.c.c := by unfold Cell.c; omega
  rcases he with rfl|rfl
  · have := Column.cyclic a c b (by omega : h.a.mass+h.c.mass+h.b.mass=h.sum.mass)
      wd (by omega) (by omega)
    simp only [Profile.cycle,if_true,realSlot]
    omega
  · have := Column.cyclic a b c s wd (by omega) (by omega)
    simp [Profile.cycle,realSlot]
    omega

end Green24
