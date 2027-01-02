module

public import Green24.FiniteRun

@[expose] public section

namespace Green24.Run

structure Spread (c d u x y a : Nat) : Prop where
  ax : a ≤ x+(c+d+u)/3
  ay : a ≤ y+(c+d+u)/3
  xa : x ≤ a+(c+d+u)/3
  xy : x ≤ y+(c+d+u)/3
  ya : y ≤ a+(c+d+u)/3
  yx : y ≤ x+(c+d+u)/3

structure Box (p : Bool) (c d u x y a : Nat) : Prop where
  dp : 0 < d
  up : 0 < u
  ca : a+x+y=c
  spread : Spread c d u x y a
  enough : bill p c d ≤ total p c d u
  budget : d*(loss p x u+beta p*y) ≤ spare p c d u
  mix : 2*d*(8*allowance c u) ≤ Z d u x*(room p c d u x - d*beta p*y)+
    2*d*((x+u)*(x+u)+8*(kernel x y u+kernel a y u))

variable {p : Bool} {c d u x y a : Nat}

theorem Box.high (h : Box p c d u x y a) : x ≤ Run.high p c d u := by
  obtain ⟨ax,ay,xa,xy,ya,yx⟩ := h.spread
  have ca := h.ca
  have budget := (Nat.le_div_iff_mul_le h.dp).mpr
    (by rw [Nat.mul_comm]; exact h.budget : (loss p x u+beta p*y)*d ≤ spare p c d u)
  have alphaL : 0 < alpha p := by cases p <;> decide
  have rate : 0 < 2*alpha p-beta p := by cases p <;> decide
  unfold Run.high
  refine Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨?_,by omega⟩,?_⟩
  · have t : x-u ≤ spare p c d u/(alpha p*d) := by
      apply (Nat.le_div_iff_mul_le (Nat.mul_pos alphaL h.dp)).mpr
      rw [← Nat.mul_assoc,Nat.mul_comm (x-u)]
      apply (Nat.le_div_iff_mul_le h.dp).mp
      unfold loss at budget
      omega
    omega
  apply (Nat.le_div_iff_mul_le rate).mpr
  cases p <;> simp only [loss,alpha,beta,if_true,if_false,Bool.false_eq_true] at * <;> omega

theorem tune_le (p : Bool) (u : Nat) : tune p u ≤ u := by
  cases p <;> simp only [tune,if_true,if_false,Bool.false_eq_true] <;> omega

/-- Price the middle kernel at t and drop the first coordinate of
the last kernel. z may be used to pad the middle row. -/
theorem kernel_two {z t : Nat} (x y a u : Nat) (xz : x ≤ z) (_tz : t ≤ z) (tu : t ≤ u) :
    kernel x y u + kernel a y u ≤ (z-t)*(u-t)+(t+u)*y := by
  have first : kernel x y u ≤ t*y+(z-t)*(u-t) := by
    rcases Nat.le_total t x with tx|xt
    · exact Nat.le_trans (kernel_price y tx tu)
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right xz t)) _)
    · have := Nat.le_trans (kernel_product x y u) (Nat.mul_le_mul_right y xt); omega
  have last := Nat.le_trans (kernel_slope a y u) (Nat.mul_le_mul_right u (Nat.min_le_right a y))
  rw [Nat.add_mul,Nat.mul_comm u y]
  omega

private theorem drop_d {d v k Q S n : Nat} (dp : 0<d)
    (h : d*v+Q*(d*k) ≤ Q*S+d*n) : v+Q*k ≤ Q*S/d+n := by
  have e : d*((v+Q*k)-n) ≤ Q*S := by
    rw [Nat.mul_sub,Nat.mul_add,Nat.mul_left_comm d Q]
    omega
  rw [Nat.mul_comm] at e
  have := (Nat.le_div_iff_mul_le dp).mpr e
  omega

theorem Box.bound_y (h : Box p c d u x y a) :
    let t := smaller x (tune p u)
    let W := Z d u x
    16*allowance c u+(W*beta p)*y ≤
      2*((x+u)*(x+u))+16*((x-t)*(u-t))+W*room p c d u x/d+16*(t+u)*y := by
  let t := smaller x (tune p u)
  let W := Z d u x
  have tz : t ≤ x ∧ t ≤ u := by unfold t; rw [smaller_eq]; have := tune_le p u; omega
  have k := kernel_two x y a u (Nat.le_refl _) tz.1 tz.2
  have b := h.budget
  have ok : d*beta p*y ≤ room p c d u x := by
    rw [Nat.mul_add,← Nat.mul_assoc] at b
    unfold room; omega
  have g := Nat.mul_le_mul_left W ok
  have m := h.mix
  change 2*d*_ ≤ W*_+_ at m
  rw [Nat.mul_sub] at m
  have res := drop_d (v:=16*allowance c u) (k:=beta p*y) (Q:=W) (S:=room p c d u x)
    (n:=2*((x+u)*(x+u))+16*((x-t)*(u-t)+(t+u)*y)) h.dp (by
      have := Nat.mul_le_mul_left d k
      grind)
  dsimp only
  rw [Nat.mul_assoc (Z d u x) (beta p)]
  unfold W t at res
  rw [Nat.mul_add 16] at res
  rw [Nat.mul_assoc 16 (smaller x (tune p u)+u)]
  omega


private theorem pin {A B S T y : Nat} (h : A+S*y ≤ B+T*y) :
    (A-B+(T-S)-1)/(T-S) ≤ y ∧ (0 < S-T → y ≤ (B-A)/(S-T)) := by
  constructor
  · by_cases pos : 0 < T-S
    · have g := Nat.mul_le_mul_right y (show S ≤ T by omega)
      have p : (A-B+(T-S)-1)/(T-S) < y+1 := by
        apply (Nat.div_lt_iff_lt_mul pos).mpr
        rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm y,Nat.sub_mul]
        omega
      omega
    rw [show T-S=0 by omega,Nat.div_zero]
    omega
  intro pos
  apply (Nat.le_div_iff_mul_le pos).mpr
  rw [Nat.mul_comm,Nat.sub_mul]
  omega

theorem Box.yrange (h : Box p c d u x y a) : firstY p c d u x ≤ y ∧ y ≤ lastY p c d u x := by
  have bound := h.bound_y
  dsimp only at bound
  obtain ⟨lo,hi⟩ := pin bound
  obtain ⟨ax,ay,xa,xy,ya,yx⟩ := h.spread
  have ca := h.ca
  have b := h.budget
  have br : d*beta p*y ≤ room p c d u x := by
    rw [Nat.mul_add,← Nat.mul_assoc] at b; unfold room; omega
  rw [Nat.mul_comm] at br
  have e := (Nat.le_div_iff_mul_le (Nat.mul_pos h.dp (show 0 < beta p by cases p <;> decide))).mpr br
  unfold firstY lastY
  dsimp only
  split <;> omega

private theorem quad {x u z t : Nat} (xz : x ≤ z) (tu : t ≤ u) :
    2*((x+u)*(x+u))+16*((max x u-t)*(u-t))+6*u*(u-x) ≤
      8*(u*u)+16*((u-t)*(u-t))+(2*(z+3*u)+16*(u-t))*(x-u) := by
  rcases Nat.le_total x u with e|e
  · rw [Nat.max_eq_right e,Nat.sub_eq_zero_of_le e]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
    rw [Nat.add_sub_cancel_left]
    grind
  rw [Nat.max_eq_left e,Nat.sub_eq_zero_of_le e]
  have h := Nat.mul_le_mul_right (x-u) xz
  have eq : x-t=u-t+(x-u) := by omega
  rw [eq]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [Nat.add_sub_cancel_left] at *
  generalize u-t = k at *
  grind

private theorem extend {d v g l y Q W F n S R : Nat} (dp : 0<d) (_lp : 0<l)
    (b : d*(g+l*y) ≤ F)
    (mix : 2*d*(8*v) ≤ W*(F-d*g-d*l*y)+2*d*n)
    (cap : 2*n ≤ S+R*y) (price : l*W ≤ Q) (rate : R ≤ Q) :
    l*16*v+Q*g ≤ Q*F/d+l*S := by
  apply drop_d (Q:=Q) dp
  have less := Nat.mul_le_mul_left l mix
  have q := Nat.mul_le_mul_left (l*d) cap
  have w := Nat.mul_le_mul_right (F-d*g-d*l*y) price
  have z := Nat.mul_le_mul_right (d*l*y) rate
  have b' : d*g+d*l*y ≤ F := by rw [Nat.mul_add,← Nat.mul_assoc] at b; exact b
  have eq : F-d*g-d*l*y+d*g+d*l*y=F := by omega
  have hh := congrArg (fun r => Q*r) eq
  generalize F-d*g-d*l*y = j at *
  clear mix cap eq b b' dp price rate
  simp only [show 2*8=16 by rfl,Nat.mul_add, Nat.mul_assoc, Nat.mul_comm,Nat.mul_left_comm] at *
  omega

theorem Box.bound_x (h : Box p c d u x y a) :
    let k := alpha p
    let l := beta p
    let q := span p c d u
    let t := tune p u
    debit p c d u + (q*k)*(x-u) + lowerRate p c d u*(u-x) ≤
      credit p c d u + l*(2*(Run.high p c d u+3*u)+16*(u-t))*(x-u) := by
  let t := tune p u
  let S := 2*((x+u)*(x+u))+16*((max x u-t)*(u-t))
  let q := span p c d u
  have tu := tune_le p u
  have k := kernel_two x y a u (Nat.le_max_left _ _)
    (Nat.le_trans tu (Nat.le_max_right _ _)) tu
  have W : beta p*Z d u x ≤ q := by
    apply Nat.le_trans _ (Nat.le_max_right _ _)
    exact Nat.mul_le_mul_left _ (by have := h.high; unfold Z; omega)
  have r : 16*(t+u) ≤ q := Nat.le_max_left _ _
  have cap : 2*((x+u)*(x+u)+8*(kernel x y u+kernel a y u)) ≤ S+(16*(t+u))*y := by
    unfold S t; rw [Nat.mul_assoc 16 (tune p u+u)]; omega
  have e := extend h.dp (show 0 < beta p by cases p <;> decide) h.budget h.mix cap W r
  have t1 := Nat.mul_le_mul_left (beta p) (quad h.high tu)
  dsimp only
  unfold lowerRate credit debit
  unfold S q t at *
  unfold loss at e
  grind


theorem Box.xrange (h : Box p c d u x y a) :
    (upperRate p c d u=0 ∨ debit p c d u ≤ credit p c d u) ∧
    firstX p c d u ≤ x ∧ x ≤ lastX p c d u := by
  have b := h.bound_x
  dsimp only at b
  have high := h.high
  have ca := h.ca
  obtain ⟨ax,ay,xa,xy,ya,yx⟩ := h.spread
  have r : (if p then u-spare p c d u/(3*d) else 0) ≤ x := by
    cases p
    · exact Nat.zero_le _
    have h1 : 3*(u-x) ≤ spare true c d u/d := by
      have t := h.budget
      rw [Nat.mul_comm] at t
      have := (Nat.le_div_iff_mul_le h.dp).mpr t
      simp only [loss,alpha,if_true] at this
      omega
    have h2 : u-x ≤ spare true c d u/(3*d) := by
      rw [Nat.mul_comm 3,← Nat.div_div_eq_div_mul]; omega
    simp only [if_true]; omega
  have up := h.up
  have lp : 0 < lowerRate p c d u := by
    unfold lowerRate
    exact Nat.add_pos_right _ (Nat.mul_pos (by omega) (show 0 < beta p by cases p <;> decide))
  have l : u-(credit p c d u-debit p c d u)/lowerRate p c d u ≤ x := by
    rcases Nat.le_total u x with t|t
    · exact Nat.le_trans (Nat.sub_le ..) t
    rw [Nat.sub_eq_zero_of_le t,Nat.mul_zero,Nat.mul_zero] at b
    have : u-x ≤ (credit p c d u-debit p c d u)/lowerRate p c d u := by
      apply (Nat.le_div_iff_mul_le lp).mpr
      rw [Nat.mul_comm]; omega
    omega
  refine ⟨?_,?_,?_⟩
  · by_cases z : upperRate p c d u=0
    · exact .inl z
    unfold upperRate at z
    have := Nat.mul_le_mul_right (x-u) (Nat.le_of_lt (Nat.lt_of_sub_pos (Nat.pos_of_ne_zero z)))
    omega
  · unfold firstX
    exact Nat.max_le.mpr ⟨by omega,Nat.max_le.mpr ⟨r,l⟩⟩
  unfold lastX
  dsimp only
  split
  · exact high
  rename_i z
  have : x-u ≤ (credit p c d u-debit p c d u)/upperRate p c d u := by
    apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero z)).mpr
    rw [Nat.mul_comm,upperRate,Nat.sub_mul]
    omega
  omega

end Green24.Run
