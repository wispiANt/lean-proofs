module

public import Green24.RealGap

@[expose] public section

namespace Green24

theorem kernel_floor (a b w : Nat) :
    G4 a b w ≤ 4*kernel a b w ∧ 4*kernel a b w ≤ G4 a b w+1 := by
  have r := rounding_kernel a b w
  constructor
  · unfold G4
    split
    · rename_i h
      rw [kernel_wide_left _ _ _ h]; omega
    split
    · rename_i h
      rw [kernel_wide_right _ _ _ h]; omega
    have := kernel_loss a b w (by omega) (by omega)
    omega
  · split at r <;> omega

theorem kernel_swap (a b w : Nat) : kernel a b w = kernel a w b := by
  have g := Column.swap (p := 18*a) (q := 18*b) (w := 18*w) (by omega) (by omega) (by omega)
  rw [Column.scaledG, Column.scaledG] at g
  have := kernel_floor a b w
  have := kernel_floor a w b
  omega

theorem kernel_price {x u t : Nat} (b : Nat) (hx : t ≤ x) (hu : t ≤ u) :
    kernel x b u ≤ t*b+(x-t)*(u-t) := by
  have h := Column.support (t := 18*t) (p := 18*x) (q := 18*u) (w := 18*b)
    (by omega) (by omega) (by omega) (by omega)
  rw [Column.scaledG] at h
  have e : (18:Int)*t*(18*b)+(18*x-18*t)*(18*u-18*t) =
      324*((t:Int)*b + ((x:Int)-t)*((u:Int)-t)) := by grind
  rw [e] at h
  have cast : ((t*b+(x-t)*(u-t) : Nat) : Int) =
      (t:Int)*b + ((x:Int)-t)*((u:Int)-t) := by simp [Int.ofNat_sub hx,Int.ofNat_sub hu]
  rw [← cast] at h
  have := kernel_floor x u b
  rw [kernel_swap x b u]
  omega

theorem kernel_join (x y b u v : Nat) :
    kernel x b u + kernel y b v ≤ kernel (x+y) b (u+v) := by
  rw [kernel_swap (x+y) b (u+v)]
  let t := depth (x+y) (u+v) b
  have tx : t ≤ x+y := by unfold t depth smaller; omega
  have tu : t ≤ u+v := by unfold t depth smaller; omega
  change _ ≤ t*b+(x+y-t)*(u+v-t)
  let i := min t (min x u)
  let j := min (t-i) (min y v)
  have a := kernel_price b (show i ≤ x by unfold i; omega) (show i ≤ u by unfold i; omega)
  have c := kernel_price b (show j ≤ y by unfold j; omega) (show j ≤ v by unfold j; omega)
  by_cases h : i+j=t
  · have e : x+y-t=x-i+(y-j) := by unfold j i at *; omega
    have f : u+v-t=u-i+(v-j) := by unfold j i at *; omega
    rw [e,f,← h,Nat.add_mul,Nat.add_mul,Nat.mul_add,Nat.mul_add]
    omega
  · have eq : i = min x u ∧ j = min y v := by unfold j i at *; omega
    have cap (p q k : Nat) (e : k=min p q) : kernel p b q ≤ k*b := by
      rw [kernel_swap p b q,e]
      exact kernel_slope p q b
    have mul := Nat.mul_le_mul_right b (show i+j ≤ t by unfold j i; omega)
    rw [Nat.add_mul] at mul
    have := cap _ _ _ eq.1
    have := cap _ _ _ eq.2
    omega

def innerSlot (i j w : Cell) := kernel i.x j.c w.x + kernel i.y j.c w.y
def outerSlot (i j w : Cell) := kernel i.x j.d w.y + kernel i.y j.d w.x

theorem inner_slot_cap (i j w : Cell) : innerSlot i j w ≤ kernel i.c j.c w.c :=
  kernel_join _ _ _ _ _

theorem outer_slot_cap (i j w : Cell) : outerSlot i j w ≤ kernel i.c j.d w.c := by
  have h := kernel_join i.x i.y j.d w.y w.x
  rw [Nat.add_comm w.y] at h
  exact h

theorem kernel_zero_right (a w : Nat) : kernel a 0 w = 0 := by
  have := kernel_product a 0 w
  simp at this
  exact this

theorem kernel_zero_left (a w : Nat) : kernel 0 a w = 0 := by
  have := kernel_product 0 a w
  simp at this
  exact this

theorem outer_eq (i j w : Cell) : crossCap i j w = outerSlot i j w := by
  have h := outer_slot_cap i j w
  unfold outerSlot Cell.c at *
  simp only [crossCap,joint,Cell.main,Cell.other,Cell.mass,Cell.c,Nat.add_zero,Nat.zero_add,
    kernel_zero_right,kernel_zero_left,smaller_eq]
  exact Nat.min_eq_right h

theorem main_le_slots (i j w : Cell) :
    primary i j w ≤ innerSlot i j w + outerSlot i j w := by
  unfold primary innerSlot outerSlot
  rw [smaller_eq]
  omega

theorem slot_product (i j w : Cell) :
    innerSlot i j w ≤ i.x*w.x+i.y*w.y ∧
    outerSlot i j w ≤ j.d*(min i.x w.y+min i.y w.x) := by
  constructor
  · unfold innerSlot
    rw [kernel_swap i.x,kernel_swap i.y]
    exact Nat.add_le_add (kernel_product _ _ _) (kernel_product _ _ _)
  · unfold outerSlot
    rw [kernel_swap i.x,kernel_swap i.y,Nat.mul_comm j.d,Nat.add_mul]
    exact Nat.add_le_add (kernel_slope _ _ _) (kernel_slope _ _ _)

/-- Complementary second digits couple the two counts, even if the
two separate product bounds would both be attained. -/
private theorem product_mix {a b f g t z v : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (e : t = min a g + min b f)
    (large : z = max (a+b) (f+g)) (small : v = min (a+b) (f+g)) :
    4*z*t + 8*(a*f+b*g) ≤ 4*z*v + (z+v)*(z+v) := by
  let S := a+b+f+g-2*t
  let A := a+f-b-g
  have p : 0 ≤ S+A := by unfold S A; omega
  have q : 0 ≤ S-A := by unfold S A; omega
  have diff := Int.mul_nonneg p q
  have gap := Column.sq (a-f-b+g)
  have dec := Int.mul_nonneg (show 0 ≤ t by omega) (show 0 ≤ v-t by omega)
  unfold S A at diff
  rcases Int.le_total (a+b) (f+g) with h|h
  · rw [show z=f+g by omega] at *
    rw [show v=a+b by omega] at *
    grind
  · rw [show z=a+b by omega] at *
    rw [show v=f+g by omega] at *
    grind

theorem slot_mix (i j w : Cell) :
    let x := i.c
    let u := w.c
    let z := max x u
    let b := j.d
    4*z*outerSlot i j w + 8*b*innerSlot i j w ≤
      b*(4*z*min x u + (x+u)*(x+u)) := by
  let t := min i.x w.y + min i.y w.x
  let z := max i.c w.c
  let v := min i.c w.c
  have q := product_mix (a := i.x) (b := i.y) (f := w.x) (g := w.y)
    (t := t) (z := z) (v := v) (by omega) (by omega) (by omega) (by omega)
    (by unfold t; omega) (by unfold z Cell.c; omega) (by unfold v Cell.c; omega)
  have eq : z+v=i.c+w.c := by unfold z v; omega
  have a : 4*z*t + 8*(i.x*w.x+i.y*w.y) ≤ 4*z*v + (i.c+w.c)*(i.c+w.c) := by
    rw [← eq]
    exact_mod_cast q
  obtain ⟨p,r⟩ := slot_product i j w
  have b := Nat.mul_le_mul_left j.d a
  have c := Nat.mul_le_mul_left (4*z) r
  have d := Nat.mul_le_mul_left (8*j.d) p
  change 4*z*_ + 8*j.d*_ ≤ j.d*(4*z*v + (i.c+w.c)*(i.c+w.c))
  change 4*z*_ ≤ 4*z*(j.d*t) at c
  grind

end Green24
