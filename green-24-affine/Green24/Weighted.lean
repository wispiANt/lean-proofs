module

public import Green24.Range

@[expose] public section

namespace Green24.Column

def huber (b z : Int) := z*z-hinge (z-b)-hinge (-z-b)

theorem huber_even (b z : Int) : huber b (-z) = huber b z := by
  unfold huber
  rw [Int.neg_neg]
  grind

theorem huber_hi {b z : Int} (hb : 0 ≤ b) (hz : b ≤ z) :
    huber b z = 2*b*z-b*b := by
  unfold huber hinge
  rw [if_pos (show -z-b ≤ 0 by omega)]
  split
  · rw [show z=b by omega]; grind
  grind

theorem huber_mid {b z : Int} (l : -b ≤ z) (r : z ≤ b) :
    huber b z = z*z := by
  unfold huber hinge
  rw [if_pos (by omega),if_pos (by omega)]
  omega

theorem kernel_identity (x b y : Nat) :
    let X : Int := 2*x
    let Y : Int := 2*y
    let B : Int := 2*b
    4*(G4 x b y:Int) = 2*B*(X+Y)-B*B-huber B (X-Y)+hinge (B-(X+Y)) := by
  dsimp only
  unfold G4
  by_cases h : b+y ≤ x
  · rw [if_pos h,huber_hi (by omega) (by omega),hinge,if_pos (by omega)]
    simp; grind
  rw [if_neg h]
  by_cases k : x+y ≤ b
  · rw [if_pos k,huber_mid (by omega) (by omega),hinge]
    simp only [Int.natCast_mul]
    split
    · rw [show (b:Int)=(x:Int)+y by omega]; grind
    grind
  rw [if_neg k,hinge,if_pos (by omega)]
  by_cases z : x+b ≤ y
  · rw [← huber_even,huber_hi (by omega) (by omega),Nat.sub_eq_zero_of_le z]
    simp; grind
  rw [huber_mid (by omega) (by omega)]
  have t := Nat.mul_le_mul (show x+b-y ≤ 2*x by omega) (show x+b-y ≤ 2*b by omega)
  rw [show 2*x*(2*b)=4*(x*b) by grind] at t
  rw [Int.ofNat_sub t]
  simp [Int.ofNat_sub (show y ≤ x+b by omega)]
  grind

def radial (b s n v : Int) := 32*(hinge (b-s+v)+hinge (b-s-v))-2*n*v*v

theorem radial_max {b s n v : Int} (_hb : 0 ≤ b) (hn : 0 ≤ n) (hn' : n ≤ 16)
    (lo : -s ≤ v) (hi : v ≤ s) :
    radial b s n v ≤ max (64*hinge (b-s)) (32*(b*b+hinge (b-2*s))-2*n*s*s) := by
  suffices aux : ∀ w : Int, 0 ≤ w → w ≤ s →
      radial b s n w ≤ max (64*hinge (b-s)) (32*(b*b+hinge (b-2*s))-2*n*s*s) by
    by_cases h : 0 ≤ v
    · exact aux v h hi
    have e : radial b s n v = radial b s n (-v) := by
      unfold radial
      rw [show b-s+ -v=b-s-v by omega,show b-s- -v=b-s+v by omega]; grind
    rw [e]
    exact aux _ (by omega) (by omega)
  intro w hw ws
  have sqle := Int.mul_nonneg (show 0 ≤ s-w by omega) (show 0 ≤ s+w by omega)
  have rate := Int.mul_nonneg (show 0 ≤ 16-n by omega) sqle
  have pos := Int.mul_nonneg hn (sq w)
  unfold radial
  by_cases a : b-s+w ≤ 0
  · rw [hinge,if_pos a,hinge,if_pos (by omega)]
    have z : 0 ≤ hinge (b-s) := by unfold hinge; split; omega; apply sq
    grind
  by_cases c : b-s-w ≤ 0
  · rw [hinge,if_neg a,hinge,if_pos c]
    by_cases d : 32*(b-s+w)*(b-s+w) ≤ 2*n*w*w
    · have z : 0 ≤ hinge (b-s) := by unfold hinge; split; omega; apply sq
      grind
    have t : 0 ≤ hinge (b-2*s) := by unfold hinge; split; omega; apply sq
    have j := Int.mul_nonneg (show 0 ≤ s-w by omega) (show 0 ≤ 32*(b-s+w)-2*n*w by
      by_cases e : w ≤ b-s+w
      · have := Int.mul_le_mul_of_nonneg_right hn' hw; grind
      have := Int.mul_le_mul_of_nonneg_left (show b-s+w ≤ w by omega)
        (show 0 ≤ 32*(b-s+w) by omega)
      apply Int.le_of_mul_le_mul_right _ (show 0 < w by omega)
      grind)
    have := Int.mul_nonneg (show 0 ≤ 16-n by omega) (sq (s-w))
    grind
  rw [hinge,if_neg a,hinge,if_neg c]
  have z : (b-2*s)*(b-2*s) ≤ (s-w)*(s+w)+hinge (b-2*s) := by
    unfold hinge
    split
    · have := Int.mul_nonneg (show 0 ≤ (s-w)-(2*s-b) by omega) (show 0 ≤ s-w+(2*s-b) by omega)
      have := Int.mul_nonneg hw (show 0 ≤ s-w by omega)
      grind
    omega
  grind

def angular (b d n t : Int) := 2*n*t*t-32*(huber b (d+t)+huber b (d-t))

private theorem middle {b d n t : Int} (hb : 0 ≤ b) (_hd : 0 ≤ d) (hn : 0 ≤ n)
    (hn' : n ≤ 16) (ht : 0 ≤ t) (endpt : t ≤ d+b) :
    (16-n)*angular b d n t ≤ -64*(16-n)*d*d+32*(32-n)*hinge (d-b) := by
  have l : 0 ≤ 16-n := by omega
  unfold angular
  by_cases h : d+t ≤ b
  · rw [huber_mid (by omega) h,huber_mid (by omega) (by omega),hinge,if_pos (by omega)]
    have := Int.mul_nonneg l (Int.mul_nonneg (show 0 ≤ 32-n by omega) (sq t))
    grind
  rw [huber_hi hb (by omega)]
  by_cases a : b ≤ d-t
  · rw [huber_hi hb a,hinge]
    have z : 0 ≤ (d-b)*(d-b)-t*t := by
      have := Int.mul_nonneg (show 0 ≤ d-b-t by omega) (show 0 ≤ d-b+t by omega)
      grind
    have := Int.mul_nonneg l (Int.mul_nonneg hn z)
    have := sq (n*(d-b))
    split
    · rw [show d=b by omega,show t=0 by omega]; grind
    grind
  rw [huber_mid (by omega) (by omega),hinge]
  split
  · have z := Int.mul_nonneg (show 0 ≤ b-d by omega) (show 0 ≤ 2*t-(b-d) by omega)
    have := Int.mul_nonneg l z
    have := Int.mul_nonneg l (Int.mul_nonneg l (sq t))
    grind
  · have := sq ((16-n)*t-16*(d-b))
    grind

private theorem past {b d n t : Int} (hb : 0 ≤ b) (hd : 0 ≤ d) (h : d+b ≤ t) :
    angular b d n t = 2*n*t*t-128*b*t+64*b*b := by
  unfold angular
  rw [huber_hi hb (by omega),← huber_even b (d-t),huber_hi hb (by omega)]
  grind

theorem angular_max {b d n t s : Int} (hb : 0 ≤ b) (hd : 0 ≤ d) (hn : 0 ≤ n)
    (hn' : n ≤ 16) (ht : 0 ≤ t) (ts : t ≤ s) :
    (16-n)*angular b d n t ≤
      max (-64*(16-n)*d*d+32*(32-n)*hinge (d-b)) ((16-n)*angular b d n s) := by
  have l : 0 ≤ 16-n := by omega
  by_cases a : t ≤ d+b
  · have := middle hb hd hn hn' ht a
    omega
  by_cases z : 64*b ≤ n*(s+t)
  · have h : angular b d n t ≤ angular b d n s := by
      rw [past hb hd (by omega),past hb hd (by omega)]
      have := Int.mul_nonneg (show 0 ≤ s-t by omega) (show 0 ≤ n*(s+t)-64*b by omega)
      grind
    have := Int.mul_le_mul_of_nonneg_left h l
    omega
  have h : angular b d n t ≤ angular b d n (d+b) := by
    rw [past hb hd (by omega),past hb hd (by omega)]
    have := Int.mul_le_mul_of_nonneg_left (show d+b+t ≤ s+t by omega) hn
    have := Int.mul_nonneg (show 0 ≤ t-(d+b) by omega) (show 0 ≤ 64*b-n*(d+b+t) by omega)
    grind
  have := Int.mul_le_mul_of_nonneg_left h l
  have := middle hb hd hn hn' (show 0 ≤ d+b by omega) (Int.le_refl _)
  omega

def absZ (x : Int) := max x (-x)

theorem angular_abs (b d n t : Int) :
    angular b d n t = angular b (absZ d) n (absZ t) := by
  have f (a : Int) : angular b d n (-a) = angular b d n a := by
    unfold angular
    rw [show d+ -a=d-a by omega, show d- -a=d+a by omega]
    grind
  have g (a : Int) : angular b (-d) n a = angular b d n a := by
    unfold angular
    rw [show -d+a= -(d-a) by omega,show -d-a= -(d+a) by omega,huber_even,huber_even]
    grind
  unfold absZ
  rcases (show max d (-d) = d ∨ max d (-d) = -d by omega) with a|a <;>
    rcases (show max t (-t) = t ∨ max t (-t) = -t by omega) with z|z <;>
    simp only [a,z,g,f]

def weighted (x B u n : Int) :=
  let s := x+u
  let d := absZ (x-u)
  (16-n)*(32*(4*B*s-2*B*B)+8*n*x*u) +
    max (-64*(16-n)*d*d+32*(32-n)*hinge (d-B)) ((16-n)*angular B d n s) +
    (16-n)*max (64*hinge (B-s)) (32*(B*B+hinge (B-2*s))-2*n*s*s)

theorem weighted_aux {a b f g B n : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hB : 0 ≤ B) (hn : 0 ≤ n) (hn' : n ≤ 16) :
    let x := a+b
    let u := f+g
    let i := a*f+b*g
    let o := (2*B*(2*a+2*g)-B*B-huber B (2*a-2*g)+hinge (B-(2*a+2*g)))+
      (2*B*(2*b+2*f)-B*B-huber B (2*b-2*f)+hinge (B-(2*b+2*f)))
    (16-n)*(32*o+16*n*i) ≤ weighted x B u n := by
  intro x u i o
  let t := a-b+f-g
  let v := a-b-f+g
  let s := x+u
  let d := x-u
  have eq : 32*o+16*n*i = 32*(4*B*s-2*B*B)+8*n*x*u+angular B d n t+radial B s n v := by
    unfold angular radial o i
    rw [show d+t=2*a-2*g by unfold d t x u; omega,
        show d-t=2*b-2*f by unfold d t x u; omega,
        show B-s+v=B-(2*b+2*f) by unfold v s x u; omega,
        show B-s-v=B-(2*a+2*g) by unfold v s x u; omega]
    unfold s x u t v
    grind
  rw [eq,angular_abs,Int.mul_add,Int.mul_add]
  have a1 := angular_max hB (show 0 ≤ absZ d by unfold absZ; omega) hn hn'
    (show 0 ≤ absZ t by unfold absZ; omega) (show absZ t ≤ s by unfold absZ t s x u; omega)
  have a2 := radial_max hB hn hn' (show -s ≤ v by unfold s v x u; omega)
    (show v ≤ s by unfold s v x u; omega)
  exact Int.add_le_add (Int.add_le_add (Int.le_refl _) a1)
    (Int.mul_le_mul_of_nonneg_left a2 (by omega))

end Green24.Column

namespace Green24
open Column

theorem weighted_slot (i j w : Cell) (n : Int) (hn : 0 ≤ n) (hn' : n ≤ 16) :
    (16-n)*(32*16*(outerSlot i j w:Int)+16*n*(innerSlot i j w:Int)) ≤
      Column.weighted i.c (2*j.d) w.c n + (16-n)*256 := by
  have p := weighted_aux (a := i.x) (b := i.y) (f := w.x) (g := w.y) (B := 2*j.d)
    (by omega) (by omega) (by omega) (by omega) (by omega) hn hn'
  dsimp only at p
  rw [← kernel_identity, ← kernel_identity] at p
  have a := (kernel_floor i.x j.d w.y).2
  have b := (kernel_floor i.y j.d w.x).2
  have q (x y : Nat) : kernel x j.c y ≤ x*y := by
    rw [kernel_swap]; exact kernel_product _ _ _
  have k := Nat.add_le_add (q i.x w.x) (q i.y w.y)
  have kk := Int.ofNat_le.mpr k
  simp only [Int.natCast_add,Int.natCast_mul] at kk
  have o : 16*(outerSlot i j w:Int) ≤ 4*(G4 i.x j.d w.y:Int)+4*(G4 i.y j.d w.x:Int)+8 := by
    unfold outerSlot; omega
  have d := Int.mul_le_mul_of_nonneg_left kk hn
  have step : 32*16*(outerSlot i j w:Int)+16*n*(innerSlot i j w:Int) ≤
      32*(4*(G4 i.x j.d w.y:Int)+4*(G4 i.y j.d w.x:Int))+16*n*((i.x:Int)*w.x+(i.y:Int)*w.y)+256 := by
    simp only [innerSlot,Int.natCast_add,Int.mul_assoc] at d ⊢
    omega
  have t := Int.mul_le_mul_of_nonneg_left step (show 0 ≤ 16-n by omega)
  rw [Int.mul_add (16-n) _ 256] at t
  simp only [Cell.c,Int.natCast_add]
  exact Int.le_trans t (Int.add_le_add p (Int.le_refl _))

end Green24
