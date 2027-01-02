module

public import Green24.Column

@[expose] public section

namespace Green24.Column

theorem G_mono {p P q w : Int} (hp : 0 ≤ p) (le : p ≤ P) (hq : 0 ≤ q) (hw : 0 ≤ w) :
    G p q w ≤ G P q w := by
  have a := prod hp hq hw
  have b : G p q w ≤ 4*(p*w) := by rw [swap hp hq hw]; exact prod hp hw hq
  have c : G p q w ≤ 4*(q*w) := by
    have h : G p q w = G q w p := by unfold G; grind
    rw [h]; exact prod hq hw hp
  conv => rhs; unfold G
  split
  · exact c
  split
  · have := Int.mul_le_mul_of_nonneg_right le hw; omega
  split
  · have := Int.mul_le_mul_of_nonneg_right le hq; omega
  by_cases e : p+w ≤ q
  · have := Int.mul_nonneg (show 0 ≤ P+w-q by omega) (show 0 ≤ 4*w-(P+w-q) by omega)
    have := Int.mul_nonneg hw (show 0 ≤ P-p-(P+w-q) by omega)
    grind
  by_cases f : p+q ≤ w
  · have := Int.mul_nonneg (show 0 ≤ P+q-w by omega) (show 0 ≤ 4*q-(P+q-w) by omega)
    have := Int.mul_nonneg hq (show 0 ≤ P-p-(P+q-w) by omega)
    grind
  have eq : G p q w = 4*(p*q)-(p+q-w)*(p+q-w) := by
    unfold G; split <;> first | omega | simp [e,f]
  rw [eq]
  have := Int.mul_nonneg (show 0 ≤ P-p by omega) (show 0 ≤ 2*q+2*w-p-P by omega)
  grind

def hinge (x : Int) := if x ≤ 0 then 0 else x*x

theorem hinge_support (x y : Int) : hinge x + (if x ≤ 0 then 0 else 2*x)*(y-x) ≤ hinge y := by
  unfold hinge
  have := sq y
  have := sq (y-x)
  split
  · split <;> grind
  split
  · have := Int.mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ -y by omega)
    have := sq x
    grind
  grind

theorem convex (x y z a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (eq : (a+b)*x = b*y + a*z) :
    (a+b)*hinge x ≤ b*hinge y + a*hinge z := by
  have := Int.mul_le_mul_of_nonneg_left (hinge_support x y) hb
  have := Int.mul_le_mul_of_nonneg_left (hinge_support x z) ha
  have := congrArg (fun u => (if x ≤ 0 then 0 else 2*x)*u) eq
  grind

theorem hinge_form {p q w : Int} (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : 0 ≤ w) :
    G p q w = 4*p*q - (p+q-w)*(p+q-w) + hinge (p-q-w) + hinge (q-p-w) + hinge (w-p-q) := by
  have pos (x : Int) (h : 0 ≤ x) : hinge x = x*x := by
    unfold hinge; split
    · rw [show x=0 by omega]; rfl
    rfl
  have neg (x : Int) (h : x ≤ 0) : hinge x = 0 := if_pos h
  unfold G
  split
  · rw [pos (p-q-w) (by omega),neg (q-p-w) (by omega),neg (w-p-q) (by omega)]; grind
  split
  · rw [neg (p-q-w) (by omega),pos (q-p-w) (by omega),neg (w-p-q) (by omega)]; grind
  split
  · rw [neg (p-q-w) (by omega),neg (q-p-w) (by omega),pos (w-p-q) (by omega)]; grind
  rw [neg (p-q-w) (by omega),neg (q-p-w) (by omega),neg (w-p-q) (by omega)]; grind

theorem interp {p q w a b : Int} (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 2*b ≤ w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)*G p q w ≤ b*G p q (w+2*a)+a*G p q (w-2*b)+4*a*b*(a+b) := by
  rw [hinge_form hp hq (by omega),hinge_form hp hq (by omega : 0 ≤ w+2*a),
    hinge_form hp hq (by omega : 0 ≤ w-2*b)]
  have := convex (p-q-w) (p-q-(w+2*a)) (p-q-(w-2*b)) a b ha hb (by grind)
  have := convex (q-p-w) (q-p-(w+2*a)) (q-p-(w-2*b)) a b ha hb (by grind)
  have := convex (w-p-q) (w+2*a-p-q) (w-2*b-p-q) a b ha hb (by grind)
  grind

theorem interpJ {p q l r s v w a b : Int} (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : 0 ≤ l)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hv : 0 ≤ v) (hu : 2*b ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)*J p q l r s v w ≤ b*J p q l r s v (w+2*a)+a*J p q l r s v (w-2*b)+12*a*b*(a+b) := by
  have := interp hp hr hu ha hb
  have := interp hq hs hu ha hb
  have := interp hl hv hu ha hb
  unfold J
  grind

/-- When one width vanishes, transfer enough mass to the surviving
column, keeping each row total unchanged. -/
theorem enlarge {p q l r s v w h t : Int}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : 0 ≤ l) (hr : q ≤ r) (hs : l ≤ s) (hv : p ≤ v)
    (hw : 0 ≤ w) (ht : 0 ≤ t) (ord : t ≤ 3*h)
    (total : r+s+v=3*h+t) (room : p+q+l ≤ 3*h) :
    J p q l r s v w ≤ 4*h*(3*h-t)+4*t*w := by
  let P := min v (3*h-q-l)
  let Q := min r (3*h-P-l)
  let L := 3*h-P-Q
  have pa : p ≤ P := by unfold P; omega
  have qa : q ≤ Q := by unfold Q P; omega
  have la : l ≤ L := by unfold L Q; omega
  have pb : P ≤ v := by unfold P; omega
  have qb : Q ≤ r := by unfold Q; omega
  have lb : L ≤ s := by unfold L Q P; omega
  have b := column (show 0 ≤ P by omega) (show 0 ≤ Q by omega) (show 0 ≤ L by omega)
    qb lb pb hw (by unfold L; omega) total ord
  have := G_mono hp pa (show 0 ≤ r by omega) hw
  have := G_mono hq qa (show 0 ≤ s by omega) hw
  have := G_mono hl la (show 0 ≤ v by omega) hw
  unfold J at *
  omega

theorem endpoint {p q l P Q L r s v w z h t : Int}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : 0 ≤ l) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hL : 0 ≤ L)
    (hr : q+Q=r) (hs : l+L=s) (hv : p+P=v)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (total : r+s+v=3*h+t) (c : t ≤ p+q+l) (d : t ≤ P+Q+L)
    (stop : t = P+Q+L ∨ w=0 ∨ z=0) :
    J p q l r s v w + J P Q L r s v z ≤ 4*h*(3*h-t)+4*t*(w+z) := by
  have rr : 0 ≤ r := by omega
  have ss : 0 ≤ s := by omega
  have vv : 0 ≤ v := by omega
  have x := enlarge hp hq hl (show q ≤ r by omega) (show l ≤ s by omega)
    (show p ≤ v by omega) hw ht (by omega : t ≤ 3*h) total (by omega)
  have y := enlarge hP hQ hL (show Q ≤ r by omega) (show L ≤ s by omega)
    (show P ≤ v by omega) hz ht (by omega : t ≤ 3*h) total (by omega)
  rcases stop with e|e|e
  · have b := zero_bound hP hQ hL rr ss vv hz
    rw [← e] at b
    rw [Int.mul_add (4*t)]; omega
  · have b := zero_bound hp hq hl rr ss vv hw
    rw [e,Int.mul_zero] at b
    rw [e,Int.zero_add]; omega
  · have b := zero_bound hP hQ hL rr ss vv hz
    rw [e,Int.mul_zero] at b
    rw [e,Int.add_zero]; omega

theorem start {p q l P Q L r s v w z : Int}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : 0 ≤ l) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hL : 0 ≤ L)
    (hr : q+Q=r) (hs : l+L=s) (hv : p+P=v) (hw : 0 ≤ w) (hz : 0 ≤ z) :
    3*(J p q l r s v w + J P Q L r s v z) ≤ 4*(r+s+v)*(r+s+v) := by
  have rr : 0 ≤ r := by omega
  have ss : 0 ≤ s := by omega
  have vv : 0 ≤ v := by omega
  have e : p*r+q*s+l*v+P*r+Q*s+L*v = r*s+s*v+v*r := by rw [← hr,← hs,← hv]; grind
  have g : 3*(r*s+s*v+v*r) ≤ (r+s+v)*(r+s+v) := by
    have := sq (r-s)
    have := sq (s-v)
    have := sq (v-r)
    grind
  have := prod hp rr hw
  have := prod hq ss hw
  have := prod hl vv hw
  have := prod hP rr hz
  have := prod hQ ss hz
  have := prod hL vv hz
  unfold J
  grind

/-- Interpolate between price zero and the first vanishing width
or the full minority price. The two widths move by the same amount. -/
theorem interpolate {p q l P Q L r s v w z h a b : Int}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : 0 ≤ l) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hL : 0 ≤ L)
    (hr : q+Q=r) (hs : l+L=s) (hv : p+P=v)
    (hw : 2*b ≤ w) (hz : 2*b ≤ z) (ha : 0 ≤ a) (hb : 0 ≤ b) (pos : 0 < a+b)
    (total : r+s+v=3*h+3*(a+b)) (c : 3*(a+b) ≤ p+q+l) (d : 3*(a+b) ≤ P+Q+L)
    (stop : 3*(a+b) = P+Q+L ∨ w=2*b ∨ z=2*b) :
    let m := r+s+v
    3*(J p q l r s v w + J P Q L r s v z) ≤ 4*m*m - 36*a*(m-w-z)+72*a*a := by
  have rr : 0 ≤ r := by omega
  have ss : 0 ≤ s := by omega
  have vv : 0 ≤ v := by omega
  have x := interpJ hp hq hl rr ss vv hw ha hb
  have y := interpJ hP hQ hL rr ss vv hz ha hb
  have first := start hp hq hl hP hQ hL hr hs hv (by omega : 0 ≤ w+2*a) (by omega : 0 ≤ z+2*a)
  have last := endpoint hp hq hl hP hQ hL hr hs hv (by omega : 0 ≤ w-2*b)
    (by omega : 0 ≤ z-2*b) (by omega) total c d (by omega)
  have f := Int.mul_le_mul_of_nonneg_left first hb
  have g := Int.mul_le_mul_of_nonneg_left last ha
  dsimp only
  apply Int.le_of_mul_le_mul_left _ pos
  have e : b*(4*(r+s+v)*(r+s+v)) +
      3*(a*(4*h*(3*h-3*(a+b))+4*(3*(a+b))*(w-2*b+(z-2*b)))) + 72*a*b*(a+b) =
      (a+b)*(4*(r+s+v)*(r+s+v)-36*a*(r+s+v-w-z)+72*a*a) := by
    rw [total]; grind
  rw [← e]
  clear first last
  grind

end Green24.Column
