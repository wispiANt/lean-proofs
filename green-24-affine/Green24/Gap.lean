module

public import Green24.Large

@[expose] public section

namespace Green24

def loss (a b w : Nat) := a*b - kernel a b w

theorem kernel_product (a b w : Nat) : kernel a b w ≤ a*b := by
  by_cases ha : a ≤ b+w
  · by_cases hb : b ≤ a+w
    · have := kernel_loss a b w ha hb; omega
    rw [kernel_wide_right _ _ _ (by omega)]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [kernel_wide_left _ _ _ (by omega),Nat.mul_comm a]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem wide_loss (a b w : Nat) (ha : 0 < a) (h : a+w ≤ b) :
    a+b ≤ a*b - a*w + w+1 := by
  by_cases eq : a = 1
  · subst a; simp; omega
  have u := Nat.mul_le_mul_left (a-1) (show 1 ≤ b-w by omega)
  rw [Nat.mul_one,Nat.sub_mul,Nat.one_mul,Nat.mul_sub] at u
  omega

theorem loss_cap {a b : Nat} (w : Nat) (ha : 0 < a) (hb : 0 < b) :
    a+b ≤ loss a b w + w+1 := by
  unfold loss
  by_cases x : a ≤ b+w
  · by_cases y : b ≤ a+w
    · have h := kernel_loss a b w x y
      have aux (n : Nat) : n ≤ n*n/4 + 1 := by
        rcases Nat.le_total 2 n with h|h
        · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
          have : (2+t)*(2+t) = 4+4*t+t*t := by grind
          omega
        · rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl <;> decide
      have := aux (a+b-w)
      omega
    rw [kernel_wide_right _ _ _ (by omega)]
    exact wide_loss _ _ _ ha (by omega)
  rw [kernel_wide_left _ _ _ (by omega),Nat.mul_comm a,Nat.add_comm a]
  exact wide_loss _ _ _ hb (by omega)

private theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  rcases Int.le_total 0 x with h|h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    grind

/-- Integer variance bounds used at gaps at most five. -/
structure Spread (r s t m D : Nat) : Prop where
  lo : m ≤ 3*r + 10
  hi : 3*r ≤ m + D/3 + 3
  left : r ≤ s + D/3 + 1
  right : r ≤ t + D/3 + 1

theorem variance {r s t m D : Nat} (sum : r+s+t=m) (e : m*m = 3*Z r s t + D)
    (small : D ≤ 25) : Spread r s t m D := by
  have z : (m:Int)*(m:Int) = 3*((r:Int)*s + (s:Int)*t + (t:Int)*r) + D := by
    exact_mod_cast e
  have eq : (m:Int) = r+s+t := by omega
  have h : (3*(r:Int)-m)*(3*(r:Int)-m)+3*(((s:Int)-t)*(s-t)) = 4*(D:Int) := by grind
  have bound : (3*(r:Int)-m)*(3*(r:Int)-m) ≤ 4*(D:Int) := by
    have := square_nonneg ((s:Int)-t)
    omega
  have lo : m ≤ 3*r+10 := by
    by_cases g : m ≤ 3*r+10
    · exact g
    have := Int.mul_le_mul_of_nonneg_left (show (11:Int) ≤ (m:Int)-3*r by omega)
      (show 0 ≤ (m:Int)-3*r by omega)
    have a : ((m:Int)-3*r)*((m:Int)-3*r) = (3*(r:Int)-m)*(3*(r:Int)-m) := by grind
    omega
  have hi : 3*r ≤ m + D/3 + 3 := by
    have a : 0 ≤ (3*(r:Int)-m)*(3*(r:Int)-m) - 12*(3*(r:Int)-m) + 36 := by
      have := square_nonneg (3*(r:Int)-m-6)
      grind
    omega
  have aux (x y u : Int) (d : x+y+u=m) (k : x*y+y*u+u*x=(r:Int)*s+(s:Int)*t+(t:Int)*r) :
      x ≤ y+(D:Int)/3+1 := by
    have f : 3*(x-y)*(x-y)+(3*u-m)*(3*u-m) = 4*(D:Int) := by grind
    have := square_nonneg (3*u-m)
    have a : 0 ≤ 3*(x-y)*(x-y)-12*(x-y)+12 := by
      have := square_nonneg (x-y-2)
      grind
    omega
  have := aux r s t (by omega) rfl
  have := aux r t s (by omega) (by grind)
  exact ⟨lo,hi,by omega,by omega⟩

def losses (x y z r s t w : Nat) := loss x r w + loss y s w + loss z t w

private theorem bad_column {m D w δ : Nat} (de : δ ≤ 1) (i j k p q u : Nat) (h : Spread p q u m D) (e : p+q+u=m)
      (hj : 0 < j → j+q ≤ loss j q w + w+1)
      (hk : 0 < k → k+u ≤ loss k u w + w+1)
      (hi : i=0) (wide : w+1+δ ≤ p) :
      i+j+k+2*δ ≤ loss j q w + loss k u w + D/3 + 3 := by
    have := h.hi
    have := h.left
    have := h.right
    omega

private theorem column {x y z r s t w m D δ : Nat}
    (rs : Spread r s t m D) (ss : Spread s t r m D) (ts : Spread t r s m D)
    (sm : r+s+t=m) (big : 11 ≤ m) (de : δ ≤ 1) :
    let l := losses x y z r s t w
    x+y+z + 2*δ ≤ l + D/3 + 3 ∨
    (x+y+z + m ≤ l + 3*w + 3 ∧
      (δ = 0 → x+y+z + m = l + 3*w + 3 → 0 < x ∧ 0 < y ∧ 0 < z)) := by
  have rx := rs.lo
  have sy := ss.lo
  have tz := ts.lo
  have a := loss_cap w (a := x) (hb := show 0 < r by omega)
  have b := loss_cap w (a := y) (hb := show 0 < s by omega)
  have c := loss_cap w (a := z) (hb := show 0 < t by omega)
  dsimp only [losses]
  by_cases h : x=0 ∧ w+1+δ ≤ r
  · have := bad_column de _ _ _ _ _ _ rs sm b c h.1 h.2
    left; omega
  by_cases g : y=0 ∧ w+1+δ ≤ s
  · have := bad_column de _ _ _ _ _ _ ss (by omega) c a g.1 g.2
    left; omega
  by_cases f : z=0 ∧ w+1+δ ≤ t
  · have := bad_column de _ _ _ _ _ _ ts (by omega) a b f.1 f.2
    left; omega
  right
  have ar : x+r ≤ loss x r w + w+1 := by clear b c g f; omega
  have bs : y+s ≤ loss y s w + w+1 := by clear a c h f; omega
  have ct : z+t ≤ loss z t w + w+1 := by clear a b h g; omega
  clear a b c
  constructor
  · omega
  intro d0 tight
  refine ⟨?_,?_,?_⟩
  · clear g f; omega
  · clear h f; omega
  · clear h g; omega

theorem column_width {x y z r s t w m D l : Nat}
    (rs : Spread r s t m D) (ss : Spread s t r m D) (ts : Spread t r s m D)
    (big : 11 ≤ m) (pos : 0 < x+y+z) (missing : losses x y z r s t w ≤ l) :
    m ≤ 3*(w+l)+10 := by
  have a := rs.lo
  have b := ss.lo
  have c := ts.lo
  unfold losses at missing
  rcases (show 0 < x ∨ 0 < y ∨ 0 < z by omega) with h|h|h
  · have := loss_cap w h (show 0 < r by omega); omega
  · have := loss_cap w h (show 0 < s by omega); omega
  · have := loss_cap w h (show 0 < t by omega); omega

private theorem near_arith {k l : Nat} (k2 : 2 ≤ k) (k5 : k ≤ 5)
    (lossLt : l < H k) :
    k*k ≤ 25 ∧ l ≤ 7 ∧ l+6 ≤ 3*k ∧ (l+6=3*k → k=2) ∧
      (k ≤ 4 → k*k ≤ 16) := by
  rcases (show k=2 ∨ k=3 ∨ k=4 ∨ k=5 by omega) with rfl|rfl|rfl|rfl <;>
    unfold H at lossLt <;> omega

/-- Small-gap argument for a cyclically ordered array. The row sizes
r,s,t are in the order of y. The columns x,y,z and X,Y,Z' are in
the corresponding order of the first endpoint. -/
theorem short_gap {r s t x y z X Y Z' m c d u v k l D : Nat}
    (sm : r+s+t=m) (cm : c+d=m) (cx : x+y+z=c) (dx : X+Y+Z'=d)
    (ord : d ≤ c) (dp : 0 < d) (reg : Large c d)
    (eq : m*m=3*Z r s t+D) (width : k+u+v=m)
    (k2 : 2 ≤ k) (k5 : k ≤ 5) (lossLt : l < H k)
    (near : D+3*l ≤ k*k)
    (miss : losses x y z r s t u + losses X Y Z' r s t v ≤ l)
    (empty : k=2 → ¬ (0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < X ∧ 0 < Y ∧ 0 < Z')) :
    3*d ≤ 2*k+v ∧ 0 < u := by
  obtain ⟨kk,ll,linear,eq2,k4⟩ := near_arith k2 k5 lossLt
  have mm : m*m = c*c + 2*(c*d) + d*d := by rw [← cm]; grind
  have big : 11 ≤ m := by
    by_cases h : m < 11
    · have := Nat.mul_le_mul (show m ≤ 10 by omega) (show m ≤ 10 by omega)
      unfold Large at reg
      omega
    omega
  have rs := variance sm eq (by omega)
  have ss := variance (show s+t+r=m by omega) (D := D) (by rw [eq]; unfold Z; omega) (by omega)
  have ts := variance (show t+r+s=m by omega) (D := D) (by rw [eq]; unfold Z; omega) (by omega)
  let δ := if k=2 then 0 else 1
  have de : δ ≤ 1 := by unfold δ; split <;> decide
  have a := column (x := x) (y := y) (z := z) (w := u) rs ss ts sm big de
  have b := column (x := X) (y := Y) (z := Z') (w := v) rs ss ts sm big de
  have bound : d+2*δ ≤ l+D/3+3 := by
    clear k4 reg
    rcases a with a|⟨a,ap⟩
    · omega
    rcases b with b|⟨b,bp⟩
    · omega
    have e : k=2 := eq2 (by omega)
    have d0 : δ=0 := if_pos e
    obtain ⟨i,j,g⟩ := ap d0 (by omega)
    obtain ⟨h,q,f⟩ := bp d0 (by omega)
    exact False.elim (empty e ⟨i,j,g,h,q,f⟩)
  clear a b eq2 empty
  have d9 : d ≤ 9 ∧ (k ≤ 4 → d ≤ 6) := by
    unfold δ at bound
    split at bound
    · subst k; omega
    · omega
  clear k4
  have m89 : 89 ≤ m := by
    unfold Large at reg
    by_cases h : d ≤ 8
    · by_cases g : m < 89
      · have := Nat.mul_le_mul (show c ≤ 88 by omega) h
        omega
      omega
    have e : d=9 := by omega
    rw [e] at reg cm
    omega
  have := column_width (w := u) rs ss ts big (show 0 < x+y+z by omega) (l := l) (by omega)
  have := column_width (w := v) rs ss ts big (show 0 < X+Y+Z' by omega) (l := l) (by omega)
  omega

theorem joint_loss (a b w : Cell) :
    joint a b w + loss a.c b.mass w.c + loss a.d b.mass w.d ≤ a.mass*b.mass := by
  have := kernel_product a.c b.mass w.c
  have := kernel_product a.d b.mass w.d
  unfold joint loss
  rw [smaller_eq,show a.mass*b.mass = a.c*b.mass + a.d*b.mass by exact Nat.add_mul _ _ _]
  omega

theorem Profile.total_bound (h : Profile) : h.total ≤ H h.sum.mass := by
  have s : h.sum.mass = h.a.mass+h.b.mass+h.c.mass := by
    simp [Profile.sum,Cell.mass,Cell.c]; omega
  rw [s]
  exact z_le _ _ _

theorem Profile.direct_total (h : Profile) (e : Int) (w : Cell) : h.direct e w ≤ h.total := by
  unfold Profile.direct
  dsimp only
  split <;> omega

theorem gap_size {h : Profile} {e : Int} {w : Cell}
    (crit : Critical h.sum.mass h.total w.mass (h.direct e w)) :
    2 ≤ h.sum.mass - w.mass := by
  have := h.direct_total e w
  have a := crit.2.1
  by_cases k : h.sum.mass-w.mass ≤ 1
  · rw [hsmall k] at a; omega
  omega

theorem Profile.short {h : Profile} {e : Int} {w : Cell} (he : e=1 ∨ e=2)
    (ord : h.sum.d ≤ h.sum.c) (dp : 0 < h.sum.d)
    (reg : Large h.sum.c h.sum.d)
    (crit : Critical h.sum.mass h.total w.mass (h.direct e w))
    (short : h.sum.mass-w.mass ≤ 5) :
    3*h.sum.d ≤ 2*(h.sum.mass-w.mass)+w.d ∧ 0 < w.c := by
  let m := h.sum.mass
  let k := m-w.mass
  let l := h.total-h.direct e w
  let D := m*m - 3*h.total
  have kt : 2 ≤ k := gap_size crit
  have tl : h.total ≤ m*m/3 := h.total_bound
  have dl := h.direct_total e w
  have eq : m*m = 3*h.total+D := by unfold D; omega
  have near : D+3*l ≤ k*k := by
    have a : m*m ≤ 3*h.direct e w + k*k := crit.2.2
    unfold l; omega
  have lt : l < H k := by
    have a : h.total < h.direct e w + H k := crit.2.1
    unfold l; omega
  have width : k+w.c+w.d = m := by
    have : w.mass=w.c+w.d := rfl
    unfold k at *; omega
  have em : k = 2 → ¬ h.full := by
    intro e2 f
    have cw : w.mass+2=h.sum.mass := by unfold k m at e2; omega
    have a := crit.2.1
    have b := crit.2.2
    change h.sum.mass - w.mass = 2 at e2
    rw [e2,show H 2 = 1 by rfl] at a
    unfold Profile.direct at a
    dsimp only at a
    rw [if_pos ⟨f,cw⟩] at a
    have := h.total_bound
    have : 0 < h.total := by
      unfold Profile.total Z
      have x : 0 < h.a.mass := Nat.add_pos_left f.1 _
      have y : 0 < h.b.mass := Nat.add_pos_left f.2.2.1 _
      have := Nat.mul_pos x y
      omega
    omega
  have r : h.a.mass+h.b.mass+h.c.mass=m := by
    simp [m,Profile.sum,Cell.mass,Cell.c]; omega
  have aux (i j q : Cell) (a : i.c+j.c+q.c=h.sum.c) (b : i.d+j.d+q.d=h.sum.d)
      (g : i.mass*h.a.mass + j.mass*h.b.mass + q.mass*h.c.mass = h.total)
      (o : h.direct e w ≤ joint i h.a w + joint j h.b w + joint q h.c w)
      (empty : k=2 → ¬ (0<i.c ∧ 0<j.c ∧ 0<q.c ∧ 0<i.d ∧ 0<j.d ∧ 0<q.d)) :
      3*h.sum.d ≤ 2*k+w.d ∧ 0 < w.c := by
    apply short_gap r (show h.sum.c+h.sum.d=m from rfl) a b ord dp reg eq width kt short lt near _ empty
    have := joint_loss i h.a w
    have := joint_loss j h.b w
    have := joint_loss q h.c w
    unfold losses l
    omega
  rcases he with rfl|rfl
  · apply aux h.b h.c h.a
    · simp [Profile.sum,Cell.c]; omega
    · simp [Profile.sum]; omega
    · unfold Profile.total Z; grind
    · exact Nat.min_le_right _ _
    · unfold Profile.full at em; grind
  · apply aux h.c h.a h.b
    · simp [Profile.sum,Cell.c]; omega
    · simp [Profile.sum]; omega
    · unfold Profile.total Z; grind
    · exact Nat.min_le_right _ _
    · unfold Profile.full at em; grind

end Green24
