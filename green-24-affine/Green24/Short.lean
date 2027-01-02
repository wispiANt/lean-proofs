module

public import Green24.Window
public import Green24.Analytic

@[expose] public section

namespace Green24.Short

/-- A coarse lower bound for the loss in a column. -/
def deficit (n r s t w : Nat) :=
  n - ((w+1-r)+(w+1-s)+(w+1-t))

theorem cap (x r w : Nat) (hr : 0 < r) : x ≤ loss x r w + (w+1-r) := by
  by_cases p : 0 < x
  · have := loss_cap w p hr; omega
  omega

theorem deficit_le {r s t : Nat} (a : 0 < r) (b : 0 < s) (c : 0 < t)
    (x y z w : Nat) :
    deficit (x+y+z) r s t w ≤ losses x y z r s t w := by
  have := cap x r w a
  have := cap y s w b
  have := cap z t w c
  unfold deficit losses
  omega

theorem column_bound {x y z r s t w m D l : Nat}
    (rs : Spread r s t m D) (ss : Spread s t r m D) (ts : Spread t r s m D)
    (sm : r+s+t=m) (big : 15 ≤ m)
    (le : losses x y z r s t w ≤ l) (near : D+3*l ≤ 25)
    (wide : D/3+l+1 < x+y+z) :
    x+y+z + m ≤ losses x y z r s t w + 3*w+3 ∧
    (D+3*l ≤ 4 → D/3+l+3 < x+y+z → x+y+z + m = losses x y z r s t w + 3*w+3 → 0 < x ∧ 0 < y ∧ 0 < z) := by
  have rp := rs.lo
  have sp := ss.lo
  have tp := ts.lo
  have a := cap x r w (by omega)
  have b := cap y s w (by omega)
  have c := cap z t w (by omega)
  have small (p q u : Nat) (ps : Spread p q u m D) (eq : p+q+u=m)
      (h : w+2 ≤ p) : (w+1-q)+(w+1-u)+l ≤ D/3+l+1 := by
    have := ps.hi
    have := ps.left
    have := ps.right
    omega
  unfold losses at *
  have h₁ : r ≤ w+1 := by
    by_cases h : w+2 ≤ r
    · have := small r s t rs sm h; omega
    omega
  have h₂ : s ≤ w+1 := by
    by_cases h : w+2 ≤ s
    · have := small s t r ss (by omega) h; omega
    omega
  have h₃ : t ≤ w+1 := by
    by_cases h : w+2 ≤ t
    · have := small t r s ts (by omega) h; omega
    omega
  refine ⟨by omega,?_⟩
  intro tiny many eq
  have := rs.hi
  have := ss.hi
  have := ts.hi
  have := rs.left
  have := rs.right
  have := ss.left
  have := ss.right
  have := ts.left
  have := ts.right
  omega

def last (r s t k u v bound d : Nat) :=
  every d fun b => every (d-b) fun f =>
    let g := d-b-f
    let x := s-b
    let y := t-f
    let z := r-g
    decide (b ≤ s → f ≤ t → g ≤ r →
      (k ≠ 2 ∨ x*y*z*b*f*g = 0) →
      bound < losses x y z r s t u + losses b f g r s t v)

def screen (k i j r d v : Nat) :=
  let s := r+i
  let t := r+j
  let m := r+s+t
  let c := m-d
  let u := m-k-v
  let D := i*i+j*j-i*j
  let bound := min (H k-1) ((k*k-D)/3)
  if 15 ≤ m ∧ d ≤ c ∧ k+v ≤ m ∧
      deficit c r s t u + max (deficit d r s t v) (d*(r-v)) ≤ bound
    then last r s t k u v bound d else true

def check (k i j : Nat) :=
  if i*i+j*j-i*j ≤ k*k then
    every 9 fun d =>
      if 2*k < 3*d ∧ 3*d ≤ k*k + (if k=2 then 9 else 3) then
        every (3*d-2*k-1) fun v => every (v+7) fun r => screen k i j r d v
      else true
  else true

theorem slope_loss (x r w : Nat) : x*(r-w) ≤ loss x r w := by
  have := Nat.le_trans (kernel_slope x r w) (Nat.mul_le_mul_right _ (Nat.min_le_left _ _))
  unfold loss
  rw [Nat.mul_sub]
  omega

theorem slope_sum (x y z r s t w : Nat) (rs : r ≤ s) (rt : r ≤ t) :
    (x+y+z)*(r-w) ≤ losses x y z r s t w := by
  unfold losses
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (slope_loss x r w)
    (Nat.le_trans (Nat.mul_le_mul_left _ (show r-w ≤ s-w by omega)) (slope_loss y s w)))
    (Nat.le_trans (Nat.mul_le_mul_left _ (show r-w ≤ t-w by omega)) (slope_loss z t w))

/-- In cyclic order the occupied first-endpoint rows have sizes s,t,r. -/
structure Input (r s t x y z b f g u v k m d D l : Nat) : Prop where
  total : r+s+t=m
  first : x+b=s
  second : y+f=t
  third : z+g=r
  minor : b+f+g=d
  split : 0 < d ∧ d+d ≤ m
  order : 15 ≤ m
  range : 2 ≤ k ∧ k ≤ 5
  width : k+u+v=m
  variance : m*m=3*Z r s t+D
  near : D+3*l ≤ k*k
  spent : l < H k
  cost : losses x y z r s t u + losses b f g r s t v ≤ l
  empty : k=2 → ¬(0<x ∧ 0<y ∧ 0<z ∧ 0<b ∧ 0<f ∧ 0<g)

variable {r s t x y z b f g u v k m d D l : Nat}

theorem Input.rotate (h : Input r s t x y z b f g u v k m d D l) :
    Input s t r y z x f g b u v k m d D l := by
  obtain ⟨a,p,q,w,h,i,j,o,e,hv,n,a',c,em⟩ := h
  refine ⟨by omega,q,w,p,by omega,i,j,o,e,?_,n,a',?_,by omega⟩
  · rw [hv]; unfold Z; omega
  · unfold losses at *; omega

theorem Input.limits (h : Input r s t x y z b f g u v k m d D l) :
    d ≤ 9 ∧ 3*d ≤ k*k + (if k=2 then 9 else 3) ∧ l ≤ 7 ∧ D ≤ 25 := by
  obtain ⟨sm,a,b',c,dx,ord,big,⟨kp,kq⟩,w,eq,near,small,miss,em⟩ := h
  have ar : k*k ≤ 25 ∧ l ≤ 7 ∧ l+6 ≤ 3*k ∧ (l+6=3*k → k=2) ∧ (k=2 → k*k=4) := by
    rcases (show k=2 ∨ k=3 ∨ k=4 ∨ k=5 by omega) with rfl|rfl|rfl|rfl <;>
      unfold H at small <;> omega
  have rs := Green24.variance sm eq (by omega)
  have ss := Green24.variance (show s+t+r=m by omega) (D := D) (by rw [eq]; unfold Z; omega) (by omega)
  have ts := Green24.variance (show t+r+s=m by omega) (D := D) (by rw [eq]; unfold Z; omega) (by omega)
  by_cases e : d ≤ D/3+l+(if k=2 then 3 else 1)
  · split at e <;> split <;> omega
  obtain ⟨p,q⟩ := column_bound (x:=x) (y:=y) (z:=z) (w:=u)
    rs ss ts sm big (show losses x y z r s t u ≤ l by omega) (by omega) (by split at e <;> omega)
  obtain ⟨i,j⟩ := column_bound (x:=b) (y:=f) (z:=g) (w:=v)
    rs ss ts sm big (show losses b f g r s t v ≤ l by omega) (by omega) (by split at e <;> omega)
  have k2 : k=2 := ar.2.2.2.1 (by omega)
  rw [if_pos k2] at e
  obtain ⟨px,py,pz⟩ := q (by omega) (by omega) (by omega)
  obtain ⟨pb,pf,pg⟩ := j (by omega) (by omega) (by omega)
  exact False.elim (em k2 ⟨px,py,pz,pb,pf,pg⟩)

def Checks : Prop := ∀ k i j, 2 ≤ k → k ≤ 5 → i ≤ 5 → j ≤ 5 → check k i j = true

private theorem spread5 (i j : Nat) (h : i*i+j*j-i*j ≤ 25) : i ≤ 5 := by
  have a : 3*i*i ≤ 4*(i*i+j*j-i*j) := by
    have : 3*(i*i)+4*(i*j) ≤ 4*(i*i+j*j) := by
      rcases Nat.le_total i (2*j) with a|a
      · obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le a
        have : 3*(i*i)+4*(i*j)+p*p=4*(i*i+j*j) := by grind
        omega
      · obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le a
        grind
    rw [Nat.mul_assoc]
    omega
  by_cases hi : 6 ≤ i
  · have := Nat.mul_le_mul hi hi
    rw [Nat.mul_assoc] at a
    omega
  omega

private theorem index {r s t m D : Nat} (sm : r+s+t=m) (rs : r ≤ s) (rt : r ≤ t)
    (e : m*m=3*Z r s t+D) :
    (s-r)*(s-r)+(t-r)*(t-r)-(s-r)*(t-r)=D := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le rs
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le rt
  subst m
  simp only [Nat.add_sub_cancel_left]
  unfold Z at e
  have : i*i+j*j=i*j+D := by grind
  omega

set_option maxHeartbeats 1000000 in
theorem Input.first_min (checks : Checks) (h : Input r s t x y z b f g u v k m d D l)
    (rs : r ≤ s) (rt : r ≤ t) : 3*d ≤ 2*k+v ∧ 0 < u := by
  obtain ⟨d9,dn,l7,d25⟩ := h.limits
  obtain ⟨sm,a,b',c,dx,ord,big,⟨kp,kq⟩,w,eq,near,small,miss,em⟩ := h
  have id := index sm rs rt eq
  have ir := spread5 (s-r) (t-r) (by omega)
  have jr := spread5 (t-r) (s-r) (by rw [Nat.add_comm,Nat.mul_comm (t-r) (s-r)]; omega)
  have rp : 0 < r := by omega
  have p := slope_sum b f g r s t v rs rt
  have rv := Nat.mul_le_mul_right (r-v) (show 1 ≤ b+f+g by omega)
  rw [Nat.one_mul] at rv
  have up : 0 < u := by
    have q := slope_sum x y z r s t u rs rt
    by_cases hu : 0 < u
    · exact hu
    have := Nat.mul_le_mul_left (x+y+z) (show 1 ≤ r-u by omega)
    rw [Nat.mul_one] at this
    omega
  refine ⟨?_,up⟩
  by_cases h : 3*d ≤ 2*k+v
  · exact h
  have ok := checks k (s-r) (t-r) kp kq ir jr
  unfold check at ok
  rw [id,if_pos (show D ≤ k*k by omega)] at ok
  have atD := every_ok ok d9
  rw [if_pos (show 2*k < 3*d ∧ 3*d ≤ k*k + (if k=2 then 9 else 3) from ⟨by omega,dn⟩)] at atD
  have atR := every_ok (every_ok atD (show v ≤ 3*d-2*k-1 by omega)) (show r ≤ v+7 by omega)
  simp only [screen,id,Nat.add_sub_of_le rs,Nat.add_sub_of_le rt,sm,
    show m-k-v=u by omega] at atR
  have p1 := deficit_le rp (show 0<s by omega) (show 0<t by omega) x y z u
  have p2 := deficit_le rp (show 0<s by omega) (show 0<t by omega) b f g v
  rw [show x+y+z=m-d by omega] at p1
  rw [dx] at p2 p
  rw [if_pos (by omega)] at atR
  have done := every_ok (every_ok atR (show b ≤ d by omega)) (show f ≤ d-b by omega)
  dsimp only at done
  rw [show d-b-f=g by omega,show s-b=x by omega,show t-f=y by omega,show r-g=z by omega] at done
  have zero : k ≠ 2 ∨ x*y*z*b*f*g = 0 := by
    simp only [Nat.mul_eq_zero]
    omega
  have := of_decide_eq_true done (by omega) (by omega) (by omega) zero
  omega

theorem Input.result (checks : Checks) (h : Input r s t x y z b f g u v k m d D l) :
    3*d ≤ 2*k+v ∧ 0 < u := by
  rcases (show (r ≤ s ∧ r ≤ t) ∨ (s ≤ t ∧ s ≤ r) ∨ (t ≤ r ∧ t ≤ s) by omega) with a|a|a
  · exact h.first_min checks a.1 a.2
  · exact h.rotate.first_min checks a.1 a.2
  · exact h.rotate.rotate.first_min checks a.1 a.2

end Green24.Short
