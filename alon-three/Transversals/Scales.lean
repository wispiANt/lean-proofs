module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Transversals.Quotas
public import Transversals.Decoding
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Find

@[expose] public section

-- StepPower
section
/-
Two elementary ways of spending a small proportional change of
scale. The estimates are written for natural numbers only.
-/

namespace Nested.Numbers

variable {a b d n m : ℕ}

theorem close_pow (n : ℕ) (less : b ≤ a) :
    a^(n+1) ≤ b^(n+1) + (n+1)*(a-b)*a^n := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    have h := Nat.mul_le_mul_right a ih
    rw [add_mul] at h
    have eq : a = b+(a-b) := by omega
    calc
      _ = a^(n+1)*a := pow_succ _ _
      _ ≤ _ := h
      _ = b^(n+2) + (a-b)*b^(n+1) + (n+1)*(a-b)*a^(n+1) := by
        rw [show b^(n+2) = b^(n+1)*b from pow_succ _ _]
        rw [show b^(n+1)*a = b^(n+1)*(b+(a-b)) by rw [←eq]]
        ring
      _ ≤ b^(n+2) + (a-b)*a^(n+1) + (n+1)*(a-b)*a^(n+1) := by gcongr
      _ = _ := by ring

theorem keep_half (len : 2*(n+1)*d ≤ a) :
    a^(n+1) ≤ 2*(a-d)^(n+1) := by
  have h := close_pow n (Nat.sub_le a d)
  have l := Nat.mul_le_mul_left (2*(n+1)) (show a-(a-d) ≤ d by omega)
  have h' := Nat.mul_le_mul_right (a^n) (l.trans len)
  rw [Nat.mul_comm a (a^n),← pow_succ] at h'
  nlinarith only [h,h']

theorem grow_pow (n : ℕ) (less : a ≤ b) :
    a^(n+1) + (n+1)*(b-a)*a^n ≤ b^(n+1) := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    have h := Nat.mul_le_mul_right a ih
    have le : a^(n+1) ≤ b^(n+1) := by gcongr
    have p := Nat.mul_le_mul_right (b-a) le
    have e : b^(n+1)*b = b^(n+1)*a + b^(n+1)*(b-a) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le less]
    rw [pow_succ b (n+1),e]
    calc
      _ = (a^(n+1)+(n+1)*(b-a)*a^n)*a + a^(n+1)*(b-a) := by ring
      _ ≤ _ := Nat.add_le_add h p

theorem twice (np : 1 ≤ n) (gap : n*a+a ≤ n*b) :
    2*a^n ≤ b^n := by
  have less : a ≤ b := by nlinarith
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have size : a ≤ (k+1)*(b-a) := by
    rw [Nat.mul_sub]
    change (k+1)*a+a ≤ (k+1)*b at gap
    omega
  have add := Nat.mul_le_mul_right (a^k) size
  rw [Nat.mul_comm a (a^k),← pow_succ] at add
  exact (by rw [two_mul]; exact Nat.add_le_add_left add _ : 2*a^(k+1) ≤
    a^(k+1) + (k+1)*(b-a)*a^k).trans (grow_pow k less)

theorem power16 (n : ℕ) (pos : 256 ≤ n) : n^16 ≤ (2:ℕ)^n := by
  induction n,pos using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have q := keep_half (a := n+1) (n := 15) (d := 1) (by omega)
    rw [Nat.add_sub_cancel] at q
    exact q.trans ((Nat.mul_le_mul_left _ ih).trans_eq (by rw [pow_succ,Nat.mul_comm]))

end Nested.Numbers
end

-- SlotSimple
section
/-
Explicit dyadic bounds for the rising allocation.
No growth rates or hidden rounding assumptions enter this step.
-/

namespace Nested.Numbers

theorem mono {a b : ℕ} (h : a ≤ b) : 2^a ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) h
theorem strict {a b : ℕ} (h : a < b) : 2^a < (2:ℕ)^b := Nat.pow_lt_pow_right (by decide) h

theorem plus (a b : ℕ) {c : ℕ} (ha : a ≤ 2^c) (hb : b ≤ 2^c) :
    a + b ≤ 2^(c+1) := by
  rw [pow_succ]
  omega

theorem scale16 (v : ℕ) (large : 20 ≤ v) : 16*v ≤ 2^v := by
  induction v,large using Nat.le_induction with
  | base => decide
  | succ v h ih => rw [pow_succ]; omega

end Nested.Numbers
end

-- SlotDepth
section
/-
A local induction instead of choosing a terminal depth. At a large
target the next call is also strong, or one amplification pays for
a weak call. A weak call decreases its allowed loss at every step.
-/

namespace Nested.Numbers

structure Growth (B C D E : ℕ) : Prop where
  pos : 1 ≤ B
  high : 1000000*(B+1) ≤ C
  tall : 128*(B+1)*(E+1)+2 ≤ D
  short : D ≤ C
  slow : ∀ a b : ℕ, (20*B)*a+a ≤ (20*B)*b → 2*C^20*a^E ≤ b^E

variable {B C D E v w y z Z u τ : ℕ}

theorem growth (B : ℕ) (bp : 1 ≤ B) :
    ∃ C D E : ℕ, Growth B C D E ∧ C = D^2 := by
  let m := 1000000*(B+1)^2
  let D := 2^m
  let C := D^2
  let E := 20*B*(40*m+1)
  have size : 256 ≤ m := by unfold m; nlinarith
  have high : m^2 ≤ D := (Nat.pow_le_pow_right (n := m) (by omega)
    (show 2 ≤ 16 by decide)).trans (power16 _ size)
  have short : D ≤ C := by unfold C; nlinarith
  refine ⟨C,D,E,⟨bp,?_,?_,short,?_⟩,rfl⟩
  · refine le_trans ?_ (high.trans short)
    have : 1000000*(B+1) ≤ m := by unfold m; nlinarith
    nlinarith
  · refine le_trans ?_ high
    unfold E m
    nlinarith
  · intro a b h
    have d := twice (show 1 ≤ 20*B by omega) h
    have q := Nat.pow_le_pow_left d (40*m+1)
    rw [mul_pow,←pow_mul,←pow_mul] at q
    have eq : 2*C^20 = 2^(40*m+1) := by
      unfold C D
      rw [←pow_mul,←pow_mul,show m*(2*20) = 40*m by ring,pow_succ,Nat.mul_comm 2]
    rw [eq]
    exact q

def Valid (D E v y Z : ℕ) : Prop :=
  4000*v^2 ≤ Z ∧ (v^(D+16) ≤ y ∨ y^E * v^10 ≤ Z^(E+1))

theorem stops (vpos : 256 ≤ v) (_dp : 1 ≤ D)
    (valid : Valid D E v y Z) (stop : y ≤ v^10) : y ≤ Z := by
  rcases valid.2 with high|q
  · have less : v^10 < v^(D+16) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  · by_contra! h
    have q' : y^(E+1) ≤ Z^(E+1) := by
      rw [pow_succ]
      exact (Nat.mul_le_mul_left _ stop).trans q
    exact (Nat.pow_lt_pow_left h (Nat.succ_ne_zero E)).not_ge q'

theorem soft (gr : Growth B C D E) (drop : (20*B)*z+z ≤ (20*B)*y)
    (wide : 4000*(E+1)*v^2 ≤ v^10) (room : 4000*w^2+2000*v^2 ≤ v^10)
    (active : v^10 ≤ y) (next : w ≤ C^2*v) (debt : y^E * v^10 ≤ Z^(E+1)) :
    Valid D E w z (Z-2000*v^2) := by
  have large : v^10 ≤ Z := by
    by_contra! h
    have le : (v^10)^(E+1) ≤ Z^(E+1) := by
      rw [pow_succ]
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left active E)).trans debt
    exact (Nat.pow_lt_pow_left h (Nat.succ_ne_zero E)).not_ge le
  refine ⟨by omega,Or.inr ?_⟩
  have small := gr.slow z y drop
  have keep := keep_half (d := 2000*v^2) (n := E)
    (show 2*(E+1)*(2000*v^2) ≤ Z by nlinarith only [wide,large])
  have pay : 2*(z^E*w^10) ≤ 2*(Z-2000*v^2)^(E+1) := by
    calc
      _ ≤ 2*(z^E*(C^2*v)^10) := by gcongr
      _ = 2*C^20*z^E*v^10 := by rw [mul_pow,←pow_mul]; ring
      _ ≤ y^E * v^10 := Nat.mul_le_mul_right _ small
      _ ≤ _ := debt.trans keep
  omega

theorem pivot {μ : ℕ} (ample : 5*(E+1)+20 ≤ D+16)
    (wide : w^10 ≤ v^20) (cost : 4000*w^2 ≤ w^10)
    (vp : 1 ≤ v) (high : v^(D+16) ≤ y) (smaller : z ≤ y) (paid : y ≤ v^5*μ) :
    Valid D E w z μ := by
  let q := v^5
  have pay : q^E * w^10 ≤ μ := by
    apply le_of_mul_le_mul_left _ (show 0 < q by unfold q; positivity)
    calc
      _ = q^(E+1)*w^10 := by rw [pow_succ]; ring
      _ ≤ q^(E+1)*v^20 := Nat.mul_le_mul_left _ wide
      _ = v^(5*(E+1)+20) := by unfold q; rw [←pow_mul,←pow_add]
      _ ≤ _ := (Nat.pow_le_pow_right vp ample).trans (high.trans paid)
  refine ⟨cost.trans ((Nat.le_mul_of_pos_left _ (by unfold q; positivity)).trans pay),Or.inr ?_⟩
  calc
    _ ≤ (q*μ)^E * w^10 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (smaller.trans paid) E)
    _ = μ^E*(q^E*w^10) := by rw [mul_pow]; ring
    _ ≤ _ := (Nat.mul_le_mul_left _ pay).trans_eq (pow_succ _ _).symm

theorem floor_bound {n a : ℕ} (big : n ≤ a) (pos : 0 < n) :
    a ≤ 2*n*(a/n) := by
  have large := Nat.mul_le_mul_left n ((Nat.le_div_iff_mul_le pos).mpr
    (show 1*n ≤ a by simpa using big))
  rw [Nat.mul_one] at large
  have := Nat.div_add_mod a n
  have := Nat.mod_lt a pos
  rw [Nat.mul_assoc]
  omega

theorem credit_pivot (bp : 0 < B) (cover : 40*B ≤ v) (big : 10*B ≤ y)
    (step : v^4 ≤ y/(10*B)) :
    y ≤ v^5*(y/(10*B)/v^4) := by
  have h := floor_bound big (by omega)
  have f := floor_bound step (Nat.pow_pos (by omega))
  have d : 2*(10*B)*(2*v^4) ≤ v^5 := by
    calc
      _ = 40*B*v^4 := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ cover).trans_eq (pow_succ' v 4).symm
  refine h.trans ((Nat.mul_le_mul_left _ f).trans ?_)
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ d

theorem shrinking (bp : 1 ≤ B) (large : 4 ≤ y/(10*B))
    (top : z ≤ y-y/(10*B)+1) : 20*B*z+z ≤ 20*B*y := by
  have cap := Nat.div_mul_le_self y (10*B)
  have f := Nat.div_add_mod y (10*B)
  have r := Nat.mod_lt y (show 0 < 10*B by omega)
  have size : y/(10*B) ≤ y := Nat.div_le_self _ _
  have small : z ≤ y := by omega
  have sub : z+y/(10*B) ≤ y+1 := by omega
  have l := Nat.mul_le_mul_left (20*B) sub
  have a := Nat.mul_le_mul_left (10*B) large
  nlinarith only [small,l,f,r,a]

end Nested.Numbers
end

-- SlotScale
section
/-
Scale comparisons used uniformly at all calls. In particular
there is no terminal depth parameter to choose by approximation.
-/

namespace Nested.Numbers

variable {B C D E v w y z Z u τ : ℕ}

def binsLog (B v : ℕ) := 32*(B+1)*v

structure Large (B C D E v : ℕ) : Prop where
  pos : 10000000 ≤ v
  c : C^20 ≤ v
  exp : 4000*(E+1) ≤ v
  bc : 1000*B*C^2 ≤ v
  dc : D*C+2 ≤ v
  poly : (100000*(D+16))^2 ≤ v
  big : 1000000000*(B+1) ≤ v

def start (B C D E : ℕ) :=
  max 10000000 (max (C^20) (max (4000*(E+1)) (max (1000*B*C^2) (max (D*C+2) (max ((100000*(D+16))^2) (1000000000*(B+1)))))))

theorem large (h : start B C D E ≤ v) : Large B C D E v := by
  simp only [start,max_le_iff] at h
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  exact ⟨a,b,c,d,e,f,g⟩

theorem Large.up (q : Large B C D E v) (next : v ≤ w) :
    Large B C D E w := by
  cases q
  constructor <;> omega

structure Advance (B C v w : ℕ) : Prop where
  grow : C*v ≤ w
  slow : w ≤ C^2*v
  forward : v ≤ w
  big : 1000*binsLog B v ≤ w
  small : 1000*B*w ≤ v^2
  ub : w ≤ v^2
  polynomial : w^10 ≤ 2^v
  room : 4000*w^2+2000*v^2 ≤ v^10
  raise : 2*w^8 ≤ v^10
  cost : 4000*w^2 ≤ w^10

theorem advance (gr : Growth B C D E) (q : Large B C D E v)
    (low : C*v ≤ w) (top : w ≤ C^2*v) : Advance B C v w := by
  have high := gr.high
  have hi := q.pos
  have f : v ≤ w := (Nat.le_mul_of_pos_left v (by omega : 0 < C)).trans low
  have sm : 1000*B*w ≤ v^2 := by
    refine (Nat.mul_le_mul_left _ top).trans ?_
    rw [←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ q.bc).trans_eq (pow_two v).symm
  have ub : w ≤ v^2 := (Nat.le_mul_of_pos_left w (by have := gr.pos; omega)).trans sm
  refine ⟨low,top,f,?_,sm,ub,?_,?_,?_,?_⟩
  · unfold binsLog
    exact (by rw [←Nat.mul_assoc,←Nat.mul_assoc]; exact Nat.mul_le_mul_right v (by omega) :
      1000*(32*(B+1)*v) ≤ C*v).trans low
  · calc
      _ ≤ (C^2*v)^10 := Nat.pow_le_pow_left top _
      _ = C^20*v^10 := by rw [mul_pow,←pow_mul]
      _ ≤ v*v^10 := Nat.mul_le_mul_right _ q.c
      _ ≤ v^16 := by
        rw [Nat.mul_comm,← pow_succ]
        exact Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ 2^v := power16 _ (by omega)
  · have le := Nat.pow_le_pow_left ub 2
    rw [←pow_mul] at le
    have a : v^2 ≤ v^4 := Nat.pow_le_pow_right (by omega) (by decide)
    have b : v^5 ≤ v^10 := Nat.pow_le_pow_right (by omega) (by decide)
    have c := Nat.mul_le_mul_left (v^4) (show 6000 ≤ v by omega)
    rw [pow_succ v 4] at b
    change w^2 ≤ v^4 at le
    omega
  · have a : C^16 ≤ v := (Nat.pow_le_pow_right (n := C) (by omega)
      (show 16 ≤ 20 by decide)).trans q.c
    calc
      _ ≤ 2*(C^2*v)^8 := by gcongr
      _ = (2*C^16)*v^8 := by rw [mul_pow,←pow_mul,Nat.mul_assoc]
      _ ≤ v^2*v^8 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by rw [←pow_add]
  · have le : w^3 ≤ w^10 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [pow_succ w 2,Nat.mul_comm] at le
    exact (Nat.mul_le_mul_right _ (show 4000 ≤ w by omega)).trans le

end Nested.Numbers
end

-- SharpPotential
section
/-
An explicit integer-valued loss for the survival exponent. The middle
term is an integer ceiling of a root, defined directly by its power
inequality. No real logarithms or fractional powers enter the recurrence.
-/

namespace Nested.Numbers

variable {D E v y z : ℕ}

theorem root_exists (E v y : ℕ) :
    ∃ n : ℕ, y^E * v^10 ≤ n^(E+1) := by
  let n := y^E * v^10 + 1
  have pos : 1 ≤ n := Nat.succ_pos _
  refine ⟨n,(Nat.le_succ _).trans ?_⟩
  simpa only [pow_one] using Nat.pow_le_pow_right pos (show 1 ≤ E+1 by omega)

/-- Ceiling of the (E+1)-st root of y^E v^10. -/
noncomputable def debt (E v y : ℕ) : ℕ := Nat.find (root_exists E v y)

theorem debt_spec (E v y : ℕ) : y^E * v^10 ≤ (debt E v y)^(E+1) :=
  Nat.find_spec (root_exists E v y)

theorem debt_le (h : y^E * v^10 ≤ z^(E+1)) : debt E v y ≤ z :=
  Nat.find_min' (root_exists E v y) h

theorem le_debt (hy : z ≤ y) (hv : z ≤ v^10) : z ≤ debt E v y := by
  have hz : z^(E+1) ≤ (debt E v y)^(E+1) := by
    rw [pow_succ]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left hy _) hv).trans (debt_spec E v y)
  by_contra! h
  exact (Nat.pow_lt_pow_left h (Nat.succ_ne_zero E)).not_ge hz

/-- The first cap guarantees an exponent of at least 2^v even at a
terminal step. The second keeps the initial loss independent of k. -/
noncomputable def loss (D E v y : ℕ) : ℕ :=
  min (y-v) (min (debt E v y) (v^(D+16)))

theorem loss_bounds (hv : 100 ≤ v) (height : v^8 ≤ y) :
    4000*v^2 ≤ loss D E v y ∧ loss D E v y + v ≤ y ∧ loss D E v y ≤ v^(D+16) := by
  have v4 : 4000*v^2+v ≤ v^4 := by
    have big : 4001 ≤ v^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right (v^2) big]
  have wide : 4000*v^2+v ≤ v^8 :=
    v4.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have floor := wide.trans height
  unfold loss
  refine ⟨le_min (by omega) (le_min (le_debt (by omega) ?_) ?_),
    by omega,(min_le_right _ _).trans (min_le_right _ _)⟩
  · exact (show 4000*v^2 ≤ v^8 by omega).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  · exact (show 4000*v^2 ≤ v^8 by omega).trans
      (Nat.pow_le_pow_right (by omega) (by omega))

theorem loss_stop (hv : 100 ≤ v) (height : v^8 ≤ y) (stop : y ≤ v^10) :
    loss D E v y + v = y := by
  have high : v ≤ y := (show v ≤ v^8 by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < v by omega)
      (show 1 ≤ 8 by decide)).trans height
  have a : y ≤ debt E v y := le_debt le_rfl stop
  have b : y ≤ v^(D+16) := stop.trans (Nat.pow_le_pow_right (by omega) (by omega))
  unfold loss
  omega

end Nested.Numbers
end

-- SharpJump
section
/-
One deterministic transition for the displayed loss. If the branch
width is capped, its amplification pays even the child's entire power
cap. Otherwise the geometric-mean term falls and the linear clip falls.
-/

namespace Nested.Numbers

variable {B C D E v w y z τ : ℕ}

private theorem cap_paid (gr : Growth B C D E) (q : Large B C D E v) :
    (C*v)^(D+16) ≤ v^(2*(D+16))/v^4 := by
  have large := q.pos
  have high := gr.high
  have little : C^2 ≤ v :=
    (Nat.pow_le_pow_right (by omega) (by decide)).trans q.c
  have tiny : C ≤ v := (show C ≤ C^2 by nlinarith).trans little
  have power : C^(D+16)*v^4 ≤ v^(D+16) := by
    calc
      _ = C^(D+8)*(C^2)^4*v^4 := by rw [← pow_mul,← pow_add]
      _ ≤ v^(D+8)*v^4*v^4 := by gcongr
      _ = v^(D+16) := by rw [← pow_add,← pow_add]
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  rw [mul_pow,mul_right_comm]
  exact (Nat.mul_le_mul_right _ power).trans_eq (by rw [←pow_add,two_mul])

private theorem pivot_debt {μ : ℕ} (ample : 5*(E+1)+20 ≤ D+16)
    (wide : w^10 ≤ v^20)
    (vp : 1 ≤ v) (high : v^(D+16) ≤ y) (smaller : z ≤ y) (paid : y ≤ v^5*μ) :
    debt E w z ≤ μ := by
  let q := v^5
  have pay : q^E * w^10 ≤ μ := by
    apply le_of_mul_le_mul_left _ (show 0 < q by unfold q; positivity)
    calc
      _ = q^(E+1)*w^10 := by rw [pow_succ]; ring
      _ ≤ q^(E+1)*v^20 := Nat.mul_le_mul_left _ wide
      _ = v^(5*(E+1)+20) := by unfold q; rw [←pow_mul,←pow_add]
      _ ≤ _ := (Nat.pow_le_pow_right vp ample).trans (high.trans paid)
  apply debt_le
  calc
    _ ≤ (q*μ)^E * w^10 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (smaller.trans paid) E)
    _ = μ^E*(q^E*w^10) := by rw [mul_pow]; ring
    _ ≤ _ := (Nat.mul_le_mul_left _ pay).trans_eq (pow_succ _ _).symm

/-- Exact update. The child exponent may be either of the two integer
roundings produced by taking a quotient after the two quotas. -/
theorem loss_jump (gr : Growth B C D E) (q : Large B C D E v)
    (level : v^10 < y) (step : Advance B C v (C*v))
    (eq : τ = min (v^(2*(D+16))) (y/(10*B)))
    (many : 10000*v^2 ≤ τ) (span : v^4 ≤ τ)
    (top : z ≤ y-τ+1) :
    loss D E (C*v) z + 2000*v^2 ≤ loss D E v y + τ/v^4 := by
  let w := C*v
  have hv := q.pos
  have big := q.big
  have bp := gr.pos
  have ht := gr.tall
  have floor := (loss_bounds (D:=D) (E:=E) (by omega : 100 ≤ v)
    ((Nat.pow_le_pow_right (by omega) (show 8 ≤ 10 by decide)).trans level.le)).1
  have hit : loss D E w z ≤ τ/v^4 → loss D E w z + 2000*v^2 ≤ loss D E v y + τ/v^4 :=
    fun h => by omega
  rcases le_total (v^(2*(D+16))) (y/(10*B)) with high|low
  · have full : τ = v^(2*(D+16)) := eq.trans (min_eq_left high)
    apply hit
    unfold loss
    rw [full]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (cap_paid gr q))
  have part : τ = y/(10*B) := eq.trans (min_eq_right low)
  have size := Nat.div_le_self y (10*B)
  have sq : v ≤ v^2 := by nlinarith
  have forward : v ≤ w := step.forward
  have sm : z < y := by omega
  have w10 : w^10 ≤ v^20 := by
    have := Nat.pow_le_pow_left step.ub 10
    rw [← pow_mul] at this
    exact this
  rcases le_or_gt (v^(D+16)) y with high|low
  · apply hit
    have cover : y ≤ v^5*(τ/v^4) := by
      rw [part]
      exact credit_pivot bp (by omega) (by omega) (by omega)
    have val := pivot_debt (D:=D) (E:=E) (by nlinarith) w10
      (by omega) high sm.le cover
    unfold loss
    exact (min_le_right _ _).trans ((min_le_left _ _).trans val)
  have falling : debt E w z ≤ debt E v y - 2000*v^2 := by
    have drop := shrinking bp (by omega : 4 ≤ y/(10*B)) (by omega : z ≤ y-y/(10*B)+1)
    have wide : 4000*(E+1)*v^2 ≤ v^10 := by
      refine (Nat.mul_le_mul_right _ q.exp).trans ?_
      rw [mul_comm,← pow_succ]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    have late : z < w^(D+16) :=
      (sm.trans low).trans_le (Nat.pow_le_pow_left step.forward _)
    have h := soft gr drop wide step.room level.le step.slow (debt_spec E v y)
    exact debt_le (h.2.resolve_left late.not_ge)
  have credit : 4000*v^2 ≤ debt E v y :=
    floor.trans ((min_le_right _ _).trans (min_le_left _ _))
  change loss D E w z + 2000*v^2 ≤ _
  have down : z + 2000*v^2 ≤ y := by omega
  have clipped : (z-w) + 2000*v^2 ≤ y-v := by omega
  unfold loss
  rw [min_eq_left (show debt E v y ≤ v^(D+16) from debt_le (by
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left low.le _) (level.le.trans low.le)))]
  exact (le_min ((Nat.add_le_add_right (min_le_left _ _) _).trans clipped)
    ((Nat.add_le_add_right ((min_le_right _ _).trans (min_le_left _ _)) _).trans
      (by omega))).trans (Nat.le_add_right _ _)

end Nested.Numbers
end

-- SharpRule
section
/-
The schedule width is fixed by the scale and the target. Its amplified
loss is prescribed by a single formula at both levels.
-/

namespace Nested.Numbers

variable {B C D E v w y τ : ℕ}

structure SharpChoice (B C D E v y w τ : ℕ) : Prop where
  step : Advance B C v w
  few : 10*B*τ ≤ y
  many : 10000*v^2 ≤ τ
  minsize : v^4 ≤ τ
  limit : τ ≤ 2^(v/10000)
  next : ∀ z, y-τ ≤ z → z ≤ y-τ+1 →
    loss D E w z + 2000*v^2 ≤ loss D E v y + τ/v^4

/-- The scale of the next block and the cap are fixed before k. -/
def quota (B D v y : ℕ) := min (v^(2*(D+16))) (y/(10*B))

theorem sharp_rule (gr : Growth B C D E) (q : Large B C D E v)
    (level : v^10 < y) :
    SharpChoice B C D E v y (C*v) (quota B D v y) := by
  let w := C*v
  let cap := v^(2*(D+16))
  let τ := quota B D v y
  have high := gr.high
  have hi := q.pos
  have big := q.big
  have bp := gr.pos
  have step : Advance B C v w := advance gr q le_rfl
    (Nat.mul_le_mul_right v (show C ≤ C^2 by nlinarith))
  have small : τ ≤ cap := min_le_left _ _
  have bound : 10*B*τ ≤ y :=
      (Nat.mul_le_mul_left _ (min_le_right cap (y/(10*B)))).trans (Nat.mul_div_le _ _)
  have mult : v^24 ≤ cap := Nat.pow_le_pow_right (by omega) (by omega)
  have good : v^4 ≤ y/(10*B) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    calc
      _ ≤ v^4*v := Nat.mul_le_mul_left _ (by omega)
      _ ≤ v^10 := by rw [←pow_succ]; exact Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ y := level.le
  have lower : v^4 ≤ τ := le_min ((Nat.pow_le_pow_right (by omega)
    (show 4 ≤ 24 by decide)).trans mult) good
  have many : 10000*v^2 ≤ τ := by
    have le : 10000*v^2 ≤ v^3 := by
      rw [pow_succ v 2, Nat.mul_comm 10000]
      gcongr; omega
    exact le.trans ((Nat.pow_le_pow_right (by omega) (show 3 ≤ 4 by decide)).trans lower)
  have safe : τ ≤ 2^(v/10000) := by
    let d := D+16
    let a := v/(20000*d)
    have h : (100000*d)^2 ≤ v := q.poly
    have pos : 0 < d := by unfold d; omega
    have large : 40000*d ≤ a := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      nlinarith only [h,Nat.zero_le (d*d)]
    have b : v ≤ a^2 := by
      have pay : v ≤ 2*(20000*d)*a := floor_bound (by nlinarith) (by positivity)
      rw [sq]
      rw [← Nat.mul_assoc 2 20000 d] at pay
      exact pay.trans (Nat.mul_le_mul_right _ large)
    calc
      _ ≤ cap := small
      _ ≤ (a^2)^(2*d) := Nat.pow_le_pow_left b _
      _ ≤ (a^16)^(2*d) := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega)
        (show 2 ≤ 16 by decide)) _
      _ ≤ (2^a)^(2*d) := Nat.pow_le_pow_left (power16 _ (by omega)) _
      _ ≤ _ := by
        rw [←pow_mul]
        apply mono
        apply (Nat.le_div_iff_mul_le (by decide)).mpr
        rw [Nat.mul_assoc,show 2*d*10000 = 20000*d by ring]
        exact Nat.div_mul_le_self _ _
  exact ⟨step,bound,many,lower,safe,fun _ _ top =>
    loss_jump gr q level step rfl many lower top⟩

end Nested.Numbers
end

-- SharpChild
section
/-
For each k the next call asks for just the quotient and its
successor. The new leading binary exponent has an ambiguity of one.
-/

namespace Nested.Numbers

variable {B C D E v w y z Z u τ k h : ℕ}

theorem target_log (kp : 0 < k) : 2^(Nat.log 2 k) ≤ k ∧ k < 2^(Nat.log 2 k + 1) :=
  ⟨Nat.pow_log_le_self _ kp.ne',Nat.lt_pow_succ_log_self (by decide) _⟩

theorem child_log (low : 2^y ≤ k) (high : k < 2^(y+1))
    (cap : τ ≤ y) (tp : 1 ≤ τ) (small : 2*h ≤ 2^(τ-1)) :
    let l := k/(2^τ-2*h)
    0 < l ∧ y-τ ≤ Nat.log 2 l ∧ Nat.log 2 l ≤ y-τ+1 := by
  let d := 2^τ-2*h
  let l := k/d
  have two : 2^τ = 2^(τ-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel tp]
  have dp : 0 < d := by
    unfold d
    have : 0 < (2:ℕ)^(τ-1) := by positivity
    omega
  have bot : 2^(y-τ) ≤ l := by
    refine (Nat.le_div_iff_mul_le dp).mpr ?_
    have a := Nat.mul_le_mul_left ((2:ℕ)^(y-τ)) (Nat.sub_le (2^τ) (2*h))
    rw [←pow_add,Nat.sub_add_cancel cap] at a
    exact a.trans low
  have p := lt_of_lt_of_le (Nat.pow_pos (by decide)) bot
  refine ⟨p,(Nat.le_log_iff_pow_le (by decide) p.ne').mpr bot,?_⟩
  change Nat.log 2 l ≤ y-τ+1
  by_contra! h
  have b := (mono (a := y-τ+2) h).trans (target_log p).1
  have c := (Nat.mul_le_mul b (show 2^(τ-1) ≤ d by unfold d; omega)).trans
    (Nat.div_mul_le_self k d)
  rw [←pow_add,show y-τ+2+(τ-1) = y+1 by omega] at c
  omega

def radius (B v : ℕ) := 4000*(B+1)*v
def omissions (B v τ : ℕ) := 2^(τ-radius B v/2)
def kid (B v τ k : ℕ) := k/(2^τ-2*omissions B v τ)

theorem SharpChoice.span (gr : Growth B C D E) (q : Large B C D E v)
    (pick : SharpChoice B C D E v y w τ) (level : v^10 < y)
    (low : 2^y ≤ k) (high : k < 2^(y+1)) :
    let l := kid B v τ k
    let j := Nat.log 2 l
    0 < l ∧ y-τ ≤ j ∧ j ≤ y-τ+1 ∧ j < y ∧ w^8 ≤ j ∧
      loss D E w j + 2000*v^2 ≤ loss D E v y + τ/v^4 := by
  have bp := gr.pos
  have few := pick.few
  have many := pick.many
  have hi := q.pos
  have pos : 1 ≤ v^2 := by nlinarith
  have tp : 2 ≤ τ := by omega
  have cap : 10*τ ≤ y := (Nat.mul_le_mul_right _ (show 10 ≤ 10*B by omega)).trans few
  have small : 2*omissions B v τ ≤ 2^(τ-1) := by
    have : 4 ≤ radius B v := by unfold radius; nlinarith
    unfold omissions
    rw [Nat.mul_comm,←pow_succ]
    exact mono (by omega)
  obtain ⟨pp,bot,top⟩ := child_log low high (by omega) (by omega) small
  have rise := pick.step.raise
  unfold kid
  exact ⟨pp,bot,top,by omega,by omega,pick.next _ bot top⟩

end Nested.Numbers
end

-- SlotTickets
section
open Finset ShortClauses
open scoped Classical
noncomputable section
namespace Slots
open Nested

/-- Each physical list has one or two names, with the same piece indices. -/
structure Directory (S C T N : Type) [Fintype C] where
  holder : S → C → T → Prop
  tags : T → Finset N
  request : S → Finset C → Finset N
  sparse : ∀ t, (tags t).card ≤ 2
  covers : ∀ s J t, (∃ n ∈ tags t, n ∈ request s J) ↔ ¬∃ c ∈ J, holder s c t

namespace Directory
variable {S C T N I R : Type} [Fintype C] {k cost : ℕ}
    (p : Directory S C T N) (b : Roster C R Unit) (g : Quota C)
    (m : Marking R N I k cost)

def data : RecordData S C R (T × I) (Option (N × I)) where
  group := g.group
  high := g.high
  low := g.low
  ownRow := b.row
  ok r u := ∀ z, u = some z → z.2 ∈ m.mark r z.1
  touches _ u z := ∃ n ∈ p.tags z.1, u = some (n,z.2)
  owner s c z := p.holder s c z.1
  on _ u := ∃ z, u = some z

local notation "W" => Record (p.data b g m)

def mask (c : C) (t : T) (i : I) : Prop :=
  ∃ r, b.row c = some r ∧ ∃ n ∈ p.tags t, i ∈ m.mark r n

def part (w : W) (c : C) (t : T) (i : I) : Prop :=
  ∃ r, b.row c = some r ∧ ∃ n ∈ p.tags t, w.job r = some (n,i)

theorem totals (w : W) : g.admissible w.kept := ⟨w.upper,w.lower⟩

theorem intact (w : W) {c : C} (h : w.active c) : b.sender c ∧ c ∈ w.kept := by
  obtain ⟨r,hr,u⟩ := h
  exact ⟨⟨r,hr⟩,w.intact r u _ hr⟩

theorem assigns (w : W) {c : C} {t : T} {i : I} (h : p.part b g m w c t i) :
    w.active c ∧ p.mask b m c t i := by
  obtain ⟨r,hr,n,hn,hi⟩ := h
  exact ⟨⟨r,hr,_,hi⟩,r,hr,n,hn,w.valid r (n,i) hi⟩

theorem covered (w : W) (t : T) (i : I) :
    (∃ c ∈ w.kept, p.holder w.schedule c t) ∨ ∃ c, p.part b g m w c t i := by
  rcases w.cover (t,i) with h|⟨r,n,hn,he⟩
  · exact .inl h
  · exact .inr ⟨b.e (r,()),r,b.owner _ _,n,hn,he⟩

theorem unique (w : W) (c : C) :
    (∃ n i, ∀ t j, p.part b g m w c t j → n ∈ p.tags t ∧ j = i) ∨
    ∀ t j, ¬p.part b g m w c t j := by
  by_cases some : ∃ t j, p.part b g m w c t j
  · obtain ⟨t,j,r,hr,n,_,hi⟩ := some
    left
    refine ⟨n,j,?_⟩
    rintro u a ⟨s,hs,d,hd,he⟩
    obtain rfl : r = s := Option.some.inj (hr.symm.trans hs)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hi.symm.trans he))
    exact ⟨hd,rfl⟩
  · exact .inr fun t j u => some ⟨t,j,u⟩

def light (w : W) := ∀ t, (∃ c ∈ w.kept, p.holder w.schedule c t) →
    ∃ E : Finset I, E.card ≤ 2*cost ∧
      ∀ c, w.active c → ∀ i, p.mask b m c t i → i ∈ E

theorem provide (s : S) (J : Finset C) (hj : g.admissible J) (hk : 2*g.h ≤ k)
    (size : (p.request s J).card ≤ k) :
    ∃ w : W, w.schedule = s ∧ w.kept = J ∧ p.light b g m w := by
  obtain ⟨job,info,cov,light⟩ := m.assign _ ((b.loss hj).trans hk) _ size
  let w : W := {
    schedule := s
    kept := J
    job := job
    upper := hj.1
    lower := hj.2
    valid := fun r z h => (info r z h).1
    cover := by
      intro z
      by_cases good : ∃ c ∈ J, p.holder s c z.1
      · exact .inl good
      obtain ⟨n,hn,h⟩ := (p.covers s J z.1).mpr good
      obtain ⟨r,hr⟩ := cov n h z.2
      exact .inr ⟨r,n,hn,hr⟩
    intact := by
      rintro r ⟨z,h⟩ c hr
      exact b.intact (info r z h).2 hr
  }
  refine ⟨w,rfl,rfl,?_⟩
  intro t owned
  have avail (n : N) (hn : n ∈ p.tags t) := light n
    (fun h => (p.covers s J t).mp ⟨n,hn,h⟩ owned)
  choose E few ok using avail
  let U := (p.tags t).attach.biUnion fun n => E n.val n.property
  refine ⟨U,card_biUnion_le.trans ?_,?_⟩
  · calc
      _ ≤ ∑ _n ∈ (p.tags t).attach, cost := sum_le_sum fun _ _ => few _ _
      _ ≤ 2 * cost := by
        rw [sum_const,smul_eq_mul,card_attach]
        exact Nat.mul_le_mul_right _ (p.sparse _)
  · rintro c ⟨r,hr,z,hj⟩ i ⟨a,ha,n,hn,hm⟩
    change b.row c = some r at hr
    obtain rfl : r = a := Option.some.inj (hr.symm.trans ha)
    exact mem_biUnion.mpr ⟨⟨n,hn⟩,mem_attach _ _,ok n hn r z hj hm⟩

end Directory
end Slots
end
end

-- SlotRates
section
/-
Variable reciprocal gaps. A test on t = 2^τ units may use
(144τ+2)^451. At a rising step the available stock pays a polynomial
in the current scale. On the way down the next scale pays for the
logarithm of τ, including when τ is exponentially large.
-/

namespace Nested.Numbers

set_option exponentiation.threshold 2048

variable {v w m τ e n : ℕ}

def toll (τ : ℕ) := (144*τ+2)^451

theorem toll_pos (τ : ℕ) : 0 < toll τ :=
  Nat.pow_pos (Nat.add_pos_right _ (by decide))

theorem test_at (h : n ≤ (2^τ)^6) (he : 69360 ≤ e) :
    ShortClauses.AtSize n (toll τ) e :=
  ShortClauses.record_dyadic h le_rfl he

theorem fall_price (depth : τ ≤ 2^(m+2)) (low : 100 ≤ m) (growth : 10000*m ≤ w) :
    32*toll τ ≤ 2^(w/16) := by
  have b : 144*τ + 2 ≤ 2^(m+2+8) := by
    have := Nat.one_le_pow (m+2) 2 (by decide)
    rw [pow_add _ (m+2)]
    omega
  calc
    _ ≤ 2^5 * (2^(m+2+8))^451 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b 451)
    _ = 2^(5+(m+2+8)*451) := by rw [←pow_mul,←pow_add]
    _ ≤ _ := mono (by omega)

theorem bigpower (high : 10000000 ≤ v) : v^2048 ≤ 2^v := by
  let a := v/256
  have lower : 256 ≤ a := by omega
  have square : v ≤ a^2 := by
    have := Nat.mul_le_mul_left a (show 512 ≤ a by omega)
    rw [sq]
    omega
  calc
    _ ≤ (a^2)^2048 := Nat.pow_le_pow_left square _
    _ = (a^16)^256 := by rw [← pow_mul,← pow_mul]
    _ ≤ (2^a)^256 := Nat.pow_le_pow_left (power16 _ lower) _
    _ ≤ _ := by rw [← pow_mul]; exact mono (Nat.div_mul_le_self v 256)

theorem rise_price (high : 10000000 ≤ v) (next : w ≤ v^2) :
    32*toll (16*w) ≤ 2^v := by
  have b : 144*(16*w)+2 ≤ v^3 := by
    have := Nat.mul_le_mul_left (v^2) (show 3000 ≤ v by omega)
    have := Nat.one_le_pow 2 v (by omega)
    rw [pow_succ]
    omega
  calc
    _ ≤ v * (v^3)^451 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left b _)
    _ ≤ v^2048 := by
      rw [← pow_mul,← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := bigpower high

end Nested.Numbers
end
