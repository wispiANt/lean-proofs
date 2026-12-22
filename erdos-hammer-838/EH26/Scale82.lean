module

public import EH26.Play82

/-! Every finite system of strict comparisons between rational
offsets admits the constants required by the strategy. Copies are put in
disjoint slope intervals by a shear. -/

@[expose] public section
namespace EH26.Flat82
open EH26.Geo.Words.Game Erdos838.Geometry
open EH25.Opt (Code)

/-- The statement holds for all sufficiently small positive rationals. -/
def Tiny (P : Rat → Prop) : Prop := ∃ δ : Rat, 0 < δ ∧ ∀ ε, 0 < ε → ε ≤ δ → P ε

namespace Tiny
variable {P Q : Rat → Prop}

theorem and (h : Tiny P) (g : Tiny Q) : Tiny fun ε => P ε ∧ Q ε := by
  obtain ⟨a,pa,ha⟩ := h
  obtain ⟨b,pb,hb⟩ := g
  refine ⟨if a ≤ b then a else b,by split <;> assumption,fun ε e le => ?_⟩
  split at le
  · exact ⟨ha ε e le,hb ε e (by grind)⟩
  · exact ⟨ha ε e (by grind),hb ε e le⟩

theorem all (n : Nat) {R : Nat → Rat → Prop} (h : ∀ i < n, Tiny (R i)) :
    Tiny fun ε => ∀ i < n, R i ε := by
  induction n with
  | zero => exact ⟨1,by decide,fun _ _ _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨a,pa,ha⟩ := (ih fun i hi => h i (by omega)).and (h n (Nat.lt_succ_self n))
    refine ⟨a,pa,fun ε e le i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · exact (ha ε e le).2
    · exact (ha ε e le).1 i lt

theorem imp {H : Prop} (h : H → Tiny P) : Tiny fun ε => H → P ε := by
  by_cases hh : H
  · obtain ⟨a,pa,ha⟩ := h hh
    exact ⟨a,pa,fun ε e le _ => ha ε e le⟩
  · exact ⟨1,by decide,fun _ _ _ x => absurd x hh⟩

theorem below {a : Rat} (h : 0 < a) : Tiny fun ε => ε ≤ a := ⟨a,h,fun _ _ le => le⟩

/-- A double lies strictly below a positive bound. -/
theorem double {a : Rat} (h : 0 < a) : Tiny fun ε => 2*ε < a := by
  have e : a/3*3 = a := Rat.div_mul_cancel (by decide)
  exact ⟨a/3,by grind,fun ε _ le => by grind⟩

theorem scaled (x : Rat) : Tiny fun ε => -1 ≤ ε*x ∧ ε*x ≤ 1 := by
  obtain ⟨y,hy,lo,hi⟩ : ∃ y : Rat, 0 < y ∧ -y ≤ x ∧ x ≤ y :=
    ⟨if 0 ≤ x then x+1 else 1-x,by split <;> grind,by split <;> grind,by split <;> grind⟩
  refine ⟨1/y,(Rat.lt_div_iff hy).mpr (by grind),fun ε e le => ?_⟩
  have a := Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt hy)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hy)] at a
  have b := Rat.mul_le_mul_of_nonneg_left lo (Rat.le_of_lt e)
  have c := Rat.mul_le_mul_of_nonneg_left hi (Rat.le_of_lt e)
  grind

end Tiny

theorem unscale {ε K x : Rat} (hK : 0 < K) (e : ε*K = 1) (h : -1 ≤ ε*x ∧ ε*x ≤ 1) :
    -K ≤ x ∧ x ≤ K := by
  have a := Rat.mul_le_mul_of_nonneg_left h.1 (Rat.le_of_lt hK)
  have b := Rat.mul_le_mul_of_nonneg_left h.2 (Rat.le_of_lt hK)
  have c : K*(ε*x) = x := by
    calc K*(ε*x) = (ε*K)*x := by grind
      _ = x := by rw [e]; grind
  rw [c] at a b
  grind

def shear (b : Rat) (p : Point) : Point := ⟨p.x,p.y+b*p.x⟩

theorem slope_shear {b : Rat} {p q : Point} (lt : p.x < q.x) :
    slope (shear b p) (shear b q) = slope p q+b := by
  have h : 0 < q.x-p.x := by grind
  have e : (shear b q).y-(shear b p).y = (slope p q+b)*(q.x-p.x) := by
    have := slope_mul lt
    simp only [shear]
    grind
  change _/(q.x-p.x) = _
  rw [e,Rat.mul_div_cancel (Rat.ne_of_gt h)]

variable {k c : Nat} {A : Nat → Code}

/-- The ideal slope of two leaves of copy r separated at time t. -/
def rise (g : Arena k c A) (I : Nat → Nat → Nat → Point) (r t x y : Nat) : Rat :=
  slope (I r t (g.tree r t x)) (I r t (g.tree r t y))

/-- Rational offsets on an arena, one for each copy, time and answer. For every
separated pair the offsets are ordered horizontally. The sign of a triple
compares the slopes at the two separation times. -/
structure Ideal (g : Arena k c A) (I : Nat → Nat → Nat → Point) : Prop where
  right : ∀ r t x y, Pair g r t x y → (I r t (g.tree r t x)).x < (I r t (g.tree r t y)).x
  up : ∀ r s t x y z, Pair g r s x y → Pair g r t y z → (A r).sign x y z = true →
    rise g I r s x y < rise g I r t y z
  down : ∀ r s t x y z, Pair g r s x y → Pair g r t y z → (A r).sign x y z = false →
    rise g I r t y z < rise g I r s x y

variable {g : Arena k c A} {I J : Nat → Nat → Nat → Point}

theorem Pair.stop {r t x y : Nat} (P : Pair g r t x y) : t < g.stop :=
  ((g.refine r P.1).finite t x (by have := P.2.1; have := P.2.2.1; omega) P.2.2.2.1).1

theorem Pair.left {r t x y : Nat} (P : Pair g r t x y) : x < (A r).last+1 := by
  have := P.2.1; have := P.2.2.1; omega

theorem Pair.right {r t x y : Nat} (P : Pair g r t x y) : y < (A r).last+1 := by
  have := P.2.2.1; omega

theorem Ideal.rise_shear (h : Ideal g I) (β : Nat → Rat) {r t x y : Nat} (P : Pair g r t x y) :
    rise g (fun r t v => shear (β r) (I r t v)) r t x y = rise g I r t x y+β r :=
  slope_shear (h.right r t x y P)

theorem Ideal.sheared (h : Ideal g I) (β : Nat → Rat) :
    Ideal g (fun r t v => shear (β r) (I r t v)) where
  right r t x y P := by
    simp only [shear]
    exact h.right r t x y P
  up r s t x y z P Q e := by
    have := h.up r s t x y z P Q e
    rw [h.rise_shear β P,h.rise_shear β Q]
    grind
  down r s t x y z P Q e := by
    have := h.down r s t x y z P Q e
    rw [h.rise_shear β P,h.rise_shear β Q]
    grind

/-- All slopes lie between -B and B. -/
theorem steep (g : Arena k c A) (I : Nat → Nat → Nat → Point) :
    ∃ B : Rat, 0 < B ∧ ∀ r t x y, Pair g r t x y → -B ≤ rise g I r t x y ∧ rise g I r t x y ≤ B := by
  obtain ⟨ε,p,h⟩ : Tiny fun ε => ∀ r < c, ∀ t < g.stop, ∀ x < (A r).last+1, ∀ y < (A r).last+1,
      -1 ≤ ε*rise g I r t x y ∧ ε*rise g I r t x y ≤ 1 :=
    .all _ fun r _ => .all _ fun t _ => .all _ fun x _ => .all _ fun y _ => .scaled _
  have eB : ε*(1/ε) = 1 := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (Rat.ne_of_gt p)
  have pB : 0 < 1/ε := (Rat.lt_div_iff p).mpr (by grind)
  exact ⟨1/ε,pB,fun r t x y P => unscale pB eB
    (h ε p Rat.le_refl r P.1 t P.stop x P.left y P.right)⟩

theorem small_coord (g : Arena k c A) (J : Nat → Nat → Nat → Point) :
    Tiny fun ε => ∀ r < c, ∀ t < g.stop, ∀ x < (A r).last+1,
      (-1 ≤ ε*(J r t (g.tree r t x)).x ∧ ε*(J r t (g.tree r t x)).x ≤ 1) ∧
      (-1 ≤ ε*(J r t (g.tree r t x)).y ∧ ε*(J r t (g.tree r t x)).y ≤ 1) :=
  .all _ fun _ _ => .all _ fun _ _ => .all _ fun _ _ => .and (.scaled _) (.scaled _)

theorem Ideal.small_wide (h : Ideal g J) :
    Tiny fun ε => ∀ r < c, ∀ t < g.stop, ∀ x < (A r).last+1, ∀ y < (A r).last+1, Pair g r t x y →
      2*ε < (J r t (g.tree r t y)).x-(J r t (g.tree r t x)).x := by
  refine .all _ fun r _ => .all _ fun t _ => .all _ fun x _ => .all _ fun y _ =>
    .imp fun P => .double ?_
  have := h.right r t x y P
  grind

theorem Ideal.small_turn (h : Ideal g J) :
    Tiny fun ε => ∀ r < c, ∀ s < g.stop, ∀ t < g.stop, ∀ x < (A r).last+1, ∀ y < (A r).last+1,
      ∀ z < (A r).last+1, Pair g r s x y ∧ Pair g r t y z →
        2*ε < if (A r).sign x y z then rise g J r t y z-rise g J r s x y
          else rise g J r s x y-rise g J r t y z := by
  refine .all _ fun r _ => .all _ fun s _ => .all _ fun t _ => .all _ fun x _ => .all _ fun y _ =>
    .all _ fun z _ => .imp fun P => .double ?_
  split
  · next e => have := h.up r s t x y z P.1 P.2 e; grind
  · next e => have := h.down r s t x y z P.1 P.2 (by simpa using e); grind

theorem constants {δ : Rat} (p : 0 < δ) (half : δ ≤ 1/2) :
    ∃ K θ : Rat, 0 < K ∧ δ*K = 1 ∧ 0 < θ ∧ 14*θ ≤ 1 ∧ 28*K*θ ≤ δ ∧ 28*K*θ*(1+K) ≤ δ*δ := by
  have eK : δ*(1/δ) = 1 := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (Rat.ne_of_gt p)
  have pK : 0 < 1/δ := (Rat.lt_div_iff p).mpr (by grind)
  generalize 1/δ = K at *
  have one : δ ≤ 1 := Rat.le_trans half (by decide +kernel)
  have p2 := Rat.mul_pos p p
  have p3 := Rat.mul_pos p p2
  have p4 := Rat.mul_pos p p3
  have s2 := Rat.mul_le_mul_of_nonneg_left one (Rat.le_of_lt p)
  have s3 := Rat.mul_le_mul_of_nonneg_left s2 (Rat.le_of_lt p)
  have s4 := Rat.mul_le_mul_of_nonneg_left s3 (Rat.le_of_lt p)
  obtain ⟨θ,eθ⟩ : ∃ θ : Rat, θ*56 = δ*(δ*(δ*δ)) := ⟨_,Rat.div_mul_cancel (by decide)⟩
  have key : 28*K*θ*2 = δ*(δ*δ) := by
    calc 28*K*θ*2 = K*(θ*56) := by grind
      _ = (δ*K)*(δ*(δ*δ)) := by rw [eθ]; grind
      _ = δ*(δ*δ) := by rw [eK]; grind
  have key2 : 28*K*θ*2*K = δ*δ := by
    calc 28*K*θ*2*K = (δ*K)*(δ*δ) := by rw [key]; grind
      _ = δ*δ := by rw [eK]; grind
  exact ⟨K,θ,pK,eK,by grind,by grind,by grind,by grind⟩

theorem spaced {B : Rat} (h : 0 < B) {r s : Nat} (rs : r < s) :
    (r:Rat)*(2*B+3)+B+1 < (s:Rat)*(2*B+3)-B-1 := by
  have a := Rat.natCast_le_natCast.mpr (show r+1 ≤ s from rs)
  rw [Rat.natCast_add,Rat.natCast_ofNat] at a
  have := Rat.mul_le_mul_of_nonneg_right a (show 0 ≤ 2*B+3 by grind)
  grind

theorem Ideal.good (h : Ideal g I) : ∃ d : Data k c A, d.Good := by
  obtain ⟨B,pB,flat⟩ := steep g I
  obtain ⟨β,hβ⟩ : ∃ β : Nat → Rat, ∀ r, β r = (r:Rat)*(2*B+3) := ⟨_,fun _ => rfl⟩
  have hs := h.sheared β
  have hr : ∀ {r t x y}, Pair g r t x y → rise g (fun r t v => shear (β r) (I r t v)) r t x y =
      rise g I r t x y+β r := fun P => h.rise_shear β P
  generalize (fun r t v => shear (β r) (I r t v)) = J at hs hr
  obtain ⟨L,pL,steep⟩ := steep g J
  obtain ⟨δ,p,H⟩ := ((((Tiny.below (a:=1/2) (by decide +kernel)).and (.scaled L)).and
    (small_coord g J)).and hs.small_wide).and hs.small_turn
  obtain ⟨⟨⟨⟨half,sl⟩,co⟩,wi⟩,tu⟩ := H δ p Rat.le_refl
  obtain ⟨K,θ,pK,eK,p0,p1,p2,p3⟩ := constants p half
  have kl := unscale pK eK sl
  refine ⟨⟨g,J,fun r => β r-B-1,fun r => β r+B+1,fun r => by grind,K,K,δ,δ,θ⟩,?_⟩
  constructor
  · exact pK
  · exact Rat.le_of_lt pK
  · exact p
  · exact p0
  · exact p1
  · exact p2
  · exact p3
  · intro r hr t x hx pos
    obtain ⟨a,b⟩ := co r hr t ((g.refine r hr).finite t x hx pos).1 x (Nat.lt_succ_of_le hx)
    have a := unscale pK eK a
    have b := unscale pK eK b
    simp only [Data.at',Box]
    grind
  · intro r t x y P
    exact Rat.le_of_lt (wi r P.1 t P.stop x P.left y P.right P)
  · intro r t x y P
    have := steep r t x y P
    change -K ≤ rise g J r t x y ∧ rise g J r t x y ≤ K
    grind
  · intro r t x y P
    have a := flat r t x y P
    have half1 : (1/2:Rat) < 1 := by decide +kernel
    have b : δ < 1 := by grind
    change β r-B-1+δ < rise g J r t x y ∧ rise g J r t x y+δ < β r+B+1
    rw [hr P]
    grind
  · intro r s rs _
    have := spaced pB rs
    simp only [hβ]
    exact this
  · intro r s t x y z P Q sg
    have := tu r P.1 s P.stop t Q.stop x P.left y P.right z Q.right ⟨P,Q⟩
    rw [if_pos sg] at this
    change rise g J r s x y+2*δ < rise g J r t y z
    grind
  · intro r s t x y z P Q sg
    have := tu r P.1 s P.stop t Q.stop x P.left y P.right z Q.right ⟨P,Q⟩
    rw [if_neg (by simp [sg])] at this
    change rise g J r t y z+2*δ < rise g J r s x y
    grind

theorem Ideal.win (h : Ideal g I) :
    Nonempty (Win k c A) := by
  obtain ⟨d,G⟩ := h.good
  exact ⟨d.win G⟩

end EH26.Flat82
