module

public import EH26.Plane82

/-! A direct winning strategy. Fix for each copy, time and
answer one rational offset. At time t the active copy offers small
triangles around the current centre plus θ^t times these offsets, and the
centre moves to the chosen one. If θ is small, then every later point stays
near the chosen child on the scale θ^t. All tests of the game reduce to
comparisons between slopes of offsets. The strategy needs no history
beyond the current centre. -/

@[expose] public section
namespace EH26.Flat82
open EH26.Geo EH26.Geo.Words EH26.Geo.Words.Game EH26.Geo.RealPlane
open Erdos838.Geometry Erdos838.Extraction.Plane
open EH25.Opt (Code)

def shift (P : Point) (s : Rat) (D : Point) : Point := ⟨P.x+s*D.x,P.y+s*D.y⟩

theorem slope_shift {P C D : Point} {s : Rat} (hs : 0 < s) (lt : C.x < D.x) :
    slope (shift P s C) (shift P s D) = slope C D := by
  have p : 0 < D.x-C.x := by grind
  have q : 0 < s*(D.x-C.x) := Rat.mul_pos hs p
  have ex : (shift P s D).x-(shift P s C).x = s*(D.x-C.x) := by simp only [shift]; grind
  have ey : (shift P s D).y-(shift P s C).y = slope C D*(s*(D.x-C.x)) := by
    have := slope_mul lt
    simp only [shift]
    grind
  change _/_ = _
  rw [ex,ey,Rat.mul_div_cancel (Rat.ne_of_gt q)]

variable {k c : Nat} {A : Nat → Code}

/-- Two leaves of copy r which are separated at time t. -/
def Pair (g : Arena k c A) (r t x y : Nat) : Prop :=
  r < c ∧ x < y ∧ y ≤ (A r).last ∧ 0 < g.tree r t x ∧ g.tree r t x < g.tree r t y

structure Data (k c : Nat) (A : Nat → Code) where
  g : Arena k c A
  J : Nat → Nat → Nat → Point
  lo : Nat → Rat
  hi : Nat → Rat
  ordered : ∀ r, lo r < hi r
  M : Rat
  L : Rat
  w : Rat
  e : Rat
  θ : Rat

namespace Data
variable (d : Data k c A)

def at' (r t x : Nat) : Point := d.J r t (d.g.tree r t x)

def rise (r t x y : Nat) : Rat := slope (d.at' r t x) (d.at' r t y)

structure Good : Prop where
  M0 : 0 < d.M
  L0 : 0 ≤ d.L
  w0 : 0 < d.w
  θ0 : 0 < d.θ
  θ1 : 14*d.θ ≤ 1
  thin : 28*d.M*d.θ ≤ d.w
  small : 28*d.M*d.θ*(1+d.L) ≤ d.e*d.w
  coord : ∀ r < c, ∀ t, ∀ x ≤ (A r).last, 0 < d.g.tree r t x → Box ⟨0,0⟩ d.M (d.at' r t x)
  wide : ∀ r t x y, Pair d.g r t x y → 2*d.w ≤ (d.at' r t y).x-(d.at' r t x).x
  steep : ∀ r t x y, Pair d.g r t x y → -d.L ≤ d.rise r t x y ∧ d.rise r t x y ≤ d.L
  band : ∀ r t x y, Pair d.g r t x y →
    d.lo r+d.e < d.rise r t x y ∧ d.rise r t x y+d.e < d.hi r
  apart : ∀ r s, r < s → s < c → d.hi r < d.lo s
  up : ∀ r s t x y z, Pair d.g r s x y → Pair d.g r t y z → (A r).sign x y z = true →
    d.rise r s x y+2*d.e < d.rise r t y z
  down : ∀ r s t x y z, Pair d.g r s x y → Pair d.g r t y z → (A r).sign x y z = false →
    d.rise r t y z+2*d.e < d.rise r s x y

/-- The public answers at time t. -/
def answers (W : Word) (t r : Nat) : Nat := if r < c then d.g.tree r t (key W r) else 0

noncomputable def pick (t : Nat) (a : Nat → Nat) : Point := by
  classical
  exact if h : ∃ r, 0 < a r then d.J h.choose t (a h.choose) else ⟨0,0⟩

noncomputable def centre (W : Word) : Nat → Point
  | 0 => ⟨0,0⟩
  | t+1 => shift (centre W t) (d.θ^t) (d.pick t (d.answers W t))

def size (t : Nat) : Rat := 2*d.M*d.θ^(t+1)

noncomputable def child (W : Word) (r t v : Nat) : Point := shift (d.centre W t) (d.θ^t) (d.J r t v)

noncomputable def give (W : Word) (r : Nat) : Moves := fun t v => tri (d.child W r t v) (d.size t)

theorem centre_past {W V : Word} {t : Nat}
    (h : ∀ r < c, SamePast (d.g.tree r) t (key W r) (key V r)) : d.centre W t = d.centre V t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have a : d.answers W t = d.answers V t := by
      funext r
      unfold answers
      split
      · next hr => exact h r hr t (Nat.lt_succ_self t)
      · rfl
    rw [centre,centre,a,ih fun r hr s hs => h r hr s (by omega)]

variable {d} {W : Word} {r s t x y : Nat} {a b : Pt}

theorem pick_active (hW : Spells c A W) (hr : r < c) (p : 0 < d.g.tree r t (key W r)) :
    d.pick t (d.answers W t) = d.at' r t (key W r) := by
  have h : ∃ r, 0 < d.answers W t r := ⟨r,by rw [answers,if_pos hr]; exact p⟩
  have q := h.choose_spec
  have hs : h.choose < c := by
    apply Classical.byContradiction
    intro no
    rw [answers,if_neg no] at q
    omega
  have q' : 0 < d.g.tree h.choose t (key W h.choose) := by rw [answers,if_pos hs] at q; exact q
  have e : h.choose = r := d.g.owner _ hs _ hr _ _ _ (hW _ hs) (hW _ hr) q' p
  rw [pick,dif_pos h,answers,if_pos hs,e]
  rfl

/-- After an active time the centre is the chosen child. -/
theorem centre_child (hW : Spells c A W) (hr : r < c) (p : 0 < d.g.tree r t (key W r)) :
    d.centre W (t+1) = d.child W r t (d.g.tree r t (key W r)) := by
  rw [centre,pick_active hW hr p]
  rfl

section Estimates
variable (G : d.Good)
include G

theorem pow_pos (t : Nat) : 0 < d.θ^t := Rat.pow_pos G.θ0

theorem size_pos (t : Nat) : 0 < d.size t :=
  Rat.mul_pos (Rat.mul_pos (by decide) G.M0) (pow_pos G _)

theorem pick_bound (hW : Spells c A W) (t : Nat) :
    Box ⟨0,0⟩ d.M (d.pick t (d.answers W t)) := by
  by_cases h : ∃ r < c, 0 < d.g.tree r t (key W r)
  · obtain ⟨r,hr,p⟩ := h
    rw [pick_active hW hr p]
    exact G.coord r hr t _ (hW r hr) p
  · have no : ¬∃ r, 0 < d.answers W t r := by
      rintro ⟨r,p⟩
      unfold answers at p
      split at p
      · next hr => exact h ⟨r,hr,p⟩
      · omega
    rw [pick,dif_neg no]
    have := G.M0
    unfold Box
    grind

theorem shift_box {P D : Point} (h : Box ⟨0,0⟩ d.M D) (t : Nat) :
    Box P (d.M*d.θ^t) (shift P (d.θ^t) D) := by
  have p := Rat.le_of_lt (pow_pos G t)
  unfold Box at *
  simp only [shift]
  have a1 := Rat.mul_le_mul_of_nonneg_left h.1 p
  have a2 := Rat.mul_le_mul_of_nonneg_left h.2.1 p
  have a3 := Rat.mul_le_mul_of_nonneg_left h.2.2.1 p
  have a4 := Rat.mul_le_mul_of_nonneg_left h.2.2.2 p
  refine ⟨?_,?_,?_,?_⟩ <;> grind

/-- M θ^(t+1) is at most M θ^t / 14. -/
theorem shrink (t : Nat) : 14*(d.M*d.θ^(t+1)) ≤ d.M*d.θ^t := by
  have p := Rat.mul_nonneg (Rat.le_of_lt G.M0) (Rat.le_of_lt (pow_pos G t))
  have := Rat.mul_le_mul_of_nonneg_right G.θ1 p
  rw [Rat.pow_succ]
  grind

theorem drift (hW : Spells c A W) (s n : Nat) :
    Box (d.centre W s) (2*(d.M*d.θ^s)-2*(d.M*d.θ^(s+n))) (d.centre W (s+n)) := by
  induction n with
  | zero => unfold Box; rw [Nat.add_zero]; grind
  | succ n ih =>
    have b := (shift_box G (P:=d.centre W (s+n)) (pick_bound G hW (s+n)) (s+n)).recentre ih
    refine Box.widen b ?_
    have := shrink G (s+n)
    have := Rat.mul_pos G.M0 (pow_pos G (s+n+1))
    rw [← Nat.add_assoc]
    grind

theorem later (hW : Spells c A W) (lt : s < t) :
    Box (d.centre W (s+1)) (d.size s) (d.centre W t) := by
  obtain ⟨n,rfl⟩ : ∃ n, t = s+1+n := ⟨t-(s+1),by omega⟩
  refine (drift G hW (s+1) n).widen ?_
  have := Rat.mul_pos G.M0 (pow_pos G (s+1+n))
  unfold size
  grind

/-- Everything offered at a later time lies near the child chosen now. -/
theorem offered_later (hW : Spells c A W) (lt : s < t) (hr : r < c) (hx : x ≤ (A r).last)
    (p : 0 < d.g.tree r t x) (m : (d.give W r t (d.g.tree r t x)).contains a) :
    Within (d.centre W (s+1)) (7*d.size s) a := by
  obtain ⟨n,rfl⟩ : ∃ n, t = s+1+n := ⟨t-(s+1),by omega⟩
  refine (tri_within (size_pos G _) m).mono fun i b => ?_
  have e := (b.recentre (shift_box G (P:=d.centre W (s+1+n)) (G.coord r hr _ x hx p) (s+1+n))).recentre
    (drift G hW (s+1) n)
  refine e.widen ?_
  have := shrink G (s+1+n)
  have := Rat.mul_pos G.M0 (pow_pos G (s+1))
  unfold size
  grind

theorem final_later (hW : Spells c A W) (lt : t < d.g.stop) :
    Within (d.centre W (t+1)) (7*d.size t) (embed (d.centre W d.g.stop)) := by
  have := size_pos G t
  exact within_embed ((later G hW lt).widen (by grind))

/-- Two points near two children of one node have nearly the ideal slope. -/
theorem far (P : Pair d.g r t x y) (ha : Within (d.child W r t (d.g.tree r t x)) (7*d.size t) a)
    (hb : Within (d.child W r t (d.g.tree r t y)) (7*d.size t) b) :
    Far (d.rise r t x y) d.e (d.θ^t*d.w) a b := by
  have q := pow_pos G t
  have w := G.wide _ _ _ _ P
  have w0 := G.w0
  have lt : (d.at' r t x).x < (d.at' r t y).x := by grind
  have e : slope (d.child W r t (d.g.tree r t x)) (d.child W r t (d.g.tree r t y)) =
      d.rise r t x y := slope_shift q lt
  have sz := size_pos G t
  have st := G.steep _ _ _ _ P
  have q' := Rat.le_of_lt q
  have f := Rat.mul_le_mul_of_nonneg_left w q'
  have g1 := Rat.mul_le_mul_of_nonneg_left G.thin q'
  have g2 := Rat.mul_le_mul_of_nonneg_left G.small q'
  rw [← e] at st ⊢
  refine Far.of_box (h:=7*d.size t) (L:=d.L) (Rat.mul_pos q w0) (by grind) G.L0 ?_ st.1 st.2 ?_ ?_ ha hb
  · simp only [child,shift]
    change 2*(d.θ^t*d.w) ≤ (d.centre W t).x+d.θ^t*(d.at' r t y).x-
      ((d.centre W t).x+d.θ^t*(d.at' r t x).x)
    grind
  · unfold size; rw [Rat.pow_succ]; grind
  · unfold size; rw [Rat.pow_succ]; grind

theorem near_child (v : Nat) (m : (d.give W r t v).contains a) :
    Within (d.child W r t v) (7*d.size t) a := tri_within (size_pos G t) m

end Estimates

theorem turn_test {m n e u v : Rat} {p q z : Pt} {σ : Bool} (hu : 0 < u) (hv : 0 < v)
    (f : Far m e u p q) (g : Far n e v q z)
    (up : σ = true → m+2*e < n) (down : σ = false → n+2*e < m) :
    Left p q ∧ Left q z ∧ Sign (dir σ) p q z := by
  refine ⟨f.left hu,g.left hv,?_⟩
  obtain ⟨w,hw,wu,wv⟩ : ∃ w : Rat, 0 < w ∧ w ≤ u ∧ w ≤ v :=
    ⟨if u ≤ v then u else v,by split <;> assumption,by split <;> grind,by split <;> grind⟩
  cases σ with
  | true => exact (f.weaken wu).cup hw (up rfl) (g.weaken wv)
  | false => exact (f.weaken wu).cap hw (down rfl) (g.weaken wv)

theorem play (G : d.Good) (hW : Spells c A W) (hr : r < c) :
    LegalPlay (A r) (d.g.tree r) (key W r) (d.give W r) (embed (d.centre W d.g.stop))
      (bandOf (d.lo r) (d.hi r) (d.ordered r)) := by
  have hy := hW r hr
  have width (t : Nat) : 0 < d.θ^t*d.w := Rat.mul_pos (pow_pos G t) G.w0
  have stop {t : Nat} (p : 0 < d.g.tree r t (key W r)) : t < d.g.stop :=
    ((d.g.refine r hr).finite t _ hy p).1
  constructor
  · intro t _ l b lb hb p lt u v hu hv
    exact (far G ⟨hr,lb,hb,p,lt⟩ (near_child G _ hu) (near_child G _ hv)).left (width t)
  · intro t _ l b z lb bz hz p lt lt' u v o hu hv ho
    have P : Pair d.g r t l b := ⟨hr,lb,by omega,p,lt⟩
    have Q : Pair d.g r t b z := ⟨hr,bz,hz,by omega,lt'⟩
    exact turn_test (width t) (width t) (far G P (near_child G _ hu) (near_child G _ hv))
      (far G Q (near_child G _ hv) (near_child G _ ho)) (G.up r t t l b z P Q) (G.down r t t l b z P Q)
  · intro s t st _ l b z lb bz hz p lt _ ey p' lt' u v o hu hv ho
    have P : Pair d.g r s l b := ⟨hr,lb,by omega,p,lt⟩
    have Q : Pair d.g r t b z := ⟨hr,bz,hz,p',lt'⟩
    have m := offered_later G hW st hr (show b ≤ (A r).last by omega) p' hv
    rw [centre_child hW hr (by omega),ey] at m
    exact turn_test (width s) (width t) (far G P (near_child G _ hu) m)
      (far G Q (near_child G _ hv) (near_child G _ ho)) (G.up r s t l b z P Q) (G.down r s t l b z P Q)
  · intro s t st _ l b z lb bz hz p lt _ ey p' lt' u v o hu hv ho
    have P : Pair d.g r t l b := ⟨hr,lb,by omega,p',lt'⟩
    have Q : Pair d.g r s b z := ⟨hr,bz,hz,p,lt⟩
    have m := offered_later G hW st hr (show b ≤ (A r).last by omega) (by omega) hv
    rw [centre_child hW hr (by omega),ey] at m
    exact turn_test (width t) (width s) (far G P (near_child G _ hu) (near_child G _ hv))
      (far G Q m (near_child G _ ho)) (G.up r t s l b z P Q) (G.down r t s l b z P Q)
  · intro t p
    have q := later G hW (stop p)
    rw [centre_child hW hr p] at q
    exact tri_contains (size_pos G t) q
  · intro t p l ly pl lt u hu
    have P : Pair d.g r t l (key W r) := ⟨hr,ly,hy,pl,lt⟩
    have m := final_later G hW (stop p)
    rw [centre_child hW hr p] at m
    exact (far G P (near_child G _ hu) m).inside (width t) (G.band _ _ _ _ P).1 (G.band _ _ _ _ P).2
  · intro t p z yz hz lt u hu
    have P : Pair d.g r t (key W r) z := ⟨hr,yz,hz,p,lt⟩
    have m := final_later G hW (stop p)
    rw [centre_child hW hr p] at m
    exact (far G P m (near_child G _ hu)).inside (width t) (G.band _ _ _ _ P).1 (G.band _ _ _ _ P).2

noncomputable def win (G : d.Good) : Win k c A where
  arena := d.g
  give := d.give
  point W := embed (d.centre W d.g.stop)
  band _ r := bandOf (d.lo r) (d.hi r) (d.ordered r)
  publicMove W V _ _ t h r _ := by
    funext v
    simp only [give,child,d.centre_past h]
  plays W hW r hr := play G hW hr
  separated _ _ r s rs hs := by
    have := G.apart r s rs hs
    exact (pos_const (d.lo s-d.hi r)).mpr (by grind)

end Data

end EH26.Flat82
