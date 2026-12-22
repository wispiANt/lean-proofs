module

public import Erdos838.Geometry

/-! Finite reductions for extraction, independent of semialgebraic machinery.
The uniform cutoff lemma replaces the limiting-support subsequence argument
when a small entropy loss is acceptable. -/

@[expose] public section
namespace Erdos838.Extraction
open Geometry

section Support
variable {T : Type} [DecidableEq T]

def sumOn (f : T → Rat) : List T → Rat
  | [] => 0
  | t :: ts => f t + sumOn f ts

end Support

/-! Sampling by conditional expectations. Charge the sum of squared errors
plus a penalty per occupied resource hit. The resources can include both
slots and a group tag. This avoids constructing a product probability space. -/
section Sampling
variable {X R J : Type}

private theorem square_nonneg (q : Rat) : 0 ≤ q*q := by
  rcases (Rat.le_total : 0 ≤ q ∨ q ≤ 0) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -q by grind) (show 0 ≤ -q by grind)
    grind

private theorem sum_nonneg (f : X → Rat) (l : List X) (h : ∀ x, 0 ≤ f x) :
    0 ≤ sumOn f l := by
  induction l with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    rw [sumOn]
    have := h x
    grind

private theorem sum_bound (f : X → Rat) (l : List X) (U : Rat)
    (h : ∀ x, f x ≤ U) : sumOn f l ≤ (l.length : Rat)*U := by
  induction l with
  | nil => simp [sumOn]
  | cons x xs ih =>
    rw [sumOn, List.length_cons, Rat.natCast_add]
    have := h x
    grind

private theorem term_le (f : X → Rat) (l : List X) (h : ∀ x, 0 ≤ f x)
    (x : X) (hx : x ∈ l) : f x ≤ sumOn f l := by
  induction l with
  | nil => contradiction
  | cons y ys ih =>
    rw [sumOn]
    rcases List.mem_cons.mp hx with rfl | hy
    · have := sum_nonneg f ys h
      grind
    · have := h y
      specialize ih hy
      grind

structure Law (X : Type) where
  atoms : List (X × Rat)
  positive : ∀ a ∈ atoms, 0 < a.2
  normal : sumOn Prod.snd atoms = 1

namespace Law
variable (L : Law X)
def mean (f : X → Rat) := sumOn (fun a => a.2 * f a.1) L.atoms

theorem constant (c : Rat) : L.mean (fun _ => c) = c := by
  have eq (xs : List (X × Rat)) :
      sumOn (fun a => a.2*c) xs = sumOn Prod.snd xs * c := by
    induction xs with
    | nil => simp [sumOn]
    | cons x xs ih => simp only [sumOn, ih, Rat.add_mul]
  rw [mean, eq, L.normal, Rat.one_mul]

theorem add (f g : X → Rat) :
    L.mean (fun x => f x + g x) = L.mean f + L.mean g := by
  unfold mean
  induction L.atoms with
  | nil => simp [sumOn, Rat.zero_add]
  | cons a xs ih =>
    simp only [sumOn, ih]
    grind

theorem scale (c : Rat) (f : X → Rat) :
    L.mean (fun x => c * f x) = c * L.mean f := by
  unfold mean
  induction L.atoms with
  | nil => simp [sumOn]
  | cons a xs ih =>
    simp only [sumOn, ih]
    grind

theorem pick (f : X → Rat) : ∃ x, f x ≤ L.mean f := by
  have strict (xs : List (X × Rat)) (pos : ∀ a ∈ xs, 0 < a.2)
      (ne : xs ≠ []) (h : ∀ x, L.mean f < f x) :
      sumOn (fun a => a.2*L.mean f) xs < sumOn (fun a => a.2 * f a.1) xs := by
    induction xs with
    | nil => contradiction
    | cons a xs ih =>
      have head := Rat.mul_lt_mul_of_pos_left (h a.1) (pos a (by simp))
      simp only [sumOn]
      by_cases e : xs = []
      · subst xs
        rw [sumOn, sumOn]
        grind
      · have := ih (fun a ha => pos a (List.mem_cons_of_mem _ ha)) e
        grind
  have ne : L.atoms ≠ [] := by
    intro emp
    have := L.normal
    rw [emp, sumOn] at this
    grind
  apply Classical.byContradiction
  intro fail
  have h := strict L.atoms L.positive ne (fun x => Rat.not_le.mp (fun hx => fail ⟨x,hx⟩))
  change L.mean (fun _ => L.mean f) < L.mean f at h
  rw [L.constant] at h
  exact Rat.lt_irrefl h

theorem sum (f : J → X → Rat) (js : List J) :
    L.mean (fun x => sumOn (fun j => f j x) js) = sumOn (fun j => L.mean (f j)) js := by
  induction js with
  | nil => exact L.constant 0
  | cons j js ih =>
    simp only [sumOn]
    rw [L.add, ih]

end Law

/-- Delta is the centered observation. V bounds the second moment in each
coordinate. The total penalty is compared with the square of the desired
tolerance for the sum of n observations. -/
structure Sampling (X J R : Type) where
  law : Law X
  js : List J
  delta : J → X → Rat
  centered : ∀ j, law.mean (delta j) = 0
  V : Rat
  variance : ∀ j, law.mean (fun x => delta j x * delta j x) ≤ V
  uses : X → List R
  B : Nat
  sparse : ∀ x, (uses x).length ≤ B
  p : Rat
  prob : 0 ≤ p
  hit : R → X → Rat
  nonnegative : ∀ r x, 0 ≤ hit r x
  detects : ∀ r x, r ∈ uses x → 1 ≤ hit r x
  rare : ∀ r, law.mean (hit r) ≤ p

namespace Sampling
variable (s : Sampling X J R)

def energy (xs : List X) :=
  sumOn (fun j => sumOn (s.delta j) xs * sumOn (s.delta j) xs) s.js

def hits (xs : List X) (x : X) :=
  sumOn (fun y => sumOn (fun r => s.hit r x) (s.uses y)) xs

theorem energy_nonneg (xs : List X) : 0 ≤ s.energy xs :=
  sum_nonneg _ _ (fun _ => square_nonneg _)

theorem hits_nonneg (xs : List X) (x : X) : 0 ≤ s.hits xs x :=
  sum_nonneg _ _ (fun _ => sum_nonneg _ _ (fun r => s.nonnegative r x))

theorem collision {xs : List X} {x y : X} {r : R} (hy : y ∈ xs)
    (hx : r ∈ s.uses x) (hr : r ∈ s.uses y) : 1 ≤ s.hits xs x := by
  have one := s.detects r x hx
  have inner := term_le (fun t => s.hit t x) _ (fun t => s.nonnegative t x) _ hr
  exact Rat.le_trans (Rat.le_trans one inner)
    (term_le (fun z => sumOn (fun t => s.hit t x) (s.uses z)) _
      (fun _ => sum_nonneg _ _ (fun t => s.nonnegative t x)) y hy)

theorem expected_hits (xs : List X) :
    s.law.mean (s.hits xs) ≤ (xs.length : Rat)*((s.B : Rat)*s.p) := by
  unfold hits
  rw [s.law.sum (fun y x => sumOn (fun r => s.hit r x) (s.uses y))]
  apply sum_bound
  intro y
  rw [s.law.sum s.hit]
  exact Rat.le_trans (sum_bound _ _ _ s.rare)
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (s.sparse y)) s.prob)

private theorem second (j : J) (c : Rat) :
    s.law.mean (fun x => (s.delta j x + c)*(s.delta j x + c)) ≤ s.V + c*c := by
  have eq : (fun x => (s.delta j x + c)*(s.delta j x + c)) =
      (fun x => (s.delta j x * s.delta j x + ((2:Rat)*c)*s.delta j x) + c*c) := by
    funext x
    grind
  rw [eq, s.law.add, s.law.add, s.law.scale, s.centered, s.law.constant]
  have := s.variance j
  grind

theorem expected_energy (xs : List X) :
    s.law.mean (fun x => s.energy (x :: xs)) ≤ s.energy xs + (s.js.length : Rat)*s.V := by
  have aux (js : List J) :
      s.law.mean (fun x => sumOn
        (fun j => sumOn (s.delta j) (x::xs) * sumOn (s.delta j) (x::xs)) js) ≤
      sumOn (fun j => sumOn (s.delta j) xs * sumOn (s.delta j) xs) js +
        (js.length : Rat)*s.V := by
    induction js with
    | nil =>
      simp only [sumOn, s.law.constant, List.length_nil]
      grind
    | cons j js ih =>
      simp only [sumOn, List.length_cons, Rat.natCast_add] at ih ⊢
      rw [s.law.add]
      have := s.second j (sumOn (s.delta j) xs)
      grind
  exact aux s.js

def Disjoint (xs : List X) :=
  xs.Pairwise (fun x y => ∀ r ∈ s.uses x, r ∉ s.uses y)

def allowance (n : Nat) (P : Rat) :=
  (s.js.length : Rat)*s.V + P*((n : Rat)*((s.B : Rat)*s.p))

private theorem extend (n : Nat) (P : Rat) (pos : 0 < P)
    (xs : List X) (le : xs.length ≤ n) :
    ∃ x, s.energy (x::xs) + P*s.hits xs x ≤ s.energy xs + s.allowance n P := by
  obtain ⟨x,h⟩ := s.law.pick (fun x => s.energy (x::xs) + P*s.hits xs x)
  rw [s.law.add, s.law.scale] at h
  have h₁ := s.expected_energy xs
  have h₂ := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le)
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := s.B)) s.prob)
  have h₃ := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (s.expected_hits xs) h₂)
    (Rat.le_of_lt pos)
  refine ⟨x, ?_⟩
  unfold allowance
  grind

private theorem energy_empty : s.energy [] = 0 := by
  unfold energy
  induction s.js with
  | nil => rfl
  | cons j js ih =>
    simp only [sumOn] at ih ⊢
    rw [ih]
    grind

/-- A deterministic existence proof of a sample with no repeated resource
and small total squared error. The hypotheses use only one-tree data. -/
theorem choose (n : Nat) (P : Rat) (pos : 0 < P) (v : 0 ≤ s.V)
    (room : (n : Rat)*s.allowance n P < P) :
    ∃ xs, xs.length = n ∧ s.Disjoint xs ∧ s.energy xs < P := by
  have nonneg : 0 ≤ s.allowance n P :=
    by
      have a := Rat.mul_nonneg (Rat.natCast_nonneg (a := s.js.length)) v
      have b := Rat.mul_nonneg (Rat.le_of_lt pos)
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := n))
          (Rat.mul_nonneg (Rat.natCast_nonneg (a := s.B)) s.prob))
      unfold allowance
      grind
  have aux (m : Nat) (le : m ≤ n) :
      ∃ xs, xs.length = m ∧ s.Disjoint xs ∧ s.energy xs ≤ (m : Rat)*s.allowance n P := by
    induction m with
    | zero =>
      refine ⟨[], rfl, .nil, ?_⟩
      rw [s.energy_empty]
      grind
    | succ m ih =>
      obtain ⟨xs, size, apart, saved⟩ := ih (by omega)
      obtain ⟨x, cost⟩ := s.extend n P pos xs (by omega)
      have hits := Rat.mul_nonneg (Rat.le_of_lt pos) (s.hits_nonneg xs x)
      have paid : s.energy (x::xs) + P*s.hits xs x ≤ ((m+1 : Nat) : Rat)*s.allowance n P := by
        rw [Rat.natCast_add]
        grind
      refine ⟨x::xs, by simp [size], .cons ?_ apart, by grind⟩
      intro y hy r hr collision
      have penalty := Rat.mul_le_mul_of_nonneg_left (s.collision hy hr collision)
        (Rat.le_of_lt pos)
      have limit := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le) nonneg
      have energy := s.energy_nonneg (x::xs)
      grind
  obtain ⟨xs, size, apart, paid⟩ := aux n (Nat.le_refl _)
  exact ⟨xs, size, apart, by grind⟩

theorem sample (n : Nat) (t : Rat) (pos : 0 < t) (v : 0 ≤ s.V)
    (room : (n : Rat)*s.allowance n (t*t) < t*t) :
    ∃ xs, xs.length = n ∧ s.Disjoint xs ∧
      ∀ j ∈ s.js, -t < sumOn (s.delta j) xs ∧ sumOn (s.delta j) xs < t := by
  obtain ⟨xs, size, apart, small⟩ := s.choose n (t*t) (Rat.mul_pos pos pos) v room
  refine ⟨xs, size, apart, fun j hj => ?_⟩
  have h := term_le (fun j => sumOn (s.delta j) xs * sumOn (s.delta j) xs) s.js
    (fun _ => square_nonneg _) j hj
  unfold energy at small
  let u := sumOn (s.delta j) xs
  have upper (z : Rat) (sq : z*z < t*t) : z < t := by
    apply Classical.byContradiction
    intro no
    have le := Rat.not_lt.mp no
    have a := Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt pos)
    have b := Rat.mul_le_mul_of_nonneg_left le (Rat.le_trans (Rat.le_of_lt pos) le)
    grind
  have hi := upper u (by unfold u; grind)
  have lo := upper (-u) (by unfold u; grind)
  exact ⟨by change -t < u; grind, hi⟩

end Sampling
end Sampling

/-! Rational hulls, including degenerate triangles. A strict sign at a
single observed triple will be propagated through the three whole markers
using only line avoidance with the other two arguments fixed at vertices. -/
namespace Plane
def mix (t : Rat) (a b : Point) : Point :=
  ⟨(1-t)*a.x+t*b.x, (1-t)*a.y+t*b.y⟩

inductive Hull (V : Region) : Region
  | vertex {p} (h : V p) : Hull V p
  | join {a b t} (ha : Hull V a) (hb : Hull V b)
      (lo : 0 < t) (hi : t < 1) : Hull V (mix t a b)

def Affine (f : Point → Rat) :=
  ∀ t a b, f (mix t a b) = (1-t)*f a + t*f b

def Avoids (V : Region) (f : Point → Rat) := ∀ p, Hull V p → f p ≠ 0

variable {A B C : Region} {f : Point → Rat}

theorem positive (af : Affine f) (h : ∀ a, A a → 0 < f a) :
    ∀ a, Hull A a → 0 < f a := by
  intro a ha
  induction ha with
  | vertex ha => exact h _ ha
  | @join a b t _ _ lo hi ia ib =>
    rw [af]
    have p := Rat.mul_pos (show 0 < 1-t by grind) ia
    have q := Rat.mul_pos lo ib
    grind

theorem witness (af : Affine f) {p} (hp : Hull A p) (pos : 0 < f p) :
    ∃ a, A a ∧ 0 < f a := by
  induction hp with
  | vertex ha => exact ⟨_, ha, pos⟩
  | @join a b t _ _ lo hi ia ib =>
    rw [af] at pos
    by_cases ha : 0 < f a
    · exact ia ha
    by_cases hb : 0 < f b
    · exact ib hb
    have p := Rat.mul_le_mul_of_nonneg_left (Rat.not_lt.mp ha) (show 0 ≤ 1-t by grind)
    have q := Rat.mul_le_mul_of_nonneg_left (Rat.not_lt.mp hb) (Rat.le_of_lt lo)
    grind

theorem transport (af : Affine f) (avoid : Avoids A f) {a} (ha : Hull A a)
    (pos : 0 < f a) : ∀ b, Hull A b → 0 < f b := by
  intro b hb
  apply Classical.byContradiction
  intro no
  have neg := Rat.lt_of_le_of_ne (Rat.not_lt.mp no) (avoid _ hb)
  have div : 0 < f a - f b := by grind
  let t := f a/(f a-f b)
  have lo : 0 < t := (Rat.lt_div_iff div).mpr (by grind)
  have hi : t < 1 := (Rat.div_lt_iff div).mpr (by grind)
  apply avoid _ (.join ha hb lo hi)
  rw [af]
  have := Rat.div_mul_cancel (a := f a) (Rat.ne_of_lt div).symm
  unfold t
  grind

theorem pair {F : Point → Point → Rat}
    (af : ∀ b, Affine (fun a => F a b)) (bf : ∀ a, Affine (F a))
    (av : ∀ b, B b → Avoids A (fun a => F a b))
    (bv : ∀ a, A a → Avoids B (F a))
    {p q} (hp : Hull A p) (hq : Hull B q) (pos : 0 < F p q) :
    ∀ a b, Hull A a → Hull B b → 0 < F a b := by
  obtain ⟨a₀, ha₀, pa⟩ := witness (af q) hp pos
  obtain ⟨b₀, hb₀, pb⟩ := witness (bf a₀) hq pa
  intro a b ha hb
  refine positive (af b) (fun x hx => ?_) a ha
  have px := transport (af b₀) (av _ hb₀) (.vertex ha₀) pb x (.vertex hx)
  exact transport (bf x) (bv x hx) (.vertex hb₀) px b hb

theorem triple {F : Point → Point → Point → Rat}
    (af : ∀ b c, Affine (fun a => F a b c))
    (bf : ∀ a c, Affine (fun b => F a b c))
    (cf : ∀ a b, Affine (F a b))
    (av : ∀ b c, B b → C c → Avoids A (fun a => F a b c))
    (bv : ∀ a c, A a → C c → Avoids B (fun b => F a b c))
    (cv : ∀ a b, A a → B b → Avoids C (F a b))
    {p q r} (hp : Hull A p) (hq : Hull B q) (hr : Hull C r) (pos : 0 < F p q r) :
    ∀ a b c, Hull A a → Hull B b → Hull C c → 0 < F a b c := by
  obtain ⟨a₀, ha₀, pa⟩ := witness (af q r) hp pos
  obtain ⟨b₀, hb₀, pb⟩ := witness (bf a₀ r) hq pa
  obtain ⟨c₀, hc₀, pc⟩ := witness (cf a₀ b₀) hr pb
  intro a b c ha hb hc
  refine positive (af b c) (fun x hx => ?_) a ha
  have px := transport (af b₀ c₀) (av _ _ hb₀ hc₀) (.vertex ha₀) pc x (.vertex hx)
  exact pair (fun z => bf x z) (cf x) (fun z hz => bv x z hx hz) (cv x · hx)
    (.vertex hb₀) (.vertex hc₀) px b c hb hc

def det (a b c : Point) :=
  (b.x-a.x)*(c.y-b.y) - (b.y-a.y)*(c.x-b.x)

def signed : Dir → Point → Point → Point → Rat
  | .cup, a, b, c => det a b c
  | .cap, a, b, c => -det a b c

private theorem first (d : Dir) (b c : Point) :
    Affine (fun a => signed d a b c) := by
  intro t a u
  cases d <;> simp only [signed, det, mix] <;> grind

private theorem second (d : Dir) (a c : Point) :
    Affine (fun b => signed d a b c) := by
  intro t b u
  cases d <;> simp only [signed, det, mix] <;> grind

private theorem third (d : Dir) (a b : Point) : Affine (signed d a b) := by
  intro t c u
  cases d <;> simp only [signed, det, mix] <;> grind

theorem turn_iff {a b c : Point} (ab : a.x < b.x) (bc : b.x < c.x) (d : Dir) :
    Turns d (slope a b) (slope b c) ↔ 0 < signed d a b c := by
  have l : 0 < b.x - a.x := by grind
  have r : 0 < c.x - b.x := by grind
  cases d with
  | cup =>
    simp only [Turns, slope, signed, det]
    rw [Rat.div_lt_iff l, Rat.mul_comm ((c.y-b.y)/(c.x-b.x)),
        ← Rat.mul_lt_mul_right r, Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_lt r).symm]
    grind
  | cap =>
    simp only [Turns, slope, signed, det]
    rw [Rat.div_lt_iff r, Rat.mul_comm ((b.y-a.y)/(b.x-a.x)),
        ← Rat.mul_lt_mul_right l, Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_lt l).symm]
    grind

def Horizontal (U V : Region) := ∀ a b, U a → V b → a.x < b.x

/-- Avoid the vertical through each vertex of the other marker in both
directions, and have at least one pair of correctly ordered descendants. -/
def VerticalTest (U V : Region) :=
  ∃ A B, U = Hull A ∧ V = Hull B ∧
    (∀ b, B b → Avoids A (fun a => b.x-a.x)) ∧
    (∀ a, A a → Avoids B (fun b => b.x-a.x)) ∧
    ∃ a b, U a ∧ V b ∧ a.x < b.x

theorem ordered {U V : Region} (h : VerticalTest U V) : Horizontal U V := by
  obtain ⟨A,B,rfl,rfl,av,bv,p,q,hp,hq,lt⟩ := h
  have e := pair (F := fun a b => b.x-a.x)
    (by intros b t a u; simp only [mix]; grind)
    (by intros a t b v; simp only [mix]; grind)
    av bv hp hq (by grind)
  intro a b ha hb
  have := e a b ha hb
  grind

/-- These tests freeze the two exterior vertices when checking one hull.
A single descendant triple establishes the desired sign. -/
def LineTest (U V W : Region) (d : Dir) :=
  ∃ A B C, U = Hull A ∧ V = Hull B ∧ W = Hull C ∧
    (∀ b c, B b → C c → Avoids A (fun a => signed d a b c)) ∧
    (∀ a c, A a → C c → Avoids B (fun b => signed d a b c)) ∧
    (∀ a b, A a → B b → Avoids C (signed d a b)) ∧
    ∃ p q r, U p ∧ V q ∧ W r ∧ Turns d (slope p q) (slope q r)

theorem angle {U V W : Region} {d : Dir} (uv : Horizontal U V) (vw : Horizontal V W)
    (h : LineTest U V W d) :
    ∀ a b c, U a → V b → W c → Turns d (slope a b) (slope b c) := by
  obtain ⟨A,B,C,rfl,rfl,rfl,av,bv,cv,p,q,r,hp,hq,hr,turn⟩ := h
  have pos := (turn_iff (uv _ _ hp hq) (vw _ _ hq hr) d).mp turn
  intro a b c ha hb hc
  apply (turn_iff (uv _ _ ha hb) (vw _ _ hb hc) d).mpr
  exact triple (first d) (second d) (third d) av bv cv hp hq hr pos a b c ha hb hc

def lower (a b : Point) (I : Band) := b.y - a.y - I.lo * (b.x - a.x)
def upper (a b : Point) (I : Band) := I.hi * (b.x - a.x) - (b.y - a.y)

private theorem interval_iff {a b : Point} (lt : a.x < b.x) (I : Band) :
    I.contains (slope a b) ↔ 0 < lower a b I ∧ 0 < upper a b I := by
  have e : 0 < b.x-a.x := by grind
  unfold Band.contains slope lower upper
  rw [Rat.lt_div_iff e, Rat.div_lt_iff e]
  grind

/-- One of a,b is the constant terminal point and the other the identity.
The two forbidden lines have slopes at the endpoints of I. -/
def BoundaryTest (V : Region) (a b : Point → Point) (I : Band) :=
  ∃ A, V = Hull A ∧ Avoids A (fun v => lower (a v) (b v) I) ∧
    Avoids A (fun v => upper (a v) (b v) I) ∧
    ∃ v, V v ∧ I.contains (slope (a v) (b v))

theorem interval {V : Region} {a b : Point → Point} {I : Band}
    (af : Affine (fun v => lower (a v) (b v) I))
    (bf : Affine (fun v => upper (a v) (b v) I))
    (lt : ∀ v, V v → (a v).x < (b v).x)
    (h : BoundaryTest V a b I) :
    ∀ v, V v → I.contains (slope (a v) (b v)) := by
  obtain ⟨A,rfl,lo,hi,p,hp,inBand⟩ := h
  obtain ⟨l,r⟩ := (interval_iff (lt _ hp) I).mp inBand
  intro v hv
  exact (interval_iff (lt _ hv) I).mpr
    ⟨transport af lo hp l v hv, transport bf hi hp r v hv⟩

end Plane

open Plane

namespace Trace
variable {n : Nat} (p : Product n)

def middle (u v w : Fin n) := p.own v (max (p.node u v) (p.node v w))

end Trace

end Erdos838.Extraction
