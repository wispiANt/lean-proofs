module

public import Std

/-!
Finite geometric part of the marked product argument. Number the retained words in
lexicographic order and the copies in **increasing** slope order. All costs are
natural numbers (a common scaling of rational charges is allowed).
-/

@[expose] public section
namespace Erdos838.Geometry

structure Point where
  x : Rat
  y : Rat

def slope (p q : Point) := (q.y - p.y) / (q.x - p.x)

inductive Dir where
  | cup
  | cap

def Turns : Dir → Rat → Rat → Prop
  | .cup, a, b => a < b
  | .cap, a, b => b < a

def Follows : Dir → Nat → Nat → Prop
  | .cup, a, b => a < b
  | .cap, a, b => b < a

structure Band where
  lo : Rat
  hi : Rat

def Band.contains (I : Band) (s : Rat) := I.lo < s ∧ s < I.hi

abbrev Region := Point → Prop

/-- At the middle word, identify the two exterior children by their nodes
and child indices. The region at that word's chosen child is also recorded.
The type sign is indexed by the three projected letters. -/
structure Product (n : Nat) where
  copies : Nat
  size : Nat → Nat
  point : Fin n → Point
  letter : Fin n → Nat → Nat
  sign : Nat → Nat → Nat → Nat → Dir
  node : Fin n → Fin n → Nat
  owner : Nat → Nat
  child : Fin n → Nat → Nat
  marker : Fin n → Nat → Nat → Region
  band : Fin n → Nat → Band

variable {n : Nat}

namespace Product
variable (p : Product n)
def copy (u v : Fin n) := p.owner (p.node u v)
def own (v : Fin n) (t : Nat) := p.marker v t (p.child v t)
def left (u v : Fin n) := p.marker v (p.node u v) (p.child u (p.node u v))
def right (v w : Fin n) := p.marker v (p.node v w) (p.child w (p.node v w))
def edge (u v : Fin n) := slope (p.point u) (p.point v)
def orientation (u v w : Fin n) :=
  let r := p.copy u v
  p.sign r (p.letter u r) (p.letter v r) (p.letter w r)

/-- Test over whole markers. When the nodes differ the middle child
is taken at the later decision, with the earlier sibling stored. -/
def Test (u v w : Fin n) :=
  ∀ a b c, p.left u v a →
    p.own v (max (p.node u v) (p.node v w)) b → p.right v w c →
    Turns (p.orientation u v w) (slope a b) (slope b c)

/-- Trace obligations after restricting a play to the retained words.
They need only be imposed at first differences. -/
structure Valid : Prop where
  bounded : ∀ u v, u < v → p.copy u v < p.copies
  ordered : ∀ u v, u < v → p.letter u (p.copy u v) < p.letter v (p.copy u v)
  within : ∀ v r, r < p.copies → p.letter v r < p.size r
  horizontal : ∀ u v, u < v → ∀ a b, p.left u v a → p.own v (p.node u v) b → a.x < b.x
  left_mem : ∀ u v, u < v → p.left u v (p.point u)
  right_mem : ∀ u v, u < v → p.right u v (p.point v)
  stayRight : ∀ u v, u < v → p.own v (p.node u v) (p.point v)
  stayLeft : ∀ u v, u < v → p.own u (p.node u v) (p.point u)
  incoming : ∀ u v, u < v → ∀ a, p.left u v a →
    (p.band v (p.copy u v)).contains (slope a (p.point v))
  outgoing : ∀ u v, u < v → ∀ b, p.right u v b →
    (p.band u (p.copy u v)).contains (slope (p.point u) b)
  disjoint : ∀ v r s, r < s → s < p.copies → (p.band v r).hi < (p.band v s).lo
  localTest : ∀ u v w, u < v → v < w → p.copy u v = p.copy v w → p.Test u v w

variable {p}

theorem Valid.horizontalOrder (h : p.Valid) {u v} (uv : u < v) :
    (p.point u).x < (p.point v).x :=
  h.horizontal u v uv _ _ (h.left_mem u v uv) (h.stayRight u v uv)

theorem Valid.same (h : p.Valid) {u v w} (uv : u < v) (vw : v < w)
    (eq : p.copy u v = p.copy v w) :
    Turns (p.orientation u v w) (p.edge u v) (p.edge v w) := by
  apply h.localTest u v w uv vw eq _ _ _ (h.left_mem u v uv) _ (h.right_mem v w vw)
  rcases Nat.le_total (p.node u v) (p.node v w) with le | le
  · rw [Nat.max_eq_right le]
    exact h.stayLeft v w vw
  · rw [Nat.max_eq_left le]
    exact h.stayRight u v uv

theorem Valid.cross (h : p.Valid) {u v w} (uv : u < v) (vw : v < w) :
    (p.copy u v < p.copy v w → p.edge u v < p.edge v w) ∧
    (p.copy v w < p.copy u v → p.edge v w < p.edge u v) := by
  have a := h.incoming u v uv _ (h.left_mem u v uv)
  have b := h.outgoing v w vw _ (h.right_mem v w vw)
  unfold edge
  unfold Band.contains at a b
  constructor
  · intro lt
    have := h.disjoint v _ _ lt (h.bounded v w vw)
    grind
  · intro lt
    have := h.disjoint v _ _ lt (h.bounded u v uv)
    grind

theorem Valid.generalPosition (h : p.Valid) {u v w} (uv : u < v) (vw : v < w) :
    p.edge u v ≠ p.edge v w := by
  rcases Nat.lt_trichotomy (p.copy u v) (p.copy v w) with lt | eq | gt
  · exact Rat.ne_of_lt ((h.cross uv vw).1 lt)
  · have t := h.same uv vw eq
    cases e : p.orientation u v w <;> simp_all only [Turns]
    · exact Rat.ne_of_lt t
    · exact (Rat.ne_of_lt t).symm
  · exact (Rat.ne_of_lt ((h.cross uv vw).2 gt)).symm

theorem Valid.project (h : p.Valid) {u v w} (uv : u < v) (vw : v < w)
    {d} (turn : Turns d (p.edge u v) (p.edge v w)) :
    Follows d (p.copy u v) (p.copy v w) ∨
      (p.copy u v = p.copy v w ∧ p.orientation u v w = d) := by
  rcases Nat.lt_trichotomy (p.copy u v) (p.copy v w) with lt | eq | gt
  · have := (h.cross uv vw).1 lt
    cases d
    · exact .inl lt
    · unfold Turns at turn
      grind
  · refine .inr ⟨eq, ?_⟩
    have t := h.same uv vw eq
    cases e : p.orientation u v w <;> cases d <;> simp_all only [Turns] <;> grind
  · have := (h.cross uv vw).2 gt
    cases d
    · unfold Turns at turn
      grind
    · exact .inl gt
end Product

/-- The sum over ranks strictly below r. -/
def subtotal (budget : Nat → Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => subtotal budget r + budget r

theorem subtotal_mono {b : Nat → Nat} {i j : Nat} (le : i ≤ j) :
    subtotal b i ≤ subtotal b j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

def prior (b : Nat → Nat) (m : Nat) : Dir → Nat → Nat
  | .cup, r => subtotal b r
  | .cap, r => subtotal b m - subtotal b (r+1)

theorem prior_le {b : Nat → Nat} {m r : Nat} (d : Dir) (lt : r < m) :
    prior b m d r + b r ≤ subtotal b m := by
  have le : subtotal b (r+1) ≤ subtotal b m := subtotal_mono lt
  cases d <;> simp only [prior, subtotal] at * <;> omega

theorem prior_step {b : Nat → Nat} {m r s : Nat} {d : Dir}
    (lt : r < m) (step : Follows d r s) :
    prior b m d r + b r ≤ prior b m d s := by
  cases d with
  | cup => exact subtotal_mono (b := b) (i := r+1) step
  | cap =>
    have le : subtotal b (r+1) ≤ subtotal b m := subtotal_mono lt
    have le' : subtotal b (s+1) ≤ subtotal b r := subtotal_mono step
    simp only [prior, subtotal] at *
    omega

namespace Product
variable (p : Product n) (charge : Nat → Nat → Nat → Nat)

def cost (u v : Fin n) :=
  let r := p.copy u v
  charge r (p.letter u r) (p.letter v r)

/-- A chain with a last edge, accumulated cost, and fixed direction. -/
inductive Chain (d : Dir) : Fin n → Fin n → Nat → Prop
  | start {u v} (uv : u < v) : Chain d u v (p.cost charge u v)
  | next {u v w c} (prev : Chain d u v c) (vw : v < w)
      (turn : Turns d (p.edge u v) (p.edge v w)) :
      Chain d v w (c + p.cost charge v w)

/-- A chain in the signed type alone. -/
inductive Run (d : Dir) (r : Nat) : Nat → Nat → Nat → Prop
  | start {a b} (ab : a < b) (hb : b < p.size r) : Run d r a b (charge r a b)
  | next {a b c k} (prev : Run d r a b k) (bc : b < c) (hc : c < p.size r)
      (turn : p.sign r a b c = d) : Run d r b c (k + charge r b c)

def Bounds (d : Dir) (budget : Nat → Nat) :=
  ∀ r, r < p.copies → ∀ a b k, p.Run charge d r a b k → k ≤ budget r

variable {p charge} {d : Dir} {budget : Nat → Nat}

theorem Chain.increasing {u v c} (ch : p.Chain charge d u v c) : u < v := by
  cases ch with
  | start h => exact h
  | next _ h _ => exact h

/-- The terminal run projects to a type chain. All earlier runs together
fit in the budget strictly preceding its copy in the directed order. -/
theorem Chain.lastRun (valid : p.Valid) (bounds : p.Bounds charge d budget)
    {u v c} (ch : p.Chain charge d u v c) :
    ∃ k, p.Run charge d (p.copy u v) (p.letter u (p.copy u v)) (p.letter v (p.copy u v)) k ∧
      c ≤ prior budget p.copies d (p.copy u v) + k := by
  induction ch with
  | start uv =>
    exact ⟨_, .start (valid.ordered _ _ uv) (valid.within _ _ (valid.bounded _ _ uv)), Nat.le_add_left _ _⟩
  | @next u v w c prev vw turn ih =>
    obtain ⟨k, run, le⟩ := ih
    have uv := prev.increasing
    have lt := valid.bounded _ _ uv
    have letters := valid.ordered _ _ vw
    have size := valid.within w _ (valid.bounded _ _ vw)
    rcases valid.project uv vw turn with step | ⟨eq, sign⟩
    · have k_le := bounds _ lt _ _ _ run
      have earlier := prior_step (b := budget) lt step
      refine ⟨p.cost charge v w, .start letters size, ?_⟩
      omega
    · unfold orientation at sign
      dsimp only at sign
      rw [eq] at run le sign
      refine ⟨k + p.cost charge v w, .next run letters size sign, ?_⟩
      omega

theorem Chain.bound (valid : p.Valid) (bounds : p.Bounds charge d budget)
    {u v c} (ch : p.Chain charge d u v c) :
    c ≤ subtotal budget p.copies := by
  obtain ⟨k, run, le⟩ := ch.lastRun valid bounds
  have lt := valid.bounded _ _ ch.increasing
  have := bounds _ lt _ _ _ run
  have := prior_le (b := budget) d lt
  omega

end Product

/-! Common-datum extraction. State may include a refined address and all stored
markers. Datum may encode a nonempty set of next data or a terminal point with
all group intervals. Each slot has a designated possible splitting copy, which
may be passive on the actual branch. -/

namespace Product
variable (p : Product n)

def After (d : Dir) : Fin n → Fin n → List (Fin n) → Prop
  | _, _, [] => True
  | u, v, w :: xs => v < w ∧ Turns d (p.edge u v) (p.edge v w) ∧ After d v w xs

def Good (d : Dir) (u : Fin n) : List (Fin n) → Prop
  | [] => True
  | v :: xs => u < v ∧ p.After d u v xs

def total (f : Fin n → Fin n → Nat) : Fin n → List (Fin n) → Nat
  | _, [] => 0
  | u, v :: xs => f u v + total f v xs

variable {p} {charge : Nat → Nat → Nat → Nat} {d : Dir} {budget : Nat → Nat}

theorem Chain.extend (valid : p.Valid) (bounds : p.Bounds charge d budget)
    {u v c} (ch : p.Chain charge d u v c) (xs : List (Fin n)) (ok : p.After d u v xs) :
    c + total (p.cost charge) v xs ≤ subtotal budget p.copies := by
  induction xs generalizing u v c with
  | nil => exact ch.bound valid bounds
  | cons w xs ih =>
    obtain ⟨lt, turn, rest⟩ := ok
    rw [total, ← Nat.add_assoc]
    exact ih (.next ch lt turn) rest

theorem Good.bound (valid : p.Valid) (bounds : p.Bounds charge d budget)
    {u xs} (ok : p.Good d u xs) :
    total (p.cost charge) u xs ≤ subtotal budget p.copies := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons v xs =>
    obtain ⟨lt, rest⟩ := ok
    exact Chain.extend valid bounds (.start lt) xs rest

/-- Completion labels depend on the current word and the separating stage.
Positive stage digits distinguish all extensions from stopping. -/
structure Code (p : Product n) (charge : Nat → Nat → Nat → Nat) where
  header : Nat
  stage : Fin n → Fin n → Nat
  width : Nat → Nat
  index : Fin n → Fin n → Nat
  pos : ∀ u v, u < v → 0 < stage u v
  fits : ∀ u v, u < v → stage u v < 2^header
  small : ∀ u v, u < v → index u v < 2^width (stage u v)
  unique : ∀ u v w, u < v → u < w → stage u v = stage u w → index u v = index u w → v = w
  pays : ∀ u v, u < v → header + width (stage u v) ≤ p.cost charge u v

private theorem pack_lt {a m b k : Nat} (ha : a < m) (hb : b < k) :
    a + m*b < m*k := by
  have le := Nat.mul_le_mul_left m (show b+1 ≤ k from hb)
  rw [Nat.mul_succ] at le
  omega

private theorem unpack {a m b c e : Nat} (ha : a < m) (hc : c < m)
    (eq : a + m*b = c + m*e) : a = c ∧ b = e := by
  have rem := congrArg (· % m) eq
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hc] at rem
  refine ⟨rem, Nat.eq_of_mul_eq_mul_left (show 0 < m by omega) ?_⟩
  omega

namespace Code
variable (e : p.Code charge)

def encode : Fin n → List (Fin n) → Nat
  | _, [] => 0
  | u, v :: xs => e.stage u v + 2^e.header *
      (e.index u v + 2^e.width (e.stage u v) * encode v xs)

theorem encode_lt {u xs} (ok : p.Good d u xs) :
    e.encode u xs < 2^total (p.cost charge) u xs := by
  induction xs generalizing u with
  | nil => simp [encode, total]
  | cons v xs ih =>
    obtain ⟨lt, rest⟩ := ok
    have next : p.Good d v xs := by
      cases xs with
      | nil => trivial
      | cons w ws => exact ⟨rest.1, rest.2.2⟩
    have h := pack_lt (e.fits u v lt) (pack_lt (e.small u v lt) (ih next))
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.add_assoc] at h
    exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right (e.pays u v lt) _))

theorem injective {u xs ys} (a : p.Good d u xs) (b : p.Good d u ys)
    (same : e.encode u xs = e.encode u ys) : xs = ys := by
  induction xs generalizing u ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons w ws =>
      have := e.pos u w b.1
      rw [encode, encode] at same
      omega
  | cons v vs ih =>
    cases ys with
    | nil =>
      have := e.pos u v a.1
      rw [encode, encode] at same
      omega
    | cons w ws =>
      obtain ⟨lt, rest⟩ := a
      obtain ⟨lt', rest'⟩ := b
      obtain ⟨stage, rem⟩ := unpack (e.fits u v lt) (e.fits u w lt') same
      have small := e.small u v lt
      rw [stage] at small rem
      obtain ⟨idx, tail⟩ := unpack small (e.small u w lt') rem
      have eq := e.unique u v w lt lt' stage idx
      subst w
      have next {zs} (h : p.After d u v zs) : p.Good d v zs := by
        cases zs with
        | nil => trivial
        | cons w ws => exact ⟨h.1, h.2.2⟩
      exact congrArg (v :: ·) (ih (next rest) (next rest') tail)

private theorem length_bound {xs ys : List Nat} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨absent, nodup⟩ := List.nodup_cons.mp nd
    have mem : x ∈ ys := sub (by simp)
    have small : xs ⊆ ys.erase x := by
      intro y hy
      have ne : y ≠ x := by rintro rfl; contradiction
      rw [List.mem_erase_of_ne ne]
      exact sub (List.mem_cons_of_mem _ hy)
    have h := ih nodup small
    rw [List.length_erase_of_mem mem] at h
    have pos := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

include e in
/-- Any duplicate-free family of nonempty directed chains, including
singletons. The leading factor n pays for the starting word. -/
theorem count (valid : p.Valid) (bounds : p.Bounds charge d budget)
    (family : List (Fin n × List (Fin n))) (nd : family.Nodup)
    (all : ∀ z ∈ family, p.Good d z.1 z.2) :
    family.length ≤ n * 2^subtotal budget p.copies := by
  let f (z : Fin n × List (Fin n)) := z.1.val + n * e.encode z.1 z.2
  have unique : (family.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    rintro ⟨u, xs⟩ ⟨v, ys⟩ a b ne eq
    obtain ⟨uv, tail⟩ := unpack u.isLt v.isLt eq
    have := Fin.ext uv
    subst v
    have same : xs = ys := e.injective (all (u,xs) a) (all (u,ys) b) tail
    exact ne (by rw [same])
  have sub : family.map f ⊆ List.range (n * 2^subtotal budget p.copies) := by
    intro k hk
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hk
    apply List.mem_range.mpr
    exact pack_lt z.1.isLt (Nat.lt_of_lt_of_le (e.encode_lt (all _ hz))
      (Nat.pow_le_pow_right (by decide) ((all _ hz).bound valid bounds)))
  simpa using length_bound unique sub

include e in
theorem upper (valid : p.Valid) {a b : Nat → Nat}
    (cup : p.Bounds charge .cup a) (cap : p.Bounds charge .cap b)
    (cups caps : List (Fin n × List (Fin n))) (du : cups.Nodup) (da : caps.Nodup)
    (gu : ∀ z ∈ cups, p.Good .cup z.1 z.2) (ga : ∀ z ∈ caps, p.Good .cap z.1 z.2) :
    cups.length * caps.length ≤ n * n * 2^(subtotal a p.copies + subtotal b p.copies) := by
  rw [Nat.pow_add, Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul (e.count valid cup cups du gu) (e.count valid cap caps da ga)

end Code
end Product

end Erdos838.Geometry
