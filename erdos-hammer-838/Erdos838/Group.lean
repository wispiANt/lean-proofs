module

public import Std

@[expose] public section
namespace Erdos838.Group

/-! ### Padding geometry -/

def width (r A : Nat) := (2*r+1)*A
def bound (r A : Nat) := 3 + 4*width r A

structure Marks where
  pivot : Nat
  left : Nat
  right : Nat

namespace Marks
variable (m : Marks)

def rank (x : Nat) : Nat :=
  (if m.pivot < x then 1 else 0) + (if m.left < x then 1 else 0) +
    (if m.right < x then 1 else 0)

def marked (x : Nat) : Prop := x = m.pivot ∨ x = m.left ∨ x = m.right

instance (x : Nat) : Decidable (m.marked x) := by unfold marked; infer_instance

theorem rank_le (x : Nat) : m.rank x ≤ 3 := by
  unfold rank
  split <;> split <;> split <;> omega

private theorem bit_mono {x y : Nat} (h : x < y) (a : Nat) :
    (if a < x then 1 else 0 : Nat) ≤ (if a < y then 1 else 0) := by
  split <;> split <;> omega

theorem rank_mono {x y : Nat} (h : x < y) : m.rank x ≤ m.rank y := by
  exact Nat.add_le_add (Nat.add_le_add (bit_mono h _) (bit_mono h _)) (bit_mono h _)

theorem rank_strict {x y : Nat} (h : x < y) (hx : m.marked x) :
    m.rank x < m.rank y := by
  have p := bit_mono h m.pivot
  have l := bit_mono h m.left
  have r := bit_mono h m.right
  unfold rank
  rcases hx with rfl | rfl | rfl <;> simp only [Nat.lt_irrefl, ↓reduceIte, h] at * <;> omega

theorem marked_rank {x : Nat} (hx : m.marked x) : m.rank x < 3 :=
  Nat.lt_of_lt_of_le (m.rank_strict (Nat.lt_succ_self x) hx) (m.rank_le _)

def slot (W x z : Nat) := m.rank x * (W+1) + if m.marked x then W else z

private theorem separate {a b W u v : Nat} (h : a < b) (hu : u ≤ W) :
    a * (W+1) + u < b * (W+1) + v := by
  have hmul := Nat.mul_le_mul_right (W+1) (show a+1 ≤ b from h)
  rw [Nat.succ_mul] at hmul
  omega

theorem slot_lt {W x z : Nat} (hz : z < W) : m.slot W x z < 3+4*W := by
  unfold slot
  split
  next hx =>
    have h := Nat.mul_le_mul_right (W+1) (show m.rank x ≤ 2 by have := m.marked_rank hx; omega)
    omega
  next =>
    have h := Nat.mul_le_mul_right (W+1) (m.rank_le x)
    omega

theorem ordered {W x y u v : Nat} (hu : u < W) (h : x < y)
    (sep : m.marked x ∨ m.marked y ∨ u < v) :
    m.slot W x u < m.slot W y v := by
  unfold slot
  by_cases hr : m.rank x < m.rank y
  · exact separate hr (by split <;> omega)
  have eq := Nat.le_antisymm (m.rank_mono h) (Nat.le_of_not_lt hr)
  have free : ¬m.marked x := fun hx => hr (m.rank_strict h hx)
  rw [eq, if_neg free]
  split
  · omega
  next hy => exact Nat.add_lt_add_left ((sep.resolve_left free).resolve_left hy) _

theorem slot_eq {W x y u v : Nat} (hu : u < W) (hv : v < W)
    (he : m.slot W x u = m.slot W y v) : x = y ∨ u = v := by
  by_cases e : x = y
  · exact Or.inl e
  have free : ¬m.marked x := by
    intro hx
    rcases Nat.lt_or_gt_of_ne e with h | h
    · exact Nat.ne_of_lt (m.ordered hu h (.inl hx)) he
    exact Nat.ne_of_lt (m.ordered hv h (.inr (.inl hx))) he.symm
  have free' : ¬m.marked y := by
    intro hy
    rcases Nat.lt_or_gt_of_ne e with h | h
    · exact Nat.ne_of_lt (m.ordered hu h (.inr (.inl hy))) he
    exact Nat.ne_of_lt (m.ordered hv h (.inl hy)) he.symm
  unfold slot at he
  rw [if_neg free, if_neg free'] at he
  rcases Nat.lt_trichotomy (m.rank x) (m.rank y) with lt | eq | gt
  · exact (Nat.ne_of_lt (separate lt (Nat.le_of_lt hu)) he).elim
  · rw [eq] at he
    exact .inr (Nat.add_left_cancel he)
  exact (Nat.ne_of_lt (separate gt (Nat.le_of_lt hv)) he.symm).elim

end Marks

variable {r A : Nat}

structure Word (A : Nat) where
  n : Nat
  p : Nat
  hp : p < n
  color : Nat → Fin A
  alt : Fin A

structure Layout (A r : Nat) where
  w : Word A
  a : Nat
  b : Nat

namespace Layout
variable (d : Layout A r)

def m : Marks := ⟨d.w.p, d.a, d.b⟩

def offset (x k : Nat) := k*A + (d.w.color x).val

theorem offset_lt {k : Nat} (x : Nat) (hk : k ≤ 2*r) :
    d.offset x k < width r A := by
  have h := Nat.mul_le_mul_right A (show k+1 ≤ 2*r+1 by omega)
  rw [Nat.succ_mul] at h
  unfold offset width
  have := (d.w.color x).isLt
  omega

theorem offset_inc (x y : Nat) {k l : Nat} (hk : k < l) :
    d.offset x k < d.offset y l := by
  have h := Nat.mul_le_mul_right A (show k+1 ≤ l from hk)
  rw [Nat.succ_mul] at h
  unfold offset
  have := (d.w.color x).isLt
  omega

def place (x k : Nat) := d.m.slot (width r A) x (d.offset x k)
def collapse (x : Nat) := d.place x r

theorem place_lt (x : Nat) {k : Nat} (hk : k ≤ 2*r) :
    d.place x k < bound r A := d.m.slot_lt (d.offset_lt x hk)

theorem collapse_lt (x : Nat) : d.collapse x < bound r A := d.place_lt x (by omega)

theorem place_color {x y k l : Nat} (hk : k ≤ 2*r) (hl : l ≤ 2*r)
    (he : d.place x k = d.place y l) : d.w.color x = d.w.color y := by
  rcases d.m.slot_eq (d.offset_lt x hk) (d.offset_lt y hl) he with e | e
  · rw [e]
  rcases Nat.lt_trichotomy k l with h | h | h
  · exact (Nat.ne_of_lt (d.offset_inc x y h) e).elim
  · subst l
    exact Fin.ext (Nat.add_left_cancel e)
  exact (Nat.ne_of_lt (d.offset_inc y x h) e.symm).elim

theorem place_inc {x y k l : Nat} (hk : k ≤ 2*r) (h : x < y) (kl : k < l) :
    d.place x k < d.place y l :=
  d.m.ordered (d.offset_lt _ hk) h (.inr (.inr (d.offset_inc x y kl)))

theorem color_exists : ∃ c : Nat → Fin A, ∀ x k, k ≤ 2*r →
    c (d.place x k) = d.w.color x := by
  classical
  let R := fun j x => ∃ k, k ≤ 2*r ∧ d.place x k = j
  refine ⟨fun j => if h : ∃ x, R j x then d.w.color h.choose else d.w.alt, ?_⟩
  intro x k hk
  have h : ∃ y, R (d.place x k) y := ⟨x, k, hk, rfl⟩
  dsimp only
  rw [dif_pos h]
  obtain ⟨l, hl, e⟩ := h.choose_spec
  exact d.place_color hl hk e

end Layout

def rel (x y : Nat) := if x < y then Ordering.lt else if x = y then .eq else .gt

theorem Layout.pinned (d : Layout A r) {i : Nat} (hi : d.m.marked i) (x : Nat)
    {k : Nat} (hk : k ≤ 2*r) : rel (d.place x k) (d.collapse i) = rel x i := by
  unfold rel
  rcases Nat.lt_trichotomy x i with lt | eq | gt
  · have h : d.place x k < d.collapse i :=
      d.m.ordered (d.offset_lt _ hk) lt (.inr (.inl hi))
    simp [lt, h]
  · subst x
    have e : d.place i k = d.collapse i := by simp [Layout.collapse, Layout.place, Marks.slot, hi]
    simp [e]
  have h : d.collapse i < d.place x k :=
    d.m.ordered (d.offset_lt _ (by omega)) gt (.inl hi)
  simp [Nat.not_lt_of_ge (Nat.le_of_lt gt), Nat.not_lt_of_ge (Nat.le_of_lt h), Ne.symm (Nat.ne_of_lt gt), Ne.symm (Nat.ne_of_lt h)]

end Erdos838.Group

namespace Erdos838.Group

/-! ### Coefficients and formal sums -/

class Laws (V : Type) [Zero V] [Add V] [Sub V] : Prop where
  assoc : ∀ x y z : V, (x+y)+z = x+(y+z)
  comm : ∀ x y : V, x+y = y+x
  zero : ∀ x : V, x+0 = x
  undo : ∀ x y : V, x-y+y = x
  cancel : ∀ x y z : V, x+z = y+z → x = y

variable {V D L : Type} [Zero V] [Add V] [Sub V] [Laws V] {A r : Nat}

private theorem swap (x y z w : V) : (x+y)+(z+w) = (x+z)+(y+w) := by
  rw [Laws.assoc, ← Laws.assoc y, Laws.comm y z, Laws.assoc z, Laws.assoc]

private theorem difference (x y z w : V) : (x+y)-(z+w) = (x-z)+(y-w) := by
  apply Laws.cancel _ _ (z+w)
  rw [Laws.undo, swap, Laws.undo, Laws.undo]

private theorem replace (a b c d : V) (h : a+b = d+c) : a+(b-c) = d := by
  apply Laws.cancel _ _ c
  rw [Laws.assoc, Laws.undo, h]

/-- The datum D includes the scheme, its local pattern and its multiplier.
The two Bool choices specify the compared words. Labels for common names
may occur at the pivot. -/
structure Table (A : Nat) (D L V : Type) where
  arity : D → Nat
  allowed : D → Fin A → Fin A → List (Fin A × Ordering) → Prop
  anchor : D → Bool → L → V
  entry : D → Bool → L → Nat → V

def pattern (w : Word A) (j : Nat → Nat) (n : Nat) :=
  (List.range n).map fun t => (w.color (j t), rel (j t) w.p)

def Strict (j : Nat → Nat) (n : Nat) :=
  ∀ u v, u < v → v < n → j u < j v

structure Good (t : Table A D L V) (r : Nat) (w : Word A)
    (d : D) (j : Nat → Nat) : Prop where
  small : t.arity d ≤ r
  fits : ∀ k, k < t.arity d → j k < w.n
  strict : Strict j (t.arity d)
  available : t.allowed d (w.color w.p) w.alt (pattern w j (t.arity d))

inductive Expr (D : Type)
  | atom (d : D) (j : Nat → Nat)
  | add (x y : Expr D)
  | sub (x y : Expr D)

namespace Expr

def Legal (t : Table A D L V) (r : Nat) (w : Word A) : Expr D → Prop
  | .atom d j => Good t r w d j
  | .add x y | .sub x y => Legal t r w x ∧ Legal t r w y

def gate (f : Nat → Bool) (i : Nat) (v : V) := if f i then v else 0

/-- A mask asks for the total on a set of positions, with side and label
fixed. This allows collapse by fibres without imposing injectivity. -/
def part (t : Table A D L V) (p : Nat) (s : Bool) (l : L) (f : Nat → Bool)
    (d : D) (j : Nat → Nat) : Nat → V
  | 0 => gate f p (t.anchor d s l)
  | k+1 => part t p s l f d j k + gate f (j k) (t.entry d s l k)

def read (t : Table A D L V) (p : Nat) (s : Bool) (l : L) (f : Nat → Bool) :
    Expr D → V
  | .atom d j => part t p s l f d j (t.arity d)
  | .add x y => read t p s l f x + read t p s l f y
  | .sub x y => read t p s l f x - read t p s l f y

variable (t : Table A D L V) (p : Nat) (s : Bool) (l : L) (f : Nat → Bool)

/-- Exchange one role while leaving the other summands unchanged in
pairs. No order assumptions on the intermediate expression. -/
theorem exchange (d : D) (j₁ j₂ j₃ j₄ : Nat → Nat)
    (pairs : ∀ u, (j₁ u = j₃ u ∧ j₂ u = j₄ u) ∨ (j₁ u = j₄ u ∧ j₂ u = j₃ u)) :
    read t p s l f (.atom d j₁) + read t p s l f (.atom d j₂) =
    read t p s l f (.atom d j₃) + read t p s l f (.atom d j₄) := by
  simp only [read]
  generalize t.arity d = n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [part]
    rw [swap, ih, swap (part _ _ _ _ _ _ j₃ _) (gate f (j₃ n) _)]
    rcases pairs n with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a, b]
    rw [a, b, Laws.comm (gate f (j₄ n) _)]

end Expr

/-! ### Legalizing the collapsed occurrence -/

def layer (r focus : Nat) (middle : Bool) (u : Nat) :=
  if u < focus then u else if u = focus ∧ middle then r else r+1+u

theorem layer_small (r k u : Nat) (b : Bool) (hu : u < r) : layer r k b u ≤ 2*r := by
  unfold layer
  repeat' first | split | omega

theorem layer_strict (r k u v : Nat) (b : Bool) (h : u < v) (hv : v < r) :
    layer r k b u < layer r k b v := by
  unfold layer
  repeat' first | split | omega

namespace Layout
variable (z : Layout A r)

/-- The legal placement for a signed correction. The index k names
a role, not a position. -/
def atLayer (j : Nat → Nat) (k : Nat) (b : Bool) (u : Nat) :=
  z.place (j u) (layer r k b u)

/-- The first k roles have been replaced formally. This tuple may have
collisions or reversals. -/
def mix (j : Nat → Nat) (k : Nat) (u : Nat) :=
  if u < k then z.collapse (j u) else z.place (j u) (r+1+u)

def repair (d : D) (j : Nat → Nat) : Nat → Expr D
  | 0 => .atom d (z.atLayer j 0 false)
  | k+1 => .add (repair d j k)
      (.sub (.atom d (z.atLayer j k true)) (.atom d (z.atLayer j k false)))

def padded (c : Nat → Fin A) : Word A :=
  ⟨bound r A, z.collapse z.w.p, z.collapse_lt _, c, z.w.alt⟩

omit [Zero V] [Add V] [Sub V] [Laws V] in
theorem legal_layer (c : Nat → Fin A) (hc : ∀ x k, k ≤ 2*r →
      c (z.place x k) = z.w.color x)
    {t : Table A D L V} {d : D} {j : Nat → Nat} (good : Good t r z.w d j)
    (k : Nat) (b : Bool) : Good t r (z.padded c) d (z.atLayer j k b) := by
  have small := good.small
  have hmark : z.m.marked z.w.p := .inl rfl
  refine ⟨small, ?_, ?_, ?_⟩
  · intro u hu
    exact z.place_lt _ (layer_small _ _ _ _ (by omega))
  · intro u v h hv
    exact z.place_inc (layer_small _ _ _ _ (by omega)) (good.strict u v h hv)
      (layer_strict _ _ _ _ _ h (by omega))
  have hp : pattern (z.padded c) (z.atLayer j k b) (t.arity d) =
      pattern z.w j (t.arity d) := by
    apply List.map_congr_left
    intro u hu
    have hu' := List.mem_range.mp hu
    have e := layer_small r k u b (by omega)
    change (c (z.place (j u) (layer r k b u)),
      rel (z.place (j u) (layer r k b u)) (z.collapse z.w.p)) = _
    rw [hc _ _ e, z.pinned hmark _ e]
  rw [hp]
  change t.allowed d (c (z.place z.w.p r)) z.w.alt _
  rw [hc _ _ (by omega)]
  exact good.available

omit [Zero V] [Add V] [Sub V] [Laws V] in
theorem legal_repair (c : Nat → Fin A) (hc : ∀ x k, k ≤ 2*r →
      c (z.place x k) = z.w.color x)
    {t : Table A D L V} {d : D} {j : Nat → Nat} (good : Good t r z.w d j)
    (k : Nat) : Expr.Legal t r (z.padded c) (z.repair d j k) := by
  induction k with
  | zero => exact z.legal_layer c hc good 0 false
  | succ k ih =>
    exact ⟨ih, z.legal_layer c hc good k true, z.legal_layer c hc good k false⟩

open Expr

theorem repair_eq (t : Table A D L V) (p : Nat) (s : Bool) (l : L) (f : Nat → Bool)
    (d : D) (j : Nat → Nat) (k : Nat) :
    read t p s l f (z.repair d j k) = read t p s l f (.atom d (z.mix j k)) := by
  induction k with
  | zero =>
    have e : z.atLayer j 0 false = z.mix j 0 := by
      funext u
      simp [atLayer, layer, mix]
    rw [repair, e]
  | succ k ih =>
    rw [repair]
    change Expr.read t p s l f (z.repair d j k) + (Expr.read t p s l f (.atom d (z.atLayer j k true)) - Expr.read t p s l f (.atom d (z.atLayer j k false))) = _
    rw [ih]
    apply replace
    apply exchange
    intro u
    rcases Nat.lt_trichotomy u k with h | h | h
    · left
      simp [mix, atLayer, layer, h, Nat.lt_succ_of_lt h]
    · subst u
      right
      simp [mix, atLayer, layer, collapse]
    left
    have hn : ¬u < k := by omega
    have hn' : ¬u < k+1 := by omega
    have ne : u ≠ k := by omega
    simp [mix, atLayer, layer, hn, hn', ne]

end Layout
end Erdos838.Group

namespace Erdos838.Group
variable {V D L : Type} [Zero V] [Add V] [Sub V] [Laws V] {A r : Nat}

namespace Layout
variable (z : Layout A r) (t : Table A D L V)

def compress : Expr D → Expr D
  | .atom d j => z.repair d j (t.arity d)
  | .add x y => .add (compress x) (compress y)
  | .sub x y => .sub (compress x) (compress y)

omit [Zero V] [Add V] [Sub V] [Laws V] in
theorem legal_compress (c : Nat → Fin A) (hc : ∀ x k, k ≤ 2*r →
      c (z.place x k) = z.w.color x)
    (e : Expr D) (legal : Expr.Legal t r z.w e) :
    Expr.Legal t r (z.padded c) (z.compress t e) := by
  induction e with
  | atom d j => exact z.legal_repair c hc legal _
  | add x y ix iy | sub x y ix iy => exact ⟨ix legal.1, iy legal.2⟩

omit [Sub V] [Laws V] in
private theorem mix_eq (s : Bool) (l : L) (f : Nat → Bool)
    (d : D) (j : Nat → Nat) (k u : Nat) (h : u ≤ k) :
    Expr.part t (z.collapse z.w.p) s l f d (z.mix j k) u =
    Expr.part t z.w.p s l (f ∘ z.collapse) d j u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    simp only [Expr.part, ih (by omega), mix, show u < k by omega, ↓reduceIte]
    rfl

theorem compress_eq (s : Bool) (l : L) (f : Nat → Bool) (e : Expr D) :
    Expr.read t (z.collapse z.w.p) s l f (z.compress t e) =
    Expr.read t z.w.p s l (f ∘ z.collapse) e := by
  induction e with
  | atom d j =>
    rw [compress, z.repair_eq]
    exact z.mix_eq t s l f d j _ _ (Nat.le_refl _)
  | add x y ix iy | sub x y ix iy => simp only [compress, Expr.read, ix, iy]

end Layout

namespace Expr
variable (t : Table A D L V) (p : Nat) (s : Bool) (l : L)

omit [Sub V] [Laws V] in
private theorem ext_part (f g : Nat → Bool) (w : Word A)
    (h : ∀ i, i < w.n → f i = g i) (d : D) (j : Nat → Nat)
    (fits : ∀ k, k < t.arity d → j k < w.n) (u : Nat) (hu : u ≤ t.arity d) :
    part t w.p s l f d j u = part t w.p s l g d j u := by
  induction u with
  | zero => simp only [part, gate, h _ w.hp]
  | succ u ih =>
    simp only [part, ih (by omega), gate, h _ (fits u hu)]

omit [Laws V] in
theorem ext_read (f g : Nat → Bool) (w : Word A)
    (h : ∀ i, i < w.n → f i = g i) (e : Expr D) (legal : Legal t r w e) :
    read t w.p s l f e = read t w.p s l g e := by
  induction e with
  | atom d j => exact ext_part t s l f g w h d j legal.fits _ (Nat.le_refl _)
  | add x y ix iy | sub x y ix iy => simp only [read, ix legal.1, iy legal.2]

theorem split_mask (f g h : Nat → Bool)
    (cut : ∀ i v, gate f i v = gate g i v + gate h i (v : V)) (e : Expr D) :
    read t p s l f e = read t p s l g e + read t p s l h e := by
  induction e with
  | atom d j =>
    simp only [read]
    generalize t.arity d = n
    induction n with
    | zero => exact cut _ _
    | succ n ih =>
      simp only [part, ih, cut]
      exact swap _ _ _ _
  | add x y ix iy =>
    simp only [read, ix, iy]
    exact swap _ _ _ _
  | sub x y ix iy =>
    simp only [read, ix, iy]
    exact difference _ _ _ _

theorem empty_mask (e : Expr D) : read t p s l (fun _ => false) e = 0 := by
  have h := split_mask t p s l (fun _ => false) (fun _ => false)
    (fun _ => false) (by simp [gate, Laws.zero]) e
  exact Laws.cancel _ _ _ (h.symm.trans (by rw [Laws.comm 0, Laws.zero]))

def single (i j : Nat) := decide (j = i)
def take (f : Nat → Bool) (k j : Nat) := decide (j < k) && f j

theorem vanish (f : Nat → Bool) (w : Word A) (e : Expr D) (legal : Legal t r w e)
    (zero : ∀ i, i < w.n → f i = true → read t w.p s l (single i) e = 0) :
    read t w.p s l f e = 0 := by
  have slices : ∀ k, k ≤ w.n → read t w.p s l (take f k) e = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      have emp : take f 0 = fun _ => false := by funext i; simp [take]
      rw [emp, empty_mask]
    | succ k ih =>
      intro le
      have prev := ih (by omega)
      by_cases hit : f k = true
      · have cut : ∀ i (v : V), gate (take f (k+1)) i v =
            gate (take f k) i v + gate (single k) i v := by
          intro i v
          by_cases hi : i = k
          · subst i
            simp [gate, take, single, hit, Laws.comm (0 : V), Laws.zero]
          have iff : i < k+1 ↔ i < k := by omega
          simp [gate, take, single, hi, iff, Laws.zero]
        rw [split_mask t w.p s l _ _ _ cut, prev, zero k le hit, Laws.zero]
      have same : take f (k+1) = take f k := by
        funext i
        by_cases hi : i = k
        · subst i
          simp [take, hit]
        have iff : i < k+1 ↔ i < k := by omega
        simp [take, iff]
      rwa [same]
  rw [ext_read t s l f (take f w.n) w (by intro i hi; simp [take, hi]) e legal]
  exact slices _ (Nat.le_refl _)

end Expr
end Erdos838.Group

namespace Erdos838.Group
variable {V D L S : Type} [Zero V] [Add V] [Sub V] [Laws V] {A r : Nat}

/-! ### Leading names and signed compression -/

/-- The order on names can read the two labels and relative index order.
A common label ignores index order. The theorem transports a specified
leading name, even without assuming totality of this table. -/
structure Reading (L V S : Type) where
  above : Bool → L → L → Ordering → Bool
  sign : V → S

def coeff (t : Table A D L V) (w : Word A) (e : Expr D)
    (s : Bool) (l : L) (i : Nat) :=
  Expr.read t w.p s l (Expr.single i) e

/-- The all-zero case permits a dummy marked position, e.g. the pivot. -/
def Reports (t : Table A D L V) (o : Reading L V S) (w : Word A)
    (e : Expr D) (s : Bool) (i : Nat) (out : Option S) : Prop :=
  i < w.n ∧ match out with
  | none => ∀ l j, j < w.n → coeff t w e s l j = 0
  | some a => ∃ l, coeff t w e s l i ≠ 0 ∧ o.sign (coeff t w e s l i) = a ∧
      ∀ m j, j < w.n → o.above s m l (rel j i) → coeff t w e s m j = 0

namespace Layout
variable (z : Layout A r) (t : Table A D L V) (c : Nat → Fin A)

private theorem rel_eq (x y : Nat) : rel x y = .eq ↔ x = y := by
  unfold rel
  split
  next h => simp [Nat.ne_of_lt h]
  split <;> simp_all

theorem pinned_coeff (e : Expr D) (s : Bool) (l : L) {i : Nat} (hi : z.m.marked i) :
    coeff t (z.padded c) (z.compress t e) s l (z.collapse i) = coeff t z.w e s l i := by
  have same : Expr.single (z.collapse i) ∘ z.collapse = Expr.single i := by
    funext j
    have h : z.collapse j = z.collapse i ↔ j = i := by
      rw [← rel_eq, ← rel_eq j, show rel (z.collapse j) (z.collapse i) = rel j i from
        z.pinned hi j (k := r) (by omega)]
    simp [Expr.single, h]
  change Expr.read t (z.collapse z.w.p) s l _ _ = _
  rw [z.compress_eq, same]
  rfl

theorem fiber_zero (e : Expr D) (legal : Expr.Legal t r z.w e) (s : Bool) (l : L) (k : Nat)
    (zero : ∀ j, j < z.w.n → z.collapse j = k → coeff t z.w e s l j = 0) :
    coeff t (z.padded c) (z.compress t e) s l k = 0 := by
  change Expr.read t (z.collapse z.w.p) s l (Expr.single k) (z.compress t e) = _
  rw [z.compress_eq]
  apply Expr.vanish t s l _ z.w e legal
  intro j hj eq
  exact zero j hj (of_decide_eq_true eq)

theorem preserve (o : Reading L V S) (e : Expr D) (legal : Expr.Legal t r z.w e)
    (s : Bool) (i : Nat) (out : Option S) (mark : z.m.marked i)
    (report : Reports t o z.w e s i out) :
    Reports t o (z.padded c) (z.compress t e) s (z.collapse i) out := by
  refine ⟨z.collapse_lt _, ?_⟩
  cases out with
  | none =>
    intro l k _
    exact z.fiber_zero t c e legal s l k (fun j hj _ => report.2 l j hj)
  | some a =>
    obtain ⟨l, nz, sign, higher⟩ := report.2
    refine ⟨l, ?_, ?_, ?_⟩
    · rwa [z.pinned_coeff t c e s l mark]
    · rwa [z.pinned_coeff t c e s l mark]
    intro m k _ above
    apply z.fiber_zero t c e legal
    intro j hj eq
    have relation : rel (z.collapse j) (z.collapse i) = rel j i :=
      z.pinned mark j (k := r) (by omega)
    apply higher m j hj
    rwa [← relation, eq]

end Layout

def Fails (t : Table A D L V) (o : Reading L V S) (r : Nat) (w : Word A) :=
  ∃ e i j x y, Expr.Legal t r w e ∧ Reports t o w e false i x ∧
    Reports t o w e true j y ∧ x ≠ y

/-- Every failure has a witness on exactly the advertised bounded length.
No lower bound on arity is needed. -/
theorem compress_failure (t : Table A D L V) (o : Reading L V S) (r : Nat)
    (w : Word A) (fail : Fails t o r w) :
    ∃ u : Word A, u.n = 3 + 4 * ((2*r+1)*A) ∧ Fails t o r u := by
  obtain ⟨e, i, j, x, y, legal, left, right, diff⟩ := fail
  let z : Layout A r := ⟨w, i, j⟩
  obtain ⟨c, hc⟩ := z.color_exists
  exact ⟨z.padded c, rfl, z.compress t e, z.collapse i, z.collapse j, x, y,
    z.legal_compress t c hc e legal,
    z.preserve t c o e legal false i x (.inr (.inl rfl)) left,
    z.preserve t c o e legal true j y (.inr (.inr rfl)) right, diff⟩

theorem bounded_iff (t : Table A D L V) (o : Reading L V S) (r : Nat) :
    (∀ w, ¬ Fails t o r w) ↔
    (∀ w, w.n = 3 + 4 * ((2*r+1)*A) → ¬ Fails t o r w) := by
  constructor
  · exact fun h w _ => h w
  intro h w fail
  obtain ⟨u, len, bad⟩ := compress_failure t o r w fail
  exact h u len bad

end Erdos838.Group

namespace Erdos838.Group
variable {V D L S : Type} {A r : Nat}

/-! ### Finite order checks and evaluation -/

def Reading.beats (o : Reading L V S) (s : Bool) (x y : L × Nat) :=
  o.above s x.1 y.1 (rel x.2 y.2)

structure OrderChecks (o : Reading L V S) (n : Nat) : Prop where
  irr : ∀ s x, x.2 < n → o.beats s x x = false
  total : ∀ s x y, x.2 < n → y.2 < n →
    o.beats s x y ∨ x = y ∨ o.beats s y x
  trans : ∀ s x y z, x.2 < n → y.2 < n → z.2 < n →
    o.beats s x y → o.beats s y z → o.beats s x z

namespace Marks
variable (m : Marks)

theorem rank_rel {x y : Nat} (hx : m.marked x) (hy : m.marked y) :
    rel (m.rank x) (m.rank y) = rel x y := by
  unfold rel
  rcases Nat.lt_trichotomy x y with lt | eq | gt
  · simp [lt, m.rank_strict lt hx]
  · simp [eq]
  have h := m.rank_strict gt hy
  simp [Nat.not_lt_of_ge (Nat.le_of_lt gt), Nat.not_lt_of_ge (Nat.le_of_lt h),
    Ne.symm (Nat.ne_of_lt gt), Ne.symm (Nat.ne_of_lt h)]

def shrink (a : L × Nat) := (a.1, m.rank a.2)

theorem faithful (o : Reading L V S) (s : Bool) {a b : L × Nat}
    (ha : m.marked a.2) (hb : m.marked b.2) :
    o.beats s (m.shrink a) (m.shrink b) = o.beats s a b := by
  simp [Reading.beats, shrink, m.rank_rel ha hb]

theorem reflect {a b : L × Nat} (ha : m.marked a.2) (hb : m.marked b.2)
    (h : m.shrink a = m.shrink b) : a = b := by
  have e : m.rank a.2 = m.rank b.2 := congrArg Prod.snd h
  refine Prod.ext ?_ ?_
  · have same := congrArg Prod.fst h
    exact same
  rcases Nat.lt_trichotomy a.2 b.2 with lt | eq | gt
  · exact (Nat.ne_of_lt (m.rank_strict lt ha) e).elim
  · exact eq
  exact (Nat.ne_of_lt (m.rank_strict gt hb) e.symm).elim

end Marks

/-- Three indices suffice to check consistency on every finite word. -/
theorem three_indices (o : Reading L V S) (h : OrderChecks o 3) (n : Nat) :
    OrderChecks o n := by
  constructor
  · intro s a _
    let m : Marks := ⟨a.2, a.2, a.2⟩
    have ha : m.marked a.2 := .inl rfl
    rw [← m.faithful o s ha ha]
    exact h.irr s _ (m.marked_rank ha)
  · intro s a b _ _
    let m : Marks := ⟨a.2, b.2, b.2⟩
    have ha : m.marked a.2 := .inl rfl
    have hb : m.marked b.2 := .inr (.inl rfl)
    have all := h.total s (m.shrink a) (m.shrink b) (m.marked_rank ha) (m.marked_rank hb)
    rw [m.faithful o s ha hb, m.faithful o s hb ha] at all
    exact all.imp_right (Or.imp_left (m.reflect ha hb))
  intro s a b c _ _ _ ab bc
  let m : Marks := ⟨a.2, b.2, c.2⟩
  have ha : m.marked a.2 := .inl rfl
  have hb : m.marked b.2 := .inr (.inl rfl)
  have hc : m.marked c.2 := .inr (.inr rfl)
  rw [← m.faithful o s ha hc]
  apply h.trans s _ (m.shrink b) _ (m.marked_rank ha) (m.marked_rank hb) (m.marked_rank hc)
  · rwa [m.faithful o s ha hb]
  rwa [m.faithful o s hb hc]

def best {X : Type} (above : X → X → Bool) : List X → Option X
  | [] => none
  | a :: t => match best above t with
    | none => some a
    | some b => if above a b then some a else some b

theorem best_spec (o : Reading L V S) {n : Nat} (ord : OrderChecks o n) (s : Bool)
    (xs : List (L × Nat)) (inside : ∀ x ∈ xs, x.2 < n) :
    match best (o.beats s) xs with
    | none => xs = []
    | some a => a ∈ xs ∧ ∀ b ∈ xs, ¬o.beats s b a := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := inside a (by simp)
    have tail := fun b hb => inside b (List.mem_cons_of_mem _ hb)
    specialize ih tail
    rw [best]
    cases eq : best (o.beats s) xs with
    | none =>
      rw [eq] at ih
      change xs = [] at ih
      subst xs
      simp [ord.irr s a ha]
    | some b =>
      rw [eq] at ih
      obtain ⟨hb, maxb⟩ := ih
      have bn := tail b hb
      by_cases win : o.beats s a b
      · simp only [win, ↓reduceIte]
        refine ⟨by simp, ?_⟩
        intro c hc ca
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Bool.noConfusion ((ord.irr s _ ha).symm.trans ca)
        exact maxb c hc (ord.trans s c a b (tail c hc) ha bn ca win)
      simp only [win]
      refine ⟨List.mem_cons_of_mem _ hb, ?_⟩
      intro c hc cb
      rcases List.mem_cons.mp hc with rfl | hc
      · exact win cb
      exact maxb c hc cb

end Erdos838.Group

namespace Erdos838.Group
variable {V D L S : Type} {A r : Nat} [Zero V] [Add V] [Sub V]
    (t : Table A D L V) (o : Reading L V S) (w : Word A) (e : Expr D)

/-- The actual finite label list, with possible repetitions. -/
structure Labels (L : Type) where
  all : List L
  complete : ∀ l, l ∈ all

variable (ls : Labels L)

theorem reports_unique (ord : OrderChecks o w.n)
    {s : Bool} {i j : Nat} {a b : Option S} (ha : Reports t o w e s i a)
    (hb : Reports t o w e s j b) : a = b := by
  cases a <;> cases b
  · rfl
  · obtain ⟨l, nz, _⟩ := hb.2
    exact (nz (ha.2 l j hb.1)).elim
  · obtain ⟨l, nz, _⟩ := ha.2
    exact (nz (hb.2 l i ha.1)).elim
  obtain ⟨l, nl, sl, zl⟩ := ha.2
  obtain ⟨m, nm, sm, zm⟩ := hb.2
  rcases ord.total s (l,i) (m,j) ha.1 hb.1 with h | h | h
  · exact (nl (zm l i ha.1 h)).elim
  · cases h
    rw [← sl, ← sm]
  exact (nm (zl m j hb.1 h)).elim

variable [DecidableEq V]

def support (s : Bool) :=
  (ls.all.flatMap fun l => (List.range w.n).map (fun j => (l,j))).filter
    (fun x => decide (coeff t w e s x.1 x.2 ≠ 0))

theorem mem_support (s : Bool) (l : L) (i : Nat) :
    (l,i) ∈ support t w e ls s ↔ i < w.n ∧ coeff t w e s l i ≠ 0 := by
  simp [support, ls.complete]

/-- For fixed data and a fixed signed expression the sign is computed by
one pass through the nonzero coefficients. None is zero. -/
def scan (s : Bool) : Option S :=
  (best (o.beats s) (support t w e ls s)).map
    (fun x => o.sign (coeff t w e s x.1 x.2))

theorem scan_reports (ord : OrderChecks o w.n) (s : Bool) :
    ∃ i, Reports t o w e s i (scan t o w e ls s) := by
  have inside : ∀ x ∈ support t w e ls s, x.2 < w.n := by
    rintro ⟨l,j⟩ hj
    exact ((mem_support t w e ls s l j).mp hj).1
  have spec := best_spec o ord s _ inside
  unfold scan
  cases eq : best (o.beats s) (support t w e ls s) with
  | none =>
    rw [eq] at spec
    change support t w e ls s = [] at spec
    refine ⟨w.p, w.hp, ?_⟩
    intro l j hj
    apply Classical.byContradiction
    intro nz
    have h := (mem_support t w e ls s l j).mpr ⟨hj, nz⟩
    rw [spec] at h
    contradiction
  | some x =>
    obtain ⟨l,i⟩ := x
    rw [eq] at spec
    obtain ⟨mem, high⟩ := spec
    obtain ⟨hi, nz⟩ := (mem_support t w e ls s l i).mp mem
    refine ⟨i, hi, l, nz, rfl, ?_⟩
    intro m j hj beat
    apply Classical.byContradiction
    intro nonzero
    exact high (m,j) ((mem_support t w e ls s m j).mpr ⟨hj, nonzero⟩) beat

def Agrees (r : Nat) :=
  ∀ e, Expr.Legal t r w e → scan t o w e ls false = scan t o w e ls true

theorem agrees_iff (ord : OrderChecks o w.n) :
    Agrees t o w ls r ↔ ¬Fails t o r w := by
  constructor
  · rintro same ⟨e,i,j,x,y,legal,rx,ry,diff⟩
    obtain ⟨_, ax⟩ := scan_reports t o w e ls ord false
    obtain ⟨_, ay⟩ := scan_reports t o w e ls ord true
    apply diff
    rw [reports_unique t o w e ord rx ax, reports_unique t o w e ord ry ay]
    exact same e legal
  intro no e legal
  obtain ⟨i, ax⟩ := scan_reports t o w e ls ord false
  obtain ⟨j, ay⟩ := scan_reports t o w e ls ord true
  exact Classical.byContradiction fun bad => no ⟨e,i,j,_,_,legal,ax,ay,bad⟩

end Erdos838.Group
