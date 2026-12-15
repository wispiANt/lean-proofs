-- `CWDouble`: Double step for the column walk, from two named steps.
module

public import Fusible.ColumnWalkCore

@[expose] public section

/-! `ColumnWalkCore.Double` is proved from two inputs, each one step:

* `OneMove`: the change of one side's ceiling core
  when that side's roof drops one tick, before the common increment. It is stated on `Mid`, the walk
  state in which the two roofs may sit on different grids (one side already processed).
* `JointMove`: two limit moves at margins (0,0) or (−1,0), with the
  increment.

Proved here: the ordering argument of "Two changes": process a successor
first, else a side with positive margin, else the joint case; each single move is funded at the
time it is taken; the unmoved side keeps its core between the two moves (uniqueness of ceiling
cores); the delayed increment and the bookkeeping that closes at level e with
τ larger by one. Nothing of ColumnWalkCore, S3Core or S3Project is restated. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.CWDouble
open Theorem6 (bit bit_pos)
open ColumnWalkCore (State Visit roof refAt k0 baseOf liftCore clock_lift roof_drop)
noncomputable section

/-! ## The walk state with the two roofs on separate grids -/

/-- **The walk state between the two moves of a column.** As
`ColumnWalkCore.State`, with arm x's roof on grid `gx` and arm y's on grid `gy`, and both clocks
read at column c. With c = k+1 every margin is the pre-increment margin minus one (the
delayed increment); `flip` records which arm carries the larger stage. -/
structure Mid (P v x y : ℚ) (gx gy c : ℕ) (R : ℚ) where
  A : ℚ
  B : ℚ
  flip : Bool
  sides : (flip = false ∧ A = roof x gx ∧ B = roof y gy) ∨
    (flip = true ∧ A = roof y gy ∧ B = roof x gx)
  cA : S3Core.CeilingCore P v A c
  cB : S3Core.CeilingCore P v B c
  order : cB.stage ≤ cA.stage
  s : ℕ
  N : ℚ
  proj : S3Project.Projection (baseOf cB) cA.core s N
  K : ℕ
  d0 : ℤ
  visit : Visit v R ((cA.core + N) / 2) K d0

namespace Mid
variable {P v x y : ℚ} {gx gy c : ℕ} {R : ℚ} (m : Mid P v x y gx gy c R)

/-- (11) at column c: `A₀ = K − m_A − j_B`. -/
def A0 : ℤ := (m.K : ℤ) - (S3Core.clock c m.cA.p m.cA.i : ℕ) - m.cB.j
/-- (11) at column c: `B₀ = K − s − m_B − j_A`. -/
def B0 : ℤ := (m.K : ℤ) - m.s - (S3Core.clock c m.cB.p m.cB.i : ℕ) - m.cA.j
/-- (11) at column c: `τ = d₀ + K − c − j_A − j_B`. -/
def τ : ℤ := m.d0 + m.K - c - m.cA.j - m.cB.j
/-- A real visit. -/
def Real : Prop := 0 ≤ m.d0
/-- The margin of arm x's side (labels kept through reversals). -/
def mx : ℤ := bif m.flip then m.B0 else m.A0
/-- The margin of arm y's side. -/
def my : ℤ := bif m.flip then m.A0 else m.B0
/-- The run length on arm x's side. -/
def jx : ℕ := bif m.flip then m.cB.j else m.cA.j
/-- The run length on arm y's side. -/
def jy : ℕ := bif m.flip then m.cA.j else m.cB.j
/-- The core on arm x's side. -/
def ex : ℚ := bif m.flip then m.cB.core else m.cA.core
/-- The core on arm y's side. -/
def ey : ℚ := bif m.flip then m.cA.core else m.cB.core

/-- The same state with the arms named in the other order. -/
def swap : Mid P v y x gy gx c R where
  A := m.A
  B := m.B
  flip := !m.flip
  sides := by
    rcases m.sides with ⟨hf, h1, h2⟩ | ⟨hf, h1, h2⟩
    · exact Or.inr ⟨by simp [hf], h1, h2⟩
    · exact Or.inl ⟨by simp [hf], h1, h2⟩
  cA := m.cA
  cB := m.cB
  order := m.order
  s := m.s
  N := m.N
  proj := m.proj
  K := m.K
  d0 := m.d0
  visit := m.visit

theorem swap_mx : m.swap.mx = m.my := by
  show cond (!m.flip) m.B0 m.A0 = cond m.flip m.A0 m.B0
  cases m.flip <;> rfl
theorem swap_my : m.swap.my = m.mx := by
  show cond (!m.flip) m.A0 m.B0 = cond m.flip m.B0 m.A0
  cases m.flip <;> rfl
theorem swap_jx : m.swap.jx = m.jy := by
  show cond (!m.flip) m.cB.j m.cA.j = cond m.flip m.cA.j m.cB.j
  cases m.flip <;> rfl
theorem swap_jy : m.swap.jy = m.jx := by
  show cond (!m.flip) m.cA.j m.cB.j = cond m.flip m.cB.j m.cA.j
  cases m.flip <;> rfl
theorem swap_ex : m.swap.ex = m.ey := by
  show cond (!m.flip) m.cB.core m.cA.core = cond m.flip m.cA.core m.cB.core
  cases m.flip <;> rfl
theorem swap_ey : m.swap.ey = m.ex := by
  show cond (!m.flip) m.cA.core m.cB.core = cond m.flip m.cB.core m.cA.core
  cases m.flip <;> rfl
theorem swap_τ : m.swap.τ = m.τ := rfl
theorem swap_real : m.swap.Real ↔ m.Real := Iff.rfl

theorem arms_false (h : m.flip = false) : m.mx = m.A0 ∧ m.my = m.B0 ∧ m.jx = m.cA.j ∧
    m.jy = m.cB.j ∧ m.ex = m.cA.core ∧ m.ey = m.cB.core := by
  unfold Mid.mx Mid.my Mid.jx Mid.jy Mid.ex Mid.ey
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem arms_true (h : m.flip = true) : m.mx = m.B0 ∧ m.my = m.A0 ∧ m.jx = m.cB.j ∧
    m.jy = m.cA.j ∧ m.ex = m.cB.core ∧ m.ey = m.cA.core := by
  unfold Mid.mx Mid.my Mid.jx Mid.jy Mid.ex Mid.ey
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Mid

/-! ## The named steps -/

/-- When one side may move, in post-increment units (each margin
is the pre-increment margin minus one): a successor (`0 < jx`) moves unconditionally;
a limit moves when its margin is at least one and the other at least zero (rule 1); or at least
one against −1 on the other side's eligible limit core; or when its own margin is zero on an
eligible core and the other is at least zero (rule 2). -/
def Cond (jx jy : ℕ) (mx my : ℤ) (ex ey : ℚ) : Prop :=
  0 < jx ∨ (jx = 0 ∧ 0 ≤ mx ∧ -1 ≤ my) ∨
  (jx = 0 ∧ 0 ≤ mx ∧ -2 ≤ my ∧ jy = 0 ∧ S3Core.Eligible ey) ∨
  (jx = 0 ∧ -1 ≤ mx ∧ S3Core.Eligible ex ∧ -1 ≤ my)

/-- **Double step, one side.** Arm x's roof
drops one tick between columns k and k+1 (k < D) while arm y's roof is on grid k or already
on grid k+1. From a real visit whose moving side satisfies `Cond`, the change of x's ceiling
core (successor removal, fixed-lag shift, or a reset with amplification and transport)
gives a real visit with arm x's roof on grid k+1, arm y's unchanged, both margins at least one
larger and τ at least one larger (all before the increment, which `Mid` at column k+1 already
counts). The argument gives more for limit moves (τ two larger; the moving margin two larger in
rule 2); only this much is used. -/
def OneMove : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < D →
  ∀ {x y : ℚ}, (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H) →
  roof x (k+1) + bit (k+1) = roof x k →
  ∀ {gy : ℕ}, gy = k ∨ gy = k+1 →
  ∀ {R : ℚ}, R = refAt v r n (k+1) →
  ∀ m : Mid P v x y k gy (k+1) R, m.Real → Cond m.jx m.jy m.mx m.my m.ex m.ey →
  ∃ m' : Mid P v x y (k+1) gy (k+1) R,
    m'.Real ∧ m.mx + 1 ≤ m'.mx ∧ m.my + 1 ≤ m'.my ∧ m.τ + 1 ≤ m'.τ

/-- **Double step, the joint case.** Both roofs drop one tick between
columns k and k+1 (k < D); both stages are limits (`j_A = j_B = 0`) and the margins are (0,0)
or (−1,0) with −1 on an eligible core (level zero with both margins at most zero). The
smaller reset first, the larger reset to the pair, or the three shifts in the rectangle with the
rank-two landing give a real visit at column k+1 with both margins at least zero after
the increment (both paid, at least one each before increment) and τ larger by one (two before
the increment). -/
def JointMove : Prop :=
  ∀ {P v X V r : ℚ} {n D l H k : ℕ}, Integration.Local P v X V r n D l H →
  k0 v n D ≤ k → k < D →
  roof (V - bit H) (k+1) + bit (k+1) = roof (V - bit H) k →
  roof (X + bit H) (k+1) + bit (k+1) = roof (X + bit H) k →
  ∀ {R : ℚ}, R = refAt v r n (k+1) →
  ∀ st : State P v X V H k R, st.Real → st.Level 0 → st.cA.j = 0 → st.cB.j = 0 →
    st.A0 ≤ 0 → st.B0 ≤ 0 →
  ∃ st' : State P v X V H (k+1) R, st'.Real ∧ 0 ≤ st'.A0 ∧ 0 ≤ st'.B0 ∧ st.τ + 1 ≤ st'.τ

/-! ## Uniqueness of the unmoved side's core -/

/-- Two ceiling cores of one point (on any columns) have the same core and run length. -/
theorem core_same {P v A B : ℚ} {k k' : ℕ} (c1 : S3Core.CeilingCore P v A k)
    (c2 : S3Core.CeilingCore P v B k') (h : A = B) : c1.core = c2.core ∧ c1.j = c2.j := by
  subst h
  obtain ⟨-, hst, -⟩ := StrictCharts.lag_unique c1.lag c2.lag
  exact S3Core.core_unique c1.limit c2.limit (by rw [c1.run, c2.run, hst])

/-- In a single move only the moving side changes: arm y's run length and core are
determined by its roof. -/
theorem y_stable {P v x y : ℚ} {gx gx' gy c c' : ℕ} {R R' : ℚ} (m : Mid P v x y gx gy c R)
    (m' : Mid P v x y gx' gy c' R') : m'.jy = m.jy ∧ m'.ey = m.ey := by
  rcases m.sides with ⟨hf, -, h2⟩ | ⟨hf, h1, -⟩ <;>
    rcases m'.sides with ⟨hf', -, h2'⟩ | ⟨hf', h1', -⟩
  · obtain ⟨-, -, -, j, -, e⟩ := Mid.arms_false m hf
    obtain ⟨-, -, -, j', -, e'⟩ := Mid.arms_false m' hf'
    obtain ⟨c1, j1⟩ := core_same m'.cB m.cB (h2'.trans h2.symm)
    rw [j, j', e, e']; exact ⟨j1, c1⟩
  · obtain ⟨-, -, -, j, -, e⟩ := Mid.arms_false m hf
    obtain ⟨-, -, -, j', -, e'⟩ := Mid.arms_true m' hf'
    obtain ⟨c1, j1⟩ := core_same m'.cA m.cB (h1'.trans h2.symm)
    rw [j, j', e, e']; exact ⟨j1, c1⟩
  · obtain ⟨-, -, -, j, -, e⟩ := Mid.arms_true m hf
    obtain ⟨-, -, -, j', -, e'⟩ := Mid.arms_false m' hf'
    obtain ⟨c1, j1⟩ := core_same m'.cB m.cA (h2'.trans h1.symm)
    rw [j, j', e, e']; exact ⟨j1, c1⟩
  · obtain ⟨-, -, -, j, -, e⟩ := Mid.arms_true m hf
    obtain ⟨-, -, -, j', -, e'⟩ := Mid.arms_true m' hf'
    obtain ⟨c1, j1⟩ := core_same m'.cA m.cA (h1'.trans h1.symm)
    rw [j, j', e, e']; exact ⟨j1, c1⟩

/-! ## The ordering argument -/

/-- The second move's condition, which needs nothing of the side already moved. -/
def Cond2 (jx : ℕ) (mx my : ℤ) (ex : ℚ) : Prop :=
  0 < jx ∨ (jx = 0 ∧ 0 ≤ mx ∧ -1 ≤ my) ∨ (jx = 0 ∧ -1 ≤ mx ∧ S3Core.Eligible ex ∧ -1 ≤ my)

theorem cond2_mono {jx jy : ℕ} {mx my mx' my' : ℤ} {ex ey : ℚ} (h : Cond2 jx mx my ex)
    (hx : mx ≤ mx') (hy : my ≤ my') : Cond jx jy mx' my' ex ey := by
  rcases h with h | ⟨a, b, c⟩ | ⟨a, b, c, d⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨a, by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨a, by omega, c, by omega⟩))

/-- Level e in post-increment units, by arm: both margins at least e−1, except
that one may be e−2 on an eligible core of its side. -/
def Lv (e a b : ℤ) (ex ey : ℚ) : Prop :=
  (e - 1 ≤ a ∧ e - 1 ≤ b) ∨ (e - 2 ≤ a ∧ e - 1 ≤ b ∧ S3Core.Eligible ex) ∨
  (e - 1 ≤ a ∧ e - 2 ≤ b ∧ S3Core.Eligible ey)

theorem lv_swap {e a b : ℤ} {ex ey : ℚ} (h : Lv e a b ex ey) : Lv e b a ey ex := by
  rcases h with ⟨a1, b1⟩ | ⟨a1, b1, c1⟩ | ⟨a1, b1, c1⟩
  · exact Or.inl ⟨b1, a1⟩
  · exact Or.inr (Or.inr ⟨b1, a1, c1⟩)
  · exact Or.inr (Or.inl ⟨b1, a1, c1⟩)

theorem lv_low {e a b : ℤ} {ex ey : ℚ} (h : Lv e a b ex ey) : e - 2 ≤ a ∧ e - 2 ≤ b := by
  rcases h with ⟨a1, b1⟩ | ⟨a1, b1, -⟩ | ⟨a1, b1, -⟩ <;> exact ⟨by omega, by omega⟩

/-- **The first side to move.** A successor, or a limit with
margin at least one (pre-increment) when the other side is a limit too, can move first; then the
other side can move. -/
theorem first_ok {e a b : ℤ} {jx jy : ℕ} {ex ey : ℚ} (lv : Lv e a b ex ey) (e0 : 0 ≤ e)
    (h : 0 < jx ∨ (jx = 0 ∧ jy = 0 ∧ 0 ≤ a)) :
    Cond jx jy a b ex ey ∧ Cond2 jy (b + 1) (a + 1) ey := by
  obtain ⟨la, -⟩ := lv_low lv
  have ha : -2 ≤ a := by omega
  have hb : -1 ≤ b ∨ (b = -2 ∧ S3Core.Eligible ey) := by
    rcases lv with ⟨-, b1⟩ | ⟨-, b1, -⟩ | ⟨-, b1, c1⟩
    · left; omega
    · left; omega
    · by_cases hh : -1 ≤ b
      · exact Or.inl hh
      · exact Or.inr ⟨by omega, c1⟩
  constructor
  · rcases h with h | ⟨h0, hy0, ha0⟩
    · exact Or.inl h
    · rcases hb with hb | ⟨hb, he⟩
      · exact Or.inr (Or.inl ⟨h0, ha0, hb⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h0, ha0, by omega, hy0, he⟩))
  · rcases Nat.eq_zero_or_pos jy with hy0 | hy0
    · rcases hb with hb | ⟨hb, he⟩
      · exact Or.inr (Or.inl ⟨hy0, by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨hy0, by omega, he, by omega⟩)
    · exact Or.inl hy0

/-- **The order of the two moves.** Unless both sides are limits with margins at
most zero (pre-increment), some order makes both moves funded when taken. -/
theorem plan {e a b : ℤ} {jx jy : ℕ} {ex ey : ℚ} (lv : Lv e a b ex ey) (e0 : 0 ≤ e)
    (hj : ¬ (jx = 0 ∧ jy = 0 ∧ a ≤ -1 ∧ b ≤ -1)) :
    (Cond jx jy a b ex ey ∧ Cond2 jy (b + 1) (a + 1) ey) ∨
    (Cond jy jx b a ey ex ∧ Cond2 jx (a + 1) (b + 1) ex) := by
  rcases Nat.eq_zero_or_pos jx with hx | hx
  · rcases Nat.eq_zero_or_pos jy with hy | hy
    · by_cases ha : 0 ≤ a
      · exact Or.inl (first_ok lv e0 (Or.inr ⟨hx, hy, ha⟩))
      · by_cases hb : 0 ≤ b
        · exact Or.inr (first_ok (lv_swap lv) e0 (Or.inr ⟨hy, hx, hb⟩))
        · exact (hj ⟨hx, hy, by omega, by omega⟩).elim
    · exact Or.inr (first_ok (lv_swap lv) e0 (Or.inl hy))
  · exact Or.inl (first_ok lv e0 (Or.inl hx))

/-- **Two moves in sequence.** The first move is taken from the column-k state;
the second from the result, where the unmoved side kept its core. Both margins and τ gain at
least two before the increment. -/
theorem move_two (one : OneMove) {P v X V r : ℚ} {n D l H k : ℕ}
    (data : Integration.Local P v X V r n D l H) (k0k : k0 v n D ≤ k) (kD : k < D) {x y : ℚ}
    (arms : (x = V - bit H ∧ y = X + bit H) ∨ (x = X + bit H ∧ y = V - bit H))
    (dx : roof x (k+1) + bit (k+1) = roof x k) (dy : roof y (k+1) + bit (k+1) = roof y k)
    {R : ℚ} (hR : R = refAt v r n (k+1)) (m : Mid P v x y k k (k+1) R) (re : m.Real)
    (c1 : Cond m.jx m.jy m.mx m.my m.ex m.ey) (c2 : Cond2 m.jy (m.my + 1) (m.mx + 1) m.ey) :
    ∃ m2 : Mid P v x y (k+1) (k+1) (k+1) R,
      m2.Real ∧ m.mx + 2 ≤ m2.mx ∧ m.my + 2 ≤ m2.my ∧ m.τ + 2 ≤ m2.τ := by
  obtain ⟨m1, re1, hx1, hy1, ht1⟩ := one data k0k kD arms dx (Or.inl rfl) hR m re c1
  obtain ⟨sj, se⟩ := y_stable m m1
  have arms' : (y = V - bit H ∧ x = X + bit H) ∨ (y = X + bit H ∧ x = V - bit H) := by
    rcases arms with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  have c2' : Cond m1.swap.jx m1.swap.jy m1.swap.mx m1.swap.my m1.swap.ex m1.swap.ey := by
    rw [Mid.swap_jx, Mid.swap_jy, Mid.swap_mx, Mid.swap_my, Mid.swap_ex, Mid.swap_ey, sj, se]
    exact cond2_mono c2 (by omega) (by omega)
  obtain ⟨m2, re2, hx2, hy2, ht2⟩ :=
    one data k0k kD arms' dy (Or.inr rfl) hR m1.swap ((Mid.swap_real m1).mpr re1) c2'
  rw [Mid.swap_mx] at hx2
  rw [Mid.swap_my] at hy2
  rw [Mid.swap_τ] at ht2
  refine ⟨m2.swap, (Mid.swap_real m2).mpr re2, ?_, ?_, ?_⟩
  · rw [Mid.swap_mx]; omega
  · rw [Mid.swap_my]; omega
  · rw [Mid.swap_τ]; omega

/-! ## From the column-k state and back (the delayed increment) -/

section Convert
variable {P v X V : ℚ} {H k : ℕ} {R : ℚ}

/-- The column-k state read at column k+1 before any move: cores lifted, every margin and τ one
smaller (the increment charged up front). -/
def toMid (st : State P v X V H k R) : Mid P v (V - bit H) (X + bit H) k k (k+1) R where
  A := st.A
  B := st.B
  flip := if st.A = roof (V - bit H) k ∧ st.B = roof (X + bit H) k then false else true
  sides := by
    by_cases h : st.A = roof (V - bit H) k ∧ st.B = roof (X + bit H) k
    · exact Or.inl ⟨if_pos h, h.1, h.2⟩
    · exact Or.inr ⟨if_neg h, st.sides.resolve_left h⟩
  cA := liftCore st.cA
  cB := liftCore st.cB
  order := st.order
  s := st.s
  N := st.N
  proj := st.proj
  K := st.K
  d0 := st.d0
  visit := st.visit

theorem toMid_A0 (st : State P v X V H k R) : (toMid st).A0 = st.A0 - 1 := by
  show (st.K : ℤ) - (S3Core.clock (k+1) st.cA.p st.cA.i : ℕ) - st.cB.j =
    (st.K : ℤ) - (S3Core.clock k st.cA.p st.cA.i : ℕ) - st.cB.j - 1
  rw [clock_lift st.cA]; push_cast; ring

theorem toMid_B0 (st : State P v X V H k R) : (toMid st).B0 = st.B0 - 1 := by
  show (st.K : ℤ) - st.s - (S3Core.clock (k+1) st.cB.p st.cB.i : ℕ) - st.cA.j =
    (st.K : ℤ) - st.s - (S3Core.clock k st.cB.p st.cB.i : ℕ) - st.cA.j - 1
  rw [clock_lift st.cB]; push_cast; ring

theorem toMid_τ (st : State P v X V H k R) : (toMid st).τ = st.τ - 1 := by
  show st.d0 + st.K - ((k+1 : ℕ) : ℤ) - st.cA.j - st.cB.j =
    st.d0 + st.K - k - st.cA.j - st.cB.j - 1
  push_cast; ring

theorem toMid_cases (st : State P v X V H k R) :
    ((toMid st).mx = st.A0 - 1 ∧ (toMid st).my = st.B0 - 1 ∧ (toMid st).jx = st.cA.j ∧
      (toMid st).jy = st.cB.j ∧ (toMid st).ex = st.cA.core ∧ (toMid st).ey = st.cB.core) ∨
    ((toMid st).mx = st.B0 - 1 ∧ (toMid st).my = st.A0 - 1 ∧ (toMid st).jx = st.cB.j ∧
      (toMid st).jy = st.cA.j ∧ (toMid st).ex = st.cB.core ∧ (toMid st).ey = st.cA.core) := by
  have hA := toMid_A0 st
  have hB := toMid_B0 st
  by_cases h : st.A = roof (V - bit H) k ∧ st.B = roof (X + bit H) k
  · have hf : (toMid st).flip = false := if_pos h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Mid.arms_false (toMid st) hf
    exact Or.inl ⟨h1.trans hA, h2.trans hB, h3, h4, h5, h6⟩
  · have hf : (toMid st).flip = true := if_neg h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Mid.arms_true (toMid st) hf
    exact Or.inr ⟨h1.trans hB, h2.trans hA, h3, h4, h5, h6⟩

theorem toMid_level (st : State P v X V H k R) {e : ℤ} (lv : st.Level e) :
    Lv e (toMid st).mx (toMid st).my (toMid st).ex (toMid st).ey := by
  unfold ColumnWalkCore.State.Level at lv
  rcases toMid_cases st with ⟨h1, h2, -, -, h5, h6⟩ | ⟨h1, h2, -, -, h5, h6⟩ <;>
    rw [h1, h2, h5, h6] <;> rcases lv with ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega, c⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega, c⟩)
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inr ⟨by omega, by omega, c⟩)
  · exact Or.inr (Or.inl ⟨by omega, by omega, c⟩)

/-- A state with both roofs on grid k+1 is a column-(k+1) state. -/
def ofMid (m : Mid P v (V - bit H) (X + bit H) (k+1) (k+1) (k+1) R) : State P v X V H (k+1) R where
  A := m.A
  B := m.B
  sides := by
    rcases m.sides with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  cA := m.cA
  cB := m.cB
  order := m.order
  s := m.s
  N := m.N
  proj := m.proj
  K := m.K
  d0 := m.d0
  visit := m.visit

theorem ofMid_margins (m : Mid P v (V - bit H) (X + bit H) (k+1) (k+1) (k+1) R) :
    (m.mx = (ofMid m).A0 ∧ m.my = (ofMid m).B0) ∨ (m.mx = (ofMid m).B0 ∧ m.my = (ofMid m).A0) := by
  cases hf : m.flip
  · obtain ⟨h1, h2, -⟩ := Mid.arms_false m hf
    exact Or.inl ⟨h1, h2⟩
  · obtain ⟨h1, h2, -⟩ := Mid.arms_true m hf
    exact Or.inr ⟨h1, h2⟩

theorem ofMid_τ (m : Mid P v (V - bit H) (X + bit H) (k+1) (k+1) (k+1) R) :
    (ofMid m).τ = m.τ := rfl

end Convert

/-! ## Each roof drops exactly one tick -/

theorem drop_one {x y : ℚ} {k : ℕ}
    (drop : roof x (k+1) + roof y (k+1) + 2 * bit (k+1) = roof x k + roof y k) :
    roof x (k+1) + bit (k+1) = roof x k ∧ roof y (k+1) + bit (k+1) = roof y k := by
  obtain ⟨δx, hδx, hx⟩ := roof_drop x k
  obtain ⟨δy, hδy, hy⟩ := roof_drop y k
  have hb : 0 < bit (k+1) := bit_pos _
  have e1 : ((δx : ℚ) + δy) * bit (k+1) = 2 * bit (k+1) := by rw [hx, hy] at drop; linarith
  have e2 : (δx : ℚ) + δy = 2 := mul_right_cancel₀ hb.ne' e1
  have e3 : δx + δy = 2 := by exact_mod_cast e2
  have ex : (δx : ℚ) = 1 := by exact_mod_cast (show δx = 1 by omega)
  have ey : (δy : ℚ) = 1 := by exact_mod_cast (show δy = 1 by omega)
  constructor
  · rw [hx, ex]; ring
  · rw [hy, ey]; ring

/-! ## Main theorem -/

/-- **`ColumnWalkCore.Double`, PROVED UNDER `OneMove` and `JointMove`.** -/
theorem double_proved (one : OneMove) (joint : JointMove) : ColumnWalkCore.Double := by
  unfold ColumnWalkCore.Double
  intro P v X V r n D l H k data k0k kD drop R hR st e e0 e1 re lv
  obtain ⟨dF, dg⟩ := drop_one drop
  have lv0 := toMid_level st lv
  have t0 := toMid_τ st
  obtain ⟨lowa, lowb⟩ := lv_low lv0
  by_cases hj : (toMid st).jx = 0 ∧ (toMid st).jy = 0 ∧ (toMid st).mx ≤ -1 ∧ (toMid st).my ≤ -1
  · -- the joint case: two limit moves at margins (0,0) or (−1,0)
    obtain ⟨j1, j2, a1, b1⟩ := hj
    have e00 : e = 0 := by
      rcases lv0 with ⟨h1, h2⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> omega
    subst e00
    obtain ⟨cAj, cBj, A0le, B0le⟩ : st.cA.j = 0 ∧ st.cB.j = 0 ∧ st.A0 ≤ 0 ∧ st.B0 ≤ 0 := by
      rcases toMid_cases st with ⟨h1, h2, h3, h4, -, -⟩ | ⟨h1, h2, h3, h4, -, -⟩
      · exact ⟨by omega, by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega, by omega⟩
    obtain ⟨st', re', a', b', t'⟩ := joint data k0k kD dF dg hR st re lv cAj cBj A0le B0le
    exact ⟨st', re', Or.inl ⟨a', b'⟩, t'⟩
  · -- two single moves in a funded order
    obtain ⟨m2, re2, ha2, hb2, ht2⟩ :
        ∃ m2 : Mid P v (V - bit H) (X + bit H) (k+1) (k+1) (k+1) R, m2.Real ∧
          (toMid st).mx + 2 ≤ m2.mx ∧ (toMid st).my + 2 ≤ m2.my ∧
          (toMid st).τ + 2 ≤ m2.τ := by
      rcases plan lv0 e0 hj with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · exact move_two one data k0k kD (Or.inl ⟨rfl, rfl⟩) dF dg hR (toMid st) re c1 c2
      · have c1' : Cond (toMid st).swap.jx (toMid st).swap.jy (toMid st).swap.mx
            (toMid st).swap.my (toMid st).swap.ex (toMid st).swap.ey := by
          rw [Mid.swap_jx, Mid.swap_jy, Mid.swap_mx, Mid.swap_my, Mid.swap_ex, Mid.swap_ey]
          exact c1
        have c2' : Cond2 (toMid st).swap.jy ((toMid st).swap.my + 1) ((toMid st).swap.mx + 1)
            (toMid st).swap.ey := by
          rw [Mid.swap_jy, Mid.swap_my, Mid.swap_mx, Mid.swap_ey]
          exact c2
        obtain ⟨m2, r2, a2, b2, t2⟩ := move_two one data k0k kD (Or.inr ⟨rfl, rfl⟩) dg dF hR
          (toMid st).swap re c1' c2'
        rw [Mid.swap_mx] at a2
        rw [Mid.swap_my] at b2
        rw [Mid.swap_τ] at t2
        refine ⟨m2.swap, (Mid.swap_real m2).mpr r2, ?_, ?_, ?_⟩
        · rw [Mid.swap_mx]; omega
        · rw [Mid.swap_my]; omega
        · rw [Mid.swap_τ]; omega
    refine ⟨ofMid m2, re2, ?_, ?_⟩
    · unfold ColumnWalkCore.State.Level
      rcases ofMid_margins m2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
    · rw [ofMid_τ]; omega

/-- The column walk with `Double` discharged: `ColumnWalkCore.columnWalk_steps` under
`Start`, `RefOne`, `Single`, `OneMove`, `JointMove`, `CarryTop`, `UClock`. -/
theorem columnWalk_steps (start : ColumnWalkCore.Start) (refOne : ColumnWalkCore.RefOne)
    (single : ColumnWalkCore.Single) (one : OneMove) (joint : JointMove)
    (top : ColumnWalkCore.CarryTop) (uclock : ColumnWalkCore.UClock) : WalkAdapter.ColumnWalk :=
  ColumnWalkCore.columnWalk_steps start refOne single (double_proved one joint) top uclock

#print axioms core_same
#print axioms y_stable
#print axioms first_ok
#print axioms plan
#print axioms move_two
#print axioms toMid_level
#print axioms drop_one
#print axioms double_proved
#print axioms columnWalk_steps

end
end FusibleNumber.TheoremC.HeightBridge.EB.CWDouble
