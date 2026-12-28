module

public import FixedProof.Scores.MaxB
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Int.Interval

@[expose] public section

/-! The finite nested-test model and the cutoff along a chain. -/
open Finset
open scoped BigOperators Classical

namespace Exchange

section R18

variable {G H Ω Ψ : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
  [Fintype Ω] [Fintype Ψ] [Nonempty Ω] [Nonempty Ψ] [MulAction G Ω] [MulAction H Ψ]

noncomputable def rectangle (A : Subgroup G) (B : Subgroup H) (g : Ω → Ψ → ℝ)
    (x : Ω) (y : Ψ) : ℝ :=
  𝔼 a : A, 𝔼 b : B, g ((a : G) • x) ((b : H) • y)

noncomputable def runningMax (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | k + 1 => max (runningMax f k) (f (k + 1))

end R18

abbrev Orders (m N : ℕ) := Equiv.Perm (Fin m) × Equiv.Perm (Fin N)
abbrev Test (m N : ℕ) := ℤ → Finset (Fin m) → Finset (Fin N) → Prop

def orderPrefix {m : ℕ} (w : Equiv.Perm (Fin m)) (a : ℤ) : Finset (Fin m) :=
  ((univ : Finset (Fin m)).filter (fun x => (x.val : ℤ) < a)).image w

def inside {m N : ℕ} (K j : ℤ) (w : Orders m N) := orderPrefix w.1 (K + j)
def outside {m N : ℕ} (E j : ℤ) (w : Orders m N) := orderPrefix w.2 (E - j)

def Nested {m N : ℕ} (B L : ℕ) (f : Test m N) : Prop :=
  ∀ j : ℤ, 1 - (B : ℤ) < j → j ≤ L → ∀ X Y x y,
    x ∈ X → y ∉ Y → f j X Y → f (j - 1) (X.erase x) (insert y Y)

/-- The sum counts the accepted ranks strictly above the dummy rank. -/
noncomputable def cutoff {m N : ℕ} (B L : ℕ) (K E : ℤ)
    (f : Test m N) (w : Orders m N) : ℤ :=
  open Classical in
  -(B : ℤ) + ((Ioc (-(B : ℤ)) L).filter fun j =>
    f j (inside K j w) (outside E j w)).card

noncomputable def partner {m N : ℕ} (r B L : ℕ) (K E : ℤ) (f : Test m N)
    (X : Finset (Fin m)) (Y : Finset (Fin N)) : ℝ :=
  open Classical in
  -((r : ℝ) - 1) *
    (𝔼 w ∈ (univ : Finset (Orders m N)).filter (fun w =>
      Disjoint X (inside K L w) ∧ Disjoint Y (outside E (-(B : ℤ)) w)),
      (cutoff B L K E f w : ℝ))

noncomputable def avg {Ω : Type*} [Fintype Ω] (g : Ω → ℝ) : ℝ := 𝔼 w, g w

noncomputable def score {m N : ℕ} (c : Fin m → ℝ) (d : Fin N → ℝ)
    (X : Finset (Fin m)) (Y : Finset (Fin N)) : ℝ :=
  (∑ x ∈ X, c x) + ∑ y ∈ Y, d y

noncomputable def distSq (x : ℝ) : ℝ := (x - round x) ^ 2

/-- Central row proportions and room for the clip, as in Last.Cut.row_shares. -/
structure Geometry (r m N L : ℕ) (K E : ℤ) (h : ℝ) : Prop where
  r_ge : 3 ≤ r
  L_pos : 1 ≤ L
  room : 12 * r ^ 3 * L ≤ m
  outside_ge : (99 / 100 : ℝ) * m ≤ N
  nonneg_h : 0 ≤ h
  small_h : 100 * (r : ℝ) * h ≤ 1
  K_bounds : 0 < K ∧ K < m
  E_bounds : 0 < E ∧ E < N
  ratio_inside : |((r : ℝ) - 1) * ((K : ℝ) / (m - (K : ℝ))) - 1| ≤ 4 * r * h
  ratio_outside : |((r : ℝ) - 1) * ((E : ℝ) / (N - (E : ℝ))) - 1| ≤ 4 * r * h

/-- Conditional raw moment of the downward exchange at rank j. -/
noncomputable def moment {m N : ℕ} (K E j : ℤ) (p : ℕ)
    (F : Finset (Fin m) → Finset (Fin N) → ℝ) (w : Orders m N) : ℝ :=
  let X := inside K j w
  let Y := outside E j w
  𝔼 x ∈ X, 𝔼 y ∈ Yᶜ, (F (X.erase x) (insert y Y) - F X Y) ^ p

noncomputable def maxMoment {m N : ℕ} (B L : ℕ) (K E : ℤ) (p : ℕ)
    (F : Finset (Fin m) → Finset (Fin N) → ℝ) (w : Orders m N) : ℝ :=
  open Classical in
  (insert 0 ((Ioc (-(B : ℤ)) L).image fun j => |moment K E j p F w|)).sup'
    (by simp) id

theorem row_bounds {r M : ℕ} {a : ℤ} {h : ℝ}
    (hr : 3 ≤ r) (ha : 0 < a ∧ a < M) (hh : 100 * (r : ℝ) * h ≤ 1)
    (ratio : |((r : ℝ) - 1) * ((a : ℝ) / (M - (a : ℝ))) - 1| ≤ 4 * r * h) :
    (M : ℝ) ≤ 2 * (r : ℝ) * a ∧ 5 * (a : ℝ) ≤ 2 * M := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have a0 : (0 : ℝ) ≤ a := by exact_mod_cast ha.1.le
  have aM : (a : ℝ) < M := by exact_mod_cast ha.2
  have gap : 0 < (M : ℝ) - a := sub_pos.2 aM
  obtain ⟨hl, hu⟩ := abs_le.1 ratio
  have lo : (1 / 2 : ℝ) ≤ ((r : ℝ) - 1) * ((a : ℝ) / (M - (a : ℝ))) := by linarith
  have hi : ((r : ℝ) - 1) * ((a : ℝ) / (M - (a : ℝ))) ≤ (11 / 10 : ℝ) := by linarith
  rw [← mul_div_assoc, le_div_iff₀ gap] at lo
  rw [← mul_div_assoc, div_le_iff₀ gap] at hi
  constructor
  · nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.2 r3) a0]

theorem width_bounds {r m M L : ℕ} (hr : 3 ≤ r)
    (hM : (99 / 100 : ℝ) * m ≤ M) (_hL : 1 ≤ L) (room : 12 * r ^ 3 * L ≤ m) :
    4 * (r : ℝ) * (r * L) ≤ M ∧ 20 * ((r : ℝ) * L) ≤ M := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have L0 : (0 : ℝ) ≤ L := by positivity
  have h : 12 * (r : ℝ) ^ 3 * L ≤ m := by exact_mod_cast room
  have rL0 : 0 ≤ (r : ℝ) * L := by positivity
  have r2 : (9 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 r3) (show 0 ≤ (r : ℝ) * ((r : ℝ) * L) by positivity)]
  · nlinarith [mul_nonneg (sub_nonneg.2 r2) rL0]

/-- All ranks and downward steps in the clip have the required numbers of
available positions. -/
theorem Geometry.valid {r m N L : ℕ} {K E : ℤ} {h : ℝ} (geom : Geometry r m N L K E h)
    {j : ℤ} (hj : -(((r - 1) * L : ℕ) : ℤ) < j) (hL : j ≤ L) :
    0 ≤ K + j - 1 ∧ K + j - 1 < m ∧ 0 ≤ E - j ∧ E - j < N := by
  let B := (r - 1) * L
  have r1 : 1 ≤ r := by have := geom.r_ge; omega
  have r0 : (0 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one r1)
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast geom.r_ge
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast geom.L_pos
  have L0 : (0 : ℝ) ≤ L := by positivity
  have bm : (B : ℝ) ≤ (r : ℝ) * L := by
    dsimp [B]
    push_cast [Nat.cast_sub r1]
    nlinarith
  have Bw : 0 ≤ (B : ℝ) := by positivity
  have Lw : (L : ℝ) ≤ (r : ℝ) * L := by nlinarith
  obtain ⟨km, km'⟩ := row_bounds geom.r_ge geom.K_bounds geom.small_h geom.ratio_inside
  obtain ⟨en, en'⟩ := row_bounds geom.r_ge geom.E_bounds geom.small_h geom.ratio_outside
  have hMm : (99 / 100 : ℝ) * m ≤ m := by
    have := Nat.cast_nonneg (α := ℝ) m
    linarith
  obtain ⟨wm, wm'⟩ := width_bounds geom.r_ge hMm geom.L_pos geom.room
  obtain ⟨wn, wn'⟩ := width_bounds geom.r_ge geom.outside_ge geom.L_pos geom.room
  have bK : (B : ℝ) ≤ K := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * (r : ℝ))
    have h := mul_le_mul_of_nonneg_left bm (show 0 ≤ 2 * (r : ℝ) by positivity)
    nlinarith
  have leE : (L : ℝ) ≤ E := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * (r : ℝ))
    have h := mul_le_mul_of_nonneg_left Lw (show 0 ≤ 2 * (r : ℝ) by positivity)
    nlinarith
  have Bint : (B : ℤ) ≤ K := by exact_mod_cast bK
  have Lint : (L : ℤ) ≤ E := by exact_mod_cast leE
  change -(B : ℤ) < j at hj
  have km'' : K + (L : ℤ) < m := by
    have h2 : (0 : ℝ) < (r : ℝ) * L := by positivity
    exact_mod_cast (show (K : ℝ) + L < m by linarith)
  have en'' : E + (B : ℤ) < N := by
    have h2 : (0 : ℝ) < (r : ℝ) * L := by positivity
    exact_mod_cast (show (E : ℝ) + B < N by linarith)
  omega

private theorem position_val {m : ℕ} {a : ℤ} (h0 : 0 ≤ a) (hm : a < m) :
    ∃ i : Fin m, (i.val : ℤ) = a :=
  ⟨⟨a.toNat, by omega⟩, Int.toNat_of_nonneg h0⟩

theorem orderPrefix_insert {m : ℕ} (w : Equiv.Perm (Fin m)) (i : Fin m) :
    orderPrefix w ((i.val : ℤ) + 1) = insert (w i) (orderPrefix w i.val) := by
  classical
  unfold orderPrefix
  rw [← image_insert]
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_insert]
  constructor
  · intro h
    by_cases hji : j = i
    · exact Or.inl hji
    · refine Or.inr ?_
      have hv : j.val ≠ i.val := fun e => hji (Fin.ext e)
      omega
  · rintro (rfl | h) <;> omega

theorem orderPrefix_notMem {m : ℕ} (w : Equiv.Perm (Fin m)) (i : Fin m) :
    w i ∉ orderPrefix w i.val := by
  simp [orderPrefix, w.injective.eq_iff]

/-- Across a valid step, the inside prefix loses one label and the outside
prefix gains one label. -/
theorem chain_step {m N : ℕ} (K E j : ℤ) (w : Orders m N)
    (h1 : 0 ≤ K + j - 1) (h2 : K + j - 1 < m)
    (h3 : 0 ≤ E - j) (h4 : E - j < N) :
    ∃ x ∈ inside K j w, ∃ y ∉ outside E j w,
      inside K (j - 1) w = (inside K j w).erase x ∧
      outside E (j - 1) w = insert y (outside E j w) := by
  obtain ⟨i, hi⟩ := position_val h1 h2
  obtain ⟨o, ho⟩ := position_val h3 h4
  have hins : inside K j w = insert (w.1 i) (inside K (j - 1) w) := by
    unfold inside
    rw [show K + j = (i.val : ℤ) + 1 by omega,
      show K + (j - 1) = (i.val : ℤ) by omega, orderPrefix_insert]
  have hout : outside E (j - 1) w = insert (w.2 o) (outside E j w) := by
    unfold outside
    rw [show E - (j - 1) = (o.val : ℤ) + 1 by omega,
      show E - j = (o.val : ℤ) by omega, orderPrefix_insert]
  have ni : w.1 i ∉ inside K (j - 1) w := by
    unfold inside
    rw [show K + (j - 1) = (i.val : ℤ) by omega]
    exact orderPrefix_notMem _ _
  have no : w.2 o ∉ outside E j w := by
    unfold outside
    rw [← ho]
    exact orderPrefix_notMem _ _
  refine ⟨w.1 i, by rw [hins]; simp, w.2 o, no, ?_, hout⟩
  rw [hins, erase_insert ni]

/-- Local nesting along valid chains propagates down through all real
ranks of the clip. -/
theorem accepted_below {m N B L : ℕ} {K E : ℤ} {f : Test m N}
    (nest : Nested B L f) (w : Orders m N)
    (valid : ∀ j : ℤ, 1 - (B : ℤ) < j → j ≤ L →
      0 ≤ K + j - 1 ∧ K + j - 1 < m ∧ 0 ≤ E - j ∧ E - j < N)
    {i j : ℤ} (hi : -(B : ℤ) < i) (hij : i ≤ j) (hj : j ≤ L)
    (h : f j (inside K j w) (outside E j w)) :
    f i (inside K i w) (outside E i w) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, j = i + n := ⟨(j - i).toNat, by omega⟩
  subst j
  induction n with
  | zero => simpa using h
  | succ n ih =>
    let j : ℤ := i + (n + 1 : ℕ)
    have hj' : 1 - (B : ℤ) < j := by dsimp [j]; omega
    obtain ⟨h1, h2, h3, h4⟩ := valid j hj' hj
    obtain ⟨x, hx, y, hy, hX, hY⟩ := chain_step K E j w h1 h2 h3 h4
    have g := nest j hj' hj _ _ x y hx hy h
    rw [← hX, ← hY, show j - 1 = i + n by dsimp [j]; ring] at g
    exact ih (by omega) (by omega) g

/-- The accepted real ranks form precisely the interval from the dummy rank
to the cutoff, excluding the dummy itself. -/
theorem cutoff_iff {m N B L : ℕ} {K E : ℤ} {f : Test m N}
    (nest : Nested B L f) (w : Orders m N)
    (valid : ∀ j : ℤ, 1 - (B : ℤ) < j → j ≤ L →
      0 ≤ K + j - 1 ∧ K + j - 1 < m ∧ 0 ≤ E - j ∧ E - j < N)
    {j : ℤ} (hj : -(B : ℤ) < j) (hL : j ≤ L) :
    j ≤ cutoff B L K E f w ↔ f j (inside K j w) (outside E j w) := by
  classical
  let A := (Ioc (-(B : ℤ)) L).filter fun i => f i (inside K i w) (outside E i w)
  change j ≤ -(B : ℤ) + (A.card : ℤ) ↔ _
  constructor
  · intro h
    by_contra hj'
    have sub : A ⊆ Ioc (-(B : ℤ)) (j - 1) := by
      intro i hi
      obtain ⟨⟨hi1, hi2⟩, hf⟩ := mem_filter.1 hi |>.imp_left mem_Ioc.1
      have hlt : i < j := lt_of_not_ge fun k =>
        hj' (accepted_below nest w valid hj k hi2 hf)
      exact mem_Ioc.2 ⟨hi1, by omega⟩
    have hc := card_le_card sub
    rw [Int.card_Ioc] at hc
    omega
  · intro h
    have sub : Ioc (-(B : ℤ)) j ⊆ A := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := mem_Ioc.1 hi
      exact mem_filter.2 ⟨mem_Ioc.2 ⟨hi1, hi2.trans hL⟩,
        accepted_below nest w valid hi1 hi2 hL h⟩
    have hc := card_le_card sub
    rw [Int.card_Ioc] at hc
    omega

theorem cutoff_bounds {m N : ℕ} (B L : ℕ) (K E : ℤ) (f : Test m N)
    (w : Orders m N) : -(B : ℤ) ≤ cutoff B L K E f w ∧ cutoff B L K E f w ≤ L := by
  classical
  unfold cutoff
  have h := card_filter_le (s := Ioc (-(B : ℤ)) L)
    (p := fun j => f j (inside K j w) (outside E j w))
  rw [Int.card_Ioc] at h
  omega

open Last.Sc in
/-- Reading the chain downwards makes the cutoff a stopping time.
The map u can be the identity or a fixed relabelling of the chain.
The read history must determine the current row of the chosen chain. -/
theorem cutoff_stopping {m N B L : ℕ} {K E : ℤ} {f : Test m N}
    {G : Type*} [Group G] [MulAction G (Orders m N)]
    (A : ℕ → Subgroup G) (u : Orders m N → Orders m N) (nest : Nested B L f)
    (valid : ∀ j : ℤ, 1 - (B : ℤ) < j → j ≤ L →
      0 ≤ K + j - 1 ∧ K + j - 1 < m ∧ 0 ≤ E - j ∧ E - j < N)
    (seen : ∀ i, ∀ s ∈ A i, ∀ w,
      inside K ((L : ℤ) - i) (u (s • w)) = inside K ((L : ℤ) - i) (u w) ∧
      outside E ((L : ℤ) - i) (u (s • w)) = outside E ((L : ℤ) - i) (u w)) :
    Stop A (fun w => ((L : ℤ) - cutoff B L K E f (u w)).toNat) := by
  intro i s hs w
  let j : ℤ := (L : ℤ) - i
  have t (v : Orders m N) :
      ((L : ℤ) - cutoff B L K E f (u v)).toNat ≤ i ↔
        j ≤ cutoff B L K E f (u v) := by dsimp [j]; omega
  rw [t, t]
  by_cases h : -(B : ℤ) < j
  · have hL : j ≤ L := by dsimp [j]; omega
    rw [cutoff_iff nest _ valid h hL, cutoff_iff nest _ valid h hL]
    obtain ⟨hI, hO⟩ := seen i s hs w
    change f j (inside K j (u (s • w))) (outside E j (u (s • w))) ↔
      f j (inside K j (u w)) (outside E j (u w))
    rw [hI, hO]
  · exact iff_of_true
      ((not_lt.1 h).trans (cutoff_bounds B L K E f _).1)
      ((not_lt.1 h).trans (cutoff_bounds B L K E f _).1)

end Exchange
