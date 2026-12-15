module

public import Fusible.CellErasure

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.MarkGain
open GapA2 Cell EnxLimit
open Theorem6 (bit bit_pos bit_succ Digits Ordered Word Point value endBit)
noncomputable section

/-! Every bound below has an actual trace. Its indices record lower
bounds on elapsed steps and precision gain. -/

def WalkBound (x y : ℚ) (K steps gain : ℕ) : Prop :=
  ∀ n, K ≤ hmax x + 1 + n →
    ∃ d m, CellTrace (y + 1) (cellR x n) d (cellR y m) ∧
      steps ≤ d ∧ hmax x + 1 + n + gain ≤ hmax y + 1 + m

theorem WalkBound.trans {x y z : ℚ} {K d e g h : ℕ}
    (u : WalkBound x y K d g) (v : WalkBound y z K e h) (zy : z ≤ y) :
    WalkBound x z K (d + e) (g + h) := by
  intro n cap
  obtain ⟨p, i, left, dp, gi⟩ := u n cap
  obtain ⟨q, m, right, eq, hm⟩ := v i (by omega)
  exact ⟨p + q, m, (left.lower (by linarith : z + 1 ≤ y + 1)).append right, by omega, by omega⟩

theorem WalkBound.weaken {x y : ℚ} {K d e g h : ℕ} (u : WalkBound x y K d g)
    (de : e ≤ d) (gh : h ≤ g) : WalkBound x y K e h := by
  intro n cap
  obtain ⟨p, m, trace, time, prec⟩ := u n cap
  exact ⟨p, m, trace, by omega, by omega⟩

/-- One real departure followed by a grid visit. The price is applied
at the arrival precision, which can be much finer than the list grid. -/
theorem depart {x y : ℚ} {K g : ℕ} (lx : Limit x) (fy : IsFusible y)
    (gy : EnxLimit.Grid y K) (lt : y < x)
    (price : ∀ p, hmax x < p → p + g ≤ hmax (x - bit p) + 1) :
    WalkBound x y K 1 g := by
  intro n cap
  let p := hmax x + 1 + n
  have gx : EnxLimit.Grid x p := Splits.gridF lx.1 (by unfold p; omega)
  have f := limit_sub_grid lx.1 lx.2.1 lx.2.2 gx
  have gap : y + bit p ≤ x := gStep (gUp gy cap) gx lt
  have le : y ≤ x - bit p := by linarith
  have gain := price p (by unfold p; omega)
  change IsFusible (x - bit p) at f
  obtain ⟨d, m, trace, prec, _⟩ := grid_visit_trace fy f fy.nonneg le 0 K gy (by omega)
  have step : T (cellR x n) = cellR (x - bit p) 0 := by
    rw [T_cellR lx.1]
    unfold cellR p bit gapOf
    ring
  have start : y + 1 ≤ cellR x n := by
    have h := div_le_self (gapOf_pos x).le (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) : 1 ≤ (2:ℚ)^n)
    unfold cellR
    linarith
  exact ⟨d + 1, m, .step start (by rw [step]; exact trace), by omega, by unfold p at gain prec; omega⟩

/-- An unpriced limit still contributes one place. -/
theorem depart_limit {x y : ℚ} {K : ℕ} (lx : Limit x) (fy : IsFusible y)
    (gy : EnxLimit.Grid y K) (lt : y < x) : WalkBound x y K 1 1 := by
  apply depart lx fy gy lt
  intro p hp
  obtain ⟨n, eq⟩ := Nat.exists_eq_add_of_le (show hmax x + 1 ≤ p by omega)
  have fp := limit_sub_grid lx.1 lx.2.1 lx.2.2 (Splits.gridF lx.1 hp.le)
  rw [show p = hmax x + n + 1 by omega] at fp ⊢
  exact Nat.add_le_add_right (sub_grid_unit_height lx.1 n fp) 1

/-- Data about a single number only. No trajectory is part of this predicate. -/
def Mark (x : ℚ) (K g : ℕ) : Prop :=
  Limit x ∧ EnxLimit.Grid x K ∧ ∀ p, hmax x < p → hmax (x - bit p) + 1 = p + g

theorem Mark.to_grid {x y : ℚ} {K g : ℕ} (mx : Mark x K g) (fy : IsFusible y)
    (gy : EnxLimit.Grid y K) (lt : y < x) : WalkBound x y K 1 g :=
  depart mx.1 fy gy lt fun p hp => (mx.2.2 p hp).ge


/-- Append at the actual departure precision p, after the last existing
digit. The appended word always has at least two digits. -/
theorem digit_mark {i K g : ℕ} {r : Word} (w : Digits (i :: r))
    (short : r.length ≤ i) (grid : endBit (i :: r) ≤ K) (cost : g + r.length = i + 1) :
    Mark (Point 1 (i :: r)) K g := by
  have law := Theorem6.level_one_height w
  have lim : Limit (Point 1 (i :: r)) := law.2.1.mpr (by simp; omega)
  have last : endBit (i :: r) ≤ hmax (Point 1 (i :: r)) := by
    rw [law.2.2 lim.1]
    simp only [List.length_cons]
    split <;> omega
  refine ⟨lim, ?_, ?_⟩
  · have digits := Theorem6.value_grid (w := i :: r) (K := K)
      (fun j hj => (Theorem6.endBit_bound w.1 j hj).trans grid)
    unfold Point
    rw [Nat.cast_one]
    exact gSub (gAdd (gOne _) (gOne _)) digits
  intro p hp
  have more : Digits ((i :: r) ++ [p]) := by
    refine ⟨List.pairwise_append.mpr ⟨w.1, by simp, ?_⟩, ?_⟩
    · intro j hj k hk
      simp only [List.mem_singleton] at hk
      subst k
      exact (Theorem6.endBit_bound w.1 j hj).trans_lt (last.trans_lt hp)
    · intro k hk
      rcases List.mem_append.mp hk with old | new
      · exact w.2 k old
      · simp only [List.mem_singleton] at new
        omega
  have eq : Point 1 (i :: r) - bit p = Point 1 (i :: (r ++ [p])) := by
    change _ = Point 1 ((i :: r) ++ [p])
    unfold Point
    rw [Theorem6.value_append]
    simp only [Theorem6.value_cons, Theorem6.value_nil]
    ring
  have endp : endBit (i :: (r ++ [p])) = p := by
    change endBit ((i :: r) ++ [p]) = p
    rw [endBit, List.getLastD_eq_getLast?, List.getLast?_append]
    simp
  have len : (i :: (r ++ [p])).length = r.length + 2 := by simp
  have nextLaw := Theorem6.level_one_height (a := i) (r := r ++ [p]) more
  rw [eq, nextLaw.2.2 (nextLaw.1.mpr (by omega)), len, if_neg (by omega), endp]
  omega

theorem single_mark {i K : ℕ} (pos : 0 < i) (cap : i ≤ K) :
    Mark (2 - bit i) K (i + 1) := by
  have w : Digits [i] := by simp [Digits, Ordered, pos]
  rw [show 2 - bit i = Point 1 [i] by norm_num [Point]]
  exact digit_mark w (by simp) cap (by simp)

theorem pair_mark {i q K : ℕ} (pos : 0 < i) (lt : i < q) (cap : q ≤ K) :
    Mark (2 - bit i - bit q) K i := by
  have w : Digits [i,q] := by simp [Digits, Ordered, pos, lt, pos.trans lt]
  rw [show 2 - bit i - bit q = Point 1 [i,q] by norm_num [Point]; ring]
  exact digit_mark w (by simp; omega) cap (by simp)

theorem triple_mark {i q K : ℕ} (pos : 0 < i) (lt : i + 2 < q) (cap : q ≤ K) :
    Mark (2 - bit (i+1) - bit (i+2) - bit q) K i := by
  have w : Digits [i+1,i+2,q] := by simp [Digits, Ordered]; omega
  rw [show 2 - bit (i+1) - bit (i+2) - bit q = Point 1 [i+1,i+2,q] by norm_num [Point]; ring]
  exact digit_mark w (by simp; omega) cap (by simp)

/-- Visit z-bit K,..., z-bit r in this order, then finish at y.
Each successive base is strictly smaller. The recursive tail starts
at the cell and index actually reached by the previous segment. -/
theorem tail_walk {z y : ℚ} {r K g : ℕ} (fy : IsFusible y) (gy : EnxLimit.Grid y K)
    (clear : y < z - bit r) (marks : ∀ q, r ≤ q → q ≤ K → Mark (z - bit q) K g)
    (k : ℕ) (lo : r ≤ k) (hi : k ≤ K) :
    WalkBound (z - bit k) y K (k - r + 1) ((k - r + 1) * g) := by
  induction k, lo using Nat.le_induction with
  | base =>
    simpa using (marks r le_rfl hi).to_grid fy gy clear
  | succ k rk rec =>
    have mk := marks k rk (by omega)
    have before : z - bit k < z - bit (k + 1) :=
      sub_lt_sub_left (Theorem6.bit_lt (Nat.lt_succ_self k)) z
    have step := (marks (k+1) (by omega) hi).to_grid mk.1.1 mk.2.1 before
    have rest := rec (by omega)
    have bound : y ≤ z - bit k := by linarith [Theorem6.bit_le rk]
    apply (step.trans rest bound).weaken
    · omega
    · rw [show k+1-r+1 = k-r+1+1 by omega, Nat.succ_mul]
      omega

/-- Include the leading mark z exactly once. -/
theorem list_walk {z y : ℚ} {r K g h : ℕ} (fy : IsFusible y) (gy : EnxLimit.Grid y K)
    (clear : y < z - bit r) (cap : r ≤ K) (head : Mark z K h)
    (marks : ∀ q, r ≤ q → q ≤ K → Mark (z - bit q) K g) :
    WalkBound z y K (1 + (K-r+1)) (h + (K-r+1)*g) := by
  have top := marks K cap le_rfl
  have step := head.to_grid top.1.1 top.2.1 (sub_lt_self _ (bit_pos K))
  exact step.trans (tail_walk fy gy clear marks K cap le_rfl) (by linarith [Theorem6.bit_le cap])


/-- A run is occupied and no finite part can reach a higher limit. -/
theorem run_facts {a : ℚ} (fa : IsFusible a) (j : ℕ) :
    IsFusible (S^[j] a) ∧ hmax (S^[j] a) = hmax a + j ∧
      a ≤ S^[j] a ∧ ∀ z, Limit z → a < z → S^[j] a < z := by
  induction j with
  | zero => exact ⟨fa, rfl, le_rfl, fun _ _ h => h⟩
  | succ j rec =>
    obtain ⟨f, h, le, before⟩ := rec
    rw [Function.iterate_succ_apply']
    have inc : S^[j] a < S (S^[j] a) := lt_add_of_pos_right _ (gapOf_pos _)
    refine ⟨(succ_eq f).1, (hmax_succ f).trans (by rw [h]; rfl), le.trans inc.le, ?_⟩
    intro z lz az
    exact lt_of_not_ge fun bad => (not_lt_of_ge (Theorem6.limit_le_pred lz f bad)) (before z lz az)

/-- Second list with its exact count and guaranteed gain. The lowest mark
is a limit, so strict clearance at the core suffices for the whole run. -/
theorem second_list {i K : ℕ} (pos : 0 < i) (cap : i + 3 ≤ K) {y : ℚ}
    (fy : IsFusible y) (gy : EnxLimit.Grid y K)
    (clear : y < 2 - bit (i+1) - bit (i+2) - bit (i+3)) :
    WalkBound (2 - bit (i+1) - bit (i+2)) y K (K-i-1) (i+1+(K-i-2)*i) := by
  have head := pair_mark (i := i+1) (q := i+2) (by omega) (by omega) (show i+2 ≤ K by omega)
  have w := list_walk fy gy clear cap head (fun q lo hi => triple_mark pos lo hi)
  rwa [show 1+(K-(i+3)+1) = K-i-1 by omega, show K-(i+3)+1 = K-i-2 by omega] at w

theorem seven_fourths_height : hmax (7/4) = 6 := by
  have w : Digits [2] := by simp [Digits, Ordered]
  have law := Theorem6.level_one_height w
  rw [show (7/4:ℚ) = Point 1 [2] by norm_num [Point, bit], law.2.2 (law.1.mpr (by decide))]
  rfl

theorem seven_fourths_mark {K : ℕ} (cap : 2 ≤ K) : Mark (7/4) K 3 := by
  convert single_mark (by decide : 0 < 2) cap using 1
  norm_num [bit]

/-- Repair at a = 3/2. The second list gives K-1, and the separate
departure from 7/4 gives exactly three. The mark 3/2 is never used. -/
theorem three_halves_bound {K : ℕ} (cap : 4 ≤ K) (j : ℕ)
    (grid : EnxLimit.Grid (S^[j] (3/2)) K) :
    WalkBound (7/4) (S^[j] (3/2)) K (K-1) (K+2) := by
  have start := seven_fourths_mark (show 2 ≤ K by omega)
  have head := pair_mark (by decide : 0 < 2) (by decide : 2 < 3) (show 3 ≤ K by omega)
  have last := triple_mark (by decide : 0 < 1) (by decide : 1+2 < 4) cap
  have core : IsFusible (3/2) := by
    convert (single_mark (by decide : 0 < 1) (show 1 ≤ K by omega)).1.1 using 1
    norm_num [bit]
  obtain ⟨fy, _, _, below⟩ := run_facts core j
  have clear := below _ last.1 (by norm_num [bit])
  have tail := second_list (by decide : 0 < 1) cap fy grid clear
  have first := start.to_grid head.1.1 head.2.1 (by norm_num [bit])
  have w := first.trans tail (by linarith [bit_pos 4])
  apply w.weaken <;> omega

theorem three_halves_walk (n j : ℕ)
    (grid : EnxLimit.Grid (S^[j] (3/2)) (hmax (7/4) + 1 + n)) :
    let K := hmax (7/4) + 1 + n
    ∃ d m, CellTrace (S^[j] (3/2) + 1) (cellR (7/4) n) d (cellR (S^[j] (3/2)) m) ∧
      K - 1 ≤ d ∧ 2*K+2 ≤ hmax (S^[j] (3/2)) + 1 + m := by
  intro K
  have h := seven_fourths_height
  have cap : 4 ≤ K := by unfold K; omega
  obtain ⟨d, m, path, time, prec⟩ := three_halves_bound cap j grid n le_rfl
  exact ⟨d, m, path, time, by unfold K at *; omega⟩

/-- First list. Its i=1 instance also handles the gate, with 3/2
as the head itself and the tail starting at q=2 instead of 3. -/
theorem first_list {i r K : ℕ} (pos : 0 < i) (lt : i < r) (cap : r ≤ K) {y : ℚ}
    (fy : IsFusible y) (gy : EnxLimit.Grid y K) (clear : y < 2 - bit i - bit r) :
    WalkBound (2 - bit i) y K (1+(K-r+1)) (i+1+(K-r+1)*i) :=
  list_walk fy gy clear cap (single_mark pos (by omega))
    (fun q lo hi => pair_mark pos (lt.trans_le lo) hi)

theorem one_bound {K : ℕ} (cap : 2 ≤ K) (j : ℕ)
    (grid : EnxLimit.Grid (S^[j] 1) K) :
    WalkBound (3/2) (S^[j] 1) K K (K+1) := by
  obtain ⟨fy, _, _, below⟩ := run_facts R2.one_fus j
  have last := pair_mark (by decide : 0 < 1) (by decide : 1 < 2) cap
  have clear := below _ last.1 (by norm_num [bit])
  rw [show (3/2:ℚ) = 2 - bit 1 by norm_num [bit]]
  apply (first_list (by decide : 0 < 1) (by decide : 1 < 2) cap fy grid clear).weaken <;> omega


/-! Recover the leading column and minimum precision from the occupied
points. No numerical lower bound on K is an input to the exit theorem. -/

theorem digit_span {i : ℕ} {r : Word} (ord : Ordered (i :: r)) :
    i + r.length ≤ endBit (i :: r) := by
  induction r generalizing i with
  | nil => simp
  | cons j r rec =>
    have lt : i < j := (List.pairwise_cons.mp ord).1 j (by simp)
    have tail := rec (List.pairwise_cons.mp ord).2
    have eq : endBit (i :: j :: r) = endBit (j :: r) := by simp [endBit]
    rw [eq, List.length_cons]
    omega

theorem level_word {x : ℚ} (fx : IsFusible x) (lo : 1 < x) (hi : x < 2) :
    ∃ i r, Digits (i :: r) ∧ Point 1 (i :: r) = x := by
  have grid : EnxLimit.Grid (2 - x) (hmax x) :=
    gSub (by simpa only [one_add_one_eq_two] using gAdd (gOne (hmax x)) (gOne (hmax x))) (Splits.gridF fx le_rfl)
  obtain ⟨w, ord, eq, range⟩ := Theorem6.digits_of_grid (hmax x) 0 (2 - x)
    (by simpa using grid) (by linarith) (by norm_num [bit]; linarith)
  cases w with
  | nil => rw [Theorem6.value_nil] at eq; linarith
  | cons i r =>
    have w : Digits (i :: r) := ⟨ord, fun j hj => (range j hj).1⟩
    have point : Point 1 (i :: r) = x := by unfold Point; rw [eq]; push_cast; ring
    exact ⟨i, r, w, point⟩

theorem height_band {x : ℚ} (fx : IsFusible x) (lo : 1 < x) (hi : x < 2) :
    ∃ i, 0 < i ∧ bit i ≤ 2 - x ∧ 2 - x < 2 * bit i ∧ 2*i+1 ≤ hmax x := by
  obtain ⟨i, r, w, point⟩ := level_word fx lo hi
  have eq : value (i :: r) = 2 - x := by unfold Point at point; push_cast at point; linarith
  have bounds := Theorem6.head_bounds w.1
  rw [eq] at bounds
  refine ⟨i, w.2 i (by simp), bounds.1, bounds.2, ?_⟩
  have span := digit_span w.1
  rw [← point, (Theorem6.level_one_height w).2.2 (point.symm ▸ fx), List.length_cons]
  split <;> omega

theorem start_limit {a : ℚ} (la : Limit a) (lo : 1 ≤ a) (hi : a < 2) :
    Limit ((a + 2) / 2) ∧ hmax a + 1 ≤ hmax ((a + 2) / 2) := by
  have leg : |a - 1| < 1 := by rw [abs_lt]; constructor <;> linarith
  have tree := FusH.fuse _ _ _ _ (fusH_hmax la.1) (fusH_hmax R2.one_fus) leg
  rw [show (a + 2) / 2 = (a + 1 + 1) / 2 by ring]
  exact ⟨⟨tree.isFusible, by linarith, R2.limit_fuse_ns la.1 la.2.1 la.2.2 R2.one_fus leg⟩,
    (Nat.succ_le_succ (le_max_left _ _)).trans (le_hmax tree)⟩

theorem start_column {a : ℚ} (la : Limit a) (lo : 1 < a) (hi : a < 2) :
    ∃ i, 0 < i ∧ bit i ≤ 2 - a ∧ 2 - a < 2 * bit i ∧
      2*i+1 ≤ hmax a ∧ 2*i+3 ≤ hmax ((a+2)/2) := by
  obtain ⟨i, pos, l, u, h⟩ := height_band la.1 lo hi
  obtain ⟨j, _, jl, _, hj⟩ := height_band (start_limit la lo.le hi).1.1
    (by linarith) (by linarith)
  have lt : i < j := by
    by_contra! bad
    linarith [Theorem6.bit_le bad]
  exact ⟨i, pos, l, u, h, by omega⟩

/-- The deficit of Y is the deficit of the limit a shifted one place.
It has the same weight and a later leading bit, so Y itself gains at
least two places. This accounts for one more place than requires. -/
theorem start_gain {a : ℚ} (la : Limit a) (lo : 1 < a) (hi : a < 2) :
    ∀ p, hmax ((a+2)/2) < p → p+2 ≤ hmax ((a+2)/2 - bit p) + 1 := by
  obtain ⟨i, r, w, point⟩ := level_word la.1 lo hi
  have len := (Theorem6.level_one w).2.mp (point.symm ▸ la)
  rw [List.length_cons] at len
  have shift : Digits ((i :: r).map (· + 1)) := by
    refine ⟨Theorem6.ordered_map_succ w.1, ?_⟩
    intro k hk
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hk
    omega
  have eq : Point 1 ((i :: r).map (· + 1)) = (a + 2) / 2 := by
    unfold Point at point ⊢
    rw [Theorem6.value_map_succ]
    push_cast at point ⊢
    linarith
  have mark := digit_mark (i := i+1) (r := r.map (· + 1)) (g := i+2-r.length)
    shift (by rw [List.length_map]; omega) le_rfl (by rw [List.length_map]; omega)
  simp only [List.map_cons] at eq
  rw [← eq]
  intro p hp
  rw [mark.2.2 p hp]
  omega

theorem depart_start {a y : ℚ} {K : ℕ} (la : Limit a) (lo : 1 < a) (hi : a < 2)
    (fy : IsFusible y) (gy : EnxLimit.Grid y K) (lt : y < (a+2)/2) :
    WalkBound ((a+2)/2) y K 1 2 :=
  depart (start_limit la lo.le hi).1 fy gy lt (start_gain la lo hi)

/-- Count inclusive endpoints. The expression uses multiplication in
the order in which the recursive trace accumulates the gains. -/
theorem first_sum {K i : ℕ} (pos : 0 < i) (cap : 2*i+4 ≤ K) :
    K ≤ i+1+(K-(i+2)+1)*i ∧ 5 ≤ K-i := by
  have h := Nat.mul_le_mul_left (K-(i+2)+1) (show 1 ≤ i by omega)
  rw [Nat.mul_one] at h
  omega

theorem second_sum {K i : ℕ} (pos : 2 ≤ i) (cap : 2*i+4 ≤ K) :
    K ≤ i+1+(K-i-2)*i ∧ 5 ≤ K-i := by
  have h := Nat.mul_le_mul_left (K-i-2) pos
  omega


/-- The first list starts strictly below Y. Equality at the
split between the two lists belongs here, including a=5/4. -/
theorem wide_walk {a : ℚ} (la : Limit a) (lo : 1 < a) (hi : a < 2)
    {i K : ℕ} (pos : 0 < i) (cap : 2*i+4 ≤ K)
    (wide : 3 * bit i / 2 ≤ 2 - a) (upper : 2 - a < 2 * bit i)
    (j : ℕ) (grid : EnxLimit.Grid (S^[j] a) K) :
    WalkBound ((a+2)/2) (S^[j] a) K (K-i) (K+2) := by
  have head := single_mark pos (show i ≤ K by omega)
  have last := pair_mark pos (show i < i+2 by omega) (show i+2 ≤ K by omega)
  obtain ⟨fy, _, _, below⟩ := run_facts la.1 j
  have clear := below _ last.1 (by
    rw [bit_succ (i+1), bit_succ i]
    linarith [bit_pos i])
  have marks := first_list pos (show i < i+2 by omega) (by omega) fy grid clear
  have step := depart_start la lo hi head.1.1 head.2.1 (by linarith)
  have w := step.trans marks (by linarith [bit_pos (i+2)])
  have gain := (first_sum pos cap).1
  apply w.weaken <;> omega

/-- At i=1, a strictly below 3/2 permits one more mark *after* the
second list. The equality case uses three_halves_bound instead. -/
theorem narrow_one {a : ℚ} (la : Limit a) (lo : 1 < a) (lt : a < 3/2)
    (narrow : 2 - a < 3 * bit 1 / 2) {K : ℕ} (cap : 4 ≤ K)
    (j : ℕ) (grid : EnxLimit.Grid (S^[j] a) K) :
    WalkBound ((a+2)/2) (S^[j] a) K (K-1) (K+2) := by
  have extra : Mark (3/2) K 2 := by
    convert single_mark (by decide : 0 < 1) (show 1 ≤ K by omega) using 1
    norm_num [bit]
  obtain ⟨fy, _, _, below⟩ := run_facts la.1 j
  have clear := below _ extra.1 lt
  have last := extra.to_grid fy grid clear
  have marks := second_list (by decide : 0 < 1) cap extra.1.1 extra.2.1 (by norm_num [bit])
  have head := pair_mark (by decide : 0 < 2) (by decide : 2 < 3) (show 3 ≤ K by omega)
  have step := depart_limit (start_limit la lo.le (by linarith)).1 head.1.1 head.2.1
    (by norm_num [bit] at narrow ⊢; linarith)
  have w := (step.trans marks (by norm_num [bit])).trans last clear.le
  apply w.weaken <;> omega

theorem narrow_walk {a : ℚ} (la : Limit a) (lo : 1 < a) (hi : a < 2)
    {i K : ℕ} (pos : 0 < i) (cap : 2*i+4 ≤ K)
    (lower : bit i ≤ 2 - a) (narrow : 2 - a < 3 * bit i / 2)
    (j : ℕ) (grid : EnxLimit.Grid (S^[j] a) K) :
    WalkBound ((a+2)/2) (S^[j] a) K (K-i) (K+2) := by
  by_cases one : i = 1
  · subst i
    have bound : a ≤ 3/2 := by norm_num [bit] at lower; linarith
    rcases bound.eq_or_lt with eq | lt
    · subst a
      rw [show ((3/2:ℚ)+2)/2 = 7/4 by norm_num]
      exact (three_halves_bound (by omega) j grid).weaken le_rfl (by omega)
    · exact (narrow_one la lo lt narrow (by omega) j grid).weaken le_rfl (by omega)
  have head := pair_mark (show 0 < i+1 by omega) (show i+1 < i+2 by omega)
    (show i+2 ≤ K by omega)
  have last := triple_mark pos (show i+2 < i+3 by omega) (show i+3 ≤ K by omega)
  obtain ⟨fy, _, _, below⟩ := run_facts la.1 j
  have clear := below _ last.1 (by
    rw [bit_succ (i+2), bit_succ (i+1), bit_succ i]
    linarith [bit_pos i])
  have marks := second_list pos (by omega) fy grid clear
  have step := depart_start la lo hi head.1.1 head.2.1 (by
    rw [bit_succ (i+1), bit_succ i]
    linarith)
  have w := step.trans marks (by linarith [bit_pos (i+3)])
  have gain := (second_sum (by omega : 2 ≤ i) cap).1
  apply w.weaken <;> omega

/-- The general exit. The actual walk starts at the indicated cell over
Y itself. The only run alignment needed is membership in grid K. -/
theorem mark_walk {a : ℚ} (la : Limit a) (lo : 1 < a) (hi : a < 2) (n j : ℕ)
    (grid : EnxLimit.Grid (S^[j] a) (hmax ((a+2)/2) + 1 + n)) :
    let K := hmax ((a+2)/2) + 1 + n
    ∃ d m, CellTrace (S^[j] a + 1) (cellR ((a+2)/2) n) d (cellR (S^[j] a) m) ∧
      5 ≤ d ∧ 2*K+2 ≤ hmax (S^[j] a) + 1 + m := by
  intro K
  obtain ⟨i, pos, lower, upper, _, height⟩ := start_column la lo hi
  have cap : 2*i+4 ≤ K := by unfold K; omega
  have bound : WalkBound ((a+2)/2) (S^[j] a) K (K-i) (K+2) := by
    rcases le_or_gt (3 * bit i / 2) (2 - a) with wide | narrow
    · exact wide_walk la lo hi pos cap wide upper j grid
    · exact narrow_walk la lo hi pos cap lower narrow j grid
  obtain ⟨d, m, walk, time, gain⟩ := bound n le_rfl
  exact ⟨d, m, walk, by omega, by unfold K at *; omega⟩


/-- Gate case, including every positive successor index j with the required
alignment. The leading mark is Y itself. -/
theorem one_walk (n j : ℕ) (grid : EnxLimit.Grid (S^[j] 1) (hmax (3/2) + 1 + n)) :
    let K := hmax (3/2) + 1 + n
    ∃ d m, CellTrace (S^[j] 1 + 1) (cellR (3/2) n) d (cellR (S^[j] 1) m) ∧
      K ≤ d ∧ 2*K+1 ≤ hmax (S^[j] 1) + 1 + m := by
  intro K
  have cap : 2 ≤ K := by unfold K; rw [RangeC.hmax_three_halves]; omega
  obtain ⟨d, m, path, time, prec⟩ := one_bound cap j grid n le_rfl
  exact ⟨d, m, path, time, by unfold K at *; omega⟩

/-- Alignment from the positive-run clock.
At j=0 the fusion height already suffices. -/
theorem exit_grid {a : ℚ} (la : Limit a) (lo : 1 ≤ a) (hi : a < 2) (j : ℕ)
    {M K : ℕ} (clock : 0 < j → hmax a + j + 1 ≤ M)
    (mk : M ≤ K) (valid : hmax ((a+2)/2) + 1 ≤ K) :
    EnxLimit.Grid (S^[j] a) K := by
  obtain ⟨f, h, _⟩ := run_facts la.1 j
  apply Splits.gridF f
  have bound := (start_limit la lo hi).2
  by_cases zero : j = 0
  · omega
  · have := clock (by omega)
    omega

/-- Equation (12) at lag zero. Keep the two caller inequalities explicit
before applying the stronger walk estimate. -/
theorem exit_arithmetic {K M σ j l d₀ δA δB : ℕ}
    (loss : δA + δB ≤ 1) (left : M + 1 ≤ K + δA)
    (right : σ + j ≤ K + 1 + δB) (time : l ≤ d₀ + K + 1) :
    M ≤ K ∧ M + σ - 1 ≤ 2*K ∧ l + σ ≤ l - 1 + K + 3 ∧ l + σ ≤ d₀ + 2*K + 3 := by
  omega

/-- From a real visit at Y, append the constructed trace. No requirement
on the earlier charts beyond the actual prefix. H = l + σ. -/
theorem exit_visit {a r : ℚ} (la : Limit a) (lo : 1 ≤ a) (hi : a < 2)
    (n j : ℕ) {M K σ l d₀ δA δB : ℕ}
    (visit : T^[d₀] r = cellR ((a+2)/2) n) (prec : K = hmax ((a+2)/2) + 1 + n)
    (clock : 0 < j → hmax a + j + 1 ≤ M)
    (loss : δA + δB ≤ 1) (left : M + 1 ≤ K + δA)
    (right : σ + j ≤ K + 1 + δB) (time : l ≤ d₀ + K + 1) :
    ∃ d m, T^[d₀+d] r = cellR (S^[j] a) m ∧
      CellTrace (S^[j] a + 1) (cellR ((a+2)/2) n) d (cellR (S^[j] a) m) ∧
      5 ≤ d ∧ M + σ ≤ hmax (S^[j] a) + 1 + m ∧
      l + σ ≤ d₀ + d + (hmax (S^[j] a) + 1 + m) := by
  obtain ⟨mk, price, _, total⟩ := exit_arithmetic loss left right time
  subst K
  have grid := exit_grid la lo hi j clock mk (by omega)
  have path : ∃ d m, CellTrace (S^[j] a + 1) (cellR ((a+2)/2) n) d (cellR (S^[j] a) m) ∧
      5 ≤ d ∧ 2*(hmax ((a+2)/2)+1+n)+1 ≤ hmax (S^[j] a) + 1 + m := by
    rcases lo.eq_or_lt with eq | gt
    · subst a
      rw [show ((1:ℚ)+2)/2 = 3/2 by norm_num] at grid ⊢
      obtain ⟨d, m, t, dt, g⟩ := one_walk n j grid
      exact ⟨d, m, t, by rw [RangeC.hmax_three_halves] at dt; omega, g⟩
    · obtain ⟨d, m, tr, time', price'⟩ := mark_walk la gt hi n j grid
      exact ⟨d, m, tr, time', by omega⟩
  obtain ⟨d, m, t, dt, g⟩ := path
  refine ⟨d, m, ?_, t, dt, by omega, by omega⟩
  rw [Nat.add_comm d₀ d, Function.iterate_add_apply, visit, t.at_end]


/-- At the first precision for a = 5/4, the first list ends at 11/8.
Even j=3 is on grid 6, and every such run clears that last mark. -/
theorem five_quarters_walk (j : ℕ) (small : j ≤ 3) :
    hmax (13/8) + 1 = 6 ∧ S^[j] (5/4) < 11/8 ∧
    ∃ d m, CellTrace (S^[j] (5/4) + 1) (cellR (13/8) 0) d (cellR (S^[j] (5/4)) m) ∧
      5 ≤ d ∧ 14 ≤ hmax (S^[j] (5/4)) + 1 + m := by
  have lim : Limit (5/4) := by
    convert (pair_mark (by decide : 0 < 1) (by decide : 1 < 2) le_rfl).1 using 1
    norm_num [bit]
  have ha : hmax (5/4) = 3 := by
    have h := SE1.lim_full R2.one_fus R2.one_lim.1 R2.one_lim.2
    rw [R2.gapOf_one, R2.hmax_one_eq] at h
    norm_num at h
    exact h
  have hy : hmax (13/8) = 5 := by
    have w : Digits [2,3] := by norm_num [Digits, Ordered]
    have law := Theorem6.level_one_height w
    rw [show (13/8:ℚ) = Point 1 [2,3] by norm_num [Point, bit], law.2.2 (law.1.mpr (by decide))]
    rfl
  have last : Limit (11/8) := by
    convert (pair_mark (by decide : 0 < 1) (by decide : 1 < 3) le_rfl).1 using 1
    norm_num [bit]
  obtain ⟨fy, h, _, below⟩ := run_facts lim.1 j
  have eq : ((5/4:ℚ)+2)/2 = 13/8 := by norm_num
  have grid : EnxLimit.Grid (S^[j] (5/4)) (hmax ((5/4+2)/2) + 1 + 0) :=
    Splits.gridF fy (by rw [eq, hy]; omega)
  have path := mark_walk lim (by norm_num) (by norm_num) 0 j grid
  rw [eq, hy] at path
  exact ⟨by omega, below _ last (by norm_num), path⟩


end

#print axioms WalkBound.trans
#print axioms WalkBound.weaken
#print axioms depart
#print axioms depart_limit
#print axioms Mark.to_grid
#print axioms digit_mark
#print axioms single_mark
#print axioms pair_mark
#print axioms triple_mark
#print axioms tail_walk
#print axioms list_walk
#print axioms run_facts
#print axioms second_list
#print axioms seven_fourths_height
#print axioms seven_fourths_mark
#print axioms three_halves_bound
#print axioms three_halves_walk
#print axioms first_list
#print axioms one_bound
#print axioms digit_span
#print axioms level_word
#print axioms height_band
#print axioms start_limit
#print axioms start_column
#print axioms start_gain
#print axioms depart_start
#print axioms first_sum
#print axioms second_sum
#print axioms wide_walk
#print axioms narrow_one
#print axioms narrow_walk
#print axioms mark_walk
#print axioms one_walk
#print axioms exit_grid
#print axioms exit_arithmetic
#print axioms exit_visit
#print axioms five_quarters_walk

end FusibleNumber.TheoremC.HeightBridge.EB.MarkGain
