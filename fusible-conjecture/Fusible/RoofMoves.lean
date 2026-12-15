-- `RoofMoves`: the `Integration` slots TieMove and LastMove,
-- with roof loss and tie use absorbed.
module

public import Fusible.Integration
public import Fusible.Roofs
public import Fusible.InfiniteRankRounding
public import Fusible.UnconditionalOmegaNeighbors
public import Fusible.ExceptionalRoofCharacterization
public import Fusible.ExactOmegaHeight

@[expose] public section

/-! The width walk (`geometry`, `moves`, `last_scale`), the roof evolution and the
last-transition choice are proved here. -/
namespace FusibleNumber.TheoremC.HeightBridge.EB.L_roofmoves
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon
open Theorem6 (bit bit_pos bit_le bit_succ bit_lt)
open Integration
noncomputable section

variable {C n D k l : ℕ} {P v F g : ℚ}

/-! ## The discrete walk -/

/-- A property true at `a` and false at `b ≥ a` has a last true index before `b`. -/
theorem last_true (p : ℕ → Prop) {a b : ℕ} (hab : a ≤ b) (pa : p a) (pb : ¬ p b) :
    ∃ k, a ≤ k ∧ k < b ∧ p k ∧ ¬ p (k+1) := by
  by_contra hne
  push Not at hne
  have all : ∀ j, a + j ≤ b → p (a + j) := by
    intro j
    induction j with
    | zero => intro _; simpa using pa
    | succ j ih =>
      intro hj
      have e : a + (j+1) = a + j + 1 := by omega
      rw [e]
      exact hne (a + j) (by omega) (by omega) (ih (by omega))
  have e : a + (b - a) = b := by omega
  have := all (b - a) (by omega)
  rw [e] at this
  exact pb this

/-! ## Roof facts -/

/-- A finer infinite roof rounds up to an infinite coarser one. -/
theorem roof_inf_coarse (x : ℚ) {j k : ℕ} (h : j ≤ k)
    (r : InfiniteLeftRank (Joint.roofAt x k)) : InfiniteLeftRank (Joint.roofAt x j) := by
  refine infinite_rank_round_up_unconditional r (Joint.roof_grid x j) (Joint.roof_anti x h) ?_
  have a := Joint.gridFloor_le x j
  have b := Joint.lt_roof x k
  unfold Joint.roofAt at b ⊢
  linarith

/-- At a transition from an infinite roof to a finite one the former is exact omega,
by the previous-half-tick criterion. -/
theorem exact_of_drop {x : ℚ} (x2 : 2 < x) (fx : IsFusible x) (gx : EnxLimit.Grid x k)
    (rank : InfiniteLeftRank x) (fin : ¬ InfiniteLeftRank (x - bit (k+1))) : ExactOmega x :=
  ⟨rank, fun acc => fin ((infinite_accumulation_iff_previous_half_tick x2 fx gx).mp acc)⟩

/-- The u-tick roof of a height-H successor is finite: a rank-zero point of exact
depth H has no infinite neighbor one u-tick to the right (exceptional height test). -/
theorem succ_roof_finite {x : ℚ} {H : ℕ} (ih : IH P) (fx : IsFusible x) (sx : IsSucc x)
    (x2 : 15/8 ≤ x) (H1 : 1 ≤ H) (gx : EnxLimit.Grid x H) (ng : ¬ EnxLimit.Grid x (H-1))
    (top : x + bit H ≤ P) : ¬ InfiniteLeftRank (x + bit H) := by
  obtain ⟨d, rfl⟩ : ∃ d, H = d + 1 := ⟨H-1, by omega⟩
  simp only [Nat.add_sub_cancel] at ng
  intro rank
  have nr : ¬ HasLeftRank (0+1) x := fun r => r.no_succ sx
  have := (finite_rank_of_infinite_exact_right_anchor ih (i := 0) x x2 d gx ng fx nr
    top rank).2.1
  omega

/-- An exact omega roof at most v+1 is strictly below P: equality would make P = v+1,
an accumulation of infinite ranks. -/
theorem below_parent {x : ℚ} (row : InputN C P v F g n) (ex : ExactOmega x)
    (le : x ≤ v + 1) : x < P := by
  have pv := Roofs.parent row
  rcases (le.trans pv).lt_or_eq with h | h
  · exact h
  · exfalso
    have xv : x = v + 1 := le_antisymm le (by rw [h]; exact pv)
    have acc := translate_accumulates row.iv.1 (by linarith [row.band] : (1:ℚ) < v)
    rw [← xv] at acc
    exact ex.2 acc

/-! ## Arithmetic of the offsets -/

theorem coef_lt {b H j : ℕ} (hj : j ≤ H) (h : (b:ℚ) * bit H < bit j) : b < 2^(H-j) := by
  rw [← Roofs.scale hj] at h
  have := lt_of_mul_lt_mul_right h (bit_pos H).le
  exact_mod_cast this

theorem coef_gt {b H j : ℕ} (hj : j ≤ H) (h : bit j < (b:ℚ) * bit H) : 2^(H-j) < b := by
  rw [← Roofs.scale hj] at h
  have := lt_of_mul_lt_mul_right h (bit_pos H).le
  exact_mod_cast this

/-- With `a+b = 2^(H-k)` and `b < 2^(H-k-1)`, `a ≥ 3`. -/
theorem three_le {a b H k : ℕ} (kh : k + 1 < H) (ab : a + b = 2^(H-k))
    (small : b < 2^(H-(k+1))) : 3 ≤ a := by
  have e : 2^(H-k) = 2 * 2^(H-(k+1)) := by
    rw [show H - k = H - (k+1) + 1 by omega, pow_succ]; ring
  have two : 2 ≤ 2^(H-(k+1)) := by
    have := Nat.pow_le_pow_right (show 2 > 0 by norm_num) (show 1 ≤ H - (k+1) by omega)
    simpa using this
  omega

/-- With `a+b = 2^(H-k)` and `b > 2^(H-k-1)`, `a < 2^(H-k-1)`. -/
theorem small_of {a b H k : ℕ} (kh : k + 1 < H) (ab : a + b = 2^(H-k))
    (large : 2^(H-(k+1)) < b) : a < 2^(H-k-1) := by
  have e : 2^(H-k) = 2 * 2^(H-(k+1)) := by
    rw [show H - k = H - (k+1) + 1 by omega, pow_succ]; ring
  rw [Nat.sub_sub]
  omega

theorem mul_bit (a : ℕ) (H : ℕ) : (a:ℚ) * bit H = (a:ℚ) / 2^H := by
  unfold bit; ring

/-! ## geometry in the Integration names -/

theorem geo (row : InputN C P v F g n) (w : CoarseMate.Width v (ref P v n) n (hmax g) D)
    (dk : D ≤ k) (kh : k < hmax g) :
    (hmax g = hmax F → tail P v g n = 0) ∧ v + 1 ≤ P ∧
    (∀ x, x = F ∨ x = g →
      2 ≤ gridFloor x k - bit k ∧ IsFusible (gridFloor x k) ∧
      gridFloor x k < x ∧ x < Joint.roofAt x k ∧ IsFusible (Joint.roofAt x k) ∧
      Joint.roofAt x k ≤ v + 1) ∧
    ∃ a b : ℕ, a % 2 = 1 ∧ b % 2 = 1 ∧ a + b = 2^(hmax g-k) ∧
      g = gridFloor g k + a * bit (hmax g) ∧ Joint.roofAt g k = g + b * bit (hmax g) ∧
      Joint.roofAt F k = F + a * bit (hmax g) - tail P v g n ∧
      F - tail P v g n = gridFloor F k + b * bit (hmax g) := by
  obtain ⟨_, _, tie, _, _, pv, arms, a, b, oa, ob, ab, _, h1, h2, h3, h4⟩ :=
    Roofs.geometry (k := k) row w dk kh
  exact ⟨tie, pv, arms, a, b, oa, ob, ab, h1, h2, h3, h4⟩

theorem last_roofs (row : InputN C P v F g n) (w : CoarseMate.Width v (ref P v n) n (hmax g) D) :
    Joint.roofAt g (hmax g - 1) = g + bit (hmax g) ∧
    Joint.roofAt F (hmax g - 1) = F + bit (hmax g) - tail P v g n := by
  obtain ⟨h1, h2⟩ := Roofs.last_scale row w
  exact ⟨h1, h2⟩

theorem width_D (w : CoarseMate.Width v (ref P v n) n (hmax g) D) :
    D + 2 ≤ hmax g ∧ hmax v + 1 + n ≤ D + 2 := by
  obtain ⟨_, _, h1, h2, _⟩ := w
  exact ⟨h1, h2⟩

theorem z_bounds (row : InputN C P v F g n) : 15/8 ≤ F ∧ 15/8 ≤ g := by
  have hZ : Z v = v + 2 * gapOf v := rfl
  have := gapOf_pos v
  constructor <;> linarith [row.high.1, row.high.2, row.band]

/-- The g roof at the last width H−1 is finite. -/
theorem g_last_finite (f : Failed C P v F g n)
    (w : CoarseMate.Width v (ref P v n) n (hmax g) D) :
    ¬ InfiniteLeftRank (Joint.roofAt g (hmax g - 1)) := by
  have row := f.row
  have wD := (width_D w).1
  obtain ⟨_, pv, arms, -⟩ := geo row w (k := hmax g - 1) (by omega) (by omega)
  have top := (arms g (.inr rfl)).2.2.2.2.2
  rw [(last_roofs row w).1] at top ⊢
  exact succ_roof_finite f.ih row.split.right row.sg (z_bounds row).2 (by omega)
    (Splits.gridF row.split.right le_rfl) (Roofs.exact_height row (by omega))
    (top.trans pv)

/-- The not-yet-moved roof at a finer width: if x's roof holds, its offset is below half. -/
theorem hold_small {x : ℚ} {b : ℕ} (kh : k + 1 ≤ hmax g) (ng : ¬ EnxLimit.Grid x (k+1))
    (hold : Joint.roofAt x (k+1) = Joint.roofAt x k)
    (roof : Joint.roofAt x k = x + b * bit (hmax g)) : b < 2^(hmax g-(k+1)) := by
  apply coef_lt kh
  have lt := Joint.gridFloor_lt ng
  have e : Joint.roofAt x (k+1) = gridFloor x (k+1) + bit (k+1) := rfl
  linarith

/-- A moved roof: its offset is above half. -/
theorem move_large {x : ℚ} {b : ℕ} (kh : k + 1 ≤ hmax g)
    (move : Joint.roofAt x (k+1) = Joint.roofAt x k - bit (k+1))
    (roof : Joint.roofAt x k = x + b * bit (hmax g)) : 2^(hmax g-(k+1)) < b := by
  apply coef_gt kh
  have lt := Joint.lt_roof x (k+1)
  linarith

/-! ## Tail representation (N = H at θ = 0, N = ν(θ) > H otherwise) -/

theorem tail_repr (f : Failed C P v F g n) : ∃ T N : ℕ,
    ((T = 0 ∧ N = hmax g) ∨ (T % 2 = 1 ∧ hmax g < N ∧ T < 2^(N-hmax g))) ∧
    tail P v g n = (T:ℚ)/2^N := by
  obtain ⟨lo, hi⟩ := tail_bounds P v g n
  rcases lo.eq_or_lt with h0 | pos
  · exact ⟨0, hmax g, .inl ⟨rfl, rfl⟩, by rw [← h0]; simp⟩
  obtain ⟨b, -, gb⟩ := tail_grid f
  obtain ⟨N, -, lg⟩ := Joint.exists_least gb
  have HN : hmax g < N := by
    by_contra h
    push Not at h
    have step := gStep (u := 0) (v := tail P v g n) ⟨0, by simp⟩ (gUp lg.1 h) pos
    unfold bit at hi
    linarith
  obtain ⟨z0, hZ⟩ := lg.1
  have p2 : (0:ℚ) < 2^N := by positivity
  have Zpos : 0 < z0 := by
    have : (0:ℚ) < z0 := by
      rw [hZ] at pos
      exact (div_pos_iff_of_pos_right p2).mp pos
    exact_mod_cast this
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N-1, by omega⟩
  have Zodd : z0 % 2 = 1 := by
    by_contra h
    obtain ⟨Z', hZ'⟩ : ∃ Z', z0 = 2 * Z' := ⟨z0 / 2, by omega⟩
    apply lg.2 M (by omega)
    refine ⟨Z', ?_⟩
    rw [hZ, hZ', pow_succ]
    push_cast
    ring
  obtain ⟨T, rfl⟩ := Int.eq_ofNat_of_zero_le Zpos.le
  have hT : tail P v g n = (T:ℚ)/2^(M+1) := by rw [hZ, Int.cast_natCast]
  refine ⟨T, M+1, .inr ⟨by omega, HN, ?_⟩, hT⟩
  have hi' : tail P v g n * 2^(hmax g) < 1 := by
    unfold bit at hi
    rwa [lt_div_iff₀ (by positivity)] at hi
  have Tq : (T:ℚ) = tail P v g n * 2^(M+1) := by
    rw [hT]; field_simp
  have e : (2:ℚ)^(M+1) = 2^(M+1-hmax g) * 2^(hmax g) := by
    rw [← pow_add]; congr 1; omega
  have key : (T:ℚ) * 2^(hmax g) < 2^(M+1-hmax g) * 2^(hmax g) := by
    rw [← e, Tq]
    calc tail P v g n * 2^(M+1) * 2^(hmax g) = (tail P v g n * 2^(hmax g)) * 2^(M+1) := by ring
      _ < 1 * 2^(M+1) := by gcongr
      _ = 2^(M+1) := one_mul _
  have := lt_of_mul_lt_mul_right key (by positivity)
  exact_mod_cast this

/-! ## TieMove (calculation 1) -/

theorem TieMove_proved : Integration.TieMove := by
  intro C n D P v F g f sf eq _ord _cert _out _swap s _miss inf
  have row := f.row
  have w := Roofs.width_of_table row s
  have wD := (width_D w).1
  have θ0 : tail P v g n = 0 := (geo row w (k := D) le_rfl (by omega)).1 eq
  -- Roof loss: both roofs are finite at the last width 2u.
  have gFin := g_last_finite f w
  have fFin : ¬ InfiniteLeftRank (Joint.roofAt F (hmax g - 1)) := by
    obtain ⟨_, pv, arms, -⟩ := geo row w (k := hmax g - 1) (by omega) (by omega)
    have top := (arms F (.inl rfl)).2.2.2.2.2
    rw [(last_roofs row w).2, θ0, sub_zero] at top ⊢
    exact succ_roof_finite f.ih row.split.left sf (z_bounds row).1 (by omega)
      (Splits.gridF row.split.left eq.symm.le) f.offGrid (top.trans pv)
  have pD : InfiniteLeftRank (Joint.roofAt F D) ∨ InfiniteLeftRank (Joint.roofAt g D) := by
    right
    rw [← up_joint (Roofs.exact_height row (by omega : D < hmax g))]
    exact inf
  obtain ⟨k, dk, kH, pk, npk⟩ := last_true
    (fun k => InfiniteLeftRank (Joint.roofAt F k) ∨ InfiniteLeftRank (Joint.roofAt g k))
    (by omega : D ≤ hmax g - 1) pD (by rintro (h | h) <;> contradiction)
  obtain ⟨nF, nG⟩ := not_or.mp npk
  have kh : k + 1 < hmax g := by omega
  obtain ⟨_, pv, arms, a, b, oa, ob, ab, hg, rg, rf, ff⟩ := geo row w dk (by omega : k < hmax g)
  rw [θ0] at rf ff
  have aF := arms F (.inl rfl)
  have aG := arms g (.inr rfl)
  rcases Roofs.moves row w dk kh with ⟨mF, hG⟩ | ⟨hF, mG⟩
  · -- The F roof moves; the g roof holds and is finite. A = F, B = g.
    have finG : ¬ InfiniteLeftRank (Joint.roofAt g k) := by rw [← hG]; exact nG
    have infF : InfiniteLeftRank (Joint.roofAt F k) := pk.resolve_right finG
    have ex : ExactOmega (Joint.roofAt F k) :=
      exact_of_drop (by unfold Joint.roofAt; linarith [aF.1, bit_pos k]) aF.2.2.2.2.1
        (Joint.roof_grid F k) infF (by rw [← mF]; exact nF)
    obtain ⟨E, Ek, lg⟩ := Joint.exists_least (Joint.roof_grid F k)
    obtain ⟨i, hi⟩ : ∃ i, ¬ HasLeftRank i (Joint.roofAt g k) := by
      by_contra h; push Not at h; exact finG h
    have small := hold_small (by omega) (Roofs.exact_height row kh) hG rg
    refine ⟨F, g, Joint.roofAt F k, gridFloor g k, E, k, a, b, i, .inl ⟨rfl, rfl⟩,
      by unfold Joint.roofAt; linarith [aF.1, bit_pos k], below_parent row ex aF.2.2.2.2.2,
      ex, lg, Ek, oa, three_le kh ab small, ab, by linarith [aG.1, bit_pos k], aG.2.1,
      Joint.gridFloor_grid g k, aG.2.2.2.2.2.trans pv, hi, ?_, ?_⟩
    · rw [← mul_bit]; exact hg
    · rw [← mul_bit]; linarith
  · -- The g roof moves; the F roof holds and is finite. A = g, B = F.
    have finF : ¬ InfiniteLeftRank (Joint.roofAt F k) := by rw [← hF]; exact nF
    have infG : InfiniteLeftRank (Joint.roofAt g k) := pk.resolve_left finF
    have ex : ExactOmega (Joint.roofAt g k) :=
      exact_of_drop (by unfold Joint.roofAt; linarith [aG.1, bit_pos k]) aG.2.2.2.2.1
        (Joint.roof_grid g k) infG (by rw [← mG]; exact nG)
    obtain ⟨E, Ek, lg⟩ := Joint.exists_least (Joint.roof_grid g k)
    obtain ⟨i, hi⟩ : ∃ i, ¬ HasLeftRank i (Joint.roofAt F k) := by
      by_contra h; push Not at h; exact finF h
    have offF : ¬ EnxLimit.Grid F (k+1) := fun h => f.offGrid (gUp h (by omega))
    have rF : Joint.roofAt F k = F + a * bit (hmax g) := by rw [rf]; ring
    have small := hold_small (by omega) offF hF rF
    have ba : b + a = 2^(hmax g-k) := by omega
    refine ⟨g, F, Joint.roofAt g k, gridFloor F k, E, k, b, a, i, .inr ⟨rfl, rfl⟩,
      by unfold Joint.roofAt; linarith [aG.1, bit_pos k], below_parent row ex aG.2.2.2.2.2,
      ex, lg, Ek, ob, three_le kh ba small, ba, by linarith [aF.1, bit_pos k], aF.2.1,
      Joint.gridFloor_grid F k, aF.2.2.2.2.2.trans pv, hi, ?_, ?_⟩
    · rw [← mul_bit]; linarith
    · rw [← mul_bit]; linarith

/-! ## LastMove -/

/-- Z v ≤ X at the last infinite g scale: alignment for w ≤ 2m, and at
w = 4m the g roof moved, so g lies in the lower half of its 4m cell. -/
theorem high_floor (row : InputN C P v F g n)
    (w : CoarseMate.Width v (ref P v n) n (hmax g) D) (dl : D ≤ l)
    (near : g < gridFloor g l + bit (l+1)) : Z v ≤ gridFloor g l := by
  have hv := (width_D w).2
  have fv : IsFusible v := row.iv.1
  have gz : EnxLimit.Grid (Z v) (hmax v) := by
    have e : Z v = v + bit (hmax v) := by
      change v + 2 * gapOf v = v + bit (hmax v)
      rw [show gapOf v = bit (hmax v + 1) by unfold gapOf bit; rfl, bit_succ]; ring
    rw [e]
    exact gAdd (Splits.gridF fv le_rfl) (Joint.grid_bit _)
  by_contra lt
  push Not at lt
  have gzl : EnxLimit.Grid (Z v) (l+1) := gUp gz (by omega)
  have gxl : EnxLimit.Grid (gridFloor g l) (l+1) := gUp (Joint.gridFloor_grid g l) (by omega)
  have step := gStep gxl gzl lt
  have := row.high.2
  have e : bit (l+1) = 1 / 2^(l+1) := rfl
  linarith

theorem LastMove_proved : Integration.LastMove := by
  intro C n D P v F g f lim short s _miss inf
  have row := f.row
  have w := Roofs.width_of_table row s
  have wD := (width_D w).1
  have gFin := g_last_finite f w
  have offF : ∀ j, j ≤ hmax g - 1 → ¬ EnxLimit.Grid F j :=
    fun j hj h => f.offGrid (gUp h hj)
  have gD : InfiniteLeftRank (Joint.roofAt g D) := by
    rw [← up_joint (Roofs.exact_height row (by omega : D < hmax g))]
    exact inf
  by_cases hF : ∀ j, D ≤ j → j ≤ hmax g - 1 → InfiniteLeftRank (Joint.roofAt F j)
  · -- The F roof is infinite throughout: take the last infinite g scale l.
    right
    obtain ⟨l, dl, lH, ql, nql⟩ := last_true (fun j => InfiniteLeftRank (Joint.roofAt g j))
      (by omega : D ≤ hmax g - 1) gD gFin
    have lh : l + 1 < hmax g := by omega
    rcases Roofs.moves row w dl lh with ⟨_, hG⟩ | ⟨_, mG⟩
    · exfalso
      apply nql
      show InfiniteLeftRank (Joint.roofAt g (l+1))
      rw [hG]
      exact ql
    obtain ⟨_, pv, arms, a, b, oa, ob, ab, hg, rg, rf, ff⟩ := geo row w dl (by omega : l < hmax g)
    have aF := arms F (.inl rfl)
    have aG := arms g (.inr rfl)
    have mid : gridFloor g l + bit (l+1) = Joint.roofAt g (l+1) := by
      rw [mG]; unfold Joint.roofAt; rw [bit_succ]; ring
    have near : g < gridFloor g l + bit (l+1) := by rw [mid]; exact Joint.lt_roof g (l+1)
    have high := high_floor row w dl near
    have ex : ExactOmega (Joint.roofAt g l) :=
      exact_of_drop (by unfold Joint.roofAt; linarith [aG.1, bit_pos l]) aG.2.2.2.2.1
        (Joint.roof_grid g l) ql (by rw [← mG]; exact nql)
    have lower : 2^(hmax g-l-1) < b := by
      rw [Nat.sub_sub]; exact move_large (by omega) mG rg
    have tb := tail_bounds P v g n
    have hP := parent_lt row
    have sv := row.split.value
    refine ⟨?_, l, gridFloor g l, Joint.roofAt F l, a, b, dl, by omega, oa, ob, ab, lower,
      ?_, ?_, ?_, high, aG.2.1, Joint.gridFloor_grid g l, ex, below_parent row ex aG.2.2.2.2.2,
      by rw [mid]; exact nql, Joint.roof_grid F l, ?_, hF l dl (by omega)⟩
    · rw [up_joint (offF D (by omega))]; exact hF D le_rfl (by omega)
    · rw [← mul_bit]; exact hg
    · rw [← mul_bit]
      have e : Joint.roofAt g l = gridFloor g l + bit l := rfl
      linarith
    · rw [← mul_bit]; linarith
    · linarith [tb.1]
  · -- Some F roof is finite: both end finite, so the last transition is a Transition.
    left
    push Not at hF
    obtain ⟨k0, dk0, k0H, fin0⟩ := hF
    have fLast : ¬ InfiniteLeftRank (Joint.roofAt F (hmax g - 1)) :=
      fun r => fin0 (roof_inf_coarse F k0H r)
    obtain ⟨k, dk, kH, pk, npk⟩ := last_true
      (fun k => InfiniteLeftRank (Joint.roofAt F k) ∨ InfiniteLeftRank (Joint.roofAt g k))
      (by omega : D ≤ hmax g - 1) (Or.inr gD) (by rintro (h | h) <;> contradiction)
    obtain ⟨nF, nG⟩ := not_or.mp npk
    have kh : k + 1 < hmax g := by omega
    obtain ⟨_, pv, arms, a, b, oa, ob, ab, hg, rg, rf, ff⟩ := geo row w dk (by omega : k < hmax g)
    have aF := arms F (.inl rfl)
    have aG := arms g (.inr rfl)
    obtain ⟨T, N, hTN, eqT⟩ := tail_repr f
    rcases Roofs.moves row w dk kh with ⟨mF, hG⟩ | ⟨hFk, mG⟩
    · -- calculation 1: the F roof moves, the g roof is finite.
      have finG : ¬ InfiniteLeftRank (Joint.roofAt g k) := by rw [← hG]; exact nG
      have infF : InfiniteLeftRank (Joint.roofAt F k) := pk.resolve_right finG
      have ex : ExactOmega (Joint.roofAt F k) :=
        exact_of_drop (by unfold Joint.roofAt; linarith [aF.1, bit_pos k]) aF.2.2.2.2.1
          (Joint.roof_grid F k) infF (by rw [← mF]; exact nF)
      obtain ⟨E, Ek, lg⟩ := Joint.exists_least (Joint.roof_grid F k)
      obtain ⟨i, hi⟩ : ∃ i, ¬ HasLeftRank i (Joint.roofAt g k) := by
        by_contra h; push Not at h; exact finG h
      have small := hold_small (by omega) (Roofs.exact_height row kh) hG rg
      refine ⟨Joint.roofAt F k, gridFloor g k, E, k, a, b, T, N, i, dk, by omega,
        by unfold Joint.roofAt; linarith [aF.1, bit_pos k], below_parent row ex aF.2.2.2.2.2,
        ex, lg, Ek, oa, ab, by linarith [aG.1, bit_pos k], aG.2.1, Joint.gridFloor_grid g k,
        aG.2.2.2.2.2.trans pv, hi, hTN, eqT, .inl ⟨three_le kh ab small, ?_, ?_⟩⟩
      · rw [← mul_bit]; exact hg
      · rw [← mul_bit]; linarith
    · -- calculation 2: the g roof moves, the F roof is finite.
      have finF : ¬ InfiniteLeftRank (Joint.roofAt F k) := by rw [← hFk]; exact nF
      have infG : InfiniteLeftRank (Joint.roofAt g k) := pk.resolve_left finF
      have ex : ExactOmega (Joint.roofAt g k) :=
        exact_of_drop (by unfold Joint.roofAt; linarith [aG.1, bit_pos k]) aG.2.2.2.2.1
          (Joint.roof_grid g k) infG (by rw [← mG]; exact nG)
      obtain ⟨E, Ek, lg⟩ := Joint.exists_least (Joint.roof_grid g k)
      obtain ⟨i, hi⟩ : ∃ i, ¬ HasLeftRank i (Joint.roofAt F k) := by
        by_contra h; push Not at h; exact finF h
      have large := move_large (by omega) mG rg
      refine ⟨Joint.roofAt g k, gridFloor F k, E, k, a, b, T, N, i, dk, by omega,
        by unfold Joint.roofAt; linarith [aG.1, bit_pos k], below_parent row ex aG.2.2.2.2.2,
        ex, lg, Ek, oa, ab, by linarith [aF.1, bit_pos k], aF.2.1, Joint.gridFloor_grid F k,
        aF.2.2.2.2.2.trans pv, hi, hTN, eqT, .inr ⟨small_of kh ab large, ?_, ?_⟩⟩
      · rw [← mul_bit]; linarith
      · rw [← mul_bit]
        have e : Joint.roofAt F k = gridFloor F k + bit k := rfl
        linarith

end
end FusibleNumber.TheoremC.HeightBridge.EB.L_roofmoves

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_roofmoves.TieMove_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_roofmoves.LastMove_proved
