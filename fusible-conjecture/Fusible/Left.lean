module

public import Fusible.Counts
public import Fusible.FiniteRoofCells
public import Fusible.AllFiniteRankProfile
public import Fusible.RankExceptionAnchor
public import Fusible.RankFiveReference
public import Fusible.RankCoarseBudget
public import Fusible.DyadicPrice
public import Fusible.InfiniteLeftRank
public import Fusible.CStrict
public import Fusible.CShape

@[expose] public section

/-!
# Left neighbor lemma, cell filling and finite roof endpoint (`Left`)

* `left_neighbor`.
* `cell_fill`.
* `finite_roof_endpoint` (generic).
* `initial_successor_roof_infinite` (on the minimal pair).

The only assumption not proved here is `InitialRoofs`, the output of initial roofs.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.LeftRows
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

/-- Window membership from the two edges of the window. -/
theorem iv_of_edge {z q : ℚ} {j : ℕ} (fz : IsFusible z)
    (lo : Theorem6.edge z j ≤ q) (hi : q < Theorem6.edge z (j+1)) : InIv z (S z) q j := by
  have sf := succ_eq fz
  have e : S z = z + 1 / 2 ^ (hmax z + 1) := rfl
  have gp : (0:ℚ) < 1 / 2 ^ (hmax z + 1) := by positivity
  have d : S z - z = gapOf z := by rw [e]; unfold gapOf; ring
  refine ⟨fz, by rw [e]; exact sf.1, by rw [e]; linarith, ?_, ?_⟩
  · intro w fw hw
    rw [e] at hw
    exact sf.2 w fw hw
  · have l2 : S z + 1 - (S z - z) / 2 ^ j ≤ q := by rw [d]; exact lo
    have h2 : q < S z + 1 - (S z - z) / 2 ^ (j+1) := by rw [d]; exact hi
    exact ⟨l2, h2⟩

/-- The window form of a bottom point is a `Theorem6` bottom. -/
theorem bottom_of_window {X : ℚ} (h : TheoremC.Bottom X) : Theorem6.Bottom X := by
  obtain ⟨x, y, n, iv, e⟩ := h
  obtain ⟨fx, fy, xy, gapc, -⟩ := iv
  have hy := succ_unique fx fy xy (fun w hw h => gapc w hw h)
  refine ⟨x, n, fx, ?_⟩
  rw [e, hy]
  simp only [TheoremC.edge, Theorem6.edge, Theorem6.S, gapOf]
  ring

/-- A point at least one that is not a window bottom lies strictly inside its strip. -/
theorem strict_of_not_bottom {X : ℚ} (h1 : 1 ≤ X) (nb : ¬ Theorem6.Bottom X) :
    Theorem6.edge (base X) (idx X) < X ∧ X < Theorem6.edge (base X) (idx X + 1) := by
  have iv := strip_spec h1
  have fb := (base_spec h1).1
  have d : base X + gapOf (base X) - base X = gapOf (base X) := by ring
  obtain ⟨-, -, -, -, lo, hi⟩ := iv
  rw [d] at lo hi
  exact ⟨lt_of_le_of_ne lo (fun e => nb ⟨base X, idx X, fb, e.symm⟩), hi⟩

/-- Left neighbor lemma at a window bottom (a translate z+1, including X = 2, or a positive
edge over z). Rounding S z and the next edge exclude W ≥ d₀/2, and then
right-grid gain compares the references. -/
theorem left_neighbor_bottom {P X z : ℚ} {D n j : ℕ} (ih : IH P) (fz : IsFusible z)
    (hX : X = Theorem6.edge z j) (x2 : 2 ≤ X) (fX : IsFusible X)
    (fXW : IsFusible (X - bit D)) (grid : EnxLimit.Grid X D)
    (fin : ¬ HasLeftRank n (X + bit D)) (top : X + bit D ≤ P) :
    hmax X ≤ hmax (X - bit D) := by
  have eS : ∀ k, Theorem6.edge z k = z + gapOf z + 1 - gapOf z / 2^k := fun _ => rfl
  have gg : gapOf z = 1 / 2 ^ (hmax z + 1) := rfl
  have tk : ∀ m, StrictProof.tick m = bit m := fun _ => rfl
  have wpos := bit_pos D
  have XP : X < P := by linarith
  have gpos := gapOf_pos z
  have dpos : (0:ℚ) < gapOf z / 2^j := by positivity
  have dle : gapOf z / 2^j ≤ gapOf z := div_le_self gpos.le (one_le_pow₀ (by norm_num))
  have e1 : gapOf z / 2^(j+1) = gapOf z / 2^j / 2 := by rw [pow_succ, div_div]
  obtain ⟨E, hE⟩ : ∃ E, E = hmax z + 1 + j := ⟨_, rfl⟩
  have hd0 : gapOf z / 2^j = bit E := by rw [hE, gg, div_div, ← pow_add]
  rw [eS] at hX
  have fS : IsFusible (z + gapOf z) := (succ_eq fz).1
  have z1 : 1 ≤ z := by
    by_contra hz
    push Not at hz
    have f1 : IsFusible (1:ℚ) := by simpa using Theorem6.integer_fusible 1
    have g1 : z + gapOf z ≤ 1 := by
      by_contra h
      push Not at h
      rw [gg] at h
      exact (succ_eq fz).2 1 f1 ⟨hz, h⟩
    linarith
  have bE1 := CountRows.bit_le_one E
  rcases Nat.lt_or_ge (E+1) D with far | near
  · -- W ≤ d₀/4: compare the references by right-grid gain
    have dW : bit D ≤ bit (E+2) := Theorem6.bit_le (show E + 2 ≤ D by omega)
    have b2 : bit (E+2) = bit E / 4 := by
      rw [show E + 2 = E + 1 + 1 from rfl, Theorem6.bit_succ, Theorem6.bit_succ]; ring
    have ivX : InIv z (S z) X j :=
      iv_of_edge fz (by rw [eS]; linarith) (by rw [eS, e1]; linarith)
    obtain ⟨-, gX⟩ := ih X fX XP z (S z) j ivX
    have pX : partner z (S z) X j = z + 1 - bit E := by
      rw [← hd0, hX]; simp only [partner, S]; ring
    rw [pX] at gX
    have x1 : 1 ≤ z + 1 - bit E := by linarith
    have gx : EnxLimit.Grid (z + 1 - bit E) E :=
      gSub (gAdd (Splits.gridF fz (by omega)) (gOne E)) (gPow E E le_rfl)
    cases j with
    | zero =>
      have g0 : gapOf z / 2^0 = gapOf z := by simp
      have gain := right_grid_gain ih x1 gx fXW (by linarith) (by linarith) (by linarith)
      omega
    | succ j' =>
      have e2 : gapOf z / 2^j' = 2 * (gapOf z / 2^(j'+1)) := by rw [pow_succ]; ring
      have ivW : InIv z (S z) (X - bit D) j' :=
        iv_of_edge fz (by rw [eS]; linarith) (by rw [eS]; linarith)
      obtain ⟨fy, gW⟩ := ih (X - bit D) fXW (by linarith) z (S z) j' ivW
      have pW : partner z (S z) (X - bit D) j' = z + 1 - 2 * bit D := by
        rw [hX]; simp only [partner, S]; linear_combination e2
      rw [pW] at fy gW
      have gain := right_grid_gain ih x1 gx fy (by linarith) (by linarith) (by linarith)
      omega
  · exfalso
    rcases Nat.lt_or_ge E D with mid | coarse
    · -- W = d₀/2: the right neighbor is the next edge
      have hD : D = E + 1 := by omega
      apply finite_rank_not_bottom (show 2 ≤ X + bit D by linarith) fin
      refine ⟨z, j+1, fz, ?_⟩
      rw [eS, e1, hX, hD, Theorem6.bit_succ, ← hd0]; ring
    · -- W ≥ d₀: the right neighbor is a translate, by rounding S z
      have dW : bit E ≤ bit D := Theorem6.bit_le coarse
      have fY : IsFusible (X + bit D - 1) := by
        have gY : EnxLimit.Grid (X + bit D - 1) D := gSub (gAdd grid (gPow D D le_rfl)) (gOne D)
        refine Shape.rounded fS gY (by linarith) ?_ ?_
        · rw [tk]; linarith
        · rw [tk]; linarith
      apply fin
      simpa using add_one_every_left_rank fY (by linarith) n

/-- **Left neighbor lemma**. An infinite point X on grid D whose right
neighbor X+W, W = bit D, is occupied, finite and at most P has an occupied left
neighbor X−W of height at least h(X). Only IH P is used. The base X ≥ 2 is a
consequence of infinite rank. -/
theorem left_neighbor {P : ℚ} (ih : IH P) {X : ℚ} {D n : ℕ}
    (rank : InfiniteLeftRank X) (grid : EnxLimit.Grid X D)
    (fU : IsFusible (X + bit D)) (fin : ¬ HasLeftRank n (X + bit D))
    (top : X + bit D ≤ P) :
    IsFusible (X - bit D) ∧ hmax X ≤ hmax (X - bit D) := by
  suffices all : ∀ s : {q : ℚ // IsFusible q}, ∀ {D n : ℕ}, InfiniteLeftRank s.val →
      EnxLimit.Grid s.val D → IsFusible (s.val + bit D) → ¬ HasLeftRank n (s.val + bit D) →
      s.val + bit D ≤ P → IsFusible (s.val - bit D) ∧ hmax s.val ≤ hmax (s.val - bit D) from
    all ⟨X, (rank 0).fusible⟩ rank grid fU fin top
  intro s
  induction s using wellFounded_lt.induction with
  | h s smaller =>
    rcases s with ⟨X, fX⟩
    show ∀ {D n : ℕ}, InfiniteLeftRank X → EnxLimit.Grid X D → IsFusible (X + bit D) →
      ¬ HasLeftRank n (X + bit D) → X + bit D ≤ P →
      IsFusible (X - bit D) ∧ hmax X ≤ hmax (X - bit D)
    intro D n rank grid fU fin top
    have tk : ∀ m, StrictProof.tick m = bit m := fun _ => rfl
    have x2 : 2 ≤ X := infinite_left_rank_ge_two rank
    have wpos := bit_pos D
    have w₁ := CountRows.bit_le_one D
    have XP : X < P := by linarith
    have nsX : ¬ IsSucc X := (rank 1).no_succ
    have fXW : IsFusible (X - bit D) := limit_sub_grid fX (by linarith) nsX grid
    refine ⟨fXW, ?_⟩
    by_cases bot : Theorem6.Bottom X
    · obtain ⟨z, j, fz, hX⟩ := bot
      exact left_neighbor_bottom ih fz hX x2 fX fXW grid fin top
    · -- strict window: pass to the reference T X on grid D-1
      have h1 : (1:ℚ) ≤ X := by linarith
      obtain ⟨-, -, gT, eqT⟩ := StrictProof.stripTick x2 (fun h => bot (bottom_of_window h)) grid
      have U2 : 2 ≤ X + bit D := by linarith
      have hU1 : (1:ℚ) ≤ X + bit D := by linarith
      have nbU := finite_rank_not_bottom U2 fin
      have gU : EnxLimit.Grid (X + bit D) D := gAdd grid (gPow D D le_rfl)
      obtain ⟨-, -, -, eqU⟩ :=
        StrictProof.stripTick U2 (fun h => nbU (bottom_of_window h)) gU
      simp only [tk, add_sub_cancel_right] at eqT eqU
      obtain ⟨loX, hiX⟩ := strict_of_not_bottom h1 bot
      obtain ⟨loU, hiU⟩ := strict_of_not_bottom hU1 nbU
      have fb := (base_spec h1).1
      have fbU := (base_spec hU1).1
      have rT : InfiniteLeftRank (T X) := fun i =>
        rank_push_reference fb ih i loX hiX XP.le (rank i)
      have finT : ¬ HasLeftRank n (T (X + bit D)) := fun h =>
        fin (rank_pull_reference fbU n loU hiU h)
      have fTU : IsFusible (T (X + bit D)) :=
        membership fU (strip_spec hU1) (fun v fv lt => ih v fv (by linarith))
      have TUP := T_lt hU1
      have TX := T_lt h1
      have eqU' : T X + bit (D-1) = T (X + bit D) := by rw [eqU]; ring
      have a1 : IsFusible (T X + bit (D-1)) := by rw [eqU']; exact fTU
      have a2 : ¬ HasLeftRank n (T X + bit (D-1)) := by rw [eqU']; exact finT
      have a3 : T X + bit (D-1) ≤ P := by rw [eqU']; linarith
      obtain ⟨-, hT⟩ := smaller ⟨T X, (rT 0).fusible⟩ TX rT gT a1 a2 a3
      obtain ⟨-, gX⟩ := ih X fX XP _ _ _ (strip_spec h1)
      have h1W : (1:ℚ) ≤ X - bit D := by linarith
      obtain ⟨-, gW⟩ := ih (X - bit D) fXW (by linarith) _ _ _ (strip_spec h1W)
      change hmax X = hmax (T X) + 1 at gX
      change hmax (X - bit D) = hmax (T (X - bit D)) + 1 at gW
      rw [eqT] at gW
      change hmax (T X) ≤ hmax (T X - bit (D-1)) at hT
      omega

/-- **Cell filling**. Y occupied on grid D with Y+W ≤ P, a' odd below
2^(H−D) and s = pc a'. If h(Y) ≥ D+s−2 then X'−(a'−1)u = Y+W−(a'−1)/2^H is
occupied. For a' ≥ 3 this is `climb` at the grid of the deficit. -/
theorem cell_fill {P Y : ℚ} {D H a' : ℕ} (ih : IH P) (y1 : 1 ≤ Y) (fY : IsFusible Y)
    (gY : EnxLimit.Grid Y D) (top : Y + bit D ≤ P)
    (a'odd : a' % 2 = 1) (a'lt : a' < 2^(H-D)) (deep : D + pc a' ≤ hmax Y + 2) :
    IsFusible (Y + bit D - ((a' - 1 : ℕ) : ℚ) / 2^H) := by
  have tk : ∀ m, StrictProof.tick m = bit m := fun _ => rfl
  have wpos := bit_pos D
  rcases Nat.lt_or_ge a' 3 with small | big
  · have a1 : a' = 1 := by omega
    subst a1
    have pc1 : pc 1 = 1 := pc_one
    have hY : D ≤ hmax Y + 1 := by omega
    have gle : gapOf Y ≤ bit D := Theorem6.bit_le hY
    have gpos := gapOf_pos Y
    have fS : IsFusible (Y + gapOf Y) := (succ_eq fY).1
    have z0 : ((1 - 1 : ℕ) : ℚ) / 2^H = 0 := by simp
    rw [z0, sub_zero]
    have gU : EnxLimit.Grid (Y + bit D) D := gAdd gY (gPow D D le_rfl)
    exact Shape.rounded fS gU (by linarith) (by rw [tk]; linarith) (by rw [tk]; linarith)
  · obtain ⟨t, c, codd, hc⟩ := Nat.exists_eq_two_pow_mul_odd (show a' - 1 ≠ 0 by omega)
    have c1 : c % 2 = 1 := Nat.odd_iff.mp codd
    have cpos : 0 < c := by omega
    have t1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with t0 | t0
      · subst t0
        simp at hc
        omega
      · exact t0
    have hlt : 2^t * c < 2^(H-D) := by rw [← hc]; omega
    have tHD : t < H - D := by
      by_contra h
      push Not at h
      have h2 : 2^(H-D) ≤ 2^t := Nat.pow_le_pow_right (by norm_num) h
      have h3 : 2^t ≤ 2^t * c := Nat.le_mul_of_pos_right _ cpos
      exact absurd (lt_of_le_of_lt h3 (lt_of_lt_of_le hlt h2)) (lt_irrefl _)
    obtain ⟨d, hd⟩ : ∃ d, H - D = t + d := ⟨H - D - t, by omega⟩
    have clt : c < 2^d := by
      rw [hd, pow_add] at hlt
      exact lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
    have d1 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · rw [h] at clt
        simp at clt
        omega
      · exact h
    have DH : H = D + d + t := by omega
    have pcA : pc a' = pc (a' - 1) + 1 := by
      have r1 := pc_rec a'
      have r2 := pc_rec (a' - 1)
      rw [show (a' - 1) / 2 = a' / 2 by omega] at r2
      omega
    have pcC : pc (a' - 1) = pc c := by
      rw [hc]
      have := pc_split t c 0 (by positivity)
      simpa [pc_zero] using this
    have pcT : pc (2^d - c) + pc c = 1 + d := by
      have := (CountRows.deficit_numerator (a := 1) (T := c) (j := d) (by norm_num)
        (Or.inr ⟨c1, d1, clt⟩)).2.2.1
      simp only [mul_one, pc_one] at this
      omega
    have key : Y + bit D - ((a' - 1 : ℕ) : ℚ) / 2^H
        = Y + ((2^d - c : ℕ) : ℚ) / 2^(D+d) := by
      rw [show bit D = (1:ℚ) / 2^D from rfl, hc, Nat.cast_sub clt.le, DH]
      push_cast
      rw [show (2:ℚ)^(D+d+t) = 2^D*2^d*2^t by ring, show (2:ℚ)^(D+d) = 2^D*2^d by ring]
      field_simp
      ring
    have pos : (0:ℚ) < ((a' - 1 : ℕ) : ℚ) / 2^H := by
      have : (0:ℚ) < ((a' - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < a' - 1 by omega)
      positivity
    rw [key]
    refine (CountRows.climb ih y1 fY gY d (2^d - c) (by omega) (Or.inr (by omega)) ?_).1
    rw [← key]
    linarith

/-- **Finite roof endpoint**, generic form. Floor X on grid D with X−W ≥ 2, finite roof
X+W ≤ P, and an occupied B = X+W−a'u of height H with a' odd: then B−W+u is
occupied. The floor and the roof are occupied by rounding B. -/
theorem finite_roof_endpoint {P X B : ℚ} {D H a' n : ℕ} (ih : IH P)
    (y2 : 2 ≤ X - bit D) (gX : EnxLimit.Grid X D) (top : X + bit D ≤ P)
    (fin : ¬ HasLeftRank n (X + bit D))
    (a'odd : a' % 2 = 1) (a'lt : a' < 2^(H-D))
    (hB : B = X + bit D - (a' : ℚ) / 2^H) (fB : IsFusible B) (hgt : hmax B = H) :
    IsFusible (B - bit D + bit H) := by
  have tk : ∀ m, StrictProof.tick m = bit m := fun _ => rfl
  have wpos := bit_pos D
  have DH : D < H := by
    by_contra h
    have : H - D = 0 := by omega
    rw [this, pow_zero] at a'lt
    omega
  have a'pos : (0:ℚ) < (a':ℚ) / 2^H := by
    have : (0:ℚ) < a' := by exact_mod_cast (show 0 < a' by omega)
    positivity
  have a'W : (a':ℚ) / 2^H < bit D := by
    have e : (2:ℚ)^H = 2^D * 2^(H-D) := by rw [← pow_add, Nat.add_sub_cancel' DH.le]
    have h' : (a':ℚ) < 2^(H-D) := by exact_mod_cast a'lt
    have p1 : (0:ℚ) < 2^D := by positivity
    rw [e, show bit D = 1 / 2^D from rfl, div_lt_div_iff₀ (by positivity) p1]
    nlinarith
  have XB : X < B := by rw [hB]; linarith
  have BU : B < X + bit D := by rw [hB]; linarith
  have fX : IsFusible X :=
    Shape.rounded fB gX (by linarith) (by rw [tk]; linarith) (by rw [tk]; linarith)
  have gU : EnxLimit.Grid (X + bit D) D := gAdd gX (gPow D D le_rfl)
  have fU : IsFusible (X + bit D) :=
    Shape.rounded fB gU (by linarith) (by rw [tk]; linarith) (by rw [tk]; linarith)
  have x2 : 2 ≤ X := by linarith
  obtain ⟨-, hX⟩ := CountRows.finite_roof_gamma ih x2 fX gX top fin a'odd a'lt hB fB hgt
  have tgt : B - bit D + bit H = X - bit D + bit D - ((a' - 1 : ℕ) : ℚ) / 2^H := by
    rw [hB, Nat.cast_sub (show 1 ≤ a' by omega), show bit D = (1:ℚ) / 2^D from rfl,
      show bit H = (1:ℚ) / 2^H from rfl]
    push_cast
    ring
  rw [tgt]
  rcases Nat.lt_or_ge a' 3 with small | big
  · have a1 : a' = 1 := by omega
    subst a1
    have z0 : ((1 - 1 : ℕ) : ℚ) / 2^H = 0 := by simp
    rw [z0, sub_zero, sub_add_cancel]
    exact fX
  · have pc2 : 2 ≤ pc a' := by
      have := pc_rec a'
      have := pc_pos (a' / 2) (by omega)
      omega
    -- X is a limit, by its grid and height
    have nsX : ¬ IsSucc X := by
      rintro ⟨p, fp, ep⟩
      have hp : hmax X = hmax p + 1 := by rw [ep]; exact hmax_succ fp
      have := CountRows.depth_le_height (Nn := 1) fp gX (show D < hmax p + 1 by omega)
        (by norm_num) (by rw [ep]; simp only [gapOf]; push_cast; ring)
      omega
    have fY : IsFusible (X - bit D) := limit_sub_grid fX (by linarith) nsX gX
    have gY : EnxLimit.Grid (X - bit D) D := gSub gX (gPow D D le_rfl)
    have eY : X - bit D + bit D = X := sub_add_cancel _ _
    -- the left floor Y = X − W has height at least D
    have hYD : D ≤ hmax (X - bit D) := by
      by_contra h
      push Not at h
      apply nsX
      refine ⟨X - bit D, fY, ?_⟩
      have gle : bit D ≤ gapOf (X - bit D) :=
        Theorem6.bit_le (show hmax (X - bit D) + 1 ≤ D by omega)
      have gg : gapOf (X - bit D) = 1 / 2 ^ (hmax (X - bit D) + 1) := rfl
      rcases eq_or_lt_of_le gle with e | lt
      · rw [← e]; ring
      · exact (((succ_eq fY).2 X fX) ⟨by linarith, by linarith⟩).elim
    obtain ⟨α, hα⟩ : ∃ α, hmax (X - bit D) = D + α := ⟨hmax (X - bit D) - D, by omega⟩
    have top' : X - bit D + bit D ≤ P := by rw [eY]; linarith
    have deep : D + pc a' ≤ hmax (X - bit D) + 2 := by
      by_cases inf : InfiniteLeftRank X
      · have := (left_neighbor ih inf gX fU fin top).2
        omega
      · obtain ⟨i, hi⟩ : ∃ i, ¬ HasLeftRank i X := by
          by_contra h
          push Not at h
          exact inf h
        have roof := finite_roof_cell_roof_rank ih y2 fY gY top' hα
          (by rw [eY]; exact hi) (by rw [eY]; exact fX)
        rw [eY] at roof
        classical
        have ex : ∃ e, EnxLimit.Grid X e := ⟨D, gX⟩
        have eD : Nat.find ex ≤ D := Nat.find_min' ex gX
        have e1 : 1 ≤ Nat.find ex := by
          by_contra h0
          have e0 : Nat.find ex = 0 := by omega
          have ge := Nat.find_spec ex
          rw [e0] at ge
          obtain ⟨Uz, hUz⟩ := ge
          have hXz : X = (Uz : ℚ) := by simpa using hUz
          have u3 : (1:ℤ) ≤ Uz - 1 := by
            have : (2:ℚ) ≤ (Uz:ℚ) := hXz ▸ x2
            have : (2:ℤ) ≤ Uz := by exact_mod_cast this
            omega
          have fI : IsFusible (((Uz - 1).toNat : ℕ) : ℚ) := Theorem6.integer_fusible _
          have hc : (((Uz - 1).toNat : ℕ) : ℚ) = X - 1 := by
            have : (((Uz - 1).toNat : ℕ) : ℤ) = Uz - 1 := Int.toNat_of_nonneg (by omega)
            rw [hXz]
            exact_mod_cast this
          rw [hc] at fI
          apply hi
          simpa using add_one_every_left_rank fI (by linarith) i
        have notg : ¬ EnxLimit.Grid X (Nat.find ex - 1) := Nat.find_min ex (by omega)
        have ge' : EnxLimit.Grid X (Nat.find ex - 1 + 1) := by
          rw [Nat.sub_add_cancel e1]; exact Nat.find_spec ex
        rcases earlier_finite_rank_height_or_exception ih X fX (by linarith) (by linarith)
            (Nat.find ex - 1) ge' notg roof.1 roof.2 with h | ⟨h, i2, reach⟩
        · omega
        · rcases Nat.lt_or_ge (Nat.find ex) D with lt | geD
          · omega
          · have eq : Nat.find ex = D := le_antisymm eD geD
            have anchor := reach.right_anchor_all_ranks i2 (Nat.find_spec ex) notg n
            rw [eq] at anchor
            exact absurd anchor fin
    exact cell_fill ih (by linarith) fY gY top' a'odd a'lt deep

/-- Initial roofs output used by finite roof endpoint, at the initial width W = bit D for
the successor arm g: the floor X_D = W⌊g/W⌋ has X_D − W ≥ 2, the roof satisfies
X_D + W ≤ v+1, and the offsets a, a' are odd and complementary with g = X_D + a u. -/
structure InitialRoofs (v g : ℚ) (D : ℕ) : Prop where
  lower : 2 ≤ (⌊g * 2^D⌋ : ℚ) / 2^D - bit D
  upper : (⌊g * 2^D⌋ : ℚ) / 2^D + bit D ≤ v + 1
  odd : ∃ a a' : ℕ, a % 2 = 1 ∧ a' % 2 = 1 ∧ a + a' = 2^(hmax g - D) ∧
    g = (⌊g * 2^D⌋ : ℚ) / 2^D + (a : ℚ) / 2^(hmax g)

/-- **Finite roof endpoint** on the minimal pair: under Missing W (W = bit D,
u = bit (hmax g)) the initial successor roof X_D + W is infinite. -/
theorem initial_successor_roof_infinite {C : ℕ} {P v F g : ℚ} {n D : ℕ}
    (m : MinimalFailure.Minimal C P v F g n) (roofs : InitialRoofs v g D)
    (missing : ¬ IsFusible (g - bit D + bit (hmax g))) :
    InfiniteLeftRank ((⌊g * 2^D⌋ : ℚ) / 2^D + bit D) := by
  intro k
  by_contra fin
  obtain ⟨a, a', aodd, a'odd, sum, hg⟩ := roofs.odd
  have row := m.failed.row
  have hS : S v = v + gapOf v := rfl
  have vP : v + 1 ≤ P := by
    have lo := row.iv.2.2.2.2.1
    have gp := gapOf_pos v
    have : (S v - v) / 2^n ≤ S v - v :=
      div_le_self (by rw [hS]; linarith) (one_le_pow₀ (by norm_num))
    linarith
  have fg : IsFusible g := by
    obtain ⟨p, fp, ep⟩ := row.sg
    rw [ep]
    exact (succ_eq fp).1
  have DH : D < hmax g := by
    by_contra h
    have : hmax g - D = 0 := by omega
    rw [this, pow_zero] at sum
    omega
  have lt : a' < 2^(hmax g - D) := by omega
  apply missing
  refine finite_roof_endpoint m.failed.ih roofs.lower ⟨⌊g * 2^D⌋, rfl⟩
    (roofs.upper.trans vP) fin a'odd lt ?_ fg rfl
  have e : (2:ℚ)^(hmax g) = 2^D * 2^(hmax g - D) := by
    rw [← pow_add, Nat.add_sub_cancel' DH.le]
  have s' : (a:ℚ) + a' = 2^(hmax g - D) := by exact_mod_cast sum
  have hb : (1:ℚ) / 2^D = ((a:ℚ) + a') / 2^(hmax g) := by
    rw [s', e]
    field_simp
  conv_lhs => rw [hg]
  rw [show bit D = 1 / 2^D from rfl, hb]
  ring

end
end FusibleNumber.TheoremC.HeightBridge.EB.LeftRows

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.LeftRows.iv_of_edge
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.LeftRows.bottom_of_window
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.LeftRows.strict_of_not_bottom
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.LeftRows.left_neighbor_bottom
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.LeftRows.left_neighbor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.LeftRows.cell_fill
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.LeftRows.finite_roof_endpoint
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.LeftRows.initial_successor_roof_infinite
