module

public import Fusible.Big
public import Fusible.PositiveCommon
public import Fusible.InfiniteRankRounding
public import Fusible.Item3Steps

@[expose] public section

/-!
# The individual walk on the normalized minimal pair
`Big` proved (6) and the Big test
from the hypothesis structure `BigRows.IndividualWalk`. This file constructs that structure
on the actual normalized pair, with `θ`, `X`, `V` of (5):

* `ref c = R + ⌊θ⌋_c` — the reference prefix: `R = r - θ` plus θ cut at column `c`;
* `roof c = V - u + ⌊θ⌋_c + b_c` — the F roof, equal to `Up(F+ε, b_c)`;
* `one c` — bit `c+1` of θ is a one.

At `c = H` these are `R` and `V`; at `c = N` they are `r` and `F + ε`. A one moves the
reference by `b_(c+1)` and keeps the roof; a zero keeps the reference and lowers the roof by
`b_(c+1)`. The roofs are infinite by rounding `F + ε` up, using `InfiniteRankRounding`'s
`infinite_rank_round_up_unconditional`. The references are occupied by `PositiveCommon`'s
`Tail.truncation` (IH at the lowered parent).

Positive tail: premises `PositiveCommon.Tail` (`PositiveCommon`), plus the single roof tick
input `InfiniteLeftRank (F + bit (K+1))`; `Tail.upper_infinite` reduces that input to the
finite-roof law `PositiveCommon.AdjacentCellTest (F - bit (K+1)) K`.
Zero tail (θ = 0, N = H, `F + ε = V`): premises are the `Failed` row, `F = V - u`,
`V` infinite on grid H, and `M ≤ H`. No roof tick input is needed.

No `axiom`, no `sorry`.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.Individual
open GapA2 Cell EnxLimit Freeze
open FusibleNumber.Theorem6 (bit bit_pos bit_succ bit_le)
open PositiveCommon (grid_bit grid_le grid_drop window_bounds ref_eq parent_lt)
noncomputable section

/-! ## The walk data -/

/-- Reference prefix at column `c`: `R` plus θ cut at depth `c`. -/
def refAt (R θ : ℚ) (c : ℕ) : ℚ := R + gridFloor θ c

/-- F roof at column `c`: `V - u + ⌊θ⌋_c + b_c`, i.e. `Up(F + ε, b_c)`. -/
def roofAt (V u θ : ℚ) (c : ℕ) : ℚ := V - u + gridFloor θ c + bit c

/-- Bit `c+1` of θ is a one. -/
def oneAt (θ : ℚ) (c : ℕ) : Prop := gridFloor θ (c+1) = gridFloor θ c + bit (c+1)

/-! ## Truncation arithmetic -/

theorem floor_grid (x : ℚ) (t : ℕ) : EnxLimit.Grid (gridFloor x t) t := ⟨⌊x * 2^t⌋, rfl⟩

theorem floor_le (x : ℚ) (t : ℕ) : gridFloor x t ≤ x := by
  unfold gridFloor
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _

theorem lt_floor_add (x : ℚ) (t : ℕ) : x < gridFloor x t + bit t := by
  have pt : (0:ℚ) < 2^t := by positivity
  have e : gridFloor x t + bit t = ((⌊x * 2^t⌋ : ℚ) + 1) / 2^t := by
    unfold gridFloor bit; ring
  rw [e, lt_div_iff₀ pt]
  exact Int.lt_floor_add_one _

theorem floor_nonneg {x : ℚ} (x0 : 0 ≤ x) (t : ℕ) : 0 ≤ gridFloor x t := by
  unfold gridFloor
  have : (0:ℤ) ≤ ⌊x * 2^t⌋ := Int.floor_nonneg.mpr (by positivity)
  exact div_nonneg (by exact_mod_cast this) (by positivity)

theorem floor_of_grid {x : ℚ} {t : ℕ} (g : EnxLimit.Grid x t) : gridFloor x t = x := by
  have a := floor_le x t
  have b := grid_le (floor_grid x t) g (lt_floor_add x t)
  linarith

theorem floor_eq_zero {x : ℚ} {t : ℕ} (x0 : 0 ≤ x) (lt : x < bit t) : gridFloor x t = 0 := by
  have a := floor_nonneg x0 t
  have b := grid_le (show EnxLimit.Grid (0:ℚ) t from ⟨0, by simp⟩) (floor_grid x t)
    (by linarith [floor_le x t])
  linarith

/-- One more column adds the next bit or nothing. -/
theorem floor_succ (x : ℚ) (t : ℕ) :
    gridFloor x (t+1) = gridFloor x t ∨ gridFloor x (t+1) = gridFloor x t + bit (t+1) := by
  have bs := bit_succ t
  have ga : EnxLimit.Grid (gridFloor x t) (t+1) := gUp (floor_grid x t) (Nat.le_succ t)
  have gb := floor_grid x (t+1)
  have ab : gridFloor x t ≤ gridFloor x (t+1) :=
    grid_le gb ga (by linarith [floor_le x t, lt_floor_add x (t+1)])
  have bc : gridFloor x (t+1) ≤ gridFloor x t + bit (t+1) :=
    grid_le (gAdd ga (grid_bit _)) gb (by linarith [floor_le x (t+1), lt_floor_add x t])
  rcases ab.eq_or_lt with e | lt
  · exact .inl e.symm
  · have st := gStep ga gb lt
    change gridFloor x t + bit (t+1) ≤ gridFloor x (t+1) at st
    exact .inr (le_antisymm bc st)

/-- A grid point has a least grid depth at most that grid. -/
theorem least_le {x : ℚ} {c : ℕ} (g : EnxLimit.Grid x c) : ∃ k, k ≤ c ∧ LeastGrid x k := by
  classical
  have ex : ∃ k, EnxLimit.Grid x k := ⟨c, g⟩
  exact ⟨Nat.find ex, Nat.find_min' ex g, Nat.find_spec ex, fun j hj => Nat.find_min ex hj⟩

theorem least_of_exact {x : ℚ} {K : ℕ} (g : EnxLimit.Grid x (K+1)) (ng : ¬ EnxLimit.Grid x K) :
    LeastGrid x (K+1) :=
  ⟨g, fun j hj gj => ng (gUp gj (by omega))⟩

/-- `gapOf v / 2^n = b_M` with `M = h(v)+1+n`. -/
theorem d_eq (v : ℚ) (n : ℕ) : gapOf v / 2^n = bit (hmax v + 1 + n) := by
  unfold gapOf; rw [div_div, ← pow_add]

/-- `r + b_(H+1) < P` once `M ≤ H`: the window leaves room above the reference. -/
theorem ref_room {C : ℕ} {P v F g : ℚ} {n H : ℕ} (row : InputN C P v F g n)
    (wide : hmax v + 1 + n ≤ H) : ref P v n + bit (H+1) < P := by
  have wb := (window_bounds row).2
  have e := ref_eq P v n
  have d0 := d_eq v n
  have d1 : gapOf v / 2^(n+1) = gapOf v / 2^n / 2 := by rw [pow_succ, div_div]
  have m : gapOf v = bit (hmax v + 1) := rfl
  have b2 : bit (H+1) ≤ bit (hmax v + 1 + n + 1) := bit_le (by omega)
  have b3 : bit (hmax v + 1 + n + 1) = bit (hmax v + 1 + n) / 2 := bit_succ _
  have b4 : bit (hmax v + 1 + n) ≤ bit (hmax v + 1) := bit_le (by omega)
  linarith

/-- `R = r - θ` and `r` lie on grid `H` for an arm `F` on grid `H` (copy of the arithmetic of
`Tail.R_grid`, needing only `M ≤ H`). -/
theorem ref_grid {C : ℕ} {P v F g : ℚ} {n : ℕ} (row : InputN C P v F g n)
    (wide : hmax v + 1 + n ≤ hmax g) {A : ℚ} (gA : EnxLimit.Grid A (hmax g))
    (hA : ref P v n = A + g - v - 2 * gapOf v + gapOf v / 2^n) :
    EnxLimit.Grid (ref P v n) (hmax g) := by
  have hv : hmax v ≤ hmax g := by omega
  have gv : EnxLimit.Grid v (hmax g) := Splits.gridF row.iv.1 hv
  have gg : EnxLimit.Grid g (hmax g) := Splits.gridF row.split.right le_rfl
  have g2 : EnxLimit.Grid (2 * gapOf v) (hmax g) := by
    rw [two_gapOf]; exact gUp (grid_bit _) hv
  have gd : EnxLimit.Grid (gapOf v / 2^n) (hmax g) := by
    rw [d_eq]; exact gUp (grid_bit _) wide
  rw [hA]
  exact gAdd (gSub (gSub (gAdd gA gg) gv) g2) gd

/-! ## Positive tail -/

section Positive
variable {C : ℕ} {P v F g : ℚ} {n : ℕ} {θ X V : ℚ} {K : ℕ}

/-- **The individual walk, positive tail** (with roof tick as the
argument `upper`). On the normalized pair `g = X+u`, `F = V-u+θ`, `0 < θ < u` of exact depth
`N = K+1 > H`, the reference prefixes `R + ⌊θ⌋_c` and roofs `Up(F+ε, b_c)` satisfy every field
of `BigRows.IndividualWalk` from column `H` to `N`. -/
theorem walk_pos (h : PositiveCommon.Tail C P v F g n θ X V K)
    (upper : InfiniteLeftRank (F + bit (K+1))) :
    BigRows.IndividualWalk P (ref P v n - θ) (ref P v n) F V (hmax g) (K+1)
      (refAt (ref P v n - θ) θ) (roofAt V (bit (hmax g)) θ) (oneAt θ) := by
  have row := h.failed.row
  have hZ : Z v = v + 2 * gapOf v := rfl
  have v2 := row.band
  have gv := gapOf_pos v
  have FL := row.high.1
  have deep := h.deep
  have wide : hmax v + 1 + n ≤ hmax g := by have := h.wide; omega
  have θ0 : 0 ≤ θ := h.pos.le
  have u1 : bit (hmax g) ≤ 1 := (bit_le (Nat.zero_le _)).trans (by norm_num [bit])
  have rP := h.ref_lt
  have Fr := h.F_lt_ref
  have PL := parent_lt row
  have sum := h.sum
  -- θ is on no grid of depth ≤ K
  have off : ∀ c, c ≤ K → ¬ EnxLimit.Grid θ c := fun c hc gc => h.θexact (gUp gc hc)
  have fH : gridFloor θ (hmax g) = 0 := floor_eq_zero θ0 h.small
  have fN : gridFloor θ (K+1) = θ := floor_of_grid h.θgrid
  have flt : ∀ c, c ≤ K → gridFloor θ c < θ := fun c hc =>
    (floor_le θ c).lt_of_ne (fun e => off c hc (e ▸ floor_grid θ c))
  have VP : V < P := by
    have := h.FV; have := h.gX; have := h.XL; linarith
  have R1 : 1 < ref P v n - θ := by linarith [h.small]
  refine
    { HN := by omega
      ref_H := by simp [refAt, fH]
      ref_N := by simp [refAt, fN]
      roof_H := by simp [roofAt, fH]
      roof_N := by simp only [roofAt, fN, h.FV]
      ref_occ := ?_
      ref_lt := ?_
      bit_one := ?_
      bit_zero := ?_
      roof_inf := ?_
      roof_range := ?_
      roof_grid := ?_
      roof_N_grid := ?_
      F_fus := row.split.left
      F_range := ⟨by linarith, Fr.trans rP⟩
      F_grid := least_of_exact h.Fgrid h.Fexact }
  · intro c Hc cN
    refine ⟨?_, ?_, gAdd (gUp h.R_grid Hc) (floor_grid θ c)⟩
    · rcases (show c ≤ K ∨ c = K+1 by omega) with cK | rfl
      · exact (h.truncation Hc (floor_grid θ c) (floor_nonneg θ0 c) (flt c cK)
          (lt_floor_add θ c)).2.1
      · simp only [refAt, fN, sub_add_cancel]; exact h.ref_fusible
    · simp only [refAt]; linarith [floor_nonneg θ0 c]
  · intro c Hc cN
    have room := ref_room row (H := hmax g) wide
    have b : bit (c+1) ≤ bit (hmax g + 1) := bit_le (by omega)
    simp only [refAt]; linarith [floor_le θ c]
  · intro c Hc cN one
    have bs := bit_succ c
    simp only [oneAt] at one
    simp only [refAt, roofAt, one]
    constructor <;> linarith
  · intro c Hc cN zero
    have bs := bit_succ c
    simp only [oneAt] at zero
    have e : gridFloor θ (c+1) = gridFloor θ c := (floor_succ θ c).resolve_right zero
    refine ⟨by simp only [refAt, e], ?_⟩
    simp only [roofAt, e]
    linarith
  · intro c Hc cN
    have gc : EnxLimit.Grid (roofAt V (bit (hmax g)) θ c) c :=
      gAdd (gAdd (gSub (gUp h.Vgrid Hc) (gUp (grid_bit _) Hc)) (floor_grid θ c)) (grid_bit c)
    have le : θ + bit (K+1) ≤ gridFloor θ c + bit c :=
      grid_le (gAdd (gUp (floor_grid θ c) cN) (gUp (grid_bit c) cN))
        (gAdd h.θgrid (grid_bit _)) (by linarith [lt_floor_add θ c])
    apply infinite_rank_round_up_unconditional upper gc
    · simp only [roofAt]; rw [h.FV]; linarith
    · simp only [roofAt]; rw [h.FV]; linarith [floor_le θ c, bit_pos (K+1)]
  · intro c Hc cN
    have le : θ + bit (K+1) ≤ gridFloor θ c + bit c :=
      grid_le (gAdd (gUp (floor_grid θ c) cN) (gUp (grid_bit c) cN))
        (gAdd h.θgrid (grid_bit _)) (by linarith [lt_floor_add θ c])
    have top : gridFloor θ c + bit c ≤ bit (hmax g) :=
      grid_le (gUp (grid_bit _) Hc) (gAdd (floor_grid θ c) (grid_bit c))
        (by linarith [floor_le θ c, h.small])
    simp only [roofAt]
    constructor
    · rw [h.FV] at FL; linarith [bit_pos (K+1)]
    · linarith
  · intro c Hc cN
    exact least_le (gAdd (gAdd (gSub (gUp h.Vgrid Hc) (gUp (grid_bit _) Hc)) (floor_grid θ c))
      (grid_bit c))
  · have bs := bit_succ K
    have e : roofAt V (bit (hmax g)) θ (K+1) = (F - bit (K+1)) + bit K := by
      simp only [roofAt, fN, h.FV]; linarith
    obtain ⟨k, hk, lk⟩ := least_le (show EnxLimit.Grid (roofAt V (bit (hmax g)) θ (K+1)) K by
      rw [e]; exact gAdd (grid_drop h.Fgrid h.Fexact) (grid_bit K))
    exact ⟨k, by omega, lk⟩

/-- The same walk with roof tick discharged by the finite-roof law at `F - ε`
(`Tail.upper_infinite`). -/
theorem walk_pos_adj (h : PositiveCommon.Tail C P v F g n θ X V K)
    (adj : PositiveCommon.AdjacentCellTest (F - bit (K+1)) K) :
    BigRows.IndividualWalk P (ref P v n - θ) (ref P v n) F V (hmax g) (K+1)
      (refAt (ref P v n - θ) θ) (roofAt V (bit (hmax g)) θ) (oneAt θ) :=
  walk_pos h (h.upper_infinite adj)

/-- **(6), positive tail**: on the normalized pair with V of low stage `(i,j)`,
`h(R) < B_i(H+j+4) + B_i³`, `R = r - θ`. -/
theorem six_pos (gain : BigRows.GainInput P) (h : PositiveCommon.Tail C P v F g n θ X V K)
    (adj : PositiveCommon.AdjacentCellTest (F - bit (K+1)) K) {i j : ℕ}
    (stage : BigRows.LowStage V i j) :
    hmax (ref P v n - θ) < 2^(i+1)*(hmax g+j+4) + (2^(i+1))^3 :=
  BigRows.individual_of_failed h.failed gain (walk_pos_adj h adj) stage

/-- **Individual walk, positive tail**: under `l ≤ 5M−12`, V and R are Big. -/
theorem big_pos (gain : BigRows.GainInput P) (h : PositiveCommon.Tail C P v F g n θ X V K)
    (adj : PositiveCommon.AdjacentCellTest (F - bit (K+1)) K)
    (facts : BigRows.StageFacts P V (ref P v n - θ)) {M l : ℕ}
    (hM : 6 ≤ M) (l2 : 2 ≤ l) (guard : l ≤ 5*M-12) (Hl : hmax g ≤ 2*l+2)
    (Vgrid : ∃ k, k ≤ l ∧ LeastGrid V k)
    (seedR : 2^(15*(M-2)) ≤ hmax (ref P v n - θ)) :
    BigRows.Big V ∧ BigRows.Big (ref P v n - θ) :=
  BigRows.individual_big gain (walk_pos_adj h adj) facts h.failed.loss hM l2 guard Hl Vgrid seedR

end Positive

/-! ## Zero tail (θ = 0, N = H, F + ε = V) -/

section Zero
variable {C : ℕ} {P v F g : ℚ} {n : ℕ} {V : ℚ}

/-- **The individual walk, zero tail** ("For θ = 0 it is V", "the empty
suffix"). With `F = V - u`, V infinite on grid H and `M ≤ H`, the one-column walk at
`N = H` (reference `r`, roof `V`) satisfies `BigRows.IndividualWalk`. -/
theorem walk_zero (h : MinimalFailure.Failed C P v F g n)
    (wide : hmax v + 1 + n ≤ hmax g) (Vomega : InfiniteLeftRank V)
    (Vgrid : EnxLimit.Grid V (hmax g)) (FV : F = V - bit (hmax g)) :
    BigRows.IndividualWalk P (ref P v n) (ref P v n) F V (hmax g) (hmax g)
      (refAt (ref P v n) 0) (roofAt V (bit (hmax g)) 0) (oneAt 0) := by
  have row := h.row
  have hZ : Z v = v + 2 * gapOf v := rfl
  have v2 := row.band
  have gv := gapOf_pos v
  have FL := row.high.1
  have f0 : ∀ c, gridFloor (0:ℚ) c = 0 := fun c => floor_eq_zero le_rfl (bit_pos c)
  have Fr : F < ref P v n := (reference_bracket row h.ih).1
  have rP : ref P v n < P := by
    have b := (reference_bracket row h.ih).2.1
    simp only [S] at b
    linarith [gapOf_pos (ref P v n)]
  have gF : EnxLimit.Grid F (hmax g) := by rw [FV]; exact gSub Vgrid (grid_bit _)
  have VF : V = F + bit (hmax g) := by rw [FV]; ring
  have Vr : V ≤ ref P v n := by rw [VF]; exact h.outside (hmax g) gF
  have rgrid : EnxLimit.Grid (ref P v n) (hmax g) :=
    ref_grid row wide gF (by rw [ref_eq]; linarith [row.split.value])
  have roofH : ∀ c, roofAt V (bit (hmax g)) 0 c = V - bit (hmax g) + bit c := fun c => by
    simp [roofAt, f0]
  refine
    { HN := le_rfl
      ref_H := by simp [refAt, f0]
      ref_N := by simp [refAt, f0]
      roof_H := by rw [roofH]; ring
      roof_N := by rw [roofH, FV]
      ref_occ := ?_
      ref_lt := fun c Hc cN => absurd cN (by omega)
      bit_one := fun c Hc cN => absurd cN (by omega)
      bit_zero := fun c Hc cN => absurd cN (by omega)
      roof_inf := ?_
      roof_range := ?_
      roof_grid := ?_
      roof_N_grid := ?_
      F_fus := row.split.left
      F_range := ⟨by linarith, Fr.trans rP⟩
      F_grid := ⟨gF, fun j hj gj => h.offGrid (gUp gj (by omega))⟩ }
  · intro c Hc cN
    obtain rfl : c = hmax g := le_antisymm cN Hc
    simp only [refAt, f0, add_zero]
    exact ⟨membership row.lim.1 row.iv h.ih, by linarith, rgrid⟩
  · intro c Hc cN
    obtain rfl : c = hmax g := le_antisymm cN Hc
    rw [roofH, sub_add_cancel]; exact Vomega
  · intro c Hc cN
    obtain rfl : c = hmax g := le_antisymm cN Hc
    rw [roofH, sub_add_cancel]
    exact ⟨by linarith [bit_pos (hmax g)], by linarith⟩
  · intro c Hc cN
    obtain rfl : c = hmax g := le_antisymm cN Hc
    rw [roofH, sub_add_cancel]; exact least_le Vgrid
  · obtain ⟨K, hK⟩ : ∃ K, hmax g = K + 1 := ⟨hmax g - 1, by omega⟩
    have bs := bit_succ K
    have gK : EnxLimit.Grid V K := by
      have e : V = (F - bit (K+1)) + bit K := by rw [VF, hK]; linarith
      rw [e]
      have gF' : EnxLimit.Grid F (K+1) := by rw [← hK]; exact gF
      exact gAdd (grid_drop gF' (fun gk => h.offGrid (by rw [hK]; simpa using gk)))
        (grid_bit K)
    obtain ⟨k, hk, lk⟩ := least_le gK
    refine ⟨k, by omega, ?_⟩
    rw [roofH, sub_add_cancel]; exact lk

/-- **(6), zero tail** (with the empty suffix): `h(r) < B_i(H+j+4) + B_i³`. -/
theorem six_zero (gain : BigRows.GainInput P) (h : MinimalFailure.Failed C P v F g n)
    (wide : hmax v + 1 + n ≤ hmax g) (Vomega : InfiniteLeftRank V)
    (Vgrid : EnxLimit.Grid V (hmax g)) (FV : F = V - bit (hmax g)) {i j : ℕ}
    (stage : BigRows.LowStage V i j) :
    hmax (ref P v n) < 2^(i+1)*(hmax g+j+4) + (2^(i+1))^3 :=
  BigRows.individual_of_failed h gain (walk_zero h wide Vomega Vgrid FV) stage

/-- **Individual walk, zero tail**: under `l ≤ 5M−12`, V and R = r are Big. -/
theorem big_zero (gain : BigRows.GainInput P) (h : MinimalFailure.Failed C P v F g n)
    (wide : hmax v + 1 + n ≤ hmax g) (Vomega : InfiniteLeftRank V)
    (Vgrid : EnxLimit.Grid V (hmax g)) (FV : F = V - bit (hmax g))
    (facts : BigRows.StageFacts P V (ref P v n)) {M l : ℕ}
    (hM : 6 ≤ M) (l2 : 2 ≤ l) (guard : l ≤ 5*M-12) (Hl : hmax g ≤ 2*l+2)
    (Vleast : ∃ k, k ≤ l ∧ LeastGrid V k)
    (seedR : 2^(15*(M-2)) ≤ hmax (ref P v n)) :
    BigRows.Big V ∧ BigRows.Big (ref P v n) :=
  BigRows.individual_big gain (walk_zero h wide Vomega Vgrid FV) facts h.loss hM l2 guard Hl
    Vleast seedR

end Zero

end

end FusibleNumber.TheoremC.HeightBridge.EB.Individual

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Individual.floor_succ
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Individual.ref_room
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Individual.walk_pos
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Individual.walk_pos_adj
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Individual.six_pos
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Individual.big_pos
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Individual.walk_zero
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Individual.six_zero
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Individual.big_zero
