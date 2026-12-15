module

public import Fusible.Big
public import Fusible.CShape

@[expose] public section

/-!
# `JointWalk`: constructing the joint walk

`BigRows.JointWalk` asks for `pre_occ` (the prefix is occupied on grid k) and `pre_lt` at
**every** column from `k0 = min(D,M)`. In the edge row (`D = M−1`) and the bottom row
(`D = M−2`) the argument freezes the prefix at `R₀ = v+1−b_M` before M. `R₀` has
a one at column M, so it is not on grid `k0 < M`. In the bottom row also
`R₀ + b_(k0+1) = v+1+m > P`. The argument only needs these facts when the sum bit is 1
(the variable gain buys `B z`). `JointWalkZ` asks exactly that, and `jointZ`
re-proves `BigRows.joint` from it. `JointWalk.toZ` shows the old structure implies it.

`joint_walk` builds a `JointWalkZ` from the actual operands `F, g`, the reference `r`
and the named facts in `JointData`: binary digits, the carry identity of the
two operands, the prefix of `r` (frozen at `R₀` before M), both roofs' stage walks via
`GainInput.stage_step`, the g flag and its finite transition at `l+1`, and the counter
`j_g = l+1`, sufficient by odd complementation and (4) `s ≤ l+2`.
No `axiom`, no `sorry`.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.Joint
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos bit_succ)
noncomputable section

/-! ## Digits, roofs, carries -/

/-- Binary digit of `x` at column `k` (the column of `b_k`). -/
def dig (x : ℚ) (k : ℕ) : ℕ := (⌊x * 2 ^ k⌋ % 2).toNat

/-- Roof at column `k` in the convention: the truncation plus one spacing,
even at the last digit. -/
def roofAt (x : ℚ) (k : ℕ) : ℚ := gridFloor x k + bit k

/-- Carry into column `k` from the remainders of `x, y` finer than `k`. -/
def carryIn (x y : ℚ) (k : ℕ) : ℕ := (⌊(x + y) * 2 ^ k⌋ - ⌊x * 2 ^ k⌋ - ⌊y * 2 ^ k⌋).toNat

/-- The number of ones of `x` in columns `l+1..H` (for `U−g` this is `s = pc(a′)`). -/
def wt (x : ℚ) (l H : ℕ) : ℕ := ∑ k ∈ Finset.Ioc l H, dig x k

/-- The reference prefix: `R₀` before column M, then `r` truncated after column k. -/
def pre (r R0 : ℚ) (M : ℕ) (k : ℕ) : ℚ := if k < M then R0 else gridFloor r k

/-- The number of zero digits of `x` in columns `a+1..b`. -/
def zerosIn (x : ℚ) (a b : ℕ) : ℕ := ∑ c ∈ Finset.Ioc a b, (1 - dig x c)

theorem dig_cases (x : ℚ) (k : ℕ) : dig x k = 0 ∨ dig x k = 1 := by
  unfold dig; omega

theorem dig_cast (x : ℚ) (k : ℕ) : ((dig x k : ℕ) : ℤ) = ⌊x * 2 ^ k⌋ % 2 := by
  unfold dig; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))

theorem floor_succ (x : ℚ) (k : ℕ) :
    ⌊x * 2 ^ (k+1)⌋ = 2 * ⌊x * 2 ^ k⌋ + ⌊x * 2 ^ (k+1)⌋ % 2 := by
  set n := ⌊x * 2 ^ (k+1)⌋ with hn
  have e : x * 2 ^ (k+1) = 2 * (x * 2 ^ k) := by ring
  have h1 : (n : ℚ) ≤ x * 2 ^ (k+1) := Int.floor_le _
  have h2 : x * 2 ^ (k+1) < n + 1 := Int.lt_floor_add_one _
  have q : ⌊x * 2 ^ k⌋ = n / 2 := by
    rw [Int.floor_eq_iff]
    have a1 : ((n / 2 : ℤ) : ℚ) * 2 ≤ (n : ℚ) := by exact_mod_cast (by omega : n / 2 * 2 ≤ n)
    have a2 : (n : ℚ) + 1 ≤ ((n / 2 : ℤ) : ℚ) * 2 + 2 := by
      exact_mod_cast (by omega : n + 1 ≤ n / 2 * 2 + 2)
    constructor <;> linarith
  rw [q]; omega

theorem gridFloor_succ (x : ℚ) (k : ℕ) :
    gridFloor x (k+1) = gridFloor x k + dig x (k+1) * bit (k+1) := by
  have hd : ((dig x (k+1) : ℕ) : ℚ) = ((⌊x * 2 ^ (k+1)⌋ % 2 : ℤ) : ℚ) := by
    have := dig_cast x (k+1); exact_mod_cast this
  have hn : ((⌊x * 2 ^ (k+1)⌋ : ℤ) : ℚ) =
      2 * ((⌊x * 2 ^ k⌋ : ℤ) : ℚ) + ((⌊x * 2 ^ (k+1)⌋ % 2 : ℤ) : ℚ) := by
    exact_mod_cast floor_succ x k
  unfold gridFloor
  rw [hd, hn]
  simp only [bit]
  rw [pow_succ]
  field_simp
  try ring

theorem gridFloor_le (x : ℚ) (k : ℕ) : gridFloor x k ≤ x := by
  unfold gridFloor
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _

theorem lt_gridFloor_add (x : ℚ) (k : ℕ) : x < gridFloor x k + bit k := by
  unfold gridFloor
  simp only [bit]
  rw [← add_div, lt_div_iff₀ (by positivity)]
  exact Int.lt_floor_add_one _

theorem gridFloor_grid (x : ℚ) (k : ℕ) : EnxLimit.Grid (gridFloor x k) k := ⟨_, rfl⟩

theorem grid_bit (k : ℕ) : EnxLimit.Grid (bit k) k := ⟨1, by simp [bit]⟩

theorem grid_add {a b : ℚ} {k : ℕ} (ga : EnxLimit.Grid a k) (gb : EnxLimit.Grid b k) :
    EnxLimit.Grid (a + b) k := by
  obtain ⟨A, rfl⟩ := ga; obtain ⟨B, rfl⟩ := gb
  exact ⟨A + B, by push_cast; ring⟩

theorem grid_sub {a b : ℚ} {k : ℕ} (ga : EnxLimit.Grid a k) (gb : EnxLimit.Grid b k) :
    EnxLimit.Grid (a - b) k := by
  obtain ⟨A, rfl⟩ := ga; obtain ⟨B, rfl⟩ := gb
  exact ⟨A - B, by push_cast; ring⟩

theorem grid_mono {x : ℚ} {j k : ℕ} (h : j ≤ k) (g : EnxLimit.Grid x j) :
    EnxLimit.Grid x k := by
  obtain ⟨U, rfl⟩ := g
  refine ⟨U * 2 ^ (k - j), ?_⟩
  have hp : (2:ℚ) ^ k = 2 ^ j * 2 ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_cancel' h]
  push_cast
  rw [hp, mul_div_mul_right (U:ℚ) ((2:ℚ)^j) (pow_ne_zero _ two_ne_zero : (2:ℚ)^(k-j) ≠ 0)]

theorem gridFloor_eq {a x : ℚ} {k : ℕ} (ga : EnxLimit.Grid a k) (lo : a ≤ x)
    (hi : x < a + bit k) : gridFloor x k = a := by
  obtain ⟨A, rfl⟩ := ga
  have h2 : (0:ℚ) < 2 ^ k := by positivity
  have q : ⌊x * 2 ^ k⌋ = A := by
    rw [Int.floor_eq_iff]
    rw [div_le_iff₀ h2] at lo
    have hi' : x < ((A:ℚ) + 1) / 2 ^ k := by rw [add_div]; simpa [bit] using hi
    rw [lt_div_iff₀ h2] at hi'
    exact ⟨lo, hi'⟩
  unfold gridFloor; rw [q]

theorem gridFloor_lt {x : ℚ} {k : ℕ} (hx : ¬ EnxLimit.Grid x k) : gridFloor x k < x := by
  rcases (gridFloor_le x k).lt_or_eq with h | h
  · exact h
  · exact (hx (h ▸ gridFloor_grid x k)).elim

theorem gridFloor_mono (x : ℚ) {j k : ℕ} (h : j ≤ k) : gridFloor x j ≤ gridFloor x k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [gridFloor_succ]
    have : (0:ℚ) ≤ dig x (k+1) * bit (k+1) := by positivity
    linarith

theorem exists_least {x : ℚ} {k : ℕ} (g : EnxLimit.Grid x k) :
    ∃ k', k' ≤ k ∧ LeastGrid x k' := by
  classical
  have ex : ∃ j, EnxLimit.Grid x j := ⟨k, g⟩
  refine ⟨Nat.find ex, Nat.find_min' ex g, ?_⟩
  unfold LeastGrid
  exact ⟨Nat.find_spec ex, fun j hj => Nat.find_min ex hj⟩

/-! ### Roofs -/

theorem roof_one {x : ℚ} {k : ℕ} (h : dig x (k+1) = 1) : roofAt x (k+1) = roofAt x k := by
  unfold roofAt; rw [gridFloor_succ, h, bit_succ k]; push_cast; ring

theorem roof_zero {x : ℚ} {k : ℕ} (h : dig x (k+1) = 0) :
    roofAt x (k+1) = roofAt x k - bit (k+1) := by
  unfold roofAt; rw [gridFloor_succ, h, bit_succ k]; push_cast; ring

theorem roof_anti (x : ℚ) {j k : ℕ} (h : j ≤ k) : roofAt x k ≤ roofAt x j := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rcases dig_cases x (k+1) with h0 | h1
    · rw [roof_zero h0]; linarith [bit_pos (k+1)]
    · rw [roof_one h1]; exact ih

theorem lt_roof (x : ℚ) (k : ℕ) : x < roofAt x k := lt_gridFloor_add x k

theorem roof_grid (x : ℚ) (k : ℕ) : EnxLimit.Grid (roofAt x k) k :=
  grid_add (gridFloor_grid x k) (grid_bit k)

/-- Rounding (`Shape.rounded`): an occupied `x` off grid `k` has an occupied
roof at `k`. -/
theorem roof_fus {x : ℚ} {k : ℕ} (fx : IsFusible x) (x0 : 0 ≤ x)
    (hx : ¬ EnxLimit.Grid x k) : IsFusible (roofAt x k) := by
  have l1 := gridFloor_lt hx
  have l2 := lt_gridFloor_add x k
  refine Shape.rounded (s := k) fx (roof_grid x k) ?_ ?_ ?_
  · unfold roofAt; linarith [bit_pos k]
  · show roofAt x k - 1/2^k < x; unfold roofAt; simp only [bit] at *; linarith
  · show x < roofAt x k + 1/2^k; unfold roofAt; simp only [bit] at *
    have : (0:ℚ) < 1/2^k := by positivity
    linarith

/-- Rounding: the floor of an occupied `x` at `k` is occupied when nonnegative. -/
theorem floor_fus {x : ℚ} {k : ℕ} (fx : IsFusible x) (f0 : 0 ≤ gridFloor x k) :
    IsFusible (gridFloor x k) := by
  have l1 := gridFloor_le x k
  have l2 := lt_gridFloor_add x k
  refine Shape.rounded (s := k) fx (gridFloor_grid x k) f0 ?_ ?_
  · show gridFloor x k - 1/2^k < x
    have : (0:ℚ) < 1/2^k := by positivity
    linarith
  · show x < gridFloor x k + 1/2^k; simpa [bit] using l2

/-! ### The carry identity -/

theorem carry_bounds (x y : ℚ) (k : ℕ) :
    0 ≤ ⌊(x + y) * 2 ^ k⌋ - ⌊x * 2 ^ k⌋ - ⌊y * 2 ^ k⌋ ∧
      ⌊(x + y) * 2 ^ k⌋ - ⌊x * 2 ^ k⌋ - ⌊y * 2 ^ k⌋ ≤ 1 := by
  have a1 : ((⌊x * 2 ^ k⌋ : ℤ) : ℚ) ≤ x * 2 ^ k := Int.floor_le _
  have a2 : x * 2 ^ k < ⌊x * 2 ^ k⌋ + 1 := Int.lt_floor_add_one _
  have b1 : ((⌊y * 2 ^ k⌋ : ℤ) : ℚ) ≤ y * 2 ^ k := Int.floor_le _
  have b2 : y * 2 ^ k < ⌊y * 2 ^ k⌋ + 1 := Int.lt_floor_add_one _
  have s1 : ((⌊(x + y) * 2 ^ k⌋ : ℤ) : ℚ) ≤ (x + y) * 2 ^ k := Int.floor_le _
  have s2 : (x + y) * 2 ^ k < ⌊(x + y) * 2 ^ k⌋ + 1 := Int.lt_floor_add_one _
  have e : (x + y) * 2 ^ k = x * 2 ^ k + y * 2 ^ k := by ring
  have lo : ((⌊x * 2 ^ k⌋ + ⌊y * 2 ^ k⌋ : ℤ) : ℚ) < ⌊(x + y) * 2 ^ k⌋ + 1 := by
    push_cast; linarith
  have hi : ((⌊(x + y) * 2 ^ k⌋ : ℤ) : ℚ) < ⌊x * 2 ^ k⌋ + ⌊y * 2 ^ k⌋ + 2 := by linarith
  have lo' : ⌊x * 2 ^ k⌋ + ⌊y * 2 ^ k⌋ < ⌊(x + y) * 2 ^ k⌋ + 1 := by exact_mod_cast lo
  have hi' : ⌊(x + y) * 2 ^ k⌋ < ⌊x * 2 ^ k⌋ + ⌊y * 2 ^ k⌋ + 2 := by exact_mod_cast hi
  omega

theorem carry_le (x y : ℚ) (k : ℕ) : carryIn x y k ≤ 1 := by
  have := carry_bounds x y k; unfold carryIn; omega

/-- **Carry identity**: `x+y+e_(k+1) = z+2e_k` for the operand digits
`x,y` and the sum digit `z` at column `k+1`. -/
theorem carry_identity (x y : ℚ) (k : ℕ) :
    dig x (k+1) + dig y (k+1) + carryIn x y (k+1) = dig (x + y) (k+1) + 2 * carryIn x y k := by
  have hx := floor_succ x k
  have hy := floor_succ y k
  have hs := floor_succ (x + y) k
  have e0 := carry_bounds x y k
  have e1 := carry_bounds x y (k+1)
  unfold dig carryIn
  omega

/-- Adding a point of grid M does not change digits finer than M (`F+g = c+r`). -/
theorem dig_add_grid {c r : ℚ} {M k : ℕ} (cM : EnxLimit.Grid c M) (hk : M ≤ k) :
    dig (c + r) (k+1) = dig r (k+1) := by
  obtain ⟨C, rfl⟩ := cM
  set t := k + 1 - M with ht
  have t1 : 1 ≤ t := by omega
  have hp : (2:ℚ) ^ (k+1) = 2 ^ M * 2 ^ t := by rw [← pow_add]; congr 1; omega
  have e : ((C:ℚ) / 2 ^ M + r) * 2 ^ (k+1) = ((C * 2 ^ t : ℤ) : ℚ) + r * 2 ^ (k+1) := by
    rw [hp]; push_cast; field_simp
    try ring
  have h2 : (2:ℤ) ^ t = 2 * 2 ^ (t - 1) := by rw [← pow_succ']; congr 1; omega
  unfold dig
  rw [e, Int.floor_intCast_add, h2]
  congr 1
  rw [show C * (2 * 2 ^ (t - 1)) + ⌊r * 2 ^ (k+1)⌋ =
      ⌊r * 2 ^ (k+1)⌋ + 2 * (C * 2 ^ (t - 1)) by ring, Int.add_mul_emod_self_left]

/-! ### Odd complementation -/

private theorem roof_sub_eq (g : ℚ) {l k : ℕ} (hlk : l < k) :
    (roofAt g l - g) * 2 ^ k =
      (((⌊g * 2 ^ l⌋ + 1) * 2 ^ (k - l) : ℤ) : ℚ) - g * 2 ^ k := by
  have hp : (2:ℚ) ^ k = 2 ^ l * 2 ^ (k - l) := by rw [← pow_add]; congr 1; omega
  unfold roofAt gridFloor
  simp only [bit]
  rw [hp]
  push_cast
  field_simp
  try ring

/-- Strictly between `l` and an off-grid column `k`, the deficit `U−g` (`U` the roof at
`l`) has the complementary digit. -/
theorem dig_compl {g : ℚ} {l k : ℕ} (hlk : l < k) (ng : ¬ EnxLimit.Grid g k) :
    dig (roofAt g l - g) k = 1 - dig g k := by
  set G := ⌊g * 2 ^ k⌋ with hG
  have g1 : (G : ℚ) ≤ g * 2 ^ k := Int.floor_le _
  have g2 : g * 2 ^ k < G + 1 := Int.lt_floor_add_one _
  have g3 : (G : ℚ) ≠ g * 2 ^ k := by
    intro h
    exact ng ⟨G, (eq_div_iff (by positivity)).2 h.symm⟩
  have g1' : (G : ℚ) < g * 2 ^ k := lt_of_le_of_ne g1 g3
  have fl : ⌊(roofAt g l - g) * 2 ^ k⌋ = (⌊g * 2 ^ l⌋ + 1) * 2 ^ (k - l) - G - 1 := by
    rw [roof_sub_eq g hlk, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have h2 : (2:ℤ) ^ (k - l) = 2 * 2 ^ (k - l - 1) := by rw [← pow_succ']; congr 1; omega
  have hq : (⌊g * 2 ^ l⌋ + 1) * 2 ^ (k - l) = 2 * ((⌊g * 2 ^ l⌋ + 1) * 2 ^ (k - l - 1)) := by rw [h2]; ring
  unfold dig
  rw [fl, hq, ← hG]
  generalize (⌊g * 2 ^ l⌋ + 1) * 2 ^ (k - l - 1) = Q
  omega

/-- At column H the deficit `U−g` of a point of least depth H has digit one. -/
theorem dig_top {g : ℚ} {l Hm : ℕ} (hl : l ≤ Hm) (gH : EnxLimit.Grid g (Hm+1))
    (ng : ¬ EnxLimit.Grid g Hm) : dig (roofAt g l - g) (Hm+1) = 1 := by
  obtain ⟨Gh, hg⟩ := gH
  have e : g * 2 ^ (Hm+1) = (Gh : ℚ) := by rw [hg]; field_simp
  have odd : Gh % 2 = 1 := by
    by_contra h
    apply ng
    refine ⟨Gh / 2, ?_⟩
    have : Gh = 2 * (Gh / 2) := by omega
    rw [hg]
    conv_lhs => rw [this]
    push_cast
    rw [pow_succ]
    field_simp
    try ring
  have fl : ⌊(roofAt g l - g) * 2 ^ (Hm+1)⌋ = (⌊g * 2 ^ l⌋ + 1) * 2 ^ (Hm + 1 - l) - Gh := by
    rw [roof_sub_eq g (by omega), e, ← Int.cast_sub, Int.floor_intCast]
  have h2 : (2:ℤ) ^ (Hm + 1 - l) = 2 * 2 ^ (Hm - l) := by rw [← pow_succ']; congr 1; omega
  have hq : (⌊g * 2 ^ l⌋ + 1) * 2 ^ (Hm + 1 - l) = 2 * ((⌊g * 2 ^ l⌋ + 1) * 2 ^ (Hm - l)) := by
    rw [h2]; ring
  unfold dig
  rw [fl, hq]
  generalize (⌊g * 2 ^ l⌋ + 1) * 2 ^ (Hm - l) = Q
  omega

/-- **Odd complementation**: the weight `s` of `U−g` in columns
`l+1..H` is one more than the number of zero digits of g in columns `l+1..H−1`. -/
theorem weight_compl {g : ℚ} {l Hm : ℕ} (hl : l ≤ Hm) (gH : EnxLimit.Grid g (Hm+1))
    (ng : ¬ EnxLimit.Grid g Hm) :
    wt (roofAt g l - g) l (Hm+1) = (∑ k ∈ Finset.Ioc l Hm, (1 - dig g k)) + 1 := by
  unfold wt
  rw [Finset.sum_Ioc_succ_top hl]
  simp only [dig_top hl gH ng]
  congr 1
  refine Finset.sum_congr rfl (fun k hk => ?_)
  obtain ⟨a, b⟩ := Finset.mem_Ioc.1 hk
  exact dig_compl a (fun h => ng (grid_mono b h))

/-! ## The corrected walk structure -/

/-- `BigRows.JointWalk` with `pre_occ` and `pre_lt` asked only at columns where the sum
bit is 1, which is the only place the argument uses them. -/
structure JointWalkZ (P R V roofF0 roofG0 : ℚ) (k0 Hm : ℕ) (pre : ℕ → ℚ)
    (x y z e iF jF iG jG : ℕ → ℕ) : Prop where
  hk : k0 ≤ Hm
  pre_end : pre Hm = R
  /-- "Rounding r supplies all required occupants", at a one. -/
  pre_gain : ∀ k, k0 ≤ k → k < Hm → z k = 1 →
    IsFusible (pre k) ∧ 1 ≤ pre k ∧ EnxLimit.Grid (pre k) k ∧ IsFusible (pre (k+1)) ∧
      pre k + bit (k+1) < P
  pre_step : ∀ k, k0 ≤ k → k < Hm → (z k = 1 ∧ pre (k+1) = pre k + bit (k+1)) ∨
    (z k = 0 ∧ pre (k+1) = pre k)
  carry : ∀ k, k0 ≤ k → k < Hm → x k + y k + e (k+1) = z k + 2*e k ∧ e k ≤ 1
  sideF : ∀ k, k0 ≤ k → k < Hm →
    BigRows.SideStep (x k) (iF k) (jF k) (iF (k+1)) (jF (k+1)) k
  sideG : ∀ k, k0 ≤ k → k < Hm →
    BigRows.SideStep (y k) (iG k) (jG k) (iG (k+1)) (jG (k+1)) k
  initF : BigRows.LowStage roofF0 (iF k0) (jF k0) ∧ 2 < roofF0 ∧ roofF0 < P ∧
    ∃ k, k ≤ k0 ∧ LeastGrid roofF0 k
  initG : 1 ≤ iG k0 ∧ BigRows.LowStage roofG0 (iG k0 - 1) (jG k0) ∧ 2 < roofG0 ∧
    roofG0 < P ∧ ∃ k, k ≤ k0 ∧ LeastGrid roofG0 k
  e0 : e k0 ≤ 1
  endF : BigRows.LowStage V (iF Hm) (jF Hm)

/-- The old structure implies the corrected one. -/
theorem JointWalk.toZ {P R V roofF0 roofG0 : ℚ} {k0 Hm : ℕ} {pre : ℕ → ℚ}
    {x y z e iF jF iG jG : ℕ → ℕ}
    (w : BigRows.JointWalk P R V roofF0 roofG0 k0 Hm pre x y z e iF jF iG jG) :
    JointWalkZ P R V roofF0 roofG0 k0 Hm pre x y z e iF jF iG jG where
  hk := w.hk
  pre_end := w.pre_end
  pre_gain k a b _ := by
    obtain ⟨f, o, g⟩ := w.pre_occ k a b.le
    exact ⟨f, o, g, (w.pre_occ (k+1) (by omega) b).1, w.pre_lt k a b⟩
  pre_step := w.pre_step
  carry := w.carry
  sideF := w.sideF
  sideG := w.sideG
  initF := w.initF
  initG := w.initG
  e0 := w.e0
  endF := w.endF

/-- **Joint walk** on the corrected walk: the same statement and proof as
`BigRows.joint`, using the prefix facts only at a one. -/
theorem jointZ {P R V roofF0 roofG0 : ℚ} {k0 Hm : ℕ} {pre : ℕ → ℚ}
    {x y z e iF jF iG jG : ℕ → ℕ} (gain : BigRows.GainInput P)
    (w : JointWalkZ P R V roofF0 roofG0 k0 Hm pre x y z e iF jF iG jG)
    (six : hmax R < 2^(iF Hm+1)*(Hm+1+jF Hm+4) + (2^(iF Hm+1))^3)
    (startH : 2^(6*k0+1) ≤ hmax (pre k0)) : False := by
  obtain ⟨stF, F2, FP, kF, kFle, lgF⟩ := w.initF
  obtain ⟨iG1, stG, G2, GP, kG, kGle, lgG⟩ := w.initG
  have pF := (gain.low_price _ _ _ _ stF F2 FP lgF).1
  have pG := (gain.low_price _ _ _ _ stG G2 GP lgG).1
  have core := BigRows.joint_core w.hk (fun k => hmax (pre k))
    (fun k => k+jG k+jF k+5+e k) (fun k => iG k+iF k+1) z (by
      intro k hk hkH
      obtain ⟨cy, ek⟩ := w.carry k hk hkH
      refine ⟨?_, by omega,
        BigRows.joint_column cy ek (w.sideF k hk hkH) (w.sideG k hk hkH)⟩
      intro B B1 hB
      rcases w.pre_step k hk hkH with ⟨z1, ep⟩ | ⟨z0, ep⟩
      · obtain ⟨fp, p1, gp, fp', lt⟩ := w.pre_gain k hk hkH z1
        rw [ep] at fp' ⊢
        have := gain.variable_gain (pre k) k B p1 fp gp fp' lt B1 hB
        rw [z1, mul_one]; exact this
      · rw [z0, ep]; simp)
    (BigRows.joint_start (k0 := k0) (by omega) (by omega) (by have := w.e0; omega) startH)
  rw [w.pre_end] at core
  have b : 2^(iF Hm+1) ≤ 2^(iG Hm+iF Hm+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have m1 := Nat.mul_le_mul b (show Hm+1+jF Hm+4 ≤ Hm+jG Hm+jF Hm+5+e Hm by omega)
  have m2 := Nat.pow_le_pow_left b 3
  omega

/-! ## One side of the walk -/

theorem lowStage_inf {x : ℚ} {i j : ℕ} (h : BigRows.LowStage x i j) : InfiniteLeftRank x := by
  obtain ⟨b, -, e⟩ := h
  unfold ExactOrderedOmegaDerivative at e
  exact ((orderedOmegaDerivative_spec b x).1 e.1).1

/-- One column of one operand: a one keeps the roof and the stage; a zero lowers the
roof by `b_(k+1)` and `GainInput.stage_step` decrements j or resets; the transition
from `(0,0)` to finite rank is excluded by the infinite next roof. -/
theorem side_step {P : ℚ} (gain : BigRows.GainInput P) {x x' : ℚ} {i j k d : ℕ}
    (dd : d = 0 ∨ d = 1) (st : BigRows.LowStage x i j) (two : 2 < x) (ltP : x < P)
    (grid : EnxLimit.Grid x k) (h1 : d = 1 → x' = x) (h0 : d = 0 → x' = x - bit (k+1))
    (fx' : IsFusible x') (two' : 2 < x') (inf' : InfiniteLeftRank x') :
    ∃ i' j', BigRows.SideStep d i j i' j' k ∧ BigRows.LowStage x' i' j' := by
  rcases dd with rfl | rfl
  · have e := h0 rfl
    subst e
    obtain ⟨k', k'le, lg⟩ := exists_least grid
    have h := gain.stage_step x i j k' (k+1) st two ltP lg (by omega) fx' two'
    by_cases hj : 0 < j
    · exact ⟨i, j-1, Or.inr (Or.inl ⟨rfl, hj, rfl, by omega⟩), h.1 hj⟩
    · have hj0 : j = 0 := by omega
      by_cases hi : 0 < i
      · obtain ⟨j', hj', s⟩ := h.2.1 hj0 hi
        exact ⟨i-1, j', Or.inr (Or.inr ⟨rfl, by omega, hj'⟩), s⟩
      · exact ((h.2.2 (by omega) hj0) inf').elim
  · have e := h1 rfl
    subst e
    exact ⟨i, j, Or.inl ⟨rfl, rfl, rfl⟩, st⟩

/-- The stage walk of one roof sequence over columns `k0..K`. -/
theorem side_walk {P : ℚ} (gain : BigRows.GainInput P) {pt : ℕ → ℚ} {d : ℕ → ℕ}
    {k0 K : ℕ} (hK : k0 ≤ K) (dd : ∀ k, d k = 0 ∨ d k = 1)
    (one : ∀ k, k0 ≤ k → k < K → d k = 1 → pt (k+1) = pt k)
    (zero : ∀ k, k0 ≤ k → k < K → d k = 0 → pt (k+1) = pt k - bit (k+1))
    (fus : ∀ k, k0 ≤ k → k ≤ K → IsFusible (pt k))
    (two : ∀ k, k0 ≤ k → k ≤ K → 2 < pt k)
    (ltP : ∀ k, k0 ≤ k → k ≤ K → pt k < P)
    (grid : ∀ k, k0 ≤ k → k ≤ K → EnxLimit.Grid (pt k) k)
    (inf : ∀ k, k0 ≤ k → k ≤ K → InfiniteLeftRank (pt k))
    {i0 j0 : ℕ} (st : BigRows.LowStage (pt k0) i0 j0) :
    ∃ i j : ℕ → ℕ, i k0 = i0 ∧ j k0 = j0 ∧
      (∀ k, k0 ≤ k → k < K → BigRows.SideStep (d k) (i k) (j k) (i (k+1)) (j (k+1)) k) ∧
      (∀ k, k0 ≤ k → k ≤ K → BigRows.LowStage (pt k) (i k) (j k)) := by
  suffices h : ∀ n, k0 ≤ n → n ≤ K → ∃ i j : ℕ → ℕ, i k0 = i0 ∧ j k0 = j0 ∧
      (∀ k, k0 ≤ k → k < n → BigRows.SideStep (d k) (i k) (j k) (i (k+1)) (j (k+1)) k) ∧
      (∀ k, k0 ≤ k → k ≤ n → BigRows.LowStage (pt k) (i k) (j k)) from h K hK le_rfl
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro _
    refine ⟨fun _ => i0, fun _ => j0, rfl, rfl, fun k a b => absurd b (by omega), fun k a b => ?_⟩
    rw [show k = k0 by omega]; exact st
  | succ n hn ih =>
    intro nK
    obtain ⟨i, j, hi0, hj0, ss, ls⟩ := ih (by omega)
    obtain ⟨i', j', s', l'⟩ := side_step gain (dd n) (ls n hn le_rfl) (two n hn (by omega))
      (ltP n hn (by omega)) (grid n hn (by omega)) (one n hn (by omega))
      (zero n hn (by omega)) (fus (n+1) (by omega) nK) (two (n+1) (by omega) nK)
      (inf (n+1) (by omega) nK)
    refine ⟨fun k => if k ≤ n then i k else i', fun k => if k ≤ n then j k else j',
      by simp [hn, hi0], by simp [hn, hj0], fun k a b => ?_, fun k a b => ?_⟩
    · rcases (show k < n ∨ k = n by omega) with h | rfl
      · simp only [show k ≤ n by omega, show k+1 ≤ n by omega, ↓reduceIte]
        exact ss k a h
      · simp only [le_refl, ↓reduceIte, show ¬ k+1 ≤ k by omega, ↓reduceIte]
        exact s'
    · rcases (show k ≤ n ∨ k = n+1 by omega) with h | rfl
      · simp only [h, ↓reduceIte]; exact ls k a h
      · simp only [show ¬ n+1 ≤ n by omega, ↓reduceIte]; exact l'

theorem sideStep_succ {d i j i' j' k : ℕ} (h : BigRows.SideStep d i j i' j' k) :
    BigRows.SideStep d (i+1) j (i'+1) j' k := by
  unfold BigRows.SideStep at *; omega

/-! ## The facts used, and the construction -/

/-- The named facts at one failed tuple.
`F, g` the operands, `r` the reference, `c` the coarse partner, `R₀ = v+1−b_M`,
`R = r−θ`, `V` the F roof at `H−1`, `k0 = min(D,M)`, `l` the last infinite g scale,
`Hm = H−1`. -/
structure JointData (P F g r c R R0 V : ℚ) (k0 M l Hm : ℕ) : Prop where
  /-- `k0 = min(D,M) ≤ M`. -/
  k0M : k0 ≤ M
  /-- `H ≥ M+4`. -/
  MHm : M ≤ Hm
  /-- `k0 ≤ D ≤ l`. -/
  k0l : k0 ≤ l
  /-- `l+6 ≤ H` ((5)). -/
  lHm : l < Hm
  fF : IsFusible F
  fg : IsFusible g
  fr : IsFusible r
  /-- `F, g ≥ L > 2` ((2)). -/
  F2 : 2 < F
  g2 : 2 < g
  /-- `r < P` ((2)). -/
  rP : r < P
  /-- `F ∉ G_(H−1)` (residual hypothesis). -/
  nF : ¬ EnxLimit.Grid F Hm
  /-- g is a successor of height H: on `G_H`, not on `G_(H−1)`. -/
  gH : EnxLimit.Grid g (Hm+1)
  ng : ¬ EnxLimit.Grid g Hm
  /-- `F+g = c+r` with `c = L−d` on grid M ((2)). -/
  sum : F + g = c + r
  cM : EnxLimit.Grid c M
  /-- `R₀ = v+1−b_M` on grid M, `R₀ ≤ r < R₀+d` (`0 ≤ f < d`, (2)), `R₀ ≥ 1`. -/
  R0M : EnxLimit.Grid R0 M
  R0r : R0 ≤ r
  rR0 : r < R0 + bit M
  R01 : 1 ≤ R0
  /-- In edge and bottom the sum bit is zero at columns `k0+1..M`. In carry `k0 = M` and this is empty. -/
  low_zero : ∀ k, k0 ≤ k → k < M → dig (F + g) (k+1) = 0
  /-- `R = r−θ` is r truncated at `H−1`: even `⌊r/u⌋`. Only `θ < b_(H−1)` is used. -/
  RHm : EnxLimit.Grid R Hm
  Rr : R ≤ r
  rR : r < R + bit Hm
  /-- `F = V−u+θ`, `0 ≤ θ < u`, V on `G_(H−1)` ((5)). Only `V−2u ≤ F < V` is used. -/
  VHm : EnxLimit.Grid V Hm
  VF : V - bit Hm ≤ F
  FV : F < V
  /-- Both initial roofs below P (strict at a low stage). -/
  FP0 : roofAt F k0 < P
  GP0 : roofAt g k0 < P
  /-- The F roof stays infinite through `2u`. -/
  infF : ∀ k, k0 ≤ k → k ≤ Hm → InfiniteLeftRank (roofAt F k)
  /-- `l` is the last infinite g scale. -/
  infG : ∀ k, k0 ≤ k → k ≤ l → InfiniteLeftRank (roofAt g k)
  finG : ¬ InfiniteLeftRank (roofAt g (l+1))
  /-- (4): `s ≤ l+2`, s the weight of `U−g = a′u`. -/
  weight : wt (roofAt g l - g) l (Hm+1) ≤ l + 2

/-- The g side: stages while infinite (index `i_g+1`, flag φ = 1), the reset to
`(0, l+1)` at the finite transition, then the counter `l+1 − #zeros`. -/
theorem g_walk {P F g r c R R0 V : ℚ} {k0 M l Hm : ℕ} (gain : BigRows.GainInput P)
    (D : JointData P F g r c R R0 V k0 M l Hm) {i1 j1 : ℕ}
    (sG : BigRows.LowStage (roofAt g k0) i1 j1) :
    ∃ iG jG : ℕ → ℕ, iG k0 = i1 + 1 ∧ jG k0 = j1 ∧
      BigRows.LowStage (roofAt g k0) (iG k0 - 1) (jG k0) ∧
      ∀ k, k0 ≤ k → k < Hm →
        BigRows.SideStep (dig g (k+1)) (iG k) (jG k) (iG (k+1)) (jG (k+1)) k := by
  have offg : ∀ k, k ≤ Hm → ¬ EnxLimit.Grid g k := fun k hk h => D.ng (grid_mono hk h)
  have g0 : (0:ℚ) ≤ g := by linarith [D.g2]
  obtain ⟨ig, jg, hi0, hj0, ss, -⟩ := side_walk (pt := roofAt g) (d := fun k => dig g (k+1))
    gain D.k0l (fun k => dig_cases g (k+1)) (fun k _ _ h => roof_one h)
    (fun k _ _ h => roof_zero h)
    (fun k _ b => roof_fus D.fg g0 (offg k (by have := D.lHm; omega)))
    (fun k _ _ => lt_trans D.g2 (lt_roof g k))
    (fun k a _ => lt_of_le_of_lt (roof_anti g a) D.GP0)
    (fun k _ _ => roof_grid g k) D.infG sG
  -- the transition column is a zero: otherwise the roof at l+1 is the infinite roof at l
  have zl : dig g (l+1) = 0 := by
    rcases dig_cases g (l+1) with h | h
    · exact h
    · exact (D.finG (by rw [roof_one h]; exact D.infG l D.k0l le_rfl)).elim
  -- counter sufficiency: the zeros after the transition number at most l
  have hlm : l + 1 ≤ Hm := by have := D.lHm; omega
  have split : ∑ c ∈ Finset.Ioc l Hm, (1 - dig g c) = (1 - dig g (l+1)) + zerosIn g (l+1) Hm := by
    unfold zerosIn
    rw [← Finset.sum_Ioc_consecutive (fun c => 1 - dig g c) (Nat.le_succ l) hlm,
      Nat.Ioc_succ_singleton, Finset.sum_singleton]
  have hZ : zerosIn g (l+1) Hm ≤ l := by
    have w := weight_compl (le_of_lt D.lHm) D.gH D.ng
    rw [split, zl] at w
    have := D.weight
    omega
  have Zmono : ∀ k, l+1 ≤ k → k ≤ Hm → zerosIn g (l+1) k ≤ zerosIn g (l+1) Hm := by
    intro k a b
    unfold zerosIn
    rw [← Finset.sum_Ioc_consecutive (fun c => 1 - dig g c) a b]
    exact Nat.le_add_right _ _
  have Zsucc : ∀ k, l+1 ≤ k →
      zerosIn g (l+1) (k+1) = zerosIn g (l+1) k + (1 - dig g (k+1)) := by
    intro k a; unfold zerosIn; rw [Finset.sum_Ioc_succ_top a]
  have Zl : zerosIn g (l+1) (l+1) = 0 := by simp [zerosIn]
  refine ⟨fun k => if k ≤ l then ig k + 1 else 0,
    fun k => if k ≤ l then jg k else l + 1 - zerosIn g (l+1) k, by simp [D.k0l, hi0], by simp [D.k0l, hj0],
    by simpa [D.k0l, hi0, hj0] using sG, fun k a b => ?_⟩
  rcases (show k < l ∨ k = l ∨ l < k by omega) with h | h | h
  · simp only [show k ≤ l by omega, show k+1 ≤ l by omega, ↓reduceIte]
    exact sideStep_succ (ss k a h)
  · simp only [show k ≤ l by omega, show ¬ k+1 ≤ l by omega, ↓reduceIte]
    have zk : dig g (k+1) = 0 := by rw [h]; exact zl
    have Zk : zerosIn g (l+1) (k+1) = 0 := by rw [h]; exact Zl
    rw [zk, Zk]
    exact Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)
  · simp only [show ¬ k ≤ l by omega, show ¬ k+1 ≤ l by omega, ↓reduceIte]
    have zs := Zsucc k (by omega)
    have zm := Zmono (k+1) (by omega) (by omega)
    rcases dig_cases g (k+1) with h0 | h1
    · rw [h0] at zs ⊢
      exact Or.inr (Or.inl ⟨rfl, by omega, rfl, by omega⟩)
    · rw [h1] at zs ⊢
      exact Or.inl ⟨rfl, rfl, by omega⟩

/-- **The joint walk on the actual points**. If both initial
roofs at `k0` have low stages, the digits of F and g, the carries, the reference prefix
and the stage walks of both roofs form a `JointWalkZ` ending at V. -/
theorem joint_walk {P F g r c R R0 V : ℚ} {k0 M l Hm : ℕ} (gain : BigRows.GainInput P)
    (D : JointData P F g r c R R0 V k0 M l Hm) {i0 j0 i1 j1 : ℕ}
    (sF : BigRows.LowStage (roofAt F k0) i0 j0) (sG : BigRows.LowStage (roofAt g k0) i1 j1) :
    ∃ iF jF iG jG : ℕ → ℕ,
      JointWalkZ P R V (roofAt F k0) (roofAt g k0) k0 Hm (pre r R0 M)
        (fun k => dig F (k+1)) (fun k => dig g (k+1)) (fun k => dig (F + g) (k+1))
        (carryIn F g) iF jF iG jG ∧
      iF k0 = i0 ∧ jF k0 = j0 ∧ iG k0 = i1 + 1 ∧ jG k0 = j1 := by
  have hk : k0 ≤ Hm := le_trans D.k0M D.MHm
  have F0 : (0:ℚ) ≤ F := by linarith [D.F2]
  have offF : ∀ k, k ≤ Hm → ¬ EnxLimit.Grid F k := fun k hk h => D.nF (grid_mono hk h)
  obtain ⟨iF, jF, hi0, hj0, ssF, lsF⟩ := side_walk (pt := roofAt F)
    (d := fun k => dig F (k+1)) gain hk (fun k => dig_cases F (k+1))
    (fun k _ _ h => roof_one h) (fun k _ _ h => roof_zero h)
    (fun k _ b => roof_fus D.fF F0 (offF k b))
    (fun k _ _ => lt_trans D.F2 (lt_roof F k))
    (fun k a _ => lt_of_le_of_lt (roof_anti F a) D.FP0)
    (fun k _ _ => roof_grid F k) D.infF sF
  obtain ⟨iG, jG, gi0, gj0, gst, ssG⟩ := g_walk gain D sG
  have trM : gridFloor r M = R0 := gridFloor_eq D.R0M D.R0r D.rR0
  have preM : ∀ k, M ≤ k → pre r R0 M k = gridFloor r k := fun k h => by
    simp [pre, show ¬ k < M by omega]
  have zr : ∀ k, M ≤ k → dig (F + g) (k+1) = dig r (k+1) := fun k h => by
    rw [D.sum]; exact dig_add_grid D.cM h
  refine ⟨iF, jF, iG, jG, ⟨hk, ?_, ?_, ?_, ?_, ssF, ssG, ?_, ?_, carry_le F g k0, ?_⟩,
    hi0, hj0, gi0, gj0⟩
  · -- pre_end
    rw [preM Hm D.MHm]; exact gridFloor_eq D.RHm D.Rr D.rR
  · -- pre_gain
    intro k a b z1
    have z1' : dig (F + g) (k+1) = 1 := z1
    have kM : M ≤ k := by
      by_contra h
      have := D.low_zero k a (by omega)
      omega
    have dr : dig r (k+1) = 1 := by rw [← zr k kM]; exact z1'
    have step : gridFloor r (k+1) = gridFloor r k + bit (k+1) := by
      rw [gridFloor_succ, dr]; simp
    have ge : R0 ≤ gridFloor r k := by
      have := gridFloor_mono r kM; rw [trM] at this; exact this
    rw [preM k kM, preM (k+1) (by omega)]
    refine ⟨floor_fus D.fr (by linarith [D.R01]), by linarith [D.R01], gridFloor_grid r k,
      floor_fus D.fr (by rw [step]; linarith [D.R01, bit_pos (k+1)]), ?_⟩
    rw [← step]; exact lt_of_le_of_lt (gridFloor_le r (k+1)) D.rP
  · -- pre_step
    intro k a b
    by_cases kM : M ≤ k
    · rw [preM k kM, preM (k+1) (by omega), gridFloor_succ]
      show (dig (F + g) (k+1) = 1 ∧ _) ∨ (dig (F + g) (k+1) = 0 ∧ _)
      rw [zr k kM]
      rcases dig_cases r (k+1) with h | h
      · right; rw [h]; simp
      · left; rw [h]; simp
    · right
      refine ⟨D.low_zero k a (by omega), ?_⟩
      have e1 : pre r R0 M k = R0 := by simp [pre, show k < M by omega]
      rw [e1]
      by_cases k1 : k + 1 < M
      · simp [pre, k1]
      · rw [preM (k+1) (by omega), show k + 1 = M by omega, trM]
  · -- carry
    intro k _ _
    exact ⟨carry_identity F g k, carry_le F g k⟩
  · -- initF
    refine ⟨lsF k0 le_rfl hk, lt_trans D.F2 (lt_roof F k0), D.FP0, exists_least (roof_grid F k0)⟩
  · -- initG
    refine ⟨by omega, gst, lt_trans D.g2 (lt_roof g k0), D.GP0, exists_least (roof_grid g k0)⟩
  · -- endF: the F roof at H−1 is V
    have fl : gridFloor F Hm = V - bit Hm :=
      gridFloor_eq (grid_sub D.VHm (grid_bit Hm)) D.VF (by linarith [D.FV])
    have : roofAt F Hm = V := by unfold roofAt; rw [fl]; ring
    rw [← this]; exact lsF Hm hk le_rfl

/-- **Joint walk, Big form, on the actual points**: at least one initial roof
at `k0` is Big. Inputs: the gain rows, the split (`StageFacts.split`), (6) at V for every
low stage of V (`BigRows.individual`), and the start price `h(R₀) ≥ 2^(6k0+1)`
(`BigRows.joint_start_of_seed`). -/
theorem joint_big {P F g r c R R0 V : ℚ} {k0 M l Hm : ℕ} (gain : BigRows.GainInput P)
    (D : JointData P F g r c R R0 V k0 M l Hm)
    (split : ∀ x : ℚ, InfiniteLeftRank x → 2 < x → x < P →
      BigRows.Big x ∨ ∃ i j, BigRows.LowStage x i j)
    (six : ∀ i j, BigRows.LowStage V i j → hmax R < 2^(i+1)*(Hm+1+j+4) + (2^(i+1))^3)
    (startH : 2^(6*k0+1) ≤ hmax R0) :
    BigRows.Big (roofAt F k0) ∨ BigRows.Big (roofAt g k0) := by
  have hk : k0 ≤ Hm := le_trans D.k0M D.MHm
  rcases split _ (D.infF k0 le_rfl hk) (lt_trans D.F2 (lt_roof F k0)) D.FP0 with bF | ⟨i, j, sF⟩
  · exact .inl bF
  rcases split _ (D.infG k0 le_rfl D.k0l) (lt_trans D.g2 (lt_roof g k0)) D.GP0 with
    bG | ⟨i', j', sG⟩
  · exact .inr bG
  exfalso
  obtain ⟨iF, jF, iG, jG, w, -⟩ := joint_walk gain D sF sG
  have p0 : pre r R0 M k0 = R0 := by
    unfold pre
    split_ifs with h
    · rfl
    · rw [show k0 = M by have := D.k0M; omega]; exact gridFloor_eq D.R0M D.R0r D.rR0
  exact jointZ gain w (six _ _ w.endF) (by rw [p0]; exact startH)

end

#print axioms floor_succ
#print axioms gridFloor_succ
#print axioms carry_identity
#print axioms dig_add_grid
#print axioms dig_compl
#print axioms dig_top
#print axioms weight_compl
#print axioms JointWalk.toZ
#print axioms jointZ
#print axioms side_step
#print axioms side_walk
#print axioms g_walk
#print axioms joint_walk
#print axioms joint_big

end FusibleNumber.TheoremC.HeightBridge.EB.Joint
