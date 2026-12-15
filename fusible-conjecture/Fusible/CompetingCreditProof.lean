-- `CompetingCreditProof`: proof of the `Integration` slot CompetingCredit.
-- The competing pair F* = V − τ + θ, g* = SX;
-- offsets a'u and w − τ of weight s, one integer band of lower integer at least 2, prefix credit
-- with zero surplus on grid H.
module

public import Fusible.Integration

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.L_competingcredit
open GapA2 Cell EnxLimit Freeze MinimalFailure PositiveCommon
open Theorem6 (bit bit_pos bit_lt)
open Integration (Last CompetingCredit tail tail_bounds)
noncomputable section

/-! ## Binary words -/

/-- Two words summing to all ones of length `k` have total weight `k`
(the same statement as ComplementaryDeficits' private hel). -/
theorem pc_all_ones (k a b : ℕ) (sum : a + b = 2^k - 1) : pc a + pc b = k := by
  induction k generalizing a b with
  | zero =>
    norm_num at sum
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    simp [ha, hb, pc_zero]
  | succ k rec =>
    have positive : 1 ≤ (2:ℕ)^k := Nat.one_le_two_pow
    rw [pow_succ] at sum
    have halves : a/2 + b/2 = (2:ℕ)^k - 1 := by omega
    have tail : a%2 + b%2 = 1 := by omega
    have h := rec (a/2) (b/2) halves
    rw [pc_rec a, pc_rec b]
    omega

/-- Dropping `j ≤ k` low bits of two complementary words of length `k`
leaves two complementary words of length `k - j`. -/
theorem div_all_ones : ∀ (j k x y : ℕ), j ≤ k → x + y = 2^k - 1 →
    x / 2^j + y / 2^j = 2^(k-j) - 1 := by
  intro j
  induction j with
  | zero => intro k x y _ h; simpa using h
  | succ j ih =>
    intro k x y hjk h
    have h' := ih k x y (by omega) h
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    have e : (2:ℕ)^(k-j) = 2 * 2^(k-(j+1)) := by
      rw [← pow_succ']; congr 1; omega
    rw [e] at h'
    have one : 1 ≤ (2:ℕ)^(k-(j+1)) := Nat.one_le_two_pow
    generalize x / 2^j = p at *
    generalize y / 2^j = q at *
    generalize (2:ℕ)^(k-(j+1)) = K at *
    omega

theorem pc_le_of_lt {b m : ℕ} (hb : b < 2^m) : pc b ≤ m := by
  have := pc_all_ones m b (2^m - 1 - b) (by omega)
  omega

/-- The count comparison on one column: the deficit word of the
competing truncation has its `s = pc b` ones first, the original has the
complement of `b` below the common prefix `C0`. -/
theorem top_le (C0 m a b j : ℕ) (comp : a + b = 2^m) (ha : 1 ≤ a) :
    pc ((C0*2^m + (2^(m - pc b) - 1)) / 2^j) ≤ pc ((C0*2^m + (a-1)) / 2^j) := by
  have r1 : 2^(m - pc b) - 1 < 2^m := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.sub_le m (pc b))
    have := Nat.one_le_two_pow (n := m - pc b)
    omega
  have r2 : a - 1 < 2^m := by omega
  rcases le_or_gt m j with hj | hj
  · have q : ∀ r, r < 2^m → (C0*2^m + r) / 2^j = C0 / 2^(j-m) := by
      intro r hr
      have e : (2:ℕ)^j = 2^m * 2^(j-m) := by rw [← pow_add]; congr 1; omega
      rw [e, ← Nat.div_div_eq_div_mul]
      congr 1
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hr, zero_add]
    rw [q _ r1, q _ r2]
  · have q : ∀ r, r < 2^m → (C0*2^m + r) / 2^j = 2^(m-j) * C0 + r / 2^j := by
      intro r hr
      have e : C0 * 2^m = 2^j * (2^(m-j) * C0) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj.le, mul_comm]
      rw [e, Nat.mul_add_div (by positivity)]
    have lt : ∀ r, r < 2^m → r / 2^j < 2^(m-j) := by
      intro r hr
      apply Nat.div_lt_of_lt_mul
      rw [← pow_add, Nat.add_sub_of_le hj.le]; exact hr
    rw [q _ r1, q _ r2, pc_split _ _ _ (lt _ r1), pc_split _ _ _ (lt _ r2)]
    apply Nat.add_le_add_left
    have sum : (a-1)/2^j + b/2^j = 2^(m-j) - 1 := div_all_ones j m (a-1) b hj.le (by omega)
    have w := pc_all_ones (m-j) _ _ sum
    have pb : pc (b/2^j) ≤ pc b := Cell.pc_div_le b j
    rcases le_or_gt j (m - pc b) with js | js
    · have e := div_all_ones j (m - pc b) (2^(m - pc b) - 1) 0 js (by simp)
      simp only [Nat.zero_div, add_zero] at e
      rw [e, pc_pow_sub_one]
      omega
    · have z : (2^(m - pc b) - 1) / 2^j = 0 := by
        apply Nat.div_eq_of_lt
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) js.le
        have := Nat.one_le_two_pow (n := m - pc b)
        omega
      rw [z, pc_zero]
      exact Nat.zero_le _

/-- Threshold count of a positive point `M/2^H` at a column `k ≤ H`. -/
theorem cnt_form {E : ℚ} {H k M : ℕ} (hk : k ≤ H) (hM : 0 < M) (hE : E = (M:ℚ) / 2^H) :
    GapA2.cnt E (-(k:ℤ)) = pc ((M-1) / 2^(H-k)) := by
  rw [Cell.cnt_neg]
  congr 1
  have pj : (0:ℚ) < 2^(H-k) := by positivity
  have hr := Nat.mod_lt (M-1) (show 0 < 2^(H-k) by positivity)
  have hdm := Nat.div_add_mod (M-1) (2^(H-k))
  generalize (M-1) / 2^(H-k) = q at *
  generalize (M-1) % 2^(H-k) = r at *
  have e : E * 2^k = (M:ℚ) / 2^(H-k) := by
    rw [hE]
    have : (2:ℚ)^H = 2^(H-k) * 2^k := by rw [← pow_add]; congr 1; omega
    rw [this]; field_simp
  have hM' : (M:ℚ) = 2^(H-k) * q + r + 1 := by
    have : M = 2^(H-k) * q + r + 1 := by omega
    exact_mod_cast this
  have hr' : (r:ℚ) + 1 ≤ 2^(H-k) := by exact_mod_cast hr
  have c : ⌈E * 2^k⌉ = (q:ℤ) + 1 := by
    rw [Int.ceil_eq_iff, e]
    push_cast
    constructor
    · rw [lt_div_iff₀ pj, hM']
      have : (r:ℚ) ≥ 0 := by positivity
      nlinarith
    · rw [div_le_iff₀ pj, hM']
      nlinarith
  rw [c]; simp

/-! ## The slot -/

/-- **Competing credit**. On a failed row with the last-scale data, the two
truncations `x = V − a·u` and `y = V − τ`, `τ = b_{h(X)+1} = b_{l+s}`, lie in one
integer band `[N, N+1)` with `N ≥ 2`, and the competing deficit word is
prefix-dominated by the original one on grid `H` with zero surplus. -/
theorem CompetingCredit_proved : CompetingCredit := by
  unfold CompetingCredit
  intro C n D l a b P v F g X V f z hx
  dsimp only
  rw [hx]
  obtain ⟨m, hm⟩ : ∃ m, hmax g = l + m := ⟨hmax g - l, by have := z.finer; omega⟩
  have comp : a + b = 2^m := by
    have e : hmax g - l = m := by omega
    have := z.comp; rw [e] at this; exact this
  have a1 : 1 ≤ a := by have := z.odd; omega
  have b1 : 1 ≤ b := by have := z.odd'; omega
  have am : a < 2^m := by omega
  have s1 : 0 < pc b := pc_pos b b1
  have sm : pc b ≤ m := pc_le_of_lt (by omega : b < 2^m)
  -- the band: V > 2 ("lower integer at least 2")
  obtain ⟨t0, tu⟩ := tail_bounds P v g n
  have hZ := f.row.high.1
  change v + 2 * gapOf v ≤ F at hZ
  have v2 := f.row.band
  have gv := gapOf_pos v
  have au : bit (hmax g) ≤ (a:ℚ)/2^(hmax g) := by
    change (1:ℚ)/2^(hmax g) ≤ _
    exact div_le_div_of_nonneg_right (by exact_mod_cast a1) (by positivity)
  have V2 : 2 < V := by linarith [z.left]
  have g2 : EnxLimit.Grid (2:ℚ) l := ⟨2 * 2^l, by push_cast; field_simp⟩
  have Vw2 : 2 ≤ V - bit l := grid_le (gSub z.gridV (grid_bit l)) g2 (by linarith)
  have N2 : 2 ≤ ⌊V - bit l⌋₊ := Nat.le_floor (by exact_mod_cast Vw2)
  have NV : (⌊V - bit l⌋₊ : ℚ) ≤ V - bit l := Nat.floor_le (by linarith)
  have VN : V - bit l < ⌊V - bit l⌋₊ + 1 := Nat.lt_floor_add_one _
  generalize ⌊V - bit l⌋₊ = N at N2 NV VN
  have gN : EnxLimit.Grid ((N:ℚ)+1) l := ⟨((N:ℤ)+1) * 2^l, by push_cast; field_simp⟩
  have VN1 : V ≤ N + 1 := grid_le gN z.gridV (by linarith)
  have aw : (a:ℚ)/2^(hmax g) < bit l := by
    have : (a:ℚ) < 2^m := by exact_mod_cast am
    change (a:ℚ)/2^(hmax g) < 1/2^l
    rw [hm, pow_add, div_lt_div_iff₀ (by positivity) (by positivity)]
    have p : (0:ℚ) < 2^l := by positivity
    nlinarith
  have tw : bit (l + pc b) < bit l := bit_lt (by omega)
  have a0 : 0 < (a:ℚ)/2^(hmax g) := div_pos (by exact_mod_cast a1) (by positivity)
  refine ⟨N, N2, by linarith, by linarith, by linarith, by linarith [bit_pos (l + pc b)], ?_⟩
  -- prefix credit: common prefix C0 on grid l, then the two offsets
  obtain ⟨Zc, hZc⟩ := gSub gN z.gridV
  have hz : (0:ℤ) ≤ Zc := by
    have : (0:ℚ) ≤ (Zc:ℚ) := by
      by_contra! neg
      have : (Zc:ℚ)/2^l < 0 := div_neg_of_neg_of_pos neg (by positivity)
      linarith
    exact_mod_cast this
  obtain ⟨C0, rfl⟩ := Int.eq_ofNat_of_zero_le hz
  push_cast at hZc
  have eX : (N:ℚ) + 1 - (V - (a:ℚ)/2^(hmax g)) = ((C0*2^m + a : ℕ):ℚ) / 2^(hmax g) := by
    rw [show (N:ℚ) + 1 - (V - (a:ℚ)/2^(hmax g)) = ((N:ℚ)+1-V) + (a:ℚ)/2^(hmax g) by ring,
      hZc, hm, pow_add]
    push_cast
    field_simp
  have eY : (N:ℚ) + 1 - (V - bit (l + pc b)) =
      ((C0*2^m + 2^(m - pc b) : ℕ):ℚ) / 2^(hmax g) := by
    rw [show (N:ℚ) + 1 - (V - bit (l + pc b)) = ((N:ℚ)+1-V) + bit (l + pc b) by ring, hZc, hm]
    have e2 : (2:ℚ)^(l+m) = 2^l * 2^m := pow_add _ _ _
    have e3 : (2:ℚ)^m = 2^(pc b) * 2^(m - pc b) := by rw [← pow_add]; congr 1; omega
    change _ + (1:ℚ)/2^(l + pc b) = _
    push_cast
    rw [e2, e3, pow_add]
    field_simp
  have Mx : 0 < C0*2^m + a := by omega
  have My : 0 < C0*2^m + 2^(m - pc b) := by have := Nat.one_le_two_pow (n := m - pc b); omega
  have ord : ∀ k ≤ hmax g, GapA2.cnt ((N:ℚ) + 1 - (V - bit (l + pc b))) (-(k:ℤ)) ≤
      GapA2.cnt ((N:ℚ) + 1 - (V - (a:ℚ)/2^(hmax g))) (-(k:ℤ)) := by
    intro k hk
    rw [cnt_form hk My eY, cnt_form hk Mx eX,
      Nat.add_sub_assoc (Nat.one_le_two_pow (n := m - pc b)), Nat.add_sub_assoc a1]
    exact top_le C0 m a b _ comp a1
  unfold Theorem6.GridCredit.PrefixCredit
  dsimp only
  refine ⟨⟨((C0*2^m + a : ℕ) : ℤ), by rw [eX, Int.cast_natCast]⟩,
    ⟨((C0*2^m + 2^(m - pc b) : ℕ) : ℤ), by rw [eY, Int.cast_natCast]⟩, ord, ?_⟩
  simpa using ord (hmax g) le_rfl

end

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_competingcredit.CompetingCredit_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_competingcredit.top_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.L_competingcredit.cnt_form

end FusibleNumber.TheoremC.HeightBridge.EB.L_competingcredit
