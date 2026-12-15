module
public import Mathlib.Tactic.LinearCombination
public import Fusible.UpperWire

@[expose] public section

/-!
# UPPER after at least two limit departures

The two cutoff rows.
The large-part cases compare words at a limit on the reference chain. The
small-part cases use exact heights after descending through the run of 1.
-/

namespace FusibleNumber.UpperBands

open GapA2 Cell SE1 FusibleNumber.Splits RunWords UpperChain UpperDigits UpperN1

abbrev p (k : ℕ) : ℚ := 1 / 2 ^ k

private theorem p_pos (k : ℕ) : 0 < p k := by positivity
private theorem p_le {i j : ℕ} (h : i ≤ j) : p j ≤ p i :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
private theorem p_step (k : ℕ) : p k = 2 * p (k + 1) := by
  dsimp [p]; rw [pow_succ]; ring

private theorem high_data {x r a b : ℚ} {n : ℕ} (hS : High x n r a b) :
    InW x r ∧ r < uOf x n r ∧ 0 < x + 1 - r ∧ x + 1 - r ≤ p (hmax x + n) := by
  exact ⟨(UpperWire.high_inW hS).1, (UpperWire.high_inW hS).2,
    by linarith [hS.hrhi], by linarith [hS.hrlo]⟩

local notation "CountShift" => UpperWire.CS
local notation "shift_comp" => UpperWire.CS.comp

/-- A step has one obligatory deletion, plus a nonempty head at every non-successor. -/
theorem step_shift {F r Y t : ℚ} (hs : Step F r Y t) (hF : IsFusible F) :
    ∃ A, CountShift F r Y t 1 A ∧ (¬ IsSucc F → 1 ≤ A) ∧ (IsSucc F → A = 0) := by
  classical
  by_cases hu : IsSucc F
  · refine ⟨0, ?_, fun h => (h hu).elim, fun _ => rfl⟩
    intro i
    simpa using UpperWire.step_cnt_succ hs hF hu i
  · obtain ⟨A, hA, hc⟩ := UpperWire.step_CS_limit hs hF hu
    exact ⟨A, hc, fun _ => hA, fun h => (hu h).elim⟩

private theorem cnt_prefix {d : ℚ} {k : ℕ} (M : ℕ) (hd : 0 < d) (hdk : d ≤ p k)
    {i : ℤ} (hi : 1 ≤ cnt d i) : i < -(k : ℤ) ∧ cnt ((M : ℚ) / 2 ^ k + d) i = pc M + cnt d i := by
  have hq := (one_le_cnt_iff hd i).mp hi
  have hil : i < -(k : ℤ) := by
    by_contra! h
    have e : (p k : ℚ) ≤ 2 ^ i := by
      dsimp [p]; rw [one_div, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ (by norm_num) h
    linarith
  have he : (2 : ℚ) ^ ((-(k : ℤ) - i).toNat) * 2 ^ i = p k := by
    dsimp [p]; rw [← zpow_natCast, ← zpow_add₀ (by norm_num), one_div, ← zpow_natCast, ← zpow_neg]
    congr 1; omega
  refine ⟨hil, ?_⟩
  have := cnt_split M ((-(k : ℤ) - i).toNat) i d hd (he.symm ▸ hdk)
  rw [he, show (M : ℚ) * p k = (M : ℚ) / 2 ^ k by dsimp [p]; ring] at this
  exact this

private theorem reflection_of_counts {B d R : ℚ} {k M j A W : ℕ}
    (hd : 0 < d) (hdk : d ≤ p k) (hj : 1 ≤ j)
    (hR : ∀ i : ℤ, cnt R i = cnt d (i - j) - (j + A))
    (hadd : ∀ i : ℤ, i < -(k : ℤ) → cnt ((M : ℚ) / 2 ^ k + d) i ≤ cnt B i + W)
    (hW : W ≤ pc M + A) : Pw B R := by
  intro i hi
  have h₁ := cnt_le_add d (i - (j : ℤ)) (j - 1)
  rw [show i - (j : ℤ) + ((j - 1 : ℕ) : ℤ) = i - 1 by omega] at h₁
  rw [hR] at hi ⊢
  have ⟨hi', he⟩ := cnt_prefix M hd hdk (i := i - 1) (by omega)
  have := hadd (i - 1) hi'
  omega

private theorem upper_at_anchor {x r a b F t : ℚ} {n j : ℕ}
    (hS : High x n r a b) (hIH : IH (uOf x n r)) (hc : Chain x r j F t)
    (hns : ¬ IsSucc F) (hb : b < F + 1) (hpw : Pw (F + 1 - b) (F + 1 - t)) :
    hmax b + j ≤ hmax r := by
  obtain ⟨hw, hru, -, -⟩ := high_data hS
  obtain ⟨hF, ht, hwt, htu, hh⟩ := hc.exact hIH hS.hx hS.hr hw hru
  have hpw' : Pw (Edef F b) (Edef F t) := by
    apply MonP.Pw_unscale (-((hmax F + 1 : ℕ) : ℤ))
    have e (v : ℚ) : (2 : ℚ) ^ (-((hmax F + 1 : ℕ) : ℤ)) * Edef F v = F + 1 - v := by
      rw [edef_abs, mul_comm (F + 1 - v), ← mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, one_mul]
    rwa [e, e]
  exact Nat.add_le_add_right (MonP.monStar _ hIH F t b hF hns ht hwt hS.hb hb (high_b_lt_u hS) htu hpw') j |>.trans hh.ge

/-- At a limit anchor, a reflection prefix and enough deleted head bits pay for the
lower partner's terminating weight. The upper partner need not be in this window. -/
theorem upper_of_reflection {x r a b F t : ℚ} {n j A M N L : ℕ}
    (hS : High x n r a b) (hIH : IH (uOf x n r)) (hc : Chain x r j F t)
    (hns : ¬ IsSucc F) (hb : b < F + 1) (hj : 1 ≤ j) (hA : CountShift x r F t j A)
    (he : (F + 1 - b) + (N : ℚ) / 2 ^ L = (M : ℚ) / 2 ^ (hmax x + n) + (x + 1 - r))
    (hw : pc N ≤ pc M + A) : hmax b + j ≤ hmax r := by
  obtain ⟨-, -, hd, hdk⟩ := high_data hS
  apply upper_at_anchor hS hIH hc hns hb
  refine reflection_of_counts hd hdk hj hA (W := pc N) (fun i _ => ?_) hw
  rw [← he]
  exact cnt_add_dyadic _ (by linarith) N L i

/-- Digit positions and the tail statistic after a counted prefix. -/
theorem shift_digits {F r Y t : ℚ} {j A : ℕ}
    (h : CountShift F r Y t j A) (hd : IsDy (F + 1 - r)) (hR : IsDy (Y + 1 - t)) :
    (∀ i : ℕ, 1 ≤ i → lv (Y + 1 - t) i = lv (F + 1 - r) (j + A + i) - j) ∧
      gv (Y + 1 - t) = gv (F + 1 - r) + A := by
  refine ⟨fun i hi => ?_, UpperWire.gv_shift hd h⟩
  rw [Nat.add_comm (j + A) i]
  exact UpperWire.lv_shift hR hd h hi

/-- The exact height of an itinerary ending at frame 1. -/
theorem height_at_one {F r t u : ℚ} {j A : ℕ} (hc : Chain F r j 1 t)
    (hIH : IH u) (hF : IsFusible F) (hr : IsFusible r) (hw : InW F r) (hru : r < u)
    (h : CountShift F r 1 t j A) (hd : IsDy (F + 1 - r)) :
    (hmax r : ℤ) = 1 + lv (F + 1 - r) (j + A + 1) + gv (F + 1 - r) + A := by
  obtain ⟨-, ht, hwt, -, hh⟩ := hc.exact hIH hF hr hw hru
  have ht0 : 0 < t := by have := hwt.1; rw [R2.gapOf_one] at this; linarith
  have ht2 : t < 2 := by linarith [hwt.2]
  have hDt := isDy_two_sub ht ht0 ht2
  have h' : CountShift F r 1 t j A := h
  obtain ⟨hl, hg⟩ := shift_digits h' hd (show IsDy ((1 : ℚ) + 1 - t) by norm_num; exact hDt)
  have hh' := lemmaH_digits ht ht0 ht2
  have hlt := hl 1 le_rfl
  norm_num at hlt hg
  rw [← lv_one hDt, hlt, hg] at hh'
  omega

private theorem cnt_grid {B : ℚ} (hB : 0 < B) {k : ℕ} (hBk : B ≤ p k) (M : ℕ)
    (i : ℤ) (hi : i ≤ -(k : ℤ)) : cnt ((M : ℚ) * p k + B) i = pc M + cnt B i := by
  have he : (2 : ℚ) ^ ((-(k : ℤ) - i).toNat) * 2 ^ i = p k := by
    dsimp [p]; rw [← zpow_natCast, ← zpow_add₀ (by norm_num), one_div, ← zpow_natCast, ← zpow_neg]
    congr 1; omega
  have := cnt_split M ((-(k : ℤ) - i).toNat) i B hB (he.symm ▸ hBk)
  rwa [he] at this

private theorem carry_grid {B : ℚ} {N L s M : ℕ} (hB : 0 < B) (hB' : B < p (s + 1))
    (hC : (N : ℚ) / 2 ^ L < p (s + 1)) (hs : p (s + 1) < B + (N : ℚ) / 2 ^ L)
    (i : ℤ) (hi : i ≤ -(s : ℤ) - 2) :
    cnt ((M : ℚ) * p s + B + (N : ℚ) / 2 ^ L) i + 1 ≤ cnt ((M : ℚ) * p s + B) i + pc N := by
  have hp := p_step s
  have e (v : ℚ) : v * (2 : ℚ) ^ (s + 2) = v / p (s + 2) := by dsimp [p]; field_simp
  have ep : (2 : ℚ) * p (s + 2) = p (s + 1) := (p_step (s + 1)).symm
  let m : ℕ := (-(s + 2 : ℤ) - i).toNat
  -- Scale the small pieces so the carry is across 2.
  have hscale (v : ℚ) : cnt (v * 2 ^ (s + 2)) (i + (s : ℤ) + 2) = cnt v i := by
    rw [← zpow_natCast, cnt_mul_zpow]; congr 1; push_cast; ring
  have hn : ((N * 2 ^ (s + 2) : ℕ) : ℚ) / 2 ^ L = (N : ℚ) / 2 ^ L * 2 ^ (s + 2) := by push_cast; ring
  have hm : -(m : ℤ) = i + (s : ℤ) + 2 := by dsimp [m]; omega
  have hmerge := UpperRange.cnt_merge (B * 2 ^ (s + 2)) (by positivity)
      (by rw [e, div_lt_iff₀ (p_pos _) , ep]; exact hB') (N * 2 ^ (s + 2)) L
      (by rw [hn, e, div_lt_iff₀ (p_pos _), ep]; exact hC)
      (by rw [hn, ← add_mul, e, lt_div_iff₀ (p_pos _), ep]; exact hs) m
  rw [hn, ← add_mul, hm, hscale, hscale, pc_mul_two_pow] at hmerge
  rw [add_assoc, cnt_grid (k := s) (lt_trans (p_pos _) hs) (by linarith) M i (by omega),
    cnt_grid (k := s) hB (by linarith) M i (by omega)]
  omega

private theorem p_grid {i k : ℕ} (h : i ≤ k) : (2 : ℚ) ^ (k - i) * p k = p i := by
  have he : k - i + i = k := by omega
  dsimp [p]
  rw [show (2 : ℚ) ^ k = 2 ^ (k - i) * 2 ^ i by rw [← pow_add, he]]
  field_simp

private theorem pc_append (M l : ℕ) (hl : 1 ≤ l) : pc (2 ^ l * M + 1) = pc M + 1 := by
  rw [pc_split l M 1 (Nat.one_lt_two_pow (by omega)), pc_one]

private theorem run_formula {F : ℚ} (hF : IsFusible F) (v : ℕ) :
    sj F v + 2 * gapOf (sj F v) = F + 2 * gapOf F := by
  rw [gap_pow v (sj_fus hF v).2, sj_eq, ← two_gapOf]; ring

private theorem Ygap (i : ℕ) : gapOf (LimFacts.Y i) = p (i + 3) := by
  rw [gapOf_eq, (LimFacts.Y_facts i).2.2.2, show 2 + i + 1 = i + 3 by omega]

/-- The reflection comparison at the second limit for a run strictly below `3/2`.
The chain and its head count are supplied by the itinerary; no entry-window
hypothesis on `b` is needed at the anchor. -/
theorem upper_at_previousY {x r a b t : ℚ} {n j A i v : ℕ}
    (hS : High x n r a b) (hIH : IH (uOf x n r)) (hx : x = sj (LimFacts.Y (i + 1)) v)
    (hc : Chain x r j (LimFacts.Y i) t) (hj : 1 ≤ j) (hA : 1 ≤ A)
    (hshift : CountShift x r (LimFacts.Y i) t j A) (hb : b < LimFacts.Y i + 1) : hmax b + j ≤ hmax r := by
  obtain ⟨-, -, hd, hdk⟩ := high_data hS
  let d := x + 1 - r
  let k := hmax x + n
  have hk : k = i + 3 + v + n := by
    dsimp [k]; rw [hx, (sj_fus (LimFacts.Y_facts (i + 1)).1 v).2, (LimFacts.Y_facts (i + 1)).2.2.2]; omega
  have he : 2 * gapOf x = p (i + 3 + v) := by
    rw [two_gapOf, hx, (sj_fus (LimFacts.Y_facts (i + 1)).1 v).2, (LimFacts.Y_facts (i + 1)).2.2.2]
    rw [show 2 + (i + 1) + v = i + 3 + v by omega]
  have hz := run_formula (LimFacts.Y_facts (i + 1)).1 v
  rw [← hx, Ygap, LimFacts.Y] at hz
  change x + 2 * gapOf x = 3 / 2 - p (i + 1 + 1) + 2 * p (i + 1 + 3) at hz
  rw [show i + 1 + 1 = i + 2 by omega, show i + 1 + 3 = i + 3 + 1 by omega, ← p_step (i + 3)] at hz
  have hp := p_step (i + 2)
  have hab : a + b = 4 - p (i + 2) - (p (i + 3 + v) + p k + d) := by
    have := hS.hsum
    change a + b = x + 2 * gapOf x - p k + r at this
    dsimp [d]; linarith
  have hC : p (i + 3) < 2 - a := by
    have h₁ := p_pos (i + 3 + v)
    have h₂ := p_pos k
    linarith [hS.hab]
  obtain ⟨L, N, hN, hCL, hweight⟩ := weightE hS.ha (by linarith [p_pos (i + 3)])
  let Q := 2 ^ i - 1
  let M := 2 ^ n * (2 ^ (v + 1) * (2 * Q + 1) + 1) + 1
  have hQ : (Q : ℚ) * p (i + 1) = 1 / 2 - p (i + 1) := by
    dsimp [Q, p]; push_cast [Nat.one_le_two_pow]; rw [pow_succ]; field_simp
  have hM : (M : ℚ) / 2 ^ k = (Q : ℚ) * p (i + 1) + p (i + 2) + p (i + 3 + v) + p k := by
    rw [div_eq_mul_one_div]; change (M : ℚ) * p k = _
    have e₁ := p_grid (i := i + 3 + v) (k := k) (by omega)
    have e₂ := p_grid (i := i + 2) (k := i + 3 + v) (by omega)
    rw [show k - (i + 3 + v) = n by omega] at e₁
    rw [show i + 3 + v - (i + 2) = v + 1 by omega] at e₂
    dsimp [M]; push_cast
    rw [p_step (i + 1)]
    linear_combination (2 ^ (v + 1) * (2 * (Q : ℚ) + 1) + 1) * e₁ + (2 * (Q : ℚ) + 1) * e₂
  have hpcM : pc M = i + 3 := by
    dsimp [M]; rw [pc_append _ _ hS.hn, pc_append _ _ (by omega), pc_two_mul_add_one, pc_pow_sub_one]
  have hsum : (LimFacts.Y i + 1 - b) + (N : ℚ) / 2 ^ L = (M : ℚ) / 2 ^ k + d := by
    rw [← hCL, hM, hQ, LimFacts.Y]; change (3 / 2 - p (i + 1) + 1 - b) + (2 - a) = _; linarith
  rcases le_or_gt (p (i + 2)) (2 - a) with hlarge | hsmall
  · have hw := top_pos_le hN (by rwa [← hCL] : p (i + 2) ≤ (N : ℚ) / 2 ^ L)
    exact upper_of_reflection hS hIH hc (LimFacts.Y_facts i).2.2.1 hb hj hshift hsum (by omega)
  · have hw := top_pos_le hN (by rw [← hCL]; exact hC.le : p (i + 3) ≤ (N : ℚ) / 2 ^ L)
    apply upper_at_anchor hS hIH hc (LimFacts.Y_facts i).2.2.1 hb
    apply reflection_of_counts hd hdk hj hshift (M := M) (W := pc N - 1) _ (by omega)
    intro q hq
    let B := p (i + 2) + (p (i + 3 + v) + p k + d) - (2 - a)
    have hBp : B < p (i + 2) := by dsimp [B]; linarith [hS.hab]
    have hB0 : 0 < B := by dsimp [B]; linarith [p_pos (i + 3 + v), p_pos k]
    have eB : LimFacts.Y i + 1 - b = (Q : ℚ) * p (i + 1) + B := by
      rw [LimFacts.Y, hQ]; dsimp [B]; linarith
    have hmerge := carry_grid (N := N) (L := L) (s := i + 1) (M := Q) hB0 (by simpa using hBp)
      (by rw [← hCL]; simpa using hsmall) (by rw [← hCL]; dsimp [B]; linarith [p_pos (i + 3 + v), p_pos k]) q
      (by omega)
    rw [← eB, hsum] at hmerge
    change cnt ((M : ℚ) / 2 ^ k + d) q ≤ cnt (LimFacts.Y i + 1 - b) q + (pc N - 1)
    omega

local notation "chain_join" => UpperWire.Chain.append
local notation "chain_agree" => UpperWire.Chain.unique

private theorem chain_split {F r Y t : ℚ} {i j : ℕ} (h : Chain F r (i + j) Y t) :
    ∃ G s, Chain F r i G s ∧ Chain G s j Y t := by
  simpa using UpperWire.Chain.split h i (Nat.le_add_right i j)

private theorem entry_top {b F r Y t G s : ℚ} {i j : ℕ} (h : EntryPrefix b F r j Y t)
    (hc : Chain F r i G s) (hij : i < j) : b < G + 1 := by
  have := UpperWire.EntryPrefix.missed h i G s hij hc
  linarith [gapOf_pos G]

private theorem step_window {F r G s : ℚ} (hs : Step F r G s) : InW G s := (UpperWire.step_next hs).2

private theorem step_from_run {F r Y s : ℚ} {v : ℕ} (hF : IsFusible F)
    (hstep : Step (sj F (v + 1)) r Y s) : Y = sj F v := by
  have hG := (sj_fus hF v).1
  have he := sj_succ hF v
  have hg := SE1.gap_half (hmax_succ hG)
  change gapOf (sj F v + gapOf (sj F v)) = gapOf (sj F v) / 2 at hg
  have hb := MonP.base_of_succ hG he (by rw [he, hg]; ring) (MonP.InW.wc hstep.1)
  exact le_antisymm (hb.2.2 Y hstep.2.1.1 hstep.2.1.2.1) (hstep.2.1.2.2 _ hG hb.2.1)

private theorem run_prefix {F r : ℚ} (hF : IsFusible F) (v : ℕ)
    (hw : InW (sj F v) r) : ∃ t, Chain (sj F v) r v F t ∧ CountShift (sj F v) r F t v 0 ∧ InW F t := by
  induction v generalizing r with
  | zero =>
    rw [sj_zero] at hw ⊢
    exact ⟨r, .nil _ _, by intro q; simp, hw⟩
  | succ v ih =>
    let G := sj F v
    have hG := (sj_fus hF v).1
    have he : sj F (v + 1) = G + gapOf G := sj_succ hF v
    have hpos : 0 < sj F (v + 1) := by rw [he]; linarith [hG.nonneg, gapOf_pos G]
    obtain ⟨Y, s, hstep⟩ := step_exists (sj_fus hF (v + 1)).1 hpos hw
    have hY : Y = G := step_from_run hF hstep
    subst Y
    have hsucc : IsSucc (sj F (v + 1)) := ⟨G, hG, he⟩
    obtain ⟨A, hshift, -, hA⟩ := step_shift hstep (sj_fus hF (v + 1)).1
    obtain rfl : A = 0 := hA hsucc
    obtain ⟨t, hc, hc', ht⟩ := ih (step_window hstep)
    refine ⟨t, .cons hstep hc, ?_, ht⟩
    simpa [Nat.add_comm] using shift_comp hshift hc'

private theorem run_before {F r Y t : ℚ} {v i : ℕ} (hF : IsFusible F)
    (h : Chain (sj F v) r i Y t) (hi : i < v) : IsSucc Y := by
  induction v generalizing r i Y t with
  | zero => omega
  | succ v ih =>
    have hsucc : IsSucc (sj F (v + 1)) := ⟨sj F v, (sj_fus hF v).1, sj_succ hF v⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · cases h; exact hsucc
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      cases h with
      | cons hs ht => exact ih (step_from_run hF hs ▸ ht) (by omega)

private theorem run_mem_sj {F x : ℚ} (hF : IsFusible F) (hx : IsFusible x) (hlo : F ≤ x)
    (hhi : x < F + 2 * gapOf F) : ∃ v : ℕ, x = sj F v := by
  obtain ⟨v, hv, -⟩ := SE1.run_mem hF hx hlo hhi
  refine ⟨v, ?_⟩
  rw [sj_eq, ← two_gapOf, hv]; ring

private theorem Y_lower {i : ℕ} : LimFacts.Y i + 2 * gapOf (LimFacts.Y i) = LimFacts.Y (i + 1) := by
  rw [Ygap, LimFacts.Y, LimFacts.Y]
  change (3 : ℚ) / 2 - p (i + 1) + 2 * p (i + 3) = 3 / 2 - p (i + 1 + 1)
  rw [show i + 1 + 1 = i + 2 by omega, ← p_step (i + 2), p_step (i + 1)]; ring

private theorem step_between {F r G s : ℚ} (hF : IsFusible F) (hs : Step F r G s) :
    F - 2 * gapOf F ≤ G ∧ G < F := by
  obtain ⟨h, h', -, -⟩ := cell_setup hF hs.1 hs.2.1
  exact ⟨h, by linarith [gapOf_pos G]⟩

private theorem previousY_step {i : ℕ} {r G s : ℚ} (hs : Step (LimFacts.Y (i + 1)) r G s) :
    ∃ v : ℕ, G = sj (LimFacts.Y i) v := by
  obtain ⟨hl, hu⟩ := step_between (LimFacts.Y_facts (i + 1)).1 hs
  rw [Ygap] at hl
  have h := p_pos (i + 3)
  have hlo : LimFacts.Y i ≤ G := by
    unfold LimFacts.Y at hl ⊢
    change 3 / 2 - p (i + 1 + 1) - 2 * p (i + 1 + 3) ≤ G at hl
    change 3 / 2 - p (i + 1) ≤ G
    rw [show i + 1 + 3 = i + 3 + 1 by omega, ← p_step (i + 3)] at hl
    rw [p_step (i + 1)]
    linarith [p_step (i + 2)]
  exact run_mem_sj (LimFacts.Y_facts i).1 hs.2.1.1 hlo (by rwa [Y_lower])

private theorem chain_frames {F r G s : ℚ} {j : ℕ} (h : Chain F r j G s) (hF : IsFusible F) :
    IsFusible G ∧ G ≤ F ∧ (0 < j → G < F) := by
  induction h with
  | nil => exact ⟨hF, le_rfl, by omega⟩
  | cons hs _ ih =>
    obtain ⟨hG, hle, _⟩ := ih hs.2.1.1
    have hlt := (step_between hF hs).2
    exact ⟨hG, hle.trans hlt.le, fun _ => hle.trans_lt hlt⟩

private theorem chain_next {F r G s Y t : ℚ} {i j : ℕ} (hb : Chain F r j Y t)
    (hc : Chain F r i G s) (hi : i < j) : ∃ J q, Step G s J q := by
  obtain ⟨P, w, h₁, h₂⟩ := chain_split (i := i) (j := j - i) (by
    simpa only [Nat.add_sub_of_le hi.le] using hb)
  obtain ⟨rfl, rfl⟩ := chain_agree hc h₁
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show j - i ≠ 0 by omega)
  rw [hk] at h₂
  cases h₂ with | cons hs _ => exact ⟨_, _, hs⟩

/-- The ordinary entry prefix has at least two earlier non-successor departures. -/
def TwoLimitDepartures (x r : ℚ) (j : ℕ) : Prop :=
  ∃ i₁ i₂ F₁ r₁ F₂ r₂, i₁ < i₂ ∧ i₂ < j ∧ Chain x r i₁ F₁ r₁ ∧ Chain x r i₂ F₂ r₂ ∧
    ¬ IsSucc F₁ ∧ ¬ IsSucc F₂

/-- For bases strictly below `3/2`, two limit departures before entry imply UPPER.
The comparison is made at the second limit, which may precede entry. -/
theorem upper_lt_three_halves {x r a b Y t : ℚ} {n j : ℕ} (hS : High x n r a b)
    (hIH : IH (uOf x n r)) (hx : x < 3 / 2) (hentry : EntryPrefix b x r j Y t)
    (htwo : TwoLimitDepartures x r j) : hmax b ≤ hmax r := by
  classical
  obtain ⟨i₁, i₂, F₁, r₁, F₂, r₂, hi₁₂, hi₂, hc₁, hc₂, hn₁, hn₂⟩ := htwo
  have hex : ∃ i, ∃ G s, Chain x r i G s ∧ ¬ IsSucc G := ⟨i₁, F₁, r₁, hc₁, hn₁⟩
  let i := Nat.find hex
  obtain ⟨F, s, hc, hns⟩ := Nat.find_spec hex
  change Chain x r i F s at hc
  have hii : i < i₂ := (Nat.find_min' hex ⟨F₁, r₁, hc₁, hn₁⟩).trans_lt hi₁₂
  have hxrun := hc.succ_run hS.hx (fun k G q hk hh => by
    by_contra hn
    have := Nat.find_min' hex (m := k) ⟨G, q, hh, hn⟩
    omega)
  obtain ⟨hF, hle, -⟩ := chain_frames hc hS.hx
  obtain ⟨G, q, hs⟩ := chain_next hc₂ hc hii
  have hF0 := (hs.2.1.1.nonneg).trans_lt (step_between hF hs).2
  rcases LimFacts.limits_below_thirteen_eighths.mp ⟨hF, hF0, hns, by linarith⟩ with ⟨m, rfl⟩ | ⟨m, he⟩
  swap
  · rw [he, LimFacts.X] at hle
    have hp := p_le (i := 3) (j := m + 3) (by omega)
    change p (m + 3) ≤ p 3 at hp
    change 13 / 8 - p (m + 3) ≤ x at hle
    rw [show p 3 = 1 / 8 by norm_num [p]] at hp
    linarith
  cases m with
  | zero =>
    obtain ⟨P, w, h₁, h₂⟩ := chain_split (i := i) (j := i₂ - i) (by
      simpa only [Nat.add_sub_of_le hii.le] using hc₂)
    obtain ⟨rfl, rfl⟩ := chain_agree hc h₁
    have ⟨hF₂, _, hlt⟩ := chain_frames h₂ hF
    have hlt := hlt (by omega)
    norm_num [LimFacts.Y] at hlt
    obtain ⟨J, z, hs₂⟩ := chain_next hentry.chain hc₂ hi₂
    have hF₂0 := hs₂.2.1.1.nonneg.trans_lt (step_between hF₂ hs₂).2
    linarith [R2.limit_ge_one hF₂ hF₂0 hn₂]
  | succ m =>
    obtain ⟨v, hr⟩ := previousY_step hs
    obtain ⟨w, hrun, hrun_shift, -⟩ := run_prefix (LimFacts.Y_facts m).1 v (hr ▸ step_window hs)
    rw [← hr] at hrun hrun_shift
    have hfirst := hc.snoc hs
    have hanchor := chain_join hfirst hrun
    have hdepth : i + 1 + v ≤ i₂ := by
      by_contra! hbad
      obtain ⟨P, z, h₁, h₂⟩ := chain_split (i := i + 1) (j := i₂ - (i + 1)) (by
        simpa only [Nat.add_sub_of_le (show i + 1 ≤ i₂ by omega)] using hc₂)
      obtain ⟨rfl, rfl⟩ := chain_agree hfirst h₁
      exact hn₂ (run_before (LimFacts.Y_facts m).1 (hr ▸ h₂) (by omega))
    have htop := entry_top hentry hanchor (by omega)
    obtain ⟨A, hA⟩ := UpperWire.chain_CS hc hS.hx
    obtain ⟨B, hB, hBpos, -⟩ := step_shift hs hF
    have hshift := shift_comp (shift_comp hA hB) hrun_shift
    exact (Nat.le_add_right _ _).trans (upper_at_previousY hS hIH hxrun hanchor (by omega)
      (by have := hBpos hns; omega) hshift htop)

private theorem step_deficit_le {F r G s : ℚ} (hF : IsFusible F) (hs : Step F r G s) :
    G + 1 - s ≤ F + 1 - r := by
  obtain ⟨hw, hb, i, hi, rfl⟩ := hs
  obtain ⟨_, htop, _, _⟩ := cell_setup hF hw hb
  obtain ⟨_, hcell, hdef, _, _⟩ := descent_value hi
  have hg := gapOf_pos G
  have ha := mul_le_mul_of_nonneg_right hcell hg.le
  unfold Edef cellRest at hdef
  unfold cellRest at ha
  rw [div_mul_cancel₀ _ hg.ne'] at ha
  have he := congrArg (fun v : ℚ => v * gapOf G) hdef
  rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hg.ne', div_mul_cancel₀ _ hg.ne'] at he
  linarith

private theorem chain_deficit_le {F r G s : ℚ} {j : ℕ} (hc : Chain F r j G s) (hF : IsFusible F) :
    G + 1 - s ≤ F + 1 - r := by
  induction hc with
  | nil => exact le_rfl
  | cons hs _ ih => exact (ih hs.2.1.1).trans (step_deficit_le hF hs)

private theorem family_run {P T x : ℚ} {V : ℕ → ℚ} (hP : IsFusible P) (hP0 : 0 < P) (hns : ¬ IsSucc P)
    (hx : IsFusible x) (hxlo : P ≤ x) (hxhi : x < T) (hT : P + 4 * gapOf P = T)
    (hV : ∀ i, T - 4 * gapOf P / 2 ^ i = V i) : ∃ i v, x = sj (V i) v := by
  obtain ⟨i, v, hxv, _⟩ := chain_mem hP hP0 hns hx hxlo (hT.symm ▸ hxhi)
  obtain ⟨_, _, _, hh⟩ := chain_pts hP hP0 hns i
  rw [hT, hV] at hxv hh
  refine ⟨i, v, ?_⟩
  rw [sj_eq, ← two_gapOf, gap_pow i hh, hxv]; ring

private theorem Y_zero : LimFacts.Y 0 = 1 := by norm_num [LimFacts.Y]
private theorem Y_one : LimFacts.Y 1 = 5 / 4 := by norm_num [LimFacts.Y]
private theorem X_zero : LimFacts.X 0 = 3 / 2 := by norm_num [LimFacts.X]

private theorem Y_run {x : ℚ} (hx : IsFusible x) (hlo : 1 ≤ x) (hhi : x < 3 / 2) :
    ∃ i v, x = sj (LimFacts.Y i) v := by
  refine family_run R2.one_fus R2.one_lim.1 R2.one_lim.2 hx hlo hhi (by norm_num [R2.gapOf_one]) ?_
  intro i; unfold LimFacts.Y; rw [R2.gapOf_one, pow_succ]; ring

private theorem descendY {i l : ℕ} {r : ℚ} (hw : InW (LimFacts.Y (i + l)) r) :
    ∃ j A t, l ≤ j ∧ l ≤ A ∧ Chain (LimFacts.Y (i + l)) r j (LimFacts.Y i) t ∧
      CountShift (LimFacts.Y (i + l)) r (LimFacts.Y i) t j A ∧ InW (LimFacts.Y i) t := by
  induction l generalizing r with
  | zero => simp only [Nat.add_zero] at hw ⊢; exact ⟨0, 0, r, le_rfl, le_rfl, .nil _ _, by intro q; simp, hw⟩
  | succ l ih =>
    let m := i + l
    change InW (LimFacts.Y (m + 1)) r at hw
    have hf := LimFacts.Y_facts (m + 1)
    obtain ⟨G, s, hs⟩ := step_exists hf.1 hf.2.1 hw
    obtain ⟨B, hB, hBpos, -⟩ := step_shift hs hf.1
    have hBpos := hBpos hf.2.2.1
    obtain ⟨v, hr⟩ := previousY_step hs
    obtain ⟨u, hc, hc', hu⟩ := run_prefix (LimFacts.Y_facts m).1 v (hr ▸ step_window hs)
    rw [← hr] at hc hc'
    obtain ⟨j, A, t, hj, hA, ht, ht', hwt⟩ := ih hu
    have he := chain_join (Chain.cons hs hc) ht
    have e := shift_comp (shift_comp hB hc') ht'
    refine ⟨v + 1 + j, B + A, t, by omega, by omega, he, ?_, hwt⟩
    change CountShift (LimFacts.Y (m + 1)) r (LimFacts.Y i) t (v + 1 + j) (B + A)
    simpa [Nat.add_comm] using e

/-- From `3/2` with absolute deficit at most `2^-k`, the chain visits every
`Y i` with `i+1 ≤ k`, deleting at least `k+1-i` head bits. -/
theorem descend_from_three_halves {r : ℚ} {k : ℕ} (hk : 2 ≤ k) (hw : InW (3 / 2) r)
    (hd : 3 / 2 + 1 - r ≤ p k) (i : ℕ) (hi : i + 1 ≤ k) :
    ∃ j A t, k - i ≤ j ∧ k + 1 - i ≤ A ∧ Chain (3 / 2) r j (LimFacts.Y i) t ∧
      CountShift (3 / 2) r (LimFacts.Y i) t j A ∧ InW (LimFacts.Y i) t := by
  obtain ⟨hF, hF0, _, _⟩ := LimFacts.X_facts 0
  rw [X_zero] at hF hF0
  obtain ⟨G, s, hs⟩ := step_exists hF hF0 hw
  have hG := hs.2.1.1
  have hlo : LimFacts.Y (k - 1) ≤ G := hs.2.1.2.2 _ (LimFacts.Y_facts _).1 (by
    unfold LimFacts.Y; change 3 / 2 - p (k - 1 + 1) ≤ r - 1
    rw [show k - 1 + 1 = k by omega]; linarith)
  have h1 : 1 ≤ G := by
    have hh := p_le (i := 1) (j := k - 1 + 1) (by omega)
    change (3 : ℚ) / 2 - p (k - 1 + 1) ≤ G at hlo
    rw [show p 1 = 1 / 2 by norm_num [p]] at hh
    linarith
  obtain ⟨l, v, hlv⟩ := Y_run hG h1 (step_between hF hs).2
  have hz := run_formula (LimFacts.Y_facts l).1 v
  rw [← hlv, Y_lower] at hz
  have hkl : k - 1 ≤ l := by
    by_contra! h
    have hp := p_le (i := l + 1 + 1) (j := k - 1 + 1) (by omega)
    change (3 : ℚ) / 2 - p (k - 1 + 1) ≤ G at hlo
    change G + 2 * gapOf G = 3 / 2 - p (l + 1 + 1) at hz
    linarith [gapOf_pos G]
  obtain ⟨N, hN, hcnt⟩ := UpperWire.step_cnt hs hF
  have hg : gapOf G = p (l + 3 + v) := by
    rw [hlv, gapOf_eq, (sj_fus (LimFacts.Y_facts l).1 v).2, (LimFacts.Y_facts l).2.2.2]
    rw [show 2 + l + v + 1 = l + 3 + v by omega]
  have hNe : N = 2 ^ (v + 1) + 1 := by
    have he := p_grid (i := l + 2) (k := l + 3 + v) (by omega)
    rw [show l + 3 + v - (l + 2) = v + 1 by omega, ← hg] at he
    have hf : G + 2 * gapOf G = 3 / 2 - p (l + 2) := by exact hz
    have hh : (N : ℚ) * gapOf G = ((2 : ℚ) ^ (v + 1) + 1) * gapOf G := by nlinarith
    have := mul_right_cancel₀ (gapOf_pos G).ne' hh
    exact_mod_cast this
  have hwN : pc N = 2 := by simpa [hNe, pc_one] using pc_append 1 (v + 1) (by omega)
  have he : CountShift (3 / 2) r G s 1 2 := by
    intro q; rw [hcnt, hwN]; norm_num
  obtain ⟨u, hc, hc', hu⟩ := run_prefix (LimFacts.Y_facts l).1 v (hlv ▸ step_window hs)
  rw [← hlv] at hc hc'
  obtain ⟨m, hm⟩ : ∃ m : ℕ, l = i + m := ⟨l - i, by omega⟩
  rw [hm] at hc hc' hu
  obtain ⟨j, A, t, hj, hA, hchain, hshift, ht⟩ := descendY hu
  refine ⟨v + 1 + j, 2 + A, t, by omega, by omega, chain_join (.cons hs hc) hchain, ?_, ht⟩
  simpa [Nat.add_comm] using shift_comp (shift_comp he hc') hshift

private theorem isDy_deficit {F r : ℚ} (hF : IsFusible F) (hr : IsFusible r)
    (h0 : 0 < F + 1 - r) (h1 : F + 1 - r ≤ 1) : IsDy (F + 1 - r) := by
  let m := max (hmax F) (hmax r)
  obtain ⟨A, hA⟩ := (fusH_hmax hF).dyadic m (le_max_left _ _)
  obtain ⟨B, hB⟩ := (fusH_hmax hr).dyadic m (le_max_right _ _)
  refine isDy_of_int h0 h1 m (A + 2 ^ m - B) ?_
  rw [hA, hB]; push_cast; field_simp

private theorem append_grid (M : ℕ) {i k : ℕ} (h : i < k) : ∃ N : ℕ,
    (N : ℚ) / 2 ^ k = (M : ℚ) / 2 ^ i + p k ∧ pc N = pc M + 1 := by
  refine ⟨2 ^ (k - i) * M + 1, ?_, pc_append _ _ (by omega)⟩
  rw [div_eq_mul_one_div _ (2 ^ k), div_eq_mul_one_div _ (2 ^ i)]
  change ((2 ^ (k - i) * M + 1 : ℕ) : ℚ) * p k = (M : ℚ) * p i + p k
  push_cast
  linear_combination (M : ℚ) * p_grid h.le

private theorem extend_grid (M : ℕ) {i k : ℕ} (h : i ≤ k) : ∃ N : ℕ,
    (N : ℚ) / 2 ^ k = (M : ℚ) / 2 ^ i ∧ pc N = pc M := by
  refine ⟨2 ^ (k - i) * M, ?_, pc_pow_mul _ _⟩
  rw [div_eq_mul_one_div _ (2 ^ k), div_eq_mul_one_div _ (2 ^ i)]
  change ((2 ^ (k - i) * M : ℕ) : ℚ) * p k = (M : ℚ) * p i
  push_cast
  linear_combination (M : ℚ) * p_grid h

private theorem upper_weight {x r a b F t : ℚ} {n j A M l : ℕ}
    (hS : High x n r a b) (hIH : IH (uOf x n r)) (hc : Chain x r j F t)
    (hns : ¬ IsSucc F) (hb : b < F + 1) (hj : 1 ≤ j) (hA : CountShift x r F t j A)
    (he : (F + 1 - b) + (2 - a) = (M : ℚ) / 2 ^ (hmax x + n) + (x + 1 - r))
    (hC : p l ≤ 2 - a) (hw : l + 2 ≤ pc M + A) : hmax b ≤ hmax r := by
  obtain ⟨L, N, hN, hCL, hweight⟩ := weightE hS.ha (by linarith [p_pos l])
  rw [hCL] at he hC
  have htop := top_pos_le hN hC
  have h := upper_of_reflection hS hIH hc hns hb hj hA he (by omega)
  omega

/-- UPPER on the successor run of `3/2`, for every first entry after two limit departures. -/
theorem upper_run_three_halves {x r a b Y t : ℚ} {n j v : ℕ} (hS : High x n r a b)
    (hIH : IH (uOf x n r)) (hx : x = sj (3 / 2) v) (hentry : EntryPrefix b x r j Y t)
    (htwo : TwoLimitDepartures x r j) : hmax b ≤ hmax r := by
  let e := gapOf x
  let k := hmax x + n
  let d := x + 1 - r
  have hn := hS.hn
  obtain ⟨hw, hru, hd, hdk⟩ := high_data hS
  obtain ⟨hF, _, hns, hh⟩ := LimFacts.X_facts 0
  rw [X_zero] at hF hns hh
  have hxh : hmax x = 4 + v := by rw [hx, (sj_fus hF v).2, hh]
  have hk : k = 4 + v + n := by dsimp [k]; rw [hxh]
  have he : 2 * e = p (4 + v) := by rw [show e = gapOf x from rfl, two_gapOf, hxh]
  have he' : e = p (5 + v) := by unfold e; rw [gapOf_eq, hxh, show 4 + v + 1 = 5 + v by omega]
  have h32 : e ≤ 1 / 32 := by
    rw [he', ← show p 5 = 1 / 32 by norm_num [p]]; exact p_le (by omega)
  have hH : p k ≤ e := H_le_gap x hn
  have hs : a + b = 33 / 8 - 2 * e - p k - d := by
    have h := run_formula hF v
    rw [← hx] at h
    have h' : (3 : ℚ) / 2 + 2 * gapOf (3 / 2) = 25 / 16 := by norm_num [gapOf, hh]
    rw [h'] at h
    have hsum := hS.hsum
    change a + b = x + 2 * e - p k + r at hsum
    dsimp only [d]; change x + 2 * e = 25 / 16 at h
    linarith
  have hb2 : 2 ≤ b := by linarith [hS.hab]
  have hpk := p_pos k
  have he0 := gapOf_pos x
  obtain ⟨u, hprefix, hprefix', hu⟩ := run_prefix hF v (hx ▸ hw)
  rw [← hx] at hprefix hprefix'
  obtain ⟨i₁, i₂, F₁, r₁, F₂, r₂, hi₁₂, hi₂, hc₁, _, hn₁, _⟩ := htwo
  have hv : v ≤ i₁ := by
    by_contra! h
    exact hn₁ (run_before hF (hx ▸ hc₁) h)
  have hbtop : b < 5 / 2 := by
    by_cases hz : v = 0
    · have h : x = 3 / 2 := by rw [hx, hz, sj_zero]
      linarith [hS.hbw, hS.hrhi]
    · have := entry_top hentry hprefix (by omega)
      linarith
  have hdu : 3 / 2 + 1 - u ≤ d := chain_deficit_le hprefix hS.hx
  have anchor (i : ℕ) (hi : i + 1 ≤ k) : ∃ J A q,
      1 ≤ J ∧ k + 1 - i ≤ A ∧ Chain x r J (LimFacts.Y i) q ∧ CountShift x r (LimFacts.Y i) q J A := by
    obtain ⟨l, A, q, hl, hA, hc, hcnt, -⟩ := descend_from_three_halves (by omega) hu (hdu.trans hdk) i hi
    exact ⟨v + l, A, q, by omega, hA, chain_join hprefix hc, by simpa using shift_comp hprefix' hcnt⟩
  rcases le_or_gt (5 / 2 - p k) b with hlarge | hlarge
  · have hv0 : 1 ≤ v := by
      by_contra! h
      have h0 : v = 0 := by omega
      have hxx : x = 3 / 2 := by rw [hx, h0, sj_zero]
      have hb := hS.hbw
      change b ≤ r - p k at hb
      linarith [hS.hrhi]
    obtain ⟨P, hP, hpP⟩ := append_grid 3 (i := 3) (k := 4 + v) (by omega)
    obtain ⟨M, hM, hpM⟩ := append_grid P (i := 4 + v) (k := k) (by omega)
    have hw3 : pc 3 = 2 := by decide
    have hsum : (3 / 2 + 1 - b) + (2 - a) = (M : ℚ) / 2 ^ (hmax x + n) + (x + 1 - r) := by
      change (3 / 2 + 1 - b) + (2 - a) = (M : ℚ) / 2 ^ k + d
      rw [hM, hP, ← he, show ((3 : ℕ) : ℚ) / 2 ^ (3 : ℕ) = 3 / 8 by norm_num]; linarith
    exact upper_weight hS hIH hprefix hns (by linarith) hv0 hprefix' hsum (l := 2)
      (by norm_num [p]; linarith) (by omega)
  rcases le_or_gt (9 / 4) b with hmid | hmid
  · obtain ⟨J, A, q, hJ, hA, hchain, hcnt⟩ := anchor (k - 1) (by omega)
    obtain ⟨P, hP, hpP⟩ := append_grid 3 (i := 3) (k := 4 + v) (by omega)
    obtain ⟨M, hM, hpM⟩ := extend_grid P (i := 4 + v) (k := k) (by omega)
    have hY : LimFacts.Y (k - 1) = 3 / 2 - p k := by
      unfold LimFacts.Y; rw [show k - 1 + 1 = k by omega]
    have hw3 : pc 3 = 2 := by decide
    have hsum : (LimFacts.Y (k - 1) + 1 - b) + (2 - a) = (M : ℚ) / 2 ^ k + d := by
      rw [hY, hM, hP, ← he, show ((3 : ℕ) : ℚ) / 2 ^ (3 : ℕ) = 3 / 8 by norm_num]; linarith
    exact upper_weight hS hIH hchain (LimFacts.Y_facts _).2.2.1 (by rw [hY]; linarith) hJ hcnt hsum (l := 3)
      (by norm_num [p]; linarith) (by omega)
  rcases le_or_gt (17 / 8) b with hsmall | hsmall
  · obtain ⟨J, A, q, hJ, hA, hchain, hcnt⟩ := anchor 1 (by omega)
    obtain ⟨P, hP, hpP⟩ := append_grid 1 (i := 3) (k := 4 + v) (by omega)
    obtain ⟨M, hM, hpM⟩ := append_grid P (i := 4 + v) (k := k) (by omega)
    have hsum : (LimFacts.Y 1 + 1 - b) + (2 - a) = (M : ℚ) / 2 ^ k + d := by
      rw [Y_one, hM, hP, ← he, show ((1 : ℕ) : ℚ) / 2 ^ (3 : ℕ) = 1 / 8 by norm_num]; linarith
    have heH : p (k - 1) ≤ 2 * e := by rw [he]; exact p_le (by omega)
    exact upper_weight hS hIH hchain (LimFacts.Y_facts 1).2.2.1 (by rw [Y_one]; linarith) hJ
      hcnt hsum (l := k - 1) (by linarith) (by rw [pc_one] at hpP; omega)
  · obtain ⟨J, A, q, hJ, hA, hchain, hcnt⟩ := anchor 0 (by omega)
    rw [Y_zero] at hchain hcnt
    have hdD : IsDy d := isDy_deficit hS.hx hS.hr hd (by linarith)
    have hb' := b_bound_98 hIH hS.ha hS.hb (high_b_lt_u hS) hS.hab hb2 hsmall
      (s := 5 + v) (k := k) (by omega) (by omega) hd hdk hdD (by
        rw [show (2 : ℚ) / 2 ^ (5 + v) = 2 * p (5 + v) by dsimp [p]; ring, ← he']; exact hs)
    change (hmax b : ℤ) ≤ gv d + lv d (k + 3) + k + 2 at hb'
    have hr' := height_at_one hchain hIH hS.hx hS.hr hw hru hcnt hdD
    have hm := lv_mono hdD (i := k + 3) (j := J + A + 1) (by omega) (by omega)
    change (hmax r : ℤ) = 1 + lv d (J + A + 1) + gv d + A at hr'
    omega

private theorem Xgap (i : ℕ) : gapOf (LimFacts.X i) = p (i + 5) := by
  rw [gapOf_eq, (LimFacts.X_facts i).2.2.2, show 4 + i + 1 = i + 5 by omega]

private theorem X_run {x : ℚ} (hx : IsFusible x) (hlo : 3 / 2 ≤ x) (hhi : x < 13 / 8) :
    ∃ i v, x = sj (LimFacts.X i) v := by
  obtain ⟨hF, h0, hn, _⟩ := LimFacts.X_facts 0
  have hg := Xgap 0
  rw [X_zero] at hF h0 hn hg
  refine family_run hF h0 hn hx hlo hhi (by rw [hg]; norm_num [p]) ?_
  intro i; unfold LimFacts.X; rw [hg, pow_add]; norm_num [p]; ring

private theorem run_ge (F : ℚ) (v : ℕ) : F ≤ sj F v := (UpperWire.sj_bounds (R := F) v).1

/-- UPPER below `25/16`, with every interval index and every first entry after two limit departures. -/
theorem upper_lt_twentyfive_sixteenths {x r a b Y t : ℚ} {n j : ℕ} (hS : High x n r a b)
    (hIH : IH (uOf x n r)) (hx : x < 25 / 16) (hentry : EntryPrefix b x r j Y t)
    (htwo : TwoLimitDepartures x r j) : hmax b ≤ hmax r := by
  rcases lt_or_ge x (3 / 2) with hlo | hlo
  · exact upper_lt_three_halves hS hIH hlo hentry htwo
  obtain ⟨i, v, hr⟩ := X_run hS.hx hlo (by linarith)
  have hle := run_ge (LimFacts.X i) v
  rw [← hr] at hle
  have hi : i = 0 := by
    by_contra! h
    have hp := p_le (i := 4) (j := i + 3) (by omega)
    rw [show p 4 = 1 / 16 by norm_num [p]] at hp
    change (13 : ℚ) / 8 - p (i + 3) ≤ x at hle
    linarith
  rw [hi, X_zero] at hr
  exact upper_run_three_halves hS hIH hr hentry htwo

private theorem X_lower (i : ℕ) : LimFacts.X i + 2 * gapOf (LimFacts.X i) = LimFacts.X (i + 1) := by
  rw [Xgap, LimFacts.X, LimFacts.X]
  change (13 : ℚ) / 8 - p (i + 3) + 2 * p (i + 5) = 13 / 8 - p (i + 1 + 3)
  rw [show i + 1 + 3 = i + 4 by omega, ← p_step (i + 4), p_step (i + 3)]; ring

private theorem previousX_step {i : ℕ} {r G s : ℚ} (hs : Step (LimFacts.X (i + 1)) r G s)
    (hd : LimFacts.X (i + 1) + 1 - r ≤ p (i + 6)) : ∃ v : ℕ, 2 ≤ v ∧ G = sj (LimFacts.X i) v := by
  have hi := (LimFacts.X_facts i).1
  have hg := Xgap i
  have h₂ : sj (LimFacts.X i) 2 = LimFacts.X (i + 1) - p (i + 6) := by
    have h := run_formula hi 2
    rw [X_lower] at h
    have e := gap_pow (y := LimFacts.X i) (z := sj (LimFacts.X i) 2) 2 (sj_fus hi 2).2
    rw [hg] at e
    have ep := p_step (i + 5)
    rw [e] at h
    norm_num only [pow_two, Nat.reduceMul] at h
    linarith
  have hle := hs.2.1.2.2 _ (sj_fus hi 2).1 (by linarith)
  have hh := (step_between (LimFacts.X_facts (i + 1)).1 hs).2
  obtain ⟨v, he⟩ := run_mem_sj hi hs.2.1.1 ((run_ge _ 2).trans hle) (by rwa [X_lower])
  refine ⟨v, ?_, he⟩
  by_contra! hv
  have he₂ := sj_succ hi 1
  rw [he] at hle
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl
  · rw [sj_zero] at hle
    have he₁ := sj_succ hi 0
    rw [sj_zero] at he₁
    linarith [gapOf_pos (LimFacts.X i), gapOf_pos (sj (LimFacts.X i) 1)]
  · linarith [gapOf_pos (sj (LimFacts.X i) 1)]

private theorem descendX {i l : ℕ} {r : ℚ} (hw : InW (LimFacts.X (i + l)) r)
    (hd : LimFacts.X (i + l) + 1 - r ≤ p (i + l + 5)) :
    ∃ j A t, 3 * l ≤ j ∧ l ≤ A ∧ Chain (LimFacts.X (i + l)) r j (LimFacts.X i) t ∧
      CountShift (LimFacts.X (i + l)) r (LimFacts.X i) t j A ∧ InW (LimFacts.X i) t := by
  induction l generalizing r with
  | zero => simp only [Nat.add_zero] at hw ⊢; exact ⟨0, 0, r, by omega, le_rfl, .nil _ _, by intro q; simp, hw⟩
  | succ l ih =>
    let m := i + l
    change InW (LimFacts.X (m + 1)) r at hw
    change LimFacts.X (m + 1) + 1 - r ≤ p (m + 1 + 5) at hd
    rw [show m + 1 + 5 = m + 6 by omega] at hd
    have hf := LimFacts.X_facts (m + 1)
    obtain ⟨G, s, hs⟩ := step_exists hf.1 hf.2.1 hw
    obtain ⟨B, hB, hBpos, -⟩ := step_shift hs hf.1
    have hBpos := hBpos hf.2.2.1
    obtain ⟨v, hv, hr⟩ := previousX_step hs hd
    obtain ⟨u, hc, hc', hu⟩ := run_prefix (LimFacts.X_facts m).1 v (hr ▸ step_window hs)
    rw [← hr] at hc hc'
    have hx := Chain.cons hs hc
    obtain ⟨j, A, t, hj, hA, ht, ht', hwt⟩ := ih hu ((chain_deficit_le hx hf.1).trans (hd.trans (p_le (by dsimp [m]; omega))))
    have he := chain_join hx ht
    have e := shift_comp (shift_comp hB hc') ht'
    refine ⟨v + 1 + j, B + A, t, by omega, by omega, he, ?_, hwt⟩
    change CountShift (LimFacts.X (m + 1)) r (LimFacts.X i) t (v + 1 + j) (B + A)
    simpa [Nat.add_comm] using e

private theorem band_setup {x : ℚ} {i v : ℕ} (hx : x = sj (LimFacts.X i) v) :
    hmax x = 4 + i + v ∧ 2 * gapOf x = p (4 + i + v) ∧ x + 2 * gapOf x = 13 / 8 - p (i + 4) := by
  have h := (sj_fus (LimFacts.X_facts i).1 v).2
  rw [← hx, (LimFacts.X_facts i).2.2.2] at h
  refine ⟨h, by rw [two_gapOf, h], ?_⟩
  have he := run_formula (LimFacts.X_facts i).1 v
  rw [← hx, X_lower, LimFacts.X, show i + 1 + 3 = i + 4 by omega] at he
  exact he

private theorem band_sum {x r a b : ℚ} {n i v : ℕ} (hS : High x n r a b)
    (hx : x = sj (LimFacts.X i) v) :
    a + b = 2 + (9 / 4 - p (i + 3)) - (2 * gapOf x + p (hmax x + n) + (x + 1 - r)) := by
  have ⟨_, _, hz⟩ := band_setup hx
  have he := hS.hsum
  change a + b = x + 2 * gapOf x - p (hmax x + n) + r at he
  linarith [p_step (i + 3)]

private theorem band_to_three_halves {x r : ℚ} {i v k : ℕ} (hx : x = sj (LimFacts.X i) v)
    (hw : InW x r) (hk : i + 5 ≤ k) (hd : x + 1 - r ≤ p k) :
    ∃ j A s, 3 * i ≤ j ∧ i ≤ A ∧ Chain x r j (3 / 2) s ∧ CountShift x r (3 / 2) s j A ∧ InW (3 / 2) s := by
  have hF := (LimFacts.X_facts i).1
  obtain ⟨t, hc, hc', ht⟩ := run_prefix hF v (hx ▸ hw)
  rw [← hx] at hc hc'
  have hxF : IsFusible x := hx ▸ (sj_fus hF v).1
  have ht' := (chain_deficit_le hc hxF).trans (hd.trans (p_le hk))
  have h₁ : InW (LimFacts.X (0 + i)) t := by simpa using ht
  have h₂ : LimFacts.X (0 + i) + 1 - t ≤ p (0 + i + 5) := by simpa using ht'
  obtain ⟨j, A, s, hj, hA, hJ, hJ', hW⟩ := descendX h₁ h₂
  simp only [Nat.zero_add, X_zero] at hJ hJ' hW
  exact ⟨v + j, A, s, by omega, by omega, chain_join hc hJ, by simpa using shift_comp hc' hJ', hW⟩

private theorem secondX_anchor {x r b Y t : ℚ} {j i v k : ℕ} (hx : x = sj (LimFacts.X (i + 1)) v)
    (hw : InW x r) (hk : i + 6 ≤ k) (hd : x + 1 - r ≤ p k)
    (hentry : EntryPrefix b x r j Y t) (htwo : TwoLimitDepartures x r j) :
    ∃ J A q, 1 ≤ J ∧ b < LimFacts.X i + 1 ∧ Chain x r J (LimFacts.X i) q ∧ CountShift x r (LimFacts.X i) q J A := by
  have hf := LimFacts.X_facts (i + 1)
  obtain ⟨s, hc, hc', hs⟩ := run_prefix hf.1 v (hx ▸ hw)
  rw [← hx] at hc hc'
  have hxF : IsFusible x := hx ▸ (sj_fus hf.1 v).1
  obtain ⟨G, w, hstep⟩ := step_exists hf.1 hf.2.1 hs
  obtain ⟨l, -, hr⟩ := previousX_step hstep ((chain_deficit_le hc hxF).trans (hd.trans (p_le hk)))
  obtain ⟨q, hrun, hrun', -⟩ := run_prefix (LimFacts.X_facts i).1 l (hr ▸ step_window hstep)
  rw [← hr] at hrun hrun'
  have hfirst := hc.snoc hstep
  have hanchor := chain_join hfirst hrun
  obtain ⟨j₁, j₂, F₁, r₁, F₂, r₂, hj₁₂, hj₂, hc₁, hc₂, hn₁, hn₂⟩ := htwo
  have hj₁ : v ≤ j₁ := by
    by_contra! h
    exact hn₁ (run_before hf.1 (hx ▸ hc₁) h)
  have hJ : v + 1 + l ≤ j₂ := by
    by_contra! h
    obtain ⟨P, z, h₁, h₂⟩ := chain_split (i := v + 1) (j := j₂ - (v + 1)) (by
      simpa only [Nat.add_sub_of_le (show v + 1 ≤ j₂ by omega)] using hc₂)
    obtain ⟨rfl, rfl⟩ := chain_agree hfirst h₁
    exact hn₂ (run_before (LimFacts.X_facts i).1 (hr ▸ h₂) (by omega))
  obtain ⟨A, hshift, -, -⟩ := step_shift hstep hf.1
  exact ⟨v + 1 + l, A, q, by omega, entry_top hentry hanchor (by omega), hanchor,
    by simpa using shift_comp (shift_comp hc' hshift) hrun'⟩

/-- Large upper part in the `X` band: the three reflection rows. -/
theorem upper_X_large {x r a b Y t : ℚ} {n j i v : ℕ} (hS : High x n r a b)
    (hIH : IH (uOf x n r)) (hi : 1 ≤ i) (hx : x = sj (LimFacts.X i) v)
    (hentry : EntryPrefix b x r j Y t) (htwo : TwoLimitDepartures x r j)
    (hbT : 9 / 4 - p (i + 3) ≤ b) : hmax b ≤ hmax r := by
  let k := hmax x + n
  let d := x + 1 - r
  let e := gapOf x
  let f := 4 + i + v
  have hn := hS.hn
  have ⟨hh, he, _⟩ := band_setup hx
  have hk : k = f + n := by dsimp [k, f]; omega
  change 2 * e = p f at he
  obtain ⟨hw, _, hd, hdk⟩ := high_data hS
  change 0 < d at hd
  change d ≤ p k at hdk
  have hH : p k ≤ e := H_le_gap x hn
  have he0 : 0 < e := gapOf_pos x
  have hs := band_sum hS hx
  change a + b = 2 + (9 / 4 - p (i + 3)) - (2 * e + p k + d) at hs
  obtain ⟨J, A, q, hJ, hA, hc, hshift, hW⟩ := band_to_three_halves hx hw (k := k) (by dsimp [f] at hk; omega) hdk
  have hlower (m : ℕ) (hm : m + 1 ≤ k) : ∃ L B s,
      1 ≤ L ∧ A + (k + 1 - m) ≤ B ∧ Chain x r L (LimFacts.Y m) s ∧ CountShift x r (LimFacts.Y m) s L B := by
    have hdef := (chain_deficit_le hc hS.hx).trans hdk
    obtain ⟨L, B, s, hL, hB, hc', hh', -⟩ := descend_from_three_halves (by dsimp [f] at hk; omega) hW hdef m hm
    exact ⟨J + L, A + B, s, by omega, by omega, chain_join hc hc', shift_comp hshift hh'⟩
  rcases le_or_gt (5 / 2 - p k) b with hb1 | hb1
  · obtain ⟨z, rfl⟩ : ∃ z : ℕ, i = z + 1 := ⟨i - 1, by omega⟩
    obtain ⟨L, B, s, hL, hb, hc', hh'⟩ := secondX_anchor hx hw (k := k) (by dsimp [f] at hk; omega) hdk hentry htwo
    let R := 2 ^ (z + 2 : ℕ) + (2 ^ (z + 1 : ℕ) - 1)
    have hR : (R : ℚ) / 2 ^ (z + 4) = 3 / 8 - p (z + 4) := by
      dsimp [R, p]; push_cast [Nat.one_le_two_pow]
      rw [show z + 4 = z + 1 + 3 by omega, show z + 2 = z + 1 + 1 by omega, pow_add, pow_add]
      norm_num; field_simp; ring
    have hpcR : pc R = z + 2 := by
      dsimp [R]
      have hlt : 2 ^ (z + 1) - 1 < (2 : ℕ) ^ (z + 2) :=
        lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega))
      have h := pc_split (z + 2) 1 (2 ^ (z + 1) - 1) hlt
      rw [mul_one, pc_one, pc_pow_sub_one] at h
      omega
    obtain ⟨P, hP, hpP⟩ := append_grid R (i := z + 4) (k := f) (by dsimp [f]; omega)
    obtain ⟨M, hM, hpM⟩ := append_grid P (i := f) (k := k) (by omega)
    have hY : LimFacts.X z = 13 / 8 - p (z + 3) := rfl
    have hsum : (LimFacts.X z + 1 - b) + (2 - a) = (M : ℚ) / 2 ^ k + d := by
      rw [hM, hP, hR, hY, ← he]
      have ep := p_step (z + 3)
      rw [show z + 1 + 3 = z + 4 by omega] at hs
      linarith
    exact upper_weight hS hIH hc' (LimFacts.X_facts z).2.2.1 hb hL hh' hsum (l := 2)
      (by rw [show p 2 = 1 / 4 by norm_num [p]]; linarith [p_pos (z + 1 + 3)]) (by omega)
  rcases le_or_gt (9 / 4) b with hb2 | hb2
  · obtain ⟨L, B, s, hL, hB, hc', hh'⟩ := hlower (k - 1) (by dsimp [f] at hk; omega)
    obtain ⟨R, hR, hpR⟩ := append_grid 1 (i := 2) (k := i + 3) (by omega)
    obtain ⟨P, hP, hpP⟩ := append_grid R (i := i + 3) (k := f) (by dsimp [f]; omega)
    obtain ⟨M, hM, hpM⟩ := extend_grid P (i := f) (k := k) (by omega)
    have hY : LimFacts.Y (k - 1) = 3 / 2 - p k := by unfold LimFacts.Y; rw [show k - 1 + 1 = k by omega]
    have hsum : (LimFacts.Y (k - 1) + 1 - b) + (2 - a) = (M : ℚ) / 2 ^ k + d := by
      rw [hM, hP, hR, hY, ← he, show ((1 : ℕ) : ℚ) / 2 ^ (2 : ℕ) = 1 / 4 by norm_num]; linarith
    exact upper_weight hS hIH hc' (LimFacts.Y_facts _).2.2.1 (by rw [hY]; linarith) hL hh' hsum (l := i + 3)
      (by linarith) (by rw [pc_one] at hpR; omega)
  · obtain ⟨L, B, s, hL, hB, hc', hh'⟩ := hlower 1 (by dsimp [f] at hk; omega)
    obtain ⟨P, hP, hpP⟩ := append_grid 1 (i := i + 3) (k := f) (by dsimp [f]; omega)
    obtain ⟨M, hM, hpM⟩ := append_grid P (i := f) (k := k) (by omega)
    have hsum : (LimFacts.Y 1 + 1 - b) + (2 - a) = (M : ℚ) / 2 ^ k + d := by
      rw [hM, hP, Y_one, ← he, show ((1 : ℕ) : ℚ) / 2 ^ (i + 3) = p (i + 3) by rfl]; linarith
    have heH : p (k - 1) ≤ 2 * e := by rw [he]; exact p_le (by omega)
    exact upper_weight hS hIH hc' (LimFacts.Y_facts 1).2.2.1 (by rw [Y_one]; linarith) hL hh' hsum (l := k - 1)
      (by linarith) (by rw [pc_one] at hpP; omega)

private theorem closed_run_step {u q : ℚ} {m : ℕ} (hIH : IH u) (hq : IsFusible q) (hqu : q < u)
    (hw : MonP.InWc (sj 1 (m + 1)) q) : ∃ t s,
    IsFusible t ∧ t < u ∧ MonP.InWc (sj 1 m) t ∧ hmax q = hmax t + 1 ∧
    p (s + 1) < sj 1 (m + 1) + 1 - q ∧ sj 1 (m + 1) + 1 - q ≤ p s ∧
    sj 1 m + 1 - t = 2 * (sj 1 (m + 1) + 1 - q - p (s + 1)) := by
  let G := sj 1 m
  let F := sj 1 (m + 1)
  have hG := (sj_fus R2.one_fus m).1
  have he : F = G + gapOf G := sj_succ R2.one_fus m
  have hg := SE1.gap_half (hmax_succ hG)
  change gapOf (G + gapOf G) = gapOf G / 2 at hg
  have hg' : gapOf G = 2 * gapOf F := by rw [he, hg]; ring
  have hb := MonP.base_of_succ hG he hg' hw
  obtain ⟨s, hs⟩ := cell_iv hb
  obtain ⟨ht, hh⟩ := cell_exact hIH hq hqu hs
  obtain ⟨hlo, hhi, hc, hwt, hlt⟩ := descent_value hs
  have hp (a : ℕ) : gapOf G * p a = p (hmax G + 1 + a) := by
    unfold gapOf; dsimp [p]; rw [pow_add (2 : ℚ) (hmax G + 1) a]; field_simp
  have hrest : cellRest G q * gapOf G = F + 1 - q := by
    unfold cellRest; rw [he, div_mul_cancel₀ _ (gapOf_pos G).ne']
  have hl := mul_lt_mul_of_pos_right hlo (gapOf_pos G)
  have hu := mul_le_mul_of_nonneg_right hhi (gapOf_pos G).le
  change p (s + 1) * gapOf G < cellRest G q * gapOf G at hl
  change cellRest G q * gapOf G ≤ p s * gapOf G at hu
  rw [mul_comm (p (s + 1)), hp, hrest, ← Nat.add_assoc] at hl
  rw [mul_comm (p s), hp, hrest] at hu
  refine ⟨_, hmax G + 1 + s, ht, hlt.trans hqu, MonP.InW.wc hwt, hh, hl, hu, ?_⟩
  have h := congrArg (fun a : ℚ => a * gapOf G) hc
  unfold Edef at h
  rw [div_mul_cancel₀ _ (gapOf_pos G).ne', sub_mul, mul_assoc, hrest] at h
  change G + 1 - _ = 2 * (F + 1 - q) - p s * gapOf G at h
  rw [mul_comm (p s), hp, p_step (hmax G + 1 + s)] at h
  linarith

/-- A residual after deleting exactly `m` leading nonterminating bits, with a
terminating prefix of weight at most `m` and a weight bound for the original word. -/
private def Residual (B V : ℚ) (m : ℕ) : Prop :=
  IsDy B ∧ IsDy V ∧ (∀ i, cnt V i = cnt B i - m) ∧
    (∃ N L : ℕ, B = V + (N : ℚ) / 2 ^ L ∧ pc N ≤ m) ∧
    (∃ N L : ℕ, B = (N : ℚ) / 2 ^ L ∧ (pc N : ℤ) ≤ l1v V + 2)

private theorem lower_residual {a : ℚ} (ha : IsFusible a) (ha0 : 0 < a) (ha2 : a < 2) :
    Residual (2 - a) (2 - a) 0 := by
  have h := isDy_two_sub ha ha0 ha2
  obtain ⟨L, N, hN, hr, hp⟩ := weightE ha ha2
  have hl := ell_le_l1v (K := L) hN
  rw [← hr] at hl
  exact ⟨h, h, by intro i; simp, ⟨0, 0, by norm_num, pc_zero.le⟩, ⟨N, L, hr, by omega⟩⟩

private theorem upper_run_residual {u q : ℚ} (hIH : IH u) (hq : IsFusible q) (hqu : q < u)
    (m : ℕ) (hw : MonP.InWc (sj 1 m) q) : ∃ V, Residual (sj 1 m + 1 - q) V m ∧
      (hmax q : ℤ) = 1 + l1v V + gv (sj 1 m + 1 - q) := by
  induction m generalizing q with
  | zero =>
    rw [sj_zero] at hw ⊢
    have hq0 : 0 < q := by have h := hw.1; rw [R2.gapOf_one] at h; linarith
    have hq2 : q < 2 := by linarith [hw.2]
    norm_num
    refine ⟨2 - q, lower_residual hq hq0 hq2, ?_⟩
    linarith [lemmaH_digits hq hq0 hq2]
  | succ m ih =>
    let F := sj 1 (m + 1)
    let G := sj 1 m
    let B := F + 1 - q
    obtain ⟨t, s, ht, htu, hwt, hh, hlo, hhi, hB⟩ := closed_run_step hIH hq hqu hw
    let D := G + 1 - t
    change p (s + 1) < B at hlo
    change B ≤ p s at hhi
    change D = 2 * (B - p (s + 1)) at hB
    obtain ⟨V, hR, hht⟩ := ih ht htu hwt
    change Residual D V m at hR
    change (hmax t : ℤ) = 1 + l1v V + gv D at hht
    obtain ⟨hd, hv, hcnt, ⟨N, L, hp, hpc⟩, W, K, hW, hpcW⟩ := hR
    have hVD : IsDy (V / 2) := by
      obtain ⟨K, N, hN, he⟩ := hv
      exact ⟨K + 1, N, hN, by rw [he, pow_succ]; ring⟩
    have hBD : IsDy B := isDy_deficit (sj_fus R2.one_fus _).1 hq (by linarith [p_pos (s + 1)])
      (hhi.trans (by have h := p_le (i := 0) (j := s) (by omega); simpa [p] using h))
    have hcount : ∀ i : ℤ, cnt (D / 2) i = cnt B i - 1 := by
      intro i
      have hc := cnt_strip hlo hhi i
      rw [show D / 2 = B - p (s + 1) by rw [hB]; ring]
      exact hc
    have hDg : gv D = gv B := by
      have hcs : CountShift F q G t 1 0 := by
        intro i
        have h := cnt_two_mul (D / 2) (-i + 1)
        rw [show 2 * (D / 2) = D by ring, show -(-i + 1 - 1) = i by ring,
          show -(-i + 1) = i - 1 by ring, hcount] at h
        simpa using h
      have h := (shift_digits hcs hBD hd).2
      change gv D = gv B + ((0 : ℕ) : ℤ) at h
      simpa using h
    have hVcnt (X : ℚ) (i : ℤ) : cnt (X / 2) i = cnt X (i + 1) := by
      have h := cnt_two_mul (X / 2) (-i)
      rw [show 2 * (X / 2) = X by ring, neg_neg, show -(-i - 1) = i + 1 by ring] at h
      exact h.symm
    have hl₁ := l1v_two_mul hVD.pos
    rw [show 2 * (V / 2) = V by ring] at hl₁
    obtain ⟨NN, LL, hP, hpcP⟩ := dy_add N (L + 1) 1 (s + 1)
    obtain ⟨WW, KK, he, hpe⟩ := dy_add W (K + 1) 1 (s + 1)
    refine ⟨V / 2, ⟨hBD, hVD, ?_, ⟨NN, LL, ?_, by rw [pc_one] at hpcP; omega⟩,
      ⟨WW, KK, ?_, by rw [pc_one] at hpe; omega⟩⟩, ?_⟩
    · intro i; change cnt (V / 2) i = cnt B i - (m + 1)
      rw [hVcnt, hcnt, ← hVcnt D i, hcount]; omega
    · change B = V / 2 + (NN : ℚ) / 2 ^ LL
      rw [← hP, pow_succ, ← div_div]
      push_cast
      linear_combination -hB / 2 + hp / 2
    · change B = (WW : ℚ) / 2 ^ KK
      rw [← he, pow_succ, ← div_div]
      push_cast
      linear_combination -hB / 2 + hW / 2
    · change (hmax q : ℤ) = 1 + l1v (V / 2) + gv B
      omega

private theorem reflect_count {B d : ℚ} {k M N L : ℕ} (hB : 0 < B) (hd : 0 < d) (hdk : d ≤ p k)
    (he : B + (N : ℚ) / 2 ^ L = (M : ℚ) / 2 ^ k + d) {q : ℤ} (hq : 1 ≤ cnt d q) :
    pc M + cnt d q ≤ cnt B q + pc N := by
  have h := cnt_add_dyadic B hB N L q
  rwa [he, (cnt_prefix M hd hdk hq).2] at h

private theorem reflect_tail {B d : ℚ} {k M N L : ℕ} (hB : IsDy B) (hd : IsDy d) (hdk : d ≤ p k)
    (he : B + (N : ℚ) / 2 ^ L = (M : ℚ) / 2 ^ k + d) : gv B ≤ gv d + pc N - pc M := by
  obtain ⟨i, hi⟩ := gv_eventually hB
  obtain ⟨j, hj⟩ := gv_eventually hd
  let q := max (max i j) (gv d + 1)
  have hi' := hi q (by dsimp [q]; omega)
  have hj' := hj q (by dsimp [q]; omega)
  have hq : gv d + 1 ≤ q := le_max_right _ _
  have h := reflect_count hB.pos hd.pos hdk he (q := -q) (by omega)
  omega

private theorem small_residual_bound {B C V W d : ℚ} {k M i mb ma : ℕ} {u : ℤ}
    (hB : Residual B V mb) (hC : Residual C W ma) (hd : IsDy d) (hdk : d ≤ p k)
    (hi : 1 ≤ i) (hm : mb ≤ i + 1) (ha : ma ≤ 1) (hp : 2 ≤ pc M)
    (he : B + C = (M : ℚ) / 2 ^ k + d) (hu : u = 1 + l1v V + gv B) :
    let L := (lv d (i + 1) + 1).toNat
    u ≤ 1 + lv d (L + i + 2) + gv d + L := by
  let L := (lv d (i + 1) + 1).toNat
  change u ≤ 1 + lv d (L + i + 2) + gv d + L
  obtain ⟨hBD, hVD, hbc, ⟨bn, bl, hbpre, hbw⟩, N, K, hBre, hBW⟩ := hB
  obtain ⟨hCD, hWD, hac, ⟨an, al, hapre, haw⟩, P, S, hCre, hCW⟩ := hC
  have hL : (L : ℤ) = lv d (i + 1) + 1 := by
    have hd1 : d ≤ 1 := hdk.trans (by have h := p_le (i := 0) (j := k) (by omega); simpa [p] using h)
    have h1 : 1 ≤ l1v d := by
      by_contra! h
      have h' := (LLe_one_iff hd.pos 0).mpr (by omega)
      have h'' := (one_le_cnt_iff hd.pos 0).mp h'
      norm_num at h''; linarith
    have h' := lv_mono hd (i := 1) (j := i + 1) le_rfl (by omega)
    rw [lv_one hd] at h'
    exact Int.toNat_of_nonneg (by omega)
  have hmin : l1v W ≤ L ∨ l1v V ≤ L := by
    by_contra! h
    let q := -(lv d (i + 1))
    have ht := (lv_spec hd (i := i + 1) (by omega) _).mpr le_rfl
    change i + 1 ≤ cnt d q at ht
    have h₁ := le_of_l1v hVD.pos (q := (L : ℤ)) (by omega)
    have h₂ := le_of_l1v hWD.pos (q := (L : ℤ)) (by omega)
    have e : (2 : ℚ) ^ (-(L : ℤ)) = 2 ^ q / 2 := by
      rw [hL, show -(lv d (i + 1) + 1) = q - 1 by dsimp [q]; ring, zpow_sub₀ (by norm_num), zpow_one]
    rw [e] at h₁ h₂
    have hvw : 0 < V + W := add_pos hVD.pos hWD.pos
    have hzero := cnt_small hvw (show V + W ≤ 2 ^ q by linarith)
    have hA := cnt_add_dyadic (V + W) hvw bn bl q
    have hB' := cnt_add_dyadic (V + W + (bn : ℚ) / 2 ^ bl) (by positivity) an al q
    have same : V + W + (bn : ℚ) / 2 ^ bl + (an : ℚ) / 2 ^ al = B + C := by rw [hbpre, hapre]; ring
    rw [same, he, (cnt_prefix M hd.pos hdk (i := q) (by omega)).2] at hB'
    omega
  let n := L + i + 2
  change u ≤ 1 + lv d n + gv d + L
  have hn : n = L + i + 2 := rfl
  have ht := (lv_spec hd (i := n) (by omega) _).mpr le_rfl
  change n ≤ cnt d (-lv d n) at ht
  have ht' : 1 ≤ cnt d (-lv d n) := by omega
  have heB : B + (P : ℚ) / 2 ^ S = (M : ℚ) / 2 ^ k + d := by rwa [← hCre]
  have heC : C + (N : ℚ) / 2 ^ K = (M : ℚ) / 2 ^ k + d := by rw [← hBre, add_comm]; exact he
  have hgc := reflect_tail hBD hd hdk heB
  rcases hmin with hα | hβ
  · have hc := reflect_count hBD.pos hd.pos hdk heB ht'
    have hβ : l1v V ≤ lv d n := (LLe_one_iff hVD.pos _).mp (by
      unfold LLe; rw [hbc]; omega)
    omega
  · have hc := reflect_count hCD.pos hd.pos hdk heC ht'
    have hα : l1v W ≤ lv d n := (LLe_one_iff hWD.pos _).mp (by
      unfold LLe; rw [hac]; omega)
    omega

private theorem band_r_bound {x r a b : ℚ} {n i v : ℕ} (hS : High x n r a b)
    (hIH : IH (uOf x n r)) (hi : 1 ≤ i) (hx : x = sj (LimFacts.X i) v) :
    let d := x + 1 - r
    let L := (lv d (i + 1) + 1).toNat
    1 + lv d (L + i + 2) + gv d + L ≤ (hmax r : ℤ) := by
  let d := x + 1 - r
  let k := hmax x + n
  let L := (lv d (i + 1) + 1).toNat
  change 1 + lv d (L + i + 2) + gv d + L ≤ (hmax r : ℤ)
  obtain ⟨hw, hru, hd, hdk⟩ := high_data hS
  change 0 < d at hd
  change d ≤ p k at hdk
  have hdk1 : p k ≤ 1 := by have h := p_le (i := 0) (j := k) (by omega); simpa [p] using h
  have hdD := isDy_deficit hS.hx hS.hr hd (hdk.trans hdk1)
  have ⟨hh, _, _⟩ := band_setup hx
  have hk : i + 5 ≤ k := by have := hS.hn; dsimp [k]; omega
  obtain ⟨J, A, q, hJ, hA, hc, hcnt, hW⟩ := band_to_three_halves hx hw hk hdk
  obtain ⟨hF, hq, _, _, _⟩ := hc.exact hIH hS.hx hS.hr hw hru
  have hqk := (chain_deficit_le hc hS.hx).trans hdk
  let R := (3 : ℚ) / 2 + 1 - q
  have hR : IsDy R := isDy_deficit hF hq (by linarith [hW.2]) (hqk.trans hdk1)
  have hl := (shift_digits hcnt hdD hR).1 1 le_rfl
  rw [lv_one hR] at hl
  change l1v R = lv d (J + A + 1) - J at hl
  let m := max k ((l1v R - 1).toNat)
  have hm : 2 ≤ m := le_trans (by omega : 2 ≤ k) (le_max_left _ _)
  have hRm : R ≤ p m := by
    rcases le_or_gt (l1v R - 1).toNat k with h₁ | h₁
    · change R ≤ p (max k _)
      rw [max_eq_left h₁]; exact hqk
    · have h : l1v R - 1 = (m : ℤ) := by dsimp [m]; rw [max_eq_right h₁.le]; omega
      have h' := le_of_l1v hR.pos (q := (m : ℤ)) (by omega)
      rw [zpow_neg, zpow_natCast] at h'
      simpa [p] using h'
  obtain ⟨j, B, t, hj, hB, hc', hcnt', _⟩ := descend_from_three_halves hm hW hRm 0 (by omega)
  rw [Y_zero] at hc' hcnt'
  have hh := height_at_one (chain_join hc hc') hIH hS.hx hS.hr hw hru (shift_comp hcnt hcnt') hdD
  change (hmax r : ℤ) = 1 + lv d (J + j + (A + B) + 1) + gv d + (A + B : ℕ) at hh
  have hm' : lv d (J + A + 1) - J - 1 ≤ (m : ℤ) := by dsimp [m]; omega
  have hl' := lv_add hdD (i := i + 1) (by omega) (J + A - i)
  rw [show i + 1 + (J + A - i) = J + A + 1 by omega] at hl'
  change lv d (i + 1) + ((J + A - i : ℕ) : ℤ) ≤ lv d (J + A + 1) at hl'
  have hpay : L + i - 1 ≤ A + B := by
    dsimp [L]; omega
  have hmidx : L + i + 2 ≤ J + j + (A + B) + 1 := by omega
  have hv := lv_mono hdD (i := L + i + 2) (by omega) hmidx
  change lv d (L + i + 2) ≤ lv d (J + j + (A + B) + 1) at hv
  omega

private theorem one_top (m : ℕ) : sj 1 m + 1 = 9 / 4 - p (m + 2) := by
  rw [sj_eq, R2.hmax_one_eq, show m + 2 = 2 + m by omega]
  dsimp [p]; rw [pow_add]; norm_num; ring

private theorem one_block {q : ℚ} {m : ℕ} (hlo : sj 1 m + 1 ≤ q) (hhi : q < sj 1 (m + 1) + 1) :
    MonP.InWc (sj 1 (m + 1)) q := by
  have hG := (sj_fus R2.one_fus m).1
  have he := sj_succ R2.one_fus m
  have hg := SE1.gap_half (hmax_succ hG)
  change gapOf (sj 1 m + gapOf (sj 1 m)) = gapOf (sj 1 m) / 2 at hg
  exact ⟨by rw [he, hg]; linarith, hhi⟩

private theorem select_block {q : ℚ} {I : ℕ} (hlo : 2 ≤ q) (hhi : q < sj 1 I + 1) :
    ∃ m, 1 ≤ m ∧ m ≤ I ∧ MonP.InWc (sj 1 m) q := by
  classical
  have hex : ∃ m, q < sj 1 m + 1 := ⟨I, hhi⟩
  let m := Nat.find hex
  have hm := Nat.find_spec hex
  change q < sj 1 m + 1 at hm
  have hmi : m ≤ I := Nat.find_min' hex hhi
  have h0 : m ≠ 0 := by
    intro h
    rw [h, sj_zero] at hm
    linarith
  obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨m, by omega, hmi, ?_⟩
  have hq : sj 1 v + 1 ≤ q := le_of_not_gt (Nat.find_min hex (show v < m by omega))
  rw [hv] at hm ⊢
  exact one_block hq hm

private theorem small_band_partners {x r a b : ℚ} {n i v : ℕ} (hS : High x n r a b)
    (hIH : IH (uOf x n r)) (hi : 1 ≤ i) (hx : x = sj (LimFacts.X i) v) (hb : b < 9 / 4 - p (i + 3)) :
    let k := hmax x + n
    let d := x + 1 - r
    ∃ B C V W M ma mb, Residual B V mb ∧ Residual C W ma ∧ mb ≤ i + 1 ∧ ma ≤ 1 ∧ 2 ≤ pc M ∧
      B + C = (M : ℚ) / 2 ^ k + d ∧ (hmax b : ℤ) = 1 + l1v V + gv B := by
  let k := hmax x + n
  let d := x + 1 - r
  let f := 4 + i + v
  let e := gapOf x
  let T := (9 : ℚ) / 4 - p (i + 3)
  obtain ⟨hh, he, _⟩ := band_setup hx
  change 2 * e = p f at he
  have hn := hS.hn
  have hk : k = f + n := by dsimp [k, f]; omega
  obtain ⟨_, _, hd, hdk⟩ := high_data hS
  change 0 < d at hd
  change d ≤ p k at hdk
  change b < T at hb
  have hH : p k ≤ e := H_le_gap x hn
  have he0 : 0 < e := gapOf_pos x
  have hs := band_sum hS hx
  change a + b = 2 + T - (2 * e + p k + d) at hs
  have hD : 2 * e + p k + d ≤ p (i + 3) := by
    have hp := p_le (i := i + 3) (j := f - 1) (by dsimp [f]; omega)
    have h := p_step (f - 1)
    rw [show f - 1 + 1 = f by dsimp [f]; omega, ← he] at h
    linarith
  have hp16 : p (i + 3) ≤ 1 / 16 := by
    rw [← show p 4 = 1 / 16 by norm_num [p]]; exact p_le (by omega)
  have h2 : 2 ≤ b := by dsimp [T] at hs; linarith [hS.hab]
  have ha0 : 0 < a := by
    have h := hS.hza
    rw [(band_setup hx).2.2] at h
    linarith [p_le (i := i + 3) (j := i + 4) (by omega)]
  have hT : sj 1 (i + 1) + 1 = T := by rw [one_top]
  have hbu := high_b_lt_u hS
  rcases lt_or_ge a 2 with ha | ha
  · have hlo : sj 1 i + 1 ≤ b := by
      rw [one_top]
      have ep := p_step (i + 2)
      dsimp [T] at hs
      linarith
    obtain ⟨V, hV, hBV⟩ := upper_run_residual hIH hS.hb hbu (i + 1) (one_block hlo (hT.symm ▸ hb))
    obtain ⟨M, hM, hpc⟩ := append_grid 1 (i := f) (k := k) (by omega)
    have hpre : (M : ℚ) / 2 ^ k = 2 * e + p k := by
      rw [hM, show ((1 : ℕ) : ℚ) / 2 ^ f = p f by rfl, ← he]
    refine ⟨sj 1 (i + 1) + 1 - b, 2 - a, V, 2 - a, M, 0, i + 1,
      hV, lower_residual hS.ha ha0 ha, le_rfl, by omega, by rw [hpc, pc_one], ?_, hBV⟩
    rw [hT, hpre]; linarith
  · have ha' : a < 17 / 8 := by
      have hh := p_pos (i + 3)
      dsimp [T] at hs
      linarith [hS.hab, p_pos k]
    have haW : MonP.InWc (sj 1 1) a := one_block (by rw [sj_zero]; linarith)
      (by rw [one_top]; norm_num [p]; exact ha')
    obtain ⟨m, hm, hmi, hbW⟩ := select_block h2 (hT.symm ▸ hb)
    obtain ⟨W, hW, _⟩ := upper_run_residual hIH hS.ha (hS.hab.trans_lt hbu) 1 haW
    obtain ⟨V, hV, hhV⟩ := upper_run_residual hIH hS.hb hbu m hbW
    let R := 2 ^ i - 2 ^ (i + 3 - (m + 2)) + 1
    have hpow : (2 : ℕ) ^ (i + 3 - (m + 2)) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    have hR : (R : ℚ) / 2 ^ (i + 3) = 1 / 8 - p (m + 2) + p (i + 3) := by
      have h₁ := p_grid (i := 3) (k := i + 3) (by omega)
      have h₂ := p_grid (i := m + 2) (k := i + 3) (by omega)
      rw [show i + 3 - 3 = i by omega, show p 3 = 1 / 8 by norm_num [p]] at h₁
      rw [div_eq_mul_one_div]
      change (R : ℚ) * p (i + 3) = _
      change (((2 ^ i - 2 ^ (i + 3 - (m + 2)) + 1 : ℕ) : ℚ)) * p (i + 3) = _
      rw [Nat.cast_add, Nat.cast_sub hpow, Nat.cast_one, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      linear_combination h₁ - h₂
    obtain ⟨P, hP, hpP⟩ := append_grid R (i := i + 3) (k := f) (by dsimp [f]; omega)
    obtain ⟨M, hM, hpM⟩ := append_grid P (i := f) (k := k) (by omega)
    refine ⟨sj 1 m + 1 - b, sj 1 1 + 1 - a, V, W, M, 1, m, hV, hW, hmi, le_rfl,
      by omega, ?_, hhV⟩
    rw [one_top, one_top, hM, hP, hR, ← he]
    have hh : p (1 + 2) = 1 / 8 := by norm_num [p]
    rw [hh]
    dsimp [T] at hs
    linarith

/-- UPPER throughout `25/16 ≤ x < 13/8`, after at least two limit departures. -/
theorem upper_twentyfive_sixteenths_to_thirteen_eighths {x r a b Y t : ℚ} {n j : ℕ}
    (hS : High x n r a b) (hIH : IH (uOf x n r)) (hxlo : 25 / 16 ≤ x) (hxhi : x < 13 / 8)
    (hentry : EntryPrefix b x r j Y t) (htwo : TwoLimitDepartures x r j) : hmax b ≤ hmax r := by
  obtain ⟨i, v, hx⟩ := X_run hS.hx (by linarith) hxhi
  have hi : 1 ≤ i := by
    by_contra! h
    have hz : i = 0 := by omega
    have ⟨_, _, h'⟩ := band_setup hx
    rw [hz] at h'
    norm_num [p] at h'
    linarith [gapOf_pos x]
  rcases le_or_gt (9 / 4 - p (i + 3)) b with hb | hb
  · exact upper_X_large hS hIH hi hx hentry htwo hb
  · obtain ⟨B, C, V, W, M, ma, mb, hB, hC, hmb, hma, hM, he, hh⟩ := small_band_partners hS hIH hi hx hb
    obtain ⟨_, _, hd, hdk⟩ := high_data hS
    have hdD := isDy_deficit hS.hx hS.hr hd (hdk.trans (by
      have h := p_le (i := 0) (j := hmax x + n) (by omega); simpa [p] using h))
    exact_mod_cast (small_residual_bound hB hC hdD hdk hi hmb hma hM he hh).trans (band_r_bound hS hIH hi hx)

/-- The two multiple-limit rows below the cutoff, in the canonical entry vocabulary. -/
theorem upper_two_limits {x r a b F t : ℚ} {n j : ℕ} (hS : High x n r a b)
    (hIH : IH (uOf x n r)) (hx : x < 13 / 8) (hentry : EntryPrefix b x r j F t)
    (htwo : TwoLimitDepartures x r j) : hmax b ≤ hmax r := by
  rcases lt_or_ge x (25 / 16) with h | h
  · exact upper_lt_twentyfive_sixteenths hS hIH h hentry htwo
  · exact upper_twentyfive_sixteenths_to_thirteen_eighths hS hIH h hx hentry htwo

private theorem wire_low : UpperWire.UpperMulti 0 (25 / 16) := by
  intro x r a b F t G₁ s₁ G₂ s₂ n j i₁ i₂ hS hIH _ hx he _ hlt hj hc₁ hn₁ hc₂ hn₂
  exact upper_lt_twentyfive_sixteenths hS hIH hx he ⟨i₁, i₂, G₁, s₁, G₂, s₂, hlt, hj, hc₁, hc₂, hn₁, hn₂⟩

private theorem wire_band : UpperWire.UpperMulti (25 / 16) (13 / 8) := by
  intro x r a b F t G₁ s₁ G₂ s₂ n j i₁ i₂ hS hIH hlo hx he _ hlt hj hc₁ hn₁ hc₂ hn₂
  exact upper_twentyfive_sixteenths_to_thirteen_eighths hS hIH hlo hx he
    ⟨i₁, i₂, G₁, s₁, G₂, s₂, hlt, hj, hc₁, hc₂, hn₁, hn₂⟩

/-- The last hypothesis of the cutoff assembly. -/
theorem highUpper21 : Assembly21.HighUpper21 := UpperWire.highUpper21 wire_low wire_band

/-- Conjecture 7.1 below `21/8`, with no remaining upper-bound hypothesis. -/
theorem conj_below_21_8 {x y q : ℚ} {n : ℕ} (hiv : InIv x y q n) (hq : IsFusible q) (hlt : q < 21 / 8) :
    IsFusible (partner x y q n) ∧ hmax q = hmax (partner x y q n) + 1 :=
  Assembly21.conj_below_21_8 highUpper21 hiv hq hlt

end FusibleNumber.UpperBands
