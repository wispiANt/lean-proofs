module
public import OneSixteenth.TrigGap.CheckLines1
public import OneSixteenth.TrigGap.CheckLines2
public import OneSixteenth.TrigGap.CheckLines3
public import OneSixteenth.TrigGap.CheckLines4
public import OneSixteenth.TrigGap.CheckLines5
public import OneSixteenth.TrigGap.CheckLines6
public import OneSixteenth.TrigGap.CheckRows
public import OneSixteenth.TrigGap.CheckCases1
public import OneSixteenth.TrigGap.CheckCases2
public import OneSixteenth.TrigGap.CheckCases3
public import OneSixteenth.TrigGap.CheckCases4
public import OneSixteenth.TrigGap.CheckCases5
public import OneSixteenth.TrigGap.CheckCases6
public import OneSixteenth.TrigGap.CheckCases7
public import OneSixteenth.TrigGap.CheckCases8

@[expose] public section


/-! `sign_off2`: the sign bound `12·exc 3 b ≤ 1.4774` under the hypotheses of `sign_off`, with
`19/100` in place of `16/100` off any four coordinates and the cut `∃ j, 3/4 ≤ b j`. -/
namespace FangHuang
open Finset Real
namespace TG

theorem lines3_all (k : ℕ) (h1 : 1 ≤ k) (h6 : k ≤ 6) (j : ℕ) (hj : j < NCH k) :
    linesOK k (bandLines (LN3c k j)) = true := by
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  · change j < 3 at hj
    interval_cases j
    exacts [lines3_1_0, lines3_1_1, lines3_1_2]
  · change j < 8 at hj
    interval_cases j
    exacts [lines3_2_0, lines3_2_1, lines3_2_2, lines3_2_3, lines3_2_4, lines3_2_5, lines3_2_6, lines3_2_7]
  · change j < 5 at hj
    interval_cases j
    exacts [lines3_3_0, lines3_3_1, lines3_3_2, lines3_3_3, lines3_3_4]
  · change j < 5 at hj
    interval_cases j
    exacts [lines3_4_0, lines3_4_1, lines3_4_2, lines3_4_3, lines3_4_4]
  · change j < 5 at hj
    interval_cases j
    exacts [lines3_5_0, lines3_5_1, lines3_5_2, lines3_5_3, lines3_5_4]
  · change j < 10 at hj
    interval_cases j
    exacts [lines3_6_0, lines3_6_1, lines3_6_2, lines3_6_3, lines3_6_4, lines3_6_5, lines3_6_6, lines3_6_7, lines3_6_8, lines3_6_9]

theorem cases_all (c0 : ℕ) (h : c0 < 16) : casesAt c0 = true := by
  interval_cases c0
  exacts [casesAt_0, casesAt_1, casesAt_2, casesAt_3, casesAt_4, casesAt_5, casesAt_6, casesAt_7, casesAt_8, casesAt_9, casesAt_10, casesAt_11, casesAt_12, casesAt_13, casesAt_14, casesAt_15]

theorem LN3_line (k : ℕ) (h1 : 1 ≤ k) (h6 : k ≤ 6) (d : ℤ × ℤ × ℤ × ℤ) (hd : d ∈ LN3 k) :
    Line k 768 1152 d.1 d.2.2.2 ∧ Line k 1152 1480 d.2.1 d.2.2.2 ∧ Line k 1480 1548 d.2.2.1 d.2.2.2 := by
  unfold LN3 at hd
  obtain ⟨j, hj, hd⟩ := List.mem_flatMap.mp hd
  have hc := lines3_all k h1 h6 j (List.mem_range.mp hj)
  have m (x : LineD) (hx : x ∈ bandLines (LN3c k j)) (hm : x.2.1 ≤ 1548) (h01 : x.1 < x.2.1) :=
    lines_spec k h1 h6 _ hc x hx hm h01
  have mem (x : LineD) (hx : x ∈ [(768, 1152, d.1, d.2.2.2), (1152, 1480, d.2.1, d.2.2.2), (1480, 1548, d.2.2.1, d.2.2.2)]) :
      x ∈ bandLines (LN3c k j) := List.mem_flatMap.mpr ⟨d, hd, hx⟩
  exact ⟨m (768, 1152, d.1, d.2.2.2) (mem _ (by simp)) (by norm_num) (by norm_num),
    m (1152, 1480, d.2.1, d.2.2.2) (mem _ (by simp)) (by norm_num) (by norm_num),
    m (1480, 1548, d.2.2.1, d.2.2.2) (mem _ (by simp)) (by norm_num) (by norm_num)⟩

theorem segs_find3 (c0 c1 c2 : ℕ) (mid sg : Bool) (hi : ℕ) (u : ℝ) (hu : u ≤ (hi:ℝ)/10000) :
    ∀ (l : List (ℕ × ℕ)) (u0 i : ℕ), (u0:ℝ)/10000 ≤ u → segsOK3 c0 c1 c2 mid sg hi u0 i l = true →
      ∃ (a b : ℕ) (r : RowD), r ∈ ROWS2 ∧ (a:ℝ)/10000 ≤ u ∧ u ≤ (b:ℝ)/10000 ∧ segOK3 c0 c1 c2 mid sg a b r = true := by
  intro l
  induction l with
  | nil =>
    intro u0 i h0 h
    rw [segsOK3] at h
    cases e : ROWS2[i]? with
    | none => rw [e] at h; simp at h
    | some r => rw [e] at h; exact ⟨u0, hi, r, List.mem_of_getElem? e, h0, hu, h⟩
  | cons d l ih =>
    intro u0 i h0 h
    obtain ⟨u1, j⟩ := d
    rw [segsOK3, Bool.and_eq_true] at h
    rcases le_total u ((u1:ℝ)/10000) with h1 | h1
    · cases e : ROWS2[i]? with
      | none => rw [e] at h; simp at h
      | some r => rw [e] at h; exact ⟨u0, u1, r, List.mem_of_getElem? e, h0, h1, h.1⟩
    · exact ih u1 j h1 h.2

variable {n : ℕ}

theorem seg_bound3 (c0 c1 c2 : ℕ) (mid sg : Bool) (u0 u1 : ℕ) (r : RowD) (hr : r ∈ ROWS2) (h : segOK3 c0 c1 c2 mid sg u0 u1 r = true)
    (b : Fin n → ℝ) (h0 : ∀ i, 0 ≤ b i) (h1 : ∀ i, b i ≤ 1548/1536) (hs : ∑ i, b i ^ 2 = 4)
    (B : Finset (Fin n)) (hB : B = univ.filter fun i => 1/2 < b i) (hq : B.card = c0 + c1 + c2)
    (hc0 : (B.filter fun i => b i < 3/4).card = c0)
    (hc1 : ((B.filter fun i => ¬ b i < 3/4).filter fun i => b i < 1480/1536).card = c1)
    (hc2 : ((B.filter fun i => ¬ b i < 3/4).filter fun i => ¬ b i < 1480/1536).card = c2)
    (hu0 : (u0:ℝ)/10000 ≤ ∑ i ∈ univ \ B, b i ^ 2) (hu1 : ∑ i ∈ univ \ B, b i ^ 2 ≤ (u1:ℝ)/10000)
    (hm : mid = false → ∀ i ∈ univ \ B, b i ≤ 3/8)
    (hsg : if sg then 0 ≤ ∏ i, cos ((if mid then 4 else 2 : ℕ) * π * b i / 3)
      else ∏ i, cos ((if mid then 4 else 2 : ℕ) * π * b i / 3) ≤ 0) : 12 * exc 3 b ≤ 14774/10000 := by
  classical
  have hrow := exc_le_row r (List.all_eq_true.mp rows_ok2 r hr) b hs
  have big (i : Fin n) (hi : i ∈ B) : 1/2 < b i := by rw [hB, mem_filter] at hi; exact hi.2
  have small (i : Fin n) (hi : i ∈ univ \ B) : b i ≤ 1/2 := by
    rw [mem_sdiff, hB, mem_filter] at hi
    by_contra hc
    exact hi.2 ⟨mem_univ _, not_le.mp hc⟩
  have hV : ∑ i ∈ B, b i ^ 2 = 4 - ∑ i ∈ univ \ B, b i ^ 2 := by
    rw [← hs, ← sum_sdiff (subset_univ B)]; ring
  have G (i : Fin n) : ∃ g ∈ GRP, i ∈ univ \ B → (g.1:ℝ)/1536 ≤ b i ∧ b i ≤ (g.2.1:ℝ)/1536 ∧ (b i ≤ 3/8 → g.2.1 ≤ 576) := by
    by_cases hi : i ∈ univ \ B
    · obtain ⟨g, hg, h⟩ := exists_group (b i) (h0 i) (small i hi)
      exact ⟨g, hg, fun _ => h⟩
    · obtain ⟨g, hg, -⟩ := exists_group 0 le_rfl (by norm_num)
      exact ⟨g, hg, fun h => absurd h hi⟩
  choose g hgm hg using G
  let P (k : ℕ) : ℝ := ∏ i, cos (k * π * b i / 3)
  let A (k : ℕ) : ℝ := exp (-((getE3 c0 c1 c2 u0 u1 k : ℝ)/10^9)) * ∏ i ∈ univ \ B, exp (-((six (g i).2.2 k * b i ^ 2)/10^9))
  have hPA (k : ℕ) (h1' : 1 ≤ k) (h6 : k ≤ 6) : |P k| ≤ A k := by
    simp only [P, A]
    rw [abs_prod, ← prod_sdiff (subset_univ B), mul_comm]
    refine mul_le_mul ?_ ?_ (prod_nonneg fun _ _ => abs_nonneg _) (exp_pos _).le
    · have := bigE3_spec B b k c0 c1 c2 u0 u1 _ hc0 hc1 hc2 hV (by linarith) (by linarith) (fun i hi => ⟨(big i hi).le, h1 i⟩) (LN3 k)
        (LN3_line k h1' h6)
      have e : ((getE3 c0 c1 c2 u0 u1 k : ℕ):ℝ) = (bigE3 c0 c1 c2 u0 u1 (LN3 k) : ℝ) := by
        unfold getE3; exact_mod_cast Int.toNat_of_nonneg (bigE3_nonneg c0 c1 c2 u0 u1 (LN3 k))
      rw [e]; exact this
    · refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => ?_
      have := GL_line k h1' h6 (g i) (hgm i) (b i) (hg i hi).1 (hg i hi).2.1
      simpa using this
  have s3 : if decide ((c0 + c1 + c2) % 2 = 0) then 0 ≤ P 3 else P 3 ≤ 0 := by
    have := prod_sign univ B (subset_univ B) (fun i => cos ((3:ℕ) * π * b i / 3)) (fun i hi => ?_) (fun i hi => ?_)
    · rw [hq] at this; simpa [P] using this
    · have p1 := big i hi
      have p2 := h1 i
      have e : ((3:ℕ):ℝ) * π * b i / 3 = π * b i := by push_cast; ring
      rw [e]
      have q1 := mul_pos pi_pos (show 0 < b i - 1/2 by linarith)
      have q2 := mul_pos pi_pos (show 0 < 3/2 - b i by linarith)
      apply cos_nonpos_of_pi_div_two_le_of_le <;> linarith
    · have p1 := small i hi
      have p2 := h0 i
      have e : ((3:ℕ):ℝ) * π * b i / 3 = π * b i := by push_cast; ring
      rw [e]
      have q1 := mul_nonneg pi_pos.le p2
      have q2 := mul_nonneg pi_pos.le (show 0 ≤ 1/2 - b i by linarith)
      apply cos_nonneg_of_neg_pi_div_two_le_of_le <;> linarith [pi_pos]
  have s4 : if (if mid then sg else decide ((c0 + c1 + c2) % 2 = 0)) then 0 ≤ P 4 else P 4 ≤ 0 := by
    cases mid
    · have := prod_sign univ B (subset_univ B) (fun i => cos ((4:ℕ) * π * b i / 3)) (fun i hi => ?_) (fun i hi => ?_)
      · rw [hq] at this; simpa [P] using this
      · have p1 := big i hi
        have p2 := h1 i
        have e : ((4:ℕ):ℝ) * π * b i / 3 = π * (4 * b i / 3) := by push_cast; ring
        rw [e]
        have q1 := mul_pos pi_pos (show 0 < 4 * b i / 3 - 1/2 by linarith)
        have q2 := mul_pos pi_pos (show 0 < 3/2 - 4 * b i / 3 by linarith)
        apply cos_nonpos_of_pi_div_two_le_of_le <;> linarith
      · have p1 := hm rfl i hi
        have p2 := h0 i
        have e : ((4:ℕ):ℝ) * π * b i / 3 = π * (4 * b i / 3) := by push_cast; ring
        rw [e]
        have q1 := mul_nonneg pi_pos.le (show 0 ≤ 4 * b i / 3 by linarith)
        have q2 := mul_nonneg pi_pos.le (show 0 ≤ 1/2 - 4 * b i / 3 by linarith)
        apply cos_nonneg_of_neg_pi_div_two_le_of_le <;> linarith [pi_pos]
    · simpa [P] using hsg
  have s2 : (!mid) = true → if sg then 0 ≤ P 2 else P 2 ≤ 0 := by
    intro h
    cases mid
    · simpa [P] using hsg
    · simp at h
  rw [segOK3] at h
  simp only [fN_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hT, hall⟩ := h
  have J := jensen_groups (univ \ B) b _ _ (fun k => six (getE3 c0 c1 c2 u0 u1 1, getE3 c0 c1 c2 u0 u1 2, getE3 c0 c1 c2 u0 u1 3, getE3 c0 c1 c2 u0 u1 4, getE3 c0 c1 c2 u0 u1 5, getE3 c0 c1 c2 u0 u1 6) k)
    (fun k => six (wgts r (decide ((c0 + c1 + c2) % 2 = 0)) mid sg) k) (fun k => Nat.cast_nonneg _) mid GRP rfl
    (fun g hg => grpOK_spec mid u0 u1 _ _ _ g (List.all_eq_true.mp hall g hg) _ hu0 hu1) g (fun i _ => hgm i)
    (fun i hi => (hg i hi).1) (fun h i hi => (hg i hi).2.2 (hm h i hi)) (GRP.head (by decide))
    (List.head_mem _) (by decide) (by decide)
  rw [sum_six] at J
  have T : (((-252260 - r.1) * 1000000000).toNat : ℝ)/10^9 = -252260 - r.1 := by
    have : ((((-252260 - r.1) * 1000000000).toNat : ℤ):ℝ) = (((-252260 - r.1) * 1000000000 : ℤ):ℝ) := by
      rw [Int.toNat_of_nonneg (by positivity)]
    rw [Int.cast_natCast] at this
    rw [this]; push_cast; ring
  rw [T] at J
  have w1 := wgt_spec r.2.1 false true (P 1) (A 1) (hPA 1 (by norm_num) (by norm_num)) (by simp)
  have w2 := wgt_spec r.2.2.1 (!mid) sg (P 2) (A 2) (hPA 2 (by norm_num) (by norm_num)) s2
  have w3 := wgt_spec r.2.2.2.1 true (decide ((c0 + c1 + c2) % 2 = 0)) (P 3) (A 3) (hPA 3 (by norm_num) (by norm_num)) (fun _ => s3)
  have w4 := wgt_spec r.2.2.2.2.1 true (if mid then sg else decide ((c0 + c1 + c2) % 2 = 0)) (P 4) (A 4) (hPA 4 (by norm_num) (by norm_num)) (fun _ => s4)
  have w5 := wgt_spec r.2.2.2.2.2.1 false true (P 5) (A 5) (hPA 5 (by norm_num) (by norm_num)) (by simp)
  have w6 := wgt_spec r.2.2.2.2.2.2 false true (P 6) (A 6) (hPA 6 (by norm_num) (by norm_num)) (by simp)
  simp only [A, P, wgts, six] at J w1 w2 w3 w4 w5 w6
  refine hrow.trans ?_
  have : (r.1 + r.2.1 * ∏ i, cos ((1:ℕ) * π * b i / 3) + r.2.2.1 * ∏ i, cos ((2:ℕ) * π * b i / 3)
      + r.2.2.2.1 * ∏ i, cos ((3:ℕ) * π * b i / 3) + r.2.2.2.2.1 * ∏ i, cos ((4:ℕ) * π * b i / 3)
      + r.2.2.2.2.2.1 * ∏ i, cos ((5:ℕ) * π * b i / 3) + r.2.2.2.2.2.2 * ∏ i, cos ((6:ℕ) * π * b i / 3)) ≤ (-252260:ℝ) := by
    linarith
  have := div_le_div_of_nonneg_right this (show (0:ℝ) ≤ 10^5 by norm_num)
  refine (add_le_add_right this 4).trans (by norm_num)

/-- **`sign_off2`.** The sign bound `1.4774` when some coordinate is at least `3/4`. -/
theorem sign_off2 (b : Fin n → ℝ) (h0 : ∀ i, 0 ≤ b i) (h1 : ∀ i, b i ^ 2 ≤ 10104/10000) (hs : ∑ i, b i ^ 2 = 4)
    (off : ∀ B : Finset (Fin n), B.card = 4 → 19/100 ≤ ∑ i ∈ univ \ B, b i ^ 2)
    (cut : ∃ j, 3/4 ≤ b j) : 12 * exc 3 b ≤ 14774/10000 := by
  classical
  set B : Finset (Fin n) := univ.filter fun i => 1/2 < b i with hB
  set u := ∑ i ∈ univ \ B, b i ^ 2 with hu
  have hbl (i : Fin n) : b i ≤ 1548/1536 := by
    by_contra hc
    have := h1 i
    have := not_le.mp hc
    nlinarith
  have big (i : Fin n) (hi : i ∈ B) : 1/2 < b i := by rw [hB, mem_filter] at hi; exact hi.2
  have hV : ∑ i ∈ B, b i ^ 2 = 4 - u := by
    rw [← hs, ← sum_sdiff (subset_univ B)]; ring
  have up : (B.card:ℝ) * (1/4) ≤ 4 - u := by
    rw [← hV, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => ?_
    have := big i hi; nlinarith
  have u0 : 0 ≤ u := by positivity
  have hq16 : B.card < 16 ∨ B.card = 16 := by
    have : (B.card:ℝ) ≤ 16 := by linarith
    have : B.card ≤ 16 := by exact_mod_cast this
    omega
  have hq : B.card < 16 := by
    refine hq16.resolve_right fun h => ?_
    have ne : B.Nonempty := card_pos.mp (by omega)
    have : ∑ i ∈ B, (1/4:ℝ) < ∑ i ∈ B, b i ^ 2 := sum_lt_sum_of_nonempty ne fun i hi => by have := big i hi; nlinarith
    rw [sum_const, h, hV] at this; norm_num at this; linarith
  -- the bands
  set Bn := B.filter fun i => ¬ b i < 3/4 with hBn
  set B0 := B.filter fun i => b i < 3/4 with hB0
  set B1 := Bn.filter fun i => b i < 1480/1536 with hB1
  set B2 := Bn.filter fun i => ¬ b i < 1480/1536 with hB2
  have e0 : B0.card + Bn.card = B.card := card_filter_add_card_filter_not _
  have e1 : B1.card + B2.card = Bn.card := card_filter_add_card_filter_not _
  have hqc : B.card = B0.card + B1.card + B2.card := by omega
  have hcut : 1 ≤ B1.card + B2.card := by
    obtain ⟨j, hj⟩ := cut
    have : j ∈ Bn := by
      rw [hBn, mem_filter, hB, mem_filter]
      exact ⟨⟨mem_univ _, by linarith⟩, not_lt.mpr hj⟩
    have := card_pos.mpr ⟨j, this⟩
    omega
  have sV : ∑ i ∈ B, b i ^ 2 = ∑ i ∈ B0, b i ^ 2 + ∑ i ∈ B1, b i ^ 2 + ∑ i ∈ B2, b i ^ 2 := by
    rw [← sum_filter_add_sum_filter_not B (fun i => b i < 3/4),
      ← sum_filter_add_sum_filter_not Bn (fun i => b i < 1480/1536)]
    ring
  have inB0 (i) (hi : i ∈ B0) : 1/2 < b i ∧ b i < 3/4 := by
    rw [hB0, mem_filter] at hi; exact ⟨big i hi.1, hi.2⟩
  have inB1 (i) (hi : i ∈ B1) : 3/4 ≤ b i ∧ b i < 1480/1536 := by
    rw [hB1, mem_filter, hBn, mem_filter] at hi; exact ⟨not_lt.mp hi.1.2, hi.2⟩
  have inB2 (i) (hi : i ∈ B2) : 1480/1536 ≤ b i := by
    rw [hB2, mem_filter] at hi; exact not_lt.mp hi.2
  have bnd {s : Finset (Fin n)} {lo hi : ℝ} (h : ∀ i ∈ s, lo ≤ b i ^ 2 ∧ b i ^ 2 ≤ hi) :
      (s.card:ℝ) * lo ≤ ∑ i ∈ s, b i ^ 2 ∧ ∑ i ∈ s, b i ^ 2 ≤ s.card * hi := by
    constructor
    · rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun i hi => (h i hi).1
    · rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun i hi => (h i hi).2
  have k0 := bnd (s := B0) (lo := (768/1536)^2) (hi := (1152/1536)^2) fun i hi => by
    have := inB0 i hi; constructor <;> nlinarith
  have k1 := bnd (s := B1) (lo := (1152/1536)^2) (hi := (1480/1536)^2) fun i hi => by
    have := inB1 i hi; constructor <;> nlinarith
  have k2 := bnd (s := B2) (lo := (1480/1536)^2) (hi := (1548/1536)^2) fun i hi => by
    have := inB2 i hi; have := hbl i; constructor <;> nlinarith
  have sqLoR : ((sqLo B0.card B1.card B2.card : ℕ):ℝ) / 2359296 ≤ 4 - u := by
    unfold sqLo; push_cast; rw [← hV, sV]; norm_num at k0 k1 k2 ⊢; linarith
  have sqHiR : 4 - u ≤ ((sqHi B0.card B1.card B2.card : ℕ):ℝ) / 2359296 := by
    unfold sqHi; push_cast; rw [← hV, sV]; norm_num at k0 k1 k2 ⊢; linarith
  have hfeas : ¬ (40000*2359296 < sqLo B0.card B1.card B2.card * 10000) := by
    intro h
    have : ((40000*2359296 : ℕ):ℝ) < ((sqLo B0.card B1.card B2.card * 10000 : ℕ):ℝ) := by exact_mod_cast h
    push_cast at this
    have := sqLoR
    rw [div_le_iff₀ (by norm_num)] at this
    nlinarith
  let mid : Bool := decide (∃ i ∈ univ \ B, 3/8 < b i)
  let sg : Bool := decide (0 ≤ ∏ i, cos ((if mid then 4 else 2 : ℕ) * π * b i / 3))
  have hsg : if sg then 0 ≤ ∏ i, cos ((if mid then 4 else 2 : ℕ) * π * b i / 3)
      else ∏ i, cos ((if mid then 4 else 2 : ℕ) * π * b i / 3) ≤ 0 := by
    by_cases h : 0 ≤ ∏ i, cos ((if mid then 4 else 2 : ℕ) * π * b i / 3)
    · have : sg = true := decide_eq_true h
      rw [this]; exact h
    · have : sg = false := decide_eq_false h
      rw [this]; exact (not_le.mp h).le
  have hm : mid = false → ∀ i ∈ univ \ B, b i ≤ 3/8 := by
    intro h i hi
    by_contra hc
    exact of_decide_eq_false h ⟨i, hi, not_le.mp hc⟩
  have hmid : mid = true → 1406/10000 ≤ u := by
    intro h
    obtain ⟨i, hi, hc⟩ := of_decide_eq_true h
    have := single_le_sum (f := fun i => b i ^ 2) (fun _ _ => sq_nonneg _) hi
    nlinarith
  have hlo : (loF3 B0.card B1.card B2.card mid : ℝ)/10000 ≤ u := by
    rw [div_le_iff₀ (by norm_num)]
    unfold loF3
    push_cast
    refine max_le (max_le ?_ ?_) ?_
    · rcases le_total (sqHi B0.card B1.card B2.card * 10000) (40000*2359296) with h | h
      · refine (nat_div_real _ 2359296 2359296 (by norm_num) (by norm_num)).trans ?_
        rw [Nat.cast_sub h]; push_cast
        rw [div_le_iff₀ (by norm_num)]
        have := sqHiR
        rw [le_div_iff₀ (by norm_num)] at this
        linarith
      · rw [Nat.sub_eq_zero_of_le h]; simp; positivity
    · split_ifs with h4
      · have := off B (by omega); push_cast; linarith
      · push_cast; positivity
    · split_ifs with h
      · have := hmid h; push_cast; linarith
      · push_cast; positivity
  have hhi : u ≤ (hiF3 B0.card B1.card B2.card : ℝ)/10000 := by
    unfold hiF3
    rw [le_div_iff₀ (by norm_num), Nat.cast_min]
    refine le_min ?_ ?_
    · have e : (B.card:ℝ) = B0.card + B1.card + B2.card := by exact_mod_cast hqc
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    · have h := not_lt.mp hfeas
      set X := 40000*2359296 - sqLo B0.card B1.card B2.card * 10000 with hX
      have c1 : X ≤ (X + 2359295)/2359296 * 2359296 := by
        have := Nat.lt_div_mul_add (a := X + 2359295) (b := 2359296) (by norm_num)
        omega
      have c1' : (X:ℝ) ≤ (((X + 2359295)/2359296 : ℕ):ℝ) * 2359296 := by exact_mod_cast c1
      have c2 : (X:ℝ) = 40000*2359296 - (sqLo B0.card B1.card B2.card : ℝ) * 10000 := by
        rw [hX, Nat.cast_sub h]; push_cast; ring
      have := sqLoR
      rw [le_sub_iff_add_le, div_add' _ _ _ (by norm_num), div_le_iff₀ (by norm_num)] at this
      nlinarith
  have hc := cases_all B0.card (by omega)
  unfold casesAt at hc
  have hc := List.all_eq_true.mp hc B1.card (List.mem_range.mpr (by omega))
  have hc := List.all_eq_true.mp hc B2.card (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true, decide_eq_true_eq] at hc
  have hc := hc.resolve_left (by omega)
  have hc := List.all_eq_true.mp hc mid (by cases mid <;> simp)
  have hc := List.all_eq_true.mp hc sg (by cases sg <;> simp)
  rw [caseOK3, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
  rcases hc with (hc | hc) | hc
  · exfalso
    have : ((hiF3 B0.card B1.card B2.card : ℕ):ℝ) < (loF3 B0.card B1.card B2.card mid : ℝ) := by exact_mod_cast hc
    have := hlo.trans hhi
    rw [div_le_div_iff_of_pos_right (by norm_num)] at this
    linarith
  · exact absurd hc hfeas
  · cases e : (DATA2 B0.card).find? (fun d => d.1 == (B1.card, B2.card, mid, sg)) with
    | none => rw [e] at hc; simp at hc
    | some d =>
      rw [e] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨c1, c2⟩, c3⟩ := hc
      have c1' : (d.2.1:ℝ)/10000 ≤ u := by
        refine le_trans ?_ hlo; gcongr
      have c2' : u ≤ (d.2.2.2.2:ℝ)/10000 := by
        refine hhi.trans ?_; gcongr
      obtain ⟨a, b', r, hr, ha, hb, hseg⟩ := segs_find3 B0.card B1.card B2.card mid sg d.2.2.2.2 u c2' _ _ _ c1' c3
      exact seg_bound3 B0.card B1.card B2.card mid sg a b' r hr hseg b h0 hbl hs B hB hqc rfl rfl rfl ha hb hm hsg

end TG
end FangHuang
