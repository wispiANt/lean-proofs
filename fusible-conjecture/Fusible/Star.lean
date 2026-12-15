module

public import Fusible.LevelTwo

@[expose] public section

/-! # StrictStarMixedRows (bands s ≥ 1, bands a < 2 ≤ b)

Words: `A = 2 - a` (level-one successor word, `|A| = L(A)+2 ≤ 4`), `b = C_s - B` (band word),
`R = Z v + 1 - bit J - X` (the reflection; a successor, so its table leaf is not a limit).
Every band closes by `carry_dom` (the carry estimate of `LevelTwo`) and one table comparison
(`cross_finite`, `half_dom`, `compare_finite`, `compare_upper`). -/

namespace FusibleNumber.Theorem6
open TheoremC GapA2 Cell EnxLimit Splits
noncomputable section

/-! `bit` is a reducible abbrev; linarith's denominator cancelling then splits `bit p` into
inconsistent atoms. `blin` hides `bit` behind an opaque copy first. -/
noncomputable def sfbt (p : ℕ) : ℚ := bit p
theorem sfbt_eq (p : ℕ) : sfbt p = bit p := rfl
theorem sfbt_0 : sfbt 0 = 1 := by unfold sfbt; norm_num
theorem sfbt_1 : sfbt 1 = 1/2 := by unfold sfbt; norm_num
theorem sfbt_2 : sfbt 2 = 1/4 := by unfold sfbt; norm_num
theorem sfbt_3 : sfbt 3 = 1/8 := by unfold sfbt; norm_num
theorem sfbt_4 : sfbt 4 = 1/16 := by unfold sfbt; norm_num
theorem sfbt_5 : sfbt 5 = 1/32 := by unfold sfbt; norm_num
theorem sfbt_6 : sfbt 6 = 1/64 := by unfold sfbt; norm_num
macro "blin" : tactic => `(tactic| ((try simp only [← sfbt_eq] at *) <;>
  linarith [sfbt_0, sfbt_1, sfbt_2, sfbt_3, sfbt_4, sfbt_5, sfbt_6]))

/-! ## Word lemmas -/

theorem sf_blk_value (c m : ℕ) : value (List.range' (c+1) m) = bit c - bit (c+m) := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    rw [List.range'_succ, value_cons, ih (c+1), show c+1+m = c+(m+1) by omega]
    have := bit_succ c
    blin

theorem sf_blk_ordered (a m : ℕ) : Ordered (List.range' a m) := by
  induction m generalizing a with
  | zero => simp [Ordered]
  | succ m ih =>
    rw [List.range'_succ]
    exact List.pairwise_cons.mpr ⟨fun x hx => by rw [List.mem_range'_1] at hx; omega, ih (a+1)⟩

theorem sf_lead_le {p k : ℕ} {r : Word} (o : Ordered (p::r)) (h : bit k < value (p::r)) : p ≤ k := by
  by_contra hc
  have h1 := (head_bounds o).2
  have h2 := bit_le (show k+1 ≤ p by omega)
  have h3 := bit_succ k
  blin

theorem sf_bits_gt {w : Word} {k : ℕ} (o : Ordered w) (hv : value w ≤ bit k) (hl : 2 ≤ w.length) :
    ∀ x ∈ w, k < x := by
  match w, o, hv, hl with
  | p::q::r, o, hv, _ =>
    have hp : k < p := by
      by_contra h; push_neg at h
      have := bit_le h
      have := bit_pos q
      have := value_nonneg r
      simp only [value_cons] at hv; blin
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hp
    · have := (List.pairwise_cons.mp o).1 x hx; omega

theorem sf_start_gt {w : Word} {k : ℕ} (ne : w ≠ []) (h : ∀ x ∈ w, k < x) : k < startBit w := by
  match w, ne with
  | p::r, _ => exact h p (by simp)

theorem sf_surv_def {X : Word} (o : Ordered X) {j : ℕ} (hj : j < X.length) :
    Def (survivor j X) + j ≤ Def X := by
  have hl := survivor_length j X
  have ne : 0 < (survivor j X).length := by omega
  have h0 : 0 < X.length := by omega
  have g := ordered_gap o j 0 j h0 hj (by omega)
  have e1 : startBit (survivor j X) = X[j] - j := by
    rw [startBit_eq ne, survivor_get]; simp
  unfold Def
  rw [e1, startBit_eq h0, hl]
  omega

theorem sf_leaf_len : ∀ (i : ℕ) {w xl : Word}, finiteLeaf i w = some xl → xl.length ≤ w.length
  | 0, w, xl, h => by
    simp only [finiteLeaf, Option.some.injEq] at h; subst h; exact le_rfl
  | i+1, [], xl, h => by simp [finiteLeaf] at h
  | i+1, p::r, xl, h => by
    simp only [finiteLeaf] at h
    split_ifs at h with hx
    have := sf_leaf_len i h
    rw [survivor_length] at this
    simp only [List.length_cons]; omega

theorem sf_half_len {w xl : Word} (h : halfLeaf w = some xl) : xl.length + 1 ≤ w.length := by
  match w, h with
  | [], h => simp [halfLeaf] at h
  | p::r, h =>
    simp only [halfLeaf] at h
    split_ifs at h with hx
    have := sf_leaf_len _ h
    simp only [List.length_cons]; omega

theorem sf_def_two {xl : Word} (h : 1 < Def xl) : 2 ≤ xl.length := by
  unfold Def at h; omega

/-- `Def` gain of a dominating word: extra length plus earlier lead. -/
theorem sf_gain {Bw xw : Word} (hB : Bw ≠ []) (hx : xw ≠ []) (dom : Dom Bw xw) :
    Def Bw - Def xw = ((Bw.length : ℤ) - xw.length) + ((startBit xw : ℤ) - startBit Bw) ∧
    startBit Bw ≤ startBit xw := by
  have h1 : 0 < Bw.length := List.length_pos_iff.mpr hB
  have h2 : 0 < xw.length := List.length_pos_iff.mpr hx
  refine ⟨by unfold Def; ring, ?_⟩
  rw [startBit_eq h1, startBit_eq h2]
  exact dom.2 0 h2 h1

theorem sf_ord3 {a b c : ℕ} (h1 : a < b) (h2 : b < c) : Ordered [a,b,c] := by
  simp [Ordered]; omega

theorem sf_ord2 {a b : ℕ} (h1 : a < b) : Ordered [a,b] := by
  simp [Ordered]; omega

theorem sf_app {S0 X : Word} (o0 : Ordered S0) (oX : Ordered X) (h : ∀ y ∈ S0, ∀ x ∈ X, y < x) :
    Ordered (S0 ++ X) := List.pairwise_append.mpr ⟨o0, oX, h⟩

/-- The tight comparison (`s=i+1`, `b ≥ C_*`): two bits of A against the coarse bit c.
`B` dominates `J::X` and strictly exceeds its `Def`; the equality case is a block of ones. -/
theorem sf_tight {B X : Word} {c J k α β : ℕ} (oB : Ordered B) (oX : Ordered X) (hB : B ≠ [])
    (cJ : c < J) (Jk : J < k) (hX : ∀ x ∈ X, k < x) (cα : c < α) (αβ : α < β)
    (eq : value B + (bit α + bit β) = bit c + bit J + bit k + value X) :
    Dom B (J::X) ∧ Def (J::X) < Def B := by
  have oS : Ordered ([c, J] ++ k :: X) :=
    sf_app (sf_ord2 cJ) (List.pairwise_cons.mpr ⟨hX, oX⟩) (by
      intro y hy x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := hX x hx; omega)
  obtain ⟨dk, len⟩ := carry_dom (sf_ord2 αβ) oB oS (by simp only [value_cons, value_nil]; blin)
    (by
      intro x hx y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := hX x hx; omega) (by simp)
  obtain ⟨b0, Br, rfl⟩ := List.exists_cons_of_ne_nil hB
  have bc1 := bit_le (show c+1 ≤ α by omega)
  have bc2 := bit_le (show c+2 ≤ β by omega)
  have s1 : bit (c+1) = bit c / 2 := bit_succ c
  have s2 : bit (c+2) = bit (c+1) / 2 := bit_succ (c+1)
  have s3 : bit (c+3) = bit (c+2) / 2 := bit_succ (c+2)
  have hk := bit_pos k
  have hc2 := bit_pos (c+2)
  have hc3 := bit_pos (c+3)
  have hXn := value_nonneg X
  have b0J : b0 ≤ J := sf_lead_le oB (by blin)
  have dom : Dom (b0::Br) (J::X) := by
    refine ⟨by simpa using dk.1, fun m hx hy => ?_⟩
    cases m with
    | zero => simpa using b0J
    | succ m =>
      have := dk.2 (m+1) (by simpa using hx) hy
      simpa using this
  refine ⟨dom, ?_⟩
  by_contra hc
  simp only [List.length_cons, List.length_nil] at len
  have hc' : ((Br.length : ℤ) + 1) - b0 ≤ ((X.length : ℤ) + 1) - J := by
    unfold Def at hc; simp at hc; push_cast at hc; blin
  have hb0 : b0 = J := by omega
  have hl : Br.length = X.length := by omega
  subst hb0
  have up := (head_bounds oB).2
  rw [value_cons] at up eq
  have hJc : b0 = c+1 := by
    by_contra h
    have := bit_le (show c+2 ≤ b0 by omega)
    blin
  subst hJc
  have hα : α = c+1 := by
    by_contra h
    have := bit_le (show c+2 ≤ α by omega)
    have := bit_le (show c+3 ≤ β by omega)
    blin
  subst hα
  have hβ : β < k := by
    by_contra h
    have := bit_le (show k ≤ β by omega)
    blin
  have oV : Ordered (List.range' (c+1) (β - c) ++ k :: X) :=
    sf_app (sf_blk_ordered _ _) (List.pairwise_cons.mpr ⟨hX, oX⟩) (by
      intro y hy x hx
      rw [List.mem_range'_1] at hy
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := hX x hx; omega)
  have vV : value (List.range' (c+1) (β - c) ++ k :: X) = value ((c+1)::Br) := by
    rw [value_append, sf_blk_value, value_cons, value_cons, show c + (β - c) = β by omega]
    blin
  have e := value_injective oV oB vV
  have := congrArg List.length e
  simp only [List.length_append, List.length_range', List.length_cons] at this
  omega

/-! ## Run starts (copies of LevelTwo's private facts) -/

theorem sf_runStart (i : ℕ) : Limit (C i-1) ∧ hmax (C i-1)=i+2 := by
  cases i with
  | zero =>
    have e : C 0-1=1 := by norm_num [C,bit]
    rw [e]
    exact ⟨by simpa using add_one_limit IsFusible.zero,R2.hmax_one_eq⟩
  | succ i =>
    have hd : Digits [1,i+2] := by simp [Digits,Ordered]
    have t := level_one_height hd
    have e : Point 1 [1,i+2]=C (i+1)-1 := by norm_num [Point,C,value]; ring
    rw [e] at t
    have l := t.2.1.mpr (by simp)
    exact ⟨l,by simpa using t.2.2 l.1⟩

theorem sf_threeHalf : Limit (3/2) ∧ hmax (3/2:ℚ)=4 := by
  have t := level_one_height (a := 1) (r := []) (by simp [Digits, Ordered])
  have e : Point 1 [1] = (3:ℚ)/2 := by norm_num [Point,value,bit]
  rw [e] at t
  have l := t.2.1.mpr (by decide)
  exact ⟨l,by simpa using t.2.2 l.1⟩

/-! ## Finishing a band -/

/-- Finite tables: B at level `s` against the reflection leaf at level `i` (`cross_finite`). -/
theorem sf_finish_finite {i s j J : ℕ} {xw Bw xl : Word} (si : s ≤ i)
    (oJ : Ordered (J::xw)) (jJ : j ≤ J) (hJ : J - j = i + 2) (oB : Ordered Bw) (vB : Valid Bw)
    (bB : value Bw ≤ bit (s+1)) (hj : j < xw.length)
    (leaf : finiteLeaf i (survivor j xw) = some xl) (dx : 1 < Def xl)
    (dom : Dom Bw xw) (gain : 1 ≤ Def Bw - Def xw + j + 2*((i:ℤ)-s))
    (fus : IsFusible (C s - value Bw)) : False := by
  have osv := ordered_survivor oJ jJ
  have os : Ordered (survivor j xw) := (List.pairwise_cons.mp osv.1).2
  have ox : Ordered xw := (List.pairwise_cons.mp oJ).2
  obtain ⟨yl, hy, ineq⟩ := cross_finite s (i-s) os oB
    (fun x hx => by have := osv.2 x hx; omega) (lead_ge oB bB) (dom_trans dom (surv_later ox j))
    (by rwa [show s + (i-s) = i by omega])
  have f := (level_two_finite s Bw vB bB).1.mp fus
  rw [hy] at f
  have sd := sf_surv_def ox hj
  apply leaf_not_fus _ f
  have c : ((i - s : ℕ) : ℤ) = (i:ℤ) - s := by omega
  rw [c] at ineq
  blin

/-- The `5/2` table: B against the reflection leaf (`half_dom`). -/
theorem sf_finish_half {j J : ℕ} {xw Bw xl : Word}
    (oJ : Ordered (J::xw)) (jJ : j ≤ J) (oB : Ordered Bw) (vB : Valid Bw)
    (bB : value Bw ≤ 1/2) (hj : j < xw.length)
    (leaf : halfLeaf (survivor j xw) = some xl) (dx : 1 < Def xl)
    (dom : Dom Bw xw) (gain : 1 ≤ Def Bw - Def xw + j)
    (fus : IsFusible (5/2 - value Bw)) : False := by
  have osv := ordered_survivor oJ jJ
  have os : Ordered (survivor j xw) := (List.pairwise_cons.mp osv.1).2
  have ox : Ordered xw := (List.pairwise_cons.mp oJ).2
  obtain ⟨yl, hy, ineq⟩ := half_dom os oB (dom_trans dom (surv_later ox j)) (fun y hy => vB.1.2 y hy) leaf
  have f := (level_two_half Bw vB bB).1.mp fus
  rw [hy] at f
  have sd := sf_surv_def ox hj
  apply leaf_not_fus _ f
  blin

/-- A band word for `b` below an endpoint `E`, with bits after `t`. -/
theorem sf_bandWord {b E : ℚ} {t : ℕ} (bf : IsFusible b) (gE : Grid E (t+1+4))
    (pos : 0 < E - b) (lt : E - b < bit t) :
    ∃ Bw : Word, Ordered Bw ∧ value Bw = E - b ∧ (∀ y ∈ Bw, t < y) ∧ Bw ≠ [] := by
  have g := gSub (gUp gE (show t+1+4 ≤ t + (hmax b + 5) by omega)) (Splits.gridF bf (m := t + (hmax b + 5)) (by omega))
  obtain ⟨Bw, oB, bval, bmem⟩ := digits_of_grid (hmax b + 5) t (E - b) g pos.le lt
  refine ⟨Bw, oB, bval, fun y hy => (bmem y hy).1, ?_⟩
  intro h; rw [h] at bval; simp at bval; blin

theorem sf_valid {w : Word} {t : ℕ} (o : Ordered w) (h : ∀ y ∈ w, t < y) (ne : w ≠ []) : Valid w :=
  ⟨⟨o, fun y hy => by have := h y hy; omega⟩, ne⟩

/-! ## bases on the runs below 3/2 -/

set_option maxHeartbeats 4000000 in
theorem sf_branch2 {i J k l : ℕ} {a b v R : ℚ} {w xw : Word}
    (hz : v + bit J = 3/2 - bit (i+2)) (hJi : i+2 ≤ J) (hk : J < k)
    (sum : a + b = v + bit J - bit k + R) (hR : R = v + 1 - value xw)
    (ox : Ordered xw) (xJ : ∀ x ∈ xw, J < x) (xne : xw ≠ []) (Xle : value xw ≤ bit k)
    (nlR : ¬ Limit R)
    (hl : l = 1 ∨ l = 2) (vw : Valid (l::w)) (len : w.length = l+1) (ea : 1+1-value (l::w) = a)
    (za : v + bit J < a) (b2 : 2 ≤ b) (bf : IsFusible b) : False := by
  have oJ : Ordered (J::xw) := List.pairwise_cons.mpr ⟨xJ, ox⟩
  have bJk := bit_lt hk
  have bkpos := bit_pos k
  have bJpos := bit_pos J
  have Xpos := value_pos xne
  have e21 : bit (i+2) = bit (i+1) / 2 := bit_succ (i+1)
  have vJ : 5 ≤ J + 3 := by omega
  -- the reflection leaf at level i
  obtain ⟨xl, hleaf, dxl⟩ : ∃ xl, finiteLeaf i (survivor (J-(i+2)) xw) = some xl ∧ 1 < Def xl := by
    rcases (show J = i+2 ∨ i+3 ≤ J by omega) with hj | hj
    · have vX : Valid xw := sf_valid ox (fun x hx => by have := xJ x hx; omega) xne
      have bX : value xw ≤ bit (i+1) := Xle.trans (bit_le (by omega))
      have tbl := (level_two_finite i xw vX bX).2
      have eR : C i - value xw = R := by
        subst hj; rw [hR]; unfold C; blin
      rw [eR] at tbl
      obtain ⟨xl,h1,h2⟩ := leaf_not_limit (fun h => nlR (tbl.mpr h))
      refine ⟨xl, ?_, h2⟩
      rw [hj, Nat.sub_self]; simpa [survivor] using h1
    · have vJ' : Valid (J::xw) := sf_valid oJ (t := 0) (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · have := xJ x hx; omega) (by simp)
      have bJ : value (J::xw) ≤ bit (i+1+1) := by
        rw [value_cons]
        have := bit_le (show J+1 ≤ k by omega); have := bit_succ J
        have := bit_le (show i+3 ≤ J by omega)
        have e3 : bit (i+3) = bit (i+2) / 2 := bit_succ (i+2)
        have e2 : bit (i+1+1) = bit (i+2) := rfl
        rw [e2]; blin
      have tbl := (level_two_finite (i+1) (J::xw) vJ' bJ).2
      have eR : C (i+1) - value (J::xw) = R := by
        rw [hR, value_cons]; unfold C
        have e2 : bit (i+1+1) = bit (i+2) := rfl
        rw [e2]; blin
      rw [eR] at tbl
      obtain ⟨xl,h1,h2⟩ := leaf_not_limit (fun h => nlR (tbl.mpr h))
      refine ⟨xl, ?_, h2⟩
      simp only [finiteLeaf] at h1
      split_ifs at h1 with hh
      rwa [show J - (i+1+1) = J - (i+2) by omega] at h1
  have l2 := sf_leaf_len i hleaf
  have d2 := sf_def_two dxl
  rw [survivor_length] at l2
  have xk : ∀ x ∈ xw, k < x := sf_bits_gt ox Xle (by omega)
  have x0k := sf_start_gt xne xk
  -- the band of b
  have bltR : b < v + 1 - value xw - bit k := by blin
  have bltC : b < C (i+1) := by unfold C; blin
  classical
  have hex : ∃ s, b < C s := ⟨i+1, bltC⟩
  obtain ⟨s, hs, hmin⟩ : ∃ s, b < C s ∧ ∀ t < s, ¬ b < C t :=
    ⟨Nat.find hex, Nat.find_spec hex, fun t ht => Nat.find_min hex ht⟩
  have s1 : 1 ≤ s := by
    by_contra h0
    have : s = 0 := by omega
    subst this; unfold C at hs; norm_num at hs; blin
  have hsle : s ≤ i+1 := by
    by_contra h; exact hmin (i+1) (by omega) bltC
  have hlo : C (s-1) ≤ b := not_lt.mp (hmin (s-1) (by omega))
  have eC1 : C (s-1) = 5/2 - bit s := by unfold C; rw [Nat.sub_add_cancel s1]
  have eCs : C s = 5/2 - bit (s+1) := rfl
  have es : bit (s+1) = bit s / 2 := bit_succ s
  have Ble : C s - b ≤ bit (s+1) := by blin
  have gC : Grid (C s) (s+1+4) := by
    have g1 : Grid (5/2 : ℚ) (s+1+4) := gUp (show Grid (5/2:ℚ) 1 from ⟨5, by norm_num⟩) (by omega)
    have g2 := gPow (s+1) (s+1+4) (by omega)
    exact gSub g1 g2
  obtain ⟨Bw, oB, bval, bmem, Bne⟩ := sf_bandWord bf gC (by blin) (by have := bit_pos (s+1); blin)
  have vB : Valid Bw := sf_valid oB bmem Bne
  have bB : value Bw ≤ bit (s+1) := by rw [bval]; exact Ble
  have bfus : IsFusible (C s - value Bw) := by rw [bval, show C s - (C s - b) = b by ring]; exact bf
  have AB : value (l::w) + value Bw = 1/2 - bit (s+1) + 2 * bit (i+2) + bit J + bit k + value xw := by
    rw [bval, eCs]; blin
  have b1 : bit 1 = (1:ℚ)/2 := by norm_num
  have b2' : bit 2 = (1:ℚ)/4 := by norm_num
  rcases (show s = i+1 ∨ s ≤ i by omega) with hs1 | hsi
  · -- s = i+1: the tight comparison at the reflection's own table
    subst hs1
    have j1 : i+3 ≤ J := by
      by_contra h
      have hJ : bit J = bit (i+2) := by rw [show J = i+2 by omega]
      rw [show i+1-1 = i by omega] at eC1
      unfold C at eC1
      blin
    have Agt : 1/2 < value (l::w) := by
      have : bit (i+1+1) = bit (i+2) := rfl
      blin
    have hl1 : l = 1 := by
      rcases hl with h | h
      · exact h
      · subst h
        have := (head_bounds vw.1.1).2
        blin
    subst hl1
    obtain ⟨α, β, rfl⟩ := List.length_eq_two.mp len
    have oA := vw.1.1
    have αβ : α < β := (List.pairwise_cons.mp (List.pairwise_cons.mp oA).2).1 β (by simp)
    have Alt : value [1,α,β] < 1/2 + bit (i+2) := by blin
    simp only [value_cons, value_nil] at Alt AB
    have αc : i+2 < α := by
      by_contra h
      have := bit_le (show α ≤ i+2 by omega)
      have := bit_pos β
      blin
    obtain ⟨dom, gain⟩ := sf_tight oB ox Bne (show i+2 < J by omega) hk xk αc αβ (by
      have : bit (i+1+1) = bit (i+2) := rfl
      blin)
    have vJ' : Valid (J::xw) := sf_valid oJ (t := 0) (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · have := xJ x hx; omega) (by simp)
    have bJ : value (J::xw) ≤ bit (i+1+1) := by
      rw [value_cons]
      have := bit_le (show J+1 ≤ k by omega); have := bit_succ J
      have := bit_le (show i+3 ≤ J by omega)
      have e3 : bit (i+3) = bit (i+2) / 2 := bit_succ (i+2)
      have e2 : bit (i+1+1) = bit (i+2) := rfl
      rw [e2]; blin
    have eR : C (i+1) - value (J::xw) = R := by
      rw [hR, value_cons]; unfold C
      have e2 : bit (i+1+1) = bit (i+2) := rfl
      rw [e2]; blin
    exact compare_finite (i+1) vJ' vB bB dom gain (by rw [eR]; exact nlR) bJ bfus
  · -- s ≤ i: carry estimate, then the cross-table comparison
    have hj : J - (i+2) < xw.length := by omega
    have fin := fun (dom : Dom Bw xw) (g : 1 ≤ Def Bw - Def xw + ((J-(i+2) : ℕ) : ℤ) + 2*((i:ℤ)-s)) =>
      sf_finish_finite hsi oJ (show J-(i+2) ≤ J by omega) (by omega) oB vB bB hj hleaf dxl dom g bfus
    have Jc : ((J-(i+2) : ℕ) : ℤ) = (J:ℤ) - (i+2) := by omega
    rcases (show s < i ∨ s = i by omega) with hlt | heq
    · -- s < i: prefix 2..s+1, i+1, J, k
      have oS0 : Ordered (List.range' (1+1) s ++ [i+1, J, k]) :=
        sf_app (sf_blk_ordered _ _) (sf_ord3 (by omega) hk) (by
          intro y hy x hx
          rw [List.mem_range'_1] at hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          omega)
      have oS : Ordered ((List.range' (1+1) s ++ [i+1, J, k]) ++ xw) :=
        sf_app oS0 ox (by
          intro y hy x hx
          have := xk x hx
          rcases List.mem_append.mp hy with hy | hy
          · rw [List.mem_range'_1] at hy; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; omega)
      obtain ⟨dom, hlen⟩ := carry_dom vw.1.1 oB oS (by
          rw [value_append, sf_blk_value]
          simp only [value_cons, value_nil] at AB ⊢
          rw [show 1 + s = s + 1 by omega]
          blin)
        (by
          intro x hx y hy
          have := xk x hx
          rcases List.mem_append.mp hy with hy | hy
          · rw [List.mem_range'_1] at hy; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; omega)
        (by simp only [List.length_cons, List.length_append, List.length_range', len]; rcases hl with h | h <;> omega)
      obtain ⟨g1, g2⟩ := sf_gain Bne xne dom
      apply fin dom
      simp only [List.length_append, List.length_range', List.length_cons, List.length_nil] at hlen
      have : (xw.length : ℤ) ≤ Bw.length := by omega
      have : (startBit Bw : ℤ) ≤ startBit xw := by exact_mod_cast g2
      have : (1:ℤ) ≤ i - s := by omega
      have : (0:ℤ) ≤ J - (i+2) := by omega
      rw [Jc]; blin
    · subst heq
      have bsi : bit (s+1) = 2 * bit (s+2) := by rw [show s+2 = s+1+1 by rfl, bit_succ (s+1)]; ring
      rcases hl with hl1 | hl2
      · -- l = 1: A = 1/2 + two bits; prefix 1, J, k
        subst hl1
        obtain ⟨α, β, rfl⟩ := List.length_eq_two.mp len
        have oS : Ordered ([1, J, k] ++ xw) :=
          sf_app (sf_ord3 (by omega) hk) ox (by
            intro y hy x hx; have := xk x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; omega)
        obtain ⟨dom, hlen⟩ := carry_dom vw.1.1 oB oS (by
            simp only [value_append, value_cons, value_nil] at AB ⊢; blin)
          (by intro x hx y hy; have := xk x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; omega)
          (by simp)
        obtain ⟨g1, g2⟩ := sf_gain Bne xne dom
        apply fin dom
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have : (xw.length : ℤ) ≤ Bw.length := by omega
        have : (startBit Bw : ℤ) ≤ startBit xw := by exact_mod_cast g2
        rcases (show J = s+2 ∨ s+3 ≤ J by omega) with hJ | hJ
        · -- j = 0: B lies above bit k, so its lead is strictly earlier
          have Alt : value [1,α,β] < 1/2 + bit (s+2) := by blin
          have Bgt : bit k < value Bw := by
            have : bit J = bit (s+2) := by rw [hJ]
            blin
          obtain ⟨b0, Br, hb⟩ := List.exists_cons_of_ne_nil Bne
          have := sf_lead_le (hb ▸ oB) (hb ▸ Bgt)
          have e0 : startBit Bw = b0 := by rw [hb]; rfl
          have : (startBit Bw : ℤ) + 1 ≤ startBit xw := by rw [e0]; omega
          rw [Jc]; blin
        · rw [Jc]
          have : (1:ℤ) ≤ (J:ℤ) - (s+2) := by omega
          blin
      · -- l = 2: A < 1/2, so B's lead is before bit k; peel A's forced prefix
        subst hl2
        obtain ⟨p, q, r, rfl⟩ := List.length_eq_three.mp len
        have oA := vw.1.1
        have o1 := List.pairwise_cons.mp oA
        have o2 := List.pairwise_cons.mp o1.2
        have o3 := List.pairwise_cons.mp o2.2
        have hp : 2 < p := o1.1 p (by simp)
        have hpq : p < q := o2.1 q (by simp)
        have hqr : q < r := o3.1 r (by simp)
        have Alt := (head_bounds oA).2
        simp only [value_cons, value_nil] at Alt AB
        have Bgt : bit k < value Bw := by blin
        obtain ⟨b0, Br, hb⟩ := List.exists_cons_of_ne_nil Bne
        have lead := sf_lead_le (hb ▸ oB) (hb ▸ Bgt)
        have e0 : startBit Bw = b0 := by rw [hb]; rfl
        have lg : (startBit Bw : ℤ) + 1 ≤ startBit xw := by rw [e0]; omega
        have Agt : 1/2 - bit (s+1) < bit 2 + (bit p + (bit q + bit r)) := by blin
        have bp3 := bit_le (show 3 ≤ p by omega)
        have bq4 := bit_le (show 4 ≤ q by omega)
        have br5 := bit_le (show 5 ≤ r by omega)
        have n3 : bit 3 = (1:ℚ)/8 := by norm_num
        have n4 : bit 4 = (1:ℚ)/16 := by norm_num
        have n5 : bit 5 = (1:ℚ)/32 := by norm_num
        have fin' := fun (dom : Dom Bw xw) (hlen : xw.length ≤ Bw.length) => by
          obtain ⟨g1, g2⟩ := sf_gain Bne xne dom
          apply fin dom
          have : (xw.length : ℤ) ≤ Bw.length := by exact_mod_cast hlen
          have : (0:ℤ) ≤ J - (s+2) := by omega
          rw [Jc]; blin
        rcases (show s = 1 ∨ s = 2 ∨ s = 3 ∨ 4 ≤ s by omega) with h1 | h2 | h3 | h4
        · subst h1
          have oS : Ordered ([2, J, k] ++ xw) :=
            sf_app (sf_ord3 (by omega) hk) ox (by
              intro y hy x hx; have := xk x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; omega)
          obtain ⟨dom, hlen⟩ := carry_dom o1.2 oB oS (by
              simp only [value_append, value_cons, value_nil]
              have : bit (1+1) = (1:ℚ)/4 := by norm_num
              have : bit (1+2) = (1:ℚ)/8 := by norm_num
              blin)
            (by intro x hx y hy; have := xk x hx
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; omega)
            (by simp)
          exact fin' dom (by simpa using hlen)
        · subst h2
          have hp3 : p = 3 := by
            by_contra h
            have := bit_le (show 4 ≤ p by omega)
            have := bit_le (show 5 ≤ q by omega)
            have := bit_le (show 6 ≤ r by omega)
            have : bit 6 = (1:ℚ)/64 := by norm_num
            have : bit (2+1) = (1:ℚ)/8 := by norm_num
            blin
          subst hp3
          have oS : Ordered ([3, J, k] ++ xw) :=
            sf_app (sf_ord3 (by omega) hk) ox (by
              intro y hy x hx; have := xk x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; omega)
          obtain ⟨dom, hlen⟩ := carry_dom o2.2 oB oS (by
              simp only [value_append, value_cons, value_nil]
              have : bit (2+1) = (1:ℚ)/8 := by norm_num
              have : bit (2+2) = (1:ℚ)/16 := by norm_num
              blin)
            (by intro x hx y hy; have := xk x hx
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; omega)
            (by simp)
          exact fin' dom (by simp at hlen; omega)
        · subst h3
          have hp3 : p = 3 := by
            by_contra h
            have := bit_le (show 4 ≤ p by omega)
            have := bit_le (show 5 ≤ q by omega)
            have := bit_le (show 6 ≤ r by omega)
            have : bit 6 = (1:ℚ)/64 := by norm_num
            have : bit (3+1) = (1:ℚ)/16 := by norm_num
            blin
          subst hp3
          have hq4 : q = 4 := by
            by_contra h
            have := bit_le (show 5 ≤ q by omega)
            have := bit_le (show 6 ≤ r by omega)
            have : bit 6 = (1:ℚ)/64 := by norm_num
            have : bit (3+1) = (1:ℚ)/16 := by norm_num
            blin
          subst hq4
          have oS : Ordered ([4, J, k] ++ xw) :=
            sf_app (sf_ord3 (by omega) hk) ox (by
              intro y hy x hx; have := xk x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; omega)
          obtain ⟨dom, hlen⟩ := carry_dom o3.2 oB oS (by
              simp only [value_append, value_cons, value_nil]
              have : bit (3+1) = (1:ℚ)/16 := by norm_num
              have : bit (3+2) = (1:ℚ)/32 := by norm_num
              blin)
            (by intro x hx y hy; have := xk x hx
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; omega)
            (by simp)
          exact fin' dom (by simp at hlen; omega)
        · exfalso
          have := bit_le (show 5 ≤ s+1 by omega)
          blin

/-! ## bases on the run of the limit 3/2 -/

set_option maxHeartbeats 4000000 in
theorem sf_branch3 {J k l : ℕ} {a b v R : ℚ} {w xw : Word}
    (hz : v + bit J = 25/16) (hJ4 : 4 ≤ J) (hk : J < k)
    (sum : a + b = v + bit J - bit k + R) (hR : R = v + 1 - value xw)
    (ox : Ordered xw) (xJ : ∀ x ∈ xw, J < x) (xne : xw ≠ []) (Xle : value xw ≤ bit k)
    (nlR : ¬ Limit R)
    (hl : l = 1 ∨ l = 2) (vw : Valid (l::w)) (len : w.length = l+1) (ea : 1+1-value (l::w) = a)
    (za : v + bit J < a) (b2 : 2 ≤ b) (bf : IsFusible b) : False := by
  have oJ : Ordered (J::xw) := List.pairwise_cons.mpr ⟨xJ, ox⟩
  have bJk := bit_lt hk
  have bkpos := bit_pos k
  have bJpos := bit_pos J
  have Xpos := value_pos xne
  have n3 : bit 3 = (1:ℚ)/8 := by norm_num
  have n4 : bit 4 = (1:ℚ)/16 := by norm_num
  have n5 : bit 5 = (1:ℚ)/32 := by norm_num
  have n6 : bit 6 = (1:ℚ)/64 := by norm_num
  have bJ4 := bit_le hJ4
  have bkJ1 := bit_le (show J+1 ≤ k by omega)
  have eJ1 : bit (J+1) = bit J / 2 := bit_succ J
  have vJ' : Valid (J::xw) := sf_valid oJ (t := 0) (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := xJ x hx; omega) (by simp)
  -- the reflection leaf in the 5/2 table
  obtain ⟨xl, hleaf, dxl⟩ : ∃ xl, halfLeaf (survivor (J-4) xw) = some xl ∧ 1 < Def xl := by
    rcases (show J = 4 ∨ 5 ≤ J by omega) with hj | hj
    · have vX : Valid xw := sf_valid ox (fun x hx => by have := xJ x hx; omega) xne
      have bX : value xw ≤ 1/2 := by blin
      have tbl := (level_two_half xw vX bX).2
      have eR : 5/2 - value xw = R := by subst hj; rw [hR]; blin
      rw [eR] at tbl
      obtain ⟨xl,h1,h2⟩ := leaf_not_limit (fun h => nlR (tbl.mpr h))
      refine ⟨xl, ?_, h2⟩
      rw [hj, Nat.sub_self]; simpa [survivor] using h1
    · have bJ : value (J::xw) ≤ 1/16 := by
        rw [value_cons]; have := bit_le hj; blin
      have tbl := (level_two_upper (J::xw) vJ' bJ).2
      have eR : 41/16 - value (J::xw) = R := by rw [hR, value_cons]; blin
      rw [eR] at tbl
      obtain ⟨xl,h1,h2⟩ := leaf_not_limit (fun h => nlR (tbl.mpr h))
      refine ⟨xl, ?_, h2⟩
      simp only [upperLeaf] at h1
      split_ifs at h1 with hh
      exact h1
  have l2 := sf_half_len hleaf
  have d2 := sf_def_two dxl
  rw [survivor_length] at l2
  have xk : ∀ x ∈ xw, k < x := sf_bits_gt ox Xle (by omega)
  have x0k := sf_start_gt xne xk
  -- A = 2 - a < 7/16, so A has lead 2 and three more bits
  have Alt : value (l::w) < 7/16 := by blin
  have hl2 : l = 2 := by
    rcases hl with h | h
    · subst h
      have := (head_bounds vw.1.1).1
      have : bit 1 = (1:ℚ)/2 := by norm_num
      blin
    · exact h
  subst hl2
  obtain ⟨p, q, r, rfl⟩ := List.length_eq_three.mp len
  have oA := vw.1.1
  have o1 := List.pairwise_cons.mp oA
  have o2 := List.pairwise_cons.mp o1.2
  have o3 := List.pairwise_cons.mp o2.2
  have hp : 2 < p := o1.1 p (by simp)
  have hpq : p < q := o2.1 q (by simp)
  have hqr : q < r := o3.1 r (by simp)
  have bp3 := bit_le (show 3 ≤ p by omega)
  have bq4 := bit_le (show 4 ≤ q by omega)
  have br5 := bit_le (show 5 ≤ r by omega)
  have b2v : bit 2 = (1:ℚ)/4 := by norm_num
  simp only [value_cons, value_nil] at Alt ea
  have bltR : b < 41/16 - bit J - value xw - bit k := by blin
  have hj : J - 4 < xw.length := by omega
  by_cases h52 : 5/2 ≤ b
  · -- b ≥ C_*: B = 41/16 - b, tight comparison in the 41/16 table
    have J5 : 5 ≤ J := by
      by_contra h
      have : J = 4 := by omega
      subst this; blin
    have gE : Grid (41/16 : ℚ) (3+1+4) := gUp (show Grid (41/16:ℚ) 4 from ⟨41, by norm_num⟩) (by omega)
    obtain ⟨Bw, oB, bval, bmem, Bne⟩ := sf_bandWord (t := 3) bf gE (by blin) (by blin)
    have vB : Valid Bw := sf_valid oB bmem Bne
    have bB : value Bw ≤ 1/16 := by rw [bval]; blin
    have bfus : IsFusible (41/16 - value Bw) := by rw [bval, show (41:ℚ)/16 - (41/16 - b) = b by ring]; exact bf
    have AB : bit 2 + (bit p + (bit q + bit r)) + value Bw = 7/16 + bit J + bit k + value xw := by
      rw [bval]; blin
    have hp3 : p = 3 := by
      by_contra h
      have := bit_le (show 4 ≤ p by omega)
      have := bit_le (show 5 ≤ q by omega)
      have := bit_le (show 6 ≤ r by omega)
      blin
    subst hp3
    have hq5 : 4 < q := by
      by_contra h
      have : q = 4 := by omega
      subst this
      have := bit_pos r
      blin
    obtain ⟨dom, gain⟩ := sf_tight oB ox Bne (show 4 < J by omega) hk xk hq5 hqr (by blin)
    have bJ : value (J::xw) ≤ 1/16 := by
      rw [value_cons]; have := bit_le J5; blin
    have eR : 41/16 - value (J::xw) = R := by rw [hR, value_cons]; blin
    exact compare_upper vJ' vB bJ bB dom gain (by rw [eR]; exact nlR) bfus
  · -- 2 ≤ b < C_*: B = 5/2 - b in the 5/2 table
    push_neg at h52
    have gE : Grid (5/2 : ℚ) (0+1+4) := gUp (show Grid (5/2:ℚ) 1 from ⟨5, by norm_num⟩) (by omega)
    obtain ⟨Bw, oB, bval, bmem, Bne⟩ := sf_bandWord (t := 0) bf gE (by blin)
      (by have : bit 0 = (1:ℚ) := by norm_num
          blin)
    have vB : Valid Bw := sf_valid oB bmem Bne
    have bB : value Bw ≤ 1/2 := by rw [bval]; blin
    have bfus : IsFusible (5/2 - value Bw) := by rw [bval, show (5:ℚ)/2 - (5/2 - b) = b by ring]; exact bf
    have AB : bit 2 + (bit p + (bit q + bit r)) + value Bw = 3/8 + bit J + bit k + value xw := by
      rw [bval]; blin
    have fin := fun (dom : Dom Bw xw) (hlen : xw.length ≤ Bw.length) => by
      obtain ⟨g1, g2⟩ := sf_gain Bne xne dom
      apply sf_finish_half oJ (show J - 4 ≤ J by omega) oB vB bB hj hleaf dxl dom _ bfus
      have : (xw.length : ℤ) ≤ Bw.length := by exact_mod_cast hlen
      have : (startBit Bw : ℤ) ≤ startBit xw := by exact_mod_cast g2
      have Jc : ((J-4 : ℕ) : ℤ) = (J:ℤ) - 4 := by omega
      rw [Jc]
      rcases (show J = 4 ∨ 5 ≤ J by omega) with hJ | hJ
      · -- j = 0: A < 3/8 + bit J, so B > bit k and its lead is strictly earlier
        have Bgt : bit k < value Bw := by
          have : bit J = 1/16 := by rw [hJ]; norm_num
          blin
        obtain ⟨b0, Br, hb⟩ := List.exists_cons_of_ne_nil Bne
        have := sf_lead_le (hb ▸ oB) (hb ▸ Bgt)
        have e0 : startBit Bw = b0 := by rw [hb]; rfl
        have : (startBit Bw : ℤ) + 1 ≤ startBit xw := by rw [e0]; omega
        have : (J:ℤ) = 4 := by exact_mod_cast hJ
        blin
      · have : (5:ℤ) ≤ J := by exact_mod_cast hJ
        blin
    rcases (show p = 3 ∨ 4 ≤ p by omega) with hp3 | hp4
    · subst hp3
      have oS : Ordered ([J, k] ++ xw) :=
        sf_app (sf_ord2 hk) ox (by
          intro y hy x hx; have := xk x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; omega)
      obtain ⟨dom, hlen⟩ := carry_dom o2.2 oB oS (by
          simp only [value_append, value_cons, value_nil]; blin)
        (by intro x hx y hy; have := xk x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; omega)
        (by simp)
      exact fin dom (by simp at hlen; omega)
    · have oS : Ordered ([3, J, k] ++ xw) :=
        sf_app (sf_ord3 (by omega) hk) ox (by
          intro y hy x hx; have := xk x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; omega)
      obtain ⟨dom, hlen⟩ := carry_dom o1.2 oB oS (by
          simp only [value_append, value_cons, value_nil]; blin)
        (by intro x hx y hy; have := xk x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; omega)
        (by simp)
      exact fin dom (by simp at hlen; omega)

end
end FusibleNumber.Theorem6

/-! ## The row: translation to words and assembly -/

namespace FusibleNumber.TheoremC.HeightBridge
open GapA2 Cell EnxLimit
open FusibleNumber.Theorem6 (Word Valid Point value bit)
noncomputable section

private theorem sf_capLimit : Limit (25/16) := by
  have h := SE1.runlim_ns (LimFacts.X_facts 0).1
  have ht := (LimFacts.X_facts 0).2.2.2
  change hmax (LimFacts.X 0) = 4 at ht
  change Limit (LimFacts.X 0 + 2 * gapOf (LimFacts.X 0)) at h
  unfold gapOf at h; rw [ht] at h
  norm_num [LimFacts.X] at h; exact h

private theorem sf_runCap {x : ℚ} (hx : IsFusible x) (lt : x < 25/16) : Z x ≤ 25/16 := by
  by_contra! bad
  exact FusibleNumber.Theorem6.run_has_no_limit hx sf_capLimit lt bad

private theorem sf_workingBounds {P v a b : ℚ} {n : ℕ} (r : PairedHigh P v a b n)
    (vlt : v < 25/16) : S P < 41/16 ∧ b < P := by
  have cap := sf_runCap r.window.1 vlt
  have lo : edge v (S v) n ≤ S P := r.window.2.2.2.2.1
  have hi : S P < edge v (S v) (n+1) := r.window.2.2.2.2.2
  rw [edges] at lo hi
  have divle := Splits.div_pow_le (A := gapOf v) (gapOf_pos v).le (Nat.zero_le n)
  simp at divle
  have pd : 0 < gapOf v / 2^(n+1) := by positivity [gapOf_pos v]
  have p0 := gapOf_pos P
  have v0 := gapOf_pos v
  have svp : v+1 ≤ S P := by dsimp only [S] at lo ⊢; blin
  have vp := FusibleNumber.Theorem6.limit_le_pred (FusibleNumber.Theorem6.add_one_limit r.window.1) r.pred.1 svp
  have ha := r.high
  have eq := r.split.value
  dsimp only [Z,S] at cap hi ha eq ⊢
  constructor <;> blin

private theorem sf_succWord {a : ℚ} (hf : IsFusible a) (succ : IsSucc a) (lo : 1 < a) (hi : a < 2) :
    ∃ l w, Valid (l::w) ∧ w.length=l+1 ∧ Point 1 (l::w)=a := by
  let k := hmax a
  have gg := gSub (gAdd (gOne k) (gOne k)) (Splits.gridF hf (show hmax a ≤ k from le_rfl))
  obtain ⟨w,ord,eq,mem⟩ := FusibleNumber.Theorem6.digits_of_grid k 0 (1+1-a) (by simpa using gg) (by blin) (by norm_num; blin)
  cases w with
  | nil => simp [FusibleNumber.Theorem6.value] at eq; blin
  | cons l w =>
    have hw : Valid (l::w) := ⟨⟨ord,fun i m => (mem i m).1⟩,by simp⟩
    have e : Point 1 (l::w)=a := by unfold Point; rw [eq]; norm_num
    have s := FusibleNumber.Theorem6.level_one_all (l::w) hw
    rw [e] at s
    have k1 := s.1.mp hf
    have k2 : ¬ (l::w).length ≤ l+1 := fun h => (s.2.mpr h).2.2 succ
    change w.length+1 ≤ l+2 at k1
    change ¬w.length+1 ≤ l+1 at k2
    exact ⟨l,w,hw,by omega,e⟩

private theorem sf_shortWord {a : ℚ} (hf : IsFusible a) (succ : IsSucc a) (lo : 1 < a) (hi : a < 7/4) :
    ∃ l w, (l=1 ∨ l=2) ∧ Valid (l::w) ∧ w.length=l+1 ∧ Point 1 (l::w)=a := by
  obtain ⟨l,w,hw,len,e⟩ := sf_succWord hf succ lo (by blin)
  have lp := hw.1.2 l (by simp)
  have l2 : l ≤ 2 := by
    by_contra! bad
    have t := (FusibleNumber.Theorem6.head_bounds hw.1.1).2
    have ub : bit l ≤ (1:ℚ)/8 := FusibleNumber.Theorem6.bit_le (show 3 ≤ l by omega)
    change 1+1-value (l::w)=a at e
    blin
  exact ⟨l,w,by omega,hw,len,e⟩

private theorem sf_splitSucc {q a b : ℚ} (s : Split q a b) (qs : IsSucc q) (ap : 0 < a) : IsSucc a := by
  by_contra ns
  exact (R2.limit_fuse_ns s.left ap ns s.right s.valid) (s.value.symm ▸ qs)

/-- Run decomposition of a base in (1, 25/16): its run end is `3/2 - 2^-(i+2)` (run of `z_i`)
or `25/16` (run of `3/2`), and its height is at least the run start's. -/
theorem sf_runDecomp {v : ℚ} (hv : IsFusible v) (v1 : 1 < v) (vlt : v < 25/16) :
    (∃ i : ℕ, v + bit (hmax v) = 3/2 - bit (i+2) ∧ i+2 ≤ hmax v) ∨
    (v + bit (hmax v) = 25/16 ∧ 4 ≤ hmax v) := by
  have zl := SE1.runlim_ns hv
  have tg : 2 * gapOf v = bit (hmax v) := Splits.two_gap v
  rw [tg] at zl
  have gpos := FusibleNumber.Theorem6.bit_pos (hmax v)
  by_cases h : v < 3/2
  · left
    have ex : ∃ m, v < 3/2 - bit (m+2) := by
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0:ℚ) < 3/2 - v by blin) (show (1/2:ℚ) < 1 by norm_num)
      refine ⟨m, ?_⟩
      have h1 : bit (m+2) ≤ bit m := FusibleNumber.Theorem6.bit_le (by omega)
      have e : (1/2:ℚ)^m = bit m := one_div_pow 2 m
      blin
    classical
    obtain ⟨i, hi, hmin⟩ : ∃ i, v < 3/2 - bit (i+2) ∧ ∀ t < i, ¬ v < 3/2 - bit (t+2) :=
      ⟨Nat.find ex, Nat.find_spec ex, fun t ht => Nat.find_min ex ht⟩
    have lo : 3/2 - bit (i+1) ≤ v := by
      rcases Nat.eq_zero_or_pos i with h0 | hp
      · subst h0; have : bit (0+1) = (1:ℚ)/2 := by norm_num
        blin
      · have := hmin (i-1) (by omega)
        push_neg at this
        rwa [show i - 1 + 2 = i + 1 by omega] at this
    have rs := FusibleNumber.Theorem6.sf_runStart i
    have rs1 := FusibleNumber.Theorem6.sf_runStart (i+1)
    have e0 : FusibleNumber.Theorem6.C i - 1 = 3/2 - bit (i+1) := by unfold FusibleNumber.Theorem6.C; ring
    have e1 : FusibleNumber.Theorem6.C (i+1) - 1 = 3/2 - bit (i+2) := by unfold FusibleNumber.Theorem6.C; ring
    rw [e0] at rs; rw [e1] at rs1
    have e21 : bit (i+2) = bit (i+1) / 2 := FusibleNumber.Theorem6.bit_succ (i+1)
    have up : v + bit (hmax v) ≤ 3/2 - bit (i+2) := by
      by_contra hc; push_neg at hc
      exact FusibleNumber.Theorem6.run_has_no_limit hv rs1.1 hi
        (by change _ < v + 2 * gapOf v; rw [tg]; exact hc)
    have dn : 3/2 - bit (i+2) ≤ v + bit (hmax v) := by
      by_contra hc; push_neg at hc
      apply FusibleNumber.Theorem6.run_has_no_limit rs.1.1 zl (by blin)
      change v + bit (hmax v) < (3/2 - bit (i+1)) + 2 * gapOf (3/2 - bit (i+1))
      rw [Splits.two_gap, rs.2]
      change v + bit (hmax v) < 3/2 - bit (i+1) + bit (i+2)
      blin
    refine ⟨i, le_antisymm up dn, ?_⟩
    by_contra hc; push_neg at hc
    have := FusibleNumber.Theorem6.bit_lt hc
    blin
  · right
    push_neg at h
    have th := FusibleNumber.Theorem6.sf_threeHalf
    have up : v + bit (hmax v) ≤ 25/16 := by
      by_contra hc; push_neg at hc
      exact FusibleNumber.Theorem6.run_has_no_limit hv sf_capLimit vlt
        (by change _ < v + 2 * gapOf v; rw [tg]; exact hc)
    have dn : 25/16 ≤ v + bit (hmax v) := by
      by_contra hc; push_neg at hc
      apply FusibleNumber.Theorem6.run_has_no_limit th.1.1 zl (by blin)
      change v + bit (hmax v) < 3/2 + 2 * gapOf (3/2)
      rw [Splits.two_gap, th.2]
      change v + bit (hmax v) < 3/2 + bit 4
      blin
    refine ⟨le_antisymm up dn, ?_⟩
    by_contra hc; push_neg at hc
    have := FusibleNumber.Theorem6.bit_lt hc
    have : bit 4 = (1:ℚ)/16 := by norm_num
    blin

/-- **StrictStarMixedRows, proved.** No HIGH split at a successor `S P` with base
`1 < v < 25/16`, `Z v < a < 7/4`, `2 ≤ b` (bands s ≥ 1, a < 2 ≤ b). -/
theorem strictStarMixedRows_proved : StrictStarMixedRows := by
  intro P v a b n row v1 vlt za a7 b2 _ _ _
  have sn : IsSucc (S P) := ⟨P,row.pred.1,rfl⟩
  have uf := (succ_eq row.pred.1).1
  have cap := (sf_workingBounds row vlt).1
  have hv := row.window.1
  obtain ⟨rf,-⟩ := UpperBands.conj_below_21_8 row.window uf (by blin)
  have set := (Splits.setting_of_iniv row.window rf).1
  have sum := Splits.split_of_eq row.window rf row.split.value
  rw [Splits.sj_c] at sum
  have tg : 2 * gapOf v = bit (hmax v) := Splits.two_gap v
  rw [tg] at sum
  have rlo : v + 1 - bit (hmax v + (n+1)) ≤ partner v (S v) (S P) n := set.hrlo
  have rhi : partner v (S v) (S P) n < v + 1 := set.hrhi
  have sum' : a + b = v + bit (hmax v) - bit (hmax v + (n+1)) + partner v (S v) (S P) n := sum
  have sval := row.split.value
  generalize partner v (S v) (S P) n = R at rlo rhi sum' rf
  have Jk : hmax v < hmax v + (n+1) := by omega
  have bJk := FusibleNumber.Theorem6.bit_lt Jk
  have bkp := FusibleNumber.Theorem6.bit_pos (hmax v + (n+1))
  have bJp := FusibleNumber.Theorem6.bit_pos (hmax v)
  have b1 : bit (hmax v + (n+1)) ≤ 1 := FusibleNumber.Theorem6.bit_le (Nat.zero_le _) |>.trans (by norm_num)
  have rpos : 0 < R := by blin
  have sjf := (Splits.sj_fus hv (n+1)).1
  have sje : Splits.sj v (n+1) = v + bit (hmax v) - bit (hmax v + (n+1)) := by rw [Splits.sj_c, tg]
  have rs : IsSucc R := by
    by_contra ns
    have valid : |R - Splits.sj v (n+1)| < 1 := by
      rw [sje, abs_lt]; constructor <;> blin
    apply R2.limit_fuse_ns rf rpos ns sjf valid
    have e : (R + Splits.sj v (n+1) + 1)/2 = S P := by rw [sje]; blin
    rw [e]; exact sn
  have gX : EnxLimit.Grid (v + 1 - R) (hmax v + (hmax v + hmax R)) :=
    gSub (gAdd (Splits.gridF hv (by omega)) (gOne _)) (Splits.gridF rf (by omega))
  obtain ⟨xw, ox, xval, xmem⟩ := FusibleNumber.Theorem6.digits_of_grid (hmax v + hmax R) (hmax v)
    (v + 1 - R) gX (by blin) (by blin)
  have xne : xw ≠ [] := by intro h; rw [h] at xval; simp at xval; blin
  have hRx : R = v + 1 - value xw := by blin
  have Xle : value xw ≤ bit (hmax v + (n+1)) := by blin
  have xJ : ∀ x ∈ xw, hmax v < x := fun x hx => (xmem x hx).1
  have nlR : ¬ FusibleNumber.Theorem6.Limit R := fun h => h.2.2 rs
  have zva : v + bit (hmax v) < a := by
    have h := za; change v + 2 * gapOf v < a at h; rwa [tg] at h
  obtain ⟨l,w,hl,vw,len,ea⟩ := sf_shortWord row.split.left
    (sf_splitSucc row.split sn (by blin)) (by blin) a7
  change 1 + 1 - value (l::w) = a at ea
  rcases sf_runDecomp hv v1 vlt with ⟨i, hz, hJi⟩ | ⟨hz, hJ4⟩
  · exact FusibleNumber.Theorem6.sf_branch2 hz hJi Jk sum' hRx ox xJ xne Xle nlR hl vw len ea zva b2
      row.split.right
  · exact FusibleNumber.Theorem6.sf_branch3 hz hJ4 Jk sum' hRx ox xJ xne Xle nlR hl vw len ea zva b2
      row.split.right

#print axioms strictStarMixedRows_proved
end
end FusibleNumber.TheoremC.HeightBridge
