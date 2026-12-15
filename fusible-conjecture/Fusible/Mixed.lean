module

public import Fusible.Bridges

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge
open GapA2 Cell EnxLimit
open FusibleNumber.Theorem6 hiding edge
noncomputable section

private theorem word_of_mixed {N : ℕ} {b : ℚ} (hb : IsFusible b)
    (lo : (N : ℚ) < b) (hi : b < (N : ℚ)+1) : ∃ k r, Valid (k :: r) ∧ Point N (k :: r) = b := by
  let M := hmax b
  have g₀ : EnxLimit.Grid ((N : ℚ)+1) M :=
    gAdd ⟨(N : ℤ) * 2^M, by push_cast; field_simp⟩ (gOne M)
  have g := gSub g₀ (Splits.gridF hb (show hmax b ≤ M from le_rfl))
  obtain ⟨w, ho, hv, hw⟩ := digits_of_grid M 0 ((N : ℚ)+1-b)
    (by simpa using g) (by linarith) (by norm_num; linarith)
  cases w with
  | nil => rw [value_nil] at hv; linarith
  | cons k r => exact ⟨k, r, ⟨⟨ho, fun i hi => (hw i hi).1⟩, by simp⟩,
      by unfold Point; rw [hv]; ring⟩

private theorem gap_eighth {v : ℚ} (hv : IsFusible v) (h : 1 ≤ v) : gapOf v ≤ 1/8 := by
  have hh : 2 ≤ hmax v := by
    by_contra! hh
    linarith [FusibleNumber.low_height (fusH_hmax hv) (by omega)]
  exact (bit_le (show 3 ≤ hmax v+1 by omega)).trans_eq (by norm_num)

private theorem cut_base_end {w : Word} (hw : Valid w) (hn : ¬ IsFusible (Point 2 w-1))
    (c : Cut 2 w) {v : ℚ} (hv : IsBase (Point 2 w) v) : Z v = Z c.W := by
  have ho := (List.pairwise_append.mp (c.split ▸ hw.1.1)).2.1
  have hl := cut_tail_two c hn
  cases ht : c.tail with
  | nil => simp [ht] at hl
  | cons t r =>
    have hr : r ≠ [] := by intro h; simp [ht,h] at hl
    obtain ⟨h, _, _, hz⟩ := predecessor_first_bit c ht ho hr
    rwa [base_unique hv h]

private theorem sub_one_eq (w : Word) : Point 2 w-1 = Point 1 w := by norm_num [Point] <;> ring

private theorem cut_length_two {P : ℚ} {k : ℕ} {r : Word} (hp : (2 : ℚ) < P)
    (ih : IH P) (hw : Valid (k::r)) (hn : ¬ IsFusible (Point 2 (k::r)-1))
    (c : Cut 2 (k::r)) : c.pre.length = k+1 := by
  have hf : k+2 < (k::r).length := by
    by_contra! h
    exact hn (by rw [sub_one_eq]; exact (level_one hw.1).1.mpr h)
  exact (repaired_theorem6.2.1 P 2 (by decide) (by exact_mod_cast hp) ih _ hw hn c
    (k+1) 0 (k::r) (Failure.leaf hf)).1

private theorem cut_pre_head {k : ℕ} {r : Word} (c : Cut 2 (k::r)) (hp : c.pre ≠ []) :
    ∃ s, c.pre = k::s := by
  cases hc : c.pre with
  | nil => exact (hp hc).elim
  | cons j s =>
    have h := c.split
    rw [hc] at h
    have hj : k = j := congrArg (fun w : Word => w.headD 0) h
    exact ⟨s, by rw [hj]⟩

private theorem win_lo {v q : ℚ} {n : ℕ} (iv : InIv v (S v) q n) :
    FusibleNumber.Theorem6.edge v n ≤ q := by
  have h := iv.2.2.2.2.1
  unfold FusibleNumber.Theorem6.edge
  rw [show S v - v = gapOf v by ring] at h
  exact h

private theorem win_hi {v q : ℚ} {n : ℕ} (iv : InIv v (S v) q n) :
    q < FusibleNumber.Theorem6.edge v (n+1) := by
  have h := iv.2.2.2.2.2
  unfold FusibleNumber.Theorem6.edge
  rw [show S v - v = gapOf v by ring] at h
  exact h

private theorem point_eq (N : ℕ) (w : Word) : Point N w = (N : ℚ) + 1 - value w := rfl

/-- Exact finite words and the two run cuts extracted from a mixed HIGH row. -/
structure MixedWords (P v a b : ℚ) where
  k : ℕ
  j : ℕ
  L : ℕ
  ur : Word
  br : Word
  ar : Word
  uValid : Valid (k :: ur)
  bValid : Valid (j :: br)
  aValid : Valid (L :: ar)
  uEq : Point 2 (k :: ur) = S P
  bEq : Point 2 (j :: br) = b
  aEq : Point 1 (L :: ar) = a
  uBelow : ¬ IsFusible (Point 2 (k :: ur)-1)
  bBelow : ¬ IsFusible (Point 2 (j :: br)-1)
  uc : Cut 2 (k :: ur)
  bc : Cut 2 (j :: br)
  uRank : uc.pre.length = k+1
  bRank : bc.pre.length = j+1
  uRun : Z uc.W = Z v
  bRun : Z bc.W = Z (base b)
  runOrder : Z bc.W ≤ Z uc.W
  kLo : 2 ≤ k
  jRange : j = k ∨ j+1 = k
  LLo : k ≤ L
  aCount : (L :: ar).length = L+2

private theorem mixed_words {P v a b : ℚ} {n : ℕ} (row : PairedHigh P v a b n)
    (vlo : 25/16 ≤ v) (vhi : v < 2) (a2 : a < 2) (b2 : 2 < b) (b3 : b < 3)
    (bP : b < P) (ih : IH P) : Nonempty (MixedWords P v a b) := by
  have sn : IsSucc (S P) := ⟨P,row.pred.1,rfl⟩
  have sf : IsFusible (S P) := (succ_eq row.pred.1).1
  have u3 : S P < 3 := by
    have h : S P < edge v (S v) (n+1) := row.window.2.2.2.2.2
    rw [edges] at h
    have sv : S v ≤ 2 := by
      by_contra! hh
      exact (succ_eq row.window.1).2 2 (integer_fusible 2) ⟨vhi,hh⟩
    linarith [div_pos (gapOf_pos v) (show (0 : ℚ) < 2^(n+1) by positivity)]
  have uLo : 5/2 < S P := by
    have h : edge v (S v) n ≤ S P := row.window.2.2.2.2.1
    rw [edges] at h
    have d := Splits.div_pow_le (A := gapOf v) (gapOf_pos v).le (Nat.zero_le n)
    simp at d
    dsimp only [S] at h
    linarith
  have a1 : 1 < a := by have h := row.high; dsimp only [Z] at h; linarith [gapOf_pos v]
  have b1 : 1 ≤ b := by linarith
  have bsn : IsSucc b := by
    by_contra h
    exact (R2.limit_fuse_ns row.split.right (by linarith) h row.split.left row.split.swap.valid)
      (row.split.swap.value.symm ▸ sn)
  have asn : IsSucc a := by
    by_contra h
    exact (R2.limit_fuse_ns row.split.left (by linarith) h row.split.right row.split.valid)
      (row.split.value.symm ▸ sn)
  obtain ⟨k, ur, hu, eu⟩ := word_of_mixed (N := 2) sf (by norm_num; linarith) (by norm_num; exact u3)
  obtain ⟨j, br, hb, eb⟩ := word_of_mixed (N := 2) row.split.right (by norm_num; exact b2) (by norm_num; exact b3)
  obtain ⟨L, ar, ha, ea⟩ := word_of_mixed (N := 1) row.split.left (by norm_num; exact a1) (by norm_num; exact a2)
  have ac : (L::ar).length = L+2 := by
    have h := (level_one ha.1).1.mp (ea.symm ▸ row.split.left)
    by_contra! he
    exact ((level_one ha.1).2.mpr (by omega)).2.2 (ea.symm ▸ asn)
  have nt {q : ℚ} (s : IsSucc q) : ¬ IsFusible (q-1) := by
    intro f
    exact (add_one_limit f).2.2 (by convert s using 1 <;> ring)
  have hun : ¬ IsFusible (Point 2 (k::ur)-1) := by rw [eu]; exact nt sn
  have hbn : ¬ IsFusible (Point 2 (j::br)-1) := by rw [eb]; exact nt bsn
  obtain ⟨cu⟩ := geometric_cut (N := 2) (by decide) hu.1 hu.2 hun
  obtain ⟨cb⟩ := geometric_cut (N := 2) (by decide) hb.1 hb.2 hbn
  have vbase : IsBase (S P) v := base_edges row.window.1
    (win_lo row.window) (win_hi row.window)
  have euZ : Z v = Z cu.W := cut_base_end hu hun cu (by rw [eu]; exact vbase)
  have ebZ := cut_base_end hb hbn cb (by rw [eb]; exact base_spec b1)
  have cr := cut_bounds hu.1 cu
  have dr := cut_bounds hb.1 cb
  rw [eu] at cr
  rw [eb] at dr
  have ub : b < S P := bP.trans (by dsimp only [S]; linarith [gapOf_pos P])
  have horder : Z cb.W ≤ Z cu.W := by
    rcases lt_trichotomy cb.W cu.W with h | h | h
    · exact (limit_above_run cb.runStart cu.runStart h).trans (by dsimp only [Z]; linarith [gapOf_pos cu.W])
    · rw [h]
    · exfalso; have h' := limit_above_run cu.runStart cb.runStart h; linarith
  have eaU : value (L::ar) ≤ value cu.pre := by
    have h := row.high
    rw [euZ, ← ea, point_eq] at h
    push_cast at h
    have e : value cu.pre = 2 - Z cu.W := cu.prefixValue
    linarith
  have eaUt : value (L::ar) < value (k::ur) := by
    rw [cu.split, value_append]
    linarith [value_pos cu.tailNonempty]
  have eq : 2*value (k::ur) = value (j::br) + value (L::ar) := by
    have h := row.split.value
    rw [← eu, ← eb, ← ea] at h
    simp only [point_eq] at h
    push_cast at h
    linarith
  have uu := head_bounds hu.1.1
  have bb := head_bounds hb.1.1
  have aa := head_bounds ha.1.1
  have k2 : 2 ≤ k := by
    by_contra! hh
    have kk : k = 1 := by have := hu.1.2 k (by simp); omega
    subst kk
    have le : Point 2 (1::ur) ≤ 5/2 := by
      rw [point_eq, value_cons]; push_cast
      have := value_nonneg ur
      norm_num [FusibleNumber.Theorem6.bit]; linarith
    exact absurd uLo (not_lt.mpr (eu ▸ le))
  have jle : j ≤ k := by
    by_contra! h
    have hbit := bit_le (show k+1 ≤ j by omega)
    rw [bit_succ] at hbit
    linarith
  have jge : k ≤ j+1 := by
    by_contra! h
    have hbit := bit_le (show j+2 ≤ k by omega)
    rw [show j+2=j+1+1 by omega, bit_succ, bit_succ] at hbit
    linarith [value_pos ha.2]
  have Lle : k ≤ L := by
    by_contra! h
    have hbit := bit_le (show L+1 ≤ k by omega)
    rw [bit_succ] at hbit
    linarith
  exact ⟨⟨k,j,L,ur,br,ar,hu,hb,ha,eu,eb,ea,hun,hbn,cu,cb,
    cut_length_two (b2.trans bP) ih hu hun cu, cut_length_two (b2.trans bP) ih hb hbn cb,
    euZ.symm,ebZ.symm,horder,k2,by omega,Lle,ac⟩⟩

private theorem split_attains_successor {q a b : ℚ} (s : Split q a b) (qs : IsSucc q)
    (a0 : 0 < a) : max (hmax a) (hmax b)+1 = hmax q := by
  obtain ⟨ha, hb⟩ := (Splits.fuse_lb s.left s.right s.valid s.value.symm).2
  have hp := SE1.hmax_pos s.left a0
  by_contra h
  have gg := gFuse (Splits.gridF s.left (m := hmax q-2) (by omega))
    (Splits.gridF s.right (m := hmax q-2) (by omega))
  rw [s.value, show hmax q-2+1=hmax q-1 by omega] at gg
  exact RunLow32.not_succ_of_grid (q := hmax q-1) (by omega) gg qs

/-- The mixed medial argument: the two edited children stay HIGH, and two positive
    grid differences, rather than mere descent, put their parent below P. -/
private theorem mixed_medial {P v a b x y c t : ℚ} {n : ℕ}
    (row : PairedHigh P v a b n) (vlo : 25/16 ≤ v) (ih : HeightIHFromOne P)
    (sa : Split a x y) (sb : Split b c t) (hxy : x < y) (hct : c < t)
    (hy : Z v ≤ y) (ht : Z v ≤ t) (yc : y < a) (tc : t < b)
    (legalC : |x-c| < 1) (legalQ : |y-t| < 1) : False := by
  let Q := (y+t+1)/2
  let C := (x+c+1)/2
  have sq : Split Q y t := ⟨sa.right,sb.right,legalQ,rfl⟩
  have qf : IsFusible Q := IsFusible.fuse _ _ sa.right sb.right legalQ
  have cf : IsFusible C := IsFusible.fuse _ _ sa.left sb.left legalC
  have val := row.split.value
  have eq : (Q+C+1)/2 = S P := by dsimp only [Q,C]; linarith [sa.value,sb.value]
  have out : |Q-C| < 1 := by
    have a := abs_lt.mp sa.valid
    have b := abs_lt.mp sb.valid
    rw [abs_lt]; dsimp only [Q,C]; constructor <;> linarith
  have vz : v < Z v := by dsimp only [Z]; linarith [gapOf_pos v]
  have q2 : 2 < Q := by dsimp only [Q]; linarith
  have qs : IsSucc Q := by
    by_contra ns
    exact (R2.limit_fuse_ns qf (by linarith) ns cf out)
      (eq.symm ▸ (show IsSucc (S P) from ⟨P,row.pred.1,rfl⟩))
  have hP : hmax (S P) = hmax P+1 := hmax_succ row.pred.1
  obtain ⟨ha,hb⟩ := (Splits.fuse_lb row.split.left row.split.right row.split.valid val.symm).2
  have hyh := (Splits.fuse_lb sa.left sa.right sa.valid sa.value.symm).2.2
  have hth := (Splits.fuse_lb sb.left sb.right sb.valid sb.value.symm).2.2
  have ga := gStep (Splits.gridF sa.right (m := hmax P) (by omega))
    (Splits.gridF row.split.left (by omega)) yc
  have gb := gStep (Splits.gridF sb.right (m := hmax P) (by omega))
    (Splits.gridF row.split.right (by omega)) tc
  rw [← Splits.two_gap] at ga gb
  have qP : Q < P := by
    have e : (a+b+1)/2 = P+gapOf P := val
    dsimp only [Q]; linarith [gapOf_pos P]
  have iv := strip_spec (show 1 ≤ Q by linarith)
  have bs := base_spec (show 1 ≤ Q by linarith)
  have bv := bs.2.2 1 R2.one_fus (by linarith)
  have hi : S P < edge v (S v) (n+1) := row.window.2.2.2.2.2
  rw [edges] at hi
  have hZu : S P < Z v + 1 := by
    dsimp only [S,Z] at hi ⊢
    linarith [gapOf_pos v, div_pos (gapOf_pos v) (show (0 : ℚ) < 2^(n+1) by positivity)]
  have hz : Z (base Q) ≤ Z v := by
    have h : base Q < Z v := by
      have : P < S P := by dsimp only [S]; linarith [gapOf_pos P]
      linarith [bs.2.1]
    exact le_of_not_gt (run_has_no_limit bs.1 (SE1.runlim_ns row.window.1) h)
  have smaller := (ih Q qf qP).2.1 _ _ _ bv iv
  rcases le_total y t with h | h
  · exact smaller _ _ sq h (hz.trans hy) (split_attains_successor sq qs (by linarith))
  · exact smaller _ _ sq.swap h (hz.trans ht) (split_attains_successor sq.swap qs (by linarith))

private theorem ordered_span {s : Word} {k : ℕ} (h : Ordered (k::s)) :
    k+s.length ≤ endBit (k::s) := by
  induction s generalizing k with
  | nil => simp
  | cons j s ih =>
    have hj : k < j := (List.pairwise_cons.mp h).1 j (by simp)
    have hl := ih (List.pairwise_cons.mp h).2
    change k+(j::s).length ≤ (k::j::s).getLastD 0
    rw [show (k::j::s).getLastD 0 = (j::s).getLastD 0 by simp]
    simp only [List.length_cons]
    exact (show k+(s.length+1) ≤ j+s.length by omega).trans hl

private theorem pre_head_value {k : ℕ} {r : Word} (c : Cut 2 (k::r)) (h : c.pre ≠ []) :
    bit k ≤ 2-Z c.W := by
  obtain ⟨s,hs⟩ := cut_pre_head c h
  have he := c.prefixValue
  rw [hs, value_cons] at he
  change bit k + value s = 2 - Z c.W at he
  linarith [value_nonneg s]

private theorem pre_two_value {k : ℕ} {r : Word} (hw : Valid (k::r))
    (c : Cut 2 (k::r)) (h : c.pre.length = k+1) (hk : 1 ≤ k)
    (hp : hmax c.W ≤ 2*k) : bit k + bit (k+1) ≤ 2-Z c.W := by
  obtain ⟨s,hs⟩ := cut_pre_head c (by intro he; rw [he] at h; simp at h)
  have hl : s.length = k := by rw [hs, List.length_cons] at h; omega
  cases s with
  | nil => simp at hl; omega
  | cons j t =>
    have ho := (List.pairwise_append.mp (c.split ▸ hw.1.1)).1
    rw [hs] at ho
    have hj := (List.pairwise_cons.mp ho).1 j (by simp)
    have span := ordered_span (List.pairwise_cons.mp ho).2
    have end_eq := c.last
    rw [hs] at end_eq
    have hlast : endBit (k::j::t) = endBit (j::t) := by simp [endBit]
    rw [hlast] at end_eq
    simp only [List.length_cons] at hl
    have hJ : j = k+1 := by omega
    have hval := c.prefixValue
    rw [hs, hJ, value_cons, value_cons] at hval
    change bit k + (bit (k+1) + value t) = 2 - Z c.W at hval
    linarith [value_nonneg t]

/-- Canonical right split, retaining the one-gap estimate used in A2-II. -/
private theorem mixed_right_frame {P b : ℚ} (bf : IsFusible b) (b2 : 2 < b) (bp : b < P)
    (ih : IH P) : ∃ c t, Split b c t ∧ 1 ≤ c ∧ c < Z (base b) ∧ c < t ∧ t < b ∧ b-t ≤ 1/8 := by
  have b1 : 1 ≤ b := by linarith
  have bs := base_spec b1
  have iv : InIv (base b) (S (base b)) b (idx b) := strip_spec b1
  have bv := bs.2.2 1 R2.one_fus (by linarith)
  let c := Splits.sj (base b) (idx b+1)
  let t := T b
  have he : c = Z (base b) - bit (hmax (base b)+1+idx b) := by
    dsimp only [c]; rw [sj_bit]; congr 2; omega
  have lo : FusibleNumber.Theorem6.edge (base b) (idx b) ≤ b := win_lo iv
  have hi : b < FusibleNumber.Theorem6.edge (base b) (idx b+1) := win_hi iv
  have f := window_fusion lo hi
  rw [← T_eq iv] at f
  have fv := (ih b bf bp _ _ _ iv).1
  have cf := (Splits.sj_fus bs.1 (idx b+1)).1
  have de := bit_le (show hmax (base b)+1 ≤ hmax (base b)+1+idx b by omega)
  change bit (hmax (base b)+1+idx b) ≤ gapOf (base b) at de
  have eLo : b ≥ c+1-gapOf (base b) := by
    rw [FusibleNumber.Theorem6.edge_eq] at lo
    change Z (base b)+1-gapOf (base b)-bit (hmax (base b)+1+idx b) ≤ b at lo
    linarith [he]
  have cp : 1 ≤ c := by rw [he]; dsimp only [Z]; linarith [gapOf_pos (base b)]
  have ct : c < t := by change c < T b; linarith [f.2, gap_eighth bs.1 bv]
  have tt := T_lt b1
  exact ⟨c,t,⟨cf,fv,f.1,f.2⟩,cp,by linarith [he,bit_pos (hmax (base b)+1+idx b)],ct,tt,
    by change b-T b ≤ 1/8; linarith [f.2,gap_eighth bs.1 bv]⟩

private theorem ordered_sub_one {s : Word} (h : Ordered s) (hp : ∀ i ∈ s, 1 ≤ i) :
    s.Pairwise (fun i j => i-1 < j-1) := by
  induction s with
  | nil => simp
  | cons i r ih =>
    obtain ⟨hi,hr⟩ := List.pairwise_cons.mp h
    exact List.pairwise_cons.mpr ⟨fun j hj => by have := hi j hj; have := hp i (by simp); omega,
      ih hr (fun j hj => hp j (by simp [hj]))⟩

/-- A2-II uses the second digit of the lower operand to make a smaller HIGH split. -/
theorem mixed_medial_digits {P v a b : ℚ} {n : ℕ} (row : PairedHigh P v a b n)
    (vlo : 25/16 ≤ v) (b2 : 2 < b) (bP : b < P) (ih : HeightIHFromOne P)
    (w : MixedWords P v a b)
    (geom : w.k+2 ≤ w.L ∨ (w.j+1 = w.k ∧ w.k+1 ≤ w.L ∧ hmax w.uc.W < w.L+w.k)) : False := by
  have hL : w.k+1 ≤ w.L := by rcases geom with h | ⟨_, h, _⟩ <;> omega
  have hjle : w.j ≤ w.k := by rcases w.jRange with h | h <;> omega
  cases har : w.ar with
  | nil => have h := w.aCount; simp [har] at h
  | cons d r =>
    have hv := w.aValid
    have hc := w.aCount
    have he := w.aEq
    rw [har] at hv hc he
    have hLd : w.L < d := (List.pairwise_cons.mp hv.1.1).1 d (by simp)
    have hfine : ∀ i ∈ r, d < i := (List.pairwise_cons.mp (List.pairwise_cons.mp hv.1.1).2).1
    let z : Word := (w.L::r).map (·-1)
    let x := 1-bit (d-1)
    let y := Point 1 z
    have hzValid : Valid z := by
      have ho : Ordered (w.L::r) := List.pairwise_cons.mpr
        ⟨fun i hi => hLd.trans (hfine i hi), (List.pairwise_cons.mp (List.pairwise_cons.mp hv.1.1).2).2⟩
      refine ⟨⟨List.pairwise_map.mpr (ordered_sub_one ho (fun i hi => ?_)), ?_⟩, by simp [z]⟩
      · rcases List.mem_cons.mp hi with rfl | hi
        · have := w.kLo; omega
        · have := hfine i hi; have := w.kLo; omega
      all_goals
        intro i hi
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
        rcases List.mem_cons.mp hj with rfl | hj
        · have := w.kLo; omega
        · have := hfine j hj; have := w.kLo; omega
    have hfY : IsFusible y := by
      apply (level_one hzValid.1).1.mpr
      change ((w.L-1) :: r.map (·-1)).length ≤ w.L-1+2
      simp only [List.length_cons, List.length_map] at hc ⊢
      omega
    have hfX : IsFusible x := by
      have f := (Splits.sj_fus IsFusible.zero (d-1)).1
      rw [sj_bit, hmax_zero, Nat.zero_add] at f
      change IsFusible (0+2*gapOf 0-bit (d-1)) at f
      rwa [SE1.one_eq] at f
    have hY := value_shift (w := w.L::r) (s := 1) (by
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · have := w.kLo; omega
      · have := hfine i hi; have := w.kLo; omega)
    change value z = (2:ℚ)^1*value (w.L::r) at hY
    have aE : a = 2-(bit w.L+bit d+value r) := by
      rw [Point, value_cons, value_cons] at he
      have hh : (↑(1:ℕ) : ℚ)+1 = 2 := by norm_num
      rw [hh] at he
      linarith
    have bitE : bit (d-1) = 2*bit d := by
      have h := bit_succ (d-1)
      rw [show d-1+1=d by omega] at h
      linarith
    have yE : y = 2-2*(bit w.L+value r) := by
      change (1+1-value z : ℚ) = _
      rw [hY, value_cons, pow_one]
      ring
    have xa : x < 1 := by dsimp only [x]; linarith [bit_pos (d-1)]
    have ay : y < a := by
      have hd := bit_lt hLd
      linarith [value_nonneg r]
    have splitE : (x+y+1)/2 = a := by dsimp only [x]; linarith
    have hyB : value z < bit (w.L-2) := by
      apply value_lt hzValid.1.1
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      rcases List.mem_cons.mp hj with rfl | hj
      · have := w.kLo; omega
      · have := hfine j hj; have := w.kLo; omega
    have hzBound : 2-y < bit w.j := by
      have e : 2-y = value z := by change 2-(1+1-value z) = _; ring
      rw [e]
      exact hyB.trans_le (bit_le (by rcases geom with h | ⟨h, _, _⟩ <;> omega))
    have wz : v < Z v := by dsimp only [Z]; linarith [gapOf_pos v]
    have up : bit w.k ≤ 2-Z v := w.uRun ▸ pre_head_value w.uc (by
      intro h; have e := w.uRank; rw [h] at e; simp at e)
    have yp : Z v ≤ y := by
      by_cases h : w.k+2 ≤ w.L
      · have e : 2-y = value z := by change 2-(1+1-value z) = _; ring
        have bb := hyB.trans_le (bit_le (show w.k ≤ w.L-2 by omega))
        linarith
      · have hEq : w.L = w.k+1 := by omega
        have pt : bit w.k + bit (w.k+1) ≤ 2-Z v := w.uRun ▸
          pre_two_value w.uValid w.uc w.uRank (by have := w.kLo; omega) (by omega)
        have res : value (r.map (·-1)) < bit (w.k+1) := by
          have ho := (List.pairwise_cons.mp hzValid.1.1).2
          apply value_lt ho
          intro i hi
          obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
          have := hfine j hj
          omega
        have e : 2-y = bit w.k + value (r.map (·-1)) := by
          change 2-(1+1-value z) = _
          change 2-(1+1-value ((w.L-1)::r.map (·-1))) = _
          rw [value_cons, show w.L-1=w.k by omega]
          ring
        linarith
    have xy : x < y := by linarith
    have al : |x-y| < 1 := by rw [abs_lt]; dsimp only [x]; constructor <;> linarith
    obtain ⟨c,t,sb,cp,cz,ct,tb,dt⟩ := mixed_right_frame row.split.right b2 bP
      (fun q f h => (ih q f h).1)
    have bp0 : bit w.j ≤ 2-Z (base b) := w.bRun ▸ pre_head_value w.bc (by
      intro h; have e := w.bRank; rw [h] at e; simp at e)
    have hb0 := head_bounds w.bValid.1.1
    have be : 3-b = value (w.j::w.br) := by
      have e := w.bEq
      rw [point_eq] at e
      push_cast at e
      linarith
    have tp : Z v ≤ t := by
      by_cases hj : w.j = 1
      · have hk : w.k = 2 := by have := w.kLo; rcases w.jRange with h | h <;> omega
        rw [hk] at up
        norm_num at up
        linarith
      · have bj : 2 ≤ w.j := by
          have h := w.bValid.1.2 w.j (by simp)
          omega
        have hz2 : Z v < 2 := w.uRun ▸ (show Z w.uc.W < 2 by exact_mod_cast w.uc.upper)
        have hbit := (head_bounds w.bValid.1.1).2.trans_le (show 2*bit w.j ≤ 1/2 by
          have h := bit_le bj
          rw [show bit 2=1/4 by norm_num] at h
          linarith)
        linarith
    have xc : |x-c| < 1 := by
      have hd : bit (d-1) < bit w.j := bit_lt (by omega)
      dsimp only [x] at xa ⊢
      rw [abs_lt]
      constructor <;> linarith
    have y2 : y < 2 := by
      have h := (point_bounds (N := 1) hzValid).2
      change Point 1 z < 2
      push_cast at h
      linarith
    have yt : |y-t| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    exact mixed_medial row vlo ih ⟨hfX,hfY,al,splitE⟩ sb xy ct yp tp ay tb xc yt


/-! ## The case split of `MixedDigitsRows`

`mixed_words` gives `u = S P = Point 2 (k::_)`, `b = Point 2 (j::_)`, `a = Point 1 (L::_)` with
`j ∈ {k-1, k}`, `k ≤ L`, and the run cuts of `u` and `b`. `mixed_medial_digits` (A2-II) closes `L ≥ k+2` for either `j`, and `L = k+1`, `j = k-1`,
`u_(k+1) ≤ 2k`. The four rows left are the digit rows (repaired), each restricted to what A2-II does not cover. -/

/-- B1, same run block. -/
def MixedSameBlock : Prop := ∀ P v a b n, PairedHigh P v a b n → ∀ w : MixedWords P v a b,
  25/16 ≤ v → v < 2 → a < 2 → 2 < b → b < 3 → b < P → HeightIHFromOne P →
  w.j = w.k → Z w.bc.W = Z w.uc.W → w.L ≤ w.k+1 → (Limit (S P) ∨ WalkDigits b (S P))

/-- Case B, `b_1 = u_1 = k`, `z_b < z_u`, `L_a ∈ {k, k+1}`. -/
def MixedCaseB : Prop := ∀ P v a b n, PairedHigh P v a b n → ∀ w : MixedWords P v a b,
  25/16 ≤ v → v < 2 → a < 2 → 2 < b → b < 3 → b < P → HeightIHFromOne P →
  w.j = w.k → Z w.bc.W < Z w.uc.W → w.L ≤ w.k+1 → (Limit (S P) ∨ WalkDigits b (S P))

/-- A1, `b_1 = k-1`, `L_a = k`. -/
def MixedA1 : Prop := ∀ P v a b n, PairedHigh P v a b n → ∀ w : MixedWords P v a b,
  25/16 ≤ v → v < 2 → a < 2 → 2 < b → b < 3 → b < P → HeightIHFromOne P →
  w.j+1 = w.k → w.L = w.k → (Limit (S P) ∨ WalkDigits b (S P))

/-- A2-I, `b_1 = k-1`, `L_a = k+1`, `u_(k+1) = h(W_u) ≥ 2k+1`. `L_a ≥ k+2` is closed by `mixed_medial_digits`. -/
def MixedA2I : Prop := ∀ P v a b n, PairedHigh P v a b n → ∀ w : MixedWords P v a b,
  25/16 ≤ v → v < 2 → a < 2 → 2 < b → b < 3 → b < P → HeightIHFromOne P →
  w.j+1 = w.k → w.L = w.k+1 → 2*w.k+1 ≤ hmax w.uc.W → (Limit (S P) ∨ WalkDigits b (S P))

theorem MixedDigitsRows_of_cases (sameBlock : MixedSameBlock) (caseB : MixedCaseB)
    (a1 : MixedA1) (a2i : MixedA2I) : MixedDigitsRows := by
  intro P v a b n row vlo vhi a2 b2 b3 bP ih
  obtain ⟨w⟩ := mixed_words row vlo vhi a2 b2 b3 bP (fun q f h => (ih q f h).1)
  by_cases geom : w.k+2 ≤ w.L ∨ (w.j+1 = w.k ∧ w.k+1 ≤ w.L ∧ hmax w.uc.W < w.L+w.k)
  · exact (mixed_medial_digits row vlo b2 bP ih w geom).elim
  have hL : w.L ≤ w.k+1 := by omega
  have hk := w.LLo
  rcases w.jRange with hj | hj
  · rcases lt_or_eq_of_le w.runOrder with hz | hz
    · exact caseB P v a b n row w vlo vhi a2 b2 b3 bP ih hj hz hL
    · exact sameBlock P v a b n row w vlo vhi a2 b2 b3 bP ih hj hz hL
  · by_cases hLk : w.L = w.k
    · exact a1 P v a b n row w vlo vhi a2 b2 b3 bP ih hj hLk
    · have hL1 : w.L = w.k+1 := by omega
      have hu : 2*w.k+1 ≤ hmax w.uc.W := by
        by_contra! h
        exact geom (Or.inr ⟨hj, by omega, by omega⟩)
      exact a2i P v a b n row w vlo vhi a2 b2 b3 bP ih hj hL1 hu

#print axioms mixed_medial_digits
#print axioms MixedDigitsRows_of_cases

end
end FusibleNumber.TheoremC.HeightBridge
