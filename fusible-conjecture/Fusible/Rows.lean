module

public import Fusible.Mixed
public import Fusible.Cert

@[expose] public section

/-! # The four mixed digit rows (Theorem 1 with the repairs)

Each row walks `u = S P` by block exits (`phaseA`/`phaseB`, Lemma 3(1)-(2)), compares the
result with `b` by the carry counts of Lemma 2 (`block_ineq`), and certifies a limit by the
repaired Theorem 6 (`cert_limit`). Same block (B1) needs no walk: the tails are strictly
block-dominated directly. -/

namespace FusibleNumber.TheoremC.HeightBridge
open GapA2 Cell EnxLimit
open FusibleNumber.Theorem6 hiding edge
noncomputable section

theorem split_values {P v a b : ℚ} {n : ℕ} (row : PairedHigh P v a b n) {k j L : ℕ}
    {ur br ar : Word} (eu : Point 2 (k :: ur) = S P) (eb : Point 2 (j :: br) = b)
    (ea : Point 1 (L :: ar) = a) :
    2 * value (k :: ur) = value (j :: br) + value (L :: ar) := by
  have h := row.split.value
  rw [← eu, ← eb, ← ea] at h
  simp only [Point] at h
  push_cast at h
  linarith

theorem split_high {P v a b : ℚ} {n : ℕ} (row : PairedHigh P v a b n) {L : ℕ} {ar U : Word}
    (uc : Cut 2 U) (uRun : Z uc.W = Z v) (ea : Point 1 (L :: ar) = a) :
    value (L :: ar) ≤ value uc.pre := by
  have h := row.high
  rw [← uRun, ← ea] at h
  have e : value uc.pre = 2 - Z uc.W := uc.prefixValue
  simp only [Point] at h
  push_cast at h
  linarith

theorem pre_take {N : ℕ} {U : Word} (c : Cut N U) : U.take c.pre.length = c.pre :=
  (congrArg (List.take c.pre.length) c.split).trans List.take_left

theorem shift_values {k j : ℕ} {ur br D : Word} (hjk : j + 1 = k)
    (heq : 2 * value (k :: ur) = value (j :: br) + value D) :
    value ur = value (br.map (· + 1)) + value (D.map (· + 1)) := by
  rw [value_map_succ, value_map_succ]
  rw [value_cons, value_cons] at heq
  have e := two_bit (a := k) (by omega)
  rw [show k - 1 = j by omega] at e
  linarith

theorem pos_map_succ (w : Word) : ∀ i ∈ w.map (· + 1), 0 < i := by
  intro i hi; obtain ⟨j, -, rfl⟩ := List.mem_map.mp hi; omega

theorem tail_valid {k : ℕ} {ur : Word} (h : Valid (k :: ur)) : Ordered ur ∧ ∀ i ∈ ur, 0 < i :=
  ⟨(List.pairwise_cons.mp h.1.1).2, fun i hi => h.1.2 i (by simp [hi])⟩

/-- The A rows after the walk: `b = (k-1) :: br`, the walked word is
    `(k-1) :: (ur.drop δf).map (· - τf)`, and Lemma 2(1) holds with offset `K`. -/
theorem a_rows_flat {k K δf τf : ℕ} {ur br : Word} (hbr : Ordered br)
    (hlen : ur.length ≤ br.length + K)
    (hidx : ∀ m, m + K < ur.length → m < br.length ∧ g br m + 1 ≤ g ur (m + K))
    (hδ : K ≤ δf) (hτ : τf ≤ δf) (hC : K ≤ δf - τf + 1) :
    Flat ((k - 1) :: br) ((k - 1) :: (ur.drop δf).map (· - τf)) := by
  refine ⟨by simp; omega, ?_⟩
  intro i hi
  cases i with
  | zero => simp
  | succ i =>
    simp only [List.length_cons, List.length_map, List.length_drop] at hi
    change g br i ≤ g ((ur.drop δf).map (· - τf)) i
    rw [g_map_sub, g_drop]
    have hm := hidx (δf + i - K) (by omega)
    rw [show δf + i - K + K = δf + i by omega] at hm
    have hs := get_spacing hbr i (δf + i - K - i) (by omega)
    rw [show i + (δf + i - K - i) = δf + i - K by omega] at hs
    omega

theorem walked_shape {k δf : ℕ} {ur : Word} :
    (k :: ur).drop (1 + δf) = ur.drop δf := by
  rw [show 1 + δf = δf + 1 by omega]; rfl

/-- Data shared by the A rows: Lemma 2(1) for `u = (k) ⊕ (b+1) ⊕ (d_a+1)` and the walk. -/
theorem a_rows_add {k j : ℕ} {ur br D : Word} (hjk : j + 1 = k) (hur : Ordered ur)
    (pur : ∀ i ∈ ur, 0 < i) (hbr : Ordered br) (hD : Ordered D)
    (heq : 2 * value (k :: ur) = value (j :: br) + value D) :
    ur.length ≤ br.length + D.length ∧
      ∀ m, m + D.length < ur.length → m < br.length ∧ g br m + 1 ≤ g ur (m + D.length) := by
  have hv := shift_values hjk heq
  have hadd := add_count hur (ordered_map_succ hbr) (ordered_map_succ hD) pur
    (pos_map_succ br) (pos_map_succ _) hv
  obtain ⟨hlen, hidx⟩ := cnt_to_idx (T0 := 0) (ordered_map_succ hbr) hur (fun T _ => hadd T)
  simp only [List.length_map] at hlen hidx
  refine ⟨hlen, fun m hm => ?_⟩
  obtain ⟨h1, h2⟩ := hidx m hm
  have h2' : 0 < g (br.map (· + 1)) m → g (br.map (· + 1)) m ≤ g ur (m + D.length) := h2
  rw [g_map_succ h1] at h2'
  exact ⟨h1, h2' (by omega)⟩

theorem u_head_run {k : ℕ} {ur : Word} (hU : Valid (k :: ur)) (uc : Cut 2 (k :: ur))
    (uRank : uc.pre.length = k + 1) :
    g (k :: ur) k = hmax uc.W ∧ (k :: ur).take (k + 1) = uc.pre ∧ 2 * k ≤ g (k :: ur) k := by
  have hpre := pre_take uc
  rw [uRank] at hpre
  have hl : k + 1 ≤ (k :: ur).length := by
    have := congrArg List.length uc.split; simp only [List.length_append] at this; omega
  have e1 : endBit uc.pre = g uc.pre k := by rw [endBit_get, uRank]; rfl
  have e2 : g uc.pre k = g (k :: ur) k := by rw [← hpre, g_take (by omega)]
  refine ⟨by rw [← e2, ← e1, uc.last], hpre, ?_⟩
  have := get_spacing hU.1.1 0 k (by omega)
  simp only [g] at this ⊢; simp at this; omega

/-- A2-I: `b_1 = k-1`, `L_a = k+1`, `h(W_u) ≥ 2k+1`. The strict length drop of Lemma 3(2) suffices. -/
theorem mixed_A2I_proved : MixedA2I := by
  intro P v a b n row w
  rcases w with ⟨k, j, L, ur, br, ar, hU, hB, hD, eu, eb, ea, hun, hbn, uc, bc, uRank, bRank,
    uRun, bRun, -, kLo, -, -, aCount⟩
  intro vlo vhi a2 b2 b3 bP ih hj hL hu
  left
  have ihP : IH P := fun q f h => (ih q f h).1
  have hP : (2 : ℚ) < P := b2.trans bP
  dsimp only at hj hL hu
  have heq := split_values row eu eb ea
  obtain ⟨hur, pur⟩ := tail_valid hU
  obtain ⟨hbr, pbr⟩ := tail_valid hB
  obtain ⟨hlen, hidx⟩ := a_rows_add hj hur pur hbr hD.1.1 heq
  rw [aCount, hL] at hlen hidx
  obtain ⟨hp0, -, -⟩ := u_head_run hU uc uRank
  have hBl := long_word hB rfl hbn
  simp only [List.length_cons] at hBl
  rcases phaseA hP ihP (k :: ur) kLo (k :: ur).length (k :: ur) 0 0 0 le_rfl hU rfl (by omega)
      le_rfl (by simp) with hlim | ⟨i, Yf, δf, τf, hw, hvf, hYf, hτf, h1, h2, -⟩
  · rw [eu] at hlim; exact hlim
  rw [hp0] at h1 h2
  rw [walked_shape] at hYf
  obtain rfl : j = k - 1 := by omega
  have hflat := a_rows_flat (k := k) (δf := δf) (τf := τf) hbr hlen hidx (by omega) hτf (by omega)
  rw [← hYf] at hflat
  have lim := cert_limit hP ihP hB hvf (by rw [eb]; exact row.split.right) (by rw [eb]; exact bP)
    hflat rfl (by rw [hYf]; rfl) (Or.inl (by rw [hYf]; simp; omega))
  rw [← eu]; exact hw.inverse_limit lim

/-- A1: `b_1 = k-1`, `L_a = k`. Tight length forces a rise at index 1, or else the
    lower operand contains the whole run `k..2k` plus one bit, against HIGH. -/
theorem mixed_A1_proved : MixedA1 := by
  intro P v a b n row w
  rcases w with ⟨k, j, L, ur, br, ar, hU, hB, hD, eu, eb, ea, hun, hbn, uc, bc, uRank, bRank,
    uRun, bRun, -, kLo, -, -, aCount⟩
  intro vlo vhi a2 b2 b3 bP ih hj hL
  left
  have ihP : IH P := fun q f h => (ih q f h).1
  have hP : (2 : ℚ) < P := b2.trans bP
  dsimp only at hj hL
  have heq := split_values row eu eb ea
  have hhigh := split_high row uc uRun ea
  obtain ⟨hur, pur⟩ := tail_valid hU
  obtain ⟨hbr, pbr⟩ := tail_valid hB
  obtain ⟨hlen, hidx⟩ := a_rows_add hj hur pur hbr hD.1.1 heq
  rw [aCount, hL] at hlen hidx
  obtain ⟨hp0, hpre, hp2⟩ := u_head_run hU uc uRank
  have hBl := long_word hB rfl hbn
  simp only [List.length_cons] at hBl
  rcases phaseA hP ihP (k :: ur) kLo (k :: ur).length (k :: ur) 0 0 0 le_rfl hU rfl (by omega)
      le_rfl (by simp) with hlim | ⟨i, Yf, δf, τf, hw, hvf, hYf, hτf, h1, h2, h3⟩
  · rw [eu] at hlim; exact hlim
  rw [walked_shape] at hYf
  obtain rfl : j = k - 1 := by omega
  have hflat := a_rows_flat (k := k) (δf := δf) (τf := τf) hbr hlen hidx (by omega) hτf (by omega)
  rw [← hYf] at hflat
  have hYlen : Yf.length = 1 + (ur.length - δf) := by rw [hYf]; simp; omega
  have strict : Yf.length < ((k - 1) :: br).length ∨
      ∃ i, i ≤ k - 1 + 1 ∧ i < Yf.length ∧ g ((k - 1) :: br) i < g Yf i := by
    by_cases hl : Yf.length < ((k - 1) :: br).length
    · exact Or.inl hl
    right
    have hle := hflat.1
    simp only [List.length_cons] at hl hle
    obtain ⟨ht1, ht2, ht3, ht4⟩ := h3 (by omega)
    have hUl : k + 3 < (k :: ur).length := by simp; omega
    have hg1 : g Yf 1 = g (k :: ur) (k + 3) - 1 := by
      rw [hYf, ht3, ht4]
      simp only [g, List.getElem?_cons_succ]
      rw [← g, g_map_sub, g_drop]; simp [g]
    have hsp := get_spacing hU.1.1 (k + 1) 2 (by omega)
    rw [show k + 1 + 2 = k + 3 by omega] at hsp
    refine ⟨1, by omega, by omega, ?_⟩
    by_contra hno
    push_neg at hno
    change g br 0 ≥ g Yf 1 at hno
    -- counts at 2k+1: the run k+1..2k+1 of ur came from the lower operand alone
    have hv := shift_values (show k - 1 + 1 = k by omega) heq
    have oA := ordered_map_succ hbr
    have oD := ordered_map_succ hD.1.1
    have cS : cnt ur (2 * k + 1) = k + 1 := by
      apply cnt_eq_of_between hur (i := k) (by simp at hUl; omega)
      · have : g ur k = g (k :: ur) (k + 1) := by simp [g]
        omega
      · intro _
        have : g ur (k + 1) = g (k :: ur) (k + 2) := by simp [g]
        have hs2 := get_spacing hU.1.1 (k + 1) 1 (by omega)
        rw [show k + 1 + 1 = k + 2 by omega] at hs2
        omega
    have cA : cnt (br.map (· + 1)) (2 * k + 1) = 0 := by
      have hb0 : 0 < br.length := by simp at hBl; omega
      have := cnt_le_idx oA (i := 0) (by simpa using hb0)
        (by show 2 * k + 1 < g (br.map (· + 1)) 0; rw [g_map_succ hb0]; omega)
      omega
    have top := top_block hur oA oD pur (pos_map_succ br) (pos_map_succ _) hv (2 * k + 1)
    have bot := block_to_top hur oA oD hv (2 * k + 1)
    have cc := (carry_one_le hur oA oD hv (2 * k + 1)).1
    simp only [List.length_map] at bot
    rw [aCount] at bot
    rw [cS, cA] at top bot
    have cD : cnt (L :: ar) (2 * k) = k + 1 := by
      have := cnt_map_succ (L :: ar) (2 * k); omega
    have gt := value_gt_of_cnt hD.1.1 hD.1.2 (p := 2 * k) (c := k + 1) (by omega)
      (by rw [aCount]; omega)
    have rv := run_value (x := k) (n := k + 1) (by omega) (by omega)
    rw [← hpre, ht1] at hhigh
    rw [show 2 * k - (k + 1) = k - 1 by omega] at gt
    rw [show k + (k + 1) - 1 = 2 * k by omega] at rv
    linarith
  have lim := cert_limit hP ihP hB hvf (by rw [eb]; exact row.split.right) (by rw [eb]; exact bP)
    hflat rfl (by rw [hYf]; rfl) strict
  rw [← eu]; exact hw.inverse_limit lim

/-- B1, same run block (repaired at 
    and its "complete local comparison"). The lower operand is the common prefix minus its last bit
    plus two finer bits; a forced carry at `p+1` makes `u`'s tail dominate `b`'s tail shifted by one,
    which is already a strict block comparison. -/
theorem mixed_same_block_proved : MixedSameBlock := by
  intro P v a b n row w
  rcases w with ⟨k, j, L, ur, br, ar, hU, hB, hD, eu, eb, ea, hun, hbn, uc, bc, uRank, bRank,
    uRun, bRun, -, kLo, -, LLo, aCount⟩
  intro vlo vhi a2 b2 b3 bP ih hj hz hL
  dsimp only at hj hz hL
  left
  have ihP : IH P := fun q f h => (ih q f h).1
  have hP : (2 : ℚ) < P := b2.trans bP
  have heq := split_values row eu eb ea
  have hhigh := split_high row uc uRun ea
  obtain ⟨hpre, hW⟩ := cut_common hB.1 hU.1 hz
  -- words: u = pre ++ xt, b = pre ++ yt
  have hUs := uc.split
  have hBs : j :: br = uc.pre ++ bc.tail := by rw [← hpre]; exact bc.split
  have hpo : Ordered uc.pre := (List.pairwise_append.mp (hUs ▸ hU.1.1)).1
  have hxo : Ordered uc.tail := (List.pairwise_append.mp (hUs ▸ hU.1.1)).2.1
  have hyo : Ordered bc.tail := (List.pairwise_append.mp (hBs ▸ hB.1.1)).2.1
  have hxf : ∀ i ∈ uc.tail, hmax uc.W < i := uc.tailFine
  have hyf : ∀ i ∈ bc.tail, hmax uc.W < i := by rw [← hW]; exact bc.tailFine
  have vU : value (k :: ur) = value uc.pre + value uc.tail := by
    have := congrArg value hUs; rwa [value_append] at this
  have vB : value (j :: br) = value uc.pre + value bc.tail := by
    have := congrArg value hBs; rwa [value_append] at this
  have vyt := value_lt hyo hyf
  have vxt0 := value_nonneg uc.tail
  -- strict HIGH: the lower operand is not the prefix itself
  have hDne : value (L :: ar) < value uc.pre := by
    rcases lt_or_eq_of_le hhigh with h | h
    · exact h
    · exfalso
      have := congrArg List.length (value_injective hD.1.1 hpo h)
      rw [aCount, uRank] at this; omega
  -- pre = Q ++ [p]
  have hpl : uc.pre.length = k + 1 := uRank
  have hlast : g uc.pre k = hmax uc.W := by
    rw [← uc.last, endBit_get, hpl]; rfl
  have hQ : uc.pre = uc.pre.take k ++ [hmax uc.W] := by
    rw [← hlast, ← drop_eq_singleton hpl, List.take_append_drop]
  have vpre : value uc.pre = value (uc.pre.take k) + bit (hmax uc.W) := by
    conv_lhs => rw [hQ]
    rw [value_append]; simp [value_cons, value_nil]
  have hQo := ordered_take hpo k
  have hQle : ∀ i ∈ uc.pre.take k, i ≤ hmax uc.W :=
    fun i hi => uc.prefixGrid i (List.mem_of_mem_take hi)
  obtain ⟨D2, hDeq, hD2⟩ := prefix_of_value hQo hD.1.1 hQle (by linarith) (by linarith)
  -- the lead of the lower operand is k, so it has exactly two extra bits
  have hk0 : g uc.pre 0 = k := by
    have h2 : g (k :: ur) 0 = g (uc.pre ++ uc.tail) 0 := by rw [← hUs]
    rw [get_append_left (by omega)] at h2
    have h3 : g (k :: ur) 0 = k := by simp [g]
    omega
  have hLk : L = k := by
    have h1 : g (L :: ar) 0 = L := by simp [g]
    rw [hDeq, get_append_left (by simp; omega), g_take (by omega), hk0] at h1
    omega
  have hD2l : D2.length = 2 := by
    have := congrArg List.length hDeq
    simp only [List.length_append, List.length_take] at this
    rw [aCount] at this; omega
  have vD : value (L :: ar) = value (uc.pre.take k) + value D2 := by rw [hDeq, value_append]
  have hD2o : Ordered D2 := (List.pairwise_append.mp (hDeq ▸ hD.1.1)).2.1
  have vD2 := value_lt hD2o hD2
  -- the tail of u starts at p+2 or later
  have hxne := uc.tailNonempty
  obtain ⟨x0, xs, hxt⟩ : ∃ x0 xs, uc.tail = x0 :: xs := by
    cases h : uc.tail with
    | nil => exact (hxne h).elim
    | cons x0 xs => exact ⟨x0, xs, rfl⟩
  have hx0 : hmax uc.W + 2 ≤ x0 := by
    by_contra hc
    have h1 : x0 = hmax uc.W + 1 := by have := hxf x0 (by simp [hxt]); omega
    have h2 := mem_le_value (show x0 ∈ uc.tail by simp [hxt])
    rw [h1, bit_succ] at h2
    linarith
  have hxS : ∀ i ∈ uc.tail, hmax uc.W + 1 < i := by
    intro i hi
    rw [hxt] at hi hxo
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · have := (List.pairwise_cons.mp hxo).1 i hi; omega
  -- the forced-carry instance
  set p := hmax uc.W with hp
  have oS : Ordered ((p + 1) :: uc.tail) := List.pairwise_cons.mpr ⟨hxS, hxo⟩
  have oA := ordered_map_succ hyo
  have oD := ordered_map_succ hD2o
  have hvS : value ((p + 1) :: uc.tail) = value (bc.tail.map (· + 1)) + value (D2.map (· + 1)) := by
    rw [value_cons, value_map_succ, value_map_succ, bit_succ]
    linarith
  have pS : ∀ i ∈ (p + 1) :: uc.tail, 0 < i := by
    intro i hi; rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · have := hxS i hi; omega
  have cS : cnt ((p + 1) :: uc.tail) (p + 1) = 1 := by
    rw [cnt_cons, if_pos le_rfl, cnt_none hxS]
  have cA : cnt (bc.tail.map (· + 1)) (p + 1) = 0 :=
    cnt_none (fun i hi => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hi; have := hyf y hy; omega)
  have cD : cnt (D2.map (· + 1)) (p + 1) = 0 :=
    cnt_none (fun i hi => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hi; have := hD2 y hy; omega)
  have top := top_block oS oA oD pS (pos_map_succ _) (pos_map_succ _) hvS (p + 1)
  rw [cS, cA, cD] at top
  have c1 := (carry_one_le oS oA oD hvS (p + 1)).1
  have hcnt : ∀ T, cnt uc.tail T ≤ cnt (bc.tail.map (· + 1)) T + 0 := by
    intro T
    rcases Nat.lt_or_ge (p + 1) T with hT | hT
    · have hb := block_ineq oS oA oD hvS hT
      rw [cS, cA, cD] at hb
      obtain ⟨c2, c3⟩ := carry_one_le oS oA oD hvS T
      have := cnt_le_length (D2.map (· + 1)) T
      simp only [List.length_map] at this
      rw [cnt_cons, if_pos (by omega)] at hb
      rcases Nat.lt_or_ge (carry ((p + 1) :: uc.tail) (bc.tail.map (· + 1)) (D2.map (· + 1)) T) 1
        with h | h
      · omega
      · have := (c3 (by omega)).2; simp only [List.length_map] at this; omega
    · rw [cnt_none (fun i hi => by have := hxS i hi; omega)]; omega
  obtain ⟨hlen, hidx⟩ := cnt_to_idx (T0 := 0) oA hxo (fun T _ => hcnt T)
  simp only [List.length_map, Nat.add_zero] at hlen hidx
  have hflat : Flat bc.tail uc.tail := by
    refine ⟨hlen, fun i hi => ?_⟩
    obtain ⟨h1, h2⟩ := hidx i hi
    have h2' : 0 < g (bc.tail.map (· + 1)) i → g (bc.tail.map (· + 1)) i ≤ g uc.tail i := h2
    rw [g_map_succ h1] at h2'
    have := h2' (by omega)
    change g bc.tail i ≤ g uc.tail i; omega
  have hstrict : BlockStrict bc uc := by
    refine ⟨⟨hz.le, hflat⟩, Or.inr ⟨hflat, Or.inr ?_⟩⟩
    rw [startBit_eq_g, startBit_eq_g]
    have h0 : 0 < uc.tail.length := by rw [hxt]; simp
    obtain ⟨h1, h2⟩ := hidx 0 h0
    have h2' : 0 < g (bc.tail.map (· + 1)) 0 → g (bc.tail.map (· + 1)) 0 ≤ g uc.tail 0 := h2
    rw [g_map_succ h1] at h2'
    have := h2' (by omega)
    omega
  obtain ⟨-, -, dom, -⟩ := repaired_theorem6.2.2 P 2 (by decide) (by exact_mod_cast hP) ihP
  have lim := (dom.2 (j :: br) (k :: ur) hB hU (by rw [eb]; exact bP)
    (by rw [eb]; exact row.split.right) hbn hun bc uc).2 hstrict
  rw [← eu]; exact lim

/-- Case B after the walk: `b` agrees with `u` before `j0`, sits below `u` at `j0`, and
    Lemma 2 gives `u_(i+E) ≥ b_i + 1` from `j0` on. The walked word is flat-dominated by `b`. -/
theorem b_rows_flat {U B : Word} {j0 E δf τf : ℕ} (hBo : Ordered B) (hj0B : j0 < B.length)
    (hj0U : j0 < U.length) (htake : U.take j0 = B.take j0) (hlt : g B j0 < g U j0)
    (hlen : U.length ≤ B.length + E)
    (hidx : ∀ i, j0 ≤ i → i + E < U.length → i < B.length ∧ g B i + 1 ≤ g U (i + E))
    (hδ : E ≤ δf) (hτ : τf ≤ δf) (hC : E ≤ δf - τf + 1) :
    Flat B (U.take j0 ++ (g U j0 - 1) :: (U.drop (j0 + 1 + δf)).map (· - τf)) := by
  have ltk : (U.take j0).length = j0 := by simp; omega
  refine ⟨by simp; omega, ?_⟩
  intro i hi
  change g B i ≤ g (U.take j0 ++ (g U j0 - 1) :: (U.drop (j0 + 1 + δf)).map (· - τf)) i
  rcases Nat.lt_or_ge i j0 with h | h
  · rw [get_append_left (by omega), g_take h]
    have := congrArg (fun w => g w i) htake
    rw [g_take h, g_take h] at this
    omega
  · rw [get_append_right (by omega), ltk]
    rcases Nat.eq_or_lt_of_le h with h' | h'
    · subst h'
      rw [Nat.sub_self]
      show g B j0 ≤ g U j0 - 1
      omega
    · have e : g ((g U j0 - 1) :: (U.drop (j0 + 1 + δf)).map (· - τf)) (i - j0) =
          g U (i + δf) - τf := by
        rw [show i - j0 = (i - j0 - 1) + 1 by omega]
        simp only [g, List.getElem?_cons_succ]
        rw [← g, g_map_sub, g_drop]
        congr 2; omega
      rw [e]
      simp only [List.length_append, List.length_cons, List.length_map, List.length_drop, ltk] at hi
      have hm := hidx (i + δf - E) (by omega) (by omega)
      rw [show i + δf - E + E = i + δf by omega] at hm
      have hs := g_mono hBo (show i ≤ i + δf - E by omega) hm.1
      have hs2 := get_spacing hBo i (i + δf - E - i) (by omega)
      rw [show i + (i + δf - E - i) = i + δf - E by omega] at hs2
      omega

theorem run_tail_value {U : Word} {k j0 p : ℕ} (hj : j0 ≤ k) (hl : k + 1 ≤ U.length)
    (t3 : U.take (k + 1) = U.take j0 ++ run (g U j0) (k + 1 - j0)) (hp : g U k = p)
    (hx : 1 ≤ g U j0) :
    value (U.take (k + 1)) = value (U.take j0) + (bit (p - (k + 1 - j0)) - bit p) := by
  have ltj : (U.take j0).length = j0 := by simp; omega
  have e : g (U.take (k + 1)) k = g (U.take j0 ++ run (g U j0) (k + 1 - j0)) k := by rw [t3]
  rw [g_take (by omega), get_append_right (by rw [ltj]; omega), ltj, run_get (by omega)] at e
  have rv := run_value (x := g U j0) (n := k + 1 - j0) hx (by omega)
  have e1 : bit (g U j0 + (k + 1 - j0) - 1) = bit p := by congr 1; omega
  have e2 : bit (g U j0 - 1) = bit (p - (k + 1 - j0)) := by congr 1; omega
  rw [t3, value_append]; linarith

set_option maxHeartbeats 4000000 in
/-- Case B (repaired). -/
theorem caseB_core {P : ℚ} (hP : (2 : ℚ) < P) (ihP : IH P) {U B D : Word} {k L : ℕ}
    (hU : Valid U) (hB : Valid B) (hD : Valid D)
    (hUh : U.head? = some k) (hBh : B.head? = some k) (hDh : D.head? = some L)
    (hk : 2 ≤ k) (hLk : k ≤ L) (hL1 : L ≤ k + 1) (hDl : D.length = L + 2)
    (heq : 2 * value U = value B + value D)
    (uc : Cut 2 U) (bc : Cut 2 B) (uRank : uc.pre.length = k + 1) (bRank : bc.pre.length = k + 1)
    (vpu : value uc.pre = 2 - Z uc.W) (vpb : value bc.pre = 2 - Z bc.W)
    (hz : Z bc.W < Z uc.W) (hhigh : value D ≤ value uc.pre)
    (hbf : IsFusible (Point 2 B)) (hbP : Point 2 B < P)
    (hbn : ¬ IsFusible (Point 2 B - 1)) (hun : ¬ IsFusible (Point 2 U - 1)) :
    Limit (Point 2 U) := by
  have hUo := hU.1.1
  have hBo := hB.1.1
  have hDo := hD.1.1
  have hpU : U.take (k + 1) = uc.pre := by rw [← uRank]; exact pre_take uc
  have hpB : B.take (k + 1) = bc.pre := by rw [← bRank]; exact pre_take bc
  have hUl := long_word hU hUh hun
  have hBl := long_word hB hBh hbn
  -- the first index where the two run prefixes differ
  obtain ⟨j0, hj0, htk, hlt⟩ := first_diff bc.pre uc.pre (hpB ▸ ordered_take hBo _)
    (hpU ▸ ordered_take hUo _) (by rw [bRank, uRank]) (by linarith)
  rw [bRank] at hj0
  have htake : U.take j0 = B.take j0 := by
    have e : ∀ w : Word, w.take j0 = (w.take (k + 1)).take j0 := fun w => by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [e U, e B, hpU, hpB, htk]
  rw [← hpB, ← hpU, g_take hj0, g_take hj0] at hlt
  have hTake : ∀ i, i < j0 → g U i = g B i := by
    intro i hi
    have := congrArg (fun w => g w i) htake
    rwa [g_take hi, g_take hi] at this
  have hj1 : 1 ≤ j0 := by
    by_contra h
    have h0 : j0 = 0 := by omega
    subst h0
    rw [head_g hUh, head_g hBh] at hlt; omega
  obtain ⟨gg, hgg⟩ : ∃ gg, gg = g U (j0 - 1) := ⟨_, rfl⟩
  have hBgg : g B (j0 - 1) = gg := by rw [hgg, hTake _ (by omega)]
  have hBj0 : gg < g B j0 := by
    have := get_spacing hBo (j0 - 1) 1 (by omega)
    rw [show j0 - 1 + 1 = j0 by omega] at this; omega
  have hgap : g U (j0 - 1) + 2 ≤ g U j0 := by omega
  have hkgg : k ≤ gg := by
    have := g_mono hUo (Nat.zero_le (j0 - 1)) (by omega)
    rw [head_g hUh] at this; omega
  -- the common prefix of the three words
  have hQ'B : B.take (j0 - 1) = U.take (j0 - 1) := by
    have e : ∀ w : Word, w.take (j0 - 1) = (w.take j0).take (j0 - 1) := fun w => by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [e B, e U, htake]
  have hUj0 : U.take j0 = U.take (j0 - 1) ++ [gg] := by
    rw [hgg]
    conv_lhs => rw [show j0 = j0 - 1 + 1 by omega]
    exact take_succ_g (by omega)
  have vU := value_take_drop U (j0 - 1)
  have vB : value B = value (U.take (j0 - 1)) + value (B.drop (j0 - 1)) := by
    rw [← hQ'B]; exact value_take_drop B (j0 - 1)
  have vUj := value_take_drop U j0
  have vBj : value B = value (U.take j0) + value (B.drop j0) := by
    rw [htake]; exact value_take_drop B j0
  have vQj : value (U.take j0) = value (U.take (j0 - 1)) + bit gg := by
    rw [hUj0, value_append]; simp [value_cons, value_nil]
  have vBd : value (B.drop j0) < bit gg :=
    value_lt (ordered_drop hBo j0) (fun i hi => lt_of_lt_of_le hBj0 (drop_ge hBo (by omega) i hi))
  have vUd0 := value_nonneg (U.drop j0)
  have vUd1 : value (U.drop (j0 - 1)) < bit (gg - 1) :=
    value_lt (ordered_drop hUo _) (fun i hi => by
      have := drop_ge hUo (show j0 - 1 < U.length by omega) i hi; rw [← hgg] at this; omega)
  have vpreU : value uc.pre ≤ value U := by
    rw [← hpU]; have := value_take_drop U (k + 1); linarith [value_nonneg (U.drop (k + 1))]
  obtain ⟨D2, hDeq, hD2⟩ := prefix_of_value (Q := U.take (j0 - 1)) (D := D) (h := gg - 1)
    (ordered_take hUo _) hDo
    (fun i hi => by have := take_lt hUo (show j0 - 1 < U.length by omega) i hi; rw [← hgg] at this; omega)
    (by linarith) (by linarith)
  have hD2o : Ordered D2 := (List.pairwise_append.mp (hDeq ▸ hDo)).2.1
  have hD2l : D2.length = L + 2 - (j0 - 1) := by
    have := congrArg List.length hDeq
    simp only [List.length_append, List.length_take] at this; omega
  have hD2ge : ∀ i ∈ D2, gg ≤ i := fun i hi => by have := hD2 i hi; omega
  have vD : value D = value (U.take (j0 - 1)) + value D2 := by rw [hDeq, value_append]
  have hβ : L = k + 1 → j0 = 1 := by
    intro hL
    by_contra hne
    have h1 : g D 0 = L := head_g hDh
    rw [hDeq, get_append_left (by simp <;> omega), g_take (by omega), head_g hUh] at h1
    omega
  -- the counting instance on the suffixes from index j0-1
  have oS := ordered_drop hUo (j0 - 1)
  have oA := ordered_map_succ (ordered_drop hBo (j0 - 1))
  have oD := ordered_map_succ hD2o
  have hvS : value (U.drop (j0 - 1)) =
      value ((B.drop (j0 - 1)).map (· + 1)) + value (D2.map (· + 1)) := by
    rw [value_map_succ, value_map_succ]; linarith
  have pS : ∀ i ∈ U.drop (j0 - 1), 0 < i := fun i hi => hU.1.2 i (List.mem_of_mem_drop hi)
  have lenS : (U.drop (j0 - 1)).length = U.length - (j0 - 1) := by simp
  have lenA : ((B.drop (j0 - 1)).map (· + 1)).length = B.length - (j0 - 1) := by simp
  have lenD : (D2.map (· + 1)).length = L + 2 - (j0 - 1) := by simp [hD2l]
  have gS : ∀ i, g (U.drop (j0 - 1)) i = g U (j0 - 1 + i) := fun i => g_drop U _ i
  have gA : ∀ i, j0 - 1 + i < B.length →
      g ((B.drop (j0 - 1)).map (· + 1)) i = g B (j0 - 1 + i) + 1 := by
    intro i hi
    rw [g_map_succ (by simp <;> omega), g_drop]
  have Age : ∀ i ∈ (B.drop (j0 - 1)).map (· + 1), gg + 1 ≤ i := by
    intro i hi
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hi
    have := drop_ge hBo (show j0 - 1 < B.length by omega) y hy; omega
  have Dge : ∀ i ∈ D2.map (· + 1), gg + 1 ≤ i := by
    intro i hi
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hi
    have := hD2ge y hy; omega
  have gS0 : g (U.drop (j0 - 1)) 0 = gg := by rw [gS, show j0 - 1 + 0 = j0 - 1 from rfl, hgg]
  have gS1 : g (U.drop (j0 - 1)) 1 = g U j0 := by rw [gS, show j0 - 1 + 1 = j0 by omega]
  have gS2 : g (U.drop (j0 - 1)) 2 = g U (j0 + 1) := by rw [gS, show j0 - 1 + 2 = j0 + 1 by omega]
  have gA0 : g ((B.drop (j0 - 1)).map (· + 1)) 0 = gg + 1 := by
    rw [gA 0 (by omega), show j0 - 1 + 0 = j0 - 1 from rfl, hBgg]
  have gA1 : g ((B.drop (j0 - 1)).map (· + 1)) 1 = g B j0 + 1 := by
    rw [gA 1 (by omega), show j0 - 1 + 1 = j0 by omega]
  have gA2 : j0 + 1 < B.length → g ((B.drop (j0 - 1)).map (· + 1)) 2 = g B (j0 + 1) + 1 := by
    intro h; rw [gA 2 (by omega), show j0 - 1 + 2 = j0 + 1 by omega]
  have cS0 : cnt (U.drop (j0 - 1)) gg = 1 :=
    cnt_eq_of_between oS (i := 0) (by rw [lenS]; omega) (by rw [gS0]) (fun _ => by rw [gS1]; omega)
  have cA0 : cnt ((B.drop (j0 - 1)).map (· + 1)) gg = 0 :=
    cnt_none (fun i hi => by have := Age i hi; omega)
  have cD0 : cnt (D2.map (· + 1)) gg = 0 :=
    cnt_none (fun i hi => by have := Dge i hi; omega)
  have top := top_block oS oA oD pS (pos_map_succ _) (pos_map_succ _) hvS gg
  have cc0 := (carry_one_le oS oA oD hvS gg).1
  rw [cS0, cA0, cD0] at top
  have cA1 : cnt ((B.drop (j0 - 1)).map (· + 1)) (gg + 1) = 1 :=
    cnt_eq_of_between oA (i := 0) (by rw [lenA]; omega) (by rw [gA0])
      (fun _ => by rw [gA1]; omega)
  have m1 := cnt_mono (U.drop (j0 - 1)) (show gg ≤ gg + 1 by omega)
  rw [cS0] at m1
  -- Lemma 2 for Case B: offset E = k + 2 - j0 above gg
  have hbound : ∀ T, gg + 1 ≤ T →
      cnt (U.drop (j0 - 1)) T ≤ cnt ((B.drop (j0 - 1)).map (· + 1)) T + (k + 2 - j0) := by
    intro T hT
    rcases Nat.eq_or_lt_of_le hL1 with hL | hL
    · -- L = k+1, so j0 = 1: the forced carries at gg and gg+1 cost two positions
      have hj := hβ hL
      have hD2D : D2 = D := by
        rw [hDeq, show j0 - 1 = 0 by omega, List.take_zero, List.nil_append]
      have hgk : gg = k := by rw [hgg, show j0 - 1 = 0 by omega, head_g hUh]
      have cD1 : cnt (D2.map (· + 1)) (gg + 1) = 0 := by
        apply cnt_none
        intro i hi
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hi
        rw [hD2D] at hy
        have := drop_ge hDo (n := 0) (by omega) y (by simpa using hy)
        rw [head_g hDh] at this
        omega
      have b1 := block_ineq oS oA oD hvS (show gg < gg + 1 by omega)
      rw [cS0, cA0, cD0, cA1, cD1] at b1
      have cc1 := (carry_one_le oS oA oD hvS (gg + 1)).1
      rcases Nat.eq_or_lt_of_le hT with hT' | hT'
      · subst hT'; omega
      · have b2 := block_ineq oS oA oD hvS hT'
        rw [cA1, cD1] at b2
        obtain ⟨c2, c3⟩ := carry_one_le oS oA oD hvS T
        have := cnt_le_length (D2.map (· + 1)) T
        rw [lenD] at this
        rcases Nat.lt_or_ge (carry (U.drop (j0 - 1)) ((B.drop (j0 - 1)).map (· + 1))
            (D2.map (· + 1)) T) 1 with h | h
        · omega
        · have := (c3 (by omega)).2; rw [lenD] at this; omega
    · -- L = k
      have b2 := block_ineq oS oA oD hvS (show gg < T by omega)
      rw [cS0, cA0, cD0] at b2
      obtain ⟨c2, c3⟩ := carry_one_le oS oA oD hvS T
      have := cnt_le_length (D2.map (· + 1)) T
      rw [lenD] at this
      rcases Nat.lt_or_ge (carry (U.drop (j0 - 1)) ((B.drop (j0 - 1)).map (· + 1))
          (D2.map (· + 1)) T) 1 with h | h
      · omega
      · have := (c3 (by omega)).2; rw [lenD] at this; omega
  obtain ⟨hlenS, hidxS⟩ := cnt_to_idx (T0 := gg + 1) oA oS hbound
  rw [lenS, lenA] at hlenS
  have hlenUB : U.length ≤ B.length + (k + 2 - j0) := by omega
  have hidxUB : ∀ i, j0 ≤ i → i + (k + 2 - j0) < U.length →
      i < B.length ∧ g B i + 1 ≤ g U (i + (k + 2 - j0)) := by
    intro i hi hiU
    obtain ⟨h1, h2⟩ := hidxS (i - (j0 - 1)) (by rw [lenS]; omega)
    rw [lenA] at h1
    have h2' : gg + 1 < g ((B.drop (j0 - 1)).map (· + 1)) (i - (j0 - 1)) →
        g ((B.drop (j0 - 1)).map (· + 1)) (i - (j0 - 1)) ≤
          g (U.drop (j0 - 1)) (i - (j0 - 1) + (k + 2 - j0)) := h2
    rw [gA _ (by omega), gS, show j0 - 1 + (i - (j0 - 1)) = i by omega,
      show j0 - 1 + (i - (j0 - 1) + (k + 2 - j0)) = i + (k + 2 - j0) by omega] at h2'
    have := g_mono hBo hi (show i < B.length by omega)
    exact ⟨by omega, by have := h2' (by omega); omega⟩
  -- walk u until the carry reaches j0 (Lemma 3(1))
  rcases phaseB hP ihP U hk hj1 (by omega) hgap U.length U 0 0 0 le_rfl hU hUh rfl (by omega)
      le_rfl (by simp) with hlim | ⟨i, Yf, δf, τf, hw, hvf, hYf, hτf, h1, h2, h3⟩
  · exact hlim
  have hflat := b_rows_flat (E := k + 2 - j0) (δf := δf) (τf := τf) hBo (by omega) (by omega)
    htake hlt hlenUB hidxUB (by omega) hτf (by omega)
  rw [← hYf] at hflat
  have hYlen : Yf.length = j0 + (1 + (U.length - (j0 + 1 + δf))) := by
    rw [hYf]; simp only [List.length_append, List.length_take, List.length_cons, List.length_map,
      List.length_drop]; omega
  have gYi : ∀ i, j0 < i → g Yf i = g U (j0 + 1 + δf + (i - j0 - 1)) - τf := by
    intro i hi
    rw [hYf, get_append_right (by simp <;> omega)]
    rw [show i - (U.take j0).length = (i - j0 - 1) + 1 by simp <;> omega]
    simp only [g, List.getElem?_cons_succ]
    rw [← g, g_map_sub, g_drop]
  have gYj : g Yf j0 = g U j0 - 1 := by
    rw [hYf, get_append_right (by simp <;> omega)]
    rw [show j0 - (U.take j0).length = 0 by simp <;> omega]
    rfl
  have gY0 : g Yf 0 = k := by
    rw [hYf, get_append_left (by simp <;> omega), g_take (by omega), head_g hUh]
  have strict : Yf.length < B.length ∨ ∃ i, i ≤ k + 1 ∧ i < Yf.length ∧ g B i < g Yf i := by
    by_cases hl : Yf.length < B.length
    · exact Or.inl hl
    right
    have hle := hflat.1
    by_cases r1 : g B j0 < g Yf j0
    · exact ⟨j0, by omega, by omega, r1⟩
    have r1' : g B j0 = g U j0 - 1 := by omega
    have htight : δf + j0 ≤ 0 + k + 2 := by omega
    obtain ⟨t1, t2, t3⟩ := h3 htight
    have hUB : U.length = B.length + (k + 2 - j0) := by omega
    have hδf : δf = k + 2 - j0 := by omega
    have gY1 : g Yf (j0 + 1) = g U (k + 3) - 1 := by
      rw [gYi _ (by omega), t2, hδf, show j0 + 1 + (k + 2 - j0) + (j0 + 1 - j0 - 1) = k + 3 by omega]
    have sp := get_spacing hUo (k + 1) 2 (by omega)
    rw [show k + 1 + 2 = k + 3 by omega] at sp
    by_cases r2 : g B (j0 + 1) < g Yf (j0 + 1)
    · exact ⟨j0 + 1, by omega, by omega, r2⟩
    exfalso
    rw [gY1] at r2
    have bot0 := block_to_top oS oA oD hvS
    rcases Nat.eq_or_lt_of_le hL1 with hL | hL
    · -- L = k+1: the carries at gg+1, gg+2 contradict b_(j0) = u_(j0) - 1
      have hj := hβ hL
      have hD2D : D2 = D := by
        rw [hDeq, show j0 - 1 = 0 by omega, List.take_zero, List.nil_append]
      have hgk : gg = k := by rw [hgg, show j0 - 1 = 0 by omega, head_g hUh]
      have lenDD : (D2.map (· + 1)).length = k + 3 := by rw [lenD, hL]; omega
      have hD0 : g D2 0 = k + 1 := by rw [hD2D, head_g hDh, hL]
      have hD1 : 1 < D2.length → k + 2 ≤ g D2 1 := fun h => by
        have := get_spacing hD2o 0 1 h; rw [Nat.zero_add, hD0] at this; omega
      have cD1 : cnt (D2.map (· + 1)) (gg + 1) = 0 := by
        apply cnt_none
        intro i hi
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hi
        have := drop_ge hD2o (n := 0) (by rw [hD2l]; omega) y (by simpa using hy)
        rw [hD0] at this; omega
      have cD2 : cnt (D2.map (· + 1)) (gg + 2) = 1 := by
        apply cnt_eq_of_between oD (i := 0) (by simp; rw [hD2l]; omega)
        · rw [g_map_succ (by rw [hD2l]; omega), hD0]; omega
        · intro h1
          have h1' : 1 < D2.length := by simpa using h1
          rw [g_map_succ h1']; have := hD1 h1'; omega
      have b1 := block_ineq oS oA oD hvS (show gg < gg + 1 by omega)
      rw [cS0, cA0, cD0, cA1, cD1] at b1
      have cc1 := (carry_one_le oS oA oD hvS (gg + 1)).1
      have b2 := block_ineq oS oA oD hvS (show gg + 1 < gg + 2 by omega)
      rw [cA1, cD1, cD2] at b2
      have cc2 := (carry_one_le oS oA oD hvS (gg + 2)).1
      have bot := bot0 (gg + 2)
      rw [lenS, lenA, lenDD, cD2] at bot
      have sU := get_spacing hUo j0 1 (by omega)
      have sB := get_spacing hBo j0 1 (by omega)
      have hS2 : cnt (U.drop (j0 - 1)) (gg + 2) = cnt ((B.drop (j0 - 1)).map (· + 1)) (gg + 2) := by
        rcases Nat.lt_or_ge (gg + 2) (g U j0) with hu | hu
        · rw [cnt_eq_of_between oS (i := 0) (by rw [lenS]; omega) (by rw [gS0]; omega)
            (fun _ => by rw [gS1]; omega),
            cnt_eq_of_between oA (i := 0) (by rw [lenA]; omega) (by rw [gA0]; omega)
            (fun _ => by rw [gA1]; omega)]
        · rw [cnt_eq_of_between oS (i := 1) (by rw [lenS]; omega) (by rw [gS1]; omega)
            (fun _ => by rw [gS2]; omega),
            cnt_eq_of_between oA (i := 1) (by rw [lenA]; omega) (by rw [gA1]; omega)
            (fun h => by rw [gA2 (by rw [lenA] at h; omega)]; omega)]
      omega
    · -- L = k: the lower operand holds the whole run u_j0..p plus one bit, against HIGH
      have hLk' : L = k := by omega
      have lenD' : (D2.map (· + 1)).length = k + 3 - j0 := by rw [lenD, hLk']; omega
      have cD1 : 1 ≤ cnt (D2.map (· + 1)) (gg + 1) := by
        by_contra h0
        have h0' : cnt (D2.map (· + 1)) (gg + 1) = 0 := by omega
        have b1 := block_ineq oS oA oD hvS (show gg < gg + 1 by omega)
        rw [cS0, cA0, cD0, cA1, h0'] at b1
        have cc1 := (carry_one_le oS oA oD hvS (gg + 1)).1
        have bot := bot0 (gg + 1)
        rw [lenS, lenA, lenD', cA1, h0'] at bot
        omega
      have hne : 0 < D2.length := by rw [hD2l]; omega
      have hD20 : g D2 0 = gg := by
        have h0 := hD2ge _ (List.getElem_mem hne)
        have e0 : g D2 0 = D2[0] := by simp [g, List.getElem?_eq_getElem hne]
        by_contra hc
        have := cnt_le_idx oD (i := 0) (by simpa using hne) (T := gg + 1)
          (by show gg + 1 < g (D2.map (· + 1)) 0; rw [g_map_succ hne]; omega)
        omega
      obtain ⟨d0, D', hD2c⟩ : ∃ d0 D', D2 = d0 :: D' := by
        cases h : D2 with
        | nil => rw [h] at hne; simp at hne
        | cons d0 D' => exact ⟨d0, D', rfl⟩
      have hd0 : d0 = gg := by rw [← hD20, hD2c]; rfl
      obtain ⟨p, hp⟩ : ∃ p, p = g U k := ⟨_, rfl⟩
      have hpj : g U j0 ≤ p := by rw [hp]; exact g_mono hUo (by omega) (by omega)
      have hp1 : g U (k + 1) = p + 1 := by rw [t1, hp]
      have cSP : cnt (U.drop (j0 - 1)) (p + 1) = k + 3 - j0 := by
        have := cnt_eq_of_between oS (i := k + 2 - j0) (T := p + 1) (by rw [lenS]; omega)
          (by rw [gS, show j0 - 1 + (k + 2 - j0) = k + 1 by omega]; omega)
          (fun _ => by
            rw [gS, show j0 - 1 + (k + 2 - j0 + 1) = k + 2 by omega]
            have := get_spacing hUo (k + 1) 1 (by omega)
            rw [show k + 1 + 1 = k + 2 by omega] at this; omega)
        rw [this]; omega
      have cAP : cnt ((B.drop (j0 - 1)).map (· + 1)) (p + 1) = 2 := by
        apply cnt_eq_of_between oA (i := 1) (by rw [lenA]; omega)
        · rw [gA1]; omega
        · intro h; rw [gA2 (by rw [lenA] at h; omega)]; omega
      have bP := block_ineq oS oA oD hvS (show gg < p + 1 by omega)
      rw [cS0, cA0, cD0, cSP, cAP] at bP
      have ccP := (carry_one_le oS oA oD hvS (p + 1)).1
      have botP := bot0 (p + 1)
      rw [lenS, lenA, lenD', cAP, cSP] at botP
      have cDP : cnt (D2.map (· + 1)) (p + 1) = k + 2 - j0 := by omega
      rw [cnt_map_succ, hD2c, cnt_cons, if_pos (by omega)] at cDP
      have lD' : D'.length = k + 2 - j0 := by
        have := hD2l; rw [hD2c, hLk'] at this; simp at this; omega
      have oD' : Ordered D' := (List.pairwise_cons.mp (hD2c ▸ hD2o)).2
      have pD' : ∀ i ∈ D', 0 < i := fun i hi => by
        have := hD2ge i (by rw [hD2c]; simp [hi]); omega
      have gt := value_gt_of_cnt oD' pD' (p := p) (c := k + 1 - j0) (by omega) (by omega)
      -- the run of the walked prefix
      have hx1 : 1 ≤ g U j0 := by omega
      have hjk' : j0 ≤ k := by omega
      have hlU : k + 1 ≤ U.length := by omega
      have vrun := run_tail_value (U := U) (k := k) (j0 := j0) (p := p) hjk' hlU t3 hp.symm hx1
      have vpre : value uc.pre = value (U.take j0) + (bit (p - (k + 1 - j0)) - bit p) := by
        rw [← hpU]; exact vrun
      have vD2 : value D2 = bit gg + value D' := by rw [hD2c, value_cons, hd0]
      linarith only [hhigh, vD, vD2, vpre, vQj, gt]
  have hYh : Yf.head? = some k := by
    cases h : Yf with
    | nil => exact absurd h hvf.2
    | cons y ys => rw [h] at gY0; simp [g] at gY0; simp [gY0]
  have lim := cert_limit hP ihP hB hvf hbf hbP hflat hBh hYh strict
  exact hw.inverse_limit lim

/-- Case B as stated in Mixed.lean. -/
theorem mixed_caseB_proved : MixedCaseB := by
  intro P v a b n row w
  rcases w with ⟨k, j, L, ur, br, ar, hU, hB, hD, eu, eb, ea, hun, hbn, uc, bc, uRank, bRank,
    uRun, bRun, -, kLo, -, LLo, aCount⟩
  intro vlo vhi a2 b2 b3 bP ih hj hz hL
  dsimp only at hj hz hL
  left
  have ihP : IH P := fun q f h => (ih q f h).1
  have hP : (2 : ℚ) < P := b2.trans bP
  have heq := split_values row eu eb ea
  have hhigh := split_high row uc uRun ea
  subst hj
  have lim := caseB_core hP ihP hU hB hD rfl rfl rfl kLo LLo hL aCount heq uc bc uRank bRank
    uc.prefixValue bc.prefixValue hz hhigh (by rw [eb]; exact row.split.right) (by rw [eb]; exact bP)
    hbn hun
  rw [← eu]; exact lim

/-- `MixedDigitsRows` with no remaining premise. -/
theorem MixedDigitsRows_proved : MixedDigitsRows :=
  MixedDigitsRows_of_cases mixed_same_block_proved mixed_caseB_proved mixed_A1_proved
    mixed_A2I_proved

#print axioms mixed_same_block_proved
#print axioms mixed_caseB_proved
#print axioms mixed_A1_proved
#print axioms mixed_A2I_proved
#print axioms MixedDigitsRows_proved

end
end FusibleNumber.TheoremC.HeightBridge
