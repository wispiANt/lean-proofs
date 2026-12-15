module

public import Fusible.GradeLanding
public import Fusible.GridVisit
public import Fusible.RootPriceGeometry
public import Fusible.Digit2

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open FusibleNumber.Theorem6 (Word Ordered Valid Point value bit)
noncomputable section

/-- Delete a block between two disjoint digit ranges. Smaller Good at
the source suffices for occupancy of the result. -/
private theorem delete_middle {P : ℚ} (ih : IH P) {N k M j : ℕ}
    (hN : 2 ≤ N) (hP : (N : ℚ) < P) (km : k ≤ M) (mj : M ≤ j)
    {a b c : ℚ} (ga : EnxLimit.Grid a k) (ha : 0 ≤ a) (ha1 : a < 1)
    (gb : EnxLimit.Grid b M) (hb : 0 ≤ b) (hb1 : b < bit k)
    (gc : EnxLimit.Grid c j) (hc : 0 < c) (hc1 : c < bit M)
    (src : IsFusible ((N : ℚ)+1-(a+b+c))) (srcP : (N : ℚ)+1-(a+b+c) < P) :
    IsFusible ((N : ℚ)+1-(a+c)) := by
  obtain ⟨u,ou,vu,pu⟩ := Theorem6.digits_of_grid k 0 a (by simpa using ga) ha (by simpa [bit] using ha1)
  obtain ⟨v,ov,vv,pv⟩ := Theorem6.digits_of_grid (M-k) k b (by simpa [Nat.add_sub_of_le km] using gb) hb hb1
  obtain ⟨w,ow,vw,pw⟩ := Theorem6.digits_of_grid (j-M) M c (by simpa [Nat.add_sub_of_le mj] using gc) hc.le hc1
  have vw_ord : Ordered (v++w) := List.pairwise_append.mpr ⟨ov,ow,fun x hx y hy => by
    have := (pv x hx).2; have := (pw y hy).1; omega⟩
  have all_ord : Ordered (u++(v++w)) := List.pairwise_append.mpr ⟨ou,vw_ord,fun x hx y hy => by
    have hx' := (pu x hx).2
    rcases List.mem_append.mp hy with hv | hw
    · have := (pv y hv).1; omega
    · have := (pw y hw).1; omega⟩
  have sub : (u++w).Sublist (u++(v++w)) := (List.sublist_append_right v w).append_left u
  have ne : w ≠ [] := by intro hh; rw [hh,Theorem6.value_nil] at vw; linarith
  have pos : ∀ x ∈ u++(v++w), 0 < x := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact (pu x h).1
    · rcases List.mem_append.mp h with h | h
      · have := (pv x h).1; omega
      · have := (pw x h).1; omega
  have va : Valid (u++(v++w)) := ⟨⟨all_ord,pos⟩,by simp [ne]⟩
  have vt : Valid (u++w) := ⟨⟨all_ord.sublist sub,fun x hx => pos x (sub.subset hx)⟩,by simp [ne]⟩
  have es : Point N (u++(v++w)) = (N : ℚ)+1-(a+b+c) := by
    simp only [Point,Theorem6.value_append,vu,vv,vw]; ring
  have et : Point N (u++w) = (N : ℚ)+1-(a+c) := by simp [Point,vu,vw]
  have dom := (Theorem6.repaired_theorem6.2.2 P N hN hP ih).2.2.1
  exact et ▸ (dom.1 _ _ va vt (es.symm ▸ srcP) (es.symm ▸ src)).1 (wordList_flat_sublist all_ord sub)

/-- At a common strip base above any integer cut N ≥ 2, a cell whose precision resolves W
has at least the height of W. -/
theorem grid_cell_price {N : ℕ} (hN : 2 ≤ N) {P W b : ℚ} (ih : IH P) (fw : IsFusible W)
    (wN : (N : ℚ) ≤ W) (wNext : W < (N : ℚ)+1) (fb : IsFusible b) (bb : base W = b)
    (n : ℕ) (grid : EnxLimit.Grid W (hmax b+n+1))
    (sw : S W < P) : hmax W ≤ hmax (cellR b n) := by
  let k := hmax b+1
  let M := hmax b+n+1
  let D := S b+1
  let V := cellR b n
  have km : k ≤ M := by dsimp [k,M]; omega
  have N2 : (2 : ℚ) ≤ N := by exact_mod_cast hN
  have w₁ : 1 ≤ W := by linarith
  have bw := base_spec w₁
  rw [bb] at bw
  have gb : EnxLimit.Grid b k := Splits.gridF fb (by dsimp [k]; omega)
  have gD : EnxLimit.Grid D k := gAdd (gAdd gb (gPow k k le_rfl)) (gOne k)
  have gD' := gUp gD km
  have eV : V = D-bit M := by dsimp [D,V,cellR,bit,gapOf,M,S]; ring
  have sk := (succ_eq fb).1
  have ht : W < D := by
    by_contra! hs
    have hb := bw.2.2 (S b) sk (by dsimp [D] at hs; linarith)
    dsimp [S] at hb
    linarith [gapOf_pos b]
  have wV : W ≤ V := by
    have h : W+bit M ≤ D := gStep grid gD' ht
    rw [eV]; linarith
  have Dbound : D ≤ (N : ℚ)+1 := by
    have bN : b < (N : ℚ) := by linarith [bw.2.1]
    by_contra! hh
    exact (succ_eq fb).2 N (natCast_fusible N) ⟨bN, by change (N : ℚ) < S b; dsimp [D] at hh; linarith⟩
  have b1 : (1 : ℚ) ≤ b := bw.2.2 1 (by simpa using natCast_fusible 1) (by linarith)
  have fv : IsFusible V := (Theorem6.edge_limit fb (by linarith) n).1
  by_cases eq : W = V
  · change hmax W ≤ hmax V
    rw [eq]
  have wn : 0 < n := by
    by_contra! h
    have hn : n=0 := by omega
    have hv : V=b+1 := by dsimp [V,cellR]; rw [hn]; ring
    exact eq (by linarith [bw.2.1])
  rcases le_or_gt (hmax W) M with low | high
  · have hV : M ≤ hmax V := by
      by_contra! hh
      have gV : EnxLimit.Grid V (M-1) := Splits.gridF fv (by omega)
      have gDlow := gUp gD (show k ≤ M-1 by dsimp [k,M]; omega)
      have gu := gSub gDlow gV
      have ed : D-V = bit ((M-1)+1) := by rw [eV,sub_sub_cancel]; congr 1
      rw [ed] at gu
      exact Splits.not_grid_half _ gu
    exact low.trans hV
  · let j := hmax W+1
    have mj : M < j := by dsimp [j]; omega
    let a := (N : ℚ)+1-D
    let b' := D-W-bit M
    let c := bit M-bit j
    have gceil : EnxLimit.Grid ((N : ℚ)+1) k := ⟨((N : ℤ)+1)*2^k, by push_cast; field_simp⟩
    have ga : EnxLimit.Grid a k := gSub gceil gD
    have gb' : EnxLimit.Grid b' M := gSub (gSub gD' grid) (gPow M M le_rfl)
    have gc : EnxLimit.Grid c j := gSub (gPow M j mj.le) (gPow j j le_rfl)
    have hm := Theorem6.bit_pos M
    have hj := Theorem6.bit_pos j
    have bk : gapOf b = bit k := rfl
    have hbs : D = b+gapOf b+1 := rfl
    have ea : (N : ℚ)+1-(a+b'+c) = S W := by dsimp [a,b',c,j,bit,S,gapOf]; ring
    have et : (N : ℚ)+1-(a+c) = V+bit j := by dsimp [a,c]; rw [eV]; ring
    have raised := delete_middle ih hN (by dsimp [S] at sw; linarith [gapOf_pos W])
      km mj.le ga (by dsimp [a]; linarith) (by dsimp [a]; linarith)
      gb' (by dsimp [b']; rw [eV] at wV; linarith)
      (by dsimp [b']; rw [← bk]; linarith [bw.2.1])
      gc (sub_pos.mpr (Theorem6.bit_lt mj)) (by dsimp [c]; linarith)
      (ea.symm ▸ (succ_eq fw).1) (ea.symm ▸ sw)
    rw [et] at raised
    by_contra! bad
    have gaplt : bit j < gapOf V := Theorem6.bit_lt (by dsimp [j,V]; omega)
    exact (succ_eq fv).2 _ raised ⟨by linarith,by change V+bit j < V+gapOf V; linarith⟩

/-- Taking the greatest fusible below W-1 preserves a grid carrying W. -/
theorem base_on_grid {W : ℚ} (w₁ : 1 ≤ W) {M : ℕ} (grid : EnxLimit.Grid W M) :
    EnxLimit.Grid (base W) M := by
  have bw := base_spec w₁
  have gm := gSub grid (gOne M)
  by_cases fine : hmax (base W) ≤ M
  · exact Splits.gridF bw.1 fine
  · suffices base W = W-1 by rwa [this]
    rcases bw.2.1.eq_or_lt with h | h
    · exact h
    · have next := gStep (Splits.gridF bw.1 le_rfl) (gUp gm (le_of_not_ge fine)) h
      have small := gapOf_pos (base W)
      rw [← Splits.two_gap] at next
      have bad := bw.2.2 (S (base W)) (succ_eq bw.1).1 (by unfold S; linarith)
      unfold S at bad
      linarith

/-- A pure reference r dominates every occupied W ≥ 2 below it on its
precision grid, in any integer band. A strict base lead gives strict height. -/
theorem pure_grid_price {P W y : ℚ} (ih : IH P) (fy : IsFusible y) (n : ℕ)
    (fw : IsFusible W) (w₂ : 2 ≤ W) (wle : W ≤ cellR y n) (rP : cellR y n < P)
    (grid : EnxLimit.Grid W (hmax y+n+1)) :
    hmax W ≤ hmax (cellR y n) ∧ (base W < y → hmax W < hmax (cellR y n)) := by
  have bw := base_spec (by linarith : 1 ≤ W)
  have b1 : 1 ≤ base W := bw.2.2 1 (by simpa using natCast_fusible 1) (by linarith)
  have subpos : 0 < gapOf y/2^n := div_pos (gapOf_pos _) (by positivity)
  have brle : base W ≤ y := by
    by_contra! bad
    have bound : base W < S y := by unfold S cellR at *; linarith [bw.2.1]
    exact (succ_eq fy).2 _ bw.1 ⟨bad,bound⟩
  by_cases eq : W = cellR y n
  · have beq : base W = y := by
      have iv : InIv y (S y) (cellR y n) n := by
        apply iv_of fy n le_rfl
        rw [show gapOf y / 2^(n+1) = gapOf y / 2^n / 2 by ring]; linarith
      rw [eq]; exact (Barrier.spec iv).1
    exact ⟨by rw [eq],by intro bad; linarith⟩
  have fr : IsFusible (cellR y n) := (Theorem6.edge_limit fy (by linarith) n).1
  have sw : S W ≤ cellR y n := by
    by_contra! bad
    exact (succ_eq fw).2 _ fr ⟨lt_of_le_of_ne wle eq,bad⟩
  let N := ⌊W⌋₊
  have hN : 2 ≤ N := Nat.le_floor (by exact_mod_cast w₂)
  have wN : (N : ℚ) ≤ W := Nat.floor_le (by linarith)
  have wNext : W < (N : ℚ)+1 := Nat.lt_floor_add_one _
  obtain ⟨m,prec,-,weak,strong⟩ := pure_grid_visit_price ih bw.1 fy (by linarith)
    brle n (base_on_grid (by linarith) grid) rP
  have matched := grid_cell_price hN ih fw wN wNext bw.1 rfl m (gUp grid prec) (sw.trans_lt rP)
  exact ⟨matched.trans weak,fun lt => matched.trans_lt (strong lt)⟩

/-- Every occupied bottom-root center W ≥ 2 at a price column k ≤ i+1
is bounded by the reference height. This uses the actual smaller-Good
induction hypothesis and no ordinal-clock or grade premise. -/
theorem bottom_center_price {P v : ℚ} (ih : IH P) (fv : IsFusible v) (v0 : 0 < v)
    (n k : ℕ) (hk : k ≤ hmax v+1) :
    let i := hmax v
    let q := i+n+1
    let r := v+1-1/2^q
    let W := r+1/2^(i+1)-1/2^k
    r < P → 2 ≤ W → IsFusible W → hmax W ≤ hmax r := by
  intro i q r W rp w₂ fw
  have hi : i+1 ≤ q := by dsimp [q]; omega
  have hpow : (1 : ℚ)/2^(i+1) ≤ 1/2^k := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) hk)
  have wr : W ≤ r := by dsimp [W]; linarith
  obtain ⟨er,-,prec⟩ := bottom_ref_head fv v0 n
  change r = cellR (base r) (idx r) at er
  change q ≤ hmax (base r)+idx r+1 at prec
  have gw : EnxLimit.Grid W q := gSub (gAdd (gSub (gAdd (Splits.gridF fv (show i ≤ q by omega))
    (gOne q)) (gPow q q le_rfl)) (gPow (i+1) q hi)) (gPow k q (hk.trans hi))
  have price := (pure_grid_price ih (base_spec (by linarith : 1 ≤ r)).1 (idx r) fw w₂
    (wr.trans er.le) (er.symm.le.trans_lt rp) (gUp gw prec)).1
  exact price.trans_eq (congrArg hmax er.symm)
/-- When the reference starts at a pure cell resolving the operand,
the actual drop paths pay the scalar price in any admitted row class. -/
theorem weakRace_of_ref_grid {C : ℕ} {P v F g : ℚ} {n : ℕ}
    (row : InputN C P v F g n) (ih : IH P) {y : ℚ} {m : ℕ} (fy : IsFusible y)
    (hr : ref P v n = cellR y m)
    (grid : EnxLimit.Grid F (hmax y+m+1)) : WeakRace C (ref P v n) F := by
  have C1 : (1 : ℚ) ≤ C := by linarith [row.band,row.cut.2]
  have rf := membership row.lim.1 row.iv ih
  have rP : ref P v n < P := (descent_value row.iv).2.2.2.2
  have fP := (row.split.operand (Or.inl rfl)).2
  have f2 : 2 ≤ F := by have := row.high.1; unfold Z at this; linarith [row.band,gapOf_pos v]
  have le : F ≤ ref P v n := by
    have price := row.high.2
    unfold Z at price
    have val := row.split.value
    have positive := div_pos (gapOf_pos v) (by positivity : (0 : ℚ) < 2^n)
    have eq : ref P v n = 2*P-1-v-2*gapOf v+gapOf v/2^n := by unfold ref partner S; ring
    linarith
  have h := (pure_grid_price ih fy m row.split.left f2 (by rwa [← hr]) (by rwa [← hr]) grid).1
  rw [← hr] at h
  obtain ⟨dr,zr,pr⟩ := drop_exists_below_parent C1 ih _ rf rP.le
  obtain ⟨df,zf,pf⟩ := drop_exists_below_parent C1 ih _ row.split.left fP.le
  have eR := (priceC C1 pr ih rf rP).2
  have eF := (priceC C1 pf ih row.split.left fP).2
  exact ⟨dr,zr,df,zf,pr,pf,eF.symm.le.trans (h.trans eR.le)⟩

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.grid_cell_price

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.pure_grid_price
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.weakRace_of_ref_grid

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.bottom_center_price
