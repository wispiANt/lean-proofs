module

public import Fusible.GridPrice

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit
open FusibleNumber.Theorem6 (bit)
noncomputable section

private theorem edge_one (n : ℕ) : Theorem6.edge 1 n = 17/8-bit (n+3) := by
  unfold Theorem6.edge Theorem6.S bit
  rw [R2.gapOf_one]
  ring

/-- Exact transport of the entire left cell of the p-th first-key roof
to the previous roof, including the occupied right endpoint. -/
theorem first_key_translate (s q : ℕ) (hq : s+5 ≤ q) {Y : ℚ}
    (fy : IsFusible Y) (lo : 17/8-bit (s+5)-bit q < Y) (hi : Y ≤ 17/8-bit (s+5)) :
    IsFusible (Y-bit (s+5)) := by
  have f1 : IsFusible 1 := by simpa using natCast_fusible 1
  have pq := Theorem6.bit_le hq
  have e4 : bit (s+4) = 2*bit (s+5) := by unfold bit; ring
  have e3 : bit (s+3) = 4*bit (s+5) := by unfold bit; ring
  have u5 := Theorem6.bit_pos (s+5)
  rcases hi.eq_or_lt with eq | lt
  · have E := (Theorem6.edge_limit f1 (by norm_num) (s+1)).1
    rw [edge_one] at E
    convert E using 1
    change Y-bit (s+5) = 17/8-bit (s+4)
    linarith
  · have hin : InIv 1 (S 1) Y (s+1) := by
      apply Theorem6.iv_of_edges f1 <;> rw [edge_one]
      · change 17/8-bit (s+4) ≤ Y; linarith
      · exact lt
    have hy3 : Y < 3 := by linarith
    have source := ((Band.below3_inv ⟨Y,fy⟩ hy3).1 _ _ _ hin).1
    apply Theorem6.inverse_window (v := 1) (n := s) f1
    · rw [edge_one]; linarith
    · rw [edge_one]; change Y-bit (s+5) < 17/8-bit (s+4); linarith
    · have e : partner 1 (S 1) (Y-bit (s+5)) s = partner 1 (S 1) Y (s+1) := by
        unfold partner S bit; rw [R2.gapOf_one]; ring
      rwa [e]

private theorem odd_raise {F : ℚ} (fF : IsFusible F) {j : ℕ}
    (grid : EnxLimit.Grid F (j+1)) (hf : j ≤ hmax F) : IsFusible (F+bit (j+1)) := by
  have hp := Theorem6.bit_pos (j+1)
  have gb : gapOf F ≤ bit (j+1) := Theorem6.bit_le (by omega)
  have small := gapOf_pos F
  apply Shape.rounded (s := j+1) (g := S F) (succ_eq fF).1 (gAdd grid (gPow _ _ le_rfl))
  · linarith [fF.nonneg]
  · change F+bit (j+1)-bit (j+1) < F+gapOf F; linarith
  · change F+gapOf F < F+bit (j+1)+bit (j+1); linarith

/-- Occupied-to-occupied translation of one whole half-open operand cell.
Zero shift is allowed on the unchanged arm. -/
def BoxShift (roof : ℚ) (q : ℕ) (delta : ℚ) : Prop :=
  ∀ z, roof-bit q < z → z ≤ roof → IsFusible z → IsFusible (z-delta)

/-- Two whole-cell translations give the deadline whenever their joint
center is occupied, below the reference, and on its grid. The two shifts
may be shared between the arms and need not be powers. -/
theorem translated_box_deadline {P v : ℚ} (ih : IH P) (fv : IsFusible v) (v0 : 0 < v)
    (n : ℕ) (B a b : ℚ) :
    let i := hmax v
    let q := i+n+1
    let r := v+1-bit q
    let parent := r+bit (i+1)
    let A := 2*parent-1+bit q-B
    let W := parent-(a+b)/2
    r < P → 2 ≤ W → W ≤ r → EnxLimit.Grid W q → IsFusible W →
    BoxShift A q a → BoxShift B q b →
    A-a-(B-b)+bit q ≤ 1 → B-b-(A-a)+bit q ≤ 1 →
    ∀ F Y, IsFusible F → IsFusible Y → EnxLimit.Grid F (hmax r+2) →
      F+bit (hmax r+2) ≤ A → B-bit q < Y → Y ≤ B → F+Y=2*parent-1 →
      hmax F < hmax r+1 := by
  intro i q r par A W rp w₂ wr gw fw shiftA shiftB leg1 leg2 F Y fF fY gF fhi yl yh total
  obtain ⟨er,-,prec⟩ := bottom_ref_head fv v0 n
  change r = cellR (base r) (idx r) at er
  change q ≤ hmax (base r)+idx r+1 at prec
  have price := (pure_grid_price ih (base_spec (by linarith : 1 ≤ r)).1 (idx r) fw w₂
    (wr.trans er.le) (er.symm.le.trans_lt rp) (gUp gw prec)).1
  rw [← er] at price
  have balance : A+B = 2*par-1+bit q := by dsimp [A]; ring
  have uj := Theorem6.bit_pos (hmax r+2)
  have fl : A-bit q < F+bit (hmax r+2) := by linarith
  by_contra! bad
  have shiftedF := shiftA _ fl fhi (odd_raise fF gF bad)
  have shiftedY := shiftB _ yl yh fY
  have legal : |(F+bit (hmax r+2)-a)-(Y-b)| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have displaced := IsFusible.fuse _ _ shiftedF shiftedY legal
  have equality : (F+bit (hmax r+2)-a+(Y-b)+1)/2 = W+bit (hmax r+3) := by
    dsimp only [W]
    rw [show bit (hmax r+3) = bit (hmax r+2)/2 by unfold bit; ring]
    linarith
  rw [equality] at displaced
  have gaplt : bit (hmax r+3) < gapOf W := Theorem6.bit_lt (by omega)
  exact (succ_eq fw).2 _ displaced ⟨by linarith [Theorem6.bit_pos (hmax r+3)],
    by change W+_ < W+gapOf _; linarith⟩

/-- A first-key root with a legal translated rectangle pays the deadline
for every joint stop in the box. All heights used are below the parent. -/
theorem first_key_deadline {P v : ℚ} (ih : IH P) (fv : IsFusible v) (v0 : 0 < v)
    (s n : ℕ) (height : s+5 ≤ hmax v) :
    let i := hmax v
    let q := i+n+1
    let r := v+1-bit q
    let parent := r+bit (i+1)
    let B := 17/8-bit (s+5)
    let A := 2*parent-1+bit q-B
    let b := bit (s+5)
    r < P → 2 ≤ parent-b/2 → IsFusible (A-bit q) → 2 < A-bit q →
    A-(B-b)+bit q ≤ 1 →
    ∀ F Y, IsFusible F → IsFusible Y → EnxLimit.Grid F (hmax r+2) →
      F+bit (hmax r+2) ≤ A → B-bit q < Y → Y ≤ B → F+Y = 2*parent-1 →
      hmax F < hmax r+1 := by
  intro i q r par B A b rp w₂ f0 f02 leg F Y fF fY grid fhi yl yh total
  have hq : s+5 ≤ q := by dsimp [q,i]; omega
  have back := first_key_translate s q hq fY yl yh
  have bpos : 0 < b := Theorem6.bit_pos _
  have uq := Theorem6.bit_pos q
  have uj := Theorem6.bit_pos (hmax r+2)
  have hB : IsFusible B := by
    have t := (Theorem6.edge_limit (v := 1) (by simpa using natCast_fusible 1) (by norm_num) (s+2)).1
    simpa only [edge_one] using t
  have fB := first_key_translate s q hq hB (by change B-bit q < B; linarith) le_rfl
  have bnd : B-b < 3 := by dsimp [B,b]; linarith
  have balance : A+B = 2*par-1+bit q := by dsimp [A]; ring
  have legal₀ : |(A-bit q)-(B-b)| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have fw := IsFusible.fuse _ _ f0 fB legal₀
  have center : (A-bit q+(B-b)+1)/2 = par-b/2 := by linarith
  rw [center] at fw
  have half : b/2 = bit (s+6) := by unfold b bit; ring
  have price : hmax (par-b/2) ≤ hmax r := by
    rw [half] at fw w₂ ⊢
    exact bottom_center_price ih fv v0 n (s+6) (by omega) rp w₂ fw
  by_contra! bad
  have odd := odd_raise fF grid bad
  have lowF : A-bit q ≤ F := by linarith
  have legal : |(F+bit (hmax r+2))-(Y-b)| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have displaced := IsFusible.fuse _ _ odd back legal
  have raised : (F+bit (hmax r+2)+(Y-b)+1)/2 = par-b/2+bit (hmax r+3) := by
    rw [show bit (hmax r+3) = bit (hmax r+2)/2 by unfold bit; ring]
    linarith
  rw [raised] at displaced
  have gaplt : bit (hmax r+3) < gapOf (par-b/2) := Theorem6.bit_lt (by omega)
  exact (succ_eq fw).2 _ displaced ⟨by linarith [Theorem6.bit_pos (hmax r+3)],
    by change par-b/2+_ < par-b/2+gapOf _; linarith⟩
/-- The entire first-key band p = s+3, including displacements twice the
center unit. The quantified stops have only the arithmetic marked-box
conditions and occupancy. The coarse odd floor exists by limit subtraction. -/
theorem first_key_band_deadline (s n : ℕ) {v x : ℚ} (fv : IsFusible v)
    (baseEq : v = 67/32-bit (s+7)-x) (x0 : 0 ≤ x) (x1 : x ≤ 2*bit (s+7)) :
    let i := hmax v
    let q := i+n+1
    let r := v+1-bit q
    let P := r+bit (i+1)
    let B := 17/8-bit (s+6)
    let A := 2*P-1+bit q-B
    IH P → IsFusible A → ¬ IsSucc A → 2 < A-bit q →
    ∀ F Y, IsFusible F → IsFusible Y → EnxLimit.Grid F (hmax r+2) →
      F+bit (hmax r+2) ≤ A → B-bit q < Y → Y ≤ B → F+Y = 2*P-1 →
      hmax F < hmax r+1 := by
  intro i q r P B A ih fA ns f02
  have u0 := Theorem6.bit_pos (s+7)
  have u1 : bit (s+7) ≤ 1/128 := by
    have h := Theorem6.bit_le (show 7 ≤ s+7 by omega)
    norm_num [bit] at h ⊢
    exact h
  have e5 : bit (s+5) = 4*bit (s+7) := by unfold bit; ring
  have e6 : bit (s+6) = 2*bit (s+7) := by unfold bit; ring
  have height : s+6 ≤ i := by
    by_contra! bad
    have gv := Splits.gridF fv (show i ≤ s+5 by omega)
    have gt : EnxLimit.Grid (67/32) (s+5) := gUp (n := 5) ⟨67,by norm_num⟩ (by omega)
    have near : v+bit (s+5) ≤ 67/32 := gStep gv gt (by linarith)
    linarith
  have ui : bit (i+1) ≤ bit (s+7) := Theorem6.bit_le (by omega)
  have qi : i+1 ≤ q := by dsimp [q]; omega
  have uq := Theorem6.bit_le qi
  have up := Theorem6.bit_pos (i+1)
  have uq0 := Theorem6.bit_pos q
  have v0 : 0 < v := by linarith
  have grow : r < P := by dsimp [P]; linarith
  have center : 2 ≤ P-bit (s+6)/2 := by dsimp [P,r]; linarith
  have gV : EnxLimit.Grid v q := Splits.gridF fv (show i ≤ q by omega)
  have gR : EnxLimit.Grid r q := gSub (gAdd gV (gOne q)) (gPow q q le_rfl)
  have gP : EnxLimit.Grid P q := gAdd gR (gPow (i+1) q qi)
  have gb0 : EnxLimit.Grid (17/8) q := gUp (n := 3) ⟨17,by norm_num⟩ (by omega)
  have gB : EnxLimit.Grid B q := gSub gb0 (gPow (s+6) q (by omega))
  have gA : EnxLimit.Grid A q := by
    change EnxLimit.Grid (2*P-1+bit q-B) q
    rw [two_mul]
    exact gSub (gAdd (gSub (gAdd gP gP) (gOne q)) (gPow q q le_rfl)) gB
  have f0 := limit_sub_grid fA (by linarith) ns gA
  have leg : A-(B-bit (s+6))+bit q ≤ 1 := by dsimp [A,B,P,r]; linarith
  exact first_key_deadline ih fv v0 (s+1) n height grow center f0 f02 leg

private theorem fusible_133_64 : IsFusible (133/64) := by
  have fuseAt {x y z : ℚ} (fx : IsFusible x) (fy : IsFusible y) (h : |x-y|<1)
      (e : (x+y+1)/2=z) : IsFusible z := e ▸ IsFusible.fuse _ _ fx fy h
  have f0 := IsFusible.zero
  have f1 : IsFusible 1 := by simpa using natCast_fusible 1
  have f1_2 : IsFusible (1/2) := fuseAt f0 f0 (by norm_num) (by norm_num)
  have f3_4 : IsFusible (3/4) := fuseAt f0 f1_2 (by norm_num) (by norm_num)
  have f9_8 : IsFusible (9/8) := fuseAt f1_2 f3_4 (by norm_num) (by norm_num)
  have f11_8 : IsFusible (11/8) := fuseAt f3_4 f1 (by norm_num) (by norm_num)
  have f3_2 : IsFusible (3/2) := fuseAt f1 f1 (by norm_num) (by norm_num)
  have f31_16 : IsFusible (31/16) := fuseAt f11_8 f3_2 (by norm_num) (by norm_num)
  have f65_32 : IsFusible (65/32) := fuseAt f9_8 f31_16 (by norm_num) (by norm_num)
  have f133_64 : IsFusible (133/64) := fuseAt f9_8 f65_32 (by norm_num) (by norm_num)
  exact f133_64

/-- The 67/32 root on the full open interval, including successor bases. -/
theorem first_key_67_32_deadline {v : ℚ} (fv : IsFusible v) (vlo : 33/16 < v)
    (vhi : v < 133/64) (n : ℕ) :
    let i := hmax v
    let q := i+n+1
    let r := v+1-bit q
    let P := r+bit (i+1)
    let A := 2*P-1+bit q-67/32
    IH P → IsFusible A → ¬ IsSucc A → 2 < A-bit q →
    ∀ F Y, IsFusible F → IsFusible Y → EnxLimit.Grid F (hmax r+2) →
      F+bit (hmax r+2) ≤ A → 67/32-bit q < Y → Y ≤ 67/32 → F+Y=2*P-1 →
      hmax F < hmax r+1 := by
  intro i q r P A ih fa ns low
  have i5 : 5 ≤ i := by
    by_contra! h
    have g := Splits.gridF fv (show i ≤ 4 by omega)
    have bound := gStep (show EnxLimit.Grid (33/16) 4 from ⟨33,by norm_num⟩) g vlo
    linarith
  have sucess : S v ≤ 133/64 := by
    by_contra! h
    exact (succ_eq fv).2 _ fusible_133_64 ⟨vhi,h⟩
  have hsu : S v=v+bit (i+1) := rfl
  have qi : i+1 ≤ q := by dsimp [q]; omega
  have uq := Theorem6.bit_le qi
  have b0 := Theorem6.bit_pos (i+1)
  have bq := Theorem6.bit_pos q
  have hv0 : 0 < v := by linarith
  have rp : r < P := by dsimp [P]; linarith
  have center : 2 ≤ P-bit 5/2 := by dsimp [P,r]; norm_num [bit] at *; linarith
  have gv : EnxLimit.Grid v q := Splits.gridF fv (show i ≤ q by omega)
  have gr : EnxLimit.Grid r q := gSub (gAdd gv (gOne q)) (gPow q q le_rfl)
  have gp : EnxLimit.Grid P q := gAdd gr (gPow (i+1) q qi)
  have gB : EnxLimit.Grid (67/32) q := gUp (n := 5) ⟨67, by norm_num⟩ (by omega)
  have ga : EnxLimit.Grid A q := by
    dsimp only [A]; rw [two_mul]
    exact gSub (gAdd (gSub (gAdd gp gp) (gOne q)) (gPow q q le_rfl)) gB
  have f0 := limit_sub_grid fa (by linarith) ns ga
  have leg : A-(67/32-bit 5)+bit q ≤ 1 := by dsimp [A,P,r]; norm_num [bit] at *; linarith
  have E := first_key_deadline ih fv hv0 0 n i5
  dsimp only at E
  simp only [Nat.zero_add, show (17 : ℚ)/8-bit 5 = 67/32 by norm_num [bit]] at E
  exact E rp center f0 low leg

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_key_translate
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_key_deadline

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_key_band_deadline

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_key_67_32_deadline

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.translated_box_deadline
