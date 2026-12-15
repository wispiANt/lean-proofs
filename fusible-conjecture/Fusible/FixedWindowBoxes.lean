module

public import Fusible.EndpointCover

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

private theorem fixedWindowIH : IH (3073/1024 : ℚ) :=
  fun t ft lt => good_first_band ⟨t,ft⟩ lt

/-- Below the pure point (3-2^{-j}), its cell resolves grid exponent (2j+3). -/
theorem frontier_grid_price_below_pure {W : ℚ} (j : ℕ) (jp : 0 < j) (fw : IsFusible W)
    (lo : 2 ≤ W) (hi : W ≤ Dp 3 j) (gw : EnxLimit.Grid W (2*j+3)) :
    hmax W ≤ hmax (Dp 3 j) := by
  let v : ℚ := 2-bit j
  have hv : hmax v = 2*j+2 := lemmaH_pow j
  have gd : Theorem6.Digits [j] := by
    exact ⟨by simp [Theorem6.Ordered],by simpa using jp⟩
  have fv : IsFusible v := by
    have h := (Theorem6.level_one_height gd).1.mpr (by simp)
    simpa [v,Theorem6.Point,Theorem6.value,show (1:ℚ)+1=2 by norm_num] using h
  have eq : cellR v 0 = Dp 3 j := by simp [cellR,Dp,v]; ring
  have gp : EnxLimit.Grid W (hmax v+0+1) := by rwa [hv,add_zero,show 2*j+2+1=2*j+3 by omega]
  have bound := (pure_grid_price fixedWindowIH fv 0 fw lo (hi.trans eq.ge)
    (show cellR v 0 < 3073/1024 by rw [eq]; change (3:ℚ)-bit j < _; linarith [bit_pos j]) gp).1
  simpa only [eq] using bound

/-- A 25-grid point at or below (3-2^{-11}) is at least one height
level below the first reference. -/
theorem frontier_grid_price_25 {W : ℚ} (fw : IsFusible W)
    (lo : 2 ≤ W) (hi : W ≤ 6143/2048) (gw : EnxLimit.Grid W 25) :
    hmax W+1 ≤ hmax (6145/2048:ℚ) := by
  rw [first_ref_height]
  have b := frontier_grid_price_below_pure (W := W) 11 (by decide) fw lo
    (show W ≤ Dp 3 11 by norm_num [Dp,bit]; exact hi) gw
  omega

/-- A 23-grid point at or below (3-2^{-10}) has at least 156 levels of
height available before reaching the first reference. -/
theorem frontier_grid_price_23 {W : ℚ} (fw : IsFusible W)
    (lo : 2 ≤ W) (hi : W ≤ 3071/1024) (gw : EnxLimit.Grid W 23) :
    hmax W+156 ≤ hmax (6145/2048:ℚ) := by
  have b := frontier_grid_price_below_pure (W := W) 10 (by decide) fw lo
    (show W ≤ Dp 3 10 by norm_num [Dp,bit]; exact hi) gw
  have sep := pure_quadratic_separation fixedWindowIH (N := 2) (by decide) 9
    (by norm_num [Dp,bit])
  norm_num at sep
  rw [first_ref_height]
  omega

theorem frontier_grid_price_11 {W : ℚ} (fw : IsFusible W)
    (lo : 2 ≤ W) (hi : W ≤ 6145/2048) (gw : EnxLimit.Grid W 11) :
    hmax W ≤ hmax (6145/2048:ℚ) := by
  have eq : cellR 2 1 = (6145/2048:ℚ) := by
    unfold cellR gapOf; rw [Theorem6.LemmaT.hmax_two]; norm_num
  have grid : EnxLimit.Grid W (hmax (2:ℚ)+1+1) := by rwa [Theorem6.LemmaT.hmax_two]
  simpa only [eq] using (pure_grid_price fixedWindowIH Band.two_limit'.1 1 fw lo
    (eq.symm ▸ hi) (by rw [eq]; norm_num) grid).1

theorem frontier_price_three : hmax (3:ℚ)+155 ≤ hmax (6145/2048:ℚ) := by
  have sep := pure_quadratic_separation fixedWindowIH (N := 2) (by decide) 9
    (by norm_num [Dp,bit])
  norm_num at sep
  rw [height_three_from_left,first_ref_height]
  omega

/-- An occupied 15-grid subdivision point in the operand interval has
height at most the first reference. -/
theorem frontier_subdivision_grid_price {W : ℚ} (fw : IsFusible W)
    (lo : 2 ≤ W) (hi : W ≤ 6143/2048) (gw : EnxLimit.Grid W 15) :
    hmax W ≤ hmax (6145/2048:ℚ) :=
  Nat.le_of_succ_le (frontier_grid_price_25 fw lo hi (gUp gw (by decide)))

/-- The affine partner map and its exact height decrease on an open
interval contained in one canonical window. -/
def FixedWindowMap (A w c : ℚ) : Prop :=
  ∀ x, A-w < x → x < A → IsFusible x →
    IsFusible (2*x-1-c) ∧ hmax x = hmax (2*x-1-c)+1

theorem fixed_window_map_of_base {A w c v : ℚ} {h n : ℕ}
    (fv : IsFusible v) (hv : hmax v=h) (below : A ≤ 3073/1024)
    (lo : v+bit (h+1)+1-bit (h+1+n) ≤ A-w)
    (hi : A ≤ v+bit (h+1)+1-bit (h+1+(n+1)))
    (cval : c=v+2*bit (h+1)-bit (h+1+n)) : FixedWindowMap A w c := by
  intro x xl xh fx
  have gap : gapOf v=bit (h+1) := by unfold gapOf bit; rw [hv]
  have width (j : ℕ) : gapOf v/2^j=bit (h+1+j) := by rw [gap]; unfold bit; rw [pow_add]; ring
  have iv : InIv v (S v) x n := by
    apply iv_of fv
    · rw [width,gap]; linarith
    · rw [width,gap]; linarith
  have good := good_first_band ⟨x,fx⟩ (xh.trans_le below) _ _ _ iv
  have eq : ref x v n = 2*x-1-c := by
    rw [show ref x v n = 2*x-1-(v+2*gapOf v-bit (hmax v+1+n))
      from Theorem6.partner_eq v x n,hv,gap,cval]
  simpa only [eq] using good

/-- A same-base earlier window contains the entire image of each later
window. Inverting the earlier map transports occupancy and exact height. -/
def FixedWindowShift (A w delta : ℚ) : Prop :=
  ∀ x, A-w < x → x < A → IsFusible x →
    IsFusible (x-delta) ∧ hmax x = hmax (x-delta)

theorem fixed_window_back_shift {A w c v delta : ℚ} {h n j : ℕ}
    (fv : IsFusible v) (hv : hmax v=h) (below : A ≤ 3073/1024)
    (lo : v+bit (h+1)+1-bit (h+1+n) ≤ A-w)
    (hi : A ≤ v+bit (h+1)+1-bit (h+1+(n+1)))
    (targetLo : v+bit (h+1)+1-bit (h+1+j) ≤ A-w-delta)
    (targetHi : A-delta ≤ v+bit (h+1)+1-bit (h+1+(j+1)))
    (cval : c=v+2*bit (h+1)-bit (h+1+n))
    (relation : c-2*delta=v+2*bit (h+1)-bit (h+1+j))
    (shiftNonneg : 0 ≤ delta) : FixedWindowShift A w delta := by
  intro x xl xh fx
  have src := fixed_window_map_of_base fv hv below lo hi cval x xl xh fx
  have gap : gapOf v=bit (h+1) := by unfold gapOf bit; rw [hv]
  have width (i : ℕ) : gapOf v/2^i=bit (h+1+i) := by rw [gap]; unfold bit; rw [pow_add]; ring
  have left : Theorem6.edge v j ≤ x-delta := by
    unfold Theorem6.edge Theorem6.S; rw [width,gap]; linarith
  have right : x-delta < Theorem6.edge v (j+1) := by
    unfold Theorem6.edge Theorem6.S; rw [width,gap]; linarith
  have eq : ref (x-delta) v j = 2*x-1-c := by
    rw [show ref (x-delta) v j = 2*(x-delta)-1-(v+2*gapOf v-bit (hmax v+1+j))
      from Theorem6.partner_eq v (x-delta) j,hv,gap,← relation]
    ring
  have ft : IsFusible (x-delta) := Theorem6.inverse_window fv left right
    (show IsFusible (ref (x-delta) v j) by rw [eq]; exact src.1)
  have tgt := fixed_window_map_of_base fv hv (A := A-delta) (w := w)
    (by linarith) (by linarith) targetHi relation _ (by linarith) (by linarith) ft
  have val : 2*(x-delta)-1-(c-2*delta)=2*x-1-c := by ring
  exact ⟨ft,by rw [src.2,tgt.2,val]⟩

theorem fixed_window_shift_zero (A w : ℚ) : FixedWindowShift A w 0 := by
  intro x _ _ fx
  rw [sub_zero]
  exact ⟨fx,rfl⟩

/-- The maximum height in an open complementary pair of intervals, with
one additional level reserved for fusion. -/
def OpenBoxHeight (A B w : ℚ) (budget : ℕ) : Prop :=
  ∀ x y, A-w < x → x < A → B-w < y → y < B → x+y=A+B-w →
    IsFusible x → IsFusible y → max (hmax x) (hmax y)+1 ≤ budget

theorem OpenBoxHeight.center {A B w W : ℚ} {H : ℕ}
    (val : W=(A+B-w+1)/2)
    (leg₁ : A-B+w ≤ 1) (leg₂ : B-A+w ≤ 1)
    (price : IsFusible W → hmax W ≤ H) : OpenBoxHeight A B w H := by
  intro x y xl xh yl yh sum fx fy
  have leg : |x-y|<1 := by rw [abs_lt]; constructor <;> linarith
  have fuse := Splits.fuse_lb fx fy leg (show W=(x+y+1)/2 by linarith)
  have h := price fuse.1
  omega

theorem OpenBoxHeight.descend {A B w c e : ℚ} {H : ℕ}
    (left : FixedWindowMap A w c) (right : FixedWindowMap B w e)
    (bound : OpenBoxHeight (2*A-1-c) (2*B-1-e) (2*w) H) :
    OpenBoxHeight A B w (H+1) := by
  intro x y xl xh yl yh sum fx fy
  obtain ⟨f,hf⟩ := left x xl xh fx
  obtain ⟨g,hg⟩ := right y yl yh fy
  have h := bound (2*x-1-c) (2*y-1-e)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) f g
  omega

theorem OpenBoxHeight.shift {A B w a b : ℚ} {H : ℕ}
    (left : FixedWindowShift A w a) (right : FixedWindowShift B w b)
    (bound : OpenBoxHeight (A-a) (B-b) w H) : OpenBoxHeight A B w H := by
  intro x y xl xh yl yh sum fx fy
  obtain ⟨f,hf⟩ := left x xl xh fx
  obtain ⟨g,hg⟩ := right y yl yh fy
  have h := bound (x-a) (y-b)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) f g
  omega

theorem OpenBoxHeight.mono {A B w : ℚ} {H J : ℕ}
    (bound : OpenBoxHeight A B w H) (le : H ≤ J) : OpenBoxHeight A B w J :=
  fun x y xl xh yl yh sum fx fy => (bound x y xl xh yl yh sum fx fy).trans le

theorem OpenBoxHeight.bisect {A B w : ℚ} {H : ℕ}
    (left : OpenBoxHeight (A-w/2) B (w/2) H)
    (right : OpenBoxHeight A (B-w/2) (w/2) H)
    (center : IsFusible (A-w/2) → IsFusible (B-w/2) →
      max (hmax (A-w/2)) (hmax (B-w/2))+1 ≤ H) : OpenBoxHeight A B w H := by
  intro x y xl xh yl yh sum fx fy
  rcases lt_trichotomy x (A-w/2) with lt | eq | gt
  · exact left x y (by linarith) lt (by linarith) yh (by linarith) fx fy
  · have ey : y=B-w/2 := by linarith
    simpa only [← eq,← ey] using center (eq ▸ fx) (ey ▸ fy)
  · exact right x y gt xh (by linarith) (by linarith) (by linarith) fx fy

/-- An open box chart bounds both heights once
its fusion budget is at most one above the reference height. -/
theorem frontier_fixed_window_box {A B w x y : ℚ}
    (budget : OpenBoxHeight A B w (hmax (6145/2048:ℚ)+1))
    (sum : A+B-w=2*(3073/1024)-1) (split : Split (3073/1024) x y)
    (xl : A-w < x) (xh : x < A) (yl : B-w < y) (yh : y < B) :
    max (hmax x) (hmax y) ≤ hmax (6145/2048:ℚ) := by
  have h := budget x y xl xh yl yh (by linarith [split.value]) split.left split.right
  omega

/-- A single simultaneous descent is paid by the 25-grid price at its
fusion center. All chart boundaries and the center identity are arithmetic. -/
theorem endpoint_cell_fixed {k : ℕ} {A B c e W : ℚ}
    (left : FixedWindowMap A (bit k) c) (right : FixedWindowMap B (bit k) e)
    (sum : A+B-bit k=2*(3073/1024)-1)
    (leg₁ : (2*A-1-c)-(2*B-1-e)+2*bit k ≤ 1)
    (leg₂ : (2*B-1-e)-(2*A-1-c)+2*bit k ≤ 1)
    (val : W=((2*A-1-c)+(2*B-1-e)-2*bit k+1)/2)
    (lo : 2 ≤ W) (hi : W ≤ 6143/2048) (gw : EnxLimit.Grid W 25) :
    EndpointCellBound k A B := by
  intro x y
  exact frontier_fixed_window_box
    (.descend left right (.center val leg₁ leg₂
      (fun fw => Nat.le_of_succ_le (frontier_grid_price_25 fw lo hi gw)))) sum

theorem frontier_subdivision_grid_pair {X Y : ℚ}
    (lx : 2 ≤ X) (ly : 2 ≤ Y) (hx : X ≤ 6143/2048) (hy : Y ≤ 6143/2048)
    (gx : EnxLimit.Grid X 15) (gy : EnxLimit.Grid Y 15)
    (fx : IsFusible X) (fy : IsFusible Y) :
    max (hmax X) (hmax Y) ≤ hmax (6145/2048:ℚ) :=
  max_le (frontier_subdivision_grid_price fx lx hx gx)
    (frontier_subdivision_grid_price fy ly hy gy)

/-- A back-shift on one arm preserves its height. Fuse at the resulting
center to compare both operands with the first reference. -/
theorem endpoint_cell_fixed_shift_left {k : ℕ} {A B d W : ℚ}
    (move : FixedWindowShift A (bit k) d)
    (sum : A+B-bit k=2*(3073/1024)-1)
    (leg₁ : A-d-B+bit k ≤ 1) (leg₂ : B-(A-d)+bit k ≤ 1)
    (val : W=(A-d+B-bit k+1)/2)
    (price : IsFusible W → hmax W ≤ hmax (6145/2048:ℚ)) :
    EndpointCellBound k A B := by
  have center := OpenBoxHeight.center val leg₁ leg₂ price
  have bound := OpenBoxHeight.shift move (fixed_window_shift_zero B (bit k))
    (by simpa only [sub_zero] using center)
  intro x y
  exact frontier_fixed_window_box (bound.mono (Nat.le_succ _)) sum

theorem EndpointCellBound.swap {k : ℕ} {A B : ℚ} (bound : EndpointCellBound k A B) :
    EndpointCellBound k B A := by
  intro x y s xl xh yl yh
  simpa only [max_comm] using bound y x s.swap yl yh xl xh

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_subdivision_grid_pair
