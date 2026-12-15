module

public import Fusible.GridWitness

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

/-- The first gap at an aligned root bounds every gap before the next grid point.
Consequently a whole finer grid is occupied in the interval. -/
theorem saturated_right_cell {P x z : ℚ} (ih : IH P) (fx : IsFusible x) (one : 1 ≤ x)
    {k d : ℕ} (gx : EnxLimit.Grid x k) (xz : x ≤ z) (edge : z < x+bit k) (zp : z ≤ P)
    (gd : EnxLimit.Grid z d) (fine : d ≤ hmax x+1) : IsFusible z := by
  obtain ⟨p,fp,pz,largest⟩ := exists_pred (show 0 ≤ z by linarith)
  rcases pz.eq_or_lt with eq | pz
  · exact eq ▸ fp
  have xp := largest _ fx xz
  have price : hmax x ≤ hmax p := by
    rcases xp.eq_or_lt with eq | lt
    · exact (congrArg hmax eq).le
    · exact (right_grid_gain ih one gx fp lt (pz.trans edge) (pz.trans_le zp)).le
  have hi : z < S p := by
    by_contra! bad
    have hx := largest _ (succ_eq fp).1 bad
    change p+gapOf p ≤ p at hx
    linarith [gapOf_pos p]
  have gap : gapOf p ≤ bit d := Theorem6.bit_le (by omega : d ≤ hmax p+1)
  exact Shape.rounded fp gd (by linarith) (by change z-bit d < p; dsimp only [S] at hi; linarith)
    (by change p < z+bit d; linarith [bit_pos d])

private theorem half_translate {x : ℚ} (fx : IsFusible x) (m : ℕ) :
    IsFusible (x+(m:ℚ)/2) := by
  induction m with
  | zero => simpa using fx
  | succ m rec =>
    have step := IsFusible.fuse _ _ rec rec (by simp)
    convert step using 1
    push_cast; ring

/-- Away from the bottom at q=v+1, the partner has no finer denominator
than the parent. The gap containing q-1 resolves the base on the grid. -/
theorem partner_grid_or_fusible {v q : ℚ} {n d : ℕ} (iv : InIv v (S v) q n)
    (gq : EnxLimit.Grid q (d+1)) : EnxLimit.Grid (ref q v n) d ∨ IsFusible (ref q v n) := by
  have vq := Band.base_add_one_le iv
  have sub : S v-v=gapOf v := by dsimp only [S]; ring
  have step : gapOf v / 2^n = bit (hmax v+1+n) := by unfold gapOf bit; rw [pow_add]; ring
  obtain ⟨lo,hi⟩ := iv.2.2.2.2
  rw [sub] at lo hi
  have far : q < S v+1 := by linarith [div_pos (gapOf_pos v) (show (0:ℚ)<2^(n+1) by positivity)]
  by_cases bot : q=v+1
  · right
    have zero : n=0 := by
      by_contra! nn
      have half := Splits.div_pow_le (A := gapOf v) (gapOf_pos v).le (show 1 ≤ n by omega)
      norm_num at half
      dsimp only [S] at lo; linarith [gapOf_pos v]
    subst n
    obtain ⟨_,_,_,hd,_,f,rest⟩ := iv_facts iv
    rw [hd,sub] at f
    convert f using 1
    dsimp [ref,partner,S]; rw [bot]; ring
  have vlt : v+1 < q := lt_of_le_of_ne vq (Ne.symm bot)
  have empty : ¬ IsFusible (q-1) := by
    intro f
    exact (succ_eq iv.1).2 _ f ⟨by linarith,by change q-1<S v; linarith⟩
  have hg : hmax v+1 ≤ d+1 := by
    by_contra! bad
    have short : gapOf v ≤ bit (d+1) := Theorem6.bit_le bad.le
    apply empty
    apply Shape.rounded (g := v) iv.1 (gSub gq (gOne (d+1))) (by linarith [iv.1.nonneg])
    · change q-1-bit (d+1) < v
      dsimp only [S] at far; linarith
    · change v < q-1+bit (d+1); linarith [bit_pos (d+1)]
  have gv := Splits.gridF iv.1 (m := d+1) (by omega)
  have upper := gAdd (gAdd gv (gPow _ _ hg)) (gOne (d+1))
  change EnxLimit.Grid (S v+1) (d+1) at upper
  have dist := gStep gq upper far
  change q+bit (d+1) ≤ S v+1 at dist
  have hm : hmax v+1+n ≤ d+1 := by
    by_contra! bad
    have := Theorem6.bit_lt bad
    rw [step] at lo
    linarith
  rcases hm.eq_or_lt with same | less
  · right
    obtain ⟨_,_,_,hd,_,f,rest⟩ := iv_facts iv
    rw [hd,sub,step,same] at f
    rw [step,same] at lo
    have e : q=S v+1-bit (d+1) := by linarith
    have val : ref q v n=v+1-bit (d+1) := by
      change partner v (Theorem6.S v) q n = _
      rw [Theorem6.partner_eq v q n,same,e]; dsimp only [S]; ring
    rwa [val]
  left
  have hd : hmax v+1+n ≤ d := by omega
  have double : EnxLimit.Grid (2*q) d := by
    obtain ⟨z,hz⟩ := gq
    exact ⟨z,by rw [hz,pow_succ]; ring⟩
  rw [show ref q v n = 2*q-1-(v+2*gapOf v-bit (hmax v+1+n)) from Theorem6.partner_eq v q n]
  rw [Splits.two_gap]
  exact gSub (gSub double (gOne _)) (gSub (gAdd (Splits.gridF iv.1 (by omega)) (gPow _ _ (by omega))) (gPow _ _ hd))

/-- A saturated short interval starting at N can be continued to infinity
using the coarse grid in [N-1,N]. -/
theorem saturation_from_right_strip {N : ℚ} {t d : ℕ} (t1 : 1 ≤ t) (td : t ≤ d)
    (coarse : ∀ a : ℚ, N-1+bit t ≤ a → a ≤ N → EnxLimit.Grid a t → IsFusible a)
    (strip : ∀ b : ℚ, N ≤ b → b < N+bit t → EnxLimit.Grid b d → IsFusible b)
    {z : ℚ} (nz : N ≤ z) (gz : EnxLimit.Grid z d) : IsFusible z := by
  let J := ⌊2*(z-N)⌋₊
  let w : ℚ := z-(J:ℚ)/2
  have jl : (J:ℚ) ≤ 2*(z-N) := Nat.floor_le (by linarith)
  have ju : 2*(z-N) < (J:ℚ)+1 := Nat.lt_floor_add_one _
  have wl : N ≤ w := by dsimp only [w]; linarith
  have wu : w < N+1/2 := by dsimp only [w]; linarith
  have gw : EnxLimit.Grid w d := gSub gz (gUp (n := 1) ⟨(J:ℤ),by norm_num⟩ (by omega))
  suffices IsFusible w by simpa [w] using half_translate this J
  by_cases near : w < N+bit t
  · exact strip _ wl near gw
  let u : ℚ := 2*w-1-N
  let D : ℚ := 2^t
  let A : ℤ := ⌊u*D⌋
  let a : ℚ := A/D
  let b : ℚ := 2*w-1-a
  have dp : 0 < D := by dsimp [D]; positivity
  have al : a ≤ u := (div_le_iff₀ dp).mpr (Int.floor_le _)
  have au : u < a+bit t := by
    have fl := Int.lt_floor_add_one (u*D)
    apply (lt_div_iff₀ dp).mpr at fl
    simpa [a,A,D,bit,add_div] using fl
  have ga : EnxLimit.Grid a t := ⟨A,rfl⟩
  have bl : N ≤ b := by dsimp [u] at al; dsimp [b]; linarith
  have bu : b < N+bit t := by dsimp [b]; dsimp [u] at au; linarith
  have aN : N-1+bit t < a := by dsimp [u] at au; linarith
  have an : a ≤ N := by dsimp [u] at al; linarith
  have gb : EnxLimit.Grid b d := by
    have gr := gSub (gSub (gAdd gw gw) (gOne d)) (gUp ga td)
    simpa [b,two_mul] using gr
  have fa := coarse a aN.le an ga
  have fb := strip b bl bu gb
  have leg : |a-b| < 1 := by rw [abs_lt]; constructor <;> linarith
  have pair := IsFusible.fuse _ _ fa fb leg
  convert pair using 1; dsimp [b]; ring

private theorem ihFirst : IH (3073/1024) := fun t ft lt => good_first_band ⟨t,ft⟩ lt

private theorem two_grid_interval {a : ℚ} (lo : 2 ≤ a) (hi : a ≤ 3) (grid : EnxLimit.Grid a 10) :
    IsFusible a := by
  rcases hi.eq_or_lt with eq | lt
  · exact eq ▸ Band.three_limit.1
  apply saturated_right_cell ihFirst Band.two_limit'.1 (by norm_num) (k := 0) ⟨2,by norm_num⟩
    lo (by norm_num [bit]; exact lt) (by linarith) grid
  rw [Theorem6.LemmaT.hmax_two]

theorem height_three_from_left : hmax (3:ℚ) = hmax (Dp 3 10)+1 := by
  have iv : InIv 2 (S 2) 3 0 := by apply iv_of Band.two_limit'.1 <;> rw [show gapOf 2=1/1024 by unfold gapOf; rw [Theorem6.LemmaT.hmax_two]; norm_num] <;> norm_num
  have h := (good_first_band ⟨3,Band.three_limit.1⟩ (by norm_num) 2 (S 2) 0 iv).2
  have eq : partner 2 (S 2) 3 0 = Dp 3 10 := by
    unfold partner S gapOf Dp; rw [Theorem6.LemmaT.hmax_two]; norm_num
  simpa [eq] using h

theorem height_three_lower_bound : 560 ≤ hmax (3:ℚ) := by
  have sep (t : ℕ) := pure_quadratic_separation ihFirst (N := 2) (by decide) t
    (show Dp (2+1) (t+2) < 3073/1024 by
      change (3:ℚ)-bit (t+2) < 3073/1024; linarith [bit_pos (t+2)])
  have start := pure_height_floor (C := 3) (by decide) 1
  have final := height_three_from_left
  have s0 := sep 0; have s1 := sep 1; have s2 := sep 2
  have s3 := sep 3; have s4 := sep 4; have s5 := sep 5
  have s6 := sep 6; have s7 := sep 7; have s8 := sep 8
  norm_num at start s0 s1 s2 s3 s4 s5 s6 s7 s8
  omega

/-- All grid points at or above three at the precision of the first gap
above three are occupied, unconditionally. This is sharp for saturation. -/
theorem saturated_above_three {z : ℚ} (lo : 3 ≤ z) (gz : EnxLimit.Grid z (hmax 3+1)) :
    IsFusible z := by
  apply saturation_from_right_strip (N := 3) (t := 10) (by decide) (by have := height_three_lower_bound; omega) _ _ lo gz
  · intro a ha hb g
    exact two_grid_interval (by norm_num [bit] at ha; linarith) hb g
  · intro b hb hi grid
    apply saturated_right_cell ihFirst Band.three_limit.1 (by norm_num) (k := 0) ⟨3,by norm_num⟩ hb
      (by norm_num [bit] at hi ⊢; linarith) (by norm_num [bit] at hi; linarith) grid le_rfl

/-- The original membership conclusion on an unbounded numerical range.
Only the denominator of q is restricted. -/
theorem conj_7_1_grid_three {x y q : ℚ} {n d : ℕ} (iv : InIv x y q n) (fq : IsFusible q)
    (grid : EnxLimit.Grid q d) (precision : d ≤ hmax (3:ℚ)+1) : IsFusible (partner x y q n) := by
  by_cases low : q ≤ 3073/1024
  · exact conj_7_1_first_band _ _ _ _ iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1 low fq iv.2.2.2.2
  have sy : y = S x := succ_unique iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1
  subst y
  rcases partner_grid_or_fusible iv (gUp grid (Nat.le_succ _)) with gr | f
  · apply saturated_above_three _ (gUp gr precision)
    have two := Band.base_ge_two iv (by linarith)
    obtain ⟨lo,hi⟩ := iv.2.2.2.2
    have eq : S x-x=gapOf x := by dsimp only [S]; ring
    rw [eq] at lo hi
    have sub : ref q x n = 2*q-1-x-2*gapOf x+gapOf x/2^n := by
      unfold ref partner; rw [eq]; ring
    dsimp only [S] at lo hi
    rcases two.eq_or_lt with e | e
    · subst x
      have gx : gapOf 2 = 1/1024 := by unfold gapOf; rw [Theorem6.LemmaT.hmax_two]; norm_num
      change 3 ≤ ref q 2 n
      linarith [sub,lo]
    · have g2 : EnxLimit.Grid (2:ℚ) (hmax x) := gUp (n := 0) ⟨2,by norm_num⟩ (Nat.zero_le _)
      have inc := gStep g2 (Splits.gridF iv.1 le_rfl) e
      have dbl := Splits.two_gap x
      have div := Splits.div_pow_le (A := gapOf x) (gapOf_pos x).le (Nat.zero_le n)
      simp only [pow_zero,div_one] at div
      change 3 ≤ ref q x n
      linarith [gapOf_pos x]
  · exact f

private theorem gap_two_value : gapOf 2 = 1/1024 := by
  unfold gapOf; rw [Theorem6.LemmaT.hmax_two]; norm_num

private theorem first_ref_fusible : IsFusible (6145/2048 : ℚ) := by
  apply saturated_above_three (by norm_num)
  exact gUp (n := 11) ⟨6145,by norm_num⟩ (by have := height_three_lower_bound; omega)

theorem first_ref_height : hmax (6145/2048 : ℚ) = hmax (Dp 3 11)+1 := by
  have iv : InIv 2 (S 2) (6145/2048) 1 := by
    apply iv_of Band.two_limit'.1 <;> rw [gap_two_value] <;> norm_num
  have height := (good_first_band ⟨_,first_ref_fusible⟩ (by norm_num) 2 (S 2) 1 iv).2
  have eq : partner 2 (S 2) (6145/2048) 1 = Dp 3 11 := by
    unfold partner S Dp; rw [gap_two_value]; norm_num [bit]
  simpa [eq] using height

theorem first_ref_height_lower : 715 ≤ hmax (6145/2048 : ℚ) := by
  have gain := pure_quadratic_separation ihFirst (N := 2) (by decide) 9
    (by norm_num [Dp,bit])
  norm_num at gain
  have h3 := height_three_lower_bound
  rw [height_three_from_left] at h3
  rw [first_ref_height]
  omega

/-- From the successor of 2 onwards the entire 11-grid is occupied. -/
theorem coarse_above_two_succ {a : ℚ} (lo : 2049/1024 ≤ a) (g : EnxLimit.Grid a 11) :
    IsFusible a := by
  by_cases big : 3 ≤ a
  · exact saturated_above_three big (gUp g (by have := height_three_lower_bound; omega))
  obtain ⟨p,fp,pa,largest⟩ := exists_pred (show 0 ≤ a by linarith)
  rcases pa.eq_or_lt with eq | pa
  · exact eq ▸ fp
  have s2 : S (2:ℚ) = 2049/1024 := Theorem6.LemmaT.S_two
  have reach : S 2 ≤ p := largest (S 2) (succ_eq Band.two_limit'.1).1 (s2.le.trans lo)
  rw [s2] at reach
  have taller := right_grid_gain ihFirst (x := 2) (k := 0) (by norm_num) ⟨2,by norm_num⟩ fp
    (by linarith) (by norm_num [bit]; linarith) (by linarith)
  rw [Theorem6.LemmaT.hmax_two] at taller
  have small : gapOf p ≤ bit 11 := Theorem6.bit_le (by omega : 11 ≤ hmax p+1)
  have hi : a < S p := by
    by_contra! bad
    have clash := largest _ (succ_eq fp).1 bad
    change p+gapOf p ≤ p at clash
    linarith [gapOf_pos p]
  apply Shape.rounded fp g (by linarith)
  · change a-bit 11 < p; dsimp only [S] at hi; linarith
  · change p < a+bit 11; linarith [bit_pos 11]

theorem saturated_above_first_reference {z : ℚ} (lo : 6145/2048 ≤ z)
    (gz : EnxLimit.Grid z (hmax (6145/2048)+1)) : IsFusible z := by
  apply saturation_from_right_strip (N := 6145/2048) (t := 11) (by decide)
    (by have := first_ref_height_lower; omega) _ _ lo gz
  · intro a ha _ grid
    exact coarse_above_two_succ (by norm_num [bit] at ha; linarith) grid
  · intro b hb hu grid
    apply saturated_right_cell ihFirst first_ref_fusible (by norm_num) (k := 11) ⟨6145,by norm_num⟩ hb hu
      (by norm_num [bit] at hu; linarith) grid le_rfl

theorem first_reference_le {v q : ℚ} {n : ℕ} (iv : InIv v (S v) q n)
    (hq : 3073/1024 < q) : 6145/2048 ≤ ref q v n := by
  have two := Band.base_ge_two iv (by linarith)
  obtain ⟨lo,hi⟩ := iv.2.2.2.2
  have eq : S v-v=gapOf v := by dsimp only [S]; ring
  rw [eq] at lo hi
  have positive := div_pos (gapOf_pos v) (show (0:ℚ)<2^(n+1) by positivity)
  have vt : 2 < v := by
    rcases two.eq_or_lt with e | e
    · subst v; rw [show S 2=(2049/1024:ℚ) from Theorem6.LemmaT.S_two] at hi; linarith
    · exact e
  have edge : S 2 ≤ v := by
    by_contra! small
    exact (succ_eq Band.two_limit'.1).2 _ iv.1 ⟨vt,small⟩
  rw [show S 2=(2049/1024:ℚ) from Theorem6.LemmaT.S_two] at edge
  have step := gStep (gUp (n := 0) (u := (2:ℚ)) ⟨2,by norm_num⟩ (Nat.zero_le _))
    (Splits.gridF iv.1 le_rfl) vt
  have dbl := Splits.two_gap v
  have div := Splits.div_pow_le (A := gapOf v) (gapOf_pos v).le (Nat.zero_le n)
  simp only [pow_zero,div_one] at div
  have val : ref q v n = 2*q-1-v-2*gapOf v+gapOf v/2^n := by
    unfold ref partner; rw [eq]; ring
  dsimp only [S] at lo
  linarith

theorem conj_7_1_first_reference_grid {x y q : ℚ} {n d : ℕ} (iv : InIv x y q n)
    (fq : IsFusible q) (grid : EnxLimit.Grid q d) (precision : d ≤ hmax (6145/2048)+2) :
    IsFusible (partner x y q n) := by
  by_cases low : q ≤ 3073/1024
  · exact conj_7_1_first_band _ _ _ _ iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1 low fq iv.2.2.2.2
  have sy : y = S x := succ_unique iv.1 iv.2.1 iv.2.2.1 iv.2.2.2.1
  subst y
  rcases partner_grid_or_fusible (d := hmax (6145/2048)+1) iv (gUp grid precision) with gr | f
  · exact saturated_above_first_reference (first_reference_le iv (lt_of_not_ge low)) gr
  · exact f

theorem conj_7_1_grid_717 {x y q : ℚ} {n : ℕ} (iv : InIv x y q n)
    (fq : IsFusible q) (grid : EnxLimit.Grid q 717) : IsFusible (partner x y q n) :=
  conj_7_1_first_reference_grid iv fq grid (by have := first_ref_height_lower; omega)

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.saturated_right_cell
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.saturation_from_right_strip
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.partner_grid_or_fusible
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.height_three_lower_bound
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.saturated_above_three
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.conj_7_1_grid_three
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_ref_height_lower
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.coarse_above_two_succ
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.saturated_above_first_reference
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_reference_le
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.conj_7_1_first_reference_grid
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.conj_7_1_grid_717
