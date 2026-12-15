module

public import Fusible.FrontierReferenceGain

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

/-- Shift by a fixed multiple of the starting point's immediate gap. -/
def gapDisplacement (c x : ℚ) : ℚ := x+c*gapOf x

/-- On a common canonical window, a height drop of one doubles the gap.
The same gap multiple therefore commutes with the affine partner map. -/
theorem gap_displacement_commutes {x v c : ℚ} {n : ℕ}
    (iv : InIv v (S v) x n) (shifted : InIv v (S v) (gapDisplacement c x) n)
    (h : hmax x=hmax (T x)+1) :
    T (gapDisplacement c x)=gapDisplacement c (T x) := by
  have g := SE1.gap_two h.symm
  rw [T_of iv] at g ⊢
  rw [T_of shifted]
  unfold gapDisplacement
  rw [g]
  ring

/-- A common window transports the full height increment when smaller Good
applies to both starting values. Occupancy is pulled back from the image. -/
theorem aligned_window_height_transport {P x v c : ℚ} {n : ℕ}
    (ih : IH P) (fx : IsFusible x) (xp : x<P)
    (iv : InIv v (S v) x n) (shifted : InIv v (S v) (gapDisplacement c x) n)
    (sp : gapDisplacement c x<P) (fT : IsFusible (gapDisplacement c (T x))) :
    IsFusible (gapDisplacement c x) ∧
      hmax (gapDisplacement c x)+hmax (T x)=hmax x+hmax (gapDisplacement c (T x)) := by
  have gx := (ih x fx xp _ _ _ iv).2
  rw [← T_eq iv] at gx
  have eq := gap_displacement_commutes iv shifted gx
  have h₁ : Theorem6.edge v n ≤ gapDisplacement c x := by
    simpa [Theorem6.edge,Theorem6.S,S,add_sub_cancel_left] using shifted.2.2.2.2.1
  have h₂ : gapDisplacement c x < Theorem6.edge v (n+1) := by
    simpa [Theorem6.edge,Theorem6.S,S,add_sub_cancel_left] using shifted.2.2.2.2.2
  have ft : IsFusible (ref (gapDisplacement c x) v n) := by
    change IsFusible (partner v (S v) (gapDisplacement c x) n)
    rwa [← T_eq shifted,eq]
  have fs : IsFusible (gapDisplacement c x) := Theorem6.inverse_window iv.1 h₁ h₂ ft
  have hs := (ih _ fs sp _ _ _ shifted).2
  rw [← T_eq shifted,eq] at hs
  exact ⟨fs,by omega⟩


private theorem affineIH : IH firstParent :=
  fun t ft lt => good_first_band ⟨t,ft⟩ lt

private theorem tree_value_bound {z : ℚ} {n : ℕ} (t : FusH z n) : z ≤ (n : ℚ)/2 := by
  induction t with
  | zero => norm_num
  | fuse a b i j _ _ _ ha hb =>
    have ii : (i : ℚ) ≤ (max i j : ℕ) := by exact_mod_cast le_max_left i j
    have jj : (j : ℚ) ≤ (max i j : ℕ) := by exact_mod_cast le_max_right i j
    push_cast at ii jj ⊢
    linarith

private theorem eight_shift_fits_pure_cell {y : ℚ} (fy : IsFusible y) (y1 : 1≤y) (n : ℕ)
    (hi : gapDisplacement 8 (cellR y n)<firstParent) :
    let x := cellR y n
    InIv y (S y) x n ∧ InIv y (S y) (gapDisplacement 8 x) n ∧
      gapDisplacement 8 (T x)<gapDisplacement 8 x := by
  intro x
  let k := hmax y+n+1
  have kt : gapOf y/2^n=bit k := by
    unfold k gapOf bit
    rw [show hmax y+n+1=hmax y+1+n by omega,pow_add]
    ring
  have ht : T x=y+1-bit k := by rw [T_cellR fy,kt]
  have lh : Limit x := Theorem6.edge_limit fy (by linarith) n
  have gi : InIv y (S y) x n := by
    apply iv_of fy n le_rfl
    rw [show gapOf y/2^(n+1)=gapOf y/2^n/2 by ring]
    linarith [div_pos (gapOf_pos y) (show (0:ℚ)<2^n by positivity)]
  have xhi : x<firstParent := by
    dsimp only [x,gapDisplacement] at *; linarith [gapOf_pos (cellR y n)]
  have gh := (affineIH x lh.1 xhi _ _ _ gi).2
  rw [← T_eq gi] at gh
  have tall : k+4≤hmax x := by
    rcases y1.eq_or_lt with e | e
    · have hk : 3≤k := by unfold k; rw [← e,R2.hmax_one_eq]; omega
      have gh' : hmax (T x)=2*k+2 := by
        rw [ht,← e,show (1:ℚ)+1=2 by norm_num]
        exact lemmaH_pow k
      omega
    · have h3 : 3≤hmax y := by
        have b := tree_value_bound (fusH_hmax fy)
        by_contra! bad
        have h : (hmax y : ℚ)≤2 := by exact_mod_cast (show hmax y≤2 by omega)
        linarith
      have lower : hmax y+k≤hmax (T x) := by
        rw [ht]
        exact le_hmax (GapA2.fusH_window (fusH_hmax fy) k)
      omega
  have width : 8*gapOf x<gapOf y/2^(n+1) := by
    have q : 8*gapOf x=bit (hmax x-2) := by
      unfold gapOf bit
      rw [show hmax x+1=(hmax x-2)+3 by omega,pow_add]
      field_simp
      ring
    rw [q,show gapOf y/2^(n+1)=gapOf y/2^n/2 by ring,kt,← Theorem6.bit_succ]
    exact Theorem6.bit_lt (by omega)
  have gu : InIv y (S y) (gapDisplacement 8 x) n := by
    apply iv_of fy
    · change x≤gapDisplacement 8 x
      unfold gapDisplacement
      linarith [gapOf_pos x]
    · rw [show gapOf y/2^(n+1)=gapOf y/2^n/2 by ring] at width ⊢
      change x+8*gapOf x < y+gapOf y+1-gapOf y/2^n/2
      linarith [show x=y+gapOf y+1-gapOf y/2^n from rfl]
  have eq := gap_displacement_commutes gi gu gh
  refine ⟨gi,gu,?_⟩
  rw [← eq]
  have hx : 1≤x := by
    dsimp only [x,cellR]
    linarith [div_le_self (gapOf_pos y).le (one_le_pow₀ (by norm_num : (1:ℚ)≤2) : 1≤(2:ℚ)^n)]
  exact T_lt (show 1≤gapDisplacement 8 x by unfold gapDisplacement; linarith [gapOf_pos x])

private theorem eight_shift_level_one (m : ℕ) (hm2 : 2≤m) :
    IsFusible (gapDisplacement 8 (Dp 2 m)) ∧
      hmax (gapDisplacement 8 (Dp 2 m))=hmax (Dp 2 m)+1 := by
  let x := Dp 2 m
  let N := 2^m-1
  have hm : hmax x=2*m+2 := lemmaH_pow m
  have n3 : 3≤N := by
    have q : 4≤2^m := Nat.pow_le_pow_right (n := 2) (by decide) hm2
    omega
  have even : 2^m%2=0 := by
    obtain ⟨k,rfl⟩ : ∃ k, m=k+1 := ⟨m-1,by omega⟩
    simp [pow_succ]
  have no : N%2=1 := by unfold N; omega
  have lg : Nat.log 2 N=m-1 := by
    apply log_eq
    · have pow : 2^m=2^(m-1)*2 := by rw [←pow_succ,show m-1+1=m by omega]
      unfold N
      have one : 1≤2^(m-1) := Nat.one_le_two_pow
      omega
    · unfold N
      have pow : 2*2^(m-1)=2^m := by rw [←pow_succ',show m-1+1=m by omega]
      rw [pow]
      exact Nat.sub_lt (Nat.two_pow_pos m) (by decide)
  have cnt : pc N=m := pc_pow_sub_one m
  have ncap : N≤2^(2*m+1) := by
    unfold N
    exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have d : 8*gapOf x=bit (2*m) := by
    unfold gapOf bit
    rw [hm,show 2*m+2+1=2*m+3 by omega,pow_add]
    field_simp
    ring
  have rep : 2-gapDisplacement 8 x=(N:ℚ)/2^(2*m) := by
    unfold gapDisplacement
    rw [d]
    change 2-((2:ℚ)-bit m+bit (2*m))=(N:ℚ)/2^(2*m)
    unfold bit N
    rw [Nat.cast_sub Nat.one_le_two_pow,show 2*m=m+m by omega,pow_add]
    push_cast
    field_simp
    ring
  have f : IsFusible (gapDisplacement 8 x) := by
    have f := e_sup (2*m) N (by omega) ncap (by unfold fv; omega)
    convert f using 1
    linarith
  have bound := lemmaH f (2*m) N no n3 rep
  change IsFusible (gapDisplacement 8 x) ∧ hmax (gapDisplacement 8 x)=hmax x+1
  exact ⟨f,by omega⟩

private theorem eight_shift_pure_itinerary {y : ℚ} {n d j l : ℕ} (w : CellItinerary 2 y n d j l) :
    gapDisplacement 8 (cellR y n)<firstParent →
    IsFusible (gapDisplacement 8 (cellR y n)) ∧
      hmax (gapDisplacement 8 (cellR y n))=hmax (cellR y n)+1 := by
  intro hi
  have run {b : ℚ} {i : ℕ} (fb : IsFusible b) (b1 : 1≤b)
      (bh : gapDisplacement 8 (cellR b i)<firstParent)
      (tail : gapDisplacement 8 (T (cellR b i))<firstParent →
        IsFusible (gapDisplacement 8 (T (cellR b i))) ∧
          hmax (gapDisplacement 8 (T (cellR b i)))=hmax (T (cellR b i))+1) :
      IsFusible (gapDisplacement 8 (cellR b i)) ∧
        hmax (gapDisplacement 8 (cellR b i))=hmax (cellR b i)+1 := by
    obtain ⟨iv,sv,below⟩ := eight_shift_fits_pure_cell fb b1 i bh
    obtain ⟨f,h⟩ := tail (below.trans bh)
    have xp : cellR b i<firstParent := by
      unfold gapDisplacement at bh
      linarith [gapOf_pos (cellR b i)]
    have moved := aligned_window_height_transport affineIH
      (Theorem6.edge_limit fb (by linarith) i).1 xp iv sv bh f
    have comparison := moved.2
    change hmax (gapDisplacement 8 (cellR b i))+hmax (T (cellR b i))=
      hmax (cellR b i)+hmax (gapDisplacement 8 (T (cellR b i))) at comparison
    exact ⟨moved.1,by omega⟩
  induction w with
  | gate n =>
    norm_num at hi ⊢
    apply run R2.one_fus le_rfl hi
    intro _
    have ep : T (cellR 1 n)=Dp 2 (hmax (1:ℚ)+1+n) := by
      rw [T_cellR R2.one_fus]; unfold Dp gapOf; rw [pow_add]; norm_num; ring
    rw [ep]
    exact eight_shift_level_one (hmax (1:ℚ)+1+n) (by rw [R2.hmax_one_eq]; omega)
  | @succ b n d j l fb lo _ rec =>
    norm_num at lo
    have fs : IsFusible (S b) := (succ_eq fb).1
    apply run fs (show 1≤S b by unfold S; linarith [gapOf_pos b]) hi
    have et : T (cellR (S b) n)=cellR b (n+1) := by
      have ht : hmax (S b)=hmax b+1 := hmax_succ fb
      rw [T_cellR fs,SE1.gap_half ht]
      unfold S cellR
      ring
    rw [et]
    exact rec
  | @lim y n d j l fy ns lo _ rec =>
    rw [show ((2:ℕ):ℚ)-1=1 by norm_num] at lo
    apply run fy (show 1≤y by linarith [Theorem6.bit_pos (hmax y+n+1)]) hi
    have et : T (cellR y n)=cellR (y-bit (hmax y+n+1)) 0 := by
      rw [T_cellR fy]
      unfold cellR bit gapOf
      ring
    rw [et]
    exact rec

/-- Eight initial gap units to the right of the first reference remain
fusible and gain exactly one level along its pure canonical itinerary. -/
theorem frontier_reference_eight_gap :
    IsFusible (firstReference+8*gapOf firstReference) ∧
      hmax (firstReference+8*gapOf firstReference)=hmax firstReference+1 := by
  have er : cellR (2:ℚ) 1=firstReference := by
    unfold cellR gapOf
    rw [Theorem6.LemmaT.hmax_two]
    norm_num [firstReference]
  obtain ⟨d,j,l,it⟩ := counted_itinerary (C := 2) (by decide) Band.two_limit'.1 (by norm_num) 1
  change IsFusible (gapDisplacement 8 firstReference) ∧
    hmax (gapDisplacement 8 firstReference)=hmax firstReference+1
  rw [← er]
  apply eight_shift_pure_itinerary it
  rw [er]
  have ns : 15≤hmax (6145/2048:ℚ)+1 := by have := first_ref_height_lower; omega
  have sm : gapOf (6145/2048:ℚ)≤bit 15 := Theorem6.bit_le ns
  change gapOf (6145/2048:ℚ)≤1/32768 at sm
  change (6145/2048:ℚ)+8*gapOf (6145/2048)<3073/1024
  linarith

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.aligned_window_height_transport
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_reference_eight_gap
