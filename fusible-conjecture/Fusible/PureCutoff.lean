module

public import Fusible.LimitCutoff
public import Fusible.CanonicalReflection

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

def powerShift (x : ℚ) (j : ℕ) : ℚ :=
  x+2^j*gapOf x

private theorem powerShift_increases (x : ℚ) (j : ℕ) : x<powerShift x j := by
  unfold powerShift
  linarith [mul_pos (show (0:ℚ)<2^j by positivity) (gapOf_pos x)]

private theorem initial_power_shift {m j : ℕ} (jm : j≤m+1) :
    IsFusible (powerShift (Dp 2 m) j) ∧ hmax (powerShift (Dp 2 m) j)=hmax (Dp 2 m)+1 := by
  let X := Dp 2 m
  let a := m+3-j
  let w := List.range' (m+1) a
  have a2 : 2≤a := by dsimp [a]; omega
  have ht : hmax X=2*m+2 := lemmaH_pow m
  have start : w=(m+1)::List.range' (m+2) (a-1) := by
    dsimp only [w]
    rw [show a=(a-1)+1 by omega,List.range'_succ]
    simp
  have digit : Theorem6.Digits w := by
    refine ⟨IB.range_ordered _ _,?_⟩
    intro i hi
    obtain ⟨z,_,rfl⟩ := List.mem_range'.mp hi
    omega
  have length : w.length=a := List.length_range'
  have last : Theorem6.endBit w=m+a := by
    dsimp only [w,Theorem6.endBit]
    rw [List.getLastD_eq_getLast?,List.getLast?_range']
    have ne : a≠0 := by omega
    rw [if_neg ne]
    simp only [Option.getD_some]
    omega
  have fw : IsFusible (Theorem6.Point 1 w) := by
    rw [start] at digit ⊢
    apply (Theorem6.level_one_height digit).1.mpr
    simp only [List.length_cons,List.length_range']
    dsimp [a]; omega
  have height : hmax (Theorem6.Point 1 w)=2*m+3 := by
    have digits := digit
    have hf := fw
    rw [start] at digits hf
    have hp := (Theorem6.level_one_height digits).2.2 hf
    rw [←start,length,last,if_neg (by omega : a≠1)] at hp
    omega
  have eq : (2:ℚ)^j*gapOf X=bit (m+a) := by
    unfold gapOf bit
    rw [ht,show 2*m+2+1=j+(m+a) by dsimp [a]; omega,pow_add]
    field_simp
  have e : Theorem6.Point 1 w=powerShift X j := by
    unfold Theorem6.Point powerShift
    rw [eq]
    change (1:ℚ)+1-Theorem6.value (List.range' (m+1) a) = (2:ℚ)-bit m+bit (m+a)
    rw [IB.value_range']
    ring
  rw [e] at height fw
  refine ⟨fw,?_⟩
  change hmax (powerShift X j)=hmax X+1
  rw [height,ht]

theorem itinerary_precision {y : ℚ} {n d M l : ℕ} (w : CellItinerary 2 y n d M l) :
    hmax y+n+1≤M := by
  induction w with
  | gate => omega
  | @succ b n d M l fb lo tail rec =>
    have h : hmax (S b)=hmax b+1 := hmax_succ fb
    omega
  | @lim y n d M l fy ns lo tail rec =>
    let k := hmax y+n+1
    have a : 0<y := by
      change (2:ℚ)-1≤y-bit k at lo
      linarith [bit_pos k]
    have gr : EnxLimit.Grid y k := Splits.gridF fy (by dsimp [k]; omega)
    have f := limit_sub_grid fy a ns gr
    have bound := sub_grid_unit_height fy n f
    change hmax y+n+1≤hmax (y-bit k) at bound
    dsimp [k] at bound
    omega


private theorem pure_cell_chart_step {P y : ℚ} {n d M l : ℕ}
    (ih : IH P) (fy : IsFusible y) (y1 : 1≤y) (w : CellItinerary 2 y n (d+1) M l)
    (upper : cellR y n<P)
    (tail : AffineWindowTrace (T (cellR y n)) ((2:ℚ)^(M+2)*gapOf (T (cellR y n))) d (Dp 2 M)) :
    AffineWindowTrace (cellR y n) ((2:ℚ)^(M+2)*gapOf (cellR y n)) (d+1) (Dp 2 M) := by
  let X := cellR y n
  let k := hmax y+n+1
  have fx : IsFusible X := (Theorem6.edge_limit fy (by linarith) n).1
  have hX := (priceC (by decide : (1:ℚ)≤2) (w.to_drop (by decide)) ih fx upper).2
  have hm : hmax (Dp 2 M)=2*M+2 := lemmaH_pow M
  rw [hm] at hX
  change hmax X=d+1+(2*M+2) at hX
  have bound : k≤M := itinerary_precision w
  have width : gapOf y/2^n=bit k := by
    unfold k gapOf bit
    rw [show hmax y+n+1=hmax y+1+n by omega,pow_add]
    ring
  have pos : 0<gapOf y/2^n := div_pos (gapOf_pos y) (by positivity)
  have atZero : InIv y (S y) X n := by
    apply iv_of fy n le_rfl
    rw [show gapOf y/2^(n+1)=gapOf y/2^n/2 by ring]
    linarith
  have inHeight := (ih _ fx upper _ _ _ atZero).2
  rw [←T_eq atZero] at inHeight
  change hmax X=hmax (T X)+1 at inHeight
  have fwidth : (S y-y)/2^(n+1)=bit (k+1) := by
    rw [show S y-y=gapOf y by dsimp only [S]; ring,pow_succ,div_mul_eq_div_div,width]
    exact (Theorem6.bit_succ k).symm
  have ample : gapOf X≤bit ((M+2)+(M+2)) :=
    Theorem6.bit_le (by omega : (M+2)+(M+2)≤hmax X+1)
  have clear := mul_le_mul_of_nonneg_left ample (show (0:ℚ)≤2^(M+2) by positivity)
  have hscale : (2:ℚ)^(M+2)*bit ((M+2)+(M+2))=bit (M+2) := by
    unfold bit; rw [pow_add (2:ℚ) (M+2) (M+2)]; field_simp [pow_add]
  rw [hscale] at clear
  have tiny : bit (M+2)≤bit (k+1) := Theorem6.bit_le (by omega)
  have eqX : X=S y+1-bit k := by dsimp [X,cellR,S]; rw [width]
  have room : X+2^(M+2)*gapOf X≤S y+1-(S y-y)/2^(n+1) := by
    have half := Theorem6.bit_succ k
    rw [fwidth]
    linarith [clear.trans tiny]
  apply AffineWindowTrace.step atZero room
  have value : 2*((2:ℚ)^(M+2)*gapOf X)=2^(M+2)*gapOf (T X) := by
    rw [SE1.gap_two inHeight.symm]; ring
  have ref_eq : ref X y n=T X := (T_eq atZero).symm
  rw [value,ref_eq]
  exact tail

private theorem cell_ge_base_one {y : ℚ} (one : 1≤y) (n : ℕ) : 1≤cellR y n := by
  have le := div_le_self (gapOf_pos y).le (show (1:ℚ)≤2^n from one_le_pow₀ (by norm_num))
  unfold cellR
  linarith

/-- The entire interval immediately after a pure cell of terminal grade M
uses the same canonical descent as the cell itself, up to 2^(M+2) gaps. -/
theorem pure_cell_affine_trace {P y : ℚ} {n d M l : ℕ}
    (ih : IH P) (w : CellItinerary 2 y n d M l) :
    cellR y n<P →
    AffineWindowTrace (cellR y n) ((2:ℚ)^(M+2)*gapOf (cellR y n)) d (Dp 2 M) := by
  induction w with
  | gate n =>
    intro upper
    have fv : IsFusible (1:ℚ) := R2.one_fus
    have sub : (2:ℚ)-1=1 := by norm_num
    have tr : CellItinerary 2 1 n 1 (hmax (1:ℚ)+1+n) 0 := by
      simpa only [Nat.cast_ofNat,sub] using CellItinerary.gate (C := 2) n
    have hi : cellR 1 n<P := by simpa only [Nat.cast_ofNat,sub] using upper
    have e : T (cellR 1 n)=Dp 2 (hmax (1:ℚ)+1+n) := by
      rw [T_cellR fv]; unfold Dp gapOf; rw [pow_add]; norm_num; ring
    have call := pure_cell_chart_step ih fv le_rfl tr hi
      (by rw [e]; exact AffineWindowTrace.nil _ _)
    simpa only [Nat.cast_ofNat,sub] using call
  | @succ b n d M l fb lo tail rec =>
    intro upper
    have fy : IsFusible (S b) := (succ_eq fb).1
    have one : 1≤S b := by norm_num at lo; unfold S; linarith [gapOf_pos b]
    have h : hmax (S b)=hmax b+1 := hmax_succ fb
    have e : T (cellR (S b) n)=cellR b (n+1) := by
      rw [T_cellR fy,SE1.gap_half h]
      unfold S cellR
      ring
    have tp := (T_lt (cell_ge_base_one one n)).trans upper
    exact pure_cell_chart_step ih fy one (.succ fb lo tail) upper (by rw [e] at tp ⊢; exact rec tp)
  | @lim y n d M l fy ns lo tail rec =>
    intro upper
    have one : 1≤y := by
      change (2:ℚ)-1≤y-bit (hmax y+n+1) at lo
      linarith [bit_pos (hmax y+n+1)]
    have e : T (cellR y n)=cellR (y-bit (hmax y+n+1)) 0 := by
      rw [T_cellR fy]
      unfold cellR bit gapOf
      ring
    have tp := (T_lt (cell_ge_base_one one n)).trans upper
    exact pure_cell_chart_step ih fy one (.lim fy ns lo tail) upper (by rw [e] at tp ⊢; exact rec tp)

private theorem pure_cell_gap {P y : ℚ} {n d M l : ℕ}
    (ih : IH P) (w : CellItinerary 2 y n d M l) (fx : IsFusible (cellR y n))
    (lt : cellR y n<P) : (2:ℚ)^d*gapOf (cellR y n)=gapOf (Dp 2 M) := by
  have h := (priceC (by decide : (1:ℚ)≤2) (w.to_drop (by decide)) ih fx lt).2
  unfold gapOf
  rw [h,show d+hmax (Dp 2 M)+1=d+(hmax (Dp 2 M)+1) by omega,pow_add]
  field_simp

/-- Every pure cell has the same one-level height gain for the entire
range of power-of-two shifts resolved by its terminal one-bit deficit. -/
theorem pure_cell_power_shift {P y : ℚ} {n d M l j : ℕ}
    (ih : IH P) (w : CellItinerary 2 y n d M l) (fx : IsFusible (cellR y n))
    (range : j≤M+1) (upper : powerShift (cellR y n) j<P) :
    IsFusible (powerShift (cellR y n) j) ∧ hmax (powerShift (cellR y n) j)=hmax (cellR y n)+1 := by
  let X := cellR y n
  let δ : ℚ := 2^j*gapOf X
  have δ0 : 0≤δ := mul_nonneg (by positivity) (gapOf_pos X).le
  have xp : X<P := (powerShift_increases X j).trans upper
  have chart := pure_cell_affine_trace ih w xp
  have inside : δ<(2:ℚ)^(M+2)*gapOf X :=
    mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by norm_num) (by omega)) (gapOf_pos _)
  have lowerH : hmax X=d+hmax (Dp 2 M) := (priceC (by decide : (1:ℚ)≤2) (w.to_drop (by decide)) ih fx xp).2
  have shift : Dp 2 M+2^d*δ=powerShift (Dp 2 M) j := by
    dsimp only [δ,powerShift]
    rw [←pure_cell_gap ih w fx xp]
    ring
  have top := initial_power_shift range
  have occ := chart.inverse δ0 inside (shift.symm ▸ top.1)
  have tall := (chart.price ih δ0 inside occ upper).2.1
  rw [shift,top.2] at tall
  change hmax (X+δ)=hmax (Dp 2 M)+1+d at tall
  exact ⟨occ,by change hmax (X+δ)=hmax X+1; omega⟩

private theorem value_drop_column (w : Theorem6.Word) (positive : ∀ i∈w,0<i) :
    Theorem6.value (w.map (·-1))=2*Theorem6.value w := by
  induction w with
  | nil => simp [Theorem6.value_nil]
  | cons i w rec =>
    simp only [List.map_cons,Theorem6.value_cons]
    have hi := positive i (by simp)
    rw [rec (fun k hk => positive k (by simp [hk]))]
    have e : bit i=bit (i-1)/2 := by
      rw [←Theorem6.bit_succ (i-1)]
      congr 1
      omega
    linarith

/-- Doubling a small positive offset after a one-bit point deletes one
leading deficit bit. Its exact level-one height is therefore preserved. -/
theorem level_one_occupied_doubling {m : ℕ} {δ : ℚ} (δ0 : 0<δ)
    (small : δ<bit (m+2)) (occupied : IsFusible (Dp 2 m+δ)) :
    IsFusible (Dp 2 m+2*δ) ∧ hmax (Dp 2 m+2*δ)=hmax (Dp 2 m+δ) := by
  let X := Dp 2 m
  let t := bit (m+2)-δ
  let B := max (m+2) (hmax (X+δ))
  have t0 : 0<t := by dsimp only [t]; linarith
  have thi : t<bit (m+2) := by dsimp only [t]; linarith
  have gX : EnxLimit.Grid X B := by
    have gt := gSub (gUp (n := 0) (u := (2:ℚ)) ⟨2,by norm_num⟩ (Nat.zero_le B))
      (gPow m B (by dsimp [B]; omega))
    exact gt
  have gd : EnxLimit.Grid δ B := by
    convert gSub (Splits.gridF occupied (le_max_right _ _)) gX using 1
    change δ=X+δ-X
    ring
  have gT : EnxLimit.Grid t B := gSub (gPow _ _ (le_max_left _ _)) gd
  have hB : m+2+(B-(m+2))=B := by dsimp [B]; omega
  obtain ⟨w,wo,wv,fine⟩ := Theorem6.digits_of_grid (B-(m+2)) (m+2) t
    (by rw [hB]; exact gT) t0.le thi
  let u := w.map (·-1)
  have uv : Theorem6.value u=2*t := by
    dsimp only [u]
    rw [value_drop_column _ (fun i hi => (Nat.zero_lt_succ (m+1)).trans (fine i hi).1),wv]
  have uo : Theorem6.Ordered u := by
    dsimp only [u]
    change List.Pairwise (·<·) w at wo
    change List.Pairwise (·<·) (w.map (·-1))
    rw [List.pairwise_iff_getElem] at wo ⊢
    intro i j hi hj ij
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map]
    have before := wo i j hi hj ij
    have pos := (fine w[i] (List.getElem_mem hi)).1
    omega
  have ufine : ∀ i∈u, m+1<i := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have a := (fine j hj).1
    omega
  have wne : w≠[] := by intro bad; rw [bad,Theorem6.value_nil] at wv; linarith
  have une : u≠[] := by
    intro bad
    rw [bad,Theorem6.value_nil] at uv
    linarith
  have wpos : 0<w.length := List.length_pos_iff.mpr wne
  have wd : Theorem6.Digits ((m+1)::(m+2)::w) := by
    refine ⟨List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨fun i hi => (fine i hi).1,wo⟩⟩,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hm
      · omega
      · have a := (fine i hm).1
        omega
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hm
      · omega
      rcases List.mem_cons.mp hm with rfl | hw
      · omega
      · have a := (fine i hw).1
        omega
  have ud : Theorem6.Digits ((m+1)::u) := by
    refine ⟨List.pairwise_cons.mpr ⟨ufine,uo⟩,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hm
    · omega
    · have a := ufine i hm
      omega
  have b1 := Theorem6.bit_succ m
  have b2 := Theorem6.bit_succ (m+1)
  have left : Theorem6.Point 1 ((m+1)::(m+2)::w)=X+δ := by
    dsimp only [Theorem6.Point,X,Dp]
    rw [Theorem6.value_cons,Theorem6.value_cons,wv]
    change (1:ℚ)+1-(bit (m+1)+(bit (m+2)+(bit (m+2)-δ)))=2-bit m+δ
    linarith only [b1,b2]
  have right : Theorem6.Point 1 ((m+1)::u)=X+2*δ := by
    dsimp only [Theorem6.Point,X,Dp]
    rw [Theorem6.value_cons,uv]
    change (1:ℚ)+1-(bit (m+1)+2*(bit (m+2)-δ))=2-bit m+2*δ
    linarith only [b1,b2]
  have wf : IsFusible (Theorem6.Point 1 ((m+1)::(m+2)::w)) := left.symm ▸ occupied
  have card := (Theorem6.level_one_height wd).1.mp wf
  have fu := (Theorem6.level_one_height ud).1.mpr (by
    simp only [List.length_cons] at card ⊢
    dsimp only [u]
    rw [List.length_map]
    omega)
  let last := w.getLast wne
  have wLast : w=w.dropLast++[last] := (List.dropLast_concat_getLast wne).symm
  have endsW : Theorem6.endBit ((m+1)::(m+2)::w)=last := by
    have e : (m+1)::(m+2)::w=((m+1)::(m+2)::w.dropLast)++[last] := by
      conv_lhs => rw [wLast]
      rfl
    rw [e]
    exact List.getLastD_concat
  have endsU : Theorem6.endBit ((m+1)::u)=last-1 := by
    have e : (m+1)::u=((m+1)::(w.dropLast.map (·-1)))++[last-1] := by
      dsimp only [u]
      conv_lhs => rw [wLast]
      rw [List.map_append]
      rfl
    rw [e]
    exact List.getLastD_concat
  have lastPos : 0<last := by
    have fit := (fine last (List.getLast_mem wne)).1
    omega
  have hw := (Theorem6.level_one_height wd).2.2 wf
  have hu := (Theorem6.level_one_height ud).2.2 fu
  have lenU : u.length=w.length := by simp [u]
  rw [left,endsW] at hw
  rw [right,endsU] at hu
  rw [right] at fu
  simp only [List.length_cons] at hw hu
  rw [lenU] at hu
  rw [if_neg (by omega)] at hw
  rw [if_neg (by omega)] at hu
  exact ⟨fu,by change hmax (X+2*δ)=hmax (X+δ); omega⟩

/-- Doubling a positive offset in the stated range after any pure cell
preserves occupancy and exact height below the induction bound. -/
theorem pure_cell_occupied_doubling {P y δ : ℚ} {n d M l : ℕ}
    (ih : IH P) (w : CellItinerary 2 y n d M l)
    (fx : IsFusible (cellR y n))
    (δ0 : 0<δ) (small : δ<(2:ℚ)^(M+1)*gapOf (cellR y n))
    (bound : cellR y n+2*δ<P) (occupied : IsFusible (cellR y n+δ)) :
    IsFusible (cellR y n+2*δ) ∧ hmax (cellR y n+2*δ)=hmax (cellR y n+δ) := by
  let X := cellR y n
  have xp : X<P := by change X+2*δ<P at bound; linarith
  have chart := pure_cell_affine_trace ih w xp
  have δroom : 2*δ<(2:ℚ)^(M+2)*gapOf X := by
    change δ<2^(M+1)*gapOf X at small
    rw [pow_succ]
    linarith
  have δroom' : δ<(2:ℚ)^(M+2)*gapOf X := by linarith
  have leftP : X+δ<P := by change X+2*δ<P at bound; linarith
  obtain ⟨tail,htail,_⟩ := chart.price ih δ0.le δroom' occupied leftP
  let t : ℚ := 2^d*δ
  have tg := pure_cell_gap ih w fx xp
  have hs : (2:ℚ)^(M+1)*gapOf (Dp 2 M)=bit (M+2) := by
    have H : hmax (Dp 2 M)=2*M+2 := lemmaH_pow M
    unfold gapOf bit
    rw [H,show 2*M+2+1=(M+1)+(M+2) by omega,pow_add (2:ℚ) (M+1) (M+2)]
    field_simp [pow_add]
  have ts : t<bit (M+2) := by
    have mul := mul_lt_mul_of_pos_left small (show (0:ℚ)<2^d by positivity)
    change t<2^d*(2^(M+1)*gapOf X) at mul
    rw [mul_left_comm,tg,hs] at mul
    exact mul
  obtain ⟨out,eq⟩ := level_one_occupied_doubling (mul_pos (by positivity) δ0) ts tail
  have val : Dp 2 M+2^d*(2*δ)=Dp 2 M+2*t := by dsimp only [t]; ring
  have right := chart.inverse (t := 2*δ) (by linarith) δroom (val.symm ▸ out)
  have ht := (chart.price ih (by linarith : 0≤2*δ) δroom right bound).2.1
  rw [val,eq] at ht
  change hmax (X+δ)=hmax (Dp 2 M+t)+d at htail
  change hmax (X+2*δ)=hmax (Dp 2 M+t)+d at ht
  exact ⟨right,by change hmax (X+2*δ)=hmax (X+δ); omega⟩

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.pure_cell_affine_trace
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.pure_cell_power_shift
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.level_one_occupied_doubling
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.pure_cell_occupied_doubling
