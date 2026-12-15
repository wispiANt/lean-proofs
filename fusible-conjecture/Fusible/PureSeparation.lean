module

public import Fusible.GradeClock

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open FusibleNumber.Theorem6 (bit)
noncomputable section

/-- Every marked limit base on the initial grid, strictly above the integer
gate, accounts for a distinct limit departure on the actual walk. -/
theorem marked_limit_count {C : ℕ} (hC : 1 ≤ C) {y : ℚ} {n d j l : ℕ}
    (walk : CellItinerary C y n d j l) (marks : Finset ℚ)
    (ok : ∀ a ∈ marks, IsFusible a ∧ ¬ IsSucc a ∧ (C:ℚ)-1 < a ∧ a ≤ y ∧
      EnxLimit.Grid a (hmax y+n+1)) : marks.card ≤ l := by
  classical
  induction walk generalizing marks with
  | gate =>
    have empty : marks = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun a ha => by
      obtain ⟨_,_,lo,hi,_⟩ := ok a ha
      linarith)
    simp [empty]
  | @succ b n d j l fb lo tail rec =>
    apply rec marks
    intro a ha
    obtain ⟨fa,ns,lo,hi,grid⟩ := ok a ha
    have ne : a ≠ S b := fun e => ns ⟨b, fb, e⟩
    have ab : a ≤ b := by
      by_contra! bad
      exact (succ_eq fb).2 a fa ⟨bad,lt_of_le_of_ne hi ne⟩
    have h : hmax (S b) = hmax b+1 := hmax_succ fb
    exact ⟨fa,ns,lo,ab,by rwa [h,show hmax b+1+n+1 = hmax b+(n+1)+1 by omega] at grid⟩
  | @lim y n d j l fy ns lo tail rec =>
    let M := hmax y+n+1
    have gy : EnxLimit.Grid y M := Splits.gridF fy (by dsimp [M]; omega)
    have c1 : (1:ℚ) ≤ C := by exact_mod_cast hC
    have pos : 0 < y := by change (C:ℚ)-1 ≤ y-bit M at lo; linarith [Theorem6.bit_pos M]
    have fb := limit_sub_grid fy pos ns gy
    have hm := sub_grid_unit_height fy n fb
    change hmax y+n+1 ≤ hmax (y-bit (hmax y+n+1)) at hm
    have lower := rec (marks.erase y) (by
      intro a ha
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp ha
      obtain ⟨fa,non,lo,le,ga⟩ := ok a mem
      have space := gStep ga gy (lt_of_le_of_ne le ne)
      change a+bit M ≤ y at space
      exact ⟨fa,non,lo,by change a ≤ y-bit M; linarith,gUp ga (by omega)⟩)
    by_cases mem : y ∈ marks
    · have := Finset.card_erase_add_one mem
      omega
    · simpa [Finset.erase_eq_of_notMem mem] using Nat.le_succ_of_le lower

private theorem dp_grid (C j : ℕ) : EnxLimit.Grid (Dp C j) j :=
  gSub (gUp (n := 0) ⟨(C:ℤ),by simp⟩ (Nat.zero_le j)) (gPow j j le_rfl)

/-- Two levels of height per column at any integer ceiling at least two. -/
theorem pure_height_floor {C : ℕ} (hc : 2 ≤ C) (j : ℕ) : 2*j+2 ≤ hmax (Dp C j) := by
  induction j with
  | zero =>
    have c : 1 ≤ C-1 := by omega
    have e : Dp C 0 = ((C-1-1:ℕ):ℚ)+1 := by
      unfold Dp
      rw [Nat.cast_sub c,Nat.cast_sub (show 1 ≤ C by omega)]
      norm_num
    have f := fusH_hmax (natCast_fusible (C-1-1))
    have h := le_hmax (fusH_add_one f)
    rw [e]; omega
  | succ j ih =>
    let z := Dp C j
    let G := C-1
    have g1 : 1 ≤ G := by dsimp [G]; omega
    have eg : (G:ℚ) = (C:ℚ)-1 := Nat.cast_sub (by omega)
    have fz : IsFusible z := dp_fusible (by omega) j
    have fs : IsFusible (S z) := (succ_eq fz).1
    let other := Dp G (hmax z+1)
    have fo : IsFusible other := dp_fusible g1 _
    have g : z = (C:ℚ)-bit j := rfl
    have e : other = (G:ℚ)-gapOf z := rfl
    have fine : 2*gapOf z < bit j := by
      rw [Splits.two_gap]; exact Theorem6.bit_lt (show j < hmax z by change j < hmax (Dp C j); omega)
    have atmost : bit j ≤ 1 := by unfold bit; rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have leg : |S z-other| < 1 := by rw [abs_lt,e,eg]; unfold S; constructor <;> linarith [gapOf_pos z]
    have val : (S z+other+1)/2 = Dp C (j+1) := by rw [e,eg]; unfold S Dp; rw [g]; unfold bit; ring
    have f := FusH.fuse _ _ _ _ (fusH_hmax fs) (fusH_hmax fo) leg
    rw [val] at f
    have h := le_hmax f
    have hs : hmax (S z) = hmax z+1 := hmax_succ fz
    change 2*j+2 ≤ hmax z at ih
    omega

private theorem dp_increasing (C : ℕ) : StrictMono (Dp C) := by
  intro i j lt
  have h := Theorem6.bit_lt lt
  change (C:ℚ)-bit i < (C:ℚ)-bit j
  linarith

private theorem dp_is_limit {C : ℕ} (hC : 2 ≤ C) (j : ℕ) : ¬ IsSucc (Dp C j) := by
  have h := pure_height_floor hC j
  exact RunLow32.not_succ_of_grid (q := hmax (Dp C j)-1) (by omega) (gUp (dp_grid C j) (by omega))

private theorem dp_above_gate (C j : ℕ) : (C:ℚ)-1 < Dp C (j+1) := by
  have := Theorem6.bit_lt (show 0 < j+1 by omega)
  change bit (j+1) < bit 0 at this
  change (C:ℚ)-1 < (C:ℚ)-bit (j+1)
  simpa [bit] using (sub_lt_sub_left this (C:ℚ))

private theorem pure_marks {C : ℕ} (hC : 2 ≤ C) (t : ℕ) {d j l : ℕ}
    (walk : CellItinerary C (Dp C (t+1)) 0 d j l) : t+1 ≤ l := by
  classical
  let f := fun i => Dp C (i+1)
  have inj : Function.Injective f := fun i j eq => by
    have : i+1=j+1 := (dp_increasing C).injective eq
    omega
  have number := marked_limit_count (by omega) walk ((Finset.range (t+1)).image f) (by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    have it := Finset.mem_range.mp hi
    have floor := pure_height_floor hC (t+1)
    exact ⟨dp_fusible (by omega) _,dp_is_limit hC _,dp_above_gate _ _,
      (dp_increasing C).monotone (by omega),gUp (dp_grid C (i+1)) (by omega)⟩)
  simpa [Finset.card_image_of_injective _ inj] using number

/-- Quadratic separation of adjacent pure grades at any integer ceiling at
least three. All height comparisons use smaller Good strictly below P. -/
theorem pure_quadratic_separation {P : ℚ} (ih : IH P) {N : ℕ} (hN : 2 ≤ N) (t : ℕ)
    (below : Dp (N+1) (t+2) < P) :
    hmax (Dp (N+1) (t+1)) + (t+2)^2 + 3*(t+2)+1 ≤ hmax (Dp (N+1) (t+2)) := by
  let a := Dp N (t+1)
  let b := Dp N (t+2)
  have h1 : 1 ≤ N := by omega
  have r1 : (1:ℚ) ≤ N := by exact_mod_cast h1
  have fa : IsFusible a := dp_fusible h1 _
  have fb : IsFusible b := dp_fusible h1 _
  have ag : (N:ℚ)-1 < a := dp_above_gate N t
  have bg : (N:ℚ)-1 < b := dp_above_gate N (t+1)
  have bn : ¬ IsSucc b := dp_is_limit hN _
  have bh : 2*(t+2)+2 ≤ hmax b := pure_height_floor hN _
  obtain ⟨d,j,l,small⟩ := counted_itinerary h1 fa ag.le 0
  have marks : t+1 ≤ l := pure_marks hN t small
  obtain ⟨u,m,_,path,_,mg,clock⟩ := counted_cell_erasure fb (by linarith) 0 (t+2)
    (dp_grid N _) (by omega) (fun h => (bn h).elim)
  have ba : b-bit (t+2) = a := by unfold a b Dp bit; ring
  rw [ba] at path
  have lead : t+5 ≤ m := by omega
  have time : t+6 ≤ u := by have := clock bn; omega
  obtain ⟨D,J,copy,dc,jc⟩ := counted_cell_sync h1 small m
  simp only [Nat.zero_add] at copy
  have big := (path.lower (show (N:ℚ) ≤ a+1 by linarith)).drop copy
  have lo : cellR a 0 = Dp (N+1) (t+1) := by unfold a cellR Dp; push_cast; ring
  have hi : cellR b 0 = Dp (N+1) (t+2) := by unfold b cellR Dp; push_cast; ring
  rw [hi] at big
  have short := small.to_drop h1
  rw [lo] at short
  have lower := ((dp_increasing (N+1)) (show t+1<t+2 by omega)).trans below
  have eh := (priceC r1 big ih (dp_fusible (by omega) _) below).2
  have el := (priceC r1 short ih (dp_fusible (by omega) _) lower).2
  have jle : j ≤ J := by omega
  have landing : hmax (Dp N j) ≤ hmax (Dp N J) := by
    rcases jle.eq_or_lt with eq | lt
    · rw [eq]
    · exact (hmax_dp_strict h1 lt).le
  have product := Nat.mul_le_mul lead marks
  have needed : (t+2)^2+3*(t+2)+1 = (t+6)+(t+5)*(t+1) := by ring
  omega

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.marked_limit_count
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.pure_height_floor

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.pure_quadratic_separation
