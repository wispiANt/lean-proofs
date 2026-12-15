module

public import Fusible.CellErasure

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open FusibleNumber.Theorem6 (bit)
noncomputable section

/-- An integer-gate itinerary records the duration, landing grade and number
of limit-base departures before the gate. Cell indices are zero-based. -/
inductive CellItinerary (C : ℕ) : ℚ → ℕ → ℕ → ℕ → ℕ → Prop
  | gate (n : ℕ) : CellItinerary C (C-1) n 1 (hmax (C-1)+1+n) 0
  | succ {b : ℚ} {n d j l : ℕ} (fb : IsFusible b) (lo : (C:ℚ)-1 ≤ b)
      (tail : CellItinerary C b (n+1) d j l) : CellItinerary C (S b) n (d+1) j l
  | lim {y : ℚ} {n d j l : ℕ} (fy : IsFusible y) (ns : ¬ IsSucc y)
      (lo : (C:ℚ)-1 ≤ y-bit (hmax y+n+1))
      (tail : CellItinerary C (y-bit (hmax y+n+1)) 0 d j l) :
      CellItinerary C y n (d+1) j (l+1)

private theorem above_cut {C : ℕ} {b : ℚ} (lo : (C:ℚ)-1 ≤ b) (n : ℕ) : (C:ℚ) ≤ cellR b n := by
  have div := div_le_self (gapOf_pos b).le (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) : 1 ≤ (2:ℚ)^n)
  unfold cellR
  linarith

private theorem succ_cell (b : ℚ) (fb : IsFusible b) (n : ℕ) : T (cellR (S b) n) = cellR b (n+1) := by
  have fs : IsFusible (S b) := (succ_eq fb).1
  have hh : hmax (S b) = hmax b+1 := hmax_succ fb
  rw [T_cellR fs,SE1.gap_half hh]
  unfold S cellR
  ring

/-- Every pure cell over the gate has a finite counted itinerary. -/
theorem counted_itinerary {C : ℕ} (hC : 1 ≤ C) {y : ℚ} (fy : IsFusible y) (gy : (C:ℚ)-1 ≤ y)
    (n : ℕ) : ∃ d j l, CellItinerary C y n d j l := by
  let G := (C:ℚ)-1
  have fG := predC_fusible hC
  suffices aux : ∀ s : {y : ℚ // IsFusible y}, G ≤ s.val → ∀ n, ∃ d j l, CellItinerary C s.val n d j l
    from aux ⟨y,fy⟩ gy n
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    intro lo n
    rcases lo.eq_or_lt with eq | lt
    · rw [← eq]; exact ⟨_,_,_,.gate n⟩
    by_cases hs : IsSucc s.val
    · obtain ⟨b,fb,e⟩ := hs
      have blo : G ≤ b := by
        by_contra! bad
        exact (succ_eq fb).2 _ fG ⟨bad,by change G < b+gapOf b; rwa [← e]⟩
      obtain ⟨d,j,l,path⟩ := rec ⟨b,fb⟩ (by change b < s.val; rw [e]; linarith [gapOf_pos b]) blo (n+1)
      rw [e]
      exact ⟨_,_,_,.succ fb blo path⟩
    · let k := hmax s.val+n+1
      have gs : EnxLimit.Grid s.val k := Splits.gridF s.property (by dsimp [k]; omega)
      have gG : EnxLimit.Grid G k := gUp (n := 0) ⟨(C:ℤ)-1,by dsimp [G]; push_cast; ring⟩ (Nat.zero_le k)
      have lb := gStep gG gs lt
      have blo : G ≤ s.val-bit k := by change G+bit k ≤ s.val at lb; linarith
      have C1 : (1:ℚ) ≤ C := by exact_mod_cast hC
      have f := limit_sub_grid s.property (by dsimp [G] at lt; linarith) hs gs
      obtain ⟨d,j,l,path⟩ := rec ⟨_,f⟩ (sub_lt_self _ (Theorem6.bit_pos k)) blo 0
      exact ⟨_,_,_,.lim s.property hs blo path⟩

/-- The counted labels are the duration and grade of the actual first drop. -/
theorem CellItinerary.to_drop {C : ℕ} (hC : 1 ≤ C) {y : ℚ} {n d j l : ℕ}
    (w : CellItinerary C y n d j l) : DropC C (cellR y n) d (Dp C j) := by
  induction w with
  | gate n => exact run_drop (C := C) rfl (predC_fusible hC) 0 n
  | @succ b n d j l fb lo _ ih =>
    apply DropC.step (above_cut (show (C:ℚ)-1 ≤ S b by unfold S; linarith [gapOf_pos b]) _)
    rwa [succ_cell b fb n]
  | @lim y n d j l fy ns lo _ ih =>
    apply DropC.step (above_cut (show (C:ℚ)-1 ≤ y by linarith [Theorem6.bit_pos (hmax y+n+1)]) _)
    rw [T_cellR fy]
    convert ih using 2
    unfold cellR bit gapOf
    ring

/-- Copy a full cell walk from any larger index. Each limit departure adds
at least the initial index lead to the duration. The landing retains that lead. -/
theorem counted_cell_sync {C : ℕ} (hC : 1 ≤ C) {y : ℚ} {n d j l : ℕ}
    (walk : CellItinerary C y n d j l) (extra : ℕ) :
    ∃ D J, DropC C (cellR y (n+extra)) D (Dp C J) ∧ d+extra*l ≤ D ∧ j+extra ≤ J := by
  induction walk generalizing extra with
  | gate n =>
    have drop := run_drop (C := C) rfl (predC_fusible hC) 0 (n+extra)
    exact ⟨1,_,drop,by simp,by omega⟩
  | @succ b n d j l fb lo tail rec =>
    obtain ⟨D,J,drop,clock,grade⟩ := rec extra
    have step := succ_cell b fb (n+extra)
    rw [show n+extra+1 = n+1+extra by omega] at step
    have above : (C:ℚ)-1 ≤ S b := by unfold S; linarith [gapOf_pos b]
    exact ⟨D+1,J,.step (above_cut above _) (step.symm ▸ drop),by omega,grade⟩
  | @lim y n d j l fy ns lo tail rec =>
    let k := hmax y+n+1
    have gk : EnxLimit.Grid y k := Splits.gridF fy (by dsimp [k]; omega)
    have C1 : (1:ℚ) ≤ C := by exact_mod_cast hC
    have positive : 0 < y := by change (C:ℚ)-1 ≤ y-bit k at lo; linarith [Theorem6.bit_pos k]
    obtain ⟨a,m,_,trail,_,gain,steps⟩ := counted_cell_erasure fy positive (n+extra) k gk
      (by dsimp [k]; omega) (fun h => (ns h).elim)
    have em : extra ≤ m := by dsimp [k] at gain; omega
    have ea : extra+1 ≤ a := by have := steps ns; dsimp [k] at this; omega
    obtain ⟨D,J,drop,clock,grade⟩ := rec m
    have trail' := trail.lower (show (C:ℚ) ≤ y-bit k+1 by change (C:ℚ)-1 ≤ y-bit k at lo; linarith)
    simp only [Nat.zero_add] at drop
    have prod := Nat.mul_le_mul_right l em
    exact ⟨a+D,J,trail'.drop drop,by rw [Nat.mul_succ]; omega,by omega⟩

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.counted_itinerary
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.counted_cell_sync
