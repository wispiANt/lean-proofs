module

public import Fusible.FiniteCatalog

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

private theorem frontier_base : S (2:ℚ) = 2049/1024 := Theorem6.LemmaT.S_two
private theorem frontier_base_occ : IsFusible (2049/1024 : ℚ) := frontier_base ▸ (show IsFusible (S 2) from (succ_eq Band.two_limit'.1).1)
private theorem frontier_gap : gapOf (2049/1024) = 1/2048 := by
  have height : hmax (S 2) = hmax (2:ℚ)+1 := hmax_succ Band.two_limit'.1
  rw [frontier_base,Theorem6.LemmaT.hmax_two] at height
  unfold gapOf; rw [height]; norm_num

theorem frontier_window : InIv (2049/1024) (S (2049/1024)) (3073/1024) 0 := by
  apply iv_of frontier_base_occ <;> rw [frontier_gap] <;> norm_num

theorem frontier_occ : IsFusible (3073/1024 : ℚ) := by
  convert add_one frontier_base_occ using 1; norm_num

theorem frontier_reference : ref (3073/1024) (2049/1024) 0 = 6145/2048 := by
  dsimp [ref,partner,S]; rw [frontier_gap]; norm_num

/-- At the first unresolved height the reference, the test resolution and the
parent are all specified independently of the unknown height. -/
theorem first_frontier_pair : MidpointPair (3073/1024) (6145/2048) ↔
    hmax (6145/2048)+2 ≤ hmax (3073/1024) := by
  have fr : IsFusible (ref (3073/1024) (2049/1024) 0) :=
    membership frontier_occ frontier_window (fun t ft lt => good_first_band ⟨t,ft⟩ lt)
  simpa only [frontier_reference] using midpoint_pair_iff frontier_window frontier_occ fr

/-- Absence of that pair is exactly membership at the very next fusible
after the endpoint of the interval already proved in the catalog. -/
theorem first_successor_iff_no_pair :
    IsFusible (partner (2049/1024) (S (2049/1024)) (S (3073/1024)) 0) ↔
      ¬ MidpointPair (3073/1024) (6145/2048) := by
  let R : ℚ := 6145/2048
  let P : ℚ := 3073/1024
  have fr : IsFusible R := saturated_above_first_reference le_rfl
    (gUp (n := 11) ⟨6145,by norm_num [R]⟩ (by have := first_ref_height_lower; omega))
  have bound : hmax R+1 ≤ hmax P := by
    obtain ⟨leg,eq⟩ := Theorem6.window_fusion (v := (2049/1024:ℚ)) (q := P) (n := 0)
      (by simpa only [P,Theorem6.edge,S,add_sub_cancel_left] using frontier_window.2.2.2.2.1)
      (by simpa only [P,Theorem6.edge,S,add_sub_cancel_left] using frontier_window.2.2.2.2.2)
    have occ : IsFusible (ref P (2049/1024) 0) := frontier_reference.symm ▸ fr
    have lb := (Splits.fuse_lb (Splits.sj_fus frontier_base_occ 1).1 occ leg eq.symm).2.2
    change hmax (ref P (2049/1024) 0)+1 ≤ hmax P at lb
    simpa only [P,frontier_reference] using lb
  have image : partner (2049/1024) (S (2049/1024)) (S P) 0 = R+2*gapOf P := by
    have := frontier_reference
    dsimp only [ref,partner] at this
    unfold partner; change _ = 6145/2048+2*gapOf (3073/1024)
    dsimp only [S,P] at *; linarith
  have eq := first_frontier_pair
  change MidpointPair P R ↔ hmax R+2 ≤ hmax P at eq
  rw [image]
  constructor
  · intro f pair
    have small : 2*gapOf P < gapOf R := by
      rw [Splits.two_gap]; exact Theorem6.bit_lt (by have := eq.mp pair; omega)
    exact (succ_eq fr).2 _ f ⟨by linarith [gapOf_pos P],by change R+_ < R+gapOf R; linarith⟩
  · intro no
    have max : hmax P = hmax R+1 := by
      have h := mt eq.mpr no; omega
    rw [← SE1.gap_two (y := P) (z := R) max.symm]
    exact (succ_eq fr).1

/-- The explicit midpoint stays in the original window, and its canonical
partner lies in the first open gap above the original reference. -/
theorem midpoint_window_and_missing {P v : ℚ} {n : ℕ} (iv : InIv v (S v) P n)
    (fr : IsFusible (ref P v n)) :
    let r := ref P v n
    let z := P+bit (hmax r+3)
    InIv v (S v) z n ∧ ¬ IsFusible (ref z v n) := by
  intro r z
  let k := hmax r+1
  have gp := window_parent_grid iv fr
  have am := ref_resolves_anchor iv fr
  have hg : hmax v+1+(n+1) ≤ k := by dsimp [k,r]; omega
  have gv := Splits.gridF iv.1 (m := k) (by omega)
  have gu := gSub (gAdd (gAdd gv (gPow (hmax v+1) k (by omega))) (gOne k))
    (gPow (hmax v+1+(n+1)) k hg)
  let E := S v+1-(S v-v)/2^(n+1)
  have eq : E = v+gapOf v+1-bit (hmax v+1+(n+1)) := by
    dsimp only [E,S]; rw [add_sub_cancel_left]; unfold gapOf bit; rw [pow_add]; ring
  have ge : EnxLimit.Grid E k := eq.symm ▸ gu
  have span := gStep gp ge iv.2.2.2.2.2
  change P+bit k ≤ E at span
  have small : bit (hmax r+3)<bit k := Theorem6.bit_lt (by dsimp [k]; omega)
  have pos := bit_pos (hmax r+3)
  refine ⟨⟨iv.1,iv.2.1,iv.2.2.1,iv.2.2.2.1,?_,?_⟩,?_⟩
  · exact iv.2.2.2.2.1.trans (by dsimp only [z]; linarith)
  · change z<E; dsimp only [z]; linarith
  · have val : ref z v n = r+bit (hmax r+2) := by
      change ref (P+bit (hmax r+3)) v n = ref P v n+bit (hmax r+2)
      rw [show bit (hmax r+3)=bit (hmax r+2)/2 from Theorem6.bit_succ _]
      unfold ref partner; ring
    rw [val]
    have sm : bit (hmax r+2)<gapOf r := Theorem6.bit_lt (by omega : hmax r+1<hmax r+2)
    exact fun f => (succ_eq fr).2 _ f ⟨by linarith [bit_pos (hmax r+2)],
      by change r+_ < r+gapOf r; linarith⟩

/-- At the first frontier there is a single explicit candidate for a
counterexample one digit beyond the uniform precision theorem. -/
theorem first_midpoint_test :
    let H := hmax (6145/2048 : ℚ)
    let z := 3073/1024+bit (H+3)
    InIv (2049/1024) (S (2049/1024)) z 0 ∧
      ¬ IsFusible (ref z (2049/1024) 0) ∧ (IsFusible z ↔ H+2 ≤ hmax (3073/1024)) := by
  have fr : IsFusible (ref (3073/1024) (2049/1024) 0) :=
    membership frontier_occ frontier_window (fun t ft lt => good_first_band ⟨t,ft⟩ lt)
  have win := midpoint_window_and_missing frontier_window fr
  have eq := midpoint_iff_excess frontier_window frontier_occ fr
  simpa only [frontier_reference] using And.intro win.1 (And.intro win.2 eq)

/-- Translating every occupied member of a cell also transports its successor
as long as the original point lies strictly below an occupied upper endpoint. -/
theorem interior_translation_height {A F a : ℚ} {k : ℕ} (roof : IsFusible A)
    (shift : BoxShift A k a) (f : IsFusible F) (lo : A-bit k<F) (hi : F<A) :
    hmax F ≤ hmax (F-a) := by
  have fs := shift F lo hi.le f
  have up : S F ≤ A := by by_contra! bad; exact (succ_eq f).2 A roof ⟨hi,bad⟩
  have s := shift (S F) (lt_trans lo (by dsimp only [S]; linarith [gapOf_pos F])) up (succ_eq f).1
  by_contra! bad
  have less : gapOf F < gapOf (F-a) := Theorem6.bit_lt (Nat.succ_lt_succ bad)
  exact (succ_eq fs).2 _ s ⟨by dsimp only [S]; linarith [gapOf_pos F],
    by change F+gapOf F-a < F-a+gapOf (F-a); linarith⟩

/-- Every split in the open rectangle is priced by its translated center.
The source operands may have arbitrary denominators. -/
theorem interior_box_bound {A B a b F G P : ℚ} {k : ℕ} (s : Split P F G)
    (fA : IsFusible A) (fB : IsFusible B) (sa : BoxShift A k a) (sb : BoxShift B k b)
    (Fl : A-bit k<F) (Fu : F<A) (Gl : B-bit k<G) (Gu : G<B)
    (l1 : A-a-(B-b)+bit k ≤ 1) (l2 : B-b-(A-a)+bit k ≤ 1) :
    max (hmax F) (hmax G)+1 ≤ hmax (P-(a+b)/2) := by
  have f := sa F Fl Fu.le s.left
  have g := sb G Gl Gu.le s.right
  have hF := interior_translation_height fA sa s.left Fl Fu
  have hG := interior_translation_height fB sb s.right Gl Gu
  have leg : |(F-a)-(G-b)|<1 := by rw [abs_lt]; constructor <;> linarith
  have val : P-(a+b)/2 = (F-a+(G-b)+1)/2 := by linarith [s.value]
  have tall := Splits.fuse_lb f g leg val
  omega

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_frontier_pair
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_successor_iff_no_pair
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.interior_box_bound
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.midpoint_window_and_missing
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_midpoint_test
