module

public import Fusible.FirstFrontier

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

private theorem grid_parity {x : ℚ} {k : ℕ} (g : EnxLimit.Grid x (k+1)) :
    EnxLimit.Grid x k ∨ EnxLimit.Grid (x-bit (k+1)) k := by
  obtain ⟨j,hj⟩ := g
  rcases Int.emod_two_eq_zero_or_one j with p | p
  · left; refine ⟨j/2,?_⟩
    have he : j=2*(j/2) := by omega
    have eq : (j:ℚ)=2*((j/2:ℤ):ℚ) := by exact_mod_cast he
    rw [hj,eq,pow_succ]; ring
  · right; refine ⟨j/2,?_⟩
    have he : j=2*(j/2)+1 := by omega
    have eq : (j:ℚ)=2*((j/2:ℤ):ℚ)+1 := by exact_mod_cast he
    rw [hj,eq]; unfold bit; rw [pow_succ]; ring

/-- A witness on the original parent's grid, with an operand taller than
the reference. Both operands lie strictly below the induction parent. -/
def TallParentPair (P r : ℚ) : Prop := ∃ F G, Split P F G ∧
    EnxLimit.Grid F (hmax r+1) ∧ EnxLimit.Grid G (hmax r+1) ∧ hmax r < hmax F

theorem tall_parent_pair_iff {P v : ℚ} {n : ℕ} (iv : InIv v (S v) P n)
    (fp : IsFusible P) (fr : IsFusible (ref P v n)) :
    TallParentPair P (ref P v n) ↔ hmax (ref P v n)+2 ≤ hmax P := by
  let r := ref P v n
  let k := hmax r+1
  let u := bit (k+1)
  let z := P+u/2
  have hu : 0<u := bit_pos _
  have twice : 2*u=bit k := by dsimp only [u]; rw [Theorem6.bit_succ]; ring
  have gridP : EnxLimit.Grid P k := window_parent_grid iv fr
  have anchor := ref_resolves_anchor iv fr
  have vb := Band.base_add_one_le iv
  have eq : (S v-v)/2^(n+1) = bit (hmax v+1+(n+1)) := by
    dsimp only [S]; rw [add_sub_cancel_left]; unfold gapOf bit; rw [pow_add]; ring
  have step : bit k ≤ (S v-v)/2^(n+1) := by rw [eq]; apply Theorem6.bit_le; dsimp [k,r]; omega
  have room : P-1+2*u < S v := by linarith [iv.2.2.2.2.2]
  constructor
  · rintro ⟨F,G,s,_,_,height⟩
    have b := (Splits.fuse_lb s.left s.right s.valid s.value.symm).2.1
    omega
  · intro big
    obtain ⟨x,y,s,gx,gy⟩ := (midpoint_pair_iff iv fp fr).mpr big
    have zz : P+bit (hmax r+3)=z := by
      change P+bit (k+1+1)=P+bit (k+1)/2; rw [Theorem6.bit_succ]
    change Split (P+bit (hmax r+3)) x y at s
    rw [zz] at s
    have make (a b : ℚ) (sp : Split z a b) (gb : EnxLimit.Grid b k) : TallParentPair P r := by
      have sum : a-u+b = P+P-1 := by dsimp only [z] at sp; linarith [sp.value]
      have ga : EnxLimit.Grid (a-u) k := by
        convert gSub (gSub (gAdd gridP gridP) (gOne k)) gb using 1; linarith
      have side (X Y : ℚ) (ss : Split z X Y) : S v ≤ X := by
        have leg := abs_lt.mp ss.valid
        have val := ss.value
        dsimp only [z] at val
        by_contra! bad
        exact (succ_eq iv.1).2 _ ss.left ⟨by linarith,bad⟩
      have alo := side a b sp
      have blo := side b a sp.swap
      have val := sp.value
      dsimp only [z] at val
      have nonneg : 0 ≤ a-u := by linarith [iv.1.nonneg]
      have fa := Shape.rounded sp.left ga nonneg (by change a-u-bit k<a; linarith)
        (by change a<a-u+bit k; linarith)
      have height : hmax r < hmax (a-u) := by
        by_contra! small
        have gap : u < gapOf (a-u) := Theorem6.bit_lt (by dsimp [k]; omega : hmax (a-u)+1<k+1)
        exact (succ_eq fa).2 _ sp.left ⟨by linarith,by change a<a-u+gapOf (a-u); linarith⟩
      exact ⟨a-u,b,⟨fa,sp.right,by rw [abs_lt]; constructor <;> linarith,by linarith⟩,ga,gb,height⟩
    rcases grid_parity (k := k) gx with even | odd
    · exact make y x s.swap even
    · have val := s.value
      dsimp only [z] at val
      have ge : EnxLimit.Grid y k := by
        convert gSub (gSub (gAdd gridP gridP) (gOne k)) odd using 1; dsimp only [u] at *; linarith
      exact make x y s ge

theorem first_parent_grid_test : TallParentPair (3073/1024) (6145/2048) ↔
    MidpointPair (3073/1024) (6145/2048) := by
  have fr := membership frontier_occ frontier_window (fun t ft lt => good_first_band ⟨t,ft⟩ lt)
  simpa only [frontier_reference] using (tall_parent_pair_iff frontier_window frontier_occ fr).trans
    (midpoint_pair_iff frontier_window frontier_occ fr).symm

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.tall_parent_pair_iff
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_parent_grid_test
