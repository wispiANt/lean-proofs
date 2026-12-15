module

public import Fusible.ExactRankThree

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

private theorem exception_tree_value {x : ℚ} {n : ℕ} (t : FusH x n) : x≤(n:ℚ)/2 := by
  induction t with
  | zero => norm_num
  | fuse a b i j _ _ _ ha hb =>
    have il : (i:ℚ)≤(max i j:ℕ) := by exact_mod_cast le_max_left i j
    have jl : (j:ℚ)≤(max i j:ℕ) := by exact_mod_cast le_max_right i j
    push_cast at il jl ⊢
    linarith

/-- In a strict interior window the canonical input's deficit is positive,
smaller than the window scale, and grows under the forward map when
measured from the right edge. -/
theorem interior_deficit_geometry {v x : ℚ} {n : ℕ}
    (lo : Theorem6.edge v n<x) (hi : x<Theorem6.edge v (n+1)) :
    let k := hmax v+1+n
    let δ := v+1-ref x v n
    0<δ ∧ δ<bit k ∧ S v+1-x=(bit k+δ)/2 := by
  intro k δ
  have loEq : Theorem6.edge v n=S v+1-bit k := by
    rw [Theorem6.edge_eq]
    unfold Theorem6.Z S gapOf bit k
    ring
  have hiEq : Theorem6.edge v (n+1)=S v+1-bit k/2 := by
    rw [Theorem6.edge_eq,show hmax v+1+(n+1)=k+1 by unfold k; omega,Theorem6.bit_succ]
    unfold Theorem6.Z S gapOf bit k
    ring
  have r : ref x v n=2*x-1-(Z v-bit k) := Theorem6.partner_eq v x n
  rw [loEq] at lo
  rw [hiEq] at hi
  unfold δ
  rw [r]
  unfold S Z at *
  exact ⟨by linarith,by linarith,by ring⟩

/-- An initial deficit of at least 2^-(p-1) puts an explicit bound on
the window exponents along a subsequent strict interior exception path. -/
theorem interior_exception_scale {v x : ℚ} {n p : ℕ}
    (lo : Theorem6.edge v n<x) (hi : x<Theorem6.edge v (n+1))
    (initial : bit (p-1)≤v+1-ref x v n) : hmax v+1+n≤p-2 := by
  have h := (interior_deficit_geometry lo hi).2.1
  change v+1-ref x v n<bit (hmax v+1+n) at h
  have l : hmax v+1+n<p-1 := by
    by_contra! bad
    exact (not_lt_of_ge (Theorem6.bit_le bad)) (initial.trans_lt h)
  omega

private theorem height_two_of_base {v : ℚ} (fv : IsFusible v) (one : 1≤v) : 2≤hmax v := by
  by_contra! h
  have c : (hmax v:ℚ)≤1 := by exact_mod_cast (show hmax v≤1 by omega)
  linarith [exception_tree_value (fusH_hmax fv)]

/-- The rank-four one-bit seed below two has no strict interior image
in a window based at or above one. -/
theorem rank_four_exception_no_interior_image {v x : ℚ} {n : ℕ} (fv : IsFusible v) (one : 1≤v)
    (lo : Theorem6.edge v n<x) (hi : x<Theorem6.edge v (n+1))
    (seed : ref x v n=15/8) : False := by
  have hl := height_two_of_base fv one
  have bound := interior_exception_scale (p := 4) lo hi (by
    rw [seed]
    change (1/8:ℚ)≤v+1-15/8
    linarith)
  omega

/-- The rank-five one-bit seed below two has only one possible strict
interior image in a window based at or above one. -/
theorem rank_five_exception_interior_image {v x : ℚ} {n : ℕ} (fv : IsFusible v) (one : 1≤v)
    (lo : Theorem6.edge v n<x) (hi : x<Theorem6.edge v (n+1))
    (seed : ref x v n=31/16) : x=65/32 := by
  have hl := height_two_of_base fv one
  have bound := interior_exception_scale (p := 5) lo hi (by
    rw [seed]
    change (1/16:ℚ)≤v+1-31/16
    linarith)
  have hn : n=0 := by omega
  have hh : hmax v=2 := by omega
  have vx := exception_tree_value (fusH_hmax fv)
  rw [hh] at vx
  norm_num at vx
  have ve : v=1 := le_antisymm vx one
  rw [ve,hn] at seed
  unfold ref partner S at seed
  rw [R2.gapOf_one] at seed
  norm_num at seed
  linarith

/-- The rank-five exceptional image above two has no further strict
interior image. -/
theorem rank_five_exception_image_terminal {v x : ℚ} {n : ℕ} (fv : IsFusible v)
    (lo : Theorem6.edge v n<x) (hi : x<Theorem6.edge v (n+1))
    (seed : ref x v n=65/32) : False := by
  have geom := interior_deficit_geometry lo hi
  change 0<v+1-ref x v n ∧ v+1-ref x v n<bit (hmax v+1+n) ∧ _ at geom
  rw [seed] at geom
  have vgt : (1:ℚ)<v := by linarith [geom.1]
  have lower : (9/8:ℚ)≤v := by
    by_contra! small
    have gap := (succ_eq R2.one_fus).2 v fv
    refine gap ⟨vgt,?_⟩
    change v<1+gapOf 1
    rw [R2.gapOf_one]
    linarith
  have vHeight : 3≤hmax v := by
    by_contra! small
    have val := exception_tree_value (fusH_hmax fv)
    have cap : (hmax v:ℚ)≤2 := by exact_mod_cast (show hmax v≤2 by omega)
    linarith
  have bs : bit (hmax v+1+n)≤bit 4 := Theorem6.bit_le (by omega)
  change bit (hmax v+1+n)≤(1/16:ℚ) at bs
  linarith [geom.2.1]

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.interior_deficit_geometry
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.interior_exception_scale
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.rank_four_exception_no_interior_image
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.rank_five_exception_interior_image
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.rank_five_exception_image_terminal
