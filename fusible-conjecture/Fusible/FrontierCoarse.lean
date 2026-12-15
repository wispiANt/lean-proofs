module

public import Fusible.UniformFrontierCenters
public import Fusible.FrontierGeometry
public import Fusible.FrontierTest

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

abbrev D11 : ℚ := 6143/2048
abbrev W₀ : ℚ := 4101/2048

private theorem early_floor_no_move {W s : ℚ} (g : EnxLimit.Grid W 11)
    (lo : (2:ℚ)≤W) (hi : W≤D10) (sp : 0<s) (su : s<512*gapOf R) :
    ¬ IsFusible (W+s) :=
  frontier_uniform_early_vacant lo hi (gUp g (by decide)) sp su

/-- A positive displacement smaller than 256 reference gaps leaves only
one possible complementary 11-grid pair. The early operand stays fixed. -/
theorem frontier_complementary_floor_forms {u F G X Y : ℚ}
    (sp : Split (P+u) F G) (pos : 0<u) (small : u<256*gapOf R)
    (gx : EnxLimit.Grid X 11) (gy : EnxLimit.Grid Y 11)
    (lx : Z0≤X) (ly : Z0≤Y) (bal : X+Y=2*P-1)
    (xf : X≤F) (yg : Y≤G) :
    (F=W₀ ∧ G=D11+2*u) ∨ (G=W₀ ∧ F=D11+2*u) := by
  have orient {A B f g : ℚ} (s : Split (P+u) f g)
      (gA : EnxLimit.Grid A 11) (gB : EnxLimit.Grid B 11)
      (a0 : Z0≤A) (b0 : Z0≤B) (sum : A+B=2*P-1)
      (af : A≤f) (bg : B≤g) (early : A≤D10) : f=W₀ ∧ g=D11+2*u := by
    have delta : (f-A)+(g-B)=2*u := by
      have val := s.value
      change (f+g+1)/2=P+u at val
      linear_combination 2*val-sum
    change (1025/512:ℚ)≤A at a0
    change (1025/512:ℚ)≤B at b0
    have ae : f=A := by
      by_contra! ne
      have fp : IsFusible (A+(f-A)) := by simpa using s.left
      exact early_floor_no_move gA (by linarith) early (by linarith [lt_of_le_of_ne af (Ne.symm ne)])
        (by linarith) fp
    have ge : g=B+2*u := by linarith
    have fg : IsFusible (B+2*u) := ge ▸ s.right
    have be : B=D11 := by
      have big : D10<B := by
        by_contra! low
        exact early_floor_no_move gB (by linarith) low (by linarith) (by linarith) fg
      have up : B≤3 := by change (1025/512:ℚ)≤A at a0; norm_num [P] at sum; linarith
      obtain ⟨j,hj⟩ := gB
      norm_num at hj
      have lo : 6143≤j := by
        change (3071/1024:ℚ)<B at big
        have lj : (6142:ℤ)<j := by exact_mod_cast (show (6142:ℚ)<j by linarith)
        omega
      have hi : j≤6144 := by exact_mod_cast (show (j:ℚ)≤6144 by linarith)
      interval_cases j
      · dsimp only [D11]; linarith
      · exfalso
        have b3 : B=3 := by linarith
        rw [b3] at fg
        exact frontier_uniform_three_vacant (by linarith) (by linarith) fg
    constructor
    · dsimp only [W₀]
      rw [be] at sum
      norm_num [P,D11] at sum
      linarith
    · rwa [be] at ge
  by_cases early : X≤D10
  · exact Or.inl (orient sp gx gy lx ly bal xf yg early)
  · exact Or.inr (orient sp.swap gy gx ly lx (by linarith) yg xf (by
      change ¬ X≤(3071/1024:ℚ) at early
      change Y≤(3071/1024:ℚ)
      norm_num [P] at bal
      linarith))

private theorem small_is_local {u : ℚ} (hu : u<256*gapOf R) : u<1/16384 := by
  have h : 24≤hmax R+1 := by have hp := first_ref_height_lower; change 715≤hmax R at hp; omega
  have gap : gapOf R≤(1/16777216:ℚ) := by
    change bit (hmax R+1)≤1/16777216
    exact (Theorem6.bit_le h).trans_eq (by norm_num [bit])
  linarith

private theorem reference_window {u : ℚ} (pos : 0<u) (small : u<1/16384) :
    InIv 2 (S 2) (R+u) 1 := by
  have g2 : gapOf (2:ℚ)=1/1024 := by unfold gapOf; rw [Theorem6.LemmaT.hmax_two]; norm_num
  apply iv_of Band.two_limit'.1 <;> rw [g2] <;> norm_num [R] <;> linarith

private theorem reference_window_affine (u : ℚ) : ref (R+u) 2 1=D11+2*u := by
  have g2 : gapOf (2:ℚ)=1/1024 := by unfold gapOf; rw [Theorem6.LemmaT.hmax_two]; norm_num
  unfold ref partner S
  rw [g2]
  norm_num [R,D11]
  ring

private theorem occupied_reference_and_height {u d : ℚ} (ih : IH (P+u))
    (pos : 0<d) (small : d<1/16384) (less : R+d<P+u)
    (fd : IsFusible (D11+2*d)) :
    IsFusible (R+d) ∧ hmax (R+d)=hmax (D11+2*d)+1 := by
  have iv := reference_window pos small
  have hlo : Theorem6.edge 2 1≤R+d := by
    simpa [Theorem6.edge,Theorem6.S,S,sub_self,add_sub_cancel_left] using iv.2.2.2.2.1
  have hhi : R+d<Theorem6.edge 2 (1+1) := by
    simpa [Theorem6.edge,Theorem6.S,S,sub_self,add_sub_cancel_left] using iv.2.2.2.2.2
  have fr : IsFusible (R+d) := by
    apply Theorem6.inverse_window iv.1 hlo hhi
    change IsFusible (ref (R+d) 2 1)
    rwa [reference_window_affine]
  have height := (ih (R+d) fr less _ _ _ iv).2
  change hmax (R+d)=hmax (ref (R+d) 2 1)+1 at height
  rw [reference_window_affine] at height
  exact ⟨fr,height⟩

/-- An occupied shifted word center on the 11-grid is priced by the shifted
reference. The only possible centers are the reference and the point one
11-grid step below three. -/
theorem frontier_word_center_height {u W : ℚ}
    (pos : 0<u) (small : u<256*gapOf R) (ih : IH (P+u))
    (double : ∀ {d : ℚ}, 0<d → d<256*gapOf R → IsFusible (R+d) →
      IsFusible (R+2*d) ∧ hmax (R+2*d)=hmax (R+d))
    (lo : (2:ℚ)≤W) (hi : W≤R) (grid : EnxLimit.Grid W 11) (occ : IsFusible (W+u)) :
    hmax (W+u)≤hmax (R+2*u) := by
  by_cases early : W≤D10
  · exact False.elim (early_floor_no_move grid lo early pos (by linarith) occ)
  obtain ⟨j,hj⟩ := grid
  norm_num at hj
  have jl : 6143≤j := by
    change ¬ W≤(3071/1024:ℚ) at early
    have jl : (6142:ℤ)<j := by exact_mod_cast (show (6142:ℚ)<j by linarith)
    omega
  have ju : j≤6145 := by
    change W≤(6145/2048:ℚ) at hi
    exact_mod_cast (show (j:ℚ)≤6145 by linarith)
  interval_cases j
  · have w : W=D11 := by change W=(6143/2048:ℚ); linarith
    rw [w] at occ ⊢
    have occ' : IsFusible (D11+2*(u/2)) := by convert occ using 1; ring
    have half : 0<u/2 := by linarith
    have s : u/2<256*gapOf R := by linarith
    have rp : R+u/2<P+u := by dsimp only [R,P]; linarith
    obtain ⟨f,h⟩ := occupied_reference_and_height ih half (small_is_local s) rp occ'
    have ⟨fu,he⟩ := double half s f
    rw [show 2*(u/2)=u by ring] at fu he h
    have h2 := (double pos small fu).2
    omega
  · have w : W=3 := by linarith
    rw [w] at occ
    exact False.elim (frontier_uniform_three_vacant pos (by linarith) occ)
  · have w : W=R := by change W=(6145/2048:ℚ); linarith
    rw [w] at occ ⊢
    exact ((double pos small occ).2.symm).le

/-- Complementary coarse floors satisfy the full operand height bound.
The only comparison that still uses a finer displacement is the monotonicity
between `R+u` and `R+2*u` when the former is occupied. -/
theorem frontier_complementary_floor_heights {u F G X Y : ℚ}
    (sp : Split (P+u) F G) (pos : 0<u) (small : u<256*gapOf R) (ih : IH (P+u))
    (double : IsFusible (R+u) → hmax (R+u)≤hmax (R+2*u))
    (gx : EnxLimit.Grid X 11) (gy : EnxLimit.Grid Y 11)
    (lx : Z0≤X) (ly : Z0≤Y) (bal : X+Y=2*P-1)
    (xf : X≤F) (yg : Y≤G) : hmax F≤hmax (R+2*u) ∧ hmax G≤hmax (R+2*u) := by
  have tiny := small_is_local small
  have fu : IsFusible (P+u) := sp.value ▸ IsFusible.fuse _ _ sp.left sp.right sp.valid
  have parent : InIv (2049/1024) (S (2049/1024)) (P+u) 0 :=
    frontier_first_strip (by linarith) (by linarith)
  have fR := membership fu parent ih
  change IsFusible (ref (P+u) (2049/1024) 0) at fR
  rw [frontier_first_strip_affine,show P+u-P=u by ring] at fR
  have hR : hmax R<hmax (R+2*u) := right_grid_gain ih
    (show (1:ℚ)≤R by norm_num [R]) (show EnxLimit.Grid R 11 from ⟨6145,by norm_num [R]⟩)
    fR (by linarith) (by norm_num [bit]; linarith) (by norm_num [P,R]; linarith)
  have early (fw : IsFusible W₀) : hmax W₀≤hmax (R+2*u) := by
    have h := frontier_grid_price_23 fw (by norm_num [W₀]) (by norm_num [W₀,D10])
      (show EnxLimit.Grid W₀ 23 from ⟨16797696,by norm_num [W₀]⟩)
    change hmax W₀+156≤hmax R at h
    omega
  have late (fw : IsFusible (D11+2*u)) : hmax (D11+2*u)≤hmax (R+2*u) := by
    obtain ⟨fr,height⟩ := occupied_reference_and_height ih pos tiny (by norm_num [R,P]) fw
    have m := double fr
    omega
  rcases frontier_complementary_floor_forms sp pos small gx gy lx ly bal xf yg with ⟨ef,eg⟩|⟨eg,ef⟩
  · exact ⟨ef.symm ▸ early (ef ▸ sp.left),eg.symm ▸ late (eg ▸ sp.right)⟩
  · exact ⟨ef.symm ▸ late (ef ▸ sp.left),eg.symm ▸ early (eg ▸ sp.right)⟩

/-- Height bound for the complementary-floor output of the uniform rectangle
reduction. -/
theorem frontier_coarse_floors_height {u F G : ℚ}
    (sp : Split (P+u) F G) (pos : 0<u) (small : u<256*gapOf R) (ih : IH (P+u))
    (double : IsFusible (R+u) → hmax (R+u)≤hmax (R+2*u))
    (floors : FrontierCoarseFloors F G u) : hmax F≤hmax (R+2*u) ∧ hmax G≤hmax (R+2*u) := by
  obtain ⟨X,Y,_,_,xt,yt,gx,gy,bal,xf,yg,_⟩ := floors
  have low : 2*P-1-3=Z0 := by norm_num [P,Z0]
  exact frontier_complementary_floor_heights sp pos small ih double gx gy (by linarith) (by linarith) bal xf yg

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_complementary_floor_forms
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_complementary_floor_heights

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_word_center_height

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.frontier_coarse_floors_height
