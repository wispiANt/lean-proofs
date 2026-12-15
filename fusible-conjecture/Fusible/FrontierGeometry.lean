module

public import Fusible.GlobalReflectStrip
public import Fusible.EndpointIndex
public import Fusible.FrontierShift

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos)
noncomputable section

abbrev Z0 : ℚ := 1025/512
abbrev W : ℚ := bit 11

/-- Both floors form a complementary pair on the original diagonal. -/
def FrontierCoarseFloors (F G u : ℚ) : Prop :=
  ∃ a b, Z0≤a ∧ Z0≤b ∧ a≤3 ∧ b≤3 ∧ EnxLimit.Grid a 11 ∧ EnxLimit.Grid b 11 ∧
    a+b=2*P-1 ∧ a≤F ∧ b≤G ∧ (F-a)+(G-b)=2*u

/-- For every sufficiently small positive displacement the same indexed rectangles
cover all ordered high splits except those directly above a coarse grid pair. -/
theorem shifted_frontier_split_cases {F G u : ℚ} (dp : 0<u) (room : 2*u<W)
    (sp : Split (P+u) F G) (ord : F≤G) (fl : Z0≤F) (gl : Z0≤G) :
    FrontierCoarseFloors F G u ∨
      ∃ A B, EndpointRectangle A B ∧ A-W<F ∧ F<A ∧ B-W<G ∧ G<B ∧
        F+G=A+B-W+2*u := by
  let L : ℚ := 10244/2048
  have wd : 0<W := bit_pos _
  have numw : W=(1/2048:ℚ) := by norm_num [bit]
  have gs : EnxLimit.Grid L 11 := ⟨10244,by norm_num [L]⟩
  have gz : EnxLimit.Grid Z0 11 := ⟨4100,by norm_num [Z0]⟩
  have g3 : EnxLimit.Grid (3:ℚ) 11 := ⟨6144,by norm_num⟩
  have three : L-Z0=3 := by norm_num [L,Z0]
  have sum : F+G=L+2*u := by dsimp only [P,L]; linarith [sp.value]
  obtain ⟨a,b,ga,gb,al,au,bl,bu,both⟩ := shifted_grid_floor_dichotomy sum gs dp.le room
  have floor_low {x v : ℚ} (gx : EnxLimit.Grid x 11) (vlow : Z0≤v) (hi : v<x+W) : Z0≤x := by
    by_contra! bad
    have step := gStep gx gz bad
    change x+W≤Z0 at step
    linarith
  have abot := floor_low ga fl au
  have bbot := floor_low gb gl bu
  have floor_top {x v t : ℚ} (gx : EnxLimit.Grid x 11) (xlo : x≤v) (oth : Z0≤t) (eq : v+t=L+2*u) : x≤3 := by
    by_contra! bad
    have step := gStep g3 gx bad
    change 3+W≤x at step
    linarith
  have atop := floor_top ga al gl sum
  have btop := floor_top gb bl fl (by linarith)
  rcases both with prev|coarse
  · let A := a+W
    let B := b+W
    have aA : A-W<F := by
      change a+W-W<F
      by_contra! h
      linarith
    have bB : B-W<G := by
      change b+W-W<G
      by_contra! h
      linarith
    have gA : EnxLimit.Grid A 11 := gAdd ga (gPow _ _ le_rfl)
    have gB : EnxLimit.Grid B 11 := gAdd gb (gPow _ _ le_rfl)
    have ordA : A≤B := by
      by_contra! h
      have s := gStep gB gA h
      change B+W≤A at s
      dsimp only [A,B] at s
      linarith
    have topB : B≤3 := by dsimp only [B]; linarith
    have balance : A+B=10245/2048 := by dsimp only [A,B,L] at prev ⊢; linarith
    have rect : EndpointRectangle A B :=
      ⟨gA,gB,by change Z0<a+W; linarith,ordA,topB,balance,
        grid_open_left_limit gA sp.left aA au,grid_open_left_limit gB sp.right bB bu⟩
    exact Or.inr ⟨A,B,rect,aA,au,bB,bu,by dsimp only [A,B]; linarith⟩
  · have balance : a+b=2*P-1 := by dsimp only [P,L] at coarse ⊢; linarith
    exact Or.inl ⟨a,b,abot,bbot,atop,btop,ga,gb,balance,al,bl,by linarith⟩

end
end FusibleNumber.TheoremC.HeightBridge.EB
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.shifted_frontier_split_cases
