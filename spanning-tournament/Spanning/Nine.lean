module

public import Spanning.NineBlocks
public import Spanning.NineFlex
public import Spanning.NineModel
public import Spanning.Rotate
public import Spanning.Transport

@[expose] public section
namespace Spanning

set_option maxHeartbeats 2000000 in
/-- Rotate the blocks so the flexible triangle is at indices 0,3,6. -/
theorem bangJensenJordan_four_nine {D : Digraph 9} (d : Semicomplete D) (h : Strong D 7) :
    ∃ T : Digraph 9, Tournament T ∧ Subgraph T D ∧ Strong T 4 := by
  obtain ⟨T,m⟩ := exists_minimum d
  by_cases good : Strong T 4
  · exact ⟨T,m.1,m.2.1,good⟩
  have reg := minimum_regular (k := 4) (by decide) rfl d h m
  obtain ⟨A,B,C,na,nb,nc,la,lb,lc,ab,bc,ca⟩ := nine_blocks m.1 reg good
  obtain ⟨x,hx,y,hy,z,hz,yx,zy,xz⟩ := nine_flex d h m.1 m.2.1 na nb nc la lb lc ab bc ca
  have out := fun v => (reg v).2
  obtain ⟨u,hu,v,hv,xu,uv,vx⟩ := rotate_block m.1 out na nb la lb ab hx
  obtain ⟨p,hp,q,hq,yp,pq,qy⟩ := rotate_block m.1 out nb nc lb lc bc hy
  obtain ⟨i,hi,j,hj,zi,ij,jz⟩ := rotate_block m.1 out nc na lc la ca hz
  let f (a : Fin 9) := match a.val with
    | 0 => x | 1 => u | 2 => v
    | 3 => y | 4 => p | 5 => q
    | 6 => z | 7 => i | _ => j
  apply transport_model d model_tournament model_strong f
  have cases (a : Fin 9) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨
      a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by omega
  intro a b arc
  rcases cases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases cases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first
    | exfalso; revert arc; decide
    | exact yx
    | exact zy
    | exact xz
    | apply m.2.1 <;> first
      | assumption
      | apply ab <;> assumption
      | apply bc <;> assumption
      | apply ca <;> assumption

end Spanning
