module

public import EH26.JointBudget

/-! Effective geometric input reduced to a uniform gain bound and
one small total loss threshold. The latter can be met at any rate. -/

@[expose] public section
namespace EH26.Joint
open EH25.Opt Erdos838.Core Cells.Grid

theorem flexible_experiments (h : Flexible) : Experiments := by
  intro k hk z cheap small b n pb pn M D
  have hk' : 8 ≤ k := by omega
  obtain ⟨ρ,e,G,Z,p,_,r,t,s⟩ := h k hk z cheap small b n pb pn
  obtain ⟨δ,pδ,low⟩ := tolerance hk' b
  obtain ⟨ε,pe,ue,T⟩ := Param.choose_tolerance hk' t.slots
  obtain ⟨N,g⟩ := Param.series_choice (2*cap k) p t.pos
  obtain ⟨L,u,acc⟩ := Param.accuracy ((k-1)*Z) (2*cap k) (N+M) pe
  obtain ⟨C,K,q⟩ := s δ pδ L
  obtain ⟨C',_,R,absorb⟩ := Param.absorb (cap k) C
  obtain ⟨E,run⟩ := free_ready hk' pe pδ r low n ((k-1)*Z) (2*cap k) C' K
  obtain ⟨d,hd,cost,S,m,l,W,o,w,f,bound,loss⟩ := q (D+E+R+1)
  obtain ⟨pm,marg⟩ := acc m l
  have fee := Rat.le_trans bound (absorb d (by omega) _ o.small)
  obtain ⟨v,fees,sparse⟩ := ledger f pm fee loss
  have fit : G ≤ S.F.q := by rw [← o.source]; exact o.fit
  let a := v.raw hk' (by omega) fit t (g m (by omega)) T
  obtain ⟨res⟩ := run d (by omega) m _ pm marg a fees sparse
  exact ⟨d,by omega,cost,m,by omega,ε,pe,ue,⟨res.input.experiment⟩⟩

theorem flexible_lift (h : Flexible) : Lift := by
  intro k hk z cheap small
  exact Extract.answer (by omega) (Rat.le_trans (by decide +kernel) (Geo.eighth _ small))
    (supply (flexible_experiments h) k hk z cheap small)

theorem of_samples (h : Samples) : Flexible := by
  intro k hk z cheap small b n pb pn
  obtain ⟨ρ,e,G,Z,p,a,r,t,s⟩ := h k hk z cheap small b n pb pn
  refine ⟨ρ,e,G,Z,p,a,r,t,?_⟩
  intro δ pδ M
  obtain ⟨C,K,q⟩ := s M
  obtain ⟨B,grid⟩ := Param.grid_ready (cap k)
  obtain ⟨E,err⟩ := Param.cheap_limit (cap k) ((k-1)*Z) C K pδ
  refine ⟨C,K,?_⟩
  intro D
  obtain ⟨d,hd,cost,S,m,l,o,w,⟨f⟩⟩ := q (D+B+E)
  refine ⟨d,by omega,cost,S,m,l,C,o,w,f,o.gain,?_⟩
  obtain ⟨pd,g⟩ := grid d (by omega)
  have u := Param.trunc_bound (cap k) pd o.small g
  have v := f.tests.budget
  have i := f.tests.small
  have j := err d (by omega)
  have x := Rat.mul_nonneg (Rat.natCast_nonneg (a:=cap k))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Param.lpos d)))
  have y := Rat.mul_nonneg (Rat.natCast_nonneg (a:=(k-1)*Z))
    (Geo.Words.Game.Marker.precision_range (Cells.Scale.scale K (cap k) ((k-1)*Z) d)).1
  clear grid q s err
  simp only [Laws.scale,Param.cutError,Rat.div_def] at u v i j
  grind

end EH26.Joint
