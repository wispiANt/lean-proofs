module

public import EH26.JointSources

/-! Following the parameter and experiment proofs with different
quantifiers. Uniformity in m here allows the witness and its series
precision to be chosen together on a single good instance. -/

@[expose] public section
namespace EH26.Joint
open EH25.Opt EH26.Extract

theorem ready {k b A S : Nat} {ε ρ : Rat} (hk : 8 ≤ k) (pe : 0 < ε)
    (hρ : Param.Keeps k b (cap k) ρ) (n C K : Nat) :
    Param.Eventually fun d => ∀ m, 0 < m → Param.Accurate S A m ε →
      Param.Raw k n m d S A C K ε ρ → Nonempty (Registers.Ready k n m d b ε) := by
  have v := (Param.exposure_small (cap k) S C).small
    (Param.quotient_pos pe (by decide : (0:Rat) < 2))
  apply (((Param.grid_ready (cap k)).and v).and (Param.pruning hk hρ S C K)).map
  intro d e m hm acc w
  letI := w.eq
  obtain ⟨⟨⟨hd,g⟩,h⟩,l⟩ := e
  have q := w.band_count hk hd
  exact ⟨⟨w.X,w.I,w.eq,w.a,w.p,w.q,w.R,w.data,w.r,w.sampled.bits,hd,hm,w.used,
    w.sampled.selection,cap k,A,Param.peak (cap k) d,Param.peak_bound _ q,w.exits,w.few,
    Param.slack w.exits w.sampled w.clock hd q g w.costs h acc,l w.q q _ _ w.cuts⟩⟩

def Experiments := CheapLevels fun k z =>
  ∀ b n : Nat, 0 < b → 0 < n → ∀ M D : Nat, ∃ d ≥ D, Geo.scale (2^d) ≤ z ∧
    ∃ m ≥ M, ∃ ε : Rat, 0 < ε ∧ ε ≤ tol k ∧ Nonempty (Experiment k n m d b ε)

theorem experiments (h : Witnesses) : Experiments := by
  intro k hk z cheap small b n pb pn M D
  have hk' : 8 ≤ k := by omega
  obtain ⟨ρ,e,G,Z,p,_,r,t,A,s⟩ := h k hk z cheap small b n pb pn
  obtain ⟨ε,pe,ue,T⟩ := Param.choose_tolerance hk' t.slots
  obtain ⟨N,g⟩ := Param.series_choice A p t.pos
  obtain ⟨L,u,acc⟩ := Param.accuracy ((k-1)*Z) A (N+M) pe
  obtain ⟨C,K,f⟩ := s L
  obtain ⟨E,run⟩ := ready (S:=(k-1)*Z) (A:=A) hk' pe r n C K
  obtain ⟨F,big⟩ := Param.source_large k G
  obtain ⟨d,hd,cost,S,m,l,pm,⟨w⟩⟩ := f (D+E+F+1)
  have a := w.raw hk' (by omega) (big d (by omega) S) t (g m (by omega)) T
  obtain ⟨q⟩ := run d (by omega) m pm (acc m l).2 a
  exact ⟨d,by omega,cost,m,by omega,ε,pe,ue,⟨q.input.experiment⟩⟩

theorem supply (h : Experiments) : CheapLevels Supply := by
  intro k hk z cheap small N M
  have hk' : 8 ≤ k := by omega
  obtain ⟨n,p,l,t⟩ := Extract.choose hk' N
  obtain ⟨b,pb,tiny⟩ := Extract.uniform hk'
  obtain ⟨B,_,pos,u⟩ := Log.huge _ 5 (tol_pos hk') 0
  obtain ⟨d,hd,cost,m,hm,ε,pe,fine,⟨E⟩⟩ :=
    h k hk z cheap small b n pb p (M+b) B
  obtain ⟨x,v,r⟩ := E.pick hk' pe
  have a := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hd)
    (Rat.le_of_lt (tol_pos hk'))
  have w := (E.atClass x).suitable hk' pb (by omega) (by omega)
    (Rat.le_trans (Rat.le_of_lt u) a) tiny fine v r
  have good : (E.atClass x).P.Good m z := by
    refine ⟨w.size,w.stages,?_⟩
    have := w.tariffBound
    have := tol_eq k
    have := tol_pos hk'
    have := step_pos hk
    rw [show min z (1/2) = z from if_pos (by grind)]
    grind
  obtain ⟨xs,s⟩ := (E.atClass x).P.sample hk' (by omega) p l w.sparse good
  exact ⟨m,by omega,_,xs,(E.atClass x).P.tiny p t hk',s⟩

theorem lift (h : Witnesses) : Lift := by
  intro k hk z cheap small
  exact Extract.answer (by omega) (Rat.le_trans (by decide +kernel) (Geo.eighth _ small))
    (supply (experiments h) k hk z cheap small)

theorem samples_lift (h : Samples) : Lift := lift (samples_witnesses h)

end EH26.Joint
