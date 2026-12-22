module

public import EH26.JointLow
public import EH26.LawsRealize

/-! A near-minimizing dyadic sequence may be chosen separately for
each set of budgets. One source and one successful sample suffice there.
The evaluator precision may depend on the particular dyadic exponent. -/

@[expose] public section
namespace EH26.Joint
open EH25.Opt

def CheapLevels (P : Nat → Rat → Prop) :=
  ∀ k, 100 ≤ k → ∀ z, z+11*step k ≤ 1/2 → Geo.tests.aboveInf z → P k z

def Choices (k : Nat) (P : Rat → Nat → Nat → Prop) :=
  ∀ b n : Nat, 0 < b → 0 < n →
    ∃ ρ e : Rat, ∃ G Z : Nat, 0 < ρ ∧ ρ ≤ 1 ∧ Param.Keeps k b (cap k) ρ ∧
      Param.Choice k n (cap k) ρ e G Z ∧ P ρ G Z

def Witnesses := CheapLevels fun k z => Choices k fun ρ G Z =>
  ∃ A : Nat, ∀ M : Nat, ∃ C K : Nat, ∀ D : Nat, ∃ d ≥ D, Geo.scale (2^d) ≤ z ∧
    ∃ S : Band.Source k d, ∃ m ≥ M, ∃ hm : 0 < m,
      Nonempty (Param.Witness S hm ρ G Z A C K)

/-- In contrast to Laws.Construction, a construction here can adapt
the source, m, ordinary process and choice of sample to the size d. -/
def Samples := CheapLevels fun k z => Choices k fun ρ G Z =>
  ∀ M : Nat, ∃ C K : Nat, ∀ D : Nat, ∃ d ≥ D, Geo.scale (2^d) ≤ z ∧
    ∃ S : Band.Source k d, ∃ m ≥ M, ∃ o : Laws.Ordinary S ρ G Z K C,
      ∃ w : o.s.Sample, Nonempty (o.Finish w m)

theorem samples_witnesses (h : Samples) : Witnesses := by
  intro k hk z cheap small b n pb pn
  obtain ⟨ρ,e,G,Z,p,u,r,t,s⟩ := h k hk z cheap small b n pb pn
  refine ⟨ρ,e,G,Z,p,u,r,t,2*cap k,?_⟩
  intro M
  obtain ⟨C,K,q⟩ := s (M+1)
  obtain ⟨C',le,E,absorb⟩ := Param.absorb (cap k) C
  refine ⟨C',K,?_⟩
  intro D
  obtain ⟨d,hd,cost,S,m,hm,o,w,⟨f⟩⟩ := q (D+E)
  exact ⟨d,by omega,cost,S,m,by omega,by omega,
    f.witness _ le (absorb d (by omega) _ (Param.source_bounds S).2)⟩

theorem choices {k : Nat} {P : Rat → Nat → Nat → Prop} (hk : 8 ≤ k)
    (h : ∀ ρ : Rat, 0 < ρ → ρ ≤ 1 → ∀ G Z, 0 < G → 0 < Z → P ρ G Z) :
    Choices k P := by
  intro b n _ _
  obtain ⟨ρ,p,u,r⟩ := Param.retention hk b (cap k)
  obtain ⟨e,G,Z,s⟩ := Param.choose k n (cap k) p
  exact ⟨ρ,e,G,Z,p,u,r,s,h ρ p u G Z s.groups s.slots⟩

theorem cheap_source {k G : Nat} {z : Rat} (h : Geo.tests.aboveInf z)
    (D : Nat) : ∃ d ≥ D, Geo.scale (2^d) ≤ z ∧ ∃ S : Band.Source k d, G ≤ S.F.q := by
  obtain ⟨w,lt,c⟩ := (Geo.dyadic_above z).mp h
  obtain ⟨E,large⟩ := Param.source_large k G
  obtain ⟨d,hd,t⟩ := c (D+E+Band.threshold (mBase k))
  obtain ⟨S⟩ := Band.Source.exists_source k d (by omega)
  exact ⟨d,by omega,Rat.le_trans t (Rat.le_of_lt lt),S,large d (by omega) S⟩

theorem of_realizable (h : Param.Realizable) : Witnesses := by
  intro k hk z _ small
  apply choices (by omega)
  intro ρ p u G Z g s
  obtain ⟨A,r⟩ := h k (by omega) ρ p u G Z g s
  refine ⟨A,?_⟩
  intro M
  obtain ⟨m,l,pm,C,K,E,f⟩ := r M
  refine ⟨C,K,?_⟩
  intro D
  obtain ⟨d,hd,cost,S,g⟩ := cheap_source (k:=k) (G:=G) small (D+E)
  exact ⟨d,by omega,cost,S,m,l,pm,f d (by omega) S g⟩

theorem of_construction (h : Laws.Construction) : Samples := by
  intro k hk z _ small
  apply choices (by omega)
  intro ρ p u G Z g s M
  obtain ⟨m,l,_,C,K,E,f⟩ := h k (by omega) ρ p u G Z g s M
  refine ⟨C,K,?_⟩
  intro D
  obtain ⟨d,hd,cost,S,g⟩ := cheap_source (k:=k) (G:=G) small (D+E)
  obtain ⟨o,v⟩ := f d (by omega) S g
  obtain ⟨w⟩ := o.s.exists_sample
  exact ⟨d,by omega,cost,S,m,l,o,w,v w⟩

end EH26.Joint
