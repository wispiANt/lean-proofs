module

public import Fusible.ExactRankThree
public import Fusible.UniformAssembly

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
noncomputable section

/-- A counterexample to the membership statement at this particular argument. -/
def MissingPartnerAt (q : ℚ) : Prop :=
  ∃ x y n, InIv x y q n ∧ ¬ IsFusible (partner x y q n)

/-- Every point of the open successor run after a first bad parent
projects strictly inside one and the same vacant reference gap. -/
theorem first_bad_parent_missing_run {p : ℚ} (fp : IsFusible p) (ih : IH p)
    (bad : ¬ Good p) : ∃ x y n, InIv x y p n ∧
      ∀ q, p<q → q<Z p → InIv x y q n ∧ ¬IsFusible (partner x y q n) := by
  classical
  unfold Good at bad
  push Not at bad
  obtain ⟨x,y,n,iv,wrong⟩ := bad
  let r := partner x y p n
  have fr : IsFusible r := membership fp iv ih
  have neq : hmax p ≠ hmax r+1 := wrong fr
  obtain ⟨c,d,ce,_,fc,_,dp,dm,hm,_,cg,dh,lo,hi⟩ := iv_facts iv
  have refp : r=2*p-1-c := by unfold r partner; rw [ce]; ring
  have legal : |c-r|<1 := by
    rw [abs_lt,refp]
    constructor <;> linarith [iv.2.2.1]
  have eq : p=(c+r+1)/2 := by linarith
  have hmin := (Splits.fuse_lb fc fr legal eq).2.2
  have close := SE1.gap_four_le (y := p) (z := r) (by omega)
  have positive := gapOf_pos p
  have rhi : r<x+1 := by linarith
  have roof : r+gapOf r≤x+1 := by
    by_contra! h
    exact (succ_eq fr).2 _ (add_one iv.1) ⟨rhi,h⟩
  refine ⟨x,y,n,iv,?_⟩
  intro q pq qz
  change q<p+2*gapOf p at qz
  have nextiv : InIv x y q n := by
    refine ⟨iv.1,iv.2.1,iv.2.2.1,iv.2.2.2.1,iv.2.2.2.2.1.trans pq.le,?_⟩
    rw [dh]
    linarith
  refine ⟨nextiv,?_⟩
  have affine : partner x y q n=r+2*(q-p) := by unfold r partner; ring
  rw [affine]
  intro f
  exact (succ_eq fr).2 _ f ⟨by linarith,by change r+2*(q-p)<r+gapOf r; linarith⟩

theorem first_bad_parent_successor {p : ℚ} (fp : IsFusible p) (ih : IH p)
    (bad : ¬ Good p) : MissingPartnerAt (S p) := by
  obtain ⟨x,y,n,_,run⟩ := first_bad_parent_missing_run fp ih bad
  have step := gapOf_pos p
  exact ⟨x,y,n,run _ (by unfold S; linarith) (by unfold S Z; linarith)⟩

/-- Any first missing partner occurs precisely one successor after the
least failure of the joint identity. The predecessor has left rank
at least four. -/
theorem first_missing_partner_predecessor {q : ℚ} (fq : IsFusible q)
    (fail : MissingPartnerAt q) (first : ∀ t, IsFusible t → t<q → ¬MissingPartnerAt t) :
    ∃ p, IsFusible p ∧ IH p ∧ ¬ Good p ∧ HasLeftRank 4 p ∧ q=S p := by
  classical
  let B : Set ℚ := {t | IsFusible t ∧ ¬Good t}
  have qbad : ¬Good q := by
    obtain ⟨x,y,n,iv,missing⟩ := fail
    exact fun g => missing (g x y n iv).1
  have ne : B.Nonempty := ⟨q,fq,qbad⟩
  have wf : B.IsWF := isWF_fusible.mono fun _ h => h.1
  let p := wf.min ne
  obtain ⟨fp,bad⟩ := wf.min_mem ne
  have ih : IH p := by
    intro t ft lt
    by_contra g
    exact wf.not_lt_min ne (show t∈B from ⟨ft,g⟩) lt
  have qge : p≤q := le_of_not_gt (wf.not_lt_min ne (show q∈B from ⟨fq,qbad⟩))
  have pq : p<q := by
    apply lt_of_le_of_ne qge
    intro e
    obtain ⟨x,y,n,iv,miss⟩ := fail
    exact miss (membership fq iv (e ▸ ih))
  have after : S p≤q := by
    by_contra! h
    exact (succ_eq fp).2 q fq ⟨pq,h⟩
  have early := first_bad_parent_successor fp ih bad
  have before : q≤S p := le_of_not_gt fun h => first _ (succ_eq fp).1 h early
  exact ⟨p,fp,ih,bad,first_failure_has_left_rank_four fp ih bad,le_antisymm before after⟩

/-- Each surviving induction case needs one occupied point with a partner
on its open run up to the next limit. Any position on this run suffices. -/
def RunRecovery (k : ℕ) : Prop := ∀ p, IsFusible p → IH p → UniformFrontierCutoff≤p →
  HasLeftRank k p → ∃ q, p<q ∧ q<Z p ∧ IsFusible q ∧ ¬MissingPartnerAt q

theorem run_recovery_iff_catalog
    {k : ℕ} (rank : ∀ p, IsFusible p → IH p → ¬Good p → HasLeftRank k p) :
    RunRecovery k ↔ PartnerMembership := by
  constructor
  · intro recover
    have all (q : {z : ℚ // IsFusible z}) : Good q.1 := by
      induction q using wellFounded_lt.induction with
      | h q smaller =>
        have ih : IH q.1 := fun p fp pq => smaller ⟨p,fp⟩ pq
        by_contra bad
        have lower : UniformFrontierCutoff≤q.1 := le_of_not_gt fun lt =>
          bad (good_below_uniform_cutoff q q.2 lt)
        obtain ⟨t,qt,tz,_,ok⟩ := recover q q.2 ih lower (rank q q.2 ih bad)
        obtain ⟨x,y,n,_,run⟩ := first_bad_parent_missing_run q.2 ih bad
        exact ok ⟨x,y,n,run t qt tz⟩
    intro x y q n iv fq
    exact (all ⟨q,fq⟩ x y n iv).1
  · intro catalog p fp _ _ _
    have step := gapOf_pos p
    refine ⟨S p,by unfold S; linarith,by unfold S Z; linarith,(succ_eq fp).1,?_⟩
    rintro ⟨x,y,n,iv,fail⟩
    exact fail (catalog _ _ _ _ iv (succ_eq fp).1)

/-- The original membership assertion restricted to isolated fusible inputs.
There is no induction hypothesis in this restricted assertion. -/
def IsolatedPartnerMembership : Prop :=
  ∀ q, IsFusible q → ¬HasLeftRank 1 q → ¬MissingPartnerAt q

theorem isolated_partners_iff_catalog : IsolatedPartnerMembership ↔ PartnerMembership := by
  constructor
  · intro isolated
    apply (run_recovery_iff_catalog (k := 4) (fun _ => first_failure_has_left_rank_four)).mp
    intro p fp _ _ _
    have gap := gapOf_pos p
    have fs : IsFusible (S p) := (succ_eq fp).1
    have noRank : ¬HasLeftRank 1 (S p) := fun rank => rank.no_succ ⟨p,fp,rfl⟩
    exact ⟨S p,by unfold S; linarith,by unfold Z S; linarith,fs,isolated _ fs noRank⟩
  · intro all q fq _ miss
    obtain ⟨x,y,n,iv,no⟩ := miss
    exact no (all _ _ _ _ iv fq)

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_bad_parent_missing_run
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.run_recovery_iff_catalog
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_bad_parent_successor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_missing_partner_predecessor
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.isolated_partners_iff_catalog
