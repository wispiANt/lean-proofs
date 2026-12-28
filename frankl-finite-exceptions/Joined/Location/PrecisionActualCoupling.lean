module

public import Joined.Location.PrecisionBandMixture
public import Joined.Location.PrecisionOriginalTransport

@[expose] public section

namespace Window.Location

open Finset

abbrev PrecisionJointPoint (m' m N' N : ℕ) :=
  (Row m' × ↥(slice m m')) × (Row N × ↥(slice N' N))

abbrev LocationJointPoint (a : Parameters) (K h : ℕ) :=
  PrecisionJointPoint (Split.pure (auxiliaryParameters a h) K).m (Split.pure a K).m
    (Split.pure (auxiliaryParameters a h) K).N (Split.pure a K).N

def precisionFirstRank (K : ℕ) (j : ℤ) : ℕ := ((K:ℤ)+j).toNat
def precisionLastRank (g : ℕ) (j : ℤ) : ℕ := ((g:ℤ)-j).toNat

def precisionActualFiber (a : Parameters) (K h : ℕ) (j : ℤ) : Finset (LocationJointPoint a K h) :=
  precisionJointRows (Split.pure (auxiliaryParameters a h) K).m (Split.pure a K).m
    (Split.pure (auxiliaryParameters a h) K).N (Split.pure a K).N
    (precisionFirstRank K j) (precisionLastRank (Split.pure a K).g j)

def precisionCastRow {n m : ℕ} (he : n = m) (X : Row n) : Row m :=
  cast (congrArg Row he) X

noncomputable def precisionActualOriginal (a : Parameters) (K h : ℕ) (p : LocationJointPoint a K h) :
    Row a.n :=
  if hm : (Split.pure a K).m ≤ a.n then
    precisionCastRow (Nat.add_sub_of_le hm) (precisionOriginalRow p)
  else ∅

noncomputable def precisionActualAuxiliary (a : Parameters) (K h : ℕ) (p : LocationJointPoint a K h) :
    Row (a.r*a.d) :=
  if hm : (Split.pure (auxiliaryParameters a h) K).m ≤ a.r*a.d then
    precisionCastRow (Nat.add_sub_of_le hm) (precisionAuxRow p)
  else ∅

theorem precision_cast_natural_rank {n m : ℕ} (he : n = m) (X : Row n) (d r k : ℕ) :
    precisionCastRow he X ∈ naturalRank m d r k ↔ X ∈ naturalRank n d r k := by subst m; rfl

theorem precision_cast_rank_expectation {n m : ℕ} (he : n = m) (d r k : ℕ) (F : Test m) :
    expectation (naturalRank n d r k) (fun X => F (precisionCastRow he X)) =
      expectation (naturalRank m d r k) F := by subst m; rfl

theorem precision_cast_test_apply {n m : ℕ} (he : n = m) (F : Test m) (X : Row n) :
    (cast (congrArg Test he.symm) F) X = F (precisionCastRow he X) := by subst m; rfl

private theorem precision_weighted_cast_rank {n n' m m' N N' k l : ℕ}
    (he : m+N = n) (he' : m'+N' = n')
    (hm : m' ≤ m) (hN : N ≤ N') (hk : k ≤ m') (hl : l ≤ N)
    (f : Test n) (G : Test n') :
    expectation (precisionJointRows m' m N' N k l)
        (fun p => f (precisionCastRow he (precisionOriginalRow p))*
          G (precisionCastRow he' (precisionAuxRow p))) =
      expectation (naturalRank n' (k+l) m' k)
        (fun X => (cast (congrArg Test he') (auxiliaryTest (m' := m') (N' := N')
          (cast (congrArg Test he.symm) f))) X*G X) := by
  subst n n'
  exact precision_joint_weighted_mean hm hN hk hl f G

set_option maxHeartbeats 1400000 in
/-- Both marginals and the mixed test are realized exactly at an offset
of the original and auxiliary widths. -/
theorem precision_actual_fiber_laws (s : Sequence) (ε : ℝ) (i K : ℕ)
    (j : ℤ) (hm : (Split.pure (s.params i) K).m ≤ (s.params i).n)
    (hm' : (Split.pure (auxiliaryParameters (s.params i) (locationEndSteps (s.params i) ε)) K).m ≤
      (s.params i).r*(s.params i).d)
    (hGeom : let a := s.params i; let h := locationEndSteps a ε
      let b := Split.pure a K; let b' := Split.pure (auxiliaryParameters a h) K
      let k := precisionFirstRank K j; let l := precisionLastRank b.g j
      b'.m ≤ b.m ∧ b.N ≤ b'.N ∧ k ≤ b'.m ∧ l ≤ b.N ∧ k+l = a.d ∧ (k:ℤ) = (K:ℤ)+j) :
    let a := s.params i
    let h := locationEndSteps a ε
    let b := Split.pure a K
    let b' := Split.pure (auxiliaryParameters a h) K
    let f := familyTest (s.family i)
    let g := locationAuxiliaryTest s ε K i
    let R := precisionActualFiber a K h j
    let X := precisionActualOriginal a K h
    let Y := precisionActualAuxiliary a K h
    (∀ F : Test a.n, expectation R (fun p => F (X p)) = rankTestMean b F j) ∧
    (∀ G : Test (a.r*a.d), expectation R (fun p => G (Y p)) = rankTestMean b' G j) ∧
    (∀ G : Test (a.r*a.d), expectation R (fun p => f (X p)*G (Y p)) =
      rankTestMean b' (fun X => g X*G X) j) := by
  intro a h b b' f g R X Y
  let k := precisionFirstRank K j
  let l := precisionLastRank b.g j
  obtain ⟨hM,hN,hk,hl,hD,hk'⟩ := hGeom
  have hj : (k:ℤ)-K = j := by omega
  have e : b.m+b.N = a.n := Nat.add_sub_of_le hm
  have e' : b'.m+b'.N = a.r*a.d := Nat.add_sub_of_le hm'
  have hR : b.rank j = naturalRank a.n a.d b.m k := hj ▸ signed_rank_eq_natural_rank b k
  have hR' : b'.rank j = naturalRank (a.r*a.d) a.d b'.m k := hj ▸ signed_rank_eq_natural_rank b' k
  have hx (p : LocationJointPoint a K h) : X p = precisionCastRow e (precisionOriginalRow p) := by
    unfold X precisionActualOriginal
    rw [dite_eq_left hm]
    rfl
  have hy (p : LocationJointPoint a K h) : Y p = precisionCastRow e' (precisionAuxRow p) := by
    unfold Y precisionActualAuxiliary
    rw [dite_eq_left hm']
    rfl
  have hg : g = cast (congrArg Test e') (auxiliaryTest (m' := b'.m) (N' := b'.N)
      (cast (congrArg Test e.symm) f)) := by
    unfold g locationAuxiliaryTest
    have hm'' : b'.m ≤ (auxiliaryParameters a h).n := hm'
    rw [dite_eq_left hm,dite_eq_left hm'']
  refine ⟨?_,?_,?_⟩
  · intro F
    simp_rw [hx]
    calc
      _ = expectation (naturalRank (b.m+b.N) (k+l) b.m k)
        (fun Z => F (precisionCastRow e Z)) :=
        precision_joint_original_mean hM hN hk hl (fun Z => F (precisionCastRow e Z))
      _ = expectation (naturalRank a.n (k+l) b.m k) F := precision_cast_rank_expectation e _ _ _ _
      _ = _ := by unfold rankTestMean; rw [hR,hD]
  · intro G
    simp_rw [hy]
    calc
      _ = expectation (naturalRank (b'.m+b'.N) (k+l) b'.m k)
        (fun Z => G (precisionCastRow e' Z)) :=
        precision_joint_auxiliary_mean hM hN hk hl (fun Z => G (precisionCastRow e' Z))
      _ = expectation (naturalRank (a.r*a.d) (k+l) b'.m k) G := precision_cast_rank_expectation e' _ _ _ _
      _ = _ := by unfold rankTestMean; rw [hR',hD]; rfl
  · intro G
    simp_rw [hx,hy]
    change expectation (precisionJointRows b'.m b.m b'.N b.N k l) _ = _
    rw [precision_weighted_cast_rank e e' hM hN hk hl,← hg,hD]
    unfold rankTestMean
    rw [hR']
    rfl

end Window.Location
