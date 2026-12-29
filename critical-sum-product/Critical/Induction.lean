module
public import Critical.Reduction
import Mathlib.Tactic.Linarith

@[expose] public section
open EF Finset
noncomputable section
namespace Critical
variable {n r t : ℕ} {q : Fin r → ℝ} {U : Fin r → Family (n+1)}

theorem zero_ball {D : Family n} (hne : D.Nonempty) (h : ∀ X ∈ D, X = ∅) :
    D = ball univ 0 := by
  obtain ⟨Y,hy⟩ := hne
  ext X
  simp only [mem_ball,inter_univ,Nat.le_zero,card_eq_zero]
  exact ⟨h X,fun e => (e.trans (h Y hy).symm).symm ▸ hy⟩

theorem no_present {D : Family (n+1)} (hne : D.Nonempty) (hf : Right D)
    (he : ¬(present D).Nonempty) : D = ball univ 0 := by
  have exc (X) (hx : X ∈ D) : Fin.last n ∉ X := by
    obtain ⟨Y,rfl|rfl⟩ := split_set X
    · exact last_out Y
    exact (he ⟨Y,mem_present.mpr hx⟩).elim
  apply zero_ball hne
  intro X hx
  by_contra h
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
  have ne : i ≠ Fin.last n := fun e => exc X hx (e ▸ hi)
  exact exc _ (hf X hx i hi _ (lt_of_le_of_ne (Fin.le_last i) ne) (exc X hx)) (mem_insert_self _ _)

def secRank (q : ℝ) (D : Family (n+1)) := rank n q (μ q (absent D))
def dropRank (q : ℝ) (D : Family (n+1)) := secRank q D - rank n q (μ q (present D))

theorem section_cap (hr : 2 ≤ r) (ht : r ≤ t) (htn : t ≤ n)
    (hq : ∀ i, q i ∈ Set.Ioo (0 : ℝ) 1) (hne : ∀ i, (U i).Nonempty)
    (hu : UnionBound (n+1-t) U) (hd : ∀ i, Downward (U i)) (i : Fin r) :
    secRank (q i) (U i) ∈ Set.Icc (0 : ℝ) ((n : ℝ)-1) := by
  refine ⟨rank_nonneg (hq i) (hd i).absent (absent_ne (hd i) (hne i)),?_⟩
  have sub : absent (U i) ⊆ ball univ (n-1) := by
    intro X hx
    have h := row_size hne hu i (mem_absent.mp hx)
    rw [liftSet,card_map] at h
    rw [mem_ball,inter_univ]
    omega
  have le := (rank_strict n (hq i)).monotoneOn (mass_mem (hq i) _) (mass_mem (hq i) _)
    (mass_mono (hq i) sub)
  rw [rank_ball (hq i) (Nat.sub_le _ _), Nat.cast_sub (by omega),Nat.cast_one] at le
  exact le

theorem pool_majorizes {q h : ℝ} {D : Family (n+1)} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (ha : secRank q D ∈ Set.Icc (0 : ℝ) ((n : ℝ)-1)) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (hd : 1-h ≤ dropRank q D) :
    rank (n+1) q (μ q D) ≤ pool n q (secRank q D) h := by
  apply (rank_strict (n+1) hq).monotoneOn (mass_mem hq D) (mix_mem hq ha hh)
  obtain ⟨b,ey⟩ := rank_spec n hq (mass_mem hq (present D))
  have ex : F n q (secRank q D) = μ q (absent D) := (rank_spec n hq (mass_mem hq _)).2
  rw [mass_sections,mix,ex,← ey]
  unfold dropRank at hd
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((F_strict n hq).monotoneOn b
    ⟨by linarith [ha.1,hh.1],by linarith [ha.2,hh.2]⟩ (by linarith)) hq.1.le)

theorem child_sum (q : Fin r → ℝ) (U : Fin r → Family (n+1)) (j : Fin r) :
    total q (slice U j) = (∑ i, secRank (q i) (U i)) - dropRank (q j) (U j) := by
  have e (i) : rank n (q i) (μ (q i) (slice U j i)) =
      secRank (q i) (U i) - (if i = j then dropRank (q i) (U i) else 0) := by
    by_cases h : i = j <;> simp [slice,h,dropRank,secRank]
  unfold total
  simp_rw [e,sum_sub_distrib]
  simp

theorem rank_step (hr : 2 ≤ r) (ht : r ≤ t) (htn : t ≤ n)
    (hq : ∀ i, q i ∈ Set.Ioo (0 : ℝ) 1) (sq : (∑ i, q i) = 1)
    (adj : ∀ i, Adjacent n (q i)) (gap : ∀ i, GapBound n (q i))
    (ih : ∀ V : Fin r → Family n, (∀ i, (V i).Nonempty) → UnionBound (n-t) V → Conclusion q t V)
    (hne : ∀ i, (U i).Nonempty) (hu : UnionBound (n+1-t) U)
    (hd : ∀ i, Downward (U i)) (hf : ∀ i, Right (U i)) : Conclusion q t U := by
  classical
  let a := fun i => secRank (q i) (U i)
  let d := fun i => dropRank (q i) (U i)
  have cap := section_cap hr ht htn hq hne hu hd
  have unit (i) := unit_rank (hq i) (hf i) (hd i) (hne i) (adj i)
  have bound (i) : d i ∈ Set.Icc (0 : ℝ) 1 := (unit i).1
  let S := univ.filter fun i => (present (U i)).Nonempty
  by_cases ex : S.Nonempty
  swap
  · exact zero_rows hq fun i => no_present (hne i) (hf i)
      (fun e => ex ⟨i,mem_filter.mpr ⟨mem_univ i,e⟩⟩)
  obtain ⟨j,hj,small⟩ := exists_min_image S d ex
  have le (i) : d j ≤ d i := by
    by_cases e : (present (U i)).Nonempty
    · exact small i (mem_filter.mpr ⟨mem_univ _,e⟩)
    have hz : rank n (q i) (μ (q i) (present (U i))) = -1 := by
      have H := rank_F (n := n) (hq i) (y := -1) ⟨le_rfl,by linarith⟩
      simpa [not_nonempty_iff_eq_empty.mp e,μ] using H
    change d j ≤ secRank (q i) (U i) - _
    rw [hz]
    linarith [(bound j).2,(cap i).1]
  have sn (i) : (slice U j i).Nonempty := by
    by_cases h : i = j
    · subst i; simpa [slice] using (mem_filter.mp hj).2
    simpa [slice,h] using absent_ne (hd i) (hne i)
  rw [show n+1-t = (n-t)+1 by omega] at hu
  have child := (ih (slice U j) sn (hu.sections j)).1
  rw [child_sum,Nat.cast_sub htn] at child
  let h := 1-d j
  have hh : h ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (bound j).2,sub_le_self _ (bound j).1⟩
  have ch : ∑ i, a i ≤ (n : ℝ)+1-t-h := by
    change (∑ i, a i) - d j ≤ _ at child
    unfold h
    linarith
  have maj : total q U ≤ ∑ i, pool n (q i) (a i) h :=
    sum_le_sum fun i _ => pool_majorizes (hq i) (cap i) hh
      (show 1-(1-d j) ≤ d i by linarith [le i])
  have cast : ((n+1-t : ℕ) : ℝ) = (n : ℝ)+1-t := by rw [Nat.cast_sub (by omega),Nat.cast_succ]
  rcases hh.1.eq_or_lt with z|pos
  · rw [← z] at maj ch
    simp only [a,fun i => pool_zero (hq i) (cap i)] at maj
    rw [sub_zero] at ch
    refine ⟨maj.trans (ch.trans_eq cast.symm),fun eq => ?_⟩
    have all (i) : d i = 1 := by unfold h at z; linarith [le i,(bound i).2]
    choose k hk he using fun i => (unit i).2 (all i)
    refine ⟨k,?_,he⟩
    unfold total at eq
    simp_rw [he,fun i => rank_ball (hq i) ((hk i).trans (Nat.le_succ n))] at eq
    exact_mod_cast eq
  have lt := maj.trans_lt (pool_sum_lt hr ht hq sq gap cap ⟨pos,hh.2⟩ ch)
  exact ⟨lt.le.trans_eq cast.symm,fun e => (lt.ne (e.trans cast)).elim⟩

/-- Lemma 4, including monotonicity at both endpoints of the rank interval. -/
def RandomGap : Prop :=
  ∀ (n : ℕ) (q : ℝ), q ∈ Set.Ioo (0 : ℝ) 1 →
    (∀ v ∈ Set.Icc (0 : ℝ) 1, MonotoneOn (fun u => B n q u v) (Set.Icc 0 n)) ∧
    (∀ v ∈ Set.Ioo (0 : ℝ) 1, StrictMonoOn (fun u => B n q u v) (Set.Icc 0 n)) ∧
    GapBound n q

theorem rank_of_gap (gap : RandomGap) : RankBound := by
  intro r n t hr ht htn q hq sq
  suffices ∀ U : Fin r → Family n, (∀ i, (U i).Nonempty) →
      UnionBound (n-t) U → Conclusion q t U by
    intro U hne hu
    exact ⟨(this U hne hu).1,(this U hne hu).2,fun h => (balls_equality h hq).2⟩
  induction n, htn using Nat.le_induction with
  | base =>
    intro U hne hu
    apply zero_rows hq
    intro i
    refine zero_ball (hne i) fun X hx => ?_
    have h := row_size hne hu i hx
    simpa using h
  | succ n htn ih =>
    intro U hne hu
    apply reduce hq hne hu
    intro V
    apply rank_step hr ht htn hq sq _ (fun i => (gap n (q i) (hq i)).2.2) ih
    intro i j hj v hv
    exact (gap n (q i) (hq i)).2.1 v hv ⟨Nat.cast_nonneg j,by exact_mod_cast hj.le⟩
      ⟨by positivity,by exact_mod_cast hj⟩ (by linarith)

end Critical
