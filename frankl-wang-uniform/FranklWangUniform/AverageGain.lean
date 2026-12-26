module

public import FranklWangUniform.Fluctuation

@[expose] public section

namespace FranklWangUniform.Local.DrawSpace
open Finset Deletion
open scoped Classical
noncomputable section
variable {n : ℕ} {p : EndpointParameters} {Q S : Finset (Fin n)} {v : Fin n}
  {F : Family n} (s : DrawSpace p Q)
include s

omit s in
theorem erase_sum (Q : Finset (Fin n)) (f : Finset (Fin n) → ℚ) :
    (∑ S ∈ Q.powerset, ∑ w ∈ S, f (S.erase w)) =
    ∑ R ∈ Q.powerset, (↑(Q.card-R.card : ℕ) : ℚ)*f R := by
  have e (R) (h : R ∈ Q.powerset) :
      (↑(Q.card-R.card : ℕ) : ℚ)*f R = ∑ _w ∈ Q \ R, f R := by
    rw [sum_const,card_sdiff_of_subset (mem_powerset.mp h),nsmul_eq_mul]
  rw [sum_congr rfl e,sum_sigma',sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.1.erase a.2,a.2⟩) (fun b _ => ⟨insert b.2 b.1,b.2⟩)
    ?_ ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨S,w⟩ h
    obtain ⟨hS,hw⟩ := mem_sigma.mp h
    have hs := mem_powerset.mp hS
    exact mem_sigma.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hs),
      mem_sdiff.mpr ⟨hs hw,notMem_erase _ _⟩⟩
  · rintro ⟨R,w⟩ h
    obtain ⟨hR,hw⟩ := mem_sigma.mp h
    exact mem_sigma.mpr ⟨mem_powerset.mpr (insert_subset (mem_sdiff.mp hw).1
      (mem_powerset.mp hR)),mem_insert_self _ _⟩
  · rintro ⟨S,w⟩ h
    simp [insert_erase (show w ∈ S from (mem_sigma.mp h).2)]
  · rintro ⟨R,w⟩ h
    simp [erase_insert (show w ∉ R from (mem_sdiff.mp (mem_sigma.mp h).2).2)]

def net (p : EndpointParameters) (m r : ℕ) :=
  gain p m r - (↑(m-r : ℕ) : ℚ) * charge p m r

theorem average_gain (hv : v ∉ Q) (hf : F ⊆ (insert v Q).powerset)
    (hm : IncreasingOn (insert v Q) F) :
    (∑ S ∈ Q.powerset, if Pivotal F v S then net p Q.card S.card else 0) ≤
      s.mean (fun d => score p Q.card (update p Q F v d)) - score p (Q.card+1) F := by
  let G := update p Q F v
  have mass_eq (j) :
      s.mean (fun d => mass p Q.card j (G d)) - mass p (Q.card+1) j F =
        ∑ S ∈ Q.powerset, if Pivotal F v S then changeAt p Q.card S.card j else 0 := by
    rw [s.delta_sum hv hf (update_sub _ _ _ _)]
    exact sum_congr rfl fun S h => s.delta_update (mem_powerset.mp h) hm j
  have bonus :
      -(∑ S ∈ Q.powerset, (↑(Q.card-S.card : ℕ) : ℚ) *
        (if Pivotal F v S then charge p Q.card S.card else 0)) ≤
      s.mean (fun d => mass p Q.card (p.l+1) (robust (G d))) -
        mass p (Q.card+1) (p.l+1) (robust F) := by
    have sub (A : Family n) : robust A ⊆ A := filter_subset _ _
    rw [s.delta_sum hv ((sub F).trans hf) (fun d => (sub _).trans (update_sub p Q F v d)),
      ← erase_sum Q (fun S => if Pivotal F v S then charge p Q.card S.card else 0),← sum_neg_distrib]
    exact sum_le_sum fun S h => s.bonus_delta hv (mem_powerset.mp h) F
  have pen :
      s.mean (fun d => ∑ j ∈ penaltyRanks p, penalty p j * mass p Q.card j (G d)) -
        (∑ j ∈ penaltyRanks p, penalty p j * mass p (Q.card+1) j F) =
      ∑ S ∈ Q.powerset, ∑ j ∈ penaltyRanks p, penalty p j *
        (if Pivotal F v S then changeAt p Q.card S.card j else 0) := by
    rw [s.mean_sum _ (fun j d => penalty p j * mass p Q.card j (G d)),← sum_sub_distrib,
      sum_comm (s := Q.powerset)]
    apply sum_congr rfl
    intro j _
    rw [s.mean_mul,← mul_sub,mass_eq, mul_sum]
  simp only [score,s.mean_sub,s.mean_add,s.mean_mul]
  change _ ≤ coeff p * s.mean (fun d => mass p Q.card p.l (G d)) + _ - _ - _
  have eq :
      (∑ S ∈ Q.powerset, if Pivotal F v S then net p Q.card S.card else 0) =
      coeff p * (s.mean (fun d => mass p Q.card p.l (G d)) - mass p (Q.card+1) p.l F) -
      (s.mean (fun d => ∑ j ∈ penaltyRanks p, penalty p j * mass p Q.card j (G d)) -
        (∑ j ∈ penaltyRanks p, penalty p j * mass p (Q.card+1) j F)) -
      ∑ S ∈ Q.powerset, (↑(Q.card-S.card : ℕ) : ℚ) *
        (if Pivotal F v S then charge p Q.card S.card else 0) := by
    rw [mass_eq,pen,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro S _
    by_cases h : Pivotal F v S <;> simp [h,net,gain]
  rw [eq]
  unfold G at *
  linarith

def Stable (p : EndpointParameters) (Q : Finset (Fin n)) (F : Family n) (v : Fin n) :=
  ∀ S ⊆ Q, Pivotal F v S → ¬fractional p Q.card S.card

theorem best_draw (hv : v ∉ Q) (hf : F ⊆ (insert v Q).powerset)
    (hm : IncreasingOn (insert v Q) F) (hd : p.l+1 < p.d) :
    ∃ d, Valid p Q d ∧ score p (Q.card+1) F ≤ score p Q.card (update p Q F v d) ∧
      (score p Q.card (update p Q F v d) ≤ score p (Q.card+1) F → Stable p Q F v) := by
  obtain ⟨d,hd',hdm⟩ := s.exists_ge (fun d => score p Q.card (update p Q F v d))
  have h := (s.average_gain hv hf hm).trans (sub_le_sub hdm le_rfl)
  have hn (S : Finset (Fin n)) (_ : S ∈ Q.powerset) :
      0 ≤ if Pivotal F v S then net p Q.card S.card else 0 :=
    ite_nonneg (sub_nonneg.mpr (net_gain s.lower s.upper hd _).1) le_rfl
  refine ⟨d,hd',sub_nonneg.mp ((sum_nonneg hn).trans h),?_⟩
  intro he S hs hp hfr
  have heq := (single_le_sum hn (mem_powerset.mpr hs)).trans (h.trans (sub_nonpos.mpr he))
  rw [ite_eq_left hp] at heq
  exact (sub_pos.mpr ((net_gain s.lower s.upper hd _).2 hfr)).not_ge heq

theorem stable_mem {d : Draw n} (hd : Valid p Q d) (hm : IncreasingOn (insert v Q) F)
    (ht : Stable p Q F v) (hs : S ⊆ Q) (hl : S.card ≤ p.l) :
    S ∈ update p Q F v d ↔ (if S.card = p.l then S else insert v S) ∈ F := by
  rw [update_mem hs]
  have hu := hd.1
  have hq : p.q = p.d+p.l := rfl
  have hlt := p.l_lt_d
  have h₀ := s.upper
  by_cases he : S.card = p.l
  · rw [ite_eq_left he]
    have hn : ¬Promote p Q S.card S d := by
      simp [Promote,DistinctPromotion,promotionCount,he]
      omega
    simp [hn]
  rw [ite_eq_right he]
  refine ⟨fun h => h.elim (fun ha => hm _ ha _ (insert_subset_insert v hs) (subset_insert _ _))
    (fun h => h.1.2),fun h => ?_⟩
  by_cases ha : S ∈ F
  · exact .inl ha
  have hp : Pivotal F v S := ⟨ha,h⟩
  have hnf := ht S hs hp
  unfold fractional at hnf
  refine .inr ⟨hp,.inl ?_⟩
  simp only [DistinctPromotion,promotionCount]
  omega

theorem stable_fixed {d : Draw n} (hd : Valid p Q d) (hm : IncreasingOn (insert v Q) F)
    (ht : Stable p Q F v) (hv : v ∉ Q) (hsh : ShiftedIn (insert v Q) F)
    {a : ℕ} (ha : a ≤ p.l) : Shifts.fixedRank Q (update p Q F v d) a := by
  intro A hA hc i hi j hj hlt hn
  have hs := mem_powerset.mp (update_sub _ _ _ _ _ hA)
  have hsub := insert_subset hi ((erase_subset j A).trans hs)
  have he : (insert i (A.erase j)).card = A.card := by
    rw [card_insert_of_notMem (fun h => hn (mem_of_mem_erase h)),card_erase_of_mem hj]
    have := card_pos.mpr (show A.Nonempty from ⟨j,hj⟩)
    omega
  rw [s.stable_mem hd hm ht hs (hc ▸ ha)] at hA
  rw [s.stable_mem hd hm ht hsub (by omega),he]
  split at hA <;> rename_i e
  · rw [ite_eq_left e]
    exact hsh _ hA _ (mem_insert_of_mem hi) _ hj hlt hn
  rw [ite_eq_right e,insert_comm,← erase_insert_of_ne (show v ≠ j by rintro rfl; exact hv (hs hj))]
  exact hsh _ hA _ (mem_insert_of_mem hi) _ (mem_insert_of_mem hj) hlt
    (by simp [hn,show i ≠ v by rintro rfl; contradiction])

end
end FranklWangUniform.Local.DrawSpace
