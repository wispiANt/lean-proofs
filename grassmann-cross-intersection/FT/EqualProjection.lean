module

public import FT.Induction
public import FT.Projection
public import FT.Rigidity
public import FT.ScaledProjection
public import FT.NumericMain

@[expose] public section

/-! Equal-shadow projection and recovery of the primal star (§9). -/

noncomputable section
open Module Finset
open scoped Classical
namespace FT

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {a d : ℕ} {ι : Type*}

private lemma positive_hyperplane (F : Finset (Gr K V d)) (hd : 2 ≤ d)
    (hn : 2*d ≤ finrank K V) (hne : F.Nonempty) (hp : ind F ∈ points K V d)
    (hfib : ∀ A ∈ F, ∀ B C : Gr K V d, Disjoint A.val B.val → Disjoint A.val C.val →
      A.val ⊔ B.val = A.val ⊔ C.val → (B ∈ F ↔ C ∈ F))
    (havg : ∀ A ∈ F, 0 < disjAvg d (ind F) A ∧ disjAvg d (ind F) A < 1) :
    ∃ D : Submodule K V, finrank K D + 1 = finrank K V ∧
      ∀ B : Gr K V d, B ∈ F ↔ B.val ≤ D := by
  have hproper (A) (hA : A ∈ F) : ∃ B : Gr K V d, Disjoint A.val B.val ∧ B ∉ F := by
    by_contra! h
    have h₁ := congrFun (disjAvg_one (show d+d ≤ finrank K V by omega)) A
    apply (havg A hA).2.ne
    refine Eq.trans ?_ h₁
    unfold disjAvg
    congr 1
    exact sum_congr rfl fun B hB => by simp [ind, h B ((mem_filter.mp hB).2)]
  rcases rigidity F hd hn hne hp hfib hproper with ⟨P,hP⟩ | h
  · obtain ⟨A,hA⟩ := hne
    apply False.elim
    apply (havg A hA).1.ne'
    apply div_eq_zero_iff.mpr
    left
    apply sum_eq_zero
    intro B hB
    exact ite_eq_right (fun hF => by
      have h := Submodule.finrank_mono (le_inf ((hP A).mp hA) ((hP B).mp hF))
      have e : Disjoint A.val B.val := (mem_filter.mp hB).2
      rw [P.property, e.eq_bot, finrank_bot] at h
      omega)
  · exact h

local notation "n" => finrank K V
local notation "q" => (Fintype.card K : ℝ)

private lemma star_of_positive (F : Finset (Gr K V a)) (ha : a ≤ n)
    (hd : 2 ≤ n-a) (hn : 2*(n-a) ≤ n) (hne : (dualFam F).Nonempty)
    (hp : ind (dualFam F) ∈ points K (Dual K V) (n-a))
    (he : ∀ A ∈ F, disjAvg (n-a) (ind (dualFam F)) (annGr ha A) =
      dens (projected (2*a-n) A F))
    (havg : ∀ A ∈ dualFam F,
      0 < disjAvg (n-a) (ind (dualFam F)) A ∧ disjAvg (n-a) (ind (dualFam F)) A < 1) :
    ∃ P : Gr K V 1, F = star a P.val := by
  have hfib : ∀ A ∈ dualFam F, ∀ B C : Gr K (Dual K V) (n-a), Disjoint A.val B.val →
      Disjoint A.val C.val → A.val ⊔ B.val = A.val ⊔ C.val →
      (B ∈ dualFam F ↔ C ∈ dualFam F) := by
    rw [dualFam_eq F ha] at he ⊢
    intro A hA
    obtain ⟨X,hX,rfl⟩ := mem_map.mp hA
    exact projected_fiber X F ha ha (by omega : a+a = n + (2*a-n))
      _ (fun _ => le_rfl) (he X hX)
  obtain ⟨D,hD,hB⟩ := positive_hyperplane _ hd (by rw [Subspace.dual_finrank_eq]; exact hn)
    hne hp hfib havg
  rw [Subspace.dual_finrank_eq] at hD
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq D
  refine ⟨⟨D.dualCoannihilator, by omega⟩, ?_⟩
  ext X
  specialize hB (annGr ha X)
  rw [dualFam_eq F ha] at hB
  erw [mem_map' (annGr ha).toEmbedding] at hB
  rw [star_iff]
  change X ∈ F ↔ D.dualCoannihilator ≤ X.val
  rw [← Subspace.dualAnnihilator_le_dualAnnihilator_iff,
    Subspace.dualCoannihilator_dualAnnihilator_eq, hB]
  rfl

theorem equal_projection (I : Finset ι) (F : Finset (Gr K V a))
    (G : ι → Finset (Gr K V a)) (hI : 2 ≤ I.card) (hd : 2 ≤ n-a) (ha : a < n)
    (hn : I.card*(n-a) < n) (hF : 1 ≤ ratio F) (hG : ∀ i ∈ I, 1 ≤ ratio (G i))
    (hU : ∀ A ∈ F, (∏ i ∈ I, dens (projected (2*a-n) A (G i))) ≤
      (qnum q (2*a-n) / qnum q a)^I.card) :
    ∃ P : Gr K V 1, F = star a P.val ∧ ∀ i ∈ I, G i = star a P.val := by
  let d := n-a
  let s := Numeric.density q n d
  let L := Numeric.baseline q n d d
  obtain ⟨hs,hL,hc,hK,ho,hbase⟩ := Numeric.equal_params (card_ge_two K) hd hI hn
  have hdim := (Nat.mul_le_mul_right d hI).trans_lt hn
  have hdim' : 2*(n-a) < n := hdim
  have hsL : s*(1-L) = qnum q (2*a-n) / qnum q a := by
    rw [show s*(1-L) = Numeric.density q (n-d) d from hbase]
    rw [Numeric.density,show n-d = a by omega, show a-d = 2*a-n by omega]
  have hden (X : Finset (Gr K V a)) (hx : 1 ≤ ratio X) : s ≤ dens (dualFam X) := by
    rw [dens_ratio _ (by omega) ha.le]
    exact le_mul_of_one_le_right hs.1.le hx
  have hp (A : Gr K V a) (X : Finset (Gr K V a)) :
      disjAvg d (ind (dualFam X)) (annGr ha.le A) ≤ dens (projected (2*a-n) A X) := by
    rw [dualFam_eq X ha.le]
    exact projected_bound A X ha.le ha.le (by omega) _ (fun _ => le_rfl)
  have hbound (A) (hA : A ∈ dualFam F) :
      (∏ i ∈ I, disjAvg d (ind (dualFam (G i))) A) ≤ (s*(1-L))^I.card := by
    rw [dualFam_eq F ha.le] at hA
    obtain ⟨X,hX,rfl⟩ := mem_map.mp hA
    rw [hsL]
    exact (prod_le_prod₀ (fun _ _ => Base.disj_nonneg _ _)
      (fun i _ => hp X (G i))).trans (hU X hX)
  have hI' : I.Nonempty := card_pos.mp (by omega)
  obtain ⟨hF',hsame,hpt,havg⟩ := scaled_projection_eq I (dualFam F)
    (fun i => dualFam (G i)) s L hI' (by omega)
    (by rw [Subspace.dual_finrank_eq]; omega) hs (hden _ hF)
    (fun i hi => hden _ (hG i hi)) hL hc hK
    (by unfold odds; rw [Subspace.dual_finrank_eq]; exact ho) hbound
  have hg (i) (hi : i ∈ I) : G i = F := by
    have he := hsame i hi
    rw [dualFam_eq _ ha.le, dualFam_eq _ ha.le, map_inj] at he
    exact he
  have he (A) (hA : A ∈ F) :
      disjAvg d (ind (dualFam F)) (annGr ha.le A) = dens (projected (2*a-n) A F) := by
    refine le_antisymm (hp A F) ?_
    have hA' : annGr ha.le A ∈ dualFam F := by
      rw [dualFam_eq F ha.le]
      exact mem_map.mpr ⟨A,hA,rfl⟩
    rw [havg _ hA',hsL]
    apply (pow_le_pow_iff_left₀ (by unfold dens; positivity)
      (by rw [← hsL]; exact (mul_pos hs.1 (sub_pos.mpr hL.2)).le) (by omega : I.card ≠ 0)).mp
    refine le_trans ?_ (hU A hA)
    rw [← prod_const]
    exact le_of_eq (prod_congr rfl (fun i hi => by rw [hg i hi]))
  have hne : (dualFam F).Nonempty := by
    by_contra! h
    have : 0 < dens (dualFam F) := hF'.symm ▸ hs.1
    simp [h,dens] at this
  have havg' (A) (hA : A ∈ dualFam F) :
      0 < disjAvg d (ind (dualFam F)) A ∧ disjAvg d (ind (dualFam F)) A < 1 := by
    rw [havg _ hA]
    exact ⟨mul_pos hs.1 (sub_pos.mpr hL.2),
      (mul_le_of_le_one_right hs.1.le (by linarith [hL.1])).trans_lt hs.2⟩
  obtain ⟨P,hP⟩ := star_of_positive F ha.le hd hdim.le hne hpt he havg'
  exact ⟨P,hP,fun i hi => (hg i hi).trans hP⟩
end FT
