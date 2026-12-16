module

public import Width.Reduction
public import FT

@[expose] public section

noncomputable section
open Module Finset FT
open scoped Classical
namespace Width
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {r d : ℕ} {j : Fin r → ℕ}
local notation "q" => (Fintype.card K : ℝ)
local notation "n" => finrank K V

def Extremal (F : ∀ i, Finset (Gr K V (j i))) : Prop :=
  (∃ H : Submodule K V, finrank K H + 1 = n ∧ ∀ i, F i = inside (j i) H) ∨
  (r = 2 ∧ ∃ P : Gr K V 1, ∀ i, 2*j i = n ∧ F i = star (j i) P.val)

omit [Fintype K] in
lemma dual_mem {F : Finset (Gr K V d)} (h : d ≤ n) (A : Gr K V d) :
    annGr h A ∈ dualFam F ↔ A ∈ F := by
  rw [dualFam_eq F h]
  exact mem_map' (annGr h).toEmbedding

omit [Fintype K] in
lemma dual_cross (F : ∀ i, Finset (Gr K V (j i))) (hj : ∀ i, j i ≤ n) :
    CrossUnion F ↔ CrossIntersecting (fun i => dualFam (F i)) := by
  have e (A : ∀ i, Gr K V (j i)) :
      (⨆ i, (A i).val : Submodule K V) ≠ ⊤ ↔
      1 ≤ finrank K (⨅ i, (annGr (hj i) (A i)).val : Submodule K (Dual K V)) := by
    rw [ne_eq,← Submodule.dualAnnihilator_eq_bot_iff,Submodule.dualAnnihilator_iSup_eq,
      ← Submodule.finrank_eq_zero,← ne_eq,← Nat.pos_iff_ne_zero]
    rfl
  constructor
  · intro hc D hd
    let A := fun i => (annGr (hj i)).symm (D i)
    have h (i) : annGr (hj i) (A i) = D i := Equiv.apply_symm_apply _ _
    have hh := (e A).mp (hc A fun i => (dual_mem (hj i) _).mp (by rw [h]; exact hd i))
    rw [← funext h]; exact hh
  · intro hc A ha
    exact (e A).mpr (hc _ fun i => (dual_mem (hj i) _).mpr (ha i))

lemma dual_inside (F : Finset (Gr K V d)) (h : d ≤ n) (D : Submodule K (Dual K V)) :
    dualFam F = star (n-d) D ↔ F = inside d D.dualCoannihilator := by
  rw [Finset.ext_iff,Finset.ext_iff,← (annGr h).forall_congr_right]
  simp only [dual_mem h,FT.star,inside,mem_filter,mem_univ,true_and]
  apply forall_congr'
  intro A
  rw [← Subspace.dualAnnihilator_le_dualAnnihilator_iff (W := D.dualCoannihilator)
    (W' := A.val),Subspace.dualCoannihilator_dualAnnihilator_eq]
  rfl

lemma dual_star (F : Finset (Gr K V d)) (h : d ≤ n) (D : Submodule K (Dual K V)) :
    dualFam F = inside (n-d) D ↔ F = star d D.dualCoannihilator := by
  rw [Finset.ext_iff,Finset.ext_iff,← (annGr h).forall_congr_right]
  simp only [dual_mem h,FT.star,inside,mem_filter,mem_univ,true_and]
  apply forall_congr'
  intro A
  rw [← Subspace.dualAnnihilator_le_dualAnnihilator_iff (W := A.val)
    (W' := D.dualCoannihilator),Subspace.dualCoannihilator_dualAnnihilator_eq]
  rfl

lemma dual_extremal (F : ∀ i, Finset (Gr K V (j i))) (hj : ∀ i, j i ≤ n) :
    FT.Extremal (fun i => dualFam (F i)) ↔ Extremal F := by
  unfold FT.Extremal Extremal
  rw [Subspace.dual_finrank_eq]
  dsimp only
  constructor
  · rintro (⟨P,hp⟩|⟨hr,D,hd,h⟩)
    · have he := Subspace.finrank_add_finrank_dualCoannihilator_eq P.val
      rw [P.property] at he
      exact Or.inl ⟨P.val.dualCoannihilator,by omega,fun i => (dual_inside _ (hj i) P.val).mp (hp i)⟩
    · have he := Subspace.finrank_add_finrank_dualCoannihilator_eq D
      exact Or.inr ⟨hr,⟨D.dualCoannihilator, by omega⟩,fun i =>
        ⟨by have := (h i).1; omega,(dual_star _ (hj i) D).mp (h i).2⟩⟩
  · rintro (⟨D,hd,h⟩|⟨hr,P,hp⟩)
    · have he := Subspace.finrank_add_finrank_dualAnnihilator_eq D
      refine Or.inl ⟨⟨D.dualAnnihilator,by omega⟩,fun i =>
        (dual_inside _ (hj i) D.dualAnnihilator).mpr ?_⟩
      rw [Subspace.dualAnnihilator_dualCoannihilator_eq]; exact h i
    · have he := Subspace.finrank_add_finrank_dualAnnihilator_eq P.val
      rw [P.property] at he
      refine Or.inr ⟨hr,P.val.dualAnnihilator,by omega,fun i =>
        ⟨by have := (hp i).1; omega,(dual_star _ (hj i) _).mpr ?_⟩⟩
      rw [Subspace.dualAnnihilator_dualCoannihilator_eq]
      exact (hp i).2

lemma symmetry (K : Type) [Field K] [Fintype K] {m : ℕ} (h : d ≤ m) :
    gaussian K m d = gaussian K m (m-d) := by
  have he : finrank K (Fin m → K) = m := by rw [finrank_pi,Fintype.card_fin]
  have hh := card_gr_complement (K := K) (V := Fin m → K) (h.trans_eq he.symm)
  rw [he] at hh
  exact hh

omit [FiniteDimensional K V] in
lemma target (hd : d < n) :
    B q d (↑(n)-1) = (gaussian K (n-1) (n-d-1) : ℝ) := by
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ n),count K (by omega),
    symmetry K (show d ≤ n-1 by omega),Nat.sub_right_comm]

omit [Fintype K] in
lemma dual_card (F : Finset (Gr K V d)) (h : d ≤ n) :
    (dualFam F).card = F.card := by rw [dualFam_eq _ h,card_map]

lemma equality (hr : 2 ≤ r) (hj : ∀ i, 0 < j i ∧ j i < n)
    (hn : ∀ i, n ≤ r*j i) {F : ∀ i, Finset (Gr K V (j i))} {w : Fin r → ℝ}
    (hc : CrossUnion F) (hw : ∀ i, HasWidth (F i) (w i)) :
    (∀ i, w i = ↑(n)-1) ↔ Extremal F := by
  let G := fun i => dualFam (F i)
  have hle (i) := (hj i).2.le
  have hx := (dual_cross F hle).mp hc
  have hk (i) : 0 < n-j i ∧ n-j i < finrank K (Dual K V) := by
    rw [Subspace.dual_finrank_eq]; have := hj i; omega
  have hd (i) : r*(n-j i) ≤ (r-1)*finrank K (Dual K V) := by
    rw [Subspace.dual_finrank_eq,Nat.mul_sub,Nat.sub_mul,one_mul]
    exact Nat.sub_le_sub_left (hn i) _
  rw [← dual_extremal F hle]
  constructor
  · intro he
    apply (frankl_tokushige G hr hk hd hx).2.mp
    refine prod_congr rfl fun i _ => ?_
    have h := (hw i).count
    rw [he i,target (hj i).2] at h
    rw [Subspace.dual_finrank_eq,dual_card _ (hle i)]
    exact (Nat.cast_injective (R := ℝ) h).symm
  · intro he i
    have ht := extremal_ratios ((FT.extremal_iff G).mp he) (fun i _ => hk i) i (mem_univ _)
    obtain ⟨P⟩ := gr_nonempty ((hk i).1.trans_le (hk i).2.le)
    rw [ratio_card _ (hk i).2.le P,div_eq_iff (star_pos P (hk i).1 (hk i).2.le).ne',
      one_mul,card_star_gaussian P (hk i).1 (hk i).2.le,Subspace.dual_finrank_eq,
      dual_card _ (hle i),← target (hj i).2,← (hw i).count] at ht
    have hl : (j i:ℝ) ≤ ↑(n)-1 := by
      have h : (j i:ℝ)+1 ≤ ↑(n) := by exact_mod_cast (hj i).2
      linarith
    exact le_antisymm (reflect (field_gt_one K) (hj i).1 hl ht.le)
      (reflect (field_gt_one K) (hj i).1 (hw i).lo ht.ge)

end Width
