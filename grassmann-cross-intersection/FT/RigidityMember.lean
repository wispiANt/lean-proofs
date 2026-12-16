module

public import FT.RigidityWeights
public import FT.SpectrumDefs

@[expose] public section

/-! The local alternative at a member of a degree-one family. -/
noncomputable section
open Module Finset
open scoped Classical
namespace FT.Rigid

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k : ℕ} {P Q : Gr K V 1}
  {A B : Gr K V k} {F : Finset (Gr K V k)} {w : Gr K V 1 → ℝ}

lemma mass_of_points {f : Gr K V k → ℝ} (hk : 1 ≤ k) (hf : f ∈ points K V k) :
    ∃ w : Gr K V 1 → ℝ, ∀ A : Gr K V k, wt w A.val = f A := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨S,hs,rfl⟩ := h
    rcases (show finrank K S = 0 ∨ finrank K S = 1 by omega) with e|e
    · rw [Submodule.finrank_eq_zero.mp e, inc_bot]
      refine ⟨fun _ => (qnum (Fintype.card K) k)⁻¹, ?_⟩
      intro A
      have hpos := pts_pos (U := A.val) (by rw [A.property]; exact hk)
      rw [points_card, A.property] at hpos
      rw [wt_const (a := (qnum (Fintype.card K) k)⁻¹) (fun _ _ => rfl),
        points_card, A.property, mul_inv_cancel₀ hpos.ne']
      rfl
    · let P : Gr K V 1 := ⟨S,e⟩
      refine ⟨fun X => if P = X then 1 else 0, ?_⟩
      intro A
      rw [wt, sum_ite_eq]
      simp [inc, P]
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    simp [wt]
  | add f g _ _ ih jh =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨v,hv⟩ := jh
    refine ⟨fun P => w P + v P, ?_⟩
    intro A
    rw [Pi.add_apply, ← hw A, ← hv A]
    exact sum_add_distrib
  | smul c f _ ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨fun P => c * w P, ?_⟩
    intro A
    rw [Pi.smul_apply, smul_eq_mul, ← hw A, wt, wt, mul_sum]

lemma zero_outside_star (hw : mass F w) (hA : A ∈ F)
    (hk : 1 ≤ k) (hn : 2*k ≤ finrank K V)
    (hz : ∀ P : Gr K V 1, ¬ P.val ≤ A.val → w P = 0) : fullStar F := by
  have bool (P : Gr K V 1) : w P = 0 ∨ w P = 1 := by
    by_cases hP : P.val ≤ A.val
    · obtain ⟨B,hB⟩ := meet_at hP hk (by rw [A.property]; omega)
      have he : wt w B.val = w P := by
        unfold wt
        rw [sum_eq_single_of_mem P ((in_pts P B.val).mpr (hB ▸ inf_le_left))]
        intro Q hQ hnQ
        apply hz Q
        intro hQA
        have h := le_inf ((in_pts Q _).mp hQ) hQA
        rw [hB] at h
        exact hnQ (point_le h)
      rw [← he, hw B, ind]
      split <;> simp
    · exact .inl (hz P hP)
  have hs : ∑ X ∈ inside 1 A.val, w X = 1 := hw.one hA
  obtain ⟨P,hP,hne⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ X ∈ inside 1 A.val, w X ≠ 0 by rw [hs]; norm_num)
  have hp := (bool P).resolve_left hne
  have hz' : ∀ Q, Q ≠ P → w Q = 0 := by
    intro Q hQ
    by_cases h : Q.val ≤ A.val
    · rw [← sum_erase_add _ w hP, hp] at hs
      have hnn : ∀ X ∈ (inside 1 A.val).erase P, 0 ≤ w X := by
        intro X _
        rcases bool X with hx|hx <;> simp [hx]
      exact (sum_eq_zero_iff_of_nonneg hnn).mp (by linarith) Q (mem_erase.mpr ⟨hQ,(in_pts Q _).mpr h⟩)
    · exact hz Q h
  refine ⟨P, ?_⟩
  intro B
  constructor
  · intro hB
    by_contra hnP
    have h0 : wt w B.val = 0 := by
      apply sum_eq_zero
      intro Q hQ
      exact hz' Q (by rintro rfl; exact hnP ((in_pts _ _).mp hQ))
    exact zero_ne_one (h0.symm.trans (hw.one hB))
  · intro hB
    apply hw.mem
    rw [wt, sum_eq_single_of_mem P ((in_pts P _).mpr hB) (fun Q _ => hz' Q), hp]

lemma const_outside_star (hw : mass F w) (hA : A ∈ F)
    (hk : 1 ≤ k) (hn : 2*k ≤ finrank K V)
    (hproper : ∃ B : Gr K V k, Disjoint A.val B.val ∧ B ∉ F)
    (he : ∀ P Q : Gr K V 1, ¬ P.val ≤ A.val → ¬ Q.val ≤ A.val → w P ≤ w Q) :
    fullStar F := by
  apply zero_outside_star hw hA hk hn
  obtain ⟨B,hd,hB⟩ := hproper
  intro P hp
  have aux : ∀ Q : Gr K V 1, Q.val ≤ B.val → w Q = w P := by
    intro Q hQ
    have hnQ : ¬ Q.val ≤ A.val := by
      intro h
      have h0 := le_inf h hQ
      rw [hd.eq_bot, le_bot_iff] at h0
      have := Q.property
      rw [h0,finrank_bot] at this
      contradiction
    exact le_antisymm (he _ _ hnQ hp) (he _ _ hp hnQ)
  have eq := hw.zero hB
  rw [wt_const aux] at eq
  exact (mul_eq_zero.mp eq).resolve_left (pts_pos (U := B.val) (by rw [B.property]; exact hk)).ne'

lemma uniform_at (hw : mass F w) (hA : A ∈ F) (hf : fiber F A)
    (hk : 1 ≤ k) (hn : 2*k ≤ finrank K V)
    (hproper : ∃ B : Gr K V k, Disjoint A.val B.val ∧ B ∉ F)
    (hnstar : ¬fullStar F) :
    ∀ R S : Gr K V 1, R.val ≤ A.val → S.val ≤ A.val → w R = w S := by
  have hex : ∃ P Q : Gr K V 1, ¬ P.val ≤ A.val ∧ ¬ Q.val ≤ A.val ∧ w Q < w P := by
    by_contra! h
    exact hnstar (const_outside_star hw hA hk hn hproper h)
  obtain ⟨P,Q,hP,hQ,hlt⟩ := hex
  obtain ⟨L,_⟩ := below A.val (show k-1 ≤ finrank K A.val by rw [A.property]; omega)
  intro R S hR hS
  apply exchange w hR hS (show finrank K A.val = k - 1 + 1 by rw [A.property]; omega)
    (-(((inside 1 A.val).card : ℝ) - (inside 1 L.val).card) * w Q)
  intro H hH _
  obtain ⟨B,_,hb⟩ := extension hw hf hk hn H hH hP
  obtain ⟨C,_,hc⟩ := extension hw hf hk hn H hH hQ
  have ht : H.val < A.val := lt_of_le_of_ne hH (by
    intro he
    have := H.property
    rw [he, A.property] at this
    omega)
  have hBC : wt w C.val < wt w B.val := by
    rw [hb, hc]
    exact add_lt_add_right (mul_lt_mul_of_pos_left hlt (sub_pos.mpr (pts_lt ht))) _
  have hCn : C ∉ F := fun h => (not_lt.mpr (hw.le B)) ((hw.one h) ▸ hBC)
  rw [pts_card_eq (L.property.trans H.property.symm)]
  linarith [hw.zero hCn]

end FT.Rigid
