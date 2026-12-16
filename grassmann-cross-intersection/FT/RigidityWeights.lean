module

public import FT.RigidityExchange

@[expose] public section

/-! Point weights in quotient fibers. -/

noncomputable section
open Module Finset
open scoped Classical
namespace FT.Rigid

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k : ℕ} {P Q : Gr K V 1}
  {A B : Gr K V k} {F : Finset (Gr K V k)} {w : Gr K V 1 → ℝ}

def fiber (F : Finset (Gr K V k)) (A : Gr K V k) : Prop :=
  ∀ B C : Gr K V k, Disjoint A.val B.val → Disjoint A.val C.val →
    A.val ⊔ B.val = A.val ⊔ C.val → (B ∈ F ↔ C ∈ F)

def mass (F : Finset (Gr K V k)) (w : Gr K V 1 → ℝ) : Prop :=
  ∀ B : Gr K V k, wt w B.val = ind F B

def fullStar (F : Finset (Gr K V k)) : Prop :=
  ∃ P : Gr K V 1, ∀ B : Gr K V k, B ∈ F ↔ P.val ≤ B.val

lemma mass.one (hw : mass F w) (hA : A ∈ F) : wt w A.val = 1 := by
  simp [hw A, ind, hA]

lemma mass.zero (hw : mass F w) (hA : A ∉ F) : wt w A.val = 0 := by
  simp [hw A, ind, hA]

lemma mass.mem (hw : mass F w) (h : wt w A.val = 1) : A ∈ F := by
  by_contra hn
  exact zero_ne_one ((hw.zero hn).symm.trans h)

lemma mass.nonneg (hw : mass F w) (B : Gr K V k) : 0 ≤ wt w B.val := by
  by_cases hB : B ∈ F
  · rw [hw.one hB]; exact zero_le_one
  · rw [hw.zero hB]

lemma mass.le (hw : mass F w) (B : Gr K V k) : wt w B.val ≤ 1 := by
  by_cases hB : B ∈ F
  · rw [hw.one hB]
  · rw [hw.zero hB]; exact zero_le_one

lemma mass.same_fiber (hw : mass F w) (hf : fiber F A)
    (hd : Disjoint A.val B.val) (H : Gr K V k) (he : A.val ⊔ H.val = A.val ⊔ B.val) :
    wt w H.val = wt w B.val := by
  have hd' : Disjoint A.val H.val := by
    rw [disjoint_iff, ← Submodule.finrank_eq_zero]
    have h := Submodule.finrank_sup_add_finrank_inf_eq A.val H.val
    rw [he, sup_dim hd, H.property, B.property] at h
    omega
  simp [hw H, hw B, ind, hf H B hd' hd he]

omit [Fintype K] in
lemma proj_eq {H : Gr K V k} {C : Submodule K V}
    (hc : finrank K C = k + 1) (hH : H.val ≤ C) (hQ : Q.val ≤ C) (hn : ¬Q.val ≤ H.val)
    (hle : Q.val ≤ A.val ⊔ H.val) :
    A.val ⊔ H.val = A.val ⊔ C := by
  have he : H.val ⊔ Q.val = C :=
    Submodule.eq_of_le_of_finrank_eq (sup_le hH hQ) (by rw [join_pt hn, H.property, hc])
  rw [← he, ← sup_assoc, sup_eq_left.mpr hle]

/-- Points with the same image modulo a member have the same weight. -/
lemma fiber_equal (hw : mass F w) (hf : fiber F A)
    (hk : 1 ≤ k) (hn : 2*k ≤ finrank K V)
    (hp : ¬ P.val ≤ A.val) (hq : ¬ Q.val ≤ A.val)
    (hl : Q.val ≤ A.val ⊔ P.val) : w P = w Q := by
  by_cases e : P = Q
  · rw [e]
  obtain ⟨B,hB,hd⟩ := extend_disjoint hp hk (by rw [A.property]; omega)
  have he := join_eq hp hq hl
  have hnQ : ¬ Q.val ≤ B.val := by
    intro hQB
    have htt : B.val ⊓ (A.val ⊔ P.val) = P.val := by
      rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ hB, hd.eq_bot, sup_bot_eq]
    have := le_inf hQB hl
    rw [htt] at this
    exact e (point_le this).symm
  let C : Submodule K V := B.val ⊔ Q.val
  have hc : finrank K C = k + 1 := by unfold C; rw [join_pt hnQ, B.property]
  have hpC : P.val ≤ C := hB.trans le_sup_left
  have hqC : Q.val ≤ C := le_sup_right
  have hab : A.val ⊔ C = A.val ⊔ B.val := by
    unfold C
    rw [← sup_assoc, sup_eq_left.mpr (hl.trans (sup_le_sup_left hB _))]
  apply exchange w hpC hqC hc (wt w B.val)
  intro H hH hs
  apply hw.same_fiber hf hd
  rw [← hab]
  rcases hs with ⟨hPH,hQH⟩ | ⟨hQH,hPH⟩
  · exact proj_eq hc hH hqC hQH (hl.trans (sup_le_sup_left hPH _))
  · have hPA : P.val ≤ A.val ⊔ Q.val := by rw [he]; exact le_sup_right
    exact proj_eq hc hH hpC hPH (hPA.trans (sup_le_sup_left hQH _))

lemma pts_card_eq {U W : Submodule K V} (h : finrank K U = finrank K W) :
    (inside 1 U).card = (inside 1 W).card := by
  apply (Nat.cast_injective (R := ℝ))
  rw [points_card, points_card, h]

lemma pts_mono {U W : Submodule K V} (h : U ≤ W) : inside 1 U ⊆ inside 1 W := by
  intro P hP
  exact (in_pts P W).mpr (((in_pts P U).mp hP).trans h)

lemma pts_lt {U W : Submodule K V} (h : U < W) :
    ((inside 1 U).card : ℝ) < (inside 1 W).card := by
  apply Nat.cast_lt.mpr
  apply card_lt_card
  refine ⟨pts_mono h.le, ?_⟩
  obtain ⟨P,hP,hP'⟩ := line_in h.not_ge
  exact fun hs => hP' ((in_pts P U).mp (hs ((in_pts P W).mpr hP)))

lemma pts_pos {U : Submodule K V} (h : 1 ≤ finrank K U) : 0 < ((inside 1 U).card : ℝ) := by
  obtain ⟨P,hp⟩ := below U h
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨P, (in_pts P U).mpr hp⟩)

lemma wt_const {U : Submodule K V} {a : ℝ} (h : ∀ P : Gr K V 1, P.val ≤ U → w P = a) :
    wt w U = ((inside 1 U).card : ℝ) * a := by
  unfold wt
  rw [sum_congr rfl (g := fun _ => a) (fun P hp => h P ((in_pts P U).mp hp)),
    sum_const, nsmul_eq_mul]

lemma wt_diff {U W : Submodule K V} (h : U ≤ W) {a : ℝ}
    (ha : ∀ P : Gr K V 1, P.val ≤ W → ¬ P.val ≤ U → w P = a) :
    wt w W = wt w U + (((inside 1 W).card : ℝ) - (inside 1 U).card) * a := by
  unfold wt
  have sub := pts_mono h
  rw [← sum_sdiff sub, add_comm]
  congr 1
  have he : (∑ P ∈ inside 1 W \ inside 1 U, w P) =
      ∑ _P ∈ inside 1 W \ inside 1 U, a := by
    apply sum_congr rfl
    intro P hp
    simp only [mem_sdiff, in_pts] at hp
    exact ha P hp.1 hp.2
  rw [he, sum_const, nsmul_eq_mul, card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)]

lemma extension (hw : mass F w) (hf : fiber F A) (hk : 1 ≤ k)
    (hn : 2*k ≤ finrank K V) (H : Gr K V (k-1)) (hH : H.val ≤ A.val)
    (hp : ¬ P.val ≤ A.val) :
    ∃ B : Gr K V k, P.val ≤ B.val ∧
      wt w B.val = wt w H.val + (((inside 1 A.val).card : ℝ) - (inside 1 H.val).card) * w P := by
  have hpH : ¬P.val ≤ H.val := fun h => hp (h.trans hH)
  let B : Gr K V k := ⟨H.val ⊔ P.val, by rw [join_pt hpH, H.property]; omega⟩
  refine ⟨B, le_sup_right, ?_⟩
  rw [← pts_card_eq (B.property.trans A.property.symm)]
  apply wt_diff (show H.val ≤ B.val from le_sup_left)
  intro X hX hX'
  have hxA : ¬ X.val ≤ A.val := by
    intro hx
    have h := le_inf hX hx
    change X.val ≤ (H.val ⊔ P.val) ⊓ A.val at h
    rw [sup_inf_assoc_of_le _ hH, (pt_disj hp).eq_bot, sup_bot_eq] at h
    exact hX' h
  exact (fiber_equal hw hf hk hn hp hxA (hX.trans (sup_le_sup_right hH _))).symm

end FT.Rigid
