module

public import FT.Counts
public import FT.Transversal
public import FT.RigidityGeometry

@[expose] public section

/-! Families indexed by a finite set of slots. All products are normalized by star sizes. -/
noncomputable section
open Module Finset
open scoped Classical
namespace FT
variable {K V ι : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k : ι → ℕ} {S : Finset ι} {F : ∀ i, Finset (Gr K V (k i))}
  {j : ℕ} {C : Submodule K V} {i : ι}

lemma field_gt_one (K : Type) [Field K] [Fintype K] : (1:ℝ) < Fintype.card K := by
  linarith [card_ge_two K]

lemma ratio_card (A : Finset (Gr K V j)) (hj : j ≤ finrank K V) (P : Gr K V 1) :
    ratio A = (A.card : ℝ) / (star j P.val).card := by
  have h : (Fintype.card (Gr K V j) : ℝ) ≠ 0 := by exact_mod_cast (gr_card_pos hj).ne'
  rw [ratio, ← dens_star P.val P.property hj, dens, dens, div_div_div_cancel_right₀ h]

lemma star_pos (P : Gr K V 1) (hj : 0 < j) (hn : j ≤ finrank K V) :
    0 < ((star j P.val).card : ℝ) := by
  obtain ⟨A,hA,_⟩ := Rigid.between (le_top : P.val ≤ ⊤) (P.property.le.trans hj)
    (by rw [finrank_top]; exact hn)
  exact_mod_cast Finset.card_pos.mpr (show (star j P.val).Nonempty from
    ⟨A,mem_filter.mpr ⟨mem_univ _,hA⟩⟩)

lemma ratio_nonneg (A : Finset (Gr K V j)) : 0 ≤ ratio A := by
  rw [ratio, dens]
  have hh (n : ℕ) : 0 ≤ qnum (Fintype.card K) n :=
    (qnum_zero _).symm.le.trans (qnum_mono (field_gt_one K) (Nat.zero_le n))
  exact div_nonneg (by positivity) (div_nonneg (hh _) (hh _))

lemma ratio_star (P : Gr K V 1) (hj : 0 < j) (hn : j ≤ finrank K V) :
    ratio (star j P.val) = 1 := by
  rw [ratio_card _ hn P, div_self (star_pos P hj hn).ne']

lemma ratio_pos_of_mem (A : Finset (Gr K V j)) (hj : 0 < j) (hn : j ≤ finrank K V)
    (ha : A.Nonempty) : 0 < ratio A := by
  obtain ⟨P⟩ := gr_nonempty (hj.trans_le hn)
  rw [ratio_card A hn P]
  exact div_pos (by exact_mod_cast Finset.card_pos.mpr ha) (star_pos P hj hn)

lemma star_iff (P : Gr K V 1) (A : Gr K V j) : A ∈ star j P.val ↔ P.val ≤ A.val := by
  simp [star]

lemma star_sep {A : Submodule K V} (ha : finrank K A ≤ j) (hj : j < finrank K V)
    (P : Gr K V 1) (h : ∀ B ∈ star j A, P.val ≤ B.val) : P.val ≤ A := by
  by_contra he
  obtain ⟨D,had,hd⟩ := (Rigid.pt_disj he).symm.exists_isCompl
  have hr := Submodule.finrank_add_eq_of_isCompl hd
  rw [P.property] at hr
  obtain ⟨B,hab,hbd⟩ := Rigid.between had ha (by omega)
  have hp := (h B (mem_filter.mpr ⟨mem_univ _,hab⟩)).trans hbd
  have := hd.disjoint.eq_bot
  rw [inf_eq_right.mpr hp] at this
  have hh := P.property
  rw [this,finrank_bot] at hh
  contradiction

lemma star_unique (hj : 0 < j) (hn : j < finrank K V) {P Q : Gr K V 1}
    (h : star j P.val = star j Q.val) : P = Q := by
  apply Rigid.point_le
  apply star_sep (Q.property.le.trans hj) hn
  rw [← h]
  exact fun A ha => (star_iff _ _).mp ha

omit [Fintype K] [FiniteDimensional K V] in
lemma CrossIn.fix (hc : CrossIn F S C) (hi : i ∈ S) {A : Gr K V (k i)} (hA : A ∈ F i) :
    CrossIn F (S.erase i) (C ⊓ A.val) := by
  intro g hg
  let f := fun j => if j = i then A.val else g j
  have hf : ChoiceOn F S f := by
    intro j hj
    by_cases e : j = i
    · subst j; exact ⟨A,hA,by simp [f]⟩
    simpa [f,e] using hg j (mem_erase.mpr ⟨e,hj⟩)
  have hh := hc f hf
  have he : S.inf f = A.val ⊓ (S.erase i).inf g := by
    calc
      _ = (insert i (S.erase i)).inf f := by rw [insert_erase hi]
      _ = _ := by
        rw [Finset.inf_insert, show f i = A.val by simp [f]]
        exact congrArg (A.val ⊓ ·) (Finset.inf_congr rfl (fun j hj => ite_eq_right (mem_erase.mp hj).1))
  rwa [he, ← inf_assoc] at hh

omit [Fintype K] [FiniteDimensional K V] in
lemma CrossIn.mono (hc : CrossIn F S C) {D : Submodule K V} (h : C ≤ D) : CrossIn F S D :=
  fun f hf he => hc f hf (bot_unique ((inf_le_inf_right _ h).trans he.le))

omit [Fintype K] [FiniteDimensional K V] in
lemma choice_exists (hne : ∀ i ∈ S, (F i).Nonempty) : ∃ f, ChoiceOn F S f := by
  classical
  refine ⟨fun i => if h : i ∈ S then (hne i h).choose.val else ⊤, ?_⟩
  intro i hi
  exact ⟨_, (hne i hi).choose_spec, by simp [hi]⟩

omit [Fintype K] in
lemma CrossIn.pos (hc : CrossIn F S C) (hne : ∀ i ∈ S, (F i).Nonempty) :
    0 < finrank K C := by
  obtain ⟨f,hf⟩ := choice_exists hne
  exact Nat.pos_of_ne_zero fun e => hc f hf (by rw [Submodule.finrank_eq_zero.mp e, bot_inf_eq])

def Full (F : ∀ i, Finset (Gr K V (k i))) (S : Finset ι) : Prop :=
  ∃ P : Gr K V 1, ∀ i ∈ S, F i = star (k i) P.val

def Exception (F : ∀ i, Finset (Gr K V (k i))) (S : Finset ι) : Prop :=
  S.card = 2 ∧ ∃ D : Submodule K V, finrank K D + 1 = finrank K V ∧
    ∀ i ∈ S, 2*k i = finrank K V ∧ F i = inside (k i) D

structure Critical (F : ∀ i, Finset (Gr K V (k i))) (S : Finset ι) : Prop where
  rank : ∀ i ∈ S, 0 < k i ∧ k i < finrank K V
  cross : Cross F S
  large : 1 ≤ ∏ i ∈ S, ratio (F i)

lemma Critical.ne (H : Critical F S) (hi : i ∈ S) : (F i).Nonempty := by
  by_contra! he
  have h := H.large
  rw [← mul_prod_erase _ _ hi, he, show ratio (∅ : Finset (Gr K V (k i))) = 0 by
    simp [ratio,dens], zero_mul] at h
  linarith

lemma Critical.pos (H : Critical F S) (hi : i ∈ S) : 0 < ratio (F i) :=
  ratio_pos_of_mem _ (H.rank i hi).1 (H.rank i hi).2.le (H.ne hi)

lemma Critical.erase (H : Critical F S) (hi : i ∈ S)
    (hp : 1 ≤ ∏ j ∈ S.erase i, ratio (F j)) : Critical F (S.erase i) := by
  obtain ⟨A,ha⟩ := H.ne hi
  exact ⟨fun j hj => H.rank j (mem_of_mem_erase hj), (CrossIn.fix H.cross hi ha).mono le_top, hp⟩


lemma Critical.fill (H : Critical F S) (P : Gr K V 1)
    (hp : ∀ i ∈ S, ∀ A ∈ F i, P.val ≤ A.val) : Full F S := by
  have hs (i) (hi : i ∈ S) : F i ⊆ star (k i) P.val :=
    fun A h => (star_iff _ _).mpr (hp i hi A h)
  refine ⟨P, fun i hi => eq_of_subset_of_card_le (hs i hi) ?_⟩
  have hle (j) (hj : j ∈ S) : ratio (F j) ≤ 1 := by
    obtain ⟨h1,h2⟩ := H.rank j hj
    rw [ratio_card _ h2.le P, div_le_iff₀ (star_pos P h1 h2.le), one_mul]
    exact_mod_cast card_le_card (hs j hj)
  have he : (∏ j ∈ S.erase i, ratio (F j)) ≤ 1 :=
    prod_le_one₀ (fun _ _ => ratio_nonneg _) fun _ hj => hle _ (mem_of_mem_erase hj)
  have h := H.large
  rw [← mul_prod_erase _ _ hi] at h
  have h' := h.trans (mul_le_of_le_one_right (H.pos hi).le he)
  obtain ⟨h1,h2⟩ := H.rank i hi
  rw [ratio_card _ h2.le P, le_div_iff₀ (star_pos P h1 h2.le), one_mul] at h'
  exact_mod_cast h'

lemma extremal_ratios (h : Full F S ∨ Exception F S)
    (hr : ∀ i ∈ S, 0 < k i ∧ k i < finrank K V) : ∀ i ∈ S, ratio (F i) = 1 := by
  intro i hi
  obtain ⟨hp,hn⟩ := hr i hi
  rcases h with ⟨P,hP⟩|⟨_,D,hD,he⟩
  · rw [hP i hi, ratio_star P hp hn.le]
  obtain ⟨hk,hf⟩ := he i hi
  rw [hf,ratio,dens_inside D hD hn.le,show finrank K V - k i = k i by omega]
  exact div_self (div_pos (qnum_pos (field_gt_one K) hp)
    (qnum_pos (field_gt_one K) (hp.trans hn))).ne'

end FT
