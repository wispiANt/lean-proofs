module

public import FT.RigidityGeometry

@[expose] public section

/-! The independent transversal lemma (informal-proof.md Appendix A §5), in primal form.
The starting subspace C plays the role of quotienting out previously chosen directions. -/
open Module Finset
open scoped Classical
namespace FT
variable {K V ι : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

variable {k : ι → ℕ} (F : ∀ i, Finset (Gr K V (k i)))

def common (i : ι) : Submodule K V := (F i).inf Subtype.val

def ChoiceOn (S : Finset ι) (f : ι → Submodule K V) : Prop :=
  ∀ i ∈ S, ∃ A ∈ F i, A.val = f i

def CrossIn (S : Finset ι) (C : Submodule K V) : Prop :=
  ∀ f, ChoiceOn F S f → C ⊓ S.inf f ≠ ⊥

def Cross (S : Finset ι) : Prop := CrossIn F S ⊤


theorem cut_transversal (S : Finset ι) (C : Submodule K V)
    (h : ∀ J ⊆ S, finrank K (C ⊓ J.inf (common F) : Submodule K V) + J.card ≤ finrank K C) :
    ∃ f, ChoiceOn F S f ∧ finrank K (C ⊓ S.inf f : Submodule K V) + S.card ≤ finrank K C := by
  induction S using Finset.strongInductionOn generalizing C with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · exact ⟨fun _ => ⊤, by simp [ChoiceOn], by rw [Finset.inf_empty,inf_top_eq,card_empty,add_zero]⟩
    by_cases ht : ∃ J ⊂ S, J.Nonempty ∧
        finrank K (C ⊓ J.inf (common F) : Submodule K V) + J.card = finrank K C
    · obtain ⟨J,hJ,hn,he⟩ := ht
      obtain ⟨f,hf,hfd⟩ := ih J hJ C (fun U hu => h U (hu.trans hJ.1))
      have hc : C ⊓ J.inf (common F) = C ⊓ J.inf f := by
        refine Submodule.eq_of_le_of_finrank_le (inf_le_inf_left _ (Finset.le_inf ?_)) (by omega)
        intro j hj
        obtain ⟨A,hA,ha⟩ := hf j hj
        rw [← ha]
        exact (Finset.inf_le (f := common F) hj).trans (Finset.inf_le hA)
      obtain ⟨g,hg,hgd⟩ := ih (S \ J) (sdiff_ssubset hJ.1 hn) (C ⊓ J.inf (common F)) (by
        intro U hu
        have hd : Disjoint J U := Finset.disjoint_sdiff.mono_right hu
        have h' := h (J ∪ U) (union_subset hJ.1 (hu.trans sdiff_subset))
        rw [Finset.inf_union, ← inf_assoc, card_union_of_disjoint hd] at h'
        omega)
      let u := fun j => if j ∈ J then f j else g j
      refine ⟨u, ?_, ?_⟩
      · intro j hj
        by_cases hm : j ∈ J
        · simpa [u,hm] using hf j hm
        · simpa [u,hm] using hg j (mem_sdiff.mpr ⟨hj,hm⟩)
      have hu : S.inf u = J.inf f ⊓ (S \ J).inf g := by
        calc
          _ = (J ∪ (S \ J)).inf u := by rw [union_sdiff_of_subset hJ.1]
          _ = _ := by
            rw [Finset.inf_union]
            exact congrArg₂ (· ⊓ ·) (Finset.inf_congr rfl (fun j hj => ite_eq_left hj))
              (Finset.inf_congr rfl (fun j hj => ite_eq_right (mem_sdiff.mp hj).2))
      rw [hu, ← inf_assoc, ← hc]
      have := card_sdiff_add_card_eq_card hJ.1
      omega
    · have hcut : ∃ A ∈ F i, ¬ C ≤ A.val := by
        by_contra! he
        have h' := h {i} (singleton_subset_iff.mpr hi)
        have hci : C ≤ common F i := Finset.le_inf he
        rw [Finset.inf_singleton, inf_eq_left.mpr hci, card_singleton] at h'
        omega
      obtain ⟨A,hA,ha⟩ := hcut
      have hlt := Submodule.finrank_lt_finrank_of_lt
        (show C ⊓ A.val < C from lt_of_le_not_ge inf_le_left (fun t => ha (t.trans inf_le_right)))
      obtain ⟨⟨B,hb⟩,hab,hbc⟩ := Rigid.between (k := finrank K C - 1) (inf_le_left : C ⊓ A.val ≤ C)
        (by omega) (by omega)
      change C ⊓ A.val ≤ B at hab
      change B ≤ C at hbc
      obtain ⟨g,hg,hgd⟩ := ih (S.erase i) (erase_ssubset hi) B (by
        intro J hJ
        rcases J.eq_empty_or_nonempty with rfl|hn
        · rw [Finset.inf_empty,inf_top_eq,card_empty,add_zero]
        have hj : J ⊂ S := ⟨hJ.trans (erase_subset i S),
          fun t => (notMem_erase i S) (hJ (t hi))⟩
        have hne := lt_of_le_of_ne (h J hj.1) (fun e => ht ⟨J,hj,hn,e⟩)
        have hdim := h J hj.1
        have hm := Submodule.finrank_mono (inf_le_inf_right (J.inf (common F)) hbc)
        omega)
      let u := fun j => if j = i then A.val else g j
      refine ⟨u, ?_, ?_⟩
      · intro j hj
        by_cases e : j = i
        · subst j; exact ⟨A,hA,by simp [u]⟩
        simpa [u,e] using hg j (mem_erase.mpr ⟨e,hj⟩)
      have hu : S.inf u = A.val ⊓ (S.erase i).inf g := by
        calc
          _ = (insert i (S.erase i)).inf u := by rw [insert_erase hi]
          _ = _ := by
            rw [Finset.inf_insert, show u i = A.val by simp [u]]
            exact congrArg (A.val ⊓ ·)
              (Finset.inf_congr rfl (fun j hj => ite_eq_right (mem_erase.mp hj).1))
      rw [hu, ← inf_assoc]
      have hm := Submodule.finrank_mono (inf_le_inf_right ((S.erase i).inf g) hab)
      rw [card_erase_of_mem hi] at hgd
      omega
end FT
