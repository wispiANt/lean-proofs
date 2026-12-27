module

public import PachTardos.Split
public import PachTardos.Capture
public import PachTardos.Activity

@[expose] public section

noncomputable section
namespace PT.Height
open Finset PT.Rank
variable {α : Type*} [DecidableEq α] {C J E : Finset α} {w : α → ℝ}
  {i : α} {f : Face α} {K : ℤ}

lemma rowL_iff : E ∈ rowL C J f ↔ E ⊆ C ∪ J ∧ ((C ∩ E).card : ℤ) ≤ f (J \ E) := by
  simp only [rowL,decodeL,mem_filter,mem_powerset,mem_realized,left,
    sdiff_subset,card_le_card (show C ∩ E ⊆ C from inter_subset_left),true_and]

lemma rowR_iff : E ∈ rowR C J K f ↔ E ⊆ C ∪ J ∧ ((C ∩ E).card : ℤ) ≤ K-f (J ∩ E) := by
  simp only [rowR,decodeR,mem_filter,mem_powerset,mem_realized,right,
    inter_subset_left,card_le_card (show C ∩ E ⊆ C from inter_subset_left),true_and]

lemma minus_left (hc : i ∉ C) (hi : i ∉ J) :
    minus i (rowL C (insert i J) f) = rowL C J f := by
  ext E
  rw [minus_iff,rowL_iff,rowL_iff]
  by_cases hn : i ∈ E
  · have h : ¬ E ⊆ C ∪ J := fun hh => (show i ∉ C ∪ J by simp [hc,hi]) (hh hn)
    simp [hn,h]
  have h1 : C ∩ insert i E = C ∩ E := by
    ext x
    by_cases h : x = i <;> simp [h,hc]
  have h2 : insert i J \ insert i E = J \ E := by
    ext x
    by_cases h : x = i <;> simp [h,hi]
  have h3 : insert i E ⊆ C ∪ insert i J ↔ E ⊆ C ∪ J := by
    rw [union_insert]
    exact ⟨fun h x hx => (mem_insert.mp (h (mem_insert_of_mem hx))).resolve_left
      (fun e => hn (e ▸ hx)),insert_subset_insert i⟩
  rw [h1,h2,h3]
  simp [hn]

lemma minus_right (hc : i ∉ C) (hi : i ∉ J) :
    minus i (rowR C (insert i J) K f) = rowR C J K (fun Z => f (insert i Z)) := by
  ext E
  rw [minus_iff,rowR_iff,rowR_iff]
  by_cases hn : i ∈ E
  · have h : ¬ E ⊆ C ∪ J := fun hh => (show i ∉ C ∪ J by simp [hc,hi]) (hh hn)
    simp [hn,h]
  have h1 : C ∩ insert i E = C ∩ E := by
    ext x
    by_cases h : x = i <;> simp [h,hc]
  have h2 : insert i J ∩ insert i E = insert i (J ∩ E) := by
    ext x
    by_cases h : x = i <;> simp [h]
  have h3 : insert i E ⊆ C ∪ insert i J ↔ E ⊆ C ∪ J := by
    rw [union_insert]
    exact ⟨fun h x hx => (mem_insert.mp (h (mem_insert_of_mem hx))).resolve_left
      (fun e => hn (e ▸ hx)),insert_subset_insert i⟩
  rw [h1,h2,h3]
  simp [hn]

lemma absent_left (h : Disjoint C (insert i J)) (hi : i ∉ J) :
    absent w C J (w i) (fun Z => wt w (J \ Z)) f =
      w i * weight w (minus i (rowL C (insert i J) f)) := by
  have hc : i ∉ C := fun hh => disjoint_left.mp h hh (mem_insert_self _ _)
  rw [minus_left hc hi,rowL,decodeL_weight (h.mono_right (subset_insert _ _)),mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma absent_right (h : Disjoint C (insert i J)) (hi : i ∉ J) :
    absent w C J (w i) (wt w) (fun Z => K-f (insert i Z)) =
      w i * weight w (minus i (rowR C (insert i J) K f)) := by
  have hc : i ∉ C := fun hh => disjoint_left.mp h hh (mem_insert_self _ _)
  rw [minus_right hc hi,rowR,decodeR_weight (h.mono_right (subset_insert _ _)),mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma active_mass {A B : Finset (Finset α)} {r : ℕ}
    (hi : i ∉ J) (hw : ∀ x ∈ J, 1 ≤ w x) (hb : 0 ≤ w i)
    (ha : A ⊆ (insert i J).powerset) (hb' : B ⊆ (insert i J).powerset)
    (hda : downset A) (hdb : downset B) (ht : admissible r A B)
    (ho : Rank.best w (insert i J) r A B)
    (hne : active i A) (hq : 0 < weight w B) :
    (1+w i)*(w i*weight w (minus i A)) ≤ weight w A := by
  rw [split_weight w i B] at hq
  have hh := active_bound hw hb (split_pair ha hb' hda hdb ht) (split_best hi ho) hne hq
  rw [split_weight w i A]
  linarith only [hh]
end PT.Height
