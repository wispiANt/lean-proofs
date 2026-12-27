module

public import PachTardos.Glue
public import PachTardos.Pivots

@[expose] public section

noncomputable section
namespace PT.Rank
open Finset
variable {α : Type*} [DecidableEq α] {I E : Finset α} {w : α → ℝ}
  {i : α} {P M A B : Finset (Finset α)}

def plus (i : α) (A : Finset (Finset α)) := A.filter fun E => i ∉ E
def minus (i : α) (A : Finset (Finset α)) :=
  (A.filter fun E => i ∈ E).image fun E => E.erase i
def assemble (i : α) (P M : Finset (Finset α)) := P ∪ M.image (insert i)
def downset (A : Finset (Finset α)) := ∀ E ∈ A, ∀ F ⊆ E, F ∈ A
def active (i : α) (A : Finset (Finset α)) := (plus i A \ minus i A).Nonempty

lemma minus_iff : E ∈ minus i A ↔ i ∉ E ∧ insert i E ∈ A := by
  constructor
  · intro h
    obtain ⟨X,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hx,hi⟩ := mem_filter.mp hx
    exact ⟨notMem_erase _ _,by rwa [insert_erase hi]⟩
  · rintro ⟨hi,h⟩
    exact mem_image.mpr ⟨insert i E,mem_filter.mpr ⟨h,mem_insert_self _ _⟩,erase_insert hi⟩

lemma split_id (i : α) (A : Finset (Finset α)) :
    assemble i (plus i A) (minus i A) = A := by
  ext E
  constructor
  · intro h
    rcases mem_union.mp h with hp | hm
    · exact (mem_filter.mp hp).1
    obtain ⟨F,hf,rfl⟩ := mem_image.mp hm
    exact (minus_iff.mp hf).2
  · intro h
    by_cases hi : i ∈ E
    · exact mem_union_right _ (mem_image.mpr ⟨E.erase i,minus_iff.mpr
        ⟨notMem_erase _ _,by rwa [insert_erase hi]⟩,insert_erase hi⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hi⟩)

lemma assemble_weight (w : α → ℝ) (hp : ∀ E ∈ P, i ∉ E) (hm : ∀ E ∈ M, i ∉ E) :
    weight w (assemble i P M) = weight w P + w i * weight w M := by
  have hd : Disjoint P (M.image (insert i)) := by
    refine disjoint_left.mpr fun E he hh => ?_
    obtain ⟨F,hf,rfl⟩ := mem_image.mp hh
    exact hp _ he (mem_insert_self _ _)
  unfold assemble weight
  rw [sum_union hd,sum_image,mul_sum]
  · congr 1
    exact sum_congr rfl fun E he => prod_insert (hm E he)
  · intro E he F hf h
    simpa [erase_insert (hm E he),erase_insert (hm F hf)] using
      congrArg (fun X : Finset α => X.erase i) h

lemma split_weight (w : α → ℝ) (i : α) (A : Finset (Finset α)) :
    weight w A = weight w (plus i A) + w i * weight w (minus i A) :=
  (congrArg (weight w) (split_id i A)).symm.trans
    (assemble_weight w (fun _ he => (mem_filter.mp he).2) (fun _ he => (minus_iff.mp he).1))

lemma sub_minus (hd : downset A) : minus i A ⊆ plus i A := by
  intro E he
  obtain ⟨hn,hm⟩ := minus_iff.mp he
  exact mem_filter.mpr ⟨hd _ hm _ (subset_insert _ _),hn⟩

lemma assemble_ground (hp : ∀ E ∈ P, E ⊆ I) (hm : M ⊆ P) :
    assemble i P M ⊆ (insert i I).powerset := by
  intro E he
  apply mem_powerset.mpr
  rcases mem_union.mp he with h | h
  · exact (hp _ h).trans (subset_insert _ _)
  · obtain ⟨F,hf,rfl⟩ := mem_image.mp h
    exact insert_subset_insert i (hp _ (hm hf))

lemma plus_ground (ha : A ⊆ (insert i I).powerset) :
    ∀ E ∈ plus i A, E ⊆ I := by
  intro E he x hx
  obtain ⟨he,hn⟩ := mem_filter.mp he
  exact (mem_insert.mp (mem_powerset.mp (ha he) hx)).resolve_left (fun e => hn (e ▸ hx))

lemma plus_below (ha : ∀ E ∈ A, ∀ x ∈ E, i ∉ E → insert i (E.erase x) ∈ A)
    (hd : downset A) : below (plus i A) (minus i A) := by
  intro E he F hf
  obtain ⟨he,hn⟩ := mem_filter.mp he
  obtain ⟨x,hx,hf'⟩ := not_subset.mp hf.2
  have hs : F ⊆ E.erase x := fun y hy => mem_erase.mpr ⟨fun heq => hf' (heq ▸ hy),hf.1 hy⟩
  exact minus_iff.mpr ⟨fun h => hn (hf.1 h),hd _ (ha E he x hx hn) _ (insert_subset_insert i hs)⟩

lemma assemble_cases (h : E ∈ assemble i P M) :
    E ∈ P ∨ ∃ X ∈ M, E = insert i X := by
  rcases mem_union.mp h with h | h
  · exact Or.inl h
  obtain ⟨X,hX,rfl⟩ := mem_image.mp h
  exact Or.inr ⟨X,hX,rfl⟩
end PT.Rank

namespace PT.Rank
open Finset
variable {α : Type*} [DecidableEq α] {I : Finset α} {w : α → ℝ}
  {i : α} {P M Q N A B : Finset (Finset α)} {r : ℕ}

def admissible (r : ℕ) (A B : Finset (Finset α)) :=
  ∀ E ∈ A, ∀ F ∈ B, (E ∪ F).card ≤ r
def best (w : α → ℝ) (I : Finset α) (r : ℕ) (A B : Finset (Finset α)) :=
  ∀ A' B', A' ⊆ I.powerset → B' ⊆ I.powerset → admissible r A' B' →
    weight w A' * weight w B' ≤ weight w A * weight w B

lemma split_pair (ha : A ⊆ (insert i I).powerset) (hb : B ⊆ (insert i I).powerset)
    (hda : downset A) (hdb : downset B) (ht : admissible r A B) :
    Pair I r (plus i A) (minus i A) (plus i B) (minus i B) := by
  refine ⟨plus_ground ha,plus_ground hb,sub_minus hda,sub_minus hdb,
    fun E he F hf => ht E (mem_filter.mp he).1 F (mem_filter.mp hf).1,?_,?_⟩
  · intro E he F hf
    obtain ⟨hne,he⟩ := minus_iff.mp he
    obtain ⟨hf,hnf⟩ := mem_filter.mp hf
    have h := ht _ he _ hf
    rw [insert_union,card_insert_of_notMem (by simp [hne,hnf])] at h
    exact h
  · intro E he F hf
    obtain ⟨he,hne⟩ := mem_filter.mp he
    obtain ⟨hnf,hf⟩ := minus_iff.mp hf
    have h := ht _ he _ hf
    rw [union_insert,card_insert_of_notMem (by simp [hne,hnf])] at h
    exact h

lemma pair_assemble (h : Pair I r P M Q N) :
    admissible r (assemble i P M) (assemble i Q N) := by
  intro E he F hf
  rcases assemble_cases he with he | ⟨X,hx,rfl⟩ <;>
    rcases assemble_cases hf with hf | ⟨Y,hy,rfl⟩
  · exact h.budget _ he _ hf
  · rw [union_insert]
    exact (card_insert_le _ _).trans (h.strictRight _ he _ hy)
  · rw [insert_union]
    exact (card_insert_le _ _).trans (h.strictLeft _ hx _ hf)
  · rw [insert_union,union_insert,insert_idem]
    exact (card_insert_le _ _).trans (h.strictLeft _ hx _ (h.subRight hy))

lemma split_best (hi : i ∉ I) (ho : best w (insert i I) r A B) :
    BestPair w (w i) I r (plus i A) (minus i A) (plus i B) (minus i B) := by
  intro P M Q N h
  have hh := ho (assemble i P M) (assemble i Q N) (assemble_ground h.left h.subLeft)
    (assemble_ground h.right h.subRight) (pair_assemble h)
  rw [assemble_weight w (fun E he ht => hi (h.left E he ht))
       (fun E he ht => hi (h.left E (h.subLeft he) ht)),
      assemble_weight w (fun E he ht => hi (h.right E he ht))
       (fun E he ht => hi (h.right E (h.subRight he) ht)),
      split_weight w i A,split_weight w i B] at hh
  exact hh
end PT.Rank
