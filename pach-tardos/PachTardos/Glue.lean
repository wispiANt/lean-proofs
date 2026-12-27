module

public import PachTardos.Slice
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section

noncomputable section
namespace PT.Height
open Finset PT.Rank
variable {α : Type*} [DecidableEq α] {C J : Finset α} {w : α → ℝ}
  {i : α} {f g : Face α} {K L : ℤ}

def join (i : α) (f g : Face α) : Face α :=
  fun X => if i ∈ X then g (X.erase i) else f X

lemma join_steps (h : Good J K L f g) (hi : i ∉ J) :
    Steps (insert i J) (join i f g) := by
  intro X hx x hx'
  have hs : X.erase i ⊆ J := fun y hy =>
    (mem_insert.mp (hx (mem_of_mem_erase hy))).resolve_left (mem_erase.mp hy).1
  by_cases he : i ∈ X
  · by_cases e : x = i
    · simp [e,insert_eq_of_mem he]
    · have hh := h.high _ hs x ((mem_insert.mp hx').resolve_left e)
      simpa [join,he,erase_insert_of_ne e] using hh
  · have hX : X ⊆ J := by simpa [erase_eq_of_notMem he] using hs
    rcases mem_insert.mp hx' with rfl | h'
    · simpa [join,he] using h.edge X hX
    · have hne : i ≠ x := fun e => hi (e ▸ h')
      simpa [join,he,hne] using h.low X hX x h'

def rowL (C T : Finset α) (d : Face α) := decodeL C T (realized T C.card d)
def rowR (C T : Finset α) (K : ℤ) (d : Face α) :=
  decodeR C T (realized T C.card (fun Y => K-d Y))

lemma faceL (h : Disjoint C (insert i J)) (hi : i ∉ J)
    (d : Face α) :
    weight w (rowL C (insert i J) d) =
      massL w C J (w i) (fun Z => wt w (J \ Z)) d (fun Z => d (insert i Z)) := by
  unfold rowL massL
  rw [decodeL_weight h,sum_powerset_insert hi,← sum_add_distrib]
  refine sum_congr rfl fun Z hz => ?_
  have hn : i ∉ Z := fun he => hi (mem_powerset.mp hz he)
  have h1 : insert i J \ Z = insert i (J \ Z) := by
    ext x
    by_cases he : x = i
    · simp [he,hn]
    · simp [he]
  have h2 : insert i J \ insert i Z = J \ Z := by
    ext x
    by_cases he : x = i
    · simp [he,hi]
    · simp [he]
  rw [h1,h2]
  unfold wt
  rw [prod_insert (by simp [hi])]
  ring

lemma faceR (h : Disjoint C (insert i J)) (hi : i ∉ J)
    (d : Face α) :
    weight w (rowR C (insert i J) K d) =
      massR w C J (w i) (wt w) K d (fun Z => d (insert i Z)) := by
  unfold rowR massR
  rw [decodeR_weight h,sum_powerset_insert hi,← sum_add_distrib]
  refine sum_congr rfl fun Z hz => ?_
  have hn : i ∉ Z := fun he => hi (mem_powerset.mp hz he)
  unfold wt
  rw [prod_insert hn]
  ring

lemma join_pair (h : Disjoint C (insert i J)) (hi : i ∉ J)
    (hg : Good J K L f g) :
    budget K (insert i J) (rowL C (insert i J) (join i f g))
      (rowR C (insert i J) K (join i f g)) :=
  decode_test h (dual_feasible (join_steps hg hi))

def optimum (w : α → ℝ) (C T : Finset α) (K : ℤ) (A B : Finset (Finset α)) :=
  ∀ A' B', A' ⊆ (C ∪ T).powerset → B' ⊆ (C ∪ T).powerset →
    budget K T A' B' → weight w A' * weight w B' ≤ weight w A * weight w B

lemma face_maximal (h : Disjoint C (insert i J)) (hi : i ∉ J)
    (d : Face α) (ho : optimum w C (insert i J) K (rowL C (insert i J) d)
      (rowR C (insert i J) K d)) :
    Maximal w C J (w i) (fun Z => wt w (J \ Z)) (wt w) K C.card
      d (fun Z => d (insert i Z)) := by
  intro f g hg
  have hh := ho (rowL C (insert i J) (join i f g)) (rowR C (insert i J) K (join i f g)) (filter_subset _ _) (filter_subset _ _) (join_pair h hi hg)
  rw [faceL h hi,faceR h hi,faceL h hi,faceR h hi] at hh
  refine le_trans (le_of_eq ?_) hh
  congr 1
  · unfold massL
    refine sum_congr rfl fun Z hz => ?_
    have hn : i ∉ Z := fun he => hi (mem_powerset.mp hz he)
    simp [join,hn]
  · unfold massR
    refine sum_congr rfl fun Z hz => ?_
    have hn : i ∉ Z := fun he => hi (mem_powerset.mp hz he)
    simp [join,hn]
end PT.Height
