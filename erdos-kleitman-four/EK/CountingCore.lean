module

public import EK.CountingPerm

@[expose] public section


open Finset EMC Equiv
noncomputable section
namespace EK.Counting

abbrev Block (k : ℕ) := Finset (Point k)
variable {k : ℕ} {F : Family k} {A B C D Y : Block k}

def rem (A B C : Block k) := univ \ (A ∪ B ∪ C)
def pair (F : Family k) (A B : Block k) := ind F A * ind F B
def tri (F : Family k) (A B C : Block k) := pair F A B * ind F C
def charge (F : Family k) (A B C : Block k) : ℝ :=
  if A ∈ F ∧ B ∈ F ∧ C ∉ F ∧ rem A B C ∉ F then 1 else 0

def two (i j : ℕ) (f : Block k → Block k → ℝ) :=
  avg (layer i univ) (fun X => avg (layer j (univ \ X)) (f X))
def three (f : Block k → Block k → Block k → ℝ) :=
  avg (layer k univ) (fun X => avg (layer k (univ \ X)) (fun Y =>
    avg (layer k ((univ \ X) \ Y)) (f X Y)))

def Up (F : Family k) := ∀ A ∈ F, ∀ B : Block k, A ⊆ B → B ∈ F

lemma pick (U : Block k) (hu : U.card ≤ 3*k+1) :
    ∃ X : Block k, X.card = k ∧ Disjoint U X := by
  have h : k ≤ (univ \ U).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  obtain ⟨X,hs,c⟩ := exists_subset_card_eq h
  exact ⟨X,c,disjoint_sdiff.mono_right hs⟩

structure Rows (A B C D : Block k) : Prop where
  ca : A.card = k
  cb : B.card = k
  cc : C.card = k
  cd : D.card = k
  ab : Disjoint A B
  ac : Disjoint A C
  ad : Disjoint A D
  bc : Disjoint B C
  bd : Disjoint B D
  cd' : Disjoint C D

lemma rows (k : ℕ) : ∃ A B C D : Block k, Rows A B C D := by
  obtain ⟨A,a,_⟩ := pick (∅ : Block k) (by simp)
  obtain ⟨B,b,ab⟩ := pick A (by omega)
  obtain ⟨C,c,u⟩ := pick (A ∪ B) (by rw [card_union_of_disjoint ab]; omega)
  obtain ⟨D,d,v⟩ := pick (A ∪ B ∪ C)
    (by rw [card_union_of_disjoint u, card_union_of_disjoint ab]; omega)
  simp only [disjoint_union_left] at u v
  exact ⟨A,B,C,D,a,b,c,d,ab,u.1,v.1.1,u.2,v.1.2,v.2⟩

lemma Rows.act (r : Rows A B C D) (σ : Perm (Point k)) :
    Rows (act σ A) (act σ B) (act σ C) (act σ D) := by
  rcases r with ⟨a,b,c,d,ab,ac,ad,bc,bd,cd⟩
  constructor <;> simp [Counting.act, *, Finset.disjoint_map]

lemma rem_card (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) :
    (rem A B C).card = 4*k+1 - (A.card+B.card+C.card) := by
  rw [rem, card_sdiff_of_subset (subset_univ _),
    card_union_of_disjoint (disjoint_union_left.mpr ⟨ac,bc⟩),
    card_union_of_disjoint ab, card_univ, Fintype.card_fin]

lemma act_rem (σ : Perm (Point k)) (A B C : Block k) :
    act σ (rem A B C) = rem (act σ A) (act σ B) (act σ C) := by
  simp [rem, act, Finset.map_sdiff, Finset.map_union]

lemma ne (h : Disjoint A B) (ha : 0 < A.card) : A ≠ B := by
  rintro rfl
  obtain ⟨x,hx⟩ := card_pos.mp ha
  exact disjoint_left.mp h hx hx

lemma bad (h : NoFour F) (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F)
    (a : 0 < A.card) (b : 0 < B.card) (c : 0 < C.card)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (ad : Disjoint A D) (bd : Disjoint B D) (cd : Disjoint C D) : D ∉ F :=
  fun hd => h A ha B hb C hc D hd (ne ab a) (ne ac a) (ne ad a) (ne bc b) (ne bd b)
    (ne cd c) ab ac ad bc bd cd

lemma bad_rem (h : NoFour F) (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F)
    (a : 0 < A.card) (b : 0 < B.card) (c : 0 < C.card)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) : rem A B C ∉ F := by
  have d : Disjoint (A ∪ B ∪ C) (rem A B C) := disjoint_sdiff
  simp only [disjoint_union_left] at d
  exact bad h ha hb hc a b c ab ac bc d.1.1 d.1.2 d.2

end EK.Counting
