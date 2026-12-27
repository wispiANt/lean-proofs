module

public import PachTardos.WordBound

@[expose] public section
noncomputable section
namespace PT.W
open Finset
variable {n t m : ℕ} {b : Sizes n} {x y z : Word b} {A B : Row b}
  {i : Fin n} {a : Fin (b i)} {I : Finset (Fin n)}

open Function
variable {J E F : Finset (Fin n)} {u : Word b} {r s : ℕ}

def err (J : Finset (Fin n)) (x z : Word b) := J.filter fun j => x j ≠ z j

@[simp] lemma mem_err : i ∈ err J x z ↔ i ∈ J ∧ x i ≠ z i := mem_filter
lemma err_sub : err J x z ⊆ J := filter_subset _ _

lemma dist_insert (hi : i ∉ J) :
    dist (insert i J) x z = dist J x z + if x i = z i then 0 else 1 := by
  unfold dist
  by_cases h : x i = z i
  · simp [filter_insert,h]
  simp [filter_insert,h,hi]

def Off (i : Fin n) (x y : Word b) := ∀ j, j ≠ i → x j = y j

lemma Off.err_eq (h : Off i x y) (hi : i ∉ J) : err J x z = err J y z := by
  ext j
  by_cases e : j = i
  · subst j; simp [hi]
  simp [h j e]

lemma Off.dist_eq (h : Off i x y) (hi : i ∉ J) : dist J x z = dist J y z :=
  congrArg card (h.err_eq hi)

lemma move_off : Off i (move u i a A x) x := by
  intro j hj
  unfold move
  split <;> simp [hj]

lemma preimage_off (hx : x ∈ compress u i a A) : ∃ y ∈ A, Off i y x := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact ⟨y,hy,fun j e => (move_off j e).symm⟩

lemma comp_mem (hx : x ∈ A) : move u i a A x ∈ compress u i a A :=
  mem_image.mpr ⟨x,hx,rfl⟩

lemma reverse_free (hi : i ∉ J) (ha : compress u i a A = ball J z r) :
    A = ball J z r := by
  refine eq_of_subset_of_card_le ?_ (by rw [← ha,card_compress])
  intro x hx
  have h := comp_mem (u := u) (a := a) hx
  rw [ha,ball,mem_filter,move_off.dist_eq hi] at h
  exact mem_filter.mpr ⟨mem_univ _,h.2⟩

lemma different {k : ℕ} (hk : 2 ≤ k) (v : Fin k) : ∃ w, w ≠ v := by
  by_cases h : v.val = 0
  · exact ⟨⟨1,by omega⟩,fun e => by have := congrArg Fin.val e; simp at this; omega⟩
  exact ⟨⟨0,by omega⟩,fun e => h (congrArg Fin.val e.symm)⟩

lemma third {k : ℕ} (hk : 2 ≤ k) (v w : Fin k) (he : k = 2 → v = w) :
    ∃ d, d ≠ v ∧ d ≠ w := by
  by_cases h : v = w
  · subst w
    obtain ⟨d,hd⟩ := different hk v
    exact ⟨d,hd,hd⟩
  have hk' := mt he h
  by_cases h0 : v.val ≠ 0 ∧ w.val ≠ 0
  · exact ⟨⟨0,by omega⟩,fun e => h0.1 (congrArg Fin.val e.symm),
      fun e => h0.2 (congrArg Fin.val e.symm)⟩
  by_cases h1 : v.val ≠ 1 ∧ w.val ≠ 1
  · exact ⟨⟨1,by omega⟩,fun e => h1.1 (congrArg Fin.val e.symm),
      fun e => h1.2 (congrArg Fin.val e.symm)⟩
  exact ⟨⟨2,by omega⟩,by intro e; have := congrArg Fin.val e; simp at this; omega,
    by intro e; have := congrArg Fin.val e; simp at this; omega⟩

lemma realize (hb : ∀ j, 2 ≤ b j) (z x : Word b) (he : E ⊆ J) :
    ∃ y, err J y z = E ∧ ∀ j ∉ J, y j = x j := by
  choose d hd using fun j => different (hb j) (z j)
  refine ⟨fun j => if j ∈ J then if j ∈ E then d j else z j else x j,?_,by simp_all⟩
  ext j
  by_cases h : j ∈ J
  · by_cases k : j ∈ E <;> simp [h,k,hd]
  simp [h,mt (@he j) h]

lemma boundary (hb : ∀ j, 2 ≤ b j) (hi : i ∉ J)
    (ha : compress u i a A = ball (insert i J) z r)
    (hs : LST.Seed J r E) (x : Word b) :
    ∃ y ∈ A, err J y z = E ∧ ∀ j ∉ insert i J, y j = x j := by
  obtain ⟨w,hw,he⟩ := realize hb z x hs.1
  have ho : Off i (update w i (z i)) w := fun _ h => update_of_ne h _ _
  have hm : update w i (z i) ∈ compress u i a A := by
    rw [ha,ball,mem_filter,dist_insert hi,ho.dist_eq hi]
    have hh : dist J w z = r := (congrArg card hw).trans hs.2
    simp [hh]
  obtain ⟨y,hy,hy'⟩ := preimage_off hm
  refine ⟨y,hy,(hy'.err_eq hi).trans ((ho.err_eq hi).trans hw),?_⟩
  intro j hj
  simp at hj
  rw [hy' j hj.1,ho j hj.1,he j hj.2]

lemma force (h : agree t A B) (hx : x ∈ A) (hy : y ∈ B)
    (hle : J.card < t + (err J x z).card + (err J y z).card)
    (hd : Disjoint (err J x z) (err J y z))
    (hf : ∀ j ∉ insert i J, x j ≠ y j) : x i = y i := by
  by_contra hn
  have hs : same x y ⊆ J \ (err J x z ∪ err J y z) := by
    intro j hj
    have e := mem_same.mp hj
    have hj' : j ∈ J := by
      by_contra h'
      exact hf j (by simp [h',show j ≠ i by rintro rfl; contradiction]) e
    refine mem_sdiff.mpr ⟨hj',?_⟩
    simp [hj',e]
    by_contra hh
    exact disjoint_left.mp hd (mem_err.mpr ⟨hj',e ▸ hh⟩) (mem_err.mpr ⟨hj',hh⟩)
  have h' := (h x hx y hy).trans (card_le_card hs)
  rw [card_sdiff_of_subset (union_subset err_sub err_sub),card_union_of_disjoint hd] at h'
  have hu := card_le_card (show err J x z ∪ err J y z ⊆ J from union_subset err_sub err_sub)
  rw [card_union_of_disjoint hd] at hu
  omega
end PT.W
