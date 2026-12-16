module

public import Dow.Basic

@[expose] public section

/-! Cutting the circle once a predecessor gap has been found. -/

open Finset
namespace Dow.Cut

variable {p L q E M : ℕ} {X Y : Finset ℕ}

/-- Count the sites of an interval by their memberships, allowing E omissions. -/
private theorem cover {a b : ℕ} (ha : L ≤ a) (hb : b < p)
    (he : #(Ico L p \ (X ∪ Y)) ≤ E) :
    b+1 ≤ a + #(X ∩ Icc a b) + #(Y ∩ Icc a b) + E := by
  have hs : Icc a b ⊆ X ∩ Icc a b ∪ (Y ∩ Icc a b ∪ (Ico L p \ (X ∪ Y))) := by
    intro x hx
    simp only [mem_union, mem_inter, mem_sdiff, hx, and_true]
    have hi := mem_Icc.mp hx
    have : x ∈ Ico L p := mem_Ico.mpr ⟨ha.trans hi.1, hi.2.trans_lt hb⟩
    tauto
  have hc := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  rw [Nat.card_Icc] at hc
  omega

/-- Sites below L already account for L-q omissions. -/
private theorem omissions {h u : ℕ}
    (hs : p ≤ #X + #Y + h) (hx : X ⊆ range p) (hy : Y ⊆ range p)
    (hu : #(X ∩ Y) ≤ u) (hl : L ∈ X) (hmin : ∀ x ∈ X, L ≤ x)
    (hr : #(Y ∩ Icc 0 L) ≤ q) (he : h+u+q ≤ L+E) :
    #(Ico L p \ (X ∪ Y)) ≤ E := by
  have hp := mem_range.mp (hx hl)
  have ha : (X ∪ Y) \ Ico L p ⊆ Y ∩ Icc 0 L := by
    intro i hi
    obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
    obtain hi|hi := mem_union.mp hi
    · exact (hj (mem_Ico.mpr ⟨hmin i hi,mem_range.mp (hx hi)⟩)).elim
    refine mem_inter.mpr ⟨hi,mem_Icc.mpr ⟨Nat.zero_le _,?_⟩⟩
    have := mem_range.mp (hy hi)
    rw [mem_Ico] at hj
    omega
  have hb := (card_le_card ha).trans hr
  have hc := card_sdiff_add_card_inter (X ∪ Y) (Ico L p)
  have hd := card_sdiff_add_card_inter (Ico L p) (X ∪ Y)
  rw [inter_comm, Nat.card_Ico] at hd
  have := card_union_add_card_inter X Y
  omega

/-- The local degree bounds and few omissions preclude long inversions. -/
private theorem no_inversion
    (hx : X ⊆ range p) (he : #(Ico L p \ (X ∪ Y)) ≤ E)
    (hr : ∀ x ∈ X, ∀ a, x ≤ a+L → #(Y ∩ Icc a x) ≤ q)
    (hc : ∀ y ∈ Y, ∀ b, b ≤ y+L → #(X ∩ Icc y b) ≤ q)
    (hm : E+2*q < M) (hL : 2*M+E ≤ L+1)
    (y : ℕ) (hy : y ∈ Y) (hly : L ≤ y) (x : ℕ) (hxx : x ∈ X) :
    x < y + M := by
  have local_bound (z : ℕ) (hz : z ∈ Y) (hlz : L ≤ z)
      (w : ℕ) (hw : w ∈ X) (hle : w ≤ z+L) : w < z + M := by
    have := cover hlz (mem_range.mp (hx hw)) he
    have := hr w hw z hle
    have := hc z hz w hle
    omega
  by_contra! h
  let T := X.filter fun w => y + M ≤ w
  obtain ⟨w, hw, hmin⟩ := T.exists_min_image id ⟨x,mem_filter.mpr ⟨hxx,h⟩⟩
  obtain ⟨hw,hw'⟩ := mem_filter.mp hw
  have hwL : y + L < w := by
    by_contra! hle
    exact hw'.not_gt (local_bound _ hy hly _ hw hle)
  let a := max (y+M) (w-L)
  have ha : L ≤ a := by dsimp [a]; omega
  have hb : w-M < p := by have := mem_range.mp (hx hw); omega
  have hX : X ∩ Icc a (w-M) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hj,hji⟩ := mem_inter.mp hj
    rw [mem_Icc] at hji
    dsimp [a] at hji
    have : w ≤ j := hmin j (mem_filter.mpr ⟨hj,by omega⟩)
    omega
  have hY : Y ∩ Icc a (w-M) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hj,hji⟩ := mem_inter.mp hj
    rw [mem_Icc] at hji
    dsimp [a] at hji
    have := local_bound j hj (by omega) w hw (by omega)
    omega
  have ht := cover ha hb he
  rw [hX,hY,card_empty] at ht
  dsimp [a] at ht
  omega

theorem cut {h u : ℕ}
    (hs : p ≤ #X + #Y + h) (hx : X ⊆ range p) (hy : Y ⊆ range p)
    (hu : #(X ∩ Y) ≤ u) (hl : L ∈ X) (hmin : ∀ x ∈ X, L ≤ x)
    (hr : ∀ x ∈ X, ∀ a, x ≤ a+L → #(Y ∩ Icc a x) ≤ q)
    (hc : ∀ y ∈ Y, ∀ b, b ≤ y+L → #(X ∩ Icc y b) ≤ q)
    (he : h+u+q ≤ L+E) (hm : E+2*q < M) (hL : 2*M+E ≤ L+1)
    (hsz : L + M + 1 ≤ #X) :
    ∃ b ∈ X, (∀ x ∈ X, x ≤ b) ∧ ∀ y ∈ Y, b < y + M ∨ y ≤ q + E := by
  have ho := omissions hs hx hy hu hl hmin (hr L hl 0 (by omega)) he
  obtain ⟨b,hb,hmax⟩ := X.exists_max_image id ⟨L,hl⟩
  have hb' := mem_range.mp (hx hb)
  have hsub : X ⊆ Icc L b := fun x h => mem_Icc.mpr ⟨hmin x h,hmax x h⟩
  have hbL := card_le_card hsub
  rw [Nat.card_Icc] at hbL
  have hi := fun y hy hly => no_inversion hx ho hr hc hm hL y hy hly b hb
  refine ⟨b,hb,hmax,?_⟩
  intro y hy'
  by_cases h : L ≤ y
  · exact Or.inl (hi y hy' h)
  have hY : Y ∩ Icc L (y+L) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hj,hji⟩ := mem_inter.mp hj
    rw [mem_Icc] at hji
    have := hi j hj hji.1
    omega
  have hX : #(X ∩ Icc L (y+L)) ≤ q := by
    refine le_trans (card_le_card (inter_subset_inter (Subset.refl X) ?_)) (hc y hy' (y+L) le_rfl)
    intro i hi
    rw [mem_Icc] at hi ⊢
    omega
  have ht := cover (le_refl L) (show y+L < p by omega) ho
  rw [hY,card_empty] at ht
  omega

end Dow.Cut
