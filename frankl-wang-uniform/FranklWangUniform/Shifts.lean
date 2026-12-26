module

public import FranklWangUniform.Endpoint

@[expose] public section

/-!
The shift and union-preservation arguments are adapted from the repository's
`erdos-frankl-cross/ThreeWise/Shift.lean`
and `Reduction.lean`. We only need the diagonal union condition on a fixed layer.
-/

namespace FranklWangUniform.Shifts

open Finset

private def Cross {n : ℕ} (u : ℕ) (E F G : Family n) : Prop :=
  ∀ X ∈ E, ∀ Y ∈ F, ∀ Z ∈ G, (X ∪ Y ∪ Z).card ≤ u

private theorem Cross.rotate {n u : ℕ} {E F G : Family n} (hc : Cross u E F G) :
    Cross u F G E := by
  intro Y hY Z hZ X hX
  simpa only [union_assoc, union_comm, union_left_comm] using hc X hX Y hY Z hZ

variable {n u : ℕ} {E F G : Family n} {x y i : Fin n} {X Y Z : Finset (Fin n)}

def sw (x y : Fin n) (X : Finset (Fin n)) := X.map (Equiv.swap x y).toEmbedding

@[simp] theorem mem_sw : i ∈ sw x y X ↔ Equiv.swap x y i ∈ X := by
  rw [sw,mem_map_equiv,Equiv.symm_swap]

@[simp] theorem sw_sw (x y : Fin n) (X : Finset (Fin n)) : sw x y (sw x y X) = X := by
  ext
  simp

@[simp] theorem card_sw (x y : Fin n) (X : Finset (Fin n)) : (sw x y X).card = X.card :=
  card_map _

theorem sw_mono (x y : Fin n) (h : X ⊆ Y) : sw x y X ⊆ sw x y Y := map_subset_map.mpr h

theorem sw_fixed (h : x ∈ X ↔ y ∈ X) : sw x y X = X := by
  ext i
  by_cases hi : i = x
  · subst i; simp [h]
  by_cases hj : i = y
  · subst i; simp [h]
  simp [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem sw_eq (hx : x ∈ X) (hy : y ∉ X) : sw x y X = insert y (X.erase x) := by
  ext i
  by_cases hi : i = x
  · subst i; simp [hy,show x ≠ y by rintro rfl; contradiction]
  by_cases hj : i = y
  · subst i; simp [hx]
  simp [Equiv.swap_apply_of_ne_of_ne hi hj,hi,hj]

def move (E : Family n) (x y : Fin n) (X : Finset (Fin n)) :=
  if x ∈ X ∧ y ∉ X ∧ sw x y X ∉ E then sw x y X else X

def compress (x y : Fin n) (E : Family n) := E.image (move E x y)

theorem move_inj (x y : Fin n) (E : Family n) : Set.InjOn (move E x y) E := by
  intro A ha B hb eq
  change A ∈ E at ha
  change B ∈ E at hb
  unfold move at eq
  split_ifs at eq with h g
  · simpa using congrArg (sw x y) eq
  · exact (h.2.2 (eq.symm ▸ hb)).elim
  · rename_i hs
    exact (hs.2.2 (eq ▸ ha)).elim
  exact eq

@[simp] theorem compress_card (x y : Fin n) (E : Family n) :
    (compress x y E).card = E.card := card_image_of_injOn (move_inj x y E)

theorem compress_mem :
    X ∈ compress x y E ↔
      (X ∈ E ∨ sw x y X ∈ E) ∧ (x ∈ X → X ∈ E ∧ sw x y X ∈ E) ∧
      (y ∉ X → X ∈ E) := by
  rw [compress,mem_image]
  constructor
  · rintro ⟨A,ha,rfl⟩
    unfold move
    split
    · next h => simp [ha,h.1,h.2.1]
    · next h =>
      refine ⟨Or.inl ha,fun hx => ⟨ha,?_⟩,fun _ => ha⟩
      by_cases hy : y ∈ A
      · rwa [sw_fixed (iff_of_true hx hy)]
      exact by_contra fun hn => h ⟨hx,hy,hn⟩
  · rintro ⟨h,hx,hy⟩
    by_cases he : X ∈ E
    · exact ⟨X,he,ite_eq_right fun ht => ht.2.2 (hx ht.1).2⟩
    have hnx : x ∉ X := fun h => he (hx h).1
    have hyy : y ∈ X := by_contra fun hn => he (hy hn)
    exact ⟨sw x y X,h.resolve_left he,by simp [move,hnx,hyy,he]⟩

private theorem outside (h : X ∈ compress x y E) :
    ∃ A ∈ E, (∀ i ∈ X, i ≠ y → i ∈ A) ∧ (y ∈ X → y ∈ A ∨ x ∈ A) := by
  obtain ⟨h0,h1,_⟩ := compress_mem.mp h
  by_cases he : X ∈ E
  · exact ⟨X,he,fun _ hi _ => hi,fun hy => Or.inl hy⟩
  refine ⟨sw x y X,h0.resolve_left he,?_,fun hy => Or.inr (by simpa using hy)⟩
  intro i hi hne
  have hn : i ≠ x := by rintro rfl; exact he (h1 hi).1
  simpa [Equiv.swap_apply_of_ne_of_ne hn hne] using hi

private theorem cross_first (hc : Cross u E F G)
    (hx : X ∈ compress x y E) (hy : Y ∈ compress x y F) (hz : Z ∈ compress x y G)
    (hi : x ∈ X) : (X ∪ Y ∪ Z).card ≤ u := by
  obtain ⟨hA,hA'⟩ := (compress_mem.mp hx).2.1 hi
  obtain ⟨B,hB,hb,by'⟩ := outside hy
  obtain ⟨C,hC,hc',cy⟩ := outside hz
  by_cases ht : y ∈ X ∪ B ∪ C
  · refine (card_le_card ?_).trans (hc _ hA _ hB _ hC)
    intro i hit
    by_cases he : i = y
    · exact he.symm ▸ ht
    simp only [mem_union] at hit ⊢
    exact hit.imp (Or.imp_right (fun h => hb i h he)) (fun h => hc' i h he)
  have hyx : y ∉ X := by simp only [mem_union] at ht; tauto
  by_cases hj : y ∈ Y ∨ y ∈ Z
  · have hh : x ∈ B ∨ x ∈ C := by
      simp only [mem_union] at ht
      rcases hj with h|h
      · have := by' h; tauto
      · have := cy h; tauto
    refine (card_le_card ?_).trans (hc _ hA' _ hB _ hC)
    intro i hit
    simp only [mem_union] at hit ⊢
    by_cases he : i = y
    · subst i; simp [hi]
    by_cases he' : i = x
    · subst i; tauto
    simp only [mem_sw,Equiv.swap_apply_of_ne_of_ne he' he]
    exact hit.imp (Or.imp_right (fun h => hb i h he)) (fun h => hc' i h he)
  exact hc _ hA _ ((compress_mem.mp hy).2.2 (by tauto)) _ ((compress_mem.mp hz).2.2 (by tauto))

private theorem compress_cross (hc : Cross u E F G) (x y : Fin n) :
    Cross u (compress x y E) (compress x y F) (compress x y G) := by
  intro X hx Y hy Z hz
  by_cases hi : x ∈ X ∪ Y ∪ Z
  · rcases mem_union.mp hi with h|h
    · rcases mem_union.mp h with h|h
      · exact cross_first hc hx hy hz h
      simpa [union_assoc,union_comm,union_left_comm] using cross_first hc.rotate hy hz hx h
    simpa [union_assoc,union_comm,union_left_comm] using cross_first hc.rotate.rotate hz hx hy h
  obtain ⟨A,hA,ha,ay⟩ := outside hx
  obtain ⟨B,hB,hb,by'⟩ := outside hy
  obtain ⟨C,hC,hd,cy⟩ := outside hz
  have out : ∀ i ∈ X ∪ Y ∪ Z, i ≠ y → i ∈ A ∪ B ∪ C := by
    intro i hit he
    simp only [mem_union] at hit ⊢
    exact hit.imp (Or.imp (fun h => ha i h he) (fun h => hb i h he)) (fun h => hd i h he)
  by_cases h : y ∈ X ∪ Y ∪ Z → y ∈ A ∪ B ∪ C
  · refine (card_le_card ?_).trans (hc _ hA _ hB _ hC)
    intro i hit
    by_cases he : i = y
    · subst i; exact h hit
    exact out i hit he
  rw [← card_sw x y (X ∪ Y ∪ Z)]
  refine (card_le_card ?_).trans (hc _ hA _ hB _ hC)
  intro i hit
  rw [mem_sw] at hit
  by_cases he : i = x
  · subst i
    rw [Equiv.swap_apply_left] at hit
    simp only [mem_union] at hit h ⊢
    grind
  by_cases he' : i = y
  · subst i; rw [Equiv.swap_apply_right] at hit; contradiction
  rw [Equiv.swap_apply_of_ne_of_ne he he'] at hit
  exact out i hit he'

def weight (E : Family n) := ∑ X ∈ E, ∑ i ∈ X, (n-i.val)

private theorem decreases (E : Family n) (h : x < y) :
    weight (compress x y E) ≤ weight E ∧
      (weight (compress x y E) = weight E → compress x y E = E) := by
  have ht (X : Finset (Fin n)) :
      move E x y X = X ∨
        (∑ i ∈ move E x y X, (n-i.val)) < ∑ i ∈ X, (n-i.val) := by
    unfold move
    split
    · next he =>
      right
      rw [sw_eq he.1 he.2.1,sum_insert (by simp [he.2.1]),
        ← sum_erase_add _ _ he.1]
      omega
    exact Or.inl rfl
  have hh (X : Finset (Fin n)) (_ : X ∈ E) :
      (∑ i ∈ move E x y X, (n-i.val)) ≤ ∑ i ∈ X, (n-i.val) := by
    rcases ht X with he|he
    · rw [he]
    exact he.le
  unfold weight compress
  rw [sum_image (move_inj _ _ _)]
  refine ⟨sum_le_sum hh,fun he => ?_⟩
  have eq (X : Finset (Fin n)) (hx : X ∈ E) : move E x y X = X := by
    exact (ht X).resolve_right (fun hlt => (sum_lt_sum hh ⟨X,hx,hlt⟩).ne he)
  exact (image_congr eq).trans (by simp)

theorem fixed_right (h : ∀ x y : Fin n, x < y → compress x y E = E) : RightShifted E := by
  intro X hx i j hij hi hj
  by_contra he
  have ht : X ∈ compress i j E := by rwa [h i j hij]
  exact he (by rw [← sw_eq hi hj]; exact ((compress_mem.mp ht).2.1 hi).2)


theorem compress_threeUnion (h : ThreeUnion E) (x y : Fin n) :
    ThreeUnion (compress x y E) :=
  compress_cross (show Cross (n - 2) E E E from h) x y

theorem compress_uniform {d : ℕ} (h : Uniform d E) (x y : Fin n) :
    Uniform d (compress x y E) := by
  intro X hX
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
  have hc := mem_layer.mp (h hA)
  apply mem_layer.mpr
  unfold move
  split <;> simp [hc]

/-- A fixed-layer statement can be proved by right shifting if it pulls back along
each individual shift. For the bound, the pullback uses cardinality preservation. -/
theorem shift_induction {d : ℕ} (P : Family n → Prop)
    (fixed : ∀ H, Uniform d H → ThreeUnion H → RightShifted H → P H)
    (back : ∀ H (x y : Fin n), x < y → Uniform d H → ThreeUnion H →
      P (compress x y H) → P H)
    (hU : Uniform d E) (hI : ThreeUnion E) : P E := by
  induction E using WellFounded.induction (measure weight).wf with
  | h H ih =>
    by_cases hs : ∀ x y : Fin n, x < y → compress x y H = H
    · exact fixed H hU hI (fixed_right hs)
    · push Not at hs
      obtain ⟨x, y, hxy, hne⟩ := hs
      have hd := decreases H hxy
      have hw : weight (compress x y H) < weight H :=
        lt_of_le_of_ne hd.1 (fun he => hne (hd.2 he))
      exact back H x y hxy hU hI
        (ih _ hw (compress_uniform hU x y) (compress_threeUnion hI x y))

theorem bound_of_shifted {d b : ℕ}
    (fixed : ∀ H : Family n, Uniform d H → ThreeUnion H → RightShifted H → H.card ≤ b)
    (hU : Uniform d E) (hI : ThreeUnion E) : E.card ≤ b := by
  apply shift_induction (fun H => H.card ≤ b) fixed ?_ hU hI
  intro H x y _ _ _ h
  simpa using h

end FranklWangUniform.Shifts
