module

public import EK.Shift
public import EK.Recover

@[expose] public section


open Finset
namespace EK.Reverse
variable {k : ℕ} {F : Family k} {i j y : Point k} {A B : Finset (Point k)}

lemma in_shift (h : A ∈ F) : shiftSet i j A ∈ shift i j F := by
  by_cases hm : shiftSet i j A ∈ F
  · have fixed : shiftSet i j (shiftSet i j A) = shiftSet i j A := by
      by_cases e : j ∈ A ∧ i ∉ A
      · apply shiftSet_of_neg
        rw [shiftSet_of_pos e.1 e.2, mem_swapSet, Equiv.swap_apply_right]
        exact fun h => e.2 h.1
      · simp only [shiftSet_of_neg e]
    exact mem_shift.mpr (.inl ⟨hm, fixed.symm ▸ hm⟩)
  exact mem_shift.mpr (.inr ⟨A, h, hm, rfl⟩)

lemma old_or_swap (h : A ∈ shift i j F) : A ∈ F ∨ swapSet i j A ∈ F :=
  or_iff_not_imp_left.mpr fun hn => (new_member h hn).2.2

lemma both_old (h : A ∈ shift i j F) (h' : swapSet i j A ∈ shift i j F) : A ∈ F := by
  by_contra hn
  obtain ⟨ha, hb, hs⟩ := new_member h hn
  rcases mem_shift.mp h' with ⟨_, hm⟩ | ⟨X, _, hX, he⟩
  · rw [shiftSet_of_pos (by rwa [mem_swapSet, Equiv.swap_apply_right])
      (by rwa [mem_swapSet, Equiv.swap_apply_left]), swapSet_swapSet] at hm
    contradiction
  · exact hX (he.symm ▸ hs)

lemma layer_iff (M : Finset (Point k)) (ha : A.card = k) :
    A ∈ marked k M ↔ (A ∩ M).Nonempty := by
  simp [marked, ha, ← card_pos]

lemma in_pair (x y : Point k) (ha : A.card = k) :
    A ∈ marked k {x,y} ↔ x ∈ A ∨ y ∈ A := by
  rw [layer_iff _ ha]
  simp [Finset.Nonempty]
  grind

lemma upper (M : Finset (Point k)) (e : shift i j F = marked k M)
    (A : Finset (Point k)) (ha : A.card = k+1) : A ∈ F := by
  apply both_old (i := i) (j := j)
  all_goals (simp [e, marked, ha, card_swapSet]; omega)

lemma through (e : shift i j F = marked k {i,y}) (hyi : y ≠ i) (hyj : y ≠ j)
    (ha : A.card = k) (h : y ∈ A) : A ∈ F := by
  apply both_old (i := i) (j := j)
  · exact e.symm ▸ (in_pair i y ha).mpr (.inr h)
  · rw [e, in_pair i y ((card_swapSet _ _ _).trans ha)]
    right
    rwa [mem_swapSet, Equiv.swap_apply_of_ne_of_ne hyi hyj]

lemma extend_off {U S : Finset (Point k)} {r : ℕ} (d : Disjoint U S)
    (hs : S.card ≤ r) (hu : U.card + r ≤ 4*k+1) :
    ∃ T, S ⊆ T ∧ Disjoint U T ∧ T.card = r := by
  have h : S ⊆ univ \ U := fun x hx =>
    mem_sdiff.mpr ⟨mem_univ _, fun hu => disjoint_left.mp d hu hx⟩
  have hc := le_card_sdiff U univ
  rw [show (univ : Finset (Point k)).card = 4*k+1 by simp [Point]] at hc
  obtain ⟨T, st, ht, ct⟩ := exists_subsuperset_card_eq h hs (by omega)
  exact ⟨T, st, Disjoint.mono_right ht disjoint_sdiff_self_right, ct⟩

lemma intersect_off (hk : 2 ≤ k) (hf : NoFour F)
    (e : shift i j F = marked k {i,y}) (hyi : y ≠ i) (hyj : y ≠ j)
    (ha : A.card = k) (hb : B.card = k) (a : A ∈ F) (b : B ∈ F)
    (ya : y ∉ A) (yb : y ∉ B) (ab : Disjoint A B) : False := by
  have u := card_union_le A B
  obtain ⟨C, yc, dc, hc⟩ := extend_off (U := A ∪ B) (S := {y}) (r := k)
    (by simp [ya, yb]) (by simp; omega) (by omega)
  have v := card_union_le (A ∪ B) C
  obtain ⟨D, _, dd, hd⟩ := extend_off (U := A ∪ B ∪ C) (S := ∅) (r := k+1)
    (by simp) (by simp) (by omega)
  have c := through e hyi hyj hc (yc (mem_singleton_self y))
  have d := upper _ e D hd
  rw [disjoint_union_left] at dc
  rw [disjoint_union_left, disjoint_union_left] at dd
  have ne {X Y : Finset (Point k)} (hx : X.card = k) (h : Disjoint X Y) : X ≠ Y := by
    rintro rfl
    rw [disjoint_self_iff_empty] at h
    simp [h] at hx
    omega
  exact hf _ a _ b _ c _ d (ne ha ab) (ne ha dc.1) (ne ha dd.1.1)
    (ne hb dc.2) (ne hb dd.1.2) (ne hc dd.2) ab dc.1 dd.1.1 dc.2 dd.1.2 dd.2

/-- Opposite decisions cannot coexist. Test against one common disjoint remainder. -/
lemma agree (hk : 2 ≤ k) (hf : NoFour F)
    (e : shift i j F = marked k {i,y}) (hyi : y ≠ i) (hyj : y ≠ j)
    (ha : A.card = k) (hb : B.card = k) (a : A ∈ F) (b : B ∈ F)
    (ya : y ∉ A) (yb : y ∉ B) (ia : i ∉ A) (jb : j ∉ B)
    (ja : j ∈ A) (ib : i ∈ B) : False := by
  have u := card_union_le A B
  have v := card_insert_le y (A ∪ B)
  obtain ⟨Z, _, dz, hz⟩ := extend_off (U := insert y (A ∪ B)) (S := ∅) (r := k-1)
    (by simp) (by simp) (by omega)
  rw [disjoint_insert_left, disjoint_union_left] at dz
  have iz := disjoint_left.mp dz.2.2 ib
  have jz := disjoint_left.mp dz.2.1 ja
  have ci : (insert i Z).card = k := by rw [card_insert_of_notMem iz]; omega
  have cj : (insert j Z).card = k := by rw [card_insert_of_notMem jz]; omega
  have m : insert i Z ∈ shift i j F := by
    rw [e, in_pair i y ci]
    simp
  rcases old_or_swap m with h | h
  · exact intersect_off hk hf e hyi hyj ha ci a h ya (by simp [hyi, dz.1])
      (by rw [disjoint_insert_right]; exact ⟨ia, dz.2.1⟩)
  · rw [swapSet, map_insert] at h
    change insert (Equiv.swap i j i) (swapSet i j Z) ∈ F at h
    rw [Equiv.swap_apply_left, swapSet_of_notMem iz jz] at h
    exact intersect_off hk hf e hyi hyj hb cj b h yb (by simp [hyj, dz.1])
      (by rw [disjoint_insert_right]; exact ⟨jb, dz.2.2⟩)

lemma changed {M : Finset (Point k)} (e : shift i j F = marked k M)
    (ha : A.card = k) (a : A ∈ F) (hn : A ∉ marked k M) :
    j ∈ A ∧ i ∉ A ∧ i ∈ M ∧ j ∉ M := by
  have hs := in_shift (i := i) (j := j) a
  rw [e] at hs
  have hm : j ∈ A ∧ i ∉ A := by
    by_contra h
    rw [shiftSet_of_neg h] at hs
    contradiction
  rw [layer_iff M ha] at hn
  rw [layer_iff M ((card_shiftSet _ _ _).trans ha), shiftSet, ite_eq_left hm] at hs
  obtain ⟨x, hx⟩ := hs
  obtain ⟨hx, hxM⟩ := mem_inter.mp hx
  refine ⟨hm.1, hm.2, ?_, fun hj => hn ⟨j, mem_inter.mpr ⟨hm.1,hj⟩⟩⟩
  rcases mem_insert.mp hx with rfl | h
  · exact hxM
  · exact (hn ⟨x, mem_inter.mpr ⟨mem_of_mem_erase h, hxM⟩⟩).elim

lemma switched (hk : 2 ≤ k) (hf : NoFour F)
    (e : shift i j F = marked k {i,y}) (hyi : y ≠ i) (hyj : y ≠ j)
    (ha : A.card = k) (a : A ∈ F) (ya : y ∉ A) (ia : i ∉ A) (ja : j ∈ A)
    (B : Finset (Point k)) (hb : B.card = k) :
    B ∈ F ↔ (B ∩ {j,y}).Nonempty := by
  rw [← layer_iff _ hb, in_pair j y hb]
  by_cases yb : y ∈ B
  · exact iff_of_true (through e hyi hyj hb yb) (.inr yb)
  constructor
  · intro b
    by_contra hn
    have jb : j ∉ B := fun h => hn (.inl h)
    have h := in_shift (i := i) (j := j) b
    rw [e, shiftSet_of_neg (fun p => jb p.1), in_pair _ _ hb] at h
    exact agree hk hf e hyi hyj ha hb a b ya yb ia jb ja (h.resolve_right yb)
  · intro h
    have jb := h.resolve_right yb
    have cs := (card_swapSet i j B).trans hb
    have ib : i ∈ swapSet i j B := by rwa [mem_swapSet, Equiv.swap_apply_left]
    have hs : swapSet i j B ∈ shift i j F := by
      rw [e, in_pair _ _ cs]
      exact .inl ib
    by_cases b : i ∈ B
    · exact both_old (by rw [e, in_pair _ _ hb]; exact .inl b) hs
    rcases old_or_swap hs with m | m
    · exact (agree hk hf e hyi hyj ha cs a m ya
        (by rwa [mem_swapSet, Equiv.swap_apply_of_ne_of_ne hyi hyj]) ia
        (by rwa [mem_swapSet, Equiv.swap_apply_right]) ja ib).elim
    rwa [swapSet_swapSet] at m

end EK.Reverse
