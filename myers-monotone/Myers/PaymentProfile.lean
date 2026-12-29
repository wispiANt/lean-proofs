module

public import Myers.PaymentBudget

@[expose] public section

/-! Profiles on reversed words. The head comes last in the geometric order.
A subword with exactly the same pair count preserves every triple. -/
namespace Myers.Payment
variable {α : Type*}

section
variable (r : α → α → Bool)

def edges : List α → ℕ
  | [] => 0
  | y :: l => edges l + (l.filter (r y)).length

def triangles : List α → ℕ
  | [] => 0
  | y :: l => triangles l + edges r (l.filter (r y))

theorem edges_mono {l m : List α} (h : l.Sublist m) : edges r l ≤ edges r m := by
  induction h with
  | slnil => exact le_rfl
  | cons y h ih => rw [edges]; omega
  | cons_cons y h ih =>
    rw [edges, edges]
    exact Nat.add_le_add ih (h.filter (r y)).length_le

theorem triangles_mono {l m : List α} (h : l.Sublist m) :
    triangles r l ≤ triangles r m ∧ (edges r l = edges r m → triangles r l = triangles r m) := by
  induction h with
  | slnil => exact ⟨le_rfl, fun _ => rfl⟩
  | cons y h ih =>
    rw [triangles, edges]
    rename_i a b
    constructor
    · exact Nat.le_add_right_of_le ih.1
    · intro he
      have := edges_mono r h
      have hn : (List.filter (r y) b).length = 0 := by omega
      rw [List.length_eq_zero_iff.mp hn, edges, ih.2 (by omega), add_zero]
  | cons_cons y h ih =>
    rw [triangles, triangles, edges, edges]
    have ht := h.filter (r y)
    constructor
    · exact Nat.add_le_add ih.1 (edges_mono r ht)
    · intro he
      have := edges_mono r h
      have := ht.length_le
      rw [ih.2 (by omega), ht.eq_of_length (by omega)]

end

variable [LinearOrder α]

def below (x y : α) := decide (y < x)
def above (x y : α) := decide (x < y)
def left (x : α) (l : List α) := l.filter (below x)
def right (x : α) (l : List α) := l.filter (fun y => !(below x y))

def profile (x : α) (l : List α) : Profile :=
  ⟨edges below (left x l), edges above (right x l),
    triangles below (left x l), triangles above (right x l)⟩

def Compatible (v w : Profile) :=
  v.a ≤ w.a ∧ v.b ≤ w.b ∧ v.r ≤ w.r ∧ v.s ≤ w.s ∧
  (v.a = w.a → v.r = w.r) ∧ (v.b = w.b → v.s = w.s)
instance (v w : Profile) : Decidable (Compatible v w) := by unfold Compatible; infer_instance

theorem compatible_mono (x : α) {l m : List α} (h : l.Sublist m) :
    Compatible (profile x l) (profile x m) := by
  have ha := h.filter (below x)
  have hb := h.filter (fun y => !(below x y))
  exact ⟨edges_mono _ ha, edges_mono _ hb, (triangles_mono _ ha).1,
    (triangles_mono _ hb).1, (triangles_mono _ ha).2, (triangles_mono _ hb).2⟩

theorem Compatible.eq_of_m {v w : Profile} (h : Compatible v w) (he : v.m = w.m) : v = w := by
  cases v
  cases w
  simp only [Profile.m, Compatible] at he h
  simp only [Profile.mk.injEq]
  omega

theorem right_eq {x : α} {l : List α} (hx : x ∉ l) :
    right x l = l.filter (above x) := by
  refine List.filter_congr fun y hy => ?_
  have hn : y ≠ x := by rintro rfl; contradiction
  rcases lt_or_gt_of_ne hn with h|h <;> simp [below, above, h, h.not_gt]

theorem profile_m {x : α} {l : List α} (hx : x ∉ l) :
    (profile x l).m = Word.triples x l := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    have ht : x ∉ l := by simp_all
    have hn : x ≠ y := by simp_all
    specialize ih ht
    simp only [Profile.m, profile, right_eq ht, right_eq hx, left] at ih ⊢
    rw [Word.triples, Word.contribution]
    rcases lt_or_gt_of_ne hn with h | h
    · have ha : above x y = true := decide_eq_true h
      have hb : below x y = false := decide_eq_false h.not_gt
      have he : (l.filter (above x)).filter (above y) = l.filter (above y) := by
        rw [List.filter_filter]
        refine List.filter_congr fun z _ => ?_
        simp [above]
        grind
      rw [List.filter_cons_of_neg (by simp [hb]), List.filter_cons_of_pos ha, edges,
        he, ite_eq_right h.not_gt, List.countP_eq_length_filter]
      unfold above at *
      omega
    · have ha : below x y = true := decide_eq_true h
      have hb : above x y = false := decide_eq_false h.not_gt
      have he : (l.filter (below x)).filter (below y) = l.filter (below y) := by
        rw [List.filter_filter]
        refine List.filter_congr fun z _ => ?_
        simp [below]
        grind
      rw [List.filter_cons_of_pos ha, List.filter_cons_of_neg (by simp [hb]), edges,
        he, ite_eq_left h, List.countP_eq_length_filter]
      unfold below at *
      omega

/-- Every later point extends an entire quadrant of an earlier point by
one letter. This is exactly the ordering relation used by the budget. -/
theorem after_pair (x y : α) (l c : List α) (hxy : x ≠ y) (hx : x ∉ l) (hy : y ∉ l) :
    after (profile x l) (profile y (c ++ x :: l)) := by
  have h₀ : (x :: l).Sublist (c ++ x :: l) := List.sublist_append_right _ _
  obtain ⟨_,_,hr,hs,_⟩ := compatible_mono y h₀
  rcases lt_or_gt_of_ne hxy with h | h
  · left
    apply le_trans _ hr
    have he : (l.filter (below y)).filter (below x) = l.filter (below x) := by
      rw [List.filter_filter]
      refine List.filter_congr fun z _ => ?_
      simp [below]
      grind
    have ha : below y x = true := decide_eq_true h
    simp only [profile, left, List.filter_cons_of_pos ha, triangles, he]
    exact Nat.add_le_add_right
      (triangles_mono below (he ▸ List.filter_sublist (p := below x) (l := l.filter (below y)))).1 _
  · right
    apply le_trans _ hs
    have he : (l.filter (above y)).filter (above x) = l.filter (above x) := by
      rw [List.filter_filter]
      refine List.filter_congr fun z _ => ?_
      simp [above]
      grind
    have ha : above y x = true := decide_eq_true h
    have hy' : y ∉ x::l := by simp [hy, h.ne]
    simp only [profile, right_eq hx, right_eq hy', List.filter_cons_of_pos ha, triangles, he]
    exact Nat.add_le_add_right
      (triangles_mono above (he ▸ List.filter_sublist (p := above x) (l := l.filter (above y)))).1 _

end Myers.Payment
