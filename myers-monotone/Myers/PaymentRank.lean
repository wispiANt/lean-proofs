module

public import Myers.PaymentProfile

@[expose] public section

/-! Transport between inside profiles and the words used by the checker.
The pivot itself need not be retained. -/
namespace Myers.Payment
variable {α : Type*} [LinearOrder α]
open Word (rank)

section
variable (w : List α) (r : α → α → Bool) (s : ℕ → ℕ → Bool)
    (h : ∀ x ∈ w, ∀ y ∈ w, s (rank w x) (rank w y) = r x y)
include h

theorem mapped_filter {l : List α} (hl : l ⊆ w) {x : α} (hx : x ∈ w) :
    (l.map (rank w)).filter (s (rank w x)) = (l.filter (r x)).map (rank w) := by
  rw [List.filter_map]
  congr 1
  exact List.filter_congr fun y hy => h x hx y (hl hy)

theorem mapped_edges {l : List α} (hl : l ⊆ w) :
    edges s (l.map (rank w)) = edges r l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have ht : l ⊆ w := fun _ hy => hl (List.mem_cons_of_mem _ hy)
    have hx : x ∈ w := hl (by simp)
    rw [List.map_cons, edges, edges, ih ht, mapped_filter w r s h ht hx, List.length_map]

theorem mapped_triangles {l : List α} (hl : l ⊆ w) :
    triangles s (l.map (rank w)) = triangles r l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have ht : l ⊆ w := fun _ hy => hl (List.mem_cons_of_mem _ hy)
    have hx : x ∈ w := hl (by simp)
    rw [List.map_cons, triangles, triangles, ih ht, mapped_filter w r s h ht hx,
      mapped_edges w r s h (fun _ hz => ht (List.mem_filter.mp hz).1)]

end

theorem mapped_left (w : List α) {l : List α} (hl : l ⊆ w) (x : α) :
    left (rank w x) (l.map (rank w)) = (left x l).map (rank w) := by
  unfold left
  rw [List.filter_map]
  congr 1
  exact List.filter_congr fun y hy => by simp [below, Word.rank_lt (hl hy)]

theorem mapped_right (w : List α) {l : List α} (hl : l ⊆ w) (x : α) :
    right (rank w x) (l.map (rank w)) = (right x l).map (rank w) := by
  unfold right
  rw [List.filter_map]
  congr 1
  exact List.filter_congr fun y hy => by simp [below, Word.rank_lt (hl hy)]

theorem mapped_profile (w : List α) {l : List α} (hl : l ⊆ w) (x : α) :
    profile (rank w x) (l.map (rank w)) = profile x l := by
  have ha : ∀ x ∈ w, ∀ y ∈ w, below (rank w x) (rank w y) = below x y :=
    fun _ _ _ hy => by simp [below, Word.rank_lt hy]
  have hb : ∀ x ∈ w, ∀ y ∈ w, above (rank w x) (rank w y) = above x y :=
    fun _ hx _ _ => by simp [above, Word.rank_lt hx]
  have hl' : left x l ⊆ w := fun _ hz => hl (List.mem_filter.mp hz).1
  have hr' : right x l ⊆ w := fun _ hz => hl (List.mem_filter.mp hz).1
  unfold profile
  rw [mapped_left w hl x, mapped_right w hl x, mapped_edges _ _ _ ha hl',
    mapped_edges _ _ _ hb hr', mapped_triangles _ _ _ ha hl', mapped_triangles _ _ _ hb hr']


/-- Whether a pair ending at x starts among the first j predecessors.
The letter y is the second point of the pair, so a is its reversed prefix. -/
def witness (r : α → α → Bool) (x : α) (j : ℕ) : List α → Bool
  | [] => false
  | y :: a => (r x y && (a.reverse.take j).any (r y)) || witness r x j a

omit [LinearOrder α] in
theorem witness_spec (r : α → α → Bool) (x : α) (j : ℕ) (l : List α) :
    witness r x j l = true ↔
      ∃ c y a, l = c ++ y :: a ∧ r x y ∧ ∃ z ∈ a.reverse.take j, r y z := by
  induction l with
  | nil => simp [witness]
  | cons u l ih =>
    rw [witness, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, ih]
    constructor
    · rintro (⟨hr,hz⟩ | ⟨c,y,a,he,hr,hz⟩)
      · exact ⟨[],u,l,rfl,hr,hz⟩
      · exact ⟨u::c,y,a,by simp [he],hr,hz⟩
    · rintro ⟨(_|⟨v,c⟩),y,a,he,hr,hz⟩
      · simp only [List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl,rfl⟩ := he
        exact Or.inl ⟨hr,hz⟩
      · exact Or.inr ⟨c,y,a,(List.cons.inj he).2,hr,hz⟩

theorem mapped_witness (w : List α) (r : α → α → Bool) (s : ℕ → ℕ → Bool)
    (h : ∀ x ∈ w, ∀ y ∈ w, s (rank w x) (rank w y) = r x y)
    {l : List α} (hl : l ⊆ w) {x : α} (hx : x ∈ w) (j : ℕ) :
    witness s (rank w x) j (l.map (rank w)) = witness r x j l := by
  induction l with
  | nil => rfl
  | cons y a ih =>
    have hy : y ∈ w := hl (by simp)
    have ha : a ⊆ w := fun _ hz => hl (List.mem_cons_of_mem _ hz)
    rw [List.map_cons, witness, witness, ih ha, h x hx y hy, ← List.map_reverse,
      ← List.map_take, List.any_map]
    have he : ((a.reverse.take j).any (s (rank w y) ∘ rank w)) =
        ((a.reverse.take j).any (r y)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Function.comp_apply]
      exact exists_congr fun z => and_congr_right fun hz => by
        rw [h y hy z (ha (List.mem_reverse.mp (List.mem_of_mem_take hz)))]
    rw [he]

def unitAt (T j : ℕ) (x : α) (l : List α) (w : Profile) : Bool :=
  (decide (j ≤ (right x l).length ∧ w.a + min w.b (w.s / j) ≤ (T+1-j).choose 2) &&
    witness below x j l) ||
  (decide (j ≤ (left x l).length ∧ w.b + min w.a (w.r / j) ≤ (T+1-j).choose 2) &&
    witness above x j l)

def unit (T : ℕ) (x : α) (l : List α) (w : Profile) : ℕ :=
  if unitAt T 1 x l w || unitAt T 2 x l w then 1 else 0

theorem mapped_unit (w : List α) {l : List α} (hl : l ⊆ w) {x : α} (hx : x ∈ w)
    (T : ℕ) (p : Profile) :
    unit T (rank w x) (l.map (rank w)) p = unit T x l p := by
  have ha : ∀ x ∈ w, ∀ y ∈ w, below (rank w x) (rank w y) = below x y :=
    fun _ _ _ hy => by simp [below, Word.rank_lt hy]
  have hb : ∀ x ∈ w, ∀ y ∈ w, above (rank w x) (rank w y) = above x y :=
    fun _ hx _ _ => by simp [above, Word.rank_lt hx]
  simp only [unit, unitAt, mapped_left w hl, mapped_right w hl, List.length_map,
    mapped_witness w _ _ ha hl hx, mapped_witness w _ _ hb hl hx]
  rfl

end Myers.Payment
