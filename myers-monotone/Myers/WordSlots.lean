module

public import Myers.WordInsert

@[expose] public section

/-! Scan the previous word once for each candidate value gap.
In a normalized word, the base point whose rank equals the new gap is
*above* the new point. Hence the strict test on the middle letter below.
-/
namespace Myers.Word
variable {α : Type*} [LinearOrder α]

/-- Number of triples ending at x with middle point y and first point in a.
The second branch treats a tie as y above x, to encode insertion in a gap. -/
def contribution (x y : α) (a : List α) : ℕ :=
  if y < x then a.countP (· < y) else a.countP (y < ·)

/-- Monotone triples ending at x. Read the preceding letters in reverse order. -/
def triples (x : α) : List α → ℕ
  | [] => 0
  | y :: a => triples x a + contribution x y a

theorem contribution_rank (l : List α) (x y : α) (a : List α)
    (hy : y ∈ l) (ha : a ⊆ l) :
    contribution (rank l x) (rank l y) (a.map (rank l)) = contribution x y a := by
  simp only [contribution, rank_lt hy, List.countP_map]
  split
  · exact List.countP_congr fun z hz => by simp [rank_lt (ha hz)]
  · exact List.countP_congr fun z _ => by simp [rank_lt hy]

theorem triples_rank (l : List α) (x : α) (a : List α) (ha : a ⊆ l) :
    triples (rank l x) (a.map (rank l)) = triples x a := by
  induction a with
  | nil => rfl
  | cons y a ih =>
    have hy : y ∈ l := ha (by simp)
    have ht : a ⊆ l := fun _ hz => ha (List.mem_cons_of_mem _ hz)
    rw [List.map_cons, triples, triples, ih ht, contribution_rank l x y a hy ht]

theorem triples_mono (x : α) {a b : List α} (h : a.Sublist b) :
    triples x a ≤ triples x b := by
  induction h with
  | slnil => exact le_rfl
  | cons y h ih => rw [triples]; exact Nat.le_add_right_of_le ih
  | cons_cons y h ih =>
    rw [triples, triples]
    apply Nat.add_le_add ih
    unfold contribution
    split <;> exact h.countP_le

variable (lo hi : ℕ)

def scan (r : ℕ) (pre : List ℕ) (i m : ℕ) : List ℕ → Slots
  | [] => []
  | y :: l =>
    let m' := m + contribution r y pre
    let rest := scan r (y :: pre) (i+1) m' l
    if lo < m' ∧ m' ≤ hi then (i+1, r) :: rest else rest

def slots (l : List ℕ) : Slots :=
  (List.range (l.length+1)).flatMap fun r => scan lo hi r [] 0 0 l

theorem scan_complete (r : ℕ) (a b pre : List ℕ) (i : ℕ)
    (h : let m := triples r (a.reverse ++ pre); lo < m ∧ m ≤ hi) (ha : a ≠ []) :
    (i + a.length, r) ∈ scan lo hi r pre i (triples r pre) (a ++ b) := by
  induction a generalizing pre i with
  | nil => contradiction
  | cons y a ih =>
    rw [List.cons_append, scan]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h
    by_cases he : a = []
    · subst a
      simp only [List.reverse_nil, List.nil_append, triples] at h
      simp [h]
    · have ht := ih (y::pre) (i+1) h he
      rw [triples, show i+1+a.length = i+(y::a).length by simp; omega] at ht
      dsimp only
      split <;> simp only [List.mem_cons, ht, or_true]

theorem slot_complete (x : α) (a b : List α)
    (h : lo < triples x a.reverse ∧ triples x a.reverse ≤ hi) :
    (a.length, rank (a ++ b) x) ∈ slots lo hi (norm (a ++ b)) := by
  have hn : a ≠ [] := by rintro rfl; simp [triples] at h
  let f := rank (a ++ b)
  have e : triples (f x) (a.map f).reverse = triples x a.reverse := by
    rw [← List.map_reverse]
    apply triples_rank
    exact fun _ hz => List.mem_append_left _ (List.mem_reverse.mp hz)
  have ht := scan_complete lo hi (f x) (a.map f) (b.map f) [] 0
      (by simpa only [List.append_nil, e] using h) (by simpa using hn)
  rw [slots, List.mem_flatMap]
  refine ⟨f x, List.mem_range.mpr ?_, ?_⟩
  · rw [norm, List.length_map]
    exact Nat.lt_succ_of_le List.countP_le_length
  · simpa [norm, f, triples] using ht

/-- Coverage of all insertion paths, now with *computed* gap restrictions. -/
theorem slots_visit (live : ℕ → Check) (finish : Check)
    (k : α → Bool) (w : List α) (N : ℕ)
    (hw : w.Nodup) (hn : w.length ≤ N)
    (hs : ∀ a x b, w = a ++ x :: b → k x = false →
      let m := triples x (a.filter k).reverse
      lo < m ∧ m ≤ hi)
    (hl : ∀ a b, w = a ++ b →
      let q := a ++ b.filter k
      live (N - q.length) (norm q) = true)
    (hroot : visit live finish (slots lo hi (norm (w.filter k))) (N - (w.filter k).length)
      (norm (w.filter k)) 0 [] = true) : finish (norm w) = true := by
  refine visit_complete live finish _ k w N hw hn ?_ hl hroot
  intro a x b he hk
  have ht := slot_complete lo hi x (a.filter k) (b.filter k) (hs a x b he hk)
  simpa [he, hk] using ht

end Myers.Word
