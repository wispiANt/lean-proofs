module

public import Mathlib

@[expose] public section

/-!
Position and value gaps. The input to the search is a permutation in
relative order, with zero-based values. The proof follows an arbitrary larger
word with distinct letters, tagging letters kept at the previous level. Its
insertion history is *not* part of the input. We need only the counts of prior
insertions in each gap, so we store gaps by cons instead of sorting.
-/
namespace Myers.Word
variable {α : Type*} [LinearOrder α]

def rank (l : List α) (x : α) := l.countP (· < x)
def norm (l : List α) := l.map (rank l)

theorem rank_mono (l : List α) : Monotone (rank l) :=
  fun _ _ h => List.countP_mono_left fun _ _ h' => by
    simp only [decide_eq_true_eq] at h' ⊢
    exact lt_of_lt_of_le h' h

theorem rank_lt {l : List α} {x y : α} (hx : x ∈ l) :
    rank l x < rank l y ↔ x < y := by
  constructor
  · exact fun h => lt_of_not_ge fun h' => (rank_mono l h').not_gt h
  · intro h
    obtain ⟨a,b,rfl⟩ := List.append_of_mem hx
    have h1 := rank_mono a h.le
    have h2 := rank_mono b h.le
    unfold rank at *
    simp only [List.countP_append, List.countP_cons, decide_eq_true_eq, lt_self_iff_false, h,
      ↓reduceIte]
    omega

def raise (r : ℕ) (y : ℕ) := if r ≤ y then y + 1 else y

theorem upd {a b : List α} {x y : α} (hx : x ∉ a ++ b) (hy : y ∈ a ++ b) :
    rank (a ++ x :: b) y = raise (rank (a ++ b) x) (rank (a ++ b) y) := by
  have he : rank (a ++ b) x ≤ rank (a ++ b) y ↔ x < y := by
    rw [← not_lt, rank_lt hy, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h (by rintro rfl; contradiction), le_of_lt⟩
  simp only [raise, he]
  simp only [rank, List.countP_append, List.countP_cons, decide_eq_true_eq]
  split <;> omega

theorem insert_norm (a b : List α) (x : α) (hx : x ∉ a ++ b) :
    norm (a ++ x :: b) = ((norm (a ++ b)).map (raise (rank (a ++ b) x))).insertIdx
      a.length (rank (a ++ b) x) := by
  have hi (l t : List ℕ) (r : ℕ) : (l ++ t).insertIdx l.length r = l ++ r :: t := by
    induction l <;> simp_all [List.insertIdx]
  have hx' : rank (a ++ x :: b) x = rank (a ++ b) x := by simp [rank]
  let f := raise (rank (a ++ b) x) ∘ rank (a ++ b)
  have ha : a.map (rank (a ++ x :: b)) = a.map f :=
    List.map_congr_left fun _ hy => upd hx (List.mem_append_left _ hy)
  have hb : b.map (rank (a ++ x :: b)) = b.map f :=
    List.map_congr_left fun _ hy => upd hx (List.mem_append_right _ hy)
  have hit := hi (a.map f) (b.map f) (rank (a ++ b) x)
  rw [List.length_map] at hit
  simp only [norm, List.map_map, List.map_append, List.map_cons, hx', ha, hb]
  exact hit.symm

def below (r : ℕ) (extra : List ℕ) := extra.countP (· < r)
def upto (r : ℕ) (extra : List ℕ) := extra.countP (· ≤ r)

/-- All interleavings in a value gap are allowed. The true new rank lies
in this interval, even if earlier insertions fall in the same gap. -/
theorem gap (base extra : List α) (x : α) :
    below (rank base x) (extra.map (rank base)) ≤ rank extra x ∧
    rank extra x ≤ upto (rank base x) (extra.map (rank base)) := by
  rw [below, upto, List.countP_map, List.countP_map]
  constructor
  · apply List.countP_mono_left
    intro y _ h
    simp only [Function.comp_apply, decide_eq_true_eq] at *
    exact lt_of_not_ge fun h' => (rank_mono base h').not_gt h
  · apply List.countP_mono_left
    intro y _ h
    simp only [Function.comp_apply, decide_eq_true_eq] at *
    exact rank_mono base (le_of_lt h)

theorem split_rank (k : α → Bool) (a b : List α) (x : α) :
    rank (a ++ b.filter k) x = rank ((a ++ b).filter k) x + rank (a.filter (!k ·)) x := by
  induction a with
  | nil => simp [rank]
  | cons y a ih =>
    unfold rank at *
    cases h : k y <;> simp [List.countP_cons, h] at * <;> omega

omit [LinearOrder α] in
theorem split_len (k : α → Bool) (a : List α) :
    (a.filter k).length + (a.filter (!k ·)).length = a.length := by
  induction a with
  | nil => rfl
  | cons x a ih => cases h : k x <;> simp [h] <;> omega

def each (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, x => f x && each f n (x+1)

theorem each_true {f : ℕ → Bool} {n x y : ℕ} (h : each f n x = true)
    (hl : x ≤ y) (hu : y < x+n) : f y = true := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [each, Bool.and_eq_true] at h
    rcases hl.eq_or_lt with rfl | hl
    · exact h.1
    · exact ih h.2 (by omega) (by omega)

abbrev Slots := List (ℕ × ℕ)
abbrev Check := List ℕ → Bool
variable (live : ℕ → Check) (finish : Check) (slots : Slots)

/-- Pruning (live) is separate from checking a completed word (finish).
The latter should be vacuously true when a word is not eligible. -/
def visit : ℕ → List ℕ → ℕ → List ℕ → Bool
  | 0, q, _, _ => !live 0 q || finish q
  | n+1, q, start, extra =>
    !live (n+1) q || (finish q && slots.all fun s =>
      decide (s.1 < start) || each (fun x =>
        visit n ((q.map (raise x)).insertIdx (s.1 + extra.length) x) s.1 (s.2 :: extra))
        (upto s.2 extra - below s.2 extra + 1) (s.2 + below s.2 extra))

theorem visit_finish {n q start extra}
    (h : visit live finish slots n q start extra = true) (hl : live n q = true) :
    finish q = true := by
  cases n <;> simp only [visit, hl, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  · exact h
  · exact h.1

theorem visit_child {n q start extra pos r x}
    (h : visit live finish slots (n+1) q start extra = true) (hl : live (n+1) q = true)
    (hs : (pos,r) ∈ slots) (hp : start ≤ pos)
    (hx : r + below r extra ≤ x) (hx' : x ≤ r + upto r extra) :
    visit live finish slots n ((q.map (raise x)).insertIdx (pos + extra.length) x)
      pos (r :: extra) = true := by
  rw [visit, hl, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h
  have hh := h.2 _ hs
  simp only [Bool.or_eq_true, decide_eq_true_eq, hp.not_gt, false_or] at hh
  exact each_true hh hx (by omega)

def extras (k : α → Bool) (a : List α) (base : List α) :=
  ((a.filter (!k ·)).reverse.map (rank base))

/-- Every distinct-letter target whose omitted letters have valid slots,
whose size fits the budget and whose partial words survive pruning gets
checked. The gap data need not distinguish any two omitted letters. -/
theorem visit_complete (k : α → Bool) (w : List α) (N : ℕ)
    (hw : w.Nodup) (hn : w.length ≤ N)
    (hs : ∀ a x b, w = a ++ x :: b → k x = false →
      ((a.filter k).length, rank (w.filter k) x) ∈ slots)
    (hl : ∀ a b, w = a ++ b →
      let q := a ++ b.filter k
      live (N - q.length) (norm q) = true)
    (hroot : visit live finish slots (N - (w.filter k).length) (norm (w.filter k)) 0 [] = true) :
    finish (norm w) = true := by
  suffices aux : ∀ b a start, w = a ++ b → start ≤ (a.filter k).length →
      visit live finish slots (N - (a ++ b.filter k).length) (norm (a ++ b.filter k))
        start (extras k a (w.filter k)) = true → finish (norm w) = true by
    exact aux w [] 0 rfl (Nat.zero_le _) (by simpa [extras] using hroot)
  intro b
  induction b with
  | nil =>
    intro a start ha _ h
    have ht := visit_finish live finish slots h (hl a [] ha)
    simpa [ha] using ht
  | cons x b ih =>
    intro a start ha hp h
    have ha' : w = (a ++ [x]) ++ b := by simpa using ha
    cases hk : k x with
    | true =>
      apply ih (a ++ [x]) start ha' (by simp [hk]; omega)
      simpa [hk, extras] using h
    | false =>
      let q := a ++ b.filter k
      let base := w.filter k
      let r := rank base x
      let pos := (a.filter k).length
      let e := extras k a base
      have hg : rank q x = r + rank ((a.filter (!k ·)).reverse) x := by
        unfold q r base
        rw [ha, split_rank k a b x]
        simp [hk, rank]
      have he := gap base ((a.filter (!k ·)).reverse) x
      have hin : r + below r e ≤ rank q x := by rw [hg]; exact Nat.add_le_add_left he.1 _
      have hout : rank q x ≤ r + upto r e := by rw [hg]; exact Nat.add_le_add_left he.2 _
      have hx : x ∉ q := by
        rw [ha, List.nodup_append] at hw
        intro hmem
        rcases List.mem_append.mp hmem with hxa | hxb
        · exact hw.2.2 x hxa x (by simp) rfl
        · exact (List.nodup_cons.mp hw.2.1).1 (List.mem_filter.mp hxb).1
      have hc : N - q.length = N - ((a ++ [x]) ++ b.filter k).length + 1 := by
        rw [ha, List.length_append, List.length_cons] at hn
        have hf := List.length_filter_le k b
        simp only [q, List.length_append, List.length_singleton]
        omega
      have hq : visit live finish slots (N-q.length) (norm q) start e = true := by
        simpa [hk, q, e, base] using h
      have hlq : live (N-q.length) (norm q) = true := by simpa [hk, q, e, base] using hl a _ ha
      rw [hc] at hq hlq
      have hc' := visit_child live finish slots hq hlq (hs a x b ha hk) hp hin hout
      have hlen : (a.filter k).length + e.length = a.length := by
        simp only [e, extras, List.length_map, List.length_reverse]
        exact split_len k a
      rw [hlen, ← insert_norm a (b.filter k) x hx] at hc'
      apply ih (a ++ [x]) pos ha' (by simp [pos, hk])
      simpa [extras, e, base, hk, pos] using hc'

end Myers.Word
