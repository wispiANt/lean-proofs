module

public import Myers.WordPrune

@[expose] public section

/-! Greedy selection and instantiation of the pruning bounds. -/
namespace Myers.Word
variable {α : Type*} [LinearOrder α]

/-- A greedy selection, expressed on the reversed input. -/
def Selected (lo : ℕ) (k : α → Bool) (l : List α) :=
  ∀ b x a, l = b ++ x :: a → (k x = true ↔ triples x (a.filter k) ≤ lo)

theorem exists_selected (lo : ℕ) (l : List α) (h : l.Nodup) :
    ∃ k, Selected lo k l := by
  induction l with
  | nil => exact ⟨fun _ => false, by simp [Selected]⟩
  | cons x l ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp h
    obtain ⟨k,hk⟩ := ih ht
    let k' := fun y => if y = x then decide (triples x (l.filter k) ≤ lo) else k y
    have he (y) (hy : y ∈ l) : k' y = k y := by simp [k', show y ≠ x by rintro rfl; contradiction]
    refine ⟨k', ?_⟩
    rintro (_ | ⟨w,b⟩) y a ha
    · simp only [List.nil_append, List.cons.injEq] at ha
      obtain ⟨rfl,rfl⟩ := ha
      rw [List.filter_congr he]
      simp [k']
    · simp only [List.cons_append, List.cons.injEq] at ha
      have hy : y ∈ l := by rw [ha.2]; simp
      have hs : a ⊆ l := by rw [ha.2]; exact fun _ hz =>
        List.mem_append_right _ (List.mem_cons_of_mem _ hz)
      rw [he y hy, List.filter_congr (fun z hz => he z (hs hz))]
      exact hk b y a ha.2

theorem Selected.skip {lo : ℕ} {k : α → Bool} {w : List α}
    (hs : Selected lo k w.reverse) (a : List α) (x : α) (b : List α)
    (he : w = a ++ x :: b) (hk : k x = false) :
    lo < triples x (a.filter k).reverse := by
  have ht := hs b.reverse x a.reverse (by simp [he])
  rw [List.filter_reverse, hk] at ht
  exact lt_of_not_ge fun h => Bool.false_ne_true (ht.mpr h)

/-- The greedy word has bounded counts and no less credit. -/
theorem Selected.stats {lo : ℕ} {k : α → Bool} {l : List α}
    (hs : Selected lo k l) (f : ℕ → ℕ) (hf : Antitone f)
    (hz : ∀ i, lo < i → f i = 0) :
    (stats f (l.filter k)).1 ≤ lo ∧ (stats f l).2 ≤ (stats f (l.filter k)).2 := by
  induction l with
  | nil => simp [Word.stats]
  | cons x l ih =>
    have hi := ih fun b y a e => hs (x::b) y a (by simp [e])
    have he := hs [] x l rfl
    have hm := triples_mono x (List.filter_sublist (p := k) (l := l))
    cases hk : k x with
    | true =>
      simp only [List.filter_cons_of_pos hk, Word.stats]
      exact ⟨max_le hi.1 (he.mp hk), Nat.add_le_add hi.2 (hf hm)⟩
    | false =>
      have hx : lo < triples x (l.filter k) := lt_of_not_ge fun h => by simp [hk] at he; exact he.not_ge h
      simpa [hk, Word.stats, hz _ (hx.trans_le hm)] using hi

def weight (h t : ℕ) := (h + 4 - t).choose 2
def term (h t x : ℕ) := weight h t * (t.choose 2 - x)
def credit (h : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, x => credit h t x + term h (t+1) x
def target (h : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => target h t + 4 * weight h (t+1) * (t+2).choose 3

theorem credit_anti (h t : ℕ) : Antitone (credit h t) := by
  induction t with
  | zero => exact fun _ _ _ => le_rfl
  | succ t ih =>
    intro x y hxy
    exact Nat.add_le_add (ih hxy) (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hxy _))

theorem credit_zero (h t x : ℕ) (hx : t.choose 2 ≤ x) : credit h t x = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he : t.choose 2 ≤ (t+1).choose 2 := Nat.choose_le_choose _ (Nat.le_succ _)
    simp [credit, term, Nat.sub_eq_zero_of_le hx, ih (he.trans hx)]

theorem credit_gain (h t : ℕ) :
    credit h (t+1) (t.choose 2 + 1) = weight h (t+1) * (t-1) := by
  rw [credit, credit_zero _ _ _ (Nat.le_succ _), zero_add, term]
  congr 1
  rw [Nat.choose_succ_succ t 1, Nat.choose_one_right]
  change t + t.choose 2 - (t.choose 2 + 1) = t-1
  omega

/-- One recursive level of the actual word check. -/
def level (h t N budget : ℕ) (K : Check) : Check :=
  check (credit h (t+1)) (t.choose 2) ((t+1).choose 2) N
    (target h (t+1)) budget (weight h (t+1) * (t-1)) K

theorem level_complete (h t N budget : ℕ) (K : Check)
    (w : List α) (hw : w.Nodup) (hn : w.length ≤ N)
    (hcap : (stats (credit h (t+1)) w.reverse).1 ≤ (t+1).choose 2)
    (hslack : target h (t+1) - (stats (credit h (t+1)) w.reverse).2 < budget)
    (k : α → Bool) (hs : Selected (t.choose 2) k w.reverse)
    (hc : level h t N budget K (norm (w.filter k)) = true) : K (norm w) = true :=
  check_complete _ _ _ _ _ _ _ K k w hw hn (credit_anti h _) (credit_gain h t).le
    hs.skip hcap hslack hc

end Myers.Word
