module

public import Myers.WordSlots

@[expose] public section

/-!
Prove correctness of the cap and slack pruning rules; the
computed test concerns a normalized partial word whereas the hypotheses
concern the unnormalized target and the kept subsequence alone.
-/
namespace Myers.Word
variable {α : Type*} [LinearOrder α]

/-- Maximum endpoint count and total credit, scanning in reverse order. -/
def stats (f : ℕ → ℕ) : List α → ℕ × ℕ
  | [] => (0,0)
  | x :: a =>
    let s := stats f a
    let m := triples x a
    (max s.1 m, s.2 + f m)

variable (f : ℕ → ℕ)

theorem stats_map (l a : List α) (ha : a ⊆ l) :
    stats f (a.map (rank l)) = stats f a := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    have ht : a ⊆ l := fun _ hz => ha (List.mem_cons_of_mem _ hz)
    rw [List.map_cons, stats, stats, ih ht, triples_rank l x a ht]

theorem stats_norm (l : List α) :
    stats f (norm l).reverse = stats f l.reverse := by
  rw [norm, ← List.map_reverse]
  exact stats_map f l _ (fun _ hz => List.mem_reverse.mp hz)

theorem stats_cap (x : α) (a b : List α) :
    triples x a ≤ (stats f (b ++ x :: a)).1 := by
  induction b with
  | nil => exact le_max_right _ _
  | cons y b ih => exact ih.trans (le_max_left _ _)

/-- Already inserted letters form an arbitrary prefix (a in reverse).
Discard the remaining non-kept letters from the suffix (b in reverse). -/
theorem discard (k : α → Bool) (a b : List α) (lo gain : ℕ)
    (hf : Antitone f) (hg : f (lo+1) ≤ gain)
    (ho : ∀ c x d, b = c ++ x :: d → k x = false → lo < triples x (d ++ a)) :
    let u := stats f (b.filter k ++ a)
    let v := stats f (b ++ a)
    u.1 ≤ v.1 ∧ v.2 ≤ u.2 + (b.length - (b.filter k).length)*gain := by
  induction b with
  | nil => simp
  | cons y b ih =>
    have ht := ih fun c x d he => ho (y::c) x d (by simp [he])
    dsimp only at ht
    have hm := triples_mono y ((List.filter_sublist (p := k) (l := b)).append_right a)
    cases hk : k y with
    | true =>
      simp only [List.filter_cons_of_pos hk, List.cons_append, stats, List.length_cons,
        Nat.succ_sub_succ_eq_sub]
      exact ⟨max_le_max ht.1 hm, by have := hf hm; omega⟩
    | false =>
      have he := hf (show lo+1 ≤ triples y (b++a) from ho [] y b rfl hk)
      have hn := List.length_filter_le k b
      have hs : b.length+1 - (b.filter k).length = b.length - (b.filter k).length + 1 := by omega
      simp only [List.filter_cons, hk, Bool.false_eq_true, ↓reduceIte, List.cons_append, stats,
        List.length_cons, hs, Nat.add_mul, one_mul]
      exact ⟨ht.1.trans (le_max_left _ _), by omega⟩

def live (hi target budget gain left : ℕ) (q : List ℕ) : Bool :=
  let s := stats f q.reverse
  decide (s.1 ≤ hi) && decide (target - s.2 < budget + left * gain)

def finish (target budget : ℕ) (K : Check) (q : List ℕ) : Bool :=
  decide (budget ≤ target - (stats f q.reverse).2) || K q

def check (lo hi N target budget gain : ℕ) (K : Check) (p : List ℕ) :=
  visit (live f hi target budget gain) (finish f target budget K)
    (slots lo hi p) (N - p.length) p 0 []

theorem check_complete (lo hi N target budget gain : ℕ) (K : Check) (k : α → Bool)
    (w : List α) (hw : w.Nodup) (hn : w.length ≤ N)
    (hf : Antitone f) (hg : f (lo+1) ≤ gain)
    (ho : ∀ a x b, w = a ++ x :: b → k x = false → lo < triples x (a.filter k).reverse)
    (hcap : (stats f w.reverse).1 ≤ hi)
    (hslack : target - (stats f w.reverse).2 < budget)
    (hcheck : check f lo hi N target budget gain K (norm (w.filter k)) = true) :
    K (norm w) = true := by
  have hbase : ∀ a x b, w = a ++ x :: b → k x = false → lo < triples x a.reverse := by
    intro a x b he hk
    exact lt_of_lt_of_le (ho a x b he hk) (triples_mono x List.filter_sublist.reverse)
  have hslot : ∀ a x b, w = a ++ x :: b → k x = false →
      lo < triples x (a.filter k).reverse ∧ triples x (a.filter k).reverse ≤ hi := by
    intro a x b he hk
    refine ⟨ho a x b he hk, (triples_mono x List.filter_sublist.reverse).trans ?_⟩
    apply le_trans _ hcap
    rw [he]
    simpa using stats_cap f x a.reverse b.reverse
  have hroot := hcheck
  unfold check at hroot
  rw [show (norm (w.filter k)).length = (w.filter k).length by simp [norm]] at hroot
  suffices h : finish f target budget K (norm w) = true by
    simpa [finish, stats_norm, hslack.not_ge] using h
  refine slots_visit lo hi _ _ k w N hw hn hslot ?_ hroot
  intro a b he
  have hd := discard f k a.reverse b.reverse lo gain hf hg (by
    intro c x d hcd hk
    have he' : w = (a ++ d.reverse) ++ x :: c.reverse := by
      have hb := congrArg List.reverse hcd
      simp at hb
      simp [he, hb]
    simpa using hbase _ _ _ he' hk)
  rw [he] at hcap hslack hn
  simp only [List.reverse_append, List.filter_reverse, List.length_reverse,
    List.length_append] at hd hcap hslack hn
  have ht : b.length - (b.filter k).length ≤ N - (a.length + (b.filter k).length) := by omega
  have ht' := Nat.mul_le_mul_right gain ht
  simp only [live, stats_norm, List.reverse_append, List.length_append,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hd.1.trans hcap, by omega⟩

end Myers.Word
