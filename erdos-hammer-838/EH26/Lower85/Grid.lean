module

/-! Counting ideals on a finite grid sample by the corner recursion.
`lo ⊆ hi` are ideals of ℤ × ℤ (downward closed predicates). `N lo hi cols rows`
counts the ideals of the sample cols × rows between them, with `cols` increasing
and `rows` decreasing. At the corner (first column, top row): if it is in the
ideal, the whole first column is in. If not, the whole top row is out. -/

@[expose] public section
namespace Count
open scoped Classical

abbrev Rel := Int → Int → Prop

structure Mask (lo hi : Rel) : Prop where
  sub : ∀ {i k}, lo i k → hi i k
  dlo : ∀ {i k i' k'}, i' ≤ i → k' ≤ k → lo i k → lo i' k'
  dhi : ∀ {i k i' k'}, i' ≤ i → k' ≤ k → hi i k → hi i' k'

noncomputable def N (lo hi : Rel) : List Int → List Int → Nat
  | [], _ => 1
  | _::_, [] => 1
  | i::is, k::ks =>
    (if hi i k then N lo hi is (k::ks) else 0) + (if lo i k then 0 else N lo hi (i::is) ks)
termination_by is ks => is.length + ks.length

variable {lo hi : Rel}

@[simp] theorem N_nil (ks) : N lo hi [] ks = 1 := by unfold N; rfl
@[simp] theorem N_cons_nil (i is) : N lo hi (i::is) [] = 1 := by unfold N; rfl
@[simp] theorem N_rows (is) : N lo hi is [] = 1 := by cases is <;> simp
theorem N_cons (i is k ks) : N lo hi (i::is) (k::ks) =
    (if hi i k then N lo hi is (k::ks) else 0) + (if lo i k then 0 else N lo hi (i::is) ks) := by
  conv => lhs; unfold N

/-- Induction along the corner recursion. -/
theorem corner {P : List Int → List Int → Prop} (h0 : ∀ ks, P [] ks) (h1 : ∀ i is, P (i::is) [])
    (h : ∀ i is k ks, P is (k::ks) → P (i::is) ks → P (i::is) (k::ks)) : ∀ is ks, P is ks := by
  intro is
  induction is with
  | nil => exact h0
  | cons i is ih =>
    intro ks
    induction ks with
    | nil => exact h1 i is
    | cons k ks jh => exact h i is k ks (ih _) jh

theorem N_pos (sub : ∀ {i k}, lo i k → hi i k) : ∀ is ks, 0 < N lo hi is ks := by
  apply corner
  · simp
  · simp
  · intro i is k ks a b
    rw [N_cons]
    by_cases h : hi i k
    · rw [if_pos h]; omega
    · rw [if_neg h, if_neg (fun l => h (sub l))]; omega

/-! ### Sums -/

def sm {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | a::l => f a + sm l f

theorem sm_add {α : Type} (l : List α) (f g : α → Nat) :
    sm l (fun a => f a + g a) = sm l f + sm l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sm, ih]; omega

theorem sm_filter {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] (f : α → Nat) :
    sm l (fun a => if p a then f a else 0) = sm (l.filter (fun a => decide (p a))) f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a
    · rw [List.filter_cons_of_pos (by simpa using h)]; simp only [sm, ih, if_pos h]
    · rw [List.filter_cons_of_neg (by simpa using h)]; simp only [sm, ih, if_neg h]; omega

/-- Two masks are separated by a sampled cell. -/
def Sep {α : Type} (l h : α → Rel) (is ks : List Int) (a b : α) : Prop :=
  ∃ i ∈ is, ∃ k ∈ ks, (¬ h a i k ∧ l b i k) ∨ (¬ h b i k ∧ l a i k)

/-- Pairwise separated masks inside one mask have total count at most its count. -/
theorem sep_sum {α : Type} (l h : α → Rel) : ∀ is ks : List Int,
    is.Pairwise (· ≤ ·) → ks.Pairwise (fun a b => b ≤ a) →
    ∀ L : List α, (∀ a ∈ L, Mask (l a) (h a)) →
    (∀ a ∈ L, ∀ i k, lo i k → l a i k) → (∀ a ∈ L, ∀ i k, h a i k → hi i k) →
    L.Pairwise (Sep l h is ks) →
    sm L (fun a => N (l a) (h a) is ks) ≤ N lo hi is ks := by
  have small : ∀ is ks (L : List α), (∀ a b, ¬ Sep l h is ks a b) →
      L.Pairwise (Sep l h is ks) → sm L (fun _ => 1) ≤ 1 := by
    intro is ks L no p
    match L, p with
    | [], _ => simp [sm]
    | [_], _ => simp [sm]
    | a::b::_, p => exact absurd ((List.pairwise_cons.mp p).1 b (by simp)) (no a b)
  apply corner
  · intro ks _ _ L _ _ _ p
    simp only [N_nil]
    exact small [] ks L (by rintro a b ⟨i, hi, _⟩; simp at hi) p
  · intro i is _ _ L _ _ _ p
    simp only [N_cons_nil]
    exact small (i::is) [] L (by rintro a b ⟨i, _, k, hk, _⟩; simp at hk) p
  · intro i is k ks ih jh si sk L m pl ph p
    have si' := (List.pairwise_cons.mp si).2
    have sk' := (List.pairwise_cons.mp sk).2
    simp only [N_cons]
    rw [sm_add, sm_filter]
    have e : (fun a => if l a i k then 0 else N (l a) (h a) (i::is) ks) =
        (fun a => if ¬ l a i k then N (l a) (h a) (i::is) ks else 0) := by
      funext a; by_cases q : l a i k <;> simp [q]
    rw [e, sm_filter L (fun a => ¬ l a i k)]
    apply Nat.add_le_add
    · by_cases q : hi i k
      · rw [if_pos q]
        refine ih si' sk _ (fun a ha => m a (List.mem_filter.mp ha).1)
          (fun a ha => pl a (List.mem_filter.mp ha).1) (fun a ha => ph a (List.mem_filter.mp ha).1)
          ?_
        · refine (p.filter _).imp_of_mem ?_
          rintro a b ha hb ⟨i', hi', k', hk', s⟩
          have qa : h a i k := by simpa using (List.mem_filter.mp ha).2
          have qb : h b i k := by simpa using (List.mem_filter.mp hb).2
          have kk : k' ≤ k := by
            rcases List.mem_cons.mp hk' with rfl | t
            · exact Int.le_refl _
            · exact (List.pairwise_cons.mp sk).1 k' t
          rcases List.mem_cons.mp hi' with rfl | t
          · rcases s with s | s
            · exact absurd ((m a (List.mem_filter.mp ha).1).dhi (Int.le_refl _) kk qa) s.1
            · exact absurd ((m b (List.mem_filter.mp hb).1).dhi (Int.le_refl _) kk qb) s.1
          · exact ⟨i', t, k', hk', s⟩
      · rw [if_neg q]
        have : L.filter (fun a => decide (h a i k)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro a ha; simp only [decide_eq_true_eq]
          exact fun t => q (ph a ha _ _ t)
        rw [this]; exact Nat.le_refl _
    · by_cases q : lo i k
      · rw [if_pos q]
        have : L.filter (fun a => decide (¬ l a i k)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro a ha
          simp [pl a ha _ _ q]
        rw [this]; exact Nat.le_refl _
      · rw [if_neg q]
        refine jh si sk' _ (fun a ha => m a (List.mem_filter.mp ha).1)
          (fun a ha => pl a (List.mem_filter.mp ha).1) (fun a ha => ph a (List.mem_filter.mp ha).1)
          ?_
        · refine (p.filter _).imp_of_mem ?_
          rintro a b ha hb ⟨i', hi', k', hk', s⟩
          have qa : ¬ l a i k := by simpa using (List.mem_filter.mp ha).2
          have qb : ¬ l b i k := by simpa using (List.mem_filter.mp hb).2
          have ii : i ≤ i' := by
            rcases List.mem_cons.mp hi' with rfl | t
            · exact Int.le_refl _
            · exact (List.pairwise_cons.mp si).1 i' t
          rcases List.mem_cons.mp hk' with rfl | t
          · rcases s with s | s
            · exact absurd ((m b (List.mem_filter.mp hb).1).dlo ii (Int.le_refl _) s.2) qb
            · exact absurd ((m a (List.mem_filter.mp ha).1).dlo ii (Int.le_refl _) s.2) qa
          · exact ⟨i', hi', k', t, s⟩

/-! ### Size of the full rectangle -/

def inside (A : Nat) (i : Int) : Prop := 1 ≤ i ∧ i ≤ A
noncomputable def num (A : Nat) (is : List Int) : Nat := sm is (fun i => if inside A i then 1 else 0)

/-- With forced cells outside [1,A] × [1,B] the sample has at most 2^(a+b) ideals. -/
theorem N_top {A B : Nat} (forced : ∀ i k, ¬ inside A i ∨ ¬ inside B k → hi i k → lo i k) :
    ∀ is ks, N lo hi is ks ≤ 2^(num A is + num B ks) := by
  apply corner
  · intro ks; rw [N_nil]; exact Nat.one_le_two_pow
  · intro i is; rw [N_cons_nil]; exact Nat.one_le_two_pow
  · intro i is k ks a b
    rw [N_cons]
    have ei : num A (i::is) = (if inside A i then 1 else 0) + num A is := rfl
    have ek : num B (k::ks) = (if inside B k then 1 else 0) + num B ks := rfl
    by_cases c : inside A i ∧ inside B k
    · rw [ei, if_pos c.1, ek, if_pos c.2]
      rw [ek, if_pos c.2] at a
      rw [ei, if_pos c.1] at b
      have u : (if hi i k then N lo hi is (k::ks) else 0) ≤ N lo hi is (k::ks) := by split <;> omega
      have v : (if lo i k then 0 else N lo hi (i::is) ks) ≤ N lo hi (i::is) ks := by split <;> omega
      have p : 2^(1 + num A is + (1 + num B ks)) = 2^(num A is + (1 + num B ks)) + 2^(1 + num A is + num B ks) := by
        rw [show 1 + num A is + (1 + num B ks) = (num A is + num B ks + 1) + 1 by omega,
          show num A is + (1 + num B ks) = num A is + num B ks + 1 by omega,
          show 1 + num A is + num B ks = num A is + num B ks + 1 by omega, Nat.pow_succ 2 (_+1)]
        omega
      omega
    · have f := forced i k (by
        by_cases t : inside A i
        · exact .inr (fun s => c ⟨t, s⟩)
        · exact .inl t)
      by_cases t : hi i k
      · rw [if_pos t, if_pos (f t)]
        refine Nat.le_trans a (Nat.pow_le_pow_right (by decide) ?_)
        rw [ei]; omega
      · rw [if_neg t]
        have w : (if lo i k then 0 else N lo hi (i::is) ks) ≤ N lo hi (i::is) ks := by split <;> omega
        rw [Nat.zero_add]
        refine Nat.le_trans w (Nat.le_trans b (Nat.pow_le_pow_right (by decide) ?_))
        rw [ek]; omega

/-! ### Duality: exchange the two axes -/

def flip (n : Nat) (i : Int) : Int := n + 1 - i
def dual (A B : Nat) (r : Rel) : Rel := fun k i => ¬ r (flip A i) (flip B k)

theorem flip_flip (n : Nat) (i : Int) : flip n (flip n i) = i := by unfold flip; omega

theorem N_dual (A B : Nat) : ∀ is ks,
    N lo hi is ks = N (dual A B hi) (dual A B lo) (ks.map (flip B)) (is.map (flip A)) := by
  apply corner
  · intro ks; simp
  · intro i is; simp
  · intro i is k ks a b
    rw [N_cons, a, b]
    simp only [List.map_cons]
    rw [N_cons]
    simp only [dual, flip_flip]
    by_cases s : hi i k <;> by_cases t : lo i k <;> simp [s, t] <;> omega

theorem Mask.dual {lo hi : Rel} (m : Mask lo hi) (A B : Nat) :
    Mask (dual A B hi) (dual A B lo) where
  sub h t := h (m.sub t)
  dlo a b h t := h (m.dhi (by unfold flip; omega) (by unfold flip; omega) t)
  dhi a b h t := h (m.dlo (by unfold flip; omega) (by unfold flip; omega) t)

end Count
