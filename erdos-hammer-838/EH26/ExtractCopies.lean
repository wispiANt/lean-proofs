module

public import EH26.ProductMarked

/-! A finite cutoff replaces passage to a limiting support.
It need not be computable. There are only finitely many families, and
every unmarked family has a finite forbidden multiplicity. -/

@[expose] public section
namespace EH26.Extract
open EH25.Opt Geo.Words Geo.Words.Game
open scoped Classical

def Available (k : Nat) (xs : List Code) : Prop :=
  ∃ c : Nat, ∃ A : Nat → Code,
    ((List.range c).map A).Perm xs ∧ Nonempty (Win k c A)

theorem select_counts {α : Type} [DecidableEq α] {xs ys : List α}
    (le : ∀ a, xs.count a ≤ ys.count a) :
    ∃ zs : List α, zs.Sublist ys ∧ zs.Perm xs := by
  induction xs generalizing ys with
  | nil => exact ⟨[],List.nil_sublist _,.nil⟩
  | cons a xs ih =>
    have h : a ∈ ys := List.count_pos_iff.mp (by have := le a; simp at this; omega)
    have sub (b : α) : xs.count b ≤ (ys.erase a).count b := by
      have l := le b
      by_cases e : b = a
      · subst b; simp at l ⊢; omega
      · rwa [List.count_erase_of_ne e, ← List.count_cons_of_ne (Ne.symm e)]
    obtain ⟨zs,s,p⟩ := ih sub
    obtain ⟨us,t,u⟩ := List.exists_perm_sublist (s.cons_cons a) (List.perm_cons_erase h).symm
    exact ⟨us,u,t.trans (.cons _ p)⟩

theorem Available.restrict {k : Nat} {xs ys : List Code} (w : Available k xs)
    (le : ∀ a, ys.count a ≤ xs.count a) : Available k ys := by
  obtain ⟨c,A,p,⟨g⟩⟩ := w
  obtain ⟨zs,s,t⟩ := select_counts (ys := (List.range c).map A)
    (fun a => (p.count_eq a).symm ▸ le a : ∀ a, ys.count a ≤ ((List.range c).map A).count a)
  obtain ⟨rs,b,rfl⟩ := List.sublist_map_iff.mp s
  refine ⟨rs.length,A ∘ atRank rs,?_,⟨g.restrict (restrictRanks A b)⟩⟩
  rwa [← List.map_map,list_at]

private theorem repeated (a : Code) (xs : List Code) (n : Nat) :
    (List.replicate n xs).flatten.count a = n * xs.count a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,List.count_append,ih,Nat.succ_mul,Nat.add_comm]

theorem cutoff (k : Nat) :
    ∃ D : Nat, ∀ u ∈ Family.all k, ∀ xs, Available k xs →
      (∀ a ∈ u.types, D ≤ xs.count a) → Marked u := by
  suffices ∀ us : List Family, ∃ D : Nat, ∀ u ∈ us, u.k = k → ∀ xs, Available k xs →
      (∀ a ∈ u.types, D ≤ xs.count a) → Marked u by
    obtain ⟨D,h⟩ := this (Family.all k)
    exact ⟨D,fun u hu => h u hu (((Family.all_iff k u).mp hu).1)⟩
  intro us
  induction us with
  | nil => exact ⟨0,by simp⟩
  | cons u us ih =>
    obtain ⟨D,h⟩ := ih
    by_cases e : Marked u
    · refine ⟨D,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact fun _ _ _ _ => e
      · exact h _ hv
    have bad : ∃ n, 0 < n ∧ ¬ Available u.k (List.replicate n u.types).flatten := by
      apply Classical.byContradiction
      intro neg
      apply e
      intro n hn
      exact Classical.byContradiction fun b => neg ⟨n,hn,b⟩
    obtain ⟨n,_,notAvail⟩ := bad
    refine ⟨D + n*u.types.length,?_⟩
    intro v hv eq xs w many
    rcases List.mem_cons.mp hv with rfl|hv
    · apply False.elim
      apply notAvail
      rw [eq]
      apply w.restrict
      intro a
      rw [repeated]
      by_cases ha : a ∈ v.types
      · have := many a ha
        exact Nat.le_trans (Nat.mul_le_mul_left _ List.count_le_length) (by omega)
      · simp [List.count_eq_zero_of_not_mem ha]
    · exact h _ hv eq xs w (fun a ha => Nat.le_trans (Nat.le_add_right ..) (many a ha))

/-- Dropping all rare codes loses at most D times the universe size. -/
theorem small_length {α : Type} [DecidableEq α] (ys : List α) (xs : List α) (D : Nat)
    (cover : ∀ x ∈ xs, x ∈ ys) (few : ∀ x ∈ xs, xs.count x ≤ D) :
    xs.length ≤ ys.length * D := by
  induction ys generalizing xs with
  | nil =>
    have e : xs = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by simp at *; grind)
    simp [e]
  | cons y ys ih =>
    let f := fun x => x == y
    have h := ih (xs.filter (fun x => !f x)) (by
      intro x hx
      obtain ⟨m,d⟩ := List.mem_filter.mp hx
      have := cover x m
      simp [f] at d
      grind) (fun x hx => Nat.le_trans (List.filter_sublist.count_le x)
        (few x (List.mem_filter.mp hx).1))
    have q : xs.count y ≤ D := by
      by_cases b : y ∈ xs
      · exact few y b
      · simp [List.count_eq_zero_of_not_mem b]
    have eq : (xs.filter f).length = xs.count y := by
      rw [← List.countP_eq_length_filter]; rfl
    have s := (List.filter_append_perm f xs).length_eq
    rw [List.length_append] at s
    rw [List.length_cons,Nat.succ_mul]
    omega

end EH26.Extract
