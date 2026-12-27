module

public import Balance

@[expose] public section

/-! Section 4. Greedy runs on an ordered list. Forced vertices are
initially present. Suppressed vertices are removed from the list. -/
open Finset
noncomputable section
namespace TwoColours.Greedy
variable {V : Type} [DecidableEq V] (root : Finset V → ℝ) (time : V → ℝ)

def step (Q : Finset V) (a : V) :=
  if time a ≤ root (insert a Q) then insert a Q else Q

def run (Q : Finset V) : List V → Finset V
  | [] => Q
  | a :: L => run (step root time Q a) L

def before (Q : Finset V) (v : ℝ) : List V → Finset V
  | [] => Q
  | a :: L => if time a ≤ v then before (step root time Q a) v L else Q

def threshold (i : V) (Q : Finset V) : List V → ℝ
  | [] => root (insert i Q)
  | a :: L => min (root (insert i Q)) (max (time a) (threshold i (step root time Q a) L))

def Ordered (time : V → ℝ) (L : List V) := L.Pairwise (fun a b => time a ≤ time b)

lemma step_sub (Q : Finset V) (a : V) : Q ⊆ step root time Q a := by
  unfold step; split <;> simp

lemma run_sub (Q : Finset V) (L : List V) : Q ⊆ run root time Q L := by
  induction L generalizing Q with
  | nil => exact Subset.rfl
  | cons a L ih => exact (step_sub root time Q a).trans (ih _)

lemma before_sub (Q : Finset V) (L : List V) (v : ℝ) :
    before root time Q v L ⊆ run root time Q L := by
  induction L generalizing Q with
  | nil => exact Subset.rfl
  | cons a L ih =>
    rw [before]
    split
    · exact ih _
    · exact run_sub root time Q (a::L)

lemma run_lower (Q : Finset V) (L : List V) (v : ℝ) (hq : v ≤ root Q)
    (h : ∀ a ∈ L, v ≤ time a) : v ≤ root (run root time Q L) := by
  induction L generalizing Q with
  | nil => exact hq
  | cons a L ih =>
    rw [run]
    apply ih _ _ (fun b hb => h b (List.mem_cons_of_mem _ hb))
    unfold step
    split
    · exact (h a (by simp)).trans (by assumption)
    · exact hq

variable {root time} {Q : Finset V} {L : List V} {i : V}

lemma accepted_time (ord : Ordered time L) (hi : i ∈ run root time Q L) (hq : i ∉ Q) :
    time i ≤ root (run root time Q L) := by
  induction L generalizing Q with
  | nil => exact (hq hi).elim
  | cons a L ih =>
    obtain ⟨h,ho⟩ := List.pairwise_cons.mp ord
    rw [run] at hi ⊢
    by_cases hq' : i ∈ step root time Q a
    · unfold step at *
      split at hq' <;> rename_i ht
      · have he := (mem_insert.mp hq').resolve_right hq
        subst i
        rw [ite_eq_left ht]
        exact run_lower root time _ _ _ ht h
      · contradiction
    · exact ih ho hi hq'

lemma threshold_start (root : Finset V → ℝ) (time : V → ℝ) (i : V) (Q : Finset V) (L : List V) :
    threshold root time i Q L ≤ root (insert i Q) := by
  cases L with
  | nil => exact le_rfl
  | cons => exact min_le_left _ _

theorem crossing (anti : Antitone root) (i : V) (Q : Finset V) (L : List V) (v : ℝ) :
    threshold root time i Q L ≤ v ↔ root (insert i (before root time Q v L)) ≤ v := by
  induction L generalizing Q with
  | nil => exact Iff.rfl
  | cons a L ih =>
    rw [threshold,before,min_le_iff,max_le_iff]
    by_cases h : time a ≤ v
    · rw [ite_eq_left h,and_iff_right h,← ih]
      exact or_iff_right_of_imp (fun hq => (threshold_start _ _ _ _ _).trans
        ((anti (insert_subset_insert _ (step_sub root time Q a))).trans hq))
    · simp [h]

lemma too_late (anti : Antitone root) (Q : Finset V) (L : List V)
    (h : ∀ a ∈ L, root Q < time a) : run root time Q L = Q := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [run,step,ite_eq_right (not_le.mpr ((anti (subset_insert a Q)).trans_lt (h a (by simp))))]
    exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem threshold_le_forced (anti : Antitone root) (ord : Ordered time L) (i : V) (Q : Finset V) :
    threshold root time i Q L ≤ root (run root time (insert i Q) L) := by
  induction L generalizing Q with
  | nil => exact le_rfl
  | cons a L ih =>
    obtain ⟨h,ho⟩ := List.pairwise_cons.mp ord
    rw [threshold,run]
    by_cases he : time a ≤ root (insert a (insert i Q))
    · have he' := he.trans (anti (insert_subset_insert _ (subset_insert i Q)))
      unfold step; rw [ite_eq_left he,ite_eq_left he',insert_comm a i]
      exact (min_le_right _ _).trans (max_le
        (run_lower root time _ _ _ (by rwa [insert_comm]) h) (ih ho _))
    unfold step; rw [ite_eq_right he]
    by_cases hl : time a ≤ root (insert a Q)
    · rw [ite_eq_left hl]
      have ht := threshold_start root time i (insert a Q) L
      rw [insert_comm i a] at ht
      rw [max_eq_left (ht.trans (le_of_not_ge he))]
      exact run_lower root time _ _ _ (min_le_left _ _) (fun b hb =>
        (min_le_right _ _).trans (h b hb))
    · rw [ite_eq_right hl]
      by_cases hq : time a ≤ root (insert i Q)
      · exact le_trans (min_le_right _ _) (max_le (run_lower root time _ _ _ hq h) (ih ho _))
      · rw [too_late anti _ _ (fun b hb => (not_le.mp hq).trans_le (h b hb))]
        exact min_le_left _ _

lemma before_late (Q : Finset V) (L : List V) {v : ℝ} (h : ∀ a ∈ L, v < time a) :
    before root time Q v L = Q := by
  cases L with
  | nil => rfl
  | cons a L => rw [before,ite_eq_right (not_le.mpr (h a (by simp)))]

lemma finished (ord : Ordered time L) (Q : Finset V)
    {v : ℝ} (hv : root (run root time Q L) ≤ v) :
    before root time Q v L = run root time Q L := by
  induction L generalizing Q with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨h,ho⟩ := List.pairwise_cons.mp ord
    rw [before]
    split
    · exact ih ho _ hv
    · symm
      apply Subset.antisymm _ (run_sub _ _ _ _)
      intro b hb
      by_contra hn
      have ht := (accepted_time ord hb hn).trans hv
      have mem : ∀ l : List V, ∀ q : Finset V, b ∈ run root time q l → b ∉ q → b ∈ l := by
        intro l
        induction l with
        | nil => exact fun _ h h' => (h' h).elim
        | cons c l ih =>
          intro q hh hq
          rw [run] at hh
          by_cases he : b ∈ step root time q c
          · unfold step at he
            split at he
            · exact List.mem_cons.mpr (Or.inl ((mem_insert.mp he).resolve_right hq))
            · contradiction
          exact List.mem_cons_of_mem _ (ih _ hh he)
      rcases List.mem_cons.mp (mem _ _ hb hn) with he | he
      · subst b; contradiction
      · exact (by assumption : ¬ time a ≤ v) ((h b he).trans ht)

theorem threshold_le_root (anti : Antitone root) (ord : Ordered time L) (i : V) (Q : Finset V) :
    threshold root time i Q L ≤ root (run root time Q L) := by
  rw [crossing anti,finished ord Q le_rfl]
  exact anti (subset_insert _ _)

lemma threshold_pos (h : ∀ Q, 0 < root Q) (i : V) (Q : Finset V) (L : List V) :
    0 < threshold root time i Q L := by
  induction L generalizing Q with
  | nil => exact h _
  | cons a L ih => exact lt_min (h _) (lt_max_of_lt_right (ih _))

/-- Force accepted F and suppress refused D, preserving every prefix
up to adjoining F. This stronger form also handles threshold ties. -/
theorem force (anti : Antitone root) (ord : Ordered time L) (Q F D : Finset V)
    (hf : F ⊆ run root time Q L) (hd : Disjoint D (run root time Q L)) :
    let L' := L.filter (fun a => decide (a ∉ F ∪ D))
    run root time (F ∪ Q) L' = run root time Q L ∧
    ∀ v, before root time (F ∪ Q) v L' = F ∪ before root time Q v L := by
  induction L generalizing Q with
  | nil => exact ⟨union_eq_right.mpr hf,fun _ => rfl⟩
  | cons a L ih =>
    obtain ⟨h,ho⟩ := List.pairwise_cons.mp ord
    let P := step root time Q a
    have sub : P ⊆ run root time Q (a::L) := run_sub _ _ _ _
    have he : (if a ∈ F ∪ D then F ∪ Q else step root time (F ∪ Q) a) = F ∪ P := by
      by_cases hac : time a ≤ root (insert a Q)
      · have hP : P = insert a Q := ite_eq_left hac
        have ha : a ∈ run root time Q (a::L) := sub (hP.symm ▸ mem_insert_self _ _)
        have ha' : time a ≤ root (run root time Q (a::L)) :=
          by rw [run,step,ite_eq_left hac]; exact run_lower root time _ _ _ hac h
        have hq : insert a (F ∪ Q) ⊆ run root time Q (a::L) :=
          insert_subset ha (union_subset hf (run_sub _ _ _ _))
        rw [hP,step,ite_eq_left (ha'.trans (anti hq))]
        have hn := disjoint_right.mp hd ha
        split <;> grind
      · have hP : P = Q := ite_eq_right hac
        rw [hP,step,ite_eq_right (fun h' : time a ≤ root (insert a (F ∪ Q)) => hac
          (h'.trans (anti (insert_subset_insert _ subset_union_right))))]
        simp
    obtain ⟨hr,hb⟩ := ih ho P hf hd
    dsimp only
    rw [List.filter_cons]
    by_cases hm : a ∈ F ∪ D
    · simp only [hm,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte] at he ⊢
      refine ⟨by rw [he]; exact hr,fun v => ?_⟩
      rw [before]
      split
      · rw [he]; exact hb v
      · exact before_late _ _ fun b hB => lt_of_not_ge (by
          intro hl; exact (by assumption : ¬ time a ≤ v) ((h b (List.mem_of_mem_filter hB)).trans hl))
    · simp only [hm,not_false_eq_true,decide_true,↓reduceIte] at he ⊢
      refine ⟨by rw [run,he]; exact hr,fun v => ?_⟩
      rw [before,before]
      split
      · rw [he]; exact hb v
      · rfl

end TwoColours.Greedy
