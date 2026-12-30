module
public import Waiting
public import Column

@[expose] public noncomputable section
namespace Shore
open List
variable {X : Type*} [DecidableEq X] {x : X} {s : List X}

lemma reinsert (h : x ∈ s) : (s.erase x).insertIdx (s.idxOf x) x = s := by
  induction s with
  | nil => simp at h
  | cons y l ih =>
    by_cases e : y = x
    · subst y; simp
    · simp [e,ih (by simpa [Ne.symm e] using h)]

lemma read_back (hn : x ∉ s) {i : ℕ} (hi : i ≤ s.length) :
    (s.insertIdx i x).erase x = s ∧ (s.insertIdx i x).idxOf x = i ∧
    before (s.insertIdx i x) x = {a | a ∈ s.take i} := by
  induction i generalizing s with
  | zero => simp
  | succ i ih =>
    cases s with
    | nil => simp at hi
    | cons y l =>
      simp only [mem_cons,not_or] at hn
      obtain ⟨h₁,h₂,h₃⟩ := ih hn.2 (by simpa using hi)
      simp [Ne.symm hn.1,h₁,h₂,before_other _ (Ne.symm hn.1),h₃]
      ext a; simp

abbrev OrderWord (s : List X) := {l : List X // l.Perm s}

def insertion (hs : s.Nodup) (hx : x ∈ s) :
    (OrderWord (s.erase x) × Fin s.length) ≃ OrderWord s := by
  have e := (perm_cons_erase hx).length_eq
  rw [length_cons] at e
  have hi (l : OrderWord (s.erase x)) (i : Fin s.length) : i.val ≤ l.val.length :=
    by rw [l.property.length_eq]; omega
  refine {
    toFun := fun (l,i) => ⟨l.val.insertIdx i.val x,
      (perm_insertIdx _ _ (hi l i)).trans ((l.property.cons x).trans (perm_cons_erase hx).symm)⟩
    invFun := fun l => (⟨l.val.erase x,l.property.erase x⟩,
      ⟨l.val.idxOf x, l.property.length_eq ▸ idxOf_lt_length_iff.mpr (l.property.mem_iff.mpr hx)⟩)
    left_inv := ?_
    right_inv := fun l => Subtype.ext (reinsert (l.property.mem_iff.mpr hx)) }
  rintro ⟨l,i⟩
  have hn : x ∉ l.val := by
    rw [l.property.mem_iff]
    exact (nodup_cons.mp ((perm_cons_erase hx).nodup_iff.mp hs)).1
  have hr := read_back hn (hi l i)
  exact Prod.ext (Subtype.ext hr.1) (Fin.ext hr.2.1)

attribute [local instance] words
open Classical in
def failures (s : List X) (x : X) (P : Set X → Prop) : ℕ :=
  ∑ l : OrderWord s, if ¬ P (before l.val x) then 1 else 0

theorem insertion_sum (hs : s.Nodup) (hx : x ∈ s) (P : Set X → Prop) (hp : Monotone P) :
    failures s x P = totalWait (fun l => P {a | a ∈ l}) (s.erase x) := by
  classical
  unfold failures totalWait
  rw [← (insertion hs hx).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hn : x ∉ l.val := by
    rw [l.property.mem_iff]
    exact (nodup_cons.mp ((perm_cons_erase hx).nodup_iff.mp hs)).1
  have e : s.length = l.val.length + 1 := by
    rw [l.property.length_eq]; exact (perm_cons_erase hx).length_eq
  rw [← wait_count _ (fun _ _ h => hp h.sublist.subset)]
  let f := fun i : ℕ => if ¬ P {a | a ∈ l.val.take i} then (1:ℕ) else 0
  calc
    _ = ∑ i : Fin s.length, f i := by
      apply Finset.sum_congr rfl
      intro i _
      have he : before ((insertion hs hx) (l,i)).val x = {a | a ∈ l.val.take i.val} :=
        (read_back hn (show i.val ≤ l.val.length by omega)).2.2
      simp only [he,f]
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range f,e]
      simp only [f,Finset.sum_boole,Nat.cast_id]

theorem failures_split (hs : s.Nodup) (hx : x ∈ s)
    (P Q R : Set X → Prop) (hp : Monotone P) (hq : Monotone Q) (hr : Monotone R)
    (glue : ∀ U V : Set X, _root_.Disjoint U V → P U → Q V → R (U ∪ V)) :
    failures s x R ≤ failures s x P + failures s x Q := by
  rw [insertion_sum hs hx R hr,insertion_sum hs hx P hp,insertion_sum hs hx Q hq]
  apply total_split _ _ _ _ _ (hs.erase x)
  intro a b hn qa pb
  have e : {z | z ∈ a ++ b} = {z | z ∈ b} ∪ {z | z ∈ a} := by
    ext z
    simp [or_comm]
  rw [e]
  apply glue _ _ _ pb qa
  exact Set.disjoint_left.mpr fun _ hb ha => (List.nodup_append.mp hn).2.2 _ ha _ hb rfl

end Shore
