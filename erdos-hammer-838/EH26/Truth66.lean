module

public import EH26.Truth64

/-! Restrict the selected label to an occurrence. The first admissible
subword in Cert50.parts contains exactly the distinct arguments, even
when the ambient pattern contains unused roles. -/

@[expose] public section
namespace EH26.Frame.Truth66
open Cert50 Word53 Valued.Indexed.Flat
variable {A : Type} {n m : Nat}

private theorem first (xs : List A) (keep : A → Bool) (f : List A → Bool)
    (stable : ∀ ys, f ys → f (ys.filter keep)) :
    ∀ zs, ((parts xs).filter f).head? = some zs → ∀ z ∈ zs, keep z := by
  induction xs generalizing f with
  | nil =>
    intro zs eq
    simp only [parts,List.filter_cons,List.filter_nil] at eq
    split at eq <;> simp_all
  | cons x xs ih =>
    intro zs eq
    rw [parts,List.filter_append,List.filter_map] at eq
    cases e : (parts xs).filter f with
    | cons u us =>
      rw [e] at eq
      exact ih f stable zs (by simpa [e] using eq)
    | nil =>
      rw [e,List.nil_append,List.head?_map] at eq
      cases v : ((parts xs).filter (f ∘ (x :: ·))).head? with
      | none => rw [v] at eq; contradiction
      | some ys =>
        rw [v,Option.map_some] at eq
        obtain rfl := Option.some.inj eq
        obtain ⟨mem,ok⟩ := List.mem_filter.mp (List.mem_of_mem_head? (a:=ys) (by rw [v]; simp))
        have hx : keep x := by
          apply Classical.byContradiction
          intro no
          have q := stable (x::ys) ok
          rw [List.filter_cons_of_neg no] at q
          have t : ys.filter keep ∈ (parts xs).filter f :=
            List.mem_filter.mpr ⟨parts_mem.mpr (List.filter_sublist.trans (parts_mem.mp mem)),q⟩
          rw [e] at t
          contradiction
        have hy := ih (f ∘ (x :: ·)) (fun us h => by
          simpa only [List.filter_cons_of_pos hx,Function.comp_apply] using stable (x::us) h) ys v
        exact List.forall_mem_cons.mpr ⟨hx,hy⟩

theorem minimal (is : List (Fin n)) : cover is ⊆ is := by
  let f := fun js : List (Fin n) => decide (js.length ≤ is.length) && is.all (fun i => js.contains i)
  have st : ∀ ys, f ys → f (ys.filter (is.contains ·)) := by
    simp only [f,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff]
    exact fun ys h => ⟨Nat.le_trans (List.length_filter_le ..) h.1,
      fun z hz => List.mem_filter.mpr ⟨h.2 z hz,by simpa using hz⟩⟩
  suffices ∀ z ∈ (((parts (List.finRange n)).filter f).headD []), is.contains z by
    exact fun z h => List.contains_iff.mp (this z h)
  cases eq : (parts (List.finRange n)).filter f with
  | nil => simp
  | cons z zs => exact first (List.finRange n) (is.contains ·) f st z (by rw [eq]; rfl)

private theorem sorted_eq (xs ys : List (Fin n)) (hx : xs.Pairwise (· < ·))
    (hy : ys.Pairwise (· < ·)) (s : ∀ z, z ∈ xs ↔ z ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => exact False.elim (by simpa using s y)
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (by simpa using s x)
    | cons y ys =>
      obtain ⟨l,hx⟩ := List.pairwise_cons.mp hx
      obtain ⟨r,hy2⟩ := List.pairwise_cons.mp hy
      have e : x = y := by
        rcases List.mem_cons.mp ((s x).mp (.head _)) with h|h
        · exact h
        rcases List.mem_cons.mp ((s y).mpr (.head _)) with k|k
        · exact k.symm
        exact False.elim (Fin.lt_asymm (r _ h) (l _ k))
      subst y
      congr 1
      apply ih ys hx hy2
      intro z
      by_cases eq : z = x
      · subst z
        exact iff_of_false (fun m => Fin.lt_irrefl _ (l _ m)) (fun m => Fin.lt_irrefl _ (r _ m))
      simpa [eq] using s z

theorem increasing (xs : List (Fin n)) : (cover xs).Pairwise (· < ·) := by
  apply List.Pairwise.sublist (parts_mem.mp (cover_ok xs).1)
  exact List.pairwise_iff_getElem.mpr fun i j hi hj lt => by simp [lt]

theorem cover_map (f : Fin m → Fin n) (ord : ∀ i j, i < j → f i < f j)
    (xs : List (Fin m)) : cover (xs.map f) = (cover xs).map f := by
  apply sorted_eq _ _ (increasing _) (List.pairwise_map.mpr ((increasing xs).imp (ord _ _)))
  intro z
  constructor
  · exact fun h => List.map_subset f (cover_ok xs).2.2 (minimal _ h)
  · exact fun h => (cover_ok _).2.2 (List.map_subset f (minimal xs) h)

theorem spec_map (f : Fin m → Fin n) (ord : ∀ i j, i < j → f i < f j)
    (u : Valued.Indexed.Key Unit) (xs : List (Fin m)) (t : Sweep.Scalar.Term) :
    specialize u (xs.map f) t = specialize u xs t := by
  have e (i j : Fin m) : (f i == f j) = (i == j) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
    rcases Nat.lt_trichotomy i.val j.val with h|h|h
    · simp [Fin.ne_of_lt (ord i j h),Fin.ne_of_lt (show i < j from h)]
    · simp [Fin.ext h]
    · simp [Ne.symm (Fin.ne_of_lt (ord j i h)),Ne.symm (Fin.ne_of_lt (show j < i from h))]
  have idx (ys : List (Fin m)) (j : Fin m) : (ys.map f).idxOf (f j) = ys.idxOf j := by
    induction ys with
    | nil => rfl
    | cons i ys ih => simp only [List.map_cons,List.idxOf_cons,e,ih]
  simp only [specialize,cover_map f ord,List.map_map,Function.comp_def,idx]

end EH26.Frame.Truth66
