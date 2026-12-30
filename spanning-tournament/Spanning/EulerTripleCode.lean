module

public import Spanning.HalfPairs

@[expose] public section
namespace Spanning.Euler.Triple
open Classical
variable {α β : Type} {E : List (α × α)} {s : List α}

/-- A selection contains precisely one endpoint per pair. -/
def Selects (E : List (α × α)) (s : List α) : Prop :=
  s ⊆ ends E ∧ ∀ x y, (x,y) ∈ E → (x ∈ s ↔ y ∉ s)

theorem mem_ends (i j) (ij : (i,j) ∈ E) : i ∈ ends E ∧ j ∈ ends E := by
  induction E with
  | nil => contradiction
  | cons z L ih =>
    obtain ⟨l,r⟩ := z
    rcases List.mem_cons.mp ij with eq|h
    · cases eq; simp [ends]
    obtain ⟨a,b⟩ := ih h
    simp [ends,a,b]

private theorem extend {x y a : α} (nd : (ends ((x,y) :: E)).Nodup)
    (side : a = x ∨ a = y) (p : Selects E s) : Selects ((x,y) :: E) (a :: s) := by
  simp only [ends,List.nodup_cons,List.mem_cons,not_or] at nd
  obtain ⟨⟨ne,nx⟩,ny,_⟩ := nd
  have xs : x ∉ s := fun h => nx (p.1 h)
  have ys : y ∉ s := fun h => ny (p.1 h)
  constructor
  · intro j hj
    simp only [ends,List.mem_cons]
    rcases List.mem_cons.mp hj with rfl|e
    · rcases side with rfl|rfl <;> simp
    exact .inr (.inr (p.1 e))
  intro u v uv
  rcases List.mem_cons.mp uv with e|e
  · cases e
    rcases side with rfl|rfl <;> simp [ne,Ne.symm ne,xs,ys]
  obtain ⟨ue,ve⟩ := mem_ends u v e
  have fresh : a ∉ ends E := side.elim (fun h => h.symm ▸ nx) (fun h => h.symm ▸ ny)
  have ua : u ≠ a := fun e => fresh (e ▸ ue)
  have va : v ≠ a := fun e => fresh (e ▸ ve)
  simpa only [List.mem_cons,ua,va,false_or] using p.2 u v e

theorem positive (nd : (ends E).Nodup) (f : List α → Nat) (pos : 0 < pairSum E f) :
    ∃ s, Selects E s ∧ 0 < f s := by
  induction E generalizing f with
  | nil => exact ⟨[],⟨fun _ h => h,by simp⟩,pos⟩
  | cons a E ih =>
    obtain ⟨x,y⟩ := a
    have tail := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
    rw [pairSum] at pos
    by_cases left : 0 < pairSum E (fun s => f (x :: s))
    · obtain ⟨s,p,h⟩ := ih tail _ left
      exact ⟨_,extend nd (.inl rfl) p,h⟩
    have right : 0 < pairSum E (fun s => f (y :: s)) := by omega
    obtain ⟨s,p,h⟩ := ih tail _ right
    exact ⟨_,extend nd (.inr rfl) p,h⟩

private theorem add (E : List (α × α)) (f g : List α → Nat) :
    pairSum E (fun s => f s + g s) = pairSum E f + pairSum E g := by
  induction E generalizing f g with
  | nil => rfl
  | cons a E ih =>
    obtain ⟨x,y⟩ := a
    rw [pairSum,pairSum,pairSum,
      ih (fun s => f (x :: s)) (fun s => g (x :: s)),
      ih (fun s => f (y :: s)) (fun s => g (y :: s))]
    omega

noncomputable def blank (real : α → Prop) (E : List (α × α)) :=
  (E.filter fun p => decide (¬ real p.1 ∧ ¬ real p.2)).length

/-- Once the choices of real endpoints are fixed, only pairs with
two auxiliary endpoints can contribute a factor of two. -/
private theorem fixed (real : α → Prop) (nd : (ends E).Nodup)
    (f : List α → Nat) (unit : ∀ s, Selects E s → f s ≤ 1)
    (same : ∀ s t, Selects E s → Selects E t → 0 < f s → 0 < f t →
      ∀ x ∈ ends E, real x → (x ∈ s ↔ x ∈ t)) :
    pairSum E f ≤ 2^blank real E := by
  induction E generalizing f with
  | nil => exact unit [] ⟨fun _ h => h,by simp⟩
  | cons a E ih =>
    obtain ⟨x,y⟩ := a
    have tail := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
    have step (a) (ha : a = x ∨ a = y) :
        pairSum E (fun s => f (a :: s)) ≤ 2^blank real E := by
      apply ih tail _ (fun s p => unit _ (extend nd ha p))
      intro s t ps pt fs ft u ue ur
      have ua : u ≠ a := by
        intro eq
        subst u
        rcases ha with rfl|rfl <;> simp [ends,ue] at nd
      have := same _ _ (extend nd ha ps) (extend nd ha pt) fs ft u (by simp [ends,ue]) ur
      simpa [ua] using this
    have l := step x (.inl rfl)
    have r := step y (.inr rfl)
    rw [pairSum]
    by_cases none : ¬ real x ∧ ¬ real y
    · rw [show blank real ((x,y)::E) = blank real E + 1 by simp [blank,none.1,none.2],Nat.pow_succ]
      omega
    rw [show blank real ((x,y)::E) = blank real E by simp [blank,none]]
    by_cases px : 0 < pairSum E (fun s => f (x :: s))
    · by_cases py : 0 < pairSum E (fun s => f (y :: s))
      · obtain ⟨s,ps,fs⟩ := positive tail _ px
        obtain ⟨t,pt,ft⟩ := positive tail _ py
        have sx := extend nd (.inl rfl) ps
        have ty := extend nd (.inr rfl) pt
        have eq := same _ _ sx ty fs ft
        have left := sx.2 x y (List.mem_cons_self ..)
        have right := ty.2 x y (List.mem_cons_self ..)
        exact False.elim (none ⟨fun hx => right.mp ((eq x (by simp [ends]) hx).mp
          (List.mem_cons_self ..)) (List.mem_cons_self ..),
          fun hy => left.mp (List.mem_cons_self ..) ((eq y (by simp [ends]) hy).mpr
            (List.mem_cons_self ..))⟩)
      omega
    omega

noncomputable def copies (b : β) (L : List β) :=
  (L.filter fun c => decide (c = b)).length

/-- A code of length at most 2d in which any differing real choices can
be distinguished by a repeated symbol needs at most d binary questions.
Repeated copies are charged together when a symbol is queried. -/
theorem discriminate (real : α → Prop) (nd : (ends E).Nodup)
    (status : β → List α → Prop) (L : List β) (d : Nat) (len : L.length ≤ 2*d+1)
    (f : List α → Nat) (unit : ∀ s, Selects E s → f s ≤ 1)
    (decode : ∀ s t, Selects E s → Selects E t → 0 < f s → 0 < f t →
      (∀ b, 2 ≤ copies b L → (status b s ↔ status b t)) →
      ∀ x ∈ ends E, real x → (x ∈ s ↔ x ∈ t)) :
    pairSum E f ≤ 2^(blank real E + d) := by
  induction d generalizing L f with
  | zero =>
    apply fixed real nd f unit
    intro s t ps pt fs ft
    apply decode s t ps pt fs ft
    intro b many
    unfold copies at many
    have := List.length_filter_le (fun c => decide (c = b)) L
    omega
  | succ d ih =>
    by_cases exists' : ∃ b, 2 ≤ copies b L
    · obtain ⟨b,many⟩ := exists'
      let p := fun c => decide (c = b)
      let M := L.filter fun c => !p c
      have short : M.length ≤ 2*d+1 := by
        have part := (List.filter_append_perm p L).length_eq
        rw [List.length_append] at part
        change copies b L + M.length = L.length at part
        omega
      have recs (v : Prop) :
          pairSum E (fun s => if status b s ↔ v then f s else 0) ≤ 2^(blank real E + d) := by
        apply ih M short
        · intro s ps
          split
          · exact unit s ps
          exact Nat.zero_le _
        intro s t ps pt fs ft
        split at fs <;> try omega
        split at ft <;> try omega
        rename_i bs bt
        intro same
        apply decode s t ps pt fs ft
        intro a count
        by_cases eq : a = b
        · subst a
          exact bs.trans bt.symm
        apply same a
        have unchanged : copies a M = copies a L := by
          unfold copies M
          rw [List.filter_filter]
          congr 2
          funext c
          by_cases ca : c = a <;> simp [ca,p,eq]
        omega
      have l := recs True
      have r := recs False
      let piece := fun (v : Prop) s => if status b s ↔ v then f s else 0
      have splitSum := add E (piece True) (piece False)
      have eq : (fun s => piece True s + piece False s) = f := by
        funext s
        by_cases h : status b s <;> simp [piece,h]
      rw [eq] at splitSum
      rw [Nat.add_succ,Nat.pow_succ]
      rw [splitSum,Nat.mul_two]
      exact Nat.add_le_add l r
    have base := fixed real nd f unit (by
      intro s t ps pt fs ft
      exact decode s t ps pt fs ft (fun b m => False.elim (exists' ⟨b,m⟩)))
    rw [Nat.add_succ,Nat.pow_succ]
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show blank real E ≤ blank real E + d by omega)
    omega

end Spanning.Euler.Triple
