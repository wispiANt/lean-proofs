module

public import Std

@[expose] public section

/-! Normal play in Column-Row Impartial Merge. Rows are listed longest first.
Columns are numbered from zero at the left. -/
namespace Crim
abbrev Shape := List Nat
abbrev Word := List Bool
abbrev a := false
abbrev b := true

def width (p : Shape) := p.headD 0

def Partition : Shape → Prop
  | [] => True
  | n :: p => 0 < n ∧ width p ≤ n ∧ Partition p

inductive Row : Shape → Shape → Prop
  | first (n p) : Row (n :: p) p
  | later (n) {p q} : Row p q → Row (n :: p) (n :: q)

def put (n : Nat) (p : Shape) := if n = 0 then p else n :: p

def col (k : Nat) : Shape → Shape
  | [] => []
  | n :: p => put (if k < n then n-1 else n) (col k p)

def Move (p q : Shape) := Row p q ∨ ∃ k < width p, q = col k p

-- A measure that also works for malformed lists containing zero rows.
def size : Shape → Nat
  | [] => 0
  | n :: p => n + 1 + size p

theorem smaller {p q} (h : Move p q) : size q < size p := by
  have hput (m : Nat) (t : Shape) : size (put m t) ≤ m + 1 + size t := by
    unfold put
    split
    · exact Nat.le_add_left (size t) (m + 1)
    · exact Nat.le_refl _
  rcases h with h | ⟨k,h,rfl⟩
  · induction h with
    | first n p => exact Nat.lt_add_left_iff_pos.mpr (Nat.succ_pos n)
    | later n _ ih => exact Nat.add_lt_add_left ih (n + 1)
  · have hm (n : Nat) : (if k < n then n-1 else n) ≤ n := by
      split
      · exact Nat.sub_le n 1
      · exact Nat.le_refl n
    have le (s : Shape) : size (col k s) ≤ size s := by
      induction s with
      | nil => exact Nat.le_refl _
      | cons n s ih =>
        exact Nat.le_trans (hput _ _) (Nat.add_le_add (Nat.add_le_add_right (hm n) 1) ih)
    cases p with
    | nil => exact absurd h (Nat.not_lt_zero k)
    | cons n s =>
      change k < n at h
      have h1 : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le k) h)
      show size (put (if k < n then n-1 else n) (col k s)) < n + 1 + size s
      rw [if_pos h]
      calc size (put (n-1) (col k s)) ≤ n - 1 + 1 + size (col k s) := hput _ _
        _ = n + size (col k s) := by rw [h1]
        _ ≤ n + size s := Nat.add_le_add_left (le s) n
        _ < n + 1 + size s := Nat.add_lt_add_right (Nat.lt_succ_self n) _

def Losing (p : Shape) : Prop :=
  ∀ q, (h : Move p q) → ¬ Losing q
termination_by size p
decreasing_by exact smaller h

def cols (w : Word) := w.count b
def rows : Word → Shape
  | [] => []
  | false :: w => put (cols w) (rows w)
  | true :: w => rows w

@[simp] theorem ca (w) : cols (a :: w) = cols w := by simp [cols,a,b]
@[simp] theorem cb (w) : cols (b :: w) = cols w + 1 := by simp [cols]
@[simp] theorem cz : cols [] = 0 := rfl
@[simp] theorem capp (x y) : cols (x ++ y) = cols x + cols y := List.count_append
@[simp] theorem ra (w) : rows (a :: w) = put (cols w) (rows w) := rfl
@[simp] theorem rb (w) : rows (b :: w) = rows w := rfl

theorem info (w) : Partition (rows w) ∧ width (rows w) ≤ cols w := by
  induction w with
  | nil => exact ⟨trivial,Nat.le_refl _⟩
  | cons c w ih =>
    cases c
    · rw [ra, ca, put]
      split
      · exact ih
      · exact ⟨⟨by omega, ih.2, ih.1⟩,Nat.le_refl _⟩
    · rw [rb, cb]; exact ⟨ih.1, by omega⟩

def Live (w : Word) := ∃ t : Word, w = a :: t ++ [b]
def Valid (w : Word) := w = [] ∨ Live w

theorem wide {w} (h : Live w) : width (rows w) = cols w := by
  obtain ⟨t,rfl⟩ := h
  simp [put,width]

theorem col_eq {k w} (h : cols w ≤ k) : col k (rows w) = rows w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases c
    · rw [ca] at h
      rw [ra,put]; split
      · exact ih h
      · simp [col, Nat.not_lt.mpr h, ih h, put, *]
    · rw [cb] at h; rw [rb]; exact ih (by omega)

theorem eraseB (x y : Word) :
    col (cols y) (rows (x ++ b :: y)) = rows (x ++ y) := by
  induction x with
  | nil => rw [List.nil_append,rb,List.nil_append]; exact col_eq (Nat.le_refl _)
  | cons c x ih =>
    cases c
    · simp only [List.cons_append, ra, capp, cb]
      rw [put, if_neg (by omega), col, if_pos (by omega), ih,
        show cols x + (cols y + 1) - 1 = cols x + cols y by omega]
    · exact ih

theorem findB {k w} (h : k < cols w) :
    ∃ x y, w = x ++ b :: y ∧ cols y = k := by
  induction w with
  | nil => simp at h
  | cons c w ih =>
    by_cases e : k < cols w
    · obtain ⟨x,y,rfl,hk⟩ := ih e
      exact ⟨c::x,y,rfl,hk⟩
    cases c
    · rw [ca] at h; contradiction
    · rw [cb] at h; exact ⟨[],w,rfl,by omega⟩

theorem findA {w q} (h : Row (rows w) q) :
    ∃ x y, w = x ++ a :: y ∧ q = rows (x ++ y) := by
  induction w generalizing q with
  | nil => cases h
  | cons c w ih =>
    cases c
    · rw [ra,put] at h
      split at h
      · obtain ⟨x,y,rfl,rfl⟩ := ih h
        exact ⟨a::x,y,rfl,by simp [put] at *; simp_all⟩
      · cases h with
        | first => exact ⟨[],w,rfl,rfl⟩
        | later _ r =>
          obtain ⟨x,y,rfl,rfl⟩ := ih r
          exact ⟨a::x,y,rfl,by simp [put] at *; simp_all⟩
    · obtain ⟨x,y,rfl,rfl⟩ := ih h
      exact ⟨b::x,y,rfl,rfl⟩

theorem eraseA (x y : Word) (h : 0 < cols y) :
    Row (rows (x ++ a :: y)) (rows (x ++ y)) := by
  induction x with
  | nil => rw [List.nil_append,ra,put,if_neg (by omega)]; exact .first _ _
  | cons c x ih =>
    cases c
    · simp only [List.cons_append,ra,capp,ca,put,if_neg (show cols x + cols y ≠ 0 by omega)]
      exact .later _ ih
    · exact ih

def Cut (w v : Word) := ∃ x c y, w = x ++ c :: y ∧ v = x ++ y

theorem moves {w q} (h : Live w) :
    Move (rows w) q ↔ ∃ v, Cut w v ∧ rows v = q := by
  constructor
  · rintro (m | ⟨k,hk,rfl⟩)
    · obtain ⟨x,y,e,rfl⟩ := findA m
      exact ⟨_,⟨x,a,y,e,rfl⟩,rfl⟩
    · rw [wide h] at hk
      obtain ⟨x,y,rfl,rfl⟩ := findB hk
      exact ⟨_,⟨x,b,y,rfl,rfl⟩,(eraseB x y).symm⟩
  · rintro ⟨_,⟨x,c,y,rfl,rfl⟩,rfl⟩
    cases c
    · left; apply eraseA
      obtain ⟨t,e⟩ := h
      have z := congrArg List.reverse e
      cases hy : y.reverse with
      | nil => simp [List.reverse_append,hy,a,b] at z
      | cons c l =>
        simp [List.reverse_append,hy] at z
        rw [cols, ← List.count_reverse, hy, z.1]; simp
    · right
      exact ⟨cols y, by rw [wide h,capp,cb]; omega, (eraseB x y).symm⟩

def P (w) := Losing (rows w)
@[simp] theorem empty : P [] := by
  change Losing []
  rw [Losing]
  rintro q (m|⟨k,h,_⟩)
  · cases m
  · simp [width] at h

theorem play {w} (h : Live w) : P w ↔ ∀ v, Cut w v → ¬ P v := by
  unfold P
  rw [Losing]
  constructor
  · exact fun f v c => f _ ((moves h).2 ⟨v,c,rfl⟩)
  · intro f q m
    obtain ⟨v,c,rfl⟩ := (moves h).1 m
    exact f v c

abbrev B (i : Nat) := List.replicate i b
abbrev A (j : Nat) := List.replicate j a
def F (i) := a :: B i
def G (j) := A j ++ [b]
def box (i : Nat) (u : Word) (j : Nat) := F i ++ u ++ G j

@[simp] theorem lenF (i) : (F i).length = i+1 := by simp [F,B]
@[simp] theorem lenG (j) : (G j).length = j+1 := by simp [G,A]
@[simp] theorem lenBox (i u j) : (box i u j).length = i+1+u.length+(j+1) := by simp [box,Nat.add_assoc]
theorem liveBox (i u j) : Live (box i u j) :=
  ⟨B i ++ u ++ A j,by simp [box,F,G]⟩

theorem trimL (i w) : rows (B i ++ w) = rows w := by
  induction i with
  | zero => rfl
  | succ i ih => rw [B,List.replicate_succ,List.cons_append,rb]; exact ih
theorem trimR (w j) : rows (w ++ A j) = rows w := by
  have z : cols (A j) = 0 := by simp [cols,A,a,b,List.count_replicate]
  induction w with
  | nil =>
    simp only [List.nil_append]
    clear z
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [A,List.replicate_succ,ra,put,if_pos (by simp [cols,a,b,List.count_replicate])]
      exact ih
  | cons c w ih =>
    cases c <;> simp only [List.cons_append,ra,rb,capp,z,Nat.add_zero,ih]

theorem trim (i u j) : P (B i ++ u ++ A j) ↔ P u := by
  simp only [P, trimR, trimL]

theorem splitLeft (w : Word) :
    ∃ i, w = B i ∨ ∃ t, w = B i ++ a :: t := by
  induction w with
  | nil => exact ⟨0,.inl rfl⟩
  | cons c w ih =>
    cases c
    · exact ⟨0,.inr ⟨w,rfl⟩⟩
    obtain ⟨i,rfl|⟨t,rfl⟩⟩ := ih
    · exact ⟨i+1,.inl List.replicate_succ.symm⟩
    · exact ⟨i+1,.inr ⟨t,by simp [B,List.replicate_succ]⟩⟩

theorem splitRight (w : Word) :
    ∃ j, w = A j ∨ ∃ t, w = t ++ [b] ++ A j := by
  induction w with
  | nil => exact ⟨0,.inl rfl⟩
  | cons c w ih =>
    obtain ⟨j,rfl|⟨t,rfl⟩⟩ := ih
    · cases c
      · exact ⟨j+1,.inl List.replicate_succ.symm⟩
      · exact ⟨j,.inr ⟨[],rfl⟩⟩
    · exact ⟨j,.inr ⟨c::t,rfl⟩⟩

theorem leftLive {i u} (h : Valid u) (p : 0 < i ∨ Live u) : Live (F i ++ u) := by
  rcases h with rfl|⟨t,rfl⟩
  · cases i with
    | zero => simp [Live] at p
    | succ i => exact ⟨B i,by simp [F,B,List.replicate_succ']⟩
  · exact ⟨B i ++ a::t,by simp [F]⟩

theorem rightLive {j u} (h : Valid u) (p : 0 < j ∨ Live u) : Live (u ++ G j) := by
  rcases h with rfl|⟨t,rfl⟩
  · cases j with
    | zero => simp [Live] at p
    | succ j => exact ⟨A j,by simp [G,A,List.replicate_succ]⟩
  · exact ⟨t ++ [b] ++ A j,by simp [G]⟩

/-! Executable peeling. Separate leading columns and trailing rows in a
single right fold. The middle is itself canonical (possibly empty). -/
def strip : Word → Nat × Word × Nat
  | [] => (0,[],0)
  | c :: w =>
    let (i,u,j) := strip w
    if c then (i+1,u,j)
    else if i = 0 ∧ u = [] then (0,[],j+1)
    else (0,a :: (B i ++ u),j)

theorem stripped (w : Word) :
    ∀ i u j, strip w = (i,u,j) → Valid u ∧ w = B i ++ u ++ A j := by
  induction w with
  | nil => simp [strip,Valid,B,A]
  | cons c w ih =>
    obtain ⟨i,u,j,z⟩ : ∃ i u j, strip w = (i,u,j) := ⟨_,_,_,rfl⟩
    obtain ⟨v,e⟩ := ih i u j z
    cases c
    · by_cases h : i = 0 ∧ u = []
      · obtain ⟨rfl,rfl⟩ := h
        simp only [strip,z, Bool.false_eq_true, ↓reduceIte, true_and]
        rintro k t m eq
        cases eq
        exact ⟨.inl rfl,by rw [e]; simp [A,B,List.replicate_succ,a]⟩
      · have l : Live (F i ++ u) := leftLive v (by
          rcases v with rfl|l
          · exact .inl (by simp at h; omega)
          · exact .inr l)
        simp only [strip,z,Bool.false_eq_true,↓reduceIte,h]
        rintro k t m eq
        cases eq
        exact ⟨.inr l,by rw [e]; simp [B]⟩
    · simp only [strip,z,↓reduceIte]
      rintro k t m eq
      cases eq
      exact ⟨v,by rw [e]; simp [B,b,List.replicate_succ]⟩

theorem normalize (w : Word) : ∃ i u j, Valid u ∧ w = B i ++ u ++ A j := by
  obtain ⟨i,u,j,z⟩ : ∃ i u j, strip w = (i,u,j) := ⟨_,_,_,rfl⟩
  exact ⟨i,u,j,stripped w i u j z⟩

theorem decomp {w} (h : Live w) : ∃ i u j, Valid u ∧ w = box i u j := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨i,u,j,v,rfl⟩ := normalize t
  exact ⟨i,u,j,v,by simp [box,F,G]⟩

theorem ends {w} (h : Live w) :
    ∃ x y, w = a :: x ∧ w = y ++ [b] := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨_,_,rfl,rfl⟩

theorem interior {w x c y} (h : Live w) (e : w = x ++ c :: y)
    (hx : x ≠ []) (hy : y ≠ []) : Live (x ++ y) := by
  obtain ⟨s,t,l,r⟩ := ends h
  cases x with
  | nil => contradiction
  | cons d x =>
    rw [e] at l r
    have hd : d = a := (List.cons.inj l).1
    subst d
    cases z : y.reverse with
    | nil => simp at z; contradiction
    | cons f u =>
      have hf := congrArg List.reverse r
      simp [List.reverse_append,z] at hf
      rw [List.reverse_eq_iff.mp z, List.reverse_cons,hf.1]
      exact ⟨x ++ u.reverse,by simp⟩

theorem leftSplit {v} (h : Live v) : ∃ i u, Valid u ∧ v = F i ++ u ∧ (0 < i ∨ Live u) := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨i,rfl|⟨s,rfl⟩⟩ := splitLeft t
  · exact ⟨i+1,[],.inl rfl,by simp [F,B,List.replicate_succ'],.inl (by omega)⟩
  · have l : Live (a::s ++ [b]) := ⟨s,rfl⟩
    exact ⟨i,_,.inr l,by simp [F],.inr l⟩

theorem rightSplit {v} (h : Live v) : ∃ j u, Valid u ∧ v = u ++ G j ∧ (0 < j ∨ Live u) := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨j,rfl|⟨s,rfl⟩⟩ := splitRight t
  · exact ⟨j+1,[],.inl rfl,by simp [G,A,List.replicate_succ],.inl (by omega)⟩
  · have l : Live (a::s ++ [b]) := ⟨s,rfl⟩
    exact ⟨j,_,.inr l,by simp [G],.inr l⟩

theorem firstMove {i v} (h : Live (F i ++ v)) (p : P (F i ++ v)) : ¬ P v := by
  have z := (play h).mp p _ ⟨[],a,B i ++ v,rfl,rfl⟩
  simpa only [List.nil_append,P,trimL] using z

theorem lastMove {j v} (h : Live (v ++ G j)) (p : P (v ++ G j)) : ¬ P v := by
  have z := (play h).mp p _ ⟨v ++ A j,b,[],by simp [G],rfl⟩
  simpa only [List.append_nil,P,trimR] using z

/-- The simultaneous induction invariant. The left and right rules
quantify over every valid factorization, including a peel to empty.
The parameters count the letters *after* the initial a or *before*
the final b, so odd parameters correspond to even blocks. -/
structure Rules (w : Word) : Prop where
  even : P w → w.length % 2 = 0
  left : ∀ i v, Valid v → w = F i ++ v → w.length % 2 = 0 → i % 2 = 1 → (P w ↔ ¬ P v)
  right : ∀ j v, Valid v → w = v ++ G j → w.length % 2 = 0 → j % 2 = 1 → (P w ↔ ¬ P v)

def Below (n : Nat) := ∀ w : Word, w.length < n → Valid w → Rules w

-- In an even word an interior cut leaves a live odd word.
theorem endpoints {i u j n} (ih : Below n) (lt : (box i u j).length ≤ n)
    (e : (box i u j).length % 2 = 0) :
    P (box i u j) ↔ ¬ P (u ++ G j) ∧ ¬ P (F i ++ u) := by
  constructor
  · intro p
    have l := liveBox i u j
    unfold box at l p
    exact ⟨firstMove (by rw [← List.append_assoc]; exact l) (by rw [← List.append_assoc]; exact p),
      lastMove l p⟩
  · rintro ⟨l,r⟩
    apply (play (liveBox i u j)).2
    rintro _ ⟨x,c,y,h,rfl⟩ p
    by_cases hx : x = []
    · subst x
      simp [box,F] at h
      rw [List.nil_append, ← h.2] at p
      exact l (by simpa only [P,trimL] using p)
    by_cases hy : y = []
    · subst y
      have z : (F i ++ u ++ A j) ++ [b] = x ++ [c] := by simpa [box,G] using h
      have eq := List.append_inj_left z (by have := congrArg List.length z; simp at this; simp [A]; omega)
      rw [List.append_nil, ← eq] at p
      exact r (by simpa only [P,trimR] using p)
    have v := interior (liveBox i u j) h hx hy
    rw [h] at lt e
    simp only [List.length_append,List.length_cons] at lt e
    have := (ih _ (by simp; omega) (.inr v)).even p
    simp only [List.length_append] at this
    omega

-- If both peels are available, both options flip the same middle.
theorem flips {i u j n} (ih : Below n) (lt : (box i u j).length ≤ n)
    (e : (box i u j).length % 2 = 0) (v : Valid u)
    (l : 0 < i ∨ Live u) (r : 0 < j ∨ Live u) :
    (i % 2 = 1 → (P (box i u j) ↔ ¬ P (u ++ G j))) ∧
    (j % 2 = 1 → (P (box i u j) ↔ ¬ P (F i ++ u))) := by
  rw [endpoints ih lt e]
  rw [lenBox] at lt e
  have hl := ih _ (by simp; omega) (.inr (leftLive v l))
  have hr := ih _ (by simp; omega) (.inr (rightLive v r))
  by_cases hi : i % 2 = 1
  · by_cases hj : j % 2 = 1
    · rw [hl.left i u v rfl (by simp; omega) hi, hr.right j u v rfl (by simp; omega) hj]
      simp
    · have z : ¬ P (F i ++ u) := by
        intro p; have := hl.even p; simp at this; omega
      simp [z,hj]
  · have z : ¬ P (u ++ G j) := by
      intro p; have := hr.even p; simp at this; omega
    simp [z,hi]

theorem blocked {i u j n} (ih : Below n) (lt : (box i u j).length ≤ n)
    (e : (box i u j).length % 2 = 0) (v : Valid u)
    (l : 0 < i ∨ Live u) (r : 0 < j ∨ Live u)
    (hi : i % 2 = 0) (hj : j % 2 = 0) : P (box i u j) := by
  rw [endpoints ih lt e]
  rw [lenBox] at lt e
  constructor
  · intro p
    have := (ih _ (by simp; omega) (.inr (rightLive v r))).even p
    simp at this; omega
  · intro p
    have := (ih _ (by simp; omega) (.inr (leftLive v l))).even p
    simp at this; omega

theorem paired {i u j n} (ih : Below n) (lt : (box i u j).length ≤ n)
    (e : (box i u j).length % 2 = 0) (v : Valid u)
    (hi : i % 2 = 1) (hj : j % 2 = 1) : P (box i u j) ↔ P u := by
  have r : 0 < j ∨ Live u := .inl (by omega)
  rw [(flips ih lt e v (.inl (by omega)) r).1 hi]
  rw [lenBox] at lt e
  have hr := ih _ (by simp; omega) (.inr (rightLive v r))
  rw [hr.right j u v rfl (by simp; omega) hj, Classical.not_not]

theorem cutF (i u j) : Cut (box (i+1) u j) (box i u j) :=
  ⟨[a],b,B i ++ u ++ G j,by simp [box,F,B,List.replicate_succ],by simp [box,F]⟩

theorem cutG (i u j) : Cut (box i u (j+1)) (box i u j) :=
  ⟨F i ++ u,a,G j,by simp [box,G,A,List.replicate_succ],rfl⟩

theorem cutInner {u v} (i j) (h : Cut u v) : Cut (box i u j) (box i v j) := by
  obtain ⟨x,c,y,rfl,rfl⟩ := h
  exact ⟨F i ++ x,c,y ++ G j,by simp [box],by simp [box]⟩

theorem oddBox {i u j n} (ih : Below n) (lt : (box i u j).length ≤ n)
    (odd : (box i u j).length % 2 ≠ 0) (v : Valid u) : ¬ P (box i u j) := by
  intro p
  have win := (play (liveBox i u j)).1 p
  rw [lenBox] at lt odd
  have l : 0 < i ∨ Live u := by
    rcases v with rfl|h
    · cases i with
      | zero =>
        have z := lastMove (j := j) (v := F 0 ++ []) (liveBox 0 [] j) p
        exact False.elim (z (by change Losing []; exact empty))
      | succ => exact .inl (by omega)
    · exact .inr h
  have r : 0 < j ∨ Live u := by
    rcases v with rfl|h
    · cases j with
      | zero =>
        have z := firstMove (i := i) (v := [] ++ G 0)
          (by rw [← List.append_assoc]; exact liveBox i [] 0)
          (by rw [← List.append_assoc]; exact p)
        exact False.elim (z (by change Losing []; exact empty))
      | succ => exact .inl (by omega)
    · exact .inr h
  by_cases hi : i % 2 = 0
  · by_cases hj : j % 2 = 0
    · -- Both odd blocks. Any interior letter of the odd middle works.
      rcases v with rfl|⟨t,rfl⟩
      · simp at odd; omega
      cases t with
      | nil => simp at odd; omega
      | cons c t =>
        have h : Live (a::t ++ [b]) := ⟨t,rfl⟩
        apply win _ (cutInner i j (v := a::t ++ [b]) ⟨[a],c,t ++ [b],rfl,rfl⟩)
        simp only [List.length_append,List.length_cons,List.length_nil] at lt odd
        exact blocked ih (by simp; omega) (by simp; omega) (.inr h) (.inr h) (.inr h) hi hj
    · rcases v with rfl|h
      · have ip : 0 < i := l.resolve_right (by simp [Live])
        cases i with
        | zero => omega
        | succ k =>
          apply win _ (cutF k [] j)
          simp only [List.length_nil] at lt odd
          exact (paired ih (by simp; omega) (by simp; omega) (.inl rfl)
            (by omega) (by omega)).2 empty
      · cases j with
        | zero => omega
        | succ k =>
          apply win _ (cutG i u k)
          exact blocked ih (by simp; omega) (by simp; omega) (.inr h)
            (.inr h) (.inr h) hi (by omega)
  · by_cases hj : j % 2 = 0
    · rcases v with rfl|h
      · have jp : 0 < j := r.resolve_right (by simp [Live])
        cases j with
        | zero => omega
        | succ k =>
          apply win _ (cutG i [] k)
          simp only [List.length_nil] at lt odd
          exact (paired ih (by simp; omega) (by simp; omega) (.inl rfl)
            (by omega) (by omega)).2 empty
      · cases i with
        | zero => omega
        | succ k =>
          apply win _ (cutF k u j)
          exact blocked ih (by simp; omega) (by simp; omega) (.inr h)
            (.inr h) (.inr h) (by omega) hj
    · -- Lift a winning move of the middle, absorbing the discarded letters.
      have hu : Live u := v.resolve_left (by intro z; rw [z] at odd; simp at odd; omega)
      have lose : ¬ P u := fun q => by have := (ih u (by omega) v).even q; omega
      rw [play hu] at lose
      obtain ⟨w,cw⟩ := Classical.not_forall.mp lose
      have c : Cut u w := Classical.byContradiction fun z => cw fun h => False.elim (z h)
      have pw : P w := Classical.byContradiction fun z => cw fun _ => z
      have sz : w.length + 1 = u.length := by
        obtain ⟨x,d,y,rfl,rfl⟩ := c
        simp; omega
      apply win _ (cutInner i j c)
      obtain ⟨s,t,d,vt,rfl⟩ := normalize w
      rw [trim] at pw
      simp only [List.length_append,B,A,List.length_replicate] at sz
      have et := (ih t (by omega) vt).even pw
      have eq : box i (B s ++ t ++ A d) j = box (i+s) t (d+j) := by
        simp [box,F,G,A,B,← List.replicate_append_replicate]
      rw [eq]
      by_cases hs : (i+s) % 2 = 0
      · exact blocked ih (by simp; omega) (by simp; omega) vt
          (.inl (by omega)) (.inl (by omega)) hs (by omega)
      · exact (paired ih (by simp; omega) (by simp; omega) vt
          (by omega) (by omega)).2 pw

theorem classification (w : Word) (h : Valid w) : Rules w := by
  suffices ∀ n, Below n from this (w.length+1) w (by omega) h
  intro n
  induction n with
  | zero => intro x lt; omega
  | succ n ih =>
    intro x lt v
    have le : x.length ≤ n := by omega
    constructor
    · intro p
      rcases v with rfl|h
      · rfl
      obtain ⟨i,u,j,vu,rfl⟩ := decomp h
      exact Classical.byContradiction fun z => oddBox ih le z vu p
    · rintro i y (rfl|hy) rfl e hi
      · have l := leftLive (u := []) (.inl rfl) (i := i) (.inl (by omega))
        exact ⟨firstMove l,fun z => False.elim (z empty)⟩
      obtain ⟨j,u,vu,rfl,r⟩ := rightSplit hy
      rw [← List.append_assoc] at le e ⊢
      exact (flips ih le e vu (.inl (by omega)) r).1 hi
    · rintro j y (rfl|hy) rfl e hj
      · have r := rightLive (u := []) (.inl rfl) (j := j) (.inl (by omega))
        exact ⟨lastMove r,fun z => False.elim (z empty)⟩
      obtain ⟨i,u,vu,rfl,l⟩ := leftSplit hy
      exact (flips ih le e vu l (.inl (by omega))).2 hj

theorem allBelow (n) : Below n := fun w _ => classification w

theorem blocked_even {i u j} (e : (box i u j).length % 2 = 0) (v : Valid u)
    (l : 0 < i ∨ Live u) (r : 0 < j ∨ Live u)
    (hi : i % 2 = 0) (hj : j % 2 = 0) : P (box i u j) :=
  blocked (allBelow _) (Nat.le_refl _) e v l r hi hj

def boundary : Shape → Word
  | [] => []
  | n :: p => F (n - width p) ++ boundary p

theorem encode {p} (h : Partition p) :
    Valid (boundary p) ∧ rows (boundary p) = p ∧ cols (boundary p) = width p := by
  induction p with
  | nil => exact ⟨.inl rfl,rfl,rfl⟩
  | cons n p ih =>
    rw [Partition] at h
    obtain ⟨v,r,c⟩ := ih h.2.2
    have z : cols (B (n - width p) ++ boundary p) = n := by
      rw [capp,c]
      simp [B,cols]; omega
    rw [boundary]
    refine ⟨.inr (leftLive v ?_),?_,?_⟩
    · rcases v with t|l
      · rw [t,cz] at c; exact .inl (by omega)
      · exact .inr l
    · rw [F,List.cons_append,ra,z,put,if_neg (by omega),trimL,r]
    · rw [F,List.cons_append,ca,z]; rfl

theorem length_boundary {p} (h : Partition p) :
    (boundary p).length = width p + p.length := by
  induction p with
  | nil => rfl
  | cons n p ih =>
    rw [Partition] at h
    rw [boundary,List.length_append,lenF,ih h.2.2,List.length_cons]
    change _ = n + _
    omega

def dyson (p : Shape) : Int := (width p : Int) - p.length

theorem conjecture_one {p} (h : Partition p) (loss : Losing p) : 2 ∣ dyson p := by
  obtain ⟨v,r,_⟩ := encode h
  have z := (classification _ v).even (by unfold P; rw [r]; exact loss)
  rw [length_boundary h] at z
  unfold dyson
  omega

theorem decode {w} (h : Valid w) : boundary (rows w) = w := by
  induction w using WellFounded.induction (measure (fun s : Word => s.length)).wf with
  | h w ih =>
    rcases h with rfl|l
    · rfl
    obtain ⟨i,u,v,rfl,p⟩ := leftSplit l
    have z : width (rows u) = cols u := by
      rcases v with rfl|t
      · rfl
      · exact wide t
    have pos : 0 < i + cols u := by
      rcases p with h|⟨t,rfl⟩
      · omega
      · simp; omega
    have recu := ih u (by change u.length < (F i ++ u).length; simp) v
    have ci : cols (B i) = i := by simp [B,cols]
    rw [F,List.cons_append,ra,capp,ci,put,if_neg (by omega),trimL,boundary,z,recu,
      Nat.add_sub_cancel]
    rfl

theorem partition_moves {p q} (h : Partition p) :
    Move p q ↔ ∃ w, Cut (boundary p) w ∧ rows w = q := by
  obtain ⟨v,r,_⟩ := encode h
  rcases v with z|l
  · rw [z] at r ⊢
    subst p
    constructor
    · rintro (m|⟨k,h,_⟩)
      · cases m
      · simp [width,rows] at h
    · rintro ⟨_,⟨x,c,y,e,_⟩,_⟩; simp at e
  · rw [← moves l,r]

theorem closed {p q} (h : Partition p) (m : Move p q) : Partition q := by
  obtain ⟨w,_,rfl⟩ := (partition_moves h).1 m
  exact (info w).1

def canonical (w : Word) := (strip w).2.1

theorem canonical_spec (w) : Valid (canonical w) ∧ rows (canonical w) = rows w := by
  obtain ⟨i,u,j,z⟩ : ∃ i u j, strip w = (i,u,j) := ⟨_,_,_,rfl⟩
  obtain ⟨v,e⟩ := stripped w i u j z
  unfold canonical
  rw [z]
  exact ⟨v,by rw [e,trimR,trimL]⟩

/-- The move graph on partitions is exactly single-letter deletion
followed by trimming on canonical words. -/
theorem boundary_moves {p q} (hp : Partition p) (hq : Partition q) :
    Move p q ↔ ∃ w, Cut (boundary p) w ∧ canonical w = boundary q := by
  rw [partition_moves hp]
  constructor
  · rintro ⟨w,c,rfl⟩
    obtain ⟨v,e⟩ := canonical_spec w
    exact ⟨w,c,by rw [← e,decode v]⟩
  · rintro ⟨w,c,e⟩
    exact ⟨w,c,by rw [← (canonical_spec w).2,e,(encode hq).2.1]⟩

def step (f : Word → Bool) (i : Nat) (u : Word) (j : Nat) : Bool :=
  if u = [] ∧ (i = 0 ∨ j = 0) then false
  else if i % 2 = 1 then !(f (u ++ G j))
  else if j % 2 = 1 then !(f (F i ++ u))
  else true

def scan : Nat → Word → Bool
  | 0, w => w.isEmpty
  | _+1, [] => true
  | n+1, _ :: w =>
    if w.length % 2 = 0 then false
    else
      let (i,u,j) := strip w.dropLast
      step (scan n) i u j

def isLosing (p : Shape) : Bool :=
  let w := boundary p
  scan w.length w

theorem step_correct {n i u j}
    (ih : ∀ w : Word, Valid w → w.length ≤ n → (scan n w = true ↔ P w))
    (v : Valid u) (e : (box i u j).length % 2 = 0) (lt : (box i u j).length ≤ n+1) :
    step (scan n) i u j = true ↔ P (box i u j) := by
  unfold step
  split
  · next single =>
      simp only [Bool.false_eq_true,false_iff]
      rcases single with ⟨rfl,rfl|rfl⟩
      · exact fun p => lastMove (v := F 0 ++ []) (j := j) (liveBox 0 [] j) p empty
      · intro p
        exact firstMove (i := i) (v := [] ++ G 0)
          (by rw [← List.append_assoc]; exact liveBox i [] 0)
          (by rw [← List.append_assoc]; exact p) empty
  · next regular =>
      have l : 0 < i ∨ Live u := by
        rcases v with rfl|h
        · exact .inl (by simp at regular; omega)
        · exact .inr h
      have r : 0 < j ∨ Live u := by
        rcases v with rfl|h
        · exact .inl (by simp at regular; omega)
        · exact .inr h
      have f := flips (allBelow _) lt e v l r
      rw [lenBox] at lt
      split
      · next hi =>
          rw [f.1 hi, ← ih _ (.inr (rightLive v r)) (by simp; omega)]
          simp
      · next hi =>
          split
          · next hj =>
              rw [f.2 hj, ← ih _ (.inr (leftLive v l)) (by simp; omega)]
              simp
          · next hj =>
              exact iff_of_true rfl (blocked_even e v l r (by omega) (by omega))

theorem scan_correct (n) (w : Word) (v : Valid w) (lt : w.length ≤ n) :
    scan n w = true ↔ P w := by
  induction n generalizing w with
  | zero =>
    have z : w = [] := by simpa using lt
    subst w; simp [scan]
  | succ n ih =>
    rcases v with rfl|⟨t,rfl⟩
    · simp [scan]
    rw [List.cons_append,scan]
    split
    · next odd =>
        simp only [Bool.false_eq_true,false_iff]
        intro p
        have h := (classification _ (.inr ⟨t,rfl⟩ : Valid (a :: t ++ [b]))).even p
        simp at odd h; omega
    · next even =>
        rw [show (t ++ [b]).dropLast = t by simp]
        obtain ⟨i,u,j,z⟩ : ∃ i u j, strip t = (i,u,j) := ⟨_,_,_,rfl⟩
        rw [z]
        obtain ⟨vu,eq⟩ := stripped t i u j z
        have h : a :: (t ++ [b]) = box i u j := by rw [eq]; simp [box,F,G]
        rw [h]
        apply step_correct ih vu
        · rw [← h]; simp at even ⊢; omega
        · rw [← h]; exact lt

/-- Complete normal-play classification for ordinary partitions. -/
theorem isLosing_iff {p} (h : Partition p) : isLosing p = true ↔ Losing p := by
  obtain ⟨v,r,_⟩ := encode h
  unfold isLosing
  rw [scan_correct _ _ v (Nat.le_refl _),P,r]

end Crim
