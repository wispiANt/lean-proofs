module

public import Erdos838.Sweep

/-!
The three-repetition test and the chronological decomposition. A pattern is a finite Boolean table when
the name type is finite. The same test also applies to slope order.
-/

@[expose] public section
namespace EH25.SweepOrder
abbrev Event (A : Type) := Nat × A
abbrev Pattern (A : Type) := Ordering → A → A → Bool
variable {A : Type}

abbrev rel (t : Pattern A) (x y : Event A) : Prop :=
  t (compare x.1 y.1) x.2 y.2 = true

/-- The required edges are a second pattern. This allows constraints
both within one repetition (ancestry) and across all repetitions (stage). -/
structure Valid (t req : Pattern A) (n : Nat) : Prop where
  irrefl : ∀ x : Event A, x.1 < n → ¬rel t x x
  total : ∀ x y : Event A, x.1 < n → y.1 < n → x = y ∨ rel t x y ∨ rel t y x
  trans : ∀ x y z : Event A, x.1 < n → y.1 < n → z.1 < n →
    rel t x y → rel t y z → rel t x z
  force : ∀ x y : Event A, x.1 < n → y.1 < n → rel req x y → rel t x y

def localCheck [DecidableEq A] (t req : Pattern A) (x y z : Event A) : Bool :=
  decide (¬rel t x x ∧ (x = y ∨ rel t x y ∨ rel t y x) ∧
    (rel t x y → rel t y z → rel t x z) ∧ (rel req x y → rel t x y))

def events (l : List A) (n : Nat) : List (Event A) :=
  (List.range n).flatMap fun i => l.map (fun a => (i,a))

theorem mem_events (l : List A) (full : ∀ a, a ∈ l) (n : Nat) (x : Event A) :
    x ∈ events l n ↔ x.1 < n := by
  rcases x with ⟨i,a⟩
  simp [events, full]

def check [DecidableEq A] (l : List A) (t req : Pattern A) : Bool :=
  let e := events l 3
  e.all fun x => e.all fun y => e.all fun z => localCheck t req x y z

theorem check_iff [DecidableEq A] (l : List A) (full : ∀ a, a ∈ l) (t req : Pattern A) :
    check l t req = true ↔ Valid t req 3 := by
  simp only [check, List.all_eq_true, mem_events l full, localCheck, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨fun x hx => (h x hx x hx x hx).1,
      fun x y hx hy => (h x hx y hy x hx).2.1,
      fun x y z hx hy hz => (h x hx y hy z hz).2.2.1,
      fun x y hx hy => (h x hx y hy x hx).2.2.2⟩
  · intro h x hx y hy z hz
    exact ⟨h.irrefl x hx, h.total x y hx hy, h.trans x y z hx hy hz, h.force x y hx hy⟩

theorem count_strict {p q : A → Bool} {l : List A} (sub : ∀ a, p a → q a)
    {x : A} (mem : x ∈ l) (hx : ¬p x) (hy : q x) : l.countP p < l.countP q := by
  obtain ⟨l₁,l₂,rfl⟩ := List.append_of_mem mem
  have h (w : List A) : w.countP p ≤ w.countP q := List.countP_mono_left (fun a _ => sub a)
  simp only [List.countP_append, List.countP_cons, if_neg hx, if_pos hy]
  have := h l₁
  have := h l₂
  omega

theorem count_bound {p : A → Bool} {l : List A} {x : A} (mem : x ∈ l)
    (hx : ¬p x) : l.countP p < l.length :=
  Nat.lt_of_le_of_ne List.countP_le_length fun eq => hx (List.countP_eq_length.mp eq x mem)

private theorem triple (i j k : Nat) :
    ∃ a b c : Nat, a < 3 ∧ b < 3 ∧ c < 3 ∧
      compare a b = compare i j ∧ compare b c = compare j k ∧
      compare a c = compare i k := by
  let l := [i,j,k]
  let p := fun x y : Nat => decide (y < x)
  let f := fun x => l.countP (p x)
  have bound (x) (hx : x ∈ l) : f x < 3 :=
    count_bound (p := p x) hx (by simp [p])
  have inc (x y) (hx : x ∈ l) (hlt : x < y) : f x < f y := by
    apply count_strict _ hx (by simp [p]) (by simpa [p] using hlt)
    exact fun _ h => decide_eq_true (Nat.lt_trans (of_decide_eq_true h) hlt)
  have cmp (x y) (hx : x ∈ l) (hy : y ∈ l) : compare (f x) (f y) = compare x y := by
    rcases Nat.lt_trichotomy x y with e | rfl | e
    · rw [Nat.compare_eq_lt.mpr e, Nat.compare_eq_lt.mpr (inc x y hx e)]
    · simp
    · rw [Nat.compare_eq_gt.mpr e, Nat.compare_eq_gt.mpr (inc y x hy e)]
  have hi : i ∈ l := by simp [l]
  have hj : j ∈ l := by simp [l]
  have hk : k ∈ l := by simp [l]
  exact ⟨_,_,_,bound i hi,bound j hj,bound k hk,cmp i j hi hj,cmp j k hj hk,cmp i k hi hk⟩

theorem valid_iff (t req : Pattern A) : Valid t req 3 ↔ ∀ n, Valid t req n := by
  refine ⟨fun h n => ?_, fun h => h 3⟩
  constructor
  · rintro ⟨i,a⟩ _
    simpa [rel] using h.irrefl (0,a) (Nat.zero_lt_succ _)
  · rintro ⟨i,a⟩ ⟨j,b⟩ _ _
    obtain ⟨u,v,_,hu,hv,_,eq,_,_⟩ := triple i j i
    have rev : compare v u = compare j i := by
      rw [← Nat.compare_swap u v, eq, Nat.compare_swap]
    rcases h.total (u,a) (v,b) hu hv with e | p | p
    · apply Or.inl
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      have : i = j := Nat.compare_eq_eq.mp (by rw [← eq, Nat.compare_eq_eq.mpr rfl])
      rw [this]
    · exact Or.inr (Or.inl (by simpa only [rel,eq] using p))
    · exact Or.inr (Or.inr (by simpa only [rel,rev] using p))
  · rintro ⟨i,a⟩ ⟨j,b⟩ ⟨k,c⟩ _ _ _
    obtain ⟨u,v,w,hu,hv,hw,e,f,g⟩ := triple i j k
    simpa only [rel,e,f,g] using h.trans (u,a) (v,b) (w,c) hu hv hw
  · rintro ⟨i,a⟩ ⟨j,b⟩ _ _
    obtain ⟨u,v,_,hu,hv,_,e,_,_⟩ := triple i j i
    simpa only [rel,e] using h.force (u,a) (v,b) hu hv

theorem check_all [DecidableEq A] (l : List A) (full : ∀ a, a ∈ l) (t req : Pattern A) :
    check l t req = true ↔ ∀ n, Valid t req n :=
  (check_iff l full t req).trans (valid_iff t req)
end EH25.SweepOrder

namespace EH25.SweepOrder
variable {A : Type} {t req : Pattern A} {a b c : A}

/-- Every a before every b, tested using two repetitions. -/
def sep (t : Pattern A) (a b : A) : Bool := t .lt a b && t .gt a b

def fwd (t : Pattern A) (a b : A) : Prop := t .lt a b ∧ t .lt b a
def rev (t : Pattern A) (a b : A) : Prop := t .gt a b ∧ t .gt b a
def together (t : Pattern A) (a b : A) : Prop := fwd t a b ∨ rev t a b

def rank (l : List A) (t : Pattern A) (a : A) : Nat :=
  l.countP (fun b => sep t b a)

namespace Valid
variable (h : Valid t req 3)
include h

theorem chain {x y z : Event A} (p : rel t x y) (q : rel t y z) : rel t x z :=
  ((valid_iff _ _).mp h (x.1 + y.1 + z.1 + 1)).trans x y z
    (by omega) (by omega) (by omega) p q

theorem noCycle {x y : Event A} (p : rel t x y) (q : rel t y x) : False :=
  ((valid_iff _ _).mp h (x.1 + 1)).irrefl x (by omega) (h.chain p q)

theorem classify (a b : A) : sep t a b ∨ sep t b a ∨ together t a b := by
  have p : t .lt a b ∨ t .gt b a :=
    (h.total (0,a) (1,b) (Nat.zero_lt_succ _) (by exact Nat.succ_lt_succ (Nat.zero_lt_succ _))).resolve_left
      (fun e => Nat.zero_ne_one (congrArg Prod.fst e))
  have q : t .lt b a ∨ t .gt a b :=
    (h.total (0,b) (1,a) (Nat.zero_lt_succ _) (by exact Nat.succ_lt_succ (Nat.zero_lt_succ _))).resolve_left
      (fun e => Nat.zero_ne_one (congrArg Prod.fst e))
  rcases p with p|p <;> rcases q with q|q
  · exact Or.inr (Or.inr (Or.inl ⟨p,q⟩))
  · exact Or.inl (Bool.and_eq_true _ _ |>.mpr ⟨p,q⟩)
  · exact Or.inr (Or.inl (Bool.and_eq_true _ _ |>.mpr ⟨q,p⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨q,p⟩))

theorem sep_all (s : sep t a b) (i j : Nat) : rel t (i,a) (j,b) := by
  obtain ⟨p,q⟩ := (Bool.and_eq_true _ _).mp s
  rcases Nat.lt_trichotomy i j with e | rfl | e
  · simpa only [rel, Nat.compare_eq_lt.mpr e] using p
  · have e : rel t (0,a) (0,b) := by
      rcases h.total (1,b) (1,a) (by exact Nat.succ_lt_succ (Nat.zero_lt_succ _))
          (by exact Nat.succ_lt_succ (Nat.zero_lt_succ _)) with he | r | r
      · have eq : b = a := congrArg Prod.snd he
        subst b
        exact False.elim (h.noCycle (x := (0,a)) (y := (1,a)) p q)
      · exact h.chain (y := (1,b)) p (h.chain (y := (1,a)) r q)
      · exact r
    simpa [rel] using e
  · simpa only [rel, Nat.compare_eq_gt.mpr e] using q

theorem not_sep_self (a : A) : ¬sep t a a :=
  fun s => h.noCycle (h.sep_all s 0 0) (h.sep_all s 0 0)

theorem sep_trans (p : sep t a b) (q : sep t b c) : sep t a c :=
  (Bool.and_eq_true _ _).mpr
    ⟨h.chain (h.sep_all p 0 0) (h.sep_all q 0 1),
     h.chain (h.sep_all p 1 0) (h.sep_all q 0 0)⟩

theorem fwd_trans (p : fwd t a b) (q : fwd t b c) : fwd t a c :=
  ⟨h.chain (x := (0,a)) (y := (1,b)) (z := (2,c)) p.1 q.1,
   h.chain (x := (0,c)) (y := (1,b)) (z := (2,a)) q.2 p.2⟩

theorem rev_trans (p : rev t a b) (q : rev t b c) : rev t a c :=
  ⟨h.chain (x := (2,a)) (y := (1,b)) (z := (0,c)) p.1 q.1,
   h.chain (x := (2,c)) (y := (1,b)) (z := (0,a)) q.2 p.2⟩

theorem no_mixed (p : fwd t a b) (q : rev t b c) : False :=
  h.noCycle (x := (0,b)) (y := (1,b))
    (h.fwd_trans (a := b) (b := a) ⟨p.2,p.1⟩ p).1
    (h.rev_trans q ⟨q.2,q.1⟩).1

theorem together_trans (p : together t a b) (q : together t b c) : together t a c := by
  rcases p with p|p <;> rcases q with q|q
  · exact Or.inl (h.fwd_trans p q)
  · exact False.elim (h.no_mixed p q)
  · exact False.elim (h.no_mixed (a := c) (b := b) (c := a) ⟨q.2,q.1⟩ ⟨p.2,p.1⟩)
  · exact Or.inr (h.rev_trans p q)

omit h in
theorem together_symm (p : together t a b) : together t b a :=
  p.elim (fun e => Or.inl ⟨e.2,e.1⟩) (fun e => Or.inr ⟨e.2,e.1⟩)

theorem disjoint (p : together t a b) (s : sep t a b) : False := by
  rcases p with p|p
  · exact h.noCycle (h.sep_all s 1 0) p.2
  · exact h.noCycle (h.sep_all s 0 1) p.2

theorem sep_swap (p : together t b c) (s : sep t a b) : sep t a c := by
  rcases h.classify a c with e|e|e
  · exact e
  · exact False.elim (h.disjoint (together_symm p) (h.sep_trans e s))
  · exact False.elim (h.disjoint (h.together_trans e (together_symm p)) s)

theorem rank_eq (l : List A) (p : together t a b) : rank l t a = rank l t b :=
  List.countP_congr fun _ _ => ⟨h.sep_swap p, h.sep_swap (together_symm p)⟩

variable {l : List A} (full : ∀ a, a ∈ l)
include full

theorem rank_lt (s : sep t a b) : rank l t a < rank l t b :=
  count_strict (fun _ p => h.sep_trans p s) (full a) (h.not_sep_self a) s

theorem rank_bound (a : A) : rank l t a < l.length :=
  count_bound (full a) (h.not_sep_self a)

theorem rank_iff : rank l t a = rank l t b ↔ together t a b := by
  refine ⟨fun e => ?_, h.rank_eq l⟩
  rcases h.classify a b with p|p|p
  · exact False.elim ((Nat.ne_of_lt (h.rank_lt full p)) e)
  · exact False.elim ((Nat.ne_of_gt (h.rank_lt full p)) e)
  · exact p

theorem lt_iff : rank l t a < rank l t b ↔ sep t a b := by
  refine ⟨fun e => ?_, h.rank_lt full⟩
  rcases h.classify a b with p|p|p
  · exact p
  · exact False.elim (Nat.lt_asymm e (h.rank_lt full p))
  · exact False.elim ((Nat.ne_of_lt e) (h.rank_eq l p))

end Valid
end EH25.SweepOrder
