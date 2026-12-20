module
public import Multipartite.Mask
@[expose] public section
namespace Gap.Four.Fast
open Project Mask
open scoped Classical

inductive Tree where
  | node (test : Test) (children : List (Tag × Tree))

def unionBits {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => f x ||| unionBits f xs

def commonBits {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 2^6561-1
  | x :: xs => f x &&& commonBits f xs

def domainBits (star : ℕ) (F : List Tag) :=
  commonBits (fun i => letter i star ||| unionBits (fun x : Tag => letter i (x.2 i)) F)
    [0,1,2,3]

def partMask (star l : ℕ) (x : Tag) (p : ℕ) : ℕ :=
  if x.1 == p then 2^6561-1 else allow star l x.2

def poolBits (star l : ℕ) (F : List Tag) (p : ℕ) : ℕ :=
  domainBits star F &&& commonBits (fun x => partMask star l x p) F

def restrict (star l : ℕ) (P : ℕ → ℕ) (x : Tag) (p : ℕ) : ℕ :=
  P p &&& partMask star l x p

def testBits (t : Test) :=
  unionBits (fun x => letter x.1 x.2) t

def childBits (cs : List (Tag × Tree)) (p : ℕ) :=
  unionBits (fun x => if x.1.1 == p then 1 <<< ix x.1.2 else 0) cs

def validTag (x : Tag) : Bool :=
  x.2 0 < 9 && x.2 1 < 9 && x.2 2 < 9 && x.2 3 < 9

def stage (k star b : ℕ) (P : ℕ → ℕ) (t : Test) (cs : List (Tag × Tree)) : Bool :=
  decide (t.length ≤ b) && t.all (fun q => decide (q.2 < star)) &&
    (List.range k).all (fun p =>
      let U := testBits t ||| childBits cs p
      (P p &&& U) == P p)

mutual
def check (k star l b : ℕ) (P : ℕ → ℕ) : Tree → Bool
  | .node t cs => stage k star b P t cs && checkAll k star l b P cs

def checkAll (k star l b : ℕ) (P : ℕ → ℕ) : List (Tag × Tree) → Bool
  | [] => true
  | (x,r) :: cs => validTag x && check k star l b (restrict star l P x) r &&
      checkAll k star l b P cs
end

def refute (k l b : ℕ) (F : List Tag) (tree : Tree) : Bool :=
  check k F.length l b (poolBits F.length l F) tree

theorem union_spec {α : Type} (f : α → ℕ) (xs : List α) (i : ℕ) :
    (unionBits f xs).testBit i = true ↔ ∃ x ∈ xs, (f x).testBit i = true := by
  induction xs with
  | nil => simp [unionBits]
  | cons x xs ih => simp [unionBits,Nat.testBit_or,ih]

theorem common_spec {α : Type} (f : α → ℕ) (xs : List α) {i : ℕ} (hi : i < 6561)
    (h : ∀ x ∈ xs, (f x).testBit i = true) : (commonBits f xs).testBit i = true := by
  induction xs with
  | nil => rw [commonBits,Nat.testBit_two_pow_sub_one,decide_eq_true hi]
  | cons x xs ih =>
    rw [commonBits,Nat.testBit_and,h x List.mem_cons_self,ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

theorem child_spec (cs : List (Tag × Tree)) (p i : ℕ)
    (h : (childBits cs p).testBit i = true) :
    ∃ x r, (x,r) ∈ cs ∧ x.1 = p ∧ ix x.2 = i := by
  obtain ⟨⟨x,r⟩,hx,he⟩ := (union_spec _ _ _).mp h
  refine ⟨x,r,hx,?_⟩
  by_cases hp : x.1 = p
  · simpa only [hp, beq_self_eq_true,↓reduceIte,Nat.shiftLeft_eq,one_mul,
      Nat.testBit_two_pow,decide_eq_true_eq,true_and] using he
  · simp [hp] at he

theorem domain_spec {L : Fin 4 → List ℕ} {u : Code} (h : u ∈ domain L)
    (i : Fin 4) : u i ∈ L i := by
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
  obtain ⟨c,hc,h⟩ := List.mem_flatMap.mp h
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

theorem domainBits_mem {F : List Tag} {u : Code} (hu : Valid u)
    (h : u ∈ domain (letters F)) :
    (domainBits F.length F).testBit (ix u) = true := by
  refine common_spec _ _ (ix_lt hu) fun i _ => ?_
  rw [Nat.testBit_or,Bool.or_eq_true,letter_spec hu]
  have hi := domain_spec h i
  simp only [letters,List.mem_eraseDups,List.mem_cons] at hi
  rcases hi with he | hi
  · exact .inl he
  obtain ⟨x,hx,he⟩ := List.mem_map.mp hi
  exact .inr ((union_spec _ _ _).mpr ⟨x,hx,(letter_spec hu _ _).mpr he.symm⟩)

theorem validTag_valid {x : Tag} (h : validTag x = true) : Valid x.2 := by
  simp only [validTag,Bool.and_eq_true,decide_eq_true_eq] at h
  intro i
  fin_cases i
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

theorem stage_escape {k star b : ℕ} {P : ℕ → ℕ} {t : Test} {cs : List (Tag × Tree)}
    (h : stage k star b P t cs = true) {u : Tag} (hu : Valid u.2) (hp : u.1 < k)
    (hin : (P u.1).testBit (ix u.2) = true)
    (hm : (t.all fun q => u.2 q.1 != q.2) = true) :
    ∃ x r, (x,r) ∈ cs ∧ x.1 = u.1 ∧ ix x.2 = ix u.2 := by
  apply child_spec
  have e := eq_of_beq (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 u.1
    (List.mem_range.mpr hp))
  have hy := congrArg (fun n : ℕ => n.testBit (ix u.2)) e
  simp only [Nat.testBit_and,Nat.testBit_or,hin,Bool.true_and,Bool.or_eq_true] at hy
  rcases hy with he | he
  · obtain ⟨q,hq,hbit⟩ := (union_spec _ _ _).mp he
    exact (bne_iff_ne.mp (List.all_eq_true.mp hm q hq) ((letter_spec hu _ _).mp hbit)).elim
  · exact he

theorem partMask_mem {star l : ℕ} (hl : 1 ≤ l) (hl' : l ≤ 3) {u v : Tag}
    (hu : Valid u.2) (hv : Valid v.2) (h : compatible star l u v = true) :
    (partMask star l v u.1).testBit (ix u.2) = true := by
  unfold partMask
  split
  · rw [Nat.testBit_two_pow_sub_one,decide_eq_true (ix_lt hu)]
  · rename_i he
    have hne : u.1 ≠ v.1 := fun e => he (beq_iff_eq.mpr e.symm)
    apply (allow_spec hu hv star l hl hl').mpr
    simpa only [compatible,beq_eq_false_iff_ne.mpr hne, Bool.false_or,
      show ((0:ℕ) == 1) = false by rfl] using h

theorem poolBits_mem {k l : ℕ} {F : List Tag} {u : Tag}
    (hl : 1 ≤ l) (hl' : l ≤ 3) (hF : ∀ q ∈ F, Valid q.2) (hu : Valid u.2)
    (h : u ∈ candidates k l F) :
    (poolBits F.length l F u.1).testBit (ix u.2) = true := by
  obtain ⟨h,he⟩ := List.mem_filter.mp h
  rw [poolBits,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨domainBits_mem hu (List.mem_product.mp h).2,common_spec _ _ (ix_lt hu)
    (fun v hv => partMask_mem hl hl' hu (hF v hv) (List.all_eq_true.mp he v hv))⟩

/-- To contradict a successful certificate it suffices to realize a set of words
in the initial pool which is pairwise compatible and escapes all legal tests. -/
theorem check_sound {k star l b : ℕ} (hl : 1 ≤ l) (hl' : l ≤ 3)
    {X : Type} (rep : X → Tag) (hvalid : ∀ x, Valid (rep x).2)
    (hpart : ∀ x, (rep x).1 < k)
    (hcompat : ∀ x y, compatible star l (rep x) (rep y) = true)
    (escape : ∀ t : Test, (decide (t.length ≤ b) && t.all (fun q => decide (q.2 < star))) = true →
      ∃ x, (t.all fun q => (rep x).2 q.1 != q.2) = true)
    (P : ℕ → ℕ) (tree : Tree)
    (inside : ∀ x, (P (rep x).1).testBit (ix (rep x).2) = true)
    (h : check k star l b P tree = true) : False := by
  induction P, tree using check.induct star l
    (motive_2 := fun P cs =>
      (∀ x, (P (rep x).1).testBit (ix (rep x).2) = true) →
      checkAll k star l b P cs = true →
      ∀ x r, (x,r) ∈ cs → ∀ y, x.1 = (rep y).1 → ix x.2 = ix (rep y).2 → False) with
  | case1 P t cs ih =>
    rw [check,Bool.and_eq_true] at h
    obtain ⟨y,hy⟩ := escape t (Bool.and_eq_true_iff.mp h.1).1
    obtain ⟨x,r,hx,hp,he⟩ := stage_escape h.1 (hvalid y) (hpart y) (inside y) hy
    exact ih inside h.2 x r hx y hp he
  | case2 P _ _ _ _ h _ _ _ =>
    simp at h
  | case3 P x r cs ih₁ ih₂ hin hc z t hz y hp he =>
    rw [checkAll,Bool.and_eq_true,Bool.and_eq_true] at hc
    rcases List.mem_cons.mp hz with heq | hz
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      have ex : z = rep y :=
        Prod.ext hp (ix_inj (validTag_valid hc.1.1) (hvalid y) he)
      apply ih₁ _ hc.1.2
      intro w
      rw [restrict,Nat.testBit_and,hin,Bool.true_and,ex]
      exact partMask_mem hl hl' (hvalid w) (hvalid y) (hcompat w y)
    · exact ih₂ hin hc.2 z t hz y hp he

variable {k l b : ℕ} (G : Graph k 4) (A : List G.V)

theorem code_valid (ha : A.length ≤ 8) (x : G.V) : Valid (code G A x).2 := by
  intro i
  have h := List.idxOf_le_length (l := A.map (G.rep i)) (a := G.rep i x)
  rw [List.length_map] at h
  exact Nat.lt_succ_of_le (h.trans ha)

theorem sound (hl : 1 ≤ l) (hl' : l ≤ 3) (ha : A.length ≤ 8)
    (lim : Limit G l) (x : G.V) (tree : Tree)
    (h : refute k l b (frame G A) tree = true) : G.cost ≤ b := by
  by_contra! bad
  have hf : (frame G A).length = A.length := List.length_map _
  have hv : ∀ q ∈ frame G A, Valid q.2 := by
    intro q hq
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hq
    exact code_valid G A ha y
  refine check_sound hl hl' (code G A) (code_valid G A ha) (fun y => (G.part y).isLt)
    ?_ ?_ _ tree ?_ h
  · rw [hf]
    exact compat G A lim
  · rw [hf]
    intro t ht
    have ht' : t ∈ (pool A.length l b [t]).tests := List.mem_filter.mpr
      ⟨List.mem_cons_self,ht⟩
    have real := realizes (b := b) G A lim x [t]
    by_contra! no
    apply bad.not_ge
    refine (G.hit (S := labels G A x t) ?_).trans (real.size t ht')
    intro y
    by_contra hy
    exact no y (real.miss t ht' y hy)
  · intro y
    exact poolBits_mem hl hl' hv (code_valid G A ha y) (inside G A lim y)

end Gap.Four.Fast
