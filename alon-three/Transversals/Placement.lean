module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Transversals.Allocation
public import Mathlib.Data.Nat.Log
public import Transversals.Permutations

@[expose] public section

-- Layout
section
/-
Finite layout for many schedules on the same core positions.
A supplied family of low-intersection sets gives bin-shifting
permutations. The second part states the resulting separation of
the positions across two different schedules.
-/

open Finset
namespace MaximumTransversals.Bins
variable {K L : ℕ} [NeZero K] [NeZero L]

/-- Consecutive bins of L residues around the circle. -/
def bucket (x : ZMod (K*L)) : ZMod K := ↑(x.val / L)

omit [NeZero L] in
lemma bucket_cast (x : ℕ) :
    bucket (↑x : ZMod (K*L)) = (↑(x/L) : ZMod K) := by
  unfold bucket
  rw [ZMod.val_natCast,Nat.mod_mul_left_div_self]
  have h := ZMod.natCast_zmod_val (↑(x/L) : ZMod K)
  rwa [ZMod.val_natCast] at h

lemma exact_step (x : ZMod (K*L)) (u : ZMod K) :
    bucket (x + (↑(L*u.val) : ZMod (K*L))) = bucket x + u := by
  calc
    _ = bucket (↑(x.val+L*u.val) : ZMod (K*L)) := by
      rw [Nat.cast_add,ZMod.natCast_zmod_val]
    _ = _ := by
      rw [bucket_cast,Nat.add_mul_div_left _ _ (NeZero.pos L),Nat.cast_add,
        ZMod.natCast_zmod_val]
      rfl

lemma short_step (x : ZMod (K*L)) {e : ℕ} (he : e < L) :
    bucket (x + (↑e : ZMod (K*L))) = bucket x ∨ bucket (x + (↑e : ZMod (K*L))) = bucket x + 1 := by
  have rep : x + ↑e = (↑(x.val+e) : ZMod (K*L)) := by
    rw [Nat.cast_add,ZMod.natCast_zmod_val]
  rw [rep,bucket_cast]
  have low := Nat.div_add_mod x.val L
  have hi := Nat.mod_lt x.val (NeZero.pos L)
  by_cases small : x.val % L + e < L
  · have same : (x.val + e)/L = x.val/L := by
      apply Nat.div_eq_of_lt_le <;> nlinarith [Nat.zero_le (x.val % L)]
    left
    rw [same]
    rfl
  · have next : (x.val + e)/L = x.val/L+1 := by
      apply Nat.div_eq_of_lt_le <;> nlinarith [Nat.zero_le (x.val % L)]
    right
    rw [next,Nat.cast_add,Nat.cast_one]
    rfl

variable {γ : Type} [DecidableEq γ]
abbrev Point (γ : Type) (K L : ℕ) := γ → ZMod (K*L)

def bin (s : Finset γ) (x : Point γ K L) : ZMod K :=
  bucket (∑ a ∈ s, x a)

def step (s : Finset γ) (u : ZMod K) : Point γ K L :=
  fun a => u.val - (if a ∈ s then (↑u.val : ZMod (K*L)) else 0)

omit [NeZero L] in
lemma step_zero (s : Finset γ) (x : Point γ K L) (u : ZMod K) :
    bin s (x + step s u) = bin s x ∧ bin s (x - step s u) = bin s x := by
  constructor <;> unfold bin <;> congr 1 <;> apply sum_congr rfl <;>
    intro a ha <;> simp [step,ha]

/- Moving inside one set allows us to force a bin number. -/
def inner (s : Finset γ) (u : ZMod K) : Point γ K L :=
  fun a => if a ∈ s then (↑u.val : ZMod (K*L)) else 0

omit [NeZero K] [NeZero L] in
lemma inner_sum (s t : Finset γ) (x : Point γ K L) (u : ZMod K) :
    (∑ a ∈ t, (x + (inner s u : Point γ K L)) a) =
      (∑ a ∈ t, x a) + (↑((t ∩ s).card * u.val) : ZMod (K*L)) := by
  simp only [Pi.add_apply, inner, sum_add_distrib, sum_ite_mem,
    sum_const, nsmul_eq_mul, Nat.cast_mul]

theorem inner_own (s : Finset γ) (hs : s.card = L) (x : Point γ K L) (u : ZMod K) :
    bin s (x + inner s u) = bin s x + u := by
  unfold bin
  rw [inner_sum,inter_self,hs,exact_step]

theorem inner_other (s t : Finset γ) (small : (t ∩ s).card * K < L)
    (x : Point γ K L) (u : ZMod K) :
    bin t (x + inner s u) = bin t x ∨
    bin t (x + inner s u) = bin t x + 1 := by
  have he := lt_of_le_of_lt (Nat.mul_le_mul_left (t ∩ s).card
    (ZMod.val_lt u).le) small
  unfold bin
  rw [inner_sum]
  exact short_step _ he

theorem inner_decrease (s : Finset γ) (hs : s.card = L)
    (x : Point γ K L) (u : ZMod K) :
    bin s (x - inner s u) = bin s x - u := by
  have h := inner_own s hs (x - inner s u) u
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- Bijection certifying the exact conditional law. The first
coordinate records the old bin, the second is the forced point. -/
def forceEquiv (s : Finset γ) (hs : s.card = L) (a : ZMod K) :
    Point γ K L ≃ ZMod K × {x : Point γ K L // bin s x = a} where
  toFun x := (bin s x, ⟨x - inner s (bin s x - a), by
    rw [inner_decrease s hs]; ring⟩)
  invFun z := z.2.val + inner s (z.1 - a)
  left_inv x := by dsimp; rw [sub_add_cancel]
  right_inv := by
    rintro ⟨u,⟨x,hx⟩⟩
    have hu : bin s (x + inner s (u-a)) = u := by
      rw [inner_own s hs,hx]; ring
    apply Prod.ext
    · exact hu
    · apply Subtype.ext
      dsimp
      rw [hu,add_sub_cancel_right]

theorem force_exposure (s t : Finset γ) (hs : s.card = L)
    (small : (t ∩ s).card * K < L) (x : Point γ K L) (a c : ZMod K)
    (other : bin t (forceEquiv s hs a x).2.val = c) :
    bin t x = c ∨ bin t x = c + 1 := by
  have h := inner_other s t small (x - inner s (bin s x - a)) (bin s x - a)
  change bin t (x - inner s (bin s x - a)) = c at other
  rwa [sub_add_cancel,other] at h

def rotate (u : ZMod K) : Point γ K L := fun _ => ↑u.val

omit [DecidableEq γ] in
theorem rotate_bin (s : Finset γ) (hs : s.card = L)
    (x : Point γ K L) (u : ZMod K) :
    bin s (x + rotate u) = bin s x + u := by
  unfold bin
  simp only [Pi.add_apply,rotate,sum_add_distrib,sum_const,hs,
    nsmul_eq_mul,← Nat.cast_mul,exact_step]

omit [NeZero L] in
def move (s : Finset γ) (start : ZMod K → ZMod K) :
    Equiv.Perm (Point γ K L) where
  toFun x := x + step s (bin s x - start (bin s x))
  invFun x := x - step s (bin s x - start (bin s x))
  left_inv x := by
    dsimp
    rw [(step_zero s x _).1, add_sub_cancel_right]
  right_inv x := by
    dsimp
    rw [(step_zero s x _).2, sub_add_cancel]

omit [NeZero L] in
lemma move_own (s : Finset γ) (x : Point γ K L) (start : ZMod K → ZMod K) :
    bin s (move s start x) = bin s x :=
  (step_zero _ _ _).1

omit [NeZero K] [NeZero L] in
lemma move_twice (s : Finset γ) (x : Point γ K L) (u : ZMod K) :
    x + step s u = x - inner s u + rotate u := by
  ext a
  simp only [Pi.add_apply,Pi.sub_apply,inner,step,rotate]
  ring

lemma reuse (s t : Finset γ) (hs : s.card = L) (x : Point γ K L)
    (start : ZMod K → ZMod K) (ht : t.card = L) (small : (t ∩ s).card * K < L)
    (same : bin t (move s start x) = bin s x) :
    bin t x = start (bin s x) ∨ bin t x = start (bin s x) + 1 := by
  let a := start (bin s x)
  apply force_exposure s t hs small x a a
  change bin t (x + step s (bin s x - a)) = bin s x at same
  rw [move_twice,rotate_bin t ht] at same
  change bin t (x - inner s (bin s x - a)) = a
  apply add_right_cancel (b := bin s x - a)
  rw [same]; ring

def spike (a : γ) (u : ZMod K) : Point γ K L :=
  fun i => if i = a then (↑(L*u.val) : ZMod (K*L)) else 0

lemma spike_in (s : Finset γ) {a : γ} (ha : a ∈ s)
    (x : Point γ K L) (u : ZMod K) :
    bin s (x + spike a u) = bin s x + u := by
  unfold bin
  simp only [Pi.add_apply,spike,sum_add_distrib,sum_ite_eq',ite_eq_left ha,exact_step]

omit [NeZero K] [NeZero L] in
lemma spike_out (s : Finset γ) {a : γ} (ha : a ∉ s)
    (x : Point γ K L) (u : ZMod K) :
    bin s (x + spike a u) = bin s x := by
  unfold bin
  simp only [Pi.add_apply,spike,sum_add_distrib,sum_ite_eq',ite_eq_right ha,add_zero]

/-- Every pair of output bins has the same number of preimages.
The translation uses one private coordinate per set. -/
def pairEquiv (s t : Finset γ) {a b : γ}
    (ha : a ∈ s \ t) (hb : b ∈ t \ s) (i j k l : ZMod K) :
    {x : Point γ K L // bin s x = i ∧ bin t x = j} ≃
    {x : Point γ K L // bin s x = k ∧ bin t x = l} := by
  let f (x : Point γ K L) := x + spike a (k-i) + spike b (l-j)
  let g (x : Point γ K L) := x - spike b (l-j) - spike a (k-i)
  have st (x : Point γ K L) :
      bin s (f x) = bin s x + (k-i) ∧ bin t (f x) = bin t x + (l-j) := by
    unfold f
    rw [spike_out s (mem_sdiff.mp hb).2,spike_in s (mem_sdiff.mp ha).1,
      spike_in t (mem_sdiff.mp hb).1,spike_out t (mem_sdiff.mp ha).2]
    trivial
  have fg (x : Point γ K L) : f (g x) = x := by
    simp [f,g]
  have gf (x : Point γ K L) : g (f x) = x := by
    simp [f,g]
  refine ⟨fun x => ⟨f x.val,?_⟩,fun y => ⟨g y.val,?_⟩,
    fun x => Subtype.ext (gf x.val),fun y => Subtype.ext (fg y.val)⟩
  · rw [(st _).1,(st _).2,x.property.1,x.property.2]
    constructor <;> ring
  · have h := st (g y.val)
    rw [fg,y.property.1,y.property.2] at h
    constructor
    · apply add_right_cancel (b := k-i)
      rw [← h.1]
      ring
    · apply add_right_cancel (b := l-j)
      rw [← h.2]
      ring

/-- Class d has its fixed pair of bins 2d, 2d+1. -/
def startAt (d : ℕ) (_b : ZMod K) : ZMod K := ↑(2*d)

omit [NeZero K] in
lemma pair_decode (d : ℕ) (hd : 2*(d+1) ≤ K) (b c : ZMod K)
    (inside : c = startAt d b ∨ c = startAt d b + 1) :
    c.val / 2 = d := by
  unfold startAt at inside
  rcases inside with rfl | rfl <;> try rw [← Nat.cast_one, ← Nat.cast_add]
  all_goals rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]; omega

/-- At every other schedule, the chosen bin at a location
identifies the unique possible role of a reused small part. -/
theorem role (s t : Finset γ) (hs : s.card = L) (x : Point γ K L)
    (ht : t.card = L) (small : (t ∩ s).card * K < L)
    (d : ℕ) (hd : 2*(d+1) ≤ K)
    (same : bin t (move s (startAt d) x) = bin s x) :
    (bin t x).val / 2 = d :=
  pair_decode d hd _ _ (reuse s t hs x (startAt d) ht small same)

theorem unique_part (s t : Finset γ) (hs : s.card = L) (x : Point γ K L)
    (ht : t.card = L) (small : (t ∩ s).card * K < L)
    (d e : ℕ) (hd : 2*(d+1) ≤ K) (he : 2*(e+1) ≤ K)
    (a : bin t (move s (startAt d) x) = bin s x)
    (b : bin t (move s (startAt e) x) = bin s x) :
    d = e :=
  (role s t hs x ht small d hd a).symm.trans (role s t hs x ht small e he b)

/-- Role p*R+j can only give inherited edges to vertex p of the
permanent atom. This p is independent of the schedule installing the edge. -/
theorem one_endpoint (s t : Finset γ) (hs : s.card = L) (x : Point γ K L)
    (ht : t.card = L) (small : (t ∩ s).card * K < L)
    (p R j : ℕ) (hj : j < R) (hd : 2*(p*R+j+1) ≤ K)
    (used : bin t (move s (startAt (p*R+j)) x) = bin s x) :
    (bin t x).val / 2 / R = p := by
  rw [(role s t hs x ht small _ hd used)]
  apply Nat.div_eq_of_lt_le <;> nlinarith

end MaximumTransversals.Bins
end

-- InducedMatching
section
/-!
## Exact induced matchings by excluding a small fraction of sources

With r copies of the four-bin step, use the forced location and the
word of original bin numbers as the address. Any collision with a
foreign address requires all r of the receiver's bin numbers to
belong to {0, 1}. These exceptional sources occupy exactly a fraction
2^(-r). Off this set the matching has no interference at either end.
-/

open Finset
open scoped Classical
noncomputable section

namespace Nested.Induced

abbrev Word (r : ℕ) := Fin r → ZMod 4

variable {S X Z : Type} {r : ℕ}

def Bad (w : Word r) : Prop := ∀ i, w i = 0 ∨ w i = 1

/-- All addresses of a schedule fill the zero fibre times the whole
word space. Foreign contacts have a fixed exceptional source set
depending only on the receiving schedule. -/
structure Plan (S X : Type) (r : ℕ) where
  bin : S → X → Word r
  move : S → X → X
  zero : ∀ s x, bin s (move s x) = 0
  inj : ∀ s, Function.Injective (fun x => (move s x, bin s x))
  onto : ∀ s y w, bin s y = 0 → ∃ x, move s x = y ∧ bin s x = w
  meet : ∀ s t, s ≠ t → ∀ x, bin s (move t x) = 0 → Bad (bin s x)

namespace Plan
variable (P : Plan S X r)

def addr (s : S) (x : X) : X × Word r := (P.move s x, P.bin s x)

def live (s : S) (x : X) : Prop := ¬Bad (P.bin s x)

def used (s : S) (a : X × Word r) : Prop := P.bin s a.1 = 0 ∧ ¬Bad a.2

theorem used_iff (s : S) (a : X × Word r) :
    P.used s a ↔ ∃ x, P.live s x ∧ P.addr s x = a := by
  constructor
  · intro h
    obtain ⟨x,eq,old⟩ := P.onto s a.1 a.2 h.1
    exact ⟨x,fun bad => h.2 (old ▸ bad),Prod.ext eq old⟩
  · rintro ⟨x,h,rfl⟩
    exact ⟨P.zero s x,h⟩

/-- If a source and an installed destination both belong to the
receiving schedule, that edge was installed by the receiver itself. -/
theorem induced (s t : S) (x : X) (good : P.live s x)
    (taken : P.used s (P.addr t x)) : t = s := by
  by_contra h
  exact good (P.meet s t (Ne.symm h) x taken.1)

theorem unique (s t : S) (x y : X) (good : P.live s x)
    (same : P.addr t x = P.addr s y) : t = s ∧ x = y := by
  have eq : t = s := by
    by_contra h
    apply good
    apply P.meet s t (Ne.symm h)
    rw [show P.move t x = P.move s y from congrArg Prod.fst same]
    exact P.zero s y
  subst t
  exact ⟨rfl,P.inj s same⟩

/-- Replicate a layout at fixed secondary indices. -/
def repeatAt (Z : Type) : Plan S (X × Z) r where
  bin s x := P.bin s x.1
  move s x := (P.move s x.1,x.2)
  zero s x := P.zero s x.1
  inj := by
    rintro s ⟨x,a⟩ ⟨y,b⟩ eq
    obtain ⟨e,old⟩ := Prod.mk.inj eq
    obtain ⟨next,lab⟩ := Prod.mk.inj e
    exact Prod.ext (P.inj s (Prod.ext next old)) lab
  onto := by
    rintro s ⟨y,a⟩ w h
    obtain ⟨x,e,b⟩ := P.onto s y w h
    exact ⟨(x,a),Prod.ext e rfl,b⟩
  meet s t ne x := P.meet s t ne x.1

def allEquiv (s : S) :
    X ≃ {x : X // P.bin s x = 0} × Word r :=
  Equiv.ofBijective (fun x => (⟨P.move s x,P.zero s x⟩,P.bin s x)) (by
    constructor
    · intro x y he
      apply P.inj s
      have he' := congrArg Prod.snd he
      exact Prod.ext (congrArg (fun z => z.1.val) he) he'
    · rintro ⟨⟨y,h⟩,w⟩
      obtain ⟨x,e,b⟩ := P.onto s y w h
      exact ⟨x,Prod.ext (Subtype.ext e) b⟩)

def badEquiv (s : S) :
    {x : X // Bad (P.bin s x)} ≃ {x : X // P.bin s x = 0} × {w : Word r // Bad w} :=
  Equiv.ofBijective
    (fun x => (⟨P.move s x.val,P.zero s x.val⟩,⟨P.bin s x.val,x.property⟩)) (by
      constructor
      · intro x y he
        apply Subtype.ext
        apply P.inj s
        exact Prod.ext (congrArg (fun z => z.1.val) he) (congrArg (fun z => z.2.val) he)
      · rintro ⟨⟨y,h⟩,⟨w,ok⟩⟩
        obtain ⟨x,e,b⟩ := P.onto s y w h
        exact ⟨⟨x,b.symm ▸ ok⟩,Prod.ext (Subtype.ext e) (Subtype.ext b)⟩)

def binary (r : ℕ) : (Fin r → Bool) ≃ {w : Word r // Bad w} :=
  Equiv.ofBijective (fun f => ⟨fun i => if f i then 1 else 0,
    fun i => by cases h : f i <;> simp [h]⟩) (by
      have z : (0 : ZMod 4) ≠ 1 := by decide
      constructor
      · intro f g he
        funext i
        have h := congrFun (congrArg Subtype.val he) i
        dsimp only at h
        cases e : f i <;> cases b : g i <;> simp [e,b,z,z.symm] at h ⊢
      · rintro ⟨w,h⟩
        refine ⟨fun i => decide (w i = 1), Subtype.ext ?_⟩
        funext i
        rcases h i with a|a <;> simp [a,z])

lemma card_word (r : ℕ) : Fintype.card (Word r) = 4^r := by
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]

lemma card_binary (r : ℕ) : Fintype.card {w : Word r // Bad w} = 2^r := by
  rw [← Fintype.card_congr (binary r),Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

variable [Fintype X]

theorem card_zero (s : S) :
    Fintype.card {x : X // P.bin s x = 0} * 4^r = Fintype.card X := by
  have eq := Fintype.card_congr (P.allEquiv s)
  rw [Fintype.card_prod,card_word] at eq
  exact eq.symm

theorem card_bad (s : S) :
    Fintype.card {x : X // Bad (P.bin s x)} * 2^r = Fintype.card X := by
  rw [Fintype.card_congr (P.badEquiv s),Fintype.card_prod,card_binary,mul_assoc,
      ← mul_pow,show (2:ℕ)*2 = 4 by decide,P.card_zero s]

theorem losses (s : S) :
    (univ.filter fun x => ¬P.live s x).card * 2^r = Fintype.card X := by
  simpa only [Fintype.card_subtype,live,not_not] using P.card_bad s

end Plan
end Nested.Induced
end
end

-- InducedSlots
section
/-!
## Paying for unused positions without dedicated bin controllers

Replicate each source at a set of fixed indices Z. A location y
contains all exterior addresses ((y,z),w). Every schedule uses
either the whole location or none of it before omissions. Thus each
unused location can be requested as just one name. At a used location
request only the addresses whose individual sources were omitted.
Each kept exterior position is in two unrequested names.
-/

open Finset
open scoped Classical
noncomputable section
namespace Nested.Induced

abbrev Exterior (X Z : Type) (r : ℕ) := (X × Z) × Word r
abbrev Position (X Z : Type) (r : ℕ) := (X × Z) ⊕ Exterior X Z r
abbrev Name (X Z : Type) (r : ℕ) := X ⊕ Position X Z r

namespace Plan

variable {S X Z : Type} {r : ℕ} (P : Plan S X r)

def positions (s : S) (c : X × Z) : Finset (Position X Z r) :=
  {.inl c, .inr ((P.repeatAt Z).addr s c)}

def names : Position X Z r → Finset (Name X Z r)
  | .inl c => {.inr (.inl c)}
  | .inr a => {.inl a.1.1, .inr (.inr a)}

theorem small (p : Position X Z r) : (names p).card ≤ 2 := by
  cases p <;> simp [names]

/-- At every live source of s the entire exterior part of another
schedule misses the range of s, before any s-omissions are made. -/
theorem clear (s t : S) (c : X × Z) (live : P.live s c.1) (ne : s ≠ t) :
    ∀ d : X × Z, (P.repeatAt Z).addr t c ≠ (P.repeatAt Z).addr s d :=
  fun d eq => ne ((P.repeatAt Z).unique s t c d live eq).1.symm

theorem exterior_iff (s : S) (a : Exterior X Z r) :
    (∃ c, (P.repeatAt Z).addr s c = a) ↔ P.bin s a.1.1 = 0 := by
  constructor
  · rintro ⟨c,rfl⟩
    exact P.zero s c.1
  · intro h
    obtain ⟨c,y,b⟩ := (P.repeatAt Z).onto s a.1 a.2 h
    exact ⟨c,Prod.ext y b⟩

variable [Fintype X]

def request (s : S) (D : Finset (X × Z)) : Finset (Name X Z r) :=
  ((univ.filter fun y => P.bin s y ≠ 0).image Sum.inl) ∪
  (D.image fun c => Sum.inr (Sum.inl c)) ∪
  (D.image fun c => Sum.inr (Sum.inr ((P.repeatAt Z).addr s c)))

theorem request_bound (s : S) (D : Finset (X × Z)) :
    (P.request s D).card ≤ Fintype.card X + 2 * D.card := by
  unfold request
  refine (card_union_le _ _).trans ?_
  rw [two_mul,← add_assoc]
  exact Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans (card_le_univ _)) card_image_le)) card_image_le

theorem active (s : S) (D : Finset (X × Z)) (p : Position X Z r) :
    (∃ i ∈ names p, i ∈ P.request s D) ↔
      ¬∃ c ∉ D, p ∈ P.positions s c := by
  rcases p with ⟨c,z⟩|a
  · simp [names,request,positions]
  have sub : (∃ i ∈ names (.inr a), i ∈ P.request s D) ↔
      P.bin s a.1.1 ≠ 0 ∨ ∃ c ∈ D, (P.repeatAt Z).addr s c = a := by
    simp [names,request]
  rw [sub]
  simp only [positions,mem_insert,Sum.inr.injEq,Sum.inr_ne_inl,false_or,mem_singleton]
  constructor
  · rintro (off|⟨c,hc,e⟩) ⟨d,hd,eq⟩
    · exact off ((P.exterior_iff s a).mp ⟨d,eq.symm⟩)
    · exact hd (((P.repeatAt Z).inj s (e.trans eq)) ▸ hc)
  · intro h
    by_cases zero : P.bin s a.1.1 = 0
    · obtain ⟨c,e⟩ := (P.exterior_iff s a).mpr zero
      exact .inr ⟨c,by_contra fun hc => h ⟨c,hc,e.symm⟩,e⟩
    exact .inl zero

/-- A coarse name spans at most |Z| 4^r individual exterior lists. -/
theorem size [Fintype Z] (i : Name X Z r) :
    (univ.filter fun p => i ∈ names p).card ≤
      max 1 (Fintype.card Z * 4^r) := by
  rcases i with y|p
  · let f : Z × Word r → Position X Z r := fun t => .inr ((y,t.1),t.2)
    have sub : (univ.filter fun p => Sum.inl y ∈ names p) ⊆ univ.image f := by
      rintro (c|⟨⟨z,k⟩,w⟩) h
      · have := (mem_filter.mp h).2
        simp [names] at this
      · obtain rfl : y = z := by simpa [names] using (mem_filter.mp h).2
        exact mem_image.mpr ⟨(k,w),mem_univ _,rfl⟩
    apply (card_le_card sub).trans
    apply card_image_le.trans
    rw [card_univ,Fintype.card_prod,card_word]
    exact le_max_right _ _
  · have sub : (univ.filter fun x => Sum.inr p ∈ names x) ⊆ ({p} : Finset (Position X Z r)) := by
      intro x hx
      have he := (mem_filter.mp hx).2
      cases x <;> simp [names] at he ⊢ <;> exact he.symm
    exact (card_le_card sub).trans ((card_singleton p).le.trans (le_max_left _ _))

end Plan
end Nested.Induced
end
end

-- InducedColour
section
/-!
## Simultaneous matchings for coloured positions

Excluding exceptional sources prevents permanent-to-exterior contacts.
For exterior-to-exterior contacts one must also rule out an edge with
both ends in the list of the same excluded source. Give each colour
one plan, chosen so that no source is exceptional in two plans for
the same receiver. This is sufficient for any properly coloured exterior,
including exterior graphs with many edges.
-/

open Finset MaximumTransversals.Bins
open scoped Classical
noncomputable section
namespace Nested.Induced

variable {S Y X Z : Type} {r : ℕ}

structure Family (S X Y : Type) (r : ℕ) where
  plan : Y → Plan S X r
  exclusive : ∀ s x i j, ¬(plan i).live s x → ¬(plan j).live s x → i = j

namespace Family
variable (F : Family S X Y r)

def live (s : S) (x : X) : Prop := ∀ i, (F.plan i).live s x

def put (s : S) (c : X × Z) (i : Y) : Exterior X Z r :=
  ((F.plan i).repeatAt Z).addr s c

theorem inj (s : S) (i : Y) :
    Function.Injective (fun c : X × Z => F.put s c i) :=
  ((F.plan i).repeatAt Z).inj s

theorem permanent (s t : S) (ne : s ≠ t) (c : X × Z)
    (ok : F.live s c.1) (i : Y) (d : X × Z) :
    F.put t c i ≠ F.put s d i :=
  (F.plan i).clear s t c (ok i) ne d

/-- Two reuses from the same origin have the same colour, even when
the installing schedules are different. -/
theorem exterior (s t u : S) (nt : s ≠ t) (nu : s ≠ u) (c : X × Z)
    (i j : Y) (d e : X × Z)
    (a : F.put t c i = F.put s d i) (b : F.put u c j = F.put s e j) : i = j :=
  F.exclusive s c.1 i j
    (fun h => (F.plan i).clear _ _ _ h nt d a) (fun h => (F.plan j).clear _ _ _ h nu e b)

variable [Fintype X] [Fintype Y]

theorem losses (s : S) :
    (univ.filter fun x => ¬F.live s x).card * 2^r ≤ Fintype.card Y * Fintype.card X := by
  let B := fun i => univ.filter fun x => ¬(F.plan i).live s x
  have sub : (univ.filter fun x => ¬F.live s x) ⊆ univ.biUnion B := by
    intro x h
    obtain ⟨i,hi⟩ := not_forall.mp (mem_filter.mp h).2
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  apply (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans
  rw [sum_mul]
  calc
    _ ≤ ∑ _ : Y, Fintype.card X := le_of_eq <| sum_congr rfl fun i _ => (F.plan i).losses s
    _ = _ := by simp

def repeatAt (Z : Type) : Family S (X × Z) Y r where
  plan i := (F.plan i).repeatAt Z
  exclusive s x := F.exclusive s x.1

def request (s : S) (D : Finset (X × Z)) : Finset (Y × Name X Z r) :=
  univ.biUnion fun i => ((F.plan i).request s D).image (Prod.mk i)

theorem request_bound (s : S) (D : Finset (X × Z)) :
    (F.request s D).card ≤ Fintype.card Y * (Fintype.card X + 2 * D.card) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ : Y, (Fintype.card X + 2 * D.card) := sum_le_sum fun i _ =>
      card_image_le.trans ((F.plan i).request_bound s D)
    _ = _ := by simp

theorem mem_request (s : S) (D : Finset (X × Z)) (i : Y) (n : Name X Z r) :
    (i,n) ∈ F.request s D ↔ n ∈ (F.plan i).request s D := by
  simp [request]

end Family

namespace Centred

def centre (b : Fin r → Bool) : Word r := fun j => if b j then 2 else 0

lemma disjoint (w : Word r) (a b : Fin r → Bool)
    (ha : Bad (w - centre a)) (hb : Bad (w - centre b)) : a = b := by
  funext j
  have x := ha j
  have y := hb j
  have rule : ∀ (z : ZMod 4) (u v : Bool),
      (z-(if u then 2 else 0) = 0 ∨ z-(if u then 2 else 0) = 1) →
      (z-(if v then 2 else 0) = 0 ∨ z-(if v then 2 else 0) = 1) → u = v := by
    decide
  exact rule (w j) (a j) (b j) x y

variable {Γ : Type} [DecidableEq Γ] {l : ℕ} [NeZero l]

def one (a : Word r) (T : S → Finset Γ) (length : ∀ s, (T s).card = l)
    (few : ∀ s t, s ≠ t → (T s ∩ T t).card * 4 < l) :
    Plan S (Fin r → Point Γ 4 l) r where
  bin s x i := bin (T s) (x i) - a i
  move s x i := ((forceEquiv (T s) (length s) (a i)) (x i)).2.val
  zero := by
    intro s x
    funext i
    exact sub_eq_zero.mpr ((forceEquiv (T s) (length s) (a i)) (x i)).2.property
  inj := by
    intro s x y h
    obtain ⟨eq,b⟩ := Prod.mk.inj h
    funext i
    apply (forceEquiv (T s) (length s) (a i)).injective
    exact Prod.ext (sub_left_inj.mp (congrFun b i)) (Subtype.ext (congrFun eq i))
  onto := by
    intro s y w h
    let e := fun i => forceEquiv (T s) (length s) (a i)
    let z := fun i => (w i + a i,
      (⟨y i,sub_eq_zero.mp (congrFun h i)⟩ : {x : Point Γ 4 l // bin (T s) x = a i}))
    refine ⟨fun i => (e i).symm (z i), ?_, ?_⟩
    · funext i
      exact congrArg (fun p => p.2.val) ((e i).apply_symm_apply (z i))
    · funext i
      exact sub_eq_iff_eq_add.mpr (congrArg Prod.fst ((e i).apply_symm_apply (z i)))
  meet := by
    intro s t ne x h i
    have e := force_exposure (T t) (T s) (length t) (few _ _ ne) (x i) (a i) (a i)
      (sub_eq_zero.mp (congrFun h i))
    rcases e with eq|eq
    · exact .inl (sub_eq_zero.mpr eq)
    · exact .inr (sub_eq_iff_eq_add.mpr (eq.trans (add_comm _ _)))

def many (code : Y ↪ (Fin r → Bool)) (T : S → Finset Γ)
    (length : ∀ s, (T s).card = l)
    (few : ∀ s t, s ≠ t → (T s ∩ T t).card * 4 < l) :
    Family S (Fin r → Point Γ 4 l) Y r where
  plan i := one (centre (code i)) T length few
  exclusive := by
    intro s x i j a b
    exact code.injective (disjoint (fun k => bin (T s) (x k)) (code i) (code j)
      (not_not.mp a) (not_not.mp b))

end Centred
end Nested.Induced
end
end

-- BinSets
section
/-
Greedy choice of the sets used for forcing bins. Use words of
length L = K r on an alphabet of size 2^(2K) and take their graphs.
No asymptotics or probability estimates are needed for existence.
-/

open Finset
namespace MaximumTransversals.BinSets

abbrev Word (L B : ℕ) := Fin L → Fin B
variable {L B : ℕ}
def eqs (u v : Word L B) : Finset (Fin L) := univ.filter (fun i => u i = v i)
def close (u : Word L B) (r : ℕ) : Finset (Word L B) :=
  univ.filter (fun v => r ≤ (eqs u v).card)
def equalOn (u : Word L B) (A : Finset (Fin L)) : Finset (Word L B) :=
  univ.filter (fun v => ∀ i ∈ A, u i = v i)

lemma fixed_card (u : Word L B) (A : Finset (Fin L)) :
    (equalOn u A).card ≤ B^(L - A.card) := by
  let f (v : Word L B) : (↑(Aᶜ : Finset (Fin L)) → Fin B) := fun i => v i.val
  have inj : Set.InjOn f (↑(equalOn u A)) := by
    intro v hv w hw he
    funext i
    by_cases h : i ∈ A
    · exact ((mem_filter.mp hv).2 i h).symm.trans ((mem_filter.mp hw).2 i h)
    · exact congrFun he ⟨i,mem_compl.mpr h⟩
  have h := card_le_card_of_injOn (t := univ) f (fun _ _ => mem_univ _) inj
  simpa [Fintype.card_fun,card_compl] using h

lemma close_card (u : Word L B) (r : ℕ) :
    (close u r).card ≤ 2^L * B^(L-r) := by
  let M := powersetCard r (univ : Finset (Fin L))
  have sub : close u r ⊆ M.biUnion (equalOn u) := by
    intro v hv
    obtain ⟨A,hA,hc⟩ := exists_subset_card_eq (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨A,mem_powersetCard.mpr ⟨subset_univ _,hc⟩,mem_filter.mpr
      ⟨mem_univ _,fun _ hi => (mem_filter.mp (hA hi)).2⟩⟩
  have few : M.card ≤ 2^L := by
    simpa [Fintype.card_finset] using card_le_univ M
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ _A ∈ M, B^(L-r) := by
      apply sum_le_sum
      intro A hA
      exact (fixed_card u A).trans (by rw [(mem_powersetCard.mp hA).2])
    _ = M.card * B^(L-r) := by rw [sum_const,Nat.nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ few

lemma space {r K : ℕ} (kp : 0 < K) (l : L = r*K) (b : B = 2^(2*K)) :
    2^L * (2^L * B^(L-r)) = B^L := by
  have fit : r ≤ L := by
    rw [l]
    simpa using Nat.mul_le_mul_left r kp
  have eq : 2^L * 2^L = B^r := by
    rw [b,←pow_add,←pow_mul]
    congr 1
    rw [l]
    ring
  rw [←mul_assoc,eq,←pow_add,Nat.add_sub_of_le fit]

lemma separated {r K : ℕ} (kp : 0 < K) (l : L = r*K) (b : B = 2^(2*K))
    (m : ℕ) (fits : m ≤ 2^L) :
    ∃ C : Finset (Word L B), C.card = m ∧
      ∀ u ∈ C, ∀ v ∈ C, u ≠ v → (eqs u v).card < r := by
  induction m with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨C,hC,good⟩ := ih (by omega)
    have term : 0 < 2^L * B^(L-r) := by
      rw [b]
      positivity
    have ub : (C.biUnion (fun u => close u r)).card < (univ : Finset (Word L B)).card := by
      refine lt_of_le_of_lt card_biUnion_le ?_
      calc
        _ ≤ ∑ _u ∈ C, 2^L * B^(L-r) := sum_le_sum (fun u _ => close_card u r)
        _ = m * (2^L * B^(L-r)) := by rw [sum_const,Nat.nsmul_eq_mul,hC]
        _ < 2^L * (2^L * B^(L-r)) := Nat.mul_lt_mul_of_pos_right fits term
        _ = B^L := space kp l b
        _ = _ := by simp [Word]
    obtain ⟨v,_,free⟩ := exists_mem_notMem_of_card_lt_card ub
    have far (u : Word L B) (hu : u ∈ C) : (eqs u v).card < r := by
      by_contra! h
      exact free (mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    have fresh : v ∉ C := by
      intro hv
      have h := far v hv
      simp [eqs] at h
      have fit : r ≤ L := by rw [l]; simpa using Nat.mul_le_mul_left r kp
      omega
    refine ⟨insert v C, by rw [card_insert_of_notMem fresh,hC],?_⟩
    intro x hx y hy ne
    rcases mem_insert.mp hx with rfl|a <;> rcases mem_insert.mp hy with rfl|b'
    · exact False.elim (ne rfl)
    · rw [show eqs x y = eqs y x from by simp [eqs,eq_comm]]
      exact far _ b'
    · exact far _ a
    · exact good _ a _ b' ne

def graph (u : Word L B) : Finset (Fin L × Fin B) :=
  univ.image (fun i => (i,u i))

theorem graph_small (u v : Word L B) :
    (graph u ∩ graph v).card ≤ (eqs u v).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    obtain ⟨hu,hv⟩ := mem_inter.mp hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,he⟩ := mem_image.mp hv
    have := congrArg Prod.fst he
    change j = i at this
    subst j
    exact mem_filter.mpr ⟨mem_univ _,congrArg Prod.snd he.symm⟩
  · intro p hp q hq he
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_inter.mp hp).1
    obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_inter.mp hq).1
    change i = j at he
    rw [he]

/-- Adopt r a positive power of two and L = r*K. There is a system
of m sets on L·2^(2K) elements with the hypotheses of Layout. -/
theorem bin_sets {r K m : ℕ} (kp : 0 < K) (l : L = r*K) (b : B = 2^(2*K))
    (fits : m ≤ 2^L) :
    ∃ T : Fin m → Finset (Fin L × Fin B), (∀ i, (T i).card = L) ∧
      ∀ i j, i ≠ j → (T i ∩ T j).card * K < L := by
  obtain ⟨C,hC,ok⟩ := separated kp l b m fits
  let f : Fin m ≃ C := (Fintype.equivFinOfCardEq (by simpa using hC)).symm
  refine ⟨fun i => graph (f i).val,?_,?_⟩
  · intro i
    change (graph (f i).val).card = L
    rw [graph,card_image_of_injective _ (fun x y h => congrArg Prod.fst h),
      card_univ,Fintype.card_fin]
  · intro i j ne
    have dist := ok _ (f i).property _ (f j).property
      (fun he => ne (f.injective (Subtype.ext he)))
    have sm := lt_of_le_of_lt (graph_small _ _) dist
    exact (Nat.mul_lt_mul_of_pos_right sm kp).trans_eq l.symm

end MaximumTransversals.BinSets
end

-- NestBinsSets
section
/-
Low-intersection sets with a 16K-letter alphabet. The sharper count
of r-subsets permits exponentially many schedules while keeping the
physical point space small. All inequalities are integer inequalities.
-/

open Finset
namespace Nested.BinPacking
open MaximumTransversals.BinSets MaximumTransversals.Trials.Count

variable {l r K m : ℕ}

private theorem choose (hr : 0 < r) (hl : l = r*K) :
    l.choose r ≤ (8*K)^r := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < r^r by positivity)
  apply (choose_bound l r).trans
  rw [← mul_pow,hl]
  exact le_of_eq (by ring)

/-- A fixed word forbids at most a fraction 2^(-r) of the candidates. -/
theorem exclusion (hr : 0 < r) (hl : l = r*K) (w : Word l (16*K)) :
    (close w r).card ≤ (8*K)^r * (16*K)^(l-r) := by
  let M := powersetCard r (univ : Finset (Fin l))
  have sub : close w r ⊆ M.biUnion (equalOn w) := by
    intro v hv
    obtain ⟨A,hA,hc⟩ := exists_subset_card_eq (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨A,mem_powersetCard.mpr ⟨subset_univ _,hc⟩,
      mem_filter.mpr ⟨mem_univ _,fun _ hi => (mem_filter.mp (hA hi)).2⟩⟩
  have count : M.card ≤ (8*K)^r := by
    rw [card_powersetCard,card_univ,Fintype.card_fin]
    exact choose hr hl
  calc
    _ ≤ ∑ A ∈ M, (equalOn w A).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _A ∈ M, (16*K)^(l-r) := by
      apply sum_le_sum
      intro A hA
      exact (fixed_card w A).trans (by rw [(mem_powersetCard.mp hA).2])
    _ = M.card * (16*K)^(l-r) := by rw [sum_const,Nat.nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ count

private theorem words (hk : 0 < K) (hr : 0 < r) (hl : l = r*K) (many : m ≤ 2^r) :
    ∃ C : Finset (Word l (16*K)), C.card = m ∧
      ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (eqs a b).card < r := by
  have le : r ≤ l := by rw [hl]; exact Nat.le_mul_of_pos_right _ hk
  induction m with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨C,count,ok⟩ := ih (by omega)
    have room : (C.biUnion (fun a => close a r)).card <
        (univ : Finset (Word l (16*K))).card := by
      apply lt_of_le_of_lt card_biUnion_le
      calc
        _ ≤ ∑ _a ∈ C, (8*K)^r * (16*K)^(l-r) :=
          sum_le_sum fun a _ => exclusion hr hl a
        _ = m * ((8*K)^r * (16*K)^(l-r)) := by rw [sum_const,Nat.nsmul_eq_mul,count]
        _ < 2^r * ((8*K)^r * (16*K)^(l-r)) := Nat.mul_lt_mul_of_pos_right many (by positivity)
        _ = (16*K)^l := by
          rw [← mul_assoc,← mul_pow,show 2*(8*K) = 16*K by ring,
            ← pow_add,Nat.add_sub_of_le le]
        _ = _ := by simp [Word]
    obtain ⟨w,_,free⟩ := exists_mem_notMem_of_card_lt_card room
    have far (a : Word l (16*K)) (ha : a ∈ C) : (eqs a w).card < r := by
      by_contra! h
      exact free (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    have fresh : w ∉ C := by
      intro hw
      have h := far _ hw
      simp [eqs] at h
      omega
    refine ⟨insert w C,by rw [card_insert_of_notMem fresh,count],?_⟩
    intro a ha b hb ne
    rcases mem_insert.mp ha with rfl|u <;> rcases mem_insert.mp hb with rfl|v
    · exact (ne rfl).elim
    · rw [show eqs a b = eqs b a from by simp [eqs,eq_comm]]
      exact far _ v
    · exact far _ u
    · exact ok _ u _ v ne

/-- The graph of each word gives a set of size l. -/
theorem sets (hk : 0 < K) (hr : 0 < r) (hl : l = r*K) (many : m ≤ 2^r) :
    ∃ T : Fin m → Finset (Fin l × Fin (16*K)), (∀ i, (T i).card = l) ∧
      ∀ i j, i ≠ j → (T i ∩ T j).card * K < l := by
  obtain ⟨C,count,ok⟩ := words hk hr hl many
  let e : Fin m ≃ C := (Fintype.equivFinOfCardEq (by simpa using count)).symm
  refine ⟨fun i => graph (e i).val,?_,?_⟩
  · intro i
    change (graph (e i).val).card = l
    rw [graph,card_image_of_injective _ (fun x y h => congrArg Prod.fst h),
      card_univ,Fintype.card_fin]
  · intro i j ne
    have sep := ok _ (e i).property _ (e j).property
      (fun he => ne (e.injective (Subtype.ext he)))
    have sm := lt_of_le_of_lt (graph_small _ _) sep
    exact (Nat.mul_lt_mul_of_pos_right sm hk).trans_eq hl.symm

end Nested.BinPacking
end

-- InducedSets
section
/-!
## Building the induced matchings at a prescribed dyadic size

One schedule is indexed by a word with few agreements. The same
family of words is used in each of r independent location coordinates.
Unused bits are replicated uniformly. The only dimension bound needed
is of order r times the binary schedule length times its logarithm.
-/

open Finset MaximumTransversals.Bins
open scoped Classical
noncomputable section
namespace Nested.Induced

private theorem dim {d l : ℕ} [NeZero l] (size : l = 2^d * 4) :
    Fintype.card (Point (Fin l × Fin (16*4)) 4 l) = 2^((d+4)*(2^d*256)) := by
  have length : 4*l = 2^(d+4) := by
    rw [size,pow_add]
    ring
  have dim : l*(16*4) = 2^d*256 := by rw [size]; ring
  rw [Fintype.card_fun,ZMod.card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    length,dim,pow_mul 2 (d+4) (2^d*256)]

/-- Explicit bit budget, suitable also for fixed numerical instances. -/
theorem layoutOf {r τ d μ : ℕ} {Y : Type} [Fintype Y]
    (colours : Fintype.card Y ≤ 2^r) (many : μ ≤ 2^d)
    (room : (d+4)*(2^d*256)*r ≤ τ) :
    ∃ (X : Type) (_ : Fintype X) (_ : Family (Fin (2^μ)) X Y r), Fintype.card X = 2^τ := by
  let l := 2^d * 4
  let n := (d+4)*(2^d*256)*r
  let : NeZero l := ⟨by unfold l; positivity⟩
  let X := Fin r → Point (Fin l × Fin (16*4)) 4 l
  let Z := Fin (2^(τ-n))
  obtain ⟨T,len,small⟩ := BinPacking.sets (by decide : 0 < 4)
    (Nat.pow_pos (by decide : 0 < 2)) (show l = 2^d * 4 from rfl)
    (Nat.pow_le_pow_right (by decide : 0 < 2) many)
  have size : Fintype.card X = 2^n := by
    rw [Fintype.card_fun,Fintype.card_fin,dim (show l = 2^d * 4 from rfl)]
    exact (pow_mul _ _ _).symm
  obtain ⟨code⟩ : Nonempty (Y ↪ (Fin r → Bool)) := by
    exact Function.Embedding.nonempty_of_card_le (by simpa using colours)
  refine ⟨X × Z,inferInstance,(Centred.many code T len small).repeatAt Z,?_⟩
  rw [Fintype.card_prod,size,Fintype.card_fin,← pow_add,Nat.add_sub_of_le (show n ≤ τ from room)]

/-- For at most 2^μ schedules, take the next power of two as the
agreement bound. Here 1 ≤ μ ≤ 2^v. -/
theorem family {r τ v μ : ℕ} {Y : Type} [Fintype Y]
    (colours : Fintype.card Y ≤ 2^r) (pos : 0 < μ) (cap : μ ≤ 2^v)
    (room : 512*(v+4)*μ*r ≤ τ) :
    ∃ (X : Type) (_ : Fintype X) (_ : Family (Fin (2^μ)) X Y r), Fintype.card X = 2^τ := by
  let d := Nat.clog 2 μ
  have enough : μ ≤ 2^d := Nat.le_pow_clog (by decide) μ
  have small : d ≤ v := Nat.clog_le_of_le_pow cap
  have twice : 2^d ≤ 2*μ := by
    have le : d ≤ Nat.log 2 μ + 1 :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) μ).le
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) le).trans
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ pos.ne')
  apply layoutOf colours enough
  calc
    _ ≤ (v+4)*(2*μ*256)*r := Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.add_le_add_right small _) (Nat.mul_le_mul_right _ twice))
    _ = 512*(v+4)*μ*r := by ring
    _ ≤ τ := room

/-- Special case of one independent exterior list. -/
theorem layout {r τ v μ : ℕ} (pos : 0 < μ) (cap : μ ≤ 2^v)
    (room : 512*(v+4)*μ*r ≤ τ) :
    ∃ (X : Type) (_ : Fintype X) (_ : Plan (Fin (2^μ)) X r), Fintype.card X = 2^τ := by
  obtain ⟨X,fi,F,size⟩ := family
    (show Fintype.card Unit ≤ 2^r by rw [Fintype.card_unit]; exact Nat.one_le_pow _ _ (by decide)) pos cap room
  exact ⟨X,fi,F.plan (),size⟩

end Nested.Induced
end
end

-- InducedScale
section
/-!
## A family of exactly 2^τ units

Take r = 4000 (B+1) v and μ = floor(τ / v⁴), with one fixed colour
per exterior list. A factor 2^r is reserved for packing inactive
locations together. The one-colour variant can use μ = floor(τ / v³).
-/

open Finset
open scoped Classical
noncomputable section
namespace Nested.Induced

abbrev Units (X : Type) (r : ℕ) := X × Fin (2^r)

private lemma room {B v τ r μ : ℕ} (big : 2^20*B ≤ v) (hv : 4 ≤ v)
    (er : r = 1000*B*v) (positive : 0 < μ) (pay : μ*v^3 ≤ τ) :
    512*(v+4)*μ*r ≤ τ-r := by
  have n : 1 ≤ v*μ := Nat.mul_pos (by omega) positive
  have z : r ≤ r*(v*μ) := Nat.le_mul_of_pos_right _ n
  have p := Nat.mul_le_mul_right (v^2 * μ) big
  calc
    _ ≤ 512*(2*v)*μ*r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (by omega)))
    _ ≤ _ := by
      have total : 512*(2*v)*μ*r+r ≤ τ := by
        rw [er] at z ⊢
        nlinarith only [p,z,pay,Nat.zero_le (B*(v^2*μ))]
      omega

/-- A raw plan before replication. -/
theorem dyadic {B v τ : ℕ} (hb : 1 ≤ B) (big : 2^20*B ≤ v)
    (low : v^3 ≤ τ) (high : τ ≤ 2^v) :
    ∃ (X : Type) (_ : Fintype X) (_ : Plan (Fin (2^(τ/v^3))) X (1000*B*v)),
      Fintype.card X = 2^(τ-1000*B*v) := by
  have hv : 4 ≤ v := by norm_num at big; omega
  have positive : 0 < τ/v^3 := Nat.div_pos low (by positivity)
  exact layout positive ((Nat.div_le_self _ _).trans high)
    (room big hv rfl positive (Nat.div_mul_le_self _ _))

/-- Repeated four-bin construction with one independent position per
colour. The raw X count is before replication at the 2^r fixed ranks. -/
theorem coloured {Y : Type} [Fintype Y] {B v τ : ℕ}
    (big : 2^22*(B+1) ≤ v) (low : v^4 ≤ τ) (high : τ ≤ 2^v)
    (colours : Fintype.card Y ≤ 2^(4000*(B+1)*v)) :
    ∃ (X : Type) (_ : Fintype X)
      (_ : Family (Fin (2^(τ/v^4))) X Y (4000*(B+1)*v)), Fintype.card X = 2^(τ-4000*(B+1)*v) := by
  have hv : 4 ≤ v := by norm_num at big; omega
  have pay : (τ/v^4)*v^3 ≤ τ := (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega : 0 < v) (show 3 ≤ 4 by decide))).trans
      (Nat.div_mul_le_self _ _)
  have size : 2^20*(4*(B+1)) ≤ v := by norm_num at big ⊢; omega
  have pos : 0 < τ/v^4 := Nat.div_pos low (by positivity)
  have eq : 4000*(B+1)*v = 1000*(4*(B+1))*v := by ring
  exact family colours pos ((Nat.div_le_self _ _).trans high) (room size hv eq pos pay)

variable {S X : Type} [Fintype X] {τ r : ℕ}

theorem counts (P : Plan S X r) (s : S) (size : Fintype.card X = 2^(τ-r))
    (fits : r ≤ τ) :
    Fintype.card (Units X r) = 2^τ ∧
    Fintype.card (Exterior X (Fin (2^r)) r) = 2^(τ+2*r) ∧
    (univ.filter fun c : Units X r => ¬P.live s c.1).card = 2^(τ-r) ∧
    Fintype.card (Name X (Fin (2^r)) r) ≤ 2^(τ+2*r+2) := by
  have units : Fintype.card (Units X r) = 2^τ := by
    rw [Fintype.card_prod,size,Fintype.card_fin,← pow_add,Nat.sub_add_cancel fits]
  have fringe : Fintype.card (Exterior X (Fin (2^r)) r) = 2^(τ+2*r) := by
    rw [Fintype.card_prod,units,Plan.card_word,pow_add,pow_mul 2 2 r]
    rfl
  refine ⟨units,fringe,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^r by positivity)
    rw [← pow_add,Nat.sub_add_cancel fits,← units]
    exact (P.repeatAt (Fin (2^r))).losses s
  · have u : 2^τ ≤ 2^(τ+2*r) := Nat.pow_le_pow_right (by decide) (by omega)
    have z : 2^(τ-r) ≤ 2^τ := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Fintype.card_sum,Fintype.card_sum,size,units,fringe,pow_add _ (τ+2*r) 2]
    omega

/-- All the permanently exceptional sources fit the omission budget.
For every larger omission set the inactive names cost at most three
times as many requests as there are omissions. -/
theorem requests (P : Plan S X r) (s : S) (size : Fintype.card X = 2^(τ-r))
    (fits : r ≤ τ) (D : Finset (Units X r)) (all : ∀ c ∉ D, P.live s c.1) :
    (P.request s D).card ≤ 3 * D.card := by
  have bad : (univ.filter fun c : Units X r => ¬P.live s c.1) ⊆ D := by
    intro c h
    exact by_contra fun e => (mem_filter.mp h).2 (all c e)
  have lo := card_le_card bad
  rw [(counts P s size fits).2.2.1] at lo
  exact (P.request_bound s D).trans (by omega)

namespace Family
variable {Y : Type} [Fintype Y]

theorem inactive (F : Family S X Y r) (s : S) (size : Fintype.card X = 2^(τ-r)) :
    (univ.filter fun c : Units X r => ¬F.live s c.1).card ≤ Fintype.card Y * 2^(τ-r) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^r by positivity)
  have bound := (F.repeatAt (Fin (2^r))).losses s
  rw [Fintype.card_prod,size,Fintype.card_fin,← mul_assoc] at bound
  exact bound

/-- At most one quarter of one quota is needed to omit every source
that might see a slot of a competing schedule. -/
theorem budget (F : Family S X Y r) (s : S) (size : Fintype.card X = 2^(τ-r))
    (many : Fintype.card Y ≤ 2^(r/4)) (big : 8 ≤ r) (fits : r ≤ τ) :
    4 * (univ.filter fun c : Units X r => ¬F.live s c.1).card ≤ 2^(τ-r/2) := by
  apply (Nat.mul_le_mul_left 4 ((F.inactive s size).trans
    (Nat.mul_le_mul_right _ many))).trans
  rw [show (4:ℕ) = 2^2 by decide,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Family
end Nested.Induced
end
end

-- SampleLayout
section
open Finset Nested.Induced
open scoped Classical
noncomputable section
namespace Slots

variable {S Y X Z : Type} {r : ℕ}

def makeGeo (F : Family S X Y r) (Z : Type) :
    Geo S (X × Z) (Exterior X Z r) Y where
  lift s i c := F.put s c i
  allowed s c := F.live s c.1
  inj s i := F.inj s i
  clash s t c d y ne h ok := F.permanent s t ne c ok y d h
  same s t u c d e i j nt nu a b := F.exterior s t u nt nu c i j d e a b

def makePacking (F : Family S X Y r) :
    Packing (makeGeo F (Fin (2^r))) X (2^(3*r)) where
  loc k := k.1.1
  cap := by
    intro x
    let f : Fin (2^r) × Word r → Exterior X (Fin (2^r)) r :=
      fun z => ((x,z.1),z.2)
    refine ⟨univ.image f,card_image_le.trans ?_,?_⟩
    · rw [card_univ,Fintype.card_prod,Fintype.card_fin,Plan.card_word]
      rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · rintro ⟨⟨y,z⟩,w⟩ h
      change y = x at h
      subst y
      exact mem_image.mpr ⟨(z,w),mem_univ _,rfl⟩
  used s y x := (F.plan y).bin s x = 0
  image s y k := ((F.plan y).exterior_iff s k).symm

theorem geometry (Y : Type) [Fintype Y] (B v τ : ℕ)
    (colours : Fintype.card Y ≤ 2^(v/10))
    (big : 2^22*(B+1) ≤ v) (low : v^4 ≤ τ) (high : τ ≤ 2^v) :
    let r := 4000*(B+1)*v
    ∃ (C K L : Type) (_ : Fintype C) (_ : Fintype K) (_ : Fintype L)
      (G : Geo (Fin (2^(τ/v^4))) C K Y) (_ : Packing G L (2^(3*r))),
      Fintype.card C = 2^τ ∧ Fintype.card K = 2^(τ+2*r) ∧ Fintype.card L = 2^(τ-r) ∧
      ∀ s, 4*(univ.filter fun c => ¬G.allowed s c).card ≤ 2^(τ-r/2) := by
  let r := 4000*(B+1)*v
  have large : 8 ≤ v := by norm_num at big; omega
  have lo : v ≤ r := Nat.le_mul_of_pos_left _ (by positivity)
  have hi : r ≤ τ := by
    have le : 4000*(B+1) ≤ v := by norm_num at big; omega
    exact (Nat.mul_le_mul_right v le).trans
      ((show v*v ≤ v^4 by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide)).trans low)
  obtain ⟨X,fX,F,size⟩ := coloured big low high
    (colours.trans (Nat.pow_le_pow_right (by decide) (by change v/10 ≤ r; omega)))
  have units : Fintype.card (Units X r) = 2^τ := by
    rw [Fintype.card_prod,size,Fintype.card_fin,← pow_add,Nat.sub_add_cancel hi]
  refine ⟨_,_,_,inferInstance,inferInstance,fX,_,makePacking F,units,?_,size,?_⟩
  · change Fintype.card (Exterior X (Fin (2^r)) r) = 2^(τ+2*r)
    rw [Fintype.card_prod,units,Plan.card_word,pow_add,pow_mul 2 2 r]
    rfl
  · intro s
    exact F.budget s size (colours.trans (Nat.pow_le_pow_right (by decide)
      (by change v/10 ≤ r/4; omega))) (large.trans lo) hi

end Slots
end
end
