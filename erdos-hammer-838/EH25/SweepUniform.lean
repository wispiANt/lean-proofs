module

public import EH25.SweepCodes
public import EH25.SweepRamsey

/-! Lift arbitrary raw configurations at each length to one uniform finite
table. The only deletion hypothesis concerns arbitrary ordered restrictions. -/

@[expose] public section
namespace EH25.SweepCodes
open SweepOrder SweepRamsey
variable {A D U : Type} {m n : Nat}

def rawRel (r : Event A → Event A → Bool) (x y : Event A) : Prop := r x y = true

structure Linear (r : Event A → Event A → Bool) (n : Nat) : Prop where
  irrefl : ∀ x, x.1 < n → ¬rawRel r x x
  total : ∀ x y, x.1 < n → y.1 < n → x = y ∨ rawRel r x y ∨ rawRel r y x
  trans : ∀ x y z, x.1 < n → y.1 < n → z.1 < n →
    rawRel r x y → rawRel r y z → rawRel r x z

/-- Only the same-label precedence rules are needed after thinning. -/
structure Proper (req : U → Pattern A) (n : Nat) (r : Raw A D U) : Prop where
  chron : Linear r.chron n
  sl : Linear r.sl n
  force : ∀ x y : Event A, x.1 < n → y.1 < n → r.label x.1 = r.label y.1 →
    rel (req (r.label x.1)) x y → rawRel r.chron x y

theorem proper_expand (t : Table A D U) (req : U → Pattern A) (n : Nat) :
    Proper req n (expand t) ↔
      Valid (chrono t) (req t.1.1) n ∧ Valid (slope t) (noEdges D) n := by
  constructor
  · intro p
    exact ⟨⟨p.chron.irrefl,p.chron.total,p.chron.trans,
        fun x y hx hy => p.force x y hx hy rfl⟩,
      ⟨p.sl.irrefl,p.sl.total,p.sl.trans, fun _ _ _ _ e => Bool.noConfusion e⟩⟩
  · rintro ⟨p,q⟩
    exact ⟨⟨p.irrefl,p.total,p.trans⟩,⟨q.irrefl,q.total,q.trans⟩,
      fun x y hx hy _ => p.force x y hx hy⟩

def liftPos (e : Emb m n) (x : Event A) : Event A := (e.atPos x.1,x.2)

structure Induced (r s : Raw A D U) (e : Emb m n) : Prop where
  label : ∀ i, i < m → r.label (e.atPos i) = s.label i
  chron : ∀ x y : Event A, x.1 < m → y.1 < m →
    r.chron (liftPos e x) (liftPos e y) = s.chron x y
  sl : ∀ x y : Event D, x.1 < m → y.1 < m →
    r.sl (liftPos e x) (liftPos e y) = s.sl x y

theorem induce {r : Raw A D U} {t : Table A D U} {e : Emb m n}
    (single : ∀ i, i < m → r.single (e.atPos i) = t.1)
    (cross : ∀ i j, i < j → j < m → r.cross (e.atPos i) (e.atPos j) = t.2) :
    Induced r (expand t) e := by
  have pair (i j : Nat) (hi : i < m) (hj : j < m) :
      r.pair (e.atPos i) (e.atPos j) = code t (compare i j) := by
    rcases Nat.lt_trichotomy i j with lt | rfl | gt
    · rw [Nat.compare_eq_lt.mpr lt]
      exact congrArg Prod.fst (cross i j lt hj)
    · rw [Nat.compare_eq_eq.mpr rfl]
      exact congrArg Prod.snd (single i hi)
    · rw [Nat.compare_eq_gt.mpr gt]
      exact congrArg Prod.snd (cross j i gt hi)
  exact ⟨fun i hi => congrArg Prod.fst (single i hi),
    fun x y hx hy => congrFun (congrArg Prod.fst (pair x.1 y.1 hx hy)) (x.2,y.2),
    fun x y hx hy => congrFun (congrArg Prod.snd (pair x.1 y.1 hx hy)) (x.2,y.2)⟩

variable [DecidableEq A] [DecidableEq D] {as : List A} {ds : List D} {us : List U}

def needed (as : List A) (ds : List D) (us : List U) (m : Nat) : Nat :=
  let cs := codes as ds
  bound (product us cs).length (product cs cs).length m

theorem sample (ha : ∀ a, a ∈ as) (hd : ∀ d, d ∈ ds) (r : Raw A D U)
    (hu : ∀ i, i < n → r.label i ∈ us) (large : needed as ds us m ≤ n) :
    ∃ t ∈ tables as ds us, ∃ e : Emb m n, Induced r (expand t) e := by
  let cs := codes as ds
  let f := fun i => if i < n then r.single i else r.single 0
  have pos : 0 < n := Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) large
  have hf (i : Nat) : f i ∈ product us cs := by
    unfold f
    split
    next h => exact prod_mem (hu i h) (codes_full ha hd _)
    next => exact prod_mem (hu 0 pos) (codes_full ha hd _)
  have hg (i j : Nat) : r.cross i j ∈ product cs cs :=
    prod_mem (codes_full ha hd _) (codes_full ha hd _)
  obtain ⟨c,hc,d,hd',e,s,p⟩ := thin _ _ _ _ hf hg m n large
  refine ⟨(c,d),prod_mem hc hd',e,induce ?_ p⟩
  exact fun i hi => by simpa [f,e.inside i hi] using s i hi

structure Closed (us : List U) (req : U → Pattern A)
    (P : Nat → Raw A D U → Prop) : Prop where
  labels : ∀ n r, 0 < n → P n r → ∀ i, i < n → r.label i ∈ us
  ordered : ∀ n r, 0 < n → P n r → Proper req n r
  delete : ∀ m n : Nat, 0 < m → ∀ (r s : Raw A D U) (e : Emb m n),
    Induced r s e → P n r → P m s

theorem uniform (ha : ∀ a, a ∈ as) (hd : ∀ d, d ∈ ds)
    (req : U → Pattern A) (P : Nat → Raw A D U → Prop) (cl : Closed us req P) :
    (∀ n, 0 < n → ∃ r, P n r) ↔
      ∃ t ∈ tables as ds us, test as ds req t ∧ ∀ n, 0 < n → P n (expand t) := by
  constructor
  · intro all
    have freq (k : Nat) :
        ∃ j, k ≤ j ∧ ∃ t ∈ tables as ds us, P j (expand t) := by
      let j := k+1
      let n := needed as ds us j
      have pos : 0 < n := Nat.zero_lt_succ _
      obtain ⟨r,hr⟩ := all n pos
      obtain ⟨t,ht,e,ind⟩ := sample ha hd r (cl.labels n r pos hr) (m := j) (Nat.le_refl n)
      exact ⟨j,Nat.le_succ _,t,ht,cl.delete j n (Nat.zero_lt_succ _) _ _ e ind hr⟩
    obtain ⟨t,ht,arb⟩ := cofinal _ (fun t j => P j (expand t)) freq
    have every (k : Nat) (hk : 0 < k) : P k (expand t) := by
      obtain ⟨j,hj,p⟩ := arb k
      let e : Emb k j := ⟨id,fun _ hi => Nat.lt_of_lt_of_le hi hj,fun _ _ h _ => h⟩
      exact cl.delete k j hk _ _ e ⟨fun _ _ => rfl,fun _ _ _ _ => rfl,
        fun _ _ _ _ => rfl⟩ p
    have p := (proper_expand t req 3).mp
      (cl.ordered 3 _ (by decide) (every 3 (by decide)))
    exact ⟨t,ht,(test_iff ha hd req t).mpr
      ⟨(valid_iff _ _).mp p.1,(valid_iff _ _).mp p.2⟩,every⟩
  · rintro ⟨t,_,_,p⟩ n hn
    exact ⟨_,p n hn⟩

end EH25.SweepCodes
