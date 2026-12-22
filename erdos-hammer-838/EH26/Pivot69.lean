module

public import EH26.Answer68

@[expose] public section
namespace EH26.Frame.Pivot69
open Sweep Sweep.Flags Erdos838.Group Symbols61 Pass62
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open scoped Pivot
set_option maxHeartbeats 1500000
variable {k d a n : Nat} (l : Block k d)
abbrev Lab (a : Nat) := Fin a ⊕ Fin a
abbrev Args := List (Option Nat)
abbrev E := Truth67.Expr

def read (args : Args) (u : Option Nat) (z : Lab a) (i : Fin l.length) : E a → Rat
  | .empty => 0
  | .common j v => if u = none then if z = .inl j then v[i.val]?.getD 0 else 0 else 0
  | .role r j v => if args[r]? = some u then if z = .inr j then v[i.val]?.getD 0 else 0 else 0
  | .sum f g => read args u z i f + read args u z i g

theorem common_zero (args : Args) (j : Fin a) (i : Fin l.length) (r : Nat) (e : E a) :
    read l args (some r) (.inl j) i e = 0 := by
  induction e <;> simp_all [read,Rat.add_zero]

def tally (p : Nat) (f : Nat → Nat) (y : Nat) (g : Option Nat → Rat) : Nat → Rat
  | 0 => if p = y then g none else 0
  | r+1 => tally p f y g r + if f r = y then g (some r) else 0

theorem tally_add (p : Nat) (f : Nat → Nat) (y : Nat) (g h : Option Nat → Rat) (r : Nat) :
    tally p f y (fun i => g i + h i) r = tally p f y g r + tally p f y h r := by
  induction r with
  | zero => simp only [tally]; split <;> grind
  | succ r ih => simp only [tally,ih]; split <;> grind

theorem tally_one (p : Nat) (f : Nat → Nat) (y : Nat) (u : Option (Option Nat)) (z : Rat) (r : Nat) :
    tally p f y (fun i => if u = some i then z else 0) r =
      match u with
      | none => 0
      | some none => if p = y then z else 0
      | some (some j) => if j < r ∧ f j = y then z else 0 := by
  induction r with
  | zero => match u with
    | none | some none | some (some _) => simp [tally]
  | succ r ih =>
    rw [tally,ih]
    match u with
    | none | some none => simp [Rat.add_zero]
    | some (some j) => simp only [Option.some.injEq]; grind

theorem addr_iff (back : Bool) (j i : Nat) (hi : i < n) :
    i = (if j < n then pos back n j else j) ↔ j = pos back n i := by
  split
  · rename_i hj
    constructor <;> intro h
    · rw [h,inv _ hj]
    rw [h,inv _ hi]
  rename_i hj
  have := Chain68.pos_lt back hi
  omega

variable (back : Bool) (p : Nat) (f : Nat → Nat) (args : Args) (is : List (Fin n))
  (r : Nat)
structure Linked : Prop where
  hp : p < n
  len : is.length = args.length
  hit : ∀ j (h : j < args.length),
    match args[j] with
    | none => is[j]?.map Fin.val = some (pos back n p)
    | some i => i < r ∧ f i < n ∧ is[j]?.map Fin.val = some (pos back n (f i))

def evalAt {n : Nat} (q : Truth67.Key a) (i : Fin l.length) (e : E a) :=
  let t := (Answer68.keysFor back a n).name p false q
  tally p f t.2.2 (fun u => read l args u t.2.1 i e) r

theorem tally_zero (q : Nat) : tally p f q (fun _ => 0) r = 0 := by
  simpa using tally_one p f q none 0 r

theorem projected (link : Linked back p f args is r) (q : Truth67.Key a) (i : Fin l.length) (e : E a) :
    evalAt (n:=n) l back p f args r q i e = Truth67.column l is e q i := by
  induction e with
  | empty => exact tally_zero p f r _
  | common j v =>
    rcases q with ⟨_|q,b⟩
    · simpa [evalAt,Answer68.keysFor,Truth67.column,Truth67.spike,read,eq_comm] using
        tally_one p f p (some none) (if b = j then v[i.val]?.getD 0 else 0) r
    · simp [evalAt,Answer68.keysFor,Truth67.column,Truth67.spike,read,tally_zero]
  | role j b v =>
    simp only [evalAt,read,tally_one,Truth67.column]
    by_cases hj : j < args.length
    · have hv := link.hit j hj
      have hi : j < is.length := by rw [link.len]; exact hj
      rw [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hi]
      rw [List.getElem?_eq_getElem hi,Option.map_some] at hv
      cases e : args[j] with
      | none =>
        rw [e] at hv
        have he : is[j].val = pos back n p := Option.some.inj hv
        rcases q with ⟨_|q,c⟩ <;> simp [Truth67.spike,Answer68.keysFor,he,addr_iff _ _ _ link.hp] <;> grind
      | some k =>
        rw [e] at hv
        obtain ⟨hk,hf,hv⟩ := hv
        have he := Option.some.inj hv
        rcases q with ⟨_|q,c⟩ <;> simp [Truth67.spike,Answer68.keysFor,he,hk,addr_iff _ _ _ hf] <;> grind
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hj),List.getElem?_eq_none (show is.length ≤ j by rw [link.len];omega),zero]
  | sum a b ha hb =>
    rw [Truth67.column,add,plus,← ha,← hb]
    unfold evalAt
    exact tally_add ..

structure Pack (a : Nat) where
  ar : Nat
  left : Args
  right : Args
  pair : E a × E a

deriving instance DecidableEq for Truth67.Expr, Pack

def funAt (d : Pack a) (s : Bool) (u : Option Nat) (z : Lab a) (i : Fin l.length) :=
  if s then read l d.right u z i d.pair.2 else read l d.left u z i d.pair.1

variable {c : Nat} {B : Type} [DecidableEq B]
def packs (m : Nat) (x y : Args) (es fs : List (E a)) :=
  (es.zip fs).map (Pack.mk m x y)
open EH25.SweepOnline (orient)
abbrev Pattern (c : Nat) := List (Fin c × Ordering)
inductive Req (c : Nat) where
  | obs (ps : Pattern c)
  | col
  | past (z : Fin c)
  | common

variable (u : Truth67.Menu B a) (T : Cert50.Tests)
  (decode : Fin c → B) (rows : Slots68.Rows c a) (legal : Fin c → Fin c → Bool)

def argsFor (m : Nat) := EH25.SweepOnline.orient back ((List.range m).map some)

def observed (y : Fin c) (ps : Pattern c) (s : Bool) :=
  let cs := ps.map fun v => if s && v.2 == .eq then y else v.1
  Cert50.nonzero (Marks68.observations u T ((EH25.SweepOnline.orient back cs).map decode))

def request (x y : Fin c) : Req c → List (Pack a)
  | .obs ps => packs ps.length (argsFor back ps.length) (argsFor back ps.length)
      (observed back u T decode y ps false) (observed back u T decode y ps true)
  | .col => packs 0 [none] [none] (rows.optionCol x y) (rows.column y)
  | .past z => packs 1 [some 0] [some 0] (rows.column z) (rows.column z)
  | .common => packs 0 [none] [] (rows.optionQ x y) rows.common

def cap := max 1 ((T.map Prod.fst).foldr max 0)
def alphabet (c : Nat) := (List.finRange c).flatMap fun x =>
  ([.lt,.eq,.gt] : List Ordering).map (fun o => (x,o))
def requests (c : Nat) : List (Req c) :=
  [.col,.common] ++ (List.finRange c).map Req.past ++
    (List.range (cap T + 1)).flatMap fun i => (Lead52.patterns (alphabet c) i).map Req.obs

def pool := (List.finRange c).flatMap fun x => (List.finRange c).flatMap fun y =>
  (requests T c).flatMap (request back u T decode rows x y)

variable (poolData : List (Pack a))
def packAt (i : Fin (poolData.length+1)) :=
  poolData[i.val]?.getD ⟨0,[],[],.empty,.empty⟩
def tag (e : Pack a) : Fin (poolData.length+1) :=
  ⟨poolData.idxOf e,Nat.lt_succ_of_le List.idxOf_le_length⟩
theorem packAt_tag (e : Pack a) (he : e ∈ poolData) : packAt poolData (tag poolData e) = e := by
  simp [packAt,tag,Word53.lookup he]

def build (back : Bool) (T : Cert50.Tests)
    (get : Fin c → Fin c → Req c → List (Pack a)) :
    Pivot57.Menu c (cap T) (Fin (poolData.length+1)) (Lab a) (Fin l.length) where
  back := back
  datum := finite _
  labels := ⟨(List.finRange a).map Sum.inl ++ (List.finRange a).map Sum.inr,by
    intro x; cases x <;> simp [Word53.listed]⟩
  arity d := (packAt poolData d).ar
  anchor d s := funAt l (packAt poolData d) s none
  entry d s z i := funAt l (packAt poolData d) s (some i) z
  obs x y ps := (get x y (.obs ps)).map (tag poolData)
  col x y := (get x y .col).map (tag poolData)
  earlier x y z := (get x y (.past z)).map (tag poolData)
  common x y := (get x y .common).map (tag poolData)

def menu (l : Block k d) (u : Truth67.Menu B a) (T : Cert50.Tests) (back : Bool)
    (decode : Fin c → B) (rows : Slots68.Rows c a) (legal : Fin c → Fin c → Bool) :=
  Pivot67.mask legal (build l (pool back u T decode rows) back T (request back u T decode rows))

local notation "M" => menu l u T back decode rows legal
theorem nd : (M).labels.list.Nodup := by
  apply List.nodup_append.mpr
  exact ⟨Geo.map_nd (by simp) rows_distinct,Geo.map_nd (by simp) rows_distinct,by simp⟩

theorem z (x s j h i) (_ : h < (M).arity x) : (M).entry x s (.inl j) h i = 0 := by
  simp only [menu,Pivot67.mask,build,funAt]
  cases s <;> simp [common_zero]

structure Aligned (u : Truth67.Menu B a) (T : Cert50.Tests) (back : Bool) (decode : Fin c → B)
    (rows : Slots68.Rows c a) (legal : Fin c → Fin c → Bool) : Prop where
  obs : ∀ x y, legal x y = true → ∀ ps : Pattern c, ps.length ≤ cap T →
    (∀ z ∈ ps, z.2 = .eq → z.1 = x) →
    (observed back u T decode y ps false).length = (observed back u T decode y ps true).length
  col : ∀ x y, legal x y = true → (rows.optionCol x y).length = (rows.column y).length
  common : ∀ x y, legal x y = true → (rows.optionQ x y).length = rows.common.length
end EH26.Frame.Pivot69
