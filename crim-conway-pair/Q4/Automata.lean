module

public import Crim

@[expose] public section

namespace Crim.FA
abbrev Lang := Word → Prop
def cat (X Y : Lang) : Lang := fun w => ∃ x y, w = x ++ y ∧ X x ∧ Y y
def cut (X : Lang) : Lang := fun w => ∃ v, Cut w v ∧ X v
def join (f : Bool → Bool → Bool) (X Y : Lang) : Lang :=
  fun w => ∃ p q, (p = true ↔ X w) ∧ (q = true ↔ Y w) ∧ f p q = true

-- Packed little-endian tables. Only the reachable entries matter.
def get (t i : Nat) := (t >>> (16*i)) % 65536
structure DFA where
  left : Nat
  right : Nat
  final : Nat

def DFA.step (d : DFA) (c : Bool) (i : Nat) := get (if c then d.right else d.left) i
def DFA.out (d : DFA) (i : Nat) := (d.final >>> i) % 2 == 1
def DFA.acc (d : DFA) (i : Nat) : Word → Bool
  | [] => d.out i
  | c::w => d.acc (d.step c i) w
def DFA.lang (d : DFA) : Lang := fun w => d.acc 0 w
def Has (d : DFA) (X : Lang) := d.lang = X

def check (f : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => f (start+n) && check f start n

theorem checked {f s n} (h : check f s n) : ∀ i, s ≤ i → i < s+n → f i := by
  induction n with
  | zero => intros; omega
  | succ n ih =>
    simp only [check,Bool.and_eq_true] at h
    intro i l r
    by_cases e : i = s+n
    · exact e.symm ▸ h.1
    exact ih h.2 i l (by omega)

structure Cert where
  n : Nat
  cls : Nat
  x : Nat
  y : Nat
  l : Nat
  r : Nat

def Cert.q (t : Cert) := get t.cls
def Cert.i (t : Cert) := get t.x
def Cert.j (t : Cert) := get t.y
def Cert.next (t : Cert) (c : Bool) := get (if c then t.r else t.l)

def localOK (d x : DFA) (t : Cert) (out : Nat → Bool)
    (edge : Nat → Bool → Nat → Bool) (k : Nat) : Bool :=
  let go := fun c =>
    let m := t.next c k
    m < t.n && t.q m == d.step c (t.q k) && t.i m == x.step c (t.i k) && edge k c m
  d.out (t.q k) == out k && go false && go true

theorem simulation {d x t out edge}
    (h : ∀ k, k < t.n → localOK d x t out edge k)
    (R : Nat → Word → Prop)
    (base : ∀ k, k < t.n → (out k = true ↔ R k []))
    (step : ∀ k c m w, k < t.n → t.i m = x.step c (t.i k) → edge k c m →
      (R m w ↔ R k (c::w))) (w : Word) (k : Nat) (hk : k < t.n) :
    d.acc (t.q k) w = true ↔ R k w := by
  induction w generalizing k with
  | nil =>
    have z := h k hk
    simp only [localOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at z
    rw [DFA.acc,z.1.1,base k hk]
  | cons c w ih =>
    have z := h k hk
    simp only [localOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at z
    have e : t.next c k < t.n ∧ t.q (t.next c k) = d.step c (t.q k) ∧
        t.i (t.next c k) = x.step c (t.i k) ∧ edge k c (t.next c k) := by
      cases c
      · exact ⟨z.1.2.1.1.1,z.1.2.1.1.2,z.1.2.1.2,z.1.2.2⟩
      · exact ⟨z.2.1.1.1,z.2.1.1.2,z.2.1.2,z.2.2⟩
    rw [DFA.acc,← e.2.1,ih _ e.1,step k c _ w hk e.2.2.1 e.2.2.2]

def prodOK (d x y : DFA) (t : Cert) (f : Bool → Bool → Bool) :=
  localOK d x t (fun k => f (x.out (t.i k)) (y.out (t.j k)))
    (fun k c m => t.j m == y.step c (t.j k))

theorem product {X Y} {x y : DFA} (hx : Has x X) (hy : Has y Y)
    (d : DFA) (t : Cert) (f : Bool → Bool → Bool)
    (init : 0 < t.n ∧ t.q 0 = 0 ∧ t.i 0 = 0 ∧ t.j 0 = 0)
    (h : ∀ k, k < t.n → prodOK d x y t f k) : Has d (join f X Y) := by
  subst X Y
  funext w
  apply propext
  have z := simulation h (fun k v => f (x.acc (t.i k) v) (y.acc (t.j k) v))
    (by intros; rfl) (by
      intro k c m v _ e g
      try dsimp only
      rw [e,beq_iff_eq.mp g]; rfl) w 0 init.1
  try dsimp only at z
  rw [init.2.1,init.2.2.1,init.2.2.2] at z
  unfold join DFA.lang
  rw [z]
  constructor
  · exact fun e => ⟨_,_,Iff.rfl,Iff.rfl,e⟩
  rintro ⟨p,q,hp,hq,e⟩
  rwa [← Bool.eq_iff_iff.mpr hp,← Bool.eq_iff_iff.mpr hq]

-- A secondary path starts at every accepted split, or skips one letter.
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, v => v % 65536 :: unpack n (v >>> 16)

structure Sets where
  bits : Nat
  data : Nat → Nat
def Sets.atId (s : Sets) (j : Nat) :=
  let v := s.data j >>> (s.bits*(j%64))
  unpack (v % 256) (v >>> 8)

def mask : List Nat → Nat
  | [] => 0
  | i::l => 2^i ||| mask l

theorem bit (l : List Nat) (i : Nat) : (mask l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [mask]
  | cons j l ih => rw [mask,Nat.testBit_or,Nat.testBit_two_pow]; simp only [Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]; rw [eq_comm (a := j)]

def anyPath (y : DFA) (l : List Nat) (w : Word) := ∃ j ∈ l, y.acc j w = true

theorem same {l r} (h : mask l = mask r) (y w) : anyPath y l w ↔ anyPath y r w := by
  simp only [anyPath,← bit,h]

def spawn (skip : Bool) (x : DFA) (i : Nat) (c : Bool) :=
  if skip then [i] else if x.out (x.step c i) then [0] else []

def subOK (d x y : DFA) (t : Cert) (s : Sets) (skip : Bool) :=
  let paths := fun k => s.atId (t.j k)
  localOK d x t (fun k => (paths k).any y.out)
    (fun k c m => mask (paths m) == mask (spawn skip x (t.i k) c ++ (paths k).map (y.step c)))

def tailLang (skip : Bool) (x y : DFA) (i : Nat) (w : Word) :=
  if skip then ∃ v, Cut w v ∧ x.acc i v = true
  else ∃ u v, w = u ++ v ∧ u ≠ [] ∧ x.acc i u = true ∧ y.acc 0 v = true

theorem tailStep (skip : Bool) (x y : DFA) (i : Nat) (c : Bool) (w : Word)
    (xy : skip = true → y = x) :
    tailLang skip x y i (c::w) ↔
      tailLang skip x y (x.step c i) w ∨ anyPath y (spawn skip x i c) w := by
  cases skip
  · simp [tailLang,spawn,anyPath]
    constructor
    · rintro ⟨_|⟨d,u⟩,v,h,ne,p,q⟩
      · contradiction
      simp at h
      obtain ⟨rfl,rfl⟩ := h
      cases u with
      | nil => simp [DFA.acc] at p; simp [p,q]
      | cons e u => exact .inl ⟨_,_,rfl,by simp,p,q⟩
    · rintro (⟨u,v,rfl,_,p,q⟩|h)
      · exact ⟨c::u,v,rfl,by simp,p,q⟩
      obtain ⟨_,⟨p,rfl⟩,q⟩ := h
      exact ⟨[c],w,rfl,by simp,p,q⟩
  · rw [xy rfl]
    simp only [tailLang,spawn,anyPath,if_true,List.mem_singleton,exists_eq_left,Cut]
    constructor
    · rintro ⟨v,⟨_|⟨d,u⟩,e,t,h,rfl⟩,p⟩
      · simp at h; obtain ⟨rfl,rfl⟩ := h; exact .inr p
      simp at h; obtain ⟨rfl,rfl⟩ := h
      exact .inl ⟨_,⟨u,e,t,rfl,rfl⟩,p⟩
    · rintro (⟨v,⟨u,e,t,rfl,rfl⟩,p⟩|p)
      · exact ⟨_,⟨c::u,e,t,rfl,rfl⟩,p⟩
      exact ⟨_,⟨[],c,w,rfl,rfl⟩,p⟩

theorem subset {X Y} {x y : DFA} (hx : Has x X) (hy : Has y Y)
    (d : DFA) (t : Cert) (s : Sets) (skip : Bool)
    (xy : skip = true → y = x)
    (init : 0 < t.n ∧ t.q 0 = 0 ∧ t.i 0 = 0 ∧
      s.atId (t.j 0) = if skip then [] else if x.out 0 then [0] else [])
    (h : ∀ k, k < t.n → subOK d x y t s skip k) :
    Has d (if skip then cut X else cat X Y) := by
  subst X Y
  funext w
  apply propext
  unfold subOK at h
  dsimp only at h
  have z := simulation h (fun k v =>
      tailLang skip x y (t.i k) v ∨ anyPath y (s.atId (t.j k)) v)
    (by
      intro k _
      cases skip <;> simp [anyPath,tailLang,DFA.acc,Cut] <;> grind)
    (by
      intro k c m v _ e g
      try dsimp only
      rw [e,same (beq_iff_eq.mp g),tailStep skip x y _ _ _ xy]
      simp [anyPath,List.mem_append,DFA.acc,or_and_right,exists_or,or_assoc] <;> grind)
    w 0 init.1
  try dsimp only at z
  rw [init.2.1,init.2.2.1,init.2.2.2] at z
  unfold DFA.lang
  rw [z]
  cases skip
  · simp [tailLang,anyPath,cat]
    constructor
    · rintro (⟨u,v,rfl,_,p,q⟩|⟨_,⟨p,rfl⟩,q⟩)
      · exact ⟨u,v,rfl,p,q⟩
      exact ⟨[],_,rfl,p,q⟩
    rintro ⟨u,v,rfl,p,q⟩
    by_cases e : u = []
    · subst u; exact .inr ⟨0,⟨p,rfl⟩,q⟩
    exact .inl ⟨u,v,rfl,e,p,q⟩
  · simp [tailLang,anyPath,cut]

theorem reject {X} (h : Has ⟨0,0,0⟩ X) (w) : ¬ X w := by
  subst X
  have aux (i : Nat) : (DFA.mk 0 0 0).acc i w = false := by
    induction w generalizing i with
    | nil => simp [DFA.acc,DFA.out]
    | cons c w ih => exact ih _
  simp [DFA.lang,aux]

def inter (X Y : Lang) : Lang := fun w => X w ∧ Y w
def union (X Y : Lang) : Lang := fun w => X w ∨ Y w
def diff (X Y : Lang) : Lang := fun w => X w ∧ ¬ Y w
def minus (p q : Bool) := p && !q

theorem joinAnd (X Y) : join and X Y = inter X Y := by
  funext w; apply propext; simp [join,inter]
theorem joinOr (X Y) : join or X Y = union X Y := by
  funext w; apply propext; simp [join,union]; grind
theorem joinSub (X Y) : join minus X Y = diff X Y := by
  funext w; apply propext; simp [join,diff,minus]

theorem merge {f : Nat → Bool} (s n m : Nat) (a : ∀ i, s ≤ i → i < s+n → f i = true)
    (b : ∀ i, s+n ≤ i → i < s+n+m → f i = true) :
    ∀ i, s ≤ i → i < s+(n+m) → f i = true := by
  intro i l r
  by_cases h : i < s+n
  · exact a i l h
  exact b i (by omega) (by omega)
