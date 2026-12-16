module

public import Q4.Families
public import Q4.Grundy

@[expose] public section

namespace Crim
open FA

def Fs (r : Nat → Prop) : Lang := fun w => ∃ i, r i ∧ w = F i
def Gs (r : Nat → Prop) : Lang := fun w => ∃ i, r i ∧ w = G i
def Fe := Fs (fun i => i % 2 = 0)
def Ge := Gs (fun i => i % 2 = 0)
def Fo := Fs (fun i => i % 2 = 1)
def Go := Gs (fun i => i % 2 = 1)
def Fp := Fs (fun i => i % 2 = 0 ∧ 0 < i)
def Gp := Gs (fun i => i % 2 = 0 ∧ 0 < i)
def F3 := Fs (fun i => i % 2 = 1 ∧ 3 ≤ i)
def G3 := Gs (fun i => i % 2 = 1 ∧ 3 ≤ i)
def letter (c : Bool) : Lang := fun w => w = [c]

local infixl:70 " ⋅ " => cat
local infixl:60 " ∪ₗ " => union

def L := Fo ∪ₗ Go
/-- The three families for Conway pair (1,0). -/
def C := L ∪ₗ Fo ⋅ L ⋅ Go ∪ₗ Fo ⋅ Fo ⋅ letter a ⋅ letter b ⋅ Go ⋅ Go
/-- All even normal ones, including the four extra families and their transposes. -/
def S := C
  ∪ₗ Fe ⋅ Fp ⋅ Go ∪ₗ Fo ⋅ Gp ⋅ Ge
  ∪ₗ Fp ⋅ Gp ⋅ Go ∪ₗ Fo ⋅ Fp ⋅ Gp
  ∪ₗ Fe ⋅ Fo ⋅ Gp ⋅ Go ∪ₗ Fo ⋅ Fp ⋅ Go ⋅ Ge
  ∪ₗ Fe ⋅ Fo ⋅ Fo ⋅ letter b ⋅ G3 ∪ₗ F3 ⋅ letter a ⋅ Go ⋅ Go ⋅ Ge

namespace Bridge
open FA.Data

theorem single (d : DFA) (c : Bool) (good bad : Nat)
    (h : d.out 0 = false ∧ d.out good = true ∧ d.out bad = false)
    (s : ∀ x, d.step x 0 = (if x = c then good else bad) ∧
     d.step x good = bad ∧ d.step x bad = bad) : d.lang = letter c := by
  have dead (w) : d.acc bad w = false := by
    induction w with
    | nil => exact h.2.2
    | cons x w ih => rw [DFA.acc,(s x).2.2,ih]
  funext w
  unfold DFA.lang letter
  cases w with
  | nil => simp [DFA.acc,h.1]
  | cons x w =>
    rw [DFA.acc,(s x).1]
    by_cases e : x = c
    · subst x
      cases w with
      | nil => simp [DFA.acc,h.2.1]
      | cons y w => simp [DFA.acc,(s y).2.1,dead]
    simp [e,dead]

theorem ea : la = letter a := single dla a 1 2 (by decide) (by decide)
theorem eb : lb = letter b := single dlb b 2 1 (by decide) (by decide)

theorem unary (d : DFA) (c : Bool)
    (h : d.out 0 = true ∧ d.out 1 = false)
    (s : ∀ x, d.step x 0 = (if x = c then 0 else 1) ∧ d.step x 1 = 1) :
    d.lang = fun w => ∃ i, w = List.replicate i c := by
  have dead (w) : d.acc 1 w = false := by
    induction w with
    | nil => exact h.2
    | cons x w ih => rw [DFA.acc,(s x).2,ih]
  funext w
  apply propext
  unfold DFA.lang
  induction w with
  | nil => exact iff_of_true h.1 ⟨0,rfl⟩
  | cons x w ih =>
    rw [DFA.acc,(s x).1]
    constructor
    · split
      · intro p
        obtain ⟨i,rfl⟩ := ih.mp p
        exact ⟨i+1,by simp [List.replicate_succ, *]⟩
      simp [dead]
    rintro ⟨_|i,e⟩
    · contradiction
    simp [List.replicate_succ] at e
    rw [if_pos e.1]
    exact ih.mpr ⟨i,e.2⟩

theorem ua : asOnly = fun w => ∃ i, w = A i := unary dasOnly a (by decide) (by decide)
theorem ub : bsOnly = fun w => ∃ i, w = B i := unary dbsOnly b (by decide) (by decide)
theorem allWords (w) : anyWord w := by
  induction w with
  | nil => rfl
  | cons c w ih => cases c <;> exact ih

theorem par : parity = fun w => w.length % 2 = 0 := by
  have aux (w : Word) : (dparity.acc 0 w = true ↔ w.length % 2 = 0) ∧
      (dparity.acc 1 w = true ↔ w.length % 2 = 1) := by
    induction w with
    | nil => decide
    | cons c w ih =>
      have e : dparity.step c 0 = 1 ∧ dparity.step c 1 = 0 := by cases c <;> decide
      rw [DFA.acc,DFA.acc,e.1,e.2,ih.1,ih.2,List.length_cons]
      omega
  exact funext fun w => propext (aux w).1

theorem liveEq : live = Live := by
  change (la ⋅ anyWord ⋅ lb) = Live
  rw [ea,eb]
  funext w
  apply propext
  constructor
  · rintro ⟨_,_,rfl,⟨_,t,rfl,rfl,_⟩,rfl⟩
    exact ⟨t,rfl⟩
  rintro ⟨t,rfl⟩
  exact ⟨_,_,rfl,⟨[a],t,rfl,rfl,allWords t⟩,rfl⟩

theorem epsEq : eps = fun w => w = [] := by
  change inter asOnly bsOnly = _
  rw [ua,ub]
  funext w; apply propext
  constructor
  · rintro ⟨⟨_|i,rfl⟩,⟨_|j,h⟩⟩ <;> first | rfl | exact h | simp [A,B,List.replicate_succ,a,b] at h
  rintro rfl; exact ⟨⟨0,rfl⟩,⟨0,rfl⟩⟩

theorem efe : fe = Fe := by
  change (la ⋅ inter bsOnly parity) = _
  rw [ea,ub,par]
  funext w; apply propext
  constructor
  · rintro ⟨_,_,rfl,rfl,⟨i,rfl⟩,h⟩
    exact ⟨i,by simpa [B] using h,rfl⟩
  rintro ⟨i,h,rfl⟩
  exact ⟨[a],B i,rfl,rfl,⟨i,rfl⟩,by simpa [B]⟩

theorem ege : ge = Ge := by
  change (inter asOnly parity ⋅ lb) = _
  rw [eb,ua,par]
  funext w; apply propext
  constructor
  · rintro ⟨_,_,rfl,⟨⟨i,rfl⟩,h⟩,rfl⟩
    exact ⟨i,by simpa [A] using h,rfl⟩
  rintro ⟨i,h,rfl⟩
  exact ⟨A i,[b],rfl,⟨⟨i,rfl⟩,by simpa [A]⟩,rfl⟩

theorem incF (r s : Nat → Prop) (h : ∀ i, r i ↔ s (i+1)) (z : ¬ s 0) :
    (Fs r ⋅ letter b) = Fs s := by
  funext w; apply propext
  constructor
  · rintro ⟨_,_,rfl,⟨i,p,rfl⟩,rfl⟩
    exact ⟨i+1,(h i).mp p,by simp [F,B,List.replicate_succ']⟩
  rintro ⟨_|i,p,rfl⟩
  · contradiction
  exact ⟨F i,[b],by simp [F,B,List.replicate_succ'],⟨i,(h i).mpr p,rfl⟩,rfl⟩

theorem incG (r s : Nat → Prop) (h : ∀ i, r i ↔ s (i+1)) (z : ¬ s 0) :
    (letter a ⋅ Gs r) = Gs s := by
  funext w; apply propext
  constructor
  · rintro ⟨_,_,rfl,rfl,⟨i,p,rfl⟩⟩
    exact ⟨i+1,(h i).mp p,by simp [G,A,List.replicate_succ]⟩
  rintro ⟨_|i,p,rfl⟩
  · contradiction
  exact ⟨[a],G i,by simp [G,A,List.replicate_succ],rfl,⟨i,(h i).mpr p,rfl⟩⟩

theorem efo : fo = Fo := by
  change (fe ⋅ lb) = _
  rw [efe,eb]
  apply incF <;> first | decide | (intro i; omega)

theorem efp : fp = Fp := by
  change (fo ⋅ lb) = _
  rw [efo,eb]
  apply incF <;> first | decide | (intro i; omega)

theorem ef3 : f3 = F3 := by
  change (fp ⋅ lb) = _
  rw [efp,eb]
  apply incF <;> first | decide | (intro i; omega)

theorem ego : go = Go := by
  change (la ⋅ ge) = _
  rw [ege,ea]
  apply incG <;> first | decide | (intro i; omega)

theorem egp : gp = Gp := by
  change (la ⋅ go) = _
  rw [ego,ea]
  apply incG <;> first | decide | (intro i; omega)

theorem eg3 : g3 = G3 := by
  change (la ⋅ gp) = _
  rw [egp,ea]
  apply incG <;> first | decide | (intro i; omega)

theorem el : lines = L := by
  change (fo ∪ₗ go) = _
  rw [efo,ego]; rfl

theorem ec : target = C := by
  change (lines ∪ₗ fo ⋅ lines ⋅ go ∪ₗ fo ⋅ fo ⋅ la ⋅ lb ⋅ go ⋅ go) = _
  rw [el,efo,ego,ea,eb]; rfl

theorem es : strong = S := by
  change (target
    ∪ₗ fe ⋅ fp ⋅ go ∪ₗ fo ⋅ gp ⋅ ge
    ∪ₗ fp ⋅ gp ⋅ go ∪ₗ fo ⋅ fp ⋅ gp
    ∪ₗ fe ⋅ fo ⋅ gp ⋅ go ∪ₗ fo ⋅ fp ⋅ go ⋅ ge
    ∪ₗ fe ⋅ fo ⋅ fo ⋅ lb ⋅ g3 ∪ₗ f3 ⋅ la ⋅ go ⋅ go ⋅ ge) = _
  rw [ec,efe,ege,efo,ego,efp,egp,ef3,eg3,ea,eb]; rfl

def Pre (X : Lang) := inter live (cut (bsOnly ⋅ X ⋅ asOnly))

theorem pre {X w} : Pre X w ↔ Live w ∧ ∃ u, Next w u ∧ X u := by
  unfold Pre
  rw [liveEq,ub,ua]
  constructor
  · rintro ⟨l,_,c,_,_,rfl,⟨_,u,rfl,⟨i,rfl⟩,p⟩,⟨j,rfl⟩⟩
    exact ⟨l,u,⟨i,j,c⟩,p⟩
  rintro ⟨l,u,⟨i,j,c⟩,p⟩
  exact ⟨l,_,c,_,_,rfl,⟨_,u,rfl,⟨i,rfl⟩,p⟩,⟨j,rfl⟩⟩

theorem introPre {X w v} (l : Live w) (m : Next w v) (p : X v) : Pre X w :=
  pre.mpr ⟨l,v,m,p⟩

theorem evenEq {w} : evenLive w ↔ Live w ∧ w.length % 2 = 0 := by
  change inter live parity w ↔ _
  rw [liveEq,par]; rfl

theorem oddEq {w} : oddLive w ↔ Live w ∧ w.length % 2 ≠ 0 := by
  change diff live parity w ↔ _
  rw [liveEq,par]; rfl

theorem sEven {w} (p : S w) : Live w ∧ w.length % 2 = 0 := by
  apply evenEq.mp
  rw [← es] at p
  exact Classical.byContradiction fun e => strongEven w ⟨p,e⟩

theorem subC {w} (p : C w) : S w := by
  apply Or.inl; apply Or.inl; apply Or.inl; apply Or.inl
  apply Or.inl; apply Or.inl; apply Or.inl; exact Or.inl p
