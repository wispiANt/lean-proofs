module

public import EH26.Joint55
public import EH26.Pivot54

/-! Integer signs suffice to interpret a rational pivot span on one side.
The list of occurrences can have repetitions and redundant columns. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Group58
open Std Lean.Grind Linear Sweep Sweep.Flags Pivot54
variable {J I G : Type} [IntModule G] [LT G]
    {d : Directions I} {ls : List J} {ts gs : List (Flags.Col J I)} {X : List G}
    {x y : Flags.Col J I} {a b : G}

def Signs (d : Directions I) (ls : List J) (ts : List (Flags.Col J I)) (X : List G) :=
  ∀ p : Row, (d.leading (combine ts p) ls = some false ↔ dot p X < 0) ∧
    (d.leading (combine ts p) ls = some true ↔ 0 < dot p X)

def Graph (ts : List (Flags.Col J I)) (X : List G) (x : Flags.Col J I) (a : G) :=
  ∃ n : Nat, 0 < n ∧ ∃ p : Row, combine ts p = mul n x ∧ dot p X = n • a

section
omit [LT G]
theorem exists_value (div : Divisible G) (h : Span ts x) : ∃ a, Graph ts X x a := by
  obtain ⟨n,hn,p,hp⟩ := clears ts h
  cases n with
  | zero => contradiction
  | succ n =>
    obtain ⟨a,e⟩ := div n (dot p X)
    exact ⟨a,_,hn,p,hp,e.symm⟩

theorem Graph.add (h : Graph ts X x a) (k : Graph ts X y b) :
    Graph ts X (Flags.add x y) (a+b) := by
  obtain ⟨n,hn,p,hp,e⟩ := h
  obtain ⟨m,hm,q,hq,f⟩ := k
  refine ⟨n*m,Nat.mul_pos hn hm,sum (Linear.times m p) (Linear.times n q),?_,?_⟩
  · funext j i
    have u := congrFun (congrFun hp j) i
    have v := congrFun (congrFun hq j) i
    simp only [combine,dot_sum,dot_times,Ring.zsmul_eq_intCast_mul,Rat.intCast_natCast,
      Rat.natCast_mul,Flags.add,mul,Flags.times,plus] at u v ⊢
    rw [u,v]
    grind
  · rw [dot_sum,dot_times,dot_times,e,f,IntModule.zsmul_natCast_eq_nsmul,
      IntModule.zsmul_natCast_eq_nsmul,← NatModule.mul_nsmul,← NatModule.mul_nsmul,
      Nat.mul_comm m n,NatModule.nsmul_add]

theorem Graph.neg (h : Graph ts X x a) :
    Graph ts X (mul (-1) x) (-a) := by
  obtain ⟨n,hn,p,hp,e⟩ := h
  refine ⟨n,hn,Linear.times (-1) p,?_,?_⟩
  · funext j i
    have u := congrFun (congrFun hp j) i
    simp only [combine,dot_neg,mul,Flags.times] at u ⊢
    rw [u]
    grind
  · rw [dot_neg,e,← IntModule.zsmul_natCast_eq_nsmul,
      ← IntModule.zsmul_natCast_eq_nsmul,IntModule.zsmul_neg]

end
variable [LE G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G]

def Stable (d : Directions I) :=
  ∀ n : Nat, 0 < n → ∀ z, d.sign (Flags.times n z) = d.sign z

theorem Graph.signs (h : Graph ts X x a) (stable : Stable d) (s : Signs d ls ts X) :
    (d.leading x ls = some false ↔ a < 0) ∧ (d.leading x ls = some true ↔ 0 < a) := by
  obtain ⟨n,hn,p,hp,e⟩ := h
  have lead : d.leading (mul n x) ls = d.leading x ls := by
    clear s
    induction ls with
    | nil => rfl
    | cons j js ih =>
      rw [Directions.leading,Directions.leading,ih]
      exact congrArg (fun t => Option.or t (d.leading x js)) (stable n hn (x j))
  have z := s p
  rw [hp,lead,e] at z
  cases n with
  | zero => contradiction
  | succ n =>
    have neg := scale_lt n (x := a) (y := 0)
    have pos := scale_lt n (x := 0) (y := a)
    rw [NatModule.nsmul_zero] at neg pos
    exact ⟨z.1.trans neg,z.2.trans pos⟩

theorem Graph.unique (h : Graph ts X x a) (k : Graph ts X x b)
    (stable : Stable d) (s : Signs d ls ts X) : a = b := by
  have z := (h.add k.neg).signs stable s
  have vanish : d.leading (Flags.add x (mul (-1) x)) ls = none := by
    apply (d.all_zero ..).mpr
    intro j _
    apply (d.vanishes _).mpr
    intro i
    simp [Flags.add,plus,mul,Flags.times] <;> grind
  rw [vanish] at z
  grind

end EH26.Frame.Group58
