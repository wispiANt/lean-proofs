module

public import Four.CertDigits

@[expose] public section
open Matrix Zhang Recht Recht.Two Recht.Three
open scoped MatrixOrder ComplexOrder
namespace UI4.Small.Cert.Fast
variable {n r : ℕ} [NeZero n] [NeZero r] {m : Type*} [Fintype m] [DecidableEq m]

/-- Compressed dictionary of word representatives. The integer index does not
need to be canonical, but each term must agree with the indicated representative. -/
def lookup (d i : ℕ) : Word :=
  let x := (d >>> (24*i)) % 16777216
  if x < 32 then []
  else if x < 1024 then [x%32]
  else if x < 32768 then [(x/32)%32,x%32]
  else if x < 1048576 then [(x/1024)%32,(x/32)%32,x%32]
  else [(x/32768)%32,(x/1024)%32,(x/32)%32,x%32]

def insertTerm (i : ℕ) (c : ℤ) : Option (ℕ × ℤ) → Option (ℕ × ℤ)
  | none => none
  | some (a,u) => some (c.natAbs+a,c*((1:ℕ) <<< (56*i) : ℕ)+u)

def score (A : Autos n r) (d : ℕ) : ℕ → Poly → Option (ℕ × ℤ)
  | _,[] => some (0,0)
  | t,(c,w)::p =>
    let i := (t/256)%65536
    if fastKey A (t%256) w == lookup d i then
      insertTerm i c (score A d (t/16777216) p)
    else none

def Report (m : Type*) [Fintype m] [DecidableEq m] (A : Autos n r) (d : ℕ) (p : Poly)
    (a : ℕ) (u : ℤ) : Prop :=
  ∀ s : Fin n → Slot m ℂ 1, Digits (fun i => A.weight s (lookup d i)) a u (A.avg s p)

variable {A : Autos n r} {d : ℕ} {p q : Poly} {a b : ℕ} {u v : ℤ}

lemma shift_radix (i : ℕ) : (↑((1:ℕ) <<< (56*i)) : ℤ) = (radix:ℤ)^i := by
  rw [Nat.shiftLeft_eq,one_mul,pow_mul,radix,Nat.cast_pow]

lemma scored (m : Type*) [Fintype m] [DecidableEq m] (h : A.Valid) (t : ℕ)
    (e : score A d t p = some (a,u)) : Report m A d p a u := by
  intro s
  rw [A.avg_value]
  induction p generalizing t a u with
  | nil =>
    simp only [score,Option.some.injEq,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    rw [show value (A.weight s) [] = 0 by simp [value]]
    exact .zero
  | cons z p ih =>
    obtain ⟨c,w⟩ := z
    simp only [score,beq_iff_eq] at e
    split at e
    · rename_i he
      cases heq : score A d (t/16777216) p with
      | none => simp [heq,insertTerm] at e
      | some y =>
        obtain ⟨b,v⟩ := y
        simp only [heq,insertTerm,Option.some.injEq,Prod.mk.injEq] at e
        obtain ⟨rfl,rfl⟩ := e
        rw [value_cons,← fastKey_preserves A s h (t%256),he,shift_radix]
        exact (Digits.term _ _).add (ih _ heq)
    · contradiction

lemma Report.empty (m : Type*) [Fintype m] [DecidableEq m] : Report m A d [] 0 0 := by
  intro s
  rw [A.avg_value,show value (A.weight s) [] = 0 by simp [value]]
  exact .zero

lemma Report.congr (h : Report m A d p a u)
    (e : ∀ s : Fin n → Slot m ℂ 1, A.avg s q = A.avg s p) : Report m A d q a u := by
  intro s
  rw [e]; exact h s

lemma Report.join (h : Report m A d p a u) (g : Report m A d q b v) :
    Report m A d (p++q) (a+b) (u+v) := by
  intro s
  rw [A.avg_add]
  exact (h s).add (g s)

lemma Report.split (k : ℕ) (h : Report m A d (p.take k) a u) (g : Report m A d (p.drop k) b v) :
    Report m A d p (a+b) (u+v) := by
  simpa only [List.take_append_drop] using h.join g

lemma Report.rows {ps : List Poly} (k : ℕ)
    (h : Report m A d (ps.take k).flatten a u) (g : Report m A d (ps.drop k).flatten b v) :
    Report m A d ps.flatten (a+b) (u+v) := by
  simpa only [← List.flatten_append,List.take_append_drop] using h.join g

lemma Report.cons (ha : A.Valid) {g : Block} {gs : List Block}
    (h : Report m A d g.expansion a u) (hs : Report m A d (combine A gs) b v) :
    Report m A d (combine A (g::gs)) (a+b) (u+v) := by
  apply (h.join hs).congr
  intro s
  rw [combine,A.avg_tidy,A.avg_add,avg_canonical A s ha,A.avg_add]

lemma Report.finish {gs : List Block} {D : ℤ}
    (h : Report m A d (target n) a u) (g : Report m A d (combine A gs) b v)
    (hmass : D.natAbs*a+20*b < radix) (heq : D*u+(-20)*v = 0) : Cancel m A D gs := by
  intro s
  have e := ((h s).scale D).add ((g s).scale (-20))
  have z := e.cancel hmass heq
  push_cast at z
  linarith

end UI4.Small.Cert.Fast
