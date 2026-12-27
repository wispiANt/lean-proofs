module

public import Four.CertHints

@[expose] public section

open Matrix Zhang Recht Recht.Two Recht.Three
open scoped MatrixOrder ComplexOrder
namespace UI4.Small.Cert.Fast
variable {n r : ℕ} [NeZero n] [NeZero r] {m : Type*} [Fintype m] [DecidableEq m]
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

lemma val_mul (F : Word → ℝ) (p q : Poly) :
    value F (mul p q) = value (fun u => value (fun v => F (u ++ v)) q) p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨a,u⟩ := t
    rw [mul,List.flatMap_cons]
    change value F (_ ++ mul p q) = _
    rw [val_append,ih,value_cons]
    apply congrArg (· + _)
    clear ih
    induction q with
    | nil => simp [value]
    | cons t q i =>
      obtain ⟨b,v⟩ := t
      simp only [List.map_cons]
      rw [value_cons,value_cons,i,Int.cast_mul,mul_add,mul_assoc]

def act (A : Autos n r) (k : ℕ) (w : Word) :=
  w.map (A.letterMap (Autos.index r (k/8)) (Autos.index n (k%8)))

def symmetric (A : Autos n r) (gs : List ℕ) (p : Poly) : Bool :=
  gs.all fun k => sort (rename (act A k) p) == sort p

def reduceLeft (A : Autos n r) (gs : List ℕ) : ℕ → ℕ → Word → Word
  | 0, _, w => w
  | t+1, k, w => match gs[k%4]? with
    | none => w
    | some a => reduceLeft A gs t (k/4) (act A a w)

def compress (A : Autos n r) (gs : List ℕ) : ℕ → Poly → Poly
  | _, [] => []
  | k, (a,w)::p => (a,reduceLeft A gs 8 (k%65536) w)::compress A gs (k/65536) p

def short (A : Autos n r) (gs : List ℕ) (k : ℕ) (p : Poly) :=
  sort (compress A gs k p)

def Invariant (A : Autos n r) (gs : List ℕ) (p : Poly) : Prop :=
  ∀ k ∈ gs, ∀ F : Word → ℝ, value (fun w => F (act A k w)) p = value F p

lemma invariant_of_check {A : Autos n r} {gs : List ℕ} {p : Poly}
    (h : symmetric A gs p = true) : Invariant A gs p := by
  intro k hk F
  have e := beq_iff_eq.mp (List.all_eq_true.mp h k hk)
  have s := congrArg (value F) e
  simp only [sort,val_sort_aux] at s
  simpa [rename,value,Function.comp_def] using s

lemma value_scale (F : Word → ℝ) (c : ℤ) (p : Poly) :
    value F (scale c p) = c * value F p := by
  induction p with
  | nil => simp [value,scale]
  | cons t p ih =>
    obtain ⟨a,w⟩ := t
    change value F ((c*a,w)::scale c p) = _
    rw [value_cons,value_cons,ih,Int.cast_mul,mul_add,mul_assoc]

variable {A : Autos n r} {gs : List ℕ} {p q : Poly}
lemma Invariant.append (hp : Invariant A gs p) (hq : Invariant A gs q) :
    Invariant A gs (p++q) := by
  intro k hk F
  rw [val_append,val_append,hp k hk,hq k hk]

lemma Invariant.scale (hp : Invariant A gs p) (c : ℤ) :
    Invariant A gs (scale c p) := by
  intro k hk F
  rw [value_scale,value_scale,hp k hk]

lemma inv_mix (ts : LDL.Row) (xs : List Poly) (h : xs.all (symmetric A gs) = true) :
    Invariant A gs (mix ts xs) := by
  induction ts generalizing xs with
  | nil => intro k hk F; rfl
  | cons c t ih =>
    cases xs with
    | nil => intro k hk F; rfl
    | cons p xs =>
      rw [List.all_cons,Bool.and_eq_true] at h
      exact ((invariant_of_check h.1).scale c).append (ih _ h.2)

lemma avg_short (s : Fin n → Slot m ℂ 1) (h : A.Valid) (k : ℕ)
    (hq : Invariant A gs q) :
    A.avg s (mul (short A gs k p) q) = A.avg s (mul p q) := by
  let F := fun u : Word => value (fun v => A.weight s (u ++ v)) q
  have g (a) (ha : a ∈ gs) (w) : F (act A a w) = F w := by
    unfold F
    rw [← hq a ha (fun v => A.weight s (act A a w ++ v))]
    have e (v) : A.weight s (act A a w ++ act A a v) = A.weight s (w ++ v) := by
      rw [act,act,← List.map_append,A.map_weight s h]
    simp only [e]
  have f (t u : ℕ) (w : Word) : F (reduceLeft A gs t u w) = F w := by
    induction t generalizing u w with
    | zero => rfl
    | succ t ih =>
      rw [reduceLeft]
      split
      · rfl
      · rename_i a e
        rw [ih,g a (List.mem_of_getElem? e)]
  rw [A.avg_value,A.avg_value,val_mul,val_mul,short,sort,val_sort_aux]
  change value F (compress A gs k p) = value F p
  induction p generalizing k with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨a,w⟩ := t
    rw [compress,value_cons,value_cons,f,ih]

end UI4.Small.Cert.Fast
