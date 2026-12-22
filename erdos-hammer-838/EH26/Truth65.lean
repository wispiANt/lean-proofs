module

public import EH26.Cert64
public import EH26.Truth64

/-! Allocate consecutive truth-table columns to the guard and atom occurrences
of a ranked program. Enumerate only the finite patterns of their respective
arities. Column allocation is independent of word length and of the real
matrix, and is shared by all programs in a certificate. -/

@[expose] public section
namespace EH26.Frame.Truth65
open Cert64 Search57 Valued.Indexed Valued.Indexed.Flat
open Sweep.Scalar Sweep.Scalar.Field.Uni
variable {a n : Nat} {B : Type}

abbrev Truth := Cert64.Table Sentence

def view (a : Nat) (rows : Truth) : Oracle (Fin a) Nat :=
  ⟨fun i p => readAt rows (key i p) (.truth false), fun _ _ _ => .truth false⟩

def column (i m : Nat) (f : Pattern (Fin a) → Sentence) : Truth :=
  (patterns (Sweep.finite a) m).map fun p => (key i p,f p)

private theorem fin_list {xs ys : List (Fin a)} (eq : xs.map Fin.val = ys.map Fin.val) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using eq.symm
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at eq
      rw [Fin.ext eq.1,ih eq.2]

theorem key_inj {i m : Nat} {p q : Pattern (Fin a)}
    (hp : p ∈ patterns (Sweep.finite a) m) (hq : q ∈ patterns (Sweep.finite a) m)
    (eq : key i p = key i q) : p = q := by
  cases p with | mk r xs us =>
    cases q with | mk s ys vs =>
      simp only [key,List.cons.injEq] at eq
      obtain ⟨_,rfl,e⟩ := eq
      have h1 := ((mem_patterns ..).mp hp).2.1
      have h2 := ((mem_patterns ..).mp hq).2.1
      change xs.length = r at h1
      change ys.length = r at h2
      have ex := congrArg (List.take r) e
      have eu := congrArg (List.drop r) e
      simp [h1,h2] at ex eu
      rw [fin_list ex,fin_list eu]

def Before (rows : Truth) (i : Nat) :=
  ∀ z ∈ rows, ∀ j ks, z.1 = j :: ks → j < i

theorem Before.append {xs ys : Truth} {i j : Nat} (hx : Before xs i)
    (hy : Before ys j) (le : i ≤ j) : Before (xs ++ ys) j := by
  intro z hz u ks e
  rcases List.mem_append.mp hz with m|m
  · exact Nat.lt_of_lt_of_le (hx z m _ _ e) le
  · exact hy z m _ _ e

theorem lookup {i m : Nat} (f : Pattern (Fin a) → Sentence)
    {p : Pattern (Fin a)} (hp : p ∈ patterns (Sweep.finite a) m)
    {pre : Truth} (h : Before pre i) (post : Truth) :
    (view a (pre ++ column i m f ++ post)).guard i p = f p := by
  let test := fun z : List Nat × Sentence => z.1 == key i p
  have miss : pre.find? test = none := by
    apply List.find?_eq_none.mpr
    intro z hz eq
    exact Nat.lt_irrefl i (h z hz i _ (eq_of_beq eq))
  have hit : (column i m f).find? test = some (key i p,f p) := by
    have ex : ((column i m f).find? test).isSome :=
      List.find?_isSome.mpr ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,beq_self_eq_true _⟩
    cases e : (column i m f).find? test with
    | none => rw [e] at ex; contradiction
    | some z =>
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some e)
      have ok := List.find?_some e
      change (key i q == key i p) = true at ok
      have eq : key i q = key i p := eq_of_beq ok
      rw [key_inj hq hp eq]
  change (((pre ++ column i m f ++ post).find? test).map Prod.snd).getD _ = _
  rw [List.find?_append,List.find?_append,miss,hit]
  rfl

structure Output where
  query : Query
  truth : Truth
  width : Nat

variable (t : Oracle (Fin a) B)

def compile : Search57.Program B → Nat → Output
  | .literal b, _ => ⟨.literal b,[],0⟩
  | .guard g xs, i => ⟨.lookup i xs,column i xs.length (t.guard g),1⟩
  | .atom k xs q, i => ⟨.lookup i xs,column i xs.length (t.atom k q),1⟩
  | .neg p, i =>
    let r := compile p i
    {r with query := .neg r.query}
  | .block n p, i =>
    let r := compile p i
    {r with query := .block n r.query}
  | .both p q, i =>
    let r := compile p i
    let s := compile q (i+r.width)
    ⟨.both r.query s.query,r.truth ++ s.truth,r.width + s.width⟩

theorem bound (p : Search57.Program B) (i : Nat) :
    Before (compile t p i).truth (i + (compile t p i).width) := by
  induction p generalizing i with
  | literal => exact fun _ m => by contradiction
  | guard | atom =>
    intro z hz j ks eq
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hz
    have e : i = j := (List.cons.inj eq).1
    subst j
    exact Nat.lt_succ_self _
  | neg _ ih | block _ _ ih => exact ih _
  | both p q ih jh =>
    simp only [compile,← Nat.add_assoc]
    exact (ih i).append (jh _) (Nat.le_add_right ..)

variable (e : Env R) (c : Fin n → Fin a)

theorem read_iff (f : Pattern (Fin a) → Sentence) {i : Nat} {pre : Truth}
    (h : Before pre i) (post : Truth) (xs : List Nat) (ρ : Nat → Fin n) :
    read (Sweep.finite a) e c ((view a (pre ++ column i xs.length f ++ post)).guard i)
      (xs.map ρ) ↔ read (Sweep.finite a) e c f (xs.map ρ) := by
  simp only [Search57.read,List.length_map]
  exact exists_congr fun b => and_congr_right fun m => by rw [lookup f m h post]

theorem run_iff (p : Search57.Program B) (i : Nat) (pre post : Truth)
    (h : Before pre i) (ρ : Nat → Fin n) :
    run (Sweep.finite a) (view a (pre ++ (compile t p i).truth ++ post)) e c
      (compile t p i).query.program ρ ↔ run (Sweep.finite a) t e c p ρ := by
  induction p generalizing i pre post ρ with
  | literal => rfl
  | guard g xs => exact read_iff e c (t.guard g) h post xs ρ
  | atom k xs q => exact read_iff e c (t.atom k q) h post xs ρ
  | neg _ ih => exact not_congr (ih i pre post h ρ)
  | block _ _ ih => exact exists_congr fun _ => ih i pre post h _
  | both p q ih jh =>
    have left := ih i pre ((compile t q (i+(compile t p i).width)).truth ++ post) h ρ
    have right := jh _ _ post (h.append (bound t p i) (Nat.le_add_right ..)) ρ
    simp only [compile, List.append_assoc] at left right ⊢
    exact and_congr left right

structure Batch where
  queries : List Query
  truth : Truth

end EH26.Frame.Truth65
