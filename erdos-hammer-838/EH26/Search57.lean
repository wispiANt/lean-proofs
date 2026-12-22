module

public import EH26.AssembleDecoder
public import EH26.LiftSheet
public import EH26.Rank54

/-! Enumerate truth assignments at the sorted color patterns of
each ranked lookup, including repeated indices. A positive or negative
scalar test for every guess constrains the *same* parameter environment.
The resulting word sentence has no oracle and no length cutoff. -/

@[expose] public section
namespace EH26.Frame.Search57
open Valued.Indexed Valued.Indexed.Flat
open Sweep.Scalar Sweep.Scalar.Field.Uni
variable {C B : Type} {n m : Nat}

structure Oracle (C B : Type) where
  guard : B → Pattern C → Sentence
  atom : Valued.Indexed.Key Unit → Code → Pattern C → Sentence

abbrev Program (B : Type) := Index Unit B Code

structure Choice (C : Type) where
  word : Word C
  test : Sentence

def branch (m : Nat) (is : List Nat) (p : Pattern C) (q : Sentence)
    (d : Choice C) (b : Bool) : Choice C :=
  ⟨if b then orWord (hit m is p) d.word else d.word,
    .both (if b then q else .neg q) d.test⟩

def guess (m : Nat) (is : List Nat) (f : Pattern C → Sentence) :
    List (Pattern C) → List (Choice C)
  | [] => [⟨literal false,.truth true⟩]
  | p::ps => (guess m is f ps).flatMap fun d =>
      [branch m is p (f p) d false,branch m is p (f p) d true]

def combine (a b : Choice C) : Choice C := ⟨.both a.word b.word,.both a.test b.test⟩

variable (cs : Sweep.Enum C) (t : Oracle C B)

def propose (m : Nat) : Program B → List (Choice C)
  | .literal b => [⟨literal b,.truth true⟩]
  | .guard g is => guess m is (t.guard g) (patterns cs is.length)
  | .atom k is q => guess m is (t.atom k q) (patterns cs is.length)
  | .neg p => (propose m p).map fun d => ⟨.neg d.word,d.test⟩
  | .both p q => (propose m p).flatMap fun a => (propose m q).map (combine a)
  | .block r p => (propose (m+r) p).map fun d => ⟨blocks m r d.word,d.test⟩

variable (e : Env R)

def read (c : Fin n → C) (f : Pattern C → Sentence) (xs : List (Fin n)) :=
  ∃ p ∈ patterns cs xs.length, Occurs p c xs ∧ (f p).holds (ops R) e

def run (c : Fin n → C) (p : Program B) (ρ : Nat → Fin n) :=
  p.holds (fun g => read cs e c (t.guard g)) (fun k is q => read cs e c (t.atom k q) is) ρ

theorem exists_guess (is : List Nat) (f : Pattern C → Sentence) (ps : List (Pattern C)) :
    ∃ d ∈ guess m is f ps, d.test.holds (ops R) e := by
  induction ps with
  | nil => exact ⟨_,.head _,rfl⟩
  | cons p ps ih =>
    obtain ⟨d,h,k⟩ := ih
    by_cases a : (f p).holds (ops R) e
    · exact ⟨_,List.mem_flatMap.mpr ⟨d,h,.tail _ (.head _)⟩,a,k⟩
    exact ⟨_,List.mem_flatMap.mpr ⟨d,h,.head _⟩,a,k⟩

theorem exists_choice (p : Program B) (m : Nat) :
    ∃ d ∈ propose cs t m p, d.test.holds (ops R) e := by
  induction p generalizing m with
  | literal => exact ⟨_,.head _,rfl⟩
  | guard | atom => exact exists_guess e _ _ _
  | neg _ ih =>
    obtain ⟨d,h,k⟩ := ih m
    exact ⟨_,List.mem_map.mpr ⟨d,h,rfl⟩,k⟩
  | block r _ ih =>
    obtain ⟨d,h,k⟩ := ih (m+r)
    exact ⟨_,List.mem_map.mpr ⟨d,h,rfl⟩,k⟩
  | both _ _ ih jh =>
    obtain ⟨d,h,k⟩ := ih m
    obtain ⟨a,b,c⟩ := jh m
    exact ⟨_,List.mem_flatMap.mpr ⟨d,h,List.mem_map.mpr ⟨a,b,rfl⟩⟩,k,c⟩

variable (c : Nat → C) {ρ : Nat → Fin n} {σ : Nat → Nat}

theorem guess_correct (agree : Agrees m ρ σ) (is : List Nat) (f : Pattern C → Sentence)
    (ps : List (Pattern C)) (d : Choice C) (mem : d ∈ guess m is f ps)
    (ok : d.test.holds (ops R) e) :
    d.word.holds n c σ ↔ ∃ p ∈ ps, Occurs p (color c) (is.map ρ) ∧ (f p).holds (ops R) e := by
  induction ps generalizing d with
  | nil =>
    obtain rfl := List.mem_singleton.mp mem
    simp [literal_iff]
  | cons p ps ih =>
    obtain ⟨a,b,h⟩ := List.mem_flatMap.mp mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · change (¬ (f p).holds (ops R) e) ∧ a.test.holds (ops R) e at ok
      simpa only [branch,Bool.false_eq_true,if_false,List.mem_cons,exists_eq_or_imp,
        ok.1,and_false,false_or] using (ih a b ok.2)
    · change (f p).holds (ops R) e ∧ a.test.holds (ops R) e at ok
      simp only [branch,if_true,List.mem_cons,exists_eq_or_imp,orWord_iff,
        hit_iff c agree,ok.1,and_true,ih a b ok.2]

theorem correct (agree : Agrees m ρ σ) (p : Program B) (d : Choice C)
    (mem : d ∈ propose cs t m p) (ok : d.test.holds (ops R) e) :
    d.word.holds n c σ ↔ run cs t e (color c) p ρ := by
  unfold run
  induction p generalizing m ρ σ d with
  | literal =>
    obtain rfl := List.mem_singleton.mp mem
    exact literal_iff _ _ _
  | guard | atom =>
    simp only [Index.holds,read,List.length_map]
    exact guess_correct e c agree _ _ _ d mem ok
  | neg _ ih =>
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp mem
    exact not_congr (ih agree a h ok)
  | both _ _ ih jh =>
    obtain ⟨a,h,z⟩ := List.mem_flatMap.mp mem
    obtain ⟨b,k,rfl⟩ := List.mem_map.mp z
    exact and_congr (ih agree a h ok.1) (jh agree b k ok.2)
  | block r _ ih =>
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp mem
    exact blocks_iff c agree r _ _ (fun _ _ l => ih l a h ok)

theorem closed (p : Program B) (d : Choice C) (mem : d ∈ propose cs t 0 p)
    (ok : d.test.holds (ops R) e) :
    (close d.word).holds n c (fun _ => n) ↔ ∀ i : Fin n, run cs t e (color c) p (fun _ => i) := by
  have h (i : Fin n) : Agrees 0 (fun _ => i) (EH25.SweepCodes.put (fun _ => n) 0 i.val) := by
    intro j; simp [EH25.SweepCodes.put]
  rw [Flat.close,Sweep.Formula.holds,Sweep.Formula.holds]
  constructor
  · intro u i
    apply (correct cs t e c (h i) p d mem ok).mp
    exact Classical.byContradiction fun no => u ⟨_,i.isLt,no⟩
  rintro all ⟨i,m,r⟩
  exact r ((correct cs t e c (h ⟨i,m⟩) p d mem ok).mpr (all _))

end EH26.Frame.Search57
