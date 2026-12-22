module

public import EH26.SweepTrack

/-! First-order index formulas with
shadowing over any finite alphabet, including complement and projection. -/

@[expose] public section
namespace EH26.Sweep

inductive Formula (A : Type) where
  | color (v : Nat) (a : A)
  | eq (v w : Nat)
  | lt (v w : Nat)
  | neg (body : Formula A)
  | both (left right : Formula A)
  | bind (v : Nat) (body : Formula A)

namespace Formula
open EH25.SweepCodes
variable {A : Type}

abbrev Letter (A : Type) := A × (Nat → Bool)

/-- An out-of-range variable has no marked position. -/
def holds (n : Nat) (c : Nat → A) (ρ : Nat → Nat) : Formula A → Prop
  | color v a => ρ v < n ∧ c (ρ v) = a
  | eq v w => ρ v < n ∧ ρ v = ρ w
  | lt v w => ρ w < n ∧ ρ v < ρ w
  | neg p => ¬ holds n c ρ p
  | both p q => holds n c ρ p ∧ holds n c ρ q
  | bind v p => ∃ i, i < n ∧ holds n c (put ρ v i) p

def tag (c : Nat → A) (ρ : Nat → Nat) (i : Nat) : Letter A :=
  (c i,fun v => decide (ρ v = i))

def replace (v : Nat) (x : Letter A × Bool) : Letter A :=
  (x.1.1,put x.1.2 v x.2)

def existsAt (v : Nat) (d : DFA (Letter A)) : DFA (Letter A) :=
  DFA.project ((DFA.singleton Prod.snd).combine (d.relabel (replace v)) (· && ·))

theorem existsAt_iff (v n : Nat) (d : DFA (Letter A)) (c : Nat → A) (ρ : Nat → Nat) :
    (existsAt v d).accepts ((List.range n).map (tag c ρ)) = true ↔
      ∃ i, i < n ∧ d.accepts ((List.range n).map (tag c (put ρ v i))) = true := by
  rw [existsAt,DFA.project_range]
  simp only [DFA.combine_accepts,Bool.and_eq_true,DFA.singleton_range,DFA.relabel_accepts,
    List.map_map,Function.comp_def]
  have changeWord (b : Nat → Bool) (i : Nat) (h : ∀ j, j < n → b j = decide (i = j)) :
      ((List.range n).map fun j => replace v (tag c ρ j,b j)) =
      ((List.range n).map (tag c (put ρ v i))) := by
    apply List.map_congr_left
    intro j hj
    refine Prod.ext rfl ?_
    funext w
    by_cases e : w = v <;> simp [replace,tag,put,e,h j (List.mem_range.mp hj)]
  constructor
  · rintro ⟨b,⟨i,hi,h⟩,ok⟩
    rw [changeWord b i h] at ok
    exact ⟨i,hi,ok⟩
  · rintro ⟨i,hi,ok⟩
    refine ⟨fun j => decide (i = j),⟨i,hi,fun _ _ => rfl⟩,?_⟩
    rwa [changeWord _ i (fun _ _ => rfl)]

variable [DecidableEq A]

def compile : Formula A → DFA (Letter A)
  | color v a => DFA.hit fun x => x.2 v && decide (x.1 = a)
  | eq v w => DFA.hit fun x => x.2 v && x.2 w
  | lt v w => (DFA.avoid (fun x => x.2 v) (fun x => x.2 w)).neg
  | neg p => p.compile.neg
  | both p q => p.compile.combine q.compile (· && ·)
  | bind v p => existsAt v p.compile

theorem compile_iff (p : Formula A) (n : Nat) (c : Nat → A) (ρ : Nat → Nat) :
    p.compile.accepts ((List.range n).map (tag c ρ)) = true ↔ holds n c ρ p := by
  induction p generalizing ρ with
  | color v a | eq v a =>
    simp only [compile,DFA.hit_accepts,List.any_map,List.any_eq_true,Function.comp_apply,
      List.mem_range,tag,Bool.and_eq_true,decide_eq_true_eq,holds]
    grind
  | lt v w =>
    simp only [compile,DFA.neg_accepts,Bool.not_eq_true',← Bool.not_eq_true,DFA.avoid_iff,
      List.pairwise_map,pairs_range,tag,decide_eq_true_eq,holds]
    constructor
    · intro h
      apply Classical.byContradiction
      exact fun no => h (by grind)
    · exact fun h no => no (ρ v) (ρ w) h.2 h.1 ⟨rfl,rfl⟩
  | neg p ih =>
    simp only [compile,DFA.neg_accepts,Bool.not_eq_true',← Bool.not_eq_true,ih,holds]
  | both p q ip iq => simp only [compile,DFA.combine_accepts,Bool.and_eq_true,ip,iq,holds]
  | bind v p ih => simp only [compile,existsAt_iff,ih,holds]

def automaton (p : Formula A) : DFA A :=
  p.compile.relabel fun a => (a,fun _ => false)

theorem initial (p : Formula A) (n : Nat) (c : Nat → A) :
    p.automaton.accepts ((List.range n).map c) = true ↔
      holds n c (fun _ => n) p := by
  rw [automaton,DFA.relabel_accepts,List.map_map,← compile_iff]
  have h : (List.range n).map ((fun a => (a,fun _ : Nat => false)) ∘ c) =
      (List.range n).map (tag c (fun _ => n)) := by
    apply List.map_congr_left
    intro i hi
    have ne : n ≠ i := Nat.ne_of_gt (List.mem_range.mp hi)
    simp [tag,ne]
  rw [h]

def valid (alphabet : Enum A) (p : Formula A) := p.automaton.universal alphabet.list

/-- Validity over all nonempty colored finite orders. No supplied
cutoff, finite assignment set or automata-correctness hypothesis. -/
theorem valid_iff (alphabet : Enum A) (p : Formula A) :
    valid alphabet p = true ↔ ∀ n, 0 < n → ∀ c : Nat → A, holds n c (fun _ => n) p := by
  rw [valid,DFA.universal_iff _ _ alphabet.all]
  constructor
  · intro h n hn c
    exact (p.initial n c).mp (h _ (by simpa using hn))
  · intro h xs hpos
    cases xs with
    | nil => simp at hpos
    | cons a xs =>
      let ys := a::xs
      let c := fun i : Nat => ys[i]?.getD a
      have e : (List.range ys.length).map c = ys := by
        apply List.ext_getElem
        · simp
        intro i hi hj
        simp [c,List.getElem?_eq_getElem hj]
      have ok := (p.initial ys.length c).mpr (h ys.length hpos c)
      rwa [e] at ok

end Formula
end EH26.Sweep
