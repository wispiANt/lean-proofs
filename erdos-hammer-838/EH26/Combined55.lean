module

public import EH26.Actual55
public import EH26.Value55Lift

/-! Put ordinary and rank-sensitive clauses in the same compiled
program. The resulting single lower list is also used for pivots. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Combined55
open Std Trajectory Cert50 Valued Rank54
open Valued.Indexed hiding Index Source
variable {F G B : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [Lean.Grind.OrderedRing F] [Lean.Grind.IntModule G] [LT G] [LE G]
  [LawfulOrderLT G] [IsLinearOrder G] [Lean.Grind.OrderedAdd G]

def ranked : Word53.Source B → Program B
  | .literal b => .literal b
  | .guard g is => .guard (fun xs => g (xs.map Prod.snd)) is
  | .atom x is p => .atom x is p
  | .neg p => .neg (ranked p)
  | .both p q => .both (ranked p) (ranked q)
  | .block n p => .block n (ranked p)
  | .scalar k p => .scalar k (ranked p)

omit [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F] [LawfulOrderLT G]
  [IsLinearOrder G] [Lean.Grind.OrderedAdd G] in
theorem ranked_iff {n : Nat} (ν : Valuation F G) (c : Fin n → B)
    (w : World Unit (Fin n) F G) (ρ : Nat → Fin n) (p : Word53.Source B) :
    (ranked p).holds ν w (guards c) ρ ↔
      p.holds ν w (fun g is => g (is.map c)) ρ := by
  induction p generalizing w ρ with
  | literal | atom => rfl
  | guard => simp [ranked,Indexed.Source.holds,guards,List.map_map,Function.comp_def]
  | neg _ ih => exact not_congr (ih _ _)
  | both _ _ ih jh => exact and_congr (ih _ _) (jh _ _)
  | block _ _ ih => exact exists_congr fun _ => ih _ _
  | scalar _ _ ih => exact exists_congr fun _ => ih _ _

def combine (p : Word53.Source B) (q : Program B) : Program B := .both (ranked p) q

theorem iff_both (ν : Valuation F G) (law : Laws ν) (p : Word53.Source B) (q : Program B)
    (T : Tests) (sub : Word53.lower (combine p q) ⊆ T)
    (c : Index → B) (v : Index → Tape F) (b : Entries G) (xs : List Index) :
    Rank54.word T (combine p q) (Value55.selected ν T c v b xs).report ↔
      Value55.holds ν p c v b xs ∧ Value55.rankHolds ν q c v b xs := by
  rw [Value55.rank_iff]
  · simp only [Value55.rankHolds,combine,Indexed.Source.holds,ranked_iff,forall_and,Value55.holds]
  · exact law
  · exact sub


theorem checked_iff (law : Laws (Natural.value F)) (p : Word53.Source B) (q : Program B)
    (c : Index → B) (v : Index → Tape F) (b : Entries (Natural.Group F)) :
    let T := Word53.lower (combine p q)
    Checked T c v b (Rank54.word T (combine p q)) ↔
      Checked (Word53.lower p) c v b (Word53.word p) ∧
      Checked (Word53.lower q) c v b (Rank54.word (Word53.lower q) q) := by
  intro T
  have e (xs : List Index) :
      Rank54.word T (combine p q) (Cert50.selected T c v b xs).report ↔
        Word53.word p (Cert50.selected (Word53.lower p) c v b xs).report ∧
        Rank54.word (Word53.lower q) q (Cert50.selected (Word53.lower q) c v b xs).report := by
    rw [Word53.word_iff law,Rank54.word_iff _ _ _ _ _ law q (List.Subset.refl _)]
    exact iff_both _ law p q T (List.Subset.refl _) c v b xs
  simp only [Checked,e,forall_and]

end EH26.Frame.Combined55
