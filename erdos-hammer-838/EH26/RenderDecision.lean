module

public import EH26.PlanarAnswer
public import EH26.RenderIso
public import EH26.UniReal

/-! A decision for each repetition count and the negative stream for
markedness. No univariate, geometry or game hypotheses are required. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Render
open EH26.Sweep.Scalar EH25.Opt Erdos838

theorem field_correct (p : Sentence) :
    Field.check p = true ↔ p.holds reals (empty reals) :=
  (Field.Uni.R.check_correct p).trans (target_iff p)

def decider : Decider reals := ⟨Field.check,field_correct⟩

def accepts (u : Family) (n : Nat) := (problems u n).any Field.check

theorem at_count (u : Family) (n : Nat) :
    accepts u n = true ↔ feasible u.k (List.replicate n u.types).flatten := by
  rw [accepts,problems,List.any_eq_true,← alternatives_iff]
  simp only [field_correct]

theorem all_counts (u : Family) : Marked u ↔ ∀ n : Nat, 0 < n → accepts u n = true := by
  simp only [at_count]
  rfl

theorem negative_iff (u : Family) : ¬Marked u ↔ ∃ i, no u i = true :=
  losing decider u

end EH26.Geo.Words.Game.Render
