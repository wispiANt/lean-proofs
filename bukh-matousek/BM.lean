module

public import BM.Statement
public import BM.Rational
public import BM.Extract
public import BM.Realize
public import BM.Constant

@[expose] public section

namespace BM

theorem positive_search (a : Input) :
    Original a ↔ ∃ fuel m, a.search fuel = some m :=
  (original_iff a).trans a.search_complete

theorem all_lengths (a : Input) :
    ¬ Original a ↔ ∀ m, a.check m = true := by
  simp only [original_iff,a.failure,a.correct]

theorem counterexamples_iff (a : Input) :
    Program.counterexamples a = true ↔ ¬ Original a := by
  obtain ⟨U,hv,model⟩ := Deterministic.valued_criterion
  refine ⟨Program.sound hv,fun bad => ?_⟩
  obtain ⟨v,h⟩ := (model a).mp bad
  exact Program.complete hv h

theorem decideES_correct (a : Input) : decideES a = true ↔ Original a := by
  simp only [decideES,Bool.not_eq_true',← Bool.not_eq_true,counterexamples_iff]
  exact ⟨Classical.byContradiction,fun h n => n h⟩

theorem question2 (a : Rational.Input) : Rational.decideES a = true ↔ a.isES := by
  rw [← a.correct]
  unfold Rational.decideES
  dsimp only
  split
  next small =>
    simp only [Bool.or_eq_true,beq_iff_eq,List.all_eq_true] at small
    exact (a.clear.small_correct small).trans (original_iff _).symm
  exact decideES_correct _

end BM
