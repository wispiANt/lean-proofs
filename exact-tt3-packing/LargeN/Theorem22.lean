module

public import LargeN.Completion
public import LargeN.Physical
public import LargeN.Leave
public import LargeN.Raise
public import LargeN.Core
public import LargeN.Partition
public import LargeN.Cells
public import LargeN.OneVertex
public import LargeN.Near

@[expose] public section

/-! # Theorem 2.2 (near cyclic blow-ups), from Theorem T -/

namespace LargeN

/-- Theorem 6.1 with tolerance `10⁻⁷`, from Theorem T. -/
theorem completion (hT : TheoremT) : CompletionStmt (1 / 10 ^ 7) :=
  completion_of hT fun {_} _ _ lab L _ h1 h2 h3 h4 h5 => physical_of_even lab L h1 h2 h3 h4 h5

/-- Theorem 2.2, from Theorem T. -/
theorem near_of_T (hT : TheoremT) : Near :=
  near (fun _ h0 h1 => partition h0 h1) (fun _ h0 h1 => except h0 h1 (oneVertex h0 h1 cells))
    fun _ h0 h1 => core h0 h1 (defect h0 h1) (raise h0 h1) leave (completion hT)

end LargeN
