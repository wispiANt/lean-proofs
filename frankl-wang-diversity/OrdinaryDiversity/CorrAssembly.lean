module

public import OrdinaryDiversity.CorrLevel
public import OrdinaryDiversity.CorrFirst
public import OrdinaryDiversity.CorrIndicator

@[expose] public section

namespace FranklWang.Slice

/-- The spectral growth bound for the upward closure of an intersecting family. -/
theorem correlation_bound {n : ℕ} {F : Family n} (hf : intersecting F) :
    Replay.CorrelationBound F := by
  intro t hn ht htn den l hl ha
  obtain ⟨f,hf',fv⟩ := decompose (ind F (n/4))
  obtain ⟨g,hg,gw⟩ := decompose (ind F t)
  have hkt : n/4 ≤ t := by omega
  have hu : ∀ i ≤ n/4, Level i (avg t (f i)) := fun i hi =>
    (hf' i hi).avg_level hi hkt
  have first := corr_first F hn ht htn (hl.trans_le ha) hu (corr_avg_sum fv) hg gw
  exact Replay.rate_of_slices (by omega) (by omega) hkt htn hl ha den
    (corr_data (Fintype.card_fin n) (by omega) hkt htn hf' fv hg gw
      (ind_sum F (by omega)) (ind_sum F (by omega)) (ind_norm F (by omega))
      (ind_norm F (by omega)) (ind_disjoint hf) (ind_cross hf)
      (ind_avg_dot F hkt (by omega)) first)

end FranklWang.Slice
