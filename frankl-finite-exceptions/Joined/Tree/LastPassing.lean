module

public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowTree

/-- The last passing rank of a finite chain. The bottom is included
explicitly, allowing it to be an artificial success. -/
noncomputable def lastPassing (lo hi : ℤ) (pass : ℤ → Prop) : ℤ := by
  classical
  exact (insert lo ((Ioc lo hi).filter pass)).max' ⟨lo, mem_insert_self _ _⟩

theorem lastPassing_bounds {lo hi : ℤ} (h : lo ≤ hi) (pass : ℤ → Prop) :
    lo ≤ lastPassing lo hi pass ∧ lastPassing lo hi pass ≤ hi := by
  classical
  unfold lastPassing
  refine ⟨le_max' _ lo (mem_insert_self _ _), max'_le _ _ _ ?_⟩
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact h
  · exact (mem_Ioc.mp (mem_filter.mp hz).1).2

/-- Adjacent nesting in a clipped integer interval gives nesting between
any two offsets in the interval. -/
theorem nested_from_steps (lo hi : ℤ) (pass : ℤ → Prop)
    (hstep : ∀ z, lo < z → z ≤ hi → pass z → pass (z-1)) :
    ∀ z w, lo ≤ z → z ≤ w → w ≤ hi → pass w → pass z := by
  intro z w hz hzw hwh hp
  have h : ∀ k : ℕ, lo ≤ w-k → pass (w-k) := by
    intro k
    induction k with
    | zero => simpa using (fun _ : lo ≤ w => hp)
    | succ k ih =>
      intro hlo
      have hPrev : lo < w-k := by push_cast at hlo; omega
      have hle : w-k ≤ hi := by omega
      have hp' := hstep (w-k) hPrev hle (ih hPrev.le)
      push_cast
      convert hp' using 1; ring
  have heq : w - ((w-z).toNat : ℤ) = z := by omega
  rw [← heq]
  exact h _ (heq.symm ▸ hz)

theorem lastPassing_survival {lo hi z : ℤ} (pass : ℤ → Prop) (hz : z ∈ Ioc lo hi)
    (hnest : ∀ z w, lo < z → z ≤ w → w ≤ hi → pass w → pass z) :
    z ≤ lastPassing lo hi pass ↔ pass z := by
  classical
  let P := insert lo ((Ioc lo hi).filter pass)
  have hmem : lastPassing lo hi pass ∈ P := max'_mem _ _
  constructor
  · intro hz'
    rcases mem_insert.mp hmem with h | h
    · exact (not_le_of_gt (mem_Ioc.mp hz).1 (h ▸ hz')).elim
    · exact hnest z _ (mem_Ioc.mp hz).1 hz' (mem_Ioc.mp (mem_filter.mp h).1).2
        (mem_filter.mp h).2
  · intro hp
    exact le_max' P z (mem_insert_of_mem (mem_filter.mpr ⟨hz, hp⟩))

/-- The cutoff and the sum of the rank indicators agree, including the
artificial bottom. -/
theorem lastPassing_rank_sum {lo hi : ℤ} (hh : lo ≤ hi) (pass : ℤ → Prop)
    [DecidablePred pass]
    (hnest : ∀ z w, lo < z → z ≤ w → w ≤ hi → pass w → pass z) :
    lastPassing lo hi pass = lo + ∑ z ∈ Ioc lo hi, if pass z then 1 else 0 := by
  have hb := lastPassing_bounds hh pass
  have he : (Ioc lo hi).filter pass = Ioc lo (lastPassing lo hi pass) := by
    ext z
    simp only [mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hz, hz'⟩, hp⟩
      exact ⟨hz, (lastPassing_survival pass (mem_Ioc.mpr ⟨hz,hz'⟩) hnest).mpr hp⟩
    · rintro ⟨hz, hz'⟩
      have hhi := hz'.trans hb.2
      exact ⟨⟨hz, hhi⟩, (lastPassing_survival pass (mem_Ioc.mpr ⟨hz,hhi⟩) hnest).mp hz'⟩
  rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_one, Int.card_Ioc]
  omega

end WindowTree
