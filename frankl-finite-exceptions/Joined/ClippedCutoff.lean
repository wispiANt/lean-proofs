module

public import Joined.PairCutoffLaws

@[expose] public section

open Finset Window

namespace WindowRanks

/-- The artificial bottom belongs to the set of possible cutoff values. -/
theorem clippedCutoff_bounds (lo hi : ℤ) (h : lo ≤ hi) (pass : ℤ → Prop) :
    lo ≤ clippedCutoff lo hi pass ∧ clippedCutoff lo hi pass ≤ hi := by
  classical
  let T := insert lo ((Ioc lo hi).filter pass)
  change lo ≤ T.max' _ ∧ T.max' _ ≤ hi
  have hne : T.Nonempty := ⟨lo, mem_insert_self _ _⟩
  refine ⟨le_max' T lo (mem_insert_self _ _), ?_⟩
  have hc := max'_mem T hne
  rcases mem_insert.mp hc with he | he
  · exact he.trans_le h
  · exact (mem_Ioc.mp (mem_filter.mp he).1).2

/-- At a feasible rank above the artificial bottom, the tails of a
clipped cutoff are exactly the passing tests of its own chain. -/
theorem clippedCutoff_survival (lo hi j : ℤ) (pass : ℤ → Prop)
    (hlo : lo < j) (hhi : j ≤ hi)
    (hn : ∀ k ∈ Ioc lo hi, j ≤ k → pass k → pass j) :
    j ≤ clippedCutoff lo hi pass ↔ pass j := by
  classical
  let T := insert lo ((Ioc lo hi).filter pass)
  have hne : T.Nonempty := ⟨lo, mem_insert_self _ _⟩
  change j ≤ T.max' hne ↔ pass j
  constructor
  · intro hj
    have hc := max'_mem T hne
    rcases mem_insert.mp hc with he | he
    · exact (not_le_of_gt hlo (hj.trans_eq he)).elim
    · exact hn _ (mem_filter.mp he).1 hj (mem_filter.mp he).2
  · intro hp
    exact le_max' T j (mem_insert_of_mem (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,hhi⟩,hp⟩))

/-- With integer clips, the sum of the actual survival bits recovers the
cutoff even when it equals its artificial bottom. -/
theorem cutoff_as_survival_sum (lo hi x : ℤ) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    (x : ℝ) = (lo : ℝ) + ∑ j ∈ Ioc lo hi, if j ≤ x then (1 : ℝ) else 0 := by
  classical
  rw [← sum_filter]
  have he : (Ioc lo hi).filter (· ≤ x) = Ioc lo x := by
    ext j
    simp only [mem_filter, mem_Ioc]
    omega
  rw [he, sum_const, Int.card_Ioc, nsmul_eq_mul, mul_one]
  have h : ((x-lo).toNat : ℤ) = x-lo := Int.toNat_of_nonneg (by omega)
  exact_mod_cast (show x = lo + ((x-lo).toNat : ℤ) by omega)

/-- Clipping converts the chain tests to survival indicators with
the paper's extension by constants outside the clip. -/
theorem clipped_chain_survival {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid)
    (o : ChainOrders b) (u : Fin f.count) (j : ℤ) (hj : -(M : ℤ) < j) :
    j ≤ f.cutoff o u ↔ f.test u j ((chainOfOrders o).row j) = true := by
  let pass (i : ℤ) := f.test u i ((chainOfOrders o).row i) = true
  have H := hf.2.2 u
  have hl : -(M : ℤ) ≤ L := H.2.2.2.2.2.2.1
  have hL : L ≤ M := H.2.2.2.2.2.2.2.1
  by_cases hjL : j ≤ L
  · apply clippedCutoff_survival _ _ _ pass hj hjL
    intro k hk hjk hpass
    have hkL := (mem_Ioc.mp hk).2
    have hstep (i : ℤ) (hi : j ≤ i) (hiL : i < k) (ht : pass (i+1)) : pass i := by
      have ht' := H.2.2.2.2.2.2.2.2.2.2.2 (chainOfOrders o) i (by omega) (by omega)
      change f.test u (i+1) ((chainOfOrders o).row (i+1)) = true at ht
      simp only [ht, ite_true] at ht'
      by_contra hz
      change ¬ f.test u i ((chainOfOrders o).row i) = true at hz
      have hfalse : f.test u i ((chainOfOrders o).row i) = false := Bool.eq_false_of_not_eq_true hz
      norm_num [hfalse] at ht'
    have hind (n : ℕ) (hn : (n : ℤ) ≤ k-j) : pass (k-n) := by
      induction n with
      | zero => simpa [pass] using hpass
      | succ n ih =>
        apply hstep (k-(n+1)) (by omega) (by omega)
        have he : k - ((n : ℤ)+1) + 1 = k - (n : ℤ) := by omega
        rw [he]
        exact ih (by omega)
    have he : ((k-j).toNat : ℤ) = k-j := Int.toNat_of_nonneg (by omega)
    have hv := hind (k-j).toNat (by omega)
    rwa [he, show k - (k-j) = j by ring] at hv
  · have hu := (clippedCutoff_bounds (-(M : ℤ)) L hl pass).2
    have hcut : ¬ j ≤ f.cutoff o u := by
      change ¬ j ≤ clippedCutoff (-(M : ℤ)) L pass
      omega
    have ht := H.2.2.2.2.2.2.2.2.2.2.1 j (lt_of_not_ge hjL) ((chainOfOrders o).row j)
    have ht' : ¬ f.test u j ((chainOfOrders o).row j) = true := by
      intro he
      simp [he] at ht
    exact iff_of_false hcut ht'

end WindowRanks
