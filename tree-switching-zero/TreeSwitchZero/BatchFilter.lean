module

public import TreeSwitchZero.BatchAccepted

@[expose] public section


/-! Bound available credit by testing every candidate on one exact integer
evaluation. A false positive can only increase the bound. -/
namespace TreeSwitchZero.Enumeration
open Classification TreePilot Visibility CensusCheck Polynomial Finset

def fit (n : ℕ) (x y : ℤ) : Bool :=
  decide (6 * ((n+3)/2) ≤ 2 * n - 2 +
    ∑ j : Fin 10, if value (coeffs j) x ∣ y then credit j else 0)

open scoped Classical in
theorem fit_sound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ht : G.IsTree)
    (hb : n + 1 < 2 * (blocks (G.adjMatrix ℝ)).card)
    (t : Shape) (eq : (G.adjMatrix ℝ).charpoly = (matrix (model t)).charpoly)
    (x : ℤ) : fit n x (score x t).1 = true := by
  have e : ((score (X : ℤ[X]) t).1).map (algebraMap ℤ ℝ) = (matrix (model t)).charpoly := by
    rw [score_charpoly]
    simpa using congrArg Prod.fst (score_map (mapRingHom (algebraMap ℤ ℝ)) X t)
  have ev : eval x (score (X : ℤ[X]) t).1 = (score x t).1 := by
    simpa using congrArg Prod.fst (score_map (evalRingHom x) X t)
  rw [fit,decide_eq_true_eq]
  refine le_trans (b := 2 * n - 2 + available (blocks (G.adjMatrix ℝ))) ?_ ?_
  · have h := refined G
    have c := ht.card_edgeFinset
    rw [Fintype.card_fin] at c
    omega
  · apply Nat.add_le_add_left
    unfold available
    apply sum_le_sum
    intro j _
    split
    · rename_i hj
      have hd := divisor j (score (X : ℤ[X]) t).1 x (by rw [e, ← eq]; exact (block_spec G hj).2)
      rw [ev] at hd
      simp [hd]
    · exact Nat.zero_le _

def Batch (n : ℕ) : Prop :=
  ∀ t ∈ shapes n, fit n 100000019 (score (100000019 : ℤ) t).1 = true →
    Classified representatives (model t)

def shortlist (n : ℕ) : List Shape :=
  (shapes n).filter fun t => fit n 100000019 (score (100000019 : ℤ) t).1

theorem clear {n : ℕ} (h : ∀ t ∈ shortlist n, t ∈ accepted) : Batch n :=
  fun t hm hf => accepted_sound t (h t (List.mem_filter.mpr ⟨hm,hf⟩))

end TreeSwitchZero.Enumeration
