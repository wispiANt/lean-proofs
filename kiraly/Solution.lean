module
public import Kiraly

public section
namespace Kiraly

theorem canonical_spanning (n : ℕ) :
    Fintype.card (C n) = n + 3 ∧ Agrees (@color n) ∧ Spanning (@color n) :=
  ⟨by simp [C,B], agrees, leftSees, rightSees⟩

theorem agreeing_exact (n : ℕ) (hn : 1 ≤ n) (f : L n → R n → C n) (hf : Agrees f) :
    Minimum f (2 * (n + 3) - 4) := by
  rw [show 2 * (n + 3) - 4 = 2*n + 2 by omega]
  exact exactOrdered hf

theorem canonical_exact (k : ℕ) (hk : 4 ≤ k) :
    Fintype.card (C (k - 3)) = k ∧ Spanning (@color (k - 3)) ∧
    Minimum (@color (k - 3)) (2 * k - 4) := by
  obtain ⟨hc,ha,hs⟩ := canonical_spanning (k - 3)
  have hm := agreeing_exact (k - 3) (by omega) _ ha
  rw [Nat.sub_add_cancel (by omega : 3 ≤ k)] at hc hm
  exact ⟨hc,hs,hm⟩

theorem constant_gap (k : ℕ) (hk : 1 ≤ k) : Witness k (2 * (k : ℝ) - 4) := by
  by_cases h : 3 ≤ k
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨hc,ha,hl,hr⟩ := canonical_spanning n
    refine ⟨L n,R n,C n,inferInstance,inferInstance,inferInstance,
      ⟨.inr (none,0)⟩,⟨(Equiv.refl _,0)⟩,color,hc.trans (Nat.add_comm _ _),hl,hr,?_⟩
    intro T hT
    have hn := lower ha T hT
    have hn' : 2 * (3+n) ≤ T.card + 4 := by omega
    have hr' : 2 * ((3+n : ℕ) : ℝ) ≤ (T.card : ℝ) + 4 := by exact_mod_cast hn'
    linarith
  · let : NeZero k := ⟨by omega⟩
    refine ⟨Fin k, Fin k, Fin k, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, fun x y => x + y, Fintype.card_fin k,
      fun x i => ⟨i - x, add_sub_cancel _ _⟩, fun y i => ⟨i - y, sub_add_cancel _ _⟩, ?_⟩
    intro T _
    have h2 : (k : ℝ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
    linarith [Nat.cast_nonneg (α := ℝ) T.card]

/-- Király's conjecture in Gyárfás–Király (2016), §4, p. 13. -/
theorem kiraly_lower_bound (k : ℕ) (hk : 1 ≤ k) :
    Witness k (2 * (k : ℝ) - 4 * Real.sqrt k) := by
  obtain ⟨L,R,C,fl,fr,fc,nl,nr,f,hc,hl,hr,hb⟩ := constant_gap k hk
  refine ⟨L,R,C,fl,fr,fc,nl,nr,f,hc,hl,hr,?_⟩
  intro T hT
  have hs : 1 ≤ Real.sqrt k := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ k by exact_mod_cast hk)
  linarith [hb T hT]

end Kiraly
