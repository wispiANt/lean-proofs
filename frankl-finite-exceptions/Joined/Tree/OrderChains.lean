module

public import Joined.Tree.ChainTests
public import Joined.Tree.LastPassing

@[expose] public section

open Finset Window

namespace WindowTree

/-- An ordered two-part pool with one extra inside label and one fewer
outside label for every increase of the offset. -/
def chainPool {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (K g : ℕ) (z : ℤ) : Row n :=
  orderPrefix σ ((K : ℤ) + z).toNat ∪ orderPrefix τ ((g : ℤ) - z).toNat

/-- At two consecutive valid offsets the chain pools have the one-label
relation used by the partition tests. -/
theorem chainPool_adjacent_counts {m N n K g : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (z : ℤ)
    (hI₀ : 0 ≤ (K : ℤ) + (z-1)) (hI₁ : (K : ℤ) + z ≤ m)
    (hO₀ : 0 ≤ (g : ℤ) - z) (hO₁ : (g : ℤ) - (z-1) ≤ N) :
    let a := ((K : ℤ) + (z-1)).toNat
    let b := ((g : ℤ) - z).toNat
    a < m ∧ b < N ∧
    chainPool σ τ K g z = orderPrefix σ (a+1) ∪ orderPrefix τ b ∧
    chainPool σ τ K g (z-1) = orderPrefix σ a ∪ orderPrefix τ (b+1) := by
  intro a b
  have ha : ((K : ℤ) + z).toNat = a+1 := by dsimp [a]; omega
  have hb : ((g : ℤ) - (z-1)).toNat = b+1 := by dsimp [b]; omega
  refine ⟨by dsimp [a]; omega, by dsimp [b]; omega, ?_, ?_⟩
  · rw [chainPool, ha]
  · rw [chainPool, hb]

/-- The artificial bottom and the consecutive-offset partition comparison
give the survival function of an actual finite chain. -/
theorem two_part_cutoff_survival {m N n K g : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (lo hi : ℤ) (test : Row n → Prop)
    (hsize : ∀ z ∈ Icc lo hi, 0 ≤ (K : ℤ) + z ∧ (K : ℤ) + z ≤ m ∧
      0 ≤ (g : ℤ) - z ∧ (g : ℤ) - z ≤ N)
    (htest : ∀ z ∈ Ioc lo hi, lo < z-1 →
      ∀ a < m, ∀ b < N, a = ((K : ℤ) + (z-1)).toNat → b = ((g : ℤ) - z).toNat →
      test (orderPrefix σ (a+1) ∪ orderPrefix τ b) →
      test (orderPrefix σ a ∪ orderPrefix τ (b+1)))
    (z : ℤ) (hz : z ∈ Ioc lo hi) :
    z ≤ lastPassing lo hi (fun w => w = lo ∨ test (chainPool σ τ K g w)) ↔
      test (chainPool σ τ K g z) := by
  let pass (w : ℤ) := w = lo ∨ test (chainPool σ τ K g w)
  have hstep (w : ℤ) (hlo : lo < w) (hhi : w ≤ hi) (hp : pass w) : pass (w-1) := by
    by_cases h : w-1 = lo
    · exact Or.inl h
    · have hlo' : lo < w-1 := by omega
      have h1 := hsize w (mem_Icc.mpr ⟨hlo.le,hhi⟩)
      have h0 := hsize (w-1) (mem_Icc.mpr ⟨hlo'.le, by omega⟩)
      obtain ⟨ha, hb, hhigh, hlow⟩ := chainPool_adjacent_counts σ τ w h0.1 h1.2.1
        h1.2.2.1 h0.2.2.2
      have hp' := hp.resolve_left (ne_of_gt hlo)
      rw [hhigh] at hp'
      rw [show pass (w-1) = (w-1 = lo ∨ test (chainPool σ τ K g (w-1))) from rfl, hlow]
      exact Or.inr (htest w (mem_Ioc.mpr ⟨hlo,hhi⟩) hlo' _ ha _ hb rfl rfl hp')
  have hn := nested_from_steps lo hi pass hstep
  have h := lastPassing_survival pass hz (fun u v hu huv hv => hn u v hu.le huv hv)
  simpa only [pass, (ne_of_gt (mem_Ioc.mp hz).1), false_or] using h

end WindowTree
