module

public import FinalOdd335
public import Odd335
public import Even335
public import Forest335
public import Build335
public import Finish335

@[expose] public section

noncomputable section
open Classical Filter
namespace Trees335

theorem eventual_of_structure (k : ℕ) (hk : 2 ≤ k)
    (rigid : ∀ᶠ n : ℕ in atTop, structureAt k n) :
    ∃ N ≥ k, ∀ n ≥ N, exactAt k n ∧ equalityAt k n := by
  suffices e : ∀ᶠ n : ℕ in atTop, exactAt k n ∧ equalityAt k n by
    obtain ⟨N,hN⟩ := eventually_atTop.mp e
    exact ⟨max k N, le_max_left _ _, fun n hn => hN n ((le_max_right k N).trans hn)⟩
  let h := k / 2
  have hh : 0 < h := by unfold h; omega
  rcases (show k = 2*h ∨ k = 2*h+1 by unfold h; omega) with even|odd
  · obtain ⟨M,hm⟩ := eventually_atTop.mp (Pair.eventually_retained h)
    filter_upwards [rigid,eventually_ge_atTop ((max h M)*h+1)] with n r hn
    have big : max h M ≤ (n-1)/h := (Nat.le_div_iff_mul_le hh).mpr (by omega)
    have large := (le_max_left h M).trans big
    rw [even] at r ⊢
    refine even_finish (by omega) hh large ?_ (hm _ ((le_max_right h M).trans big) _) r
    intro P hp
    apply P.graph_ky _ (Pair.graph_tree hp.1 _)
    intro i
    have bound := P.T.degree_lt_card_verts i
    rw [Fintype.card_fin] at bound
    omega
  · filter_upwards [rigid,eventually_ge_atTop ((h+1)*(4*h+1)+1)] with n r hn
    have ok := Odd.feasible_of_large h (n-1) hh (by omega)
    have tree := Odd.tree h (n-1)
    rw [odd] at r ⊢
    exact odd_finish (by omega) ok tree (Odd.positive_count ok tree) r

theorem eventual_both (k : ℕ) (hk : 2 ≤ k) :
    ∃ N ≥ k, ∀ n ≥ N, exactAt k n ∧ equalityAt k n := by
  apply eventual_of_structure k hk
  rcases (show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega) with he|ho
  · exact he.symm ▸ (even_phase (k/2) (by omega))
  · exact ho.symm ▸ (Odd.odd_phase (k/2) (by omega))

theorem maximum (k : ℕ) (hk : 2 ≤ k) :
    ∃ N ≥ k, ∀ n ≥ N, exactAt k n := by
  obtain ⟨N,hN,p⟩ := eventual_both k hk
  exact ⟨N,hN,fun n hn => (p n hn).1⟩

theorem classification (k : ℕ) (hk : 2 ≤ k) :
    ∃ N ≥ k, ∀ n ≥ N, equalityAt k n := by
  obtain ⟨N,hN,p⟩ := eventual_both k hk
  exact ⟨N,hN,fun n hn => (p n hn).2⟩
end Trees335
