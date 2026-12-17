module
public import Biclique.Accounts
public import Biclique.Lifts
@[expose] public section
namespace Biclique
open Finset
open scoped Classical
variable {B : Type} [Fintype B] {r s n d D k : ℕ} {X Y : Family B}

/-- The numerical and incidence data needed from a simultaneous transversal.
Mass counts only the selected cells in dense rows. -/
structure Counts (X Y : Family B) (D r s k cost : ℕ) where
  H : Finset B
  E : Finset B
  F : Finset B
  V : Finset B
  T : Finset B
  w : B → ℕ
  z : B → ℕ
  a : B → ℕ
  m : B → ℕ
  full : Prop
  paid : (∑ v, z v) + (∑ v, m v) ≤ cost
  loss : ∀ v, w v ≤ z v + a v
  heavy : ∀ v ∈ H, 500*s*k ≤ 500*s*s*w v + k
  active : ∀ v ∈ (E ∪ H)ᶜ, k ≤ 5*r*s*w v
  many : ∀ v ∈ T, k ≤ 4*r*s*z v
  sep : Disjoint H T
  capH : H.card ≤ 3*s
  capA : (∑ v, a v) ≤ 3*r
  dense : ∀ v, a v*k ≤ r*m v + 5*r^2*a v
  boards : V.card ≤ ∑ v, a v
  avoid : ∀ W : Finset B, W ⊆ H → (H \ W).card ≤ 1 → Disjoint (H \ W) F →
    ∀ x, X x → Disjoint x W → (x ∩ E).card ≤ D/2
  hall : ∀ y, Y y → Disjoint y V → y ⊆ T ∪ H
  drop : V.card = ∑ v, a v → ¬ full → ∃ v ∈ V, ∀ y, Y y → Disjoint y (V.erase v) →
    y ⊆ insert v (T ∪ H)
  exactLeft : Y H → H ⊆ F → (∑ v ∈ H, w v) = k
  exactRight : X V → full → V.card = ∑ v, a v → k ≤ (∑ v, m v)
  distinct : V.card = ∑ v, a v → ∀ v, a v ≤ if v ∈ V then 1 else 0

theorem joint (h : Loom X Y r s n d) (hd : 0 < d) (hn : 1000*d ≤ n)
    (sp : Half X D) (dr : D ≤ r) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (big : 50*r*s*(6*r+30*r^2) < k)
    (lift : ∀ V H, V.card = r → H.card = s →
      (∀ y, Y y → Disjoint y V → y = H) → Hits Y V)
    {cost : ℕ} (le : cost ≤ 2*k) (c : Counts X Y D r s k cost) :
    2*k-1 ≤ cost := by
  have sep : Disjoint c.H (c.E ∪ c.H)ᶜ := by
    exact disjoint_left.mpr fun _ t u => mem_compl.mp u (mem_union_right _ t)
  obtain ⟨L,P,pay,b⟩ := account hs _ _ _ _ _ _ _ sep c.sep (c.paid.trans le)
    c.loss c.heavy c.active c.many c.capH c.capA c.dense
  obtain ⟨⟨yh,sub⟩,a,t⟩ := force_charges (Good := Y c.H ∧ c.H ⊆ c.F) hr hs big pay
    (by
      rcases left_cases h.left hd hn sp dr c.H c.E c.F c.avoid with g|g
      · exact .inl ⟨g,by rwa [c.exactLeft g.1 g.2] at b⟩
      exact .inr g)
    (right_gain h.right hd hn c.H c.V c.T _ c.boards c.capH c.hall)
  have emp := card_eq_zero.mp t
  have hh := h.right.size _ yh
  obtain ⟨xv,f⟩ := right_tight h hd hn hs c.H c.V c.full (c.boards.trans a.le) hh
    (fun v => lift _ _ v hh) (by simpa [emp] using c.hall)
    (fun e => by simpa [emp] using c.drop (e.trans a.symm))
  have eq := (h.left.size _ xv).trans a.symm
  obtain ⟨p,_,uniq⟩ := h.cross _ _ xv yh
  have overlap : (∑ v ∈ c.H, c.a v) ≤ 1 := by
    have ub : ∀ v ∈ c.H, c.a v ≤ if v = p then 1 else 0 := by
      intro v hv
      apply (c.distinct eq v).trans
      by_cases m : v ∈ c.V
      · rw [ite_eq_left m,ite_eq_left (uniq v ⟨m,hv⟩)]
      simp [m]
    exact (sum_le_sum ub).trans (by simp; split <;> omega)
  have l := sum_le_sum (s := c.H) (fun i _ => c.loss i)
  rw [sum_add_distrib,c.exactLeft yh sub] at l
  have z := sum_le_sum_of_subset (f := c.z) (subset_univ c.H)
  have p := c.paid
  have right := c.exactRight xv f eq
  omega
end Biclique
