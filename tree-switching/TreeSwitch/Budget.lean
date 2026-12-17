module
public import TreeSwitch.Branch
public import TreeSwitch.Potential

@[expose] public section
namespace TreeSwitch.Cut
open Finset Matrix
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {r : V} {p : V → V}

noncomputable def mass (L : Finset ℝ) (P : ℝ → Prop) : ℝ :=
  ∑ l ∈ L, if P l then l^2 else 0

lemma mass_nn (L : Finset ℝ) (P : ℝ → Prop) : 0 ≤ mass L P :=
  sum_nonneg fun l _ => by split <;> simp [sq_nonneg]

omit [Fintype V] [DecidableEq V] in
lemma mass_sum (L : Finset ℝ) (H : Finset V) (P : ℝ → V → Prop) :
    (∑ i ∈ H, mass L fun l => P l i) =
      ∑ l ∈ L, l^2 * ((H.filter (P l)).card : ℝ) := by
  unfold mass
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

noncomputable def capAt (G : SimpleGraph V) (p : V → V)
    (L : Finset ℝ) (x : ℝ → V → ℝ) (j : V) :=
  mass L fun l => G.Adj j (p j) ∧ x l j ≠ 0 ∧ x l (p j) ≠ 0

noncomputable def startAt (G : SimpleGraph V) (p : V → V)
    (L : Finset ℝ) (x : ℝ → V → ℝ) (i : V) :=
  mass L fun l => start G p (x l) i

noncomputable def inactiveAt (G : SimpleGraph V)
    (L : Finset ℝ) (x : ℝ → V → ℝ) (i : V) :=
  mass L fun l => inactiveRow G (x l) i

lemma Rooted.costs (h : Rooted G r p) (L : Finset ℝ) (x : ℝ → V → ℝ)
    (hx : ∀ l ∈ L, G.adjMatrix ℝ *ᵥ x l = l • x l) :
    ∃ u : V → ℝ, ∀ i, 0 ≤ u i ∧ u i ≤ capAt G p L x i ∧
      startAt G p L x i + u i ≤ inactiveAt G L x i +
        (∑ j ∈ children G p i, u j) + 2 * (children G p i).card := by
  let b := fun i => 2 * ((children G p i).card : ℝ) + inactiveAt G L x i - startAt G p L x i
  have cut (H : Finset V) : 0 ≤ (∑ i ∈ H, b i) +
      ∑ j, if G.Adj j (p j) ∧ p j ∈ H ∧ j ∉ H then capAt G p L x j else 0 := by
    have out : (∑ j, if G.Adj j (p j) ∧ p j ∈ H ∧ j ∉ H then capAt G p L x j else 0) =
        ∑ l ∈ L, l^2 * ((univ.filter (outgoing G p H (x l))).card : ℝ) := by
      rw [← mass_sum L univ (fun l => outgoing G p H (x l))]
      refine sum_congr rfl fun j _ => ?_
      unfold capAt mass
      split
      · next a =>
        simp [outgoing,a.1,a.2.1,a.2.2]
      · next a =>
        symm
        refine sum_eq_zero fun l _ => ?_
        split
        · next e => exact (a ⟨e.2.2.1,e.2.1,e.1⟩).elim
        rfl
    have w := weighted_cut G p H h.orient L x hx
    simp only [mul_add, sum_add_distrib] at w
    unfold b startAt inactiveAt
    rw [out, sum_sub_distrib, sum_add_distrib,
      mass_sum L H (fun l => inactiveRow G (x l)), mass_sum L H (fun l => start G p (x l))]
    linarith
  obtain ⟨u,hu⟩ := h.branch b _ (fun _ => mass_nn _ _) cut
  refine ⟨u,fun i => ⟨(hu i).1,(hu i).2.1,?_⟩⟩
  have e := (hu i).2.2
  unfold b at e
  linarith

lemma Rooted.telescope (h : Rooted G r p) (P Q cost : V → ℝ)
    (localBound : ∀ i, P i + Q i ≤ cost i + ∑ j ∈ children G p i, P j) :
    P r + ∑ i, Q i ≤ ∑ i, cost i := by
  have t := sum_le_sum (s := univ) fun i _ => localBound i
  rw [sum_add_distrib, sum_add_distrib, child_sum] at t
  have e : (∑ j, if G.Adj j (p j) ∧ p j ∈ univ then P j else 0) =
      ∑ j ∈ univ.erase r, P j := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext j
    by_cases a : j = r
    · simp [a,h.fixed]
    simp [a,(h.up j a).1]
  rw [e] at t
  linarith [sum_erase_add univ P (mem_univ r)]

theorem Rooted.potential (h : Rooted G r p) (a c z k u : V → ℝ) (R E : V → V → ℝ)
    (root : c r = 0 ∧ k r = a r)
    (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i) (hz : ∀ i, 0 ≤ z i)
    (hu : ∀ i, 0 ≤ u i) (hka : ∀ i, k i ≤ a i)
    (hk : ∀ i, k i ≤ c i + z i + (∑ j ∈ children G p i, u j) + 2 * (children G p i).card)
    (edge : ∀ i, ∀ j ∈ children G p i, R i j ≤ c i ∧ 0 ≤ E i j ∧
      a j + c j = a i + (R i j + E i j) ∧ k j = R i j + E i j + u j)
    (hr : ∀ i, c i ≤ ∑ j ∈ children G p i, R i j)
    (he : ∀ i, 2*z i ≤ ∑ j ∈ children G p i, E i j) :
    a r ^ 2 + (∑ i, (2*a i*z i + ∑ j ∈ children G p i,
      (2*R i j*E i j + E i j ^ 2))) ≤ ∑ i, 8*a i*(children G p i).card := by
  have init : pot (a r + c r) (k r) = a r ^ 2 := by
    rw [pot,root.1,root.2,add_zero,max_eq_right (by linarith [ha r])]
    ring
  rw [← init]
  refine h.telescope (fun i => pot (a i + c i) (k i)) _ _ fun i => ?_
  refine (local_potential (children G p i) (R i) (E i) u (ha i) (hc i) (hz i)
    (Nat.cast_nonneg _) (fun j hj => (edge i j hj).1) (fun j hj => (edge i j hj).2.1)
    (fun j _ => hu j) (hr i) (he i) (hka i) (hk i)).trans ?_
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [(edge i j hj).2.2.1,(edge i j hj).2.2.2]
end TreeSwitch.Cut
