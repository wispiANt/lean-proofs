module

public import Supplement.Prices

@[expose] public section

/-! Transfer from independent blocks of at most two ordinary vertices to the asymptotic bound. -/

namespace BollobasScott.RankFour
open Finset Reserve
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def load (H : Hypergraph V) (i : Fin 2) (c : V → Fin 2) : ℝ :=
  internal H (univ.filter fun v => c v = i)

/-- A deterministic coloring outside independent update blocks.
Every block avoids the designated hubs. -/
def PairLaw (H : Hypergraph V) (D : Finset V) : Prop :=
  ∃ (R : List (Block V 2)) (b : V → Fin 2), IndependentSupports R ∧
    (∀ B ∈ R, B.S.card ≤ 2 ∧ Disjoint B.S D) ∧
    ∀ i, avg R b (load H i) ≤ target 2 H

/-- Finite expectation problem. Every edge must have an ordinary vertex. -/
def FiniteProblem : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (H : Hypergraph X) (D : Finset X),
    (∀ e ∈ H, 1 ≤ e.card ∧ e.card ≤ 4) →
    (∀ e ∈ H, ¬ e ⊆ D) → PairLaw H D

-- The sensitivity calculation used in Reserve.change_count, which is private.
private theorem sensitive (H : Hypergraph V) (i : Fin 2) :
    Sensitive (influence H) (load H i) := by
  intro S b c h
  unfold load
  unfold influence degree internal
  simp_rw [← sum_boole]
  rw [sum_comm (s := S),← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have hn (v : V) (_ : v ∈ S) : 0 ≤ (if v ∈ e then (1:ℝ) else 0) := by split <;> simp
  by_cases hd : Disjoint S e
  · have he : (e ⊆ univ.filter fun v => b v = i) → (e ⊆ univ.filter fun v => c v = i) := by
      intro he v hv
      exact mem_filter.mpr ⟨mem_univ _,(h v (fun hm => disjoint_left.mp hd hm hv)).symm.trans
        (mem_filter.mp (he hv)).2⟩
    split_ifs <;> first | exact False.elim (by solve_by_elim) | linarith [sum_nonneg hn]
  obtain ⟨v,hv,he⟩ := not_disjoint_iff.mp hd
  have hv' := single_le_sum hn hv
  rw [ite_eq_left he] at hv'
  split_ifs <;> linarith

/-- For Δ, E ≥ 0, the simultaneous loss is at most E if E² dominates 16 Δ m. -/
theorem round {H : Hypergraph V} {D : Finset V}
    (hr : ∀ e ∈ H, e.card ≤ 4) (hp : PairLaw H D)
    {Δ E : ℝ} (hd : 0 ≤ Δ) (hl : ∀ v ∉ D, (degree H v : ℝ) ≤ Δ)
    (he : 0 ≤ E) (hs : 16 * Δ * H.card ≤ E^2) : Feasible 2 H E := by
  obtain ⟨R,b,hi,hb,hm⟩ := hp
  have hv := energy_bound hd hr hi (fun B hB => (hb B hB).1)
    (fun B hB v hv => hl v (fun h => disjoint_left.mp (hb B hB).2 hv h))
  have hsq : ((univ : Finset (Fin 2)).card : ℝ) * energy (influence H) R ≤ E^2 := by
    simp only [card_univ,Fintype.card_fin] at *
    push_cast at *
    linarith only [hs,hv]
  obtain ⟨c,_,hc⟩ := simultaneous_blocks univ (load H) (influence H)
    (fun i _ => sensitive H i) R b he hsq
  exact ⟨c,fun i => (hc i (mem_univ _)).trans (add_le_add (hm i) le_rfl)⟩

theorem restore {G H : Hypergraph V} (sub : G ⊆ H)
    {E : ℝ} (hg : Feasible 2 G E) :
    Feasible 2 H (E + (H \ G).card) := by
  obtain ⟨c,hc⟩ := hg
  refine ⟨c,fun i => ?_⟩
  have hw : target 2 G ≤ target 2 H :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
  let A := univ.filter fun v => c v = i
  have h : internal H A ≤ internal G A + (H \ G).card := by
    unfold internal
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro e he
    obtain ⟨hh,ha⟩ := mem_filter.mp he
    by_cases g : e ∈ G
    · exact mem_union_left _ (mem_filter.mpr ⟨g,ha⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hh,g⟩)
  have hh := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_add] at hh
  rw [← add_assoc]
  exact hh.trans (add_le_add ((hc i).trans (add_le_add hw le_rfl)) le_rfl)

/-- The finite expectation statement is sufficient with no restrictions
on the original hypergraph. The hub threshold is chosen before the graph. -/
theorem good_of_finite (hp : FiniteProblem) : Good 2 1 4 := by
  intro ε hε
  let δ := (ε/2)^2 / 16
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (4 / δ)
  obtain ⟨M,hM⟩ := exists_nat_gt (((2^n : ℕ) : ℝ) / (ε/2))
  refine ⟨M,?_⟩
  intro X _ _ H hm hr
  have hbudget : ((2^n : ℕ) : ℝ) ≤ ε/2 * H.card := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < ε/2)).mp
      (hM.le.trans (Nat.cast_le.mpr hm))
  have hm' : 0 < (H.card : ℝ) := by
    by_contra! h
    exact (not_lt_of_ge (hbudget.trans (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) h))) (by positivity)
  let D := Companion.heavy H δ
  let G := H.filter (fun e => ¬ e ⊆ D)
  have sub : G ⊆ H := filter_subset _ _
  have hc : D.card ≤ n := by
    have h : (D.card : ℝ) * (δ*H.card) ≤ (4:ℝ) * H.card := by
      calc
        _ = ∑ _v ∈ D, δ * (H.card : ℝ) := by rw [sum_const,nsmul_eq_mul]
        _ ≤ ∑ v ∈ D, (degree H v : ℝ) :=
          sum_le_sum fun _ hv => (mem_filter.mp hv).2.le
        _ ≤ _ := by exact_mod_cast incidence_bound D (fun e he => (hr e he).2)
    rw [← mul_assoc] at h
    exact Nat.cast_le (α := ℝ) |>.mp (((le_div_iff₀ hd).mpr
      (le_of_mul_le_mul_right h hm')).trans hn.le)
  have hdel : ((H \ G).card : ℝ) ≤ ε/2 * H.card := by
    have ht : H \ G ⊆ D.powerset := by
      intro e he
      obtain ⟨hh,hg⟩ := mem_sdiff.mp he
      exact mem_powerset.mpr (by_contra fun h => hg (mem_filter.mpr ⟨hh,h⟩))
    have h := card_le_card ht
    rw [card_powerset] at h
    exact (Nat.cast_le.mpr (h.trans (Nat.pow_le_pow_right (by decide) hc))).trans hbudget
  have hG := hp X G D (fun e he => hr e (sub he)) (fun _ he => (mem_filter.mp he).2)
  have hl (v) (hv : v ∉ D) : (degree G v : ℝ) ≤ δ * H.card := by
    have hs : G.filter (fun e => v ∈ e) ⊆ H.filter (fun e => v ∈ e) :=
      fun _ he => mem_filter.mpr ⟨sub (mem_filter.mp he).1,(mem_filter.mp he).2⟩
    exact (Nat.cast_le.mpr (card_le_card hs)).trans
      (le_of_not_gt fun h => hv (mem_filter.mpr ⟨mem_univ v,h⟩))
  have bound : 16 * (δ * H.card) * G.card ≤ (ε/2 * H.card)^2 := by
    calc
      _ ≤ 16 * (δ * H.card) * H.card :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sub)) (by positivity)
      _ = _ := by unfold δ; ring
  obtain ⟨c,hc⟩ := restore sub (round (fun e he => (hr e (sub he)).2)
    hG (by positivity) hl (by positivity) bound)
  exact ⟨c,fun i => (hc i).trans (add_le_add le_rfl (by linarith only [hdel]))⟩

theorem published_of_finite (hp : FiniteProblem) : AsymptoticBound 4 :=
  (bollobas_scott_rank 4).mpr (good_of_finite hp)

end
end BollobasScott.RankFour
