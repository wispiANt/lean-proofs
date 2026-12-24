module

public import LargeN.Interfaces
public import CDRBicolour.Absorption.ResidualLattice
public import CDRBicolour.Absorption.ResidualHinge

@[expose] public section

open Finset
open scoped Classical
open CDRBicolour.Absorption TypedTriangle CDRBicolour.Prefix

namespace LargeN

/-- A sum over edges is a sum over increasing adjacent pairs. -/
theorem physical_sum_edges {V Q : Type} [Fintype V] [LinearOrder V] [AddCommGroup Q]
    (G : SimpleGraph V) (E : Finset (Sym2 V)) (hE : ∀ u v, s(u, v) ∈ E ↔ G.Adj u v)
    (f : Sym2 V → Q) :
    ∑ e ∈ E, f e = ∑ p : V × V with G.Adj p.1 p.2 ∧ p.1 < p.2, f s(p.1, p.2) := by
  symm
  refine sum_nbij (fun p => s(p.1, p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    exact (hE _ _).2 (mem_filter.1 hp).2.1
  · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
    have h1 := (mem_filter.1 (mem_coe.1 hp)).2.2
    have h2 := (mem_filter.1 (mem_coe.1 hq)).2.2
    rcases Sym2.eq_iff.1 h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Prod.ext h3 h4
    · simp only at h1 h2 h3 h4
      subst h3 h4
      exact absurd h1 (not_lt.2 h2.le)
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have ha := (hE u v).1 (mem_coe.1 he)
      rcases lt_or_gt_of_ne ha.ne with h | h
      · exact ⟨(u, v), by simp [ha, h], rfl⟩
      · exact ⟨(v, u), by simp [ha.symm, h], Sym2.eq_swap⟩

/-- Swapping the coordinates of adjacent pairs. -/
theorem physical_sum_swap {V Q : Type} [Fintype V] [LinearOrder V] [AddCommMonoid Q]
    (G : SimpleGraph V) (g : V × V → Q) :
    ∑ p : V × V with G.Adj p.1 p.2 ∧ p.1 < p.2, g p +
      ∑ p : V × V with G.Adj p.1 p.2 ∧ p.1 < p.2, g p.swap =
      ∑ p : V × V with G.Adj p.1 p.2, g p := by
  rw [← sum_filter_add_sum_filter_not (univ.filter fun p : V × V => G.Adj p.1 p.2)
    (fun p => p.1 < p.2), filter_filter, filter_filter]
  congr 1
  refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (by simp) (by simp) (by simp)
  · intro p hp
    simp only [mem_filter, mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨hp.1.symm, not_lt.2 hp.2.le⟩
  · intro p hp
    simp only [mem_filter, mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨hp.1.symm, lt_of_le_of_ne (not_lt.1 hp.2) hp.1.ne.symm⟩

/-- The number of ordered adjacent pairs with labels `X, Y`. -/
noncomputable def physicalM {V : Type} [Fintype V] (G : SimpleGraph V) (lab : V → Fin 3)
    (X Y : Fin 3) : ℕ := #{p : V × V | G.Adj p.1 p.2 ∧ lab p.1 = X ∧ lab p.2 = Y}

/-- The number of increasing adjacent pairs with labels `X, Y`. -/
noncomputable def physicalN {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (lab : V → Fin 3) (X Y : Fin 3) : ℕ :=
  #{p : V × V | (G.Adj p.1 p.2 ∧ p.1 < p.2) ∧ lab p.1 = X ∧ lab p.2 = Y}

theorem physical_N_add {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (lab : V → Fin 3) (X Y : Fin 3) :
    physicalN G lab X Y + physicalN G lab Y X = physicalM G lab X Y := by
  have h := physical_sum_swap G (fun p => if lab p.1 = X ∧ lab p.2 = Y then 1 else 0)
  simp only [← sum_filter, filter_filter, sum_const, smul_eq_mul, mul_one, Prod.fst_swap,
    Prod.snd_swap] at h
  unfold physicalN physicalM
  rw [← h]
  congr 2
  ext p; simp only [mem_filter]; tauto

/-- Counting adjacent pairs by both labels. -/
theorem physical_sum_M {V : Type} [Fintype V] (G : SimpleGraph V) (lab : V → Fin 3)
    (R : Fin 3 → Fin 3 → Prop) [∀ X Y, Decidable (R X Y)] :
    #{p : V × V | G.Adj p.1 p.2 ∧ R (lab p.1) (lab p.2)} =
      ∑ X, ∑ Y, if R X Y then physicalM G lab X Y else 0 := by
  rw [card_eq_sum_card_fiberwise (f := fun p : V × V => (lab p.1, lab p.2)) (t := univ)
    (by simp), Fintype.sum_prod_type]
  refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
  unfold physicalM
  split_ifs with h
  · rw [filter_filter]
    congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, -⟩, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, rfl, rfl⟩; exact ⟨⟨a, h⟩, rfl, rfl⟩
  · rw [card_eq_zero, filter_filter, filter_eq_empty_iff]
    rintro p - ⟨⟨-, b⟩, c⟩
    simp only [Prod.mk.injEq] at c
    rw [c.1, c.2] at b
    exact h b

/-- Even degrees make each row sum even. -/
theorem physical_row_even {V : Type} [Fintype V] (G : SimpleGraph V) (lab : V → Fin 3)
    (heven : ∀ v, Even #{u | G.Adj v u}) (X : Fin 3) :
    Even (physicalM G lab X 0 + physicalM G lab X 1 + physicalM G lab X 2) := by
  have h := physical_sum_M G lab (fun A _ => A = X)
  have h2 : (∑ A, ∑ B, if A = X then physicalM G lab A B else 0) =
      physicalM G lab X 0 + physicalM G lab X 1 + physicalM G lab X 2 := by
    rw [sum_eq_single X (by intro b _ hb; simp [hb]) (by simp)]
    simp [Fin.sum_univ_three]
  rw [← h2, ← h, card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (by simp)]
  refine even_sum _ fun v _ => ?_
  by_cases hv : lab v = X
  · convert heven v using 1
    refine card_nbij' Prod.snd (fun u => (v, u)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      obtain ⟨⟨h, -⟩, rfl⟩ := hp; exact h
    · intro u hu
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
      exact ⟨⟨hu, hv⟩, trivial⟩
    · rintro ⟨a, b⟩ hp
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
      simp [hp.2]
    · intro u _; rfl
  · rw [card_eq_zero.2]
    · exact Even.zero
    · rw [filter_filter, filter_eq_empty_iff]
      rintro p - ⟨⟨-, b⟩, c⟩
      exact hv (c ▸ b)

/-- The edge-formula sum vanishes on a balanced graph with even degrees. -/
theorem physical_formula_sum {V Q : Type} [Fintype V] [LinearOrder V] [AddCommGroup Q]
    (G : SimpleGraph V) (lab : V → Fin 3) (κ : Fin 3 → Fin 3 → Q) (ε : V → Q) (γ : Q)
    (hε : ∀ v, ε v + ε v = 0) (hdiag : ∀ X, κ X X = -γ) (hsym : ∀ X Y, κ X Y = κ Y X)
    (hoff : ∀ X Y, X ≠ Y → κ X Y + κ X Y = γ) (heven : ∀ v, Even #{u | G.Adj v u})
    (hbal : #{p : V × V | G.Adj p.1 p.2 ∧ lab p.1 ≠ lab p.2} =
      2 * #{p : V × V | G.Adj p.1 p.2 ∧ lab p.1 = lab p.2}) :
    ∑ p : V × V with G.Adj p.1 p.2 ∧ p.1 < p.2,
      (κ (lab p.1) (lab p.2) + ε p.1 + ε p.2) = 0 := by
  simp only [add_assoc]
  rw [sum_add_distrib, sum_add_distrib]
  have heps := physical_sum_swap G (fun p => ε p.1)
  have h0 : ∑ p : V × V with G.Adj p.1 p.2, ε p.1 = 0 := by
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_eq_zero fun v _ => ?_
    dsimp only
    rw [← sum_filter, sum_const]
    obtain ⟨k, hk⟩ := heven v
    rw [hk, add_nsmul, ← nsmul_add, hε, nsmul_zero]
  simp only [Prod.fst_swap] at heps
  rw [heps, h0, add_zero, ← sum_fiberwise' _ (fun p : V × V => (lab p.1, lab p.2))
    (fun j : Fin 3 × Fin 3 => κ j.1 j.2)]
  simp only [sum_const, Fintype.sum_prod_type, Fin.sum_univ_three, filter_filter, Prod.mk.injEq]
  have e01 := physical_N_add G lab 0 1
  have e02 := physical_N_add G lab 0 2
  have e12 := physical_N_add G lab 1 2
  have e10 := physical_N_add G lab 1 0
  have e20 := physical_N_add G lab 2 0
  have e21 := physical_N_add G lab 2 1
  have e00 := physical_N_add G lab 0 0
  have e11 := physical_N_add G lab 1 1
  have e22 := physical_N_add G lab 2 2
  have r0 := physical_row_even G lab heven 0
  have r1 := physical_row_even G lab heven 1
  have r2 := physical_row_even G lab heven 2
  have hbal : (∑ X, ∑ Y, if X ≠ Y then physicalM G lab X Y else 0) =
      2 * ∑ X, ∑ Y, if X = Y then physicalM G lab X Y else 0 := by
    rw [← physical_sum_M G lab (fun X Y => X ≠ Y), ← physical_sum_M G lab (fun X Y => X = Y)]
    convert hbal
  simp [Fin.sum_univ_three] at hbal
  rw [Nat.even_iff] at r0 r1 r2
  obtain ⟨p01, q01⟩ : ∃ p, physicalM G lab 0 1 = p + p := ⟨physicalM G lab 0 1 / 2, by omega⟩
  obtain ⟨p02, q02⟩ : ∃ p, physicalM G lab 0 2 = p + p := ⟨physicalM G lab 0 2 / 2, by omega⟩
  obtain ⟨p12, q12⟩ : ∃ p, physicalM G lab 1 2 = p + p := ⟨physicalM G lab 1 2 / 2, by omega⟩
  have t01 := pair_term (hoff 0 1 (by decide)) (e01.trans q01)
  have t02 := pair_term (hoff 0 2 (by decide)) (e02.trans q02)
  have t12 := pair_term (hoff 1 2 (by decide)) (e12.trans q12)
  have hd : p01 + p02 + p12 = physicalN G lab 0 0 + physicalN G lab 1 1 + physicalN G lab 2 2 := by
    omega
  change physicalN G lab 0 0 • κ 0 0 + physicalN G lab 0 1 • κ 0 1 + physicalN G lab 0 2 • κ 0 2 +
      (physicalN G lab 1 0 • κ 1 0 + physicalN G lab 1 1 • κ 1 1 + physicalN G lab 1 2 • κ 1 2) +
      (physicalN G lab 2 0 • κ 2 0 + physicalN G lab 2 1 • κ 2 1 + physicalN G lab 2 2 • κ 2 2) = 0
  rw [hdiag 0, hdiag 1, hdiag 2, hsym 1 0, hsym 2 0, hsym 2 1]
  calc _ = (physicalN G lab 0 1 • κ 0 1 + physicalN G lab 1 0 • κ 0 1) +
        (physicalN G lab 0 2 • κ 0 2 + physicalN G lab 2 0 • κ 0 2) +
        (physicalN G lab 1 2 • κ 1 2 + physicalN G lab 2 1 • κ 1 2) -
        (physicalN G lab 0 0 • γ + physicalN G lab 1 1 • γ + physicalN G lab 2 2 • γ) := by
          simp only [smul_neg]; abel
    _ = 0 := by
      rw [t01, t02, t12, ← add_nsmul, ← add_nsmul, ← add_nsmul, ← add_nsmul, hd, sub_self]

/-- Condition (T2): the residual edge set is physical for any deleted set `L` of small degree
whose residual graph has even degrees and twice as many cross edges as internal edges. -/
theorem physical_of_even {V : Type} [Fintype V] [DecidableEq V] (lab : V → Fin 3)
    (L : Finset (Sym2 V)) {Δ : ℕ} (hdeg : ∀ p, degL L p ≤ Δ)
    (hcls : ∀ k, Fintype.card V + 8 ≤ 4 * csz lab k) (hΔ : 64 * Δ + 64 ≤ Fintype.card V)
    (heven : ∀ v, Even #{u | (rG L).Adj v u})
    (hbal : #{p : V × V | (rG L).Adj p.1 p.2 ∧ lab p.1 ≠ lab p.2} =
      2 * #{p : V × V | (rG L).Adj p.1 p.2 ∧ lab p.1 = lab p.2}) :
    IsPhysical (rHost lab L) cdrF (edges (rHost lab L)) := by
  have hbig : BigR lab L := bigR_of_deg hdeg fun k => by have := hcls k; omega
  obtain ⟨p⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨o, ho, hoadj⟩ := exists_base hbig p
  letI ord : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  unfold IsPhysical
  rw [← Submodule.Quotient.mk_eq_zero, ind_eq_sum, ← Submodule.mkQ_apply, map_sum]
  simp only [Submodule.mkQ_apply]
  change ∑ e ∈ edges (rHost lab L), rg lab L e = 0
  rw [physical_sum_edges (rG L) _ (fun u v => mem_edges_rHost),
    sum_congr rfl fun p hp => formulaR hbig ho hoadj (mem_filter.1 hp).2.1]
  refine physical_formula_sum (rG L) lab (kapR o) (epsR hbig o) (betaR o 0 1 + betaR o 0 1)
    (two_epsR hbig ho) (fun X => ?_) (fun X Y => ?_) (fun X Y h => ?_) heven hbal
  · rw [kapR, if_pos rfl, two_betaR hbig ho hoadj (fin3_succ_ne X).symm]
  · unfold kapR
    by_cases h : X = Y
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h), betaR_symm]
  · rw [kapR, if_neg h]; exact two_betaR hbig ho hoadj h

end LargeN
