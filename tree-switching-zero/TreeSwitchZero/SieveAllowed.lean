module

public import TreeSwitchZero.SievePairs

@[expose] public section


/-! A necessary condition on one score, by weighted credits for six
orbits of small blocks. The divisors are the divisibility-minimal products
for each of the nine possible budgets from order five on. -/
namespace TreeSwitchZero.Enumeration
open Polynomial Classification Visibility TreePilot Finset
open scoped Classical

def divisors : ℕ → List ℤ
  | 0 => [17417400]
  | 1 => [46200, 2488200]
  | 2 => [6600, 3483480]
  | 3 => [6600, 9240, 316680, 497640, 5805800]
  | 4 => [840, 1320, 15400, 45240, 829400]
  | 5 => [120, 2200, 63336, 1161160, 2177175]
  | 6 => [120, 168, 2200, 3080, 5775, 9048, 105560, 165880, 311025]
  | 7 => [24, 280, 440, 825, 15080, 435435]
  | 8 => [24, 40, 825, 1155, 21112, 39585, 62205, 725725]
  | _ => [1]

def allowed (n : ℕ) : List ℤ := divisors (n + 14 - 3 * ((n+3)/2))

def cost (a b c d e f : Bool) : ℕ :=
  (if a then 6 else 0) + (if b then 10 else 0) + (if c then 4 else 0) +
    (if d then 2 else 0) + (if e then 6 else 0) + (if f then 2 else 0)

def modulus (a b c d e f : Bool) : ℤ :=
  (if a then 3 else 1) * (if b then 8 else 1) * (if c then 5 else 1) *
    (if d then 7 else 1) * (if e then 55 else 1) * (if f then 377 else 1)

private theorem masks (k : ℕ) (a b c d e f : Bool) (h : 30 ≤ 2*k + cost a b c d e f) :
    ∃ x ∈ divisors k, x ∣ modulus a b c d e f := by
  by_cases l : k < 9
  · have checked : ∀ m : Fin 9, ∀ a b c d e f : Bool,
        30 ≤ 2*m.val + cost a b c d e f → ∃ x ∈ divisors m.val, x ∣ modulus a b c d e f := by
      decide +kernel
    exact checked ⟨k,l⟩ a b c d e f h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 9 ≤ k by omega)
    rw [add_comm]
    exact ⟨1, by simp [divisors],one_dvd _⟩

def grouped (a b c d e f : Bool) : Fin 10 → Bool := ![a,b,b,c,c,d,e,e,f,f]

private theorem sum_group (a b c d e f : Bool) :
    (∑ i, if grouped a b c d e f i then credit i else 0) = cost a b c d e f := by
  exact (show ∀ a b c d e f : Bool,
    (∑ i, if grouped a b c d e f i then credit i else 0) = cost a b c d e f by
      decide +kernel) a b c d e f

private theorem prod_group (a b c d e f : Bool) :
    (∏ i, if grouped a b c d e f i then value (coeffs i) 3 else 1) = modulus a b c d e f := by
  exact (show ∀ a b c d e f : Bool,
    (∏ i, if grouped a b c d e f i then value (coeffs i) 3 else 1) = modulus a b c d e f by
      decide +kernel) a b c d e f

theorem allowed_sound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.IsTree) (hb : n + 1 < 2 * (blocks (G.adjMatrix ℝ)).card)
    (t : Shape) (eq : (G.adjMatrix ℝ).charpoly = (matrix (model t)).charpoly) :
    ∃ a ∈ allowed n, a ∣ (score (3 : ℤ) t).1 := by
  let B := blocks (G.adjMatrix ℝ)
  let p := fun i => decide (small i ∈ B)
  let g := grouped (p 0) (p 1) (p 3) (p 5) (p 6) (p 8)
  have same (i : Fin 10) : g i = true ↔ small i ∈ B := by
    have aux (j k : Fin 10) (h : partner j = k) (e : partner k = j) :
        p j = true ↔ small k ∈ B := by
      rw [show p j = _ from rfl,decide_eq_true_eq]
      exact ⟨fun hj => h ▸ paired G t eq j hj,fun hk => e ▸ paired G t eq k hk⟩
    have of_eq_true_iff (j : Fin 10) : p j = true ↔ small j ∈ B := by simp [p]
    fin_cases i
    · exact of_eq_true_iff 0
    · exact of_eq_true_iff 1
    · exact aux 1 2 rfl rfl
    · exact of_eq_true_iff 3
    · exact aux 3 4 rfl rfl
    · exact of_eq_true_iff 5
    · exact of_eq_true_iff 6
    · exact aux 6 7 rfl rfl
    · exact of_eq_true_iff 8
    · exact aux 8 9 rfl rfl
  have ec : available B = cost (p 0) (p 1) (p 3) (p 5) (p 6) (p 8) := by
    rw [available, ← sum_group]
    exact sum_congr rfl fun i _ => if_congr (same i).symm rfl rfl
  have e := ht.card_edgeFinset
  rw [Fintype.card_fin] at e
  have w := refined G
  rw [ec] at w
  obtain ⟨a,ha,d⟩ := masks (n + 14 - 3 * ((n+3)/2)) (p 0) (p 1) (p 3) (p 5) (p 6) (p 8)
    (by omega)
  refine ⟨a,ha,d.trans ?_⟩
  rw [← prod_group, ← prod_filter]
  exact score_product G t eq _ (fun i hi => (same i).mp (mem_filter.mp hi).2) 3

end TreeSwitchZero.Enumeration
