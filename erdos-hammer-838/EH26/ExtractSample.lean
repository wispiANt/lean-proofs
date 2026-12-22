module

public import EH26.ExtractPopulation

/-! Choose sample size before fixing slot and group rates. Accuracy
is simultaneous for total entropy, every suffix, and the tariff. -/

@[expose] public section
namespace EH26.Extract
open Erdos838.Core EH25.Opt

def tol (k : Nat) := eta k / 4

theorem tol_eq (k : Nat) : tol k * 4 = eta k := Rat.div_mul_cancel (by decide)

theorem tol_pos {k : Nat} (hk : 8 ≤ k) : 0 < tol k := by
  have := tol_eq k
  have := eta_pos hk
  grind

def Enough (k n : Nat) : Prop :=
  2*((k+1:Nat):Rat)*(2*(cap k:Rat)*(2*(cap k:Rat))) < (n:Rat)*(tol k * tol k)

theorem choose {k : Nat} (hk : 8 ≤ k) (N : Nat) :
    ∃ n : Nat, 0 < n ∧ Enough k n ∧ (N:Rat) ≤ n * eta k := by
  obtain ⟨b,_,_,e⟩ := Log.huge (eta k) N (eta_pos hk) 0
  obtain ⟨n,h,p,v⟩ := Log.huge _ (2*((k+1:Nat):Rat)*(2*(cap k:Rat)*(2*(cap k:Rat))))
    (Rat.mul_pos (tol_pos hk) (tol_pos hk)) b
  have r := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h) (Rat.le_of_lt (eta_pos hk))
  exact ⟨n,p,v,Rat.le_trans (Rat.le_of_lt e) r⟩

theorem room {n d : Nat} {t M r : Rat} (p : 0 < n)
    (large : 2*(d:Rat)*(M*M) < (n:Rat)*(t*t))
    (rare : 2*(n:Rat)*n*r ≤ 1) :
    let e := (n:Rat)*t
    (n:Rat)*((d:Rat)*(M*M)+(e*e)*((n:Rat)*r)) < e*e := by
  have a := Rat.mul_lt_mul_of_pos_left large (Rat.natCast_pos.mpr p)
  have b := Rat.mul_le_mul_of_nonneg_right rare (EH25.Geo.sq_nn ((n:Rat)*t))
  dsimp
  grind

namespace Population
variable {k n m : Nat} (P : Population k)

def Sparse (n : Nat) : Prop :=
  2*(n:Rat)*n*((P.c.width:Rat)*P.c.rate) ≤ 1

def weight (n : Nat) := P.scale / (n:Rat)

theorem weight_mul (pn : 0 < n) : P.weight n * n = P.scale :=
  Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr pn))

theorem weight_nn (pn : 0 < n) : 0 ≤ P.weight n :=
  Rat.mul_nonneg P.nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr pn)))

theorem tiny (pn : 0 < n) {N : Nat} (h : (N:Rat) ≤ n * eta k) (hk : 8 ≤ k) :
    (N:Rat) * P.weight n ≤ eta k := by
  have a := Rat.mul_le_mul_of_nonneg_right h (P.weight_nn pn)
  have b := Rat.mul_le_mul_of_nonneg_left P.small (Rat.le_of_lt (eta_pos hk))
  rw [← P.weight_mul pn] at b
  grind

theorem close (hk : 8 ≤ k) (pn : 0 < n) {f : Row → Rat} {ts : List P.T}
    (l : -((n:Rat)*tol k) <
      total ts (P.mask f) - (n:Rat)*P.c.law.mean (P.mask f))
    (u : total ts (P.mask f) - (n:Rat)*P.c.law.mean (P.mask f) < (n:Rat)*tol k) :
    P.expected f - tol k ≤ P.weight n * total (P.rows ts) f ∧
    P.weight n * total (P.rows ts) f ≤ P.expected f + tol k := by
  have a := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt l) (P.weight_nn pn)
  have b := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt u) (P.weight_nn pn)
  have c := Rat.mul_le_mul_of_nonneg_right P.small (Rat.le_of_lt (tol_pos hk))
  rw [P.rows_total,expected,← P.weight_mul pn]
  rw [← P.weight_mul pn] at c
  grind

/-- Margins for one first-register class before the independent draw. -/
structure Good (m : Nat) (z : Rat) : Prop where
  size : target k + tol k ≤ P.expected (stat k m 0)
  stages : ∀ j, 1 ≤ j → j < k → P.expected (stat k m j) + tol k ≤ price k j + eta k
  cost : P.expected (tariff k) * discount k + tol k ≤ min z (1/2) + 2*eta k

theorem sample (hk : 8 ≤ k) (hm : 0 < m) (pn : 0 < n) (large : Enough k n)
    (rare : P.Sparse n) {z : Rat} (good : P.Good m z) :
    ∃ xs, Batch k z m (P.weight n) xs := by
  let F := fun j => P.mask (measure (k:=k) m j)
  obtain ⟨ts,len,_,apart,err⟩ := P.c.sample (List.range (k+1)) F (2*(cap k:Rat))
    (fun j t _ => P.bounds hk hm j t) n ((n:Rat)*tol k)
    (Rat.mul_pos (Rat.natCast_pos.mpr pn) (tol_pos hk)) (by
      rw [List.length_range]
      exact room pn large rare)
  have bounds (j : Nat) (hj : j < k) :
      P.expected (stat k m j) - tol k ≤ P.weight n * total (P.rows ts) (stat k m j) ∧
      P.weight n * total (P.rows ts) (stat k m j) ≤ P.expected (stat k m j) + tol k := by
    have e := err j (List.mem_range.mpr (by omega))
    simp only [F,measure,if_neg (Nat.ne_of_lt hj)] at e
    exact P.close hk pn e.1 e.2
  refine ⟨P.rows ts,P.rows_valid ts,P.game apart,P.weight_nn pn,?_,?_,?_,?_⟩
  · have b : (P.rows ts).length ≤ n := by
      rw [rows,List.length_map,← len]; exact List.length_filter_le _ _
    have a := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr b) (P.weight_nn pn)
    rw [Rat.mul_comm (n:Rat),P.weight_mul pn] at a
    exact Rat.le_trans a P.small
  · have := (bounds 0 (by omega)).1
    have := good.size
    grind
  · intro j hj lj
    exact Rat.le_trans (bounds j lj).2 (good.stages j hj lj)
  · have e := err k (List.mem_range.mpr (by omega))
    simp only [F,measure] at e
    have c := (P.close hk pn e.1 e.2).2
    have b := Rat.mul_le_mul_of_nonneg_right c (Rat.le_of_lt (slack hk).2.2.1)
    have u : discount k ≤ 1 := by have := EH25.Geo.sq_nn (unit k); unfold discount; grind
    have v := Rat.mul_le_mul_of_nonneg_left u (Rat.le_of_lt (tol_pos hk))
    have := good.cost
    grind

end Population
end EH26.Extract
