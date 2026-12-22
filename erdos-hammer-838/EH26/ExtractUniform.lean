module

public import EH26.ExtractBands

/-! Fix an auxiliary entropy precision p using k alone. For any final
precision m ≥ p the pruning error is bounded in terms of p, independently
of the number of slots. -/

@[expose] public section
namespace EH26.Extract
open Erdos838.Core EH25.Opt

def residual (k p : Nat) : Rat := 4 * (cap k:Rat) * radius p

theorem uniform {k : Nat} (hk : 8 ≤ k) :
    ∃ p : Nat, 0 < p ∧ residual k p ≤ tol k := by
  obtain ⟨p,_,hp,b⟩ := Log.huge (tol k) (4*(cap k:Rat)*10) (tol_pos hk) 0
  refine ⟨p,hp,?_⟩
  have u := Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (Nat.le_succ p)) (Rat.le_of_lt (tol_pos hk))
  have a := Rat.natCast_pos.mpr (Nat.succ_pos p)
  unfold residual radius
  apply Rat.le_of_mul_le_mul_right _ a
  rw [Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt a)]
  grind

private theorem part_stable {k m p : Nat} (hp : 0 < p) (hm : p ≤ m) (is : List Nat)
    (few : is.length ≤ cap k) (x : Nat → Rat) (hx : ∀ i ∈ is, 0 ≤ x i ∧ x i ≤ 1) :
    entropy is (atom m) x ≤ entropy is (atom p) x + (cap k:Rat)*radius p ∧
    entropy is (atom p) x ≤ entropy is (atom m) x + (cap k:Rat)*radius p := by
  have c (i) (hi : i ∈ is) := atom_cauchy hp hm _ (hx i hi).1 (hx i hi).2
  have a := total_le is (fun i => atom m (x i)) (fun i => atom p (x i)+radius p)
    (fun i hi => (c i hi).1)
  have b := total_le is (fun i => atom p (x i)) (fun i => atom m (x i)+radius p)
    (fun i hi => (c i hi).2)
  rw [total_add,total_const] at a b
  have e := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr few)
    (Rat.le_of_lt (radius_pos p))
  unfold entropy
  grind

theorem Pruning.stable {k m p : Nat} {δ : Rat} (a : Pruning δ)
    (few : a.blocks.length ≤ cap k) (hp : 0 < p) (hm : p ≤ m) (h : 0 ≤ δ) :
    let c := δ*(4*(p:Rat)+2) + 2*(cap k:Rat)*radius p
    (-c) ≤ a.change m ∧ a.change m ≤ c := by
  have e := a.loss h hp
  have x := part_stable hp hm _ few _ a.old_range
  have y := part_stable hp hm _ few _ a.new_range
  unfold change at *
  dsimp
  grind

theorem History.perturb {k m p : Nat} {P : Population k} (h : History P m)
    (hp : 0 < p) (hm : p ≤ m) {j : Nat} (hj : j < k) :
    h.initial j - (h.risk p + residual k p) ≤ P.expected (stat k m j) ∧
    P.expected (stat k m j) ≤ h.initial j + (h.risk p + residual k p) := by
  let F := P.mask (stat k m j)
  let E := fun t => penalty p*h.removed t + residual k p
  have bound (t : P.T) :
      h.pre j t ≤ F t + E t ∧ F t ≤ h.pre j t + E t := by
    obtain ⟨a,b,fa,fb,e⟩ := h.boundaries j hj t
    have := a.stable fa hp hm (h.nonneg t)
    have := b.stable fb hp hm (h.nonneg t)
    unfold E penalty residual F
    grind
  have a : P.c.law.mean (h.pre j) ≤ P.c.law.mean (fun t => F t + E t) :=
    EH25.Geo.empirical_mono _ _ _ _ (fun t _ => (bound t).1)
  have b : P.c.law.mean F ≤ P.c.law.mean (fun t => h.pre j t + E t) :=
    EH25.Geo.empirical_mono _ _ _ _ (fun t _ => (bound t).2)
  have z : 0 ≤ residual k p :=
    Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (Rat.le_of_lt (radius_pos _))
  have t : P.c.law.mean E = h.risk p + residual k p := by
    unfold E
    rw [P.c.law.add,P.c.law.scale,P.c.law.constant]
    rfl
  rw [P.c.law.add,t] at a b
  have e := Rat.mul_le_mul_of_nonneg_left a P.nonneg
  have f := Rat.mul_le_mul_of_nonneg_left b P.nonneg
  have c := Rat.mul_le_mul_of_nonneg_right P.small (Rat.add_nonneg (h.risk_nn p) z)
  unfold Population.expected initial
  unfold F at *
  grind

end EH26.Extract
