module

public import EH26.ExtractUniform

/-! Select a single register class. The error in the slot estimates
is charged once for the whole class. Its allowable size can depend on
the slot count. The allowance for removed mass depends only on k. -/

@[expose] public section
namespace EH26.Extract
open Erdos838.Core EH25.Opt

def deviation (a b : Rat) : Rat := if a ≤ b then b-a else a-b

theorem deviation_bounds (a b : Rat) :
    0 ≤ deviation a b ∧ a ≤ b + deviation a b ∧ b ≤ a + deviation a b := by
  unfold deviation
  split <;> grind

/-- 'length' and 'load' are normalized by L, respectively by q/L.
'ceiling' bounds all slot lengths, including the full slots. The
baseline covers the group rate and integer rounding of bit budgets.
'slope' converts a normalized pre-entropy bound into a slot rate. -/
structure Register (k n m d : Nat) (ε : Rat) where
  P : Population k
  bands : Bands P d
  history : History P m
  slots : List Nat
  length : Nat → Rat
  load : Nat → Rat
  ceiling : Rat
  baseline : Rat
  slope : Rat
  suffix : Nat → List Nat
  contained : ∀ j < k, (suffix j).Sublist slots
  chain : ∀ j < k, history.initial j = total (suffix j) load
  full : 1 - unit k - 2 / (mBase k:Rat) ≤ total (suffix 0) length
  partialLength : ∀ j, 1 ≤ j → j < k → total (suffix j) length ≤ price k j
  top : ∀ s ∈ slots, length s ≤ ceiling
  tolerance : ε ≤ ceiling
  positive : 0 ≤ slope
  calibrate : ∃ s ∈ slots, P.c.rate ≤ baseline + slope * load s
  rare : 2*(n:Rat)*n*((P.c.width:Rat)*(baseline + slope*(2*ceiling))) ≤ 1

namespace Register
variable {k n m d p : Nat} {ε : Rat} (R : Register k n m d ε)

def variation := total R.slots (fun s => deviation (R.load s) (R.length s))

theorem nn : 0 ≤ R.variation := EH25.Geo.total_nonneg _ _
  (fun _ _ => (deviation_bounds ..).1)

private theorem sub_le {xs ys : List Nat} (f : Nat → Rat) (h : ∀ s, 0 ≤ f s)
    (s : xs.Sublist ys) : total xs f ≤ total ys f := by
  induction s with
  | slnil => exact Rat.le_refl
  | cons i _ ih => rw [total]; have := h i; grind
  | cons_cons i _ ih => rw [total,total]; grind

theorem sparse (e : R.variation ≤ ε) : R.P.Sparse n := by
  obtain ⟨s,hs,r⟩ := R.calibrate
  have z := sub_le (fun t => deviation (R.load t) (R.length t))
    (fun _ => (deviation_bounds ..).1) (List.singleton_sublist.mpr hs)
  rw [total,total,Rat.add_zero] at z
  have a : R.load s ≤ 2*R.ceiling := by
    have := R.top s hs
    have := R.tolerance
    have := (deviation_bounds (R.load s) (R.length s)).2.1
    unfold variation at e
    grind
  have b := Rat.mul_le_mul_of_nonneg_left a R.positive
  have l : R.P.c.rate ≤ R.baseline + R.slope*(2*R.ceiling) := by grind
  have g := Rat.mul_le_mul_of_nonneg_left l (Rat.natCast_nonneg (a:=R.P.c.width))
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left g
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) Rat.natCast_nonneg)) R.rare

theorem initial (j : Nat) (hj : j < k) :
    R.history.initial j ≤ total (R.suffix j) R.length + R.variation ∧
    total (R.suffix j) R.length ≤ R.history.initial j + R.variation := by
  let f := fun s => deviation (R.load s) (R.length s)
  have e := sub_le f (fun _ => (deviation_bounds ..).1) (R.contained j hj)
  have a := total_le (R.suffix j) R.load (fun s => R.length s + f s)
    (fun _ _ => (deviation_bounds ..).2.1)
  have b := total_le (R.suffix j) R.length (fun s => R.load s + f s)
    (fun _ _ => (deviation_bounds ..).2.2)
  rw [total_add] at a b
  rw [R.chain j hj]
  change total (R.suffix j) R.load ≤ total (R.suffix j) R.length + total R.slots f ∧
    total (R.suffix j) R.length ≤ total (R.suffix j) R.load + total R.slots f
  grind

private theorem target_bound (hk : 8 ≤ k) :
    target k + eta k ≤ 1 - unit k - 2 / (mBase k:Rat) := by
  obtain ⟨pm,a⟩ := unit_base hk
  have e := congrArg (fun z : Rat => z*unit k) (Rat.div_mul_cancel (a:=3) (b:=2) (by decide))
  have b := Rat.div_mul_cancel (a:=2) (Rat.ne_of_gt pm)
  have c : 2*(2/(mBase k:Rat)) ≤ unit k := by
    apply Rat.le_of_mul_le_mul_right _ pm
    grind
  unfold target
  grind

theorem suitable (hk : 8 ≤ k) (hp : 0 < p) (hm : p ≤ m) (hd : 0 < d)
    (large : 5 ≤ (d:Rat)*tol k) (tiny : residual k p ≤ tol k) (small : ε ≤ tol k)
    (v : R.variation ≤ ε) (r : R.history.risk p ≤ tol k) :
    Suitable R.P n m d := by
  have eq := tol_eq k
  refine ⟨R.sparse v,?_,?_,R.bands.cost hk hd large⟩
  · have := (R.history.perturb hp hm (j:=0) (by omega)).1
    have := (R.initial 0 (by omega)).2
    have := R.full
    have := target_bound hk
    grind
  · intro j hj lj
    have := (R.history.perturb hp hm lj).2
    have := (R.initial j lj).1
    have := R.partialLength j hj lj
    grind

end Register
end EH26.Extract
